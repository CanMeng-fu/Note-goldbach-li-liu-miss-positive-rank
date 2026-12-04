import Mathlib

noncomputable section
open Finset MeasureTheory Set
open scoped Classical

namespace LiLiuBulkMass

/-- A single translate of the equally spaced grid samples at least half the
mean number of hits in any measurable subset of the unit interval. -/
theorem exists_shifted_frequency_hits {E : Set ℝ} (hE : MeasurableSet E) (hu : E ⊆ Ioc 0 1)
    (hpos : 0 < volume.real E) {M : ℕ} (hM : 0 < M) :
    ∃ v∈Icc (0:ℝ) 1, (M:ℝ)*volume.real E/2 ≤
      (((range M).filter (fun j : ℕ => ((j:ℝ)+v)/M∈E)).card:ℝ) := by
  classical
  let f := E.indicator (fun _ : ℝ => (1:ℝ))
  let g (j : ℕ) (v : ℝ) := f (((j:ℝ)+v)/M)
  have hMr : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  have hgi (j : ℕ) : IntervalIntegrable (g j) volume 0 1 := by
    let p := fun v : ℝ => ((j:ℝ)+v)/M
    have hp : Measurable p := by dsimp [p]; fun_prop
    have hi := (continuous_const (y:=(1:ℝ))).intervalIntegrable (μ:=volume) (0:ℝ) 1
    change IntervalIntegrable ((p ⁻¹' E).indicator (fun _ : ℝ => (1:ℝ))) volume 0 1
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hi).indicator (hE.preimage hp))
  have hfi (a b : ℝ) : IntervalIntegrable f volume a b := by
    exact ⟨(integrableOn_const (by simp : volume (Ioc a b) ≠ ⊤)).indicator hE,
      (integrableOn_const (by simp : volume (Ioc b a) ≠ ⊤)).indicator hE⟩
  let c (j : ℕ) := (j:ℝ)/M
  have hpart (j : ℕ) : (∫ v in (0:ℝ)..1,g j v) = (M:ℝ)*(∫ t in c j..c (j+1), f t) := by
    change (∫ v in (0:ℝ)..1,(fun x : ℝ => f (x/M)) ((j:ℝ)+v)) = _
    rw [intervalIntegral.integral_comp_add_left (fun x : ℝ => f (x/M)) (j:ℝ),
      intervalIntegral.integral_comp_div f hMr.ne']
    simp only [c,add_zero,smul_eq_mul,Nat.cast_add_one]
  have hmean : (∫ v in (0:ℝ)..1,∑ j∈range M,g j v) = (M:ℝ)*volume.real E := by
    rw [intervalIntegral.integral_finsetSum (fun j _ => hgi j)]
    simp_rw [hpart]
    rw [←mul_sum,intervalIntegral.sum_integral_adjacent_intervals (fun j _ => hfi (c j) (c (j+1)))]
    simp only [c,Nat.cast_zero,zero_div,div_self hMr.ne',intervalIntegral.integral_of_le zero_le_one]
    rw [show (∫ t in Ioc (0:ℝ) 1,f t) = volume.real E by
      rw [show f=E.indicator (fun _ : ℝ => (1:ℝ)) by rfl,integral_indicator_const _ hE,
        measureReal_restrict_apply hE,inter_eq_left.mpr hu,smul_eq_mul,mul_one]]
  have hc (v : ℝ) : (∑ j∈range M,g j v)=(((range M).filter (fun j : ℕ => ((j:ℝ)+v)/M∈E)).card:ℝ) := by
    simp only [g,f,Set.indicator_apply,←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  by_contra! h
  have hs : IntervalIntegrable (fun v => ∑ j∈range M,g j v) volume 0 1 := by
    rw [show (fun v => ∑ j∈range M,g j v) = ∑ j∈range M,g j by funext v; simp]
    exact IntervalIntegrable.sum _ (fun j _ => hgi j)
  have hh := intervalIntegral.integral_mono_on (μ:=volume) (a:=0) (b:=1) zero_le_one hs
    ((continuous_const (y:=((M:ℝ)*volume.real E/2))).intervalIntegrable 0 1)
    (fun v hv => (hc v).le.trans (h v hv).le)
  rw [hmean,intervalIntegral.integral_const,sub_zero,smul_eq_mul,one_mul] at hh
  linarith only [hh,mul_pos hMr hpos]

end LiLiuBulkMass

#print axioms LiLiuBulkMass.exists_shifted_frequency_hits
