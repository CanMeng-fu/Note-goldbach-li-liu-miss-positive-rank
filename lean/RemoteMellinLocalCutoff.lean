import RemoteBoundedMellinGrid
import RemoteFactorCap

noncomputable section
open Finset Filter ConditionalGoldbach
open scoped Topology ComplexConjugate
namespace LiLiuRemoteSelberg

def localMellinCutoff (N M p : ℕ) (δ : ℝ) :=
  min M ⌊Real.exp ((2+δ)*Real.log N)/(p:ℝ)⌋₊

theorem local_envelope_support {N M p q : ℕ} {δ ρ h : ℝ} (hN : 1<N) (hδ : 0<δ) (hp : 0<p) (hq : 0<q)
    (hs : localMellinCutoff N M p δ<q) : shiftWindowEnvelope N M δ ρ h p q=0 := by
  by_contra hw
  have hprod := envelope_product_cap hN hδ hp hq hw
  have hfloor : q≤⌊Real.exp ((2+δ)*Real.log N)/(p:ℝ)⌋₊ :=
    Nat.le_floor ((le_div_iff₀ (Nat.cast_pos.mpr hp)).mpr (by linarith only [hprod]))
  have hM : q≤M := by by_contra! hc; exact hw (by simp [shiftWindowEnvelope,shiftWindowHi,not_le.mpr hc])
  exact (not_lt.mpr (le_min hM hfloor)) hs

/-- The polynomial length in each true prime row can be reduced to its
product ceiling divided by the short prime before applying Perron's formula. -/
theorem tendsto_local_mellin_grid {N M A : ℕ} [NeZero N] (he : Even N) (hn : 4≤N) (hA : 2*A<N)
    (R U V : ℕ) (f F : ℕ→ℂ) {δ ρ h d : ℝ} (hδ : 0<δ) (hd : 0<d) :
    let W := shiftWindowEnvelope N M δ ρ h
    Tendsto (fun H : ℝ => ∑ p∈shortShiftPrimes N A,
      weightedCharacterContour N R U V (localMellinCutoff N M p δ) p (fun j => f p*(W p (j*N+p):ℂ)*conj (F (j*N))) d H) atTop
      (𝓝 (midpointDiscrepancy N M A f F W (fun p j =>
        boundedFactorColumn R U V (j*N+p)-boundedFactorColumn R U V (j*N-p)))) := by
  intro W
  let D (p j : ℕ) := boundedFactorColumn R U V (j*N+p)-boundedFactorColumn R U V (j*N-p)
  let w (p j : ℕ) := f p*(W p (j*N+p):ℂ)*conj (F (j*N))
  have hrow (p : ℕ) (hp : p∈shortShiftPrimes N A) :
      Tendsto (weightedCharacterContour N R U V (localMellinCutoff N M p δ) p (w p) d) atTop
        (𝓝 (∑ j∈Icc 1 (M+1),w p j*(D p j:ℂ))) := by
    let Y := localMellinCutoff N M p δ
    obtain ⟨hpa,_,hcop⟩ := mem_filter.mp hp
    obtain ⟨hp0,hpA⟩ := mem_Icc.mp hpa
    have hz (j : ℕ) (hj : Y<j*N+p) : w p j=0 := by
      have hw : W p (j*N+p)=0 := local_envelope_support (by omega : 1<N) hδ hp0 (by omega : 0<j*N+p) hj
      simp [w,hw]
    have hh := tendsto_weighted_character_row (M:=Y) he hn hp0 (by omega) hcop R U V (w p) (fun j _ hj => hz j hj) hd
    have hYM : Y≤M := min_le_left .. 
    have hsub : Icc 1 (Y+1)⊆Icc 1 (M+1) := fun j hj =>
      mem_Icc.mpr ⟨(mem_Icc.mp hj).1,(mem_Icc.mp hj).2.trans (by omega)⟩
    have eq : (∑ j∈Icc 1 (Y+1),w p j*(D p j:ℂ))=∑ j∈Icc 1 (M+1),w p j*(D p j:ℂ) := by
      apply sum_subset hsub
      intro j hj hno
      have hb : Y+1<j := by by_contra! hl; exact hno (mem_Icc.mpr ⟨(mem_Icc.mp hj).1,hl⟩)
      have hm := le_mul_of_one_le_right (Nat.zero_le j) (show 1≤N by omega)
      simp only [hz j (by omega),zero_mul]
    rw [←eq]; exact hh
  have H := tendsto_finsetSum (shortShiftPrimes N A) hrow
  convert H using 2
  unfold midpointDiscrepancy
  apply sum_congr rfl fun p _ => sum_congr rfl fun j _ => ?_
  dsimp only [w,D]; push_cast; ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.local_envelope_support
#print axioms LiLiuRemoteSelberg.tendsto_local_mellin_grid
