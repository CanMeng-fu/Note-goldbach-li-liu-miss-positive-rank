import RemoteLowPairSubspace
import RemoteEqualShiftPhase

noncomputable section
open Finset ConditionalGoldbach
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

/-- A single subspace controls the absolute pair sum. The endpoint rows
are fixed, while arbitrary bounded pair multipliers may be selected later. -/
theorem uniform_pair_envelope {α : Type*} [Fintype α] {r : ℕ}
    (b : α → ℝ) (x y : α → Fin r → ℂ) (hb : ∀ i, 0≤b i)
    (hx : ∀ i j, ‖x i j‖≤1) (hy : ∀ i j, ‖y i j‖≤1) {τ : ℝ} (hτ : 0<τ) :
    ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
      (Module.finrank ℂ (_ ⧸ U):ℝ)*τ ≤ 2*(r:ℝ)*∑ i,b i ∧ ∀ z∈U,
        ∑ i, b i*‖∑ j,z j*x i j‖*‖∑ j,z j*y i j‖ ≤ τ*‖z‖^2 := by
  let q (i : Bool×α) := b i.2
  let A (i : Bool×α) := if i.1 then x i.2 else y i.2
  have hq (i) : 0≤q i := hb _
  have hA (i : Bool×α) (j) : ‖A i j‖≤1 := by cases i with | mk t i => cases t <;> first | exact hx .. | exact hy ..
  obtain ⟨U,hU,hu⟩ := low_pair_subspace q A A (fun _ => (1:ℂ)) hq hA hA
    (fun _ => (norm_one (α:=ℂ)).le) (show 0<2*τ by positivity)
  have htotal : ∑ i, q i = 2*∑ i,b i := by simp [q,Fintype.sum_prod_type,two_mul]
  rw [htotal] at hU
  refine ⟨U,by linarith only [hU],?_⟩
  intro z hz
  let u (i : Bool×α) := ∑ j,z j*A i j
  have hcomp (i : Bool×α) : (1:ℂ)*(q i:ℂ)*u i*conj (u i) = ((q i*‖u i‖^2:ℝ):ℂ) := by
    rw [one_mul,mul_assoc,Complex.mul_conj',Complex.ofReal_mul,Complex.ofReal_pow]
  have hnorm := hu z hz
  change ‖∑ i,(1:ℂ)*(q i:ℂ)*u i*conj (u i)‖ ≤ 2*τ*‖z‖^2 at hnorm
  simp_rw [hcomp] at hnorm
  rw [←Complex.ofReal_sum,Complex.norm_real,Real.norm_of_nonneg (sum_nonneg fun i _ => mul_nonneg (hq i) (sq_nonneg _))] at hnorm
  simp only [q,u,A,Fintype.sum_prod_type,Fintype.sum_bool,ite_true,ite_false,Bool.false_eq_true] at hnorm
  have hx' (i : α) : 2*(b i*‖∑ j,z j*x i j‖*‖∑ j,z j*y i j‖) ≤
      b i*‖∑ j,z j*x i j‖^2+b i*‖∑ j,z j*y i j‖^2 := by
    nlinarith only [mul_nonneg (hb i) (sq_nonneg (‖∑ j,z j*x i j‖-‖∑ j,z j*y i j‖))]
  have hsum := sum_le_sum (s:=univ) (fun i _ => hx' i)
  rw [←mul_sum,sum_add_distrib] at hsum
  linarith only [hsum,hnorm]

def endpointWave {r : ℕ} (t : Fin r → ℝ) (n : ℕ) (j : Fin r) : ℂ :=
  Complex.exp (Complex.I*((-t j*Real.log n:ℝ):ℂ))

theorem endpointWave_norm {r : ℕ} (t : Fin r → ℝ) (n : ℕ) (j : Fin r) :
    ‖endpointWave t n j‖=1 := by rw [endpointWave,mul_comm,Complex.norm_exp_ofReal_mul_I]

theorem translated_row_envelope {r n : ℕ} (hn : 0<n) {X σ : ℝ} (hX : 1<X) (hσ : 0≤σ)
    (t : Fin r → ℝ) (v : ℝ) (z : EuclideanSpace ℂ (Fin r)) :
    ‖longResidueCoeff X (fun j => line σ (t j+v)) z n‖ ≤ lowAmplitude n*‖∑ j,z j*endpointWave t n j‖ := by
  let a := Complex.exp (Complex.I*((-v*Real.log n:ℝ):ℂ))
  have hs (j : Fin r) : Complex.exp (Complex.I*((-(t j+v)*Real.log n:ℝ):ℂ)) = endpointWave t n j*a := by
    rw [show -(t j+v)*Real.log n = -t j*Real.log n + -v*Real.log n by ring,Complex.ofReal_add,mul_add,Complex.exp_add]
    rfl
  have ha : ‖a‖=1 := by dsimp only [a]; rw [mul_comm,Complex.norm_exp_ofReal_mul_I]
  rw [longResidueCoeff_equal_shift X σ _ z hn,norm_mul]
  simp_rw [hs,←mul_assoc]
  rw [←sum_mul,norm_mul,ha,mul_one,Complex.norm_real,Real.norm_of_nonneg (equal_shift_amplitude_bounds hX hσ n).1]
  exact mul_le_mul_of_nonneg_right (equal_shift_amplitude_bounds hX hσ n).2 (norm_nonneg _)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.uniform_pair_envelope
#print axioms LiLiuRemoteSelberg.endpointWave_norm
#print axioms LiLiuRemoteSelberg.translated_row_envelope
