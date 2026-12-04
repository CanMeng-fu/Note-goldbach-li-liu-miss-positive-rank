import RemoteLowOffDiagonal
import RemoteLowSiftedMass

noncomputable section
open ConditionalGoldbach Finset Filter
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped Topology ComplexConjugate

namespace LiLiuRemoteSelberg

/-- The part of the low form in which both ordered representatives are prime. -/
def primeLowOffDiagonal {r : ℕ} (N H : ℕ) (X : ℝ) (s : Fin r → ℂ)
    (z : EuclideanSpace ℂ (Fin r)) : ℝ :=
  2*(∑ n ∈ Icc 1 (H*N), ∑ m ∈ lowPartners N H n,
    if n.Prime ∧ m.Prime then
      longResidueCoeff X s z n * conj (longResidueCoeff X s z m)*residueSign N n m else 0).re

theorem low_sub_prime_eq_masked {r : ℕ} (N H : ℕ) (X : ℝ) (s : Fin r → ℂ)
    (z : EuclideanSpace ℂ (Fin r)) :
    lowOffDiagonal N H X s z - primeLowOffDiagonal N H X s z =
      maskedLowOffDiagonal N H X s (fun n m => if n.Prime ∧ m.Prime then 0 else 1) z := by
  unfold lowOffDiagonal primeLowOffDiagonal maskedLowOffDiagonal
  rw [← mul_sub, ← Complex.sub_re, ← sum_sub_distrib]
  congr 2
  apply sum_congr rfl
  intro n _
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro m _
  by_cases hp : n.Prime ∧ m.Prime <;> simp [hp]

/-- Removing all pairs with a non-prime representative changes the low form by
at most the specified tolerance on a subspace with the specified codimension. -/
theorem eventually_low_sub_prime_form {a η θ : ℝ}
    (ha : 0 < a) (ha2 : a < 2) (hη : 0 < η) (hθ : 0 < θ) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ H : ℕ, 1 ≤ H → H ≤ lowPowerMax N a →
      ∀ {r : ℕ} {X : ℝ}, 1 < X → ∀ s : Fin r → ℂ, (∀ j, 0 ≤ (s j).re) →
      ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
        (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W):ℝ) ≤ (r:ℝ)*θ ∧
        ∀ z ∈ W, |lowOffDiagonal N H X s z - primeLowOffDiagonal N H X s z| ≤
          η*(Real.log N)^2*‖z‖^2 := by
  filter_upwards [eventually_low_sifted_mass ha ha2 (show 0 < θ*η/4 by positivity),
    eventually_ge_atTop (2:ℕ)] with N hmass hN
  intro he H hH hH' r X hX s hs
  have hlog : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast hN)
  have hscale : 0 < η*(Real.log N)^2 := by positivity
  let mask := fun (n m : ℕ) => if n.Prime ∧ m.Prime then (0:ℂ) else 1
  have hmask (n m : ℕ) : ‖mask n m‖ ≤ 1 := by dsimp [mask]; split <;> simp
  obtain ⟨W,hcod,hform⟩ := masked_low_offDiagonal_of_mass hX hscale s hs mask hmask
    (hmass he H hH hH')
  refine ⟨W,?_,?_⟩
  · apply (mul_le_mul_iff_left₀ hscale).mp
    exact hcod.trans_eq (by ring)
  · intro z hz
    rw [low_sub_prime_eq_masked]
    exact hform z hz

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.low_sub_prime_eq_masked
#print axioms LiLiuRemoteSelberg.eventually_low_sub_prime_form
