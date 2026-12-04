import ConditionalGoldbach.Proofs.DensityEuler
import Mathlib.Analysis.Matrix.Order

noncomputable section
open Complex ConditionalGoldbach Matrix Filter
open scoped ComplexConjugate ComplexOrder Topology

namespace LiLiuRemoteSelberg

/-- The Euler product in the frozen density model, evaluated as a matrix. -/
def modelEulerGram {r : ℕ} (N : ℕ) (s : Fin r → ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  fun i j => densityEulerProduct N (s i + conj (s j))

private def eulerFactorGram {r : ℕ} (N p : ℕ) (s : Fin r → ℂ) : Matrix (Fin r) (Fin r) ℂ :=
  fun i j => if p.Prime ∧ 2 < p ∧ ¬p ∣ N then
    1 + (p:ℂ)^(-(s i+conj (s j)))/((p:ℂ)-2) else 1

private def ones (r : ℕ) : Matrix (Fin r) (Fin r) ℂ := fun _ _ => 1

private theorem ones_posSemidef {r : ℕ} : (ones r).PosSemidef := by
  convert posSemidef_vecMulVec_self_star (fun _ : Fin r => (1:ℂ)) using 1
  ext i j
  simp [ones, vecMulVec]

private theorem eulerFactorGram_posSemidef {r : ℕ} (N p : ℕ) (s : Fin r → ℂ) :
    (eulerFactorGram N p s).PosSemidef := by
  by_cases hp : p.Prime ∧ 2 < p ∧ ¬p ∣ N
  · let v := fun i => (p:ℂ)^(-s i)
    have hp0 : (p:ℂ) ≠ 0 := by exact_mod_cast hp.1.ne_zero
    have hc (j : Fin r) : conj (v j) = (p:ℂ)^(-conj (s j)) := by
      simp only [v, Complex.cpow_def_of_ne_zero hp0, ← Complex.exp_conj, map_mul,
        ← Complex.natCast_log, Complex.conj_ofReal, map_neg]
    have hcoef : 0 ≤ ((p:ℝ)-2)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr (by exact_mod_cast hp.2.1.le))
    have hf : eulerFactorGram N p s =
        ones r + ((p:ℝ)-2)⁻¹ • vecMulVec v (star v) := by
      ext i j
      simp only [ones, eulerFactorGram, ite_eq_left hp, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
        Pi.star_apply, Complex.star_def, hc, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_sub,
        Complex.ofReal_natCast, Complex.ofReal_ofNat, v, neg_add, Complex.cpow_add _ _ hp0]
      ring
    rw [hf]
    exact ones_posSemidef.add ((posSemidef_vecMulVec_self_star v).smul hcoef)
  · have he : eulerFactorGram N p s = ones r := Matrix.ext fun i j => by
      simp [eulerFactorGram, ones, hp]
    rw [he]
    exact ones_posSemidef

theorem modelEulerGram_posSemidef {r : ℕ} (N : ℕ) (s : Fin r → ℂ)
    (hs : ∀ i, 0 < (s i).re) : (modelEulerGram N s).PosSemidef := by
  let P (S : Finset ℕ) : Matrix (Fin r) (Fin r) ℂ :=
    fun i j => ∏ p ∈ S, eulerFactorGram N p s i j
  have hP (S : Finset ℕ) : (P S).PosSemidef := by
    induction S using Finset.induction_on with
    | empty =>
      have he : P ∅ = ones r := Matrix.ext fun i j => by simp [P, ones]
      rw [he]
      exact ones_posSemidef
    | @insert p S hnot ih =>
      have heq : P (insert p S) = (eulerFactorGram N p s).hadamard (P S) :=
        Matrix.ext fun i j => Finset.prod_insert hnot
      exact heq ▸ (eulerFactorGram_posSemidef N p s).hadamard ih
  have ht : Tendsto P atTop (𝓝 (modelEulerGram N s)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    have hpos : 0 < (s i+conj (s j)).re := by simpa using add_pos (hs i) (hs j)
    exact (densityEulerProduct_multipliable N hpos).hasProd
  exact IsClosed.mem_of_tendsto isClosed_setOfPred_posSemidef ht (.of_forall hP)

theorem modelEulerGram_diag {r : ℕ} (N : ℕ) (s : Fin r → ℂ) {σ : ℝ}
    (hσ : ∀ i, (s i).re = σ) (i : Fin r) :
    modelEulerGram N s i i = densityEulerProduct N (2*(σ:ℂ)) := by
  unfold modelEulerGram
  congr 1
  apply Complex.ext <;> simp [Complex.add_re, Complex.add_im, hσ, two_mul]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.modelEulerGram_posSemidef
#print axioms LiLiuRemoteSelberg.modelEulerGram_diag
