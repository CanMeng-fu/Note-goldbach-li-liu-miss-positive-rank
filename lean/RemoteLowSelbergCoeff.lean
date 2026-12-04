import RemoteSelbergLongResidues
import ConditionalGoldbach.Proofs.CharacterShortPolynomial

noncomputable section
open ConditionalGoldbach Finset
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)

namespace LiLiuRemoteSelberg

def phaseSample {r : ℕ} (s : Fin r → ℂ) (n : ℕ) (j : Fin r) : ℂ := (n:ℂ)^(-s j)

theorem phaseSample_norm_le {r : ℕ} (s : Fin r → ℂ) {n : ℕ} (hn : 1 ≤ n) (j : Fin r)
    (hs : 0 ≤ (s j).re) : ‖phaseSample s n j‖ ≤ 1 := by
  rw [phaseSample, Complex.norm_natCast_cpow_of_pos (by omega : 0 < n), Complex.neg_re]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (neg_nonpos.mpr hs)

theorem longResidueCoeff_eq_phaseSample {r : ℕ} (X : ℝ) (s : Fin r → ℂ)
    (z : EuclideanSpace ℂ (Fin r)) {n : ℕ} (hn : 1 ≤ n) :
    longResidueCoeff X s z n = ((mangoldt n / Real.sqrt n:ℝ):ℂ) *
      smoothedPerronWeight X n * (∑ j, z j * phaseSample s n j) := by
  have hn0 : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hpow : (n:ℂ)^(-(1/2:ℂ)) = (((Real.sqrt n)⁻¹:ℝ):ℂ) := by
    rw [Complex.cpow_neg, Complex.ofReal_inv, Real.sqrt_eq_rpow]
    congr 1
    simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
      Complex.ofReal_natCast] using (Complex.ofReal_cpow (Nat.cast_nonneg n) (1/2)).symm
  have hsplit (j : Fin r) : (n:ℂ)^(-(1/2+s j)) =
      (((Real.sqrt n)⁻¹:ℝ):ℂ) * phaseSample s n j := by
    rw [neg_add, Complex.cpow_add _ _ hn0, hpow, phaseSample]
  simp only [longResidueCoeff, hsplit, Complex.ofReal_div, Complex.ofReal_inv, mul_sum]
  exact sum_congr rfl fun j _ => by ring

def pairDamping (N : ℕ) (X : ℝ) (n m : ℕ) : ℂ :=
  (smoothedPerronWeight X n:ℂ) * (smoothedPerronWeight X m:ℂ) * residueSign N n m

theorem pairDamping_norm_le (N : ℕ) {X : ℝ} (hX : 1 < X) (n m : ℕ) :
    ‖pairDamping N X n m‖ ≤ 1 := by
  have hsign : ‖residueSign N n m‖ ≤ 1 := by
    unfold residueSign
    split_ifs <;> norm_num
  have hn := smoothedPerronWeight_nonneg_le_one hX n
  have hm := smoothedPerronWeight_nonneg_le_one hX m
  rw [pairDamping, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hn.1, abs_of_nonneg hm.1]
  exact (mul_le_of_le_one_right (mul_nonneg hn.1 hm.1) hsign).trans
    ((mul_le_of_le_one_right hn.1 hm.2).trans hn.2)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.phaseSample_norm_le
#print axioms LiLiuRemoteSelberg.longResidueCoeff_eq_phaseSample
#print axioms LiLiuRemoteSelberg.pairDamping_norm_le
