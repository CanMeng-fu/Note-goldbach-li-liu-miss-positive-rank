import RemoteMixedSamples

namespace LiLiuRemoteSamples

open Finset GoldbachSpectral435 GoldbachSpectral435.FiniteDiscrepancy LiLiuResidueSquares

/-- Any real weight sampled only on a family of pairwise distinct, nonopposite
unit classes has identically zero arithmetic self-pairing. -/
theorem arithmetic_eq_zero_of_residue_support {N M : ℕ} (f : ℝ → ℝ) (P : Finset ℕ)
    (hunit : ∀ n ∈ P, n.Coprime N)
    (hinj : Set.InjOn (fun n : ℕ => (n : ZMod N)) (↑P : Set ℕ))
    (hopp : ∀ m ∈ P, ∀ n ∈ P, (m : ZMod N) ≠ -(n : ZMod N))
    (hf : ∀ n ∈ range M, n ∉ P → sampleValue M n f = 0) :
    arithmetic N M f = 0 := by
  have hentry (m : ℕ) (hm : m ∈ P) (n : ℕ) (hn : n ∈ P) :
      offDiagonalSign N m n = 0 := by
    have hprod := Nat.coprime_mul_iff_left.mpr ⟨hunit m hm, hunit n hn⟩
    have hanti := hopp m hm n hn
    by_cases heq : m = n
    · subst m
      unfold offDiagonalSign residueSign
      rw [ite_eq_left hprod, ite_eq_right hanti,
        ite_eq_left (show n = n ∧ n.Coprime N from ⟨rfl, hunit n hn⟩)]
      simp
    · have hres : (m : ZMod N) ≠ (n : ZMod N) := fun h => heq (hinj hm hn h)
      simp [offDiagonalSign, residueSign, hanti, hres, heq]
  unfold arithmetic
  apply sum_eq_zero
  intro m hm
  apply sum_eq_zero
  intro n hn
  by_cases hmp : m ∈ P
  · by_cases hnp : n ∈ P
    · rw [hentry n hnp m hmp, mul_zero]
    · simp [hf n hn hnp]
  · simp [hf m hm hmp]

/-- An isolated coprime sample has zero arithmetic self-pairing when its
residue differs from its negative. The equality holds in the complex form. -/
theorem arithmetic_single_eq_zero {N M p : ℕ} (f : ℝ → ℝ) (hc : p.Coprime N)
    (hneg : (p : ZMod N) ≠ -(p : ZMod N))
    (hf : ∀ m ∈ range M, m ≠ p → sampleValue M m f = 0) :
    arithmetic N M f = 0 := by
  apply arithmetic_eq_zero_of_residue_support f {p}
  · simpa using hc
  · simp
  · simpa using hneg
  · simpa using hf

/-- A natural modular test for the isolated self-pairing. -/
theorem arithmetic_single_eq_zero_of_mod {N M p : ℕ} (f : ℝ → ℝ) (hc : p.Coprime N)
    (hmod : (2 * p) % N ≠ 0)
    (hf : ∀ m ∈ range M, m ≠ p → sampleValue M m f = 0) :
    arithmetic N M f = 0 := by
  apply arithmetic_single_eq_zero f hc _ hf
  intro hp
  have hz : ((2 * p : ℕ) : ZMod N) = 0 := by
    rw [two_mul, Nat.cast_add]
    exact add_eq_zero_iff_eq_neg.mpr hp
  exact hmod (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hz))

/-- Two isolated samples on distinct, nonopposite residue classes have
zero mixed arithmetic contribution. Only the second index needs to be a unit. -/
theorem mixedArithmetic_single_single_eq_zero {N M p q : ℕ} [NeZero N]
    (f g : ℝ → ℝ) (hq : q ∈ range M) (hcq : q.Coprime N)
    (hdiff : (p : ZMod N) ≠ (q : ZMod N)) (hneg : (p : ZMod N) ≠ -(q : ZMod N))
    (hf : ∀ m ∈ range M, m ≠ p → sampleValue M m f = 0)
    (hg : ∀ m ∈ range M, m ≠ q → sampleValue M m g = 0) :
    mixedArithmetic N M f g = 0 := by
  have hpq : p ≠ q := fun he => hdiff (congrArg (fun n : ℕ => (n : ZMod N)) he)
  have hd (m : ℕ) (hm : m ∈ range M) : sampleValue M m f * sampleValue M m g = 0 := by
    by_cases he : m = p
    · subst m; rw [hg p hm hpq, mul_zero]
    · rw [hf m hm he, zero_mul]
  have hclass (a : ZMod N) (ha : (p : ZMod N) ≠ a) : residueSample N M f a = 0 := by
    unfold residueSample
    apply sum_eq_zero
    intro m hm
    by_cases he : m = p
    · subst m; simp [ha]
    · simp [hf m hm he]
  rw [mixedArithmetic_single f g hq hcq hg hd, hclass q hdiff, hclass (-(q : ZMod N)) hneg,
    sub_self, mul_zero]

end LiLiuRemoteSamples

#print axioms LiLiuRemoteSamples.arithmetic_single_eq_zero_of_mod
#print axioms LiLiuRemoteSamples.mixedArithmetic_single_single_eq_zero
#print axioms LiLiuRemoteSamples.arithmetic_eq_zero_of_residue_support
