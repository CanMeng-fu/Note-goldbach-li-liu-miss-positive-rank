import Mathlib

namespace LiLiuPositiveRank

def frozenLocalGRH (N : ℕ) : Prop :=
  ∀ (d : ℕ) (_ : NeZero d), d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
    ∀ z : ℂ, 0 < z.re → z.re < 1 → χ.LFunction z = 0 → z.re = 1/2

/-- Local GRH at divisors of N suffices for imprimitive characters in the strip. -/
theorem frozen_strip_nonvanishing {N : ℕ} [NeZero N] (hG : frozenLocalGRH N)
    (χ : DirichletCharacter ℂ N) {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 1/8) :
    χ.LFunction (1/2+s) ≠ 0 := by
  let z : ℂ := 1/2+s
  have hzre : z.re = 1/2+s.re := by simp [z]
  have hz0 : 0 < z.re := by linarith
  have hz1 : z.re < 1 := by linarith
  have hzone : z ≠ 1 := fun h => hz1.ne (by simp [h])
  let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hprim : χ.primitiveCharacter.LFunction z ≠ 0 := by
    intro hz
    have h := hG χ.conductor inferInstance χ.conductor_dvd_level χ.primitiveCharacter
      χ.primitiveCharacter_isPrimitive z hz0 hz1 hz
    linarith
  have hchange := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level
    χ.primitiveCharacter (.inr hzone)
  rw [χ.changeLevel_primitiveCharacter] at hchange
  change χ.LFunction z ≠ 0
  rw [hchange]
  apply mul_ne_zero hprim
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
  have hnorm : ‖(p : ℂ)^(-z)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos hprime.pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp1 (neg_neg_of_pos hz0)
  apply sub_ne_zero.mpr
  intro he
  have he' := congrArg norm he
  rw [norm_one, norm_mul] at he'
  have hb := mul_le_mul_of_nonneg_right (χ.primitiveCharacter.norm_le_one (p : ZMod χ.conductor))
    (norm_nonneg ((p : ℂ)^(-z)))
  linarith

end LiLiuPositiveRank
