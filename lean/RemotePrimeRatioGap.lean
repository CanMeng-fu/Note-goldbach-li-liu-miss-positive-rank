import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace LiLiuRemoteSelberg

private theorem nat_log_gap {a b B d : ℕ} (ha : 0 < a) (hab : a < b) (hb : b ≤ B)
    (hd : d ≤ b-a) : (d:ℝ)/(B:ℝ) ≤ Real.log b-Real.log a := by
  have ha' : (0:ℝ) < a := Nat.cast_pos.mpr ha
  have hb' : (0:ℝ) < b := Nat.cast_pos.mpr (ha.trans hab)
  have hgap : (a:ℝ)+d ≤ b := by exact_mod_cast (by omega : a+d ≤ b)
  have hlog := Real.log_le_sub_one_of_pos (div_pos ha' hb')
  rw [Real.log_div ha'.ne' hb'.ne'] at hlog
  have hle : (a:ℝ)/b - 1 ≤ -((d:ℝ)/(b:ℝ)) := by
    field_simp
    linarith
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg d) hb' (Nat.cast_le.mpr hb)).trans
    (by linarith only [hlog,hle])

private theorem prime_ratio_log_gap_of_cross_congr {N M p q u v : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hu : u.Prime) (hv : v.Prime)
    (hpM : p ≤ M) (hqM : q ≤ M) (huM : u ≤ M) (hvM : v ≤ M)
    (hpq : p ≠ q) (hpairs : (p,q) ≠ (u,v)) (hcon : p*v ≡ u*q [MOD N]) :
    (N:ℝ)/(M:ℝ)^2 ≤ |(Real.log p-Real.log q)-(Real.log u-Real.log v)| := by
  have hcross : p*v ≠ u*q := by
    intro h
    have hd : p ∣ u*q := h ▸ dvd_mul_right p v
    rcases hp.dvd_mul.mp hd with hpu | hpq'
    · have he := (Nat.prime_dvd_prime_iff_eq hp hu).mp hpu
      subst u
      have hvq := Nat.eq_of_mul_eq_mul_left hp.pos h
      exact hpairs (Prod.ext rfl hvq.symm)
    · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpq')
  have hlog : (Real.log p-Real.log q)-(Real.log u-Real.log v) =
      Real.log (p*v:ℕ)-Real.log (u*q:ℕ) := by
    rw [Nat.cast_mul,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr hp.ne_zero)
      (Nat.cast_ne_zero.mpr hv.ne_zero),Real.log_mul (Nat.cast_ne_zero.mpr hu.ne_zero)
      (Nat.cast_ne_zero.mpr hq.ne_zero)]
    ring
  rw [hlog,←Nat.cast_pow]
  rcases lt_or_gt_of_ne hcross with h | h
  · apply le_abs.mpr (Or.inr ?_)
    have hg := nat_log_gap (B:=M^2) (Nat.mul_pos hp.pos hv.pos) h
      (by simpa [sq] using Nat.mul_le_mul huM hqM) (Nat.le_of_dvd (Nat.sub_pos_of_lt h) hcon.dvd')
    linarith only [hg]
  · exact (nat_log_gap (Nat.mul_pos hu.pos hq.pos) h (by simpa [sq] using Nat.mul_le_mul hpM hvM)
      (Nat.le_of_dvd (Nat.sub_pos_of_lt h) hcon.symm.dvd')).trans
      (le_abs_self _)

/-- Distinct ordered pairs of distinct primes up to M yield logarithmic
frequencies separated by at least the inverse square of M. -/
theorem prime_ratio_log_gap {M p q u v : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hu : u.Prime) (hv : v.Prime)
    (hpM : p ≤ M) (hqM : q ≤ M) (huM : u ≤ M) (hvM : v ≤ M)
    (hpq : p ≠ q) (_huv : u ≠ v) (hpairs : (p,q) ≠ (u,v)) :
    1/(M:ℝ)^2 ≤ |(Real.log p-Real.log q)-(Real.log u-Real.log v)| := by
  simpa using prime_ratio_log_gap_of_cross_congr (N:=1) hp hq hu hv hpM hqM huM hvM hpq hpairs
    (by simp only [Nat.ModEq,Nat.mod_one])

/-- Within either residue orientation modulo N the cross-product difference
is a nonzero multiple of N. -/
theorem prime_ratio_log_gap_same_sign {N M p q u v : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hu : u.Prime) (hv : v.Prime)
    (hpM : p ≤ M) (hqM : q ≤ M) (huM : u ≤ M) (hvM : v ≤ M)
    (hpq : p ≠ q) (_huv : u ≠ v) (hpairs : (p,q) ≠ (u,v))
    (hsign : ((p:ZMod N)=q ∧ (u:ZMod N)=v) ∨
      ((p:ZMod N)=-(q:ZMod N) ∧ (u:ZMod N)=-(v:ZMod N))) :
    (N:ℝ)/(M:ℝ)^2 ≤ |(Real.log p-Real.log q)-(Real.log u-Real.log v)| := by
  apply prime_ratio_log_gap_of_cross_congr hp hq hu hv hpM hqM huM hvM hpq hpairs
  apply (ZMod.natCast_eq_natCast_iff _ _ N).mp
  push_cast
  rcases hsign with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rw [h₁,h₂] <;> ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.prime_ratio_log_gap
#print axioms LiLiuRemoteSelberg.prime_ratio_log_gap_same_sign
