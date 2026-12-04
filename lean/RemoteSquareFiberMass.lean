import RemoteSquareResidueHarmonic
import Mathlib.Data.ZMod.Basic

open Finset

namespace LiLiuRemoteSelberg

/-- A square-congruence class contributes at most the single-residue mass
times its number of square roots modulo N. -/
theorem square_fiber_mass_le {N Y X : ℕ} [NeZero N] (hY : 1 ≤ Y) (hYX : Y ≤ X)
    (S : Finset ℕ) (hS : S ⊆ Icc Y X) (a : ZMod N) {R : ℝ}
    (hR : (((univ : Finset (ZMod N)).filter (fun t => t^2 = a)).card : ℝ) ≤ R) :
    (∑ n ∈ S.filter (fun n : ℕ => (n : ZMod N)^2 = a), Real.log X/(n:ℝ)) ≤
      R * Real.log X * (1/(Y:ℝ)+(1+Real.log X)/(N:ℝ)) := by
  let roots := (univ : Finset (ZMod N)).filter (fun t => t^2 = a)
  let A := S.filter (fun n : ℕ => (n : ZMod N)^2 = a)
  let D := 1/(Y:ℝ)+(1+Real.log X)/(N:ℝ)
  have hlog := Real.log_natCast_nonneg X
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have ha (n : ℕ) (hn : n ∈ A) : (n:ZMod N) ∈ roots :=
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hn).2⟩
  have hsingle (t : ZMod N) :
      ∑ n ∈ A.filter (fun n : ℕ => (n:ZMod N)=t), 1/(n:ℝ) ≤ D := by
    apply le_trans _ (residue_harmonic_le (NeZero.pos N) hY hYX t.val)
    apply sum_le_sum_of_subset_of_nonneg
    · intro n hn
      obtain ⟨hn,ht⟩ := mem_filter.mp hn
      exact mem_filter.mpr ⟨hS (mem_filter.mp hn).1,
        (ZMod.natCast_eq_natCast_iff' n t.val N).mp (ht.trans t.natCast_zmod_val.symm)⟩
    · intros
      positivity
  calc
    _ = ∑ t ∈ roots, ∑ n ∈ A.filter (fun n : ℕ => (n:ZMod N)=t), Real.log X/(n:ℝ) :=
      (sum_fiberwise_of_maps_to ha _).symm
    _ ≤ ∑ _t ∈ roots, Real.log X*D := by
      apply sum_le_sum
      intro t _
      convert mul_le_mul_of_nonneg_left (hsingle t) hlog using 1
      rw [mul_sum]
      apply sum_congr rfl
      intro n _
      ring
    _ = (roots.card:ℝ)*(Real.log X*D) := by simp
    _ ≤ R*(Real.log X*D) := mul_le_mul_of_nonneg_right hR (mul_nonneg hlog hD)
    _ = _ := by ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.square_fiber_mass_le
