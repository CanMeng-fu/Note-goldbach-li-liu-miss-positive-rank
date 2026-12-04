import RemoteRieszCharacterGram
import ConditionalGoldbach.Proofs.Characters

noncomputable section
open ConditionalGoldbach LiLiuRemoteReflection Finset Complex
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

/-- The largest occupied residue-class mass bounds the odd-character norm.
The labels of the summands need only take unit values on the chosen support. -/
theorem odd_sample_sq_le_residue_mass {N : ℕ} [NeZero N] {ι : Type*} (S : Finset ι)
    (v : ι → ZMod N) (c : ι → ℂ) (w : ι → ℝ) {M : ℝ}
    (hu : ∀ n ∈ S, IsUnit (v n)) (hw : ∀ n ∈ S, ‖c n‖ ≤ w n)
    (hclass : ∀ a : ZMod N, IsUnit a → (∑ n ∈ S with v n=a, w n) ≤ M) :
    ‖oddSample (fun χ : Character N => ∑ n ∈ S, c n*χ (v n))‖^2 ≤ 2*M*∑ n ∈ S, w n := by
  classical
  let g := fun χ : Character N => ∑ n ∈ S, c n*χ (v n)
  have hφ : 0 < (N.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos _))
  have expand (χ : Character N) :
      g χ*conj (g χ) = ∑ n ∈ S, ∑ m ∈ S, c n*conj (c m)*(χ (v n)*conj (χ (v m))) := by
    simp only [g,map_sum,map_mul,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
    ring
  have hfull : (∑ χ : Character N, g χ*conj (g χ)) =
      ∑ n ∈ S, ∑ m ∈ S, if v m=v n then c n*conj (c m)*(N.totient:ℂ) else 0 := by
    simp_rw [expand]
    rw [sum_comm]
    apply sum_congr rfl fun n _ => ?_
    rw [sum_comm]
    apply sum_congr rfl fun m hm => ?_
    rw [←mul_sum,full_character_orthogonality _ _ (hu m hm)]
    by_cases h : v m=v n
    · simp [h]
    · simp [h,Ne.symm h]
  have hsum : (∑ χ : Character N, ‖g χ‖^2) ≤ (N.totient:ℝ)*M*∑ n ∈ S, w n := by
    have hreal := congrArg Complex.re hfull
    simp only [Complex.re_sum,Complex.mul_conj',←Complex.ofReal_pow,Complex.ofReal_re] at hreal
    rw [hreal,Finset.mul_sum]
    apply sum_le_sum fun n hn => ?_
    calc
      _ ≤ ∑ m ∈ S, if v m=v n then (N.totient:ℝ)*w n*w m else 0 := by
        apply sum_le_sum fun m hm => ?_
        by_cases he : v m=v n
        · simp only [ite_eq_left he]
          apply (Complex.re_le_norm _).trans
          rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_natCast]
          have hh := mul_le_mul_of_nonneg_right (mul_le_mul (hw n hn) (hw m hm) (norm_nonneg _)
            ((norm_nonneg _).trans (hw n hn))) hφ.le
          linarith only [hh]
        · simp [he]
      _ ≤ _ := by
        rw [←sum_filter,←mul_sum]
        have h := mul_le_mul_of_nonneg_left (hclass (v n) (hu n hn))
          (mul_nonneg hφ.le ((norm_nonneg _).trans (hw n hn)))
        linarith only [h]
  rw [oddSample_norm_sq]
  change 2/(N.totient:ℝ)*(∑ χ ∈ oddCharacters N, ‖g χ‖^2) ≤ _
  have hsub : (∑ χ ∈ oddCharacters N, ‖g χ‖^2) ≤ ∑ χ : Character N, ‖g χ‖^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  calc
    _ ≤ 2/(N.totient:ℝ)*((N.totient:ℝ)*M*∑ n ∈ S, w n) :=
      mul_le_mul_of_nonneg_left (hsub.trans hsum) (by positivity)
    _ = _ := by field_simp

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.odd_sample_sq_le_residue_mass
