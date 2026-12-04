import RemoteMellinArithmeticMean
import RemoteMellinCharacterFactors

noncomputable section
open Finset ConditionalGoldbach Complex
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

/-- Multiplicity of a residue class controls the complete character
mean square for arbitrary coefficients on an integer interval. -/
theorem character_synthesis_mean {N B : ℕ} [NeZero N] (S : Finset ℕ) (hS : ∀ n∈S,n≤B)
    (f : ℕ→ℂ) :
    (∑ χ : Character N,‖∑ n∈S,conj (χ n)*f n‖^2)≤
      (N.totient:ℝ)*((B/N+1:ℕ):ℝ)*∑ n∈S,‖f n‖^2 := by
  let E (x : ZMod N) := S.filter (fun n : ℕ => (n:ZMod N)=x)
  let A (x : ZMod N) := ∑ n∈E x,f n
  have regroup (χ : Character N) : (∑ n∈S,conj (χ n)*f n)=∑ x : ZMod N,conj (χ x)*A x := by
    simp only [A,E,mul_sum,sum_filter,mul_ite,mul_zero]
    rw [sum_comm]; simp
  let T := (univ : Finset (ZMod N)).filter IsUnit
  have hrest (χ : Character N) : (∑ x : ZMod N,conj (χ x)*A x)=∑ x∈T,conj (χ x)*A x := by
    symm; apply sum_subset (filter_subset ..)
    intro x _ hx
    have hnu : ¬IsUnit x := by simpa [T] using hx
    simp [χ.map_nonunit hnu]
  have heq : (∑ χ : Character N,‖∑ x∈T,conj (χ x)*A x‖^2)=(N.totient:ℝ)*∑ x∈T,‖A x‖^2 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast]
    have hs (x : ℂ) : ((‖x‖^2:ℝ):ℂ)=x*conj x := by rw [Complex.mul_conj']; simp
    simp only [hs,map_sum,map_mul,Complex.conj_conj,mul_sum,sum_mul]
    rw [sum_comm]; apply sum_congr rfl fun x hx => ?_
    rw [sum_comm]
    have row (y : ZMod N) : (∑ χ : Character N,conj (χ y)*A y*(χ x*conj (A x)))=
        (if x=y then (N.totient:ℂ) else 0)*(A y*conj (A x)) := by
      by_cases hy : IsUnit y
      · rw [←full_character_orthogonality x y hy,sum_mul]
        apply sum_congr rfl fun χ _ => ?_; ring
      · have hneq : x≠y := fun h => hy (h ▸ (mem_filter.mp hx).2)
        simp [fun χ : Character N => χ.map_nonunit hy,hneq]
    simp only [row,ite_mul,zero_mul,sum_ite_eq,ite_eq_left hx]
  have card (x : ZMod N) : (E x).card≤B/N+1 := progression_product_count x (E x)
    (fun n hn => ⟨hS n (mem_filter.mp hn).1,(mem_filter.mp hn).2⟩)
  have hA (x : ZMod N) : ‖A x‖^2≤((B/N+1:ℕ):ℝ)*∑ n∈E x,‖f n‖^2 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le ..) 2).trans
    exact (sq_sum_le_card_mul_sum_sq ..).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card x)) (by positivity))
  simp_rw [regroup,hrest]
  rw [heq,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => by positivity)).trans
  apply (sum_le_sum (fun x _ => hA x)).trans_eq
  rw [←mul_sum]; congr 1
  simp only [E,sum_filter]; rw [sum_comm]; simp

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.character_synthesis_mean
