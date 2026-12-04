import RemoteProductPerronHinge
import RemotePrimeRatioExpansion
import RemoteLargePrimeEnergy

noncomputable section
open ConditionalGoldbach Finset Complex LiLiuRemoteReflection
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

private theorem odd_residue_pair_bound {N : ℕ} [NeZero N] (he : Even N) (hN : 4 ≤ N)
    (S : Finset ℕ) (a b : ℕ → ℂ) :
    let sample := fun f : ℕ → ℂ => oddSample (fun χ : Character N => ∑ n ∈ S, f n * χ n)
    ‖∑ p ∈ S, ∑ q ∈ S, a p * conj (b q) * residueSign N p q‖ ≤ ‖sample a‖ * ‖sample b‖ := by
  classical
  intro sample
  let g (f : ℕ → ℂ) (χ : Character N) := ∑ n ∈ S, f n * χ n
  let α : ℝ := 2/(N.totient:ℝ)
  have hroot : ((Real.sqrt α : ℂ))^2 = (α:ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by dsimp [α]; positivity)]
  have hinner : inner ℂ (sample b) (sample a) =
      (α:ℂ) * ∑ χ ∈ oddCharacters N, g a χ * conj (g b χ) := by
    rw [PiLp.inner_apply, ← sum_coe_sort (oddCharacters N) (fun χ => g a χ * conj (g b χ)), mul_sum]
    apply sum_congr rfl fun χ _ => ?_
    change inner ℂ ((Real.sqrt α:ℂ)*g b χ.val) ((Real.sqrt α:ℂ)*g a χ.val) = _
    rw [RCLike.inner_apply, map_mul, Complex.conj_ofReal, ← hroot]
    ring
  have hpair := LiLiuRemoteRiesz.odd_character_gram_residues N he hN S a b
  change (2/(N.totient:ℂ)) * (∑ χ ∈ oddCharacters N, g a χ * conj (g b χ)) = _ at hpair
  have halpha : (α : ℂ) = 2/(N.totient:ℂ) := by simp [α]
  rw [← hpair, ← halpha, ← hinner, mul_comm]
  exact norm_inner_le_norm ..

theorem product_twisted_rows_le {N r : ℕ} [NeZero N] (he : Even N) (hN : 4 ≤ N)
    (D u y : ℝ) (t : Fin r → ℝ) (z : EuclideanSpace ℂ (Fin r)) :
    let L := Real.log N
    let X := Real.exp (D*L)
    let S := (range (⌊X⌋₊+1)).filter (largePrimeAt N)
    let a := longResidueCoeff X (fun j => line (u/L) (t j)) z
    ‖∑ p ∈ S, ∑ q ∈ S, a p * conj (a q) * residueSign N p q *
      productPhase y ((Real.log p + Real.log q)/L)‖ ≤
      ‖∑ j, z j • oddSample (largePrimeLongSample N D (line (u/L) (t j - 2*Real.pi*y/L)))‖ *
      ‖∑ j, z j • oddSample (largePrimeLongSample N D (line (u/L) (t j + 2*Real.pi*y/L)))‖ := by
  classical
  intro L X S a
  let ω := 2*Real.pi*y/L
  let col (v : ℝ) (j : Fin r) := line (u/L) (t j+v)
  let A (v : ℝ) := longResidueCoeff X (col v) z
  have hshift (v : ℝ) (n : ℕ) (hn : 0<n) : A v n = a n * heightPhase (-Real.log n) v := by
    have hadd (j : Fin r) : col v j = line (u/L) (t j) + (v:ℂ)*I := by
      simp only [col,line,Complex.ofReal_add]; ring
    simp only [A,a,synthesis_column,hadd,translated_column X _ _ hn, sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  have hphase (p q : ℕ) :
      productPhase y ((Real.log p+Real.log q)/L) =
        heightPhase (-Real.log p) (-ω) * conj (heightPhase (-Real.log q) ω) := by
    unfold productPhase heightPhase
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    dsimp only [ω]
    push_cast
    ring
  have hp (p : ℕ) (h : p ∈ S) : 0<p := (mem_filter.mp h).2.1.pos
  have hpair : (∑ p ∈ S, ∑ q ∈ S, a p * conj (a q) * residueSign N p q *
      productPhase y ((Real.log p+Real.log q)/L)) =
      ∑ p ∈ S, ∑ q ∈ S, A (-ω) p * conj (A ω q) * residueSign N p q := by
    refine sum_congr rfl fun p h₁ => sum_congr rfl fun q h₂ => ?_
    rw [hshift _ _ (hp p h₁), hshift _ _ (hp q h₂), hphase, map_mul]
    ring
  let g (v : ℝ) (χ : Character N) := ∑ p ∈ S, A v p * χ p
  have hpoly (v : ℝ) (χ : Character N) : g v χ =
      ∑ j, z j * ∑ n ∈ S, longColumnCoeff X (col v j) n * χ n := by
    simp only [g,A,synthesis_column,mul_sum,sum_mul]
    rw [sum_comm (s := S)]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hsample (v : ℝ) :
      (∑ j, z j • oddSample (largePrimeLongSample N D (col v j))) = -oddSample (g v) := by
    ext χ
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    change (∑ j, z j * ((Real.sqrt (2/(N.totient:ℝ)):ℂ) *
      (-(∑ n ∈ S, longColumnCoeff X (col v j) n*χ.val n)))) =
        -((Real.sqrt (2/(N.totient:ℝ)):ℂ) * g v χ.val)
    rw [hpoly,mul_sum,←sum_neg_distrib]
    exact sum_congr rfl fun _ _ => by ring
  simp only [sub_eq_add_neg]
  change _ ≤ ‖∑ j, z j • oddSample (largePrimeLongSample N D (col (-ω) j))‖ *
    ‖∑ j, z j • oddSample (largePrimeLongSample N D (col ω j))‖
  rw [hpair,hsample,hsample,norm_neg,norm_neg]
  exact odd_residue_pair_bound he hN S (A (-ω)) (A ω)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.product_twisted_rows_le
