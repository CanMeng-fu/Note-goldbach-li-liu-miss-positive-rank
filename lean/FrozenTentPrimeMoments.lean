import RemoteTentPowerScale

noncomputable section
open Finset Filter MeasureTheory
open ConditionalGoldbach LiLiuPositiveRank
namespace LiLiuRemotePrefix

/-- Removing all higher prime powers fits this one strict squared margin. -/
theorem fixed_window_margin : ∃ M₀ : ℕ, ∀ {N d A m J h n : ℕ} {δ : ℝ},
    M₀ ≤ d*N → 0<A → A+m<d*N → 0<J → J ≤ n → n*(2*h) ≤ m →
    (289/256:ℝ)*(((2*h:ℕ):ℝ)*variancePrice N d J)<δ →
    0<δ ∧ Real.sqrt (((2*h:ℕ):ℝ)*variancePrice N d J)+(h:ℝ)*windowPowerMass A (n*(2*h))<Real.sqrt δ := by
  obtain ⟨M₀,hab⟩ := eventually_power_absorbed
  refine ⟨M₀,?_⟩
  intro N d A m J h n δ hM hA hend hJ hJn hlen hsq
  have herr := hab hM hA hend hJ hJn hlen
  let X := ((2*h:ℕ):ℝ)*variancePrice N d J
  have hX : 0 ≤ X := mul_nonneg (Nat.cast_nonneg _) (variancePrice_nonneg N d J)
  change (289/256:ℝ)*X<δ at hsq
  refine ⟨(mul_nonneg (by norm_num) hX).trans_lt hsq,?_⟩
  have hroot : (17/16:ℝ)*Real.sqrt X < Real.sqrt δ := by
    apply (Real.lt_sqrt (by positivity : 0 ≤ (17/16:ℝ)*Real.sqrt X)).mpr
    rw [mul_pow,Real.sq_sqrt hX]
    norm_num at hsq ⊢
    exact hsq
  change (h:ℝ)*windowPowerMass A (n*(2*h)) ≤ (1/16:ℝ)*Real.sqrt X at herr
  change Real.sqrt X+_ < _
  linarith only [herr,hroot]

/-- Only true-prime moments remain. The universal factor 289/256 pays for
all higher prime powers, independent of N, the degree of the endpoint,
the occupied length, and the number of blocks. -/
theorem frozen_of_prime_moments_fixed_margin
    (supply : ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Even N → Real.exp 10<(N:ℝ) → frozenLocalGRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N ≤ (∫ u : ℝ,mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*(k:ℝ)) →
      ∃ (d A m J h n : ℕ) (δ : ℝ), 0<A ∧ A+m<d*N ∧ 0<J ∧ J ≤ d ∧ 0<h ∧ n*(2*h) ≤ m ∧
        (289/256:ℝ)*(((2*h:ℕ):ℝ)*variancePrice N d J)<δ ∧
        let E : Matrix (ZMod N) (Fin n) ℝ := fun v a => primeContrastRow N A h n a v
        let G := E.conjTranspose*E
        let t := G.trace
        let q := ∑ i,∑ j,G i j^2
        (n:ℝ)*δ<t ∧ ((k+J-1:ℕ):ℝ)*(q-2*δ*t+(n:ℝ)*δ^2)<(t-(n:ℝ)*δ)^2) :
    LiLiuFrozenReduction.Goal := by
  classical
  obtain ⟨M₀,hab⟩ := fixed_window_margin
  apply frozen_of_gram_window_power_mass
  filter_upwards [supply,eventually_ge_atTop M₀] with N hs hN
  intro inst he hl hg k hc
  obtain ⟨d,A,m,J,h,n,δ,hA,hend,hJ,hJd,hh,hlen,hsq,ht,hq⟩ := hs he hl hg hc
  let E : Matrix (ZMod N) (Fin n) ℝ := fun v a => primeContrastRow N A h n a v
  have hc' := gram_moment_count (m:=k+J) E δ (by omega) ht hq
  obtain ⟨W,hW,hfloor⟩ := gram_subspace_of_count E δ hc'
  have hr := Submodule.finrank_le W
  rw [Module.finrank_fin_fun] at hr
  have hM : M₀ ≤ d*N := hN.trans (Nat.le_mul_of_pos_left N (hJ.trans_le hJd))
  obtain ⟨hδ,hmargin⟩ := hab hM hA hend hJ (show J ≤ n by omega) hlen hsq
  exact ⟨d,A,m,J,h,n,δ,W,hA,hend,hJ,hJd,hh,hW,hlen,hδ,hmargin,hfloor⟩

end LiLiuRemotePrefix
#print axioms LiLiuRemotePrefix.fixed_window_margin
#print axioms LiLiuRemotePrefix.frozen_of_prime_moments_fixed_margin
