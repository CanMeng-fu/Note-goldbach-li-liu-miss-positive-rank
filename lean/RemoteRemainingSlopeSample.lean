import RemoteImbalanceCommonSample
import RemoteSmallDeterminants
import RemoteRemainingSlopeCorrelation

noncomputable section
open Finset Filter ConditionalGoldbach

namespace LiLiuRemoteSelberg

/-- At a common height the only correlations needed for the short-leg family
energy are close in logarithmic frequency and have large cross-determinant. -/
theorem eventually_remaining_slope_sample {D h γ a : ℝ}
    (hD : 1≤D) (hh : 0<h) (hγ : 0<γ) (hγ' : γ≤Real.log 2) (ha : 0<a) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, let L := Real.log N
      let X := Real.exp (D*L)
      let M := ⌊X⌋₊
      let A := ⌊Real.exp ((1-h)*L)⌋₊
      let S := shortShiftPrimes N A ×ˢ Icc 1 (M+1)
      let T := ⌊(N:ℝ)/L^16⌋₊
      ∃ (d : ℝ) (n m : ℕ), 0<d ∧ 0<n ∧ (m:ℝ)*n*d≤K*L ∧
        ∀ r : ℕ, (r:ℝ)≤2*L^2 → ∀ σ : ℝ, 0≤σ →
        ∀ (t : Fin r → ℝ) (W : ℕ → ℕ → ℝ), (∀ p q, |W p q|≤1) →
        ∀ (s : ℕ) (Z : Fin s → EuclideanSpace ℂ (Fin r)),
          ∃ v : ℝ, 0≤v ∧ v≤K*L ∧
            (∑ i, ‖translatedPrimeImbalance N M A X σ t (Z i) W v‖^2) ≤
              (∑ i, (remainingSlopeCorrelation S (fun e => imbalanceHeightCoeff N X σ t (Z i) W e.1 e.2)
                N T γ d n m).re) + a*(∑ i, ‖Z i‖^4) := by
  have hb := half_pos ha
  obtain ⟨K,hK,hs⟩ := eventually_imbalance_common_sample hD hh hγ hb
  refine ⟨K,hK,?_⟩
  filter_upwards [hs,eventually_small_determinant_mass hD hh hb] with N hs hsmall
  intro L X M A S T
  obtain ⟨d,n,m,hd,hn,hmd,hs⟩ := hs
  refine ⟨d,n,m,hd,hn,hmd,?_⟩
  intro r hr σ hσ t W hW s Z
  obtain ⟨v,hv,hv',hF⟩ := hs r hr σ hσ t W hW s Z
  refine ⟨v,hv,hv',hF.trans ?_⟩
  let b (i : Fin s) (e : ℕ×ℕ) := imbalanceHeightCoeff N X σ t (Z i) W e.1 e.2
  let U (i : Fin s) := nearBoxCorrelation S (b i) (imbalanceFreq N) γ d n m
  let R (i : Fin s) := remainingSlopeCorrelation S (b i) N T γ d n m
  have hc (i : Fin s) : (U i).re ≤ (R i).re + (a/2)*‖Z i‖^4 := by
    have he : ‖U i-R i‖≤(a/2)*‖Z i‖^4 :=
      (remaining_slope_correlation_error S (b i) N T γ d n m hγ').trans (hsmall r hr σ hσ t (Z i) W hW)
    have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans he)).2
    rw [Complex.sub_re] at hre
    linarith only [hre]
  have hsum := sum_le_sum (s:=univ) (fun i _ => hc i)
  rw [sum_add_distrib,←mul_sum] at hsum
  change ∑ i, (U i).re + (a/2)*(∑ i, ‖Z i‖^4) ≤ ∑ i, (R i).re + a*(∑ i, ‖Z i‖^4)
  linarith only [hsum]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_remaining_slope_sample
