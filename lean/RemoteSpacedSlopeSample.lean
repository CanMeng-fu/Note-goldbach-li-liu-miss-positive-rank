import RemoteActualSlopeSample
import RemoteSpacedSlopeCorrelation

noncomputable section
open Finset Filter ConditionalGoldbach

namespace LiLiuRemoteSelberg

/-- A common height for the original short-prime quadratic forms. The remaining
signed covariance omits near-equal shifts in both orders. -/
theorem eventually_spaced_slope_sample {D H δ ρ h c γ a : ℝ}
    (hD : 1≤D) (hH : 0≤H) (hδ : 0<δ) (hρ : 0<ρ) (hh : 0<h) (hc : 0<c)
    (hγ : 0<γ) (hγ' : γ≤Real.log 2) (ha : 0<a) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, let L := Real.log N
      let X := Real.exp (D*L)
      let M := ⌊X⌋₊
      let A := ⌊Real.exp ((1-h)*L)⌋₊
      let S := shortShiftPrimes N A ×ˢ Icc 1 (M+1)
      let T := ⌊(N:ℝ)/L^16⌋₊
      let W := shiftWindowEnvelope N M δ ρ h
      ∃ (d : ℝ) (n m : ℕ), 0<d ∧ 0<n ∧ (m:ℝ)*n*d≤K*L ∧
        ∀ r : ℕ, (r:ℝ)≤2*L^2 → ∀ t : Fin r → ℝ, (∀ i, abs (t i)≤H*L) →
        ∀ (s : ℕ) (Z : Fin s → EuclideanSpace ℂ (Fin r)),
          ∃ v : ℝ, 0≤v ∧ v≤K*L ∧
            let sv (i : Fin r) := line (c/L) (t i+v);
            (∑ i, (weightedPrimeOff N D sv (Z i) (largeShiftWindowWeight N δ ρ h) -
              weightedPrimeOff N D sv (Z i) (longWindowWeight N A δ ρ h))^2) ≤
              8*(∑ i, (spacedSlopeCorrelation S (fun e => imbalanceHeightCoeff N X (c/L) t (Z i) W e.1 e.2)
                N T γ d n m).re) + a*(∑ i, ‖Z i‖^4) := by
  let η := a/32
  have hη : 0<η := by dsimp only [η]; positivity
  obtain ⟨K,hK,hactual⟩ := eventually_actual_slope_sample hD hH hδ hρ hh hc hγ hγ' hη
  refine ⟨K,hK,?_⟩
  filter_upwards [hactual,eventually_neighboring_shift_mass hD hh hη,
    eventually_ge_atTop (2:ℕ)] with N hactual hmass hN
  intro L X M A S T W
  obtain ⟨d,n,m,hd,hn,hmd,hactual⟩ := hactual
  refine ⟨d,n,m,hd,hn,hmd,?_⟩
  intro r hr t ht s Z
  obtain ⟨v,hv,hv',hQ⟩ := hactual r hr t ht s Z
  refine ⟨v,hv,hv',?_⟩
  let b (i : Fin s) (e : ℕ×ℕ) := imbalanceHeightCoeff N X (c/L) t (Z i) W e.1 e.2
  let P (i : Fin s) := remainingSlopeCorrelation S (b i) N T γ d n m
  let Q (i : Fin s) := spacedSlopeCorrelation S (b i) N T γ d n m
  have hL : 0<L := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hdiff (i : Fin s) : (P i).re ≤ (Q i).re+2*η*‖Z i‖^4 := by
    have h₁ := spaced_slope_correlation_error S (b i) N T γ d n m hγ'
    have h₂ := hmass r hr (c/L) (div_nonneg hc.le hL.le) t (Z i) W (shift_window_envelope_abs_le hδ N M ρ h)
    have hb := (Complex.re_le_norm (P i-Q i)).trans (h₁.trans (mul_le_mul_of_nonneg_left h₂ (by norm_num)))
    rw [Complex.sub_re] at hb
    linarith only [hb]
  have ham := sum_le_sum (s:=univ) (fun i _ => hdiff i)
  rw [sum_add_distrib,←mul_sum] at ham
  apply hQ.trans
  change 8*(∑ i,(P i).re)+η*(∑ i, ‖Z i‖^4) ≤ 8*(∑ i,(Q i).re)+a*(∑ i,‖Z i‖^4)
  have hnon : 0≤∑ i,‖Z i‖^4 := sum_nonneg (fun _ _ => by positivity)
  have hcst : 17*η≤a := by dsimp only [η]; linarith
  linarith only [ham,mul_le_mul_of_nonneg_right hcst hnon]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_spaced_slope_sample
