import RemoteReflectedPrimeError
import RemoteReflectedShiftSplit
import RemotePrimeIndicatorVariation
import RemoteShiftWindowVariation
import RemoteShiftVariationScale
import RemoteUnbalancedWindowGeometry

noncomputable section
open Filter Finset ConditionalGoldbach

namespace LiLiuRemoteSelberg

def longWindowWeight (N A : ℕ) (δ ρ h : ℝ) (p q : ℕ) : ℝ :=
  if A<p ∧ A<q then largeShiftWindowWeight N δ ρ h p q else 0

def primeImbalanceForm {r : ℕ} (N : ℕ) (D δ ρ h c : ℝ) (t : Fin r → ℝ)
    (z : EuclideanSpace ℂ (Fin r)) : ℝ :=
  let L := Real.log N
  let X := Real.exp (D*L)
  let M := ⌊X⌋₊
  let A := ⌊Real.exp ((1-h)*L)⌋₊
  let s (j : Fin r) := line (c/L) (t j)
  weightedPrimeOff N D s z (longWindowWeight N A δ ρ h) +
    2*(pureShiftImbalance N M A (longResidueCoeff X s z) (smoothPrimeRow X (c/L) t z)
      (shiftWindowEnvelope N M δ ρ h)).re

/-- In the short-leg part, a complete symmetric pair of primes cancels
after evaluation at the common midpoint. The comparison is uniform over
all coefficient vectors, with no arithmetic assumption on the conductor. -/
theorem eventually_prime_imbalance_transfer {D H δ ρ h c a : ℝ} (hD : 1≤D) (hH : 0≤H)
    (hδ : 0<δ) (hρ : 0<ρ) (hh : 0<h) (hc : 0<c) (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      ∀ r : ℕ, (r:ℝ)≤2*L^2 → ∀ t : Fin r → ℝ, (∀ j, |t j|≤H*L) →
      ∀ z : EuclideanSpace ℂ (Fin r),
        |weightedPrimeOff N D (fun j => line (c/L) (t j)) z (largeShiftWindowWeight N δ ρ h) -
          primeImbalanceForm N D δ ρ h c t z| ≤ a*‖z‖^2 := by
  let b := a/4
  have hb : 0<b := by dsimp only [b]; positivity
  filter_upwards [eventually_reflected_prime_error hD hH hh hc hb,
    eventually_reflected_shift_scale hD hh c, eventually_shift_window_factors hh hδ hρ,
    eventually_shift_variation_scale hD hh hb] with N herr hscale hfac hvar
  intro L r hr t ht z
  let X := Real.exp (D*L)
  let M := ⌊X⌋₊
  let A := ⌊Real.exp ((1-h)*L)⌋₊
  let s (j : Fin r) := line (c/L) (t j)
  let f := longResidueCoeff X s z
  let F := smoothPrimeRow X (c/L) t z
  let w := largeShiftWindowWeight N δ ρ h
  let W := shiftWindowEnvelope N M δ ρ h
  let B := (D+3)*L
  let C := ((r:ℝ)^2*B^2/Real.sqrt N)*‖z‖^2
  obtain ⟨hN,hL1,_,hAM,hshort,hlogs⟩ := hscale
  change 2*A<N at hshort
  have hL : 0<L := zero_lt_one.trans_le hL1
  have hX : 1<X := Real.one_lt_exp_iff.mpr (mul_pos (by linarith) hL)
  have hσ : 0≤c/L := div_nonneg hc.le hL.le
  have hB : 0≤B := by dsimp only [B]; positivity [zero_lt_one.trans_le hD]
  have hsplit := weighted_prime_off_split_short_shifts hN hshort D hAM s z w
    (largeShiftWindowWeight_comm N δ ρ h)
  have h₁ := herr r hr t ht z w (largeShiftWindowWeight_abs_le hL1 hδ hρ.le h)
  have hpoint (p : ℕ) (hp : p∈shortShiftPrimes N A) (j : ℕ) (hj : j∈Icc 1 (M+1)) :
      ‖f p‖*‖F (j*N)‖ ≤ C*(Real.sqrt p)⁻¹ := by
    obtain ⟨hpB,hjB,_,_⟩ := hlogs p (mem_filter.mp hp).1 j hj
    have hfp := short_row_norm hX hσ t z hpB
    have hF := smoothPrimeRow_norm_le hX hσ t z hjB
    have hNr : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
    have hjp : N ≤ j*N := by simpa only [one_mul] using Nat.mul_le_mul_right N (mem_Icc.mp hj).1
    have hrN := Real.sqrt_le_sqrt (Nat.cast_le.mpr hjp : (N:ℝ) ≤ (j*N:ℕ))
    have hF' : ‖F (j*N)‖ ≤ (r:ℝ)*‖z‖*B/Real.sqrt N := hF.trans
      (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hNr) hrN)
    have hh := mul_le_mul hfp hF' (norm_nonneg _) (by positivity)
    apply hh.trans_eq
    dsimp only [C,B,L]
    ring
  have h₂ := prime_indicator_variation_error (M:=M) hshort (show 0≤C by dsimp only [C]; positivity) f F w W
    (fun p hp j hj q hq => by
      have hpa := (mem_Icc.mp (mem_filter.mp hp).1).2
      have hp0 := (mem_Icc.mp (mem_filter.mp hp).1).1
      exact (hfac M p j q hp0 (by omega) (mem_Icc.mp hj).1 hq).trans (by
        dsimp only [primeFlag,W,shiftWindowEnvelope]; ring))
    (fun p hp => shift_window_envelope_variation hL hδ M p (M+1)
      (by have hpa := (mem_Icc.mp (mem_filter.mp hp).1).2; omega)) hpoint
  let raw := shortActualShifts N M A f w
  let mid := shortImbalance N M A f F w
  let pure := pureShiftImbalance N M A f F W
  change ‖raw-mid‖ ≤ b*‖z‖^2 at h₁
  change ‖mid-pure‖ ≤ 4*C*Real.sqrt A at h₂
  have hlim := mul_le_mul_of_nonneg_right (hvar r hr) (sq_nonneg ‖z‖)
  have h₂' : ‖mid-pure‖ ≤ b*‖z‖^2 := h₂.trans (by
    change 4*((r:ℝ)^2*B^2/Real.sqrt N)*Real.sqrt A*‖z‖^2 ≤ b*‖z‖^2 at hlim
    dsimp only [C]
    linarith only [hlim])
  have htri : ‖raw-pure‖ ≤ ‖raw-mid‖+‖mid-pure‖ := by
    simpa only [dist_eq_norm] using dist_triangle raw mid pure
  have hdiff := htri.trans (add_le_add h₁ h₂')
  have hre := (Complex.abs_re_le_norm (raw-pure)).trans hdiff
  change weightedPrimeOff N D s z w = weightedPrimeOff N D s z (longWindowWeight N A δ ρ h) +
    2*raw.re at hsplit
  change |weightedPrimeOff N D s z w - (weightedPrimeOff N D s z (longWindowWeight N A δ ρ h) +
    2*pure.re)| ≤ a*‖z‖^2
  rw [hsplit,show ∀ x y v : ℝ, x+2*y-(x+2*v)=2*(y-v) by intros; ring,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  rw [Complex.sub_re] at hre
  dsimp only [b] at hre
  linarith only [hre]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_prime_imbalance_transfer
