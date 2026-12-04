import RemoteRaisedFactorScale
import RemoteAsymmetricFactors

noncomputable section
open Filter Finset ConditionalGoldbach

namespace LiLiuRemoteSelberg

def boundedFactorColumn (R U V n : ℕ) :=
  ∑ b∈n.divisors.filter (fun b => V<b ∧ n/b≤U), vaughanColumn R b n

theorem first_factor_split {R U : ℕ} (hRU : R≤U) (V n : ℕ) :
    asymmetricColumn R V n-boundedFactorColumn R U V n=raisedColumnTail R U V n := by
  simp only [asymmetricColumn,boundedFactorColumn,raisedColumnTail,sum_filter,←sum_sub_distrib]
  apply sum_congr rfl fun b _ => ?_
  by_cases hcut : n/b≤U
  · simp [vaughanColumn,cutFactorColumn,hcut,not_lt.mpr hcut]
  · have hu := lt_of_not_ge hcut
    have hr := hRU.trans_lt hu
    simp [vaughanColumn,cutFactorColumn,hu,hr,hcut]

def boundedFactorForm {r : ℕ} (N : ℕ) (D δ ρ h c η : ℝ) (t : Fin r→ℝ) (z : EuclideanSpace ℂ (Fin r)) : ℝ :=
  let L := Real.log N
  let X := Real.exp (D*L)
  let M := ⌊X⌋₊
  let A := ⌊Real.exp ((1-h)*L)⌋₊
  let s (j : Fin r) := line (c/L) (t j)
  let R := factorCutoff N (h/4)
  let U := firstFactorCap N δ h η
  let V := ⌊Real.exp (h/8*L)⌋₊
  let row (p j : ℕ) := boundedFactorColumn R U V (j*N+p)-boundedFactorColumn R U V (j*N-p)
  weightedPrimeOff N D s z (longWindowWeight N A δ ρ h) -
    2*(midpointDiscrepancy N M A (longResidueCoeff X s z) (smoothPrimeRow X (c/L) t z)
      (shiftWindowEnvelope N M δ ρ h) row).re

theorem eventually_bounded_factor_transfer {D H δ ρ h c η a : ℝ} (hD : 1≤D) (hH : 0≤H) (hδ : 0<δ)
    (hρ : 0<ρ) (hh : 0<h) (hc : 0<c) (hη : 0<η) (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      ∀ r : ℕ, (r:ℝ)≤2*L^2 → ∀ t : Fin r→ℝ, (∀ j, |t j|≤H*L) → ∀ z : EuclideanSpace ℂ (Fin r),
        |weightedPrimeOff N D (fun j => line (c/L) (t j)) z (largeShiftWindowWeight N δ ρ h) -
          boundedFactorForm N D δ ρ h c η t z| ≤ a*‖z‖^2 := by
  filter_upwards [eventually_asymmetric_factor_transfer hD hH hδ hρ hh hc (half_pos ha),
    eventually_raised_factor_deletion (ρ:=ρ) hD hH hh hδ hc hη (show 0<a/4 by positivity)] with N hbase hsmall
  intro L r hr t ht z
  let X := Real.exp (D*L)
  let M := ⌊X⌋₊
  let A := ⌊Real.exp ((1-h)*L)⌋₊
  let R := factorCutoff N (h/4)
  let V := ⌊Real.exp (h/8*L)⌋₊
  let U := firstFactorCap N δ h η
  let s (j : Fin r) := line (c/L) (t j)
  let f := longResidueCoeff X s z
  let F := smoothPrimeRow X (c/L) t z
  let W := shiftWindowEnvelope N M δ ρ h
  let d (p j : ℕ) := asymmetricColumn R V (j*N+p)-asymmetricColumn R V (j*N-p)
  let b (p j : ℕ) := boundedFactorColumn R U V (j*N+p)-boundedFactorColumn R U V (j*N-p)
  let e := raisedFactorRow N R U V
  have hL : 0≤L := Real.log_natCast_nonneg _
  have hRU : R≤U := by
    apply (Nat.cast_le (α:=ℝ)).mp
    apply (Nat.floor_le (Real.exp_pos _).le).trans
    apply (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right _ hL)).trans (Nat.le_ceil _)
    linarith only [hδ,hη]
  have he (p j : ℕ) : d p j-b p j=e p j := by
    dsimp only [d,b,e,raisedFactorRow]
    linarith only [first_factor_split hRU V (j*N+p),first_factor_split hRU V (j*N-p)]
  have hid : midpointDiscrepancy N M A f F W d-midpointDiscrepancy N M A f F W b=midpointDiscrepancy N M A f F W e := by
    simp only [midpointDiscrepancy,←sum_sub_distrib]
    apply sum_congr rfl fun p _ => sum_congr rfl fun j _ => ?_
    rw [←he]; push_cast; ring
  have hreal := congrArg Complex.re hid
  rw [Complex.sub_re] at hreal
  have hdiff : asymmetricFactorForm N D δ ρ h c t z-boundedFactorForm N D δ ρ h c η t z=
      -(2*(midpointDiscrepancy N M A f F W e).re) := by
    change (weightedPrimeOff N D s z _-2*(midpointDiscrepancy N M A f F W d).re)-
      (weightedPrimeOff N D s z _-2*(midpointDiscrepancy N M A f F W b).re)=_
    linarith only [hreal]
  have hx := (Complex.abs_re_le_norm _).trans (hsmall V r hr t ht z)
  have hcost : |asymmetricFactorForm N D δ ρ h c t z-boundedFactorForm N D δ ρ h c η t z|≤a/2*‖z‖^2 := by
    rw [hdiff,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    change |(midpointDiscrepancy N M A f F W e).re| ≤ a/4*‖z‖^2 at hx
    linarith only [hx]
  exact (abs_sub_le _ (asymmetricFactorForm N D δ ρ h c t z) _).trans
    ((add_le_add (hbase r hr t ht z) hcost).trans_eq (by ring))

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.first_factor_split
#print axioms LiLiuRemoteSelberg.eventually_bounded_factor_transfer
