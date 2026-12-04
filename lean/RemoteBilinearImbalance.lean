import RemoteVaughanImbalance
import RemoteMidpointPowerCorrection

noncomputable section
open Filter Finset ConditionalGoldbach

namespace LiLiuRemoteSelberg

def bilinearImbalanceForm {r : ℕ} (N : ℕ) (D δ ρ h c : ℝ) (t : Fin r→ℝ) (z : EuclideanSpace ℂ (Fin r)) : ℝ :=
  let L := Real.log N
  let X := Real.exp (D*L)
  let M := ⌊X⌋₊
  let A := ⌊Real.exp ((1-h)*L)⌋₊
  let s (j : Fin r) := line (c/L) (t j)
  let R := factorCutoff N (h/4)
  let b (n : ℕ) := highVaughan R n/Real.log n
  weightedPrimeOff N D s z (longWindowWeight N A δ ρ h) -
    2*(midpointDiscrepancy N M A (longResidueCoeff X s z) (smoothPrimeRow X (c/L) t z)
      (shiftWindowEnvelope N M δ ρ h) (fun p j => b (j*N+p)-b (j*N-p))).re

theorem eventually_bilinear_imbalance_transfer {D H δ ρ h c a : ℝ} (hD : 1≤D) (hH : 0≤H)
    (hδ : 0<δ) (hρ : 0<ρ) (hh : 0<h) (hc : 0<c) (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      ∀ r : ℕ, (r:ℝ)≤2*L^2 → ∀ t : Fin r→ℝ, (∀ j, |t j|≤H*L) → ∀ z : EuclideanSpace ℂ (Fin r),
        |weightedPrimeOff N D (fun j => line (c/L) (t j)) z (largeShiftWindowWeight N δ ρ h) -
          bilinearImbalanceForm N D δ ρ h c t z| ≤ a*‖z‖^2 := by
  filter_upwards [eventually_vaughan_imbalance_transfer hD hH hδ hρ hh hc (half_pos ha),
    eventually_midpoint_power_correction (ρ:=ρ) hD hh hδ hc (show 0<a/4 by positivity)] with N hbase hcorr
  intro L r hr t ht z
  let X := Real.exp (D*L)
  let M := ⌊X⌋₊
  let A := ⌊Real.exp ((1-h)*L)⌋₊
  let R := factorCutoff N (h/4)
  let s (j : Fin r) := line (c/L) (t j)
  let f := longResidueCoeff X s z
  let F := smoothPrimeRow X (c/L) t z
  let W := shiftWindowEnvelope N M δ ρ h
  let pwr (p j : ℕ) := properPowerCorrection (j*N+p)-properPowerCorrection (j*N-p)
  let bil (p j : ℕ) := highVaughan R (j*N+p)/Real.log (j*N+p:ℕ)-highVaughan R (j*N-p)/Real.log (j*N-p:ℕ)
  let v (p j : ℕ) := vaughanRemainder R (j*N+p)-vaughanRemainder R (j*N-p)
  have heq : midpointDiscrepancy N M A f F W bil+midpointDiscrepancy N M A f F W pwr=midpointDiscrepancy N M A f F W v := by
    simp only [midpointDiscrepancy,←sum_add_distrib]
    apply sum_congr rfl fun p _ => sum_congr rfl fun j _ => ?_
    simp only [bil,pwr,v,vaughanRemainder,Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_add]; ring
  have hreal := congrArg Complex.re heq
  rw [Complex.add_re] at hreal
  have hb := hbase r hr t ht z
  have h₂ := (Complex.abs_re_le_norm _).trans (hcorr r hr t z)
  have hdiff : vaughanImbalanceForm N D δ ρ h c t z-bilinearImbalanceForm N D δ ρ h c t z=
      -(2*(midpointDiscrepancy N M A f F W pwr).re) := by
    change (weightedPrimeOff N D s z _-2*(midpointDiscrepancy N M A f F W v).re)-
      (weightedPrimeOff N D s z _-2*(midpointDiscrepancy N M A f F W bil).re)=_
    linarith only [hreal]
  have hcost : |vaughanImbalanceForm N D δ ρ h c t z-bilinearImbalanceForm N D δ ρ h c t z|≤a/2*‖z‖^2 := by
    rw [hdiff,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [h₂]
  exact (abs_sub_le _ (vaughanImbalanceForm N D δ ρ h c t z) _).trans ((add_le_add hb hcost).trans_eq (by ring))

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_bilinear_imbalance_transfer
