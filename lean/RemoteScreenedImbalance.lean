import RemoteFactorImbalance
import RemoteScreenedMobius

noncomputable section
open Filter Finset ConditionalGoldbach

namespace LiLiuRemoteSelberg

def ScreenFits (N : ℕ) (h : ℝ) (E : ℕ → Finset ℕ) : Prop :=
  ∀ p, (2:ℝ)^(E p).card ≤ Real.exp (h/8*Real.log N) ∧ ∀ d∈E p, 1<d ∧ 2*d≤N

def screenedFactorForm {r : ℕ} (N : ℕ) (D δ ρ h c : ℝ) (E : ℕ → Finset ℕ)
    (t : Fin r→ℝ) (z : EuclideanSpace ℂ (Fin r)) : ℝ :=
  let L := Real.log N
  let X := Real.exp (D*L)
  let M := ⌊X⌋₊
  let A := ⌊Real.exp ((1-h)*L)⌋₊
  let s (j : Fin r) := line (c/L) (t j)
  let R := factorCutoff N (h/2)
  weightedPrimeOff N D s z (longWindowWeight N A δ ρ h) -
    2*(midpointDiscrepancy N M A (longResidueCoeff X s z) (smoothPrimeRow X (c/L) t z)
      (shiftWindowEnvelope N M δ ρ h) (fun p j => screenedResidual R (E p) (j*N+p)-screenedResidual R (E p) (j*N-p))).re

theorem screened_midpoint_identity {N M A : ℕ} {h : ℝ} {E : ℕ → Finset ℕ}
    (hshort : 2*A<N) (hE : ScreenFits N h E) (R : ℕ) (f F : ℕ→ℂ) (W : ℕ→ℕ→ℝ) :
    pureShiftImbalance N M A f F W + midpointDiscrepancy N M A f F W
      (fun p j => screenedResidual R (E p) (j*N+p)-screenedResidual R (E p) (j*N-p)) =
      midpointDiscrepancy N M A f F W (fun p j => screenedMobius R (E p) (j*N+p)-screenedMobius R (E p) (j*N-p)) := by
  simp only [pureShiftImbalance,midpointDiscrepancy,←sum_add_distrib]
  apply sum_congr rfl fun p hp => sum_congr rfl fun j hj => ?_
  have hpa := (mem_Icc.mp (mem_filter.mp hp).1).2
  have hNj := le_mul_of_one_le_left (Nat.zero_le N) (mem_Icc.mp hj).1
  have hend (d : ℕ) (hd : d∈E p) : 1<d ∧ d<j*N-p ∧ d<j*N+p := by
    obtain ⟨h₁,h₂⟩ := (hE p).2 d hd
    omega
  have h₁ := screened_prime_split R (E p) (fun d hd => ⟨(hend d hd).1,(hend d hd).2.2⟩)
  have h₂ := screened_prime_split R (E p) (fun d hd => ⟨(hend d hd).1,(hend d hd).2.1⟩)
  rw [←h₁,←h₂]
  push_cast
  ring

theorem eventually_screened_imbalance_transfer {D H δ ρ h c a : ℝ} (hD : 1≤D) (hH : 0≤H)
    (hδ : 0<δ) (hρ : 0<ρ) (hh : 0<h) (hc : 0<c) (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      ∀ E : ℕ → Finset ℕ, ScreenFits N h E →
      ∀ r : ℕ, (r:ℝ)≤2*L^2 → ∀ t : Fin r→ℝ, (∀ j, |t j|≤H*L) →
      ∀ z : EuclideanSpace ℂ (Fin r),
        |weightedPrimeOff N D (fun j => line (c/L) (t j)) z (largeShiftWindowWeight N δ ρ h) -
          screenedFactorForm N D δ ρ h c E t z| ≤ a*‖z‖^2 := by
  filter_upwards [eventually_prime_imbalance_transfer hD hH hδ hρ hh hc (half_pos ha),
    eventually_midpoint_prefix_small (ρ:=ρ) hD hH hh hδ hc (show 0<a/4 by positivity),
    eventually_reflected_shift_scale hD hh c] with N hbase hpre hs
  intro L E hE r hr t ht z
  let X := Real.exp (D*L)
  let M := ⌊X⌋₊
  let A := ⌊Real.exp ((1-h)*L)⌋₊
  let R := factorCutoff N (h/2)
  let s (j : Fin r) := line (c/L) (t j)
  let f := longResidueCoeff X s z
  let F := smoothPrimeRow X (c/L) t z
  let W := shiftWindowEnvelope N M δ ρ h
  obtain ⟨_,hL1,_,_,hshort,_⟩ := hs
  have hL : 0<L := zero_lt_one.trans_le hL1
  have hR : (R:ℝ)≤Real.exp (h/8*L) := (Nat.floor_le (Real.exp_pos _).le).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      ((min_le_left ((h/2)/4) (1/8)).trans_eq (by ring)) hL.le))
  have h₁ := hbase r hr t ht z
  let sm (p j : ℕ) := screenedMobius R (E p) (j*N+p)-screenedMobius R (E p) (j*N-p)
  let sr (p j : ℕ) := screenedResidual R (E p) (j*N+p)-screenedResidual R (E p) (j*N-p)
  have h₂ := hpre r hr t ht z sm (by
    intro p hp J
    obtain ⟨hpa,_,hcop⟩ := mem_filter.mp hp
    have hb := (mem_Icc.mp hpa).2
    have hsum := screened_mobius_prefix hcop (by omega) R J (E p) (fun d hd => (Nat.zero_lt_one.trans ((hE p).2 d hd).1))
    apply hsum.trans ((mul_le_mul hR (hE p).1 (by positivity) (Real.exp_pos _).le).trans_eq ?_)
    rw [←Real.exp_add]; congr 1; dsimp only [L]; ring)
  have hid := congrArg Complex.re (screened_midpoint_identity (M:=M) hshort hE R f F W)
  change (pureShiftImbalance N M A f F W).re+(midpointDiscrepancy N M A f F W sr).re=
    (midpointDiscrepancy N M A f F W sm).re at hid
  have hx := (Complex.abs_re_le_norm _).trans h₂
  have hf : |primeImbalanceForm N D δ ρ h c t z-screenedFactorForm N D δ ρ h c E t z|≤(a/2)*‖z‖^2 := by
    change |(_+2*(pureShiftImbalance N M A f F W).re)-(_-2*(midpointDiscrepancy N M A f F W sr).re)|≤_
    have heq : weightedPrimeOff N D s z (longWindowWeight N A δ ρ h)+2*(pureShiftImbalance N M A f F W).re-
        (weightedPrimeOff N D s z (longWindowWeight N A δ ρ h)-2*(midpointDiscrepancy N M A f F W sr).re)=
        2*(midpointDiscrepancy N M A f F W sm).re := by linarith only [hid]
    rw [heq,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [hx]
  exact (abs_sub_le _ (primeImbalanceForm N D δ ρ h c t z) _).trans ((add_le_add h₁ hf).trans_eq (by ring))

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.screened_midpoint_identity
#print axioms LiLiuRemoteSelberg.eventually_screened_imbalance_transfer
