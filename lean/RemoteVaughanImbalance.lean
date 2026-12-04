import RemoteFactorImbalance
import RemoteVaughanPrefix

noncomputable section
open Filter Finset ConditionalGoldbach

namespace LiLiuRemoteSelberg

def vaughanRemainder (R n : ℕ) := highVaughan R n/Real.log n+properPowerCorrection n

def vaughanImbalanceForm {r : ℕ} (N : ℕ) (D δ ρ h c : ℝ) (t : Fin r→ℝ) (z : EuclideanSpace ℂ (Fin r)) : ℝ :=
  let L := Real.log N
  let X := Real.exp (D*L)
  let M := ⌊X⌋₊
  let A := ⌊Real.exp ((1-h)*L)⌋₊
  let s (j : Fin r) := line (c/L) (t j)
  let R := factorCutoff N (h/4)
  weightedPrimeOff N D s z (longWindowWeight N A δ ρ h) -
    2*(midpointDiscrepancy N M A (longResidueCoeff X s z) (smoothPrimeRow X (c/L) t z)
      (shiftWindowEnvelope N M δ ρ h) (fun p j => vaughanRemainder R (j*N+p)-vaughanRemainder R (j*N-p))).re

/-- The short true-prime term can be replaced pointwise in the test vector
by a bilinear factor convolution and the explicitly retained power correction.
The normalized Type I pieces have vanishing total cost on the full grid. -/
theorem eventually_vaughan_imbalance_transfer {D H δ ρ h c a : ℝ} (hD : 1≤D) (hH : 0≤H)
    (hδ : 0<δ) (hρ : 0<ρ) (hh : 0<h) (hc : 0<c) (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      ∀ r : ℕ, (r:ℝ)≤2*L^2 → ∀ t : Fin r→ℝ, (∀ j, |t j|≤H*L) →
      ∀ z : EuclideanSpace ℂ (Fin r),
        |weightedPrimeOff N D (fun j => line (c/L) (t j)) z (largeShiftWindowWeight N δ ρ h) -
          vaughanImbalanceForm N D δ ρ h c t z| ≤ a*‖z‖^2 := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have he := Real.tendsto_exp_atTop.comp (hl.const_mul_atTop (show 0<h/8 by positivity))
  filter_upwards [eventually_prime_imbalance_transfer hD hH hδ hρ hh hc (half_pos ha),
    eventually_midpoint_prefix_small (ρ:=ρ) hD hH hh hδ hc (show 0<a/4 by positivity),
    eventually_reflected_shift_scale hD hh c,eventually_factor_cutoff_cube (show 0<h/4 by positivity),
    he.eventually_ge_atTop 5] with N hbase hpre hs hcube hfive
  intro L r hr t ht z
  let X := Real.exp (D*L)
  let M := ⌊X⌋₊
  let A := ⌊Real.exp ((1-h)*L)⌋₊
  let R := factorCutoff N (h/4)
  let s (j : Fin r) := line (c/L) (t j)
  let f := longResidueCoeff X s z
  let F := smoothPrimeRow X (c/L) t z
  let W := shiftWindowEnvelope N M δ ρ h
  obtain ⟨hn,hL1,_,_,hshort,_⟩ := hs
  have hA : 2*A<N := hshort
  have hL : 0<L := zero_lt_one.trans_le hL1
  obtain ⟨hrpos,hcube⟩ := hcube
  change 2*R^3<N at hcube
  have hR3 : R≤R^3 := Nat.le_self_pow (by decide) R
  have hR : (R:ℝ)≤Real.exp (h/16*L) := (Nat.floor_le (Real.exp_pos _).le).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ((min_le_left ((h/4)/4) (1/8)).trans_eq (by ring)) hL.le))
  have hprice : 5*(R:ℝ)^2≤Real.exp (h/4*L) := by
    have hb := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) R) hR 2
    rw [←Real.exp_nat_mul,show ((2:ℕ):ℝ)*(h/16*L)=h/8*L by push_cast; ring] at hb
    have hmul := mul_le_mul (show 5≤Real.exp (h/8*L) from hfive) hb (sq_nonneg (R:ℝ)) (Real.exp_pos _).le
    apply hmul.trans_eq
    rw [←Real.exp_add]; congr 1; ring
  let sm (p j : ℕ) := lowDivisorModel R (j*N+p)-lowDivisorModel R (j*N-p)
  let sr (p j : ℕ) := vaughanRemainder R (j*N+p)-vaughanRemainder R (j*N-p)
  have hb := hbase r hr t ht z
  have h₂ := hpre r hr t ht z sm (by
    intro p hp J
    obtain ⟨hpa,_,hcop⟩ := mem_filter.mp hp
    have hpA := (mem_Icc.mp hpa).2
    exact (low_vaughan_prefix hcop (by omega) hn hrpos (by omega) J).trans hprice)
  have hid : pureShiftImbalance N M A f F W+midpointDiscrepancy N M A f F W sr=midpointDiscrepancy N M A f F W sm := by
    simp only [pureShiftImbalance,midpointDiscrepancy,←sum_add_distrib]
    apply sum_congr rfl fun p hp => sum_congr rfl fun j hj => ?_
    have hpa := (mem_Icc.mp (mem_filter.mp hp).1).2
    change p≤A at hpa
    have hNj := le_mul_of_one_le_left (Nat.zero_le N) (mem_Icc.mp hj).1
    have h₁ := ordinary_vaughan_split (n:=j*N+p) (R:=R) (by omega) (by omega)
    have h₂ := ordinary_vaughan_split (n:=j*N-p) (R:=R) (by omega) (by omega)
    simp only [sr,sm,vaughanRemainder,←h₁,←h₂]
    push_cast; ring
  have hreal := congrArg Complex.re hid
  rw [Complex.add_re] at hreal
  have hx := (Complex.abs_re_le_norm _).trans h₂
  have hf : |primeImbalanceForm N D δ ρ h c t z-vaughanImbalanceForm N D δ ρ h c t z|≤(a/2)*‖z‖^2 := by
    change |(_+2*(pureShiftImbalance N M A f F W).re)-(_-2*(midpointDiscrepancy N M A f F W sr).re)|≤_
    have heq : weightedPrimeOff N D s z (longWindowWeight N A δ ρ h)+2*(pureShiftImbalance N M A f F W).re-
        (weightedPrimeOff N D s z (longWindowWeight N A δ ρ h)-2*(midpointDiscrepancy N M A f F W sr).re)=
        2*(midpointDiscrepancy N M A f F W sm).re := by linarith only [hreal]
    rw [heq,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [hx]
  exact (abs_sub_le _ (primeImbalanceForm N D δ ρ h c t z) _).trans ((add_le_add hb hf).trans_eq (by ring))

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_vaughan_imbalance_transfer
