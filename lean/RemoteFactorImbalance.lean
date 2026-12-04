import RemoteMidpointPrefixScale
import RemoteMobiusImbalance

noncomputable section
open Filter Finset ConditionalGoldbach

namespace LiLiuRemoteSelberg

def factorCutoff (N : ℕ) (h : ℝ) := ⌊Real.exp (min (h/4) (1/8)*Real.log N)⌋₊

def factorRow (R N p j : ℕ) := factorResidual R (j*N+p)-factorResidual R (j*N-p)

def smallDivisorRow (R N p j : ℕ) := truncatedMobius R (j*N+p)-truncatedMobius R (j*N-p)

def factorImbalanceForm {r : ℕ} (N : ℕ) (D δ ρ h c : ℝ) (t : Fin r→ℝ) (z : EuclideanSpace ℂ (Fin r)) : ℝ :=
  let L := Real.log N
  let X := Real.exp (D*L)
  let M := ⌊X⌋₊
  let A := ⌊Real.exp ((1-h)*L)⌋₊
  let s (j : Fin r) := line (c/L) (t j)
  weightedPrimeOff N D s z (longWindowWeight N A δ ρ h) -
    2*(midpointDiscrepancy N M A (longResidueCoeff X s z) (smoothPrimeRow X (c/L) t z)
      (shiftWindowEnvelope N M δ ρ h) (factorRow (factorCutoff N h) N)).re

theorem actual_minus_factor_form {r : ℕ} (N : ℕ) (D δ ρ h c : ℝ) (t : Fin r→ℝ) (z : EuclideanSpace ℂ (Fin r)) :
    let L := Real.log N
    let X := Real.exp (D*L)
    let M := ⌊X⌋₊
    let A := ⌊Real.exp ((1-h)*L)⌋₊
    let s (j : Fin r) := line (c/L) (t j)
    primeImbalanceForm N D δ ρ h c t z-factorImbalanceForm N D δ ρ h c t z =
      2*(midpointDiscrepancy N M A (longResidueCoeff X s z) (smoothPrimeRow X (c/L) t z)
        (shiftWindowEnvelope N M δ ρ h) (smallDivisorRow (factorCutoff N h) N)).re := by
  intro L X M A s
  let f := longResidueCoeff X s z
  let F := smoothPrimeRow X (c/L) t z
  let W := shiftWindowEnvelope N M δ ρ h
  let R := factorCutoff N h
  have hid : pureShiftImbalance N M A f F W + midpointDiscrepancy N M A f F W (factorRow R N) =
      midpointDiscrepancy N M A f F W (smallDivisorRow R N) := by
    simp only [pureShiftImbalance,midpointDiscrepancy,←sum_add_distrib]
    apply sum_congr rfl fun p _ => sum_congr rfl fun j _ => ?_
    simp only [factorRow,smallDivisorRow,factorResidual,Complex.ofReal_mul,Complex.ofReal_sub]
    ring
  have hre := congrArg Complex.re hid
  rw [Complex.add_re] at hre
  dsimp only [primeImbalanceForm,factorImbalanceForm]
  change _+2*(pureShiftImbalance N M A f F W).re-(_-2*(midpointDiscrepancy N M A f F W (factorRow R N)).re)=_
  linarith only [hre]

theorem eventually_factor_imbalance_transfer {D H δ ρ h c a : ℝ} (hD : 1≤D) (hH : 0≤H)
    (hδ : 0<δ) (hρ : 0<ρ) (hh : 0<h) (hc : 0<c) (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      ∀ r : ℕ, (r:ℝ)≤2*L^2 → ∀ t : Fin r→ℝ, (∀ j, |t j|≤H*L) →
      ∀ z : EuclideanSpace ℂ (Fin r),
        |weightedPrimeOff N D (fun j => line (c/L) (t j)) z (largeShiftWindowWeight N δ ρ h) -
          factorImbalanceForm N D δ ρ h c t z| ≤ a*‖z‖^2 := by
  filter_upwards [eventually_prime_imbalance_transfer hD hH hδ hρ hh hc (half_pos ha),
    eventually_midpoint_prefix_small (ρ:=ρ) hD hH hh hδ hc (show 0<a/4 by positivity),
    eventually_reflected_shift_scale hD hh c] with N hbase hpre hs
  intro L r hr t ht z
  let R := factorCutoff N h
  obtain ⟨_,hL1,_,_,hshort,_⟩ := hs
  have hL : 0<L := zero_lt_one.trans_le hL1
  have hR : (R:ℝ)≤Real.exp (h/4*L) := (Nat.floor_le (Real.exp_pos _).le).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left ..) hL.le))
  have h₁ := hbase r hr t ht z
  have h₂ := hpre r hr t ht z (smallDivisorRow R N) (by
    intro p hp J
    obtain ⟨hpa,_,hcop⟩ := mem_filter.mp hp
    have hb := (mem_Icc.mp hpa).2
    exact (truncated_mobius_prefix hcop (by omega) R J).trans hR)
  have hid := actual_minus_factor_form N D δ ρ h c t z
  have hx := (Complex.abs_re_le_norm _).trans h₂
  have hf : |primeImbalanceForm N D δ ρ h c t z-factorImbalanceForm N D δ ρ h c t z|≤(a/2)*‖z‖^2 := by
    rw [hid,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith only [hx]
  exact (abs_sub_le _ (primeImbalanceForm N D δ ρ h c t z) _).trans ((add_le_add h₁ hf).trans_eq (by ring))

theorem eventually_factor_cutoff_cube {h : ℝ} (hh : 0<h) :
    ∀ᶠ N : ℕ in atTop, let R := factorCutoff N h
      1≤R ∧ 2*R^3<N := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have he := Real.tendsto_exp_atTop.comp (hl.const_mul_atTop (by norm_num : (0:ℝ)<5/8))
  filter_upwards [he.eventually_gt_atTop 2,hl.eventually_gt_atTop 0,eventually_ge_atTop (2:ℕ)] with N he hL hn
  intro R
  let L := Real.log N
  have hlp : 0<L := hL
  have hn' : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hup : (R:ℝ)≤Real.exp ((1/8)*L) := (Nat.floor_le (Real.exp_pos _).le).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_right ..) hlp.le))
  have hr : 1≤R := Nat.le_floor (by
    change (1:ℝ)≤Real.exp (min (h/4) (1/8)*L)
    exact Real.one_le_exp (mul_nonneg (le_min (by positivity) (by norm_num)) hlp.le))
  have hpow : 2*R^3<N := by
    have h₁ := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) R) hup 3
    have h₂ : (Real.exp ((1/8)*L))^3=Real.exp ((3/8)*L) := by rw [←Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [h₂] at h₁
    have h₃ := mul_lt_mul_of_pos_right (show 2<Real.exp ((5/8)*L) from he) (Real.exp_pos ((3/8)*L))
    rw [←Real.exp_add,show (5/8:ℝ)*L+(3/8)*L=L by ring,Real.exp_log hn'] at h₃
    exact_mod_cast (show 2*(R:ℝ)^3<N by linarith only [h₁,h₃])
  exact ⟨hr,hpow⟩

/-- A contributing reflected row has a nonzero endpoint with two factors
above the fixed power cutoff. -/
theorem eventually_factor_row_support {h : ℝ} (hh : 0<h) :
    ∀ᶠ N : ℕ in atTop, let R := factorCutoff N h
      1≤R ∧ ∀ p j : ℕ, 2*p<N → 0<j → factorRow R N p j≠0 →
        ∃ a b : ℕ, R<a ∧ R<b ∧ (j*N+p=a*b ∨ j*N-p=a*b) := by
  filter_upwards [eventually_factor_cutoff_cube hh] with N hs
  intro R
  obtain ⟨hr,hpow⟩ := hs
  change 2*R^3<N at hpow
  refine ⟨hr,?_⟩
  intro p j hp hj hw
  have hNj := le_mul_of_one_le_left (Nat.zero_le N) hj
  have hboth : R^3<j*N+p ∧ R^3<j*N-p := by omega
  by_cases hx : factorResidual R (j*N+p)=0
  · have hy : factorResidual R (j*N-p)≠0 := fun hy => hw (by simp [factorRow,hx,hy])
    obtain ⟨a,b,ha,hb,eq⟩ := factor_residual_support hr hboth.2 hy
    exact ⟨a,b,ha,hb,Or.inr eq⟩
  · obtain ⟨a,b,ha,hb,eq⟩ := factor_residual_support hr hboth.1 hx
    exact ⟨a,b,ha,hb,Or.inl eq⟩

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.actual_minus_factor_form
#print axioms LiLiuRemoteSelberg.eventually_factor_imbalance_transfer
#print axioms LiLiuRemoteSelberg.eventually_factor_cutoff_cube
#print axioms LiLiuRemoteSelberg.eventually_factor_row_support
