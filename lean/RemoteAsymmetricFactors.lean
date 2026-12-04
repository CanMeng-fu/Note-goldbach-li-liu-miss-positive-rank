import RemoteSparseVaughanColumns

noncomputable section
open Filter Finset ConditionalGoldbach

namespace LiLiuRemoteSelberg

def asymmetricColumn (R V n : ℕ) := ∑ b∈n.divisors.filter (fun b => V<b),vaughanColumn R b n

theorem asymmetric_factor_identity {R V n : ℕ} (hr : 1≤R) (hRV : R≤V) (hn : 0<n) :
    highVaughan R n/Real.log n-asymmetricColumn R V n=∑ b∈Ioc R V,vaughanColumn R b n := by
  have h := vaughan_deleted_split hn hr (Ioc R V) (fun b hb => (mem_Ioc.mp hb).1)
  have he : n.divisors.filter (fun b => R<b ∧ b∉Ioc R V)=n.divisors.filter (fun b => V<b) := by
    ext b
    simp only [mem_filter]
    apply and_congr_right fun _ => ?_
    constructor
    · rintro ⟨hb,hno⟩
      exact lt_of_not_ge (fun hv => hno (mem_Ioc.mpr ⟨hb,hv⟩))
    · intro hb
      exact ⟨hRV.trans_lt hb,fun hv => (not_le_of_gt hb) (mem_Ioc.mp hv).2⟩
  rw [he] at h
  unfold asymmetricColumn; linarith only [h]

def asymmetricFactorForm {r : ℕ} (N : ℕ) (D δ ρ h c : ℝ) (t : Fin r→ℝ) (z : EuclideanSpace ℂ (Fin r)) : ℝ :=
  let L := Real.log N
  let X := Real.exp (D*L)
  let M := ⌊X⌋₊
  let A := ⌊Real.exp ((1-h)*L)⌋₊
  let s (j : Fin r) := line (c/L) (t j)
  let R := factorCutoff N (h/4)
  let V := ⌊Real.exp (h/8*L)⌋₊
  weightedPrimeOff N D s z (longWindowWeight N A δ ρ h) -
    2*(midpointDiscrepancy N M A (longResidueCoeff X s z) (smoothPrimeRow X (c/L) t z)
      (shiftWindowEnvelope N M δ ρ h) (fun p j => asymmetricColumn R V (j*N+p)-asymmetricColumn R V (j*N-p))).re

theorem eventually_asymmetric_factor_transfer {D H δ ρ h c a : ℝ} (hD : 1≤D) (hH : 0≤H)
    (hδ : 0<δ) (hρ : 0<ρ) (hh : 0<h) (hc : 0<c) (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      ∀ r : ℕ, (r:ℝ)≤2*L^2 → ∀ t : Fin r→ℝ, (∀ j, |t j|≤H*L) → ∀ z : EuclideanSpace ℂ (Fin r),
        |weightedPrimeOff N D (fun j => line (c/L) (t j)) z (largeShiftWindowWeight N δ ρ h) -
          asymmetricFactorForm N D δ ρ h c t z| ≤ a*‖z‖^2 := by
  filter_upwards [eventually_bilinear_imbalance_transfer hD hH hδ hρ hh hc (half_pos ha),
    eventually_sparse_column_deletion (ρ:=ρ) hD hH hh hδ hc (show 0<a/4 by positivity),
    eventually_reflected_shift_scale hD hh c, eventually_factor_cutoff_cube (show 0<h/4 by positivity)] with N hbase hcol hs hcut
  intro L r hr t ht z
  let X := Real.exp (D*L)
  let M := ⌊X⌋₊
  let A := ⌊Real.exp ((1-h)*L)⌋₊
  let R := factorCutoff N (h/4)
  let V := ⌊Real.exp (h/8*L)⌋₊
  let E := Ioc R V
  let s (j : Fin r) := line (c/L) (t j)
  let f := longResidueCoeff X s z
  let F := smoothPrimeRow X (c/L) t z
  let W := shiftWindowEnvelope N M δ ρ h
  obtain ⟨hn,hL1,_,_,hA,_⟩ := hs
  change 2*A<N at hA
  have hL : 0<L := zero_lt_one.trans_le hL1
  have hR : 1≤R := hcut.1
  have hRV : R≤V := Nat.floor_le_floor (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right ((min_le_left ((h/4)/4) (1/8)).trans (by linarith only [hh])) hL.le))
  let d (p j : ℕ) := highVaughan R (j*N+p)/Real.log (j*N+p:ℕ)-highVaughan R (j*N-p)/Real.log (j*N-p:ℕ)
  let b (p j : ℕ) := asymmetricColumn R V (j*N+p)-asymmetricColumn R V (j*N-p)
  let e := selectedColumnRow N R (fun _ => E)
  have hb := hbase r hr t ht z
  have he := hcol (fun _ => E) (fun _ => ⟨fun b hb => (Nat.zero_le R).trans_lt (mem_Ioc.mp hb).1,
    initial_column_budget hh hL.le R⟩) r hr t ht z
  have hx := (Complex.abs_re_le_norm _).trans he
  have hid : midpointDiscrepancy N M A f F W d-midpointDiscrepancy N M A f F W b=midpointDiscrepancy N M A f F W e := by
    simp only [midpointDiscrepancy,←sum_sub_distrib]
    apply sum_congr rfl fun p hp => sum_congr rfl fun j hj => ?_
    have hpA : p≤A := (mem_Icc.mp (mem_filter.mp hp).1).2
    have hNj := le_mul_of_one_le_left (Nat.zero_le N) (mem_Icc.mp hj).1
    have h₁ := asymmetric_factor_identity (n:=j*N+p) hR hRV (by omega)
    have h₂ := asymmetric_factor_identity (n:=j*N-p) hR hRV (by omega)
    simp only [e,selectedColumnRow,E,←h₁,←h₂,b,d]
    push_cast; ring
  have hreal := congrArg Complex.re hid
  rw [Complex.sub_re] at hreal
  have hdiff : bilinearImbalanceForm N D δ ρ h c t z-asymmetricFactorForm N D δ ρ h c t z=
      -(2*(midpointDiscrepancy N M A f F W e).re) := by
    change (weightedPrimeOff N D s z _-2*(midpointDiscrepancy N M A f F W d).re)-
      (weightedPrimeOff N D s z _-2*(midpointDiscrepancy N M A f F W b).re)=_
    linarith only [hreal]
  have hcost : |bilinearImbalanceForm N D δ ρ h c t z-asymmetricFactorForm N D δ ρ h c t z|≤a/2*‖z‖^2 := by
    rw [hdiff,abs_neg,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith only [hx]
  exact (abs_sub_le _ (bilinearImbalanceForm N D δ ρ h c t z) _).trans ((add_le_add hb hcost).trans_eq (by ring))

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.asymmetric_factor_identity
#print axioms LiLiuRemoteSelberg.eventually_asymmetric_factor_transfer
