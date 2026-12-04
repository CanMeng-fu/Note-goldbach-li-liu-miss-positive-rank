import RemoteBinomialHeightScale
import RemoteImbalanceHeightMass
import RemoteBinomialTrace

noncomputable section
open Filter Finset ConditionalGoldbach

namespace LiLiuRemoteSelberg

/-- One finitely supported distribution on a bounded height interval damps
the short-leg prime imbalance in every synthesis direction simultaneously. -/
theorem eventually_imbalance_height_mean {D h a : ℝ} (hD : 1≤D) (hh : 0<h) (ha : 0<a) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, let L := Real.log N
      let X := Real.exp (D*L)
      let M := ⌊X⌋₊
      let A := ⌊Real.exp ((1-h)*L)⌋₊
      ∃ (d : ℝ) (m : ℕ), 0≤d ∧ (m:ℝ)*d≤K ∧
        ∀ r : ℕ, (r:ℝ)≤2*L^2 → ∀ σ : ℝ, 0≤σ →
        ∀ (t : Fin r → ℝ) (z : EuclideanSpace ℂ (Fin r)) (W : ℕ → ℕ → ℝ),
          (∀ p q, |W p q|≤1) →
          ‖heightMean d (translatedPrimeImbalance N M A X σ t z W) m 0‖ ≤ a*‖z‖^2 := by
  obtain ⟨B,K,_,hK,hbin⟩ := eventually_binomial_height_scale hh
    (show 0<D+3 by linarith) (show 0<D+2 by linarith)
  refine ⟨K,hK,?_⟩
  filter_upwards [hbin,eventually_imbalance_height_mass hD hh ha,eventually_ge_atTop (2:ℕ)]
    with N hbin hm hn
  intro L X M A
  let d := 2/((D+3)*L)
  let m := ⌈B*L⌉₊
  have hL : 0<L := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hd : 0≤d := by dsimp only [d]; positivity [show 0<D+3 by linarith]
  obtain ⟨hmd,hfac⟩ := hbin
  obtain ⟨hfr,hmass⟩ := hm
  refine ⟨d,m,hd,hmd,?_⟩
  intro r hr σ hσ t z W hw
  let S := shortShiftPrimes N A ×ˢ Icc 1 (M+1)
  let β (e : ℕ×ℕ) := imbalanceHeightCoeff N X σ t z W e.1 e.2
  let u (e : ℕ×ℕ) := Real.log (e.2*N : ℕ)-Real.log e.1
  have hex : translatedPrimeImbalance N M A X σ t z W =
      fun x => ∑ e∈S, β e*Complex.exp (Complex.I*((u e*x:ℝ):ℂ)) :=
    funext (imbalance_height_expansion N M A X σ t z W)
  rw [hex,heightMean_exp_sum]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ e∈S, ‖β e‖*Real.exp (-(D+2)*L) := by
      apply sum_le_sum fun e he => ?_
      rw [norm_mul,norm_pow]
      exact mul_le_mul_of_nonneg_left (hfac _ (hfr e he).1 (hfr e he).2) (norm_nonneg _)
    _ = (∑ e∈S, ‖β e‖)*Real.exp (-(D+2)*L) := (sum_mul ..).symm
    _ ≤ _ := hmass r hr σ hσ t z W hw

/-- For each fixed finite family, a single bounded translation gives the
short-leg part of the actual signed quadratic form its trace lower bound. -/
theorem eventually_unbalanced_trace {ι : Type*} {D H δ ρ h c a : ℝ}
    (hD : 1≤D) (hH : 0≤H) (hδ : 0<δ) (hρ : 0<ρ) (hh : 0<h) (hc : 0<c) (ha : 0<a) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, let L := Real.log N
      let A := ⌊Real.exp ((1-h)*L)⌋₊
      ∀ (r : ℕ), (r:ℝ)≤2*L^2 → ∀ t : Fin r → ℝ, (∀ j, |t j|≤H*L) →
      ∀ (I : Finset ι) (Z : ι → EuclideanSpace ℂ (Fin r)), ∃ v : ℝ, 0≤v ∧ v≤K ∧
        let s (j : Fin r) := line (c/L) (t j+v);
        -(a*∑ i∈I, ‖Z i‖^2) ≤ ∑ i∈I, (weightedPrimeOff N D s (Z i) (largeShiftWindowWeight N δ ρ h) -
          weightedPrimeOff N D s (Z i) (longWindowWeight N A δ ρ h)) := by
  classical
  let b := a/4
  have hb : 0<b := by dsimp only [b]; positivity
  obtain ⟨K,hK,hmean⟩ := eventually_imbalance_height_mean hD hh hb
  refine ⟨K,hK,?_⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hmean,eventually_prime_imbalance_transfer hD (add_nonneg hH hK.le) hδ hρ hh hc hb,
    hl.eventually_ge_atTop 1] with N hmean htr hL1
  intro L A r hr t ht I Z
  let X := Real.exp (D*L)
  let M := ⌊X⌋₊
  let W := shiftWindowEnvelope N M δ ρ h
  have hL : 0<L := zero_lt_one.trans_le hL1
  obtain ⟨d,m,hd,hm,hs⟩ := hmean
  let g (i : ι) := translatedPrimeImbalance N M A X (c/L) t (Z i) W
  obtain ⟨n,hn,hpos⟩ := exists_heightMean_trace_sample I g (fun i => b*‖Z i‖^2) d m
    (fun i _ => hs r hr (c/L) (div_pos hc hL).le t (Z i) W (shift_window_envelope_abs_le hδ N M ρ h))
  let v := (n:ℝ)*d
  have hv : 0≤v := mul_nonneg (Nat.cast_nonneg _) hd
  have hv' : v≤K := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hd).trans hm
  refine ⟨v,hv,hv',?_⟩
  let tv (j : Fin r) := t j+v
  let s (j : Fin r) := line (c/L) (tv j)
  have ht' (j : Fin r) : |tv j|≤(H+K)*L := by
    apply (abs_add_le ..).trans
    rw [abs_of_nonneg hv]
    linarith only [ht j,hv',mul_le_mul_of_nonneg_left (show 1≤L from hL1) hK.le]
  let Q (i : ι) := weightedPrimeOff N D s (Z i) (largeShiftWindowWeight N δ ρ h) -
    weightedPrimeOff N D s (Z i) (longWindowWeight N A δ ρ h)
  have hi (i : ι) : -(b*‖Z i‖^2)+2*(g i v).re ≤ Q i := by
    have hedge := (abs_le.mp (htr r hr tv ht' (Z i))).1
    change -(b*‖Z i‖^2) ≤ weightedPrimeOff N D s (Z i) (largeShiftWindowWeight N δ ρ h) -
      (weightedPrimeOff N D s (Z i) (longWindowWeight N A δ ρ h)+2*(g i v).re) at hedge
    dsimp only [Q]
    linarith only [hedge]
  have hsum := sum_le_sum (s:=I) (fun i _ => hi i)
  rw [sum_add_distrib,sum_neg_distrib,←mul_sum,←mul_sum] at hsum
  rw [←mul_sum] at hpos
  change -(b*∑ i∈I, ‖Z i‖^2) ≤ ∑ i∈I,(g i v).re at hpos
  change -(a*∑ i∈I, ‖Z i‖^2) ≤ ∑ i∈I,Q i
  have hnon := mul_nonneg ha.le (sum_nonneg (s:=I) (fun i _ => sq_nonneg ‖Z i‖))
  dsimp only [b] at hsum hpos
  linarith only [hsum,hpos,hnon]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_imbalance_height_mean
#print axioms LiLiuRemoteSelberg.eventually_unbalanced_trace
