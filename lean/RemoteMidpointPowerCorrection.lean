import RemoteEndpointPowerScale
import RemoteMidpointPrefixScale

noncomputable section
open Filter Finset ConditionalGoldbach
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

private theorem power_pair_norm {p n q : ℕ} (hp : 0<p) (hn : 0<n) (hq : 0<q) (hqn : q≤4*n)
    {K : ℝ} (hK : 0≤K) (f F : ℂ) (W d : ℝ) (hf : ‖f‖≤K/Real.sqrt p) (hF : ‖F‖≤K/Real.sqrt n)
    (hW : |W|≤1) : ‖f*((W*d:ℝ):ℂ)*conj F‖≤2*K^2*(|d|/(Real.sqrt p*Real.sqrt q)) := by
  have hsp := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp)
  have hsn := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hsq := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq)
  have hroot : Real.sqrt q≤2*Real.sqrt n := by
    have hw := Real.sqrt_le_sqrt (show (q:ℝ)≤4*n by exact_mod_cast hqn)
    rwa [Real.sqrt_mul (by norm_num : (0:ℝ)≤4),show Real.sqrt 4=2 by norm_num] at hw
  have hrow := hF.trans ((div_le_div_iff₀ hsn hsq).mpr (by linarith only [mul_le_mul_of_nonneg_left hroot hK]) :
    K/Real.sqrt n≤2*K/Real.sqrt q)
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_mul]
  calc
    _ ≤ K/Real.sqrt p*(1*|d|)*(2*K/Real.sqrt q) := by gcongr
    _ = _ := by ring

theorem eventually_midpoint_power_correction {D h δ ρ c a : ℝ} (hD : 1≤D) (hh : 0<h)
    (hδ : 0<δ) (hc : 0<c) (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      let X := Real.exp (D*L)
      let M := ⌊X⌋₊
      let A := ⌊Real.exp ((1-h)*L)⌋₊
      ∀ r : ℕ, (r:ℝ)≤2*L^2 → ∀ t : Fin r→ℝ, ∀ z : EuclideanSpace ℂ (Fin r),
        ‖midpointDiscrepancy N M A (longResidueCoeff X (fun j => line (c/L) (t j)) z) (smoothPrimeRow X (c/L) t z)
          (shiftWindowEnvelope N M δ ρ h) (fun p j => properPowerCorrection (j*N+p)-properPowerCorrection (j*N-p))‖ ≤ a*‖z‖^2 := by
  let F₀ := D+3
  have hF₀ : 1≤F₀ := by dsimp [F₀]; linarith
  have hFpos := zero_lt_one.trans_le hF₀
  let b := a/(16*F₀^2)
  have hb : 0<b := by dsimp [b]; positivity
  filter_upwards [eventually_endpoint_power_price hF₀ hb,eventually_reflected_shift_scale hD hh c] with N hprice hs
  intro L X M A r hr t z
  obtain ⟨B,Y,T,E,hB,hY,hsq,hYT,hT,hTe,hE,hpr⟩ := hprice
  change L^6*endpointPowerPrice N B Y T E≤b at hpr
  obtain ⟨hn,hL1,_,_,hshort,hlogs⟩ := hs
  change 2*A<N at hshort
  haveI : NeZero N := ⟨by omega⟩
  have hL : 0<L := zero_lt_one.trans_le hL1
  have hX : 1<X := Real.one_lt_exp_iff.mpr (mul_pos (zero_lt_one.trans_le hD) hL)
  let f := longResidueCoeff X (fun j => line (c/L) (t j)) z
  let F := smoothPrimeRow X (c/L) t z
  let W := shiftWindowEnvelope N M δ ρ h
  let S := shortShiftPrimes N A ×ˢ Icc 1 (M+1)
  let K := (r:ℝ)*‖z‖*(F₀*L)
  let P := endpointPowerPrice N B Y T E
  have hK : 0≤K := by dsimp only [K]; positivity
  have hrows (u : ℕ×ℕ) (hu : u∈S) : 1≤u.1 ∧ u.1≤A ∧ 1≤u.2 ∧ u.1.Coprime N := by
    obtain ⟨hp,hj⟩ := mem_product.mp hu
    obtain ⟨hi,_,hcop⟩ := mem_filter.mp hp
    exact ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2,(mem_Icc.mp hj).1,hcop⟩
  have hside (s : Bool) (u : ℕ×ℕ) (hu : u∈S) :
      Y^2<reflectedEndpoint s N u ∧ reflectedEndpoint s N u≤T ∧ reflectedEndpoint s N u≤4*(u.2*N) := by
    obtain ⟨_,hpA,hj,_⟩ := hrows u hu
    have hn' := le_mul_of_one_le_left (Nat.zero_le N) hj
    obtain ⟨hp,hj'⟩ := mem_product.mp hu
    have hl := hlogs u.1 (mem_filter.mp hp).1 u.2 hj'
    have hq : Y^2<reflectedEndpoint s N u ∧ reflectedEndpoint s N u≤4*(u.2*N) := by
      cases s <;> simp only [reflectedEndpoint,Bool.false_eq_true,ite_false,ite_true] <;> omega
    refine ⟨hq.1,?_,hq.2⟩
    rw [hTe]; apply Nat.le_floor
    rw [←Real.exp_log (Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt hq.1))]
    apply Real.exp_le_exp.mpr
    cases s
    · exact hl.2.2.2
    · exact hl.2.2.1
  let g (s : Bool) (u : ℕ×ℕ) := f u.1*((W u.1 (u.2*N+u.1)*properPowerCorrection (reflectedEndpoint s N u):ℝ):ℂ)*conj (F (u.2*N))
  have side (s : Bool) : ‖∑ u∈S,g s u‖≤2*K^2*P := by
    have hp := proper_power_endpoint_mass (show A<N by omega) hB hY hYT hT hE s S hrows
      (fun u hu => ⟨(hside s u hu).1,(hside s u hu).2.1⟩)
    apply (norm_sum_le ..).trans
    apply (sum_le_sum (g:=fun u : ℕ×ℕ => 2*K^2*(|properPowerCorrection (reflectedEndpoint s N u)|/
      (Real.sqrt u.1*Real.sqrt (reflectedEndpoint s N u)))) fun u hu => ?_).trans
    · rw [←mul_sum]; exact mul_le_mul_of_nonneg_left hp (by positivity)
    obtain ⟨hpu,hju⟩ := mem_product.mp hu
    have hl := hlogs u.1 (mem_filter.mp hpu).1 u.2 hju
    have hn' := Nat.mul_pos (hrows u hu).2.2.1 (by omega : 0<N)
    exact power_pair_norm (hrows u hu).1 hn' ((Nat.zero_le _).trans_lt (hside s u hu).1) (hside s u hu).2.2
      hK _ _ _ _ (short_row_norm hX (div_nonneg hc.le hL.le) t z hl.1)
      (smoothPrimeRow_norm_le hX (div_nonneg hc.le hL.le) t z hl.2.1) (shift_window_envelope_abs_le hδ ..)
  have hid : midpointDiscrepancy N M A f F W (fun p j => properPowerCorrection (j*N+p)-properPowerCorrection (j*N-p))=
      (∑ u∈S,g true u)-(∑ u∈S,g false u) := by
    rw [←sum_sub_distrib,sum_product]
    apply sum_congr rfl fun p _ => sum_congr rfl fun j _ => ?_
    simp only [g,reflectedEndpoint,Bool.false_eq_true,ite_false,ite_true,Complex.ofReal_mul,Complex.ofReal_sub]; ring
  change ‖midpointDiscrepancy N M A f F W _‖≤_
  rw [hid]
  apply (norm_sub_le ..).trans ((add_le_add (side true) (side false)).trans ?_)
  have hP : 0≤P := by
    dsimp only [P,endpointPowerPrice]
    have hH : 0≤higherEndpointConstant := tsum_nonneg (fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _)
    positivity [Real.log_natCast_nonneg T]
  have hh' := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) r) hr 2
  have hk := mul_le_mul_of_nonneg_right hh' (mul_nonneg (sq_nonneg (F₀*L)) (mul_nonneg (sq_nonneg ‖z‖) hP))
  have hp := mul_le_mul_of_nonneg_right hpr (mul_nonneg (show 0≤16*F₀^2 by positivity) (sq_nonneg ‖z‖))
  have heq : b*(16*F₀^2)=a := by dsimp only [b]; field_simp
  change L^6*P*(16*F₀^2*‖z‖^2)≤b*(16*F₀^2*‖z‖^2) at hp
  conv_rhs at hp => rw [←mul_assoc,heq]
  dsimp only [K]
  linarith only [hk,hp]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_midpoint_power_correction
