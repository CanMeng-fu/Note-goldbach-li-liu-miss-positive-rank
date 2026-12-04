import RemotePrimeBlockGeometry

noncomputable section
open Finset Filter
open scoped Topology

namespace LiLiuRemoteSelberg

private theorem exp_dominates (m : ℕ) {d A : ℝ} (hd : 0<d) (hA : 0<A) :
    ∀ᶠ L : ℝ in atTop, A*L^m ≤ Real.exp (d*L) := by
  have h : Tendsto (fun L : ℝ => L^m*Real.exp (-d*L)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero m d hd
  filter_upwards [h.eventually_le_const (show 0<1/A by positivity)] with L hx
  change L^m*Real.exp (-d*L) ≤ 1/A at hx
  rw [neg_mul,Real.exp_neg,←div_eq_mul_inv] at hx
  have hh := (div_le_div_iff₀ (Real.exp_pos _) hA).mp hx
  linarith only [hh]

theorem eventually_power_gap (m : ℕ) {D A : ℝ} (hD : 1<D) (hA : 0<A) :
    ∀ᶠ N : ℕ in atTop, A*(Real.log N)^m*(N:ℝ) ≤ Real.exp (D*Real.log N) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hl.eventually (exp_dominates m (sub_pos.mpr hD) hA),eventually_ge_atTop (1:ℕ)]
    with N hh hn
  have hp : (0:ℝ)<N := Nat.cast_pos.mpr hn
  apply (mul_le_mul_of_nonneg_right hh hp.le).trans_eq
  change Real.exp ((D-1)*Real.log N) * (N:ℝ) = _
  conv_lhs => rhs; rw [←Real.exp_log hp]
  rw [←Real.exp_add]
  congr 1
  ring

private theorem mass_arithmetic {X N L C b s u e f M : ℝ}
    (hX : 0<X) (hN : 0<N) (hL : 0<L) (hC : 0<C) (hb : 0<b)
    (hs : X/(C*L^2) ≤ s) (hu : X/(C*L^2) ≤ u)
    (he : s^2/(2*N)≤e) (hf : u^2/(2*N)≤f) (hm : e*f*(b/Real.sqrt X)^4/4≤M) :
    (b^4/(16*C^4))*X^2/(N^2*L^8) ≤ M := by
  let P := X/(C*L^2)
  let E := P^2/(2*N)
  have hP : 0≤P := by dsimp [P]; positivity
  have hE : 0≤E := by dsimp [E]; positivity
  have he' : E≤e := (div_le_div_of_nonneg_right (pow_le_pow_left₀ hP hs 2) (by positivity)).trans he
  have hf' : E≤f := (div_le_div_of_nonneg_right (pow_le_pow_left₀ hP hu 2) (by positivity)).trans hf
  have hprod := mul_le_mul he' hf' hE (hE.trans he')
  have hroot : Real.sqrt X ^4 = X^2 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt hX.le]
  apply le_trans _ ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hprod (by positivity : 0≤(b/Real.sqrt X)^4)) (by norm_num : (0:ℝ)≤4)).trans hm)
  apply le_of_eq
  dsimp only [E,P]
  rw [div_pow b (Real.sqrt X) 4,hroot]
  field_simp
  ring

/-- Two disjoint blocks of actual large primes contribute a positive
subtotal of order at least (N^D/N)^2/log^8 N to grid entry (0,0). -/
theorem eventually_positive_four_prime_mass {D c K : ℝ} (hD : 1<D) (hc : 0<c) (hK : 0<K) :
    ∃ J : ℝ, 0<J ∧ ∀ᶠ N : ℕ in atTop,
      let L := Real.log N
      let X := Real.exp (D*L)
      ∃ S R : Finset ℕ, S ⊆ largePrimeVertices N ⌊X⌋₊ ∧ R ⊆ largePrimeVertices N ⌊X⌋₊ ∧
        Disjoint S R ∧ J*X^2/((N:ℝ)^2*L^8) ≤ positiveBlockMass N X (c/L) (K*L) S R := by
  let H := 64*(K+1)
  let C := 4*H*D
  let b := Real.log (4/3)*Real.exp (-c*D)
  have hd := zero_lt_one.trans hD
  have hh : 8≤H := by dsimp [H]; linarith
  have hH : 0<H := by linarith
  have hC : 0<C := by dsimp [C]; positivity
  have hb : 0<b := mul_pos (Real.log_pos (by norm_num)) (Real.exp_pos _)
  refine ⟨b^4/(16*C^4),by positivity,?_⟩
  obtain ⟨Y₀,hblocks⟩ := eventually_atTop.mp eventually_primeBlock_card
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_power_gap 2 hD (show 0<2*C by positivity),hl.eventually_ge_atTop (H+1),
    hl.eventually (exp_dominates 4 zero_lt_one zero_lt_one),eventually_ge_atTop (max Y₀ 4)]
    with N hgap hlarge hz hn
  intro L X
  let Y := ⌊X⌋₊
  have hN : 4≤N := (le_max_right ..).trans hn
  have hNp : 0<N := by omega
  have hNr : (0:ℝ)<N := Nat.cast_pos.mpr hNp
  change H+1≤L at hlarge
  have hL1 : 1≤L := by linarith
  have hL := zero_lt_one.trans_le hL1
  change 2*C*L^2*(N:ℝ) ≤ X at hgap
  have hCL : 4≤C*L^2 := by
    have hC4 : 4≤C := by dsimp [C]; nlinarith only [mul_le_mul_of_nonneg_left hD.le hH.le,hh]
    exact hC4.trans (le_mul_of_one_le_right hC.le (one_le_pow₀ hL1))
  have hXN : 8*(N:ℝ)≤X := by linarith only [hgap,mul_le_mul_of_nonneg_right hCL hNr.le]
  have hX : 1<X := by
    have h : (4:ℝ)≤N := by exact_mod_cast hN
    linarith
  have hYlo : X/2≤(Y:ℝ) := by
    have h := Nat.lt_floor_add_one X
    change X<(Y:ℝ)+1 at h
    have hn1 : (1:ℝ)≤N := by exact_mod_cast hNp
    linarith
  have hYhi : (Y:ℝ)≤X := Nat.floor_le (zero_lt_one.trans hX).le
  have hYN : (N:ℝ)<(Y:ℝ)/2 := by linarith
  have hYN' : N≤Y := by exact_mod_cast (show (N:ℝ)≤Y by linarith)
  have hZ : (tinyPrimeMax N:ℝ)≤(Y:ℝ)/2 := by
    change 1*L^4 ≤ Real.exp (1*L) at hz
    rw [one_mul,one_mul,show Real.exp L=(N:ℝ) from Real.exp_log hNr] at hz
    have hZ' : tinyPrimeMax N≤N := Nat.ceil_le.mpr hz
    exact (Nat.cast_le.mpr hZ').trans hYN.le
  have hlY := Real.log_le_log hNr (Nat.cast_le.mpr hYN')
  change L≤Real.log Y at hlY
  have hly := hL.trans_le hlY
  have hrank : H*L≤200*((max 1 ⌊(Real.log Y)^2⌋₊ : ℕ):ℝ) := by
    have h₁ := Nat.lt_floor_add_one ((Real.log Y)^2)
    have h₂ := Nat.cast_le (α:=ℝ).mpr (le_max_right 1 ⌊(Real.log Y)^2⌋₊)
    have h₃ := Nat.cast_le (α:=ℝ).mpr (le_max_left 1 ⌊(Real.log Y)^2⌋₊)
    have hh' := mul_le_mul (show H ≤ Real.log Y by linarith) hlY hL.le hly.le
    norm_num only [Nat.cast_one] at h₃
    linarith only [h₁,h₂,h₃,hh']
  obtain ⟨S,R,hS,hR,hdis,hmax,hs,hr,hclose⟩ := prime_blocks_at_scale hNp hL hK
    (show 32*K≤H by dsimp [H]; linarith) (hh.trans (le_mul_of_one_le_right hH.le hL1))
    hYN hZ hrank (hblocks Y ((le_max_left ..).trans (hn.trans hYN')))
  have hlog : Real.log X=D*L := Real.log_exp _
  have hlogY : Real.log Y ≤ D*L := (Real.log_le_log (by linarith) hYhi).trans_eq hlog
  have hscale : X/(C*L^2) ≤ (Y:ℝ)/(H*L)/(2*Real.log Y) := by
    rw [div_div]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have h := mul_le_mul hlogY (show X ≤ 2*(Y:ℝ) by linarith) (zero_lt_one.trans hX).le (mul_pos hd hL).le
    have he := mul_le_mul_of_nonneg_right h (show 0≤2*H*L by positivity)
    dsimp only [C]
    linarith only [he]
  have hw : 2*(N:ℝ) ≤ X/(C*L^2) := (le_div_iff₀ (by positivity)).mpr (by linarith only [hgap])
  have hgood (p : ℕ) (h : p∈S∪R) : p.Prime ∧ p.Coprime N ∧ (p:ℝ)≤3*X/4 := by
    have hi := (mem_filter.mp (union_subset hS hR h)).2
    exact ⟨hi.1.1,hi.2,by linarith only [hmax p h,hYhi]⟩
  refine ⟨S,R,hS,hR,hdis,?_⟩
  apply mass_arithmetic (zero_lt_one.trans hX) hNr hL hC hb (hscale.trans hs) (hscale.trans hr)
    (sameClassEdges_card_lower S hNp (by exact_mod_cast hw.trans (hscale.trans hs)))
    (sameClassEdges_card_lower R hNp (by exact_mod_cast hw.trans (hscale.trans hr)))
  exact positiveBlockMass_lower hN hc hL hX hlog (mul_pos hK hL) S R hgood hclose

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_positive_four_prime_mass
