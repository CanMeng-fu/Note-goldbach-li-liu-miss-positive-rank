import FrozenFejerFourPrimeRank
import RemoteGlobalPairEntry
import RemoteCrossedSemiprimes

noncomputable section
open Finset Filter MeasureTheory ConditionalGoldbach
open scoped SchwartzMap FourierTransform Topology

namespace LiLiuRemoteSelberg

/-- A uniform fourth-moment upper bound for the actual signed edge sum in
a compact logarithmic ratio window, including the integral over all heights. -/
theorem eventually_local_entry_energy_bound {D c K A : ℝ} (hD : 1≤D) (hc : 0<c)
    (hK : 0<K) (hA : 0≤A) (W : 𝓢(ℝ,ℂ)) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → GRH N →
      let L := Real.log N
      let X := Real.exp (D*L)
      let T := K*L
      ∀ t v : ℝ, |t|≤A*L → |v|≤A*L →
        T*(∫ x, ‖∑ p,∑ q, differenceWindow W N ⌊X⌋₊ X c L T t v x p q‖^2) ≤ C*L^4 := by
  obtain ⟨Q,hQ,hpair⟩ := eventually_global_pair_entry_bound hD hc
  let B := 2+A+K
  have hB : 0<B := by dsimp only [B]; positivity
  let m := ∫ y : ℝ, ‖𝓕 W y‖^2*(1+|y|)^4
  have hm : 0 ≤ m := fourier_window_moment_four_nonneg W
  refine ⟨Q^2*B^4*(1+m),by positivity,?_⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hpair,hl.eventually_ge_atTop 1,eventually_ge_atTop (2:ℕ)] with N hp hL1 hn
  intro inst he hg L X T t v ht hv
  change 1≤L at hL1
  have hT : 0<T := mul_pos hK (zero_lt_one.trans_le hL1)
  let M := ⌊X⌋₊
  let V := ↥(largePrimeVertices N M)
  let f (e : V×V) := ratioFrequency e.1.val e.2.val
  let a (e : V×V) := edgeEntry N M X (line (c/L) t) (line (c/L) v) e.1 e.2
  have hwin := ratio_window_plancherel a f W hT
  simp only [Fintype.sum_prod_type] at hwin
  change T*(∫ x, ‖∑ p,∑ q, a (p,q)*W ((x-f (p,q))/(1/T))‖^2) ≤ _
  rw [hwin]
  let F (y : ℝ) := ∑ p : V, ∑ q : V, a (p,q)*OAI.Ostmann.Vv (-(f (p,q)*(T*y)))
  have hF (y : ℝ) : ‖F y‖≤Q*(B*L*(1+|y|))^2 := by
    have hline (v t' : ℝ) : line (c/L) (v+t')=line (c/L) v+(t':ℂ)*Complex.I := by
      simp [line]; ring
    have h := hp inst he hg _ _ _ (shifted_height_log_bound (by omega) hA hK hL1 ht y)
      (shifted_height_log_bound (by omega) hA hK hL1 hv y)
    change ‖∑ p,∑ q,edgeEntry N M X (line (c/L) (t+T*y)) (line (c/L) (v+T*y)) p q‖ ≤
      Q*(B*L*(1+|y|))^2 at h
    simpa only [hline,edgeEntry_height_shift,ratio_phase,F,a,f] using h
  let d := Q^2*B^4*L^4
  have hint := (fourier_window_moment_four_integrable W).const_mul d
  have hbound : ∀ᵐ y : ℝ, ‖‖𝓕 W y‖^2*‖F y‖^2‖ ≤ d*(‖𝓕 W y‖^2*(1+|y|)^4) :=
    Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hF y) 2) (sq_nonneg _)).trans_eq
      dsimp only [d]
      ring
  have h := norm_integral_le_of_norm_le hint hbound
  rw [Real.norm_of_nonneg (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)),integral_const_mul] at h
  apply h.trans
  change d*m ≤ Q^2*B^4*(1+m)*L^4
  dsimp only [d]
  linarith only [show 0≤Q^2*B^4*L^4 by positivity]

/-- Under the frozen local GRH the negative part of the signed total is already
negligible at the target scale. The present upper estimate loses one factor r. -/
theorem eventually_fejer_four_scale {D c K : ℝ} (hD : 1≤D) (hc : 0<c) (hK : 0<K)
    (W : 𝓢(ℝ,ℂ)) (hw : ∀ x, (W x).im=0 ∧ 0≤(W x).re) :
    ∃ C : ℝ, 0<C ∧ ∀ ε : ℝ, 0<ε → ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → GRH N →
      let L := Real.log N
      let X := Real.exp (D*L)
      let T := K*L
      ∀ r : ℕ, (r:ℝ) ≤ 2*L^2 →
        let S := T*(∫ x, signedFejerIntegrand W (2*r) N ⌊X⌋₊ X c L T x)
        (-(ε*(r:ℝ)^3*L^4) ≤ S) ∧ S ≤ C*(r:ℝ)^4*L^4 := by
  let A := 16*Real.pi*c
  have hA : 0≤A := by dsimp [A]; positivity
  obtain ⟨C,hC,hentry⟩ := eventually_local_entry_energy_bound hD hc hK hA W
  refine ⟨16*(C+1),by positivity,?_⟩
  intro ε hε
  let η := min 1 (ε/32)
  have hη : 0<η := lt_min zero_lt_one (by positivity)
  have hh := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hentry,eventually_window_overlap_at_heights hD hc hA hK hη W,
    hh.eventually_ge_atTop 1,eventually_ge_atTop (2:ℕ)] with N hE hO hL1 hn
  intro inst he hg L X T r hr S
  change 1≤L at hL1
  have hL := zero_lt_one.trans_le hL1
  have hX : 1<X := Real.one_lt_exp_iff.mpr (mul_pos (zero_lt_one.trans_le hD) hL)
  have hT : 0<T := mul_pos hK hL
  let M := ⌊X⌋₊
  let a (g : GridQuad (2*r)) := differenceWindow W N M X c L T (diffHeights c L g).1 (diffHeights c L g).2
  let D₄ (g : GridQuad (2*r)) := T*∫ x, edgeDisjoint (a g x)
  have hd (g : GridQuad (2*r)) : -(η*L^2) ≤ D₄ g ∧ D₄ g ≤ (C+1)*L^4 := by
    have h₁ := difference_height_bound hc hL hr g.1 g.2.1
    have h₂ := difference_height_bound hc hL hr g.2.2.1 g.2.2.2
    have hev := hE inst he hg _ _ h₁ h₂
    change T*(∫ x, ‖∑ p,∑ q, a g x p q‖^2) ≤ C*L^4 at hev
    have hov := abs_le.mp (hO inst he hg _ _ h₁ h₂)
    change -(η*L^2) ≤ T*(∫ x, edgeOverlap (a g x)) ∧ T*(∫ x, edgeOverlap (a g x)) ≤ η*L^2 at hov
    have split := edge_window_energy_split W
      (edgeEntry N M X (line (c/L) (diffHeights c L g).1) (line (c/L) (diffHeights c L g).2))
      (fun p q => ratioFrequency p.val q.val) hT (fun p => by simp [edgeEntry])
    have hsplit := congrArg (T * ·) split
    rw [mul_add] at hsplit
    change T*(∫ x, ‖∑ p,∑ q, a g x p q‖^2) = D₄ g + T*(∫ x,edgeOverlap (a g x)) at hsplit
    have hpos : 0 ≤ T*(∫ x, ‖∑ p,∑ q, a g x p q‖^2) := mul_nonneg hT.le (integral_nonneg fun _ => sq_nonneg _)
    have h4 : L^2≤L^4 := by simpa [←pow_mul] using (le_self_pow₀ (one_le_pow₀ hL1 : 1≤L^2) (by decide : 2≠0))
    have hhη := mul_le_mul_of_nonneg_right (min_le_left 1 (ε/32)) (sq_nonneg L)
    change η*L^2≤1*L^2 at hhη
    exact ⟨by linarith only [hpos,hsplit,hov.2],by linarith only [hev,hsplit,hov.1,h4,hhη]⟩
  have heq : (∑ g,D₄ g)=S := by
    change _ = T*(∫ x, signedFejerIntegrand W (2*r) N M X c L T x)
    simp_rw [←fejer_integrand_eq_signed W hw (2*r) N M hX c L T]
    exact fejer_four_prime_integral W (2*r) N M X c L hT
  rw [←heq]
  constructor
  · apply le_trans _ (sum_le_sum fun g _ => (hd g).1)
    change _ ≤ ∑ _ : Fin (2*r) × Fin (2*r) × Fin (2*r) × Fin (2*r),_
    simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
    have h₁ := mul_le_mul_of_nonneg_right (min_le_right 1 (ε/32)) (show 0≤16*(r:ℝ)^4*L^2 by positivity)
    change η*_≤_ at h₁
    linarith only [h₁,mul_le_mul_of_nonneg_right hr (show 0≤ε/2*(r:ℝ)^3*L^2 by positivity)]
  · apply (sum_le_sum fun g _ => (hd g).2).trans
    change (∑ _ : Fin (2*r) × Fin (2*r) × Fin (2*r) × Fin (2*r),_) ≤ _
    simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
    exact le_of_eq (by ring)

theorem eventually_crossed_difference_scale {D c K : ℝ} (hD : 1≤D) (hc : 0<c) (hK : 0<K)
    (W : 𝓢(ℝ,ℂ)) (hw : ∀ x, (W x).im=0 ∧ 0≤(W x).re) :
    ∃ C : ℝ, 0<C ∧ ∀ ε : ℝ, 0<ε → ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → GRH N →
      let L := Real.log N
      let X := Real.exp (D*L)
      let T := K*L
      ∀ r : ℕ, (r:ℝ) ≤ 2*L^2 →
        let S := T*(∫ x, crossedPart W (2*r) N ⌊X⌋₊ X c L T x false - crossedPart W (2*r) N ⌊X⌋₊ X c L T x true)
        (-(ε*(r:ℝ)^3*L^4) ≤ S) ∧ S ≤ C*(r:ℝ)^4*L^4 := by
  obtain ⟨C,hC,hscale⟩ := eventually_fejer_four_scale hD hc hK W hw
  refine ⟨C,hC,?_⟩
  intro ε hε
  filter_upwards [hscale ε hε,eventually_ge_atTop (3:ℕ)] with N h hn
  intro inst he hg L X T r hr S
  have h' := h inst he hg r hr
  change -(ε*(r:ℝ)^3*L^4) ≤ T*(∫ x, signedFejerIntegrand W (2*r) N ⌊X⌋₊ X c L T x) ∧
    T*(∫ x, signedFejerIntegrand W (2*r) N ⌊X⌋₊ X c L T x) ≤ C*(r:ℝ)^4*L^4 at h'
  simpa only [S, signed_fejer_eq_crossed_difference W (2*r) N ⌊X⌋₊ hn X c L T] using h'

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_local_entry_energy_bound
#print axioms LiLiuRemoteSelberg.eventually_fejer_four_scale
#print axioms LiLiuRemoteSelberg.eventually_crossed_difference_scale
