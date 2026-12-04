import RemoteSparseShiftFibers
import RemoteSmallDeterminants

noncomputable section
open Finset Filter ConditionalGoldbach

namespace LiLiuRemoteSelberg

def neighboringShifts (T : ℕ) (i j : ℕ×ℕ) : Prop :=
  i.2 ≤ j.2 + T/i.1 ∧ j.2 ≤ i.2 + T/i.1

noncomputable instance (T : ℕ) : DecidableRel (neighboringShifts T) := Classical.decRel _

theorem neighboring_shift_card {p T : ℕ} (hp : 0<p) (hpT : p≤T) (j J : ℕ)
    (R : ℕ → Prop) [DecidablePred R] (hR : ∀ k, R k → j≤k+T/p ∧ k≤j+T/p) :
    (((Icc 1 J).filter R).card:ℝ) ≤ 2*(2*(T:ℝ)+1)/p := by
  let B := T/p
  have hsub : (Icc 1 J).filter R ⊆ Icc (j-B) (j+B) := by
    intro k hk
    have hk' := hR k (mem_filter.mp hk).2
    exact mem_Icc.mpr ⟨by dsimp only [B]; omega,hk'.2⟩
  have hc : ((Icc 1 J).filter R).card ≤ 2*B+1 := (card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
  have hb : B*p ≤ T := Nat.div_mul_le_self .. 
  have hn : (2*B+1)*p ≤ 2*(2*T+1) := by rw [Nat.add_mul,Nat.mul_assoc,one_mul]; omega
  apply (le_div_iff₀ (Nat.cast_pos.mpr hp : 0<(p:ℝ))).mpr
  exact_mod_cast (Nat.mul_le_mul_right p hc).trans hn

/-- For every short prime p, second shifts within T/p of the first shift
have vanishing total absolute mass, even before the box average. -/
theorem eventually_neighboring_shift_mass {D h a : ℝ} (hD : 1≤D) (hh : 0<h) (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      let X := Real.exp (D*L)
      let M := ⌊X⌋₊
      let A := ⌊Real.exp ((1-h)*L)⌋₊
      let T := ⌊(N:ℝ)/L^16⌋₊
      let S := shortShiftPrimes N A ×ˢ Icc 1 (M+1)
      ∀ r : ℕ, (r:ℝ)≤2*L^2 → ∀ σ : ℝ, 0≤σ →
      ∀ (t : Fin r → ℝ) (z : EuclideanSpace ℂ (Fin r)) (W : ℕ → ℕ → ℝ),
        (∀ p q, |W p q|≤1) → let b (i : ℕ×ℕ) := imbalanceHeightCoeff N X σ t z W i.1 i.2
        (∑ i∈S, ∑ j∈S, if abs (imbalanceFreq N i-imbalanceFreq N j)<Real.log 2 ∧ neighboringShifts T i j
          then ‖b i‖*‖b j‖ else 0) ≤ a*‖z‖^4 := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hx := (tendsto_exp_mul_div_rpow_atTop 16 h hh).comp hl
  filter_upwards [eventually_imbalance_product_bound hD hh,eventually_reflected_shift_scale hD hh 1,
    eventually_log_determinant_scale hD ha,hx.eventually_ge_atTop 1] with N hprod hscale hlim hx
  intro L X M A T S r hr σ hσ t z W hW b
  obtain ⟨hn,hL1,_,_,hsmall,_⟩ := hscale
  change 2*A<N at hsmall
  have hN : 0<N := by omega
  have hL : 0<L := zero_lt_one.trans_le hL1
  have hT : (T:ℝ)≤(N:ℝ)/L^16 := Nat.floor_le (by positivity)
  have hAT : A≤T := by
    apply Nat.floor_mono
    apply (le_div_iff₀ (by positivity : 0<L^16)).mpr
    change 1≤Real.exp (h*L)/L^(16:ℝ) at hx
    rw [show (16:ℝ)=((16:ℕ):ℝ) by norm_num, Real.rpow_natCast,one_le_div (by positivity : 0<L^16)] at hx
    calc
      _ ≤ Real.exp ((1-h)*L)*Real.exp (h*L) := mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le
      _ = _ := by rw [←Real.exp_add,show (1-h)*L+h*L=L by ring,Real.exp_log (Nat.cast_pos.mpr hN)]
  let C := 2*((r:ℝ)*‖z‖*((D+3)*L))^4/(N:ℝ)
  let R (i j : ℕ×ℕ) := abs (imbalanceFreq N i-imbalanceFreq N j)<Real.log 2 ∧ neighboringShifts T i j
  have hp' {p : ℕ} (hp : p∈shortShiftPrimes N A) := mem_Icc.mp (mem_filter.mp hp).1
  have hc (p : ℕ) (hp : p∈shortShiftPrimes N A) (j : ℕ) (_hj : j∈Icc 1 (M+1)) (q : ℕ)
      (_hq : q∈shortShiftPrimes N A) := neighboring_shift_card (hp' hp).1 ((hp' hp).2.trans hAT) j (M+1)
        (fun k => R (p,j) (q,k)) (fun _ hk => hk.2)
  have hpos (i : ℕ×ℕ) (hi : i∈S) : 0 < i.1 ∧ 0 < i.2 := by
    obtain ⟨hp,hj⟩ := mem_product.mp hi
    exact ⟨(hp' hp).1,(mem_Icc.mp hj).1⟩
  have hb (i : ℕ×ℕ) (hi : i∈S) (j : ℕ×ℕ) (hj : j∈S) (hR : R i j) :
      ‖b i‖*‖b j‖ ≤ (C/(i.2:ℝ))*(1/(j.1:ℝ)) := by
    have hcross := imbalance_cross_le_twice_of_gap hN (hpos i hi).1 (hpos i hi).2 (hpos j hj).1 (hpos j hj).2 hR.1
    exact (hprod r σ hσ t z W hW i hi j hj hcross).trans_eq (by dsimp only [C]; ring)
  apply (sparse_shift_fiber_mass b R (show 0≤C by dsimp only [C]; positivity)
    (show 0≤2*(2*(T:ℝ)+1) by positivity) hc hb).trans
  have hs := mul_le_mul_of_nonneg_right (hlim A (by omega) T hT r hr) (show 0≤‖z‖^4 by positivity)
  apply le_trans _ hs
  dsimp only [C]
  exact le_of_eq (by ring)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.neighboring_shift_card
#print axioms LiLiuRemoteSelberg.eventually_neighboring_shift_mass
