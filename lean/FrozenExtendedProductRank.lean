import RemoteSievedRectangleSubspace
import RemoteSievedRectangleGeometry

noncomputable section
open Filter Finset MeasureTheory ConditionalGoldbach LiLiuPositiveRank LiLiuFrozenReduction

namespace LiLiuRemoteSelberg

def extendedShiftWeight (N : ℕ) (δ ρ h : ℝ) (p q : ℕ) : ℝ :=
  if (p:ℝ)*q ≤ sievedProductCutoff N ρ then 0 else largeShiftWindowWeight N δ (1/2) h p q

theorem extended_shift_support {N p q : ℕ} (hn : 1<N) (hp : 0<p) (hq : 0<q)
    {δ ρ h : ℝ} (hδ : 0<δ) (hw : extendedShiftWeight N δ ρ h p q≠0) :
    ((N:ℝ)*(Real.log N)^ρ)^2 < (p:ℝ)*q ∧ (p:ℝ)*q<Real.exp ((2+δ)*Real.log N) ∧ largeShiftPair N h p q := by
  unfold extendedShiftWeight largeShiftWindowWeight at hw
  split_ifs at hw with hcut hpair
  · exact False.elim (hw rfl)
  · exact ⟨lt_of_not_ge hcut,(sieved_product_window_support hn hp hq hδ hw).2,hpair⟩
  · exact False.elim (hw rfl)

def ExtendedProductFloor (δ ρ c K D h : ℝ) (N k : ℕ) : Prop :=
  let L := Real.log N
  let r := 2*k
  ∃ v : ℝ, |v|≤K*L ∧ ∃ V : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
    (Module.finrank ℂ (_ ⧸ V):ℝ)≤(r:ℝ)/256 ∧ ∀ z∈V,
      -(modelGain c/2048)*L^2*‖z‖^2 ≤ weightedPrimeOff N D
        (fun j : Fin r => shiftPoint c L v j) z (extendedShiftWeight N δ ρ h)

private theorem codim_inf_le {r : ℕ} (U V : Submodule ℂ (EuclideanSpace ℂ (Fin r))) :
    (Module.finrank ℂ (_ ⧸ U ⊓ V):ℝ)≤(Module.finrank ℂ (_ ⧸ U):ℝ)+(Module.finrank ℂ (_ ⧸ V):ℝ) := by
  have h₁ := U.finrank_quotient_add_finrank
  have h₂ := V.finrank_quotient_add_finrank
  have h₃ := (U ⊓ V).finrank_quotient_add_finrank
  have h₄ := U.finrank_sup_add_finrank_inf_eq V
  have h₅ := (U ⊔ V).finrank_le
  exact_mod_cast (by omega : Module.finrank ℂ (_ ⧸ U ⊓ V) ≤
    Module.finrank ℂ (_ ⧸ U)+Module.finrank ℂ (_ ⧸ V))

/-- For any fixed 0<rho<3/2 the full frozen rank follows from the signed
large-shift window above N² (log N)^(2 rho) and below N^(2+delta). -/
theorem extended_product_window_suffices {δ ρ D K : ℝ} (hδ : 0<δ) (hρ : 0<ρ)
    (hρ' : ρ<3/2) (hD : 4<D) (hK : 0≤K) :
    ∀ᶠ c : ℝ in atTop, 1<c ∧ ∃ h : ℝ, 0<h ∧
      ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
        frozenLocalGRH N → let k := max 1 ⌊(Real.log N)^2⌋₊
        trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*(k:ℝ)) →
          ExtendedProductFloor δ ρ c K D h N k) → Goal) := by
  have hD1 : 1≤D := by linarith
  have hθ : 0<(1:ℝ)/256 := by norm_num
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [large_shift_floor_suffices (ρ:=1/2) hδ (by norm_num) (by norm_num) hD hK] with c hc
  obtain ⟨hc,h,hh,hcrit⟩ := hc
  have hcp := zero_lt_one.trans hc
  let a := modelGain c/2048
  have ha : 0<a := div_pos (modelGain_pos hcp) (by norm_num)
  obtain ⟨b,hb,htiny⟩ := eventually_tiny_window_mask hcp hθ
  refine ⟨hc,h,hh,fun hwin => hcrit ?_⟩
  filter_upwards [hwin,htiny D hD1,eventually_low_product_subspace hD1 hc hb hρ hρ' hθ ha,
    eventually_low_window_orientations (ρ:=ρ) hh,hl.eventually_ge_atTop (1+1/a),eventually_ge_atTop (2:ℕ)]
    with N hwin hsmall hsub hgeom hL0 hn
  intro inst he hN hgrh k hm
  let L := Real.log N
  let r := 2*k
  change 1+1/a≤L at hL0
  have hL1 : 1≤L := by linarith only [hL0,one_div_pos.mpr ha]
  have hL : 0<L := zero_lt_one.trans_le hL1
  have hbud : 1≤a*L^2 := by
    have h₂ := (div_le_iff₀ ha).mp (show 1/a≤L by linarith only [hL0])
    have h₃ := mul_le_mul_of_nonneg_left hL1 hL.le
    linarith only [h₂,mul_le_mul_of_nonneg_left h₃ ha.le]
  obtain ⟨v,hv,V,hdV,hV⟩ := hwin inst he hN hgrh hm
  obtain ⟨U,hdU,hU⟩ := hsmall
  let s (j : Fin r) := shiftPoint c L v j
  let old := largeShiftWindowWeight N δ (1/2) h
  let lo (p q : ℕ) := if (p:ℝ)*q ≤ sievedProductCutoff N ρ then old p q else 0
  let w (p q : ℕ) := if Real.exp (b*L)<(p:ℝ) ∧ Real.exp (b*L)<(q:ℝ) then lo p q else 0
  have hold := largeShiftWindowWeight_abs_le hL1 hδ (by norm_num : 0≤(1:ℝ)/2) h
  have hlo (p q : ℕ) : |lo p q|≤1 := by
    dsimp only [lo]; split_ifs
    · exact hold p q
    · norm_num
  have hw (p q : ℕ) : |w p q|≤1 := by dsimp only [w]; split_ifs <;> simp [hlo]
  obtain ⟨W,hdW,hW⟩ := hsub inst he v w hw (by
    intro p q hpq
    dsimp only [w,lo,old,largeShiftWindowWeight] at hpq
    split_ifs at hpq with hmin hcut hpair
    · have hpp : 0<p := Nat.cast_pos.mp ((Real.exp_pos _).trans hmin.1)
      have hqq : 0<q := Nat.cast_pos.mp ((Real.exp_pos _).trans hmin.2)
      have hprod := (sieved_product_window_support (by omega : 1<N) hpp hqq hδ hpq).1
      have hratio := Real.one_le_rpow hL1 (by norm_num : 0≤(1:ℝ)/2)
      have hN' := le_mul_of_one_le_right (Nat.cast_nonneg (α:=ℝ) N) hratio
      have low := (pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) N) hN' 2).trans hprod.le
      refine ⟨hcut,?_⟩
      rcases hgeom p q hpp hqq hpair.1 hpair.2.1 low hcut with hp|hq
      · exact Or.inl ⟨hmin.1,hp⟩
      · exact Or.inr ⟨hmin.2,hq⟩
    all_goals exact False.elim (hpq rfl))
  refine ⟨v,hv,(V ⊓ U) ⊓ W,?_,?_⟩
  · change (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ V):ℝ)≤(r:ℝ)/256 at hdV
    change (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ U):ℝ)≤1/256*(r:ℝ) at hdU
    change (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W):ℝ)≤1/256*(r:ℝ) at hdW
    change (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ (V ⊓ U) ⊓ W):ℝ)≤(r:ℝ)/64
    linarith only [hdV,hdU,hdW,codim_inf_le V U,codim_inf_le (V ⊓ U) W,Nat.cast_nonneg (α:=ℝ) r]
  · intro z hz
    have h₁ := hU z hz.1.2 v lo hlo
    change |weightedPrimeOff N D s z lo-weightedPrimeOff N D s z w|≤‖z‖^2 at h₁
    have h₂ := hW z hz.2
    change |weightedPrimeOff N D s z w|≤a*L^2*‖z‖^2 at h₂
    have h₃ := hV z hz.1.1
    change -a*L^2*‖z‖^2≤weightedPrimeOff N D s z (extendedShiftWeight N δ ρ h) at h₃
    have hsplit : weightedPrimeOff N D s z old =
        weightedPrimeOff N D s z lo+weightedPrimeOff N D s z (extendedShiftWeight N δ ρ h) := by
      rw [←weightedPrimeOff_add]
      congr 1
      funext p q
      dsimp only [lo,old,extendedShiftWeight]
      split_ifs <;> simp
    change -(modelGain c/512)*L^2*‖z‖^2≤weightedPrimeOff N D s z old
    have herr := mul_le_mul_of_nonneg_right hbud (sq_nonneg ‖z‖)
    dsimp only [a] at h₂ h₃ herr
    linarith only [hsplit,h₃,(abs_le.mp h₁).1,(abs_le.mp h₂).1,herr,
      mul_nonneg (mul_nonneg (modelGain_pos hcp).le (sq_nonneg L)) (sq_nonneg ‖z‖)]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.extended_shift_support
#print axioms LiLiuRemoteSelberg.extended_product_window_suffices
