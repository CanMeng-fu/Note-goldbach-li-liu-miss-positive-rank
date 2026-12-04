import RemoteLargeShiftGeometry
import RemoteConductorWindowMask
import RemoteCloseShiftFloor
import RemoteSievedWeightBounds

noncomputable section
open Filter MeasureTheory ConditionalGoldbach LiLiuPositiveRank LiLiuFrozenReduction

namespace LiLiuRemoteSelberg

def largeShiftWindowWeight (N : ℕ) (δ ρ h : ℝ) (p q : ℕ) : ℝ :=
  if largeShiftPair N h p q then sievedProductWeight N δ ρ p q else 0

def LargeShiftFloor (δ ρ c K D h : ℝ) (N k : ℕ) : Prop :=
  let L := Real.log N
  let r := 2*k
  ∃ v : ℝ, |v|≤K*L ∧ ∃ V : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
    (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ V):ℝ) ≤ (r:ℝ)/64 ∧ ∀ z ∈ V,
      -(modelGain c/512)*L^2*‖z‖^2 ≤ weightedPrimeOff N D
        (fun j : Fin r => shiftPoint c L v j) z (largeShiftWindowWeight N δ ρ h)

private theorem split_shift_weight (P Q R : Prop) [Decidable P] [Decidable Q] [Decidable R]
    (x : ℝ) :
    (if P ∧ Q then x else 0) = (if R then (if P ∧ Q then x else 0) else 0) +
      (if P ∧ Q ∧ ¬R then x else 0) := by
  by_cases hp : P <;> by_cases hq : Q <;> by_cases hr : R <;> simp [hp,hq,hr]

/-- After eliminating small differences by near-positivity, both residue
signs in the remaining product window involve growing multiples of N. -/
theorem large_shift_floor_suffices {δ ρ D K : ℝ} (hδ : 0<δ)
    (hρ : 0<ρ) (hρ' : ρ<1) (hD : 4<D) (hK : 0≤K) :
    ∀ᶠ c : ℝ in atTop, 1<c ∧ ∃ h : ℝ, 0<h ∧
      ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
        frozenLocalGRH N → let k := max 1 ⌊(Real.log N)^2⌋₊
        trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*(k:ℝ)) →
          LargeShiftFloor δ ρ c K D h N k) → Goal) := by
  have hD1 : 1 ≤ D := by linarith
  have hscale := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [sieved_product_window_floor_suffices hδ hρ hρ' hD hK] with c hc
  obtain ⟨hc,hcrit⟩ := hc
  have hc' : 0<c := by linarith
  have hg := modelGain_pos hc'
  let a := modelGain c/1024
  let H := 4*Real.pi*c+K
  have ha : 0<a := by dsimp only [a]; positivity
  have hH : 0<H := by dsimp only [H]; positivity
  obtain ⟨h,hh,hu⟩ := eventually_conductor_window_mask hc' (by norm_num : 0<(1:ℝ)/64)
  refine ⟨hc,h,hh,fun hwin => hcrit ?_⟩
  filter_upwards [hwin,hu D hD1,eventually_close_shift_floor (show 0<D by linarith) hH hc' hh ha,
    hscale.eventually_ge_atTop (1+1/a),eventually_twice_frozen_rank_le]
    with N hwin hmask hclose hL0 hr'
  intro inst he hex hgrh k hm
  let L := Real.log N
  let r := 2*k
  let J := ⌊Real.exp ((h/4)*L)⌋₊
  change 1+1/a ≤ L at hL0
  have hL1 : 1 ≤ L := by linarith only [hL0,one_div_pos.mpr ha]
  have hL : 0<L := by linarith
  have hbud : 1 ≤ a*L^2 := by
    have hp : 1/a ≤ L := by linarith
    have hs := (div_le_iff₀ ha).mp hp
    have ht := mul_le_mul_of_nonneg_left hL1 hL.le
    linarith only [hs,mul_le_mul_of_nonneg_left ht ha.le]
  obtain ⟨v,hv,V,hdV,hV⟩ := hwin inst he hex hgrh hm
  obtain ⟨U,hdU,hU⟩ := hmask
  let t (j : Fin r) := gridHeight c L j+v
  let s (j : Fin r) := shiftPoint c L v j
  let old := sievedProductWeight N δ ρ
  let clip (p q : ℕ) := if h*L < |Real.log p-L| ∧ h*L < |Real.log q-L| then old p q else 0
  let short (p q : ℕ) := if closeDifference N J p q then clip p q else 0
  have h₀ (p q : ℕ) : 0 ≤ old p q ∧ old p q ≤ 1 := sieved_weight_mem hL1 hδ hρ.le p q
  have h₁ (p q : ℕ) : 0 ≤ short p q ∧ short p q ≤ 1 := by
    dsimp only [short,clip]; split_ifs <;> simp [h₀]
  have h₂ := hclose r hr' t (shift_height_bound hc' hL hr' hv)
  refine ⟨v,hv,V ⊓ U,?_,?_⟩
  · change (Module.finrank ℂ (_ ⧸ V):ℝ) ≤ (r:ℝ)/64 at hdV
    change (Module.finrank ℂ (_ ⧸ U):ℝ) ≤ 1/64*(r:ℝ) at hdU
    have hI : Module.finrank ℂ (_ ⧸ V ⊓ U) ≤ Module.finrank ℂ (_ ⧸ V)+Module.finrank ℂ (_ ⧸ U) := by
      have h₁ := V.finrank_quotient_add_finrank
      have h₂ := U.finrank_quotient_add_finrank
      have h₃ := (V ⊓ U).finrank_quotient_add_finrank
      have h₄ := V.finrank_sup_add_finrank_inf_eq U
      have h₅ := (V ⊔ U).finrank_le
      omega
    have hI' : (Module.finrank ℂ (_ ⧸ V ⊓ U):ℝ) ≤ (Module.finrank ℂ (_ ⧸ V):ℝ)+
        (Module.finrank ℂ (_ ⧸ U):ℝ) := by exact_mod_cast hI
    change (Module.finrank ℂ (_ ⧸ V ⊓ U):ℝ) ≤ (r:ℝ)/32
    linarith only [hdV,hdU,hI']
  · intro z hz
    have he₁ := hU z hz.2 v old (fun p q => by rw [abs_of_nonneg (h₀ p q).1]; exact (h₀ p q).2)
    change |weightedPrimeOff N D s z old-weightedPrimeOff N D s z clip| ≤ ‖z‖^2 at he₁
    have he₂ := h₂ z short h₁ (by
      intro p q hpq
      dsimp only [short,clip] at hpq
      split_ifs at hpq with hc hb
      · exact ⟨hc,hb⟩
      all_goals exact False.elim (hpq rfl))
    change -(a*L^2)*‖z‖^2 ≤ weightedPrimeOff N D s z short at he₂
    have hlarge := hV z hz.1
    change -(modelGain c/512)*L^2*‖z‖^2 ≤ weightedPrimeOff N D s z (largeShiftWindowWeight N δ ρ h) at hlarge
    have hsplit : weightedPrimeOff N D s z clip = weightedPrimeOff N D s z short+
        weightedPrimeOff N D s z (largeShiftWindowWeight N δ ρ h) := by
      rw [←weightedPrimeOff_add]
      congr 1
      funext p q
      exact split_shift_weight _ _ _ (old p q)
    change -(modelGain c/256)*L^2*‖z‖^2 ≤ weightedPrimeOff N D s z old
    have herr := mul_le_mul_of_nonneg_right hbud (sq_nonneg ‖z‖)
    dsimp only [a] at herr he₂
    linarith only [herr,he₂,hsplit,hlarge,(abs_le.mp he₁).1]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.large_shift_floor_suffices
