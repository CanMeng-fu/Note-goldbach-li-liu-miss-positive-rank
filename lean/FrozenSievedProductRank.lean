import FrozenProductWindowRank
import RemoteSievedProductMass
import RemoteTinyWindowMask

noncomputable section
open Filter Finset MeasureTheory ConditionalGoldbach LiLiuPositiveRank LiLiuFrozenReduction

namespace LiLiuRemoteSelberg

def sievedProductWeight (N : ℕ) (δ ρ : ℝ) (p q : ℕ) : ℝ :=
  if (p:ℝ)*q ≤ sievedProductCutoff N ρ then 0 else productWindowWeight N δ p q

theorem sieved_product_window_support {N p q : ℕ} (hn : 1 < N) (hp : 0 < p) (hq : 0 < q)
    {δ ρ : ℝ} (hδ : 0 < δ) (hw : sievedProductWeight N δ ρ p q ≠ 0) :
    ((N:ℝ)*(Real.log N)^ρ)^2 < (p:ℝ)*q ∧ (p:ℝ)*q < Real.exp ((2+δ)*Real.log N) := by
  unfold sievedProductWeight at hw
  split_ifs at hw with h
  · exact False.elim (hw rfl)
  · exact ⟨lt_of_not_ge h,(product_window_support hn hp hq hδ hw).2⟩

def SievedProductFloor (δ ρ c K D : ℝ) (N k : ℕ) : Prop :=
  let L := Real.log N
  let r := 2*k
  ∃ v : ℝ, |v|≤K*L ∧ ∃ V : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
    (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ V):ℝ) ≤ (r:ℝ)/32 ∧ ∀ z ∈ V,
      -(modelGain c/256)*L^2*‖z‖^2 ≤ weightedPrimeOff N D
        (fun j : Fin r => shiftPoint c L v j) z (sievedProductWeight N δ ρ)

private theorem sieved_codim {r : ℕ} (U V : Submodule ℂ (EuclideanSpace ℂ (Fin r))) :
    (Module.finrank ℂ (_ ⧸ U ⊓ V):ℝ) ≤ (Module.finrank ℂ (_ ⧸ U):ℝ)+
      (Module.finrank ℂ (_ ⧸ V):ℝ) := by
  have h₁ := U.finrank_quotient_add_finrank
  have h₂ := V.finrank_quotient_add_finrank
  have h₃ := (U ⊓ V).finrank_quotient_add_finrank
  have h₄ := U.finrank_sup_add_finrank_inf_eq V
  have h₅ := (U ⊔ V).finrank_le
  exact_mod_cast (by omega : Module.finrank ℂ (_ ⧸ U ⊓ V) ≤
    Module.finrank ℂ (_ ⧸ U)+Module.finrank ℂ (_ ⧸ V))

def ProductWeightFloor (c K D : ℝ) (N k : ℕ) (w : ℕ→ℕ→ℝ) : Prop :=
  let L := Real.log N
  let r := 2*k
  ∃ v : ℝ, |v|≤K*L ∧ ∃ V : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
    (Module.finrank ℂ (_ ⧸ V):ℝ) ≤ (r:ℝ)/32 ∧ ∀ z∈V,
      -(modelGain c/256)*L^2*‖z‖^2 ≤ weightedPrimeOff N D
        (fun j : Fin r => shiftPoint c L v j) z w

/-- Bounded changes below the sieve cutoff are absorbed on a small-codimension subspace. -/
theorem product_weight_floor_suffices {δ ρ D K : ℝ}
    (hδ : 0 < δ) (hρ : 0 < ρ) (hρ' : ρ < 1) (hD : 4 < D) (hK : 0 ≤ K) (weight : ℕ → ℕ → ℕ → ℝ)
    (hweight : ∀ᶠ N : ℕ in atTop, ∀ p q : ℕ,
      |productWindowWeight N δ p q-weight N p q|≤1 ∧
      (sievedProductCutoff N ρ < (p:ℝ)*q → productWindowWeight N δ p q=weight N p q)) :
    ∀ᶠ c : ℝ in atTop, 1 < c ∧
      ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
        frozenLocalGRH N → let k := max 1 ⌊(Real.log N)^2⌋₊
        trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*(k:ℝ)) →
          ProductWeightFloor c K D N k (weight N)) → Goal) := by
  have hD1 : 1 ≤ D := by linarith
  have hscale := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [product_window_floor_suffices hδ hD hK] with c hc
  obtain ⟨hc,hcrit⟩ := hc
  have hcp : 0 < c := by linarith
  have hg := modelGain_pos hcp
  let a := modelGain c/512
  have ha : 0 < a := by dsimp only [a]; positivity
  obtain ⟨h,hh,htiny⟩ := eventually_tiny_window_mask hcp (by norm_num : 0 < (1:ℝ)/64)
  refine ⟨hc,fun hwin => hcrit ?_⟩
  filter_upwards [hwin,hweight,htiny D hD1,eventually_sieved_product_mass hD1 hh hρ hρ'
    (show 0 < a/128 by positivity),hscale.eventually_ge_atTop (1+1/a)]
    with N hwin hwgt hsmall hmass hL0
  intro inst he hN hgrh k hm
  let L := Real.log N
  let r := 2*k
  change 1+1/a ≤ L at hL0
  have hL1 : 1 ≤ L := by linarith only [hL0,one_div_pos.mpr ha]
  have hL : 0 < L := by linarith
  have hbudget : 1 ≤ a*L^2 := by
    have h₁ : 1/a ≤ L := by linarith
    have h₂ := (div_le_iff₀ ha).mp h₁
    have h₃ := mul_le_mul_of_nonneg_left hL1 hL.le
    linarith only [h₂,mul_le_mul_of_nonneg_left h₃ ha.le]
  have hX : 1 < Real.exp (D*Real.log N) :=
    Real.one_lt_exp_iff.mpr (mul_pos (by linarith) hL)
  obtain ⟨v,hv,V,hdV,hV⟩ := hwin inst he hN hgrh hm
  obtain ⟨U,hdU,hU⟩ := hsmall
  let s (j : Fin r) := shiftPoint c L v j
  let lo (p q : ℕ) := productWindowWeight N δ p q-weight N p q
  let w (p q : ℕ) := if Real.exp (h*L)<(p:ℝ) ∧ Real.exp (h*L)<(q:ℝ) then lo p q else 0
  have hlo (p q : ℕ) : |lo p q| ≤ 1 := (hwgt p q).1
  have hw (p q : ℕ) : |w p q| ≤ 1 := by dsimp only [w]; split_ifs <;> simp [hlo]
  have hs (j : Fin r) : 0 ≤ (s j).re :=
    (div_pos hcp hL).le.trans_eq (by simp [s,shiftPoint,line])
  have hm' := hmass inst he w (by
    intro p q hpq
    dsimp only [w] at hpq
    split_ifs at hpq with h₁
    · refine ⟨h₁.1,h₁.2,le_of_not_gt fun h => hpq (sub_eq_zero.mpr ((hwgt p q).2 h))⟩
    · exact False.elim (hpq rfl))
  obtain ⟨W,hdW,hW⟩ := weighted_prime_off_of_mass hX (show 0 < a*L^2 by positivity) s hs w hw hm'
  have hdW' : (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W):ℝ) ≤ (r:ℝ)/64 := by
    apply (mul_le_mul_iff_left₀ (show 0 < a*L^2 by positivity)).mp
    change _ ≤ (r:ℝ)/64*(a*L^2)
    calc
      _ ≤ 2*(r:ℝ)*(a/128*L^2) := hdW
      _ = _ := by ring
  refine ⟨v,hv,(V ⊓ U) ⊓ W,?_,?_⟩
  · change (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ V):ℝ) ≤ (r:ℝ)/32 at hdV
    change (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ U):ℝ) ≤ 1/64*(r:ℝ) at hdU
    change (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ (V ⊓ U) ⊓ W):ℝ) ≤ (r:ℝ)/16
    linarith only [hdV,hdU,hdW',sieved_codim V U,sieved_codim (V ⊓ U) W]
  · intro z hz
    have h₁ := hU z hz.1.2 v lo hlo
    change |weightedPrimeOff N D s z lo - weightedPrimeOff N D s z w| ≤ ‖z‖^2 at h₁
    have h₂ := hW z hz.2
    have h₃ := hV z hz.1.1
    change -(modelGain c/256)*L^2*‖z‖^2 ≤ weightedPrimeOff N D s z (weight N) at h₃
    have hsplit : weightedPrimeOff N D s z (productWindowWeight N δ) =
        weightedPrimeOff N D s z lo + weightedPrimeOff N D s z (weight N) := by
      rw [←weightedPrimeOff_add]
      congr 1
      funext p q
      exact (sub_add_cancel _ _).symm
    change -(modelGain c/128)*L^2*‖z‖^2 ≤ weightedPrimeOff N D s z (productWindowWeight N δ)
    have herr := mul_le_mul_of_nonneg_right hbudget (sq_nonneg ‖z‖)
    dsimp only [a] at h₂ herr
    linarith only [h₃,hsplit,(abs_le.mp h₁).1,(abs_le.mp h₂).1,herr]

/-- Only the signed contribution strictly above N²(log N)^(2ρ) and strictly
below N^(2+δ) remains in this sufficient condition for the original rank. -/
theorem sieved_product_window_floor_suffices {δ ρ D K : ℝ}
    (hδ : 0 < δ) (hρ : 0 < ρ) (hρ' : ρ < 1) (hD : 4 < D) (hK : 0 ≤ K) :
    ∀ᶠ c : ℝ in atTop, 1 < c ∧
      ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
        frozenLocalGRH N → let k := max 1 ⌊(Real.log N)^2⌋₊
        trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*(k:ℝ)) →
          SievedProductFloor δ ρ c K D N k) → Goal) := by
  apply product_weight_floor_suffices hδ hρ hρ' hD hK (fun N => sievedProductWeight N δ ρ)
  filter_upwards [] with N p q
  let L := Real.log N
  have hold (p q : ℕ) : |productWindowWeight N δ p q| ≤ 1 := by
    obtain ⟨h₁,h₂⟩ := productRamp_mem (b:=2+δ/2) (y:=logProduct L p q) (half_pos hδ)
    unfold productWindowWeight
    apply abs_le.mpr
    change -1 ≤ 1-(if (p:ℝ)*q≤hyperbolaCutoff N then 1 else 0)-productRamp _ _ (logProduct L p q) ∧ _
    split_ifs <;> constructor <;> linarith
  by_cases h : (p:ℝ)*q ≤ sievedProductCutoff N ρ
  · simpa [sievedProductWeight,h,not_lt.mpr h] using hold p q
  · simp [sievedProductWeight,h]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.sieved_product_window_support
#print axioms LiLiuRemoteSelberg.product_weight_floor_suffices
#print axioms LiLiuRemoteSelberg.sieved_product_window_floor_suffices
