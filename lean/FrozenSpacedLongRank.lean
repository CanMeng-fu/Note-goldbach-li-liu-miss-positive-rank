import FrozenPrimeImbalanceRank
import RemoteReflectedLongSubspace
import RemoteSpacedLongPrimes

noncomputable section
open Filter MeasureTheory ConditionalGoldbach LiLiuPositiveRank LiLiuFrozenReduction

namespace LiLiuRemoteSelberg

def spacedPrimeImbalanceForm {r : ℕ} (N : ℕ) (D δ ρ h κ c : ℝ) (t : Fin r → ℝ)
    (z : EuclideanSpace ℂ (Fin r)) : ℝ :=
  let L := Real.log N
  let X := Real.exp (D*L)
  let M := ⌊X⌋₊
  let A := ⌊Real.exp ((1-h)*L)⌋₊
  let s (j : Fin r) := line (c/L) (t j)
  weightedPrimeOff N D s z (spacedLongPart N A δ ρ h κ) +
    2*(pureShiftImbalance N M A (longResidueCoeff X s z) (smoothPrimeRow X (c/L) t z)
      (shiftWindowEnvelope N M δ ρ h)).re

theorem primeImbalance_spaced_split {r : ℕ} (N : ℕ) (D δ ρ h κ c : ℝ) (t : Fin r → ℝ)
    (z : EuclideanSpace ℂ (Fin r)) :
    let L := Real.log N
    let A := ⌊Real.exp ((1-h)*L)⌋₊
    primeImbalanceForm N D δ ρ h c t z = spacedPrimeImbalanceForm N D δ ρ h κ c t z +
      weightedPrimeOff N D (fun i => line (c/L) (t i)) z (reflectedLongPart N A δ ρ h κ) := by
  intro L A
  let s (j : Fin r) := line (c/L) (t j)
  have hsplit := weightedPrimeOff_add N D s z (reflectedLongPart N A δ ρ h κ) (spacedLongPart N A δ ρ h κ)
  simp only [long_parts_add] at hsplit
  change weightedPrimeOff N D s z (longWindowWeight N A δ ρ h) + _ = (weightedPrimeOff N D s z _ + _) + _
  rw [hsplit]
  ring

def SpacedLongFloor (δ ρ κ c K D h : ℝ) (N k : ℕ) : Prop :=
  let L := Real.log N
  let r := 2*k
  ∃ v : ℝ, |v|≤K*L ∧ ∃ V : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
    (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ V):ℝ) ≤ (r:ℝ)/128 ∧ ∀ z ∈ V,
      -(modelGain c/2048)*L^2*‖z‖^2 ≤
        spacedPrimeImbalanceForm N D δ ρ h κ c (fun j : Fin r => gridHeight c L j+v) z

/-- Only the long pairs separated by more than N(log N)^κ and the ordinary
short-prime imbalance remain. A lower bound for their sum implies the exact frozen goal. -/
theorem spaced_long_floor_suffices {δ ρ κ D K : ℝ} (hδ : 0<δ)
    (hρ : 0<ρ) (hρ' : ρ<1) (hκ : 0<κ) (hκ' : κ<1) (hD : 4<D) (hK : 0≤K) :
    ∀ᶠ c : ℝ in atTop, 1<c ∧ ∃ h : ℝ, 0<h ∧
      ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
        frozenLocalGRH N → let k := max 1 ⌊(Real.log N)^2⌋₊
        trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*(k:ℝ)) →
          SpacedLongFloor δ ρ κ c K D h N k) → Goal) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [prime_imbalance_floor_suffices hδ hρ hρ' hD hK] with c hcrit
  obtain ⟨hc,h,hh,hcrit⟩ := hcrit
  have hc' : 0<c := by linarith
  have hg := modelGain_pos hc'
  let a := modelGain c/2048
  have ha : 0<a := by dsimp only [a]; positivity
  refine ⟨hc,h,hh,fun ham => hcrit ?_⟩
  filter_upwards [ham,eventually_reflected_long_subspace (show 1≤D by linarith) hκ hκ'
    (show 0<(1:ℝ)/128 by norm_num) ha,hlog.eventually_ge_atTop 1] with N ham hsub hL1
  intro inst he hN hgrh k hm
  let L := Real.log N
  let r := 2*k
  let A := ⌊Real.exp ((1-h)*L)⌋₊
  let w := reflectedLongPart N A δ ρ h κ
  let t (j : Fin r) := gridHeight c L j
  have hL : 0<L := zero_lt_one.trans_le hL1
  obtain ⟨v,hv,V,hdV,hV⟩ := ham inst he hN hgrh hm
  obtain ⟨U,hdU,hU⟩ := hsub he r t
  refine ⟨v,hv,V ⊓ U,?_,?_⟩
  · have codim (P Q : Submodule ℂ (EuclideanSpace ℂ (Fin r))) :
        Module.finrank ℂ (_ ⧸ P ⊓ Q) ≤ Module.finrank ℂ (_ ⧸ P)+Module.finrank ℂ (_ ⧸ Q) := by
      have h₁ := P.finrank_quotient_add_finrank
      have h₂ := Q.finrank_quotient_add_finrank
      have h₃ := (P ⊓ Q).finrank_quotient_add_finrank
      have h₄ := P.finrank_sup_add_finrank_inf_eq Q
      have h₅ := (P ⊔ Q).finrank_le
      omega
    have hI' : (Module.finrank ℂ (_ ⧸ V ⊓ U):ℝ) ≤ (Module.finrank ℂ (_ ⧸ V):ℝ)+
        (Module.finrank ℂ (_ ⧸ U):ℝ) := by exact_mod_cast codim V U
    change (Module.finrank ℂ (_ ⧸ V):ℝ) ≤ (r:ℝ)/128 at hdV
    change (Module.finrank ℂ (_ ⧸ V ⊓ U):ℝ) ≤ (r:ℝ)/64
    linarith only [hdV,hdU,hI']
  · intro z hz
    have hw (p q : ℕ) : |w p q|≤1 := by
      have hb := largeShiftWindowWeight_abs_le hL1 hδ hρ.le h p q
      dsimp only [w,reflectedLongPart,longWindowWeight]
      split_ifs <;> simp_all only [abs_zero,zero_le_one]
    have hs (p q : ℕ) (hw' : w p q≠0) : reflectedNear N (reflectionWidth N κ) p q := by
      by_contra hn
      exact hw' (ite_eq_right hn)
    have hrem := (abs_le.mp (hU z hz.2 v (c/L) (div_nonneg hc'.le hL.le) w hw hs)).1
    have hmain := hV z hz.1
    change -(modelGain c/2048)*L^2*‖z‖^2 ≤ spacedPrimeImbalanceForm N D δ ρ h κ c (fun j => t j+v) z at hmain
    change -(modelGain c/1024)*L^2*‖z‖^2 ≤ primeImbalanceForm N D δ ρ h c (fun j => t j+v) z
    rw [primeImbalance_spaced_split (κ:=κ)]
    dsimp only [a] at hrem
    linarith only [hmain,hrem]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.primeImbalance_spaced_split
#print axioms LiLiuRemoteSelberg.spaced_long_floor_suffices
