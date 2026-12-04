import RemoteProductRamp
import RemoteLowProductOff
import RemoteProductDiagonal

noncomputable section
open Filter Finset MeasureTheory ConditionalGoldbach LiLiuPositiveRank LiLiuFrozenReduction
open scoped Topology

namespace LiLiuRemoteSelberg

def productWindowWeight (N : ℕ) (δ : ℝ) (p q : ℕ) : ℝ :=
  1-(if (p:ℝ)*q≤hyperbolaCutoff N then 1 else 0)-
    productRamp (2+δ/2) (δ/2) (logProduct (Real.log N) p q)

/-- Every retained pair lies in a prescribed band around the square of the conductor. -/
theorem product_window_support {N p q : ℕ} (hn : 1<N) (hp : 0<p) (hq : 0<q)
    {δ : ℝ} (hδ : 0<δ) (hw : productWindowWeight N δ p q ≠ 0) :
    hyperbolaCutoff N < (p:ℝ)*q ∧ (p:ℝ)*q < Real.exp ((2+δ)*Real.log N) := by
  let L := Real.log N
  let y := logProduct L p q
  have hn' : 0<(N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hL : 0<L := Real.log_pos (by exact_mod_cast hn)
  have hp' : 0<(p:ℝ) := Nat.cast_pos.mpr hp
  have hq' : 0<(q:ℝ) := Nat.cast_pos.mpr hq
  have hlog : y*L=Real.log ((p:ℝ)*q) := by
    rw [Real.log_mul hp'.ne' hq'.ne']; exact div_mul_cancel₀ _ hL.ne'
  have hcut : hyperbolaCutoff N ≤ (N:ℝ)^2 := by
    have h1 : 1≤(1+L)^5 := one_le_pow₀ (by linarith)
    exact pow_le_pow_left₀ (by positivity : 0≤(N:ℝ)/(1+L)^5) (div_le_self hn'.le h1) 2
  have hlow (hs : (p:ℝ)*q≤hyperbolaCutoff N) : y≤2 := by
    have hl := Real.log_le_log (mul_pos hp' hq') (hs.trans hcut)
    rw [←hlog,Real.log_pow,Nat.cast_ofNat] at hl
    exact (mul_le_mul_iff_left₀ hL).mp hl
  have hP : hyperbolaCutoff N < (p:ℝ)*q := by
    by_contra! hs
    have hz := productRamp_zero (half_pos hδ) (show y≤2+δ/2 by linarith only [hlow hs,hδ])
    exact hw (by simpa only [productWindowWeight,ite_eq_left hs,sub_self,zero_sub,neg_eq_zero] using hz)
  have hy : y<2+δ := by
    by_contra! hy
    have ho := productRamp_one (half_pos hδ) (show 2+δ/2+δ/2≤y by linarith)
    apply hw
    change 1-(if (p:ℝ)*q≤hyperbolaCutoff N then 1 else 0)-productRamp _ _ y=0
    rw [ite_eq_right (not_le.mpr hP),ho]; ring
  refine ⟨hP,?_⟩
  rw [←Real.log_lt_iff_lt_exp (mul_pos hp' hq'),←hlog]
  exact mul_lt_mul_of_pos_right hy hL

def ProductWindowFloor (δ c K D : ℝ) (N k : ℕ) : Prop :=
  let L := Real.log N
  let r := 2*k
  ∃ v : ℝ, |v|≤K*L ∧ ∃ V : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
    (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ V):ℝ) ≤ (r:ℝ)/16 ∧ ∀ z ∈ V,
      -(modelGain c/128)*L^2*‖z‖^2 ≤ weightedPrimeOff N D
        (fun j : Fin r => shiftPoint c L v j) z (productWindowWeight N δ)

private theorem window_codim {r : ℕ} (U V : Submodule ℂ (EuclideanSpace ℂ (Fin r))) :
    (Module.finrank ℂ (_ ⧸ U ⊓ V):ℝ) ≤ (Module.finrank ℂ (_ ⧸ U):ℝ)+(Module.finrank ℂ (_ ⧸ V):ℝ) := by
  have h₁ := U.finrank_quotient_add_finrank
  have h₂ := V.finrank_quotient_add_finrank
  have h₃ := (U ⊓ V).finrank_quotient_add_finrank
  have h₄ := U.finrank_sup_add_finrank_inf_eq V
  have h₅ := (U ⊔ V).finrank_le
  exact_mod_cast (by omega : Module.finrank ℂ (_ ⧸ U ⊓ V) ≤
    Module.finrank ℂ (_ ⧸ U)+Module.finrank ℂ (_ ⧸ V))

/-- The frozen rank follows from a signed lower bound involving only products
above N²/(1+log N)^10 and below N^(2+δ), for any prescribed δ>0. -/
theorem product_window_floor_suffices {δ D K : ℝ} (hδ : 0<δ) (hD : 4<D) (hK : 0≤K) :
    ∀ᶠ c : ℝ in atTop, 1<c ∧
      ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
        frozenLocalGRH N → let k := max 1 ⌊(Real.log N)^2⌋₊
        trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*(k:ℝ)) →
          ProductWindowFloor δ c K D N k) → Goal) := by
  let b := 2+δ/2
  have hb : 2<b := by dsimp [b]; linarith
  have hθ : 0<(1:ℝ)/16 := by norm_num
  have hD1 : 1≤D := by linarith
  have hq : 0<(1:ℝ)/24 := by norm_num
  have heps : 0<(1:ℝ)/128 := by norm_num
  filter_upwards [eventually_preset_gram hD (div_pos hθ (by norm_num : (0:ℝ)<3)) hq,
    eventually_preset_diagonal_loss hD (div_pos hθ (by norm_num : (0:ℝ)<3)) hq,
    eventually_large_product_ramp hD1 hb (half_pos hδ) hθ heps,
    eventually_product_diagonal_le (show 1<b/2 by linarith) heps] with c hgr hdg hram hdia
  obtain ⟨hc,hdia⟩ := hdia
  have hcp := zero_lt_one.trans hc
  have hg := modelGain_pos hcp
  let H := 4*Real.pi*c+K
  have hH : 0≤H := by dsimp [H]; positivity
  have hscale : (1/24:ℝ)*modelGain c = modelGain c/8/3 := by ring
  have hgr := hgr H hH
  rw [hscale] at hgr hdg
  let J (n : ℕ) := lowPowerMax n 1
  have hcmp := offDiagonal_comparison_of_parts J (lowPowerMax_controlled zero_lt_one
    (by norm_num : (1:ℝ)<2)) hD1 hθ (show 0 < modelGain c/8 by positivity) hgr hdg
  have hp := bounded_prime_pair_floor_suffices_given zero_lt_one (by norm_num : (1:ℝ)<2)
    hc hK D hD1 (offDiagonal_surplus_of_comparison J hcmp)
  have hcrit := bounded_large_prime_floor_suffices_given hc hK D hD1 hp
  refine ⟨hc,fun hwin => hcrit ?_⟩
  filter_upwards [hwin,hram H hH,hdia D (by linarith),
    eventually_low_product_off hD1 (show 0 < modelGain c/128 by positivity),
    eventually_twice_frozen_rank_le,eventually_ge_atTop (4:ℕ)] with N hwin hram hdia hlow hsize hn
  intro inst he hN hgrh k hm
  let L := Real.log N
  let r := 2*k
  have hL : 0<L := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  obtain ⟨v,hv,V,hdV,hV⟩ := hwin inst he hN hgrh hm
  let t (j : Fin r) := gridHeight c L j+v
  let s (j : Fin r) := shiftPoint c L v j
  obtain ⟨W,hdW,hW⟩ := hram inst he (show GRH N from hgrh) r t (shift_height_bound hcp hL hsize hv)
  refine ⟨v,hv,V ⊓ W,?_,?_⟩
  · change (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ V):ℝ)≤(r:ℝ)/16 at hdV
    change (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W):ℝ)≤(r:ℝ)*(1/16) at hdW
    change (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ V ⊓ W):ℝ)≤(r:ℝ)/8
    linarith only [hdV,hdW,window_codim (r:=r) V W]
  · intro z hz
    let lo (p q : ℕ) : ℝ := if (p:ℝ)*q≤hyperbolaCutoff N then 1 else 0
    let hi (p q : ℕ) := productRamp b (δ/2) (logProduct L p q)
    let mid := productWindowWeight N δ
    let B := (modelGain c/128)*L^2*‖z‖^2
    have hsmall := hlow inst he r hsize s (fun j => by simpa [s,shiftPoint,line] using
      (div_nonneg hcp.le hL.le)) z
    change |weightedPrimeOff N D s z lo|≤B at hsmall
    have hw := hW z hz.2
    have hfactor : (1/128:ℝ)*modelGain c=modelGain c/128 := by ring
    rw [hfactor] at hw
    change ‖weightedPrimeGram N D s z hi‖ ≤ B at hw
    have hdz := hdia r hsize v z
    rw [hfactor] at hdz
    have hdiag : weightedPrimeDiag N D s z hi ≤ B := by
      apply le_trans _ hdz
      apply weighted_prime_diag_le_pruned N D (Real.exp (b/2*L)) s z hi
      · exact fun p => (productRamp_mem (half_pos hδ)).2
      · intro p hp
        apply productRamp_zero (half_pos hδ)
        by_cases hp0 : p=0
        · subst p
          change (Real.log (0:ℝ)+Real.log 0)/L≤b
          simp only [Real.log_zero,zero_add,zero_div]; linarith
        have hlog := (Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hp0)) hp).trans_eq (Real.log_exp _)
        apply (div_le_iff₀ hL).mpr
        linarith only [hlog]
    have hhi := (abs_le.mp ((Complex.abs_re_le_norm _).trans hw)).1
    rw [weightedPrimeGram_re he hn] at hhi
    have hmid := hV z hz.1
    change -(modelGain c/128)*L^2*‖z‖^2≤weightedPrimeOff N D s z mid at hmid
    have hsplit : largePrimeFarOffDiagonal N 0 D s z = weightedPrimeOff N D s z lo +
        weightedPrimeOff N D s z mid + weightedPrimeOff N D s z hi := by
      rw [←weightedPrimeOff_one,←weightedPrimeOff_add,←weightedPrimeOff_add]
      congr 1
      funext p q
      dsimp only [lo,mid,hi,productWindowWeight,b,L]
      ring
    change -(modelGain c/32)*L^2*‖z‖^2 ≤ largePrimeFarOffDiagonal N 0 D s z
    dsimp only [B] at hhi hdiag hsmall
    linarith only [hsplit,hhi,hdiag,(abs_le.mp hsmall).1,hmid]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.product_window_support
#print axioms LiLiuRemoteSelberg.product_window_floor_suffices
