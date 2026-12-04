import SelectedRankCurve

noncomputable section
open MeasureTheory Filter LiLiuPositiveRank LiLiuMirrorPairTrace ConditionalGoldbach
namespace LiLiuSelectedMirror

/-- The central trace estimate holds even at cell scales finer than k.
A single eigenbasis has a strictly positive quantitative tail of every rank. -/
theorem all_positive_ranks :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], let k := max 1 ⌊(Real.log N)^2⌋₊
      let σ := LiLiuPositiveRank.singularSeries N
      let H := Lp ℂ 2 (LiLiuPositiveRank.hardyMeasure N)
      Even N → Real.exp 10 < (N:ℝ) → frozenLocalGRH N →
      trueCentralMass N ≤ (∫ v : ℝ,mirrorProfile v^2)*σ/(32*k) →
      ∃ (basis : HilbertBasis ℕ ℂ H) (μ : ℕ → ℝ) (T : H →L[ℂ] H),
        frozenRealizes N T ∧ IsCompactOperator T ∧ IsSelfAdjoint T ∧
        Summable (fun j => μ j^2) ∧ (∀ j,T (basis j)=(μ j:ℂ) • basis j) ∧
        (∀ m : ℕ, 0 < m → ∃ ix : Fin m → ℕ, Function.Injective ix ∧
          ∀ i,σ/(3*budget m) < μ (ix i)) ∧ Set.Infinite {j | 0 < μ j} := by
  classical
  filter_upwards [eventually_loss_trace] with N loss
  intro instN k σ H he hl hg hm
  obtain ⟨hbig,_,ha⟩ := large_parameters hl
  let T := residualOperator ha N
  obtain ⟨_,_,comp,adj,_,⟨sp⟩,_⟩ := proposition_5_3 N he hl hg ha
  have realizes := LiLiuHardyBridge.realizes_of_upstream_pairing N (by omega) hg T
    (proposition_5_4_kernel_pairing N he hl hg ha)
  obtain ⟨_,h₀,floor⟩ := frozen_product_and_floor.2
  have hσ : 0<σ := h₀.trans_le (floor N)
  have hk_nat : 1 ≤ k := le_max_left ..
  have hk : (1:ℝ) ≤ k := by exact_mod_cast hk_nat
  have all (m : ℕ) (hmpos : 0 < m) : ∃ ix : Fin m → ℕ, Function.Injective ix ∧
      ∀ i,σ/(3*budget m) < sp.values (ix i) := by
    let t := σ/(3*budget m)
    have hu := budget_pos m
    have ht : 0<t := by dsimp only [t]; positivity
    have htrace := loss hm m hmpos
    change (∑ i,pairLoss N m i)≤(m:ℝ)*σ/(2*k) at htrace
    have htr : (∑ i,pairLoss N m i)<((2*m-m+1:ℕ):ℝ)*(σ/2) := by
      have h1 : (m:ℝ)*σ/(2*k)≤(m:ℝ)*σ/2 :=
        div_le_div_of_nonneg_left (by positivity) (by norm_num) (by linarith only [hk])
      have heq : 2*m-m+1=m+1 := by omega
      rw [heq,Nat.cast_add,Nat.cast_one]
      linarith only [htrace,h1,hσ]
    apply rank_of_loss_trace hmpos (by omega : m≤2*m) he hl hg ha
      (b:=σ/2) (half_pos hσ) ht htr (A:=budget m) _ _ sp.basis sp.values sp.diagonal sp.squareSummable
    · change σ/(3*budget m)*budget m < σ-σ/2
      rw [show σ/(3*budget m)*budget m=σ/3 by field_simp]
      linarith only [hσ]
    · exact fun x hx => mirrorTest_physicalEnergy_le (by omega) hmpos x hx
  refine ⟨sp.basis,sp.values,T,realizes,comp,adj,sp.squareSummable,sp.diagonal,all,?_⟩
  intro hfin
  let s : Finset ℕ := hfin.toFinset
  obtain ⟨ix,hinj,hi⟩ := all (s.card+1) (by omega)
  let f (i : Fin (s.card+1)) : s := ⟨ix i,hfin.mem_toFinset.mpr
    ((div_pos hσ (mul_pos (by norm_num) (budget_pos _))).trans (hi i))⟩
  have hcard := Fintype.card_le_of_injective f (fun i j hij => hinj (congrArg Subtype.val hij))
  simp only [Fintype.card_fin,Fintype.card_coe] at hcard
  omega

end LiLiuSelectedMirror
#print axioms LiLiuSelectedMirror.all_positive_ranks
