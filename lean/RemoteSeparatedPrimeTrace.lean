import RemoteOffHeightExpansion

noncomputable section
open Finset Filter ConditionalGoldbach

namespace LiLiuRemoteSelberg

/-- One height distribution controls all separated pairs in the original form,
with uniform choice of real part, base heights, and bounded pair weights. -/
theorem eventually_separated_pair_mean {D γ a : ℝ} (hD : 0<D) (hγ : 0<γ) (ha : 0<a) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, let L := Real.log N
      ∃ (d : ℝ) (n m : ℕ), 0<d ∧ 0<n ∧ (m:ℝ)*n*d≤K*L ∧
        ∀ r : ℕ, (r:ℝ)≤2*L^2 → ∀ σ : ℝ, 0≤σ → ∀ (t : Fin r → ℝ) (z : EuclideanSpace ℂ (Fin r))
        (w : ℕ → ℕ → ℝ), (∀ p q, |w p q|≤1) → (∀ p q, w p q≠0 → γ≤abs (Real.log q-Real.log p)) →
        ‖heightBox d n (offHeightSum N D σ t z w) m 0‖ ≤ a*‖z‖^2 := by
  obtain ⟨C,hC,hmass⟩ := off_height_mass
  let E := D+1
  obtain ⟨K,hK,hgap⟩ := eventually_box_gap_scale hD hγ (show 0<E by dsimp only [E]; linarith)
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hlim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp hl
  refine ⟨K,hK,?_⟩
  filter_upwards [hgap,hl.eventually_ge_atTop 1,hlim.eventually_le_const (show 0<a/(4*C) by positivity)]
    with N hgap hL1 hsmall
  intro L
  obtain ⟨d,n,m,hd,hn,hmd,hu⟩ := hgap
  refine ⟨d,n,m,hd,hn,hmd,?_⟩
  intro r hr σ hσ t z w hw hs
  let S := offHeightPrimes N D
  let X := Real.exp (D*L)
  let b := offHeightCoeff N D σ t z w
  have hL : 0<L := zero_lt_one.trans_le hL1
  have hX : 1<X := Real.one_lt_exp_iff.mpr (mul_pos hD hL)
  have hlog (p : ℕ) (hp : p∈S) : Real.log p≤D*L := by
    have hp' := (show largePrimeAt N p from (mem_filter.mp hp).2).1.pos
    have hpM : p≤⌊X⌋₊ := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)
    exact (Real.log_le_log (Nat.cast_pos.mpr hp') ((Nat.cast_le.mpr hpM).trans (Nat.floor_le (Real.exp_pos _).le))).trans_eq (Real.log_exp _)
  have hcell (e : ℕ×ℕ) (he : e∈S ×ˢ S) : ‖b e*(boxFactor d n (offHeightFreq e))^m‖ ≤ ‖b e‖*Real.exp (-E*L) := by
    by_cases hb : b e=0
    · simp [hb]
    have hw' : w e.1 e.2≠0 := by
      intro hzero
      exact hb (by simp [b,offHeightCoeff,hzero])
    obtain ⟨hp,hq⟩ := mem_product.mp he
    have hhi : abs (offHeightFreq e)≤D*L := abs_le.mpr (by
      dsimp only [offHeightFreq]
      constructor <;> linarith only [hlog e.1 hp,hlog e.2 hq,Real.log_natCast_nonneg e.1,Real.log_natCast_nonneg e.2])
    rw [norm_mul,norm_pow]
    exact mul_le_mul_of_nonneg_left (hu _ (hs _ _ hw') hhi) (norm_nonneg _)
  unfold offHeightSum
  rw [heightBox_exp_sum]
  apply ((norm_sum_le ..).trans (sum_le_sum hcell)).trans
  rw [←sum_mul]
  have hfull := hmass hX hσ t z w hw
  change (∑ e∈S ×ˢ S, ‖b e‖)≤C*(r:ℝ)^2*X*‖z‖^2 at hfull
  apply (mul_le_mul_of_nonneg_right hfull (Real.exp_pos _).le).trans
  have he : X*Real.exp (-E*L) = Real.exp (-L) := by
    rw [show X=Real.exp (D*L) from rfl,←Real.exp_add]
    congr 1
    dsimp only [E]; ring
  change L^4*Real.exp (-L) ≤ a/(4*C) at hsmall
  have hcoef : C*(r:ℝ)^2*Real.exp (-L)≤a := calc
    _ ≤ C*(2*L^2)^2*Real.exp (-L) := by gcongr
    _ = (L^4*Real.exp (-L))*(4*C) := by ring
    _ ≤ _ := (le_div_iff₀ (by positivity)).mp hsmall
  calc
    _ = (C*(r:ℝ)^2*Real.exp (-L))*‖z‖^2 := by rw [←he]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)

/-- At a single height, any prescribed finite family of actual prime forms
has almost nonnegative total contribution from separated endpoints. -/
theorem eventually_separated_pair_trace {ι : Type*} {D γ a : ℝ} (hD : 0<D) (hγ : 0<γ) (ha : 0<a) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, let L := Real.log N
      ∀ r : ℕ, (r:ℝ)≤2*L^2 → ∀ σ : ℝ, 0≤σ → ∀ (t : Fin r → ℝ)
      (I : Finset ι) (Z : ι → EuclideanSpace ℂ (Fin r)) (w : ι → ℕ → ℕ → ℝ),
      (∀ i∈I, ∀ p q, |w i p q|≤1) → (∀ i∈I, ∀ p q, w i p q≠0 → γ≤abs (Real.log q-Real.log p)) →
      ∃ v : ℝ, 0≤v ∧ v≤K*L ∧ -(a*∑ i∈I,‖Z i‖^2) ≤
        ∑ i∈I, weightedPrimeOff N D (fun j => line σ (t j+v)) (Z i) (w i) := by
  obtain ⟨K,hK,hm⟩ := eventually_separated_pair_mean hD hγ ha
  refine ⟨K,hK,?_⟩
  filter_upwards [hm] with N hm
  intro L r hr σ hσ t I Z w hw hsep
  obtain ⟨d,n,m,hd,hn,hl,hb⟩ := hm
  let F (i : ι) := offHeightSum N D σ t (Z i) (fun p q => -w i p q)
  have hmean (i : ι) (hi : i∈I) : ‖heightBox d n (F i) m 0‖ ≤ a*‖Z i‖^2 := by
    apply hb r hr σ hσ t (Z i) _ (fun p q => by simpa only [abs_neg] using hw i hi p q)
    intro p q h
    exact hsep i hi p q (fun he => h (by rw [he,neg_zero]))
  obtain ⟨j,hj,hs⟩ := exists_heightBox_le_sample d n (fun v => ∑ i∈I,F i v) m hn
  let v := (j:ℝ)*d
  have hj' : (j:ℝ)≤(m:ℝ)*n := by exact_mod_cast hj.trans (Nat.mul_le_mul_left m (Nat.sub_le ..))
  refine ⟨v,mul_nonneg (Nat.cast_nonneg _) hd.le,(mul_le_mul_of_nonneg_right hj' hd.le).trans hl,?_⟩
  rw [heightBox_finset_sum,Complex.re_sum,Complex.re_sum] at hs
  have hu := hs.trans (sum_le_sum fun i hi => (Complex.re_le_norm _).trans (hmean i hi))
  have hf (i : ι) : (F i v).re = -weightedPrimeOff N D (fun j => line σ (t j+v)) (Z i) (w i) := by
    dsimp only [F]
    rw [offHeightSum_re]
    simp only [weightedPrimeOff,mul_neg,←sum_neg_distrib]
    apply sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    split <;> simp
  change (∑ i∈I,(F i v).re) ≤ _ at hu
  simp_rw [hf] at hu
  rw [sum_neg_distrib,←mul_sum] at hu
  linarith only [hu]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_separated_pair_mean
#print axioms LiLiuRemoteSelberg.eventually_separated_pair_trace
