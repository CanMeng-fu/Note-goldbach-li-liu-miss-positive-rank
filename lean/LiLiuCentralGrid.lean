import LiLiuMirrorCeiling

namespace LiLiuPositiveRank

open MeasureTheory Set

theorem point_sq_le_cell {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {a b x : ℝ}
    (hx : x ∈ Icc a b) (hz : f a = 0) :
    f x ^ 2 ≤ (b-a) * (∫ u in a..b, deriv f u ^ 2) := by
  have hdc := hf.continuous_deriv le_rfl
  have he (p q : ℝ) (hpq : p ≤ q) : 0 ≤ ∫ u in p..q, deriv f u^2 :=
    intervalIntegral.integral_nonneg hpq (fun u _ => sq_nonneg _)
  have hab := hx.1.trans hx.2
  rcases eq_or_lt_of_le hx.1 with hax | hax
  · subst x
    simpa [hz] using mul_nonneg (sub_nonneg.mpr hab) (he a b hab)
  let c := f x / (x-a)
  have hcx : (x-a)*c = f x := by dsimp [c]; field_simp [sub_ne_zero.mpr hax.ne']
  let d := deriv f
  have hdc' : Continuous d := hdc
  have hdft : (∫ u in a..x, d u) = f x := by
    rw [intervalIntegral.integral_deriv_eq_sub (fun u _ => hf.differentiable (by simp) u)
      (hdc.intervalIntegrable _ _), hz, sub_zero]
  have hsq : 0 ≤ ∫ u in a..x, (d u ^ 2 - (2*c)*d u + c^2) :=
    intervalIntegral.integral_nonneg hax.le (fun u _ => by nlinarith [sq_nonneg (d u-c)])
  have h1 : IntervalIntegrable (fun u => d u^2) volume a x :=
    (hdc'.pow 2).intervalIntegrable a x
  have h2 := (hdc'.const_mul (2*c)).intervalIntegrable (μ := volume) a x
  have h12 : IntervalIntegrable (fun u => d u^2 - (2*c)*d u) volume a x := h1.sub h2
  have h3 : IntervalIntegrable (fun _ : ℝ => c^2) volume a x := continuous_const.intervalIntegrable _ _
  rw [intervalIntegral.integral_add h12 h3,
    intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul, hdft,
    intervalIntegral.integral_const, smul_eq_mul, ← hcx] at hsq
  have hbase : f x ^ 2 ≤ (x-a)*(∫ u in a..x, d u^2) := by
    rw [← hcx]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hax.le) hsq]
  apply hbase.trans
  apply mul_le_mul (sub_le_sub_right hx.2 a) _ (he a x hax.le) (sub_nonneg.mpr hab)
  exact intervalIntegral.integral_mono_interval le_rfl hax.le hx.2
    (Filter.Eventually.of_forall fun _ => sq_nonneg _) ((hdc.pow 2).intervalIntegrable _ _)

private theorem cell_mass_le {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) {a b : ℝ}
    (hab : a ≤ b) (hz : f a = 0) :
    (∫ u in a..b, f u^2) ≤ (b-a)^2 * (∫ u in a..b, deriv f u^2) := by
  let B := (b-a) * (∫ u in a..b, deriv f u ^ 2)
  have h : (∫ u in a..b, f u^2) ≤ ∫ _ in a..b, B :=
    intervalIntegral.integral_mono_on hab ((hf.continuous.pow 2).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _) (fun _ hx => point_sq_le_cell hf hx hz)
  apply h.trans_eq
  simp only [intervalIntegral.integral_const, smul_eq_mul, B]
  ring

/-- Nodal Poincaré estimate for arbitrary smooth test functions. -/
theorem grid_mass_le {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (a δ : ℝ) (hδ : 0 ≤ δ)
    (n : ℕ) (hz : ∀ i : ℕ, i < n → f (a + i*δ) = 0) :
    (∫ u in a..(a+n*δ), f u ^ 2) ≤ δ^2 * (∫ u in a..(a+n*δ), deriv f u ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let b := a + n*δ
    let e := a + (n+1 : ℕ)*δ
    have hedge : e-b = δ := by dsimp [e,b]; push_cast; ring
    have hcell := cell_mass_le hf (a := b) (b := e) (by linarith)
      (hz n (Nat.lt_succ_self n))
    rw [hedge] at hcell
    have prior := ih (fun i hi => hz i (Nat.lt_succ_of_lt hi))
    have h0 : Continuous (fun u => f u ^ 2) := hf.continuous.pow 2
    have h1 : Continuous (fun u => deriv f u ^ 2) := (hf.continuous_deriv le_rfl).pow 2
    change (∫ u in a..e, f u^2) ≤ δ^2 * (∫ u in a..e, deriv f u^2)
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (h0.intervalIntegrable a b) (h0.intervalIntegrable b e),
        ← intervalIntegral.integral_add_adjacent_intervals
          (h1.intervalIntegrable a b) (h1.intervalIntegrable b e), mul_add]
    exact add_le_add prior hcell

private theorem central_interval (g : ℝ → ℝ) (hs : tsupport g ⊆ Icc (3/8 : ℝ) (5/8)) :
    (∫ u in (3/8 : ℝ)..(5/8), g u^2) = ∫ u : ℝ, g u^2 := by
  rw [intervalIntegral.integral_of_le (by norm_num : (3/8 : ℝ) ≤ 5/8),
    ← integral_Icc_eq_integral_Ioc]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro u hu
  simp [image_eq_zero_of_notMem_tsupport (fun h => hu (hs h))]

/-- If a central test vanishes on this grid, its mass-to-energy ratio is at
most 32π/(7n²). The estimate makes no restriction on the local shape. -/
theorem central_grid_mass_energy {N n : ℕ} (hN : 3 ≤ N) (hn : 0 < n)
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hs : tsupport f ⊆ Icc (3/8 : ℝ) (5/8))
    (hz : ∀ i : ℕ, i < n → f (3/8 + i * (1/(4*(n : ℝ)))) = 0) :
    7*(n : ℝ)^2 * (∫ u : ℝ, f u^2) ≤ 32*Real.pi * physicalEnergy N f := by
  let δ := 1 / (4 * (n : ℝ))
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hend : 3/8 + n*δ = (5/8 : ℝ) := by dsimp [δ]; field_simp; ring
  have hmass := grid_mass_le hf (3/8) δ hδ n hz
  rw [hend, central_interval f hs, central_interval (deriv f) (tsupport_deriv_subset.trans hs)] at hmass
  have hd := central_physicalEnergy_lower hN hf hs
  have henergy := (div_le_iff₀ (show 0 < 2*Real.pi by positivity)).mp hd
  have hscaled : 16*(n : ℝ)^2 * (∫ u : ℝ, f u^2) ≤ ∫ u : ℝ, deriv f u^2 := by
    have hp := mul_le_mul_of_nonneg_left hmass (by positivity : 0 ≤ 16*(n : ℝ)^2)
    have he : 16*(n : ℝ)^2*δ^2=1 := by dsimp [δ]; field_simp; ring
    rwa [← mul_assoc, he, one_mul] at hp
  have hmass0 : 0 ≤ ∫ u : ℝ, f u^2 := integral_nonneg (fun u => sq_nonneg _)
  have hn2 : 1 ≤ (n : ℝ)^2 := by nlinarith only [hn1, sq_nonneg ((n : ℝ)-1)]
  nlinarith only [hscaled, henergy, mul_le_mul_of_nonneg_right hn2 hmass0]

/-- A central family whose every direction exceeds t in the mass-to-energy
sense has at most n real dimensions when 32πσ ≤ 7 n²t. -/
theorem central_positive_test_dimension {N n d : ℕ} (hN : 3 ≤ N) (hn : 0 < n)
    (F : (Fin d → ℝ) →ₗ[ℝ] (ℝ → ℝ)) (σ t : ℝ) (hσ : 0 ≤ σ)
    (hthreshold : (32*Real.pi)*σ ≤ (7*(n : ℝ)^2)*t)
    (hf : ∀ x, ContDiff ℝ 1 (F x)) (hs : ∀ x, tsupport (F x) ⊆ Icc (3/8 : ℝ) (5/8))
    (hpos : ∀ x, x ≠ 0 → t * physicalEnergy N (F x) < σ * (∫ u : ℝ, F x u^2)) :
    d ≤ n := by
  classical
  by_contra! h
  let node (i : Fin n) : ℝ := 3/8 + (i.val : ℝ) * (1/(4*(n : ℝ)))
  let L : (Fin d → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    LinearMap.pi (fun i => (LinearMap.proj (node i)).comp F)
  have hd : Module.finrank ℝ (Fin n → ℝ) < Module.finrank ℝ (Fin d → ℝ) := by simpa using h
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hd)
  have hk (i : ℕ) (hi : i < n) : F x (node ⟨i, hi⟩) = 0 :=
    congrFun (LinearMap.mem_ker.mp hx) (⟨i, hi⟩ : Fin n)
  have hg := central_grid_mass_energy hN hn (hf x) (hs x) hk
  have hE : 0 ≤ physicalEnergy N (F x) := by
    apply div_nonneg _ (by positivity)
    apply integral_nonneg
    intro u
    apply mul_nonneg _ (sq_nonneg _)
    unfold physicalWeight
    positivity
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hlow := mul_le_mul_of_nonneg_right hthreshold hE
  have hupp := mul_le_mul_of_nonneg_left hg hσ
  have hp := mul_lt_mul_of_pos_left (hpos x hx0) (show 0 < 7*(n : ℝ)^2 by positivity)
  linarith only [hlow, hupp, hp]

noncomputable def reflectedForm (N : ℕ) (σ : ℝ) (f : ℝ → ℝ) : ℝ :=
  σ * (∫ u : ℝ, f u * f (1-u)) -
  (∑ m ∈ (Finset.Ico 1 N).filter (fun m => Nat.Coprime m N),
    ArithmeticFunction.vonMangoldt m * ArithmeticFunction.vonMangoldt (N-m) *
      f ((m : ℝ)/N) * f (((N-m : ℕ) : ℝ)/N)) / N

theorem reflectedForm_le_mass {N : ℕ} (hN : 0 < N) {f : ℝ → ℝ} (σ : ℝ)
    (hsym : ∀ u, f (1-u) = f u) : reflectedForm N σ f ≤ σ*(∫ u : ℝ, f u^2) := by
  unfold reflectedForm
  simp only [hsym, ← sq]
  apply sub_le_self
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply Finset.sum_nonneg
  intro m hm
  have hmN := (Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1).2.le
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Nat.cast_sub hmN, sub_div, div_self hn, hsym, mul_assoc _ (f _), ← sq]
  exact mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
    ArithmeticFunction.vonMangoldt_nonneg) (sq_nonneg _)

/-- The bound applies to the signed physical form for every symmetric central
family, irrespective of how its test functions are chosen. -/
theorem central_reflected_positive_dimension {N n d : ℕ} (hN : 3 ≤ N) (hn : 0 < n)
    (F : (Fin d → ℝ) →ₗ[ℝ] (ℝ → ℝ)) (σ t : ℝ) (hσ : 0 ≤ σ)
    (hthreshold : (32*Real.pi)*σ ≤ (7*(n : ℝ)^2)*t)
    (hf : ∀ x, ContDiff ℝ 1 (F x)) (hs : ∀ x, tsupport (F x) ⊆ Icc (3/8 : ℝ) (5/8))
    (href : ∀ x u, F x (1-u) = F x u)
    (hpos : ∀ x, x ≠ 0 → t * physicalEnergy N (F x) < reflectedForm N σ (F x)) :
    d ≤ n :=
  central_positive_test_dimension hN hn F σ t hσ hthreshold hf hs fun x hx =>
    (hpos x hx).trans_le (reflectedForm_le_mass (by omega) σ (href x))

/-- An explicit ceiling at the exact cutoff, uniform over central symmetric
families. Substituting the frozen Uₖ of order k² gives order sqrt(k). -/
theorem central_reflected_dimension_at_cutoff {N d : ℕ} (hN : 3 ≤ N)
    (F : (Fin d → ℝ) →ₗ[ℝ] (ℝ → ℝ)) {σ U : ℝ} (hσ : 0 < σ) (hU : 0 < U)
    (hf : ∀ x, ContDiff ℝ 1 (F x)) (hs : ∀ x, tsupport (F x) ⊆ Icc (3/8 : ℝ) (5/8))
    (href : ∀ x u, F x (1-u) = F x u)
    (hpos : ∀ x, x ≠ 0 → σ/(4*Real.sqrt U) * physicalEnergy N (F x) < reflectedForm N σ (F x)) :
    d ≤ ⌈Real.sqrt (128*Real.pi*Real.sqrt U/7)⌉₊ := by
  let B := 128*Real.pi*Real.sqrt U/7
  have hB : 0 < B := by dsimp [B]; positivity
  let n := ⌈Real.sqrt B⌉₊
  have hn : 1 ≤ n := Nat.one_le_ceil_iff.mpr (Real.sqrt_pos_of_pos hB)
  apply central_reflected_positive_dimension hN hn F σ _ hσ.le _ hf hs href hpos
  have hge := Nat.le_ceil (Real.sqrt B)
  have hb : B ≤ (n : ℝ)^2 := by
    rw [← Real.sq_sqrt hB.le]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hge 2
  have hroot : 0 < 4*Real.sqrt U := by positivity
  rw [← mul_div_assoc, le_div_iff₀ hroot]
  have hmul := mul_le_mul_of_nonneg_right hb hσ.le
  dsimp [B] at hmul
  linarith only [hmul]

end LiLiuPositiveRank

#print axioms LiLiuPositiveRank.central_positive_test_dimension
#print axioms LiLiuPositiveRank.central_reflected_positive_dimension
#print axioms LiLiuPositiveRank.central_reflected_dimension_at_cutoff
