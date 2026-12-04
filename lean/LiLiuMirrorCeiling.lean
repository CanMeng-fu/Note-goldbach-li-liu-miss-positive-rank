import LiLiuActualMirrorRank

namespace LiLiuPositiveRank

open MeasureTheory Filter ArithmeticFunction Finset

theorem physicalWeight_half_le {N : ℕ} (hN : 3 ≤ N) {u : ℝ}
    (hu : 3/8 ≤ u) : 1/2 ≤ physicalWeight N u := by
  have hn : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hnu : (1 : ℝ) ≤ N * u := by nlinarith [mul_nonneg (sub_nonneg.mpr hn) (by linarith : 0 ≤ u)]
  have hl := Real.log_nonneg hnu
  have hnlog : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  unfold physicalWeight
  apply (le_div_iff₀ (add_pos (Real.exp_pos _) (Real.exp_pos _))).2
  have ha := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
    (by positivity : 0 ≤ 2 * (1 / Real.log N)) (neg_nonpos.mpr hl))
  have hb := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos
    (by norm_num : 0 ≤ 2 * (1/8 : ℝ)) (neg_nonpos.mpr hl))
  linarith

/-- A uniform lower bound for the Hardy energy of any smooth central test. -/
theorem central_physicalEnergy_lower {N : ℕ} (hN : 3 ≤ N) {f : ℝ → ℝ}
    (hs : ContDiff ℝ 1 f) (hSup : tsupport f ⊆ Set.Icc (3/8 : ℝ) (5/8)) :
    ((9/256 : ℝ) * (∫ u : ℝ, deriv f u^2) - (1/8 : ℝ) * (∫ u : ℝ, f u^2)) /
      (2*Real.pi) ≤ physicalEnergy N f := by
  have hc : HasCompactSupport f := isCompact_Icc.of_isClosed_subset isClosed_closure hSup
  have hi : Integrable (fun u => f u ^ 2) := (hs.continuous.pow 2).integrable_of_hasCompactSupport
    (by simpa [sq] using (hc.mul_right (f' := f)))
  have hdi : Integrable (fun u => deriv f u ^ 2) :=
    ((hs.continuous_deriv (by simp)).pow 2).integrable_of_hasCompactSupport
      (by simpa [sq] using (hc.deriv.mul_right (f' := deriv f)))
  let g := fun u : ℝ => physicalWeight N u * (f u/2-u*deriv f u)^2
  have hgi : Integrable g := by
    have hw : Measurable (physicalWeight N) := by
      unfold physicalWeight
      fun_prop
    have hmeas : Measurable g := by
      exact hw.mul (((hs.continuous.measurable.div_const 2).sub
        (measurable_id.mul (hs.continuous_deriv (by simp)).measurable)).pow_const 2)
    apply ((hi.add hdi).const_mul (Real.exp 2)).mono' hmeas.aestronglyMeasurable
    filter_upwards with u
    have hpos : 0 ≤ physicalWeight N u := by unfold physicalWeight; positivity
    rw [Real.norm_of_nonneg (mul_nonneg hpos (sq_nonneg _) : 0 ≤ g u)]
    by_cases h : u ∈ Set.Icc (3/8 : ℝ) (5/8)
    · obtain ⟨hl, hh⟩ := h
      apply (mul_le_mul_of_nonneg_right (physicalWeight_le_exp_two (by omega : 1 < N)
        (by linarith) (by linarith)) (sq_nonneg _)).trans
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      have hu2 : 2 * u^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ 5/8+u by linarith)]
      have hb := mul_le_mul_of_nonneg_right hu2 (sq_nonneg (deriv f u))
      change (f u / 2 - u * deriv f u)^2 ≤ f u^2 + deriv f u^2
      nlinarith [sq_nonneg (f u / 2 + u * deriv f u), sq_nonneg (f u)]
    · have hz : f u = 0 := image_eq_zero_of_notMem_tsupport (fun hu => h (hSup hu))
      have hd : deriv f u = 0 := image_eq_zero_of_notMem_tsupport (fun hu => h (hSup (tsupport_deriv_subset hu)))
      simp [hz, hd]
  have hlo (u : ℝ) : (9/256 : ℝ) * deriv f u ^ 2 - (1/8 : ℝ) * f u ^ 2 ≤ g u := by
    by_cases h : u ∈ Set.Icc (3/8 : ℝ) (5/8)
    · apply le_trans _ (mul_le_mul_of_nonneg_right (physicalWeight_half_le hN h.1) (sq_nonneg _))
      have hq : (3/8 : ℝ)^2 ≤ u^2 := by nlinarith [h.1, mul_self_le_mul_self (by norm_num) h.1]
      have hh := mul_le_mul_of_nonneg_right hq (sq_nonneg (deriv f u))
      nlinarith [sq_nonneg (f u - u * deriv f u)]
    · have hz : f u = 0 := image_eq_zero_of_notMem_tsupport (fun hu => h (hSup hu))
      have hd : deriv f u = 0 := image_eq_zero_of_notMem_tsupport (fun hu => h (hSup (tsupport_deriv_subset hu)))
      simp [g, hz, hd]
  have hm := integral_mono ((hdi.const_mul (9/256)).sub (hi.const_mul (1/8))) hgi hlo
  simp only [Pi.sub_apply, integral_sub (hdi.const_mul _) (hi.const_mul _),
    integral_const_mul] at hm
  exact div_le_div_of_nonneg_right hm (by positivity)

/-- The norm cost from the derivative persists in every direction of this family. -/
theorem mirrorTest_physicalEnergy_lower {N r : ℕ} (hN : 3 ≤ N) (hr : 0 < r)
    (a : Fin (2*r) → ℝ) (ha : (∑ i, a i ^ 2) = 1) :
    (9 * (r : ℝ)^2 * (∫ v : ℝ, deriv mirrorProfile v ^ 2) /
      (∫ v : ℝ, mirrorProfile v ^ 2) - 1/8) / (2 * Real.pi) ≤
        physicalEnergy N (mirrorTest r a) := by
  have hSup : tsupport (mirrorTest r a) ⊆ Set.Icc (3/8 : ℝ) (5/8) := by
    apply closure_minimal _ isClosed_Icc
    intro u hu
    by_contra h
    exact hu (mirrorTest_eq_zero_of_outside hr a h)
  have h := central_physicalEnergy_lower hN ((mirrorTest_smooth a).of_le (by simp)) hSup
  rw [mirrorTest_mass hr, mirrorTest_deriv_energy hr, ha, mul_one, mul_one] at h
  apply le_trans _ h
  apply le_of_eq
  ring

/-- At large ranks the derivative cost exceeds four times the square-root budget. -/
theorem eventually_sqrt_budget_le_mirror_cost {D A : ℝ} (hD : 0 < D) (hA : 0 < A) :
    ∀ᶠ k : ℕ in atTop,
      4 * Real.sqrt (Real.exp 2 / (2 * Real.pi) * (1 + 256*(k : ℝ)^2*D/A)) ≤
        (9*(k : ℝ)^2*D/A - 1/8)/(2 * Real.pi) := by
  let c := Real.sqrt (Real.exp 2 / (2 * Real.pi) * (1 + 256*D/A))
  let b := 9*D/A
  have hb : 0 < b := by dsimp [b]; positivity
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  obtain ⟨K, hK⟩ := exists_nat_gt ((8 * Real.pi * c + 1)/b)
  filter_upwards [eventually_ge_atTop K, eventually_ge_atTop 1] with k hKk hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hbk := (div_le_iff₀ hb).mp (hK.le.trans (Nat.cast_le.mpr hKk))
  have hs : Real.sqrt (Real.exp 2 / (2 * Real.pi) * (1 + 256*(k : ℝ)^2*D/A)) ≤ c*k := by
    apply (Real.sqrt_le_left (mul_nonneg hc hk0)).2
    rw [mul_pow, show c^2 = _ from Real.sq_sqrt (by positivity :
      0 ≤ Real.exp 2 / (2 * Real.pi) * (1 + 256*D/A))]
    have hkk : 1 ≤ (k : ℝ)^2 := by nlinarith
    rw [mul_assoc (Real.exp 2 / (2 * Real.pi)) (1 + 256 * D / A) ((k : ℝ)^2)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc
      1 + 256 * (k : ℝ)^2 * D / A ≤ (k : ℝ)^2 + 256 * (k : ℝ)^2 * D / A :=
        add_le_add hkk le_rfl
      _ = (1 + 256*D/A) * (k : ℝ)^2 := by ring
  apply (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 4)).trans
  apply (le_div_iff₀ (by positivity : 0 < 2 * Real.pi)).2
  have hmul := mul_le_mul_of_nonneg_right hbk hk0
  dsimp [b] at hmul
  calc
    4 * (c * (k : ℝ)) * (2 * Real.pi) ≤ (8 * Real.pi * c + 1) * k - 1/8 := by
      linarith only [hk1]
    _ ≤ (k : ℝ) * (9 * D / A) * k - 1/8 := sub_le_sub_right hmul _
    _ = _ := by ring

/-- In the exact scale-k mirror family no unit direction gives a strict
Rayleigh witness at the frozen high cutoff once k is sufficiently large. -/
theorem exact_scale_mirror_ceiling :
    let D := ∫ v : ℝ, deriv mirrorProfile v ^ 2
    let A := ∫ v : ℝ, mirrorProfile v ^ 2
    let U := fun k : ℕ => Real.exp 2 / (2 * Real.pi) * (1 + 256*(k : ℝ)^2*D/A)
    ∀ᶠ k : ℕ in atTop, ∀ (N : ℕ) (hN : 3 ≤ N) (hk : 0 < k)
      (x : Fin (2*k) → ℝ), (∑ i, x i^2) = 1 →
      let v := hardyVectorMap N k (by omega) hk x
      mirrorPhysicalForm N k (singularSeries N) x ≤
        singularSeries N / (4 * Real.sqrt (U k)) * ‖v‖^2 := by
  dsimp only
  filter_upwards [eventually_sqrt_budget_le_mirror_cost mirror_energy_pos mirror_mass_pos]
    with k hcost
  intro N hN hk x hx
  let σ := singularSeries N
  let U := Real.exp 2 / (2 * Real.pi) * (1 + 256*(k : ℝ)^2 *
    (∫ v : ℝ, deriv mirrorProfile v ^ 2) / (∫ v : ℝ, mirrorProfile v ^ 2))
  have hσ : 0 < σ := by
    obtain ⟨c, hc, hfloor⟩ := frozen_product_and_floor.2
    exact hc.trans_le (hfloor N)
  have hd := mirror_energy_pos
  have ha := mirror_mass_pos
  have hU : 0 < U := by dsimp [U]; positivity
  have hv : 4 * Real.sqrt U ≤ ‖hardyVectorMap N k (by omega) hk x‖^2 := by
    rw [hardyVectorMap_norm_physical]
    exact hcost.trans (mirrorTest_physicalEnergy_lower hN hk x hx)
  apply (mirror_quadratic_le_sigma (by omega : 0 < N) hk x hx rfl).trans
  calc
    σ = σ / (4 * Real.sqrt U) * (4 * Real.sqrt U) := by
      rw [div_mul_cancel₀ _ (by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_left hv (by positivity)

end LiLiuPositiveRank
