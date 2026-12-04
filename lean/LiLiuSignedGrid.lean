import LiLiuGridPoint
import LiLiuCentralSignedMass

namespace LiLiuPositiveRank

open MeasureTheory Set Filter

/-- No reflection symmetry is assumed. A small total central Mangoldt mass
controls the arithmetic term even when the test changes sign. -/
theorem signed_grid_form_le {N n : ℕ} (hN : 3 ≤ N) (hn : 0 < n)
    {σ : ℝ} (hσ : 0 ≤ σ) (hsmall : centralMangoldtMass N ≤ σ/(n : ℝ))
    {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hs : tsupport f ⊆ Icc (3/8 : ℝ) (5/8))
    (hz : ∀ i : ℕ, i < n → f (3/8 + i*(1/(4*(n : ℝ)))) = 0) :
    7*(n : ℝ)^2 * reflectedForm N σ f ≤ 160*Real.pi*σ * physicalEnergy N f := by
  let A := ∫ u : ℝ, f u^2
  let D := ∫ u : ℝ, deriv f u^2
  let E := physicalEnergy N f
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : 1 ≤ (n : ℝ)^2 := by nlinarith [sq_nonneg ((n : ℝ)-1)]
  have ha : 0 ≤ A := integral_nonneg (fun u => sq_nonneg _)
  have hd : 0 ≤ D := integral_nonneg (fun u => sq_nonneg _)
  have hm : 7*(n : ℝ)^2*A ≤ 32*Real.pi*E := central_grid_mass_energy hN hn hf hs hz
  have hbase := (div_le_iff₀ (show 0 < 2*Real.pi by positivity)).mp
    (central_physicalEnergy_lower hN hf hs)
  change 9/256*D-1/8*A ≤ E*(2*Real.pi) at hbase
  have heD : 7*D ≤ 512*Real.pi*E := by
    nlinarith only [hm, hbase, mul_le_mul_of_nonneg_right hn2 ha]
  let B := (1/(4*(n : ℝ)))*D
  have hb : 0 ≤ B := by dsimp [B]; positivity
  have hsup : ∀ u, f u^2 ≤ B := by
    intro u
    exact central_grid_point_sq_le hn hf hs hz u
  have hform := reflectedForm_le_window_mass (N := N) hσ hf hs hb hsup
  change reflectedForm N σ f ≤ σ*A+B*centralMangoldtMass N at hform
  have hprice : 7*(n : ℝ)^2*(B*(σ/(n : ℝ))) = (7*D)*σ/4 := by
    dsimp [B]; field_simp
  have h := mul_le_mul_of_nonneg_left
    (hform.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsmall hb)))
    (show 0 ≤ 7*(n : ℝ)^2 by positivity)
  rw [mul_add, hprice] at h
  change _ ≤ 160*Real.pi*σ*E
  linarith only [h, mul_le_mul_of_nonneg_left hm hσ, mul_le_mul_of_nonneg_right heD hσ]

theorem signed_central_dimension {N n d : ℕ} (hN : 3 ≤ N) (hn : 0 < n)
    (F : (Fin d → ℝ) →ₗ[ℝ] (ℝ → ℝ)) (σ t : ℝ) (hσ : 0 ≤ σ)
    (hsmall : centralMangoldtMass N ≤ σ/(n : ℝ))
    (hthreshold : 160*Real.pi*σ ≤ (7*(n : ℝ)^2)*t)
    (hf : ∀ x, ContDiff ℝ 1 (F x)) (hs : ∀ x, tsupport (F x) ⊆ Icc (3/8 : ℝ) (5/8))
    (hpos : ∀ x, x ≠ 0 → t * physicalEnergy N (F x) < reflectedForm N σ (F x)) :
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
  have hh := signed_grid_form_le hN hn hσ hsmall (hf x) (hs x) hk
  have hE : 0 ≤ physicalEnergy N (F x) := by
    apply div_nonneg _ (by positivity)
    apply integral_nonneg
    intro u
    apply mul_nonneg _ (sq_nonneg _)
    unfold physicalWeight
    positivity
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have ht := mul_le_mul_of_nonneg_right hthreshold hE
  have hp := mul_lt_mul_of_pos_left (hpos x hx0) (show 0 < 7*(n : ℝ)^2 by positivity)
  linarith only [hh, ht, hp]

private theorem choose_grid_scale (A a b : ℝ) (hA : 0 < A) (ha : 0 < a) (hb : 0 < b) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in Filter.atTop,
      ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ C * Real.sqrt (k : ℝ) ∧
        n*A ≤ 16*(k : ℝ) ∧
        640 * Real.pi * Real.sqrt (a*(1+b*(k : ℝ)^2)) ≤ 7*(n : ℝ)^2 := by
  let B := Real.sqrt (a*(1+b))
  let L := Real.sqrt (640*Real.pi*B/7)
  have hB : 0 < B := by dsimp [B]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have ht : Filter.Tendsto (fun k : ℕ => Real.sqrt (k : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine ⟨L+1, by positivity, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (1 : ℕ), ht.eventually_ge_atTop ((L+1)*A/16)]
    with k hk hlarge
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hroot : 1 ≤ Real.sqrt (k : ℝ) := by
    simpa using (Real.sqrt_le_sqrt hk1)
  let n := ⌈L * Real.sqrt (k : ℝ)⌉₊
  have hlo : L*Real.sqrt (k : ℝ) ≤ n := Nat.le_ceil _
  have hhi : (n : ℝ) ≤ (L+1)*Real.sqrt (k : ℝ) := by
    have hceil := (Nat.ceil_lt_add_one (mul_nonneg hL.le (Real.sqrt_nonneg (k : ℝ)))).le
    dsimp [n]
    linarith only [hceil, hroot]
  have hU : Real.sqrt (a*(1+b*(k : ℝ)^2)) ≤ B*k := by
    apply (Real.sqrt_le_left (by positivity : 0 ≤ B*(k : ℝ))).mpr
    rw [mul_pow, show B^2 = a*(1+b) from Real.sq_sqrt (by positivity)]
    have hkk : 1 ≤ (k : ℝ)^2 := by nlinarith only [hk1, sq_nonneg ((k : ℝ)-1)]
    nlinarith only [mul_le_mul_of_nonneg_left hkk ha.le]
  refine ⟨n, Nat.one_le_ceil_iff.mpr (mul_pos hL (by positivity)), hhi, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right hlarge (Real.sqrt_nonneg (k : ℝ))
    change (L+1)*A/16 * Real.sqrt (k : ℝ) ≤ _ at h
    have hk2 := Real.sq_sqrt (Nat.cast_nonneg k : 0 ≤ (k : ℝ))
    nlinarith only [h, hk2, mul_le_mul_of_nonneg_right hhi hA.le]
  · have hsq := pow_le_pow_left₀ (mul_nonneg hL.le (Real.sqrt_nonneg _)) hlo 2
    rw [mul_pow, show L^2 = 640*Real.pi*B/7 from Real.sq_sqrt (by positivity),
      Real.sq_sqrt (Nat.cast_nonneg k)] at hsq
    linarith only [mul_le_mul_of_nonneg_left hU (by positivity : 0 ≤ 640*Real.pi), hsq]

/-- At the original threshold, every strictly positive real family in the
complete central physical window has at most C sqrt(k) dimensions, even
when its functions are asymmetric and change sign. -/
theorem signed_central_ceiling_at_frozen_cutoff :
    let A := ∫ u : ℝ, mirrorProfile u^2
    let D := ∫ u : ℝ, deriv mirrorProfile u^2
    let U := fun k : ℕ => Real.exp 2 / (2*Real.pi) * (1 + 256*(k : ℝ)^2*D/A)
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in Filter.atTop,
      let k := max 1 ⌊(Real.log N)^2⌋₊
      let σ := singularSeries N
      trueCentralMass N ≤ A*σ/(32*k) →
      ∀ d : ℕ, ∀ F : (Fin d → ℝ) →ₗ[ℝ] (ℝ → ℝ),
      (∀ x, ContDiff ℝ 1 (F x)) → (∀ x, tsupport (F x) ⊆ Icc (3/8 : ℝ) (5/8)) →
      (∀ x, x ≠ 0 → σ/(4*Real.sqrt (U k)) * physicalEnergy N (F x) < reflectedForm N σ (F x)) →
        (d : ℝ) ≤ C*Real.sqrt (k : ℝ) := by
  intro A D U
  let a := Real.exp 2 / (2*Real.pi)
  let b := 256*D/A
  have hA : 0 < A := mirror_mass_pos
  have hD : 0 < D := mirror_energy_pos
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨C, hc, hg⟩ := choose_grid_scale A a b hA ha hb
  obtain ⟨σ₀, h₀, hfloor⟩ := frozen_product_and_floor.2
  have hk : Filter.Tendsto (fun N : ℕ => max 1 ⌊(Real.log N)^2⌋₊) Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_mono (fun _ => le_max_right _ _)
    exact tendsto_nat_floor_atTop.comp ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))))
  refine ⟨C, hc, ?_⟩
  filter_upwards [hk.eventually hg, eventually_centralMangoldtMass, Filter.eventually_ge_atTop (3 : ℕ)]
    with N hgrid hmass hN
  intro k σ hm d F hf hs hp
  obtain ⟨n, hn, hnHi, hcost, hU⟩ := hgrid
  have hσ : 0 < σ := h₀.trans_le (hfloor N)
  have hkr : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k from lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _))
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsmall : centralMangoldtMass N ≤ σ/(n : ℝ) := by
    apply (hmass hm).trans
    apply (div_le_div_iff₀ (by positivity : 0 < 16*(k : ℝ)) hn').mpr
    linarith only [mul_le_mul_of_nonneg_right hcost hσ.le]
  have hid : U k = a*(1+b*(k : ℝ)^2) := by dsimp [U, a, b]; ring
  have hroot : 0 < 4*Real.sqrt (U k) := by rw [hid]; positivity
  apply le_trans (Nat.cast_le.mpr (signed_central_dimension hN hn F σ _ hσ.le hsmall _ hf hs hp)) hnHi
  rw [← mul_div_assoc, le_div_iff₀ hroot, hid]
  linarith only [mul_le_mul_of_nonneg_right hU hσ.le]

end LiLiuPositiveRank

#print axioms LiLiuPositiveRank.signed_central_ceiling_at_frozen_cutoff
