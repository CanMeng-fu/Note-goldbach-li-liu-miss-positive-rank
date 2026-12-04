import RemoteRieszKernelLimit

noncomputable section
open ConditionalGoldbach Complex Filter LiLiuPositiveRank
open scoped Topology ComplexConjugate

namespace LiLiuRemoteRiesz

/-- Bound for a single logarithmic derivative at the specified point. -/
def entryLogBound (N : ℕ) (s : ℂ) : ℝ :=
  (112/(s.re/2)^2) * Real.log (34*((N:ℝ)*(|s.im|+2)))

/-- Error for one normalized Riesz polynomial. -/
def entryLogError (N : ℕ) (X : ℝ) (s : ℂ) : ℝ :=
  (4*7168/Real.pi) * X^(-(s.re/2)) / (s.re/2)^3 *
    (Real.log (34*((N:ℝ)*(|s.im|+2)))+1)

/-- Error radius for one normalized Hardy kernel entry. -/
def entryRadius (N : ℕ) [NeZero N] (X : ℝ) (s z : ℂ) : ℝ :=
  ((2/(N.totient:ℝ)) * ((oddCharacters N).card:ℝ)) *
    (entryLogBound N s * entryLogError N X z + entryLogError N X s * entryLogBound N z +
      entryLogError N X s * entryLogError N X z) / ‖(1+s)*(1+conj z)‖

private theorem entryLog_bounds {N : ℕ} [NeZero N] (hN : 4 ≤ N)
    (hg : frozenLocalGRH N) {X : ℝ} (hX : 2 ≤ X) {s : ℂ} (hs : StripPoint N s)
    (χ : Character N) (hχ : χ ≠ 1) :
    ‖logDerivative χ s‖ ≤ entryLogBound N s ∧
    ‖finiteLog χ s X - logDerivative χ s‖ ≤ entryLogError N X s := by
  have hNr : (1:ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have ha := (one_div_pos.mpr (Real.log_pos hNr)).trans hs.1
  have hd : 0 < s.re/2 := by linarith
  have hh : s.re/2 ≤ 1/8 := by linarith [hs.2]
  have hl : line (2*(s.re/2)) s.im = s := by
    rw [show 2*(s.re/2) = s.re by ring]
    exact Complex.re_add_im s
  constructor
  · have h := LiLiuRemotePole.logDerivative_disk_explicit hd (by linarith) hN hg χ hχ
      (σ:=2*(s.re/2)) ⟨by linarith, by linarith⟩ s.im
    simpa only [hl, entryLogBound] using h
  · have h := primePolynomial_approx hN hg χ hχ hd hh hX s.im
    simpa only [hl, finiteLog, entryLogError, norm_sub_rev (logDerivative χ s)] using h

private theorem product_sub_le {a b a' b' : ℂ} {A B E F : ℝ}
    (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) (he : ‖a'-a‖ ≤ E) (hf : ‖b'-b‖ ≤ F) :
    ‖a'*conj b' - a*conj b‖ ≤ A*F + E*B + E*F := by
  have hdiff : a'*conj b' - a*conj b =
      a*conj (b'-b) + (a'-a)*conj b + (a'-a)*conj (b'-b) := by
    simp only [map_sub]
    ring
  rw [hdiff]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) le_rfl).trans
  simp only [norm_mul, Complex.norm_conj]
  exact add_le_add (add_le_add
    (mul_le_mul ha hf (norm_nonneg _) ((norm_nonneg _).trans ha))
    (mul_le_mul he hb (norm_nonneg _) ((norm_nonneg _).trans he)))
    (mul_le_mul he hf (norm_nonneg _) ((norm_nonneg _).trans he))

theorem approximateHardyKernel_error_le {N : ℕ} [NeZero N] (hN : 4 ≤ N)
    (hg : frozenLocalGRH N) {X : ℝ} (hX : 2 ≤ X) {s z : ℂ}
    (hs : StripPoint N s) (hz : StripPoint N z) :
    ‖approximateHardyKernel N X s z - frozenHardyKernel N s z‖ ≤ entryRadius N X s z := by
  let f (χ : Character N) := finiteLog χ s X * conj (finiteLog χ z X)
  let g (χ : Character N) := logDerivative χ s * conj (logDerivative χ z)
  let P := entryLogBound N s * entryLogError N X z + entryLogError N X s * entryLogBound N z +
    entryLogError N X s * entryLogError N X z
  have hsum : ‖∑ χ ∈ oddCharacters N, (f χ - g χ)‖ ≤ ((oddCharacters N).card:ℝ)*P := by
    apply (norm_sum_le _ _).trans
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro χ hχ
    have hn := odd_character_ne_one χ (Finset.mem_filter.mp hχ).2
    obtain ⟨ha, he⟩ := entryLog_bounds hN hg hX hs χ hn
    obtain ⟨hb, hf⟩ := entryLog_bounds hN hg hX hz χ hn
    exact product_sub_le ha hb he hf
  have hdiff : approximateHardyKernel N X s z - frozenHardyKernel N s z =
      (2/(N.totient:ℂ))*(∑ χ ∈ oddCharacters N, (f χ-g χ)) / ((1+s)*(1+conj z)) := by
    rw [← LiLiuHardyBridge.kernel_agrees]
    simp only [approximateHardyKernel, weightedKernel, ConditionalGoldbach.residual,
      characterKernel, conj_conj, Finset.sum_sub_distrib, f, g]
    ring
  rw [hdiff, norm_div, norm_mul]
  unfold entryRadius
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  have hc : ‖2/(N.totient:ℂ)‖ = 2/(N.totient:ℝ) := by simp
  rw [hc, mul_assoc]
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

private theorem entryLogError_tendsto {N : ℕ} {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun n : ℕ => entryLogError N n s) atTop (𝓝 0) := by
  have hp : Tendsto (fun n : ℕ => (n:ℝ)^(-(s.re/2))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by positivity : 0 < s.re/2)).comp tendsto_natCast_atTop_atTop
  simpa [entryLogError] using (((hp.const_mul (4*7168/Real.pi)).div_const ((s.re/2)^3)).mul_const
    (Real.log (34*((N:ℝ)*(|s.im|+2)))+1))

theorem entryRadius_tendsto_zero {N : ℕ} [NeZero N] (hN : 4 ≤ N) {s z : ℂ}
    (hs : StripPoint N s) (hz : StripPoint N z) :
    Tendsto (fun n : ℕ => entryRadius N n s z) atTop (𝓝 0) := by
  have hNr : (1:ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have ha := one_div_pos.mpr (Real.log_pos hNr)
  have es := entryLogError_tendsto (N:=N) (ha.trans hs.1)
  have ez := entryLogError_tendsto (N:=N) (ha.trans hz.1)
  have hp := ((ez.const_mul (entryLogBound N s)).add (es.mul_const (entryLogBound N z))).add
    (es.mul ez)
  simpa [entryRadius] using (hp.const_mul ((2/(N.totient:ℝ))*((oddCharacters N).card:ℝ))).div_const
    ‖(1+s)*(1+conj z)‖

end LiLiuRemoteRiesz

#print axioms LiLiuRemoteRiesz.approximateHardyKernel_error_le
#print axioms LiLiuRemoteRiesz.entryRadius_tendsto_zero
