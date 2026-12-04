import ConditionalGoldbach.Proofs.DensitySeries
import Mathlib

noncomputable section

namespace LiLiuRemoteDiagonal

open Filter ConditionalGoldbach ArithmeticFunction
open scoped Topology

private def high (n : ℕ) : ℝ :=
  if n.Prime then 0 else Real.log n * mangoldt n / n

private def highMap (u : Nat.Primes × ℕ) : ℕ := u.1.val ^ (u.2 + 2)

private theorem highMap_inj : Function.Injective highMap := by
  let f : Nat.Primes × ℕ → Nat.Primes × ℕ := Prod.map id (· + 1)
  have hf : Function.Injective f := Function.Injective.prodMap Function.injective_id
    (add_left_injective 1)
  exact (Subtype.val_injective.comp Nat.Primes.prodNatEquiv.injective).comp hf

private theorem high_outside (n : ℕ) (hn : n ∉ Set.range highMap) : high n = 0 := by
  by_cases hp : n.Prime
  · simp [high, hp]
  by_cases hpow : IsPrimePow n
  · obtain ⟨p,k,hp',hk,rfl⟩ := (isPrimePow_nat_iff _).mp hpow
    have hk2 : 2 ≤ k := by
      by_contra! h
      have : k = 1 := by omega
      exact hp (by simpa [this] using hp')
    exact (hn ⟨(⟨p,hp'⟩,k-2), by simp [highMap, Nat.sub_add_cancel hk2]⟩).elim
  · simp [high, hp, mangoldt, vonMangoldt_eq_zero_iff.mpr hpow]

private def primeWeight (p : Nat.Primes) : ℝ := Real.log p ^ 2 / (p : ℝ)^2

private theorem sum_primeWeight : Summable primeWeight := by
  have ha := LSeriesSummable_logMul_of_lt_re (f := LSeries.logMul 1)
    (s := (2 : ℂ)) (by
      rw [LSeries.abscissaOfAbsConv_logMul, LSeries.abscissaOfAbsConv_one, ← EReal.coe_one]
      exact_mod_cast (by norm_num : (1 : ℝ) < (2 : ℂ).re))
  apply (ha.norm.subtype Nat.Prime).congr
  intro p
  have hp : p.val ≠ 0 := p.prop.ne_zero
  simp [primeWeight, LSeries.norm_term_eq, hp, LSeries.logMul, ← Complex.natCast_log,
    abs_of_nonneg (Real.log_natCast_nonneg _), sq]

private def geomWeight (k : ℕ) : ℝ := ((k : ℝ) + 2) * (1/2 : ℝ)^k

private theorem sum_geomWeight : Summable geomWeight := by
  have h₁ := summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1/2 : ℝ)) (by norm_num)
  have h₂ := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)).mul_left 2
  change Summable fun k : ℕ => ((k : ℝ)+2)*(1/2 : ℝ)^k
  simpa [add_mul] using h₁.add h₂

theorem summable_higher_powers : Summable high := by
  apply (highMap_inj.summable_iff (fun n hn => high_outside n hn)).mp
  apply (sum_primeWeight.mul_of_nonneg sum_geomWeight
    (fun _ => by unfold primeWeight; positivity) (fun _ => by unfold geomWeight; positivity)).of_nonneg_of_le
  · intro u
    dsimp only [Function.comp_apply]
    unfold high
    split <;> positivity [vonMangoldt_nonneg (n := highMap u), Real.log_natCast_nonneg (highMap u)]
  · rintro ⟨p,k⟩
    have hp : 0 < (p : ℝ) := by exact_mod_cast p.prop.pos
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast p.prop.two_le
    have hi : (p : ℝ)⁻¹ ≤ 1/2 := by rw [one_div]; exact inv_anti₀ (by norm_num) hp2
    have hi' := pow_le_pow_left₀ (inv_nonneg.mpr hp.le) hi k
    change high (p.val ^ (k+2)) ≤ primeWeight p * geomWeight k
    simp only [high, Nat.Prime.not_prime_pow (by omega : 2 ≤ k+2), ite_false,
      mangoldt, vonMangoldt_apply_pow (by omega : k+2 ≠ 0), vonMangoldt_apply_prime p.prop,
      Nat.cast_pow, Real.log_pow, Nat.cast_add, Nat.cast_ofNat, primeWeight, geomWeight]
    calc
      _ = (Real.log p ^ 2 / (p : ℝ)^2 * ((k : ℝ)+2)) * (p : ℝ)⁻¹ ^ k := by
        rw [pow_add, inv_pow]; ring
      _ ≤ (Real.log p ^ 2 / (p : ℝ)^2 * ((k : ℝ)+2)) * (1/2 : ℝ)^k :=
        mul_le_mul_of_nonneg_left hi' (by positivity)
      _ = _ := by ring

private def diagCoeff (N n : ℕ) : ℂ := if n.Coprime N then (mangoldt n : ℂ)^2 else 0

private def logCoeff : ℕ → ℂ := LSeries.logMul (fun n => (mangoldt n : ℂ))

private theorem abscissa_vonMangoldt :
    LSeries.abscissaOfAbsConv (fun n => (mangoldt n : ℂ)) ≤ (1 : ℝ) :=
  LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
    (fun _ h => LSeriesSummable_vonMangoldt h)

theorem deriv_logDeriv_eq {s : ℂ} (hs : 1 < s.re) :
    deriv (logDeriv riemannZeta) s = LSeries logCoeff s := by
  have he : logDeriv riemannZeta =ᶠ[𝓝 s] (fun z => -LSeries (fun n => (mangoldt n : ℂ)) z) := by
    have ho : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [ho.mem_nhds hs] with z hz
    rw [LSeries_vonMangoldt_eq_deriv_riemannZeta_div hz]
    simp [logDeriv, neg_div]
  have ha := abscissa_vonMangoldt.trans_lt (show ((1 : ℝ) : EReal) < (s.re : EReal) by exact_mod_cast hs)
  rw [he.deriv_eq]
  simpa [logCoeff] using (LSeries_hasDerivAt ha).neg.deriv

private theorem coeff_real (N n : ℕ) :
    (logCoeff - diagCoeff N) n =
      ((Real.log n * mangoldt n - (if n.Coprime N then mangoldt n ^ 2 else 0) : ℝ) : ℂ) := by
  simp only [Pi.sub_apply, logCoeff, LSeries.logMul, diagCoeff, ← Complex.natCast_log]
  split_ifs <;> push_cast <;> rfl

private theorem error_summable (N : ℕ) [NeZero N] :
    LSeriesSummable (logCoeff - diagCoeff N) 1 := by
  apply summable_higher_powers.of_norm_bounded_eventually_nat
  filter_upwards [eventually_gt_atTop N] with n hn
  have hn0 : n ≠ 0 := by omega
  rw [LSeries.norm_term_eq, ite_eq_right hn0, Complex.one_re, Real.rpow_one, coeff_real,
    Complex.norm_real, Real.norm_eq_abs]
  by_cases hp : n.Prime
  · have hc : n.Coprime N := hp.coprime_iff_not_dvd.mpr
      (fun hd => hn.not_ge (Nat.le_of_dvd (NeZero.pos N) hd))
    rw [ite_eq_left hc]
    simp [high, hp, mangoldt, vonMangoldt_apply_prime hp, sq]
  · rw [high, ite_eq_right hp]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    have hm : 0 ≤ mangoldt n := vonMangoldt_nonneg
    have hlog : mangoldt n ≤ Real.log n := vonMangoldt_le_log
    have hl : 0 ≤ Real.log n := Real.log_natCast_nonneg _
    split_ifs
    · rw [abs_of_nonneg (by nlinarith [mul_nonneg (sub_nonneg.mpr hlog) hm])]
      linarith [sq_nonneg (mangoldt n)]
    · simp [abs_of_nonneg (mul_nonneg hl hm)]

private theorem diagonal_difference_le_error (N : ℕ) [NeZero N] (w : ℂ) (hw : 0 < w.re) :
    ‖diagonalSeries N w - deriv (logDeriv riemannZeta) (1+w)‖ ≤
      ∑' n, ‖LSeries.term (logCoeff - diagCoeff N) 1 n‖ := by
  have he := error_summable N
  have hs : 1 < (1+w).re := by simpa using hw
  have hle : (1 : ℂ).re ≤ (1+w).re := by simpa using hw.le
  have hm : LSeriesSummable logCoeff (1+w) :=
    LSeriesSummable_logMul_of_lt_re (abscissa_vonMangoldt.trans_lt (by exact_mod_cast hs))
  rw [norm_sub_rev, diagonalSeries_eq_LSeries, deriv_logDeriv_eq hs]
  change ‖LSeries logCoeff (1+w) - LSeries (diagCoeff N) (1+w)‖ ≤ _
  have hd : LSeriesSummable (diagCoeff N) (1+w) := LSeriesSummable_mangoldt_sq N hs
  rw [← LSeries_sub hm hd]
  have hw' := (LSeriesSummable.of_re_le_re hle he).norm
  exact (norm_tsum_le_tsum_norm hw').trans <| Summable.tsum_le_tsum
    (LSeries.norm_term_le_of_re_le_re _ hle) hw' he.norm

/-- The bound is uniform throughout the open right half-plane for each positive modulus. -/
theorem diagonal_difference_bounded (N : ℕ) [NeZero N] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℂ, 0 < w.re →
      ‖diagonalSeries N w - deriv (logDeriv riemannZeta) (1+w)‖ ≤ C :=
  ⟨_, tsum_nonneg (fun _ => norm_nonneg _), diagonal_difference_le_error N⟩

theorem tendsto_mul_diagonal_difference (N : ℕ) [NeZero N] :
    Tendsto (fun w : ℝ => (w : ℂ) *
      (diagonalSeries N w - deriv (logDeriv riemannZeta) (1+(w:ℂ)))) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := diagonal_difference_bounded N
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (show Tendsto (fun w : ℝ => w*C) (𝓝[>] 0) (𝓝 0) by
      have ht : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
      simpa using ht.mul_const C)
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hp : 0 < w := hw
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left (hc w hp) hp.le

/-- The only modulus-dependent contribution comes from the excluded prime divisors.
All higher prime powers are bounded by a single absolutely summable majorant. -/
theorem diagonal_difference_uniform_primeFactors :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 0 < N → ∀ (w : ℂ), 0 < w.re →
      ‖diagonalSeries N w - deriv (logDeriv riemannZeta) (1+w)‖ ≤
        C + ∑ p ∈ N.primeFactors, (Real.log p)^2 / p := by
  classical
  refine ⟨∑' n, high n, tsum_nonneg (fun n => ?_), ?_⟩
  · unfold high
    split <;> positivity [vonMangoldt_nonneg (n := n), Real.log_natCast_nonneg n]
  intro N hN w hw
  let : NeZero N := ⟨hN.ne'⟩
  let bad (n : ℕ) : ℝ := if n ∈ N.primeFactors then (Real.log n)^2 / n else 0
  have hoff (n : ℕ) (hn : n ∉ N.primeFactors) : bad n = 0 := ite_eq_right hn
  have hs : Summable bad := summable_of_ne_finset_zero hoff
  have hbad : ∑' n, bad n = ∑ p ∈ N.primeFactors, (Real.log p)^2 / p := by
    rw [tsum_eq_sum hoff]
    exact Finset.sum_congr rfl (fun n hn => ite_eq_left hn)
  rw [← hbad, ← summable_higher_powers.tsum_add hs]
  apply (diagonal_difference_le_error N w hw).trans
  apply Summable.tsum_le_tsum _ (error_summable N).norm (summable_higher_powers.add hs)
  intro n
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term, high, bad, mangoldt]
  rw [LSeries.norm_term_eq, ite_eq_right hn, Complex.one_re, Real.rpow_one, coeff_real,
    Complex.norm_real, Real.norm_eq_abs]
  by_cases hp : n.Prime
  · by_cases hd : n ∣ N
    · have hc : ¬n.Coprime N := fun h => hp.coprime_iff_not_dvd.mp h hd
      have hm : n ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, hN.ne'⟩
      simp only [high, ite_eq_left hp, bad, ite_eq_left hm, ite_eq_right hc, zero_add,
        sub_zero, mangoldt, vonMangoldt_apply_prime hp, ← sq,
        abs_of_nonneg (sq_nonneg (Real.log (n : ℝ))), le_refl]
    · have hc := hp.coprime_iff_not_dvd.mpr hd
      have hm : n ∉ N.primeFactors := fun h => hd (Nat.mem_primeFactors.mp h).2.1
      simp only [high, ite_eq_left hp, bad, ite_eq_right hm, ite_eq_left hc, zero_add,
        mangoldt, vonMangoldt_apply_prime hp, ← sq, sub_self, abs_zero, zero_div, le_refl]
  · have hm : n ∉ N.primeFactors := fun h => hp (Nat.mem_primeFactors.mp h).1
    simp only [high, ite_eq_right hp, bad, ite_eq_right hm, add_zero]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
    have hΛ : 0 ≤ mangoldt n := vonMangoldt_nonneg
    have hlog : mangoldt n ≤ Real.log n := vonMangoldt_le_log
    split_ifs
    · rw [abs_of_nonneg (by nlinarith [mul_nonneg (sub_nonneg.mpr hlog) hΛ])]
      linarith [sq_nonneg (mangoldt n)]
    · simp [abs_of_nonneg (mul_nonneg (Real.log_natCast_nonneg n) hΛ)]

end LiLiuRemoteDiagonal

#print axioms LiLiuRemoteDiagonal.diagonal_difference_bounded
#print axioms LiLiuRemoteDiagonal.tendsto_mul_diagonal_difference
#print axioms LiLiuRemoteDiagonal.diagonal_difference_uniform_primeFactors
