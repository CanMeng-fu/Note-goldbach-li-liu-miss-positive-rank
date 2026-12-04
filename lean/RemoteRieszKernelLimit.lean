import RemoteRieszPolynomial
import HardyBridge

noncomputable section
open ConditionalGoldbach Complex Filter LiLiuPositiveRank
open scoped Topology ComplexConjugate

namespace LiLiuRemoteRiesz

/-- The normalized Riesz polynomial at a positive physical cutoff. -/
def finiteLog {N : ℕ} (χ : Character N) (s : ℂ) (X : ℝ) : ℂ :=
  primePolynomial χ s X / rieszWeight (1/X)

theorem finiteLog_tendsto {N : ℕ} [NeZero N] (hN : 4 ≤ N) (hg : frozenLocalGRH N)
    (χ : Character N) (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 1/8) :
    Tendsto (fun n : ℕ => finiteLog χ s n) atTop (𝓝 (logDerivative χ s)) := by
  let δ := s.re/2
  have hd : 0 < δ := by dsimp [δ]; linarith
  have hh : δ ≤ 1/8 := by dsimp [δ]; linarith
  have hline : line (2*δ) s.im = s := by
    rw [show 2*δ = s.re by dsimp [δ]; ring]
    exact Complex.re_add_im s
  have hp : Tendsto (fun n : ℕ => (n:ℝ)^(-δ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hd).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => (4*7168/Real.pi)*(n:ℝ)^(-δ)/δ^3*
      (Real.log (34*((N:ℝ)*(|s.im|+2)))+1)) atTop (𝓝 0) := by
    simpa using (((hp.const_mul (4*7168/Real.pi)).div_const (δ^3)).mul_const
      (Real.log (34*((N:ℝ)*(|s.im|+2)))+1))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (.of_forall (fun _ => norm_nonneg _)) _ hlim
  filter_upwards [eventually_ge_atTop 2] with n hn
  have h := primePolynomial_approx hN hg χ hχ hd hh (by exact_mod_cast hn : 2 ≤ (n:ℝ)) s.im
  simpa only [hline, finiteLog, norm_sub_rev (logDerivative χ s)] using h

/-- Only the two character evaluations vary with the cutoff. -/
def approximateHardyKernel (N : ℕ) [NeZero N] (X : ℝ) (s z : ℂ) : ℂ :=
  (((2/(N.totient:ℂ)) * ∑ χ ∈ oddCharacters N, finiteLog χ s X * conj (finiteLog χ z X)) -
    diagonalSeries N (s+conj z) - continuedModel N s (conj z)) / ((1+s)*(1+conj z))

theorem approximateHardyKernel_tendsto_of_re {N : ℕ} [NeZero N] (hN : 4 ≤ N)
    (hg : frozenLocalGRH N) {s z : ℂ} (hs : 0 < s.re) (hs' : s.re < 1/8)
    (hz : 0 < z.re) (hz' : z.re < 1/8) :
    Tendsto (fun n : ℕ => approximateHardyKernel N n s z) atTop (𝓝 (frozenHardyKernel N s z)) := by
  have hsum : Tendsto (fun n : ℕ =>
      ∑ χ ∈ oddCharacters N, finiteLog χ s n * conj (finiteLog χ z n)) atTop
      (𝓝 (∑ χ ∈ oddCharacters N, logDerivative χ s * conj (logDerivative χ z))) := by
    apply tendsto_finsetSum
    intro χ hχ
    have hne := odd_character_ne_one χ (Finset.mem_filter.mp hχ).2
    exact (finiteLog_tendsto hN hg χ hne hs hs').mul
      (Complex.continuous_conj.continuousAt.tendsto.comp (finiteLog_tendsto hN hg χ hne hz hz'))
  rw [← LiLiuHardyBridge.kernel_agrees]
  simp only [approximateHardyKernel, weightedKernel, ConditionalGoldbach.residual,
    characterKernel, conj_conj]
  have hchar := hsum.const_mul (2/(N.totient:ℂ))
  have hdiag := hchar.sub_const (diagonalSeries N (s+conj z))
  exact (hdiag.sub_const (continuedModel N s (conj z))).div_const _

theorem approximateHardyKernel_tendsto {N : ℕ} [NeZero N] (hN : 4 ≤ N)
    (hg : frozenLocalGRH N) {s z : ℂ} (hs : StripPoint N s) (hz : StripPoint N z) :
    Tendsto (fun n : ℕ => approximateHardyKernel N n s z) atTop (𝓝 (frozenHardyKernel N s z)) := by
  have hNr : (1:ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have ha : 0 < 1/Real.log N := one_div_pos.mpr (Real.log_pos hNr)
  exact approximateHardyKernel_tendsto_of_re hN hg (ha.trans hs.1) hs.2 (ha.trans hz.1) hz.2

end LiLiuRemoteRiesz

#print axioms LiLiuRemoteRiesz.finiteLog_tendsto
#print axioms LiLiuRemoteRiesz.approximateHardyKernel_tendsto
