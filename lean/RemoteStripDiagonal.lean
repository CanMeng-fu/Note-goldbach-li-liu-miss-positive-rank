import RemoteDiagonalPole
import RemoteConductorScale
import RemoteStripPower
import RemoteZetaPole

open Filter ConditionalGoldbach LiLiuRemotePole
open scoped Topology

namespace LiLiuRemoteDiagonal

private theorem strip_nonzero {u : ℂ} (hu : 0 < u.re) :
    ∀ᶠ N : ℕ in atTop, stripWidth N u ≠ 0 := by
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  have h := stripWidth_re_pos hN hu
  exact fun h₀ => by simp [h₀] at h

private theorem weighted_diagonal_error (u : ℂ) (hu : 0 < u.re) :
    Tendsto (fun N : ℕ => stripWidth N u * (diagonalSeries N (stripWidth N u) -
      deriv (logDeriv riemannZeta) (1 + stripWidth N u))) atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := diagonal_difference_uniform_primeFactors
  let S (N : ℕ) := ∑ p ∈ N.primeFactors, (Real.log p)^2 / p
  have hs : Tendsto (fun N : ℕ => S N / Real.log N) atTop (𝓝 0) := by
    simpa only [S, sq, mul_div_assoc] using
      LiLiuRemoteConductor.primeFactors_log_mul_log_div_isLittleO.tendsto_div_nhds_zero
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have ht : Tendsto (fun N : ℕ => C / Real.log N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have hb : Tendsto (fun N : ℕ => ‖u‖*(C/Real.log N + S N/Real.log N)) atTop (𝓝 0) := by
    simpa using (ht.add hs).const_mul ‖u‖
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  rw [norm_mul]
  calc
    _ ≤ ‖stripWidth N u‖ * (C + S N) := mul_le_mul_of_nonneg_left
      (hc N (by omega) _ (stripWidth_re_pos hN hu)) (norm_nonneg _)
    _ = _ := by rw [norm_stripWidth hN]; ring

/-- After the double pole is removed, the diagonal contributes no first-order term on the
moving strip. The modulus ranges through all natural numbers. -/
theorem strip_diagonal_first_remainder (u : ℂ) (hu : 0 < u.re) :
    Tendsto (fun N : ℕ => stripWidth N u *
      (diagonalSeries N (stripWidth N u) - 1 / (stripWidth N u)^2)) atTop (𝓝 0) := by
  have hw := stripWidth_tendsto u
  have hp : Tendsto (fun N : ℕ => 1 + stripWidth N u) atTop (𝓝[≠] (1 : ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using hw.const_add (1 : ℂ), ?_⟩
    filter_upwards [strip_nonzero hu] with N hn
    simpa using hn
  have hreg := hw.mul (LiLiuRemoteZeta.deriv_logDeriv_sub_pole_tendsto.comp hp)
  have hsum := (weighted_diagonal_error u hu).add hreg
  simp only [Function.comp_apply, add_sub_cancel_left, zero_mul, add_zero] at hsum
  exact hsum.congr (fun N => by ring)

/-- The coefficient of the double pole is exactly one on every right-half-plane ray. -/
theorem strip_diagonal_tendsto_one (u : ℂ) (hu : 0 < u.re) :
    Tendsto (fun N : ℕ => (stripWidth N u)^2 * diagonalSeries N (stripWidth N u)) atTop (𝓝 1) := by
  have h := ((stripWidth_tendsto u).mul (strip_diagonal_first_remainder u hu)).add_const (1 : ℂ)
  simp only [zero_mul,zero_add] at h
  apply h.congr'
  filter_upwards [strip_nonzero hu] with N hn
  field_simp [hn]
  ring

end LiLiuRemoteDiagonal

#print axioms LiLiuRemoteDiagonal.strip_diagonal_first_remainder
#print axioms LiLiuRemoteDiagonal.strip_diagonal_tendsto_one
