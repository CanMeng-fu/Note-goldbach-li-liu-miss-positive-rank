import RemoteSelbergGridEntries
import RemoteSelbergBandSynthesis
import RemoteSelbergBandGram
import RemoteSelbergPeriod
import RemoteSelbergQuadraticError

noncomputable section
open Finset Complex Filter ConditionalGoldbach LiLiuRemoteReflection
open scoped ComplexConjugate Topology

namespace LiLiuRemoteSelberg

private theorem bandIntegral_lower {c : ℝ} (hc : 0 < c) {r : ℕ}
    (z : EuclideanSpace ℂ (Fin r)) :
    (Real.exp (-4)/c^2)*‖z‖^2 ≤
      (∑ i, ∑ j, (z i * conj (z j))*bandIntegral c i j).re := by
  have hinj : Function.Injective (fun i : Fin r => (i.val : ℤ)) := by
    intro i j h
    apply Fin.ext
    change (i.val:ℤ) = (j.val:ℤ) at h
    exact_mod_cast h
  have hp := LiLiuRemotePeriod.selberg_band_period univ _ hinj (fun i => z i) hc
  have hs := bandIntegral_synthesis hc (fun i => z i)
  simp only [Int.cast_natCast] at hp
  rw [EuclideanSpace.norm_sq_eq]
  convert hp.trans_eq hs.symm using 1
  simp only [bandIntegral,gridGap,Complex.ofReal_mul,Complex.ofReal_sub,
    Complex.ofReal_ofNat,Complex.ofReal_natCast]

/-- The same short sample matrix has a lower singular-value bound on the entire
coefficient space, uniformly even as the grid grows quadratically in log N. -/
theorem eventually_short_frame {c : ℝ} (hc : 12 ≤ c) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → ∀ r : ℕ, (r:ℝ) ≤ 2*(Real.log N)^2 →
      ∀ z : EuclideanSpace ℂ (Fin r), (3*Real.exp (-2)*Real.log N/(4*c))*‖z‖ ≤
        ‖∑ j, z j • oddSample (fun χ : Character N =>
          -smoothedDirichletPolynomial χ ((N:ℝ)/2) (1/2+gridPoint c (Real.log N) j))‖ := by
  have hc0 : 0 < c := by linarith
  let m := Real.exp (-4)/c^2
  have hm : 0 < m := by dsimp [m]; positivity
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_grid_entries hc (show 0 < m/8 by positivity),
    ht.eventually_ge_atTop (2*c), eventually_ge_atTop (4:ℕ)] with N hentries hl hn
  intro inst he r hr z
  let L := Real.log (N:ℝ)
  let A := Real.exp (L/c)
  let B := Real.exp (2*L/c)
  let s (i : Fin r) := gridPoint c L i
  let M (i j : Fin r) := primeBand N A B (s i+conj (s j))
  let J (i j : Fin r) := bandIntegral c i j
  let Q (T : Matrix (Fin r) (Fin r) ℂ) := (∑ i, ∑ j, (z i*conj (z j))*T i j).re
  have hL : 0 ≤ L := Real.log_natCast_nonneg N
  have hS (p : ℕ) (hp : p ∈ bandPrimes N A B) :
      p.Prime ∧ p.Coprime N ∧ (p:ℝ) ≤ Real.sqrt ((N:ℝ)/2) := by
    obtain ⟨hi,hp'⟩ := mem_filter.mp hp
    refine ⟨hp'.1,hp'.2,?_⟩
    exact ((Nat.le_floor_iff (Real.exp_pos _).le).mp (mem_Ioc.mp hi).2).trans (band_geometry hc hl).2
  have hGram := short_sample_prime_band_le he hn _ hS s (fun i => z i)
  rw [primeBand_synthesis] at hGram
  change Q M ≤ _ at hGram
  have hb : m*‖z‖^2 ≤ Q J := bandIntegral_lower hc0 z
  have hscaled : Q (fun i j => (L:ℂ)^2*J i j) = L^2*Q J := by
    simp only [Q, show ∀ v w : ℂ, v*((L:ℂ)^2*w) = (L:ℂ)^2*(v*w) by intros; ring,
      ← mul_sum]
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  have he' := quadratic_entry_error_le M (fun i j => (L:ℂ)^2*J i j)
    (show 0 ≤ m/8 by positivity) (hentries r hr) z
  change |Q M-Q (fun i j => (L:ℂ)^2*J i j)| ≤ _ at he'
  rw [hscaled] at he'
  have hlow := (abs_le.mp he').1
  have hd := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hr (show 0 ≤ m/8 by positivity)) (sq_nonneg ‖z‖)
  have hmodel := mul_le_mul_of_nonneg_left hb (sq_nonneg L)
  have hframe : (3/4:ℝ)*L^2*m*‖z‖^2 ≤ Q M := by linarith only [hlow, hd, hmodel]
  have hexp : Real.exp (-2)^2 = Real.exp (-4) := by rw [sq,←Real.exp_add]; norm_num
  have hprice : (3*Real.exp (-2)*L/(4*c)*‖z‖)^2 ≤ (3/4:ℝ)*L^2*m*‖z‖^2 := by
    dsimp only [m]
    rw [mul_pow,div_pow]
    simp only [mul_pow,hexp]
    field_simp
    nlinarith only [mul_nonneg (mul_nonneg (Real.exp_pos (-4)).le (sq_nonneg L)) (sq_nonneg ‖z‖)]
  exact le_of_sq_le_sq (hprice.trans (hframe.trans hGram)) (norm_nonneg _)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_short_frame
