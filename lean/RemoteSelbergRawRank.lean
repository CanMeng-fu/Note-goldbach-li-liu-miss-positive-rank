import RemoteSelbergShortFrame
import RemoteSelbergSampleGrid
import RemoteSelbergFrame
import RemoteSelbergFrameCount

noncomputable section
open Complex Filter Finset ConditionalGoldbach LiLiuRemoteReflection LiLiuRemoteSingular
open scoped Topology

namespace LiLiuRemoteSelberg

def oddGridMatrix (N : ℕ) [NeZero N] (c : ℝ) (r : ℕ) :
    Matrix {χ : Character N // χ ∈ oddCharacters N} (Fin r) ℂ :=
  fun χ j => oddSample (fun ψ : Character N => logDerivative ψ (gridPoint c (Real.log N) j)) χ

/-- Count eigenvalues of the actual normalized odd-character Gram before the
diagonal series and the continuous main term are subtracted. -/
theorem eventually_oddGrid_rank :
    ∃ c₀ : ℝ, 12 ≤ c₀ ∧ ∀ c ≥ c₀, ∀ᶠ N : ℕ in atTop,
      ∀ (_ : NeZero N), Even N → GRH N → ∀ r : ℕ, (r:ℝ) ≤ 2*(Real.log N)^2 →
        3*r ≤ 4*(largeDirections (oddGridMatrix N c r) (Real.exp (-2)*Real.log N/(2*c))).card := by
  obtain ⟨C,hC,herr⟩ := eventually_shortSample_error
  refine ⟨max 12 (48*C+6),le_max_left _ _,?_⟩
  intro c hc
  have hc12 := (le_max_left _ _).trans hc
  have hcC := (le_max_right _ _).trans hc
  have hc0 : 0 < c := by linarith
  let b := Real.exp (-2)
  have hb : 0 < b := Real.exp_pos _
  have hdecay : C*Real.exp (-c/3) ≤ b/16 := by
    have h16 : 16*C ≤ Real.exp (c/3-2) := by linarith only [Real.add_one_le_exp (c/3-2), hcC]
    have h := mul_le_mul_of_nonneg_right h16 (Real.exp_pos (-c/3)).le
    rw [←Real.exp_add,show c/3-2+-c/3 = -2 by ring] at h
    dsimp only [b]
    linarith
  have hε : 0 < b/(16*c) := by positivity
  let K := 4*Real.pi*c
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [herr c hc12 K hK _ hε, eventually_short_frame hc12,
    ht.eventually_ge_atTop (1:ℝ)] with N herror hframe hl
  intro inst he hg r hr
  let L := Real.log (N:ℝ)
  have hL : 0 < L := zero_lt_one.trans_le hl
  let a := b*L/(4*c)
  have ha : 0 < a := by dsimp [a]; positivity
  let G (j : Fin r) := oddSample (fun χ : Character N => logDerivative χ (gridPoint c L j))
  let P (j : Fin r) := oddSample (shortSample N (gridPoint c L j))
  have he1 (j : Fin r) : ‖G j - P j‖ ≤ a/2 := by
    apply (herror inst he hg _ (gridHeight_le hc0 hL hr j)).trans
    have hd := div_le_div_of_nonneg_right hdecay hc0.le
    calc
      _ ≤ ((b/16)/c+b/(16*c))*L := mul_le_mul_of_nonneg_right (add_le_add hd le_rfl) hL.le
      _ = a/2 := by dsimp only [a]; ring
  have hp (z : EuclideanSpace ℂ (Fin r)) : (3*a)*‖z‖ ≤ ‖∑ j, z j • P j‖ := by
    rw [show 3*a = 3*Real.exp (-2)*Real.log N/(4*c) by dsimp [a,b,L]; ring]
    exact hframe inst he r hr z
  obtain ⟨W,hcod,hlo⟩ := frame_lower_on_subspace G P ha hp he1
  let d := Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W)
  have hcod' : (4*d:ℕ) ≤ r := by
    have h : (4*(d:ℝ))*a^2 ≤ (r:ℝ)*a^2 := by
      change (d:ℝ)*a^2 ≤ (r:ℝ)*(a/2)^2 at hcod
      linarith only [hcod]
    have h' := (mul_le_mul_iff_left₀ (sq_pos_of_pos ha)).mp h
    exact_mod_cast h'
  have hdim : d + Module.finrank ℂ W = r := by
    simpa [d] using W.finrank_quotient_add_finrank
  let A := oddGridMatrix N c r
  have hA (z : EuclideanSpace ℂ (Fin r)) : A.toEuclideanLin z = ∑ i, z i • G i := by
    apply PiLp.ext
    intro l
    change (∑ i, A l i*z i) = (∑ i, z i • G i).ofLp l
    rw [WithLp.ofLp_sum,Finset.sum_apply]
    exact sum_congr rfl fun i _ => mul_comm _ _
  have hprice : Real.exp (-2)*Real.log N/(2*c) = 2*a := by dsimp only [a,b,L]; ring
  rw [hprice]
  have hcount := frame_gram_count_ge A W (show 0 < 2*a by positivity) (le_refl _) (by
    intro z hz
    rw [hA]
    simpa only [show 3*a-a = 2*a by ring] using hlo z hz)
  change Module.finrank ℂ W ≤ (largeDirections (oddGridMatrix N c r) (2*a)).card at hcount
  omega

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_oddGrid_rank
