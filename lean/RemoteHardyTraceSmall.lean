import RemoteModelFiniteDefect
import RemoteSelbergGridEntries
import FrozenReduction
import MirrorFrozenEnergyLower
import SingularSublog
import Mathlib.Analysis.InnerProductSpace.GramMatrix

noncomputable section
open Complex Finset Filter MeasureTheory LiLiuPositiveRank LiLiuFrozenReduction
open scoped Topology ComplexConjugate ComplexOrder MatrixOrder

namespace LiLiuRemoteSelberg

def hardyLineMatrix (N : ℕ) (c : ℝ) {r : ℕ} (t : Fin r → ℝ) : Matrix (Fin r) (Fin r) ℂ :=
  let s (i : Fin r) := ConditionalGoldbach.line (c/Real.log N) (t i)
  fun i j => (cutoff N:ℂ)*((1+s i)*(1+conj (s j)))*evaluationGram N (s i) (s j)

def hardyGridMatrix (N : ℕ) (c : ℝ) (r : ℕ) : Matrix (Fin r) (Fin r) ℂ :=
  hardyLineMatrix N c (fun i : Fin r => gridHeight c (Real.log N) i)

private theorem cutoff_times_log_small {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, cutoff N * Real.log N ≤ δ := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [singularSeries_sublog δ hδ,ht.eventually_ge_atTop 2] with N hs hL
  let L := Real.log N
  let k := max 1 ⌊L^2⌋₊
  let A := ∫ u : ℝ, mirrorProfile u^2
  let D := ∫ u : ℝ, deriv mirrorProfile u^2
  let Q := Real.exp 2 / (2*Real.pi) * (1+256*(k:ℝ)^2*(D/A))
  have hA : 0 < A := mirror_mass_pos
  have hD : 16 ≤ D/A := (le_div_iff₀ hA).mpr mirror_profile_energy_lower
  have he : 1/8 ≤ Real.exp 2/(2*Real.pi) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [Real.pi_lt_four,Real.add_one_le_exp 2]
  have hQ : (k:ℝ)^2 ≤ Q := by
    have hb := mul_le_mul_of_nonneg_left hD (show 0 ≤ 256*(k:ℝ)^2 by positivity)
    have hm := mul_le_mul_of_nonneg_right he (show 0 ≤ 1+256*(k:ℝ)^2*(D/A) by
      nlinarith only [hb,sq_nonneg (k:ℝ)])
    dsimp only [Q]
    linarith only [hb,hm,sq_nonneg (k:ℝ)]
  have hk := (Real.le_sqrt (Nat.cast_nonneg k) ((sq_nonneg _).trans hQ)).mpr hQ
  have hkone : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k from le_max_left _ _)
  have hkpos : 0 < (k:ℝ) := zero_lt_one.trans_le hkone
  have hkfloor : ((⌊L^2⌋₊ : ℕ):ℝ) ≤ k := by exact_mod_cast (show ⌊L^(2:ℕ)⌋₊ ≤ k from le_max_right _ _)
  have hkL : L^2 ≤ 4*(k:ℝ) := by
    have hfloor := Nat.lt_floor_add_one (L^2)
    linarith only [hfloor,hkfloor,hkone]
  have hdef : cutoff N = singularSeries N / (4*Real.sqrt Q) := by
    dsimp [cutoff,Q,k,L,A,D]
    ring_nf
  rw [hdef,div_mul_eq_mul_div]
  apply (div_le_iff₀ (by linarith only [hk,hkpos] : 0 < 4*Real.sqrt Q)).mpr
  change 2 ≤ L at hL
  change singularSeries N ≤ δ*L at hs
  calc
    _ ≤ δ * L^2 := by nlinarith only [mul_le_mul_of_nonneg_right hs (by linarith : 0 ≤ L)]
    _ ≤ δ*(4*Real.sqrt Q) := mul_le_mul_of_nonneg_left (by linarith only [hkL,hk]) hδ.le

private theorem hardy_diag_bound {N : ℕ} {c : ℝ} (hc : 1 < c)
    (hL : 1 ≤ Real.log N) (hs : c/Real.log N ≤ 1/16) (t : ℝ) :
    (evaluationGram N (ConditionalGoldbach.line (c/Real.log N) t)
      (ConditionalGoldbach.line (c/Real.log N) t)).re ≤ (1/(2*(c-1))+8)*Real.log N := by
  let L := Real.log N
  let x := c/L
  let s := ConditionalGoldbach.line x t
  let a := 2*(x-1/L)
  let b := 2*(x-1/8)
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have ha : 0 < a := by dsimp [a,x]; rw [← sub_div]; positivity
  have hb : b ≤ -(1/8) := by change x ≤ 1/16 at hs; dsimp [b]; linarith
  have hbn : b < 0 := by linarith
  let f (u : ℝ) := Real.exp (2*x*u)/hardyDensity N u
  have he (u : ℝ) (d : ℝ) (hd : d=1/L ∨ d=1/8) :
      f u ≤ Real.exp (2*(x-d)*u) := by
    apply (div_le_iff₀ (hardyDensity_pos N u)).mpr
    rw [show 2*x*u = 2*(x-d)*u+2*d*u by ring,Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    rcases hd with rfl | rfl
    · exact le_add_of_nonneg_right (Real.exp_pos _).le
    · exact le_add_of_nonneg_left (Real.exp_pos _).le
  let g (u : ℝ) := (Set.Iic 0).indicator (fun v => Real.exp (a*v)) u +
    (Set.Ioi 0).indicator (fun v => Real.exp (b*v)) u
  have hi := (integrableOn_exp_mul_Iic ha 0).integrable_indicator measurableSet_Iic
  have hj := (integrableOn_exp_mul_Ioi hbn 0).integrable_indicator measurableSet_Ioi
  have hm : (∫ u, f u) ≤ ∫ u, g u := by
    apply integral_mono_of_nonneg (Eventually.of_forall fun u => div_nonneg (Real.exp_pos _).le
      (hardyDensity_pos N u).le) (hi.add hj)
    apply Eventually.of_forall
    intro u
    by_cases h : u ≤ 0
    · simpa [g,Set.indicator_of_mem,h,not_lt.mpr h,a] using he u _ (Or.inl rfl)
    · simpa [g,h,lt_of_not_ge h,b] using he u _ (Or.inr rfl)
  have hG : (∫ u, g u) = 1/a+(-1/b) := by
    dsimp only [g]
    rw [integral_add hi hj,integral_indicator measurableSet_Iic,integral_indicator measurableSet_Ioi,
      integral_exp_mul_Iic ha,integral_exp_mul_Ioi hbn]
    simp
  have heq : (evaluationGram N s s).re = (∫ u, f u)/(2*Real.pi) := by
    have hsc : s+star s = ((2*x:ℝ):ℂ) := by
      change s+conj s = _
      simp only [s,ConditionalGoldbach.line,map_add,map_mul,conj_ofReal,conj_I]
      push_cast
      ring
    unfold evaluationGram
    rw [hsc,show (fun u : ℝ => Complex.exp ((↑(2*x):ℂ)*u)/(hardyDensity N u:ℂ)) =
        (fun u : ℝ => (f u:ℂ)) by funext u; simp only [f,Complex.ofReal_div,Complex.ofReal_exp,Complex.ofReal_mul]]
    rw [integral_complex_ofReal,← Complex.ofReal_div,Complex.ofReal_re]
  change (evaluationGram N s s).re ≤ _
  rw [heq]
  have hid : 1/a = L/(2*(c-1)) := by dsimp [a,x]; field_simp
  have hi' : -1/b ≤ 8 := (div_le_iff_of_neg hbn).mpr (by linarith only [hb])
  have hpos : 0 ≤ ∫ u, f u := integral_nonneg fun u => div_nonneg (Real.exp_pos _).le (hardyDensity_pos N u).le
  apply (div_le_self hpos (by linarith only [Real.pi_gt_three] : 1 ≤ 2*Real.pi)).trans
  rw [hG,hid] at hm
  change _ ≤ (1/(2*(c-1))+8)*L
  change 1 ≤ L at hL
  rw [div_eq_mul_inv] at hm
  rw [one_div,add_mul,mul_comm (2*(c-1))⁻¹]
  linarith only [hm,hi',hL]

/-- The frozen Hardy cost on any finite family on the given vertical line,
uniformly over all heights of magnitude at most K log N. -/
theorem eventually_hardy_line_trace_small {c K η θ : ℝ} (hc : 1 < c) (hK : 0 ≤ K)
    (hη : 0 < η) (hθ : 0 < θ) :
    ∀ᶠ N : ℕ in atTop, ∀ (r : ℕ) (t : Fin r → ℝ), (∀ i, |t i| ≤ K*Real.log N) →
      ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
        (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W):ℝ) ≤ (r:ℝ)*θ ∧
        ∀ z ∈ W, (∑ i, ∑ j, z i * conj (z j) * hardyLineMatrix N c t i j).re ≤
          η*(Real.log N)^2*‖z‖^2 := by
  let B := 2+K
  let C := 1/(2*(c-1))+8
  have hc0 := zero_lt_one.trans hc
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  have hBC : 0 < B^2*C := by positivity
  have hcut := cutoff_times_log_small (div_pos (mul_pos hθ hη) hBC)
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hcut,hlog.eventually_ge_atTop (16*c)] with N hbudget hL
  let L := Real.log N
  change 16*c ≤ L at hL
  have hL1 : 1 ≤ L := by linarith only [hc,hL]
  have hLp := zero_lt_one.trans_le hL1
  have hx : c/L ≤ 1/16 := (div_le_iff₀ hLp).mpr (by linarith only [hL])
  intro r t hheight
  let s (i : Fin r) := ConditionalGoldbach.line (c/L) (t i)
  have hs (i : Fin r) : StripPoint N (s i) := by
    change 1/L < (s i).re ∧ (s i).re < 1/8
    have he : (s i).re = c/L := by simp [s,ConditionalGoldbach.line]
    rw [he]
    exact ⟨(div_lt_div_iff_of_pos_right hLp).mpr hc, by linarith only [hx]⟩
  let w (i : Fin r) := hardyEvalVector (hs i)
  have hgram (i j : Fin r) : inner ℂ (w i) (w j) = evaluationGram N (s i) (s j) :=
    (hardyEval_eq_inner (hs i) _).symm.trans (hardyEval_of_evalVector (hs i) (hs j))
  let f (i : Fin r) := ((Real.sqrt (cutoff N):ℂ)*conj (1+s i)) • w i
  have hτ := cutoff_pos N
  have hm : hardyLineMatrix N c t = Matrix.gram ℂ f := by
    ext i j
    simp only [Matrix.gram_apply,f,inner_smul_left,inner_smul_right,map_mul,conj_ofReal,conj_conj,
      hgram]
    change (cutoff N:ℂ)*((1+s i)*(1+conj (s j)))*_ = _
    rw [show (cutoff N:ℂ) = (Real.sqrt (cutoff N):ℂ)^2 by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hτ.le]]
    simp only [map_add,map_one]
    ring
  have hd (i : Fin r) : (hardyLineMatrix N c t i i).re ≤ θ*η*L^2 := by
    have hfactor : ‖1+s i‖ ≤ B*L := by
      apply (Complex.norm_le_abs_re_add_abs_im _).trans
      have hre : (1+s i).re = 1+c/L := by simp [s,ConditionalGoldbach.line]
      have him : (1+s i).im = t i := by simp [s,ConditionalGoldbach.line]
      rw [hre,him,abs_of_pos (show 0 < 1+c/L by positivity)]
      have ht : |t i| ≤ K*L := hheight i
      dsimp only [B]
      linarith only [ht,hx,hL1]
    have hprod : ((1+s i)*(1+conj (s i))) = (↑(‖1+s i‖^2):ℂ) := by
      rw [Complex.ofReal_pow,← Complex.mul_conj',map_add,map_one]
    change ((cutoff N:ℂ)*((1+s i)*(1+conj (s i)))*evaluationGram N (s i) (s i)).re ≤ _
    rw [hprod,← Complex.ofReal_mul,Complex.re_ofReal_mul]
    have hdiag := hardy_diag_bound hc hL1 hx (t i)
    change (evaluationGram N (s i) (s i)).re ≤ C*L at hdiag
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hfactor 2
    have hpos : 0 ≤ cutoff N*‖1+s i‖^2 := by positivity
    apply (mul_le_mul_of_nonneg_left hdiag hpos).trans
    calc
      _ ≤ cutoff N*(B*L)^2*(C*L) := by gcongr
      _ = (cutoff N*L*(B^2*C))*L^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_div_iff₀ hBC).mp hbudget) (sq_nonneg _)
  have hp : (hardyLineMatrix N c t).PosSemidef := hm ▸ Matrix.posSemidef_gram ℂ f
  have ht : (hardyLineMatrix N c t).trace.re ≤ (r:ℝ)*(θ*η*L^2) := by
    rw [Matrix.trace,Complex.re_sum]
    exact (sum_le_sum fun i _ => hd i).trans_eq (by simp)
  have hscale : 0 < η*L^2 := by positivity
  obtain ⟨W,hcod,hform⟩ := psd_trace_subspace _ hp hscale
  refine ⟨W,?_,hform⟩
  apply (mul_le_mul_iff_left₀ hscale).mp
  exact (hcod.trans ht).trans_eq (by ring)

/-- At the frozen threshold the Hardy quadratic form costs at most η(log N)²
after removing a proportion θ of the grid directions. -/
theorem eventually_hardy_trace_small {c η θ : ℝ} (hc : 1 < c) (hη : 0 < η) (hθ : 0 < θ) :
    ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, (r:ℝ) ≤ 2*(Real.log N)^2 →
      ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
        (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W):ℝ) ≤ (r:ℝ)*θ ∧
        ∀ z ∈ W, (∑ i, ∑ j, z i * conj (z j) * hardyGridMatrix N c r i j).re ≤
          η*(Real.log N)^2*‖z‖^2 := by
  have hc0 := zero_lt_one.trans hc
  filter_upwards [eventually_hardy_line_trace_small hc (show 0 ≤ 4*Real.pi*c by positivity)
    hη hθ,eventually_ge_atTop (2:ℕ)] with N hline hN
  intro r hr
  have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  exact hline r (fun i => gridHeight c (Real.log N) i) (gridHeight_le hc0 hL hr)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_hardy_line_trace_small
#print axioms LiLiuRemoteSelberg.eventually_hardy_trace_small
