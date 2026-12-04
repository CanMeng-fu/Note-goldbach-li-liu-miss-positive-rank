import RemoteCentralBandModes
import RemoteShiftedModelGain
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section
open Finset ConditionalGoldbach Filter

namespace LiLiuRemoteSelberg

/-- Logarithms within hL of a translated copy of the chosen centre. -/
def periodicLogBand (c L x₀ h : ℝ) (n : ℕ) : Prop :=
  ∃ q : ℤ, |Real.log n-(q:ℝ)*(L/c)-x₀| ≤ h*L

noncomputable instance (c L x₀ h : ℝ) : DecidablePred (periodicLogBand c L x₀ h) :=
  Classical.decPred _

private theorem translated_grid_phase {c L : ℝ} (hc : 0<c) (hL : 0<L)
    (x v : ℝ) (q : ℤ) (j : ℕ) :
    heightPhase (-x) (gridHeight c L j+v) =
      heightPhase (-(x-(q:ℝ)*(L/c))) (gridHeight c L j)*heightPhase (-x) v := by
  have h : Complex.exp (((q*j:ℤ):ℂ)*(2*Real.pi*Complex.I)) = 1 :=
    Complex.exp_int_mul_two_pi_mul_I _
  have eq : heightPhase (-(x-(q:ℝ)*(L/c))) (gridHeight c L j)*heightPhase (-x) v =
      heightPhase (-x) (gridHeight c L j+v) *
        Complex.exp (((q*j:ℤ):ℂ)*(2*Real.pi*Complex.I)) := by
    simp only [heightPhase,←Complex.exp_add]
    congr 1
    unfold gridHeight
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hc.ne',Complex.ofReal_ne_zero.mpr hL.ne']
    ring
  rw [eq,h,mul_one]

/-- A single set of Taylor moments controls all period translates, for every
common height shift and every Selberg cutoff simultaneously. -/
theorem periodic_grid_synthesis {c L h B : ℝ} {r m : ℕ}
    (hc : 0<c) (hL : 0<L) (hr : (r:ℝ)≤2*L^2)
    (hm : 2*(4*Real.pi*c*L)*(h*L)≤(m:ℝ))
    (hp : 2*(4*Real.pi*c*L)*(h*L)+B*L≤(m:ℝ)*Real.log 2) (x₀ : ℝ) :
    ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
      Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ U) ≤ m ∧
      ∀ z ∈ U, ∀ (v X : ℝ), 1<X → ∀ n : ℕ, 0<n → periodicLogBand c L x₀ h n →
        ‖longResidueCoeff X (fun j => shiftPoint c L v j) z n‖ ≤
          2*(r:ℝ)*Real.exp (-B*L)*lowAmplitude n*‖z‖ := by
  obtain ⟨U,hU,hphase⟩ := interval_phase_modes (m:=m) (fun j : Fin r => gridHeight c L j)
    x₀ (h*L) (4*Real.pi*c*L) (B*L) (gridHeight_le hc hL hr) hm hp
  refine ⟨U,hU,?_⟩
  intro z hz v X hX n hn ⟨q,hq⟩
  let x := Real.log n
  let y := x-(q:ℝ)*(L/c)
  let a : ℂ := ((c/L : ℝ):ℂ)
  have heq : longResidueCoeff X (fun j => shiftPoint c L v j) z n =
      (longColumnCoeff X a n * heightPhase (-x) v) *
      (∑ j, z j*heightPhase (-y) (gridHeight c L j)) := by
    rw [synthesis_column,mul_sum]
    apply sum_congr rfl
    intro j _
    change z j*longColumnCoeff X (a+((gridHeight c L j+v:ℝ):ℂ)*Complex.I) n = _
    rw [translated_column _ _ _ hn,translated_grid_phase hc hL _ v q]
    dsimp only [x,y]
    ring
  have hunit : ‖heightPhase (-x) v‖=1 := by simp [heightPhase,Complex.norm_exp]
  have hcol := longColumnCoeff_norm_le hX (s:=a) (show 0≤a.re from (div_pos hc hL).le) n
  have ham := (norm_nonneg _).trans hcol
  have hnorm : (∑ j, ‖z j‖) ≤ (r:ℝ)*‖z‖ :=
    (sum_le_sum fun j _ => PiLp.norm_apply_le z j).trans_eq (by simp)
  rw [heq,norm_mul,norm_mul,hunit,mul_one]
  have h := mul_le_mul hcol (hphase z hz y hq) (norm_nonneg _) ham
  have h' := mul_le_mul_of_nonneg_left hnorm
    (mul_nonneg ham (show 0≤2*Real.exp (-(B*L)) by positivity))
  rw [neg_mul]
  linarith only [h,h']

/-- A positive band width independent of the requested exponential accuracy.
The allowed codimension is a prescribed fraction of the frozen grid size. -/
theorem eventually_periodic_grid_synthesis {c θ : ℝ} (hc : 0<c) (hθ : 0<θ) :
    ∃ h : ℝ, 0<h ∧ ∀ B : ℝ, 0<B →
      ∀ᶠ N : ℕ in atTop, let L := Real.log N
        let r := 2*(max 1 ⌊L^2⌋₊)
        ∀ x₀ : ℝ, ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
          (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ U):ℝ) ≤ θ*r ∧
          ∀ z ∈ U, ∀ v X : ℝ, 1<X → ∀ n : ℕ, 0<n → periodicLogBand c L x₀ h n →
            ‖longResidueCoeff X (fun j => shiftPoint c L v j) z n‖ ≤
              2*(r:ℝ)*Real.exp (-B*L)*lowAmplitude n*‖z‖ := by
  let G := 4*Real.pi*c
  have hG : 0<G := by dsimp [G]; positivity
  let h := θ/(32*G)
  refine ⟨h,by dsimp [h]; positivity,?_⟩
  intro B hB
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_twice_frozen_rank_le,hlog.eventually_ge_atTop 2,
    hlog.eventually_ge_atTop (16*(B+1)/θ)] with N hr hl hbig
  intro L r x₀
  change 2≤L at hl
  change 16*(B+1)/θ≤L at hbig
  let m := ⌊θ*(r:ℝ)⌋₊
  have hL : 0<L := by linarith
  have hmax : (⌊L^2⌋₊:ℝ) ≤ (max 1 ⌊L^2⌋₊ : ℕ) := by exact_mod_cast le_max_right 1 _
  have hlen : L^2≤(r:ℝ) := by
    dsimp only [r]
    rw [Nat.cast_mul,Nat.cast_ofNat]
    nlinarith only [hmax,Nat.lt_floor_add_one (L^2),hl,sq_nonneg (L-2)]
  have hlow := mul_le_mul_of_nonneg_left hlen hθ.le
  have hround := Nat.lt_floor_add_one (θ*(r:ℝ))
  change θ*(r:ℝ)<(m:ℝ)+1 at hround
  have hbig' := (div_le_iff₀ hθ).mp hbig
  have hgrowth := mul_le_mul_of_nonneg_right hbig' hL.le
  have heq : 2*(4*Real.pi*c*L)*(h*L) = θ*L^2/16 := by
    dsimp only [h]
    change 2*(G*L)*(θ/(32*G)*L)=_
    field_simp
    ring
  have hm : 2*(4*Real.pi*c*L)*(h*L)+B*L ≤ (m:ℝ)/2 := by
    rw [heq]
    linarith only [hl,hgrowth,hlow,hround]
  have hln : (1:ℝ)/2 ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hprod := mul_le_mul_of_nonneg_left hln (Nat.cast_nonneg m : (0:ℝ) ≤ m)
  obtain ⟨U,hU,hph⟩ := periodic_grid_synthesis (h:=h) (B:=B) (m:=m) hc hL hr
    (by linarith only [hm,mul_nonneg hB.le hL.le,Nat.cast_nonneg (α:=ℝ) m])
    (by linarith only [hm,hprod]) x₀
  exact ⟨U,(show (Module.finrank ℂ (_ ⧸ U):ℝ) ≤ m by exact_mod_cast hU).trans
    (Nat.floor_le (mul_nonneg hθ.le (Nat.cast_nonneg r))),hph⟩

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.periodic_grid_synthesis
#print axioms LiLiuRemoteSelberg.eventually_periodic_grid_synthesis
