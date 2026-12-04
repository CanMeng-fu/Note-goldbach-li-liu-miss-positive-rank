import RemoteTailDiagonalFloor
import FrozenPolynomialTail

noncomputable section
open Filter ConditionalGoldbach LiLiuRemoteReflection
open scoped Topology

namespace LiLiuRemoteSelberg

private theorem model_gain_two_le : 8*modelGain 2 ≤ 1*Real.exp (-4*2*1)/(2*2) := by
  have he : Real.exp (-2)^3 = Real.exp (-6) := by
    rw [pow_succ,sq,←Real.exp_add,←Real.exp_add]
    norm_num
  have hratio : Real.exp (-6) ≤ 16*Real.exp (-8) := by
    rw [show (-6:ℝ) = 2+ -8 by norm_num,Real.exp_add]
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    have h : Real.exp 1 ≤ 4 := le_trans Real.exp_one_lt_d9.le (by norm_num)
    have hm := mul_le_mul h h (Real.exp_pos _).le (by norm_num : (0:ℝ)≤4)
    linarith only [hm]
  calc
    8*modelGain 2 = Real.exp (-2)^3/64 := by unfold modelGain; ring
    _ = Real.exp (-6)/64 := by rw [he]
    _ ≤ (16*Real.exp (-8))/64 := by linarith only [hratio]
    _ = 1*Real.exp (-4*2*1)/(2*2) := by norm_num1; ring

set_option maxHeartbeats 1600000 in
/-- For c=2 the analytic diagonal loss at the short polynomial cutoff
already exceeds the entire guaranteed model gain on every grid direction. -/
theorem eventually_short_diagonal_exceeds_gain :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      ∀ r : ℕ, (r:ℝ)≤2*L^2 → ∀ z : EuclideanSpace ℂ (Fin r),
        let s := fun j : Fin r => gridPoint 2 L j
        8*modelGain 2*L^2*‖z‖^2 ≤ analyticDiagonal N s z - finiteDiagonal N (Real.exp L) s z := by
  filter_upwards [eventually_tail_diagonal_floor (a:=1) (c:=2) (by norm_num) (by norm_num) (by norm_num)]
    with N h
  intro L r hr z s
  have hb : 1*Real.exp (-4*2*1)/(2*2)*L^2*‖z‖^2 ≤
      analyticDiagonal N s z - finiteDiagonal N (Real.exp (1*L)) s z :=
    h r hr 1 (by norm_num) (by norm_num) z
  have heq : Real.exp (1*L)=Real.exp L := congrArg Real.exp (one_mul L)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right model_gain_two_le
    (sq_nonneg L)) (sq_nonneg ‖z‖)).trans (heq ▸ hb)

/-- The short-tail test at D=1 requires a gain in the actual odd-character
Gram, even after using the available allowance for the signed correction. -/
theorem eventually_short_tail_requires_gram_gain :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), let L := Real.log N
      ∀ r : ℕ, (r:ℝ)≤2*L^2 → ∀ z : EuclideanSpace ℂ (Fin r),
        -(modelGain 2/2)*L^2*‖z‖^2 < selbergTailCorrection (N:=N) 2 1 z →
        let s := fun j : Fin r => gridPoint 2 L j
        (15/2)*modelGain 2*L^2*‖z‖^2 <
          ‖∑ j,z j • oddSample (fun χ : Character N => logDerivative χ (s j))‖^2 -
          ‖∑ j,z j • oddSample (longSample N 1 (s j))‖^2 := by
  filter_upwards [eventually_short_diagonal_exceeds_gain] with N hb
  intro inst L r hr z ht s
  have h := hb r hr z
  change _ ≤ analyticDiagonal N s z - finiteDiagonal N (Real.exp L) s z at h
  unfold selbergTailCorrection at ht
  simp only [one_mul] at ht
  dsimp only [s,L] at h ⊢
  linarith only [ht,h]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_short_diagonal_exceeds_gain
#print axioms LiLiuRemoteSelberg.eventually_short_tail_requires_gram_gain
