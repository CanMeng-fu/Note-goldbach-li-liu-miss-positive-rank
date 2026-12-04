import RemoteHeightWindow
import RemotePrimeWideHeight

noncomputable section
open Filter Finset MeasureTheory Complex
open scoped Topology ComplexConjugate

namespace LiLiuRemoteSelberg

def windowCorrelation {ι : Type*} (T : ℝ) (S : Finset ι) (a : ι→ℂ) (w : ι→ℝ) : ℝ :=
  (∑ i ∈ S, ∑ j ∈ S, a i*conj (a j)*(‖heightWindow T (w i-w j)‖^2:ℝ)).re

set_option maxHeartbeats 1200000 in
/-- The exact short-height mean has the squared Fourier window as its weight.
The coefficients retain the signs and phases of the two prime pairs. -/
theorem double_height_energy {ι : Type*} (S : Finset ι) (a : ι→ℂ) (w : ι→ℝ)
    {T : ℝ} (hT : 0<T) :
    (∫ u in (0:ℝ)..T, ∫ v in (0:ℝ)..T, ‖∑ i ∈ S, a i*heightPhase (w i) (u-v)‖^2) =
      T^2*windowCorrelation T S a w := by
  classical
  let F := fun t => ∑ i ∈ S, a i*heightPhase (w i) t
  let b (i j : ι) := a i*conj (a j)
  let P (i j : ι) (u v : ℝ) := b i j*heightPhase (w i-w j) (u-v)
  have mult (x y t : ℝ) : heightPhase x t * conj (heightPhase y t)=heightPhase (x-y) t := by
    simp only [heightPhase,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
      ←Complex.exp_add,Complex.ofReal_sub]
    congr 1
    ring
  have eqn (u v : ℝ) : ((‖F (u-v)‖^2:ℝ):ℂ) = ∑ i ∈ S, ∑ j ∈ S, P i j u v := by
    rw [Complex.ofReal_pow,←Complex.mul_conj']
    simp only [F,map_sum,map_mul,sum_mul,mul_sum]
    conv_lhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    dsimp only [P,b]
    rw [←mult]
    ring
  have fac (w u v : ℝ) : heightPhase w (u-v) = heightPhase w u * heightPhase (-w) v := by
    simp only [heightPhase,←Complex.exp_add,Complex.ofReal_sub,Complex.ofReal_neg]
    congr 1
    ring
  have innerP (i j : ι) (u : ℝ) : (∫ v in (0:ℝ)..T, P i j u v) =
      b i j*heightPhase (w i-w j) u * (∫ v in (0:ℝ)..T, heightPhase (-(w i-w j)) v) := by
    simp only [P,fac (w i-w j) u,←mul_assoc,intervalIntegral.integral_const_mul]
  have contP (i j : ι) (u : ℝ) : Continuous (P i j u) := by dsimp [P,heightPhase]; fun_prop
  have contJ (i j : ι) : Continuous (fun u => ∫ v in (0:ℝ)..T, P i j u v) := by
    simp_rw [innerP]
    apply Continuous.mul _ continuous_const
    apply Continuous.mul continuous_const
    unfold heightPhase
    fun_prop
  have hi (u : ℝ) : ((∫ v in (0:ℝ)..T, ‖F (u-v)‖^2:ℝ):ℂ) =
      ∑ i ∈ S, ∑ j ∈ S, (∫ v in (0:ℝ)..T, P i j u v) := by
    rw [←intervalIntegral.integral_ofReal]
    simp_rw [eqn]
    rw [intervalIntegral.integral_finsetSum (fun i _ =>
      (continuous_finsetSum S (fun j _ => contP i j u)).intervalIntegrable _ _)]
    exact sum_congr rfl fun i _ => intervalIntegral.integral_finsetSum
      (fun j _ => (contP i j u).intervalIntegrable _ _)
  have hP (i j : ι) : (∫ u in (0:ℝ)..T, ∫ v in (0:ℝ)..T, P i j u v) =
      (T:ℂ)^2*(b i j*(‖heightWindow T (w i-w j)‖^2:ℝ)) := by
    simp only [P,intervalIntegral.integral_const_mul,heightWindow_double_integral hT]
    ring
  have heq : ((∫ u in (0:ℝ)..T, ∫ v in (0:ℝ)..T, ‖F (u-v)‖^2:ℝ):ℂ) =
      (T:ℂ)^2*(∑ i ∈ S, ∑ j ∈ S, b i j*(‖heightWindow T (w i-w j)‖^2:ℝ)) := by
    rw [←intervalIntegral.integral_ofReal]
    simp_rw [hi]
    rw [intervalIntegral.integral_finsetSum (fun i _ =>
      (continuous_finsetSum S (fun j _ => contJ i j)).intervalIntegrable _ _),mul_sum]
    apply sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum (fun j _ => (contJ i j).intervalIntegrable _ _),mul_sum]
    exact sum_congr rfl fun j _ => hP i j
  simpa only [←Complex.ofReal_pow,Complex.ofReal_re,Complex.re_ofReal_mul,F,b,windowCorrelation] using
    congrArg Complex.re heq

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.double_height_energy

