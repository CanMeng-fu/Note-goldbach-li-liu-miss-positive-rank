import RemoteSelbergGridEntries
import RemotePeriodGram

noncomputable section
open Complex Finset MeasureTheory
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

def tailBandIntegral (a c : ℝ) (i j : ℕ) : ℂ :=
  ∫ u in a..(2*a), (u : ℂ)*Complex.exp (-(2*(c : ℂ)+I*(gridGap c i j : ℂ))*(u : ℂ))

theorem tailBandIntegral_synthesis {r : ℕ} (a c : ℝ) (z : Fin r → ℂ) :
    (∑ i, ∑ j, z i*conj (z j)*tailBandIntegral a c i j).re =
      ∫ u in a..(2*a), (u*Real.exp (-2*c*u)) *
        ‖∑ i, z i*Complex.exp (-2*(Real.pi:ℂ)*I*(i.val:ℂ)*u/((1/c:ℝ):ℂ))‖^2 := by
  let phase (i : Fin r) (u : ℝ) := -2*(Real.pi:ℂ)*I*(i.val:ℂ)*u/((1/c:ℝ):ℂ)
  let F (i : Fin r) (u : ℝ) := z i * Complex.exp (phase i u)
  let W (u : ℝ) := u * Real.exp (-2*c*u)
  let K (i j : Fin r) (u : ℝ) := (u : ℂ)*Complex.exp (-(2*(c : ℂ)+I*(gridGap c i j : ℂ))*(u : ℂ))
  have hpair (i j : Fin r) (u : ℝ) :
      (W u : ℂ) * (Complex.exp (phase i u) * conj (Complex.exp (phase j u))) = K i j u := by
    dsimp only [W,K]
    rw [Complex.ofReal_mul, Complex.ofReal_exp, ← Complex.exp_conj, mul_assoc,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    dsimp only [phase,gridGap]
    simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_inv, Complex.ofReal_sub,
      Complex.ofReal_ofNat, Complex.ofReal_natCast, map_mul, map_neg, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I, Complex.conj_natCast, div_eq_mul_inv, one_mul, inv_inv]
    ring
  let Q (i j : Fin r) (u : ℝ) := (z i*conj (z j))*K i j u
  have cont (i j : Fin r) : Continuous (Q i j) := by unfold Q K; fun_prop
  have pointwise (u : ℝ) : ((W u * ‖∑ i, F i u‖^2 : ℝ) : ℂ) = ∑ i, ∑ j, Q i j u := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj']
    simp only [map_sum, Finset.sum_mul, Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    dsimp only [Q,F]
    rw [← hpair, map_mul]
    ring
  have eq : ((∫ u in a..(2*a), W u*‖∑ i, F i u‖^2 : ℝ) : ℂ) =
      ∑ i, ∑ j, (z i*conj (z j))*tailBandIntegral a c i j := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [pointwise]
    rw [intervalIntegral.integral_finsetSum (fun i _ =>
      (continuous_finsetSum univ (fun j _ => cont i j)).intervalIntegrable _ _)]
    apply sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum (fun j _ => (cont i j).intervalIntegrable _ _)]
    simp only [Q, K, tailBandIntegral, intervalIntegral.integral_const_mul]
  exact (congrArg Complex.re eq).symm

theorem tailBandIntegral_lower {r : ℕ} {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (hlen : 1/c ≤ a)
    (z : EuclideanSpace ℂ (Fin r)) :
    a*Real.exp (-4*c*a)/c*‖z‖^2 ≤
      (∑ i, ∑ j, z i*conj (z j)*tailBandIntegral a c i j).re := by
  rw [tailBandIntegral_synthesis, EuclideanSpace.norm_sq_eq]
  let h := 1/c
  let F (u : ℝ) := ∑ i : Fin r, z i*Complex.exp (-2*(Real.pi:ℂ)*I*(i.val:ℂ)*u/(h:ℂ))
  have hF : Continuous F := by unfold F; fun_prop
  have hh : 0 < h := one_div_pos.mpr hc
  have hinj : Function.Injective (fun i : Fin r => (i.val : ℤ)) := by
    intro i j hij
    change (i.val : ℤ) = (j.val : ℤ) at hij
    exact Fin.ext (by exact_mod_cast hij)
  have hperiod := LiLiuRemotePeriod.integral_period_gram univ _ hinj (fun i => z i) a h hh
  simp only [Int.cast_natCast] at hperiod
  change (∫ u in a..a+h, ‖F u‖^2) = _ at hperiod
  have hsub : (∫ u in a..a+h, ‖F u‖^2) ≤ ∫ u in a..(2*a), ‖F u‖^2 := by
    apply intervalIntegral.integral_mono_interval le_rfl (by linarith) (by dsimp [h]; linarith)
      (Filter.Eventually.of_forall fun _ => sq_nonneg _) ((hF.norm.pow 2).intervalIntegrable ..)
  let m := a*Real.exp (-4*c*a)
  have hm : 0 ≤ m := mul_nonneg ha.le (Real.exp_pos _).le
  calc
    _ = m*(h*∑ i, ‖z i‖^2) := by dsimp [m,h]; ring
    _ = m*∫ u in a..a+h, ‖F u‖^2 := by rw [hperiod]
    _ ≤ m*∫ u in a..(2*a), ‖F u‖^2 := mul_le_mul_of_nonneg_left hsub hm
    _ = ∫ u in a..(2*a), m*‖F u‖^2 := (intervalIntegral.integral_const_mul ..).symm
    _ ≤ ∫ u in a..(2*a), (u*Real.exp (-2*c*u))*‖F u‖^2 := by
      apply intervalIntegral.integral_mono_on (by linarith)
        ((continuous_const.mul (hF.norm.pow 2)).intervalIntegrable ..)
        ((show Continuous (fun u : ℝ => (u*Real.exp (-2*c*u))*‖F u‖^2) by fun_prop).intervalIntegrable ..)
      intro u hu
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      apply mul_le_mul hu.1 _ (Real.exp_pos _).le (ha.le.trans hu.1)
      exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hu.2 hc.le])

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.tailBandIntegral_synthesis
#print axioms LiLiuRemoteSelberg.tailBandIntegral_lower
