import RemotePulseArithmetic

noncomputable section
open Finset Set MeasureTheory GoldbachSpectral435 ConditionalGoldbach
namespace LiLiuRemotePulseCost

private theorem endpoint_mass {f : ℝ→ℝ} (hf : ContDiff ℝ 1 f) {a b : ℝ} (hab : a≤b) :
    (b-a)*f a^2≤2*(∫ u in a..b,f u^2)+2*(b-a)^2*(∫ u in a..b,deriv f u^2) := by
  let G (u : ℝ) := f u-f a
  have hG : ContDiff ℝ 1 G := hf.sub contDiff_const
  have hd (u : ℝ) : deriv G u=deriv f u := by dsimp [G]; exact deriv_sub_const ..
  let E := ∫ u in a..b,deriv f u^2
  have hpt (u : ℝ) (hu : u∈Icc a b) : f a^2≤2*f u^2+2*(b-a)*E := by
    have h := LiLiuPositiveRank.point_sq_le_cell hG hu (sub_self _)
    simp only [hd] at h
    change (f u-f a)^2≤(b-a)*E at h
    nlinarith only [h,sq_nonneg (2*f u-f a)]
  have hc : Continuous (fun u : ℝ => 2*f u^2) := continuous_const.mul (hf.continuous.pow 2)
  have h := intervalIntegral.integral_mono_on (μ:=volume) hab (continuous_const.intervalIntegrable ..)
    ((hc.add continuous_const).intervalIntegrable ..) hpt
  simp only [Pi.add_apply] at h
  rw [intervalIntegral.integral_add (f:=fun u : ℝ => 2*f u^2) (g:=fun _ => 2*(b-a)*E)
    (hc.intervalIntegrable ..) (continuous_const.intervalIntegrable ..),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const,intervalIntegral.integral_const] at h
  simpa only [smul_eq_mul] using h.trans_eq (by dsimp [E]; ring)

/-- Sampling every integer node costs the continuous mass and a derivative
error at the true mesh, even if the chosen coarser mesh does not divide M. -/
theorem sampled_mass {M : ℕ} (hM : 0<M) {f : ℝ→ℝ} (hf : ContDiff ℝ 1 f) :
    (M:ℝ)⁻¹*∑ n∈range M,f ((n:ℝ)/M)^2≤2*(∫ u in (0:ℝ)..1,f u^2)+
      2*(M:ℝ)⁻¹^2*(∫ u in (0:ℝ)..1,deriv f u^2) := by
  let a (n : ℕ) := (n:ℝ)/M
  have hp : 0<(M:ℝ) := by exact_mod_cast hM
  have ds (n : ℕ) : a (n+1)-a n=(M:ℝ)⁻¹ := by simp [a,add_div,one_div]
  have cell (n : ℕ) : (M:ℝ)⁻¹*(f (a n))^2≤2*(∫ u in a n..a (n+1),f u^2)+
      2*(M:ℝ)⁻¹^2*(∫ u in a n..a (n+1),deriv f u^2) := by
    have h := endpoint_mass hf (a:=a n) (b:=a (n+1)) (by linarith only [ds n,inv_pos.mpr hp])
    rwa [ds n] at h
  have f1 : Continuous (fun u : ℝ => f u^2) := hf.continuous.pow 2
  have f2 : Continuous (fun u : ℝ => deriv f u^2) := (hf.continuous_deriv le_rfl).pow 2
  have h1 := intervalIntegral.sum_integral_adjacent_intervals (μ:=volume) (a:=a) (n:=M) (fun j _ => f1.intervalIntegrable (a j) (a (j+1)))
  have h2 := intervalIntegral.sum_integral_adjacent_intervals (μ:=volume) (a:=a) (n:=M) (fun j _ => f2.intervalIntegrable (a j) (a (j+1)))
  have h := sum_le_sum (s:=range M) (fun n _ => cell n)
  rw [←mul_sum,sum_add_distrib,←mul_sum,←mul_sum,h1,h2] at h
  simpa only [a,Nat.cast_zero,zero_div,div_self hp.ne'] using h

/-- Coarse nodal zeros reduce the full von Mangoldt sample diagonal at any
modulus. The bound includes all prime powers and is independent of divisibility
between the physical scale and the number of coarse cells. -/
theorem coarse_grid_diagonal {M J N : ℕ} (hJ : 0<J) (hJM : J≤M) {f : ℝ→ℝ} (hf : ContDiff ℝ 1 f)
    (hz : ∀ j<J,f ((j:ℝ)/J)=0) :
    ∑ n∈(range M).filter (fun n => n.Coprime N),(sampleValue M n f)^2 ≤
      4*(Real.log M)^2*(J:ℝ)⁻¹^2*(∫ u in (0:ℝ)..1,deriv f u^2) := by
  have hM := hJ.trans_le hJM
  have hp : 0<(M:ℝ) := by exact_mod_cast hM
  have hj : 0<(J:ℝ) := by exact_mod_cast hJ
  let E := ∫ u in (0:ℝ)..1,deriv f u^2
  have hE : 0≤E := intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
  have hlog : 0≤Real.log (M:ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have hcoeff (n : ℕ) (hn : n∈range M) : mangoldt n≤Real.log M := by
    rcases Nat.eq_zero_or_pos n with hn'|hn'
    · simpa [hn',mangoldt] using hlog
    · exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hn') (by exact_mod_cast (mem_range.mp hn).le))
  have domin (n : ℕ) (hn : n∈range M) : (sampleValue M n f)^2≤(Real.log M)^2*((M:ℝ)⁻¹*f ((n:ℝ)/M)^2) := by
    unfold sampleValue
    rw [div_pow,mul_pow,Real.sq_sqrt hp.le]
    have hh := pow_le_pow_left₀ (show 0 ≤ mangoldt n from ArithmeticFunction.vonMangoldt_nonneg) (hcoeff n hn) 2
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hh (sq_nonneg _)) hp.le).trans_eq (by ring)
  have hnodes := (sum_le_sum_of_subset_of_nonneg (filter_subset (fun n : ℕ => n.Coprime N) (range M)) (fun n _ _ => sq_nonneg (sampleValue M n f))).trans
    (sum_le_sum (s:=range M) (fun n hn => domin n hn))
  rw [←mul_sum,←mul_sum] at hnodes
  have hmass := (midpoints_and_mass hJ hf hz).2
  have he := sampled_mass hM hf
  have hprice := pow_le_pow_left₀ (inv_nonneg.mpr hp.le) (inv_anti₀ hj (show (J:ℝ)≤M by exact_mod_cast hJM)) 2
  change _≤E/(J:ℝ)^2 at hmass
  rw [div_eq_mul_inv,←inv_pow,mul_comm E] at hmass
  change _≤2*_+2*(M:ℝ)⁻¹^2*E at he
  have htot : (M:ℝ)⁻¹*∑ n∈range M,f ((n:ℝ)/M)^2≤4*(J:ℝ)⁻¹^2*E := by
    nlinarith only [hmass,he,mul_le_mul_of_nonneg_right hprice hE]
  exact hnodes.trans ((mul_le_mul_of_nonneg_left htot (sq_nonneg _)).trans_eq (by dsimp [E]; ring))

end LiLiuRemotePulseCost
#print axioms LiLiuRemotePulseCost.sampled_mass
#print axioms LiLiuRemotePulseCost.coarse_grid_diagonal
