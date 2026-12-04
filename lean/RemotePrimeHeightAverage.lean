import RemotePrimeRatioExpansion
import RemotePrimeRatioGap

noncomputable section
open Filter Finset MeasureTheory ConditionalGoldbach
open scoped Topology ComplexConjugate

namespace LiLiuRemoteSelberg

def primeHeightEntry (N H M : ℕ) (X : ℝ) (s v : ℂ) (t : ℝ) : ℂ :=
  ∑ x ∈ primeRatioPairs N H M, ratioEntryCoeff N X s v x *
    heightPhase (Real.log x.2-Real.log x.1) t

/-- A simultaneous finite-height mean square for the entire prime-pair
matrix. The height loss is explicit in the support and the number of pairs. -/
theorem exists_height_small_matrix {N M : ℕ} [NeZero N] (he : Even N) (hn : 4≤N) (hM : N≤M)
    (H : ℕ) {X T : ℝ} (hX : 1<X) (hT : 0<T) {r : ℕ}
    (s : Fin r → ℂ) (hs : ∀ j, 0≤(s j).re) :
    ∃ t ∈ Set.Icc 0 T, T*(∑ i, ∑ j, ‖primeHeightEntry N H M X (s i) (s j) t‖^2) ≤
      (r:ℝ)^2*(T+2*(M:ℝ)^2*(primeRatioPairs N H M).card)*(12*(1+Real.log M)^6/(N:ℝ)) := by
  classical
  let P := primeRatioPairs N H M
  let ω := fun x : ℕ×ℕ => Real.log x.2-Real.log x.1
  let E (i j : Fin r) (t : ℝ) := primeHeightEntry N H M X (s i) (s j) t
  let f := fun t => ∑ i, ∑ j, ‖E i j t‖^2
  let B := 12*(1+Real.log M)^6/(N:ℝ)
  let G := T+2*(M:ℝ)^2*P.card
  have hMm : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have hG : 0≤G := by dsimp [G]; positivity
  have gap (x : ℕ×ℕ) (hx : x∈P) (y : ℕ×ℕ) (hy : y∈P) (hxy : x≠y) :
      1/(M:ℝ)^2 ≤ |ω x-ω y| := by
    obtain ⟨xa,xb,xp,xq,xne,_⟩ := (show x.1∈Icc 1 M ∧ x.2∈Icc 1 M ∧
      x.1.Prime ∧ x.2.Prime ∧ x.1≠x.2 ∧ _ from
      ⟨(mem_product.mp (mem_filter.mp hx).1).1,(mem_product.mp (mem_filter.mp hx).1).2,(mem_filter.mp hx).2⟩)
    have hy' := (mem_filter.mp hy).2
    have ym := mem_product.mp (mem_filter.mp hy).1
    apply prime_ratio_log_gap xq xp hy'.2.1 hy'.1 (mem_Icc.mp xb).2 (mem_Icc.mp xa).2
      (mem_Icc.mp ym.2).2 (mem_Icc.mp ym.1).2 (Ne.symm xne) (Ne.symm hy'.2.2.1)
    intro h
    exact hxy (congrArg Prod.swap h)
  have hcont (i j : Fin r) : Continuous (fun t => ‖E i j t‖^2) := by
    dsimp [E,primeHeightEntry,heightPhase]; fun_prop
  have cf : Continuous f := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => hcont i j
  have hentry (i j : Fin r) : (∫ t in (0:ℝ)..T, ‖E i j t‖^2) ≤ G*B := by
    have h := height_mean_square_le P (ratioEntryCoeff N X (s i) (s j)) ω
      (by positivity : (0:ℝ)<1/(M:ℝ)^2) hT.le gap
    rw [show (2:ℝ)/(1/(M:ℝ)^2)=2*(M:ℝ)^2 by simp [div_eq_mul_inv]] at h
    exact h.trans (mul_le_mul_of_nonneg_left (prime_ratio_coeff_sq_mass_le he hn hM hX (hs i) (hs j)) hG)
  have hint : (∫ t in (0:ℝ)..T, f t) ≤ (r:ℝ)^2*G*B := by
    dsimp only [f]
    rw [intervalIntegral.integral_finsetSum (fun i _ =>
      (continuous_finsetSum _ fun j _ => hcont i j).intervalIntegrable _ _)]
    calc
      _ ≤ ∑ _i : Fin r, ∑ _j : Fin r, G*B := by
        apply sum_le_sum fun i _ => ?_
        rw [intervalIntegral.integral_finsetSum (fun j _ => (hcont i j).intervalIntegrable _ _)]
        exact sum_le_sum fun j _ => hentry i j
      _ = _ := by simp [sq]; ring
  obtain ⟨t,ht,hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hT.le) cf.continuousOn
  refine ⟨t,ht,?_⟩
  have hlow : (∫ _x in (0:ℝ)..T, f t) ≤ ∫ x in (0:ℝ)..T, f x :=
    intervalIntegral.integral_mono_on hT.le (continuous_const.intervalIntegrable _ _)
      (cf.intervalIntegrable _ _) (isMinOn_iff.mp hmin)
  simpa only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] using hlow.trans hint

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.exists_height_small_matrix

