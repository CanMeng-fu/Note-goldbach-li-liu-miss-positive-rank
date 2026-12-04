import RemoteDiagonalCancellation
import RemoteLowPrimePowerWeight
import RemoteLowSelbergCoeff
import RemoteTraceTailSubspace

noncomputable section
open Finset Filter ConditionalGoldbach

namespace LiLiuRemoteSelberg

def primeFiniteDiagonal {r : ℕ} (N : ℕ) (X : ℝ) (s : Fin r → ℂ)
    (z : EuclideanSpace ℂ (Fin r)) : ℝ :=
  ∑ n ∈ range (⌊X⌋₊+1), if n.Prime ∧ n.Coprime N then ‖longResidueCoeff X s z n‖^2 else 0

def nonPrimeDiagonal {r : ℕ} (N : ℕ) (X : ℝ) (s : Fin r → ℂ)
    (z : EuclideanSpace ℂ (Fin r)) : ℝ :=
  ∑ n ∈ range (⌊X⌋₊+1), if ¬n.Prime ∧ n.Coprime N then ‖longResidueCoeff X s z n‖^2 else 0

theorem finiteDiagonal_eq_prime_add_nonPrime {r : ℕ} (N : ℕ) (X : ℝ) (s : Fin r → ℂ)
    (z : EuclideanSpace ℂ (Fin r)) :
    finiteDiagonal N X s z = primeFiniteDiagonal N X s z + nonPrimeDiagonal N X s z := by
  unfold finiteDiagonal primeFiniteDiagonal nonPrimeDiagonal
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro n _
  by_cases h : n.Prime <;> by_cases h' : n.Coprime N <;> simp [h,h']

/-- The trace cost is bounded by the total von Mangoldt square mass of the
non-primes, uniformly in the number and imaginary parts of the strip points. -/
theorem nonPrimeDiagonal_trace_subspace {r : ℕ} (N : ℕ) {X τ : ℝ} (hX : 1 < X)
    (s : Fin r → ℂ) (hs : ∀ j, 0 ≤ (s j).re) (hτ : 0 < τ) :
    ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
      (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W):ℝ)*τ ≤ (r:ℝ)*(16*Real.log X) ∧
      ∀ z ∈ W, nonPrimeDiagonal N X s z ≤ τ*‖z‖^2 := by
  classical
  let M := ⌊X⌋₊
  let S := (Icc 1 M).filter (fun n => ¬n.Prime)
  let w (n : ℕ) := if n ∈ S then lowAmplitude n ^ 2 else 0
  let v (n : ℕ) (j : Fin r) : ℂ := if n=0 then 0 else phaseSample s n j
  have hM : 1 ≤ M := (Nat.le_floor_iff (by linarith : 0 ≤ X)).mpr (by simpa using hX.le)
  have hw (n : ℕ) : 0 ≤ w n := by dsimp [w]; split <;> positivity
  have hzero (n : ℕ) (hn : n ∉ S) : w n = 0 := ite_eq_right hn
  have hv (n : ℕ) (j : Fin r) : ‖v n j‖ ≤ 1 := by
    by_cases hn : n=0
    · simp [v,hn]
    · simpa [v,hn] using phaseSample_norm_le s (Nat.pos_of_ne_zero hn) j (hs j)
  have hmass : (∑' n, w n) ≤ 16*Real.log X := by
    rw [tsum_eq_sum hzero]
    calc
      _ ≤ ∑ n ∈ S, 2*lowAmplitude n := by
        apply sum_le_sum
        intro n hn
        have hnpos : (0:ℝ)<n := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hn).1).1
        have hweight : lowAmplitude n ≤ 2 := by
          apply (div_le_iff₀ (Real.sqrt_pos.mpr hnpos)).mpr
          have hlog := Real.log_le_rpow_div hnpos.le (by norm_num : (0:ℝ)<1/2)
          rw [← Real.sqrt_eq_rpow] at hlog
          linarith only [hlog,ArithmeticFunction.vonMangoldt_le_log (n:=n)]
        rw [show w n = lowAmplitude n^2 from ite_eq_left hn,sq]
        exact mul_le_mul_of_nonneg_right hweight (lowAmplitude_nonneg _)
      _ ≤ 16*Real.log M := by
        rw [← mul_sum]
        linarith only [low_prime_power_weight_le_log M hM]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact Real.log_le_log (by exact_mod_cast hM) (Nat.floor_le (by linarith))
  obtain ⟨W,hW,hform⟩ := trace_tail_subspace w v hw (summable_of_ne_finset_zero hzero) hv hτ
  refine ⟨W,hW.trans (mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg _)),?_⟩
  intro z hz
  apply le_trans _ (hform z hz)
  unfold nonPrimeDiagonal
  rw [tsum_eq_sum (s:=range (M+1)) (fun n hn => ?_)]
  · apply sum_le_sum
    intro n hn
    split_ifs with h
    · by_cases hn0 : n=0
      · subst n
        simpa [longResidueCoeff,mangoldt] using
          (mul_nonneg (hw 0) (sq_nonneg ‖∑ j,z j*v 0 j‖))
      · have hnS : n ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0,
            Nat.le_of_lt_succ (mem_range.mp hn)⟩,h.1⟩
        have hp := smoothedPerronWeight_nonneg_le_one hX n
        rw [longResidueCoeff_eq_phaseSample X s z (Nat.pos_of_ne_zero hn0)]
        change ‖(lowAmplitude n:ℂ)*(smoothedPerronWeight X n:ℂ)*(∑ j,z j*phaseSample s n j)‖^2 ≤ _
        simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (lowAmplitude_nonneg n),
          Real.norm_of_nonneg hp.1, mul_pow, w,ite_eq_left hnS,v,ite_eq_right hn0]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        apply mul_le_of_le_one_right (sq_nonneg _)
        simpa using pow_le_pow_left₀ hp.1 hp.2 2
    · exact mul_nonneg (hw n) (sq_nonneg _)
  · have hnS : n ∉ S := by
      intro hnS
      exact hn (mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp (mem_filter.mp hnS).1).2))
    simp [hzero n hnS]

theorem eventually_nonPrimeDiagonal_subspace {D θ η : ℝ} (hD : 1 ≤ D) (hθ : 0 < θ)
    (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ {r : ℕ} (s : Fin r → ℂ), (∀ j, 0 ≤ (s j).re) →
      ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
        (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W):ℝ) ≤ θ*r ∧
        ∀ z ∈ W, nonPrimeDiagonal N (Real.exp (D*Real.log N)) s z ≤ η*(Real.log N)^2*‖z‖^2 := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hl.eventually_ge_atTop 1,hl.eventually_ge_atTop (16*D/(θ*η))] with N hp hscale
  let L := Real.log N
  change 1 ≤ L at hp
  change 16*D/(θ*η) ≤ L at hscale
  have hL : 0 < L := by linarith
  have hX : 1 < Real.exp (D*L) := Real.one_lt_exp_iff.mpr (mul_pos (by linarith) hL)
  intro r s hs
  obtain ⟨W,hd,hf⟩ := nonPrimeDiagonal_trace_subspace N hX s hs (mul_pos hη (sq_pos_of_pos hL))
  refine ⟨W,?_,hf⟩
  rw [Real.log_exp] at hd
  apply (mul_le_mul_iff_left₀ (mul_pos hη (sq_pos_of_pos hL))).mp
  calc
    _ ≤ _ := hd
    _ ≤ (r:ℝ)*((L*(θ*η))*L) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      simpa only [← mul_assoc] using
        (mul_le_mul_of_nonneg_right ((div_le_iff₀ (mul_pos hθ hη)).mp hscale) hL.le)
    _ = _ := by ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.finiteDiagonal_eq_prime_add_nonPrime
#print axioms LiLiuRemoteSelberg.nonPrimeDiagonal_trace_subspace
#print axioms LiLiuRemoteSelberg.eventually_nonPrimeDiagonal_subspace
