import RemoteTinyPrimeColumns
import RemoteTraceTailSubspace
import RemotePrimePairEnergy

noncomputable section
open ConditionalGoldbach Finset Filter LiLiuRemoteShortGram
open scoped Topology

namespace LiLiuRemoteSelberg

theorem eventually_tiny_diagonal_subspace {θ η : ℝ} (hθ : 0<θ) (hη : 0<η) :
    ∀ᶠ N : ℕ in atTop, ∀ S : Finset ℕ, S ⊆ Icc 1 (tinyPrimeMax N) →
      ∀ {r : ℕ} {X : ℝ}, 1<X → ∀ s : Fin r → ℂ, (∀ i, 0≤(s i).re) →
      ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
        (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W):ℝ) ≤ (r:ℝ)*θ ∧
          ∀ z ∈ W, (∑ n ∈ S, ‖longResidueCoeff X s z n‖^2) ≤ η*(Real.log N)^2*‖z‖^2 := by
  classical
  let ε := Real.sqrt (θ*η)/2
  have hε : 0<ε := by dsimp [ε]; positivity
  have hε2 : 2*ε^2 ≤ θ*η := by
    dsimp only [ε]
    nlinarith only [Real.sq_sqrt (mul_pos hθ hη).le,mul_nonneg hθ.le hη.le]
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hh := (Real.isLittleO_log_id_atTop.comp_tendsto hl).bound (show 0<ε/8 by positivity)
  filter_upwards [hl.eventually_ge_atTop 1,hl.eventually_ge_atTop (2*Real.log 2/ε),hh] with N hL1 hbig hlog
  let L := Real.log (N:ℝ)
  let Z := tinyPrimeMax N
  change 1≤L at hL1
  change 2*Real.log 2/ε ≤ L at hbig
  have hL : 0<L := zero_lt_one.trans_le hL1
  have hZ : 1≤Z := by
    change 1 ≤ ⌈L^4⌉₊
    exact Nat.one_le_ceil_iff.mpr (pow_pos hL 4)
  have hZhi : (Z:ℝ)<L^4+1 := Nat.ceil_lt_add_one (by positivity)
  have hlogZ : Real.log Z ≤ ε*L := by
    have h := Real.log_le_log (by exact_mod_cast hZ : (0:ℝ)<Z)
      (by linarith only [hZhi,one_le_pow₀ (n:=4) hL1] : (Z:ℝ)≤2*L^4)
    rw [Real.log_mul (by norm_num) (pow_pos hL 4).ne',Real.log_pow] at h
    norm_num1 at h
    change ‖Real.log L‖ ≤ ε/8*‖L‖ at hlog
    rw [Real.norm_of_nonneg (Real.log_nonneg hL1),Real.norm_of_nonneg hL.le] at hlog
    linarith only [h,hlog,(div_le_iff₀ hε).mp hbig]
  intro S hS r X hX s hs
  let w (n : ℕ) := if n∈S then lowAmplitude n^2 else 0
  let v (n : ℕ) (j : Fin r) : ℂ := if n∈S then phaseSample s n j else 0
  have hw (n : ℕ) : 0≤w n := by dsimp only [w]; split <;> positivity
  have hz (n : ℕ) (hn : n∉S) : w n=0 := ite_eq_right hn
  have hv (n : ℕ) (j : Fin r) : ‖v n j‖≤1 := by
    by_cases hn : n∈S
    · simpa only [v,ite_eq_left hn] using phaseSample_norm_le s (mem_Icc.mp (hS hn)).1 j (hs j)
    · simp [v,hn]
  have hm : (∑' n, w n) ≤ θ*η*L^2 := by
    rw [tsum_eq_sum hz]
    calc
      _ ≤ ∑ n ∈ S, Real.log Z*(mangoldt n/n) := by
        apply sum_le_sum fun n hn => ?_
        have hi := mem_Icc.mp (hS hn)
        have hb := ArithmeticFunction.vonMangoldt_le_log.trans
          (Real.log_le_log (by exact_mod_cast hi.1 : (0:ℝ)<n) (Nat.cast_le.mpr hi.2))
        rw [show w n=lowAmplitude n^2 from ite_eq_left hn,lowAmplitude,div_pow,
          Real.sq_sqrt (Nat.cast_nonneg n),sq,mul_div_assoc]
        exact mul_le_mul_of_nonneg_right hb (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
      _ ≤ Real.log Z*(2*Real.log Z) := by
        rw [←mul_sum]
        exact mul_le_mul_of_nonneg_left (mangoldt_harmonic_le hZ S (fun n hn => mem_Icc.mp (hS hn)))
          (Real.log_natCast_nonneg _)
      _ ≤ _ := by
        nlinarith only [pow_le_pow_left₀ (Real.log_natCast_nonneg _) hlogZ 2,
          mul_le_mul_of_nonneg_right hε2 (sq_nonneg L)]
  have hb : 0<η*L^2 := by positivity
  obtain ⟨W,hd,he⟩ := trace_tail_subspace w v hw (summable_of_ne_finset_zero hz) hv hb
  refine ⟨W,?_,?_⟩
  · apply (mul_le_mul_iff_left₀ hb).mp
    exact (hd.trans (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _))).trans_eq (by ring)
  · intro z hW
    apply le_trans _ (he z hW)
    rw [tsum_eq_sum (s:=S) (fun n hn => by simp [hz n hn])]
    apply sum_le_sum fun n hn => ?_
    have hp := smoothedPerronWeight_nonneg_le_one hX n
    rw [longResidueCoeff_eq_phaseSample X s z (mem_Icc.mp (hS hn)).1]
    change ‖(lowAmplitude n:ℂ)*(smoothedPerronWeight X n:ℂ)*(∑ j,z j*phaseSample s n j)‖^2 ≤ _
    simp only [norm_mul,Complex.norm_real,Real.norm_of_nonneg (lowAmplitude_nonneg n),
      Real.norm_of_nonneg hp.1,mul_pow,w,v,ite_eq_left hn]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_of_le_one_right (sq_nonneg _)
    simpa only [one_pow] using pow_le_pow_left₀ hp.1 hp.2 2

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_tiny_diagonal_subspace

