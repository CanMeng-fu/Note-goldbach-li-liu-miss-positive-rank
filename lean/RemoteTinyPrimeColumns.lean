import RemoteLowPrimePowerWeight
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
open ConditionalGoldbach Finset Filter LiLiuRemoteReflection LiLiuRemoteShortGram

namespace LiLiuRemoteSelberg

def tinyPrimeMax (N : ℕ) : ℕ := ⌈(Real.log N)^4⌉₊

/-- Exact short-character orthogonality bounds a column by the logarithm of
its support endpoint, even when the coefficients are arbitrary complex weights. -/
private theorem short_column_le {N Z : ℕ} [NeZero N] (he : Even N) (hN : 4 ≤ N)
    (hZ : 0 < Z) (hZN : 2*Z<N) (S : Finset ℕ) (hS : S ⊆ Icc 1 Z) (b : ℕ → ℂ)
    (hb : ∀ n ∈ S, ‖b n‖ ≤ lowAmplitude n) :
    ‖oddSample (fun χ : Character N => ∑ n ∈ S, b n*χ n)‖ ≤ 2*Real.log Z := by
  have hi (n : ℕ) (hn : n ∈ S) : 0<n ∧ n≤Z := mem_Icc.mp (hS hn)
  have hlog := Real.log_natCast_nonneg Z
  have hg : ‖oddSample (fun χ : Character N => ∑ n ∈ S, b n*χ n)‖^2 =
      ∑ n ∈ S.filter (fun n => n.Coprime N), ‖b n‖^2 := by
    rw [oddSample_norm_sq]
    apply Complex.ofReal_injective
    push_cast
    simp_rw [← Complex.conj_mul']
    simpa only [mul_comm (starRingEnd ℂ _)] using
      odd_character_short_gram N he hN S (fun n hn => ⟨(hi n hn).1, by have := (hi n hn).2; omega⟩) b b
  apply le_of_sq_le_sq _ (by positivity)
  rw [hg]
  calc
    _ ≤ ∑ n ∈ S, ‖b n‖^2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ ∑ n ∈ S, Real.log Z*(mangoldt n / n) := by
      apply sum_le_sum
      intro n hn
      have hΛ : mangoldt n ≤ Real.log Z := ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast (hi n hn).1) (by exact_mod_cast (hi n hn).2))
      apply (pow_le_pow_left₀ (norm_nonneg _) (hb n hn) 2).trans
      rw [lowAmplitude,div_pow,Real.sq_sqrt (Nat.cast_nonneg n),sq,mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hΛ (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
    _ ≤ Real.log Z*(2*Real.log Z) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (mangoldt_harmonic_le hZ S hi) hlog
    _ ≤ _ := by nlinarith only [sq_nonneg (Real.log Z)]

theorem eventually_tinyPrime_column_norm_le {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → ∀ S : Finset ℕ,
      S ⊆ Icc 1 (tinyPrimeMax N) → ∀ b : ℕ → ℂ, (∀ n ∈ S, ‖b n‖ ≤ lowAmplitude n) →
      ‖oddSample (fun χ : Character N => ∑ n ∈ S, b n*χ n)‖ ≤ ε*Real.log N := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hp := ((isLittleO_log_rpow_rpow_atTop 4 (by norm_num : (0:ℝ)<1)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).bound (by norm_num : (0:ℝ)<1/8)
  have hlog := (Real.isLittleO_log_id_atTop.comp_tendsto hl).bound (by positivity : 0<ε/16)
  filter_upwards [hl.eventually_ge_atTop 1,hl.eventually_ge_atTop (4*Real.log 2/ε),hp,hlog,
    eventually_ge_atTop (8:ℕ)] with N hL1 hL2 hp hlog hN
  let L := Real.log N
  let Z := tinyPrimeMax N
  change 1 ≤ L at hL1
  change 4*Real.log 2/ε ≤ L at hL2
  change ‖L^(4:ℝ)‖ ≤ 1/8*‖(N:ℝ)^(1:ℝ)‖ at hp
  change ‖Real.log L‖ ≤ ε/16*‖L‖ at hlog
  have hL := zero_lt_one.trans_le hL1
  rw [Real.rpow_one,Real.norm_of_nonneg (Nat.cast_nonneg _),show L^(4:ℝ)=L^4 by norm_cast,
    Real.norm_of_nonneg (by positivity)] at hp
  rw [Real.norm_of_nonneg (Real.log_nonneg hL1),Real.norm_of_nonneg hL.le] at hlog
  have hZlo : L^4 ≤ (Z:ℝ) := Nat.le_ceil _
  have hZone : 1 ≤ L^4 := one_le_pow₀ hL1
  have hZ : 0 < (Z:ℝ) := by linarith
  have hZhi : (Z:ℝ) < L^4+1 := Nat.ceil_lt_add_one (by positivity)
  have hNr : (8:ℝ) ≤ N := by exact_mod_cast hN
  have hZN : 2*Z<N := by exact_mod_cast (show (2:ℝ)*Z<N by linarith)
  have hlogZ : Real.log Z ≤ Real.log 2+4*Real.log L := by
    have h := Real.log_le_log hZ (by linarith : (Z:ℝ) ≤ 2*L^4)
    simpa only [Real.log_mul (by norm_num : (2:ℝ)≠0) (pow_ne_zero _ hL.ne'),
      Real.log_pow,Nat.cast_ofNat] using h
  intro inst he S hS b hb
  have h := short_column_le he (by omega : 4 ≤ N) (by exact_mod_cast hZ : 0 < Z) hZN S hS b hb
  apply h.trans
  change 2*Real.log Z ≤ ε*L
  linarith only [hlogZ,hlog,(div_le_iff₀ hε).mp hL2]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_tinyPrime_column_norm_le
