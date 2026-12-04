import Conjectures.Goldbach.BinaryShiftShortMixedEnergy

noncomputable section
open Finset Filter
open scoped Topology
open Conjectures.Goldbach.ShiftPairSieve.Foundation

namespace LiLiuRemoteSelberg

private theorem singular_exp_le (d : ℕ) :
    CentralSelberg.singular d ≤ Real.exp (∑ p ∈ d.primeFactors.filter (2 < ·), 3/(p:ℝ)) := by
  rw [Real.exp_sum]
  unfold CentralSelberg.singular
  apply Finset.prod_le_prod₀
  · intro p hp
    have h : (2:ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
    positivity
  · intro p hp
    have h : (3:ℝ) ≤ p := by
      exact_mod_cast (show 3 ≤ p from (Finset.mem_filter.mp hp).2)
    have h₁ : 1/((p:ℝ)-2) ≤ 3/(p:ℝ) := by
      apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
      linarith
    exact (by linarith only [h₁] : 1+1/((p:ℝ)-2) ≤ 3/(p:ℝ)+1).trans (Real.add_one_le_exp _)

/-- A uniform subpower of log N bound for the singular correction of every
positive shift up to N squared. Only the elementary weighted prime harmonic
bound and the logarithmic mass of distinct prime divisors are used. -/
theorem eventually_singular_le_log_rpow (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ d : ℕ, 1 ≤ d → d ≤ N^2 →
      CentralSelberg.singular d ≤ (Real.log N)^ε := by
  obtain ⟨P, hP⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (12/ε))
  let C := ∑ p ∈ range P, 3/(p:ℝ)
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hlog.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp hlog).eventually_ge_atTop ((C+6/Real.log 2)/(ε/2))]
    with N hL2 hlarge
  intro d hd hdN
  let L := Real.log N
  change 2 ≤ L at hL2
  change (C+6/Real.log 2)/(ε/2) ≤ Real.log L at hlarge
  have hL : 0 < L := by linarith
  let y := ⌊L⌋₊
  have hy : 1 ≤ y := (Nat.le_floor_iff hL.le).mpr (by norm_num; linarith)
  have hyL : (y:ℝ) ≤ L := Nat.floor_le hL.le
  let S := d.primeFactors.filter (2 < ·)
  let T := S.filter (fun p => ¬p<P)
  let f := fun p : ℕ => 3/(p:ℝ)
  have hs : ∑ p ∈ S.filter (·<P), f p ≤ C :=
    sum_le_sum_of_subset_of_nonneg (fun p hp => mem_range.mpr (mem_filter.mp hp).2)
      (fun p _ _ => by dsimp [f]; positivity)
  have hmid : ∑ p ∈ T.filter (·≤y), f p ≤ (ε/4)*(2*Real.log L) := by
    have hsub : T.filter (·≤y) ⊆ y.primesLE := by
      intro p hp
      obtain ⟨hT, hpy⟩ := mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨hpy,Nat.prime_of_mem_primeFactors
        (mem_filter.mp (mem_filter.mp hT).1).1⟩
    calc
      _ ≤ ∑ p ∈ T.filter (·≤y), (ε/4)*(Real.log p/(p:ℝ)) := by
        apply sum_le_sum
        intro p hp
        have hh := hP p (le_of_not_gt (mem_filter.mp (mem_filter.mp hp).1).2)
        change 12/ε ≤ Real.log p at hh
        have hn : 3 ≤ (ε/4)*Real.log p := by linarith only [(div_le_iff₀ hε).mp hh]
        simpa [f, mul_div_assoc'] using div_le_div_of_nonneg_right hn (Nat.cast_nonneg p)
      _ ≤ ∑ p ∈ y.primesLE, (ε/4)*(Real.log p/(p:ℝ)) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => mul_nonneg (by positivity)
          (div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg _)))
      _ ≤ _ := by
        rw [← mul_sum]
        have hl := Real.log_le_log (by exact_mod_cast hy : 0 < (y:ℝ)) hyL
        exact mul_le_mul_of_nonneg_left ((CentralSelberg.weighted_harmonic y hy).trans
          (mul_le_mul_of_nonneg_left hl (by norm_num))) (by positivity)
  have htail : ∑ p ∈ T.filter (fun p => ¬p≤y), f p ≤ 6/Real.log 2 := by
    let a := 3/(L*Real.log 2)
    have ha : 0 ≤ a := div_nonneg (by norm_num) (mul_nonneg hL.le hlog₂.le)
    have hsub : T.filter (fun p => ¬p≤y) ⊆ d.primeFactors :=
      fun _ hp => (mem_filter.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    calc
      _ ≤ ∑ p ∈ T.filter (fun p => ¬p≤y), a*Real.log p := by
        apply sum_le_sum
        intro p hp
        have hpL : L < (p:ℝ) := by
          by_contra! h
          exact (mem_filter.mp hp).2 ((Nat.le_floor_iff hL.le).mpr h)
        have hlogp : Real.log 2 ≤ Real.log p :=
          Real.log_le_log (by norm_num) (by exact_mod_cast (Nat.prime_of_mem_primeFactors (hsub hp)).two_le)
        calc
          f p ≤ 3/L := div_le_div_of_nonneg_left (by norm_num) hL hpL.le
          _ = a*Real.log 2 := by dsimp [a]; field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left hlogp ha
      _ ≤ ∑ p ∈ d.primeFactors, a*Real.log p :=
        sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => mul_nonneg ha (Real.log_natCast_nonneg _))
      _ ≤ a*(2*L) := by
        rw [← mul_sum]
        apply mul_le_mul_of_nonneg_left _ ha
        apply (CentralSelberg.prime_log_mass d hd).trans
        have h := Real.log_le_log (by exact_mod_cast hd : 0 < (d:ℝ)) (by exact_mod_cast hdN : (d:ℝ) ≤ (N:ℝ)^2)
        simpa [L,Real.log_pow] using h
      _ = _ := by dsimp [a]; field_simp; ring
  have htotal : ∑ p ∈ S, f p ≤ C + (ε/4)*(2*Real.log L) + 6/Real.log 2 := by
    have h₁ := sum_filter_add_sum_filter_not S (·<P) f
    have h₂ := sum_filter_add_sum_filter_not T (·≤y) f
    change _ + ∑ p ∈ T, f p = _ at h₁
    linarith only [h₁,h₂,hs,hmid,htail]
  apply (singular_exp_le d).trans
  rw [Real.rpow_def_of_pos hL, Real.exp_le_exp]
  change ∑ p ∈ S, f p ≤ Real.log L * ε
  linarith only [htotal,(div_le_iff₀ (by positivity : 0 < ε/2)).mp hlarge]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_singular_le_log_rpow
