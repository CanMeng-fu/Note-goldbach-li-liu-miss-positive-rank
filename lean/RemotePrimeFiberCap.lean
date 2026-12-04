import RemoteSquareResidueHarmonic
import RemoteLowPairMass
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
open Finset Filter ConditionalGoldbach
open scoped Topology

namespace LiLiuRemoteSelberg

/-- Above the fourth power of log N, each individual residue class carries
arbitrarily little squared Mangoldt amplitude, uniformly for its subsets. -/
theorem eventually_prime_fiber_cap {D ε : ℝ} (hD : 1 ≤ D) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log (N:ℝ)
      let Z := ⌈L^4⌉₊
      let M := ⌊Real.exp (D*L)⌋₊
      ∀ (a : ZMod N) (S : Finset ℕ), S ⊆ Icc Z M →
        (∀ n ∈ S, (n:ZMod N) = a) → (∑ n ∈ S, lowAmplitude n^2) ≤ ε := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h₁ : Tendsto (fun N : ℕ => D^2/(Real.log N)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : (2:ℕ)≠0)).comp hlog)
  have hrat : Tendsto (fun N : ℕ => (Real.log N)^3/(N:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,Function.comp_def,Real.rpow_ofNat,Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (3:ℝ) (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h₂ : Tendsto (fun N : ℕ => D^2*(1+D)*((Real.log N)^3/(N:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hrat.const_mul (D^2*(1+D))
  have hsum := h₁.add h₂
  rw [add_zero] at hsum
  filter_upwards [hsum.eventually_le_const hε,hlog.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)]
    with N hscale hL hN
  intro L Z M a S hS hclass
  change 1 ≤ L at hL
  have hLp : 0 < L := by linarith
  have hn : 0 < (N:ℝ) := by exact_mod_cast hN
  have : NeZero N := ⟨by omega⟩
  have hZ : L^4 ≤ (Z:ℝ) := Nat.le_ceil _
  have hZ1 : 1 ≤ Z := by exact_mod_cast (one_le_pow₀ hL : 1 ≤ L^4).trans hZ
  have hZp : 0 < (Z:ℝ) := by exact_mod_cast hZ1
  have hM1 : 1 ≤ M := (Nat.one_le_floor_iff _).mpr (Real.one_le_exp (by positivity))
  have hLM : Real.log M ≤ D*L := by
    simpa only [Real.log_exp] using Real.log_le_log (show (0:ℝ)<M by exact_mod_cast hM1)
      (Nat.floor_le (by positivity : 0≤Real.exp (D*L)))
  by_cases hz : Z ≤ M
  · let A := (Icc Z M).filter (fun n => n%N = a.val%N)
    have hSA : S ⊆ A := by
      intro n hn'
      refine mem_filter.mpr ⟨hS hn',?_⟩
      exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp ((hclass n hn').trans a.natCast_zmod_val.symm)
    have ha := residue_harmonic_le (N:=N) (by omega) hZ1 hz a.val
    have hcoef (n : ℕ) (hn' : n∈S) : lowAmplitude n^2 ≤ (D*L)^2*(1/(n:ℝ)) := by
      have hr := mem_Icc.mp (hS hn')
      have hnp : (0:ℝ)<n := by exact_mod_cast hZ1.trans hr.1
      have hm : mangoldt n ≤ D*L := ArithmeticFunction.vonMangoldt_le_log.trans
        ((Real.log_le_log hnp (by exact_mod_cast hr.2)).trans hLM)
      rw [lowAmplitude,div_pow,Real.sq_sqrt hnp.le,mul_one_div]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg hm 2) hnp.le
    calc
      _ ≤ ∑ n ∈ S, (D*L)^2*(1/(n:ℝ)) := sum_le_sum hcoef
      _ ≤ ∑ n ∈ A, (D*L)^2*(1/(n:ℝ)) := sum_le_sum_of_subset_of_nonneg hSA (by intros; positivity)
      _ ≤ (D*L)^2*(1/(Z:ℝ)+(1+Real.log M)/(N:ℝ)) := by
        rw [←mul_sum]
        exact mul_le_mul_of_nonneg_left ha (sq_nonneg _)
      _ ≤ (D*L)^2*(1/L^4+((1+D)*L)/(N:ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact add_le_add (one_div_le_one_div_of_le (by positivity) hZ)
          (div_le_div_of_nonneg_right (by linarith only [hL,hLM]) hn.le)
      _ = D^2/L^2 + D^2*(1+D)*(L^3/(N:ℝ)) := by field_simp
      _ ≤ ε := hscale
  · have hnil : S=∅ := eq_empty_iff_forall_notMem.mpr fun n hn' => by
      have hr := mem_Icc.mp (hS hn')
      omega
    simp [hnil,hε.le]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_prime_fiber_cap
