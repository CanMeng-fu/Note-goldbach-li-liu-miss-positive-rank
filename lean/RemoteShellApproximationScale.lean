import RemoteShellOddApproximation
import RemoteShellPrimeIndicators

noncomputable section
open Filter Finset ConditionalGoldbach LiLiuRemoteReflection
open scoped Topology

namespace LiLiuRemoteSelberg

/-- A uniform approximation in normalized character norm on every translated
grid of logarithmic height and every subset of the selected long primes. -/
theorem eventually_shell_sample_approx {D H ε : ℝ} (hD : 1≤D) (hH : 0≤H) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N →
      let L := Real.log N
      let X := Real.exp (D*L)
      ∀ (r : ℕ), (r:ℝ)≤2*L^2 → ∀ σ : ℝ, 0≤σ → σ≤1 → ∀ t : Fin r → ℝ,
      (∀ i, |t i|≤H*L) → ∀ (z : EuclideanSpace ℂ (Fin r)) (S : Finset ℕ),
      (∀ p∈S, p.Prime ∧ L^12≤((p/N:ℕ):ℝ) ∧ (p:ℝ)≤X) →
      ‖oddSample (fun χ : Character N => ∑ p∈S,longResidueCoeff X (fun i => line σ (t i)) z p*χ p) -
        oddSample (fun χ : Character N => ∑ p∈S,smoothPrimeRow X σ t z ((p/N)*N)*χ p)‖ ≤ ε*‖z‖ := by
  let C := 64*(1+H)*D*(1+D)
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hl.eventually_ge_atTop (C/ε),hl.eventually_ge_atTop 1,eventually_ge_atTop (4:ℕ)] with N hsmall hL1 hN
  intro inst he L X r hr σ hσ hσ' t ht' z S hS
  let M := ⌊X⌋₊
  let J := ⌈L^12⌉₊
  change 1≤L at hL1
  change C/ε≤L at hsmall
  have hL := zero_lt_one.trans_le hL1
  have hDL : 1≤D*L := one_le_mul_of_one_le_of_one_le hD hL1
  have hX : 1≤Real.log X := by simpa only [X,Real.log_exp] using hDL
  have hJ : 0<J := Nat.ceil_pos.mpr (pow_pos hL 12)
  have hM : 1≤M := Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_exp (show 0≤D*L by linarith only [hDL]))
  have hlogM : Real.log M≤D*L := by
    have hm : 0<(M:ℝ) := Nat.cast_pos.mpr hM
    exact (Real.log_le_log hm (Nat.floor_le (Real.exp_pos _).le)).trans_eq (Real.log_exp _)
  have hs := shell_odd_sample_error he hN hJ hX hσ hσ' (mul_nonneg hH hL.le) hDL t ht' z S (M:=M) (fun p hp => by
    obtain ⟨hp',hj,hmax⟩ := hS p hp
    exact ⟨hp',Nat.ceil_le.mpr hj,Nat.le_floor hmax,(Real.log_le_log (Nat.cast_pos.mpr hp'.pos) hmax).trans_eq (Real.log_exp _)⟩)
  have hroot : L^6≤Real.sqrt J := by
    calc
      _ = Real.sqrt (L^12) := by rw [show L^12=(L^6)^2 by ring,Real.sqrt_sq (pow_nonneg hL.le 6)]
      _ ≤ _ := Real.sqrt_le_sqrt (Nat.le_ceil _)
  have hnum : 32*(1+H*L)*(D*L)*(r:ℝ)*‖z‖*(1+Real.log M) ≤ C*L^5*‖z‖ := by
    have h₁ : 1+H*L≤(1+H)*L := by linarith only [hL1]
    have h₂ : 1+Real.log M≤(1+D)*L := by linarith only [hlogM,hL1]
    calc
      _ ≤ 32*((1+H)*L)*(D*L)*(2*L^2)*‖z‖*((1+D)*L) := by
        gcongr
      _ = _ := by dsimp only [C]; ring
  apply hs.trans
  calc
    _ ≤ C*L^5*‖z‖/L^6 :=
      div_le_div₀ (by dsimp only [C]; positivity [zero_lt_one.trans_le hD]) hnum (pow_pos hL 6) hroot
    _ = (C/L)*‖z‖ := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hL).mpr (by
      exact ((div_le_iff₀ hε).mp hsmall).trans_eq (mul_comm L ε))) (norm_nonneg _)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_shell_sample_approx
