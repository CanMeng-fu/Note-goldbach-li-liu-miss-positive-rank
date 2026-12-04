import RemotePrimeShellClasses
import CentralOddSamples

noncomputable section
open Filter Finset MeasureTheory ConditionalGoldbach LiLiuPositiveRank
open LiLiuCentralOddMass LiLiuCentralOddSamples LiLiuCentralOddDiagonal
namespace LiLiuRemoteSelberg

private theorem sum_shell_by_class {N R : ℕ} [NeZero N] (f : ZMod N→ℝ) :
    ∑ a : ZMod N,shellMass N R a*f a=∑ p∈shellPrimes R,lowAmplitude p*f (p:ZMod N) := by
  classical
  simp only [shellMass,sum_mul,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl fun p _ => ?_
  simp [ite_mul]

/-- The actual central odd amplitudes are sampled in one prescribed remote shell;
the lower bound holds in all the real mirror directions on the same modulus. -/
theorem eventually_shell_mirror_coupling :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], GRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N ≤ (∫ u : ℝ,mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*k) →
      ∀ r : ℕ, 0<r → r≤k → ∀ x : Fin (2*r)→ℝ, (∑ i,x i^2)=1 →
        let R := samplingShell N
        (mirrorDiagonalConstant/128)*(Real.log N * Real.log R)/(N.totient:ℝ) ≤
          ∑ p∈shellPrimes R, (Real.log (p:ℝ)*oddSampleMap N r x (p:ZMod N))^2/R := by
  filter_upwards [eventually_shell_class_floor,eventually_oddGram_log_lower,eventually_ge_atTop (4:ℕ)] with N hc hm hn
  intro inst hg k hcentral r hr hk x hx R
  let b := oddSampleMap N r x
  have hp : 0<(N.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0<N)
  have hN : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hR : 1≤R := by
    have hl : 0<Real.log N := Real.log_pos (by exact_mod_cast (show 1<N by omega))
    have hy : 0<⌈(Real.log N)^6⌉₊ := Nat.ceil_pos.mpr (by positivity)
    exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.mul_ne_zero (by omega) hy.ne'))
  have hRp : 0<(R:ℝ) := by exact_mod_cast hR
  have hroot := Real.sqrt_pos.mpr hRp
  have hlog := Real.log_nonneg (show (1:ℝ)≤R by exact_mod_cast hR)
  have hvec := hm hcentral r hr hk x hx
  change (mirrorDiagonalConstant/16)*Real.log N ≤ (1/2:ℝ)*∑ a : ZMod N,b a^2 at hvec
  let w := Real.sqrt (R:ℝ)/(8*(N.totient:ℝ))
  have hclass (a : ZMod N) : w*b a^2 ≤ shellMass N R a*b a^2 := by
    by_cases ha : IsUnit a
    · exact mul_le_mul_of_nonneg_right (hc hg a ha) (sq_nonneg _)
    · have hz : b a=0 := oddSampleMap_vanishes x a ha
      simp [hz]
  have hsum := sum_le_sum (s:=univ) (fun a _ => hclass a)
  rw [←mul_sum,sum_shell_by_class (fun a => b a^2)] at hsum
  have hterm (p : ℕ) (h : p∈shellPrimes R) :
      (Real.log R/Real.sqrt R)* (lowAmplitude p*b (p:ZMod N)^2) ≤
        (Real.log (p:ℝ)*b (p:ZMod N))^2/R := by
    obtain ⟨hi,hprime⟩ := mem_filter.mp h
    have hpr : (R:ℝ)≤p := by exact_mod_cast (mem_Ioc.mp hi).1.le
    have hpp := lt_of_lt_of_le hRp hpr
    have hlo := Real.log_le_log hRp hpr
    have hcoef : Real.log R/Real.sqrt R * lowAmplitude p ≤ (Real.log (p:ℝ))^2/R := by
      rw [lowAmplitude,mangoldt,ArithmeticFunction.vonMangoldt_apply_prime hprime]
      have hps : Real.sqrt R ≤ Real.sqrt p := Real.sqrt_le_sqrt hpr
      have hs : (0:ℝ)<Real.sqrt p := Real.sqrt_pos.mpr hpp
      have h₂ : Real.log (p:ℝ)/Real.sqrt p ≤ Real.log (p:ℝ)/Real.sqrt R :=
        div_le_div_of_nonneg_left (hlog.trans hlo) hroot hps
      calc
        _ ≤ (Real.log (p:ℝ)/Real.sqrt R)*(Real.log (p:ℝ)/Real.sqrt p) := by
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlo hroot.le) (div_nonneg (hlog.trans hlo) hs.le)
        _ ≤ (Real.log (p:ℝ)/Real.sqrt R)*(Real.log (p:ℝ)/Real.sqrt R) :=
          mul_le_mul_of_nonneg_left h₂ (div_nonneg (hlog.trans hlo) hroot.le)
        _ = _ := by rw [←sq,div_pow,Real.sq_sqrt hRp.le]
    rw [mul_pow]
    calc
      _ = (Real.log R/Real.sqrt R * lowAmplitude p)* b (p:ZMod N)^2 := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)).trans_eq (by ring)
  have hfin := sum_le_sum hterm
  rw [←mul_sum] at hfin
  have hmass := mul_le_mul_of_nonneg_left hvec (show 0≤2*w by dsimp [w]; positivity)
  have hbefore : (2*w)*((mirrorDiagonalConstant/16)*Real.log N) ≤ ∑ p∈shellPrimes R,lowAmplitude p*b (p:ZMod N)^2 := by
    linarith only [hmass,hsum]
  have ht := (mul_le_mul_of_nonneg_left hbefore (div_nonneg hlog hroot.le)).trans hfin
  apply le_trans _ ht
  dsimp [w]
  field_simp
  nlinarith only [mul_nonneg (mul_nonneg mirrorDiagonalConstant_pos.le (Real.log_nonneg hN)) hlog]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_shell_mirror_coupling
