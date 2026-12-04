import RemoteBilinearImbalance
import RemoteCompleteFactorRow
import RemoteFactorKloosterman

noncomputable section
open Filter Finset ConditionalGoldbach
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

def factorNontrivialModes (N : ℕ) [NeZero N] := (univ : Finset (ZMod N)).filter (fun m => m≠ -m)

def factorFourierRow {N : ℕ} [NeZero N] (p : ℕ) (T : ZMod N→ZMod N→ℂ) :=
  (N:ℂ)⁻¹^2 * ∑ m∈factorNontrivialModes N,∑ n∈factorNontrivialModes N,
    (factorKloosterman m (n*p)-factorKloosterman m (-(n*p)))*factorTableDFT T m n

theorem factor_multiplier_zero {N : ℕ} [NeZero N] {p : ZMod N} (hp : IsUnit p) {m n : ZMod N}
    (h : m= -m ∨ n= -n) : factorKloosterman m (n*p)-factorKloosterman m (-(n*p))=0 := by
  rw [←factor_fourier_multiplier hp,odd_factor_projection_exact]
  let F (x y : ZMod N) := ZMod.stdAddChar (m*x+n*y)
  have hz : oddFactorProjection F=fun _ _ => 0 := by
    funext x y
    rcases h with hm|hn
    · have hx (a : ZMod N) : m*(-a)=m*a := by rw [mul_neg,←neg_mul,←hm]
      simp only [oddFactorProjection,F,hx]; ring
    · have hy (a : ZMod N) : n*(-a)=n*a := by rw [mul_neg,←neg_mul,←hn]
      simp only [oddFactorProjection,F,hy]; ring
  change oddFactorSum p (oddFactorProjection F)=0
  simp [hz,oddFactorSum]

theorem odd_factor_sum_eq_nontrivial_modes {N : ℕ} [NeZero N] {p : ℕ} (hp : p.Coprime N)
    (T : ZMod N→ZMod N→ℂ) : oddFactorSum (p:ZMod N) T=factorFourierRow p T := by
  have hu := (ZMod.isUnit_iff_coprime p N).mpr hp
  rw [odd_factor_fourier_identity hu,factorFourierRow]; congr 1
  simp only [factorNontrivialModes,sum_filter]
  apply sum_congr rfl fun m _ => ?_
  by_cases hm : m= -m
  · rw [ite_eq_right (not_not.mpr hm)]
    apply sum_eq_zero fun n _ => ?_
    rw [factor_multiplier_zero hu (Or.inl hm),zero_mul]
  · rw [ite_eq_left hm]
    apply sum_congr rfl fun n _ => ?_
    by_cases hn : n= -n
    · rw [ite_eq_right (not_not.mpr hn),factor_multiplier_zero hu (Or.inr hn),zero_mul]
    · rw [ite_eq_left hn]

def factorFourierWeight (N M p R : ℕ) [NeZero N] (w : ℕ→ℂ) :=
  factorFourierRow (N:=N) p (factorResidueTable M R (factorRowAmplitude N M p w))

/-- This is an exact equality for the original smooth midpoint coefficients,
with both factors, the signs and the common test vector retained. -/
theorem bilinear_midpoint_fourier {N M A R : ℕ} [NeZero N] (hn : 4≤N) (hshort : 2*A<N) (hr : 1≤R)
    (f F : ℕ→ℂ) (W : ℕ→ℕ→ℝ) (hW : ∀ p q, M<q → W p q=0) :
    midpointDiscrepancy N M A f F W (fun p j =>
      highVaughan R (j*N+p)/Real.log (j*N+p:ℕ)-highVaughan R (j*N-p)/Real.log (j*N-p:ℕ)) =
      ∑ p∈shortShiftPrimes N A,factorFourierWeight N M p R (fun j => f p*(W p (j*N+p):ℂ)*conj (F (j*N))) := by
  unfold midpointDiscrepancy
  apply sum_congr rfl fun p hp => ?_
  obtain ⟨hi,_,hcop⟩ := mem_filter.mp hp
  obtain ⟨hpos,hpA⟩ := mem_Icc.mp hi
  let w (j : ℕ) := f p*(W p (j*N+p):ℂ)*conj (F (j*N))
  have hrow := bilinear_row_odd_projection (M:=M) hn hpos (by omega) hcop hr w (by
    intro j _ hq; simp [w,hW p _ hq])
  rw [←odd_factor_projection_exact,odd_factor_sum_eq_nontrivial_modes hcop] at hrow
  apply Eq.trans _ hrow
  apply sum_congr rfl fun j _ => ?_
  simp only [w,Complex.ofReal_mul]; ring

theorem eventually_bilinear_form_fourier {D h δ ρ c : ℝ} (hD : 1≤D) (hh : 0<h) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), let L := Real.log N
      let X := Real.exp (D*L)
      let M := ⌊X⌋₊
      let A := ⌊Real.exp ((1-h)*L)⌋₊
      let R := factorCutoff N (h/4)
      let W := shiftWindowEnvelope N M δ ρ h
      ∀ r : ℕ, ∀ t : Fin r→ℝ, ∀ z : EuclideanSpace ℂ (Fin r),
        let s (j : Fin r) := line (c/L) (t j)
        let f := longResidueCoeff X s z
        let F := smoothPrimeRow X (c/L) t z
        bilinearImbalanceForm N D δ ρ h c t z=weightedPrimeOff N D s z (longWindowWeight N A δ ρ h)-
          2*(∑ p∈shortShiftPrimes N A,factorFourierWeight N M p R (fun j => f p*(W p (j*N+p):ℂ)*conj (F (j*N)))).re := by
  filter_upwards [eventually_reflected_shift_scale hD hh c,eventually_factor_cutoff_cube (show 0<h/4 by positivity)] with N hs hc
  intro inst L X M A R W r t z s f F
  obtain ⟨hn,_,_,_,hA,_⟩ := hs
  have hw (p q : ℕ) (hq : M<q) : W p q=0 := by simp [W,shiftWindowEnvelope,shiftWindowHi,not_le.mpr hq]
  exact congrArg (fun u : ℂ => weightedPrimeOff N D s z (longWindowWeight N A δ ρ h)-2*u.re)
    (bilinear_midpoint_fourier hn hA hc.1 f F W hw)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.factor_multiplier_zero
#print axioms LiLiuRemoteSelberg.bilinear_midpoint_fourier
#print axioms LiLiuRemoteSelberg.eventually_bilinear_form_fourier
