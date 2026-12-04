import RemoteMeanSharpPrimeScale

noncomputable section
open Filter Finset ConditionalGoldbach Complex ArithmeticFunction
open scoped ComplexConjugate
namespace LiLiuRemoteSelberg

def reflectedRowVariation (N M : ℕ) (S : Finset ℕ) (w : ℕ→ℕ→ℂ) (u : ℝ) :=
  let A (p n : ℕ) := criticalRowAmplitude N M p (w p) u n
  rowCoefficientNorm S (fun p => A p M)+∑ m∈range M,rowCoefficientNorm S (fun p => A p m-A p (m+1))

/-- On the actual grid, every short genuine-prime row is included. The
only loss outside its joint variation is the proved prime-power error. -/
theorem eventually_true_prime_variation {D E h δ ρ c a : ℝ} (hD : 1≤D) (hE : 0≤E) (hh : 0<h)
    (hδ : 0<δ) (hc : 0<c) (ha : 0<a) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → GRH N →
      let L := Real.log N
      let X := Real.exp (D*L)
      let M := ⌊X⌋₊
      let A := ⌊Real.exp ((1-h)*L)⌋₊
      ∀ (r : ℕ), (r:ℝ)≤2*L^2 → ∀ (t : Fin r→ℝ) (z : EuclideanSpace ℂ (Fin r)),
        let f := longResidueCoeff X (fun j => line (c/L) (t j)) z
        let F := smoothPrimeRow X (c/L) t z
        let W := shiftWindowEnvelope N M δ ρ h
        let w (p j : ℕ) := f p*(W p (j*N+p):ℂ)*conj (F (j*N))
        ∀ u : ℝ, |u|≤Real.exp (E*L) → ‖pureShiftImbalance N M A f F W‖≤
          C*L^2*reflectedRowVariation N M (shortShiftPrimes N A) w u+a*‖z‖^2 := by
  obtain ⟨C,hC,hu⟩ := eventually_signed_prime_prefix_log_sq (D:=2*D) (by linarith) hE
  refine ⟨C,hC,?_⟩
  filter_upwards [hu,eventually_midpoint_power_correction (ρ:=ρ) hD hh hδ hc ha,
    eventually_reflected_shift_scale hD hh c,eventually_ge_atTop (4:ℕ)] with N hprefix hpow hgeom hN
  intro inst he hg L X M A r hr t z f F W w u hheight
  let S := shortShiftPrimes N A
  let b (p n : ℕ) := criticalRowAmplitude N M p (w p) u n
  let g (n : ℕ) := vonMangoldt n/Real.log n
  let d (p j : ℕ) := g (j*N+p)-g (j*N-p)
  let P := pureShiftImbalance N M A f F W
  let Q := midpointDiscrepancy N M A f F W d
  let T := midpointDiscrepancy N M A f F W (fun p j => properPowerCorrection (j*N+p)-properPowerCorrection (j*N-p))
  have hshort : 2*A<N := hgeom.2.2.2.2.1
  have hp (p : ℕ) (h : p∈S) : 0<p ∧ 2*p<N ∧ p.Coprime N := by
    obtain ⟨hi,_,hcop⟩ := mem_filter.mp h
    obtain ⟨hpos,hle⟩ := mem_Icc.mp hi
    exact ⟨hpos,by omega,hcop⟩
  have hcut (p j : ℕ) (hq : M<j*N+p) : w p j=0 := by
    simp [w,W,shiftWindowEnvelope,shiftWindowHi,not_le.mpr hq]
  have hrow (p : ℕ) (h : p∈S) : (∑ j∈Icc 1 (M+1),f p*((W p (j*N+p)*d p j:ℝ):ℂ)*conj (F (j*N)))=
      b p M*signedMangoldtPrefix N p M u+∑ m∈range M,(b p m-b p (m+1))*signedMangoldtPrefix N p m u := by
    apply Eq.trans _ ((reflected_mangoldt_row hN (hp p h).1 (hp p h).2.1 (hp p h).2.2 (w p) (fun j _ => hcut p j) u).trans (prime_row_abel N p M (b p) u))
    apply sum_congr rfl fun j _ => ?_; dsimp only [w,d,g]; push_cast; ring
  have hpre (m : ℕ) (h : m≤M) (b' : ℕ→ℂ) :
      ‖∑ p∈S,b' p*signedMangoldtPrefix N p m u‖≤C*L^2*rowCoefficientNorm S b' := by
    apply hprefix inst he hg m u _ hheight S b' hp
    rw [show 2*D/2=D by ring]
    exact (Nat.cast_le.mpr h).trans (Nat.floor_le (Real.exp_pos _).le)
  have hQ : ‖Q‖≤C*L^2*reflectedRowVariation N M S w u := by
    change ‖∑ p∈S,∑ j∈Icc 1 (M+1),_‖≤_
    rw [sum_congr rfl hrow,sum_add_distrib,sum_comm (s:=S) (t:=range M)]
    apply (norm_add_le ..).trans
    rw [reflectedRowVariation,mul_add,mul_sum]
    exact add_le_add (hpre M le_rfl _) ((norm_sum_le ..).trans (sum_le_sum fun m hm => hpre m (mem_range.mp hm).le _))
  have hid : P+T=Q := by
    simp only [P,T,Q,pureShiftImbalance,midpointDiscrepancy,←sum_add_distrib]
    apply sum_congr rfl fun p _ => sum_congr rfl fun j _ => ?_
    dsimp only [d,g,properPowerCorrection]; push_cast; ring
  rw [show pureShiftImbalance N M A f F W=Q-T by rw [←hid]; ring]
  exact (norm_sub_le ..).trans (add_le_add hQ (hpow r hr t z))

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_true_prime_variation
