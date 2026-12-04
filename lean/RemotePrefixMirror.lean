import RemotePrefixHardy
import RemotePrimeShellCoupling

noncomputable section
open Filter Finset MeasureTheory ConditionalGoldbach GoldbachSpectral435
open LiLiuPositiveRank LiLiuRemoteSelberg LiLiuCentralOddSamples LiLiuCentralOddDiagonal
open LiLiuResidueSquares
namespace LiLiuRemotePrefix

/-- Differences of the centered cumulative weights recover the individual
interior samples, with a dimension-independent comparison of squared norms. -/
theorem interior_energy_le (R : ℕ) (w : ℕ→ℝ) :
    ∑ j ∈ range R,w (j+1)^2 ≤ 4*variation (R+1) w := by
  let c := centered (R+1) w
  have diff (j : ℕ) : w (j+1)=c (j+1)-c j := by
    simp only [c,centered,partialWeight,sum_range_succ]; ring
  have hup := sum_le_sum (s:=range R) (fun j _ => show w (j+1)^2 ≤ 2*c (j+1)^2+2*c j^2 by
    rw [diff]; nlinarith only [sq_nonneg (c (j+1)+c j)])
  have h1 := sum_range_succ' (fun j => c j^2) R
  have h2 := sum_range_succ (fun j => c j^2) R
  rw [sum_add_distrib,←mul_sum,←mul_sum] at hup
  change _≤4*∑ j ∈ range (R+1),c j^2
  linarith only [hup,h1,h2,sq_nonneg (c 0),sq_nonneg (c R)]

private theorem prime_energy_le {N R : ℕ} [NeZero N] (b : ZMod N→ℝ) (hz : ∀ a, ¬IsUnit a → b a=0) :
    ∑ p ∈ shellPrimes R,(Real.log p*b (p:ZMod N))^2 ≤ 4*variation (R+1) (shellWeight N R b) := by
  let F (n : ℕ) := (if n.Coprime N then mangoldt n*b (n:ZMod N) else 0)^2
  have he (p : ℕ) (hp : p.Prime) : (Real.log p*b (p:ZMod N))^2=F p := by
    dsimp only [F]
    by_cases h : p.Coprime N
    · simp [h,mangoldt,ArithmeticFunction.vonMangoldt_apply_prime hp]
    · simp [h,hz _ (fun hu => h ((ZMod.isUnit_iff_coprime p N).mp hu))]
  calc
    _ = ∑ p∈shellPrimes R,F p := sum_congr rfl (fun p hp => he p (mem_filter.mp hp).2)
    _ ≤ ∑ p∈Finset.Ioc R (2*R),F p := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _)
    _ = ∑ j∈range R,shellWeight N R b (j+1)^2 := by
      symm
      apply sum_bij' (fun j _ => R+(j+1)) (fun p _ => p-(R+1))
      · intro j hj; have := mem_range.mp hj; exact mem_Ioc.mpr ⟨by omega,by omega⟩
      · intro p hp; have := mem_Ioc.mp hp; exact mem_range.mpr (by omega)
      · intro j _; omega
      · intro p hp; have := mem_Ioc.mp hp; omega
      · intro j _; rfl
    _ ≤ _ := interior_energy_le R _

/-- Every unit central mirror direction admits an explicit admissible profile
in the same remote window with this lower bound on its genuine sample pairing. -/
theorem eventually_mirror_prefix_test :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], GRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N ≤ (∫ u : ℝ,mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*k) →
      ∀ r : ℕ, 0<r → r≤k → ∀ x : Fin (2*r)→ℝ, (∑ i,x i^2)=1 →
        let R := samplingShell N
        let b := oddSampleMap N r x
        let M := 3*R
        let w := shellWeight N R b
        let g := shellTest M R (R+1) w
        Nonempty (FiniteModelWeight g) ∧
        (mirrorDiagonalConstant/512)*((R:ℝ)*Real.log N*Real.log R)/(N.totient:ℝ) ≤
          Real.sqrt M*∑ i : ZMod N,residueSample N M g i*b i := by
  filter_upwards [eventually_shell_mirror_coupling,eventually_ge_atTop (4:ℕ)] with N h hn
  intro inst hg k hcent r hr hk x hx R b M w g
  have hy : 1≤⌈(Real.log N)^6⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (pow_pos (Real.log_pos (by exact_mod_cast (show 1<N by omega))) 6)).ne'
  have hR : 2≤R := by
    change 2≤(N*⌈(Real.log N)^6⌉₊)^2
    have hN := Nat.mul_le_mul_left N hy
    simp only [Nat.mul_one] at hN
    nlinarith
  have hM : 0<M := by dsimp [M]; omega
  have hbound : R+(R+1)<M := by dsimp [M]; omega
  refine ⟨⟨shellTest_allowed (by omega) hbound w⟩,?_⟩
  have hraw := h hg hcent r hr hk x hx
  change (mirrorDiagonalConstant/128)*(Real.log N*Real.log R)/(N.totient:ℝ) ≤
    ∑ p∈shellPrimes R,(Real.log p*b p)^2/(R:ℝ) at hraw
  rw [←sum_div] at hraw
  have ht := (le_div_iff₀ (by exact_mod_cast (by omega : 0<R))).mp hraw
  have hv := prime_energy_le b (fun i hi => oddSampleMap_vanishes x i hi) (R:=R)
  change _ ≤ 4*variation (R+1) w at hv
  rw [show (∑ i : ZMod N,residueSample N M g i*b i)=_ from shellTest_samples hM hbound.le b,
    mul_div_cancel₀ _ (Real.sqrt_pos.mpr (by exact_mod_cast hM)).ne']
  calc
    _ = ((mirrorDiagonalConstant/128)*(Real.log N*Real.log R)/(N.totient:ℝ)*(R:ℝ))/4 := by ring
    _ ≤ _ := by linarith only [ht,hv]

/-- Simultaneous comparison after charging the full Hardy norm of the selected profile. -/
theorem eventually_mirror_normalized_pairing :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], GRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N ≤ (∫ u : ℝ,mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*k) →
      ∀ r : ℕ, 0<r → r≤k → ∀ x : Fin (2*r)→ℝ, (∑ i,x i^2)=1 →
        let R := samplingShell N
        let b := oddSampleMap N r x
        let M := 3*R
        let w := shellWeight N R b
        let g := shellTest M R (R+1) w
        let B := ∑ i : ZMod N,residueSample N M g i*b i
        ∀ a : ℝ, 0≤a →
          (2*Real.pi*normFunctional M g a)*((mirrorDiagonalConstant/512)*((R:ℝ)*Real.log N*Real.log R)/(N.totient:ℝ)) ≤
            3*(M:ℝ)^(2*a)*(M:ℝ)^2*stepEnergy*B^2 := by
  filter_upwards [eventually_mirror_prefix_test,eventually_ge_atTop (4:ℕ)] with N h hn
  intro inst hg k hcent r hr hk x hx R b M w g B a ha
  have hlog : 0<Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1<N))
  have hy : 1≤⌈(Real.log N)^6⌉₊ := Nat.ceil_pos.mpr (pow_pos hlog 6)
  have hR : 2≤R := by
    change 2≤(N*⌈(Real.log N)^6⌉₊)^2
    have hN := Nat.mul_le_mul_left N hy
    simp only [Nat.mul_one] at hN
    nlinarith
  have hM : 0<M := by dsimp [M]; omega
  have hwin : R+(R+1)<M := by dsimp [M]; omega
  have hlow := (h hg hcent r hr hk x hx).2
  have hB : B=variation (R+1) w/Real.sqrt M := shellTest_samples hM hwin.le b
  change _≤Real.sqrt M*B at hlow
  rw [hB,mul_div_cancel₀ _ (Real.sqrt_pos.mpr (by exact_mod_cast hM)).ne'] at hlow
  have hE : 0≤normFunctional M g a := by
    unfold normFunctional
    apply mul_nonneg (by positivity)
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    have ht' : 0≤t := le_of_lt ht
    exact div_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) ht') _) (sq_nonneg _))
      (add_nonneg zero_le_one (Real.rpow_nonneg (mul_nonneg (Nat.cast_nonneg _) ht') _))) ht'
  exact (mul_le_mul_of_nonneg_left hlow (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) hE)).trans
    (normalized_shell_pairing (by omega : 0<R) hwin b a ha)

end LiLiuRemotePrefix
#print axioms LiLiuRemotePrefix.interior_energy_le
#print axioms LiLiuRemotePrefix.eventually_mirror_prefix_test
#print axioms LiLiuRemotePrefix.eventually_mirror_normalized_pairing
