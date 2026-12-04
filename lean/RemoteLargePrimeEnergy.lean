import RemoteLargePrimeTransfer

noncomputable section
open ConditionalGoldbach Finset Complex LiLiuRemoteReflection
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

def largePrimeAt (N n : ℕ) : Prop := n.Prime ∧ tinyPrimeMax N ≤ n

instance (N n : ℕ) : Decidable (largePrimeAt N n) := inferInstanceAs (Decidable (_ ∧ _))

def largePrimeFarOffDiagonal {r : ℕ} (N H : ℕ) (D : ℝ) (s : Fin r → ℂ)
    (z : EuclideanSpace ℂ (Fin r)) : ℝ :=
  let X := Real.exp (D*Real.log N)
  let A := range (⌊X⌋₊+1)
  let c := longResidueCoeff X s z
  ∑ n ∈ A, ∑ m ∈ A, if largePrimeAt N n ∧ largePrimeAt N m ∧ n≠m ∧ (H*N < n ∨ H*N < m) then
    (c n*conj (c m)*residueSign N n m).re else 0

def largePrimeFiniteDiagonal {r : ℕ} (N : ℕ) (X : ℝ) (s : Fin r → ℂ)
    (z : EuclideanSpace ℂ (Fin r)) : ℝ :=
  ∑ n ∈ range (⌊X⌋₊+1), if largePrimeAt N n ∧ n.Coprime N then ‖longResidueCoeff X s z n‖^2 else 0

def largePrimeLowOffDiagonal {r : ℕ} (N H : ℕ) (X : ℝ) (s : Fin r → ℂ)
    (z : EuclideanSpace ℂ (Fin r)) : ℝ :=
  maskedLowOffDiagonal N H X s (fun n m => if largePrimeAt N n ∧ largePrimeAt N m then 1 else 0) z

/-- The two low forms differ only on pairs of primes with at least one
representative below the threshold. The mask is bounded by one. -/
theorem prime_low_sub_large_eq_masked {r : ℕ} (N H : ℕ) (X : ℝ) (s : Fin r → ℂ)
    (z : EuclideanSpace ℂ (Fin r)) :
    primeLowOffDiagonal N H X s z - largePrimeLowOffDiagonal N H X s z =
      maskedLowOffDiagonal N H X s (fun n m =>
        if n.Prime ∧ m.Prime ∧ (n < tinyPrimeMax N ∨ m < tinyPrimeMax N) then 1 else 0) z := by
  unfold primeLowOffDiagonal largePrimeLowOffDiagonal maskedLowOffDiagonal
  rw [←mul_sub,←Complex.sub_re,←sum_sub_distrib]
  congr 2
  apply sum_congr rfl
  intro n _
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro m _
  by_cases hn : n.Prime <;> by_cases hm : m.Prime <;>
    by_cases h₁ : tinyPrimeMax N ≤ n <;> by_cases h₂ : tinyPrimeMax N ≤ m <;>
    simp [largePrimeAt,hn,hm,h₁,h₂,lt_iff_not_ge]

private theorem filtered_synthesis {N r : ℕ} [NeZero N] (he : Even N) (hN : 4≤N)
    (P : ℕ → Prop) [DecidablePred P] (X : ℝ) (s : Fin r → ℂ) (z : EuclideanSpace ℂ (Fin r)) :
    let A := range (⌊X⌋₊+1)
    let c := fun n => if P n then longResidueCoeff X s z n else 0
    ‖∑ j, z j • oddSample (fun χ : Character N => -(∑ n ∈ A.filter P, longColumnCoeff X (s j) n*χ n))‖^2 =
      ∑ n ∈ A, ∑ m ∈ A, (c n*conj (c m)*residueSign N n m).re := by
  classical
  intro A c
  let g := fun χ : Character N => ∑ n ∈ A, c n*χ n
  have hpoly (χ : Character N) :
      (∑ j, z j*(∑ n ∈ A.filter P, longColumnCoeff X (s j) n*χ n)) = g χ := by
    simp only [mul_sum]
    rw [sum_comm,Finset.sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases h : P n
    · simp only [h,ite_true,c,longResidueCoeff,longColumnCoeff,mul_sum,sum_mul]
      exact sum_congr rfl fun j _ => by ring
    · simp [h,c]
  let col (j : Fin r) := oddSample (fun χ : Character N => -(∑ n ∈ A.filter P,
    longColumnCoeff X (s j) n*χ n))
  have hsample : (∑ j, z j • col j) = -oddSample g := by
    ext χ
    change (∑ j, z j • col j).ofLp χ = _
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    change (∑ j, z j*((Real.sqrt (2/(N.totient:ℝ)):ℂ)*
      (-(∑ n ∈ A.filter P, longColumnCoeff X (s j) n*χ.val n)))) =
        -((Real.sqrt (2/(N.totient:ℝ)):ℂ)*g χ.val)
    rw [←hpoly,mul_sum,←sum_neg_distrib]
    exact sum_congr rfl fun _ _ => by ring
  change ‖∑ j, z j • col j‖^2 = _
  rw [hsample,norm_neg,oddSample_norm_sq]
  simp only [←Complex.re_sum]
  rw [←LiLiuRemoteRiesz.odd_character_gram_residues N he hN A c c]
  change _ = ((2/(N.totient:ℂ))*∑ χ ∈ oddCharacters N, g χ*conj (g χ)).re
  simp only [Complex.mul_conj',←Complex.ofReal_pow,←Complex.ofReal_sum,←Complex.ofReal_natCast,
    ←Complex.ofReal_ofNat,←Complex.ofReal_div,←Complex.ofReal_mul,Complex.ofReal_re]

theorem large_prime_synthesis_energy {N r : ℕ} [NeZero N] (he : Even N) (hN : 4≤N)
    (H : ℕ) (D : ℝ) (hX : 1 < Real.exp (D*Real.log N))
    (s : Fin r → ℂ) (z : EuclideanSpace ℂ (Fin r)) :
    let X := Real.exp (D*Real.log N)
    ‖∑ j, z j • oddSample (largePrimeLongSample N D (s j))‖^2 =
      largePrimeFarOffDiagonal N H D s z + largePrimeFiniteDiagonal N X s z +
        largePrimeLowOffDiagonal N H X s z := by
  classical
  intro X
  let A := range (⌊X⌋₊+1)
  let a := longResidueCoeff X s z
  let c (n : ℕ) := if largePrimeAt N n then a n else 0
  let T (n m : ℕ) := (c n*conj (c m)*residueSign N n m).re
  have hc (n : ℕ) (hn : n ∉ range (⌊X⌋₊+1)) : c n = 0 := by
    have hh : ⌊X⌋₊ < n := by simpa using hn
    have hle : X ≤ (n:ℝ) := ((Nat.floor_lt (Real.exp_pos _).le).mp hh).le
    have hzero : smoothedPerronWeight X n = 0 := smoothedPerronWeight_eq_zero_of_le hX n hle
    simp [c,a,longResidueCoeff,hzero]
  have h₁ := residue_split_low_far (N:=N) H ⌊X⌋₊ c (by simp [c,largePrimeAt,Nat.not_prime_zero]) hc
  have h₂ := residue_split_diagonal hN H A c
  have hdiag : (∑ n ∈ A, if n.Coprime N then ‖c n‖^2 else 0) = largePrimeFiniteDiagonal N X s z := by
    apply sum_congr rfl
    intro n _
    by_cases h : largePrimeAt N n <;> by_cases h' : n.Coprime N <;> simp [c,a,h,h']
  have hfar : (∑ n ∈ A, ∑ m ∈ A, if n≠m ∧ (H*N < n ∨ H*N < m) then T n m else 0) =
      largePrimeFarOffDiagonal N H D s z := by
    apply sum_congr rfl
    intro n _
    apply sum_congr rfl
    intro m _
    by_cases hn : largePrimeAt N n <;> by_cases hm : largePrimeAt N m <;> simp [c,T,a,hn,hm,X]
  have hlow : 2*(∑ n ∈ Icc 1 (H*N), ∑ m ∈ lowPartners N H n, T n m) =
      largePrimeLowOffDiagonal N H X s z := by
    simp only [largePrimeLowOffDiagonal,maskedLowOffDiagonal,Complex.re_sum]
    congr 1
    apply sum_congr rfl
    intro n _
    apply sum_congr rfl
    intro m _
    by_cases hn : largePrimeAt N n <;> by_cases hm : largePrimeAt N m <;> simp [c,T,a,hn,hm]
  have heq : ‖∑ j, z j • oddSample (largePrimeLongSample N D (s j))‖^2 =
      ∑ n ∈ A, ∑ m ∈ A, T n m := filtered_synthesis he hN (largePrimeAt N) X s z
  change (∑ n ∈ A, ∑ m ∈ A, T n m) - _ = _ at h₁
  rw [←hdiag,←hfar,←hlow,heq]
  linarith only [h₁,h₂]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.large_prime_synthesis_energy
#print axioms LiLiuRemoteSelberg.prime_low_sub_large_eq_masked
