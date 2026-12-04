import RemoteNonPrimeDiagonal
import RemotePrimeLowDifference

noncomputable section
open ConditionalGoldbach Finset Complex LiLiuRemoteReflection
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

def longColumnCoeff (X : ℝ) (s : ℂ) (n : ℕ) : ℂ :=
  (mangoldt n:ℂ)*smoothedPerronWeight X n*(n:ℂ)^(-(1/2+s))

def primeLongSample (N : ℕ) (D : ℝ) (s : ℂ) (χ : Character N) : ℂ :=
  let X := Real.exp (D*Real.log N)
  Neg.neg (∑ n ∈ (range (⌊X⌋₊+1)).filter Nat.Prime, longColumnCoeff X s n * χ n)

def primeFarOffDiagonal {r : ℕ} (N H : ℕ) (D : ℝ) (s : Fin r → ℂ)
    (z : EuclideanSpace ℂ (Fin r)) : ℝ :=
  let X := Real.exp (D*Real.log N)
  let A := range (⌊X⌋₊+1)
  let c := longResidueCoeff X s z
  ∑ n ∈ A, ∑ m ∈ A, if n.Prime ∧ m.Prime ∧ n ≠ m ∧ (H*N < n ∨ H*N < m) then
    (c n*conj (c m)*residueSign N n m).re else 0

theorem longColumnCoeff_norm_le {X : ℝ} (hX : 1<X) {s : ℂ} (hs : 0 ≤ s.re) (n : ℕ) :
    ‖longColumnCoeff X s n‖ ≤ lowAmplitude n := by
  by_cases h : n=0
  · simp [h,longColumnCoeff,lowAmplitude,mangoldt]
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
  have hw := smoothedPerronWeight_nonneg_le_one hX n
  have hpow : (n:ℝ)^(-(1/2+s).re) ≤ (Real.sqrt n)⁻¹ := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_neg hp.le]
    apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1≤n))
    simp
    linarith
  rw [longColumnCoeff,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,Real.norm_of_nonneg hw.1,
    Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero h),Complex.neg_re]
  exact (mul_le_mul (mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg hw.2)
    hpow (Real.rpow_nonneg hp.le _) ArithmeticFunction.vonMangoldt_nonneg).trans_eq (div_eq_mul_inv ..).symm

theorem long_sub_prime_oddSample (N : ℕ) [NeZero N] (D : ℝ) (s : ℂ) :
    let X := Real.exp (D*Real.log N)
    oddSample (N:=N) (longSample N D s) - oddSample (N:=N) (primeLongSample N D s) =
      -oddSample (N:=N) (fun χ : Character N => ∑ n ∈ (range (⌊X⌋₊+1)).filter (fun n => ¬ n.Prime),
        longColumnCoeff X s n*χ n) := by
  classical
  intro X
  let A := range (⌊X⌋₊+1)
  let k : ℂ := (Real.sqrt (2/(N.totient:ℝ)):ℂ)
  have hfull (χ : Character N) :
      smoothedDirichletPolynomial χ X (1/2+s) = ∑ n ∈ A, longColumnCoeff X s n*χ n := by
    apply sum_congr rfl
    intro n _
    unfold longColumnCoeff
    ring
  ext χ
  change k * (-smoothedDirichletPolynomial χ.val X (1/2+s)) -
    k * (-(∑ n ∈ A.filter Nat.Prime, longColumnCoeff X s n*χ.val n)) =
      -(k * ∑ n ∈ A.filter (fun n => ¬n.Prime), longColumnCoeff X s n*χ.val n)
  rw [hfull,←sum_filter_add_sum_filter_not A Nat.Prime]
  ring

private theorem prime_norm_residues {N r : ℕ} [NeZero N] (he : Even N) (hN : 4≤N)
    (D : ℝ) (s : Fin r → ℂ) (z : EuclideanSpace ℂ (Fin r)) :
    let X := Real.exp (D*Real.log N)
    let A := range (⌊X⌋₊+1)
    let c := fun n => if n.Prime then longResidueCoeff X s z n else 0
    ‖∑ j, z j • oddSample (primeLongSample N D (s j))‖^2 =
      ∑ n ∈ A, ∑ m ∈ A, (c n*conj (c m)*residueSign N n m).re := by
  classical
  intro X A c
  let g := fun χ : Character N => ∑ n ∈ A, c n*χ n
  have hpoly (χ : Character N) :
      (∑ j, z j * (∑ n ∈ A.filter Nat.Prime, longColumnCoeff X (s j) n*χ n)) = g χ := by
    simp only [mul_sum]
    rw [sum_comm,Finset.sum_filter]
    apply sum_congr rfl
    intro n _
    by_cases h : n.Prime
    · simp only [h,ite_true,c,longResidueCoeff,longColumnCoeff,mul_sum,sum_mul]
      exact sum_congr rfl fun j _ => by ring
    · simp [h,c]
  have hsample : (∑ j, z j • oddSample (primeLongSample N D (s j))) = -oddSample g := by
    ext χ
    change (∑ j, z j • oddSample (primeLongSample N D (s j))).ofLp χ = _
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    change (∑ j, z j*((Real.sqrt (2/(N.totient:ℝ)):ℂ) *
      (-(∑ n ∈ A.filter Nat.Prime, longColumnCoeff X (s j) n*χ.val n)))) =
      -((Real.sqrt (2/(N.totient:ℝ)):ℂ)*g χ.val)
    rw [←hpoly,mul_sum,←sum_neg_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [hsample,norm_neg,oddSample_norm_sq]
  simp only [←Complex.re_sum]
  rw [←LiLiuRemoteRiesz.odd_character_gram_residues N he hN A c c]
  change _ = ((2/(N.totient:ℂ))*∑ χ ∈ oddCharacters N, g χ*conj (g χ)).re
  simp only [Complex.mul_conj',←Complex.ofReal_pow,←Complex.ofReal_sum,
    ←Complex.ofReal_natCast,←Complex.ofReal_ofNat,←Complex.ofReal_div,←Complex.ofReal_mul,Complex.ofReal_re]

theorem prime_synthesis_energy {N r : ℕ} [NeZero N] (he : Even N) (hN : 4≤N)
    (H : ℕ) (D : ℝ) (hX : 1 < Real.exp (D*Real.log N))
    (s : Fin r → ℂ) (z : EuclideanSpace ℂ (Fin r)) :
    let X := Real.exp (D*Real.log N)
    ‖∑ j, z j • oddSample (primeLongSample N D (s j))‖^2 =
      primeFarOffDiagonal N H D s z + primeFiniteDiagonal N X s z +
        primeLowOffDiagonal N H X s z := by
  classical
  intro X
  let A := range (⌊X⌋₊+1)
  let a := longResidueCoeff X s z
  let c (n : ℕ) := if n.Prime then a n else 0
  let T (n m : ℕ) := (c n*conj (c m)*residueSign N n m).re
  have hc (n : ℕ) (hn : n ∉ range (⌊X⌋₊+1)) : c n = 0 := by
    have hh : ⌊X⌋₊ < n := by simpa using hn
    have hle : X ≤ (n:ℝ) := ((Nat.floor_lt (Real.exp_pos _).le).mp hh).le
    have hzero : smoothedPerronWeight X n = 0 := smoothedPerronWeight_eq_zero_of_le hX n hle
    simp [c,a,longResidueCoeff,hzero]
  have h₁ := residue_split_low_far (N:=N) H ⌊X⌋₊ c (by simp [c,Nat.not_prime_zero]) hc
  have h₂ := residue_split_diagonal hN H A c
  have hdiag : (∑ n ∈ A, if n.Coprime N then ‖c n‖^2 else 0) = primeFiniteDiagonal N X s z := by
    apply sum_congr rfl
    intro n _
    by_cases h : n.Prime <;> by_cases h' : n.Coprime N <;> simp [c,a,h,h']
  have hfar : (∑ n ∈ A, ∑ m ∈ A, if n≠m ∧ (H*N < n ∨ H*N < m) then T n m else 0) =
      primeFarOffDiagonal N H D s z := by
    apply sum_congr rfl
    intro n _
    apply sum_congr rfl
    intro m _
    by_cases hn : n.Prime <;> by_cases hm : m.Prime <;> simp [c,T,a,hn,hm,X]
  have hlow : 2*(∑ n ∈ Icc 1 (H*N), ∑ m ∈ lowPartners N H n, T n m) =
      primeLowOffDiagonal N H X s z := by
    simp only [primeLowOffDiagonal,Complex.re_sum]
    congr 1
    apply sum_congr rfl
    intro n _
    apply sum_congr rfl
    intro m _
    by_cases hn : n.Prime <;> by_cases hm : m.Prime <;> simp [c,T,a,hn,hm]
  have heq := prime_norm_residues he hN D s z
  change ‖_‖^2 = ∑ n ∈ A, ∑ m ∈ A, T n m at heq
  change (∑ n ∈ A, ∑ m ∈ A, T n m) - _ = _ at h₁
  rw [←hdiag,←hfar,←hlow,heq]
  linarith only [h₁,h₂]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.longColumnCoeff_norm_le
#print axioms LiLiuRemoteSelberg.long_sub_prime_oddSample
#print axioms LiLiuRemoteSelberg.prime_synthesis_energy
