import RemoteFactorMellin
import ConditionalGoldbach.Proofs.Characters

noncomputable section
open Finset ConditionalGoldbach ArithmeticFunction
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

def firstMellinFactor {N : ℕ} (χ : Character N) (R U M : ℕ) (s : ℂ) :=
  ∑ i∈Icc 1 M,if R < i ∧ i ≤ U then (truncatedMobius R i:ℂ)*conj (χ i)*((i:ℂ)^s)⁻¹ else 0

def secondMellinFactor {N : ℕ} (χ : Character N) (V M : ℕ) (s : ℂ) :=
  ∑ j∈Icc 1 M,if V < j then (vonMangoldt j:ℂ)*conj (χ j)*((j:ℂ)^s)⁻¹ else 0

def oddMellinCoefficient {N : ℕ} [NeZero N] (R U V M p : ℕ) (s : ℂ) :=
  (2/(N.totient:ℂ))*∑ χ∈oddCharacters N,χ p*firstMellinFactor χ R U M s*secondMellinFactor χ V M s

/-- On the contour the actual bounded Type II polynomial factors into a
Möbius polynomial and a Mangoldt polynomial with the same character and
the same complex exponent. No Fourier approximation is used here. -/
theorem bounded_dirichlet_odd_factors {N : ℕ} [NeZero N] (he : Even N) (hn : 4≤N)
    (R U V M p : ℕ) (s : ℂ) :
    factorDirichletSum ((Icc 1 M) ×ˢ (Icc 1 M)) (fun a =>
      residueSign N p (a.1*a.2)*(boundedPair R U V a.1 a.2:ℂ)) s=oddMellinCoefficient (N:=N) R U V M p s := by
  let S := Icc 1 M
  let d := (2/(N.totient:ℂ))
  let m (i : ℕ) := if R < i ∧ i ≤ U then (truncatedMobius R i:ℂ) else 0
  let l (j : ℕ) := if V < j then (vonMangoldt j:ℂ) else 0
  let t (n : ℕ) := ((n:ℂ)^s)⁻¹
  let a (χ : Character N) (i : ℕ) := m i*conj (χ i)*t i
  let b (χ : Character N) (j : ℕ) := l j*conj (χ j)*t j
  have h₁ (χ : Character N) : firstMellinFactor χ R U M s=∑ i∈S,a χ i := by
    apply sum_congr rfl fun i _ => ?_
    dsimp only [a,m,t]; split_ifs <;> simp
  have h₂ (χ : Character N) : secondMellinFactor χ V M s=∑ j∈S,b χ j := by
    apply sum_congr rfl fun j _ => ?_
    dsimp only [b,l,t]; split_ifs <;> simp
  have hpair (i j : ℕ) : (boundedPair R U V i j:ℂ)=m i*l j := by
    by_cases h1 : R < i <;> by_cases h2 : i ≤ U <;> by_cases h3 : V < j <;> simp [boundedPair,m,l,h1,h2,h3]
  have hsgn (i j : ℕ) : residueSign N p (i*j) = d*∑ χ∈oddCharacters N,χ p*(conj (χ i)*conj (χ j)) := by
    have h := lemma_3_1_odd_orthogonality N he hn p (i*j)
    change _=residueSign N p (i*j) at h
    simpa only [Nat.cast_mul,map_mul] using h.symm
  have hrow (i j : ℕ) : residueSign N p (i*j)*(boundedPair R U V i j:ℂ)*t i*t j=
      ∑ χ∈oddCharacters N,d*(χ p*a χ i*b χ j) := by
    rw [hsgn,hpair]; simp only [mul_sum,sum_mul]
    apply sum_congr rfl fun χ _ => ?_; dsimp only [a,b]; ring
  rw [factorDirichletSum,Finset.sum_product]
  change (∑ i∈S,∑ j∈S,residueSign N p (i*j)*(boundedPair R U V i j:ℂ)*t i*t j)=_
  simp_rw [hrow]
  conv_lhs =>
    enter [2,i]; rw [sum_comm]
  rw [sum_comm,oddMellinCoefficient,mul_sum]
  apply sum_congr rfl fun χ _ => ?_
  rw [h₁,h₂]
  simp only [mul_sum,sum_mul]
  exact sum_comm

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.bounded_dirichlet_odd_factors
