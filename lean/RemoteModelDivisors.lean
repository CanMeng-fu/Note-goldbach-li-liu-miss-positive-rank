import FuDilatedDiscrepancy
import SingularPrefixSquare
import ConditionalGoldbach.Proofs.DensityArithmetic

noncomputable section
open Finset ConditionalGoldbach
open GoldbachSpectral435.FiniteDiscrepancy
open Conjectures.Goldbach.ShiftPairSieve.Foundation
namespace LiLiuRemoteModel

def increment (N p : ℕ) : ℝ :=
  if 2 < p ∧ ¬p ∣ N then 1/((p:ℝ)-2) else 0

def coefficient (N q : ℕ) : ℝ :=
  if Squarefree q then ∏ p ∈ q.primeFactors, increment N p else 0

theorem coefficient_nonneg (N q : ℕ) : 0 ≤ coefficient N q := by
  unfold coefficient
  split_ifs
  · apply prod_nonneg
    intro p _
    unfold increment
    split_ifs with h
    · have hp : (2:ℝ) < p := by exact_mod_cast h.1
      positivity
    · exact le_rfl
  · exact le_rfl

/-- The exact coefficient of every multiple of N is a sum of nonnegative
weights over squarefree divisors of the shift, with bad primes removed. -/
theorem density_sum_divisors (N j : ℕ) (hj : 0 < j) :
    densityMultiplier N j = ∑ q ∈ j.divisors,coefficient N q := by
  classical
  have hfac : densityMultiplier N j=∏ p∈j.primeFactors,(1+increment N p) := by
    rw [densityMultiplier,prod_filter]
    apply prod_congr rfl
    intro p _
    unfold increment
    split_ifs with h
    · have hp : (2:ℝ) < p := by exact_mod_cast h.1
      unfold MathlibNt.SieveTheory.SingularSeries.liuCorrectionFactor
      field_simp
      ring
    · simp
  rw [hfac,prod_one_add]
  simp only [coefficient,←sum_filter,Nat.sum_divisors_filter_squarefree hj.ne',Nat.factors_eq]
  apply sum_congr rfl
  intro t ht
  have hsub : t⊆j.primeFactors := mem_powerset.mp ht
  rw [t.prod_val, show t.prod id=∏ p∈t,p from rfl,
    Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors (hsub hp))]

/-- A uniform first moment for the divisor weights, without any loss in log N.
The square of the standard pair-sieve singular factor majorizes q*a_N(q). -/
theorem coefficient_prefix (N Y : ℕ) :
    (∑ q∈Icc 1 Y,(q:ℝ)*coefficient N q) ≤ 4*(Y:ℝ) := by
  apply le_trans _ (LiLiuPositiveRank.singular_prefix_square_le_four Y)
  apply sum_le_sum
  intro q _
  change (q:ℝ)*coefficient N q ≤ (∏ p∈q.primeFactors.filter (2 < ·),(1+1/((p:ℝ)-2)))^2
  by_cases hq : Squarefree q
  · rw [coefficient,ite_eq_left hq]
    have hcast : (q:ℝ)=∏ p∈q.primeFactors,(p:ℝ) := by
      rw [←Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hq]
    rw [hcast,←prod_mul_distrib,prod_filter,←prod_pow]
    apply prod_le_prod₀
    · intro p _
      apply mul_nonneg (Nat.cast_nonneg _)
      unfold increment
      split_ifs with h
      · have : (2:ℝ)<p := by exact_mod_cast h.1
        positivity
      · exact le_rfl
    · intro p _
      unfold increment
      by_cases h : 2 < p ∧ ¬p ∣ N
      · rw [ite_eq_left h,ite_eq_left h.1]
        have hp : (2:ℝ) < p := by exact_mod_cast h.1
        field_simp
        nlinarith
      · rw [ite_eq_right h,mul_zero]
        exact sq_nonneg _
  · simp only [coefficient,ite_eq_right hq,mul_zero]
    exact sq_nonneg _

theorem flat_sum (M : ℕ) (g : ℕ→ℝ) :
    (∑ j∈range M,g (j+1))=∑ j∈Icc 1 M,g j := by
  induction M with
  | zero => simp
  | succ M ih => rw [sum_Icc_succ_top (by omega),sum_range_succ,ih]

/-- Finite reindexing of the actual continuous model. Its inner row is a
single positive-step lattice, which permits quadrature before taking absolute values. -/
theorem model_divisor_rows {N : ℕ} (hn : 0 < N) (d : ℕ) (f : ℝ→ℝ) :
    (continuousModel N d f).re =
      singularSeries N * ∑ q∈Icc 1 (2*d),coefficient N q *
        ∑ j∈(Icc 1 (2*d)).filter (fun j => q∣j),signedConvolution f ((j:ℝ)/d) := by
  classical
  let s := Icc 1 (2*d)
  let g (j : ℕ) := signedConvolution f ((j:ℝ)/d)
  have he (j : ℕ) (hj : j∈s) : j.divisors=s.filter (fun q => q∣j) := by
    ext q
    obtain ⟨hj0,hjM⟩ := mem_Icc.mp hj
    simp only [Nat.mem_divisors,s,mem_filter,mem_Icc]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hj0,(Nat.le_of_dvd hj0 h.1).trans hjM⟩,h.1⟩,
      fun h => ⟨h.2,by omega⟩⟩
  have hc (j : ℕ) (hj : j∈s) : singularSeries (j*N) * g j =
      singularSeries N * ∑ q∈s,if q∣j then coefficient N q*g j else 0 := by
    rw [singularSeries_mul_factorization N j hn (mem_Icc.mp hj).1,density_sum_divisors _ _ (mem_Icc.mp hj).1,
      he j hj,←sum_filter,mul_assoc,sum_mul]
  rw [continuousModel,Complex.re_sum]
  simp only [←Complex.ofReal_mul,Complex.ofReal_re]
  change (∑ j∈range (2*d),(fun i : ℕ => singularSeries (i*N)*g i) (j+1))=_
  rw [flat_sum (2*d) (fun i : ℕ => singularSeries (i*N)*g i)]
  calc
    _ = singularSeries N * ∑ j∈s,∑ q∈s,if q∣j then coefficient N q*g j else 0 := by
      rw [mul_sum]; exact sum_congr rfl hc
    _ = _ := by
      rw [sum_comm (s:=s) (t:=s)]
      congr 1
      apply sum_congr rfl
      intro q _
      rw [←sum_filter,mul_sum]

end LiLiuRemoteModel
#print axioms LiLiuRemoteModel.density_sum_divisors
#print axioms LiLiuRemoteModel.coefficient_prefix
#print axioms LiLiuRemoteModel.model_divisor_rows
