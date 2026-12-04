import RemoteBoundedFactorForm
import RemoteCompleteFactorRow

noncomputable section
open Finset ArithmeticFunction
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)

namespace LiLiuRemoteSelberg

theorem sum_factor_rectangle (M : ℕ) (f : ℕ→ℕ→ℕ→ℂ) :
    (∑ n∈Icc 1 M,∑ t∈n.divisorsAntidiagonal, f n t.1 t.2)=
      ∑ i∈Icc 1 M,∑ j∈Icc 1 M,(if i*j≤M then f (i*j) i j else 0) := by
  classical
  let S := Icc 1 M
  let P := S ×ˢ S
  have hset (n : ℕ) (hn : n∈S) : n.divisorsAntidiagonal=P.filter (fun t => t.1*t.2=n) := by
    obtain ⟨hn0,hnM⟩ := mem_Icc.mp hn
    ext t
    rw [Nat.mem_divisorsAntidiagonal,mem_filter,mem_product]
    constructor
    · rintro ⟨het,_⟩
      have hi : 0<t.1 := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at het; omega
      have hj : 0<t.2 := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at het; omega
      exact ⟨⟨mem_Icc.mpr ⟨hi,((le_mul_of_one_le_right (Nat.zero_le _) hj).trans_eq het).trans hnM⟩,
        mem_Icc.mpr ⟨hj,((le_mul_of_one_le_left (Nat.zero_le _) hi).trans_eq het).trans hnM⟩⟩,het⟩
    · exact fun h => ⟨h.2,by omega⟩
  have hrow (n : ℕ) (hn : n∈S) : (∑ t∈n.divisorsAntidiagonal,f n t.1 t.2)=
      ∑ t∈P,(if t.1*t.2=n then f n t.1 t.2 else 0) := by rw [hset n hn,sum_filter]
  rw [sum_congr rfl hrow,sum_comm]
  change _=∑ i∈S,∑ j∈S,_
  conv_rhs => rw [←sum_product']
  apply sum_congr rfl fun t ht => ?_
  have hi := (mem_Icc.mp (mem_product.mp ht).1).1
  have hj := (mem_Icc.mp (mem_product.mp ht).2).1
  have hp := Nat.mul_pos hi hj
  simp [S,mem_Icc,show 1≤t.1*t.2 from hp]

def boundedPair (R U V i j : ℕ) : ℝ :=
  if R < i ∧ i ≤ U ∧ V < j then truncatedMobius R i*vonMangoldt j else 0

def boundedFactorNumerator (R U V n : ℕ) := ∑ t∈n.divisorsAntidiagonal,boundedPair R U V t.1 t.2

theorem bounded_factor_numerator (R U V n : ℕ) :
    boundedFactorColumn R U V n=boundedFactorNumerator R U V n/Real.log n := by
  rw [boundedFactorNumerator,Nat.sum_divisorsAntidiagonal' (f:=boundedPair R U V),sum_div]
  simp only [boundedFactorColumn,sum_filter]
  apply sum_congr rfl fun j hj => ?_
  have hd := (Nat.mem_divisors.mp hj).1
  by_cases h₁ : R<n/j <;> by_cases h₂ : n/j≤U <;> by_cases h₃ : V<j <;>
    simp [boundedPair,vaughanColumn,hd,h₁,h₂,h₃]

theorem bounded_factor_rectangular_sum {N M p R U V : ℕ} (hn : 4≤N) (hp : 0<p) (hs : 2*p<N)
    (hcop : p.Coprime N) (w : ℕ→ℂ) (hcut : ∀ j∈Icc 1 (M+1), M<j*N+p → w j=0) :
    (∑ j∈Icc 1 (M+1),w j*((boundedFactorColumn R U V (j*N+p)-boundedFactorColumn R U V (j*N-p):ℝ):ℂ))=
      ∑ i∈Icc 1 M,∑ j∈Icc 1 M,(if i*j≤M then
        factorRowAmplitude N M p w (i*j)*(residueSign N p (i*j)*(boundedPair R U V i j:ℂ)) else 0) := by
  let amp := factorRowAmplitude N M p w
  let g (n : ℕ) := amp n*(boundedFactorNumerator R U V n:ℂ)
  have hu := short_shift_reindex (M:=M) hn hp hs hcop g (fun n hi => by
    have hh : ¬(n∈Icc 1 M ∧ n≠p) := fun h => hi h.1
    simp only [g,amp,factorRowAmplitude,ite_eq_right hh,zero_mul])
  have hend (j : ℕ) (hj : j∈Icc 1 (M+1)) (q : ℕ) (hq : q=j*N+p ∨ q=j*N-p) :
      g q=w j*(boundedFactorColumn R U V q:ℂ) := by
    have hj' := (mem_Icc.mp hj).1
    have hbase := le_mul_of_one_le_left (Nat.zero_le N) hj'
    have hqpos : 0<q := by rcases hq with h|h <;> omega
    have hqp : q≠p := by rcases hq with h|h <;> omega
    have hlabel : nearestShift N q=j := by rcases hq with rfl|rfl <;> first | exact (nearest_shift_endpoints hs hj').1 | exact (nearest_shift_endpoints hs hj').2
    by_cases hi : q∈Icc 1 M
    · simp only [g,amp,factorRowAmplitude,ite_eq_left (And.intro hi hqp),hlabel,bounded_factor_numerator,Complex.ofReal_div]; ring
    · have hhigh : M<q := by simp [mem_Icc,hqpos] at hi; omega
      have hw := hcut j hj (by rcases hq with h|h <;> omega)
      have hh : ¬(q∈Icc 1 M ∧ q≠p) := fun h => hi h.1
      simp only [g,amp,factorRowAmplitude,ite_eq_right hh,hw,zero_mul]
  have lhs : (∑ j∈Icc 1 (M+1),w j*((boundedFactorColumn R U V (j*N+p)-boundedFactorColumn R U V (j*N-p):ℝ):ℂ)) =
      ∑ j∈Icc 1 (M+1),(g (j*N+p)-g (j*N-p)) := by
    apply sum_congr rfl fun j hj => ?_
    rw [hend j hj _ (Or.inl rfl),hend j hj _ (Or.inr rfl),Complex.ofReal_sub]; ring
  rw [lhs,←hu,←sum_factor_rectangle M (fun n i j => amp n*(residueSign N p n*(boundedPair R U V i j:ℂ)))]
  apply sum_congr rfl fun n _ => ?_
  by_cases he : n=p
  · simp [he,amp,factorRowAmplitude]
  · simp only [he,ne_eq,not_false_eq_true,ite_true,g,boundedFactorNumerator,Complex.ofReal_sum,mul_sum]
    apply sum_congr rfl fun t _ => ?_; ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.sum_factor_rectangle
#print axioms LiLiuRemoteSelberg.bounded_factor_rectangular_sum
