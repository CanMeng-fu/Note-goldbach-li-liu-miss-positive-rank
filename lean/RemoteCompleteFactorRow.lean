import RemoteShortShiftReindex
import RemoteVaughanFactors
import RemoteOddFactorTable

noncomputable section
open Finset ArithmeticFunction
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)

namespace LiLiuRemoteSelberg

def nearestShift (N n : ℕ) := (n+N/2)/N

theorem nearest_shift_endpoints {N p j : ℕ} (hs : 2*p<N) (hj : 1≤j) :
    nearestShift N (j*N+p)=j ∧ nearestShift N (j*N-p)=j := by
  have hn : 0<N := by omega
  have hbase := le_mul_of_one_le_left (Nat.zero_le N) hj
  have hp : p≤N/2 := by omega
  have hlo : p+N/2<N := by omega
  have hhi : N/2-p<N := by omega
  unfold nearestShift
  constructor
  · rw [Nat.add_assoc,Nat.mul_comm j N,Nat.mul_add_div hn,Nat.div_eq_of_lt hlo,Nat.add_zero]
  · rw [show j*N-p+N/2=j*N+(N/2-p) by omega,Nat.mul_comm j N,Nat.mul_add_div hn,Nat.div_eq_of_lt hhi,Nat.add_zero]

def factorRowAmplitude (N M p : ℕ) (w : ℕ→ℂ) (n : ℕ) : ℂ :=
  if n∈Icc 1 M ∧ n≠p then w (nearestShift N n)/(Real.log n:ℂ) else 0

def factorResidueTable {N : ℕ} (M R : ℕ) (amp : ℕ→ℂ) (x y : ZMod N) : ℂ :=
  ∑ n∈Icc 1 M,∑ t∈n.divisorsAntidiagonal,
    if R<t.1 ∧ R<t.2 ∧ (t.1:ZMod N)=x ∧ (t.2:ZMod N)=y then
      amp n*(truncatedMobius R t.1:ℂ)*(vonMangoldt t.2:ℂ) else 0

private theorem unit_row_sign {N p n : ℕ} (hp : p.Coprime N) :
    residueSign N p n=oddFactorSign (p:ZMod N) 1 n := by
  have hu := (ZMod.isUnit_iff_coprime p N).mpr hp
  by_cases hc : n.Coprime N
  · simp [residueSign,oddFactorSign,Nat.coprime_mul_iff_left,hp,hc]
  · have h₁ : (p:ZMod N)≠n := fun he => hc ((ZMod.isUnit_iff_coprime n N).mp (he ▸ hu))
    have h₂ : (p:ZMod N)≠ -(n:ZMod N) := fun he => hc ((ZMod.isUnit_iff_coprime n N).mp
      (by have h : IsUnit (-(n:ZMod N)) := he ▸ hu; simpa using h.neg))
    simp [residueSign,oddFactorSign,Nat.coprime_mul_iff_left,hp,hc,h₁,h₂]

private theorem factor_table_fold {N p : ℕ} [NeZero N] (hp : p.Coprime N) (M : ℕ) {R : ℕ}
    (hr : 1≤R) (amp : ℕ→ℂ) :
    (∑ n∈Icc 1 M,residueSign N p n*(amp n*(highVaughan R n:ℂ)))=
      oddFactorSum (p:ZMod N) (factorResidueTable M R amp) := by
  classical
  let prod (t : ℕ×ℕ) (n : ℕ) := amp n*(truncatedMobius R t.1:ℂ)*(vonMangoldt t.2:ℂ)
  let s := oddFactorSign (p:ZMod N)
  let T (n : ℕ) (t : ℕ×ℕ) (x y : ZMod N) :=
    if R<t.1 ∧ R<t.2 ∧ (t.1:ZMod N)=x ∧ (t.2:ZMod N)=y then prod t n else 0
  have select (n : ℕ) (t : ℕ×ℕ) :
      (∑ x : ZMod N,∑ y : ZMod N,s x y*T n t x y)=
        if R<t.1 ∧ R<t.2 then s t.1 t.2*prod t n else 0 := by
    by_cases h : R<t.1 ∧ R<t.2
    · have row (x : ZMod N) : (∑ y : ZMod N,s x y*T n t x y)=
          (if (t.1:ZMod N)=x then s x t.2*prod t n else 0) := by
        by_cases he : (t.1:ZMod N)=x
        · simp [T,h.1,h.2,he,mul_ite]
        · simp [T,h.1,h.2,he]
      simp [row,h]
    · simp [T,show ∀ x y : ZMod N,¬(R<t.1 ∧ R<t.2 ∧ (t.1:ZMod N)=x ∧ (t.2:ZMod N)=y) from
          fun x y hv => h ⟨hv.1,hv.2.1⟩,h]
  change _=∑ x : ZMod N,∑ y : ZMod N,s x y*(∑ n∈Icc 1 M,∑ t∈n.divisorsAntidiagonal,T n t x y)
  simp only [mul_sum]
  conv_rhs =>
    enter [2,x]; rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl fun n hn => ?_
  conv_rhs =>
    enter [2,x]; rw [sum_comm]
  rw [sum_comm]
  simp only [select,high_vaughan_factorization hr,Complex.ofReal_sum,mul_sum]
  apply sum_congr rfl fun t ht => ?_
  obtain ⟨hprod,_⟩ := Nat.mem_divisorsAntidiagonal.mp ht
  have hsign : residueSign N p n=s t.1 t.2 := by
    rw [unit_row_sign hp,←hprod,Nat.cast_mul]; simp [s,oddFactorSign]
  by_cases h : R<t.1 ∧ R<t.2
  · simp only [ite_eq_left h,hsign,prod,Complex.ofReal_mul]; ring
  · simp only [ite_eq_right h,Complex.ofReal_zero,mul_zero]

/-- The actual reflected Type II row depends only on the part of its factor
residue table which changes sign in each of the two factors. -/
theorem bilinear_row_odd_projection {N M R p : ℕ} [NeZero N] (hn : 4≤N) (hp : 0<p) (hs : 2*p<N)
    (hcop : p.Coprime N) (hr : 1≤R) (w : ℕ→ℂ)
    (hcut : ∀ j∈Icc 1 (M+1), M<j*N+p → w j=0) :
    (∑ j∈Icc 1 (M+1),w j*((highVaughan R (j*N+p)/Real.log (j*N+p:ℕ)-
        highVaughan R (j*N-p)/Real.log (j*N-p:ℕ):ℝ):ℂ))=
      oddFactorSum (p:ZMod N) (oddFactorProjection (factorResidueTable M R (factorRowAmplitude N M p w))) := by
  let amp := factorRowAmplitude N M p w
  let g (n : ℕ) := amp n*(highVaughan R n:ℂ)
  have hu := short_shift_reindex (M:=M) hn hp hs hcop g (fun n hi => by
    have hh : ¬(n∈Icc 1 M ∧ n≠p) := fun h => hi h.1
    simp only [g,amp,factorRowAmplitude,ite_eq_right hh,zero_mul])
  have hend (j : ℕ) (hj : j∈Icc 1 (M+1)) (q : ℕ) (hq : q=j*N+p ∨ q=j*N-p) :
      g q=w j*((highVaughan R q/Real.log q:ℝ):ℂ) := by
    have hj' := (mem_Icc.mp hj).1
    have hbase := le_mul_of_one_le_left (Nat.zero_le N) hj'
    have hqpos : 0<q := by rcases hq with h|h <;> omega
    have hqp : q≠p := by rcases hq with h|h <;> omega
    have hlabel : nearestShift N q=j := by rcases hq with rfl|rfl <;> first | exact (nearest_shift_endpoints hs hj').1 | exact (nearest_shift_endpoints hs hj').2
    by_cases hi : q∈Icc 1 M
    · simp only [g,amp,factorRowAmplitude,ite_eq_left (And.intro hi hqp),hlabel,Complex.ofReal_div]; ring
    · have hhigh : M<q := by simp [mem_Icc,hqpos] at hi; omega
      have hw := hcut j hj (by rcases hq with h|h <;> omega)
      have hh : ¬(q∈Icc 1 M ∧ q≠p) := fun h => hi h.1
      simp only [g,amp,factorRowAmplitude,ite_eq_right hh,hw,zero_mul]
  have hs' : (∑ n∈Icc 1 M,if n≠p then residueSign N p n*g n else 0)=
      ∑ n∈Icc 1 M,residueSign N p n*(amp n*(highVaughan R n:ℂ)) := by
    apply sum_congr rfl fun n _ => ?_
    by_cases he : n=p <;> simp [he,g,amp,factorRowAmplitude]
  rw [hs',factor_table_fold hcop M hr amp] at hu
  rw [←odd_factor_projection_exact,hu]
  apply sum_congr rfl fun j hj => ?_
  rw [hend j hj _ (Or.inl rfl),hend j hj _ (Or.inr rfl),Complex.ofReal_sub]; ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.nearest_shift_endpoints
#print axioms LiLiuRemoteSelberg.bilinear_row_odd_projection
