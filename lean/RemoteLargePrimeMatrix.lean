import RemoteLargePrimeEnergy
import RemotePrimeRatioExpansion

noncomputable section
open ConditionalGoldbach Finset Complex
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

def largePrimeVertices (N M : ℕ) : Finset ℕ :=
  (Icc 1 M).filter (fun p => largePrimeAt N p ∧ p.Coprime N)

def edgeEntry (N M : ℕ) (X : ℝ) (s v : ℂ) (p q : ↥(largePrimeVertices N M)) : ℂ :=
  if p ≠ q then ratioEntryCoeff N X s v (p.val,q.val) else 0

private theorem vertex_positive {N M : ℕ} (p : ↥(largePrimeVertices N M)) : 0 < p.val :=
  (mem_Icc.mp (mem_filter.mp p.property).1).1

private theorem column_shift (X : ℝ) (s : ℂ) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    longColumnCoeff X (s+(t:ℂ)*I) n = longColumnCoeff X s n * heightPhase (-Real.log n) t := by
  have hnc : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [longColumnCoeff,heightPhase,Complex.cpow_def_of_ne_zero hnc,←Complex.natCast_log,
    Complex.ofReal_neg,mul_assoc,←Complex.exp_add]
  congr 3
  ring

theorem edgeEntry_height_shift (N M : ℕ) (X : ℝ) (s v : ℂ)
    (p q : ↥(largePrimeVertices N M)) (t : ℝ) :
    edgeEntry N M X (s+(t:ℂ)*I) (v+(t:ℂ)*I) p q =
      edgeEntry N M X s v p q * heightPhase (Real.log q.val-Real.log p.val) t := by
  by_cases hpq : p=q
  · simp [edgeEntry,hpq]
  simp only [edgeEntry,ite_eq_left hpq,ratioEntryCoeff]
  have hphase : heightPhase (-Real.log p.val) t * conj (heightPhase (-Real.log q.val) t) =
      heightPhase (Real.log q.val-Real.log p.val) t := by
    simp only [heightPhase,←Complex.exp_conj,map_mul,map_neg,Complex.conj_ofReal,Complex.conj_I,
      ←Complex.exp_add,Complex.ofReal_neg,Complex.ofReal_sub]
    congr 1
    ring
  rw [column_shift X s t (vertex_positive p),column_shift X v t (vertex_positive q),map_mul,←hphase]
  ring

theorem edgeEntry_two_heights (N M : ℕ) (X σ t v : ℝ) (p q : ↥(largePrimeVertices N M)) :
    edgeEntry N M X (line σ t) (line σ v) p q =
      edgeEntry N M X (σ:ℂ) (σ:ℂ) p q *
        heightPhase (-Real.log p.val) t * conj (heightPhase (-Real.log q.val) v) := by
  by_cases hpq : p=q
  · simp [edgeEntry,hpq]
  simp only [edgeEntry,ite_eq_left hpq,ratioEntryCoeff,line,
    column_shift X (σ:ℂ) t (vertex_positive p),column_shift X (σ:ℂ) v (vertex_positive q),map_mul]
  ring

private theorem vertex_range (N M : ℕ) : largePrimeVertices N M =
    (range (M+1)).filter (fun n => largePrimeAt N n ∧ n.Coprime N) := by
  ext n
  simp only [largePrimeVertices,mem_filter,mem_Icc,mem_range]
  constructor
  · rintro ⟨⟨_,hn⟩,h⟩
    exact ⟨by omega,h⟩
  · rintro ⟨hn,h,c⟩
    exact ⟨⟨h.1.one_le,by omega⟩,h,c⟩

private theorem vertex_sum (N M : ℕ) (c : ℕ → ℂ) :
    (∑ n ∈ range (M+1), ∑ m ∈ range (M+1),
      if largePrimeAt N n ∧ largePrimeAt N m ∧ n ≠ m ∧ (0 < n ∨ 0 < m) then
        (c n*conj (c m)*residueSign N n m).re else 0) =
     (∑ p : ↥(largePrimeVertices N M), ∑ q : ↥(largePrimeVertices N M),
       if p ≠ q then c p.val*conj (c q.val)*residueSign N p.val q.val else 0).re := by
  classical
  let V := largePrimeVertices N M
  let F (n m : ℕ) : ℂ := if n ≠ m then c n*conj (c m)*residueSign N n m else 0
  have hsub : (∑ p : ↥V, ∑ q : ↥V, F p.val q.val) = ∑ n ∈ V, ∑ m ∈ V, F n m := by
    calc
      _ = ∑ p : ↥V, ∑ m ∈ V, F p.val m := sum_congr rfl fun p _ => sum_coe_sort V (F p.val)
      _ = _ := sum_coe_sort V (fun n => ∑ m ∈ V, F n m)
  have hsub' : (∑ p : ↥V, ∑ q : ↥V, if p≠q then c p.val*conj (c q.val)*residueSign N p.val q.val else 0) =
      ∑ n ∈ V, ∑ m ∈ V, F n m := by simpa only [F,ne_eq,Subtype.val_inj] using hsub
  rw [hsub']
  simp only [V,vertex_range,sum_filter,Complex.re_sum]
  apply sum_congr rfl
  intro n _
  by_cases hn : largePrimeAt N n
  · by_cases hnc : n.Coprime N
    · simp only [hn,true_and,ite_eq_left hnc,Complex.re_sum]
      apply sum_congr rfl
      intro m _
      by_cases hm : largePrimeAt N m <;> by_cases hmc : m.Coprime N <;>
        simp [hm,hmc,F,hn.1.pos,residueSign,Nat.coprime_mul_iff_left,apply_ite Complex.re]
    · simp [hn,hnc,residueSign,Nat.coprime_mul_iff_left]
  · simp [hn]

private theorem synthesis_col {r : ℕ} (X : ℝ) (s : Fin r → ℂ)
    (z : EuclideanSpace ℂ (Fin r)) (n : ℕ) :
    longResidueCoeff X s z n = ∑ i, z i*longColumnCoeff X (s i) n := by
  simp only [longResidueCoeff,longColumnCoeff,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem large_prime_far_edge_expansion {r : ℕ} (N : ℕ) (D : ℝ)
    (s : Fin r → ℂ) (z : EuclideanSpace ℂ (Fin r)) :
    let X := Real.exp (D*Real.log N)
    let M := ⌊X⌋₊
    largePrimeFarOffDiagonal N 0 D s z =
      (∑ i, ∑ j, z i*conj (z j)*(∑ p : ↥(largePrimeVertices N M),
        ∑ q : ↥(largePrimeVertices N M), edgeEntry N M X (s i) (s j) p q)).re := by
  classical
  intro X M
  let V := largePrimeVertices N M
  let c := longResidueCoeff X s z
  have hv := vertex_sum N M c
  simp only [largePrimeFarOffDiagonal,zero_mul]
  rw [hv]
  apply congrArg Complex.re
  let F (i j : Fin r) (p q : ↥V) := z i*conj (z j)*edgeEntry N M X (s i) (s j) p q
  calc
    _ = ∑ p : ↥V, ∑ q : ↥V, ∑ i, ∑ j, F i j p q := by
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro q _
      by_cases h : p=q
      · simp [F,edgeEntry,h]
      simp only [F,edgeEntry,ite_eq_left h,ratioEntryCoeff,c,synthesis_col,map_sum,map_mul]
      rw [sum_mul,sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_sum,sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ = ∑ p : ↥V, ∑ i, ∑ j, ∑ q : ↥V, F i j p q := by
      apply sum_congr rfl
      intro p _
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ i, ∑ j, ∑ p : ↥V, ∑ q : ↥V, F i j p q := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = _ := by simp only [F,mul_sum]; rfl

theorem large_prime_far_eq_all_sub_low {N r : ℕ} [NeZero N] (he : Even N) (hN : 4≤N)
    (H : ℕ) (D : ℝ) (hX : 1 < Real.exp (D*Real.log N))
    (s : Fin r → ℂ) (z : EuclideanSpace ℂ (Fin r)) :
    let X := Real.exp (D*Real.log N)
    largePrimeFarOffDiagonal N H D s z =
      largePrimeFarOffDiagonal N 0 D s z - largePrimeLowOffDiagonal N H X s z := by
  intro X
  have h₁ := large_prime_synthesis_energy he hN H D hX s z
  have h₂ := large_prime_synthesis_energy he hN 0 D hX s z
  have hz : largePrimeLowOffDiagonal N 0 X s z = 0 := by
    simp [largePrimeLowOffDiagonal,maskedLowOffDiagonal]
  change _ = largePrimeFarOffDiagonal N H D s z + largePrimeFiniteDiagonal N X s z +
      largePrimeLowOffDiagonal N H X s z at h₁
  change _ = largePrimeFarOffDiagonal N 0 D s z + largePrimeFiniteDiagonal N X s z +
      largePrimeLowOffDiagonal N 0 X s z at h₂
  rw [hz] at h₂
  linarith only [h₁,h₂]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.large_prime_far_edge_expansion
#print axioms LiLiuRemoteSelberg.large_prime_far_eq_all_sub_low
#print axioms LiLiuRemoteSelberg.edgeEntry_height_shift
#print axioms LiLiuRemoteSelberg.edgeEntry_two_heights
