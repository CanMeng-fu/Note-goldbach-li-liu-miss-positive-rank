import RemotePrimeContrastRank
import RemoteMellinArithmeticMean

noncomputable section
open Finset
namespace LiLiuRemotePrefix

/-- A block of length 2h has at most 1+floor(2h/N) integer samples of
any residue. Translation by the block origin removes its height from the bound. -/
private theorem block_fiber_cap {N s h : ℕ} [NeZero N] (I : Finset ℕ) (A : ℕ) (v : ZMod N)
    (hI : ∀ i∈I, s ≤ i ∧ i < s+2*h ∧ ((A+i:ℕ):ZMod N)=v) : I.card≤2*h/N+1 := by
  have hi : Set.InjOn (fun i => i-s) I := by
    intro i hi j hj h
    have hi' := (hI i hi).1
    have hj' := (hI j hj).1
    change i-s=j-s at h
    omega
  rw [←card_image_of_injOn hi]
  apply LiLiuRemoteSelberg.progression_product_count (v-(A:ZMod N)-(s:ZMod N))
  intro j hj
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
  obtain ⟨hs,hu,hv⟩ := hI i hi
  refine ⟨by omega,?_⟩
  rw [Nat.cast_sub hs,←hv,Nat.cast_add]
  abel

/-- Exact trace obstruction for the genuine-prime tent Gram matrix,
including all coincident and distinct primes and the odd projection. -/
theorem prime_tent_trace_upper {N A h n M : ℕ} [NeZero N] (hh : 0<h) (hend : A+n*(2*h)≤M) :
    (∑ a : Fin n,∑ v : ZMod N,(primeContrastRow N A h n a v)^2) ≤
      ((2*h/N+1:ℕ):ℝ)*((h:ℝ)^2*Real.log M*(Real.log 4*M)) := by
  classical
  let l := n*(2*h)
  let H : ℝ := (2*h/N+1:ℕ)
  have hH : 0≤H := Nat.cast_nonneg _
  have row (a : Fin n) : (∑ v : ZMod N,(primeContrastRow N A h n a v)^2) ≤
      H*∑ i∈range l,if (A+i).Prime then (tentWeight h n a i*Real.log (A+i:ℕ))^2 else 0 := by
    let S := (range l).filter (fun i => (A+i).Coprime N ∧ (A+i).Prime ∧ tentWeight h n a i≠0)
    let F (i : ℕ) := ((A+i:ℕ):ZMod N)
    let u (i : ℕ) := tentWeight h n a i*Real.log (A+i:ℕ)
    let U (v : ZMod N) := ∑ i∈S.filter (fun i => F i=v),u i
    have heq (v : ZMod N) : U v=∑ i∈range l,if (A+i).Coprime N ∧ (A+i).Prime ∧ F i=v then u i else 0 := by
      simp only [U,S,sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases h : tentWeight h n a i=0
      · simp [u,h]
      · by_cases hc : (A+i).Coprime N <;> by_cases hp : (A+i).Prime <;>
          by_cases hv : F i=v <;> simp [h,hc,hp,hv]
    have hr (v : ZMod N) : primeContrastRow N A h n a v=(U v-U (-v))/2 := by
      rw [heq,heq]
      simp only [primeContrastRow,tentWeight,u,F,l,Nat.cast_add]
    have hneg : (∑ v : ZMod N,U (-v)^2)=∑ v,U v^2 := Equiv.sum_comp (Equiv.neg _) (fun v => U v^2)
    have hodd : (∑ v : ZMod N,(primeContrastRow N A h n a v)^2)≤∑ v,U v^2 := by
      calc
        _ ≤ ∑ v : ZMod N,(U v^2+U (-v)^2)/2 := by
          apply sum_le_sum
          intro v _
          rw [hr]
          nlinarith only [sq_nonneg (U v+U (-v))]
        _ = _ := by rw [←sum_div,sum_add_distrib,hneg]; ring
    have hcs (v : ZMod N) : U v^2≤H*∑ i∈S.filter (fun i => F i=v),u i^2 := by
      let I := S.filter (fun i => F i=v)
      have hcard : I.card≤2*h/N+1 := by
        apply block_fiber_cap (s:=a.val*(2*h)) I A v
        intro i hi
        obtain ⟨hS,hF⟩ := mem_filter.mp hi
        have htent := (tent_height_and_support hh a i).2.2 (mem_filter.mp hS).2.2.2
        exact ⟨htent.1.le,htent.2,hF⟩
      have hc := sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) u
      simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hc
      exact hc.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard : (I.card:ℝ)≤H)
        (sum_nonneg fun _ _ => sq_nonneg _))
    have htot := sum_le_sum (s:=univ) (fun v _ => hcs v)
    rw [←mul_sum,sum_fiberwise_of_maps_to (fun i (_ : i∈S) => (mem_univ (F i)))] at htot
    apply hodd.trans (htot.trans (mul_le_mul_of_nonneg_left _ hH))
    calc
      _ = ∑ i∈S,if (A+i).Prime then u i^2 else 0 :=
        sum_congr rfl (fun i hi => (ite_eq_left (mem_filter.mp hi).2.2.1).symm)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun i _ _ => by split_ifs <;> positivity)
  have ht := sum_le_sum (s:=univ) (fun a _ => row a)
  rw [←mul_sum] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left (prime_tent_diagonal_upper hh hend) hH)

/-- A floor on all coordinates in I forces their trace to exceed |I|δ.
Together with the support length this is an arithmetic restriction on the
window parameters needed by the positive-rank construction. -/
theorem prime_tent_floor_budget {N A h n M : ℕ} [NeZero N] (hh : 0<h) (hend : A+n*(2*h)≤M)
    (I : Finset (Fin n)) (δ : ℝ) (hgram : ∀ x : Fin n→ℝ,
      δ*(∑ a∈I,x a^2) ≤ ∑ v : ZMod N,(∑ a∈I,x a*primeContrastRow N A h n a v)^2) :
    (I.card:ℝ)*δ≤((2*h/N+1:ℕ):ℝ)*((h:ℝ)^2*Real.log M*(Real.log 4*M)) := by
  classical
  have hs (a : Fin n) (ha : a∈I) : δ≤∑ v : ZMod N,primeContrastRow N A h n a v^2 := by
    have h := hgram (fun b => if b=a then 1 else 0)
    simpa [ite_pow,ite_mul,ha] using h
  have hsel := sum_le_sum hs
  rw [sum_const,nsmul_eq_mul] at hsel
  have hall : (∑ a∈I,∑ v : ZMod N,primeContrastRow N A h n a v^2) ≤
      ∑ a : Fin n,∑ v : ZMod N,primeContrastRow N A h n a v^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ I)
      (fun a _ _ => sum_nonneg fun v _ => sq_nonneg (primeContrastRow N A h n a v))
  exact hsel.trans (hall.trans (prime_tent_trace_upper hh hend))

end LiLiuRemotePrefix
#print axioms LiLiuRemotePrefix.prime_tent_trace_upper
#print axioms LiLiuRemotePrefix.prime_tent_floor_budget
