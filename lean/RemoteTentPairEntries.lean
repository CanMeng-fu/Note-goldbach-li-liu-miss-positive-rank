import RemotePrimeContrastRank
import Mathlib.Analysis.Matrix.PosDef

noncomputable section
open Finset Matrix
namespace LiLiuRemotePrefix

/-- Signed contribution of a pair of residues to the odd projection. -/
def tentPairSign {N : ℕ} (u v : ZMod N) : ℝ :=
  (if u=v then 1 else 0)-(if v= -u then 1 else 0)

/-- Each matrix entry is a signed sum of actual prime pairs. Equal primes
are included and the two residue indicators are subtracted before squaring. -/
theorem prime_tent_gram_entry {N A h n : ℕ} [NeZero N] (a b : Fin n) :
    let E : Matrix (ZMod N) (Fin n) ℝ := fun v c => primeContrastRow N A h n c v
    let s := range (n*(2*h))
    let F (i : ℕ) := ((A+i:ℕ):ZMod N)
    let u (c : Fin n) (i : ℕ) := if (A+i).Coprime N ∧ (A+i).Prime then
      tentWeight h n c i*Real.log (A+i:ℕ) else 0
    2*(Eᴴ*E) a b=∑ i∈s,∑ j∈s,u a i*u b j*tentPairSign (F i) (F j) := by
  classical
  intro E s F u
  have sumrow (v : ZMod N) : 2*primeContrastRow N A h n b v =
      ∑ j∈s,u b j*tentPairSign v (F j) := by
    let U (v : ZMod N) := ∑ j∈s,if F j=v then u b j else 0
    have row (v : ZMod N) : U v = ∑ j∈s,if (A+j).Coprime N ∧ (A+j).Prime ∧ F j=v
        then tentWeight h n b j*Real.log (A+j:ℕ) else 0 := by
      apply sum_congr rfl
      intro j _
      dsimp only [u]
      split_ifs <;> tauto
    have odd : primeContrastRow N A h n b v=(U v-U (-v))/2 := by
      rw [row,row]
      simp only [primeContrastRow,F,tentWeight,s,Nat.cast_add]
    rw [odd,show 2*((U v-U (-v))/2)=U v-U (-v) by ring]
    dsimp only [U]
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    unfold tentPairSign
    by_cases hv : F j=v
    · rw [ite_eq_left hv,ite_eq_left hv.symm]
      split_ifs <;> ring
    · rw [ite_eq_right hv,ite_eq_right (Ne.symm hv)]
      split_ifs <;> ring
  have hp := primeContrast_row_pairing (A:=A) (h:=h) a (primeContrastRow N A h n b) (primeContrastRow_odd b)
  have hg : (Eᴴ*E) a b=∑ v,primeContrastRow N A h n a v*primeContrastRow N A h n b v := by
    change (∑ v,star (E v a)*E v b)=_
    simp only [star_trivial,E]
  rw [hg,←hp]
  change 2*(∑ i∈s,tentWeight h n a i*primeShellWeight N A (primeContrastRow N A h n b) i)=_
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  by_cases hc : (A+i).Coprime N ∧ (A+i).Prime
  · simp only [primeShellWeight,ite_eq_left hc]
    calc
      _ = u a i*(2*primeContrastRow N A h n b (F i)) := by
        dsimp only [u,F]; rw [ite_eq_left hc]; push_cast; ring
      _ = _ := by rw [sumrow,mul_sum]; apply sum_congr rfl; intro _ _; ring
  · simp [primeShellWeight,u,hc]

/-- Both scalar moments are ordinary two-prime and four-prime sums, with
the two congruence signs retained even when residues coincide. -/
theorem prime_tent_pair_moments {N A h n : ℕ} [NeZero N] :
    let E : Matrix (ZMod N) (Fin n) ℝ := fun v c => primeContrastRow N A h n c v
    let G := Eᴴ*E
    let s := range (n*(2*h))
    let F (i : ℕ) := ((A+i:ℕ):ZMod N)
    let u (a : Fin n) (i : ℕ) := if (A+i).Coprime N ∧ (A+i).Prime then
      tentWeight h n a i*Real.log (A+i:ℕ) else 0
    let B (a b : Fin n) := ∑ i∈s,∑ j∈s,u a i*u b j*tentPairSign (F i) (F j)
    2*G.trace=∑ a,B a a ∧ 4*(∑ a,∑ b,G a b^2)=∑ a,∑ b,B a b^2 := by
  intro E G s F u B
  have he (a b : Fin n) : 2*G a b=B a b := prime_tent_gram_entry a b
  constructor
  · change 2*(∑ a,G a a)=_
    rw [mul_sum]
    exact sum_congr rfl (fun a _ => he a a)
  · rw [mul_sum]
    apply sum_congr rfl
    intro a _
    rw [mul_sum]
    apply sum_congr rfl
    intro b _
    rw [←he]
    ring

end LiLiuRemotePrefix
#print axioms LiLiuRemotePrefix.prime_tent_gram_entry
#print axioms LiLiuRemotePrefix.prime_tent_pair_moments
