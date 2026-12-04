import RemoteRieszResidues
import RemoteRieszCharacterGram

noncomputable section
open ConditionalGoldbach Finset LiLiuRemoteReflection
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

def unitResidueSign {N : ℕ} (a : (ZMod N)ˣ) (n : ℕ) : ℂ :=
  (if (a : ZMod N)=n then 1 else 0) - (if (a : ZMod N)=-(n:ZMod N) then 1 else 0)

def signedResidueRow (N : ℕ) (S : Finset ℕ) (b : ℕ → ℂ) (a : (ZMod N)ˣ) : ℂ :=
  ∑ n ∈ S, b n * unitResidueSign a n

private theorem no_class {N n : ℕ} (hn : ¬n.Coprime N) (a : (ZMod N)ˣ) :
    (a : ZMod N) ≠ n ∧ (a : ZMod N) ≠ -(n:ZMod N) := by
  have hnon := mt (ZMod.isUnit_iff_coprime n N).mp hn
  constructor
  · exact fun h => hnon (h ▸ a.isUnit)
  · intro h
    exact hnon ((IsUnit.neg_iff _).mp (h ▸ a.isUnit))

theorem unitResidueSign_unitOfCoprime {N p : ℕ} (hp : p.Coprime N) (n : ℕ) :
    unitResidueSign (ZMod.unitOfCoprime p hp) n = residueSign N p n := by
  by_cases hn : n.Coprime N
  · have hpn : (p*n).Coprime N := Nat.coprime_mul_iff_left.mpr ⟨hp,hn⟩
    rw [residueSign,ite_eq_left hpn]
    exact congrArg (fun x : ZMod N =>
      (if x=n then (1:ℂ) else 0) - (if x= -(n:ZMod N) then 1 else 0)) (ZMod.coe_unitOfCoprime p hp)
  · obtain ⟨h₁,h₂⟩ := no_class hn (ZMod.unitOfCoprime p hp)
    have hpn : ¬(p*n).Coprime N := fun h => hn (Nat.coprime_mul_iff_left.mp h).2
    simp only [unitResidueSign,residueSign,ite_eq_right hpn,ite_eq_right h₁,ite_eq_right h₂,sub_self]

theorem signed_residue_row_eq {N : ℕ} (S : Finset ℕ) (b : ℕ → ℂ) {p : ℕ} (hp : p.Coprime N) :
    signedResidueRow N S b (ZMod.unitOfCoprime p hp) = ∑ n ∈ S, b n * residueSign N p n := by
  simp only [signedResidueRow,unitResidueSign_unitOfCoprime]

private theorem sign_neg {N : ℕ} (a : (ZMod N)ˣ) (n : ℕ) :
    unitResidueSign (-a) n = -unitResidueSign a n := by
  simp only [unitResidueSign, Units.val_neg,neg_eq_iff_eq_neg,neg_neg]
  ring

private theorem conj_sign {N : ℕ} (a : (ZMod N)ˣ) (n : ℕ) :
    conj (unitResidueSign a n) = unitResidueSign a n := by
  unfold unitResidueSign
  split_ifs <;> simp

private theorem sign_product (N : ℕ) [NeZero N] (n m : ℕ) :
    (∑ a : (ZMod N)ˣ, unitResidueSign a n * unitResidueSign a m) = 2*residueSign N n m := by
  classical
  by_cases hn : n.Coprime N
  · let u := ZMod.unitOfCoprime n hn
    have hu : (u:ZMod N)=n := ZMod.coe_unitOfCoprime n hn
    have hi (a : (ZMod N)ˣ) : unitResidueSign a n =
        (if a=u then 1 else 0) - (if a= -u then 1 else 0) := by
      unfold unitResidueSign
      rw [←hu, ←Units.val_neg]
      simp only [Units.val_inj]
    simp_rw [hi, sub_mul, ite_mul, one_mul, zero_mul]
    rw [sum_sub_distrib]
    simp only [sum_ite_eq', mem_univ, ite_true,sign_neg]
    rw [← unitResidueSign_unitOfCoprime hn m]
    dsimp only [u]
    ring
  · have hz (a : (ZMod N)ˣ) : unitResidueSign a n = 0 := by
      obtain ⟨h₁,h₂⟩ := no_class hn a
      simp [unitResidueSign,h₁,h₂]
    simp [hz,residueSign,Nat.coprime_mul_iff_left,hn]

theorem signed_residue_rows_parseval (N : ℕ) [NeZero N] (he : Even N) (hN : 4 ≤ N)
    (S : Finset ℕ) (b : ℕ → ℂ) :
    (∑ a : (ZMod N)ˣ, ‖signedResidueRow N S b a‖^2) =
      2 * ‖oddSample (fun χ : Character N => ∑ n ∈ S, b n*χ n)‖^2 := by
  classical
  let R := signedResidueRow N S b
  let g := fun χ : Character N => ∑ n ∈ S, b n*χ n
  have expand (a : (ZMod N)ˣ) :
      R a * conj (R a) = ∑ n ∈ S, ∑ m ∈ S,
        (b n*conj (b m))*(unitResidueSign a n * unitResidueSign a m) := by
    simp only [R,signedResidueRow,map_sum,map_mul,conj_sign,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun n _ => sum_congr rfl fun m _ => by ring
  have heq : (∑ a, R a*conj (R a)) = 2*((2/(N.totient:ℂ))*∑ χ ∈ oddCharacters N, g χ*conj (g χ)) := by
    rw [LiLiuRemoteRiesz.odd_character_gram_residues N he hN S b b]
    simp_rw [expand]
    rw [sum_comm]
    simp_rw [sum_comm (s:=univ) (t:=S), ← mul_sum, sign_product]
    rw [mul_sum]
    exact sum_congr rfl fun n _ => by rw [mul_sum]; exact sum_congr rfl fun m _ => by ring
  change (∑ a, ‖R a‖^2) = 2 * ‖oddSample g‖^2
  rw [oddSample_norm_sq]
  apply Complex.ofReal_injective
  push_cast
  simpa only [Complex.mul_conj', Complex.ofReal_pow] using heq

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.signed_residue_rows_parseval
#print axioms LiLiuRemoteSelberg.signed_residue_row_eq
