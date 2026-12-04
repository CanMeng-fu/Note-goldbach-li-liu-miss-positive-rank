import RemoteMellinCharacterFactors

noncomputable section
open Finset ConditionalGoldbach
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

theorem residue_character_orthogonality {N : ℕ} [NeZero N] (χ ψ : Character N) :
    (∑ p : ZMod N,χ p*conj (ψ p))=(if χ=ψ then (N.totient:ℂ) else 0) := by
  have h (p : ZMod N) : χ p*conj (ψ p)=(χ*ψ⁻¹) p := by
    change χ p*star (ψ p)=_; rw [MulChar.star_apply',MulChar.mul_apply]
  simp only [h]
  by_cases he : χ=ψ
  · subst ψ; simp only [mul_inv_cancel,ite_true,MulChar.sum_one_eq_card_units,ZMod.card_units_eq_totient]
  · rw [ite_eq_right he]; exact MulChar.sum_eq_zero_of_ne_one (fun h => he (mul_inv_eq_one.mp h))

/-- The short prime is a single Fourier coordinate of the odd character
product. Summing over all residues gives the exact character second moment. -/
theorem mellin_residue_parseval {N : ℕ} [NeZero N] (S : Finset (Character N)) (f : Character N→ℂ) :
    (∑ p : ZMod N,‖∑ χ∈S,χ p*f χ‖^2)=(N.totient:ℝ)*∑ χ∈S,‖f χ‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_natCast]
  have hs (x : ℂ) : ((‖x‖^2:ℝ):ℂ)=x*conj x := by rw [Complex.mul_conj']; simp
  simp only [hs,map_sum,map_mul,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl fun χ hc => ?_
  rw [sum_comm]
  have hrow (ψ : Character N) : (∑ p : ZMod N,(ψ p*f ψ)*(conj (χ p)*conj (f χ)))=
      (if ψ=χ then (N.totient:ℂ) else 0)*(f ψ*conj (f χ)) := by
    rw [←residue_character_orthogonality,sum_mul]
    apply sum_congr rfl fun p _ => ?_; ring
  simp only [hrow,ite_mul,zero_mul,sum_ite_eq',ite_eq_left hc]

theorem odd_mellin_complete_energy {N : ℕ} [NeZero N] (R U V M : ℕ) (s : ℂ) :
    (∑ p : ZMod N,‖oddMellinCoefficient (N:=N) R U V M p.val s‖^2)=
      (4/(N.totient:ℝ))*∑ χ∈oddCharacters N,‖firstMellinFactor χ R U M s*secondMellinFactor χ V M s‖^2 := by
  let f (χ : Character N) := firstMellinFactor χ R U M s*secondMellinFactor χ V M s
  have hn : (0:ℝ)<N.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos _))
  have he (p : ZMod N) : ‖oddMellinCoefficient (N:=N) R U V M p.val s‖^2=
      (2/(N.totient:ℝ))^2*‖∑ χ∈oddCharacters N,χ p*f χ‖^2 := by
    simp only [oddMellinCoefficient,ZMod.natCast_zmod_val,norm_mul,mul_pow,f,mul_assoc,norm_div,
      Complex.norm_ofNat,Complex.norm_natCast]
  rw [sum_congr rfl (fun p _ => he p),←mul_sum,mellin_residue_parseval]
  change _=4/(N.totient:ℝ)*∑ χ∈oddCharacters N,‖f χ‖^2
  field_simp; ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.mellin_residue_parseval
#print axioms LiLiuRemoteSelberg.odd_mellin_complete_energy
