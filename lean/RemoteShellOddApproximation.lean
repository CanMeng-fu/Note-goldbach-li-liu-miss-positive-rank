import RemoteShellPrimeRow
import RemoteSignedResidueRows

noncomputable section
open Finset ConditionalGoldbach LiLiuRemoteReflection

namespace LiLiuRemoteSelberg

/-- Replace every selected long prime row by its value at the left end of
its conductor interval. The error is in the normalized odd-character norm,
uniformly over all subsets, with no prime-distribution assumption. -/
theorem shell_odd_sample_error {N J M r : ℕ} [NeZero N] (he : Even N) (hN : 4≤N) (hJ : 0<J)
    {X σ T B : ℝ} (hX : 1≤Real.log X) (hσ : 0≤σ) (hσ' : σ≤1) (hT : 0≤T) (hB : 1≤B)
    (t : Fin r → ℝ) (ht : ∀ i,|t i|≤T) (z : EuclideanSpace ℂ (Fin r)) (S : Finset ℕ)
    (hS : ∀ p∈S, p.Prime ∧ J≤p/N ∧ p≤M ∧ Real.log p≤B) :
    let f := longResidueCoeff X (fun i => line σ (t i)) z
    let g (p : ℕ) := smoothPrimeRow X σ t z ((p/N)*N)
    ‖oddSample (fun χ : Character N => ∑ p∈S,f p*χ p) - oddSample (fun χ : Character N => ∑ p∈S,g p*χ p)‖ ≤
      32*(1+T)*B*(r:ℝ)*‖z‖*(1+Real.log M)/Real.sqrt J := by
  classical
  intro f g
  let e (p : ℕ) := f p-g p
  let C := 16*(1+T)*B*(r:ℝ)*‖z‖/(Real.sqrt N*Real.sqrt J)
  let H := 1+Real.log M
  have hNr : 0<(N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hC : 0≤C := by dsimp only [C]; positivity [zero_lt_one.trans_le hB]
  have hH : 0≤H := by dsimp only [H]; linarith only [Real.log_natCast_nonneg M]
  have hrow (p : ℕ) (hp : p∈S) : ‖e p‖≤C*(1/((p/N:ℕ):ℝ)) := by
    obtain ⟨hprime,hj,_,hl⟩ := hS p hp
    dsimp only [e,f,g]
    rw [longResidueCoeff_eq_smoothPrimeRow X σ t z hprime]
    exact shell_prime_row_error (by omega) hJ hj hX hσ hσ' hT hB t ht z hl
  have ha (x : ZMod N) := residue_shell_error_sum S hJ (fun p hp => ⟨(hS p hp).2.1,(hS p hp).2.2.1⟩) x e hC hrow
  have hr (x : (ZMod N)ˣ) : ‖signedResidueRow N S e x‖≤2*C*H := by
    let a : ZMod N := x
    have hx (p : ℕ) : e p*unitResidueSign x p =
        (if (p:ZMod N)=a then e p else 0) - (if (p:ZMod N)= -a then e p else 0) := by
      have hneg : (x:ZMod N)= -(p:ZMod N) ↔ (p:ZMod N)= -a := eq_comm.trans neg_eq_iff_eq_neg
      have hpos : (x:ZMod N)=p ↔ (p:ZMod N)=a := eq_comm
      simp only [unitResidueSign,hneg,hpos,mul_sub,mul_ite,mul_one,mul_zero]
    simp only [signedResidueRow,hx,sum_sub_distrib]
    exact (norm_sub_le ..).trans (by linarith only [ha a,ha (-a)] : _ ≤ 2*C*H)
  have hvector : oddSample (fun χ : Character N => ∑ p∈S,f p*χ p) - oddSample (fun χ : Character N => ∑ p∈S,g p*χ p) =
      oddSample (fun χ : Character N => ∑ p∈S,e p*χ p) := by
    ext χ
    change _*(_ : ℂ)-_*(_ : ℂ)=_*(_ : ℂ)
    simp only [e,sub_mul,sum_sub_distrib,mul_sub]
  rw [hvector]
  have hp := signed_residue_rows_parseval N he hN S e
  have hsum := sum_le_sum (s:=univ) fun x _ => pow_le_pow_left₀ (norm_nonneg _) (hr x) 2
  rw [sum_const,card_univ,nsmul_eq_mul,ZMod.card_units_eq_totient,hp] at hsum
  let V := oddSample (fun χ : Character N => ∑ p∈S,e p*χ p)
  have hcard : (N.totient:ℝ)≤N := by exact_mod_cast Nat.totient_le N
  have hsq : ‖V‖^2 ≤ (N:ℝ)*(2*C*H)^2 := by
    apply le_trans _ (hsum.trans (mul_le_mul_of_nonneg_right hcard (sq_nonneg (2*C*H))))
    change ‖V‖^2 ≤ 2*‖V‖^2
    linarith only [sq_nonneg ‖V‖]
  have heq : (N:ℝ)*(2*C*H)^2=(32*(1+T)*B*(r:ℝ)*‖z‖*H/Real.sqrt J)^2 := by
    dsimp only [C]
    simp only [mul_pow,div_pow,Real.sq_sqrt hNr.le,Real.sq_sqrt (Nat.cast_nonneg J)]
    field_simp
    ring
  rw [heq] at hsq
  change ‖V‖ ≤ 32*(1+T)*B*(r:ℝ)*‖z‖*H/Real.sqrt J
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity [zero_lt_one.trans_le hB])).mp hsq

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.shell_odd_sample_error
