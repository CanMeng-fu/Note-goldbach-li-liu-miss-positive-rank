import RemoteOddFactorTable
import Mathlib.Analysis.Fourier.ZMod

noncomputable section
open Finset

namespace LiLiuRemoteSelberg

def factorKloosterman {N : ℕ} [NeZero N] (m n : ZMod N) : ℂ :=
  ∑ x : ZMod N, if IsUnit x then ZMod.stdAddChar (m*x+n*x⁻¹) else 0

/-- The finite Fourier multiplier of the signed product congruence equals a
difference of classical Kloosterman sums, including at even composite N. -/
theorem factor_fourier_multiplier {N : ℕ} [NeZero N] {p : ZMod N} (hp : IsUnit p) (m n : ZMod N) :
    oddFactorSum p (fun x y => ZMod.stdAddChar (m*x+n*y))=
      factorKloosterman m (n*p)-factorKloosterman m (-(n*p)) := by
  classical
  simp only [oddFactorSum,factorKloosterman,←sum_sub_distrib]
  apply sum_congr rfl fun x _ => ?_
  by_cases hx : IsUnit x
  · have hi := (ZMod.inv_mul_eq_one_of_isUnit hx x).mpr rfl
    have hi' : x*x⁻¹=1 := by rw [mul_comm]; exact hi
    have equiv (c y : ZMod N) : c=x*y ↔ y=x⁻¹*c := by
      constructor
      · rintro rfl; rw [←mul_assoc,hi,one_mul]
      · rintro rfl; rw [←mul_assoc,hi',one_mul]
    have minus (y : ZMod N) : p= -(x*y) ↔ y=x⁻¹*(-p) :=
      (show p= -(x*y) ↔ -p=x*y by constructor <;> intro h <;> simpa using congrArg Neg.neg h).trans (equiv _ y)
    simp only [oddFactorSign,equiv p,minus,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,ite_eq_left hx]
    simp only [sum_ite_eq',mem_univ,ite_true]
    congr 2 <;> ring
  · have h₁ (y : ZMod N) : p≠x*y := fun h => hx (isUnit_of_mul_isUnit_left (y:=y) (h ▸ hp))
    have h₂ (y : ZMod N) : p≠ -(x*y) := fun h => h₁ (-y) (by simpa using h)
    simp [oddFactorSign,h₁,h₂,hx]

def factorTableDFT {N : ℕ} [NeZero N] (F : ZMod N→ZMod N→ℂ) (m n : ZMod N) :=
  ZMod.dft (fun x => ZMod.dft (F x) n) m

private theorem inverse_line {N : ℕ} [NeZero N] (f : ZMod N→ℂ) (x : ZMod N) :
    f x=(N:ℂ)⁻¹ * ∑ m : ZMod N,ZMod.stdAddChar (m*x)*ZMod.dft f m := by
  have h := congrFun (ZMod.dft.symm_apply_apply f) x
  simpa only [ZMod.invDFT_apply,smul_eq_mul] using h.symm

private theorem inverse_table {N : ℕ} [NeZero N] (F : ZMod N→ZMod N→ℂ) (x y : ZMod N) :
    F x y=(N:ℂ)⁻¹^2*∑ m : ZMod N,∑ n : ZMod N,ZMod.stdAddChar (m*x+n*y)*factorTableDFT F m n := by
  rw [inverse_line (F x) y]
  conv_lhs =>
    enter [2,2,n]
    rw [show ZMod.dft (F x) n=(N:ℂ)⁻¹*∑ m : ZMod N,ZMod.stdAddChar (m*x)*factorTableDFT F m n
      from inverse_line (fun u => ZMod.dft (F u) n) x]
  simp only [mul_sum]
  conv_lhs =>
    enter [2,n]; rw [←mul_sum]
  rw [sum_comm]
  simp only [AddChar.map_add_eq_mul,mul_sum,pow_two]
  apply sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  ring

theorem odd_factor_fourier_identity {N : ℕ} [NeZero N] {p : ZMod N} (hp : IsUnit p) (F : ZMod N→ZMod N→ℂ) :
    oddFactorSum p F=(N:ℂ)⁻¹^2 * ∑ m : ZMod N,∑ n : ZMod N,
      (factorKloosterman m (n*p)-factorKloosterman m (-(n*p)))*factorTableDFT F m n := by
  let s := oddFactorSign p
  change (∑ x : ZMod N,∑ y : ZMod N,s x y*F x y)=_
  conv_lhs =>
    enter [2,x,2,y]; rw [inverse_table F x y]
  conv_lhs =>
    simp only [mul_sum]
    enter [2,x]; rw [sum_comm]
    enter [2,m]; rw [sum_comm]
  conv_lhs => rw [sum_comm]; enter [2,m]; rw [sum_comm]
  simp only [mul_sum]
  apply sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  rw [←factor_fourier_multiplier hp,oddFactorSum,sum_mul,mul_sum]
  apply sum_congr rfl fun x _ => ?_
  rw [sum_mul,mul_sum]
  apply sum_congr rfl fun y _ => ?_
  dsimp only [s]; ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.factor_fourier_multiplier
#print axioms LiLiuRemoteSelberg.odd_factor_fourier_identity
