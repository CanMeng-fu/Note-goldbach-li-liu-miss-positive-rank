import Mathlib

noncomputable section
open Finset

namespace LiLiuRemoteSelberg

def oddFactorSign {N : ℕ} (p x y : ZMod N) : ℂ :=
  (if p=x*y then 1 else 0)-(if p=-(x*y) then 1 else 0)

def oddFactorProjection {N : ℕ} (F : ZMod N→ZMod N→ℂ) (x y : ZMod N) :=
  (F x y-F (-x) y-F x (-y)+F (-x) (-y))/4

def oddFactorSum {N : ℕ} [NeZero N] (p : ZMod N) (F : ZMod N→ZMod N→ℂ) :=
  ∑ x : ZMod N,∑ y : ZMod N,oddFactorSign p x y*F x y

private theorem sign_left {N : ℕ} (p x y : ZMod N) : oddFactorSign p (-x) y= -oddFactorSign p x y := by
  simp only [oddFactorSign,neg_mul,neg_neg]; ring

private theorem sign_right {N : ℕ} (p x y : ZMod N) : oddFactorSign p x (-y)= -oddFactorSign p x y := by
  simp only [oddFactorSign,mul_neg,neg_neg]; ring

private theorem neg_sum {N : ℕ} [NeZero N] (f : ZMod N→ℂ) : ∑ x : ZMod N,f (-x)=∑ x : ZMod N,f x :=
  Equiv.sum_comp (Equiv.neg (ZMod N)) f

theorem odd_factor_projection_exact {N : ℕ} [NeZero N] (p : ZMod N) (F : ZMod N→ZMod N→ℂ) :
    oddFactorSum p F=oddFactorSum p (oddFactorProjection F) := by
  let s := oddFactorSign p
  have hleft (f : ZMod N→ZMod N→ℂ) : (∑ x : ZMod N,∑ y : ZMod N,s x y*f (-x) y)= -oddFactorSum p f := by
    rw [←neg_sum (fun x => ∑ y : ZMod N,s x y*f (-x) y)]
    simp only [s,neg_neg,sign_left,neg_mul,sum_neg_distrib,oddFactorSum]
  have hright (f : ZMod N→ZMod N→ℂ) : (∑ x : ZMod N,∑ y : ZMod N,s x y*f x (-y))= -oddFactorSum p f := by
    have row (x : ZMod N) : (∑ y : ZMod N,s x y*f x (-y))= -(∑ y : ZMod N,s x y*f x y) := by
      rw [←neg_sum (fun y => s x y*f x (-y))]
      simp only [s,neg_neg,sign_right,neg_mul,sum_neg_distrib]
    simp only [row,sum_neg_distrib]; rfl
  have hboth : (∑ x : ZMod N,∑ y : ZMod N,s x y*F (-x) (-y))=oddFactorSum p F := by
    rw [hleft (fun x y => F x (-y))]
    change -(∑ x : ZMod N,∑ y : ZMod N,s x y*F x (-y))=_
    rw [hright,neg_neg]
  change oddFactorSum p F=∑ x : ZMod N,∑ y : ZMod N,s x y*oddFactorProjection F x y
  simp only [oddFactorProjection,mul_div_assoc',mul_add,mul_sub,←sum_div,sum_add_distrib,sum_sub_distrib]
  rw [hboth,hleft,hright]
  change oddFactorSum p F=(oddFactorSum p F- -oddFactorSum p F- -oddFactorSum p F+oddFactorSum p F)/4
  ring

theorem odd_factor_marginals_vanish {N : ℕ} [NeZero N] (p : ZMod N) (f g : ZMod N→ℂ) :
    oddFactorSum p (fun x y => f x+g y)=0 := by
  rw [odd_factor_projection_exact]
  have he : oddFactorProjection (fun x y => f x+g y) = fun _ _ => 0 := by
    funext x y; dsimp [oddFactorProjection]; ring
  simp [he,oddFactorSum]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.odd_factor_projection_exact
#print axioms LiLiuRemoteSelberg.odd_factor_marginals_vanish
