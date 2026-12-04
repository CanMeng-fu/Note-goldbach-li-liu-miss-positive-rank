import RemoteFactorKloosterman

noncomputable section
open Finset

namespace LiLiuRemoteSelberg

def SeparableBound (I J : Finset ℕ) (T : ℕ→ℕ→ℂ) (C : ℝ) : Prop :=
  ∀ a b : ℕ→ℂ, (∀ i∈I, ‖a i‖≤1) → (∀ j∈J, ‖b j‖≤1) →
    ‖∑ i∈I,∑ j∈J,T i j*a i*b j‖≤C

/-- Retaining entries with matching labels preserves every uniform
separable bound, even if there are many different labels. -/
theorem equal_label_bound {Q : ℕ} [NeZero Q] {I J : Finset ℕ} {T : ℕ→ℕ→ℂ} {C : ℝ}
    (hc : SeparableBound I J T C) (u v : ℕ→ZMod Q) (a b : ℕ→ℂ)
    (ha : ∀ i∈I,‖a i‖≤1) (hb : ∀ j∈J,‖b j‖≤1) :
    ‖∑ i∈I,∑ j∈J,if u i=v j then T i j*a i*b j else 0‖≤C := by
  let e := (ZMod.stdAddChar : AddChar (ZMod Q) ℂ)
  let g (s : ZMod Q) (i j : ℕ) := T i j*(a i*e (s*u i))*(b j*e (-(s*v j)))
  have hQ : 0<(Q:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hQc : (Q:ℂ)≠0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  have hnorm (x : ZMod Q) : ‖e x‖=1 := by simp [e,ZMod.stdAddChar_apply]
  have hrow (s : ZMod Q) : ‖∑ i∈I,∑ j∈J,g s i j‖≤C := hc _ _
    (fun i hi => by rw [norm_mul,hnorm,mul_one]; exact ha i hi)
    (fun j hj => by rw [norm_mul,hnorm,mul_one]; exact hb j hj)
  have pre (i j : ℕ) : (∑ s : ZMod Q,g s i j)=
      (Q:ℂ)*(if u i=v j then T i j*a i*b j else 0) := by
    have hh (s : ZMod Q) : g s i j=(T i j*a i*b j)*e (s*(u i-v j)) := by
      rw [mul_sub,sub_eq_add_neg,AddChar.map_add_eq_mul]; dsimp only [g]; ring
    rw [sum_congr rfl (fun s _ => hh s),←mul_sum]
    have hsum := AddChar.sum_mulShift (u i-v j) (ZMod.isPrimitive_stdAddChar Q)
    change (∑ s : ZMod Q,e (s*(u i-v j))) = _ at hsum
    rw [hsum,ZMod.card]
    by_cases h : u i=v j <;> simp [h,sub_eq_zero,mul_comm]
  have htot : (∑ s : ZMod Q,∑ i∈I,∑ j∈J,g s i j)=(Q:ℂ)*(∑ i∈I,∑ j∈J,if u i=v j then T i j*a i*b j else 0) := by
    rw [sum_comm]
    simp only [mul_sum]
    apply sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => pre i j
  have hx := (norm_sum_le ..).trans (sum_le_sum (fun s (_ : s∈(univ : Finset (ZMod Q))) => hrow s))
  rw [htot,norm_mul] at hx
  simpa [ZMod.card,norm_natCast] using (show _≤_ from (mul_le_mul_iff_right₀ hQ).mp (by simpa [ZMod.card] using hx))

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.equal_label_bound
