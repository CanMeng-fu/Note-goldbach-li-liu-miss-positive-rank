import RemotePowerEndpointCount

noncomputable section
open Finset

namespace LiLiuRemoteSelberg

/-- On a fixed short row, every square-root parameter lies in one of the
square-root classes of the corresponding unit modulo N. -/
theorem fixed_row_square_mass {N p Y X : ℕ} [NeZero N] (hp : p.Coprime N) (hs : p<N)
    (hY : 1≤Y) (hYX : Y≤X) (hX : 1<X) (plus : Bool) (S : Finset (ℕ×ℕ))
    (hS : ∀ u∈S, u.1=p ∧ 1≤u.2) (hT : ∀ u∈S,∃ x∈Icc Y X,reflectedEndpoint plus N u=x^2) :
    ∑ u∈S,1/Real.sqrt (reflectedEndpoint plus N u)≤
      (4:ℝ)^16*(N:ℝ)^(1/4:ℝ)*(1/(Y:ℝ)+(1+Real.log X)/(N:ℝ)) := by
  let a : ZMod N := if plus then (p:ZMod N) else -(p:ZMod N)
  let U := (Icc Y X).filter (fun x : ℕ => (x:ZMod N)^2=a)
  let T := U.image (fun x : ℕ => x^2)
  have hunit : IsUnit a := by
    have hp' : IsUnit (p:ZMod N) := (ZMod.unitOfCoprime p hp).isUnit
    cases plus <;> simp [a,hp']
  have hroot (u : ℕ×ℕ) (hu : u∈S) : reflectedEndpoint plus N u∈T := by
    obtain ⟨x,hx,he⟩ := hT u hu
    obtain ⟨hup,huj⟩ := hS u hu
    apply mem_image.mpr
    refine ⟨x,mem_filter.mpr ⟨hx,?_⟩,he.symm⟩
    have hN := hs.le.trans (le_mul_of_one_le_left (Nat.zero_le N) huj)
    have he' := congrArg (fun n : ℕ => (n:ZMod N)) he
    cases plus
    · change ((u.2*N-u.1:ℕ):ZMod N)=_ at he'
      simpa [hup,Nat.cast_sub hN,a] using he'.symm
    · change ((u.2*N+u.1:ℕ):ZMod N)=_ at he'
      simpa [hup,a] using he'.symm
  have hsum := reflected_endpoint_sum_le hs plus S T
    (fun u hu => ⟨(hS u hu).1.le,(hS u hu).2⟩) hroot (fun n => 1/Real.sqrt n) (by intros; positivity)
  have hbound := square_fiber_mass_le hY hYX (Icc Y X) (Subset.rfl) a (zmod_square_roots_le hunit)
  have hlog : 0<Real.log X := Real.log_pos (by exact_mod_cast hX)
  apply hsum.trans
  rw [sum_image (by intro x _ y _ h; exact Nat.pow_left_injective (by decide : 2≠0) h)]
  simp only [Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg (α:=ℝ) _)]
  apply (mul_le_mul_iff_right₀ hlog).mp
  rw [mul_sum]
  calc
    _ = ∑ x∈U,Real.log X/(x:ℝ) := by
      apply sum_congr rfl fun x _ => ?_; ring
    _ ≤ _ := hbound.trans_eq (by ring)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.fixed_row_square_mass
