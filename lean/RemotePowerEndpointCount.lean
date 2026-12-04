import RemoteSquareFiberMass
import RemoteSquareRootsCount

noncomputable section
open Finset

namespace LiLiuRemoteSelberg

def reflectedEndpoint (plus : Bool) (N : ℕ) (u : ℕ×ℕ) :=
  if plus then u.2*N+u.1 else u.2*N-u.1

/-- For a fixed sign, each endpoint integer occurs at most once across
all short rows. This loses no factor equal to the number of rows. -/
theorem reflected_endpoint_inj {N A : ℕ} (hA : A<N) (plus : Bool) {S : Finset (ℕ×ℕ)}
    (hS : ∀ u∈S, u.1≤A ∧ 1≤u.2) : Set.InjOn (reflectedEndpoint plus N) (S : Set (ℕ×ℕ)) := by
  intro u hu v hv he
  obtain ⟨hup,huj⟩ := hS u hu
  obtain ⟨hvp,hvj⟩ := hS v hv
  have hn : 0<N := by omega
  have huN := le_mul_of_one_le_left (Nat.zero_le N) huj
  have hvN := le_mul_of_one_le_left (Nat.zero_le N) hvj
  have hsum : ∀ {p q j k : ℕ}, p<N → q<N → j*N+p=k*N+q → p=q ∧ j=k := by
    intro p q j k hp hq h
    have hm := congrArg (·%N) h
    change (j*N+p)%N=(k*N+q)%N at hm
    have hmod : p=q := by simpa [Nat.add_mod,Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt hq] using hm
    exact ⟨hmod,Nat.eq_of_mul_eq_mul_right hn (by omega)⟩
  cases plus with
  | true =>
    obtain ⟨hp,hj⟩ := hsum (hup.trans_lt hA) (hvp.trans_lt hA) he
    exact Prod.ext hp hj
  | false =>
    change u.2*N-u.1=v.2*N-v.1 at he
    have he' : u.2*N+v.1=v.2*N+u.1 := by omega
    obtain ⟨hp,hj⟩ := hsum (hvp.trans_lt hA) (hup.trans_lt hA) he'
    exact Prod.ext hp.symm hj

theorem reflected_endpoint_sum_le {N A : ℕ} (hA : A<N) (plus : Bool) (S : Finset (ℕ×ℕ)) (T : Finset ℕ)
    (hS : ∀ u∈S, u.1≤A ∧ 1≤u.2) (hT : ∀ u∈S,reflectedEndpoint plus N u∈T)
    (w : ℕ→ℝ) (hw : ∀ n∈T,0≤w n) :
    ∑ u∈S,w (reflectedEndpoint plus N u)≤∑ n∈T,w n := by
  rw [←sum_image (reflected_endpoint_inj hA plus hS)]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hT) (fun n hn _ => hw n hn)

/-- Once the short row exceeds B, even the total of *all* square endpoints
is logarithmic times B^(-1/2), without a primality test. -/
theorem large_row_square_mass {N A B X : ℕ} (hA : A<N) (plus : Bool) (S : Finset (ℕ×ℕ))
    (hS : ∀ u∈S, u.1≤A ∧ 1≤u.2) (hB : ∀ u∈S,B≤u.1)
    (hT : ∀ u∈S, ∃ x∈Icc 1 X,reflectedEndpoint plus N u=x^2)
    (hpos : 0<B) :
    ∑ u∈S,1/(Real.sqrt u.1*Real.sqrt (reflectedEndpoint plus N u))≤
      (Real.sqrt B)⁻¹ * ∑ x∈Icc 1 X,1/(x:ℝ) := by
  let T := (Icc 1 X).image (fun x : ℕ => x^2)
  let w (q : ℕ) := 1/Real.sqrt q
  have h := reflected_endpoint_sum_le hA plus S T hS (fun u hu => by
    obtain ⟨x,hx,he⟩ := hT u hu
    exact mem_image.mpr ⟨x,hx,he.symm⟩) w (fun q _ => by dsimp only [w]; positivity)
  apply (sum_le_sum (g:=fun u => (Real.sqrt B)⁻¹*w (reflectedEndpoint plus N u)) fun u hu => ?_).trans
  · rw [←mul_sum]
    apply (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq
    congr 1
    rw [sum_image (by intro x _ y _ h; exact Nat.pow_left_injective (by decide : 2≠0) h)]
    apply sum_congr rfl fun x _ => ?_
    simp [w,Real.sqrt_sq (Nat.cast_nonneg (α:=ℝ) x)]
  have hx := inv_anti₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hpos)) (Real.sqrt_le_sqrt (Nat.cast_le.mpr (hB u hu)))
  simpa only [one_div,mul_inv_rev, mul_comm,w] using mul_le_mul_of_nonneg_right hx
    (inv_nonneg.mpr (Real.sqrt_nonneg (reflectedEndpoint plus N u:ℕ)))

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.reflected_endpoint_inj
#print axioms LiLiuRemoteSelberg.large_row_square_mass
