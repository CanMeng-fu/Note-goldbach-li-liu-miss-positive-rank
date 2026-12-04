import RemoteLargePrimeMatrix

open Finset

namespace LiLiuRemoteSelberg

private theorem vertex_prime {N M : ℕ} (v : ↥(largePrimeVertices N M)) :
    v.val.Prime :=
  ((mem_filter.mp v.property).2.1).1

/-- An ordered pair of primes is recovered from its product up to exchanging the two entries. -/
private theorem prime_pair_swap {N M : ℕ} (p q x y : ↥(largePrimeVertices N M))
    (h : p.val * q.val = x.val * y.val) :
    (p = x ∧ q = y) ∨ (p = y ∧ q = x) := by
  have hd : p.val ∣ x.val * y.val := h ▸ dvd_mul_right p.val q.val
  rcases (vertex_prime p).dvd_mul.mp hd with hpx | hpy
  · have e : p = x := Subtype.ext ((Nat.prime_dvd_prime_iff_eq (vertex_prime p) (vertex_prime x)).mp hpx)
    subst x
    exact Or.inl ⟨rfl, Subtype.ext (mul_left_cancel₀ (vertex_prime p).ne_zero h)⟩
  · have e : p = y := Subtype.ext ((Nat.prime_dvd_prime_iff_eq (vertex_prime p) (vertex_prime y)).mp hpy)
    subst y
    rw [mul_comm x.val] at h
    exact Or.inr ⟨rfl, Subtype.ext (mul_left_cancel₀ (vertex_prime p).ne_zero h)⟩

theorem large_prime_pair_fiber_card_le_two (N M A : ℕ) :
    ((univ : Finset (↥(largePrimeVertices N M) × ↥(largePrimeVertices N M))).filter
      (fun u => u.1.val * u.2.val = A)).card ≤ 2 := by
  classical
  let S := (univ : Finset (↥(largePrimeVertices N M) × ↥(largePrimeVertices N M))).filter
    (fun u => u.1.val * u.2.val = A)
  change S.card ≤ 2
  by_cases hn : S.Nonempty
  · obtain ⟨⟨x,y⟩, hxy⟩ := hn
    have hsub : S ⊆ {(x,y), (y,x)} := by
      rintro ⟨p,q⟩ hpq
      have e := (mem_filter.mp hpq).2.trans (mem_filter.mp hxy).2.symm
      rcases prime_pair_swap p q x y e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp
    exact (card_le_card hsub).trans card_le_two
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

theorem large_prime_product_fiber_card_le_four (N M A B : ℕ) :
    ((univ : Finset (↥(largePrimeVertices N M) × ↥(largePrimeVertices N M) ×
      ↥(largePrimeVertices N M) × ↥(largePrimeVertices N M))).filter
      (fun z => z.1.val * z.2.2.2.val = A ∧ z.2.2.1.val * z.2.1.val = B)).card ≤ 4 := by
  classical
  let V := ↥(largePrimeVertices N M)
  let fiber (c : ℕ) := (univ : Finset (V × V)).filter (fun u => u.1.val * u.2.val = c)
  let T := (univ : Finset (V × V × V × V)).filter
    (fun z => z.1.val * z.2.2.2.val = A ∧ z.2.2.1.val * z.2.1.val = B)
  change T.card ≤ 4
  let pair (z : V × V × V × V) : (V × V) × (V × V) := ((z.1,z.2.2.2), (z.2.2.1,z.2.1))
  have bound : T.card ≤ ((fiber A) ×ˢ (fiber B)).card := by
    apply card_le_card_of_injOn pair
    · intro z hz
      obtain ⟨hA,hB⟩ := (mem_filter.mp hz).2
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hA⟩, mem_filter.mpr ⟨mem_univ _, hB⟩⟩
    · rintro ⟨p,q,x,y⟩ _ ⟨p',q',x',y'⟩ _ h
      simpa [pair, Prod.mk.injEq, and_assoc, and_left_comm, and_comm] using h
  rw [card_product] at bound
  exact bound.trans (Nat.mul_le_mul (large_prime_pair_fiber_card_le_two N M A)
    (large_prime_pair_fiber_card_le_two N M B))

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.large_prime_pair_fiber_card_le_two
#print axioms LiLiuRemoteSelberg.large_prime_product_fiber_card_le_four
