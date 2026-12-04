import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

noncomputable section
open Finset

namespace LiLiuRemoteSelberg

private abbrev Roots {G : Type*} [CommGroup G] (a : G) := {x : G // x^2 = a}

private theorem cyclic_roots {G : Type*} [CommGroup G] [Finite G] [IsCyclic G] (a : G) :
    Nat.card (Roots a) ≤ 2 := by
  classical
  by_cases h : Nonempty (Roots a)
  · let b := h.some
    let f (x : Roots a) : (powMonoidHom 2 : G →* G).ker :=
      ⟨x.val/b.val, by change (x.val/b.val)^2=1; simp only [div_pow,x.property,b.property,div_self']⟩
    have hf : Function.Injective f := by
      intro x y eq
      apply Subtype.ext
      exact div_left_inj.mp (congrArg Subtype.val eq)
    exact (Nat.card_le_card_of_injective f hf).trans
      ((IsCyclic.card_powMonoidHom_ker (G:=G) 2).le.trans (Nat.gcd_le_right _ (by decide)))
  · have := not_nonempty_iff.mp h
    simp

private theorem two_roots (k : ℕ) (a : (ZMod (2^k))ˣ) : Nat.card (Roots a) ≤ 4 := by
  classical
  let G := (ZMod (2^k))ˣ
  let H := Subgroup.zpowers (ZMod.unitFive : G)
  let K := Subgroup.zpowers (-1 : G)
  let f : H × K →* G :=
    { toFun := fun p => (p.1:G)*(p.2:G)
      map_one' := by simp
      map_mul' := by intro x y; change (_*_)*(_*_) = (_*_)*(_*_); ac_rfl }
  have hf : Function.Bijective f := ZMod.isComplement'_zpowers_unitFive_neg_one k
  let e := (MulEquiv.ofBijective f hf).symm
  let a' := e a
  let φ (x : Roots a) : Roots a'.1 × Roots a'.2 :=
    ⟨⟨(e x.val).1,congrArg Prod.fst ((map_pow e x.val 2).symm.trans (congrArg e x.property))⟩,
     ⟨(e x.val).2,congrArg Prod.snd ((map_pow e x.val 2).symm.trans (congrArg e x.property))⟩⟩
  have hinj : Function.Injective φ := by
    intro x y h
    apply Subtype.ext
    apply e.injective
    exact Prod.ext (congrArg (fun p => p.1.val) h) (congrArg (fun p => p.2.val) h)
  apply (Nat.card_le_card_of_injective φ hinj).trans
  rw [Nat.card_prod]
  exact Nat.mul_le_mul (cyclic_roots a'.1) (cyclic_roots a'.2)

private theorem prime_roots {p : ℕ} (hp : p.Prime) (k : ℕ) (a : (ZMod (p^k))ˣ) :
    Nat.card (Roots a) ≤ if p<16 then 4 else 2 := by
  by_cases h : p=2
  · subst p
    simpa using two_roots k a
  · have : NeZero p := ⟨hp.ne_zero⟩
    have := ZMod.isCyclic_units_of_prime_pow p hp h k
    have hz := cyclic_roots a
    split <;> omega

private def localBound (p : ℕ) : ℕ := if p<16 then 4 else 2

private theorem crt_roots {N : ℕ} (hN : 0 < N) (a : (ZMod N)ˣ) :
    Nat.card (Roots a) ≤ ∏ p ∈ N.primeFactors, localBound p := by
  classical
  let U (p : N.primeFactors) := (ZMod (p.val^N.factorization p.val))ˣ
  have (p : N.primeFactors) : NeZero p.val := ⟨(Nat.prime_of_mem_primeFactors p.property).ne_zero⟩
  let e : (ZMod N)ˣ ≃* (∀ p, U p) := (Units.mapEquiv (ZMod.equivPi N hN.ne').toMulEquiv).trans MulEquiv.piUnits
  let f (x : Roots a) (p : N.primeFactors) : Roots (e a p) :=
    ⟨e x.val p,congrFun ((map_pow e x.val 2).symm.trans (congrArg e x.property)) p⟩
  have hinj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply e.injective
    exact funext (fun p => congrArg Subtype.val (congrFun h p))
  apply (Nat.card_le_card_of_injective f hinj).trans
  rw [Nat.card_pi, Finset.prod_subtype N.primeFactors (fun _ => Iff.rfl)]
  exact Finset.prod_le_prod fun p _ => prime_roots (Nat.prime_of_mem_primeFactors p.property) _ _

/-- The number of square roots of every unit modulo a positive integer satisfies
a uniform fourth-root bound, including for even moduli. -/
theorem unit_square_roots_le {N : ℕ} (hN : 0 < N) (a : (ZMod N)ˣ) :
    (Nat.card {x : (ZMod N)ˣ // x^2=a}:ℝ) ≤ (4:ℝ)^16*(N:ℝ)^(1/4:ℝ) := by
  classical
  let S := N.primeFactors
  let s := S.filter (fun p => p<16)
  let t := S.filter (fun p => ¬p<16)
  have hsmall : s.card ≤ 16 := by
    apply (card_le_card (show s ⊆ range 16 from fun p hp => mem_range.mpr (mem_filter.mp hp).2)).trans
    simp
  have hprodS : (∏ p ∈ s, (localBound p)^4) ≤ 256^16 := calc
    _ = ∏ _p ∈ s, (256:ℕ) := prod_congr rfl fun p hp => by simp [localBound,(mem_filter.mp hp).2]
    _ ≤ _ := by simpa using Nat.pow_le_pow_right (by decide : 0<256) hsmall
  have hprodT : (∏ p ∈ t, (localBound p)^4) ≤ N := calc
    _ ≤ ∏ p ∈ t, p := prod_le_prod fun p hp => by
      have h := (mem_filter.mp hp).2
      simp only [localBound,ite_eq_right h]
      omega
    _ ≤ N := Nat.le_of_dvd hN ((Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset ..)).trans
      (Nat.prod_primeFactors_dvd N))
  have hpow : (Nat.card (Roots a))^4 ≤ 256^16*N := calc
    _ ≤ (∏ p ∈ S, localBound p)^4 := Nat.pow_le_pow_left (crt_roots hN a) _
    _ = (∏ p ∈ s, localBound p^4)*(∏ p ∈ t, localBound p^4) := by
      rw [← prod_pow,prod_filter_mul_prod_filter_not]
    _ ≤ _ := Nat.mul_le_mul hprodS hprodT
  have hR := (Nat.cast_le (α:=ℝ)).mpr hpow
  push_cast at hR
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 4 ≠ 0)).mp
  rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg N)]
  norm_num1 at hR ⊢
  simpa [Roots] using hR

/-- For a unit target, every solution in the residue ring is itself a unit. -/
theorem zmod_square_roots_le {N : ℕ} [NeZero N] {a : ZMod N} (ha : IsUnit a) :
    (((Finset.univ : Finset (ZMod N)).filter (fun t => t^2=a)).card:ℝ) ≤
      (4:ℝ)^16*(N:ℝ)^(1/4:ℝ) := by
  classical
  let S := (Finset.univ : Finset (ZMod N)).filter (fun t => t^2=a)
  have hx (t : S) : t.val ^ 2 = a := (mem_filter.mp t.property).2
  have hu (t : S) : IsUnit t.val := (isUnit_pow_iff (by decide : 2 ≠ 0)).mp ((hx t).symm ▸ ha)
  let f (t : S) : Roots ha.unit := ⟨(hu t).unit, Units.ext (by simpa using hx t)⟩
  have hinj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    simpa only [f,IsUnit.unit_spec] using congrArg (fun t : Roots ha.unit => (t.val:ZMod N)) h
  have hcard := Nat.card_le_card_of_injective f hinj
  rw [Nat.card_eq_fintype_card (α:=S),Fintype.card_coe] at hcard
  exact (Nat.cast_le.mpr hcard).trans (unit_square_roots_le (NeZero.pos N) ha.unit)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.unit_square_roots_le
#print axioms LiLiuRemoteSelberg.zmod_square_roots_le
