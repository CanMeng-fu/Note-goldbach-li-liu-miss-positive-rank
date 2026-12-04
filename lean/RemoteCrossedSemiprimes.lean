import FrozenFejerFourPrimeRank

noncomputable section
open Finset Filter MeasureTheory ConditionalGoldbach LiLiuFrozenReduction LiLiuPositiveRank
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped SchwartzMap

namespace LiLiuRemoteSelberg

private theorem unit_ne_opposite {N x : ℕ} (hN : 2<N) (hx : x.Coprime N) :
    (x:ZMod N) ≠ -(x:ZMod N) := by
  intro h
  have hh : ((2*x : ℕ) : ZMod N) = 0 := by
    rw [Nat.cast_mul,Nat.cast_ofNat,two_mul,←eq_neg_iff_add_eq_zero]
    exact h
  have hd := hx.symm.dvd_of_dvd_mul_right ((ZMod.natCast_eq_zero_iff _ _).mp hh)
  have := Nat.le_of_dvd (by decide : 0<2) hd
  omega

/-- For two admissible prime pairs the sign is determined by their
cross products. The absolute factors retain the two original pair constraints. -/
theorem pair_orientation_cross_product {N p q u v : ℕ} (hN : 2<N)
    (hp : p.Coprime N) (hq : q.Coprime N) (hu : u.Coprime N) (hv : v.Coprime N) :
    (residueSign N p q).re*(residueSign N u v).re =
      |(residueSign N p q).re| * |(residueSign N u v).re| *
        (residueSign N (p*v) (u*q)).re := by
  have h₁ := Nat.coprime_mul_iff_left.mpr ⟨hp,hq⟩
  have h₂ := Nat.coprime_mul_iff_left.mpr ⟨hu,hv⟩
  have h₃ := Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_left.mpr ⟨hp,hv⟩,
    Nat.coprime_mul_iff_left.mpr ⟨hu,hq⟩⟩
  have sep := unit_ne_opposite hN (Nat.coprime_mul_iff_left.mpr ⟨hu,hq⟩)
  have hit {a b : ZMod N} (hb : b≠ -b) (ha : a=b ∨ a= -b) :
      (a=b ∧ a≠ -b) ∨ (a= -b ∧ a≠b) := by
    rcases ha with h|h
    · exact Or.inl ⟨h,h ▸ hb⟩
    · exact Or.inr ⟨h,fun e => hb (e.symm.trans h)⟩
  unfold residueSign
  simp only [ite_eq_left h₁,ite_eq_left h₂,ite_eq_left h₃]
  by_cases h : (p:ZMod N)=q ∨ (p:ZMod N)= -(q:ZMod N)
  · by_cases k : (u:ZMod N)=v ∨ (u:ZMod N)= -(v:ZMod N)
    · rcases hit (unit_ne_opposite hN hq) h with ⟨peq,pne⟩|⟨peq,pne⟩ <;>
        rcases hit (unit_ne_opposite hN hv) k with ⟨ueq,une⟩|⟨ueq,une⟩
      · have e : ((p*v:ℕ):ZMod N) = ((u*q:ℕ):ZMod N) := by push_cast; rw [peq,ueq]; ring
        have ne : ((p*v:ℕ):ZMod N) ≠ -((u*q:ℕ):ZMod N) := e ▸ sep
        simp only [ite_eq_left peq,ite_eq_right pne,ite_eq_left ueq,ite_eq_right une,ite_eq_left e,ite_eq_right ne]
        norm_num
      · have e : ((p*v:ℕ):ZMod N) = -((u*q:ℕ):ZMod N) := by push_cast; rw [peq,ueq]; ring
        have ne : ((p*v:ℕ):ZMod N) ≠ ((u*q:ℕ):ZMod N) := fun hh => sep (hh.symm.trans e)
        simp only [ite_eq_left peq,ite_eq_right pne,ite_eq_left ueq,ite_eq_right une,ite_eq_left e,ite_eq_right ne]
        norm_num
      · have e : ((p*v:ℕ):ZMod N) = -((u*q:ℕ):ZMod N) := by push_cast; rw [peq,ueq]; ring
        have ne : ((p*v:ℕ):ZMod N) ≠ ((u*q:ℕ):ZMod N) := fun hh => sep (hh.symm.trans e)
        simp only [ite_eq_left peq,ite_eq_right pne,ite_eq_left ueq,ite_eq_right une,ite_eq_left e,ite_eq_right ne]
        norm_num
      · have e : ((p*v:ℕ):ZMod N) = ((u*q:ℕ):ZMod N) := by push_cast; rw [peq,ueq]; ring
        have ne : ((p*v:ℕ):ZMod N) ≠ -((u*q:ℕ):ZMod N) := e ▸ sep
        simp only [ite_eq_left peq,ite_eq_right pne,ite_eq_left ueq,ite_eq_right une,ite_eq_left e,ite_eq_right ne]
        norm_num
    · push Not at k
      simp [k.1,k.2]
  · push Not at h
    simp [h.1,h.2]

/-- The window forces the two crossed semiprimes into the same short
multiplicative interval. -/
theorem crossed_semiprime_window {W : 𝓢(ℝ,ℂ)} (hw : ∀ x, 1≤|x| → W x=0)
    {T x : ℝ} (hT : 0<T) {p q u v : ℕ} (hp : 0<p) (hq : 0<q) (hu : 0<u) (hv : 0<v)
    (h₁ : W ((x-ratioFrequency p q)/(1/T))≠0) (h₂ : W ((x-ratioFrequency u v)/(1/T))≠0) :
    |Real.log ((p*v:ℕ):ℝ)-Real.log ((u*q:ℕ):ℝ)| < 4*Real.pi/T := by
  have hh := local_ratio_overlap hw hT h₁ h₂
  rw [Nat.cast_mul,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr hp.ne') (Nat.cast_ne_zero.mpr hv.ne'),
    Real.log_mul (Nat.cast_ne_zero.mpr hu.ne') (Nat.cast_ne_zero.mpr hq.ne')]
  rw [show Real.log p+Real.log v-(Real.log u+Real.log q)= -((Real.log q-Real.log p)-(Real.log v-Real.log u)) by ring,abs_neg]
  exact hh

abbrev PrimeQuad (N M : ℕ) := ↥(largePrimeVertices N M) × ↥(largePrimeVertices N M) ×
  ↥(largePrimeVertices N M) × ↥(largePrimeVertices N M)

def crossedProducts {N M : ℕ} (z : PrimeQuad N M) : ℕ×ℕ :=
  (z.1.val*z.2.2.2.val,z.2.2.1.val*z.2.1.val)

def semiprimeTupleWeight (W : 𝓢(ℝ,ℂ)) (m N M : ℕ) (X c L T x : ℝ) (z : PrimeQuad N M) :=
  let (p,q,u,v) := z
  if p≠q ∧ u≠v ∧ ¬(p=u ∨ p=v ∨ q=u ∨ q=v) then
    |(residueSign N p.val q.val).re| * |(residueSign N u.val v.val).re| *
    primeWindowPairWeight W X (c/L) ((x-ratioFrequency p.val q.val)/(1/T))
      ((x-ratioFrequency u.val v.val)/(1/T)) p.val q.val u.val v.val *
    gridFrequencyWeight m c L (Real.log u.val-Real.log p.val) *
    gridFrequencyWeight m c L (Real.log q.val-Real.log v.val)
  else 0

def crossedMass (W : 𝓢(ℝ,ℂ)) (m N M : ℕ) (X c L T x : ℝ) (h : ℕ×ℕ) :=
  ∑ z : PrimeQuad N M, if crossedProducts z = h then semiprimeTupleWeight W m N M X c L T x z else 0

theorem crossed_mass_nonneg (W : 𝓢(ℝ,ℂ)) (m N M : ℕ) {X : ℝ} (hX : 1<X)
    (c L T x : ℝ) (h : ℕ×ℕ) : 0 ≤ crossedMass W m N M X c L T x h := by
  apply sum_nonneg
  rintro ⟨p,q,u,v⟩ _
  dsimp only [semiprimeTupleWeight]
  split_ifs <;> try exact le_rfl
  exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (primeWindowPairWeight_nonneg W hX ..)) (sq_nonneg _)) (sq_nonneg _)

theorem crossed_mass_vanishes {W : 𝓢(ℝ,ℂ)} (hw : ∀ x, 1≤|x| → W x=0)
    (m N M : ℕ) (X c L : ℝ) {T : ℝ} (hT : 0<T) (x : ℝ) (h : ℕ×ℕ)
    (hfar : 4*Real.pi/T ≤ |Real.log h.1-Real.log h.2|) : crossedMass W m N M X c L T x h = 0 := by
  apply sum_eq_zero
  rintro ⟨p,q,u,v⟩ _
  split_ifs with hh
  · subst h
    dsimp only [semiprimeTupleWeight]
    split_ifs
    · have hpos (a : ↥(largePrimeVertices N M)) : 0<a.val :=
        (mem_Icc.mp (mem_filter.mp a.property).1).1
      by_cases h₁ : W ((x-ratioFrequency p.val q.val)/(1/T))=0
      · simp only [primeWindowPairWeight,h₁,norm_zero,mul_zero,zero_mul]
      · have h₂ : W ((x-ratioFrequency u.val v.val)/(1/T))=0 := by
          by_contra h₂
          exact (not_lt_of_ge hfar) (crossed_semiprime_window hw hT (hpos p) (hpos q) (hpos u) (hpos v) h₁ h₂)
        simp only [primeWindowPairWeight,h₂,norm_zero,mul_zero,zero_mul]
    · rfl
  · rfl

theorem crossed_mass_diagonal_zero (W : 𝓢(ℝ,ℂ)) (m N M : ℕ) (X c L T x : ℝ) (h : ℕ) :
    crossedMass W m N M X c L T x (h,h) = 0 := by
  apply sum_eq_zero
  rintro ⟨p,q,u,v⟩ _
  split_ifs with he
  · obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    have heq : p.val*v.val=u.val*q.val := h₁.trans h₂.symm
    have hpr (a : ↥(largePrimeVertices N M)) : a.val.Prime := (mem_filter.mp a.property).2.1.1
    have hd : p.val ∣ u.val*q.val := heq ▸ dvd_mul_right p.val v.val
    rcases (hpr p).dvd_mul.mp hd with hpu|hpq
    · have hsub : p=u := Subtype.ext ((Nat.prime_dvd_prime_iff_eq (hpr p) (hpr u)).mp hpu)
      simp [semiprimeTupleWeight,hsub]
    · have hsub : p=q := Subtype.ext ((Nat.prime_dvd_prime_iff_eq (hpr p) (hpr q)).mp hpq)
      simp [semiprimeTupleWeight,hsub]
  · rfl

/-- The signed integrand is a discrepancy between the two classes of close
crossed semiprimes, with the two original pair constraints included in the mass. -/
theorem signed_fejer_as_crossed_mass (W : 𝓢(ℝ,ℂ)) (m N M : ℕ) (hN : 2<N) (X c L T x : ℝ) :
    signedFejerIntegrand W m N M X c L T x =
      ∑ h ∈ (univ : Finset (PrimeQuad N M)).image crossedProducts,
        (residueSign N h.1 h.2).re*crossedMass W m N M X c L T x h := by
  classical
  let w := semiprimeTupleWeight W m N M X c L T x
  let s (h : ℕ×ℕ) := (residueSign N h.1 h.2).re
  let U := (univ : Finset (PrimeQuad N M)).image crossedProducts
  have hcop (p : ↥(largePrimeVertices N M)) : p.val.Coprime N := (mem_filter.mp p.property).2.2
  have hs : signedFejerIntegrand W m N M X c L T x =
      ∑ z : PrimeQuad N M,s (crossedProducts z)*w z := by
    simp only [signedFejerIntegrand,Fintype.sum_prod_type,w,s,semiprimeTupleWeight,crossedProducts]
    apply sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    split_ifs
    · rw [pair_orientation_cross_product hN (hcop p) (hcop q) (hcop u) (hcop v)]
      ring
    · ring
  rw [hs]
  change (∑ z : PrimeQuad N M, s (crossedProducts z)*w z) =
    ∑ h ∈ U, s h*∑ z : PrimeQuad N M, if crossedProducts z=h then w z else 0
  simp only [mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  symm
  rw [sum_eq_single (crossedProducts z)]
  · simp
  · intro h _ hn
    simp [Ne.symm hn]
  · intro h
    exact (h (mem_image.mpr ⟨z,mem_univ _,rfl⟩)).elim

def crossedPart (W : 𝓢(ℝ,ℂ)) (m N M : ℕ) (X c L T x : ℝ) (negative : Bool) :=
  ∑ h ∈ (univ : Finset (PrimeQuad N M)).image crossedProducts,
    max (if negative then -(residueSign N h.1 h.2).re else (residueSign N h.1 h.2).re) 0 *
      crossedMass W m N M X c L T x h

theorem crossed_part_nonneg (W : 𝓢(ℝ,ℂ)) (m N M : ℕ) {X : ℝ} (hX : 1<X)
    (c L T x : ℝ) (negative : Bool) : 0 ≤ crossedPart W m N M X c L T x negative :=
  sum_nonneg fun h _ => mul_nonneg (le_max_right ..) (crossed_mass_nonneg W m N M hX c L T x h)

theorem signed_fejer_eq_crossed_difference (W : 𝓢(ℝ,ℂ)) (m N M : ℕ) (hN : 2<N) (X c L T x : ℝ) :
    signedFejerIntegrand W m N M X c L T x =
      crossedPart W m N M X c L T x false - crossedPart W m N M X c L T x true := by
  rw [signed_fejer_as_crossed_mass W m N M hN X c L T x]
  simp only [crossedPart,Bool.false_eq_true,ite_false,ite_true,←sum_sub_distrib,←sub_mul]
  apply sum_congr rfl
  intro h _
  apply congrArg (· * _)
  let s := (residueSign N h.1 h.2).re
  change s = max s 0 - max (-s) 0
  by_cases hs : 0 ≤ s
  · simp [max_eq_left hs,max_eq_right (neg_nonpos.mpr hs)]
  · simp [max_eq_right (le_of_not_ge hs),max_eq_left (neg_nonneg.mpr (le_of_not_ge hs))]

theorem crossed_semiprime_suffices {c K : ℝ} (hc : 1<c) (hK : 0<K) :
    ∃ (b : ℝ) (W : 𝓢(ℝ,ℂ)) (D : ℝ), 0<b ∧ (∀ x, 1≤|x| → W x=0) ∧
      (∀ x, ‖W x‖≤1) ∧ (∀ x, (W x).im=0 ∧ 0≤(W x).re) ∧ 1≤D ∧
      ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
        frozenLocalGRH N →
        let L := Real.log N
        let k := max 1 ⌊L^2⌋₊
        let r := 2*k
        let T := K*L
        let X := Real.exp (D*L)
        trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*(k:ℝ)) →
        T*(∫ x, crossedPart W (2*r) N ⌊X⌋₊ X c L T x false - crossedPart W (2*r) N ⌊X⌋₊ X c L T x true) ≤
          b^2*modelGain c^2/8192*(r:ℝ)^3*L^4) → Goal) := by
  obtain ⟨b,W,D,hb,hw,hw',hreal,hD,hfull⟩ := signed_fejer_four_suffices hc hK
  refine ⟨b,W,D,hb,hw,hw',hreal,hD,?_⟩
  intro hfour
  apply hfull
  filter_upwards [hfour,eventually_ge_atTop (3:ℕ)] with N h hn
  intro inst he hl hg L k r T X hm
  simp_rw [signed_fejer_eq_crossed_difference W (2*r) N ⌊X⌋₊ hn X c L T]
  exact h inst he hl hg hm

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.pair_orientation_cross_product
#print axioms LiLiuRemoteSelberg.crossed_semiprime_window
#print axioms LiLiuRemoteSelberg.crossed_mass_nonneg
#print axioms LiLiuRemoteSelberg.crossed_mass_vanishes
#print axioms LiLiuRemoteSelberg.crossed_mass_diagonal_zero
#print axioms LiLiuRemoteSelberg.signed_fejer_as_crossed_mass
#print axioms LiLiuRemoteSelberg.crossed_part_nonneg
#print axioms LiLiuRemoteSelberg.signed_fejer_eq_crossed_difference
#print axioms LiLiuRemoteSelberg.crossed_semiprime_suffices
