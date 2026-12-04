import RemoteTentPairEntries
import RemoteTentPowerError
import ThetaShortIntervals

noncomputable section
open Finset
namespace LiLiuRemotePrefix

/-- Positive true-prime mass in a single (unprojected) residue. -/
def tentPrimeResidue (N A h n : ℕ) (a : Fin n) (v : ZMod N) : ℝ :=
  ∑ i∈range (n*(2*h)),if (A+i).Coprime N ∧ (A+i).Prime ∧ ((A+i:ℕ):ZMod N)=v then
    tentWeight h n a i*Real.log (A+i:ℕ) else 0

theorem prime_contrast_odd_part {N A h n : ℕ} (a : Fin n) (v : ZMod N) :
    primeContrastRow N A h n a v=(tentPrimeResidue N A h n a v-tentPrimeResidue N A h n a (-v))/2 := by
  simp only [primeContrastRow,tentPrimeResidue,tentWeight,Nat.cast_add]

/-- Only invertible residues can carry a term of the prime row. -/
theorem tent_prime_off_units {N A h n : ℕ} (a : Fin n) {v : ZMod N} (hv : ¬IsUnit v) :
    tentPrimeResidue N A h n a v=0 := by
  apply sum_eq_zero
  intro i _
  apply ite_eq_right
  rintro ⟨hc,_,he⟩
  exact hv (he ▸ (ZMod.unitOfCoprime (A+i) hc).isUnit)

/-- For nonnegative residue rows, the unsigned same-residue energy has a
lower bound from its total prime mass. Reflection is the particular
subtraction still needed for a lower bound of the odd trace. -/
theorem signed_trace_lower {N A h n : ℕ} [NeZero N] :
    let U := tentPrimeResidue N A h n
    let overlap := ∑ a : Fin n,∑ v : ZMod N,U a v*U a (-v)
    let massSq := ∑ a : Fin n,(∑ v : ZMod N,U a v)^2
    massSq ≤ (N.totient:ℝ)*(2*(∑ a : Fin n,∑ v : ZMod N,primeContrastRow N A h n a v^2)+overlap) := by
  classical
  intro U overlap massSq
  let S := (univ : Finset (ZMod N)).filter IsUnit
  have hc : S.card=N.totient := by
    rw [←ZMod.card_units_eq_totient N]
    let e : (ZMod N)ˣ ≃ {v : ZMod N // v∈S} :=
      { toFun := fun u => ⟨u,mem_filter.mpr ⟨mem_univ _,u.isUnit⟩⟩
        invFun := fun v => (mem_filter.mp v.property).2.unit
        left_inv := fun u => Units.ext (IsUnit.unit_spec _)
        right_inv := fun v => Subtype.ext (IsUnit.unit_spec ((mem_filter.mp v.property).2 : IsUnit (v:ZMod N))) }
    simpa only [Fintype.card_coe] using (Fintype.card_congr e).symm
  have row (a : Fin n) : (∑ v,U a v)^2 ≤ (N.totient:ℝ)*(∑ v,U a v^2) := by
    have he : (∑ v∈S,U a v)=∑ v,U a v := sum_subset (subset_univ _) (fun v _ hv =>
      tent_prime_off_units a (fun hh => hv (mem_filter.mpr ⟨mem_univ _,hh⟩)))
    have hcs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (U a)
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,hc,he] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left
      (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => sq_nonneg _)) (Nat.cast_nonneg _))
  have exactRow (a : Fin n) : (∑ v,U a v^2) =
      2*(∑ v,primeContrastRow N A h n a v^2)+(∑ v,U a v*U a (-v)) := by
    have hn : (∑ v : ZMod N,U a (-v)^2)=∑ v,U a v^2 :=
      Equiv.sum_comp (Equiv.neg (ZMod N)) (fun v => U a v^2)
    have ht (v : ZMod N) : 2*primeContrastRow N A h n a v^2+U a v*U a (-v)=
        (U a v^2+U a (-v)^2)/2 := by rw [prime_contrast_odd_part]; dsimp only [U]; ring
    rw [mul_sum,←sum_add_distrib]; simp_rw [ht]; rw [←sum_div,sum_add_distrib,hn]; ring
  have hres := sum_le_sum (s:=univ) (fun a _ => row a)
  simp_rw [exactRow] at hres
  rw [←mul_sum,sum_add_distrib,←mul_sum] at hres
  exact hres

/-- Summing over residues counts each admissible prime just once. -/
theorem tent_residue_mass {N A h n : ℕ} [NeZero N] (a : Fin n) :
    ∑ v : ZMod N,tentPrimeResidue N A h n a v =
       ∑ i∈range (n*(2*h)),if (A+i).Coprime N ∧ (A+i).Prime then
           tentWeight h n a i*Real.log (A+i:ℕ) else 0 := by
  classical
  unfold tentPrimeResidue
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases hp : (A+i).Coprime N ∧ (A+i).Prime
  · rw [ite_eq_left hp, sum_eq_single ((A+i:ℕ):ZMod N)]
    · exact ite_eq_left ⟨hp.1,hp.2,rfl⟩
    · intro v _ hv
      exact ite_eq_right (fun hh => hv hh.2.2.symm)
    · simp
  · rw [ite_eq_right hp]
    exact sum_eq_zero fun v _ => ite_eq_right (fun hh => hp ⟨hh.1,hh.2.1⟩)

/-- The middle half of the tent gives a lower bound for every
nonnegative arithmetic weight, including a single residue class. -/
theorem weighted_core_lower {A l n : ℕ} (hl : 0<l) (a : Fin n) (g : ℕ→ℝ) (hg : ∀ i,0 ≤ g i) :
    let s := a.val*(2*(2*l))
    (l:ℝ)*(∑ p∈Ioc (A+s+l) (A+s+3*l),g p) ≤
      ∑ i∈range (n*(2*(2*l))),tentWeight (2*l) n a i*g (A+i) := by
  classical
  intro s
  let I := Ioc (s+l) (s+3*l)
  have him : I.image (fun i => A+i)=Ioc (A+s+l) (A+s+3*l) := by
    ext p
    simp only [mem_image,I,mem_Ioc]
    constructor
    · rintro ⟨i,⟨_,_⟩,rfl⟩; omega
    · rintro ⟨_,_⟩; exact ⟨p-A,⟨by omega,by omega⟩,by omega⟩
  have hi : I ⊆ range (n*(2*(2*l))) := by
    intro i h
    have h₁ := (mem_Ioc.mp h).2
    have h₂ := Nat.mul_le_mul_right (2*(2*l)) a.isLt
    dsimp only [s] at h₁
    rw [Nat.succ_mul] at h₂
    exact mem_range.mpr (by omega)
  rw [←him,sum_image (fun _ _ _ _ he => Nat.add_left_cancel he),mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hi (fun i _ _ =>
    mul_nonneg (tent_height_and_support (by omega) a i).1 (hg _)))
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (tent_core_lower hl a (mem_Ioc.mp hi).1.le (mem_Ioc.mp hi).2) (hg _)

/-- The prime number theorem may be applied before odd projection. -/
theorem theta_core_le_mass {N A l n : ℕ} [NeZero N] (hNA : N ≤ A) (hl : 0<l) (a : Fin n) :
    let s := a.val*(2*(2*l))
    (l:ℝ)*(Chebyshev.theta (A+s+3*l:ℕ)-Chebyshev.theta (A+s+l:ℕ)) ≤
      ∑ v : ZMod N,tentPrimeResidue N A (2*l) n a v := by
  classical
  intro s
  let g (p : ℕ) : ℝ := if p.Prime then Real.log p else 0
  have hs := sum_Ioc_consecutive g (Nat.zero_le (A+s+l)) (show A+s+l ≤ A+s+3*l by omega)
  have ht : Chebyshev.theta (A+s+3*l:ℕ)-Chebyshev.theta (A+s+l:ℕ)=
      ∑ p∈Ioc (A+s+l) (A+s+3*l),g p := by
    simp only [Chebyshev.theta,Nat.floor_natCast,sum_filter]
    dsimp only [g] at hs ⊢
    linarith only [hs]
  rw [ht,tent_residue_mass]
  have hg (p : ℕ) : 0 ≤ g p := by
    dsimp only [g]; split_ifs with hp
    · exact Real.log_nonneg (by exact_mod_cast hp.one_le)
    · exact le_rfl
  apply (weighted_core_lower hl a g hg).trans
  apply sum_le_sum
  intro i _
  by_cases hp : (A+i).Prime
  · by_cases hc : (A+i).Coprime N
    · simp only [g,ite_eq_left hp,ite_eq_left (And.intro hc hp),le_refl]
    · have hz : i=0 := by
        by_contra! hi
        exact hc (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (NeZero.pos N) (by omega)))
      have hw : tentWeight (2*l) n a i=0 := by
        by_contra h
        have hh := (tent_height_and_support (by omega) a i).2.2 h
        omega
      simp [hw,hc]
  · simp [g,hp]

/-- On each sufficiently long central interval the unsigned row mass is
at least the square of the quarter length, uniformly in the modulus. -/
theorem eventually_tent_residue_mass :
    ∀ᶠ X : ℕ in Filter.atTop, ∀ {N A l n : ℕ} [NeZero N], N ≤ A → 0<l → ∀ a : Fin n,
      let s := a.val*(2*(2*l))
      (X:ℝ)/4 ≤ (A+s+l:ℕ) → (A+s+3*l:ℕ) ≤ 3*(X:ℝ)/4 →
      (X:ℝ)/(200*((max 1 ⌊(Real.log (X:ℝ))^2⌋₊ : ℕ):ℝ)) ≤ 2*(l:ℝ) →
      (l:ℝ)^2 ≤ ∑ v : ZMod N,tentPrimeResidue N A (2*l) n a v := by
  filter_upwards [LiLiuThetaShortIntervals.central_short_theta_mass] with X hX
  intro N A l n inst hNA hl a s hlo hhi hlen
  have he : (↑(A+s+3*l):ℝ)-(↑(A+s+l):ℝ)=2*(l:ℝ) := by push_cast; ring
  have ht := hX (A+s+l:ℕ) (A+s+3*l:ℕ) hlo hhi (he ▸ hlen)
  rw [he] at ht
  have hh := theta_core_le_mass hNA hl a
  change (l:ℝ)*(Chebyshev.theta (A+s+3*l:ℕ)-Chebyshev.theta (A+s+l:ℕ)) ≤ _ at hh
  exact (show (l:ℝ)^2 ≤ _ from by
    rw [pow_two]; apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _); linarith only [ht]).trans hh

/-- A common, explicit remote window for all the blocks. The parameter b
can be chosen after N, while the prime number theorem is uniform in b. -/
theorem explicit_window_trace :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ [NeZero N] (b : ℕ), 0<b →
      let k := max 1 ⌊(Real.log (N:ℝ))^2⌋₊
      let n := 4*k
      let l := b*N
      let A := 4*n*l
      let U := tentPrimeResidue N A (2*l) n
      let E : Matrix (ZMod N) (Fin n) ℝ := fun v a => primeContrastRow N A (2*l) n a v
      (n:ℝ)*(l:ℝ)^4 ≤ (N.totient:ℝ)*(2*(E.conjTranspose*E).trace+
          ∑ a : Fin n,∑ v : ZMod N,U a v*U a (-v)) := by
  classical
  obtain ⟨X₀,hX⟩ := Filter.eventually_atTop.mp eventually_tent_residue_mass
  filter_upwards [Filter.eventually_ge_atTop X₀,Filter.eventually_ge_atTop (1:ℕ)] with N hNX hN
  intro inst b hb k n l A U E
  have hk : 1 ≤ k := le_max_left ..
  have hn : 0<n := by dsimp only [n]; omega
  have hl : N ≤ l := Nat.le_mul_of_pos_left N hb
  have hnA : l ≤ A := Nat.le_mul_of_pos_left l (by omega : 0<4*n)
  let X := 16*n*l
  have hXn : N ≤ X := hl.trans (Nat.le_mul_of_pos_left l (by omega : 0<16*n))
  have hlog : Real.log (N:ℝ) ≤ Real.log (X:ℝ) :=
    Real.log_le_log (by exact_mod_cast hN) (by exact_mod_cast hXn)
  let K := max 1 ⌊(Real.log (X:ℝ))^2⌋₊
  have hK : k ≤ K := max_le_max le_rfl (Nat.floor_mono (pow_le_pow_left₀
    (Real.log_nonneg (by exact_mod_cast hN)) hlog 2))
  have hKr : 0<(K:ℝ) := by exact_mod_cast (show 0<K by omega)
  have nr : (n:ℝ) ≤ 4*(K:ℝ) := by exact_mod_cast (show n ≤ 4*K by dsimp only [n]; omega)
  have hxcast : (X:ℝ)=16*(n:ℝ)*l := by simp [X]
  have hgap : (X:ℝ)/(200*(K:ℝ)) ≤ 2*(l:ℝ) := by
    rw [hxcast,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right nr (Nat.cast_nonneg (α:=ℝ) l),
      mul_nonneg hKr.le (Nat.cast_nonneg (α:=ℝ) l)]
  have mass (a : Fin n) : (l:ℝ)^2 ≤ ∑ v : ZMod N,U a v := by
    apply hX X (hNX.trans hXn) (hl.trans hnA) (hN.trans hl) a _ _ hgap
    · push_cast
      rw [hxcast]
      dsimp only [A]
      push_cast
      nlinarith only [Nat.cast_nonneg (α:=ℝ) (a.val*(2*(2*l))),Nat.cast_nonneg (α:=ℝ) l]
    · have hs : a.val*(2*(2*l))+3*l ≤ 4*n*l := by
        have h := Nat.mul_le_mul_right (2*(2*l)) a.isLt
        rw [Nat.succ_mul] at h
        nlinarith only [h]
      have hm : A+a.val*(2*(2*l))+3*l ≤ 8*n*l := by dsimp only [A]; nlinarith only [hs]
      have hr : ((A+a.val*(2*(2*l))+3*l:ℕ):ℝ) ≤ 8*(n:ℝ)*l := by exact_mod_cast hm
      rw [hxcast]
      linarith only [hr,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Nat.cast_nonneg (α:=ℝ) l)]
  have hsum := sum_le_sum (s:=univ) (fun a _ => pow_le_pow_left₀ (sq_nonneg (l:ℝ)) (mass a) 2)
  simp only [←pow_mul,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hsum
  have htrace : (E.conjTranspose*E).trace=∑ a : Fin n,∑ v : ZMod N,primeContrastRow N A (2*l) n a v^2 := by
    apply sum_congr rfl
    intro a _
    change (∑ v,star (E v a)*E v a)=_
    simp only [star_trivial,E,pow_two]
  rw [htrace]
  exact hsum.trans signed_trace_lower

end LiLiuRemotePrefix
#print axioms LiLiuRemotePrefix.tent_prime_off_units
#print axioms LiLiuRemotePrefix.signed_trace_lower
#print axioms LiLiuRemotePrefix.tent_residue_mass
#print axioms LiLiuRemotePrefix.weighted_core_lower
#print axioms LiLiuRemotePrefix.theta_core_le_mass
#print axioms LiLiuRemotePrefix.eventually_tent_residue_mass
#print axioms LiLiuRemotePrefix.explicit_window_trace
