import CentralCleanCells
import CentralOddSamples

noncomputable section
open Finset Filter MeasureTheory ArithmeticFunction LiLiuPositiveRank
open LiLiuResidueSquares LiLiuCentralOddSamples GoldbachSpectral435 ConditionalGoldbach
namespace LiLiuCentralCleanCells

private theorem prime_sample {N p : ℕ} [NeZero N] (hb : p<N) (hc : p.Coprime N) (f : ℝ→ℝ) :
    residueSample N N f p = sampleValue N p f := by
  unfold residueSample
  rw [sum_eq_single_of_mem p (mem_range.mpr hb),ite_eq_left ⟨hc,rfl⟩]
  intro m hm hmp
  apply ite_eq_right
  intro h
  exact hmp (by simpa only [ZMod.val_natCast_of_lt (mem_range.mp hm),ZMod.val_natCast_of_lt hb]
    using congrArg ZMod.val h.2)

/-- On this subset of primes the odd sample is exactly the positive-residue sample,
for every coefficient vector. -/
theorem oddSample_on_clean {N r p : ℕ} [NeZero N] {i : Fin (2*r)}
    (hp : p ∈ cleanCell N r i) (x : Fin (2*r)→ℝ) :
    oddSampleMap N r x p = Real.log p*mirrorTest r x ((p:ℝ)/N)/Real.sqrt N := by
  obtain ⟨hcell,hpow⟩ := mem_filter.mp hp
  obtain ⟨hpn,pp,hc,_⟩ := mem_filter.mp hcell
  have hb := mem_range.mp hpn
  have hp0 := pp.pos
  have hneg : (↑(N-p:ℕ):ZMod N) = -(p:ZMod N) := by simp [Nat.cast_sub hb.le]
  rw [oddSampleMap_apply,prime_sample hb hc,←hneg,prime_sample (by omega)
    ((Nat.coprime_self_sub_left hb.le).mpr hc)]
  simp only [sampleValue,mangoldt,vonMangoldt_apply_prime pp,
    vonMangoldt_eq_zero_iff.mpr hpow,zero_mul,zero_div,sub_zero]

/-- The actual odd sample has a lower frame bound in each individual cell,
even when only residues with zero reflected sample are read. -/
theorem eventually_clean_odd_energy {ε : ℝ} (hε : 0<ε) (hε₁ : ε≤1) :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*k) →
      ∀ r : ℕ, 0<r → r≤k → ∀ (i : Fin (2*r)) (x : Fin (2*r)→ℝ),
        (1-ε)*mirrorDiagonalConstant*(Real.log N/8)*(x i)^2 ≤
          ∑ p ∈ cleanCell N r i, (oddSampleMap N r x p)^2 := by
  filter_upwards [eventually_clean_fraction hε,LiLiuCentralOddMass.eventually_prime_cell_mass,
    eventually_ge_atTop (2:ℕ)] with N clean base hN
  intro inst k hm r hr hrk i x
  have hn : 0<(N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hw := mirrorWidth_pos hr
  let b := (x i)^2*(mirrorDiagonalConstant/mirrorWidth r)
  have hb : 0≤b := mul_nonneg (sq_nonneg _) (div_nonneg mirrorDiagonalConstant_pos.le hw.le)
  have retained := (mul_le_mul_of_nonneg_left ((le_div_iff₀ hn).mp (base r hr hrk i))
    (sub_nonneg.mpr hε₁)).trans (clean hm r hr hrk i)
  calc
    _ = (1-ε)*((Real.log N/8)*mirrorWidth r*N)*(b/N) := by dsimp [b]; field_simp
    _ ≤ (∑ p ∈ cleanCell N r i, Real.log (p:ℝ)^2)*(b/N) :=
      mul_le_mul_of_nonneg_right retained (div_nonneg hb hn.le)
    _ ≤ _ := by
      rw [sum_mul]
      apply sum_le_sum fun p hp => ?_
      have pt := mirrorTest_sq_ge_on_plateau hr x i (mem_filter.mp (mem_filter.mp hp).1).2.2.2
      rw [oddSample_on_clean hp,div_pow,mul_pow,Real.sq_sqrt hn.le]
      calc
        _ = (Real.log p)^2*b/N := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left pt (sq_nonneg _)) hn.le

private theorem bump_on_clean {N r p : ℕ} {i : Fin (2*r)} (hr : 0<r) (hp : p∈cleanCell N r i)
    (x : Fin (2*r)→ℝ) :
    let u := (p:ℝ)/N
    mirrorTest r x u = x i*mirrorBump r i u ∧
      Real.sqrt (mirrorDiagonalConstant/mirrorWidth r) ≤ mirrorBump r i u := by
  intro u
  have hw := mirrorWidth_pos hr
  have hu : u ∈ Set.Ioc (mirrorStart r i+mirrorWidth r/4)
      (mirrorStart r i+3*mirrorWidth r/4) := (mem_filter.mp (mem_filter.mp hp).1).2.2.2
  have hl : Real.exp (-16/3) ≤ mirrorCell r i u := by
    apply mirrorProfile_plateau
    exact ⟨(le_div_iff₀ hw).mpr (by linarith [hu.1]),(div_le_iff₀ hw).mpr (by linarith [hu.2])⟩
  have pos := (Real.exp_pos _).trans_le hl
  have hz : mirrorCell r i (1-u)=0 := by
    by_contra h
    linarith [(mirrorCell_left hr h).2,(mirrorCell_left hr pos.ne').2]
  have hd : 0<2*mirrorWidth r*(∫ u : ℝ,mirrorProfile u^2) := mul_pos (by positivity) mirror_mass_pos
  have hb : 0 < mirrorBump r i u := by
    unfold mirrorBump
    rw [hz,add_zero]
    exact div_pos pos (Real.sqrt_pos.mpr hd)
  constructor
  · apply Finset.sum_eq_single i
    · intro j _ hji
      have hzero : mirrorBump r j u=0 := by
        by_contra h
        exact hji (mirrorBump_unique hr h hb.ne')
      simp [hzero]
    · simp
  · apply (Real.sqrt_le_iff).mpr ⟨hb.le,?_⟩
    rw [mirrorBump,hz,add_zero,div_pow,Real.sq_sqrt hd.le,mirrorDiagonalConstant,div_div,
      mul_right_comm 2 (∫ u : ℝ,mirrorProfile u^2)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le hl 2) hd.le

theorem mul_oddSample_nonneg {N r p : ℕ} [NeZero N] {i : Fin (2*r)}
    (hr : 0<r) (hp : p∈cleanCell N r i) (x : Fin (2*r)→ℝ) :
    0 ≤ x i*oddSampleMap N r x p := by
  obtain ⟨ht,hb⟩ := bump_on_clean hr hp x
  have pp := (mem_filter.mp (mem_filter.mp hp).1).2.1
  have hl : 0≤Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast pp.one_le)
  rw [oddSample_on_clean hp,ht]
  have h := div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg (x i)) hl)
    ((Real.sqrt_nonneg _).trans hb)) (Real.sqrt_nonneg (N:ℝ))
  convert h using 1; ring

/-- The signs agree throughout each retained cell. Even the sum before
squaring has a uniform lower bound, in the sign of the corresponding coefficient. -/
theorem eventually_clean_signed_sum :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*k) →
      ∀ r : ℕ, 0<r → r≤k → ∀ (i : Fin (2*r)) (x : Fin (2*r)→ℝ),
        (Real.sqrt (mirrorDiagonalConstant/mirrorWidth r)/Real.sqrt N)*
          (mirrorWidth r*N/16)*(x i)^2 ≤ x i * ∑ p ∈ cleanCell N r i, oddSampleMap N r x p := by
  filter_upwards [eventually_clean_fraction (ε:=1/2) (by norm_num),
    LiLiuCentralOddMass.eventually_prime_cell_mass,eventually_ge_atTop (2:ℕ)] with N clean base hN
  intro inst k hm r hr hrk i x
  have hn : 0<(N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hl : 0<Real.log N := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  let B := Real.sqrt (mirrorDiagonalConstant/mirrorWidth r)
  let m := ∑ p ∈ cleanCell N r i, Real.log (p:ℝ)
  have logs : (∑ p ∈ cleanCell N r i, Real.log (p:ℝ)^2) ≤ Real.log N*m := by
    dsimp [m]
    rw [mul_sum]
    apply sum_le_sum fun p hp => ?_
    obtain ⟨hb,pp,_,_⟩ := mem_filter.mp (mem_filter.mp hp).1
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr pp.pos)
      (by exact_mod_cast (mem_range.mp hb).le)) (Real.log_nonneg (by exact_mod_cast pp.one_lt.le))
  have mass : mirrorWidth r*N/16 ≤ m := by
    apply (mul_le_mul_iff_right₀ hl).mp
    linarith only [(le_div_iff₀ hn).mp (base r hr hrk i),clean hm r hr hrk i,logs]
  have hcost : 0≤(B/Real.sqrt N)*(x i)^2 := mul_nonneg (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (sq_nonneg _)
  calc
    _ = ((B/Real.sqrt N)*(x i)^2)*(mirrorWidth r*N/16) := by ring
    _ ≤ ((B/Real.sqrt N)*(x i)^2)*m := mul_le_mul_of_nonneg_left mass hcost
    _ ≤ _ := by
      dsimp [m]
      rw [mul_sum,mul_sum]
      apply sum_le_sum fun p hp => ?_
      obtain ⟨eq,bnd⟩ := bump_on_clean hr hp x
      rw [oddSample_on_clean hp,eq]
      have pp := (mem_filter.mp (mem_filter.mp hp).1).2.1
      have lp : 0≤Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast pp.one_lt.le)
      have step := mul_le_mul_of_nonneg_right bnd
        (div_nonneg (mul_nonneg (sq_nonneg (x i)) lp) (Real.sqrt_nonneg (N:ℝ)))
      convert step using 1 <;> ring

end LiLiuCentralCleanCells

#print axioms LiLiuCentralCleanCells.oddSample_on_clean
#print axioms LiLiuCentralCleanCells.eventually_clean_odd_energy
#print axioms LiLiuCentralCleanCells.eventually_clean_signed_sum
