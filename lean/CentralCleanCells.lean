import CentralOddMass

noncomputable section
open Finset Filter MeasureTheory ArithmeticFunction LiLiuPositiveRank
namespace LiLiuCentralCleanCells

/-- The reflected residue contributes no von Mangoldt sample at dilation one. -/
def cleanCell (N r : ℕ) (i : Fin (2*r)) : Finset ℕ :=
  (mirrorPrimeCell N r i).filter (fun p => ¬ IsPrimePow (N-p))

private theorem location {N r p : ℕ} (hr : 0<r) {i : Fin (2*r)} (hp : p ∈ mirrorPrimeCell N r i) :
    p.Prime ∧ p ∈ Ico 1 N ∧ (p:ℝ)/N ∈ Set.Icc (3/8:ℝ) (5/8) ∧ p ≤ N-p := by
  obtain ⟨hab,pp,_,hlo,hhi⟩ := mem_filter.mp hp
  have hb := mem_range.mp hab
  have hn : 0<(N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hw := mirrorWidth_pos hr
  have hr' := Nat.cast_pos (α:=ℝ).mpr hr
  have hi : (i.val:ℝ)+1 ≤ 2*r := by exact_mod_cast i.isLt
  have hwid : (2*(r:ℝ))*mirrorWidth r = 1/8 := by unfold mirrorWidth; field_simp; ring
  dsimp [mirrorStart] at hlo hhi
  have lo : 3/8 ≤ (p:ℝ)/N := by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i.val) hw.le]
  have hi' : (p:ℝ)/N ≤ 1/2 := by nlinarith only [hhi,hw,hwid,mul_le_mul_of_nonneg_right hi hw.le]
  have hp2 : 2*p ≤ N := by exact_mod_cast (show 2*(p:ℝ) ≤ N by linarith [(div_le_iff₀ hn).mp hi'])
  exact ⟨pp,mem_Ico.mpr ⟨pp.one_lt.le,hb⟩,⟨lo,by linarith⟩,by omega⟩

private theorem log_two_le_weight {q : ℕ} (hq : IsPrimePow q) : Real.log 2 ≤ vonMangoldt q := by
  rw [vonMangoldt_apply,ite_eq_left hq]
  have hq1 : q ≠ 1 := fun h => not_isPrimePow_one (h ▸ hq)
  exact Real.log_le_log (by norm_num) (by exact_mod_cast (Nat.minFac_prime hq1).two_le)

/-- The loss separates genuine reflected pairs from higher reflected powers.
The estimate holds on every individual cell. -/
theorem local_cell_loss {N r : ℕ} (hN : 1≤N) (hr : 0<r) (i : Fin (2*r)) :
    (∑ p ∈ mirrorPrimeCell N r i, Real.log (p:ℝ)^2) -
      (∑ p ∈ cleanCell N r i, Real.log (p:ℝ)^2) ≤
      (∑ p ∈ mirrorPrimeCell N r i, (if p.Prime then Real.log p else 0)*
        (if (N-p).Prime then Real.log (N-p:ℕ) else 0)) + (Real.log N/Real.log 2)*(4*Real.sqrt N*(Real.log N)^2) := by
  classical
  let P := mirrorPrimeCell N r i
  let pair := fun p : ℕ => (if p.Prime then Real.log p else 0) *
    (if (N-p).Prime then Real.log (N-p:ℕ) else 0)
  let E := (Ico 1 N).filter (fun p : ℕ => ¬(p.Prime ∧ (N-p).Prime))
  let err := fun p : ℕ => vonMangoldt p * vonMangoldt (N-p)
  let c := Real.log N / Real.log 2
  have hn : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  have hlog := Real.log_nonneg (show 1≤(N:ℝ) by exact_mod_cast hN)
  have htwo : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hc : 0≤c := div_nonneg hlog htwo.le
  have hpnn (p : ℕ) : 0≤pair p := by dsimp [pair]; split_ifs <;> positivity
  have herr : (∑ p ∈ P, if p∈E then err p else 0) ≤ 4*Real.sqrt N*(Real.log N)^2 := by
    rw [← sum_filter]
    apply le_trans (sum_le_sum_of_subset_of_nonneg (fun p hp => (mem_filter.mp hp).2)
      (fun p _ _ => show 0≤err p from mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg)) ?_
    simpa only [one_mul,mul_one,E,err] using reflected_prime_power_error N hN (fun _ => 1) 1
      zero_le_one (fun _ _ => le_rfl)
  have point (p : ℕ) (hp : p∈P) : Real.log (p:ℝ)^2 -
      (if ¬ IsPrimePow (N-p) then Real.log (p:ℝ)^2 else 0) ≤
        pair p + c*(if p∈E then err p else 0) := by
    obtain ⟨pp,hb,_,hle⟩ := location hr hp
    have pl : 0≤Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast pp.one_lt.le)
    by_cases hpow : IsPrimePow (N-p)
    · simp only [not_true_eq_false, hpow, ite_false, sub_zero]
      by_cases qp : (N-p).Prime
      · have he : p∉E := fun h => (mem_filter.mp h).2 ⟨pp,qp⟩
        simp only [pair,ite_eq_left pp,ite_eq_left qp,ite_eq_right he,mul_zero,add_zero,pow_two]
        exact mul_le_mul_of_nonneg_left (Real.log_le_log (Nat.cast_pos.mpr pp.pos) (by exact_mod_cast hle)) pl
      · have he : p∈E := mem_filter.mpr ⟨hb,fun h => qp h.2⟩
        simp only [pair,ite_eq_left pp,ite_eq_right qp,mul_zero,zero_add,ite_eq_left he,err,vonMangoldt_apply_prime pp]
        have lp := Real.log_le_log (Nat.cast_pos.mpr pp.pos) (show (p:ℝ)≤N by exact_mod_cast (mem_Ico.mp hb).2.le)
        have hcost : Real.log (p:ℝ) ≤ c*vonMangoldt (N-p) := calc
          _ ≤ Real.log N := lp
          _ = c*Real.log 2 := (div_mul_cancel₀ _ htwo.ne').symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (log_two_le_weight hpow) hc
        nlinarith only [mul_le_mul_of_nonneg_left hcost pl]
    · rw [ite_eq_left hpow,sub_self]
      exact add_nonneg (hpnn _) (mul_nonneg hc (by split_ifs <;> positivity))
  change _ - (∑ p ∈ P.filter _, _) ≤ _
  rw [sum_filter,← sum_sub_distrib]
  apply (sum_le_sum point).trans
  rw [sum_add_distrib,← mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left herr hc)

/-- The global frozen pair mass bounds the loss on every one of the cells. -/
theorem cell_loss {N r : ℕ} (hN : 1≤N) (hr : 0<r) (i : Fin (2*r)) :
    (∑ p ∈ mirrorPrimeCell N r i, Real.log (p:ℝ)^2) -
      (∑ p ∈ cleanCell N r i, Real.log (p:ℝ)^2) ≤
      trueCentralMass N * N + (Real.log N/Real.log 2)*(4*Real.sqrt N*(Real.log N)^2) := by
  let P := mirrorPrimeCell N r i
  let pair := fun p : ℕ => (if p.Prime then Real.log p else 0) *
    (if (N-p).Prime then Real.log (N-p:ℕ) else 0)
  have hn : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  have hpnn (p : ℕ) : 0≤pair p := by dsimp [pair]; split_ifs <;> positivity
  have hpairs : ∑ p ∈ P, pair p ≤ trueCentralMass N*N := by
    unfold trueCentralMass
    rw [div_mul_cancel₀ _ hn.ne']
    apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => hpnn p)
    intro p hp
    obtain ⟨_,hb,hw,_⟩ := location hr hp
    exact mem_filter.mpr ⟨hb,hw⟩
  exact (local_cell_loss hN hr i).trans (add_le_add hpairs le_rfl)

/-- Under the frozen small mass assumption, deleting every prime whose
reflection is a prime power costs an arbitrarily small fraction in each cell. -/
theorem eventually_clean_fraction {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*singularSeries N/(32*k) →
      ∀ r : ℕ, 0<r → r≤k → ∀ i : Fin (2*r),
        (1-ε)*(∑ p ∈ mirrorPrimeCell N r i, Real.log (p:ℝ)^2) ≤
          ∑ p ∈ cleanCell N r i, Real.log (p:ℝ)^2 := by
  let A := ∫ u : ℝ, mirrorProfile u^2
  have hA : 0<A := mirror_mass_pos
  have ht : 0<Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [LiLiuCentralOddMass.eventually_prime_cell_mass,
    singularSeries_sublog (ε/(8*A)) (by positivity),
    eventual_power_budget 1 (ε*Real.log 2/8) zero_lt_one (by positivity),
    eventually_ge_atTop (2:ℕ)] with N base sig pow hN
  intro k hm r hr hrk i
  let L := Real.log N
  have hn : 0<(N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hl : 0≤L := Real.log_nonneg (by exact_mod_cast (show 1≤N by omega))
  have hk : 0<(k:ℝ) := Nat.cast_pos.mpr (hr.trans_le hrk)
  have hR : 0<(r:ℝ) := Nat.cast_pos.mpr hr
  have rk : (r:ℝ)≤k := by exact_mod_cast hrk
  have sig' : A*singularSeries N ≤ ε*L/8 := calc
    _ ≤ A*((ε/(8*A))*L) := mul_le_mul_of_nonneg_left sig hA.le
    _ = _ := by field_simp [hA.ne']
  have hm' : trueCentralMass N*N ≤ (ε*L/8)/(32*(k:ℝ))*N :=
    mul_le_mul_of_nonneg_right (hm.trans (div_le_div_of_nonneg_right sig' (by positivity))) hn.le
  change 4*(8*(k:ℝ)/1)*Real.sqrt N*L^2 ≤ (ε*Real.log 2/8)*N/4 at pow
  have pow' : (L/Real.log 2)*(4*Real.sqrt N*L^2) ≤ (ε*L/8)/(32*(k:ℝ))*N := by
    have H := mul_le_mul_of_nonneg_right pow hl
    field_simp [ht.ne',hk.ne']
    nlinarith only [H]
  have price : (ε*L/8)/(32*(k:ℝ))*N + (ε*L/8)/(32*(k:ℝ))*N ≤
      ε*((L/8)*mirrorWidth r*N) := calc
    _ = (ε*L*N/128)/(k:ℝ) := by ring
    _ ≤ (ε*L*N/128)/(r:ℝ) := div_le_div_of_nonneg_left (by positivity) hR rk
    _ = _ := by unfold mirrorWidth; ring
  have b := (le_div_iff₀ hn).mp (base r hr hrk i)
  have loss := (cell_loss (N:=N) (by omega) hr i).trans ((add_le_add hm' pow').trans
    (price.trans (mul_le_mul_of_nonneg_left b hε.le)))
  linarith only [loss]

/-- Even after removing reflected prime powers, every cell has at least
N/(256 r log N) distinct reduced prime residues. -/
theorem eventually_clean_card :
    ∀ᶠ N : ℕ in atTop, let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*singularSeries N/(32*k) →
      ∀ r : ℕ, 0<r → r≤k → ∀ i : Fin (2*r),
        (N:ℝ)/(256*(r:ℝ)*Real.log N) ≤ ((cleanCell N r i).card:ℝ) := by
  filter_upwards [eventually_clean_fraction (ε:=1/2) (by norm_num),
    LiLiuCentralOddMass.eventually_prime_cell_mass,eventually_ge_atTop (2:ℕ)] with N fraction base hN
  intro k hm r hr hrk i
  have hn : 0<(N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hl : 0<Real.log N := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hR : 0<(r:ℝ) := Nat.cast_pos.mpr hr
  have b := (le_div_iff₀ hn).mp (base r hr hrk i)
  have loss := fraction hm r hr hrk i
  have upper : (∑ p ∈ cleanCell N r i, Real.log (p:ℝ)^2) ≤
      (cleanCell N r i).card*(Real.log N)^2 := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum fun p hp => ?_
    obtain ⟨pp,hpN,_,_⟩ := location hr (mem_filter.mp hp).1
    exact pow_le_pow_left₀ (Real.log_nonneg (by exact_mod_cast pp.one_lt.le))
      (Real.log_le_log (Nat.cast_pos.mpr pp.pos) (by exact_mod_cast (mem_Ico.mp hpN).2.le)) 2
  have low : (Real.log N/8)*mirrorWidth r*N/2 ≤ (cleanCell N r i).card*(Real.log N)^2 := by
    linarith only [b,loss,upper]
  rw [mirrorWidth] at low
  field_simp at low
  apply (div_le_iff₀ (by positivity)).mpr
  linarith only [low]

end LiLiuCentralCleanCells

#print axioms LiLiuCentralCleanCells.cell_loss
#print axioms LiLiuCentralCleanCells.eventually_clean_fraction
#print axioms LiLiuCentralCleanCells.eventually_clean_card
