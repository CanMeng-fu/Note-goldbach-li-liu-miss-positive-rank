import RemotePeriodicPrimeBands
import RemotePrunedPrimeForm
import FrozenLargePrimeBoundedRank

noncomputable section
open Filter Finset MeasureTheory LiLiuPositiveRank LiLiuFrozenReduction
open scoped Topology

namespace LiLiuRemoteSelberg

private theorem codim_inf_bound {r : ℕ} (U V : Submodule ℂ (EuclideanSpace ℂ (Fin r))) :
    (Module.finrank ℂ (_ ⧸ U ⊓ V):ℝ) ≤
        (Module.finrank ℂ (_ ⧸ U):ℝ)+Module.finrank ℂ (_ ⧸ V) := by
  have h₁ := U.finrank_sup_add_finrank_inf_eq V
  have h₂ := (U ⊔ V).finrank_le
  have h₃ := U.finrank_quotient_add_finrank
  have h₄ := V.finrank_quotient_add_finrank
  have h₅ := (U ⊓ V).finrank_quotient_add_finrank
  exact_mod_cast (by omega : Module.finrank ℂ (_ ⧸ U ⊓ V) ≤
    Module.finrank ℂ (_ ⧸ U)+Module.finrank ℂ (_ ⧸ V))

/-- Removing three complete periodic unions costs an arbitrarily small fraction
of the rank, with any prescribed power saving, uniformly in the common height. -/
theorem eventually_periodic_prime_error {c θ : ℝ} (hc : 0<c) (hθ : 0<θ) :
    ∃ h : ℝ, 0<h ∧ ∀ D A : ℝ, 1≤D → 0≤A →
      ∀ᶠ N : ℕ in atTop, let L := Real.log N
        let r := 2*max 1 ⌊L^2⌋₊
        ∀ x₀ x₁ x₂ : ℝ, ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
          (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ U):ℝ) ≤ θ*r ∧
          ∀ z ∈ U, ∀ v : ℝ, let s := fun j : Fin r => shiftPoint c L v j
            |largePrimeFarOffDiagonal N 0 D s z -
              prunedPrimeForm N D s z (fun n => periodicLogBand c L x₀ h n ∨
                periodicLogBand c L x₁ h n ∨ periodicLogBand c L x₂ h n)| ≤
                Real.exp (-A*L)*‖z‖^2 := by
  obtain ⟨h,hh,hband⟩ := eventually_periodic_grid_synthesis hc (show 0<θ/3 by positivity)
  refine ⟨h,hh,?_⟩
  intro D A hD hA
  let B := D+A+1
  have hB : 0<B := by dsimp [B]; linarith
  let C := 8*(Real.log 4+4)^2
  have hC : 0<C := by dsimp [C]; positivity
  have hlim : Tendsto (fun x : ℝ => x^4*Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hband B hB, eventually_twice_frozen_rank_le,hl.eventually_gt_atTop 0,
    hl.eventually (hlim.eventually_le_const (show 0<1/(4*C) by positivity))]
    with N hcoeff hr hL hsmall
  intro L r x₀ x₁ x₂
  obtain ⟨U,hU,hub⟩ := hcoeff x₀
  obtain ⟨V,hV,hvb⟩ := hcoeff x₁
  obtain ⟨W,hW,hwb⟩ := hcoeff x₂
  refine ⟨U ⊓ (V ⊓ W),?_,?_⟩
  · change (Module.finrank ℂ (_ ⧸ U):ℝ)≤θ/3*(r:ℝ) at hU
    change (Module.finrank ℂ (_ ⧸ V):ℝ)≤θ/3*(r:ℝ) at hV
    change (Module.finrank ℂ (_ ⧸ W):ℝ)≤θ/3*(r:ℝ) at hW
    linarith only [codim_inf_bound U (V ⊓ W),codim_inf_bound V W,hU,hV,hW]
  intro z hz v s
  change 0<L at hL
  change (r:ℝ)≤2*L^2 at hr
  change L^4*Real.exp (-L) ≤ 1/(4*C) at hsmall
  let X := Real.exp (D*L)
  have hX : 1<X := Real.one_lt_exp_iff.mpr (mul_pos (by linarith) hL)
  have hs (j : Fin r) : 0≤(s j).re := (div_pos hc hL).le.trans_eq (by simp [s,shiftPoint,ConditionalGoldbach.line])
  have herr := prunedPrimeForm_error (B:=B) (L:=L) hX s hs z
    (fun n => periodicLogBand c L x₀ h n ∨ periodicLogBand c L x₁ h n ∨ periodicLogBand c L x₂ h n)
    (fun n hn hpn => hpn.elim (hub z hz.1 v X hX n (mem_Icc.mp hn).1)
      (Or.rec (hvb z hz.2.1 v X hX n (mem_Icc.mp hn).1) (hwb z hz.2.2 v X hX n (mem_Icc.mp hn).1)))
  have hround : (⌊X⌋₊:ℝ)≤X := Nat.floor_le (Real.exp_pos _).le
  have hsr := pow_le_pow_left₀ (Nat.cast_nonneg r : (0:ℝ) ≤ r) hr 2
  have hmajor := mul_le_mul (mul_le_mul_of_nonneg_right hsr (Real.exp_pos (-B*L)).le) hround
    (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  have hmerge : Real.exp (-B*L)*X = Real.exp (-A*L)*Real.exp (-L) := by
    dsimp only [X,B]
    rw [←Real.exp_add,←Real.exp_add]
    congr 1
    ring
  have hbound : C*(2*L^2)^2*Real.exp (-B*L)*X ≤ Real.exp (-A*L) := by
    have ht := (le_div_iff₀ (show 0<4*C by positivity)).mp hsmall
    have hh' := mul_le_mul_of_nonneg_left ht (Real.exp_pos (-A*L)).le
    rw [mul_assoc _ (Real.exp _) X,hmerge]
    linarith only [hh']
  change _ ≤ C*(r:ℝ)^2*Real.exp (-B*L)*⌊X⌋₊*‖z‖^2 at herr
  apply herr.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left hmajor hC.le,hbound]

/-- The highest strip is absent when the centre equals the logarithm of the cutoff. -/
theorem log_below_pruned_cutoff {c L D h : ℝ} {n : ℕ} (hx : Real.log n≤D*L)
    (hn : ¬ periodicLogBand c L (D*L) h n) :
    Real.log n < (D-h)*L := by
  by_contra! hf
  apply hn
  refine ⟨0,?_⟩
  simp only [Int.cast_zero,zero_mul,sub_zero]
  rw [abs_of_nonpos (sub_nonpos.mpr hx)]
  linarith only [hf]

/-- All three centres can be chosen afresh for each modulus. The surviving form
has the original Selberg weights and only pairs outside all translated bands. -/
def PrunedPrimeFloor (c K D h : ℝ) (N k : ℕ) : Prop :=
  let L := Real.log N
  let r := 2*k
  ∃ x₀ x₁ x₂ v : ℝ, |v|≤K*L ∧ ∃ V : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
    (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ V):ℝ) ≤ (r:ℝ)/16 ∧ ∀ z ∈ V,
      -(modelGain c/64)*L^2*‖z‖^2 ≤ prunedPrimeForm N D (fun j : Fin r => shiftPoint c L v j) z
        (fun n => periodicLogBand c L x₀ h n ∨ periodicLogBand c L x₁ h n ∨ periodicLogBand c L x₂ h n)

theorem pruned_prime_floor_suffices_given {c K : ℝ} (hc : 1<c) (_hK : 0≤K)
    (D : ℝ) (hD : 1≤D)
    (hcrit : (∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
      frozenLocalGRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*singularSeries N/(32*(k:ℝ)) →
        BoundedLargePrimeFloor c K D N k) → Goal) :
    ∃ h : ℝ, 0<h ∧ ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
      frozenLocalGRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*singularSeries N/(32*(k:ℝ)) →
        PrunedPrimeFloor c K D h N k) → Goal) := by
  have hc' := zero_lt_one.trans hc
  obtain ⟨h,hh,herr⟩ := eventually_periodic_prime_error hc' (show 0<(1/16:ℝ) by norm_num)
  refine ⟨h,hh,?_⟩
  intro hfloor
  apply hcrit
  let g := modelGain c
  have hg : 0<g := modelGain_pos hc'
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hfloor,herr D 0 hD le_rfl,hl.eventually_ge_atTop (max 1 (64/g))]
    with N hf happrox hlarge
  intro inst he hex hgrh k hm
  let L := Real.log N
  let r := 2*k
  obtain ⟨x₀,x₁,x₂,v,hv,V,hV,hlow⟩ := hf inst he hex hgrh hm
  obtain ⟨U,hU,hu⟩ := happrox x₀ x₁ x₂
  refine ⟨v,hv,V ⊓ U,?_,?_⟩
  · change (Module.finrank ℂ (_ ⧸ V):ℝ)≤(r:ℝ)/16 at hV
    change (Module.finrank ℂ (_ ⧸ U):ℝ)≤1/16*(r:ℝ) at hU
    change (Module.finrank ℂ (_ ⧸ V ⊓ U):ℝ)≤(r:ℝ)/8
    linarith only [codim_inf_bound V U,hV,hU]
  · intro z hz
    let s := fun j : Fin r => shiftPoint c L v j
    change max 1 (64/g) ≤ L at hlarge
    have hL := (le_max_left ..).trans hlarge
    have hscale := (div_le_iff₀ hg).mp ((le_max_right ..).trans hlarge)
    have hprice : 1≤g/64*L^2 := by
      nlinarith only [hscale,mul_nonneg hg.le (mul_nonneg (sub_nonneg.mpr hL) (by linarith : 0≤L))]
    have hgap := (abs_le.mp (hu z hz.2 v)).1
    simp only [neg_zero,zero_mul,Real.exp_zero,one_mul] at hgap
    have hrest := hlow z hz.1
    let P := fun n => periodicLogBand c L x₀ h n ∨ periodicLogBand c L x₁ h n ∨ periodicLogBand c L x₂ h n
    change -(g/64)*L^2*‖z‖^2 ≤ prunedPrimeForm N D s z P at hrest
    change -(‖z‖^2) ≤ largePrimeFarOffDiagonal N 0 D s z-prunedPrimeForm N D s z
      P at hgap
    change -(g/32)*L^2*‖z‖^2 ≤ largePrimeFarOffDiagonal N 0 D s z
    linarith only [hrest,hgap,mul_le_mul_of_nonneg_right hprice (sq_nonneg ‖z‖)]

theorem pruned_prime_floor_suffices {c K : ℝ} (hc : 1<c) (hK : 0≤K) :
    ∃ D h : ℝ, 1≤D ∧ 0<h ∧ ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
      frozenLocalGRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*singularSeries N/(32*(k:ℝ)) →
        PrunedPrimeFloor c K D h N k) → Goal) := by
  obtain ⟨D,hD,hcrit⟩ := bounded_large_prime_floor_suffices hc hK
  obtain ⟨h,hh,hpruned⟩ := pruned_prime_floor_suffices_given hc hK D hD hcrit
  exact ⟨D,h,hD,hh,hpruned⟩

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_periodic_prime_error
#print axioms LiLiuRemoteSelberg.log_below_pruned_cutoff
#print axioms LiLiuRemoteSelberg.pruned_prime_floor_suffices
#print axioms LiLiuRemoteSelberg.pruned_prime_floor_suffices_given
