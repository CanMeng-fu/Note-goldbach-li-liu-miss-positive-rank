import FrozenBoundedHeightRank
import RemoteLargePrimeFarTransfer

noncomputable section
open Filter Finset MeasureTheory LiLiuPositiveRank LiLiuFrozenReduction LiLiuKernelIndex
open scoped Topology ComplexConjugate

namespace LiLiuRemoteSelberg

/-- A lower bound on all distinct prime pairs above the tiny-prime threshold,
at one bounded common translation that may depend on the modulus. -/
def BoundedLargePrimeFloor (c K D : ℝ) (N k : ℕ) : Prop :=
  let L := Real.log N
  let r := 2*k
  ∃ v : ℝ, |v|≤K*L ∧ ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
    (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ U):ℝ) ≤ (r:ℝ)/8 ∧ ∀ z ∈ U,
      -(modelGain c/32)*L^2*‖z‖^2 ≤ largePrimeFarOffDiagonal N 0 D
        (fun j : Fin r => shiftPoint c L v j) z

theorem bounded_large_prime_floor_suffices_given {c K : ℝ} (hc : 1<c) (hK : 0≤K)
    (D : ℝ) (hD : 1≤D)
    (hcrit : (∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
      frozenLocalGRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*singularSeries N/(32*(k:ℝ)) →
        BoundedPrimePairFloor 1 c K D N k) → Goal) :
    (∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
      frozenLocalGRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*singularSeries N/(32*(k:ℝ)) →
        BoundedLargePrimeFloor c K D N k) → Goal := by
  have hc0 := zero_lt_one.trans hc
  let g := modelGain c
  have hg : 0<g := modelGain_pos hc0
  let θ : ℝ := 1/16
  have hθ : 0<θ := by norm_num [θ]
  let η := g/32
  have hη : 0<η := by dsimp [η]; positivity
  let K' := 4*Real.pi*c+K
  have hK' : 0 ≤ K' := by dsimp [K']; positivity
  intro hb
  apply hcrit
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hb,eventually_largePrime_far_transfer hD zero_lt_one (by norm_num) hc0 hK' hθ hη,
    eventually_low_sifted_mass zero_lt_one (by norm_num) (show 0<θ*η/4 by positivity),
    eventually_twice_frozen_rank_le,hlog.eventually_ge_atTop 1,eventually_ge_atTop (4:ℕ)]
    with N hfull hfar hmass hrange hL1 hN
  intro inst he hlarge hgrh
  dsimp only
  intro hm
  let L := Real.log N
  let k := max 1 ⌊L^2⌋₊
  let r := 2*k
  let H := lowPowerMax N 1
  let X := Real.exp (D*L)
  change 1 ≤ L at hL1
  have hL : 0<L := zero_lt_one.trans_le hL1
  have hX : 1<X := Real.one_lt_exp_iff.mpr (mul_pos (by linarith) hL)
  have hH : 1≤H := Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow hL1 (zero_le_one : (0:ℝ) ≤ 1))
  have hr : (r:ℝ)≤2*L^2 := hrange
  obtain ⟨v,hv,U,hU,ef⟩ := hfull inst he hlarge hgrh hm
  let p := fun j : Fin r => shiftPoint c L v j
  let t := fun j : Fin r => gridHeight c L j+v
  have ht (j : Fin r) : |t j| ≤ K'*L := shift_height_bound hc0 hL hr hv j
  have hs (j : Fin r) : 0 ≤ (p j).re := by
    have hr' (x y : ℝ) : (ConditionalGoldbach.line x y).re=x := by simp [ConditionalGoldbach.line]
    change 0 ≤ (ConditionalGoldbach.line (c/L) (t j)).re
    rw [hr']
    exact (div_pos hc0 hL).le
  obtain ⟨V,hV,eV⟩ := hfar inst he hgrh H hH le_rfl r t ht
  let mask (n m : ℕ) : ℂ := if largePrimeAt N n ∧ largePrimeAt N m then 1 else 0
  have hmask (n m : ℕ) : ‖mask n m‖ ≤ 1 := by dsimp [mask]; split <;> simp
  have hscale : 0<η*L^2 := by positivity
  obtain ⟨W,hW,eW⟩ := masked_low_offDiagonal_of_mass hX hscale p hs mask hmask (hmass he H hH le_rfl)
  have hWcod : (Module.finrank ℂ (_ ⧸ W):ℝ) ≤ (r:ℝ)*θ := by
    apply (mul_le_mul_iff_left₀ hscale).mp
    exact hW.trans_eq (by dsimp only [L]; ring)
  refine ⟨v,hv,(U ⊓ V) ⊓ W,?_,?_⟩
  · have hfin := U.finrank_quotient_add_finrank
    rw [finrank_euclideanSpace_fin] at hfin
    have hfin' : (Module.finrank ℂ (_ ⧸ U):ℝ)+Module.finrank ℂ U = (r:ℝ) := by exact_mod_cast hfin
    have h₁ := finrank_intersect_loss U V
    have h₂ := finrank_intersect_loss (U ⊓ V) W
    have h₁' : (Module.finrank ℂ U:ℝ) ≤ (Module.finrank ℂ (U ⊓ V : Submodule ℂ _):ℝ)
        +Module.finrank ℂ (_ ⧸ V) := by exact_mod_cast h₁
    have h₂' : (Module.finrank ℂ (U ⊓ V : Submodule ℂ _):ℝ) ≤
        (Module.finrank ℂ ((U ⊓ V) ⊓ W : Submodule ℂ _):ℝ)+Module.finrank ℂ (_ ⧸ W) := by exact_mod_cast h₂
    have hfloor := Nat.floor_le (show 0≤(r:ℝ)/4 by positivity)
    have hrk : (r:ℝ) = 2*(k:ℝ) := by dsimp only [r]; push_cast; rfl
    change (Module.finrank ℂ (_ ⧸ U):ℝ) ≤ (r:ℝ)/8 at hU
    dsimp only [θ] at hV hWcod
    exact_mod_cast (show (k:ℝ)+⌊(r:ℝ)/4⌋₊ ≤ (Module.finrank ℂ ((U ⊓ V) ⊓ W : Submodule ℂ _):ℝ)
      by linarith only [hU,hV,hWcod,hfin',h₁',h₂',hfloor,hrk])
  · intro z hz
    have hfull' := ef z hz.1.1
    have hfar' := (abs_le.mp (eV z hz.1.2)).1
    have hlow := (abs_le.mp (eW z hz.2)).2
    change -(g/32)*L^2*‖z‖^2 ≤ largePrimeFarOffDiagonal N 0 D p z at hfull'
    change -(η*L^2*‖z‖^2) ≤ primeFarOffDiagonal N H D p z-largePrimeFarOffDiagonal N H D p z at hfar'
    change largePrimeLowOffDiagonal N H X p z ≤ η*L^2*‖z‖^2 at hlow
    have h0 := large_prime_synthesis_energy he hN 0 D hX p z
    have hh := large_prime_synthesis_energy he hN H D hX p z
    have hzero : largePrimeLowOffDiagonal N 0 X p z = 0 := by
      simp [largePrimeLowOffDiagonal,maskedLowOffDiagonal]
    change _ = largePrimeFarOffDiagonal N 0 D p z+largePrimeFiniteDiagonal N X p z+
      largePrimeLowOffDiagonal N 0 X p z at h0
    rw [hzero,add_zero] at h0
    change _ = largePrimeFarOffDiagonal N H D p z+largePrimeFiniteDiagonal N X p z+
      largePrimeLowOffDiagonal N H X p z at hh
    change -(g/8)*L^2*‖z‖^2 ≤ primeFarOffDiagonal N H D p z
    have hpos := mul_nonneg (mul_nonneg hg.le (sq_nonneg L)) (sq_nonneg ‖z‖)
    dsimp only [η] at hfar' hlow
    linarith only [hfull',hfar',hlow,h0,hh,hpos]

theorem bounded_large_prime_floor_suffices {c K : ℝ} (hc : 1<c) (hK : 0≤K) :
    ∃ D : ℝ, 1≤D ∧ ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
      frozenLocalGRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*singularSeries N/(32*(k:ℝ)) →
        BoundedLargePrimeFloor c K D N k) → Goal) := by
  obtain ⟨D,hD,hcrit⟩ := bounded_prime_pair_floor_suffices zero_lt_one (by norm_num : (1:ℝ)<2) hc hK
  exact ⟨D,hD,bounded_large_prime_floor_suffices_given hc hK D hD hcrit⟩

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.bounded_large_prime_floor_suffices
#print axioms LiLiuRemoteSelberg.bounded_large_prime_floor_suffices_given
