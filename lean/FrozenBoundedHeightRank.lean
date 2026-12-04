import FrozenPrimePairRank
import RemoteShiftedModelGain

noncomputable section
open Filter Finset MeasureTheory LiLiuPositiveRank LiLiuFrozenReduction LiLiuKernelIndex
open scoped Topology ComplexConjugate

namespace LiLiuRemoteSelberg

/-- The common height may depend on the modulus. -/
def BoundedPrimePairFloor (a c K D : ℝ) (N k : ℕ) : Prop :=
  let L := Real.log N
  let r := 2*k
  ∃ v : ℝ, |v|≤K*L ∧ ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
    k+⌊(r:ℝ)/4⌋₊ ≤ Module.finrank ℂ U ∧ ∀ z ∈ U,
      -(modelGain c/8)*L^2*‖z‖^2 ≤ primeFarOffDiagonal N (lowPowerMax N a) D
        (fun j : Fin r => shiftPoint c L v j) z

theorem bounded_prime_pair_floor_suffices_given {a c K : ℝ}
    (ha : 0<a) (ha2 : a<2) (hc : 1<c) (hK : 0≤K) (D : ℝ) (hD : 1≤D)
    (hcrit : (∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
      frozenLocalGRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*singularSeries N/(32*(k:ℝ)) →
        OffDiagonalSurplusAt (fun n => lowPowerMax n a) N k D c (4*Real.pi*c+K)
          (1/16) (modelGain c/8) (cutoff N)) → Goal) :
    (∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
      frozenLocalGRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*singularSeries N/(32*(k:ℝ)) →
        BoundedPrimePairFloor a c K D N k) → Goal := by
  have hc0 := zero_lt_one.trans hc
  let g := modelGain c
  have hg : 0<g := modelGain_pos hc0
  let θ : ℝ := 1/16
  have hθ : 0<θ := by norm_num [θ]
  let K' := 4*Real.pi*c+K
  have hK' : 0≤K' := by dsimp [K']; positivity
  intro hp
  apply hcrit
  have htend := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hp,eventually_prime_far_transfer hD ha ha2 hc0 hK' hθ (show 0<g/8 by positivity),
    eventually_shifted_model_lower hc0 hK hθ,
    eventually_hardy_line_trace_small hc hK' (show 0<g/4 by positivity) hθ,
    eventually_twice_frozen_rank_le, htend.eventually_gt_atTop (8*c)] with N hf hprime hmodel hhardy hrange hlog
  intro inst he hlarge hgrh
  dsimp only
  intro hm
  let L := Real.log N
  let k := max 1 ⌊L^2⌋₊
  let r := 2*k
  let H := lowPowerMax N a
  change 8*c<L at hlog
  have hL : 0<L := by linarith only [hlog,hc]
  have hL1 : 1≤L := by linarith only [hlog,hc]
  have hH : 1≤H := Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_rpow hL1 ha.le)
  have hr : (r:ℝ)≤2*L^2 := hrange
  obtain ⟨v,hv,U,hU,ef⟩ := hf inst he hlarge hgrh hm
  let s := shiftedEmbedding r hc hlog v
  let p := fun j : Fin r => shiftPoint c L v j
  let t := fun j : Fin r => gridHeight c L j+v
  have ht (j : Fin r) : |t j|≤K'*L := shift_height_bound hc0 hL hr hv j
  obtain ⟨V,hV,eV⟩ := hprime inst he hgrh H hH le_rfl r t ht
  obtain ⟨M,hM,eM⟩ := hmodel he r hr v hv
  obtain ⟨Y,hY,eY⟩ := hhardy r t ht
  refine ⟨s,t,fun _ => rfl,ht,((U ⊓ V) ⊓ M) ⊓ Y,?_,?_⟩
  · have hbudget : ⌊(r:ℝ)*θ⌋₊ + Module.finrank ℂ (_ ⧸ V) + Module.finrank ℂ (_ ⧸ M) +
          Module.finrank ℂ (_ ⧸ Y) ≤ ⌊(r:ℝ)/4⌋₊ := by
      have hround := Nat.floor_le (show 0≤(r:ℝ)*θ by positivity)
      apply Nat.le_floor
      push_cast
      dsimp only [θ] at hround hV hM hY
      linarith only [hround,hV,hM,hY]
    have h1 := finrank_intersect_loss U V
    have h2 := finrank_intersect_loss (U ⊓ V) M
    have h3 := finrank_intersect_loss ((U ⊓ V) ⊓ M) Y
    change k+⌊(r:ℝ)/4⌋₊ ≤ Module.finrank ℂ U at hU
    change k+⌊(r:ℝ)*θ⌋₊ ≤ Module.finrank ℂ (((U ⊓ V) ⊓ M) ⊓ Y : Submodule ℂ _)
    dsimp only [r,k,L] at *
    omega
  · intro z hz hz0
    let m := (∑ i, ∑ j, z i*conj (z j)*(-ConditionalGoldbach.continuedModel N (p i) (conj (p j)))).re
    let b := (∑ i, ∑ j, z i*conj (z j)*hardyLineMatrix N c t i j).re
    have hsplit : modelHardyDeduction N s (cutoff N) z = -m+b := by
      change (∑ i, ∑ j, z i*conj (z j)*(ConditionalGoldbach.continuedModel N (p i) (conj (p j))+
        hardyLineMatrix N c t i j)).re = _
      simp only [m,b,mul_add,sum_add_distrib,mul_neg,sum_neg_distrib,Complex.add_re,Complex.neg_re,neg_neg]
    have hm' := eM z hz.1.2
    have hb' := eY z hz.2
    have hp' := (abs_le.mp (eV z hz.1.1.2)).1
    have hf' := ef z hz.1.1.1
    change g*L^2*‖z‖^2 ≤ m at hm'
    change b ≤ g/4*L^2*‖z‖^2 at hb'
    change -(g/8*L^2*‖z‖^2) ≤ farOffDiagonal N H D p z-primeFarOffDiagonal N H D p z at hp'
    change -(g/8)*L^2*‖z‖^2 ≤ primeFarOffDiagonal N H D p z at hf'
    change g/8*L^2*‖z‖^2 < farOffDiagonal N H D p z-modelHardyDeduction N s (cutoff N) z
    rw [hsplit]
    have hpos := mul_pos (mul_pos hg (sq_pos_of_pos hL)) (sq_pos_of_pos (norm_pos_iff.mpr hz0))
    linarith only [hm',hb',hp',hf',hpos]

theorem bounded_prime_pair_floor_suffices {a c K : ℝ} (ha : 0<a) (ha2 : a<2) (hc : 1<c) (hK : 0≤K) :
    ∃ D : ℝ, 1≤D ∧ ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
      frozenLocalGRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*singularSeries N/(32*(k:ℝ)) →
        BoundedPrimePairFloor a c K D N k) → Goal) := by
  have hc0 := zero_lt_one.trans hc
  have hg := modelGain_pos hc0
  obtain ⟨D,hD,hcrit⟩ := offDiagonal_surplus_suffices_at _ (lowPowerMax_controlled ha ha2) hc0
    (show 0≤4*Real.pi*c+K by positivity) (show 0<(1/16:ℝ) by norm_num)
    (show 0 < modelGain c/8 by positivity)
  exact ⟨D,hD,bounded_prime_pair_floor_suffices_given ha ha2 hc hK D hD hcrit⟩

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.bounded_prime_pair_floor_suffices
#print axioms LiLiuRemoteSelberg.bounded_prime_pair_floor_suffices_given

