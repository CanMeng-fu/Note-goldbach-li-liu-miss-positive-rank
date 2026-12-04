import FrozenLargePrimeBoundedRank
import RemotePrimeOverlapScale
import RemoteFrobeniusSubspace
import RemoteDoubleWindowMinimum

noncomputable section
open Filter Finset MeasureTheory LiLiuPositiveRank LiLiuFrozenReduction
open scoped Topology ComplexConjugate

namespace LiLiuRemoteSelberg

/-- Signed energy involving four pairwise distinct primes above the small-prime cutoff.
The double integral averages a common displacement of the grid, with triangular weight. -/
def FourPrimeBound (c K D : ℝ) (N k : ℕ) : Prop :=
  let L := Real.log N
  let T := K*L
  let X := Real.exp (D*L)
  let r := 2*k
  (∑ i : Fin r, ∑ j : Fin r, ∫ u in (0:ℝ)..T, ∫ v in (0:ℝ)..T,
    edgeDisjoint (edgeEntry N ⌊X⌋₊ X (shiftPoint c L (u-v) i) (shiftPoint c L (u-v) j))) ≤
    modelGain c^2/32768*(r:ℝ)*L^4*T^2

theorem four_prime_suffices {c K : ℝ} (hc : 1<c) (hK : 0<K) :
    ∃ D : ℝ, 1≤D ∧ ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
      frozenLocalGRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*singularSeries N/(32*(k:ℝ)) →
        FourPrimeBound c K D N k) → Goal) := by
  obtain ⟨D,hD,hcrit⟩ := bounded_large_prime_floor_suffices hc hK.le
  refine ⟨D,hD,?_⟩
  intro hfour
  apply hcrit
  have hc0 := zero_lt_one.trans hc
  let g := modelGain c
  have hg : 0<g := modelGain_pos hc0
  let δ := g^2/32768
  have hδ : 0<δ := by dsimp [δ]; positivity
  let K' := 4*Real.pi*c+K
  have hK' : 0≤K' := by dsimp [K']; positivity
  filter_upwards [hfour,eventually_edges_overlap_small hD hc0 hK' (show 0<δ/2 by positivity),
    eventually_twice_frozen_rank_le,eventually_ge_atTop (4:ℕ)] with N hq hov hrange hn
  intro inst he hlarge hgrh
  dsimp only
  intro hm
  let L := Real.log N
  let X := Real.exp (D*L)
  let M := ⌊X⌋₊
  let T := K*L
  let k := max 1 ⌊L^2⌋₊
  let r := 2*k
  let A := fun (i j : Fin r) (t : ℝ) => edgeEntry N M X (shiftPoint c L t i) (shiftPoint c L t j)
  let E := fun (i j : Fin r) (t : ℝ) => ∑ p, ∑ q, A i j t p q
  have hL : 0<L := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hT : 0<T := mul_pos hK hL
  have hr : (r:ℝ)≤2*L^2 := hrange
  have hdiag (i j : Fin r) (t : ℝ) (p) : A i j t p p=0 := by simp [A,edgeEntry]
  have hcont (i j : Fin r) (p q) : Continuous (fun t => A i j t p q) := by
    dsimp only [A]
    simp only [shiftPoint_eq,edgeEntry_height_shift,heightPhase]
    fun_prop
  have hbound (i j : Fin r) (t : ℝ) (ht : |t|≤T) : |edgeOverlap (A i j t)|≤δ/2*L^2 :=
    hov inst he hgrh (gridHeight c L i+t) (gridHeight c L j+t)
      (shift_height_bound hc0 hL hr ht i) (shift_height_bound hc0 hL hr ht j)
  have hs := edge_height_energy_split A hdiag hcont T
  have ho := (le_abs_self _).trans (edge_height_overlap_bound A hT.le hbound)
  have hscale : (r:ℝ)^2*(δ/2*L^2)*T^2 ≤ δ*(r:ℝ)*L^4*T^2 := by
    have hb := mul_le_mul_of_nonneg_right hr (show 0≤(r:ℝ)*(δ/2)*L^2*T^2 by positivity)
    linarith only [hb]
  have hq' := hq inst he hlarge hgrh hm
  change (∑ i, ∑ j, ∫ u in (0:ℝ)..T, ∫ v in (0:ℝ)..T, edgeDisjoint (A i j (u-v))) ≤
    δ*(r:ℝ)*L^4*T^2 at hq'
  have hecont (i j : Fin r) : Continuous (fun t => ‖E i j t‖^2) :=
    ((continuous_finsetSum _ fun p _ => continuous_finsetSum _ fun q _ => hcont i j p q).norm).pow 2
  obtain ⟨t,ht,hmin⟩ := exists_double_window_minimum (fun i j v => ‖E i j v‖^2) hecont hT
  rw [show (∑ i, ∑ j, ∫ u in (0:ℝ)..T, ∫ v in (0:ℝ)..T, ‖E i j (u-v)‖^2) = _ from hs] at hmin
  have hmat : (∑ i, ∑ j, ‖E i j t‖^2) ≤ 2*δ*(r:ℝ)*L^4 := by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hT)).mp
    linarith only [hmin,hq',ho.trans hscale]
  let B : Matrix (Fin r) (Fin r) ℂ := fun i j => E i j t
  let τ := g/32*L^2
  have hτ : 0<τ := by dsimp [τ]; positivity
  obtain ⟨U,hcod,hU⟩ := frobenius_subspace B hτ
  refine ⟨t,abs_le.mpr ht,U,?_,?_⟩
  · apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hτ)).mp
    apply (hcod.trans hmat).trans
    dsimp only [δ,τ]
    nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg g) (Nat.cast_nonneg (α:=ℝ) r)) (pow_nonneg hL.le 4)]
  · intro z hz
    have h := (abs_le.mp (hU z hz)).1
    change -(g/32)*L^2*‖z‖^2 ≤ largePrimeFarOffDiagonal N 0 D (fun j : Fin r => shiftPoint c L t j) z
    rw [large_prime_far_edge_expansion]
    change -(g/32)*L^2*‖z‖^2 ≤ (∑ i, ∑ j, z i*conj (z j)*B i j).re
    dsimp only [τ] at h
    linarith only [h]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.four_prime_suffices
