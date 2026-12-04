import RemoteLargePrimeRowScale
import RemoteLargePrimeEntryMass
import RemoteEdgeDisjoint

noncomputable section
open Filter Finset MeasureTheory ConditionalGoldbach
open scoped Topology

namespace LiLiuRemoteSelberg

/-- Out of the four prime coordinates, all patterns with coinciding endpoints
together have negligible signed contribution to the short-window mean. -/
theorem eventually_edges_overlap_small {D c K ε : ℝ} (hD : 1≤D) (hc : 0<c) (hK : 0≤K) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → GRH N →
      let L := Real.log N
      let X := Real.exp (D*L)
      ∀ t v : ℝ, |t|≤K*L → |v|≤K*L →
        |edgeOverlap (edgeEntry N ⌊X⌋₊ X (line (c/L) t) (line (c/L) v))| ≤ ε*L^2 := by
  have he' : 0<ε/6 := by positivity
  filter_upwards [eventually_large_prime_row_scale hD hc hK he',eventually_edgeEntry_sq_mass_le hD he',
    eventually_ge_atTop (2:ℕ)] with N hr hm hn
  intro inst he hg L X t v ht hv
  let M := ⌊X⌋₊
  let s := fun t => line (c/L) t
  let A := edgeEntry N M X (s t) (s v)
  have hL : 0<L := Real.log_pos (by exact_mod_cast hn)
  have hre (x y : ℝ) : (line x y).re=x := by simp [line]
  have hs (y : ℝ) : 0≤(s y).re := (hre _ _).symm ▸ (div_pos hc hL).le
  have hA (p) : A p p=0 := by simp [A,edgeEntry]
  have hrow := hr inst he hg t v ht hv
  have hcol := hr inst he hg v t hv ht
  have hnorm (p) : ‖edgeCol A p‖ = ‖edgeRow (edgeEntry N M X (s v) (s t)) p‖ := by
    dsimp only [A]
    rw [edgeEntry_eq_residueEdge,edgeEntry_eq_residueEdge,residueEdge_col,Complex.norm_conj]
  have hsum := abs_edge_overlap_le A hA
  simp only [sum_add_distrib,hnorm] at hsum
  have hmass := hm inst he (s t) (s v) (hs t) (hs v)
  change (∑ p, ∑ q, ‖A p q‖^2) ≤ ε/6*L^2 at hmass
  change (∑ p, ‖edgeRow A p‖^2) ≤ ε/6*L^2 at hrow
  change (∑ p, ‖edgeRow (edgeEntry N M X (s v) (s t)) p‖^2) ≤ ε/6*L^2 at hcol
  change |edgeOverlap A|≤ε*L^2
  linarith only [hsum,hrow,hcol,hmass]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_edges_overlap_small

