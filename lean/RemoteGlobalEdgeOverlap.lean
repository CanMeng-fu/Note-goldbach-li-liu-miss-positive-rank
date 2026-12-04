import RemoteGlobalPrimeColumns
import RemotePrimeOverlapScale
import RemoteSelbergGridEntries

noncomputable section
open Filter Finset ConditionalGoldbach
open scoped Topology

namespace LiLiuRemoteSelberg

/-- Repeated-prime terms are negligible on the logarithmic conductor scale,
uniformly in both real heights. -/
theorem eventually_global_edge_overlap {D c ε : ℝ} (hD : 1≤D) (hc : 0<c) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → GRH N →
      let L := Real.log N
      let X := Real.exp (D*L)
      ∀ t v H : ℝ, heightLog N t ≤ H → heightLog N v ≤ H →
        |edgeOverlap (edgeEntry N ⌊X⌋₊ X (line (c/L) t) (line (c/L) v))| ≤ ε*H^2 := by
  obtain ⟨B,hB,hcol⟩ := eventually_global_large_column hc hD
  have he' : 0<ε/6 := by positivity
  filter_upwards [hcol,eventually_prime_rows_of_column_bound hD hc hB he',
    eventually_edgeEntry_sq_mass_le hD he',eventually_ge_atTop (2:ℕ)] with N hb hr hm hn
  intro inst he hg L X t v H ht hv
  have hLH : L ≤ H := (log_le_heightLog (by omega) t).trans ht
  let M := ⌊X⌋₊
  let s := fun t => line (c/L) t
  let A := edgeEntry N M X (s t) (s v)
  have hL : 0<L := Real.log_pos (by exact_mod_cast hn)
  have hre (x y : ℝ) : (line x y).re=x := by simp [line]
  have hs (y : ℝ) : 0≤(s y).re := (hre _ _).symm ▸ (div_pos hc hL).le
  have hA (p) : A p p=0 := by simp [A,edgeEntry]
  have hrow := hr inst he t v H hLH ((hb inst he hg v).trans (mul_le_mul_of_nonneg_left hv hB.le))
  have hcol := hr inst he v t H hLH ((hb inst he hg t).trans (mul_le_mul_of_nonneg_left ht hB.le))
  have hnorm (p) : ‖edgeCol A p‖ = ‖edgeRow (edgeEntry N M X (s v) (s t)) p‖ := by
    dsimp only [A]
    rw [edgeEntry_eq_residueEdge,edgeEntry_eq_residueEdge,residueEdge_col,Complex.norm_conj]
  have hsum := abs_edge_overlap_le A hA
  simp only [sum_add_distrib,hnorm] at hsum
  have hmass := hm inst he (s t) (s v) (hs t) (hs v)
  change (∑ p, ∑ q, ‖A p q‖^2) ≤ ε/6*L^2 at hmass
  have hmass' := hmass.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le hLH 2) he'.le)
  change (∑ p, ‖edgeRow A p‖^2) ≤ ε/6*H^2 at hrow
  change (∑ p, ‖edgeRow (edgeEntry N M X (s v) (s t)) p‖^2) ≤ ε/6*H^2 at hcol
  change |edgeOverlap A|≤ε*H^2
  linarith only [hsum,hrow,hcol,hmass']

theorem shifted_height_log_bound {N : ℕ} {A K t : ℝ} (hn : 0<N) (hA : 0≤A) (hK : 0<K)
    (hL : 1≤Real.log N) (ht₀ : |t|≤ A*Real.log N) (y : ℝ) :
    let L := Real.log N
    heightLog N (t + K*L*y) ≤ (2+A+K)*L*(1+|y|) := by
  intro L
  have hn' : 0<(N:ℝ) := Nat.cast_pos.mpr hn
  have hL' : 0<L := zero_lt_one.trans_le hL
  let s := t + K*L*y
  have ht : |s| ≤ (A)*L+K*L*|y| := by
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_pos (mul_pos hK hL')]
    exact add_le_add ht₀ le_rfl
  have h := Real.log_le_sub_one_of_pos (by linarith [abs_nonneg s] : 0 < |s|+2)
  change heightLog N s ≤ _
  rw [heightLog,Real.log_mul hn'.ne' (by linarith [abs_nonneg s])]
  change L + Real.log (|s|+2) ≤ _
  change 1 ≤ L at hL
  have hrest : 0 ≤ (2+A)*L*|y| := by positivity
  linarith only [ht,h,hL,hrest,mul_nonneg hK.le hL'.le]

theorem grid_height_log_bound {N r : ℕ} {c K : ℝ} (hn : 0<N) (hc : 0<c) (hK : 0<K)
    (hL : 1≤Real.log N) (hr : (r:ℝ) ≤ 2*(Real.log N)^2) (i : Fin r) (y : ℝ) :
    let L := Real.log N
    heightLog N (gridHeight c L i + K*L*y) ≤ (2+4*Real.pi*c+K)*L*(1+|y|) :=
  shifted_height_log_bound hn (by positivity) hK hL
    (gridHeight_le hc (zero_lt_one.trans_le hL) hr i) y

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_global_edge_overlap
#print axioms LiLiuRemoteSelberg.grid_height_log_bound
#print axioms LiLiuRemoteSelberg.shifted_height_log_bound
