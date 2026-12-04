import RemoteGlobalEdgeOverlap
import RemoteFourPrimeScale

noncomputable section
open Filter Finset ConditionalGoldbach LiLiuRemoteReflection
open scoped Topology

namespace LiLiuRemoteSelberg

theorem eventually_global_pair_entry_bound {D c : ℝ} (hD : 1≤D) (hc : 0<c) :
    ∃ Q : ℝ, 0<Q ∧ ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → GRH N →
      let L := Real.log N
      let X := Real.exp (D*L)
      ∀ t v H : ℝ, heightLog N t≤H → heightLog N v≤H →
        ‖∑ p,∑ q, edgeEntry N ⌊X⌋₊ X (line (c/L) t) (line (c/L) v) p q‖ ≤ Q*H^2 := by
  obtain ⟨B,hB,hcol⟩ := eventually_global_large_column hc hD
  let Q := B^2+2*D^2
  have hQ : 0<Q := by dsimp [Q]; positivity
  refine ⟨Q,hQ,?_⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hcol,hl.eventually_ge_atTop 1,eventually_ge_atTop (4:ℕ)] with N hb hl1 hn
  intro inst he hg L X t v H ht hv
  let M := ⌊X⌋₊
  let S := largePrimeVertices N M
  let s (y : ℝ) := line (c/L) y
  let a (y : ℝ) := longColumnCoeff X (s y)
  let A := edgeEntry N M X (s t) (s v)
  change 1≤L at hl1
  have hLH : L≤H := (log_le_heightLog (by omega) t).trans ht
  have hL := zero_lt_one.trans_le hl1
  have hX : 1<X := Real.one_lt_exp_iff.mpr (mul_pos (by linarith) hL)
  have hM : 1≤M := (Nat.one_le_floor_iff X).mpr hX.le
  have hlog : Real.log M ≤ D*L := by
    simpa only [X,Real.log_exp] using Real.log_le_log (by exact_mod_cast hM : (0:ℝ)<M)
      (Nat.floor_le (by linarith : 0≤X))
  have hsq (y : ℝ) : (∑ n ∈ S, ‖a y n‖^2) ≤ 2*(D*H)^2 := by
    have hr : (s y).re = c/L := by simp [s,line]
    exact (vertex_square_sum (N:=N) hM hX (hr.symm ▸ (div_pos hc hL).le)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_natCast_nonneg M) (hlog.trans (mul_le_mul_of_nonneg_left hLH (by linarith))) 2) (by norm_num))
  have hsample (y : ℝ) (hy : heightLog N y≤H) :
      ‖oddSample (fun χ : Character N => ∑ n ∈ S,a y n*χ n)‖^2 ≤ (B*H)^2 := by
    rw [show oddSample (fun χ : Character N => ∑ n ∈ S,a y n*χ n) = _ from oddSample_vertices (N:=N) D (s y),norm_neg]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hb inst he hg y).trans (mul_le_mul_of_nonneg_left hy hB.le)) 2
  have hpair := edge_pair_bound he hn S (a t) (a v)
  dsimp only at hpair
  change ‖∑ p,∑ q,A p q‖ ≤ Q*H^2
  dsimp only [A]
  rw [edgeEntry_eq_residueEdge]
  dsimp only [Q]
  linarith only [hpair,hsample t ht,hsample v hv,hsq t,hsq v]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_global_pair_entry_bound
