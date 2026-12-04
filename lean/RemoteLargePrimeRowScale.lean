import RemoteSharedEdgeRows
import RemoteLargePrimeMatrix

noncomputable section
open Finset Filter ConditionalGoldbach LiLiuRemoteReflection LiLiuRemoteShortGram
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped Topology ComplexConjugate

namespace LiLiuRemoteSelberg

theorem oddSample_vertices {N : ℕ} [NeZero N] (D : ℝ) (s : ℂ) :
    let X := Real.exp (D*Real.log N)
    let M := ⌊X⌋₊
    oddSample (fun χ : Character N => ∑ n ∈ largePrimeVertices N M, longColumnCoeff X s n*χ n) =
      -oddSample (largePrimeLongSample N D s) := by
  classical
  intro X M
  let S := (range (M+1)).filter (largePrimeAt N)
  have hsub : largePrimeVertices N M ⊆ S := by
    intro n hn
    obtain ⟨hi,ha,_⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hi).2),ha⟩
  ext χ
  change _*(∑ n ∈ largePrimeVertices N M, longColumnCoeff X s n*χ.val n) =
    -(_*(-(∑ n ∈ S, longColumnCoeff X s n*χ.val n)))
  rw [mul_neg,neg_neg]
  apply congrArg (_ * ·)
  apply sum_subset hsub
  intro n hn hnot
  have hunit : ¬n.Coprime N := by
    intro hu
    obtain ⟨hr,hp⟩ := mem_filter.mp hn
    exact hnot (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.1.one_le,by have := mem_range.mp hr; omega⟩,hp,hu⟩)
  rw [MulChar.map_nonunit χ.val (fun h => hunit ((ZMod.isUnit_iff_coprime n N).mp h)),mul_zero]

theorem eventually_large_column_norm {D c K : ℝ} (hD : 1≤D) (hc : 0<c) (hK : 0≤K) :
    ∃ B : ℝ, 0<B ∧ ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → GRH N →
      ∀ t : ℝ, |t|≤K*Real.log N →
      ‖oddSample (largePrimeLongSample N D (line (c/Real.log N) t))‖ ≤ B*Real.log N := by
  obtain ⟨B,hB,hcol⟩ := eventually_longColumn_norm_fixed hc hK hD
  refine ⟨B+2,by positivity,?_⟩
  filter_upwards [hcol,eventually_long_sub_prime_sample hD zero_lt_one,
    eventually_prime_sub_largePrime_sample hD zero_lt_one,eventually_ge_atTop (2:ℕ)] with N hb hd hd' hn
  intro inst he hg t ht
  let L := Real.log N
  let s := line (c/L) t
  have hL : 0<L := Real.log_pos (by exact_mod_cast hn)
  have hr (x y : ℝ) : (line x y).re=x := by simp [line]
  have hs : 0≤(s.re) := (hr _ _).symm ▸ (div_pos hc hL).le
  let A := oddSample (longSample N D s)
  let P := oddSample (primeLongSample N D s)
  let Q := oddSample (largePrimeLongSample N D s)
  have ha : ‖A‖≤B*L := hb inst he hg t ht
  have hp : ‖A-P‖≤1*L := hd inst he s hs
  have hq : ‖P-Q‖≤1*L := hd' inst he s hs
  have h1 := norm_add_le (P-A) A
  have h2 := norm_add_le (Q-P) P
  rw [sub_add_cancel,norm_sub_rev P A] at h1
  rw [sub_add_cancel,norm_sub_rev Q P] at h2
  change ‖Q‖≤(B+2)*L
  linarith only [ha,hp,hq,h1,h2]

theorem vertex_square_sum {N M : ℕ} (hm : 1≤M) {X : ℝ} (hX : 1<X)
    {s : ℂ} (hs : 0 ≤ s.re) :
    (∑ n ∈ largePrimeVertices N M, ‖longColumnCoeff X s n‖^2) ≤ 2*(Real.log M)^2 := by
  let S := largePrimeVertices N M
  have hi (n : ℕ) (hn : n∈S) : 0<n ∧ n≤M := mem_Icc.mp (mem_filter.mp hn).1
  calc
    _ ≤ ∑ n ∈ S, Real.log M*(mangoldt n/n) := by
      apply sum_le_sum fun n hn => ?_
      have hb := ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast (hi n hn).1 : (0:ℝ)<n) (Nat.cast_le.mpr (hi n hn).2))
      apply (pow_le_pow_left₀ (norm_nonneg _) (longColumnCoeff_norm_le hX hs n) 2).trans
      rw [lowAmplitude,div_pow,Real.sq_sqrt (Nat.cast_nonneg n),sq,mul_div_assoc]
      exact mul_le_mul_of_nonneg_right hb (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))
    _ ≤ Real.log M*(2*Real.log M) := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left (mangoldt_harmonic_le hm S hi) (Real.log_natCast_nonneg M)
    _ = _ := by ring

theorem edgeEntry_eq_residueEdge (N M : ℕ) (X : ℝ) (s v : ℂ) :
    edgeEntry N M X s v = residueEdge (N:=N) (largePrimeVertices N M) (longColumnCoeff X s) (longColumnCoeff X v) := by
  funext p q
  by_cases h : p=q <;> simp [edgeEntry,residueEdge,ratioEntryCoeff,h]

theorem eventually_prime_rows_of_column_bound {D c B η : ℝ} (hD : 1≤D) (hc : 0<c) (hB : 0<B) (hη : 0<η) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N →
      let L := Real.log N
      let X := Real.exp (D*L)
      ∀ t v H : ℝ, L≤H → ‖oddSample (largePrimeLongSample N D (line (c/L) v))‖ ≤ B*H →
        (∑ p, ‖edgeRow (edgeEntry N ⌊X⌋₊ X (line (c/L) t) (line (c/L) v)) p‖^2) ≤ η*H^2 := by
  let δ := η/(4*(B^2+D^2))
  have hδ : 0<δ := by dsimp [δ]; positivity
  filter_upwards [eventually_prime_fiber_cap hD hδ,eventually_ge_atTop (4:ℕ)] with N hcap hn
  intro inst he L X t v H hLH hb
  let M := ⌊X⌋₊
  let S := largePrimeVertices N M
  have hL : 0<L := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hX : 1<X := Real.one_lt_exp_iff.mpr (mul_pos (by linarith) hL)
  have hm : 1≤M := (Nat.one_le_floor_iff X).mpr hX.le
  have hlog : Real.log M≤D*L := by
    simpa only [X,Real.log_exp] using Real.log_le_log (by exact_mod_cast hm : (0:ℝ)<M) (Nat.floor_le (by linarith : 0≤X))
  have hsub : S ⊆ Icc ⌈L^4⌉₊ M := by
    intro n h
    obtain ⟨hi,hp,_⟩ := mem_filter.mp h
    exact mem_Icc.mpr ⟨hp.2,(mem_Icc.mp hi).2⟩
  have hu (n : ℕ) (h : n∈S) : n.Coprime N := (mem_filter.mp h).2.2
  let a := longColumnCoeff X (line (c/L) t)
  let b := longColumnCoeff X (line (c/L) v)
  have hr (x y : ℝ) : (line x y).re=x := by simp [line]
  have hs (y : ℝ) : 0≤(line (c/L) y).re := (hr _ _).symm ▸ (div_pos hc hL).le
  have hcapa (u : (ZMod N)ˣ) : (∑ n ∈ S.filter (fun n : ℕ => (n:ZMod N)=u.val), ‖a n‖^2) ≤ δ := by
    apply le_trans (sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) (longColumnCoeff_norm_le hX (hs t) n) 2)
    exact hcap u.val _ ((filter_subset ..).trans hsub) (fun n h => (mem_filter.mp h).2)
  have h := residueEdge_row_le he hn S a b hu hcapa
  have heq := oddSample_vertices (N:=N) D (line (c/L) v)
  change oddSample (fun χ : Character N => ∑ m ∈ S, b m*χ m)=_ at heq
  rw [heq,norm_neg] at h
  have hb' := pow_le_pow_left₀ (norm_nonneg _) hb 2
  have hd := (vertex_square_sum (N:=N) hm hX (hs v)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Real.log_natCast_nonneg M) hlog 2) (by norm_num))
  have hd' := hd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (by linarith) hL.le)
    (mul_le_mul_of_nonneg_left hLH (by linarith : 0≤D)) 2) (by norm_num))
  rw [edgeEntry_eq_residueEdge]
  apply h.trans
  have h1 := mul_le_mul_of_nonneg_left hb' (show 0≤4*δ by positivity)
  have h2 := mul_le_mul_of_nonneg_left hd' (show 0≤2*δ by positivity)
  calc
    _ ≤ 4*δ*(B*H)^2+2*δ*(2*(D*H)^2) := add_le_add h1 h2
    _ = _ := by dsimp [δ]; field_simp; ring

/-- The summed squared row norms of each actual, zero-diagonal matrix
are little-o(log² N) on any fixed logarithmic height range. -/
theorem eventually_large_prime_row_scale {D c K η : ℝ} (hD : 1≤D) (hc : 0<c) (hK : 0≤K) (hη : 0<η) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → GRH N →
      let L := Real.log N
      let X := Real.exp (D*L)
      ∀ t v : ℝ, |t|≤K*L → |v|≤K*L →
        (∑ p, ‖edgeRow (edgeEntry N ⌊X⌋₊ X (line (c/L) t) (line (c/L) v)) p‖^2) ≤ η*L^2 := by
  obtain ⟨B,hB,hcol⟩ := eventually_large_column_norm hD hc hK
  filter_upwards [hcol,eventually_prime_rows_of_column_bound hD hc hB hη] with N hcolN hrows
  intro inst he hg L X t v _ hv
  exact hrows inst he t v L le_rfl (hcolN inst he hg v hv)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.oddSample_vertices
#print axioms LiLiuRemoteSelberg.eventually_large_column_norm
#print axioms LiLiuRemoteSelberg.eventually_prime_rows_of_column_bound
#print axioms LiLiuRemoteSelberg.eventually_large_prime_row_scale

