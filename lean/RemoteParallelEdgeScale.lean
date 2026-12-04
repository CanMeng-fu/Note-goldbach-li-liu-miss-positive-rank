import RemoteSameOrientationEdges

noncomputable section
open Finset Filter
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)

namespace LiLiuRemoteSelberg

def offHeightEdges (N : ℕ) (D : ℝ) := ((offHeightPrimes N D) ×ˢ (offHeightPrimes N D)).filter
  (fun e => e.1≠e.2 ∧ residueSign N e.1 e.2≠0)

theorem off_edge_geometry {N : ℕ} {D : ℝ} {e : ℕ×ℕ} (he : e∈offHeightEdges N D) :
    invertibleResidueEdge N ⌊Real.exp (D*Real.log N)⌋₊ e := by
  obtain ⟨hm,hne,hsg⟩ := mem_filter.mp he
  obtain ⟨hp,hq⟩ := mem_product.mp hm
  have hmem (p : ℕ) (hp : p∈offHeightPrimes N D) : p.Prime ∧ p≤⌊Real.exp (D*Real.log N)⌋₊ :=
    ⟨(show largePrimeAt N p from (mem_filter.mp hp).2).1,Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)⟩
  obtain ⟨ha,ha'⟩ := hmem _ hp
  obtain ⟨hb,hb'⟩ := hmem _ hq
  refine ⟨ha.pos,ha',hb.pos,hb',hne,(Nat.coprime_primes hb ha).mpr hne.symm,?_⟩
  by_contra h
  push Not at h
  apply hsg
  simp [residueSign,h.1,h.2]

theorem off_height_sum_edges {N r : ℕ} (D σ : ℝ) (t : Fin r → ℝ) (z : EuclideanSpace ℂ (Fin r))
    (w : ℕ → ℕ → ℝ) (v : ℝ) : offHeightSum N D σ t z w v =
      ∑ e∈offHeightEdges N D, offHeightCoeff N D σ t z w e*Complex.exp (Complex.I*((offHeightFreq e*v:ℝ):ℂ)) := by
  rw [offHeightEdges,sum_filter]
  apply sum_congr rfl fun e _ => ?_
  by_cases h : e.1=e.2
  · simp [offHeightCoeff,h]
  by_cases hs : residueSign N e.1 e.2=0
  · simp [offHeightCoeff,h,hs]
  · simp [h,hs]

/-- g=1 removes determinants through N/L^16 for all edges. g=N removes
determinants through N floor(N/L^16) for edges with matching orientation. -/
theorem eventually_parallel_edge_mass {D a : ℝ} (hD : 1≤D) (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop, Even N → let L := Real.log N
      let S := offHeightEdges N D
      let T := ⌊(N:ℝ)/L^16⌋₊
      ∀ (g : ℕ), 0<g → ∀ r : ℕ, (r:ℝ)≤2*L^2 → ∀ σ : ℝ, 0≤σ →
      ∀ (t : Fin r → ℝ) (z : EuclideanSpace ℂ (Fin r)) (w : ℕ → ℕ → ℝ), (∀ p q, |w p q|≤1) →
      let b := offHeightCoeff N D σ t z w
      (∑ i∈S, ∑ j∈S, if parallelEdgeBand g T i j then ‖b i‖*‖b j‖ else 0) ≤ a*‖z‖^4 := by
  let C := 2304*D^4*(1+D)^3
  have hD' := zero_lt_one.trans_le hD
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hdec := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 16).comp hl
  filter_upwards [hl.eventually_ge_atTop 1,hl.eventually_ge_atTop (C/a),hdec.eventually_le_const zero_lt_one,
    eventually_ge_atTop (4:ℕ)] with N hL1 hCa hpow hn
  intro he L S T g hg r hr σ hσ t z w hw b
  have hN : 0<(N:ℝ) := Nat.cast_pos.mpr (by omega)
  let : NeZero N := ⟨by omega⟩
  let X := Real.exp (D*L)
  let M := ⌊X⌋₊
  change 1≤L at hL1
  change C/a≤L at hCa
  have hL := zero_lt_one.trans_le hL1
  have hX : 1<X := Real.one_lt_exp_iff.mpr (mul_pos hD' hL)
  have hM : N≤M := Nat.le_floor ((Real.exp_log hN).symm.le.trans
    (Real.exp_le_exp.mpr (le_mul_of_one_le_left hL.le hD)))
  have hm' : 0<(M:ℝ) := hN.trans_le (Nat.cast_le.mpr hM)
  have hlog := (Real.log_le_log hm' (Nat.floor_le (Real.exp_pos (D*L)).le)).trans_eq (Real.log_exp _)
  have hhi : 1+Real.log M≤(1+D)*L := by linarith only [hlog,hL1]
  have hE : 1≤(N:ℝ)/L^16 := by
    change L^16*Real.exp (-L) ≤ 1 at hpow
    rw [Real.exp_neg,show Real.exp L=(N:ℝ) from Real.exp_log hN,←div_eq_mul_inv,div_le_one hN] at hpow
    exact (one_le_div (by positivity)).mpr hpow
  have hT : 2*(T:ℝ)+1≤3*((N:ℝ)/L^16) := by
    have ht : (T:ℝ)≤(N:ℝ)/L^16 := Nat.floor_le (by positivity)
    linarith only [ht,hE]
  apply (parallel_edge_mass he hn hM hX hσ hg T S (fun _ h => off_edge_geometry h) t z w hw).trans
  calc
    _ ≤ 48*(3*((N:ℝ)/L^16))*((2*L^2)*‖z‖*(D*L))^4*((1+D)*L)^3/(N:ℝ) := by
      gcongr
    _ = (C/L)*‖z‖^4 := by dsimp only [C]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hL).mpr (by linarith only [(div_le_iff₀ ha).mp hCa])) (by positivity)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.off_edge_geometry
#print axioms LiLiuRemoteSelberg.off_height_sum_edges
#print axioms LiLiuRemoteSelberg.eventually_parallel_edge_mass
