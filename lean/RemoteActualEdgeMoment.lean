import RemoteEdgeBoxRemainder

noncomputable section
open Finset Filter ConditionalGoldbach

namespace LiLiuRemoteSelberg

/-- The same height distribution works for arbitrary phase changes of the
edge coefficients. The errors from discarded pairs depend only on moduli. -/
theorem eventually_rephased_edge_moment {D γ a : ℝ} (hD : 1≤D) (hγ : 0<γ) (ha : 0<a) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, Even N → let L := Real.log N
      let S := offHeightEdges N D
      let T := ⌊(N:ℝ)/L^16⌋₊
      ∃ (d : ℝ) (n m : ℕ), 0<d ∧ 0<n ∧ (m:ℝ)*n*d≤K*L ∧
        ∀ r : ℕ, (r:ℝ)≤2*L^2 → ∀ σ : ℝ, 0≤σ → ∀ (t : Fin r → ℝ) (z : EuclideanSpace ℂ (Fin r))
        (w : ℕ → ℕ → ℝ), (∀ p q, |w p q|≤1) → ∀ b : ℕ×ℕ → ℂ,
        (∀ e∈S, ‖b e‖=‖offHeightCoeff N D σ t z w e‖) →
        ‖heightBox d n (fun v => ((‖∑ e∈S,b e*Complex.exp (Complex.I*((offHeightFreq e*v:ℝ):ℂ))‖^2:ℝ):ℂ)) m 0 -
          retainedEdgeCorrelation N T S b γ d n m‖ ≤ a*‖z‖^4 := by
  let η := a/3
  have hη : 0<η := by dsimp only [η]; positivity
  obtain ⟨C,hC,hmax⟩ := off_height_mass
  have hD' := zero_lt_one.trans_le hD
  obtain ⟨K,hK,hdamp⟩ := eventually_box_gap_scale (show 0<2*D by positivity) hγ
    (show 0<2*D+1 by positivity)
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hdec := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 8).comp hl
  refine ⟨K,hK,?_⟩
  filter_upwards [hdamp,eventually_parallel_edge_mass hD hη,hl.eventually_ge_atTop 1,
    hdec.eventually_le_const (show 0<η/(16*C^2) by positivity),eventually_ge_atTop (1:ℕ)]
    with N hdamp hmass hL1 hsmall hnN
  intro he L S T
  obtain ⟨d,n,m,hd,hn,hmd,hu⟩ := hdamp
  refine ⟨d,n,m,hd,hn,hmd,?_⟩
  intro r hr σ hσ t z w hw B hB
  let b := offHeightCoeff N D σ t z w
  let X := Real.exp (D*L)
  let M := ⌊X⌋₊
  let ε := Real.exp (-(2*D+1)*L)
  have hL : 0<L := zero_lt_one.trans_le hL1
  have hX : 1<X := Real.one_lt_exp_iff.mpr (mul_pos hD' hL)
  have hfreq (i : ℕ×ℕ) (hi : i∈S) : abs (offHeightFreq i)≤D*L := by
    have hgeo := off_edge_geometry hi
    have hlog {p : ℕ} (hp : 0<p) (hpM : p≤M) : Real.log p≤D*L :=
      (Real.log_le_log (Nat.cast_pos.mpr hp) ((Nat.cast_le.mpr hpM).trans (Nat.floor_le (Real.exp_pos _).le))).trans_eq (Real.log_exp _)
    exact abs_le.mpr (by
      dsimp only [offHeightFreq]
      constructor <;> linarith only [hlog hgeo.1 hgeo.2.1,hlog hgeo.2.2.1 hgeo.2.2.2.1,
        Real.log_natCast_nonneg i.1,Real.log_natCast_nonneg i.2])
  have hgap (i : ℕ×ℕ) (hi : i∈S) (j : ℕ×ℕ) (hj : j∈S) (h : γ≤abs (offHeightFreq i-offHeightFreq j)) :=
    hu _ h ((abs_sub _ _).trans (show abs (offHeightFreq i)+abs (offHeightFreq j)≤2*D*L by linarith only [hfreq i hi,hfreq j hj]))
  have htot := (sum_le_sum_of_subset_of_nonneg (f:=fun e => ‖b e‖)
    (show S⊆offHeightPrimes N D ×ˢ offHeightPrimes N D from filter_subset _ _) (fun _ _ _ => norm_nonneg _)).trans
    (hmax hX hσ t z w hw)
  change (∑ e∈S, ‖b e‖)≤C*(r:ℝ)^2*X*‖z‖^2 at htot
  have hsq := pow_le_pow_left₀ (sum_nonneg (fun e _ => norm_nonneg (b e))) htot 2
  have hexp : X^2*ε=Real.exp (-L) := by
    dsimp only [X,ε]
    rw [sq,←Real.exp_add,←Real.exp_add]
    congr 1
    ring
  have hlast : (∑ e∈S,‖b e‖)^2*ε≤η*‖z‖^4 := by
    apply (mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le).trans
    have hcoef : 16*C^2*(L^8*Real.exp (-L))≤η := by
      change L^8*Real.exp (-L) ≤ η/(16*C^2) at hsmall
      simpa only [mul_comm (16*C^2)] using (le_div_iff₀ (by positivity : 0<16*C^2)).mp hsmall
    calc
      _ = C^2*(r:ℝ)^4*Real.exp (-L)*‖z‖^4 := by rw [←hexp]; ring
      _ ≤ C^2*(2*L^2)^4*Real.exp (-L)*‖z‖^4 := by gcongr
      _ = (16*C^2*(L^8*Real.exp (-L)))*‖z‖^4 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (by positivity)
  have h₁ := hmass he 1 (by decide) r hr σ hσ t z w hw
  have h₂ := hmass he N hnN r hr σ hσ t z w hw
  have htotal : (∑ e∈S,‖B e‖) = ∑ e∈S,‖b e‖ := sum_congr rfl hB
  have hcost (g : ℕ) : (∑ i∈S,∑ j∈S,if parallelEdgeBand g T i j then ‖B i‖*‖B j‖ else 0) =
      (∑ i∈S,∑ j∈S,if parallelEdgeBand g T i j then ‖b i‖*‖b j‖ else 0) := by
    exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [hB i hi,hB j hj]
  apply (edge_box_remainder S B γ d ε n m hn (Real.exp_pos _).le hgap).trans
  have htot' := add_le_add (add_le_add h₁ h₂) hlast
  dsimp only
  rw [hcost 1,hcost N,htotal]
  exact htot'.trans_eq (by dsimp only [η]; ring)

/-- The squared modulus of the complete prime form has a common-height average
given, up to an arbitrarily small absolute error, by the retained correlations. -/
theorem eventually_actual_edge_moment {D γ a : ℝ} (hD : 1≤D) (hγ : 0<γ) (ha : 0<a) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, Even N → let L := Real.log N
      let S := offHeightEdges N D
      let T := ⌊(N:ℝ)/L^16⌋₊
      ∃ (d : ℝ) (n m : ℕ), 0<d ∧ 0<n ∧ (m:ℝ)*n*d≤K*L ∧
        ∀ r : ℕ, (r:ℝ)≤2*L^2 → ∀ σ : ℝ, 0≤σ → ∀ (t : Fin r → ℝ) (z : EuclideanSpace ℂ (Fin r))
        (w : ℕ → ℕ → ℝ), (∀ p q, |w p q|≤1) →
        ‖heightBox d n (fun v => ((‖offHeightSum N D σ t z w v‖^2:ℝ):ℂ)) m 0 -
          retainedEdgeCorrelation N T S (offHeightCoeff N D σ t z w) γ d n m‖ ≤ a*‖z‖^4 := by
  obtain ⟨K,hK,hm⟩ := eventually_rephased_edge_moment hD hγ ha
  refine ⟨K,hK,?_⟩
  filter_upwards [hm] with N h
  intro he L S T
  obtain ⟨d,n,m,hd,hn,hmd,h⟩ := h he
  refine ⟨d,n,m,hd,hn,hmd,?_⟩
  intro r hr σ hσ t z w hw
  simp_rw [off_height_sum_edges]
  exact h r hr σ hσ t z w hw _ (fun _ _ => rfl)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_rephased_edge_moment
#print axioms LiLiuRemoteSelberg.eventually_actual_edge_moment
