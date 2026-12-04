import RemoteActualEdgeMoment

noncomputable section
open Filter Finset ConditionalGoldbach

namespace LiLiuRemoteSelberg

/-- The same shift works for the entire prescribed collection of prime masks
and test vectors. Both long and short true prime endpoints are included. -/
theorem eventually_actual_edge_sample {D γ a : ℝ} (hD : 1≤D) (hγ : 0<γ) (ha : 0<a) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, Even N → let L := Real.log N
      let S := offHeightEdges N D
      let T := ⌊(N:ℝ)/L^16⌋₊
      ∃ (d : ℝ) (n m : ℕ), 0<d ∧ 0<n ∧ (m:ℝ)*n*d≤K*L ∧
        ∀ r : ℕ, (r:ℝ)≤2*L^2 → ∀ σ : ℝ, 0≤σ → ∀ t : Fin r → ℝ,
        ∀ (ι : Type) (I : Finset ι) (Z : ι → EuclideanSpace ℂ (Fin r)) (w : ι → ℕ → ℕ → ℝ),
        (∀ i∈I,∀ p q,|w i p q|≤1) → ∃ v : ℝ, 0≤v ∧ v≤K*L ∧
        (∑ i∈I, ‖offHeightSum N D σ t (Z i) (w i) v‖^2) ≤
          (∑ i∈I, (retainedEdgeCorrelation N T S (offHeightCoeff N D σ t (Z i) (w i)) γ d n m).re) +
          a*(∑ i∈I, ‖Z i‖^4) := by
  obtain ⟨K,hK,hm⟩ := eventually_actual_edge_moment hD hγ ha
  refine ⟨K,hK,?_⟩
  filter_upwards [hm] with N hm
  intro he L S T
  obtain ⟨d,n,m,hd,hn,hmd,hm⟩ := hm he
  refine ⟨d,n,m,hd,hn,hmd,?_⟩
  intro r hr σ hσ t ι I Z w hw
  let F (i : ι) (v : ℝ) : ℂ := ((‖offHeightSum N D σ t (Z i) (w i) v‖^2:ℝ):ℂ)
  let R (i : ι) := retainedEdgeCorrelation N T S (offHeightCoeff N D σ t (Z i) (w i)) γ d n m
  obtain ⟨j,hj,hs⟩ := exists_heightBox_le_sample d n (fun v => ∑ i∈I, F i v) m hn
  rw [heightBox_finset_sum,Complex.re_sum,Complex.re_sum] at hs
  let v := (j:ℝ)*d
  have hj' : (j:ℝ)≤(m:ℝ)*n := by exact_mod_cast hj.trans (Nat.mul_le_mul_left m (Nat.sub_le ..))
  refine ⟨v,mul_nonneg (Nat.cast_nonneg _) hd.le,(mul_le_mul_of_nonneg_right hj' hd.le).trans hmd,?_⟩
  have hf (i : ι) (hi : i∈I) : (heightBox d n (F i) m 0).re ≤ (R i).re+a*‖Z i‖^4 := by
    have hh := (Complex.re_le_norm (heightBox d n (F i) m 0-R i)).trans (hm r hr σ hσ t (Z i) (w i) (hw i hi))
    rw [Complex.sub_re] at hh
    linarith only [hh]
  have hu := hs.trans (sum_le_sum hf)
  rw [sum_add_distrib,←mul_sum] at hu
  exact hu

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_actual_edge_sample
