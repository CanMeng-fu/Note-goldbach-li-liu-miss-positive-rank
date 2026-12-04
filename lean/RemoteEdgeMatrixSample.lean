import RemoteEdgeMatrixPolarization

noncomputable section
open Finset Filter ConditionalGoldbach

namespace LiLiuRemoteSelberg

def probeCorrelation {r : ℕ} (N : ℕ) (D σ : ℝ) (t : Fin r → ℝ) (w : ℕ → ℕ → ℝ)
    (T : ℕ) (γ d : ℝ) (n m : ℕ) : ℝ :=
  ∑ i,∑ j,∑ l : Fin 4, (retainedEdgeCorrelation N T (offHeightEdges N D)
    (offHeightCoeff N D σ t (edgeProbe i j (probePhase l)) w) γ d n m).re

/-- The mesh can be fixed once for each N, before the base frequencies and
all arithmetic masks are selected. The cost of polarization is O(r²). -/
theorem eventually_actual_edge_matrix {D γ : ℝ} (hD : 1≤D) (hγ : 0<γ) :
    ∃ K : ℝ, 0<K ∧ ∃ f : ℕ → ℝ×ℕ×ℕ, ∀ᶠ N : ℕ in atTop, Even N → let L := Real.log N
      let T := ⌊(N:ℝ)/L^16⌋₊
      let (d,n,m) := f N
      0<d ∧ 0<n ∧ (m:ℝ)*n*d≤K*L ∧
      ∀ r : ℕ, (r:ℝ)≤2*L^2 → ∀ σ : ℝ, 0≤σ → ∀ (t : Fin r → ℝ) (w : ℕ → ℕ → ℝ),
        (∀ p q, |w p q|≤1) → ∃ v : ℝ, 0≤v ∧ v≤K*L ∧
          (∑ i,∑ j, ‖edgeMatrix N D σ t w v i j‖^2) ≤
            probeCorrelation N D σ t w T γ d n m+64*(r:ℝ)^2 := by
  classical
  obtain ⟨K,hK,hs⟩ := eventually_actual_edge_sample hD hγ zero_lt_one
  let P (N : ℕ) (u : ℝ×ℕ×ℕ) :=
    let L := Real.log N
    let T := ⌊(N:ℝ)/L^16⌋₊
    let (d,n,m) := u
    0<d ∧ 0<n ∧ (m:ℝ)*n*d≤K*L ∧
      ∀ r : ℕ, (r:ℝ)≤2*L^2 → ∀ σ : ℝ, 0≤σ → ∀ (t : Fin r → ℝ) (w : ℕ → ℕ → ℝ),
        (∀ p q, |w p q|≤1) → ∃ v : ℝ, 0≤v ∧ v≤K*L ∧
        (∑ i,∑ j, ‖edgeMatrix N D σ t w v i j‖^2) ≤
            probeCorrelation N D σ t w T γ d n m+64*(r:ℝ)^2
  let f (N : ℕ) : ℝ×ℕ×ℕ := Classical.epsilon (P N)
  refine ⟨K,hK,f,?_⟩
  filter_upwards [hs] with N hs
  intro he
  obtain ⟨d,n,m,hd,hn,hmd,hs⟩ := hs he
  have hp : P N (d,n,m) := by
    refine ⟨hd,hn,hmd,?_⟩
    intro r hr σ hσ t w hw
    let J := Fin r × Fin r × Fin 4
    let Z (x : J) := edgeProbe x.1 x.2.1 (probePhase x.2.2)
    obtain ⟨v,hv,hv',hbound⟩ := hs r hr σ hσ t J univ Z (fun _ => w) (fun _ _ => hw)
    refine ⟨v,hv,hv',?_⟩
    let A := edgeMatrix N D σ t w v
    have hsum := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => edge_matrix_entry_sq A i j
    have hnorm : (∑ x : J, ‖Z x‖^4) ≤ 64*(r:ℝ)^2 := calc
      _ ≤ ∑ _x : J, (2:ℝ)^4 := sum_le_sum fun x _ => pow_le_pow_left₀ (norm_nonneg _) (edge_probe_norm ..) 4
      _ = _ := by simp [J,Fintype.card_prod]; ring
    rw [one_mul] at hbound
    apply hsum.trans
    apply le_trans _ (add_le_add (le_refl _) hnorm)
    simpa only [J,Z,A,probeCorrelation,Fintype.sum_prod_type,off_height_sum_matrix] using hbound
  have hex : ∃ u,P N u := ⟨(d,n,m),hp⟩
  change P N (f N)
  exact Classical.epsilon_spec hex

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_actual_edge_matrix
