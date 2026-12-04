import RemoteEdgeMatrixSample

noncomputable section
open Finset Filter ConditionalGoldbach Complex
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

def entryEdgeCoeff (N : ℕ) (D σ t u : ℝ) (w : ℕ→ℕ→ℝ) (e : ℕ×ℕ) : ℂ :=
  ratioEntryCoeff N (Real.exp (D*Real.log N)) (line σ t) (line σ u) e*(w e.1 e.2:ℂ)

def directEdgeCorrelation {r : ℕ} (N : ℕ) (D σ : ℝ) (t : Fin r → ℝ) (w : ℕ→ℕ→ℝ)
    (T : ℕ) (γ d : ℝ) (n m : ℕ) : ℝ :=
  ∑ i,∑ j,(retainedEdgeCorrelation N T (offHeightEdges N D)
    (entryEdgeCoeff N D σ (t i) (t j) w) γ d n m).re

private def oneEdgeVector : EuclideanSpace ℂ (Fin 1) := PiLp.single 2 0 1

private theorem entry_modulus {N : ℕ} {D : ℝ} {e : ℕ×ℕ} (he : e∈offHeightEdges N D)
    (σ t u : ℝ) (w : ℕ→ℕ→ℝ) :
    ‖entryEdgeCoeff N D σ t u w e‖ = ‖offHeightCoeff N D σ (fun _ : Fin 1 => 0) oneEdgeVector w e‖ := by
  let X := Real.exp (D*Real.log N)
  have hg := off_edge_geometry he
  have hne := (mem_filter.mp he).2.1
  have base (p : ℕ) :
      longResidueCoeff X (fun _ : Fin 1 => line σ 0) oneEdgeVector p = longColumnCoeff X (σ:ℂ) p := by
    rw [synthesis_column]
    simp [oneEdgeVector,line,PiLp.single_apply]
  have hcol (p : ℕ) (hp : 0<p) (t' : ℝ) : ‖longColumnCoeff X (line σ t') p‖=‖longColumnCoeff X (σ:ℂ) p‖ := by
    rw [show longColumnCoeff X (line σ t') p = _ from translated_column X σ t' hp,norm_mul]
    have unit (x y : ℝ) : ‖heightPhase x y‖=1 := by simp [heightPhase,Complex.norm_exp]
    rw [unit,mul_one]
  simp only [entryEdgeCoeff,ratioEntryCoeff,offHeightCoeff,ite_eq_left hne]
  change ‖longColumnCoeff X (line σ t) e.1*conj (longColumnCoeff X (line σ u) e.2)*
      _*(w e.1 e.2:ℂ)‖=‖longResidueCoeff X _ oneEdgeVector e.1*conj (longResidueCoeff X _ oneEdgeVector e.2)*_*(w e.1 e.2:ℂ)‖
  simp only [base,norm_mul,norm_conj,hcol e.1 hg.1,hcol e.2 hg.2.2.1]

theorem entry_pair_bound {N : ℕ} {D σ : ℝ} (hX : 1<Real.exp (D*Real.log N)) (hσ : 0≤σ)
    (w : ℕ→ℕ→ℝ) (hw : ∀ p q,|w p q|≤1) {i j : ℕ×ℕ}
    (hi : i∈offHeightEdges N D) (hj : j∈offHeightEdges N D) (h : i.2*j.1≤2*(j.2*i.1)) :
    let M := ⌊Real.exp (D*Real.log N)⌋₊
    ‖entryEdgeCoeff N D σ 0 0 w i‖*‖entryEdgeCoeff N D σ 0 0 w j‖ ≤
      2*(Real.log M)^4*((1/(i.2:ℝ))*(1/(j.1:ℝ))) := by
  intro M
  rw [entry_modulus hi,entry_modulus hj]
  have hh := off_height_pair_bound hX hσ (fun _ : Fin 1 => 0) oneEdgeVector w hw
    (off_edge_geometry hi) (off_edge_geometry hj) h
  simpa [M,oneEdgeVector] using hh

/-- The joint sample controls the actual matrix through entrywise correlations.
Its height mesh is independent of the rank and both endpoint frequencies. -/
theorem eventually_direct_edge_sample {D γ a : ℝ} (hD : 1≤D) (hγ : 0<γ) (ha : 0<a) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, Even N → let L := Real.log N
      let T := ⌊(N:ℝ)/L^16⌋₊
      ∃ (d : ℝ) (n m : ℕ), 0<d ∧ 0<n ∧ (m:ℝ)*n*d≤K*L ∧
        ∀ r : ℕ, ∀ σ : ℝ, 0≤σ → ∀ (t : Fin r → ℝ) (w : ℕ→ℕ→ℝ), (∀ p q,|w p q|≤1) →
          ∃ v : ℝ, 0≤v ∧ v≤K*L ∧
            (∑ i,∑ j,‖edgeMatrix N D σ t w v i j‖^2) ≤ directEdgeCorrelation N D σ t w T γ d n m+a*(r:ℝ)^2 := by
  obtain ⟨K,hK,hm⟩ := eventually_rephased_edge_moment hD hγ ha
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨K,hK,?_⟩
  filter_upwards [hm,hl.eventually_ge_atTop 1] with N h hL1
  intro he L T
  obtain ⟨d,n,m,hd,hn,hwide,hh⟩ := h he
  refine ⟨d,n,m,hd,hn,hwide,?_⟩
  intro r σ hσ t w hw
  let S := offHeightEdges N D
  let F (i j : Fin r) (v : ℝ) := ((‖edgeMatrix N D σ t w v i j‖^2:ℝ):ℂ)
  let R (i j : Fin r) := retainedEdgeCorrelation N T S (entryEdgeCoeff N D σ (t i) (t j) w) γ d n m
  have hone : ‖oneEdgeVector‖=1 := by simp [oneEdgeVector]
  have hr : ((1:ℕ):ℝ)≤2*L^2 := by
    change 1≤L at hL1
    rw [Nat.cast_one]
    linarith only [one_le_pow₀ hL1 (n:=2)]
  have err (i j : Fin r) : (heightBox d n (F i j) m 0).re ≤ (R i j).re+a := by
    have h' := hh 1 hr σ hσ (fun _ => 0) oneEdgeVector w hw _ (fun _ he => entry_modulus he σ (t i) (t j) w)
    rw [hone,one_pow,mul_one] at h'
    have h'' := (Complex.re_le_norm _).trans h'
    change (heightBox d n (F i j) m 0 - R i j).re ≤ a at h''
    rw [Complex.sub_re] at h''
    linarith
  obtain ⟨j,hj,hs⟩ := exists_heightBox_le_sample d n (fun v => ∑ i,∑ j,F i j v) m hn
  let v := (j:ℝ)*d
  have hj' : (j:ℝ)≤(m:ℝ)*n := by exact_mod_cast hj.trans (Nat.mul_le_mul_left m (Nat.sub_le ..))
  refine ⟨v,mul_nonneg (Nat.cast_nonneg _) hd.le,(mul_le_mul_of_nonneg_right hj' hd.le).trans hwide,?_⟩
  simp_rw [heightBox_finset_sum,Complex.re_sum] at hs
  have hsum := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => err i j
  change (∑ i,∑ j,‖edgeMatrix N D σ t w v i j‖^2) ≤ _ at hs
  refine hs.trans (hsum.trans_eq ?_)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  dsimp only [directEdgeCorrelation,R,S]
  ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_direct_edge_sample
#print axioms LiLiuRemoteSelberg.entry_pair_bound
