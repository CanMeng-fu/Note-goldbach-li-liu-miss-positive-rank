import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

noncomputable section
open Finset Matrix
open scoped InnerProductSpace
namespace LiLiuRemotePrefix

private theorem eigen_count_of_moments {n m : ℕ} (l : Fin n→ℝ) {δ : ℝ} (hd : 0≤δ)
    (hm : 0<m) (hlo : (n:ℝ)*δ<∑ i,l i)
    (hgap : ((m-1:ℕ):ℝ)*(∑ i,l i^2)<((∑ i,l i)-(n:ℝ)*δ)^2) :
    m≤(univ.filter (fun i => δ≤l i)).card := by
  classical
  let I := univ.filter (fun i => δ≤l i)
  let J := univ.filter (fun i => ¬δ≤l i)
  have hsmall : (∑ i∈J,l i)≤(n:ℝ)*δ := by
    calc
      _ ≤ ∑ i∈J,δ := sum_le_sum fun i hi => le_of_lt (lt_of_not_ge (mem_filter.mp hi).2)
      _ = (J.card:ℝ)*δ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_univ J).trans_eq (Fintype.card_fin n)) hd
  have hsum : (∑ i∈I,l i)+(∑ i∈J,l i)=∑ i,l i := sum_filter_add_sum_filter_not .. 
  have hmass : (∑ i,l i)-(n:ℝ)*δ≤∑ i∈I,l i := by linarith
  have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hlo.le) hmass 2
  have hcs := sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) l
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hcs
  have hrest : (∑ i∈I,l i^2) ≤ ∑ i,l i^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ I) (fun i _ _ => sq_nonneg _)
  by_contra hn
  have hcard : I.card≤m-1 := by change ¬m≤I.card at hn; omega
  have hupper := mul_le_mul (Nat.cast_le.mpr hcard : (I.card:ℝ)≤((m-1:ℕ):ℝ)) hrest
    (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)
  exact (not_lt_of_ge (hsq.trans (hcs.trans hupper))) hgap

/-- A sufficient condition using only the actual trace and the squared
entries of a positive Gram matrix. Equality at the eigenvalue cutoff is allowed. -/
theorem gram_moment_count {ι : Type*} [Fintype ι] {n m : ℕ} (E : Matrix ι (Fin n) ℝ)
    (δ : ℝ) (hm : 0<m) :
    let G := Eᴴ*E
    let T := G.trace
    let Q := ∑ i,∑ j,G i j^2
    (n:ℝ)*δ<T → ((m-1:ℕ):ℝ)*(Q-2*δ*T+(n:ℝ)*δ^2)<(T-(n:ℝ)*δ)^2 →
      m≤(univ.filter (fun i => δ≤(isHermitian_conjTranspose_mul_self E).eigenvalues i)).card := by
  classical
  intro G T Q hT hQ
  let h : G.IsHermitian := isHermitian_conjTranspose_mul_self E
  have h₁ : (∑ i,h.eigenvalues i)=T := by simpa [T,G,h] using h.trace_eq_sum_eigenvalues.symm
  have h₂ : (∑ i,h.eigenvalues i^2)=Q := by
    have htrace : (G^2).trace=∑ i,h.eigenvalues i^2 := by
      conv_lhs => rw [h.spectral_theorem,←map_pow,Unitary.conjStarAlgAut_apply,
        Matrix.trace_mul_cycle,Unitary.coe_star_mul_self,one_mul,Matrix.diagonal_pow,Matrix.trace_diagonal]
      rfl
    rw [←htrace,sq]
    change (∑ i,∑ j,G i j * G j i) = ∑ i,∑ j,G i j^2
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    have hg : G.IsHermitian := h
    have hij : G j i = G i j := by simpa using hg.apply i j
    rw [hij, pow_two]
  have hsum : (∑ i,(h.eigenvalues i-δ))=T-(n:ℝ)*δ := by rw [sum_sub_distrib,h₁]; simp
  have hsq : (∑ i,(h.eigenvalues i-δ)^2)=Q-2*δ*T+(n:ℝ)*δ^2 := by
    simp_rw [show ∀ x : ℝ,(x-δ)^2=x^2-2*δ*x+δ^2 by intro x; ring]
    rw [sum_add_distrib,sum_sub_distrib,←mul_sum,h₁,h₂]
    simp
  have hcnt := eigen_count_of_moments (fun i => h.eigenvalues i-δ) (δ:=0) le_rfl hm
  simp only [mul_zero,sub_zero,hsum,hsq,sub_nonneg] at hcnt
  exact hcnt (sub_pos.mpr hT) hQ

/-- The counted eigenvalues yield an ordinary real coordinate subspace of
the same dimension on which the indicated quadratic floor holds. -/
theorem gram_subspace_of_count {ι : Type*} [Fintype ι] {n m : ℕ}
    (E : Matrix ι (Fin n) ℝ) (δ : ℝ)
    (hc : m≤(univ.filter (fun i => δ≤(isHermitian_conjTranspose_mul_self E).eigenvalues i)).card) :
    ∃ W : Submodule ℝ (Fin n→ℝ), m≤Module.finrank ℝ W ∧
      ∀ y∈W,δ*(∑ i,y i^2) ≤ ∑ a,(∑ i,y i*E a i)^2 := by
  classical
  let G := Eᴴ*E
  let h := isHermitian_conjTranspose_mul_self E
  let b := h.eigenvectorBasis
  let I := univ.filter (fun i => ¬δ≤h.eigenvalues i)
  let V := Submodule.span ℝ (Set.range fun i : I => b i.1)
  let e := WithLp.linearEquiv 2 ℝ (Fin n→ℝ)
  refine ⟨Vᗮ.map e.toLinearMap, ?_, ?_⟩
  · rw [e.finrank_map_eq]
    have hlin : LinearIndependent ℝ (fun i : I => b i.1) :=
      b.orthonormal.linearIndependent.comp _ Subtype.val_injective
    have hv : Module.finrank ℝ V=I.card := by simpa [V] using finrank_span_eq_card hlin
    have ha := V.finrank_add_finrank_orthogonal
    have hp := card_filter_add_card_filter_not (s := (univ : Finset (Fin n))) (fun i => δ≤h.eigenvalues i)
    change _ + I.card = _ at hp
    simp only [card_univ,Fintype.card_fin] at hp
    simp only [finrank_euclideanSpace_fin] at ha
    change m ≤ (univ.filter (fun i => δ≤h.eigenvalues i)).card at hc
    exact hc.trans (show (univ.filter (fun i => δ≤h.eigenvalues i)).card ≤
      Module.finrank ℝ Vᗮ from by omega)
  · rintro y ⟨z,hz,rfl⟩
    let x := b.repr z
    have hx : ∑ i,x i • b i = z := b.sum_repr z
    have he (i : Fin n) : G.toEuclideanLin (b i) = h.eigenvalues i • b i := by
      apply PiLp.ext
      intro j
      exact congrFun (h.mulVec_eigenvectorBasis i) j
    have hs : G.toEuclideanLin z = ∑ i,(x i*h.eigenvalues i) • b i := by
      conv_lhs => rw [←hx,map_sum]
      simp only [map_smul,he,smul_smul]
    have hinner : inner ℝ (E.toEuclideanLin z) (E.toEuclideanLin z) =
        inner ℝ z (G.toEuclideanLin z) := by
      change _ = inner ℝ z (toLpLin 2 2 (Eᴴ*E) z)
      rw [toLpLin_mul_same]
      change _ = inner ℝ z (Eᴴ.toEuclideanLin (E.toEuclideanLin z))
      rw [toEuclideanLin_conjTranspose_eq_adjoint,LinearMap.adjoint_inner_right]
    have henergy : ‖E.toEuclideanLin z‖^2 = ∑ i,(x i)^2*h.eigenvalues i := by
      have hh := congrArg (fun w => inner ℝ w (∑ i,(x i*h.eigenvalues i) • b i)) hx.symm
      rw [←real_inner_self_eq_norm_sq,hinner,hs,hh,b.orthonormal.inner_sum]
      simp [pow_two,mul_assoc]
    have hcoords : (∑ i,(x i)^2)=‖z‖^2 := by
      have hh : (∑ i,‖x i‖^2)=‖z‖^2 := by rw [←EuclideanSpace.norm_sq_eq,b.repr.norm_map]
      simpa only [Real.norm_eq_abs,sq_abs] using hh
    have hfloor : δ*‖z‖^2 ≤ ‖E.toEuclideanLin z‖^2 := by
      rw [←hcoords,henergy,mul_sum]
      refine sum_le_sum fun i _ => ?_
      by_cases hi : δ≤h.eigenvalues i
      · exact (mul_le_mul_of_nonneg_right hi (sq_nonneg (x i))).trans_eq (mul_comm ..)
      · have hmemb : b i ∈ V := Submodule.subset_span ⟨⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩,rfl⟩
        have hx0 : x i=0 := (b.repr_apply_apply z i).trans (hz (b i) hmemb)
        simp [hx0]
    simp only [EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs] at hfloor
    change δ*(∑ i,z i^2) ≤ ∑ a,(∑ i,z i*E a i)^2
    change δ*(∑ i,z i^2) ≤ ∑ a,(∑ i,E a i*z i)^2 at hfloor
    simpa only [mul_comm] using hfloor

end LiLiuRemotePrefix
#print axioms LiLiuRemotePrefix.gram_moment_count
#print axioms LiLiuRemotePrefix.gram_subspace_of_count
