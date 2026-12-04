import RemoteGramMoments

noncomputable section
open Finset Matrix
namespace LiLiuRemotePrefix

/-- The exact finite-dimensional moment budget after normalizing the columns. -/
theorem rank_of_correlations {ι : Type*} [Fintype ι] {n m : ℕ}
    (E : Matrix ι (Fin n) ℝ) (hm : 0<m) (hn : 0<n)
    {D : ℝ} (hD : 0<D) :
    let G := Eᴴ*E
    (∀ i,D ≤ G i i) →
    let R := ∑ i,∑ j,if i=j then 0 else (G i j)^2/(G i i*G j j)
    ((m-1:ℕ):ℝ)*(4*R+(n:ℝ)) < (n:ℝ)^2 →
    ∃ W : Submodule ℝ (Fin n→ℝ), m ≤ Module.finrank ℝ W ∧
      ∀ x∈W,(D/2)*(∑ i,x i^2) ≤ ∑ v,(∑ i,x i*E v i)^2 := by
  classical
  intro G hd R hoff
  let d (i : Fin n) := Real.sqrt (G i i)
  have pd (i : Fin n) : 0<d i := Real.sqrt_pos.mpr (hD.trans_le (hd i))
  have sqd (i : Fin n) : d i^2=G i i := Real.sq_sqrt ((hD.trans_le (hd i)).le)
  let F : Matrix ι (Fin n) ℝ := fun v i => E v i/d i
  let H := Fᴴ*F
  have entry (i j : Fin n) : H i j=G i j/(d i*d j) := by
    change (∑ v,star (F v i)*F v j)=(∑ v,star (E v i)*E v j)/_
    simp only [F,star_trivial,sum_div,mul_div_mul_comm]
  have diag (i : Fin n) : H i i=1 := by
    rw [entry,←sq,sqd,div_self (hD.trans_le (hd i)).ne']
  have tr : H.trace=(n:ℝ) := by
    change (∑ i,H i i)=_
    simp only [diag,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  have frob : (∑ i,∑ j,H i j^2) = (n:ℝ)+R := by
    have he (i j : Fin n) : H i j^2=(if i=j then 1 else 0)+
        (if i=j then 0 else (G i j)^2/(G i i*G j j)) := by
      by_cases hij : i=j
      · subst j; simp [diag]
      · simp only [hij,ite_false,zero_add,entry,div_pow,mul_pow,sqd]
    simp_rw [he,sum_add_distrib]
    simp [R]
  have npos : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have hcnt := gram_moment_count F (1/2) hm
  change (n:ℝ)*(1/2)<H.trace → _ → _ at hcnt
  have hQ : ((m-1:ℕ):ℝ)*((∑ i,∑ j,H i j^2)-2*(1/2)*H.trace+(n:ℝ)*(1/2)^2) <
      (H.trace-(n:ℝ)*(1/2))^2 := by
    rw [tr,frob]
    nlinarith only [hoff]
  obtain ⟨V,hV,hl⟩ := gram_subspace_of_count F (1/2) (hcnt (by rw [tr]; linarith) hQ)
  let e : (Fin n→ℝ) ≃ₗ[ℝ] (Fin n→ℝ) :=
    { toFun := fun y i => y i/d i
      invFun := fun x i => x i*d i
      left_inv := fun y => by funext i; exact div_mul_cancel₀ _ (pd i).ne'
      right_inv := fun x => by funext i; exact mul_div_cancel_right₀ _ (pd i).ne'
      map_add' := fun y z => by funext i; exact add_div .. 
      map_smul' := fun c y => by funext i; change (c*y i)/_=c*(y i/_); ring }
  refine ⟨V.map e.toLinearMap,?_,?_⟩
  · rwa [e.finrank_map_eq]
  · rintro x ⟨y,hy,rfl⟩
    have hpart (i : Fin n) : D*(y i/d i)^2 ≤ y i^2 := by
      rw [div_pow,←mul_div_assoc,div_le_iff₀ (sq_pos_of_pos (pd i)),sqd]
      nlinarith only [mul_le_mul_of_nonneg_right (hd i) (sq_nonneg (y i))]
    have hh := sum_le_sum (s:=univ) (fun i _ => hpart i)
    rw [←mul_sum] at hh
    have he (v : ι) : (∑ i,y i*F v i)=∑ i,(y i/d i)*E v i := by
      apply sum_congr rfl; intro i _; dsimp only [F]; ring
    have hy' := hl y hy
    simp_rw [he] at hy'
    change (D/2)*(∑ i,(y i/d i)^2) ≤ ∑ v,(∑ i,(y i/d i)*E v i)^2
    linarith only [hh,hy']

/-- Rows may have arbitrarily different sizes. A small total of squared
normalized correlations between distinct rows suffices on half the
coefficient space. All conditions involve only the original real rows. -/
theorem half_rank_of_correlations {ι : Type*} [Fintype ι] {n m : ℕ}
    (E : Matrix ι (Fin n) ℝ) (hm : 0<m) (hn : 2*m ≤ n)
    {D : ℝ} (hD : 0<D) :
    let G := Eᴴ*E
    (∀ i,D ≤ G i i) →
    (∑ i,∑ j,if i=j then 0 else (G i j)^2/(G i i*G j j)) ≤ (n:ℝ)/4 →
    ∃ W : Submodule ℝ (Fin n→ℝ), m ≤ Module.finrank ℝ W ∧
      ∀ x∈W,(D/2)*(∑ i,x i^2) ≤ ∑ v,(∑ i,x i*E v i)^2 := by
  intro G hd hoff
  let R := ∑ i,∑ j,if i=j then 0 else (G i j)^2/(G i i*G j j)
  change R ≤ (n:ℝ)/4 at hoff
  have hpos : 0<n := by omega
  apply rank_of_correlations E hm hpos hD hd
  have hs : ((m-1:ℕ):ℝ)<(n:ℝ)/2 := by
    exact (lt_div_iff₀ (by norm_num)).mpr (by exact_mod_cast (show (m-1)*2<n by omega))
  have hb : 4*R+(n:ℝ) ≤ 2*n := by linarith only [hoff]
  change ((m-1:ℕ):ℝ)*(4*R+(n:ℝ)) < (n:ℝ)^2
  nlinarith only [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) (m-1)),
    mul_lt_mul_of_pos_right hs (show 0<2*(n:ℝ) by positivity)]

end LiLiuRemotePrefix
#print axioms LiLiuRemotePrefix.rank_of_correlations
#print axioms LiLiuRemotePrefix.half_rank_of_correlations
