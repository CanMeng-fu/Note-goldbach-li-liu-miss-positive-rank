import RemoteTentCorrelation

noncomputable section
open Finset Matrix
namespace LiLiuRemotePrefix

/-- Extend the coefficient vector by zero on omitted columns. Both its
Euclidean norm and its entire image under the row matrix are preserved. -/
theorem lift_selected_gram_floor {ι : Type*} [Fintype ι] {n s m : ℕ}
    (E : Matrix ι (Fin n) ℝ) (j : Fin s ↪ Fin n) {δ : ℝ}
    {V : Submodule ℝ (Fin s→ℝ)} (hV : m ≤ Module.finrank ℝ V)
    (hl : ∀ y∈V,δ*(∑ i,y i^2) ≤ ∑ v,(∑ i,y i*E v (j i))^2) :
    ∃ W : Submodule ℝ (Fin n→ℝ), m ≤ Module.finrank ℝ W ∧
      ∀ x∈W,δ*(∑ i,x i^2) ≤ ∑ v,(∑ i,x i*E v i)^2 := by
  classical
  let e : (Fin s→ℝ) →ₗ[ℝ] (Fin n→ℝ) :=
    { toFun := fun y => Function.extend j y 0
      map_add' := fun y z => by
        funext i
        by_cases hp : ∃ a,j a=i
        · obtain ⟨a,rfl⟩ := hp
          simp only [Pi.add_apply,j.injective.extend_apply]
        · simp [Function.extend_apply' _ _ _ hp]
      map_smul' := fun c y => by
        funext i
        by_cases hp : ∃ a,j a=i
        · obtain ⟨a,rfl⟩ := hp
          simp only [Pi.smul_apply,j.injective.extend_apply,RingHom.id_apply]
        · simp [Function.extend_apply' _ _ _ hp] }
  have on (y : Fin s→ℝ) (i : Fin s) : e y (j i)=y i := j.injective.extend_apply .. 
  have off (y : Fin s→ℝ) (i : Fin n) (hi : ¬∃ a,j a=i) : e y i=0 :=
    Function.extend_apply' _ _ _ hi
  have inj : Function.Injective e := by
    intro y z hy
    funext i
    simpa only [on] using congrFun hy (j i)
  have sum_on (g : Fin n→ℝ) (hz : ∀ i,(¬∃ a,j a=i) → g i=0) : ∑ i,g i=∑ a,g (j a) := by
    rw [← sum_map univ j g]
    exact (sum_subset (subset_univ _) (fun i _ hi => hz i (by
      rintro ⟨a,rfl⟩
      exact hi (mem_map.mpr ⟨a,mem_univ _,rfl⟩)))).symm
  refine ⟨V.map e,hV.trans_eq (Submodule.equivMapOfInjective e inj V).finrank_eq,?_⟩
  rintro x ⟨y,hy,rfl⟩
  have hs := sum_on (fun i => (e y i)^2) (fun i hi => by simp [off y i hi])
  simp only [on] at hs
  have he (v : ι) := sum_on (fun i => e y i*E v i) (fun i hi => by simp [off y i hi])
  simp only [on] at he
  change δ*(∑ i,(e y i)^2) ≤ ∑ v,(∑ i,e y i*E v i)^2
  simp_rw [hs,he]
  exact hl y hy

/-- A chosen family of columns suffices. The unused diagonal entries
and their correlations do not appear in the hypothesis. -/
theorem rank_of_selected_correlations {ι : Type*} [Fintype ι] {n s m : ℕ}
    (E : Matrix ι (Fin n) ℝ) (j : Fin s ↪ Fin n) (hm : 0<m) (hs : 0<s)
    {D : ℝ} (hD : 0<D) :
    let G := Eᴴ*E
    (∀ i,D ≤ G (j i) (j i)) →
    let R := ∑ a,∑ c,if a=c then 0 else G (j a) (j c)^2/(G (j a) (j a)*G (j c) (j c))
    ((m-1:ℕ):ℝ)*(4*R+(s:ℝ)) < (s:ℝ)^2 →
    ∃ W : Submodule ℝ (Fin n→ℝ), m ≤ Module.finrank ℝ W ∧
      ∀ x∈W,(D/2)*(∑ i,x i^2) ≤ ∑ v,(∑ i,x i*E v i)^2 := by
  intro G hd R hR
  let F : Matrix ι (Fin s) ℝ := fun v i => E v (j i)
  obtain ⟨V,hV,hfloor⟩ := rank_of_correlations F hm hs hD hd hR
  exact lift_selected_gram_floor E j hV hfloor

end LiLiuRemotePrefix
#print axioms LiLiuRemotePrefix.lift_selected_gram_floor
#print axioms LiLiuRemotePrefix.rank_of_selected_correlations
