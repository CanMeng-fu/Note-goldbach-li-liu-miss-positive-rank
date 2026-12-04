import RemotePrefixArithmeticTransfer

noncomputable section
open Finset
namespace LiLiuRemotePrefix

/-- Centered prefix sums as a real vector on a common window. -/
def prefixSignal (m : ℕ) (w : ℕ→ℝ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun j : Fin m => centered m w j)

theorem prefixSignal_norm (m : ℕ) (w : ℕ→ℝ) :
    ‖prefixSignal m w‖^2=variation m w := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [prefixSignal,WithLp.ofLp_toLp,Real.norm_eq_abs,sq_abs]
  exact Fin.sum_univ_eq_sum_range (fun j : ℕ => centered m w j^2) m

/-- Every real linear family of rows induces a linear family of the actual
smooth optimal tests, including the centering and nodal integration. -/
def shellTestMap {E : Type*} [AddCommGroup E] [Module ℝ E] (M A m : ℕ)
    (W : E →ₗ[ℝ] (ℕ→ℝ)) : E →ₗ[ℝ] (ℝ→ℝ) where
  toFun x := shellTest M A m (W x)
  map_add' x y := by
    have cen (j : ℕ) : centered m (W (x+y)) j=centered m (W x) j+centered m (W y) j := by
      simp only [centered,partialWeight,map_add,Pi.add_apply,sum_add_distrib,add_div]; ring
    have nodes (j : ℕ) : optimalNode m (W (x+y)) j=optimalNode m (W x) j+optimalNode m (W y) j := by
      simp only [optimalNode,cen,sum_add_distrib]; ring
    funext t
    simp only [Pi.add_apply,shellTest,smoothNodes]
    rw [←sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [nodes,nodes]; ring
  map_smul' c x := by
    have cen (j : ℕ) : centered m (W (c • x)) j=c*centered m (W x) j := by
      simp only [centered,partialWeight,map_smul,Pi.smul_apply,smul_eq_mul,←mul_sum]; ring
    have nodes (j : ℕ) : optimalNode m (W (c • x)) j=c*optimalNode m (W x) j := by
      simp only [optimalNode,cen,←mul_sum]; ring
    funext t
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,shellTest,smoothNodes]
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [nodes,nodes]; ring

/-- Imposing all J coarse nodal zeros costs at most J real dimensions of
a whole coefficient subspace, even when the row map has a kernel. -/
theorem coarse_zero_subspace {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (F : E →ₗ[ℝ] (ℝ→ℝ)) (P : Submodule ℝ E) (J : ℕ) :
    ∃ X : Submodule ℝ E, X≤P ∧ Module.finrank ℝ P≤Module.finrank ℝ X+J ∧
      ∀ x∈X,∀ j<J,F x ((j:ℝ)/J)=0 := by
  let A : P →ₗ[ℝ] (Fin J→ℝ) := LinearMap.pi (fun j => (LinearMap.proj ((j:ℝ)/J)).comp (F.comp P.subtype))
  let X := A.ker.map P.subtype
  have hdim : Module.finrank ℝ X=Module.finrank ℝ A.ker := P.finrank_map_subtype_eq A.ker
  have h := A.finrank_range_add_finrank_ker
  have hcap := Submodule.finrank_le (LinearMap.range A)
  rw [Module.finrank_fin_fun] at hcap
  refine ⟨X,?_,by omega,?_⟩
  · rintro x ⟨y,_,rfl⟩; exact y.property
  · rintro x ⟨y,hy,rfl⟩ j hj
    exact congrFun (LinearMap.mem_ker.mp hy) (⟨j,hj⟩ : Fin J)

end LiLiuRemotePrefix
#print axioms LiLiuRemotePrefix.prefixSignal_norm
#print axioms LiLiuRemotePrefix.shellTestMap
#print axioms LiLiuRemotePrefix.coarse_zero_subspace
