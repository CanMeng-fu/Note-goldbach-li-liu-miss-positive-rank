import RemotePulseArithmetic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

noncomputable section
open Finset MeasureTheory Set ConditionalGoldbach
namespace LiLiuRemotePrefix

def partialWeight (w : ℕ → ℝ) (j : ℕ) := ∑ i ∈ range (j+1), w i

def centered (m : ℕ) (w : ℕ → ℝ) (j : ℕ) :=
  partialWeight w j - (∑ i ∈ range m, partialWeight w i)/(m:ℝ)

def variation (m : ℕ) (w : ℕ → ℝ) := ∑ j ∈ range m, centered m w j ^ 2

private theorem centered_sum (m : ℕ) (w : ℕ → ℝ) : ∑ j ∈ range m, centered m w j = 0 := by
  cases m with
  | zero => simp
  | succ m =>
    simp only [centered,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
    field_simp; ring

private theorem parts (m : ℕ) (w v : ℕ → ℝ) :
    ∑ j ∈ range m, w j*v j =
      (∑ j ∈ range m,w j)*v m - ∑ j ∈ range m, partialWeight w j*(v (j+1)-v j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,sum_range_succ (f:=w),sum_range_succ (f:=fun j => partialWeight w j*(v (j+1)-v j)),ih]
    simp only [partialWeight,sum_range_succ]
    ring

theorem dirichlet_pairing (m : ℕ) (w v : ℕ → ℝ) (h0 : v 0=0) (hm : v m=0) :
    ∑ j ∈ range m,w j*v j = -∑ j ∈ range m,centered m w j*(v (j+1)-v j) := by
  have h := sum_range_sub v m
  rw [hm,h0,sub_zero] at h
  have he : (∑ j ∈ range m,centered m w j*(v (j+1)-v j)) =
      ∑ j ∈ range m,partialWeight w j*(v (j+1)-v j) := by
    simp only [centered,sub_mul,sum_sub_distrib,←mul_sum,h,mul_zero,sub_zero]
  rw [parts,hm,mul_zero,zero_sub,he]

theorem dirichlet_bound (m : ℕ) (w v : ℕ → ℝ) (h0 : v 0=0) (hm : v m=0) :
    (∑ j ∈ range m,w j*v j)^2 ≤ variation m w * ∑ j ∈ range m,(v (j+1)-v j)^2 := by
  rw [dirichlet_pairing m w v h0 hm,neg_sq]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

def optimalNode (m : ℕ) (w : ℕ→ℝ) (j : ℕ) := -∑ i ∈ range j, centered m w i

/-- Equality is attained by node values whose first differences are the
negative centered prefix sums; no sign or size assumption on the weights. -/
theorem optimal_nodes (m : ℕ) (w : ℕ → ℝ) :
    let v := optimalNode m w
    v 0=0 ∧ v m=0 ∧ (∑ j ∈ range m,w j*v j)=variation m w ∧
      (∑ j ∈ range m,(v (j+1)-v j)^2)=variation m w := by
  intro v
  have h0 : v 0=0 := by simp [v,optimalNode]
  have hm : v m=0 := by simp [v,optimalNode,centered_sum]
  have hd (j : ℕ) : v (j+1)-v j = -centered m w j := by simp [v,optimalNode,sum_range_succ]
  refine ⟨h0,hm,?_,?_⟩
  · rw [dirichlet_pairing m w v h0 hm]
    simp only [hd,mul_neg,sum_neg_distrib,neg_neg,variation,sq]
  · simp only [hd,neg_sq,variation]

/-- Each node is preserved by a smooth step profile, flat off its unit cell. -/
def smoothNodes (m : ℕ) (v : ℕ→ℝ) (t : ℝ) :=
  ∑ i ∈ range m,(v (i+1)-v i)*Real.smoothTransition (t-i)

theorem smoothNodes_smooth (m : ℕ) (v : ℕ→ℝ) : ContDiff ℝ 6 (smoothNodes m v) := by
  unfold smoothNodes
  exact ContDiff.sum fun i _ => contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))

theorem smoothNodes_node {m : ℕ} (v : ℕ→ℝ) (h0 : v 0=0) {j : ℕ} (hj : j≤ m) :
    smoothNodes m v (j:ℝ)=v j := by
  have ht (i : ℕ) : Real.smoothTransition ((j:ℝ)-i) = if i<j then 1 else 0 := by
    split_ifs with h
    · apply Real.smoothTransition.one_of_one_le
      have h' : (i:ℝ)+1≤ j := by exact_mod_cast h
      linarith
    · apply Real.smoothTransition.zero_of_nonpos
      exact sub_nonpos.mpr (by exact_mod_cast (le_of_not_gt h))
  simp only [smoothNodes,ht,mul_ite,mul_one,mul_zero,←sum_filter]
  have hs : (range m).filter (fun i => i<j)=range j := by ext i; simp; omega
  rw [hs,sum_range_sub,h0,sub_zero]

theorem smoothNodes_support {m : ℕ} (v : ℕ→ℝ) (hz : v 0=0) (hm : v m=0) :
    tsupport (smoothNodes m v) ⊆ Set.Icc (0:ℝ) m := by
  apply (closure_minimal _ isClosed_Icc)
  intro t ht
  by_contra h
  rcases not_and_or.mp h with h|h
  · have hc (i : ℕ) : Real.smoothTransition (t-i)=0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith [Nat.cast_nonneg (α:=ℝ) i])
    exact ht (by simp [smoothNodes,hc])
  · have hc (i : ℕ) (hi : i∈range m) : Real.smoothTransition (t-i)=1 := by
      apply Real.smoothTransition.one_of_one_le
      have h' : (i:ℝ)+1≤ m := by exact_mod_cast mem_range.mp hi
      linarith
    have he : smoothNodes m v t=∑ i ∈ range m,(v (i+1)-v i) := sum_congr rfl (fun i hi => by rw [hc i hi,mul_one])
    exact ht (by rw [he,sum_range_sub,hz,hm,sub_zero])

private theorem on_cell {m j : ℕ} (v : ℕ→ℝ) (hj : j < m) {t : ℝ}
    (ht : t ∈ Set.Ioo (j:ℝ) ((j:ℝ)+1)) :
    smoothNodes m v t = smoothNodes m v (j:ℝ)+(v (j+1)-v j)*Real.smoothTransition (t-j) := by
  apply sub_eq_iff_eq_add'.mp
  unfold smoothNodes
  rw [←sum_sub_distrib,sum_eq_single_of_mem j (mem_range.mpr hj)]
  · simp
  · intro i _ hi
    rcases lt_or_gt_of_ne hi with h|h
    · have h' : (i:ℝ)+1≤ j := by exact_mod_cast h
      rw [Real.smoothTransition.one_of_one_le (show 1≤t-i by linarith [ht.1]),
        Real.smoothTransition.one_of_one_le (show 1≤(j:ℝ)-i by linarith)]
      ring
    · have h' : (j:ℝ)+1≤ i := by exact_mod_cast h
      rw [Real.smoothTransition.zero_of_nonpos (show t-i≤0 by linarith [ht.2]),
        Real.smoothTransition.zero_of_nonpos (show (j:ℝ)-i≤0 by linarith)]
      ring

def stepEnergy := ∫ t in (0:ℝ)..1,deriv Real.smoothTransition t^2

/-- Interpolation in every cell costs the same fixed derivative-energy factor.
The formula includes adjacent nodes of arbitrary signs. -/
theorem smoothNodes_energy (m : ℕ) (v : ℕ→ℝ) :
    (∫ t in (0:ℝ)..(m:ℝ),deriv (smoothNodes m v) t^2)=
      stepEnergy*∑ j ∈ range m,(v (j+1)-v j)^2 := by
  have hdiff : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hs := (smoothNodes_smooth m v).continuous_deriv (by decide)
  have cell (j : ℕ) (hj : j < m) :
      (∫ t in (j:ℝ)..((j:ℝ)+1),deriv (smoothNodes m v) t^2)=
      stepEnergy*(v (j+1)-v j)^2 := by
    have he : (∫ t in (j:ℝ)..((j:ℝ)+1),deriv (smoothNodes m v) t^2) =
        ∫ t in (j:ℝ)..((j:ℝ)+1),(v (j+1)-v j)^2*deriv Real.smoothTransition (t-j)^2 := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
      intro t ht
      have heq : smoothNodes m v =ᶠ[nhds t] (fun y => smoothNodes m v (j:ℝ)+(v (j+1)-v j)*Real.smoothTransition (y-j)) :=
        Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) (fun _ h => on_cell v hj h)
      have hh := ((hdiff.differentiable (by decide) (t-j)).hasDerivAt.comp t ((hasDerivAt_id t).sub_const (j:ℝ))).const_mul (v (j+1)-v j)
      have hh' := hh.const_add (smoothNodes m v (j:ℝ))
      change deriv (smoothNodes m v) t^2 = _
      have hval : deriv (smoothNodes m v) t = (v (j+1)-v j)*(deriv Real.smoothTransition (t-j)*1) := heq.deriv_eq.trans hh'.deriv
      rw [hval]; simp only [mul_one,mul_pow]
    rw [he,intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_right (fun y : ℝ => deriv Real.smoothTransition y^2)]
    simp [stepEnergy,mul_comm]
  have h := intervalIntegral.sum_integral_adjacent_intervals (μ:=volume) (a:=fun j : ℕ => (j:ℝ)) (n:=m)
    (fun j _ => (hs.pow 2).intervalIntegrable (j:ℝ) ((j+1:ℕ):ℝ))
  simp only [Nat.cast_zero,Nat.cast_succ,Pi.pow_apply] at h
  rw [←h,mul_sum]
  exact sum_congr rfl fun j hj => cell j (mem_range.mp hj)

end LiLiuRemotePrefix
#print axioms LiLiuRemotePrefix.dirichlet_pairing
#print axioms LiLiuRemotePrefix.dirichlet_bound
#print axioms LiLiuRemotePrefix.optimal_nodes
#print axioms LiLiuRemotePrefix.smoothNodes_smooth
#print axioms LiLiuRemotePrefix.smoothNodes_node
#print axioms LiLiuRemotePrefix.smoothNodes_support
#print axioms LiLiuRemotePrefix.smoothNodes_energy
