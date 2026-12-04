import RemoteParallelEdgeScale
import RemoteBoxFactorBound
import RemoteImbalanceRatio

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

def retainedEdgeCorrelation (N T : ℕ) (S : Finset (ℕ×ℕ)) (b : ℕ×ℕ → ℂ) (γ d : ℝ) (n m : ℕ) : ℂ :=
  ∑ i∈S,∑ j∈S, if abs (offHeightFreq i-offHeightFreq j)<γ ∧
    ¬parallelEdgeBand 1 T i j ∧ ¬parallelEdgeBand N T i j then
    b i*conj (b j)*(boxFactor d n (offHeightFreq i-offHeightFreq j))^m else 0

theorem retained_edge_support {N M T : ℕ} {γ : ℝ} (hγ : γ≤Real.log 2) {i j : ℕ×ℕ}
    (hi : invertibleResidueEdge N M i) (hj : invertibleResidueEdge N M j)
    (hg : abs (offHeightFreq i-offHeightFreq j)<γ) (h₁ : ¬parallelEdgeBand 1 T i j)
    (h₂ : ¬parallelEdgeBand N T i j) :
    (T:ℤ)<abs (slopeDet i j) ∧ (((i.2:ZMod N)*j.1=(j.2:ZMod N)*i.1) →
      (T:ℤ)*N<abs (slopeDet i j)) := by
  have hclose {a b : ℕ×ℕ} (ha : invertibleResidueEdge N M a) (hb : invertibleResidueEdge N M b)
      (hh : abs (offHeightFreq a-offHeightFreq b)<γ) : a.2*b.1 ≤ 2*(b.2*a.1) := by
    apply imbalance_cross_le_twice_of_gap (N:=1) (by decide) ha.1 ha.2.2.1 hb.1 hb.2.2.1
    simpa only [imbalanceFreq,Nat.mul_one,offHeightFreq] using hh.trans_le hγ
  have hl := hclose hi hj hg
  have hr := hclose hj hi (by rwa [abs_sub_comm])
  refine ⟨lt_of_not_ge (fun h => h₁ ⟨Subsingleton.elim ..,by simpa using h,hl,hr⟩),?_⟩
  exact fun h => lt_of_not_ge (fun h' => h₂ ⟨h,h',hl,hr⟩)

theorem edge_box_remainder {N T : ℕ} (S : Finset (ℕ×ℕ)) (b : ℕ×ℕ → ℂ)
    (γ d ε : ℝ) (n m : ℕ) (hn : 0<n) (hε : 0≤ε)
    (hgap : ∀ i∈S, ∀ j∈S, γ≤abs (offHeightFreq i-offHeightFreq j) →
      ‖boxFactor d n (offHeightFreq i-offHeightFreq j)‖^m≤ε) :
    let H (g : ℕ) := ∑ i∈S,∑ j∈S, if parallelEdgeBand g T i j then ‖b i‖*‖b j‖ else 0
    ‖heightBox d n (fun v => ((‖∑ i∈S, b i*Complex.exp (I*((offHeightFreq i*v:ℝ):ℂ))‖^2:ℝ):ℂ)) m 0 -
      retainedEdgeCorrelation N T S b γ d n m‖ ≤ H 1+H N+(∑ i∈S, ‖b i‖)^2*ε := by
  classical
  intro H
  let gap (i j : ℕ×ℕ) := offHeightFreq i-offHeightFreq j
  let u (i j : ℕ×ℕ) := ‖b i‖*‖b j‖
  let B (g : ℕ) (i j : ℕ×ℕ) := if parallelEdgeBand g T i j then u i j else 0
  let P (i j : ℕ×ℕ) := abs (gap i j)<γ ∧ ¬parallelEdgeBand 1 T i j ∧ ¬parallelEdgeBand N T i j
  let K (i j : ℕ×ℕ) := b i*conj (b j)*(boxFactor d n (gap i j))^m
  have hB (g : ℕ) (i j : ℕ×ℕ) : 0≤B g i j := by dsimp only [B,u]; split <;> positivity
  have hcell (i : ℕ×ℕ) (hi : i∈S) (j : ℕ×ℕ) (hj : j∈S) :
      ‖K i j-(if P i j then K i j else 0)‖ ≤ B 1 i j+B N i j+u i j*ε := by
    have hu : 0≤u i j := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hnorm : ‖K i j‖=u i j*‖boxFactor d n (gap i j)‖^m := by simp only [K,u,norm_mul,norm_conj,norm_pow]
    have hsmall : ‖K i j‖≤u i j := hnorm.le.trans (mul_le_of_le_one_right hu
      (pow_le_one₀ (norm_nonneg _) (boxFactor_norm_le_one ..)))
    by_cases hp : P i j
    · simp only [ite_eq_left hp,sub_self,norm_zero]
      exact add_nonneg (add_nonneg (hB ..) (hB ..)) (mul_nonneg hu hε)
    rw [ite_eq_right hp,sub_zero]
    by_cases h₁ : parallelEdgeBand 1 T i j
    · have h := hB N i j
      rw [show B 1 i j=u i j from ite_eq_left h₁]
      linarith only [hsmall,h,mul_nonneg hu hε]
    by_cases h₂ : parallelEdgeBand N T i j
    · have h := hB 1 i j
      rw [show B N i j=u i j from ite_eq_left h₂]
      linarith only [hsmall,h,mul_nonneg hu hε]
    have hfar : γ≤abs (gap i j) := le_of_not_gt (fun h => hp ⟨h,h₁,h₂⟩)
    exact (hnorm.le.trans (mul_le_mul_of_nonneg_left (hgap i hi j hj hfar) hu)).trans
      (le_add_of_nonneg_left (add_nonneg (hB ..) (hB ..)))
  have hdiag (i : ℕ×ℕ) : K i i=((‖b i‖^2:ℝ):ℂ) := by
    simp only [K,gap,sub_self]
    rw [show boxFactor d n 0=1 from (by simp [boxFactor,hn.ne']),one_pow,mul_one,Complex.mul_conj',Complex.ofReal_pow]
  have hx := heightBox_second_moment S b offHeightFreq d n m hn
  rw [show ((∑ i∈S,‖b i‖^2:ℝ):ℂ)=∑ i∈S,K i i by simp only [hdiag,ofReal_sum],←sum_add_distrib] at hx
  have hall : ∑ i∈S,(K i i+∑ j∈S.erase i,K i j) = ∑ i∈S,∑ j∈S,K i j := by
    apply sum_congr rfl fun i hi => ?_
    rw [add_comm,sum_erase_add _ _ hi]
  change _ = ∑ i∈S,(K i i+∑ j∈S.erase i,K i j) at hx
  rw [hx,hall,retainedEdgeCorrelation,←sum_sub_distrib]
  simp_rw [←sum_sub_distrib]
  apply ((norm_sum_le ..).trans (sum_le_sum fun i hi => (norm_sum_le ..).trans (sum_le_sum (hcell i hi)))).trans_eq
  change (∑ i∈S,∑ j∈S,(B 1 i j+B N i j+u i j*ε)) = _
  simp only [sum_add_distrib]
  congr 1
  simp only [u,sq,mul_sum,sum_mul]
  apply sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.edge_box_remainder
#print axioms LiLiuRemoteSelberg.retained_edge_support
