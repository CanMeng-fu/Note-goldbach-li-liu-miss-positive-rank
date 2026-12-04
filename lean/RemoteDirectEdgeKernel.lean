import RemoteDirectEdgeSample
import RemoteFejerDecay

noncomputable section
open Finset ConditionalGoldbach Complex
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

def endpointKernel {r : ℕ} (t : Fin r → ℝ) (x : ℝ) : ℂ := ∑ i,heightPhase x (t i)

private theorem phase_difference (x y t : ℝ) :
    heightPhase x t*conj (heightPhase y t)=heightPhase (x-y) t := by
  simp only [heightPhase,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,←Complex.exp_add]
  congr 1
  push_cast
  ring

theorem entry_phase {N : ℕ} {D : ℝ} {e : ℕ×ℕ} (he : e∈offHeightEdges N D)
    (σ t u : ℝ) (w : ℕ→ℕ→ℝ) :
    entryEdgeCoeff N D σ t u w e=entryEdgeCoeff N D σ 0 0 w e*
      heightPhase (-Real.log e.1) t*conj (heightPhase (-Real.log e.2) u) := by
  let X := Real.exp (D*Real.log N)
  have hg := off_edge_geometry he
  have col (p : ℕ) (hp : 0<p) (t' : ℝ) : longColumnCoeff X (line σ t') p =
      longColumnCoeff X (σ:ℂ) p*heightPhase (-Real.log p) t' := translated_column X σ t' hp
  unfold entryEdgeCoeff ratioEntryCoeff
  change longColumnCoeff X _ _ * conj (longColumnCoeff X _ _) * _ * _ =
    (longColumnCoeff X _ _ * conj (longColumnCoeff X _ _) * _ * _) * _ * _
  rw [col _ hg.1 t,col _ hg.2.2.1 u,col _ hg.1 0,col _ hg.2.2.1 0]
  simp only [heightPhase,mul_zero,ofReal_zero,Complex.exp_zero,mul_one,map_mul]
  ring

private theorem entry_product {N : ℕ} {D : ℝ} {e f : ℕ×ℕ}
    (he : e∈offHeightEdges N D) (hf : f∈offHeightEdges N D) (σ t u : ℝ) (w : ℕ→ℕ→ℝ) :
    entryEdgeCoeff N D σ t u w e*conj (entryEdgeCoeff N D σ t u w f) =
      (entryEdgeCoeff N D σ 0 0 w e*conj (entryEdgeCoeff N D σ 0 0 w f))*
        heightPhase (Real.log f.1-Real.log e.1) t*heightPhase (Real.log e.2-Real.log f.2) u := by
  rw [entry_phase he,entry_phase hf]
  simp only [map_mul,RingHomCompTriple.comp_apply,RingHom.id_apply]
  rw [show Real.log f.1-Real.log e.1 = -Real.log e.1- -Real.log f.1 by ring,
    show Real.log e.2-Real.log f.2 = -Real.log f.2- -Real.log e.2 by ring,←phase_difference,←phase_difference]
  ring

/-- Exact scalar form of the retained correlations. Each endpoint supplies
one finite Fourier kernel, including its phase. -/
theorem direct_edge_kernel_identity {r : ℕ} (N : ℕ) (D σ : ℝ) (t : Fin r → ℝ)
    (w : ℕ→ℕ→ℝ) (T : ℕ) (γ d : ℝ) (n m : ℕ) :
    let S := offHeightEdges N D
    let b := entryEdgeCoeff N D σ 0 0 w
    directEdgeCorrelation N D σ t w T γ d n m =
      (∑ e∈S,∑ f∈S,if abs (offHeightFreq e-offHeightFreq f)<γ ∧ ¬parallelEdgeBand 1 T e f ∧
        ¬parallelEdgeBand N T e f then b e*conj (b f)*(boxFactor d n (offHeightFreq e-offHeightFreq f))^m*
          endpointKernel t (Real.log f.1-Real.log e.1)*endpointKernel t (Real.log e.2-Real.log f.2)
        else 0).re := by
  intro S b
  let P := fun e f => abs (offHeightFreq e-offHeightFreq f)<γ ∧ ¬parallelEdgeBand 1 T e f ∧ ¬parallelEdgeBand N T e f
  let A := fun i j e f => if P e f then entryEdgeCoeff N D σ (t i) (t j) w e*
    conj (entryEdgeCoeff N D σ (t i) (t j) w f)*(boxFactor d n (offHeightFreq e-offHeightFreq f))^m else 0
  change (∑ i,∑ j,(∑ e∈S,∑ f∈S,A i j e f).re)=_
  simp_rw [←Complex.re_sum]
  apply congrArg Complex.re
  calc
    _ = ∑ i,∑ e∈S,∑ f∈S,∑ j,A i j e f := by
      refine sum_congr rfl fun i _ => ?_
      calc
        _ = ∑ e∈S,∑ j,∑ f∈S,A i j e f := sum_comm
        _ = _ := sum_congr rfl fun e _ => sum_comm
    _ = ∑ e∈S,∑ i,∑ f∈S,∑ j,A i j e f := sum_comm
    _ = ∑ e∈S,∑ f∈S,∑ i,∑ j,A i j e f := sum_congr rfl fun e _ => sum_comm
    _ = _ := by
      refine sum_congr rfl fun e he => sum_congr rfl fun f hf => ?_
      by_cases h : P e f
      · simp only [A,ite_eq_left h,show (abs (offHeightFreq e-offHeightFreq f)<γ ∧
          ¬parallelEdgeBand 1 T e f ∧ ¬parallelEdgeBand N T e f) from h,endpointKernel,mul_sum,sum_mul]
        conv_rhs => rw [sum_comm]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [entry_product he hf]
        dsimp only [b]
        ring
      · simp [A,P,h]

theorem endpoint_kernel_bound (r : ℕ) (c L x : ℝ)
    (hx : heightPhase x (gridHeight c L 1)≠1) :
    ‖endpointKernel (fun i : Fin r => gridHeight c L i) x‖^2 ≤
      min ((r:ℝ)^2) (4/‖1-heightPhase x (gridHeight c L 1)‖^2) :=
  le_min (gridFrequencyWeight_le_sq r c L x) (gridFrequencyWeight_le_inv_sq r hx)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.direct_edge_kernel_identity
#print axioms LiLiuRemoteSelberg.endpoint_kernel_bound
