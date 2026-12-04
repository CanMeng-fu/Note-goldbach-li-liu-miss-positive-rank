import RemoteActualEdgeSample
import RemoteFrobeniusSubspace

noncomputable section
open Finset ConditionalGoldbach Complex
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

def edgeMatrix {r : ℕ} (N : ℕ) (D σ : ℝ) (t : Fin r → ℝ) (w : ℕ → ℕ → ℝ) (v : ℝ) :
    Matrix (Fin r) (Fin r) ℂ := fun i j =>
  ∑ e∈offHeightEdges N D, ratioEntryCoeff N (Real.exp (D*Real.log N)) (line σ (t i)) (line σ (t j)) e *
    (w e.1 e.2:ℂ) * Complex.exp (I*((offHeightFreq e*v:ℝ):ℂ))

def edgeMatrixForm {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (z : EuclideanSpace ℂ (Fin r)) :=
  ∑ i, ∑ j, z i*conj (z j)*A i j

theorem off_height_sum_matrix {r : ℕ} (N : ℕ) (D σ : ℝ) (t : Fin r → ℝ)
    (z : EuclideanSpace ℂ (Fin r)) (w : ℕ → ℕ → ℝ) (v : ℝ) :
    offHeightSum N D σ t z w v = edgeMatrixForm (edgeMatrix N D σ t w v) z := by
  let S := offHeightEdges N D
  let X := Real.exp (D*Real.log N)
  let F (i j : Fin r) (e : ℕ×ℕ) := z i*conj (z j)*(ratioEntryCoeff N X (line σ (t i)) (line σ (t j)) e *
    (w e.1 e.2:ℂ)*Complex.exp (I*((offHeightFreq e*v:ℝ):ℂ)))
  rw [off_height_sum_edges]
  calc
    _ = ∑ e∈S,∑ i,∑ j,F i j e := by
      apply sum_congr rfl fun e he => ?_
      have hne := (mem_filter.mp he).2.1
      simp only [offHeightCoeff,ite_eq_left hne,synthesis_column,map_sum,map_mul,sum_mul,mul_sum]
      conv_lhs => rw [sum_comm]
      apply sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      dsimp only [F,ratioEntryCoeff,X]; ring
    _ = ∑ i,∑ e∈S,∑ j,F i j e := sum_comm
    _ = ∑ i,∑ j,∑ e∈S,F i j e := sum_congr rfl fun _ _ => sum_comm
    _ = _ := by simp only [edgeMatrixForm,edgeMatrix,S,F,X,mul_sum]

def edgeProbe {r : ℕ} (i j : Fin r) (a : ℂ) : EuclideanSpace ℂ (Fin r) :=
  PiLp.single 2 i 1 + PiLp.single 2 j a

def probePhase : Fin 4 → ℂ := ![1,-1,I,-I]

theorem edge_probe_norm {r : ℕ} (i j : Fin r) (l : Fin 4) : ‖edgeProbe i j (probePhase l)‖≤2 := by
  apply (norm_add_le ..).trans
  simp only [PiLp.norm_single,norm_one]
  fin_cases l <;> simp [probePhase] <;> norm_num

private theorem probe_value {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (i j : Fin r) (a : ℂ) :
    edgeMatrixForm A (edgeProbe i j a) = A i i + conj a*A i j + a*A j i + a*conj a*A j j := by
  have hs (f : Fin r → ℂ) : (∑ k, edgeProbe i j a k*f k) = f i+a*f j := by
    simp [edgeProbe,PiLp.add_apply,PiLp.single_apply,add_mul,sum_add_distrib,ite_mul]
  have ht (f : Fin r → ℂ) : (∑ k,conj (edgeProbe i j a k)*f k)= f i+conj a*f j := by
    have hh := congrArg (starRingEnd ℂ) (hs (fun k => conj (f k)))
    simpa only [map_sum,map_mul,map_add,RingHomCompTriple.comp_apply,RingHom.id_apply] using hh
  dsimp only [edgeMatrixForm]
  simp_rw [mul_assoc,←mul_sum]
  rw [hs,ht,ht]
  ring

theorem edge_matrix_entry_sq {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (i j : Fin r) :
    ‖A i j‖^2 ≤ ∑ l : Fin 4, ‖edgeMatrixForm A (edgeProbe i j (probePhase l))‖^2 := by
  let Q (l : Fin 4) := edgeMatrixForm A (edgeProbe i j (probePhase l))
  have hid : (4:ℂ)*A i j=(Q 0-Q 1)+I*(Q 2-Q 3) := by
    simp only [Q,probe_value,probePhase]
    norm_num [Complex.ext_iff,Complex.add_re,Complex.mul_re,Complex.mul_im,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im]
    constructor <;> ring
  have ht : 4*‖A i j‖ ≤ (‖Q 0‖+‖Q 1‖)+(‖Q 2‖+‖Q 3‖) := by
    calc
      _ = ‖(4:ℂ)*A i j‖ := by rw [norm_mul]; norm_num
      _ ≤ ‖Q 0-Q 1‖+‖I*(Q 2-Q 3)‖ := hid ▸ norm_add_le .. 
      _ ≤ _ := by rw [norm_mul,Complex.norm_I,one_mul]; exact add_le_add (norm_sub_le ..) (norm_sub_le ..)
  change ‖A i j‖^2 ≤ ∑ l : Fin 4, ‖Q l‖^2
  rw [Fin.sum_univ_four]
  have hsq := pow_le_pow_left₀ (by positivity : 0≤4*‖A i j‖) ht 2
  nlinarith only [hsq,sq_nonneg (‖Q 0‖-‖Q 1‖),sq_nonneg (‖Q 0‖-‖Q 2‖),
    sq_nonneg (‖Q 0‖-‖Q 3‖),sq_nonneg (‖Q 1‖-‖Q 2‖),sq_nonneg (‖Q 1‖-‖Q 3‖),
    sq_nonneg (‖Q 2‖-‖Q 3‖),sq_nonneg ‖A i j‖]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.off_height_sum_matrix
#print axioms LiLiuRemoteSelberg.edge_probe_norm
#print axioms LiLiuRemoteSelberg.edge_matrix_entry_sq
