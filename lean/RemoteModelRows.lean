import RemoteModelLattice
import RemoteModelDivisors
import RemoteCoprimeMobiusWeight

noncomputable section
open Finset MeasureTheory ConditionalGoldbach
namespace LiLiuRemoteModel

def latticeRow (d q : ℕ) (f : ℝ→ℝ) : ℝ :=
  ∑ j∈(Icc 1 (2*d)).filter (fun j => q∣j),signedConvolution f ((j:ℝ)/d)

/-- The short-row estimate retains the cancellation at the origin. -/
theorem lattice_row_error {d q : ℕ} (hd : 0<d) (hq : 0<q) (hq2 : q≤2*d)
    {f : ℝ→ℝ} (hf : FiniteModelWeight f) :
    |(∫ u : ℝ,f u^2)+latticeRow d q f|≤((q:ℝ)/d)*(∫ u : ℝ,deriv f u^2) := by
  let m := 2*d/q
  have hp : (0:ℝ)<d := Nat.cast_pos.mpr hd
  have hq' : (0:ℝ)<q := Nat.cast_pos.mpr hq
  have hleft : (2:ℝ)*d≤(q:ℝ)*((m:ℝ)+1) := by exact_mod_cast (Nat.lt_mul_div_succ (2*d) hq).le
  have hright : (m:ℝ)*q≤2*(d:ℝ) := by exact_mod_cast Nat.div_mul_le_self (2*d) q
  have hlen : ((m+1:ℕ):ℝ)*((q:ℝ)/d)≤2+(q:ℝ)/d := by
    push_cast
    rw [←mul_div_assoc]
    apply (div_le_iff₀ hp).mpr
    simp only [add_mul,div_mul_cancel₀ _ hp.ne',one_mul]
    linarith only [hright]
  have hend : (2:ℝ)≤((m+1:ℕ):ℝ)*((q:ℝ)/d) := by
    push_cast
    rw [←mul_div_assoc,le_div_iff₀ hp]
    linarith only [hleft]
  have h := short_lattice hf (div_pos hq' hp) ((div_le_iff₀ hp).mpr (by exact_mod_cast hq2))
    (Nat.succ_pos m) hend hlen
  have heq : latticeRow d q f=∑ i∈range m,signedConvolution f (((i:ℝ)+1)*((q:ℝ)/d)) := by
    unfold latticeRow
    rw [LiLiuRemoteSelberg.prefix_multiples hq,sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hq h)]
    rw [←flat_sum m (fun j : ℕ => signedConvolution f (((q*j:ℕ):ℝ)/d))]
    apply sum_congr rfl
    intro j _
    congr 1
    push_cast
    ring
  rw [heq]
  exact h

/-- At long mesh the number of samples controls the row. -/
theorem lattice_row_mass {d q : ℕ} (hq : 0<q) {f : ℝ→ℝ} (hf : FiniteModelWeight f) :
    latticeRow d q f≤6*(d:ℝ)/(q:ℝ)*(∫ u : ℝ,f u^2) := by
  let A := ∫ u : ℝ,f u^2
  have hA : 0≤A := integral_nonneg (fun _ => sq_nonneg _)
  have hq' : (0:ℝ)<q := Nat.cast_pos.mpr hq
  have hn : ((2*d/q:ℕ):ℝ)≤2*(d:ℝ)/(q:ℝ) := (le_div_iff₀ hq').mpr (by exact_mod_cast Nat.div_mul_le_self (2*d) q)
  have h := sum_le_sum (s:=(Icc 1 (2*d)).filter (fun j => q∣j)) (fun j _ =>
    (le_abs_self _).trans (signed_mass hf ((j:ℝ)/d)))
  rw [sum_const,nsmul_eq_mul,LiLiuRemoteSelberg.prefix_multiple_count hq] at h
  exact h.trans ((mul_le_mul_of_nonneg_right hn (mul_nonneg (by norm_num : (0:ℝ)≤3) hA)).trans_eq (by dsimp [A]; ring))

end LiLiuRemoteModel
#print axioms LiLiuRemoteModel.lattice_row_error
#print axioms LiLiuRemoteModel.lattice_row_mass
