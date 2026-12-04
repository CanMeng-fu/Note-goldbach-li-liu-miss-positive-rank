import BulkOddTranslate

noncomputable section
open Finset Filter BulkCircle
namespace LiLiuBulkMass

/-- The centered two-prime correlation between two translates of the fixed band.
Its diagonal vanishes identically. -/
def gainEntry (N x d i j : ℕ) : ℝ :=
  let s := 2*(d*Nat.dist i j)
  (rep x (N+s)+rep x (N-s))/2-rep x N

def gainForm {k : ℕ} (N x d : ℕ) (y : Fin (k+1)→ℝ) : ℝ :=
  -(∑ i, ∑ j, y i*y j*gainEntry N x d i j)

def rowError {k : ℕ} (N x d : ℕ) (B : ℝ) (i j : Fin (k+1)) : ℝ :=
  gainEntry N x d i j - if i=j then 0 else B

theorem gainEntry_diag (N x d i : ℕ) : gainEntry N x d i i=0 := by
  simp [gainEntry]

theorem eventually_progression_entries :
    ∀ᶠ N : ℕ in atTop, frozenSmall N →
      let x := 9*N/10
      let H := ⌊(N:ℝ)/(Real.log N)^12⌋₊
      let k := max 1 ⌊(Real.log N)^2⌋₊
      ∃ d : ℕ, 0<d ∧ k*d≤H ∧ ∀ i j : Fin (k+1), i≠j → (N:ℝ)/147456 < gainEntry N x d i j := by
  filter_upwards [eventually_fixed_band_progression] with N h
  intro hf x H k
  obtain ⟨d,dp,dh,gap⟩ := h hf
  refine ⟨d,dp,dh,?_⟩
  intro i j hij
  have ne : i.val≠j.val := fun e => hij (Fin.ext e)
  have pos : 0<Nat.dist i.val j.val := by unfold Nat.dist; omega
  have cap : Nat.dist i.val j.val ≤ k := by have hi := i.isLt; have hj := j.isLt; unfold Nat.dist; omega
  obtain ⟨a,b⟩ := gap _ pos cap
  dsimp [gainEntry]
  rw [Nat.mul_comm d (Nat.dist i.val j.val)]
  linarith only [a,b]

/-- On the k-dimensional zero-sum coefficient space the constant off-diagonal
part contributes exactly B times the squared coefficient norm. -/
theorem gainForm_eq {N x d k : ℕ} (B : ℝ) (y : Fin (k+1)→ℝ) (hy : ∑ i,y i=0) :
    gainForm N x d y = B*(∑ i,y i^2) -
      ∑ i,∑ j,y i*y j*rowError N x d B i j := by
  classical
  have row (i : Fin (k+1)) : (∑ j,y i*y j*(if i=j then 0 else B)) = -(B*(y i)^2) := by
    have p (j : Fin (k+1)) : y i*y j*(if i=j then 0 else B) =
        (y i*B)*y j - (if i=j then (y i*B)*y j else 0) := by
      by_cases h : i=j
      · simp [h]
      · simp [h]; ring
    simp_rw [p]
    rw [sum_sub_distrib,←mul_sum,hy,mul_zero,sum_ite_eq,ite_eq_left (mem_univ i)]
    ring
  have g (i j : Fin (k+1)) : y i*y j*gainEntry N x d i j =
      y i*y j*rowError N x d B i j+y i*y j*(if i=j then 0 else B) := by
    unfold rowError; ring
  unfold gainForm
  simp_rw [g,sum_add_distrib,row]
  rw [sum_neg_distrib,←mul_sum]
  ring

/-- A one-sided row-sum bound on the deviations suffices for a uniform
positive form. It only uses nonnegative errors and symmetry. -/
theorem gainForm_lower_of_row {N x d k : ℕ} {B U : ℝ}
    (hn : ∀ i j : Fin (k+1),0 ≤ rowError N x d B i j)
    (hr : ∀ i : Fin (k+1), (∑ j,rowError N x d B i j) ≤ U)
    (y : Fin (k+1)→ℝ) (hy : ∑ i,y i=0) :
    (B-U)*(∑ i,y i^2) ≤ gainForm N x d y := by
  let E := rowError (k:=k) N x d B
  have sym (i j : Fin (k+1)) : E i j=E j i := by
    dsimp only [E,rowError,gainEntry]
    rw [Nat.dist_comm i.val j.val]
    by_cases h : i=j
    · subst j; rfl
    · rw [ite_eq_right h,ite_eq_right (Ne.symm h)]
  have main : (∑ i,∑ j,2*(y i*y j*E i j)) ≤
      ∑ i,∑ j,((y i)^2*E i j+(y j)^2*E i j) := by
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
      nlinarith only [mul_nonneg (sq_nonneg (y i-y j)) (hn i j)]
  have rev : (∑ i,∑ j,(y j)^2*E i j) = ∑ i,∑ j,(y i)^2*E i j := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg ((y i)^2*·) (sym j i)
  have bound : (∑ i,∑ j,(y i)^2*E i j) ≤ U*(∑ i,(y i)^2) := by
    rw [mul_sum]
    apply sum_le_sum fun i _ => ?_
    rw [←mul_sum,mul_comm U]
    exact mul_le_mul_of_nonneg_left (hr i) (sq_nonneg _)
  simp_rw [sum_add_distrib] at main
  rw [rev] at main
  simp_rw [←mul_sum] at main bound
  change (B-U)*(∑ i,y i^2) ≤ _
  rw [gainForm_eq B y hy]
  change _ ≤ B*(∑ i,y i^2) - ∑ i,∑ j,y i*y j*E i j
  linarith only [main,bound]

end LiLiuBulkMass
#print axioms LiLiuBulkMass.eventually_progression_entries
#print axioms LiLiuBulkMass.gainForm_eq
#print axioms LiLiuBulkMass.gainForm_lower_of_row
