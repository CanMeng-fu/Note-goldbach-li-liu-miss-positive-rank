import RemoteRectangleRemainder
import RemoteLogRectangleWeight

noncomputable section
open Finset Complex ConditionalGoldbach
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

def logNeighbors (N : ℕ) (D W : ℝ) (i : ℕ×ℕ) := (offHeightEdges N D).filter fun j =>
  |Real.log j.1-Real.log i.1|<W ∧ |Real.log j.2-Real.log i.2|<W

private theorem entry_amplitude {N : ℕ} {D σ : ℝ} (hX : 1<Real.exp (D*Real.log N)) (hσ : 0≤σ)
    (w : ℕ→ℕ→ℝ) (hw : ∀ p q,|w p q|≤1) (e : ℕ×ℕ) :
    ‖entryEdgeCoeff N D σ 0 0 w e‖ ≤ lowAmplitude e.1*lowAmplitude e.2 := by
  have hs : ‖residueSign N e.1 e.2‖≤1 := by unfold residueSign; split_ifs <;> norm_num
  have hr : 0≤(line σ 0).re := by simpa [line] using hσ
  simp only [entryEdgeCoeff,ratioEntryCoeff,norm_mul,norm_conj,Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_of_le_one_right (by positivity) (hw ..)).trans
  apply (mul_le_of_le_one_right (by positivity) hs).trans
  exact mul_le_mul (longColumnCoeff_norm_le hX hr _) (longColumnCoeff_norm_le hX hr _)
    (norm_nonneg _) (lowAmplitude_nonneg _)

private theorem edge_mass_sum (N : ℕ) (D : ℝ) (w : ℕ→ℕ→ℝ) :
    (∑ i∈offHeightEdges N D,if w i.1 i.2≠0 then lowAmplitude i.1*lowAmplitude i.2 else 0)=
      windowPairMass N D w := by
  rw [offHeightEdges,sum_filter,sum_product]
  apply sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  dsimp only
  by_cases hn : p=q <;> by_cases hs : residueSign N p q=0 <;> by_cases hw : w p q=0 <;> simp [hn,hs,hw]

/-- An absolute bound for just one short rectangle per active edge suffices
to control the complete localized second moment of a low product mask. -/
theorem local_energy_of_neighbor_mass {N : ℕ} {D σ H W B : ℝ} (hX : 1<Real.exp (D*Real.log N))
    (hσ : 0≤σ) (hH : 0<H) (hHW : H≤W) (v : ℝ) (w : ℕ→ℕ→ℝ) (hw : ∀ p q,|w p q|≤1)
    (hrow : ∀ i∈offHeightEdges N D,w i.1 i.2≠0 →
      (∑ j∈logNeighbors N D W i,lowAmplitude j.1*lowAmplitude j.2)≤B) :
    |localEdgeEnergy N D σ v H w| ≤ windowPairMass N D w*B := by
  let S := offHeightEdges N D
  let A (e : ℕ×ℕ) := lowAmplitude e.1*lowAmplitude e.2
  let F := localEdgeTerm N D σ v H w
  have per (i : ℕ×ℕ) (hi : i∈S) : (∑ j∈S,|F i j|) ≤ (if w i.1 i.2≠0 then A i else 0)*B := by
    by_cases h : w i.1 i.2=0
    · simp [F,localEdgeTerm,entryEdgeCoeff,h]
    rw [ite_eq_left h]
    have hx (j : ℕ×ℕ) (hj : j∈S) : |F i j| ≤ if |Real.log j.1-Real.log i.1|<W ∧ |Real.log j.2-Real.log i.2|<W then A i*A j else 0 := by
      split_ifs with hnear
      · exact (local_term_bound N D σ v hH.le w i j).trans
          (mul_le_mul (entry_amplitude hX hσ w hw _) (entry_amplitude hX hσ w hw _) (norm_nonneg _)
            (mul_nonneg (lowAmplitude_nonneg _) (lowAmplitude_nonneg _)))
      · push Not at hnear
        by_cases h₁ : |Real.log j.1-Real.log i.1|<W
        · have h₂ := hHW.trans (hnear h₁)
          rw [abs_sub_comm] at h₂
          simp [F,localEdgeTerm,endpointTaper_off hH h₂]
        · have h₂ := hHW.trans (le_of_not_gt h₁)
          rw [abs_sub_comm] at h₂
          simp [F,localEdgeTerm,endpointTaper_off hH h₂]
    apply (sum_le_sum hx).trans
    rw [←sum_filter,←mul_sum]
    exact mul_le_mul_of_nonneg_left (hrow i hi h) (mul_nonneg (lowAmplitude_nonneg _) (lowAmplitude_nonneg _))
  change |∑ i∈S,∑ j∈S,F i j|≤_
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (fun i hi => (abs_sum_le_sum_abs ..).trans (per i hi))).trans_eq
  rw [←sum_mul]
  exact congrArg (·*B) (edge_mass_sum N D w)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.local_energy_of_neighbor_mass
