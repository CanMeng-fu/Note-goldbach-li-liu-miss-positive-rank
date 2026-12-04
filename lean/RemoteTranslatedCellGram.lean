import RemoteTranslatedShiftMoment
import RemoteCellCovarianceForm
import RemoteFrobeniusSubspace

noncomputable section
open Finset Filter Conjectures.Goldbach.ShiftPairSieve.Foundation CentralSelberg

namespace LiLiuRemoteSelberg

/-- A block of consecutive cells can be chosen at any dyadic distance. Only the
modulus's own singular correction enters the mean squared covariance error. -/
theorem eventually_translated_cell_gram {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ m H : ℕ, 0 < m → m ≤ H →
      ∃ J∈Ico H (2*H), ∃ V : Submodule ℂ (EuclideanSpace ℂ (Fin m)),
        (Module.finrank ℂ (_ ⧸ V):ℝ) * (ε*Real.log N)^2 ≤
          34*(m:ℝ)^2*(4114*singular N)^2 ∧ ∀ z∈V,
        |(∑ a∈range N,‖∑ i,z i*cellSign N (J+i.val) a‖^2)/2 -
          ∑ i,cellDiagonal N (J+i.val)*‖z i‖^2| ≤ ε*((N:ℝ)/Real.log N)*‖z‖^2 := by
  filter_upwards [eventually_cell_covariance_sieve,eventually_ge_atTop (4:ℕ)] with N hc hN
  intro he m H hm hmH
  obtain ⟨J,hJ,hcost⟩ := exists_translated_shift_moment hm hmH
  let idx (i : Fin m) := J+i.val
  let L := Real.log N
  let B := 4114*(N:ℝ)*singular N/L^2
  let τ := ε*((N:ℝ)/L)
  let A : Matrix (Fin m) (Fin m) ℂ := fun i j => cellCovariance N (idx i) (idx j) -
    (if i=j then (cellDiagonal N (idx i):ℂ) else 0)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hNp : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hτ : 0<τ := by dsimp only [τ]; positivity
  have hSN : 0 ≤ singular N := zero_le_one.trans (singular_one_le _)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have cost (d : ℕ) : cellSieveCost N d ≤ B*singular d := by
    have h := singular_mul_le d N
    calc
      _ ≤ 4114*(N:ℝ)*(singular d*singular N)/L^2 := by unfold cellSieveCost; gcongr
      _ = _ := by dsimp only [B]; ring
  have entry (i j : Fin m) : ‖A i j‖^2 ≤ B^2*
      (singular (Nat.dist (idx i) (idx j))^2+singular (idx i+idx j+1)^2) := by
    let u := Nat.dist (idx i) (idx j)
    let v := idx i+idx j+1
    have hi : 1 ≤ idx i := by dsimp [idx]; have := (mem_Ico.mp hJ).1; omega
    have hinj : Function.Injective idx := by intro i j h; exact Fin.ext (Nat.add_left_cancel h)
    have hentry := hc he (idx i) (idx j) hi
    simp only [hinj.eq_iff] at hentry
    have hb : ‖A i j‖ ≤ max (B*singular u) (B*singular v) := hentry.trans (max_le_max (cost u) (cost v))
    obtain h|h := le_total (B*singular u) (B*singular v)
    · rw [max_eq_right h] at hb
      have hh := pow_le_pow_left₀ (norm_nonneg _) hb 2
      nlinarith only [hh,mul_nonneg (sq_nonneg B) (sq_nonneg (singular u))]
    · rw [max_eq_left h] at hb
      have hh := pow_le_pow_left₀ (norm_nonneg _) hb 2
      nlinarith only [hh,mul_nonneg (sq_nonneg B) (sq_nonneg (singular v))]
  have hs : (∑ i,∑ j,‖A i j‖^2) ≤ B^2*(34*(m:ℝ)^2) := by
    refine (sum_le_sum fun i _ => sum_le_sum fun j _ => entry i j).trans ?_
    simp_rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left hcost (sq_nonneg B)
  obtain ⟨V,hcod,hV⟩ := frobenius_subspace A hτ
  refine ⟨J,hJ,V,?_,fun z hz => (cell_error_form N idx z) ▸ hV z hz⟩
  have hh := hcod.trans hs
  dsimp only [τ,B] at hh
  change _ * (ε*L)^2 ≤ _
  field_simp at hh
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hNp)).mp
  nlinarith only [hh]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_translated_cell_gram
