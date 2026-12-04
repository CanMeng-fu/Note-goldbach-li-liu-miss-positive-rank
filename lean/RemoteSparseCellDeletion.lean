import RemoteSparseCellUpper

noncomputable section
open Finset ConditionalGoldbach LiLiuRemoteReflection

namespace LiLiuRemoteSelberg

private theorem deleted_sample_difference {N : ℕ} [NeZero N] (A S : Finset ℕ) (hS : S⊆A)
    (f : ℕ→ℂ) :
    |shellPrimeNorm (N:=N) A f-shellPrimeNorm (N:=N) (A\S) f| ≤ shellPrimeNorm (N:=N) S f := by
  let V := fun T : Finset ℕ => oddSample (fun χ : Character N => ∑ p∈T,f p*χ p)
  have he : V A - V (A\S) = V S := by
    ext χ
    change _*(_ : ℂ)-_*(_ : ℂ)=_*(_ : ℂ)
    dsimp only
    rw [←mul_sub,←sum_sdiff (f:=fun p : ℕ => f p*(χ.val p)) hS]
    ring
  exact (abs_norm_sub_norm_le (V A) (V (A\S))).trans_eq (congrArg norm he)

/-- Discarding any prime subset in up to log² N cells beyond log¹² N
changes the full odd sample norm by at most 4D/log N on a unit grid vector.
The bound holds at arbitrary heights, including the frozen ones. -/
theorem sparse_high_cell_deletion {N r : ℕ} [NeZero N] (he : Even N) (hN : 4 ≤ N)
    {D σ : ℝ} (hD : 0 < D) (hσ : 0 ≤ σ)
    (t : Fin r → ℝ) (z : EuclideanSpace ℂ (Fin r)) (I A S : Finset ℕ) (hSA : S⊆A)
    (hr : (r:ℝ) ≤ 2*(Real.log N)^2) (hm : (I.card:ℝ) ≤ (Real.log N)^2)
    (hI : ∀ j∈I,(Real.log N)^12 ≤ (j:ℝ))
    (hS : ∀ p∈S,p.Prime ∧ p/N∈I ∧ (p:ℝ) ≤ Real.exp (D*Real.log N)) :
    let f := longResidueCoeff (Real.exp (D*Real.log N)) (fun i => line σ (t i)) z
    |shellPrimeNorm (N:=N) A f-shellPrimeNorm (N:=N) (A\S) f| ≤
      (4*D/Real.log N)*‖z‖ := by
  intro f
  let L := Real.log N
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hX : 1 < Real.exp (D*L) := Real.one_lt_exp_iff.mpr (mul_pos hD hL)
  have hrow (j : ℕ) (hj : j∈I) : L^6 ≤ Real.sqrt j := by
    rw [←Real.sqrt_sq (pow_nonneg hL.le 6),←pow_mul]
    exact Real.sqrt_le_sqrt (hI j hj)
  have hw : (∑ j∈I,1/Real.sqrt j) ≤ (I.card:ℝ)/L^6 := by
    calc
      _ ≤ ∑ _j∈I,1/L^6 := sum_le_sum fun j hj => one_div_le_one_div_of_le (pow_pos hL 6) (hrow j hj)
      _ = _ := by simp; ring
  have hx := sparse_cell_norm_upper he hN hX hσ (mul_pos hD hL).le t z I S (by
    intro p hp
    obtain ⟨hprime,hmem,hle⟩ := hS p hp
    have hj := (pow_pos hL 12).trans_le (hI _ hmem)
    have hl := (Real.log_le_log (Nat.cast_pos.mpr hprime.pos) hle).trans_eq (Real.log_exp _)
    exact ⟨hprime,Nat.cast_pos.mp hj,hmem,hl⟩)
  refine (deleted_sample_difference A S hSA f).trans (hx.trans ?_)
  calc
    _ ≤ 2*(2*L^2)*‖z‖*(D*L)*((I.card:ℝ)/L^6) := by gcongr
    _ ≤ 2*(2*L^2)*‖z‖*(D*L)*(L^2/L^6) := by gcongr
    _ = _ := by dsimp only [L]; field_simp; ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.sparse_high_cell_deletion
