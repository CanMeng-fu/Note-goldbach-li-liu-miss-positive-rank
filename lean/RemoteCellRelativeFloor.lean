import RemoteCellReflectedEnergy
import RemoteSparseOddCellEnergy

noncomputable section
open Finset Filter

namespace LiLiuRemoteSelberg

/-- On each sparse family the normalized odd-character Gram recovers an
arbitrarily prescribed fraction of the full positive prime diagonal. -/
theorem eventually_cell_relative_floor {η ε : ℝ} (hη : 0<η) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → ∀ I : Finset ℕ,
      (∀ j∈I,1≤j ∧ j^3≤N) → 32912*(I.card:ℝ)*(Real.log N)^η ≤ ε*Real.log N →
      ∀ b : ℕ→ℂ, (1-ε)*(∑ j∈I,((cellPlus N j).card:ℝ)*‖b j‖^2) ≤
        (shellPrimeNorm (N:=N) (selectedCellPrimes N I) (fun p => b (p/N)))^2 := by
  filter_upwards [eventually_exclusive_cell_loss hη,eventually_single_cell_supply,eventually_ge_atTop (4:ℕ)] with N hloss hs hn
  intro inst he I hI hsize b
  let L := Real.log N
  have hN : 0<(N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hL : 0<L := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hnum : (I.card:ℝ)*(8228*N*L^η/L^2) ≤ ε*((N:ℝ)/(4*L)) := by
    change 32912*(I.card:ℝ)*L^η ≤ ε*L at hsize
    field_simp
    linarith only [hsize]
  have hcount (j : ℕ) (hj : j∈I) :
      (1-ε)*((cellPlus N j).card:ℝ) ≤ ((exclusiveCellResidues N I j).card:ℝ) := by
    have hprime := hs j (hI j hj).1 (hI j hj).2
    rw [←cell_plus_card] at hprime
    have hp : (N:ℝ)/(4*L) ≤ (cellPlus N j).card := (div_le_iff₀ (by positivity)).mpr (by
      change (N:ℝ)≤4*L*((cellPlus N j).card:ℝ) at hprime
      linarith only [hprime])
    have h := hloss he I (fun k hk => four_cell_le_of_cube hn (hI k hk).1 (hI k hk).2) j hj
    change ((cellPlus N j).card:ℝ)≤_+(I.card:ℝ)*(8228*N*L^η/L^2) at h
    linarith only [h,hnum.trans (mul_le_mul_of_nonneg_left hp hε.le)]
  have hm := exclusive_cell_two_sided he hn I b
  rw [←cell_sample_norm_sq he hn I (fun j hj => ⟨(hI j hj).1,
    (Nat.le_pow (by decide : 0<3)).trans (hI j hj).2⟩)] at hm
  apply le_trans _ ((mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2)).mp hm)
  rw [mul_sum]
  apply sum_le_sum fun j hj => ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (hcount j hj) (sq_nonneg _)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_cell_relative_floor
