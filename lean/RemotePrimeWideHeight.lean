import RemotePrimeHeightAverage
import RemotePrimeHeightScale
import RemoteSelbergQuadraticError

noncomputable section
open Finset Filter ConditionalGoldbach
open scoped Topology ComplexConjugate

namespace LiLiuRemoteSelberg

theorem quadratic_frobenius_sq {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (z : EuclideanSpace ℂ (Fin r)) :
    |(∑ i, ∑ j, z i*conj (z j)*A i j).re|^2 ≤
      ‖z‖^4*(∑ i, ∑ j, ‖A i j‖^2) := by
  let S := (univ : Finset (Fin r)) ×ˢ (univ : Finset (Fin r))
  let u := fun x : Fin r × Fin r => ‖z x.1‖*‖z x.2‖
  let v := fun x : Fin r × Fin r => ‖A x.1 x.2‖
  have hnorm : |(∑ i, ∑ j, z i*conj (z j)*A i j).re| ≤ ∑ x ∈ S, u x*v x := by
    apply (Complex.abs_re_le_norm _).trans
    rw [show (∑ i, ∑ j, z i*conj (z j)*A i j) = ∑ x ∈ S, z x.1*conj (z x.2)*A x.1 x.2 from
      (sum_product univ univ (fun x : Fin r × Fin r => z x.1*conj (z x.2)*A x.1 x.2)).symm]
    simpa only [u,v,norm_mul,Complex.norm_conj] using
      (norm_sum_le S (fun x => z x.1*conj (z x.2)*A x.1 x.2))
  have hsum : (∑ x ∈ S, u x^2) = ‖z‖^4 := by
    rw [sum_product]
    simp only [u,mul_pow,←mul_sum,←sum_mul,←EuclideanSpace.norm_sq_eq]
    ring
  apply (pow_le_pow_left₀ (abs_nonneg _) hnorm 2).trans
  have hcs := sum_mul_sq_le_sq_mul_sq S u v
  rwa [hsum,show (∑ x ∈ S, v x^2)=(∑ i, ∑ j, ‖A i j‖^2) from sum_product ..] at hcs

/-- At some common finite height the prime-only off-diagonal is small in
every direction; the explicit height range can be polynomial in the cutoff. -/
theorem eventually_prime_far_wide_height {D η : ℝ} (hD : 1≤D) (hη : 0<η) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → ∀ H r : ℕ, (r:ℝ)≤2*(Real.log N)^2 →
      ∀ s : Fin r→ℂ, (∀ j, 0≤(s j).re) →
      let X := Real.exp (D*Real.log N)
      ∃ t ∈ Set.Icc 0 (primeHeight N H ⌊X⌋₊), ∀ z : EuclideanSpace ℂ (Fin r),
        |primeFarOffDiagonal N H D (fun j => s j+(t:ℂ)*Complex.I) z| ≤ η*(Real.log N)^2*‖z‖^2 := by
  filter_upwards [eventually_prime_height_scale hD hη,eventually_ge_atTop (4:ℕ)] with N hb hn
  intro inst he H r hr s hs X
  let M := ⌊X⌋₊
  let T := primeHeight N H M
  have hL : 0<Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hX : 1<X := Real.one_lt_exp_iff.mpr (mul_pos (by linarith) hL)
  have hM : N≤M := Nat.le_floor (by
    calc
      (N:ℝ) = Real.exp (Real.log (N:ℝ)) := (Real.exp_log (by exact_mod_cast (show 0<N by omega))).symm
      _ ≤ X := Real.exp_le_exp.mpr (le_mul_of_one_le_left hL.le hD))
  have hT : 0<T := zero_lt_one.trans_le (le_max_left ..)
  obtain ⟨t,ht,hmat⟩ := exists_height_small_matrix he hn hM H (T:=T) hX hT s hs
  refine ⟨t,ht,?_⟩
  intro z
  let A : Matrix (Fin r) (Fin r) ℂ := fun i j => primeHeightEntry N H M X (s i) (s j) t
  have hbound : (∑ i, ∑ j, ‖A i j‖^2) ≤ η^2*(Real.log N)^4 := by
    apply (mul_le_mul_iff_right₀ hT).mp
    exact (hmat.trans (hb H r hr)).trans_eq (by ring)
  rw [prime_far_height_expansion]
  change |(∑ i, ∑ j, z i*conj (z j)*A i j).re| ≤ _
  apply le_of_sq_le_sq _ (by positivity)
  exact ((quadratic_frobenius_sq A z).trans (mul_le_mul_of_nonneg_left hbound (by positivity))).trans_eq (by ring)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.quadratic_frobenius_sq
#print axioms LiLiuRemoteSelberg.eventually_prime_far_wide_height

