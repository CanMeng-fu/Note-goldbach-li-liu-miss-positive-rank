import RemoteImbalanceHeightExpansion

noncomputable section
open Finset

namespace LiLiuRemoteSelberg

theorem primeFlags_zero_of_dvd_shift {N p j : ℕ} (hN : 4 ≤ N) (hp : p.Prime)
    (hj : 1 ≤ j) (hd : p ∣ j) :
    primeFlag (j*N+p) = 0 ∧ primeFlag (j*N-p) = 0 := by
  have hpj := Nat.le_of_dvd hj hd
  have hbound := Nat.mul_le_mul hpj hN
  have hp0 := hp.pos
  have hdiv : p ∣ j*N := dvd_mul_of_dvd_left hd N
  have flag_zero {m : ℕ} (hm : p < m) (hdm : p ∣ m) : primeFlag m = 0 := by
    have hcomposite : ¬m.Prime := fun h =>
      hm.ne ((h.eq_one_or_self_of_dvd p hdm).resolve_left hp.ne_one)
    simp [primeFlag,hcomposite]
  exact ⟨flag_zero (by omega) (dvd_add hdiv (dvd_refl p)),
    flag_zero (by omega) (Nat.dvd_sub hdiv (dvd_refl p))⟩

theorem imbalanceHeightCoeff_coprime {N A p j r : ℕ} {X σ : ℝ} {t : Fin r → ℝ}
    {z : EuclideanSpace ℂ (Fin r)} {W : ℕ → ℕ → ℝ} (hN : 4 ≤ N)
    (hp : p ∈ shortShiftPrimes N A) (hj : 1 ≤ j)
    (hβ : imbalanceHeightCoeff N X σ t z W p j ≠ 0) : j.Coprime p := by
  have hprime : p.Prime := (mem_filter.mp hp).2.1.1
  apply Nat.Coprime.symm
  apply hprime.coprime_iff_not_dvd.mpr
  intro hd
  obtain ⟨hplus,hminus⟩ := primeFlags_zero_of_dvd_shift hN hprime hj hd
  exact hβ (by simp [imbalanceHeightCoeff,hplus,hminus])

theorem imbalance_slope_injective {N A p j p' j' r : ℕ} {X σ : ℝ} {t : Fin r → ℝ}
    {z : EuclideanSpace ℂ (Fin r)} {W : ℕ → ℕ → ℝ} (hN : 4 ≤ N)
    (hp : p ∈ shortShiftPrimes N A) (hp' : p' ∈ shortShiftPrimes N A)
    (hj : 1 ≤ j) (hj' : 1 ≤ j')
    (hβ : imbalanceHeightCoeff N X σ t z W p j ≠ 0)
    (hβ' : imbalanceHeightCoeff N X σ t z W p' j' ≠ 0)
    (heq : j*p' = j'*p) : p = p' ∧ j = j' := by
  have hprime : p.Prime := (mem_filter.mp hp).2.1.1
  have hprime' : p'.Prime := (mem_filter.mp hp').2.1.1
  have hcop := imbalanceHeightCoeff_coprime hN hp hj hβ
  have hcop' := imbalanceHeightCoeff_coprime hN hp' hj' hβ'
  have hd : p ∣ j*p' := heq ▸ dvd_mul_left p j'
  have hd' : p' ∣ j'*p := heq ▸ dvd_mul_left p' j
  have hpq : p = p' := Nat.le_antisymm
    (Nat.le_of_dvd hprime'.pos (hcop.symm.dvd_of_dvd_mul_left hd))
    (Nat.le_of_dvd hprime.pos (hcop'.symm.dvd_of_dvd_mul_left hd'))
  exact ⟨hpq, Nat.eq_of_mul_eq_mul_right hprime.pos (by simpa only [←hpq] using heq)⟩

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.primeFlags_zero_of_dvd_shift
#print axioms LiLiuRemoteSelberg.imbalanceHeightCoeff_coprime
#print axioms LiLiuRemoteSelberg.imbalance_slope_injective
