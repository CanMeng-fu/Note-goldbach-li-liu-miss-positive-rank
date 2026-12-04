import RemoteImbalanceDeterminantMass

noncomputable section
open Finset

namespace LiLiuRemoteSelberg

/-- At each p,j,q, only the number of selected second shifts matters.
The shifts may be chosen after all three of those indices have been fixed. -/
theorem sparse_shift_fiber_mass {N A J : ℕ} (b : ℕ×ℕ → ℂ) (R : (ℕ×ℕ) → (ℕ×ℕ) → Prop)
    [DecidableRel R] {C T : ℝ} (hC : 0≤C) (hT : 0≤T)
    (hcount : ∀ p∈shortShiftPrimes N A, ∀ j∈Icc 1 J, ∀ q∈shortShiftPrimes N A,
      (((Icc 1 J).filter (fun k => R (p,j) (q,k))).card:ℝ) ≤ T/(p:ℝ))
    (hpair : ∀ i∈shortShiftPrimes N A ×ˢ Icc 1 J, ∀ j∈shortShiftPrimes N A ×ˢ Icc 1 J,
      R i j → ‖b i‖*‖b j‖ ≤ (C/(i.2:ℝ))*(1/(j.1:ℝ))) :
    let S := shortShiftPrimes N A ×ˢ Icc 1 J
    (∑ i∈S, ∑ j∈S, if R i j then ‖b i‖*‖b j‖ else 0) ≤
      T*C*(1+Real.log A)^2*(1+Real.log J) := by
  classical
  intro S
  let P := shortShiftPrimes N A
  let I := Icc 1 J
  let H (n : ℕ) := 1+Real.log n
  have har (n : ℕ) : (∑ x∈Icc 1 n, 1/(x:ℝ))≤H n := by
    simpa only [H,one_div,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log n
  have hP : (∑ x∈P,1/(x:ℝ))≤H A :=
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans (har A)
  have hcell (p : ℕ) (hp : p∈P) (j : ℕ) (hj : j∈I) (q : ℕ) (hq : q∈P) :
      (∑ k∈I, if R (p,j) (q,k) then ‖b (p,j)‖*‖b (q,k)‖ else 0) ≤
        (T*C)*(1/(p:ℝ))*(1/(j:ℝ))*(1/(q:ℝ)) := by
    rw [←sum_filter]
    calc
      _ ≤ ∑ _k∈I.filter (fun k => R (p,j) (q,k)), (C/(j:ℝ))*(1/(q:ℝ)) := by
        apply sum_le_sum
        intro k hk
        exact hpair _ (mem_product.mpr ⟨hp,hj⟩) _ (mem_product.mpr ⟨hq,(mem_filter.mp hk).1⟩) (mem_filter.mp hk).2
      _ ≤ (T/(p:ℝ))*((C/(j:ℝ))*(1/(q:ℝ))) := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hcount p hp j hj q hq) (by positivity)
      _ = _ := by ring
  change (∑ i∈P ×ˢ I, ∑ j∈P ×ˢ I, _) ≤ _
  simp only [sum_product]
  calc
    _ ≤ ∑ p∈P, ∑ j∈I, ∑ q∈P, (T*C)*(1/(p:ℝ))*(1/(j:ℝ))*(1/(q:ℝ)) :=
      sum_le_sum fun p hp => sum_le_sum fun j hj => sum_le_sum fun q hq => hcell p hp j hj q hq
    _ = (T*C)*((∑ p∈P, 1/(p:ℝ))*(∑ j∈I, 1/(j:ℝ))*(∑ q∈P, 1/(q:ℝ))) := by
      simp only [mul_sum,sum_mul]
      apply sum_congr rfl fun p _ => sum_congr rfl fun j _ => sum_congr rfl fun q _ => ?_
      ring
    _ ≤ (T*C)*(H A*H J*H A) := by
      have hI : (∑ j∈I,1/(j:ℝ))≤H J := har J
      have h0 : 0≤∑ p∈P,1/(p:ℝ) := sum_nonneg (fun _ _ => by positivity)
      have h1 : 0≤∑ j∈I,1/(j:ℝ) := sum_nonneg (fun _ _ => by positivity)
      gcongr
    _ = _ := by dsimp only [H]; ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.sparse_shift_fiber_mass
