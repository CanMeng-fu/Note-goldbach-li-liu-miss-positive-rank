import LiLiuMirrorPolarization
import LiLiuCentralSignedMass

namespace LiLiuMirrorPairTrace

open ArithmeticFunction Finset Filter MeasureTheory LiLiuPositiveRank

noncomputable def pairLoss (N r : ℕ) (i : Fin (2*r)) : ℝ :=
  (∑ m ∈ (Ico 1 N).filter (fun m : ℕ => m.Coprime N),
    vonMangoldt m * vonMangoldt (N-m) * mirrorBump r i ((m:ℝ)/N)^2) / N

theorem pairLoss_nonneg (N r : ℕ) (i : Fin (2*r)) : 0 ≤ pairLoss N r i :=
  div_nonneg (sum_nonneg fun _ _ => mul_nonneg
    (mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg) (sq_nonneg _)) (Nat.cast_nonneg _)

private theorem square_at {r : ℕ} (hr : 0 < r) (x : Fin (2*r) → ℝ) (u : ℝ) :
    mirrorTest r x u ^ 2 = ∑ i, x i ^ 2 * mirrorBump r i u ^ 2 := by
  classical
  by_cases h : ∃ i, mirrorBump r i u ≠ 0
  · obtain ⟨i,hi⟩ := h
    have hz (j : Fin (2*r)) (hj : j ≠ i) : mirrorBump r j u = 0 :=
      not_not.mp (fun hn => hj (mirrorBump_unique hr hn hi))
    unfold mirrorTest
    rw [sum_eq_single i (fun j _ hj => by simp [hz j hj]) (by simp),
      sum_eq_single i (fun j _ hj => by simp [hz j hj]) (by simp), mul_pow]
  · push Not at h
    simp [mirrorTest,h]

theorem physicalForm_eq {N r : ℕ} (hn : 0 < N) (hr : 0 < r)
    (σ : ℝ) (x : Fin (2*r) → ℝ) :
    mirrorPhysicalForm N r σ x = σ*(∑ i, x i^2) - ∑ i, x i^2 * pairLoss N r i := by
  rw [mirrorPhysicalForm_reflected hn hr]
  congr 1
  simp_rw [square_at hr, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div]
  apply sum_congr rfl
  intro i _
  unfold pairLoss
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  exact sum_congr rfl (fun _ _ => by ring)

private theorem bump_total {r : ℕ} (hr : 0 < r) (u : ℝ) :
    ∑ i, mirrorBump r i u ^ 2 ≤ 8*(r:ℝ)/(∫ v : ℝ, mirrorProfile v^2) := by
  classical
  by_cases h : ∃ i, mirrorBump r i u ≠ 0
  · obtain ⟨i,hi⟩ := h
    rw [sum_eq_single i]
    · exact mirrorBump_sq_le hr i u
    · intro j _ hj
      have hz : mirrorBump r j u = 0 := not_not.mp (fun hn => hj (mirrorBump_unique hr hn hi))
      simp [hz]
    · simp
  · push Not at h
    simpa [h] using div_nonneg (by positivity : 0 ≤ 8*(r:ℝ)) mirror_mass_pos.le

theorem trace_le {N r : ℕ} (hr : 0 < r) :
    ∑ i, pairLoss N r i ≤ (8*r/(∫ v : ℝ, mirrorProfile v^2)) * centralMangoldtMass N := by
  let C : ℝ := 8*r/(∫ v : ℝ, mirrorProfile v^2)
  have cp : 0 ≤ C := div_nonneg (by positivity) mirror_mass_pos.le
  unfold pairLoss centralMangoldtMass
  rw [← Finset.sum_div, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_filter, Finset.sum_filter]
  apply sum_le_sum
  intro m hm
  have w := mul_nonneg (vonMangoldt_nonneg (n := m)) (vonMangoldt_nonneg (n := N-m))
  by_cases hc : m.Coprime N
  · by_cases hu : (m:ℝ)/N ∈ Set.Icc (3/8 : ℝ) (5/8)
    · simp only [hu,ite_true,← Finset.mul_sum]
      rw [ite_eq_left hc]
      exact (mul_le_mul_of_nonneg_left (bump_total hr _) w).trans_eq (mul_comm _ _)
    · have zero (i : Fin (2*r)) : mirrorBump r i ((m:ℝ)/N) = 0 := by
        by_contra nz
        apply hu
        rcases mirrorBump_cell_or_reflect nz with h | h
        · obtain ⟨lo,hi⟩ := mirrorCell_left hr h
          exact ⟨lo.le,by linarith⟩
        · obtain ⟨lo,hi⟩ := mirrorCell_left hr h
          exact ⟨by linarith,by linarith⟩
      simp [hu,zero]
  · by_cases hu : (m:ℝ)/N ∈ Set.Icc (3/8 : ℝ) (5/8)
    · simpa [hu,hc,C] using mul_nonneg cp w
    · simp [hc,hu]

/-- The entire diagonal loss, simultaneously at every scale including r > k. -/
theorem eventually_loss_trace :
    ∀ᶠ N : ℕ in atTop, let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N ≤ (∫ v : ℝ, mirrorProfile v^2)*singularSeries N/(32*k) →
      ∀ r : ℕ, 0 < r → ∑ i, pairLoss N r i ≤ (r:ℝ)*singularSeries N/(2*k) := by
  filter_upwards [eventually_centralMangoldtMass] with N mass
  intro k h r hr
  let A := ∫ v : ℝ, mirrorProfile v^2
  have a : 0 < A := mirror_mass_pos
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k from lt_of_lt_of_le Nat.zero_lt_one (le_max_left ..))
  calc
    _ ≤ (8*r/A)*centralMangoldtMass N := trace_le hr
    _ ≤ (8*r/A)*(A*singularSeries N/(16*k)) := mul_le_mul_of_nonneg_left (mass h) (by positivity)
    _ = _ := by field_simp; ring

end LiLiuMirrorPairTrace

#print axioms LiLiuMirrorPairTrace.physicalForm_eq
#print axioms LiLiuMirrorPairTrace.eventually_loss_trace
