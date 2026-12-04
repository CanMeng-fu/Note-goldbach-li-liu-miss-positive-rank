import RemoteSquareGramBound
import RemoteSquareRootsCount
import RemoteSquareFiberMass
import RemoteSquareTailScale

noncomputable section
open Finset Filter ConditionalGoldbach LiLiuRemoteReflection
open scoped Topology

namespace LiLiuRemoteSelberg

/-- The long square terms stay small even when the coefficient phases and
the prime support are arbitrary. The cutoff exponent is fixed first. -/
theorem eventually_square_tail_norm {D : ℝ} (hD : 1≤D) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N),
      let Y := ⌊Real.sqrt (N:ℝ)/2⌋₊
      ∀ X : ℕ, 1≤X → Real.log X ≤ D*Real.log N → ∀ S : Finset ℕ, S ⊆ Icc Y X →
        ∀ b : ℕ → ℂ, (∀ p ∈ S, ‖b p‖ ≤ Real.log X/(p:ℝ)) →
          ‖oddSample (fun χ : Character N => ∑ p ∈ S, b p*χ ((p:ZMod N)^2))‖ ≤ 1 := by
  filter_upwards [eventually_square_tail_scale hD] with N h
  intro inst Y X hX hlog S hS b hb
  classical
  have hY : 1≤Y := h.1
  by_cases hYX : Y≤X
  · let T := S.filter (fun p : ℕ => IsUnit ((p:ZMod N)^2))
    let w := fun p : ℕ => Real.log X/(p:ℝ)
    let R := (4:ℝ)^16*(N:ℝ)^(1/4:ℝ)
    let M := R*Real.log X*(1/(Y:ℝ)+(1+Real.log X)/(N:ℝ))
    have hpos := Real.log_natCast_nonneg X
    have hM : 0≤M := by dsimp [M,R]; positivity
    have ht : T ⊆ Icc Y X := (filter_subset ..).trans hS
    have hclass (a : ZMod N) (ha : IsUnit a) : (∑ p ∈ T.filter (fun p : ℕ => (p:ZMod N)^2=a), w p) ≤ M :=
      square_fiber_mass_le hY hYX T ht a (zmod_square_roots_le ha)
    have hgram := odd_sample_sq_le_residue_mass T (fun p : ℕ => (p:ZMod N)^2) b w
      (fun _ hp => (mem_filter.mp hp).2) (fun p hp => hb p (mem_filter.mp hp).1) hclass
    have hmass : ∑ n ∈ T, w n ≤ Real.log X*(1+Real.log X) := by
      have hsub : T ⊆ Icc 1 X := fun n hn => mem_Icc.mpr
        ⟨hY.trans (mem_Icc.mp (ht hn)).1,(mem_Icc.mp (ht hn)).2⟩
      calc
        _ ≤ ∑ n ∈ Icc 1 X, w n := sum_le_sum_of_subset_of_nonneg hsub (by intros; dsimp [w]; positivity)
        _ = Real.log X*∑ n ∈ Icc 1 X, 1/(n:ℝ) := by simp [w,mul_sum,div_eq_mul_inv]
        _ ≤ _ := mul_le_mul_of_nonneg_left (by
          simpa only [one_div,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
            using harmonic_le_one_add_log X) hpos
    have hfilter (χ : Character N) : (∑ p ∈ S, b p*χ ((p:ZMod N)^2)) =
        ∑ p ∈ T, b p*χ ((p:ZMod N)^2) := by
      symm
      apply sum_subset (filter_subset ..)
      intro p hp hn
      have hu : ¬IsUnit ((p:ZMod N)^2) := fun h => hn (mem_filter.mpr ⟨hp,h⟩)
      rw [MulChar.map_nonunit χ hu,mul_zero]
    simp_rw [hfilter]
    apply le_of_sq_le_sq _ (by norm_num)
    apply hgram.trans
    exact (mul_le_mul_of_nonneg_left hmass (by positivity : 0≤2*M)).trans
      ((h.2.2 X hX hlog).trans_eq (by norm_num))
  · have hzero : S=∅ := eq_empty_iff_forall_notMem.mpr fun p hp => hYX
      ((mem_Icc.mp (hS hp)).1.trans (mem_Icc.mp (hS hp)).2)
    subst S
    have hzero' : oddSample (fun χ : Character N => ∑ p ∈ (∅ : Finset ℕ), b p*χ ((p:ZMod N)^2)) = 0 := by
      ext χ
      change _*∑ p ∈ (∅ : Finset ℕ), _ = _
      simp
    rw [hzero',norm_zero]
    norm_num

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_square_tail_norm
