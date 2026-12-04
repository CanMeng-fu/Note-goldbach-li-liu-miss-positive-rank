import RemoteWindowMassSubspace

noncomputable section
open Finset
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)

namespace LiLiuRemoteSelberg

private theorem signed_congr_of_ne {N n m : ℕ} (hnz : residueSign N n m ≠ 0) :
    m%N = n%N ∨ (m+n)%N = 0 := by
  by_contra h
  have h₁ : (n : ZMod N) ≠ m := fun he =>
    h (Or.inl ((ZMod.natCast_eq_natCast_iff' n m N).mp he).symm)
  have h₂ : (n : ZMod N) ≠ -(m : ZMod N) := by
    intro he
    have hz : ((m+n : ℕ) : ZMod N) = 0 := by rw [Nat.cast_add,he,add_neg_cancel]
    exact h (Or.inr (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hz)))
  exact hnz (by simp [residueSign,h₁,h₂])

/-- Both orders of a pair in the window map to its smaller-prime-first
representative. The two directional weights may have different supports. -/
theorem window_mass_le_twice_upper {N : ℕ} [NeZero N] (D A P : ℝ) (w : ℕ → ℕ → ℝ)
    (hs : ∀ n m : ℕ, w n m ≠ 0 → A < (n : ℝ) ∧ A < (m : ℝ) ∧ (n : ℝ)*m ≤ P) :
    let M := ⌊Real.exp (D*Real.log N)⌋₊
    windowPairMass N D w ≤ 2*(∑ n ∈ Icc 1 M, if A < (n : ℝ) then
      ∑ m ∈ (Icc 1 M).filter (fun m =>
        n < m ∧ (m%N=n%N ∨ (m+n)%N=0) ∧ (n : ℝ)*m ≤ P ∧ n.Prime ∧ m.Prime),
        lowAmplitude n*lowAmplitude m else 0) := by
  classical
  intro M
  let S := (range (M+1)).filter (largePrimeAt N)
  let I := Icc 1 M
  let F (n m : ℕ) := lowAmplitude n*lowAmplitude m
  let K (n m : ℕ) := n ≠ m ∧ residueSign N n m ≠ 0 ∧ w n m ≠ 0
  let J (n m : ℕ) := n < m ∧ (m%N=n%N ∨ (m+n)%N=0) ∧ (n:ℝ)*m≤P ∧ n.Prime ∧ m.Prime
  let U (n m : ℕ) := if A < (n:ℝ) ∧ J n m then F n m else 0
  have hp {n : ℕ} (hn : n ∈ S) : n.Prime := (show largePrimeAt N n from (mem_filter.mp hn).2).1
  have hsub : S ⊆ I := by
    intro n hn
    exact mem_Icc.mpr ⟨(hp hn).one_le, Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hn).1)⟩
  have hnon (n m : ℕ) : 0 ≤ U n m := by
    unfold U
    split <;> first | exact mul_nonneg (lowAmplitude_nonneg _) (lowAmplitude_nonneg _) | rfl
  have hpair (n m : ℕ) (hn : n ∈ S) (hm : m ∈ S) :
      (if K n m then F n m else 0) ≤ U n m + U m n := by
    by_cases h : K n m
    · obtain ⟨hne,hsg,hw⟩ := h
      obtain ⟨ha,ha',hprod⟩ := hs n m hw
      have hcong := signed_congr_of_ne hsg
      rw [ite_eq_left (show K n m from ⟨hne,hsg,hw⟩)]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hU : U n m = F n m := ite_eq_left ⟨ha,hlt,hcong,hprod,hp hn,hp hm⟩
        rw [hU]
        exact le_add_of_nonneg_right (hnon m n)
      · have hcong' : n%N=m%N ∨ (n+m)%N=0 :=
          hcong.imp Eq.symm (fun h => by simpa only [Nat.add_comm m n] using h)
        have hprod' : (m:ℝ)*n ≤ P := by simpa only [mul_comm] using hprod
        have hU : U m n = F m n := ite_eq_left ⟨ha',hgt,hcong',hprod',hp hm,hp hn⟩
        have hF : F n m = F m n := mul_comm _ _
        rw [hU,hF]
        exact le_add_of_nonneg_left (hnon n m)
    · rw [ite_eq_right h]
      exact add_nonneg (hnon n m) (hnon m n)
  have hupper : (∑ n ∈ S, ∑ m ∈ S, U n m) ≤ ∑ n ∈ I, ∑ m ∈ I, U n m := by
    apply (sum_le_sum (s := S) (fun n _ =>
      sum_le_sum_of_subset_of_nonneg (f := U n) hsub (fun m _ _ => hnon n m))).trans
    exact sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => sum_nonneg fun m _ => hnon n m)
  change (∑ n ∈ S, ∑ m ∈ S, if K n m then F n m else 0) ≤
    2*(∑ n ∈ I, if A < (n : ℝ) then ∑ m ∈ I.filter (J n), F n m else 0)
  calc
    _ ≤ ∑ n ∈ S, ∑ m ∈ S, (U n m + U m n) :=
      sum_le_sum fun n hn => sum_le_sum fun m hm => hpair n m hn hm
    _ = 2*(∑ n ∈ S, ∑ m ∈ S, U n m) := by
      simp_rw [sum_add_distrib]
      rw [sum_comm (f := fun n m => U m n), two_mul]
    _ ≤ 2*(∑ n ∈ I, ∑ m ∈ I, U n m) := by gcongr
    _ = _ := by
      congr 1
      apply sum_congr rfl fun n _ => ?_
      by_cases h : A < (n:ℝ) <;> simp [U,h,sum_filter]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.window_mass_le_twice_upper
