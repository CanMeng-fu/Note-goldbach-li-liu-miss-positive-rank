import FrozenLargeShiftRank

noncomputable section
open Filter

namespace LiLiuRemoteSelberg

theorem largeShiftWindowWeight_comm (N : ℕ) (δ ρ h : ℝ) (p q : ℕ) :
    largeShiftWindowWeight N δ ρ h p q = largeShiftWindowWeight N δ ρ h q p := by
  have hs (J : ℕ) : closeDifference N J p q ↔ closeDifference N J q p := by
    simp only [closeDifference, or_comm]
  have hp : largeShiftPair N h p q ↔ largeShiftPair N h q p := by
    constructor
    · rintro ⟨ha,hb,hc⟩
      exact ⟨hb,ha,fun x => hc ((hs _).mpr x)⟩
    · rintro ⟨ha,hb,hc⟩
      exact ⟨hb,ha,fun x => hc ((hs _).mp x)⟩
  simp only [largeShiftWindowWeight, hp, sievedProductWeight, productWindowWeight,
    logProduct, mul_comm (p : ℝ) q, add_comm (Real.log p) (Real.log q)]

theorem eventually_long_window_support {h δ ρ : ℝ} (_hh : 0 < h) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      let A := ⌊Real.exp ((1-h)*L)⌋₊
      ∀ p q : ℕ, 0 < p → 0 < q → A < p → A < q →
        largeShiftWindowWeight N δ ρ h p q ≠ 0 →
        Real.exp ((1+h)*L) < (p : ℝ) ∧ Real.exp ((1+h)*L) < (q : ℝ) ∧
          Real.exp ((2+2*h)*L) < (p : ℝ)*q ∧ (p : ℝ)*q < Real.exp ((2+δ)*L) := by
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with N hN
  intro L A p q hp hq hAp hAq hw
  have hkeep : largeShiftPair N h p q := by
    by_contra he
    exact hw (ite_eq_right he)
  have hs : sievedProductWeight N δ ρ p q ≠ 0 := by
    simpa only [largeShiftWindowWeight,ite_eq_left hkeep] using hw
  have long (k : ℕ) (hk : 0 < k) (hA : A < k) (hband : h*L < |Real.log k-L|) :
      Real.exp ((1+h)*L) < (k : ℝ) := by
    have hlo : Real.exp ((1-h)*L) < (k : ℝ) := (Nat.floor_lt (Real.exp_pos _).le).mp hA
    have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
    have hlog := Real.log_lt_log (Real.exp_pos _) hlo
    rw [Real.log_exp] at hlog
    apply (Real.exp_lt_exp.mpr ?_).trans_eq (Real.exp_log hk')
    rcases lt_abs.mp hband with hi | hi <;> linarith only [hlog,hi]
  have hpl := long p hp hAp hkeep.1
  have hql := long q hq hAq hkeep.2.1
  refine ⟨hpl,hql,?_,(sieved_product_window_support (by omega : 1 < N) hp hq hδ hs).2⟩
  rw [show (2+2*h)*L = (1+h)*L+(1+h)*L by ring, Real.exp_add]
  exact (mul_lt_mul_of_pos_left hql (Real.exp_pos _)).trans
    (mul_lt_mul_of_pos_right hpl (Nat.cast_pos.mpr hq))

theorem largeShiftWindowWeight_abs_le {N : ℕ} {δ ρ : ℝ} (hL : 1 ≤ Real.log N)
    (hδ : 0 < δ) (hρ : 0 ≤ ρ) (h : ℝ) (p q : ℕ) :
    |largeShiftWindowWeight N δ ρ h p q| ≤ 1 := by
  have hs := sieved_weight_mem hL hδ hρ p q
  unfold largeShiftWindowWeight
  split
  · rw [abs_of_nonneg hs.1]
    exact hs.2
  · norm_num

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.largeShiftWindowWeight_comm
#print axioms LiLiuRemoteSelberg.eventually_long_window_support
#print axioms LiLiuRemoteSelberg.largeShiftWindowWeight_abs_le
