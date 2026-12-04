import RemoteCloseShiftMass
import RemoteWeightedPairSplit
import RemoteLowCongruence
import RemoteCloseShiftScale

noncomputable section
open Filter Finset
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)

namespace LiLiuRemoteSelberg

def largeShiftPair (N : ℕ) (h : ℝ) (p q : ℕ) : Prop :=
  let L := Real.log N
  h*L < |Real.log p - L| ∧ h*L < |Real.log q - L| ∧
    ¬closeDifference N ⌊Real.exp ((h/4)*L)⌋₊ p q

instance (N : ℕ) (h : ℝ) (p q : ℕ) : Decidable (largeShiftPair N h p q) := by
  unfold largeShiftPair
  infer_instance

theorem eventually_large_shift_pair_geometry {h : ℝ} (hh : 0 < h) :
    ∀ᶠ N : ℕ in atTop, ∀ p q : ℕ, 0 < p → p < q → residueSign N p q ≠ 0 →
      largeShiftPair N h p q → ∃ j : ℕ, ⌊Real.exp ((h/4)*Real.log N)⌋₊ < j ∧
        (q = p+j*N ∨ p+q = j*N) := by
  filter_upwards [eventually_close_shift_geometry hh, eventually_ge_atTop (1 : ℕ)] with N hgeom hN
  intro p q hp hpq hsign hkeep
  let L := Real.log N
  let J := ⌊Real.exp ((h/4)*L)⌋₊
  obtain ⟨_, hband, hfar⟩ := hkeep
  by_cases heq : (p : ZMod N) = (q : ZMod N)
  · have hd := ((ZMod.natCast_eq_natCast_iff p q N).mp heq).dvd'
    obtain ⟨j,hj⟩ := hd
    rw [Nat.mul_comm] at hj
    have hs : q = p+j*N := by omega
    have hjpos : 0 < j := by
      by_contra! he
      simp [Nat.eq_zero_of_le_zero he] at hs
      omega
    refine ⟨j, ?_, Or.inl hs⟩
    by_contra! hjle
    exact hfar ⟨j, mem_Icc.mpr ⟨hjpos,hjle⟩, Or.inl hs⟩
  · have hneg : (p : ZMod N) = -(q : ZMod N) := by
      by_contra hn
      exact hsign (by simp [residueSign, heq, hn])
    have hzero : ((p+q : ℕ) : ZMod N) = 0 := by rw [Nat.cast_add,hneg,neg_add_cancel]
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hzero
    have hNq : N ≤ 2*q := by
      have h := Nat.le_of_dvd (by omega : 0 < p+q) hd
      omega
    obtain ⟨j,hj⟩ := hd
    rw [Nat.mul_comm] at hj
    have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
    have hq := (hgeom.2.2 p q hp hpq hNq hband).1
    change Real.exp ((1+h)*L) < (q : ℝ) at hq
    have hL : 0 < L := hgeom.1
    have hJN : (J : ℝ) * N < q := calc
      _ ≤ Real.exp ((h/4)*L) * N :=
        mul_le_mul_of_nonneg_right (Nat.floor_le (Real.exp_pos _).le) hNr.le
      _ = Real.exp ((h/4)*L + L) := by rw [Real.exp_add,Real.exp_log hNr]
      _ ≤ Real.exp ((1+h)*L) := Real.exp_le_exp.mpr (by nlinarith only [mul_pos hh hL])
      _ < _ := hq
    have hJ : J*N < q := by exact_mod_cast hJN
    refine ⟨j, ?_, Or.inr hj⟩
    change J < j
    by_contra! hle
    have hmul := Nat.mul_le_mul_right N hle
    omega

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_large_shift_pair_geometry
