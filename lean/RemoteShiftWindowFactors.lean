import FrozenLargeShiftRank
import RemoteReflectedShiftSums

noncomputable section
open Filter Finset

namespace LiLiuRemoteSelberg

def shiftWindowLo (N : ℕ) (ρ h : ℝ) (p q : ℕ) : ℝ :=
  let L := Real.log N
  if h*L < |Real.log p-L| ∧ Real.exp ((1+h)*L) < (q:ℝ) ∧
      tinyPrimeMax N ≤ q ∧ sievedProductCutoff N ρ < (p:ℝ)*q then 1 else 0

def shiftWindowHi (N M : ℕ) (δ : ℝ) (p q : ℕ) : ℝ :=
  (if q ≤ M then 1 else 0) * (1-productRamp (2+δ/2) (δ/2) (logProduct (Real.log N) p q))

theorem eventually_shift_window_factors {h δ ρ : ℝ} (hh : 0 < h) (_hδ : 0 < δ) (hρ : 0 < ρ) :
    ∀ᶠ N : ℕ in atTop, ∀ M p j q : ℕ, 0 < p → 2*p < N → 1 ≤ j → (q = j*N+p ∨ q = j*N-p) →
      shiftEndpointWeight N M (largeShiftWindowWeight N δ ρ h) p q =
        (if q.Prime then 1 else 0) * shiftWindowLo N ρ h p q * shiftWindowHi N M δ p q := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_close_shift_geometry hh,hl.eventually_ge_atTop 1,
    (hl.const_mul_atTop (show 0 < h-h/4 by linarith)).eventually_ge_atTop (Real.log 2)] with N hgeo hL1 hgap
  intro M p j q hp hshort hj hjq
  let L := Real.log N
  let J := ⌊Real.exp ((h/4)*L)⌋₊
  change 1 ≤ L at hL1
  change Real.log 2 ≤ (h-h/4)*L at hgap
  have hNr : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hjN : N ≤ j*N := by simpa only [one_mul] using Nat.mul_le_mul_right N hj
  have hpq : p < q := by rcases hjq with he | he <;> omega
  have hNq : N ≤ 2*q := by rcases hjq with he | he <;> omega
  have hceil : ((J:ℝ)+1)*N ≤ Real.exp ((1+h)*L) := by
    have hJ : (J:ℝ) ≤ Real.exp ((h/4)*L) := Nat.floor_le (Real.exp_pos _).le
    have h1 : 1 ≤ Real.exp ((h/4)*L) := Real.one_le_exp_iff.mpr (mul_nonneg (by positivity) (by linarith))
    calc
      _ ≤ (2*Real.exp ((h/4)*L))*N := mul_le_mul_of_nonneg_right (by linarith only [hJ,h1]) hNr.le
      _ = Real.exp (Real.log 2+(h/4)*L+L) := by
        rw [Real.exp_add,Real.exp_add,Real.exp_log (by norm_num : 0<(2:ℝ)),Real.exp_log hNr]
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hgap])
  have hkeep : largeShiftPair N h p q ↔ h*L < |Real.log p-L| ∧ Real.exp ((1+h)*L) < (q:ℝ) := by
    constructor
    · rintro ⟨hb,hb',_⟩
      exact ⟨hb,(hgeo.2.2 p q hp hpq hNq hb').1⟩
    · rintro ⟨hb,hq⟩
      have hlog := Real.log_lt_log (Real.exp_pos _) hq
      rw [Real.log_exp] at hlog
      refine ⟨hb,lt_abs.mpr (Or.inl (by linarith only [hlog] : h*L < Real.log q-L)),?_⟩
      rintro ⟨k,hk,heq⟩
      have hkj := (mem_Icc.mp hk).2
      change k ≤ J at hkj
      have hm := Nat.mul_le_mul_right N hkj
      have hqp : q ≤ (J+1)*N := by
        rw [Nat.add_mul,one_mul]
        rcases heq with heq | heq <;> omega
      have hqr : (q:ℝ) ≤ ((J:ℝ)+1)*N := by exact_mod_cast hqp
      exact (not_lt.mpr (hqr.trans hceil)) hq
  have hden : 1 ≤ (1+L)^5 := one_le_pow₀ (by linarith)
  have hlo : hyperbolaCutoff N ≤ (N:ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (div_le_self hNr.le hden) 2
  have hhi : (N:ℝ)^2 ≤ sievedProductCutoff N ρ :=
    pow_le_pow_left₀ hNr.le (le_mul_of_one_le_right hNr.le (Real.one_le_rpow hL1 hρ.le)) 2
  have hcut : sievedProductWeight N δ ρ p q =
      if sievedProductCutoff N ρ < (p:ℝ)*q then
        1-productRamp (2+δ/2) (δ/2) (logProduct L p q) else 0 := by
    by_cases hh' : sievedProductCutoff N ρ < (p:ℝ)*q
    · have hn := not_le.mpr ((hlo.trans hhi).trans_lt hh')
      simp [sievedProductWeight,productWindowWeight,hh',not_le.mpr hh',hn,L]
    · simp [sievedProductWeight,hh',le_of_not_gt hh']
  have hmem : q ∈ (Icc 1 M).filter (largePrimeAt N) ↔ q ≤ M ∧ q.Prime ∧ tinyPrimeMax N ≤ q := by
    simp [mem_filter,mem_Icc,largePrimeAt,show 1≤q by omega]
  unfold shiftEndpointWeight largeShiftWindowWeight shiftWindowLo shiftWindowHi
  rw [hcut]
  simp only [hmem,hkeep]
  change (if q ≤ M ∧ q.Prime ∧ tinyPrimeMax N ≤ q then
    (if h*L < |Real.log p-L| ∧ Real.exp ((1+h)*L) < (q:ℝ) then _ else 0) else 0) = _
  by_cases hm : q ≤ M <;> by_cases hp' : q.Prime <;> by_cases ht : tinyPrimeMax N ≤ q <;>
    simp_all only [ite_false,ite_true,false_and,true_and,and_false,and_true,zero_mul,mul_zero,
      one_mul,ite_and,L]
  split_ifs <;> simp_all

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_shift_window_factors
