import RemoteCloseShiftScale
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
open Filter Finset

namespace LiLiuRemoteSelberg

theorem reflected_partner_gap {p n q : ℕ} (hp : 2*p<n) (hq : q=n+p ∨ q=n-p) :
    0<q ∧ n≤2*q ∧ |Real.log q-Real.log n| ≤ 2*(p:ℝ)/n := by
  have hn : 0<(n:ℝ) := Nat.cast_pos.mpr (by omega)
  rcases hq with rfl | rfl
  · refine ⟨by omega,by omega,?_⟩
    have h₁ : 0 < (n+p:ℕ) := by omega
    have h₂ := Real.log_le_log hn (Nat.cast_le.mpr (Nat.le_add_right n p))
    rw [abs_of_nonneg (sub_nonneg.mpr h₂),←Real.log_div (Nat.cast_pos.mpr h₁).ne' hn.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos (Nat.cast_pos.mpr h₁) hn)).trans
    push_cast
    apply (sub_le_iff_le_add).mpr
    field_simp
    linarith only [Nat.cast_nonneg (α:=ℝ) p]
  · have hqn : 0<n-p := by omega
    have hq' : 0<((n-p:ℕ):ℝ) := Nat.cast_pos.mpr hqn
    have h₂ := Real.log_le_log hq' (Nat.cast_le.mpr (Nat.sub_le n p))
    refine ⟨hqn,by omega,?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr h₂),neg_sub,←Real.log_div hn.ne' hq'.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos hn hq')).trans
    have hpc : (p:ℝ) ≤ n := Nat.cast_le.mpr (by omega)
    have hhalf : (n:ℝ)≤2*((n-p:ℕ):ℝ) := by exact_mod_cast (show n≤2*(n-p) by omega)
    have hid : (n:ℝ)/((n-p:ℕ):ℝ)-1 = (p:ℝ)/((n-p:ℕ):ℝ) := by
      field_simp
      rw [Nat.cast_sub (show p≤n by omega)]
      ring
    rw [hid]
    apply (div_le_div_iff₀ hq' hn).mpr
    linarith only [mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg (α:=ℝ) p)]

/-- All indices in the finite signed shift expansion have logarithmic size
bounded by a fixed multiple of log N, also when a partner is past the cutoff. -/
theorem eventually_reflected_shift_scale {D h : ℝ} (hD : 1≤D) (hh : 0<h) (c : ℝ) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      let M := ⌊Real.exp (D*L)⌋₊
      let A := ⌊Real.exp ((1-h)*L)⌋₊
      4≤N ∧ 1≤L ∧ c/L≤1 ∧ A≤M ∧ 2*A<N ∧
      ∀ p ∈ Icc 1 A, ∀ j ∈ Icc 1 (M+1), Real.log p ≤ (D+3)*L ∧
        Real.log (j*N : ℕ) ≤ (D+3)*L ∧ Real.log (j*N+p : ℕ) ≤ (D+3)*L ∧
        Real.log (j*N-p : ℕ) ≤ (D+3)*L := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (4:ℕ),ht.eventually_ge_atTop 1,ht.eventually_ge_atTop c,
    (ht.const_mul_atTop hh).eventually_gt_atTop (Real.log 2)] with N hN hL1 hLc hsh
  intro L M A
  change 1≤L at hL1
  change c≤L at hLc
  change Real.log 2<h*L at hsh
  have hL : 0<L := by linarith
  have hNr : 0<(N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hX : 1 ≤ Real.exp (D*L) := Real.one_le_exp (by nlinarith)
  have hM := Nat.floor_le (Real.exp_pos (D*L)).le
  have hA := Nat.floor_le (Real.exp_pos ((1-h)*L)).le
  have hsep : 2*(A:ℝ)<N := by
    have hx : Real.log 2+(1-h)*L < L := by linarith only [hsh]
    have hn : Real.exp L=(N:ℝ) := Real.exp_log hNr
    have he := Real.exp_lt_exp.mpr hx
    rw [Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2),hn] at he
    exact (mul_le_mul_of_nonneg_left hA (by norm_num : (0:ℝ)≤2)).trans_lt he
  have ham : A≤M := Nat.floor_mono (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith : 1-h≤D) hL.le))
  have hA' : 2*A<N := by exact_mod_cast hsep
  refine ⟨hN,hL1,(div_le_one hL).mpr hLc,ham,hA',?_⟩
  intro p hp j hj
  have hpa := (mem_Icc.mp hp).2
  have hjr : (j:ℝ) ≤ (M:ℝ)+1 := by exact_mod_cast (mem_Icc.mp hj).2
  have hp' : 0<p := (mem_Icc.mp hp).1
  have hj' : 0<j := (mem_Icc.mp hj).1
  have hbase : N ≤ j*N := by simpa only [one_mul] using Nat.mul_le_mul_right N (mem_Icc.mp hj).1
  have hb : (j:ℝ)*(N:ℝ)+(p:ℝ) ≤ 3*Real.exp (D*L)*(N:ℝ) := by
    have hj' : (j:ℝ) ≤ 2*Real.exp (D*L) := by linarith only [hjr,hM,hX]
    have hpN : (p:ℝ) ≤ (N:ℝ) := Nat.cast_le.mpr (by omega)
    linarith only [mul_le_mul_of_nonneg_right hj' hNr.le,
      mul_le_mul_of_nonneg_right hX hNr.le,hpN]
  have hlog₃ : Real.log 3 ≤ 2*L := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3),hL1]
  have htop := Real.log_le_log (mul_pos (Nat.cast_pos.mpr hj') hNr |>.trans_le
    (le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) p))) hb
  rw [Real.log_mul (by positivity) hNr.ne',Real.log_mul (by norm_num) (Real.exp_pos _).ne',
    Real.log_exp] at htop
  have hlog : Real.log (j*N+p : ℕ) ≤ (D+3)*L := by
    push_cast
    change _ ≤ Real.log 3+D*L+L at htop
    linarith only [htop,hlog₃]
  have hm (n : ℕ) (hn : 0<n) (hle : n≤j*N+p) : Real.log n ≤ (D+3)*L :=
    (Real.log_le_log (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr hle)).trans hlog
  exact ⟨hm p hp' (by omega),hm (j*N) (by omega) (by omega),hlog,hm (j*N-p) (by omega) (by omega)⟩

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.reflected_partner_gap
#print axioms LiLiuRemoteSelberg.eventually_reflected_shift_scale
