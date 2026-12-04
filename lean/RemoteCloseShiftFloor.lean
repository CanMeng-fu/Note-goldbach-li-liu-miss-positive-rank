import RemoteCloseShiftMass
import RemoteEqualShiftPhase
import RemoteCloseShiftScale
import RemoteWeightedPairSplit

noncomputable section
open Filter Finset ConditionalGoldbach
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

/-- On a pair with equal residue the odd-character coefficient is zero or one. -/
private theorem equal_shift_sign {p q J N : ℕ} (hs : closeDifference N J p q) :
    residueSign N p q = 0 ∨ residueSign N p q = 1 := by
  obtain ⟨j,_,hh⟩ := hs
  have hmod : (p : ZMod N) = (q : ZMod N) := by
    rcases hh with hh | hh <;> rw [hh] <;> simp
  simp only [residueSign,hmod,ite_true]
  split_ifs <;> simp

theorem eventually_close_shift_floor {D H c h a : ℝ} (hD : 0<D) (hH : 0<H)
    (hc : 0<c) (hh : 0<h) (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      let J := ⌊Real.exp ((h/4)*L)⌋₊
      ∀ (r : ℕ), (r:ℝ) ≤ 2*L^2 → ∀ (t : Fin r → ℝ), (∀ j, |t j| ≤ H*L) →
      ∀ (z : EuclideanSpace ℂ (Fin r)) (w : ℕ → ℕ → ℝ),
        (∀ p q, 0 ≤ w p q ∧ w p q ≤ 1) →
        (∀ p q, w p q ≠ 0 → closeDifference N J p q ∧
          h*L < |Real.log p-L| ∧ h*L < |Real.log q-L|) →
        -(a*L^2)*‖z‖^2 ≤ weightedPrimeOff N D (fun j => line (c/L) (t j)) z w := by
  classical
  filter_upwards [eventually_close_shift_geometry hh,eventually_close_shift_budget hD hH hh ha,
    eventually_ge_atTop (2:ℕ)] with N hgeom hbgt hn
  intro L J r hr t ht z w hw hs
  let X := Real.exp (D*L)
  let M := ⌊X⌋₊
  let S := (range (M+1)).filter (largePrimeAt N)
  let s (j : Fin r) := line (c/L) (t j)
  let f := longResidueCoeff X s z
  let e := 2*Real.exp ((h/4-h)*L)
  let A := (r:ℝ)*(H*L)^2*e^2*‖z‖^2
  let B (p q : ℕ) := if closeDifference N J p q then lowAmplitude p*lowAmplitude q else 0
  let row (p q : ℕ) := if p≠q then (f p*conj (f q)*residueSign N p q).re*w p q else 0
  obtain ⟨hL,_,hg⟩ := hgeom
  have hX : 1<X := Real.one_lt_exp_iff.mpr (mul_pos hD hL)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB (p q : ℕ) : 0 ≤ B p q := by
    dsimp only [B]; split_ifs <;> first | exact mul_nonneg (lowAmplitude_nonneg _) (lowAmplitude_nonneg _) | rfl
  have hsub : S ⊆ Icc 1 M := by
    intro n hn'
    obtain ⟨hI,hp⟩ := mem_filter.mp hn'
    exact mem_Icc.mpr ⟨hp.1.one_le,Nat.le_of_lt_succ (mem_range.mp hI)⟩
  have hpq (p q : ℕ) (hp : 0<p) (hlt : p<q) (hnear : closeDifference N J p q)
      (hq : h*L < |Real.log q-L|) :
      -(lowAmplitude p*lowAmplitude q)*A ≤ (f p*conj (f q)).re := by
    obtain ⟨j,hj,hy|hy⟩ := hnear
    · obtain ⟨hj1,hjJ⟩ := mem_Icc.mp hj
      have h₁ := Nat.mul_le_mul_right N hj1
      have h₂ := Nat.mul_le_mul_right N hjJ
      have hle : q ≤ p+J*N := hy.trans_le (Nat.add_le_add_left h₂ p)
      have hgp := (hg p q hp hlt (by simp only [one_mul] at h₁; omega) hq).2 hle
      have h := equal_shift_pair_re_lower hX (div_nonneg hc.le hL.le) t ht z hp hlt hgp
      change _ ≤ (f p*conj (f q)).re at h
      exact le_trans (by dsimp only [A]; linarith only : -(lowAmplitude p*lowAmplitude q)*A ≤ _) h
    · omega
  have hrow (p q : ℕ) (hp : p∈S) (hq : q∈S) : -(B p q*A) ≤ row p q := by
    by_cases hw0 : w p q = 0
    · have hz : row p q = 0 := by dsimp only [row]; simp [hw0]
      rw [hz]; exact neg_nonpos.mpr (mul_nonneg (hB ..) hA)
    obtain ⟨hnear,hp',hq'⟩ := hs p q hw0
    have hn' : p≠q := by
      obtain ⟨j,hj,h₁|h₂⟩ := hnear <;>
        have hx := Nat.mul_pos (mem_Icc.mp hj).1 (show 0<N by omega) <;> omega
    dsimp only [row,B]
    rw [ite_eq_left hnear,ite_eq_left hn']
    rcases equal_shift_sign hnear with hz | ho
    · rw [hz,mul_zero,Complex.zero_re,zero_mul]
      exact neg_nonpos.mpr (mul_nonneg (mul_nonneg (lowAmplitude_nonneg _) (lowAmplitude_nonneg _)) hA)
    rw [ho,mul_one]
    have hbase : -(lowAmplitude p*lowAmplitude q)*A ≤ (f p*conj (f q)).re := by
      rcases lt_or_gt_of_ne hn' with h | h
      · exact hpq p q (mem_Icc.mp (hsub hp)).1 h hnear hq'
      obtain ⟨j,hj,hj'⟩ := hnear
      have hx := hpq q p (mem_Icc.mp (hsub hq)).1 h ⟨j,hj,hj'.symm⟩ hp'
      rw [mul_comm (lowAmplitude q),show (f q*conj (f p)).re=(f p*conj (f q)).re by
        simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]; ring] at hx
      exact hx
    have hneg : -(lowAmplitude p*lowAmplitude q)*A ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
        (mul_nonneg (lowAmplitude_nonneg _) (lowAmplitude_nonneg _))) hA
    have hl := mul_le_mul_of_nonpos_left (hw p q).2 hneg
    apply le_trans _ (mul_le_mul_of_nonneg_right hbase (hw p q).1)
    simpa only [mul_one,neg_mul] using hl
  have hM : 0 < M := Nat.le_floor (by simpa using hX.le)
  have hlog := (Real.log_le_log (Nat.cast_pos.mpr hM) (Nat.floor_le (Real.exp_pos (D*L)).le)).trans_eq
    (Real.log_exp _)
  have hΛ (n : ℕ) (hn' : n∈Icc 1 M) : mangoldt n ≤ D*L :=
    ArithmeticFunction.vonMangoldt_le_log.trans ((Real.log_le_log
      (Nat.cast_pos.mpr (mem_Icc.mp hn').1) (Nat.cast_le.mpr (mem_Icc.mp hn').2)).trans hlog)
  have hmass := close_shift_double_mass (N:=N) (J:=J) (show 0<N by omega) (mul_nonneg hD.le hL.le) hΛ
  have htotal : (∑ p∈S,∑ q∈S,B p q) ≤ 2*(J:ℝ)*(D*L)^2*(1+D*L) := by
    calc
      _ ≤ ∑ p∈S,∑ q∈Icc 1 M,B p q := sum_le_sum fun p _ =>
        sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => hB p q
      _ ≤ ∑ p∈Icc 1 M,∑ q∈Icc 1 M,B p q := sum_le_sum_of_subset_of_nonneg hsub
        fun p _ _ => sum_nonneg fun q _ => hB p q
      _ ≤ _ := hmass.trans (mul_le_mul_of_nonneg_left (by linarith only [hlog]) (by positivity))
  let U := 2*(J:ℝ)*(D*L)^2*(1+D*L)
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hscl := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hr (sq_nonneg (H*L))) (sq_nonneg e)) hU
  change (2*L^2)*(H*L)^2*e^2*U ≤ a*L^2 at hbgt
  have hbudget := mul_le_mul_of_nonneg_right (hscl.trans hbgt) (sq_nonneg ‖z‖)
  have hsum := sum_le_sum (s:=S) (fun p hp => sum_le_sum (s:=S) (fun q hq => hrow p q hp hq))
  simp only [sum_neg_distrib,←sum_mul] at hsum
  change _ ≤ ∑ p∈S,∑ q∈S,row p q
  apply le_trans _ hsum
  change _ ≤ -((∑ p∈S,∑ q∈S,B p q)*A)
  have hprod := mul_le_mul_of_nonneg_right htotal hA
  change _ ≤ U*A at hprod
  dsimp only [A] at hprod
  linarith only [hprod,hbudget]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_close_shift_floor
