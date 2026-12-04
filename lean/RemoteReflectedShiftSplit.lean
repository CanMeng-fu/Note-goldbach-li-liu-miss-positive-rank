import RemoteReflectedShiftSums

noncomputable section
open Finset Complex
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

private def shiftRow (N : ℕ) (f : ℕ → ℂ) (w : ℕ → ℕ → ℝ) (p q : ℕ) : ℝ :=
  if p ≠ q then (f p * conj (f q) * residueSign N p q).re * w p q else 0

private theorem short_row_zero {N A p q : ℕ} (hA : 2*A < N) (hp : p ≤ A) (hq : q ≤ A)
    (hp0 : 0 < p) (f : ℕ → ℂ) (w : ℕ → ℕ → ℝ) : shiftRow N f w p q = 0 := by
  by_cases he : p = q
  · simp [shiftRow,he]
  have hne : (p : ZMod N) ≠ (q : ZMod N) := by
    intro h
    have hh := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h
    exact he (by simpa only [Nat.mod_eq_of_lt (by omega : p < N),Nat.mod_eq_of_lt (by omega : q < N)] using hh)
  have hneg : (p : ZMod N) ≠ -(q : ZMod N) := by
    intro h
    have hzero : ((p+q : ℕ) : ZMod N) = 0 := by rw [Nat.cast_add,h,neg_add_cancel]
    have hh := Nat.le_of_dvd (by omega : 0 < p+q) ((ZMod.natCast_eq_zero_iff _ _).mp hzero)
    omega
  simp [shiftRow,residueSign,hne,hneg]

private theorem short_row_swap (N : ℕ) (f : ℕ → ℂ) (w : ℕ → ℕ → ℝ) (hw : ∀ p q, w p q = w q p)
    (p q : ℕ) : shiftRow N f w p q = shiftRow N f w q p := by
  by_cases h : p = q
  · rw [h]
  have hn : (p : ZMod N) = -(q : ZMod N) ↔ (q : ZMod N) = -(p : ZMod N) := by
    constructor <;> intro he <;> rw [he,neg_neg]
  have hs : residueSign N p q = conj (residueSign N q p) := by
    simp only [residueSign, mul_comm q p, (eq_comm : (q : ZMod N)=p ↔ (p : ZMod N)=q), ← hn]
    split_ifs <;> simp
  simp only [shiftRow,ite_eq_left h,ite_eq_left (Ne.symm h),hw p q]
  congr 1
  rw [hs, ←Complex.conj_re (f q * conj (f p) * residueSign N q p),map_mul,map_mul,Complex.conj_conj]
  congr 1
  ring

private theorem short_shift_row {N M p : ℕ} (hN : 4 ≤ N) (hp : 0 < p) (hshort : 2*p < N)
    (hc : p.Coprime N) (f : ℕ → ℂ) (w : ℕ → ℕ → ℝ) :
    (∑ q ∈ (Icc 1 M).filter (largePrimeAt N), shiftRow N f w p q) =
      (∑ j ∈ Icc 1 (M+1), f p * ((shiftEndpointWeight N M w p (j*N+p) : ℂ) * conj (f (j*N+p)) -
        (shiftEndpointWeight N M w p (j*N-p) : ℂ) * conj (f (j*N-p)))).re := by
  let G (q : ℕ) := (shiftEndpointWeight N M w p q : ℂ)*conj (f q)
  have hre := short_shift_reindex (M:=M) hN hp hshort hc G (by
    intro q hq
    have hn : q ∉ (Icc 1 M).filter (largePrimeAt N) := fun hs => hq (mem_filter.mp hs).1
    simp only [G,shiftEndpointWeight,ite_eq_right hn,Complex.ofReal_zero,zero_mul])
  change _ = (∑ j ∈ Icc 1 (M+1), f p*(G (j*N+p) - G (j*N-p))).re
  rw [←mul_sum,←hre,mul_sum,Complex.re_sum,sum_filter]
  apply sum_congr rfl
  intro q hq
  by_cases hqp : p = q
  · simp [shiftRow,hqp]
  by_cases hq' : largePrimeAt N q
  · simp only [shiftRow,ite_eq_left hqp,ite_eq_left (Ne.symm hqp),ite_eq_left hq',G,
      shiftEndpointWeight,ite_eq_left (mem_filter.mpr ⟨hq,hq'⟩)]
    rw [← Complex.re_mul_ofReal]
    congr 1
    ring
  · simp [hq',shiftEndpointWeight,G]

theorem weighted_prime_off_split_short_shifts {N A r : ℕ} (hN : 4 ≤ N) (hshort : 2*A < N)
    (D : ℝ) (hAM : A ≤ ⌊Real.exp (D*Real.log N)⌋₊) (s : Fin r → ℂ)
    (z : EuclideanSpace ℂ (Fin r)) (w : ℕ → ℕ → ℝ) (hw : ∀ p q, w p q = w q p) :
    let X := Real.exp (D*Real.log N)
    weightedPrimeOff N D s z w =
      weightedPrimeOff N D s z (fun p q => if A < p ∧ A < q then w p q else 0) +
        2*(shortActualShifts N ⌊X⌋₊ A (longResidueCoeff X s z) w).re := by
  intro X
  let M := ⌊X⌋₊
  let f := longResidueCoeff X s z
  let S := (Icc 1 M).filter (largePrimeAt N)
  let R := shiftRow N f w
  let C (p q : ℕ) := if p ≤ A then R p q else 0
  let B (p q : ℕ) := if A < p ∧ A < q then R p q else 0
  have hset : (range (M+1)).filter (largePrimeAt N) = S := by
    ext p
    simp only [S,mem_filter,mem_range,mem_Icc]
    constructor
    · rintro ⟨h,hp⟩
      exact ⟨⟨hp.1.one_le,by omega⟩,hp⟩
    · rintro ⟨⟨_,h⟩,hp⟩
      exact ⟨by omega,hp⟩
  have hsplit (p : ℕ) (hp : p ∈ S) (q : ℕ) :
      R p q = B p q + C p q + C q p := by
    have hp0 := (mem_Icc.mp (mem_filter.mp hp).1).1
    have hswap := short_row_swap N f w hw p q
    change R p q = R q p at hswap
    by_cases h : p ≤ A <;> by_cases h' : q ≤ A
    · have hz := short_row_zero hshort h h' hp0 f w
      change R p q = 0 at hz
      simp [B,C,h,h',not_lt.mpr h,hz,←hswap]
    · simp [B,C,h,h',not_lt.mpr h]
    · simp [B,C,h,h',not_lt.mpr h',hswap]
    · simp [B,C,h,h',lt_of_not_ge h,lt_of_not_ge h']
  have hs : S.filter (fun p => p ≤ A ∧ p.Coprime N) = shortShiftPrimes N A := by
    ext p
    simp only [S,shortShiftPrimes,mem_filter,mem_Icc]
    change A ≤ M at hAM
    constructor
    · rintro ⟨⟨⟨hp,_⟩,hp'⟩,ha,hc⟩
      exact ⟨⟨hp,ha⟩,hp',hc⟩
    · rintro ⟨⟨hp,ha⟩,hp',hc⟩
      exact ⟨⟨⟨hp,ha.trans hAM⟩,hp'⟩,ha,hc⟩
  have hC : (∑ p ∈ S, ∑ q ∈ S, C p q) = (shortActualShifts N M A f w).re := by
    rw [shortActualShifts,Complex.re_sum,←hs]
    conv_rhs => rw [sum_filter]
    apply sum_congr rfl
    intro p hp
    have hp0 := (mem_Icc.mp (mem_filter.mp hp).1).1
    by_cases h : p ≤ A
    · by_cases hc : p.Coprime N
      · simpa only [C,ite_eq_left h,ite_eq_left (And.intro h hc),R,S] using
          short_shift_row (M:=M) hN hp0 (by omega : 2*p<N) hc f w
      · simp [C,h,hc,R,shiftRow,residueSign,Nat.coprime_mul_iff_left]
    · simp [C,h]
  have hfull : (∑ p ∈ S, ∑ q ∈ S, R p q) =
      (∑ p ∈ S, ∑ q ∈ S, B p q) + 2*(shortActualShifts N M A f w).re := by
    calc
      _ = ∑ p ∈ S, ∑ q ∈ S, (B p q + C p q + C q p) :=
        sum_congr rfl fun p hp => sum_congr rfl fun q _ => hsplit p hp q
      _ = _ := by
        simp only [sum_add_distrib]
        rw [sum_comm (f := fun p q => C q p),hC]
        ring
  change (∑ p ∈ (range (M+1)).filter (largePrimeAt N), ∑ q ∈ (range (M+1)).filter (largePrimeAt N), R p q) =
    (∑ p ∈ (range (M+1)).filter (largePrimeAt N), ∑ q ∈ (range (M+1)).filter (largePrimeAt N),
       shiftRow N f (fun p q => if A < p ∧ A < q then w p q else 0) p q) + _
  rw [hset,hfull]
  congr 1
  apply sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  by_cases h : A < p ∧ A < q <;> by_cases h' : p ≠ q <;> simp [B,R,shiftRow,h,h']

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.weighted_prime_off_split_short_shifts
