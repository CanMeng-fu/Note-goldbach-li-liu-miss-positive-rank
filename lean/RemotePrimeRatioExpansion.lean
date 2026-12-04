import RemoteHeightMean
import RemotePrimeRatioCoefficients

noncomputable section
open ConditionalGoldbach Finset Complex
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

theorem translated_column (X : ℝ) (s : ℂ) (t : ℝ) {n : ℕ} (hn : 0 < n) :
    longColumnCoeff X (s+(t:ℂ)*I) n = longColumnCoeff X s n * heightPhase (-Real.log n) t := by
  have hnc : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [longColumnCoeff,heightPhase,Complex.cpow_def_of_ne_zero hnc,←Complex.natCast_log,
    Complex.ofReal_neg,mul_assoc,←Complex.exp_add]
  congr 3
  ring

private theorem translated_pair (N : ℕ) (X : ℝ) (s v : ℂ) (t : ℝ) {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) :
    longColumnCoeff X (s+(t:ℂ)*I) n * conj (longColumnCoeff X (v+(t:ℂ)*I) m) * residueSign N n m =
      ratioEntryCoeff N X s v (n,m) * heightPhase (Real.log m-Real.log n) t := by
  have hphase : heightPhase (-Real.log n) t * conj (heightPhase (-Real.log m) t) =
      heightPhase (Real.log m-Real.log n) t := by
    simp only [heightPhase,←Complex.exp_conj,map_mul,map_neg,Complex.conj_ofReal,Complex.conj_I,
      ←Complex.exp_add,Complex.ofReal_neg,Complex.ofReal_sub]
    congr 1
    ring
  rw [translated_column X s t hn,translated_column X v t hm,map_mul,←hphase]
  unfold ratioEntryCoeff
  ring

theorem synthesis_column {r : ℕ} (X : ℝ) (s : Fin r → ℂ)
    (z : EuclideanSpace ℂ (Fin r)) (n : ℕ) :
    longResidueCoeff X s z n = ∑ i, z i*longColumnCoeff X (s i) n := by
  simp only [longResidueCoeff,longColumnCoeff,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

private theorem sum_prime_far_pairs (N H M : ℕ) (c : ℕ → ℂ) :
    (∑ n ∈ range (M+1), ∑ m ∈ range (M+1),
      if n.Prime ∧ m.Prime ∧ n≠m ∧ (H*N < n ∨ H*N < m) then
        (c n*conj (c m)*residueSign N n m).re else 0) =
      (∑ x ∈ primeRatioPairs N H M, c x.1*conj (c x.2)*residueSign N x.1 x.2).re := by
  classical
  let A := range (M+1)
  let Q (x : ℕ×ℕ) := x.1.Prime ∧ x.2.Prime ∧ x.1≠x.2 ∧ (H*N < x.1 ∨ H*N < x.2)
  let R (x : ℕ×ℕ) := (x.1:ZMod N)=x.2 ∨ (x.1:ZMod N)=-(x.2:ZMod N)
  have hset : primeRatioPairs N H M = (A ×ˢ A).filter (fun x => Q x ∧ R x) := by
    ext ⟨n,m⟩
    simp only [primeRatioPairs,A,mem_filter,mem_product,mem_Icc,mem_range,Q,R]
    constructor
    · rintro ⟨⟨⟨_,h₁⟩,_,h₂⟩,hp,hq,hne,hfar,hr⟩
      exact ⟨⟨by omega,by omega⟩,⟨hp,hq,hne,hfar⟩,hr⟩
    · rintro ⟨⟨h₁,h₂⟩,⟨hp,hq,hne,hfar⟩,hr⟩
      exact ⟨⟨⟨hp.one_le,by omega⟩,hq.one_le,by omega⟩,hp,hq,hne,hfar,hr⟩
  rw [hset, Complex.re_sum,sum_filter,sum_product]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro m _
  change (if Q (n,m) then _ else _) = (if Q (n,m) ∧ R (n,m) then _ else _)
  by_cases hQ : Q (n,m)
  · by_cases hR : R (n,m)
    · simp [hQ,hR]
    · have hr : (n:ZMod N) ≠ m ∧ (n:ZMod N) ≠ -(m:ZMod N) := not_or.mp hR
      have hz : residueSign N n m = 0 := by simp [residueSign,hr.1,hr.2]
      simp [hQ,hR,hz]
  · simp [hQ]

/-- A common vertical shift multiplies each ordered prime-pair coefficient
by the phase of the logarithmic ratio q/p. -/
theorem prime_far_height_expansion {r : ℕ} (N H : ℕ) (D : ℝ) (s : Fin r → ℂ)
    (z : EuclideanSpace ℂ (Fin r)) (t : ℝ) :
    let X := Real.exp (D*Real.log N)
    primeFarOffDiagonal N H D (fun j => s j+(t:ℂ)*I) z =
      (∑ i, ∑ j, z i*conj (z j)*(∑ x ∈ primeRatioPairs N H ⌊X⌋₊,
        ratioEntryCoeff N X (s i) (s j) x * heightPhase (Real.log x.2-Real.log x.1) t)).re := by
  classical
  intro X
  let P := primeRatioPairs N H ⌊X⌋₊
  let c := longResidueCoeff X (fun j => s j+(t:ℂ)*I) z
  rw [show primeFarOffDiagonal N H D (fun j => s j+(t:ℂ)*I) z =
    (∑ x ∈ P, c x.1*conj (c x.2)*residueSign N x.1 x.2).re from sum_prime_far_pairs N H ⌊X⌋₊ c]
  apply congrArg Complex.re
  let F (i j : Fin r) (x : ℕ×ℕ) := z i*conj (z j)*
    (ratioEntryCoeff N X (s i) (s j) x * heightPhase (Real.log x.2-Real.log x.1) t)
  calc
    _ = ∑ x ∈ P, ∑ i, ∑ j, F i j x := by
      apply sum_congr rfl
      intro x hx
      have hx' := (mem_filter.mp hx).2
      have hn : 0 < x.1 := hx'.1.pos
      have hm : 0 < x.2 := hx'.2.1.pos
      simp only [c,synthesis_column,map_sum,map_mul]
      rw [sum_mul,sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_sum,sum_mul]
      apply sum_congr rfl
      intro j _
      dsimp only [F]
      rw [← translated_pair N X (s i) (s j) t hn hm]
      ring
    _ = ∑ i, ∑ x ∈ P, ∑ j, F i j x := sum_comm
    _ = ∑ i, ∑ j, ∑ x ∈ P, F i j x := sum_congr rfl fun _ _ => sum_comm
    _ = _ := by simp only [F,P,mul_sum]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.prime_far_height_expansion
