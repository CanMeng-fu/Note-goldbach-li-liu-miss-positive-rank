import RemotePositivePrimeBlock
import RemoteLargePrimeMatrix

noncomputable section
open ConditionalGoldbach
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

def zeroHeightEdgeAmplitude (X σ : ℝ) (p q : ℕ) : ℝ :=
  if p=q then 0 else blockRealColumn X σ p * blockRealColumn X σ q

def primeWindowPairWeight (W : ℝ → ℂ) (X σ U V : ℝ) (p q u v : ℕ) : ℝ :=
  zeroHeightEdgeAmplitude X σ p q * zeroHeightEdgeAmplitude X σ u v * ‖W U‖ * ‖W V‖

private theorem real_column (X σ : ℝ) (n : ℕ) :
    longColumnCoeff X (σ:ℂ) n = (blockRealColumn X σ n:ℂ) := by
  simp only [longColumnCoeff,blockRealColumn,Complex.ofReal_mul,Complex.ofReal_cpow (Nat.cast_nonneg n),
    Complex.ofReal_neg,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,
    Complex.ofReal_natCast]

private theorem real_sign (N n m : ℕ) : residueSign N n m = ((residueSign N n m).re:ℂ) := by
  unfold residueSign
  split_ifs <;> norm_num

theorem zero_height_edge_entry {N M : ℕ} (X σ : ℝ) (p q : ↥(largePrimeVertices N M)) :
    edgeEntry N M X (σ:ℂ) (σ:ℂ) p q =
      (((residueSign N p.val q.val).re * zeroHeightEdgeAmplitude X σ p.val q.val:ℝ):ℂ) := by
  by_cases h : p=q
  · subst q; simp [edgeEntry,zeroHeightEdgeAmplitude]
  · have hv : p.val≠q.val := fun he => h (Subtype.ext he)
    simp only [edgeEntry,ite_eq_left h,ratioEntryCoeff,real_column,Complex.conj_ofReal,
      zeroHeightEdgeAmplitude,ite_eq_right hv,Complex.ofReal_mul]
    rw [←real_sign]
    ring

theorem primeWindowPairWeight_nonneg (W : ℝ → ℂ) {X : ℝ} (hX : 1<X)
    (σ U V : ℝ) (p q u v : ℕ) : 0 ≤ primeWindowPairWeight W X σ U V p q u v := by
  have hc (n : ℕ) : 0 ≤ blockRealColumn X σ n := mul_nonneg
    (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (smoothedPerronWeight_nonneg_le_one hX n).1)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have ha (n m : ℕ) : 0 ≤ zeroHeightEdgeAmplitude X σ n m := by
    unfold zeroHeightEdgeAmplitude
    split
    · exact le_rfl
    · exact mul_nonneg (hc n) (hc m)
  exact mul_nonneg (mul_nonneg (mul_nonneg (ha p q) (ha u v)) (norm_nonneg _)) (norm_nonneg _)

theorem zero_height_prime_window_sign (W : ℝ → ℂ) (hW : ∀ x, (W x).im=0 ∧ 0≤(W x).re)
    {N M : ℕ} {X : ℝ} (hX : 1<X) (σ U V : ℝ) (p q u v : ↥(largePrimeVertices N M)) :
    (edgeEntry N M X (σ:ℂ) (σ:ℂ) p q * W U *
      conj (edgeEntry N M X (σ:ℂ) (σ:ℂ) u v * W V)).re =
        (residueSign N p.val q.val).re * (residueSign N u.val v.val).re *
          primeWindowPairWeight W X σ U V p.val q.val u.val v.val ∧
      0 ≤ primeWindowPairWeight W X σ U V p.val q.val u.val v.val := by
  refine ⟨?_,primeWindowPairWeight_nonneg W hX σ U V p.val q.val u.val v.val⟩
  have hw (t : ℝ) : W t = (‖W t‖:ℂ) := by
    have he : W t = ((W t).re:ℂ) := Complex.ext rfl (hW t).1
    conv_rhs => rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hW t).2]
    exact he
  conv_lhs => rw [hw U,hw V]
  simp only [zero_height_edge_entry, ←Complex.ofReal_mul, Complex.conj_ofReal,Complex.ofReal_re,
    primeWindowPairWeight]
  ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.zero_height_edge_entry
#print axioms LiLiuRemoteSelberg.primeWindowPairWeight_nonneg
#print axioms LiLiuRemoteSelberg.zero_height_prime_window_sign
