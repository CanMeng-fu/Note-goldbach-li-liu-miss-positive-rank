import BulkMinorSpacing

noncomputable section
open Finset Filter
open scoped ComplexConjugate
namespace LiLiuBulkMass

/-- Matrix index of the common minor-arc Fourier coefficient. On the chosen
window each index is an ordinary nonnegative integer, without modular wrap. -/
def minorIndex (N d i j : ℕ) := if i≤j then N+2*((j-i)*d) else N-2*((i-j)*d)

def minorForm {k : ℕ} (N d : ℕ) (z : Fin k → ℂ) : ℝ :=
  -(∑ i, ∑ j, (z i * conj (z j) * centralMinor N (minorIndex N d i j)).re)

private theorem diagonal_bound {k : ℕ} (c : Fin k → Fin k → ℂ) (e b : ℝ)
    (e0 : 0≤e) (diag : ∀ i, (c i i).re ≤ -b) (off : ∀ i j, i≠j → ‖c i j‖≤e)
    (z : Fin k → ℂ) :
    (b-k*e)*(∑ i, ‖z i‖^2) ≤ -(∑ i,∑ j,(z i*conj (z j)*c i j).re) := by
  classical
  have each (i j : Fin k) : (z i*conj (z j)*c i j).re ≤
      (if i=j then -b*‖z i‖^2 else 0) + e*‖z i‖*‖z j‖ := by
    by_cases hij : i=j
    · subst j
      rw [ite_eq_left rfl,Complex.mul_conj',←Complex.ofReal_pow,Complex.re_ofReal_mul]
      linarith only [mul_le_mul_of_nonneg_left (diag i) (sq_nonneg ‖z i‖),
        mul_nonneg (mul_nonneg e0 (norm_nonneg (z i))) (norm_nonneg (z i))]
    · rw [ite_eq_right hij,zero_add]
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul,norm_mul,RCLike.norm_conj]
      nlinarith only [mul_le_mul_of_nonneg_left (off i j hij) (mul_nonneg (norm_nonneg (z i)) (norm_nonneg (z j)))]
  have all := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => each i j))
  simp_rw [sum_add_distrib,sum_ite_eq,ite_eq_left (mem_univ _),←mul_sum] at all
  have cs := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun i : Fin k => ‖z i‖)
  simp only [card_univ,Fintype.card_fin] at cs
  have sumprod : (∑ i, e*‖z i‖*(∑ j,‖z j‖))=e*(∑ i, ‖z i‖)^2 := by
    rw [←sum_mul,←mul_sum]; ring
  rw [sumprod] at all
  nlinarith only [all,mul_le_mul_of_nonneg_left cs e0]

/-- The minus real minor-arc quadratic form is uniformly coercive on all complex
trigonometric polynomials with these k consecutive multiples of one frequency. -/
theorem eventually_minor_form_floor :
    ∀ᶠ N : ℕ in atTop, frozenSmall N →
      let H := ⌊(N:ℝ)/(Real.log N)^12⌋₊
      let k := max 1 ⌊(Real.log N)^2⌋₊
      ∃ d : ℕ, 0<d ∧ k*d≤H ∧ ∀ z : Fin k→ℂ,
        ((N:ℝ)/147456)*(∑ i,‖z i‖^2) ≤ minorForm N d z := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_minor_spacing,hl.eventually_ge_atTop 147456] with N h hL
  intro hf H k
  let L := Real.log N
  change 147456≤L at hL
  have lp : 0<L := by linarith only [hL]
  have l1 : 1≤L := by linarith only [hL]
  have kle : (k:ℝ)≤L^2 := by
    change (↑(max 1 ⌊L^2⌋₊:ℕ):ℝ) ≤ L^2
    rw [Nat.cast_max,Nat.cast_one]
    exact max_le (one_le_pow₀ l1) (Nat.floor_le (sq_nonneg _))
  obtain ⟨diag,d,dp,dh,shifts⟩ := h hf
  refine ⟨d,dp,dh,?_⟩
  intro z
  let c (i j : Fin k) := centralMinor N (minorIndex N d i j)
  have cdiag (i : Fin k) : (c i i).re ≤ -((N:ℝ)/73728) := by
    simpa [c,minorIndex,neg_div] using diag
  have off (i j : Fin k) (ne : i≠j) : ‖c i j‖≤(N:ℝ)/L^3 := by
    have hne : i.val≠j.val := fun h => ne (Fin.ext h)
    have hi := i.isLt
    have hj := j.isLt
    by_cases hij : i.val≤j.val
    · simpa only [c,minorIndex,ite_eq_left hij] using (shifts (j.val-i.val) (by omega) (by omega)).1
    · simpa only [c,minorIndex,ite_eq_right hij] using (shifts (i.val-j.val) (by omega) (by omega)).2
  have err : (k:ℝ)*((N:ℝ)/L^3) ≤ (N:ℝ)/147456 := calc
    _ ≤ L^2*((N:ℝ)/L^3) := mul_le_mul_of_nonneg_right kle (by positivity)
    _ = (N:ℝ)/L := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hL
  exact (mul_le_mul_of_nonneg_right (show (N:ℝ)/147456≤(N:ℝ)/73728-k*((N:ℝ)/L^3) by linarith only [err])
    (sum_nonneg fun i _ => sq_nonneg ‖z i‖)).trans (diagonal_bound c _ _ (by positivity) cdiag off z)

end LiLiuBulkMass
#print axioms LiLiuBulkMass.eventually_minor_form_floor
