import BulkOddTranslate

noncomputable section
open Filter Finset GoldbachMajorArc BulkCircle
namespace LiLiuBulkMass

theorem coefficient_add_multiple {q t : ℕ} (N : ℕ) (hq : 0<q) (ht : q∣t) :
    coefficient q (N+t) = coefficient q N := by
  obtain ⟨b,rfl⟩ := ht
  have hq' : (q:ℝ)≠0 := by exact_mod_cast hq.ne'
  have integer (m : ℕ) : phase (m:ℝ) = 1 := by
    unfold phase
    convert Complex.exp_nat_mul_two_pi_mul_I m using 2
    push_cast
    ring
  have period : ram q (N+q*b) = ram q N := by
    unfold ram
    apply sum_congr rfl
    intro a _
    have harg : ((N+q*b:ℕ):ℝ)*a/q = (N:ℝ)*a/q+((b*a:ℕ):ℝ) := by
      push_cast
      field_simp
    rw [harg,BulkCircle.phase_add,integer,mul_one]
  simp only [coefficient,period]

/-- Both genuine prime-pair gains persist after freezing the Ramanujan coefficients
for every denominator up to Y. The cutoff is allowed to vary with N. -/
theorem eventually_matching_coefficients :
    ∀ᶠ N : ℕ in atTop, frozenSmall N →
      let x := 9*N/10
      let H := ⌊(N:ℝ)/(Real.log N)^12⌋₊
      let k := max 1 ⌊(Real.log N)^2⌋₊
      ∀ Y : ℕ, (Y.factorial:ℝ)≤(Real.log N)^4 →
      ∃ d : ℕ, 0<d ∧ Y.factorial∣d ∧ k*d≤H ∧ ∀ j : ℕ, 0<j → j≤k →
        let t := 2*(j*d)
        (rep x N+(N:ℝ)/147456 < rep x (N+t) ∧ rep x N+(N:ℝ)/147456 < rep x (N-t)) ∧
        ∀ q : ℕ, 0<q → q≤Y → coefficient q (N+t)=coefficient q N ∧
          coefficient q (N-t)=coefficient q N := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_multiple_band_progression,eventually_ge_atTop (100:ℕ),
    hl.eventually_ge_atTop 2] with N h hn hL
  intro hf x H k Y hY
  obtain ⟨d,dp,hd,cap,good⟩ := h hf Y.factorial Y.factorial_pos hY
  refine ⟨d,dp,hd,cap,?_⟩
  intro j jp jk t
  refine ⟨good j jp jk,?_⟩
  intro q qp qY
  have qd := (Nat.dvd_factorial qp qY).trans hd
  have qt : q∣t := (qd.trans (dvd_mul_left d j)).trans (dvd_mul_left (j*d) 2)
  have capj := (Nat.mul_le_mul_right d jk).trans cap
  have hw := width_bound hn hL
  change 100*H ≤ N at hw
  have tn : t≤N := by dsimp [t]; omega
  refine ⟨coefficient_add_multiple N qp qt,?_⟩
  simpa only [Nat.sub_add_cancel tn] using (coefficient_add_multiple (N-t) qp qt).symm

end LiLiuBulkMass
#print axioms LiLiuBulkMass.coefficient_add_multiple
#print axioms LiLiuBulkMass.eventually_matching_coefficients
