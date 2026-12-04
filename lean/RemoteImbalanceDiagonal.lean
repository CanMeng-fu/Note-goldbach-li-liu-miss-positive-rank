import RemoteImbalanceHeightMass
import Mathlib.NumberTheory.Harmonic.Bounds

noncomputable section
open Filter Finset ConditionalGoldbach
open scoped Topology

namespace LiLiuRemoteSelberg

/-- Keeping both reciprocal factors gives vanishing diagonal energy for the
imbalance coefficients, uniformly over all heights, bounded windows and grid dimensions. -/
theorem eventually_imbalance_diagonal {D h a : ℝ} (hD : 1 ≤ D) (hh : 0 < h) (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      let X := Real.exp (D*L)
      let M := ⌊X⌋₊
      let A := ⌊Real.exp ((1-h)*L)⌋₊
      let S := shortShiftPrimes N A ×ˢ Icc 1 (M+1)
      ∀ r : ℕ, (r : ℝ) ≤ 2*L^2 → ∀ σ : ℝ, 0 ≤ σ →
        ∀ (t : Fin r → ℝ) (z : EuclideanSpace ℂ (Fin r)) (W : ℕ → ℕ → ℝ),
        (∀ p q, |W p q| ≤ 1) →
        (∑ e ∈ S, ‖imbalanceHeightCoeff N X σ t z W e.1 e.2‖^2) ≤ a*‖z‖^4 := by
  let C := 16*(D+3)^6
  have hC : 0 < C := by dsimp [C]; positivity
  have ht : Tendsto (fun u : ℝ => u^14*Real.exp (-u)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast,neg_one_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (14 : ℕ) 1 zero_lt_one
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_reflected_shift_scale hD hh 1,
    (ht.comp hl).eventually_le_const (div_pos ha hC)] with N hscale hsmall
  intro L X M A S r hr σ hσ t z W hW
  obtain ⟨hN,hL1,_,hAM,_,hlogs⟩ := hscale
  change A ≤ M at hAM
  let B := (D+3)*L
  let Z := (r:ℝ)*‖z‖*B
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hNr : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hB : 0 ≤ B := mul_nonneg (by linarith) hL.le
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hX : 1 < X := Real.one_lt_exp_iff.mpr (mul_pos (zero_lt_one.trans_le hD) hL)
  have he : Real.exp (-L) = (N:ℝ)⁻¹ := by rw [Real.exp_neg,Real.exp_log hNr]
  have hpn {p : ℕ} (hp : p ∈ shortShiftPrimes N A) : p ∈ Icc 1 A := (mem_filter.mp hp).1
  have hco (e : ℕ × ℕ) (he : e ∈ S) :
      ‖imbalanceHeightCoeff N X σ t z W e.1 e.2‖^2 ≤
        (Z^4/(N:ℝ))*(e.1:ℝ)⁻¹*(e.2:ℝ)⁻¹ := by
    obtain ⟨p,j⟩ := e
    obtain ⟨hp,hj⟩ := mem_product.mp he
    obtain ⟨hpB,hjB,_,_⟩ := hlogs p (hpn hp) j hj
    have hfl : |primeFlag (j*N+p)-primeFlag (j*N-p)| ≤ 1 := by
      unfold primeFlag
      split_ifs <;> norm_num
    have hwf : |W p (j*N+p) * (primeFlag (j*N+p)-primeFlag (j*N-p))| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hW ..)).trans hfl
    have H : ‖imbalanceHeightCoeff N X σ t z W p j‖ ≤ (Z/Real.sqrt p)*(Z/Real.sqrt (j*N:ℕ)) := by
      unfold imbalanceHeightCoeff
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_conj]
      exact mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _) hwf).trans (short_row_norm hX hσ t z hpB))
        (smoothPrimeRow_norm_le hX hσ t z hjB) (norm_nonneg _) (div_nonneg hZ (Real.sqrt_nonneg _))
    apply (pow_le_pow_left₀ (norm_nonneg _) H 2).trans_eq
    rw [mul_pow,div_pow,div_pow,Real.sq_sqrt (Nat.cast_nonneg p),Real.sq_sqrt (Nat.cast_nonneg (j*N))]
    simp only [Nat.cast_mul,div_eq_mul_inv,mul_inv_rev]
    ring
  have hM : (M:ℝ) ≤ X := Nat.floor_le (Real.exp_pos _).le
  have hjlog : Real.log (M+1:ℕ) ≤ Real.log 2 + D*L := by
    have hMX : ((M+1:ℕ):ℝ) ≤ 2*X := by push_cast; linarith only [hM,hX]
    have hlog := Real.log_le_log (by positivity) hMX
    simpa only [X,Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (Real.exp_pos _).ne',Real.log_exp] using hlog
  have hjharm : (∑ j ∈ Icc 1 (M+1), (j:ℝ)⁻¹) ≤ B := by
    have hsum : (∑ j ∈ Icc 1 (M+1), (j:ℝ)⁻¹) ≤ 1+Real.log (M+1:ℕ) := by
      simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using
        harmonic_le_one_add_log (M+1)
    apply hsum.trans
    dsimp only [B]
    linarith only [hjlog,hL1,Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ))]
  have hpharm : (∑ p ∈ shortShiftPrimes N A, (p:ℝ)⁻¹) ≤ B := by
    apply le_trans _ hjharm
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      obtain ⟨h₁,h₂⟩ := mem_Icc.mp (hpn hp)
      exact mem_Icc.mpr ⟨h₁,by omega⟩
    · intros; positivity
  have hsum : (∑ e ∈ S, ‖imbalanceHeightCoeff N X σ t z W e.1 e.2‖^2) ≤ (Z^4/(N:ℝ))*B^2 := by
    apply (sum_le_sum hco).trans
    calc
      _ = (Z^4/(N:ℝ))*(∑ p ∈ shortShiftPrimes N A, (p:ℝ)⁻¹)*(∑ j ∈ Icc 1 (M+1), (j:ℝ)⁻¹) := by
        simp only [S,sum_product,mul_sum,sum_mul]
        exact sum_comm
      _ ≤ _ := by rw [sq B,←mul_assoc]; gcongr
  change L^14*Real.exp (-L) ≤ a/C at hsmall
  calc
    _ ≤ _ := hsum
    _ = (r:ℝ)^4*B^6*Real.exp (-L)*‖z‖^4 := by rw [he]; dsimp only [Z]; ring
    _ ≤ (2*L^2)^4*B^6*Real.exp (-L)*‖z‖^4 := by gcongr
    _ = (L^14*Real.exp (-L)*C)*‖z‖^4 := by dsimp only [B,C]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((le_div_iff₀ hC).mp hsmall) (by positivity)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_imbalance_diagonal
