import RemoteImbalanceHeightMass

noncomputable section
open Finset Filter ConditionalGoldbach

namespace LiLiuRemoteSelberg

private theorem coefficient_bound {N p j r : ℕ} {X σ B : ℝ} (hX : 1 < X) (hσ : 0 ≤ σ)
    (t : Fin r → ℝ) (z : EuclideanSpace ℂ (Fin r)) (W : ℕ → ℕ → ℝ) (hW : ∀ p q, |W p q| ≤ 1)
    (hB : 0 ≤ B) (hp : Real.log p ≤ B) (hj : Real.log (j*N : ℕ) ≤ B) :
    ‖imbalanceHeightCoeff N X σ t z W p j‖ ≤
      ((r:ℝ)*‖z‖*B)^2 / (Real.sqrt p * Real.sqrt (j*N : ℕ)) := by
  let Z := (r:ℝ)*‖z‖*B
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hfl : |primeFlag (j*N+p)-primeFlag (j*N-p)| ≤ 1 := by
    unfold primeFlag
    split_ifs <;> norm_num
  have hw : |W p (j*N+p)*(primeFlag (j*N+p)-primeFlag (j*N-p))| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hW ..)).trans hfl
  unfold imbalanceHeightCoeff
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_conj]
  calc
    _ ≤ (Z / Real.sqrt p)*(Z / Real.sqrt (j*N : ℕ)) :=
      mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _) hw).trans (short_row_norm hX hσ t z hp))
        (smoothPrimeRow_norm_le hX hσ t z hj) (norm_nonneg _) (div_nonneg hZ (Real.sqrt_nonneg _))
    _ = _ := by rw [div_mul_div_comm,←sq]

/-- Near the ordered slope, the product of two imbalance coefficients is
bounded by a single reciprocal cross-product. -/
theorem eventually_imbalance_product_bound {D h : ℝ} (hD : 1 ≤ D) (hh : 0 < h) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      let X := Real.exp (D*L)
      let M := ⌊X⌋₊
      let A := ⌊Real.exp ((1-h)*L)⌋₊
      let S := shortShiftPrimes N A ×ˢ Icc 1 (M+1)
      ∀ r : ℕ, ∀ σ : ℝ, 0 ≤ σ → ∀ (t : Fin r → ℝ) (z : EuclideanSpace ℂ (Fin r))
        (W : ℕ → ℕ → ℝ), (∀ p q, |W p q| ≤ 1) →
        ∀ i ∈ S, ∀ j ∈ S, i.2*j.1 ≤ 2*(j.2*i.1) →
          ‖imbalanceHeightCoeff N X σ t z W i.1 i.2‖ *
            ‖imbalanceHeightCoeff N X σ t z W j.1 j.2‖ ≤
          2*((r:ℝ)*‖z‖*((D+3)*L))^4 / ((N:ℝ)*i.2*j.1) := by
  filter_upwards [eventually_reflected_shift_scale hD hh 1] with N hscale
  intro L X M A S r σ hσ t z W hW
  rintro ⟨p,j⟩ hi ⟨q,k⟩ hi' hclose
  obtain ⟨hN,hL,_,_,_,hlogs⟩ := hscale
  have hX : 1 < X := Real.one_lt_exp_iff.mpr (mul_pos (zero_lt_one.trans_le hD) (zero_lt_one.trans_le hL))
  obtain ⟨hp,hj⟩ := mem_product.mp hi
  obtain ⟨hq,hk⟩ := mem_product.mp hi'
  obtain ⟨hpB,hjB,_,_⟩ := hlogs p (mem_filter.mp hp).1 j hj
  obtain ⟨hqB,hkB,_,_⟩ := hlogs q (mem_filter.mp hq).1 k hk
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hp).1).1
  have hq' : 0 < (q:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hq).1).1
  have hj' : 0 < (j:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hj).1
  have hk' : 0 < (k:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hk).1
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hB : 0 ≤ (D+3)*L := mul_nonneg (by linarith) (zero_le_one.trans hL)
  let Z := (r:ℝ)*‖z‖*((D+3)*L)
  let b (p j : ℕ) := Real.sqrt p * Real.sqrt (j*N : ℕ)
  have h₁ := coefficient_bound hX hσ t z W hW hB hpB hjB
  have h₂ := coefficient_bound hX hσ t z W hW hB hqB hkB
  change _ ≤ Z^2/b p j at h₁
  change _ ≤ Z^2/b q k at h₂
  have hb (u v : ℕ) (hu : 0 < (u:ℝ)) (hv : 0 < (v:ℝ)) : 0 < b u v := by
    dsimp [b]
    rw [Nat.cast_mul]
    positivity
  have ht : 0 < (N:ℝ)*j*q := by positivity
  have hb' := mul_pos (hb p j hp' hj') (hb q k hq' hk')
  have hden : (N:ℝ)*j*q ≤ 2*(b p j*b q k) := by
    apply (sq_le_sq₀ ht.le (by positivity)).mp
    dsimp only [b]
    rw [mul_pow (2:ℝ),mul_pow (Real.sqrt p * _),mul_pow (Real.sqrt p),mul_pow (Real.sqrt q)]
    simp only [Real.sq_sqrt (Nat.cast_nonneg _)]
    push_cast
    change j*q ≤ 2*(k*p) at hclose
    have hc : (j:ℝ)*q ≤ 4*((k:ℝ)*p) := by
      exact_mod_cast (show j*q ≤ 4*(k*p) by omega)
    have hmul := mul_le_mul_of_nonneg_left hc (show 0 ≤ (N:ℝ)^2*(j:ℝ)*q by positivity)
    linarith only [hmul]
  change _ ≤ 2*Z^4/((N:ℝ)*j*q)
  apply (mul_le_mul h₁ h₂ (norm_nonneg _) (div_nonneg (sq_nonneg Z) (hb p j hp' hj').le)).trans
  rw [div_mul_div_comm, div_le_div_iff₀ hb' ht]
  have hmul := mul_le_mul_of_nonneg_left hden (pow_nonneg (show 0 ≤ Z by dsimp [Z]; positivity) 4)
  linarith only [hmul]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_imbalance_product_bound
