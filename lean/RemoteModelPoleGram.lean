import RemoteCauchyGrid
import RemoteModelFiniteDefect

noncomputable section
open Matrix Complex Finset
open scoped ComplexOrder MatrixOrder ComplexConjugate

namespace LiLiuRemoteSelberg

def poleGram {r : ℕ} (B : Matrix (Fin r) (Fin r) ℂ) (c L : ℝ) (Y : ℕ) :
    Matrix (Fin r) (Fin r) ℂ := fun i j =>
  let w := gridPoint c L i.val + conj (gridPoint c L j.val)
  B i j * (Y:ℂ)^w / w

private theorem gram_rows {r : ℕ} (B : Matrix (Fin r) (Fin r) ℂ) (hB : B.PosSemidef)
    {b : ℝ} (hb : ∀ i, B i i = (b:ℂ)) :
    ∃ C : Matrix (Fin r) (Fin r) ℂ, (∀ i j, B i j = ∑ a, C i a * conj (C j a)) ∧
      ∀ i, (∑ a, ‖C i a‖^2) = b := by
  let C := CFC.sqrt B
  have hpos : C.PosSemidef := (CFC.sqrt_nonneg B).posSemidef
  have he : C*Cᴴ = B := by
    rw [hpos.isHermitian.eq]
    exact (sq C) ▸ CFC.sq_sqrt B hB.nonneg
  have hentry (i j) : B i j = ∑ a, C i a * conj (C j a) := by
    rw [← he, Matrix.mul_apply]
    rfl
  refine ⟨C,hentry, fun i => ?_⟩
  have h := congrArg Complex.re ((hentry i i).symm.trans (hb i))
  simpa only [Complex.re_sum, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re] using h

theorem psd_entry_norm_le_diag {r : ℕ} (B : Matrix (Fin r) (Fin r) ℂ) (hB : B.PosSemidef)
    {b : ℝ} (hb : ∀ i, B i i = (b:ℂ)) (hbp : 0 < b) (i j : Fin r) : ‖B i j‖ ≤ b := by
  obtain ⟨C, hC, hrow⟩ := gram_rows B hB hb
  let v (k : Fin r) : EuclideanSpace ℂ (Fin r) := WithLp.toLp 2 (C k)
  have he : B i j = inner ℂ (v j) (v i) := by
    rw [hC, PiLp.inner_apply]
    exact sum_congr rfl fun a _ => by rfl
  have hn (k) : ‖v k‖ = Real.sqrt b := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hbp.le, EuclideanSpace.norm_sq_eq]
    exact hrow k
  rw [he]
  exact (norm_inner_le_norm _ _).trans_eq (by rw [hn, hn, Real.mul_self_sqrt hbp.le])

theorem poleGram_lower {r : ℕ} (B : Matrix (Fin r) (Fin r) ℂ) (hB : B.PosSemidef)
    {b c L : ℝ} {Y : ℕ} (hb : ∀ i, B i i = (b:ℂ)) (hc : 0<c) (hL : 0<L) (hY : 1≤Y)
    (z : EuclideanSpace ℂ (Fin r)) :
    b*((L/c)*Real.exp (-2))*‖z‖^2 ≤ (∑ i, ∑ j, z i*conj (z j)*poleGram B c L Y i j).re := by
  obtain ⟨C,hC,hrow⟩ := gram_rows B hB hb
  let s (i : Fin r) := gridPoint c L i.val
  let y (i : Fin r) := (Y:ℂ)^(s i)
  let V (a : Fin r) : EuclideanSpace ℂ (Fin r) := WithLp.toLp 2 (fun i => z i*y i*C i a)
  let γ := (L/c)*Real.exp (-2)
  have hγ : 0 ≤ γ := mul_nonneg (div_nonneg hL.le hc.le) (Real.exp_pos _).le
  have hyn : (Y:ℂ) ≠ 0 := by exact_mod_cast (by omega : Y ≠ 0)
  have hpow (i j : Fin r) : (Y:ℂ)^(s i + conj (s j)) = y i*conj (y j) := by
    rw [Complex.cpow_add _ _ hyn]
    simp only [y, Complex.cpow_def_of_ne_zero hyn, ← Complex.exp_conj, map_mul,
      ← Complex.natCast_log, conj_ofReal]
  have hy (i : Fin r) : 1 ≤ ‖y i‖ := by
    change 1 ≤ ‖(Y:ℂ)^(s i)‖
    rw [Complex.norm_natCast_cpow_of_pos (by omega : 0 < Y)]
    apply Real.one_le_rpow (by exact_mod_cast hY)
    simpa [s,gridPoint, ConditionalGoldbach.line] using (div_nonneg hc.le hL.le)
  have hrowBound : b*‖z‖^2 ≤ ∑ a, ‖V a‖^2 := by
    simp only [EuclideanSpace.norm_sq_eq]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply sum_le_sum fun i _ => ?_
    change b * ‖z i‖^2 ≤ ∑ a, ‖z i*y i*C i a‖^2
    simp only [norm_mul, mul_pow, ← mul_sum, hrow]
    have hb0 : 0 ≤ b := (hrow i) ▸ (Finset.sum_nonneg fun a _ => sq_nonneg ‖C i a‖)
    have hy2 : 1 ≤ ‖y i‖^2 := by simpa using pow_le_pow_left₀ zero_le_one (hy i) 2
    nlinarith only [mul_nonneg (mul_nonneg hb0 (sq_nonneg ‖z i‖)) (sub_nonneg.mpr hy2)]
  let Q (a i j : Fin r) := V a i * conj (V a j)/(s i+conj (s j))
  have hentry (i j : Fin r) :
      z i*conj (z j)*poleGram B c L Y i j = ∑ a, Q a i j := by
    change z i*conj (z j)*(B i j*(Y:ℂ)^(s i+conj (s j))/(s i+conj (s j))) = _
    rw [hpow, hC]
    simp only [Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
    apply sum_congr rfl
    intro a _
    change _ = (z i*y i*C i a)*conj (z j*y j*C j a)/(s i+conj (s j))
    simp only [map_mul]
    ring
  have hsum : (∑ i, ∑ j, z i*conj (z j)*poleGram B c L Y i j).re =
      ∑ a, (∑ i, ∑ j, Q a i j).re := by
    simp_rw [hentry]
    simp_rw [Finset.sum_comm (f:=fun j a => Q a _ j)]
    rw [Finset.sum_comm, Complex.re_sum]
  rw [hsum]
  calc
    _ = γ*(b*‖z‖^2) := by dsimp only [γ]; ring
    _ ≤ γ*(∑ a, ‖V a‖^2) := mul_le_mul_of_nonneg_left hrowBound hγ
    _ = ∑ a, γ*‖V a‖^2 := Finset.mul_sum ..
    _ ≤ _ := sum_le_sum fun a _ => cauchy_grid_lower hc hL (V a)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.psd_entry_norm_le_diag
#print axioms LiLiuRemoteSelberg.poleGram_lower
