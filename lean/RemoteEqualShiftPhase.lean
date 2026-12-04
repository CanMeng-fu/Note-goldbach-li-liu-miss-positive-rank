import RemoteLowSelbergCoeff
import RemoteLowPairMass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

noncomputable section
open Finset ConditionalGoldbach
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

/-- The real amplitude left after removing the oscillation on a vertical line. -/
def equalShiftAmplitude (X σ : ℝ) (n : ℕ) : ℝ :=
  lowAmplitude n * smoothedPerronWeight X n * Real.exp (-σ * Real.log n)

private def wave (x : ℝ) : ℂ := Complex.exp (Complex.I * (x : ℂ))

theorem equal_shift_amplitude_bounds {X σ : ℝ} (hX : 1 < X) (hσ : 0 ≤ σ) (n : ℕ) :
    0 ≤ equalShiftAmplitude X σ n ∧ equalShiftAmplitude X σ n ≤ lowAmplitude n := by
  have hw := smoothedPerronWeight_nonneg_le_one hX n
  have hd : Real.exp (-σ * Real.log n) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ) (Real.log_natCast_nonneg n))
  have h := mul_nonneg (lowAmplitude_nonneg n) hw.1
  exact ⟨mul_nonneg h (Real.exp_pos _).le,
    (mul_le_of_le_one_right h hd).trans (mul_le_of_le_one_right (lowAmplitude_nonneg n) hw.2)⟩

theorem longResidueCoeff_equal_shift {r : ℕ} (X σ : ℝ) (t : Fin r → ℝ)
    (z : EuclideanSpace ℂ (Fin r)) {n : ℕ} (hn : 0 < n) :
    longResidueCoeff X (fun j => line σ (t j)) z n =
      (equalShiftAmplitude X σ n : ℂ) *
        ∑ j, z j * Complex.exp (Complex.I * ((-t j * Real.log n : ℝ) : ℂ)) := by
  rw [longResidueCoeff_eq_phaseSample X _ z hn]
  have hex (j : Fin r) : phaseSample (fun j => line σ (t j)) n j =
      (Real.exp (-σ * Real.log n) : ℂ) * Complex.exp (Complex.I * ((-t j * Real.log n : ℝ) : ℂ)) := by
    rw [phaseSample,Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn.ne'),Complex.ofReal_exp,
      ← Complex.exp_add,← Complex.natCast_log]
    simp only [line, Complex.ofReal_mul, Complex.ofReal_neg]
    congr 1
    ring
  simp only [hex,equalShiftAmplitude,lowAmplitude,Complex.ofReal_mul,mul_sum]
  exact sum_congr rfl fun j _ => by ring

private theorem wave_lipschitz (x y : ℝ) : ‖wave x - wave y‖ ≤ |x-y| := by
  have h : wave x - wave y = wave y * (wave (x-y)-1) := by
    unfold wave
    rw [mul_sub,mul_one,← Complex.exp_add,Complex.ofReal_sub]
    congr 2
    ring
  rw [h,norm_mul,show ‖wave y‖ = 1 by simp [wave,mul_comm Complex.I,Complex.norm_exp_ofReal_mul_I],one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private theorem negative_norm_sub_le_re (u v : ℂ) : -‖u-v‖^2 ≤ (u*conj v).re := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.conj_re,Complex.conj_im]
  nlinarith only [sq_nonneg (u.re-v.re),sq_nonneg (u.im-v.im),
    sq_nonneg u.re,sq_nonneg v.re,sq_nonneg u.im,sq_nonneg v.im]

/-- Nearby columns on the same vertical line can have a negative real
pairing only to second order in the logarithmic gap. -/
theorem equal_shift_pair_re_lower {r : ℕ} {X σ T e : ℝ} (hX : 1<X) (hσ : 0≤σ)
    (t : Fin r → ℝ) (ht : ∀ j, |t j| ≤ T) (z : EuclideanSpace ℂ (Fin r))
    {p q : ℕ} (hp : 0 < p) (hpq : p < q) (hgap : Real.log q - Real.log p ≤ e) :
    -(lowAmplitude p * lowAmplitude q * (r:ℝ) * T^2 * e^2 * ‖z‖^2) ≤
      (longResidueCoeff X (fun j => line σ (t j)) z p *
        conj (longResidueCoeff X (fun j => line σ (t j)) z q)).re := by
  let v (n : ℕ) (j : Fin r) := wave (-t j * Real.log n)
  let u (n : ℕ) := ∑ j, z j * v n j
  let d (j : Fin r) := v p j - v q j
  let B := (r:ℝ) * T^2 * e^2 * ‖z‖^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hlog : Real.log p ≤ Real.log q :=
    Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast hpq.le)
  have hd (j : Fin r) : ‖d j‖ ≤ T*e := by
    apply (wave_lipschitz (-t j * Real.log p) (-t j * Real.log q)).trans
    rw [show -t j * Real.log p - -t j * Real.log q = t j*(Real.log q-Real.log p) by ring,
      abs_mul,abs_of_nonneg (sub_nonneg.mpr hlog)]
    exact mul_le_mul (ht j) hgap (sub_nonneg.mpr hlog) ((abs_nonneg _).trans (ht j))
  have hsq : ∑ j, ‖d j‖^2 ≤ (r:ℝ) * (T*e)^2 := by
    simpa using (sum_le_sum (s := univ) (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hd j) 2))
  have hdiff : u p - u q = ∑ j, z j * d j := by
    simp only [u,d,mul_sub,sum_sub_distrib]
  have hnorm : ‖u p - u q‖^2 ≤ B := by
    rw [hdiff]
    have htri := norm_sum_le univ (fun j : Fin r => z j * d j)
    simp only [norm_mul] at htri
    have hcs := sum_mul_sq_le_sq_mul_sq univ (fun j : Fin r => ‖z j‖) (fun j => ‖d j‖)
    rw [← EuclideanSpace.norm_sq_eq z] at hcs
    calc
      _ ≤ _ := (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs
      _ ≤ ‖z‖^2*((r:ℝ)*(T*e)^2) := mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
      _ = _ := by dsimp [B]; ring
  have hre := (neg_le_neg hnorm).trans (negative_norm_sub_le_re (u p) (u q))
  have hap := equal_shift_amplitude_bounds hX hσ p
  have haq := equal_shift_amplitude_bounds hX hσ q
  let Ap := equalShiftAmplitude X σ p
  let Aq := equalShiftAmplitude X σ q
  have hclip : Ap*Aq ≤ lowAmplitude p*lowAmplitude q :=
    mul_le_mul hap.2 haq.2 haq.1 (lowAmplitude_nonneg _)
  have hpair : (longResidueCoeff X (fun j => line σ (t j)) z p *
      conj (longResidueCoeff X (fun j => line σ (t j)) z q)).re = Ap*Aq*(u p*conj (u q)).re := by
    rw [longResidueCoeff_equal_shift X σ t z hp, longResidueCoeff_equal_shift X σ t z (hp.trans hpq)]
    change ((Ap:ℂ)*u p*conj ((Aq:ℂ)*u q)).re = _
    rw [map_mul,Complex.conj_ofReal,show (Ap:ℂ)*u p*((Aq:ℂ)*conj (u q)) = ((Ap*Aq:ℝ):ℂ)*(u p*conj (u q)) by
      push_cast; ring]
    simp
  rw [hpair]
  calc
    _ = -(lowAmplitude p*lowAmplitude q*B) := by dsimp only [B]; ring
    _ ≤ -(Ap*Aq*B) := neg_le_neg (mul_le_mul_of_nonneg_right hclip hB)
    _ = Ap*Aq*(-B) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hre (mul_nonneg hap.1 haq.1)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.equal_shift_amplitude_bounds
#print axioms LiLiuRemoteSelberg.longResidueCoeff_equal_shift
#print axioms LiLiuRemoteSelberg.equal_shift_pair_re_lower
