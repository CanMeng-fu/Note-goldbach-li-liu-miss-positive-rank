import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

noncomputable section
open Filter
open scoped Topology

namespace LiLiuRemoteSelberg

/-- The bound holds simultaneously for all shift counts through the prescribed
power of the logarithm. -/
theorem eventually_low_sieve_scale (a η B : ℝ) (ha : 0 < a) (ha2 : a < 2)
    (hη : 0 < η) (hB : 0 < B) :
    ∀ᶠ N : ℕ in atTop,
      let L := Real.log (N:ℝ)
      let T := (N:ℝ) / L^2
      let Hmax := ⌊L^a⌋₊
      0 < L ∧ 1 ≤ T ∧ 1 ≤ Hmax ∧ 4*Hmax ≤ N ∧
      ∀ H : ℕ, 1 ≤ H → H ≤ Hmax →
        B * (((H:ℝ)+1) * Real.log ((H:ℝ)*N) * Real.sqrt (T/N) +
          ((H:ℝ)+1) * (1+Real.log ((H:ℝ)*N))^2 / Real.sqrt T +
          L^((2-a)/4) * ((H:ℝ) + Real.sqrt ((N:ℝ)/T)*Real.sqrt (H:ℝ))) ≤ η*L^2 := by
  let δ := (2-a)/4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hχ : 0 < 2-δ := by dsimp [δ]; linarith
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hpow := ((isLittleO_log_rpow_rpow_atTop 5 (by norm_num : (0:ℝ)<1/2)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).bound (by norm_num : (0:ℝ)<1/36)
  filter_upwards [eventually_ge_atTop 1, hlog.eventually_ge_atTop 1, hpow,
    ((tendsto_rpow_atTop hδ).comp hlog).eventually_ge_atTop (7*B/η)]
    with N hN hL1 hpow hscale
  let L := Real.log (N:ℝ)
  let T := (N:ℝ)/L^2
  let Hmax := ⌊L^a⌋₊
  change 1 ≤ L at hL1
  change 7*B/η ≤ L^δ at hscale
  change ‖L^(5:ℝ)‖ ≤ 1/36*‖(N:ℝ)^(1/2:ℝ)‖ at hpow
  have hL : 0 < L := by linarith
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hNp : 0 < (N:ℝ) := by linarith
  rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    show L^(5:ℝ) = L^5 by norm_cast, Real.norm_of_nonneg (by positivity)] at hpow
  have hsN : Real.sqrt (N:ℝ) ≤ N := Real.sqrt_le_self_iff.mpr (.inr hNR)
  have h25 : L^2 ≤ L^5 := pow_le_pow_right₀ hL1 (by decide)
  have hsize : 4*L^2 ≤ (N:ℝ) := by linarith
  have hHreal : (Hmax:ℝ) ≤ L^a := Nat.floor_le (Real.rpow_nonneg hL.le _)
  have haone : 1 ≤ L^a := Real.one_le_rpow hL1 ha.le
  have ha2' : L^a ≤ L^2 := by
    convert Real.rpow_le_rpow_of_exponent_le hL1 ha2.le using 1
    norm_cast
  have hHmax : 4*Hmax ≤ N := by
    exact_mod_cast (show (4:ℝ)*Hmax ≤ N by linarith)
  refine ⟨hL,(one_le_div₀ (by positivity)).mpr (by linarith [sq_nonneg L]),
    (Nat.le_floor_iff (by positivity)).mpr (by simpa using haone), hHmax, ?_⟩
  intro H hH hHH
  change H ≤ Hmax at hHH
  change B*(_ + _ + L^δ*((H:ℝ)+Real.sqrt ((N:ℝ)/T)*Real.sqrt (H:ℝ))) ≤ η*L^2
  have hHp : 0 < (H:ℝ) := by exact_mod_cast hH
  have hHN : (H:ℝ) ≤ N := by exact_mod_cast (show H ≤ N by omega)
  have hHa : (H:ℝ) ≤ L^a := (by exact_mod_cast hHH : (H:ℝ) ≤ Hmax).trans hHreal
  have hHsum : (H:ℝ)+1 ≤ 2*L^a := by linarith
  have hlogHN : Real.log ((H:ℝ)*N) ≤ 2*L := by
    rw [Real.log_mul hHp.ne' hNp.ne']
    change Real.log H + L ≤ 2*L
    linarith [Real.log_le_log hHp hHN]
  have hlog0 : 0 ≤ Real.log ((H:ℝ)*N) := Real.log_nonneg (one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hH) hNR)
  have hsTN : Real.sqrt (T/(N:ℝ)) = 1/L := by
    apply (Real.sqrt_eq_iff_eq_sq (by dsimp [T]; positivity) (by positivity)).mpr
    dsimp [T]; field_simp
  have hsNT : Real.sqrt ((N:ℝ)/T) = L := by
    apply (Real.sqrt_eq_iff_eq_sq (by dsimp [T]; positivity) hL.le).mpr
    dsimp [T]; field_simp
  have hsT : Real.sqrt T = Real.sqrt (N:ℝ)/L := by
    dsimp [T]
    rw [Real.sqrt_div hNp.le, Real.sqrt_sq hL.le]
  have h1 : ((H:ℝ)+1) * Real.log ((H:ℝ)*N) * Real.sqrt (T/N) ≤ 4*L^a := by
    rw [hsTN]
    calc
      _ ≤ (2*L^a)*(2*L)*(1/L) := by gcongr
      _ = _ := by field_simp; ring
  have h2 : ((H:ℝ)+1) * (1+Real.log ((H:ℝ)*N))^2 / Real.sqrt T ≤ 1 := by
    rw [hsT, div_le_one (by positivity)]
    apply (le_div_iff₀ hL).mpr
    calc
      _ ≤ (2*L^2)*(3*L)^2*L := by
        gcongr
        · linarith
        · linarith
      _ = 18*L^5 := by ring
      _ ≤ _ := by linarith [Real.sqrt_nonneg (N:ℝ)]
  have hHsqrt : Real.sqrt (H:ℝ) ≤ L^(a/2) := by
    calc
      _ ≤ Real.sqrt (L^a) := Real.sqrt_le_sqrt hHa
      _ = _ := by rw [Real.sqrt_eq_rpow,← Real.rpow_mul hL.le]; congr 1; ring
  have h3 : L^δ*((H:ℝ)+Real.sqrt ((N:ℝ)/T)*Real.sqrt (H:ℝ)) ≤ 2*L^(2-δ) := by
    rw [hsNT]
    calc
      _ ≤ L^δ*(L^a+L*L^(a/2)) := by gcongr
      _ = L^(δ+a)+L^(δ+1+a/2) := by
        rw [mul_add, Real.rpow_add hL,Real.rpow_add hL (δ+1),Real.rpow_add hL δ 1,Real.rpow_one]
        ring
      _ ≤ L^(2-δ)+L^(2-δ) := by
        apply add_le_add <;> apply Real.rpow_le_rpow_of_exponent_le hL1 <;> dsimp [δ] <;> linarith
      _ = _ := by ring
  have hχa : L^a ≤ L^(2-δ) := Real.rpow_le_rpow_of_exponent_le hL1 (by dsimp [δ]; linarith)
  have hχ1 : 1 ≤ L^(2-δ) := Real.one_le_rpow hL1 hχ.le
  calc
    _ ≤ B*(7*L^(2-δ)) := mul_le_mul_of_nonneg_left (by linarith only [h1,h2,h3,hχa,hχ1]) hB.le
    _ = (7*B)*L^(2-δ) := by ring
    _ ≤ (η*L^δ)*L^(2-δ) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hL.le _)
      linarith [(div_le_iff₀ hη).mp hscale]
    _ = η*L^2 := by
      rw [mul_assoc, ← Real.rpow_add hL,show δ+(2-δ)=2 by ring]
      norm_cast

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_low_sieve_scale
