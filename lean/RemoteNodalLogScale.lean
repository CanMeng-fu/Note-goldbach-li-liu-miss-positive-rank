import RemoteModulusPrefix
import RemoteCoarseModel
import Mathlib.NumberTheory.Harmonic.Bounds

noncomputable section
open Finset MeasureTheory ConditionalGoldbach
namespace LiLiuRemoteModel

/-- Partial summation from the uniform first moment, valid for every
modulus and every cutoff. -/
theorem divisorMass_log_upper (N Y : ℕ) : divisorMass N Y ≤ 4*(1+Real.log Y) := by
  let W (y : ℕ) := ∑ q∈Icc 1 y,(q:ℝ)*coefficient N q
  have aux (y : ℕ) : divisorMass N y-W y/((y:ℝ)+1) ≤ 4*((harmonic (y+1):ℚ):ℝ)-4 := by
    induction y with
    | zero => simp [W,divisorMass]
    | succ y ih =>
      have hW := coefficient_prefix N (y+1)
      change W (y+1)≤4*((y+1:ℕ):ℝ) at hW
      push_cast at hW
      have hW' : W (y+1)=W y+((y:ℝ)+1)*coefficient N (y+1) := by
        simp only [W,sum_Icc_succ_top (by omega : 1≤y+1),Nat.cast_succ]
      have hD : divisorMass N (y+1)=divisorMass N y+coefficient N (y+1) := by
        unfold divisorMass
        rw [sum_Icc_succ_top (by omega)]
      have hp : 0<(y:ℝ)+1 := by positivity
      have hp' : 0<(y:ℝ)+1+1 := by positivity
      have id : (divisorMass N (y+1)-W (y+1)/((y:ℝ)+1+1)) -
          (divisorMass N y-W y/((y:ℝ)+1))=W (y+1)/(((y:ℝ)+1)*((y:ℝ)+1+1)) := by
        rw [hD,hW']
        field_simp
        ring
      have hstep : W (y+1)/(((y:ℝ)+1)*((y:ℝ)+1+1)) ≤ 4/((y:ℝ)+1+1) := by
        rw [←div_div,div_le_div_iff_of_pos_right hp',div_le_iff₀ hp]
        exact hW
      rw [Nat.cast_succ,harmonic_succ (y+1)]
      push_cast
      have hdiff := id.trans_le hstep
      rw [div_eq_mul_inv (4:ℝ)] at hdiff
      linarith only [ih,hdiff]
  have hy := aux Y
  have hw := coefficient_prefix N Y
  change W Y≤4*(Y:ℝ) at hw
  have hp : 0<(Y:ℝ)+1 := by positivity
  have hz := div_le_div_of_nonneg_right hw hp.le
  rw [harmonic_succ] at hy
  push_cast at hy
  have hid : 4*((Y:ℝ)+1)⁻¹+4*(Y:ℝ)/((Y:ℝ)+1)=4 := by field_simp; ring
  linarith only [hy,hz,hid,harmonic_le_one_add_log Y]

theorem nodal_credit_upper {N d J : ℕ} (hJ : 0<J) {f : ℝ→ℝ} (hf : FiniteModelWeight f)
    (hz : ∀ j<J,f ((j:ℝ)/J)=0) :
    singularSeries N*divisorMass N (d/J)*(∫ u : ℝ,f u^2) ≤
      singularSeries N*(4*(1+Real.log ((d/J:ℕ):ℝ)))*((∫ u in (0:ℝ)..1,deriv f u^2)/(J:ℝ)^2) := by
  have hA := (LiLiuRemotePulseCost.midpoints_and_mass hJ (hf.smooth.of_le (by decide)) hz).2
  rw [(unit_energies hf).1] at hA
  have ha : 0≤∫ u : ℝ,f u^2 := integral_nonneg fun _ => sq_nonneg _
  have hh : 0≤4*(1+Real.log ((d/J:ℕ):ℝ)) :=
    mul_nonneg (by norm_num) (add_nonneg zero_le_one (Real.log_natCast_nonneg _))
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (divisorMass_log_upper N (d/J)) hA ha hh) (singularSeries_pos N).le

/-- For polynomial dilations and mesh size at least the frozen k, the
actual deduction is a vanishing fraction of the old coarse energy cost. -/
theorem eventually_nodal_credit_small (D : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ {J d : ℕ},0<J → J≤d → d≤N^D →
      max 1 ⌊(Real.log N)^2⌋₊≤J → ∀ {f : ℝ→ℝ},FiniteModelWeight f →
      (∀ j<J,f ((j:ℝ)/J)=0) →
      singularSeries N*divisorMass N (d/J)*(∫ u : ℝ,f u^2) ≤
        ε*(singularSeries N/(J:ℝ))*(∫ u in (0:ℝ)..1,deriv f u^2) := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop (8*((D:ℝ)+1)/ε),ht.eventually_ge_atTop 2,
    Filter.eventually_ge_atTop (2:ℕ)] with N hL h2 hN
  intro J d hj hjd hd hk f hf hz
  let L := Real.log (N:ℝ)
  change 8*((D:ℝ)+1)/ε≤L at hL
  change 2≤L at h2
  have hh := Nat.lt_floor_add_one (L^2)
  have hk' : (⌊L^2⌋₊:ℝ)≤J := by exact_mod_cast (le_max_right 1 ⌊L^2⌋₊).trans hk
  have hl2 : L^2≤2*(J:ℝ) := by linarith only [hh,hk',(show (1:ℝ)≤J by exact_mod_cast hj)]
  have hsize : 4*(1+(D:ℝ)*L) ≤ ε*J := by
    have hs := (div_le_iff₀ hε).mp hL
    nlinarith only [mul_le_mul_of_nonneg_right hs (show 0≤L by linarith only [h2]),
      mul_le_mul_of_nonneg_left hl2 hε.le,h2]
  have hpos : 0<d/J := Nat.div_pos hjd hj
  have hlog : Real.log ((d/J:ℕ):ℝ)≤(D:ℝ)*L := by
    have h := Real.log_le_log (Nat.cast_pos.mpr hpos : (0:ℝ)<(d/J:ℕ))
      (show ((d/J:ℕ):ℝ)≤(N:ℝ)^D by exact_mod_cast (Nat.div_le_self d J).trans hd)
    rwa [Real.log_pow] at h
  have hp : (0:ℝ)<J := Nat.cast_pos.mpr hj
  have he : 0≤∫ u in (0:ℝ)..1,deriv f u^2 := intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
  have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (show 4*(1+Real.log ((d/J:ℕ):ℝ))≤ε*(J:ℝ) by linarith only [hsize,hlog])
    (div_nonneg he (sq_nonneg (J:ℝ)))) (singularSeries_pos N).le
  apply (nodal_credit_upper hj hf hz).trans
  apply le_trans _ (le_of_eq (show singularSeries N*(ε*J*((∫ u in (0:ℝ)..1,deriv f u^2)/(J:ℝ)^2))=
      ε*(singularSeries N/(J:ℝ))*(∫ u in (0:ℝ)..1,deriv f u^2) by field_simp))
  simpa only [mul_assoc] using h

end LiLiuRemoteModel
#print axioms LiLiuRemoteModel.divisorMass_log_upper
#print axioms LiLiuRemoteModel.nodal_credit_upper
#print axioms LiLiuRemoteModel.eventually_nodal_credit_small
