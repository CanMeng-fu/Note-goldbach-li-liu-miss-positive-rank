import RemoteHarmonicEuler
import RemoteCoarseModel
import DilatedResidueRank

noncomputable section
open Finset MeasureTheory ConditionalGoldbach GoldbachSpectral435
open GoldbachSpectral435.FiniteDiscrepancy LiLiuResidueSquares
namespace LiLiuRemoteModel

/-- For smooth shell tests the missing endpoint in the positive-step lattice
contributes a negative term proportional to log(Y+1) times the mass. -/
theorem model_log_rebate {N d Y : ℕ} (hn : 0<N) (he : Even N) (hd : 0<d)
    (hY : 0<Y) (hYd : Y≤2*d) {f : ℝ→ℝ} (hf : FiniteModelWeight f) :
    let A := ∫ u : ℝ,f u^2
    let E := ∫ u : ℝ,deriv f u^2
    (continuousModel N d f).re+C2*Real.log ((Y:ℝ)+1)*A ≤
      singularSeries N*(4*(Y:ℝ)*(E/d)+16/(Y:ℝ)*(6*(d:ℝ)*A)) := by
  intro A E
  have hA : 0≤A := integral_nonneg fun _ => sq_nonneg _
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (logarithmic_coefficient_floor hn he Y) hA)).trans
    (model_two_scale_centered hn hd hY hYd hf)

/-- If the derivative energy is at most B² times the mass and d ≥ B, the
short and long lattice errors together cost at most 196 σ(N)B times the mass. -/
theorem band_model_upper {N d B : ℕ} (hn : 0<N) (he : Even N) (hB : 0<B) (hBd : B≤d)
    {f : ℝ→ℝ} (hf : FiniteModelWeight f)
    (hband : (∫ u : ℝ,deriv f u^2)≤(B:ℝ)^2*(∫ u : ℝ,f u^2)) :
    (continuousModel N d f).re≤(196*singularSeries N*B-C2*Real.log (((d/B:ℕ):ℝ)+1))*
      (∫ u : ℝ,f u^2) := by
  let Y := d/B
  let A := ∫ u : ℝ,f u^2
  let E := ∫ u : ℝ,deriv f u^2
  have hA : 0≤A := integral_nonneg fun _ => sq_nonneg _
  have hd := hB.trans_le hBd
  have hy : 0<Y := Nat.div_pos hBd hB
  have hy' : (0:ℝ)<Y := Nat.cast_pos.mpr hy
  have hd' : (0:ℝ)<d := Nat.cast_pos.mpr hd
  have hB' : (0:ℝ)<B := Nat.cast_pos.mpr hB
  have h := model_log_rebate hn he hd hy ((Nat.div_le_self d B).trans (by omega)) hf
  have hs : (Y:ℝ)*(E/d)≤(B:ℝ)*A := by
    rw [←mul_div_assoc,div_le_iff₀ hd']
    have hsmall : (Y:ℝ)*B≤d := by exact_mod_cast Nat.div_mul_le_self d B
    change E≤(B:ℝ)^2*A at hband
    nlinarith only [mul_le_mul_of_nonneg_left hband hy'.le,mul_le_mul_of_nonneg_right hsmall (mul_nonneg hB'.le hA)]
  have hlarge : (d:ℝ)≤2*((Y:ℝ)*B) := by
    have hlt : (d:ℝ)<(Y:ℝ)*B+B := by exact_mod_cast Nat.lt_div_mul_add (a:=d) hB
    have h1 : (1:ℝ)≤Y := by exact_mod_cast hy
    nlinarith only [hlt,mul_le_mul_of_nonneg_right h1 hB'.le]
  have hz : (d:ℝ)*A/Y≤2*((B:ℝ)*A) := by
    apply (div_le_iff₀ hy').mpr
    nlinarith only [mul_le_mul_of_nonneg_right hlarge hA]
  have herr : 4*(Y:ℝ)*(E/d)+16/(Y:ℝ)*(6*(d:ℝ)*A)≤196*((B:ℝ)*A) := by
    calc
      _ = 4*((Y:ℝ)*(E/d))+96*((d:ℝ)*A/Y) := by ring
      _ ≤ 4*((B:ℝ)*A)+96*(2*((B:ℝ)*A)) := add_le_add
        (mul_le_mul_of_nonneg_left hs (by norm_num)) (mul_le_mul_of_nonneg_left hz (by norm_num))
      _ = _ := by ring
  change (continuousModel N d f).re+C2*Real.log ((Y:ℝ)+1)*A≤_ at h
  change (continuousModel N d f).re≤(196*singularSeries N*B-C2*Real.log ((Y:ℝ)+1))*A
  nlinarith only [h,mul_le_mul_of_nonneg_left herr (singularSeries_pos N).le]

/-- Compare the odd residue energy of an actual test to its exact sampled
diagonal, its Hardy norm and the discounted continuous-model price. -/
theorem band_excess_of_odd_gap {N d B : ℕ} [NeZero N] (he : Even N) (hB : 0<B) (hBd : B≤d)
    {f : ℝ→ℝ} (hf : FiniteModelWeight f) (t : ℝ)
    (hband : (∫ u : ℝ,deriv f u^2)≤(B:ℝ)^2*(∫ u : ℝ,f u^2)) :
    let M := d*N
    let U := residueSample N M f
    let D := ∑ n∈(range M).filter (fun n => n.Coprime N),(sampleValue M n f)^2
    t*normFunctional M f (alpha N)+D+(196*singularSeries N*B-C2*Real.log (((d/B:ℕ):ℝ)+1))*
      (∫ u : ℝ,f u^2)<(1/2:ℝ)*∑ a : ZMod N,(U a-U (-a))^2 →
      0<LiLiuDilationBridge.residueExcess N d t f := by
  intro M U D h
  have hm := band_model_upper (NeZero.pos N) he hB hBd hf hband
  change 0 < ((1/2:ℝ)*∑ a : ZMod N,(U a-U (-a))^2)-(t*normFunctional M f (alpha N)+(continuousModel N d f).re+D)
  linarith only [h,hm]

end LiLiuRemoteModel
#print axioms LiLiuRemoteModel.model_log_rebate
#print axioms LiLiuRemoteModel.band_model_upper
#print axioms LiLiuRemoteModel.band_excess_of_odd_gap
