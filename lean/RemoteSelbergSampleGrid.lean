import RemoteSelbergSample
import RemoteSelbergCoefficient

noncomputable section
open ConditionalGoldbach Filter LiLiuRemoteReflection
open scoped Topology

namespace LiLiuRemoteSelberg

/-- A short polynomial of length only N/2 gives exponentially small normalized
column error as the fixed line parameter c increases. Heights grow up to K log N. -/
theorem eventually_shortSample_error :
    ∃ C : ℝ, 0 < C ∧ ∀ c : ℝ, 12 ≤ c → ∀ K : ℝ, 0 ≤ K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → GRH N → ∀ t : ℝ, |t| ≤ K*Real.log N →
        let s := line (c/Real.log N) t
        ‖oddSample (fun χ : Character N => logDerivative χ s) - oddSample (shortSample N s)‖ ≤
          (C*Real.exp (-c/3)/c+ε)*Real.log N := by
  obtain ⟨B,hB,hbound⟩ := shortSample_error
  refine ⟨12*(1+2*B),by positivity,?_⟩
  intro c hc K hK ε hε
  have hcpos : 0 < c := by linarith
  have htend := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (8:ℕ), htend.eventually_ge_atTop c,
    htend.eventually_ge_atTop (64/ε), eventually_height_log_le hK,
    eulerSize_sublog (ε/40) (by positivity)] with N hn hL hLarge hheight hEuler
  intro inst he hg t ht s
  let L := Real.log (N:ℝ)
  let a := perronZeroCoefficient ((N:ℝ)/2) (c/L)
  have hl : 0 < L := hcpos.trans_le hL
  have hσ : 0 < c/L := div_pos hcpos hl
  have hNr : (8:ℝ) ≤ N := by exact_mod_cast hn
  have ha0 : 0 ≤ a := perronZeroCoefficient_nonneg
    (by linarith only [hNr] : 1 < (N:ℝ)/2) hσ
  have hfact : a ≤ 6*Real.exp (-c/3)/c := perronZeroCoefficient_half_le hcpos hn
  have ha : a ≤ 1/2 := by
    apply hfact.trans
    apply (div_le_iff₀ hcpos).mpr
    have hx : Real.exp (-c/3) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have h := hbound he (by omega : 4 ≤ N) hg hσ ((div_le_one hl).mpr hL) t (by linarith : a < 1)
  apply h.trans
  have hs : 4/(c/L) ≤ L := by
    rw [div_div_eq_mul_div, div_le_iff₀ hcpos]
    nlinarith only [mul_nonneg (by linarith : 0 ≤ c-4) hl.le]
  have hhead : 4/(c/L)+B*Real.log ((N:ℝ)*(|t|+2)) ≤ (1+2*B)*L := by
    linarith only [hs, mul_le_mul_of_nonneg_left (hheight t ht) hB.le]
  have h16 : 64 ≤ L*ε := (div_le_iff₀ hε).mp hLarge
  have htail : 16+10*eulerSize N ≤ ε*L/2 := by linarith only [h16, hEuler]
  have hprod := mul_le_mul_of_nonneg_left hhead ha0
  have hfact' := mul_le_mul_of_nonneg_right hfact (by positivity : 0 ≤ (1+2*B)*L)
  change (a*(4/(c/L)+B*Real.log ((N:ℝ)*(|t|+2)))+(16+10*eulerSize N))/(1-a) ≤ _
  let bound := (12*(1+2*B)*Real.exp (-c/3)/c+ε)*L
  have hpos : 0 ≤ bound := by dsimp [bound]; positivity
  change _ ≤ bound
  apply (div_le_iff₀ (by linarith : 0 < 1-a)).mpr
  calc
    _ ≤ (6*Real.exp (-c/3)/c)*((1+2*B)*L) + ε*L/2 := add_le_add (hprod.trans hfact') htail
    _ = bound*(1/2) := by dsimp [bound]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hpos

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_shortSample_error
