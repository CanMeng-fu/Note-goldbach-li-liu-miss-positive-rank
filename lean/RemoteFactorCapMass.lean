import RemoteFactorCap
import RemoteSparseVaughanColumns

noncomputable section
open Finset ArithmeticFunction ConditionalGoldbach

namespace LiLiuRemoteSelberg

theorem factor_cap_log {p U b : ℕ} {Y B : ℝ} (hp : 0<p) (hU : 0<U) (hb : 0<b)
    (hcap : b≤factorCap Y U p) (hY : 0≤Y) (hB : Real.log Y≤B) :
    Real.log (U*b:ℕ)≤B := by
  have hc := factor_cap_product hp hU hcap hY
  have hp1 : (1:ℝ)≤p := by exact_mod_cast hp
  exact (Real.log_le_log (Nat.cast_pos.mpr (Nat.mul_pos hU hb))
    ((le_mul_of_one_le_left (Nat.cast_nonneg _) hp1).trans hc)).trans hB

theorem factor_cap_column_sum {p U : ℕ} {Y B : ℝ} (hp : 0<p) (hU : 0<U)
    (hY : 0≤Y) (hB : 0≤B) (hlog : Real.log Y≤B) (V : ℕ) :
    (∑ b∈Ioc V (factorCap Y U p),vonMangoldt b/(Real.sqrt p*Real.sqrt U*Real.sqrt b))≤
       (2*B*Real.sqrt Y/(U:ℝ))*(p:ℝ)⁻¹ := by
  let E := Ioc V (factorCap Y U p)
  let s := Real.sqrt p*Real.sqrt U
  have hs : 0<s := mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp)) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hU))
  have hden : (0:ℝ)<p*U := by exact_mod_cast Nat.mul_pos hp hU
  have hs2 : s^2=(p:ℝ)*U := by simp only [s,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have hsize : Real.sqrt (factorCap Y U p) ≤ Real.sqrt Y/s := by
    apply (Real.sqrt_le_sqrt (Nat.floor_le (div_nonneg hY hden.le))).trans_eq
    rw [Real.sqrt_div hY,Real.sqrt_mul (Nat.cast_nonneg p)]
  have hcols : (∑ b∈E,(Real.sqrt b)⁻¹)≤2*Real.sqrt (factorCap Y U p) := by
    have he : E ⊆ Icc 1 (factorCap Y U p) := fun b hb =>
      mem_Icc.mpr ⟨(Nat.zero_le V).trans_lt (mem_Ioc.mp hb).1,(mem_Ioc.mp hb).2⟩
    exact (sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => by positivity)).trans (inv_sqrt_prefix _)
  have hweight (b : ℕ) (hb : b∈E) : vonMangoldt b/(s*Real.sqrt b)≤(B/s)*(Real.sqrt b)⁻¹ := by
    have hb0 : 0<b := (Nat.zero_le V).trans_lt (mem_Ioc.mp hb).1
    have hb1 := le_mul_of_one_le_left (Nat.zero_le b) hU
    have hbB := (Real.log_le_log (Nat.cast_pos.mpr hb0) (Nat.cast_le.mpr hb1)).trans
      (factor_cap_log hp hU hb0 (mem_Ioc.mp hb).2 hY hlog)
    calc
      _ ≤ B/(s*Real.sqrt b) := div_le_div_of_nonneg_right (vonMangoldt_le_log.trans hbB) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ ∑ b∈E,(B/s)*(Real.sqrt b)⁻¹ := sum_le_sum hweight
    _ ≤ (B/s)*(2*(Real.sqrt Y/s)) := by rw [←mul_sum]; gcongr; exact hcols.trans (by gcongr)
    _ = 2*B*Real.sqrt Y/s^2 := by ring
    _ = _ := by rw [hs2]; ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.factor_cap_column_sum
