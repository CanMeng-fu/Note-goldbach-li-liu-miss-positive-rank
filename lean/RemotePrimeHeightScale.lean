import RemotePrimeRatioCoefficients

noncomputable section
open Finset Filter
open scoped Topology

namespace LiLiuRemoteSelberg

def primeHeight (N H M : ℕ) : ℝ :=
  max 1 (2*(M:ℝ)^2*(primeRatioPairs N H M).card)

theorem primeHeight_le (N H M : ℕ) : primeHeight N H M ≤ 1 + 2*(M:ℝ)^4 := by
  have hcard : (primeRatioPairs N H M).card ≤ M*M := by
    calc
      _ ≤ ((Icc 1 M) ×ˢ (Icc 1 M)).card := card_le_card (filter_subset _ _)
      _ = _ := by simp [card_product, Nat.card_Icc]
  have hc : ((primeRatioPairs N H M).card : ℝ) ≤ (M:ℝ)*M := by exact_mod_cast hcard
  apply max_le (le_add_of_nonneg_right (by positivity))
  calc
    _ ≤ 2*(M:ℝ)^2*((M:ℝ)*M) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ ≤ _ := by nlinarith

theorem eventually_prime_height_scale {D η : ℝ} (hD : 1 ≤ D) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ H r : ℕ, (r:ℝ) ≤ 2*(Real.log N)^2 →
      let M := ⌊Real.exp (D*Real.log N)⌋₊
      let T := primeHeight N H M
      (r:ℝ)^2*(T+2*(M:ℝ)^2*(primeRatioPairs N H M).card)*(12*(1+Real.log M)^6/(N:ℝ)) ≤
        T*η^2*(Real.log N)^4 := by
  have hlim : Tendsto (fun N : ℕ => (Real.log N)^6/(N:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Function.comp_def, Real.rpow_ofNat, Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (6:ℝ) (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  let C := 96*(1+D)^6
  have hC : 0<C := by dsimp [C]; positivity
  filter_upwards [hlim.eventually (gt_mem_nhds (div_pos (sq_pos_of_pos hη) hC)),
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1,
    eventually_ge_atTop (2:ℕ)] with N hsmall hlog hN
  intro H r hr M T
  let L := Real.log (N:ℝ)
  change 1≤L at hlog
  change L^6/(N:ℝ)<η^2/C at hsmall
  have hc : C*(L^6/(N:ℝ)) ≤ η^2 := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hC).mp hsmall).le
  have hX : 1 ≤ Real.exp (D*L) := Real.one_le_exp (by positivity)
  have hM : 1 ≤ M := (Nat.one_le_floor_iff _).mpr hX
  have hLM : Real.log M ≤ D*L := by
    simpa only [Real.log_exp] using Real.log_le_log
      (show (0:ℝ)<M by exact_mod_cast hM) (Nat.floor_le (by positivity : 0≤Real.exp (D*L)))
  have hLM6 : (1+Real.log M)^6 ≤ ((1+D)*L)^6 := by
    apply pow_le_pow_left₀ (by linarith only [Real.log_natCast_nonneg M])
    linarith only [hlog,hLM]
  have hmass : 12*(1+Real.log M)^6/(N:ℝ) ≤ 12*((1+D)*L)^6/(N:ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hLM6 (by norm_num)) (Nat.cast_nonneg N)
  have hT : 1 ≤ T := le_max_left _ _
  have hpair : 2*(M:ℝ)^2*(primeRatioPairs N H M).card ≤ T := le_max_right _ _
  change (r:ℝ)≤2*L^2 at hr
  calc
    _ ≤ (2*L^2)^2 * (2*T) * (12*((1+D)*L)^6/(N:ℝ)) := by
      apply mul_le_mul _ hmass (by positivity) (by positivity)
      apply mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg r) hr 2) _ (by positivity) (by positivity)
      linarith only [hpair]
    _ = T*L^4 * (C*(L^6/(N:ℝ))) := by dsimp only [C]; ring
    _ ≤ T*L^4*η^2 := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.primeHeight_le
#print axioms LiLiuRemoteSelberg.eventually_prime_height_scale
