import RemotePowerEndpointCount
import Mathlib.Analysis.PSeries

noncomputable section
open Finset

namespace LiLiuRemoteSelberg

def higherEndpointConstant := ∑' n : ℕ,(n:ℝ)^(-(5/4):ℝ)

theorem reflected_higher_endpoint_mass {N A Z E X : ℕ} (hA : A<N) (hZ : 0<Z)
    (plus : Bool) (S : Finset (ℕ×ℕ))
    (hS : ∀ u∈S, 1≤u.1 ∧ u.1≤A ∧ 1≤u.2)
    (hT : ∀ u∈S, Z≤reflectedEndpoint plus N u ∧ ∃ e∈Icc 3 E,∃ x∈Icc 1 X,reflectedEndpoint plus N u=x^e) :
    ∑ u∈S,1/(Real.sqrt u.1*Real.sqrt (reflectedEndpoint plus N u))≤
      (E:ℝ)*(Z:ℝ)^(-(1/12):ℝ)*higherEndpointConstant := by
  classical
  let powers (s : ℕ×ℕ) := s.2^s.1
  let U := (Icc 3 E ×ˢ Icc 1 X).filter (fun s => Z≤powers s)
  let T := U.image powers
  let w (q : ℕ) := 1/Real.sqrt q
  let gain := (Z:ℝ)^(-(1/12):ℝ)
  have hg : 0≤gain := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hT' (u : ℕ×ℕ) (hu : u∈S) : reflectedEndpoint plus N u∈T := by
    obtain ⟨hz,e,he,x,hx,heq⟩ := hT u hu
    have hge : Z≤x^e := hz.trans_eq heq
    exact mem_image.mpr ⟨(e,x),mem_filter.mpr ⟨mem_product.mpr ⟨he,hx⟩,hge⟩,heq.symm⟩
  have hsum := reflected_endpoint_sum_le hA plus S T (fun u hu => (hS u hu).2) hT' w (by intros; dsimp only [w]; positivity)
  have hbase : ∀ x : ℕ, 0≤(x:ℝ)^(-(5/4):ℝ) := fun x => Real.rpow_nonneg (Nat.cast_nonneg x) _
  have hs := (Real.summable_nat_rpow.mpr (by norm_num : (-(5/4):ℝ) < -1)).sum_le_tsum (Icc 1 X) (fun x _ => hbase x)
  have step (s : ℕ×ℕ) (hs : s∈U) : w (powers s)≤gain*(s.2:ℝ)^(-(5/4):ℝ) := by
    obtain ⟨ht,hlo⟩ := mem_filter.mp hs
    obtain ⟨he,hx⟩ := mem_product.mp ht
    have hx1 : (1:ℝ)≤s.2 := by exact_mod_cast (mem_Icc.mp hx).1
    have hxp : (0:ℝ)<s.2 := zero_lt_one.trans_le hx1
    have hq : 0<(powers s:ℝ) := Nat.cast_pos.mpr (hZ.trans_le hlo)
    have h₁ := Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hZ) (Nat.cast_le.mpr hlo) (by norm_num : (-(1/12):ℝ)≤0)
    have he3 : (3:ℝ)≤s.1 := by exact_mod_cast (mem_Icc.mp he).1
    have h₂ := Real.rpow_le_rpow_of_exponent_le hx1 (show (s.1:ℝ)*(-(5/12):ℝ)≤ -(5/4:ℝ) by linarith)
    rw [Real.rpow_natCast_mul hxp.le] at h₂
    change 1/Real.sqrt (powers s:ℝ)≤_
    rw [one_div,Real.sqrt_eq_rpow,←Real.rpow_neg hq.le,show -(1/2:ℝ)= -(1/12:ℝ)+ -(5/12:ℝ) by ring,Real.rpow_add hq]
    apply mul_le_mul h₁ _ (Real.rpow_nonneg hq.le _) hg
    simpa only [powers,Nat.cast_pow] using h₂
  have hC : 0≤higherEndpointConstant := tsum_nonneg hbase
  calc
    _ ≤ ∑ u∈S,w (reflectedEndpoint plus N u) := by
      apply sum_le_sum fun u hu => ?_
      have hx : 1≤Real.sqrt u.1 := Real.one_le_sqrt.mpr (by exact_mod_cast (hS u hu).1)
      dsimp only [w]; rw [one_div,mul_inv_rev,one_div]
      exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hx)
    _ ≤ ∑ q∈T,w q := hsum
    _ ≤ ∑ s∈U,w (powers s) := sum_image_le_of_nonneg (fun q _ => by dsimp only [w]; positivity)
    _ ≤ ∑ s∈U,gain*(s.2:ℝ)^(-(5/4):ℝ) := sum_le_sum step
    _ ≤ ∑ s∈Icc 3 E ×ˢ Icc 1 X,gain*(s.2:ℝ)^(-(5/4):ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun s _ _ => mul_nonneg hg (hbase s.2))
    _ ≤ ∑ _e∈Icc 3 E,gain*higherEndpointConstant := by
      rw [sum_product]; apply sum_le_sum fun _ _ => ?_; rw [←mul_sum]; exact mul_le_mul_of_nonneg_left hs hg
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      have hcard : (Icc 3 E).card≤E := by rw [Nat.card_Icc]; omega
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (mul_nonneg hg hC)).trans_eq (by ring)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.reflected_higher_endpoint_mass
