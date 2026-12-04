import RemoteMobiusImbalance
import Mathlib.NumberTheory.Harmonic.Bounds

noncomputable section
open Finset

namespace LiLiuRemoteSelberg

def harmonicPrefix (Y : ℕ) : ℝ := ∑ n∈Icc 1 Y,(n:ℝ)⁻¹

theorem multiple_inverse_mass (Y d : ℕ) (hd : 0<d) :
    (∑ n∈Icc 1 Y,if d∣n then (n:ℝ)⁻¹ else 0)≤(d:ℝ)⁻¹*harmonicPrefix Y := by
  classical
  let S := (Icc 1 Y).filter (fun n => d∣n)
  let V := (Icc 1 Y).image (fun n => d*n)
  have hsub : S⊆V := by
    intro n hn
    obtain ⟨hn',k,rfl⟩ := mem_filter.mp hn
    have hk : 1≤k := by by_contra! hz; simp [show k=0 by omega] at hn'
    exact mem_image.mpr ⟨k,mem_Icc.mpr ⟨hk,(le_mul_of_one_le_left (Nat.zero_le k) hd).trans (mem_Icc.mp hn').2⟩,rfl⟩
  rw [←sum_filter]
  change (∑ n∈S,(n:ℝ)⁻¹)≤_
  apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans_eq
  rw [sum_image (fun i _ j _ he => Nat.eq_of_mul_eq_mul_left hd he)]
  simp [harmonicPrefix,mul_sum,mul_comm]

theorem reciprocal_lcm_bound (Y : ℕ) :
    (∑ d∈Icc 1 Y,∑ e∈Icc 1 Y,(Nat.lcm d e:ℝ)⁻¹)≤(harmonicPrefix Y)^3 := by
  let S := Icc 1 Y
  let f (g d : ℕ) : ℝ := if g∣d then (d:ℝ)⁻¹ else 0
  let H := harmonicPrefix Y
  have hf (g d : ℕ) : 0≤f g d := by dsimp [f]; split_ifs <;> positivity
  have hH : 0≤H := by dsimp [H,harmonicPrefix]; positivity
  have bound (d : ℕ) (hd : d∈S) (e : ℕ) (he : e∈S) :
      (Nat.lcm d e:ℝ)⁻¹≤∑ g∈S,(g:ℝ)*f g d*f g e := by
    let g := Nat.gcd d e
    have hgd : g∣d := Nat.gcd_dvd_left .. 
    have hge : g∣e := Nat.gcd_dvd_right ..
    have hd0 := (mem_Icc.mp hd).1
    have he0 := (mem_Icc.mp he).1
    have hg0 : 0<g := Nat.gcd_pos_of_pos_left _ hd0
    have hgS : g∈S := mem_Icc.mpr ⟨hg0,(Nat.le_of_dvd hd0 hgd).trans (mem_Icc.mp hd).2⟩
    have h₁ : (g:ℝ)*Nat.lcm d e=(d:ℝ)*e := by exact_mod_cast Nat.gcd_mul_lcm d e
    have h₂ : (0:ℝ)<Nat.lcm d e := Nat.cast_pos.mpr (Nat.lcm_pos hd0 he0)
    have h₃ : (0:ℝ)<d := Nat.cast_pos.mpr hd0
    have h₄ : (0:ℝ)<e := Nat.cast_pos.mpr he0
    calc
      _ = (g:ℝ)*f g d*f g e := by simp only [f,ite_eq_left hgd,ite_eq_left hge]; field_simp; linarith only [h₁]
      _ ≤ _ := single_le_sum (f:=fun j : ℕ => (j:ℝ)*f j d*f j e) (fun j _ => by positivity [hf j d,hf j e]) hgS
  have hsum (g : ℕ) (hg : g∈S) : (∑ d∈S,f g d)≤(g:ℝ)⁻¹*H := multiple_inverse_mass Y g (mem_Icc.mp hg).1
  apply (sum_le_sum (fun d hd => sum_le_sum (bound d hd))).trans
  change (∑ d∈S,∑ e∈S,∑ g∈S,(g:ℝ)*f g d*f g e)≤H^3
  conv_lhs => enter [2,d]; rw [sum_comm]
  rw [sum_comm]
  have hinner (g : ℕ) : (∑ d∈S,∑ e∈S,(g:ℝ)*f g d*f g e)=(g:ℝ)*(∑ d∈S,f g d)^2 := by
    simp only [sq,mul_sum,sum_mul,mul_assoc]
    exact sum_comm
  calc
    _ ≤ ∑ g∈S,(g:ℝ)⁻¹*H^2 := by
      apply sum_le_sum fun g hg => ?_
      rw [hinner]
      have hpow := pow_le_pow_left₀ (sum_nonneg (fun d _ => hf g d)) (hsum g hg) 2
      apply (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)).trans_eq
      have hg0 : (0:ℝ)<g := Nat.cast_pos.mpr (mem_Icc.mp hg).1
      field_simp
    _ = _ := by rw [←sum_mul]; change H*H^2=H^3; ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.multiple_inverse_mass
#print axioms LiLiuRemoteSelberg.reciprocal_lcm_bound
