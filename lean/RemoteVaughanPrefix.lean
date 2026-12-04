import RemoteVaughanExpansion
import RemoteWeightedDivisorPrefix

noncomputable section
open Finset ArithmeticFunction

namespace LiLiuRemoteSelberg

def reflectedPrefixMap (N p J : ℕ) : (ℕ→ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ j∈Icc 1 J,(f (j*N+p)-f (j*N-p))
  map_add' f g := by
    simp only [Pi.add_apply,←sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  map_smul' c f := by
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,←mul_sub,mul_sum]

private theorem three_terms {x y z X Y Z : ℝ} (hx : |x|≤X) (hy : |y|≤Y) (hz : |z|≤Z) :
    |x-y-z|≤X+Y+Z := by
  have hxy := abs_sub x y
  have hxyz := abs_sub (x-y) z
  linarith only [hx,hy,hz,hxy,hxyz]

theorem low_vaughan_prefix {N p R : ℕ} (hp : p.Coprime N) (hs : 2*p<N) (hN : 4≤N)
    (hr : 1≤R) (hsmall : R≤N-p) (J : ℕ) :
    |∑ j∈Icc 1 J,(lowDivisorModel R (j*N+p)-lowDivisorModel R (j*N-p))|≤5*(R:ℝ)^2 := by
  let P := reflectedPrefixMap N p J
  let L := Real.log (N-p:ℕ)
  have hL : 0<L := Real.log_pos (by exact_mod_cast (show 1<N-p by omega))
  have hc (g : ℕ) (hg : 0<g) {v : ℝ} (hv : |v|≤L) : |v*P (logDivisorRow g)|≤2 := by
    rw [abs_mul]
    have hw : |P (logDivisorRow g)|≤2/L := reflected_divisor_inverse_log hg hp hs hN J
    exact (mul_le_mul hv hw (abs_nonneg _) hL.le).trans_eq (by field_simp)
  have hlog (d : ℕ) (hd : d∈Icc 1 R) : Real.log d≤L := Real.log_le_log
    (Nat.cast_pos.mpr (mem_Icc.mp hd).1) (by exact_mod_cast ((mem_Icc.mp hd).2.trans hsmall))
  have hmu (d : ℕ) : |(moebius d:ℝ)|≤1 := by exact_mod_cast abs_moebius_le_one (n:=d)
  have hcoef (d : ℕ) {v : ℝ} (hv : 0≤v) (hvL : v≤L) : |(moebius d:ℝ)*v|≤L := by
    rw [abs_mul,abs_of_nonneg hv]
    exact (mul_le_of_le_one_left hv (hmu d)).trans hvL
  have hfirst : |∑ d∈Icc 1 R, ((moebius d:ℝ)*Real.log d)*P (logDivisorRow d)|≤2*R := by
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum (g:=fun _ => (2:ℝ)) fun d hd => hc d (mem_Icc.mp hd).1
      (hcoef d (Real.log_natCast_nonneg d) (hlog d hd))).trans_eq
    simp; ring
  have hsecond : |∑ d∈Icc 1 R,∑ e∈Icc 1 R, ((moebius d:ℝ)*vonMangoldt e)*P (logDivisorRow (d*e))|≤2*(R:ℝ)^2 := by
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum (g:=fun _ => 2*(R:ℝ)) fun d hd => ?_).trans_eq
    · simp; ring
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum (g:=fun _ => (2:ℝ)) fun e he => hc (d*e) (Nat.mul_pos (mem_Icc.mp hd).1 (mem_Icc.mp he).1)
      (hcoef d vonMangoldt_nonneg (vonMangoldt_le_log.trans (hlog e he)))).trans_eq
    simp; ring
  have hid : lowDivisorModel R = truncatedMobius R -
      (∑ d∈Icc 1 R,((moebius d:ℝ)*Real.log d) • logDivisorRow d) -
      (∑ d∈Icc 1 R,∑ e∈Icc 1 R,((moebius d:ℝ)*vonMangoldt e) • logDivisorRow (d*e)) := by
    funext n
    simp [lowDivisorModel,Finset.sum_apply]
  change |P (lowDivisorModel R)|≤_
  rw [hid]
  simp only [map_sub,map_sum,map_smul,smul_eq_mul]
  have h₁ : |P (truncatedMobius R)|≤(R:ℝ) := truncated_mobius_prefix hp (by omega) R J
  apply (three_terms h₁ hfirst hsecond).trans
  have hR : (1:ℝ)≤R := by exact_mod_cast hr
  nlinarith only [mul_nonneg (sub_nonneg.mpr hR) (Nat.cast_nonneg (α:=ℝ) R)]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.low_vaughan_prefix
