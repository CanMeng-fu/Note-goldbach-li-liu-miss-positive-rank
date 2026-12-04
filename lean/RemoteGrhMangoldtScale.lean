import RemoteGrhSharpMangoldt

noncomputable section
open Finset ConditionalGoldbach Complex LiLiuRemoteRiesz LiLiuRemotePole
namespace LiLiuRemoteSelberg

def sharpMangoldtConstant : ℝ :=
  9*((1/(2*Real.pi))*(2*Real.exp 1*(7*(112*64+4*7168/Real.pi*512)))*16+2*Real.exp 1/Real.pi)

/-- For log support and log analytic conductor both at most K the
unsmoothed critical-line prefix is O(K^5), uniformly in the character. -/
theorem sharp_mangoldt_log_power {N m : ℕ} [NeZero N] (hN : 4≤N) (hg : GRH N) (χ : Character N)
    (hχ : χ≠1) {t K : ℝ} (hK : 1≤K) (hm : (3*m:ℕ)+1≤Real.exp K)
    (ht : 34*((N:ℝ)*(|t|+2))≤Real.exp K) :
    ‖sharpCriticalPrefix χ m t‖ ≤ sharpMangoldtConstant*K^5 := by
  have hk : 0<K := zero_lt_one.trans_le hK
  by_cases hm2 : 2 ≤ m
  swap
  · interval_cases m <;> simp [sharpCriticalPrefix,shiftedCoeff,mangoldt,sharpMangoldtConstant] <;> positivity
  let δ := 1/(8*K)
  let c := 2*δ
  let H := Real.exp (4*K)
  let x := (m:ℝ)+1/2
  have hd : 0<δ := by dsimp [δ]; positivity
  have hd' : δ≤1/8 := (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith)
  have hc : 0<c := by dsimp [c]; positivity
  have hcK : c*K=1/4 := by dsimp [c,δ]; field_simp; ring
  have hH : 0<H := Real.exp_pos _
  have hH1 : 1≤H := Real.one_le_exp (by positivity)
  have hE : 2≤Real.exp K := (by linarith : 2≤K+1).trans (Real.add_one_le_exp K)
  have hx : 0<x := by dsimp [x]; positivity
  have hm' : (3*m:ℕ)≤Real.exp K := le_trans (by linarith : ((3*m:ℕ):ℝ)≤(3*m:ℕ)+1) hm
  have hmx : x≤Real.exp K := by
    dsimp [x]; push_cast at hm; linarith only [hm,(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  have hxc : x^c≤Real.exp 1 := by
    rw [Real.rpow_def_of_pos hx]; apply Real.exp_le_exp.mpr
    have hlog := (Real.log_le_iff_le_exp hx).mpr hmx
    linarith only [mul_le_mul_of_nonneg_right hlog hc.le,hcK,mul_comm K c]
  have hlog : Real.log (34*((N:ℝ)*(|t|+H+2)))≤6*K := by
    have hn : (0:ℝ)<N := Nat.cast_pos.mpr (NeZero.pos N)
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    calc
      _ ≤ (34*((N:ℝ)*(|t|+2)))*(2*H) := by
        have ha := mul_le_mul_of_nonneg_left hH1 (show 0≤|t|+2 by positivity)
        have hb := mul_le_mul_of_nonneg_right (show 1≤|t|+2 by linarith only [abs_nonneg t]) hH.le
        have h := mul_le_mul_of_nonneg_left (add_le_add ha hb) (show 0≤34*(N:ℝ) by positivity)
        linarith only [h]
      _ ≤ Real.exp K*(Real.exp K*H) := mul_le_mul ht (mul_le_mul_of_nonneg_right hE hH.le) (by positivity) (Real.exp_pos _).le
      _ = _ := by dsimp only [H]; rw [←Real.exp_add,←Real.exp_add]; congr 1; ring
  have hkernel : Real.log ((c+H)/c)≤8*K := by
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    have he := Real.add_one_le_exp (4*K)
    have hi : (c+H)/c=1+4*K*H := by dsimp [c,δ]; field_simp; ring
    rw [hi]
    calc
      _ ≤ (4*K+1)*H := by nlinarith only [hH1]
      _ ≤ H*H := mul_le_mul_of_nonneg_right he hH.le
      _ = _ := by dsimp only [H]; rw [←Real.exp_add]; congr 1; ring
  let C := 112*64+4*7168/Real.pi*512
  have hC : 0≤C := by dsimp [C]; positivity
  have hcoef : 112/δ^2+4*7168/Real.pi/δ^3≤C*K^3 := by
    dsimp [C,δ]
    have h₀ : K^2≤K^3 := by nlinarith only [mul_le_mul_of_nonneg_right hK (sq_nonneg K)]
    field_simp; nlinarith only [mul_le_mul_of_nonneg_right hK Real.pi_pos.le]
  let B := (112/δ^2+4*7168/Real.pi/δ^3)*(Real.log (34*((N:ℝ)*(|t|+H+2)))+1)
  have hB : B≤7*C*K^4 := by
    dsimp only [B]
    have hpos : 0≤Real.log (34*((N:ℝ)*(|t|+H+2))) := by
      apply Real.log_nonneg
      have hn : (4:ℝ)≤N := by exact_mod_cast hN
      nlinarith [mul_nonneg (Nat.cast_nonneg N : (0:ℝ)≤N) (add_nonneg (abs_nonneg t) hH.le)]
    apply (mul_le_mul hcoef (show Real.log (34*((N:ℝ)*(|t|+H+2)))+1≤7*K by linarith only [hlog,hK]) (by positivity) (by positivity)).trans_eq
    ring
  have hprod : ((3*m:ℕ)+1:ℝ)*((3*m:ℕ):ℝ)^2≤H := by
    apply (mul_le_mul hm (pow_le_pow_left₀ (Nat.cast_nonneg _) hm' 2) (sq_nonneg _) (Real.exp_pos _).le).trans
    dsimp only [H]; rw [←Real.exp_nat_mul,←Real.exp_add]; apply Real.exp_le_exp.mpr; push_cast; linarith
  have herr : (2*((3*m:ℕ)+1:ℝ)*x^c/(Real.pi*H))*((3*m:ℕ):ℝ)^2 ≤ 2*Real.exp 1/Real.pi := by
    rw [div_mul_eq_mul_div,(div_le_div_iff₀ (mul_pos Real.pi_pos hH) Real.pi_pos)]
    have hh := mul_le_mul hxc hprod (by positivity) (Real.exp_pos 1).le
    nlinarith only [mul_le_mul_of_nonneg_right hh Real.pi_pos.le]
  have hbase := grh_sharp_critical_prefix hN hg χ hχ hm2 hd hd' hH t
  apply hbase.trans
  change 9*((1/(2*Real.pi))*(2*x^c*B)*(2*Real.log ((c+H)/c))+_)≤_
  have hlog0 : 0≤Real.log ((c+H)/c) := Real.log_nonneg ((one_le_div hc).mpr (by linarith))
  have hB0 : 0≤7*C*K^4 := by positivity
  have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hxc (by norm_num : (0:ℝ)≤2)) hB (by
    dsimp [B]; have hn : (4:ℝ)≤N := by exact_mod_cast hN
    have hl : 0≤Real.log (34*((N:ℝ)*(|t|+H+2))) := Real.log_nonneg (by nlinarith [mul_nonneg (Nat.cast_nonneg N : (0:ℝ)≤N) (add_nonneg (abs_nonneg t) hH.le)])
    positivity) (by positivity)
  have hmain := mul_le_mul (mul_le_mul_of_nonneg_left hmul (by positivity : 0≤1/(2*Real.pi)))
    (mul_le_mul_of_nonneg_left hkernel (by norm_num : (0:ℝ)≤2)) (by positivity) (by positivity)
  have he := mul_le_mul_of_nonneg_left (one_le_pow₀ hK (n:=5)) (by positivity : 0≤2*Real.exp 1/Real.pi)
  dsimp only [sharpMangoldtConstant]
  dsimp only [C] at hmain
  nlinarith only [hmain,herr,he]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.sharp_mangoldt_log_power
