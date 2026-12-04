import RemoteGrhRieszPrefix
import RemotePerronContourMass

noncomputable section
open Finset ConditionalGoldbach Complex LiLiuRemoteRiesz LiLiuRemotePole
namespace LiLiuRemoteSelberg

def weightedCriticalPrefix {N : ℕ} (χ : Character N) (X t : ℝ) (m : ℕ) :=
  ∑ n∈Icc 1 m,shiftedCoeff χ (line 0 t) n*rieszWeight ((n:ℝ)/X)

theorem riesz_critical_mass {N X : ℕ} (χ : Character N) (t : ℝ) :
    (∑ e∈rieszPrefixPairs X,‖rieszCriticalCoeff χ X t e‖)≤(X:ℝ)^2 := by
  simp only [rieszPrefixPairs,Nat.floor_natCast,Finset.sum_product,Finset.sum_singleton]
  have hterm (n : ℕ) (hn : n∈Icc 1 X) : ‖rieszCriticalCoeff χ X t (n,1)‖≤X := by
    have hn0 := (mem_Icc.mp hn).1
    have hnX := (mem_Icc.mp hn).2
    have hx : (0:ℝ)<X := Nat.cast_pos.mpr (lt_of_lt_of_le hn0 hnX)
    have hpow : 1≤‖(n:ℂ)^((1/2:ℂ)+line 0 t)‖ := by
      rw [Complex.norm_natCast_cpow_of_pos hn0]; apply Real.one_le_rpow (by exact_mod_cast hn0); simp [line]
    have ha : ‖shiftedCoeff χ (line 0 t) n‖ ≤ mangoldt n := by
      rw [shiftedCoeff,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg)]
      apply (div_le_self (by positivity) hpow).trans; exact mul_le_of_le_one_right ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)
    have hw := riesz_weight_unit (show (n:ℝ)/X∈Set.Icc (0:ℝ) 1 from ⟨by positivity,(div_le_one hx).mpr (Nat.cast_le.mpr hnX)⟩)
    apply (norm_mul ..).le.trans
    apply (mul_le_of_le_one_right (norm_nonneg _) hw).trans
    exact ha.trans ((ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_self (Nat.cast_nonneg _))).trans (Nat.cast_le.mpr hnX))
  apply (sum_le_sum hterm).trans_eq; simp [sq]

theorem weighted_critical_prefix_le {N m X : ℕ} [NeZero N] (hN : 4≤N) (hg : GRH N) (χ : Character N)
    (hχ : χ≠1) (hX : 2≤X) (hm : m≤X) {δ H : ℝ} (hd : 0<δ) (hd' : δ≤1/8) (hH : 0<H) (t : ℝ) :
    let x := (m:ℝ)+1/2
    let c := 2*δ
    let B := (112/δ^2+4*7168/Real.pi/δ^3)*(Real.log (34*((N:ℝ)*(|t|+H+2)))+1)
    ‖weightedCriticalPrefix χ X t m‖≤
      (1/(2*Real.pi))*(2*x^c*B)*(2*Real.log ((c+H)/c))+
      (2*((X:ℝ)+1)*x^c/(Real.pi*H))*(X:ℝ)^2 := by
  intro x c B
  let P := rieszPrefixPairs X
  let F := rieszCriticalCoeff χ X t
  have hc : 0<c := by dsimp [c]; positivity
  have hx : 0<x := by dsimp [x]; positivity
  have hxK : x≤(X:ℝ)+1 := by dsimp [x]; have h := Nat.cast_le (α:=ℝ).mpr hm; linarith
  have hpair (e : ℕ×ℕ) (he : e∈P) : e.1∈Icc 1 X ∧ e.2=1 := by
    simpa only [P,rieszPrefixPairs,Nat.floor_natCast,mem_product,mem_singleton] using he
  have hdiff := factor_half_integer_transfer P F m hc hH hxK
    (fun e he => ⟨(mem_Icc.mp (hpair e he).1).1,(hpair e he).2 ▸ Nat.zero_lt_one⟩)
    (fun e he => by rw [(hpair e he).2,mul_one]; exact (Nat.cast_le.mpr (mem_Icc.mp (hpair e he).1).2).trans (by linarith))
  have hsum : (∑ e∈P,(if e.1*e.2 ≤ m then F e else 0))=weightedCriticalPrefix χ X t m := by
    simp only [P,rieszPrefixPairs,Nat.floor_natCast,Finset.sum_product,Finset.sum_singleton,mul_one,F,rieszCriticalCoeff,weightedCriticalPrefix]
    rw [←sum_filter]; congr 1; ext n; simp [mem_Icc]; omega
  rw [hsum] at hdiff
  have hlog : 0≤Real.log (34*((N:ℝ)*(|t|+H+2))) := by
    apply Real.log_nonneg
    have hn : (4:ℝ)≤N := by exact_mod_cast hN
    nlinarith [mul_nonneg (Nat.cast_nonneg N : (0:ℝ)≤N) (add_nonneg (abs_nonneg t) hH.le)]
  have hB : 0≤B := by dsimp [B]; positivity
  have hs (v : ℝ) (hv : |v|≤H) : ‖factorDirichletSum P F ((c:ℂ)+(v:ℂ)*I)‖≤B := by
    change ‖factorDirichletSum (rieszPrefixPairs X) (rieszCriticalCoeff χ X t) (line c v)‖≤B
    rw [riesz_prefix_polynomial,norm_neg]
    apply (riesz_character_uniform hN hg χ hχ hd hd' (Nat.ofNat_le_cast.mpr hX) _).trans
    dsimp [B]
    gcongr
    exact (abs_add_le ..).trans (add_le_add le_rfl hv)
  have hup := factor_contour_sup_bound P F hx hc hH.le hB hs
  have htriangle := norm_sub_le (factorContour P F x c H) (factorContour P F x c H-weightedCriticalPrefix χ X t m)
  rw [sub_sub_cancel] at htriangle
  apply htriangle.trans (add_le_add hup (hdiff.trans (mul_le_mul_of_nonneg_left (riesz_critical_mass χ t) (by positivity))))

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.riesz_critical_mass
#print axioms LiLiuRemoteSelberg.weighted_critical_prefix_le
