import Mathlib

open Filter
open scoped Topology

namespace LiLiuRemoteSelberg

theorem eventually_close_shift_geometry {h : ℝ} (hh : 0<h) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      let u := h/4
      let J := ⌊Real.exp (u*L)⌋₊
      let e := 2*Real.exp ((u-h)*L)
      0<L ∧ Real.log 2 ≤ h*L ∧ ∀ p q : ℕ, 0<p → p<q → N≤2*q →
        h*L < |Real.log q-L| →
        Real.exp ((1+h)*L) < (q:ℝ) ∧ (q≤p+J*N → Real.log q-Real.log p ≤ e) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (2:ℕ),hl.eventually_gt_atTop 0,
    (hl.const_mul_atTop (show 0<h-h/4 by linarith)).eventually_ge_atTop (Real.log 2)]
    with N hN hL hlarge
  intro L u J e
  change 0<L at hL
  change Real.log 2 ≤ (h-u)*L at hlarge
  have hNpos : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hwide : Real.log 2 ≤ h*L := by
    have hu : 0≤u := by dsimp only [u]; positivity
    linarith only [hlarge,mul_nonneg hu hL.le]
  refine ⟨hL,hwide,?_⟩
  intro p q hp hpq hNq hband
  have hp0 : 0<(p:ℝ) := Nat.cast_pos.mpr hp
  have hq0 : 0<(q:ℝ) := Nat.cast_pos.mpr (hp.trans hpq)
  have hNq' : (N:ℝ) ≤ 2*q := by exact_mod_cast hNq
  have hlog := Real.log_le_log hNpos hNq'
  rw [Real.log_mul (by norm_num) hq0.ne'] at hlog
  change L ≤ Real.log 2 + Real.log q at hlog
  have hhi : h*L < Real.log q-L := by
    rcases lt_abs.mp hband with ht|ht
    · exact ht
    · linarith only [ht,hwide,hlog]
  have hq : Real.exp ((1+h)*L) < (q:ℝ) :=
    (Real.exp_lt_exp.mpr (show (1+h)*L < Real.log q by linarith only [hhi])).trans_eq
      (Real.exp_log hq0)
  refine ⟨hq,?_⟩
  intro hdiff
  let d := Real.exp ((u-h)*L)
  have hd : 0<d := Real.exp_pos _
  have hdhalf : d ≤ 1/2 := by
    calc
      d ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith only [hlarge])
      _ = _ := by rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2)]; norm_num
  have hexp : Real.exp (u*L) * (N:ℝ) = d * Real.exp ((1+h)*L) := by
    rw [show (N:ℝ) = Real.exp L from (Real.exp_log hNpos).symm]
    dsimp only [d]
    rw [←Real.exp_add,←Real.exp_add]
    congr 1
    ring
  have hJN : (J:ℝ)*N ≤ d*q := calc
    _ ≤ Real.exp (u*L)*(N:ℝ) := mul_le_mul_of_nonneg_right (Nat.floor_le (Real.exp_pos _).le) hNpos.le
    _ = _ := hexp
    _ ≤ _ := mul_le_mul_of_nonneg_left hq.le hd.le
  have hdiff' : (q:ℝ) ≤ p+(J:ℝ)*N := by exact_mod_cast hdiff
  have hdouble : (q:ℝ) ≤ 2*p := by
    linarith only [hdiff',hJN,mul_le_mul_of_nonneg_right hdhalf hq0.le]
  have hratio : (q:ℝ)/p - 1 ≤ 2*d := by
    apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ hp0).mpr
    linarith only [hdiff',hJN,mul_le_mul_of_nonneg_left hdouble hd.le]
  rw [← Real.log_div hq0.ne' hp0.ne']
  exact (Real.log_le_sub_one_of_pos (div_pos hq0 hp0)).trans hratio

theorem eventually_close_shift_budget {D H h a : ℝ} (hD : 0<D) (hH : 0<H)
    (hh : 0<h) (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      let u := h/4
      let J := ⌊Real.exp (u*L)⌋₊
      let e := 2*Real.exp ((u-h)*L)
      (2*L^2)*(H*L)^2*e^2*(2*(J:ℝ)*(D*L)^2*(1+D*L)) ≤ a*L^2 := by
  let b := 2*h-3*(h/4)
  let C := 16*H^2*D^2*(1+D)
  have hb : 0<b := by dsimp only [b]; linarith
  have hC : 0<C := by dsimp only [C]; positivity
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht : Tendsto (fun x : ℝ => x^5*Real.exp (-b*x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (5:ℕ) b hb
  filter_upwards [hl.eventually_ge_atTop 1,hl.eventually (ht.eventually_le_const (div_pos ha hC))]
    with N hL hsmall
  intro L u J e
  change 1≤L at hL
  change L^5*Real.exp (-b*L) ≤ a/C at hsmall
  have hLp : 0<L := zero_lt_one.trans_le hL
  have hfloor : (J:ℝ) ≤ Real.exp (u*L) := Nat.floor_le (Real.exp_pos _).le
  have hpoly : 1+D*L ≤ (1+D)*L := by linarith only [hL]
  have hexp : Real.exp ((u-h)*L)^2*Real.exp (u*L) = Real.exp (-b*L) := by
    rw [sq,←Real.exp_add,←Real.exp_add]
    dsimp only [u,b]
    congr 1
    ring
  calc
    _ ≤ (2*L^2)*(H*L)^2*e^2*(2*Real.exp (u*L)*(D*L)^2*((1+D)*L)) := by gcongr
    _ = (C*(L^5*Real.exp (-b*L)))*L^2 := by
      dsimp only [C,e]
      rw [← hexp]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      linarith only [(le_div_iff₀ hC).mp hsmall]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_close_shift_geometry
#print axioms LiLiuRemoteSelberg.eventually_close_shift_budget
