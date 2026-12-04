import RemoteFactorMellin
import RemoteSeparatedHeightMean

noncomputable section
open Finset MeasureTheory Complex
namespace LiLiuRemoteSelberg

theorem progression_log_gap {N a b B : ℕ} [NeZero N] (ha : 0<a) (hab : a<b) (hb : b≤B)
    (hmod : (a:ZMod N)=b) : (N:ℝ)/B≤Real.log b-Real.log a := by
  have hd := ((ZMod.natCast_eq_natCast_iff a b N).mp hmod).dvd'
  have hsep := Nat.le_of_dvd (show 0<b-a by omega) hd
  have hr : (a:ℝ)+N≤b := by exact_mod_cast (show a+N≤b by omega)
  have ha' : (0:ℝ)<a := Nat.cast_pos.mpr ha
  have hb' : (0:ℝ)<b := Nat.cast_pos.mpr (ha.trans hab)
  have hlog := Real.log_le_sub_one_of_pos (div_pos ha' hb')
  rw [Real.log_div ha'.ne' hb'.ne'] at hlog
  have hd' : (a:ℝ)/b-1 ≤ -((N:ℝ)/b) := by field_simp; linarith only [hr]
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hb' (Nat.cast_le.mpr hb)).trans (by linarith only [hlog,hd'])

/-- Frequencies in one residue class are spaced by N/B on products up
to B. The resulting mean-square saving holds on every translated height
interval and retains both arithmetic factor coefficients. -/
theorem progression_mellin_mean {N B : ℕ} [NeZero N] (hB : 0<B) (a : ZMod N) (S : Finset ℕ)
    (hS : ∀ n∈S,0<n ∧ n≤B ∧ (n:ZMod N)=a) (f : ℕ→ℂ)
    (c v : ℝ) {H : ℝ} (hH : 0≤H) :
    (∫ t in (0:ℝ)..H, ‖∑ n∈S,f n*((n:ℂ)^(c+((v+t:ℝ):ℂ)*I))⁻¹‖^2) ≤
      (H+4*(1+Real.log S.card)/((N:ℝ)/B))*(∑ n∈S,‖f n*((n:ℂ)^(c+(v:ℂ)*I))⁻¹‖^2) := by
  let z (n : ℕ) := f n*((n:ℂ)^(c+(v:ℂ)*I))⁻¹
  let w (n : ℕ) := -Real.log n
  have hgap (n : ℕ) (hn : n∈S) (m : ℕ) (hm : m∈S) (hne : n ≠ m) : (N:ℝ)/B≤|w n-w m| := by
    have hmod := (hS n hn).2.2.trans (hS m hm).2.2.symm
    dsimp only [w]
    rcases lt_or_gt_of_ne hne with hl|hl
    · have h := progression_log_gap (hS n hn).1 hl (hS m hm).2.1 hmod
      have hd := Real.log_le_log (Nat.cast_pos.mpr (hS n hn).1) (Nat.cast_le.mpr hl.le)
      rw [abs_of_nonneg (by linarith only [hd] : 0≤ -Real.log n- -Real.log m)]; linarith only [h]
    · have h := progression_log_gap (hS m hm).1 hl (hS n hn).2.1 hmod.symm
      have hd := Real.log_le_log (Nat.cast_pos.mpr (hS m hm).1) (Nat.cast_le.mpr hl.le)
      rw [abs_of_nonpos (by linarith only [hd] : -Real.log n- -Real.log m ≤ 0)]; linarith only [h]
  have ph (n : ℕ) (hn : n∈S) (t : ℝ) :
      f n*((n:ℂ)^(c+((v+t:ℝ):ℂ)*I))⁻¹=z n*heightPhase (w n) t := by
    have hn' : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr (hS n hn).1.ne'
    dsimp only [z,heightPhase,w]; rw [Complex.cpow_def_of_ne_zero hn',Complex.cpow_def_of_ne_zero hn']
    simp only [←Complex.exp_neg,Complex.ofReal_add,Complex.ofReal_neg,Complex.natCast_log]
    rw [mul_assoc,←Complex.exp_add]; congr 2; ring
  have hh (t : ℝ) : (∑ n∈S,f n*((n:ℂ)^(c+((v+t:ℝ):ℂ)*I))⁻¹)=∑ n∈S,z n*heightPhase (w n) t :=
    sum_congr rfl fun n hn => ph n hn t
  simp_rw [hh]
  exact separated_height_mean_square_le S z w (div_pos (Nat.cast_pos.mpr (NeZero.pos N)) (Nat.cast_pos.mpr hB)) hH hgap

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.progression_mellin_mean
