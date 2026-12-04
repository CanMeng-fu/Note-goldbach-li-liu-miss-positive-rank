import RemoteShiftWindowFactors
import RemoteShiftVariation

noncomputable section
open Finset

namespace LiLiuRemoteSelberg

def shiftWindowEnvelope (N M : ℕ) (δ ρ h : ℝ) (p q : ℕ) : ℝ :=
  shiftWindowLo N ρ h p q * shiftWindowHi N M δ p q

theorem shift_window_envelope_abs_le {δ : ℝ} (hδ : 0<δ) (N M : ℕ) (ρ h : ℝ) (p q : ℕ) :
    |shiftWindowEnvelope N M δ ρ h p q| ≤ 1 := by
  have hr := productRamp_mem (b:=2+δ/2) (y:=logProduct (Real.log N) p q) (half_pos hδ)
  dsimp only [shiftWindowEnvelope,shiftWindowLo,shiftWindowHi]
  have hb : |1-productRamp (2+δ/2) (δ/2) (logProduct (Real.log N) p q)| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [hr.2],by linarith only [hr.1]⟩
  split_ifs <;> simp [hb]

private theorem ramp_monotone (b : ℝ) {a : ℝ} (ha : 0<a) : Monotone (productRamp b a) := by
  have hclip (x : ℝ) : productRamp b a x = min (max ((x-b)/a) 0) 1 := by
    by_cases h₁ : x≤b
    · rw [productRamp_zero ha h₁,max_eq_right (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr h₁) ha.le)]
      norm_num
    by_cases h₂ : b+a ≤ x
    · have ht : 1 ≤ (x-b)/a := (le_div_iff₀ ha).mpr (by linarith)
      rw [productRamp_one ha h₂,min_eq_right (ht.trans (le_max_left _ _))]
    have ht : 0 ≤ x-b := by linarith
    have hu : x-(b+a) ≤ 0 := by linarith
    rw [productRamp,max_eq_left ht,max_eq_right hu,sub_zero,
      max_eq_left (div_nonneg ht ha.le),min_eq_left ((div_le_one ha).mpr (by linarith))]
  intro x y hxy
  simp only [hclip]
  exact min_le_min (max_le_max (div_le_div_of_nonneg_right (sub_le_sub_right hxy b) ha.le) le_rfl) le_rfl

theorem shift_window_envelope_shape {N : ℕ} {δ ρ h : ℝ}
    (hL : 0<Real.log N) (hδ : 0<δ) (M p : ℕ) :
    ∃ lo hi : ℕ→ℝ, (∀ q,shiftWindowEnvelope N M δ ρ h p q=lo q*hi q) ∧ Monotone lo ∧ Antitone hi ∧
      (∀ q,0≤lo q ∧ lo q≤1) ∧ (∀ q,0≤hi q ∧ hi q≤1) := by
  let lo := shiftWindowLo N ρ h p
  let hi := shiftWindowHi N M δ p
  have hlo : Monotone lo := by
    intro q s hqs
    dsimp only [lo,shiftWindowLo]
    split_ifs with h₁ h₂ h₂ <;> norm_num
    exact False.elim (h₂ ⟨h₁.1,lt_of_lt_of_le h₁.2.1 (Nat.cast_le.mpr hqs),
      h₁.2.2.1.trans hqs,h₁.2.2.2.trans_le (mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr hqs) (Nat.cast_nonneg _))⟩)
  have hlow (q : ℕ) : 0≤lo q ∧ lo q≤1 := by dsimp only [lo,shiftWindowLo]; split_ifs <;> norm_num
  let R (q : ℕ) := productRamp (2+δ/2) (δ/2) (logProduct (Real.log N) p q)
  have hR (q : ℕ) : 0≤R q ∧ R q≤1 := productRamp_mem (half_pos hδ)
  have hrm : Monotone R := by
    intro x y hxy
    apply ramp_monotone _ (half_pos hδ)
    apply div_le_div_of_nonneg_right _ hL.le
    apply add_le_add le_rfl
    by_cases hx : x=0
    · simpa only [hx,Nat.cast_zero,Real.log_zero] using Real.log_natCast_nonneg y
    · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hx)) (Nat.cast_le.mpr hxy)
  have hhi : Antitone hi := by
    intro x y hxy
    change (if y≤M then 1 else 0)*(1-R y) ≤ (if x≤M then 1 else 0)*(1-R x)
    split_ifs with hy hx hx <;> simp only [one_mul,zero_mul]
    · linarith only [hrm hxy]
    · omega
    · linarith only [(hR x).2]
    · rfl
  have hhigh (q : ℕ) : 0≤hi q ∧ hi q≤1 := by
    change 0≤(if q≤M then 1 else 0)*(1-R q) ∧ (if q≤M then 1 else 0)*(1-R q)≤1
    split_ifs <;> simp only [one_mul,zero_mul] <;> constructor <;> linarith only [(hR q).1,(hR q).2]
  exact ⟨lo,hi,fun _ => rfl,hlo,hhi,hlow,hhigh⟩

theorem shift_window_envelope_variation {N : ℕ} {δ ρ h : ℝ}
    (hL : 0<Real.log N) (hδ : 0<δ) (M p J : ℕ) (hp : 2*p<N) :
    (∑ j∈Icc 1 J, |shiftWindowEnvelope N M δ ρ h p (j*N+p) -
      shiftWindowEnvelope N M δ ρ h p (j*N-p)|) ≤ 2 := by
  obtain ⟨lo,hi,hf,hlo,hhi,hlow,hhigh⟩ := shift_window_envelope_shape (ρ:=ρ) (h:=h) hL hδ M p
  simpa only [hf] using shift_window_variation_le_two hp lo hi hlo hhi hlow hhigh J

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.shift_window_envelope_variation
#print axioms LiLiuRemoteSelberg.shift_window_envelope_shape
#print axioms LiLiuRemoteSelberg.shift_window_envelope_abs_le
