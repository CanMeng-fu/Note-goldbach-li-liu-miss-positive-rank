import RemoteShortRectangleSieve

noncomputable section
open Finset

namespace LiLiuRemoteSelberg

def logBoxRadius (L : ℝ) (p : ℕ) := ⌈2*(p:ℝ)/L⌉₊
def logBoxOrigin (L : ℝ) (p : ℕ) := p-logBoxRadius L p
def logBoxLength (L : ℝ) (p : ℕ) := 2*logBoxRadius L p+1

theorem log_box_geometry {L : ℝ} (hL : 16≤L) {p : ℕ} (hp : L≤(p:ℝ)) :
    let a := logBoxOrigin L p
    let A := logBoxLength L p
    a+A≤2*p ∧ (A:ℝ)≤7*p/L ∧ 2*(p:ℝ)/L≤(A:ℝ) ∧
      ∀ u : ℕ, 0<u → |Real.log u-Real.log p|<1/L →
        u∈Ico a (a+A) ∧ (p:ℝ)≤2*u := by
  intro a A
  let d := logBoxRadius L p
  have hl : 0<L := by linarith only [hL]
  have hpr : 0<(p:ℝ) := hl.trans_le hp
  have hp1 : 1≤(p:ℝ)/L := (one_le_div hl).mpr hp
  have hd₁ : 2*(p:ℝ)/L≤d := Nat.le_ceil _
  have hd₂ : (d:ℝ)≤3*((p:ℝ)/L) := by
    have hh := Nat.ceil_lt_add_one (show 0≤2*(p:ℝ)/L by positivity)
    change (d:ℝ)<2*(p:ℝ)/L+1 at hh
    rw [mul_div_assoc] at hh
    linarith only [hh,hp1]
  have hd₃ : 4*(d:ℝ)≤(p:ℝ) := by
    have h := (le_div_iff₀ hl).mp (show (d:ℝ)≤3*(p:ℝ)/L by rwa [mul_div_assoc])
    linarith only [h,mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α:=ℝ) d)]
  have hd₄ : 4*d≤p := by exact_mod_cast hd₃
  have hpn : 1≤p := by exact_mod_cast (show (1:ℝ)≤p by linarith only [hL,hp])
  have hA : a+A=p+d+1 := by change p-d+(2*d+1)=p+d+1; omega
  refine ⟨by omega,?_,?_,?_⟩
  · change ((2*d+1:ℕ):ℝ)≤_
    push_cast
    rw [mul_div_assoc]
    linarith only [hd₂,hp1]
  · change _ ≤ ((2*d+1:ℕ):ℝ)
    push_cast
    linarith only [hd₁,Nat.cast_nonneg (α:=ℝ) d]
  · intro u hu hnear
    have hur : 0<(u:ℝ) := Nat.cast_pos.mpr hu
    have h1 : 1/L≤1 := (div_le_one hl).mpr (by linarith only [hL])
    have he := Real.abs_exp_sub_one_le (hnear.le.trans h1)
    rw [Real.exp_sub,Real.exp_log hur,Real.exp_log hpr] at he
    have hupper := (abs_le.mp (he.trans (mul_le_mul_of_nonneg_left hnear.le (by norm_num : 0≤(2:ℝ))))).2
    have hlower := (abs_le.mp (he.trans (mul_le_mul_of_nonneg_left hnear.le (by norm_num : 0≤(2:ℝ))))).1
    have up := mul_le_mul_of_nonneg_right hupper hpr.le
    have low := mul_le_mul_of_nonneg_right hlower hpr.le
    rw [sub_mul,div_mul_cancel₀ _ hpr.ne',one_mul] at up low
    have heq : 2*(1/L)*(p:ℝ)=2*(p:ℝ)/L := by ring
    rw [heq] at up
    rw [neg_mul,heq] at low
    have hua : (u:ℝ)≤p+d := by linarith only [up,hd₁]
    have hub : (p:ℝ)≤u+d := by linarith only [low,hd₁]
    have hup : u≤p+d := by exact_mod_cast hua
    have hlo : p≤u+d := by exact_mod_cast hub
    refine ⟨mem_Ico.mpr ⟨by change p-d≤u; omega,by omega⟩,?_⟩
    linarith only [hub,hd₃]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.log_box_geometry
