import RemoteRectangleBand

noncomputable section
open Finset

namespace LiLiuRemoteSelberg

def adjustedDet (t : ℤ) (i j : ℕ×ℕ) : ℤ := slopeDet i j+t*i.1*j.1

private theorem adjusted_mod {t : ℤ} {i j k : ℕ×ℕ} (hc : i.2.Coprime i.1)
    (h : adjustedDet t i j=adjustedDet t i k) : j.1 ≡ k.1 [MOD i.1] := by
  apply Nat.ModEq.cancel_left_of_coprime hc.symm
  apply Nat.modEq_iff_dvd.mpr
  refine ⟨(k.2:ℤ)-j.2-t*((k.1:ℤ)-j.1),?_⟩
  dsimp only [adjustedDet,slopeDet] at h
  push_cast
  linear_combination -h

/-- Adding an integer multiple of p u preserves injectivity on the same
local interval even if the two residue orientations disagree. -/
theorem adjusted_det_injective {N : ℕ} {D H : ℝ} {i : ℕ×ℕ} (hi : i∈offHeightEdges N D)
    (hH : H≤Real.log (3/2)) (t : ℤ) :
    Set.InjOn (adjustedDet t i) (((offHeightEdges N D).filter (fun j => |Real.log j.1-Real.log i.1|<H)):Set (ℕ×ℕ)) := by
  intro j hj k hk heq
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  obtain ⟨hk,hk'⟩ := mem_filter.mp hk
  have hg := off_edge_geometry hi
  have h₁ := log_box_range hg.1 (off_edge_geometry hj).1 (hj'.trans_le hH)
  have h₂ := log_box_range hg.1 (off_edge_geometry hk).1 (hk'.trans_le hH)
  have hp : 0<(i.1:ℝ) := Nat.cast_pos.mpr hg.1
  have d₁ : j.1<k.1+i.1 := by exact_mod_cast (show (j.1:ℝ)<k.1+i.1 by linarith only [h₁.2,h₂.1,hp])
  have d₂ : k.1<j.1+i.1 := by exact_mod_cast (show (k.1:ℝ)<j.1+i.1 by linarith only [h₂.2,h₁.1,hp])
  have hm := adjusted_mod hg.2.2.2.2.2.1 heq
  have hx : j.1=k.1 := by
    rcases lt_trichotomy j.1 k.1 with hlt|he|hgt
    · have hh := Nat.le_of_dvd (by omega : 0<k.1-j.1) hm.dvd'
      omega
    · exact he
    · have hh := Nat.le_of_dvd (by omega : 0<j.1-k.1) hm.symm.dvd'
      omega
  apply Prod.ext hx
  dsimp only [adjustedDet,slopeDet] at heq
  rw [hx] at heq
  exact_mod_cast mul_right_cancel₀ (Nat.cast_ne_zero.mpr hg.1.ne' : (i.1:ℤ)≠0)
    (sub_right_inj.mp (add_right_cancel heq))

/-- One of the three corrections 0, 2pu or -2pu always gives a multiple
of N, independently of the two signs of the original prime edges. -/
theorem adjusted_det_divisible {N : ℕ} {D : ℝ} {i j : ℕ×ℕ} (hi : i∈offHeightEdges N D)
    (hj : j∈offHeightEdges N D) :
    ∃ t : ℤ, |t|≤2 ∧ (N:ℤ) ∣ adjustedDet t i j := by
  have ha := (off_edge_geometry hi).2.2.2.2.2.2
  have hb := (off_edge_geometry hj).2.2.2.2.2.2
  have go (t : ℤ) (h : |t|≤2)
      (hz : (i.2:ZMod N)*j.1-(j.2:ZMod N)*i.1+(t:ZMod N)*i.1*j.1=0) :
      ∃ t : ℤ, |t|≤2 ∧ (N:ℤ) ∣ adjustedDet t i j := by
    refine ⟨t,h,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
    simpa only [adjustedDet,slopeDet,Int.cast_add,Int.cast_sub,Int.cast_mul,Int.cast_natCast] using hz
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · apply go 0 (by norm_num); rw [ha,hb]; push_cast; ring
  · apply go (-2) (by norm_num); rw [ha,hb]; push_cast; ring
  · apply go 2 (by norm_num); rw [ha,hb]; push_cast; ring
  · apply go 0 (by norm_num); rw [ha,hb]; push_cast; ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.adjusted_det_injective
#print axioms LiLiuRemoteSelberg.adjusted_det_divisible
