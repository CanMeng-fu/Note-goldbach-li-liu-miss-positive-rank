import RemoteEndpointRectangle
import RemoteDirectEdgeKernel

noncomputable section
open Finset Complex ConditionalGoldbach
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

def endpointTaper (H u : ℝ) := max (1-|u|/H) 0

def localEdgeEnergy (N : ℕ) (D σ v H : ℝ) (w : ℕ→ℕ→ℝ) :=
  let S := offHeightEdges N D
  let b := fun e => entryEdgeCoeff N D σ 0 0 w e*Complex.exp (I*((offHeightFreq e*v:ℝ):ℂ))
  ∑ e∈S,∑ f∈S,(b e*conj (b f)).re*
    endpointTaper H (Real.log e.2-Real.log f.2)*endpointTaper H (Real.log e.1-Real.log f.1)

theorem endpointTaper_off {H u : ℝ} (hH : 0<H) (hu : H≤|u|) : endpointTaper H u=0 := by
  apply max_eq_right
  linarith only [(le_div_iff₀ hH).2 (by simpa using hu : 1*H ≤ |u|)]

private theorem scaled_overlap {P ε : ℝ} (hP : 0<P) (hε : 0<ε) (x y : ℝ) :
    endpointOverlap ε (x/P) (y/P) = ε*endpointTaper (P*ε) (x-y) := by
  unfold endpointOverlap endpointTaper
  rw [mul_max_of_nonneg _ _ hε.le,←sub_div,abs_div,abs_of_pos hP,mul_zero]
  congr 1
  field_simp

/-- The only endpoint differences in this upper bound have size less than
L/(32 c (r+1)). The inequality holds at every common height shift. -/
theorem prime_rectangle_energy {N M r : ℕ} {D c : ℝ} (hN : 1<N) (hc : 0<c)
    (hM : 0<M) (hscale : 2*D*c≤(M:ℝ)) (σ v : ℝ) (w : ℕ→ℕ→ℝ) :
    let L := Real.log N
    let H := L/(32*c*((r:ℝ)+1))
    (∑ i,∑ j,‖edgeMatrix N D σ (fun i : Fin r => gridHeight c L i) w v i j‖^2) ≤
      16*(32*(M:ℝ)*((r:ℝ)+1))^2*localEdgeEnergy N D σ v H w := by
  intro L H
  let P := (M:ℝ)*L/c
  let ε := 1/(32*(M:ℝ)*((r:ℝ)+1))
  have hMr : 0<(M:ℝ) := Nat.cast_pos.mpr hM
  have hL : 0<L := Real.log_pos (by exact_mod_cast hN)
  have hP : 0<P := div_pos (mul_pos hMr hL) hc
  have hε : 0<ε := by dsimp [ε]; positivity
  have hε2 : ε≤1/2 := by
    dsimp only [ε]
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    have hm : (1:ℝ)≤M := by exact_mod_cast hM
    nlinarith only [hm,mul_nonneg hMr.le (Nat.cast_nonneg (α:=ℝ) r)]
  have hPH : P*ε=H := by dsimp [P,ε,H]; field_simp
  let x (p : ℕ) := Real.log p/P
  let S := offHeightEdges N D
  let b (e : ℕ×ℕ) := entryEdgeCoeff N D σ 0 0 w e*Complex.exp (I*((offHeightFreq e*v:ℝ):ℂ))
  have xpos {p : ℕ} (hp : 0<p) (hp' : p≤⌊Real.exp (D*L)⌋₊) : 0≤x p ∧ x p+ε≤1 := by
    have hl := (Real.log_le_log (Nat.cast_pos.mpr hp) ((Nat.cast_le.mpr hp').trans
      (Nat.floor_le (Real.exp_pos _).le))).trans_eq (Real.log_exp _)
    have hDP : 2*(D*L)≤P := (le_div_iff₀ hc).mpr (by
      linarith only [mul_le_mul_of_nonneg_right hscale hL.le])
    have hx : x p≤1/2 := (div_le_iff₀ hP).mpr (by linarith only [hl,hDP])
    exact ⟨div_nonneg (Real.log_natCast_nonneg _) hP.le,by linarith only [hx,hε2]⟩
  let m (i : Fin r) : ℤ := (M:ℤ)*i.val
  have hm : Function.Injective m := by
    intro i j h
    apply Fin.ext
    have := mul_left_cancel₀ (show (M:ℤ)≠0 by exact_mod_cast hM.ne') h
    exact_mod_cast this
  have small (i : Fin r) : ε*abs (-2*Real.pi*(m i:ℝ))≤1/4 := by
    have hmi : (m i:ℝ)=(M:ℝ)*i.val := by simp [m]
    have hnon : 0≤(M:ℝ)*i.val := by positivity
    rw [hmi,abs_of_nonpos (by nlinarith only [mul_nonneg Real.pi_pos.le hnon])]
    dsimp only [ε]
    rw [one_div_mul_eq_div]
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    have hi : (i.val:ℝ)≤r := by exact_mod_cast i.isLt.le
    have h₁ := mul_le_mul_of_nonneg_right Real.pi_lt_four.le hnon
    have h₂ := mul_le_mul_of_nonneg_left hi hMr.le
    linarith only [h₁,h₂,hMr]
  have smneg (i : Fin r) : ε*abs (-2*Real.pi*((-m i:ℤ):ℝ))≤1/4 := by
    simpa only [Int.cast_neg,mul_neg,abs_neg] using small i
  have h := rectangle_bessel S (fun e => x e.1) (fun e => x e.2) b hε
    (fun e he => xpos (off_edge_geometry he).1 (off_edge_geometry he).2.1)
    (fun e he => xpos (off_edge_geometry he).2.2.1 (off_edge_geometry he).2.2.2.1)
    m (fun i => -m i) hm (neg_injective.comp hm) small smneg
  have tone (i : Fin r) (p : ℕ) : endpointTone (m i) (x p) = heightPhase (-Real.log p) (gridHeight c L i) := by
    unfold endpointTone heightPhase gridHeight x m P
    congr 1
    push_cast
    field_simp [show (M:ℂ)≠0 by exact_mod_cast hM.ne',show (L:ℂ)≠0 by exact_mod_cast hL.ne',
      show (c:ℂ)≠0 by exact_mod_cast hc.ne']
  have negtone (i : Fin r) (p : ℕ) : endpointTone (-m i) (x p) = conj (endpointTone (m i) (x p)) := by
    simp only [endpointTone,heightPhase,←Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal]
    congr 1; push_cast; ring
  have row (i j : Fin r) :
      (∑ e∈S,b e*endpointTone (-m j) (x e.2)*endpointTone (m i) (x e.1)) =
        edgeMatrix N D σ (fun i : Fin r => gridHeight c L i) w v i j := by
    refine sum_congr rfl fun e he => ?_
    change _=entryEdgeCoeff N D σ _ _ w e*_
    rw [entry_phase he,negtone,tone,tone]
    dsimp only [b]; ring
  simp_rw [row] at h
  have overlap (p q : ℕ) : endpointOverlap ε (x p) (x q)=ε*endpointTaper H (Real.log p-Real.log q) := by
    rw [←hPH]; exact scaled_overlap hP hε _ _
  simp_rw [overlap] at h
  have hle : (ε/2)^4*(∑ i,∑ j,‖edgeMatrix N D σ (fun i : Fin r => gridHeight c L i) w v i j‖^2)
      ≤ ε^2*localEdgeEnergy N D σ v H w := by
    apply h.trans_eq
    unfold localEdgeEnergy
    simp only [mul_sum]
    exact sum_congr rfl fun e _ => sum_congr rfl fun f _ => by dsimp only [b]; ring
  have hp : 0< (ε/2)^4 := by positivity
  apply (mul_le_mul_iff_right₀ hp).mp
  refine hle.trans_eq ?_
  dsimp only [ε]
  field_simp; ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.prime_rectangle_energy
#print axioms LiLiuRemoteSelberg.endpointTaper_off
