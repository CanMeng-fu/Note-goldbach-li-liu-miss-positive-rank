import RemoteShiftWindowVariation

noncomputable section
open Finset
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

private theorem telescope (f : ℕ→ℝ) (J : ℕ) :
    (∑ j∈Icc 1 J,(f (j+1)-f j))=f (J+1)-f 1 := by
  induction J with
  | zero => simp
  | succ J ih => rw [sum_Icc_succ_top (by omega),ih]; ring

theorem shift_envelope_step_variation {N : ℕ} {δ ρ h : ℝ} (hL : 0<Real.log N) (hδ : 0<δ)
    (M p J : ℕ) :
    let W (j : ℕ) := shiftWindowEnvelope N M δ ρ h p (j*N+p)
    (∑ j∈Icc 1 J,|W (j+1)-W j|)≤2 := by
  intro W
  obtain ⟨lo,hi,hf,hlo,hhi,hl,hh⟩ := shift_window_envelope_shape (ρ:=ρ) (h:=h) hL hδ M p
  let x (j : ℕ) := j*N+p
  have hstep (j : ℕ) : x j≤x (j+1) := by dsimp only [x]; gcongr; omega
  have hrow (j : ℕ) : |W (j+1)-W j|≤(lo (x (j+1))-lo (x j))-(hi (x (j+1))-hi (x j)) := by
    let y := x (j+1)
    let b := x j
    have h₁ : 0≤lo y-lo b := sub_nonneg.mpr (hlo (hstep j))
    have h₂ : hi y-hi b≤0 := sub_nonpos.mpr (hhi (hstep j))
    change |shiftWindowEnvelope N M δ ρ h p y-shiftWindowEnvelope N M δ ρ h p b|≤_
    rw [hf,hf,show lo y*hi y-lo b*hi b=(lo y-lo b)*hi y+lo b*(hi y-hi b) by ring]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg h₁,abs_of_nonneg (hh y).1,abs_of_nonneg (hl b).1,abs_of_nonpos h₂]
    have h₃ := mul_le_of_le_one_right h₁ (hh y).2
    have h₄ := mul_le_of_le_one_left (neg_nonneg.mpr h₂) (hl b).2
    linarith only [h₃,h₄]
  apply (sum_le_sum (fun j _ => hrow j)).trans
  rw [sum_sub_distrib,telescope (fun j => lo (x j)),telescope (fun j => hi (x j))]
  linarith only [(hl (x (J+1))).2,(hl (x 1)).1,(hh (x 1)).2,(hh (x (J+1))).1]

/-- The actual one-sided sequence of midpoint coefficients may be tested
against any signed sequence with uniformly bounded prefixes. -/
theorem reflected_abel_bound {J : ℕ} {B M V : ℝ} (d : ℕ→ℝ) (W : ℕ→ℝ) (F : ℕ→ℂ)
    (hB : 0≤B) (hp : ∀ j, |∑ i∈Icc 1 j,d i|≤B) (hW : ∀ j,|W j|≤1)
    (hM : 0≤M) (hm : ∀ j∈Icc 1 (J+1),‖F j‖≤M)
    (hvar : (∑ j∈Icc 1 J,|W (j+1)-W j|)≤2)
    (hF : (∑ j∈Icc 1 J,‖F (j+1)-F j‖)≤V) :
    ‖∑ j∈Icc 1 (J+1),(d j:ℂ)*(W j:ℂ)*conj (F j)‖≤B*(3*M+V) := by
  let P (j : ℕ) : ℝ := ∑ i∈Icc 1 j,d i
  let G (j : ℕ) := (W j:ℂ)*conj (F j)
  have hsum (n : ℕ) : (∑ j∈Icc 1 (n+1),(d j:ℂ)*G j) =
      (P (n+1):ℂ)*G (n+1) - ∑ j∈Icc 1 n,(P j:ℂ)*(G (j+1)-G j) := by
    induction n with
    | zero => simp [P]
    | succ n ih =>
      rw [sum_Icc_succ_top (by omega),ih,sum_Icc_succ_top (by omega)]
      have hP : P (n+1+1)=P (n+1)+d (n+1+1) := sum_Icc_succ_top (by omega) _
      rw [hP,Complex.ofReal_add]; ring
  have hm' : ‖G (J+1)‖≤M := by
    dsimp only [G]
    rw [norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hW _)).trans (hm _ (mem_Icc.mpr ⟨by omega,le_rfl⟩))
  have hstep (j : ℕ) (hj : j∈Icc 1 J) : ‖G (j+1)-G j‖≤M*|W (j+1)-W j|+‖F (j+1)-F j‖ := by
    have hid : G (j+1)-G j = ((W (j+1)-W j:ℝ):ℂ)*conj (F j)+(W (j+1):ℂ)*conj (F (j+1)-F j) := by
      simp only [G,Complex.ofReal_sub,map_sub]; ring
    rw [hid]; apply (norm_add_le ..).trans
    simp only [norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add ((mul_le_mul_of_nonneg_left (hm _ (mem_Icc.mpr ⟨(mem_Icc.mp hj).1,by have := (mem_Icc.mp hj).2; omega⟩))
      (abs_nonneg _)).trans_eq (mul_comm ..)) (mul_le_of_le_one_left (norm_nonneg _) (hW _))
  have hG : (∑ j∈Icc 1 J,‖G (j+1)-G j‖)≤2*M+V := by
    apply (sum_le_sum hstep).trans
    rw [sum_add_distrib,←mul_sum]
    linarith only [mul_le_mul_of_nonneg_left hvar hM,hF]
  simp only [mul_assoc]
  change ‖∑ j∈Icc 1 (J+1),(d j:ℂ)*G j‖≤_
  rw [hsum]
  apply (norm_sub_le ..).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have h₁ := mul_le_mul (hp (J+1)) hm' (norm_nonneg _) hB
  have h₂ : ‖∑ j∈Icc 1 J,(P j:ℂ)*(G (j+1)-G j)‖≤B*(2*M+V) := by
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ j∈Icc 1 J,B*‖G (j+1)-G j‖ := by
        apply sum_le_sum fun j _ => ?_
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hp j) (norm_nonneg _)
      _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left hG hB
  change |P (J+1)| * ‖G (J+1)‖≤B*M at h₁
  linarith only [h₁,h₂]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.shift_envelope_step_variation
#print axioms LiLiuRemoteSelberg.reflected_abel_bound
