import RemoteModelFiniteDefect
import RemoteModelPoleGram
import RemoteModelCutScale
import RemoteSelbergQuadraticError

noncomputable section
open Finset Filter Complex Matrix ConditionalGoldbach
open scoped ComplexConjugate ComplexOrder Topology

namespace LiLiuRemoteSelberg

def negativeModelGram {r : ℕ} (B : Matrix (Fin r) (Fin r) ℂ) (c L : ℝ) :
    Matrix (Fin r) (Fin r) ℂ := fun i j =>
  B i j * (-riemannZeta (1-(gridPoint c L i + conj (gridPoint c L j))))

/-- The negative zeta factor in the actual model is positive on almost all
grid directions even after entrywise multiplication by any positive Euler Gram. -/
theorem eventually_negativeModelGram_lower {c θ : ℝ} (hc : 0 < c) (hθ : 0 < θ) :
    ∀ᶠ N : ℕ in atTop, ∀ (r : ℕ), (r:ℝ) ≤ 2*(Real.log N)^2 →
      ∀ (B : Matrix (Fin r) (Fin r) ℂ) {b : ℝ}, B.PosSemidef → 0 < b →
      (∀ i, B i i = (b:ℂ)) → ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
        (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W):ℝ) ≤ (r:ℝ)*θ ∧
        ∀ z ∈ W, b*(Real.exp (-2)/(2*c))*Real.log N*‖z‖^2 ≤
          (∑ i, ∑ j, z i*conj (z j)*negativeModelGram B c (Real.log N) i j).re := by
  let e := Real.exp (-2)/(4*c)
  have he : 0 < e := by dsimp [e]; positivity
  filter_upwards [eventually_model_cut_scale hc (mul_pos hθ he) he,
    eventually_ge_atTop (2:ℕ)] with N hcut hn
  let L := Real.log (N:ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  obtain ⟨Y,hY,hsmall,hrem⟩ := hcut
  intro r hr B b hB hb hdiag
  by_cases hr0 : r=0
  · subst r
    refine ⟨⊤,?_,?_⟩
    · have hh := (⊤ : Submodule ℂ (EuclideanSpace ℂ (Fin 0))).finrank_quotient_add_finrank
      simp only [finrank_euclideanSpace_fin, Nat.add_eq_zero_iff] at hh
      simp [hh.1]
    intro z _
    rw [show z=0 from Subsingleton.elim ..]
    simp
  have hr' : 0 < (r:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr0
  let s (j : Fin r) := gridPoint c L j
  let M := negativeModelGram B c L
  let F := finiteDefect B s Y
  let P := poleGram B c L Y
  let Q (A : Matrix (Fin r) (Fin r) ℂ) (z : EuclideanSpace ℂ (Fin r)) :=
    (∑ i, ∑ j, z i * conj (z j) * A i j).re
  have hs (i : Fin r) : (s i).re = c/L := by simp [s,gridPoint,line]
  obtain ⟨W,hcod,hW⟩ := psd_trace_subspace F (finiteDefect_posSemidef B hB s Y)
    (show 0 < b*e*L by positivity)
  refine ⟨W,?_,?_⟩
  · rw [show F.trace.re = _ from finiteDefect_trace B s Y hdiag hs] at hcod
    have hnorm : (∑ n ∈ Icc 1 Y, (n:ℝ)^(-1+2*(c/L))) ≤ θ*e*L := by
      simpa only [mul_div_assoc] using hsmall
    have h := mul_le_mul_of_nonneg_left hnorm (show 0 ≤ (r:ℝ)*b by positivity)
    apply (mul_le_mul_iff_left₀ (show 0<b*e*L by positivity)).mp
    linarith only [hcod,h]
  · intro z hz
    have herr (i j : Fin r) : ‖M i j-(P-F) i j‖ ≤ b*(e*L/(r:ℝ)) := by
      let w := s i+conj (s j)
      have h := hrem r hr i j
      have h' : ‖-riemannZeta (1-w)-negativeZetaCut Y w‖ ≤ e*L/(r:ℝ) := by
        apply (le_div_iff₀ hr').mpr
        linarith only [h]
      have heq : M i j-(P-F) i j = B i j*(-riemannZeta (1-w)-negativeZetaCut Y w) := by
        simp only [M,P,F,negativeModelGram,poleGram,finiteDefect,Matrix.sub_apply,w,s,
          negativeZetaCut,← add_assoc]
        ring
      rw [heq,norm_mul]
      exact mul_le_mul (psd_entry_norm_le_diag B hB hdiag hb i j) h' (norm_nonneg _) hb.le
    have herrQ := quadratic_entry_error_le M (P-F) (show 0≤b*(e*L/(r:ℝ)) by positivity) herr z
    change |Q M z-Q (P-F) z| ≤ _ at herrQ
    have sub : Q (P-F) z = Q P z-Q F z := by
      simp only [Q,Matrix.sub_apply,mul_sub,sum_sub_distrib,Complex.sub_re]
    rw [sub,show (r:ℝ)*(b*(e*L/(r:ℝ)))=b*e*L by field_simp] at herrQ
    have h₁ : b*((L/c)*Real.exp (-2))*‖z‖^2 ≤ Q P z :=
      poleGram_lower B hB hdiag hc hL (by omega : 1≤Y) z
    have h₂ : Q F z ≤ b*e*L*‖z‖^2 := hW z hz
    change b*(Real.exp (-2)/(2*c))*L*‖z‖^2 ≤ Q M z
    have h₃ := (abs_le.mp herrQ).1
    rw [show b*((L/c)*Real.exp (-2))*‖z‖^2 = 4*(b*e*L*‖z‖^2) by dsimp [e]; field_simp] at h₁
    rw [show b*(Real.exp (-2)/(2*c))*L*‖z‖^2 = 2*(b*e*L*‖z‖^2) by dsimp [e]; field_simp; ring]
    linarith only [h₁,h₂,h₃]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_negativeModelGram_lower
