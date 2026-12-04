import RemoteGrhWeightedCutoff

noncomputable section
open Finset ConditionalGoldbach Complex LiLiuRemoteRiesz LiLiuRemotePole
namespace LiLiuRemoteSelberg

def sharpCriticalPrefix {N : ℕ} (χ : Character N) (m : ℕ) (t : ℝ) :=
  ∑ n∈Icc 1 m,shiftedCoeff χ (line 0 t) n

theorem three_riesz_exact {u : ℝ} (hu : u∈Set.Icc (0:ℝ) 1) :
    rieszWeight u-8*rieszWeight (u/2)+9*rieszWeight (u/3)=2 := by
  have h₂ : u/2∈Set.Icc (0:ℝ) 1 := ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have h₃ : u/3∈Set.Icc (0:ℝ) 1 := ⟨by linarith [hu.1],by linarith [hu.2]⟩
  simp only [rieszWeight,Set.indicator_of_mem hu,Set.indicator_of_mem h₂,Set.indicator_of_mem h₃,Complex.ofReal_div,Complex.ofReal_ofNat]; ring

theorem sharp_prefix_three_weights {N m : ℕ} (χ : Character N) (t : ℝ) (hm : 0 < m) :
    (2:ℂ)*sharpCriticalPrefix χ m t=weightedCriticalPrefix χ m t m-
      8*weightedCriticalPrefix χ (2*m) t m+9*weightedCriticalPrefix χ (3*m) t m := by
  simp only [sharpCriticalPrefix,weightedCriticalPrefix,mul_sum,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl fun n hn => ?_
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hh := three_riesz_exact (show (n:ℝ)/m∈Set.Icc (0:ℝ) 1 from
    ⟨by positivity,(div_le_one hm').mpr (Nat.cast_le.mpr (mem_Icc.mp hn).2)⟩)
  rw [show (n:ℝ)/m/2=n/(2*(m:ℝ)) by ring,show (n:ℝ)/m/3=n/(3*(m:ℝ)) by ring] at hh
  linear_combination -(shiftedCoeff χ (line 0 t) n)*hh

/-- A true, unsmoothed Mangoldt prefix on the critical line for each
nonprincipal character. The large support of the second factor enters
only via the logarithmic Perron cost and the explicit inverse-height error. -/
theorem grh_sharp_critical_prefix {N m : ℕ} [NeZero N] (hN : 4≤N) (hg : GRH N) (χ : Character N)
    (hχ : χ≠1) (hm : 2 ≤ m) {δ H : ℝ} (hd : 0<δ) (hd' : δ≤1/8) (hH : 0<H) (t : ℝ) :
    let x := (m:ℝ)+1/2
    let c := 2*δ
    let B := (112/δ^2+4*7168/Real.pi/δ^3)*(Real.log (34*((N:ℝ)*(|t|+H+2)))+1)
    ‖sharpCriticalPrefix χ m t‖≤9*((1/(2*Real.pi))*(2*x^c*B)*(2*Real.log ((c+H)/c))+
      (2*((3*m:ℕ)+1:ℝ)*x^c/(Real.pi*H))*((3*m:ℕ):ℝ)^2) := by
  intro x c B
  let A := (1/(2*Real.pi))*(2*x^c*B)*(2*Real.log ((c+H)/c))+
      (2*((3*m:ℕ)+1:ℝ)*x^c/(Real.pi*H))*((3*m:ℕ):ℝ)^2
  have hx : 0<x := by dsimp [x]; positivity
  have hb (X : ℕ) (hlo : m≤X) (hhi : X≤3*m) : ‖weightedCriticalPrefix χ X t m‖≤A := by
    apply (weighted_critical_prefix_le hN hg χ hχ (hm.trans hlo) hlo hd hd' hH t).trans
    dsimp only [A,x,c,B]
    gcongr
  have h₁ := hb m le_rfl (by omega)
  have h₂ := hb (2*m) (by omega) (by omega)
  have h₃ := hb (3*m) (by omega) le_rfl
  let f (d : ℝ) := weightedCriticalPrefix χ (d*m) t m
  have he := sharp_prefix_three_weights χ t (m:=m) (by omega)
  have htri := (norm_add_le (weightedCriticalPrefix χ m t m-8*f 2) (9*f 3)).trans
    (add_le_add (norm_sub_le (weightedCriticalPrefix χ m t m) (8*f 2)) le_rfl)
  dsimp only [f] at htri
  rw [←he,norm_mul,Complex.norm_ofNat,norm_mul,Complex.norm_ofNat,norm_mul,Complex.norm_ofNat] at htri
  simp only [Nat.cast_mul,Nat.cast_ofNat] at h₂ h₃
  change _≤9*A
  linarith only [htri,h₁,h₂,h₃]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.three_riesz_exact
#print axioms LiLiuRemoteSelberg.sharp_prefix_three_weights
#print axioms LiLiuRemoteSelberg.grh_sharp_critical_prefix
