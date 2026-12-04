import RemotePrimeContrastRank
import RemotePrimeShellClasses

noncomputable section
open Finset ConditionalGoldbach ArithmeticFunction
namespace LiLiuRemotePrefix

/-- Total Mangoldt mass of higher powers in the actual window. -/
def windowPowerMass (A m : ℕ) : ℝ :=
  ∑ i∈range m,if ¬(A+i).Prime then mangoldt (A+i) else 0

theorem windowPowerMass_le (A m M : ℕ) (hA : 0<A) (hend : A+m ≤ M+1) :
    windowPowerMass A m ≤ Chebyshev.psi M-Chebyshev.theta M := by
  let S := (range m).image (fun i : ℕ => A+i)
  have hS : S⊆Ioc 0 M := by
    rintro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have := mem_range.mp hi
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast,sum_filter]
  change (∑ i∈range m,if ¬(A+i).Prime then mangoldt (A+i) else 0) ≤ _
  have he : (∑ j∈S,if ¬j.Prime then mangoldt j else 0) =
      ∑ i∈range m,if ¬(A+i).Prime then mangoldt (A+i) else 0 :=
    sum_image (fun _ _ _ _ h => Nat.add_left_cancel h)
  rw [←he]
  exact sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by split_ifs <;> first | exact vonMangoldt_nonneg | exact le_rfl)

/-- Removing powers costs their total mass times the tent height in the
Euclidean norm of all block contrasts together, for odd or arbitrary b. -/
theorem contrast_power_distance {N A h n : ℕ} [NeZero N] (hh : 0<h) (b : ZMod N→ℝ) :
    let m := n*(2*h)
    let u (a : Fin n) := primeContrast h n a (shellWeight N A b)
    let v (a : Fin n) := primeContrast h n a (primeShellWeight N A b)
    ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n))-WithLp.toLp 2 v‖ ≤ 
      (h:ℝ)*windowPowerMass A m*Real.sqrt (∑ r,b r^2) := by
  classical
  intro m u v
  let B := ∑ r,b r^2
  let p (i : ℕ) := if ¬(A+i).Prime then mangoldt (A+i) else 0
  let w := shellWeight N A b
  let t := primeShellWeight N A b
  let col (i : ℕ) := (WithLp.toLp 2 (fun a : Fin n => tentWeight h n a i) : EuclideanSpace ℝ (Fin n))
  have heq : (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin n))-WithLp.toLp 2 v =
      ∑ i∈range m,(w i-t i) • col i := by
    apply PiLp.ext
    intro a
    change u a-v a=WithLp.ofLp (∑ i∈range m,(w i-t i) • col i) a
    rw [WithLp.ofLp_sum,Finset.sum_apply]
    change u a-v a=∑ i∈range m,(w i-t i)*tentWeight h n a i
    dsimp only [u,v,primeContrast,w,t,m,tentWeight]
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    ring
  have hcol (i : ℕ) : ‖col i‖ ≤ (h:ℝ) := by
    apply (sq_le_sq₀ (norm_nonneg _) (Nat.cast_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [col,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs] using tent_column_square hh (n:=n) i
  have hw (i : ℕ) : |w i-t i| ≤ p i*Real.sqrt B := by
    let a : ZMod N := ((A+i:ℕ):ZMod N)
    have hb : |b a| ≤ Real.sqrt B := by
      rw [←Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (single_le_sum (fun v _ => sq_nonneg (b v)) (mem_univ a))
    have hB : 0 ≤ Real.sqrt B := Real.sqrt_nonneg _
    by_cases hp : (A+i).Prime
    · simp [w,t,p,shellWeight,primeShellWeight,hp,mangoldt,ArithmeticFunction.vonMangoldt_apply_prime hp]
    · by_cases hc : (A+i).Coprime N
      · change |(if (A+i).Coprime N then mangoldt (A+i)*b a else 0)-
            (if (A+i).Coprime N ∧ (A+i).Prime then Real.log (A+i)*b a else 0)| ≤ p i*Real.sqrt B
        rw [ite_eq_left hc,ite_eq_right (fun h => hp h.2),sub_zero,abs_mul,
          abs_of_nonneg (vonMangoldt_nonneg : 0 ≤ mangoldt (A+i))]
        dsimp only [p]; rw [ite_eq_left hp]
        exact mul_le_mul_of_nonneg_left hb vonMangoldt_nonneg
      · simpa [w,t,p,shellWeight,primeShellWeight,hp,hc] using
          (mul_nonneg (vonMangoldt_nonneg : 0 ≤ mangoldt (A+i)) hB)
  rw [heq]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ i∈range m,(p i*Real.sqrt B)*(h:ℝ) := sum_le_sum fun i _ => by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul (hw i) (hcol i) (norm_nonneg _) ((abs_nonneg _).trans (hw i))
    _ = _ := by rw [←sum_mul,←sum_mul]; dsimp only [windowPowerMass,p,B]; ring

/-- Transfer the Rayleigh lower bound before passing to prefixes. The price
uses the height h and all blocks jointly, with no factor from the number
of prefix endpoints. -/
theorem variation_floor_of_power_mass {N A m h n : ℕ} [NeZero N] (hh : 0<h)
    (hlen : n*(2*h) ≤ m) {δ T : ℝ} (hδ : 0<δ) (hT : 0 ≤ T) (x : Fin n→ℝ)
    (hgram : δ*(∑ a,x a^2) ≤ ∑ v : ZMod N,(∑ a,x a*primeContrastRow N A h n a v)^2)
    (hmargin : Real.sqrt (((2*h:ℕ):ℝ)*T)+(h:ℝ)*windowPowerMass A (n*(2*h))<Real.sqrt δ) :
    let b (v : ZMod N) := ∑ a,x a*primeContrastRow N A h n a v
    let B := ∑ v,b v^2
    0<B → T*B<variation m (shellWeight N A b) := by
  intro b B hB
  let U : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun a => primeContrast h n a (shellWeight N A b))
  let V : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun a => primeContrast h n a (primeShellWeight N A b))
  let H : ℝ := (2*h:ℕ)
  have hH : 0<H := Nat.cast_pos.mpr (Nat.mul_pos (by decide : 0<2) hh)
  have hU : ‖U‖^2 ≤ H*variation m (shellWeight N A b) := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [U,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs] using block_contrasts_le_variation hh hlen (shellWeight N A b)
  have hV : δ*B ≤ ‖V‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa only [V,PiLp.toLp_apply,Real.norm_eq_abs,sq_abs] using prime_contrast_direction_energy univ hδ x hgram
  have herr := contrast_power_distance (A:=A) (n:=n) hh b
  change ‖U-V‖ ≤ (h:ℝ)*windowPowerMass A (n*(2*h))*Real.sqrt B at herr
  have hs := Real.sqrt_le_sqrt hV
  rw [Real.sqrt_mul hδ.le,Real.sqrt_sq (norm_nonneg _)] at hs
  have hgap := mul_lt_mul_of_pos_right hmargin (Real.sqrt_pos.mpr hB)
  have htri : ‖V‖ ≤ ‖U‖+‖U-V‖ := by simpa only [sub_sub_cancel] using norm_sub_le U (U-V)
  have hstrict : Real.sqrt (H*T)*Real.sqrt B<‖U‖ := by
    change (Real.sqrt (H*T)+_)*Real.sqrt B<_ at hgap
    rw [add_mul] at hgap
    linarith only [herr,hs,hgap,htri]
  have hsq := pow_lt_pow_left₀ hstrict (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (by decide : 2≠0)
  rw [mul_pow,Real.sq_sqrt (mul_nonneg hH.le hT),Real.sq_sqrt hB.le,mul_assoc] at hsq
  exact (mul_lt_mul_iff_right₀ hH).mp (hsq.trans_le hU)

end LiLiuRemotePrefix
#print axioms LiLiuRemotePrefix.windowPowerMass_le
#print axioms LiLiuRemotePrefix.contrast_power_distance
#print axioms LiLiuRemotePrefix.variation_floor_of_power_mass
