import RemoteUniformWindowMass
import RemoteBoxGapScale
import RemotePrimeRatioExpansion

noncomputable section
open Finset ConditionalGoldbach
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

def offHeightPrimes (N : ℕ) (D : ℝ) := (range (⌊Real.exp (D*Real.log N)⌋₊+1)).filter (largePrimeAt N)

def offHeightFreq (e : ℕ×ℕ) := Real.log e.2-Real.log e.1

def offHeightCoeff {r : ℕ} (N : ℕ) (D σ : ℝ) (t : Fin r → ℝ) (z : EuclideanSpace ℂ (Fin r))
    (w : ℕ → ℕ → ℝ) (e : ℕ×ℕ) : ℂ :=
  let f := longResidueCoeff (Real.exp (D*Real.log N)) (fun i => line σ (t i)) z
  if e.1≠e.2 then f e.1*conj (f e.2)*residueSign N e.1 e.2*(w e.1 e.2:ℂ) else 0

def offHeightSum {r : ℕ} (N : ℕ) (D σ : ℝ) (t : Fin r → ℝ) (z : EuclideanSpace ℂ (Fin r))
    (w : ℕ → ℕ → ℝ) (v : ℝ) : ℂ :=
  let S := offHeightPrimes N D
  ∑ e ∈ S ×ˢ S, offHeightCoeff N D σ t z w e * Complex.exp (Complex.I*((offHeightFreq e*v:ℝ):ℂ))

theorem offHeightSum_re {r : ℕ} (N : ℕ) (D σ : ℝ) (t : Fin r → ℝ) (z : EuclideanSpace ℂ (Fin r))
    (w : ℕ → ℕ → ℝ) (v : ℝ) : (offHeightSum N D σ t z w v).re =
      weightedPrimeOff N D (fun i => line σ (t i+v)) z w := by
  let X := Real.exp (D*Real.log N)
  let s (i : Fin r) := line σ (t i)
  let f := longResidueCoeff X s z
  let a (p : ℕ) := Complex.exp (Complex.I*((-v*Real.log p:ℝ):ℂ))
  have hrow {p : ℕ} (hp : 0<p) :
      longResidueCoeff X (fun i => line σ (t i+v)) z p = f p*a p := by
    dsimp only [f,s]
    rw [longResidueCoeff_equal_shift X σ _ z hp,longResidueCoeff_equal_shift X σ t z hp]
    have hs (i : Fin r) : Complex.exp (Complex.I*((-(t i+v)*Real.log p:ℝ):ℂ)) =
        Complex.exp (Complex.I*((-t i*Real.log p:ℝ):ℂ))*a p := by
      rw [show -(t i+v)*Real.log p = -t i*Real.log p + -v*Real.log p by ring,Complex.ofReal_add,mul_add,Complex.exp_add]
    simp_rw [hs,←mul_assoc]
    rw [←sum_mul,mul_assoc]
  have ha (p q : ℕ) : a p*conj (a q)=Complex.exp (Complex.I*((offHeightFreq (p,q)*v:ℝ):ℂ)) := by
    simp only [a,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,←Complex.exp_add,offHeightFreq]
    congr 1
    push_cast
    ring
  rw [offHeightSum,sum_product,Complex.re_sum]
  simp_rw [Complex.re_sum]
  apply sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
  have hp' := (show largePrimeAt N p from (mem_filter.mp hp).2).1.pos
  have hq' := (show largePrimeAt N q from (mem_filter.mp hq).2).1.pos
  by_cases h : p=q
  · simp [offHeightCoeff,h]
  · simp only [offHeightCoeff,ne_eq,h,not_false_eq_true,ite_true]
    have hreal (x : ℂ) (b : ℝ) : x.re*b = (x*(b:ℂ)).re := by simp [Complex.mul_re]
    rw [←ha,hrow hp',hrow hq',map_mul,hreal]
    congr 1
    change (f p*conj (f q)*residueSign N p q*(w p q:ℂ))*(a p*conj (a q)) = _
    ring

/-- An absolute envelope for the coefficients of the actual pair form.
It uses only the one-dimensional Mangoldt prefix bound. -/
theorem off_height_mass : ∃ C : ℝ, 0<C ∧ ∀ {N r : ℕ} {D σ : ℝ},
    1<Real.exp (D*Real.log N) → 0≤σ → ∀ (t : Fin r → ℝ) (z : EuclideanSpace ℂ (Fin r))
    (w : ℕ → ℕ → ℝ), (∀ p q, |w p q|≤1) → let S := offHeightPrimes N D
    (∑ e∈S ×ˢ S, ‖offHeightCoeff N D σ t z w e‖) ≤
      C*(r:ℝ)^2*Real.exp (D*Real.log N)*‖z‖^2 := by
  obtain ⟨C,hC,hpre⟩ := exists_mangoldt_sqrt_prefix_bound
  refine ⟨C^2,by positivity,?_⟩
  intro N r D σ hX hσ t z w hw S
  let X := Real.exp (D*Real.log N)
  let M := ⌊X⌋₊
  let f := longResidueCoeff X (fun i => line σ (t i)) z
  let Z := (r:ℝ)*‖z‖
  have hM : 1≤M := Nat.le_floor (by exact_mod_cast hX.le)
  have hpre' : ∑ p∈S, lowAmplitude p ≤ C*Real.sqrt M := by
    apply le_trans _ (hpre M hM)
    apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => lowAmplitude_nonneg p)
    intro p hp
    have h := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(show largePrimeAt N p from h.2).1.pos,Nat.le_of_lt_succ (mem_range.mp h.1)⟩
  have hf (p : ℕ) : ‖f p‖≤Z*lowAmplitude p := by
    rw [show f p = ∑ i,z i*longColumnCoeff X (line σ (t i)) p from synthesis_column ..]
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _i : Fin r, ‖z‖*lowAmplitude p := by
        apply sum_le_sum fun i _ => ?_
        rw [norm_mul]
        exact mul_le_mul (PiLp.norm_apply_le z i) (longColumnCoeff_norm_le hX
          (show 0≤(line σ (t i)).re by simpa [line] using hσ) p) (norm_nonneg _) (norm_nonneg _)
      _ = _ := by simp [Z,mul_assoc]
  have hcell (p q : ℕ) : ‖offHeightCoeff N D σ t z w (p,q)‖ ≤ Z*lowAmplitude p*(Z*lowAmplitude q) := by
    have hz : 0≤Z := by dsimp only [Z]; positivity
    have hsign : ‖residueSign N p q‖≤1 := by unfold residueSign; split_ifs <;> norm_num
    by_cases he : p=q
    · simp [offHeightCoeff,he,mul_nonneg (mul_nonneg hz (lowAmplitude_nonneg q)) (mul_nonneg hz (lowAmplitude_nonneg q))]
    · simp only [offHeightCoeff,ne_eq,he,not_false_eq_true,ite_true,norm_mul,Complex.norm_conj,
        Complex.norm_real,Real.norm_eq_abs]
      apply (mul_le_of_le_one_right (by positivity) (hw p q)).trans
      apply (mul_le_of_le_one_right (by positivity) hsign).trans
      exact mul_le_mul (hf p) (hf q) (norm_nonneg _) (mul_nonneg hz (lowAmplitude_nonneg _))
  rw [sum_product]
  apply (sum_le_sum (fun p _ => sum_le_sum (fun q _ => hcell p q))).trans
  have hsum : (∑ p∈S,∑ q∈S, Z*lowAmplitude p*(Z*lowAmplitude q)) = (Z*(∑ p∈S,lowAmplitude p))^2 := by
    rw [sq,mul_sum]
    simp only [mul_sum,sum_mul]
    apply sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    ring
  rw [hsum,mul_pow]
  have hb := pow_le_pow_left₀ (sum_nonneg (fun p _ => lowAmplitude_nonneg p)) hpre' 2
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] at hb
  calc
    _ ≤ Z^2*(C^2*M) := mul_le_mul_of_nonneg_left hb (sq_nonneg _)
    _ ≤ Z^2*(C^2*X) := by gcongr; exact Nat.floor_le (Real.exp_pos _).le
    _ = _ := by dsimp only [Z,X]; ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.offHeightSum_re
#print axioms LiLiuRemoteSelberg.off_height_mass
