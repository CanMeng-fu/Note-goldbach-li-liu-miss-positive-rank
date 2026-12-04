import RemotePrefixEntry

noncomputable section
open Finset Set MeasureTheory ConditionalGoldbach GoldbachSpectral435.PhysicalTests
open LiLiuRemoteSamples
namespace LiLiuRemotePrefix

def translatedDifference (N d : ℕ) (g : ℝ→ℝ) (u : ℝ) :=
  ∑ j ∈ range (2*d), singularSeries ((j+1)*N) *
    (g (u+((j+1:ℕ):ℝ)/d)-g (u+(j:ℝ)/d))

private theorem shifted_integral (f g : ℝ→ℝ) (s : ℝ) :
    (∫ t : ℝ,g t*f (t-s))=∫ t : ℝ,f t*g (t+s) := by
  rw [←integral_add_right_eq_self (fun t : ℝ => g t*f (t-s)) s]
  simp only [add_sub_cancel_right,mul_comm]

private theorem integrable_product {f g : ℝ→ℝ} (hf : FiniteModelWeight f)
    (hg : FiniteModelWeight g) (h : ℝ→ℝ) (hh : Continuous h) :
    Integrable (fun t => f t*g (h t)) := by
  exact (hf.continuous.mul (hg.continuous.comp hh)).integrable_of_hasCompactSupport hf.hasCompactSupport.mul_right

/-- Central reflection converts the full continuous mixed model to consecutive
differences of translates of the far profile. -/
theorem mixedModel_eq_translatedDifference {N d : ℕ} (hd : 0<d) {f g : ℝ→ℝ}
    (hf : FiniteModelWeight f) (hg : FiniteModelWeight g) (href : ∀ u,f (1-u)=f u) :
    mixedModel N d (inflate d f) g=∫ t : ℝ,inflate d f t*translatedDifference N d g t := by
  let F := inflate (d:ℝ) f
  let c (j : ℕ) := (j:ℝ)/d
  let a (j : ℕ) := singularSeries ((j+1)*N)
  let P (j : ℕ) (t : ℝ) := g t*F (t-c j)
  let Q (j : ℕ) (t : ℝ) := F t*g (t+c j)
  have hF := inflated (show 1≤(d:ℝ) by exact_mod_cast hd) hf
  have hP (j : ℕ) : Integrable (P j) := integrable_product hg hF _ (continuous_id.sub continuous_const)
  have hQ (j : ℕ) : Integrable (Q j) := integrable_product hF hg _ (continuous_id.add continuous_const)
  have hr : 0<(d:ℝ) := by exact_mod_cast hd
  have hrfl (j : ℕ) (t : ℝ) : F (c (j+1)-t)=F (t-c j) := by
    dsimp only [F,inflate,c]
    rw [show (d:ℝ)*(((j+1:ℕ):ℝ)/d-t)=1-(d:ℝ)*(t-(j:ℝ)/d) by push_cast; field_simp; ring,href]
  have hz (j : ℕ) (t : ℝ) (ht : g t≠0) : F (t+c (j+1))=0 := by
    have hpos := (hg.mem_support_unit ht).1
    have hge : 1≤(d:ℝ)*(t+c (j+1)) := by
      dsimp only [c]; rw [mul_add,mul_div_cancel₀ _ hr.ne']; push_cast
      linarith [mul_pos hr hpos, Nat.cast_nonneg (α:=ℝ) j]
    have he : f ((d:ℝ)*(t+c (j+1)))=0 := by
      by_contra hh
      exact (not_lt_of_ge hge) (hf.mem_support_unit hh).2
    simp [F,inflate,he]
  have he (t : ℝ) : g t*modelRow N d F t=∑ j∈range (2*d), a j*(P (j+1) t-P j t) := by
    unfold modelRow; rw [mul_sum]
    apply sum_congr rfl
    intro j _
    change g t*(a j*(F (t-c (j+1))+F (t+c (j+1))-F (c (j+1)-t)))=_
    rw [hrfl]
    by_cases ht : g t=0
    · simp [P,ht]
    · rw [hz j t ht]; dsimp [P]; ring
  have he' (t : ℝ) : F t*translatedDifference N d g t=∑ j∈range (2*d), a j*(Q (j+1) t-Q j t) := by
    unfold translatedDifference; rw [mul_sum]
    apply sum_congr rfl
    intro j _
    dsimp [Q,c,a]; ring
  change mixedModel N d F g=∫ t : ℝ,F t*translatedDifference N d g t
  rw [mixedModel_eq_row N d hF hg]
  change (∫ t : ℝ,g t*modelRow N d F t)=∫ t : ℝ,F t*translatedDifference N d g t
  rw [show (fun t : ℝ => g t*modelRow N d F t)=_ from funext he,show (fun t : ℝ => F t*translatedDifference N d g t)=_ from funext he']
  rw [integral_finsetSum (f:=fun j t => a j*(P (j+1) t-P j t)) _ (fun j _ => ((hP (j+1)).sub (hP j)).const_mul (a j)),
      integral_finsetSum (f:=fun j t => a j*(Q (j+1) t-Q j t)) _ (fun j _ => ((hQ (j+1)).sub (hQ j)).const_mul (a j))]
  apply sum_congr rfl
  intro j _
  rw [integral_const_mul,integral_const_mul,integral_sub (hP (j+1)) (hP j),integral_sub (hQ (j+1)) (hQ j),
    show (∫ t : ℝ,P (j+1) t)=∫ t : ℝ,Q (j+1) t from shifted_integral F g _,show (∫ t : ℝ,P j t)=∫ t : ℝ,Q j t from shifted_integral F g _]

def prefixWindow (M A h : ℕ) (t : ℝ) := Real.smoothTransition ((M:ℝ)*t-A+1)-
    Real.smoothTransition ((M:ℝ)*t-A-h+1)

theorem sum_nodeHat_eq_window (M A h : ℕ) (t : ℝ) :
    ∑ i∈range h,nodeHat M (A+i) t=prefixWindow M A h t := by
  let U (j : ℕ) := Real.smoothTransition ((M:ℝ)*t-A-j+1)
  have term (j : ℕ) : nodeHat M (A+j) t=-(U (j+1)-U j) := by
    dsimp [nodeHat,U]; push_cast
    rw [show (M:ℝ)*t-A-((j:ℝ)+1)+1=(M:ℝ)*t-(A+j) by ring,
      show (M:ℝ)*t-A-j+1=(M:ℝ)*t-(A+j)+1 by ring]; ring
  simp_rw [term]
  rw [sum_neg_distrib,sum_range_sub]
  simp [U,prefixWindow]

/-- The sum of the absolute first differences of a prefix of cardinal hats is
at most two, even when the prefix spans many residue periods. -/
theorem window_difference_bound {N d : ℕ} (hd : 0<d) (M A h : ℕ) {S : ℝ} (hS : 0≤S)
    (hs : ∀ j∈range (2*d),|singularSeries ((j+1)*N)|≤S) (u : ℝ) :
    |translatedDifference N d (prefixWindow M A h) u|≤2*S := by
  let c (j : ℕ) := u+(j:ℝ)/d
  let T (v : ℝ) (j : ℕ) := Real.smoothTransition ((M:ℝ)*c j-v+1)
  have inc (v : ℝ) (j : ℕ) : T v j≤T v (j+1) := by
    apply Real.smoothTransition.monotone
    dsimp [c]; gcongr; exact_mod_cast Nat.le_succ j
  have mass (v : ℝ) : ∑ j∈range (2*d),(T v (j+1)-T v j)≤1 := by
    rw [sum_range_sub]; exact sub_le_self _ (Real.smoothTransition.nonneg _) |>.trans (Real.smoothTransition.le_one _)
  let b := (A:ℝ)+h
  have hh (j : ℕ) : prefixWindow M A h (c j)=T A j-T b j := by
    dsimp [prefixWindow,T,b]; rw [sub_sub]
  let E (j : ℕ) := (T A (j+1)-T A j)+(T b (j+1)-T b j)
  have step (j : ℕ) : |prefixWindow M A h (c (j+1))-prefixWindow M A h (c j)|≤E j := by
    rw [hh,hh,show T A (j+1)-T b (j+1)-(T A j-T b j)=(T A (j+1)-T A j)-(T b (j+1)-T b j) by ring]
    simpa [E,abs_of_nonneg (sub_nonneg.mpr (inc _ _))] using abs_sub (T A (j+1)-T A j) (T b (j+1)-T b j)
  unfold translatedDifference
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ j∈range (2*d),S*E j := by
      refine sum_le_sum (fun j hj => ?_); rw [abs_mul]
      exact mul_le_mul (hs j hj) (step j) (abs_nonneg _) hS
    _ = S*((∑ j∈range (2*d),(T A (j+1)-T A j))+(∑ j∈range (2*d),(T b (j+1)-T b j))) := by
      rw [←mul_sum]; simp only [E,sum_add_distrib]
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left (add_le_add (mass A) (mass b)) hS]

private theorem translatedDifference_continuous (N d : ℕ) {g : ℝ→ℝ} (hg : Continuous g) :
    Continuous (translatedDifference N d g) := by
  unfold translatedDifference
  exact continuous_finsetSum _ fun j _ => continuous_const.mul ((hg.comp (continuous_id.add continuous_const)).sub (hg.comp (continuous_id.add continuous_const)))

/-- Uniform bound for the scaled sum of the continuous errors over any
consecutive set of admissible nodes. It has no dependence on window length. -/
theorem prefix_model_sum {N d A h : ℕ} (_hn : 0<N) (hd : 0<d) (hA : 1<A) (hend : A+h<d*N)
    {f : ℝ→ℝ} (hf : FiniteModelWeight f) (href : ∀ u,f (1-u)=f u) {S : ℝ} (hS : 0≤S)
    (hs : ∀ j∈range (2*d),|singularSeries ((j+1)*N)|≤S) :
    Real.sqrt (d*N:ℕ)*|∑ i∈range h,mixedModel N d (inflate d f) (nodeHat (d*N) (A+i))|≤
      2*S*Real.sqrt N*(∫ t : ℝ,|f t|) := by
  let M := d*N
  let F := inflate (d:ℝ) f
  let H (i : ℕ) := nodeHat M (A+i)
  let D (i : ℕ) := translatedDifference N d (H i)
  have hF := inflated (show 1≤(d:ℝ) by exact_mod_cast hd) hf
  have w (i : ℕ) (hi : i∈range h) : FiniteModelWeight (H i) := by
    have := mem_range.mp hi
    exact hat_allowed (by omega) (by dsimp [M]; omega)
  have hI (i : ℕ) (hi : i∈range h) : Integrable (fun t => F t * D i t) :=
    (hF.continuous.mul (translatedDifference_continuous N d (w i hi).continuous)).integrable_of_hasCompactSupport hF.hasCompactSupport.mul_right
  have hsum (u : ℝ) : ∑ i∈range h,D i u=translatedDifference N d (prefixWindow M A h) u := by
    dsimp only [D,translatedDifference]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    simp only [←mul_sum,sum_sub_distrib,H,sum_nodeHat_eq_window]
  have he : (∑ i∈range h,mixedModel N d F (H i))=∫ t : ℝ,F t*translatedDifference N d (prefixWindow M A h) t := by
    calc
      _ = ∑ i∈range h,∫ t : ℝ,F t*D i t := sum_congr rfl fun i hi => mixedModel_eq_translatedDifference hd hf (w i hi) href
      _ = ∫ t : ℝ,∑ i∈range h,F t*D i t := (integral_finsetSum _ hI).symm
      _ = _ := by simp_rw [←mul_sum,hsum]
  have habs : Integrable (fun t : ℝ => |F t|) := (hF.continuous.integrable_of_hasCompactSupport hF.hasCompactSupport).norm
  have hi := MeasureTheory.norm_integral_le_of_norm_le (f:=fun t : ℝ => F t*translatedDifference N d (prefixWindow M A h) t)
    (habs.const_mul (2*S)) (Filter.Eventually.of_forall fun t => show |F t*translatedDifference N d (prefixWindow M A h) t|≤2*S*|F t| by
      rw [abs_mul,mul_comm (2*S)]
      exact mul_le_mul_of_nonneg_left (window_difference_bound hd M A h hS hs t) (abs_nonneg _))
  simp only [integral_const_mul,Real.norm_eq_abs] at hi
  change Real.sqrt M*|∑ i∈range h,mixedModel N d F (H i)|≤_
  rw [he]
  apply (mul_le_mul_of_nonneg_left hi (Real.sqrt_nonneg _)).trans_eq
  have hrad : 0<(d:ℝ) := by exact_mod_cast hd
  have hmass : (∫ t : ℝ,|F t|)=Real.sqrt d*(d:ℝ)⁻¹*(∫ t : ℝ,|f t|) := by
    simp only [F,inflate,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),integral_const_mul]
    rw [Measure.integral_comp_mul_left (fun t : ℝ => |f t|) (d:ℝ)]
    simp only [abs_of_nonneg (inv_nonneg.mpr hrad.le),smul_eq_mul]; ring
  rw [hmass,show Real.sqrt M=Real.sqrt d*Real.sqrt N by simp [M,Real.sqrt_mul (Nat.cast_nonneg d)]]
  have hd2 := Real.sq_sqrt hrad.le
  calc
    _ = (Real.sqrt d^2*(d:ℝ)⁻¹)*(2*S*Real.sqrt N*(∫ t : ℝ,|f t|)) := by ring
    _ = _ := by rw [hd2,mul_inv_cancel₀ hrad.ne',one_mul]

end LiLiuRemotePrefix
#print axioms LiLiuRemotePrefix.mixedModel_eq_translatedDifference
#print axioms LiLiuRemotePrefix.sum_nodeHat_eq_window
#print axioms LiLiuRemotePrefix.window_difference_bound
#print axioms LiLiuRemotePrefix.prefix_model_sum
