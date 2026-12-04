import RemoteMixedForm

noncomputable section
open Finset MeasureTheory Set ConditionalGoldbach GoldbachSpectral435.FiniteDiscrepancy
open LiLiuRemoteSamples
namespace LiLiuRemotePrefix

private def corr (h k : ℝ→ℝ) (T : ℝ→ℝ) := ∫ t : ℝ,h t*k (T t)

private theorem corr_integrable {h k T : ℝ→ℝ} (hh : FiniteModelWeight h) (hk : FiniteModelWeight k)
    (hT : Continuous T) : Integrable (fun t => h t*k (T t)) := by
  apply (hh.continuous.mul (hk.continuous.comp hT)).integrable_of_hasCompactSupport
  exact hh.hasCompactSupport.mul_right

private theorem corr_polar {f g T : ℝ→ℝ} (hf : FiniteModelWeight f) (hg : FiniteModelWeight g)
    (hT : Continuous T) :
    corr (f+g) (f+g) T-corr (f-g) (f-g) T = 2*(corr f g T+corr g f T) := by
  let X (t : ℝ) := f t*f (T t)+g t*g (T t)
  let Y (t : ℝ) := f t*g (T t)+g t*f (T t)
  have hiX : Integrable X := (corr_integrable hf hf hT).add (corr_integrable hg hg hT)
  have hiY : Integrable Y := (corr_integrable hf hg hT).add (corr_integrable hg hf hT)
  have plus : corr (f+g) (f+g) T=∫ t : ℝ,X t+Y t := by
    apply integral_congr_ae
    filter_upwards [] with t; simp [X,Y]; ring
  have minus : corr (f-g) (f-g) T=∫ t : ℝ,X t-Y t := by
    apply integral_congr_ae
    filter_upwards [] with t; simp [X,Y]; ring
  rw [plus,minus,integral_add hiX hiY,integral_sub hiX hiY]
  have hy : (∫ t : ℝ,Y t)=corr f g T+corr g f T := integral_add (corr_integrable hf hg hT) (corr_integrable hg hf hT)
  rw [hy]; ring

private theorem signed_eq (f : ℝ→ℝ) (h0 : ∀ x≤0,f x=0) (s : ℝ) :
    signedConvolution f s=2*corr f f (fun x => x+s)-corr f f (fun x => s-x) := by
  have eqr (T : ℝ→ℝ) : (∫ x in Set.Ioi (0:ℝ),f x*f (T x))=corr f f T := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx; rw [h0 x (by simpa only [Set.mem_Ioi,not_lt] using hx),zero_mul]
  exact congrArg₂ (fun a b : ℝ => 2*a-b) (eqr _) (eqr _)

private theorem corr_reverse_add (f g : ℝ→ℝ) (s : ℝ) :
    corr f g (fun x => x+s)=corr g f (fun x => x-s) := by
  unfold corr
  rw [←integral_add_right_eq_self (fun x : ℝ => g x*f (x-s)) s]
  apply integral_congr_ae
  filter_upwards [] with x; simp [mul_comm]

private theorem corr_reverse_sub (f g : ℝ→ℝ) (s : ℝ) :
    corr f g (fun x => s-x)=corr g f (fun x => s-x) := by
  unfold corr
  rw [←integral_sub_left_eq_self (fun x : ℝ => g x*f (s-x)) volume s]
  apply integral_congr_ae
  filter_upwards [] with x; simp [mul_comm]

def modelRow (N d : ℕ) (f : ℝ→ℝ) (t : ℝ) :=
  ∑ j ∈ range (2*d),
    let s := ((j+1:ℕ):ℝ)/d
    singularSeries ((j+1)*N)*(f (t-s)+f (t+s)-f (s-t))

/-- Exact full model row acting on the same remote variable as the arithmetic
samples, including the relative signs and both translations. -/
theorem mixedModel_eq_row (N d : ℕ) {f g : ℝ→ℝ} (hf : FiniteModelWeight f) (hg : FiniteModelWeight g) :
    mixedModel N d f g=∫ t : ℝ,g t*modelRow N d f t := by
  let S (j : ℕ) := ((j+1:ℕ):ℝ)/d
  let W (j : ℕ) := singularSeries ((j+1)*N)
  let H (j : ℕ) (t : ℝ) := g t*f (t-S j)+g t*f (t+S j)-g t*f (S j-t)
  have hint (j : ℕ) : Integrable (H j) := ((corr_integrable hg hf (continuous_id.sub continuous_const)).add
    (corr_integrable hg hf (continuous_id.add continuous_const))).sub (corr_integrable hg hf (continuous_const.sub continuous_id))
  have pol (s : ℝ) : (signedConvolution (f+g) s - signedConvolution (f-g) s)/4 =
      corr g f (fun x => x-s)+corr g f (fun x => x+s)-corr g f (fun x => s-x) := by
    have hp := corr_polar (T:=fun x => x+s) hf hg (continuous_id.add (continuous_const : Continuous (fun _ : ℝ => s)))
    have hm := corr_polar (T:=fun x => s-x) hf hg ((continuous_const : Continuous (fun _ : ℝ => s)).sub continuous_id)
    change corr (f+g) (f+g) (fun x => x+s)-corr (f-g) (f-g) (fun x => x+s)=_ at hp
    change corr (f+g) (f+g) (fun x => s-x)-corr (f-g) (f-g) (fun x => s-x)=_ at hm
    rw [signed_eq (f+g) (fun x hx => by simp [hf.eq_zero_of_nonpos hx,hg.eq_zero_of_nonpos hx]),
      signed_eq (f-g) (fun x hx => by simp [hf.eq_zero_of_nonpos hx,hg.eq_zero_of_nonpos hx])]
    rw [corr_reverse_add f g s] at hp
    rw [corr_reverse_sub f g s] at hm
    linarith only [hp,hm]
  have hH (j : ℕ) : (∫ t : ℝ,H j t)=(signedConvolution (f+g) (S j)-signedConvolution (f-g) (S j))/4 := by
    rw [pol]
    unfold H corr
    have h1 := corr_integrable hg hf (continuous_id.sub (continuous_const : Continuous (fun _ : ℝ => S j)))
    have h2 := corr_integrable hg hf (continuous_id.add (continuous_const : Continuous (fun _ : ℝ => S j)))
    have h3 := corr_integrable hg hf ((continuous_const : Continuous (fun _ : ℝ => S j)).sub continuous_id)
    rw [integral_sub (f:=fun t => g t*f (t-S j)+g t*f (t+S j)) (g:=fun t => g t*f (S j-t)) (h1.add h2) h3,
      integral_add (f:=fun t => g t*f (t-S j)) (g:=fun t => g t*f (t+S j)) h1 h2]
  have hrow (t : ℝ) : g t*modelRow N d f t=∑ j∈range (2*d),W j*H j t := by
    unfold modelRow; rw [mul_sum]
    apply sum_congr rfl fun j _ => ?_
    dsimp [W,H,S]; ring
  simp_rw [hrow]
  rw [integral_finsetSum _ (fun j _ => (hint j).const_mul (W j))]
  simp_rw [integral_const_mul,hH]
  unfold mixedModel continuousModel
  simp only [Complex.re_sum,←Complex.ofReal_mul,Complex.ofReal_re]
  rw [←sum_sub_distrib,sum_div]
  apply sum_congr rfl fun j _ => ?_
  dsimp [W,S]; ring

private theorem unique_sum {s : Finset ℕ} {w q : ℕ→ℝ} {A B : ℝ} (hA : 0≤A) (hB : 0≤B)
    (hw : ∀ j∈s,|w j|≤A) (hq : ∀ j∈s,|q j|≤B)
    (hone : ∀ i∈s,∀ j∈s,q i≠0 → q j≠0 → i=j) :
    |∑ j∈s,w j*q j|≤A*B := by
  by_cases hn : ∃ i∈s,q i≠0
  · obtain ⟨i,hi,hn⟩ := hn
    rw [sum_eq_single_of_mem i hi (fun j hj hji => by
      have hz : q j=0 := by by_contra h; exact hji (hone j hj i hi h hn)
      rw [hz,mul_zero]),abs_mul]
    exact mul_le_mul (hw i hi) (hq i hi) (abs_nonneg _) hA
  · push Not at hn
    rw [sum_eq_zero (fun j hj => by rw [hn j hj,mul_zero]),abs_zero]
    exact mul_nonneg hA hB

private theorem row_direction {d : ℕ} (_hd : 0<d) {l r : ℝ} (hwidth : (d:ℝ)*(r-l)<1)
    {f : ℝ→ℝ} (hs : Function.support f ⊆ Set.Icc l r) {i j : ℕ} (v : ℕ→ℝ)
    (hgap : |(i:ℝ)-j|=(d:ℝ)*|v i-v j|) (hi : f (v i)≠0) (hj : f (v j)≠0) : i=j := by
  have h1 := hs hi
  have h2 := hs hj
  have hb : |v i-v j|≤r-l := abs_le.mpr ⟨by linarith [h1.1,h2.2],by linarith [h2.1,h1.2]⟩
  have hsmall := (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg d : (0:ℝ)≤d)).trans_lt hwidth
  rw [←hgap,abs_lt] at hsmall
  have hij : i < j+1 := by exact_mod_cast (show (i:ℝ)<(j:ℝ)+1 by linarith [hsmall.2])
  have hji : j < i+1 := by exact_mod_cast (show (j:ℝ)<(i:ℝ)+1 by linarith [hsmall.1])
  omega

/-- A central weight narrower than one translation step gives at most one
nonzero summand in each of the three orientations of the continuous row. -/
theorem modelRow_bound {N d : ℕ} (hd : 0<d) {l r : ℝ} (hwidth : (d:ℝ)*(r-l)<1)
    {f : ℝ→ℝ} (hs : Function.support f ⊆ Set.Icc l r) {A B : ℝ} (hA : 0≤A) (hB : 0≤B)
    (hw : ∀ j∈range (2*d),|singularSeries ((j+1)*N)|≤A) (hf : ∀ t,|f t|≤B) (t : ℝ) :
    |modelRow N d f t|≤3*A*B := by
  let s (i : ℕ) := ((i+1:ℕ):ℝ)/d
  let w (i : ℕ) := singularSeries ((i+1)*N)
  have hdp : 0<(d:ℝ) := by exact_mod_cast hd
  have gap (i j : ℕ) : |(i:ℝ)-j|=(d:ℝ)*|s i-s j| := by
    simp only [s,Nat.cast_add,Nat.cast_one,←sub_div,add_sub_add_right_eq_sub,abs_div,abs_of_pos hdp,mul_div_cancel₀ _ hdp.ne']
  have unique (v : ℕ→ℝ) (eqv : ∀ i j,|v i-v j|=|s i-s j|) :
      |∑ j∈range (2*d),w j*f (v j)|≤A*B :=
    unique_sum hA hB hw (fun j _ => hf _) (fun i _ j _ => row_direction hd hwidth hs v ((gap i j).trans (by rw [eqv])))
  have h₁ := unique (fun j => t-s j) (fun i j => by rw [show t-s i-(t-s j)=-(s i-s j) by ring,abs_neg])
  have h₂ := unique (fun j => t+s j) (fun i j => by rw [show t+s i-(t+s j)=s i-s j by ring])
  have h₃ := unique (fun j => s j-t) (fun i j => by rw [show s i-t-(s j-t)=s i-s j by ring])
  unfold modelRow
  change |∑ j∈range (2*d),w j*(f (t-s j)+f (t+s j)-f (s j-t))|≤_
  simp_rw [mul_sub,mul_add]
  rw [sum_sub_distrib,sum_add_distrib,abs_le]
  rw [abs_le] at h₁ h₂ h₃
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]

theorem mixedModel_L1_bound {N d : ℕ} (hd : 0<d) {l r : ℝ} (hwidth : (d:ℝ)*(r-l)<1)
    {f g : ℝ→ℝ} (hf : FiniteModelWeight f) (hg : FiniteModelWeight g)
    (hs : Function.support f ⊆ Set.Icc l r) {A B : ℝ} (hA : 0≤A) (hB : 0≤B)
    (hw : ∀ j∈range (2*d),|singularSeries ((j+1)*N)|≤A) (hb : ∀ t,|f t|≤B) :
    |mixedModel N d f g|≤(3*A*B)*∫ t : ℝ,|g t| := by
  rw [mixedModel_eq_row N d hf hg]
  have hi : Integrable (fun t : ℝ => |g t|) := (hg.continuous.integrable_of_hasCompactSupport hg.hasCompactSupport).norm
  have h := MeasureTheory.norm_integral_le_of_norm_le (f:=fun t => g t*modelRow N d f t) (hi.const_mul (3*A*B))
    (Filter.Eventually.of_forall fun t => show |g t*modelRow N d f t|≤(3*A*B)*|g t| by
      rw [abs_mul,mul_comm (3*A*B)]
      exact mul_le_mul_of_nonneg_left (modelRow_bound hd hwidth hs hA hB hw hb t) (abs_nonneg _))
  simpa only [integral_const_mul,Real.norm_eq_abs] using h

open GoldbachSpectral435.PhysicalTests

/-- A bounded profile supported within one lattice step of p/M has uniformly
small continuous mixed entry against an inflated central weight. -/
theorem single_node_model_bound {N d : ℕ} (hn : 0<N) (hd : 0<d) (p : ℕ)
    {f g : ℝ→ℝ} (hf : FiniteModelWeight f) (hg : FiniteModelWeight g)
    (hs : Function.support f ⊆ Set.Icc (3/8:ℝ) (5/8)) {A B : ℝ} (hA : 0≤A) (hB : 0≤B)
    (hw : ∀ j∈range (2*d),|singularSeries ((j+1)*N)|≤A) (hb : ∀ t,|f t|≤B)
    (hsG : Function.support g ⊆ Set.Icc (((p:ℝ)-1)/(d*N:ℕ)) (((p:ℝ)+1)/(d*N:ℕ)))
    (hG : ∀ t,|g t|≤1) :
    Real.sqrt (d*N:ℕ)*|mixedModel N d (inflate d f) g|≤6*A*B/Real.sqrt N := by
  let M := d*N
  have hMr : 0<(M:ℝ) := by exact_mod_cast Nat.mul_pos hd hn
  have hdr : 0<(d:ℝ) := by exact_mod_cast hd
  have hnr : 0<(N:ℝ) := by exact_mod_cast hn
  let l := ((p:ℝ)-1)/M
  let r := ((p:ℝ)+1)/M
  have hlr : l≤r := by apply div_le_div_of_nonneg_right _ hMr.le; linarith
  have hmass : (∫ t : ℝ,|g t|)≤2/(M:ℝ) := by
    have hh : (∫ t in Set.Icc l r,|g t|)=∫ t : ℝ,|g t| := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      have hz : g t=0 := by by_contra h; exact ht (hsG h)
      simp [hz]
    rw [←hh,integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le hlr]
    apply (intervalIntegral.integral_mono_on hlr (hg.continuous.abs.intervalIntegrable ..)
      (continuous_const.intervalIntegrable ..) (fun t _ => hG t)).trans_eq
    rw [intervalIntegral.integral_const,smul_eq_mul,mul_one]
    dsimp [l,r]; ring
  have hi : Function.support (inflate d f) ⊆ Set.Icc ((3/8:ℝ)/d) ((5/8:ℝ)/d) := by
    intro t ht
    have hh := hs (mul_ne_zero_iff.mp ht).2
    exact ⟨(div_le_iff₀ hdr).mpr (by linarith only [hh.1]),(le_div_iff₀ hdr).mpr (by linarith only [hh.2])⟩
  have wlen : (d:ℝ)*((5/8:ℝ)/d-(3/8:ℝ)/d)<1 := by field_simp; linarith
  have hiB (t : ℝ) : |inflate d f t|≤Real.sqrt d*B := by
    rw [inflate,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hb _) (Real.sqrt_nonneg _)
  have hbd := mixedModel_L1_bound hd wlen (inflated (by exact_mod_cast hd : 1≤(d:ℝ)) hf) hg hi hA (mul_nonneg (Real.sqrt_nonneg _) hB) hw hiB
  apply (mul_le_mul_of_nonneg_left (hbd.trans (mul_le_mul_of_nonneg_left hmass (by positivity))) (Real.sqrt_nonneg (M:ℝ))).trans_eq
  have he : Real.sqrt (M:ℝ)=Real.sqrt d*Real.sqrt N := by simp only [M,Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg d)]
  rw [he]
  have hm : (M:ℝ)=(d:ℝ)*N := by exact_mod_cast (rfl : M=d*N)
  rw [hm,←Real.sq_sqrt hdr.le,←Real.sq_sqrt hnr.le]
  simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]
  field_simp [(Real.sqrt_pos.mpr hdr).ne',(Real.sqrt_pos.mpr hnr).ne']
  ring

end LiLiuRemotePrefix
#print axioms LiLiuRemotePrefix.mixedModel_eq_row
#print axioms LiLiuRemotePrefix.modelRow_bound
#print axioms LiLiuRemotePrefix.mixedModel_L1_bound
#print axioms LiLiuRemotePrefix.single_node_model_bound
