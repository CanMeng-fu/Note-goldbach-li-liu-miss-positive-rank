import RemotePrefixCancellation
import RemotePrefixFullRows

noncomputable section
open Finset MeasureTheory Set ConditionalGoldbach GoldbachSpectral435 GoldbachSpectral435.PhysicalTests
open LiLiuRemoteSamples LiLiuRemoteMixed LiLiuResidueSquares
namespace LiLiuRemotePrefix

private theorem hat_arithmetic {N d p : ℕ} [NeZero N] (hd : 0<d) (hnp : N<p) (hp : p<d*N)
    {f : ℝ→ℝ} (hf : FiniteModelWeight f) :
    let M := d*N
    let b (a : ZMod N) := residueSample N N f a-residueSample N N f (-a)
    Real.sqrt M*mixedArithmetic N M (inflate d f) (nodeHat M p)=shellWeight N p b 0 := by
  classical
  intro M b
  have hM : 0<M := Nat.mul_pos hd (NeZero.pos N)
  let F := inflate (d:ℝ) f
  let g := nodeHat M p
  have hsingle (n : ℕ) (hne : n≠p) : sampleValue M n g=0 := by simp [g,sampleValue,hat_sample hM,hne]
  have hdiag (n : ℕ) : sampleValue M n F*sampleValue M n g=0 := by
    by_cases h : n=p
    · subst n
      rw [show sampleValue M p F=sampleValue N p f from sample_inflate (NeZero.pos N) hd f p]
      have hh : f ((p:ℝ)/N)=0 := by
        by_contra hz
        exact (not_lt_of_ge ((one_le_div (by exact_mod_cast NeZero.pos N)).mpr (by exact_mod_cast hnp.le))) (hf.mem_support_unit hz).2
      simp [sampleValue,hh]
    · rw [hsingle n h,mul_zero]
  change Real.sqrt M*mixedArithmetic N M F g=_
  by_cases hc : p.Coprime N
  · rw [mixedArithmetic_single F g (mem_range.mpr hp) hc (fun n _ h => hsingle n h) (fun n _ => hdiag n)]
    simp only [F,residue_inflate (NeZero.pos N) hd f hf]
    change Real.sqrt M*(sampleValue M p g*b p)=_
    simp [shellWeight,g,sampleValue,hat_sample hM]
    field_simp [(Real.sqrt_pos.mpr (show 0<(M:ℝ) by exact_mod_cast hM)).ne']
    rw [ite_eq_left hc]
  · have hg (a : ZMod N) : residueSample N M g a=0 := by
      unfold residueSample; apply sum_eq_zero
      intro n _
      by_cases h : n=p
      · subst n; simp [hc]
      · simp [hsingle n h]
    rw [mixedArithmetic_eq_residue_products]
    simp [hg,hdiag,shellWeight,hc]

/-- Every prefix of the true rows agrees with its signed von Mangoldt prefix
up to a single error independent of the number of nodes in it. -/
theorem arithmetic_prefix_error {N d A h : ℕ} [NeZero N] (hd : 0<d) (hNA : N<A)
    (hend : A+h<d*N) {f : ℝ→ℝ} (hf : FiniteModelWeight f) (href : ∀ u,f (1-u)=f u) {S : ℝ}
    (hS : 0≤S) (hs : ∀ j∈range (2*d),|singularSeries ((j+1)*N)|≤S) :
    let b (a : ZMod N) := residueSample N N f a-residueSample N N f (-a)
    |(∑ i∈range h,fullNodeRow N d f (A+i))-(∑ i∈range h,shellWeight N A b i)|≤
      2*S*Real.sqrt N*(∫ t : ℝ,|f t|) := by
  intro b
  let M := d*N
  let E (i : ℕ) := mixedModel N d (inflate d f) (nodeHat M (A+i))
  have hz (i : ℕ) (hi : i∈range h) : fullNodeRow N d f (A+i)-shellWeight N A b i= -(Real.sqrt M*E i) := by
    have hi' := mem_range.mp hi
    have he := hat_arithmetic hd (by omega : N<A+i) (by omega : A+i<d*N) hf
    change Real.sqrt M*_ = shellWeight N (A+i) b 0 at he
    have hh : shellWeight N (A+i) b 0=shellWeight N A b i := by simp [shellWeight]
    unfold fullNodeRow
    dsimp only
    rw [mul_sub,show shellWeight N A b i=_ from hh.symm,←he]
    dsimp [M,E]; ring
  rw [←sum_sub_distrib,sum_congr rfl hz,sum_neg_distrib,abs_neg,←mul_sum,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact prefix_model_sum (NeZero.pos N) hd (by have := NeZero.pos N; omega) hend hf href hS hs

/-- The centering operation can only decrease the squared size of a prefix
error measured against zero. -/
private theorem centered_energy {m : ℕ} (hm : 0 < m) (q : ℕ→ℝ) :
    ∑ j∈range m,(q j-(∑ i∈range m,q i)/(m:ℝ))^2≤∑ j∈range m,q j^2 := by
  let a := (∑ i∈range m,q i)/(m:ℝ)
  have ht : (m:ℝ)*a=∑ i∈range m,q i := mul_div_cancel₀ _ (by exact_mod_cast hm.ne')
  change ∑ j∈range m,(q j-a)^2≤_
  have he (j : ℕ) : (q j-a)^2=q j^2-2*a*q j+a^2 := by ring
  simp_rw [he]
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul,←ht]
  nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (sq_nonneg a)]

private theorem compare_variation {m : ℕ} (hm : 0 < m) (u v : ℕ→ℝ) {E : ℝ} (_hE : 0≤E)
    (hh : ∀ j∈range m,|partialWeight u j-partialWeight v j|≤E) :
    variation m u ≤ 2*variation m v+2*(m:ℝ)*E^2 := by
  let q (j : ℕ) := partialWeight u j-partialWeight v j
  let a := (∑ i∈range m,q i)/(m:ℝ)
  have hp (j : ℕ) : centered m u j=centered m v j+(q j-a) := by
    simp only [q,a,centered,sum_sub_distrib,sub_div]; ring
  have h1 := sum_le_sum (s:=range m) (fun j _ => show (centered m u j)^2≤2*(centered m v j)^2+2*(q j-a)^2 by
    rw [hp]; nlinarith only [sq_nonneg (centered m v j-(q j-a))])
  have h2 := centered_energy hm q
  have h3 := sum_le_sum (s:=range m) (fun j hj => show q j^2≤E^2 by
    rw [←sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hh j hj) 2)
  rw [sum_add_distrib,←mul_sum,←mul_sum] at h1
  rw [sum_const,card_range,nsmul_eq_mul] at h3
  change ∑ j∈range m,(q j-a)^2≤_ at h2
  dsimp only [variation]
  linarith only [h1,h2,h3]

/-- A threshold-sized variance for the actual mixed form can be tested on
signed prime-power sums, with an additive price uniform over all prefixes. -/
theorem variation_transfer {N d A m : ℕ} [NeZero N] (hd : 0<d) (hNA : N<A)
    (hm : 0 < m) (hend : A+m<d*N) {f : ℝ→ℝ} (hf : FiniteModelWeight f) (href : ∀ u,f (1-u)=f u)
    {S : ℝ} (hS : 0≤S) (hs : ∀ j∈range (2*d),|singularSeries ((j+1)*N)|≤S) :
    let b (a : ZMod N) := residueSample N N f a-residueSample N N f (-a)
    let u := shellWeight N A b
    let v (j : ℕ) := fullNodeRow N d f (A+j)
    let E := 2*S*Real.sqrt N*(∫ t : ℝ,|f t|)
    variation m u ≤ 2*variation m v+2*(m:ℝ)*E^2 ∧
      variation m v ≤ 2*variation m u+2*(m:ℝ)*E^2 := by
  intro b u v E
  have hE : 0≤E := by dsimp only [E]; positivity
  have hp (j : ℕ) (hj : j∈range m) : |partialWeight v j-partialWeight u j|≤E := by
    have h := mem_range.mp hj
    exact arithmetic_prefix_error hd hNA (by omega : A+(j+1)<d*N) hf href hS hs
  exact ⟨compare_variation hm u v hE (fun j hj => (abs_sub_comm _ _).le.trans (hp j hj)),compare_variation hm v u hE hp⟩

end LiLiuRemotePrefix
#print axioms LiLiuRemotePrefix.arithmetic_prefix_error
#print axioms LiLiuRemotePrefix.variation_transfer
