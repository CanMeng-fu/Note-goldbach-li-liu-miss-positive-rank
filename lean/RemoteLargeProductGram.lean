import RemoteProductBulkEnergy
import RemoteProductHingeBound
import RemoteProductTwistedRows
import RemoteGainDecay

noncomputable section
open Filter Finset MeasureTheory ConditionalGoldbach LiLiuRemoteReflection
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped Topology ComplexConjugate

namespace LiLiuRemoteSelberg

def primeProductHinge {r : ℕ} (N : ℕ) (D c b : ℝ) (t : Fin r → ℝ)
    (z : EuclideanSpace ℂ (Fin r)) : ℂ :=
  let L := Real.log N
  let X := Real.exp (D*L)
  let S := (range (⌊X⌋₊+1)).filter (largePrimeAt N)
  let f := longResidueCoeff X (fun j => line (1/L) (t j)) z
  ∑ p ∈ S, ∑ q ∈ S, (f p*conj (f q)*residueSign N p q) *
    ((Real.exp (-(c-1)*((Real.log p+Real.log q)/L)) *
      max ((Real.log p+Real.log q)/L-b) 0 : ℝ):ℂ)

/-- For every prescribed product exponent above two, the signed prime Gram
with a positive-part weight is negligible on a subspace of prescribed
codimension. The same subspace works for every larger starting exponent. -/
theorem eventually_large_product_hinge {D b θ η : ℝ} (hD : 1≤D) (hb : 2<b)
    (hθ : 0<θ) (hη : 0<η) :
    ∀ᶠ c : ℝ in atTop, ∀ K : ℝ, 0≤K → ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N),
      Even N → GRH N → ∀ (r : ℕ) (t : Fin r → ℝ), (∀ j, |t j|≤K*Real.log N) →
        ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
          (Module.finrank ℂ (_ ⧸ W):ℝ) ≤ (r:ℝ)*θ ∧ ∀ z ∈ W, ∀ B : ℝ, b≤B →
          ‖primeProductHinge N D c B t z‖ ≤ η*modelGain c*(Real.log N)^2*‖z‖^2 := by
  obtain ⟨C,hC,hbulk⟩ := eventually_product_bulk_energy zero_lt_one hD (half_pos hθ)
  obtain ⟨_,_,hcolumn⟩ := eventually_product_height_energy zero_lt_one hD
  have hdec := eventually_exp_le_modelGain hb (mul_pos hC (Real.exp_pos b)) hη
  filter_upwards [hdec,eventually_ge_atTop (2:ℝ)] with c hdec hc
  intro K hK
  have htend := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hbulk K hK,hcolumn K hK,htend.eventually_ge_atTop (2*Real.pi),eventually_ge_atTop (4:ℕ)]
    with N hbulk hcolumn hL hn
  intro inst he hg r t ht
  let L := Real.log N
  let v := 2*Real.pi/L
  have hLp : 0<L := (show 0<2*Real.pi by positivity).trans_le hL
  have hv : 0<v := div_pos (by positivity) hLp
  have hv1 : |v|≤1 := by rw [abs_of_pos hv]; exact (div_le_one hLp).mpr hL
  obtain ⟨U,hdu,hU⟩ := hbulk inst he hg r t (-v) ht (by simpa only [abs_neg] using hv1)
  obtain ⟨V,hdv,hV⟩ := hbulk inst he hg r t v ht hv1
  refine ⟨U ⊓ V,?_,?_⟩
  · have hh : Module.finrank ℂ (_ ⧸ U ⊓ V) ≤ Module.finrank ℂ (_ ⧸ U)+Module.finrank ℂ (_ ⧸ V) := by
      have h₁ := U.finrank_quotient_add_finrank
      have h₂ := V.finrank_quotient_add_finrank
      have h₃ := (U ⊓ V).finrank_quotient_add_finrank
      have h₄ := U.finrank_sup_add_finrank_inf_eq V
      have h₅ := (U ⊔ V).finrank_le
      omega
    have hh' : (Module.finrank ℂ (_ ⧸ U ⊓ V):ℝ) ≤
        (Module.finrank ℂ (_ ⧸ U):ℝ)+(Module.finrank ℂ (_ ⧸ V):ℝ) := by exact_mod_cast hh
    linarith only [hh',hdu,hdv]
  · intro z hz B hB
    let X := Real.exp (D*L)
    let S := (range (⌊X⌋₊+1)).filter (largePrimeAt N)
    let f := longResidueCoeff X (fun j => line (1/L) (t j)) z
    let a (e : ℕ×ℕ) := f e.1*conj (f e.2)*residueSign N e.1 e.2
    let x (e : ℕ×ℕ) := (Real.log e.1+Real.log e.2)/L
    let col (w : ℝ) (j : Fin r) (y : ℝ) :=
      oddSample (largePrimeLongSample N D (line (1/L) (t j+w*y)))
    let H (w y : ℝ) := ‖∑ j,z j • col w j y‖
    have him (w : ℝ) (hw : |w|≤1) : Integrable (fun y : ℝ => (H w y)^2/(1+y^2)) := by
      have mem (j : Fin r) : MemLp (cauchyWeightedColumn (col w j)) 2 volume := by
        have hcj : Continuous (col w j) := (continuous_large_prime_column N D (1/L)).comp
          (show Continuous (fun y : ℝ => t j+w*y) by fun_prop)
        exact weighted_column_memLp hcj (hcolumn inst he hg (t j) w (ht j) hw).1
      exact weighted_synthesis_integrable (col w) mem (fun j => z j)
    have hrow (y : ℝ) : ‖∑ e ∈ S ×ˢ S,a e*productPhase y (x e)‖ ≤ H (-v) y*H v y := by
      rw [sum_product]
      have h := product_twisted_rows_le he hn D 1 y t z
      simpa only [a,x,S,f,X,L,H,col,v,neg_mul,sub_eq_add_neg,
        show ∀ w : ℝ, 2*Real.pi*w/Real.log N=(2*Real.pi/Real.log N)*w by intro w; ring] using h
    have h := product_hinge_bound (S ×ˢ S) a x (d:=c-1) (by linarith) B (H (-v)) (H v)
      hrow (him _ (by simpa only [abs_neg] using hv1)) (him _ hv1)
    rw [sum_product] at h
    have hu := hU z hz.1
    have hv' := hV z hz.2
    let Z := L^2*‖z‖^2
    have hz0 : 0≤Z := by dsimp [Z]; positivity
    have hs : ‖primeProductHinge N D c B t z‖ ≤ Real.exp (-(c-1)*B)*(C*Z) := by
      apply h.trans
      change (Real.exp _*((∫ y : ℝ,(H (-v) y)^2/(1+y^2))+(∫ y : ℝ,(H v y)^2/(1+y^2))))/2 ≤ _
      apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
      apply le_trans (mul_le_mul_of_nonneg_left (add_le_add hu hv') (Real.exp_pos _).le)
      dsimp only [Z,L]
      ring_nf
      exact le_rfl
    have hexp : Real.exp (-(c-1)*B) ≤ Real.exp (-(c-1)*b) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hB (by linarith))
    have hfactor : Real.exp (-(c-1)*b)*C ≤ η*modelGain c := by
      rw [show -(c-1)*b=b+(-b*c) by ring,Real.exp_add]
      linarith only [hdec]
    exact (hs.trans (mul_le_mul_of_nonneg_right hexp (mul_nonneg hC.le hz0))).trans
      ((by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hfactor hz0 :
        Real.exp (-(c-1)*b)*(C*Z) ≤ η*modelGain c*Z).trans_eq (by dsimp only [Z,L]; ring))

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_large_product_hinge
