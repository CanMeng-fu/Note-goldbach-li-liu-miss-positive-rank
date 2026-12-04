import RemoteUniformPairEnvelope
import RemoteWindowMassSubspace

noncomputable section
open Finset ConditionalGoldbach
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

/-- The subspace depends only on the support and the base frequencies. It
works for every common translation, every nonnegative real part, and every
bounded weight with that support. -/
theorem uniform_off_of_window_mass {N r : ℕ} {D τ : ℝ}
    (hX : 1<Real.exp (D*Real.log N)) (hτ : 0<τ) (t : Fin r → ℝ) (mask : ℕ → ℕ → ℝ) :
    ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
      (Module.finrank ℂ (_ ⧸ U):ℝ)*τ ≤ 2*(r:ℝ)*windowPairMass N D mask ∧
      ∀ z∈U, ∀ (v σ : ℝ), 0≤σ → ∀ w : ℕ → ℕ → ℝ,
        (∀ p q, |w p q|≤1) → (∀ p q, w p q≠0 → mask p q≠0) →
        |weightedPrimeOff N D (fun i => line σ (t i+v)) z w| ≤ τ*‖z‖^2 := by
  classical
  let X := Real.exp (D*Real.log N)
  let S := (range (⌊X⌋₊+1)).filter (largePrimeAt N)
  let P (p q : ℕ) := p≠q ∧ residueSign N p q≠0 ∧ mask p q≠0
  let T := (S ×ˢ S).filter (fun e => P e.1 e.2)
  let l (e : T) := e.val.1
  let u (e : T) := e.val.2
  let b (e : T) := lowAmplitude (l e)*lowAmplitude (u e)
  have hsum {β : Type} [AddCommMonoid β] (f : ℕ → ℕ → β) :
      (∑ e : T, f (l e) (u e)) = ∑ p∈S, ∑ q∈S, if P p q then f p q else 0 := by
    change (∑ e : T, f e.val.1 e.val.2) = _
    rw [sum_coe_sort T (fun e => f e.1 e.2)]
    simp only [T,sum_filter,sum_product]
  have hb (e : T) : 0≤b e := mul_nonneg (lowAmplitude_nonneg _) (lowAmplitude_nonneg _)
  obtain ⟨U,hdim,hU⟩ := uniform_pair_envelope b (fun e => endpointWave t (l e))
    (fun e => endpointWave t (u e)) hb (fun _ _ => (endpointWave_norm ..).le)
    (fun _ _ => (endpointWave_norm ..).le) hτ
  have hmass : ∑ e, b e = windowPairMass N D mask := hsum (fun p q => lowAmplitude p*lowAmplitude q)
  rw [hmass] at hdim
  refine ⟨U,hdim,?_⟩
  intro z hz v σ hσ w hw hs
  let s (i : Fin r) := line σ (t i+v)
  let f := longResidueCoeff X s z
  let A (p : ℕ) := ‖∑ j,z j*endpointWave t p j‖
  let a (p q : ℕ) := (f p*conj (f q)*residueSign N p q).re*w p q
  have heq : weightedPrimeOff N D s z w = ∑ e : T, a (l e) (u e) := by
    rw [hsum]
    apply sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    by_cases hpq : p=q
    · simp [P,hpq]
    by_cases hsig : residueSign N p q=0
    · simp [P,hpq,hsig]
    by_cases hm : mask p q=0
    · have h0 : w p q=0 := by by_contra h; exact hs p q h hm
      simp [P,hpq,hsig,hm,h0]
    · simp [P,hpq,hsig,hm,a,f,X,s]
  have hpos {p : ℕ} (hp : p∈S) : 0<p := (show largePrimeAt N p from (mem_filter.mp hp).2).1.pos
  have hrow (e : T) : |a (l e) (u e)| ≤ b e*A (l e)*A (u e) := by
    let p := l e
    let q := u e
    obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp e.2).1
    have hsign : ‖residueSign N p q‖≤1 := by unfold residueSign; split_ifs <;> norm_num
    have hleft : ‖f p‖≤lowAmplitude p*A p := translated_row_envelope (hpos hp) hX hσ t v z
    have hright : ‖f q‖≤lowAmplitude q*A q := translated_row_envelope (hpos hq) hX hσ t v z
    change abs ((f p*conj (f q)*residueSign N p q).re*w p q) ≤ _
    rw [abs_mul]
    apply (mul_le_of_le_one_right (abs_nonneg _) (hw p q)).trans
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul,norm_mul,Complex.norm_conj]
    apply (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hsign).trans
    exact (mul_le_mul hleft hright (norm_nonneg _) (mul_nonneg (lowAmplitude_nonneg _) (norm_nonneg _))).trans_eq
      (by dsimp only [b,p,q]; ring)
  rw [show weightedPrimeOff N D (fun i => line σ (t i+v)) z w = _ from heq]
  exact (Finset.abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun e _ => hrow e)).trans (hU z hz))

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.uniform_off_of_window_mass
