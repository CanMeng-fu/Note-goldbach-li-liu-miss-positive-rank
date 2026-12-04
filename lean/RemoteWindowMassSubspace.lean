import RemoteWeightedPairSplit
import RemoteLowPairSubspace
import RemoteLowSelbergCoeff
import RemoteLowPairMass

noncomputable section
open Finset
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

/-- Ordered mass of the prime pairs with nonzero off-diagonal coefficient. -/
def windowPairMass (N : ℕ) (D : ℝ) (w : ℕ → ℕ → ℝ) : ℝ :=
  let X := Real.exp (D * Real.log N)
  let S := (range (⌊X⌋₊+1)).filter (largePrimeAt N)
  ∑ n ∈ S, ∑ m ∈ S, if n ≠ m ∧ residueSign N n m ≠ 0 ∧ w n m ≠ 0 then
    lowAmplitude n * lowAmplitude m else 0

theorem weighted_prime_off_of_mass {N r : ℕ} {D τ A : ℝ}
    (hX : 1 < Real.exp (D*Real.log N)) (hτ : 0 < τ) (s : Fin r → ℂ)
    (hs : ∀ j, 0 ≤ (s j).re) (w : ℕ → ℕ → ℝ) (hw : ∀ n m, |w n m| ≤ 1)
    (hmass : windowPairMass N D w ≤ A) :
    ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
      (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W) : ℝ)*τ ≤ 2*(r : ℝ)*A ∧
      ∀ z ∈ W, |weightedPrimeOff N D s z w| ≤ τ*‖z‖^2 := by
  classical
  let X := Real.exp (D*Real.log N)
  let S := (range (⌊X⌋₊+1)).filter (largePrimeAt N)
  let K (n m : ℕ) := n ≠ m ∧ residueSign N n m ≠ 0 ∧ w n m ≠ 0
  let T := (S ×ˢ S).filter (fun p => K p.1 p.2)
  let l (a : T) := a.val.1
  let u (a : T) := a.val.2
  have hsum {β : Type} [AddCommMonoid β] (f : ℕ → ℕ → β) :
      (∑ a : T, f (l a) (u a)) = ∑ n ∈ S, ∑ m ∈ S, if K n m then f n m else 0 := by
    dsimp only [l,u]
    rw [Finset.sum_coe_sort T (fun p => f p.1 p.2)]
    simp only [T,sum_filter,sum_product]
  have hpos (n : ℕ) (hn : n ∈ S) : 1 ≤ n :=
    (show largePrimeAt N n from (mem_filter.mp hn).2).1.one_le
  have hl (a : T) : 1 ≤ l a := hpos _ (mem_product.mp (mem_filter.mp a.2).1).1
  have hu (a : T) : 1 ≤ u a := hpos _ (mem_product.mp (mem_filter.mp a.2).1).2
  let b (a : T) := lowAmplitude (l a) * lowAmplitude (u a)
  let d (a : T) := (w (l a) (u a) : ℂ) * pairDamping N X (l a) (u a)
  have hb (a : T) : 0 ≤ b a := mul_nonneg (lowAmplitude_nonneg _) (lowAmplitude_nonneg _)
  have hd (a : T) : ‖d a‖ ≤ 1 := by
    dsimp only [d]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hw _ _)).trans (pairDamping_norm_le N hX _ _)
  obtain ⟨W,hcod,hform⟩ := low_pair_subspace b (fun a => phaseSample s (l a))
    (fun a => phaseSample s (u a)) d hb (fun a j => phaseSample_norm_le s (hl a) j (hs j))
    (fun a j => phaseSample_norm_le s (hu a) j (hs j)) hd hτ
  have htotal : ∑ a, b a ≤ A :=
    (hsum (fun n m => lowAmplitude n * lowAmplitude m)).trans_le hmass
  refine ⟨W, hcod.trans (mul_le_mul_of_nonneg_left htotal (by positivity)), ?_⟩
  intro z hz
  let c := longResidueCoeff X s z
  let f (n m : ℕ) := (c n * conj (c m) * residueSign N n m) * (w n m : ℂ)
  have hpair (a : T) :
      d a*(b a : ℂ)*(∑ j, z j*phaseSample s (l a) j)*conj (∑ j, z j*phaseSample s (u a) j) =
        f (l a) (u a) := by
    dsimp only [f,c]
    rw [longResidueCoeff_eq_phaseSample X s z (hl a), longResidueCoeff_eq_phaseSample X s z (hu a)]
    simp only [d,b,pairDamping,lowAmplitude,Complex.ofReal_mul,map_mul,Complex.conj_ofReal]
    ring
  have hnorm := hform z hz
  simp_rw [hpair] at hnorm
  rw [hsum f] at hnorm
  let Z := ∑ n ∈ S, ∑ m ∈ S, if K n m then f n m else 0
  have hreal : weightedPrimeOff N D s z w = Z.re := by
    change (∑ n ∈ S, ∑ m ∈ S, if n ≠ m then (c n * conj (c m) * residueSign N n m).re * w n m
      else 0) = (∑ n ∈ S, ∑ m ∈ S, if K n m then f n m else 0).re
    simp only [Complex.re_sum]
    apply sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
    by_cases hne : n = m
    · simp [K,hne]
    · by_cases hsig : residueSign N n m = 0
      · simp [K,hne,hsig]
      · by_cases hw0 : w n m = 0
        · simp [K,hne,hw0]
        · rw [ite_eq_left hne, ite_eq_left (show K n m from ⟨hne,hsig,hw0⟩)]
          simp only [f,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  rw [hreal]
  exact (Complex.abs_re_le_norm Z).trans hnorm

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.weighted_prime_off_of_mass
