import RemoteLowPairMass
import RemoteLowPairSubspace
import RemoteLowSelbergCoeff

noncomputable section
open ConditionalGoldbach Finset Filter
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped Topology ComplexConjugate

namespace LiLiuRemoteSelberg

/-- The signed contribution of the distinct prime-power pairs up to H*N,
with both orders combined and the genuine Selberg weights retained. -/
def lowOffDiagonal {r : ℕ} (N H : ℕ) (X : ℝ) (s : Fin r → ℂ)
    (z : EuclideanSpace ℂ (Fin r)) : ℝ :=
  2*(∑ n ∈ Icc 1 (H*N), ∑ m ∈ lowPartners N H n,
    longResidueCoeff X s z n * conj (longResidueCoeff X s z m)*residueSign N n m).re

def maskedLowOffDiagonal {r : ℕ} (N H : ℕ) (X : ℝ) (s : Fin r → ℂ)
    (mask : ℕ → ℕ → ℂ) (z : EuclideanSpace ℂ (Fin r)) : ℝ :=
  2*(∑ n ∈ Icc 1 (H*N), ∑ m ∈ lowPartners N H n,
    mask n m * (longResidueCoeff X s z n * conj (longResidueCoeff X s z m)*residueSign N n m)).re

/-- A bounded multiplier on the low pairs preserves the codimension estimate. -/
theorem masked_low_offDiagonal_of_mass {N H r : ℕ} {X τ M : ℝ} (hX : 1 < X) (hτ : 0 < τ)
    (s : Fin r → ℂ) (hs : ∀ j, 0 ≤ (s j).re)
    (mask : ℕ → ℕ → ℂ) (hmask : ∀ n m, ‖mask n m‖ ≤ 1)
    (hmass : (∑ n ∈ Icc 1 (H*N), ∑ m ∈ lowPartners N H n, lowAmplitude n*lowAmplitude m) ≤ M) :
    ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
      (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W):ℝ)*τ ≤ 4*(r:ℝ)*M ∧
      ∀ z ∈ W, |maskedLowOffDiagonal N H X s mask z| ≤ τ*‖z‖^2 := by
  classical
  let A := Icc 1 (H*N)
  let T := (n : A) × {m : ℕ // m ∈ lowPartners N H n}
  let l (a : T) : ℕ := a.1.val
  let h (a : T) : ℕ := a.2.val
  let w (a : T) := lowAmplitude (l a)*lowAmplitude (h a)
  let d (a : T) := mask (l a) (h a) * pairDamping N X (l a) (h a)
  have hsum {β : Type} [AddCommMonoid β] (f : ℕ → ℕ → β) :
      (∑ a : T, f (l a) (h a)) = ∑ n ∈ Icc 1 (H*N), ∑ m ∈ lowPartners N H n, f n m := by
    dsimp only [T,l,h]
    rw [Fintype.sum_sigma]
    calc
      _ = ∑ n : A, ∑ m ∈ lowPartners N H n, f n m := sum_congr rfl fun n _ =>
        Finset.sum_coe_sort _ (fun m => f n m)
      _ = _ := Finset.sum_coe_sort A (fun n => ∑ m ∈ lowPartners N H n, f n m)
  have hl (a : T) : 1 ≤ l a := (mem_Icc.mp a.1.2).1
  have hr (a : T) : 1 ≤ h a := by
    have hLt := (mem_Ioc.mp (mem_filter.mp a.2.2).1).1
    exact (hl a).trans hLt.le
  have hw (a : T) : 0 ≤ w a := mul_nonneg (lowAmplitude_nonneg _) (lowAmplitude_nonneg _)
  have hd (a : T) : ‖d a‖ ≤ 1 := by
    dsimp only [d]
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hmask _ _)).trans (pairDamping_norm_le N hX _ _)
  obtain ⟨W,hcod,hform⟩ := low_pair_subspace w (fun a => phaseSample s (l a))
    (fun a => phaseSample s (h a)) d hw (fun a j => phaseSample_norm_le s (hl a) j (hs j))
    (fun a j => phaseSample_norm_le s (hr a) j (hs j)) hd (show 0 < τ/2 by positivity)
  have tot : ∑ a, w a ≤ M := (hsum (fun n m => lowAmplitude n*lowAmplitude m)).trans_le hmass
  refine ⟨W,?_,?_⟩
  · have hupper := mul_le_mul_of_nonneg_left tot (show 0 ≤ 2*(r:ℝ) by positivity)
    linarith only [hcod,hupper]
  · intro z hz
    let c := longResidueCoeff X s z
    have pair (a : T) :
        d a*(w a:ℂ)*(∑ j, z j*phaseSample s (l a) j)*conj (∑ j, z j*phaseSample s (h a) j) =
          mask (l a) (h a) * (c (l a)*conj (c (h a))*residueSign N (l a) (h a)) := by
      dsimp only [c]
      rw [longResidueCoeff_eq_phaseSample X s z (hl a),longResidueCoeff_eq_phaseSample X s z (hr a)]
      simp only [d,w,pairDamping,lowAmplitude,Complex.ofReal_mul,map_mul,Complex.conj_ofReal]
      ring
    have he := hform z hz
    simp_rw [pair] at he
    rw [hsum (fun n m => mask n m * (c n * conj (c m)*residueSign N n m))] at he
    let Z := ∑ n ∈ Icc 1 (H*N), ∑ m ∈ lowPartners N H n,
      mask n m * (c n * conj (c m)*residueSign N n m)
    change ‖Z‖ ≤ τ/2*‖z‖^2 at he
    change |2*Z.re| ≤ _
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith only [Complex.abs_re_le_norm Z,he]

/-- A mass bound for all low pairs controls the codimension needed to bound
their signed form. -/
theorem low_offDiagonal_of_mass {N H r : ℕ} {X τ M : ℝ} (hX : 1 < X) (hτ : 0 < τ)
    (s : Fin r → ℂ) (hs : ∀ j, 0 ≤ (s j).re)
    (hmass : (∑ n ∈ Icc 1 (H*N), ∑ m ∈ lowPartners N H n, lowAmplitude n*lowAmplitude m) ≤ M) :
    ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
      (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W):ℝ)*τ ≤ 4*(r:ℝ)*M ∧
      ∀ z ∈ W, |lowOffDiagonal N H X s z| ≤ τ*‖z‖^2 := by
  simpa only [maskedLowOffDiagonal, one_mul, lowOffDiagonal] using
    masked_low_offDiagonal_of_mass hX hτ s hs (fun _ _ => 1) (by simp) hmass

/-- All low non-diagonal interactions cost a small proportion of the
coefficient dimension when the requested error is of order (log N)^2. -/
theorem low_offDiagonal_dimension :
    ∃ C : ℝ, 0 < C ∧ ∀ {N H r : ℕ}, 0 < N → 0 < H → ∀ {X τ : ℝ}, 1 < X → 0 < τ →
      ∀ s : Fin r → ℂ, (∀ j, 0 ≤ (s j).re) →
      ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
        (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W):ℝ)*τ ≤
          (r:ℝ)*C*((H:ℝ)+1)*Real.sqrt H*Real.log ((H:ℝ)*N) ∧
        ∀ z ∈ W, |lowOffDiagonal N H X s z| ≤ τ*‖z‖^2 := by
  obtain ⟨B,hB,hmass⟩ := low_pair_mass_le
  refine ⟨4*B,by positivity,?_⟩
  intro N H r hN hH X τ hX hτ s hs
  obtain ⟨W,hcod,hform⟩ := low_offDiagonal_of_mass hX hτ s hs (hmass hN hH)
  exact ⟨W,hcod.trans_eq (by ring),hform⟩

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.low_offDiagonal_dimension
#print axioms LiLiuRemoteSelberg.low_offDiagonal_of_mass
#print axioms LiLiuRemoteSelberg.masked_low_offDiagonal_of_mass
