import RemotePrefixSignals
import RemotePrefixHardy
import DilatedResidueRank

noncomputable section
open Finset Filter ConditionalGoldbach GoldbachSpectral435 GoldbachSpectral435.FiniteDiscrepancy
open LiLiuPositiveRank LiLiuResidueSquares LiLiuDilationBridge
namespace LiLiuRemotePrefix

/-- Applying the sampling weights to an arbitrary real-linear family of
residue vectors preserves the coefficient space, including nonunit rows. -/
def arithmeticRows {E : Type*} [AddCommGroup E] [Module ℝ E] (N A : ℕ)
    (B : E →ₗ[ℝ] (ZMod N→ℝ)) : E →ₗ[ℝ] (ℕ→ℝ) where
  toFun x := shellWeight N A (B x)
  map_add' x y := by
    funext j
    by_cases h : (A+j).Coprime N
    · simp only [shellWeight,map_add,Pi.add_apply,ite_eq_left h,mul_add]
    · simp only [shellWeight,Pi.add_apply,ite_eq_right h,add_zero]
  map_smul' c x := by
    funext j
    by_cases h : (A+j).Coprime N <;> simp [shellWeight,h,smul_eq_mul,mul_left_comm]

private theorem odd_pairing {N : ℕ} [NeZero N] (U b : ZMod N→ℝ) (hb : ∀ a,b (-a)= -b a) :
    2*(∑ a,U a*b a)=∑ a,(U a-U (-a))*b a := by
  have hn : (∑ a : ZMod N,U (-a)*b a)=∑ a : ZMod N,U a*b (-a) := by
    simpa only [Equiv.neg_apply,neg_neg] using (Equiv.sum_comp (Equiv.neg (ZMod N)) (fun a => U a*b (-a)))
  simp only [hb,mul_neg,sum_neg_distrib] at hn
  simp only [sub_mul,sum_sub_distrib,hn]; ring

/-- A single arithmetic prefix optimizer gives a lower bound for its own
odd residue Gram form. No central test or mixed continuous entry is used. -/
theorem arithmetic_shell_gram {N M A m : ℕ} [NeZero N] (hM : 0<M) (hend : A+m≤M)
    (b : ZMod N→ℝ) (hb : ∀ a,b (-a)= -b a) :
    let z := shellWeight N A b
    let g := shellTest M A m z
    let V := variation m z
    2*V^2 ≤ (M:ℝ)*(∑ a,b a^2)*
      ((1/2:ℝ)*∑ a : ZMod N,(residueSample N M g a-residueSample N M g (-a))^2) := by
  intro z g V
  let U := residueSample N M g
  let H (a : ZMod N) := U a-U (-a)
  have h1 := odd_pairing U b hb
  have hp : (∑ a,U a*b a)=V/Real.sqrt M := shellTest_samples hM hend b
  rw [hp] at h1
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod N)) H b
  change (∑ a,H a*b a)^2≤(∑ a,H a^2)*(∑ a,b a^2) at hcs
  change 2*(V/Real.sqrt M)=∑ a,H a*b a at h1
  rw [←h1,mul_pow,div_pow,Real.sq_sqrt (Nat.cast_nonneg M)] at hcs
  have hMr : 0<(M:ℝ) := by exact_mod_cast hM
  have hh := (div_le_iff₀ hMr).mp (show 4*V^2/(M:ℝ)≤(∑ a,H a^2)*(∑ a,b a^2) from (by
    calc
      _ = (2:ℝ)^2*(V^2/(M:ℝ)) := by ring
      _ ≤ _ := hcs))
  change 2*V^2≤(M:ℝ)*(∑ a,b a^2)*(1/2*∑ a,H a^2)
  linarith only [hh]

/-- The actual residue excess is strictly positive as soon as the arithmetic
prefix variance covers the signed model and the two known positive costs. -/
theorem positive_excess_of_arithmetic_prefix {N d A m : ℕ} [NeZero N] (hd : 0<d)
    (_hA : 0<A) (hend : A+m<d*N) (b : ZMod N→ℝ) (hb : ∀ a,b (-a)= -b a)
    (t : ℝ) :
    let M := d*N
    let w := shellWeight N A b
    let g := shellTest M A m w
    let V := variation m w
    let loss := t*normFunctional M g (alpha N)+(continuousModel N d g).re+
      ∑ n∈(range M).filter (fun n => n.Coprime N),(sampleValue M n g)^2
    0<(∑ a,b a^2) → (M:ℝ)*(∑ a,b a^2)*loss<2*V^2 → 0<residueExcess N d t g := by
  intro M w g V loss hmass hprice
  have base := arithmetic_shell_gram (Nat.mul_pos hd (NeZero.pos N)) hend.le b hb
  let gram := (1/2:ℝ)*∑ a : ZMod N,(residueSample N M g a-residueSample N M g (-a))^2
  change 2*V^2≤(M:ℝ)*(∑ a,b a^2)*gram at base
  change 0<gram-loss
  exact sub_pos.mpr ((mul_lt_mul_iff_right₀ (mul_pos (show 0<(M:ℝ) by exact_mod_cast Nat.mul_pos hd (NeZero.pos N)) hmass)).1 (hprice.trans_le base))

/-- Uniform arithmetic criterion for all k original strict spectral indices.
The coefficient family may be any odd residue family, independent of the
central mirror vectors, and every cost is evaluated on its actual smooth test. -/
theorem frozen_of_arithmetic_prefix
    (supply : ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Even N → Real.exp 10<(N:ℝ) → frozenLocalGRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N≤(∫ u : ℝ,mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*(k:ℝ)) →
      ∃ (d A m : ℕ) (_hd : 0<d) (_hA : 0<A) (_hend : A+m<d*N)
        (B : (Fin k→ℝ) →ₗ[ℝ] (ZMod N→ℝ)),
        (∀ x a,B x (-a)= -B x a) ∧ ∀ x : Fin k→ℝ,(∑ i,x i^2)=1 →
          let M := d*N
          let w := shellWeight N A (B x)
          let g := shellTest M A m w
          let loss := LiLiuFrozenReduction.cutoff N*normFunctional M g (alpha N)+(continuousModel N d g).re+
            ∑ n∈(range M).filter (fun n => n.Coprime N),(sampleValue M n g)^2
          0<(∑ a,(B x a)^2) ∧ (M:ℝ)*(∑ a,(B x a)^2)*loss<2*(variation m w)^2) :
    LiLiuFrozenReduction.Goal := by
  apply frozen_of_uniform_residue_excess
  obtain ⟨N₀,hs⟩ := eventually_atTop.1 supply
  refine ⟨N₀,?_⟩
  intro N inst hN he hl hg k hc
  obtain ⟨d,A,m,hd,hA,hw,B,ho,hprice⟩ := hs N hN he hl hg hc
  let W := arithmeticRows N A B
  let F := shellTestMap (d*N) A m W
  refine ⟨d,hd,F,(fun x => shellTest_allowed hA hw (W x)),?_⟩
  intro x hx
  have hp := hprice x hx
  exact positive_excess_of_arithmetic_prefix hd hA hw (B x) (ho x) _ hp.1 hp.2

end LiLiuRemotePrefix
#print axioms LiLiuRemotePrefix.arithmeticRows
#print axioms LiLiuRemotePrefix.arithmetic_shell_gram
#print axioms LiLiuRemotePrefix.positive_excess_of_arithmetic_prefix
#print axioms LiLiuRemotePrefix.frozen_of_arithmetic_prefix
