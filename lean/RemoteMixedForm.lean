import RemoteMixedSamples
import CommonPhysicalFamily
import DilationRank

namespace LiLiuRemoteMixed

open ConditionalGoldbach GoldbachSpectral435 PhysicalTests FiniteDiscrepancy
open LiLiuDilationBridge LiLiuCommonPhysicalFamily LiLiuRemoteSamples
open LiLiuResidueSquares MeasureTheory

/-- Rescaling a physical weight to a longer horizon preserves every original
sample and adds only zero samples at indices beyond its original support. -/
theorem sample_inflate {N d : ℕ} (hn : 0 < N) (hd : 0 < d) (f : ℝ → ℝ) (n : ℕ) :
    sampleValue (d*N) n (inflate (d:ℝ) f) = sampleValue N n f := by
  have nd : (d:ℝ) ≠ 0 := by positivity
  have hs : Real.sqrt (d:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have eq : (d:ℝ)*((n:ℝ)/((d:ℝ)*N)) = (n:ℝ)/N := by field_simp
  simp only [sampleValue,inflate,Nat.cast_mul,eq,Real.sqrt_mul (Nat.cast_nonneg d)]
  field_simp

theorem residue_inflate {N d : ℕ} (hn : 0 < N) (hd : 0 < d) (f : ℝ → ℝ)
    (hf : FiniteModelWeight f) (a : ZMod N) :
    residueSample N (d*N) (inflate (d:ℝ) f) a = residueSample N N f a := by
  unfold residueSample
  simp_rw [sample_inflate hn hd]
  symm
  apply Finset.sum_subset (Finset.range_mono (by simpa using Nat.mul_le_mul_right N hd))
  intro n _ hn'
  have hle : N ≤ n := Nat.le_of_not_gt (fun h => hn' (Finset.mem_range.mpr h))
  have hzero : f ((n:ℝ)/N) = 0 := by
    by_contra nz
    have high := (hf.mem_support_unit nz).2
    exact (not_lt_of_ge ((one_le_div (by positivity : 0 < (N:ℝ))).mpr (by exact_mod_cast hle))) high
  simp [sampleValue,hzero]

/-- Polarization of the exact physical formula is the real mixed matrix
entry of the genuine residual operator. -/
theorem mixed_entry {N d : ℕ} [NeZero N] (hd : 0 < d) (he : Even N)
    (hl : Real.exp 10 < (N:ℝ)) (hg : LiLiuPositiveRank.frozenLocalGRH N) (ha : alpha N < beta)
    (f g : ℝ → ℝ) (hf : FiniteModelWeight f) (hg' : FiniteModelWeight g) :
    let hm := Nat.mul_pos hd (NeZero.pos N)
    (inner ℂ (testVector N (d*N) hm f hf)
      (residualOperator ha N (testVector N (d*N) hm g hg'))).re =
      mixedArithmetic N (d*N) f g - mixedModel N d f g := by
  let hm := Nat.mul_pos hd (NeZero.pos N)
  let M := d*N
  let u := testVector N M hm f hf
  let v := testVector N M hm g hg'
  let T := residualOperator ha N
  have fmem : f ∈ weights := ⟨hf⟩
  have gmem : g ∈ weights := ⟨hg'⟩
  let addW := Classical.choice (weights.add_mem fmem gmem : Nonempty (FiniteModelWeight (f+g)))
  let subW := Classical.choice (weights.sub_mem fmem gmem : Nonempty (FiniteModelWeight (f-g)))
  let negW := Classical.choice (weights.neg_mem gmem : Nonempty (FiniteModelWeight (-g)))
  have va : testVector N M hm (f+g) addW = u+v :=
    vector_add hm hf hg' addW rfl (sample_line hl)
  have neg : testVector N M hm (-g) negW = -v := by
    simpa [v] using vector_smul N M hm (sample_line hl) (-1) g (-g) hg' negW
      (by ext t; simp)
  have vs : testVector N M hm (f-g) subW = u-v := by
    calc
      _ = u + testVector N M hm (-g) negW :=
        vector_add hm hf negW subW (sub_eq_add_neg f g) (sample_line hl)
      _ = _ := by rw [neg,sub_eq_add_neg]
  have plus := (exact_form N d hd he hl hg ha (f+g) addW).2
  have minus := (exact_form N d hd he hl hg ha (f-g) subW).2
  change inner ℂ (testVector N M hm _ _) (T (testVector N M hm _ _)) = _ at plus minus
  rw [va, map_add, inner_add_left, inner_add_right, inner_add_right] at plus
  rw [vs, map_sub, inner_sub_left, inner_sub_right, inner_sub_right] at minus
  obtain ⟨_,_,_,hsa,_,_,_⟩ := proposition_5_3 N he hl hg ha
  have sym := hsa.isSymmetric
  have realSym : (inner ℂ v (T u)).re = (inner ℂ u (T v)).re := by
    rw [← show inner ℂ (T v) u = inner ℂ v (T u) from sym v u]
    exact inner_re_symm (𝕜 := ℂ) (T v) u
  have a := congrArg Complex.re plus
  have b := congrArg Complex.re minus
  simp only [Complex.add_re,Complex.sub_re] at a b
  change (inner ℂ u (T v)).re = _
  unfold mixedArithmetic mixedModel
  linarith only [a,b,realSym]

end LiLiuRemoteMixed

#print axioms LiLiuRemoteMixed.mixed_entry
