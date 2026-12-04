import TestCombinations
import DilationRank

namespace LiLiuCommonPhysicalFamily

open ConditionalGoldbach GoldbachSpectral435 GoldbachSpectral435.PhysicalTests

/-- The real vector space of physical test weights. -/
def weights : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | Nonempty (FiniteModelWeight f)}
  zero_mem' := ⟨⟨contDiff_const, 1/3, 2/3, by norm_num, by norm_num, by norm_num, by simp⟩⟩
  add_mem' := by
    rintro f g ⟨s⟩ ⟨t⟩
    refine ⟨⟨s.smooth.add t.smooth, min s.lower t.lower, max s.upper t.upper,
      lt_min s.lower_pos t.lower_pos, max_lt s.upper_lt_one t.upper_lt_one,
      (min_le_left ..).trans (s.lower_le_upper.trans (le_max_left ..)), ?_⟩⟩
    intro u h
    by_cases hf : f u = 0
    · have hg := t.mem_support_interval (u := u) (by intro hz; apply h; simp [hf, hz])
      exact ⟨(min_le_right ..).trans hg.1, hg.2.trans (le_max_right ..)⟩
    · have hi := s.mem_support_interval hf
      exact ⟨(min_le_left ..).trans hi.1, hi.2.trans (le_max_left ..)⟩
  smul_mem' := by
    rintro r f ⟨s⟩
    exact ⟨⟨contDiff_const.mul s.smooth, s.lower, s.upper, s.lower_pos, s.upper_lt_one,
      s.lower_le_upper, fun _ hu => s.mem_support_interval (mul_ne_zero_iff.mp hu).2⟩⟩

private theorem vector_congr {N M : ℕ} (hm : 0 < M) {f g : ℝ → ℝ}
    (wf : FiniteModelWeight f) (wg : FiniteModelWeight g) (h : f = g) :
    testVector N M hm f wf = testVector N M hm g wg := by
  subst g
  rfl

/-- Every finite family of real physical test vectors is realized, with all
its real linear combinations, by one linear family of weights at one dilation. -/
theorem exists_common_family {ι : Type*} [Fintype ι] {N : ℕ} [NeZero N]
    (big : Real.exp 10 < (N : ℝ)) (v : ι → HardySpace (alpha N) beta)
    (hv : ∀ i, v i ∈ tests N) :
    ∃ (d : ℕ) (hd : 0 < d) (F : (ι → ℝ) →ₗ[ℝ] (ℝ → ℝ)) (W : ∀ x, FiniteModelWeight (F x)),
      ∀ x, testVector N (d*N) (Nat.mul_pos hd (NeZero.pos N)) (F x) (W x) =
        ∑ i, (x i : ℂ) • v i := by
  classical
  have hi (i : ι) : ∃ (k : ℕ) (hk : 0 < k),
      AtScale N (k*N) (Nat.mul_pos hk (NeZero.pos N)) (v i) := hv i
  choose k hk hscale using hi
  let d := Finset.univ.sup k + 1
  have hd : 0 < d := Nat.zero_lt_succ _
  let hm := Nat.mul_pos hd (NeZero.pos N)
  have lifted (i : ι) : AtScale N (d*N) hm (v i) := by
    have hle : k i ≤ d := (Finset.le_sup (f := k) (Finset.mem_univ i)).trans (Nat.le_succ _)
    exact atScale_mono N _ _ big _ (Nat.mul_le_mul_right N hle) (hscale i)
  choose f wf hf using lifted
  let B := Pi.basisFun ℝ ι
  let U := B.constr ℝ (fun i => (⟨f i, ⟨wf i⟩⟩ : weights))
  let F := weights.subtype.comp U
  let W (x : ι → ℝ) : FiniteModelWeight (F x) := Classical.choice (U x).property
  let J := LiLiuDilationBridge.testFamily hm (sample_line big) F W
  have hJ (x : ι → ℝ) : J x = testVector N (d*N) hm (F x) (W x) := rfl
  have hB (i : ι) : J (B i) = v i := by
    rw [hJ, hf i]
    apply vector_congr
    change ((B.constr ℝ (fun j => (⟨f j, ⟨wf j⟩⟩ : weights)) (B i) : weights) : ℝ → ℝ) = f i
    rw [B.constr_basis]
  refine ⟨d, hd, F, W, fun x => ?_⟩
  rw [← hJ]
  have he := congrArg J (B.sum_repr x)
  simp only [map_sum, map_smul, B, Pi.basisFun_repr] at he
  rw [← he]
  exact Finset.sum_congr rfl (fun i _ => by
    rw [show J ((Pi.basisFun ℝ ι) i) = v i from hB i]
    exact RCLike.real_smul_eq_coe_smul (K := ℂ) (x i) (v i))

end LiLiuCommonPhysicalFamily

#print axioms LiLiuCommonPhysicalFamily.exists_common_family
