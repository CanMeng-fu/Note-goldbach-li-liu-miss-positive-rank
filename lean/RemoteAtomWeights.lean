import ConditionalGoldbach.Proofs.FiniteModelBasic
import FuDilatedDiscrepancy
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace LiLiuPositiveRank

open ConditionalGoldbach MeasureTheory Filter Set Metric
open scoped Topology

/-- Smooth unit-height pulses which retain exactly one sample on a fixed grid. -/
structure RemoteAtomWeights (M p : ℕ) (U : Set ℝ) where
  φ : ℕ → ℝ → ℝ
  finite : ∀ n, FiniteModelWeight (φ n)
  support_subset : ∀ n, tsupport (φ n) ⊆ U
  at_center : ∀ n, φ n ((p : ℝ) / M) = 1
  off_grid : ∀ n m, m ∈ Finset.range M → m ≠ p → φ n ((m : ℝ) / M) = 0
  bounds : ∀ n x, φ n x ∈ Icc 0 1
  eventually_zero_off : ∀ x, x ≠ (p : ℝ) / M → ∀ᶠ n in atTop, φ n x = 0

theorem exists_remote_atom_weights {M p : ℕ} (hp : 0 < p) (hpM : p < M)
    {U : Set ℝ} (hU : IsOpen U) (hu : (p : ℝ)/M ∈ U) :
    Nonempty (RemoteAtomWeights M p U) := by
  classical
  let u := (p : ℝ)/M
  have hM : 0 < (M : ℝ) := by exact_mod_cast (hp.trans hpM)
  have hunit : u ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (Nat.cast_pos.mpr hp) hM, (div_lt_one hM).mpr (Nat.cast_lt.mpr hpM)⟩
  let others := ((Finset.range M).erase p).image fun m : ℕ => (m : ℝ)/M
  have haway : u ∉ others := by
    rintro hmem
    obtain ⟨m, hm, he⟩ := Finset.mem_image.mp hmem
    have he' : (m : ℝ) = p := (div_left_inj₀ hM.ne').mp he
    exact (Finset.mem_erase.mp hm).1 (Nat.cast_injective he')
  let V := (U ∩ Ioo 0 1) ∩ (↑others : Set ℝ)ᶜ
  have hV : V ∈ 𝓝 u :=
    ((hU.inter isOpen_Ioo).inter others.finite_toSet.isClosed.isOpen_compl).mem_nhds
      ⟨⟨hu, hunit⟩, haway⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  let r : ℕ → ℝ := fun n => (ε/2) * (1 / ((n : ℝ)+1))
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hsmall (n : ℕ) : r n < ε := by
    have hn : 1 ≤ (n : ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have hinv : (1 : ℝ)/((n : ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr hn
    exact (mul_le_of_le_one_right (by positivity : 0 ≤ ε/2) hinv).trans_lt (by linarith)
  have hlimit : Tendsto r atTop (𝓝 0) := by
    simpa [r] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (ε/2)
  let B (n : ℕ) : ContDiffBump u := ⟨r n / 2, r n, by linarith [hr n], by linarith [hr n]⟩
  have hsup (n : ℕ) : tsupport (B n : ℝ → ℝ) ⊆ V :=
    (B n).tsupport_eq ▸ (closedBall_subset_ball (hsmall n)).trans hball
  have hinterval (n : ℕ) : tsupport (B n : ℝ → ℝ) = Icc (u-r n) (u+r n) := by
    rw [(B n).tsupport_eq, Real.closedBall_eq_Icc]
  have hends (n : ℕ) : u-r n ≤ u+r n := by linarith [hr n]
  refine ⟨⟨(fun n => (B n : ℝ → ℝ)), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro n
    have hi : Icc (u-r n) (u+r n) ⊆ V := hinterval n ▸ hsup n
    exact ⟨(B n).contDiff, u-r n, u+r n, (hi (left_mem_Icc.mpr (hends n))).1.2.1,
      (hi (right_mem_Icc.mpr (hends n))).1.2.2, hends n,
      (hinterval n ▸ subset_tsupport (B n : ℝ → ℝ))⟩
  · exact fun n x hx => (hsup n hx).1.1
  · exact fun n => (B n).one_of_mem_closedBall (mem_closedBall_self (B n).rIn_pos.le)
  · intro n m hm hne
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    exact (hsup n hmem).2 (Finset.mem_image.mpr ⟨m, Finset.mem_erase.mpr ⟨hne, hm⟩, rfl⟩)
  · exact fun n x => ⟨(B n).nonneg, (B n).le_one⟩
  · intro x hx
    filter_upwards [hlimit.eventually_lt_const (dist_pos.mpr hx)] with n hn
    exact (B n).zero_of_le_dist hn.le

namespace RemoteAtomWeights

variable {M p : ℕ} {U : Set ℝ} (R : RemoteAtomWeights M p U)

theorem ae_tendsto_zero : ∀ᵐ x : ℝ, Tendsto (fun n => R.φ n x) atTop (𝓝 0) := by
  filter_upwards [volume.ae_ne ((p : ℝ)/M)] with x hx
  apply tendsto_const_nhds.congr'
  filter_upwards [R.eventually_zero_off x hx] with n hn
  exact hn.symm

/-- The three affine arguments in a mixed signed convolution are special cases.
The measure can be volume restricted to the positive half-line. -/
theorem integral_mul_affine_tendsto_zero {μ : Measure ℝ} [NullSingletonClass μ]
    {f : ℝ → ℝ} (hf : Integrable f μ) (a b : ℝ) (hb : b ≠ 0) :
    Tendsto (fun n => ∫ x : ℝ, f x * R.φ n (a + b*x) ∂μ) atTop (𝓝 0) := by
  have hmes (n : ℕ) : AEStronglyMeasurable (fun x => f x * R.φ n (a+b*x)) μ :=
    hf.aestronglyMeasurable.mul (((R.finite n).continuous.comp
      (continuous_const.add (continuous_const.mul continuous_id))).aestronglyMeasurable)
  have hbd (n : ℕ) : ∀ᵐ x ∂μ, ‖f x * R.φ n (a+b*x)‖ ≤ ‖f x‖ := by
    filter_upwards with x
    rw [norm_mul, Real.norm_of_nonneg (R.bounds n _).1]
    exact mul_le_of_le_one_right (norm_nonneg _) (R.bounds n _).2
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => f x * R.φ n (a+b*x)) atTop (𝓝 0) := by
    filter_upwards [μ.ae_ne (((p : ℝ)/M-a)/b)] with x hx
    have hne : a+b*x ≠ (p : ℝ)/M := by
      intro he
      apply hx
      exact (eq_div_iff hb).mpr (by linarith only [he, mul_comm b x])
    apply tendsto_const_nhds.congr'
    filter_upwards [R.eventually_zero_off _ hne] with n hn
    simp [hn]
  simpa using tendsto_integral_of_dominated_convergence (fun x => ‖f x‖) hmes hf.norm hbd hlim

private theorem affine_product_tendsto {f : ℝ → ℝ} (hf : FiniteModelWeight f)
    (c a b : ℝ) (hb : b ≠ 0) :
    Tendsto (fun n => ∫ x in Ioi (0 : ℝ),
      (f x + c * R.φ n x) * (f (a+b*x) + c * R.φ n (a+b*x))) atTop
      (𝓝 (∫ x in Ioi (0 : ℝ), f x * f (a+b*x))) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let g (n : ℕ) (x : ℝ) := f x + c * R.φ n x
  obtain ⟨B, hB⟩ := hf.norm_bounded
  have hbound (n : ℕ) (x : ℝ) : ‖g n x‖ ≤ B + ‖c‖ := by
    apply (norm_add_le _ _).trans
    apply add_le_add
    · simpa only [Complex.norm_real] using hB x
    · rw [norm_mul, Real.norm_of_nonneg (R.bounds n x).1]
      exact mul_le_of_le_one_right (norm_nonneg c) (R.bounds n x).2
  let H := (Icc (0 : ℝ) 1).indicator (fun _ : ℝ => (B+‖c‖)^2)
  have hH : Integrable H μ := by
    have hvol : Integrable H volume :=
      (integrableOn_const (by simp [Real.volume_Icc])).integrable_indicator measurableSet_Icc
    exact hvol.integrableOn
  have hg (n : ℕ) : Continuous (g n) :=
    hf.continuous.add (continuous_const.mul (R.finite n).continuous)
  have hg' (n : ℕ) : AEStronglyMeasurable (fun x => g n x * g n (a+b*x)) μ :=
    ((hg n).mul ((hg n).comp (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable
  have hdom (n : ℕ) : ∀ᵐ x ∂μ, ‖g n x * g n (a+b*x)‖ ≤ H x := by
    filter_upwards with x
    by_cases hx : x ∈ Icc (0 : ℝ) 1
    · simp only [H, indicator_of_mem hx, norm_mul, sq]
      exact mul_le_mul (hbound n x) (hbound n _) (norm_nonneg _)
        ((norm_nonneg _).trans (hbound n x))
    · have hz (h : ℝ → ℝ) (hh : FiniteModelWeight h) : h x = 0 := by
        by_contra hn
        exact hx (Ioo_subset_Icc_self (hh.mem_support_unit hn))
      simp [H, hx, g, hz f hf, hz (R.φ n) (R.finite n)]
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n => g n x * g n (a+b*x)) atTop
      (𝓝 (f x * f (a+b*x))) := by
    filter_upwards [μ.ae_ne ((p : ℝ)/M), μ.ae_ne (((p : ℝ)/M-a)/b)] with x hx hy
    have hne : a+b*x ≠ (p : ℝ)/M := by
      intro he
      exact hy ((eq_div_iff hb).mpr (by linarith only [he, mul_comm b x]))
    apply tendsto_const_nhds.congr'
    filter_upwards [R.eventually_zero_off x hx, R.eventually_zero_off _ hne] with n hn hm
    simp [g, hn, hm]
  exact tendsto_integral_of_dominated_convergence H hg' hH hdom hlim

open GoldbachSpectral435.FiniteDiscrepancy

theorem continuousModel_perturb_tendsto (N d : ℕ) {f : ℝ → ℝ}
    (hf : FiniteModelWeight f) (c : ℝ) :
    Tendsto (fun n => continuousModel N d (fun x => f x+c*R.φ n x)) atTop
      (𝓝 (continuousModel N d f)) := by
  have hconv (y : ℝ) :
      Tendsto (fun n => signedConvolution (fun x => f x+c*R.φ n x) y)
        atTop (𝓝 (signedConvolution f y)) := by
    have hadd := R.affine_product_tendsto hf c y 1 (by norm_num)
    have hsub := R.affine_product_tendsto hf c y (-1) (by norm_num)
    simpa only [signedConvolution, differenceConvolution, sumConvolution, one_mul, neg_one_mul,
      add_comm y, sub_eq_add_neg] using (hadd.const_mul 2).sub hsub
  unfold continuousModel
  apply tendsto_finsetSum
  intro j _
  exact ((Complex.continuous_ofReal.tendsto _).comp (hconv _)).const_mul _

theorem mixedModel_tendsto_zero (N d : ℕ) {f : ℝ → ℝ} (hf : FiniteModelWeight f) :
    Tendsto (fun n => ((continuousModel N d (f+R.φ n)).re -
      (continuousModel N d (f-R.φ n)).re)/4) atTop (𝓝 0) := by
  have hplus := (Complex.continuous_re.tendsto _).comp (R.continuousModel_perturb_tendsto N d hf 1)
  have hminus := (Complex.continuous_re.tendsto _).comp (R.continuousModel_perturb_tendsto N d hf (-1))
  simpa [Function.comp_def, Pi.add_def, Pi.sub_def, sub_eq_add_neg] using (hplus.sub hminus).div_const 4

end RemoteAtomWeights
end LiLiuPositiveRank

#print axioms LiLiuPositiveRank.exists_remote_atom_weights
#print axioms LiLiuPositiveRank.RemoteAtomWeights.integral_mul_affine_tendsto_zero
#print axioms LiLiuPositiveRank.RemoteAtomWeights.mixedModel_tendsto_zero
