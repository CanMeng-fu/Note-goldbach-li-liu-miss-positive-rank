import CentralOddDiagonal
import DilatedResidueRank
import MirrorRieszBridge

namespace LiLiuPositiveRank

open ConditionalGoldbach GoldbachSpectral435 GoldbachSpectral435.FiniteDiscrepancy
open MeasureTheory Finset ArithmeticFunction LiLiuCentralOddDiagonal LiLiuDilationBridge

private theorem physicalWeight_ratio {N : ℕ} (hn : 0 < N) {u : ℝ} (hu : 0 < u) :
    ((N : ℝ)*u)^(2*alpha N) / (1+((N : ℝ)*u)^(-2*(beta-alpha N))) =
      physicalWeight N u := by
  have hp : 0 < (N : ℝ)*u := mul_pos (Nat.cast_pos.mpr hn) hu
  let L := Real.log ((N : ℝ)*u)
  let a := L * (2*alpha N)
  let b := L * (2*beta)
  rw [Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hp]
  change Real.exp a / (1 + Real.exp (L * (-2*(beta-alpha N)))) =
    1 / (Real.exp (2*alpha N*(-L)) + Real.exp (2*beta*(-L)))
  rw [show L * (-2*(beta-alpha N)) = a-b by dsimp [a,b]; ring,
    show 2*alpha N*(-L) = -a by dsimp [a]; ring,
    show 2*beta*(-L) = -b by dsimp [b]; ring, Real.exp_sub, Real.exp_neg, Real.exp_neg]
  have ha := Real.exp_pos a
  have hb := Real.exp_pos b
  field_simp

/-- The finite-model norm on a central test equals the physical energy with the frozen density. -/
theorem central_normFunctional_eq_physicalEnergy {N : ℕ} (hn : 0 < N) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 6 f) (hs : tsupport f ⊆ Set.Icc (3/8 : ℝ) (5/8)) :
    normFunctional N f (alpha N) = physicalEnergy N f := by
  let g := fun u : ℝ => physicalWeight N u * (f u/2-u*deriv f u)^2
  have hzero (u : ℝ) (hu : u ∉ Set.Ioi (0:ℝ)) : g u = 0 := by
    have h : u ∉ tsupport f := by
      intro hm
      exact hu (show 0 < u by linarith [(hs hm).1])
    simp [g, image_eq_zero_of_notMem_tsupport h, deriv_of_notMem_tsupport h]
  unfold normFunctional physicalEnergy
  change _ = (∫ u : ℝ, g u) / (2*Real.pi)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, div_eq_inv_mul]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hp : 0 < u := hu
  dsimp only
  rw [LiLiuMirrorRieszBridge.derivativeWeight_formula hp
    (hf.differentiable (by decide) u), mul_pow, Real.sq_sqrt hp.le]
  dsimp [g]
  rw [← physicalWeight_ratio hn hp]
  field_simp

private theorem reflected_model {N : ℕ} {f : ℝ → ℝ} (wf : FiniteModelWeight f)
    (reflect : ∀ u, f (1-u) = f u) :
    (continuousModel N 1 f).re =
      -(LiLiuPositiveRank.singularSeries N * ∫ u : ℝ, f u^2) := by
  obtain ⟨hD,hS,h1⟩ := FiniteModel.convolution_integer_values f wf
  have h2 : signedConvolution f 2 = 0 := by
    simpa only [Nat.cast_ofNat] using
      (show signedConvolution f (2:ℕ) = 0 by
        rw [signedConvolution,hD 2 (by decide), hS 2 le_rfl]; ring)
  have hmass : FiniteModel.modelMass f = ∫ u : ℝ, f u^2 := by
    unfold FiniteModel.modelMass
    simp_rw [reflect, ← sq]
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    by_cases h : f u = 0
    · simp [h]
    · exact (hu ⟨(wf.mem_support_unit h).1,(wf.mem_support_unit h).2.le⟩).elim
  simp [continuousModel,Finset.sum_range_succ,h1,show (1:ℝ)+1 = 2 by norm_num,h2,hmass,LiLiuHardyBridge.singularSeries_agrees,
    mul_comm]

private theorem reflected_goldbach {N : ℕ} [NeZero N] {f : ℝ → ℝ} (reflect : ∀ u, f (1-u)=f u) :
    goldbach N f = (∑ p ∈ (Ico 1 N).filter (fun p => p.Coprime N),
      vonMangoldt p * vonMangoldt (N-p) * f ((p:ℝ)/N)^2) / N := by
  rw [LiLiuPhysicalCountBridge.count_agrees]
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  have hle := (mem_Ico.mp (mem_filter.mp hp).1).2.le
  have hn : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [Nat.cast_sub hle,sub_div,div_self hn,reflect]
  ring

/-- A strict physical inequality on a real symmetric central family gives as many distinct
complex spectral indices as real test parameters. -/
theorem rank_of_symmetric_central_family {N m : ℕ} [NeZero N] (he : Even N)
    (hl : Real.exp 10 < (N : ℝ)) (hg : frozenLocalGRH N)
    (F : (Fin m → ℝ) →ₗ[ℝ] (ℝ → ℝ)) (smooth : ∀ x, ContDiff ℝ 6 (F x))
    (support : ∀ x, tsupport (F x) ⊆ Set.Icc (3/8 : ℝ) (5/8))
    (reflect : ∀ x u, F x (1-u) = F x u) {t : ℝ} (ht : 0 < t)
    (hdisc : ∀ x, (∑ i, x i^2) = 1 →
      t * physicalEnergy N (F x) < LiLiuPositiveRank.singularSeries N * (∫ u : ℝ, (F x u)^2) -
        (∑ p ∈ (Ico 1 N).filter (fun p => p.Coprime N),
          vonMangoldt p * vonMangoldt (N-p) * (F x ((p:ℝ)/N))^2) / N) :
    let H := Lp ℂ 2 (LiLiuPositiveRank.hardyMeasure N)
    ∃ (basis : HilbertBasis ℕ ℂ H) (μ : ℕ → ℝ) (T : H →L[ℂ] H),
      frozenRealizes N T ∧ IsCompactOperator T ∧ IsSelfAdjoint T ∧
      Summable (fun j => μ j^2) ∧ (∀ j, T (basis j) = (μ j : ℂ) • basis j) ∧
      ∃ ix : Fin m → ℕ, Function.Injective ix ∧ ∀ i, t < μ (ix i) := by
  let W (x) : FiniteModelWeight (F x) := ⟨smooth x,3/8,5/8,by norm_num,by norm_num,
    by norm_num,(subset_tsupport (F x)).trans (support x)⟩
  apply rank_of_dilated_residue_squares (d := 1) (by decide) he hl hg F W ht
  intro x hx
  have h := hdisc x hx
  rw [← reflected_goldbach (reflect x)] at h
  unfold residueExcess
  simp only [one_mul]
  change 0 < oddGram N (F x) - (t*normFunctional N (F x) (alpha N) +
    (continuousModel N 1 (F x)).re + sampleDiagonal N (F x))
  rw [central_normFunctional_eq_physicalEnergy (NeZero.pos N) (smooth x) (support x),
    reflected_model (W x) (reflect x)]
  linarith only [oddGram_add_goldbach N (F x),h]

end LiLiuPositiveRank

#print axioms LiLiuPositiveRank.central_normFunctional_eq_physicalEnergy
#print axioms LiLiuPositiveRank.rank_of_symmetric_central_family
