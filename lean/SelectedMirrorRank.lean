import CentralMapIdentities
import CoefficientSelection
import MirrorPairTrace
import RealSpectralTests
import TestReality

namespace LiLiuSelectedMirror

open LiLiuPositiveRank LiLiuRemoteDetection LiLiuMirrorPairTrace
open MeasureTheory Filter ConditionalGoldbach GoldbachSpectral435

noncomputable def budget (r : ℕ) : ℝ :=
  Real.exp 2 / (2*Real.pi) * (1 + 256*(r:ℝ)^2*(∫ v : ℝ, deriv mirrorProfile v^2) /
    (∫ v : ℝ, mirrorProfile v^2))

theorem budget_pos (r : ℕ) : 0 < budget r := by
  have hA := mirror_mass_pos
  have hD := mirror_energy_pos
  unfold budget
  positivity

/-- The bound on the sum of all cell losses allows the heaviest cells to
be discarded. Every remaining real direction counts as a complex mode. -/
theorem rank_of_loss_trace {N r m : ℕ} [NeZero N] (hr : 0 < r) (hm : m ≤ 2*r)
    (he : Even N) (hl : Real.exp 10 < (N:ℝ)) (hg : frozenLocalGRH N) (ha : alpha N < beta)
    {b t : ℝ} (hb : 0 < b) (ht : 0 < t)
    (trace : (∑ i, pairLoss N r i) < ((2*r-m+1:ℕ):ℝ)*b)
    {A : ℝ} (price : t*A < LiLiuPositiveRank.singularSeries N - b)
    (normBound : ∀ x, (∑ i, x i^2) = 1 → physicalEnergy N (mirrorTest r x) ≤ A)
    (basis : HilbertBasis ℕ ℂ (HardySpace (alpha N) beta)) (μ : ℕ → ℝ)
    (eig : ∀ i, residualOperator ha N (basis i) = (μ i : ℂ) • basis i)
    (sq : Summable fun i => μ i ^ 2) :
    ∃ ix : Fin m → ℕ, Function.Injective ix ∧ ∀ i, t < μ (ix i) := by
  classical
  obtain ⟨e,cap⟩ := exists_embedding_of_weight_sum_lt hm _ (pairLoss_nonneg N r) hb trace
  let E := coefficientZeroFill e
  let J := (centralMap hl hr).comp E
  apply rank_from_real_pairings basis μ _ eig sq J ht
  · intro x y
    exact RCLike.conj_eq_iff_im.mp (PhysicalTests.inner_real N N hl (NeZero.pos N)
      _ _ (mirrorWeight hr (E x)) (mirrorWeight hr (E y)))
  · intro x y
    exact RCLike.conj_eq_iff_im.mp (PhysicalTests.residual_real N N (NeZero.pos N) he hl hg ha
      _ _ (mirrorWeight hr (E x)) (mirrorWeight hr (E y)))
  · intro x hx
    have unit : (∑ i, (E x i)^2) = 1 := (coefficientZeroFill_sq e x).trans hx
    have norm : ‖J x‖^2 ≤ A :=
      (centralMap_norm_sq hl hr (E x)).trans_le (normBound (E x) unit)
    have loss : (∑ i, (E x i)^2 * pairLoss N r i) ≤ b := calc
      _ = ∑ i, (x i)^2 * pairLoss N r (e i) := coefficientZeroFill_weighted_sq e x _
      _ ≤ ∑ i, (x i)^2 * b := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (cap i) (sq_nonneg _))
      _ = b := by rw [← Finset.sum_mul,hx,one_mul]
    have quad := centralMap_quadratic he hl hg ha hr (E x)
    rw [physicalForm_eq (NeZero.pos N) hr,unit,mul_one] at quad
    change _ < (inner ℂ (centralMap hl hr (E x)) (residualOperator ha N (centralMap hl hr (E x)))).re
    exact ((mul_le_mul_of_nonneg_left norm ht.le).trans_lt price).trans_le
      ((sub_le_sub_left loss _).trans_eq quad.symm)

theorem full_rank_at_spare_scale {N k s : ℕ} [NeZero N] (hs : 2 ≤ s) (hsk : s ≤ k)
    (he : Even N) (hl : Real.exp 10 < (N:ℝ)) (hg : frozenLocalGRH N) (ha : alpha N < beta)
    (htrace : ∀ r : ℕ, 0 < r → (∑ i, pairLoss N r i) ≤
      (r:ℝ)*LiLiuPositiveRank.singularSeries N/(2*k))
    {A : ℝ} (up : 0 < A)
    (normBound : ∀ x : Fin (2*((k+s+1)/2)) → ℝ,
      (∑ i, x i^2) = 1 → physicalEnergy N (mirrorTest ((k+s+1)/2) x) ≤ A)
    (basis : HilbertBasis ℕ ℂ (HardySpace (alpha N) beta)) (μ : ℕ → ℝ)
    (eig : ∀ i, residualOperator ha N (basis i) = (μ i : ℂ) • basis i)
    (sq : Summable fun i => μ i ^ 2) :
    ∃ ix : Fin k → ℕ, Function.Injective ix ∧ ∀ i,
      ((1-1/(s:ℝ))*LiLiuPositiveRank.singularSeries N)/A < μ (ix i) := by
  let r := (k+s+1)/2
  let σ := LiLiuPositiveRank.singularSeries N
  obtain ⟨σ₀,h₀,floor⟩ := frozen_product_and_floor.2
  have hp : 0 < σ := h₀.trans_le (floor N)
  have hr : 0 < r := by dsimp [r]; omega
  have hkr : k ≤ 2*r := by dsimp [r]; omega
  have rk : (r:ℝ) ≤ k := by exact_mod_cast (show r ≤ k by dsimp [r]; omega)
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have sp : 1 < (s:ℝ) := by exact_mod_cast (show 1 < s by omega)
  have spos : 0 < (s:ℝ) := zero_lt_one.trans sp
  let b := σ/(2*s)
  have bp : 0 < b := by dsimp [b]; positivity
  have tpos := div_pos (mul_pos (sub_pos.mpr ((div_lt_one spos).mpr sp)) hp) up
  apply rank_of_loss_trace hr hkr he hl hg ha bp tpos _ _ normBound basis μ eig sq
  · have hhalf : (r:ℝ)*σ/(2*k) ≤ σ/2 := (div_le_iff₀ (by positivity)).mpr (by nlinarith [mul_le_mul_of_nonneg_right rk hp.le])
    have count : (s:ℝ) < ((2*r-k+1:ℕ):ℝ) := by exact_mod_cast (show s < 2*r-k+1 by dsimp [r]; omega)
    have id : (s:ℝ)*b = σ/2 := by dsimp [b]; field_simp
    exact ((htrace r hr).trans hhalf).trans_lt (id ▸ mul_lt_mul_of_pos_right count bp)
  · rw [div_mul_cancel₀ _ up.ne']
    dsimp [b]
    field_simp
    linarith

end LiLiuSelectedMirror

#print axioms LiLiuSelectedMirror.rank_of_loss_trace
#print axioms LiLiuSelectedMirror.full_rank_at_spare_scale
