import RemoteLowRemoval
import RemoteSelbergSignedForm
import ConditionalGoldbach.Proofs.SpectralDiagonalTrace

noncomputable section
open ConditionalGoldbach LiLiuKernelIndex LiLiuPositiveRank Finset Complex
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

def finiteDiagonal {r : ℕ} (N : ℕ) (X : ℝ) (s : Fin r → ℂ) (z : EuclideanSpace ℂ (Fin r)) : ℝ :=
  ∑ n ∈ range (⌊X⌋₊+1), if n.Coprime N then ‖longResidueCoeff X s z n‖^2 else 0

def farOffDiagonal {r : ℕ} (N H : ℕ) (D : ℝ) (s : Fin r → ℂ) (z : EuclideanSpace ℂ (Fin r)) : ℝ :=
  let X := Real.exp (D*Real.log N)
  let A := range (⌊X⌋₊+1)
  let c := longResidueCoeff X s z
  ∑ n ∈ A, ∑ m ∈ A, if n ≠ m ∧ (H*N < n ∨ H*N < m) then
    (c n * conj (c m) * residueSign N n m).re else 0

def analyticDiagonal {r : ℕ} (N : ℕ) (s : Fin r → ℂ) (z : EuclideanSpace ℂ (Fin r)) : ℝ :=
  (∑ i, ∑ j, z i*conj (z j)*diagonalSeries N (s i+conj (s j))).re

def modelHardyDeduction {r : ℕ} (N : ℕ) [NeZero N] (s : Fin r ↪ Point N) (τ : ℝ)
    (z : EuclideanSpace ℂ (Fin r)) : ℝ :=
  (∑ i, ∑ j, z i*conj (z j)*(continuedModel N (s i).1 (conj (s j).1) +
    (τ:ℂ)*((1+(s i).1)*(1+conj (s j).1))*evaluationGram N (s i).1 (s j).1)).re

theorem grid_eq_analytic_add_model {r : ℕ} (N : ℕ) [NeZero N] (s : Fin r ↪ Point N) (τ : ℝ)
    (z : EuclideanSpace ℂ (Fin r)) :
    gridDeduction N s τ z = analyticDiagonal N (fun i => (s i).1) z + modelHardyDeduction N s τ z := by
  simp only [gridDeduction,analyticDiagonal,modelHardyDeduction,← Complex.add_re,← sum_add_distrib]
  exact congrArg Complex.re (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring)

private theorem sign_diag {N : ℕ} (hN : 4 ≤ N) (n : ℕ) :
    residueSign N n n = (if n.Coprime N then (1:ℂ) else 0) := by
  by_cases h : n.Coprime N
  · have hn : (n : ZMod N) ≠ -(n : ZMod N) := by
      intro he
      have hh : ((2*n : ℕ) : ZMod N) = 0 := by
        rw [Nat.cast_mul,Nat.cast_ofNat,two_mul,← eq_neg_iff_add_eq_zero]
        exact he
      have hd := h.symm.dvd_of_dvd_mul_right ((ZMod.natCast_eq_zero_iff _ _).mp hh)
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      omega
    simp [residueSign,Nat.coprime_mul_iff_left,hn]
  · simp [residueSign,Nat.coprime_mul_iff_left,h]

/-- Splitting off the diagonal of the finite far sum for arbitrary coefficients. -/
theorem residue_split_diagonal {N : ℕ} (hN : 4 ≤ N) (H : ℕ) (A : Finset ℕ) (c : ℕ → ℂ) :
    (∑ n ∈ A, ∑ m ∈ A, if n=m ∨ H*N < n ∨ H*N < m then
      (c n*conj (c m)*residueSign N n m).re else 0) =
      (∑ n ∈ A, if n.Coprime N then ‖c n‖^2 else 0) +
      ∑ n ∈ A, ∑ m ∈ A, if n ≠ m ∧ (H*N < n ∨ H*N < m) then
        (c n*conj (c m)*residueSign N n m).re else 0 := by
  classical
  let K (n m : ℕ) := (c n*conj (c m)*residueSign N n m).re
  let diag (n : ℕ) := if n.Coprime N then ‖c n‖^2 else 0
  have hd (n : ℕ) : K n n = diag n := by
    simp only [K,diag,sign_diag hN,Complex.mul_conj']
    split_ifs <;> simp [← Complex.ofReal_pow]
  change (∑ n ∈ A, ∑ m ∈ A, if n=m ∨ H*N < n ∨ H*N < m then K n m else 0) =
    (∑ n ∈ A, diag n) + ∑ n ∈ A, ∑ m ∈ A, if n ≠ m ∧ (H*N < n ∨ H*N < m) then K n m else 0
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro n hn
  rw [← show (∑ m ∈ A, if m=n then diag n else 0) = diag n by simp [hn], ← sum_add_distrib]
  apply sum_congr rfl
  intro m _
  by_cases h : n=m
  · subst m
    simp [hd]
  · simp [h,Ne.symm h]

theorem far_eq_finite_add_off {N r : ℕ} (hN : 4 ≤ N) (H : ℕ) (D : ℝ)
    (s : Fin r → ℂ) (z : EuclideanSpace ℂ (Fin r)) :
    farResidueEnergy N H D s z = finiteDiagonal N (Real.exp (D*Real.log N)) s z +
      farOffDiagonal N H D s z := residue_split_diagonal hN H _ _

private def phase (a : ℕ) (t : ℝ) : ℂ := ((a+1 : ℕ):ℂ)^(-I*t)

private def density (N a : ℕ) (σ : ℝ) : ℝ :=
  diagonalCoefficient N a * ((a+1 : ℕ):ℝ)^(-2*σ)

theorem diagonalCoefficient_cast (N a : ℕ) :
    (diagonalCoefficient N a : ℂ) = GoldbachSpectral435.diagCoeff N a := by
  unfold diagonalCoefficient GoldbachSpectral435.diagCoeff
  split_ifs <;> push_cast <;> rfl

private lemma kernel_factor (N a : ℕ) (σ t v : ℝ) :
    (if (a+1).Coprime N then (mangoldt (a+1):ℂ)^2 /
      ((a+1:ℕ):ℂ)^(1+(line σ t+conj (line σ v))) else 0) =
      (density N a σ : ℂ) * (phase a t * conj (phase a v)) := by
  let n := a+1
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero a)
  have harg : (n:ℂ).arg ≠ Real.pi := by
    rw [← Complex.ofReal_natCast,Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)]
    exact Real.pi_ne_zero.symm
  dsimp only [density,diagonalCoefficient,phase]
  rw [show a+1=n by rfl]
  split_ifs with h
  · rw [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,
      Complex.ofReal_cpow (Nat.cast_nonneg n),Complex.ofReal_natCast]
    rw [div_eq_mul_inv, ← Complex.cpow_neg, div_eq_mul_inv,
      show (n:ℂ)⁻¹ = (n:ℂ)^(-(1:ℂ)) by rw [Complex.cpow_neg,Complex.cpow_one]]
    have hconj : conj ((n:ℂ)^(-I*v)) = (n:ℂ)^(conj (-I*v)) := by
      simpa only [map_natCast] using (Complex.cpow_conj (n:ℂ) (-I*v) harg).symm
    rw [hconj]
    rw [mul_assoc, mul_assoc, ← Complex.cpow_add _ _ hn, ← Complex.cpow_add _ _ hn,
      ← Complex.cpow_add _ _ hn]
    congr 2
    simp [line]
    ring
  · simp

private theorem analytic_hasSum {r : ℕ} (N : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (t : Fin r → ℝ) (z : EuclideanSpace ℂ (Fin r)) :
    HasSum (fun a : ℕ => density N a σ * ‖∑ j, z j*phase a (t j)‖^2)
      (analyticDiagonal N (fun j => line σ (t j)) z) := by
  let w i j := line σ (t i)+conj (line σ (t j))
  let f i j (n : ℕ) : ℂ := if 0 < n ∧ n.Coprime N then
    (mangoldt n:ℂ)^2/(n:ℂ)^(1+w i j) else 0
  have hentry (i j : Fin r) : HasSum (fun a : ℕ => (density N a σ : ℂ) *
      (phase a (t i)*conj (phase a (t j)))) (diagonalSeries N (w i j)) := by
    have hw : 0 < (w i j).re := by simp [w,line]; linarith
    have hs : Summable (f i j) := by
      apply Summable.of_norm
      simpa only [f,apply_ite norm,norm_zero] using diagonalSeries_summable N hw
    have hh := ((hasSum_nat_add_iff' 1).mpr hs.hasSum)
    have hzero : f i j 0 = 0 := by simp [f]
    simp only [sum_range_one,hzero,sub_zero] at hh
    change HasSum _ (∑' n, f i j n)
    apply hh.congr_fun
    intro a
    simpa only [f,Nat.succ_pos,true_and] using (kernel_factor N a σ (t i) (t j)).symm
  have hs := hasSum_sum (s:=univ) (fun i _ => hasSum_sum (s:=univ) (fun j _ =>
    (hentry i j).mul_left (z i*conj (z j))))
  apply (RCLike.hasSum_re ℂ hs).congr_fun
  intro a
  symm
  change (∑ i, ∑ j, z i*conj (z j)*((density N a σ:ℂ)*(phase a (t i)*conj (phase a (t j))))).re = _
  have sqeq (x : ℂ) : ((‖x‖^2:ℝ):ℂ) = x*conj x := by rw [Complex.mul_conj',Complex.ofReal_pow]
  rw [← Complex.ofReal_re (density N a σ * ‖∑ j, z j*phase a (t j)‖^2), Complex.ofReal_mul,sqeq]
  apply congrArg Complex.re
  rw [map_sum,sum_mul,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun j _ => by rw [map_mul]; ring

theorem analytic_diagonal_rows {r : ℕ} (N : ℕ) {σ : ℝ} (hσ : 0 < σ)
    (t : Fin r → ℝ) (z : EuclideanSpace ℂ (Fin r)) :
    (∑' a : ℕ, diagonalCoefficient N a * ((a+1 : ℕ):ℝ)^(-2*σ) *
      ‖∑ j, z j * ((a+1 : ℕ):ℂ)^(-I*(t j))‖^2) =
        analyticDiagonal N (fun j => line σ (t j)) z :=
  (analytic_hasSum N hσ t z).tsum_eq

private theorem finite_hasSum {r : ℕ} (N : ℕ) {X : ℝ} (hX : 1 < X)
    (σ : ℝ) (t : Fin r → ℝ) (z : EuclideanSpace ℂ (Fin r)) :
    HasSum (fun a : ℕ => density N a σ * (smoothedPerronWeight X (a+1))^2 *
      ‖∑ j, z j*phase a (t j)‖^2) (finiteDiagonal N X (fun j => line σ (t j)) z) := by
  let s j := line σ (t j)
  let f (n : ℕ) := if n.Coprime N then ‖longResidueCoeff X s z n‖^2 else 0
  have hf : HasSum f (finiteDiagonal N X s z) := by
    apply hasSum_sum_of_ne_finset_zero (s:=range (⌊X⌋₊+1))
    intro n hn
    have hle : X ≤ (n:ℝ) := ((Nat.floor_lt (by linarith)).mp (by simpa using hn)).le
    simp [f,longResidueCoeff,smoothedPerronWeight_eq_zero_of_le hX n hle]
  have hf' := (hasSum_nat_add_iff' 1).mpr hf
  have hz : f 0 = 0 := by simp [f,longResidueCoeff,mangoldt]
  simp only [sum_range_one,hz,sub_zero] at hf'
  apply hf'.congr_fun
  intro a
  let n := a+1
  have hnr : 0 < (n:ℝ) := by exact_mod_cast Nat.succ_pos a
  have hnc : (n:ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
  have hphase (j : Fin r) : phaseSample s n j = (((n:ℝ)^(-σ):ℝ):ℂ)*phase a (t j) := by
    change (n:ℂ)^(-line σ (t j)) = ((↑((n:ℝ)^(-σ))):ℂ)*((n:ℂ)^(-I*(t j)))
    rw [Complex.ofReal_cpow hnr.le,Complex.ofReal_natCast,← Complex.cpow_add _ _ hnc]
    congr 1
    simp [line]
    ring
  have hpoly : (∑ j, z j*phaseSample s n j) =
      ((↑((n:ℝ)^(-σ))):ℂ)*(∑ j, z j*phase a (t j)) := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by rw [hphase]; ring
  have hrpow : ((n:ℝ)^(-σ))^2 = (n:ℝ)^(-2*σ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnr.le]
    congr 1
    norm_num
    ring
  dsimp only [f,density,diagonalCoefficient]
  rw [show a+1=n by rfl]
  split_ifs with h
  · rw [longResidueCoeff_eq_phaseSample X s z (show 1 ≤ n from Nat.succ_pos a),hpoly]
    simp only [norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,div_pow,
      Real.sq_sqrt hnr.le,hrpow]
    ring
  · ring

/-- The analytic diagonal in excess of the smoothed finite diagonal is an
absolutely summable nonnegative weighted phase energy. -/
theorem analytic_sub_finite_eq_tsum {r : ℕ} (N : ℕ) {σ X : ℝ} (hσ : 0 < σ) (hX : 1 < X)
    (t : Fin r → ℝ) (z : EuclideanSpace ℂ (Fin r)) :
    analyticDiagonal N (fun j => line σ (t j)) z - finiteDiagonal N X (fun j => line σ (t j)) z =
      ∑' a : ℕ, diagonalCoefficient N a * ((a+1 : ℕ):ℝ)^(-2*σ) *
        (1-(smoothedPerronWeight X (a+1))^2) *
        ‖∑ j, z j * ((a+1 : ℕ):ℂ)^(-I*(t j))‖^2 := by
  symm
  apply HasSum.tsum_eq
  apply ((analytic_hasSum N hσ t z).sub (finite_hasSum N hX σ t z)).congr_fun
  intro a
  dsimp only [density,phase]
  ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.far_eq_finite_add_off
#print axioms LiLiuRemoteSelberg.grid_eq_analytic_add_model
#print axioms LiLiuRemoteSelberg.diagonalCoefficient_cast
#print axioms LiLiuRemoteSelberg.analytic_sub_finite_eq_tsum
#print axioms LiLiuRemoteSelberg.analytic_diagonal_rows
