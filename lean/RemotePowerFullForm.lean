import RemotePolynomialPrefix
import FrozenOffDiagonalTransfer

noncomputable section
open Filter Finset ConditionalGoldbach LiLiuRemoteReflection
open GoldbachSpectral435.FiniteDiscrepancy (residueSign offDiagonalSign)
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

private def pairWeight (N n m : ℕ) : ℂ := if n ≠ m then residueSign N n m else 0

private theorem full_prefix {N r : ℕ} (D : ℝ) (s : Fin r → ℂ) (z : EuclideanSpace ℂ (Fin r)) :
    let X := Real.exp (D*Real.log N)
    let M := ⌊X⌋₊
    let f := longResidueCoeff X s z
    farOffDiagonal N 0 D s z = (∑ n ∈ Icc 1 M, ∑ m ∈ Icc 1 M,
      pairWeight N n m * f n * conj (f m)).re := by
  intro X M f
  have hf : f 0 = 0 := by simp [f, longResidueCoeff, mangoldt]
  let e (n m : ℕ) := (pairWeight N n m * f n * conj (f m)).re
  have hdrop (g : ℕ → ℝ) (hg : g 0 = 0) :
      ∑ n ∈ range (M+1), g n = ∑ n ∈ Icc 1 M, g n := by
    symm
    apply sum_subset (fun n hn => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hn).2))
    intro n hn hnot
    have hn0 : n = 0 := by
      simp only [mem_range, mem_Icc] at hn hnot
      omega
    simpa only [hn0] using hg
  calc
    _ = ∑ n ∈ range (M+1), ∑ m ∈ range (M+1), e n m := by
      apply sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
      change (if n ≠ m ∧ (0*N < n ∨ 0*N < m) then (f n*conj (f m)*residueSign N n m).re
        else 0) = e n m
      by_cases h : n = m
      · simp [e, pairWeight, h]
      · have hp : 0 < n ∨ 0 < m := by omega
        simp only [zero_mul, ite_eq_left (And.intro h hp), e, pairWeight, ite_eq_left h]
        exact congrArg Complex.re (by ring)
    _ = _ := by
      rw [hdrop _ (by simp [e, hf])]
      simp only [Complex.re_sum]
      exact sum_congr rfl fun n _ => hdrop _ (by simp [e, hf])

/-- The full von Mangoldt off-diagonal is uniformly small throughout the short power range. -/
theorem eventually_power_full_form_small {c θ : ℝ} (hc : 0<c) (hθ : 0<θ) :
    ∃ h : ℝ, 0<h ∧ ∀ A : ℝ, 0≤A →
      ∀ᶠ N : ℕ in atTop, let L := Real.log N
        let r := 2*max 1 ⌊L^2⌋₊
        ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
          (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ U):ℝ) ≤ θ*r ∧
          ∀ z ∈ U, ∀ v D : ℝ, 1≤D → D≤1+h →
            |farOffDiagonal N 0 D (fun j => shiftPoint c L v j) z| ≤
              Real.exp (-A*L)*‖z‖^2 := by
  obtain ⟨h,hh,hprefix⟩ := eventually_power_prefix_small hc hθ
  refine ⟨h,hh,?_⟩
  intro A hA
  filter_upwards [hprefix A hA, eventually_ge_atTop (2 : ℕ)] with N hp hn
  intro L r
  obtain ⟨U,hd,hU⟩ := hp
  refine ⟨U,hd,?_⟩
  intro z hz v D hD hcut
  let X := Real.exp (D*L)
  let M := ⌊X⌋₊
  have hL : 0 < L := Real.log_pos (by exact_mod_cast hn)
  have hX : 1 < X := Real.one_lt_exp_iff.mpr (mul_pos (by linarith) hL)
  have hlo : 1 ≤ M := (Nat.one_le_floor_iff _).mpr hX.le
  have hhi : (M : ℝ) ≤ Real.exp ((1+h)*L) :=
    (Nat.floor_le (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcut hL.le))
  have hw (n m : ℕ) : ‖pairWeight N n m‖ ≤ 1 := by
    unfold pairWeight residueSign
    split_ifs <;> norm_num
  have hzero (n : ℕ) (hn' : n ∈ Icc 1 M) (m : ℕ) (hm' : m ∈ Icc 1 M) (hadd : n+m<N) :
      pairWeight N n m = 0 := by
    by_cases he : n = m
    · simp [pairWeight, he]
    · have hz := LiLiuDilationShell.offDiagonalSign_eq_zero_of_add_lt (mem_Icc.mp hn').1
        (mem_Icc.mp hm').1 hadd
      simpa [offDiagonalSign, pairWeight, he] using hz
  rw [full_prefix]
  exact (Complex.abs_re_le_norm _).trans (hU z hz v X hX M hlo hhi (pairWeight N)
    (fun n _ m _ => hw n m) hzero)

theorem full_zero_far_gram {N r : ℕ} [NeZero N] (he : Even N) (hN : 4 ≤ N)
    (D : ℝ) (hX : 1 < Real.exp (D*Real.log N)) (s : Fin r → ℂ) (z : EuclideanSpace ℂ (Fin r)) :
    ‖∑ j, z j • oddSample (longSample N D (s j))‖^2 =
      finiteDiagonal N (Real.exp (D*Real.log N)) s z + farOffDiagonal N 0 D s z := by
  rw [long_synthesis_eq_residues he hN, ← far_eq_finite_add_off hN]
  simpa [lowOffDiagonal] using long_sub_low_eq_far (N := N) 0 D hX s z

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_power_full_form_small
#print axioms LiLiuRemoteSelberg.full_zero_far_gram
