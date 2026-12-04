import RemoteLowOffDiagonal

noncomputable section
open ConditionalGoldbach Finset
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

def farResidueEnergy {r : ℕ} (N H : ℕ) (D : ℝ) (s : Fin r → ℂ)
    (z : EuclideanSpace ℂ (Fin r)) : ℝ :=
  let X := Real.exp (D*Real.log N)
  let A := range (⌊X⌋₊+1)
  let c := longResidueCoeff X s z
  ∑ n ∈ A, ∑ m ∈ A, if n=m ∨ H*N < n ∨ H*N < m then
    (c n * conj (c m) * residueSign N n m).re else 0

private lemma sign_symm (N n m : ℕ) : residueSign N n m = conj (residueSign N m n) := by
  have hn : (n : ZMod N) = -(m : ZMod N) ↔ (m : ZMod N) = -(n : ZMod N) := by
    constructor <;> intro h <;> rw [h,neg_neg]
  simp only [residueSign, mul_comm m n, (eq_comm : (m : ZMod N)=n ↔ (n : ZMod N)=m), ← hn]
  split_ifs <;> simp

private lemma sign_zero {N n m : ℕ} (h : ¬(m%N=n%N ∨ (m+n)%N=0)) :
    residueSign N n m = 0 := by
  have h₁ : (n : ZMod N) ≠ m := fun he => h (Or.inl ((ZMod.natCast_eq_natCast_iff' n m N).mp he).symm)
  have h₂ : (n : ZMod N) ≠ -(m : ZMod N) := by
    intro he
    have hsum : ((m+n : ℕ) : ZMod N) = 0 := by rw [Nat.cast_add,he,add_neg_cancel]
    exact h (Or.inr (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp hsum)))
  simp [residueSign,h₁,h₂]

private lemma extend_square {A B : Finset ℕ} (hsub : A ⊆ B) (U : ℕ → ℕ → ℝ)
    (h₁ : ∀ n ∉ A, ∀ m, U n m = 0) (h₂ : ∀ n m, m ∉ A → U n m = 0) :
    (∑ n ∈ A, ∑ m ∈ A, U n m) = ∑ n ∈ B, ∑ m ∈ B, U n m := by
  calc
    _ = ∑ n ∈ A, ∑ m ∈ B, U n m := sum_congr rfl fun n _ =>
      sum_subset hsub (fun m _ hm => h₂ n m hm)
    _ = _ := sum_subset hsub fun n _ hn => sum_eq_zero (fun m _ => h₁ n hn m)

/-- Splitting by height works for arbitrary finite coefficients vanishing at zero. -/
theorem residue_split_low_far {N : ℕ} (H K : ℕ) (c : ℕ → ℂ) (hc0 : c 0 = 0)
    (hc : ∀ n, n ∉ range (K+1) → c n = 0) :
    let A := range (K+1)
    let T := fun n m => (c n * conj (c m) * residueSign N n m).re
    (∑ n ∈ A, ∑ m ∈ A, T n m) - 2*(∑ n ∈ Icc 1 (H*N), ∑ m ∈ lowPartners N H n, T n m) =
      ∑ n ∈ A, ∑ m ∈ A, if n=m ∨ H*N < n ∨ H*N < m then T n m else 0 := by
  classical
  intro A T
  let M := H*N
  let R := range (max K M+1)
  let U := fun n m => if n < m ∧ m≤M then T n m else 0
  let V := fun n m => if n=m ∨ M < n ∨ M < m then T n m else 0
  have hsym (n m : ℕ) : T n m = T m n := by
    dsimp [T]
    rw [sign_symm N n m, ← Complex.conj_re (c m * conj (c n) * residueSign N m n)]
    simp only [map_mul, starRingEnd_self_apply]
    congr 1
    ring
  have hsub : A ⊆ R := by
    intro n h
    simp only [A,R,mem_range] at h ⊢
    omega
  have hu : (∑ n ∈ A, ∑ m ∈ A, U n m) =
      ∑ n ∈ Icc 1 M, ∑ m ∈ lowPartners N H n, T n m := by
    rw [extend_square hsub U (fun n hn m => by simp [U,T,hc n hn])
      (fun n m hm => by simp [U,T,hc m hm])]
    have hin (n : ℕ) : (∑ m ∈ lowPartners N H n, T n m) = ∑ m ∈ R, U n m := by
      calc
        _ = ∑ m ∈ lowPartners N H n, U n m := by
          apply sum_congr rfl
          intro m hm
          exact (ite_eq_left (mem_Ioc.mp (mem_filter.mp hm).1)).symm
        _ = _ := by
          apply sum_subset
          · intro m hm
            have hlt := (mem_Ioc.mp (mem_filter.mp hm).1).2
            change m ∈ range (max K (H*N)+1)
            exact mem_range.mpr (by omega)
          · intro m _ hm
            by_cases h : n < m ∧ m≤M
            · have hn : ¬(m%N=n%N ∨ (m+n)%N=0) := fun hres =>
                hm (mem_filter.mpr ⟨mem_Ioc.mpr h,hres⟩)
              simp [U,h,T,sign_zero hn]
            · simp [U,h]
    simp_rw [hin]
    symm
    apply sum_subset
    · intro n hn
      have hle := (mem_Icc.mp hn).2
      exact mem_range.mpr (by omega)
    · intro n _ hn
      apply sum_eq_zero
      intro m _
      by_cases he : n=0
      · simp [U,T,he,hc0]
      · have hbig : M < n := by simp only [mem_Icc] at hn; omega
        have hh : ¬(n < m ∧ m≤M) := by omega
        simp [U,hh]
  have hterm (n m : ℕ) : T n m = V n m + U n m + U m n := by
    rw [show U m n = (if m < n ∧ n≤M then T n m else 0) by simp only [U,hsym m n]]
    simp only [V,U]
    split_ifs <;> first | exfalso; omega | simp
  have hall : (∑ n ∈ A, ∑ m ∈ A, T n m) =
      (∑ n ∈ A, ∑ m ∈ A, V n m) + 2*(∑ n ∈ A, ∑ m ∈ A, U n m) := by
    rw [show (∑ n ∈ A, ∑ m ∈ A, T n m) = ∑ n ∈ A, ∑ m ∈ A, (V n m+U n m+U m n) from
      sum_congr rfl fun n _ => sum_congr rfl fun m _ => hterm n m]
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun n m => U m n)]
    ring
  change _ - _ = ∑ n ∈ A, ∑ m ∈ A, V n m
  rw [← hu,hall]
  ring

/-- Removing the low off-diagonal form leaves precisely the diagonal and all
pairs with an index exceeding H*N. The cutoff need not exceed H*N. -/
theorem long_sub_low_eq_far {N r : ℕ} (H : ℕ) (D : ℝ) (hX : 1 < Real.exp (D*Real.log N))
    (s : Fin r → ℂ) (z : EuclideanSpace ℂ (Fin r)) :
    longResidueEnergy N D s z - lowOffDiagonal N H (Real.exp (D*Real.log N)) s z =
      farResidueEnergy N H D s z := by
  let X := Real.exp (D*Real.log N)
  let c := longResidueCoeff X s z
  have hc0 : c 0 = 0 := by simp [c,longResidueCoeff,mangoldt]
  have hc (n : ℕ) (hn : n ∉ range (⌊X⌋₊+1)) : c n = 0 := by
    have hle : X ≤ (n:ℝ) := by
      have hh : ⌊X⌋₊ < n := by simpa using hn
      exact ((Nat.floor_lt (Real.exp_pos _).le).mp hh).le
    simp [c,longResidueCoeff,smoothedPerronWeight_eq_zero_of_le hX n hle,X]
  simpa only [longResidueEnergy,lowOffDiagonal,farResidueEnergy,Complex.re_sum] using
    residue_split_low_far (N:=N) H ⌊X⌋₊ c hc0 hc

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.long_sub_low_eq_far
