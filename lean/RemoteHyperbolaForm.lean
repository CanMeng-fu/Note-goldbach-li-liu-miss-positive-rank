import RemoteOrderedResidueMass
import RemotePrimeRatioExpansion

noncomputable section
open Finset ConditionalGoldbach
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

/-- Ordered distinct residue pairs retained by a mask. -/
def maskedResidueForm {r : ℕ} (N M : ℕ) (X : ℝ) (s : Fin r → ℂ)
    (z : EuclideanSpace ℂ (Fin r)) (Q : ℕ → ℕ → Prop) [DecidableRel Q] : ℝ :=
  let f := longResidueCoeff X s z
  ∑ n ∈ range (M+1), ∑ m ∈ range (M+1), if Q n m then
    (f n * conj (f m) * residueSign N n m).re else 0

/-- Below a product cutoff the square-root weight costs only one factor of
sqrt(P) against the reciprocal mass of equal and opposite residue classes.
The bound permits further arbitrary deletions of ordered pairs. -/
theorem masked_hyperbola_bound {N M r : ℕ} [NeZero N] (he : Even N)
    (hN : 4≤N) (hM : N≤M) {X P : ℝ} (hX : 1<X)
    (s : Fin r → ℂ) (hs : ∀ i, 0≤(s i).re) (z : EuclideanSpace ℂ (Fin r))
    (Q : ℕ → ℕ → Prop) [DecidableRel Q]
    (hQ : ∀ n m, Q n m → 0 < n ∧ 0 < m ∧ n≠m ∧ (n:ℝ)*m≤P) :
    |maskedResidueForm N M X s z Q| ≤
        (12*(1+Real.log M)^4*Real.sqrt P/(N:ℝ))*(r:ℝ)*‖z‖^2 := by
  let V := ∑ i, ‖z i‖
  let L := 1+Real.log M
  let A := (V*L)^2*Real.sqrt P
  have hA : 0≤A := by dsimp [A]; positivity
  have hV : 0≤V := sum_nonneg fun i _ => norm_nonneg _
  have hL : 0≤L := by dsimp [L]; linarith only [Real.log_natCast_nonneg M]
  have hsq : V^2 ≤ (r:ℝ)*‖z‖^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [V] using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin r => (1:ℝ)) (fun i => ‖z i‖)
  let f := longResidueCoeff X s z
  have hcol {n : ℕ} (hn : 0<n) (hnM : n≤M) :
      ‖f n‖ ≤ (V*L)/Real.sqrt n := by
    have hmang : mangoldt n ≤ L := by
      have hh := Real.log_le_log (Nat.cast_pos.mpr hn) (Nat.cast_le.mpr hnM : (n:ℝ)≤M)
      dsimp [L]; linarith only [hh,ArithmeticFunction.vonMangoldt_le_log (n:=n)]
    rw [show f n = ∑ i,z i*longColumnCoeff X (s i) n from synthesis_column X s z n]
    calc
      _ ≤ ∑ i, ‖z i*longColumnCoeff X (s i) n‖ := norm_sum_le .. 
      _ ≤ ∑ i, ‖z i‖*(L/Real.sqrt n) := sum_le_sum fun i _ => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((longColumnCoeff_norm_le hX (hs i) n).trans
          (div_le_div_of_nonneg_right hmang (Real.sqrt_nonneg _))) (norm_nonneg _)
      _ = _ := by rw [←sum_mul]; dsimp [V]; ring
  let F (n m : ℕ) := if Q n m then (f n*conj (f m)*residueSign N n m).re else 0
  have hpoint {n m : ℕ} (hnM : n≤M) (hmM : m≤M) : |F n m| ≤ A*orderedReciprocal N n m := by
    by_cases h : Q n m
    · obtain ⟨hn,hm,hne,hprod⟩ := hQ n m h
      by_cases hclass : (n:ZMod N)=m ∨ (n:ZMod N)=-(m:ZMod N)
      · have hs1 : ‖residueSign N n m‖≤1 := by unfold residueSign; split_ifs <;> norm_num
        have hp : 0<(n:ℝ)*m := mul_pos (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hm)
        have hroot := Real.sqrt_le_sqrt hprod
        have hrootp := Real.sqrt_pos.mpr hp
        rw [show F n m = _ from ite_eq_left h,orderedReciprocal,ite_eq_left ⟨hn,hm,hne,hclass⟩]
        calc
          _ ≤ ‖f n*conj (f m)*residueSign N n m‖ := Complex.abs_re_le_norm _
          _ ≤ ‖f n‖*‖f m‖ := by
            rw [norm_mul,norm_mul,Complex.norm_conj]; exact mul_le_of_le_one_right (by positivity) hs1
          _ ≤ (V*L/Real.sqrt n)*(V*L/Real.sqrt m) := mul_le_mul (hcol hn hnM) (hcol hm hmM)
            (norm_nonneg _) (div_nonneg (mul_nonneg hV hL) (Real.sqrt_nonneg _))
          _ = (V*L)^2/Real.sqrt ((n:ℝ)*m) := by rw [Real.sqrt_mul (Nat.cast_nonneg n)]; ring
          _ ≤ A*(1/((n:ℝ)*m)) := by
            rw [div_le_iff₀ hrootp]
            dsimp only [A]
            calc
              _ = (V*L)^2*Real.sqrt ((n:ℝ)*m)*(1/((n:ℝ)*m))*Real.sqrt ((n:ℝ)*m) := by
                rw [show (V*L)^2*Real.sqrt ((n:ℝ)*m)*(1/((n:ℝ)*m))*Real.sqrt ((n:ℝ)*m) =
                  (V*L)^2*(Real.sqrt ((n:ℝ)*m)^2/((n:ℝ)*m)) by ring,
                  Real.sq_sqrt hp.le,div_self hp.ne',mul_one]
              _ ≤ _ := by gcongr
      · have hz : residueSign N n m = 0 := by
          simp [residueSign,(not_or.mp hclass).1,(not_or.mp hclass).2]
        simp [F,h,hz,orderedReciprocal,hclass]
    · rw [show F n m = 0 from ite_eq_right h,abs_zero]
      exact mul_nonneg hA (orderedReciprocal_nonneg ..)
  change |∑ n ∈ range (M+1), ∑ m ∈ range (M+1), F n m| ≤ _
  calc
    _ ≤ ∑ n ∈ range (M+1), ∑ m ∈ range (M+1), |F n m| :=
      (Finset.abs_sum_le_sum_abs ..).trans (sum_le_sum fun n _ => Finset.abs_sum_le_sum_abs ..)
    _ ≤ ∑ n ∈ range (M+1), ∑ m ∈ range (M+1), A*orderedReciprocal N n m :=
      sum_le_sum fun n hn => sum_le_sum fun m hm => hpoint (by simpa using hn) (by simpa using hm)
    _ = A*(∑ n ∈ range (M+1), ∑ m ∈ range (M+1), orderedReciprocal N n m) := by simp only [mul_sum]
    _ ≤ A*(12*L^2/(N:ℝ)) := mul_le_mul_of_nonneg_left (ordered_reciprocal_mass_le he hN hM) hA
    _ = (12*L^4*Real.sqrt P/(N:ℝ))*V^2 := by dsimp only [A]; ring
    _ ≤ (12*L^4*Real.sqrt P/(N:ℝ))*((r:ℝ)*‖z‖^2) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = _ := by ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.masked_hyperbola_bound
