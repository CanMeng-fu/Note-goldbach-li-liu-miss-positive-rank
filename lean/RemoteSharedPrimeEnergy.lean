import RemoteSignedResidueRows
import RemotePrimeFiberCap
import RemotePrimeSampleDifference
import RemoteSelbergFixedNorm

noncomputable section
open Filter Finset ConditionalGoldbach LiLiuRemoteReflection
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped Topology ComplexConjugate

namespace LiLiuRemoteSelberg

/-- Grouping the common prime by its residue bounds all same-first-coordinate
terms using an actual odd-character column, with no absolute value on its row. -/
theorem shared_prime_row_energy {N : ℕ} [NeZero N] (he : Even N) (hn : 4≤N)
    (A S : Finset ℕ) (u b : ℕ→ℂ) (hunit : ∀ n∈A, n.Coprime N)
    {δ : ℝ} (hcap : ∀ a : (ZMod N)ˣ,
      (∑ n ∈ A.filter (fun n : ℕ => (n:ZMod N)=a.val), ‖u n‖^2) ≤ δ) :
    (∑ n ∈ A, ‖u n‖^2 * ‖∑ m ∈ S, b m*residueSign N n m‖^2) ≤
      2*δ*‖oddSample (fun χ : Character N => ∑ m ∈ S, b m*χ m)‖^2 := by
  classical
  let R := signedResidueRow N S b
  let F := fun (n : ℕ) (a : (ZMod N)ˣ) => if (n:ZMod N)=a.val then ‖u n‖^2*‖R a‖^2 else 0
  have hr (n : ℕ) (hn' : n∈A) : ‖u n‖^2*‖∑ m ∈ S, b m*residueSign N n m‖^2 =
      ∑ a : (ZMod N)ˣ, F n a := by
    let a := ZMod.unitOfCoprime n (hunit n hn')
    have ha : a.val=(n:ZMod N) := ZMod.coe_unitOfCoprime _ _
    rw [sum_eq_single a]
    · simp only [F,ha,ite_true,R]
      rw [show signedResidueRow N S b a = _ from signed_residue_row_eq S b (hunit n hn')]
    · intro y _ hy
      have hne : (n:ZMod N)≠y.val := fun h => hy (Units.ext (h.symm.trans ha.symm))
      simp [F,hne]
    · simp
  calc
    _ = ∑ a : (ZMod N)ˣ, ∑ n ∈ A, F n a := by
      rw [←sum_comm]
      exact sum_congr rfl hr
    _ ≤ ∑ a : (ZMod N)ˣ, δ*‖R a‖^2 := by
      apply sum_le_sum fun a _ => ?_
      rw [show (∑ n ∈ A,F n a) = (∑ n ∈ A.filter (fun n : ℕ => (n:ZMod N)=a.val), ‖u n‖^2)*‖R a‖^2 by
        rw [sum_mul,sum_filter]]
      exact mul_le_mul_of_nonneg_right (hcap a) (sq_nonneg _)
    _ = _ := by
      rw [←mul_sum]
      dsimp only [R]
      rw [signed_residue_rows_parseval N he hn S b]
      ring

/-- High common primes contribute little when the second endpoint ranges
over the full truncated prime column. -/
theorem eventually_shared_prime_energy {D c K η : ℝ} (hD : 1≤D) (hc : 0<c)
    (hK : 0≤K) (hη : 0<η) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → GRH N →
      let L := Real.log N
      let X := Real.exp (D*L)
      let M := ⌊X⌋₊
      let S := (range (M+1)).filter Nat.Prime
      ∀ A : Finset ℕ, A ⊆ Icc ⌈L^4⌉₊ M → (∀ n∈A, n.Coprime N) →
      ∀ s : ℂ, 0 ≤ s.re → ∀ t : ℝ, |t| ≤ K*L →
        (∑ n ∈ A, ‖longColumnCoeff X s n‖^2 *
          ‖∑ m ∈ S, longColumnCoeff X (line (c/L) t) m * residueSign N n m‖^2) ≤ η*L^2 := by
  obtain ⟨B,hB,hcol⟩ := eventually_longColumn_norm_fixed hc hK hD
  let C := B+1
  have hC : 0<C := by dsimp [C]; linarith
  let δ := η/(2*C^2)
  have hδ : 0<δ := by dsimp [δ]; positivity
  filter_upwards [hcol,eventually_long_sub_prime_sample hD zero_lt_one,
    eventually_prime_fiber_cap hD hδ,eventually_ge_atTop (4:ℕ)] with N hb hd hcap hn
  intro inst he hg L X M S A hA hunit s hs t ht
  have hL : 0<L := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hX : 1<X := Real.one_lt_exp_iff.mpr (mul_pos (by linarith) hL)
  let v := line (c/L) t
  let b := longColumnCoeff X v
  let P := oddSample (primeLongSample N D v)
  let G := oddSample (longSample N D v)
  have hr' (x y : ℝ) : (line x y).re=x := by simp [line]
  have hv : 0≤v.re := (hr' _ _).symm ▸ (div_pos hc hL).le
  have hnorm : ‖P‖ ≤ C*L := by
    have h₁ := hb inst he hg t ht
    have h₂ := hd inst he v hv
    have hh := norm_add_le (P-G) G
    rw [sub_add_cancel,norm_sub_rev P G] at hh
    change ‖G‖≤B*L at h₁
    change ‖G-P‖≤1*L at h₂
    dsimp only [C]
    linarith only [hh,h₁,h₂]
  have heq : oddSample (fun χ : Character N => ∑ m ∈ S, b m*χ m) = -P := by
    ext χ
    change _ * (∑ m ∈ S, b m*χ.val m) = -(_ * (-(∑ m ∈ S, b m*χ.val m)))
    ring
  have hmass (a : (ZMod N)ˣ) :
      (∑ n ∈ A.filter (fun n : ℕ => (n:ZMod N)=a.val), ‖longColumnCoeff X s n‖^2) ≤ δ := by
    apply le_trans (sum_le_sum (fun n _ => pow_le_pow_left₀ (norm_nonneg _) (longColumnCoeff_norm_le hX hs n) 2))
    exact hcap a.val _ ((filter_subset ..).trans hA) (fun n hn' => (mem_filter.mp hn').2)
  have h := shared_prime_row_energy he hn A S (longColumnCoeff X s) b hunit hmass
  rw [heq,norm_neg] at h
  apply h.trans
  calc
    _ ≤ 2*δ*(C*L)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (by positivity)
    _ = _ := by dsimp [δ]; field_simp

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.shared_prime_row_energy
#print axioms LiLiuRemoteSelberg.eventually_shared_prime_energy

