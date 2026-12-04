import RemoteMellinBalancedBlocks

noncomputable section
open Finset ArithmeticFunction ConditionalGoldbach
namespace LiLiuRemoteSelberg

def productFiber (P : Finset (ℕ×ℕ)) (n : ℕ) := P.filter (fun e => e.1*e.2=n)

def blockConvolution (P : Finset (ℕ×ℕ)) (a : ℕ→ℝ) (n : ℕ) :=
  ∑ e∈productFiber P n,a e.1*vonMangoldt e.2

/-- All factorizations at one product share a total Mangoldt weight
at most log n, including when the rectangle is further restricted. -/
theorem product_fiber_weight (P : Finset (ℕ×ℕ)) {n : ℕ} (hn : 0<n) :
    (∑ e∈productFiber P n,vonMangoldt e.2)≤Real.log n := by
  have hsub : productFiber P n⊆n.divisorsAntidiagonal := fun e he =>
    Nat.mem_divisorsAntidiagonal.mpr ⟨(mem_filter.mp he).2,hn.ne'⟩
  apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)).trans_eq
  rw [Nat.sum_divisorsAntidiagonal' (f:=fun _ j => vonMangoldt j),vonMangoldt_sum]

theorem block_convolution_energy {X : ℕ} (P : Finset (ℕ×ℕ)) (hP : ∀ e∈P,e.1*e.2∈Icc 1 X)
    (a : ℕ→ℝ) :
    (∑ n∈Icc 1 X,(blockConvolution P a n)^2*(n:ℝ)⁻¹)≤
      Real.log X*∑ e∈P,((a e.1)^2*(e.1:ℝ)⁻¹)*(vonMangoldt e.2*(e.2:ℝ)⁻¹) := by
  let g (e : ℕ×ℕ) := ((a e.1)^2*(e.1:ℝ)⁻¹)*(vonMangoldt e.2*(e.2:ℝ)⁻¹)
  have hrow (n : ℕ) (hn : n∈Icc 1 X) :
      (blockConvolution P a n)^2*(n:ℝ)⁻¹≤Real.log X*∑ e∈productFiber P n,g e := by
    let F := productFiber P n
    let c (e : ℕ×ℕ) := Real.sqrt (vonMangoldt e.2)
    have hc (e : ℕ×ℕ) : (c e)^2=vonMangoldt e.2 := Real.sq_sqrt vonMangoldt_nonneg
    have ha : blockConvolution P a n=∑ e∈F,c e*(a e.1*c e) := by
      apply sum_congr rfl fun e _ => ?_; rw [←hc e]; ring
    have hsq (e : ℕ×ℕ) : (a e.1*c e)^2=(a e.1)^2*vonMangoldt e.2 := by rw [mul_pow,hc]
    have hcs := sum_mul_sq_le_sq_mul_sq F c (fun e => a e.1*c e)
    simp only [←ha,hc,hsq] at hcs
    have hlog := (product_fiber_weight P (mem_Icc.mp hn).1).trans
      (Real.log_le_log (Nat.cast_pos.mpr (mem_Icc.mp hn).1) (Nat.cast_le.mpr (mem_Icc.mp hn).2))
    have hpos : 0≤∑ e∈F,(a e.1)^2*vonMangoldt e.2 :=
      sum_nonneg (fun _ _ => mul_nonneg (sq_nonneg _) vonMangoldt_nonneg)
    apply (mul_le_mul_of_nonneg_right (hcs.trans (mul_le_mul_of_nonneg_right hlog hpos)) (by positivity : 0≤(n:ℝ)⁻¹)).trans_eq
    rw [mul_assoc,sum_mul]; congr 1
    apply sum_congr rfl fun e he => ?_
    rw [←(mem_filter.mp he).2,Nat.cast_mul,mul_inv_rev]; dsimp only [g]; ring
  apply (sum_le_sum hrow).trans_eq
  rw [←mul_sum]; congr 1
  exact sum_fiberwise_of_maps_to hP g

theorem mangoldt_dyadic_harmonic {W : ℕ} (hW : 0<W) :
    (∑ j∈Ioc W (2*W),vonMangoldt j*(j:ℝ)⁻¹)≤2*(Real.log 4+4) := by
  have hw : (0:ℝ)<W := Nat.cast_pos.mpr hW
  let J := Ioc W (2*W)
  have sub : J⊆Icc 1 (2*W) := fun j hj => mem_Icc.mpr
    ⟨(Nat.zero_le W).trans_lt (mem_Ioc.mp hj).1,(mem_Ioc.mp hj).2⟩
  have hsum : (∑ j∈J,vonMangoldt j)≤(Real.log 4+4)*(2*W:ℕ) := by
    apply (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => vonMangoldt_nonneg)).trans
    change (∑ j∈Icc 1 (2*W),mangoldt j)≤_; rw [mangoldt_partialSum_eq_psi]
    exact Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg _)
  apply (sum_le_sum (s:=J) (fun j hj => mul_le_mul_of_nonneg_left (inv_anti₀ hw
    (Nat.cast_le.mpr (mem_Ioc.mp hj).1.le)) (vonMangoldt_nonneg (n:=j)))).trans
  rw [←sum_mul]
  apply (mul_le_mul_of_nonneg_right hsum (by positivity : 0≤(W:ℝ)⁻¹)).trans_eq
  rw [Nat.cast_mul,Nat.cast_ofNat]; field_simp

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.product_fiber_weight
#print axioms LiLiuRemoteSelberg.block_convolution_energy
#print axioms LiLiuRemoteSelberg.mangoldt_dyadic_harmonic
