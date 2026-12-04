import RemoteDeterminantScale
import RemoteImbalanceDeterminantMass
import RemoteImbalanceProductBound

noncomputable section
open Finset Filter ConditionalGoldbach

namespace LiLiuRemoteSelberg

/-- Without sign cancellation, the total nearby-frequency mass with
cross-determinant at most N/(log N)^16 tends to zero. -/
theorem eventually_small_determinant_mass {D h a : ℝ}
    (hD : 1≤D) (hh : 0<h) (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      let X := Real.exp (D*L)
      let M := ⌊X⌋₊
      let A := ⌊Real.exp ((1-h)*L)⌋₊
      let T := ⌊(N:ℝ)/L^16⌋₊
      let S := shortShiftPrimes N A ×ˢ Icc 1 (M+1)
      ∀ r : ℕ, (r:ℝ)≤2*L^2 → ∀ σ : ℝ, 0≤σ →
      ∀ (t : Fin r → ℝ) (z : EuclideanSpace ℂ (Fin r)) (W : ℕ → ℕ → ℝ),
        (∀ p q, |W p q|≤1) → let b (i : ℕ×ℕ) := imbalanceHeightCoeff N X σ t z W i.1 i.2
        (∑ i∈S, ∑ j∈S, if smallSlopePair N T i j then ‖b i‖*‖b j‖ else 0) ≤ a*‖z‖^4 := by
  filter_upwards [eventually_imbalance_product_bound hD hh,eventually_reflected_shift_scale hD hh 1,
    eventually_log_determinant_scale hD ha] with N hprod hscale hlim
  intro L X M A T S r hr σ hσ t z W hW b
  obtain ⟨hn,_,_,_,hsmall,_⟩ := hscale
  change 2*A<N at hsmall
  have hN : 0<N := by omega
  have hA : A≤N := by omega
  have hT : (T:ℝ)≤(N:ℝ)/L^16 := Nat.floor_le (by positivity)
  let B := (D+3)*L
  let C := 2*((r:ℝ)*‖z‖*B)^4/(N:ℝ)
  have hC : 0≤C := by dsimp only [C]; positivity
  have hcop (i : ℕ×ℕ) (hi : i∈S) (hi' : b i≠0) : i.2.Coprime i.1 := by
    obtain ⟨hp,hj⟩ := mem_product.mp hi
    exact imbalanceHeightCoeff_coprime hn hp (mem_Icc.mp hj).1 hi'
  have hpos (i : ℕ×ℕ) (hi : i∈S) : 0 < i.1 ∧ 0 < i.2 := by
    obtain ⟨hp,hj⟩ := mem_product.mp hi
    exact ⟨(mem_Icc.mp (mem_filter.mp hp).1).1,(mem_Icc.mp hj).1⟩
  have hpair (i : ℕ×ℕ) (hi : i∈S) (j : ℕ×ℕ) (hj : j∈S) (hs : smallSlopePair N T i j) :
      ‖b i‖*‖b j‖ ≤ (C/(i.2:ℝ))*(1/(j.1:ℝ)) := by
    have hclose := imbalance_cross_le_twice_of_gap hN (hpos i hi).1 (hpos i hi).2
      (hpos j hj).1 (hpos j hj).2 hs.1
    exact (hprod r σ hσ t z W hW i hi j hj hclose).trans_eq
      (by dsimp only [C,B]; ring)
  apply (small_slope_pair_mass b hC hcop hpair).trans
  have hs := mul_le_mul_of_nonneg_right (hlim A hA T hT r hr) (show 0≤‖z‖^4 by positivity)
  apply le_trans _ hs
  dsimp only [C,B]
  exact le_of_eq (by ring)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_small_determinant_mass
