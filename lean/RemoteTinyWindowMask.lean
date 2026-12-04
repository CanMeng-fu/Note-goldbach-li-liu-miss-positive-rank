import RemoteWeightedPairSplit
import RemotePrunedPrimeForm
import RemotePeriodicPrimeBands

noncomputable section
open Finset Filter
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped ComplexConjugate Topology

namespace LiLiuRemoteSelberg

private theorem weighted_off_endpoint_difference {r : ℕ} (N : ℕ) (D T : ℝ)
    (s : Fin r → ℂ) (z : EuclideanSpace ℂ (Fin r)) (w : ℕ → ℕ → ℝ) :
    let X := Real.exp (D*Real.log N)
    let M := ⌊X⌋₊
    let f := longResidueCoeff X s z
    weightedPrimeOff N D s z w - weightedPrimeOff N D s z
      (fun p q => if T < (p:ℝ) ∧ T < (q:ℝ) then w p q else 0) =
      (∑ p ∈ Icc 1 M, ∑ q ∈ Icc 1 M, if (p:ℝ)≤T ∨ (q:ℝ)≤T then
        (largePrimePairWeight N p q * (w p q:ℂ)) * f p * conj (f q) else 0).re := by
  classical
  intro X M f
  have hset : (range (M+1)).filter (largePrimeAt N) = (Icc 1 M).filter (largePrimeAt N) := by
    ext n
    simp only [mem_filter,mem_range,mem_Icc]
    exact ⟨fun h => ⟨⟨h.2.1.pos,by omega⟩,h.2⟩, fun h => ⟨by omega,h.2⟩⟩
  unfold weightedPrimeOff
  change (∑ p ∈ (range (M+1)).filter (largePrimeAt N), ∑ q ∈ (range (M+1)).filter (largePrimeAt N),
      if p ≠ q then (f p*conj (f q)*residueSign N p q).re*w p q else 0) -
    (∑ p ∈ (range (M+1)).filter (largePrimeAt N), ∑ q ∈ (range (M+1)).filter (largePrimeAt N),
      if p ≠ q then (f p*conj (f q)*residueSign N p q).re*
        (if T<(p:ℝ) ∧ T<(q:ℝ) then w p q else 0) else 0) = _
  simp only [hset,←sum_sub_distrib,Complex.re_sum]
  rw [sum_filter]
  apply sum_congr rfl fun p _ => ?_
  by_cases hp : largePrimeAt N p
  · simp only [hp,ite_true,sum_filter]
    apply sum_congr rfl fun q _ => ?_
    by_cases hq : largePrimeAt N q
    · by_cases hne : p ≠ q
      · have weight (a b ξ : ℂ) (v : ℝ) :
            ((ξ*(v:ℂ))*a*conj b).re = (a*conj b*ξ).re*v := by
          rw [show (ξ*(v:ℂ))*a*conj b = (a*conj b*ξ)*(v:ℂ) by ring]
          simp
        rcases le_or_gt (p:ℝ) T with h | h
        · simp [largePrimePairWeight,hp,hq,hne,h,not_lt.mpr h,weight]
        · rcases le_or_gt (q:ℝ) T with k | k
          · simp [largePrimePairWeight,hp,hq,hne,k,not_lt.mpr k,weight]
          · simp [hq,hne,h,k,not_le.mpr h,not_le.mpr k]
      · simp [largePrimePairWeight,hne]
    · simp [largePrimePairWeight,hq]
  · simp [largePrimePairWeight,hp]

/-- A single subspace controls the loss from either small endpoint for every common
height shift and every bounded real pair weight. -/
theorem eventually_tiny_window_mask {c θ : ℝ} (hc : 0<c) (hθ : 0<θ) :
    ∃ h : ℝ, 0<h ∧ ∀ D : ℝ, 1≤D → ∀ᶠ N : ℕ in atTop,
      let L := Real.log N
      let r := 2*max 1 ⌊L^2⌋₊
      ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
        (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ U):ℝ) ≤ θ*r ∧
        ∀ z ∈ U, ∀ v : ℝ, ∀ w : ℕ → ℕ → ℝ, (∀ p q, |w p q|≤1) →
          let s := fun j : Fin r => shiftPoint c L v j
          |weightedPrimeOff N D s z w - weightedPrimeOff N D s z
            (fun p q => if Real.exp (h*L)<(p:ℝ) ∧ Real.exp (h*L)<(q:ℝ) then w p q else 0)| ≤
              ‖z‖^2 := by
  obtain ⟨h,hh,hphase⟩ := eventually_periodic_grid_synthesis hc hθ
  refine ⟨h,hh,?_⟩
  intro D hD
  let B := D+1
  have hB : 0<B := by dsimp [B]; linarith
  let C := 8*(Real.log 4+4)^2
  have hC : 0<C := by dsimp [C]; positivity
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hlim := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4
  filter_upwards [hphase B hB,eventually_twice_frozen_rank_le,hl.eventually_gt_atTop 0,
    hl.eventually (hlim.eventually_le_const (show 0<1/(4*C) by positivity))]
    with N hcoeff hr hL hsmall
  intro L r
  obtain ⟨U,hU,hu⟩ := hcoeff 0
  refine ⟨U,hU,?_⟩
  intro z hz v w hw s
  change 0<L at hL
  change (r:ℝ)≤2*L^2 at hr
  change L^4*Real.exp (-L) ≤ 1/(4*C) at hsmall
  let X := Real.exp (D*L)
  let M := ⌊X⌋₊
  let T := Real.exp (h*L)
  let P (n : ℕ) := (n:ℝ)≤T
  let W (n m : ℕ) : ℂ := largePrimePairWeight N n m * (w n m:ℂ)
  have hX : 1<X := Real.one_lt_exp_iff.mpr (mul_pos (by linarith) hL)
  have hM : 1≤M := Nat.le_floor (by simpa using hX.le)
  have hs (j : Fin r) : 0 ≤ (s j).re := (div_pos hc hL).le.trans_eq (by simp [s,shiftPoint,ConditionalGoldbach.line])
  have hW (p q : ℕ) : ‖W p q‖ ≤ 1 := by
    dsimp only [W]
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) (largePrimePairWeight_norm_le N p q)).trans (hw p q)
  have hit (n : ℕ) (hn : 0<n) (hpn : P n) : periodicLogBand c L 0 h n := by
    refine ⟨0,?_⟩
    simp only [Int.cast_zero,zero_mul,sub_zero,abs_of_nonneg (Real.log_natCast_nonneg n)]
    exact (Real.log_le_log (Nat.cast_pos.mpr hn) hpn).trans_eq (Real.log_exp _)
  have herr := masked_band_pair_mass (B:=B) (L:=L) hX hM s hs z P W
    (fun n _ m _ => hW n m)
    (fun n hn hpn => hu z hz v X hX n (mem_Icc.mp hn).1 (hit n (mem_Icc.mp hn).1 hpn))
  have hmajor := mul_le_mul
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg r : (0:ℝ) ≤ r) hr 2)
      (Real.exp_pos (-B*L)).le)
    (Nat.floor_le (Real.exp_pos (D*L)).le) (Nat.cast_nonneg M)
    (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  have hmerge : Real.exp (-B*L)*X = Real.exp (-L) := by
    rw [show X = Real.exp (D*L) by rfl,←Real.exp_add]
    dsimp only [B]
    congr 1
    ring
  have hbound : C*(2*L^2)^2*Real.exp (-B*L)*X ≤ 1 := by
    rw [mul_assoc _ (Real.exp _) _,hmerge]
    linarith only [(le_div_iff₀ (show 0<4*C by positivity)).mp hsmall]
  have hbudget : C*(r:ℝ)^2*Real.exp (-B*L)*M ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_left hmajor hC.le,hbound]
  rw [weighted_off_endpoint_difference]
  exact (Complex.abs_re_le_norm _).trans (herr.trans
    ((mul_le_mul_of_nonneg_right hbudget (sq_nonneg ‖z‖)).trans_eq (one_mul _)))

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_tiny_window_mask
