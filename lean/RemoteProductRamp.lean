import RemoteLargeProductGram
import RemoteColumnRealDamping
import RemoteWeightedPairSplit

noncomputable section
open Filter Finset ConditionalGoldbach
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped Topology ComplexConjugate

namespace LiLiuRemoteSelberg

def logProduct (L : ℝ) (p q : ℕ) := (Real.log p+Real.log q)/L

/-- The weight is zero through b and one from b+h onwards. -/
def productRamp (b h y : ℝ) := (max (y-b) 0-max (y-(b+h)) 0)/h

theorem productRamp_zero {b h y : ℝ} (hh : 0<h) (hy : y≤b) : productRamp b h y=0 := by
  simp [productRamp,max_eq_right (sub_nonpos.mpr hy),max_eq_right (by linarith : y-(b+h)≤0)]

theorem productRamp_one {b h y : ℝ} (hh : 0<h) (hy : b+h≤y) : productRamp b h y=1 := by
  rw [productRamp,max_eq_left (by linarith : 0≤y-b),max_eq_left (sub_nonneg.mpr hy)]
  field_simp; ring

theorem productRamp_mem {b h y : ℝ} (hh : 0<h) : 0≤productRamp b h y ∧ productRamp b h y≤1 := by
  rcases le_or_gt y b with hy | hy
  · simp [productRamp_zero hh hy]
  rcases le_or_gt (b+h) y with hy' | hy'
  · simp [productRamp_one hh hy']
  rw [productRamp,max_eq_left (sub_nonneg.mpr hy.le),max_eq_right (by linarith : y-(b+h)≤0),sub_zero]
  exact ⟨div_nonneg (sub_nonneg.mpr hy.le) hh.le,(div_le_one hh).mpr (by linarith)⟩

theorem weighted_ramp_identity {N r : ℕ} (D c b h : ℝ) (hL : 0<Real.log N)
    (t : Fin r → ℝ) (z : EuclideanSpace ℂ (Fin r)) :
    weightedPrimeGram N D (fun j => line (c/Real.log N) (t j)) z
      (fun p q => productRamp b h (logProduct (Real.log N) p q)) =
      (primeProductHinge N D c b t z-primeProductHinge N D c (b+h) t z)/(h:ℂ) := by
  let L := Real.log N
  let X := Real.exp (D*L)
  let S := (range (⌊X⌋₊+1)).filter (largePrimeAt N)
  unfold weightedPrimeGram primeProductHinge
  simp only [←sum_sub_distrib,Finset.sum_div]
  apply sum_congr rfl fun n hn => sum_congr rfl fun m hm => ?_
  have hrow := signed_pair_real_damping N X c 1 hL t z
    ((mem_filter.mp hn).2.1.pos) ((mem_filter.mp hm).2.1.pos)
  dsimp only at hrow
  dsimp only [X,L] at hrow
  rw [hrow]
  simp only [productRamp,logProduct,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_mul]
  ring

theorem eventually_large_product_ramp {D b h θ η : ℝ} (hD : 1≤D) (hb : 2<b)
    (hh : 0<h) (hθ : 0<θ) (hη : 0<η) :
    ∀ᶠ c : ℝ in atTop, ∀ K : ℝ, 0≤K → ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N),
      Even N → GRH N → ∀ (r : ℕ) (t : Fin r → ℝ), (∀ j, |t j|≤K*Real.log N) →
        ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
          (Module.finrank ℂ (_ ⧸ W):ℝ) ≤ (r:ℝ)*θ ∧ ∀ z ∈ W,
          ‖weightedPrimeGram N D (fun j => line (c/Real.log N) (t j)) z
            (fun p q => productRamp b h (logProduct (Real.log N) p q))‖ ≤
              η*modelGain c*(Real.log N)^2*‖z‖^2 := by
  filter_upwards [eventually_large_product_hinge hD hb hθ (show 0<η*h/2 by positivity)] with c hc
  intro K hK
  filter_upwards [hc K hK,eventually_ge_atTop (2:ℕ)] with N hN hn
  intro inst he hg r t ht
  obtain ⟨W,hd,hW⟩ := hN inst he hg r t ht
  refine ⟨W,hd,fun z hz => ?_⟩
  rw [weighted_ramp_identity D c b h (Real.log_pos (by exact_mod_cast hn)),norm_div,
    Complex.norm_real,Real.norm_of_nonneg hh.le,div_le_iff₀ hh]
  exact ((norm_sub_le ..).trans (add_le_add (hW z hz b le_rfl)
    (hW z hz (b+h) (by linarith)))).trans_eq (by ring)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.weighted_ramp_identity
#print axioms LiLiuRemoteSelberg.eventually_large_product_ramp
