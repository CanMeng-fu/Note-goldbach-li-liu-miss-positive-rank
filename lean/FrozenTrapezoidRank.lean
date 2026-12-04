import FrozenSievedProductRank

noncomputable section
open Filter ConditionalGoldbach MeasureTheory LiLiuPositiveRank LiLiuFrozenReduction
namespace LiLiuRemoteSelberg

/-- A symmetric trapezoid in log(pq)/log(N), with a flat top around 2. -/
def conductorTrapezoid (w y : ℝ) : ℝ :=
  productRamp (2-2*w) w y-productRamp (2+w) w y

def trapezoidWeight (N : ℕ) (w : ℝ) (p q : ℕ) : ℝ :=
  conductorTrapezoid w (logProduct (Real.log N) p q)

theorem trapezoid_agrees_above {N : ℕ} (hN : 2≤N) (hL : 1≤Real.log N) {w : ℝ} (hw : 0<w)
    (p q : ℕ) : |productWindowWeight N (2*w) p q-trapezoidWeight N w p q|≤1 ∧
    (sievedProductCutoff N (1/2)<(p:ℝ)*q →
      productWindowWeight N (2*w) p q=trapezoidWeight N w p q) := by
  let L := Real.log N
  let y := logProduct L p q
  have hLpos : 0<L := zero_lt_one.trans_le hL
  have hid : productWindowWeight N (2*w) p q-trapezoidWeight N w p q=
      1-(if (p:ℝ)*q≤hyperbolaCutoff N then 1 else 0)-productRamp (2-2*w) w y := by
    dsimp only [productWindowWeight,trapezoidWeight,conductorTrapezoid,y,L]
    rw [show 2*w/2=w by ring]; ring
  constructor
  · rw [hid,abs_le]
    obtain ⟨h₁,h₂⟩ := productRamp_mem (b:=2-2*w) (y:=y) hw
    split_ifs <;> constructor <;> linarith
  intro h
  have hn : 0<(N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq : (N:ℝ)^2 < (p:ℝ)*q :=
    (pow_le_pow_left₀ hn.le (le_mul_of_one_le_right hn.le (Real.one_le_rpow hL (by norm_num : 0≤(1/2:ℝ)))) 2).trans_lt h
  have hlo : hyperbolaCutoff N≤(N:ℝ)^2 :=
    pow_le_pow_left₀ (by positivity) (div_le_self hn.le (one_le_pow₀ (by linarith))) 2
  have hpq : 0<(p:ℝ)*q := (sq_pos_of_pos hn).trans hsq
  have hp : 0<(p:ℝ) := by by_contra! h'; have : (p:ℝ)=0 := le_antisymm h' (Nat.cast_nonneg _); simp_all
  have hq : 0<(q:ℝ) := by by_contra! h'; have : (q:ℝ)=0 := le_antisymm h' (Nat.cast_nonneg _); simp_all
  have hy : 2 ≤ y := by
    apply (le_div_iff₀ hLpos).mpr
    simpa [L,Real.log_mul hp.ne' hq.ne',Real.log_pow] using (Real.log_le_log (sq_pos_of_pos hn) hsq.le)
  apply sub_eq_zero.mp
  rw [hid,ite_eq_right (not_le.mpr (hlo.trans_lt hsq)),productRamp_one hw (by linarith only [hy,hw])]
  ring

/-- Both endpoints of the product window can be continuous; the criterion
still implies the complete frozen count at its original cutoff. -/
theorem trapezoid_floor_suffices {w D K : ℝ} (hw : 0<w) (hD : 4<D) (hK : 0≤K) :
    ∀ᶠ c : ℝ in atTop, 1<c ∧
      ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
        frozenLocalGRH N → let k := max 1 ⌊(Real.log N)^2⌋₊
        trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*(k:ℝ)) →
          ProductWeightFloor c K D N k (trapezoidWeight N w)) → Goal) := by
  apply product_weight_floor_suffices (δ:=2*w) (ρ:=1/2) (by positivity) (by norm_num)
    (by norm_num) hD hK
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop 1,eventually_ge_atTop (2:ℕ)] with N hL hN
  exact trapezoid_agrees_above hN hL hw

set_option maxHeartbeats 800000 in
theorem trapezoid_overlap {w : ℝ} (hw : 0<w) (x y : ℝ) :
    conductorTrapezoid w (2+x-y)=max (min (x+2*w) (y+w)-max (x-w) y) 0/w := by
  unfold conductorTrapezoid productRamp
  rw [←sub_div,div_left_inj₀ hw.ne']
  simp only [max_def,min_def]
  split_ifs <;> linarith

def primeLogOffset (L : ℝ) (p : ℕ) : ℝ := Real.log p/L-1

def reciprocalBand (L w : ℝ) (p q : ℕ) : Set ℝ :=
  let x := primeLogOffset L p
  let y := -primeLogOffset L q
  Set.Icc (x-w) (x+2*w) ∩ Set.Icc y (y+w)

theorem trapezoid_band_length {w : ℝ} (hw : 0<w) (N p q : ℕ) :
    trapezoidWeight N w p q=volume.real (reciprocalBand (Real.log N) w p q)/w := by
  let L := Real.log N
  have hy : logProduct L p q=2+primeLogOffset L p-(-primeLogOffset L q) := by
    dsimp [logProduct,primeLogOffset]; ring
  change conductorTrapezoid w (logProduct L p q)=_
  rw [hy,trapezoid_overlap hw,reciprocalBand,Set.Icc_inter_Icc,Real.volume_real_Icc]

open scoped Classical in
set_option maxHeartbeats 600000 in

/-- The original signed off-diagonal, with all prime coefficients retained,
is the average of signed rectangular sums at a single real band parameter. -/
theorem trapezoid_prime_rectangles {w : ℝ} (hw : 0<w) {r : ℕ} (N : ℕ) (D : ℝ)
    (s : Fin r→ℂ) (z : EuclideanSpace ℂ (Fin r)) :
    weightedPrimeOff N D s z (trapezoidWeight N w)=
      (∫ t : ℝ, weightedPrimeOff N D s z
        (fun p q => if t∈reciprocalBand (Real.log N) w p q then 1 else 0))/w := by
  classical
  let L := Real.log N
  let X := Real.exp (D*L)
  let S := (Finset.range (⌊X⌋₊+1)).filter (largePrimeAt N)
  let f := longResidueCoeff X s z
  let A (p q : ℕ) := if p≠q then
    (f p*star (f q)*GoldbachSpectral435.FiniteDiscrepancy.residueSign N p q).re else 0
  let B (p q : ℕ) := reciprocalBand L w p q
  let g (p q : ℕ) := (B p q).indicator (fun _ : ℝ => A p q)
  have hform (weight : ℕ→ℕ→ℝ) : weightedPrimeOff N D s z weight =
      ∑ p∈S,∑ q∈S,A p q*weight p q := by
    unfold weightedPrimeOff
    dsimp only
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    by_cases h : p=q <;> simp [A,h,f,X,L]
  have hB (p q : ℕ) : MeasurableSet (B p q) := measurableSet_Icc.inter measurableSet_Icc
  have hfin (p q : ℕ) : volume (B p q)≠⊤ := by
    unfold B reciprocalBand; rw [Set.Icc_inter_Icc,Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  have hi (p q : ℕ) : Integrable (g p q) := (integrableOn_const (hfin p q)).integrable_indicator (hB p q)
  have he (t : ℝ) : weightedPrimeOff N D s z (fun p q => if t∈B p q then 1 else 0)=
      ∑ p∈S,∑ q∈S,g p q t := by
    rw [hform]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    by_cases ht : t∈B p q <;> simp [g,Set.indicator_apply,ht]
  change _=(∫ t : ℝ,weightedPrimeOff N D s z (fun p q => if t∈B p q then 1 else 0))/w
  simp_rw [he]
  rw [hform]
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ (fun q _ => hi p q))]
  simp_rw [integral_finsetSum _ (fun q _ => hi _ q),Finset.sum_div]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  dsimp only [g]
  rw [integral_indicator_const _ (hB p q),smul_eq_mul,trapezoid_band_length hw]
  change A p q * (volume.real (B p q)/w)=volume.real (B p q)*A p q/w
  ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.trapezoid_agrees_above
#print axioms LiLiuRemoteSelberg.trapezoid_floor_suffices
#print axioms LiLiuRemoteSelberg.trapezoid_overlap
#print axioms LiLiuRemoteSelberg.trapezoid_band_length
#print axioms LiLiuRemoteSelberg.trapezoid_prime_rectangles
