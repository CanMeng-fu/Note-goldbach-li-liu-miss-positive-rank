import RemoteFejerPrimeGrid
import RemotePositivePrimeWindow
import RemotePositiveWindow

noncomputable section
open Finset Filter MeasureTheory ConditionalGoldbach LiLiuFrozenReduction LiLiuPositiveRank
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped FourierTransform SchwartzMap ComplexConjugate Topology

namespace LiLiuRemoteSelberg

/-- Each nonzero summand in the four-prime test has a real nonnegative
weight and the product of the two residue signs. -/
def signedFejerIntegrand (W : 𝓢(ℝ,ℂ)) (m N M : ℕ) (X c L T x : ℝ) :=
  ∑ p : ↥(largePrimeVertices N M), ∑ q : ↥(largePrimeVertices N M),
    ∑ u : ↥(largePrimeVertices N M), ∑ v : ↥(largePrimeVertices N M),
    if p≠q ∧ u≠v ∧ ¬(p=u ∨ p=v ∨ q=u ∨ q=v) then
      (residueSign N p.val q.val).re*(residueSign N u.val v.val).re *
        primeWindowPairWeight W X (c/L) ((x-ratioFrequency p.val q.val)/(1/T))
          ((x-ratioFrequency u.val v.val)/(1/T)) p.val q.val u.val v.val *
        gridFrequencyWeight m c L (Real.log u.val-Real.log p.val) *
        gridFrequencyWeight m c L (Real.log q.val-Real.log v.val)
    else 0

theorem fejer_integrand_eq_signed (W : 𝓢(ℝ,ℂ)) (hw : ∀ x, (W x).im=0 ∧ 0≤(W x).re)
    (m N M : ℕ) {X : ℝ} (hX : 1<X) (c L T x : ℝ) :
    fejerFourPrimeIntegrand W m N M X c L T x = signedFejerIntegrand W m N M X c L T x := by
  unfold fejerFourPrimeIntegrand signedFejerIntegrand
  apply sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  unfold basePrimeWindow edgeWindow
  rw [(zero_height_prime_window_sign W hw hX (c/L) _ _ p q u v).1]

theorem fejer_energy_dominates (W : 𝓢(ℝ,ℂ)) {r : ℕ} (N M : ℕ) (X c L : ℝ) {T : ℝ} (hT : 0<T) :
    (r:ℝ)^2*(T*localRatioEnergy (r:=r) W N M X c L T) ≤
      T*(∫ x, fejerFourPrimeIntegrand W (2*r) N M X c L T x) +
      ∑ g : GridQuad (2*r), T * ∫ x, edgeOverlap (differenceWindow W N M X c L T
        (diffHeights c L g).1 (diffHeights c L g).2 x) := by
  let E (t v : ℝ) := T * ∫ x : ℝ, ‖∑ p, ∑ q, differenceWindow W N M X c L T t v x p q‖^2
  let F (i j : ℤ) := E (differenceHeight c L i) (differenceHeight c L j)
  have hF (i j) : 0 ≤ F i j := mul_nonneg hT.le (integral_nonneg fun _ => sq_nonneg _)
  have ho := grid_difference_count r F hF
  have heq : T*localRatioEnergy (r:=r) W N M X c L T = ∑ i : Fin r, ∑ j : Fin r,F i.val j.val := by
    unfold localRatioEnergy
    simp only [mul_sum,Fintype.sum_prod_type]
    apply sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [F,E,differenceHeight,Int.cast_natCast,differenceWindow,edgeWindow]
    rfl
  rw [heq]
  apply ho.trans_eq
  rw [←fejer_four_prime_integral W (2*r) N M X c L hT,←sum_add_distrib]
  simp only [Fintype.sum_prod_type,F,differenceHeight_sub]
  apply sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun d _ => sum_congr rfl fun e _ => ?_
  dsimp only [diffHeights,E,differenceWindow]
  rw [←mul_add]
  apply congrArg (T * ·)
  exact edge_window_energy_split W _ _ hT (fun p => by simp [edgeEntry])

theorem difference_height_bound {r : ℕ} {c L : ℝ} (hc : 0<c) (hL : 0<L)
    (hr : (r:ℝ)≤2*L^2) (a b : Fin (2*r)) :
    |gridHeight c L a-gridHeight c L b| ≤ (16*Real.pi*c)*L := by
  have h (i : Fin (2*r)) : |gridHeight c L i| ≤ (8*Real.pi*c)*L := by
    have hi : (i.val:ℝ) ≤ (2*r:ℕ) := by exact_mod_cast i.isLt.le
    push_cast at hi
    rw [gridHeight,abs_of_nonneg (by positivity),div_le_iff₀ hL]
    have h' := mul_le_mul_of_nonneg_left (by linarith only [hr,hi] : (i.val:ℝ)≤4*L^2)
      (show 0≤2*Real.pi*c by positivity)
    linarith only [h']
  linarith only [abs_sub (gridHeight c L a) (gridHeight c L b),h a,h b]

theorem signed_fejer_four_suffices {c K : ℝ} (hc : 1<c) (hK : 0<K) :
    ∃ (b : ℝ) (W : 𝓢(ℝ,ℂ)) (D : ℝ), 0<b ∧ (∀ x, 1≤|x| → W x=0) ∧
      (∀ x, ‖W x‖≤1) ∧ (∀ x, (W x).im=0 ∧ 0≤(W x).re) ∧ 1≤D ∧
      ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
        frozenLocalGRH N →
        let L := Real.log N
        let k := max 1 ⌊L^2⌋₊
        let r := 2*k
        let T := K*L
        let X := Real.exp (D*L)
        trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*(k:ℝ)) →
        T*(∫ x, signedFejerIntegrand W (2*r) N ⌊X⌋₊ X c L T x) ≤
          b^2*modelGain c^2/8192*(r:ℝ)^3*L^4) → Goal) := by
  obtain ⟨b,W,hb,hw,hw',hwpos,hfreq⟩ := exists_positive_ratio_window
  obtain ⟨D,hD,hfull⟩ := local_ratio_energy_suffices_for_window hc hK W hb hfreq
  refine ⟨b,W,D,hb,hw,hw',hwpos,hD,?_⟩
  intro hfour
  apply hfull
  let δ := b^2*modelGain c^2/8192
  have hc0 := zero_lt_one.trans hc
  have hδ : 0<δ := div_pos (mul_pos (sq_pos_of_pos hb) (sq_pos_of_pos (modelGain_pos hc0))) (by norm_num)
  let A := 16*Real.pi*c
  have hA : 0≤A := by dsimp [A]; positivity
  have hη : 0<δ/32 := by positivity
  filter_upwards [hfour,eventually_window_overlap_at_heights hD hc0 hA hK hη W,
    eventually_twice_frozen_rank_le,eventually_ge_atTop (2:ℕ)] with N hf hov hr hn
  intro inst he hlarge hg L k r T X hm
  have hL : 0<L := Real.log_pos (by exact_mod_cast hn)
  have hT : 0<T := mul_pos hK hL
  have hX : 1<X := Real.one_lt_exp_iff.mpr (mul_pos (zero_lt_one.trans_le hD) hL)
  have hrp : 0<(r:ℝ) := by dsimp [r,k]; positivity
  have h₁ := hf inst he hlarge hg hm
  change T*(∫ x, signedFejerIntegrand W (2*r) N ⌊X⌋₊ X c L T x) ≤ δ*(r:ℝ)^3*L^4 at h₁
  have hov₁ (g : GridQuad (2*r)) : T*(∫ x, edgeOverlap (differenceWindow W N ⌊X⌋₊ X c L T
      (diffHeights c L g).1 (diffHeights c L g).2 x)) ≤ δ/32*L^2 :=
    (le_abs_self _).trans (hov inst he hg _ _ (difference_height_bound hc0 hL hr g.1 g.2.1)
      (difference_height_bound hc0 hL hr g.2.2.1 g.2.2.2))
  have hsum := sum_le_sum (s:=univ) fun g _ => hov₁ g
  have hs : (∑ _g : GridQuad (2*r),δ/32*L^2) ≤ δ*(r:ℝ)^3*L^4 := by
    change (∑ _g : Fin (2*r) × Fin (2*r) × Fin (2*r) × Fin (2*r),_) ≤ _
    simp only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_right hr (show 0≤δ/2*(r:ℝ)^3*L^2 by positivity)]
  have hd := fejer_energy_dominates (r:=r) W N ⌊X⌋₊ X c L hT
  simp_rw [fejer_integrand_eq_signed W hwpos (2*r) N ⌊X⌋₊ hX c L T] at hd
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hrp)).mp
  have h := hd.trans (add_le_add h₁ (hsum.trans hs))
  dsimp only [δ] at h
  linarith only [h]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.fejer_integrand_eq_signed
#print axioms LiLiuRemoteSelberg.fejer_energy_dominates
#print axioms LiLiuRemoteSelberg.signed_fejer_four_suffices
