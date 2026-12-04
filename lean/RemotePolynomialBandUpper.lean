import RemoteTailBandUpper
import RemoteTailGridApproximation
import RemoteSelbergQuadraticError
import RemoteSelbergBandSynthesis

noncomputable section
open Filter Finset Complex
open scoped Topology ComplexConjugate

namespace LiLiuRemoteSelberg

def bandCost (a c : ℝ) := 2*a/c*(⌈a*c⌉₊:ℝ)*Real.exp (-2*c*a)

def gridBandEnergy {r : ℕ} (N : ℕ) (a b c : ℝ) (z : EuclideanSpace ℂ (Fin r)) :=
  let L := Real.log N
  let s (j : Fin r) := gridPoint c L j
  (∑ i, ∑ j,z i*conj (z j)*primeBand N (Real.exp (a*L)) (Real.exp (b*L)) (s i+conj (s j))).re

theorem eventually_double_band_upper {a c ε : ℝ} (ha : 0<a) (hc : 0<c) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      ∀ r : ℕ, (r:ℝ)≤2*L^2 → ∀ z : EuclideanSpace ℂ (Fin r),
        gridBandEnergy N a (2*a) c z ≤ (bandCost a c+ε)*L^2*‖z‖^2 := by
  filter_upwards [eventually_tail_grid_entries ha hc (show 0<ε/2 by positivity)] with N herr
  intro L r hr z
  let s (j : Fin r) := gridPoint c L j
  let M (i j : Fin r) := primeBand N (Real.exp (a*L)) (Real.exp (2*a*L)) (s i+conj (s j))
  let J (i j : Fin r) := tailBandIntegral a c i j
  let Q (A : Matrix (Fin r) (Fin r) ℂ) := (∑ i,∑ j,z i*conj (z j)*A i j).re
  have hj : Q J ≤ bandCost a c*‖z‖^2 := tailBandIntegral_upper ha hc z
  have hs : Q (fun i j => (L:ℂ)^2*J i j) = L^2*Q J := by
    simp only [Q,show ∀ v w : ℂ,v*((L:ℂ)^2*w)=(L:ℂ)^2*(v*w) by intros; ring,←mul_sum]
    rw [←Complex.ofReal_pow,Complex.re_ofReal_mul]
  have hd := quadratic_entry_error_le M (fun i j => (L:ℂ)^2*J i j)
    (show 0≤ε/2 by positivity) (herr r hr) z
  change |Q M-Q (fun i j => (L:ℂ)^2*J i j)|≤_ at hd
  rw [hs] at hd
  change Q M ≤ _
  linarith only [(abs_le.mp hd).2,mul_le_mul_of_nonneg_left hj (sq_nonneg L),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr (show 0≤ε/2 by positivity)) (sq_nonneg ‖z‖)]

private theorem cost_doubles {a c : ℝ} (ha : 0<a) (hc : 0<c) (hac : 2≤a*c) :
    bandCost (2*a) c ≤ bandCost a c / 2 := by
  have hceil : ⌈(2*a)*c⌉₊ ≤ 2*⌈a*c⌉₊ := by
    apply Nat.ceil_le.mpr
    push_cast
    linarith only [Nat.le_ceil (a*c)]
  have hreal : (⌈(2*a)*c⌉₊:ℝ) ≤ 2*(⌈a*c⌉₊:ℝ) := by exact_mod_cast hceil
  have hex : Real.exp (-2*c*a) ≤ 1/8 := by
    rw [show -2*c*a= -(2*c*a) by ring,Real.exp_neg]
    rw [one_div]
    apply (inv_le_inv₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<8)).mpr
    have he1 := Real.add_one_le_exp (c*a)
    have he2 := sq_nonneg (Real.exp (c*a)-3)
    rw [show 2*c*a=c*a+c*a by ring,Real.exp_add]
    nlinarith only [he1,hac,he2]
  have hpow : Real.exp (-2*c*(2*a))=Real.exp (-2*c*a)*Real.exp (-2*c*a) := by
    rw [←Real.exp_add]; congr 1; ring
  unfold bandCost
  rw [hpow]
  have hterm := mul_le_mul_of_nonneg_left hreal (show 0≤2*(2*a)/c by positivity)
  have hh := mul_le_mul hterm hex (Real.exp_pos _).le (by positivity)
  have hf := mul_le_mul_of_nonneg_right hh (Real.exp_pos (-2*c*a)).le
  convert hf using 1 <;> ring

private theorem band_adjacent {r : ℕ} (N : ℕ) {a b d c : ℝ} (hab : a≤b) (hbd : b≤d)
    (z : EuclideanSpace ℂ (Fin r)) :
    gridBandEnergy N a d c z = gridBandEnergy N a b c z + gridBandEnergy N b d c z := by
  let L := Real.log N
  let s (j : Fin r) := gridPoint c L j
  let f (p : ℕ) := (Real.log p)^2 * ‖∑ j,z j*(p:ℂ)^(-(1/2+s j))‖^2
  let S (x y : ℝ) := bandPrimes N (Real.exp (x*L)) (Real.exp (y*L))
  have h (x y : ℝ) : gridBandEnergy N x y c z = ∑ p ∈ S x y,f p :=
    (primeBand_synthesis ..).symm
  have hL : 0≤L := Real.log_natCast_nonneg N
  have hfloor {u v : ℝ} (huv : u≤v) : ⌊Real.exp (u*L)⌋₊ ≤ ⌊Real.exp (v*L)⌋₊ :=
    Nat.floor_mono (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right huv hL))
  have hs : S a d=S a b ∪ S b d := by
    ext p
    simp only [S,bandPrimes,mem_filter,mem_Ioc,mem_union]
    have h1 := hfloor hab
    have h2 := hfloor hbd
    by_cases hb : p≤⌊Real.exp (b*L)⌋₊ <;> grind
  have hdis : Disjoint (S a b) (S b d) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    exact (not_lt_of_ge (mem_Ioc.mp (mem_filter.mp hp).1).2) (mem_Ioc.mp (mem_filter.mp hq).1).1
  rw [h,h,h,hs,sum_union hdis]

private theorem eventually_dyadic_band_upper (n : ℕ) {a c ε : ℝ}
    (ha : 0<a) (hc : 0<c) (hac : 2≤a*c) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      ∀ r : ℕ, (r:ℝ)≤2*L^2 → ∀ z : EuclideanSpace ℂ (Fin r),
        gridBandEnergy N a (2^n*a) c z ≤ (2*bandCost a c+ε)*L^2*‖z‖^2 := by
  induction n generalizing a ε with
  | zero =>
    filter_upwards [] with N
    intro L r hr z
    simp [gridBandEnergy,primeBand,bandPrimes]
    unfold bandCost
    positivity
  | succ n ih =>
    have h2 : 0<2*a := by positivity
    have h2ac : 2≤(2*a)*c := by linarith only [hac]
    filter_upwards [eventually_double_band_upper ha hc (half_pos hε),
      ih h2 h2ac (half_pos hε)] with N hfirst hnext
    intro L r hr z
    have hb : 2*a≤2^n*(2*a) :=
      le_mul_of_one_le_left h2.le (one_le_pow₀ (by norm_num : (1:ℝ)≤2))
    rw [show (2:ℝ)^(n+1)*a=2^n*(2*a) by rw [pow_succ]; ring,
      band_adjacent N (by linarith : a≤2*a) hb]
    have hs := add_le_add (hfirst r hr z) (hnext r hr z)
    have hcost := cost_doubles ha hc hac
    linarith only [hs,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcost
      (sq_nonneg L)) (sq_nonneg ‖z‖)]

/-- The constant is uniform in the finite upper exponent. The lower exponent
and the grid damping determine the exponentially small spectral cost. -/
theorem eventually_polynomial_band_upper {a c ε : ℝ} (ha : 0<a) (hc : 0<c)
    (hac : 2≤a*c) (hε : 0<ε) (D : ℝ) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      ∀ r : ℕ, (r:ℝ)≤2*L^2 → ∀ z : EuclideanSpace ℂ (Fin r),
        gridBandEnergy N a D c z ≤ (2*bandCost a c+ε)*L^2*‖z‖^2 := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (D/a) (by norm_num : (1:ℝ)<2)
  have hD : D≤2^n*a := ((div_lt_iff₀ ha).mp hn).le
  filter_upwards [eventually_dyadic_band_upper n ha hc hac hε] with N hbound
  intro L r hr z
  apply le_trans _ (hbound r hr z)
  simp only [gridBandEnergy]
  rw [←primeBand_synthesis,←primeBand_synthesis]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hi,hpr⟩ := mem_filter.mp hp
    obtain ⟨hi₁,hi₂⟩ := mem_Ioc.mp hi
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hi₁,hi₂.trans (Nat.floor_mono (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right hD (Real.log_natCast_nonneg N))))⟩,hpr⟩
  · intros; positivity

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_double_band_upper
#print axioms LiLiuRemoteSelberg.eventually_polynomial_band_upper
