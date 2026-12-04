import FrozenBoundedHeightRank
import RemotePrimeWindowDiagonal
import RemoteFrobeniusSubspace
import RemoteDoubleWindowMinimum

noncomputable section
open Filter Finset MeasureTheory LiLiuPositiveRank LiLiuFrozenReduction
open scoped Topology ComplexConjugate

namespace LiLiuRemoteSelberg

/-- A signed sum over two different ordered prime pairs. Shared primes are allowed. -/
def shortPrimeCorrelation {r : ℕ} (N H M : ℕ) (X T : ℝ) (s : Fin r → ℂ) : ℝ :=
  ∑ i, ∑ j, offWindowCorrelation T (primeRatioPairs N H M)
    (ratioEntryCoeff N X (s i) (s j)) (fun x => Real.log x.2-Real.log x.1)

def ShortCorrelationBound (a c K D : ℝ) (N k : ℕ) : Prop :=
  let L := Real.log N
  let X := Real.exp (D*L)
  let r := 2*k
  let H := lowPowerMax N a
  shortPrimeCorrelation N H ⌊X⌋₊ X (K*L) (fun j : Fin r => gridPoint c L j) ≤
    modelGain c^2/1024*(r:ℝ)*L^4

/-- One scalar short-window estimate implies the requested k strict
eigenindices. Contributions from coinciding ordered pairs have been removed. -/
theorem short_correlation_suffices {a c K : ℝ} (ha : 0<a) (ha2 : a<2) (hc : 1<c) (hK : 0<K) :
    ∃ D : ℝ, 1≤D ∧ ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
      frozenLocalGRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*singularSeries N/(32*(k:ℝ)) →
        ShortCorrelationBound a c K D N k) → Goal) := by
  obtain ⟨D,hD,hcrit⟩ := bounded_prime_pair_floor_suffices ha ha2 hc hK.le
  refine ⟨D,hD,?_⟩
  intro hquad
  apply hcrit
  let g := modelGain c
  have hg : 0<g := modelGain_pos (zero_lt_one.trans hc)
  let δ := g^2/1024
  have hδ : 0<δ := by dsimp [δ]; positivity
  filter_upwards [hquad,eventually_prime_window_diagonal_scale hD hδ,
    eventually_twice_frozen_rank_le,eventually_ge_atTop (4:ℕ)] with N hq hdiag hrange hn
  intro inst he hlarge hgrh
  dsimp only
  intro hm
  let L := Real.log N
  let X := Real.exp (D*L)
  let M := ⌊X⌋₊
  let H := lowPowerMax N a
  let T := K*L
  let k := max 1 ⌊L^2⌋₊
  let r := 2*k
  let s := fun j : Fin r => gridPoint c L j
  let P := primeRatioPairs N H M
  let w := fun x : ℕ×ℕ => Real.log x.2-Real.log x.1
  let b := fun i j : Fin r => ratioEntryCoeff N X (s i) (s j)
  let E := fun i j : Fin r => primeHeightEntry N H M X (s i) (s j)
  let B := 12*(1+Real.log M)^6/(N:ℝ)
  have hL : 0<L := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hT : 0<T := mul_pos hK hL
  have hX : 1<X := Real.one_lt_exp_iff.mpr (mul_pos (by linarith) hL)
  have hM : N≤M := Nat.le_floor (by
    calc
      (N:ℝ) = Real.exp (Real.log (N:ℝ)) := (Real.exp_log (by exact_mod_cast (show 0<N by omega))).symm
      _ ≤ X := Real.exp_le_exp.mpr (le_mul_of_one_le_left hL.le hD))
  have hr : (r:ℝ)≤2*L^2 := hrange
  have hs (j : Fin r) : 0≤(s j).re := by
    have hr' (x t : ℝ) : (ConditionalGoldbach.line x t).re=x := by simp [ConditionalGoldbach.line]
    exact (hr' _ _).symm ▸ (div_pos (zero_lt_one.trans hc) hL).le
  have diag (i j : Fin r) : (∑ x ∈ P, ‖b i j x‖^2) ≤ B :=
    prime_ratio_coeff_sq_mass_le he hn hM hX (hs i) (hs j)
  have hdiagTot : (∑ i, ∑ j, ∑ x ∈ P, ‖b i j x‖^2) ≤ δ*(r:ℝ)*L^4 := by
    apply le_trans _ (hdiag r hr)
    calc
      _ ≤ ∑ _i : Fin r, ∑ _j : Fin r, B :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => diag i j
      _ = (r:ℝ)^2*B := by simp [sq]; ring
  have hq' := hq inst he hlarge hgrh hm
  change (∑ i, ∑ j, offWindowCorrelation T P (b i j) w) ≤ δ*(r:ℝ)*L^4 at hq'
  have htotal : (∑ i, ∑ j, windowCorrelation T P (b i j) w) ≤ 2*δ*(r:ℝ)*L^4 := by
    simp only [windowCorrelation_eq_diagonal_add_off hT,sum_add_distrib]
    linarith only [hdiagTot,hq']
  have hcont (i j : Fin r) : Continuous (fun u => ‖E i j u‖^2) := by
    dsimp [E,primeHeightEntry,heightPhase]; fun_prop
  obtain ⟨t,ht,hmin⟩ := exists_double_window_minimum (fun i j u => ‖E i j u‖^2) hcont hT
  have hentry (i j : Fin r) : (∫ u in (0:ℝ)..T, ∫ v in (0:ℝ)..T, ‖E i j (u-v)‖^2) =
      T^2*windowCorrelation T P (b i j) w := double_height_energy P (b i j) w hT
  simp_rw [hentry] at hmin
  simp only [←mul_sum] at hmin
  have hmat := ((mul_le_mul_iff_right₀ (sq_pos_of_pos hT)).mp hmin).trans htotal
  let A : Matrix (Fin r) (Fin r) ℂ := fun i j => E i j t
  let τ := g/8*L^2
  have hτ : 0<τ := mul_pos (by positivity) (sq_pos_of_pos hL)
  obtain ⟨U,hcod,eU⟩ := frobenius_subspace A hτ
  have hd4 : (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ U):ℝ) ≤ (r:ℝ)/4 := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hτ)).mp
    apply (hcod.trans hmat).trans
    dsimp only [δ,τ]
    nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg g) (Nat.cast_nonneg (α:=ℝ) r)) (pow_nonneg hL.le 4)]
  refine ⟨t,abs_le.mpr ht,U,?_,?_⟩
  · have hfin := U.finrank_quotient_add_finrank
    rw [finrank_euclideanSpace_fin] at hfin
    have hfloor := Nat.floor_le (show 0≤(r:ℝ)/4 by positivity)
    have hrk : (r:ℝ)=2*(k:ℝ) := by simp [r]
    have heqdim : (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ U):ℝ)+Module.finrank ℂ U=(r:ℝ) :=
      by exact_mod_cast hfin
    have h : (k:ℝ)+⌊(r:ℝ)/4⌋₊ ≤ (Module.finrank ℂ U:ℝ) := by linarith only [hfloor,heqdim,hd4,hrk]
    exact_mod_cast h
  · intro z hz
    have h := (abs_le.mp (eU z hz)).1
    change -(g/8)*L^2*‖z‖^2 ≤ primeFarOffDiagonal N H D (fun j : Fin r => shiftPoint c L t j) z
    simp only [shiftPoint_eq,prime_far_height_expansion]
    change -(g/8)*L^2*‖z‖^2 ≤ (∑ i, ∑ j, z i*conj (z j)*A i j).re
    dsimp only [τ] at h
    linarith only [h]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.short_correlation_suffices

