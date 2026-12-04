import RemoteShellApproximationScale
import RemoteShellHybridNorm
import FrozenLargePrimeBoundedRank

noncomputable section
open Finset Filter ConditionalGoldbach MeasureTheory LiLiuPositiveRank LiLiuFrozenReduction

namespace LiLiuRemoteSelberg

/-- Above the polylogarithmic conductor-interval cutoff, the norm in this
test depends on the difference of the two ordinary prime indicators only.
The diagonal on the right still uses the original coefficient at each prime. -/
def ShellImbalanceFloor (c K D ε : ℝ) (N k : ℕ) [NeZero N] : Prop :=
  let L := Real.log N
  let r := 2*k
  let X := Real.exp (D*L)
  let A := (range (⌊X⌋₊+1)).filter (largePrimeAt N)
  let B := A.filter (fun p => ⌈L^12⌉₊≤p/N)
  ∃ v : ℝ, |v|≤K*L ∧ ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
    (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ U):ℝ)≤(r:ℝ)/8 ∧ ∀ z∈U,
      let t (i : Fin r) := gridHeight c L i+v
      let s (i : Fin r) := line (c/L) (t i)
      let d := largePrimeFiniteDiagonal N X s z-(modelGain c/32)*L^2*‖z‖^2
      0<d → Real.sqrt d + ε*‖z‖ ≤ shellPrimeNorm (N:=N) A
        (shellHybridCoeff N B (longResidueCoeff X s z) (smoothPrimeRow X (c/L) t z))

theorem shell_imbalance_floor_suffices {c K ε : ℝ} (hc : 1<c) (hK : 0≤K) (hε : 0<ε) :
    ∃ D : ℝ, 1≤D ∧ ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
      frozenLocalGRH N → let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*(k:ℝ)) →
        ShellImbalanceFloor c K D ε N k) → Goal) := by
  obtain ⟨D,hD,hcrit⟩ := bounded_large_prime_floor_suffices hc hK
  refine ⟨D,hD,fun hyp => hcrit ?_⟩
  let H := 4*Real.pi*c+K
  have hc' := zero_lt_one.trans hc
  have hH : 0≤H := by dsimp only [H]; positivity
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hyp,eventually_shell_sample_approx hD hH hε,eventually_twice_frozen_rank_le,
    hl.eventually_ge_atTop c,eventually_ge_atTop (4:ℕ)] with N hyp hs hr hLc hN
  intro inst he hn hgrh k hm
  let L := Real.log N
  let r := 2*k
  let X := Real.exp (D*L)
  let M := ⌊X⌋₊
  let A := (range (M+1)).filter (largePrimeAt N)
  let B := A.filter (fun p => ⌈L^12⌉₊≤p/N)
  change c≤L at hLc
  have hL := hc'.trans_le hLc
  have hX : 1<X := Real.one_lt_exp_iff.mpr (mul_pos (zero_lt_one.trans_le hD) hL)
  have hr' : (r:ℝ)≤2*L^2 := hr
  obtain ⟨v,hv,U,hcod,hU⟩ := hyp inst he hn hgrh hm
  refine ⟨v,hv,U,hcod,?_⟩
  intro z hz
  let t (i : Fin r) := gridHeight c L i+v
  let s (i : Fin r) := line (c/L) (t i)
  let f := longResidueCoeff X s z
  let b := smoothPrimeRow X (c/L) t z
  let d := largePrimeFiniteDiagonal N X s z-(modelGain c/32)*L^2*‖z‖^2
  have hd := actual_large_prime_norm_sq he hN D hX s z
  change (shellPrimeNorm (N:=N) A f)^2 = largePrimeFarOffDiagonal N 0 D s z + largePrimeFiniteDiagonal N X s z at hd
  suffices h : d≤(shellPrimeNorm (N:=N) A f)^2 by
    dsimp only [d] at h
    change -(modelGain c/32)*L^2*‖z‖^2≤largePrimeFarOffDiagonal N 0 D s z
    linarith only [h,hd]
  by_cases hd' : 0<d
  · have hb : ∀ p∈B, p.Prime ∧ L^12≤((p/N:ℕ):ℝ) ∧ (p:ℝ)≤X := by
      intro p hp
      obtain ⟨hp,hj⟩ := mem_filter.mp hp
      obtain ⟨hp,ha⟩ := mem_filter.mp hp
      have hpM : p≤M := Nat.le_of_lt_succ (mem_range.mp hp)
      exact ⟨ha.1,Nat.ceil_le.mp hj,(Nat.cast_le.mpr hpM).trans (Nat.floor_le (Real.exp_pos _).le)⟩
    have happrox := hs inst he r hr' (c/L) (div_nonneg hc'.le hL.le)
      ((div_le_one hL).mpr hLc) t (shift_height_bound hc' hL hr' hv) z B hb
    have err := (shell_hybrid_norm_error A B (filter_subset ..) f b).trans happrox
    have hu := hU z hz hd'
    change Real.sqrt d + ε*‖z‖ ≤ shellPrimeNorm (N:=N) A (shellHybridCoeff N B f b) at hu
    have he' := (abs_le.mp err).1
    have hnorm : Real.sqrt d ≤ shellPrimeNorm (N:=N) A f := by linarith only [hu,he']
    exact (Real.sq_sqrt hd'.le).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg d) hnorm 2)
  · exact (le_of_not_gt hd').trans (sq_nonneg _)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.shell_imbalance_floor_suffices
