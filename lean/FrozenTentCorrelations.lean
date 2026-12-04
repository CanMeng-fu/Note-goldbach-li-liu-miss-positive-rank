import FrozenTentPrimeMoments
import RemoteTentCorrelation

noncomputable section
open Finset Filter MeasureTheory Matrix
open ConditionalGoldbach LiLiuPositiveRank
namespace LiLiuRemotePrefix

/-- On an explicit family of 4k true-prime blocks it suffices to bound
the odd energy of each block below, and the sum of squared correlations
between different normalized blocks above. Only the multiple b is free. -/
theorem frozen_of_block_correlations
    (supply : ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Even N → Real.exp 10<(N:ℝ) → frozenLocalGRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N ≤ (∫ u : ℝ,mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*(k:ℝ)) →
      ∃ b : ℕ, 0<b ∧
        let n := 4*k
        let l := b*N
        let h := 2*l
        let A := 4*n*l
        let d := 16*n*b
        let E : Matrix (ZMod N) (Fin n) ℝ := fun v a => primeContrastRow N A h n a v
        let G := Eᴴ*E
        (∀ a,(289/128:ℝ)*(((2*h:ℕ):ℝ)*variancePrice N d k)<G a a) ∧
          (∑ a,∑ c,if a=c then 0 else G a c^2/(G a a*G c c)) ≤ (n:ℝ)/4) :
    LiLiuFrozenReduction.Goal := by
  classical
  obtain ⟨M₀,margin⟩ := fixed_window_margin
  apply frozen_of_gram_window_power_mass
  filter_upwards [supply,eventually_ge_atTop M₀] with N hs hN
  intro inst he hlarge hGRH k hmass
  obtain ⟨b,hb,hdg,hcorr⟩ := hs he hlarge hGRH hmass
  let n := 4*k
  let l := b*N
  let A := 4*n*l
  let h := 2*l
  let d := 16*n*b
  let E : Matrix (ZMod N) (Fin n) ℝ := fun v a => primeContrastRow N A h n a v
  let G := Eᴴ*E
  let X := ((2*h:ℕ):ℝ)*variancePrice N d k
  change ∀ a,(289/128:ℝ)*X<G a a at hdg
  have hk : 0<k := lt_of_lt_of_le (by decide : 0<1) (le_max_left ..)
  have hn : 0<n := by dsimp only [n]; omega
  let I := (univ : Finset (Fin n))
  have hI : I.Nonempty := ⟨⟨0,hn⟩,mem_univ _⟩
  obtain ⟨a,_,ha⟩ := exists_min_image I (fun j => G j j) hI
  let D := G a a
  have hX : 0≤X := mul_nonneg (Nat.cast_nonneg _) (variancePrice_nonneg ..)
  have hD : 0<D := (mul_nonneg (by norm_num) hX).trans_lt (hdg a)
  have hkn : 2*(k+k) ≤ n := by dsimp only [n]; omega
  obtain ⟨W,hW,hfloor⟩ := half_rank_of_correlations E (by omega : 0<k+k) hkn hD
    (fun j => ha j (mem_univ _)) hcorr
  have hDk : k ≤ d := by
    have hle := Nat.le_mul_of_pos_right (16*n) hb
    change k ≤ 16*n*b
    exact (show k ≤ 16*n by dsimp only [n]; omega).trans hle
  have hM : M₀ ≤ d*N := hN.trans (Nat.le_mul_of_pos_left N (hk.trans_le hDk))
  have hl : 0<l := Nat.mul_pos hb (NeZero.pos N)
  have hA : 0<A := Nat.mul_pos (by omega) hl
  have hend : A+n*(2*h)<d*N := by
    dsimp only [d,A,h,l]
    nlinarith only [Nat.mul_pos (Nat.mul_pos hn hb) (NeZero.pos N)]
  have hn' : k ≤ n := by dsimp only [n]; omega
  have hsq : (289/256:ℝ)*X < D/2 := by linarith only [hdg a]
  obtain ⟨hp,hm⟩ := margin hM hA hend hk hn' le_rfl hsq
  exact ⟨d,A,n*(2*h),k,h,n,D/2,W,hA,hend,hk,hDk,by dsimp only [h]; omega,hW,le_rfl,hp,hm,hfloor⟩

end LiLiuRemotePrefix
#print axioms LiLiuRemotePrefix.frozen_of_block_correlations
