import FrozenTentPrimeMoments
import RemoteSelectedTent

noncomputable section
open Finset Filter MeasureTheory Matrix
open ConditionalGoldbach LiLiuPositiveRank
namespace LiLiuRemotePrefix

/-- In this grid dN = 32kh. The resulting square-root price absorbs
higher prime powers at one seventy-ninth, uniformly in the dilation. -/
theorem explicit_window_margin : ∃ M₀ : ℕ, ∀ {N d A k h : ℕ} {δ : ℝ},
    M₀ ≤ d*N → 0<A → A+(4*k)*(2*h)<d*N → 0<k → d*N=32*k*h →
    (6400/6241:ℝ)*(((2*h:ℕ):ℝ)*variancePrice N d k)<δ →
    0<δ ∧ Real.sqrt (((2*h:ℕ):ℝ)*variancePrice N d k)+
      (h:ℝ)*windowPowerMass A ((4*k)*(2*h))<Real.sqrt δ := by
  obtain ⟨M₀,h₀⟩ := eventually_atTop.mp (eventually_power_mass_le (C:=791/790) (by norm_num))
  refine ⟨M₀,?_⟩
  intro N d A k h δ hM hA hend hk hgeom hδ
  let M := d*N
  let X := ((2*h:ℕ):ℝ)*variancePrice N d k
  have hX : 0≤X := mul_nonneg (Nat.cast_nonneg _) (variancePrice_nonneg ..)
  change (6400/6241:ℝ)*X<δ at hδ
  have hMr : (M:ℝ)=32*(k:ℝ)*(h:ℝ) := by exact_mod_cast hgeom
  have hkR : 0<(k:ℝ) := Nat.cast_pos.mpr hk
  have low := model_price_floor N d k
  have hcost : 98*(M:ℝ)^2/(k:ℝ) ≤ variancePrice N d k := by
    apply le_trans _ low
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by positivity) (singular_series_ge_one N)) hkR.le
  have high : 791/10*((h:ℝ)*Real.sqrt M) ≤ Real.sqrt X := by
    apply (Real.le_sqrt (by positivity) hX).mpr
    apply le_trans _ (mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg (α:=ℝ) (2*h)))
    rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg M),←mul_div_assoc,le_div_iff₀ hkR,hMr]
    push_cast
    nlinarith only [mul_nonneg (sq_nonneg (k:ℝ)) (pow_nonneg (Nat.cast_nonneg (α:=ℝ) h) 3)]
  have hp := h₀ (d*N) hM hA (show A+(4*k)*(2*h) ≤ d*N+1 by omega)
  have hpow : (h:ℝ)*windowPowerMass A ((4*k)*(2*h)) ≤ (1/79:ℝ)*Real.sqrt X := by
    change windowPowerMass A ((4*k)*(2*h)) ≤ (791/790:ℝ)*Real.sqrt M at hp
    linarith only [mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg (α:=ℝ) h),high]
  have hroot : (80/79:ℝ)*Real.sqrt X < Real.sqrt δ := by
    apply (Real.lt_sqrt (by positivity : 0 ≤ (80/79:ℝ)*Real.sqrt X)).mpr
    rw [mul_pow,Real.sq_sqrt hX]
    linarith only [hδ]
  exact ⟨(mul_nonneg (by norm_num) hX).trans_lt hδ,by change Real.sqrt X+_ < _; linarith only [hroot,hpow]⟩


/-- At most one quarter of the coarse grid, up to the endpoint, lies
in the closed window [1/4,1/2]. -/
theorem quarter_window_nodes {M A m k : ℕ} (hM : 0<M) (hk : 0<k)
    (hA : M=4*A) (hm : m=A) : (activeGrid M A m k).card ≤ k/4+1 := by
  have mp : 0<(M:ℝ) := Nat.cast_pos.mpr hM
  have kp : 0<(k:ℝ) := Nat.cast_pos.mpr hk
  have H : (M:ℝ)=4*(A:ℝ) := by exact_mod_cast hA
  have hlo : (A:ℝ)/M=1/4 := (div_eq_iff mp.ne').mpr (by linarith)
  have hhi : ((A:ℝ)+(m:ℝ))/M=1/2 := (div_eq_iff mp.ne').mpr (by rw [hm]; linarith)
  have hsub : activeGrid M A m k ⊆ Icc ((k+3)/4) (k/2) := by
    intro j hj
    have ha := (mem_filter.mp hj).2
    change (A:ℝ)/M ≤ (j:ℝ)/k ∧ (j:ℝ)/k ≤ ((A:ℝ)+m)/M at ha
    rw [hlo,hhi] at ha
    have jl := (le_div_iff₀ kp).mp ha.1
    have ju := (div_le_iff₀ kp).mp ha.2
    have low : k≤4*j := by exact_mod_cast (show (k:ℝ)≤4*(j:ℝ) by linarith only [jl])
    have high : 2*j≤k := by exact_mod_cast (show 2*(j:ℝ)≤(k:ℝ) by linarith only [ju])
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  apply (card_le_card hsub).trans
  rw [Nat.card_Icc]
  omega

/-- A subset of the explicit 4k blocks may be chosen after seeing the
actual prime rows. Only its diagonals and its internal correlations enter. -/
theorem frozen_of_selected_block_correlations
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
        ∃ (s : ℕ) (j : Fin s ↪ Fin n), 0<s ∧
          (∀ a,(12800/6241:ℝ)*(((2*h:ℕ):ℝ)*variancePrice N d k)<G (j a) (j a)) ∧
          let R := ∑ a,∑ c,if a=c then 0 else G (j a) (j c)^2/(G (j a) (j a)*G (j c) (j c))
          ((k+k/4:ℕ):ℝ)*(4*R+(s:ℝ)) < (s:ℝ)^2) :
    LiLiuFrozenReduction.Goal := by
  classical
  obtain ⟨M₀,margin⟩ := explicit_window_margin
  apply frozen_of_active_gram_window_power_mass
  filter_upwards [supply,eventually_ge_atTop M₀] with N hs hN
  intro inst he hlarge hGRH k hmass
  obtain ⟨b,hb,s,j,hspos,hdg,hcorr⟩ := hs he hlarge hGRH hmass
  let n := 4*k
  let l := b*N
  let A := 4*n*l
  let h := 2*l
  let d := 16*n*b
  let E : Matrix (ZMod N) (Fin n) ℝ := fun v a => primeContrastRow N A h n a v
  let G := Eᴴ*E
  let X := ((2*h:ℕ):ℝ)*variancePrice N d k
  change ∀ a,(12800/6241:ℝ)*X<G (j a) (j a) at hdg
  have hk : 0<k := lt_of_lt_of_le (by decide : 0<1) (le_max_left ..)
  have hn : 0<n := by dsimp only [n]; omega
  let I := (univ : Finset (Fin s))
  have hI : I.Nonempty := ⟨⟨0,hspos⟩,mem_univ _⟩
  obtain ⟨a,_,ha⟩ := exists_min_image I (fun a => G (j a) (j a)) hI
  let D := G (j a) (j a)
  have hX : 0≤X := mul_nonneg (Nat.cast_nonneg _) (variancePrice_nonneg ..)
  have hD : 0<D := (mul_nonneg (by norm_num) hX).trans_lt (hdg a)
  have hc' : ((k+k/4+1-1:ℕ):ℝ)*(4*(∑ a,∑ c,if a=c then 0 else G (j a) (j c)^2/(G (j a) (j a)*G (j c) (j c)))+(s:ℝ)) < (s:ℝ)^2 := by
    simpa only [Nat.add_sub_cancel] using hcorr
  obtain ⟨W,hW,hfloor⟩ := rank_of_selected_correlations E j (by omega : 0<k+k/4+1) hspos hD
    (fun j => ha j (mem_univ _)) hc'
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
  have hsq : (6400/6241:ℝ)*X < D/2 := by linarith only [hdg a]
  have hgeom : d*N=32*k*h := by dsimp only [d,n,h,l]; ring
  obtain ⟨hp,hm⟩ := margin hM hA hend hk hgeom hsq
  have hnodes := quarter_window_nodes (M:=d*N) (A:=A) (m:=n*(2*h)) (by omega) hk
    (by dsimp only [d,A,l]; ring) (by dsimp only [h,A]; ring)
  exact ⟨d,A,n*(2*h),k,h,n,D/2,W,hA,hend,hk,hDk,by dsimp only [h]; omega,by omega,le_rfl,hp,hm,hfloor⟩

end LiLiuRemotePrefix
#print axioms LiLiuRemotePrefix.quarter_window_nodes
#print axioms LiLiuRemotePrefix.explicit_window_margin
#print axioms LiLiuRemotePrefix.frozen_of_selected_block_correlations
