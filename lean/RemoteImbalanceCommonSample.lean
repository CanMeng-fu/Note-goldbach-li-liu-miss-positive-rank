import RemoteImbalanceNearMoment

noncomputable section
open Finset Filter ConditionalGoldbach

namespace LiLiuRemoteSelberg

/-- For any finite family the local signed slope correlations give an upper
bound for its total imbalance energy at one and the same allowed height. -/
theorem eventually_imbalance_common_sample {D h γ a : ℝ}
    (hD : 1≤D) (hh : 0<h) (hγ : 0<γ) (ha : 0<a) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, let L := Real.log N
      let X := Real.exp (D*L)
      let M := ⌊X⌋₊
      let A := ⌊Real.exp ((1-h)*L)⌋₊
      let S := shortShiftPrimes N A ×ˢ Icc 1 (M+1)
      ∃ (d : ℝ) (n m : ℕ), 0<d ∧ 0<n ∧ (m:ℝ)*n*d≤K*L ∧
        ∀ r : ℕ, (r:ℝ)≤2*L^2 → ∀ σ : ℝ, 0≤σ →
        ∀ (t : Fin r → ℝ) (W : ℕ → ℕ → ℝ), (∀ p q, |W p q|≤1) →
        ∀ (s : ℕ) (Z : Fin s → EuclideanSpace ℂ (Fin r)),
          ∃ v : ℝ, 0≤v ∧ v≤K*L ∧
            (∑ i, ‖translatedPrimeImbalance N M A X σ t (Z i) W v‖^2) ≤
              (∑ i, (nearBoxCorrelation S (fun e => imbalanceHeightCoeff N X σ t (Z i) W e.1 e.2)
                (imbalanceFreq N) γ d n m).re) + a*(∑ i, ‖Z i‖^4) := by
  obtain ⟨K,hK,hm⟩ := eventually_imbalance_near_moment hD hh hγ ha
  refine ⟨K,hK,?_⟩
  filter_upwards [hm] with N hm
  intro L X M A S
  obtain ⟨d,n,m,hd,hn,hmd,hq⟩ := hm
  refine ⟨d,n,m,hd,hn,hmd,?_⟩
  intro r hr σ hσ t W hw s Z
  let f (i : Fin s) := translatedPrimeImbalance N M A X σ t (Z i) W
  let F (i : Fin s) (v : ℝ) : ℂ := ((‖f i v‖^2:ℝ):ℂ)
  let c (i : Fin s) := nearBoxCorrelation S (fun e => imbalanceHeightCoeff N X σ t (Z i) W e.1 e.2)
    (imbalanceFreq N) γ d n m
  obtain ⟨k,hk,hs⟩ := exists_heightBox_le_sample d n (fun v => ∑ i, F i v) m hn
  let v := (k:ℝ)*d
  have hk' : k ≤ m*n := hk.trans (Nat.mul_le_mul_left m (Nat.sub_le ..))
  have hv : v ≤ K*L := (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk' : (k:ℝ)≤(m*n:ℕ)) hd.le).trans
    (by simpa only [Nat.cast_mul] using hmd)
  refine ⟨v,mul_nonneg (Nat.cast_nonneg k) hd.le,hv,?_⟩
  rw [heightBox_finset_sum,Complex.re_sum,Complex.re_sum] at hs
  change ∑ i, ‖f i v‖^2 ≤ ∑ i, (heightBox d n (F i) m 0).re at hs
  have ht (i : Fin s) : (heightBox d n (F i) m 0).re ≤ (c i).re + a*‖Z i‖^4 := by
    have he : ‖heightBox d n (F i) m 0 - c i‖ ≤ a*‖Z i‖^4 := hq r hr σ hσ t (Z i) W hw
    have hre := (abs_le.mp ((Complex.abs_re_le_norm _).trans he)).2
    rw [Complex.sub_re] at hre
    linarith only [hre]
  exact hs.trans ((sum_le_sum (fun i _ => ht i)).trans_eq (by rw [sum_add_distrib,←mul_sum]))

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_imbalance_common_sample
