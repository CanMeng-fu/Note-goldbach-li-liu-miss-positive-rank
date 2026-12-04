import RemoteLargePrimeMatrix
import RemotePrimeRatioCoefficients

noncomputable section
open Filter Finset
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped Topology

namespace LiLiuRemoteSelberg

theorem edgeEntry_sq_mass_le {N M : ℕ} [NeZero N] (he : Even N) (hN : 4≤N) (hM : N≤M)
    {X : ℝ} (hX : 1<X) {s v : ℂ} (hs : 0 ≤ s.re) (hv : 0 ≤ v.re) :
    (∑ p,∑ q,‖edgeEntry N M X s v p q‖^2) ≤ 12*(1+Real.log M)^6/(N:ℝ) := by
  classical
  let V := largePrimeVertices N M
  let B := primeRatioPairs N 0 M
  let f (a : ℕ×ℕ) := if a∈B then ‖ratioEntryCoeff N X s v a‖^2 else 0
  have hentry (p q : ↥V) : ‖edgeEntry N M X s v p q‖^2 = f (p.val,q.val) := by
    obtain ⟨hp,hp',_⟩ := mem_filter.mp p.property
    obtain ⟨hq,hq',_⟩ := mem_filter.mp q.property
    by_cases heq : p=q
    · subst q
      simp [edgeEntry,f,B,primeRatioPairs]
    have hne : p.val ≠ q.val := fun h => heq (Subtype.ext h)
    by_cases hc : (p.val:ZMod N)=q.val ∨ (p.val:ZMod N)=-(q.val:ZMod N)
    · have hab : (p.val,q.val)∈B := mem_filter.mpr
        ⟨mem_product.mpr ⟨hp,hq⟩,hp'.1,hq'.1,hne,Or.inl (by simpa using hp'.1.pos),hc⟩
      simp [edgeEntry,heq,f,hab]
    · have hab : (p.val,q.val)∉B := fun h => hc (mem_filter.mp h).2.2.2.2.2
      have hz : residueSign N p.val q.val = 0 := by
        simp [residueSign,not_or.mp hc |>.1,not_or.mp hc |>.2]
      simp [edgeEntry,heq,f,hab,ratioEntryCoeff,hz]
  have hf (a : ℕ×ℕ) : 0 ≤ f a := by dsimp [f]; split <;> positivity
  calc
    _ = ∑ p : ↥V, ∑ q : ↥V, f (p.val,q.val) := sum_congr rfl fun p _ => sum_congr rfl fun q _ => hentry p q
    _ = ∑ p : ↥V, ∑ q ∈ V, f (p.val,q) := sum_congr rfl fun p _ => sum_coe_sort V (fun q => f (p.val,q))
    _ = ∑ p ∈ V, ∑ q ∈ V, f (p,q) := sum_coe_sort V (fun p => ∑ q ∈ V, f (p,q))
    _ = ∑ a ∈ V ×ˢ V, f a := (sum_product ..).symm
    _ ≤ ∑ a ∈ (Icc 1 M) ×ˢ (Icc 1 M), f a :=
      sum_le_sum_of_subset_of_nonneg (product_subset_product (filter_subset ..) (filter_subset ..)) (fun a _ _ => hf a)
    _ = ∑ a ∈ B, ‖ratioEntryCoeff N X s v a‖^2 := by
      dsimp only [f]
      rw [←sum_filter]
      congr 1
      ext a
      simp only [mem_filter,B,primeRatioPairs]
      tauto
    _ ≤ _ := prime_ratio_coeff_sq_mass_le he hN hM hX hs hv

theorem eventually_edgeEntry_sq_mass_le {D ε : ℝ} (hD : 1≤D) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N →
    let X := Real.exp (D*Real.log N)
    let M := ⌊X⌋₊
    ∀ s v : ℂ, 0 ≤ s.re → 0 ≤ v.re →
      (∑ p,∑ q,‖edgeEntry N M X s v p q‖^2) ≤ ε*(Real.log N)^2 := by
  have hlim : Tendsto (fun N : ℕ => (Real.log N)^4/(N:ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,Function.comp_def,Real.rpow_ofNat,Real.rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (4:ℝ) (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))
  let C := 12*(1+D)^6
  have hDp : 0<D := by linarith
  have hC : 0<C := by dsimp [C]; positivity
  filter_upwards [hlim.eventually_lt_const (div_pos hε hC),eventually_ge_atTop (4:ℕ),
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 1]
    with N hsmall hN hlog
  intro inst he X M s v hs hv
  let L := Real.log (N:ℝ)
  change 1 ≤ L at hlog
  have hNp : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  have hLp : 0<L := zero_lt_one.trans_le hlog
  have hX : 1<X := Real.one_lt_exp_iff.mpr (mul_pos hDp hLp)
  have hM : N≤M := by
    apply Nat.le_floor
    calc
      (N:ℝ) = Real.exp L := (Real.exp_log hNp).symm
      _ ≤ _ := Real.exp_le_exp.mpr (le_mul_of_one_le_left hLp.le hD)
  have hMp : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have hlogM : Real.log M ≤ D*L := by
    calc
      _ ≤ Real.log X := Real.log_le_log hMp (Nat.floor_le (zero_le_one.trans hX.le))
      _ = _ := Real.log_exp _
  have hpow : (1+Real.log M)^6 ≤ ((1+D)*L)^6 := pow_le_pow_left₀
    (by linarith only [Real.log_natCast_nonneg M]) (by linarith only [hlogM,hlog]) _
  have hsmall' : C*(L^4/N) ≤ ε := by
    rw [mul_comm]
    exact ((lt_div_iff₀ hC).mp hsmall).le
  calc
    _ ≤ _ := edgeEntry_sq_mass_le he hN hM hX hs hv
    _ ≤ 12*((1+D)*L)^6/(N:ℝ) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hpow (by norm_num)) hNp.le
    _ = (C*(L^4/N))*L^2 := by dsimp only [C]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hsmall' (sq_nonneg L)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.edgeEntry_sq_mass_le
#print axioms LiLiuRemoteSelberg.eventually_edgeEntry_sq_mass_le
