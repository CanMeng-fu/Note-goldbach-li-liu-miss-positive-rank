import RemotePeriodicPrimeBands
import RemoteMaskedBandPairs
import DilationShellMass

noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate

namespace LiLiuRemoteSelberg

/-- Below a polynomial extension of the modulus, every nonzero off-diagonal
pair has an endpoint in the band around log N. -/
private theorem prefix_hits_band {N M p q : ℕ} {c h : ℝ}
    (hN : 0<N) (hwide : Real.log 2≤h*Real.log N)
    (hM : (M:ℝ)≤Real.exp ((1+h)*Real.log N)) (hp : 0<p) (hq : 0<q)
    (hpM : p≤M) (hqM : q≤M) (hsum : N≤p+q) :
    periodicLogBand c (Real.log N) (Real.log N) h p ∨
      periodicLogBand c (Real.log N) (Real.log N) h q := by
  let L := Real.log N
  have hit (n m : ℕ) (hn : 0<n) (hm : m≤n) (hnM : n≤M) (hadd : N≤n+m) :
      periodicLogBand c L L h n := by
    have hn' : 0<(n:ℝ) := Nat.cast_pos.mpr hn
    have htwo : (N:ℝ) ≤ 2*(n:ℝ) := by exact_mod_cast (show N≤2*n by omega)
    have hl := Real.log_le_log (Nat.cast_pos.mpr hN) htwo
    rw [Real.log_mul (by norm_num) hn'.ne'] at hl
    have hu := Real.log_le_log hn' ((Nat.cast_le.mpr hnM).trans hM)
    rw [Real.log_exp] at hu
    refine ⟨0,?_⟩
    simp only [Int.cast_zero,zero_mul,sub_zero]
    dsimp only [L]
    exact abs_le.mpr ⟨by linarith only [hwide,hl],by linarith only [hu]⟩
  rcases le_total p q with hpq|hqp
  · exact Or.inr (hit q p hq hpq hqM (by omega))
  · exact Or.inl (hit p q hp hqp hpM hsum)

/-- Uniform in the original Selberg cutoff X, in the shift, and in the
pair weights. Every power saving holds with a fixed positive prefix exponent
and an arbitrarily small loss of dimension. -/
theorem eventually_power_prefix_small {c θ : ℝ} (hc : 0<c) (hθ : 0<θ) :
    ∃ h : ℝ, 0<h ∧ ∀ A : ℝ, 0≤A →
      ∀ᶠ N : ℕ in atTop, let L := Real.log N
        let r := 2*max 1 ⌊L^2⌋₊
        ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
          (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ U):ℝ) ≤ θ*r ∧
          ∀ z ∈ U, ∀ v X : ℝ, 1<X → ∀ M : ℕ, 1≤M → (M:ℝ)≤Real.exp ((1+h)*L) →
          ∀ w : ℕ → ℕ → ℂ,
          (∀ p ∈ Icc 1 M, ∀ q ∈ Icc 1 M, ‖w p q‖≤1) →
          (∀ p ∈ Icc 1 M, ∀ q ∈ Icc 1 M, p+q<N → w p q=0) →
          let f := longResidueCoeff X (fun j : Fin r => shiftPoint c L v j) z
          ‖∑ p ∈ Icc 1 M,∑ q ∈ Icc 1 M, w p q*f p*conj (f q)‖ ≤ Real.exp (-A*L)*‖z‖^2 := by
  obtain ⟨h,hh,hphase⟩ := eventually_periodic_grid_synthesis hc hθ
  refine ⟨h,hh,?_⟩
  intro A hA
  let B := A+h+2
  have hB : 0<B := by dsimp [B]; linarith
  let C := 8*(Real.log 4+4)^2
  have hC : 0<C := by dsimp [C]; positivity
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hlim := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4
  filter_upwards [hphase B hB,eventually_twice_frozen_rank_le,eventually_ge_atTop (2:ℕ),
    hl.eventually_ge_atTop (Real.log 2/h),
    hl.eventually (hlim.eventually_le_const (show 0<1/(4*C) by positivity))]
    with N hb hr hN hwide hsmall
  intro L r
  obtain ⟨U,hU,hu⟩ := hb L
  refine ⟨U,hU,?_⟩
  intro z hz v X hX M hM hcut w hw hzero f
  have hL : 0<L := Real.log_pos (by exact_mod_cast hN)
  have hwide' : Real.log 2≤h*L := ((div_le_iff₀ hh).mp hwide).trans_eq (mul_comm ..)
  let P := periodicLogBand c L L h
  let s := fun j : Fin r => shiftPoint c L v j
  have hs (j : Fin r) : 0≤(s j).re := (div_pos hc hL).le.trans_eq (by simp [s,shiftPoint,ConditionalGoldbach.line])
  have heq : (∑ p ∈ Icc 1 M,∑ q ∈ Icc 1 M,w p q*f p*conj (f q)) =
      ∑ p ∈ Icc 1 M,∑ q ∈ Icc 1 M,if P p ∨ P q then w p q*f p*conj (f q) else 0 := by
    apply sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
    split_ifs with hit
    · rfl
    · have hn : p+q<N := by
        by_contra! hn
        exact hit (prefix_hits_band (by omega : 0<N) hwide' hcut (mem_Icc.mp hp).1
          (mem_Icc.mp hq).1 (mem_Icc.mp hp).2 (mem_Icc.mp hq).2 hn)
      simp [hzero p hp q hq hn]
  rw [heq]
  have hbase := masked_band_pair_mass hX hM s hs z P w hw
    (fun p hp hP => hu z hz v X hX p (mem_Icc.mp hp).1 hP)
  change (r:ℝ)≤2*L^2 at hr
  change L^4*Real.exp (-L) ≤ 1/(4*C) at hsmall
  have hsr := pow_le_pow_left₀ (Nat.cast_nonneg r : (0:ℝ) ≤ r) hr 2
  have hbig := mul_le_mul (mul_le_mul_of_nonneg_right hsr (Real.exp_pos (-B*L)).le) hcut
    (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  have he : Real.exp (-B*L)*Real.exp ((1+h)*L) = Real.exp (-A*L)*Real.exp (-L) := by
    rw [←Real.exp_add,←Real.exp_add]
    dsimp only [B]
    congr 1
    ring
  have hbound : C*(2*L^2)^2*Real.exp (-B*L)*Real.exp ((1+h)*L) ≤ Real.exp (-A*L) := by
    rw [mul_assoc _ (Real.exp _) _,he]
    have ht := (le_div_iff₀ (show 0<4*C by positivity)).mp hsmall
    linarith only [mul_le_mul_of_nonneg_left ht (Real.exp_pos (-A*L)).le]
  apply hbase.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  change C*(r:ℝ)^2*Real.exp (-B*L)*M ≤ Real.exp (-A*L)
  linarith only [mul_le_mul_of_nonneg_left hbig hC.le,hbound]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_power_prefix_small
