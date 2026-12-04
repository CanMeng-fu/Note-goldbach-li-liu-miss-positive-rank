import RemoteTentShiftSieve
import FrozenPrimeTentGram
import RemotePrefixPrice

noncomputable section
open Finset Matrix
open Conjectures.Goldbach.ShiftPairSieve.Foundation CentralSelberg
namespace LiLiuRemotePrefix

theorem one_le_stepEnergy : 1 ≤ stepEnergy := by
  have h := LiLiuPositiveRank.point_sq_le_cell
    (show ContDiff ℝ 1 Real.smoothTransition from Real.smoothTransition.contDiff)
    (a:=0) (b:=1) (x:=1) (by constructor <;> norm_num)
    (Real.smoothTransition.zero_of_nonpos le_rfl)
  simpa [stepEnergy,Real.smoothTransition.one_of_one_le le_rfl] using h

/-- The frozen price includes a model term even before the prime-power
and Hardy prices are paid. -/
theorem model_price_floor (N d J : ℕ) :
    98*((d*N:ℕ):ℝ)^2*ConditionalGoldbach.singularSeries N/(J:ℝ) ≤ variancePrice N d J := by
  let K := 196*ConditionalGoldbach.singularSeries N/(J:ℝ)
  have hK : 0 ≤ K := by dsimp [K]; positivity [(ConditionalGoldbach.singularSeries_pos N).le]
  let c := shellLossCoefficient (d*N) J (ConditionalGoldbach.alpha N) (LiLiuFrozenReduction.cutoff N) K
  have hc : K ≤ c := by
    dsimp [c,shellLossCoefficient]
    have h := (LiLiuFrozenReduction.cutoff_pos N).le
    exact le_add_of_nonneg_left (by positivity)
  have hprice : K ≤ stepEnergy*c := by
    simpa only [one_mul] using mul_le_mul one_le_stepEnergy hc hK (one_le_stepEnergy.trans' zero_le_one)
  have h := mul_le_mul_of_nonneg_left hprice (sq_nonneg ((d*N:ℕ):ℝ))
  change 98*((d*N:ℕ):ℝ)^2*ConditionalGoldbach.singularSeries N/(J:ℝ) ≤ 
    ((d*N:ℕ):ℝ)^2*stepEnergy*c/2
  calc
    _ = ((d*N:ℕ):ℝ)^2*K/2 := by dsimp only [K]; ring
    _ ≤ _ := (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

/-- A necessary block length for the moment certificate. The logarithm
comparison permits a window whose length is a fixed power of the endpoint. -/
theorem sieved_length_necessary :
    ∃ L₀ : ℕ, ∀ {N A d J h n : ℕ} [NeZero N], Even N → 0<h → 0<n → 0<J →
      let M := d*N
      let L := n*(2*h)
      A+L ≤ M → L₀ ≤ L → 1<L → ∀ (D δ : ℝ), 0 ≤ D → Real.log M ≤ D*Real.log L →
      variancePrice N d J < δ/((2*h:ℕ):ℝ) →
      let E : Matrix (ZMod N) (Fin n) ℝ := fun v a => primeContrastRow N A h n a v
      (n:ℝ)*δ<(Eᴴ*E).trace →
      392*(n:ℝ)^2*ConditionalGoldbach.singularSeries N/(J:ℝ) <
        Real.log 4*Real.log M+32912*D^2*singular N*(h:ℝ)/(N:ℝ) := by
  classical
  obtain ⟨L₀,htrace⟩ := prime_tent_sieved_trace
  refine ⟨L₀,?_⟩
  intro N A d J h n inst he hh hn hJ M L hend hL hlarge D δ hD hlog hmargin E hT
  let σ := ConditionalGoldbach.singularSeries N
  have hs : 0 ≤ σ := (ConditionalGoldbach.singularSeries_pos N).le
  have hs' : 0 ≤ singular N := zero_le_one.trans (singular_one_le _)
  have hNr : 0<(N:ℝ) := by exact_mod_cast NeZero.pos N
  have hhr : 0<(h:ℝ) := by exact_mod_cast hh
  have hnr : 0<(n:ℝ) := by exact_mod_cast hn
  have hjr : 0<(J:ℝ) := by exact_mod_cast hJ
  have hLr : 0<(L:ℝ) := by exact_mod_cast (by omega : 0<L)
  have hML : (L:ℝ) ≤ M := by exact_mod_cast (show L ≤ M by omega)
  have hMr : 0<(M:ℝ) := hLr.trans_le hML
  have hℓ : 0<Real.log (L:ℝ) := Real.log_pos (by exact_mod_cast hlarge)
  have hmℓ : 0 ≤ Real.log (M:ℝ) := hℓ.le.trans (Real.log_le_log hLr hML)
  have hrepr : (L:ℝ)=(n:ℝ)*(2*h) := by simp [L]
  have hδ := (lt_div_iff₀ (by exact_mod_cast Nat.mul_pos (by decide : 0<2) hh :
    (0:ℝ)<((2*h:ℕ):ℝ))).mp ((model_price_floor N d J).trans_lt hmargin)
  have ht : (Eᴴ*E).trace = ∑ a : Fin n,∑ v : ZMod N,primeContrastRow N A h n a v^2 := by
    change (∑ i,∑ j,star (E j i)*E j i)=_
    simp only [star_trivial,E,sq]
  rw [ht] at hT
  have hupper := htrace he hh hend hL
  have hfrac : ((2*h/N:ℕ):ℝ) ≤ 2*(h:ℝ)/N := by
    apply (le_div_iff₀ hNr).mpr
    exact_mod_cast Nat.div_mul_le_self (2*h) N
  have hm2 := pow_le_pow_left₀ hmℓ hlog 2
  rw [mul_pow] at hm2
  let B := (n:ℝ)*δ
  have hpair : 2*((h:ℝ)*Real.log M)^2*(8228*(L:ℝ)*singular N*(2*h/N:ℕ)/(Real.log L)^2) ≤ (h:ℝ)^2*(M:ℝ)*(32912*D^2*singular N*(h:ℝ)/(N:ℝ)) := by
    calc
      _ = 16456*(h:ℝ)^2*singular N*(L:ℝ)*((2*h/N:ℕ):ℝ)*((Real.log M)^2/(Real.log L)^2) := by ring
      _ ≤ 16456*(h:ℝ)^2*singular N*(M:ℝ)*(2*(h:ℝ)/N)*D^2 := by
        gcongr
        exact (div_le_iff₀ (sq_pos_of_pos hℓ)).mpr hm2
      _ = _ := by ring
  have htotal : B < (h:ℝ)^2*(M:ℝ)*(Real.log 4*Real.log M+32912*D^2*singular N*(h:ℝ)/(N:ℝ)) := by
    apply (hT.trans_le hupper).trans_le
    exact (add_le_add_right hpair ((h:ℝ)^2*Real.log M*(Real.log 4*M))).trans_eq (by ring)
  have hlow : ((h:ℝ)^2*(M:ℝ))*(392*(n:ℝ)^2*σ/(J:ℝ)) < B := by
    have hsM := mul_le_mul_of_nonneg_right hML (by positivity :
      0 ≤ 196*(n:ℝ)*(h:ℝ)*(M:ℝ)*σ/(J:ℝ))
    have hnd := mul_lt_mul_of_pos_left hδ hnr
    change _ < (n:ℝ)*δ at hnd
    push_cast at hnd
    change (n:ℝ)*(98*(d*N:ℝ)^2*σ/(J:ℝ)*(2*(h:ℝ))) < _ at hnd
    have hcast : (M:ℝ)=(d:ℝ)*N := by simp [M]
    rw [←hcast] at hnd
    rw [hrepr] at hsM
    calc
      _ = ((n:ℝ)*(2*(h:ℝ)))*(196*(n:ℝ)*(h:ℝ)*(M:ℝ)*σ/(J:ℝ)) := by ring
      _ ≤ _ := hsM
      _ = (n:ℝ)*(98*(M:ℝ)^2*σ/(J:ℝ)*(2*(h:ℝ))) := by ring
      _ < _ := hnd
  exact (mul_lt_mul_iff_right₀ (mul_pos (sq_pos_of_pos hhr) hMr)).mp
    (hlow.trans htotal)

/-- Once the logarithmic diagonal is smaller than the displayed price,
the half-length divided by N must grow at least as n²/J. -/
theorem sieved_length_after_diagonal {N J h n M : ℕ}
    {D : ℝ} (hD : 0<D)
    (hnecessary : 392*(n:ℝ)^2*ConditionalGoldbach.singularSeries N/(J:ℝ) <
      Real.log 4*Real.log M+32912*D^2*singular N*(h:ℝ)/(N:ℝ))
    (hdiag : Real.log 4*Real.log M ≤ 196*(n:ℝ)^2*ConditionalGoldbach.singularSeries N/(J:ℝ)) :
    196*(2*(∏' p : ℕ,LiLiuPositiveRank.twinFactor p))*(n:ℝ)^2/(J:ℝ)/(32912*D^2) < (h:ℝ)/(N:ℝ) := by
  have hS : 0<singular N := zero_lt_one.trans_le (singular_one_le _)
  have h₁ : 196*(n:ℝ)^2*ConditionalGoldbach.singularSeries N/(J:ℝ) <
      32912*D^2*singular N*(h:ℝ)/(N:ℝ) := by
    have hrewrite : 392*(n:ℝ)^2*ConditionalGoldbach.singularSeries N/(J:ℝ) =
        2*(196*(n:ℝ)^2*ConditionalGoldbach.singularSeries N/(J:ℝ)) := by ring
    rw [hrewrite] at hnecessary
    linarith only [hnecessary,hdiag]
  rw [singular_split] at h₁
  apply (div_lt_iff₀ (by positivity : 0<32912*D^2)).mpr
  apply (mul_lt_mul_iff_left₀ hS).mp
  convert h₁ using 1 <;> ring

/-- For any fixed polynomial endpoint and logarithmic comparison, a moment
certificate for the frozen count needs half-length at least c N n²/J. -/
theorem eventually_tent_length_floor (F : ℕ) {D : ℝ} (hD : 0<D) :
    ∃ c : ℝ, 0<c ∧ ∃ L₀ : ℕ, ∀ᶠ N : ℕ in Filter.atTop, ∀ [NeZero N], Even N →
      ∀ {A d J h n : ℕ}, 0<h → 0<J → J ≤ n → max 1 ⌊(Real.log N)^2⌋₊ ≤ n →
      let M := d*N
      let L := n*(2*h)
      A+L ≤ M → M ≤ N^F → L₀ ≤ L → 1<L → Real.log M ≤ D*Real.log L → ∀ δ : ℝ,
      variancePrice N d J < δ/((2*h:ℕ):ℝ) →
      let E : Matrix (ZMod N) (Fin n) ℝ := fun v a => primeContrastRow N A h n a v
      (n:ℝ)*δ<(Eᴴ*E).trace → c*(n:ℝ)^2/(J:ℝ)<(h:ℝ)/(N:ℝ) := by
  obtain ⟨L₀,hfloor⟩ := sieved_length_necessary
  obtain ⟨s₀,hs₀,hs⟩ := LiLiuPositiveRank.frozen_product_and_floor.2
  let C := 2*(∏' p : ℕ,LiLiuPositiveRank.twinFactor p)
  have hC : 0<C := by
    have h := singular_split 1
    simpa [C,singular] using h.symm.trans_gt (ConditionalGoldbach.singularSeries_pos 1)
  refine ⟨196*C/(32912*D^2),by positivity,L₀,?_⟩
  let B := Real.log 4*(F:ℝ)
  have hB : 0 ≤ B := mul_nonneg (Real.log_nonneg (by norm_num)) (Nat.cast_nonneg _)
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop (2*B/(196*s₀)),ht.eventually_ge_atTop 2] with N hL h2
  intro inst he A d J h n hh hJ hJn hk M L hend hpoly hL₀ hlen hlogs δ hmargin E hT
  let x := Real.log (N:ℝ)
  change 2*B/(196*s₀) ≤ x at hL
  change 2 ≤ x at h2
  have hx : 0 ≤ x := by linarith
  have hj : 0<(J:ℝ) := Nat.cast_pos.mpr hJ
  have hn : 0<n := hJ.trans_le hJn
  have hjn : (J:ℝ) ≤ n := by exact_mod_cast hJn
  have hkn : (⌊x^2⌋₊:ℝ) ≤ n := by exact_mod_cast (le_max_right 1 ⌊x^2⌋₊).trans hk
  have hx2 : x^2 ≤ 2*(n:ℝ) := by linarith only [Nat.lt_floor_add_one (x^2),hkn,show (1:ℝ) ≤ n by exact_mod_cast hn]
  have hsize : B*x ≤ 196*s₀*n := by
    have ha := (div_le_iff₀ (by positivity : 0<196*s₀)).mp hL
    nlinarith only [mul_le_mul_of_nonneg_right ha hx,mul_le_mul_of_nonneg_left hx2 (by positivity : 0 ≤ 196*s₀)]
  have hlogM : Real.log (M:ℝ) ≤ (F:ℝ)*x := by
    have hm : 0<M := by omega
    have hl := Real.log_le_log (Nat.cast_pos.mpr hm : (0:ℝ)<M)
      (show (M:ℝ) ≤ (N:ℝ)^F by exact_mod_cast hpoly)
    rwa [Real.log_pow] at hl
  have hsig : s₀ ≤ ConditionalGoldbach.singularSeries N := LiLiuHardyBridge.singularSeries_agrees N ▸ hs N
  have hd : Real.log 4*Real.log M ≤ 196*(n:ℝ)^2*ConditionalGoldbach.singularSeries N/(J:ℝ) := by
    calc
      _ ≤ B*x := (mul_le_mul_of_nonneg_left hlogM (Real.log_nonneg (by norm_num))).trans_eq (by dsimp [B]; ring)
      _ ≤ _ := hsize
      _ ≤ 196*(n:ℝ)^2*ConditionalGoldbach.singularSeries N/(J:ℝ) := by
        apply (le_div_iff₀ hj).mpr
        have hh' := mul_le_mul hjn hsig hs₀.le (Nat.cast_nonneg n)
        nlinarith only [mul_le_mul_of_nonneg_left hh' (by positivity : 0 ≤ 196*(n:ℝ))]
  have hnec := hfloor he hh hn hJ hend hL₀ hlen D δ hD.le hlogs hmargin hT
  have hresult := sieved_length_after_diagonal hD hnec hd
  convert hresult using 1
  dsimp [C]
  ring

end LiLiuRemotePrefix
#print axioms LiLiuRemotePrefix.one_le_stepEnergy
#print axioms LiLiuRemotePrefix.model_price_floor
#print axioms LiLiuRemotePrefix.sieved_length_necessary
#print axioms LiLiuRemotePrefix.sieved_length_after_diagonal
#print axioms LiLiuRemotePrefix.eventually_tent_length_floor
