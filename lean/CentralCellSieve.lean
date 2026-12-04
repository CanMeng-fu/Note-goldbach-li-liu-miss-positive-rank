import CentralCleanCells
import SignedShiftSieve
import RemoteTentPowerScale

noncomputable section
open Filter Finset MeasureTheory LiLiuPositiveRank LiLiuRemotePrefix
open Conjectures.Goldbach.ShiftPairSieve.Foundation CentralSelberg
namespace LiLiuCentralCleanCells

/-- Enclose the plateau in an integer sieve interval with length between
sqrt N and 3 N/r whenever r ≤ sqrt N. -/
private theorem enclosure {N r : ℕ} (hN : 1≤N) (hr : 0<r) (hrs : (r:ℝ)≤Real.sqrt N)
    (i : Fin (2*r)) : ∃ b H : ℕ, Real.sqrt N≤(H:ℝ) ∧ (H:ℝ)≤3*(N:ℝ)/r ∧
      mirrorPrimeCell N r i ⊆ Ico b (b+H) := by
  let z := (N:ℝ)*mirrorStart r i
  let b := ⌊z⌋₊
  let H := ⌈(N:ℝ)/r⌉₊+1
  have hn : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  have rr : 0<(r:ℝ) := Nat.cast_pos.mpr hr
  have hw := mirrorWidth_pos hr
  have hroot := Real.sq_sqrt hn.le
  have le : Real.sqrt N ≤ (N:ℝ)/r := (le_div_iff₀ rr).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_left hrs (Real.sqrt_nonneg (N:ℝ)),hroot])
  have step : 1≤(N:ℝ)/r := (Real.one_le_sqrt.mpr (by exact_mod_cast hN)).trans le
  have ceil := Nat.le_ceil ((N:ℝ)/r)
  have ceil' := Nat.ceil_lt_add_one (by positivity : 0≤(N:ℝ)/r)
  have start : 0 ≤ mirrorStart r i := by unfold mirrorStart; positivity
  have bz := Nat.floor_le (mul_nonneg hn.le start)
  have zb := Nat.lt_floor_add_one z
  refine ⟨b,H,?_,?_,?_⟩
  · dsimp only [H]; push_cast; linarith only [le,ceil]
  · dsimp only [H]; push_cast; rw [mul_div_assoc]; linarith only [ceil',step]
  intro p hp
  have hu := (mem_filter.mp hp).2.2.2
  have lo := (lt_div_iff₀ hn).mp hu.1
  have hi := (div_le_iff₀ hn).mp hu.2
  have wid : mirrorWidth r*N ≤ (N:ℝ)/r := by
    unfold mirrorWidth
    field_simp
    linarith
  apply mem_Ico.mpr
  constructor
  · exact_mod_cast (show (b:ℝ)≤p by change (b:ℝ)≤z at bz; dsimp only [z] at bz; nlinarith only [bz,lo,mul_pos hn hw])
  · change p < b+(⌈(N:ℝ)/r⌉₊+1)
    exact_mod_cast (show (p:ℝ)<(b:ℝ)+(⌈(N:ℝ)/r⌉₊+1:ℝ) by
      change z < (b:ℝ)+1 at zb
      dsimp only [z] at zb
      nlinarith only [hi,zb,ceil,wid,mul_pos hn hw])

private theorem eventual_scale :
    ∀ᶠ N : ℕ in atTop, ((max 1 ⌊(Real.log N)^2⌋₊:ℕ):ℝ) ≤ Real.sqrt N := by
  have h := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1/2)).bound zero_lt_one
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually h,eventually_ge_atTop (1:ℕ)] with N hN hn
  have l : (Real.log N)^2 ≤ Real.sqrt N := by
    simpa only [Function.comp_apply,Real.rpow_ofNat,← Real.sqrt_eq_rpow,Real.norm_eq_abs,
      abs_of_nonneg (sq_nonneg (Real.log (N:ℝ))),abs_of_nonneg (Real.sqrt_nonneg _),one_mul] using hN
  rw [Nat.cast_max,Nat.cast_one]
  exact max_le (Real.one_le_sqrt.mpr (by exact_mod_cast hn)) ((Nat.floor_le (sq_nonneg _)).trans l)

/-- Local upper-bound sieving alone gives near-total retention for every
sufficiently large even modulus, independently of its central Goldbach mass. -/
theorem eventually_clean_even {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, Even N → let k := max 1 ⌊(Real.log N)^2⌋₊
      ∀ r : ℕ, 0<r → r≤k → ∀ i : Fin (2*r),
        (1-ε)*(∑ p ∈ mirrorPrimeCell N r i, Real.log (p:ℝ)^2) ≤
          ∑ p ∈ cleanCell N r i, Real.log (p:ℝ)^2 := by
  obtain ⟨H₀,hsieve⟩ := LiLiuSignedShiftSieve.signed_prime_pairs
  have ht : 0<Real.log 2 := Real.log_pos (by norm_num)
  filter_upwards [eventual_scale,LiLiuCentralOddMass.eventually_prime_cell_mass,
    singularSeries_sublog (ε/13000000) (by positivity),
    eventual_power_budget 1 (ε*Real.log 2/8) zero_lt_one (by positivity),
    eventually_ge_atTop (max (H₀^2) 4)] with N scale base sig pow hN
  intro he k r hr hrk i
  have hn4 : 4≤N := (le_max_right ..).trans hN
  have hn : 0<(N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hl : 0<Real.log N := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hk : 0<(k:ℝ) := Nat.cast_pos.mpr (hr.trans_le hrk)
  have rr : 0<(r:ℝ) := Nat.cast_pos.mpr hr
  have rk : (r:ℝ)≤k := by exact_mod_cast hrk
  obtain ⟨b,H,hs,hH,hsub⟩ := enclosure (by omega : 1≤N) hr (rk.trans scale) i
  have hH₀ : H₀≤H := by
    exact_mod_cast ((Real.le_sqrt (Nat.cast_nonneg (α:=ℝ) H₀) hn.le).mpr
      (by exact_mod_cast (le_max_left (H₀^2) 4).trans hN)).trans hs
  let S := (Ico b (b+H)).filter (fun p : ℕ => p.Prime ∧ (N-p).Prime)
  have bound := (hsieve H hH₀ N b (by omega) he.two_dvd).2
  have hsreal : singular N ≤ LiLiuPositiveRank.singularSeries N := by
    rw [←LiLiuHardyBridge.singularSeries_agrees,singular_split]
    apply le_mul_of_one_le_left (zero_le_one.trans (singular_one_le N))
    linarith only [twin_product_ge_half]
  have hroot := Real.sqrt_pos.mpr hn
  have hlogH : Real.log N/2 ≤ Real.log H := by
    simpa only [Real.log_sqrt hn.le] using Real.log_le_log hroot hs
  have hlogHpos : 0<Real.log H := by linarith
  have card := (le_div_iff₀ (sq_pos_of_pos hlogHpos)).mp bound
  have l2 : (Real.log N)^2 ≤ 4*(Real.log H)^2 := by
    nlinarith only [pow_le_pow_left₀ (by positivity : 0≤Real.log N/2) hlogH 2]
  let P := mirrorPrimeCell N r i
  let f := fun p : ℕ => (if p.Prime then Real.log p else 0)*(if (N-p).Prime then Real.log (N-p:ℕ) else 0)
  have count : (∑ p∈P,f p) ≤ (S.card:ℝ)*(Real.log N)^2 := calc
    _ ≤ ∑ p∈P,if p∈S then (Real.log N)^2 else 0 := by
      apply sum_le_sum fun p hp => ?_
      obtain ⟨hb,pp,_,_⟩ := mem_filter.mp hp
      by_cases hq : (N-p).Prime
      · rw [ite_eq_left (mem_filter.mpr ⟨hsub hp,pp,hq⟩ : p∈S)]
        simp only [f,ite_eq_left pp,ite_eq_left hq,pow_two]
        exact mul_le_mul (Real.log_le_log (Nat.cast_pos.mpr pp.pos) (by exact_mod_cast (mem_range.mp hb).le))
          (Real.log_le_log (Nat.cast_pos.mpr hq.pos) (by exact_mod_cast Nat.sub_le N p))
          (Real.log_nonneg (by exact_mod_cast hq.one_le)) hl.le
      · simp [f,hq,show p∉S from fun h => hq (mem_filter.mp h).2.2]
    _ ≤ _ := by
      rw [←sum_filter, sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card (fun p hp => (mem_filter.mp hp).2))) (sq_nonneg _)
  have pair : (∑ p∈P,f p) ≤  ε*((Real.log N/8)*mirrorWidth r*N)/2 := calc
    _ ≤ (S.card:ℝ)*(Real.log N)^2 := count
    _ ≤ 16456*H*singular N := by nlinarith only [card,mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg (α:=ℝ) S.card)]
    _ ≤ 16456*(3*(N:ℝ)/r)*((ε/13000000)*Real.log N) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hH (by norm_num)) (hsreal.trans sig)
        (zero_le_one.trans (singular_one_le _)) (by positivity)
    _ ≤ _ := by unfold mirrorWidth; field_simp; nlinarith only [mul_nonneg (mul_nonneg hε.le hl.le) hn.le]
  have proper : (Real.log N/Real.log 2)*(4*Real.sqrt N*(Real.log N)^2) ≤
      ε*((Real.log N/8)*mirrorWidth r*N)/2 := by
    change 4*(8*(k:ℝ)/1)*Real.sqrt N*(Real.log N)^2 ≤ (ε*Real.log 2/8)*N/4 at pow
    have q := mul_le_mul_of_nonneg_right rk (mul_nonneg (Real.sqrt_nonneg (N:ℝ)) (sq_nonneg (Real.log N)))
    unfold mirrorWidth
    field_simp
    nlinarith only [pow,q]
  have bnd := (le_div_iff₀ hn).mp (base r hr hrk i)
  have loss := (local_cell_loss (by omega : 1≤N) hr i).trans (add_le_add pair proper)
  linarith only [loss,mul_le_mul_of_nonneg_left bnd hε.le]

end LiLiuCentralCleanCells
#print axioms LiLiuCentralCleanCells.eventually_clean_even
