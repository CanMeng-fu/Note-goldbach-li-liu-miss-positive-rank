import RemotePrefixEntry
import RemotePrefixPrice
import RemotePrimeShellCoupling
import RemoteDetection

noncomputable section
open Filter Finset Set MeasureTheory ConditionalGoldbach GoldbachSpectral435
open GoldbachSpectral435.PhysicalTests LiLiuRemoteSamples LiLiuRemoteMixed
open LiLiuPositiveRank LiLiuCentralOddSamples LiLiuCentralOddDiagonal LiLiuRemoteSelberg LiLiuRemoteDetection
namespace LiLiuRemotePrefix

def shellDilation (N : ℕ) := 3*N*⌈(Real.log N)^6⌉₊^2

theorem dilation_mul (N : ℕ) : shellDilation N * N=3*samplingShell N := by
  unfold shellDilation samplingShell; ring

/-- The scaled sampled row of the full residual, including the continuous model. -/
def fullNodeRow (N d : ℕ) (f : ℝ→ℝ) (p : ℕ) :=
  let M := d*N
  Real.sqrt M*(mixedArithmetic N M (inflate d f) (nodeHat M p)-mixedModel N d (inflate d f) (nodeHat M p))

theorem fullNodeRow_eq_entry {N d p : ℕ} [NeZero N] (hd : 0<d) (he : Even N)
    (hl : Real.exp 10<(N:ℝ)) (grh : frozenLocalGRH N) (ha : alpha N<beta)
    (hp : 1<p) (hend : p+1<d*N) {f : ℝ→ℝ} (hf : FiniteModelWeight f) :
    let M := d*N
    let hm := Nat.mul_pos hd (NeZero.pos N)
    let u := testVector N M hm (inflate d f) (inflated (by exact_mod_cast hd) hf)
    let v := testVector N M hm (nodeHat M p) (hat_allowed hp hend)
    fullNodeRow N d f p=Real.sqrt M*(inner ℂ u (residualOperator ha N v)).re := by
  intro M hm u v
  unfold fullNodeRow
  exact congrArg (fun q : ℝ => Real.sqrt M*q) (mixed_entry hd he hl grh ha (inflate d f) (nodeHat M p) (inflated (by exact_mod_cast hd) hf) (hat_allowed hp hend)).symm

private theorem error_budget {R N : ℕ} (hN : 0<(N:ℝ)) (hphi : 0<(N.totient:ℝ)) {L T D δ η : ℝ}
    (hL : 0<L) (hT : L≤T) (hD : 0<D) (hδ : 0<δ) (hη : 0<η)
    (hc : 72*Real.log 4*D*δ=η) (hcard : ((shellPrimes R).card:ℝ)*T≤2*Real.log 4*R)
    (e : ℕ→ℝ) (he : ∀ p∈shellPrimes R,|e p|≤6*Real.sqrt (δ*L)*Real.sqrt (D*L^2)/Real.sqrt N) :
    ∑ p∈shellPrimes R,e p^2 ≤ η*((R:ℝ)*L*T)/(N.totient:ℝ) := by
  let S := shellPrimes R
  have ht := hL.trans_le hT
  have hd : 0≤δ*L := by positivity
  have hdl : 0≤D*L^2 := by positivity
  have hrow (p : ℕ) (hp : p∈S) : e p^2≤36*δ*D*L^3/(N:ℝ) := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (he p hp) 2
    rw [sq_abs,div_pow,mul_pow,mul_pow,Real.sq_sqrt hd,Real.sq_sqrt hdl,Real.sq_sqrt hN.le] at h
    exact h.trans_eq (by ring)
  have hs := sum_le_sum (s:=S) (fun p hp => hrow p hp)
  rw [sum_const,nsmul_eq_mul] at hs
  apply hs.trans
  rw [←mul_div_assoc]
  apply (div_le_div_iff₀ hN hphi).mpr
  have hφ : (N.totient:ℝ)≤N := by exact_mod_cast Nat.totient_le N
  have hbase : (S.card:ℝ)*L≤2*Real.log 4*R :=
    (mul_le_mul_of_nonneg_left hT (Nat.cast_nonneg _)).trans hcard
  have hmid : (S.card:ℝ)*(36*δ*D*L^3)≤η*(R:ℝ)*L^2 := by
    calc
      _ = ((S.card:ℝ)*L)*(36*δ*D*L^2) := by ring
      _ ≤ (2*Real.log 4*R)*(36*δ*D*L^2) := mul_le_mul_of_nonneg_right hbase (by positivity)
      _ = _ := by rw [←hc]; ring
  have h1 := mul_le_mul_of_nonneg_right hmid hphi.le
  have h2 := mul_le_mul_of_nonneg_left hφ (show 0≤η*(R:ℝ)*L^2 by positivity)
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT hL.le) (show 0≤η*(R:ℝ)*N by positivity)
  nlinarith only [h1,h2,h3]

/-- Simultaneously in all unit central mirror directions, the actual scaled
remote operator entries retain a positive fraction of the prime-row energy. -/
theorem eventually_full_prime_rows :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Even N → Real.exp 10<(N:ℝ) → frozenLocalGRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N≤(∫ u : ℝ,mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*k) →
      ∀ (_ha : alpha N<beta) (r : ℕ),0<r → r≤k → ∀ x : Fin (2*r)→ℝ,(∑ i,x i^2)=1 →
        let R := samplingShell N
        (mirrorDiagonalConstant/512)*((R:ℝ)*Real.log N*Real.log R)/(N.totient:ℝ) ≤
          ∑ p∈shellPrimes R,fullNodeRow N (shellDilation N) (mirrorTest r x) p^2 := by
  let D := 8/(∫ u : ℝ,mirrorProfile u^2)
  have hD : 0<D := div_pos (by norm_num) mirror_mass_pos
  let η := mirrorDiagonalConstant/1024
  have hη : 0<η := div_pos mirrorDiagonalConstant_pos (by norm_num)
  let δ := η/(72*Real.log 4*D)
  have hl4 : 0<Real.log 4 := Real.log_pos (by norm_num)
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hc : 72*Real.log 4*D*δ=η := by dsimp [δ]; field_simp
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_shell_size,eventually_singular_sq_small hδ,eventually_shell_mirror_coupling,
    hlog.eventually_ge_atTop 1,eventually_ge_atTop (4:ℕ)] with N hsize hsig hraw hlogN hn
  intro inst hEven hbig grh k hcentral ha r hr hk x hx R
  let L := Real.log N
  let T := Real.log R
  let d := shellDilation N
  let f := mirrorTest r x
  let b := oddSampleMap N r x
  let P (p : ℕ) := Real.log p*b (p:ZMod N)
  let Z := fullNodeRow N d f
  let e (p : ℕ) := Z p-P p
  have hN : 0<(N:ℝ) := by exact_mod_cast NeZero.pos N
  have hφ : 0<(N.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos N)
  have hR : 4≤R := hn.trans hsize.1
  have hRr : 0<(R:ℝ) := by exact_mod_cast (by omega : 0<R)
  have hL : 0<L := by change 1≤L at hlogN; linarith
  have hT : L≤T := Real.log_le_log hN (by exact_mod_cast hsize.1)
  have hM : d*N=3*R := dilation_mul N
  have hd : 0<d := by
    by_contra! h
    have h0 : d=0 := by omega
    rw [h0,zero_mul] at hM
    omega
  have hs (j : ℕ) (hj : j∈range (2*d)) : |ConditionalGoldbach.singularSeries ((j+1)*N)|≤Real.sqrt (δ*L) := by
    have htop : (j+1)*N≤N^5 := by
      calc
        _ ≤ (2*d)*N := Nat.mul_le_mul_right N (mem_range.mp hj)
        _ = 6*R := by rw [Nat.mul_assoc,hM]; omega
        _ ≤ _ := hsize.2
    apply (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr
    rw [sq_abs]
    exact hsig _ (Nat.mul_pos (Nat.succ_pos _) (NeZero.pos N)) htop
  have hfB (u : ℝ) : |f u|≤Real.sqrt (D*L^2) := by
    apply (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr
    rw [sq_abs]
    apply (mirrorTest_sq_le hr x hx u).trans
    have hkL : (k:ℝ)≤L^2 := by
      dsimp [k]; rw [Nat.cast_max,Nat.cast_one]
      exact max_le (one_le_pow₀ hlogN) (Nat.floor_le (sq_nonneg _))
    have hh : (r:ℝ)≤L^2 := (by exact_mod_cast hk : (r:ℝ)≤k).trans hkL
    dsimp only [D]
    calc
      _ = 8/(∫ u : ℝ,mirrorProfile u^2)*(r:ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh hD.le
  let wf := mirrorWeight hr x
  have he (p : ℕ) (hp : p∈shellPrimes R) : |e p|≤6*Real.sqrt (δ*L)*Real.sqrt (D*L^2)/Real.sqrt N := by
    obtain ⟨hp',hprime⟩ := mem_filter.mp hp
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hp'
    have hend : p+1<d*N := by rw [hM]; omega
    have hentry := genuine_hat_entry hd hEven hbig grh ha hprime (hsize.1.trans_lt hlo) hend wf wf.support_subset
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hs hfB
    have hid := fullNodeRow_eq_entry hd hEven hbig grh ha hprime.one_lt hend wf
    change |fullNodeRow N d f p-P p|≤_
    change |fullNodeRow N d (mirrorTest r x) p-P p|≤_
    rw [hid]
    exact hentry
  have hE := error_budget hN hφ hL hT hD hδ hη hc (shell_prime_card (by omega : 1≤R)) e he
  have hP := hraw grh hcentral r hr hk x hx
  change (mirrorDiagonalConstant/128)*(L*T)/(N.totient:ℝ)≤∑ p∈shellPrimes R,P p^2/(R:ℝ) at hP
  rw [←sum_div] at hP
  have hP' := (le_div_iff₀ hRr).mp hP
  have htri := sum_le_sum (s:=shellPrimes R) (fun p _ => show P p^2≤2*Z p^2+2*e p^2 by
    dsimp only [e]; nlinarith only [sq_nonneg (2*Z p-P p)])
  rw [sum_add_distrib,←mul_sum,←mul_sum] at htri
  change (mirrorDiagonalConstant/512)*((R:ℝ)*L*T)/(N.totient:ℝ)≤∑ p∈shellPrimes R,Z p^2
  dsimp only [η] at hE
  let Q := mirrorDiagonalConstant*((R:ℝ)*L*T)/(N.totient:ℝ)
  have hQ : 0≤Q := div_nonneg (mul_nonneg mirrorDiagonalConstant_pos.le (mul_nonneg (mul_nonneg hRr.le hL.le) (hL.trans_le hT).le)) hφ.le
  have h1 : Q/128 ≤ ∑ p∈shellPrimes R,P p^2 := (show Q/128=_ by dsimp [Q]; ring).le.trans hP'
  have h2 : ∑ p∈shellPrimes R,e p^2 ≤ Q/1024 := hE.trans_eq (by dsimp [Q]; ring)
  calc
    _ = Q/512 := by dsimp [Q]; ring
    _ ≤ _ := by linarith only [htri,h1,h2,hQ]

end LiLiuRemotePrefix
#print axioms LiLiuRemotePrefix.dilation_mul
#print axioms LiLiuRemotePrefix.fullNodeRow_eq_entry
#print axioms LiLiuRemotePrefix.eventually_full_prime_rows
