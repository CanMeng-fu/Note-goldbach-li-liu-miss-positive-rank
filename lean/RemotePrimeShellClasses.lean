import RemoteGrhMangoldtScale
import RemoteLowPairMass
import ThetaShortIntervals

noncomputable section
open Finset ConditionalGoldbach Complex Filter LiLiuRemotePole
open scoped ComplexConjugate Topology
namespace LiLiuRemoteSelberg

/-- Prime samples in one dyadic shell, with their critical-line weights. -/
def shellPrimes (R : ℕ) := (Ioc R (2*R)).filter Nat.Prime

def shellMass (N R : ℕ) (a : ZMod N) : ℝ :=
  ∑ p ∈ (shellPrimes R).filter (fun p : ℕ => (p : ZMod N)=a), lowAmplitude p

private def twist {N : ℕ} (χ : Character N) (S : Finset ℕ) :=
  ∑ n∈S, (lowAmplitude n : ℂ)*χ n

private theorem shell_twist_all {N : ℕ} (χ : Character N) (R : ℕ) :
    twist χ (Ioc R (2*R)) = sharpCriticalPrefix χ (2*R) 0-sharpCriticalPrefix χ R 0 := by
  have pref (m : ℕ) : sharpCriticalPrefix χ m 0 = twist χ (Ioc 0 m) := by
    unfold sharpCriticalPrefix twist
    rw [show Ioc 0 m=Icc 1 m by ext n; simp; omega]
    refine sum_congr rfl fun n hn => ?_
    have hn0 : 0<(n:ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
    have hs : ((n:ℂ)^(1/2:ℂ))=(Real.sqrt n:ℂ) := by
      rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow hn0.le]
      norm_num
    simp only [line,Complex.ofReal_zero,zero_mul,add_zero,shiftedCoeff,hs,lowAmplitude,Complex.ofReal_div]
    ring
  rw [pref,pref,twist,twist,twist]
  linear_combination sum_Ioc_consecutive (fun n : ℕ => (lowAmplitude n:ℂ)*χ n) (Nat.zero_le R) (show R≤2*R by omega)

private theorem nonprimes_bound : ∃ C : ℝ,0<C ∧ ∀ R : ℕ, 0<R →
    ∑ n ∈ (Ioc R (2*R)).filter (fun n => ¬n.Prime),lowAmplitude n ≤ C := by
  obtain ⟨B,hB⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨2*(|B|+1),by positivity,?_⟩
  intro R hR
  let S := (Ioc R (2*R)).filter (fun n => ¬n.Prime)
  have hrp : 0<Real.sqrt (R:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hR)
  have hmass : ∑ n∈S,mangoldt n ≤ |B| * Real.sqrt (2*R:ℕ) := by
    calc
      _ ≤ ∑ n∈(Ioc 0 (2*R)).filter (fun n => ¬n.Prime),mangoldt n := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun n _ _ => ArithmeticFunction.vonMangoldt_nonneg)
        intro n hn
        obtain ⟨h,hp⟩ := mem_filter.mp hn
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt_trans hR (mem_Ioc.mp h).1,(mem_Ioc.mp h).2⟩,hp⟩
      _ = Chebyshev.psi (2*R:ℕ)-Chebyshev.theta (2*R:ℕ) := by
        rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast]
      _ ≤ _ := (hB _).trans (mul_le_mul_of_nonneg_right (le_abs_self B) (Real.sqrt_nonneg _))
  have hbound : Real.sqrt (2*R:ℕ) ≤ 2*Real.sqrt R := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.sqrt_mul (by positivity : 0≤(2:ℝ))]
    exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩ : Real.sqrt 2 ≤ 2) hrp.le
  change ∑ n∈S,_ ≤ _
  calc
    _ ≤ ∑ n∈S,mangoldt n / Real.sqrt R := by
      apply sum_le_sum fun n hn => ?_
      apply div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg hrp
      exact Real.sqrt_le_sqrt (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hn).1).1.le)
    _ = (∑ n∈S,mangoldt n)/Real.sqrt R := (Finset.sum_div ..).symm
    _ ≤ _ := by
      apply (div_le_iff₀ hrp).mpr
      linarith only [hmass,mul_le_mul_of_nonneg_left hbound (abs_nonneg B),hrp]

/-- The prime-only twist of a whole shell has the same uniform local-GRH
logarithmic bound as the two critical-line integer prefixes. -/
theorem shell_prime_twist_bound : ∃ C : ℝ,0<C ∧ ∀ {N R : ℕ} [NeZero N],
    4≤N → GRH N → 0<R → ∀ (χ : Character N), χ≠1 →
    ∀ K : ℝ, 1≤K → (3*(2*R):ℕ)+1≤Real.exp K → 68*(N:ℝ)≤Real.exp K →
    ‖twist χ (shellPrimes R)‖≤C*K^5 := by
  obtain ⟨B,hB,hbound⟩ := nonprimes_bound
  refine ⟨2*|sharpMangoldtConstant|+B,by positivity,?_⟩
  intro N R inst hN hg hR χ hχ K hK hM hq
  have hp (m : ℕ) (hm : m≤2*R) := sharp_mangoldt_log_power hN hg χ hχ (t:=0) hK
    ((by exact_mod_cast (show 3*m+1≤3*(2*R)+1 by omega) : ((3*m:ℕ):ℝ)+1≤(3*(2*R):ℕ)+1).trans hM)
    (by simpa using (show 34*((N:ℝ)*(|0|+2))≤Real.exp K by simpa [show (34:ℝ)*(N*2)=68*N by ring] using hq))
  let S := Ioc R (2*R)
  let F := S.filter (fun n => ¬n.Prime)
  have hf : ‖twist χ F‖≤B := by
    apply (norm_sum_le ..).trans
    apply le_trans _ (hbound R hR)
    apply sum_le_sum fun n _ => ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (lowAmplitude_nonneg n)]
    exact mul_le_of_le_one_right (lowAmplitude_nonneg n) (χ.norm_le_one _)
  have hid : twist χ (shellPrimes R)+twist χ F=twist χ S := sum_filter_add_sum_filter_not ..
  have h := (norm_sub_le (twist χ S) (twist χ F)).trans (add_le_add_right hf _)
  have hs := (norm_sub_le ..).trans (add_le_add (hp (2*R) le_rfl) (hp R (by omega)))
  have hx : twist χ (shellPrimes R)=twist χ S-twist χ F := by rw [←hid]; abel
  rw [hx]
  have hs' : ‖twist χ S‖ ≤ _ := (shell_twist_all χ R) ▸ hs
  have hone : (1:ℝ) ≤ K^5 := one_le_pow₀ hK
  nlinarith only [h,hs',mul_le_mul_of_nonneg_right (le_abs_self sharpMangoldtConstant) (pow_nonneg (by linarith : 0≤K) 5),mul_le_mul_of_nonneg_left hone hB.le]

private theorem class_shell_discrepancy {N R : ℕ} [NeZero N] (hNR : N≤R) (a : ZMod N)
    (ha : IsUnit a) {B : ℝ} (hB : 0≤B)
    (ht : ∀ χ : Character N, χ≠1 → ‖twist χ (shellPrimes R)‖≤B) :
    |(N.totient:ℝ)*shellMass N R a - ∑ p∈shellPrimes R,lowAmplitude p|≤N.totient*B := by
  classical
  let S := shellPrimes R
  let F (χ : Character N) := twist χ S*conj (χ a)
  have hp (p : ℕ) (hp : p∈S) : IsUnit (p : ZMod N) := by
    obtain ⟨hi,hprime⟩ := mem_filter.mp hp
    apply (ZMod.isUnit_iff_coprime p N).2 (hprime.coprime_iff_not_dvd.mpr _)
    exact Nat.not_dvd_of_pos_of_lt (NeZero.pos N) (hNR.trans_lt (mem_Ioc.mp hi).1)
  have htotal : ∑ χ : Character N,F χ = (N.totient:ℂ)*(shellMass N R a:ℂ) := by
    simp only [F,twist,sum_mul,mul_assoc]
    rw [sum_comm]
    simp_rw [←mul_sum,full_character_orthogonality _ _ ha]
    unfold shellMass
    push_cast
    rw [sum_filter,mul_sum]
    refine sum_congr rfl fun p _ => ?_
    by_cases he : (p:ZMod N)=a <;> simp [he,mul_comm]
  have h₁ : F 1=((∑ p∈S,lowAmplitude p : ℝ):ℂ) := by
    simp only [F,MulChar.one_apply ha,map_one,mul_one,twist,Complex.ofReal_sum]
    refine sum_congr rfl fun p h => ?_
    rw [MulChar.one_apply (hp p h),mul_one]
  let V := (univ : Finset (Character N)).erase 1
  have hid : (∑ χ∈V,F χ)=(N.totient:ℂ)*(shellMass N R a:ℂ)-((∑ p∈S,lowAmplitude p : ℝ):ℂ) := by
    rw [←htotal,←h₁,←sum_erase_add _ _ (mem_univ (1 : Character N))]
    abel
  have hcard : V.card≤N.totient := by
    apply (Finset.card_le_card (erase_subset _ _)).trans_eq
    rw [card_univ,←Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ N
  have he := calc
    ‖∑ χ∈V,F χ‖ ≤ ∑ χ∈V,‖F χ‖ := norm_sum_le .. 
    _ ≤ ∑ _χ∈V,B := by
      apply sum_le_sum fun χ h => ?_
      dsimp only [F]
      rw [norm_mul,norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans (ht χ (ne_of_mem_erase h))
    _ ≤ (N.totient:ℝ)*B := by simpa using mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard : (V.card:ℝ)≤N.totient) hB
  rw [hid] at he
  simpa only [←Complex.ofReal_natCast,←Complex.ofReal_mul,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using he

private theorem eventually_prime_shell_mass :
    ∀ᶠ R : ℕ in atTop, Real.sqrt (R:ℝ)/4 ≤ ∑ p∈shellPrimes R,lowAmplitude p := by
  obtain ⟨R₀,h₀⟩ := eventually_atTop.mp LiLiuThetaShortIntervals.central_short_theta_mass
  filter_upwards [eventually_ge_atTop (max R₀ 1)] with R hR
  have hr : 0<R := by omega
  let M := 4*R
  let k := max 1 ⌊(Real.log M)^2⌋₊
  have h₁ : 1≤(k:ℝ) := by exact_mod_cast (le_max_left 1 _ : 1≤k)
  have hmr : (M:ℝ)=4*R := by simp [M]
  have hlen : (M:ℝ)/(200*(k:ℝ)) ≤ (2*R:ℕ)- (R:ℝ) := by
    rw [hmr,Nat.cast_mul,Nat.cast_ofNat]
    apply (div_le_iff₀ (by positivity : 0<200*(k:ℝ))).mpr
    nlinarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg R : (0:ℝ)≤R), (Nat.cast_nonneg R : (0:ℝ)≤R)]
  have hmain := h₀ M (by dsimp [M]; omega) R (2*R:ℕ) (by rw [hmr]; linarith)
    (by rw [hmr,Nat.cast_mul,Nat.cast_ofNat]; linarith [show (0:ℝ)≤R by positivity]) hlen
  have htheta : Chebyshev.theta (2*R:ℕ)-Chebyshev.theta R=∑ p∈shellPrimes R, Real.log p := by
    simp only [Chebyshev.theta,Nat.floor_natCast,shellPrimes,sum_filter]
    linarith only [sum_Ioc_consecutive (fun p : ℕ => if p.Prime then Real.log p else 0) (Nat.zero_le R) (show R≤2*R by omega)]
  rw [htheta,Nat.cast_mul,Nat.cast_ofNat] at hmain
  have hterm (p : ℕ) (hp : p∈shellPrimes R) : Real.log p ≤ (2*Real.sqrt R)*lowAmplitude p := by
    obtain ⟨hi,hprime⟩ := mem_filter.mp hp
    have hpp : 0<(p:ℝ) := by exact_mod_cast hprime.pos
    have hsq : Real.sqrt p ≤ 2*Real.sqrt R := by
      calc
        _ ≤ Real.sqrt ((2:ℝ)*R) := Real.sqrt_le_sqrt (by exact_mod_cast (mem_Ioc.mp hi).2)
        _ = Real.sqrt 2 * Real.sqrt R := Real.sqrt_mul (by norm_num) _
        _ ≤ _ := mul_le_mul_of_nonneg_right ((Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩ : Real.sqrt 2 ≤ 2) (Real.sqrt_nonneg _)
    rw [lowAmplitude,mangoldt,ArithmeticFunction.vonMangoldt_apply_prime hprime,←mul_div_assoc]
    exact (le_div_iff₀ (Real.sqrt_pos.mpr hpp)).mpr (by nlinarith only [mul_le_mul_of_nonneg_right hsq (Real.log_nonneg (by exact_mod_cast hprime.one_le : 1≤(p:ℝ)))])
  have hsum := sum_le_sum hterm
  rw [←mul_sum] at hsum
  have root := Real.sq_sqrt (Nat.cast_nonneg R)
  have pos := Real.sqrt_pos.mpr (show 0<(R:ℝ) by exact_mod_cast hr)
  apply (le_of_mul_le_mul_left (a:=2*Real.sqrt R) ?_ (by positivity))
  nlinarith only [root,hmain,hsum]

/-- At length N² times the twelfth log power, every reduced residue class
has prime mass in the same shell; the only zero hypothesis is local to N. -/
def samplingShell (N : ℕ) : ℕ := (N*⌈(Real.log N)^6⌉₊)^2

/-- Both signs in a reduced residue pair occur in the prescribed shell.
Their relative imbalance tends uniformly to zero, with an explicit log saving. -/
theorem eventually_shell_class_balance :
    ∃ B : ℝ, 0<B ∧ ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], GRH N →
      ∀ a : ZMod N, IsUnit a →
        let w := Real.sqrt (samplingShell N)/(8*(N.totient:ℝ))
        w ≤ shellMass N (samplingShell N) a ∧
          |shellMass N (samplingShell N) a-shellMass N (samplingShell N) (-a)| ≤
            (B/Real.log N)*w := by
  obtain ⟨C,hC,ht⟩ := shell_prime_twist_bound
  refine ⟨16*C*5^5,by positivity,?_⟩
  obtain ⟨R₀,hmain⟩ := eventually_atTop.mp eventually_prime_shell_mass
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hsmall : ∀ᶠ x : ℝ in atTop, x^6*Real.exp (-x)≤1/2 := by
    exact (show Tendsto (fun x : ℝ => x^6*Real.exp (-x)) atTop (𝓝 0) by
      simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (6:ℕ) 1 zero_lt_one).eventually_le_const (by norm_num)
  filter_upwards [eventually_ge_atTop (max R₀ 70),hlog.eventually_ge_atTop 1,
    hlog.eventually_ge_atTop (8*C*5^5),hlog.eventually hsmall] with N hN hL hprice hsm
  intro inst hg a ha
  let L := Real.log N
  let Y := ⌈L^6⌉₊
  let R := samplingShell N
  have hn : 70≤N := le_trans (le_max_right ..) hN
  have hn' : (70:ℝ)≤N := by exact_mod_cast hn
  have hnp : 0<(N:ℝ) := by linarith
  change 1≤L at hL
  change 8*C*5^5≤L at hprice
  change L^6*Real.exp (-L)≤1/2 at hsm
  rw [Real.exp_neg,Real.exp_log hnp] at hsm
  have hL6 : L^6 ≤ (N:ℝ)/2 := by
    rw [←div_eq_mul_inv] at hsm
    linarith only [(div_le_iff₀ hnp).mp hsm]
  have hYle : (Y:ℝ)≤N := (Nat.ceil_lt_add_one (by positivity : 0≤L^6)).le.trans (by linarith)
  have hY1 : 1≤Y := by
    exact_mod_cast (one_le_pow₀ hL (n:=6)).trans (Nat.le_ceil _)
  have hNR : N≤R := by
    change N≤(N*Y)^2
    exact (Nat.le_mul_of_pos_right N (by omega)).trans (Nat.le_self_pow (by decide) _)
  have hpR : 0<R := by omega
  have hroot : Real.sqrt R=(N:ℝ)*Y := by
    change Real.sqrt (((N*Y)^2 : ℕ):ℝ)=_
    rw [Nat.cast_pow,Nat.cast_mul,Real.sqrt_sq (by positivity)]
  have hR4 : (R:ℝ)≤(N:ℝ)^4 := by
    change (((N*Y)^2:ℕ):ℝ)≤_
    push_cast
    calc
      ((N:ℝ)*Y)^2 ≤ ((N:ℝ)*N)^2 := by gcongr
      _ = _ := by ring
  have hexp : Real.exp (5*L)=(N:ℝ)^5 := by rw [show 5*L=(5:ℕ)*L by norm_num,Real.exp_nat_mul,Real.exp_log hnp]
  have hN5 : 6*(R:ℝ)+1≤(N:ℝ)^5 := by
    have h4 : 1≤(N:ℝ)^4 := one_le_pow₀ (by linarith) 
    nlinarith only [hR4,h4,mul_le_mul_of_nonneg_right (show 7≤(N:ℝ) by linarith) (pow_nonneg hnp.le 4)]
  have hq5 : 68*(N:ℝ)≤(N:ℝ)^5 := by
    have h4 : 68≤(N:ℝ)^4 := (by norm_num : (68:ℝ)≤70^4).trans (pow_le_pow_left₀ (by norm_num) hn' 4)
    nlinarith only [mul_le_mul_of_nonneg_right h4 hnp.le]
  have hχ (χ : Character N) (h : χ≠1) : ‖twist χ (shellPrimes R)‖≤C*(5*L)^5 :=
    ht (by omega) hg hpR χ h (5*L) (by linarith) (by push_cast; rw [hexp]; linarith only [hN5]) (hexp ▸ hq5)
  have hdisc := class_shell_discrepancy hNR a ha (by positivity : 0≤C*(5*L)^5) hχ
  have hm := hmain R ((le_trans (le_max_left ..) hN).trans hNR)
  have hp : 0<(N.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0<N)
  have hphi : (N.totient:ℝ)≤N := by exact_mod_cast Nat.totient_le N
  have hY : L^6≤(Y:ℝ) := Nat.le_ceil _
  have hprice' : 8*(C*(5*L)^5)≤(Y:ℝ) := by
    nlinarith only [hY,mul_le_mul_of_nonneg_right hprice (pow_nonneg (by linarith : 0≤L) 5)]
  have hcost : (N.totient:ℝ)*(C*(5*L)^5)≤Real.sqrt R/8 := by
    rw [hroot]
    nlinarith only [mul_le_mul_of_nonneg_left hprice' hp.le,mul_le_mul_of_nonneg_right hphi (Nat.cast_nonneg Y : (0:ℝ)≤Y)]
  constructor
  · apply (div_le_iff₀ (by positivity : 0<8*(N.totient:ℝ))).mpr
    change Real.sqrt R ≤ _
    linarith only [hm,(abs_le.mp hdisc).1,hcost]
  · have hneg := class_shell_discrepancy hNR (-a) ha.neg (by positivity : 0≤C*(5*L)^5) hχ
    have hd : |shellMass N R a-shellMass N R (-a)|≤2*(C*(5*L)^5) := by
      apply abs_le.mpr
      obtain ⟨a₁,a₂⟩ := abs_le.mp hdisc
      obtain ⟨b₁,b₂⟩ := abs_le.mp hneg
      constructor <;> apply (mul_le_mul_iff_right₀ hp).mp <;> linarith only [a₁,a₂,b₁,b₂]
    apply hd.trans
    change 2*(C*(5*L)^5) ≤ (16*C*5^5/L)*(Real.sqrt R/(8*(N.totient:ℝ)))
    have hLp : 0<L := by linarith only [hL]
    rw [hroot]
    field_simp
    have hprod := mul_le_mul hphi hY (pow_nonneg hLp.le 6) hnp.le
    linarith only [hprod]

theorem eventually_shell_class_floor :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], GRH N →
      ∀ a : ZMod N, IsUnit a →
        Real.sqrt (samplingShell N)/(8*(N.totient:ℝ)) ≤ shellMass N (samplingShell N) a := by
  obtain ⟨_,_,h⟩ := eventually_shell_class_balance
  filter_upwards [h] with N hN
  intro inst hg a ha
  exact (hN hg a ha).1

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_shell_class_floor
#print axioms LiLiuRemoteSelberg.eventually_shell_class_balance
