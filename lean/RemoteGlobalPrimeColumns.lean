import RemoteLargePrimeRowScale

noncomputable section
open Filter ConditionalGoldbach LiLiuRemoteReflection
open scoped Topology

namespace LiLiuRemoteSelberg

def heightLog (N : ℕ) (t : ℝ) := Real.log ((N:ℝ)*(|t|+2))

theorem log_le_heightLog {N : ℕ} (hn : 0<N) (t : ℝ) : Real.log N≤heightLog N t := by
  have hn' : 0<(N:ℝ) := Nat.cast_pos.mpr hn
  exact Real.log_le_log hn' (le_mul_of_one_le_right hn'.le (by linarith [abs_nonneg t]))

private theorem wide_column_global {u : ℝ} (hu : 12≤u) :
    ∃ B : ℝ, 0<B ∧ ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → GRH N →
      ∀ t : ℝ, ‖oddSample (fun χ : Character N => logDerivative χ (line (u/Real.log N) t))‖ ≤ B*heightLog N t := by
  obtain ⟨C,hC,herr⟩ := shortSample_error
  refine ⟨2*C+56,by positivity,?_⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (8:ℕ), hl.eventually_ge_atTop u,eulerSize_sublog 1 zero_lt_one] with N hn huL heul
  intro inst he hg t
  let L := Real.log N
  let H := heightLog N t
  let a := perronZeroCoefficient ((N:ℝ)/2) (u/L)
  change u ≤ L at huL
  have hup : 0<u := by linarith
  have hL : 0<L := hup.trans_le huL
  have hσ := div_pos hup hL
  have hσ' := (div_le_one hL).mpr huL
  have hlH : L≤H := log_le_heightLog (by omega) t
  have hH : 1≤H := by linarith only [hlH,hu,huL]
  have h4 : 4/(u/L)≤H := by
    rw [div_div_eq_mul_div,div_le_iff₀ hup]
    linarith only [mul_le_mul_of_nonneg_right hu (zero_le_one.trans hH),hlH,show 0≤H by linarith]
  have hNr : (8:ℝ)≤N := by exact_mod_cast hn
  have ha0 : 0≤a := perronZeroCoefficient_nonneg (by linarith only [hNr]) hσ
  have ha : a≤1/2 := by
    apply (perronZeroCoefficient_half_le hup hn).trans
    have hexp := Real.exp_le_one_iff.mpr (by linarith : -u/3≤0)
    apply (div_le_iff₀ hup).mpr
    linarith
  let G := oddSample (fun χ : Character N => logDerivative χ (line (u/L) t))
  let S := oddSample (shortSample N (line (u/L) t))
  have hS : ‖S‖≤H := (shortSample_norm_le he (by omega) hσ hσ' t).trans h4
  have hE : 16+10*eulerSize N ≤ 26*H := by
    change eulerSize N≤1*L at heul
    linarith
  have hdiff := herr he (by omega) hg hσ hσ' t (by linarith only [ha] : a<1)
  change ‖G-S‖ ≤ (a*(4/(u/L)+C*H)+(16+10*eulerSize N))/(1-a) at hdiff
  have htop : a*(4/(u/L)+C*H)+(16+10*eulerSize N) ≤ (1+C+26)*H := by
    have hp : 0≤4/(u/L)+C*H := by positivity [zero_le_one.trans hH]
    linarith only [mul_le_of_le_one_left hp (by linarith only [ha] : a≤1),h4,hE]
  have hden : (1+C+26)*H ≤ ((2*C+54)*H)*(1-a) := by
    have hh := mul_le_mul_of_nonneg_left (show 1/2≤1-a by linarith) (show 0≤(2*C+54)*H by positivity [zero_le_one.trans hH])
    linarith only [hh]
  have h' := hdiff.trans ((div_le_iff₀ (by linarith only [ha] : 0<1-a)).mpr (htop.trans hden))
  have htri := norm_add_le (G-S) S
  rw [sub_add_cancel] at htri
  change ‖G‖≤(2*C+56)*H
  linarith only [htri,hS,h',hH]

/-- The true large-prime column has only logarithmic growth in the height on
the whole real line. The modulus threshold is uniform in the height. -/
theorem eventually_global_large_column {c D : ℝ} (hc : 0<c) (hD : 1≤D) :
    ∃ B : ℝ, 0<B ∧ ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → GRH N →
      ∀ t : ℝ, ‖oddSample (largePrimeLongSample N D (line (c/Real.log N) t))‖ ≤ B*heightLog N t := by
  let u := max 12 c
  have hu : 12≤u := le_max_left .. 
  have hcu : c≤u := le_max_right ..
  have hup := hc.trans_le hcu
  obtain ⟨B,hB,hwide⟩ := wide_column_global hu
  obtain ⟨C,hC,hcomp⟩ := odd_character_narrow_truncation
  let A := max (6/c) (4/(D*c))*(u/c)
  have hD' := zero_lt_one.trans_le hD
  have hA : 0<A := mul_pos ((by positivity : 0<6/c).trans_le (le_max_left ..)) (div_pos hup hc)
  let J := A*(B+C)+26
  have hJ : 0<J := by dsimp [J]; positivity
  refine ⟨4/c+2*J+2,by positivity,?_⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hwide,hl.eventually_ge_atTop u,eventually_ge_atTop (8:ℕ),eulerSize_sublog 1 zero_lt_one,
    eventually_long_sub_prime_sample hD zero_lt_one,eventually_prime_sub_largePrime_sample hD zero_lt_one]
    with N hwideN huL hn heul hprime hlarge
  intro inst he hg t
  let L := Real.log N
  let H := heightLog N t
  let σ := c/L
  let s := line σ t
  let X := Real.exp (D*L)
  let g := fun χ : Character N => logDerivative χ s
  let v := fun χ : Character N => logDerivative χ (line (u/L) t)
  change u ≤ L at huL
  have hL : 0<L := hup.trans_le huL
  have hL1 : 1≤L := by linarith only [hu,huL]
  have hLH : L≤H := log_le_heightLog (by omega) t
  have hH := hL1.trans hLH
  have hHp := hL.trans_le hLH
  have hσ : 0<σ := div_pos hc hL
  have hNr : (8:ℝ)≤N := by exact_mod_cast hn
  have hE : 16+10*eulerSize N≤26*H := by
    change eulerSize N≤1*L at heul
    linarith
  have hdiff (Y : ℝ) (hY : 2≤Y) (ha : perronZeroCoefficient Y σ ≤ max (6/c) (4/(D*c))) :
      ‖oddSample g-oddSample (fun χ : Character N => -smoothedDirichletPolynomial χ Y (1/2+s))‖ ≤ J*H := by
    let p := fun χ : Character N => -smoothedDirichletPolynomial χ Y (1/2+s)
    have hrat : u/L/σ=u/c := by dsimp [σ]; field_simp
    have hcoef := mul_le_mul_of_nonneg_right ha (div_nonneg hup.le hc.le)
    change perronZeroCoefficient Y σ*(u/c) ≤ A at hcoef
    have hx (χ) (hχ : χ∈oddCharacters N) : ‖g χ-p χ‖≤ A*(‖v χ‖+C*H)+(16+10*eulerSize N) := by
      have h := hcomp (by omega) hg χ hχ hY hσ (div_le_div_of_nonneg_right hcu hL.le)
        ((div_le_one hL).mpr huL) t
      rw [hrat] at h
      have hh : ‖g χ-p χ‖ = ‖-logDerivative χ s-smoothedDirichletPolynomial χ Y (1/2+s)‖ := by
        dsimp [g,p]; rw [sub_neg_eq_add,←norm_neg,neg_add,sub_eq_add_neg]
      rw [hh]
      exact h.trans (by
        change _*(‖v χ‖+C*H)+16+10*eulerSize N ≤ _
        linarith only [mul_le_mul_of_nonneg_right hcoef (show 0≤‖v χ‖+C*H by positivity)])
    have he0 : 0≤eulerSize N := Finset.sum_nonneg fun _ _ =>
      div_nonneg (Real.log_natCast_nonneg _) (Real.sqrt_nonneg _)
    have hh := oddSample_error_of_anchor he (by omega) g p v hA.le (mul_nonneg hC.le hHp.le) (by positivity) hx
    have hv := hwideN inst he hg t
    change ‖oddSample v‖≤B*H at hv
    change _≤J*H
    dsimp only [J]
    linarith only [hh,mul_le_mul_of_nonneg_left hv hA.le,hE]
  have hhalf : perronZeroCoefficient ((N:ℝ)/2) σ ≤ max (6/c) (4/(D*c)) := by
    apply (perronZeroCoefficient_half_le hc hn).trans
    apply le_trans _ (le_max_left ..)
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.mpr (by linarith))) hc.le
  have hshort := hdiff ((N:ℝ)/2) (by linarith only [hNr]) hhalf
  have hcut := hdiff X (by
    have h := one_le_mul_of_one_le_of_one_le hD hL1
    dsimp only [X]; linarith only [h,Real.add_one_le_exp (D*L)]) ((fixed_coefficient_le hc hD hL1).trans (le_max_right ..))
  let S := oddSample (shortSample N s)
  let G := oddSample g
  let P := oddSample (longSample N D s)
  change ‖G-S‖≤J*H at hshort
  change ‖G-P‖≤J*H at hcut
  have hS := shortSample_norm_le he (by omega) hσ ((div_le_one hL).mpr (hcu.trans huL)) t
  change ‖S‖≤4/(c/L) at hS
  rw [show 4/(c/L)=4/c*L by field_simp] at hS
  have h₁ := norm_add_le (G-S) S
  have h₂ := norm_add_le (P-G) G
  rw [sub_add_cancel] at h₁
  rw [sub_add_cancel,norm_sub_rev P G] at h₂
  have hs : 0 ≤ s.re := by simpa [s,line] using hσ.le
  let V := oddSample (primeLongSample N D s)
  let Q := oddSample (largePrimeLongSample N D s)
  have h₃ := norm_add_le (V-P) P
  have h₄ := norm_add_le (Q-V) V
  rw [sub_add_cancel,norm_sub_rev V P] at h₃
  rw [sub_add_cancel,norm_sub_rev Q V] at h₄
  have hp : ‖P-V‖≤1*L := hprime inst he s hs
  have hq : ‖V-Q‖≤1*L := hlarge inst he s hs
  change ‖Q‖≤(4/c+2*J+2)*H
  linarith only [h₁,h₂,h₃,h₄,hp,hq,hshort,hcut,hLH,hS,mul_le_mul_of_nonneg_left hLH (by positivity : 0≤4/c)]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_global_large_column
