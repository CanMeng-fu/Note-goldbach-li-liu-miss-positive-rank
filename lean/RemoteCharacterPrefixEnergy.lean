import UniformCutoffColumns

noncomputable section
open ConditionalGoldbach MeasureTheory Filter Set Finset
namespace LiLiuUniformCutoff

def characterPrefix (N : ℕ) [NeZero N] (χ : Character N) (n : ℕ) :=
  ∑ j∈Finset.Icc 1 n,BPC.cpsi N χ j

private theorem true_step_mass : ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ) [NeZero N], Real.exp 10<(N:ℝ) →
    20≤Real.log N → GRH N → ∀ χ : Character N, χ≠1 →
    let W (t : ℝ) := ‖BPC.stepF (BPC.cpsi N χ) t‖^2*hardyWeight (alpha N) 4 t
    Integrable W ∧ (∫ t : ℝ,W t)≤C*(Real.log N)^3 := by
  obtain ⟨C,hC,hc⟩ := BPC.line_ms
  obtain ⟨F,hF,hf⟩ := BPC.far_line
  refine ⟨C+F,by positivity,?_⟩
  intro N inst big h20 hg χ hχ W
  have hpos := large_alpha_pos big
  have h4 := (large_parameters big).1
  have hspec (s : ℂ) (hs : s∈strip (alpha N) beta) :
      fourierLaplace (BPC.avec N χ+BPC.bvec N 1 χ) s=(logDerivative χ s+BPC.gramColumn N 1 χ s)/(1+s) := by
    rw [fourierLaplace_add _ _ hs,BPC.avec_spec N big hg χ hχ s hs,BPC.bvec_spec N big 1 χ s hs,add_div]
  have hh := (BPC.ident N big hg 1 le_rfl χ hχ _ hspec).2
  simp only [Nat.cast_one,div_one] at hh
  refine ⟨hh.1,?_⟩
  change (∫ t : ℝ,‖BPC.stepF (BPC.cpsi N χ) t‖^2*hardyWeight (alpha N) 4 t)≤_
  rw [hh.2]
  have hl := hc N h4 hg χ hχ (alpha N) hpos (one_div_le_one_div_of_le (by norm_num) h20)
  have hb := hf N χ
  have hid : C*Real.log N^2/alpha N=C*(Real.log N)^3 := by simp [alpha,div_eq_mul_inv]; ring
  rw [hid] at hl
  have h1 : 1≤(Real.log N)^3 := one_le_pow₀ (by linarith : 1≤Real.log N)
  nlinarith only [hl,hb,mul_le_mul_of_nonneg_left h1 hF]

private def logCell (n : ℕ) := Set.Ioc (-Real.log ((n:ℝ)+1)) (-Real.log (n:ℝ))

private theorem floor_on_cell {n : ℕ} (hn : 0<n) {t : ℝ} (ht : t∈logCell n) :
    ⌊Real.exp (-t)⌋₊=n := by
  have hp : 0<(n:ℝ) := by exact_mod_cast hn
  exact Nat.floor_eq_iff (Real.exp_pos _).le |>.mpr ⟨(Real.log_le_iff_le_exp hp).mp (by linarith [ht.2]),
    (Real.lt_log_iff_exp_lt (by positivity : 0<(n:ℝ)+1)).mp (by linarith [ht.1])⟩

private theorem cell_length {n : ℕ} (hn : 0<n) :
    1/((n:ℝ)+1)≤volume.real (logCell n) := by
  have hp : 0<(n:ℝ) := by exact_mod_cast hn
  have hh := Real.log_le_sub_one_of_pos (div_pos hp (by positivity : 0<(n:ℝ)+1))
  rw [Real.log_div hp.ne' (by positivity)] at hh
  have hlog := Real.log_le_log hp (le_add_of_nonneg_right zero_le_one : (n:ℝ)≤n+1)
  rw [logCell,Real.volume_real_Ioc_of_le (neg_le_neg hlog)]
  have he : (n:ℝ)/(n+1)-1= -(1/(n+1)) := by field_simp; ring
  rw [he] at hh
  linarith

/-- Square sum of actual sqrt-weighted von Mangoldt character prefixes over
any finite shell with upper endpoint Y ≤ N^5. The constant is independent
of the character, modulus, endpoints and number of prefixes. -/
theorem character_prefix_shell_energy : ∃ C : ℝ,0<C ∧ ∀ (N : ℕ) [NeZero N], Real.exp 10<(N:ℝ) →
    20≤Real.log N → GRH N → ∀ χ : Character N, χ≠1 → ∀ (Y : ℕ) (s : Finset ℕ),
      0<Y → Y≤N^5 → (∀ n∈s,0<n ∧ n<Y) →
        ∑ n∈s,‖characterPrefix N χ n‖^2≤C*(Y:ℝ)^3*(Real.log N)^3 := by
  obtain ⟨C,hC,hm⟩ := true_step_mass
  refine ⟨Real.exp 10*C,by positivity,?_⟩
  intro N inst big h20 hg χ hχ Y s hY htop hmem
  let W (t : ℝ) := ‖BPC.stepF (BPC.cpsi N χ) t‖^2*hardyWeight (alpha N) 4 t
  obtain ⟨hi,hglobal⟩ := hm N big h20 hg χ hχ
  have hYr : 0<(Y:ℝ) := by exact_mod_cast hY
  have hN : 0<(N:ℝ) := by exact_mod_cast NeZero.pos N
  have hL : 0<Real.log N := by linarith
  have hα := large_alpha_pos big
  let c := (Y:ℝ)⁻¹^2*Real.exp (-10)
  have hlog : Real.log (Y:ℝ)≤5*Real.log N := by
    have h := Real.log_le_log hYr (show (Y:ℝ)≤(N:ℝ)^5 by exact_mod_cast htop)
    simpa [Real.log_pow] using h
  have onCell (n : ℕ) (hn : n∈s) (t : ℝ) (ht : t∈logCell n) : c*‖characterPrefix N χ n‖^2≤W t := by
    have hnp := (hmem n hn).1
    have hnr : 0<(n:ℝ)+1 := by positivity
    have htY : -Real.log Y≤t := by
      have := Real.log_le_log hnr (show (n:ℝ)+1≤Y by exact_mod_cast (hmem n hn).2)
      linarith [ht.1]
    have ex : (Y:ℝ)⁻¹≤Real.exp t := by simpa [Real.exp_neg,Real.exp_log hYr] using Real.exp_le_exp.mpr htY
    have hwt : Real.exp (-10)≤hardyWeight (alpha N) 4 t := by
      have he : 2*alpha N*(-(5*Real.log N))= -10 := by unfold alpha; field_simp; norm_num
      have hb : -10≤2*alpha N*t := by rw [←he]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      exact (Real.exp_le_exp.mpr hb).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    have hpre := floor_on_cell hnp ht
    dsimp only [W,BPC.stepF,characterPrefix,c]
    rw [hpre,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),mul_pow]
    have hb := mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr hYr.le) ex 2) hwt (Real.exp_pos _).le (sq_nonneg _)
    nlinarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg ‖∑ j∈Finset.Icc 1 n,BPC.cpsi N χ j‖)]
  have single (n : ℕ) (hn : n∈s) :
      (Y:ℝ)⁻¹*c*‖characterPrefix N χ n‖^2≤∫ t in logCell n,W t := by
    have hnp := (hmem n hn).1
    have hlen := cell_length hnp
    have hh : (Y:ℝ)⁻¹≤volume.real (logCell n) := by
      rw [←one_div]
      exact (one_div_le_one_div_of_le (by positivity : 0<(n:ℝ)+1)
        (show (n:ℝ)+1≤(Y:ℝ) by exact_mod_cast (hmem n hn).2)).trans hlen
    have hpoint := setIntegral_mono_on (s:=logCell n) (f:=fun _ : ℝ => c*‖characterPrefix N χ n‖^2)
      (integrableOn_const (hs:=by simp [logCell])) hi.integrableOn measurableSet_Ioc (onCell n hn)
    rw [setIntegral_const,smul_eq_mul] at hpoint
    apply le_trans _ hpoint
    simpa only [logCell,mul_assoc] using mul_le_mul_of_nonneg_right hh (show 0≤c*‖characterPrefix N χ n‖^2 by dsimp [c]; positivity)
  have dis : Set.Pairwise (↑s) (Function.onFun Disjoint logCell) := by
    intro i hi' j hj' hij
    apply Set.disjoint_left.mpr
    intro t ti tj
    exact hij ((floor_on_cell (hmem i hi').1 ti).symm.trans (floor_on_cell (hmem j hj').1 tj))
  change Integrable W at hi
  have hsum := sum_le_sum (s:=s) (fun n hn => single n hn)
  rw [←mul_sum,←integral_biUnion_finset (f:=W) (s:=logCell) s (fun _ _ => measurableSet_Ioc) dis (fun _ _ => hi.integrableOn)] at hsum
  have hall := hsum.trans ((setIntegral_le_integral hi (ae_of_all _ (fun t => mul_nonneg (sq_nonneg _) (by unfold hardyWeight; positivity : 0≤hardyWeight (alpha N) 4 t)))).trans hglobal)
  change (Y:ℝ)⁻¹*c*(∑ n∈s,‖characterPrefix N χ n‖^2)≤C*(Real.log N)^3 at hall
  have hfac : Real.exp 10*(Y:ℝ)^3*((Y:ℝ)⁻¹*c)=1 := by dsimp [c]; rw [Real.exp_neg]; field_simp
  calc
    _ = (Real.exp 10*(Y:ℝ)^3)*(((Y:ℝ)⁻¹*c)*∑ n∈s,‖characterPrefix N χ n‖^2) := by rw [←mul_assoc,hfac,one_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hall (by positivity)).trans_eq (by ring)

end LiLiuUniformCutoff
#print axioms LiLiuUniformCutoff.character_prefix_shell_energy
