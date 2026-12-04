import RemoteStripBaseline
import ConditionalGoldbach.Proofs.ResidualAnalytic

noncomputable section
open Complex ConditionalGoldbach Filter Set LiLiuRemotePole
open scoped Topology ComplexConjugate

namespace LiLiuRemoteSelberg

/-- Multiplying by the displacement removes the Euler product's diagonal pole. -/
theorem strip_density_product_tendsto (u : ℂ) (hu : 0 < u.re) :
    Tendsto (fun N => stripWidth N u*(singularSeries N:ℂ)*densityEulerProduct N (stripWidth N u))
      evenAtTop (𝓝 1) := by
  have hw : Tendsto (fun N => 1+stripWidth N u) atTop (𝓝 (1:ℂ)) := by
    simpa only [add_zero] using (stripWidth_tendsto u).const_add 1
  have hz : Tendsto (fun N => riemannZeta₁ (1+stripWidth N u)) evenAtTop (𝓝 1) := by
    simpa only [Function.comp_def, riemannZeta₁_one] using
      ((differentiable_riemannZeta₁.continuous.continuousAt (x:=1)).tendsto.comp hw).mono_left
        (show evenAtTop ≤ atTop from inf_le_left)
  have ht := hz.mul (strip_normalized_baseline u hu)
  rw [mul_one] at ht
  apply ht.congr'
  apply eventually_inf_principal.mpr
  filter_upwards [eventually_ge_atTop 2] with N hN he
  have hp := stripWidth_re_pos hN hu
  have hne : stripWidth N u ≠ 0 := by intro he; simp [he] at hp
  rw [densityEulerProduct_eq_zeta_baseline N he (by omega) hp,
    riemannZeta_eq_inv_sub_mul (by simpa using hne), add_sub_cancel_left]
  field_simp

/-- The actual Euler product on the real diagonal is real, positive, and at
least log(N)/(4c) after singular-series normalization. -/
theorem eventually_model_euler_scale {c : ℝ} (hc : 0 < c) :
    ∀ᶠ N : ℕ in atTop, Even N → ∃ b : ℝ, 0 < b ∧
      densityEulerProduct N ((2*(c/Real.log N):ℝ):ℂ) = (b:ℂ) ∧
      Real.log N/(4*c) ≤ singularSeries N*b := by
  let u : ℂ := ((2*c:ℝ):ℂ)
  have hu : 0 < u.re := by change 0 < 2*c; positivity
  have ht := continuous_re.continuousAt.tendsto.comp (strip_density_product_tendsto u hu)
  have hhalf := ht.eventually_const_le (by norm_num : (1/2:ℝ) < (1:ℂ).re)
  have hall := eventually_inf_principal.mp hhalf
  filter_upwards [hall, eventually_ge_atTop (2:ℕ)] with N hhalf hN
  intro he
  let L := Real.log (N:ℝ)
  let x := 2*(c/L)
  let E := densityEulerProduct N (x:ℂ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hx : 0 < x := mul_pos (by norm_num) (div_pos hc hL)
  have hw : stripWidth N u = (x:ℂ) := by simp [u,stripWidth,x,L]; ring
  have hconj : conj E = E := by
    dsimp only [E]
    rw [densityEulerProduct_conj, Complex.conj_ofReal]
  have hreal : E = (E.re:ℂ) := by
    apply Complex.ext
    · simp
    · have hi := congrArg Complex.im hconj
      simp only [Complex.conj_im,Complex.ofReal_im] at hi ⊢
      linarith
  have hh := hhalf he
  change 1/2 ≤ (stripWidth N u * (singularSeries N:ℂ)*densityEulerProduct N (stripWidth N u)).re at hh
  rw [hw] at hh
  change 1/2 ≤ ((x:ℂ)*(singularSeries N:ℂ)*E).re at hh
  rw [hreal, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re] at hh
  have hs : 0 < singularSeries N := singularSeries_pos N
  have hbig : L/(4*c) ≤ singularSeries N*E.re := by
    change 1/2 ≤ 2*(c/L)*singularSeries N*E.re at hh
    field_simp [hL.ne'] at hh
    apply (div_le_iff₀ (by positivity : 0 < 4*c)).mpr
    linarith only [hh]
  have hb : 0 < E.re := by
    have hp := lt_of_lt_of_le (div_pos hL (by positivity : 0 < 4*c)) hbig
    exact (mul_pos_iff_of_pos_left hs).mp hp
  exact ⟨E.re, hb, hreal, hbig⟩

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.strip_density_product_tendsto
#print axioms LiLiuRemoteSelberg.eventually_model_euler_scale
