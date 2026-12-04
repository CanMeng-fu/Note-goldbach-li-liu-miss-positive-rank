import RemoteSelbergGridEntries
import RemoteTailBandIntegral

noncomputable section
open Filter Finset Complex ConditionalGoldbach
open scoped Topology ComplexConjugate

namespace LiLiuRemoteSelberg

/-- Unnormalized entry errors tend uniformly to zero on any fixed positive
polynomial band, for the whole growing frozen frequency grid. -/
theorem eventually_tail_grid_entries {a c ε : ℝ} (ha : 0<a) (hc : 0<c) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      ∀ r : ℕ, (r:ℝ)≤2*L^2 → ∀ i j : Fin r,
        ‖primeBand N (Real.exp (a*L)) (Real.exp (2*a*L))
          (gridPoint c L i+conj (gridPoint c L j)) -
            (L:ℂ)^2*tailBandIntegral a c i j‖ ≤ ε := by
  obtain ⟨C,hC,d,hd,hPNT⟩ := primeBand_error
  let K := 2*c+8*Real.pi*c
  have ht := (bandEnvelope_tendsto_zero (one_div_pos.mpr ha) hd C K).eventually_lt_const hε
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht,hlog.eventually_ge_atTop (max 1 (1/a)),eventually_ge_atTop (1:ℕ)]
    with N herr hlarge hn
  intro L r hr i j
  change max 1 (1/a)≤L at hlarge
  have hL := (le_max_left ..).trans hlarge
  have hLp := zero_lt_one.trans_le hL
  let A := Real.exp (a*L)
  let B := Real.exp (2*a*L)
  let w := gridPoint c L i+conj (gridPoint c L j)
  have hmin := (div_le_iff₀ ha).mp ((le_max_right ..).trans hlarge)
  have hA : 2≤A := by dsimp [A]; linarith only [hmin,Real.add_one_le_exp (a*L)]
  have hab : A≤B := Real.exp_le_exp.mpr (by linarith only [mul_nonneg ha.le hLp.le])
  have hpair (i : Fin r) : ‖gridPoint c L i‖≤(c+4*Real.pi*c)*L := by
    apply (norm_add_le _ _).trans
    rw [Complex.norm_real,Real.norm_of_nonneg (div_nonneg hc.le hLp.le),norm_mul,
      Complex.norm_real,Real.norm_eq_abs,norm_I,mul_one]
    have h₁ : c/L≤c := (div_le_iff₀ hLp).mpr (le_mul_of_one_le_right hc.le hL)
    nlinarith only [h₁,gridHeight_le hc hLp hr i,le_mul_of_one_le_right hc.le hL]
  have hw : ‖w‖≤K*L := (norm_add_le _ _).trans (by rw [norm_conj]; dsimp [K]; linarith only [hpair i,hpair j])
  have hwr : 0≤w.re := by simp [w,gridPoint,line]; positivity
  have hest := hPNT hn hA hab hwr
  have hInt := bandWeight_integral_exp hLp (2*(c:ℂ)+Complex.I*(gridGap c i j:ℂ)) a (2*a)
  rw [←gridPoint_pair,show L*a=a*L by ring,show L*(2*a)=2*a*L by ring] at hInt
  change (∫ t in A..B, bandWeight w t)=(L:ℂ)^2*tailBandIntegral a c i j at hInt
  rw [hInt] at hest
  apply hest.trans
  apply le_trans _ herr.le
  dsimp only [bandEnvelope]
  rw [show Real.log N/(1/a)=a*L by simp [L,div_eq_mul_inv,mul_comm],
    show 2*Real.log N/(1/a)=2*a*L by simp only [L,one_div,div_inv_eq_mul]; ring]
  change _ ≤ (Real.log B/A)*L+C*Real.exp (-d*Real.sqrt (Real.log A))*
      (2*Real.log B+(1+(1+K*L)*Real.log B)*Real.log (B/A))
  have hB : 0≤Real.log B := Real.log_nonneg (by linarith)
  have hBA : 0≤Real.log (B/A) := Real.log_nonneg ((one_le_div (by linarith)).mpr hab)
  gcongr

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_tail_grid_entries
