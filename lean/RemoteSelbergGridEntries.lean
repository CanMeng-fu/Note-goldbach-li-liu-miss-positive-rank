import RemoteSelbergBandPNT
import RemoteSelbergBandIntegral
import RemoteSelbergBandDecay

noncomputable section
open Complex ConditionalGoldbach Filter
open scoped Topology ComplexConjugate

namespace LiLiuRemoteSelberg

def gridHeight (c L : ℝ) (i : ℕ) := 2*Real.pi*c*i/L

def gridPoint (c L : ℝ) (i : ℕ) := line (c/L) (gridHeight c L i)

def gridGap (c : ℝ) (i j : ℕ) := 2*Real.pi*c*((i:ℝ)-j)

def bandIntegral (c : ℝ) (i j : ℕ) : ℂ :=
  ∫ u in (1/c)..(2/c), (u:ℂ)*Complex.exp (-(2*(c:ℂ)+I*(gridGap c i j:ℂ))*(u:ℂ))

theorem gridHeight_le {c L : ℝ} (hc : 0 < c) (hL : 0 < L) {r : ℕ} (hr : (r:ℝ) ≤ 2*L^2)
    (i : Fin r) : |gridHeight c L i| ≤ (4*Real.pi*c)*L := by
  have hi : (i.val:ℝ) ≤ (r:ℝ) := by exact_mod_cast i.isLt.le
  rw [gridHeight,abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ hL).mpr
  calc
    _ ≤ 2*Real.pi*c*(2*L^2) := mul_le_mul_of_nonneg_left (hi.trans hr) (by positivity)
    _ = _ := by ring

theorem gridPoint_pair (c L : ℝ) (i j : ℕ) :
    gridPoint c L i + conj (gridPoint c L j) =
      (2*(c:ℂ)+I*(gridGap c i j:ℂ))/(L:ℂ) := by
  simp only [gridPoint,gridHeight,gridGap,line,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring

theorem band_geometry {N : ℕ} {c : ℝ} (hc : 12 ≤ c) (hL : 2*c ≤ Real.log N) :
    2 ≤ Real.exp (Real.log N/c) ∧
    Real.exp (2*Real.log N/c) ≤ Real.sqrt ((N:ℝ)/2) := by
  have hc0 : 0 < c := by linarith
  have hn : 0 < (N:ℝ) := by
    by_contra! hh
    have hz := le_antisymm hh (Nat.cast_nonneg N : (0:ℝ) ≤ N)
    rw [hz,Real.log_zero] at hL
    linarith
  have h₂ : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  constructor
  · rw [← Real.log_le_iff_le_exp (by norm_num : (0:ℝ)<2)]
    apply (le_div_iff₀ hc0).mpr
    linarith only [hL, hc0, mul_le_mul_of_nonneg_right h₂ hc0.le]
  · apply (Real.le_sqrt (Real.exp_pos _).le (by positivity)).mpr
    rw [sq, ← Real.exp_add, ← Real.exp_log (div_pos hn (by norm_num)), Real.exp_le_exp,
      Real.log_div hn.ne' (by norm_num)]
    have h₁ : 2*Real.log N/c ≤ Real.log N/4 := (div_le_iff₀ hc0).mpr (by
      nlinarith only [mul_nonneg (by linarith : 0 ≤ c-8) (Real.log_natCast_nonneg N)])
    linarith only [h₁,hL,hc,h₂]

/-- All entries of the actual coprime prime band are within ε, in absolute
unnormalized units, uniformly for matrices of width up to 2(log N)^2. -/
theorem eventually_grid_entries {c ε : ℝ} (hc : 12 ≤ c) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ r : ℕ, (r:ℝ) ≤ 2*(Real.log N)^2 → ∀ i j : Fin r,
      let L := Real.log N
      ‖primeBand N (Real.exp (L/c)) (Real.exp (2*L/c)) (gridPoint c L i+conj (gridPoint c L j)) -
          (L:ℂ)^2*bandIntegral c i j‖ ≤ ε := by
  obtain ⟨C,hC,d,hd,hp⟩ := primeBand_error
  let K := 2*c+8*Real.pi*c
  have hc0 : 0 < c := by linarith
  have ht := (bandEnvelope_tendsto_zero hc0 hd C K).eventually_lt_const hε
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht,hlog.eventually_ge_atTop (2*c), eventually_ge_atTop (1:ℕ)] with N henv hl hn
  intro r hr i j L
  let A := Real.exp (L/c)
  let B := Real.exp (2*L/c)
  let w := gridPoint c L i+conj (gridPoint c L j)
  have hL : 1 ≤ L := by change 2*c ≤ L at hl; linarith
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hA : 2 ≤ A := (band_geometry hc hl).1
  have hab : A ≤ B := Real.exp_le_exp.mpr (by gcongr; linarith)
  have hpair (i : Fin r) : ‖gridPoint c L i‖ ≤ (c+4*Real.pi*c)*L := by
    apply (norm_add_le _ _).trans
    rw [Complex.norm_real,Real.norm_of_nonneg (div_nonneg hc0.le hLp.le),norm_mul,
      Complex.norm_real,Real.norm_eq_abs,norm_I,mul_one]
    have h₁ : c/L ≤ c := (div_le_iff₀ hLp).mpr (le_mul_of_one_le_right hc0.le hL)
    have h₂ := gridHeight_le hc0 hLp hr i
    nlinarith only [h₁,h₂,le_mul_of_one_le_right hc0.le hL]
  have hw : ‖w‖ ≤ K*L := by
    exact (norm_add_le _ _).trans (by rw [norm_conj]; dsimp [K]; linarith only [hpair i,hpair j])
  have hwr : 0 ≤ w.re := by simp [w,gridPoint,line]; positivity
  have herr := hp (show 0 < N by omega) hA hab hwr
  have hInt := bandWeight_integral_scale hLp hc0 (gridGap c i j)
  rw [← gridPoint_pair] at hInt
  change (∫ t in A..B, bandWeight w t) = (L:ℂ)^2*bandIntegral c i j at hInt
  rw [hInt] at herr
  apply herr.trans
  apply le_trans _ henv.le
  dsimp only [bandEnvelope]
  change _ ≤ (Real.log B/A)*L + C*Real.exp (-d*Real.sqrt (Real.log A))*
    (2*Real.log B+(1+(1+K*L)*Real.log B)*Real.log (B/A))
  have hB : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
  have hBA : 0 ≤ Real.log (B/A) := Real.log_nonneg ((one_le_div (by linarith)).mpr hab)
  gcongr

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.band_geometry
#print axioms LiLiuRemoteSelberg.eventually_grid_entries
