import RemotePrimeCut
import RemoteGammaCut

open Filter MeasureTheory Set Real
open scoped Topology
namespace LiLiuRemoteMoment

private noncomputable def cdfMass (N : ℕ) (a : ℝ) :=
  ∑' n : ℕ, if Real.log n/Real.log N < a then atomMass N n else 0

private lemma cdfMass_mono (N : ℕ) : Monotone (cdfMass N) := by
  intro a b hab
  have hs (c : ℝ) : Summable (fun n : ℕ => if Real.log n/Real.log N < c then atomMass N n else 0) :=
    (atomMass_summable N).of_nonneg_of_le (fun n => by split <;> simp [atomMass_nonneg])
      (fun n => by split <;> simp [atomMass_nonneg])
  exact Summable.tsum_le_tsum (fun n => by
    split_ifs <;> first | positivity | exact atomMass_nonneg N n | linarith) (hs a) (hs b)

private lemma variable_cut {F : ℕ → ℝ → ℝ} {G : ℝ → ℝ} (hF : ∀ n, Monotone (F n))
    (hlim : ∀ a : ℝ, 0 < a → Tendsto (fun n => F n a) atTop (𝓝 (G a)))
    (hG : ContinuousAt G 1) {z : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 1)) :
    Tendsto (fun n => F n (z n)) atTop (𝓝 (G 1)) := by
  apply tendsto_order.mpr
  constructor
  · intro r hr
    have hh := hG.tendsto.eventually_const_lt hr
    obtain ⟨a,ha,hapos,har⟩ : ∃ a : ℝ, a < 1 ∧ 0 < a ∧ r < G a := by
      have hpos : ∀ᶠ a : ℝ in 𝓝[<] 1, 0 < a :=
        (eventually_gt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
      have hleft : ∀ᶠ a : ℝ in 𝓝[<] 1, a < 1 := self_mem_nhdsWithin
      exact (hleft.and (hpos.and (hh.filter_mono nhdsWithin_le_nhds))).exists
    filter_upwards [(hlim a hapos).eventually_const_lt har,hz.eventually_const_lt ha] with n h1 h2
    exact h1.trans_le (hF n h2.le)
  · intro r hr
    have hh := hG.tendsto.eventually_lt_const hr
    have hright : ∀ᶠ a : ℝ in 𝓝[>] 1, 1 < a := self_mem_nhdsWithin
    obtain ⟨a,ha,har⟩ : ∃ a : ℝ, 1 < a ∧ G a < r :=
      (hright.and (hh.filter_mono nhdsWithin_le_nhds)).exists
    filter_upwards [(hlim a (by linarith)).eventually_lt_const har,hz.eventually_lt_const ha] with n h1 h2
    exact (hF n h2.le).trans_lt h1

/-- At the actual half-modulus cutoff the exponentially tilted sample has
limiting mass 1-2/e. Removing the endpoint causes no loss. -/
theorem half_sample_tendsto :
    Tendsto (fun N => ∑' n, if 2*n < N then atomMass N n else 0)
      atTop (𝓝 (1-2*Real.exp (-1))) := by
  let G : ℝ → ℝ := fun a => 1-(a+1)*Real.exp (-a)
  have hlim (a : ℝ) (ha : 0 < a) : Tendsto (fun n => cdfMass n a) atTop (𝓝 (G a)) := by
    simpa only [cdfMass,G,model_cut_value a ha] using prime_cut_limit a ha
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hz : Tendsto (fun N : ℕ => 1-Real.log 2/Real.log N) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_const_nhds.div_atTop (a := Real.log 2) hlog)
  have h := variable_cut cdfMass_mono hlim (by dsimp [G]; fun_prop) hz
  have e : G 1 = 1-2*Real.exp (-1) := by norm_num [G]
  rw [e] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with N hN
  apply tsum_congr
  intro n
  by_cases hn : n=0
  · simp [hn,atomMass,LiLiuRemotePole.shortWeight,ConditionalGoldbach.mangoldt]
  have hlogN : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hpos : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have ht : Real.log n/Real.log N < 1-Real.log 2/Real.log N ↔ 2*n<N := by
    rw [lt_sub_iff_add_lt,← add_div,div_lt_one hlogN,← Real.log_mul hpos.ne' (by norm_num)]
    rw [Real.log_lt_log_iff (by positivity) (by exact_mod_cast (show 0<N by omega))]
    exact_mod_cast (show n*2 < N ↔ 2*n<N by rw [Nat.mul_comm n 2])
  simp only [ht]

end LiLiuRemoteMoment

#print axioms LiLiuRemoteMoment.half_sample_tendsto
