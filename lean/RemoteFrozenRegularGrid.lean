import RemoteSelbergGridEntries
import KernelPositiveIndex

noncomputable section
open Complex ConditionalGoldbach Filter LiLiuKernelIndex
open scoped Topology

namespace LiLiuRemoteSelberg

/-- Embed the logarithmically spaced grid in the frozen open strip. -/
def regularEmbedding (r : ℕ) {N : ℕ} {c : ℝ} (hc : 1 < c) (hL : 8*c < Real.log N) :
    Fin r ↪ Point N where
  toFun j := ⟨gridPoint c (Real.log N) j, by
    have hp : 0 < Real.log N := by linarith
    change 1/Real.log N < (gridPoint c (Real.log N) j).re ∧
      (gridPoint c (Real.log N) j).re < 1/8
    simp only [gridPoint,line,add_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,add_zero]
    exact ⟨div_lt_div_of_pos_right hc hp, (div_lt_iff₀ hp).mpr (by linarith)⟩⟩
  inj' := by
    intro i j hij
    have h := congrArg (fun s : Point N => s.val.im) hij
    change (gridPoint c (Real.log N) i).im = (gridPoint c (Real.log N) j).im at h
    simp only [gridPoint,line,add_im,ofReal_im,mul_I_im,ofReal_re,zero_add,gridHeight] at h
    have hp : 0 < Real.log N := by linarith
    have ha : 0 < 2*Real.pi*c := mul_pos (by positivity) (by linarith)
    have eq := (div_left_inj₀ hp.ne').mp h
    apply Fin.ext
    exact_mod_cast (mul_right_inj' ha.ne').mp eq

@[simp] theorem regularEmbedding_val (r : ℕ) {N : ℕ} {c : ℝ}
    (hc : 1 < c) (hL : 8*c < Real.log N) (j : Fin r) :
    (regularEmbedding r hc hL j).val = gridPoint c (Real.log N) j := rfl

theorem eventually_twice_frozen_rank_le :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      let k := max 1 ⌊L^2⌋₊
      ((2*k:ℕ):ℝ) ≤ 2*L^2 := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hlog.eventually_ge_atTop 1] with N hL
  change 1 ≤ Real.log (N:ℝ) at hL
  have hsq : 1 ≤ (Real.log N)^2 := one_le_pow₀ hL
  dsimp only
  push_cast
  exact mul_le_mul_of_nonneg_left (max_le hsq (Nat.floor_le (sq_nonneg _))) (by norm_num)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.regularEmbedding
#print axioms LiLiuRemoteSelberg.eventually_twice_frozen_rank_le
