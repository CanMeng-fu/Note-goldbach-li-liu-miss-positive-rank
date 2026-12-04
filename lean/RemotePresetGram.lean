import RemotePresetColumns
import RemoteSelbergBulkTransfer

noncomputable section
open Filter Finset ConditionalGoldbach LiLiuRemoteReflection
open scoped Topology

namespace LiLiuRemoteSelberg

private theorem modelGain_le_one {c : ℝ} (hc : 1≤c) : modelGain c≤1 := by
  have h1 : 1/(4*c)≤1 := (div_le_one (by positivity)).mpr (by linarith)
  have h2 : Real.exp (-2)/(2*c)≤1 := (div_le_one (by positivity)).mpr
    ((Real.exp_le_one_iff.mpr (by norm_num : (-2:ℝ)≤0)).trans (by linarith))
  have h3 : Real.exp (-c)/4≤1 := (div_le_one (by norm_num)).mpr
    ((Real.exp_le_one_iff.mpr (by linarith : -c≤0)).trans (by norm_num))
  have h12 := (mul_le_of_le_one_left (show 0≤Real.exp (-2)/(2*c) by positivity) h1).trans h2
  have hsq : (Real.exp (-c)/4)^2≤1 := by simpa using pow_le_pow_left₀ (by positivity) h3 2
  unfold modelGain
  exact (mul_le_of_le_one_left (sq_nonneg _) h12).trans hsq

/-- Prescribed power cutoffs approximate the actual Gram at the scale required
by the frozen threshold, with arbitrary codimension fraction. -/
theorem eventually_preset_gram {D θ η : ℝ} (hD : 4<D) (hθ : 0<θ) (hη : 0<η) :
    ∀ᶠ c : ℝ in atTop, ∀ K : ℝ, 0≤K →
      ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → GRH N →
      ∀ (r : ℕ) (t : Fin r → ℝ), (∀ j, |t j|≤K*Real.log N) →
        let s (j : Fin r) := line (c/Real.log N) (t j)
        ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
          (Module.finrank ℂ (_ ⧸ W):ℝ) ≤ (r:ℝ)*θ ∧
          ∀ F : EuclideanSpace ℂ (Fin r) → ℝ, ∀ z ∈ W,
            |(‖∑ j,z j • oddSample (fun χ : Character N => logDerivative χ (s j))‖^2-F z)-
             (‖∑ j,z j • oddSample (longSample N D (s j))‖^2-F z)| ≤
              (η*modelGain c)*(Real.log N)^2*‖z‖^2 := by
  let q := Real.sqrt (θ/2)
  have hq : 0<q := Real.sqrt_pos.mpr (by positivity)
  have hq2 : q^2=θ/2 := Real.sq_sqrt (by positivity)
  let M := 3/q
  have hM : 0<M := by dsimp [M]; positivity
  let e := min 1 (η/(2*M+1))
  have he : 0<e := lt_min zero_lt_one (by positivity)
  have heη : e*(2*M+1)≤η := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  filter_upwards [eventually_preset_columns hD (mul_pos he hq),eventually_ge_atTop (1:ℝ)] with c h hc
  intro K hK
  filter_upwards [h K hK,eventually_ge_atTop (2:ℕ)] with N hcol hn
  intro inst hev hg r t ht s
  let L := Real.log N
  let g := modelGain c
  let δ := e*g
  have hl : 0<L := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hgp : 0<g := modelGain_pos (zero_lt_one.trans_le hc)
  have hδ : 0<δ := mul_pos he hgp
  have hδ1 : δ≤1 := (mul_le_of_le_one_left hgp.le (min_le_left ..)).trans (modelGain_le_one hc)
  let G (j : Fin r) := oddSample (fun χ : Character N => logDerivative χ (s j))
  let P (j : Fin r) := oddSample (longSample N D (s j))
  have hG (j : Fin r) : ‖G j‖≤3*L := (hcol inst hev hg (t j) (ht j)).1
  have hE (j : Fin r) : ‖G j-P j‖≤δ*q*L := by
    have hn := (hcol inst hev hg (t j) (ht j)).2
    change ‖G j-P j‖≤ e*q*g*L at hn
    exact hn.trans_eq (by dsimp only [δ]; ring)
  obtain ⟨W,hd,hW⟩ := bulk_gram_transfer G P (mul_pos hM hl) (mul_pos hδ hl) hG hE
  refine ⟨W,?_,?_⟩
  · have h1 : 3*L/(M*L)=q := by dsimp only [M]; field_simp
    have h2 : δ*q*L/(δ*L)=q := by field_simp
    simpa only [h1,h2,hq2,show θ/2+θ/2=θ by ring] using hd
  · intro F z hz
    rw [sub_sub_sub_cancel_right]
    apply (hW z hz).trans
    have hpr : δ*(2*M+δ)≤η*g := calc
      _ ≤ δ*(2*M+1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
      _ = e*(2*M+1)*g := by dsimp only [δ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right heη hgp.le
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (show δ*L*(2*(M*L)+δ*L) = δ*(2*M+δ)*L^2 by ring).le.trans
      (mul_le_mul_of_nonneg_right hpr (sq_nonneg L))

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_preset_gram
