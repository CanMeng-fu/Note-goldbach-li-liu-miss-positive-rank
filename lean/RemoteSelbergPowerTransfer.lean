import RemoteSelbergLongColumns
import RemoteSelbergBulkTransfer

noncomputable section
open Filter Finset ConditionalGoldbach LiLiuRemoteReflection
open scoped Topology

namespace LiLiuRemoteSelberg

/-- One fixed power N^D works at all heights, for any width and any common
subtracted quadratic form. Codimension loss and normalized error can both be
prescribed before choosing the exponent. -/
theorem fixed_power_form_transfer_positive {c K θ η : ℝ} (hc : 0<c) (hK : 0 ≤ K)
    (hθ : 0 < θ) (hη : 0 < η) (Dmin : ℝ := 1) :
    ∃ D : ℝ, Dmin ≤ D ∧ ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → GRH N →
      ∀ (r : ℕ) (t : Fin r → ℝ), (∀ j, |t j| ≤ K*Real.log N) →
      let s (j : Fin r) := line (c/Real.log N) (t j)
      ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
        (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W) : ℝ) ≤ (r:ℝ)*θ ∧
        ∀ F : EuclideanSpace ℂ (Fin r) → ℝ, ∀ z ∈ W,
          |(‖∑ j, z j • oddSample (fun χ : Character N => logDerivative χ (s j))‖^2-F z)-
           (‖∑ j, z j • oddSample (longSample N D (s j))‖^2-F z)| ≤
              η*(Real.log N)^2*‖z‖^2 := by
  obtain ⟨B,hB,hbound⟩ := eventually_trueColumn_norm_le_positive hc hK
  let q := Real.sqrt (θ/2)
  have hq : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hq2 : q^2 = θ/2 := Real.sq_sqrt (by positivity)
  let M := B/q
  have hM : 0 < M := div_pos hB hq
  let δ := min 1 (η/(2*M+1))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ*(2*M+1) ≤ η := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hh : δ*(2*M+δ) ≤ η :=
    (mul_le_mul_of_nonneg_left (by linarith only [hδ1]) hδ.le).trans hδ2
  obtain ⟨D,hD,happrox⟩ := exists_longSample_error_positive hc hK (mul_pos hδ hq) Dmin
  refine ⟨D,hD,?_⟩
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hbound,happrox,ht.eventually_ge_atTop (1:ℝ)] with N hb ha hl
  intro inst he hg r t hts s
  let L := Real.log (N:ℝ)
  have hL : 0 < L := zero_lt_one.trans_le hl
  let G (j : Fin r) := oddSample (fun χ : Character N => logDerivative χ (s j))
  let P (j : Fin r) := oddSample (longSample N D (s j))
  have hg' (j : Fin r) : ‖G j‖ ≤ B*L := hb inst he hg _ (hts j)
  have he' (j : Fin r) : ‖G j-P j‖ ≤ (δ*q)*L := ha inst he hg _ (hts j)
  obtain ⟨W,hd,hW⟩ := bulk_gram_transfer G P (mul_pos hM hL) (mul_pos hδ hL) hg' he'
  refine ⟨W,?_,?_⟩
  · have h₁ : B*L/(M*L) = q := by dsimp [M]; field_simp
    have h₂ : δ*q*L/(δ*L) = q := by field_simp
    simpa only [h₁,h₂,hq2,show θ/2+θ/2 = θ by ring] using hd
  · intro F z hz
    rw [sub_sub_sub_cancel_right]
    apply (hW z hz).trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg ‖z‖)
    calc
      _ = (δ*(2*M+δ))*L^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (sq_nonneg L)

theorem fixed_power_form_transfer {c K θ η : ℝ} (hc : 12 ≤ c) (hK : 0 ≤ K)
    (hθ : 0 < θ) (hη : 0 < η) (Dmin : ℝ := 1) :
    ∃ D : ℝ, Dmin ≤ D ∧ ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → GRH N →
      ∀ (r : ℕ) (t : Fin r → ℝ), (∀ j, |t j| ≤ K*Real.log N) →
      let s (j : Fin r) := line (c/Real.log N) (t j)
      ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
        (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W) : ℝ) ≤ (r:ℝ)*θ ∧
        ∀ F : EuclideanSpace ℂ (Fin r) → ℝ, ∀ z ∈ W,
          |(‖∑ j, z j • oddSample (fun χ : Character N => logDerivative χ (s j))‖^2-F z)-
           (‖∑ j, z j • oddSample (longSample N D (s j))‖^2-F z)| ≤
              η*(Real.log N)^2*‖z‖^2 :=
  fixed_power_form_transfer_positive (by linarith) hK hθ hη Dmin

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.fixed_power_form_transfer_positive
#print axioms LiLiuRemoteSelberg.fixed_power_form_transfer
