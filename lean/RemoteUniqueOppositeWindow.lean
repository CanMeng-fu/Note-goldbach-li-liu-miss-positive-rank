import RemoteOppositeEdgeProgression
import RemoteUnbalancedWindowGeometry

noncomputable section
open Filter Finset

namespace LiLiuRemoteSelberg

private noncomputable instance (N : ℕ) (i j : ℕ×ℕ) : Decidable (oppositeEdges N i j) := Classical.propDecidable _

private theorem window_log_range {N p q : ℕ} {δ ρ h : ℝ} (hn : 1<N) (hL : 1≤Real.log N)
    (hδ : 0<δ) (hρ : 0≤ρ) (hp : 0<p) (hq : 0<q) (hw : largeShiftWindowWeight N δ ρ h p q≠0) :
    2*Real.log N<Real.log p+Real.log q ∧ Real.log p+Real.log q<(2+δ)*Real.log N := by
  have hs : sievedProductWeight N δ ρ p q≠0 := by
    intro hz
    exact hw (by simp [largeShiftWindowWeight,hz])
  obtain ⟨hlo,hhi⟩ := sieved_product_window_support hn hp hq hδ hs
  have hN : 0<(N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hp' : 0<(p:ℝ) := Nat.cast_pos.mpr hp
  have hq' : 0<(q:ℝ) := Nat.cast_pos.mpr hq
  have hN' : (N:ℝ)^2≤((N:ℝ)*(Real.log N)^ρ)^2 :=
    pow_le_pow_left₀ hN.le (le_mul_of_one_le_right hN.le (Real.one_le_rpow hL hρ)) 2
  have h₁ := Real.log_lt_log (sq_pos_of_pos hN) (hN'.trans_lt hlo)
  have h₂ := Real.log_lt_log (mul_pos hp' hq') hhi
  rw [Real.log_pow,Real.log_mul hp'.ne' hq'.ne'] at h₁
  rw [Real.log_mul hp'.ne' hq'.ne',Real.log_exp] at h₂
  exact ⟨by simpa only [Nat.cast_ofNat] using h₁,h₂⟩

private theorem shorter_than_step {N M : ℕ} {δ ρ h γ : ℝ} {i j : ℕ×ℕ} (hn : 1<N)
    (he : Even N) (hL : 1≤Real.log N) (hδ : 0<δ) (hρ : 0≤ρ)
    (hsize : 2*Real.log 2+γ≤(2-δ)*Real.log N) (hi : invertibleResidueEdge N M i)
    (hj : invertibleResidueEdge N M j) (hw : largeShiftWindowWeight N δ ρ h i.1 i.2≠0)
    (hw' : largeShiftWindowWeight N δ ρ h j.1 j.2≠0) (hnear : abs (offHeightFreq i-offHeightFreq j)<γ) :
    j.1 < i.1*(N/2) := by
  have h₁ := (window_log_range hn hL hδ hρ hi.1 hi.2.2.1 hw).1
  have h₂ := (window_log_range hn hL hδ hρ hj.1 hj.2.2.1 hw').2
  have h₃ := (abs_lt.mp hnear).2
  dsimp only [offHeightFreq] at h₃
  have hlog : Real.log j.1 < Real.log i.1+Real.log N-Real.log 2 := by linarith only [h₁,h₂,h₃,hsize]
  have hN : 0<(N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hhalf : ((N/2:ℕ):ℝ)=(N:ℝ)/2 := by
    apply (eq_div_iff (by norm_num : (2:ℝ)≠0)).mpr
    exact_mod_cast Nat.div_mul_cancel he.two_dvd
  have hp' : 0<(i.1:ℝ) := Nat.cast_pos.mpr hi.1
  have hq' : 0<(j.1:ℝ) := Nat.cast_pos.mpr hj.1
  have hprod : 0<(i.1:ℝ)*((N:ℝ)/2) := by positivity
  have ht : (j.1:ℝ)<(i.1:ℝ)*((N:ℝ)/2) := (Real.log_lt_log_iff hq' hprod).mp (by
    rw [Real.log_mul hp'.ne' (by positivity : (N:ℝ)/2≠0),Real.log_div hN.ne' (by norm_num)]
    linarith only [hlog])
  rw [←hhalf] at ht
  exact_mod_cast ht

/-- In the actual large-shift product window, an opposite-sign second edge
is completely determined by its first edge and its signed determinant.
This holds for the whole near-frequency range, including large determinants. -/
theorem eventually_unique_opposite_edge {D δ ρ h γ : ℝ} (hδ : 0<δ) (hδ' : δ<2) (hρ : 0≤ρ) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ i∈offHeightEdges N D, largeShiftWindowWeight N δ ρ h i.1 i.2≠0 →
      let S := (offHeightEdges N D).filter (fun j => oppositeEdges N i j ∧
        abs (offHeightFreq i-offHeightFreq j)<γ ∧ largeShiftWindowWeight N δ ρ h j.1 j.2≠0)
      Set.InjOn (slopeDet i) (S:Set (ℕ×ℕ)) := by
  classical
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (2:ℕ),hl.eventually_ge_atTop 1,
    (hl.const_mul_atTop (sub_pos.mpr hδ')).eventually_ge_atTop (2*Real.log 2+γ)] with N hn hL hsize
  intro he i hi hw S j hj k hk hh
  obtain ⟨hj,hj₁,hj₂,hj₃⟩ := mem_filter.mp hj
  obtain ⟨hk,hk₁,hk₂,hk₃⟩ := mem_filter.mp hk
  have hgi := off_edge_geometry hi
  have h₁ := shorter_than_step hn he hL hδ hρ hsize hgi (off_edge_geometry hj) hw hj₃ hj₂
  have h₂ := shorter_than_step hn he hL hδ hρ hsize hgi (off_edge_geometry hk) hw hk₃ hk₂
  have hx := (opposite_edge_row_modEq (by omega) he hi hj₁ hk₁ hh).eq_of_lt_of_lt h₁ h₂
  apply Prod.ext hx
  change slopeDet i j=slopeDet i k at hh
  dsimp only [slopeDet] at hh
  rw [hx] at hh
  exact_mod_cast mul_right_cancel₀ (Nat.cast_ne_zero.mpr hgi.1.ne' : (i.1:ℤ)≠0) (sub_right_inj.mp hh)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_unique_opposite_edge
