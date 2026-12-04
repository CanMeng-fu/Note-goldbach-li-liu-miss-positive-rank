import RemoteRectangleBandScale

noncomputable section
open Finset Complex Filter
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

def localEdgeTerm (N : ℕ) (D σ v H : ℝ) (w : ℕ→ℕ→ℝ) (i j : ℕ×ℕ) :=
  let b (e : ℕ×ℕ) := entryEdgeCoeff N D σ 0 0 w e*Complex.exp (I*((offHeightFreq e*v:ℝ):ℂ))
  (b i*conj (b j)).re*endpointTaper H (Real.log i.2-Real.log j.2)*endpointTaper H (Real.log i.1-Real.log j.1)

def localEdgeRemainder (N T : ℕ) (D σ v H : ℝ) (w : ℕ→ℕ→ℝ) :=
  let S := offHeightEdges N D
  ∑ i∈S,∑ j∈S,if j∈localBandRow N D H 1 T i ∨ j∈localBandRow N D H N T i then 0
    else localEdgeTerm N D σ v H w i j

/-- Every nonzero term left after deleting the local bands has a genuinely
large determinant, with the stronger bound for matching residue orientation. -/
theorem surviving_rectangle_det {N T : ℕ} {D σ v H : ℝ} {w : ℕ→ℕ→ℝ} {i j : ℕ×ℕ}
    (hi : i∈offHeightEdges N D) (hj : j∈offHeightEdges N D) (hH : 0<H) (hwidth : 2*H≤Real.log 2)
    (ht : localEdgeTerm N D σ v H w i j≠0)
    (hr : ¬(j∈localBandRow N D H 1 T i ∨ j∈localBandRow N D H N T i)) :
    (T:ℤ)<abs (slopeDet i j) ∧ (((i.2:ZMod N)*j.1=(j.2:ZMod N)*i.1) → (T:ℤ)*N<abs (slopeDet i j)) := by
  have near₁ : |Real.log i.1-Real.log j.1|<H := by
    by_contra! h
    exact ht (by simp [localEdgeTerm,endpointTaper_off hH h])
  have near₂ : |Real.log i.2-Real.log j.2|<H := by
    by_contra! h
    exact ht (by simp [localEdgeTerm,endpointTaper_off hH h])
  have hnear : |offHeightFreq i-offHeightFreq j|<Real.log 2 := by
    dsimp only [offHeightFreq]
    obtain ⟨ha,hb⟩ := abs_lt.mp near₁
    obtain ⟨hc,hd⟩ := abs_lt.mp near₂
    exact abs_lt.mpr ⟨by linarith only [hb,hc,hwidth],by linarith only [ha,hd,hwidth]⟩
  rw [abs_sub_comm] at near₁
  apply retained_edge_support le_rfl (off_edge_geometry hi) (off_edge_geometry hj) hnear
  · exact fun h => hr (Or.inl (mem_filter.mpr ⟨hj,near₁,h⟩))
  · exact fun h => hr (Or.inr (mem_filter.mpr ⟨hj,near₁,h⟩))

theorem local_term_bound (N : ℕ) (D σ v : ℝ) {H : ℝ} (hH : 0≤H) (w : ℕ→ℕ→ℝ) (i j : ℕ×ℕ) :
    |localEdgeTerm N D σ v H w i j| ≤ ‖entryEdgeCoeff N D σ 0 0 w i‖*‖entryEdgeCoeff N D σ 0 0 w j‖ := by
  have t (u : ℝ) : |endpointTaper H u|≤1 := by
    rw [endpointTaper,abs_of_nonneg (le_max_right ..)]
    exact max_le (by linarith only [div_nonneg (abs_nonneg u) hH]) zero_le_one
  have unit (u : ℝ) : ‖Complex.exp (I*(u:ℂ))‖=1 := by simp [Complex.norm_exp]
  unfold localEdgeTerm
  rw [abs_mul,abs_mul]
  apply (mul_le_of_le_one_right (by positivity) (t _)).trans
  apply (mul_le_of_le_one_right (abs_nonneg _) (t _)).trans
  exact (Complex.abs_re_le_norm _).trans_eq (by simp only [norm_mul,norm_conj,unit,mul_one])

/-- Discarding both small-determinant bands changes the true localized energy
by at most a constant times L, at every common height. -/
theorem eventually_rectangle_remainder {D : ℝ} (hD : 1≤D) :
    ∀ᶠ N : ℕ in atTop, Even N → let L := Real.log N
      let T := ⌊(N:ℝ)/L^5⌋₊
      ∀ H : ℝ, 0≤H → H≤Real.log (3/2) → ∀ σ : ℝ, 0≤σ → ∀ v : ℝ,
      ∀ w : ℕ→ℕ→ℝ, (∀ p q,|w p q|≤1) →
        |localEdgeEnergy N D σ v H w-localEdgeRemainder N T D σ v H w| ≤ 288*D^4*(1+D)^2*L := by
  filter_upwards [eventually_local_band_scale hD,eventually_ge_atTop (1:ℕ)] with N h hn
  intro he L T H hH hH' σ hσ v w hw
  let S := offHeightEdges N D
  let b := entryEdgeCoeff N D σ 0 0 w
  let a := localEdgeTerm N D σ v H w
  let R := localBandRow N D H
  let Q (g : ℕ) (i j : ℕ×ℕ) := if j∈R g T i then ‖b i‖*‖b j‖ else 0
  let F (i j : ℕ×ℕ) := if j∈R 1 T i ∨ j∈R N T i then 0 else a i j
  have per (i j : ℕ×ℕ) : |a i j-F i j|≤Q 1 i j+Q N i j := by
    have hab := local_term_bound N D σ v hH w i j
    change |a i j|≤‖b i‖*‖b j‖ at hab
    have hn' := mul_nonneg (norm_nonneg (b i)) (norm_nonneg (b j))
    by_cases h₁ : j∈R 1 T i <;> by_cases h₂ : j∈R N T i <;> simp [F,Q,h₁,h₂] <;> linarith only [hab,hn']
  have mass (g : ℕ) (hg : 0<g) : (∑ i∈S,∑ j∈S,Q g i j) ≤ 144*D^4*(1+D)^2*L := by
    have hh := h he H hH' g hg σ hσ w hw
    apply le_trans (le_of_eq ?_) hh
    refine sum_congr rfl fun i hi => ?_
    change (∑ j∈S,if j∈R g T i then _ else 0)=_
    rw [←sum_filter]
    congr 1
    ext j
    exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨(mem_filter.mp h).1,h⟩⟩
  change |(∑ i∈S,∑ j∈S,a i j)-(∑ i∈S,∑ j∈S,F i j)|≤_
  rw [←sum_sub_distrib]
  simp_rw [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (fun i _ => (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun j _ => per i j)))).trans
  simp only [sum_add_distrib]
  exact (add_le_add (mass 1 (by decide)) (mass N hn)).trans_eq (by ring)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_rectangle_remainder
#print axioms LiLiuRemoteSelberg.surviving_rectangle_det
