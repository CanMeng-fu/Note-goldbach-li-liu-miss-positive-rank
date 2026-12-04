import RemoteImbalanceSlope

noncomputable section
open Finset

namespace LiLiuRemoteSelberg

def imbalanceFreq (N : ℕ) (e : ℕ × ℕ) : ℝ :=
  Real.log (e.2*N : ℕ) - Real.log e.1

/-- The common conductor cancels when comparing two positive frequencies. -/
theorem imbalanceFreq_eq_iff {N : ℕ} {i j : ℕ × ℕ} (hN : 0 < N)
    (hi₁ : 0 < i.1) (hi₂ : 0 < i.2) (hj₁ : 0 < j.1) (hj₂ : 0 < j.2) :
    imbalanceFreq N i = imbalanceFreq N j ↔ i.2*j.1 = j.2*i.1 := by
  have hl (p j : ℕ) (hp : 0 < p) (hj : 0 < j) :
      imbalanceFreq N (p,j) = Real.log ((j : ℝ)/p) + Real.log N := by
    have hp' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    have hj' : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj.ne'
    simp only [imbalanceFreq, Nat.cast_mul, Real.log_mul hj' (Nat.cast_ne_zero.mpr hN.ne'),
      Real.log_div hj' hp']
    ring
  rcases i with ⟨p,k⟩
  rcases j with ⟨q,l⟩
  have hkpos : (k : ℝ)/p ∈ Set.Ioi (0 : ℝ) := by
    change 0 < (k:ℝ)/(p:ℝ)
    exact div_pos (Nat.cast_pos.mpr hi₂) (Nat.cast_pos.mpr hi₁)
  have hlpos : (l : ℝ)/q ∈ Set.Ioi (0 : ℝ) := by
    change 0 < (l:ℝ)/(q:ℝ)
    exact div_pos (Nat.cast_pos.mpr hj₂) (Nat.cast_pos.mpr hj₁)
  rw [hl p k hi₁ hi₂, hl q l hj₁ hj₂, add_left_inj,
    Real.log_injOn_pos.eq_iff hkpos hlpos,
    div_eq_div_iff (Nat.cast_ne_zero.mpr (show 0 < p from hi₁).ne')
      (Nat.cast_ne_zero.mpr (show 0 < q from hj₁).ne')]
  exact_mod_cast Iff.rfl

/-- Every nonzero coefficient has a distinct frequency among the actual
short-prime and positive-shift indices. -/
theorem imbalanceFreq_active_injective {N A M r : ℕ} {X σ : ℝ} {t : Fin r → ℝ}
    {z : EuclideanSpace ℂ (Fin r)} {W : ℕ → ℕ → ℝ} (hN : 4 ≤ N) :
    Set.InjOn (imbalanceFreq N)
      (↑((shortShiftPrimes N A ×ˢ Icc 1 (M+1)).filter
        (fun e => imbalanceHeightCoeff N X σ t z W e.1 e.2 ≠ 0)) : Set (ℕ × ℕ)) := by
  intro i hi j hj heq
  obtain ⟨hi,hβ⟩ := mem_filter.mp hi
  obtain ⟨hj,hβ'⟩ := mem_filter.mp hj
  obtain ⟨hp,hk⟩ := mem_product.mp hi
  obtain ⟨hq,hl⟩ := mem_product.mp hj
  have hp' : 0 < i.1 := (mem_Icc.mp (mem_filter.mp hp).1).1
  have hq' : 0 < j.1 := (mem_Icc.mp (mem_filter.mp hq).1).1
  have hi₂ := (mem_Icc.mp hk).1
  have hj₂ := (mem_Icc.mp hl).1
  have hcross := (imbalanceFreq_eq_iff (by omega : 0 < N) hp' hi₂ hq' hj₂).mp heq
  obtain ⟨h₁,h₂⟩ := imbalance_slope_injective hN hp hq hi₂ hj₂ hβ hβ' hcross
  exact Prod.ext h₁ h₂

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.imbalanceFreq_eq_iff
#print axioms LiLiuRemoteSelberg.imbalanceFreq_active_injective
