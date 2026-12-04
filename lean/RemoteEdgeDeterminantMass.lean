import RemoteOrderedResidueMass
import RemoteImbalanceDeterminantMass

noncomputable section
open Finset

namespace LiLiuRemoteSelberg

def invertibleResidueEdge (N M : ℕ) (e : ℕ×ℕ) : Prop :=
  0 < e.1 ∧ e.1 ≤ M ∧ 0 < e.2 ∧ e.2 ≤ M ∧ e.1 ≠ e.2 ∧ e.2.Coprime e.1 ∧
    ((e.1:ZMod N)=e.2 ∨ (e.1:ZMod N)=-(e.2:ZMod N))

/-- For a single prescribed cross-determinant and ordered smaller denominator,
the two residue constraints save a full factor N in the total weighted mass. -/
theorem residue_edge_det_row {N M : ℕ} [NeZero N] (he : Even N) (hN : 4≤N) (hM : N≤M)
    (S : Finset (ℕ×ℕ)) (hS : ∀ e∈S, invertibleResidueEdge N M e) (b : ℤ) :
    (∑ i∈S, ∑ j∈S, if i.1≤j.1 ∧ slopeDet i j=b then (1/(i.2:ℝ))*(1/(j.1:ℝ)) else 0) ≤
      12*(1+Real.log M)^3/(N:ℝ) := by
  classical
  let H := 1+Real.log M
  have hH : 0≤H := by dsimp only [H]; linarith only [Real.log_natCast_nonneg M]
  have hrow (i : ℕ×ℕ) (hi : i∈S) :
      (∑ j∈S, if i.1≤j.1 ∧ slopeDet i j=b then (1/(i.2:ℝ))*(1/(j.1:ℝ)) else 0) ≤
        H*orderedReciprocal N i.1 i.2 := by
    obtain ⟨hp,_,hq,_,hne,hcop,hres⟩ := hS i hi
    let T := S.filter (fun j => i.1≤j.1 ∧ slopeDet i j=b)
    let R := determinantRow i.1 i.2 M M b
    have hsub : T⊆R := by
      intro j hj
      obtain ⟨hj,hord,hd⟩ := mem_filter.mp hj
      obtain ⟨_,h₁,h₂,h₃,_⟩ := hS j hj
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hord,h₁⟩,mem_Icc.mpr ⟨h₂,h₃⟩⟩,hd⟩
    rw [←sum_filter,←mul_sum]
    have hdom := sum_le_sum_of_subset_of_nonneg (f:=fun j : ℕ×ℕ => 1/(j.1:ℝ)) hsub (fun _ _ _ => by positivity)
    calc
      _ ≤ (1/(i.2:ℝ))*(H/(i.1:ℝ)) := mul_le_mul_of_nonneg_left (hdom.trans (determinant_row_mass_le hp hcop M M b)) (by positivity)
      _ = _ := by rw [orderedReciprocal,ite_eq_left ⟨hp,hq,hne,hres⟩]; ring
  have hS' : S⊆range (M+1) ×ˢ range (M+1) := by
    intro i hi
    have ⟨_,hp,_,hq,_⟩ := hS i hi
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hp),mem_range.mpr (Nat.lt_succ_of_le hq)⟩
  have htot := sum_le_sum_of_subset_of_nonneg (f:=fun i : ℕ×ℕ => orderedReciprocal N i.1 i.2) hS'
    (fun i _ _ => orderedReciprocal_nonneg ..)
  rw [sum_product] at htot
  apply (sum_le_sum hrow).trans
  rw [←mul_sum]
  apply (mul_le_mul_of_nonneg_left (htot.trans (ordered_reciprocal_mass_le he hN hM)) hH).trans_eq
  dsimp only [H]; ring

/-- If the cross-determinant is an integer multiple of g, all determinants
through g*T cost only 2*T+1 rows. The edge congruences still use N. -/
theorem residue_edge_det_mass {N M : ℕ} [NeZero N] (he : Even N) (hN : 4≤N) (hM : N≤M)
    (S : Finset (ℕ×ℕ)) (hS : ∀ e∈S, invertibleResidueEdge N M e)
    {g : ℕ} (hg : 0<g) (T : ℕ) (P : (ℕ×ℕ) → (ℕ×ℕ) → Prop) [DecidableRel P] (w : (ℕ×ℕ) → (ℕ×ℕ) → ℝ)
    {C : ℝ} (hC : 0≤C) (hw : ∀ i j, 0≤w i j) (hs : ∀ i j,w i j=w j i)
    (hP : ∀ i j,P i j → P j i)
    (hdet : ∀ i∈S, ∀ j∈S, P i j → ∃ b : ℤ, abs b≤(T:ℤ) ∧ slopeDet i j=b*g)
    (hb : ∀ i∈S, ∀ j∈S, P i j → w i j≤C*((1/(i.2:ℝ))*(1/(j.1:ℝ)))) :
    (∑ i∈S,∑ j∈S, if P i j then w i j else 0) ≤
      24*(2*(T:ℝ)+1)*C*(1+Real.log M)^3/(N:ℝ) := by
  classical
  let det (i j : ℕ×ℕ) := slopeDet i j/(g:ℤ)
  have hn : (g:ℤ)≠0 := by exact_mod_cast hg.ne'
  have hd (i : ℕ×ℕ) (hi : i∈S) (j : ℕ×ℕ) (hj : j∈S) (hp : P i j) :
      det i j∈Icc (-(T:ℤ)) T ∧ slopeDet i j=det i j*g := by
    obtain ⟨b,hb,h⟩ := hdet i hi j hj hp
    have heq : det i j=b := by rw [show det i j=slopeDet i j/(g:ℤ) from rfl,h,Int.mul_ediv_cancel _ hn]
    rw [heq]; exact ⟨mem_Icc.mpr (abs_le.mp hb),h⟩
  have hu := sorted_correlation_le S Prod.fst w det T P hw hs hP (fun i hi j hj h => (hd i hi j hj h).1)
  have hrow (b : ℤ) :
      (∑ i∈S,∑ j∈S, if i.1≤j.1 ∧ det i j=b ∧ P i j then w i j else 0) ≤
        C*(12*(1+Real.log M)^3/(N:ℝ)) := by
    have hx := mul_le_mul_of_nonneg_left (residue_edge_det_row he hN hM S hS (b*g)) hC
    simp only [mul_sum] at hx
    apply le_trans _ hx
    apply sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
    by_cases h : i.1≤j.1 ∧ det i j=b ∧ P i j
    · have h' := (hd i hi j hj h.2.2).2
      rw [h.2.1] at h'
      simpa only [ite_eq_left h,ite_eq_left (And.intro h.1 h')] using hb i hi j hj h.2.2
    · simp only [ite_eq_right h]
      split <;> positivity
  apply hu.trans ((mul_le_mul_of_nonneg_left (sum_le_sum (fun b _ => hrow b)) (by norm_num : 0≤(2:ℝ))).trans_eq ?_)
  have hcard : ((Icc (-(T:ℤ)) T).card:ℝ)=2*(T:ℝ)+1 := by
    rw [Int.card_Icc,show (T:ℤ)+1-(-(T:ℤ))=(↑(2*T+1):ℤ) by push_cast; ring,Int.toNat_natCast]
    push_cast; rfl
  rw [sum_const,nsmul_eq_mul,hcard]
  ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.residue_edge_det_row
#print axioms LiLiuRemoteSelberg.residue_edge_det_mass
