import RemotePrimeRectangles
import RemoteOrderedResidueMass

noncomputable section
open Finset

namespace LiLiuRemoteSelberg

private theorem det_eq_mod {i j k : ℕ×ℕ} (hc : i.2.Coprime i.1) (h : slopeDet i j=slopeDet i k) :
    j.1 ≡ k.1 [MOD i.1] := by
  apply Nat.ModEq.cancel_left_of_coprime hc.symm
  apply Nat.modEq_iff_dvd.mpr
  refine ⟨(k.2:ℤ)-j.2,?_⟩
  dsimp only [slopeDet] at h
  push_cast
  linear_combination -h

private theorem same_row {i j k : ℕ×ℕ} (hp : 0 < i.1) (hc : i.2.Coprime i.1)
    (h : slopeDet i j = slopeDet i k) (hj : j.1 < k.1+i.1) (hk : k.1 < j.1+i.1) : j=k := by
  have hm := det_eq_mod hc h
  have hx : j.1=k.1 := by
    rcases lt_trichotomy j.1 k.1 with hlt|heq|hgt
    · have hd := Nat.le_of_dvd (by omega : 0 < k.1-j.1) hm.dvd'
      omega
    · exact heq
    · have hd := Nat.le_of_dvd (by omega : 0 < j.1-k.1) hm.symm.dvd'
      omega
  apply Prod.ext hx
  dsimp only [slopeDet] at h
  rw [hx] at h
  exact_mod_cast mul_right_cancel₀ (Nat.cast_ne_zero.mpr hp.ne' : (i.1:ℤ)≠0) (sub_right_inj.mp h)

theorem log_box_range {p u : ℕ} (hp : 0<p) (hu : 0<u) (hh : |Real.log u-Real.log p|<Real.log (3/2)) :
    (2/3:ℝ)*p<(u:ℝ) ∧ (u:ℝ)<(3/2:ℝ)*p := by
  have hpr : 0<(p:ℝ) := Nat.cast_pos.mpr hp
  have hur : 0<(u:ℝ) := Nat.cast_pos.mpr hu
  have hn := abs_lt.mp hh
  have ub (a b : ℕ) (ha : 0<(a:ℝ)) (hb : 0<(b:ℝ)) (h : Real.log a-Real.log b<Real.log (3/2)) :
      (a:ℝ)<(3/2:ℝ)*b := by
    apply (Real.log_lt_log_iff ha (by positivity)).mp
    rw [Real.log_mul (by norm_num : (3/2:ℝ)≠0) hb.ne']
    linarith only [h]
  exact ⟨by linarith only [ub p u hpr hur (by linarith only [hn.1])],ub u p hur hpr hn.2⟩

/-- At either residue orientation, a fixed first edge and determinant specify
at most one second edge throughout the local logarithmic interval. -/
theorem rectangle_det_injective {N : ℕ} {D H : ℝ} {i : ℕ×ℕ} (hi : i∈offHeightEdges N D)
    (hH : H≤Real.log (3/2)) :
    Set.InjOn (slopeDet i) (((offHeightEdges N D).filter (fun j => |Real.log j.1-Real.log i.1|<H)):Set (ℕ×ℕ)) := by
  intro j hj k hk h
  obtain ⟨hj,hj'⟩ := mem_filter.mp hj
  obtain ⟨hk,hk'⟩ := mem_filter.mp hk
  have hg := off_edge_geometry hi
  have h₁ := log_box_range hg.1 (off_edge_geometry hj).1 (hj'.trans_le hH)
  have h₂ := log_box_range hg.1 (off_edge_geometry hk).1 (hk'.trans_le hH)
  have hp : 0 < (i.1:ℝ) := Nat.cast_pos.mpr hg.1
  apply same_row hg.1 hg.2.2.2.2.2.1 h
  · exact_mod_cast (show (j.1:ℝ)<k.1+i.1 by linarith only [h₁.2,h₂.1,hp])
  · exact_mod_cast (show (k.1:ℝ)<j.1+i.1 by linarith only [h₂.2,h₁.1,hp])

/-- A determinant row restricted to the local window loses no harmonic
logarithm when summing over its second endpoint. -/
theorem rectangle_det_row {N M : ℕ} [NeZero N] (he : Even N) (hN : 4≤N) (hM : N≤M)
    (S : Finset (ℕ×ℕ)) (hS : ∀ e∈S,invertibleResidueEdge N M e) (d : ℤ) :
    (∑ i∈S,∑ j∈S,if i.1≤j.1 ∧ j.1<2*i.1 ∧ slopeDet i j=d then (1/(i.2:ℝ))*(1/(j.1:ℝ)) else 0) ≤
      12*(1+Real.log M)^2/(N:ℝ) := by
  classical
  have row (i : ℕ×ℕ) (hi : i∈S) :
      (∑ j∈S,if i.1≤j.1 ∧ j.1<2*i.1 ∧ slopeDet i j=d then (1/(i.2:ℝ))*(1/(j.1:ℝ)) else 0)≤
        orderedReciprocal N i.1 i.2 := by
    obtain ⟨hp,_,hq,_,hne,hcop,hres⟩ := hS i hi
    let T := S.filter fun j => i.1≤j.1 ∧ j.1<2*i.1 ∧ slopeDet i j=d
    rw [←sum_filter]
    change (∑ j∈T,_)≤_
    by_cases hT : T.Nonempty
    · obtain ⟨j,hj⟩ := hT
      obtain ⟨_,h₁,h₂,h₃⟩ := mem_filter.mp hj
      have heq : T={j} := eq_singleton_iff_unique_mem.mpr ⟨hj,fun k hk => by
        obtain ⟨_,a,b,c⟩ := mem_filter.mp hk
        exact same_row hp hcop (c.trans h₃.symm) (by omega) (by omega)⟩
      rw [heq,sum_singleton,orderedReciprocal,ite_eq_left ⟨hp,hq,hne,hres⟩]
      have hh := one_div_le_one_div_of_le (Nat.cast_pos.mpr hp : 0<(i.1:ℝ)) (Nat.cast_le.mpr h₁)
      exact (mul_le_mul_of_nonneg_left hh (by positivity : 0≤1/(i.2:ℝ))).trans_eq (by ring)
    · rw [not_nonempty_iff_eq_empty.mp hT,sum_empty]
      exact orderedReciprocal_nonneg ..
  have sub : S⊆range (M+1) ×ˢ range (M+1) := by
    intro i hi
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hS i hi).2.1),
      mem_range.mpr (Nat.lt_succ_of_le (hS i hi).2.2.2.1)⟩
  have htotal := sum_le_sum_of_subset_of_nonneg (f:=fun i : ℕ×ℕ => orderedReciprocal N i.1 i.2)
    sub (fun _ _ _ => orderedReciprocal_nonneg ..)
  rw [sum_product] at htotal
  exact (sum_le_sum row).trans (htotal.trans (ordered_reciprocal_mass_le he hN hM))

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.rectangle_det_injective
#print axioms LiLiuRemoteSelberg.rectangle_det_row
