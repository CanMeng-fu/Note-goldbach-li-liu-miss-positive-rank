import RemoteShortDetBand

noncomputable section
open Finset
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)

namespace LiLiuRemoteSelberg

def shortRectangleRow (N T : ℕ) (D H : ℝ) (i : ℕ×ℕ) :=
  if (min i.1 i.2)^2≤N*T then (localBandRow N D H 1 (N*T) i).filter
    (fun j => |Real.log j.2-Real.log i.2|<H) else ∅

private theorem swap_edge {N : ℕ} {D : ℝ} {i : ℕ×ℕ} (hi : i∈offHeightEdges N D) :
    i.swap∈offHeightEdges N D := by
  obtain ⟨hS,hne,hs⟩ := mem_filter.mp hi
  obtain ⟨hp,hq⟩ := mem_product.mp hS
  refine mem_filter.mpr ⟨mem_product.mpr ⟨hq,hp⟩,Ne.symm hne,?_⟩
  have h : (i.1:ZMod N)=-(i.2:ZMod N) ↔ (i.2:ZMod N)=-(i.1:ZMod N) := by
    constructor <;> intro he <;> rw [he,neg_neg]
  change residueSign N i.2 i.1≠0
  simpa only [residueSign,Nat.mul_comm i.1 i.2,(eq_comm : (i.1:ZMod N)=i.2 ↔ (i.2:ZMod N)=i.1),h] using hs

theorem short_rectangle_row_card {N T : ℕ} {D H : ℝ} {i : ℕ×ℕ} (hN : 0<N)
    (hi : i∈offHeightEdges N D) (hH : H≤Real.log (3/2)) :
    (shortRectangleRow N T D H i).card≤5*(10*T+1) := by
  unfold shortRectangleRow
  split_ifs with hh
  · let R := (localBandRow N D H 1 (N*T) i).filter (fun j => |Real.log j.2-Real.log i.2|<H)
    by_cases hp : i.1 ≤ i.2
    · exact (card_le_card (filter_subset ..)).trans (short_det_band_card hN hi hH (by simpa [min_eq_left hp] using hh))
    have hq := le_of_not_ge hp
    have sub : R.image Prod.swap ⊆ localBandRow N D H 1 (N*T) i.swap := by
      intro j hj
      obtain ⟨e,he,rfl⟩ := mem_image.mp hj
      obtain ⟨ha,hnear⟩ := mem_filter.mp he
      obtain ⟨he,_,hband⟩ := mem_filter.mp ha
      refine mem_filter.mpr ⟨swap_edge he,hnear,Subsingleton.elim ..,?_,?_,?_⟩
      · have hneg : slopeDet i.swap e.swap = -slopeDet i e := by dsimp [slopeDet]; ring
        rw [hneg,abs_neg]
        exact hband.2.1
      · simpa only [Prod.fst_swap,Prod.snd_swap,mul_comm] using hband.2.2.2
      · simpa only [Prod.fst_swap,Prod.snd_swap,mul_comm] using hband.2.2.1
    change R.card≤_
    rw [←card_image_of_injective R (Prod.swap_injective)]
    exact (card_le_card sub).trans (short_det_band_card hN (swap_edge hi) hH (by simpa [min_eq_right hq] using hh))
  · simp

theorem short_rectangle_mass {N T : ℕ} [NeZero N] {D H σ : ℝ} (he : Even N) (hN : 4≤N)
    (hM : N≤⌊Real.exp (D*Real.log N)⌋₊) (hX : 1<Real.exp (D*Real.log N))
    (hH : H≤Real.log (3/2)) (hσ : 0≤σ) (w : ℕ→ℕ→ℝ) (hw : ∀ p q,|w p q|≤1) :
    let M := ⌊Real.exp (D*Real.log N)⌋₊
    let b := entryEdgeCoeff N D σ 0 0 w
    (∑ i∈offHeightEdges N D,∑ j∈shortRectangleRow N T D H i,‖b i‖*‖b j‖) ≤
      240*(10*(T:ℝ)+1)*(Real.log M)^4*(1+Real.log M)^2/(N:ℝ) := by
  intro M b
  let S := offHeightEdges N D
  let C := 4*(Real.log M)^4
  have hC : 0≤C := by dsimp [C]; positivity
  have row (i : ℕ×ℕ) (hi : i∈S) : (∑ j∈shortRectangleRow N T D H i,‖b i‖*‖b j‖) ≤
      (5*(10*(T:ℝ)+1))*C*orderedReciprocal N i.1 i.2 := by
    let R := shortRectangleRow N T D H i
    obtain ⟨hp,_,hq,_,hne,hcop,hres⟩ := off_edge_geometry hi
    have per (j : ℕ×ℕ) (hj : j∈R) : ‖b i‖*‖b j‖≤C*orderedReciprocal N i.1 i.2 := by
      have hj₀ : j∈localBandRow N D H 1 (N*T) i := by
        dsimp only [R,shortRectangleRow] at hj
        split_ifs at hj
        · exact (mem_filter.mp hj).1
        · exact False.elim (notMem_empty j hj)
      obtain ⟨hj',hnear,hband⟩ := mem_filter.mp hj₀
      have hlow := (log_box_range hp (off_edge_geometry hj').1 (hnear.trans_le hH)).1
      have hpr : 0<(i.1:ℝ) := Nat.cast_pos.mpr hp
      have hjr : 0<(j.1:ℝ) := Nat.cast_pos.mpr (off_edge_geometry hj').1
      have hrec : 1/(j.1:ℝ)≤2/(i.1:ℝ) := (div_le_div_iff₀ hjr hpr).mpr (by linarith only [hlow,hpr])
      apply (entry_pair_bound hX hσ w hw hi hj' hband.2.2.1).trans
      rw [orderedReciprocal,ite_eq_left ⟨hp,hq,hne,hres⟩]
      change 2*(Real.log M)^4*(1/(i.2:ℝ)*(1/(j.1:ℝ))) ≤ C*(1/((i.1:ℝ)*i.2))
      calc
        _ ≤ 2*(Real.log M)^4*(1/(i.2:ℝ)*(2/(i.1:ℝ))) := by gcongr
        _ = _ := by dsimp only [C]; ring
    have hc : (R.card:ℝ)≤5*(10*(T:ℝ)+1) := by exact_mod_cast short_rectangle_row_card (T:=T) (by omega : 0<N) hi hH
    apply (sum_le_sum per).trans
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hc (mul_nonneg hC (orderedReciprocal_nonneg ..))).trans_eq (by ring)
  have sub : S⊆range (M+1) ×ˢ range (M+1) := by
    intro i hi
    have h := off_edge_geometry hi
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le h.2.1),mem_range.mpr (Nat.lt_succ_of_le h.2.2.2.1)⟩
  have total := sum_le_sum_of_subset_of_nonneg (f:=fun i : ℕ×ℕ => orderedReciprocal N i.1 i.2)
    sub (fun _ _ _ => orderedReciprocal_nonneg ..)
  rw [sum_product] at total
  apply (sum_le_sum row).trans
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left (total.trans (ordered_reciprocal_mass_le he hN hM))
    (mul_nonneg (by positivity) hC)).trans_eq (by dsimp only [C]; ring)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.short_rectangle_row_card
#print axioms LiLiuRemoteSelberg.short_rectangle_mass
