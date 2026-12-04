import RemoteRectangleDetRow

noncomputable section
open Finset

namespace LiLiuRemoteSelberg

def localBandRow (N : ℕ) (D H : ℝ) (g T : ℕ) (i : ℕ×ℕ) :=
  (offHeightEdges N D).filter fun j => |Real.log j.1-Real.log i.1|<H ∧ parallelEdgeBand g T i j

theorem local_band_card {N T g : ℕ} {D H : ℝ} {i : ℕ×ℕ} (hi : i∈offHeightEdges N D)
    (hH : H≤Real.log (3/2)) (hg : 0<g) : (localBandRow N D H g T i).card≤2*T+1 := by
  let R := localBandRow N D H g T i
  let f (j : ℕ×ℕ) := slopeDet i j/(g:ℤ)
  have hgr : 0<(g:ℤ) := by exact_mod_cast hg
  have row (j : ℕ×ℕ) (hj : j∈R) : f j∈Icc (-(T:ℤ)) T ∧ slopeDet i j=f j*g := by
    obtain ⟨_,_,h⟩ := mem_filter.mp hj
    have hz : ((slopeDet i j:ℤ):ZMod g)=0 := by dsimp only [slopeDet]; push_cast; exact sub_eq_zero.mpr h.1
    obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    have hd : f j=b := by dsimp [f]; rw [hb,Int.mul_ediv_cancel_left _ hgr.ne']
    rcases h with ⟨_,hdet,_⟩
    rw [hb,abs_mul,abs_of_pos hgr,mul_comm (g:ℤ)] at hdet
    exact ⟨mem_Icc.mpr (hd ▸ abs_le.mp ((mul_le_mul_iff_left₀ hgr).mp hdet)),by rw [hd,hb,mul_comm]⟩
  have hinj := rectangle_det_injective hi hH
  have card : R.card≤(Icc (-(T:ℤ)) T).card := by
    apply card_le_card_of_injOn f (fun j hj => (row j hj).1)
    intro j hj k hk h
    have sub (u : ℕ×ℕ) (hu : u∈R) : u∈(offHeightEdges N D).filter (fun j => |Real.log j.1-Real.log i.1|<H) :=
      mem_filter.mpr ⟨(mem_filter.mp hu).1,(mem_filter.mp hu).2.1⟩
    exact hinj (sub j hj) (sub k hk) (by rw [(row j hj).2,(row k hk).2,h])
  rw [Int.card_Icc,show (T:ℤ)+1-(-(T:ℤ))=(↑(2*T+1):ℤ) by push_cast; ring,Int.toNat_natCast] at card
  exact card

theorem local_band_mass {N T g : ℕ} [NeZero N] {D H σ : ℝ} (he : Even N) (hN : 4≤N)
    (hM : N≤⌊Real.exp (D*Real.log N)⌋₊) (hX : 1<Real.exp (D*Real.log N))
    (hH : H≤Real.log (3/2)) (hg : 0<g) (hσ : 0≤σ) (w : ℕ→ℕ→ℝ) (hw : ∀ p q,|w p q|≤1) :
    let M := ⌊Real.exp (D*Real.log N)⌋₊
    let b := entryEdgeCoeff N D σ 0 0 w
    (∑ i∈offHeightEdges N D,∑ j∈localBandRow N D H g T i,‖b i‖*‖b j‖) ≤
      48*(2*(T:ℝ)+1)*(Real.log M)^4*(1+Real.log M)^2/(N:ℝ) := by
  intro M b
  let S := offHeightEdges N D
  let C := 4*(Real.log M)^4
  have hC : 0≤C := by dsimp [C]; positivity
  have hr (i : ℕ×ℕ) (hi : i∈S) : (∑ j∈localBandRow N D H g T i,‖b i‖*‖b j‖) ≤
      (2*(T:ℝ)+1)*C*orderedReciprocal N i.1 i.2 := by
    let R := localBandRow N D H g T i
    obtain ⟨hp,_,hq,_,hne,hcop,hres⟩ := off_edge_geometry hi
    have per (j : ℕ×ℕ) (hj : j∈R) : ‖b i‖*‖b j‖≤C*orderedReciprocal N i.1 i.2 := by
      obtain ⟨hj',hnear,hband⟩ := mem_filter.mp hj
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
    have hc : (R.card:ℝ)≤2*(T:ℝ)+1 := by exact_mod_cast local_band_card (T:=T) hi hH hg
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
  apply (sum_le_sum hr).trans
  rw [←mul_sum]
  exact (mul_le_mul_of_nonneg_left (total.trans (ordered_reciprocal_mass_le he hN hM))
    (mul_nonneg (by positivity) hC)).trans_eq (by dsimp only [C]; ring)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.local_band_card
#print axioms LiLiuRemoteSelberg.local_band_mass
