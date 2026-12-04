import RemoteProductSieveCell
import RemoteRectangleDetRow

noncomputable section
open Finset
open Conjectures.Goldbach.ShiftPairSieve.Foundation

namespace LiLiuRemoteSelberg

def rectangleShiftSet (N b B : ℕ) := (Icc 1 (b+B+N)).filter fun j => b≤j*N+N ∧ j*N≤b+B+N

theorem rectangle_shift_count {N : ℕ} (hN : 0<N) (b B : ℕ) :
    ((rectangleShiftSet N b B).card:ℝ) ≤ (B:ℝ)/N+3 := by
  let J := rectangleShiftSet N b B
  by_cases h : J.Nonempty
  · let u := J.min' h
    let v := J.max' h
    have hu := (mem_filter.mp (min'_mem J h)).2.1
    have hv := (mem_filter.mp (max'_mem J h)).2.2
    have sub : J⊆Icc u v := fun j hj => mem_Icc.mpr ⟨min'_le J j hj,le_max' J j hj⟩
    have hc := card_le_card sub
    rw [Nat.card_Icc] at hc
    have huv : u≤v := min'_le J v (max'_mem J h)
    have hlen : J.card+u≤v+1 := by omega
    have hmul := Nat.mul_le_mul_right N hlen
    change b≤u*N+N at hu
    change v*N≤b+B+N at hv
    have hfinal : J.card*N ≤ B+3*N := by
      rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at hmul
      omega
    have hr : (J.card:ℝ)*N≤(B:ℝ)+3*N := by exact_mod_cast hfinal
    calc
      _ ≤ ((B:ℝ)+3*N)/N := (le_div_iff₀ (Nat.cast_pos.mpr hN)).mpr hr
      _ = _ := by field_simp
  · change (J.card:ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
    positivity

private theorem recover_rectangle {N a A b B : ℕ} {i : ℕ×ℕ} (hN : 0<N)
    (hp : i.1∈Ico a (a+A)) (hq : i.2∈Ico b (b+B)) (hshort : a+A≤N)
    (hlt : i.1 < i.2) (hres : (i.1:ZMod N)=i.2 ∨ (i.1:ZMod N)=-(i.2:ZMod N)) :
    ∃ j∈rectangleShiftSet N b B, ∃ d : Bool, shiftPartner (j*N) i.1 d=i.2 := by
  obtain ⟨_,hp'⟩ := mem_Ico.mp hp
  obtain ⟨hlo,hhi⟩ := mem_Ico.mp hq
  have short : i.1<N := lt_of_lt_of_le hp' hshort
  have mem (j : ℕ) (hj : 0<j) (h₁ : b≤j*N+N) (h₂ : j*N≤b+B+N) : j∈rectangleShiftSet N b B := by
    have hw := Nat.le_mul_of_pos_right j hN
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hj,hw.trans h₂⟩,h₁,h₂⟩
  rcases hres with he|he
  · obtain ⟨j,hj⟩ := ((ZMod.natCast_eq_natCast_iff i.1 i.2 N).mp he).dvd'
    rw [Nat.mul_comm] at hj
    have hjp : 0<j := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hj; omega
    exact ⟨j,mem j hjp (by omega) (by omega),true,by simp [shiftPartner]; omega⟩
  · have hz : ((i.1+i.2:ℕ):ZMod N)=0 := by rw [Nat.cast_add,he,neg_add_cancel]
    obtain ⟨j,hj⟩ := (ZMod.natCast_eq_zero_iff ..).mp hz
    rw [Nat.mul_comm] at hj
    have hjp : 0<j := by by_contra! hz'; simp [Nat.eq_zero_of_le_zero hz'] at hj; omega
    exact ⟨j,mem j hjp (by omega) (by omega),false,by simp [shiftPartner]; omega⟩

/-- A congruence rectangle with a shorter endpoint below N costs its length
on the short side times the number of possible shifts on the long side.
Both endpoints are genuine primes. -/
theorem short_rectangle_prime_count :
    ∃ A₀ : ℕ, ∀ {N a A b B : ℕ}, 0<N → Even N → A₀≤A → a+A≤N →
      ∀ (E : Finset (ℕ×ℕ)) (K : ℝ), 0≤K →
      (∀ j∈rectangleShiftSet N b B,CentralSelberg.singular (j*N)≤K) →
      (∀ i∈E, i.1∈Ico a (a+A) ∧ i.2∈Ico b (b+B) ∧ i.1 < i.2 ∧ i.1.Prime ∧ i.2.Prime ∧
        ((i.1:ZMod N)=i.2 ∨ (i.1:ZMod N)=-(i.2:ZMod N))) →
      (E.card:ℝ)≤8228*((B:ℝ)/N+3)*(A:ℝ)*K/(Real.log A)^2 := by
  classical
  obtain ⟨A₀,hs⟩ := LiLiuSignedShiftSieve.signed_prime_pairs
  refine ⟨A₀,?_⟩
  intro N a A b B hN he hA ha E K hK hsing hE
  let J := rectangleShiftSet N b B
  let P (j : ℕ) (d : Bool) := (Ico a (a+A)).filter fun p => p.Prime ∧ (shiftPartner (j*N) p d).Prime
  let V (j : ℕ) (d : Bool) := (P j d).image (fun p => (p,shiftPartner (j*N) p d))
  have sub : E⊆J.biUnion (fun j => univ.biUnion (V j)) := by
    intro i hi
    obtain ⟨hp,hq,hlt,hpn,hqn,hr⟩ := hE i hi
    obtain ⟨j,hj,d,hd⟩ := recover_rectangle hN hp hq ha hlt hr
    refine mem_biUnion.mpr ⟨j,hj,mem_biUnion.mpr ⟨d,mem_univ _,mem_image.mpr ⟨i.1,?_,?_⟩⟩⟩
    · exact mem_filter.mpr ⟨hp,hpn,hd ▸ hqn⟩
    · exact Prod.ext rfl hd
  have card := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum (fun _ _ => card_biUnion_le)))
  have hc : (E.card:ℝ)≤ ∑ j∈J,∑ d : Bool,((V j d).card:ℝ) := by exact_mod_cast card
  let C := 4114*(A:ℝ)*K/(Real.log A)^2
  have per (j : ℕ) (hj : j∈J) (d : Bool) : ((V j d).card:ℝ)≤C := by
    have hcnt := hs A hA (j*N) a (Nat.mul_pos (mem_Icc.mp (mem_filter.mp hj).1).1 hN) (he.two_dvd.mul_left j)
    have h₁ : ((P j d).card:ℝ)≤4114*(A:ℝ)*CentralSelberg.singular (j*N)/(Real.log A)^2 := by
      cases d
      · exact hcnt.2
      · exact hcnt.1
    apply ((Nat.cast_le.mpr card_image_le).trans h₁).trans
    dsimp only [C]; gcongr
    exact hsing j hj
  apply hc.trans ((sum_le_sum (fun j hj => sum_le_sum (fun d _ => per j hj d))).trans ?_)
  simp only [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat]
  have hb := rectangle_shift_count hN b B
  have hpos : 0≤2*C := by dsimp only [C]; positivity
  exact (mul_le_mul_of_nonneg_right hb hpos).trans_eq (by dsimp only [C]; ring)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.rectangle_shift_count
#print axioms LiLiuRemoteSelberg.short_rectangle_prime_count
