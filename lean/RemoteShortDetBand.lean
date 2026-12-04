import RemoteShortAdjustedDet

noncomputable section
open Finset

namespace LiLiuRemoteSelberg

/-- Both signs together cost only O(T) candidates out to determinant NT
as long as the square of the short endpoint does not exceed NT. -/
theorem short_det_band_card {N T : ℕ} {D H : ℝ} {i : ℕ×ℕ} (hN : 0<N)
    (hi : i∈offHeightEdges N D) (hH : H≤Real.log (3/2)) (hsmall : i.1^2≤N*T) :
    (localBandRow N D H 1 (N*T) i).card≤5*(10*T+1) := by
  classical
  let S := offHeightEdges N D
  let R := localBandRow N D H 1 (N*T) i
  let pick (j : ℕ×ℕ) := if h : j∈S then Classical.choose (adjusted_det_divisible hi h) else 0
  let f (j : ℕ×ℕ) := (pick j,adjustedDet (pick j) i j/(N:ℤ))
  have hn : 0<(N:ℤ) := Int.natCast_pos.mpr hN
  have ht (j : ℕ×ℕ) (hj : j∈R) : |pick j|≤2 ∧ (N:ℤ) ∣ adjustedDet (pick j) i j := by
    have hs : j∈S := (mem_filter.mp hj).1
    simpa only [pick,dif_pos hs] using Classical.choose_spec (adjusted_det_divisible hi hs)
  have heq (j : ℕ×ℕ) (hj : j∈R) : adjustedDet (pick j) i j=(f j).2*N :=
    (Int.ediv_mul_cancel (ht j hj).2).symm
  let A : Finset ℤ := Icc (-2) 2
  let B : Finset ℤ := Icc (-(5*(T:ℤ))) (5*(T:ℤ))
  have him (j : ℕ×ℕ) (hj : j∈R) : f j∈A ×ˢ B := by
    obtain ⟨hs,hw,hband⟩ := mem_filter.mp hj
    obtain ⟨_,hu⟩ := log_box_range (off_edge_geometry hi).1 (off_edge_geometry hs).1 (hw.trans_le hH)
    have hx : j.1≤2*i.1 := by exact_mod_cast (show (j.1:ℝ)≤2*i.1 by linarith only [hu,Nat.cast_nonneg (α:=ℝ) i.1])
    have hh : (j.1:ℤ)≤2*i.1 := by exact_mod_cast hx
    have hp : (i.1:ℤ)^2≤N*T := by exact_mod_cast hsmall
    have hd : |slopeDet i j|≤(N:ℤ)*T := by simpa only [Nat.cast_mul,Nat.cast_one,mul_one] using hband.2.1
    have ha : |adjustedDet (pick j) i j|≤5*((N:ℤ)*T) := by
      calc
        _ ≤ |slopeDet i j|+|pick j*(i.1:ℤ)*j.1| := abs_add_le .. 
        _ ≤ (N:ℤ)*T+2*(i.1:ℤ)*(2*i.1) := by
          rw [abs_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg _),abs_of_nonneg (Int.natCast_nonneg _)]
          gcongr
          exact (ht j hj).1
        _ ≤ _ := by linarith only [hp]
    rw [heq j hj,abs_mul,abs_of_pos hn] at ha
    have hdiv := (mul_le_mul_iff_left₀ hn).mp (show |(f j).2| * (N:ℤ)≤(5*(T:ℤ))*N by linarith only [ha])
    exact mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp (ht j hj).1),mem_Icc.mpr (abs_le.mp hdiv)⟩
  have hcard : R.card≤(A ×ˢ B).card := by
    apply card_le_card_of_injOn f him
    intro j hj k hk h
    have h₁ : pick j=pick k := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    have he : adjustedDet (pick j) i j = adjustedDet (pick j) i k := by
      calc
        _ = (f j).2*N := heq j hj
        _ = (f k).2*N := by rw [h₂]
        _ = _ := by rw [←heq k hk,h₁]
    have sub (e : ℕ×ℕ) (he : e∈R) : e∈(offHeightEdges N D).filter (fun j => |Real.log j.1-Real.log i.1|<H) :=
      mem_filter.mpr ⟨(mem_filter.mp he).1,(mem_filter.mp he).2.1⟩
    exact adjusted_det_injective hi hH _ (sub j hj) (sub k hk) he
  have hc : B.card=10*T+1 := by
    dsimp only [B]
    rw [Int.card_Icc,show 5*(T:ℤ)+1- -(5*(T:ℤ))=((10*T+1:ℕ):ℤ) by push_cast; ring,Int.toNat_natCast]
  simpa only [card_product,show A.card=5 by decide,hc] using hcard

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.short_det_band_card
