import RemoteEdgeBoxRemainder

noncomputable section
open Finset
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)

namespace LiLiuRemoteSelberg

def oppositeEdges (N : ℕ) (i j : ℕ×ℕ) : Prop := (i.2:ZMod N)*j.1= -((j.2:ZMod N)*i.1)

private theorem edge_unit {N : ℕ} {D : ℝ} {i : ℕ×ℕ} (hi : i∈offHeightEdges N D) :
    i.1.Coprime N ∧ i.2.Coprime N := by
  apply Nat.coprime_mul_iff_left.mp
  by_contra h
  exact (mem_filter.mp hi).2.2 (ite_eq_right h)

private theorem opposite_det_class {N : ℕ} {i j : ℕ×ℕ} (h : oppositeEdges N i j) :
    ((slopeDet i j:ℤ):ZMod N)=((2*i.2*j.1:ℕ):ZMod N) := by
  dsimp only [slopeDet]
  push_cast
  change (i.2:ZMod N)*j.1= -((j.2:ZMod N)*i.1) at h
  rw [show (j.2:ZMod N)*i.1= -((i.2:ZMod N)*j.1) by rw [h,neg_neg]]
  ring

/-- For opposite signs the determinant is twice a unit modulo N, hence
has gcd exactly two with an even conductor. -/
theorem opposite_edge_gcd {N : ℕ} {D : ℝ} {i j : ℕ×ℕ} (he : Even N)
    (hi : i∈offHeightEdges N D) (hj : j∈offHeightEdges N D) (h : oppositeEdges N i j) :
    Int.gcd (slopeDet i j) (N:ℤ)=2 := by
  let a := 2*i.2*j.1
  have hm : ((slopeDet i j:ℤ):ZMod N) = ((a:ℤ):ZMod N) := by
    simpa only [Int.cast_natCast] using opposite_det_class h
  obtain ⟨l,hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hm
  have hg : Int.gcd (slopeDet i j) (N:ℤ)=Int.gcd (a:ℤ) (N:ℤ) := by
    rw [show (a:ℤ)=slopeDet i j+(N:ℤ)*l by linarith only [hl],Int.gcd_add_mul_left_left]
  rw [hg,Int.gcd_natCast_natCast]
  change Nat.gcd (2*i.2*j.1) N=2
  rw [Nat.Coprime.gcd_mul_right_cancel _ (edge_unit hj).1,Nat.Coprime.gcd_mul_right_cancel _ (edge_unit hi).2]
  exact Nat.gcd_eq_left he.two_dvd

/-- Fix the first actual prime edge and its integer determinant. The first
coordinates of every oppositely oriented second edge occupy a single
residue class modulo p*(N/2). -/
theorem opposite_edge_row_modEq {N : ℕ} {D : ℝ} {i j k : ℕ×ℕ} (hN : 0<N) (he : Even N)
    (hi : i∈offHeightEdges N D) (hj : oppositeEdges N i j) (hk : oppositeEdges N i k)
    (hdet : slopeDet i j=slopeDet i k) : j.1 ≡ k.1 [MOD i.1*(N/2)] := by
  have hg := off_edge_geometry hi
  obtain ⟨hp,hq⟩ := edge_unit hi
  have hdvd : N/2 ∣ N := Nat.div_dvd_of_dvd he.two_dvd
  apply (Nat.modEq_and_modEq_iff_modEq_mul (hp.coprime_dvd_right hdvd)).mp
  constructor
  · apply Nat.ModEq.cancel_left_of_coprime hg.2.2.2.2.2.1.symm
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    have hh := congrArg (fun z : ℤ => (z : ZMod i.1)) hdet
    simp only [slopeDet,Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,mul_zero,sub_zero] at hh
    simpa only [Nat.cast_mul] using hh
  · have hab : (2*i.2)*j.1 ≡ (2*i.2)*k.1 [MOD N] :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mp ((opposite_det_class hj).symm.trans
        ((congrArg (fun z : ℤ => (z:ZMod N)) hdet).trans (opposite_det_class hk)))
    have hs := hab.cancel_left_div_gcd hN
    have hn : N.gcd (2*i.2)=2 := by rw [Nat.gcd_comm,Nat.Coprime.gcd_mul_right_cancel _ hq]; exact Nat.gcd_eq_left he.two_dvd
    simpa only [hn] using hs

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.opposite_edge_gcd
#print axioms LiLiuRemoteSelberg.opposite_edge_row_modEq
