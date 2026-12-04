import BulkProgressionForm

noncomputable section
open Finset BulkCircle
namespace LiLiuBulkMass

private theorem gram_entry {N x d i j : ℕ} [NeZero N] (hx : x=9*N/10) (hn : 100≤N)
    (small : 20*(d*Nat.dist i j)≤N) :
    let u := fun m : ℕ => ((2*(d*m):ℕ):ZMod N)
    (1/2:ℝ)*(∑ a : ZMod N,bandOdd N x (a+u i)*bandOdd N x (a+u j)) =
      bandCorr N x ((2*(d*Nat.dist i j):ℕ):ZMod N) - rep x N-gainEntry N x d i j := by
  intro u
  let s := 2*(d*Nat.dist i j)
  have hS : 10*s≤N := by dsimp [s]; nlinarith only [small]
  have hzero := band_convolution (N:=N) (m:=N+s) hx hn (by omega)
  have hboth := band_convolution (N:=N) (m:=N-s) hx hn (by omega)
  simp only [Nat.cast_add,Nat.cast_sub (show s≤N by omega),ZMod.natCast_self,zero_add,zero_sub] at hzero hboth
  have ge {l m : ℕ} (h : m≤l) (e : Nat.dist i j = l-m) :
      (1/2:ℝ)*(∑ a : ZMod N,bandOdd N x (a+u l)*bandOdd N x (a+u m)) =
        bandCorr N x (s:ZMod N) - (rep x (N+s)+rep x (N-s))/2 := by
    have delta : u l = (s:ZMod N)+u m := by
      dsimp [u,s]
      rw [e]
      rw [←Nat.cast_add]
      exact congrArg (fun t : ℕ => (t:ZMod N)) (show 2*(d*l)=2*(d*(l-m))+2*(d*m) by
        rw [←Nat.mul_add,←Nat.mul_add,Nat.sub_add_cancel h])
    have shift := Equiv.sum_comp (Equiv.addRight (u m)) (fun a : ZMod N =>
       bandOdd N x (a+(s:ZMod N))*bandOdd N x a)
    change (∑ a : ZMod N,bandOdd N x (a+u m+s)*bandOdd N x (a+u m))=_ at shift
    have hit (a : ZMod N) : a+u m+s=a+u l := by rw [delta]; abel
    simp_rw [hit] at shift
    rw [shift,odd_autocorrelation,hzero,hboth]
    ring
  have value : (1/2:ℝ)*(∑ a : ZMod N,bandOdd N x (a+u i)*bandOdd N x (a+u j)) =
      bandCorr N x (s:ZMod N) - (rep x (N+s)+rep x (N-s))/2 := by
    rcases le_total j i with h|h
    · exact ge h (by unfold Nat.dist; omega)
    · rw [sum_congr rfl (fun a _ => mul_comm (bandOdd N x (a+u i)) (bandOdd N x (a+u j)))]
      exact ge h (by unfold Nat.dist; omega)
  rw [value]
  change _ = bandCorr N x (s:ZMod N) - rep x N - ((rep x (N+s)+rep x (N-s))/2-rep x N)
  ring

/-- In every zero-sum direction the half odd Gram minus the ordinary
translated Gram is exactly the centered two-prime gain form. -/
theorem gainForm_eq_residue_grams {N x d k : ℕ} [NeZero N] (hx : x=9*N/10) (hn : 100≤N)
    (small : 20*(d*k)≤N) (y : Fin (k+1)→ℝ) (hy : ∑ i,y i=0) :
    gainForm N x d y =
      (1/2:ℝ)*(∑ a : ZMod N,(∑ i,y i*bandOdd N x (a+((2*(d*i.val):ℕ):ZMod N)))^2) -
      ∑ i,∑ j,y i*y j*bandCorr N x ((2*(d*Nat.dist i.val j.val):ℕ):ZMod N) := by
  let v := fun (i : Fin (k+1)) (a : ZMod N) => bandOdd N x (a+((2*(d*i.val):ℕ):ZMod N))
  have expand (a : ZMod N) : (∑ i,y i*v i a)^2 = ∑ i,∑ j,y i*y j*(v i a*v j a) := by
    rw [pow_two,sum_mul]
    apply sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have repr : (1/2:ℝ)*(∑ a : ZMod N,(∑ i,y i*v i a)^2) =
      ∑ i,∑ j,y i*y j*((1/2:ℝ)*(∑ a : ZMod N,v i a*v j a)) := by
    simp_rw [expand]
    rw [sum_comm]
    rw [mul_sum]
    apply sum_congr rfl fun i _ => ?_
    rw [sum_comm,mul_sum]
    apply sum_congr rfl fun j _ => ?_
    rw [←mul_sum]
    ring
  have zero : (∑ i,∑ j,y i*y j*rep x N)=0 := by
    simp_rw [mul_right_comm (y _) (y _) (rep x N),←mul_sum,hy,mul_zero,sum_const_zero]
  change gainForm N x d y = (1/2:ℝ)*(∑ a : ZMod N,(∑ i,y i*v i a)^2)-_
  rw [repr]
  let c (i j : Fin (k+1)) := bandCorr N x ((2*(d*Nat.dist i.val j.val):ℕ):ZMod N)
  have entry (i j : Fin (k+1)) : (1/2:ℝ)*(∑ a : ZMod N,v i a*v j a) =
      c i j - rep x N-gainEntry N x d i j := by
    apply gram_entry hx hn
    have hdist : Nat.dist i.val j.val ≤ k := by have l := i.isLt; have r := j.isLt; unfold Nat.dist; omega
    exact (Nat.mul_le_mul_left 20 (Nat.mul_le_mul_left d hdist)).trans small
  simp_rw [entry]
  change -(∑ i,∑ j,y i*y j*gainEntry N x d i j) =
    (∑ i,∑ j,y i*y j*(c i j-rep x N-gainEntry N x d i j)) - ∑ i,∑ j,y i*y j*c i j
  simp_rw [mul_sub,sum_sub_distrib]
  rw [zero]
  ring

end LiLiuBulkMass
#print axioms LiLiuBulkMass.gainForm_eq_residue_grams
