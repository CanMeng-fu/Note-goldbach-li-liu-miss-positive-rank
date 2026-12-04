import RemoteShellHybridNorm
import RemoteShiftVariationScale

noncomputable section
open Finset ConditionalGoldbach LiLiuRemoteReflection

namespace LiLiuRemoteSelberg

/-- A prime in the cell indexed by j has at most one hit per residue,
and its original coefficient carries a factor j^(-1/2). -/
theorem sparse_cell_norm_upper {N r : ℕ} [NeZero N] (he : Even N) (hN : 4 ≤ N)
    {X σ B : ℝ} (hX : 1 < X) (hσ : 0 ≤ σ) (hB : 0 ≤ B)
    (t : Fin r → ℝ) (z : EuclideanSpace ℂ (Fin r)) (I S : Finset ℕ)
    (hS : ∀ p∈S,p.Prime ∧ 0 < p/N ∧ p/N∈I ∧ Real.log p ≤ B) :
    shellPrimeNorm (N:=N) S (longResidueCoeff X (fun i => line σ (t i)) z) ≤
      2*(r:ℝ)*‖z‖*B*(∑ j∈I,1/Real.sqrt j) := by
  classical
  let f := longResidueCoeff X (fun i => line σ (t i)) z
  let Z := (r:ℝ)*‖z‖*B
  let C := Z/Real.sqrt N
  let W := ∑ j∈I,1/Real.sqrt j
  have hNp : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hC : 0 ≤ C := div_nonneg hZ (Real.sqrt_nonneg _)
  have hW : 0 ≤ W := sum_nonneg fun _ _ => by positivity
  have entry (p : ℕ) (hp : p∈S) : ‖f p‖ ≤ C*(1/Real.sqrt (p/N:ℕ)) := by
    obtain ⟨hprime,hj,_,hl⟩ := hS p hp
    rw [show f p=smoothPrimeRow X σ t z p from longResidueCoeff_eq_smoothPrimeRow X σ t z hprime]
    refine (smoothPrimeRow_norm_le hX hσ t z hl).trans ?_
    have hs : 0 < Real.sqrt (((p/N)*N:ℕ):ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.mul_pos hj (by omega)))
    calc
      _ ≤ Z/Real.sqrt (((p/N)*N:ℕ):ℝ) :=
        div_le_div_of_nonneg_left hZ hs (Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.div_mul_le_self p N)))
      _ = _ := by rw [Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg _)]; dsimp only [C]; ring
  have row (a : ZMod N) : ‖∑ p∈S, if (p:ZMod N)=a then f p else 0‖ ≤ C*W := by
    let T := S.filter (fun p : ℕ => (p:ZMod N)=a)
    let q := fun p : ℕ => p/N
    have inj : Set.InjOn q (T:Set ℕ) := by
      intro x hx y hy hxy
      have hrem := (ZMod.natCast_eq_natCast_iff' x y N).mp ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
      calc
        x = x%N+N*q x := (Nat.mod_add_div ..).symm
        _ = y%N+N*q y := by rw [hrem,hxy]
        _ = y := Nat.mod_add_div ..
    have sub : T.image q ⊆ I := by
      intro j hj
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
      exact (hS p (mem_filter.mp hp).1).2.2.1
    rw [←sum_filter]
    refine (norm_sum_le ..).trans ((sum_le_sum fun p hp => entry p (mem_filter.mp hp).1).trans ?_)
    change (∑ p∈T, C*(1/Real.sqrt (q p))) ≤ C*W
    rw [←mul_sum,←sum_image (f:=fun j : ℕ => 1/Real.sqrt j) inj]
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)) hC
  have signedRow (x : (ZMod N)ˣ) : ‖signedResidueRow N S f x‖ ≤ 2*C*W := by
    let a : ZMod N := x
    have hx (p : ℕ) : f p*unitResidueSign x p =
        (if (p:ZMod N)=a then f p else 0) - (if (p:ZMod N)= -a then f p else 0) := by
      have hneg : (x:ZMod N)= -(p:ZMod N) ↔ (p:ZMod N)= -a := eq_comm.trans neg_eq_iff_eq_neg
      have hpos : (x:ZMod N)=p ↔ (p:ZMod N)=a := eq_comm
      simp only [unitResidueSign,hneg,hpos,mul_sub,mul_ite,mul_one,mul_zero]
    simp only [signedResidueRow,hx,sum_sub_distrib]
    exact (norm_sub_le ..).trans (by linarith only [row a,row (-a)])
  have hsum := sum_le_sum (s:=univ) fun x _ => pow_le_pow_left₀ (norm_nonneg _) (signedRow x) 2
  rw [sum_const,card_univ,nsmul_eq_mul,ZMod.card_units_eq_totient,
    signed_residue_rows_parseval N he hN S f] at hsum
  have hcard : (N.totient:ℝ)≤N := by exact_mod_cast Nat.totient_le N
  let V := shellPrimeNorm (N:=N) S f
  have hn : 0 ≤ V := norm_nonneg _
  have hsq : V^2 ≤ (N:ℝ)*(2*C*W)^2 := by
    apply le_trans _ (hsum.trans (mul_le_mul_of_nonneg_right hcard (sq_nonneg _)))
    change V^2 ≤ 2*V^2
    linarith only [sq_nonneg V]
  have heq : (N:ℝ)*(2*C*W)^2=(2*Z*W)^2 := by
    dsimp only [C]
    simp only [mul_pow,div_pow,Real.sq_sqrt hNp.le]
    field_simp
  rw [heq] at hsq
  exact ((sq_le_sq₀ hn (by positivity : 0 ≤ 2*Z*W)).mp hsq).trans_eq (by dsimp only [Z,W]; ring)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.sparse_cell_norm_upper
