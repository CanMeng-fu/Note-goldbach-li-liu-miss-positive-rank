import PositiveTraceFilter

noncomputable section

open Matrix Finset

namespace LiLiuTraceFilter

/-- Two even powers give a bounded, sign-preserving response at any chosen scale H.
No spectral upper bound is required. -/
private theorem balanced_bound {H x : ℝ} (hH : 0 < H) (m : ℕ) :
    let p := ((H+x)^2)^m
    let q := ((H-x)^2)^m
    0 < p+q ∧ (p-q)*p^2*(p+5*q)/(p+q)^4 ≤ if 0 < x then 1 else 0 := by
  intro p q
  have hp : 0 ≤ p := pow_nonneg (sq_nonneg _) _
  have hq : 0 ≤ q := pow_nonneg (sq_nonneg _) _
  have hden : 0 < p+q := by
    by_cases h : H+x = 0
    · have : 0 < H-x := by linarith
      have pq : 0 < q := pow_pos (sq_pos_of_pos this) _
      linarith
    · have pp : 0 < p := pow_pos (sq_pos_of_ne_zero h) _
      linarith
  refine ⟨hden, ?_⟩
  have eq : (p-q)*p^2*(p+5*q)/(p+q)^4 = quartic ((p-q)/(p+q)) := by
    unfold quartic
    field_simp [hden.ne']
    ring
  rw [eq]
  apply (quartic_le_indicator _).trans
  by_cases hx : 0 < x
  · simp only [ite_eq_left hx]
    split <;> norm_num
  · have hbase : (H+x)^2 ≤ (H-x)^2 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos hH.le (le_of_not_gt hx)]
    have hd : (p-q)/(p+q) ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (pow_le_pow_left₀ (sq_nonneg _) hbase _)) hden.le
    simp [hx, not_lt.mpr hd]

def BalancedWitness {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) : Prop :=
  ∃ (H : ℝ) (_ : 0 < H) (m : ℕ) (C : Matrix (Fin n) (Fin n) ℝ),
    let P := (((H • 1)+B)^2)^m
    let D := (((H • 1)-B)^2)^m
    (P+D)^4*C = (P-D)*P^2*(P+5*D) ∧ (k:ℝ)-1 < C.trace

theorem count_of_balanced_witness {n k : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsHermitian) (cert : BalancedWitness B k) :
    k ≤ (univ.filter (fun i => 0 < hB.eigenvalues i)).card := by
  obtain ⟨H,hH,m,C,hC,hs⟩ := cert
  let U := Unitary.conjStarAlgAut ℝ _ hB.eigenvectorUnitary
  let A := U.toAlgEquiv.toRingEquiv.toRingHom.comp (Matrix.diagonalRingHom (Fin n) ℝ)
  have hB' : A hB.eigenvalues = B := hB.spectral_theorem.symm
  have hscale : A (H • 1) = H • 1 := by
    change U (diagonal (H • 1)) = H • 1
    rw [diagonal_smul, map_smul]
    simp
  let p : Fin n → ℝ := (((H • 1)+hB.eigenvalues)^2)^m
  let q : Fin n → ℝ := (((H • 1)-hB.eigenvalues)^2)^m
  let a := (p+q)^4
  let d := (p-q)*p^2*(p+5*q)
  let g := a⁻¹
  have pm : A p = (((H • 1)+B)^2)^m := by simp only [p,map_pow,map_add,hscale,hB']
  have qm : A q = (((H • 1)-B)^2)^m := by simp only [q,map_pow,map_sub,hscale,hB']
  have five : A 5 = 5 := map_natCast A 5
  have eq : A a*C = A d := by
    simpa only [a,d,map_add,map_pow,five,map_mul,map_sub,pm,qm] using! hC
  have pos (i : Fin n) : 0 < a i := by
    have h := (balanced_bound (x := hB.eigenvalues i) hH m).1
    change 0 < (p i+q i)^4
    have h' : 0 < p i + q i := by
      simpa [p,q,Pi.smul_apply,smul_eq_mul] using h
    positivity
  have ha : g*a = 1 := by funext i; exact inv_mul_cancel₀ (pos i).ne'
  have ceq : C = A (g*d) := by
    calc
      C = (A g*A a)*C := by rw [← map_mul,ha,map_one,one_mul]
      _ = A (g*d) := by rw [mul_assoc,eq,← map_mul]
  rw [ceq] at hs
  change (k:ℝ)-1 < (U (diagonal (g*d))).trace at hs
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
    one_mul, Matrix.trace_diagonal] at hs
  apply count_of_minorant hB.eigenvalues (g*d) _ hs
  intro i
  have h := (balanced_bound (x := hB.eigenvalues i) hH m).2
  have hp (i : Fin n) : p i = ((H+hB.eigenvalues i)^2)^m := by simp [p]
  have hq (i : Fin n) : q i = ((H-hB.eigenvalues i)^2)^m := by simp [q]
  change (a i)⁻¹ * d i ≤ _
  simpa only [div_eq_inv_mul, hp, hq, a, d, Pi.pow_apply, Pi.add_apply, Pi.sub_apply,
    Pi.mul_apply, Pi.ofNat_apply] using! h

end LiLiuTraceFilter

#print axioms LiLiuTraceFilter.count_of_balanced_witness
