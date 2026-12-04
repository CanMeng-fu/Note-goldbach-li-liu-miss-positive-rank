import RemoteLowShiftCover

noncomputable section
open Finset

namespace LiLiuRemoteSelberg

private def productShiftIndex (N n m : ℕ) : ℕ × Bool :=
  if m % N = n % N then ((m - n) / N, true) else ((m + n) / N, false)

private theorem recover_product_shift {N H n m : ℕ} {P : ℝ} (hN : 0 < N) (hH : 0 < H)
    (hn : H ≤ n) (hlt : n < m) (hmod : m % N = n % N ∨ (m + n) % N = 0)
    (hprod : (n : ℝ) * m ≤ P) :
    let k := productShiftIndex N n m
    k.1 ∈ Icc 1 ⌊2 * P / ((N : ℝ) * H)⌋₊ ∧ shiftPartner (k.1*N) n k.2 = m ∧ k.1*N ≤ 2*m := by
  have top (j : ℕ) (hj : j * N ≤ 2 * m) : j ≤ ⌊2 * P / ((N : ℝ) * H)⌋₊ := by
    apply Nat.le_floor
    apply (le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hH))).mpr
    have hr : (j : ℝ) * N ≤ 2 * m := by exact_mod_cast hj
    have hn' : (H : ℝ) ≤ n := by exact_mod_cast hn
    calc
      (j : ℝ) * (N * H) = ((j : ℝ) * N) * H := by ring
      _ ≤ (2 * m) * n := mul_le_mul hr hn' (Nat.cast_nonneg _) (by positivity)
      _ ≤ 2 * P := by linarith only [hprod]
  by_cases he : m % N = n % N
  · simp only [productShiftIndex, ite_eq_left he, shiftPartner, ite_true]
    have hd := (show n ≡ m [MOD N] from he.symm).dvd'
    have heq : (m-n)/N*N = m-n := by rw [Nat.mul_comm, Nat.mul_div_cancel' hd]
    have hj : 1 ≤ (m-n)/N := by
      apply Nat.pos_of_ne_zero
      intro hz
      rw [hz,zero_mul] at heq
      omega
    exact ⟨mem_Icc.mpr ⟨hj,top _ (by omega)⟩,by omega,by omega⟩
  · simp only [productShiftIndex, ite_eq_right he, shiftPartner, Bool.false_eq_true, ite_false]
    have hd := Nat.dvd_of_mod_eq_zero (hmod.resolve_left he)
    have heq : (m+n)/N*N = m+n := by rw [Nat.mul_comm, Nat.mul_div_cancel' hd]
    have hj : 1 ≤ (m+n)/N := by
      apply Nat.pos_of_ne_zero
      intro hz
      rw [hz,zero_mul] at heq
      omega
    exact ⟨mem_Icc.mpr ⟨hj,top _ (by omega)⟩,by omega,by omega⟩

theorem product_shift_cover {N H M : ℕ} (hN : 0 < N) (hH : 0 < H) (P : ℝ)
    (f : ℕ → ℕ → ℝ) (hf : ∀ n m, 0 ≤ f n m) :
    (∑ n ∈ Ico H (2*H), ∑ m ∈ (Icc 1 M).filter (fun m =>
      n < m ∧ (m % N = n % N ∨ (m + n) % N = 0) ∧ (n : ℝ) * m ≤ P ∧ n.Prime ∧ m.Prime),
        f n m) ≤
      ∑ j ∈ Icc 1 ⌊2 * P / ((N : ℝ) * H)⌋₊, ∑ b : Bool, ∑ n ∈ (Ico H (2*H)).filter (fun n =>
        let m := shiftPartner (j*N) n b
        n < m ∧ m ≤ M ∧ j*N ≤ 2*m ∧ (n : ℝ) * m ≤ P ∧ n.Prime ∧ m.Prime),
        f n (shiftPartner (j*N) n b) := by
  classical
  let A := Ico H (2*H)
  let partners (n : ℕ) := (Icc 1 M).filter (fun m =>
    n < m ∧ (m % N = n % N ∨ (m+n) % N = 0) ∧ (n : ℝ)*m ≤ P ∧ n.Prime ∧ m.Prime)
  let J := Icc 1 ⌊2 * P / ((N : ℝ) * H)⌋₊
  let valid (n j : ℕ) (b : Bool) :=
    let m := shiftPartner (j*N) n b
    n < m ∧ m ≤ M ∧ j*N ≤ 2*m ∧ (n : ℝ) * m ≤ P ∧ n.Prime ∧ m.Prime
  let weight (n : ℕ) (k : ℕ × Bool) :=
    if valid n k.1 k.2 then f n (shiftPartner (k.1*N) n k.2) else 0
  have row (n : ℕ) (hn : n ∈ A) :
      (∑ m ∈ partners n, f n m) ≤ ∑ j ∈ J, ∑ b : Bool, weight n (j,b) := by
    have recover (m : ℕ) (hm : m ∈ partners n) :
        let k := productShiftIndex N n m
        k.1 ∈ J ∧ shiftPartner (k.1*N) n k.2 = m ∧ valid n k.1 k.2 := by
      obtain ⟨hmM, hlt, hmod, hprod, hpn, hpm⟩ := mem_filter.mp hm
      obtain ⟨hj, heq, hbound⟩ := recover_product_shift hN hH (mem_Ico.mp hn).1 hlt hmod hprod
      exact ⟨hj, heq, by
        dsimp only [valid]
        rw [heq]
        exact ⟨hlt,(mem_Icc.mp hmM).2,hbound,hprod,hpn,hpm⟩⟩
    rw [← sum_product]
    apply sum_le_sum_of_injOn (productShiftIndex N n)
    · intro m hm m' hm' heq
      have h := (recover m hm).2.1
      rw [heq] at h
      exact h.symm.trans (recover m' hm').2.1
    · intro k hk
      obtain ⟨m,hm,rfl⟩ := mem_image.mp hk
      exact mem_product.mpr ⟨(recover m hm).1, mem_univ _⟩
    · intro m hm
      obtain ⟨_,heq,hvalid⟩ := recover m hm
      simp [weight,hvalid,heq]
    · intro k _ _
      dsimp only [weight]
      split <;> first | exact hf .. | exact le_rfl
  calc
    _ ≤ ∑ n ∈ A, ∑ j ∈ J, ∑ b : Bool, weight n (j,b) := sum_le_sum row
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      rw [sum_comm]
      apply sum_congr rfl
      intro b _
      simp only [weight, valid, A, sum_filter]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.product_shift_cover
