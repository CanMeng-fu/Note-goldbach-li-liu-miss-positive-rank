import RemoteBinomialHeight

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

def heightBox (d : ℝ) (n : ℕ) (f : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0, x => f x
  | m+1, x => (∑ k ∈ range n, heightBox d n f m (x + (k : ℝ)*d))/(n : ℂ)

def boxFactor (d : ℝ) (n : ℕ) (u : ℝ) : ℂ :=
  (∑ k ∈ range n, Complex.exp (I * ((u * ((k : ℝ)*d) : ℝ) : ℂ)))/(n : ℂ)

private def phase (u x : ℝ) := Complex.exp (I * ((u*x : ℝ) : ℂ))

theorem heightBox_finset_sum {ι : Type*} (I : Finset ι) (f : ι → ℝ → ℂ)
    (d : ℝ) (n m : ℕ) (x : ℝ) :
    heightBox d n (fun v => ∑ i ∈ I, f i v) m x = ∑ i ∈ I, heightBox d n (f i) m x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    rw [heightBox]
    simp_rw [ih]
    rw [Finset.sum_comm, Finset.sum_div]
    rfl

theorem heightBox_exp_sum {ι : Type*} (S : Finset ι) (b : ι → ℂ) (u : ι → ℝ)
    (d : ℝ) (n m : ℕ) :
    heightBox d n (fun v => ∑ i ∈ S, b i * Complex.exp (I * ((u i*v : ℝ) : ℂ))) m 0 =
      ∑ i ∈ S, b i * (boxFactor d n (u i))^m := by
  have step (w x y : ℝ) : phase w (x+y) = phase w x * phase w y := by
    simp only [phase, mul_add, Complex.ofReal_add, Complex.exp_add]
  have at_point (j : ℕ) (x : ℝ) :
      heightBox d n (fun v => ∑ i ∈ S, b i * phase (u i) v) j x =
        ∑ i ∈ S, b i * phase (u i) x * (boxFactor d n (u i))^j := by
    induction j generalizing x with
    | zero => simp [heightBox]
    | succ j ih =>
      rw [heightBox]
      simp_rw [ih, step]
      rw [Finset.sum_comm, Finset.sum_div]
      refine sum_congr rfl fun i _ => ?_
      rw [pow_succ, boxFactor]
      simp only [mul_div_assoc', mul_sum]
      congr 1
      exact sum_congr rfl fun k _ => by dsimp only [phase]; ring
  simpa only [phase, mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one] using at_point m 0

theorem heightBox_second_moment {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (b : ι → ℂ) (u : ι → ℝ) (d : ℝ) (n m : ℕ) (hn : 0 < n) :
    heightBox d n (fun v => ((‖∑ i ∈ S, b i * Complex.exp (I * ((u i*v : ℝ) : ℂ))‖^2 : ℝ) : ℂ)) m 0 =
      ((∑ i ∈ S, ‖b i‖^2 : ℝ) : ℂ) +
      ∑ i ∈ S, ∑ j ∈ S.erase i, b i * conj (b j) * (boxFactor d n (u i-u j))^m := by
  let coeff (e : ι × ι) := b e.1 * conj (b e.2)
  let gap (e : ι × ι) := u e.1 - u e.2
  let K (i j : ι) := b i * conj (b j) * (boxFactor d n (u i-u j))^m
  have phase_sub (w t v : ℝ) : phase w v * conj (phase t v) = phase (w-t) v := by
    simp only [phase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_sub]
    congr 1
    ring
  have expand (v : ℝ) : ((‖∑ i ∈ S, b i * phase (u i) v‖^2 : ℝ) : ℂ) =
      ∑ e ∈ S ×ˢ S, coeff e * phase (gap e) v := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', Finset.sum_product]
    simp only [map_sum, map_mul, sum_mul, mul_sum]
    conv_lhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    dsimp only [coeff, gap]
    rw [← phase_sub]
    ring
  change heightBox d n (fun v => ((‖∑ i ∈ S, b i * phase (u i) v‖^2 : ℝ) : ℂ)) m 0 =
    ((∑ i ∈ S, ‖b i‖^2 : ℝ) : ℂ) + ∑ i ∈ S, ∑ j ∈ S.erase i, K i j
  simp_rw [expand]
  rw [show heightBox d n (fun v => ∑ e ∈ S ×ˢ S, coeff e * phase (gap e) v) m 0 =
    ∑ e ∈ S ×ˢ S, K e.1 e.2 from heightBox_exp_sum (S ×ˢ S) coeff gap d n m,
    Finset.sum_product, Complex.ofReal_sum, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hzero : boxFactor d n 0 = 1 := by simp [boxFactor, Nat.ne_of_gt hn]
  have hd : K i i = ((‖b i‖^2 : ℝ) : ℂ) := by
    simp [K, hzero, Complex.mul_conj', Complex.ofReal_pow]
  rw [← Finset.sum_erase_add S (K i) hi, hd, add_comm]

theorem exists_heightBox_le_sample (d : ℝ) (n : ℕ) (f : ℝ → ℂ) (m : ℕ) (hn : 0 < n) :
    ∃ k : ℕ, k ≤ m*(n-1) ∧ (f ((k : ℝ)*d)).re ≤ (heightBox d n f m 0).re := by
  have sample (j : ℕ) (x : ℝ) :
      ∃ k : ℕ, k ≤ j*(n-1) ∧ (f (x + (k : ℝ)*d)).re ≤ (heightBox d n f j x).re := by
    induction j generalizing x with
    | zero => exact ⟨0, by simp, by simp [heightBox]⟩
    | succ j ih =>
      let G (t : ℕ) := (heightBox d n f j (x + (t : ℝ)*d)).re
      obtain ⟨t, ht, hmin⟩ := (range n).exists_min_image G ⟨0, mem_range.mpr hn⟩
      have hsum := Finset.sum_le_sum (s := range n) (f := fun _ => G t) (g := G) hmin
      have hav : G t ≤ (heightBox d n f (j+1) x).re := by
        rw [heightBox, Complex.div_natCast_re, Complex.re_sum, le_div_iff₀ (by exact_mod_cast hn)]
        simpa [G, mul_comm] using hsum
      obtain ⟨k, hk, hval⟩ := ih (x + (t : ℝ)*d)
      refine ⟨k+t, ?_, ?_⟩
      · rw [Nat.succ_mul]
        exact Nat.add_le_add hk (by have := mem_range.mp ht; omega)
      · have harg : x + ((k+t : ℕ) : ℝ)*d = x + (t : ℝ)*d + (k : ℝ)*d := by push_cast; ring
        rw [harg]
        exact hval.trans hav
  simpa only [zero_add] using sample m 0

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.heightBox_finset_sum
#print axioms LiLiuRemoteSelberg.heightBox_exp_sum
#print axioms LiLiuRemoteSelberg.heightBox_second_moment
#print axioms LiLiuRemoteSelberg.exists_heightBox_le_sample
