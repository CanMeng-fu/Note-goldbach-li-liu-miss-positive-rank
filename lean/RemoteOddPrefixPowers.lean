import RemotePrefixGreen
import RemoteSquareRootsCount

noncomputable section
open Finset
namespace LiLiuRemotePrefix

/-- If every residue accounts for at most H of the sampled indices, the
total absolute contribution is bounded uniformly over the whole residue
Hilbert space. -/
theorem residue_sample_l1 {N : ℕ} [NeZero N] (S : Finset ℕ) (f : ℕ→ZMod N)
    {H : ℝ} (hH : ∀ a,((S.filter (fun j => f j=a)).card:ℝ)≤H) (b : ZMod N→ℝ) :
    (∑ j∈S,|b (f j)|)^2≤(S.card:ℝ)*H*(∑ a,b a^2) := by
  have hmap (n : ℕ) (_ : n∈S) : f n∈(univ : Finset (ZMod N)) := mem_univ _
  have hmass : ∑ n∈S,b (f n)^2≤H*∑ a,b a^2 := by
    rw [←sum_fiberwise_of_maps_to hmap,mul_sum]
    apply sum_le_sum
    intro a _
    calc
      _ = ∑ _j∈S.filter (fun j => f j=a),b a^2 := by
        apply sum_congr rfl; intro j hj; rw [(mem_filter.mp hj).2]
      _ = _ := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (hH a) (sq_nonneg _)
  have hcs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun j => |b (f j)|)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sq_abs] at hcs
  exact hcs.trans ((mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg _)).trans_eq (by ring))

/-- The number of sampled integer squares in a unit residue is the
product of a complete-block count and a modular square-root count. -/
theorem square_fiber_cap {N d : ℕ} [NeZero N] (S : Finset ℕ)
    (hS : S⊆range (d*N)) (hunit : ∀ n∈S,IsUnit (n:ZMod N)) (a : ZMod N) :
    ((S.filter (fun n : ℕ => (n:ZMod N)^2=a)).card:ℝ)≤
      (d:ℝ)*((4:ℝ)^16*(N:ℝ)^(1/4:ℝ)) := by
  classical
  let roots := (univ : Finset (ZMod N)).filter (fun t => t^2=a)
  let P := S.filter (fun n : ℕ => (n:ZMod N)^2=a)
  have fiber (q : ℕ) (r : ZMod N) :
      ((range (q*N)).filter (fun n : ℕ => (n:ZMod N)=r)).card=q := by
    have hsum (n : ℕ) : (((range (n*N)).filter (fun j : ℕ => (j:ZMod N)=r)).card)=
        ∑ j∈range (n*N),if (j:ZMod N)=r then 1 else 0 := by simp
    have hbase : (∑ j∈range N,if (j:ZMod N)=r then 1 else 0)=1 := by
      have hz (j : ℕ) (hj : j∈range N) : ((j:ZMod N)=r)↔j=r.val := by
        constructor
        · intro he; simpa only [ZMod.val_natCast_of_lt (mem_range.mp hj)] using congrArg ZMod.val he
        · rintro rfl; exact r.natCast_zmod_val
      calc
        _ = ∑ j∈range N,if r.val=j then 1 else 0 := by
          apply sum_congr rfl; intro j hj; simp only [hz j hj,eq_comm (a:=j) (b:=r.val)]
        _ = 1 := by simp [r.val_lt]
    rw [hsum]
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul,sum_range_add,ih]
      simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_add,hbase]
  by_cases hp : P.Nonempty
  · obtain ⟨n,hn⟩ := hp
    have ha : IsUnit a := (mem_filter.mp hn).2 ▸ (hunit n (mem_filter.mp hn).1).pow 2
    have hmap (j : ℕ) (hj : j∈P) : (j:ZMod N)∈roots := mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
    have hncard : P.card ≤ roots.card*d := by
      calc
        _ = ∑ r∈roots,(P.filter (fun j : ℕ => (j:ZMod N)=r)).card := by
          simpa using (sum_fiberwise_of_maps_to hmap (fun _ => (1:ℕ))).symm
        _ ≤ ∑ _r∈roots,d := by
          apply sum_le_sum
          intro r _
          rw [←fiber d r]
          apply card_le_card
          intro j hj
          exact mem_filter.mpr ⟨hS (mem_filter.mp (mem_filter.mp hj).1).1,(mem_filter.mp hj).2⟩
        _ = _ := by simp
    exact (show (P.card:ℝ)≤(d:ℝ)*roots.card by exact_mod_cast (hncard.trans_eq (Nat.mul_comm ..))).trans
      (mul_le_mul_of_nonneg_left (LiLiuRemoteSelberg.zmod_square_roots_le ha) (Nat.cast_nonneg _))
  · change (P.card:ℝ)≤_
    rw [not_nonempty_iff_eq_empty.mp hp,card_empty,Nat.cast_zero]
    positivity

/-- Count all powers of exponent at least three using a bounding box for
the integer base and the exponent. Each output is counted at most once. -/
theorem higher_power_card {M P : ℕ} (hP : M < P^3) (S : Finset ℕ)
    (hS : ∀ n∈S,n≤M ∧ ∃ p k : ℕ,p.Prime ∧ 3≤k ∧ p^k=n) :
    S.card ≤ P*(Nat.log 2 M+1) := by
  let T := range P ×ˢ range (Nat.log 2 M+1)
  have hsub : S⊆T.image (fun u : ℕ×ℕ => u.1^u.2) := by
    intro n hn
    obtain ⟨hM,p,k,hp,hk,rfl⟩ := hS n hn
    have hc : p^3≤M := (Nat.pow_le_pow_right hp.pos hk).trans hM
    have hb : p<P := by
      by_contra! he
      exact (not_lt_of_ge ((Nat.pow_le_pow_left he 3).trans hc)) hP
    have he := Nat.le_log_of_pow_le (by decide : 1<2) ((Nat.pow_le_pow_left hp.two_le k).trans hM)
    exact mem_image.mpr ⟨(p,k),mem_product.mpr ⟨mem_range.mpr hb,mem_range.mpr (by omega)⟩,rfl⟩
  exact (card_le_card hsub).trans (card_image_le.trans_eq (by simp [T]))

/-- Uniform squared total variation of any bounded weights supported on
unit square roots. The bound also applies to any truncated prefix. -/
theorem square_prefix_mass {N d : ℕ} [NeZero N] (S : Finset ℕ) (hS : S⊆range (d*N))
    (hu : ∀ n∈S,IsUnit (n:ZMod N)) (c : ℕ→ℝ) {K : ℝ} (hc : ∀ n∈S,|c n|≤K)
    (b : ZMod N→ℝ) :
    |∑ n∈S,c n*b ((n:ZMod N)^2)|^2 ≤
      K^2*(S.card:ℝ)*(d:ℝ)*((4:ℝ)^16*(N:ℝ)^(1/4:ℝ))*(∑ a,b a^2) := by
  have hab : |∑ n∈S,c n*b ((n:ZMod N)^2)|≤K*∑ n∈S,|b ((n:ZMod N)^2)| := by
    apply (abs_sum_le_sum_abs ..).trans
    rw [mul_sum]
    apply sum_le_sum
    intro n hn
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hc n hn) (abs_nonneg _)
  have h := pow_le_pow_left₀ (abs_nonneg _) hab 2
  rw [mul_pow] at h
  have hcs := residue_sample_l1 S (fun n => (n:ZMod N)^2) (square_fiber_cap S hS hu) b
  exact h.trans ((mul_le_mul_of_nonneg_left hcs (sq_nonneg K)).trans_eq (by ring))


end LiLiuRemotePrefix
#print axioms LiLiuRemotePrefix.residue_sample_l1
#print axioms LiLiuRemotePrefix.square_fiber_cap
#print axioms LiLiuRemotePrefix.higher_power_card
#print axioms LiLiuRemotePrefix.square_prefix_mass
