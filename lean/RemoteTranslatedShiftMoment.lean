import SingularPrefixSquare
import RemoteGridBands

noncomputable section
open Finset Conjectures.Goldbach.ShiftPairSieve.Foundation
open LiLiuPositiveRank CentralSelberg

namespace LiLiuRemoteSelberg

theorem singular_mul_le (a b : ℕ) : singular (a*b) ≤ singular a*singular b := by
  by_cases h : a=0 ∨ b=0
  · have hz : singular 0=1 := by simp [singular]
    rcases h with rfl|rfl
    · simpa only [Nat.zero_mul,hz,one_mul] using singular_one_le b
    · simpa only [Nat.mul_zero,hz,mul_one] using singular_one_le a
  let P := a.primeFactors.filter (2<·)
  let Q := b.primeFactors.filter (2<·)
  let f := fun p : ℕ => 1+1/((p:ℝ)-2)
  have hf {p : ℕ} (hp : 2<p) : 1≤f p := by
    have h' : (2:ℝ)<p := by exact_mod_cast hp
    dsimp [f]
    linarith [show (0:ℝ)≤1/((p:ℝ)-2) by positivity]
  have hx : 1≤∏ p∈P∩Q,f p := one_le_prod₀ fun p hp => hf (mem_filter.mp (mem_inter.mp hp).1).2
  have hy : 0≤∏ p∈P∪Q,f p := prod_nonneg fun p hp => by
    rcases mem_union.mp hp with ha|hb
    · exact zero_le_one.trans (hf (mem_filter.mp ha).2)
    · exact zero_le_one.trans (hf (mem_filter.mp hb).2)
  simp only [not_or] at h
  unfold singular
  rw [Nat.primeFactors_mul h.1 h.2,filter_union]
  change (∏ p∈P∪Q,f p) ≤ (∏ p∈P,f p)*(∏ p∈Q,f p)
  exact (le_mul_of_one_le_right hy hx).trans_eq (prod_union_inter ..)

private theorem singular_dist_sum {m : ℕ} (hm : 0 < m) :
    (∑ i : Fin m,∑ j : Fin m,singular (Nat.dist i.val j.val)^2) ≤ 10*(m:ℝ)^2 := by
  let g := fun d => singular d^2
  let A : Matrix (Fin m) (Fin m) ℂ := fun i j => (singular (Nat.dist i.val j.val):ℝ)
  have he (i j : Fin m) : ‖A i j‖^2=g (Nat.dist i.val j.val) := by
    rw [show ‖A i j‖=|singular (Nat.dist i.val j.val)| from Complex.norm_real _]
    exact sq_abs _
  have h := LiLiuRemoteGrid.sum_norm_sq_le_distance_bands A g (fun _ => sq_nonneg _) (fun i j => (he i j).le)
  simp_rw [he] at h
  have hsub : range m ⊆ insert 0 (Icc 1 m) := by
    intro d hd
    have := mem_range.mp hd
    by_cases hz : d=0
    · exact mem_insert.mpr (Or.inl hz)
    · exact mem_insert.mpr (Or.inr (mem_Icc.mpr (by omega)))
  have hb : ∑ d∈range m,g d ≤ 1+4*(m:ℝ) := by
    apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)).trans
    rw [sum_insert (by simp)]
    exact add_le_add (by simp [singular]) (singular_prefix_square_le_four m)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
  apply h.trans
  nlinarith only [mul_le_mul_of_nonneg_left hb (by positivity : 0≤2*(m:ℝ)),
    mul_le_mul_of_nonneg_left hm' (Nat.cast_nonneg (α:=ℝ) m)]

/-- In every dyadic range of starting positions there is a translated block
with an absolute mean-square bound on both unscaled sieve factors. -/
theorem exists_translated_shift_moment {m H : ℕ} (hm : 0 < m) (hmH : m≤H) :
    ∃ J∈Ico H (2*H),
      (∑ i : Fin m,∑ j : Fin m,
        (singular (Nat.dist (J+i.val) (J+j.val))^2+singular ((J+i.val)+(J+j.val)+1)^2))
        ≤ 34*(m:ℝ)^2 := by
  let T := Ico H (2*H)
  let f := fun (J : ℕ) (i j : Fin m) => singular ((J+i.val)+(J+j.val)+1)^2
  have block (i j : Fin m) : ∑ J∈T,f J i j ≤ 24*(H:ℝ) := by
    let d := fun J : ℕ => (J+i.val)+(J+j.val)+1
    have hinj : Set.InjOn d (↑T : Set ℕ) := by intro a _ b _ he; dsimp [d] at he; omega
    have sub : T.image d ⊆ Icc 1 (6*H) := by
      intro x hx
      obtain ⟨J,hJ,rfl⟩ := mem_image.mp hx
      obtain ⟨_,hu⟩ := mem_Ico.mp hJ
      dsimp [d]
      exact mem_Icc.mpr (by have := i.isLt; have := j.isLt; omega)
    change ∑ J∈T,singular (d J)^2 ≤ _
    rw [←sum_image (f:=fun n => singular n^2) hinj]
    refine (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)).trans ?_
    exact (singular_prefix_square_le_four (6*H)).trans_eq (by push_cast; ring)
  have ht : T.Nonempty := ⟨H,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
  have hcard : T.card=H := by simp only [T,Nat.card_Ico]; omega
  have hav : ∑ J∈T,(∑ i : Fin m,∑ j : Fin m,f J i j) ≤ ∑ _J∈T,24*(m:ℝ)^2 := by
    calc
      _ = ∑ i : Fin m,∑ j : Fin m,∑ J∈T,f J i j := by
        rw [sum_comm]; exact sum_congr rfl (fun _ _ => sum_comm)
      _ ≤ ∑ _i : Fin m,∑ _j : Fin m,24*(H:ℝ) := sum_le_sum fun i _ => sum_le_sum fun j _ => block i j
      _ = _ := by simp [hcard]; ring
  obtain ⟨J,hJ,hsmall⟩ := exists_le_of_sum_le ht hav
  refine ⟨J,hJ,?_⟩
  have hd (i j : Fin m) : Nat.dist (J+i.val) (J+j.val)=Nat.dist i.val j.val := by unfold Nat.dist; omega
  simp only [hd,sum_add_distrib]
  change _ + (∑ i : Fin m,∑ j : Fin m,f J i j) ≤ _
  linarith only [singular_dist_sum hm,hsmall]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.singular_mul_le
#print axioms LiLiuRemoteSelberg.exists_translated_shift_moment
