import RemoteUniformHeight

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

def nearBoxCorrelation {ι : Type*} (S : Finset ι) (b : ι → ℂ) (u : ι → ℝ)
    (γ d : ℝ) (n m : ℕ) : ℂ :=
  ∑ i ∈ S, ∑ j ∈ S, if 0<(abs (u i-u j)) ∧ (abs (u i-u j))<γ then
    b i*conj (b j)*(boxFactor d n (u i-u j))^m else 0

theorem box_correlation_error_le {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (b : ι → ℂ) (u : ι → ℝ) (γ d ε : ℝ) (n m : ℕ)
    (hn : 0<n) (hε : 0≤ε)
    (hinj : ∀ i∈S, ∀ j∈S, b i≠0 → b j≠0 → u i=u j → i=j)
    (hdamp : ∀ i∈S, ∀ j∈S, γ≤(abs (u i-u j)) → ‖boxFactor d n (u i-u j)‖^m≤ε^2) :
    ‖heightBox d n (fun v => ((‖∑ i∈S, b i*Complex.exp (I*((u i*v:ℝ):ℂ))‖^2:ℝ):ℂ)) m 0 -
      nearBoxCorrelation S b u γ d n m‖ ≤
      (∑ i∈S, ‖b i‖^2)+((∑ i∈S, ‖b i‖)*ε)^2 := by
  let K (i j : ι) := b i*conj (b j)*(boxFactor d n (u i-u j))^m
  let T (i j : ι) := if 0<(abs (u i-u j)) ∧ (abs (u i-u j))<γ then K i j else 0
  let F (i j : ι) := K i j-T i j
  have hnear (i : ι) (hi : i∈S) : ∑ j∈S, T i j = ∑ j∈S.erase i, T i j := by
    rw [←sum_erase_add S (T i) hi]
    simp [T]
  have hex := heightBox_second_moment S b u d n m hn
  change _ = ((∑ i∈S, ‖b i‖^2:ℝ):ℂ) + ∑ i∈S, ∑ j∈S.erase i, K i j at hex
  rw [hex]
  change ‖_ + _ - (∑ i∈S, ∑ j∈S, T i j)‖ ≤ _
  rw [sum_congr rfl hnear,add_sub_assoc,←sum_sub_distrib]
  simp_rw [←sum_sub_distrib]
  apply (norm_add_le ..).trans
  apply add_le_add
  · rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg (fun i _ => sq_nonneg ‖b i‖))]
  · let w (i : ι) := ‖b i‖*ε
    have hw (i : ι) : 0≤w i := mul_nonneg (norm_nonneg _) hε
    have hp (i : ι) (hi : i∈S) (j : ι) (hj : j∈S.erase i) :
        ‖F i j‖ ≤ w i*w j := by
      obtain ⟨hne,hj'⟩ := mem_erase.mp hj
      by_cases hb : b i=0
      · simp [F,T,K,hb,w]
      by_cases hb' : b j=0
      · simp [F,T,K,hb',w]
      have hu : 0<(abs (u i-u j)) := abs_pos.mpr (sub_ne_zero.mpr (fun he =>
        hne (hinj i hi j hj' hb hb' he).symm))
      by_cases hg : (abs (u i-u j))<γ
      · dsimp only [F,T]
        rw [ite_eq_left ⟨hu,hg⟩,sub_self,norm_zero]
        exact mul_nonneg (hw i) (hw j)
      · have hf := hdamp i hi j hj' (le_of_not_gt hg)
        simp only [F,T,hg,and_false,ite_false,sub_zero,K,norm_mul,Complex.norm_conj,norm_pow]
        exact (mul_le_mul_of_nonneg_left hf (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq
          (by dsimp only [w]; ring)
    change ‖∑ i∈S, ∑ j∈S.erase i, F i j‖ ≤ _
    calc
      _ ≤ ∑ i∈S, ∑ j∈S, w i*w j := (norm_sum_le ..).trans (sum_le_sum (fun i hi =>
        (norm_sum_le ..).trans ((sum_le_sum (hp i hi)).trans
          (sum_le_sum_of_subset_of_nonneg (erase_subset i S) (fun j _ _ => mul_nonneg (hw i) (hw j))))))
      _ = ((∑ i∈S, ‖b i‖)*ε)^2 := by
        simp only [←mul_sum,←sum_mul,sq,w]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.box_correlation_error_le
