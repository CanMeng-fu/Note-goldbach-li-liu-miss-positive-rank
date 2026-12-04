import RemotePrefixShell

noncomputable section
open Finset
namespace LiLiuRemotePrefix

private def step (i t : ℕ) : ℝ := if i≤t then 1 else 0

private theorem step_sum {m i : ℕ} (hi : i ≤ m) :
    ∑ t∈range m,step i t=(m:ℝ)-i := by
  conv_lhs => rw [show m=i+(m-i) by omega,sum_range_add]
  have hlo : ∑ t∈range i,step i t=0 := sum_eq_zero fun t ht => by
    simp [step,not_le.mpr (mem_range.mp ht)]
  rw [hlo,zero_add]
  simp [step,Nat.cast_sub hi]

private theorem step_prefix {m t : ℕ} (ht : t < m) (w : ℕ→ℝ) :
    partialWeight w t=∑ i∈range m,step i t*w i := by
  conv_rhs => rw [show m=t+1+(m-(t+1)) by omega,sum_range_add]
  have hlo : ∑ i∈range (t+1),step i t*w i=partialWeight w t := by
    apply sum_congr rfl
    intro i hi
    simp [step,Nat.le_of_lt_succ (mem_range.mp hi)]
  have hhi : ∑ i∈range (m-(t+1)),step (t+1+i) t*w (t+1+i)=0 := sum_eq_zero fun i _ => by
    simp [step,show ¬t+1+i≤t by omega]
  rw [hlo,hhi,add_zero]

private def centeredStep (m i t : ℕ) : ℝ := step i t-((m:ℝ)-i)/m

private theorem centered_expansion {m t : ℕ} (ht : t < m) (w : ℕ→ℝ) :
    centered m w t=∑ i∈range m,centeredStep m i t*w i := by
  have htots : ∑ j∈range m,partialWeight w j=∑ i∈range m,((m:ℝ)-i)*w i := by
    calc
      _ = ∑ j∈range m,∑ i∈range m,step i j*w i :=
        sum_congr rfl fun j hj => step_prefix (mem_range.mp hj) w
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro i hi
        rw [←sum_mul,step_sum (mem_range.mp hi).le]
  rw [centered,step_prefix ht w,htots]
  rw [Finset.sum_div,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  dsimp only [centeredStep]; ring

/-- The Green kernel for inclusive prefixes after subtracting their common mean. -/
def prefixGreen (m i j : ℕ) : ℝ := (min i j:ℕ)*((m:ℝ)-(max i j:ℕ))/m

private theorem step_covariance {m i j : ℕ} (hi : i < m) (hj : j < m) :
    ∑ t∈range m,centeredStep m i t*centeredStep m j t=prefixGreen m i j := by
  have hprod (t : ℕ) : step i t*step j t=step (max i j) t := by
    simp only [step,max_le_iff]; split_ifs <;> simp_all
  have hterm (t : ℕ) : centeredStep m i t*centeredStep m j t=
      step (max i j) t - step i t*(((m:ℝ)-j)/m) - step j t*(((m:ℝ)-i)/m) +
      (((m:ℝ)-i)/m)*(((m:ℝ)-j)/m) := by rw [←hprod]; dsimp [centeredStep]; ring
  simp only [hterm,sum_add_distrib,sum_sub_distrib,←sum_mul,step_sum (max_le hi.le hj.le),
    step_sum hi.le,step_sum hj.le,sum_const,card_range,nsmul_eq_mul]
  have hm : (m:ℝ)≠0 := by exact_mod_cast (show m≠0 by omega)
  by_cases h : i≤j
  · simp only [prefixGreen,min_eq_left h,max_eq_right h]; field_simp; ring
  · have h' := le_of_not_ge h
    simp only [prefixGreen,min_eq_right h',max_eq_left h']; field_simp; ring

/-- Exact arithmetic expansion, valid for all real signed samples. -/
theorem variation_eq_green (m : ℕ) (w : ℕ→ℝ) :
    variation m w=∑ i∈range m,∑ j∈range m,prefixGreen m i j*(w i*w j) := by
  let H (i j t : ℕ) := centeredStep m i t*centeredStep m j t*(w i*w j)
  have hs (t : ℕ) (ht : t < m) : centered m w t^2=∑ i∈range m,∑ j∈range m,H i j t := by
    rw [centered_expansion ht w,pow_two,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    dsimp only [H]; ring
  rw [variation,sum_congr rfl (fun t ht => hs t (mem_range.mp ht)),sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  apply sum_congr rfl
  intro j hj
  dsimp only [H]
  rw [←sum_mul,step_covariance (mem_range.mp hi) (mem_range.mp hj)]

end LiLiuRemotePrefix
#print axioms LiLiuRemotePrefix.variation_eq_green
