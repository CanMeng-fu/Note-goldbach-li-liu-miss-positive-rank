import RemoteCellResidueOverlap

noncomputable section
open Finset Filter
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

def cellFlag (P : Finset ℕ) (a : ℕ) : ℂ := if a∈P then 1 else 0

def cellSign (N j a : ℕ) : ℂ := cellFlag (cellPlus N j) a-cellFlag (cellMinus N j) a

def cellCovariance (N i j : ℕ) : ℂ :=
  (∑ a∈range N,cellSign N i a*conj (cellSign N j a))/2

def cellDiagonal (N j : ℕ) : ℝ := (((cellPlus N j).card:ℝ)+(cellMinus N j).card)/2

private theorem flag_product (N : ℕ) (P Q : Finset ℕ) (hP : P⊆range N) :
    (∑ a∈range N,cellFlag P a*cellFlag Q a) = ((P∩Q).card:ℂ) := by
  have h (a : ℕ) : cellFlag P a*cellFlag Q a = if a∈P∩Q then 1 else 0 := by
    by_cases hp : a∈P <;> by_cases hq : a∈Q <;> simp [cellFlag,hp,hq]
  simp only [h,←sum_filter]
  have hf : (range N).filter (fun a => a∈P∩Q) = P∩Q := by
    ext a
    constructor
    · intro ha; exact (mem_filter.mp ha).2
    · intro ha; exact mem_filter.mpr ⟨hP (mem_inter.mp ha).1,ha⟩
  rw [hf]
  simp

theorem cell_covariance_counts (N i j : ℕ) :
    cellCovariance N i j =
      ((((cellPlus N i ∩ cellPlus N j).card:ℂ)-(cellPlus N i ∩ cellMinus N j).card) -
       (((cellMinus N i ∩ cellPlus N j).card:ℂ)-(cellMinus N i ∩ cellMinus N j).card))/2 := by
  have bar (P : Finset ℕ) (a : ℕ) : conj (cellFlag P a)=cellFlag P a := by simp [cellFlag,apply_ite]
  simp only [cellCovariance,cellSign,map_sub,bar,sub_mul,mul_sub,sum_sub_distrib,
    flag_product N (cellPlus N i) _ (filter_subset ..),flag_product N (cellMinus N i) _ (filter_subset ..)]
  ring

private theorem minus_overlap_le_plus {N i j : ℕ} (hN : 2≤N) (hi : 1 ≤ i) :
    (cellMinus N i ∩ cellMinus N j).card ≤ (cellPlus N i ∩ cellPlus N j).card := by
  apply card_le_card_of_injOn (fun a => N-a)
  · intro a ha
    obtain ⟨h₁,h₂⟩ := mem_inter.mp ha
    obtain ⟨han,hprime⟩ := mem_filter.mp h₁
    have hh := mem_range.mp han
    have hp : 0<a := by
      by_contra! hb
      rw [show a=0 by omega,Nat.sub_zero] at hprime
      exact Nat.not_prime_mul (by omega) (by omega) hprime
    have hz (k : ℕ) : k*N+(N-a)=(k+1)*N-a := by rw [Nat.add_one_mul]; omega
    have hr : N-a<N := by omega
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr hr,by rwa [hz]⟩,
      mem_filter.mpr ⟨mem_range.mpr hr,by rw [hz]; exact (mem_filter.mp h₂).2⟩⟩
  · intro a ha b hb hab
    change N-a=N-b at hab
    have := mem_range.mp (mem_filter.mp (mem_inter.mp ha).1).1
    have := mem_range.mp (mem_filter.mp (mem_inter.mp hb).1).1
    omega

private theorem cell_error_from_overlaps {N i j : ℕ} (hN : 2 ≤ N) (hi : 1 ≤ i) (B : ℝ)
    (hpp : i≠j → ((cellPlus N i ∩ cellPlus N j).card:ℝ) ≤ B)
    (hpm : ((cellPlus N i ∩ cellMinus N j).card:ℝ) ≤ B)
    (hmp : ((cellPlus N j ∩ cellMinus N i).card:ℝ) ≤ B) :
    ‖cellCovariance N i j-(if i=j then (cellDiagonal N i:ℂ) else 0)‖ ≤ B := by
  rw [inter_comm (cellPlus N j) (cellMinus N i)] at hmp
  rw [cell_covariance_counts]
  by_cases heq : i=j
  · subst j
    simp only [ite_true,inter_self,cellDiagonal,inter_comm (cellMinus N i) (cellPlus N i)]
    push_cast
    rw [show (((((cellPlus N i).card:ℂ)-(cellPlus N i ∩ cellMinus N i).card) -
      (((cellPlus N i ∩ cellMinus N i).card:ℂ)-(cellMinus N i).card))/2) -
      (((cellPlus N i).card:ℂ)+(cellMinus N i).card)/2 = -((cellPlus N i ∩ cellMinus N i).card:ℂ) by ring]
    simpa only [norm_neg,Complex.norm_natCast] using hpm
  · rw [ite_eq_right heq,sub_zero]
    have hpp' := hpp heq
    have hmm := (Nat.cast_le.mpr (minus_overlap_le_plus (j:=j) hN hi) : ((cellMinus N i ∩ cellMinus N j).card:ℝ)≤_).trans hpp'
    let c (P Q : Finset ℕ) := ((P∩Q).card:ℝ)
    let d := ((c (cellPlus N i) (cellPlus N j) - c (cellPlus N i) (cellMinus N j)) -
      (c (cellMinus N i) (cellPlus N j) - c (cellMinus N i) (cellMinus N j)))/2
    have hd : |d|≤B := by
      dsimp only [d,c]
      apply abs_le.mpr
      constructor <;> linarith only [hpp',hpm,hmp,hmm,
        Nat.cast_nonneg (α:=ℝ) (cellPlus N i ∩ cellPlus N j).card,
        Nat.cast_nonneg (α:=ℝ) (cellPlus N i ∩ cellMinus N j).card,
        Nat.cast_nonneg (α:=ℝ) (cellMinus N i ∩ cellPlus N j).card,
        Nat.cast_nonneg (α:=ℝ) (cellMinus N i ∩ cellMinus N j).card]
    simpa only [d,c,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_ofNat] using
      (show ‖(d:ℂ)‖≤B by simpa only [Complex.norm_real,Real.norm_eq_abs] using hd)

/-- A shift-dependent bound, for arbitrary remote indices. -/
theorem eventually_cell_covariance_sieve :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ i j : ℕ, 1 ≤ i →
      ‖cellCovariance N i j-(if i=j then (cellDiagonal N i:ℂ) else 0)‖ ≤
        max (cellSieveCost N (Nat.dist i j)) (cellSieveCost N (i+j+1)) := by
  filter_upwards [eventually_cell_residue_sieve,eventually_ge_atTop (2:ℕ)] with N hs hN
  intro he i j hi
  obtain ⟨hpp,hpm⟩ := hs he i j
  have hmp := (hs he j i).2
  rw [Nat.add_comm j i] at hmp
  exact cell_error_from_overlaps hN hi _ (fun h => (hpp h).trans (le_max_left ..))
    (hpm.trans (le_max_right ..)) (hmp.trans (le_max_right ..))

/-- Uniform entrywise control after subtracting the full cell diagonal. -/
theorem eventually_cell_covariance_error {η : ℝ} (hη : 0<η) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ i j : ℕ, 1 ≤ i → i+j+1≤N →
      ‖cellCovariance N i j-(if i=j then (cellDiagonal N i:ℂ) else 0)‖ ≤
        4114*(N:ℝ)*(Real.log N)^η/(Real.log N)^2 := by
  filter_upwards [eventually_cell_residue_overlap hη,eventually_ge_atTop (2:ℕ)] with N hs hN
  intro he i j hi hij
  obtain ⟨hpp,hpm⟩ := hs he i j hij
  exact cell_error_from_overlaps hN hi _ hpp hpm (hs he j i (by omega)).2

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.cell_covariance_counts
#print axioms LiLiuRemoteSelberg.eventually_cell_covariance_sieve
#print axioms LiLiuRemoteSelberg.eventually_cell_covariance_error
