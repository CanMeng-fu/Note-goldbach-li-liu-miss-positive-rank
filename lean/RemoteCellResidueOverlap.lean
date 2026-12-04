import RemoteDyadicPairedPrimes

noncomputable section
open Finset Filter
open Conjectures.Goldbach.ShiftPairSieve.Foundation

namespace LiLiuRemoteSelberg

def cellPlus (N j : ℕ) := (range N).filter fun a => (j*N+a).Prime
def cellMinus (N j : ℕ) := (range N).filter fun a => ((j+1)*N-a).Prime

theorem cell_plus_card (N j : ℕ) : (cellPlus N j).card=(shellIntervalPrimes N j 1).card := by
  apply card_bij' (fun a _ => j*N+a) (fun p _ => p-j*N)
  · intro a ha
    obtain ⟨ha,hp⟩ := mem_filter.mp ha
    have := mem_range.mp ha
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.le_add_right ..,by rw [Nat.add_one_mul]; omega⟩,hp⟩
  · intro p hp
    obtain ⟨hp,hpr⟩ := mem_filter.mp hp
    obtain ⟨hl,hu⟩ := mem_Ico.mp hp
    rw [Nat.add_one_mul] at hu
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),by rwa [Nat.add_sub_of_le hl]⟩
  · intros; omega
  · intro p hp
    exact Nat.add_sub_of_le (mem_Ico.mp (mem_filter.mp hp).1).1

def cellSieveCost (N d : ℕ) : ℝ :=
  4114*(N:ℝ)*CentralSelberg.singular (d*N)/(Real.log N)^2

/-- The sieve retains the singular factor of the actual shift for both signs. -/
theorem eventually_cell_residue_sieve :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ j k : ℕ,
      (j≠k → ((cellPlus N j ∩ cellPlus N k).card:ℝ)≤cellSieveCost N (Nat.dist j k)) ∧
        ((cellPlus N j ∩ cellMinus N k).card:ℝ)≤cellSieveCost N (j+k+1) := by
  obtain ⟨N₀,hpair⟩ := LiLiuSignedShiftSieve.signed_prime_pairs
  filter_upwards [eventually_ge_atTop (max 2 N₀)] with N hn
  intro he j k
  have hN : 0<N := by have := (le_max_left ..).trans hn; omega
  have pos {i l : ℕ} (hil : i<l) :
      ((cellPlus N i ∩ cellPlus N l).card:ℝ)≤cellSieveCost N (l-i) := by
    let d := (l-i)*N
    have hd : 0<d := Nat.mul_pos (Nat.sub_pos_of_lt hil) hN
    have hb := (hpair N ((le_max_right ..).trans hn) d (i*N) hd (dvd_mul_of_dvd_right he.two_dvd _)).1
    apply le_trans _ hb
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun a => i*N+a)
    · intro a ha
      obtain ⟨ha₁,ha₂⟩ := mem_inter.mp ha
      obtain ⟨ha,hp⟩ := mem_filter.mp ha₁
      have heq : i*N+a+d=l*N+a := by
        dsimp only [d]; rw [Nat.sub_mul]; have := Nat.mul_le_mul_right N hil.le; omega
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.le_add_right ..,Nat.add_lt_add_left (mem_range.mp ha) _⟩,
        hp,heq.symm ▸ (mem_filter.mp ha₂).2⟩
    · intro a _ b _ hab
      exact Nat.add_left_cancel hab
  constructor
  · intro hne
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · rw [Nat.dist_eq_sub_of_le hlt.le]
      exact pos hlt
    · rw [Nat.dist_eq_sub_of_le_right hgt.le,inter_comm]
      exact pos hgt
  · let d := (j+k+1)*N
    have hb := (hpair N ((le_max_right ..).trans hn) d (j*N) (Nat.mul_pos (by omega) hN)
      (dvd_mul_of_dvd_right he.two_dvd _)).2
    apply le_trans _ hb
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun a => j*N+a)
    · intro a ha
      obtain ⟨h₁,h₂⟩ := mem_inter.mp ha
      obtain ⟨ha,hp⟩ := mem_filter.mp h₁
      have hd : d=j*N+(k+1)*N := by dsimp only [d]; ring
      have heq : d-(j*N+a)=(k+1)*N-a := by rw [hd]; omega
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.le_add_right ..,Nat.add_lt_add_left (mem_range.mp ha) _⟩,hp,
        heq.symm ▸ (mem_filter.mp h₂).2⟩
    · intro a _ b _ hab
      exact Nat.add_left_cancel hab


/-- Two cells share only a sieve-sized number of positive hits or of
opposite-sign hits. The latter estimate includes reflection in the same cell. -/
theorem eventually_cell_residue_overlap {η : ℝ} (hη : 0<η) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ j k : ℕ, j+k+1≤N →
      let B := 4114*(N:ℝ)*(Real.log N)^η/(Real.log N)^2
      (j≠k → ((cellPlus N j ∩ cellPlus N k).card:ℝ)≤B) ∧
        ((cellPlus N j ∩ cellMinus N k).card:ℝ)≤B := by
  filter_upwards [eventually_cell_residue_sieve,eventually_singular_le_log_rpow η hη,
    eventually_ge_atTop (1:ℕ)] with N hs hsing hN
  intro he j k hjk B
  have cost {d : ℕ} (hd : 0<d) (hdN : d≤N) : cellSieveCost N d≤B := by
    have hh := hsing (d*N) (Nat.mul_pos hd hN) (by rw [sq]; exact Nat.mul_le_mul_right N hdN)
    dsimp only [cellSieveCost,B]
    gcongr
  obtain ⟨hpp,hpm⟩ := hs he j k
  refine ⟨fun hne => (hpp hne).trans (cost ?_ ?_),hpm.trans (cost (by omega) hjk)⟩ <;>
    unfold Nat.dist <;> omega

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.cell_plus_card
#print axioms LiLiuRemoteSelberg.eventually_cell_residue_sieve
#print axioms LiLiuRemoteSelberg.eventually_cell_residue_overlap
