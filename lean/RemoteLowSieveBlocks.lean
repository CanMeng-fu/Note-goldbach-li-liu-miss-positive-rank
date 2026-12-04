import RemoteLowSieveCell
import RemoteLowPairMass

noncomputable section
open Finset ConditionalGoldbach Conjectures.Goldbach.ShiftPairSieve.Foundation

namespace LiLiuRemoteSelberg

def lowSieveBlockBound (N : ℕ) (T C : ℝ) (i ℓ : ℕ) : ℝ :=
  296208*C*(if i=0 then Real.sqrt ((N:ℝ)/T) else (Real.sqrt i)⁻¹)*(Real.sqrt ℓ)⁻¹

/-- This estimate permits independent further filtering in both signs and
every cell. Index zero uses the global lower cutoff T. -/
theorem low_sieve_block_bound :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ H : ℕ, H ≤ N/4 → Even N →
      ∀ (i ℓ : ℕ), i ≤ H → ℓ ∈ Icc 1 (2*H) →
      ∀ (T C : ℝ), 0 < T → CentralSelberg.singular (ℓ*N) ≤ C →
      ∀ g : ℕ → ℕ, (g=(fun n => n+ℓ*N) ∨ g=(fun n => ℓ*N-n)) →
      ∀ S : Finset ℕ, S ⊆ (Ico (i*N) ((i+1)*N)).filter (fun n => n.Prime ∧ (g n).Prime) →
      (∀ n ∈ S, T ≤ (n:ℝ) ∧ ((ℓ*N:ℕ):ℝ)/2 ≤ (g n:ℝ)) →
      (∑ n ∈ S, lowAmplitude n*lowAmplitude (g n)) ≤ lowSieveBlockBound N T C i ℓ := by
  obtain ⟨B,hB⟩ := low_sieve_cell
  refine ⟨max B 2,?_⟩
  intro N hN H hH he i ℓ hi hℓ T C hT hC g hg S hS hlow
  have hN2 := (le_max_right B 2).trans hN
  have hNp : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨hℓp,hℓH⟩ := mem_Icc.mp hℓ
  have hℓr : (0:ℝ) < ℓ := by exact_mod_cast hℓp
  have hCr : 0 ≤ C := by linarith only [hC, CentralSelberg.singular_one_le (ℓ*N)]
  have hpoly : i*N+N+ℓ*N ≤ N^6 := by
    have hh : i+1+ℓ ≤ N := by omega
    calc
      _ = (i+1+ℓ)*N := by ring
      _ ≤ N*N := Nat.mul_le_mul_right _ hh
      _ ≤ N^6 := by
        rw [←sq]
        exact Nat.pow_le_pow_right (by omega) (by decide)
  have ht := (hB N ((le_max_left ..).trans hN) hN2 (i*N) (ℓ*N)
    (Nat.mul_pos hℓp (by omega)) (dvd_mul_of_dvd_right (even_iff_two_dvd.mp he) _) hpoly g hg).2
  let u : ℝ := if i=0 then T else (i:ℝ)*N
  have hu : 0 < u := by
    dsimp only [u]
    split_ifs with h
    · exact hT
    · exact mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)) hNp
  have hv : 0 < ((ℓ*N:ℕ):ℝ)/2 := by push_cast; positivity
  have hraw := ht S (by simpa [Nat.add_mul] using hS) u (((ℓ*N:ℕ):ℝ)/2) hu hv (by
    intro n hn
    refine ⟨?_,(hlow n hn).2⟩
    dsimp only [u]
    split_ifs with h
    · exact (hlow n hn).1
    · exact_mod_cast (mem_Ico.mp (mem_filter.mp (hS hn)).1).1)
  have hnz := (Real.sqrt_pos.mpr hNp).ne'
  have hlz := (Real.sqrt_pos.mpr hℓr).ne'
  have htz := (Real.sqrt_pos.mpr hT).ne'
  have htwo : Real.sqrt 2 ≤ 2 := by
    nlinarith only [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  let R := if i=0 then Real.sqrt ((N:ℝ)/T) else (Real.sqrt i)⁻¹
  have hR : 0 ≤ R := by dsimp [R]; split <;> positivity
  calc
    _ = ∑ n ∈ S, mangoldt n*mangoldt (g n)/(Real.sqrt n*Real.sqrt (g n)) := by
      simp only [lowAmplitude,div_mul_div_comm]
    _ ≤ _ := hraw
    _ ≤ 148104*(N:ℝ)*C/(Real.sqrt u*Real.sqrt (((ℓ*N:ℕ):ℝ)/2)) := by gcongr
    _ = Real.sqrt 2 * (148104*C*R*(Real.sqrt ℓ)⁻¹) := by
      push_cast
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul hℓr.le]
      have hsN := Real.sq_sqrt hNp.le
      by_cases h : i=0
      · simp only [u,R,ite_eq_left h,Real.sqrt_div hNp.le]
        field_simp
        linear_combination -C*hsN
      · have hiz := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h) : 0 < (i:ℝ))).ne'
        simp only [u,R,ite_eq_right h,Real.sqrt_mul (Nat.cast_nonneg i)]
        field_simp
        linear_combination -C*hsN
    _ ≤ 2*(148104*C*R*(Real.sqrt ℓ)⁻¹) := mul_le_mul_of_nonneg_right htwo (by positivity)
    _ = _ := by unfold lowSieveBlockBound; dsimp only [R]; ring

theorem inv_sqrt_prefix (H : ℕ) :
    ∑ n ∈ Icc 1 H, (Real.sqrt n)⁻¹ ≤ 2*Real.sqrt H := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [sum_Icc_succ_top (by omega)]
    have h₁ := Real.sq_sqrt (Nat.cast_nonneg H : 0 ≤ (H:ℝ))
    have h₂ := Real.sq_sqrt (Nat.cast_nonneg (H+1) : 0 ≤ ((H+1:ℕ):ℝ))
    have hp : 0 < Real.sqrt ((H+1:ℕ):ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hinc : (Real.sqrt ((H+1:ℕ):ℝ))⁻¹ ≤
        2*(Real.sqrt ((H+1:ℕ):ℝ)-Real.sqrt H) := by
      rw [inv_eq_one_div,div_le_iff₀ hp]
      push_cast at h₂ ⊢
      nlinarith only [h₁,h₂,sq_nonneg (Real.sqrt ((H:ℝ)+1)-Real.sqrt H)]
    linarith only [ih,hinc]

/-- The factor two counts both signs. The shift sum includes all integers
through 2H, including both endpoint cells of the original cover. -/
theorem low_sieve_blocks_sum (N H : ℕ) (T C : ℝ) (hC : 0 ≤ C) :
    (∑ ℓ ∈ Icc 1 (2*H), ∑ i ∈ range (H+1), 2*lowSieveBlockBound N T C i ℓ) ≤
      4739328*C*((H:ℝ)+Real.sqrt ((N:ℝ)/T)*Real.sqrt H) := by
  let a := Real.sqrt ((N:ℝ)/T)
  let f (i : ℕ) := if i=0 then a else (Real.sqrt i)⁻¹
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hr : range (H+1) = insert 0 (Icc 1 H) := by
    ext n
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  have hf : (∑ i ∈ range (H+1), f i) ≤ a+2*Real.sqrt H := by
    rw [hr,sum_insert (by simp : 0 ∉ Icc 1 H)]
    apply add_le_add (by simp [f])
    apply le_trans _ (inv_sqrt_prefix H)
    apply sum_le_sum
    intro i hi
    simp [f,show i ≠ 0 by have := (mem_Icc.mp hi).1; omega]
  have hℓ : (∑ ℓ ∈ Icc 1 (2*H), (Real.sqrt ℓ)⁻¹) ≤ 4*Real.sqrt H := by
    apply (inv_sqrt_prefix _).trans
    push_cast
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
    have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    have ht : Real.sqrt 2 ≤ 2 := by nlinarith only [h,Real.sqrt_nonneg 2]
    nlinarith only [mul_le_mul_of_nonneg_right ht (Real.sqrt_nonneg (H:ℝ))]
  have hcoef : 0 ≤ 2*(296208*C) := by positivity
  calc
    _ = ∑ ℓ ∈ Icc 1 (2*H), (2*(296208*C)*(∑ i ∈ range (H+1), f i))*(Real.sqrt ℓ)⁻¹ := by
      apply sum_congr rfl
      intro ℓ _
      rw [mul_sum,sum_mul]
      apply sum_congr rfl
      intro i _
      dsimp only [lowSieveBlockBound,f,a]
      ring
    _ = (2*(296208*C)*(∑ i ∈ range (H+1), f i))*(∑ ℓ ∈ Icc 1 (2*H), (Real.sqrt ℓ)⁻¹) :=
      (mul_sum ..).symm
    _ ≤ (2*(296208*C)*(a+2*Real.sqrt H))*(4*Real.sqrt H) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hf hcoef) hℓ
        (sum_nonneg fun _ _ => by positivity) (by positivity)
    _ ≤ _ := by
      change _ ≤ 4739328*C*((H:ℝ)+a*Real.sqrt H)
      have hs := Real.sq_sqrt (Nat.cast_nonneg H : 0 ≤ (H:ℝ))
      calc
        _ = 4739328*C*(Real.sqrt H)^2+2369664*C*a*Real.sqrt H := by ring
        _ ≤ _ := by rw [hs]; nlinarith only [mul_nonneg (mul_nonneg hC ha) (Real.sqrt_nonneg (H:ℝ))]

/-- A cover can use its own filtered prime sets and both signs in any order. -/
theorem low_sieve_blocks_family :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ H : ℕ, H ≤ N/4 → Even N → ∀ T C : ℝ,
      0 < T → 0 ≤ C → (∀ ℓ ∈ Icc 1 (2*H), CentralSelberg.singular (ℓ*N) ≤ C) →
      ∀ (g : ℕ → Bool → ℕ → ℕ) (S : ℕ → ℕ → Bool → Finset ℕ),
        (∀ ℓ b, g ℓ b = (fun n => n+ℓ*N) ∨ g ℓ b = (fun n => ℓ*N-n)) →
        (∀ i ∈ range (H+1), ∀ ℓ ∈ Icc 1 (2*H), ∀ b,
          S i ℓ b ⊆ (Ico (i*N) (i*N+N)).filter (fun n => n.Prime ∧ (g ℓ b n).Prime)) →
        (∀ i ∈ range (H+1), ∀ ℓ ∈ Icc 1 (2*H), ∀ b, ∀ n ∈ S i ℓ b,
          T ≤ (n:ℝ) ∧ ((ℓ*N:ℕ):ℝ)/2 ≤ (g ℓ b n:ℝ)) →
        (∑ i ∈ range (H+1), ∑ ℓ ∈ Icc 1 (2*H), ∑ b : Bool, ∑ n ∈ S i ℓ b,
          lowAmplitude n*lowAmplitude (g ℓ b n)) ≤
          4739328*C*((H:ℝ)+Real.sqrt ((N:ℝ)/T)*Real.sqrt H) := by
  obtain ⟨N₀,h₀⟩ := low_sieve_block_bound
  refine ⟨N₀,?_⟩
  intro N hN H hH he T C hT hC hsig g S hg hS hlow
  rw [sum_comm]
  apply le_trans _ (low_sieve_blocks_sum N H T C hC)
  apply sum_le_sum
  intro ℓ hℓ
  apply sum_le_sum
  intro i hi
  have hb (b : Bool) := h₀ N hN H hH he i ℓ (Nat.le_of_lt_succ (mem_range.mp hi)) hℓ T C hT
    (hsig ℓ hℓ) (g ℓ b) (hg ℓ b) (S i ℓ b) (by simpa only [Nat.add_mul,one_mul] using hS i hi ℓ hℓ b)
    (hlow i hi ℓ hℓ b)
  simpa only [Fintype.sum_bool,two_mul] using add_le_add (hb true) (hb false)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.low_sieve_block_bound
#print axioms LiLiuRemoteSelberg.inv_sqrt_prefix
#print axioms LiLiuRemoteSelberg.low_sieve_blocks_sum
#print axioms LiLiuRemoteSelberg.low_sieve_blocks_family
