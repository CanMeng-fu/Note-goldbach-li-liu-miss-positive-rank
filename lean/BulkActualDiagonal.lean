import BulkMinorOddEnergy
import CentralOddMass

noncomputable section
open Filter Finset BulkCircle GoldbachMajorArc LiLiuPositiveRank ArithmeticFunction
namespace LiLiuBulkMass

/-- The unnormalized coprime single-prime-power diagonal on the very same block
as the minor-arc form. The factor 1/N is restored in physical samples. -/
def blockDiagonal (N : ℕ) :=
  let x := 9*N/10
  let s := start x (N+1)
  ∑ p∈(range N).filter (fun p => p.Coprime N ∧ s < p ∧ p ≤ s+length x+1),vonMangoldt p^2

/-- A fixed plateau inside the original short block already supplies an
N log N term on the diagonal, before normalization, for all large N. -/
theorem eventually_block_diagonal :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)*Real.log N/512 ≤ blockDiagonal N := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [LiLiuCentralOddMass.eventually_prime_cell_mass,hl.eventually_ge_atTop 2,
    eventually_ge_atTop (10000:ℕ)] with N h lN hn
  let k := max 1 ⌊(Real.log N)^2⌋₊
  change (2:ℝ)≤Real.log N at lN
  have h4 : (4:ℝ)≤(Real.log N)^2 := by nlinarith only [sq_nonneg (Real.log N-2),lN]
  have hk : 4≤k := (Nat.le_floor (by simpa using h4)).trans (le_max_right ..)
  let i : Fin (2*4) := ⟨7,by decide⟩
  have raw := h 4 (by decide) hk i
  have np : 0<(N:ℝ) := Nat.cast_pos.mpr (by omega)
  have lo := (le_div_iff₀ np).mp raw
  norm_num [mirrorWidth] at lo
  let x := 9*N/10
  let s := start x (N+1)
  let T := (range N).filter (fun p => p.Coprime N ∧ s < p ∧ p ≤ s+length x+1)
  have subset : mirrorPrimeCell N 4 i ⊆ T := by
    intro p hp
    obtain ⟨hpn,pp,pc,pl,pr⟩ := mem_filter.mp hp
    norm_num [mirrorStart,mirrorWidth,i] at pl pr
    have l := (lt_div_iff₀ np).mp pl
    have r := (div_le_iff₀ np).mp pr
    have nl : 125*N<256*p := by exact_mod_cast (show 125*(N:ℝ)<256*p by linarith only [l])
    have nr : 256*p≤127*N := by exact_mod_cast (show 256*(p:ℝ)≤127*N by linarith only [r])
    refine mem_filter.mpr ⟨hpn,pc,?_,?_⟩ <;> dsimp [s,start,length,x] <;> omega
  have squares : (∑ p∈mirrorPrimeCell N 4 i,Real.log (p:ℝ)^2) ≤ blockDiagonal N := calc
    _ = ∑ p∈mirrorPrimeCell N 4 i,vonMangoldt p^2 :=
      sum_congr rfl fun p hp => by rw [vonMangoldt_apply_prime (mem_filter.mp hp).2.1]
    _ ≤ ∑ p∈T,vonMangoldt p^2 := sum_le_sum_of_subset_of_nonneg subset (fun _ _ _ => sq_nonneg _)
  linarith only [lo,squares]

/-- The guaranteed signed excess is asymptotically smaller than the single
sample diagonal being subtracted in the frozen character form. -/
theorem eventually_minor_floor_vs_diagonal (c : ℝ) (hc : 0<c) :
    ∀ᶠ N : ℕ in atTop, (N:ℝ)/147456 < c*blockDiagonal N := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_block_diagonal,hl.eventually_ge_atTop (1/c),eventually_ge_atTop (1:ℕ)] with N diag hL hn
  change 1/c≤Real.log N at hL
  have hcL := (div_le_iff₀ hc).mp hL
  have np : 0<(N:ℝ) := Nat.cast_pos.mpr hn
  nlinarith only [mul_le_mul_of_nonneg_left diag hc.le,mul_le_mul_of_nonneg_left hcL np.le,np]

end LiLiuBulkMass
#print axioms LiLiuBulkMass.eventually_block_diagonal
#print axioms LiLiuBulkMass.eventually_minor_floor_vs_diagonal
