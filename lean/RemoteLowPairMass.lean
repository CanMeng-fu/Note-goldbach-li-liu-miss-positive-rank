import RemoteLowCongruence
import RemoteLowPrimeMass

noncomputable section
open Finset ConditionalGoldbach

namespace LiLiuRemoteSelberg

def lowAmplitude (n : ℕ) := mangoldt n / Real.sqrt n

theorem lowAmplitude_nonneg (n : ℕ) : 0 ≤ lowAmplitude n :=
  div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)

/-- Absolute scalar weight of all distinct equal or opposite residues up to
H*N, with each unordered pair counted once. No primality of N is needed. -/
theorem low_pair_mass_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {N H : ℕ}, 0 < N → 0 < H →
      (∑ n ∈ Icc 1 (H*N), ∑ m ∈ lowPartners N H n, lowAmplitude n * lowAmplitude m) ≤
        C*((H:ℝ)+1)*Real.sqrt H*Real.log ((H:ℝ)*N) := by
  obtain ⟨B,hB,hweighted⟩ := exists_mangoldt_sqrt_prefix_bound
  refine ⟨4*B,by positivity,?_⟩
  intro N H hN hH
  let M := H*N
  have hm : 0 < M := Nat.mul_pos hH hN
  have hnR : 0 < (N:ℝ) := by exact_mod_cast hN
  have hM : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1 ≤ M from hm)
  have hlog := Real.log_nonneg hM
  let b := 2*Real.log M/Real.sqrt N
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have bound {n m : ℕ} (hm' : m ∈ lowPartners N H n) : lowAmplitude m ≤ b := by
    obtain ⟨hi,_⟩ := mem_filter.mp hm'
    have hI := mem_Ioc.mp hi
    have hm0 : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hmn : (m:ℝ) ≤ M := by exact_mod_cast hI.2
    have hΛ : mangoldt m ≤ Real.log M :=
      ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log hm0 hmn)
    have hcmp : (N:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast modulus_le_twice_partner hm'
    have hroot : Real.sqrt N ≤ 2*Real.sqrt m := by
      have hn₂ := Real.sq_sqrt hnR.le
      have hm₂ := Real.sq_sqrt hm0.le
      nlinarith only [hcmp,hn₂,hm₂,hm0,Real.sqrt_nonneg (m:ℝ),Real.sqrt_nonneg (N:ℝ)]
    apply (div_le_div_iff₀ (Real.sqrt_pos.mpr hm0) (Real.sqrt_pos.mpr hnR)).mpr
    calc
      _ ≤ Real.log M*Real.sqrt N := mul_le_mul_of_nonneg_right hΛ (Real.sqrt_nonneg _)
      _ ≤ Real.log M*(2*Real.sqrt m) := mul_le_mul_of_nonneg_left hroot hlog
      _ = _ := by ring
  have hrow (n : ℕ) : (∑ m ∈ lowPartners N H n, lowAmplitude n*lowAmplitude m) ≤
      lowAmplitude n*(2*((H:ℝ)+1)*b) := by
    rw [←mul_sum]
    apply mul_le_mul_of_nonneg_left _ (lowAmplitude_nonneg _)
    calc
      _ ≤ ∑ _m ∈ lowPartners N H n, b := sum_le_sum fun _ hm' => bound hm'
      _ = ((lowPartners N H n).card:ℝ)*b := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast lowPartners_card_le (H:=H) (n:=n) hN) hb
  calc
    _ ≤ ∑ n ∈ Icc 1 M, lowAmplitude n*(2*((H:ℝ)+1)*b) := sum_le_sum fun n _ => hrow n
    _ ≤ (B*Real.sqrt M)*(2*((H:ℝ)+1)*b) := by
      rw [←sum_mul]
      exact mul_le_mul_of_nonneg_right (hweighted M hm) (by positivity)
    _ = _ := by
      dsimp only [M,b]
      push_cast
      rw [Real.sqrt_mul (Nat.cast_nonneg _)]
      field_simp [(Real.sqrt_pos.mpr hnR).ne']
      ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.low_pair_mass_le
