import RemoteVaughanColumn

noncomputable section
open Finset ArithmeticFunction

namespace LiLiuRemoteSelberg

def cutFactorColumn (R U b n : ℕ) : ℝ :=
  if b∣n ∧ U<n/b then truncatedMobius R (n/b)*vonMangoldt b/Real.log n else 0

private theorem cut_column_divisor_expansion {b : ℕ} (hb : 0<b) (R U n : ℕ) :
    cutFactorColumn R U b n=∑ d∈Icc 1 R,(moebius d:ℝ)*vonMangoldt b*(cutDivisorFlag (b*d) (U*b) n/Real.log n) := by
  by_cases h : b∣n
  · have hmul := Nat.div_mul_cancel h
    have he : U<n/b ↔ U*b<n := by rw [←hmul]; simp [Nat.mul_div_cancel _ hb,hb]
    have hv (d : ℕ) : d∣n/b ↔ b*d∣n := by simpa [Nat.mul_comm] using (Nat.dvd_div_iff_mul_dvd (a:=d) h)
    by_cases hcut : U<n/b
    · simp only [cutFactorColumn,h,hcut,and_self,ite_true,truncatedMobius,sum_mul,sum_div,
        cutDivisorFlag,ite_eq_left (he.mp hcut)]
      apply sum_congr rfl fun d _ => ?_
      simp only [divisorFlag,hv]; ring
    · simp [cutFactorColumn,hcut,cutDivisorFlag,mt he.mpr hcut]
  · have hn (d : ℕ) : ¬b*d∣n := fun hd => h ((dvd_mul_right b d).trans hd)
    simp [cutFactorColumn,h,cutDivisorFlag,divisorFlag,hn]

theorem cut_factor_column_prefix {N p b : ℕ} (hcop : p.Coprime N) (hshort : 2*p<N) (hN : 4≤N)
    (hb : 0<b) (R U J : ℕ) :
    |∑ j∈Icc 1 J,(cutFactorColumn R U b (j*N+p)-cutFactorColumn R U b (j*N-p))|≤
      (R:ℝ)*(4/Real.log (N-p:ℕ))*vonMangoldt b := by
  let P := reflectedPrefixMap N p J
  let W := 4/Real.log (N-p:ℕ)
  have hW : 0≤W := div_nonneg (by norm_num) (Real.log_natCast_nonneg _)
  change |P (cutFactorColumn R U b)|≤_
  let f (d n : ℕ) := cutDivisorFlag (b*d) (U*b) n/Real.log n
  have he : cutFactorColumn R U b=∑ d∈Icc 1 R,((moebius d:ℝ)*vonMangoldt b) • f d := by
    funext n; simpa [f,Finset.sum_apply] using cut_column_divisor_expansion hb R U n
  rw [he,map_sum]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (g:=fun _ => W*vonMangoldt b) fun d hd => ?_).trans_eq
  · simp; ring
  have hm : |(moebius d:ℝ)|≤1 := by exact_mod_cast abs_moebius_le_one (n:=d)
  have hpre : |P (f d)|≤W := cut_divisor_inverse_log (Nat.mul_pos hb (mem_Icc.mp hd).1) hcop hshort hN _ _
  rw [map_smul,smul_eq_mul,abs_mul,abs_mul,abs_of_nonneg vonMangoldt_nonneg]
  exact (mul_le_mul (mul_le_of_le_one_left vonMangoldt_nonneg hm) hpre (abs_nonneg _) vonMangoldt_nonneg).trans_eq (mul_comm ..)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.cut_factor_column_prefix
