import RemoteVaughanPrefix
import RemoteCutDivisorPrefix

noncomputable section
open Finset ArithmeticFunction

namespace LiLiuRemoteSelberg

def vaughanColumn (R b n : ℕ) : ℝ :=
  if b∣n ∧ R<n/b then truncatedMobius R (n/b)*vonMangoldt b/Real.log n else 0

theorem vaughan_factor_columns {R : ℕ} (hr : 1≤R) (n : ℕ) :
    highVaughan R n/Real.log n=∑ b∈n.divisors.filter (fun b => R<b),vaughanColumn R b n := by
  rw [high_vaughan_factorization hr,Nat.sum_divisorsAntidiagonal' (f:=fun a b => if R<a ∧ R<b then truncatedMobius R a*vonMangoldt b else 0),sum_div,sum_filter]
  apply sum_congr rfl fun b hb => ?_
  have hd := (Nat.mem_divisors.mp hb).1
  by_cases ha : R<n/b <;> by_cases h : R<b <;> simp [vaughanColumn,hd,ha,h]

private theorem column_divisor_expansion {b : ℕ} (hb : 0<b) (R n : ℕ) :
    vaughanColumn R b n=∑ d∈Icc 1 R,(moebius d:ℝ)*vonMangoldt b*(cutDivisorFlag (b*d) (R*b) n/Real.log n) := by
  by_cases h : b∣n
  · have hmul := Nat.div_mul_cancel h
    have he : R<n/b ↔ R*b<n := by rw [←hmul]; simp [Nat.mul_div_cancel _ hb,hb]
    have hv (d : ℕ) : d∣n/b ↔ b*d∣n := by simpa [Nat.mul_comm] using (Nat.dvd_div_iff_mul_dvd (a:=d) h)
    by_cases hcut : R<n/b
    · simp only [vaughanColumn,h,hcut,and_self,ite_true,truncatedMobius,sum_mul,sum_div,
        cutDivisorFlag,ite_eq_left (he.mp hcut)]
      apply sum_congr rfl fun d _ => ?_
      simp only [divisorFlag,hv]; ring
    · simp [vaughanColumn,hcut,cutDivisorFlag,mt he.mpr hcut]
  · have hn (d : ℕ) : ¬b*d∣n := fun hd => h ((dvd_mul_right b d).trans hd)
    simp [vaughanColumn,h,cutDivisorFlag,divisorFlag,hn]

/-- Removing a selected set of second factors costs only its total Mangoldt
mass times the small Möbius cutoff. The factors may be chosen per short row. -/
theorem vaughan_columns_prefix {N p : ℕ} (hcop : p.Coprime N) (hshort : 2*p<N) (hN : 4≤N)
    (R J : ℕ) (E : Finset ℕ) (hE : ∀ b∈E,0<b) :
    |∑ j∈Icc 1 J,((∑ b∈E,vaughanColumn R b (j*N+p))-(∑ b∈E,vaughanColumn R b (j*N-p)))|≤
      (R:ℝ)*(4/Real.log (N-p:ℕ))*(∑ b∈E,vonMangoldt b) := by
  let P := reflectedPrefixMap N p J
  let W := 4/Real.log (N-p:ℕ)
  have hW : 0≤W := div_nonneg (by norm_num) (Real.log_natCast_nonneg _)
  have hh (b : ℕ) (hb : 0<b) : |P (vaughanColumn R b)|≤(R:ℝ)*W*vonMangoldt b := by
    let f (d n : ℕ) := cutDivisorFlag (b*d) (R*b) n/Real.log n
    have he : vaughanColumn R b=∑ d∈Icc 1 R,((moebius d:ℝ)*vonMangoldt b) • f d := by
      funext n; simpa [f,Finset.sum_apply] using column_divisor_expansion hb R n
    rw [he,map_sum]
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum (g:=fun _ => W*vonMangoldt b) fun d hd => ?_).trans_eq
    · simp; ring
    have hm : |(moebius d:ℝ)|≤1 := by exact_mod_cast abs_moebius_le_one (n:=d)
    have hpre : |P (f d)|≤W := cut_divisor_inverse_log (Nat.mul_pos hb (mem_Icc.mp hd).1) hcop hshort hN _ _
    rw [map_smul,smul_eq_mul,abs_mul,abs_mul,abs_of_nonneg vonMangoldt_nonneg]
    exact (mul_le_mul (mul_le_of_le_one_left vonMangoldt_nonneg hm) hpre (abs_nonneg _) vonMangoldt_nonneg).trans_eq (mul_comm ..)
  have hid : (fun n => ∑ b∈E,vaughanColumn R b n)=∑ b∈E,vaughanColumn R b := by funext n; simp [Finset.sum_apply]
  change |P (fun n => ∑ b∈E,vaughanColumn R b n)|≤_
  rw [hid,map_sum]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun b hb => hh b (hE b hb))).trans_eq (mul_sum ..).symm)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.vaughan_factor_columns
#print axioms LiLiuRemoteSelberg.vaughan_columns_prefix
