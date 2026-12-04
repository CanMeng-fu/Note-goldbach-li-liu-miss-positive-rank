import RemoteMellinProgressionMean
import RemoteFactorRectangles

noncomputable section
open Finset ArithmeticFunction MeasureTheory Complex

namespace LiLiuRemoteSelberg

theorem bounded_numerator_log (R U V n : ℕ) : |boundedFactorNumerator R U V n|≤(R:ℝ)*Real.log n := by
  have hmu (i : ℕ) : |truncatedMobius R i|≤(R:ℝ) := by
    unfold truncatedMobius
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum (g:=fun _ => (1:ℝ)) fun d _ => ?_).trans_eq
    · simp
    rw [abs_mul]
    have hh : |(moebius d:ℝ)|≤1 := by exact_mod_cast abs_moebius_le_one (n:=d)
    by_cases h : d∣i <;> simp [divisorFlag,h,hh]
  have hbound (i j : ℕ) : |boundedPair R U V i j|≤(R:ℝ)*vonMangoldt j := by
    unfold boundedPair; split_ifs
    · rw [abs_mul,abs_of_nonneg vonMangoldt_nonneg]; exact mul_le_mul_of_nonneg_right (hmu i) vonMangoldt_nonneg
    · simp; positivity
  rw [boundedFactorNumerator,Nat.sum_divisorsAntidiagonal' (f:=boundedPair R U V)]
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (fun j _ => hbound (n/j) j)).trans_eq
  rw [←mul_sum,vonMangoldt_sum]

theorem progression_product_count {N B : ℕ} [NeZero N] (a : ZMod N) (S : Finset ℕ)
    (hS : ∀ n∈S,n≤B ∧ (n:ZMod N)=a) : S.card≤B/N+1 := by
  apply (card_le_card_of_injOn (s:=S) (t:=range (B/N+1)) (fun n => n/N) ?_ ?_).trans_eq (card_range _)
  · intro n hn; exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hS n hn).1))
  · intro n hn m hm h
    have hr := (ZMod.natCast_eq_natCast_iff' n m N).mp ((hS n hn).2.trans (hS m hm).2.symm)
    change n/N = m/N at h
    have hn' := Nat.mod_add_div n N
    rw [hr,h] at hn'; exact hn'.symm.trans (Nat.mod_add_div m N)

theorem bounded_progression_mean {N B : ℕ} [NeZero N] (hB : 0<B) (a : ZMod N) (S : Finset ℕ)
    (hS : ∀ n∈S,0<n ∧ n≤B ∧ (n:ZMod N)=a) (R U V : ℕ) {c H : ℝ} (hc : 0≤c) (hH : 0≤H) (v : ℝ) :
    (∫ t in (0:ℝ)..H, ‖∑ n∈S,(boundedFactorNumerator R U V n:ℂ)*((n:ℂ)^(c+((v+t:ℝ):ℂ)*I))⁻¹‖^2) ≤
      (H+4*(1+Real.log S.card)/((N:ℝ)/B))*((B/N+1:ℕ):ℝ)*((R:ℝ)*Real.log B)^2 := by
  have hN : (0:ℝ)<N := Nat.cast_pos.mpr (NeZero.pos N)
  have hcoef (n : ℕ) (hn : n∈S) : ‖(boundedFactorNumerator R U V n:ℂ)*((n:ℂ)^(c+(v:ℂ)*I))⁻¹‖≤(R:ℝ)*Real.log B := by
    have hn0 : (0:ℝ)<n := Nat.cast_pos.mpr (hS n hn).1
    have hnorm : ‖(n:ℂ)^(c+(v:ℂ)*I)‖=(n:ℝ)^c := by
      have hh := Complex.norm_cpow_eq_rpow_re_of_pos hn0 (c+(v:ℂ)*I)
      simpa using hh
    have hpow : 1≤(n:ℝ)^c := Real.one_le_rpow (by exact_mod_cast (hS n hn).1) hc
    rw [norm_mul,norm_inv,hnorm,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (inv_le_one_of_one_le₀ hpow)).trans
      ((bounded_numerator_log R U V n).trans (mul_le_mul_of_nonneg_left
        (Real.log_le_log hn0 (Nat.cast_le.mpr (hS n hn).2.1)) (Nat.cast_nonneg _)))
  have h := progression_mellin_mean hB a S hS (fun n => (boundedFactorNumerator R U V n:ℂ)) c v hH
  apply h.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity [Real.log_natCast_nonneg S.card])
  apply (sum_le_sum (g:=fun _ => ((R:ℝ)*Real.log B)^2) fun n hn => pow_le_pow_left₀ (norm_nonneg _) (hcoef n hn) 2).trans
  simp only [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (progression_product_count a S (fun n hn => (hS n hn).2))) (sq_nonneg _)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.bounded_numerator_log
#print axioms LiLiuRemoteSelberg.bounded_progression_mean
