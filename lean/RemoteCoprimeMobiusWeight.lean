import RemoteMobiusImbalance
import Mathlib.Data.Nat.GCD.BigOperators

noncomputable section
open Finset ArithmeticFunction

namespace LiLiuRemoteSelberg

def coprimeMobius (g d : ℕ) : ℝ := if d.Coprime g then (moebius d:ℝ) else 0

theorem restricted_mobius_indicator {n : ℕ} (hn : 0<n) (g : ℕ) :
    (∑ d∈n.divisors,coprimeMobius g d)=0 ∨ (∑ d∈n.divisors,coprimeMobius g d)=1 := by
  classical
  let S := n.divisors.filter (fun d => d.Coprime g)
  let P := ∏ d∈S,d
  let k := Nat.gcd n P
  have hkn : k∣n := Nat.gcd_dvd_left .. 
  have hk : 0<k := Nat.gcd_pos_of_pos_left _ hn
  have hPg : P.Coprime g := Nat.Coprime.prod_left (fun _ hd => (mem_filter.mp hd).2)
  have hkg : k.Coprime g := hPg.coprime_dvd_left (Nat.gcd_dvd_right ..)
  have he : S=k.divisors := by
    ext d
    constructor
    · intro hd
      have hdP : d∣P := dvd_prod_of_mem _ hd
      exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd (Nat.mem_divisors.mp (mem_filter.mp hd).1).1 hdP,hk.ne'⟩
    · intro hd
      have hd' := (Nat.mem_divisors.mp hd).1
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd'.trans hkn,hn.ne'⟩,hkg.coprime_dvd_left hd'⟩
  have hu : (∑ d∈k.divisors,moebius d)=(if k=1 then 1 else 0 : ℤ) := by
    rw [←coe_mul_zeta_apply,moebius_mul_coe_zeta,ArithmeticFunction.one_apply]
  simp only [coprimeMobius,←sum_filter]; change (∑ d∈S,(moebius d:ℝ))=0 ∨ (∑ d∈S,(moebius d:ℝ))=1
  rw [he]
  by_cases h : k=1
  · right; simp only [h,ite_true] at hu ⊢; exact_mod_cast hu
  · left; simp only [h,ite_false] at hu; exact_mod_cast hu

theorem prefix_multiples {d : ℕ} (hd : 0<d) (Y : ℕ) :
    (Icc 1 Y).filter (fun n => d∣n)=(Icc 1 (Y/d)).image (fun k => d*k) := by
    ext n
    constructor
    · intro hn
      obtain ⟨hi,k,rfl⟩ := mem_filter.mp hn
      have hk : 1≤k := by by_contra! hz; simp [show k=0 by omega] at hi
      exact mem_image.mpr ⟨k,mem_Icc.mpr ⟨hk,(Nat.le_div_iff_mul_le hd).mpr (by simpa [Nat.mul_comm] using (mem_Icc.mp hi).2)⟩,rfl⟩
    · intro hn
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
      obtain ⟨hk0,hkY⟩ := mem_Icc.mp hk
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hd hk0,by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hd).mp hkY⟩,dvd_mul_right ..⟩

theorem prefix_multiple_count {d : ℕ} (hd : 0<d) (Y : ℕ) :
    ((Icc 1 Y).filter (fun n => d∣n)).card=Y/d := by
  rw [prefix_multiples hd,card_image_of_injective _ (fun i j h => Nat.eq_of_mul_eq_mul_left hd h)]; simp

theorem restricted_mobius_harmonic_bound (g Y : ℕ) :
    |∑ d∈Icc 1 Y,coprimeMobius g d/(d:ℝ)|≤2 := by
  by_cases hy : Y=0
  · simp [hy]
  have hY : (0:ℝ)<Y := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hy)
  let S := Icc 1 Y
  let m := coprimeMobius g
  let row (n : ℕ) := ∑ d∈S,if d∣n then m d else 0
  have hr (n : ℕ) (hn : n∈S) : |row n|≤1 := by
    have hn0 : 0<n := (mem_Icc.mp hn).1
    have heq : S.filter (fun d => d∣n)=n.divisors := by
      ext d; simp only [S,mem_filter,mem_Icc,Nat.mem_divisors]
      exact ⟨fun h => ⟨h.2,hn0.ne'⟩,fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hn0,(Nat.le_of_dvd hn0 h.1).trans (mem_Icc.mp hn).2⟩,h.1⟩⟩
    dsimp only [row]; rw [←sum_filter,heq]
    rcases restricted_mobius_indicator hn0 g with h|h <;> simp [m,h]
  have hfloor : (∑ d∈S,m d*((Y/d:ℕ):ℝ))=∑ n∈S,row n := by
    dsimp only [row]; rw [sum_comm]
    apply sum_congr rfl fun d hd => ?_
    rw [←sum_filter,sum_const,nsmul_eq_mul,prefix_multiple_count (mem_Icc.mp hd).1]; ring
  have hF : |∑ d∈S,m d*((Y/d:ℕ):ℝ)|≤Y := by
    rw [hfloor]
    apply (abs_sum_le_sum_abs ..).trans ((sum_le_sum hr).trans_eq ?_)
    simp [S]
  have herr (d : ℕ) (hd : d∈S) : |m d*((Y:ℝ)/d)-m d*((Y/d:ℕ):ℝ)|≤1 := by
    have hd0 := (mem_Icc.mp hd).1
    have hd' : (0:ℝ)<d := Nat.cast_pos.mpr hd0
    have hlow : ((Y/d:ℕ):ℝ)≤(Y:ℝ)/d := (le_div_iff₀ hd').mpr (by exact_mod_cast Nat.div_mul_le_self Y d)
    have hhi : (Y:ℝ)/d<((Y/d:ℕ):ℝ)+1 := (div_lt_iff₀ hd').mpr (by rw [mul_comm]; exact_mod_cast Nat.lt_mul_div_succ Y hd0)
    have hm : |m d|≤1 := by
      dsimp only [m,coprimeMobius]; split_ifs
      · exact_mod_cast abs_moebius_le_one (n:=d)
      · norm_num
    rw [←mul_sub,abs_mul,abs_of_nonneg (sub_nonneg.mpr hlow)]
    exact (mul_le_of_le_one_left (sub_nonneg.mpr hlow) hm).trans (by linarith only [hhi])
  have hE : |(∑ d∈S,m d*((Y:ℝ)/d)) - ∑ d∈S,m d*((Y/d:ℕ):ℝ)|≤Y := by
    rw [←sum_sub_distrib]; apply (abs_sum_le_sum_abs ..).trans ((sum_le_sum herr).trans_eq ?_); simp [S]
  have hmul : (∑ d∈S,m d*((Y:ℝ)/d))=(∑ d∈S,m d/(d:ℝ))*(Y:ℝ) := by rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring
  have h := abs_add_le ((∑ d∈S,m d*((Y:ℝ)/d)) - ∑ d∈S,m d*((Y/d:ℕ):ℝ)) (∑ d∈S,m d*((Y/d:ℕ):ℝ))
  rw [sub_add_cancel,hmul,abs_mul,abs_of_pos hY] at h
  rw [hmul] at hE
  change |∑ d∈S,m d/(d:ℝ)|≤2
  apply (mul_le_mul_iff_left₀ hY).mp
  linarith only [h,hF,hE]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.restricted_mobius_indicator
#print axioms LiLiuRemoteSelberg.prefix_multiple_count
#print axioms LiLiuRemoteSelberg.restricted_mobius_harmonic_bound
