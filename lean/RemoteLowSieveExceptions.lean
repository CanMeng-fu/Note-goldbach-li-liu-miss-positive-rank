import RemoteLowPrimePowerWeight

noncomputable section
open Finset ConditionalGoldbach

namespace LiLiuRemoteSelberg

/-- The lower partners of a fixed upper index also occupy at most two
residue classes in each quotient block. -/
theorem low_back_partners_card_le {N H : ℕ} (hN : 0 < N) (m : ℕ) :
    ((Icc 1 (H*N)).filter (fun n => m ∈ lowPartners N H n)).card ≤ 2*(H+1) := by
  classical
  let S := (Icc 1 (H*N)).filter (fun n => m ∈ lowPartners N H n)
  let f (n : ℕ) := (n/N, decide (m%N=n%N))
  let U := range (H+1) ×ˢ (univ : Finset Bool)
  have hmap : Set.MapsTo f (S : Set ℕ) (U : Set (ℕ × Bool)) := by
    intro n hn
    have hle := (mem_Icc.mp (mem_filter.mp hn).1).2
    have hh := Nat.div_le_div_right (c:=N) hle
    rw [Nat.mul_div_cancel _ hN] at hh
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hh),mem_univ _⟩
  have hinj : (S : Set ℕ).InjOn f := by
    intro a ha b hb he
    have hq : a/N=b/N := congrArg Prod.fst he
    have hiff : (m%N=a%N) ↔ (m%N=b%N) := by
      have := congrArg Prod.snd he
      simpa only [f,decide_eq_decide] using this
    have hmod : a%N=b%N := by
      by_cases h : m%N=a%N
      · exact h.symm.trans (hiff.mp h)
      · have h₁ := (mem_filter.mp (mem_filter.mp ha).2).2.resolve_left h
        have h₂ := (mem_filter.mp (mem_filter.mp hb).2).2.resolve_left (fun he => h (hiff.mpr he))
        exact Nat.ModEq.add_left_cancel' m (show (m+a)%N=(m+b)%N from h₁.trans h₂.symm)
    exact (Nat.mod_add_div a N).symm.trans (by rw [hq,hmod,Nat.mod_add_div])
  change S.card ≤ 2*(H+1)
  simpa [U,mul_comm] using card_le_card_of_injOn f hmap hinj

private theorem back_mass {N H : ℕ} (hN : 0 < N) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ n ∈ Icc 1 (H*N), ∑ m ∈ lowPartners N H n, f m) ≤
      (2*((H:ℝ)+1))*(∑ m ∈ Icc 1 (H*N), f m) := by
  classical
  let S := Icc 1 (H*N)
  have he (n : ℕ) : (∑ m ∈ lowPartners N H n, f m) =
      ∑ m ∈ S, if m ∈ lowPartners N H n then f m else 0 := by
    rw [← sum_filter]
    congr 1
    ext m
    simp only [mem_filter,iff_and_self]
    intro hm
    have hh := mem_Ioc.mp (mem_filter.mp hm).1
    exact mem_Icc.mpr ⟨by omega,hh.2⟩
  simp_rw [he]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro m _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hf m)
  exact_mod_cast low_back_partners_card_le (H:=H) hN m

private theorem front_mass {N H : ℕ} (hN : 0 < N) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ n ∈ Icc 1 (H*N), ∑ _m ∈ lowPartners N H n, f n) ≤
      (2*((H:ℝ)+1))*(∑ n ∈ Icc 1 (H*N), f n) := by
  classical
  rw [mul_sum]
  refine sum_le_sum fun n _ => ?_
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hf n)
  exact_mod_cast lowPartners_card_le (H:=H) (n:=n) hN

theorem low_sieve_exceptions_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {N H : ℕ}, 0 < N → 0 < H → ∀ {T : ℝ}, 1 ≤ T →
      (∑ n ∈ Icc 1 (H*N), ∑ m ∈ (lowPartners N H n).filter
        (fun m => (n:ℝ) < T ∨ ¬n.Prime ∨ ¬m.Prime), lowAmplitude n*lowAmplitude m) ≤
      C*(((H:ℝ)+1)*Real.log ((H:ℝ)*N)*Real.sqrt (T/N) +
        ((H:ℝ)+1)*(1+Real.log ((H:ℝ)*N))^2/Real.sqrt T) := by
  classical
  let B := 2*(Real.log 4+4)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨4*B+32,by positivity,?_⟩
  intro N H hN hH T hT
  let M := H*N
  let S := Icc 1 M
  let L := Real.log M
  let V := (H:ℝ)+1
  let b := 2*L/Real.sqrt N
  let d := L/Real.sqrt T
  let f (n : ℕ) := if (n:ℝ) < T then lowAmplitude n*b else 0
  let g (n : ℕ) := if ¬n.Prime then lowAmplitude n*d else 0
  have hnR : 0 < (N:ℝ) := by exact_mod_cast hN
  have hM : 1 ≤ M := Nat.mul_pos hH hN
  have hL : 0 ≤ L := Real.log_natCast_nonneg _
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hTp := zero_lt_one.trans_le hT
  have ht := Real.sqrt_pos.mpr hTp
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hf (n : ℕ) : 0 ≤ f n := by dsimp [f]; split_ifs <;> positivity [lowAmplitude_nonneg n]
  have hg (n : ℕ) : 0 ≤ g n := by dsimp [g]; split_ifs <;> positivity [lowAmplitude_nonneg n]
  have hlog {n : ℕ} (hn : n ∈ S) : mangoldt n ≤ L :=
    ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log
      (Nat.cast_pos.mpr (mem_Icc.mp hn).1) (Nat.cast_le.mpr (mem_Icc.mp hn).2))
  have hsmall {n m : ℕ} (hm : m ∈ lowPartners N H n) : lowAmplitude m ≤ b := by
    have hi := mem_Ioc.mp (mem_filter.mp hm).1
    have hm' : m ∈ S := mem_Icc.mpr ⟨by omega,hi.2⟩
    have hcmp : (N:ℝ) ≤ 2*m := by exact_mod_cast modulus_le_twice_partner hm
    have hroot : Real.sqrt N ≤ 2*Real.sqrt m := by
      nlinarith only [hcmp,Real.sq_sqrt (Nat.cast_nonneg N),Real.sq_sqrt (Nat.cast_nonneg m),
        Real.sqrt_nonneg (N:ℝ),Real.sqrt_nonneg (m:ℝ),(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
    apply (div_le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega : 0 < m)))
      (Real.sqrt_pos.mpr hnR)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right (hlog hm') (Real.sqrt_nonneg (N:ℝ)),
      mul_le_mul_of_nonneg_left hroot hL]
  have hbig {n : ℕ} (hn : n ∈ S) (h : T ≤ n) : lowAmplitude n ≤ d :=
    div_le_div₀ hL (hlog hn) ht (Real.sqrt_le_sqrt h)
  have hterm (n : ℕ) (hn : n ∈ S) (m : ℕ) (hm : m ∈ lowPartners N H n) :
      (if (n:ℝ) < T ∨ ¬n.Prime ∨ ¬m.Prime then lowAmplitude n*lowAmplitude m else 0)
        ≤ f n + g n + g m := by
    have hi := mem_Ioc.mp (mem_filter.mp hm).1
    have hm' : m ∈ S := mem_Icc.mpr ⟨by omega,hi.2⟩
    by_cases h : (n:ℝ) < T
    · have hh : lowAmplitude n*lowAmplitude m ≤ f n := by
        simpa only [f,h,ite_true] using mul_le_mul_of_nonneg_left (hsmall hm) (lowAmplitude_nonneg n)
      simp only [h,true_or,ite_true]
      linarith only [hh,hg n,hg m]
    · have hnT := le_of_not_gt h
      have hmT := hnT.trans (Nat.cast_le.mpr hi.1.le)
      by_cases hp : n.Prime
      · by_cases hq : m.Prime
        · simp only [h,hp,hq,not_true_eq_false,false_or,ite_false]
          linarith only [hf n,hg n,hg m]
        · have hh := mul_le_mul_of_nonneg_right (hbig hn hnT) (lowAmplitude_nonneg m)
          simp only [hq,not_false_eq_true,or_true,ite_true]
          have he : g m=lowAmplitude m*d := ite_eq_left hq
          linarith only [hh,he,hf n,hg n]
      · have hh := mul_le_mul_of_nonneg_left (hbig hm' hmT) (lowAmplitude_nonneg n)
        simp only [hp,not_false_eq_true,true_or,or_true,ite_true]
        have he : g n=lowAmplitude n*d := ite_eq_left hp
        linarith only [hh,he,hf n,hg m]
  have hfs : (∑ n ∈ S, f n) ≤ B*Real.sqrt T*b := by
    simp only [f,← sum_filter,←sum_mul]
    apply mul_le_mul_of_nonneg_right _ hb
    have hflo : 1 ≤ ⌊T⌋₊ := Nat.le_floor hT
    calc
      _ ≤ ∑ n ∈ Icc 1 ⌊T⌋₊, lowAmplitude n := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun n _ _ => lowAmplitude_nonneg n)
        intro n hn
        exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hn).1).1,Nat.le_floor (mem_filter.mp hn).2.le⟩
      _ ≤ B*Real.sqrt ⌊T⌋₊ := mangoldt_sqrt_prefix_le _ hflo
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le hTp.le)) hB.le
  have hgs : (∑ n ∈ S, g n) ≤ 8*L*d := by
    simp only [g,← sum_filter,←sum_mul]
    exact mul_le_mul_of_nonneg_right (low_prime_power_weight_le_log M hM) hd
  have he : (∑ n ∈ S, ∑ m ∈ (lowPartners N H n).filter
      (fun m => (n:ℝ) < T ∨ ¬n.Prime ∨ ¬m.Prime), lowAmplitude n*lowAmplitude m) ≤
      2*V*(B*Real.sqrt T*b)+2*(2*V*(8*L*d)) := by
    calc
      _ ≤ ∑ n ∈ S, ∑ m ∈ lowPartners N H n, (f n+g n+g m) := by
        apply sum_le_sum
        intro n hn
        rw [sum_filter]
        exact sum_le_sum fun m hm => hterm n hn m hm
      _ ≤ _ := by
        simp only [sum_add_distrib]
        have hf' := (front_mass (H:=H) hN f hf).trans (mul_le_mul_of_nonneg_left hfs (by positivity))
        have hg' := (front_mass (H:=H) hN g hg).trans (mul_le_mul_of_nonneg_left hgs (by positivity))
        have hg'' := (back_mass (H:=H) hN g hg).trans (mul_le_mul_of_nonneg_left hgs (by positivity))
        dsimp only [V,S,M] at *
        linarith only [hf',hg',hg'']
  apply he.trans
  rw [← Nat.cast_mul, Real.sqrt_div hTp.le]
  change _ ≤ (4*B+32)*(V*L*(Real.sqrt T/Real.sqrt N)+V*(1+L)^2/Real.sqrt T)
  dsimp only [b,d]
  have ha : 0 ≤ V*L*(Real.sqrt T/Real.sqrt N) := by positivity
  have hc : 0 ≤ V*(1+L)^2/Real.sqrt T := by positivity
  have hi : V*L^2/Real.sqrt T ≤ V*(1+L)^2/Real.sqrt T := by
    apply div_le_div_of_nonneg_right _ ht.le
    exact mul_le_mul_of_nonneg_left (by nlinarith only [hL] : L^2 ≤ (1+L)^2) hV
  calc
    _ = 4*B*(V*L*(Real.sqrt T/Real.sqrt N))+32*(V*L^2/Real.sqrt T) := by ring
    _ ≤ _ := by nlinarith only [hi,ha,mul_nonneg hB.le hc]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.low_back_partners_card_le
#print axioms LiLiuRemoteSelberg.low_sieve_exceptions_le
