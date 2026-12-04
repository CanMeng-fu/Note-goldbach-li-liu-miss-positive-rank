import RemoteOddPrefixPowers
import RemotePrefixSignals

noncomputable section
open Finset ConditionalGoldbach ArithmeticFunction
namespace LiLiuRemotePrefix

/-- Explicit squared error of replacing Mangoldt weights by true-prime
weights on any subset of a polynomial shell, for arbitrary residue b.
The integer parameters bound square roots and cube roots, respectively. -/
theorem true_prime_window_error {N M d P : ℕ} [NeZero N]
    (hroot : M < (d*N)^2) (hcube : M < P^3) (S : Finset ℕ)
    (hS : ∀ n∈S,0<n ∧ n≤M ∧ n.Coprime N) (b : ZMod N→ℝ) :
    let D := ∑ a,b a^2
    let K := Real.log M
    (∑ n∈S,(mangoldt n-(if n.Prime then Real.log n else 0))*b (n:ZMod N))^2 ≤
      2*K^2*((d*N:ℕ)*d*((4:ℝ)^16*(N:ℝ)^(1/4:ℝ))+
        ((P*(Nat.log 2 M+1):ℕ):ℝ)^2)*D := by
  classical
  intro D K
  let E (n : ℕ) := (mangoldt n-(if n.Prime then Real.log n else 0))*b (n:ZMod N)
  let R := (range (d*N)).filter (fun p : ℕ => p.Prime ∧ p^2∈S)
  let Sq := R.image (fun p : ℕ => p^2)
  let T := S.filter (fun n : ℕ => ¬n.Prime ∧ IsPrimePow n ∧ n∉Sq)
  have smap {p : ℕ} (hp : p∈R) := (mem_filter.mp hp).2
  have hu (p : ℕ) (hp : p∈R) : IsUnit (p:ZMod N) := by
    have h : IsUnit ((p^2:ℕ):ZMod N) := (ZMod.unitOfCoprime (p^2) (hS _ (smap hp).2).2.2).isUnit
    rw [Nat.cast_pow] at h
    exact (isUnit_pow_iff (by decide : 2≠0)).mp h
  have hlog {n : ℕ} (hn : n∈S) : mangoldt n≤K :=
    vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast (hS n hn).1) (by exact_mod_cast (hS n hn).2.1))
  have hc (p : ℕ) (hp : p∈R) : |mangoldt (p^2)|≤K := by
    rw [abs_of_nonneg vonMangoldt_nonneg]; exact hlog (smap hp).2
  have hR : (R.card:ℝ)≤(d*N:ℕ) := by exact_mod_cast (card_le_card (filter_subset ..)).trans_eq (card_range (d*N))
  have hsq := square_prefix_mass R (filter_subset ..) hu (fun p => mangoldt (p^2)) hc b
  have hsumSq : (∑ n∈Sq,E n)=∑ p∈R,mangoldt (p^2)*b ((p:ZMod N)^2) := by
    rw [show Sq=R.image (fun p => p^2) from rfl,sum_image (fun i _ j _ h => Nat.pow_left_injective (by decide : 2≠0) h)]
    apply sum_congr rfl
    intro p hp
    have hnp : ¬(p^2).Prime := Nat.Prime.not_prime_pow (by decide)
    simp [E,hnp]
  have htc : T.card≤P*(Nat.log 2 M+1) := by
    apply higher_power_card hcube
    intro n hn
    obtain ⟨hs,hnp,hpp,hout⟩ := mem_filter.mp hn
    obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    refine ⟨(hS _ hs).2.1,p,k,hp,?_,rfl⟩
    by_contra! h
    rcases (show k=1 ∨ k=2 by omega) with e|e
    · subst k; exact hnp (by simpa using hp)
    · subst k
      have hlt : p<d*N := by
        by_contra! he
        exact (not_lt_of_ge ((Nat.pow_le_pow_left he 2).trans (hS _ hs).2.1)) hroot
      exact hout (mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr hlt,hp,hs⟩,rfl⟩)
  have hcs := residue_sample_l1 T (fun n : ℕ => (n:ZMod N))
    (H:=(T.card:ℝ)) (fun a => by exact_mod_cast card_le_card (filter_subset _ T)) b
  have hab : |∑ n∈T,E n|≤K*∑ n∈T,|b (n:ZMod N)| := by
    apply (abs_sum_le_sum_abs ..).trans
    rw [mul_sum]
    apply sum_le_sum
    intro n hn
    obtain ⟨hs,hp,_⟩ := mem_filter.mp hn
    simp only [E,ite_eq_right hp,sub_zero,abs_mul,abs_of_nonneg vonMangoldt_nonneg]
    exact mul_le_mul_of_nonneg_right (hlog hs) (abs_nonneg _)
  have het : (∑ n∈T,E n)^2 ≤ K^2*(((P*(Nat.log 2 M+1):ℕ):ℝ)^2*D) := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hab 2
    rw [sq_abs,mul_pow] at h
    apply h.trans (mul_le_mul_of_nonneg_left (hcs.trans _) (sq_nonneg _))
    rw [←pow_two]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast htc) 2)
      (sum_nonneg fun _ _ => sq_nonneg _)
  have hsplit : (∑ n∈S,E n)=(∑ n∈Sq,E n)+(∑ n∈T,E n) := by
    have hdis : Disjoint Sq T := disjoint_left.mpr fun n hn ht => (mem_filter.mp ht).2.2.2 hn
    rw [←sum_union hdis]
    symm
    apply sum_subset
    · intro n hn
      rcases mem_union.mp hn with h|h
      · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
        exact (smap hp).2
      · exact (mem_filter.mp h).1
    · intro n hn hout
      by_cases hp : n.Prime
      · simp [E,hp,mangoldt,vonMangoldt_apply_prime hp]
      have hpp : ¬IsPrimePow n := fun h => hout (mem_union_right _ (mem_filter.mpr
        ⟨hn,hp,h,fun hs => hout (mem_union_left _ hs)⟩))
      simp [E,hp,mangoldt,vonMangoldt_eq_zero_iff.mpr hpp]
  change (∑ n∈S,E n)^2≤_
  rw [hsplit]
  rw [←hsumSq,sq_abs] at hsq
  let B := (4:ℝ)^16*(N:ℝ)^(1/4:ℝ)
  have hb : 0≤B := by dsimp only [B]; positivity
  have hD : 0≤D := sum_nonneg fun _ _ => sq_nonneg _
  have hcap := mul_le_mul_of_nonneg_left hR (mul_nonneg (mul_nonneg (sq_nonneg K) (Nat.cast_nonneg d)) (mul_nonneg hb hD))
  change _ ≤ K^2*(R.card:ℝ)*(d:ℝ)*B*D at hsq
  change _ ≤ 2*K^2*((d*N:ℕ)*d*B+_)*D
  nlinarith only [hsq,het,hcap,sq_nonneg ((∑ n∈Sq,E n)-(∑ n∈T,E n))]

/-- The true-prime part of the same signed arithmetic row. -/
def primeShellWeight (N A : ℕ) (b : ZMod N→ℝ) (i : ℕ) : ℝ :=
  if (A+i).Coprime N ∧ (A+i).Prime then Real.log (A+i)*b ((A+i:ℕ):ZMod N) else 0

/-- The sharp per-prefix error summed over a window. Centering can only
decrease the energy, so there is no loss from a moving prefix mean. -/
theorem centered_true_prime_error {N M d P A m : ℕ} [NeZero N]
    (hroot : M < (d*N)^2) (hcube : M < P^3) (hA : 0<A) (hend : A+m≤M+1)
    (b : ZMod N→ℝ) :
    let w := shellWeight N A b
    let v := primeShellWeight N A b
    let B := ∑ a,b a^2
    let C := 2*(Real.log M)^2*((d*N:ℕ)*d*((4:ℝ)^16*(N:ℝ)^(1/4:ℝ))+
      ((P*(Nat.log 2 M+1):ℕ):ℝ)^2)*B
    (∑ j∈range m,(centered m w j-centered m v j)^2)≤(m:ℝ)*C := by
  classical
  intro w v B C
  let e (j : ℕ) := partialWeight w j-partialWeight v j
  have hp (j : ℕ) (hj : j < m) : e j^2≤C := by
    let S := ((range (j+1)).image (fun i : ℕ => A+i)).filter (fun n => n.Coprime N)
    have hs (n : ℕ) (hn : n∈S) : 0<n ∧ n≤M ∧ n.Coprime N := by
      obtain ⟨hmem,hcop⟩ := mem_filter.mp hn
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hmem
      have := mem_range.mp hi
      exact ⟨by omega,by omega,hcop⟩
    have he : e j=∑ n∈S,(mangoldt n-(if n.Prime then Real.log n else 0))*b (n:ZMod N) := by
      dsimp only [S,e,partialWeight]
      rw [sum_filter,sum_image (fun _ _ _ _ h => Nat.add_left_cancel h),←sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      dsimp only [w,v,shellWeight,primeShellWeight]
      push_cast
      split_ifs <;> first | (exfalso; tauto) | ring
    rw [he]
    exact true_prime_window_error hroot hcube S hs b
  by_cases hm : m=0
  · simp [hm]
  let avg := (∑ j∈range m,e j)/(m:ℝ)
  have hav : (m:ℝ)*avg=∑ j∈range m,e j := mul_div_cancel₀ _ (by exact_mod_cast hm)
  have hc (j : ℕ) : centered m w j-centered m v j=e j-avg := by
    dsimp only [centered,e,avg]; rw [sum_sub_distrib,sub_div]; ring
  have he (j : ℕ) : (e j-avg)^2=e j^2-2*avg*e j+avg^2 := by ring
  simp_rw [hc,he]
  rw [sum_add_distrib,sum_sub_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul,←hav]
  have hu := sum_le_sum (s:=range m) (g:=fun _ => C) fun j hj => hp j (mem_range.mp hj)
  rw [sum_const,card_range,nsmul_eq_mul] at hu
  nlinarith only [hu,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (sq_nonneg avg)]


/-- A true-prime variance floor with the exact square-root margin transfers
to the original Mangoldt variance, including its strict inequality. -/
theorem mangoldt_floor_of_prime_floor {N M d P A m : ℕ} [NeZero N]
    (hroot : M < (d*N)^2) (hcube : M < P^3) (hA : 0<A) (hend : A+m≤M+1)
    (b : ZMod N→ℝ) (T : ℝ) (hT : 0≤T) :
    let w := shellWeight N A b
    let v := primeShellWeight N A b
    let B := ∑ a,b a^2
    let C := 2*(Real.log M)^2*((d*N:ℕ)*d*((4:ℝ)^16*(N:ℝ)^(1/4:ℝ))+
      ((P*(Nat.log 2 M+1):ℕ):ℝ)^2)*B
    Real.sqrt T+Real.sqrt ((m:ℝ)*C)<Real.sqrt (variation m v) → T<variation m w := by
  intro w v B C h
  let u := prefixSignal m w
  let z := prefixSignal m v
  have hu : ‖u‖^2=variation m w := prefixSignal_norm m w
  have hz : ‖z‖^2=variation m v := prefixSignal_norm m v
  have he : ‖u-z‖^2=(∑ j∈range m,(centered m w j-centered m v j)^2) := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [u,z,prefixSignal,PiLp.sub_apply,Real.norm_eq_abs,sq_abs]
    exact Fin.sum_univ_eq_sum_range (fun j : ℕ => (centered m w j-centered m v j)^2) m
  have hd := centered_true_prime_error hroot hcube hA hend b
  change _ ≤ (m:ℝ)*C at hd
  rw [←he] at hd
  have hcap := Real.sqrt_le_sqrt hd
  rw [Real.sqrt_sq (norm_nonneg _)] at hcap
  rw [←hz,Real.sqrt_sq (norm_nonneg _)] at h
  have htri : ‖z‖≤‖u‖+‖u-z‖ := by
    simpa only [sub_sub_cancel] using norm_sub_le u (u-z)
  have hgap : Real.sqrt T<‖u‖ := by linarith only [h,hcap,htri]
  rw [←hu,←Real.sq_sqrt hT]
  exact pow_lt_pow_left₀ hgap (Real.sqrt_nonneg T) (by decide : 2≠0)


end LiLiuRemotePrefix
#print axioms LiLiuRemotePrefix.true_prime_window_error
#print axioms LiLiuRemotePrefix.centered_true_prime_error
#print axioms LiLiuRemotePrefix.mangoldt_floor_of_prime_floor
