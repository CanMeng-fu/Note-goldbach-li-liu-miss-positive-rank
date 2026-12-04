import RemoteMobiusImbalance

noncomputable section
open Finset ArithmeticFunction

namespace LiLiuRemoteSelberg

def boundaryDivisors (R n ℓ : ℕ) := (Icc 1 R).filter fun d => d∣n ∧ ¬ℓ∣d ∧ R<ℓ*d

/-- A prime divisor cancels the full interior of the truncated Möbius sum.
Only divisors crossing the cutoff after multiplication by this prime survive. -/
theorem mobius_boundary_sum {R n ℓ : ℕ} (hl : ℓ.Prime) (hlN : ℓ∣n) :
    truncatedMobius R n=∑ d∈boundaryDivisors R n ℓ,(moebius d:ℝ) := by
  classical
  let S := (Icc 1 R).filter fun d => d∣n
  let A := S.filter fun d => ¬ℓ∣d
  let B := S.filter fun d => ℓ∣d
  let U := (Icc 1 R).filter fun d => ℓ*d≤R ∧ ℓ*d∣n
  let V := A.filter fun d => ℓ*d≤R
  let m (d : ℕ) := (moebius d:ℝ)
  have hsum : truncatedMobius R n=∑ d∈S,m d := by
    dsimp only [truncatedMobius,S]; rw [sum_filter]
    exact sum_congr rfl (fun d _ => by by_cases h : d∣n <;> simp [m,divisorFlag,h])
  have hB : B=U.image (fun d => ℓ*d) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hS,hdiv⟩ := mem_filter.mp hx
      obtain ⟨hI,hn⟩ := mem_filter.mp hS
      obtain ⟨d,rfl⟩ := hdiv
      obtain ⟨hx1,hx2⟩ := mem_Icc.mp hI
      have hdp : 1≤d := by
        by_contra! hd
        have : d=0 := by omega
        simp [this] at hx1
      have hdR := (le_mul_of_one_le_left (Nat.zero_le d) hl.pos).trans hx2
      exact mem_image.mpr ⟨d,mem_filter.mpr ⟨mem_Icc.mpr ⟨hdp,hdR⟩,hx2,hn⟩,rfl⟩
    · intro hx
      obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
      obtain ⟨hd,hR,hn⟩ := mem_filter.mp hd
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hl.pos (mem_Icc.mp hd).1,hR⟩,hn⟩,dvd_mul_right ..⟩
  have hmul (d : ℕ) : m (ℓ*d) = if ℓ∣d then 0 else -m d := by
    by_cases h : ℓ∣d
    · have hns : ¬Squarefree (ℓ*d) := fun hsf =>
        (Nat.squarefree_iff_prime_squarefree.mp hsf ℓ hl) (Nat.mul_dvd_mul_left ℓ h)
      simp [m,h,moebius_eq_zero_of_not_squarefree hns]
    · simp [m,h,isMultiplicative_moebius.map_mul_of_coprime (hl.coprime_iff_not_dvd.mpr h),moebius_apply_prime hl]
  have hUV : U.filter (fun d => ¬ℓ∣d)=V := by
    ext d
    simp only [U,V,A,S,mem_filter]
    constructor
    · rintro ⟨⟨hI,hcut,hd⟩,hcop⟩
      exact ⟨⟨⟨hI,(dvd_mul_left d ℓ).trans hd⟩,hcop⟩,hcut⟩
    · rintro ⟨⟨⟨hI,hd⟩,hcop⟩,hcut⟩
      exact ⟨⟨hI,hcut,(hl.coprime_iff_not_dvd.mpr hcop).mul_dvd_of_dvd_of_dvd hlN hd⟩,hcop⟩
  have hb : (∑ d∈B,m d)= -(∑ d∈V,m d) := by
    rw [hB,sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hl.pos h),←hUV]
    conv_rhs => rw [sum_filter,←sum_neg_distrib]
    exact sum_congr rfl fun d _ => by by_cases h : ℓ∣d <;> simp [hmul,h]
  have hab : (∑ d∈A,m d)+(∑ d∈B,m d)=∑ d∈S,m d := by
    simpa only [A,B,not_not] using sum_filter_add_sum_filter_not S (fun d => ¬ℓ∣d) m
  have hbd : A.filter (fun d => ¬ℓ*d≤R)=boundaryDivisors R n ℓ := by
    ext d; simp only [boundaryDivisors,A,S,mem_filter,not_le]; tauto
  have hva := sum_filter_add_sum_filter_not A (fun d => ℓ*d≤R) m
  rw [hbd] at hva
  change (∑ d∈V,m d)+_= _ at hva
  rw [hsum,←hab,hb,←hva]; ring

/-- The large-prime-factor branch of the decomposition has coefficient exactly
one on rough composites. -/
theorem rough_residual_one {n R : ℕ} (hr : 1≤R) (hn : 1<n) (hrough : R<n.minFac) (hc : ¬n.Prime) :
    factorResidual R n=1 := by
  have hprime := Nat.minFac_prime (show n≠1 by omega)
  have hset : boundaryDivisors R n n.minFac={1} := by
    ext d
    rw [mem_singleton]
    constructor
    · intro hd
      obtain ⟨hi,hdiv,_,_⟩ := mem_filter.mp hd
      by_contra h
      have hmin := Nat.minFac_le_of_dvd (Nat.minFac_prime h).two_le ((Nat.minFac_dvd d).trans hdiv)
      have hle := Nat.minFac_le (show 0<d from (mem_Icc.mp hi).1)
      have hdr := (mem_Icc.mp hi).2
      omega
    · rintro rfl
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,hr⟩,one_dvd _,fun hd => hprime.ne_one (Nat.dvd_one.mp hd),by simpa using hrough⟩
  simp [factorResidual,primeFlag,hc,mobius_boundary_sum hprime (Nat.minFac_dvd n),hset]

theorem small_factor_boundary_witness {R n : ℕ} (hr : 1≤R) (hn : R^3<n) (hsmall : n.minFac≤R)
    (hw : factorResidual R n≠0) :
    ∃ d∈boundaryDivisors R n n.minFac, ∃ b : ℕ, R<n.minFac*d ∧ n.minFac*d≤R^2 ∧ R<b ∧ n=(n.minFac*d)*b := by
  have hR3 : R≤R^3 := Nat.le_self_pow (by decide) R
  have hn1 : n≠1 := by omega
  have hl := Nat.minFac_prime hn1
  have hc : ¬n.Prime := fun h => (not_le_of_gt (hR3.trans_lt hn)) (h.minFac_eq ▸ hsmall)
  have hs : (boundaryDivisors R n n.minFac).Nonempty := by
    by_contra! h
    exact hw (by simp [factorResidual,primeFlag,hc,mobius_boundary_sum hl (Nat.minFac_dvd n),h])
  obtain ⟨d,hd⟩ := hs
  obtain ⟨hI,hdiv,hco,hlo⟩ := mem_filter.mp hd
  have hup : n.minFac*d≤R^2 := by simpa [sq] using Nat.mul_le_mul hsmall (mem_Icc.mp hI).2
  obtain ⟨b,hb⟩ := (hl.coprime_iff_not_dvd.mpr hco).mul_dvd_of_dvd_of_dvd (Nat.minFac_dvd n) hdiv
  have hbig : R<b := by
    by_contra! h
    have hle := Nat.mul_le_mul hup h
    rw [←hb,←pow_succ] at hle
    exact (not_le_of_gt hn) hle
  exact ⟨d,hd,b,hlo,hup,hbig,hb⟩

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.mobius_boundary_sum
#print axioms LiLiuRemoteSelberg.rough_residual_one
#print axioms LiLiuRemoteSelberg.small_factor_boundary_witness
