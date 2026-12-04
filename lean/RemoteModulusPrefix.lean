import RemoteModelDivisors
import RemoteCoprimeMobiusWeight
import Mathlib.Data.Nat.Factorization.Induction

noncomputable section
open Finset ConditionalGoldbach
open MathlibNt.SieveTheory.SingularSeries (liuCorrectionFactor)
namespace LiLiuRemoteModel

def divisorMass (N Y : ℕ) : ℝ := ∑ q∈Icc 1 Y,coefficient N q

theorem divisorMass_mono (N : ℕ) {X Y : ℕ} (h : X≤Y) :
    divisorMass N X≤divisorMass N Y :=
  sum_le_sum_of_subset_of_nonneg (fun _ hq => mem_Icc.mpr
    ⟨(mem_Icc.mp hq).1,(mem_Icc.mp hq).2.trans h⟩) (fun q _ _ => coefficient_nonneg N q)

private theorem at_added_prime {p N q : ℕ} (hp : p.Prime) (hq : 0<q) :
    coefficient (p*N) q=if p∣q then 0 else coefficient N q := by
  by_cases hs : Squarefree q
  · simp only [coefficient,ite_eq_left hs]
    by_cases h : p∣q
    · rw [ite_eq_left h]
      apply prod_eq_zero (Nat.mem_primeFactors.mpr ⟨hp,h,hq.ne'⟩)
      simp [increment,dvd_mul_right]
    · rw [ite_eq_right h]
      apply prod_congr rfl
      intro r hr
      have hrP := Nat.prime_of_mem_primeFactors hr
      have hrp : ¬r∣p := fun hd => h (((hp.eq_one_or_self_of_dvd r hd).resolve_left hrP.ne_one) ▸
        Nat.dvd_of_mem_primeFactors hr)
      simp only [increment,hrP.dvd_mul,hrp,false_or]
  · simp [coefficient,hs]

private theorem multiple_coefficient {p N q : ℕ} (hp : p.Prime) (hq : 0<q) :
    coefficient N (p*q)=increment N p*coefficient (p*N) q := by
  rw [at_added_prime hp hq]
  by_cases h : p∣q
  · have hn : ¬Squarefree (p*q) := fun hs => hp.coprime_iff_not_dvd.mp (Nat.coprime_of_squarefree_mul hs) h
    simp [coefficient,hn,h]
  · rw [ite_eq_right h]
    have hcop := hp.coprime_iff_not_dvd.mpr h
    by_cases hs : Squarefree q
    · have hs' := (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree,hs⟩
      simp only [coefficient,ite_eq_left hs,ite_eq_left hs',Nat.primeFactors_mul hp.ne_zero hq.ne']
      rw [prod_union hcop.disjoint_primeFactors,hp.primeFactors,prod_singleton]
    · have hs' : ¬Squarefree (p*q) := fun hsq => hs ((Nat.squarefree_mul hcop).mp hsq).2
      simp [coefficient,hs,hs']

/-- Splitting off one prime gives an exact finite identity, including the
cutoff on those old divisors that contain the prime. -/
theorem divisorMass_split {p : ℕ} (hp : p.Prime) (N Y : ℕ) :
    divisorMass N Y=divisorMass (p*N) Y+increment N p*divisorMass (p*N) (Y/p) := by
  classical
  let S := Icc 1 Y
  have keep : divisorMass (p*N) Y=∑ q∈S.filter (fun q => ¬p∣q),coefficient N q := by
    rw [divisorMass,sum_filter]
    apply sum_congr rfl
    intro q hq
    rw [at_added_prime hp (mem_Icc.mp hq).1]
    split_ifs <;> simp_all
  have drop : (∑ q∈S.filter (fun q => p∣q),coefficient N q)=increment N p*divisorMass (p*N) (Y/p) := by
    dsimp only [S,divisorMass]
    rw [LiLiuRemoteSelberg.prefix_multiples hp.pos,sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),mul_sum]
    exact sum_congr rfl fun q hq => multiple_coefficient hp (mem_Icc.mp hq).1
  rw [keep,←drop,add_comm,sum_filter_add_sum_filter_not]
  rfl

private theorem prime_scale {p N : ℕ} (hp : p.Prime) (hn : 0<N) :
    singularSeries (p*N)=singularSeries N*(1+increment N p) := by
  rw [singularSeries_mul_factorization N p hn hp.pos]
  congr 1
  rw [densityMultiplier,hp.primeFactors,filter_singleton]
  by_cases h : 2<p ∧ ¬p∣N
  · have hr : (2:ℝ)<p := by exact_mod_cast h.1
    simp only [ite_eq_left h,prod_singleton,increment]
    unfold liuCorrectionFactor
    field_simp
    ring
  · simp [increment,h]

/-- Adding a prime to the modulus can only increase its normalized
finite divisor mass. No limiting Euler product is needed for this step. -/
theorem prime_modulus_prefix_le {p N : ℕ} (hp : p.Prime) (hn : 0<N) (Y : ℕ) :
    singularSeries N*divisorMass N Y ≤ singularSeries (p*N)*divisorMass (p*N) Y := by
  rw [divisorMass_split hp N Y,prime_scale hp hn,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (singularSeries_pos N).le
  have hw : 0 ≤ increment N p := by
    unfold increment
    split_ifs with h
    · have : (2:ℝ)<p := by exact_mod_cast h.1
      positivity
    · exact le_rfl
  have h := mul_le_mul_of_nonneg_left (divisorMass_mono (p*N) (Nat.div_le_self Y p)) hw
  linarith only [h]

theorem modulus_prefix_le {N D : ℕ} (hn : 0<N) (hd : 0<D) (hdiv : N∣D) (Y : ℕ) :
    singularSeries N*divisorMass N Y ≤ singularSeries D*divisorMass D Y := by
  obtain ⟨m,rfl⟩ := hdiv
  have aux (a : ℕ) : 0<a → singularSeries N*divisorMass N Y ≤ singularSeries (N*a)*divisorMass (N*a) Y := by
    induction a using induction_on_primes with
    | zero => omega
    | one => simp
    | prime_mul p a hp ih =>
      intro ha
      have ha' : 0<a := Nat.pos_of_mul_pos_left ha
      have h := (ih ha').trans (prime_modulus_prefix_le hp (Nat.mul_pos hn ha') Y)
      simpa only [Nat.mul_left_comm N p a] using h
  exact aux m (Nat.pos_of_mul_pos_left hd)

theorem worst_even_prefix {N : ℕ} (hn : 0<N) (he : Even N) (Y : ℕ) :
    singularSeries 2*divisorMass 2 Y ≤ singularSeries N*divisorMass N Y :=
  modulus_prefix_le (by decide) hn (even_iff_two_dvd.mp he) Y

/-- The comparison reverses if the enlarged modulus is also charged for
its multiplier in the cutoff. This holds even when its prime factors repeat. -/
theorem dilated_modulus_prefix {N P : ℕ} (hn : 0<N) (hP : 0<P) (X : ℕ) :
    singularSeries (P*N)*divisorMass (P*N) X ≤ singularSeries N*divisorMass N (P*X) := by
  have step {p n : ℕ} (hp : p.Prime) (h : 0<n) (x : ℕ) :
      singularSeries (p*n)*divisorMass (p*n) x ≤ singularSeries n*divisorMass n (p*x) := by
    rw [prime_scale hp h,divisorMass_split hp n (p*x),Nat.mul_div_cancel_left x hp.pos,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (singularSeries_pos n).le
    linarith only [divisorMass_mono (p*n) (Nat.le_mul_of_pos_left x hp.pos)]
  have aux (a : ℕ) : 0<a → ∀ x : ℕ,
      singularSeries (a*N)*divisorMass (a*N) x ≤ singularSeries N*divisorMass N (a*x) := by
    induction a using induction_on_primes with
    | zero => omega
    | one => simp
    | prime_mul p a hp ih =>
      intro ha x
      have ha' := Nat.pos_of_mul_pos_left ha
      have hh := (step hp (Nat.mul_pos ha' hn) x).trans (ih ha' (p*x))
      simpa only [Nat.mul_assoc,Nat.mul_left_comm a p x] using hh
  exact aux P hP X

end LiLiuRemoteModel
#print axioms LiLiuRemoteModel.divisorMass_split
#print axioms LiLiuRemoteModel.modulus_prefix_le
#print axioms LiLiuRemoteModel.worst_even_prefix
#print axioms LiLiuRemoteModel.dilated_modulus_prefix
