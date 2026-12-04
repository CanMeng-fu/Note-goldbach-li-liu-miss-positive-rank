import RemoteModelDivisors
import Mathlib.NumberTheory.EulerProduct.Basic

noncomputable section
open Finset ConditionalGoldbach
open MathlibNt.SieveTheory.SingularSeries (liuCorrectionFactor)
namespace LiLiuRemoteModel

def eulerWeight (p : ℕ) : ℝ := (1-(p:ℝ)⁻¹)⁻¹

/-- The reciprocal sum of an arbitrary finite collection supported on a
specified *finite set of primes*. The cutoff need not be a primorial. -/
private theorem harmonic_factored (s T : Finset ℕ) (hs : ∀ p∈s,p.Prime)
    (ht : ∀ m∈T,m∈Nat.factoredNumbers s) :
    (∑ m∈T,(m:ℝ)⁻¹)≤∏ p∈s,eulerWeight p := by
  let f : ℕ →* ℝ :=
    { toFun := fun n => (n:ℝ)⁻¹
      map_one' := by simp
      map_mul' := by intro i j; simp [mul_comm] }
  have h := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f:=f) (fun {p} hp => by
      change ‖(p:ℝ)⁻¹‖<1
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)) s).2
  have hk : s.filter Nat.Prime=s := filter_true_of_mem hs
  rw [hk] at h
  calc
    _ = ∑ m∈T.subtype (·∈Nat.factoredNumbers s),f m.val :=
      (sum_subtype_of_mem f ht).symm
    _ ≤ ∑' m : Nat.factoredNumbers s,f m.val :=
      h.summable.sum_le_tsum _ (fun m _ => (inv_nonneg.mpr (Nat.cast_nonneg _)))
    _ = _ := h.tsum_eq

private def goodRad (N m : ℕ) : ℕ := ∏ p∈m.primeFactors \ N.primeFactors,p

private theorem goodRad_spec (N m : ℕ) :
    (goodRad N m).primeFactors=m.primeFactors \ N.primeFactors ∧
      Squarefree (goodRad N m) ∧ goodRad N m∣m := by
  let s := m.primeFactors \ N.primeFactors
  have sub : s⊆m.primeFactors := sdiff_subset
  have hdiv : goodRad N m∣∏ p∈m.primeFactors,p :=
    prod_dvd_prod_of_subset _ _ _ sub
  exact ⟨Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors (sub hp)),
    (Nat.squarefree_prod_primeFactors m).squarefree_of_dvd hdiv,hdiv.trans m.prod_primeFactors_dvd⟩

private theorem euler_nonneg {p : ℕ} (hp : p.Prime) : 0≤eulerWeight p := by
  have h := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt : (1:ℝ)<p)
  exact inv_nonneg.mpr (sub_nonneg.mpr h.le)

/-- At a prime dividing the modulus the geometric factor is absorbed by the
frozen singular series. The factor at 2 is kept exactly. -/
private theorem bad_euler_le {N : ℕ} (hn : 0<N) (he : Even N) :
    C2*(∏ p∈N.primeFactors,eulerWeight p) ≤ singularSeries N := by
  have htwo : 2∈N.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even_iff_two_dvd.mp he,hn.ne'⟩
  let S := N.primeFactors.erase 2
  have heq : N.primeFactors.filter (2<·)=S := by
    ext p
    simp only [S,mem_filter,mem_erase]
    have hh : p∈N.primeFactors → 2≤p := fun hp => (Nat.prime_of_mem_primeFactors hp).two_le
    grind
  have hprod : (∏ p∈S,eulerWeight p) ≤ ∏ p∈S,liuCorrectionFactor p := by
    apply prod_le_prod₀ (fun p hp => euler_nonneg (Nat.prime_of_mem_primeFactors (mem_erase.mp hp).2))
    intro p hp
    have hm : p∈N.primeFactors.filter (2<·) := heq.symm ▸ hp
    have h2 : (2:ℝ)<p := by exact_mod_cast (mem_filter.mp hm).2
    have hpos : (0:ℝ)<p := by linarith
    unfold eulerWeight liuCorrectionFactor
    have hh : (1-(p:ℝ)⁻¹)⁻¹=(p:ℝ)/((p:ℝ)-1) := by field_simp
    rw [hh,div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  rw [←prod_erase_mul _ _ htwo,show eulerWeight 2=2 by norm_num [eulerWeight]]
  change C2*((∏ p∈S,eulerWeight p)*2)≤2*((∏ p∈N.primeFactors.filter (2<·),liuCorrectionFactor p)*C2)
  rw [heq]
  nlinarith only [mul_le_mul_of_nonneg_left hprod C2_pos.le]

private theorem good_euler_le {N q : ℕ} (hn : 0<N) (he : Even N) (hsq : Squarefree q)
    (hdis : Disjoint q.primeFactors N.primeFactors) :
    (q:ℝ)⁻¹*(∏ p∈q.primeFactors,eulerWeight p)≤ coefficient N q := by
  have hcast : (q:ℝ)=∏ p∈q.primeFactors,(p:ℝ) := by rw [←Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hsq]
  rw [coefficient,ite_eq_left hsq,hcast,←prod_inv_distrib,←prod_mul_distrib]
  apply prod_le_prod₀
  · exact fun p hp => mul_nonneg (by positivity) (euler_nonneg (Nat.prime_of_mem_primeFactors hp))
  · intro p hp
    have hpP := Nat.prime_of_mem_primeFactors hp
    have hnp : ¬p∣N := fun h => disjoint_left.mp hdis hp (Nat.mem_primeFactors.mpr ⟨hpP,h,hn.ne'⟩)
    have hp2 : 2<p := by
      have := hpP.two_le
      have hne : p≠2 := fun eq => hnp (eq ▸ even_iff_two_dvd.mp he)
      omega
    have hr : (2:ℝ)<p := by exact_mod_cast hp2
    have hx : (0:ℝ)<p := by linarith
    rw [increment,ite_eq_left (And.intro hp2 hnp)]
    unfold eulerWeight
    have hh : (p:ℝ)⁻¹*(1-(p:ℝ)⁻¹)⁻¹=1/((p:ℝ)-1) := by field_simp
    rw [hh]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- The harmonic fiber argument with the actual normalized geometric factor
at the primes dividing the modulus. -/
theorem harmonic_floor_of_bad_factors {N : ℕ} (hn : 0<N) (he : Even N) (Y : ℕ)
    {c : ℝ} (hc : 0≤c) (hbad : c*(∏ p∈N.primeFactors,eulerWeight p) ≤ singularSeries N) :
    c*Real.log ((Y:ℝ)+1) ≤ singularSeries N*∑ q∈Icc 1 Y,coefficient N q := by
  classical
  let T := Icc 1 Y
  let F := goodRad N
  have hmap (n : ℕ) (hnT : n∈T) : F n∈T := by
    obtain ⟨_,hsq,hd⟩ := goodRad_spec N n
    exact mem_Icc.mpr ⟨Nat.pos_of_ne_zero hsq.ne_zero,(Nat.le_of_dvd (mem_Icc.mp hnT).1 hd).trans (mem_Icc.mp hnT).2⟩
  have fiber (q : ℕ) (hq : q∈T) : c*(∑ n∈T.filter (fun n => F n=q),(n:ℝ)⁻¹) ≤ singularSeries N*coefficient N q := by
    let S := T.filter (fun n => F n=q)
    by_cases hh : S.Nonempty
    · obtain ⟨a,ha⟩ := hh
      have heqa := (mem_filter.mp ha).2
      change goodRad N a=q at heqa
      obtain ⟨hs,hsq,_⟩ := goodRad_spec N a
      rw [heqa] at hs hsq
      have hdis : Disjoint q.primeFactors N.primeFactors := by
        rw [hs]
        exact disjoint_left.mpr fun _ h => (mem_sdiff.mp h).2
      let Q := N.primeFactors ∪ q.primeFactors
      have hq0 : 0<q := (mem_Icc.mp hq).1
      have hd (n : ℕ) (h : n∈S) : q∣n := (mem_filter.mp h).2 ▸ (goodRad_spec N n).2.2
      have hinj : Set.InjOn (fun n => n/q) S := by
        intro i hi j hj eq
        change i/q=j/q at eq
        exact (Nat.div_mul_cancel (hd i hi)).symm.trans ((congrArg (·*q) eq).trans (Nat.div_mul_cancel (hd j hj)))
      have fact (j : ℕ) (hj : j∈S.image (fun n => n/q)) : j∈Nat.factoredNumbers Q := by
        obtain ⟨n,hnS,rfl⟩ := mem_image.mp hj
        apply Nat.mem_factoredNumbers'.mpr
        intro p hp hpd
        have hnq := (mem_filter.mp hnS).2
        change goodRad N n=q at hnq
        have hfac := (goodRad_spec N n).1
        rw [hnq] at hfac
        have hpn := hpd.trans (Nat.div_dvd_of_dvd (hd n hnS))
        have hn0 : 0<n := (mem_Icc.mp (mem_filter.mp hnS).1).1
        have hm := Nat.mem_primeFactors.mpr ⟨hp,hpn,hn0.ne'⟩
        by_cases hb : p∈N.primeFactors
        · exact mem_union_left _ hb
        · apply mem_union_right
          rw [hfac]
          exact mem_sdiff.mpr ⟨hm,hb⟩
      have hsum := harmonic_factored Q _ (fun p hp => (mem_union.mp hp).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors) fact
      rw [sum_image (fun _ hi _ hj eq => hinj hi hj eq),prod_union hdis.symm] at hsum
      have hterm (n : ℕ) (hs : n∈S) : (n:ℝ)⁻¹=(q:ℝ)⁻¹*((n/q:ℕ):ℝ)⁻¹ := by
        rw [←mul_inv,←Nat.cast_mul,Nat.mul_div_cancel' (hd n hs)]
      have hsum' : (∑ n∈S,(n:ℝ)⁻¹)≤(q:ℝ)⁻¹*((∏ p∈N.primeFactors,eulerWeight p)*(∏ p∈q.primeFactors,eulerWeight p)) := by
        rw [sum_congr rfl hterm,←mul_sum]
        exact mul_le_mul_of_nonneg_left hsum (by positivity)
      apply (mul_le_mul_of_nonneg_left hsum' hc).trans
      calc
        _ = (c*(∏ p∈N.primeFactors,eulerWeight p))*((q:ℝ)⁻¹*∏ p∈q.primeFactors,eulerWeight p) := by ring
        _ ≤ _ := mul_le_mul hbad (good_euler_le hn he hsq hdis)
          (mul_nonneg (by positivity) (prod_nonneg fun p hp => euler_nonneg (Nat.prime_of_mem_primeFactors hp)))
          (singularSeries_pos N).le
    · rw [show T.filter (fun n => F n=q)=∅ from not_nonempty_iff_eq_empty.mp hh,sum_empty,mul_zero]
      exact mul_nonneg (singularSeries_pos N).le (coefficient_nonneg N q)
  have hlog : Real.log ((Y:ℝ)+1)≤∑ n∈T,(n:ℝ)⁻¹ := by
    have h := log_add_one_le_harmonic Y
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    exact h
  apply (mul_le_mul_of_nonneg_left hlog hc).trans
  have h := sum_le_sum fiber
  rwa [←mul_sum,←mul_sum,sum_fiberwise_of_maps_to hmap] at h

/-- The negative endpoint term of the divisor lattice has logarithmic mass,
uniformly in the even modulus. Each integer is grouped by the squarefree
product of its prime factors that do not divide N. -/
theorem logarithmic_coefficient_floor {N : ℕ} (hn : 0<N) (he : Even N) (Y : ℕ) :
    C2*Real.log ((Y:ℝ)+1) ≤ singularSeries N*∑ q∈Icc 1 Y,coefficient N q := by
  exact harmonic_floor_of_bad_factors hn he Y C2_pos.le (bad_euler_le hn he)

end LiLiuRemoteModel
#print axioms LiLiuRemoteModel.logarithmic_coefficient_floor
