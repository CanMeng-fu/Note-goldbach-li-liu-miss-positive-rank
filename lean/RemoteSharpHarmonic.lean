import RemoteHarmonicEuler
import RemoteModulusPrefix
import Mathlib.NumberTheory.Primorial

noncomputable section
open Finset Filter ConditionalGoldbach
open MathlibNt.SieveTheory.SingularSeries hiding singularSeries
open scoped Topology
namespace LiLiuRemoteModel

private theorem exact_bad_product {N : ℕ} (hn : 0<N) (he : Even N) :
    singularSeries N*(∏ p∈N.primeFactors,(1+liuBaseDeviation p))=
      C2*(∏ p∈N.primeFactors,eulerWeight p) := by
  have h2 : 2∈N.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even_iff_two_dvd.mp he,hn.ne'⟩
  let S := N.primeFactors.erase 2
  have hS : N.primeFactors.filter (2<·)=S := by
    ext p
    simp only [S,mem_filter,mem_erase]
    have h := fun (hp : p∈N.primeFactors) => (Nat.prime_of_mem_primeFactors hp).two_le
    grind
  have hprod : (∏ p∈S,liuCorrectionFactor p)*(∏ p∈S,(1+liuBaseDeviation p))=∏ p∈S,eulerWeight p := by
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have hh := mem_filter.mp (hS.symm ▸ hp)
    have hprime := Nat.prime_of_mem_primeFactors hh.1
    have hreal : (2:ℝ)<p := by exact_mod_cast hh.2
    have hp0 : (p:ℝ)≠0 := by linarith
    have hp1 : (p:ℝ)-1≠0 := by linarith
    have hp2 : (p:ℝ)-2≠0 := by linarith
    unfold liuCorrectionFactor liuBaseDeviation eulerWeight
    rw [ite_eq_left ⟨hprime,hh.2⟩]
    have hw : (1-(p:ℝ)⁻¹)⁻¹=(p:ℝ)/((p:ℝ)-1) := by field_simp
    rw [hw]
    field_simp
    ring
  rw [←prod_erase_mul _ _ h2,←prod_erase_mul _ (fun p => eulerWeight p) h2,
    show 1+liuBaseDeviation 2=1 by norm_num [liuBaseDeviation],show eulerWeight 2=2 by norm_num [eulerWeight],mul_one]
  change (2*((∏ p∈N.primeFactors.filter (2<·),liuCorrectionFactor p)*C2))*
    (∏ p∈S,(1+liuBaseDeviation p))=C2*((∏ p∈S,eulerWeight p)*2)
  rw [hS]
  linear_combination 2*C2*hprod

private theorem primorial_floor (z Y : ℕ) :
    (C2/liuUniversalProductTruncated z)*Real.log ((Y:ℝ)+1) ≤
      singularSeries (primorial z*2)*divisorMass (primorial z*2) Y := by
  let D := primorial z*2
  have hd : 0<D := Nat.mul_pos (primorial_pos z) (by decide)
  have he : Even D := even_iff_two_dvd.mpr (dvd_mul_left ..)
  have sub : Nat.primesLE z⊆D.primeFactors := by
    intro p hp
    obtain ⟨hle,hp'⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hp',(hp'.dvd_primorial_iff.mpr hle).trans (dvd_mul_right ..),hd.ne'⟩
  have small : (∏ p∈D.primeFactors,(1+liuBaseDeviation p)) ≤ liuUniversalProductTruncated z := by
    have eq : (∏ p∈Nat.primesLE z,(1+liuBaseDeviation p))=liuUniversalProductTruncated z := by
      change (∏ p∈(range (z+1)).filter Nat.Prime,(1+liuBaseDeviation p))=_
      unfold liuUniversalProductTruncated
      rw [prod_filter]
      apply prod_congr rfl
      intro p _
      by_cases hp : p.Prime <;> simp [hp,liuBaseDeviation]
    rw [←eq]
    exact prod_le_prod_of_subset_of_le_one₀ sub (fun p _ => (one_add_liuBaseDeviation_pos p).le)
      (fun p _ _ => one_add_liuBaseDeviation_le_one p)
  apply harmonic_floor_of_bad_factors hd he Y (div_nonneg C2_pos.le (liuUniversalProductTruncated_pos z).le)
  rw [div_mul_eq_mul_div,div_le_iff₀ (liuUniversalProductTruncated_pos z),←exact_bad_product hd he]
  exact mul_le_mul_of_nonneg_left small (singularSeries_pos D).le

/-- Finite, explicit and uniform in the modulus. Increasing z improves
the leading coefficient and increases only the fixed cutoff penalty. -/
theorem primorial_log_floor {N : ℕ} (hn : 0<N) (he : Even N) (z Y : ℕ) :
    (C2/liuUniversalProductTruncated z)*(Real.log ((Y:ℝ)+1)-Real.log (primorial z)) ≤
      singularSeries N*divisorMass N Y := by
  let P := primorial z
  have hP : 0<P := primorial_pos z
  have hp : (0:ℝ)<P := Nat.cast_pos.mpr hP
  have hy : (Y:ℝ)+1≤(P:ℝ)*(((Y/P:ℕ):ℝ)+1) := by
    have hnat : Y+1≤P*(Y/P+1) := Nat.lt_mul_div_succ Y hP
    exact_mod_cast hnat
  have hh := Real.log_le_log (by positivity : 0<(Y:ℝ)+1) hy
  rw [Real.log_mul hp.ne' (by positivity)] at hh
  have hl : Real.log ((Y:ℝ)+1)-Real.log (P:ℝ) ≤ Real.log (((Y/P:ℕ):ℝ)+1) := by linarith
  calc
    _ ≤ (C2/liuUniversalProductTruncated z)*Real.log (((Y/P:ℕ):ℝ)+1) :=
      mul_le_mul_of_nonneg_left hl (div_nonneg C2_pos.le (liuUniversalProductTruncated_pos z).le)
    _ ≤ _ := primorial_floor z (Y/P)
    _ ≤ _ := dilated_modulus_prefix (N:=2) (by decide) hP (Y/P)
    _ ≤ singularSeries 2*divisorMass 2 Y := mul_le_mul_of_nonneg_left (divisorMass_mono 2
      (Nat.mul_div_le Y P)) (singularSeries_pos 2).le
    _ ≤ _ := worst_even_prefix hn he Y

/-- The entire logarithmic coefficient is available up to any fixed
epsilon, uniformly in all positive even moduli and in every finite cutoff. -/
theorem uniform_log_floor {ε : ℝ} (hε : 0<ε) :
    ∃ K : ℝ, ∀ {N : ℕ},0<N → Even N → ∀ Y : ℕ,
      (1-ε)*Real.log ((Y:ℝ)+1)-K ≤ singularSeries N*divisorMass N Y := by
  have ht : Tendsto (fun z => C2/liuUniversalProductTruncated z) atTop (𝓝 1) := by
    have ht' : Tendsto (fun z => C2/liuUniversalProductTruncated z) atTop (𝓝 (C2/C2)) :=
      tendsto_const_nhds.div tendsto_liuUniversalProductTruncated liuUniversalProduct_ne_zero
    simpa only [div_self C2_pos.ne'] using ht'
  obtain ⟨z,hz⟩ := (ht.eventually (lt_mem_nhds (show 1-ε<1 by linarith))).exists
  refine ⟨(C2/liuUniversalProductTruncated z)*Real.log (primorial z),?_⟩
  intro N hn he Y
  have hlog := Real.log_nonneg (show 1≤(Y:ℝ)+1 by linarith only [Nat.cast_nonneg (α:=ℝ) Y])
  have hm := mul_le_mul_of_nonneg_right hz.le hlog
  linarith only [hm,primorial_log_floor hn he z Y]

end LiLiuRemoteModel
#print axioms LiLiuRemoteModel.primorial_log_floor
#print axioms LiLiuRemoteModel.uniform_log_floor
