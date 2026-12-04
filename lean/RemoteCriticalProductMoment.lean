import RemoteBlockConvolutionEnergy
import RemoteMellinShortSynthesis

noncomputable section
open Finset ConditionalGoldbach Complex ArithmeticFunction
open scoped ComplexConjugate
namespace LiLiuRemoteSelberg

theorem critical_product_synthesis {N X : ℕ} [NeZero N] (I J : Finset ℕ)
    (hP : ∀ e∈I ×ˢ J,e.1*e.2∈Icc 1 X) (a : ℕ→ℝ) (t : ℝ) (χ : Character N) :
    criticalBlockSum I a t χ*criticalBlockSum J vonMangoldt t χ=
      ∑ n∈Icc 1 X,conj (χ n)*((blockConvolution (I ×ˢ J) a n:ℂ)*((n:ℂ)^criticalFactorPoint t)⁻¹) := by
  let P := I ×ˢ J
  let f (e : ℕ×ℕ) := (conj (χ e.1)*((a e.1:ℂ)*((e.1:ℂ)^criticalFactorPoint t)⁻¹))*
    (conj (χ e.2)*((vonMangoldt e.2:ℂ)*((e.2:ℂ)^criticalFactorPoint t)⁻¹))
  have hrect : criticalBlockSum I a t χ*criticalBlockSum J vonMangoldt t χ=∑ e∈P,f e := by
    simp only [P,f,criticalBlockSum,Finset.sum_product,sum_mul,mul_sum]
    exact sum_comm
  rw [hrect,←sum_fiberwise_of_maps_to hP f]
  apply sum_congr rfl fun n hn => ?_
  simp only [blockConvolution,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,mul_sum]
  apply sum_congr rfl fun e he => ?_
  rw [←(mem_filter.mp he).2]
  simp only [f,Nat.cast_mul,map_mul,Complex.natCast_mul_natCast_cpow,mul_inv_rev]; ring

/-- Complete mixed fourth moment of the two actual factors. Only the
multiplicity of a *product* modulo N enters, without a short-prime
cardinality factor. Additional cutoffs inside each block are allowed. -/
theorem critical_dyadic_product_moment {N R Y W : ℕ} [NeZero N] (hR : 1≤R) (hY : R^2≤Y) (hW : 0<W)
    (I J : Finset ℕ) (hI : I⊆Ioc Y (2*Y)) (hJ : J⊆Ioc W (2*W)) (t : ℝ) :
    let X := (2*Y)*(2*W)
    (∑ χ : Character N,‖criticalBlockSum I (truncatedMobius R) t χ*criticalBlockSum J vonMangoldt t χ‖^2)≤
      (N.totient:ℝ)*((X/N+1:ℕ):ℝ)*(Real.log X*((8*harmonicPrefix R+1)*(2*(Real.log 4+4)))) := by
  intro X
  let P := I ×ˢ J
  let a := truncatedMobius R
  have hp (e : ℕ×ℕ) (he : e∈P) : e.1*e.2∈Icc 1 X := by
    obtain ⟨hi,hj⟩ := mem_product.mp he
    obtain ⟨hi₁,hi₂⟩ := mem_Ioc.mp (hI hi)
    obtain ⟨hj₁,hj₂⟩ := mem_Ioc.mp (hJ hj)
    exact mem_Icc.mpr ⟨Nat.mul_pos ((Nat.zero_le _).trans_lt hi₁) ((Nat.zero_le _).trans_lt hj₁),Nat.mul_le_mul hi₂ hj₂⟩
  simp_rw [critical_product_synthesis I J hp]
  apply (character_synthesis_mean (Icc 1 X) (fun n hn => (mem_Icc.mp hn).2) _).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sum_congr rfl (fun n hn => critical_term_sq (mem_Icc.mp hn).1 _ _)]
  apply (block_convolution_energy P hp a).trans
  apply mul_le_mul_of_nonneg_left _ (Real.log_natCast_nonneg _)
  change (∑ e∈I ×ˢ J,(a e.1^2*(e.1:ℝ)⁻¹)*(vonMangoldt e.2*(e.2:ℝ)⁻¹))≤_
  rw [Finset.sum_product]
  simp_rw [←mul_sum,←sum_mul]
  have h₁ : (∑ i∈I,a i^2*(i:ℝ)⁻¹)≤8*harmonicPrefix R+1 :=
    (sum_le_sum_of_subset_of_nonneg hI (fun _ _ _ => by positivity)).trans (truncated_mobius_dyadic_energy hR hY)
  have h₂ : (∑ j∈J,vonMangoldt j*(j:ℝ)⁻¹)≤2*(Real.log 4+4) :=
    (sum_le_sum_of_subset_of_nonneg hJ (fun _ _ _ => mul_nonneg vonMangoldt_nonneg (by positivity))).trans (mangoldt_dyadic_harmonic hW)
  exact mul_le_mul h₁ h₂ (sum_nonneg (fun _ _ => mul_nonneg vonMangoldt_nonneg (by positivity)))
    ((sum_nonneg (fun _ _ => by positivity)).trans h₁)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.critical_product_synthesis
#print axioms LiLiuRemoteSelberg.critical_dyadic_product_moment
