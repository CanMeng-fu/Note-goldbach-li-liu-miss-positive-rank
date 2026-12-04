import RemoteBinomialHeight

noncomputable section
open Finset Complex
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

theorem heightMean_second_moment {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (b : ι → ℂ) (u : ι → ℝ) (d : ℝ) (m : ℕ) :
    heightMean d (fun v => ((‖∑ i ∈ S, b i * Complex.exp (I * ((u i*v : ℝ) : ℂ))‖^2 : ℝ) : ℂ)) m 0 =
      ((∑ i ∈ S, ‖b i‖^2 : ℝ) : ℂ) +
      ∑ i ∈ S, ∑ j ∈ S.erase i, b i * conj (b j) *
        ((1 + Complex.exp (I * (((u i - u j)*d : ℝ) : ℂ)))/2)^m := by
  let phase (w v : ℝ) := Complex.exp (I * ((w*v : ℝ) : ℂ))
  let coeff (e : ι × ι) := b e.1 * conj (b e.2)
  let gap (e : ι × ι) := u e.1 - u e.2
  let K (i j : ι) := b i * conj (b j) * ((1 + phase (u i - u j) d)/2)^m
  have phase_sub (w t v : ℝ) : phase w v * conj (phase t v) = phase (w-t) v := by
    simp only [phase, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.exp_add, Complex.ofReal_mul, Complex.ofReal_sub]
    congr 1
    ring
  have expand (v : ℝ) : ((‖∑ i ∈ S, b i * phase (u i) v‖^2 : ℝ) : ℂ) =
      ∑ e ∈ S ×ˢ S, coeff e * phase (gap e) v := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', Finset.sum_product]
    simp only [map_sum, map_mul, sum_mul, mul_sum]
    conv_lhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    dsimp only [coeff, gap]
    rw [← phase_sub]
    ring
  have hm := heightMean_exp_sum (S ×ˢ S) coeff gap d m
  change heightMean d (fun v => ((‖∑ i ∈ S, b i * phase (u i) v‖^2 : ℝ) : ℂ)) m 0 =
    ((∑ i ∈ S, ‖b i‖^2 : ℝ) : ℂ) + ∑ i ∈ S, ∑ j ∈ S.erase i, K i j
  simp_rw [expand]
  rw [show heightMean d (fun v => ∑ e ∈ S ×ˢ S, coeff e * phase (gap e) v) m 0 =
    ∑ e ∈ S ×ˢ S, K e.1 e.2 from hm, Finset.sum_product, Complex.ofReal_sum,
    ← Finset.sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have hd : K i i = ((‖b i‖^2 : ℝ) : ℂ) := by
    norm_num [K, phase, Complex.mul_conj', Complex.ofReal_pow]
  rw [← Finset.sum_erase_add S (K i) hi, hd, add_comm]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.heightMean_second_moment
