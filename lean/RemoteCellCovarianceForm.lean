import RemoteCellCovariance

noncomputable section
open Finset
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

theorem cell_covariance_form {r : ℕ} (N : ℕ) (idx : Fin r → ℕ) (z : EuclideanSpace ℂ (Fin r)) :
    (∑ i,∑ j,z i*conj (z j)*cellCovariance N (idx i) (idx j)).re =
      (∑ a∈range N,‖∑ i,z i*cellSign N (idx i) a‖^2)/2 := by
  let y (i : Fin r) (a : ℕ) : ℂ := z i*cellSign N (idx i) a
  have hex (a : ℕ) : (∑ i,∑ j,y i a*conj (y j a)) = (‖∑ i,y i a‖^2:ℝ) := by
    rw [Complex.ofReal_pow,←Complex.mul_conj',map_sum,sum_mul]
    exact sum_congr rfl fun _ _ => (mul_sum ..).symm
  have hh : (∑ i,∑ j,z i*conj (z j)*cellCovariance N (idx i) (idx j)) =
      (∑ a∈range N,((‖∑ i,y i a‖^2:ℝ):ℂ))/2 := by
    simp only [cellCovariance,mul_div_assoc',mul_sum,←sum_div]
    congr 1
    simp_rw [←hex]
    rw [sum_comm (s:=range N) (t:=univ)]
    apply sum_congr rfl fun i _ => ?_
    rw [sum_comm (s:=range N) (t:=univ)]
    exact sum_congr rfl fun j _ => sum_congr rfl fun a _ => by simp only [y,map_mul]; ring
  rw [hh]
  simp only [Complex.div_ofNat_re,Complex.re_sum,Complex.ofReal_re,y]

theorem cell_error_form {r : ℕ} (N : ℕ) (idx : Fin r → ℕ) (z : EuclideanSpace ℂ (Fin r)) :
    (∑ i,∑ j,z i*conj (z j)*(cellCovariance N (idx i) (idx j) -
      (if i=j then (cellDiagonal N (idx i):ℂ) else 0))).re =
      (∑ a∈range N,‖∑ i,z i*cellSign N (idx i) a‖^2)/2 -
        ∑ i,cellDiagonal N (idx i)*‖z i‖^2 := by
  simp only [mul_sub,sum_sub_distrib,Complex.sub_re]
  rw [cell_covariance_form]
  congr 1
  simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true,Complex.re_sum]
  exact sum_congr rfl fun i _ => by rw [Complex.mul_conj',←Complex.ofReal_pow,←Complex.ofReal_mul,Complex.ofReal_re,mul_comm]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.cell_covariance_form
#print axioms LiLiuRemoteSelberg.cell_error_form
