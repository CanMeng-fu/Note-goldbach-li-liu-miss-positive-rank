import RemoteResidueEdgeCount
import RemotePrimeRatioCoefficients
import RemoteCloseWindowFloor

noncomputable section
open Finset ConditionalGoldbach
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

def blockRealColumn (X a : ℝ) (n : ℕ) :=
  mangoldt n * smoothedPerronWeight X n * (n:ℝ)^(-(1/2+a))

private theorem column_real (X a : ℝ) (n : ℕ) :
    longColumnCoeff X (a:ℂ) n = (blockRealColumn X a n:ℂ) := by
  simp only [longColumnCoeff,blockRealColumn,Complex.ofReal_mul,Complex.ofReal_cpow (Nat.cast_nonneg n),
    Complex.ofReal_neg,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat,
    Complex.ofReal_natCast]

private theorem column_lower {D c L X : ℝ} (hc : 0<c) (hL : 0<L) (hX : 1<X) (hlog : Real.log X=D*L)
    {p : ℕ} (hp : p.Prime) (hpX : (p:ℝ)≤3*X/4) :
    (Real.log (4/3)*Real.exp (-c*D))/Real.sqrt X ≤ blockRealColumn X (c/L) p := by
  have hpx : 0<(p:ℝ) := Nat.cast_pos.mpr hp.pos
  have hp1 : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  have hXX : 0<X := zero_lt_one.trans hX
  have hpX' : (p:ℝ)≤X := by linarith
  have hlogp := Real.log_nonneg (by linarith : (1:ℝ)≤p)
  have hw : Real.log (4/3) ≤ Real.log p * smoothedPerronWeight X p := by
    unfold smoothedPerronWeight
    split
    · rw [mul_one]; exact Real.log_le_log (by norm_num) (by linarith)
    · rename_i hh
      have hs : 0 < Real.log (Real.sqrt X) := Real.log_pos ((Real.lt_sqrt (by norm_num)).mpr (by simpa using hX))
      have hsp := Real.log_le_log (Real.sqrt_pos.mpr hXX) (le_of_not_ge hh)
      have hr : Real.log (4/3)≤Real.log (X/p) := Real.log_le_log (by norm_num)
        ((le_div_iff₀ hpx).mpr (by linarith))
      have h0 : 0 ≤ Real.log (4/3) := Real.log_nonneg (by norm_num)
      rw [←mul_div_assoc]
      apply (le_div_iff₀ hs).mpr
      rw [mul_comm (Real.log (4/3))]
      exact mul_le_mul hsp hr h0 hlogp
  have hpow : Real.exp (-c*D)/Real.sqrt X ≤ (p:ℝ)^(-(1/2+c/L)) := by
    have he := mul_le_mul_of_nonneg_right (Real.log_le_log hpx hpX') (div_pos hc hL).le
    rw [hlog] at he
    have hp' : Real.exp (-c*D) ≤ (p:ℝ)^(-(c/L)) := by
      rw [Real.rpow_def_of_pos hpx]
      apply Real.exp_le_exp.mpr
      have hid : D*L*(c/L)=c*D := by field_simp
      linarith only [he,hid]
    rw [neg_add,Real.rpow_add hpx,Real.rpow_neg hpx.le,←Real.sqrt_eq_rpow]
    rw [div_eq_mul_inv,mul_comm]
    exact mul_le_mul (inv_anti₀ (Real.sqrt_pos.mpr hpx) (Real.sqrt_le_sqrt hpX')) hp'
      (Real.exp_pos _).le (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have h := mul_le_mul hw hpow (div_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _))
    ((Real.log_nonneg (by norm_num : (1:ℝ)≤4/3)).trans hw)
  rw [blockRealColumn,show mangoldt p=Real.log p from ArithmeticFunction.vonMangoldt_apply_prime hp]
  simpa only [mul_div_assoc] using h

private theorem same_edge_sign {N p q : ℕ} (hN : 4≤N) (hpc : p.Coprime N) (hqc : q.Coprime N)
    (heq : p%N=q%N) : residueSign N p q=1 := by
  have h := (ZMod.natCast_eq_natCast_iff' ..).mpr heq
  have hn : (q : ZMod N) ≠ -(q : ZMod N) := by
    intro he
    have hh : ((2*q : ℕ) : ZMod N) = 0 := by
      rw [Nat.cast_mul,Nat.cast_ofNat,two_mul,←eq_neg_iff_add_eq_zero]
      exact he
    have hd := hqc.symm.dvd_of_dvd_mul_right ((ZMod.natCast_eq_zero_iff _ _).mp hh)
    have := Nat.le_of_dvd (by decide : 0<2) hd
    omega
  simp only [residueSign,ite_eq_left (Nat.coprime_mul_iff_left.mpr ⟨hpc,hqc⟩),h,
    ite_true,ite_eq_right hn,sub_zero]

def positiveBlockMass (N : ℕ) (X a T : ℝ) (S R : Finset ℕ) : ℝ :=
  ∑ x ∈ sameClassEdges S N, ∑ y ∈ sameClassEdges R N,
    (ratioEntryCoeff N X (a:ℂ) (a:ℂ) x * conj (ratioEntryCoeff N X (a:ℂ) (a:ℂ) y)).re *
    ‖heightWindow T ((Real.log x.2-Real.log x.1)-(Real.log y.2-Real.log y.1))‖^2

/-- Every term selected in the two blocks is a genuine positive summand
of the short-window correlation, at the unshifted grid entry (0,0). -/
theorem positiveBlockMass_lower {N : ℕ} (hN : 4≤N) {D c L X T : ℝ} (hc : 0<c) (hL : 0<L) (hX : 1<X)
    (hlog : Real.log X=D*L) (hT : 0<T) (S R : Finset ℕ)
    (hgood : ∀ p ∈ S ∪ R, p.Prime ∧ p.Coprime N ∧ (p:ℝ)≤3*X/4)
    (hnear : ∀ x∈sameClassEdges S N, ∀ y∈sameClassEdges R N,
      T*|(Real.log x.2-Real.log x.1)-(Real.log y.2-Real.log y.1)|≤1/4) :
    ((sameClassEdges S N).card:ℝ)*((sameClassEdges R N).card:ℝ)*
      ((Real.log (4/3)*Real.exp (-c*D))/Real.sqrt X)^4/4 ≤ positiveBlockMass N X (c/L) T S R := by
  let A := Real.log (4/3)*Real.exp (-c*D)/Real.sqrt X
  have hA : 0≤A := by dsimp [A]; positivity
  let b := blockRealColumn X (c/L)
  have hpair (U : Finset ℕ) (hu : U⊆S∪R) (x : ℕ×ℕ) (hx : x∈sameClassEdges U N) :
      ratioEntryCoeff N X (c/L:ℝ) (c/L:ℝ) x = ((b x.1*b x.2:ℝ):ℂ) ∧ A^2 ≤ b x.1*b x.2 := by
    obtain ⟨hi,_,hmod⟩ := mem_filter.mp hx
    obtain ⟨hp,hq⟩ := mem_product.mp hi
    obtain ⟨p1,p2,p3⟩ := hgood _ (hu hp)
    obtain ⟨q1,q2,q3⟩ := hgood _ (hu hq)
    constructor
    · simp only [ratioEntryCoeff, column_real, same_edge_sign hN p2 q2 hmod,
        Complex.conj_ofReal, mul_one, Complex.ofReal_mul, b]
    · rw [sq]
      have hp' := column_lower hc hL hX hlog p1 p3
      exact mul_le_mul hp' (column_lower hc hL hX hlog q1 q3) hA (hA.trans hp')
  unfold positiveBlockMass
  calc
    _ = ∑ _x ∈ sameClassEdges S N, ∑ _y ∈ sameClassEdges R N,A^4/4 := by simp [A]; ring
    _ ≤ _ := by
      apply sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
      obtain ⟨ex,hx'⟩ := hpair S subset_union_left x hx
      obtain ⟨ey,hy'⟩ := hpair R subset_union_right y hy
      rw [ex,ey,Complex.conj_ofReal,←Complex.ofReal_mul,Complex.ofReal_re]
      have hprod := mul_le_mul hx' hy' (sq_nonneg _) ((sq_nonneg _).trans hx')
      have hwin := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) (heightWindow_near_lower hT (hnear x hx y hy)) 2
      have hnon := mul_nonneg ((sq_nonneg _).trans hx') ((sq_nonneg _).trans hy')
      apply (mul_le_mul hprod hwin (by norm_num) hnon).trans'
      exact le_of_eq (by ring)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.positiveBlockMass_lower
