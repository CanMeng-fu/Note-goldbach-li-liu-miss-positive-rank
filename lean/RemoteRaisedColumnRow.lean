import RemoteRaisedFactorColumn
import RemoteMonotoneMidpoint
import RemoteMidpointPrefixScale

noncomputable section
open Finset ArithmeticFunction ConditionalGoldbach
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

def raisedColumnDifference (N R U p b j : ℕ) : ℝ :=
  cutFactorColumn R U b (j*N+p)-cutFactorColumn R U b (j*N-p)

theorem cut_factor_column_zero {R U b n : ℕ} (hb : 0<b) (hn : n≤U*b) :
    cutFactorColumn R U b n=0 := by
  have hh : n/b≤U := (Nat.div_le_div_right hn).trans_eq (Nat.mul_div_cancel _ hb)
  simp [cutFactorColumn,not_lt.mpr hh]

/-- The lower bound on the first factor places the midpoint beyond half
the product U*b, including when only one reflected endpoint contributes. -/
theorem raised_column_row_bound {N M p b U : ℕ} (hN : 4≤N) (hp : p.Coprime N) (hs : 2*p<N)
    (hb : 0<b) (hU : 0<U) (R r : ℕ) {X σ T B δ ρ h : ℝ}
    (hX : 1<X) (hx : 1≤Real.log X) (hσ : 0≤σ) (hσ1 : σ≤1) (hT : 0≤T) (hB : 1≤B) (hδ : 0<δ)
    (hbp : Real.log p≤B) (hub : Real.log (U*b:ℕ)≤B)
    (htop : ∀ j∈Icc 1 (M+1), Real.log (j*N:ℕ)≤B) (t : Fin r→ℝ) (ht : ∀ i, |t i|≤T)
    (z : EuclideanSpace ℂ (Fin r)) :
    let f := longResidueCoeff X (fun i => line σ (t i)) z
    let F := smoothPrimeRow X σ t z
    let W := shiftWindowEnvelope N M δ ρ h
    let d := raisedColumnDifference N R U p b
    ‖∑ j∈Icc 1 (M+1), f p*((W p (j*N+p)*d j:ℝ):ℂ)*conj (F (j*N))‖ ≤
      (38*(R:ℝ)*(4/Real.log 2)*(1+T)*B^3*(r:ℝ)^2*‖z‖^2)*
        (vonMangoldt b/(Real.sqrt p*Real.sqrt U*Real.sqrt b)) := by
  intro f F W d
  let Z := (U*b+1)/2
  let y (j : ℕ) := max Z (j*N)
  have hprod := Nat.mul_pos hU hb
  have hZ : 0<Z := by dsimp only [Z]; omega
  have hZle : Z≤U*b := by dsimp only [Z]; omega
  have hZlog : Real.log Z≤B := (Real.log_le_log (Nat.cast_pos.mpr hZ) (Nat.cast_le.mpr hZle)).trans hub
  have hy : Monotone y := fun j k hj => max_le_max_left _ (Nat.mul_le_mul_right _ hj)
  have hvar := monotone_row_variation y hy hZ (fun j _ => le_max_left ..) hX hx hσ hσ1 hT hB t ht z
    (fun j hj => by rcases le_total Z (j*N) with hh|hh
                    · simpa [y,max_eq_right hh] using htop j hj
                    · simpa [y,max_eq_left hh] using hZlog)
  let P := (R:ℝ)*(4/Real.log 2)*vonMangoldt b
  have hl : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hd : ∀ j, |∑ i∈Icc 1 j,d i|≤P := by
    intro j
    apply (cut_factor_column_prefix hp hs hN hb R U j).trans
    have hg : Real.log 2≤Real.log (N-p:ℕ) := Real.log_le_log (by norm_num) (by exact_mod_cast (show 2≤N-p by omega))
    dsimp only [P]; gcongr
  have hp0 : 0≤P := by dsimp [P]; positivity
  have hL : 0<Real.log N := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hAb := reflected_abel_bound (J:=M) d (fun j => W p (j*N+p)) (fun j => F (y j))
    hp0 hd (fun j => shift_window_envelope_abs_le hδ N M ρ h p (j*N+p)) (by positivity)
    hvar.1 (shift_envelope_step_variation (ρ:=ρ) (h:=h) hL hδ M p M) hvar.2
  have heq (j : ℕ) (hj : j∈Icc 1 (M+1)) :
      f p*((W p (j*N+p)*d j:ℝ):ℂ)*conj (F (j*N)) =
      f p*((d j:ℂ)*(W p (j*N+p):ℂ)*conj (F (y j))) := by
    by_cases hmid : Z≤j*N
    · simp only [y,max_eq_right hmid]; push_cast; ring
    · have hm := le_mul_of_one_le_left (Nat.zero_le N) (mem_Icc.mp hj).1
      have hcut : j*N+p≤U*b := by dsimp only [Z] at hmid; omega
      have hz : d j=0 := by
        dsimp only [d,raisedColumnDifference]
        rw [cut_factor_column_zero hb hcut,cut_factor_column_zero hb (by omega : j*N-p≤U*b),sub_self]
      simp [hz]
  rw [sum_congr rfl heq,←mul_sum,norm_mul]
  apply (mul_le_mul (short_row_norm hX hσ t z hbp) hAb (norm_nonneg _) (by positivity)).trans
  have hsp : 0<Real.sqrt p := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by
    by_contra! hz
    have hn1 : N=1 := by simpa [Nat.eq_zero_of_le_zero hz] using hp
    omega))
  have hsZ : 0<Real.sqrt Z := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hZ)
  have hsU : 0<Real.sqrt U := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hU)
  have hsb : 0<Real.sqrt b := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hb)
  have hsprod : Real.sqrt U*Real.sqrt b≤2*Real.sqrt Z := by
    rw [←Real.sqrt_mul (Nat.cast_nonneg U)]
    have hno : (U:ℝ)*b≤4*(Z:ℝ) := by exact_mod_cast (show U*b≤4*Z by dsimp only [Z]; omega)
    have hs4 : Real.sqrt 4=2 := by norm_num
    simpa [Real.sqrt_mul (by norm_num : (0:ℝ)≤4),hs4] using Real.sqrt_le_sqrt hno
  let K := (1+T)*B
  have hk : 1≤K := one_le_mul_of_one_le_of_one_le (by linarith only [hT]) hB
  have hcoef : 3*(r:ℝ)*‖z‖*B/Real.sqrt Z + 16*(1+T)*B^2*(r:ℝ)*‖z‖/Real.sqrt Z ≤
      19*(1+T)*B^2*(r:ℝ)*‖z‖/Real.sqrt Z := by
    rw [←add_div]
    apply div_le_div_of_nonneg_right _ hsZ.le
    dsimp only [K] at hk
    linear_combination (3*(r:ℝ)*‖z‖*B)*(hk)
  have hden : (Real.sqrt Z)⁻¹≤2/(Real.sqrt U*Real.sqrt b) :=
    by rw [←one_div]; exact (div_le_div_iff₀ hsZ (mul_pos hsU hsb)).mpr (by linarith only [hsprod])
  calc
    _ ≤ ((r:ℝ)*‖z‖*B/Real.sqrt p)*(P*(19*(1+T)*B^2*(r:ℝ)*‖z‖/Real.sqrt Z)) := by
      gcongr
      convert hcoef using 1 <;> ring
    _ = (19*(R:ℝ)*(4/Real.log 2)*(1+T)*B^3*(r:ℝ)^2*‖z‖^2)*(vonMangoldt b/Real.sqrt p)*(Real.sqrt Z)⁻¹ := by dsimp only [P]; ring
    _ ≤ (19*(R:ℝ)*(4/Real.log 2)*(1+T)*B^3*(r:ℝ)^2*‖z‖^2)*(vonMangoldt b/Real.sqrt p)*(2/(Real.sqrt U*Real.sqrt b)) := by gcongr
    _ = _ := by ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.raised_column_row_bound
