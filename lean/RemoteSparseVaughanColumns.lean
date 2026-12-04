import RemoteBilinearImbalance
import RemoteVaughanColumn

noncomputable section
open Filter Finset ArithmeticFunction ConditionalGoldbach

namespace LiLiuRemoteSelberg

def selectedColumnRow (N R : ℕ) (E : ℕ→Finset ℕ) (p j : ℕ) : ℝ :=
  (∑ b∈E p,vaughanColumn R b (j*N+p))-(∑ b∈E p,vaughanColumn R b (j*N-p))

theorem vaughan_deleted_split {n R : ℕ} (hn : 0<n) (hr : 1≤R) (E : Finset ℕ) (hE : ∀ b∈E,R<b) :
    highVaughan R n/Real.log n-(∑ b∈E,vaughanColumn R b n)=
      ∑ b∈n.divisors.filter (fun b => R<b ∧ b∉E),vaughanColumn R b n := by
  classical
  let S := n.divisors.filter (fun b => R<b)
  have heq : (∑ b∈S.filter (fun b => b∈E),vaughanColumn R b n)=∑ b∈E,vaughanColumn R b n := by
    apply sum_subset (fun b hb => (mem_filter.mp hb).2)
    intro b hb hno
    have hd : ¬b∣n := fun h => hno (mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h,hn.ne'⟩,hE b hb⟩,hb⟩)
    simp [vaughanColumn,hd]
  have hrest : S.filter (fun b => b∉E)=n.divisors.filter (fun b => R<b ∧ b∉E) := by ext; simp [S,and_assoc]
  have hsplit := sum_filter_add_sum_filter_not S (fun b => b∈E) (fun b => vaughanColumn R b n)
  rw [heq,hrest] at hsplit
  rw [vaughan_factor_columns hr]
  linarith only [hsplit]

/-- Uniformly in a row-dependent set of second factors, the columns with
the indicated total Mangoldt mass may be erased from the actual bilinear form. -/
theorem eventually_sparse_column_deletion {D H h δ ρ c a : ℝ} (hD : 1≤D) (hH : 0≤H) (hh : 0<h)
    (hδ : 0<δ) (hc : 0<c) (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      let X := Real.exp (D*L)
      let M := ⌊X⌋₊
      let A := ⌊Real.exp ((1-h)*L)⌋₊
      let R := factorCutoff N (h/4)
      ∀ E : ℕ→Finset ℕ, (∀ p, (∀ b∈E p,0<b) ∧ (∑ b∈E p,vonMangoldt b)≤(1+h*L)*Real.exp (h/8*L)) →
      ∀ r : ℕ, (r:ℝ)≤2*L^2 → ∀ t : Fin r→ℝ, (∀ j,|t j|≤H*L) → ∀ z : EuclideanSpace ℂ (Fin r),
        ‖midpointDiscrepancy N M A (longResidueCoeff X (fun j => line (c/L) (t j)) z)
          (smoothPrimeRow X (c/L) t z) (shiftWindowEnvelope N M δ ρ h) (selectedColumnRow N R E)‖≤a*‖z‖^2 := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht : Tendsto (fun x : ℝ => x*Real.exp (-(h/16)*x)) atTop (nhds 0) := by
    simpa only [Real.rpow_one] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1:ℝ) (h/16) (by positivity)
  filter_upwards [eventually_midpoint_prefix_small (ρ:=ρ) hD hH hh hδ hc ha,
    eventually_reflected_shift_scale hD hh c, (ht.comp hl).eventually_le_const (show 0<Real.log 2/(4*(1+h)) by
      exact div_pos (Real.log_pos (by norm_num)) (by positivity))] with N hpre hs hlim
  intro L X M A R E hE r hr t ht z
  obtain ⟨hn,hL1,_,_,hshort,_⟩ := hs
  have hL : 0<L := zero_lt_one.trans_le hL1
  change 2*A<N at hshort
  have hR : (R:ℝ)≤Real.exp (h/16*L) := (Nat.floor_le (Real.exp_pos _).le).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ((min_le_left ((h/4)/4) (1/8)).trans_eq (by ring)) hL.le))
  have h₂ : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hpow : (4/Real.log 2)*(1+h*L)≤Real.exp (h/16*L) := by
    change L*Real.exp (-(h/16)*L)≤Real.log 2/(4*(1+h)) at hlim
    rw [neg_mul,Real.exp_neg,←div_eq_mul_inv] at hlim
    have he := (div_le_div_iff₀ (Real.exp_pos _) (by positivity : 0<4*(1+h))).mp hlim
    rw [div_mul_eq_mul_div,div_le_iff₀ h₂]
    linarith only [he,show 1≤L from hL1]
  apply hpre r hr t ht z _ (fun p hp J => ?_)
  obtain ⟨hpa,_,hcop⟩ := mem_filter.mp hp
  have hpa' : p≤A := (mem_Icc.mp hpa).2
  have hs' : 2*p<N := by omega
  have hden : Real.log 2≤Real.log (N-p:ℕ) := Real.log_le_log (by norm_num) (by exact_mod_cast (show 2≤N-p by omega))
  have h₁ := vaughan_columns_prefix hcop hs' hn R J (E p) (hE p).1
  apply h₁.trans
  calc
    _ ≤ Real.exp (h/16*L)*(4/Real.log 2)*((1+h*L)*Real.exp (h/8*L)) := by
      gcongr
      exact (hE p).2
    _ = Real.exp (h/16*L)*((4/Real.log 2)*(1+h*L))*Real.exp (h/8*L) := by ring
    _ ≤ Real.exp (h/16*L)*Real.exp (h/16*L)*Real.exp (h/8*L) := by gcongr
    _ = _ := by rw [←Real.exp_add,←Real.exp_add]; congr 1; ring

theorem initial_column_budget {N : ℕ} {h : ℝ} (hh : 0<h) (hL : 0≤Real.log N) (R : ℕ) :
    let L := Real.log N
    let V := ⌊Real.exp (h/8*L)⌋₊
    (∑ b∈Ioc R V,vonMangoldt b)≤(1+h*L)*Real.exp (h/8*L) := by
  intro L V
  have hV := (Nat.floor_le (Real.exp_pos (h/8*L)).le)
  have hb (b : ℕ) (hb : b∈Ioc R V) : vonMangoldt b≤h/8*L := by
    have hbp : 0<b := (Nat.zero_le R).trans_lt (mem_Ioc.mp hb).1
    apply vonMangoldt_le_log.trans
    exact (Real.log_le_log (Nat.cast_pos.mpr hbp) ((Nat.cast_le.mpr (mem_Ioc.mp hb).2).trans hV)).trans_eq (Real.log_exp _)
  apply (sum_le_sum hb).trans
  simp only [sum_const,nsmul_eq_mul,Nat.card_Ioc]
  have hsize := (show ((V-R:ℕ):ℝ)≤(V:ℝ) by exact_mod_cast Nat.sub_le V R).trans hV
  exact (mul_le_mul hsize (show h/8*L≤1+h*L by nlinarith only [mul_nonneg hh.le hL]) (by positivity) (Real.exp_pos _).le).trans_eq (mul_comm ..)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.vaughan_deleted_split
#print axioms LiLiuRemoteSelberg.eventually_sparse_column_deletion
#print axioms LiLiuRemoteSelberg.initial_column_budget
