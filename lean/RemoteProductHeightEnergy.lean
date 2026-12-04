import RemoteContinuousPrimeColumn
import ConditionalGoldbach.Proofs.CharacterReferenceEnergy

noncomputable section
open Filter MeasureTheory ConditionalGoldbach LiLiuRemoteReflection
open scoped Topology

namespace LiLiuRemoteSelberg

/-- The Cauchy-weighted energy of a translated large-prime column stays at
the logarithmic scale. Its constant is independent of the height window. -/
theorem eventually_product_height_energy {u D : ℝ} (hu : 0<u) (hD : 1≤D) :
    ∃ C : ℝ, 0<C ∧ ∀ K : ℝ, 0≤K → ∀ᶠ N : ℕ in atTop,
      ∀ (_ : NeZero N), Even N → GRH N →
      ∀ t v : ℝ, |t|≤K*Real.log N → |v|≤1 →
        let S y := oddSample (largePrimeLongSample N D (line (u/Real.log N) (t+v*y)))
        Integrable (fun y : ℝ => ‖S y‖^2/(1+y^2)) ∧
        (∫ y : ℝ, ‖S y‖^2/(1+y^2)) ≤ C*(Real.log N)^2 := by
  obtain ⟨B,hB,hcol⟩ := eventually_global_large_column hu hD
  obtain ⟨A,hA,henergy⟩ := conductor_logarithm_energy_bound
  refine ⟨4*B^2*A,by positivity,?_⟩
  intro K hK
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_height_log_le hK,hcol,ht.eventually_ge_atTop 1,
    eventually_ge_atTop (2:ℕ)] with N hbase hcol hL hn
  intro inst he hg t v ht₀ hv S
  let n := (N:ℝ)
  have hn1 : 1≤n := by dsimp [n]; exact_mod_cast (show 1≤N by omega)
  have hnp : 0<n := zero_lt_one.trans_le hn1
  have hN2 : Real.exp 1 ≤ n^2 := by
    apply (Real.le_log_iff_exp_le (sq_pos_of_pos hnp)).mp
    simp only [Real.log_pow,Nat.cast_ofNat]
    change 1≤Real.log n at hL
    linarith
  obtain ⟨hi,hi'⟩ := henergy (n^2) hN2
  have h0 := hbase t ht₀
  change Real.log (n*(|t|+2)) ≤ 2*Real.log n at h0
  rw [show 2*Real.log n=Real.log (n^2) by simp only [Real.log_pow,Nat.cast_ofNat]] at h0
  have htn : |t|+2≤n := by
    have hab := (Real.log_le_log_iff (mul_pos hnp (by linarith [abs_nonneg t])) (sq_pos_of_pos hnp)).mp h0
    exact (mul_le_mul_iff_right₀ hnp).mp (by simpa [sq] using hab)
  have hfn : Continuous S := (continuous_large_prime_column N D (u/Real.log N)).comp
    (show Continuous (fun y : ℝ => t+v*y) by fun_prop)
  have hmaj (y : ℝ) :
      ‖S y‖^2/(1+y^2) ≤ B^2*(Real.log (n^2*(|y|+2))^2/(1+y^2)) := by
    have hshift : |t+v*y|+2≤n*(|y|+2) := by
      have hvy : |v*y|≤|y| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hv
      have hny := le_mul_of_one_le_left (abs_nonneg y) hn1
      linarith only [abs_add_le t (v*y),htn,hvy,hny,hn1]
    have hlog : heightLog N (t+v*y) ≤ Real.log (n^2*(|y|+2)) := by
      apply Real.log_le_log (mul_pos hnp (by linarith [abs_nonneg (t+v*y)]))
      exact (mul_le_mul_of_nonneg_left hshift hnp.le).trans_eq (by ring)
    have hnorm := (hcol inst he hg (t+v*y)).trans (mul_le_mul_of_nonneg_left hlog hB.le)
    apply (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)
      (by positivity : 0≤1+y^2)).trans_eq
    ring
  have hsmall : Integrable (fun y : ℝ => ‖S y‖^2/(1+y^2)) :=
    (hi.const_mul (B^2)).mono' ((hfn.norm.pow 2).div (by fun_prop)
      (by intro y; positivity)).aestronglyMeasurable (by
        filter_upwards [] with y
        rw [Real.norm_of_nonneg (by positivity)]
        exact hmaj y)
  refine ⟨hsmall,?_⟩
  calc
    _ ≤ ∫ y : ℝ, B^2*(Real.log (n^2*(|y|+2))^2/(1+y^2)) :=
      integral_mono hsmall (hi.const_mul (B^2)) hmaj
    _ ≤ B^2*(A*Real.log (n^2)^2) := by rw [integral_const_mul]; gcongr
    _ = _ := by rw [Real.log_pow]; dsimp only [n]; ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_product_height_energy
