import RemoteImbalanceHeightExpansion
import RemoteShiftVariationScale

noncomputable section
open Filter Finset ConditionalGoldbach
open scoped Topology

namespace LiLiuRemoteSelberg

/-- All imbalance frequencies lie in a positive logarithmic band. Their
absolute coefficient mass becomes negligible after the stated damping. -/
theorem eventually_imbalance_height_mass {D h a : ℝ} (hD : 1 ≤ D) (hh : 0 < h) (ha : 0 < a) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      let X := Real.exp (D*L)
      let M := ⌊X⌋₊
      let A := ⌊Real.exp ((1-h)*L)⌋₊
      let S := shortShiftPrimes N A ×ˢ Icc 1 (M+1)
      (∀ e ∈ S, h*L ≤ Real.log (e.2*N : ℕ)-Real.log e.1 ∧
        Real.log (e.2*N : ℕ)-Real.log e.1 ≤ (D+3)*L) ∧
      ∀ r : ℕ, (r : ℝ) ≤ 2*L^2 → ∀ σ : ℝ, 0 ≤ σ →
        ∀ (t : Fin r → ℝ) (z : EuclideanSpace ℂ (Fin r)) (W : ℕ → ℕ → ℝ),
        (∀ p q, |W p q| ≤ 1) →
        (∑ e ∈ S, ‖imbalanceHeightCoeff N X σ t z W e.1 e.2‖)*Real.exp (-(D+2)*L) ≤
          a*‖z‖^2 := by
  let C := 8*(D+3)^2
  have hC : 0 < C := by dsimp [C]; positivity
  have ht : Tendsto (fun x : ℝ => x^6 * Real.exp (-x)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast, neg_one_mul] using
      tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (6 : ℕ) 1 zero_lt_one
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_reflected_shift_scale hD hh 1,
    (ht.comp hl).eventually_le_const (div_pos ha hC)] with N hscale hsmall
  intro L X M A S
  obtain ⟨hN,hL1,_,_,hshort,hlogs⟩ := hscale
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hNp : 0 < N := by omega
  have hNr : 0 < (N:ℝ) := Nat.cast_pos.mpr hNp
  have hX : 1 < X := Real.one_lt_exp_iff.mpr (mul_pos (zero_lt_one.trans_le hD) hL)
  have haL : (A:ℝ) ≤ Real.exp ((1-h)*L) := Nat.floor_le (Real.exp_pos _).le
  have hpn {p : ℕ} (hp : p ∈ shortShiftPrimes N A) : p ∈ Icc 1 A := (mem_filter.mp hp).1
  have hbase {j : ℕ} (hj : j ∈ Icc 1 (M+1)) : N ≤ j*N := by
    simpa only [one_mul] using Nat.mul_le_mul_right N (mem_Icc.mp hj).1
  constructor
  · rintro ⟨p,j⟩ he
    obtain ⟨hp,hj⟩ := mem_product.mp he
    have hpI := hpn hp
    have hlogp := Real.log_le_log (Nat.cast_pos.mpr (mem_Icc.mp hpI).1)
      ((Nat.cast_le.mpr (mem_Icc.mp hpI).2).trans haL)
    rw [Real.log_exp] at hlogp
    have hlogj : L ≤ Real.log (j*N : ℕ) := Real.log_le_log hNr (Nat.cast_le.mpr (hbase hj))
    have hu := (hlogs p hpI j hj).2.1
    change h*L ≤ Real.log (j*N : ℕ)-Real.log p ∧ Real.log (j*N : ℕ)-Real.log p ≤ (D+3)*L
    exact ⟨by linarith only [hlogp,hlogj],(sub_le_self _ (Real.log_natCast_nonneg _)).trans hu⟩
  · intro r hr σ hσ t z W hW
    let B := (D+3)*L
    let Z := (r:ℝ)*‖z‖*B
    have hB : 0 ≤ B := mul_nonneg (by linarith) hL.le
    have hZ : 0 ≤ Z := by dsimp [Z]; positivity
    have hroot {k : ℕ} (hk : 1 ≤ k) : 1 ≤ Real.sqrt k := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hk : (1:ℝ) ≤ k)
    have hflag (n m : ℕ) : |primeFlag n-primeFlag m| ≤ 1 := by
      unfold primeFlag
      split_ifs <;> norm_num
    have hco (e : ℕ × ℕ) (he : e ∈ S) : ‖imbalanceHeightCoeff N X σ t z W e.1 e.2‖ ≤ Z^2 := by
      obtain ⟨p,j⟩ := e
      obtain ⟨hp,hj⟩ := mem_product.mp he
      have hpI := hpn hp
      obtain ⟨hpB,hjB,_,_⟩ := hlogs p hpI j hj
      have hf : ‖longResidueCoeff X (fun k => line σ (t k)) z p‖ ≤ Z :=
        (short_row_norm hX hσ t z hpB).trans (div_le_self hZ (hroot (mem_Icc.mp hpI).1))
      have hF : ‖smoothPrimeRow X σ t z (j*N)‖ ≤ Z :=
        (smoothPrimeRow_norm_le hX hσ t z hjB).trans (div_le_self hZ (hroot (hNp.trans_le (hbase hj))))
      have hwf : |W p (j*N+p) * (primeFlag (j*N+p)-primeFlag (j*N-p))| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (hW ..)).trans (hflag ..)
      dsimp only [imbalanceHeightCoeff]
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_conj,sq]
      exact mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _) hwf).trans hf) hF (norm_nonneg _) hZ
    have hprime : (shortShiftPrimes N A).card ≤ A := by
      calc
        _ ≤ (Icc 1 A).card := card_le_card (fun p hp => hpn hp)
        _ = A := by simp
    have hM : (M:ℝ) ≤ X := Nat.floor_le (Real.exp_pos _).le
    have hA : (A:ℝ) ≤ (N:ℝ) := by
      change 2*A<N at hshort
      exact_mod_cast (show A≤N by omega)
    have hcard : (S.card:ℝ) ≤ 2*Real.exp ((D+1)*L) := calc
      _ = ((shortShiftPrimes N A).card:ℝ)*((M:ℝ)+1) := by
        simp only [S,card_product,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
      _ ≤ (N:ℝ)*(2*X) := mul_le_mul ((Nat.cast_le.mpr hprime).trans hA) (by linarith only [hM,hX])
        (by positivity) hNr.le
      _ = _ := by
        rw [show (D+1)*L = D*L+L by ring,Real.exp_add,show Real.exp L = (N:ℝ) from Real.exp_log hNr]
        dsimp only [X]; ring
    have hsum : (∑ e ∈ S, ‖imbalanceHeightCoeff N X σ t z W e.1 e.2‖) ≤
        2*Real.exp ((D+1)*L)*Z^2 := calc
      _ ≤ ∑ _e ∈ S, Z^2 := sum_le_sum hco
      _ = (S.card:ℝ)*Z^2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
    have hprod : Real.exp ((D+1)*L) * Real.exp (-(D+2)*L) = Real.exp (-L) := by
      rw [←Real.exp_add]; congr 1; ring
    change L^6*Real.exp (-L) ≤ a/C at hsmall
    calc
      _ ≤ (2*Real.exp ((D+1)*L)*Z^2)*Real.exp (-(D+2)*L) :=
        mul_le_mul_of_nonneg_right hsum (Real.exp_pos _).le
      _ = 2*(r:ℝ)^2*B^2*Real.exp (-L)*‖z‖^2 := by
        rw [←hprod]; dsimp only [Z]; ring
      _ ≤ 2*(2*L^2)^2*B^2*Real.exp (-L)*‖z‖^2 := by gcongr
      _ = (L^6*Real.exp (-L)*C)*‖z‖^2 := by dsimp only [B,C]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_div_iff₀ hC).mp hsmall) (sq_nonneg _)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_imbalance_height_mass
