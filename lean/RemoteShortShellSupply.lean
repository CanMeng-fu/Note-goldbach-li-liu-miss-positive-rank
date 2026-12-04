import RemoteDyadicPairedPrimes

noncomputable section
open Finset Filter

namespace LiLiuRemoteSelberg

theorem shell_interval_card_of_theta {N J m : ℕ} (hN : 2≤N) (hm : 0 < m) (hmJ : m≤J)
    (hmax : 4*J*N≤N^2) (hθ : ((m*N:ℕ):ℝ)/2 ≤ Chebyshev.theta ((J+m)*N:ℕ)-Chebyshev.theta (J*N:ℕ)) :
    ((m*N:ℕ):ℝ) ≤ 4*Real.log N*((shellIntervalPrimes N J m).card:ℝ) := by
  let X := J*N
  let Y := (J+m)*N
  let S := (Ioc X Y).filter Nat.Prime
  have hX : 0<X := Nat.mul_pos (hm.trans_le hmJ) (by omega)
  have hXY : X≤Y := Nat.mul_le_mul_right N (Nat.le_add_right ..)
  have hYX : Y≤2*X := by dsimp only [X,Y]; rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right N (by omega)
  have heq : Chebyshev.theta Y-Chebyshev.theta X = ∑ p∈S,Real.log p := by
    simp only [Chebyshev.theta,S,sum_filter,Nat.floor_natCast]
    linarith only [sum_Ioc_consecutive (fun p : ℕ => if p.Prime then Real.log (p:ℝ) else 0) (Nat.zero_le X) hXY]
  have hnon : ¬Y.Prime := Nat.not_prime_mul (by omega) (by omega)
  have hsub : S⊆shellIntervalPrimes N J m := by
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    have hxy := mem_Ioc.mp hp
    have hne : p≠Y := fun h => hnon (h ▸ hp')
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hxy.1.le,lt_of_le_of_ne hxy.2 hne⟩,hp'⟩
  have hYmax : Y≤N^2 := hYX.trans ((show 2*X≤4*J*N by dsimp only [X]; nlinarith only [Nat.zero_le (J*N)]).trans hmax)
  have hlogY : Real.log Y≤2*Real.log N := by
    have hh := Real.log_le_log (Nat.cast_pos.mpr (hX.trans_le hXY)) (Nat.cast_le.mpr hYmax : (Y:ℝ)≤_)
    simpa only [Nat.cast_pow,Real.log_pow,Nat.cast_ofNat] using hh
  have hsum : (∑ p∈S,Real.log p)≤(S.card:ℝ)*(2*Real.log N) := by
    calc
      _ ≤ ∑ _p∈S,2*Real.log N := sum_le_sum fun p hp => (Real.log_le_log (Nat.cast_pos.mpr (mem_filter.mp hp).2.pos)
        (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hp).1).2)).trans hlogY
      _ = _ := by simp
  change _ ≤ Chebyshev.theta Y-Chebyshev.theta X at hθ
  rw [heq] at hθ
  have hh := (hθ.trans hsum).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub))
    (mul_nonneg (by norm_num) (Real.log_natCast_nonneg N)))
  linarith only [hh]

/-- Prime supply on consecutive conductor intervals of relative length as
small as 1 / log(N)^2, uniformly in the block position. -/
theorem eventually_short_shell_supply :
    ∀ᶠ N : ℕ in atTop, ∀ J m : ℕ, 0 < m → m≤J → 4*J*N≤N^2 →
      (J:ℝ)≤(m:ℝ)*(Real.log N)^2 →
        ((m*N:ℕ):ℝ)≤4*Real.log N*((shellIntervalPrimes N J m).card:ℝ) := by
  obtain ⟨X₀,hP⟩ := eventually_atTop.mp LiLiuThetaShortIntervals.central_short_theta_mass
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (max 2 X₀),hl.eventually_ge_atTop 2] with N hn hL2
  intro J m hm hmJ hmax hlen
  let X := J*N
  let Y := (J+m)*N
  let Z := m*N
  let L := Real.log N
  let k := max 1 ⌊(Real.log (4*X:ℕ))^2⌋₊
  have hN : 2≤N := (le_max_left ..).trans hn
  have hJ : 1≤J := hm.trans_le hmJ
  have hNX : N≤X := by simpa only [one_mul] using Nat.mul_le_mul_right N hJ
  have hX : 0<X := (Nat.zero_lt_of_lt hN).trans_le hNX
  have hZ : 0<(Z:ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hm (by omega))
  have hY : Y=X+Z := Nat.add_mul .. 
  have h4 : N≤4*X := by omega
  have hlog := Real.log_le_log (Nat.cast_pos.mpr (by omega : 0<N)) (Nat.cast_le.mpr h4)
  have hk' : (⌊(Real.log (4*X:ℕ))^2⌋₊:ℝ) ≤ k := Nat.cast_le.mpr (le_max_right ..)
  have hk : L^2≤2*(k:ℝ) := by
    have hfloor := Nat.lt_floor_add_one ((Real.log (4*X:ℕ))^2)
    have hsq := pow_le_pow_left₀ (Real.log_natCast_nonneg N) hlog 2
    change L^2≤_ at hsq
    have hk1 : (1:ℝ)≤k := by exact_mod_cast (le_max_left 1 _)
    linarith only [hfloor,hsq,hk',hk1]
  have hlen' : (X:ℝ)≤(Z:ℝ)*L^2 := by
    simpa only [X,Z,Nat.cast_mul,mul_right_comm] using mul_le_mul_of_nonneg_right hlen (Nat.cast_nonneg (α:=ℝ) N)
  have hkpos : 0<(k:ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans_le (le_max_left ..))
  have hYX : Y≤2*X := by dsimp only [X,Y]; rw [←Nat.mul_assoc]; exact Nat.mul_le_mul_right N (by omega)
  have hXY : X≤Y := by omega
  have hP' := hP (4*X) ((le_max_right _ _).trans (hn.trans h4)) X Y (by push_cast; linarith) (by
    have hh : (Y:ℝ)≤2*(X:ℝ) := by exact_mod_cast hYX
    push_cast; linarith only [hh,Nat.cast_nonneg (α:=ℝ) X]) (by
    change _/(200*(k:ℝ)) ≤ _
    apply (div_le_iff₀ (by positivity : 0<200*(k:ℝ))).mpr
    rw [hY,Nat.cast_add,add_sub_cancel_left]
    push_cast
    nlinarith only [hlen'.trans (mul_le_mul_of_nonneg_left hk hZ.le),mul_pos hZ hkpos])
  apply shell_interval_card_of_theta hN hm hmJ hmax
  exact (show (Z:ℝ)/2=((Y:ℝ)-X)/2 by rw [hY,Nat.cast_add,add_sub_cancel_left]).le.trans hP'

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.shell_interval_card_of_theta
#print axioms LiLiuRemoteSelberg.eventually_short_shell_supply
