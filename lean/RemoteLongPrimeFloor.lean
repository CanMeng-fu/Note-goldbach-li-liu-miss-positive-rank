import RemotePolynomialBandUpper
import RemotePrunedBandComparison
import RemotePrunedDiagonalRows
import RemoteFrozenModelGain

noncomputable section
open Filter Finset Complex
open scoped Topology ComplexConjugate

namespace LiLiuRemoteSelberg

/-- For every fixed exponent above one, the full diagonal of the remote
primes costs an arbitrarily small prescribed fraction of the frozen gain. -/
theorem eventually_bandCost_small {a η : ℝ} (ha : 1<a) (hη : 0<η) :
    ∀ᶠ c : ℝ in atTop, 1<c ∧ 2≤a*c ∧ 2*bandCost a c ≤ η*modelGain c := by
  let d := 2*(a-1)
  have hd : 0<d := by dsimp [d]; linarith
  have ht : Tendsto (fun c : ℝ => c^2*Real.exp (-d*c)) atTop (𝓝 0) := by
    simpa only [Real.rpow_natCast] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2:ℕ) d hd
  have he : 0 < η*Real.exp (-2)/(1024*a^2) := by positivity
  filter_upwards [ht.eventually_lt_const he,eventually_gt_atTop (2:ℝ)] with c hlim hc
  have hcp : 0<c := by linarith
  have hac : 2≤a*c := by nlinarith only [ha,hc,mul_nonneg (by linarith : 0≤a-1) hcp.le]
  have hceil : (⌈a*c⌉₊:ℝ) ≤ 2*(a*c) := by linarith only [Nat.ceil_lt_add_one (show 0≤a*c by linarith),hac]
  refine ⟨by linarith,hac,?_⟩
  have hdec : Real.exp (-2*c*a)=Real.exp (-d*c)*Real.exp (-c)^2 := by
    rw [sq,←Real.exp_add,←Real.exp_add]
    unfold d
    congr 1
    ring
  have hm : 1024*a^2*(c^2*Real.exp (-d*c)) ≤ η*Real.exp (-2) := by
    have h := (lt_div_iff₀ (show 0<1024*a^2 by positivity)).mp hlim
    linarith only [h]
  have hcnt := mul_le_mul_of_nonneg_left hceil (show 0≤512*a*c*Real.exp (-d*c) by positivity)
  have hres : 512*a*c*(⌈a*c⌉₊:ℝ)*Real.exp (-d*c) ≤ η*Real.exp (-2) := by
    linarith only [hcnt,hm]
  unfold bandCost modelGain
  rw [hdec]
  field_simp [hcp.ne']
  rw [show -(c*d) = -d*c by ring]
  linarith only [hres]

/-- With any further pruning and an arbitrary common height translation,
the signed block in which both primes exceed N^a has a small negative part
on the entire growing grid. The upper exponent may be chosen after c. -/
theorem eventually_long_prime_floor {a η : ℝ} (ha : 1<a) (hη : 0<η) :
    ∀ᶠ c : ℝ in atTop, 1<c ∧ ∀ D : ℝ, 0<D →
      ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → let L := Real.log N
        ∀ r : ℕ, (r:ℝ)≤2*L^2 → ∀ (v : ℝ) (P : ℕ → Prop) [DecidablePred P]
        (z : EuclideanSpace ℂ (Fin r)),
          -(η*modelGain c)*L^2*‖z‖^2 ≤ prunedPrimeForm N D
            (fun j : Fin r => shiftPoint c L v j) z (fun n => P n ∨ (n:ℝ)≤Real.exp (a*L)) := by
  filter_upwards [eventually_bandCost_small ha (half_pos hη)] with c h
  obtain ⟨hc,hac,hcost⟩ := h
  have hg := modelGain_pos (zero_lt_one.trans hc)
  refine ⟨hc,?_⟩
  intro D hD
  filter_upwards [eventually_polynomial_band_upper (zero_lt_one.trans ha) (zero_lt_one.trans hc)
    hac (mul_pos (half_pos hη) hg) D,eventually_ge_atTop (4:ℕ)] with N hband hn
  intro inst he L r hr v P dec z
  let X := Real.exp (D*L)
  let A := Real.exp (a*L)
  let s (j : Fin r) := shiftPoint c L v j
  let R (n : ℕ) := P n ∨ (n:ℝ)≤A
  have hL : 0<L := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hX : 1<X := Real.one_lt_exp_iff.mpr (mul_pos hD hL)
  have hcmp := pruned_rows_le_prime_band (N:=N) hX A X c L v R (by
    intro p hp _ _ hkeep
    exact ⟨lt_of_not_ge (fun hh => hkeep (Or.inr hh)),(Nat.le_floor_iff (Real.exp_pos _).le).mp (mem_Icc.mp hp).2⟩) z
  change prunedPrimeDiagonal N X s z R ≤ gridBandEnergy N a D c z at hcmp
  have hdiag := hcmp.trans (hband r hr z)
  have hneg := neg_prunedPrimeDiagonal_le he hn D s z R
  change -prunedPrimeDiagonal N X s z R ≤ _ at hneg
  have hc' : 2*bandCost a c+η/2*modelGain c ≤ η*modelGain c := by linarith only [hcost]
  change _ ≤ prunedPrimeForm N D s z R
  linarith only [hneg,hdiag,mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' (sq_nonneg L)) (sq_nonneg ‖z‖)]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_bandCost_small
#print axioms LiLiuRemoteSelberg.eventually_long_prime_floor
