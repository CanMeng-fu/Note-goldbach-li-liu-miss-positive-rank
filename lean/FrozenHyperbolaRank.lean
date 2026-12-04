import FrozenPresetShortRank
import RemoteHyperbolaForm
import RemoteHyperbolaScale

noncomputable section
open Filter Finset MeasureTheory LiLiuPositiveRank LiLiuFrozenReduction
open scoped Topology

namespace LiLiuRemoteSelberg

def hyperbolaCutoff (N : ℕ) : ℝ := ((N:ℝ)/(1+Real.log N)^5)^2

theorem eventually_power_le_hyperbola {δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ N : ℕ in atTop, Real.exp ((2-δ)*Real.log N) ≤ hyperbolaCutoff N := by
  filter_upwards [eventually_hyperbola_scale hδ zero_lt_one zero_lt_one,
    eventually_ge_atTop (1:ℕ)] with N h hn
  have hN : 0<(N:ℝ) := by exact_mod_cast hn
  have h1 : 0<1+Real.log N := by linarith only [Real.log_natCast_nonneg N]
  have hh := (div_le_iff₀ hN).mp h
  have hs : Real.sqrt (Real.exp ((2-δ)*Real.log N)) ≤ (N:ℝ)/(1+Real.log N)^5 := by
    apply (le_div_iff₀ (pow_pos h1 5)).mpr
    simpa only [one_mul,mul_one,mul_comm] using hh
  simpa only [Real.sq_sqrt (Real.exp_pos _).le,hyperbolaCutoff] using
    pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2

/-- The restriction on the product permits an arbitrary mask in addition
to the frozen endpoints. The error bound holds on every coefficient vector. -/
theorem eventually_small_product_form {D η : ℝ} (hD : 1≤D) (hη : 0<η) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N →
      let L := Real.log N
      let X := Real.exp (D*L)
      ∀ (r : ℕ), (r:ℝ)≤2*L^2 → ∀ s : Fin r → ℂ, (∀ i, 0≤(s i).re) →
      ∀ z : EuclideanSpace ℂ (Fin r), ∀ (Q : ℕ → ℕ → Prop) [DecidableRel Q],
        (∀ n m, Q n m → 0 < n ∧ 0 < m ∧ n≠m ∧ (n:ℝ)*m≤hyperbolaCutoff N) →
        |maskedResidueForm N ⌊X⌋₊ X s z Q| ≤ η*L^2*‖z‖^2 := by
  have hDp := zero_lt_one.trans_le hD
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (4:ℕ),ht.eventually_ge_atTop (24*D^4/η)] with N hn hwide
  intro inst he L X r hr s hs z Q _ hQ
  let M := ⌊X⌋₊
  have hNp : 0<(N:ℝ) := by exact_mod_cast (by omega : 0<N)
  have hL : 0<L := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hX : 1<X := Real.one_lt_exp_iff.mpr (mul_pos hDp hL)
  have hM : N≤M := by
    apply Nat.le_floor
    exact (Real.exp_log hNp).symm.le.trans (Real.exp_le_exp.mpr (le_mul_of_one_le_left hL.le hD))
  have hlog : Real.log M≤D*L := (Real.log_le_log
    (Nat.cast_pos.mpr (show 0<M by omega)) (Nat.floor_le (Real.exp_pos _).le)).trans_eq (Real.log_exp _)
  have h1 : 0<1+L := by linarith
  have h4 := pow_le_pow_left₀ (by linarith only [Real.log_natCast_nonneg M] : 0≤1+Real.log M)
    (show 1+Real.log M≤D*(1+L) by linarith only [hD,hlog]) 4
  have hcut : Real.sqrt (hyperbolaCutoff N) = (N:ℝ)/(1+L)^5 :=
    Real.sqrt_sq (div_nonneg hNp.le (pow_pos h1 5).le)
  have hcoef : 12*(1+Real.log M)^4*Real.sqrt (hyperbolaCutoff N)/(N:ℝ) ≤ η/2 := by
    rw [hcut]
    calc
      _ ≤ 12*(D*(1+L))^4*((N:ℝ)/(1+L)^5)/(N:ℝ) := by gcongr
      _ = 12*D^4/(1+L) := by field_simp
      _ ≤ η/2 := by
        apply (div_le_iff₀ h1).mpr
        have hw := (div_le_iff₀ hη).mp hwide
        change 24*D^4≤L*η at hw
        linarith only [hw,hη]
  have h := masked_hyperbola_bound he hn hM hX s hs z Q hQ
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact (mul_le_mul hcoef hr (Nat.cast_nonneg r) (half_pos hη).le).trans_eq (by ring)

def hyperbolaEdges (N : ℕ) (c L D h A : ℝ) (n m : ℕ) : Prop :=
  (largePrimeAt N n ∧ largePrimeAt N m ∧ n≠m ∧ (0 < n ∨ 0 < m)) ∧
    ¬excludedPrimeBands c L D h n ∧ ¬excludedPrimeBands c L D h m ∧ ((n:ℝ)≤A ∨ (m:ℝ)≤A)

noncomputable instance (N : ℕ) (c L D h A : ℝ) : DecidableRel (hyperbolaEdges N c L D h A) :=
  fun _ _ => by unfold hyperbolaEdges; infer_instance

def LargeProductFloor (a c K D h : ℝ) (N k : ℕ) : Prop :=
  let L := Real.log N
  let X := Real.exp (D*L)
  let r := 2*k
  ∃ v : ℝ, |v|≤K*L ∧ ∃ V : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
    (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ V):ℝ) ≤ (r:ℝ)/16 ∧ ∀ z ∈ V,
      -(modelGain c/256)*L^2*‖z‖^2 ≤ maskedResidueForm N ⌊X⌋₊ X
        (fun j : Fin r => shiftPoint c L v j) z (fun n m =>
          hyperbolaEdges N c L D h (Real.exp (a*L)) n m ∧ hyperbolaCutoff N < (n:ℝ)*m)

theorem large_product_floor_suffices {a D K : ℝ} (ha : 1<a) (hD : 4<D) (hK : 0≤K) :
    ∀ᶠ c : ℝ in atTop, 1<c ∧ ∃ h : ℝ, 0<h ∧
      ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
        frozenLocalGRH N → let k := max 1 ⌊(Real.log N)^2⌋₊
        trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*singularSeries N/(32*(k:ℝ)) →
          LargeProductFloor a c K D h N k) → Goal) := by
  filter_upwards [preset_short_incident_suffices ha hD hK] with c hcrit
  obtain ⟨hc,h,hh,hcrit⟩ := hcrit
  have hcp := zero_lt_one.trans hc
  have hg : 0 < modelGain c/256 := by positivity [modelGain_pos hcp]
  refine ⟨hc,h,hh,fun hlarge => hcrit ?_⟩
  filter_upwards [hlarge,eventually_small_product_form (by linarith : 1≤D) hg,
    eventually_twice_frozen_rank_le,eventually_ge_atTop (2:ℕ)] with N hlow hsmall hsize hn
  intro inst he hN hgrh k hm
  let L := Real.log N
  let X := Real.exp (D*L)
  let r := 2*k
  obtain ⟨v,hv,V,hd,hV⟩ := hlow inst he hN hgrh hm
  refine ⟨v,hv,V,hd,?_⟩
  intro z hz
  let s (j : Fin r) := shiftPoint c L v j
  let E := hyperbolaEdges N c L D h (Real.exp (a*L))
  let Q (n m : ℕ) := E n m ∧ (n:ℝ)*m ≤ hyperbolaCutoff N
  let R (n m : ℕ) := E n m ∧ hyperbolaCutoff N < (n:ℝ)*m
  let F (Q : ℕ → ℕ → Prop) [DecidableRel Q] := maskedResidueForm N ⌊X⌋₊ X s z Q
  have hL : 0<L := Real.log_pos (by exact_mod_cast hn)
  have hq := hsmall inst he r hsize s (fun j => by
    simpa [s,shiftPoint,ConditionalGoldbach.line] using (div_nonneg hcp.le hL.le)) z Q
    (fun n m hnm => ⟨hnm.1.1.1.1.pos,hnm.1.1.2.1.1.pos,hnm.1.1.2.2.1,hnm.2⟩)
  have hp := hV z hz
  change -(modelGain c/256)*L^2*‖z‖^2 ≤ F R at hp
  change |F Q| ≤ modelGain c/256*L^2*‖z‖^2 at hq
  have hsplit : F E = F Q + F R := by
    unfold F maskedResidueForm
    simp only [←sum_add_distrib]
    apply sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
    rcases le_or_gt ((n:ℝ)*m) (hyperbolaCutoff N) with hb | hb
    · simp [Q,R,hb,not_lt.mpr hb]
    · simp [Q,R,hb,not_le.mpr hb]
  change -(modelGain c/128)*L^2*‖z‖^2 ≤ F E
  linarith only [hsplit,hp,(abs_le.mp hq).1]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.large_product_floor_suffices
#print axioms LiLiuRemoteSelberg.eventually_small_product_form
#print axioms LiLiuRemoteSelberg.eventually_power_le_hyperbola
