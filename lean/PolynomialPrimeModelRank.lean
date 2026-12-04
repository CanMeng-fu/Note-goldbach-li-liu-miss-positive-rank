import RemotePolynomialPrefix
import RemotePowerFullForm
import RemotePrunedPrimeForm
import RemoteHardyTraceSmall
import FrozenPeriodicPrimeRank

noncomputable section
open Filter Finset ConditionalGoldbach LiLiuRemoteReflection
open GoldbachSpectral435.FiniteDiscrepancy (residueSign offDiagonalSign)
open scoped Topology ComplexConjugate

namespace LiLiuRemoteSelberg

/-- The whole genuine prime off-diagonal at every cutoff between N and N^(1+h). -/
theorem eventually_power_prime_form_small {c θ : ℝ} (hc : 0<c) (hθ : 0<θ) :
    ∃ h : ℝ, 0<h ∧ ∀ A : ℝ, 0≤A →
      ∀ᶠ N : ℕ in atTop, let L := Real.log N
        let r := 2*max 1 ⌊L^2⌋₊
        ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
          (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ U):ℝ) ≤ θ*r ∧
          ∀ z ∈ U, ∀ v D : ℝ, 1≤D → D≤1+h →
            |largePrimeFarOffDiagonal N 0 D (fun j => shiftPoint c L v j) z| ≤
              Real.exp (-A*L)*‖z‖^2 := by
  obtain ⟨h,hh,hprefix⟩ := eventually_power_prefix_small hc hθ
  refine ⟨h,hh,?_⟩
  intro A hA
  filter_upwards [hprefix A hA,eventually_ge_atTop (2:ℕ)] with N hp hn
  intro L r
  obtain ⟨U,hd,hU⟩ := hp
  refine ⟨U,hd,?_⟩
  intro z hz v D hD hcut
  let X := Real.exp (D*L)
  let M := ⌊X⌋₊
  let s := fun j : Fin r => shiftPoint c L v j
  have hL : 0<L := Real.log_pos (by exact_mod_cast hn)
  have hX : 1<X := Real.one_lt_exp_iff.mpr (mul_pos (by linarith) hL)
  have hlo : 1≤M := (Nat.one_le_floor_iff _).mpr hX.le
  have hhi : (M:ℝ)≤Real.exp ((1+h)*L) :=
    (Nat.floor_le (Real.exp_pos _).le).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcut hL.le))
  have hw (n : ℕ) (hn' : n∈Icc 1 M) (m : ℕ) (hm' : m∈Icc 1 M) (hs : n+m<N) :
      largePrimePairWeight N n m=0 := by
    dsimp only [largePrimePairWeight]
    split_ifs with he
    · have h₀ := LiLiuDilationShell.offDiagonalSign_eq_zero_of_add_lt (mem_Icc.mp hn').1 (mem_Icc.mp hm').1 hs
      simpa only [offDiagonalSign,he.2.2,false_and,ite_false,sub_zero] using h₀
    · rfl
  have h := hU z hz v X hX M hlo hhi (largePrimePairWeight N)
    (fun n _ m _ => largePrimePairWeight_norm_le N n m) hw
  have heq := largePrimeFarOffDiagonal_eq_band_sum N D s z (fun _ => True)
    (fun _ _ _ _ _ _ => Or.inl trivial)
  simp only [true_or,ite_true] at heq
  rw [heq]
  exact (Complex.abs_re_le_norm _).trans h

/-- The finite Selberg Gram with its matching diagonal removed, after subtracting
the original continued model and the original Hardy threshold. -/
def finiteSelbergMargin {N r : ℕ} [NeZero N] (c D : ℝ) (z : EuclideanSpace ℂ (Fin r)) : ℝ :=
  let L := Real.log N
  let s := fun j : Fin r => gridPoint c L j
  ‖∑ j,z j • oddSample (longSample N D (s j))‖^2 -
    finiteDiagonal N (Real.exp (D*L)) s z +
    (∑ i,∑ j,z i*conj (z j)*(-continuedModel N (s i) (conj (s j)))).re -
    (∑ i,∑ j,z i*conj (z j)*hardyGridMatrix N c r i j).re

/-- More than half of the frozen grid has a strict positive margin in the
compensated finite model, simultaneously for all short polynomial cutoffs. -/
theorem eventually_finite_selberg_margin {c : ℝ} (hc : 1<c) :
    ∃ h : ℝ, 0<h ∧ ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N →
      let L := Real.log N
      let k := max 1 ⌊L^2⌋₊
      let r := 2*k
      ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin r)), k+k/2≤Module.finrank ℂ U ∧
        ∀ z ∈ U, ∀ D : ℝ, 1≤D → D≤1+h →
          modelGain c/2*L^2*‖z‖^2 ≤ finiteSelbergMargin (N:=N) c D z := by
  have hc' := zero_lt_one.trans hc
  let θ : ℝ := 1/16
  have hθ : 0<θ := by norm_num [θ]
  let g := modelGain c
  have hg : 0<g := modelGain_pos hc'
  obtain ⟨h,hh,hsmall⟩ := eventually_power_full_form_small hc' hθ
  refine ⟨h,hh,?_⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hsmall 0 le_rfl,eventually_negativeContinuedModel_lower hc' hθ,
    eventually_hardy_trace_small hc (show 0<g/4 by positivity) hθ,
    eventually_twice_frozen_rank_le,hl.eventually_ge_atTop (max 1 (4/g)),
    eventually_ge_atTop (4:ℕ)] with N hs hm hhard hr hwidth hn
  intro inst he L k r
  obtain ⟨V,hdV,hV⟩ := hs
  obtain ⟨W,hdW,hW⟩ := hm he r hr
  obtain ⟨Y,hdY,hY⟩ := hhard r hr
  refine ⟨(V ⊓ W) ⊓ Y,?_,?_⟩
  · have hdim := V.finrank_quotient_add_finrank
    rw [finrank_euclideanSpace_fin] at hdim
    have h₁ := finrank_intersect_loss V W
    have h₂ := finrank_intersect_loss (V ⊓ W) Y
    have h' {d : ℕ} (hd : (d:ℝ)≤(r:ℝ)/16) : 16*d≤r := by
      exact_mod_cast (show 16*(d:ℝ)≤(r:ℝ) by linarith)
    have a := h' (d:=Module.finrank ℂ (_ ⧸ V)) (by dsimp only [θ] at hdV; linarith only [hdV])
    have b := h' (d:=Module.finrank ℂ (_ ⧸ W)) (by dsimp only [θ] at hdW; linarith only [hdW])
    have d := h' (d:=Module.finrank ℂ (_ ⧸ Y)) (by dsimp only [θ] at hdY; linarith only [hdY])
    change _ = r at hdim
    dsimp only [r,k,L] at *
    omega
  · intro z hz D hD hDh
    let s := fun j : Fin r => gridPoint c L j
    change max 1 (4/g)≤L at hwidth
    have hL := (le_max_left ..).trans hwidth
    have hscale := (div_le_iff₀ hg).mp ((le_max_right ..).trans hwidth)
    have hprice : 1≤g/4*L^2 := by
      nlinarith only [hscale,mul_nonneg hg.le (mul_nonneg (sub_nonneg.mpr hL) (by linarith : 0≤L))]
    have hX : 1<Real.exp (D*L) := Real.one_lt_exp_iff.mpr (by positivity)
    have henergy := full_zero_far_gram he hn D hX s z
    have hlow := (abs_le.mp (hV z hz.1.1 0 D hD hDh)).1
    simp only [neg_zero,zero_mul,Real.exp_zero,one_mul,shiftPoint,add_zero] at hlow
    have hmodel := hW z hz.1.2
    have hcost := hY z hz.2
    change g/2*L^2*‖z‖^2 ≤ _ 
    dsimp only [finiteSelbergMargin]
    dsimp only at hmodel henergy
    change -(‖z‖^2) ≤ farOffDiagonal N 0 D s z at hlow
    change g*L^2*‖z‖^2 ≤ _ at hmodel
    change _ ≤ g/4*L^2*‖z‖^2 at hcost
    dsimp only [s,L] at hlow hmodel henergy hcost hprice ⊢
    linarith only [hlow,hmodel,henergy,hcost,mul_le_mul_of_nonneg_right hprice (sq_nonneg ‖z‖)]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_power_prime_form_small
#print axioms LiLiuRemoteSelberg.eventually_finite_selberg_margin
