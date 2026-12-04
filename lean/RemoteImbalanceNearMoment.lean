import RemoteBoxCorrelation
import RemoteBoxGapScale
import RemoteImbalanceGap
import RemoteImbalanceDiagonal
import RemoteImbalanceHeightMass

noncomputable section
open Finset Filter ConditionalGoldbach

namespace LiLiuRemoteSelberg

/-- For any prescribed fixed logarithmic width, the second moment of the
short-prime imbalance consists, up to arbitrarily small uniform error, of
the signed correlations of distinct reduced slopes inside that width. -/
theorem eventually_imbalance_near_moment {D h γ a : ℝ}
    (hD : 1≤D) (hh : 0<h) (hγ : 0<γ) (ha : 0<a) :
    ∃ K : ℝ, 0<K ∧ ∀ᶠ N : ℕ in atTop, let L := Real.log N
      let X := Real.exp (D*L)
      let M := ⌊X⌋₊
      let A := ⌊Real.exp ((1-h)*L)⌋₊
      let S := shortShiftPrimes N A ×ˢ Icc 1 (M+1)
      ∃ (d : ℝ) (n m : ℕ), 0<d ∧ 0<n ∧ (m:ℝ)*n*d≤K*L ∧
        ∀ r : ℕ, (r:ℝ)≤2*L^2 → ∀ σ : ℝ, 0≤σ →
        ∀ (t : Fin r → ℝ) (z : EuclideanSpace ℂ (Fin r)) (W : ℕ → ℕ → ℝ),
          (∀ p q, |W p q|≤1) →
          let b (e : ℕ×ℕ) := imbalanceHeightCoeff N X σ t z W e.1 e.2
          let f := translatedPrimeImbalance N M A X σ t z W
          ‖heightBox d n (fun v => ((‖f v‖^2:ℝ):ℂ)) m 0 -
            nearBoxCorrelation S b (imbalanceFreq N) γ d n m‖ ≤ a*‖z‖^4 := by
  let η := min 1 (a/2)
  have hη : 0<η := lt_min zero_lt_one (half_pos ha)
  have hη1 : η≤1 := min_le_left .. 
  have hηa : η≤a/2 := min_le_right ..
  obtain ⟨K,hK,hgrid⟩ := eventually_box_gap_scale (show 0<D+3 by linarith) hγ
    (show 0<2*(D+2) by linarith)
  refine ⟨K,hK,?_⟩
  filter_upwards [hgrid,eventually_imbalance_height_mass hD hh hη,
    eventually_imbalance_diagonal hD hh hη,eventually_ge_atTop (4:ℕ)] with N hg hmass hdiag hn4
  intro L X M A S
  obtain ⟨d,n,m,hd,hn,hmd,hf⟩ := hg
  obtain ⟨hfreq,hm⟩ := hmass
  refine ⟨d,n,m,hd,hn,hmd,?_⟩
  intro r hr σ hσ t z W hW b f
  let u := imbalanceFreq N
  let ε := Real.exp (-(D+2)*L)
  have hε : 0<ε := Real.exp_pos _
  have hinj : ∀ i∈S, ∀ j∈S, b i≠0 → b j≠0 → u i=u j → i=j := by
    intro i hi j hj hi' hj' he
    apply imbalanceFreq_active_injective (A:=A) (M:=M) (X:=X) (σ:=σ)
      (t:=t) (z:=z) (W:=W) hn4 _ _ he
    · exact mem_filter.mpr ⟨hi,hi'⟩
    · exact mem_filter.mpr ⟨hj,hj'⟩
  have hband (i : ℕ×ℕ) (hi : i∈S) : 0≤u i ∧ u i≤(D+3)*L :=
    ⟨(mul_nonneg hh.le (Real.log_natCast_nonneg N)).trans (hfreq i hi).1,(hfreq i hi).2⟩
  have hdamp (i : ℕ×ℕ) (hi : i∈S) (j : ℕ×ℕ) (hj : j∈S) (hg : γ≤(abs (u i-u j))) :
      ‖boxFactor d n (u i-u j)‖^m≤ε^2 := by
    have hi' := hband i hi
    have hj' := hband j hj
    have hw := hf (u i-u j) hg (abs_le.mpr ⟨by linarith only [hi'.1,hj'.2],by linarith only [hi'.2,hj'.1]⟩)
    apply hw.trans_eq
    dsimp only [ε]
    rw [sq,←Real.exp_add]
    congr 1
    ring
  have hex : f=fun v => ∑ e∈S, b e*Complex.exp (Complex.I*((u e*v:ℝ):ℂ)) :=
    funext (imbalance_height_expansion N M A X σ t z W)
  rw [hex]
  apply (box_correlation_error_le S b u γ d ε n m hn hε.le hinj hdamp).trans
  have hsum : (∑ i∈S, ‖b i‖)*ε ≤ η*‖z‖^2 := hm r hr σ hσ t z W hW
  have hsq := pow_le_pow_left₀ (mul_nonneg (sum_nonneg (fun _ _ => norm_nonneg _)) hε.le) hsum 2
  have hfirst : (∑ i∈S, ‖b i‖^2) ≤ η*‖z‖^4 := hdiag r hr σ hσ t z W hW
  apply (add_le_add hfirst hsq).trans
  have hcoef : η+η^2≤a := by linarith only [mul_le_mul_of_nonneg_left hη1 hη.le,hηa]
  calc
    _ = (η+η^2)*‖z‖^4 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoef (by positivity)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_imbalance_near_moment
