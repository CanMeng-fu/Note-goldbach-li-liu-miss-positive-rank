import RemoteBoundedMellinRow
import RemoteMellinCharacterFactors

noncomputable section
open Filter Finset ConditionalGoldbach Complex MeasureTheory
open scoped ComplexConjugate Topology

namespace LiLiuRemoteSelberg

def characterContour (N R U V M p : ℕ) [NeZero N] (x c H : ℝ) :=
  (1/(2*Real.pi:ℂ))*∫ t in (-H)..H,
    (x:ℂ)^(c+(t:ℂ)*I)/(c+(t:ℂ)*I)*oddMellinCoefficient (N:=N) R U V M p (c+(t:ℂ)*I)

def weightedCharacterContour (N R U V M p : ℕ) [NeZero N] (w : ℕ→ℂ) (d H : ℝ) :=
  let A := factorRowAmplitude N M p w
  let G (m : ℕ) := characterContour N R U V M p ((m:ℝ)+1/2) d H
  A M*G M+∑ m∈range M,(A m-A (m+1))*G m

theorem tendsto_weighted_character_row {N M p : ℕ} [NeZero N] (he : Even N) (hn : 4≤N) (hp : 0<p)
    (hs : 2*p<N) (hcop : p.Coprime N) (R U V : ℕ) (w : ℕ→ℂ) (hcut : ∀ j∈Icc 1 (M+1), M<j*N+p → w j=0)
    {d : ℝ} (hd : 0<d) :
    Tendsto (weightedCharacterContour N R U V M p w d) atTop
      (𝓝 (∑ j∈Icc 1 (M+1),w j*((boundedFactorColumn R U V (j*N+p)-boundedFactorColumn R U V (j*N-p):ℝ):ℂ))) := by
  let P := (Icc 1 M) ×ˢ (Icc 1 M)
  let T (u : ℕ×ℕ) := GoldbachSpectral435.FiniteDiscrepancy.residueSign N p (u.1*u.2)*(boundedPair R U V u.1 u.2:ℂ)
  let K : ℝ := (M:ℝ)^2+M+1
  let A := factorRowAmplitude N M p w
  let B := (‖A M‖+∑ m∈range M,‖A m-A (m+1)‖)*(2*K*K^d/Real.pi)*(∑ u∈P,‖T u‖)
  have hcont (x H : ℝ) : factorContour P T x d H=characterContour N R U V M p x d H := by
    simp only [factorContour,characterContour,P,T,bounded_dirichlet_odd_factors he hn]
  have hlim : Tendsto (fun H : ℝ => B*H⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (tendsto_inv_atTop_zero (𝕜:=ℝ)) (a:=B)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [eventually_gt_atTop (0:ℝ),hlim.eventually_lt_const hε] with H hH hprice
  rw [dist_eq_norm]
  have h := bounded_factor_mellin_row (R:=R) (U:=U) (V:=V) hn hp hs hcop w hcut hd hH
  change ‖(A M*factorContour P T ((M:ℝ)+1/2) d H+∑ m∈range M,(A m-A (m+1))*factorContour P T ((m:ℝ)+1/2) d H)-_‖≤
    (‖A M‖+∑ m∈range M,‖A m-A (m+1)‖)*((2*K*K^d/(Real.pi*H))*(∑ u∈P,‖T u‖)) at h
  simp only [hcont] at h
  exact h.trans_lt ((le_of_eq (by dsimp only [B]; ring : _=B*H⁻¹)).trans_lt hprice)

theorem tendsto_bounded_midpoint_contour {N M A : ℕ} [NeZero N] (he : Even N) (hn : 4≤N)
    (hA : 2*A<N) (R U V : ℕ) (f F : ℕ→ℂ) (W : ℕ→ℕ→ℝ) (hW : ∀ p q, M<q → W p q=0)
    {d : ℝ} (hd : 0<d) :
    Tendsto (fun H : ℝ => ∑ p∈shortShiftPrimes N A,
      weightedCharacterContour N R U V M p (fun j => f p*(W p (j*N+p):ℂ)*conj (F (j*N))) d H) atTop
      (𝓝 (midpointDiscrepancy N M A f F W (fun p j =>
        boundedFactorColumn R U V (j*N+p)-boundedFactorColumn R U V (j*N-p)))) := by
  let D (p j : ℕ) := boundedFactorColumn R U V (j*N+p)-boundedFactorColumn R U V (j*N-p)
  let w (p j : ℕ) := f p*(W p (j*N+p):ℂ)*conj (F (j*N))
  have hrow (p : ℕ) (hp : p∈shortShiftPrimes N A) :
      Tendsto (weightedCharacterContour N R U V M p (w p) d) atTop (𝓝 (∑ j∈Icc 1 (M+1),w p j*(D p j:ℂ))) := by
    obtain ⟨hpa,_,hcop⟩ := mem_filter.mp hp
    obtain ⟨hp0,hpA⟩ := mem_Icc.mp hpa
    exact tendsto_weighted_character_row he hn hp0 (by omega) hcop R U V (w p) (fun j _ hj => by simp [w,hW p _ hj]) hd
  have H := tendsto_finsetSum (shortShiftPrimes N A) hrow
  convert H using 2
  unfold midpointDiscrepancy
  apply sum_congr rfl fun p _ => sum_congr rfl fun j _ => ?_
  dsimp only [w,D]; push_cast; ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.tendsto_weighted_character_row
#print axioms LiLiuRemoteSelberg.tendsto_bounded_midpoint_contour
