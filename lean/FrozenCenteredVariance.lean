import RemoteSharpHarmonic
import RemoteCoarseModel
import FrozenOddPrefixPrice

noncomputable section
open Finset Filter MeasureTheory ConditionalGoldbach GoldbachSpectral435
open GoldbachSpectral435.FiniteDiscrepancy
open LiLiuPositiveRank LiLiuResidueSquares LiLiuDilationBridge LiLiuRemoteModel
namespace LiLiuRemotePrefix

/-- A uniform logarithmic deduction from the actual model cost on nodal tests. -/
theorem coarse_log_cost {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ, ∀ {N d J : ℕ},0<N → Even N → 0<J → J≤d → ∀ {f : ℝ→ℝ}, FiniteModelWeight f →
      (∀ j<J,f ((j:ℝ)/J)=0) → (continuousModel N d f).re+
        ((1-ε)*Real.log (((d/J:ℕ):ℝ)+1)-C)*(∫ u : ℝ,f u^2) ≤
          (196*ConditionalGoldbach.singularSeries N/(J:ℝ))*(∫ u in (0:ℝ)..1,deriv f u^2) := by
  obtain ⟨C,h⟩ := uniform_log_floor hε
  refine ⟨C,?_⟩
  intro N d J hn he hJ hJd f hf hz
  have ha : 0≤∫ u : ℝ,f u^2 := integral_nonneg fun _ => sq_nonneg _
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right (h hn he (d/J)) ha)).trans (coarse_model_centered hn hJ hJd hf hz)

/-- The k-dimensional criterion at the frozen cutoff with the explicit
finite divisor mass in the variance inequality. Only vectors that already
vanish at the coarse nodes need to satisfy it. -/
theorem frozen_of_centered_variance
    (supply : ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Even N → Real.exp 10<(N:ℝ) → frozenLocalGRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N≤(∫ u : ℝ,mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*(k:ℝ)) →
      ∃ (d A m J : ℕ) (_hA : 0<A) (_hend : A+m<d*N) (_hJ : 0<J) (_hJd : J≤d)
        (P : Submodule ℝ (ZMod N→ℝ)), k+J≤Module.finrank ℝ P ∧
        (∀ b∈P,∀ a,b (-a)= -b a) ∧ ∀ b∈P,b≠0 →
          let M := d*N
          let w := shellWeight N A b
          let g := shellTest M A m w
          let V := variation m w
          let R := ConditionalGoldbach.singularSeries N*divisorMass N (d/J)*(∫ u : ℝ,g u^2)
          (∀ j<J,g ((j:ℝ)/J)=0) →
            (M:ℝ)*(∑ a,b a^2)*(shellLossCoefficient M J (alpha N) (LiLiuFrozenReduction.cutoff N)
              (196*ConditionalGoldbach.singularSeries N/(J:ℝ))*((M:ℝ)*stepEnergy*V)-R)<2*V^2) :
    LiLiuFrozenReduction.Goal := by
  classical
  apply frozen_of_arithmetic_prefix
  filter_upwards [supply] with N hs
  intro inst he hl hg k hc
  obtain ⟨d,A,m,J,hA,hend,hJ,hJd,P,hdim,hodd,hfloor⟩ := hs he hl hg hc
  have hd := hJ.trans_le hJd
  have hn := NeZero.pos N
  have hM := Nat.mul_pos hd hn
  have hJM := hJd.trans (Nat.le_mul_of_pos_right d hn)
  let K := 196*ConditionalGoldbach.singularSeries N/(J:ℝ)
  let W := arithmeticRows N A (LinearMap.id (R:=ℝ) (M:=ZMod N→ℝ))
  let F := shellTestMap (d*N) A m W
  obtain ⟨X,hXP,hX,hz⟩ := coarse_zero_subspace F P J
  have hdimX : k≤Module.finrank ℝ X := by omega
  let v (i : Fin k) := Module.finBasis ℝ X (Fin.castLE hdimX i)
  let T := Fintype.linearCombination ℝ v
  let B := X.subtype.comp T
  have hmem (x : Fin k→ℝ) : B x∈X := (T x).property
  refine ⟨d,A,m,hd,hA,hend,B,fun x => hodd _ (hXP (hmem x)),?_⟩
  intro x hx
  have hne : B x≠0 := by
    intro h
    have ht : T x=0 := Subtype.ext h
    have hli : LinearIndependent ℝ v :=
      (Module.finBasis ℝ X).linearIndependent.comp _ (Fin.castLEEmb hdimX).injective
    have hx0 : x=0 := funext (Fintype.linearIndependent_iff.mp hli x ht)
    simp [hx0] at hx
  have hmass : 0<∑ a,(B x a)^2 := by
    obtain ⟨a,ha⟩ : ∃ a,B x a≠0 := by by_contra! h; exact hne (funext h)
    exact sum_pos' (fun i _ => sq_nonneg (B x i)) ⟨a,mem_univ _,sq_pos_of_ne_zero ha⟩
  have hz' := hz (B x) (hmem x)
  let w := shellWeight N A (B x)
  let M := d*N
  let V := variation m w
  let R := ConditionalGoldbach.singularSeries N*divisorMass N (d/J)*(∫ u : ℝ,(shellTest M A m w u)^2)
  have hm := coarse_model_centered hn hJ hJd (shellTest_allowed hA hend w) hz'
  rw [full_derivative hM hA hend] at hm
  have ha : 0≤alpha N := div_nonneg zero_le_one (Real.log_natCast_nonneg N)
  let t := LiLiuFrozenReduction.cutoff N
  have hcost := arithmetic_shell_cost_with_credit hd hA hend hJ hJM ha (B x) t K R
    (LiLiuFrozenReduction.cutoff_pos N).le hz' hm
  have hb : 0≤(M:ℝ)*(∑ a,B x a^2) := mul_nonneg (Nat.cast_nonneg _) hmass.le
  have h := mul_le_mul_of_nonneg_left ((le_sub_iff_add_le).mpr hcost) hb
  exact ⟨hmass,h.trans_lt (hfloor _ (hXP (hmem x)) hne hz')⟩

end LiLiuRemotePrefix
#print axioms LiLiuRemotePrefix.coarse_log_cost
#print axioms LiLiuRemotePrefix.frozen_of_centered_variance
