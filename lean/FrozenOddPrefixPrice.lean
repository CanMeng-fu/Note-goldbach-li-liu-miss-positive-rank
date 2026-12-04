import FrozenOddPrefixRank
import RemoteCoarseGridDiagonal

noncomputable section
open Finset Filter MeasureTheory Set ConditionalGoldbach GoldbachSpectral435 GoldbachSpectral435.FiniteDiscrepancy
open LiLiuPositiveRank LiLiuResidueSquares LiLiuDilationBridge LiLiuRemotePulseCost
namespace LiLiuRemotePrefix

theorem full_derivative {M A m : ℕ} (hM : 0<M) (_hA : 0<A) (hend : A+m<M) (w : ℕ→ℝ) :
    (∫ t in (0:ℝ)..1,deriv (shellTest M A m w) t^2)=(M:ℝ)*stepEnergy*variation m w := by
  let l := (A:ℝ)/M
  let q := ((A:ℝ)+m)/M
  let f := shellTest M A m w
  have hMr : 0<(M:ℝ) := by exact_mod_cast hM
  have hlq : l≤q := div_le_div_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) hMr.le
  have hl : 0≤l := by dsimp [l]; positivity
  have hq : q≤1 := (div_le_one hMr).mpr (by exact_mod_cast hend.le)
  have hz {t : ℝ} (ht : t∉Icc l q) : deriv f t^2=0 := by
    rw [deriv_of_notMem_tsupport (fun h => ht (active_interval hM w h)),zero_pow (by decide : 2≠0)]
  have allint (a b : ℝ) (hab : a≤b) (ha : a≤l) (hb : q≤b) :
      (∫ t in a..b,deriv f t^2)=∫ t : ℝ,deriv f t^2 := by
    rw [intervalIntegral.integral_of_le hab,←integral_Icc_eq_integral_Ioc]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t ht; exact hz (fun h => ht ⟨ha.trans h.1,h.2.trans hb⟩)
  exact (allint 0 1 (by norm_num) hl hq).trans ((allint l q hlq le_rfl le_rfl).symm.trans (shellTest_derivative hM A m w))

/-- Coefficient of the derivative energy paid by the shifted Hardy form,
the actual sample diagonal, and a model upper bound K times the energy. -/
def shellLossCoefficient (M J : ℕ) (a t K : ℝ) :=
  3*t*(M:ℝ)^(2*a)/(2*Real.pi)+4*(Real.log M)^2*(J:ℝ)⁻¹^2+K

/-- A linear variance floor suffices for positivity of this remote test.
Only the continuous model cost remains as an explicit scalar hypothesis. -/
theorem arithmetic_shell_cost_with_credit {N d A m J : ℕ} [NeZero N] (hd : 0<d) (hA : 0<A)
    (hend : A+m<d*N) (hJ : 0<J) (hJM : J≤d*N) (ha : 0≤alpha N) (b : ZMod N→ℝ)
    (t K credit : ℝ) (ht : 0≤t) :
    let M := d*N
    let w := shellWeight N A b
    let g := shellTest M A m w
    let V := variation m w
    (∀ j<J,g ((j:ℝ)/J)=0) →
    (continuousModel N d g).re+credit ≤ K*((M:ℝ)*stepEnergy*V) →
    t*normFunctional M g (alpha N)+(continuousModel N d g).re+
       (∑ n∈(range M).filter (fun n => n.Coprime N),(sampleValue M n g)^2)+credit
      ≤ shellLossCoefficient M J (alpha N) t K*((M:ℝ)*stepEnergy*V) := by
  intro M w g V hz hmodel
  have hM : 0<M := Nat.mul_pos hd (NeZero.pos N)
  let en := (M:ℝ)*stepEnergy*V
  have hdiag := coarse_grid_diagonal (N:=N) hJ hJM ((shellTest_allowed hA hend w).smooth.of_le (by decide)) hz
  rw [full_derivative hM hA hend w] at hdiag
  have hp := shellTest_norm_upper hA hend w (alpha N) ha
  have hv : t*normFunctional M g (alpha N)≤(3*t*(M:ℝ)^(2*alpha N)/(2*Real.pi))*en := by
    have hh := mul_le_mul_of_nonneg_left hp ht
    calc
      _ ≤ (3*t*(M:ℝ)^(2*alpha N)*en)/(2*Real.pi) := by
        apply (le_div_iff₀ (by positivity : 0<2*Real.pi)).mpr
        change t*(2*Real.pi*normFunctional M g (alpha N))≤t*(3*(M:ℝ)^(2*alpha N)*M*stepEnergy*V) at hh
        dsimp only [en]; nlinarith only [hh]
      _ = _ := by ring
  change _ ≤ shellLossCoefficient M J (alpha N) t K*en
  dsimp only [shellLossCoefficient]
  change _≤4*(Real.log M)^2*(J:ℝ)⁻¹^2*en at hdiag
  change _≤K*en at hmodel
  linarith only [hv,hdiag,hmodel]

theorem arithmetic_shell_cost {N d A m J : ℕ} [NeZero N] (hd : 0<d) (hA : 0<A)
    (hend : A+m<d*N) (hJ : 0<J) (hJM : J≤d*N) (ha : 0≤alpha N) (b : ZMod N→ℝ)
    (t K : ℝ) (ht : 0≤t) :
    let M := d*N
    let w := shellWeight N A b
    let g := shellTest M A m w
    let V := variation m w
    (∀ j<J,g ((j:ℝ)/J)=0) →
    (continuousModel N d g).re ≤ K*((M:ℝ)*stepEnergy*V) →
    t*normFunctional M g (alpha N)+(continuousModel N d g).re+
       (∑ n∈(range M).filter (fun n => n.Coprime N),(sampleValue M n g)^2)
      ≤ shellLossCoefficient M J (alpha N) t K*((M:ℝ)*stepEnergy*V) := by
  intro M w g V hz hm
  have h := arithmetic_shell_cost_with_credit hd hA hend hJ hJM ha b t K 0 ht hz (by simpa only [add_zero] using hm)
  simpa only [add_zero] using h

/-- The linear arithmetic floor implies the multiplicative inequality
required by the frozen rank criterion with its actual remote losses. -/
theorem sharp_price_of_variation {N d A m J : ℕ} [NeZero N] (hd : 0<d) (hA : 0<A)
    (hend : A+m<d*N) (hJ : 0<J) (hJM : J≤d*N) (ha : 0≤alpha N) (b : ZMod N→ℝ)
    (t K : ℝ) (ht : 0≤t) :
    let M := d*N
    let w := shellWeight N A b
    let g := shellTest M A m w
    let V := variation m w
    let B := ∑ a,b a^2
    let cost := t*normFunctional M g (alpha N)+(continuousModel N d g).re+
       (∑ n∈(range M).filter (fun n => n.Coprime N),(sampleValue M n g)^2)
    (∀ j<J,g ((j:ℝ)/J)=0) →
    (continuousModel N d g).re≤K*((M:ℝ)*stepEnergy*V) →
    0<V → (M:ℝ)^2*stepEnergy*B*shellLossCoefficient M J (alpha N) t K<2*V →
    (M:ℝ)*B*cost<2*V^2 := by
  intro M w g V B cost hz hmodel hV hfloor
  have h := arithmetic_shell_cost hd hA hend hJ hJM ha b t K ht hz hmodel
  have hb : 0≤B := sum_nonneg (fun _ _ => sq_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left h (mul_nonneg (Nat.cast_nonneg M) hb)
  change (M:ℝ)*B*cost≤(M:ℝ)*B*(shellLossCoefficient M J (alpha N) t K*((M:ℝ)*stepEnergy*V)) at h1
  nlinarith only [h1,mul_lt_mul_of_pos_right hfloor hV]

/-- Full original rank follows when one odd family meets the linear variance
floor, including its coarse zeros and its continuous-model estimate. -/
theorem frozen_of_odd_shell_price
    (supply : ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Even N → Real.exp 10<(N:ℝ) → frozenLocalGRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N≤(∫ u : ℝ,mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*(k:ℝ)) →
      ∃ (d A m J : ℕ) (_hd : 0<d) (_hA : 0<A) (_hend : A+m<d*N) (_hJ : 0<J) (_hJM : J≤d*N)
        (K : ℝ) (B : (Fin k→ℝ) →ₗ[ℝ] (ZMod N→ℝ)),
        (∀ x a,B x (-a)= -B x a) ∧ ∀ x : Fin k→ℝ,(∑ i,x i^2)=1 →
          let M := d*N
          let w := shellWeight N A (B x)
          let g := shellTest M A m w
          let V := variation m w
          let mass := ∑ a,(B x a)^2
          (∀ j<J,g ((j:ℝ)/J)=0) ∧ (continuousModel N d g).re≤K*((M:ℝ)*stepEnergy*V) ∧
            0 < mass ∧ 0 < V ∧ (M:ℝ)^2*stepEnergy*mass*
              shellLossCoefficient M J (alpha N) (LiLiuFrozenReduction.cutoff N) K<2*V) :
    LiLiuFrozenReduction.Goal := by
  apply frozen_of_arithmetic_prefix
  filter_upwards [supply] with N hs
  intro inst he hl hg k hc
  obtain ⟨d,A,m,J,hd,hA,hend,hJ,hJM,K,B,ho,hp⟩ := hs he hl hg hc
  refine ⟨d,A,m,hd,hA,hend,B,ho,?_⟩
  intro x hx
  obtain ⟨hz,hm,hb,hv,hf⟩ := hp x hx
  have ha : 0≤alpha N := by
    have hn : 0≤Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (NeZero.pos N))
    exact div_nonneg zero_le_one hn
  exact ⟨hb,sharp_price_of_variation hd hA hend hJ hJM ha (B x) _ K
    (LiLiuFrozenReduction.cutoff_pos N).le hz hm hv hf⟩

end LiLiuRemotePrefix
#print axioms LiLiuRemotePrefix.arithmetic_shell_cost
#print axioms LiLiuRemotePrefix.arithmetic_shell_cost_with_credit
#print axioms LiLiuRemotePrefix.sharp_price_of_variation
#print axioms LiLiuRemotePrefix.frozen_of_odd_shell_price
