import FrozenOddPrefixPrice
import RemoteCoarseModel

noncomputable section
open Finset Filter MeasureTheory ConditionalGoldbach GoldbachSpectral435
open LiLiuPositiveRank LiLiuResidueSquares LiLiuDilationBridge
namespace LiLiuRemotePrefix

/-- Nodes of the coarse grid lying in the support interval of the shell. -/
def activeGrid (M A m J : ℕ) : Finset ℕ :=
  (range J).filter fun i => (i:ℝ)/J ∈ Set.Icc ((A:ℝ)/M) (((A:ℝ)+m)/M)

theorem activeGrid_card_le (M A m J : ℕ) : (activeGrid M A m J).card ≤ J := by
  unfold activeGrid
  exact (Finset.card_le_card (filter_subset _ _)).trans_eq (card_range J)

/-- Only evaluation nodes inside the support can cost dimensions. -/
theorem active_zero_subspace {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (M A m J : ℕ) (hM : 0<M) (W : E →ₗ[ℝ] (ℕ→ℝ)) (P : Submodule ℝ E) :
    ∃ X : Submodule ℝ E, X≤P ∧ Module.finrank ℝ P≤Module.finrank ℝ X+(activeGrid M A m J).card ∧
      ∀ x∈X,∀ j<J,shellTestMap M A m W x ((j:ℝ)/J)=0 := by
  classical
  let S := activeGrid M A m J
  let F := shellTestMap M A m W
  let T : P →ₗ[ℝ] (S→ℝ) := LinearMap.pi fun i => (LinearMap.proj ((i.val:ℝ)/J)).comp (F.comp P.subtype)
  let X := T.ker.map P.subtype
  have hdim : Module.finrank ℝ X=Module.finrank ℝ T.ker := P.finrank_map_subtype_eq T.ker
  have h := T.finrank_range_add_finrank_ker
  have hcap := Submodule.finrank_le (LinearMap.range T)
  have hsize : Module.finrank ℝ (S→ℝ)=S.card := by simp
  rw [hsize] at hcap
  refine ⟨X,?_,by change _ ≤ _+S.card; omega,?_⟩
  · rintro x ⟨y,_,rfl⟩; exact y.property
  · rintro x ⟨y,hy,rfl⟩ j hj
    by_cases hi : (j:ℝ)/J ∈ Set.Icc ((A:ℝ)/M) (((A:ℝ)+m)/M)
    · have hmem : j∈S := mem_filter.mpr ⟨mem_range.mpr hj,hi⟩
      exact congrFun (LinearMap.mem_ker.mp hy) (⟨j,hmem⟩ : S)
    · exact image_eq_zero_of_notMem_tsupport (fun hp => hi (active_interval hM (W y.val) hp))

/-- A single arithmetic variance floor on an odd subspace implies the
original threshold and all k indices. J coarse conditions are imposed
by linear algebra, and every cost is now explicit. -/
theorem frozen_of_odd_variance_active_nodes
    (supply : ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Even N → Real.exp 10<(N:ℝ) → frozenLocalGRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N≤(∫ u : ℝ,mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*(k:ℝ)) →
      ∃ (d A m J : ℕ) (_hA : 0<A) (_hend : A+m<d*N) (_hJ : 0<J) (_hJd : J≤d)
        (P : Submodule ℝ (ZMod N→ℝ)), k+(activeGrid (d*N) A m J).card≤Module.finrank ℝ P ∧
        (∀ b∈P,∀ a,b (-a)= -b a) ∧ ∀ b∈P,b≠0 →
          let M := d*N
          (M:ℝ)^2*stepEnergy*(∑ a,b a^2)*shellLossCoefficient M J (alpha N)
            (LiLiuFrozenReduction.cutoff N) (196*ConditionalGoldbach.singularSeries N/(J:ℝ))
              <2*variation m (shellWeight N A b)) :
    LiLiuFrozenReduction.Goal := by
  classical
  apply frozen_of_odd_shell_price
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
  obtain ⟨X,hXP,hX,hz⟩ := active_zero_subspace (d*N) A m J hM W P
  have hdimX : k≤Module.finrank ℝ X := by omega
  let v (i : Fin k) := Module.finBasis ℝ X (Fin.castLE hdimX i)
  let T := Fintype.linearCombination ℝ v
  let B := X.subtype.comp T
  have hmem (x : Fin k→ℝ) : B x∈X := (T x).property
  refine ⟨d,A,m,J,hd,hA,hend,hJ,hJM,K,B,fun x => hodd _ (hXP (hmem x)),?_⟩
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
  have hm := LiLiuRemoteModel.coarse_model_upper hn hJ hJd
    (shellTest_allowed hA hend (shellWeight N A (B x))) hz'
  rw [full_derivative hM hA hend] at hm
  have hfl := hfloor _ (hXP (hmem x)) hne
  let V := variation m (shellWeight N A (B x))
  have hK : 0≤K := div_nonneg (mul_nonneg (by norm_num) (ConditionalGoldbach.singularSeries_pos N).le) (Nat.cast_nonneg _)
  have hcost : 0 ≤ shellLossCoefficient (d*N) J (alpha N) (LiLiuFrozenReduction.cutoff N) K := by
    have ht := (LiLiuFrozenReduction.cutoff_pos N).le
    dsimp only [shellLossCoefficient]
    positivity
  have hv : 0<V := by
    have he0 : 0 ≤ stepEnergy := intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
    have hb : 0≤(((d*N:ℕ):ℝ)^2*stepEnergy*(∑ a,B x a^2)) := by positivity
    change _*_*_*shellLossCoefficient (d*N) J (alpha N) (LiLiuFrozenReduction.cutoff N) K<2*V at hfl
    linarith only [hfl,mul_nonneg hb hcost]
  exact ⟨hz',hm,hmass,hv,hfl⟩

theorem frozen_of_odd_variance_subspace
    (supply : ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Even N → Real.exp 10<(N:ℝ) → frozenLocalGRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N≤(∫ u : ℝ,mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*(k:ℝ)) →
      ∃ (d A m J : ℕ) (_hA : 0<A) (_hend : A+m<d*N) (_hJ : 0<J) (_hJd : J≤d)
        (P : Submodule ℝ (ZMod N→ℝ)), k+J≤Module.finrank ℝ P ∧
        (∀ b∈P,∀ a,b (-a)= -b a) ∧ ∀ b∈P,b≠0 →
          let M := d*N
          (M:ℝ)^2*stepEnergy*(∑ a,b a^2)*shellLossCoefficient M J (alpha N)
            (LiLiuFrozenReduction.cutoff N) (196*ConditionalGoldbach.singularSeries N/(J:ℝ))
              <2*variation m (shellWeight N A b)) :
    LiLiuFrozenReduction.Goal := by
  classical
  apply frozen_of_odd_variance_active_nodes
  filter_upwards [supply] with N H
  intro inst he hl hg k hc
  obtain ⟨d,A,m,J,hA,hend,hJ,hJd,P,hP,ho,hf⟩ := H he hl hg hc
  have hs := activeGrid_card_le (d*N) A m J
  exact ⟨d,A,m,J,hA,hend,hJ,hJd,P,by omega,ho,hf⟩

end LiLiuRemotePrefix
#print axioms LiLiuRemotePrefix.active_zero_subspace
#print axioms LiLiuRemotePrefix.frozen_of_odd_variance_active_nodes
#print axioms LiLiuRemotePrefix.frozen_of_odd_variance_subspace
