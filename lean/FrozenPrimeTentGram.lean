import FrozenOddVariance
import RemotePrimeContrastRank
import RemoteGramMoments
import RemoteTentPowerError

noncomputable section
open Finset Filter MeasureTheory ConditionalGoldbach GoldbachSpectral435
open LiLiuPositiveRank LiLiuResidueSquares LiLiuDilationBridge
namespace LiLiuRemotePrefix

/-- Per unit residue mass, the squared price of the shell test. -/
def variancePrice (N d J : ℕ) : ℝ :=
  ((d*N:ℕ):ℝ)^2*stepEnergy*shellLossCoefficient (d*N) J (alpha N)
    (LiLiuFrozenReduction.cutoff N) (196*ConditionalGoldbach.singularSeries N/(J:ℝ))/2

/-- Uniform squared error for deleting higher prime powers, per unit mass. -/
def powerPrice (N M m q P : ℕ) : ℝ := (m:ℝ)*(2*(Real.log M)^2*
  ((q*N:ℕ)*q*((4:ℝ)^16*(N:ℝ)^(1/4:ℝ))+((P*(Nat.log 2 M+1):ℕ):ℝ)^2))

theorem variancePrice_nonneg (N d J : ℕ) : 0 ≤ variancePrice N d J := by
  have he : 0 ≤ stepEnergy := intervalIntegral.integral_nonneg (by norm_num) (fun _ _ => sq_nonneg _)
  have hσ := (ConditionalGoldbach.singularSeries_pos N).le
  have ht := (LiLiuFrozenReduction.cutoff_pos N).le
  unfold variancePrice shellLossCoefficient
  positivity

private theorem frozen_of_active_row_transfer
    (supply : ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Even N → Real.exp 10<(N:ℝ) → frozenLocalGRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N≤(∫ u : ℝ,mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*(k:ℝ)) →
      ∃ (d A m J h n : ℕ) (δ : ℝ) (W : Submodule ℝ (Fin n→ℝ)), 0 < A ∧ A+m < d*N ∧ 0 < J ∧ J ≤ d ∧
        k+(activeGrid (d*N) A m J).card ≤ Module.finrank ℝ W ∧ 0 < δ ∧
        (∀ x∈W,δ*(∑ a,x a^2) ≤ ∑ v : ZMod N,(∑ a,x a*primeContrastRow N A h n a v)^2) ∧
        ∀ x∈W, let b (v : ZMod N) := ∑ a,x a*primeContrastRow N A h n a v
               let B := ∑ v,b v^2
               0<B → variancePrice N d J*B<variation m (shellWeight N A b)) :
    LiLiuFrozenReduction.Goal := by
  classical
  apply frozen_of_odd_variance_active_nodes
  filter_upwards [supply] with N hs
  intro inst he hl hg k hc
  obtain ⟨d,A,m,J,h,n,δ,W,hA,hend,hJ,hJd,hkn,hδ,hgram,htransfer⟩ := hs he hl hg hc
  let R₀ := Fintype.linearCombination ℝ (primeContrastRow N A h n)
  let R := R₀.comp W.subtype
  have rep₀ (x : Fin n→ℝ) (v : ZMod N) : R₀ x v=∑ a,x a*primeContrastRow N A h n a v := by
    change (∑ i,x i • primeContrastRow N A h n i) v=_
    exact Finset.sum_apply ..
  have rep (x : W) (v : ZMod N) : R x v=∑ a,(x.val a)*primeContrastRow N A h n a v := rep₀ x.val v
  have hinj : Function.Injective R := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hzero := LinearMap.mem_ker.mp hx
    have h := hgram x.val x.property
    simp_rw [←rep₀] at h
    change R₀ x.val=0 at hzero
    simp only [hzero,Pi.zero_apply,zero_pow (by decide : 2≠0),sum_const_zero] at h
    by_contra hn
    obtain ⟨i,hi⟩ : ∃ i,x.val i≠0 := by by_contra! hz; exact hn (Subtype.ext (funext hz))
    exact (not_lt_of_ge h) (mul_pos hδ (sum_pos' (fun a _ => sq_nonneg (x.val a)) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩))
  have hdim : Module.finrank ℝ (LinearMap.range R)=Module.finrank ℝ W := LinearMap.finrank_range_of_inj hinj
  refine ⟨d,A,m,J,hA,hend,hJ,hJd,LinearMap.range R,by rw [hdim]; exact hkn,?_,?_⟩
  · rintro b ⟨x,rfl⟩ a
    simp only [rep,primeContrastRow_odd,mul_neg,sum_neg_distrib]
  · rintro b ⟨x,rfl⟩ hb
    let B := ∑ a,(R x a)^2
    have hB : 0<B := by
      obtain ⟨i,hi⟩ : ∃ i,R x i≠0 := by by_contra! hz; exact hb (funext hz)
      exact sum_pos' (fun a _ => sq_nonneg (R x a)) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩
    have hv := htransfer x.val x.property
    dsimp only at hv
    simp_rw [←rep₀] at hv
    have hf : variancePrice N d J*B<variation m (shellWeight N A (R x)) := hv hB
    dsimp only [variancePrice,B] at hf
    dsimp only
    linarith only [hf]

private theorem frozen_of_row_transfer
    (supply : ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Even N → Real.exp 10<(N:ℝ) → frozenLocalGRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N≤(∫ u : ℝ,mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*(k:ℝ)) →
      ∃ (d A m J h n : ℕ) (δ : ℝ) (W : Submodule ℝ (Fin n→ℝ)), 0 < A ∧ A+m < d*N ∧ 0 < J ∧ J ≤ d ∧
        k+J ≤ Module.finrank ℝ W ∧ 0 < δ ∧
        (∀ x∈W,δ*(∑ a,x a^2) ≤ ∑ v : ZMod N,(∑ a,x a*primeContrastRow N A h n a v)^2) ∧
        ∀ x∈W, let b (v : ZMod N) := ∑ a,x a*primeContrastRow N A h n a v
               let B := ∑ v,b v^2
               0<B → variancePrice N d J*B<variation m (shellWeight N A b)) :
    LiLiuFrozenReduction.Goal := by
  classical
  apply frozen_of_active_row_transfer
  filter_upwards [supply] with N H
  intro inst he hl hg k hc
  obtain ⟨d,A,m,J,h,n,δ,W,hA,hend,hJ,hJd,hkn,hδ,hgram,ht⟩ := H he hl hg hc
  have hs := activeGrid_card_le (d*N) A m J
  exact ⟨d,A,m,J,h,n,δ,W,hA,hend,hJ,hJd,by omega,hδ,hgram,ht⟩

/-- Recover the prefix error margin using the full odd row space. -/
theorem frozen_of_true_prime_gram_subspace
    (supply : ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Even N → Real.exp 10<(N:ℝ) → frozenLocalGRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N≤(∫ u : ℝ,mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*(k:ℝ)) →
      ∃ (d A m J h n q P : ℕ) (δ : ℝ) (W : Submodule ℝ (Fin n→ℝ)), 0 < A ∧ A+m < d*N ∧ 0 < J ∧ J ≤ d ∧ 0 < h ∧
        k+J ≤ Module.finrank ℝ W ∧ n*(2*h) ≤ m ∧ d*N < (q*N)^2 ∧ d*N < P^3 ∧ 0 < δ ∧
        Real.sqrt (variancePrice N d J)+Real.sqrt (powerPrice N (d*N) m q P)<
          Real.sqrt (δ/((2*h:ℕ):ℝ)) ∧
        ∀ x∈W,δ*(∑ a,x a^2) ≤ ∑ v : ZMod N,(∑ a,x a*primeContrastRow N A h n a v)^2) :
    LiLiuFrozenReduction.Goal := by
  classical
  apply frozen_of_row_transfer
  filter_upwards [supply] with N hs
  intro inst he hl hg k hc
  obtain ⟨d,A,m,J,h,n,q,P,δ,W,hA,hend,hJ,hJd,hh,hkn,hnm,hq,hP,hδ,hmargin,hgram⟩ := hs he hl hg hc
  refine ⟨d,A,m,J,h,n,δ,W,hA,hend,hJ,hJd,hkn,hδ,hgram,?_⟩
  intro x hx b B hB
  let M := d*N
  have hraw := prime_contrast_direction_floor hh hnm univ hδ x (hgram x hx)
  change δ*B≤((2*h:ℕ):ℝ)*variation m (primeShellWeight N A b) at hraw
  have hfinish : variancePrice N d J*B<variation m (shellWeight N A b) := by
    have hh' : (0:ℝ)<((2*h:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos (by decide : 0<2) hh
    have hscaled : δ/((2*h:ℕ):ℝ)*B ≤ variation m (primeShellWeight N A b) := by
      rw [div_mul_eq_mul_div,div_le_iff₀ hh']
      linarith only [hraw]
    let T := variancePrice N d J
    let Z := powerPrice N M m q P
    have ht := variancePrice_nonneg N d J
    have hz : 0≤Z := by dsimp [Z,powerPrice]; positivity
    have hmargin' := mul_lt_mul_of_pos_right hmargin (Real.sqrt_pos.mpr hB)
    have hroot : Real.sqrt (T*B)+Real.sqrt (Z*B)<Real.sqrt (variation m (primeShellWeight N A b)) := by
      apply lt_of_lt_of_le _ (Real.sqrt_le_sqrt hscaled)
      rw [Real.sqrt_mul ht,Real.sqrt_mul hz,Real.sqrt_mul (div_nonneg hδ.le hh'.le),←add_mul]
      exact hmargin'
    have hfloor := mangoldt_floor_of_prime_floor hq hP hA (by omega : A+m≤M+1)
      b (T*B) (mul_nonneg ht hB.le)
    apply hfloor
    convert hroot using 1
    dsimp only [Z,powerPrice,B,M]
    ring_nf
  exact hfinish

/-- The prime-to-Mangoldt margin is paid jointly in contrast space. Only
the total higher-power mass in the sampled window enters this criterion. -/
theorem frozen_of_active_gram_window_power_mass
    (supply : ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Even N → Real.exp 10<(N:ℝ) → frozenLocalGRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N≤(∫ u : ℝ,mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*(k:ℝ)) →
      ∃ (d A m J h n : ℕ) (δ : ℝ) (W : Submodule ℝ (Fin n→ℝ)), 0 < A ∧ A+m < d*N ∧ 0 < J ∧ J ≤ d ∧ 0<h ∧
        k+(activeGrid (d*N) A m J).card ≤ Module.finrank ℝ W ∧ n*(2*h) ≤ m ∧ 0<δ ∧
        Real.sqrt (((2*h:ℕ):ℝ)*variancePrice N d J)+(h:ℝ)*windowPowerMass A (n*(2*h))<Real.sqrt δ ∧
        ∀ x∈W,δ*(∑ a,x a^2) ≤ ∑ v : ZMod N,(∑ a,x a*primeContrastRow N A h n a v)^2) :
    LiLiuFrozenReduction.Goal := by
  apply frozen_of_active_row_transfer
  filter_upwards [supply] with N hs
  intro inst he hl hg k hc
  obtain ⟨d,A,m,J,h,n,δ,W,hA,hend,hJ,hJd,hh,hkn,hlen,hδ,hmargin,hgram⟩ := hs he hl hg hc
  exact ⟨d,A,m,J,h,n,δ,W,hA,hend,hJ,hJd,hkn,hδ,hgram,fun x hx =>
    variation_floor_of_power_mass hh hlen hδ (variancePrice_nonneg N d J) x (hgram x hx) hmargin⟩

theorem frozen_of_gram_window_power_mass
    (supply : ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Even N → Real.exp 10<(N:ℝ) → frozenLocalGRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N≤(∫ u : ℝ,mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*(k:ℝ)) →
      ∃ (d A m J h n : ℕ) (δ : ℝ) (W : Submodule ℝ (Fin n→ℝ)), 0 < A ∧ A+m < d*N ∧ 0 < J ∧ J ≤ d ∧ 0<h ∧
        k+J ≤ Module.finrank ℝ W ∧ n*(2*h) ≤ m ∧ 0<δ ∧
        Real.sqrt (((2*h:ℕ):ℝ)*variancePrice N d J)+(h:ℝ)*windowPowerMass A (n*(2*h))<Real.sqrt δ ∧
        ∀ x∈W,δ*(∑ a,x a^2) ≤ ∑ v : ZMod N,(∑ a,x a*primeContrastRow N A h n a v)^2) :
    LiLiuFrozenReduction.Goal := by
  classical
  apply frozen_of_active_gram_window_power_mass
  filter_upwards [supply] with N H
  intro inst he hl hg k hc
  obtain ⟨d,A,m,J,h,n,δ,W,hA,hend,hJ,hJd,hh,hkn,hlen,hδ,hm,hg'⟩ := H he hl hg hc
  have hs := activeGrid_card_le (d*N) A m J
  exact ⟨d,A,m,J,h,n,δ,W,hA,hend,hJ,hJd,hh,by omega,hlen,hδ,hm,hg'⟩

theorem frozen_of_true_prime_block_gram
    (supply : ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Even N → Real.exp 10<(N:ℝ) → frozenLocalGRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N≤(∫ u : ℝ,mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*(k:ℝ)) →
      ∃ (d A m J h n q P : ℕ) (δ : ℝ), 0 < A ∧ A+m < d*N ∧ 0 < J ∧ J ≤ d ∧ 0 < h ∧
        k+J ≤ n ∧ n*(2*h) ≤ m ∧ d*N < (q*N)^2 ∧ d*N < P^3 ∧ 0 < δ ∧
        Real.sqrt (variancePrice N d J)+Real.sqrt (powerPrice N (d*N) m q P)<
          Real.sqrt (δ/((2*h:ℕ):ℝ)) ∧
        ∀ x : Fin n→ℝ,δ*(∑ a,x a^2) ≤ ∑ v : ZMod N,(∑ a,x a*primeContrastRow N A h n a v)^2) :
    LiLiuFrozenReduction.Goal := by
  apply frozen_of_true_prime_gram_subspace
  filter_upwards [supply] with N hs
  intro inst he hl hg k hc
  obtain ⟨d,A,m,J,h,n,q,P,δ,hA,hend,hJ,hJd,hh,hkn,hnm,hq,hP,hδ,hmargin,hgram⟩ := hs he hl hg hc
  refine ⟨d,A,m,J,h,n,q,P,δ,⊤,hA,hend,hJ,hJd,hh,?_,hnm,hq,hP,hδ,hmargin,fun x _ => hgram x⟩
  simpa only [finrank_top,Module.finrank_fin_fun] using hkn

/-- Counting directions above the price requires only the trace and the sum
of squared entries of the actual prime Gram matrix in a suitable window. -/
theorem frozen_of_true_prime_gram_moments
    (supply : ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Even N → Real.exp 10<(N:ℝ) → frozenLocalGRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N≤(∫ u : ℝ,mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*(k:ℝ)) →
      ∃ (d A m J h n q P : ℕ) (δ : ℝ), 0 < A ∧ A+m < d*N ∧ 0 < J ∧ J ≤ d ∧ 0 < h ∧
        n*(2*h) ≤ m ∧ d*N < (q*N)^2 ∧ d*N < P^3 ∧ 0 < δ ∧
        Real.sqrt (variancePrice N d J)+Real.sqrt (powerPrice N (d*N) m q P)<
          Real.sqrt (δ/((2*h:ℕ):ℝ)) ∧
        let E : Matrix (ZMod N) (Fin n) ℝ := fun v a => primeContrastRow N A h n a v
        let G := E.conjTranspose*E
        let T := G.trace
        let Q := ∑ i,∑ j,G i j^2
        (n:ℝ)*δ<T ∧ ((k+J-1:ℕ):ℝ)*(Q-2*δ*T+(n:ℝ)*δ^2)<(T-(n:ℝ)*δ)^2) :
    LiLiuFrozenReduction.Goal := by
  classical
  apply frozen_of_true_prime_gram_subspace
  filter_upwards [supply] with N hs
  intro inst he hl hg k hc
  obtain ⟨d,A,m,J,h,n,q,P,δ,hA,hend,hJ,hJd,hh,hnm,hq,hP,hδ,hmargin,hT,hQ⟩ := hs he hl hg hc
  let E : Matrix (ZMod N) (Fin n) ℝ := fun v a => primeContrastRow N A h n a v
  have hcount := gram_moment_count (m:=k+J) E δ (by omega) hT hQ
  obtain ⟨W,hW,hfloor⟩ := gram_subspace_of_count E δ hcount
  exact ⟨d,A,m,J,h,n,q,P,δ,W,hA,hend,hJ,hJd,hh,hW,hnm,hq,hP,hδ,hmargin,hfloor⟩

end LiLiuRemotePrefix
#print axioms LiLiuRemotePrefix.frozen_of_true_prime_block_gram

#print axioms LiLiuRemotePrefix.frozen_of_true_prime_gram_subspace
#print axioms LiLiuRemotePrefix.frozen_of_true_prime_gram_moments
#print axioms LiLiuRemotePrefix.frozen_of_active_gram_window_power_mass
#print axioms LiLiuRemotePrefix.frozen_of_gram_window_power_mass
