import RemoteMixedForm
import RemoteAtomWeights
import CentralOddSamples
import LiLiuMirrorNorm

namespace LiLiuRemoteDetection

open Filter Set MeasureTheory ConditionalGoldbach GoldbachSpectral435
open LiLiuPositiveRank LiLiuRemoteMixed LiLiuRemoteSamples LiLiuResidueSquares
open GoldbachSpectral435.PhysicalTests
open scoped Topology

noncomputable def mirrorWeight {r : ℕ} (hr : 0 < r) (x : Fin (2*r) → ℝ) :
    FiniteModelWeight (mirrorTest r x) where
  smooth := (mirrorTest_smooth x).of_le (by simp)
  lower := 3/8
  upper := 5/8
  lower_pos := by norm_num
  upper_lt_one := by norm_num
  lower_le_upper := by norm_num
  support_subset := fun a ha => by
    by_contra out
    exact ha (mirrorTest_eq_zero_of_outside hr x out)

/-- Each nonzero odd sample at a distant prime is detected by the actual
residual pairing with a smooth weight supported beyond the chosen cutoff. -/
theorem detect_at_prime_in {N d p R : ℕ} [NeZero N] (hd : 0 < d)
    (he : Even N) (hl : Real.exp 10 < (N:ℝ)) (hg : frozenLocalGRH N) (ha : alpha N < beta)
    (f : ℝ → ℝ) (hf : FiniteModelWeight f) (hp : p.Prime) (hc : p.Coprime N)
    (hnr : N ≤ R) (hrp : R < p) (hpm : p < d*N)
    (hodd : residueSample N N f (p:ZMod N) - residueSample N N f (-(p:ZMod N)) ≠ 0)
    {U : Set ℝ} (hU : IsOpen U) (hu : (p:ℝ)/(d*N:ℕ) ∈ U) :
    ∃ (g : ℝ → ℝ) (hg' : FiniteModelWeight g), tsupport g ⊆ U ∧
      (∀ n ∈ Finset.range (d*N), n ≠ p → g ((n:ℝ)/(d*N:ℕ)) = 0) ∧
      (inner ℂ (testVector N N (NeZero.pos N) f hf)
        (residualOperator ha N (testVector N (d*N) (Nat.mul_pos hd (NeZero.pos N)) g hg'))).re ≠ 0 := by
  let M := d*N
  have hn := NeZero.pos N
  have hm : 0 < M := Nat.mul_pos hd hn
  have pm : 0 < (M:ℝ) := by exact_mod_cast hm
  have nd : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  let F := inflate (d:ℝ) f
  let W : FiniteModelWeight F := inflated nd hf
  have nle : N ≤ M := by simpa [M] using Nat.mul_le_mul_right N hd
  have deq : (M:ℝ)/N = (d:ℝ) := by simp [M, (show (N:ℝ) ≠ 0 by positivity)]
  have enlarged := enlarge N N M hl hn nle f hf
  dsimp only at enlarged
  rw [deq] at enlarged
  obtain ⟨_,same⟩ := enlarged
  have idVec : testVector N M hm F W = testVector N N hn f hf := same
  obtain ⟨K⟩ := exists_remote_atom_weights hp.pos hpm hU hu
  let value := (mangoldt p / Real.sqrt M) *
    (residueSample N N f (p:ZMod N) - residueSample N N f (-(p:ZMod N)))
  have nz : value ≠ 0 := by
    apply mul_ne_zero _ hodd
    exact div_ne_zero (by simpa [mangoldt, ArithmeticFunction.vonMangoldt_apply_prime hp]
      using (Real.log_pos (by exact_mod_cast hp.one_lt : 1 < (p:ℝ))).ne') (Real.sqrt_pos.mpr pm).ne'
  have ar (j : ℕ) : mixedArithmetic N M F (K.φ j) = value := by
    have zero : sampleValue M p F = 0 := by
      rw [show sampleValue M p F = sampleValue N p f from sample_inflate hn hd f p]
      have off : f ((p:ℝ)/N) = 0 := by
        by_contra ne
        have lt := (hf.mem_support_unit ne).2
        have le : 1 ≤ (p:ℝ)/N := (one_le_div (by exact_mod_cast hn : 0 < (N:ℝ))).mpr
          (by exact_mod_cast (hnr.trans hrp.le))
        linarith
      simp [sampleValue,off]
    have remote (n : ℕ) (h : n ∈ Finset.range M) (hne : n ≠ p) : sampleValue M n (K.φ j) = 0 := by
      have atGrid : K.φ j ((n:ℝ)/M) = 0 := K.off_grid j n h hne
      rw [sampleValue,atGrid,mul_zero,zero_div]
    rw [mixedArithmetic_single F (K.φ j) (Finset.mem_range.mpr hpm) hc remote (by
      intro n h; by_cases eq : n=p
      · subst n; rw [zero,zero_mul]
      · rw [remote n h eq,mul_zero])]
    change sampleValue M p (K.φ j) * (_ - _) = _
    simp only [M,F,residue_inflate hn hd f hf,sampleValue,K.at_center, mul_one,value]
  have lim : Tendsto (fun j => mixedModel N d F (K.φ j)) atTop (𝓝 0) :=
    K.mixedModel_tendsto_zero N d W
  obtain ⟨j, hj⟩ : ∃ j, mixedModel N d F (K.φ j) ≠ value := by
    by_contra! e
    have equal : (fun j => mixedModel N d F (K.φ j)) = (fun _ : ℕ => value) := funext e
    rw [equal] at lim
    exact nz (tendsto_nhds_unique tendsto_const_nhds lim)
  refine ⟨K.φ j,K.finite j,K.support_subset j,K.off_grid j,?_⟩
  rw [← idVec, mixed_entry hd he hl hg ha F (K.φ j) W (K.finite j), ar]
  exact sub_ne_zero.mpr (Ne.symm hj)

theorem detect_at_prime {N d p R : ℕ} [NeZero N] (hd : 0 < d)
    (he : Even N) (hl : Real.exp 10 < (N:ℝ)) (hg : frozenLocalGRH N) (ha : alpha N < beta)
    (f : ℝ → ℝ) (hf : FiniteModelWeight f) (hp : p.Prime) (hc : p.Coprime N)
    (hnr : N ≤ R) (hrp : R < p) (hpm : p < d*N)
    (hodd : residueSample N N f (p:ZMod N) - residueSample N N f (-(p:ZMod N)) ≠ 0) :
    ∃ (g : ℝ → ℝ) (hg' : FiniteModelWeight g), tsupport g ⊆ Ioi ((R:ℝ)/(d*N:ℕ)) ∧
      (inner ℂ (testVector N N (NeZero.pos N) f hf)
        (residualOperator ha N (testVector N (d*N) (Nat.mul_pos hd (NeZero.pos N)) g hg'))).re ≠ 0 := by
  have up : (p:ℝ)/(d*N:ℕ) ∈ Ioi ((R:ℝ)/(d*N:ℕ)) := by
    change (R:ℝ)/(d*N:ℕ) < (p:ℝ)/(d*N:ℕ)
    exact (div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr (Nat.mul_pos hd (NeZero.pos N)) : 0 < ((d*N:ℕ):ℝ))).mpr
      (by exact_mod_cast hrp)
  obtain ⟨g,w,s,_,v⟩ := detect_at_prime_in hd he hl hg ha f hf hp hc hnr hrp hpm hodd isOpen_Ioi up
  exact ⟨g,w,s,v⟩

/-- For each distant cutoff one common integer scale detects every nonzero
central coefficient vector through the actual mixed Hardy pairing. The
statement imposes no size lower bound on a normalized pairing. -/
theorem eventually_remote_detection :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], let k := max 1 ⌊(Real.log N)^2⌋₊
      Even N → Real.exp 10 < (N:ℝ) → frozenLocalGRH N →
      trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2) * LiLiuPositiveRank.singularSeries N / (32*k) →
      ∀ (ha : alpha N < beta) (r : ℕ) (hr : 0 < r), r ≤ k →
      ∀ R : ℕ, ∃ (d : ℕ) (hd : 0 < d), ∀ x : Fin (2*r) → ℝ, x ≠ 0 →
      ∃ (g : ℝ → ℝ) (wg : FiniteModelWeight g), tsupport g ⊆ Ioi ((R:ℝ)/(d*N:ℕ)) ∧
        (inner ℂ (testVector N N (NeZero.pos N) (mirrorTest r x) (mirrorWeight hr x))
          (residualOperator ha N (testVector N (d*N) (Nat.mul_pos hd (NeZero.pos N)) g wg))).re ≠ 0 := by
  classical
  filter_upwards [LiLiuCentralOddSamples.eventually_injective_remote_samples] with N sam
  intro instN k he hl hg hm ha r hr hk R
  obtain ⟨l,p,_,_,hp,hinj⟩ := (sam hm r hr hk).2 (max R N)
  let d := Finset.univ.sup p + 1
  have hd : 0 < d := Nat.zero_lt_succ _
  have hm' : 0 < (d*N:ℕ) := Nat.mul_pos hd (NeZero.pos N)
  refine ⟨d,hd,?_⟩
  intro x hx
  obtain ⟨i,hi⟩ : ∃ i : Fin l, LiLiuCentralOddSamples.oddSampleMap N r x (p i : ZMod N) ≠ 0 := by
    by_contra! all
    apply hx
    apply hinj
    funext i
    simpa using all i
  have before : p i < d := Nat.lt_succ_of_le (Finset.le_sup (f := p) (Finset.mem_univ i))
  have span : d ≤ d*N := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left d (show 1 ≤ N from NeZero.pos N)
  have hpi := before.trans_le span
  obtain ⟨g,w,s,h⟩ := detect_at_prime hd he hl hg ha (mirrorTest r x) (mirrorWeight hr x)
    (hp i).2.1 (hp i).2.2 (le_max_right R N) (hp i).1 hpi hi
  refine ⟨g,w,s.trans (Ioi_subset_Ioi ?_),h⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_left R N) (by positivity)

end LiLiuRemoteDetection

#print axioms LiLiuRemoteDetection.detect_at_prime
#print axioms LiLiuRemoteDetection.eventually_remote_detection
