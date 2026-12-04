import RemotePrefixModel
import RemotePrefixShell

noncomputable section
open Finset Set ConditionalGoldbach GoldbachSpectral435 GoldbachSpectral435.PhysicalTests
open LiLiuRemoteMixed LiLiuRemoteSamples LiLiuResidueSquares
namespace LiLiuRemotePrefix

def nodeHat (M p : ℕ) (t : ℝ) :=
  Real.smoothTransition ((M:ℝ)*t-p+1)-Real.smoothTransition ((M:ℝ)*t-p)

private theorem hat_support {M : ℕ} (hM : 0<M) (p : ℕ) : Function.support (nodeHat M p) ⊆
    Set.Icc (((p:ℝ)-1)/M) (((p:ℝ)+1)/M) := by
  have hp : 0<(M:ℝ) := by exact_mod_cast hM
  intro t ht
  by_contra hout
  apply ht
  by_cases h : ((p:ℝ)-1)/M≤t
  · have hr := (div_lt_iff₀ hp).mp (lt_of_not_ge (fun h' => hout ⟨h,h'⟩))
    simp [nodeHat,Real.smoothTransition.one_of_one_le (show 1≤(M:ℝ)*t-p by linarith only [hr,mul_comm (M:ℝ) t]),
      Real.smoothTransition.one_of_one_le (show 1≤(M:ℝ)*t-p+1 by linarith only [hr,mul_comm (M:ℝ) t])]
  · have hl := (lt_div_iff₀ hp).mp (lt_of_not_ge h)
    simp [nodeHat,Real.smoothTransition.zero_of_nonpos (show (M:ℝ)*t-p≤0 by linarith only [hl,mul_comm (M:ℝ) t]),
      Real.smoothTransition.zero_of_nonpos (show (M:ℝ)*t-p+1≤0 by linarith only [hl,mul_comm (M:ℝ) t])]

def hat_allowed {M p : ℕ} (hp : 1<p) (hend : p+1<M) : FiniteModelWeight (nodeHat M p) := by
  have hM : 0<(M:ℝ) := by exact_mod_cast (by omega : 0<M)
  have ht : ContDiff ℝ 6 (fun t : ℝ => (M:ℝ)*t-p) := (contDiff_const.mul contDiff_id).sub contDiff_const
  exact ⟨(Real.smoothTransition.contDiff.comp (ht.add contDiff_const)).sub (Real.smoothTransition.contDiff.comp ht),
    ((p:ℝ)-1)/M,((p:ℝ)+1)/M,div_pos (sub_pos.mpr (by exact_mod_cast hp)) hM,
    (div_lt_one hM).mpr (by exact_mod_cast hend),div_le_div_of_nonneg_right (by linarith) hM.le,hat_support (by omega) p⟩

private theorem hat_unit (M p : ℕ) (t : ℝ) : |nodeHat M p t|≤1 := by
  dsimp [nodeHat]
  rw [abs_le]
  constructor <;> linarith only [Real.smoothTransition.nonneg ((M:ℝ)*t-p+1),Real.smoothTransition.nonneg ((M:ℝ)*t-p),
    Real.smoothTransition.le_one ((M:ℝ)*t-p+1),Real.smoothTransition.le_one ((M:ℝ)*t-p)]

theorem hat_sample {M : ℕ} (hM : 0<M) (p n : ℕ) : nodeHat M p ((n:ℝ)/M)=if n=p then 1 else 0 := by
  simp only [nodeHat,mul_div_cancel₀ _ (by exact_mod_cast hM.ne' : (M:ℝ)≠0)]
  split_ifs with h
  · simp [h]
  · rcases lt_or_gt_of_ne h with h|h
    · have h' : (n:ℝ)+1≤p := by exact_mod_cast h
      rw [Real.smoothTransition.zero_of_nonpos (by linarith),Real.smoothTransition.zero_of_nonpos (by linarith),sub_zero]
    · have h' : (p:ℝ)+1≤n := by exact_mod_cast h
      rw [Real.smoothTransition.one_of_one_le (by linarith),Real.smoothTransition.one_of_one_le (by linarith),sub_self]

/-- Difference between an entry of the actual residual operator and its
prime coefficient, with a uniform error independent of the selected prime. -/
theorem genuine_hat_entry {N d p : ℕ} [NeZero N] (hd : 0<d) (he : Even N)
    (hl : Real.exp 10<(N:ℝ)) (grh : LiLiuPositiveRank.frozenLocalGRH N) (ha : alpha N<beta)
    (hp : p.Prime) (hnp : N<p) (hend : p+1<d*N)
    {f : ℝ→ℝ} (hf : FiniteModelWeight f) (hs : Function.support f ⊆ Set.Icc (3/8:ℝ) (5/8))
    {A B : ℝ} (hA : 0≤A) (hB : 0≤B) (hw : ∀ j∈range (2*d),|singularSeries ((j+1)*N)|≤A) (hb : ∀ t,|f t|≤B) :
    let M := d*N
    let hm := Nat.mul_pos hd (NeZero.pos N)
    let u := testVector N M hm (inflate d f) (inflated (by exact_mod_cast hd) hf)
    let v := testVector N M hm (nodeHat M p) (hat_allowed hp.one_lt hend)
    let b := residueSample N N f (p:ZMod N)-residueSample N N f (-(p:ZMod N))
    |Real.sqrt M*(inner ℂ u (residualOperator ha N v)).re-Real.log p*b|≤6*A*B/Real.sqrt N := by
  intro M hm u v b
  have hm' : 0<M := hm
  have hf' := inflated (by exact_mod_cast hd : 1≤(d:ℝ)) hf
  have hg' := hat_allowed hp.one_lt hend
  have hcop : p.Coprime N := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (NeZero.pos N) hnp)
  have hsingle (n : ℕ) (hne : n≠p) : sampleValue M n (nodeHat M p)=0 := by
    simp [sampleValue,hat_sample hm',hne]
  have hdg (n : ℕ) : sampleValue M n (inflate d f)*sampleValue M n (nodeHat M p)=0 := by
    by_cases h : n=p
    · subst n
      rw [sample_inflate (NeZero.pos N) hd]
      have hh : f ((p:ℝ)/N)=0 := by
        by_contra h
        have h1 := (hs h).2
        have h2 : 1≤(p:ℝ)/N := (one_le_div (by exact_mod_cast NeZero.pos N)).mpr (by exact_mod_cast hnp.le)
        linarith
      simp [sampleValue,hh]
    · rw [hsingle n h,mul_zero]
  have har := mixedArithmetic_single (inflate d f) (nodeHat M p) (mem_range.mpr (by dsimp [M];omega))
    hcop (fun n _ h => hsingle n h) (fun n _ => hdg n)
  have hbase : mixedArithmetic N M (inflate d f) (nodeHat M p)=Real.log p*b/Real.sqrt M := by
    rw [har,residue_inflate (NeZero.pos N) hd f hf,residue_inflate (NeZero.pos N) hd f hf]
    simp [b,sampleValue,hat_sample hm',mangoldt,ArithmeticFunction.vonMangoldt_apply_prime hp]
    ring
  have hh := mixed_entry hd he hl grh ha (inflate d f) (nodeHat M p) hf' hg'
  change (inner ℂ u (residualOperator ha N v)).re=mixedArithmetic N M _ _-mixedModel N d _ _ at hh
  rw [hh,hbase,mul_sub,mul_div_cancel₀ _ (Real.sqrt_pos.mpr (by exact_mod_cast hm)).ne']
  rw [show Real.log p*b-Real.sqrt M*mixedModel N d (inflate d f) (nodeHat M p)-Real.log p*b =
      -(Real.sqrt M*mixedModel N d (inflate d f) (nodeHat M p)) by ring,abs_neg,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact single_node_model_bound (NeZero.pos N) hd p hf hg' hs hA hB hw hb (hat_support hm p) (hat_unit M p)

end LiLiuRemotePrefix
#print axioms LiLiuRemotePrefix.hat_allowed
#print axioms LiLiuRemotePrefix.hat_sample
#print axioms LiLiuRemotePrefix.genuine_hat_entry
