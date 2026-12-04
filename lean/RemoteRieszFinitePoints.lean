import KernelPositiveIndex

noncomputable section
open Finset LiLiuPositiveRank

namespace LiLiuKernelIndex

private lemma shifted_moment {N : ℕ} (K G : ℂ → ℂ → ℂ) (t : ℝ) (c : Point N →₀ ℂ) :
    (moment (fun u v => K u v-(t : ℂ)*G u v) c).re =
      (moment K c).re - t * (moment G c).re := by
  have heq : moment (fun u v => K u v-(t : ℂ)*G u v) c =
      moment K c - (t : ℂ)*moment G c := by
    unfold moment
    simp only [mul_sub, sum_sub_distrib, mul_sum]
    congr 1
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  simp [heq, Complex.mul_re]

private lemma moment_on_points {N m : ℕ} (s : Fin m ↪ Point N)
    (K : ℂ → ℂ → ℂ) (c : Point N →₀ ℂ) (hs : c.support ⊆ univ.map s) :
    moment K c = ∑ i, ∑ j, star (c (s i)) * (c (s j) * K (s i).val (s j).val) := by
  classical
  let term := fun (p q : Point N) => star (c p)*(c q*K p.val q.val)
  have hz {p : Point N} (hp : p ∉ c.support) : c p = 0 := Finsupp.notMem_support_iff.mp hp
  change (∑ p ∈ c.support, ∑ q ∈ c.support, term p q) = _
  calc
    _ = ∑ p ∈ c.support, ∑ q ∈ univ.map s, term p q := by
      exact sum_congr rfl fun p _ => sum_subset hs fun q _ hq => by simp [term, hz hq]
    _ = ∑ p ∈ univ.map s, ∑ q ∈ univ.map s, term p q := by
      exact sum_subset hs fun p _ hp => by simp [term, hz hp]
    _ = _ := by simp [term, sum_map]

private lemma coordinates {N k m : ℕ} (s : Fin m ↪ Point N)
    (f : Fin k → (Point N →₀ ℂ)) (hs : ∀ i, (f i).support ⊆ univ.map s)
    (K : ℂ → ℂ → ℂ) (x : Fin k → ℂ) :
    let c := ∑ i, x i • f i
    let z := fun j => ∑ i, x i * f i (s j)
    moment K c = ∑ i, ∑ j, star (z i) * (z j * K (s i).val (s j).val) := by
  classical
  intro c z
  have happ (p : Point N) : c p = ∑ i, x i*f i p := by
    simp [c]
  have hcs : c.support ⊆ univ.map s := by
    intro p hp
    by_contra hn
    apply Finsupp.mem_support_iff.mp hp
    rw [happ]
    exact sum_eq_zero fun i _ => by
      rw [Finsupp.notMem_support_iff.mp (fun hi => hn (hs i hi)), mul_zero]
  simpa only [z, happ] using moment_on_points s K c hcs

/-- Coordinates on distinct strip points for the frozen kernel certificate.
The unit sphere is the sup-norm sphere of the original coefficient space. -/
theorem finitePositiveCertificate_iff_points {N k : ℕ} [NeZero N] (t : ℝ) :
    FinitePositiveCertificate N k t ↔
      ∃ (m : ℕ) (s : Fin m ↪ Point N) (w : Fin k → Fin m → ℂ),
      ∀ x : Fin k → ℂ, ‖x‖ = 1 →
        let z := fun j => ∑ l, x l*w l j
        0 < (∑ i, ∑ j, star (z i) * (z j * (frozenHardyKernel N (s i).val (s j).val -
          (t : ℂ) * evaluationGram N (s i).val (s j).val))).re := by
  classical
  let K := fun u v => frozenHardyKernel N u v-(t : ℂ)*evaluationGram N u v
  have hform {m : ℕ} (s : Fin m ↪ Point N) (f : Fin k → (Point N →₀ ℂ))
      (hs : ∀ i, (f i).support ⊆ univ.map s) (x : Fin k → ℂ) :
      let c := ∑ i, x i • f i
      let z := fun j => ∑ i, x i * f i (s j)
      (t*(moment (evaluationGram N) c).re < (moment (frozenHardyKernel N) c).re) ↔
        0 < (∑ i, ∑ j, star (z i)*(z j*K (s i).val (s j).val)).re := by
    dsimp only
    rw [← coordinates s f hs K x, shifted_moment]
    exact sub_pos.symm
  constructor
  · rintro ⟨f, hf⟩
    let S := univ.biUnion (fun i => (f i).support)
    let s : Fin S.card ↪ Point N := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
    have hs (i : Fin k) : (f i).support ⊆ univ.map s := by
      intro p hp
      have hS : p ∈ S := mem_biUnion.mpr ⟨i,mem_univ _,hp⟩
      refine mem_map.mpr ⟨S.equivFin ⟨p,hS⟩,mem_univ _,?_⟩
      exact congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨p,hS⟩)
    exact ⟨S.card, s, fun i j => f i (s j), fun x hx => (hform s f hs x).mp (hf x hx)⟩
  · rintro ⟨m,s,w,hw⟩
    let f := fun i : Fin k => Finsupp.embDomain s (Finsupp.equivFunOnFinite.symm (w i))
    have hs (i : Fin k) : (f i).support ⊆ univ.map s := by
      simp only [f, Finsupp.support_embDomain]
      exact Finset.map_subset_map.mpr (subset_univ _)
    have hval (i : Fin k) (j : Fin m) : f i (s j) = w i j := by
      simp [f]
    refine ⟨f, fun x hx => (hform s f hs x).mpr ?_⟩
    simpa only [hval, K] using hw x hx

end LiLiuKernelIndex

#print axioms LiLiuKernelIndex.finitePositiveCertificate_iff_points
