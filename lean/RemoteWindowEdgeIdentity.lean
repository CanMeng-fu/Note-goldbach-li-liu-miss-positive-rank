import RemoteRatioPlancherel
import RemoteEdgeDisjoint

noncomputable section
open Finset MeasureTheory OAI.Ostmann
open scoped SchwartzMap FourierTransform ComplexConjugate

namespace LiLiuRemoteSelberg

variable {ι : Type*} [Fintype ι]

def edgeWindow (W : 𝓢(ℝ, ℂ)) (a : ι → ι → ℂ) (ξ : ι → ι → ℝ) (T x : ℝ) (p q : ι) : ℂ :=
  a p q * W ((x-ξ p q)/(1/T))

def edgePhase (a : ι → ι → ℂ) (ξ : ι → ι → ℝ) (T y : ℝ) (p q : ι) : ℂ :=
  a p q * Vv (-(ξ p q*(T*y)))

def edgePairForm (P : ι → ι → ι → ι → Prop) [∀ p q u v, Decidable (P p q u v)]
    (A : ι → ι → ℂ) : ℝ :=
  ∑ p, ∑ q, ∑ u, ∑ v, if P p q u v then (A p q*conj (A u v)).re else 0

/-- Mixed Plancherel with an arbitrary mask on ordered pairs of edges. -/
theorem edge_window_masked_plancherel (P : ι → ι → ι → ι → Prop) [∀ p q u v, Decidable (P p q u v)]
    (W : 𝓢(ℝ, ℂ)) (a : ι → ι → ℂ) (ξ : ι → ι → ℝ) {T : ℝ} (hT : 0 < T) :
    Integrable (fun x => edgePairForm P (edgeWindow W a ξ T x)) ∧
    Integrable (fun y => ‖𝓕 W y‖^2 * edgePairForm P (edgePhase a ξ T y)) ∧
    T * (∫ x, edgePairForm P (edgeWindow W a ξ T x)) =
      ∫ y, ‖𝓕 W y‖^2 * edgePairForm P (edgePhase a ξ T y) := by
  let F (k : ι×ι×ι×ι) (x : ℝ) := if P k.1 k.2.1 k.2.2.1 k.2.2.2 then
    (edgeWindow W a ξ T x k.1 k.2.1 * conj (edgeWindow W a ξ T x k.2.2.1 k.2.2.2)).re else 0
  let G (k : ι×ι×ι×ι) (y : ℝ) := if P k.1 k.2.1 k.2.2.1 k.2.2.2 then
    ‖𝓕 W y‖^2 * (edgePhase a ξ T y k.1 k.2.1 * conj (edgePhase a ξ T y k.2.2.1 k.2.2.2)).re else 0
  have hf (k : ι×ι×ι×ι) : Integrable (F k) := by
    rcases k with ⟨p,q,u,v⟩
    by_cases hp : P p q u v
    · simpa only [F,edgeWindow,ite_eq_left hp] using
        ratio_cross_window_integrable W (a p q) (a u v) (ξ p q) (ξ u v) hT
    · simpa only [F,ite_eq_right hp,Pi.zero_def] using (integrable_zero ℝ ℝ volume)
  have hg (k : ι×ι×ι×ι) : Integrable (G k) := by
    rcases k with ⟨p,q,u,v⟩
    by_cases hp : P p q u v
    · simpa only [G,edgePhase,ite_eq_left hp] using
        ratio_cross_fourier_integrable W (a p q) (a u v) (ξ p q) (ξ u v) T
    · simpa only [G,ite_eq_right hp,Pi.zero_def] using (integrable_zero ℝ ℝ volume)
  have heq (k : ι×ι×ι×ι) : T * ∫ x, F k x = ∫ y, G k y := by
    rcases k with ⟨p,q,u,v⟩
    by_cases hp : P p q u v
    · simpa only [F,G,edgeWindow,edgePhase,ite_eq_left hp] using
        ratio_window_cross_plancherel W (a p q) (a u v) (ξ p q) (ξ u v) hT
    · simp [F,G,hp]
  have hphys (x : ℝ) : edgePairForm P (edgeWindow W a ξ T x) = ∑ k, F k x := by
    simp only [F,edgePairForm,Fintype.sum_prod_type]
  have hfreq (y : ℝ) : ‖𝓕 W y‖^2 * edgePairForm P (edgePhase a ξ T y) = ∑ k, G k y := by
    simp only [G,edgePairForm,Fintype.sum_prod_type,mul_sum,mul_ite,mul_zero]
  simp_rw [hphys,hfreq]
  refine ⟨integrable_finsetSum _ (fun k _ => hf k), integrable_finsetSum _ (fun k _ => hg k), ?_⟩
  rw [integral_finsetSum _ (fun k _ => hf k), integral_finsetSum _ (fun k _ => hg k), mul_sum]
  exact sum_congr rfl fun k _ => heq k

variable [DecidableEq ι]

theorem edge_window_overlap_plancherel (W : 𝓢(ℝ, ℂ)) (a : ι → ι → ℂ) (ξ : ι → ι → ℝ)
    {T : ℝ} (hT : 0 < T) :
    T * (∫ x, edgeOverlap (edgeWindow W a ξ T x)) = ∫ y, ‖𝓕 W y‖^2 * edgeOverlap (edgePhase a ξ T y) :=
  (edge_window_masked_plancherel (fun p q u v => p=u ∨ p=v ∨ q=u ∨ q=v) W a ξ hT).2.2

theorem edge_window_disjoint_plancherel (W : 𝓢(ℝ, ℂ)) (a : ι → ι → ℂ) (ξ : ι → ι → ℝ)
    {T : ℝ} (hT : 0 < T) :
    T * (∫ x, edgeDisjoint (edgeWindow W a ξ T x)) = ∫ y, ‖𝓕 W y‖^2 * edgeDisjoint (edgePhase a ξ T y) :=
  (edge_window_masked_plancherel (fun p q u v => p≠q ∧ u≠v ∧ ¬(p=u ∨ p=v ∨ q=u ∨ q=v)) W a ξ hT).2.2

theorem edge_window_energy_split (W : 𝓢(ℝ, ℂ)) (a : ι → ι → ℂ) (ξ : ι → ι → ℝ)
    {T : ℝ} (hT : 0 < T) (hdiag : ∀ p, a p p=0) :
    (∫ x, ‖∑ p, ∑ q, edgeWindow W a ξ T x p q‖^2) =
      (∫ x, edgeDisjoint (edgeWindow W a ξ T x)) + ∫ x, edgeOverlap (edgeWindow W a ξ T x) := by
  have point (x : ℝ) := edge_total_eq_disjoint_add_overlap (edgeWindow W a ξ T x)
    (fun p => by simp [edgeWindow,hdiag])
  simp_rw [point]
  exact integral_add (edge_window_masked_plancherel
    (fun p q u v => p≠q ∧ u≠v ∧ ¬(p=u ∨ p=v ∨ q=u ∨ q=v)) W a ξ hT).1
    (edge_window_masked_plancherel (fun p q u v => p=u ∨ p=v ∨ q=u ∨ q=v) W a ξ hT).1

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.edge_window_masked_plancherel
#print axioms LiLiuRemoteSelberg.edge_window_overlap_plancherel
#print axioms LiLiuRemoteSelberg.edge_window_disjoint_plancherel
#print axioms LiLiuRemoteSelberg.edge_window_energy_split
