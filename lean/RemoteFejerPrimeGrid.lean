import FrozenLocalFourPrimeRank
import RemoteGridDifferenceCount
import RemoteFejerProduct

noncomputable section
open Finset Filter MeasureTheory ConditionalGoldbach
open scoped Topology FourierTransform SchwartzMap ComplexConjugate

namespace LiLiuRemoteSelberg

abbrev GridQuad (m : ℕ) := Fin m × Fin m × Fin m × Fin m

def differenceHeight (c L : ℝ) (z : ℤ) := 2*Real.pi*c*(z:ℝ)/L

theorem differenceHeight_sub (c L : ℝ) (a b : ℕ) :
    differenceHeight c L ((a:ℤ)-b) = gridHeight c L a-gridHeight c L b := by
  unfold differenceHeight gridHeight
  push_cast
  ring

def differenceWindow (W : 𝓢(ℝ,ℂ)) (N M : ℕ) (X c L T t v x : ℝ) :=
  edgeWindow W (edgeEntry N M X (line (c/L) t) (line (c/L) v))
    (fun p q => ratioFrequency p.val q.val) T x

def basePrimeWindow (W : 𝓢(ℝ,ℂ)) (N M : ℕ) (X σ T x : ℝ) :=
  edgeWindow W (edgeEntry N M X (σ:ℂ) (σ:ℂ)) (fun p q => ratioFrequency p.val q.val) T x

def gridFrequencyWeight (m : ℕ) (c L w : ℝ) :=
  ‖∑ a : Fin m, heightPhase w (gridHeight c L a)‖^2

/-- The coefficients at height zero multiplied by two nonnegative finite
Fourier kernels, with all four prime endpoints distinct. -/
def fejerFourPrimeIntegrand (W : 𝓢(ℝ,ℂ)) (m N M : ℕ) (X c L T x : ℝ) :=
  let A := basePrimeWindow W N M X (c/L) T x
  ∑ p, ∑ q, ∑ u, ∑ v,
    if p≠q ∧ u≠v ∧ ¬(p=u ∨ p=v ∨ q=u ∨ q=v) then
      (A p q*conj (A u v)).re * gridFrequencyWeight m c L (Real.log u.val-Real.log p.val) *
        gridFrequencyWeight m c L (Real.log q.val-Real.log v.val)
    else 0

def diffHeights {m : ℕ} (c L : ℝ) (g : GridQuad m) :=
  (gridHeight c L g.1-gridHeight c L g.2.1, gridHeight c L g.2.2.1-gridHeight c L g.2.2.2)

private theorem phase_pair (w z t : ℝ) :
    heightPhase w t * conj (heightPhase z t) = heightPhase (w-z) t := by
  simp only [heightPhase,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    ←Complex.exp_add,Complex.ofReal_sub]
  congr 1
  ring

private theorem phase_height_sub (w a b : ℝ) :
    heightPhase w (a-b) = heightPhase w a*conj (heightPhase w b) := by
  simp only [heightPhase,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    ←Complex.exp_add,Complex.ofReal_sub]
  congr 1
  ring

private theorem window_pair_heights (W : 𝓢(ℝ,ℂ)) (N M : ℕ) (X c L T t v x : ℝ)
    (p q u w : ↥(largePrimeVertices N M)) :
    let A := differenceWindow W N M X c L T t v x
    let B := basePrimeWindow W N M X (c/L) T x
    A p q * conj (A u w) = (B p q * conj (B u w)) *
      heightPhase (Real.log u.val-Real.log p.val) t * heightPhase (Real.log q.val-Real.log w.val) v := by
  dsimp only
  have h₁ := phase_pair (-Real.log p.val) (-Real.log u.val) t
  have h₂ := phase_pair (-Real.log w.val) (-Real.log q.val) v
  rw [show -Real.log p.val- -Real.log u.val=Real.log u.val-Real.log p.val by ring] at h₁
  rw [show -Real.log w.val- -Real.log q.val=Real.log q.val-Real.log w.val by ring] at h₂
  rw [←h₁,←h₂]
  simp only [differenceWindow,basePrimeWindow,edgeWindow,edgeEntry_two_heights,map_mul,
    RingHomCompTriple.comp_apply,RingHom.id_apply]
  ring

theorem fejer_four_prime_identity (W : 𝓢(ℝ,ℂ)) (m N M : ℕ) (X c L T x : ℝ) :
    (∑ g : GridQuad m, edgeDisjoint (differenceWindow W N M X c L T
      (diffHeights c L g).1 (diffHeights c L g).2 x)) =
      fejerFourPrimeIntegrand W m N M X c L T x := by
  classical
  let V := ↥(largePrimeVertices N M)
  let P (k : V×V×V×V) := k.1≠k.2.1 ∧ k.2.2.1≠k.2.2.2 ∧
    ¬(k.1=k.2.2.1 ∨ k.1=k.2.2.2 ∨ k.2.1=k.2.2.1 ∨ k.2.1=k.2.2.2)
  let B := basePrimeWindow W N M X (c/L) T x
  let Z (k : V×V×V×V) := B k.1 k.2.1 * conj (B k.2.2.1 k.2.2.2)
  let w₁ (k : V×V×V×V) := Real.log k.2.2.1.val-Real.log k.1.val
  let w₂ (k : V×V×V×V) := Real.log k.2.1.val-Real.log k.2.2.2.val
  let F (g : GridQuad m) (k : V×V×V×V) := if P k then
    (Z k * heightPhase (w₁ k) (diffHeights c L g).1 * heightPhase (w₂ k) (diffHeights c L g).2).re else 0
  have hgrid (g : GridQuad m) : edgeDisjoint (differenceWindow W N M X c L T
      (diffHeights c L g).1 (diffHeights c L g).2 x) = ∑ k, F g k := by
    simp only [F,Z,B,w₁,w₂,P,Fintype.sum_prod_type,edgeDisjoint,window_pair_heights]
    apply sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    split_ifs <;> rfl
  simp_rw [hgrid]
  rw [sum_comm]
  let G (k : V×V×V×V) := if P k then (Z k).re*gridFrequencyWeight m c L (w₁ k)*
    gridFrequencyWeight m c L (w₂ k) else 0
  have he : fejerFourPrimeIntegrand W m N M X c L T x=∑ k,G k := by
    simp only [G,Z,B,P,w₁,w₂,Fintype.sum_prod_type,fejerFourPrimeIntegrand]
    apply sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    split_ifs <;> rfl
  rw [he]
  apply sum_congr rfl
  intro k _
  by_cases hk : P k
  · simp only [F,G,ite_eq_left hk,Fintype.sum_prod_type,diffHeights,phase_height_sub]
    exact fejer_product_sum_re (fun a : Fin m => heightPhase (w₁ k) (gridHeight c L a))
      (fun d : Fin m => heightPhase (w₂ k) (gridHeight c L d)) (Z k)
  · simp [F,G,hk]

theorem fejer_four_prime_integral (W : 𝓢(ℝ,ℂ)) (m N M : ℕ) (X c L : ℝ) {T : ℝ} (hT : 0<T) :
    (∑ g : GridQuad m, T * ∫ x, edgeDisjoint (differenceWindow W N M X c L T
      (diffHeights c L g).1 (diffHeights c L g).2 x)) =
      T*∫ x, fejerFourPrimeIntegrand W m N M X c L T x := by
  rw [←mul_sum]
  apply congrArg (T * ·)
  rw [←integral_finsetSum]
  · exact integral_congr_ae (Eventually.of_forall (fejer_four_prime_identity W m N M X c L T))
  · intro g _
    exact (edge_window_masked_plancherel
      (fun p q u v => p≠q ∧ u≠v ∧ ¬(p=u ∨ p=v ∨ q=u ∨ q=v)) W _ _ hT).1

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.fejer_four_prime_identity
#print axioms LiLiuRemoteSelberg.fejer_four_prime_integral
