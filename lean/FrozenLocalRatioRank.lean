import Conjectures.Goldbach.DyadicCellShortPrimeFloor
import FrozenLargePrimeBoundedRank
import RemoteLargePrimeMatrix
import RemoteFrobeniusSubspace
import RemoteSymmetricHeightMinimum
import RemoteLocalRatioDiagonal

noncomputable section
open Finset Filter MeasureTheory ConditionalGoldbach LiLiuFrozenReduction LiLiuPositiveRank
open scoped SchwartzMap FourierTransform ComplexConjugate Topology

namespace LiLiuRemoteSelberg

def ratioFrequency (p q : ℕ) : ℝ := (Real.log p-Real.log q)/(2*Real.pi)

theorem ratio_phase (p q : ℕ) (t : ℝ) :
    OAI.Ostmann.Vv (-(ratioFrequency p q*t)) = heightPhase (Real.log q-Real.log p) t := by
  unfold OAI.Ostmann.Vv ratioFrequency heightPhase
  push_cast
  congr 1
  field_simp
  ring

private abbrev EdgePair (N M : ℕ) := ↥(largePrimeVertices N M) × ↥(largePrimeVertices N M)

private def baseEdge {r : ℕ} (N M : ℕ) (X c L : ℝ) (i j : Fin r) (e : EdgePair N M) :=
  edgeEntry N M X (gridPoint c L i) (gridPoint c L j) e.1 e.2

/-- The coefficients in each window are summed with their true residue signs
before the square is taken. The outer integral uses the logarithmic ratio as variable. -/
def localRatioEnergy (W : 𝓢(ℝ,ℂ)) {r : ℕ} (N M : ℕ) (X c L T : ℝ) :=
  ∑ i : Fin r, ∑ j : Fin r, ∫ x : ℝ,
    ‖∑ e : EdgePair N M, baseEdge N M X c L i j e *
      W ((x-ratioFrequency e.1.val e.2.val)/(1/T))‖^2

/-- Edges at the same point of a window can have log-ratios at most 4π/T apart. -/
theorem local_ratio_overlap {W : 𝓢(ℝ,ℂ)} (hs : ∀ x, 1≤|x| → W x=0)
    {T x : ℝ} (hT : 0<T) {p q u v : ℕ}
    (h₁ : W ((x-ratioFrequency p q)/(1/T))≠0) (h₂ : W ((x-ratioFrequency u v)/(1/T))≠0) :
    |(Real.log q-Real.log p)-(Real.log v-Real.log u)| < 4*Real.pi/T := by
  have h (a : ℝ) (ha : W ((x-a)/(1/T))≠0) : |x-a| < 1/T := by
    have h' : |(x-a)/(1/T)|<1 := lt_of_not_ge (fun hh => ha (hs _ hh))
    rw [abs_div,abs_of_pos (by positivity : 0<1/T),div_lt_one (by positivity)] at h'
    exact h'
  have hab := abs_le.mp (h _ h₁).le
  have hcd := abs_lt.mp (h _ h₂)
  have hdiff : |ratioFrequency p q-ratioFrequency u v|<2/T := by
    rw [show 2/T=(1/T)+(1/T) by ring]
    exact abs_lt.mpr ⟨by linarith only [hab.2,hcd.1],by linarith only [hab.1,hcd.2]⟩
  have he : (Real.log q-Real.log p)-(Real.log v-Real.log u) =
      -(2*Real.pi)*(ratioFrequency p q-ratioFrequency u v) := by
    unfold ratioFrequency
    field_simp
    ring
  rw [he,abs_mul,abs_neg,abs_of_pos (by positivity : 0<2*Real.pi)]
  exact (mul_lt_mul_of_pos_left hdiff (by positivity : 0<2*Real.pi)).trans_eq (by ring)

private theorem height_matrix_of_local_energy {r : ℕ} (N M : ℕ) (X c L : ℝ)
    {T b : ℝ} (hT : 0<T) (hb : 0<b) (W : 𝓢(ℝ,ℂ)) (hw : ∀ t, |t|≤1 → b≤‖𝓕 W t‖)
    (B : ℝ) (hB : localRatioEnergy (r:=r) W N M X c L T ≤ (1/T)^2*b^2*((2*T)*B)) :
    ∃ t ∈ Set.Icc (-T) T, (∑ i : Fin r, ∑ j : Fin r, ‖∑ p,∑ q,
      edgeEntry N M X (shiftPoint c L t i) (shiftPoint c L t j) p q‖^2) ≤ B := by
  classical
  let f (e : EdgePair N M) := ratioFrequency e.1.val e.2.val
  let A (i j : Fin r) := baseEdge N M X c L i j
  let F (i j : Fin r) (t : ℝ) := ‖∑ e, A i j e * OAI.Ostmann.Vv (-(f e*t))‖^2
  have hf (i j : Fin r) : Continuous (F i j) := by
    dsimp [F,OAI.Ostmann.Vv]
    fun_prop
  obtain ⟨t,ht,hm⟩ := symmetric_height_minimum F hf hT
  let scale := (1/T)^2*b^2
  have hscale : 0<scale := by dsimp [scale]; positivity
  have hwin : 1/T*T≤1 := by simp [hT.ne']
  have hh : scale*(∑ i,∑ j,∫ u in Set.Icc (-T) T,F i j u) ≤
      localRatioEnergy (r:=r) W N M X c L T := by
    unfold localRatioEnergy
    simp_rw [mul_sum]
    apply sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    exact OAI.Ostmann.V1g8 W b (1/T) T hb (by positivity) hwin hw (A i j) f
  have hsum := (mul_le_mul_of_nonneg_left hm hscale.le).trans (hh.trans hB)
  have hs := (mul_le_mul_iff_right₀ (by positivity : 0<2*T)).mp
    ((mul_le_mul_iff_right₀ hscale).mp hsum)
  refine ⟨t,ht,?_⟩
  have he (i j : Fin r) : ‖∑ p,∑ q,edgeEntry N M X (shiftPoint c L t i) (shiftPoint c L t j) p q‖^2 =
      F i j t := by
    dsimp only [F,A,f,baseEdge]
    rw [Fintype.sum_prod_type]
    simp only [shiftPoint_eq,edgeEntry_height_shift,ratio_phase]
  simpa only [he] using hs

/-- Any window with a Fourier lower bound on the unit interval can be used. -/
theorem local_ratio_energy_suffices_for_window {c K b : ℝ} (hc : 1<c) (hK : 0<K)
    (W : 𝓢(ℝ,ℂ)) (hb : 0<b) (hfour : ∀ t, |t|≤1 → b≤‖𝓕 W t‖) :
    ∃ D : ℝ, 1≤D ∧
      ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
        frozenLocalGRH N →
        let L := Real.log N
        let k := max 1 ⌊L^2⌋₊
        let r := 2*k
        let T := K*L
        let X := Real.exp (D*L)
        trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*(k:ℝ)) →
        T*localRatioEnergy (r:=r) W N ⌊X⌋₊ X c L T ≤ b^2*modelGain c^2/4096*(r:ℝ)*L^4) → Goal) := by
  obtain ⟨D,hD,hs⟩ := bounded_large_prime_floor_suffices hc hK.le
  refine ⟨D,hD,?_⟩
  intro hloc
  apply hs
  filter_upwards [hloc,eventually_ge_atTop (2:ℕ)] with N hl hn
  intro inst he hlrg hg
  dsimp only
  intro hm
  let L := Real.log N
  let k := max 1 ⌊L^2⌋₊
  let r := 2*k
  let X := Real.exp (D*L)
  let T := K*L
  let g := modelGain c
  let τ := g/32*L^2
  have hL : 0<L := Real.log_pos (by exact_mod_cast hn)
  have hT : 0<T := mul_pos hK hL
  have hg' : 0<g := modelGain_pos (zero_lt_one.trans hc)
  have hτ : 0<τ := by dsimp [τ]; positivity
  have hraw := hl inst he hlrg hg hm
  change T*localRatioEnergy (r:=r) W N ⌊X⌋₊ X c L T ≤ b^2*g^2/4096*(r:ℝ)*L^4 at hraw
  have hbudget : localRatioEnergy (r:=r) W N ⌊X⌋₊ X c L T ≤
      (1/T)^2*b^2*((2*T)*((r:ℝ)/8*τ^2)) := by
    apply (mul_le_mul_iff_right₀ hT).mp
    apply hraw.trans_eq
    dsimp only [τ]
    field_simp
    ring
  obtain ⟨t,ht,hmat⟩ := height_matrix_of_local_energy N ⌊X⌋₊ X c L hT hb W hfour _ hbudget
  let A : Matrix (Fin r) (Fin r) ℂ := fun i j => ∑ p,∑ q,edgeEntry N ⌊X⌋₊ X
    (shiftPoint c L t i) (shiftPoint c L t j) p q
  obtain ⟨U,hd,hu⟩ := frobenius_subspace A hτ
  refine ⟨t,abs_le.mpr ht,U,?_,?_⟩
  · apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hτ)).mp
    exact hd.trans hmat
  · intro z hz
    have h := (abs_le.mp (hu z hz)).1
    change -(g/32)*L^2*‖z‖^2 ≤ largePrimeFarOffDiagonal N 0 D (fun j : Fin r => shiftPoint c L t j) z
    rw [large_prime_far_edge_expansion]
    change -(g/32)*L^2*‖z‖^2 ≤ (∑ i,∑ j,z i*conj (z j)*A i j).re
    dsimp only [τ] at h
    linarith only [h]

/-- There is a fixed compactly supported window whose local ratio energy at
width 1/(K log N) suffices for the full original frozen rank and threshold. -/
theorem local_ratio_energy_suffices {c K : ℝ} (hc : 1<c) (hK : 0<K) :
    ∃ (b : ℝ) (W : 𝓢(ℝ,ℂ)) (D : ℝ), 0<b ∧ (∀ x, 1≤|x| → W x=0) ∧
      (∀ x, ‖W x‖≤1) ∧ 1≤D ∧
      ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
        frozenLocalGRH N →
        let L := Real.log N
        let k := max 1 ⌊L^2⌋₊
        let r := 2*k
        let T := K*L
        let X := Real.exp (D*L)
        trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*(k:ℝ)) →
        T*localRatioEnergy (r:=r) W N ⌊X⌋₊ X c L T ≤ b^2*modelGain c^2/4096*(r:ℝ)*L^4) → Goal) := by
  obtain ⟨b,W,hb,hW,hW1,hfour⟩ := OAI.Ostmann.V1o7
  obtain ⟨D,hD,h⟩ := local_ratio_energy_suffices_for_window hc hK W hb hfour
  exact ⟨b,W,D,hb,hW,hW1,hD,h⟩

/-- Subtract the squared mass of each individual edge from the local energy.
The remaining quantity is the signed contribution from distinct ordered edges. -/
def localRatioCrossEnergy (W : 𝓢(ℝ,ℂ)) {r : ℕ} (N M : ℕ) (X c L T : ℝ) :=
  T*localRatioEnergy (r:=r) W N M X c L T -
    T*(∑ i : Fin r, ∑ j : Fin r, ∑ p, ∑ q, ∫ x : ℝ,
      ‖edgeEntry N M X (gridPoint c L i) (gridPoint c L j) p q *
        W ((x-ratioFrequency p.val q.val)/(1/T))‖^2)

theorem local_ratio_cross_suffices {c K : ℝ} (hc : 1<c) (hK : 0<K) :
    ∃ (b : ℝ) (W : 𝓢(ℝ,ℂ)) (D : ℝ), 0<b ∧ (∀ x, 1≤|x| → W x=0) ∧
      (∀ x, ‖W x‖≤1) ∧ 1≤D ∧
      ((∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → Real.exp 10 < (N:ℝ) →
        frozenLocalGRH N →
        let L := Real.log N
        let k := max 1 ⌊L^2⌋₊
        let r := 2*k
        let T := K*L
        let X := Real.exp (D*L)
        trueCentralMass N ≤ (∫ u : ℝ, mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*(k:ℝ)) →
        localRatioCrossEnergy (r:=r) W N ⌊X⌋₊ X c L T ≤ b^2*modelGain c^2/8192*(r:ℝ)*L^4) → Goal) := by
  obtain ⟨b,W,D,hb,hw,hw',hD,hfull⟩ := local_ratio_energy_suffices hc hK
  refine ⟨b,W,D,hb,hw,hw',hD,?_⟩
  intro hcross
  apply hfull
  let δ := b^2*modelGain c^2/8192
  have hc0 := zero_lt_one.trans hc
  have hδ : 0<δ := div_pos (mul_pos (sq_pos_of_pos hb) (sq_pos_of_pos (modelGain_pos hc0))) (by norm_num)
  filter_upwards [hcross,eventually_local_ratio_diagonal_le hD hc0 hδ W,
    eventually_twice_frozen_rank_le,eventually_ge_atTop (2:ℕ)] with N h hd hr hn
  intro inst he hlarge hg L k r T X hm
  have hL : 0<L := Real.log_pos (by exact_mod_cast hn)
  have h₁ := h inst he hlarge hg hm
  change localRatioCrossEnergy (r:=r) W N ⌊X⌋₊ X c L T ≤ δ*(r:ℝ)*L^4 at h₁
  have h₂ := hd inst he r hr ratioFrequency T (mul_pos hK hL)
  unfold localRatioCrossEnergy at h₁
  change T*(∑ i : Fin r, ∑ j : Fin r, ∑ p, ∑ q, ∫ x : ℝ,
    ‖edgeEntry N ⌊X⌋₊ X (gridPoint c L i) (gridPoint c L j) p q *
      W ((x-ratioFrequency p.val q.val)/(1/T))‖^2) ≤ δ*(r:ℝ)*L^4 at h₂
  dsimp only [δ] at h₁ h₂
  linarith only [h₁,h₂]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.local_ratio_overlap
#print axioms LiLiuRemoteSelberg.local_ratio_energy_suffices_for_window
#print axioms LiLiuRemoteSelberg.local_ratio_energy_suffices
#print axioms LiLiuRemoteSelberg.local_ratio_cross_suffices
