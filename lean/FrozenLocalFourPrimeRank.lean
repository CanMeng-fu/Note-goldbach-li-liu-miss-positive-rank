import FrozenLocalRatioRank
import RemoteGlobalEdgeOverlap
import RemoteWindowEdgeIdentity
import RemoteWindowMoment

noncomputable section
open Finset Filter MeasureTheory ConditionalGoldbach LiLiuFrozenReduction LiLiuPositiveRank
open scoped Topology FourierTransform SchwartzMap

namespace LiLiuRemoteSelberg

def localPrimeWindow (W : 𝓢(ℝ,ℂ)) (N M : ℕ) (X c L T : ℝ) (i j : ℕ) (x : ℝ) :=
  edgeWindow W (edgeEntry N M X (gridPoint c L i) (gridPoint c L j))
    (fun p q => ratioFrequency p.val q.val) T x

/-- Signed energy of two windowed edges with four distinct large primes. -/
def localFourPrimeEnergy (W : 𝓢(ℝ,ℂ)) {r : ℕ} (N M : ℕ) (X c L T : ℝ) :=
  ∑ i : Fin r, ∑ j : Fin r, T * ∫ x : ℝ, edgeDisjoint (localPrimeWindow W N M X c L T i j x)

theorem local_prime_energy_split (W : 𝓢(ℝ,ℂ)) {r : ℕ} (N M : ℕ) (X c L : ℝ) {T : ℝ} (hT : 0<T) :
    T*localRatioEnergy (r:=r) W N M X c L T = localFourPrimeEnergy (r:=r) W N M X c L T +
      ∑ i : Fin r, ∑ j : Fin r, T * ∫ x : ℝ, edgeOverlap (localPrimeWindow W N M X c L T i j x) := by
  unfold localRatioEnergy localFourPrimeEnergy
  simp only [mul_sum,←sum_add_distrib,←mul_add]
  apply sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg (T * ·) ?_
  simp only [Fintype.sum_prod_type]
  exact edge_window_energy_split W (edgeEntry N M X (gridPoint c L i) (gridPoint c L j))
    (fun p q => ratioFrequency p.val q.val) hT (fun _ => by simp [edgeEntry])

/-- The signed overlap for one entry is negligible uniformly over its two base heights. -/
theorem eventually_window_overlap_at_heights {D c A K ε : ℝ} (hD : 1≤D) (hc : 0<c) (hA : 0≤A)
    (hK : 0<K) (hε : 0<ε) (W : 𝓢(ℝ,ℂ)) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → GRH N →
      let L := Real.log N
      let X := Real.exp (D*L)
      let T := K*L
      ∀ t v : ℝ, |t| ≤ A*L → |v| ≤ A*L →
        |T * ∫ x : ℝ, edgeOverlap (edgeWindow W
          (edgeEntry N ⌊X⌋₊ X (line (c/L) t) (line (c/L) v))
          (fun p q => ratioFrequency p.val q.val) T x)| ≤ ε*L^2 := by
  let B := 2+A+K
  let m := ∫ y : ℝ, ‖𝓕 W y‖^2*(1+|y|)^2
  have hm : 0 ≤ m := fourier_window_moment_nonneg W
  have hB : 0<B := by dsimp [B]; positivity
  let η := ε/(2*B^2*(1+m))
  have hη : 0<η := by dsimp [η]; positivity
  have hcoef : η*B^2*m ≤ ε/2 := by
    have h : η*B^2*(1+m)=ε/2 := by
      dsimp [η]; field_simp [hB.ne', (by positivity : (1+m:ℝ)≠0)]
    rw [←h]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_global_edge_overlap hD hc hη,hl.eventually_ge_atTop 1,
    eventually_ge_atTop (2:ℕ)] with N hov hL1 hn
  intro inst he hg L X T t v ht hv
  change 1≤L at hL1
  have hL : 0<L := zero_lt_one.trans_le hL1
  have hT : 0<T := mul_pos hK hL
  let M := ⌊X⌋₊
  let f := fun p q : ↥(largePrimeVertices N M) => ratioFrequency p.val q.val
  let a := edgeEntry N M X (line (c/L) t) (line (c/L) v)
  change |T * ∫ x : ℝ, edgeOverlap (edgeWindow W a f T x)| ≤ _
  rw [edge_window_overlap_plancherel W a f hT]
  have hphase (y : ℝ) : edgePhase a f T y =
      edgeEntry N M X (line (c/L) (t+T*y)) (line (c/L) (v+T*y)) := by
    funext p q
    have line_add (k d : ℝ) : line (c/L) (k+d)=line (c/L) k+(d:ℂ)*Complex.I := by
      simp [line]; ring
    rw [line_add,line_add v,edgeEntry_height_shift]
    simp [edgePhase,a,f,ratio_phase]
  have hp (y : ℝ) : |edgeOverlap (edgePhase a f T y)| ≤ η*(B*L*(1+|y|))^2 := by
    rw [hphase]
    exact hov inst he hg _ _ _ (shifted_height_log_bound (by omega) hA hK hL1 ht y)
      (shifted_height_log_bound (by omega) hA hK hL1 hv y)
  let C := η*B^2*L^2
  have hmaj := (fourier_window_moment_integrable W).const_mul C
  have hnorm : ∀ᵐ y : ℝ, ‖‖𝓕 W y‖^2 * edgeOverlap (edgePhase a f T y)‖ ≤
      C*(‖𝓕 W y‖^2*(1+|y|)^2) := Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _)]
    apply (mul_le_mul_of_nonneg_left (hp y) (sq_nonneg _)).trans_eq
    dsimp [C]
    ring
  have h := norm_integral_le_of_norm_le hmaj hnorm
  rw [Real.norm_eq_abs,integral_const_mul] at h
  apply h.trans
  change C*m ≤ ε*L^2
  dsimp only [C]
  linarith only [mul_le_mul_of_nonneg_right hcoef (sq_nonneg L),mul_nonneg hε.le (sq_nonneg L)]


/-- Over logarithmic ratio windows, all repeated-endpoint contributions have
negligible signed integral, even when absolute values are taken per grid entry. -/
theorem eventually_local_window_overlap {D c K ε : ℝ} (hD : 1≤D) (hc : 0<c) (hK : 0<K) (hε : 0<ε)
    (W : 𝓢(ℝ,ℂ)) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → GRH N →
      let L := Real.log N
      let X := Real.exp (D*L)
      let T := K*L
      ∀ r : ℕ, (r:ℝ) ≤ 2*L^2 →
        (∑ i : Fin r, ∑ j : Fin r,
          |T * ∫ x : ℝ, edgeOverlap (localPrimeWindow W N ⌊X⌋₊ X c L T i j x)|) ≤ ε*(r:ℝ)*L^4 := by
  have hA : 0≤4*Real.pi*c := by positivity
  filter_upwards [eventually_window_overlap_at_heights hD hc hA hK (show 0<ε/2 by positivity) W,
    eventually_ge_atTop (2:ℕ)] with N hov hn
  intro inst he hg L X T r hr
  have hL : 0<L := Real.log_pos (by exact_mod_cast hn)
  have hentry (i j : Fin r) :
      |T * ∫ x : ℝ, edgeOverlap (localPrimeWindow W N ⌊X⌋₊ X c L T i j x)| ≤ ε/2*L^2 :=
    hov inst he hg _ _ (gridHeight_le hc hL hr i) (gridHeight_le hc hL hr j)
  calc
    _ ≤ ∑ _i : Fin r, ∑ _j : Fin r, ε/2*L^2 := sum_le_sum fun i _ => sum_le_sum fun j _ => hentry i j
    _ = (r:ℝ)^2*(ε/2*L^2) := by simp; ring
    _ ≤ ε*(r:ℝ)*L^4 := by
      linarith only [mul_le_mul_of_nonneg_right hr (show 0≤(r:ℝ)*(ε/2)*L^2 by positivity)]

theorem local_four_prime_suffices {c K : ℝ} (hc : 1<c) (hK : 0<K) :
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
        localFourPrimeEnergy (r:=r) W N ⌊X⌋₊ X c L T ≤ b^2*modelGain c^2/8192*(r:ℝ)*L^4) → Goal) := by
  obtain ⟨b,W,D,hb,hw,hw',hD,hfull⟩ := local_ratio_energy_suffices hc hK
  refine ⟨b,W,D,hb,hw,hw',hD,?_⟩
  intro hfour
  apply hfull
  let δ := b^2*modelGain c^2/8192
  have hc0 := zero_lt_one.trans hc
  have hδ : 0<δ := div_pos (mul_pos (sq_pos_of_pos hb) (sq_pos_of_pos (modelGain_pos hc0))) (by norm_num)
  filter_upwards [hfour,eventually_local_window_overlap hD hc0 hK hδ W,
    eventually_twice_frozen_rank_le,eventually_ge_atTop (2:ℕ)] with N hf hov hr hn
  intro inst he hlarge hg L k r T X hm
  have hT : 0<T := mul_pos hK (Real.log_pos (by exact_mod_cast hn))
  have h₁ := hf inst he hlarge hg hm
  change localFourPrimeEnergy (r:=r) W N ⌊X⌋₊ X c L T ≤ δ*(r:ℝ)*L^4 at h₁
  have h₂ := hov inst he hg r hr
  rw [local_prime_energy_split W N ⌊X⌋₊ X c L hT]
  have h₃ : (∑ i : Fin r, ∑ j : Fin r, T*∫ x, edgeOverlap (localPrimeWindow W N ⌊X⌋₊ X c L T i j x)) ≤
      δ*(r:ℝ)*L^4 := (sum_le_sum fun i _ => sum_le_sum fun j _ => le_abs_self _).trans h₂
  dsimp only [δ] at h₁ h₃
  linarith only [h₁,h₃]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.local_prime_energy_split
#print axioms LiLiuRemoteSelberg.eventually_window_overlap_at_heights
#print axioms LiLiuRemoteSelberg.eventually_local_window_overlap
#print axioms LiLiuRemoteSelberg.local_four_prime_suffices
