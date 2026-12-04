import RemoteFourPrimePositiveMass
import RemoteFourPrimeScale
import RemoteHeightRealMoment

noncomputable section
open Finset ConditionalGoldbach MeasureTheory Filter
open scoped Topology ComplexConjugate

namespace LiLiuRemoteSelberg

private abbrev Edge := ℕ×ℕ

private def disjointEnds (x y : Edge) : Prop :=
  x.1≠x.2 ∧ y.1≠y.2 ∧ ¬(x.1=y.1 ∨ x.1=y.2 ∨ x.2=y.1 ∨ x.2=y.2)

private instance (x y : Edge) : Decidable (disjointEnds x y) := inferInstanceAs (Decidable (_ ∧ _))

def fourPrimeTuples (V : Finset ℕ) : Finset (Edge×Edge) :=
  ((V×ˢV)×ˢ(V×ˢV)).filter (fun xy => disjointEnds xy.1 xy.2)

private def coeff (N : ℕ) (X a : ℝ) (xy : Edge×Edge) :=
  ratioEntryCoeff N X (a:ℂ) (a:ℂ) xy.1 * conj (ratioEntryCoeff N X (a:ℂ) (a:ℂ) xy.2)

private def frequency (xy : Edge×Edge) :=
  (Real.log xy.1.2-Real.log xy.1.1)-(Real.log xy.2.2-Real.log xy.2.1)

def fourPrimeWeight (N : ℕ) (X a T : ℝ) (xy : Edge×Edge) : ℝ :=
  (coeff N X a xy).re * ‖heightWindow T (frequency xy)‖^2

def fourPrimePart (N M : ℕ) (X a T : ℝ) (negative : Bool) :=
  ∑ xy ∈ fourPrimeTuples (largePrimeVertices N M),
    max (if negative then -fourPrimeWeight N X a T xy else fourPrimeWeight N X a T xy) 0

private theorem phase_product (x y t : ℝ) :
    heightPhase x t*conj (heightPhase y t) = heightPhase (x-y) t := by
  simp only [heightPhase,←Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,
    ←Complex.exp_add,Complex.ofReal_sub]
  congr 1
  ring

private theorem edge_sum_on_vertices (V : Finset ℕ) (f : ℕ→ℕ→ℕ→ℕ→ℝ) :
    (∑ p : ↥V,∑ q : ↥V,∑ u : ↥V,∑ v : ↥V,f p q u v) =
      ∑ p ∈ V,∑ q ∈ V,∑ u ∈ V,∑ v ∈ V,f p q u v := by
  rw [←sum_coe_sort V (fun p => ∑ q ∈ V,∑ u ∈ V,∑ v ∈ V,f p q u v)]
  apply sum_congr rfl fun p _ => ?_
  rw [←sum_coe_sort V (fun q => ∑ u ∈ V,∑ v ∈ V,f p q u v)]
  apply sum_congr rfl fun q _ => ?_
  rw [←sum_coe_sort V (fun u => ∑ v ∈ V,f p q u v)]
  exact sum_congr rfl fun u _ => sum_coe_sort V (f p q u)

private theorem edge_disjoint_frequencies (N M : ℕ) (X a t : ℝ) :
    edgeDisjoint (edgeEntry N M X (line a t) (line a t)) =
      ∑ xy ∈ fourPrimeTuples (largePrimeVertices N M),
        (coeff N X a xy*heightPhase (frequency xy) t).re := by
  classical
  let V := largePrimeVertices N M
  let F (p q u v : ℕ) := if disjointEnds (p,q) (u,v) then
    (coeff N X a ((p,q),(u,v))*heightPhase (frequency ((p,q),(u,v))) t).re else 0
  have hr : (∑ xy ∈ fourPrimeTuples V,(coeff N X a xy*heightPhase (frequency xy) t).re) =
      ∑ p ∈ V,∑ q ∈ V,∑ u ∈ V,∑ v ∈ V,F p q u v := by
    simp only [fourPrimeTuples,sum_filter,sum_product,F]
  rw [hr,←edge_sum_on_vertices]
  unfold edgeDisjoint
  apply sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  dsimp only [F,disjointEnds]
  simp only [ne_eq,Subtype.val_inj]
  by_cases h : p≠q ∧ u≠v ∧ ¬(p=u ∨ p=v ∨ q=u ∨ q=v)
  · simp only [ite_eq_left h]
    unfold line
    rw [edgeEntry_height_shift,edgeEntry_height_shift,edgeEntry,ite_eq_left h.1,edgeEntry,ite_eq_left h.2.1]
    simp only [coeff,frequency,map_mul,←phase_product]
    congr 1
    ring
  · simp only [ite_eq_right h]

theorem four_prime_parts_identity (N M : ℕ) (X a : ℝ) {T : ℝ} (hT : 0<T) :
    (∫ u in (0:ℝ)..T,∫ v in (0:ℝ)..T,
      edgeDisjoint (edgeEntry N M X (line a (u-v)) (line a (u-v)))) =
      T^2*(fourPrimePart N M X a T false-fourPrimePart N M X a T true) := by
  simp_rw [edge_disjoint_frequencies]
  rw [real_window_sum _ _ _ hT]
  apply congrArg (T^2*·)
  simp only [fourPrimePart,Bool.false_eq_true,ite_false,ite_true,←sum_sub_distrib]
  apply sum_congr rfl fun x _ => ?_
  change fourPrimeWeight N X a T x = _
  by_cases h : 0≤fourPrimeWeight N X a T x
  · simp only [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
  · simp only [max_eq_right (le_of_not_ge h),max_eq_left (neg_nonneg.mpr (le_of_not_ge h)),zero_sub,neg_neg]

private theorem block_le_positive_part {N M : ℕ} {X a T : ℝ} {S R : Finset ℕ}
    (hs : S ⊆ largePrimeVertices N M) (hr : R ⊆ largePrimeVertices N M) (hd : Disjoint S R) :
    positiveBlockMass N X a T S R ≤ fourPrimePart N M X a T false := by
  classical
  let E := sameClassEdges S N ×ˢ sameClassEdges R N
  let V := largePrimeVertices N M
  let W := fourPrimeWeight N X a T
  have hsub : E ⊆ fourPrimeTuples V := by
    rintro ⟨⟨p,q⟩,⟨u,v⟩⟩ hx
    obtain ⟨h1,h2⟩ := mem_product.mp hx
    obtain ⟨hpq,hne,_⟩ := mem_filter.mp h1
    obtain ⟨huv,hne',_⟩ := mem_filter.mp h2
    obtain ⟨hp,hq⟩ := mem_product.mp hpq
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    have hsep {i j : ℕ} (hi : i∈S) (hj : j∈R) : i≠j := fun h => disjoint_left.mp hd hi (h ▸ hj)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_product.mpr ⟨hs hp,hs hq⟩,mem_product.mpr ⟨hr hu,hr hv⟩⟩,
      hne,hne',by simp [hsep hp hu,hsep hp hv,hsep hq hu,hsep hq hv]⟩
  have he : positiveBlockMass N X a T S R = ∑ xy ∈ E,W xy := by
    simp only [E,sum_product,W,fourPrimeWeight,coeff,frequency,positiveBlockMass]
  rw [he]
  apply (sum_le_sum fun x _ => le_max_left (W x) 0).trans
  exact sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => le_max_right (W x) 0

/-- Both signs occur on the actual disjoint-prime support. Their discrepancy
is bounded by O(log^4 N), although the positive part already grows as a power
of the conductor at every fixed D>1. -/
theorem eventually_four_prime_parts {D c K : ℝ} (hD : 1<D) (hc : 0<c) (hK : 0<K) :
    ∃ J C : ℝ, 0<J ∧ 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → GRH N →
      let L := Real.log N
      let X := Real.exp (D*L)
      let T := K*L
      let P := fourPrimePart N ⌊X⌋₊ X (c/L) T false
      let Q := fourPrimePart N ⌊X⌋₊ X (c/L) T true
      J*X^2/((N:ℝ)^2*L^8)≤P ∧ |P-Q|≤C*L^4 := by
  obtain ⟨J,hJ,hpos⟩ := eventually_positive_four_prime_mass hD hc hK
  obtain ⟨C,hC,htot⟩ := eventually_four_prime_entry_bound hD.le hc hK.le
  refine ⟨J,C,hJ,hC,?_⟩
  filter_upwards [hpos,htot,eventually_ge_atTop (2:ℕ)] with N hp hb hn
  intro inst he hg L X T P Q
  obtain ⟨S,R,hS,hR,hdis,hp'⟩ := hp
  refine ⟨hp'.trans (block_le_positive_part hS hR hdis),?_⟩
  have hL : 0<L := Real.log_pos (by exact_mod_cast hn)
  have hT := mul_pos hK hL
  let f (t : ℝ) := edgeDisjoint (edgeEntry N ⌊X⌋₊ X (line (c/L) t) (line (c/L) t))
  have hf (t : ℝ) (h : |t|≤T) : |f t|≤C*L^4 := hb inst he hg t t h h
  have h := height_sum_abs_bound (r:=1) (fun _ _ t => f t) hT.le (fun _ _ => hf)
  simp only [Fintype.sum_unique,Nat.cast_one,one_pow,one_mul] at h
  change |∫ u in (0:ℝ)..T,∫ v in (0:ℝ)..T,edgeDisjoint
    (edgeEntry N ⌊X⌋₊ X (line (c/L) (u-v)) (line (c/L) (u-v)))| ≤ C*L^4*T^2 at h
  rw [four_prime_parts_identity N ⌊X⌋₊ X (c/L) hT,abs_mul,abs_of_nonneg (sq_nonneg T),mul_comm (T^2)] at h
  exact (le_of_mul_le_mul_right h (sq_pos_of_pos hT))

/-- Already at grid entry (0,0), each sign separately exceeds any fixed
multiple of the entire r log^4 N budget, when r is of order log² N. -/
theorem eventually_both_parts_exceed_budget {D c K B : ℝ} (hD : 1<D) (hc : 0<c)
    (hK : 0<K) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → GRH N →
      let L := Real.log N
      let X := Real.exp (D*L)
      let T := K*L
      B*L^6 < fourPrimePart N ⌊X⌋₊ X (c/L) T false ∧
      B*L^6 < fourPrimePart N ⌊X⌋₊ X (c/L) T true := by
  obtain ⟨J,C,hJ,hC,hh⟩ := eventually_four_prime_parts hD hc hK
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hh,eventually_power_gap 8 hD zero_lt_one,hl.eventually_ge_atTop 1,
    hl.eventually_ge_atTop ((B+C+1)/J),eventually_ge_atTop (1:ℕ)] with N h hX hL1 hlarge hn
  intro inst he hg L X T
  let P := fourPrimePart N ⌊X⌋₊ X (c/L) T false
  let Q := fourPrimePart N ⌊X⌋₊ X (c/L) T true
  obtain ⟨hp,he'⟩ := h inst he hg
  change J*X^2/((N:ℝ)^2*L^8) ≤ P at hp
  change |P-Q|≤C*L^4 at he'
  change 1≤L at hL1
  change (B+C+1)/J≤L at hlarge
  have hL := zero_lt_one.trans_le hL1
  have hn' := Nat.cast_pos (α:=ℝ).mpr hn
  have hX' : L^8*(N:ℝ)≤X := by simpa only [one_mul] using hX
  have hP8 : J*L^8≤P := by
    apply le_trans _ hp
    apply (le_div_iff₀ (by positivity)).mpr
    have hx := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hX' 2) hJ.le
    linarith only [hx]
  have h6 : L^4≤L^6 := pow_le_pow_right₀ hL1 (by decide)
  have hJ2 : B+C+1 ≤ J*L^2 := by
    have h2 : L≤L^2 := by simpa only [pow_one] using pow_le_pow_right₀ hL1 (by decide : 1≤2)
    linarith only [(div_le_iff₀ hJ).mp hlarge,mul_le_mul_of_nonneg_left h2 hJ.le]
  have hlead := mul_le_mul_of_nonneg_right hJ2 (pow_nonneg hL.le 6)
  have hsmall := mul_le_mul_of_nonneg_left h6 hC.le
  change B*L^6<P ∧ B*L^6<Q
  constructor
  · linarith only [hP8,hlead,show 0<L^6 from pow_pos hL _,show 0≤C*L^6 by positivity]
  · linarith only [hP8,hlead,hsmall,(abs_le.mp he').2,show 0<L^6 from pow_pos hL _]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.four_prime_parts_identity
#print axioms LiLiuRemoteSelberg.eventually_four_prime_parts
#print axioms LiLiuRemoteSelberg.eventually_both_parts_exceed_budget
