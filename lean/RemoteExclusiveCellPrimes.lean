import RemoteConductorCellPrimes
import RemoteCellResidueOverlap

noncomputable section
open Finset Filter

namespace LiLiuRemoteSelberg

def competingCellResidues (N j k : ℕ) : Finset ℕ :=
  (if j=k then ∅ else cellPlus N j ∩ cellPlus N k) ∪ (cellPlus N j ∩ cellMinus N k)

def exclusiveCellResidues (N : ℕ) (I : Finset ℕ) (j : ℕ) : Finset ℕ :=
  cellPlus N j \ I.biUnion (competingCellResidues N j)

theorem exclusive_cell_spec {N j a : ℕ} {I : Finset ℕ} (ha : a∈exclusiveCellResidues N I j) :
    a∈cellPlus N j ∧ (∀ k∈I,a∉cellMinus N k) ∧ ∀ k∈I, j≠k → a∉cellPlus N k := by
  obtain ⟨hp,hnot⟩ := mem_sdiff.mp ha
  refine ⟨hp,?_,?_⟩
  · intro k hk hm
    exact hnot (mem_biUnion.mpr ⟨k,hk,mem_union_right _ (mem_inter.mpr ⟨hp,hm⟩)⟩)
  · intro k hk hne hpos
    exact hnot (mem_biUnion.mpr ⟨k,hk,mem_union_left _ (by simp only [ite_eq_right hne]; exact mem_inter.mpr ⟨hp,hpos⟩)⟩)

/-- Count the primes lost to either sign in all the other selected cells,
including reflection inside the original cell. -/
theorem eventually_exclusive_cell_loss {η : ℝ} (hη : 0<η) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ I : Finset ℕ, (∀ j∈I, 4*j≤N) → ∀ j∈I,
      let L := Real.log N
      ((cellPlus N j).card:ℝ) ≤ ((exclusiveCellResidues N I j).card:ℝ) + (I.card:ℝ)*(8228*N*L^η/L^2) := by
  filter_upwards [eventually_cell_residue_overlap hη,eventually_ge_atTop (4:ℕ)] with N ho hn
  intro he I hjN j hj L
  let B := 4114*(N:ℝ)*L^η/L^2
  have hL : 0<L := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hB : 0≤B := by dsimp only [B]; positivity
  have hN : 0<(N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hrow (k : ℕ) (hk : k∈I) : ((competingCellResidues N j k).card:ℝ) ≤ 2*B := by
    have hd : j+k+1≤N := by have := hjN j hj; have := hjN k hk; omega
    obtain ⟨hp,hm⟩ := ho he j k hd
    have hb : (((if j=k then ∅ else cellPlus N j ∩ cellPlus N k) : Finset ℕ).card:ℝ)≤B := by
      by_cases heq : j=k
      · simpa only [ite_eq_left heq,card_empty,Nat.cast_zero] using hB
      · simpa only [ite_eq_right heq] using hp heq
    have hcard := card_union_le (if j=k then ∅ else cellPlus N j ∩ cellPlus N k) (cellPlus N j ∩ cellMinus N k)
    change ((competingCellResidues N j k).card:ℝ)≤_
    apply (Nat.cast_le.mpr hcard).trans
    rw [Nat.cast_add]
    exact (add_le_add hb hm).trans_eq (by ring)
  let E := I.biUnion (competingCellResidues N j)
  have hcb : (E.card:ℝ) ≤ I.card*(2*B) := by
    have hh : (E.card:ℝ)≤∑ k∈I,((competingCellResidues N j k).card:ℝ) := by exact_mod_cast (card_biUnion_le (s:=I) (t:=competingCellResidues N j))
    simpa only [sum_const,nsmul_eq_mul] using hh.trans (sum_le_sum hrow)
  let U := exclusiveCellResidues N I j
  have hsub : cellPlus N j ⊆ U ∪ E := by
    intro a ha
    by_cases he' : a∈E
    · exact mem_union_right _ he'
    · exact mem_union_left _ (mem_sdiff.mpr ⟨ha,he'⟩)
  have hcard : ((cellPlus N j).card:ℝ)≤(U.card:ℝ)+(E.card:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le U E)
  have herr : (E.card:ℝ)≤(I.card:ℝ)*(8228*N*L^η/L^2) :=
    hcb.trans_eq (by dsimp only [B]; ring)
  exact hcard.trans (add_le_add le_rfl herr)

theorem four_cell_le_of_cube {N j : ℕ} (hn : 4≤N) (hj : 1≤j) (hj₃ : j^3≤N) : 4*j≤N := by
  by_cases h : j=1
  · simpa [h] using hn
  · have hb := Nat.pow_le_pow_left (by omega : 2≤j) 2
    exact (Nat.mul_le_mul_right j (show 4≤j^2 from hb)).trans ((by ring : j^2*j=j^3).le.trans hj₃)

/-- Each selected cell has many residues which are exclusive to it, simultaneously
across an arbitrary sparse family of cells. The estimate includes both signs. -/
theorem eventually_exclusive_cell_supply {η : ℝ} (hη : 0<η) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ I : Finset ℕ, (∀ j∈I, 1≤j ∧ j^3≤N) →
      65824*(I.card:ℝ)*(Real.log N)^η≤Real.log N → ∀ j∈I,
        (N:ℝ)/(8*Real.log N) ≤ (exclusiveCellResidues N I j).card := by
  filter_upwards [eventually_single_cell_supply,eventually_exclusive_cell_loss hη,eventually_ge_atTop (4:ℕ)] with N hs ho hn
  intro he I hI hsize j hj
  let L := Real.log N
  let U := exclusiveCellResidues N I j
  have hL : 0<L := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hN : 0<(N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard := ho he I (fun k hk => four_cell_le_of_cube hn (hI k hk).1 (hI k hk).2) j hj
  change ((cellPlus N j).card:ℝ) ≤ (U.card:ℝ) + (I.card:ℝ)*(8228*N*L^η/L^2) at hcard
  have hcost : (I.card:ℝ)*(8228*N*L^η/L^2)≤(N:ℝ)/(8*L) := by
    change 65824*(I.card:ℝ)*L^η≤L at hsize
    field_simp
    linarith only [hsize]
  have hprime := hs j (hI j hj).1 (hI j hj).2
  rw [←cell_plus_card] at hprime
  change (N:ℝ) ≤ 4*L*((cellPlus N j).card:ℝ) at hprime
  have hlow : (N:ℝ)/(4*L)≤(cellPlus N j).card := (div_le_iff₀ (by positivity)).mpr (by linarith only [hprime])
  change (N:ℝ)/(8*L) ≤ (U.card:ℝ)
  linarith only [hcard,hlow,hcost,show (N:ℝ)/(4*L)=2*((N:ℝ)/(8*L)) by ring]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.exclusive_cell_spec
#print axioms LiLiuRemoteSelberg.eventually_exclusive_cell_loss
#print axioms LiLiuRemoteSelberg.eventually_exclusive_cell_supply
