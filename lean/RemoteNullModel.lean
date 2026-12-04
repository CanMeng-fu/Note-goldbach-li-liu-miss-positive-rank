import FuDilatedDiscrepancy
import Mathlib.Topology.Compactness.Compact

namespace LiLiuRemoteNull

open Set ConditionalGoldbach GoldbachSpectral435.FiniteDiscrepancy

/-- Points of the same test support never differ by, or sum to, a shift
used in the continuous model. -/
def AvoidsShifts (U : Set ℝ) (d : ℕ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, ∀ j ∈ Finset.range (2*d),
    y-x ≠ ((j+1:ℕ):ℝ)/d ∧ x+y ≠ ((j+1:ℕ):ℝ)/d

theorem open_of_avoids {C : Set ℝ} {d : ℕ} (hc : IsCompact C) (h : AvoidsShifts C d) :
    ∃ U : Set ℝ, IsOpen U ∧ C ⊆ U ∧ AvoidsShifts U d := by
  let V (j : ℕ) := {p : ℝ × ℝ | p.2-p.1 ≠ ((j+1:ℕ):ℝ)/d ∧ p.1+p.2 ≠ ((j+1:ℕ):ℝ)/d}
  have ho (j : ℕ) : IsOpen (V j) :=
    (isOpen_ne_fun (continuous_snd.sub continuous_fst) continuous_const).inter
      (isOpen_ne_fun (continuous_fst.add continuous_snd) continuous_const)
  let W := ⋂ j ∈ Finset.range (2*d), V j
  have hw : IsOpen W := isOpen_biInter_finset (fun j _ => ho j)
  have sub : C ×ˢ C ⊆ W := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    exact mem_iInter₂.mpr (h x hx y hy)
  obtain ⟨A,B,oa,ob,ca,cb,ab⟩ := generalized_tube_lemma hc hc hw sub
  refine ⟨A ∩ B, oa.inter ob, subset_inter ca cb, ?_⟩
  intro x hx y hy j hj
  have xy : (x,y) ∈ W := ab ⟨hx.1,hy.2⟩
  exact mem_iInter₂.mp xy j hj

theorem continuousModel_zero_of_avoids {U : Set ℝ} {d : ℕ} (hu : AvoidsShifts U d)
    (N : ℕ) (f : ℝ → ℝ) (hf : Function.support f ⊆ U) : continuousModel N d f = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  let s : ℝ := ((j+1:ℕ):ℝ)/d
  have add (x : ℝ) : f x * f (x+s) = 0 := by
    by_contra nz
    obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp nz
    exact (hu x (hf hx) (x+s) (hf hy) j hj).1 (by dsimp [s]; ring)
  have sub (x : ℝ) : f x * f (s-x) = 0 := by
    by_contra nz
    obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp nz
    exact (hu x (hf hx) (s-x) (hf hy) j hj).2 (by dsimp [s]; ring)
  have conv : signedConvolution f s = 0 := by
    simp only [signedConvolution, differenceConvolution, sumConvolution, add, sub,
      MeasureTheory.integral_zero, mul_zero, sub_self]
  simp [s] at conv
  simp [conv]

theorem grid_avoids {m d N : ℕ} (hd : 0 < d) (hn : 0 < N) (p : Fin m → ℕ)
    (inj : Function.Injective (fun i => (p i : ZMod N)))
    (opp : ∀ i j, (p i : ZMod N) ≠ -(p j : ZMod N)) :
    AvoidsShifts (Set.range fun i => (p i : ℝ)/(d*N:ℕ)) d := by
  rintro _ ⟨i,rfl⟩ _ ⟨l,rfl⟩ j _
  have dn : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have nn : (N : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  constructor
  · intro eq
    push_cast at eq
    field_simp [dn,nn] at eq
    have e : p l = p i + (j+1)*N := by
      exact_mod_cast (show (p l : ℝ) = p i + (j+1)*N by linarith)
    have modEq : (p l : ZMod N) = (p i : ZMod N) := by
      simpa using congrArg (fun n : ℕ => (n : ZMod N)) e
    have same := inj modEq
    subst l
    have pos : 0 < (j+1)*N := Nat.mul_pos (Nat.succ_pos _) hn
    omega
  · intro eq
    push_cast at eq
    field_simp [dn,nn] at eq
    have e : p i + p l = (j+1)*N := by
      exact_mod_cast (show (p i : ℝ) + p l = (j+1)*N by linarith)
    apply opp i l
    apply eq_neg_of_add_eq_zero_left
    simpa using congrArg (fun n : ℕ => (n : ZMod N)) e

end LiLiuRemoteNull

#print axioms LiLiuRemoteNull.grid_avoids
#print axioms LiLiuRemoteNull.open_of_avoids
#print axioms LiLiuRemoteNull.continuousModel_zero_of_avoids
