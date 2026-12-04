import RemoteFactorRectangles
import RemoteSeparableMask
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality

noncomputable section
open Finset ArithmeticFunction ConditionalGoldbach
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)

namespace LiLiuRemoteSelberg

theorem odd_sign_alignment {N : ℕ} (χ : DirichletCharacter ℂ N) (hχ : χ (-1) = -1) (p n : ℕ) :
    residueSign N p n*χ n=χ p*(‖residueSign N p n‖:ℂ) := by
  by_cases hcop : (p*n).Coprime N
  swap
  · simp [residueSign,hcop]
  by_cases hplus : (p:ZMod N)=n
  · by_cases hminus : (p:ZMod N)= -(n:ZMod N)
    · simp only [residueSign,ite_eq_left hcop,ite_eq_left hplus,ite_eq_left hminus]; simp
    · simp only [residueSign,ite_eq_left hcop,ite_eq_left hplus,ite_eq_right hminus]; simp [hplus]
  · by_cases hminus : (p:ZMod N)= -(n:ZMod N)
    · have hv : χ p = -χ n := by
        rw [hminus,show -(n:ZMod N)=(-1)*(n:ZMod N) by ring,map_mul,hχ,neg_one_mul]
      simp only [residueSign,ite_eq_left hcop,ite_eq_right hplus,ite_eq_left hminus]; simp [hv]
    · simp [residueSign,hcop,hplus,hminus]

private def mobiusOrientation (R i : ℕ) : ℝ := if truncatedMobius R i<0 then -1 else 1

private theorem orient_pair (R U V i j : ℕ) :
    boundedPair R U V i j*mobiusOrientation R i=|boundedPair R U V i j| := by
  unfold boundedPair mobiusOrientation
  by_cases h : R < i ∧ i ≤ U ∧ V < j
  · by_cases hh : truncatedMobius R i<0
    · simp only [ite_eq_left h,ite_eq_left hh,abs_mul,abs_of_neg hh,abs_of_nonneg vonMangoldt_nonneg]; ring
    · simp only [ite_eq_left h,ite_eq_right hh,abs_mul,abs_of_nonneg (le_of_not_gt hh),abs_of_nonneg vonMangoldt_nonneg,mul_one]
  · simp [h]

/-- For a single residue row, unrestricted bounded multipliers on the two
factors can align every congruence sign. Its best uniform rectangular bound
therefore equals its unsigned mass, including on a sharp product window. -/
theorem factor_separable_bound_iff {N p : ℕ} [NeZero N] (hN : 4≤N) (hp : p.Coprime N)
    (R U V : ℕ) (I J : Finset ℕ) (weight : ℕ→ℕ→ℝ) (hw : ∀ i∈I,∀ j∈J,0≤weight i j) (C : ℝ) :
    let T (i j : ℕ) := (weight i j:ℂ)*residueSign N p (i*j)*(boundedPair R U V i j:ℂ)
    SeparableBound I J T C ↔ (∑ i∈I,∑ j∈J,‖T i j‖)≤C := by
  intro T
  constructor
  · intro hc
    have hne : (-1:ZMod N)≠1 := fun h => by have := ZMod.neg_one_eq_one_iff.mp h; omega
    obtain ⟨χ,hno⟩ := DirichletCharacter.exists_apply_ne_one_of_hasEnoughRootsOfUnity ℂ hne
    have hχ : χ (-1) = -1 := χ.even_or_odd.resolve_left hno
    let a (i : ℕ) := (mobiusOrientation R i:ℂ)*χ i
    let b (j : ℕ) := χ j
    have ha (i : ℕ) : ‖a i‖≤1 := by
      dsimp [a,mobiusOrientation]; split_ifs <;> simpa using χ.norm_le_one (i:ZMod N)
    have H := hc a b (fun i _ => ha i) (fun j _ => χ.norm_le_one _)
    have halign (i : ℕ) (hi : i∈I) (j : ℕ) (hj : j∈J) :
        T i j*a i*b j=χ p*(‖T i j‖:ℂ) := by
      have hsgn := odd_sign_alignment χ hχ p (i*j)
      rw [Nat.cast_mul,map_mul] at hsgn
      have hweight := congrArg Complex.ofReal (orient_pair R U V i j)
      push_cast at hweight
      dsimp only [T,a,b]
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (hw i hi j hj)]
      push_cast
      calc
        _ = (weight i j:ℂ)*(residueSign N p (i*j)*(χ i*χ j))*((boundedPair R U V i j:ℂ)*(mobiusOrientation R i:ℂ)) := by ring
        _ = _ := by rw [hsgn,hweight]; ring
    have he : (∑ i∈I,∑ j∈J,T i j*a i*b j)=χ p*((∑ i∈I,∑ j∈J,‖T i j‖:ℝ):ℂ) := by
      simp only [Complex.ofReal_sum,mul_sum]; exact sum_congr rfl fun i hi => sum_congr rfl (halign i hi)
    have hunit := (ZMod.isUnit_iff_coprime p N).mpr hp
    have hnorm : ‖χ p‖=1 := by simpa using χ.unit_norm_eq_one hunit.unit
    rw [he,norm_mul,hnorm,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at H
    exact H
  · intro h a b ha hb
    apply (norm_sum_le ..).trans ((sum_le_sum (fun i _ => norm_sum_le ..)).trans ((sum_le_sum ?_).trans h))
    intro i hi
    apply sum_le_sum fun j hj => ?_
    rw [norm_mul,norm_mul]
    exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hb j hj)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (ha i hi))

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.odd_sign_alignment
#print axioms LiLiuRemoteSelberg.factor_separable_bound_iff
