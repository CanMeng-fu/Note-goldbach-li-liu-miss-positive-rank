import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

namespace LiLiuRemotePrimeSamples

/-- A real m-dimensional family of residue functions, supported on the units,
is already separated by at most m distinct prime samples above any cutoff. -/
theorem exists_injective_prime_samples {N m : ℕ} [NeZero N]
    (J : (Fin m → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) (hJ : Function.Injective J)
    (hsupp : ∀ x a, ¬ IsUnit a → J x a = 0) (R : ℕ) :
    ∃ (l : ℕ) (p : Fin l → ℕ), l ≤ m ∧ Function.Injective p ∧
      (∀ i, R < p i ∧ (p i).Prime ∧ (p i).Coprime N) ∧
      Function.Injective (fun x : Fin m → ℝ => fun i : Fin l => J x (p i : ZMod N)) := by
  classical
  let evalAt (a : (ZMod N)ˣ) : Module.Dual ℝ (Fin m → ℝ) := (LinearMap.proj (a : ZMod N)).comp J
  let L := Submodule.span ℝ (Set.range evalAt)
  let l := Module.finrank ℝ L
  have hle : l ≤ m := by
    calc
      l ≤ Module.finrank ℝ (Module.Dual ℝ (Fin m → ℝ)) := L.finrank_le
      _ = m := by simp
  obtain ⟨b, hb, hspan, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range evalAt)
  choose a ha using hb
  have hprime (i : Fin l) := Nat.forall_exists_prime_gt_and_eq_mod (a i).isUnit R
  choose p hR hp hclass using hprime
  refine ⟨l, p, hle, ?_, ?_, ?_⟩
  · intro i j hij
    apply hli.injective
    rw [← ha i, ← ha j]
    have h := congrArg (fun n : ℕ => (n : ZMod N)) hij
    change (p i : ZMod N) = (p j : ZMod N) at h
    rw [hclass i, hclass j] at h
    exact congrArg evalAt (Units.ext h)
  · intro i
    refine ⟨hR i, hp i, (ZMod.isUnit_iff_coprime (p i) N).mp ?_⟩
    rw [hclass i]
    exact (a i).isUnit
  · intro x y hxy
    have he (i : Fin l) : b i (x-y) = 0 := by
      rw [← ha i, map_sub, sub_eq_zero]
      change J x (a i : ZMod N) = J y (a i : ZMod N)
      rw [← hclass i]
      exact congrFun hxy i
    have hz : L ≤ LinearMap.ker (Module.Dual.eval ℝ (Fin m → ℝ) (x-y)) := by
      rw [← show Submodule.span ℝ (Set.range b) = L from hspan]
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact he i
    apply hJ
    funext c
    by_cases hc : IsUnit c
    · obtain ⟨u, rfl⟩ := hc
      have h := hz (Submodule.subset_span (Set.mem_range_self u))
      change evalAt u (x-y) = 0 at h
      exact sub_eq_zero.mp ((map_sub (evalAt u) x y).symm.trans h)
    · rw [hsupp x c hc, hsupp y c hc]

end LiLiuRemotePrimeSamples

#print axioms LiLiuRemotePrimeSamples.exists_injective_prime_samples
