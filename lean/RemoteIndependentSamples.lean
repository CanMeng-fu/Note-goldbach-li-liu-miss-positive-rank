import CentralOddSamples

namespace LiLiuRemotePrimeSamples

/-- Evaluations at these primes are a full set of real coordinates; each
selected unit residue is distinct from every selected opposite residue. -/
structure IndependentOddPrimeSamples {N m : ℕ} (J : (Fin m → ℝ) →ₗ[ℝ] (ZMod N → ℝ))
    (R : ℕ) (p : Fin m → ℕ) : Prop where
  prime_facts : ∀ i, R < p i ∧ (p i).Prime ∧ (p i).Coprime N
  injective_prime : Function.Injective p
  injective_residue : Function.Injective (fun i => (p i : ZMod N))
  ne_neg : ∀ i j, (p i : ZMod N) ≠ -(p j : ZMod N)
  independent : LinearIndependent ℝ (fun i => (LinearMap.proj (p i : ZMod N)).comp J)
  bijective : Function.Bijective (fun x : Fin m → ℝ => fun i => J x (p i : ZMod N))

theorem exists_independent_odd_prime_samples {N m : ℕ} [NeZero N]
    (J : (Fin m → ℝ) →ₗ[ℝ] (ZMod N → ℝ)) (hJ : Function.Injective J)
    (hsupp : ∀ x a, ¬IsUnit a → J x a = 0) (hodd : ∀ x a, J x (-a) = -J x a)
    (R : ℕ) : ∃ p : Fin m → ℕ, IndependentOddPrimeSamples J R p := by
  classical
  obtain ⟨l, p, hle, hp, pfacts, hcoord⟩ := exists_injective_prime_samples J hJ hsupp R
  let D : (Fin m → ℝ) →ₗ[ℝ] (Fin l → ℝ) :=
    LinearMap.pi fun i => (LinearMap.proj (p i : ZMod N)).comp J
  have hm : m ≤ l := by simpa using LinearMap.finrank_le_finrank_of_injective (f := D) hcoord
  have heq := le_antisymm hle hm
  subst l
  have honto := LinearMap.surjective_of_injective (f := D) hcoord
  have hone (i : Fin m) : ∃ x : Fin m → ℝ,
      ∀ j, J x (p j : ZMod N) = (if j = i then 1 else 0) := by
    obtain ⟨x, hx⟩ := honto (fun j => if j = i then 1 else 0)
    exact ⟨x, fun j => congrFun hx j⟩
  refine ⟨p, ⟨pfacts, hp, ?_, ?_, ?_, hcoord, honto⟩⟩
  · intro i j hij
    change (p i : ZMod N) = (p j : ZMod N) at hij
    by_contra hn
    obtain ⟨x, hx⟩ := hone i
    have ha := hx i
    have hb := hx j
    rw [← hij] at hb
    have hji : j ≠ i := fun h => hn h.symm
    simp [hji] at ha hb
    linarith
  · intro i j hij
    obtain ⟨x, hx⟩ := hone i
    have hh : J x (p i : ZMod N) = -J x (p j : ZMod N) := hij ▸ hodd x (p j : ZMod N)
    rw [hx i, hx j] at hh
    by_cases he : j = i <;> norm_num [he] at hh
  · apply Fintype.linearIndependent_iff.mpr
    intro c hc i
    obtain ⟨x, hx⟩ := hone i
    have hz := LinearMap.congr_fun hc x
    simpa [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, hx] using hz

end LiLiuRemotePrimeSamples

namespace LiLiuCentralOddSamples

theorem oddSampleMap_neg (N r : ℕ) (x : Fin (2*r) → ℝ) (a : ZMod N) :
    oddSampleMap N r x (-a) = -oddSampleMap N r x a := by
  simp [oddSampleMap_apply]

theorem exists_independent_remote_samples {N r : ℕ} [NeZero N]
    (hJ : Function.Injective (oddSampleMap N r)) (R : ℕ) :
    ∃ p : Fin (2*r) → ℕ, LiLiuRemotePrimeSamples.IndependentOddPrimeSamples
      (oddSampleMap N r) R p :=
  LiLiuRemotePrimeSamples.exists_independent_odd_prime_samples _ hJ
    (fun x a => oddSampleMap_vanishes x a) (oddSampleMap_neg N r) R

end LiLiuCentralOddSamples

#print axioms LiLiuCentralOddSamples.exists_independent_remote_samples
