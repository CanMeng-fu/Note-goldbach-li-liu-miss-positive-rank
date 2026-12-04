import Mathlib

namespace LiLiuPositiveRank

open Finset

/-- Extend real coefficients along an embedding by zero on the unused coordinates. -/
noncomputable def coefficientZeroFill {m n : ℕ} (e : Fin m ↪ Fin n) :
    (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun x := Function.extend e x 0
  map_add' x y := by
    funext j
    by_cases h : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := h
      simp only [Pi.add_apply, e.injective.extend_apply]
    · simp only [Pi.add_apply, Function.extend_apply' _ _ _ h, Pi.zero_apply, add_zero]
  map_smul' c x := by
    funext j
    by_cases h : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := h
      simp only [Pi.smul_apply, e.injective.extend_apply, RingHom.id_apply]
    · simp only [Pi.smul_apply, Function.extend_apply' _ _ _ h, Pi.zero_apply, smul_zero]

@[simp] theorem coefficientZeroFill_apply_emb {m n : ℕ} (e : Fin m ↪ Fin n)
    (x : Fin m → ℝ) (i : Fin m) : coefficientZeroFill e x (e i) = x i :=
  e.injective.extend_apply x 0 i

theorem coefficientZeroFill_apply_off {m n : ℕ} (e : Fin m ↪ Fin n)
    (x : Fin m → ℝ) {j : Fin n} (hj : j ∉ Set.range e) : coefficientZeroFill e x j = 0 :=
  Function.extend_apply' (f := (e : Fin m → Fin n)) x (0 : Fin n → ℝ) j hj

theorem coefficientZeroFill_weighted_sq {m n : ℕ} (e : Fin m ↪ Fin n)
    (x : Fin m → ℝ) (c : Fin n → ℝ) :
    (∑ j, (coefficientZeroFill e x j)^2 * c j) = ∑ i, (x i)^2 * c (e i) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) (fun j _ hj => ?_),
    Finset.sum_map]
  · simp
  · have h : j ∉ Set.range e := by
      rintro ⟨i, rfl⟩
      exact hj (Finset.mem_map.mpr ⟨i, mem_univ _, rfl⟩)
    simp [coefficientZeroFill_apply_off e x h]

theorem coefficientZeroFill_sq {m n : ℕ} (e : Fin m ↪ Fin n) (x : Fin m → ℝ) :
    (∑ j, (coefficientZeroFill e x j)^2) = ∑ i, (x i)^2 := by
  simpa using coefficientZeroFill_weighted_sq e x (fun _ => 1)

/-- If the total is small, at least m coefficients meet the prescribed cap. -/
theorem exists_embedding_of_weight_sum_lt {m n : ℕ} (hmn : m ≤ n)
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) {b : ℝ} (hb : 0 < b)
    (hsum : (∑ i, c i) < ((n - m + 1 : ℕ) : ℝ) * b) :
    ∃ e : Fin m ↪ Fin n, ∀ i, c (e i) ≤ b := by
  classical
  let good := univ.filter (fun i => c i ≤ b)
  have hgood : m ≤ good.card := by
    by_contra! h
    have hbad : n-m+1 ≤ goodᶜ.card := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    have hcap (i : Fin n) (hi : i ∈ goodᶜ) : b ≤ c i := by
      have hn : ¬ c i ≤ b := by simpa [good] using hi
      exact (lt_of_not_ge hn).le
    have hlow : ((n-m+1 : ℕ) : ℝ)*b ≤ ∑ i, c i := calc
      _ ≤ (goodᶜ.card : ℝ)*b := by gcongr
      _ = ∑ _ ∈ goodᶜ, b := by simp
      _ ≤ ∑ i ∈ goodᶜ, c i := sum_le_sum hcap
      _ ≤ ∑ i, c i := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hc i)
    exact hsum.not_ge hlow
  have hcard : m ≤ Fintype.card good := by simpa using hgood
  let e := (Fin.castLEEmb hcard).trans (Fintype.equivFin good).symm.toEmbedding
  exact ⟨e.trans (Function.Embedding.subtype _), fun i => (mem_filter.mp (e i).property).2⟩

end LiLiuPositiveRank
