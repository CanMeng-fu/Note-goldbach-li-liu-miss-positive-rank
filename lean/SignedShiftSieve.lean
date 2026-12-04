import Conjectures.Goldbach.BinaryShiftShortMixedEnergy

namespace LiLiuSignedShiftSieve

open Finset Filter
open Conjectures.Goldbach.ShiftPairSieve.Foundation
open OAI.Problem337 CentralSelberg

/-- Translate the large-prime pairs by a multiple of the sieving primorial.
The second translated coordinate is congruent to the negative of its
original value. At most two sets of `y` small coordinates are discarded. -/
private theorem reflected_raw (d b H y : ℕ) :
    let P := primorial y
    let B := d*P+b-d
    (((Ico b (b+H)).filter (fun m => m.Prime ∧ (d-m).Prime)).card : ℝ) ≤
      (((Ico (d+B) (d+B+H)).filter (fun t => P.Coprime (t*(t-d)))).card : ℝ) + 2*y := by
  intro P B
  let S := (Ico b (b+H)).filter (fun m => m.Prime ∧ (d-m).Prime)
  let E := Icc 1 y ∪ (Icc 1 y).image (fun m => d-m)
  let T := (Ico (d+B) (d+B+H)).filter (fun t => P.Coprime (t*(t-d)))
  have hp : 0 < P := primorial_pos _
  have shift : d ≤ d*P := Nat.le_mul_of_pos_right _ hp
  have ec : E.card ≤ 2*y := by
    dsimp only [E]
    calc
      _ ≤ _ := card_union_le _ _
      _ ≤ (Icc 1 y).card + (Icc 1 y).card := Nat.add_le_add_left card_image_le _
      _ = _ := by simp; omega
  have nc : (S \ E).card ≤ T.card := by
    apply card_le_card_of_injOn (fun m => m+d*P)
    · intro m hm
      obtain ⟨ms,me⟩ := mem_sdiff.mp hm
      obtain ⟨mi,p,q⟩ := mem_filter.mp ms
      have md : m ≤ d := by have := q.pos; omega
      have pm : y < m := by
        by_contra! h
        exact me (mem_union_left _ (mem_Icc.mpr ⟨p.one_le,h⟩))
      have qm : y < d-m := by
        by_contra! h
        apply me
        exact mem_union_right _ (mem_image.mpr ⟨d-m,mem_Icc.mpr ⟨q.one_le,h⟩,by omega⟩)
      have pc : P.Coprime m :=
        (p.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt pm) (p.dvd_primorial_iff.mp h))).symm
      have qc : P.Coprime (d-m) :=
        (q.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt qm) (q.dvd_primorial_iff.mp h))).symm
      apply mem_filter.mpr
      constructor
      · obtain ⟨lo,hi⟩ := mem_Ico.mp mi
        apply mem_Ico.mpr
        dsimp [B]
        omega
      · apply ((Nat.coprime_add_mul_right_right P m d).mpr pc).mul_right
        apply Nat.coprime_of_dvd
        intro k kp kP kt
        change k ∣ m+d*P-d at kt
        have kk : k ∣ d*P := dvd_mul_of_dvd_right kP _
        have ke : (m+d*P-d)+(d-m) = d*P := by omega
        have ksum : k ∣ (m+d*P-d)+(d-m) := by rw [ke]; exact kk
        have kq : k ∣ d-m := (Nat.dvd_add_right kt).mp ksum
        exact (Nat.not_coprime_of_dvd_of_dvd kp.one_lt kP kq) qc
    · intro m _ n _ e
      change m+d*P=n+d*P at e
      omega
  have sc : S.card ≤ T.card + 2*y := by
    have ssub : S ⊆ S \ E ∪ E := by
      intro m hm
      by_cases he : m ∈ E
      · exact mem_union_right _ he
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hm,he⟩)
    exact (card_le_card ssub).trans ((card_union_le _ _).trans (Nat.add_le_add nc ec))
  exact_mod_cast sc

/-- A single threshold works for every positive even separation, arbitrary
interval origin, and either sign. Counts are counts of genuine prime pairs. -/
theorem signed_prime_pairs :
    ∃ H₀ : ℕ, ∀ H ≥ H₀, ∀ d b : ℕ, 0 < d → 2 ∣ d →
      let bound := 4114*(H:ℝ)*singular d / (Real.log H)^2
      ((((Ico b (b+H)).filter (fun m => m.Prime ∧ (m+d).Prime)).card : ℝ) ≤ bound) ∧
      ((((Ico b (b+H)).filter (fun m => m.Prime ∧ (d-m).Prime)).card : ℝ) ≤ bound) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp scales
  obtain ⟨K,hK⟩ := Goldbach.ShortShift.pairs
  refine ⟨max K (max N 2),?_⟩
  intro H hH d b hd he bound
  have hhN : N ≤ H := (le_max_left _ _).trans ((le_max_right _ _).trans hH)
  have h2 : 2 ≤ H := (le_max_right _ _).trans ((le_max_right _ _).trans hH)
  have hl : 0 < Real.log (H:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < H by omega))
  constructor
  · have h := hK H ((le_max_left ..).trans hH) d b hd he
    have hcard : ((Ico b (b+H)).filter (fun m => m.Prime ∧ (m+d).Prime)).card ≤
        ((Ico (d+b) (d+b+H)).filter (fun t => t.Prime ∧ (t-d).Prime)).card := by
      apply card_le_card_of_injOn (fun m => m+d)
      · intro m hm
        obtain ⟨hi,hp,hq⟩ := mem_filter.mp hm
        obtain ⟨lo,up⟩ := mem_Ico.mp hi
        exact mem_filter.mpr ⟨mem_Ico.mpr (by dsimp; omega),hq,by simpa using hp⟩
      · intro m _ n _ eq
        exact Nat.add_right_cancel eq
    apply (le_div_iff₀ (sq_pos_of_pos hl)).mpr
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (sq_nonneg _)).trans h
  · obtain ⟨y,hy,hlog,herr⟩ := hN H hhN
    let D := GoldbachSelberg.denominator d (primorial y) (y^8)
    have hz : 1 ≤ y^8 := Nat.one_le_pow _ _ (by omega)
    have hD : 0 < D := GoldbachSelberg.denominator_pos d _ he (squarefree_primorial _) hz
    have hsing := singular_one_le d
    have hDen : (Real.log H)^2 ≤ 4096 * singular d * D := by
      have hsq := pow_le_pow_left₀ hl.le hlog 2
      have hEu := euler_mass d y he hd
      have hcut := retained d y he hy
      change _ ≤ 2*singular d * mass d y at hEu
      change mass d y ≤ 2*D at hcut
      nlinarith only [hsq,hEu,mul_le_mul_of_nonneg_left hcut (a:=singular d) (by linarith)]
    have hmain : ((H:ℝ)/D)*(Real.log H)^2 ≤ 4096*(H:ℝ)*singular d := by
      calc
        _ ≤ ((H:ℝ)/D)*(4096*singular d*D) := mul_le_mul_of_nonneg_left hDen (by positivity)
        _ = _ := by field_simp
    have hs := Goldbach.ShortShift.sifted_bound d (d*primorial y+b-d) H (primorial y) (y^8)
      he (squarefree_primorial _) hz
    have hr := (reflected_raw d b H y).trans (add_le_add_left hs (2*(y:ℝ)))
    have hr' := mul_le_mul_of_nonneg_right hr (sq_nonneg (Real.log H))
    have hhs := mul_le_mul_of_nonneg_left hsing (Nat.cast_nonneg (α:=ℝ) H)
    apply (le_div_iff₀ (sq_pos_of_pos hl)).mpr
    nlinarith only [hmain,hr',herr,hhs]

#print axioms signed_prime_pairs

/-- Weighted true-prime entries on an arbitrary phase cell of a dilation.
The explicit logarithmic factor records the cost of moving far from zero. -/
theorem weighted_shifted_cell :
    ∃ H₀ : ℕ, ∀ H ≥ H₀, ∀ d b : ℕ, 0 < d → 2 ∣ d →
      let bound := 4114*(H:ℝ)*singular d/(Real.log H)^2 * (Real.log (b+H+d:ℕ))^2
      (∑ m ∈ (Ico b (b+H)).filter (fun m => m.Prime ∧ (m+d).Prime),
        Real.log m * Real.log (m+d:ℕ)) ≤ bound ∧
      (∑ m ∈ (Ico b (b+H)).filter (fun m => m.Prime ∧ (d-m).Prime),
        Real.log m * Real.log (d-m:ℕ)) ≤ bound := by
  obtain ⟨K,both⟩ := signed_prime_pairs
  refine ⟨K,?_⟩
  intro H hH d b hd he bound
  have h := both H hH d b hd he
  let boundLog := Real.log (b+H+d:ℕ)
  have lp : 0 ≤ boundLog := Real.log_nonneg (by exact_mod_cast (show 1 ≤ b+H+d by omega))
  have control (g : ℕ → ℕ)
      (hc : (((Ico b (b+H)).filter (fun m => m.Prime ∧ (g m).Prime)).card:ℝ) ≤
        4114*(H:ℝ)*singular d/(Real.log H)^2)
      (size : ∀ m < b+H, g m ≤ b+H+d) :
      (∑ m ∈ (Ico b (b+H)).filter (fun m => m.Prime ∧ (g m).Prime),
        Real.log m * Real.log (g m)) ≤ bound := by
    let S := (Ico b (b+H)).filter (fun m => m.Prime ∧ (g m).Prime)
    calc
      _ ≤ ∑ m ∈ S, boundLog^2 := by
        apply sum_le_sum
        intro m hm
        obtain ⟨inI,pm,pg⟩ := mem_filter.mp hm
        have less := (mem_Ico.mp inI).2
        have left : Real.log m ≤ boundLog := Real.log_le_log
          (Nat.cast_pos.mpr pm.pos) (by exact_mod_cast (show m ≤ b+H+d by omega))
        have right : Real.log (g m) ≤ boundLog := Real.log_le_log
          (Nat.cast_pos.mpr pg.pos) (by exact_mod_cast size m less)
        simpa [sq] using mul_le_mul left right (Real.log_nonneg (Nat.one_le_cast.mpr pg.one_le)) lp
      _ = (S.card:ℝ)*boundLog^2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  exact ⟨control (fun m => m+d) h.1 (by intros; omega),
    control (fun m => d-m) h.2 (by intros; omega)⟩

#print axioms weighted_shifted_cell

end LiLiuSignedShiftSieve
