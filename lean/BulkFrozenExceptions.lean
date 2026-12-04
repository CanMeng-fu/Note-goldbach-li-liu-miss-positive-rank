import BulkMinorObstruction
import BulkDyadicCover

open Filter Finset BulkCircle
open scoped Classical
namespace LiLiuBulkMass

private theorem count_algebra (x d l c y : ℝ) (hx : 1 ≤ x) (hl : 0 < l)
    (hy : 0 ≤ y) (hd : x ≤ 64*d)
    (h : y*(d/576)^2 ≤ (c*x/l^31)^2*((x+1)*l^2)) :
    y ≤ (2*36864^2*c^2)*x/l^60 := by
  have hx0 : 0 < x := by linarith
  have hp : y*(x/36864)^2 ≤ (c*x/l^31)^2*((x+1)*l^2) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (by linarith : x/36864 ≤ d/576) 2) hy).trans h
  rw [le_div_iff₀ (by positivity)]
  have hmax := mul_le_mul_of_nonneg_right (by linarith : x+1 ≤ 2*x)
    (by positivity : 0 ≤ (36864:ℝ)^2*c^2)
  field_simp at hp
  linarith only [hp,hmax]

theorem fixed_small_count : ∀ᶠ x : ℕ in atTop, ∀ M : ℕ,
    (((Ico (M-block x) M ∩ smallSet x).card):ℝ) ≤ (4*boundC)*x/(Real.log x)^60 := by
  filter_upwards [block_obstruction,eventually_grid,eventually_ge_atTop (2:ℕ)] with x ho hg hx
  intro M
  obtain ⟨_,_,_,_,hD,_,_⟩ := grid_bounds x hg
  have hp := count_algebra x (length x) (Real.log x) ((2:ℝ)^32) _
    (by exact_mod_cast (show 1 ≤ x by omega))
    (Real.log_pos (by exact_mod_cast (show 1 < x by omega))) (Nat.cast_nonneg _)
    (by exact_mod_cast hD) (ho M).2
  norm_num [boundC] at hp ⊢
  exact hp

def localCountC : ℝ := (3000000*4^39)*(4*boundC)

theorem local_small_count : ∀ᶠ x : ℕ in atTop,
    ((smallSet x).card:ℝ) ≤ localCountC*x/(Real.log x)^21 := by
  filter_upwards [fixed_small_count,eventually_grid,eventually_ge_atTop (100:ℕ)] with x hfb hg hx
  obtain ⟨hH,hHx,_,hnum,_,_,_⟩ := grid_bounds x hg
  have hI : (Ico x (2*x)).filter (fun n => n ∈ smallSet x) = smallSet x := by
    ext n
    constructor
    · exact fun hn => (mem_filter.mp hn).2
    · intro hn
      have hgt := (mem_filter.mp (mem_filter.mp hn).1).2
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,hn⟩
  have short (M : ℕ) :
      (Ico (M-block x) M).filter (fun n => n ∈ smallSet x) = Ico (M-block x) M ∩ smallSet x := by
    ext n
    simp
  have bound := GoldbachEstermann.dyadic_short_block_count (fun n => n ∈ smallSet x)
    hH hHx ((4*boundC)*x/(Real.log x)^60) (fun M _ _ => by rw [short]; exact hfb M)
  rw [hI] at bound
  have hlog : Real.log (x:ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1 < x by omega))).ne'
  have hc := GoldbachMajorArc.Polylog.cutoff_le_log 39 (by omega : 2 ≤ x)
  have hfactor : ((x / block x + 1 : ℕ):ℝ) ≤ (3000000*4^39)*(Real.log x)^39 := by
    have hnum' : ((x / block x + 1 : ℕ):ℝ) ≤ 3000000*(root x:ℝ) := by exact_mod_cast hnum
    rw [mul_pow] at hc
    dsimp [root] at hnum'
    linarith only [hc,hnum']
  calc
    _ ≤ _ := bound
    _ ≤ ((3000000*4^39)*(Real.log x)^39)*((4*boundC)*x/(Real.log x)^60) :=
      mul_le_mul_of_nonneg_right hfactor (by unfold boundC; positivity)
    _ = _ := by unfold localCountC; field_simp

/-- Dyadic count of even moduli satisfying the frozen small central mass premise. -/
theorem frozen_exception_count :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
      (((Ico X (2*X)).filter frozenSmall).card:ℝ) ≤ C*X/(Real.log X)^21 := by
  classical
  have hp : 0 < localCountC := by unfold localCountC boundC; positivity
  refine ⟨10*2^22*localCountC,by positivity,LiLiuBulk.dyadic_cover_bound _ hp.le ?_⟩
  filter_upwards [frozen_in_smallSet,local_small_count] with x hmem hcard
  refine le_trans ?_ hcard
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨hw,hf⟩ := mem_filter.mp hn
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hw
  apply hmem n _ hf
  exact mem_filter.mpr ⟨mem_range.mpr (by omega), hf.1, by omega, by omega⟩

end LiLiuBulkMass

#print axioms LiLiuBulkMass.frozen_exception_count
