import BulkFrozenExceptions
import BulkProgressionSelection

noncomputable section
open Filter Finset BulkCircle LiLiuPositiveRank MeasureTheory
open scoped Classical
namespace LiLiuBulkMass

private theorem large_of_outside {x n : ℕ} (hx : 100≤x) (hD : x≤64*length x)
    (ht : n∈target x) (hn : n∉smallSet x) : 1/73728 < trueCentralMass n := by
  have hf : (length x:ℝ)/576 < rep x n :=
    lt_of_not_ge (fun h => hn (mem_filter.mpr ⟨ht,h⟩))
  have rep := rep_le_true_mass hx ht
  have hn := mem_range.mp (mem_filter.mp ht).1
  have hnr : (n:ℝ)≤2*x := by exact_mod_cast (show n≤2*x by omega)
  have hd : (x:ℝ)≤64*length x := by exact_mod_cast hD
  by_contra! hc
  linarith only [hf,rep,mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) n),hnr,hd]

private def bothShifts (N H : ℕ) (f : ℕ→Prop) [DecidablePred f] : Finset ℕ :=
  (range H).filter (fun j => f (N+2*(j+1)) ∧ f (N-2*(j+1)))

/-- At least two thirds of the even displacements in this window give a fixed
gain on both sides, in the original central mass and also in one fixed band. -/
private theorem eventually_nearby_contrasts :
    ∀ᶠ N : ℕ in atTop, frozenSmall N →
      let H := ⌊(N:ℝ)/(Real.log N)^12⌋₊
      let gap := fun m : ℕ => trueCentralMass N+1/147456 < trueCentralMass m
      let x := 9*N/10
      let fixedGap := fun m : ℕ => rep x N+(N:ℝ)/147456 < rep x m
      let k := max 1 ⌊(Real.log N)^2⌋₊
      2*H ≤ 3*(bothShifts N H (fun m => gap m ∧ fixedGap m)).card ∧
        ∀ Q : ℕ, 0<Q → (Q:ℝ)≤(Real.log N)^4 →
        ∃ d : ℕ, 0<d ∧ Q∣d ∧ k*d≤H ∧ ∀ j : ℕ, 0<j → j≤k →
          fixedGap (N+2*(j*d)) ∧ fixedGap (N-2*(j*d)) := by
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.mp (local_small_count.and eventually_grid)
  let C := localCountC
  have hc : 0<C := by unfold C localCountC boundC; positivity
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hlogsmall := (isLittleO_log_rpow_rpow_atTop (12:ℝ) (by norm_num : (0:ℝ)<1)).bound (show (0:ℝ)<1/2 by norm_num)
  filter_upwards [eventually_ge_atTop (100*(x₀+100)),hl.eventually_ge_atTop (max 2 (12*C*2^21)),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hlogsmall,
    eventually_frozen_threshold 147456 (by norm_num),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      ((isLittleO_log_rpow_rpow_atTop (18:ℝ) (by norm_num : (0:ℝ)<1)).bound
        (show (0:ℝ)<1/4 by norm_num))] with N hn hlN hs hm h18
  intro hf H gap x fixedGap k
  let L := Real.log N
  have hx : x₀≤x := by dsimp [x]; omega
  have hx100 : 100≤x := by dsimp [x]; omega
  obtain ⟨count,grid⟩ := hx₀ x hx
  obtain ⟨_,_,_,_,hD,_,_⟩ := grid_bounds x grid
  have hnR : 0<(N:ℝ) := Nat.cast_pos.mpr (by omega)
  have lx : 0<Real.log x := Real.log_pos (by exact_mod_cast (show 1<x by omega))
  have l2 : 2≤L := (le_max_left ..).trans hlN
  have lp : 0<L := by linarith
  have cprice : 12*C*2^21 ≤ L := (le_max_right ..).trans hlN
  have hxr : (x:ℝ)≤N := by exact_mod_cast (show x≤N by dsimp [x]; omega)
  have nx : (N:ℝ)≤(x:ℝ)^2 := by
    have e : (N:ℝ)≤2*x := by exact_mod_cast (show N≤2*x by dsimp [x]; omega)
    have h₂ : (2:ℝ)≤x := by exact_mod_cast (show 2≤x by omega)
    nlinarith only [e,mul_nonneg (sub_nonneg.mpr h₂) (Nat.cast_nonneg (α:=ℝ) x)]
  have logs : L ≤ 2*Real.log x := by
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log hnR nx
  have raw : L^12 ≤ (1/2:ℝ)*N := by
    simpa only [L,Function.comp_apply,Real.rpow_ofNat,Real.rpow_one,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg lp.le 12),abs_of_nonneg hnR.le] using hs
  have HL : (N:ℝ)/L^12 < (H:ℝ)+1 := Nat.lt_floor_add_one _
  have Hle : (H:ℝ) ≤ (N:ℝ)/L^12 := Nat.floor_le (by positivity)
  have threshold : 2 ≤ (N:ℝ)/L^12 := (le_div_iff₀ (by positivity)).mpr (by linarith only [raw])
  have half : (N:ℝ)/L^12 ≤ 2*(H:ℝ) := by linarith only [threshold,HL]
  have hundred : (100:ℝ) ≤ L^12 := (by norm_num : (100:ℝ)≤2^12).trans (pow_le_pow_left₀ (by norm_num) l2 12)
  have hH : 100*H ≤ N := by
    have large := mul_le_mul_of_nonneg_right hundred (Nat.cast_nonneg (α:=ℝ) H)
    exact_mod_cast (show 100*(H:ℝ)≤N by nlinarith only [(le_div_iff₀ (pow_pos lp 12)).mp Hle,large])
  have budget : 6*((smallSet x).card:ℝ)*L^8 ≤ H := by
    have c := (le_div_iff₀ (pow_pos lx 21)).mp count
    have l21 := pow_le_pow_left₀ lp.le logs 21
    rw [mul_pow] at l21
    have bigpow : ((smallSet x).card:ℝ)*L^21 ≤ C*(N:ℝ)*2^21 := by
      nlinarith only [mul_le_mul_of_nonneg_left l21 (Nat.cast_nonneg (α:=ℝ) (smallSet x).card),
        mul_le_mul_of_nonneg_right c (show (0:ℝ)≤2^21 by norm_num),
        mul_le_mul_of_nonneg_left hxr (show 0≤C*2^21 by positivity)]
    have price : 12*((smallSet x).card:ℝ)*L^8 ≤ (N:ℝ)/L^12 := by
      apply (le_div_iff₀ (by positivity)).mpr
      apply (mul_le_mul_iff_left₀ lp).mp
      nlinarith only [bigpow,mul_le_mul_of_nonneg_right cprice hnR.le]
    linarith only [price,half]
  have kpos : 0<k := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have kle : (k:ℝ)≤L^2 := by
    change (↑(max 1 ⌊L^2⌋₊:ℕ):ℝ) ≤ L^2
    rw [Nat.cast_max,Nat.cast_one]
    exact max_le (one_le_pow₀ (by linarith only [l2])) (Nat.floor_le (sq_nonneg _))
  have ksq := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) k) kle 2
  have oneL4 : (1:ℝ)≤L^4 := one_le_pow₀ (by linarith only [l2])
  have costQ (Q : ℕ) (hQ : (Q:ℝ)≤L^4) : 6*(smallSet x).card*k^2*Q ≤ H := by
    have k4 : (k:ℝ)^2≤L^4 := by nlinarith only [ksq]
    have m := mul_le_mul k4 hQ (Nat.cast_nonneg (α:=ℝ) Q) (pow_nonneg lp.le 4)
    exact_mod_cast (show 6*((smallSet x).card:ℝ)*(k:ℝ)^2*Q ≤ H by
      nlinarith only [budget,mul_le_mul_of_nonneg_left m (show 0≤6*((smallSet x).card:ℝ) by positivity)])
  have costK : 6*(smallSet x).card*k^2 ≤ H := by simpa using costQ 1 (by simpa using oneL4)
  have cost : 6*(smallSet x).card≤H := (Nat.le_mul_of_pos_right _ (pow_pos kpos 2)).trans costK
  have real18 : L^18≤(1/4:ℝ)*N := by
    simpa only [L,Function.comp_apply,Real.rpow_ofNat,Real.rpow_one,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg lp.le 18),abs_of_nonneg hnR.le] using h18
  have sizeL : 2*L^6≤H := by
    have step₁ : 4*L^6≤(N:ℝ)/L^12 := (le_div_iff₀ (pow_pos lp 12)).mpr (by nlinarith only [real18])
    linarith only [step₁,half]
  have capQ (Q : ℕ) (hQ : (Q:ℝ)≤L^4) : 2*(Q*k)≤H := by
    have m := mul_le_mul hQ kle (Nat.cast_nonneg (α:=ℝ) k) (pow_nonneg lp.le 4)
    exact_mod_cast (show 2*((Q:ℝ)*k)≤H by nlinarith only [m,sizeL])
  have central := hf.2.trans hm
  let a := fun j : ℕ => N+2*(j+1)
  let b := fun j : ℕ => N-2*(j+1)
  have nt : N∈target x := by
    exact mem_filter.mpr ⟨mem_range.mpr (by dsimp [x]; omega),hf.1,by dsimp [x]; omega,by dsimp [x]; omega⟩
  have rz := (rep_le_true_mass hx100 nt).trans (mul_le_mul_of_nonneg_right central hnR.le)
  have hnx : N≤2*x := by dsimp [x]; omega
  have wsize : (N:ℝ) ≤ 128*length x := by exact_mod_cast (show N≤128*length x by omega)
  let g := fun m : ℕ => gap m ∧ fixedGap m
  have hit {m : ℕ} (ht : m∈target x) (h : ¬g m) : m∈smallSet x := by
    by_contra hn'
    have e := large_of_outside hx100 hD ht hn'
    apply h
    constructor
    · change trueCentralMass N+1/147456 < trueCentralMass m
      linarith only [central,e]
    · have rm : (length x:ℝ)/576 < rep x m := lt_of_not_ge (fun u => hn' (mem_filter.mpr ⟨ht,u⟩))
      dsimp only [fixedGap]
      linarith only [rz,wsize,rm]
  have targets {j : ℕ} (hj : j∈range H) : a j∈target x ∧ b j∈target x := by
    obtain ⟨d,hd⟩ := hf.1
    have jh := mem_range.mp hj
    constructor
    · refine mem_filter.mpr ⟨mem_range.mpr ?_,⟨d+(j+1),?_⟩,?_,?_⟩ <;> dsimp only [a,x] <;> omega
    · refine mem_filter.mpr ⟨mem_range.mpr ?_,⟨d-(j+1),?_⟩,?_,?_⟩ <;> dsimp only [b,x] <;> omega
  let bad := fun f : ℕ→ℕ => (range H).filter (fun j => ¬g (f j))
  have cA : (bad a).card ≤ (smallSet x).card := by
    apply card_le_card_of_injOn a
    · intro j hj; exact hit (targets (mem_filter.mp hj).1).1 (mem_filter.mp hj).2
    · intro j _ l _ hl; dsimp [a] at hl; omega
  have cB : (bad b).card ≤ (smallSet x).card := by
    apply card_le_card_of_injOn b
    · intro j hj; exact hit (targets (mem_filter.mp hj).1).2 (mem_filter.mp hj).2
    · intro j hj l hl h
      have h₁ := mem_range.mp (mem_filter.mp hj).1
      have h₂ := mem_range.mp (mem_filter.mp hl).1
      dsimp [b] at h
      omega
  let good := (range H).filter (fun j => g (a j) ∧ g (b j))
  have cover : range H ⊆ good ∪ (bad a ∪ bad b) := by
    intro j hj
    by_cases ha : g (a j) <;> by_cases hb : g (b j) <;> simp [good,bad,hj,ha,hb]
  have size := (card_le_card cover).trans (card_union_le ..)
  have union := card_union_le (bad a) (bad b)
  rw [card_range] at size
  constructor
  · change 2*H ≤ 3*good.card
    omega
  · intro Q Qpos Qle
    let E := ((bad a) ∪ (bad b)).image Nat.succ
    have cardE : E.card ≤ 2*(smallSet x).card := (card_image_le).trans (by omega)
    have boundE : Q*(k*(k*E.card+1)) ≤ H := by
      have scaled := Nat.mul_le_mul_left (Q*k^2) cardE
      nlinarith only [scaled,costQ Q Qle,capQ Q Qle]
    obtain ⟨d,dp,Qd,dh,avoid⟩ := exists_multiple_avoiding E Qpos boundE
    refine ⟨d,dp,Qd,dh,?_⟩
    intro j jp jk
    have low : 0<j*d := Nat.mul_pos jp dp
    have high := (Nat.mul_le_mul_right d jk).trans dh
    let t := j*d-1
    have tid : t+1=j*d := by dsimp [t]; omega
    have ht : t∈range H := mem_range.mpr (by omega)
    have nbad : t∉bad a ∪ bad b := fun h => avoid j jp jk
      (mem_image.mpr ⟨t,h,tid⟩)
    have gp : g (a t) := by
      by_contra h; exact nbad (mem_union_left _ (mem_filter.mpr ⟨ht,h⟩))
    have gn : g (b t) := by
      by_contra h; exact nbad (mem_union_right _ (mem_filter.mpr ⟨ht,h⟩))
    exact ⟨by simpa only [a,tid] using gp.2,by simpa only [b,tid] using gn.2⟩

/-- Both translates simultaneously gain a fixed amount of central mass. -/
theorem eventually_nearby_contrast :
    ∀ᶠ N : ℕ in atTop, frozenSmall N →
      let H := ⌊(N:ℝ)/(Real.log N)^12⌋₊
      let gap := fun m : ℕ => trueCentralMass N+1/147456 < trueCentralMass m
      2*H ≤ 3*((range H).filter (fun j => gap (N+2*(j+1)) ∧ gap (N-2*(j+1)))).card := by
  filter_upwards [eventually_nearby_contrasts] with N h
  intro hf H gap
  refine (h hf).1.trans (Nat.mul_le_mul_left 3 (card_le_card ?_))
  intro j hj
  obtain ⟨hmem,hpos,hneg⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hmem,hpos.1,hneg.1⟩

/-- The weights and the support are identical at zero and at both translates. -/
theorem eventually_fixed_band_contrast :
    ∀ᶠ N : ℕ in atTop, frozenSmall N →
      let x := 9*N/10
      let H := ⌊(N:ℝ)/(Real.log N)^12⌋₊
      let gap := fun m : ℕ => rep x N+(N:ℝ)/147456 < rep x m
      2*H ≤ 3*((range H).filter (fun j => gap (N+2*(j+1)) ∧ gap (N-2*(j+1)))).card := by
  filter_upwards [eventually_nearby_contrasts] with N h
  intro hf x H gap
  refine (h hf).1.trans (Nat.mul_le_mul_left 3 (card_le_card ?_))
  intro j hj
  obtain ⟨hmem,hpos,hneg⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hmem,hpos.2,hneg.2⟩

/-- One spacing gives simultaneous gains for every nonzero difference of
the k+1 positions 0,d,...,kd, with the original prime weights. -/
theorem eventually_multiple_band_progression :
    ∀ᶠ N : ℕ in atTop, frozenSmall N →
      let x := 9*N/10
      let H := ⌊(N:ℝ)/(Real.log N)^12⌋₊
      let k := max 1 ⌊(Real.log N)^2⌋₊
      let g := fun m : ℕ => rep x N+(N:ℝ)/147456 < rep x m
      ∀ Q : ℕ, 0<Q → (Q:ℝ)≤(Real.log N)^4 →
      ∃ d : ℕ, 0<d ∧ Q∣d ∧ k*d≤H ∧ ∀ j : ℕ, 0<j → j≤k →
        g (N+2*(j*d)) ∧ g (N-2*(j*d)) := by
  filter_upwards [eventually_nearby_contrasts] with N h
  intro hf
  exact (h hf).2

/-- One spacing gives simultaneous gains for every nonzero difference of
the k+1 positions 0,d,...,kd, with the original prime weights. -/
theorem eventually_fixed_band_progression :
    ∀ᶠ N : ℕ in atTop, frozenSmall N →
      let x := 9*N/10
      let H := ⌊(N:ℝ)/(Real.log N)^12⌋₊
      let k := max 1 ⌊(Real.log N)^2⌋₊
      let g := fun m : ℕ => rep x N+(N:ℝ)/147456 < rep x m
      ∃ d : ℕ, 0<d ∧ k*d≤H ∧ ∀ j : ℕ, 0<j → j≤k →
        g (N+2*(j*d)) ∧ g (N-2*(j*d)) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_multiple_band_progression,hl.eventually_ge_atTop 1] with N h hL
  intro hf x H k g
  obtain ⟨d,p,_,cap,good⟩ := h hf 1 (by decide) (by simpa using (one_le_pow₀ (n:=4) hL))
  exact ⟨d,p,cap,good⟩

end LiLiuBulkMass
#print axioms LiLiuBulkMass.eventually_nearby_contrast
#print axioms LiLiuBulkMass.eventually_fixed_band_contrast
#print axioms LiLiuBulkMass.eventually_fixed_band_progression
#print axioms LiLiuBulkMass.eventually_multiple_band_progression
