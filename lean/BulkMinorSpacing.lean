import BulkPointwiseMinor
import BulkProgressionSelection

noncomputable section
open Finset Filter MeasureTheory GoldbachMajorArc BulkCircle
namespace LiLiuBulkMass

def centralMinor (N n : ℕ) := minorCoefficient (9*N/10) (N+1) n

/-- The window and arc mask are fixed as the Fourier index varies. -/
theorem eventually_minor_moment :
    ∀ᶠ N : ℕ in atTop, ∀ M : ℕ,
      (∑ n∈range M, ‖centralMinor N n‖^2)*(Real.log N)^60 ≤ (2:ℝ)^127*(N:ℝ)^3 := by
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.mp minor_window
  filter_upwards [eventually_ge_atTop (10*(x₀+100))] with N hn
  intro M
  let x := 9*N/10
  let L := start x (N+1)
  let D := length x
  let A := GoldbachBlockGeometry.arcs (cut x) D
  let u := (2:ℝ)^32*x/(Real.log x)^31
  have hx : x₀≤x := by dsimp [x]; omega
  have hx2 : 2≤x := by dsimp [x]; omega
  have hnx : N≤x^2 := by
    have h : N≤2*x := by dsimp [x]; omega
    exact h.trans (by rw [sq]; exact Nat.mul_le_mul_right x hx2)
  have hnR : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hxr : (x:ℝ)≤N := by exact_mod_cast (show x≤N by dsimp [x]; omega)
  have lN : 0<Real.log N := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have lx : 0<Real.log x := Real.log_pos (by exact_mod_cast hx2 : (1:ℝ)<x)
  have logs : Real.log N≤2*Real.log x := by
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by linarith : 0<(N:ℝ))
      (show (N:ℝ)≤(x:ℝ)^2 by exact_mod_cast hnx)
  have hg : x ≤ 4*L ∧ 0<D ∧ D≤L ∧ L+D+1≤x := by dsimp [L,D,start,length,x]; omega
  have hm := hx₀ x hx L D hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
  have m : (∑ n∈range M, ‖centralMinor N n‖^2) ≤ u^2*(((x:ℝ)+1)*(Real.log x)^2) := by
    change (∑ n∈range M, ‖∫ t in (0:ℝ)..1, Aᶜ.indicator (integrand L D n) t‖^2) ≤ _
    unfold integrand
    simp_rw [as_mask x L D hg.2.2.2] at hm ⊢
    exact (WindowBessel.minorFourthMoment x M (ww L D) A u
      (GoldbachEstermann.measurable_block_arcs _ _) (by dsimp [u]; positivity) hm).trans
      (mul_le_mul_of_nonneg_left (mask_energy x L D) (sq_nonneg u))
  have raw := mul_le_mul_of_nonneg_right m (pow_nonneg lx.le 60)
  have eq : u^2*(((x:ℝ)+1)*(Real.log x)^2)*(Real.log x)^60 =
      (2:ℝ)^64*(x:ℝ)^2*((x:ℝ)+1) := by dsimp [u]; field_simp
  rw [eq] at raw
  have hp := pow_le_pow_left₀ lN.le logs 60
  rw [mul_pow] at hp
  have xx := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) x) hxr 2)
    (show (x:ℝ)+1≤2*N by linarith only [hxr,hnR]) (by positivity) (by positivity)
  calc
    _ ≤ (∑ n∈range M, ‖centralMinor N n‖^2)*(2^60*(Real.log x)^60) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ ≤ (2:ℝ)^60*((2:ℝ)^64*(x:ℝ)^2*((x:ℝ)+1)) := by linarith only [raw]
    _ ≤ _ := by nlinarith only [xx]

/-- Avoid all large neighboring minor coefficients in one progression.
The diagonal coefficient at the frozen frequency is retained. -/
theorem eventually_minor_spacing :
    ∀ᶠ N : ℕ in atTop, frozenSmall N →
      let L := Real.log N
      let H := ⌊(N:ℝ)/L^12⌋₊
      let k := max 1 ⌊L^2⌋₊
      (centralMinor N N).re ≤ -(N:ℝ)/73728 ∧
      ∃ d : ℕ, 0<d ∧ k*d≤H ∧ ∀ j : ℕ, 0<j → j≤k →
        ‖centralMinor N (N+2*(j*d))‖ ≤ (N:ℝ)/L^3 ∧
        ‖centralMinor N (N-2*(j*d))‖ ≤ (N:ℝ)/L^3 := by
  classical
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hpow := (isLittleO_log_rpow_rpow_atTop (14:ℝ) (by norm_num : (0:ℝ)<1)).bound
    (show (0:ℝ)<1/4 by norm_num)
  filter_upwards [eventually_minor_moment,pointwise_minor_obstruction,
    hl.eventually_ge_atTop ((2:ℝ)^132), (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hpow,
    eventually_ge_atTop (100:ℕ)] with N moment diag big little hn
  intro hf L H k
  refine ⟨diag hf,?_⟩
  have lp : 0<L := by change (2:ℝ)^132≤L at big; linarith only [big]
  have l1 : 1≤L := by change (2:ℝ)^132≤L at big; linarith only [big]
  have np : 0<(N:ℝ) := Nat.cast_pos.mpr (by omega)
  have l14 : L^14 ≤ (1/4:ℝ)*N := by
    simpa only [L,Function.comp_apply,Real.rpow_ofNat,Real.rpow_one,Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg lp.le 14),abs_of_nonneg np.le] using little
  have kl : (k:ℝ)≤L^2 := by
    change (↑(max 1 ⌊L^2⌋₊:ℕ):ℝ) ≤ L^2
    rw [Nat.cast_max,Nat.cast_one]
    exact max_le (one_le_pow₀ l1) (Nat.floor_le (sq_nonneg _))
  have hsize : 4*L^2 ≤ (N:ℝ)/L^12 := (le_div_iff₀ (pow_pos lp 12)).mpr (by nlinarith only [l14])
  have hflo : (N:ℝ)/L^12 < (H:ℝ)+1 := Nat.lt_floor_add_one _
  have half : (N:ℝ)/L^12 ≤ 2*(H:ℝ) := by linarith only [hflo,hsize,one_le_pow₀ (n:=2) l1]
  have kcap : 2*k≤H := by exact_mod_cast (show 2*(k:ℝ)≤H by linarith only [kl,hsize,half])
  have Hlen : 2*H ≤ N := by
    have pp : (2:ℝ) ≤ L^12 := by
      have h := pow_le_pow_right₀ l1 (by decide : 1≤12)
      rw [pow_one] at h
      change (2:ℝ)^132≤L at big
      linarith only [big,h]
    have h := (le_div_iff₀ (pow_pos lp 12)).mp (Nat.floor_le (show 0≤(N:ℝ)/L^12 by positivity))
    exact_mod_cast (show 2*(H:ℝ)≤N by nlinarith only [h,mul_le_mul_of_nonneg_right pp (Nat.cast_nonneg (α:=ℝ) H)])
  let e := (N:ℝ)/L^3
  let B := (range (2*N+1)).filter (fun n => e<‖centralMinor N n‖)
  have price : (B.card:ℝ)*e^2 ≤ ∑ n∈range (2*N+1), ‖centralMinor N n‖^2 := calc
    _ = ∑ _∈B,e^2 := by simp
    _ ≤ ∑ n∈B, ‖centralMinor N n‖^2 := sum_le_sum (fun n h => pow_le_pow_left₀ (by dsimp [e]; positivity) (mem_filter.mp h).2.le 2)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _)
  have raw := (mul_le_mul_of_nonneg_right price (pow_nonneg lp.le 60)).trans (moment (2*N+1))
  have eq : e^2*L^60 = (N:ℝ)^2*L^54 := by dsimp [e]; field_simp
  rw [mul_assoc,eq] at raw
  have bcap : (B.card:ℝ)*L^54 ≤ (2:ℝ)^127*N := by
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos np)).mp
    nlinarith only [raw]
  have saving : (2:ℝ)^130 ≤ L^38 := by
    exact (show (2:ℝ)^130≤L by change (2:ℝ)^132≤L at big; linarith only [big]).trans
      (by simpa only [pow_one] using pow_le_pow_right₀ l1 (by decide : 1≤38))
  have budget : 8*(B.card:ℝ)*L^4 ≤ (N:ℝ)/L^12 := by
    apply (le_div_iff₀ (pow_pos lp 12)).mpr
    apply (mul_le_mul_iff_left₀ (pow_pos lp 38)).mp
    nlinarith only [bcap,mul_le_mul_of_nonneg_right saving np.le]
  have costs : 4*B.card*k^2≤H := by
    have p := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) k) kl 2)
      (show 0≤8*(B.card:ℝ) by positivity)
    exact_mod_cast (show 4*(B.card:ℝ)*(k:ℝ)^2≤H by nlinarith only [p,budget,half])
  let A := (Icc 1 H).filter fun j => N+2*j∈B
  let C := (Icc 1 H).filter fun j => N-2*j∈B
  have ha : A.card≤B.card := by
    apply card_le_card_of_injOn (fun j => N+2*j)
    · intro j h; exact (mem_filter.mp h).2
    · intro i _ j _ eq; change N+2*i=N+2*j at eq; omega
  have hc : C.card≤B.card := by
    apply card_le_card_of_injOn (fun j => N-2*j)
    · intro j h; exact (mem_filter.mp h).2
    · intro i hi j hj eq
      change N-2*i=N-2*j at eq
      have a := (mem_Icc.mp (mem_filter.mp hi).1).2
      have b := (mem_Icc.mp (mem_filter.mp hj).1).2
      omega
  have card := (card_union_le A C).trans (Nat.add_le_add ha hc)
  have cap : k*(k*(A∪C).card+1)≤H := by
    have c := Nat.mul_le_mul_left (k^2) card
    nlinarith only [c,costs,kcap]
  obtain ⟨d,dp,dh,good⟩ := exists_step_avoiding (A∪C) cap
  refine ⟨d,dp,dh,?_⟩
  intro j jp jk
  have pos := Nat.mul_pos jp dp
  have lim := (Nat.mul_le_mul_right d jk).trans dh
  have hjd := mem_Icc.mpr ⟨pos,lim⟩
  have ok := good j jp jk
  constructor
  · by_contra! bad
    apply ok
    exact mem_union_left _ (mem_filter.mpr ⟨hjd,mem_filter.mpr ⟨mem_range.mpr (by omega),bad⟩⟩)
  · by_contra! bad
    apply ok
    exact mem_union_right _ (mem_filter.mpr ⟨hjd,mem_filter.mpr ⟨mem_range.mpr (by omega),bad⟩⟩)

end LiLiuBulkMass
#print axioms LiLiuBulkMass.eventually_minor_moment
#print axioms LiLiuBulkMass.eventually_minor_spacing
