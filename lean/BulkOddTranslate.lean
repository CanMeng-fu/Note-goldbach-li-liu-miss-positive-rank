import BulkNeighborContrast

noncomputable section
open Finset Filter BulkCircle GoldbachMajorArc
namespace LiLiuBulkMass

/-- True-prime weights on a fixed central band, indexed by residues of the original modulus. -/
def bandResidue (N x : ℕ) (a : ZMod N) : ℝ :=
  ∑ p∈band x, if (p:ZMod N)=a then primeWeight p else 0

def bandOdd (N x : ℕ) (a : ZMod N) := bandResidue N x a - bandResidue N x (-a)

def bandCorr (N x : ℕ) [NeZero N] (s : ZMod N) : ℝ :=
  ∑ a,bandResidue N x a*bandResidue N x (a+s)

/-- For 0 < x < N in the specified bulk range, the two-prime convolution at m
has precisely one possible representative modulo N. -/
theorem band_convolution {N x m : ℕ} [NeZero N] (hx : x=9*N/10) (hn : 100≤N)
    (hm : 9*N≤10*m ∧ 10*m≤11*N) :
    ∑ a : ZMod N,bandResidue N x a*bandResidue N x ((m:ZMod N)-a) = rep x m := by
  classical
  have geom {p : ℕ} (hp : p∈band x) : x≤2*p ∧ 3*p≤2*x := (mem_filter.mp hp).2
  have eqv {p q : ℕ} (hp : p∈band x) (hq : q∈band x) :
      ((q:ZMod N) = (m:ZMod N)-(p:ZMod N)) ↔ q=m-p := by
    obtain ⟨_,up⟩ := geom hp
    obtain ⟨_,uq⟩ := geom hq
    have low := (geom hp).1
    have low' := (geom hq).1
    have mp : p ≤ m := by omega
    constructor
    · intro h
      have h' : ((q+p:ℕ):ZMod N) = (m:ZMod N) := by push_cast; exact (eq_sub_iff_add_eq.mp h)
      have hmod := (ZMod.natCast_eq_natCast_iff ..).mp h'
      have hdist : |(m:ℤ)-(q+p:ℕ)| < (N:ℤ) := by rw [abs_lt]; constructor <;> omega
      have heq := hmod.eq_of_abs_lt hdist
      omega
    · rintro rfl
      exact Nat.cast_sub mp
  have point (p : ℕ) (hp : p∈band x) :
      bandResidue N x ((m:ZMod N)-p) =
        if m-p∈band x ∧ p ≤ m then primeWeight (m-p) else 0 := by
    unfold bandResidue
    rw [sum_congr rfl (g:=fun q => if q=m-p then primeWeight q else 0)
      (fun q hq => by simp only [eqv hp hq]),sum_ite_eq']
    have hpm : p ≤ m := by have := (geom hp).2; omega
    simp [hpm]
  rw [rep,sum_filter]
  calc
    _ = ∑ p∈band x, primeWeight p*bandResidue N x ((m:ZMod N)-(p:ZMod N)) := by
      simp only [bandResidue,sum_mul,ite_mul,zero_mul]
      rw [sum_comm]
      exact sum_congr rfl fun p _ => by simp
    _ = _ := by
      apply sum_congr rfl fun p hp => ?_
      rw [point p hp,mul_ite,mul_zero]

private theorem shifted_sum {N : ℕ} [NeZero N] (s : ZMod N) (f : ZMod N→ℝ) :
    ∑ a : ZMod N,f (a+s) = ∑ a,f a := Equiv.sum_comp (Equiv.addRight s) f

/-- Signed residue correlation on a single original modulus. -/
theorem odd_autocorrelation (N x : ℕ) [NeZero N] (s : ZMod N) :
    (∑ a : ZMod N,bandOdd N x (a+s)*bandOdd N x a) =
      2*bandCorr N x s - ((∑ a : ZMod N,bandResidue N x a*bandResidue N x (s-a))+
        (∑ a : ZMod N,bandResidue N x a*bandResidue N x (-s-a))) := by
  let f := bandResidue N x
  let o := bandOdd N x
  have negsum (g : ZMod N→ℝ) : ∑ a : ZMod N,g (-a) = ∑ a,g a := Equiv.sum_comp (Equiv.neg _) g
  have cross (a : ZMod N) : o (a+s)*o a = f (a+s)*f a + f (-(a+s))*f (-a) -
       (f (a+s)*f (-a) + f (-(a+s))*f a) := by dsimp [o,f,bandOdd]; ring
  have c₁ : (∑ a : ZMod N,f (a+s)*f a)=bandCorr N x s := by unfold bandCorr; exact sum_congr rfl fun a _ => mul_comm .. 
  have c₂ : (∑ a : ZMod N,f (-(a+s))*f (-a))=bandCorr N x s := by
    have h := negsum (fun a => f (a-s)*f a)
    have h' := shifted_sum s (fun a => f (a-s)*f a)
    simp only [add_sub_cancel_right] at h'
    change (∑ a : ZMod N,f (-(a+s))*f (-a))=∑ a,f a*f (a+s)
    simpa only [neg_add_rev,sub_eq_add_neg,add_comm] using h.trans h'.symm
  have d₁ : (∑ a : ZMod N,f (a+s)*f (-a)) = ∑ a : ZMod N,f a*f (s-a) := by
    simpa only [show ∀ a : ZMod N,s-(a+s) = -a from fun a => by abel] using
      shifted_sum s (fun a => f a*f (s-a))
  have d₂ : (∑ a : ZMod N,f (-(a+s))*f a) = ∑ a : ZMod N,f a*f (-s-a) := by
    exact sum_congr rfl fun a _ => by rw [mul_comm]; congr 2; abel
  change (∑ a : ZMod N,o (a+s)*o a)=_
  simp_rw [cross,sum_sub_distrib,sum_add_distrib]
  rw [c₁,c₂,d₁,d₂]
  dsimp only [f]
  ring

private theorem odd_translate_identity (N x : ℕ) [NeZero N] (s : ZMod N) :
    (1/4:ℝ)*∑ a : ZMod N,(bandOdd N x (a+s)-bandOdd N x a)^2 =
      bandCorr N x 0 - bandCorr N x s -
        (∑ a : ZMod N,bandResidue N x a*bandResidue N x (-a)) +
        ((∑ a : ZMod N,bandResidue N x a*bandResidue N x (s-a))+
        (∑ a : ZMod N,bandResidue N x a*bandResidue N x (-s-a)))/2 := by
  let f := bandResidue N x
  let o := bandOdd N x
  have negsum (g : ZMod N→ℝ) : ∑ a : ZMod N,g (-a) = ∑ a,g a := Equiv.sum_comp (Equiv.neg _) g
  have e (a : ZMod N) : (o (a+s)-o a)^2 = (o (a+s))^2 + (o a)^2 - 2*(o (a+s)*o a) := by ring
  have norm0 (a : ZMod N) : (o a)^2 = (f a)^2+(f (-a))^2-2*(f a*f (-a)) := by dsimp [o,f,bandOdd]; ring
  have c₀ : bandCorr N x 0 = ∑ a : ZMod N,(f a)^2 := by simp [bandCorr,f,pow_two]
  change (1/4:ℝ)*(∑ a : ZMod N,(o (a+s)-o a)^2)=_
  simp_rw [e,sum_sub_distrib,sum_add_distrib,←mul_sum]
  rw [shifted_sum s (fun a => (o a)^2)]
  have corr := odd_autocorrelation N x s
  change (∑ a : ZMod N,o (a+s)*o a)=_ at corr
  rw [corr]
  simp_rw [norm0,sum_sub_distrib,sum_add_distrib,←mul_sum]
  rw [negsum (fun a => (f a)^2),c₀]
  dsimp only [f]
  ring

theorem corr_le_zero_shift (N x : ℕ) [NeZero N] (s : ZMod N) : bandCorr N x s ≤ bandCorr N x 0 := by
  have h := sum_nonneg (s:=univ) (fun a _ => sq_nonneg (bandResidue N x (a+s)-bandResidue N x a))
  have ex (a : ZMod N) : (bandResidue N x (a+s)-bandResidue N x a)^2 =
      (bandResidue N x (a+s))^2+(bandResidue N x a)^2-2*(bandResidue N x (a+s)*bandResidue N x a) := by ring
  simp_rw [ex] at h
  rw [sum_sub_distrib,sum_add_distrib,←mul_sum] at h
  rw [shifted_sum s (fun a => bandResidue N x a^2)] at h
  have hc : (∑ a : ZMod N,bandResidue N x (a+s)*bandResidue N x a) = bandCorr N x s :=
    sum_congr rfl fun _ _ => mul_comm .. 
  rw [hc] at h
  simpa [bandCorr,pow_two] using (show bandCorr N x s ≤ ∑ a : ZMod N,(bandResidue N x a)^2 by linarith only [h])

theorem width_bound {N : ℕ} (hN : 100≤N) (l : (2:ℝ)≤Real.log N) :
    let H := ⌊(N:ℝ)/(Real.log N)^12⌋₊
    100*H≤N := by
  intro H
  have hn : 0<(N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hL : (100:ℝ)≤(Real.log N)^12 :=
    (by norm_num : (100:ℝ)≤2^12).trans (pow_le_pow_left₀ (by norm_num) l 12)
  have lpos : 0<Real.log N := by linarith only [l]
  have hu := (le_div_iff₀ (pow_pos lpos 12)).mp
      (Nat.floor_le (div_nonneg hn.le (pow_nonneg lpos.le 12)))
  exact_mod_cast (show 100*(H:ℝ)≤N by nlinarith only [hu,mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg (α:=ℝ) H)])

private theorem excess_at_shift {N x d : ℕ} [NeZero N] (hN : 100≤N) (hx : x=9*N/10)
    (hd : 10*d≤N) (plus : rep x N+(N:ℝ)/147456 < rep x (N+d))
    (minus : rep x N+(N:ℝ)/147456 < rep x (N-d)) :
    let s := (d:ZMod N)
    bandCorr N x 0-bandCorr N x s+(N:ℝ)/147456 <
      (1/4:ℝ)*∑ a : ZMod N,(bandOdd N x (a+s)-bandOdd N x a)^2 := by
  intro s
  have dh : d≤N := by omega
  have c₀ := band_convolution (N:=N) (x:=x) (m:=N) hx hN (by omega)
  have c₁ := band_convolution (N:=N) (x:=x) (m:=N+d) hx hN (by omega)
  have c₂ := band_convolution (N:=N) (x:=x) (m:=N-d) hx hN (by omega)
  simp only [ZMod.natCast_self,Nat.cast_add,zero_add,zero_sub,Nat.cast_sub dh] at c₀ c₁ c₂
  have eq := odd_translate_identity N x s
  dsimp only [s] at eq ⊢
  rw [c₀,c₁,c₂] at eq
  linarith only [eq,plus,minus]

/-- At both nearby arguments the correlation uses the very same vector on
ZMod N. After subtracting the full same-sign translation energy, its odd
part still gains a positive fixed multiple of N. -/
theorem eventually_odd_excess :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], frozenSmall N →
      let x := 9*N/10
      let H := ⌊(N:ℝ)/(Real.log N)^12⌋₊
      let good := fun s : ZMod N => bandCorr N x 0-bandCorr N x s+(N:ℝ)/147456 <
        (1/4:ℝ)*∑ a : ZMod N,(bandOdd N x (a+s)-bandOdd N x a)^2
      2*H ≤ 3*((range H).filter (fun j => good (2*(j+1):ℕ))).card := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_fixed_band_contrast,eventually_ge_atTop (100:ℕ),hl.eventually_ge_atTop 2]
    with N contrast hN hlog
  intro inst hf x H good
  have hs := width_bound hN hlog
  change 100*H≤N at hs
  refine (contrast hf).trans (Nat.mul_le_mul_left 3 (card_le_card ?_))
  intro j hj
  obtain ⟨jr,plus,minus⟩ := mem_filter.mp hj
  apply mem_filter.mpr ⟨jr,?_⟩
  have jl := mem_range.mp jr
  exact excess_at_shift hN rfl (by omega : 10*(2*(j+1))≤N) plus minus

/-- On one arithmetic progression, all nonzero differences out to k have
an odd squared-distance excess above the full unsigned correlation baseline. -/
theorem eventually_odd_progression :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], frozenSmall N →
      let x := 9*N/10
      let H := ⌊(N:ℝ)/(Real.log N)^12⌋₊
      let k := max 1 ⌊(Real.log N)^2⌋₊
      ∃ d : ℕ, 0<d ∧ k*d≤H ∧ ∀ j : ℕ, 0<j → j≤k →
        let s := ((2*(j*d):ℕ):ZMod N)
        bandCorr N x 0-bandCorr N x s+(N:ℝ)/147456 <
          (1/4:ℝ)*∑ a : ZMod N,(bandOdd N x (a+s)-bandOdd N x a)^2 := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_fixed_band_progression,eventually_ge_atTop (100:ℕ),hl.eventually_ge_atTop 2]
    with N prog hN hlN
  intro inst hf x H k
  obtain ⟨d,dp,dh,gap⟩ := prog hf
  refine ⟨d,dp,dh,?_⟩
  intro j jp jk
  have hs := width_bound hN hlN
  change 100*H≤N at hs
  have cap := (Nat.mul_le_mul_right d jk).trans dh
  exact excess_at_shift hN rfl (by omega : 10*(2*(j*d))≤N) (gap j jp jk).1 (gap j jp jk).2

end LiLiuBulkMass
#print axioms LiLiuBulkMass.band_convolution
#print axioms LiLiuBulkMass.corr_le_zero_shift
#print axioms LiLiuBulkMass.eventually_odd_excess
#print axioms LiLiuBulkMass.eventually_odd_progression
