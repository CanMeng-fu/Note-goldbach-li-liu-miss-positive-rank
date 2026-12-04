import RemoteTentReflection
import Mathlib.NumberTheory.LSeries.WeakPNT

noncomputable section
open Finset Filter
open scoped Topology
namespace LiLiuRemotePrefix

private def classPrime (N : ℕ) (v : ZMod N) (p : ℕ) :=
  if p.Prime ∧ (p:ZMod N)=v then Real.log p else 0

private def classPrefix (N : ℕ) (v : ZMod N) (m : ℕ) := ∑ p∈Ioc 0 m,classPrime N v p

private theorem class_nonneg {N : ℕ} (v : ZMod N) (p : ℕ) : 0 ≤ classPrime N v p := by
  unfold classPrime
  split_ifs with hp
  · exact Real.log_nonneg (by exact_mod_cast hp.1.one_le)
  · exact le_rfl

/-- The restriction to invertible residues absorbs the coprimality test
even when the integer samples coincide with a divisor of the modulus. -/
private theorem class_row {N A h n : ℕ} [NeZero N] (a : Fin n) {v : ZMod N} (hv : IsUnit v) :
    tentPrimeResidue N A h n a v =
      ∑ i∈range (n*(2*h)),tentWeight h n a i*classPrime N v (A+i) := by
  apply sum_congr rfl
  intro i _
  by_cases hp : (A+i).Prime ∧ ((A+i:ℕ):ZMod N)=v
  · have hc := (ZMod.isUnit_iff_coprime (A+i) N).mp (hp.2 ▸ hv)
    simp only [classPrime,ite_eq_left hp,ite_eq_left (And.intro hc hp)]
  · simp only [classPrime,ite_eq_right hp,mul_zero]
    exact ite_eq_right (fun h => hp h.2)

private theorem class_dilates {N : ℕ} [NeZero N] {v : ZMod N} (hv : IsUnit v) (c : ℕ) (hc : 0<c) :
    Tendsto (fun l : ℕ => classPrefix N v (c*l)/(l:ℝ)) atTop (𝓝 ((c:ℝ)/(N.totient:ℝ))) := by
  have hv' : v.val.Coprime N := (ZMod.isUnit_iff_coprime v.val N).mp (by simpa only [ZMod.natCast_zmod_val] using hv)
  have hm : Tendsto (fun l : ℕ => c*l) atTop atTop :=
    tendsto_atTop_mono (fun l => Nat.le_mul_of_pos_left l hc) tendsto_id
  have ht := (Chebyshev.tendsto_sum_log_prime_modEq_div_atTop hv').comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hm)
  have hn := ht.mul_const (c:ℝ)
  have he (p : ℕ) : (p:ZMod N)=v ↔ p ≡ v.val [MOD N] := by
    rw [←ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val]
  rw [←div_eq_inv_mul] at hn
  apply hn.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with l hl
  change ((∑ p∈(Ioc 0 ⌊((c*l:ℕ):ℝ)⌋₊).filter _,Real.log p)/((c*l:ℕ):ℝ))*(c:ℝ)=_
  rw [Nat.floor_natCast]
  simp only [classPrefix,classPrime,he,sum_filter,Nat.cast_mul]
  field_simp

/-- Beyond a cutoff depending on the modulus and block count, each unit
class supplies substantially more than the crude unsigned mass floor.
Thus the reflected term by itself eventually exceeds that floor. -/
theorem eventually_reflection_exceeds_core {N n : ℕ} [NeZero N] (hn : 0<n) :
    ∀ᶠ l : ℕ in atTop, let A := 4*n*l
      let U := tentPrimeResidue N A (2*l) n
      (n:ℝ)*(l:ℝ)^4 < (N.totient:ℝ)*(∑ a : Fin n,∑ v : ZMod N,U a v*U a (-v)) := by
  classical
  have hp : 0<(N.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos N))
  have lower (a : Fin n) (v : (ZMod N)ˣ) :
      ∀ᶠ l : ℕ in atTop, (3/2:ℝ)*(l:ℝ)^2/(N.totient:ℝ) ≤ tentPrimeResidue N (4*n*l) (2*l) n a v := by
    let c := 4*n+4*a.val+1
    have hc : 0<c := by dsimp only [c]; omega
    have H := (class_dilates v.isUnit (c+2) (by omega)).sub (class_dilates v.isUnit c hc)
    have hlim : (3/2:ℝ)/(N.totient:ℝ) < ((c+2:ℕ):ℝ)/N.totient-(c:ℝ)/N.totient := by
      rw [←sub_div]
      push_cast
      apply div_lt_div_of_pos_right _ hp
      linarith
    filter_upwards [H.eventually (lt_mem_nhds hlim),eventually_ge_atTop (1:ℕ)] with l h lpos
    have hl : 0<(l:ℝ) := by exact_mod_cast lpos
    change _ < classPrefix N v ((c+2)*l)/(l:ℝ)-classPrefix N v (c*l)/(l:ℝ) at h
    rw [←sub_div,lt_div_iff₀ hl] at h
    have hI := sum_Ioc_consecutive (classPrime N v) (Nat.zero_le (c*l))
      (Nat.mul_le_mul_right l (by omega : c ≤ c+2))
    change classPrefix N v (c*l)+_ = classPrefix N v ((c+2)*l) at hI
    have hc1 : 4*n*l+a.val*(2*(2*l))+l=c*l := by dsimp only [c]; ring
    have hc2 : 4*n*l+a.val*(2*(2*l))+3*l=(c+2)*l := by dsimp only [c]; ring
    rw [class_row a v.isUnit]
    have hw := weighted_core_lower (A:=4*n*l) lpos a (classPrime N v) (class_nonneg (N:=N) (v:ZMod N))
    dsimp only at hw
    rw [hc1,hc2] at hw
    have hh : (3/2:ℝ)/N.totient*l ≤ ∑ p∈Ioc (c*l) ((c+2)*l),classPrime N v p := by linarith only [h,hI]
    exact (show (3/2:ℝ)*(l:ℝ)^2/N.totient=(l:ℝ)*((3/2:ℝ)/N.totient*l) by ring).le.trans
      ((mul_le_mul_of_nonneg_left hh hl.le).trans hw)
  have all : ∀ᶠ l : ℕ in atTop, ∀ (a : Fin n) (v : (ZMod N)ˣ),
       (3/2:ℝ)*(l:ℝ)^2/(N.totient:ℝ) ≤ tentPrimeResidue N (4*n*l) (2*l) n a v := by
    simp only [eventually_all]
    exact lower
  filter_upwards [all,eventually_ge_atTop (1:ℕ)] with l h hl
  intro A U
  let B := (3/2:ℝ)*(l:ℝ)^2/(N.totient:ℝ)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have row (a : Fin n) : (N.totient:ℝ)*B^2 ≤ ∑ v : ZMod N,U a v*U a (-v) := by
    let f (v : (ZMod N)ˣ) : ZMod N := v
    have full : ∑ v : (ZMod N)ˣ,U a (f v)*U a (-(f v)) = ∑ v : ZMod N,U a v*U a (-v) := by
      apply Fintype.sum_of_injective f Units.val_injective
      · intro v hv
        have hu : ¬IsUnit v := fun hh => hv ⟨hh.unit,hh.unit_spec⟩
        simp only [U,tent_prime_off_units a hu,zero_mul]
      · intro i; rfl
    rw [←full]
    have ss := sum_le_sum (s:=univ) (fun v _ =>
      mul_le_mul (h a v) (h a (-v)) hB (hB.trans (h a v)))
    simpa only [sum_const,card_univ,ZMod.card_units_eq_totient,nsmul_eq_mul,B,f,U,A,Units.val_neg,←sq] using ss
  have ss := sum_le_sum (s:=univ) (fun a _ => row a)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at ss
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left ss hp.le)
  dsimp only [B]
  field_simp
  nlinarith only [show 0<(n:ℝ)*((l:ℝ)^4) by positivity]

end LiLiuRemotePrefix
#print axioms LiLiuRemotePrefix.eventually_reflection_exceeds_core
