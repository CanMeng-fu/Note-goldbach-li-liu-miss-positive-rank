import RemoteRaisedFactorColumn
import RemoteShortPrimeLogRange

noncomputable section
open Finset ArithmeticFunction ConditionalGoldbach

namespace LiLiuRemoteSelberg

def factorCap (Y : ℝ) (U p : ℕ) := ⌊Y/((p:ℝ)*U)⌋₊

def raisedColumnTail (R U V n : ℕ) := ∑ b∈n.divisors.filter (fun b => V<b),cutFactorColumn R U b n

theorem envelope_product_cap {N M p q : ℕ} {δ ρ h : ℝ} (hn : 1<N) (hδ : 0<δ)
    (hp : 0<p) (hq : 0<q) (hw : shiftWindowEnvelope N M δ ρ h p q≠0) :
    (p:ℝ)*q≤Real.exp ((2+δ)*Real.log N) := by
  let L := Real.log N
  have hL : 0<L := Real.log_pos (by exact_mod_cast hn)
  have hh := (mul_ne_zero_iff.mp hw).2
  have hy : logProduct L p q<2+δ := by
    by_contra! hc
    have h1 := productRamp_one (half_pos hδ) (show 2+δ/2+δ/2 ≤ logProduct L p q by linarith only [hc])
    exact hh (by change (if q≤M then 1 else 0)*(1-productRamp _ _ (logProduct L p q))=0; rw [h1]; ring)
  have he : Real.log p+Real.log q<(2+δ)*L := (div_lt_iff₀ hL).mp hy
  have hp' : (0:ℝ)<p := Nat.cast_pos.mpr hp
  have hq' : (0:ℝ)<q := Nat.cast_pos.mpr hq
  rw [←Real.log_mul hp'.ne' hq'.ne',←Real.exp_lt_exp,Real.exp_log (mul_pos hp' hq')] at he
  exact he.le

theorem factor_cap_product {p U b : ℕ} {Y : ℝ} (hp : 0<p) (hU : 0<U) (hb : b≤factorCap Y U p) (hY : 0≤Y) :
    (p:ℝ)*(U*b:ℕ)≤Y := by
  have hden : (0:ℝ)<p*U := by exact_mod_cast Nat.mul_pos hp hU
  have h := (le_div_iff₀ hden).mp ((Nat.cast_le.mpr hb).trans (Nat.floor_le (div_nonneg hY hden.le)))
  push_cast; linarith only [h]

theorem raised_column_tail_cap {p U n : ℕ} {Y : ℝ} (hp : 0<p) (hU : 0<U) (hn : 0<n) (hcap : (p:ℝ)*n≤Y)
    (R V : ℕ) :
    raisedColumnTail R U V n=∑ b∈Ioc V (factorCap Y U p),cutFactorColumn R U b n := by
  classical
  let S := n.divisors.filter (fun b => V<b)
  let E := Ioc V (factorCap Y U p)
  have leftzero (b : ℕ) (hb : b∈S) (he : b∉E) : cutFactorColumn R U b n=0 := by
    obtain ⟨hdiv,hbV⟩ := mem_filter.mp hb
    have hb' : 0<b := (Nat.zero_le V).trans_lt hbV
    have hd := (Nat.mem_divisors.mp hdiv).1
    by_cases ha : U<n/b
    · exfalso; apply he; refine mem_Ioc.mpr ⟨hbV,Nat.le_floor ?_⟩
      have hm := (Nat.mul_le_mul_right b ha.le).trans_eq (Nat.div_mul_cancel hd)
      have hh := mul_le_mul_of_nonneg_left (show ((U*b:ℕ):ℝ)≤n from Nat.cast_le.mpr hm) (Nat.cast_nonneg p)
      have hden : (0:ℝ)<p*U := by exact_mod_cast Nat.mul_pos hp hU
      apply (le_div_iff₀ hden).mpr
      push_cast at hh; linarith only [hh,hcap]
    · simp [cutFactorColumn,ha]
  have rightzero (b : ℕ) (hb : b∈E) (hs : b∉S) : cutFactorColumn R U b n=0 := by
    have hd : ¬b∣n := fun hd => hs (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd,hn.ne'⟩,(mem_Ioc.mp hb).1⟩)
    simp [cutFactorColumn,hd]
  change (∑ b∈S,_) = ∑ b∈E,_
  calc
    _ = ∑ b∈S∩E,cutFactorColumn R U b n := (sum_subset inter_subset_left (fun b hb hm =>
      leftzero b hb (fun he => hm (mem_inter.mpr ⟨hb,he⟩)))).symm
    _ = _ := sum_subset inter_subset_right (fun b hb hm =>
      rightzero b hb (fun hs => hm (mem_inter.mpr ⟨hs,hb⟩)))

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.envelope_product_cap
#print axioms LiLiuRemoteSelberg.raised_column_tail_cap
