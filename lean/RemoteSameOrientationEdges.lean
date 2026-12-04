import RemoteEdgeDeterminantMass
import RemoteOffHeightExpansion
import RemoteReflectedPrimeError

noncomputable section
open Finset ConditionalGoldbach
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

def parallelEdgeBand (N T : ℕ) (i j : ℕ×ℕ) : Prop :=
  ((i.2:ZMod N)*j.1=(j.2:ZMod N)*i.1) ∧ abs (slopeDet i j)≤(T:ℤ)*N ∧
  i.2*j.1 ≤ 2*(j.2*i.1) ∧ j.2*i.1 ≤ 2*(i.2*j.1)

noncomputable instance (N T : ℕ) : DecidableRel (parallelEdgeBand N T) := Classical.decRel _

private theorem four_amplitude_denominator {p q u v : ℕ} (h : q*u≤2*(v*p)) :
    (q:ℝ)*u ≤ 2*((Real.sqrt p*Real.sqrt q)*(Real.sqrt u*Real.sqrt v)) := by
  have hc : (q:ℝ)*u ≤ 2*((v:ℝ)*p) := by exact_mod_cast h
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  simp only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  have ha := mul_le_mul_of_nonneg_right hc (show 0≤(q:ℝ)*u by positivity)
  have hb : 0≤(v:ℝ)*p*((q:ℝ)*u) := by positivity
  nlinarith only [ha,hb]

theorem off_height_pair_bound {N M r : ℕ} {D σ : ℝ} (hX : 1<Real.exp (D*Real.log N)) (hσ : 0≤σ)
    (t : Fin r → ℝ) (z : EuclideanSpace ℂ (Fin r)) (w : ℕ → ℕ → ℝ) (hw : ∀ p q,|w p q|≤1)
    {i j : ℕ×ℕ} (hi : invertibleResidueEdge N M i) (hj : invertibleResidueEdge N M j)
    (h : i.2*j.1 ≤ 2*(j.2*i.1)) :
    ‖offHeightCoeff N D σ t z w i‖*‖offHeightCoeff N D σ t z w j‖ ≤
      (2*((r:ℝ)*‖z‖*Real.log M)^4)*((1/(i.2:ℝ))*(1/(j.1:ℝ))) := by
  let Z := (r:ℝ)*‖z‖*Real.log M
  let den (e : ℕ×ℕ) := Real.sqrt e.1*Real.sqrt e.2
  have hZ : 0≤Z := by dsimp only [Z]; positivity [Real.log_natCast_nonneg M]
  have hp (e : ℕ×ℕ) (he : invertibleResidueEdge N M e) : 0<den e := mul_pos
    (Real.sqrt_pos.mpr (Nat.cast_pos.mpr he.1)) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr he.2.2.1))
  have hc (e : ℕ×ℕ) (he : invertibleResidueEdge N M e) : ‖offHeightCoeff N D σ t z w e‖ ≤ Z^2/den e := by
    obtain ⟨ha,haM,hb,hbM,hne,_⟩ := he
    have hsign : ‖residueSign N e.1 e.2‖≤1 := by unfold residueSign; split_ifs <;> norm_num
    rw [offHeightCoeff,ite_eq_left hne,norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_conj]
    apply (mul_le_of_le_one_right (by positivity) (hw ..)).trans
    apply (mul_le_of_le_one_right (by positivity) hsign).trans
    have h₁ := short_row_norm hX hσ t z (Real.log_le_log (Nat.cast_pos.mpr ha) (Nat.cast_le.mpr haM))
    have h₂ := short_row_norm hX hσ t z (Real.log_le_log (Nat.cast_pos.mpr hb) (Nat.cast_le.mpr hbM))
    exact (mul_le_mul h₁ h₂ (norm_nonneg _) (div_nonneg hZ (Real.sqrt_nonneg _))).trans_eq (by rw [div_mul_div_comm,sq])
  apply (mul_le_mul (hc i hi) (hc j hj) (norm_nonneg _) (div_nonneg (sq_nonneg _) (hp i hi).le)).trans
  have hcross : 0<(i.2:ℝ)*j.1 := mul_pos (Nat.cast_pos.mpr hi.2.2.1) (Nat.cast_pos.mpr hj.1)
  have hden : (i.2:ℝ)*j.1 ≤ 2*(den i*den j) := four_amplitude_denominator h
  change _ ≤ (2*Z^4)*((1/(i.2:ℝ))*(1/(j.1:ℝ)))
  rw [div_mul_div_comm,div_mul_div_comm,one_mul,mul_one_div,div_le_div_iff₀ (mul_pos (hp i hi) (hp j hj)) hcross]
  linarith only [mul_le_mul_of_nonneg_left hden (pow_nonneg hZ 4)]

theorem parallel_edge_mass {N M r : ℕ} [NeZero N] (he : Even N) (hN : 4≤N) (hM : N≤M)
    {D σ : ℝ} (hX : 1<Real.exp (D*Real.log N)) (hσ : 0≤σ) {g : ℕ} (hg : 0<g) (T : ℕ)
    (S : Finset (ℕ×ℕ)) (hS : ∀ e∈S, invertibleResidueEdge N M e)
    (t : Fin r → ℝ) (z : EuclideanSpace ℂ (Fin r)) (w : ℕ → ℕ → ℝ) (hw : ∀ p q,|w p q|≤1) :
    let b := offHeightCoeff N D σ t z w
    (∑ i∈S,∑ j∈S, if parallelEdgeBand g T i j then ‖b i‖*‖b j‖ else 0) ≤
      48*(2*(T:ℝ)+1)*((r:ℝ)*‖z‖*Real.log M)^4*(1+Real.log M)^3/(N:ℝ) := by
  intro b
  have hs (i j : ℕ×ℕ) (h : parallelEdgeBand g T i j) : parallelEdgeBand g T j i := by
    have heq : slopeDet j i = -slopeDet i j := by dsimp only [slopeDet]; ring
    exact ⟨h.1.symm,by simpa only [heq,abs_neg] using h.2.1,h.2.2.2,h.2.2.1⟩
  have hd (i j : ℕ×ℕ) (h : parallelEdgeBand g T i j) : ∃ b : ℤ, abs b≤(T:ℤ) ∧ slopeDet i j=b*g := by
    have hh : ((slopeDet i j:ℤ):ZMod g)=0 := by dsimp only [slopeDet]; push_cast; exact sub_eq_zero.mpr h.1
    obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh
    have hn : 0<(g:ℤ) := by exact_mod_cast hg
    have hbound := h.2.1
    rw [hb,abs_mul,abs_of_pos hn,mul_comm (g:ℤ)] at hbound
    exact ⟨b,(mul_le_mul_iff_left₀ hn).mp hbound,hb.trans (mul_comm ..)⟩
  have hu := residue_edge_det_mass he hN hM S hS hg T (parallelEdgeBand g T)
    (fun i j => ‖b i‖*‖b j‖) (show 0≤2*((r:ℝ)*‖z‖*Real.log M)^4 by positivity)
    (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun _ _ => mul_comm ..)
    hs (fun i _ j _ hp => hd i j hp)
    (fun i hi j hj hp => off_height_pair_bound hX hσ t z w hw (hS i hi) (hS j hj) hp.2.2.1)
  exact hu.trans_eq (by ring)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.off_height_pair_bound
#print axioms LiLiuRemoteSelberg.parallel_edge_mass
