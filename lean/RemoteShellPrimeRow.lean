import RemoteSmoothPrimeRow
import Mathlib.NumberTheory.Harmonic.Bounds

noncomputable section
open Finset ConditionalGoldbach

namespace LiLiuRemoteSelberg

/-- Every prime in the j-th conductor interval is compared with the same
smooth row at jN. The reciprocal j is summable on each residue up to a logarithm. -/
theorem shell_prime_row_error {N J n r : ℕ} (hN : 0<N) (hJ : 0<J) (hn : J≤n/N)
    {X σ T B : ℝ} (hX : 1≤Real.log X) (hσ : 0≤σ) (hσ' : σ≤1) (hT : 0≤T) (hB : 1≤B)
    (t : Fin r → ℝ) (ht : ∀ i, |t i|≤T) (z : EuclideanSpace ℂ (Fin r)) (hbn : Real.log n≤B) :
    let j := n/N
    ‖smoothPrimeRow X σ t z n - smoothPrimeRow X σ t z (j*N)‖ ≤
      (16*(1+T)*B*(r:ℝ)*‖z‖/(Real.sqrt N*Real.sqrt J))*(1/(j:ℝ)) := by
  intro j
  have hj : 0<j := hJ.trans_le hn
  have hb : 0<j*N := Nat.mul_pos hj hN
  have hnm : j*N≤n := Nat.div_mul_le_self .. 
  have hjr : 0<(j:ℝ) := Nat.cast_pos.mpr hj
  have hNr : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  have hnm' := Real.log_le_log (Nat.cast_pos.mpr hb) (Nat.cast_le.mpr hnm)
  have hl : |Real.log n-Real.log (j*N:ℕ)| ≤ 1/(j:ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hnm'),←Real.log_div (Nat.cast_ne_zero.mpr (hb.trans_le hnm).ne') (Nat.cast_ne_zero.mpr hb.ne')]
    apply (Real.log_le_sub_one_of_pos (div_pos (Nat.cast_pos.mpr (hb.trans_le hnm)) (Nat.cast_pos.mpr hb))).trans
    rw [Nat.cast_mul]
    have hlt : n<(j+1)*N := (Nat.lt_mul_div_succ n hN).trans_eq (Nat.mul_comm ..)
    have hnr : (n:ℝ)≤((j:ℝ)+1)*N := by exact_mod_cast hlt.le
    apply (sub_le_iff_le_add).mpr
    apply (div_le_iff₀ (mul_pos hjr hNr)).mpr
    exact hnr.trans_eq (by field_simp; ring)
  let C := 16*(1+T)*B*(r:ℝ)*‖z‖
  have hC : 0≤C := by dsimp only [C]; positivity [zero_lt_one.trans_le hB]
  have hh := smoothPrimeRow_log_lipschitz_of_log hX hσ hσ' hT hB t ht z hb (hb.trans_le hnm)
    (hnm.trans (by omega)) (hnm'.trans hbn) hbn
  apply hh.trans
  rw [Nat.cast_mul,Real.sqrt_mul (Nat.cast_nonneg j)]
  change C*_/(Real.sqrt j*Real.sqrt N) ≤ _
  calc
    _ ≤ C*(1/(j:ℝ))/(Real.sqrt J*Real.sqrt N) := by
      gcongr
      simpa only [Nat.cast_mul] using hl
    _ = _ := by dsimp only [C]; ring

/-- Fixed-residue injectivity of n ↦ floor(n/N) converts the entrywise bound
into a residue-row bound independent of how many integers were selected. -/
theorem residue_shell_error_sum {N J M : ℕ} [NeZero N] (S : Finset ℕ)
    (hJ : 0<J) (hS : ∀ n∈S, J≤n/N ∧ n≤M) (a : ZMod N) (e : ℕ→ℂ) {C : ℝ} (hC : 0≤C)
    (hrow : ∀ n∈S, ‖e n‖≤C*(1/((n/N:ℕ):ℝ))) :
    ‖∑ n∈S, if (n:ZMod N)=a then e n else 0‖≤C*(1+Real.log M) := by
  classical
  let E : Finset ℕ := S.filter (fun n : ℕ => (n:ZMod N)=a)
  let q (n : ℕ) := n/N
  have hinj : Set.InjOn q (E:Set ℕ) := by
    intro x hx y hy hq
    have hm := (ZMod.natCast_eq_natCast_iff' x y N).mp ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)
    calc
      x = x%N+N*q x := (Nat.mod_add_div ..).symm
      _ = y%N+N*q y := by rw [hm,hq]
      _ = y := Nat.mod_add_div ..
  have hsub : E.image q ⊆ Icc 1 M := by
    intro k hk
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hk
    have hh := hS n (mem_filter.mp hn).1
    exact mem_Icc.mpr ⟨hJ.trans_le hh.1,(Nat.div_le_self ..).trans hh.2⟩
  rw [←sum_filter]
  apply (norm_sum_le ..).trans ((sum_le_sum (fun n hn => hrow n (mem_filter.mp hn).1)).trans ?_)
  change (∑ n∈E, C*(1/((q n):ℝ))) ≤ _
  rw [←mul_sum,←sum_image (f:=fun k : ℕ => 1/(k:ℝ)) hinj]
  apply mul_le_mul_of_nonneg_left _ hC
  apply (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
  simpa only [one_div,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log M

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.shell_prime_row_error
#print axioms LiLiuRemoteSelberg.residue_shell_error_sum
