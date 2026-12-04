import RemotePrimeOverlapScale
import RemoteShiftedModelGain

noncomputable section
open Finset Filter MeasureTheory ConditionalGoldbach LiLiuRemoteReflection LiLiuRemoteRiesz
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)
open scoped Topology ComplexConjugate

namespace LiLiuRemoteSelberg

private theorem sum_prod_bound {ι : Type*} (S : Finset ι) (a b w : ι→ℂ) (hw : ∀ n∈S, ‖w n‖≤1) :
    ‖∑ n ∈ S,a n*conj (b n)*w n‖ ≤ ((∑ n ∈ S, ‖a n‖^2)+(∑ n ∈ S, ‖b n‖^2))/2 := by
  apply (norm_sum_le ..).trans
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  rw [sum_mul,←sum_add_distrib]
  apply sum_le_sum fun n hn => ?_
  simp only [norm_mul,Complex.norm_conj]
  have h := mul_le_mul_of_nonneg_left (hw n hn) (mul_nonneg (norm_nonneg (a n)) (norm_nonneg (b n)))
  nlinarith only [h,sq_nonneg (‖a n‖-‖b n‖)]

theorem edge_pair_bound {N : ℕ} [NeZero N] (he : Even N) (hN : 4≤N)
    (S : Finset ℕ) (a b : ℕ→ℂ) :
    let sample := fun (f : ℕ → ℂ) => oddSample (fun χ : Character N => ∑ n ∈ S, f n*χ n)
    ‖∑ p,∑ q, residueEdge (N:=N) S a b p q‖ ≤
      (‖sample a‖^2+‖sample b‖^2+(∑ n ∈ S, ‖a n‖^2)+(∑ n ∈ S, ‖b n‖^2))/2 := by
  classical
  intro sample
  let F (n m : ℕ) := a n * conj (b m) * residueSign N n m
  let g (f : ℕ → ℂ) (χ : Character N) := ∑ n ∈ S,f n*χ n
  let q := 2/(N.totient:ℝ)
  have hq : 0≤q := by dsimp [q]; positivity
  have ha (f : ℕ → ℂ) : ‖sample f‖^2=q*∑ χ ∈ oddCharacters N, ‖g f χ‖^2 := oddSample_norm_sq _
  have hprod := sum_prod_bound (oddCharacters N) (g a) (g b) (fun _ => 1) (by simp)
  simp only [mul_one] at hprod
  have hfull : ‖∑ n ∈ S,∑ m ∈ S,F n m‖ ≤ (‖sample a‖^2+‖sample b‖^2)/2 := by
    rw [show (∑ n ∈ S, ∑ m ∈ S,F n m) = ((q:ℂ)*∑ χ ∈ oddCharacters N, g a χ*conj (g b χ)) by
      simpa only [q,Complex.ofReal_div,Complex.ofReal_ofNat,Complex.ofReal_natCast]
        using (odd_character_gram_residues N he hN S a b).symm]
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hq,ha,ha]
    linarith only [mul_le_mul_of_nonneg_left hprod hq]
  have hd : ‖∑ n ∈ S,F n n‖ ≤ ((∑ n ∈ S, ‖a n‖^2)+(∑ n ∈ S, ‖b n‖^2))/2 :=
    sum_prod_bound S a b (fun n => residueSign N n n) (by intro n _; unfold residueSign; split_ifs <;> norm_num)
  have hall : (∑ p : ↥S,∑ q : ↥S,F p q) = ∑ n ∈ S,∑ m ∈ S,F n m := by
    calc
      _ = ∑ p : ↥S,∑ m ∈ S,F p m := sum_congr rfl fun p _ => sum_coe_sort S (F p.val)
      _ = _ := sum_coe_sort S (fun n => ∑ m ∈ S,F n m)
  have hsplit : (∑ p,∑ q, residueEdge (N:=N) S a b p q) =
      (∑ n ∈ S,∑ m ∈ S,F n m) - ∑ n ∈ S,F n n := by
    rw [←hall,←sum_coe_sort S (fun n => F n n),←sum_sub_distrib]
    apply sum_congr rfl fun p _ => ?_
    calc
      _ = ∑ q : ↥S,(F p q - (if q=p then F p q else 0)) := by
        apply sum_congr rfl fun q _ => ?_
        by_cases h : p=q <;> simp [residueEdge,F,h,Ne.symm]
      _ = _ := by simp [sum_sub_distrib]
  rw [hsplit]
  linarith only [norm_sub_le (∑ n ∈ S,∑ m ∈ S,F n m) (∑ n ∈ S,F n n),hfull,hd]

/-- Pointwise cancellation of the signed four-distinct-prime sum on the
actual logarithmic height range, for every eligible modulus under local GRH. -/
theorem eventually_four_prime_entry_bound {D c K : ℝ} (hD : 1≤D) (hc : 0<c) (hK : 0≤K) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → GRH N →
      let L := Real.log N
      let X := Real.exp (D*L)
      ∀ t v : ℝ, |t|≤K*L → |v|≤K*L →
        |edgeDisjoint (edgeEntry N ⌊X⌋₊ X (line (c/L) t) (line (c/L) v))| ≤ C*L^4 := by
  obtain ⟨B,hB,hcol⟩ := eventually_large_column_norm hD hc hK
  let Q := B^2+2*D^2
  have hQ : 0<Q := by dsimp [Q]; positivity
  refine ⟨Q^2+1,by positivity,?_⟩
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hcol,eventually_edges_overlap_small hD hc hK zero_lt_one,hl.eventually_ge_atTop 1,
    eventually_ge_atTop (4:ℕ)] with N hb ho hl1 hn
  intro inst he hg L X t v ht hv
  let M := ⌊X⌋₊
  let S := largePrimeVertices N M
  let s (y : ℝ) := line (c/L) y
  let a (y : ℝ) := longColumnCoeff X (s y)
  let A := edgeEntry N M X (s t) (s v)
  change 1≤L at hl1
  have hL := zero_lt_one.trans_le hl1
  have hX : 1<X := Real.one_lt_exp_iff.mpr (mul_pos (by linarith) hL)
  have hM : 1≤M := (Nat.one_le_floor_iff X).mpr hX.le
  have hlog : Real.log M ≤ D*L := by
    simpa only [X,Real.log_exp] using Real.log_le_log (by exact_mod_cast hM : (0:ℝ)<M)
      (Nat.floor_le (by linarith : 0≤X))
  have hsq (y : ℝ) : (∑ n ∈ S, ‖a y n‖^2) ≤ 2*(D*L)^2 := by
    have hr : (s y).re = c/L := by simp [s,line]
    exact (vertex_square_sum (N:=N) hM hX (hr.symm ▸ (div_pos hc hL).le)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_natCast_nonneg M) hlog 2) (by norm_num))
  have hsample (y : ℝ) (hy : |y|≤K*L) :
      ‖oddSample (fun χ : Character N => ∑ n ∈ S,a y n*χ n)‖^2 ≤ (B*L)^2 := by
    rw [show oddSample (fun χ : Character N => ∑ n ∈ S,a y n*χ n) = _ from oddSample_vertices (N:=N) D (s y),norm_neg]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb inst he hg y hy) 2
  have hpair := edge_pair_bound he hn S (a t) (a v)
  dsimp only at hpair
  have hsum : ‖∑ p,∑ q,A p q‖ ≤ Q*L^2 := by
    dsimp only [A]
    rw [edgeEntry_eq_residueEdge]
    dsimp only [Q]
    linarith only [hpair,hsample t ht,hsample v hv,hsq t,hsq v]
  have hnrm := pow_le_pow_left₀ (norm_nonneg _) hsum 2
  have hdiag (p) : A p p=0 := by simp [A,edgeEntry]
  have htot := edge_total_eq_disjoint_add_overlap A hdiag
  have hover := abs_le.mp (ho inst he hg t v ht hv)
  change -(1*L^2) ≤ edgeOverlap A ∧ edgeOverlap A ≤ 1*L^2 at hover
  have h4 : L^2≤L^4 := by simpa [←pow_mul] using (le_self_pow₀ (one_le_pow₀ hl1 : 1≤L^2) (by decide : 2≠0))
  change |edgeDisjoint A| ≤ (Q^2+1)*L^4
  have hpos := sq_nonneg ‖∑ p,∑ q,A p q‖
  have hp := mul_nonneg (sq_nonneg Q) (pow_nonneg hL.le 4)
  apply abs_le.mpr
  constructor
  · linarith only [htot,hpos,hover.2,h4,hp]
  · linarith only [htot,hnrm,hover.1,h4]

/-- With the same short square of heights and all the same grid entries as
the frozen criterion, the signed correlation saves the full power growth of
the positive subsum. The present upper bound is quadratic in the grid size. -/
theorem eventually_four_prime_grid_bound {D c K : ℝ} (hD : 1≤D) (hc : 0<c) (hK : 0<K) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → GRH N →
      let L := Real.log N
      let X := Real.exp (D*L)
      let T := K*L
      ∀ r : ℕ, (r:ℝ)≤2*L^2 →
        |∑ i : Fin r, ∑ j : Fin r, ∫ u in (0:ℝ)..T, ∫ v in (0:ℝ)..T,
          edgeDisjoint (edgeEntry N ⌊X⌋₊ X (shiftPoint c L (u-v) i) (shiftPoint c L (u-v) j))| ≤
            C*(r:ℝ)^2*L^4*T^2 := by
  obtain ⟨C,hC,hh⟩ := eventually_four_prime_entry_bound hD hc
    (show 0≤4*Real.pi*c+K by positivity)
  refine ⟨C,hC,?_⟩
  filter_upwards [hh,eventually_ge_atTop (2:ℕ)] with N h hn
  intro inst he hg L X T r hr
  have hL : 0<L := Real.log_pos (by exact_mod_cast hn)
  let f (i j : Fin r) (v : ℝ) := edgeDisjoint (edgeEntry N ⌊X⌋₊ X (shiftPoint c L v i) (shiftPoint c L v j))
  have hf (i j : Fin r) (v : ℝ) (hv : |v|≤T) : |f i j v|≤C*L^4 :=
    h inst he hg _ _ (shift_height_bound hc hL hr hv i) (shift_height_bound hc hL hr hv j)
  exact (height_sum_abs_bound f (mul_pos hK hL).le hf).trans_eq (by ring)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_four_prime_entry_bound
#print axioms LiLiuRemoteSelberg.eventually_four_prime_grid_bound
