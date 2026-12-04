import FrozenTentCorrelations

noncomputable section
open Finset Filter Matrix
open Conjectures.Goldbach.ShiftPairSieve.Foundation CentralSelberg
open scoped Topology
namespace LiLiuRemotePrefix

/-- A trace bound at the actual squared prime-power margin. It can
be applied either to coordinates or directly to Gram eigenvalues. -/
theorem eventually_tent_trace_price_real :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Even N → ∀ b : ℕ, 0<b →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      let n := 4*k
      let h := 2*(b*N)
      let A := 4*n*(b*N)
      let d := 16*n*b
      let E : Matrix (ZMod N) (Fin n) ℝ := fun v a => primeContrastRow N A h n a v
      ∀ (s c : ℝ), 0 ≤ s → 0 ≤ c → s*(c*(((2*h:ℕ):ℝ)*variancePrice N d k)) ≤ (Eᴴ*E).trace →
        200704*c*s ≤ 256*(k:ℝ)+268624*(b:ℝ) := by
  classical
  obtain ⟨L₀,hsieve⟩ := twice_prime_tent_sieved_trace
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop (max L₀ 2),hlog.eventually_ge_atTop 1000] with N hN hlogN
  intro inst he b hb k n h A d E s c hs hc hsum
  let L := n*(2*h)
  let M := d*N
  let σ := ConditionalGoldbach.singularSeries N
  have hk : 0<k := lt_of_lt_of_le (by decide : 0<1) (le_max_left ..)
  have hn : 0<n := by dsimp only [n]; omega
  have hNp := NeZero.pos N
  have hh : 0<h := by dsimp only [h]; positivity
  have hL : 0<L := Nat.mul_pos hn (by omega)
  have hM : M=4*L := by dsimp only [M,L,d,h]; ring
  have hA : A=L := by dsimp only [A,L,h]; ring
  have hNL : N ≤ L := by
    have h1 := Nat.le_mul_of_pos_left N hb
    have h2 := Nat.le_mul_of_pos_left (2*h) hn
    dsimp only [L,h] at *; omega
  have hloglo : 1000 ≤ Real.log (N:ℝ) := hlogN
  have hlogL : 1000 ≤ Real.log (L:ℝ) := hloglo.trans (Real.log_le_log (by positivity) (by exact_mod_cast hNL))
  have hlog4 : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ)=2^2 by norm_num, Real.log_pow]; norm_num1; linarith only [Real.log_two_lt_d9]
  have h4pos := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)
  have hML : Real.log (M:ℝ)=Real.log 4+Real.log (L:ℝ) := by
    rw [hM,Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)]
  have hratio : (Real.log M)^2/(Real.log L)^2 ≤ (101/100:ℝ)^2 := by
    apply (div_le_iff₀ (sq_pos_of_pos (by linarith only [hlogL]))).mpr
    rw [←mul_pow]
    exact pow_le_pow_left₀ (by linarith only [hML,h4pos,hlogL])
      (by linarith only [hML,hlog4,hlogL]) 2
  have hn' : (n:ℝ)=4*(k:ℝ) := by simp [n]
  have hMN : M=64*k*b*N := by dsimp only [M,d,n]; ring
  have hkr : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hklog : Real.log N ≤ 2*(k:ℝ) := by
    have hfl := Nat.lt_floor_add_one ((Real.log N)^2)
    have hc : (⌊(Real.log N)^2⌋₊:ℝ) ≤ k := Nat.cast_le.mpr (le_max_right ..)
    nlinarith only [hfl,hc,hkr,mul_nonneg (show 0 ≤ Real.log N by linarith) (show 0 ≤ Real.log N-1 by linarith)]
  have hlogM : Real.log M ≤ 8*(k:ℝ)+(b:ℝ) := by
    rw [hMN,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    have hlog64 : Real.log 64 ≤ 6 := by
      rw [show (64:ℝ)=2^6 by norm_num,Real.log_pow]; norm_num1; linarith only [Real.log_two_lt_d9]
    linarith only [hlog64,Real.log_le_sub_one_of_pos (show 0<(k:ℝ) by positivity),
      Real.log_le_sub_one_of_pos (show 0<(b:ℝ) by positivity),hklog,hkr]
  have hlogM0 : 0≤Real.log M := by linarith only [hML,h4pos,hlogL]
  have hsg : 1 ≤ σ := singular_series_ge_one N
  have hsing := singular_one_le N
  have hS : singular N ≤ σ := by
    change _ ≤ ConditionalGoldbach.singularSeries N
    rw [singular_split]
    apply le_mul_of_one_le_left (zero_le_one.trans hsing)
    linarith only [twin_product_ge_half]
  have hdiagscale : 4*Real.log M*Real.log 4 ≤ (64*(k:ℝ)+8*(b:ℝ))*σ := by
    have hh := mul_le_mul hlogM hlog4 h4pos (by positivity)
    nlinarith only [hh, mul_le_mul_of_nonneg_left hsg (by positivity : 0 ≤ 64*(k:ℝ)+8*(b:ℝ))]
  have hint : 2*h/N=4*b := by
    rw [show 2*h=4*b*N by dsimp only [h]; ring,Nat.mul_div_cancel _ hNp]
  let V := (h:ℝ)^2*(L:ℝ)
  have hpV : 0<V := by dsimp only [V]; positivity
  have hup := hsieve he hh (by rw [hA,hM]; change L+L≤4*L; omega : A+n*(2*h) ≤ M)
    (show L₀ ≤ L from (le_max_left _ _).trans (hN.trans hNL))
  change 2*(∑ a : Fin n,∑ v : ZMod N,primeContrastRow N A h n a v^2) ≤ _ at hup
  have hupper : 2*(∑ a : Fin n,∑ v : ZMod N,primeContrastRow N A h n a v^2) ≤ V*((64*(k:ℝ)+67156*(b:ℝ))*σ) := by
    apply hup.trans
    change (h:ℝ)^2*Real.log M*(Real.log 4*M)+2*((h:ℝ)*Real.log M)^2*
      (8228*(L:ℝ)*singular N*((2*h/N:ℕ):ℝ)/(Real.log L)^2) ≤ _
    rw [hint]
    have hMr : (M:ℝ)=4*L := by exact_mod_cast hM
    have hpair : 16456*((4*b:ℕ):ℝ)*singular N*((Real.log M)^2/(Real.log L)^2)
        ≤ 67148*(b:ℝ)*σ := by
      push_cast
      have p := mul_le_mul (mul_le_mul_of_nonneg_left hS (Nat.cast_nonneg (α:=ℝ) b)) hratio
        (div_nonneg (sq_nonneg _) (sq_nonneg _)) (mul_nonneg (by positivity) (zero_le_one.trans hsg))
      nlinarith only [p,mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) (zero_le_one.trans hsg)]
    calc
      _ = V*(4*Real.log M*Real.log 4+
          16456*((4*b:ℕ):ℝ)*singular N*((Real.log M)^2/(Real.log L)^2)) := by
        conv_lhs => arg 1; arg 2; rw [hMr]
        dsimp only [V]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hdiagscale,hpair]) hpV.le
  have low := model_price_floor N d k
  change 98*(M:ℝ)^2*σ/(k:ℝ) ≤ _ at low
  change s*(c*(((2*h:ℕ):ℝ)*variancePrice N d k)) ≤ ∑ a : Fin n,(Eᴴ*E) a a at hsum
  have ht : (∑ a : Fin n,(Eᴴ*E) a a)=∑ a : Fin n,∑ v : ZMod N,primeContrastRow N A h n a v^2 := by
    change (∑ a,∑ v,star (E v a)*E v a)=_
    simp only [star_trivial,E,sq]
  rw [ht] at hsum
  have heq : (n:ℝ)*(c*(((2*h:ℕ):ℝ)*(98*(M:ℝ)^2*σ/k)))=V*((100352*c)*(k:ℝ)*σ) := by
    have hLr : (L:ℝ)=(n:ℝ)*(2*h) := by simp [L]
    have hMr : (M:ℝ)=4*L := by exact_mod_cast hM
    dsimp only [V]; rw [hMr,hLr,hn']; push_cast; field_simp; ring
  have hlow := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α:=ℝ) (2*h))) hc)
    hs).trans hsum
  have hlow2 := (mul_le_mul_of_nonneg_left hlow (by norm_num : (0:ℝ)≤2)).trans hupper
  have scaled := mul_le_mul_of_nonneg_left hlow2 (Nat.cast_nonneg (α:=ℝ) n)
  rw [mul_left_comm (n:ℝ) 2,mul_left_comm (n:ℝ) s,heq,hn'] at scaled
  have hpos : 0<V*(k:ℝ)*σ := mul_pos (mul_pos hpV (Nat.cast_pos.mpr hk)) (zero_lt_one.trans_le hsg)
  apply (mul_le_mul_iff_right₀ hpos).mp
  nlinarith only [scaled]

theorem eventually_tent_trace_price :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Even N → ∀ b : ℕ, 0<b →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      let n := 4*k
      let h := 2*(b*N)
      let A := 4*n*(b*N)
      let d := 16*n*b
      let E : Matrix (ZMod N) (Fin n) ℝ := fun v a => primeContrastRow N A h n a v
      ∀ s : ℕ, (s:ℝ)*((289/256:ℝ)*(((2*h:ℕ):ℝ)*variancePrice N d k)) ≤ (Eᴴ*E).trace →
        226576*s ≤ 256*k+268624*b := by
  filter_upwards [eventually_tent_trace_price_real] with N hw
  intro inst he b hb k n h A d E s hsum
  have H := hw he b hb (s:ℝ) (289/256) (Nat.cast_nonneg _) (by norm_num) hsum
  change 200704*(289/256:ℝ)*(s:ℝ) ≤ 256*(k:ℝ)+268624*(b:ℝ) at H
  norm_num1 at H
  exact_mod_cast H

/-- A necessary scale for any set of well-conditioned coordinates. -/
theorem eventually_block_count_bound :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Even N → ∀ b : ℕ, 0<b →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      let n := 4*k
      let h := 2*(b*N)
      let A := 4*n*(b*N)
      let d := 16*n*b
      let E : Matrix (ZMod N) (Fin n) ℝ := fun v a => primeContrastRow N A h n a v
      ∀ I : Finset (Fin n),
        (∀ i∈I,(289/128:ℝ)*(((2*h:ℕ):ℝ)*variancePrice N d k) ≤ (Eᴴ*E) i i) →
        453152*I.card ≤ 256*k+268624*b := by
  classical
  filter_upwards [eventually_tent_trace_price] with N hw
  intro inst he b hb k n h A d E I hd
  have H := hw he b hb (2*I.card)
  have nn (a : Fin n) : 0 ≤ (Eᴴ*E) a a := by
    change 0 ≤ ∑ v,star (E v a)*E v a
    simp only [star_trivial]
    exact sum_nonneg fun _ _ => mul_self_nonneg _
  have hsum := (sum_le_sum hd).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ I) (fun i _ _ => nn i))
  simp only [sum_const,nsmul_eq_mul] at hsum
  have hc := H (by
    change ((2*I.card:ℕ):ℝ)*((289/256:ℝ)*(((2*h:ℕ):ℝ)*variancePrice N d k)) ≤ ∑ a,(Eᴴ*E) a a
    push_cast at hsum ⊢
    linarith only [hsum])
  omega

/-- A necessary scale for any set of well-conditioned coordinates. -/
theorem eventually_selected_count_bound :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Even N → ∀ b : ℕ, 0<b →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      let n := 4*k
      let h := 2*(b*N)
      let A := 4*n*(b*N)
      let d := 16*n*b
      let E : Matrix (ZMod N) (Fin n) ℝ := fun v a => primeContrastRow N A h n a v
      ∀ I : Finset (Fin n),
        (∀ i∈I,(12800/6241:ℝ)*(((2*h:ℕ):ℝ)*variancePrice N d k) ≤ (Eᴴ*E) i i) →
        411634*I.card ≤ 256*k+268624*b := by
  classical
  filter_upwards [eventually_tent_trace_price_real] with N hw
  intro inst he b hb k n h A d E I hd
  have H := hw he b hb (I.card:ℝ) (12800/6241) (Nat.cast_nonneg _) (by norm_num)
  have nn (a : Fin n) : 0 ≤ (Eᴴ*E) a a := by
    change 0 ≤ ∑ v,star (E v a)*E v a
    simp only [star_trivial]
    exact sum_nonneg fun _ _ => mul_self_nonneg _
  have hsum := (sum_le_sum hd).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ I) (fun i _ _ => nn i))
  simp only [sum_const,nsmul_eq_mul] at hsum
  have hc := H hsum
  change 200704*(12800/6241:ℝ)*(I.card:ℝ) ≤ 256*(k:ℝ)+268624*(b:ℝ) at hc
  have hr : (411634:ℝ)*I.card ≤ 256*(k:ℝ)+268624*(b:ℝ) := by
    linarith only [hc,Nat.cast_nonneg (α:=ℝ) I.card]
  exact_mod_cast hr

/-- The same sieve bounds the entire number of Gram eigenvalues at
the required squared margin, allowing arbitrary changes of basis. -/
theorem eventually_tent_eigenvalue_count :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Even N → ∀ b : ℕ, 0<b →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      let n := 4*k
      let h := 2*(b*N)
      let A := 4*n*(b*N)
      let d := 16*n*b
      let E : Matrix (ZMod N) (Fin n) ℝ := fun v a => primeContrastRow N A h n a v
      let δ := (289/256:ℝ)*(((2*h:ℕ):ℝ)*variancePrice N d k)
      let eigs := (isHermitian_conjTranspose_mul_self E).eigenvalues
      226576*(univ.filter (fun i => δ ≤ eigs i)).card ≤ 256*k+268624*b := by
  classical
  filter_upwards [eventually_tent_trace_price] with N hw
  intro inst he b hb k n h A d E δ eigs
  let I := univ.filter (fun i => δ ≤ eigs i)
  apply hw he b hb I.card
  have ht : (Eᴴ*E).trace = ∑ i,eigs i := by
    simpa [eigs] using (isHermitian_conjTranspose_mul_self E).trace_eq_sum_eigenvalues
  change (I.card:ℝ)*δ ≤ (Eᴴ*E).trace
  rw [ht]
  have hs := (sum_le_sum (s:=I) (f:=fun _ => δ) (g:=eigs) (fun i hi => (mem_filter.mp hi).2)).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ I) (fun i _ _ => eigenvalues_conjTranspose_mul_self_nonneg E i))
  simpa using hs

/-- Requiring all four k blocks to pass forces b strictly above 20k/3. -/
theorem eventually_all_blocks_multiple :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Even N → ∀ b : ℕ, 0<b →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      let n := 4*k
      let h := 2*(b*N)
      let A := 4*n*(b*N)
      let d := 16*n*b
      let E : Matrix (ZMod N) (Fin n) ℝ := fun v a => primeContrastRow N A h n a v
      (∀ i,(289/128:ℝ)*(((2*h:ℕ):ℝ)*variancePrice N d k)<(Eᴴ*E) i i) → 20*k<3*b := by
  filter_upwards [eventually_block_count_bound] with N hcount
  intro inst he b hb k n h A d E hd
  have H := hcount he b hb univ (fun i _ => (hd i).le)
  simp only [card_univ,Fintype.card_fin] at H
  change 453152*(4*k) ≤ 256*k+268624*b at H
  have hk : 0<k := lt_of_lt_of_le (by decide : 0<1) (le_max_left ..)
  omega

/-- In the explicit 4k-block certificate even its diagonal condition
forces b > 3k, uniformly in all sufficiently large even moduli. -/
theorem eventually_three_k_lt_multiple :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Even N → ∀ b : ℕ, 0<b →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      let n := 4*k
      let h := 2*(b*N)
      let A := 4*n*(b*N)
      let d := 16*n*b
      let E : Matrix (ZMod N) (Fin n) ℝ := fun v a => primeContrastRow N A h n a v
      (∀ i,(289/128:ℝ)*(((2*h:ℕ):ℝ)*variancePrice N d k)<(Eᴴ*E) i i) → 3*k<b := by
  filter_upwards [eventually_all_blocks_multiple] with N hm
  intro inst he b hb k n h A d E hd
  have hh := hm he b hb hd
  change 20*k<3*b at hh
  omega

end LiLiuRemotePrefix
#print axioms LiLiuRemotePrefix.eventually_tent_trace_price_real
#print axioms LiLiuRemotePrefix.eventually_selected_count_bound
#print axioms LiLiuRemotePrefix.eventually_tent_trace_price
#print axioms LiLiuRemotePrefix.eventually_tent_eigenvalue_count
#print axioms LiLiuRemotePrefix.eventually_block_count_bound
#print axioms LiLiuRemotePrefix.eventually_all_blocks_multiple
#print axioms LiLiuRemotePrefix.eventually_three_k_lt_multiple
