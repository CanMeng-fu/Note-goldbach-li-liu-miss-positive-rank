import RemotePrefixGreen

noncomputable section
open Finset Filter ConditionalGoldbach
open scoped Topology
namespace LiLiuRemotePrefix

def prefixDiagonal (m : ℕ) (w : ℕ→ℝ) : ℝ := ∑ i∈range m,prefixGreen m i i*w i^2

def distinctPrefixPairs (m : ℕ) (w : ℕ→ℝ) : ℝ :=
  ∑ i∈range m,∑ j∈(range m).erase i,prefixGreen m i j*(w i*w j)

theorem variation_split_pairs (m : ℕ) (w : ℕ→ℝ) :
    variation m w=distinctPrefixPairs m w+prefixDiagonal m w := by
  rw [variation_eq_green,distinctPrefixPairs,prefixDiagonal,←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  rw [pow_two,sum_erase_add _ _ hi]

private theorem complete_blocks {N : ℕ} [NeZero N] (d : ℕ) (b : ZMod N→ℝ) :
    ∑ n∈range (d*N),b (n:ZMod N)^2 = (d:ℝ)*∑ a : ZMod N,b a^2 := by
  classical
  have hbase : ∑ n∈range N,b (n:ZMod N)^2=∑ a : ZMod N,b a^2 := by
    refine sum_bij' (fun n _ => (n:ZMod N)) (fun a _ => a.val) (fun _ _ => mem_univ _)
      (fun a _ => mem_range.mpr a.val_lt) (fun _ h => ZMod.val_natCast_of_lt (mem_range.mp h))
      (fun a _ => ZMod.natCast_zmod_val a) (fun _ _ => rfl)
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.succ_mul,sum_range_add,ih,Nat.cast_succ,add_mul,one_mul]
    simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,mul_zero,zero_add,hbase]

/-- The entire equal-index contribution is small relative to M² on a
polynomial shell. This holds uniformly for every real residue vector. -/
theorem prefix_diagonal_upper {N d A m : ℕ} [NeZero N] (hA : 0<A) (hend : A+m≤d*N)
    (b : ZMod N→ℝ) :
    prefixDiagonal m (shellWeight N A b)≤(m:ℝ)*(Real.log (d*N:ℕ))^2*d*(∑ a,b a^2) := by
  classical
  let M := d*N
  have hM : 0<M := by dsimp [M]; omega
  have hlog : 0≤Real.log (M:ℝ) := Real.log_nonneg (by exact_mod_cast hM)
  have hg (i : ℕ) (hi : i < m) : prefixGreen m i i ≤ m := by
    have hm : 0<(m:ℝ) := by exact_mod_cast (show 0 < m by omega)
    have hil : (i:ℝ) ≤ m := by exact_mod_cast hi.le
    simp only [prefixGreen,min_self,max_self]
    apply (div_le_iff₀ hm).mpr
    nlinarith only [mul_nonneg (sub_nonneg.mpr hil) hm.le,sq_nonneg (i:ℝ)]
  have hs (i : ℕ) (hi : i < m) : shellWeight N A b i^2 ≤ (Real.log M)^2*b ((A+i:ℕ):ZMod N)^2 := by
    have hn : 0 < A+i := by omega
    have hle : A+i≤M := by dsimp [M]; omega
    have hΛ : mangoldt (A+i)≤Real.log M :=
      ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast hn) (by exact_mod_cast hle))
    dsimp only [shellWeight]
    split_ifs
    · rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg hΛ 2) (sq_nonneg _)
    · rw [zero_pow (by decide : 2≠0)]
      exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsum : ∑ i∈range m,b ((A+i:ℕ):ZMod N)^2≤(d:ℝ)*∑ a,b a^2 := by
    rw [←complete_blocks]
    let I := (range m).image (fun i => A+i)
    have hI : ∑ n∈I,b (n:ZMod N)^2=∑ i∈range m,b ((A+i:ℕ):ZMod N)^2 :=
      sum_image (fun _ _ _ _ h => Nat.add_left_cancel h)
    rw [←hI]
    apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => sq_nonneg _)
    rintro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (by have := mem_range.mp hi; omega)
  let c := (m:ℝ)*(Real.log M)^2
  calc
    _ ≤ ∑ i∈range m,c*b ((A+i:ℕ):ZMod N)^2 := by
      apply sum_le_sum
      intro i hi
      apply (mul_le_mul_of_nonneg_right (hg i (mem_range.mp hi)) (sq_nonneg _)).trans
      dsimp only [c]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hs i (mem_range.mp hi)) (Nat.cast_nonneg m)
    _ ≤ c*((d:ℝ)*∑ a,b a^2) := by
      rw [←mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (by dsimp only [c]; positivity)
    _ = _ := by dsimp only [c,M]; ring

/-- A strict variance floor forces a signed contribution from distinct
prime powers, with the equal-index loss priced independently of b. -/
theorem distinct_pairs_of_variation {N d A m : ℕ} [NeZero N] (hA : 0<A) (hend : A+m≤d*N)
    (b : ZMod N→ℝ) (T : ℝ) (hv : T<variation m (shellWeight N A b)) :
    T-(m:ℝ)*(Real.log (d*N:ℕ))^2*d*(∑ a,b a^2) < distinctPrefixPairs m (shellWeight N A b) := by
  rw [variation_split_pairs] at hv
  linarith only [hv,prefix_diagonal_upper hA hend b]

/-- Uniformly over all polynomial windows used by the frozen construction,
the diagonal costs an arbitrarily small fraction of M² times the residue
mass divided by k. The frozen singular series is also bounded below. -/
theorem eventually_prefix_diagonal_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in Filter.atTop, ∀ [NeZero N] (d A m : ℕ), 0<A → A+m≤d*N → d*N≤N^5 →
      ∀ b : ZMod N→ℝ, let k := max 1 ⌊(Real.log N)^2⌋₊
      (k:ℝ)*prefixDiagonal m (shellWeight N A b) ≤ ε*(d*N:ℕ)^2*(∑ a,b a^2) := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hsm : ∀ᶠ y : ℝ in Filter.atTop, y^4*Real.exp (-y)≤ε/25 :=
    (show Filter.Tendsto (fun y : ℝ => y^4*Real.exp (-y)) Filter.atTop (𝓝 0) by
      simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4:ℕ) 1 zero_lt_one).eventually_le_const (by positivity)
  filter_upwards [hlog.eventually hsm,hlog.eventually_ge_atTop 1] with N h hn
  intro inst d A m hA hend hsize b k
  let L := Real.log N
  let M := d*N
  change L^4*Real.exp (-L)≤ε/25 at h
  change 1≤L at hn
  have hn' : 0<(N:ℝ) := by exact_mod_cast (NeZero.pos N)
  rw [Real.exp_neg,show Real.exp L=(N:ℝ) from Real.exp_log hn',←div_eq_mul_inv] at h
  have hsmall : 25*L^4≤ε*N := by linarith only [(div_le_iff₀ hn').mp h]
  have hk : (k:ℝ)≤L^2 := by
    dsimp only [k]; rw [Nat.cast_max]
    exact max_le (by exact_mod_cast (one_le_pow₀ hn (n:=2))) (Nat.floor_le (sq_nonneg _))
  have hM : 0<M := by dsimp only [M]; omega
  have hm : (m:ℝ)≤M := by exact_mod_cast (show m≤d*N by omega)
  have hLM : Real.log M≤5*L := by
    have hl := Real.log_le_log (show 0<(M:ℝ) by exact_mod_cast hM) (show (M:ℝ)≤(N^5:ℕ) by exact_mod_cast hsize)
    simpa [L,Nat.cast_pow,Real.log_pow] using hl
  have hK : (k:ℝ)*(Real.log M)^2≤ε*N := by
    have hh := mul_le_mul hk (pow_le_pow_left₀ (Real.log_natCast_nonneg M) hLM 2) (sq_nonneg _) (sq_nonneg L)
    nlinarith only [hh,hsmall]
  let B := ∑ a,b a^2
  have hB : 0≤B := sum_nonneg fun _ _ => sq_nonneg _
  have hmd : 0≤(d:ℝ)*B := mul_nonneg (Nat.cast_nonneg _) hB
  have hp := mul_le_mul_of_nonneg_left (prefix_diagonal_upper hA hend b) (Nat.cast_nonneg (α:=ℝ) k)
  calc
    _ ≤ _ := hp
    _ = (m:ℝ)*((k:ℝ)*(Real.log M)^2)*((d:ℝ)*B) := by dsimp only [M,B]; ring
    _ ≤ (M:ℝ)*(ε*N)*((d:ℝ)*B) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hm hK (by positivity) (Nat.cast_nonneg _)) hmd
    _ = _ := by dsimp only [M,B]; push_cast; ring


end LiLiuRemotePrefix
#print axioms LiLiuRemotePrefix.variation_split_pairs
#print axioms LiLiuRemotePrefix.prefix_diagonal_upper
#print axioms LiLiuRemotePrefix.distinct_pairs_of_variation
#print axioms LiLiuRemotePrefix.eventually_prefix_diagonal_small
