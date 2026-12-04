import RemotePulseGridCost
import RemoteMixedForm

noncomputable section
open Finset MeasureTheory Set ConditionalGoldbach
namespace LiLiuRemotePulseCost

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

/-- Cauchy–Schwarz with the physical cost of forcing zeros between samples.
The weights may include both true primes and prime powers. -/
theorem odd_shell_pairing_upper {M N H d : ℕ} [NeZero N] (hM : 4≤M) (hH : M=2*H)
    (hd : M=d*N) {a : ℝ} (ha : 0≤a) (hab : a≤beta) {f : ℝ→ℝ}
    (hf : ContDiff ℝ 1 f) (hs : tsupport f ⊆ Icc (1/4:ℝ) (3/4))
    (hz : ∀ j<H,f ((j:ℝ)/H)=0) (b : ZMod N→ℝ) (w : ℕ→ℝ) {B : ℝ} (_hB : 0≤B)
    (hw : ∀ j<H,|w (2*j+1)|≤B) :
    let Q := (∑ j∈range H, (w (2*j+1)*b ((2*j+1:ℕ):ZMod N))*f (((j:ℝ)+1/2)/H))/Real.sqrt M
    (N:ℝ)*M*Q^2 ≤ 128*Real.pi*B^2*(∑ i : ZMod N,b i^2)*normFunctional M f a := by
  classical
  intro Q
  let E := normFunctional M f a
  let v (j : ℕ) := f (((j:ℝ)+1/2)/H)
  let c (j : ℕ) := w (2*j+1)*b ((2*j+1:ℕ):ZMod N)
  let D := ∑ i : ZMod N,b i^2
  let T := ∑ j∈range H,c j*v j
  have hHp : 0<(H:ℝ) := by exact_mod_cast (show 0<H by omega)
  have hMp : 0<(M:ℝ) := by exact_mod_cast (show 0<M by omega)
  have hNN : 0<(N:ℝ) := by exact_mod_cast NeZero.pos N
  have hEn := shell_norm_controls_derivative hM ha hab hf hs
  have hfv : ∑ j∈range H,v j^2 ≤ (64*Real.pi*E)/H :=
    (midpoints_and_mass (by omega) hf hz).1.trans (div_le_div_of_nonneg_right hEn hHp.le)
  have hodd : ∑ j∈range H,b ((2*j+1:ℕ):ZMod N)^2 ≤ (d:ℝ)*D := by
    change _≤(d:ℝ)*∑ i : ZMod N,b i^2
    rw [←complete_blocks,←hd]
    have hinj {i j : ℕ} (e : 2*i+1=2*j+1) : i=j := by omega
    have hi : (∑ n∈(range H).image (fun j : ℕ => (2*j+1 : ℕ)), b (n:ZMod N)^2)=∑ j∈range H,b ((2*j+1:ℕ):ZMod N)^2 := sum_image (fun i _ j _ h => hinj h)
    rw [←hi]
    apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => sq_nonneg _)
    intro n hn
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hn
    have hj' := mem_range.mp hj
    exact mem_range.mpr (by omega)
  have hc : ∑ j∈range H,c j^2≤B^2*((d:ℝ)*D) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hodd (sq_nonneg B))
    rw [mul_sum]
    apply sum_le_sum fun j hj => ?_
    dsimp only [c]; rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hw j (mem_range.mp hj)) 2
  have hcs : T^2≤(B^2*((d:ℝ)*D))*((64*Real.pi*E)/H) := by
    apply (sum_mul_sq_le_sq_mul_sq (range H) c v).trans
    exact mul_le_mul hc hfv (sum_nonneg fun _ _ => sq_nonneg _) (by dsimp [D]; positivity)
  have hrel : (N:ℝ)*d=2*H := by exact_mod_cast (show N*d=2*H by rw [Nat.mul_comm,←hd,←hH])
  have hQ : Q^2=T^2/M := by change (T/Real.sqrt M)^2=_; rw [div_pow,Real.sq_sqrt hMp.le]
  rw [hQ,mul_assoc,show (M:ℝ)*(T^2/M)=T^2 by field_simp]
  apply (mul_le_mul_of_nonneg_left hcs hNN.le).trans_eq
  change _=128*Real.pi*B^2*D*E
  calc
    _ = ((N:ℝ)*d)*(64*Real.pi*B^2*D*E)/(H:ℝ) := by ring
    _ = _ := by rw [hrel]; field_simp; ring

open GoldbachSpectral435 LiLiuResidueSquares

/-- Converting the unnormalized central residue coordinates into Hardy units
costs at most one logarithm, uniformly over the entire central test family. -/
theorem central_odd_energy_upper {N : ℕ} [NeZero N] (hN : 4≤N) {a : ℝ} (ha : 0≤a)
    (hab : a≤beta) {f : ℝ→ℝ} (hf : ContDiff ℝ 1 f) (hs : tsupport f ⊆ Icc (1/4:ℝ) (3/4)) :
    ∑ x : ZMod N,(residueSample N N f x-residueSample N N f (-x))^2 ≤
      256*Real.pi*(Real.log N)^2*normFunctional N f a := by
  classical
  let E := normFunctional N f a
  let B (x : ZMod N) := residueSample N N f x
  have hn : 0<(N:ℝ) := by exact_mod_cast NeZero.pos N
  have hlog : 0≤Real.log N := Real.log_nonneg (by exact_mod_cast (show 1≤N by omega))
  have hzero : f 0=0 := image_eq_zero_of_notMem_tsupport (fun h => (by norm_num : ¬(1/4:ℝ)≤0) (hs h).1)
  have hnorm := shell_norm_controls_derivative hN ha hab hf hs
  have hpt {u : ℝ} (hu : u∈Icc (0:ℝ) 1) : f u^2 ≤ 64*Real.pi*E := by
    simpa using (LiLiuPositiveRank.point_sq_le_cell hf hu hzero).trans (mul_le_mul_of_nonneg_left hnorm (by norm_num : (0:ℝ)≤1-0))
  have hEn : 0≤64*Real.pi*E := (sq_nonneg _).trans (hpt (left_mem_Icc.mpr (by norm_num : (0:ℝ)≤1)))
  have hB (x : ZMod N) : B x^2 ≤ (Real.log N)^2*(64*Real.pi*E)/(N:ℝ) := by
    have hval := ZMod.val_lt x
    have hsample : B x = if x.val.Coprime N then sampleValue N x.val f else 0 := by
      dsimp only [B,residueSample]
      rw [sum_eq_single_of_mem x.val (mem_range.mpr hval)]
      · simp
      · intro m hm hne
        apply ite_eq_right
        rintro ⟨_,h⟩
        apply hne
        simpa only [ZMod.val_natCast_of_lt (mem_range.mp hm)] using congrArg ZMod.val h
    rw [hsample]
    split_ifs with hcop
    · have hmul : mangoldt x.val ≤ Real.log N := by
        by_cases h : x.val=0
        · simpa [h,mangoldt] using hlog
        exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log
          (by exact_mod_cast Nat.pos_of_ne_zero h) (by exact_mod_cast hval.le))
      have hloc : (x.val:ℝ)/(N:ℝ)∈Icc (0:ℝ) 1 :=
        ⟨by positivity,(div_le_one hn).mpr (by exact_mod_cast hval.le)⟩
      rw [sampleValue,div_pow,mul_pow,Real.sq_sqrt hn.le]
      apply div_le_div_of_nonneg_right _ hn.le
      exact mul_le_mul (pow_le_pow_left₀ ArithmeticFunction.vonMangoldt_nonneg hmul 2) (hpt hloc) (sq_nonneg _) (sq_nonneg _)
    · simpa using (div_nonneg (mul_nonneg (sq_nonneg _) hEn) hn.le)
  have hsum : ∑ x : ZMod N,B x^2 ≤ (Real.log N)^2*(64*Real.pi*E) := by
    apply (sum_le_sum (s:=univ) (fun x _ => hB x)).trans_eq
    rw [sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    field_simp
  have hneg : (∑ x : ZMod N,B (-x)^2)=∑ x : ZMod N,B x^2 := Equiv.sum_comp (Equiv.neg _) (fun x => B x^2)
  have hodd := sum_le_sum (s:=univ) (fun x (_ : x∈(univ : Finset (ZMod N))) => show
    (B x-B (-x))^2 ≤ 2*B x^2+2*B (-x)^2 by nlinarith only [sq_nonneg (B x+B (-x))])
  rw [sum_add_distrib,←mul_sum,←mul_sum,hneg] at hodd
  change (∑ x : ZMod N,(B x-B (-x))^2) ≤ 256*Real.pi*(Real.log N)^2*E
  linarith only [hodd,hsum]

open GoldbachSpectral435.FiniteDiscrepancy

private theorem sum_pairs (h : ℕ) (w : ℕ→ℝ) :
    ∑ j∈range (2*h),w j = ∑ j∈range h,(w (2*j)+w (2*j+1)) := by
  induction h with
  | zero => simp
  | succ h ih => rw [show 2*(h+1)=(2*h+1)+1 by omega,sum_range_succ,sum_range_succ,ih,sum_range_succ]; ring

/-- Bound for the actual reduced-residue sample map as a functional on
arbitrary residue coefficients, with the original von Mangoldt weights. -/
theorem residue_pairing_upper {M N H d : ℕ} [NeZero N] (hM : 4≤M) (hH : M=2*H)
    (hd : M=d*N) {a : ℝ} (ha : 0≤a) (hab : a≤beta) {f : ℝ→ℝ}
    (hf : ContDiff ℝ 1 f) (hs : tsupport f ⊆ Icc (1/4:ℝ) (3/4))
    (hz : ∀ j<H,f ((j:ℝ)/H)=0) (b : ZMod N→ℝ) :
    (N:ℝ)*M*(∑ i : ZMod N,residueSample N M f i*b i)^2 ≤
      128*Real.pi*(Real.log M)^2*(∑ i : ZMod N,b i^2)*normFunctional M f a := by
  classical
  let w (n : ℕ) := if n.Coprime N then mangoldt n else 0
  have hlog : 0≤Real.log M := Real.log_nonneg (by exact_mod_cast (by omega : 1≤M))
  have hw (j : ℕ) (hj : j<H) : |w (2*j+1)|≤Real.log M := by
    dsimp [w]
    split_ifs
    · rw [abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
      exact ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log
        (by exact_mod_cast (by omega : 0<2*j+1)) (by exact_mod_cast (by omega : 2*j+1≤M)))
    · simpa using hlog
  have h := odd_shell_pairing_upper hM hH hd ha hab hf hs hz b w hlog hw
  let V (n : ℕ) := if n.Coprime N then sampleValue M n f*b (n:ZMod N) else 0
  have hgroup : ∑ i : ZMod N,residueSample N M f i*b i=∑ n∈range M,V n := by
    unfold residueSample
    simp_rw [sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro n _
    by_cases hn : n.Coprime N
    · simp only [V,ite_mul,zero_mul,ite_and,ite_eq_left hn,sum_ite_eq]
      simp
    · simp only [V,ite_and,ite_eq_right hn,zero_mul,sum_const_zero]
  have hHp : (H:ℝ)≠0 := by exact_mod_cast (by omega : H≠0)
  have hcast : (M:ℝ)=2*(H:ℝ) := by exact_mod_cast hH
  have hsum : ∑ n∈range M,V n=
      (∑ j∈range H,(w (2*j+1)*b ((2*j+1:ℕ):ZMod N))*f (((j:ℝ)+1/2)/H))/Real.sqrt M := by
    conv_lhs => rw [hH,sum_pairs]
    rw [sum_div]
    apply sum_congr rfl
    intro j hj
    have he : ((2*j:ℕ):ℝ)/M=(j:ℝ)/H := by push_cast; rw [hcast]; field_simp
    have ho : ((2*j+1:ℕ):ℝ)/M=((j:ℝ)+1/2)/H := by push_cast; rw [hcast]; field_simp
    simp only [V,sampleValue,he,ho,hz j (mem_range.mp hj),mul_zero,zero_div,zero_mul,ite_self,zero_add,w]
    split_ifs <;> ring
  rwa [hgroup,hsum]

/-- All arithmetic in one point-isolating shell is small as a quadratic
form, even before subtracting the nonnegative sample diagonal. -/
theorem isolated_arithmetic_upper {M N H d : ℕ} [NeZero N] (hM : 4≤M) (hH : M=2*H)
    (hd : M=d*N) {a : ℝ} (ha : 0≤a) (hab : a≤beta) {f : ℝ→ℝ}
    (hf : ContDiff ℝ 1 f) (hs : tsupport f ⊆ Icc (1/4:ℝ) (3/4))
    (hz : ∀ j<H,f ((j:ℝ)/H)=0) :
    (N:ℝ)*M*(arithmetic N M f).re ≤ 256*Real.pi*(Real.log M)^2*normFunctional M f a := by
  classical
  let B := residueSample N M f
  let D := ∑ i : ZMod N,B i^2
  have hnm : 0≤(N:ℝ)*M := by positivity
  have hD : 0≤D := sum_nonneg fun _ _ => sq_nonneg _
  have hE : 0≤normFunctional M f a := by
    have hn := shell_norm_controls_derivative hM ha hab hf hs
    have h0 := intervalIntegral.integral_nonneg (μ:=volume) (a:=(0:ℝ)) (b:=1) (by norm_num) (fun u _ => sq_nonneg (deriv f u))
    nlinarith only [hn,h0,Real.pi_pos]
  let C := 128*Real.pi*(Real.log M)^2*normFunctional M f a
  have hC : 0≤C := by dsimp [C]; positivity
  have hbound : (N:ℝ)*M*D≤C := by
    rcases eq_or_lt_of_le hD with he|hp
    · simpa only [←he,mul_zero] using hC
    have hb := residue_pairing_upper hM hH hd ha hab hf hs hz B
    change (N:ℝ)*M*(∑ i : ZMod N,B i*B i)^2≤128*Real.pi*(Real.log M)^2*D*normFunctional M f a at hb
    simp_rw [←sq] at hb
    apply (mul_le_mul_iff_left₀ hp).mp
    calc
      _ = (N:ℝ)*M*D^2 := by ring
      _ ≤ _ := hb
      _ = _ := by dsimp [C]; ring
  have hneg : (∑ x : ZMod N,B (-x)^2)=D := Equiv.sum_comp (Equiv.neg _) (fun x => B x^2)
  have hodd := sum_le_sum (s:=univ) (fun x (_ : x∈(univ : Finset (ZMod N))) => show
    (B x-B (-x))^2 ≤ 2*B x^2+2*B (-x)^2 by nlinarith only [sq_nonneg (B x+B (-x))])
  rw [sum_add_distrib,←mul_sum,←mul_sum,hneg] at hodd
  have hdiag : 0≤∑ j∈(range M).filter (fun n => n.Coprime N),sampleValue M j f^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  rw [arithmetic_re_eq_residue_squares]
  apply le_trans (mul_le_mul_of_nonneg_left (show _≤2*D by dsimp [D,B] at *; linarith only [hodd,hdiag]) hnm)
  change (N:ℝ)*M*(2*D)≤_
  dsimp only [C] at hbound
  linarith only [hbound]

end LiLiuRemotePulseCost

#print axioms LiLiuRemotePulseCost.odd_shell_pairing_upper
#print axioms LiLiuRemotePulseCost.central_odd_energy_upper
#print axioms LiLiuRemotePulseCost.residue_pairing_upper
#print axioms LiLiuRemotePulseCost.isolated_arithmetic_upper
