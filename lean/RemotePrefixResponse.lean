import RemotePrefixFullRows
import RemotePrefixMirror
import CommonPhysicalFamily
import PhysicalDisjointOrthogonal

noncomputable section
open Filter Finset Set MeasureTheory ConditionalGoldbach GoldbachSpectral435
open GoldbachSpectral435.PhysicalTests LiLiuCommonPhysicalFamily LiLiuDilationBridge
open LiLiuPositiveRank LiLiuCentralOddSamples LiLiuCentralOddDiagonal LiLiuRemoteSelberg
open LiLiuRemoteDetection LiLiuRemoteMixed LiLiuRemoteSamples
namespace LiLiuRemotePrefix

/-- The endpoint-zero interpolant is exactly a linear combination of the node hats. -/
theorem shell_cardinal (M A m : ℕ) (w : ℕ→ℝ) (t : ℝ) :
    shellTest M A m w t=∑ j∈range m,optimalNode m w j*nodeHat M (A+j) t := by
  let v := optimalNode m w
  let H (j : ℕ) := Real.smoothTransition ((M:ℝ)*t-A-j+1)
  have hh (j : ℕ) : H (j+1)=Real.smoothTransition ((M:ℝ)*t-A-j) := by
    unfold H; congr 1; push_cast; ring
  have hhat (j : ℕ) : nodeHat M (A+j) t=H j-H (j+1) := by
    rw [hh]; simp only [nodeHat,H,Nat.cast_add]; congr 2 <;> ring
  have ht := sum_range_sub (fun j => v j*H j) m
  rw [show v m=0 from (optimal_nodes m w).2.1,show v 0=0 from (optimal_nodes m w).1] at ht
  simp only [zero_mul,sub_zero] at ht
  change ∑ i∈range m,(v (i+1)-v i)*Real.smoothTransition ((M:ℝ)*t-A-i)=_
  simp_rw [←hh,hhat]
  have he (i : ℕ) : (v (i+1)-v i)*H (i+1)=v i*(H i-H (i+1))+(v (i+1)*H (i+1)-v i*H i) := by ring
  simp_rw [he]
  rw [sum_add_distrib,ht,add_zero]

private def certificate (f : weights) : FiniteModelWeight (f:ℝ→ℝ) := Classical.choice f.property

private def physicalRow {N M : ℕ} [NeZero N] (hM : 0<M) (big : Real.exp 10<(N:ℝ))
    (ha : alpha N<beta) (u : HardySpace (alpha N) beta) : weights →ₗ[ℝ] ℝ where
  toFun f := (inner ℂ u (residualOperator ha N (testVector N M hM f (certificate f)))).re
  map_add' f g := by
    rw [vector_add hM (certificate f) (certificate g) (certificate (f+g)) rfl (sample_line big),
      map_add,inner_add_right,Complex.add_re]
  map_smul' c f := by
    rw [vector_smul N M hM (sample_line big) c f _ (certificate f) (certificate (c • f)) rfl,map_smul,inner_smul_right]
    simp [Complex.mul_re]

set_option maxHeartbeats 1200000 in
/-- A compact smooth test attains precisely the variance of the rows of the
full operator. It uses the same node interpolant as the derivative estimate. -/
theorem full_shell_response {N d A m : ℕ} [NeZero N] (hd : 0<d) (he : Even N)
    (big : Real.exp 10<(N:ℝ)) (grh : frozenLocalGRH N) (ha : alpha N<beta)
    (hA : 1<A) (hend : A+m<d*N) {f : ℝ→ℝ} (wf : FiniteModelWeight f) :
    let M := d*N
    let hM := Nat.mul_pos hd (NeZero.pos N)
    let u := testVector N M hM (inflate d f) (inflated (by exact_mod_cast hd) wf)
    let w (j : ℕ) := fullNodeRow N d f (A+j)
    let g := shellTest M A m w
    let v := testVector N M hM g (shellTest_allowed (by omega) hend w)
    Real.sqrt M*(inner ℂ u (residualOperator ha N v)).re=variation m w := by
  classical
  intro M hM u w g v
  let W : weights := ⟨g,⟨shellTest_allowed (by omega) hend w⟩⟩
  let H (j : Fin m) : weights := ⟨nodeHat M (A+j),⟨hat_allowed (by omega) (by dsimp [M]; omega)⟩⟩
  have hw : W=∑ j : Fin m,optimalNode m w j • H j := by
    apply Subtype.ext
    funext t
    simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    change shellTest M A m w t=∑ j : Fin m,optimalNode m w j*nodeHat M (A+j) t
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => optimalNode m w j*nodeHat M (A+j) t) m]; exact shell_cardinal M A m w t
  let X := physicalRow hM big ha u
  have hj (j : Fin m) : Real.sqrt M*X (H j)=w j :=
    (fullNodeRow_eq_entry hd he big grh ha (by omega : 1<A+j.val) (by omega : A+j.val+1<d*N) wf).symm
  change Real.sqrt M * X W = _
  rw [hw,map_sum,mul_sum]
  calc
    _ = ∑ j : Fin m,w j*optimalNode m w j := by
      apply sum_congr rfl
      intro j _
      rw [map_smul,smul_eq_mul,←hj]; ring
    _ = _ := by rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => w j*optimalNode m w j) m]; exact (optimal_nodes m w).2.2.1

private theorem prime_rows_le_variation (R : ℕ) (Z : ℕ→ℝ) :
    ∑ p∈shellPrimes R,Z p^2≤4*variation (R+1) (fun j => Z (R+j)) := by
  calc
    _ ≤ ∑ p∈Finset.Ioc R (2*R),Z p^2 := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => sq_nonneg _)
    _ = ∑ j∈range R,Z (R+(j+1))^2 := by
      symm
      apply sum_bij' (fun j _ => R+(j+1)) (fun p _ => p-(R+1))
      · intro j hj; have := mem_range.mp hj; exact mem_Ioc.mpr ⟨by omega,by omega⟩
      · intro p hp; have := mem_Ioc.mp hp; exact mem_range.mpr (by omega)
      · intro j _; omega
      · intro p hp; have := mem_Ioc.mp hp; omega
      · intro j _; rfl
    _ ≤ _ := interior_energy_le R _

/-- Uniform normalized lower bound for a genuine mixed Hardy entry in every
central unit direction, after charging the full Hardy norm of the remote test. -/
theorem eventually_normalized_full_response :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Even N → Real.exp 10<(N:ℝ) → frozenLocalGRH N →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      trueCentralMass N≤(∫ u : ℝ,mirrorProfile u^2)*LiLiuPositiveRank.singularSeries N/(32*k) →
      ∀ (ha : alpha N<beta) (r : ℕ) (hr : 0<r), r≤k → ∀ x : Fin (2*r)→ℝ,(∑ i,x i^2)=1 →
        let R := samplingShell N
        let d := shellDilation N
        let M := d*N
        ∃ (hM : 0<M) (g : ℝ→ℝ) (wg : FiniteModelWeight g),
          let w := testVector N M hM g wg
          let u := testVector N N (NeZero.pos N) (mirrorTest r x) (mirrorWeight hr x)
          tsupport g ⊆ Set.Icc ((R:ℝ)/M) (((R:ℝ)+(R+1:ℕ))/M) ∧
          inner ℂ u w=0 ∧
          0<(inner ℂ u (residualOperator ha N w)).re ∧
          (2*Real.pi)*‖w‖^2*((mirrorDiagonalConstant/2048)*((R:ℝ)*Real.log N*Real.log R)/(N.totient:ℝ)) ≤
            3*(M:ℝ)^(2*alpha N)*(M:ℝ)^2*stepEnergy*(inner ℂ u (residualOperator ha N w)).re^2 := by
  filter_upwards [eventually_full_prime_rows,eventually_shell_size,eventually_ge_atTop (4:ℕ)] with N hall hsize hn
  intro inst he big grh k hcent ha r hr hk x hx R d M
  have hR : 4≤R := hn.trans hsize.1
  have hDM : d*N=3*R := dilation_mul N
  have hd : 0<d := by
    by_contra! hz
    have h0 : d=0 := by omega
    rw [h0,zero_mul] at hDM
    omega
  have hM : 0<M := Nat.mul_pos hd (NeZero.pos N)
  have hMp : 0<(M:ℝ) := by exact_mod_cast hM
  have hA : 1<R := by omega
  have hend : R+(R+1)<d*N := by omega
  let f := mirrorTest r x
  let wf := mirrorWeight hr x
  let Z := fullNodeRow N d f
  let z (j : ℕ) := Z (R+j)
  let g := shellTest M R (R+1) z
  let wg := shellTest_allowed (by omega : 0<R) hend z
  let v := testVector N M hM g wg
  let u := testVector N N (NeZero.pos N) f wf
  let B := (inner ℂ u (residualOperator ha N v)).re
  have hE := full_shell_response hd he big grh ha hA hend wf
  let F := inflate (d:ℝ) f
  let W := inflated (show 1≤(d:ℝ) by exact_mod_cast hd) wf
  have hchange := enlarge N N M big (NeZero.pos N) (show N≤M by simpa [M] using Nat.mul_le_mul_right N hd) f wf
  dsimp only at hchange
  have heq : (M:ℝ)/N=(d:ℝ) := by simp [M,show (N:ℝ)≠0 by positivity]
  rw [heq] at hchange
  obtain ⟨_,hsame⟩ := hchange
  have hvec : testVector N M hM F W=u := hsame
  change Real.sqrt M*(inner ℂ (testVector N M hM F W) (residualOperator ha N v)).re=variation (R+1) z at hE
  rw [hvec] at hE
  change Real.sqrt M*B=variation (R+1) z at hE
  let Q := (mirrorDiagonalConstant/2048)*((R:ℝ)*Real.log N*Real.log R)/(N.totient:ℝ)
  have hQ : 0<Q := by
    have hL : 0<Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1<N))
    have hT : 0<Real.log (R:ℝ) := Real.log_pos (by exact_mod_cast hA)
    have hφ : 0<(N.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos N)
    dsimp only [Q]; exact div_pos (mul_pos (div_pos mirrorDiagonalConstant_pos (by norm_num))
      (mul_pos (mul_pos (by exact_mod_cast (by omega : 0<R)) hL) hT)) hφ
  have hlow : Q≤variation (R+1) z := by
    have hp := hall he big grh hcent ha r hr hk x hx
    have hv := prime_rows_le_variation R Z
    have hq : 4*Q=(mirrorDiagonalConstant/512)*((R:ℝ)*Real.log N*Real.log R)/(N.totient:ℝ) := by dsimp [Q]; ring
    change _ ≤ ∑ p∈shellPrimes R,Z p^2 at hp
    change _ ≤ 4*variation (R+1) z at hv
    linarith only [hq,hp,hv]
  have hB : 0<B := by
    have hh := hQ.trans_le hlow
    rw [←hE] at hh
    exact pos_of_mul_pos_right hh (Real.sqrt_nonneg _)
  have hNR : N<R := by
    have hl : 0<Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1<N))
    have hy : 1≤⌈(Real.log N)^6⌉₊ := Nat.ceil_pos.mpr (pow_pos hl 6)
    have hNY : N≤N*⌈(Real.log N)^6⌉₊ := by simpa using Nat.mul_le_mul_left N hy
    change N<(N*⌈(Real.log N)^6⌉₊)^2
    exact lt_of_lt_of_le (by nlinarith : N<N^2) (Nat.pow_le_pow_left hNY 2)
  have hfar : tsupport g ⊆ Ioi ((N:ℝ)/M) := by
    intro t ht
    exact ((div_lt_div_iff_of_pos_right hMp).mpr (show (N:ℝ)<R by exact_mod_cast hNR)).trans_le
      ((active_interval hM z ht).1)
  have horth : inner ℂ u v=0 := testVector_inner_eq_zero_of_remote_support hd big ha f g wf wg hfar
  refine ⟨hM,g,wg,active_interval hM z,horth,hB,?_⟩
  have ha0 : 0≤alpha N := by dsimp [alpha]; positivity
  have hnrm := shellTest_norm_upper (by omega : 0<R) hend z (alpha N) ha0
  have hnfun : ‖v‖^2=normFunctional M g (alpha N) := (FiniteDiscrepancy.exact_form N d hd he big grh ha g wg).1
  change 2*Real.pi*‖v‖^2*Q ≤ 3*(M:ℝ)^(2*alpha N)*(M:ℝ)^2*stepEnergy*B^2
  have hab := mul_le_mul_of_nonneg_left hlow (show 0≤2*Real.pi*‖v‖^2 by positivity)
  apply hab.trans
  rw [hnfun]
  apply (mul_le_mul_of_nonneg_right hnrm (hQ.trans_le hlow).le).trans_eq
  rw [←hE]
  have hs := Real.sq_sqrt hMp.le
  linear_combination 3*(M:ℝ)^(2*alpha N)*M*stepEnergy*B^2*hs

end LiLiuRemotePrefix
#print axioms LiLiuRemotePrefix.shell_cardinal
#print axioms LiLiuRemotePrefix.full_shell_response
#print axioms LiLiuRemotePrefix.eventually_normalized_full_response
