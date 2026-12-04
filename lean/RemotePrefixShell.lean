import RemotePrefixTest

noncomputable section
open Finset MeasureTheory Set ConditionalGoldbach GoldbachSpectral435 LiLiuResidueSquares
namespace LiLiuRemotePrefix

def shellWeight (N A : ℕ) (b : ZMod N→ℝ) (j : ℕ) :=
  if (A+j).Coprime N then mangoldt (A+j)*b ((A+j:ℕ):ZMod N) else 0

def shellTest (M A m : ℕ) (w : ℕ→ℝ) (u : ℝ) :=
  smoothNodes m (optimalNode m w) ((M:ℝ)*u-A)

theorem active_interval {M A m : ℕ} (hp : 0 < M) (w : ℕ→ℝ) :
    tsupport (shellTest M A m w) ⊆ Set.Icc ((A:ℝ)/M) (((A:ℝ)+m)/M) := by
  apply closure_minimal _ isClosed_Icc
  intro u hu
  have ho := optimal_nodes m w
  have hs := smoothNodes_support (optimalNode m w) ho.1 ho.2.1 (subset_tsupport _ hu)
  change 0≤(M:ℝ)*u-A ∧ (M:ℝ)*u-A≤ m at hs
  have hMp : 0<(M:ℝ) := by exact_mod_cast hp
  exact ⟨(div_le_iff₀ hMp).mpr (by linarith only [hs.1]),(le_div_iff₀ hMp).mpr (by linarith only [hs.2])⟩

def shellTest_allowed {M A m : ℕ} (hA : 0<A) (hend : A+m<M) (w : ℕ→ℝ) :
    FiniteModelWeight (shellTest M A m w) := by
  have hMp : 0<(M:ℝ) := by exact_mod_cast (by omega : 0<M)
  refine ⟨(smoothNodes_smooth m _).comp ((contDiff_const.mul contDiff_id).sub contDiff_const),
    (A:ℝ)/M,((A:ℝ)+m)/M,by positivity,?_,?_,(subset_tsupport _).trans (active_interval (by omega) w)⟩
  · exact (div_lt_one hMp).mpr (by exact_mod_cast hend)
  · apply div_le_div_of_nonneg_right _ hMp.le; linarith [Nat.cast_nonneg (α:=ℝ) m]

private theorem wtd_samples {N M : ℕ} [NeZero N] (g : ℝ→ℝ) (b : ZMod N→ℝ) :
    (∑ i : ZMod N,residueSample N M g i*b i) =
      (∑ n ∈ range M,(if n.Coprime N then mangoldt n*b (n:ZMod N) else 0)*g ((n:ℝ)/M))/Real.sqrt M := by
  classical
  unfold residueSample
  simp_rw [sum_mul]
  rw [sum_comm,sum_div]
  refine sum_congr rfl fun n _ => ?_
  by_cases hn : n.Coprime N
  · simp only [ite_mul,zero_mul,ite_and,ite_eq_left hn,sum_ite_eq,sampleValue]
    simp
    ring
  · simp [hn]

/-- Actual reduced-residue pairing for the smooth profile selected from the
signed cumulative prime-power weights of a whole consecutive window. -/
theorem shellTest_samples {N M A m : ℕ} [NeZero N] (hM : 0<M) (hwin : A+m≤M)
    (b : ZMod N→ℝ) :
    let w := shellWeight N A b
    ∑ i : ZMod N,residueSample N M (shellTest M A m w) i*b i = variation m w/Real.sqrt M := by
  classical
  intro w
  let v := optimalNode m w
  have hv := optimal_nodes m w
  have hm : (M:ℝ)≠0 := by exact_mod_cast hM.ne'
  let F (n : ℕ) := (if n.Coprime N then mangoldt n*b (n:ZMod N) else 0)*shellTest M A m w ((n:ℝ)/M)
  have hsample (n : ℕ) : shellTest M A m w ((n:ℝ)/M)=smoothNodes m v ((n:ℝ)-A) := by
    unfold shellTest; rw [mul_div_cancel₀ _ hm]
  have hvan {n : ℕ} (hn : n<A ∨ A+m≤n) : F n=0 := by
    unfold F
    rw [hsample]
    rcases hn with h|h
    · rw [image_eq_zero_of_notMem_tsupport (f:=smoothNodes m v) (fun hs => by
        have hb := (smoothNodes_support v hv.1 hv.2.1 hs).1
        linarith only [hb,(by exact_mod_cast h : (n:ℝ)<A)]) ,mul_zero]
    · rcases eq_or_lt_of_le h with e|e
      · subst n
        rw [Nat.cast_add (R:=ℝ),add_sub_cancel_left,smoothNodes_node v hv.1 le_rfl,show v m=0 from hv.2.1,mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport (f:=smoothNodes m v) (fun hs => by
          have hb := (smoothNodes_support v hv.1 hv.2.1 hs).2
          linarith only [hb,(by exact_mod_cast e : (A:ℝ)+m<n)]),mul_zero]
  rw [wtd_samples]
  congr 1
  change ∑ n ∈ range M,F n=_
  rw [show M=A+m+(M-(A+m)) by omega,sum_range_add,sum_range_add]
  rw [sum_eq_zero (s:=range A) (fun i hi => hvan (Or.inl (mem_range.mp hi))),
    sum_eq_zero (s:=range (M-(A+m))) (fun i _ => hvan (Or.inr (Nat.le_add_right _ _)))]
  simp only [zero_add,add_zero]
  rw [←hv.2.2.1]
  apply sum_congr rfl
  intro j hj
  unfold F
  rw [hsample,Nat.cast_add (R:=ℝ),add_sub_cancel_left,smoothNodes_node v hv.1 (mem_range.mp hj).le]
  rfl

/-- True derivative energy on the window in its normalized dilation variable. -/
theorem shellTest_derivative {M : ℕ} (hM : 0<M) (A m : ℕ) (w : ℕ→ℝ) :
    (∫ u in ((A:ℝ)/M)..(((A:ℝ)+m)/M),deriv (shellTest M A m w) u^2) =
      (M:ℝ)*stepEnergy*variation m w := by
  let v := optimalNode m w
  let G := smoothNodes m v
  have hp : (M:ℝ)≠0 := by exact_mod_cast hM.ne'
  have hd (u : ℝ) : deriv (shellTest M A m w) u = (M:ℝ)*deriv G ((M:ℝ)*u-A) := by
    have h := ((smoothNodes_smooth m v).differentiable (by decide) ((M:ℝ)*u-A)).hasDerivAt.comp u
      (((hasDerivAt_id u).const_mul (M:ℝ)).sub_const (A:ℝ))
    change deriv (fun y : ℝ => G ((M:ℝ)*y-A)) u = _
    simpa only [Function.comp_def,id_eq,mul_one,mul_comm] using h.deriv
  simp_rw [hd,mul_pow]
  rw [intervalIntegral.integral_const_mul]
  have he := intervalIntegral.integral_comp_mul_add (a:=(A:ℝ)/M) (b:=((A:ℝ)+m)/M)
    (fun t : ℝ => deriv G t^2) hp (-(A:ℝ))
  simp only [←sub_eq_add_neg,mul_div_cancel₀ _ hp,sub_self,add_sub_cancel_left,smul_eq_mul] at he
  rw [he,show (∫ t in (0:ℝ)..(m:ℝ),deriv G t^2)=_ from smoothNodes_energy m v,(optimal_nodes m w).2.2.2]
  field_simp

end LiLiuRemotePrefix
#print axioms LiLiuRemotePrefix.shellTest_allowed
#print axioms LiLiuRemotePrefix.shellTest_samples
#print axioms LiLiuRemotePrefix.shellTest_derivative
