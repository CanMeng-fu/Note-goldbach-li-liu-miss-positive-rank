import RemoteShortRectangleMass
import RemoteRectangleRemainder

noncomputable section
open Filter Finset

namespace LiLiuRemoteSelberg

def shortRectangleRemainder (N T : ℕ) (D σ v H : ℝ) (w : ℕ→ℕ→ℝ) :=
  let S := offHeightEdges N D
  ∑ i∈S,∑ j∈S,if j∈localBandRow N D H 1 T i ∨ j∈localBandRow N D H N T i ∨
      j∈shortRectangleRow N T D H i then 0 else localEdgeTerm N D σ v H w i j

theorem surviving_short_rectangle_det {N T : ℕ} {D σ v H : ℝ} {w : ℕ→ℕ→ℝ} {i j : ℕ×ℕ}
    (hi : i∈offHeightEdges N D) (hj : j∈offHeightEdges N D) (hH : 0<H) (hwidth : 2*H≤Real.log 2)
    (ht : localEdgeTerm N D σ v H w i j≠0)
    (hR : ¬(j∈localBandRow N D H 1 T i ∨ j∈localBandRow N D H N T i ∨ j∈shortRectangleRow N T D H i)) :
    (T:ℤ)<abs (slopeDet i j) ∧
      ((((i.2:ZMod N)*j.1=(j.2:ZMod N)*i.1) ∨ (min i.1 i.2)^2≤N*T) →
        (N:ℤ)*T<abs (slopeDet i j)) := by
  have orig := surviving_rectangle_det hi hj hH hwidth ht (fun h => h.elim (fun h => hR (Or.inl h))
    (fun h => hR (Or.inr (Or.inl h))))
  refine ⟨orig.1,?_⟩
  rintro (hs|hs)
  · simpa [mul_comm] using orig.2 hs
  by_contra! hd
  have near (a b : ℝ) (h : H ≤ |a-b| → localEdgeTerm N D σ v H w i j=0) : |b-a|<H := by
    rw [abs_sub_comm]; exact lt_of_not_ge (fun hh => ht (h hh))
  have hn₁ := near (Real.log i.1) (Real.log j.1) (fun h => by simp [localEdgeTerm,endpointTaper_off hH h])
  have hn₂ := near (Real.log i.2) (Real.log j.2) (fun h => by simp [localEdgeTerm,endpointTaper_off hH h])
  have hg : |offHeightFreq i-offHeightFreq j|<Real.log 2 := by
    dsimp only [offHeightFreq]
    obtain ⟨ha,hb⟩ := abs_lt.mp hn₁
    obtain ⟨hc,hd⟩ := abs_lt.mp hn₂
    exact abs_lt.mpr ⟨by linarith only [ha,hd,hwidth],by linarith only [hb,hc,hwidth]⟩
  have cross {a b : ℕ×ℕ} (ha : a∈offHeightEdges N D) (hb : b∈offHeightEdges N D)
      (h : |offHeightFreq a-offHeightFreq b|<Real.log 2) : a.2*b.1≤2*(b.2*a.1) := by
    have x := off_edge_geometry ha
    have y := off_edge_geometry hb
    apply imbalance_cross_le_twice_of_gap (N:=1) (by decide) x.1 x.2.2.1 y.1 y.2.2.1
    simpa only [imbalanceFreq,Nat.mul_one,offHeightFreq] using h
  apply hR (Or.inr (Or.inr ?_))
  rw [shortRectangleRow,ite_eq_left hs]
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨hj,hn₁,Subsingleton.elim ..,by simpa using hd,
    cross hi hj hg,cross hj hi (by rwa [abs_sub_comm])⟩,hn₂⟩

/-- Removing determinants through N floor(N/L^5) from both residue signs
on short endpoint rows changes the full signed local energy by O(L). -/
theorem eventually_short_rectangle_remainder {D : ℝ} (hD : 1≤D) :
    ∀ᶠ N : ℕ in atTop, Even N → let L := Real.log N
      let T := ⌊(N:ℝ)/L^5⌋₊
      ∀ H : ℝ, 0≤H → H≤Real.log (3/2) → ∀ σ : ℝ, 0≤σ → ∀ v : ℝ,
      ∀ w : ℕ→ℕ→ℝ, (∀ p q,|w p q|≤1) →
        |localEdgeEnergy N D σ v H w-shortRectangleRemainder N T D σ v H w| ≤ 2928*D^4*(1+D)^2*L := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hd := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 5).comp hl
  filter_upwards [eventually_rectangle_remainder hD,hl.eventually_ge_atTop 1,hd.eventually_le_const zero_lt_one,
    eventually_ge_atTop (4:ℕ)] with N hold hL hpow hn
  intro he L T H hH hW σ hσ v w hw
  let S := offHeightEdges N D
  let b := entryEdgeCoeff N D σ 0 0 w
  let R := shortRectangleRow N T D H
  let M := ⌊Real.exp (D*L)⌋₊
  have hnr : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  change 1≤L at hL
  have hlp := zero_lt_one.trans_le hL
  have h5 := pow_pos hlp 5
  have hX : 1<Real.exp (D*L) := Real.one_lt_exp_iff.mpr (mul_pos (zero_lt_one.trans_le hD) hlp)
  have hM : N≤M := Nat.le_floor ((Real.exp_log hnr).symm.le.trans
    (Real.exp_le_exp.mpr (le_mul_of_one_le_left hlp.le hD)))
  have hMr := hnr.trans_le (Nat.cast_le.mpr hM)
  have hlog := (Real.log_le_log hMr (Nat.floor_le (Real.exp_pos (D*L)).le)).trans_eq (Real.log_exp _)
  have hlog' : 1+Real.log M≤(1+D)*L := by linarith only [hlog,hL]
  change L^5*Real.exp (-L)≤1 at hpow
  rw [Real.exp_neg,show Real.exp L=(N:ℝ) from Real.exp_log hnr,←div_eq_mul_inv,div_le_one hnr] at hpow
  have hT : 10*(T:ℝ)+1≤11*((N:ℝ)/L^5) := by
    have hs := (one_le_div h5).mpr hpow
    have hf : (T:ℝ)≤(N:ℝ)/L^5 := Nat.floor_le (by positivity)
    linarith only [hs,hf]
  letI : NeZero N := ⟨by omega⟩
  have hmass : (∑ i∈S,∑ j∈R i,‖b i‖*‖b j‖)≤2640*D^4*(1+D)^2*L := by
    apply (short_rectangle_mass (T:=T) he hn hM hX hW hσ w hw).trans
    calc
      _ ≤ 240*(11*((N:ℝ)/L^5))*(D*L)^4*((1+D)*L)^2/(N:ℝ) := by
        change 240*(10*(T:ℝ)+1)*(Real.log M)^4*(1+Real.log M)^2/(N:ℝ)≤_
        gcongr
      _ = _ := by field_simp; ring
  let F := localEdgeTerm N D σ v H w
  let O (i j : ℕ×ℕ) := j∈localBandRow N D H 1 T i ∨ j∈localBandRow N D H N T i
  have herr : |localEdgeRemainder N T D σ v H w-shortRectangleRemainder N T D σ v H w|≤2640*D^4*(1+D)^2*L := by
    unfold localEdgeRemainder shortRectangleRemainder
    simp only [←or_assoc]
    change |(∑ i∈S,∑ j∈S,if O i j then 0 else F i j)-(∑ i∈S,∑ j∈S,if O i j ∨ j∈R i then 0 else F i j)|≤_
    rw [←sum_sub_distrib]; simp_rw [←sum_sub_distrib]
    apply (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun i hi => (abs_sum_le_sum_abs ..).trans ?_)).trans hmass)
    have sub : R i⊆S := by
      intro j hj
      dsimp only [R,shortRectangleRow] at hj
      split_ifs at hj
      · exact (mem_filter.mp (mem_filter.mp hj).1).1
      · exact False.elim (notMem_empty j hj)
    have eq : S.filter (fun j => j∈R i)=R i :=
      ext (fun j => ⟨fun hj => (mem_filter.mp hj).2,fun hj => mem_filter.mpr ⟨sub hj,hj⟩⟩)
    conv_rhs => rw [←eq,sum_filter]
    apply sum_le_sum
    intro j hj
    by_cases ho : O i j <;> by_cases hm : j∈R i <;> simp [ho,hm] <;>
      first | exact local_term_bound N D σ v hH w i j | positivity
  have orig := hold he H hH hW σ hσ v w hw
  exact (abs_sub_le (localEdgeEnergy N D σ v H w) (localEdgeRemainder N T D σ v H w) _).trans
    ((add_le_add orig herr).trans_eq (by ring))

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.surviving_short_rectangle_det
#print axioms LiLiuRemoteSelberg.eventually_short_rectangle_remainder
