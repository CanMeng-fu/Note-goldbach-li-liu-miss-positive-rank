import RemoteMeanPrefixTransfer

noncomputable section
open Finset Filter ConditionalGoldbach LiLiuRemoteReflection
namespace LiLiuRemoteSelberg

/-- In the short representatives the combined sharp signed Mangoldt
prefix costs only (log N)^2 at every polynomial length and height. -/
theorem eventually_signed_prime_prefix_log_sq {D E : ℝ} (hD : 1≤D) (hE : 0≤E) :
    ∃ C : ℝ,0<C ∧ ∀ᶠ N : ℕ in atTop,∀ (_ : NeZero N), Even N → GRH N →
      ∀ (m : ℕ) (t : ℝ), (m:ℝ)≤Real.exp ((D/2)*Real.log N) → |t|≤Real.exp (E*Real.log N) →
        ∀ (S : Finset ℕ) (a : ℕ→ℂ), (∀ p∈S,0<p ∧ 2*p<N ∧ p.Coprime N) →
          ‖∑ p∈S,a p*signedMangoldtPrefix N p m t‖≤C*(Real.log N)^2*rowCoefficientNorm S a := by
  obtain ⟨B,hB,hcol⟩ := eventually_full_column_global hD
  let G := 4*D+E+3
  have hG : 1≤G := by dsimp [G]; linarith
  let A := Real.exp (D+1)
  let C := (1/(2*Real.pi))*(2*A*(B*(G+3)))*(2*(G+1))+4*A/Real.pi
  have hA : 0<A := Real.exp_pos _
  refine ⟨C,by dsimp [C]; positivity [show 0<G by linarith],?_⟩
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hcol,hlog.eventually_ge_atTop (2:ℝ),eventually_ge_atTop (4:ℕ)] with N hcol hL hN
  intro inst he hg m t hm ht S a hS
  let L := Real.log N
  change 2≤L at hL
  have hL0 : 0<L := by linarith
  have hDL : 0<D*L := mul_pos (by linarith) hL0
  let X := Real.exp (D*L)
  let H := Real.exp (G*L)
  let c := 1/L
  let x := (m:ℝ)+1/2
  have hX : 1<X := Real.one_lt_exp_iff.mpr hDL
  have hH : 0<H := Real.exp_pos _
  have hH1 : 1≤H := Real.one_le_exp (mul_nonneg (by linarith) hL0.le)
  have hc : 0<c := one_div_pos.mpr hL0
  have hx : 0<x := by dsimp [x]; positivity
  have hexp : Real.exp L=(N:ℝ) := Real.exp_log (Nat.cast_pos.mpr (by omega : 0<N))
  have hm' : (m:ℝ)≤Real.sqrt X := by
    have hx' : X=(Real.exp ((D/2)*L))^2 := by
      dsimp only [X]; rw [sq,←Real.exp_add]; congr 1; ring
    rw [hx',Real.sqrt_sq (Real.exp_pos _).le]; exact hm
  have htv : |t|≤H := ht.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by dsimp [G]; linarith) hL0.le))
  have hxc : x^c≤A := by
    have hbase := hm'.trans (Real.sqrt_le_self_iff.mpr (Or.inr hX.le))
    have hxx : x≤Real.exp ((D+1)*L) := by
      rw [add_mul,one_mul,Real.exp_add,hexp]
      change _≤X*N; dsimp only [x]; have hn : (4:ℝ)≤N := by exact_mod_cast hN
      nlinarith only [hbase,hX,mul_nonneg (sub_nonneg.mpr hn) (zero_lt_one.trans hX).le]
    rw [Real.rpow_def_of_pos hx]; apply Real.exp_le_exp.mpr
    have hxlog := (Real.log_le_iff_le_exp hx).mpr hxx
    dsimp only [c]; rw [mul_one_div,div_le_iff₀ hL0]; exact hxlog
  have hcol' (v : ℝ) (hv : |v|≤H) :
      ‖oddSample (fun χ : Character N => smoothedDirichletPolynomial χ X (1/2+line c (t+v)))‖≤B*((G+3)*L) := by
    have hv' := (abs_add_le t v).trans (add_le_add htv hv)
    have hxN : 4≤Real.exp (2*L) := by
      rw [show 2*L=L+L by ring,Real.exp_add,hexp]
      have hn : (4:ℝ)≤N := by exact_mod_cast hN
      nlinarith only [hn,sq_nonneg ((N:ℝ)-2)]
    have hp : (0:ℝ)<N := Nat.cast_pos.mpr (by omega : 0<N)
    have hh : heightLog N (t+v)≤(G+3)*L := by
      apply (Real.log_le_iff_le_exp (mul_pos hp (by positivity))).mpr
      have hb : |t+v|+2≤4*H := by linarith only [hv',hH1]
      calc
        _ ≤ (N:ℝ)*(Real.exp (2*L)*H) := mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_right hxN hH.le)) hp.le
        _ = _ := by rw [←hexp]; dsimp [H]; rw [←Real.exp_add,←Real.exp_add]; congr 1; ring
    have hs : oddSample (fun χ : Character N => smoothedDirichletPolynomial χ X (1/2+line c (t+v)))=
        -oddSample (longSample N D (line c (t+v))) := by
      ext χ; change _*_ = -(_ * -_); ring
    rw [hs,norm_neg]; exact (hcol inst he hg (t+v)).trans (mul_le_mul_of_nonneg_left hh hB.le)
  have hbudget := mean_prefix_transfer he hN S a hS hX hm' hc hH (by positivity : 0≤B*((G+3)*L)) t hcol'
  have hker : Real.log ((c+H)/c)≤(G+1)*L := by
    apply (Real.log_le_iff_le_exp (by positivity)).mpr
    have hratio : (c+H)/c=1+L*H := by dsimp [c]; field_simp
    rw [hratio,add_mul,one_mul,Real.exp_add]
    exact (by nlinarith only [hH1] : 1+L*H≤H*(L+1)).trans
      (mul_le_mul_of_nonneg_left (Real.add_one_le_exp L) hH.le)
  have hnX : (N:ℝ)*X^3≤H := by
    rw [←hexp]; dsimp only [X,H]; rw [←Real.exp_nat_mul,←Real.exp_add]; apply Real.exp_le_exp.mpr
    push_cast; dsimp [G]; nlinarith only [hDL,mul_nonneg hE hL0.le,hL]
  have herr : 2*(X+1)*x^c/(Real.pi*H)*((N:ℝ)*X^2)≤4*A/Real.pi := by
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (mul_pos Real.pi_pos hH) Real.pi_pos]
    have h := mul_le_mul (mul_le_mul_of_nonneg_left (by linarith : X+1≤2*X) (by norm_num : (0:ℝ)≤2)) hxc (Real.rpow_nonneg hx.le _) (by positivity)
    have h₁ := mul_le_mul_of_nonneg_right h (by positivity : 0≤((N:ℝ)*X^2)*Real.pi)
    have h₂ := mul_le_mul_of_nonneg_right hnX (by positivity : 0≤4*A*Real.pi)
    nlinarith only [h₁,h₂]
  have hlog0 : 0≤Real.log ((c+H)/c) := Real.log_nonneg ((one_le_div hc).mpr (by linarith))
  have hmain := mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hxc (by norm_num : (0:ℝ)≤2)) (by positivity : 0≤B*((G+3)*L))) (by positivity : 0≤1/(2*Real.pi)))
    (mul_le_mul_of_nonneg_left hker (by norm_num : (0:ℝ)≤2)) (by positivity) (by positivity)
  have hh : (1/(2*Real.pi))*(2*x^c*(B*((G+3)*L)))*(2*Real.log ((c+H)/c))+
      2*(X+1)*x^c/(Real.pi*H)*((N:ℝ)*X^2)≤C*L^2 := by
    dsimp only [C]
    have he' := mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith : 1≤L) (n:=2)) (by positivity : 0≤4*A/Real.pi)
    nlinarith only [hmain,herr,he']
  apply hbudget.trans
  rw [mul_comm (C*L^2)]
  exact mul_le_mul_of_nonneg_left hh (Real.sqrt_nonneg _)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_signed_prime_prefix_log_sq
