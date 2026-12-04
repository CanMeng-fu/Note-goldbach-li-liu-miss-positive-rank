import RemoteSquareEndpointMass
import RemoteHigherEndpointMass
import RemoteVaughanExpansion

noncomputable section
open Finset

namespace LiLiuRemoteSelberg

def endpointPowerPrice (N B Y X E : ℕ) :=
  (B:ℝ)*((4:ℝ)^16*(N:ℝ)^(1/4:ℝ)*(1/(Y:ℝ)+(1+Real.log X)/(N:ℝ)))+
  (Real.sqrt B)⁻¹*(1+Real.log X)+(E:ℝ)*(Y:ℝ)^(-(1/12):ℝ)*higherEndpointConstant

theorem proper_power_endpoint_mass {N A B Y X E : ℕ} [NeZero N] (hA : A<N) (hB : 0<B)
    (hY : 1≤Y) (hYX : Y≤X) (hX : 1<X) (hE : Real.log X≤E*Real.log 2)
    (plus : Bool) (S : Finset (ℕ×ℕ)) (hS : ∀ u∈S, 1≤u.1 ∧ u.1≤A ∧ 1≤u.2 ∧ u.1.Coprime N)
    (hrange : ∀ u∈S,Y^2<reflectedEndpoint plus N u ∧ reflectedEndpoint plus N u≤X) :
    ∑ u∈S,|properPowerCorrection (reflectedEndpoint plus N u)|/(Real.sqrt u.1*Real.sqrt (reflectedEndpoint plus N u))≤
      endpointPowerPrice N B Y X E := by
  classical
  let q := reflectedEndpoint plus N
  let T := S.filter (fun u => properPowerCorrection (q u)≠0)
  let sq (u : ℕ×ℕ) := ∃ x∈Icc Y X,q u=x^2
  let w (u : ℕ×ℕ) := 1/(Real.sqrt u.1*Real.sqrt (q u))
  have hY2 : 1≤Y^2 := one_le_pow₀ hY
  have hsum : (∑ u∈S,|properPowerCorrection (q u)|/(Real.sqrt u.1*Real.sqrt (q u)))≤∑ u∈T,w u := by
    rw [sum_filter]
    apply sum_le_sum fun u hu => ?_
    by_cases hc : properPowerCorrection (q u)=0
    · simp [hc]
    · obtain ⟨p,e,hp,he,_,hval⟩ := proper_power_correction_support (hY2.trans_lt (hrange u hu).1) hc
      have he' : (1:ℝ)≤e := by exact_mod_cast (show 1≤e by omega)
      rw [ite_eq_left hc,hval,abs_of_nonneg (by positivity)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (one_div_le_one_div_of_le zero_lt_one he').trans_eq (by norm_num)
  apply hsum.trans
  rw [←sum_filter_add_sum_filter_not T sq w]
  have hs (u : ℕ×ℕ) (hu : u∈T) : u∈S := (mem_filter.mp hu).1
  have hsq := reflected_square_endpoint_mass hA hB hY hYX hX plus (T.filter sq)
    (fun u hu => hS u (hs u (mem_filter.mp hu).1)) (fun u hu => (mem_filter.mp hu).2)
  apply add_le_add hsq
  apply reflected_higher_endpoint_mass hA hY plus (T.filter (fun u => ¬sq u))
    (fun u hu => by have h := hS u (hs u (mem_filter.mp hu).1); exact ⟨h.1,h.2.1,h.2.2.1⟩)
  intro u hu
  obtain ⟨hut,hno⟩ := mem_filter.mp hu
  have hr := hrange u (hs u hut)
  have hn := hY2.trans_lt hr.1
  obtain ⟨p,e,hp,he,hq,_⟩ := proper_power_correction_support hn (mem_filter.mp hut).2
  have hpX : p≤X := (Nat.le_self_pow (by omega : e≠0) p).trans (hq ▸ hr.2)
  have he3 : 3≤e := by
    by_contra! he'
    have heq : e=2 := by omega
    have hpower : q u=p^2 := by simpa [heq] using hq
    have hpy : Y≤p := by
      by_contra! h
      have hle := Nat.pow_le_pow_left h.le 2
      exact (not_le_of_gt hr.1) (hpower.le.trans hle)
    exact hno ⟨p,mem_Icc.mpr ⟨hpy,hpX⟩,hpower⟩
  have heX : e≤E := by
    have h₂ : 0<Real.log 2 := Real.log_pos (by norm_num)
    have hlow := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤p by exact_mod_cast hp.two_le)
    have hhigh := Real.log_le_log (Nat.cast_pos.mpr (Nat.zero_lt_one.trans hn)) (Nat.cast_le.mpr hr.2)
    rw [hq,Nat.cast_pow,Real.log_pow] at hhigh
    exact_mod_cast (mul_le_mul_iff_left₀ h₂).mp ((mul_le_mul_of_nonneg_left hlow (Nat.cast_nonneg (α:=ℝ) e)).trans (hhigh.trans hE))
  exact ⟨(Nat.le_self_pow (by decide) Y).trans hr.1.le,e,mem_Icc.mpr ⟨he3,heX⟩,p,mem_Icc.mpr ⟨hp.pos,hpX⟩,hq⟩

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.proper_power_endpoint_mass
