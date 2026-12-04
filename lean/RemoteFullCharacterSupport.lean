import RemoteSparseCharacterPrefix
import LiLiuFrozenConstants

noncomputable section
open Filter Finset
namespace LiLiuUniformCutoff

/-- Cancellation between the frozen Goldbach Euler factors and Euler's totient.
The surviving local factor at an odd prime is (p-1)^2/(p*(p-2)). -/
theorem singular_totient_floor : ∃ c : ℝ,0<c ∧ ∀ (N : ℕ) [NeZero N], Even N →
    c*N ≤ LiLiuPositiveRank.singularSeries N*(N.totient:ℝ) := by
  classical
  let T := ∏' p : ℕ, LiLiuPositiveRank.twinFactor p
  obtain ⟨c,hc,hfloor⟩ := LiLiuPositiveRank.frozen_product_and_floor.2
  have hT : 0<T := by
    have h := hc.trans_le (hfloor 1)
    simpa [LiLiuPositiveRank.singularSeries,T] using h
  refine ⟨T,hT,?_⟩
  intro N inst he
  let s := N.primeFactors.filter (2<·)
  let f (p : ℕ) : ℝ := 1-(p:ℝ)⁻¹
  let g (p : ℕ) : ℝ := ((p:ℝ)-1)/((p:ℝ)-2)
  have h2 : 2∈N.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,even_iff_two_dvd.mp he,NeZero.ne N⟩
  have hs : s=N.primeFactors.erase 2 := by
    ext p
    simp only [s,mem_filter,mem_erase]
    constructor
    · rintro ⟨hp,hl⟩
      exact ⟨by omega,hp⟩
    · rintro ⟨hne,hp⟩
      have := (Nat.prime_of_mem_primeFactors hp).two_le
      exact ⟨hp,by omega⟩
  have hphiQ := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors N)
  push_cast at hphiQ
  change (N.totient:ℝ)=(N:ℝ)*∏ p∈N.primeFactors,f p at hphiQ
  rw [←prod_erase_mul _ _ h2,←hs] at hphiQ
  have hf2 : f 2=1/2 := by norm_num [f]
  rw [hf2] at hphiQ
  have hlocal (p : ℕ) (hp : p∈s) : 1≤f p*g p := by
    have hl : (2:ℝ)<p := by exact_mod_cast (mem_filter.mp hp).2
    have hp0 : (0:ℝ)<p := by linarith
    dsimp only [f,g]
    field_simp
    nlinarith
  have hprod := one_le_prod₀ hlocal
  rw [prod_mul_distrib] at hprod
  change T*(N:ℝ) ≤ (2*T*(∏ p∈s,g p))*(N.totient:ℝ)
  rw [hphiQ]
  nlinarith only [mul_le_mul_of_nonneg_left hprod (mul_nonneg hT.le (Nat.cast_nonneg (α:=ℝ) N))]

open ConditionalGoldbach in
/-- At the frozen arithmetic variance scale, a common support for at least k
orthogonal character directions contains at least a constant times N/log(N)^3
characters. The constant is independent of the even modulus and shell. -/
theorem full_rank_character_support : ∃ C : ℝ,0<C ∧ ∀ (N : ℕ) [NeZero N], Even N →
    Real.exp 10<(N:ℝ) → 20≤Real.log N → GRH N →
    ∀ R : ℕ,0<R → 2*R+1≤N^5 →
    ∀ (s : Finset (Character N)),(∀ χ∈s,χ≠1) → ∀ (r k : ℕ),0<k → k≤r →
    ∀ (z : Fin r → EuclideanSpace ℂ s), Orthonormal ℂ z → ∀ a : ℝ,0<a →
      let F (i : Fin r) (j : ℕ) := inner ℂ (z i)
        (WithLp.toLp 2 (fun χ : s => centeredShell R (rawTerm χ.val) j) : EuclideanSpace ℂ s)
      (∀ i,a*LiLiuPositiveRank.singularSeries N*(R:ℝ)^2*(N.totient:ℝ) <
        (k:ℝ)*(∑ j∈range (R+1),‖F i j‖^2)) →
      a*N<C*(Real.log N)^3*s.card := by
  obtain ⟨D,hD,h⟩ := family_support_of_floor
  obtain ⟨c,hc,hcN⟩ := singular_totient_floor
  refine ⟨D/c,div_pos hD hc,?_⟩
  intro N inst he big h20 hg R hR hsize s hs r k hk hkr z hz a ha F hf
  have hv := h N big h20 hg R hR hsize s hs r (hk.trans_le hkr) z hz k
    (a*LiLiuPositiveRank.singularSeries N) hf
  have hp := hcN N he
  have hm := mul_le_mul_of_nonneg_left hp ha.le
  have h0 : 0≤a*(c*N) := by positivity
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  have hkr' : (k:ℝ)≤r := by exact_mod_cast hkr
  have hscaled := (mul_le_mul_of_nonneg_right hkr' h0).trans
    (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) r))
  have hcancel : (k:ℝ)*(a*(c*N))<(k:ℝ)*(D*(Real.log N)^3*s.card) := by
    nlinarith only [hv,hscaled]
  have hfinal := (mul_lt_mul_iff_right₀ hk').mp hcancel
  apply (mul_lt_mul_iff_left₀ hc).mp
  calc
    a*(N:ℝ)*c = a*(c*N) := by ring
    _ < D*(Real.log N)^3*s.card := hfinal
    _ = D/c*(Real.log N)^3*s.card*c := by field_simp

end LiLiuUniformCutoff
#print axioms LiLiuUniformCutoff.singular_totient_floor
#print axioms LiLiuUniformCutoff.full_rank_character_support
