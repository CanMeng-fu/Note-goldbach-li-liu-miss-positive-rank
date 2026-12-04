import RemoteLargePrimeEnergy
import RemoteTinyPrimeDiagonal

noncomputable section
open ConditionalGoldbach Finset Filter LiLiuRemoteReflection

namespace LiLiuRemoteSelberg

private theorem codim_inter_le {r : ℕ} (U V : Submodule ℂ (EuclideanSpace ℂ (Fin r))) :
    (Module.finrank ℂ (_ ⧸ U ⊓ V):ℝ) ≤ (Module.finrank ℂ (_ ⧸ U):ℝ)+Module.finrank ℂ (_ ⧸ V) := by
  have h₁ := U.finrank_sup_add_finrank_inf_eq V
  have h₂ := (U ⊔ V).finrank_le
  have h₃ := U.finrank_quotient_add_finrank
  have h₄ := V.finrank_quotient_add_finrank
  have h₅ := (U ⊓ V).finrank_quotient_add_finrank
  exact_mod_cast (by omega : Module.finrank ℂ (_ ⧸ U ⊓ V) ≤ Module.finrank ℂ (_ ⧸ U)+Module.finrank ℂ (_ ⧸ V))

theorem eventually_largePrime_far_transfer {D a c K θ η : ℝ} (hD : 1≤D)
    (ha : 0<a) (ha2 : a<2) (hc : 0<c) (hK : 0≤K) (hθ : 0<θ) (hη : 0<η) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → GRH N →
      ∀ H : ℕ, 1≤H → H≤lowPowerMax N a →
      ∀ (r : ℕ) (t : Fin r → ℝ), (∀ j, |t j| ≤ K*Real.log N) →
      let s := fun j => line (c/Real.log N) (t j)
      ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
        (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W):ℝ) ≤ (r:ℝ)*θ ∧
        ∀ z ∈ W, |primeFarOffDiagonal N H D s z - largePrimeFarOffDiagonal N H D s z| ≤
          η*(Real.log N)^2*‖z‖^2 := by
  classical
  let b := θ/3
  let e := η/3
  have hb : 0 < b := by dsimp [b]; positivity
  have he' : 0 < e := by dsimp [e]; positivity
  filter_upwards [eventually_largePrime_gram_transfer hD hc hK hb he',
    eventually_tiny_diagonal_subspace hb he',eventually_low_sifted_mass ha ha2
      (show 0 < b*e/4 by positivity),eventually_ge_atTop (4:ℕ)] with N hgram hdiag hmass hN
  intro inst he hg H hH hH' r t ht s
  let X := Real.exp (D*Real.log N)
  let L := Real.log (N:ℝ)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hX : 1 < X := Real.one_lt_exp_iff.mpr (mul_pos (by linarith) hL)
  have hs (j : Fin r) : 0 ≤ (s j).re := by
    have hr (x y : ℝ) : (line x y).re = x := by simp [line]
    rw [hr]; exact (div_pos hc hL).le
  let S := (range (⌊X⌋₊+1)).filter (fun p => p.Prime ∧ p.Coprime N ∧ p < tinyPrimeMax N)
  have hS : S ⊆ Icc 1 (tinyPrimeMax N) := by
    intro p hp
    obtain ⟨_,hpp,_,hpz⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨hpp.one_le,hpz.le⟩
  let mask (n m : ℕ) : ℂ := if n.Prime ∧ m.Prime ∧ (n < tinyPrimeMax N ∨ m < tinyPrimeMax N) then 1 else 0
  have hm (n m : ℕ) : ‖mask n m‖ ≤ 1 := by dsimp only [mask]; split <;> simp
  have hscale : 0 < e*L^2 := by positivity
  obtain ⟨U,hU,hu⟩ := hgram inst he hg r t ht
  obtain ⟨V,hV,hv⟩ := hdiag S hS hX s hs
  obtain ⟨W,hW,hw⟩ := masked_low_offDiagonal_of_mass hX hscale s hs mask hm (hmass he H hH hH')
  have hwcod : (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W):ℝ) ≤ (r:ℝ)*b := by
    apply (mul_le_mul_iff_left₀ hscale).mp
    exact hW.trans_eq (by dsimp only [L]; ring)
  refine ⟨(U ⊓ V) ⊓ W,?_,?_⟩
  · dsimp only [b] at hU hV hwcod
    linarith only [codim_inter_le (U ⊓ V) W,codim_inter_le U V,hU,hV,hwcod]
  · intro z hz
    have hG := hu z hz.1.1
    change |‖∑ j,z j • oddSample (primeLongSample N D (s j))‖^2 -
      ‖∑ j,z j • oddSample (largePrimeLongSample N D (s j))‖^2| ≤ _ at hG
    rw [prime_synthesis_energy he hN H D hX,large_prime_synthesis_energy he hN H D hX] at hG
    have hEq : primeFiniteDiagonal N X s z - largePrimeFiniteDiagonal N X s z =
        ∑ n ∈ S, ‖longResidueCoeff X s z n‖^2 := by
      unfold primeFiniteDiagonal largePrimeFiniteDiagonal
      rw [←sum_sub_distrib]
      dsimp only [S]
      rw [sum_filter]
      apply sum_congr rfl
      intro n _
      by_cases hp : n.Prime <;> by_cases hc' : n.Coprime N <;> by_cases hbig : tinyPrimeMax N ≤ n <;>
        simp [largePrimeAt,hp,hc',hbig,lt_iff_not_ge]
    have hd := hv z hz.1.2
    have h0 : 0 ≤ ∑ n ∈ S, ‖longResidueCoeff X s z n‖^2 := sum_nonneg fun n _ => sq_nonneg _
    have hLow : |primeLowOffDiagonal N H X s z - largePrimeLowOffDiagonal N H X s z| ≤ e*L^2*‖z‖^2 := by
      rw [prime_low_sub_large_eq_masked]
      exact hw z hz.2
    obtain ⟨g₁,g₂⟩ := abs_le.mp hG
    obtain ⟨l₁,l₂⟩ := abs_le.mp hLow
    dsimp only [e,X,L] at g₁ g₂ l₁ l₂ hEq hd h0
    apply abs_le.mpr
    constructor <;> linarith only [g₁,g₂,l₁,l₂,hEq,hd,h0]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_largePrime_far_transfer
