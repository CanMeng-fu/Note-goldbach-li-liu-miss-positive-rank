import RemotePrimeSampleDifference
import RemoteSelbergFixedNorm
import RemoteSelbergBulkTransfer
import RemoteLowRemoval

noncomputable section
open ConditionalGoldbach Finset Filter LiLiuRemoteReflection
open scoped Topology

namespace LiLiuRemoteSelberg

/-- Replacing the finite prime-power polynomial by its prime terms only
changes the Gram form by a prescribed amount outside a small subspace. -/
theorem eventually_prime_gram_transfer {D c K θ η : ℝ} (hD : 1≤D)
    (hc : 0<c) (hK : 0≤K) (hθ : 0<θ) (hη : 0<η) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → GRH N →
      ∀ (r : ℕ) (t : Fin r → ℝ), (∀ j, |t j| ≤ K*Real.log N) →
      let s := fun j => line (c/Real.log N) (t j)
      ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
        (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W):ℝ) ≤ (r:ℝ)*θ ∧
        ∀ z ∈ W, |‖∑ j, z j • oddSample (longSample N D (s j))‖^2 -
          ‖∑ j, z j • oddSample (primeLongSample N D (s j))‖^2| ≤ η*(Real.log N)^2*‖z‖^2 := by
  obtain ⟨B,hB,hbound⟩ := eventually_longColumn_norm_fixed hc hK hD
  let q := Real.sqrt (θ/2)
  have hq : 0<q := Real.sqrt_pos.mpr (by positivity)
  have hq2 : q^2 = θ/2 := Real.sq_sqrt (by positivity)
  let M := B/q
  have hM : 0<M := div_pos hB hq
  let δ := min 1 (η/(2*M+1))
  have hδ : 0<δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ≤1 := min_le_left _ _
  have hδ2 : δ*(2*M+1) ≤ η := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hh : δ*(2*M+δ) ≤ η :=
    (mul_le_mul_of_nonneg_left (by linarith only [hδ1]) hδ.le).trans hδ2
  filter_upwards [hbound,eventually_long_sub_prime_sample hD (mul_pos hδ hq),
    eventually_ge_atTop (2:ℕ)] with N hb hd hn
  intro inst he hg r t ht s
  let L := Real.log (N:ℝ)
  have hL : 0<L := Real.log_pos (by exact_mod_cast hn)
  let G (j : Fin r) := oddSample (longSample N D (s j))
  let P (j : Fin r) := oddSample (primeLongSample N D (s j))
  have hG (j : Fin r) : ‖G j‖ ≤ B*L := hb inst he hg _ (ht j)
  have he' (j : Fin r) : ‖G j-P j‖ ≤ (δ*q)*L :=
    hd inst he (s j) (by
      have hr (x t : ℝ) : (line x t).re=x := by simp [line]
      rw [hr]; exact (div_pos hc hL).le)
  obtain ⟨W,hcod,hform⟩ := bulk_gram_transfer G P (mul_pos hM hL) (mul_pos hδ hL) hG he'
  refine ⟨W,?_,?_⟩
  · have h₁ : B*L/(M*L) = q := by dsimp [M]; field_simp
    have h₂ : δ*q*L/(δ*L) = q := by field_simp
    simpa only [h₁,h₂,hq2,show θ/2+θ/2 = θ by ring] using hcod
  · intro z hz
    apply (hform z hz).trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg ‖z‖)
    calc
      _ = (δ*(2*M+δ))*L^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (sq_nonneg L)

private theorem codim_intersection {r : ℕ} (U V : Submodule ℂ (EuclideanSpace ℂ (Fin r))) :
    (Module.finrank ℂ (_ ⧸ U ⊓ V):ℝ) ≤ (Module.finrank ℂ (_ ⧸ U):ℝ)+Module.finrank ℂ (_ ⧸ V) := by
  have h₁ := U.finrank_sup_add_finrank_inf_eq V
  have h₂ := (U ⊔ V).finrank_le
  have h₃ := U.finrank_quotient_add_finrank
  have h₄ := V.finrank_quotient_add_finrank
  have h₅ := (U ⊓ V).finrank_quotient_add_finrank
  exact_mod_cast (by omega : Module.finrank ℂ (_ ⧸ U ⊓ V) ≤ Module.finrank ℂ (_ ⧸ U)+Module.finrank ℂ (_ ⧸ V))

theorem eventually_prime_far_transfer {D a c K θ η : ℝ} (hD : 1≤D)
    (ha : 0<a) (ha2 : a<2) (hc : 0<c) (hK : 0≤K) (hθ : 0<θ) (hη : 0<η) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → GRH N →
      ∀ H : ℕ, 1≤H → H≤lowPowerMax N a →
      ∀ (r : ℕ) (t : Fin r → ℝ), (∀ j, |t j| ≤ K*Real.log N) →
      let s := fun j => line (c/Real.log N) (t j)
      ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
        (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W):ℝ) ≤ (r:ℝ)*θ ∧
        ∀ z ∈ W, |farOffDiagonal N H D s z - primeFarOffDiagonal N H D s z|
          ≤ η*(Real.log N)^2*‖z‖^2 := by
  have hθ' : 0<θ/3 := by positivity
  have hη' : 0<η/3 := by positivity
  filter_upwards [eventually_prime_gram_transfer hD hc hK hθ' hη',
    eventually_nonPrimeDiagonal_subspace hD hθ' hη',eventually_low_sub_prime_form ha ha2 hη' hθ',
    eventually_ge_atTop (4:ℕ)] with N hG hDiag hLow hn
  intro inst he hg H hH hH' r t ht s
  let X := Real.exp (D*Real.log N)
  have hL : 0<Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hX : 1<X := Real.one_lt_exp_iff.mpr (mul_pos (by linarith) hL)
  have hs (j : Fin r) : 0≤(s j).re := by
    have hr (x t : ℝ) : (line x t).re=x := by simp [line]
    rw [hr]; exact (div_pos hc hL).le
  obtain ⟨U,hU,eU⟩ := hG inst he hg r t ht
  obtain ⟨V,hV,eV⟩ := hDiag s hs
  obtain ⟨W,hW,eW⟩ := hLow he H hH hH' hX s hs
  refine ⟨(U ⊓ V) ⊓ W,?_,?_⟩
  · linarith only [codim_intersection (U ⊓ V) W,codim_intersection U V,hU,hV,hW]
  · intro z hz
    have h1 := eU z hz.1.1
    change |‖∑ j, z j • oddSample (longSample N D (s j))‖^2 -
      ‖∑ j, z j • oddSample (primeLongSample N D (s j))‖^2| ≤ _ at h1
    rw [long_synthesis_eq_residues he hn,prime_synthesis_energy he hn H D hX] at h1
    have h2 := eV z hz.1.2
    have h3 := eW z hz.2
    have h4 := long_sub_low_eq_far (N:=N) H D hX s z
    rw [far_eq_finite_add_off hn,finiteDiagonal_eq_prime_add_nonPrime] at h4
    have h5 : 0≤nonPrimeDiagonal N X s z := sum_nonneg fun n _ => by split <;> positivity
    dsimp only [X] at h3 h5
    obtain ⟨h₁,h₂⟩ := abs_le.mp h1
    obtain ⟨h₃,h₄⟩ := abs_le.mp h3
    apply abs_le.mpr
    constructor <;> linarith only [h₁,h₂,h₃,h₄,h2,h4,h5]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_prime_gram_transfer
#print axioms LiLiuRemoteSelberg.eventually_prime_far_transfer

