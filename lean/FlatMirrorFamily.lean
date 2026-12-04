import FlatMirrorProfile
import FlatMirrorTiles
import MirrorEnergyUpper
import LiLiuCentralSignedMass

noncomputable section
open LiLiuPositiveRank Filter MeasureTheory Finset ArithmeticFunction
namespace LiLiuFlatMirror

def flatMass : ℝ := ∫ u : ℝ, profile u ^ 2
def unitMass (r : ℕ) : ℝ := 2*mirrorWidth r*flatMass

def flatFamily (r : ℕ) : (Fin (2*r) → ℝ) →ₗ[ℝ] (ℝ → ℝ) where
  toFun := tiles profile 1
  map_add' x y := by funext u; simp [tiles,add_mul,sum_add_distrib]
  map_smul' c x := by funext u; simp [tiles,mul_assoc,mul_sum]

theorem family_smooth {r : ℕ} (x : Fin (2*r) → ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (flatFamily r x) := by
  change ContDiff ℝ (⊤ : ℕ∞) (tiles profile 1 x)
  unfold tiles tile cell
  have hp := profile_smooth
  fun_prop

theorem family_support {r : ℕ} (hr : 0<r) (x : Fin (2*r) → ℝ) :
    tsupport (flatFamily r x) ⊆ Set.Icc (3/8:ℝ) (5/8) :=
  tiles_support hr (fun _ hu => profile_zero_of_notMem hu) 1 x

theorem family_reflect {r : ℕ} (x : Fin (2*r) → ℝ) (u : ℝ) :
    flatFamily r x (1-u) = flatFamily r x u := by
  change tiles profile 1 x (1-u) = tiles profile 1 x u
  simp [tiles,tile,add_comm]

private theorem int_sq {f : ℝ → ℝ} (hc : Continuous f) (hf : HasCompactSupport f) :
    Integrable (fun u => f u ^ 2) :=
  (hc.pow 2).integrable_of_hasCompactSupport (by simpa [sq] using hf.mul_right (f' := f))

private theorem compact_profile : HasCompactSupport profile :=
  HasCompactSupport.intro (K := Set.Icc (0:ℝ) 1) isCompact_Icc
    (fun _ hu => profile_zero_of_notMem (fun h => hu ⟨h.1.le,h.2.le⟩))

theorem family_mass {r : ℕ} (hr : 0 < r) (x : Fin (2*r) → ℝ) (hx : ∑ i, x i ^2 = 1) :
    (∫ u, flatFamily r x u ^2) = unitMass r := by
  have h := tiles_mass hr (fun _ hu => profile_zero_of_notMem hu)
    (int_sq profile_smooth.continuous compact_profile) (e:=1) (by norm_num) x
  change (∫ u, tiles profile 1 x u^2) = 2*mirrorWidth r*(∫ u, profile u^2)
  simpa only [hx,mul_one] using h

theorem family_energy {N r : ℕ} (hN : 1<N) (hr : 0<r) (x : Fin (2*r) → ℝ)
    (hx : ∑ i, x i^2 = 1) :
    physicalEnergy N (flatFamily r x) ≤ unitMass r * (Real.exp 2/(2*Real.pi)) *
      (3/4 + 68 * (r:ℝ)^2 * (1000/99)) := by
  have hz (u : ℝ) (hu : u ∉ Set.Ioo (0:ℝ) 1) : deriv profile u = 0 := by
    exact IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun v => by
      change profile u ≤ profile v
      rw [profile_zero_of_notMem hu]
      exact profile_nonneg v)
  have hi := int_sq (profile_smooth.continuous_deriv (by simp)) compact_profile.deriv
  have hd := tiles_mass hr hz hi (e := -1) (by norm_num) x
  rw [hx,mul_one] at hd
  have hder : (∫ u, deriv (flatFamily r x) u^2) =
      (mirrorWidth r)⁻¹^2 * (2*mirrorWidth r*(∫ u, deriv profile u^2)) := by
    change (∫ u, deriv (tiles profile 1 x) u^2) = _
    simp_rw [tiles_deriv_apply (profile_smooth.differentiable (by simp)) x,mul_pow]
    rw [integral_const_mul,hd]
  have hratio : (∫ u : ℝ, deriv profile u ^ 2) ≤ flatMass * (1000/99) := by
    have hm : 33/1000 ≤ flatMass := profile_mass_lower
    linarith only [hm,profile_deriv_energy_upper]
  have hmain := symmetric_physicalEnergy_le hN (family_smooth x) (family_support hr x) (family_reflect x)
  rw [family_mass hr x hx,hder] at hmain
  apply hmain.trans
  have hwidth := mirrorWidth_pos hr
  have hh := mul_le_mul_of_nonneg_left hratio (show 0 ≤
      Real.exp 2/(2*Real.pi)*(17/64)*((mirrorWidth r)⁻¹)^2*(2*mirrorWidth r) by positivity)
  unfold unitMass mirrorWidth at hh ⊢
  field_simp at hh ⊢
  nlinarith only [hh]

theorem family_loss {N r : ℕ} (hr : 0<r) (x : Fin (2*r) → ℝ) (hx : ∑ i, x i^2 = 1) :
    (∑ m ∈ (Ico 1 N).filter (fun m => Nat.Coprime m N), vonMangoldt m * vonMangoldt (N-m) *
      (flatFamily r x ((m:ℝ)/N))^2)/N ≤ centralMangoldtMass N := by
  unfold centralMangoldtMass
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  simp only [sum_filter]
  apply sum_le_sum
  intro m _
  have hb := tiles_sup hr (fun _ hu => profile_zero_of_notMem hu) abs_profile_le_one x ((m:ℝ)/N)
  change (flatFamily r x ((m:ℝ)/N))^2 ≤ _ at hb
  rw [hx] at hb
  have hw : 0 ≤ vonMangoldt m * vonMangoldt (N-m) := mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
  split_ifs with h₁ h₂ h₂
  · exact mul_le_of_le_one_right hw hb
  · rw [image_eq_zero_of_notMem_tsupport (fun hu => h₂ (family_support hr x hu))]
    simp
  · exact hw
  · exact le_rfl

theorem family_loss_sixteenth {N r : ℕ} (hr : 0<r) (x : Fin (2*r) → ℝ) (hx : ∑ i, x i^2 = 1) :
    (∑ m ∈ (Ico 1 N).filter (fun m => Nat.Coprime m N), vonMangoldt m * vonMangoldt (N-m) *
      (flatFamily r x ((m:ℝ)/N))^2)/N ≤ centralMangoldtMass N/16 := by
  unfold centralMangoldtMass
  rw [div_right_comm _ (N:ℝ) (16:ℝ)]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  rw [sum_div]
  simp only [sum_filter]
  apply sum_le_sum
  intro m _
  have hb := tiles_sup_bound hr (fun _ hu => profile_zero_of_notMem hu) abs_profile_le_quarter x ((m:ℝ)/N)
  change (flatFamily r x ((m:ℝ)/N))^2 ≤ _ at hb
  rw [hx] at hb
  have hw : 0 ≤ vonMangoldt m * vonMangoldt (N-m) := mul_nonneg vonMangoldt_nonneg vonMangoldt_nonneg
  split_ifs with h₁ h₂ h₂
  · have h := mul_le_mul_of_nonneg_left hb hw
    linarith only [h]
  · rw [image_eq_zero_of_notMem_tsupport (fun hu => h₂ (family_support hr x hu))]
    simp
  · exact div_nonneg hw (by norm_num)
  · exact le_rfl

end LiLiuFlatMirror
#print axioms LiLiuFlatMirror.family_energy
#print axioms LiLiuFlatMirror.family_loss
#print axioms LiLiuFlatMirror.family_loss_sixteenth
