import RemoteProductSieveBlock
import RemoteProductDyadicCover
import RemoteProductPowerRange
import RemoteWindowMassOrientation
import RemoteLowSieveFactor

noncomputable section
open Finset Filter

namespace LiLiuRemoteSelberg

def sievedProductCutoff (N : ℕ) (ρ : ℝ) : ℝ :=
  ((N:ℝ)*(Real.log N)^ρ)^2

/-- Absolute first moment for any fixed logarithmic enlargement of N². -/
theorem eventually_product_first_moment {D h ρ ε : ℝ} (hD : 1≤D) (hh : 0<h) (hρ : 0<ρ) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → ∀ w : ℕ→ℕ→ℝ,
      (∀ n m : ℕ, w n m≠0 → Real.exp (h*Real.log N)<(n:ℝ) ∧
        Real.exp (h*Real.log N)<(m:ℝ) ∧ (n:ℝ)*m ≤ sievedProductCutoff N ρ) →
        windowPairMass N D w≤2*C*Real.log N*(Real.log N)^ε*(Real.log N)^ρ := by
  let T := 2*D/h
  let C := (D/Real.log 2+1)*65824*T^2
  have hDp : 0 < D := by linarith
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hlogtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : 0 < C := by dsimp only [C,T]; positivity
  obtain ⟨H₀, hblock⟩ := product_sieve_block
  have hscale := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_singular_le_log_rpow ε hε, eventually_power_block_range hh hρ H₀,
    hscale.eventually_ge_atTop 1,
    eventually_ge_atTop (2:ℕ)] with N hsing hrange hL1 hn
  intro inst he w hw
  let L := Real.log N
  let A := Real.exp (h*L)
  let M := ⌊Real.exp (D*L)⌋₊
  let R := L^ρ
  let K := L^ε
  let P := sievedProductCutoff N ρ
  let F (n : ℕ) := ∑ m ∈ productPartners N M P n, lowAmplitude n*lowAmplitude m
  let g (n : ℕ) := if A < (n:ℝ) then F n else 0
  change 1 ≤ L at hL1
  have hL : 0 < L := by linarith
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hK : 0 < K := Real.rpow_pos_of_pos hL _
  have hR : 0 < R := Real.rpow_pos_of_pos hL _
  have hM1 : 1 ≤ M := Nat.le_floor (by exact_mod_cast
    (Real.one_le_exp (by positivity : 0 ≤ D*L)))
  have hmpos : 0 < (M:ℝ) := Nat.cast_pos.mpr hM1
  have hlogM := (Real.log_le_log hmpos (Nat.floor_le (Real.exp_pos (D*L)).le)).trans_eq
    (Real.log_exp _)
  have hF (n : ℕ) : 0 ≤ F n := sum_nonneg fun m _ =>
    mul_nonneg (lowAmplitude_nonneg n) (lowAmplitude_nonneg m)
  have hg (n : ℕ) : 0 ≤ g n := by dsimp only [g]; split_ifs <;> simp [hF]
  let B := 65824*K*T^2*R
  have hdy := product_dyadic_cover (M:=M) (A:=A) (B:=B) g hg
    (fun n hn => ite_eq_right (not_lt.mpr hn)) (show 0 ≤ B by dsimp only [B]; positivity)
  have hall : (∑ n ∈ Icc 1 M, g n) ≤ ((Nat.log 2 M:ℝ)+1)*B := by
    apply hdy
    intro i _ hA
    let H := 2^i
    obtain ⟨h₀,hH,hlog,hsize⟩ := hrange H hA
    have hpos : 0 < (H:ℝ) := Nat.cast_pos.mpr (by omega)
    have hlogs : Real.log M ≤ T*Real.log H := hlogM.trans
      ((show D*L = T*((h/2)*L) by dsimp only [T]; field_simp).le.trans
        (mul_le_mul_of_nonneg_left hlog hT))
    have hs (j : ℕ) (hj : j ∈ Icc 1 ⌊2*((N:ℝ)*R)^2/((N:ℝ)*H)⌋₊) :
        Conjectures.Goldbach.ShiftPairSieve.Foundation.CentralSelberg.singular (j*N) ≤ K := by
      obtain ⟨hjpos,hjmax⟩ := mem_Icc.mp hj
      have hjr := ((show (j:ℝ) ≤ _ by exact_mod_cast hjmax).trans
        (Nat.floor_le (show 0 ≤ 2*((N:ℝ)*R)^2/((N:ℝ)*H) by positivity)))
      have hjr' := (le_div_iff₀ (mul_pos hN hpos)).mp hjr
      change 2*R^2 ≤ (H:ℝ) at hsize
      have hcross : (j:ℝ)*((N:ℝ)*H) ≤ (N:ℝ)*((N:ℝ)*H) := by
        linarith only [hjr',mul_le_mul_of_nonneg_left hsize (sq_nonneg (N:ℝ))]
      have hjN : j ≤ N := by exact_mod_cast (mul_le_mul_iff_left₀ (mul_pos hN hpos)).mp hcross
      apply hsing
      · exact Nat.mul_pos hjpos (by omega)
      · simpa only [pow_two] using Nat.mul_le_mul_right N hjN
    exact (sum_le_sum (g:=F) (fun n _ => by dsimp only [g]; split_ifs <;> simp [hF])).trans
      (hblock h₀ hH (by omega : 0 < N) he hK.le hT hR.le hlogs hs)
  have hcount : (Nat.log 2 M:ℝ)+1 ≤ (D/Real.log 2+1)*L := by
    have h1 := (natLog_two_le_real_log_div M).trans (div_le_div_of_nonneg_right hlogM hlogtwo.le)
    exact (add_le_add h1 hL1).trans_eq (by ring)
  have htotal := (window_mass_le_twice_upper D A P w hw).trans
    (mul_le_mul_of_nonneg_left (hall.trans (mul_le_mul_of_nonneg_right hcount
      (show 0 ≤ B by dsimp only [B]; positivity))) (by norm_num))
  exact htotal.trans_eq (by dsimp only [B,C,K,R,L]; ring)

/-- For endpoints above a fixed positive conductor power, the absolute mass
of pairs up through N²(log N)^(2ρ) is little-o of (log N)². -/
theorem eventually_sieved_product_mass {D h ρ η : ℝ}
    (hD : 1 ≤ D) (hh : 0 < h) (hρ : 0 < ρ) (hρ' : ρ < 1) (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → ∀ w : ℕ → ℕ → ℝ,
      (∀ n m : ℕ, w n m ≠ 0 → Real.exp (h*Real.log N) < (n:ℝ) ∧
        Real.exp (h*Real.log N) < (m:ℝ) ∧ (n:ℝ)*m ≤ sievedProductCutoff N ρ) →
      windowPairMass N D w ≤ η*(Real.log N)^2 := by
  let ε := (1-ρ)/2
  have hε : 0<ε := by dsimp [ε]; linarith
  obtain ⟨C,hC,hs⟩ := eventually_product_first_moment hD hh hρ hε
  filter_upwards [hs,eventually_product_power_budget hε hρ (show ε+ε+ρ=1 by dsimp [ε]; ring) hC hη] with N hs hb
  intro inst he w hw
  exact (hs inst he w hw).trans hb

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_sieved_product_mass
#print axioms LiLiuRemoteSelberg.eventually_product_first_moment
