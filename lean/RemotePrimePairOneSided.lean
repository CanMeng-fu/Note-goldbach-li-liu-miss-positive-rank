import RemoteLargePrimeEnergy
import RemoteStripDiagonal
import RemoteTraceTailSubspace
import RemoteDiagonalTailMass

noncomputable section
open Finset ConditionalGoldbach Filter LiLiuRemotePole LiLiuRemoteReflection
open scoped Topology ComplexConjugate

namespace LiLiuRemoteSelberg

private theorem diagonal_mass_at_real (N : ℕ) {σ : ℝ} (hσ : 0<σ) :
    (∑' a : ℕ, diagonalCoefficient N a*((a+1:ℕ):ℝ)^(-2*σ)) =
      (diagonalSeries N ((2*σ:ℝ):ℂ)).re := by
  let z : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ => (1:ℂ))
  have h := analytic_diagonal_rows N hσ (fun _ : Fin 1 => 0) z
  have hz (j : Fin 1) : z j=1 := rfl
  have he : line σ 0+conj (line σ 0)=((2*σ:ℝ):ℂ) := by simp [line,two_mul]
  simpa only [analyticDiagonal,Fintype.sum_unique,hz,one_mul,Complex.ofReal_zero,mul_zero,
    Complex.cpow_zero,norm_one,one_pow,mul_one,map_one,he] using h

private theorem diagonal_dominates_pairs {N r : ℕ} [NeZero N] (he : Even N) (hn : 4≤N)
    {D σ : ℝ} (hX : 1<Real.exp (D*Real.log N)) (hσ : 0<σ) (t : Fin r → ℝ)
    (z : EuclideanSpace ℂ (Fin r)) :
    ‖∑ j,z j • oddSample (largePrimeLongSample N D (line σ (t j)))‖^2 -
      analyticDiagonal N (fun j => line σ (t j)) z ≤
      largePrimeFarOffDiagonal N 0 D (fun j => line σ (t j)) z := by
  let X := Real.exp (D*Real.log N)
  let s (j : Fin r) := line σ (t j)
  have hfin : largePrimeFiniteDiagonal N X s z ≤ finiteDiagonal N X s z := by
    unfold largePrimeFiniteDiagonal finiteDiagonal
    apply sum_le_sum fun n _ => ?_
    split_ifs with hp hu hu <;> first | exact le_rfl | positivity | tauto
  have han : 0 ≤ analyticDiagonal N s z - finiteDiagonal N X s z := by
    rw [analytic_sub_finite_eq_tsum N hσ hX t z]
    exact tsum_nonneg fun a => mul_nonneg (diagonalTailTerm_nonneg N hX σ a) (sq_nonneg _)
  have h := large_prime_synthesis_energy he hn 0 D hX s z
  change _ = largePrimeFarOffDiagonal N 0 D s z + largePrimeFiniteDiagonal N X s z +
      largePrimeLowOffDiagonal N 0 X s z at h
  have hz : largePrimeLowOffDiagonal N 0 X s z = 0 := by
    simp [largePrimeLowOffDiagonal,maskedLowOffDiagonal]
  rw [hz,add_zero] at h
  change ‖∑ j,z j • oddSample (largePrimeLongSample N D (s j))‖^2 -
    analyticDiagonal N s z ≤ largePrimeFarOffDiagonal N 0 D s z
  linarith only [han,hfin,h]

/-- One subspace controls every cutoff and every common translation of the same grid.
The coefficient can approach 1/(4 c² θ) for any discarded proportion θ. -/
theorem eventually_one_sided_pair_floor {c θ η : ℝ} (hc : 0<c) (hθ : 0<θ)
    (hscale : 1<(2*c)^2*(θ*η)) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → ∀ (r : ℕ) (t : Fin r → ℝ),
      ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
        (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W):ℝ) ≤ (r:ℝ)*θ ∧
        ∀ (v D : ℝ), 0<D → ∀ z ∈ W,
          let s (j : Fin r) := line (c/Real.log N) (t j+v)
          ‖∑ j,z j • oddSample (largePrimeLongSample N D (s j))‖^2 - η*(Real.log N)^2*‖z‖^2 ≤
            largePrimeFarOffDiagonal N 0 D s z := by
  have hη : 0<η := by
    by_contra! h
    linarith only [hscale,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (2*c))
      (mul_nonpos_of_nonneg_of_nonpos hθ.le h)]
  have hlim := LiLiuRemoteDiagonal.strip_diagonal_tendsto_one ((2*c:ℝ):ℂ)
    (by simpa only [Complex.ofReal_re] using mul_pos (by norm_num : (0:ℝ)<2) hc)
  have hre := (Complex.continuous_re.tendsto (1:ℂ)).comp hlim
  filter_upwards [hre.eventually_le_const hscale,eventually_ge_atTop (4:ℕ)] with N hh hn
  intro inst he r t
  let L := Real.log N
  let σ := c/L
  let w (a : ℕ) := diagonalCoefficient N a*((a+1:ℕ):ℝ)^(-2*σ)
  let p (a : ℕ) (j : Fin r) : ℂ := ((a+1:ℕ):ℂ)^(-Complex.I*(t j))
  have hL : 0<L := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hσ := div_pos hc hL
  have hw (a : ℕ) : 0≤w a := mul_nonneg (diagonalCoefficient_nonneg _ _) (Real.rpow_nonneg (by positivity) _)
  have hp (a : ℕ) (j : Fin r) : ‖p a j‖≤1 := by
    dsimp only [p]
    rw [Complex.norm_natCast_cpow_of_pos (Nat.succ_pos a)]
    simp
  have heq : stripWidth N ((2*c:ℝ):ℂ) = ((2*σ:ℝ):ℂ) := by
    dsimp [stripWidth,σ,L]
    push_cast
    ring
  change ((stripWidth N ((2*c:ℝ):ℂ))^2*diagonalSeries N _).re ≤ _ at hh
  rw [heq,←Complex.ofReal_pow,Complex.re_ofReal_mul] at hh
  have hm : ∑' a,w a ≤ θ*η*L^2 := by
    rw [show ∑' a,w a = _ from diagonal_mass_at_real N hσ]
    have h := mul_le_mul_of_nonneg_left hh (sq_nonneg L)
    have hcoef : L^2*(2*σ)^2 = (2*c)^2 := by dsimp [σ]; field_simp
    rw [←mul_assoc,hcoef] at h
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos (by positivity : 0<2*c))).mp
    linarith only [h]
  have hτα := mul_pos hη (sq_pos_of_pos hL)
  obtain ⟨W,hd,hW⟩ := trace_tail_subspace w p hw (diagonalCoefficient_power_summable N σ hσ) hp hτα
  refine ⟨W,?_,?_⟩
  · apply (mul_le_mul_iff_left₀ hτα).mp
    exact (hd.trans (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _))).trans_eq (by ring)
  · intro v D hD z hz
    have ha := hW z hz
    change (∑' a : ℕ, diagonalCoefficient N a*((a+1:ℕ):ℝ)^(-2*σ)*
      ‖∑ j,z j*((a+1:ℕ):ℂ)^(-Complex.I*(t j))‖^2) ≤ η*L^2*‖z‖^2 at ha
    rw [analytic_diagonal_rows N hσ t z] at ha
    have hshift : analyticDiagonal N (fun j => line σ (t j+v)) z =
        analyticDiagonal N (fun j => line σ (t j)) z := by
      unfold analyticDiagonal
      have he' (i j : Fin r) : line σ (t i+v)+conj (line σ (t j+v)) =
          line σ (t i)+conj (line σ (t j)) := by
        simp [line,map_add,map_mul]
        ring
      simp only [he']
    have hf := diagonal_dominates_pairs he hn (D:=D)
      (Real.one_lt_exp_iff.mpr (mul_pos hD hL)) hσ (fun j => t j+v) z
    rw [hshift] at hf
    change ‖∑ j,z j • oddSample (largePrimeLongSample N D (line σ (t j+v)))‖^2 -
      η*L^2*‖z‖^2 ≤ _
    linarith only [hf,ha]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_one_sided_pair_floor
