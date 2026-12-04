import RemoteTailGridApproximation
import RemoteMissingBandRows
import RemoteSelbergQuadraticError

noncomputable section
open Filter Finset Complex ConditionalGoldbach
open scoped Topology ComplexConjugate

namespace LiLiuRemoteSelberg

/-- An entire period of omitted unramified primes supplies a positive lower
bound for the actual diagonal loss in every direction of the growing grid. -/
theorem eventually_tail_diagonal_floor {a c : ℝ} (ha : 0<a) (hc : 0<c) (hlen : 1/c≤a) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      ∀ r : ℕ, (r:ℝ)≤2*L^2 → ∀ D : ℝ, 0<D → D≤a →
        ∀ z : EuclideanSpace ℂ (Fin r), let s := fun j : Fin r => gridPoint c L j
          (a*Real.exp (-4*c*a)/(2*c))*L^2*‖z‖^2 ≤
            analyticDiagonal N s z-finiteDiagonal N (Real.exp (D*L)) s z := by
  let b := a*Real.exp (-4*c*a)/c
  have hb : 0<b := by dsimp [b]; positivity
  filter_upwards [eventually_tail_grid_entries (a:=a) (c:=c) ha hc (show 0<b/4 by positivity),
    eventually_ge_atTop (2:ℕ)] with N hentry hN
  intro L r hr D hD hDa z s
  let M (i j : Fin r) := primeBand N (Real.exp (a*L)) (Real.exp (2*a*L)) (s i+conj (s j))
  let J (i j : Fin r) := tailBandIntegral a c i j
  let Q (A : Matrix (Fin r) (Fin r) ℂ) := (∑ i,∑ j,z i*conj (z j)*A i j).re
  have hmodel : b*‖z‖^2≤Q J := tailBandIntegral_lower ha hc hlen z
  have hscaled : Q (fun i j => (L:ℂ)^2*J i j) = L^2*Q J := by
    simp only [Q,show ∀ v w : ℂ,v*((L:ℂ)^2*w)=(L:ℂ)^2*(v*w) by intros; ring,←mul_sum]
    rw [←Complex.ofReal_pow,Complex.re_ofReal_mul]
  have hdiff := quadratic_entry_error_le M (fun i j => (L:ℂ)^2*J i j) (show 0≤b/4 by positivity)
    (hentry r hr) z
  change |Q M-Q (fun i j => (L:ℂ)^2*J i j)| ≤ _ at hdiff
  rw [hscaled] at hdiff
  have hd := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr
    (show 0≤b/4 by positivity)) (sq_nonneg ‖z‖)
  have hlo : (b/2)*L^2*‖z‖^2 ≤ Q M := by
    linarith only [(abs_le.mp hdiff).1,hd,mul_le_mul_of_nonneg_left hmodel (sq_nonneg L)]
  have hband := remote_prime_band_le_diagonal_loss hN hc hD hDa z
  change Q M ≤ _ at hband
  exact (show (a*Real.exp (-4*c*a)/(2*c))*L^2*‖z‖^2=(b/2)*L^2*‖z‖^2 by
    dsimp only [b]; ring).le.trans (hlo.trans hband)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_tail_diagonal_floor
