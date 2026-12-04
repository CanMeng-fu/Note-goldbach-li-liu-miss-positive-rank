import RemoteShortShiftReindex
import RemoteWeightedPairSplit

noncomputable section
open Finset
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

def shortShiftPrimes (N A : ℕ) := (Icc 1 A).filter (fun p => largePrimeAt N p ∧ p.Coprime N)

def shiftEndpointWeight (N M : ℕ) (w : ℕ → ℕ → ℝ) (p q : ℕ) : ℝ :=
  if q ∈ (Icc 1 M).filter (largePrimeAt N) then w p q else 0

def shortActualShifts (N M A : ℕ) (f : ℕ → ℂ) (w : ℕ → ℕ → ℝ) : ℂ :=
  ∑ p ∈ shortShiftPrimes N A, ∑ j ∈ Icc 1 (M+1),
    f p*((shiftEndpointWeight N M w p (j*N+p):ℂ)*conj (f (j*N+p)) -
      (shiftEndpointWeight N M w p (j*N-p):ℂ)*conj (f (j*N-p)))

/-- Signed difference of the two prime indicators with their original edge weights.
Only the smooth sample on the longer leg is evaluated at the common midpoint. -/
def shortImbalance (N M A : ℕ) (f F : ℕ → ℂ) (w : ℕ → ℕ → ℝ) : ℂ :=
  ∑ p ∈ shortShiftPrimes N A, ∑ j ∈ Icc 1 (M+1),
    f p*((shiftEndpointWeight N M w p (j*N+p)-shiftEndpointWeight N M w p (j*N-p):ℝ):ℂ)*
      conj (F (j*N))

end LiLiuRemoteSelberg
