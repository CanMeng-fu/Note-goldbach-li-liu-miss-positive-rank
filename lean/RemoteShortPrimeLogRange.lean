import RemoteSpacedSlopeCorrelation

noncomputable section
open Finset ConditionalGoldbach

namespace LiLiuRemoteSelberg

private theorem short_frequency_window {N M A p j : ℕ} {δ ρ h : ℝ}
    (hn : 1<N) (hδ : 0<δ) (hp : 0<p) (hpA : p≤A) (hj : 0<j)
    (hw : shiftWindowEnvelope N M δ ρ h p (j*N+p)≠0) :
    let L := Real.log N
    let u := imbalanceFreq N (p,j)
    2*L+2*ρ*Real.log L-(A:ℝ)/N < u+2*Real.log p ∧
      u+2*Real.log p < (2+δ)*L := by
  intro L u
  let m := j*N
  let q := m+p
  let y := logProduct L p q
  have hN : 0<(N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hL : 0<L := Real.log_pos (by exact_mod_cast hn)
  have hNm : N ≤ m := by simpa only [m,one_mul] using Nat.mul_le_mul_right N (show 1≤j from hj)
  have hm : 0<(m:ℝ) := hN.trans_le (Nat.cast_le.mpr hNm)
  have hq : 0<(q:ℝ) := hm.trans_le (Nat.cast_le.mpr (Nat.le_add_right m p))
  have hp' : 0<(p:ℝ) := Nat.cast_pos.mpr hp
  change shiftWindowLo N ρ h p q*shiftWindowHi N M δ p q≠0 at hw
  obtain ⟨hlo,hhi⟩ := mul_ne_zero_iff.mp hw
  have hlo' : sievedProductCutoff N ρ < (p:ℝ)*q := by
    by_contra hn'
    exact hlo (by simp [shiftWindowLo,hn'])
  have hy : y<2+δ := by
    by_contra! hh
    have h1 := productRamp_one (half_pos hδ) (show 2+δ/2+δ/2 ≤ y by linarith)
    exact hhi (by change (if q≤M then 1 else 0)*(1-productRamp _ _ y)=0; rw [h1]; ring)
  have hr := Real.rpow_pos_of_pos hL ρ
  have hlo'' := Real.log_lt_log (sq_pos_of_pos (mul_pos hN hr)) hlo'
  change Real.log (((N:ℝ)*L^ρ)^2)<_ at hlo''
  rw [Real.log_pow,Real.log_mul hN.ne' hr.ne',Real.log_rpow hL,Real.log_mul hp'.ne' hq.ne'] at hlo''
  have hhi' : Real.log p+Real.log q < (2+δ)*L := (div_lt_iff₀ hL).mp hy
  let e := (A:ℝ)/N
  have he : 0≤e := by dsimp [e]; positivity
  have hpm : (p:ℝ)≤e*(m:ℝ) := by
    have hA : (A:ℝ)=e*N := (div_mul_cancel₀ _ hN.ne').symm
    exact (Nat.cast_le.mpr hpA).trans (hA.le.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hNm) he))
  have hmq : Real.log m ≤ Real.log q := Real.log_le_log hm (Nat.cast_le.mpr (Nat.le_add_right m p))
  have hqm : Real.log q ≤ Real.log m+e := by
    have hle : (q:ℝ)≤(1+e)*(m:ℝ) := by dsimp only [q]; push_cast; linarith only [hpm]
    have hh := Real.log_le_log hq hle
    rw [Real.log_mul (by positivity : (1+e)≠0) hm.ne'] at hh
    linarith only [hh,Real.log_le_sub_one_of_pos (by positivity : 0<1+e)]
  change 2*L+2*ρ*Real.log L-e < Real.log m-Real.log p+2*Real.log p ∧
    Real.log m-Real.log p+2*Real.log p < (2+δ)*L
  change 2*(L+ρ*Real.log L)<Real.log p+Real.log q at hlo''
  constructor <;> linarith only [hlo'',hhi',hmq,hqm]

/-- A near-frequency pair of nonzero true coefficients forces the two
short primes into the same logarithmic band. -/
theorem short_prime_log_range {N M A p j q k r : ℕ} {δ ρ h γ X σ : ℝ}
    (hn : 1<N) (hδ : 0<δ) (hp : 0<p) (hpA : p≤A) (hj : 0<j)
    (hq : 0<q) (hqA : q≤A) (hk : 0<k) (t : Fin r → ℝ) (z : EuclideanSpace ℂ (Fin r))
    (hpw : imbalanceHeightCoeff N X σ t z (shiftWindowEnvelope N M δ ρ h) p j≠0)
    (hqw : imbalanceHeightCoeff N X σ t z (shiftWindowEnvelope N M δ ρ h) q k≠0)
    (hgap : abs (imbalanceFreq N (p,j)-imbalanceFreq N (q,k))<γ) :
    2*abs (Real.log p-Real.log q) < δ*Real.log N-2*ρ*Real.log (Real.log N)+γ+(A:ℝ)/N := by
  have hw {s l : ℕ} (hb : imbalanceHeightCoeff N X σ t z (shiftWindowEnvelope N M δ ρ h) s l≠0) :
      shiftWindowEnvelope N M δ ρ h s (l*N+s)≠0 := by
    intro hzero
    exact hb (by simp [imbalanceHeightCoeff,hzero])
  obtain ⟨hp₁,hp₂⟩ := short_frequency_window hn hδ hp hpA hj (hw hpw)
  obtain ⟨hq₁,hq₂⟩ := short_frequency_window hn hδ hq hqA hk (hw hqw)
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hgap
  rcases le_total (Real.log p) (Real.log q) with hle|hle
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    linarith only [hp₁,hp₂,hq₁,hq₂,h₁,h₂]
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith only [hp₁,hp₂,hq₁,hq₂,h₁,h₂]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.short_prime_log_range
