import RemoteShortGram
import RemoteTiltModel
import RemotePrimeMeasure
import RemoteStripPower

noncomputable section
open Complex Finset ConditionalGoldbach LiLiuRemotePole LiLiuRemoteMoment
open scoped ComplexConjugate

namespace LiLiuRemoteShortGram

def shortModes (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter (fun n => 0 < n ∧ 2*n < N)

def shortCoefficient (N : ℕ) (γ : ℝ) (a : ℂ) (n : ℕ) : ℂ :=
  (mangoldt n : ℂ) / (n : ℂ)^(1/2 + (line 0 γ + stripWidth N a))

def actualShortGram (N : ℕ) [NeZero N] (γ : ℝ) (a c : ℂ) : ℂ :=
  ((2 / (N.totient : ℂ)) * ∑ χ ∈ oddCharacters N,
    (∑ n ∈ shortModes N, shortCoefficient N γ a n * χ n) *
    conj (∑ m ∈ shortModes N, shortCoefficient N γ c m * χ m)) / (Real.log N : ℂ)^2

private lemma conj_nat_cpow {n : ℕ} (hn : 0 < n) (v : ℂ) :
    conj ((n : ℂ)^v) = (n : ℂ)^(conj v) := by
  have h : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [Complex.cpow_def_of_ne_zero h, ← Complex.exp_conj, map_mul,
    ← Complex.natCast_log, conj_ofReal]

theorem short_coefficient_pair (N : ℕ) (γ : ℝ) (a c : ℂ) {n : ℕ}
    (hn : 0 < n) (hc : n.Coprime N) :
    shortCoefficient N γ a n * conj (shortCoefficient N γ c n) / (Real.log N : ℂ)^2 =
      (atomMass N n : ℂ) * tiltWeight (a+conj c) (atom N n) := by
  let u := a+conj c
  let t := Real.log n / Real.log N
  have ht : 0 ≤ t := div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
  have hne : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hadd : (1/2 + (line 0 γ + stripWidth N a)) +
      conj (1/2 + (line 0 γ + stripWidth N c)) = 1 + stripWidth N u := by
    simp only [map_add, map_div₀, map_one, map_ofNat, stripWidth, conj_ofReal, u,
      show conj (line 0 γ) = -line 0 γ by simp [line]]
    ring
  have hpair : shortCoefficient N γ a n * conj (shortCoefficient N γ c n) =
      (mangoldt n : ℂ)^2 / (n : ℂ)^(1+stripWidth N u) := by
    simp only [shortCoefficient, map_div₀, conj_ofReal, conj_nat_cpow hn, div_mul_div_comm,
      ← Complex.cpow_add _ _ hne, hadd, sq]
  have hpow : (n : ℂ)^(stripWidth N u) = Complex.exp (u * (t : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero hne, ← Complex.natCast_log]
    congr 1
    simp only [stripWidth,t,Complex.ofReal_div]
    ring
  rw [hpair, Complex.cpow_add _ _ hne, Complex.cpow_one, hpow]
  change _ = (atomMass N n : ℂ) * tiltWeight u (expCoordinate t)
  rw [tiltWeight_expCoordinate _ ht]
  have har : atomMass N n = (mangoldt n)^2 / n * Real.exp (-t) / (Real.log N)^2 := by
    rw [atomMass, shortWeight, ite_eq_left hc]
    simp only [t, neg_one_mul]
  rw [har]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
    Complex.ofReal_pow, Complex.ofReal_natCast]
  simp only [div_eq_mul_inv, mul_inv_rev, ← Complex.exp_neg]
  calc
    _ = (mangoldt n : ℂ)^2 * (n : ℂ)⁻¹ * ((Real.log N : ℂ)^2)⁻¹ *
        Complex.exp (-(u * (t : ℂ))) := by ring
    _ = _ := by
      rw [show -(u * (t : ℂ)) = -(t : ℂ) + (-(u-1) * (t : ℂ)) by ring, Complex.exp_add]
      ring

theorem actual_short_gram_eq (N : ℕ) [NeZero N] (hN : Even N) (hN4 : 4 ≤ N)
    (γ : ℝ) (a c : ℂ) :
    actualShortGram N γ a c = ∑' n : ℕ, if 2*n<N then
      (atomMass N n : ℂ)*tiltWeight (a+conj c) (atom N n) else 0 := by
  let S := (shortModes N).filter (fun n => n.Coprime N)
  have hm (n : ℕ) : n ∈ S ↔ 0<n ∧ 2*n<N ∧ n.Coprime N := by
    simp only [S, shortModes, Finset.mem_filter, Finset.mem_range]
    omega
  have hs : ∀ n ∈ shortModes N, 0 < n ∧ 2*n < N := fun _ hn => (Finset.mem_filter.mp hn).2
  rw [actualShortGram, odd_character_short_gram N hN hN4 _ hs, Finset.sum_div]
  let f (n : ℕ) := if 2*n<N then (atomMass N n : ℂ)*tiltWeight (a+conj c) (atom N n) else 0
  change (∑ n ∈ S, _) = ∑' n, f n
  rw [tsum_eq_sum (s := S) (fun n hn => ?_)]
  · apply Finset.sum_congr rfl
    intro n hn
    rcases (hm n).mp hn with ⟨npos,nshort,ncop⟩
    simpa only [f,ite_eq_left nshort] using short_coefficient_pair N γ a c npos ncop
  · by_cases hsmall : 2*n<N
    · by_cases hzero : n=0
      · subst n
        simp [f,atomMass,shortWeight,mangoldt]
      · have hnco : ¬n.Coprime N := fun h => hn ((hm n).mpr ⟨Nat.pos_of_ne_zero hzero,hsmall,h⟩)
        simp [f,atomMass,shortWeight,hnco]
    · simp [f,hsmall]

end LiLiuRemoteShortGram

#print axioms LiLiuRemoteShortGram.short_coefficient_pair
#print axioms LiLiuRemoteShortGram.actual_short_gram_eq
