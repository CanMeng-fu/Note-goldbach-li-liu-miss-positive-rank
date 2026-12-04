import RemotePeriodicPrimeBands
import DilationShellMass

open Filter
open GoldbachSpectral435.FiniteDiscrepancy (residueSign offDiagonalSign)

namespace LiLiuRemoteSelberg

/-- The union of the periodic log bands around the conductor and the cutoff. -/
def endpointBands (c L D h : ℝ) (n : ℕ) : Prop :=
  periodicLogBand c L L h n ∨ periodicLogBand c L (D*L) h n

noncomputable instance (c L D h : ℝ) : DecidablePred (endpointBands c L D h) :=
  Classical.decPred _

theorem eventually_pruned_pair_geometry {h : ℝ} (hh : 0 < h) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      ∀ (c D : ℝ) (p q : ℕ), 0 < p → 0 < q → p ≠ q →
        Real.log p ≤ D*L → Real.log q ≤ D*L → residueSign N p q ≠ 0 →
        ¬endpointBands c L D h p → ¬endpointBands c L D h q →
        (1+h)*L < max (Real.log p) (Real.log q) ∧
          max (Real.log p) (Real.log q) < (D-h)*L := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hlog.eventually_ge_atTop (Real.log 2/h), eventually_ge_atTop (1 : ℕ)]
    with N hwide hN
  intro L c D p q hp hq hne hpD hqD hsign hpb hqb
  have hwidth : Real.log 2 ≤ h*L := by
    exact (div_le_iff₀ hh).mp hwide |>.trans_eq (mul_comm L h)
  have hadd : N ≤ p+q := by
    by_contra! hsmall
    have hz := LiLiuDilationShell.offDiagonalSign_eq_zero_of_add_lt hp hq hsmall
    exact hsign (by simpa [offDiagonalSign, hne] using hz)
  let n := max p q
  have hphase : Real.log n = max (Real.log p) (Real.log q) := by
    rcases le_total p q with h | h
    · rw [max_eq_right (Real.log_le_log (Nat.cast_pos.mpr hp) (Nat.cast_le.mpr h))]
      simp [n, h]
    · rw [max_eq_left (Real.log_le_log (Nat.cast_pos.mpr hq) (Nat.cast_le.mpr h))]
      simp [n, h]
  have hn : 0 < n := lt_of_lt_of_le hp (le_max_left ..)
  have habs (x : ℝ) (hex : ¬periodicLogBand c L x h n) : h*L < |Real.log n-x| := by
    apply lt_of_not_ge
    intro hx
    exact hex ⟨0, by simpa using hx⟩
  have hb : ¬endpointBands c L D h n := by
    rcases le_total p q with h | h
    · simpa [n, h] using hqb
    · simpa [n, h] using hpb
  have near := habs L (fun hband => hb (Or.inl hband))
  have far := habs (D*L) (fun hband => hb (Or.inr hband))
  have hn2 : (N : ℝ) ≤ 2*(n : ℝ) := by
    exact_mod_cast (show N ≤ 2*n by
      have hp' : p ≤ n := le_max_left .. 
      have hq' : q ≤ n := le_max_right ..
      omega)
  have hlower := Real.log_le_log (Nat.cast_pos.mpr hN) hn2
  rw [Real.log_mul (by norm_num) (Nat.cast_pos.mpr hn).ne'] at hlower
  change L ≤ Real.log 2 + Real.log n at hlower
  have hupper : Real.log n ≤ D*L := hphase.trans_le (max_le hpD hqD)
  rw [← hphase]
  constructor
  · rcases lt_abs.mp near with h | h <;> linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr hupper)] at far
    linarith

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_pruned_pair_geometry
