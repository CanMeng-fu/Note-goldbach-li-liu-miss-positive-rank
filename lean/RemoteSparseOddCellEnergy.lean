import RemoteCellSampleIdentity
import RemoteShellApproximationScale

noncomputable section
open Filter Finset ConditionalGoldbach LiLiuRemoteReflection

namespace LiLiuRemoteSelberg

private theorem row_zero_nonunit {N a : ℕ} (he : Even N) (hN : 4≤N) (ha : a<N) (hna : ¬a.Coprime N)
    (I : Finset ℕ) (hI : ∀ j∈I,1≤j) (b : ℕ→ℂ) : cellIndicatorRow N I b a=0 := by
  have : NeZero N := ⟨by omega⟩
  have hn : ¬N.Prime := fun hp => by rcases (Nat.dvd_prime hp).mp he.two_dvd with h|h <;> omega
  have hunit {p : ℕ} (hNp : N≤p) (hp : p.Prime) : IsUnit (p:ZMod N) := by
    apply (ZMod.isUnit_iff_coprime p N).mpr
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    have heq : p=N := Nat.le_antisymm (Nat.le_of_dvd (by omega) h) hNp
    exact hn (heq ▸ hp)
  unfold cellIndicatorRow
  apply sum_eq_zero fun j hj => ?_
  have hjN : N≤j*N := by simpa only [one_mul] using Nat.mul_le_mul_right N (hI j hj)
  have h₁ : a∉cellPlus N j := by
    intro hx
    have hu := hunit (hjN.trans (Nat.le_add_right (j*N) a)) (mem_filter.mp hx).2
    exact hna ((ZMod.isUnit_iff_coprime a N).mp (by simpa using hu))
  have h₂ : a∉cellMinus N j := by
    intro hx
    have htop : a≤(j+1)*N := by rw [Nat.add_one_mul]; omega
    have hl : N≤(j+1)*N-a := by rw [Nat.add_one_mul]; omega
    have hu := hunit hl (mem_filter.mp hx).2
    have hneg : IsUnit (-(a:ZMod N)) := by simpa [Nat.cast_sub htop] using hu
    exact hna ((ZMod.isUnit_iff_coprime a N).mp ((IsUnit.neg_iff _).mp hneg))
  simp [h₁,h₂]

theorem cell_sample_norm_sq {N : ℕ} [NeZero N] (he : Even N) (hN : 4≤N) (I : Finset ℕ)
    (hI : ∀ j∈I, 1≤j ∧ j≤N) (b : ℕ→ℂ) :
    2*(shellPrimeNorm (N:=N) (selectedCellPrimes N I) (fun p => b (p/N)))^2 =
      ∑ a∈range N,‖cellIndicatorRow N I b a‖^2 := by
  let F (a : ℕ) := ‖cellIndicatorRow N I b a‖^2
  let R := (range N).filter (fun a => a.Coprime N)
  have hb : (∑ u : (ZMod N)ˣ,F (u:ZMod N).val) = ∑ a∈R,F a := by
    refine sum_bij' (s:=(univ : Finset (ZMod N)ˣ)) (t:=R) (fun u _ => (u:ZMod N).val)
      (fun a ha => ZMod.unitOfCoprime a (show a.Coprime N from (mem_filter.mp ha).2)) ?_ ?_ ?_ ?_ ?_
    · intro u _
      exact mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),(ZMod.isUnit_iff_coprime _ _).mp (by simp)⟩
    · intros; exact mem_univ _
    · intro u _
      apply Units.ext
      rw [ZMod.coe_unitOfCoprime,ZMod.natCast_zmod_val]
    · intro a ha
      rw [ZMod.coe_unitOfCoprime,ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp ha).1)]
    · intros; rfl
  rw [shellPrimeNorm,←signed_residue_rows_parseval N he hN (selectedCellPrimes N I) (fun p => b (p/N))]
  refine (sum_congr rfl (g:=fun u : (ZMod N)ˣ => F (u:ZMod N).val) fun u _ =>
    congrArg (fun v : ℂ => ‖v‖^2) (cell_signed_sample_row hN I (fun j hj => (hI j hj).2) b u)).trans ?_
  exact hb.trans (sum_subset (filter_subset ..) fun a ha hn => by
    have hna : ¬a.Coprime N := fun hh => hn (mem_filter.mpr ⟨ha,hh⟩)
    dsimp only [F]
    rw [row_zero_nonunit he hN (mem_range.mp ha) hna I (fun j hj => (hI j hj).1) b]
    simp)

theorem eventually_sparse_odd_cell_energy {η : ℝ} (hη : 0<η) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → ∀ I : Finset ℕ, (∀ j∈I, 1≤j ∧ j^3≤N) →
      65824*(I.card:ℝ)*(Real.log N)^η≤Real.log N → ∀ b : ℕ→ℂ,
        ((N:ℝ)/(16*Real.log N))*(∑ j∈I,‖b j‖^2) ≤
          (shellPrimeNorm (N:=N) (selectedCellPrimes N I) (fun p => b (p/N)))^2 := by
  filter_upwards [eventually_sparse_cell_gram hη,eventually_ge_atTop (4:ℕ)] with N h hn
  intro inst he I hI hs b
  have hb := h he I hI hs b
  have hbound (j : ℕ) (hj : j∈I) : 1≤j ∧ j≤N := by
    have hh := hI j hj
    exact ⟨hh.1,(Nat.le_pow (by decide : 0<3)).trans hh.2⟩
  rw [←cell_sample_norm_sq he hn I hbound] at hb
  rw [show (N:ℝ)/(8*Real.log N)=2*((N:ℝ)/(16*Real.log N)) by ring,mul_assoc] at hb
  exact (mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2)).mp hb

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.cell_sample_norm_sq
#print axioms LiLiuRemoteSelberg.eventually_sparse_odd_cell_energy
