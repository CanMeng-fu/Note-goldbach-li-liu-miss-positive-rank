import RemoteReflectedDiagonalScale
import RemotePrimeImbalanceTransfer

noncomputable section
open Finset Filter
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)

namespace LiLiuRemoteSelberg

def reflectedLongPart (N A : ℕ) (δ ρ h κ : ℝ) (p q : ℕ) : ℝ :=
  if reflectedNear N (reflectionWidth N κ) p q then longWindowWeight N A δ ρ h p q else 0

def spacedLongPart (N A : ℕ) (δ ρ h κ : ℝ) (p q : ℕ) : ℝ :=
  if reflectedNear N (reflectionWidth N κ) p q then 0 else longWindowWeight N A δ ρ h p q

theorem long_parts_add (N A : ℕ) (δ ρ h κ : ℝ) (p q : ℕ) :
    reflectedLongPart N A δ ρ h κ p q + spacedLongPart N A δ ρ h κ p q = longWindowWeight N A δ ρ h p q := by
  unfold reflectedLongPart spacedLongPart
  split_ifs <;> simp

theorem eventually_spaced_long_support {h δ ρ κ : ℝ} (hh : 0<h) (hδ : 0<δ) (hκ : 0<κ) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      let A := ⌊Real.exp ((1-h)*L)⌋₊
      ∀ p q : ℕ, 0<p → p<q → residueSign N p q≠0 → spacedLongPart N A δ ρ h κ p q≠0 →
        p+reflectionWidth N κ < q ∧ Real.exp ((1+h)*L)<(p:ℝ) ∧ (p:ℝ)*q<Real.exp ((2+δ)*L) := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hx := (tendsto_exp_mul_div_rpow_atTop κ (h/4) (by positivity)).comp hl
  filter_upwards [eventually_long_window_support (ρ:=ρ) hh hδ,eventually_large_shift_pair_geometry hh,
    hx.eventually_ge_atTop 2,hl.eventually_ge_atTop 1,eventually_ge_atTop (2:ℕ)] with N hlong hgeom hx hL1 hn
  intro L A p q hp hpq hsign hw
  let H := reflectionWidth N κ
  let J := ⌊Real.exp ((h/4)*L)⌋₊
  change 1≤L at hL1
  have hL := zero_lt_one.trans_le hL1
  have hN : 0<(N:ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow : 1≤L^κ := Real.one_le_rpow hL1 hκ.le
  change 2≤Real.exp ((h/4)*L)/L^κ at hx
  have hbig := (le_div_iff₀ (Real.rpow_pos_of_pos hL κ)).mp hx
  have hfloor := Nat.lt_floor_add_one (Real.exp ((h/4)*L))
  change Real.exp ((h/4)*L)<(J:ℝ)+1 at hfloor
  have hJ : L^κ≤(J:ℝ) := by linarith only [hbig,hpow,hfloor]
  have hHJ : H≤J*N := Nat.ceil_le.mpr (by
    push_cast
    simpa only [mul_comm (N:ℝ)] using mul_le_mul_of_nonneg_left hJ hN.le)
  have hnot : ¬reflectedNear N H p q := by
    intro hr
    exact hw (ite_eq_left hr)
  have hweight : longWindowWeight N A δ ρ h p q ≠ 0 := by
    change (if reflectedNear N H p q then 0 else longWindowWeight N A δ ρ h p q)≠0 at hw
    rwa [ite_eq_right hnot] at hw
  have hcut : A<p ∧ A<q := by by_contra h; exact hweight (ite_eq_right h)
  have horig : largeShiftWindowWeight N δ ρ h p q ≠ 0 := by
    simpa only [longWindowWeight,ite_eq_left hcut] using hweight
  have hlarge : largeShiftPair N h p q := by by_contra hh'; exact horig (ite_eq_right hh')
  obtain ⟨hp',_,_,hprod⟩ := hlong p q hp (hp.trans hpq) hcut.1 hcut.2 horig
  refine ⟨?_,hp',hprod⟩
  by_contra! hclose
  obtain ⟨j,hj,hleft|hright⟩ := hgeom p q hp hpq hsign hlarge
  · have hlt := Nat.mul_lt_mul_of_pos_right hj (show 0<N by omega)
    change J*N < j*N at hlt
    change q≤p+H at hclose
    omega
  · have hJN : ((J*N:ℕ):ℝ) ≤ Real.exp ((1+h)*L) := by
      push_cast
      apply (mul_le_mul_of_nonneg_right (Nat.floor_le (Real.exp_pos _).le) hN.le).trans
      rw [show (N:ℝ)=Real.exp L from (Real.exp_log hN).symm,←Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [mul_pos hh hL]
    have hHp : H≤p := by exact_mod_cast (Nat.cast_le.mpr hHJ : (H:ℝ)≤(J*N:ℕ)).trans (hJN.trans hp'.le)
    exact hnot ⟨⟨j,by simpa only [mul_comm] using hright⟩,by omega,hclose,by omega,by omega⟩

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.long_parts_add
#print axioms LiLiuRemoteSelberg.eventually_spaced_long_support
