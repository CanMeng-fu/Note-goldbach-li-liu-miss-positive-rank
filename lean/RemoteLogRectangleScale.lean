import RemoteLogRectangleWeight
import RemoteSievedProductMass

noncomputable section
open Finset Filter
open Conjectures.Goldbach.ShiftPairSieve.Foundation

namespace LiLiuRemoteSelberg

/-- The local row estimate is uniform in all centers with a polynomially
large short endpoint and q at least N log N. -/
theorem eventually_log_rectangle_mass {D h ε : ℝ} (hD : 1≤D) (hh : 0<h) (hε : 0<ε) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ N : ℕ in atTop, Even N → let L := Real.log N
      let M := ⌊Real.exp (D*L)⌋₊
      ∀ p q : ℕ, Real.exp (h*L)≤(p:ℝ) → 2*p≤N → (N:ℝ)*L≤q → q≤M →
        ∀ E : Finset (ℕ×ℕ), (∀ e∈E,e.1.Prime ∧ e.2.Prime ∧ e.1≤M ∧ e.2≤M ∧
          |Real.log e.1-Real.log p|<1/L ∧ |Real.log e.2-Real.log q|<1/L ∧
          ((e.1:ZMod N)=e.2 ∨ (e.1:ZMod N)=-(e.2:ZMod N))) →
          (∑ e∈E,lowAmplitude e.1*lowAmplitude e.2) ≤
            C*L^ε*(Real.sqrt p*Real.sqrt q)/((N:ℝ)*L^2) := by
  let T := 4*D/h
  let C := 1151920*(D+2)^ε*T^2
  have hDp := zero_lt_one.trans_le hD
  have hT : 0<T := by dsimp [T]; positivity
  have hC : 0<C := by dsimp [C]; positivity
  obtain ⟨A₀,hs⟩ := log_rectangle_mass
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hex := (tendsto_exp_mul_div_rpow_atTop 1 (h/2) (half_pos hh)).comp hl
  obtain ⟨K,hK⟩ := eventually_atTop.mp (eventually_singular_le_log_rpow ε hε)
  refine ⟨C,hC,?_⟩
  filter_upwards [hl.eventually_ge_atTop 16,hex.eventually_ge_atTop 1,
    eventually_power_block_range (half_pos hh) zero_lt_one A₀,eventually_ge_atTop (max 2 K)] with N h16 hex hA hn
  intro he L M p q hp hpn hq hqM E hE
  have hn' : 2≤N := (le_max_left ..).trans hn
  have hNr : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  change 16≤L at h16
  have hlp : 0<L := by linarith only [h16]
  change 1≤Real.exp ((h/2)*L)/L^(1:ℝ) at hex
  rw [Real.rpow_one,one_le_div hlp] at hex
  have hpL : L≤(p:ℝ) := hex.trans ((Real.exp_le_exp.mpr (by nlinarith only [mul_pos hh hlp])).trans hp)
  have hqL : L≤(q:ℝ) := (le_mul_of_one_le_left hlp.le (by exact_mod_cast (show 1≤N by omega))).trans hq
  let A := logBoxLength L p
  have hgeo := log_box_geometry h16 hpL
  have hgeom := log_box_geometry h16 hqL
  have hsplit : Real.exp ((h/2)*L)*Real.exp ((h/2)*L) = Real.exp (h*L) := by rw [←Real.exp_add]; congr 1; ring
  have ha : Real.exp ((h/2)*L)≤(p:ℝ)/L := (le_div_iff₀ hlp).mpr
    ((mul_le_mul_of_nonneg_left hex (Real.exp_pos _).le).trans (hsplit.trans_le hp))
  obtain ⟨hA0,hA1,hlogA,_⟩ := hA A (by
    have hlow := hgeo.2.2.1
    change 2*(p:ℝ)/L≤A at hlow
    rw [mul_div_assoc] at hlow
    linarith only [ha,hlow,Nat.cast_nonneg (α:=ℝ) A,div_nonneg (Nat.cast_nonneg (α:=ℝ) p) hlp.le])
  have hNM : N≤M := Nat.le_floor ((Real.exp_log hNr).symm.le.trans (Real.exp_le_exp.mpr (le_mul_of_one_le_left hlp.le hD)))
  have hMr := hNr.trans_le (Nat.cast_le.mpr hNM)
  have hlogM := (Real.log_le_log hMr (Nat.floor_le (Real.exp_pos (D*L)).le)).trans_eq (Real.log_exp _)
  have hlogs : Real.log M≤T*Real.log A := by
    apply hlogM.trans
    calc
      D*L=T*((h/2/2)*L) := by dsimp [T]; field_simp; norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hlogA hT.le
  have hsing (j : ℕ) (hj : j∈rectangleShiftSet N (logBoxOrigin L q) (logBoxLength L q)) :
      CentralSelberg.singular (j*N) ≤ (D+2)^ε*L^ε := by
    have hj₁ := (mem_Icc.mp (mem_filter.mp hj).1).1
    have hj₂ := (mem_filter.mp hj).2.2
    have hgeo' := hgeom.1
    have hjN : j*N≤3*M := by omega
    have hMpos : 0<M := by omega
    have hM3 : K≤3*M := by omega
    have hs' := hK (3*M) hM3 (j*N) (Nat.mul_pos hj₁ (by omega)) (hjN.trans (Nat.le_self_pow (by decide : 2≠0) _))
    have hlog3 : Real.log 3≤2 := by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
    have hl3 : Real.log (3*M:ℕ) ≤ (D+2)*L := by
      rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num : (3:ℝ)≠0) hMr.ne']
      linarith only [hlog3,hlogM,h16]
    exact hs'.trans ((Real.rpow_le_rpow (Real.log_natCast_nonneg _) hl3 hε.le).trans_eq
      (Real.mul_rpow (by linarith : 0≤D+2) hlp.le))
  have hh' := hs (M:=M) (by omega : 0<N) he h16 hpL hpn hq
    (show 0≤(D+2)^ε*L^ε by positivity) hT.le hA0 hA1 hlogs hsing E hE
  exact hh'.trans_eq (by dsimp only [C]; ring)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_log_rectangle_mass
