import RemoteLogRectangle

noncomputable section
open Finset ConditionalGoldbach
open Conjectures.Goldbach.ShiftPairSieve.Foundation

namespace LiLiuRemoteSelberg

private theorem local_amplitude {p q M u v : ℕ} (hp : 0<p) (hq : 0<q)
    (hu : u.Prime) (hv : v.Prime) (hu' : u≤M) (hv' : v≤M) (hx : (p:ℝ)≤2*u) (hy : (q:ℝ)≤2*v) :
    lowAmplitude u*lowAmplitude v≤2*(Real.log M)^2/(Real.sqrt p*Real.sqrt q) := by
  have ha : 0<Real.sqrt (p:ℝ)*Real.sqrt q := by positivity
  have hb : 0<Real.sqrt (u:ℝ)*Real.sqrt v := by positivity [hu.pos,hv.pos]
  have hd : Real.sqrt (p:ℝ)*Real.sqrt q≤2*(Real.sqrt u*Real.sqrt v) := by
    apply (sq_le_sq₀ ha.le (by positivity)).mp
    simp only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    have hh := mul_le_mul hx hy (Nat.cast_nonneg (α:=ℝ) q) (by positivity : 0≤2*(u:ℝ))
    linarith only [hh]
  have hlog : Real.log u*Real.log v≤(Real.log M)^2 := by
    rw [sq]
    exact mul_le_mul (Real.log_le_log (Nat.cast_pos.mpr hu.pos) (Nat.cast_le.mpr hu'))
      (Real.log_le_log (Nat.cast_pos.mpr hv.pos) (Nat.cast_le.mpr hv')) (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
  rw [lowAmplitude,lowAmplitude,ArithmeticFunction.vonMangoldt_apply_prime hu,ArithmeticFunction.vonMangoldt_apply_prime hv,div_mul_div_comm]
  apply (div_le_div_iff₀ hb ha).mpr
  have hh := mul_le_mul hlog hd ha.le (sq_nonneg _)
  linarith only [hh]

/-- In a logarithmic rectangle of width 1/L in each coordinate the absolute
pair mass is at most a constant times K sqrt(pq)/(N L²). -/
theorem log_rectangle_mass :
    ∃ A₀ : ℕ, ∀ {N p q M : ℕ} {L K T : ℝ}, 0<N → Even N → 16≤L → L≤(p:ℝ) →
      2*p≤N → (N:ℝ)*L≤q → 0≤K → 0≤T → A₀≤logBoxLength L p → 1<logBoxLength L p →
      Real.log M≤T*Real.log (logBoxLength L p) →
      (∀ j∈rectangleShiftSet N (logBoxOrigin L q) (logBoxLength L q),CentralSelberg.singular (j*N)≤K) →
      ∀ E : Finset (ℕ×ℕ), (∀ e∈E,e.1.Prime ∧ e.2.Prime ∧ e.1≤M ∧ e.2≤M ∧
        |Real.log e.1-Real.log p|<1/L ∧ |Real.log e.2-Real.log q|<1/L ∧
        ((e.1:ZMod N)=e.2 ∨ (e.1:ZMod N)=-(e.2:ZMod N))) →
      (∑ e∈E,lowAmplitude e.1*lowAmplitude e.2) ≤
        1151920*K*T^2*(Real.sqrt p*Real.sqrt q)/((N:ℝ)*L^2) := by
  obtain ⟨A₀,hcount⟩ := short_rectangle_prime_count
  refine ⟨A₀,?_⟩
  intro N p q M L K T hn he hL hp hpn hq hK hT hA hA1 hlog hsing E hE
  let A := logBoxLength L p
  let B := logBoxLength L q
  have hNr : 0<(N:ℝ) := Nat.cast_pos.mpr hn
  have hLp : 0<L := by linarith only [hL]
  have hqL : L≤(q:ℝ) := (le_mul_of_one_le_left hLp.le (by exact_mod_cast hn : (1:ℝ)≤N)).trans hq
  have hp' : 0<p := Nat.cast_pos.mp (hLp.trans_le hp)
  have hq' : 0<q := Nat.cast_pos.mp (hLp.trans_le hqL)
  have hden : 0<Real.sqrt (p:ℝ)*Real.sqrt q := by positivity
  obtain ⟨hU,hwidth,_,hgeo⟩ := log_box_geometry hL hp
  obtain ⟨_,hwidth',_,hgeo'⟩ := log_box_geometry hL hqL
  have hb : (B:ℝ)/N+3≤10*(q:ℝ)/(N*L) := by
    apply (le_div_iff₀ (mul_pos hNr hLp)).mpr
    have hh := (le_div_iff₀ hLp).mp hwidth'
    change (B:ℝ)*L≤7*q at hh
    have hcancel : ((B:ℝ)/N+3)*(N*L)=(B:ℝ)*L+3*((N:ℝ)*L) := by field_simp
    rw [hcancel]
    linarith only [hh,hq]
  have cnt := hcount hn he hA (hU.trans hpn) E K hK hsing (by
    intro e h
    obtain ⟨hu,hv,_,_,h₁,h₂,hres⟩ := hE e h
    obtain ⟨u,hu'⟩ := hgeo _ hu.pos h₁
    obtain ⟨v,hv'⟩ := hgeo' _ hv.pos h₂
    have hlt : e.1<N := (mem_Ico.mp u).2.trans_le (hU.trans hpn)
    have hNv : (N:ℝ)≤e.2 := by
      have hh := mul_le_mul_of_nonneg_left hL hNr.le
      linarith only [hh,hq,hv',hNr]
    exact ⟨u,v,hlt.trans_le (Nat.cast_le.mp hNv),hu,hv,hres⟩)
  let W := 2*(Real.log M)^2/(Real.sqrt p*Real.sqrt q)
  have hW : 0≤W := by dsimp only [W]; positivity
  have per (e : ℕ×ℕ) (h : e∈E) : lowAmplitude e.1*lowAmplitude e.2≤W := by
    obtain ⟨hu,hv,hu',hv',h₁,h₂,_⟩ := hE e h
    exact local_amplitude hp' hq' hu hv hu' hv' (hgeo _ hu.pos h₁).2 (hgeo' _ hv.pos h₂).2
  have hw : 0<Real.log (A:ℝ) := Real.log_pos (by exact_mod_cast hA1)
  have hlog2 := pow_le_pow_left₀ (Real.log_natCast_nonneg M) hlog 2
  have hh := mul_le_mul_of_nonneg_right cnt hW
  apply (sum_le_sum per).trans
  rw [sum_const,nsmul_eq_mul]
  apply hh.trans
  change 8228*((B:ℝ)/N+3)*A*K/(Real.log A)^2*W≤_
  calc
    _ ≤ 8228*(10*(q:ℝ)/(N*L))*(7*(p:ℝ)/L)*K/(Real.log A)^2*
        (2*(T*Real.log A)^2/(Real.sqrt p*Real.sqrt q)) := by dsimp only [W,A] at *; gcongr
    _ = _ := by
      field_simp [hw.ne',hden.ne',hNr.ne',hLp.ne']
      ring_nf
      simp only [Real.sq_sqrt (Nat.cast_nonneg _)]
      ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.log_rectangle_mass
