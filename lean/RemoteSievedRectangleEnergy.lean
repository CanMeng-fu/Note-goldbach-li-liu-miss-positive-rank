import RemoteLogRectangleScale
import RemoteLogNeighborEnergy

noncomputable section
open Finset Filter

namespace LiLiuRemoteSelberg

def shortLongRange (N : ℕ) (h : ℝ) (p q : ℕ) :=
  Real.exp (h*Real.log N)<(p:ℝ) ∧ 2*p≤N ∧ (N:ℝ)*Real.log N≤q

private theorem row_data {N : ℕ} {D W : ℝ} {i j : ℕ×ℕ} (hj : j∈logNeighbors N D W i) :
    let M := ⌊Real.exp (D*Real.log N)⌋₊
    j.1.Prime ∧ j.2.Prime ∧ j.1≤M ∧ j.2≤M ∧ |Real.log j.1-Real.log i.1|<W ∧
    |Real.log j.2-Real.log i.2|<W ∧ ((j.1:ZMod N)=j.2 ∨ (j.1:ZMod N)=-(j.2:ZMod N)) := by
  obtain ⟨he,h₁,h₂⟩ := mem_filter.mp hj
  have g := off_edge_geometry he
  obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp he).1
  exact ⟨(show largePrimeAt N j.1 from (mem_filter.mp hp).2).1,(show largePrimeAt N j.2 from (mem_filter.mp hq).2).1,
    g.2.1,g.2.2.2.1,h₁,h₂,g.2.2.2.2.2.2⟩

private theorem local_budget {ρ ε C η : ℝ} (hε : 0<ε) (hη : 0<η) (heq : 4*ε+2*ρ=3) :
    ∀ᶠ N : ℕ in atTop, let L := Real.log N
      C*L*(L^ε)*(L^ρ)*(L^ε)*(L^ρ)/L^2 ≤ η*L^2 := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hl.eventually_gt_atTop 0,((tendsto_rpow_atTop (show 0<ε+ε by linarith)).comp hl).eventually_ge_atTop (C/η)]
    with N hpos hpow
  intro L
  change 0<L at hpos
  change C/η≤L^(ε+ε) at hpow
  have hx := (div_le_iff₀ hη).mp hpow
  have hid : L^(ε+ε)*L*(L^ε)*(L^ρ)*(L^ε)*(L^ρ)=L^4 := by
    calc
      _ = L^(ε+ε)*L^(1:ℝ)*(L^ε)*(L^ρ)*(L^ε)*(L^ρ) := by rw [Real.rpow_one]
      _ = L^((ε+ε+1+ε+ρ+ε+ρ):ℝ) := by repeat rw [←Real.rpow_add hpos]
      _ = _ := by rw [show ε+ε+1+ε+ρ+ε+ρ=4 by linarith only [heq]]; norm_num
  apply (div_le_iff₀ (sq_pos_of_pos hpos)).mpr
  calc
    _ ≤ (L^(ε+ε)*η)*L*(L^ε)*(L^ρ)*(L^ε)*(L^ρ) := by gcongr
    _ = η*(L^(ε+ε)*L*(L^ε)*(L^ρ)*(L^ε)*(L^ρ)) := by ring
    _ = _ := by rw [hid]; ring

/-- For any exponent rho<3/2, the entire true rectangle energy of a low
product mask on the two short-long orientations is o(L²), uniformly in height. -/
theorem eventually_sieved_rectangle_energy {D h ρ η : ℝ} (hD : 1≤D) (hh : 0<h)
    (hρ : 0<ρ) (hρ' : ρ<3/2) (hη : 0<η) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → let L := Real.log N
      ∀ σ v H : ℝ, 0≤σ → 0<H → H≤1/L → ∀ w : ℕ→ℕ→ℝ, (∀ p q,|w p q|≤1) →
      (∀ p q, w p q≠0 → (p:ℝ)*q ≤ sievedProductCutoff N ρ ∧ (shortLongRange N h p q ∨ shortLongRange N h q p)) →
      |localEdgeEnergy N D σ v H w|≤η*L^2 := by
  let ε := (3-2*ρ)/4
  have hε : 0<ε := by dsimp [ε]; linarith only [hρ']
  obtain ⟨C,hC,hs⟩ := eventually_log_rectangle_mass hD hh hε
  obtain ⟨A,hA,hm⟩ := eventually_product_first_moment hD hh hρ hε
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hs,hm,local_budget (C:=2*A*C) hε hη (show 4*ε+2*ρ=3 by dsimp [ε]; ring),
    hl.eventually_ge_atTop 1,eventually_ge_atTop (2:ℕ)] with N hs hm hb hL hN
  intro inst he L σ v H hσ hH hW w hw hw'
  let R := L^ρ
  have hLp : 0<L := zero_lt_one.trans_le hL
  have hR : 0<R := Real.rpow_pos_of_pos hLp _
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hX : 1<Real.exp (D*L) := Real.one_lt_exp_iff.mpr (mul_pos (zero_lt_one.trans_le hD) hLp)
  let B := C*L^ε*R/L^2
  have hB : 0≤B := by dsimp only [B]; positivity
  have both {p q : ℕ} (hr : shortLongRange N h p q) : Real.exp (h*L)<(p:ℝ) ∧ Real.exp (h*L)<(q:ℝ) := by
    obtain ⟨hp,hp',hq⟩ := hr
    have hx : (N:ℝ)≤q := (le_mul_of_one_le_right hn.le hL).trans hq
    exact ⟨hp,hp.trans_le ((Nat.cast_le.mpr (by omega : p≤N)).trans hx)⟩
  have fm := hm inst he w (by
    intro p q h
    obtain ⟨hp,hx⟩ := hw' p q h
    rcases hx with h|h
    · exact ⟨(both h).1,(both h).2,hp⟩
    · exact ⟨(both h).2,(both h).1,hp⟩)
  have hrow (i : ℕ×ℕ) (hi : i∈offHeightEdges N D) (hnz : w i.1 i.2≠0) :
      (∑ j∈logNeighbors N D (1/L) i,lowAmplitude j.1*lowAmplitude j.2)≤B := by
    let E := logNeighbors N D (1/L) i
    obtain ⟨hpq,range⟩ := hw' i.1 i.2 hnz
    have hroot : Real.sqrt (i.1:ℝ)*Real.sqrt i.2≤(N:ℝ)*R := by
      apply (sq_le_sq₀ (by positivity) (by positivity)).mp
      simpa only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] using (show (i.1:ℝ)*i.2≤((N:ℝ)*R)^2 from hpq)
    have price : C*L^ε*(Real.sqrt i.1*Real.sqrt i.2)/((N:ℝ)*L^2)≤B := calc
      _ ≤ C*L^ε*((N:ℝ)*R)/((N:ℝ)*L^2) := by gcongr
      _ = _ := by dsimp [B]; field_simp
    have g := off_edge_geometry hi
    rcases range with h|h
    · exact (hs he i.1 i.2 h.1.le h.2.1 h.2.2 g.2.2.2.1 E (fun _ hj => row_data hj)).trans price
    · have hx := hs he i.2 i.1 h.1.le h.2.1 h.2.2 g.2.1 (E.image Prod.swap) (by
        rintro j hj
        obtain ⟨f,hf,rfl⟩ := mem_image.mp hj
        obtain ⟨p,q,pM,qM,hx,hy,hr⟩ := row_data hf
        refine ⟨q,p,qM,pM,hy,hx,?_⟩
        change (f.2:ZMod N)=f.1 ∨ (f.2:ZMod N)=-(f.1:ZMod N)
        exact hr.imp Eq.symm (fun hn => by rw [hn,neg_neg]))
      rw [sum_image (fun a _ b _ h => Prod.swap_injective h)] at hx
      simpa only [Prod.fst_swap,Prod.snd_swap,mul_comm] using hx.trans (by simpa only [mul_comm (Real.sqrt (i.2:ℝ))] using price)
  have htot := local_energy_of_neighbor_mass hX hσ hH hW v w hw hrow
  apply htot.trans ((mul_le_mul_of_nonneg_right fm hB).trans ?_)
  change 2*A*L*L^ε*R*B≤η*L^2
  exact (le_of_eq (by dsimp only [B,R]; ring)).trans hb

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_sieved_rectangle_energy
