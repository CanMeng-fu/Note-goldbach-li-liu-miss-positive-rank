import RemoteReflectedDiagonalSieve
import RemoteLowSieveFactor
import RemoteProductPowerRange

noncomputable section
open Finset Filter ConditionalGoldbach
open Conjectures.Goldbach.ShiftPairSieve.Foundation
open GoldbachSpectral435.FiniteDiscrepancy (residueSign)

namespace LiLiuRemoteSelberg

theorem reflected_diagonal_mass_bound :
    ∃ H₀ : ℕ, ∀ {N H : ℕ} {D B K : ℝ}, let M := ⌊Real.exp (D*Real.log N)⌋₊
      let Y := 2*H+1
      H₀≤Y → 0<H → 0<N → Even N → 0≤B → 0≤K → Real.log M≤B*Real.log Y →
      (∀ j∈Icc 1 (2*M), CentralSelberg.singular (j*N)≤K) →
      ∀ w : ℕ → ℕ → ℝ, (∀ p q, w p q≠0 → reflectedNear N H p q) →
        windowPairMass N D w ≤ 16456*((Y:ℝ)/N)*K*B^2*(1+Real.log (2*M:ℕ)) := by
  obtain ⟨H₀,hcell⟩ := reflected_diagonal_cell
  refine ⟨H₀,?_⟩
  intro N H D B K M Y h₀ hH hN he hB hK hlog hsing w hw
  let S := (range (M+1)).filter (largePrimeAt N)
  let P (p q : ℕ) := p≠q ∧ residueSign N p q≠0 ∧ w p q≠0
  let E := (S ×ˢ S).filter (fun e => P e.1 e.2)
  let F (e : ℕ×ℕ) := lowAmplitude e.1*lowAmplitude e.2
  let J := Icc 1 (2*M)
  let idx (e : ℕ×ℕ) := (e.1+e.2)/N
  let fiber (j : ℕ) := E.filter (fun e => idx e=j)
  have hm {p : ℕ} (hp : p∈S) : p.Prime ∧ p≤M :=
    ⟨(show largePrimeAt N p from (mem_filter.mp hp).2).1, Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)⟩
  have hnear {e : ℕ×ℕ} (he : e∈E) : reflectedNear N H e.1 e.2 :=
    hw e.1 e.2 (mem_filter.mp he).2.2.2
  have hsum {e : ℕ×ℕ} (he : e∈E) : idx e*N=e.1+e.2 := Nat.div_mul_cancel (hnear he).1
  have hj {e : ℕ×ℕ} (he : e∈E) : idx e∈J := by
    obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp he).1
    obtain ⟨hprime,hpM⟩ := hm hp
    have hqM := (hm hq).2
    have heq := hsum he
    have hp0 := hprime.pos
    have hpos : 0 < idx e := by by_contra! hz; rw [Nat.eq_zero_of_le_zero hz,zero_mul] at heq; omega
    exact mem_Icc.mpr ⟨hpos,(Nat.div_le_self ..).trans (by omega)⟩
  let C := 16456*((Y:ℝ)/N)*K*B^2
  have hC : 0≤C := by dsimp only [C]; positivity
  have hrow (j : ℕ) (hj' : j∈J) : ∑ e∈fiber j, F e ≤ C*(j:ℝ)⁻¹ := by
    let T := fiber j
    let d := j*N
    have hj0 := (mem_Icc.mp hj').1
    have hd : 0<d := Nat.mul_pos hj0 hN
    have hdvd : 2∣d := dvd_mul_of_dvd_right he.two_dvd _
    have heq {e : ℕ×ℕ} (het : e∈T) : d=e.1+e.2 := by
      have hu := hsum (mem_filter.mp het).1
      rwa [(mem_filter.mp het).2] at hu
    have hinj : Set.InjOn Prod.fst (T : Set (ℕ×ℕ)) := by
      intro x hx y hy hxy
      have hx' := heq hx
      have hy' := heq hy
      exact Prod.ext hxy (by change x.1=y.1 at hxy; omega)
    have hc := hcell (d:=d) (M:=M) h₀ hH hd hdvd (T.image Prod.fst) (by
      intro p hp
      obtain ⟨e,he,rfl⟩ := mem_image.mp hp
      have hx := (mem_filter.mp he).1
      obtain ⟨hn,hm'⟩ := mem_product.mp (mem_filter.mp hx).1
      obtain ⟨_,hlo,hhi,hbal,hbal'⟩ := hnear hx
      rw [heq he,Nat.add_sub_cancel_left]
      exact ⟨(hm hn).1,(hm hm').1,Nat.le_add_right ..,(hm hn).2,(hm hm').2,hlo,hhi,hbal,hbal'⟩)
    rw [sum_image hinj] at hc
    have hY : 0<Real.log Y := Real.log_pos (by exact_mod_cast (show 1<Y by dsimp only [Y]; omega))
    have hlog' := pow_le_pow_left₀ (Real.log_natCast_nonneg M) hlog 2
    have hsq : (Real.log M)^2/(Real.log Y)^2 ≤ B^2 := (div_le_iff₀ (sq_pos_of_pos hY)).mpr
      (by simpa only [mul_pow] using hlog')
    calc
      _ = ∑ e∈T, lowAmplitude e.1*lowAmplitude (d-e.1) := by
        exact sum_congr rfl (fun e het => by simp only [F,heq het,Nat.add_sub_cancel_left])
      _ ≤ _ := hc
      _ = (16456*((Y:ℝ)/N)*CentralSelberg.singular d*((Real.log M)^2/(Real.log Y)^2))*(j:ℝ)⁻¹ := by
        dsimp only [d,Y]; push_cast; ring
      _ ≤ _ := by
        dsimp only [C]
        gcongr
        exact hsing j hj'
  have hfib : (∑ e∈E, F e) = ∑ j∈J, ∑ e∈fiber j, F e := by
    simp only [fiber,sum_filter]
    rw [sum_comm]
    exact sum_congr rfl fun e he => by simp [hj he]
  have hmass : windowPairMass N D w = ∑ e∈E, F e := by
    simp only [windowPairMass,E,F,P,S,M,sum_filter,sum_product]
  rw [hmass,hfib]
  apply (sum_le_sum hrow).trans
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ hC
  simpa only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log (2*M)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.reflected_diagonal_mass_bound
