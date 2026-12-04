import RemotePrimeBlockCounts
import RemotePositivePrimeBlock
import RemoteLargePrimeMatrix

noncomputable section
open Finset Filter
open scoped Topology

namespace LiLiuRemoteSelberg

theorem prime_blocks_at_scale {N Y : ℕ} {L H K : ℝ} (hN : 0<N) (hL : 0<L) (hK : 0<K)
    (hH : 32*K≤H) (hlen : 8≤H*L) (hYN : (N:ℝ)<(Y:ℝ)/2) (hZ : (tinyPrimeMax N:ℝ)≤(Y:ℝ)/2)
    (hsize : H*L≤200*((max 1 ⌊(Real.log Y)^2⌋₊ : ℕ):ℝ))
    (hblock : ∀ a b : ℝ, (Y:ℝ)/4≤a → b≤3*(Y:ℝ)/4 →
      (Y:ℝ)/(200*((max 1 ⌊(Real.log Y)^2⌋₊ : ℕ):ℝ))≤b-a →
      (b-a)/(2*Real.log Y) ≤ ((primeBlock a b).card:ℝ)) :
    ∃ S R : Finset ℕ, S ⊆ largePrimeVertices N Y ∧ R ⊆ largePrimeVertices N Y ∧ Disjoint S R ∧
      (∀ p ∈ S ∪ R, (p:ℝ) ≤ 3*Y/4) ∧
      (Y:ℝ)/(H*L)/(2*Real.log Y)≤(S.card:ℝ) ∧ (Y:ℝ)/(H*L)/(2*Real.log Y)≤(R.card:ℝ) ∧
      ∀ x ∈ sameClassEdges S N, ∀ y ∈ sameClassEdges R N,
        (K*L)*|(Real.log x.2-Real.log x.1)-(Real.log y.2-Real.log y.1)|≤1/4 := by
  let V := (Y:ℝ)/2
  let w := (Y:ℝ)/(H*L)
  let S := primeBlock V (V+w)
  let R := primeBlock (V+w) (V+2*w)
  have hY : 0<(Y:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) N]
  have hHL : 0<H*L := by linarith
  have hV : 0<V := by dsimp [V]; positivity
  have hw : 0<w := div_pos hY hHL
  have hwlen : (Y:ℝ)/(200*((max 1 ⌊(Real.log Y)^2⌋₊ : ℕ):ℝ))≤w :=
    div_le_div_of_nonneg_left hY.le hHL hsize
  have hwmax : w≤(Y:ℝ)/8 := (div_le_iff₀ hHL).mpr (by
    linarith only [mul_le_mul_of_nonneg_right hlen hY.le])
  have hx (p : ℕ) (hp : p∈S∪R) : V<(p:ℝ) ∧ (p:ℝ)≤V+2*w ∧ p.Prime := by
    rcases mem_union.mp hp with h|h
    · obtain ⟨a,b,c⟩ := (mem_primeBlock_iff hV.le).mp h
      exact ⟨a,by linarith,c⟩
    · obtain ⟨a,b,c⟩ := (mem_primeBlock_iff (by positivity : 0≤V+w)).mp h
      exact ⟨by linarith,b,c⟩
  have hi (p : ℕ) (hp : p∈S∪R) : (p:ℝ) ≤ 3*Y/4 := by
    have := (hx p hp).2.1
    dsimp only [V] at this
    linarith
  have hv : S∪R ⊆ largePrimeVertices N Y := by
    intro p hp
    obtain ⟨hl,_,hprime⟩ := hx _ hp
    have hpN : N<p := by exact_mod_cast (hYN.trans hl)
    have hcp := hprime.coprime_iff_not_dvd.mpr (fun hd => (not_le_of_gt hpN) (Nat.le_of_dvd hN hd))
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hprime.one_le,by exact_mod_cast (show (p:ℝ)≤Y by linarith [hi p hp])⟩,
      ⟨hprime,by exact_mod_cast (hZ.trans hl.le)⟩,hcp⟩
  have hdis : Disjoint S R := by
    apply disjoint_left.mpr
    intro p hp hq
    exact (not_lt_of_ge ((mem_primeBlock_iff hV.le).mp hp).2.1)
      ((mem_primeBlock_iff (show 0≤V+w by positivity)).mp hq).1
  have hs := hblock V (V+w) (by dsimp [V]; linarith) (by dsimp [V]; linarith) (by linarith)
  have hr := hblock (V+w) (V+2*w) (by dsimp [V]; linarith) (by dsimp [V]; linarith) (by linarith)
  refine ⟨S,R,subset_union_left.trans hv,subset_union_right.trans hv,hdis,hi,?_,?_,?_⟩
  · simpa only [add_sub_cancel_left] using hs
  · simpa only [show V+2*w-(V+w)=w by ring] using hr
  have hlogs (p : ℕ) (hp : p∈S∪R) : Real.log V ≤ Real.log p ∧ Real.log p ≤ Real.log V+4/(H*L) := by
    obtain ⟨ha,hb,_⟩ := hx _ hp
    have hp0 := hV.trans ha
    have hh := Real.log_le_sub_one_of_pos (div_pos hp0 hV)
    rw [Real.log_div hp0.ne' hV.ne'] at hh
    have hratio : (p:ℝ)/V≤1+4/(H*L) := by
      apply (div_le_iff₀ hV).mpr
      exact hb.trans_eq (by dsimp [V,w]; ring)
    exact ⟨Real.log_le_log hV ha.le,by linarith⟩
  intro x he y hf
  obtain ⟨px,qx⟩ := mem_product.mp (mem_filter.mp he).1
  obtain ⟨py,qy⟩ := mem_product.mp (mem_filter.mp hf).1
  obtain ⟨a,b⟩ := hlogs x.1 (mem_union_left _ px)
  obtain ⟨c,d⟩ := hlogs x.2 (mem_union_left _ qx)
  obtain ⟨e,f⟩ := hlogs y.1 (mem_union_right _ py)
  obtain ⟨g,h⟩ := hlogs y.2 (mem_union_right _ qy)
  have hg : |(Real.log x.2-Real.log x.1)-(Real.log y.2-Real.log y.1)| ≤ 8/(H*L) := by
    rw [show (8:ℝ)/(H*L)=2*(4/(H*L)) by ring]
    exact abs_le.mpr ⟨by linarith only [b,c,e,h],by linarith only [a,d,f,g]⟩
  apply (mul_le_mul_of_nonneg_left hg (mul_pos hK hL).le).trans
  rw [←mul_div_assoc]
  apply (div_le_iff₀ hHL).mpr
  linarith only [mul_le_mul_of_nonneg_right hH hL.le]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.prime_blocks_at_scale
