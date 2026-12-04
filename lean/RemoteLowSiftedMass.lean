import RemoteLowShiftCover
import RemoteLowSieveBlocks
import RemoteLowSieveFactor
import RemoteLowSieveExceptions
import RemoteLowSieveScale

noncomputable section
open Finset Filter Conjectures.Goldbach.ShiftPairSieve.Foundation
open scoped Topology

namespace LiLiuRemoteSelberg

def lowPowerMax (N : ℕ) (a : ℝ) : ℕ := ⌊(Real.log N)^a⌋₊

/-- The absolute mass from all distinct signed residue pairs through
N(log N)^a is little-o of (log N)^2 for each fixed a<2. -/
theorem eventually_low_sifted_mass {a η : ℝ} (ha : 0<a) (ha2 : a<2) (hη : 0<η) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ H : ℕ, 1 ≤ H → H ≤ lowPowerMax N a →
      (∑ n ∈ Icc 1 (H*N), ∑ m ∈ lowPartners N H n, lowAmplitude n*lowAmplitude m) ≤
        η*(Real.log N)^2 := by
  obtain ⟨B,hB,hbad⟩ := low_sieve_exceptions_le
  obtain ⟨N₀,hblocks⟩ := low_sieve_blocks_family
  let δ := (2-a)/4
  have hδ : 0<δ := by dsimp [δ]; linarith
  let C := B+4739328
  have hC : 0<C := by dsimp [C]; positivity
  filter_upwards [eventually_low_sieve_scale a η C ha ha2 hη hC,
    eventually_singular_le_log_rpow δ hδ,eventually_ge_atTop (max N₀ 2)] with N hscale hfactor hn
  intro he H hH hHmax
  let L := Real.log (N:ℝ)
  let T := (N:ℝ)/L^2
  let M := H*N
  let K := L^δ
  have hN : 0<N := by omega
  have hK : 0 ≤ K := Real.rpow_nonneg hscale.1.le _
  have hT : 1 ≤ T := hscale.2.1
  have hHN : 4*H ≤ N := (Nat.mul_le_mul_left 4 hHmax).trans hscale.2.2.2.1
  have hN0 := (le_max_left N₀ 2).trans hn
  have hq (q : ℕ) (hq : q ∈ Icc 1 (2*H)) : CentralSelberg.singular (q*N) ≤ K := by
    obtain ⟨hq0,hqH⟩ := mem_Icc.mp hq
    apply hfactor
    · exact Nat.mul_pos hq0 hN
    · rw [sq]
      exact Nat.mul_le_mul_right _ (by omega)
  let E (n m : ℕ) := (n:ℝ)<T ∨ ¬n.Prime ∨ ¬m.Prime
  let f (n m : ℕ) := if T≤(n:ℝ) ∧ n.Prime ∧ m.Prime then lowAmplitude n*lowAmplitude m else 0
  have hf (n m : ℕ) : 0 ≤ f n m := by
    dsimp [f]
    split <;> first | exact mul_nonneg (lowAmplitude_nonneg _) (lowAmplitude_nonneg _) | exact le_rfl
  let g (q : ℕ) (b : Bool) (n : ℕ) := shiftPartner (q*N) n b
  let S (i q : ℕ) (b : Bool) := (shiftCell N H i q b).filter
    (fun n : ℕ => T ≤ (n:ℝ) ∧ n.Prime ∧ (g q b n).Prime)
  have hg (q : ℕ) (b : Bool) : g q b=(fun n => n+q*N) ∨ g q b=(fun n => q*N-n) := by
    cases b <;> simp [g,shiftPartner]
  have hgood := shift_cover_summation (H:=H) hN f hf
  have hsum : (∑ n ∈ Icc 1 M, ∑ m ∈ lowPartners N H n, f n m) ≤
      4739328*K*((H:ℝ)+Real.sqrt ((N:ℝ)/T)*Real.sqrt H) := by
    apply hgood.trans
    have h := hblocks N hN0 H (by omega) he T K (zero_lt_one.trans_le hT) hK hq g S hg
      (fun i _ q _ b n hn' => by
        obtain ⟨hcell,_,hp,hp'⟩ := mem_filter.mp hn'
        exact mem_filter.mpr ⟨(mem_filter.mp hcell).1,hp,hp'⟩)
      (fun i _ q _ b n hn' => by
        obtain ⟨hc,ht,_⟩ := mem_filter.mp hn'
        have hmul : q*N≤2*g q b n := (mem_filter.mp hc).2.2.2
        have hmul' : ((q*N:ℕ):ℝ) ≤ 2*(g q b n:ℝ) := by exact_mod_cast hmul
        exact ⟨ht,by linarith⟩)
    simpa only [f,sum_ite,Finset.sum_const_zero,add_zero,S,g] using h
  have hexcept := hbad hN hH hT
  have splitmass : (∑ n ∈ Icc 1 M, ∑ m ∈ lowPartners N H n, lowAmplitude n*lowAmplitude m) =
      (∑ n ∈ Icc 1 M, ∑ m ∈ (lowPartners N H n).filter (E n), lowAmplitude n*lowAmplitude m) +
      ∑ n ∈ Icc 1 M, ∑ m ∈ lowPartners N H n, f n m := by
    rw [← sum_add_distrib]
    apply sum_congr rfl fun n _ => ?_
    rw [sum_filter,←sum_add_distrib]
    apply sum_congr rfl fun m _ => ?_
    by_cases h : T≤(n:ℝ) ∧ n.Prime ∧ m.Prime
    · have h' : ¬E n m := by simpa [E,not_or] using h
      dsimp only [E] at h'
      simp only [f,ite_eq_left h,ite_eq_right h',zero_add]
    · have h' : E n m := by
        by_contra hh
        exact h (by simpa [E,not_or] using hh)
      dsimp only [E] at h'
      simp only [f,ite_eq_right h,ite_eq_left h',add_zero]
  rw [splitmass]
  let A := ((H:ℝ)+1)*Real.log ((H:ℝ)*N)*Real.sqrt (T/N) +
    ((H:ℝ)+1)*(1+Real.log ((H:ℝ)*N))^2/Real.sqrt T
  let P := K*((H:ℝ)+Real.sqrt ((N:ℝ)/T)*Real.sqrt H)
  change _ ≤ B*A at hexcept
  change _ ≤ 4739328*K*_ at hsum
  have hA : 0 ≤ A := by
    have hnlog := Real.log_nonneg (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hH : 1≤(H:ℝ))
      (by exact_mod_cast (show 1≤N by omega) : 1≤(N:ℝ)))
    dsimp [A]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hresult := hscale.2.2.2.2 H hH hHmax
  change C*(A+P) ≤ _ at hresult
  calc
    _ ≤ B*A+4739328*P := add_le_add hexcept (hsum.trans_eq (by dsimp [P]; ring))
    _ ≤ C*(A+P) := by dsimp [C]; nlinarith only [mul_nonneg hB.le hP,hA]
    _ ≤ _ := hresult

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_low_sifted_mass
