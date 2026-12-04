import RemoteProductShiftCover
import RemoteProductSieveCell

noncomputable section
open Finset
open Conjectures.Goldbach.ShiftPairSieve.Foundation

namespace LiLiuRemoteSelberg

def productPartners (N M : ℕ) (P : ℝ) (n : ℕ) :=
  (Icc 1 M).filter (fun m =>
    n < m ∧ (m%N=n%N ∨ (m+n)%N=0) ∧ (n:ℝ)*m≤P ∧ n.Prime ∧ m.Prime)

/-- For each possible size of the smaller prime the cost is proportional to
sqrt(P)/N. The bound sums both residue signs over all their possible shifts. -/
theorem product_sieve_block :
    ∃ H₀ : ℕ, ∀ {N H M : ℕ}, H₀≤H → 1<H → 0<N → Even N →
      ∀ {K T R : ℝ}, 0≤K → 0≤T → 0≤R → Real.log M≤T*Real.log H →
      (∀ j ∈ Icc 1 ⌊2*((N:ℝ)*R)^2/((N:ℝ)*H)⌋₊, CentralSelberg.singular (j*N)≤K) →
      (∑ n ∈ Ico H (2*H), ∑ m ∈ productPartners N M (((N:ℝ)*R)^2) n,
        lowAmplitude n*lowAmplitude m) ≤ 65824*K*T^2*R := by
  obtain ⟨H₀,hcell⟩ := product_sieve_cell
  refine ⟨H₀,?_⟩
  intro N H M h₀ hH hn he K T R hK hT hR hlog hsing
  let P := ((N:ℝ)*R)^2
  let J := ⌊2*P/((N:ℝ)*H)⌋₊
  let F (n m : ℕ) := lowAmplitude n*lowAmplitude m
  have hN : 0<(N:ℝ) := Nat.cast_pos.mpr hn
  have hHr : 0<(H:ℝ) := Nat.cast_pos.mpr (by omega)
  let A := 8228*K*T^2*(Real.sqrt H/Real.sqrt N)
  have hA : 0≤A := by dsimp only [A]; positivity
  let E (j : ℕ) (b : Bool) := (Ico H (2*H)).filter (fun n =>
    let m := shiftPartner (j*N) n b
    n < m ∧ m≤M ∧ j*N≤2*m ∧ (n:ℝ)*m≤P ∧ n.Prime ∧ m.Prime)
  have hcovered := product_shift_cover (M:=M) hn (show 0<H by omega) P F
    (fun n m => mul_nonneg (lowAmplitude_nonneg n) (lowAmplitude_nonneg m))
  have hsum (j : ℕ) (hj : j∈Icc 1 J) (b : Bool) :
      (∑ n ∈ E j b, F n (shiftPartner (j*N) n b)) ≤ A*(Real.sqrt j)⁻¹ := by
    apply hcell h₀ hH hn he (mem_Icc.mp hj).1 (hsing j hj) hK hT hlog b (E j b)
    intro n hn'
    obtain ⟨hi,hlt,hm,hjm,_,hnp,hmp⟩ := mem_filter.mp hn'
    exact ⟨hi,hnp,hmp,hlt,hm,hjm⟩
  have hJ : (J:ℝ) ≤ 2*P/((N:ℝ)*H) := Nat.floor_le (by dsimp only [P]; positivity)
  have hJ' := (le_div_iff₀ (mul_pos hN hHr)).mp hJ
  have hroot : Real.sqrt H * Real.sqrt J ≤ 2*Real.sqrt N*R := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    simp only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    have hmul : ((J:ℝ)*H)*(N:ℝ)≤(2*(N:ℝ)*R^2)*(N:ℝ) := by
      dsimp only [P] at hJ'
      linarith only [hJ']
    have hh := (mul_le_mul_iff_left₀ hN).mp hmul
    linarith only [hh,mul_nonneg hN.le (sq_nonneg R)]
  change (∑ n ∈ _, ∑ m ∈ _, F n m) ≤ _
  apply hcovered.trans
  change (∑ j ∈ Icc 1 J, ∑ b : Bool, ∑ n ∈ E j b, F n (shiftPartner (j*N) n b)) ≤ _
  calc
    _ ≤ ∑ j ∈ Icc 1 J, ∑ _b : Bool, A*(Real.sqrt j)⁻¹ :=
      sum_le_sum fun j hj => sum_le_sum fun b _ => hsum j hj b
    _ = 2*A*(∑ j ∈ Icc 1 J, (Real.sqrt j)⁻¹) := by
      simp only [sum_const,card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,mul_sum,mul_assoc]
    _ ≤ 2*A*(2*Real.sqrt J) := mul_le_mul_of_nonneg_left (inv_sqrt_prefix J) (by positivity)
    _ = (32912*K*T^2/Real.sqrt N)*(Real.sqrt H*Real.sqrt J) := by dsimp only [A]; ring
    _ ≤ (32912*K*T^2/Real.sqrt N)*(2*Real.sqrt N*R) :=
      mul_le_mul_of_nonneg_left hroot (by positivity)
    _ = _ := by field_simp; ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.product_sieve_block
