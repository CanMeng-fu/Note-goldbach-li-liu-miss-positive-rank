import RemoteLowShiftCover
import RemoteLowSieveBlocks
import SignedShiftSieve

noncomputable section
open Finset ConditionalGoldbach
open Conjectures.Goldbach.ShiftPairSieve.Foundation

namespace LiLiuRemoteSelberg

/-- Both residue signs satisfy the same estimate in a dyadic box for the
smaller prime. The sampling height can be as large as the ambient cutoff M. -/
theorem product_sieve_cell :
    ∃ H₀ : ℕ, ∀ {N H M j : ℕ}, H₀≤H → 1<H → 0<N → Even N → 0<j →
      ∀ {K T : ℝ}, CentralSelberg.singular (j*N)≤K → 0≤K → 0≤T →
      Real.log M ≤ T*Real.log H → ∀ b : Bool, ∀ E : Finset ℕ,
      (∀ n ∈ E, n ∈ Ico H (2*H) ∧ n.Prime ∧
        let m := shiftPartner (j*N) n b
        m.Prime ∧ n < m ∧ m≤M ∧ j*N≤2*m) →
      (∑ n ∈ E, lowAmplitude n*lowAmplitude (shiftPartner (j*N) n b)) ≤
        8228*K*T^2*(Real.sqrt H/Real.sqrt N)*(Real.sqrt j)⁻¹ := by
  obtain ⟨H₀,hprime⟩ := LiLiuSignedShiftSieve.signed_prime_pairs
  refine ⟨H₀,?_⟩
  intro N H M j h₀ hH hN he hj K T hK hK₀ hT hlog b E hE
  let d := j*N
  let m (n : ℕ) := shiftPartner d n b
  have hs := hprime H h₀ d H (Nat.mul_pos hj hN) (dvd_mul_of_dvd_right he.two_dvd _)
  have hcard : (E.card:ℝ) ≤ 4114*(H:ℝ)*K/(Real.log H)^2 := by
    have hsub : E ⊆ (Ico H (H+H)).filter (fun n => n.Prime ∧ (m n).Prime) := by
      intro n hn
      obtain ⟨hI,hp,hp',_⟩ := hE n hn
      exact mem_filter.mpr ⟨by simpa only [two_mul] using hI, hp,hp'⟩
    have hcount : (((Ico H (H+H)).filter (fun n => n.Prime ∧ (m n).Prime)).card:ℝ) ≤
        4114*(H:ℝ)*CentralSelberg.singular d/(Real.log H)^2 := by
      cases b <;> first | exact hs.1 | exact hs.2
    apply ((Nat.cast_le.mpr (card_le_card hsub)).trans hcount).trans
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hK (by positivity)) (sq_nonneg _)
  have hH' : 0<(H:ℝ) := Nat.cast_pos.mpr (by omega)
  have hN' : 0<(N:ℝ) := Nat.cast_pos.mpr hN
  have hj' : 0<(j:ℝ) := Nat.cast_pos.mpr hj
  have hrootH := Real.sqrt_pos.mpr hH'
  have hrootN := Real.sqrt_pos.mpr hN'
  have hrootj := Real.sqrt_pos.mpr hj'
  have hlogH : 0<Real.log H := Real.log_pos (by exact_mod_cast hH)
  let Z := 2*(T*Real.log H)^2/(Real.sqrt H*Real.sqrt N*Real.sqrt j)
  have hZ : 0≤Z := by dsimp only [Z]; positivity
  have hpoint (n : ℕ) (hn : n∈E) : lowAmplitude n*lowAmplitude (m n)≤Z := by
    obtain ⟨hI,hp,hp',hnm,hmM,hjm⟩ := hE n hn
    have hml : Real.log (m n)≤T*Real.log H :=
      (Real.log_le_log (Nat.cast_pos.mpr hp'.pos) (Nat.cast_le.mpr hmM)).trans hlog
    have hnl : Real.log n≤T*Real.log H :=
      (Real.log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr (hnm.le.trans hmM))).trans hlog
    have hnn : Real.sqrt H≤Real.sqrt n := Real.sqrt_le_sqrt (Nat.cast_le.mpr (mem_Ico.mp hI).1)
    have hjm' : (N:ℝ)*j ≤ 2*(m n:ℝ) := by exact_mod_cast (by simpa only [Nat.mul_comm N j] using hjm : N*j≤2*m n)
    have hrs : Real.sqrt N*Real.sqrt j≤2*Real.sqrt (m n) := by
      rw [←Real.sqrt_mul hN'.le]
      apply (Real.sqrt_le_sqrt hjm').trans
      rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
      exact mul_le_mul_of_nonneg_right (by norm_num : Real.sqrt 2≤2) (Real.sqrt_nonneg _)
    have hdens : Real.sqrt H*Real.sqrt N*Real.sqrt j ≤ 2*(Real.sqrt n*Real.sqrt (m n)) := by
      rw [mul_assoc]
      exact (mul_le_mul hnn hrs (by positivity) (Real.sqrt_nonneg _)).trans_eq (by ring)
    have hlogs : Real.log n*Real.log (m n) ≤ (T*Real.log H)^2 := by
      rw [sq]
      exact mul_le_mul hnl hml (Real.log_natCast_nonneg _) (mul_nonneg hT hlogH.le)
    have hprod := mul_le_mul hlogs hdens (by positivity) (sq_nonneg _)
    rw [lowAmplitude,lowAmplitude,ArithmeticFunction.vonMangoldt_apply_prime hp,
      ArithmeticFunction.vonMangoldt_apply_prime hp',div_mul_div_comm]
    apply (div_le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.pos))
      (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp'.pos))) (by positivity)).mpr
    linarith only [hprod]
  calc
    _ ≤ ∑ _n ∈ E,Z := sum_le_sum hpoint
    _ = (E.card:ℝ)*Z := by simp
    _ ≤ (4114*(H:ℝ)*K/(Real.log H)^2)*Z := mul_le_mul_of_nonneg_right hcard hZ
    _ = _ := by
      dsimp only [Z]
      field_simp
      nlinarith only [congrArg (fun x : ℝ => 8228*K*T^2*x) (Real.sq_sqrt hH'.le)]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.product_sieve_cell
