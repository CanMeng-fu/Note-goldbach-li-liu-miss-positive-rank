import RemoteSquareTail
import RemoteShortNonPrimeGram
import RemoteHigherPowerWeight

noncomputable section
open Finset Filter ConditionalGoldbach LiLiuRemoteReflection
open scoped Topology

namespace LiLiuRemoteSelberg

set_option maxHeartbeats 1000000 in
/-- With arbitrary phases and no GRH assumption, the normalized odd-character
column from all proper prime powers through a fixed power of the conductor
has norm o(log N), uniformly over the support and coefficients. -/
theorem eventually_nonPrime_column {D ε : ℝ} (hD : 1≤D) (hε : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → ∀ X : ℕ, 1≤X → Real.log X ≤ D*Real.log N →
      ∀ b : ℕ → ℂ, (∀ n ∈ Icc 1 X, ‖b n‖ ≤ lowAmplitude n) →
      ‖oddSample (fun χ : Character N =>
        ∑ n ∈ (Icc 1 X).filter (fun n => ¬n.Prime), b n*χ n)‖ ≤ ε*Real.log N := by
  classical
  let C := 12*(Real.log 4+4)
  have htend := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_square_tail_norm hD,eventually_square_tail_scale hD,
    htend.eventually_ge_atTop (64*D/ε^2),htend.eventually_ge_atTop (2*(C+1)/ε),
    eventually_ge_atTop (4:ℕ)] with N htail hscale hbig hlarge hn
  intro inst he X hX hlog b hb
  let L := Real.log (N:ℝ)
  let Y := ⌊Real.sqrt (N:ℝ)/2⌋₊
  let A := (Icc 1 X).filter (fun n : ℕ => ¬n.Prime)
  let B := A.filter (fun n => n≤Y^2)
  let V := A.filter (fun n => ¬n≤Y^2)
  let isSq := fun n : ℕ => ∃ p : ℕ, p.Prime ∧ p^2=n
  let E := V.filter isSq
  let F := V.filter (fun n => ¬isSq n)
  let P := (Icc Y X).filter (fun p : ℕ => p.Prime ∧ Y^2<p^2 ∧ p^2≤X)
  let col (S : Finset ℕ) := oddSample (fun χ : Character N => ∑ n ∈ S, b n*χ n)
  have hsplit (S : Finset ℕ) (f : ℕ→Prop) [DecidablePred f] :
      col S = col (S.filter f)+col (S.filter (fun n => ¬f n)) := by
    ext χ
    change _*(∑ n ∈ S, b n*χ.val n) = _*∑ n ∈ S.filter f, _ + _*∑ n ∈ S.filter (fun n => ¬f n), _
    rw [←mul_add,sum_filter_add_sum_filter_not]
  have hY : 1≤Y := hscale.1
  have hshort := short_nonprime_gram_le he hn hX B
    ((filter_subset ..).trans (filter_subset ..)) (fun n hn' => by
      obtain ⟨hnA,hny⟩ := mem_filter.mp hn'
      exact ⟨(mem_filter.mp hnA).2,(Nat.mul_le_mul_left 2 hny).trans_lt hscale.2.1⟩)
    b (fun n hn' => hb n (mem_filter.mp (mem_filter.mp hn').1).1)
  have hL : 0<L := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  have hB : ‖col B‖ ≤ ε*L/2 := by
    apply le_of_sq_le_sq _ (by positivity)
    apply hshort.trans
    change 64*D/ε^2 ≤ L at hbig
    have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ (sq_pos_of_pos hε)).mp hbig) hL.le
    linarith only [hh,hlog]
  have himage : E=P.image (fun p : ℕ => p^2) := by
    ext n
    constructor
    · intro hn'
      obtain ⟨hv,p,hp,hp2⟩ := mem_filter.mp hn'
      obtain ⟨ha,hnot⟩ := mem_filter.mp hv
      have hmax := (mem_Icc.mp (mem_filter.mp ha).1).2
      have hy : Y ≤ p := by
        by_contra! hh
        exact hnot (hp2 ▸ Nat.pow_le_pow_left hh.le 2)
      have hple := Nat.le_self_pow (by decide : 2≠0) p
      exact mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨hy,hple.trans (hp2 ▸ hmax)⟩,
        hp,by omega,by omega⟩,hp2⟩
    · intro hn'
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hn'
      obtain ⟨_,hp,hy,hx⟩ := mem_filter.mp hp
      have hnp : ¬(p^2).Prime := Nat.Prime.not_prime_pow' (by decide)
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr
        ⟨Nat.one_le_pow 2 p hp.one_le,hx⟩,hnp⟩,by omega⟩,p,hp,rfl⟩
  have hpweight (p : ℕ) (hp' : p∈P) : ‖b (p^2)‖ ≤ Real.log X/(p:ℝ) := by
    obtain ⟨hi,hp,_,hpX⟩ := mem_filter.mp hp'
    have hpos := Nat.one_le_pow 2 p hp.one_le
    apply (hb _ (mem_Icc.mpr ⟨hpos,hpX⟩)).trans
    simp only [lowAmplitude,mangoldt,ArithmeticFunction.vonMangoldt_apply_pow (by decide : 2≠0),
      ArithmeticFunction.vonMangoldt_apply_prime hp,Nat.cast_pow,Real.sqrt_sq (Nat.cast_nonneg p)]
    exact div_le_div_of_nonneg_right (Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast (mem_Icc.mp hi).2))
      (Nat.cast_nonneg p)
  have heq : col E = oddSample (fun χ : Character N => ∑ p ∈ P, b (p^2)*χ ((p:ZMod N)^2)) := by
    dsimp only [col]
    apply congrArg (oddSample (N:=N))
    funext χ
    rw [himage,sum_image]
    · simp only [Nat.cast_pow]
    · intro p _ q _ hh
      change p^2=q^2 at hh
      nlinarith only [hh]
  have hE : ‖col E‖ ≤ 1 := by
    rw [heq]
    exact htail inst X hX hlog P (filter_subset ..) _ hpweight
  have hF : ‖col F‖ ≤ C := by
    apply oddSample_norm_le he hn
    intro χ _
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ n ∈ F, lowAmplitude n := by
        apply sum_le_sum fun n hn' => ?_
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)).trans
          (hb n (mem_filter.mp (mem_filter.mp (mem_filter.mp hn').1).1).1)
      _ ≤ ∑ n ∈ (Icc 1 X).filter (fun n => ¬n.Prime ∧ ¬∃p : ℕ, p.Prime ∧ p^2=n), lowAmplitude n :=
        sum_le_sum_of_subset_of_nonneg (fun n hn' => by
          obtain ⟨hv,hs⟩ := mem_filter.mp hn'
          obtain ⟨ha,_⟩ := mem_filter.mp hv
          obtain ⟨hi,hp⟩ := mem_filter.mp ha
          exact mem_filter.mpr ⟨hi,hp,hs⟩) (fun n _ _ => lowAmplitude_nonneg n)
      _ ≤ _ := higher_power_weight_le X
  change ‖col A‖ ≤ ε*L
  rw [show col A = col B+col V from hsplit A _,show col V = col E+col F from hsplit V _]
  change 2*(C+1)/ε ≤ L at hlarge
  linarith only [norm_add_le (col B) (col E+col F),norm_add_le (col E) (col F),
    (div_le_iff₀ hε).mp hlarge,hB,hE,hF]

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_nonPrime_column
