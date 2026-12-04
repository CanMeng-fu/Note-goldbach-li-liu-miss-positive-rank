import RemoteTinyPrimeColumns
import RemotePrimeSampleDifference
import RemoteSelbergFixedNorm
import RemoteSelbergBulkTransfer

noncomputable section
open ConditionalGoldbach Finset Filter LiLiuRemoteReflection

namespace LiLiuRemoteSelberg

def largePrimeLongSample (N : ℕ) (D : ℝ) (s : ℂ) (χ : Character N) : ℂ :=
  let X := Real.exp (D*Real.log N)
  Neg.neg (∑ p ∈ (range (⌊X⌋₊+1)).filter (fun p => p.Prime ∧ tinyPrimeMax N≤p),
    longColumnCoeff X s p * χ p)

theorem eventually_prime_sub_largePrime_sample {D ε : ℝ} (hD : 1 ≤ D) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → ∀ s : ℂ, 0 ≤ s.re →
      ‖oddSample (primeLongSample N D s) - oddSample (largePrimeLongSample N D s)‖ ≤ ε*Real.log N := by
  filter_upwards [eventually_tinyPrime_column_norm_le hε,eventually_ge_atTop (2:ℕ)] with N ht hn
  intro inst he s hs
  let X := Real.exp (D*Real.log N)
  let A := (range (⌊X⌋₊+1)).filter Nat.Prime
  let S := A.filter (fun p => ¬tinyPrimeMax N≤p)
  have hS : S ⊆ Icc 1 (tinyPrimeMax N) := by
    intro p hp
    obtain ⟨ha,hlt⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(mem_filter.mp ha).2.one_le,le_of_lt (lt_of_not_ge hlt)⟩
  have hid (χ : Character N) :
      primeLongSample N D s χ - largePrimeLongSample N D s χ = -(∑ p ∈ S,longColumnCoeff X s p*χ p) := by
    have hsum := sum_filter_add_sum_filter_not A (fun p => tinyPrimeMax N≤p)
      (fun p => longColumnCoeff X s p*χ p)
    have hbig : A.filter (fun p => tinyPrimeMax N≤p) =
        (range (⌊X⌋₊+1)).filter (fun p => p.Prime ∧ tinyPrimeMax N≤p) := by
      ext p
      simp only [A,mem_filter,and_assoc]
    rw [hbig] at hsum
    unfold primeLongSample largePrimeLongSample
    dsimp only
    dsimp only [S,A,X] at hsum ⊢
    linear_combination hsum
  have hvec : oddSample (primeLongSample N D s)-oddSample (largePrimeLongSample N D s) =
      -oddSample (fun χ : Character N => ∑ p ∈ S,longColumnCoeff X s p*χ p) := by
    ext χ
    change _ * primeLongSample N D s χ.val - _ * largePrimeLongSample N D s χ.val = -(_ * _)
    rw [←mul_sub,hid]
    ring
  have hL : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast hn)
  have hX : 1<X := Real.one_lt_exp_iff.mpr (mul_pos (by linarith) hL)
  rw [hvec,norm_neg]
  exact ht inst he S hS _ (fun n _ => longColumnCoeff_norm_le hX hs n)

private theorem eventually_prime_column_norm {D c K : ℝ} (hD : 1≤D) (hc : 0<c) (hK : 0≤K) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → GRH N →
      ∀ t : ℝ, |t| ≤ K*Real.log N →
      ‖oddSample (primeLongSample N D (line (c/Real.log N) t))‖ ≤ B*Real.log N := by
  obtain ⟨B,hB,hbound⟩ := eventually_longColumn_norm_fixed hc hK hD
  refine ⟨B+1,by positivity,?_⟩
  filter_upwards [hbound,eventually_long_sub_prime_sample hD zero_lt_one] with N hb hd
  intro inst he hg t ht
  let s := line (c/Real.log N) t
  let G := oddSample (longSample N D s)
  let P := oddSample (primeLongSample N D s)
  have hs : 0 ≤ s.re := by
    have hr (x y : ℝ) : (line x y).re = x := by simp [line]
    exact (hr _ _) ▸ div_nonneg hc.le (Real.log_natCast_nonneg N)
  have hG : ‖G‖ ≤ B*Real.log N := hb inst he hg t ht
  have hdif : ‖G-P‖ ≤ 1*Real.log N := hd inst he s hs
  have htri : ‖P‖ ≤ ‖G-P‖+‖G‖ := by
    rw [norm_sub_rev]; simpa only [sub_add_cancel] using norm_add_le (P-G) G
  change ‖P‖ ≤ _
  linarith only [hG,htri,hdif]

theorem eventually_largePrime_gram_transfer {D c K θ η : ℝ} (hD : 1≤D)
    (hc : 0<c) (hK : 0≤K) (hθ : 0<θ) (hη : 0<η) :
    ∀ᶠ N : ℕ in atTop, ∀ (_ : NeZero N), Even N → GRH N →
      ∀ (r : ℕ) (t : Fin r → ℝ), (∀ j, |t j| ≤ K*Real.log N) →
      let s := fun j => line (c/Real.log N) (t j)
      ∃ W : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
        (Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ W):ℝ) ≤ (r:ℝ)*θ ∧
        ∀ z ∈ W, |‖∑ j,z j • oddSample (primeLongSample N D (s j))‖^2 -
          ‖∑ j,z j • oddSample (largePrimeLongSample N D (s j))‖^2| ≤ η*(Real.log N)^2*‖z‖^2 := by
  obtain ⟨B,hB,hbound⟩ := eventually_prime_column_norm hD hc hK
  let q := Real.sqrt (θ/2)
  have hq : 0<q := Real.sqrt_pos.mpr (by positivity)
  have hq2 : q^2 = θ/2 := Real.sq_sqrt (by positivity)
  let M := B/q
  have hM : 0<M := div_pos hB hq
  let δ := min 1 (η/(2*M+1))
  have hδ : 0<δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ≤1 := min_le_left _ _
  have hδ2 : δ*(2*M+1) ≤ η := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hh : δ*(2*M+δ) ≤ η :=
    (mul_le_mul_of_nonneg_left (by linarith only [hδ1]) hδ.le).trans hδ2
  filter_upwards [hbound,eventually_prime_sub_largePrime_sample hD (mul_pos hδ hq),
    eventually_ge_atTop (2:ℕ)] with N hb hd hn
  intro inst he hg r t ht s
  let L := Real.log (N:ℝ)
  have hL : 0<L := Real.log_pos (by exact_mod_cast hn)
  let G (j : Fin r) := oddSample (primeLongSample N D (s j))
  let P (j : Fin r) := oddSample (largePrimeLongSample N D (s j))
  have hG (j : Fin r) : ‖G j‖ ≤ B*L := hb inst he hg _ (ht j)
  have he' (j : Fin r) : ‖G j-P j‖ ≤ (δ*q)*L :=
    hd inst he (s j) (by
      have hr (x y : ℝ) : (line x y).re=x := by simp [line]
      rw [hr]; exact (div_pos hc hL).le)
  obtain ⟨W,hcod,hform⟩ := bulk_gram_transfer G P (mul_pos hM hL) (mul_pos hδ hL) hG he'
  refine ⟨W,?_,?_⟩
  · have h₁ : B*L/(M*L) = q := by dsimp [M]; field_simp
    have h₂ : δ*q*L/(δ*L) = q := by field_simp
    simpa only [h₁,h₂,hq2,show θ/2+θ/2=θ by ring] using hcod
  · intro z hz
    apply (hform z hz).trans
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg ‖z‖)
    calc
      _ = (δ*(2*M+δ))*L^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hh (sq_nonneg L)

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.eventually_prime_sub_largePrime_sample
#print axioms LiLiuRemoteSelberg.eventually_largePrime_gram_transfer
