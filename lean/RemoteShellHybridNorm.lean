import RemoteShellPrimeIndicators
import RemotePrimeRatioExpansion
import RemoteLargePrimeEnergy

noncomputable section
open Finset ConditionalGoldbach LiLiuRemoteReflection

namespace LiLiuRemoteSelberg

def shellHybridCoeff (N : ℕ) (B : Finset ℕ) (f b : ℕ→ℂ) (p : ℕ) : ℂ :=
  if p∈B then b ((p/N)*N) else f p

def shellPrimeNorm {N : ℕ} [NeZero N] (A : Finset ℕ) (f : ℕ→ℂ) : ℝ :=
  ‖oddSample (fun χ : Character N => ∑ p∈A,f p*χ p)‖

theorem shell_hybrid_norm_error {N : ℕ} [NeZero N] (A B : Finset ℕ) (hB : B⊆A) (f b : ℕ→ℂ) :
    |shellPrimeNorm (N:=N) A f - shellPrimeNorm (N:=N) A (shellHybridCoeff N B f b)| ≤
      ‖oddSample (fun χ : Character N => ∑ p∈B,f p*χ p) -
        oddSample (fun χ : Character N => ∑ p∈B,b ((p/N)*N)*χ p)‖ := by
  let g := shellHybridCoeff N B f b
  have herm (χ : Character N) : (∑ p∈A,f p*χ p)-(∑ p∈A,g p*χ p) =
      (∑ p∈B,f p*χ p)-(∑ p∈B,b ((p/N)*N)*χ p) := by
    have hzero (p : ℕ) (hp : p∈A \ B) : f p*χ p-g p*χ p=0 := by simp [g,shellHybridCoeff,(mem_sdiff.mp hp).2]
    simp only [←sum_sub_distrib]
    rw [←sum_sdiff (f:=fun p : ℕ => f p*χ p-g p*χ p) hB,sum_eq_zero hzero,zero_add]
    exact sum_congr rfl fun p hp => by simp [g,shellHybridCoeff,hp]
  have hv : oddSample (fun χ : Character N => ∑ p∈A,f p*χ p) -
      oddSample (fun χ : Character N => ∑ p∈A,g p*χ p) =
      (oddSample (fun χ : Character N => ∑ p∈B,f p*χ p) -
        oddSample (fun χ : Character N => ∑ p∈B,b ((p/N)*N)*χ p)) := by
    ext χ
    change _*(_ : ℂ)-_*(_ : ℂ)=_*(_ : ℂ)-_*(_ : ℂ)
    rw [←mul_sub,←mul_sub,herm]
  rw [←hv]
  exact abs_norm_sub_norm_le .. 

/-- The hybrid Gram norm is given by signed short rows and ordinary prime
membership differences in each long conductor interval. -/
theorem shell_hybrid_norm_sq {N J M : ℕ} [NeZero N] (he : Even N) (hN : 4≤N)
    (A B : Finset ℕ) (hB : B⊆A) (hS : ∀ p∈B, J≤p/N ∧ p/N≤M) (f b : ℕ→ℂ) :
    2*(shellPrimeNorm (N:=N) A (shellHybridCoeff N B f b))^2 =
      ∑ a : (ZMod N)ˣ, ‖signedResidueRow N (A \ B) f a +
        ∑ j∈Icc J M, ((if j*N+(a:ZMod N).val∈B then b (j*N) else 0) -
          (if j*N+(-(a:ZMod N)).val∈B then b (j*N) else 0))‖^2 := by
  rw [shellPrimeNorm,←signed_residue_rows_parseval N he hN]
  apply sum_congr rfl fun a _ => ?_
  rw [←shell_signed_indicator_sum B hS b a]
  congr 2
  unfold signedResidueRow
  rw [←sum_sdiff (f:=fun n : ℕ => shellHybridCoeff N B f b n*unitResidueSign a n) hB]
  apply congrArg₂ (·+·)
  · exact sum_congr rfl fun n hn => by simp [shellHybridCoeff,(mem_sdiff.mp hn).2]
  · exact sum_congr rfl fun n hn => by simp [shellHybridCoeff,hn]

/-- The original finite diagonal is retained exactly when the sample norm is
used to test the off-diagonal floor. -/
theorem actual_large_prime_norm_sq {N r : ℕ} [NeZero N] (he : Even N) (hN : 4≤N)
    (D : ℝ) (hX : 1<Real.exp (D*Real.log N)) (s : Fin r → ℂ) (z : EuclideanSpace ℂ (Fin r)) :
    let X := Real.exp (D*Real.log N)
    let A := (range (⌊X⌋₊+1)).filter (largePrimeAt N)
    (shellPrimeNorm (N:=N) A (longResidueCoeff X s z))^2 =
      largePrimeFarOffDiagonal N 0 D s z + largePrimeFiniteDiagonal N X s z := by
  intro X A
  let f := longResidueCoeff X s z
  let g (χ : Character N) := ∑ p∈A,f p*χ p
  have hpoly (χ : Character N) : g χ = ∑ j,z j*∑ n∈A,longColumnCoeff X (s j) n*χ n := by
    simp only [g,f,synthesis_column,mul_sum,sum_mul]
    rw [sum_comm (s:=A)]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hv : (∑ j,z j • oddSample (largePrimeLongSample N D (s j))) = -oddSample g := by
    ext χ
    rw [WithLp.ofLp_sum,Finset.sum_apply]
    change (∑ j,z j*((Real.sqrt (2/(N.totient:ℝ)):ℂ)*(-(∑ n∈A,longColumnCoeff X (s j) n*χ.val n)))) =
      -((Real.sqrt (2/(N.totient:ℝ)):ℂ)*g χ.val)
    rw [hpoly,mul_sum,←sum_neg_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have en := large_prime_synthesis_energy he hN 0 D hX s z
  have hz : largePrimeLowOffDiagonal N 0 X s z = 0 := by simp [largePrimeLowOffDiagonal,maskedLowOffDiagonal]
  change _ = largePrimeFarOffDiagonal N 0 D s z + largePrimeFiniteDiagonal N X s z + largePrimeLowOffDiagonal N 0 X s z at en
  rwa [hz,add_zero,hv,norm_neg] at en

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.shell_hybrid_norm_error
#print axioms LiLiuRemoteSelberg.shell_hybrid_norm_sq
#print axioms LiLiuRemoteSelberg.actual_large_prime_norm_sq
