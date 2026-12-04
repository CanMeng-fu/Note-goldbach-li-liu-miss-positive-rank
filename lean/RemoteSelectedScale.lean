import FrozenSelectedTent
import RemoteTentMultiple

noncomputable section
open Filter Finset Matrix
namespace LiLiuRemotePrefix

/-- The selected-block certificate forces the dilation above 1.9k,
even after deleting weak rows and omitting all inactive mesh conditions. -/
theorem eventually_selected_multiple :
    ∀ᶠ N : ℕ in atTop, ∀ [NeZero N], Even N → ∀ b : ℕ, 0<b →
      let k := max 1 ⌊(Real.log N)^2⌋₊
      let n := 4*k
      let l := b*N
      let h := 2*l
      let A := 4*n*l
      let d := 16*n*b
      let E : Matrix (ZMod N) (Fin n) ℝ := fun v a => primeContrastRow N A h n a v
      let G := Eᴴ*E
      ∀ (s : ℕ) (j : Fin s ↪ Fin n), 0<s →
          (∀ a,(12800/6241:ℝ)*(((2*h:ℕ):ℝ)*variancePrice N d k)<G (j a) (j a)) →
          let R := ∑ a,∑ c,if a=c then 0 else G (j a) (j c)^2/(G (j a) (j a)*G (j c) (j c))
          ((k+k/4:ℕ):ℝ)*(4*R+(s:ℝ)) < (s:ℝ)^2 → 19*k<10*b := by
  classical
  filter_upwards [eventually_selected_count_bound] with N hw
  intro inst he b hb k n l h A d E G s j hs hd R hcorr
  let I := (univ : Finset (Fin s)).map j
  have H := hw he b hb I (by
    intro i hi
    obtain ⟨a,_,rfl⟩ := mem_map.mp hi
    exact (hd a).le)
  have hc : I.card=s := by simp [I]
  rw [hc] at H
  change 411634*s ≤ 256*k+268624*b at H
  have diag (a : Fin n) : 0 ≤ G a a := by
    change 0 ≤ ∑ v,star (E v a)*E v a
    simp only [star_trivial]
    exact sum_nonneg fun _ _ => mul_self_nonneg _
  have hR : 0≤R := by
    apply sum_nonneg fun a _ => sum_nonneg fun c _ => ?_
    split_ifs
    · exact le_rfl
    · exact div_nonneg (sq_nonneg _) (mul_nonneg (diag _) (diag _))
  have hdim : k+k/4<s := by
    by_contra! h
    have h' : (s:ℝ)≤((k+k/4:ℕ):ℝ) := by exact_mod_cast h
    have hu := mul_le_mul h' (show (s:ℝ)≤4*R+s by linarith only [hR])
      (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    nlinarith only [hcorr,hu]
  omega

end LiLiuRemotePrefix
#print axioms LiLiuRemotePrefix.eventually_selected_multiple
