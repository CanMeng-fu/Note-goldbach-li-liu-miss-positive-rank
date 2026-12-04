import RemoteSignedResidueRows

noncomputable section
open Finset ConditionalGoldbach LiLiuRemoteReflection

namespace LiLiuRemoteSelberg

/-- The coefficient at a unit residue is the weighted difference of its two
membership indicators in each conductor interval. -/
theorem shell_signed_indicator_sum {N J M : ℕ} [NeZero N] (S : Finset ℕ)
    (hS : ∀ p∈S, J≤p/N ∧ p/N≤M) (b : ℕ→ℂ) (a : (ZMod N)ˣ) :
    signedResidueRow N S (fun p => b ((p/N)*N)) a =
      ∑ j∈Icc J M, ((if j*N+(a:ZMod N).val∈S then b (j*N) else 0) -
        (if j*N+(-(a:ZMod N)).val∈S then b (j*N) else 0)) := by
  classical
  have hN : 0<N := Nat.pos_of_ne_zero (NeZero.ne N)
  have reindex (x : ZMod N) :
      (∑ p∈S, if (p:ZMod N)=x then b ((p/N)*N) else 0) =
        ∑ j∈Icc J M, if j*N+x.val∈S then b (j*N) else 0 := by
    have recov (p : ℕ) (hp : (p:ZMod N)=x) : p/N*N+x.val=p := by
      have hm : p%N=x.val := by simpa only [ZMod.val_natCast] using congrArg ZMod.val hp
      simpa only [←hm,Nat.add_comm,Nat.mul_comm] using Nat.mod_add_div p N
    rw [←sum_filter,←sum_filter]
    apply sum_bij' (fun p _ => p/N) (fun j _ => j*N+x.val)
    · intro p hp
      obtain ⟨hp,hx⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨mem_Icc.mpr (hS p hp),by simpa only [recov p hx] using hp⟩
    · intro j hj
      exact mem_filter.mpr ⟨(mem_filter.mp hj).2,by simp⟩
    · intro p hp
      exact recov p (mem_filter.mp hp).2
    · intro j _
      rw [Nat.add_comm,Nat.add_mul_div_right _ _ hN,Nat.div_eq_of_lt x.val_lt,zero_add]
    · intros
      rfl
  have hrow (p : ℕ) : b ((p/N)*N)*unitResidueSign a p =
      (if (p:ZMod N)=(a:ZMod N) then b ((p/N)*N) else 0) -
      (if (p:ZMod N)= -(a:ZMod N) then b ((p/N)*N) else 0) := by
    have hplus : (a:ZMod N)=p ↔ (p:ZMod N)=(a:ZMod N) := eq_comm
    have hminus : (a:ZMod N)= -(p:ZMod N) ↔ (p:ZMod N)= -(a:ZMod N) := eq_comm.trans neg_eq_iff_eq_neg
    simp only [unitResidueSign,hplus,hminus,mul_sub,mul_ite,mul_one,mul_zero]
  simp only [signedResidueRow,hrow,sum_sub_distrib,reindex]

theorem balanced_shell_odd_sample_eq_zero {N J M : ℕ} [NeZero N] (he : Even N) (hN : 4≤N)
    (S : Finset ℕ) (hS : ∀ p∈S, J≤p/N ∧ p/N≤M) (b : ℕ→ℂ)
    (hbal : ∀ (a : (ZMod N)ˣ), ∀ j∈Icc J M, j*N+(a:ZMod N).val∈S ↔ j*N+(-(a:ZMod N)).val∈S) :
    oddSample (fun χ : Character N => ∑ p∈S,b ((p/N)*N)*χ p) = 0 := by
  classical
  have hz (a : (ZMod N)ˣ) : signedResidueRow N S (fun p => b ((p/N)*N)) a = 0 := by
    rw [shell_signed_indicator_sum S hS b a]
    exact sum_eq_zero fun j hj => by simp only [hbal a j hj,sub_self]
  have hp := signed_residue_rows_parseval N he hN S (fun p => b ((p/N)*N))
  simp only [hz,norm_zero,zero_pow (by decide : 2≠0),sum_const_zero] at hp
  exact norm_eq_zero.mp (by nlinarith only [hp])

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.shell_signed_indicator_sum
#print axioms LiLiuRemoteSelberg.balanced_shell_odd_sample_eq_zero
