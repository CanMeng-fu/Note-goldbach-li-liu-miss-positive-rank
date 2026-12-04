import RemoteTranslatedShiftMoment
import SignedShiftSieve
import RemotePrimeTentTrace

noncomputable section
open Finset Conjectures.Goldbach.ShiftPairSieve.Foundation CentralSelberg
namespace LiLiuRemotePrefix

/-- Count distinct ordered-by-size genuine prime pairs in a window with the
same residue and separation at most B. The shift average costs only the
singular correction of N itself and is uniform in the window origin. -/
theorem tent_shift_prime_pair_count :
    ∃ L₀ : ℕ, ∀ {N A L B : ℕ}, 0<N → Even N → L₀≤L → ∀ S : Finset (ℕ×ℕ),
      (∀ z∈S, z.1∈Ico A (A+L) ∧ z.1.Prime ∧ z.2.Prime ∧ z.1<z.2 ∧
        z.2-z.1≤B ∧ (z.1:ZMod N)=z.2) →
      (S.card:ℝ) ≤ 8228*(L:ℝ)*singular N*(B/N:ℕ)/(Real.log L)^2 := by
  classical
  obtain ⟨L₀,hs⟩ := LiLiuSignedShiftSieve.signed_prime_pairs
  refine ⟨L₀,?_⟩
  intro N A L B hN he hL S hS
  let J := Icc 1 (B/N)
  let P (j : ℕ) := (Ico A (A+L)).filter (fun p => p.Prime ∧ (p+j*N).Prime)
  let V (j : ℕ) := (P j).image (fun p => (p,p+j*N))
  have sub : S⊆J.biUnion V := by
    intro z hz
    obtain ⟨hp,hp',hq,hl,hb,hr⟩ := hS z hz
    obtain ⟨j,hj⟩ := ((ZMod.natCast_eq_natCast_iff z.1 z.2 N).mp hr).dvd'
    rw [Nat.mul_comm] at hj
    have hd : z.2=z.1+j*N := by omega
    have hpos : 0<j := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hd; omega
    have hjB : j≤B/N := (Nat.le_div_iff_mul_le hN).mpr (by omega)
    exact mem_biUnion.mpr ⟨j,mem_Icc.mpr ⟨hpos,hjB⟩,mem_image.mpr
      ⟨z.1,mem_filter.mpr ⟨hp,hp',hd ▸ hq⟩,Prod.ext rfl hd.symm⟩⟩
  have hcnt : (S.card:ℝ) ≤ ∑ j∈J,((V j).card:ℝ) := by
    exact_mod_cast (card_le_card sub).trans card_biUnion_le
  let C := 4114*(L:ℝ)*singular N/(Real.log L)^2
  have hC : 0≤C := by dsimp [C]; positivity [zero_le_one.trans (singular_one_le N)]
  have per (j : ℕ) (hj : j∈J) : ((V j).card:ℝ)≤C*singular j := by
    have hcnt' := (hs L hL (j*N) A (Nat.mul_pos (mem_Icc.mp hj).1 hN) (he.two_dvd.mul_left j)).1
    calc
      _ ≤ ((P j).card:ℝ) := Nat.cast_le.mpr card_image_le
      _ ≤ _ := hcnt'
      _ ≤ 4114*(L:ℝ)*(singular j*singular N)/(Real.log L)^2 := by
        gcongr
        exact LiLiuRemoteSelberg.singular_mul_le j N
      _ = _ := by dsimp [C]; ring
  have hmass : (∑ j∈J,singular j)≤2*(B/N:ℕ) := by
    have hcs := sum_mul_sq_le_sq_mul_sq J (fun _ => (1:ℝ)) singular
    have hcard : J.card=B/N := by simp [J]
    simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,hcard] at hcs
    have hlim := mul_le_mul_of_nonneg_left (LiLiuPositiveRank.singular_prefix_square_le_four (B/N))
      (Nat.cast_nonneg (α:=ℝ) (B/N))
    change _ ≤ (B/N:ℕ)*(4*(B/N:ℕ):ℝ) at hlim
    nlinarith only [hcs.trans hlim,Nat.cast_nonneg (α:=ℝ) (B/N)]
  exact hcnt.trans ((sum_le_sum per).trans (by
    rw [←mul_sum]
    exact (mul_le_mul_of_nonneg_left hmass hC).trans_eq (by dsimp [C]; ring)))

private theorem square_by_residue {N : ℕ} [NeZero N] (s : Finset ℕ)
    (f : ℕ→ZMod N) (w : ℕ→ℝ) :
    (∑ v : ZMod N,(∑ i∈s,if f i=v then w i else 0)^2) =
      (∑ i∈s,w i^2)+2*∑ i∈s,∑ j∈s,if i<j ∧ f i=f j then w i*w j else 0 := by
  classical
  have expand (i j : ℕ) :
      (∑ v : ZMod N,(if f i=v then w i else 0)*(if f j=v then w j else 0)) =
        (if i=j then w i^2 else 0)+(if i<j ∧ f i=f j then w i*w j else 0)+
          (if j < i ∧ f j=f i then w j*w i else 0) := by
    by_cases he : f i=f j
    · rcases lt_trichotomy i j with hl|rfl|hl
      · simp [←he,ite_mul,mul_ite,hl,hl.ne,not_lt.mpr hl.le]
      · simp [ite_mul,mul_ite,pow_two]
      · simp [←he,mul_ite,hl,Ne.symm hl.ne,not_lt.mpr hl.le,mul_comm]
    · have hn : i≠j := fun h => he (congrArg f h)
      simp [ite_mul,mul_ite,hn,he,Ne.symm he]
  calc
    _ = ∑ i∈s,∑ j∈s,∑ v : ZMod N,(if f i=v then w i else 0)*(if f j=v then w j else 0) := by
      simp only [pow_two,sum_mul,mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      exact sum_congr rfl (fun v _ => mul_comm ..)
    _ = _ := by
      simp_rw [expand,sum_add_distrib]
      have ht : (∑ i∈s,∑ j∈s,if j < i ∧ f j=f i then w j*w i else 0) =
          ∑ i∈s,∑ j∈s,if i<j ∧ f i=f j then w i*w j else 0 := sum_comm
      rw [ht,two_mul]
      have hd : (∑ i∈s,∑ j∈s,if i=j then w i^2 else 0)=∑ i∈s,w i^2 :=
        sum_congr rfl (fun i hi => by simp [hi])
      rw [hd]; ring

/-- A trace bound using the average of the positive-shift sieve factors.
The diagonal uses Chebyshev and the remaining pairs are counted once. -/
theorem twice_prime_tent_sieved_trace :
    ∃ L₀ : ℕ, ∀ {N A h n M : ℕ} [NeZero N], Even N → 0<h → A+n*(2*h)≤M →
      let L := n*(2*h)
      L₀≤L → 2*(∑ a : Fin n,∑ v : ZMod N,primeContrastRow N A h n a v^2) ≤
        (h:ℝ)^2*Real.log M*(Real.log 4*M)+
        2*((h:ℝ)*Real.log M)^2*(8228*(L:ℝ)*singular N*(2*h/N:ℕ)/(Real.log L)^2) := by
  classical
  obtain ⟨L₀,hcount⟩ := tent_shift_prime_pair_count
  refine ⟨L₀,?_⟩
  intro N A h n M inst he hh hend L hL
  let s := range L
  let F (i : ℕ) := ((A+i:ℕ):ZMod N)
  let u (a : Fin n) (i : ℕ) := if (A+i).Coprime N ∧ (A+i).Prime then
    tentWeight h n a i*Real.log (A+i:ℕ) else 0
  let U (a : Fin n) (v : ZMod N) := ∑ i∈s,if F i=v then u a i else 0
  have hr (a : Fin n) (v : ZMod N) : primeContrastRow N A h n a v=(U a v-U a (-v))/2 := by
    have term (i : ℕ) (v : ZMod N) :
        (if (A+i).Coprime N ∧ (A+i).Prime ∧ F i=v then tentWeight h n a i*Real.log (A+i:ℕ) else 0)
        = (if F i=v then u a i else 0) := by dsimp [u]; split_ifs <;> tauto
    have row (v : ZMod N) : U a v = ∑ i∈s,if (A+i).Coprime N ∧ (A+i).Prime ∧ F i=v
        then tentWeight h n a i*Real.log (A+i:ℕ) else 0 :=
      sum_congr rfl (fun i _ => (term i v).symm)
    rw [row,row]
    simp only [primeContrastRow,F,tentWeight,s,L,Nat.cast_add]
  have un (a : Fin n) (v : ZMod N) : 0≤U a v := by
    apply sum_nonneg
    intro i _
    dsimp only [u]
    split_ifs with h₁ h₂
    · exact mul_nonneg (tent_height_and_support hh a i).1 (Real.log_natCast_nonneg _)
    all_goals exact le_rfl
  have hrow (a : Fin n) : 2*(∑ v : ZMod N,primeContrastRow N A h n a v^2)≤∑ v : ZMod N,U a v^2 := by
    have hn : (∑ v : ZMod N,U a (-v)^2)=∑ v,U a v^2 :=
      Equiv.sum_comp (Equiv.neg _) (fun v => U a v^2)
    rw [mul_sum]
    calc
      _ ≤ ∑ v : ZMod N,(U a v^2+U a (-v)^2)/2 := sum_le_sum fun v _ => by
        rw [hr]; nlinarith only [mul_nonneg (un a v) (un a (-v))]
      _ = _ := by rw [←sum_div,sum_add_distrib,hn]; ring
  let P (i j : ℕ) := i<j ∧ F i=F j ∧ j-i≤2*h ∧ (A+i).Prime ∧ (A+j).Prime
  let S := (s×ˢs).filter (fun z => P z.1 z.2)
  let K := ((h:ℝ)*Real.log M)^2
  let w (a : Fin n) (i j : ℕ) := if i<j ∧ F i=F j then u a i*u a j else 0
  have logs (i : ℕ) (hi : i∈s) (hp : (A+i).Prime) : 0≤Real.log (A+i:ℕ) ∧ Real.log (A+i:ℕ)≤Real.log M := by
    have hle : A+i≤M := by have := mem_range.mp hi; change i<L at this; change A+L≤M at hend; omega
    exact ⟨Real.log_nonneg (by exact_mod_cast hp.one_le),
      Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hle)⟩
  have active (a : Fin n) (i : ℕ) (hi : u a i ≠ 0) :
      (A+i).Prime ∧ a.val*(2*h) < i ∧ i < a.val*(2*h)+2*h := by
    dsimp only [u] at hi
    split_ifs at hi with hg
    · exact ⟨hg.2,(tent_height_and_support hh a i).2.2 (left_ne_zero_of_mul hi)⟩
    · exact (hi rfl).elim
  have pair (i j : ℕ) (hi : i∈s) (hj : j∈s) :
      (∑ a : Fin n,w a i j) ≤ if P i j then K else 0 := by
    by_cases hx : ∃ a : Fin n,w a i j≠0
    · obtain ⟨a,ha⟩ := hx
      have hem (b : Fin n) (hb : w b i j≠0) : i<j ∧ F i=F j ∧ u b i≠0 ∧ u b j≠0 := by
        dsimp only [w] at hb
        split_ifs at hb with h
        · exact ⟨h.1,h.2,left_ne_zero_of_mul hb,right_ne_zero_of_mul hb⟩
        · exact (hb rfl).elim
      obtain ⟨hlt,hres,hai,haj⟩ := hem a ha
      obtain ⟨hp,hlo,hhi⟩ := active a i hai
      obtain ⟨hq,_,hhi'⟩ := active a j haj
      have ht : P i j := ⟨hlt,hres,by omega,hp,hq⟩
      rw [ite_eq_left ht,sum_eq_single a]
      · rw [show w a i j=u a i*u a j from ite_eq_left ⟨hlt,hres⟩]
        have bound (l : ℕ) (hl : l∈s) (hp' : (A+l).Prime) : 0≤u a l ∧ u a l≤(h:ℝ)*Real.log M := by
          have hlog := logs l hl hp'
          have h0 := (tent_height_and_support hh a l).1
          have h1 := (tent_height_and_support hh a l).2.1
          dsimp only [u]; split_ifs
          · exact ⟨mul_nonneg h0 hlog.1,mul_le_mul h1 hlog.2 hlog.1 (Nat.cast_nonneg _)⟩
          · exact ⟨le_rfl,mul_nonneg (Nat.cast_nonneg _) (hlog.1.trans hlog.2)⟩
        have hi' := bound i hi hp
        have hj' := bound j hj hq
        exact (mul_le_mul hi'.2 hj'.2 hj'.1 (hi'.1.trans hi'.2)).trans_eq (sq _).symm
      · intro b _ hba
        by_contra hb
        obtain ⟨_,hblo,hbhi⟩ := active b i (hem b hb).2.2.1
        exact hba (Fin.ext ((Nat.div_eq_of_lt_le hblo.le (by simpa [Nat.succ_mul] using hbhi) :
          i/(2*h)=b.val).symm.trans (Nat.div_eq_of_lt_le hlo.le (by simpa [Nat.succ_mul] using hhi))))
      · simp
    · push Not at hx
      simp only [hx,sum_const_zero]
      split_ifs <;> first | exact sq_nonneg _ | exact le_rfl
  have hsum : (∑ a : Fin n,∑ i∈s,∑ j∈s,w a i j) ≤ (S.card:ℝ)*K := by
    calc
      _ = ∑ i∈s,∑ j∈s,∑ a : Fin n,w a i j := by rw [sum_comm]; exact sum_congr rfl (fun _ _ => sum_comm)
      _ ≤ ∑ i∈s,∑ j∈s,if P i j then K else 0 := sum_le_sum fun i hi => sum_le_sum fun j hj => pair i j hi hj
      _ = _ := by rw [←sum_product',←sum_filter]; simp [S]
  let shift (z : ℕ×ℕ) := (A+z.1,A+z.2)
  have hinj : Function.Injective shift := by
    rintro ⟨i,j⟩ ⟨k,l⟩ h
    exact Prod.ext (Nat.add_left_cancel (congrArg Prod.fst h)) (Nat.add_left_cancel (congrArg Prod.snd h))
  have hcnt := hcount (A:=A) (L:=L) (B:=2*h) (NeZero.pos N) he hL (S.image shift) (by
    intro z hz
    obtain ⟨⟨i,j⟩,hs,rfl⟩ := mem_image.mp hz
    obtain ⟨hij,hl,hres,hlen,hp,hq⟩ := mem_filter.mp hs
    have hi : i<L := mem_range.mp (mem_product.mp hij).1
    exact ⟨mem_Ico.mpr ⟨by dsimp [shift]; omega,by dsimp [shift]; omega⟩,hp,hq,
      Nat.add_lt_add_left hl A,by dsimp [shift]; omega,hres⟩)
  rw [card_image_of_injective _ hinj] at hcnt
  have hd : (∑ a : Fin n,∑ i∈s,(u a i)^2) ≤ (h:ℝ)^2*Real.log M*(Real.log 4*M) := by
    apply le_trans _ (prime_tent_diagonal_upper hh hend)
    apply sum_le_sum; intro a _
    apply sum_le_sum; intro i _
    by_cases hp : (A+i).Prime
    · rw [ite_eq_left hp]
      dsimp only [u]
      split_ifs with hgood
      · rfl
      · rw [zero_pow (by decide : 2≠0)]
        exact sq_nonneg _
    · simp [u,hp]
  have hall := sum_le_sum (s:=univ) (fun a _ => hrow a)
  have hexp (a : Fin n) : (∑ v : ZMod N,U a v^2)=(∑ i∈s,(u a i)^2)+2*∑ i∈s,∑ j∈s,w a i j :=
    square_by_residue s F (u a)
  rw [←mul_sum] at hall
  simp_rw [hexp] at hall
  rw [sum_add_distrib,←mul_sum] at hall
  have hb := hsum.trans (mul_le_mul_of_nonneg_right hcnt (sq_nonneg _))
  dsimp only [K] at hb
  linarith only [hall,hd,hb]

/-- A trace bound using the average of the positive-shift sieve factors.
The diagonal uses Chebyshev and the remaining pairs are counted once. -/
theorem prime_tent_sieved_trace :
    ∃ L₀ : ℕ, ∀ {N A h n M : ℕ} [NeZero N], Even N → 0<h → A+n*(2*h)≤M →
      let L := n*(2*h)
      L₀≤L → (∑ a : Fin n,∑ v : ZMod N,primeContrastRow N A h n a v^2) ≤
        (h:ℝ)^2*Real.log M*(Real.log 4*M)+
        2*((h:ℝ)*Real.log M)^2*(8228*(L:ℝ)*singular N*(2*h/N:ℕ)/(Real.log L)^2) := by
  obtain ⟨L₀,H⟩ := twice_prime_tent_sieved_trace
  refine ⟨L₀,?_⟩
  intro N A h n M inst he hh heM L hL
  have hbound := H he hh heM hL
  have hn : 0≤∑ a : Fin n,∑ v : ZMod N,primeContrastRow N A h n a v^2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  linarith only [hn,hbound]

end LiLiuRemotePrefix
#print axioms LiLiuRemotePrefix.twice_prime_tent_sieved_trace
#print axioms LiLiuRemotePrefix.tent_shift_prime_pair_count
#print axioms LiLiuRemotePrefix.prime_tent_sieved_trace
