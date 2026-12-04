import RemoteOddTruePrimePrefix
import FrozenOddPrefixPrice

noncomputable section
open Finset
namespace LiLiuRemotePrefix

/-- The tail coefficients of a zero-sum contrast on the list of prefixes.
They vanish at the left endpoint; the right endpoint is outside the list. -/
def contrastWeight (m : ℕ) (q : ℕ→ℝ) (i : ℕ) :=
  ∑ j∈range m,if i≤j then q j else 0

theorem prefix_contrast_identity (m : ℕ) (w q : ℕ→ℝ)
    (hz : ∑ j∈range m,q j=0) :
    ∑ j∈range m,q j*centered m w j=∑ i∈range m,contrastWeight m q i*w i := by
  have hprefix (j : ℕ) (hj : j < m) :
      partialWeight w j=∑ i∈range m,if i≤j then w i else 0 := by
    rw [show m=j+1+(m-(j+1)) by omega,sum_range_add]
    have hhi : ∑ i∈range (m-(j+1)),(if j+1+i≤j then w (j+1+i) else 0)=0 :=
      sum_eq_zero fun i _ => by simp [show ¬j+1+i≤j by omega]
    rw [hhi,add_zero]
    exact sum_congr rfl (fun i hi => (ite_eq_left (show i≤j from Nat.le_of_lt_succ (mem_range.mp hi))).symm)
  simp only [centered,mul_sub,sum_sub_distrib,←sum_mul,hz,zero_mul,sub_zero]
  calc
    _ = ∑ j∈range m,∑ i∈range m,(if i≤j then q j else 0)*w i := by
      apply sum_congr rfl
      intro j hj
      rw [hprefix j (mem_range.mp hj),mul_sum]
      apply sum_congr rfl; intro i _; split_ifs <;> simp
    _ = _ := by rw [sum_comm]; simp only [contrastWeight,sum_mul]

private def blockSign (h n : ℕ) (a : Fin n) (j : ℕ) : ℝ :=
  if j/(2*h)=a.val then (if j%(2*h)<h then -1 else 1) else 0

private theorem block_sum {h n : ℕ} (hh : 0<h) (a : Fin n) (F : ℕ→ℝ) :
    ∑ j∈range (n*(2*h)),blockSign h n a j*F j =
      (∑ i∈range h,F (a.val*(2*h)+h+i))-(∑ i∈range h,F (a.val*(2*h)+i)) := by
  let b := 2*h
  have hb : 0<b := by dsimp only [b]; omega
  have blocks (k : ℕ) (g : ℕ→ℝ) : ∑ j∈range (k*b),g j=∑ l∈range k,∑ i∈range b,g (l*b+i) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]
  rw [blocks n]
  have cell (l i : ℕ) (hi : i<b) :
      blockSign h n a (l*b+i)=(if l=a.val then (if i<h then -1 else 1) else 0) := by
    change (if (l*b+i)/b=a.val then (if (l*b+i)%b<h then -1 else 1) else 0)=_
    rw [Nat.mul_comm l b,Nat.mul_add_div hb,Nat.div_eq_of_lt hi,Nat.add_zero,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt hi]
  calc
    _ = ∑ l∈range n,if l=a.val then ∑ i∈range b,(if i<h then -1 else 1)*F (l*b+i) else 0 := by
      apply sum_congr rfl
      intro l _
      by_cases he : l=a.val
      · rw [ite_eq_left he]; apply sum_congr rfl; intro i hi; rw [cell l i (mem_range.mp hi),ite_eq_left he]
      · rw [ite_eq_right he]; apply sum_eq_zero; intro i hi; rw [cell l i (mem_range.mp hi),ite_eq_right he,zero_mul]
    _ = ∑ i∈range b,(if i<h then -1 else 1)*F (a.val*b+i) := by simp [a.isLt]
    _ = _ := by
      conv_lhs => lhs; arg 1; rw [show b=h+h by dsimp only [b]; omega]
      rw [sum_range_add]
      have hleft : ∑ i∈range h,(if i<h then (-1:ℝ) else 1)*F (a.val*b+i) =
          -(∑ i∈range h,F (a.val*b+i)) := by
        rw [←sum_neg_distrib]
        exact sum_congr rfl fun i hi => by rw [ite_eq_left (mem_range.mp hi),neg_one_mul]
      rw [hleft]
      simp only [show ∀ i : ℕ,¬h+i<h from fun i => by omega,ite_false,one_mul,←Nat.add_assoc,b]
      ring

/-- Weighted arithmetic sum on the t-th temporal block. -/
def primeContrast (h n : ℕ) (a : Fin n) (w : ℕ→ℝ) :=
  ∑ i∈range (n*(2*h)),contrastWeight (n*(2*h)) (blockSign h n a) i*w i

/-- All disjoint block contrasts can be used simultaneously in the same
arithmetic variance; the normalization is the exact block length. -/
theorem block_contrasts_le_variation {h n m : ℕ} (hh : 0<h) (hlen : n*(2*h) ≤ m) (w : ℕ→ℝ) :
    (∑ a : Fin n,primeContrast h n a w^2)≤(2*h:ℕ)*variation m w := by
  let B := 2*h
  let c := centered m w
  have hzero (a : Fin n) : ∑ j∈range (n*B),blockSign h n a j=0 := by
    simpa only [mul_one,sum_const,sub_self] using block_sum hh a (fun _ => (1:ℝ))
  have hpair (a : Fin n) : primeContrast h n a w=∑ j∈range (n*B),blockSign h n a j*c j := by
    rw [primeContrast,←prefix_contrast_identity _ w _ (hzero a)]
    dsimp only [centered,c,B] at *
    simp only [mul_sub,sum_sub_distrib,←sum_mul,hzero,zero_mul,sub_zero]
  have hfix (a : Fin n) :
      primeContrast h n a w^2≤(B:ℝ)*∑ i∈range B,c (a.val*B+i)^2 := by
    let s (i : ℕ) : ℝ := if i<h then -1 else 1
    have he : (∑ j∈range (n*B),blockSign h n a j*c j)=∑ i∈range B,s i*c (a.val*B+i) := by
      rw [block_sum hh a]
      conv_rhs => lhs; arg 1; rw [show B=h+h by dsimp only [B]; omega]
      rw [sum_range_add]
      have hl : ∑ i∈range h,s i*c (a.val*B+i)= -(∑ i∈range h,c (a.val*B+i)) := by
        rw [←sum_neg_distrib]; apply sum_congr rfl; intro i hi; simp [s,mem_range.mp hi]
      rw [hl]; simp only [s,show ∀ i : ℕ,¬h+i<h from fun i => by omega,ite_false,one_mul,←Nat.add_assoc,B]
      ring
    have hcs := sum_mul_sq_le_sq_mul_sq (range B) s (fun i => c (a.val*B+i))
    have hs (i : ℕ) : s i^2=1 := by dsimp only [s]; split_ifs <;> norm_num
    rw [hpair,he]
    simpa only [hs,sum_const,card_range,nsmul_eq_mul,mul_one] using hcs
  have hsplit (k : ℕ) : ∑ j∈range (k*B),c j^2=∑ l∈range k,∑ i∈range B,c (l*B+i)^2 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]
  have hsum := sum_le_sum (s:=univ) fun a (_ : a∈(univ : Finset (Fin n))) => hfix a
  rw [←mul_sum,Fin.sum_univ_eq_sum_range (fun l => ∑ i∈range B,c (l*B+i)^2),←hsplit] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (range_mono hlen)
    (fun i _ _ => sq_nonneg (c i))) (Nat.cast_nonneg B))

/-- Tail of a block contrast: subtract the number of remaining left-half
nodes from the number of remaining right-half nodes. -/
def tentWeight (h n : ℕ) (a : Fin n) (i : ℕ) :=
  contrastWeight (n*(2*h)) (blockSign h n a) i

private theorem tent_count {h n : ℕ} (hh : 0 < h) (a : Fin n) (i : ℕ) :
    tentWeight h n a i =
      (∑ j∈range h,if i ≤ a.val*(2*h)+h+j then (1:ℝ) else 0)-
      (∑ j∈range h,if i ≤ a.val*(2*h)+j then (1:ℝ) else 0) := by
  rw [←block_sum hh a (fun j => if i ≤ j then (1:ℝ) else 0)]
  unfold tentWeight contrastWeight
  apply sum_congr rfl; intro j _
  by_cases hji : i ≤ j <;> simp [hji]

/-- The middle half of a block has at least half the peak weight. -/
theorem tent_core_lower {l n : ℕ} (hl : 0<l) (a : Fin n) {i : ℕ}
    (hlo : a.val*(2*(2*l))+l ≤ i) (hhi : i ≤ a.val*(2*(2*l))+3*l) :
    (l:ℝ) ≤ tentWeight (2*l) n a i := by
  have count (s H : ℕ) :
      (∑ j∈range H,if i ≤ s+j then (1:ℝ) else 0)=((H-(i-s):ℕ):ℝ) := by
    rw [←sum_filter]
    have he : (range H).filter (fun j => i ≤ s+j)=Ico (i-s) H := by
      ext j
      simp only [mem_filter,mem_range,mem_Ico]
      omega
    rw [he]
    simp
  rw [tent_count (by omega),count,count,le_sub_iff_add_le]
  exact_mod_cast (show l+(2*l-(i-a.val*(2*(2*l)))) ≤ 2*l-(i-(a.val*(2*(2*l))+2*l)) by omega)

/-- Only the interior of the corresponding block has positive tent weight. -/
theorem tent_height_and_support {h n : ℕ} (hh : 0 < h) (a : Fin n) (i : ℕ) :
    0 ≤ tentWeight h n a i ∧ tentWeight h n a i ≤ h ∧
    (tentWeight h n a i ≠ 0 → a.val*(2*h) < i ∧ i < a.val*(2*h)+2*h) := by
  rw [tent_count hh]
  let s := a.val*(2*h)
  let c (b : ℕ) := ∑ j∈range h,if i ≤ b+j then (1:ℝ) else 0
  change 0 ≤ c (s+h)-c s ∧ c (s+h)-c s ≤ h ∧ (c (s+h)-c s ≠ 0 → _)
  have mono : c s ≤ c (s+h) := sum_le_sum fun j _ => by
    by_cases hj : i ≤ s+j
    · rw [ite_eq_left hj,ite_eq_left (show i ≤ s+h+j by omega)]
    · rw [ite_eq_right hj]
      split_ifs <;> norm_num
  have hc : 0 ≤ c s := sum_nonneg fun j _ => by split_ifs <;> norm_num
  have upper : c (s+h) ≤ h := by
    have hu := sum_le_sum (s:=range h) (g:=fun _ => (1:ℝ)) (fun j _ =>
      show (if i ≤ s+h+j then (1:ℝ) else 0) ≤ 1 by split_ifs <;> norm_num)
    simpa only [sum_const,card_range,nsmul_eq_mul,mul_one] using hu
  refine ⟨sub_nonneg.mpr mono,by linarith only [upper,hc],?_⟩
  intro hn
  change s < i ∧ i < s+2*h
  constructor
  · by_contra! hl
    have hl' (j : ℕ) : i ≤ s+j := by omega
    have hr' (j : ℕ) : i ≤ s+h+j := by omega
    exact hn (by simp [c,hl',hr'])
  · by_contra! hl
    have hzero (b : ℕ) (hb : b ≤ s+h) : c b=0 := sum_eq_zero fun j hj => by
      have hj' := mem_range.mp hj
      exact ite_eq_right (by omega)
    exact hn (by rw [hzero _ (by omega),hzero _ (by omega),sub_self])

/-- The pointwise sum over all squared tent weights costs only h². -/
theorem tent_column_square {h n : ℕ} (hh : 0 < h) (i : ℕ) :
    (∑ a : Fin n,tentWeight h n a i^2) ≤ (h:ℝ)^2 := by
  classical
  by_cases he : ∃ a : Fin n,tentWeight h n a i ≠ 0
  · obtain ⟨a,ha⟩ := he
    have index (b : Fin n) (hb : tentWeight h n b i ≠ 0) : i/(2*h)=b.val := by
      obtain ⟨lo,hi⟩ := (tent_height_and_support hh b i).2.2 hb
      exact Nat.div_eq_of_lt_le (by omega) (by simpa [Nat.succ_mul] using hi)
    rw [sum_eq_single a]
    · exact pow_le_pow_left₀ (tent_height_and_support hh a i).1 (tent_height_and_support hh a i).2.1 2
    · intro b _ hba
      have hz : tentWeight h n b i=0 := by
        by_contra hb
        exact hba (Fin.ext ((index b hb).symm.trans (index a ha)))
      simp [hz]
    · simp
  · push Not at he
    simp [he]


/-- The sum of the equal-prime terms over every tent is bounded using
Chebyshev's elementary global theta bound. The cutoff M may exceed A+2hn. -/
theorem prime_tent_diagonal_upper {A h n M : ℕ} (hh : 0 < h)
    (hend : A+n*(2*h) ≤ M) :
    (∑ a : Fin n,∑ i∈range (n*(2*h)),if (A+i).Prime then
      (tentWeight h n a i*Real.log (A+i:ℕ))^2 else 0) ≤ 
      (h:ℝ)^2*Real.log M*(Real.log 4*M) := by
  let l := n*(2*h)
  let w (p : ℕ) : ℝ := if p.Prime then Real.log p else 0
  have hw (p : ℕ) : 0 ≤ w p := by dsimp only [w]; split_ifs <;> positivity [Real.log_natCast_nonneg p]
  have hlog := Real.log_natCast_nonneg M
  have row (i : ℕ) (hi : i∈range l) :
      (∑ a : Fin n,if (A+i).Prime then (tentWeight h n a i*Real.log (A+i:ℕ))^2 else 0) ≤ 
        (h:ℝ)^2*Real.log M*w (A+i) := by
    by_cases hp : (A+i).Prime
    · simp only [ite_eq_left hp,mul_pow,←sum_mul,w]
      have hpM : A+i ≤ M := by change A+l ≤ M at hend; have := mem_range.mp hi; omega
      have hlo := Real.log_le_log (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr hpM : ((A+i:ℕ):ℝ) ≤ M)
      have h0 := Real.log_natCast_nonneg (A+i)
      have hs := mul_le_mul_of_nonneg_right (tent_column_square (n:=n) hh i) (sq_nonneg (Real.log (A+i:ℕ)))
      nlinarith only [hs,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hlo h0) (sq_nonneg (h:ℝ))]
    · simp [hp,w]
  have hlen : A+l ≤ M := hend
  have htotal : (∑ i∈range l,w (A+i)) ≤ Chebyshev.theta M := by
    have he := sum_range_add w A l
    have hbefore := sum_nonneg (s:=range A) (fun i _ => hw i)
    have hpart := sum_le_sum_of_subset_of_nonneg (f:=w) (range_mono (show A+l ≤ M+1 by omega))
      (fun i _ _ => hw i)
    have htheta : (∑ p∈range (M+1),w p)=Chebyshev.theta M := by
      rw [Chebyshev.theta_eq_sum_Icc,Nat.floor_natCast,sum_filter,Nat.range_succ_eq_Icc_zero]
    rw [←htheta]
    linarith only [he,hbefore,hpart]
  rw [sum_comm]
  calc
    _ ≤ ∑ i∈range l,(h:ℝ)^2*Real.log M*w (A+i) := sum_le_sum row
    _ = (h:ℝ)^2*Real.log M*(∑ i∈range l,w (A+i)) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (htotal.trans (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg M)))
      (mul_nonneg (sq_nonneg _) hlog)

/-- Odd residue row of a genuine-prime block. Pairing with an odd input
gives the tent-weighted sum of true primes, with all nonunits removed. -/
def primeContrastRow (N A h n : ℕ) (a : Fin n) (u : ZMod N) : ℝ :=
  let U (v : ZMod N) := ∑ i∈range (n*(2*h)),
    if (A+i).Coprime N ∧ (A+i).Prime ∧ ((A+i:ℕ):ZMod N)=v then
      contrastWeight (n*(2*h)) (blockSign h n a) i*Real.log (A+i) else 0
  (U u-U (-u))/2

theorem primeContrastRow_odd {N A h n : ℕ} (a : Fin n) (v : ZMod N) :
    primeContrastRow N A h n a (-v) = -primeContrastRow N A h n a v := by
  simp only [primeContrastRow,neg_neg]; ring

theorem primeContrast_row_pairing {N A h n : ℕ} [NeZero N] (a : Fin n) (b : ZMod N→ℝ)
    (ho : ∀ v,b (-v)= -b v) :
    primeContrast h n a (primeShellWeight N A b)=∑ v,primeContrastRow N A h n a v*b v := by
  let t (i : ℕ) := contrastWeight (n*(2*h)) (blockSign h n a) i
  let U (v : ZMod N) := ∑ i∈range (n*(2*h)),
    if (A+i).Coprime N ∧ (A+i).Prime ∧ ((A+i:ℕ):ZMod N)=v then t i*Real.log (A+i) else 0
  have he : primeContrast h n a (primeShellWeight N A b)=∑ v,U v*b v := by
    dsimp only [primeContrast,primeShellWeight,U,t]; simp only [sum_mul]; rw [sum_comm]
    apply sum_congr rfl
    intro i _
    by_cases hc : (A+i).Coprime N ∧ (A+i).Prime
    · let u : ZMod N := ((A+i:ℕ):ZMod N)
      rw [ite_eq_left hc,sum_eq_single u]
      · rw [ite_eq_left (And.intro hc.1 (And.intro hc.2 (show ((A+i:ℕ):ZMod N)=u from rfl)))]
        dsimp only [u]; ring
      · intro v _ hv
        rw [ite_eq_right (fun h => hv h.2.2.symm),zero_mul]
      · simp
    · have hfalse (v : ZMod N) : ¬((A+i).Coprime N ∧ (A+i).Prime ∧ ((A+i:ℕ):ZMod N)=v) :=
        fun h => hc ⟨h.1,h.2.1⟩
      simp only [ite_eq_right hc,ite_eq_right (hfalse _),zero_mul,mul_zero,sum_const_zero]
  have hn : (∑ v : ZMod N,U (-v)*b v) = -(∑ v : ZMod N,U v*b v) := by
    have h := Equiv.sum_comp (Equiv.neg (ZMod N)) (fun v => U v*b (-v))
    simp only [Equiv.neg_apply,neg_neg,ho,mul_neg,sum_neg_distrib] at h
    exact h
  rw [he]
  change _=∑ v : ZMod N,(U v-U (-v))/2*b v
  have halg (v : ZMod N) : (U v-U (-v))/2*b v=(U v*b v-U (-v)*b v)/2 := by ring
  simp only [halg,←sum_div,sum_sub_distrib,hn]; ring

/-- A Rayleigh lower bound for a coefficient vector already gives a lower
bound on the selected block contrasts of its residue vector. -/
theorem prime_contrast_direction_energy {N A h n : ℕ} [NeZero N]
    (I : Finset (Fin n)) {δ : ℝ} (hδ : 0<δ)
    (x : Fin n→ℝ) (hgram :
      δ*(∑ a∈I,x a^2) ≤ ∑ v : ZMod N,(∑ a∈I,x a*primeContrastRow N A h n a v)^2) :
    let b (v : ZMod N) := ∑ a∈I,x a*primeContrastRow N A h n a v
    let B := ∑ v,b v^2
    δ*B ≤ ∑ a∈I,primeContrast h n a (primeShellWeight N A b)^2 := by
  intro b B
  have ho (v : ZMod N) : b (-v)= -b v := by
    dsimp only [b]; simp only [primeContrastRow_odd,mul_neg,sum_neg_distrib]
  let F (a : Fin n) := primeContrast h n a (primeShellWeight N A b)
  have hrep : ∑ a∈I,x a*F a=B := by
    calc
      _ = ∑ a∈I,∑ v : ZMod N,(x a*primeContrastRow N A h n a v)*b v := by
        apply sum_congr rfl; intro a _
        dsimp only [F]; rw [primeContrast_row_pairing a b ho,mul_sum]
        apply sum_congr rfl; intro v _; ring
      _ = _ := by rw [sum_comm]; apply sum_congr rfl; intro v _; rw [←sum_mul,pow_two]
  have hcs := sum_mul_sq_le_sq_mul_sq I x F
  rw [hrep] at hcs
  have hpos : 0≤B := sum_nonneg fun _ _ => sq_nonneg _
  have hs : 0≤∑ a∈I,F a^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hscaled := mul_le_mul_of_nonneg_left hcs hδ.le
  have hsub := mul_le_mul_of_nonneg_right hgram hs
  change δ*(∑ a∈I,x a^2)*(∑ a∈I,F a^2)≤B*(∑ a∈I,F a^2) at hsub
  rcases hpos.eq_or_lt with he | hp
  · rw [←he,mul_zero]
    exact hs
  · apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith only [hscaled,hsub]

theorem prime_contrast_direction_floor {N A h n m : ℕ} [NeZero N] (hh : 0<h)
    (hlen : n*(2*h) ≤ m) (I : Finset (Fin n)) {δ : ℝ} (hδ : 0<δ)
    (x : Fin n→ℝ) (hgram :
      δ*(∑ a∈I,x a^2) ≤ ∑ v : ZMod N,(∑ a∈I,x a*primeContrastRow N A h n a v)^2) :
    let b (v : ZMod N) := ∑ a∈I,x a*primeContrastRow N A h n a v
    let B := ∑ v,b v^2
    δ*B ≤ (2*h:ℕ)*variation m (primeShellWeight N A b) := by
  intro b B
  have hpart : (∑ a∈I,primeContrast h n a (primeShellWeight N A b)^2) ≤
      ∑ a,primeContrast h n a (primeShellWeight N A b)^2 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ I) (fun _ _ _ => sq_nonneg _)
  exact (prime_contrast_direction_energy I hδ x hgram).trans
    (hpart.trans (block_contrasts_le_variation hh hlen (primeShellWeight N A b)))

theorem prime_contrast_gram_floor {N A h n m : ℕ} [NeZero N] (hh : 0<h)
    (hlen : n*(2*h) ≤ m) (I : Finset (Fin n)) {δ : ℝ} (hδ : 0<δ)
    (hgram : ∀ x : Fin n→ℝ,
      δ*(∑ a∈I,x a^2) ≤ ∑ v : ZMod N,(∑ a∈I,x a*primeContrastRow N A h n a v)^2)
    (x : Fin n→ℝ) :
    let b (v : ZMod N) := ∑ a∈I,x a*primeContrastRow N A h n a v
    let B := ∑ v,b v^2
    δ*B ≤ (2*h:ℕ)*variation m (primeShellWeight N A b) := by
  exact prime_contrast_direction_floor hh hlen I hδ x (hgram x)

end LiLiuRemotePrefix
#print axioms LiLiuRemotePrefix.prefix_contrast_identity
#print axioms LiLiuRemotePrefix.block_contrasts_le_variation
#print axioms LiLiuRemotePrefix.tent_height_and_support
#print axioms LiLiuRemotePrefix.tent_core_lower
#print axioms LiLiuRemotePrefix.tent_column_square
#print axioms LiLiuRemotePrefix.prime_tent_diagonal_upper
#print axioms LiLiuRemotePrefix.primeContrastRow_odd
#print axioms LiLiuRemotePrefix.primeContrast_row_pairing
#print axioms LiLiuRemotePrefix.prime_contrast_gram_floor
#print axioms LiLiuRemotePrefix.prime_contrast_direction_floor
#print axioms LiLiuRemotePrefix.prime_contrast_direction_energy
