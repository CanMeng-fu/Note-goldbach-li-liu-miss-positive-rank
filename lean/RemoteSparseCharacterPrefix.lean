import RemoteCharacterPrefixEnergy

noncomputable section
open ConditionalGoldbach Filter Finset
namespace LiLiuUniformCutoff

private def invRoot (n : ℕ) : ℝ := (Real.sqrt (n:ℝ))⁻¹

private theorem invRoot_step {R n : ℕ} (hR : 0<R) (hn : R≤n) :
    0 ≤ invRoot n-invRoot (n+1) ∧
    invRoot n-invRoot (n+1) ≤ invRoot R/(R:ℝ) := by
  let x := Real.sqrt (n:ℝ)
  let y := Real.sqrt ((n+1:ℕ):ℝ)
  let r := Real.sqrt (R:ℝ)
  have hr : (0:ℝ)<R := by exact_mod_cast hR
  have hr' : 0<r := Real.sqrt_pos.mpr hr
  have hrx : r≤x := Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hxy : x≤y := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
  have hx := hr'.trans_le hrx
  have hy := hx.trans_le hxy
  have hsx : x^2=n := Real.sq_sqrt (Nat.cast_nonneg _)
  have hsy : y^2=(n:ℝ)+1 := by simpa only [y,Nat.cast_add_one] using Real.sq_sqrt (Nat.cast_nonneg (n+1))
  have hsr : r^2=R := Real.sq_sqrt hr.le
  have hdiff : (y-x)*(y+x)=1 := by nlinarith only [hsx,hsy]
  have hid : x⁻¹-y⁻¹=1/(x*y*(y+x)) := by
    field_simp [hx.ne',hy.ne',(add_pos hy hx).ne']; nlinarith only [hdiff]
  change 0≤x⁻¹-y⁻¹ ∧ x⁻¹-y⁻¹≤r⁻¹/(R:ℝ)
  rw [hid,←one_div r,div_div]
  refine ⟨by positivity,one_div_le_one_div_of_le (mul_pos hr' hr) ?_⟩
  calc
    r*(R:ℝ) = r*r*r := by rw [←hsr]; ring
    _ ≤ x*y*(y+x) := mul_le_mul (mul_le_mul hrx (hrx.trans hxy) hr'.le hx.le)
      ((hrx.trans hxy).trans (le_add_of_nonneg_right hx.le)) hr'.le (mul_nonneg hx.le hy.le)

private def abelOutput (R : ℕ) (F : ℕ→ℂ) (j : ℕ) :=
  (invRoot (R+j):ℂ)*F j+∑ i∈range j,((invRoot (R+i)-invRoot (R+i+1):ℝ):ℂ)*F i

private theorem abel_shell_energy {R : ℕ} (hR : 0<R) (F : ℕ→ℂ) :
    ∑ j∈range (R+1),‖abelOutput R F j‖^2 ≤ (10/(R:ℝ))*∑ j∈range (R+1),‖F j‖^2 := by
  let S := range (R+1)
  let u := invRoot R
  let H := ∑ i∈S,‖F i‖^2
  let Z := ∑ i∈S,‖F i‖
  have hr : 0<(R:ℝ) := by exact_mod_cast hR
  have hu : 0≤u := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have usq : u^2=1/(R:ℝ) := by dsimp only [u,invRoot]; rw [inv_pow,Real.sq_sqrt hr.le,one_div]
  have hH : 0≤H := sum_nonneg fun _ _ => sq_nonneg _
  have hZ : 0≤Z := sum_nonneg fun _ _ => norm_nonneg _
  have hcs : Z^2≤((R:ℝ)+1)*H := by
    simpa [S,H,Z] using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => ‖F i‖)
  have hbound (j : ℕ) (hj : j∈S) : ‖abelOutput R F j‖^2≤
      2*u^2*‖F j‖^2+2*(u/(R:ℝ))^2*Z^2 := by
    have hnorm : ‖abelOutput R F j‖≤u*‖F j‖+(u/(R:ℝ))*Z := by
      apply (norm_add_le ..).trans
      apply add_le_add
      · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by dsimp [invRoot]; positivity)]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact inv_anti₀ (Real.sqrt_pos.mpr hr) (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_add_right R j))
      · apply (norm_sum_le ..).trans
        calc
          _ ≤ ∑ i∈range j,(u/(R:ℝ))*‖F i‖ := by
            apply sum_le_sum
            intro i _
            have hd := invRoot_step hR (Nat.le_add_right R i)
            rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd.1]
            exact mul_le_mul_of_nonneg_right hd.2 (norm_nonneg _)
          _ ≤ _ := by
            rw [←mul_sum]
            apply mul_le_mul_of_nonneg_left _ (div_nonneg hu hr.le)
            exact sum_le_sum_of_subset_of_nonneg (range_mono (mem_range.mp hj).le) (fun i _ _ => norm_nonneg _)
    have hs := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    nlinarith only [hs,sq_nonneg (u*‖F j‖-u/R*Z)]
  have hsum := sum_le_sum (s:=range (R+1)) hbound
  rw [sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul,Nat.cast_add_one] at hsum
  change _≤2*u^2*H+((R:ℝ)+1)*(2*(u/(R:ℝ))^2*Z^2) at hsum
  have hcnt : (R:ℝ)+1≤2*R := by
    have h1 : (1:ℝ)≤R := by exact_mod_cast hR
    linarith
  have hz2 : Z^2≤2*(R:ℝ)*H := hcs.trans (mul_le_mul_of_nonneg_right hcnt hH)
  have hsecond := mul_le_mul hcnt (mul_le_mul_of_nonneg_left hz2 (by positivity : 0≤2*(u/(R:ℝ))^2))
    (by positivity : 0≤2*(u/(R:ℝ))^2*Z^2) (by positivity : 0≤2*(R:ℝ))
  -- The diagonal contribution costs two units. The accumulated differences
  -- cost eight with the endpoint included.
  change _ ≤ _*H
  have hend : 2*(R:ℝ)*(2*(u/(R:ℝ))^2*(2*R*H))=8*u^2*H := by field_simp; ring
  rw [hend] at hsecond
  calc
    _ ≤ 2*u^2*H+((R:ℝ)+1)*(2*(u/(R:ℝ))^2*Z^2) := hsum
    _ ≤ 2*u^2*H+8*u^2*H := add_le_add_right hsecond _
    _ = _ := by rw [usq]; ring

/-- Centered unweighted character prefixes over R through 2R. Leaving
the first term out does not change a centered prefix. -/
def centeredShell (R : ℕ) (g : ℕ→ℂ) (j : ℕ) :=
  let Q (i : ℕ) := ∑ n∈range i,g (R+n+1)
  Q j - (∑ i∈range (R+1),Q i)/((R+1:ℕ):ℂ)

private theorem centered_le (R : ℕ) (Q : ℕ→ℂ) (s : ℂ) :
    ∑ j∈range (R+1),‖Q j-(∑ i∈range (R+1),Q i)/((R+1:ℕ):ℂ)‖^2 ≤
    4*∑ j∈range (R+1),‖Q j+s‖^2 := by
  let S := range (R+1)
  let H (j : ℕ) := Q j+s
  let avg := (∑ i∈S,H i)/((R+1:ℕ):ℂ)
  have hr : 0<((R+1:ℕ):ℝ) := by positivity
  have hz (j : ℕ) : Q j-(∑ i∈S,Q i)/((R+1:ℕ):ℂ)=H j-avg := by
    dsimp only [avg,H,S]; rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
    push_cast; field_simp; ring
  have hcs : (∑ i∈S,‖H i‖)^2 ≤ ((R+1:ℕ):ℝ)*∑ i∈S,‖H i‖^2 := by
    simpa [S] using sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => ‖H i‖)
  have hav : ((R+1:ℕ):ℝ)*‖avg‖^2≤∑ i∈S,‖H i‖^2 := by
    dsimp only [avg]; rw [norm_div,div_pow,Complex.norm_natCast]
    have hh := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S H) 2).trans hcs
    field_simp; exact hh
  have h := sum_le_sum (s:=S) (fun j _ => show ‖H j-avg‖^2 ≤ 2*‖H j‖^2+2*‖avg‖^2 by
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (H j) avg) 2,sq_nonneg (‖H j‖-‖avg‖)])
  rw [sum_add_distrib,←mul_sum,sum_const] at h
  change _≤4*∑ i∈S,‖H i‖^2
  change (∑ j∈S,‖Q j-(∑ i∈S,Q i)/((R+1:ℕ):ℂ)‖^2)≤_
  simp_rw [hz]
  simpa only [S,card_range,nsmul_eq_mul] using h.trans (show _≤4*∑ i∈S,‖H i‖^2 by
    simp only [S,card_range,nsmul_eq_mul] at hav ⊢; linarith only [hav])

def rawTerm {N : ℕ} [NeZero N] (χ : Character N) (n : ℕ) : ℂ :=
  ((ArithmeticFunction.vonMangoldt n:ℝ):ℂ)*χ n

private theorem abel_eq_character {N R : ℕ} [NeZero N] (hR : 0<R) (χ : Character N) (j : ℕ) :
    abelOutput R (fun i => characterPrefix N χ (R+i)) j =
      (invRoot R:ℂ)*characterPrefix N χ R+
      ∑ i∈range j,-(Real.sqrt (2*Real.pi):ℂ)*rawTerm χ (R+i+1) := by
  have hi (n : ℕ) (hn : 0<n) : (invRoot n:ℂ)*BPC.cpsi N χ n =
      -(Real.sqrt (2*Real.pi):ℂ)*rawTerm χ n := by
    have hs : (n:ℂ)^(1/2:ℂ)=(Real.sqrt n:ℂ) := by
      rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow (Nat.cast_nonneg n)]; norm_num
    have hn' : (Real.sqrt n:ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
    dsimp only [BPC.cpsi,rawTerm,invRoot]; rw [hs,Complex.ofReal_inv]; field_simp
  induction j with
  | zero => simp [abelOutput]
  | succ j ih =>
    have hpre := sum_Icc_succ_top (show 1≤R+j+1 by omega) (BPC.cpsi N χ)
    change characterPrefix N χ (R+j+1)=characterPrefix N χ (R+j)+BPC.cpsi N χ (R+j+1) at hpre
    change _= (invRoot R:ℂ)*characterPrefix N χ R+_ at ih
    rw [sum_range_succ,←add_assoc,←ih]
    simp only [abelOutput,sum_range_succ,show R+(j+1)=R+j+1 by omega,hpre,Complex.ofReal_sub]
    linear_combination hi (R+j+1) (by omega)

theorem centered_character_shell_energy : ∃ C : ℝ,0<C ∧ ∀ (N : ℕ) [NeZero N], Real.exp 10<(N:ℝ) →
    20≤Real.log N → GRH N → ∀ χ : Character N,χ≠1 → ∀ R : ℕ,0<R → 2*R+1≤N^5 →
    ∑ j∈range (R+1),‖centeredShell R (rawTerm χ) j‖^2≤C*(R:ℝ)^2*(Real.log N)^3 := by
  obtain ⟨C,hC,h⟩ := character_prefix_shell_energy
  refine ⟨1080*C/(2*Real.pi),by positivity,?_⟩
  intro N inst big h20 hg χ hχ R hR hsize
  let f := rawTerm χ
  let F (j : ℕ) := characterPrefix N χ (R+j)
  let A := (-(Real.sqrt (2*Real.pi):ℂ))
  have hA : ‖A‖^2=2*Real.pi := by
    simp only [A,norm_neg,Complex.norm_real,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (by positivity : 0≤2*Real.pi)]
  have ha : A≠0 := by intro he; rw [he,norm_zero,zero_pow (by decide : 2≠0)] at hA; linarith [Real.pi_pos]
  let Z := (invRoot R:ℂ)*F 0/A
  let Q (j : ℕ) := ∑ i∈range j,f (R+i+1)
  have habel (j : ℕ) : A*(Q j+Z)=abelOutput R F j := by
    have e := abel_eq_character hR χ j
    dsimp only [F] at e ⊢
    rw [e]; dsimp only [Q,Z,F]; rw [mul_add,mul_sum]
    simp only [add_zero]
    change (∑ i∈range j,A*f (R+i+1))+A*((invRoot R:ℂ)*characterPrefix N χ R/A)=
      (invRoot R:ℂ)*characterPrefix N χ R+(∑ i∈range j,A*f (R+i+1))
    field_simp; ring
  let S := (range (R+1)).image (fun i => R+i)
  have hf := h N big h20 hg χ hχ (2*R+1) S (by omega) hsize (by
    rintro n hn; obtain ⟨i,hi,rfl⟩ := mem_image.mp hn; have := mem_range.mp hi; omega)
  have hsum : (∑ n∈S,‖characterPrefix N χ n‖^2)=∑ j∈range (R+1),‖F j‖^2 :=
    sum_image (fun _ _ _ _ e => Nat.add_left_cancel e)
  rw [hsum] at hf
  have hrr : 0<(R:ℝ) := by exact_mod_cast hR
  have hR1 : (1:ℝ)≤R := by exact_mod_cast hR
  have hle : ((2*R+1:ℕ):ℝ)≤3*R := by push_cast; linarith
  have hL : 0≤(Real.log N)^3 := by positivity [Real.log_natCast_nonneg N]
  have hup := (abel_shell_energy hR F).trans (mul_le_mul_of_nonneg_left hf (by positivity))
  have hz := centered_le R Q Z
  have hz' := mul_le_mul_of_nonneg_left hz (sq_nonneg ‖A‖)
  rw [show ‖A‖^2*(4*∑ j∈range (R+1),‖Q j+Z‖^2) =
      4*∑ j∈range (R+1),‖abelOutput R F j‖^2 by
    simp_rw [←habel,norm_mul,mul_pow,←mul_sum]; ring] at hz'
  rw [hA] at hz'
  have hbig := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hle 3) hC.le) hL
  have hi := hz'.trans ((mul_le_mul_of_nonneg_left hup (by norm_num : (0:ℝ)≤4)).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbig (by positivity : 0≤10/(R:ℝ))) (by norm_num : (0:ℝ)≤4)))
  change (∑ j∈range (R+1),‖Q j-(∑ i∈range (R+1),Q i)/((R+1:ℕ):ℂ)‖^2)≤_
  apply (mul_le_mul_iff_right₀ (by positivity : 0<2*Real.pi)).mp
  apply hi.trans_eq
  field_simp; ring


/-- Energy of an arbitrary superposition supported on s nonprincipal
characters. The support size and the coefficient l² norm are explicit. -/
theorem sparse_character_shell_energy : ∃ C : ℝ,0<C ∧ ∀ (N : ℕ) [NeZero N], Real.exp 10<(N:ℝ) →
    20≤Real.log N → GRH N → ∀ (R : ℕ),0<R → 2*R+1≤N^5 →
    ∀ (s : Finset (Character N)),(∀ χ∈s,χ≠1) → ∀ z : Character N→ℂ,
      let f (n : ℕ) := ∑ χ∈s,z χ*rawTerm χ n
      (∑ j∈range (R+1),‖centeredShell R f j‖^2) ≤
        C*(R:ℝ)^2*(Real.log N)^3*(s.card:ℝ)*(∑ χ∈s,‖z χ‖^2) := by
  obtain ⟨C,hC,h⟩ := centered_character_shell_energy
  refine ⟨C,hC,?_⟩
  intro N inst big h20 hg R hR hsize s hs z f
  have expand (j : ℕ) : centeredShell R f j=∑ χ∈s,z χ*centeredShell R (rawTerm χ) j := by
    let Q (χ : Character N) (i : ℕ) := ∑ n∈range i,rawTerm χ (R+n+1)
    have hQ (i : ℕ) : ∑ n∈range i,f (R+n+1)=∑ χ∈s,z χ*Q χ i := by
      dsimp only [f,Q]; rw [sum_comm]; simp only [mul_sum]
    simp only [centeredShell,hQ]
    rw [sum_comm (s:=range (R+1)) (t:=s),sum_div]
    simp only [←mul_sum,mul_sub,mul_div_assoc,sum_sub_distrib,Q]
  let B := ∑ χ∈s,‖z χ‖^2
  have hB : 0≤B := sum_nonneg fun _ _ => sq_nonneg _
  have row (j : ℕ) : ‖centeredShell R f j‖^2≤B*∑ χ∈s,‖centeredShell R (rawTerm χ) j‖^2 := by
    rw [expand]
    have hab := norm_sum_le s (fun χ => z χ*centeredShell R (rawTerm χ) j)
    simp only [norm_mul] at hab
    exact (pow_le_pow_left₀ (norm_nonneg _) hab 2).trans (sum_mul_sq_le_sq_mul_sq ..)
  let cap := C*(R:ℝ)^2*(Real.log N)^3
  have hz := sum_le_sum (s:=range (R+1)) (fun j _ => row j)
  rw [←mul_sum,sum_comm] at hz
  have hb := sum_le_sum (s:=s) (g:=fun _ => cap) (fun χ hχ => h N big h20 hg χ (hs χ hχ) R hR hsize)
  rw [sum_const,nsmul_eq_mul] at hb
  exact hz.trans ((mul_le_mul_of_nonneg_left hb hB).trans_eq (by dsimp [cap,B]; ring))

/-- A candidate superposition with positive coefficient energy and a
threshold-scale variance must contain sufficiently many characters. The
factor phi(N) is the mass of an unnormalized unit-character column. -/
theorem large_support_of_character_floor : ∃ C : ℝ,0<C ∧ ∀ (N : ℕ) [NeZero N], Real.exp 10<(N:ℝ) →
    20≤Real.log N → GRH N → ∀ R : ℕ,0<R → 2*R+1≤N^5 →
    ∀ (s : Finset (Character N)),(∀ χ∈s,χ≠1) → ∀ (z : Character N→ℂ) (k : ℕ) (δ : ℝ),
      let B := ∑ χ∈s,‖z χ‖^2
      let f (n : ℕ) := ∑ χ∈s,z χ*rawTerm χ n
      0<B → δ*(R:ℝ)^2*(N.totient:ℝ)*B <
        (k:ℝ)*(∑ j∈range (R+1),‖centeredShell R f j‖^2) →
      δ*(N.totient:ℝ)<C*(k:ℝ)*(Real.log N)^3*s.card := by
  obtain ⟨C,hC,h⟩ := sparse_character_shell_energy
  refine ⟨C,hC,?_⟩
  intro N inst big h20 hg R hR hsize s hs z k δ B f hB hf
  have hu := mul_le_mul_of_nonneg_left (h N big h20 hg R hR hsize s hs z) (Nat.cast_nonneg (α:=ℝ) k)
  have hh := hf.trans_le hu
  have fac : 0<(R:ℝ)^2*B := mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr hR)) hB
  apply (mul_lt_mul_iff_left₀ fac).mp
  change _*(_*B)<_*(_*B)
  change δ*(R:ℝ)^2*(N.totient:ℝ)*B<(k:ℝ)*(C*(R:ℝ)^2*(Real.log N)^3*s.card*B) at hh
  nlinarith only [hh]


/-- The sum of prefix variances over an orthonormal family costs only
the number of available characters, independently of the family size. -/
theorem packet_family_trace : ∃ C : ℝ,0<C ∧ ∀ (N : ℕ) [NeZero N], Real.exp 10<(N:ℝ) →
    20≤Real.log N → GRH N → ∀ R : ℕ,0<R → 2*R+1≤N^5 →
    ∀ (s : Finset (Character N)),(∀ χ∈s,χ≠1) → ∀ (r : ℕ)
      (z : Fin r → EuclideanSpace ℂ s), Orthonormal ℂ z →
      let F (i : Fin r) (j : ℕ) := inner ℂ (z i)
        (WithLp.toLp 2 (fun χ : s => centeredShell R (rawTerm χ.val) j) : EuclideanSpace ℂ s)
      (∑ i : Fin r,∑ j∈range (R+1),‖F i j‖^2)≤
        (s.card:ℝ)*C*(R:ℝ)^2*(Real.log N)^3 := by
  obtain ⟨C,hC,h⟩ := centered_character_shell_energy
  refine ⟨C,hC,?_⟩
  intro N inst big h20 hg R hR hsize s hs r z hz F
  let V (j : ℕ) : EuclideanSpace ℂ s := WithLp.toLp 2 (fun χ : s => centeredShell R (rawTerm χ.val) j)
  have hrow (j : ℕ) : (∑ i : Fin r,‖F i j‖^2)≤∑ χ∈s,‖centeredShell R (rawTerm χ) j‖^2 := by
    have hh := hz.sum_inner_products_le (s:=univ) (V j)
    rw [EuclideanSpace.norm_sq_eq] at hh
    change (∑ i : Fin r,‖F i j‖^2)≤∑ χ : s,‖centeredShell R (rawTerm χ.val) j‖^2 at hh
    exact hh.trans_eq (sum_coe_sort s (fun χ : Character N => ‖centeredShell R (rawTerm χ) j‖^2))
  rw [sum_comm]
  apply (sum_le_sum (fun j _ => hrow j)).trans
  rw [sum_comm]
  have ht := sum_le_sum (s:=s) (g:=fun _ => C*(R:ℝ)^2*(Real.log N)^3)
    (fun χ hχ => h N big h20 hg χ (hs χ hχ) R hR hsize)
  rw [sum_const,nsmul_eq_mul] at ht
  exact ht.trans_eq (by ring)

/-- When every one of r orthogonal directions exceeds the normalized
arithmetic floor, their common character support has a factor r in its
necessary lower bound. -/
theorem family_support_of_floor : ∃ C : ℝ,0<C ∧ ∀ (N : ℕ) [NeZero N], Real.exp 10<(N:ℝ) →
    20≤Real.log N → GRH N → ∀ R : ℕ,0<R → 2*R+1≤N^5 →
    ∀ (s : Finset (Character N)),(∀ χ∈s,χ≠1) → ∀ (r : ℕ),0<r →
    ∀ (z : Fin r → EuclideanSpace ℂ s), Orthonormal ℂ z → ∀ (k : ℕ) (δ : ℝ),
      let F (i : Fin r) (j : ℕ) := inner ℂ (z i)
        (WithLp.toLp 2 (fun χ : s => centeredShell R (rawTerm χ.val) j) : EuclideanSpace ℂ s)
      (∀ i,δ*(R:ℝ)^2*(N.totient:ℝ)<(k:ℝ)*(∑ j∈range (R+1),‖F i j‖^2)) →
      (r:ℝ)*δ*(N.totient:ℝ)<C*(k:ℝ)*(Real.log N)^3*s.card := by
  obtain ⟨C,hC,h⟩ := packet_family_trace
  refine ⟨C,hC,?_⟩
  intro N inst big h20 hg R hR hsize s hs r hr z hz k δ F hf
  have hv := h N big h20 hg R hR hsize s hs r z hz
  change (∑ i : Fin r,∑ j∈range (R+1),‖F i j‖^2)≤_ at hv
  let _ : Nonempty (Fin r) := ⟨⟨0,hr⟩⟩
  have ht := sum_lt_sum_of_nonempty (univ_nonempty (α:=Fin r)) (fun i _ => hf i)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum] at ht
  apply (mul_lt_mul_iff_left₀ (sq_pos_of_pos (Nat.cast_pos.mpr hR : 0<(R:ℝ)))).mp
  nlinarith only [ht.trans_le (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α:=ℝ) k))]


end LiLiuUniformCutoff
#print axioms LiLiuUniformCutoff.centered_character_shell_energy
#print axioms LiLiuUniformCutoff.sparse_character_shell_energy
#print axioms LiLiuUniformCutoff.large_support_of_character_floor
#print axioms LiLiuUniformCutoff.packet_family_trace
#print axioms LiLiuUniformCutoff.family_support_of_floor
