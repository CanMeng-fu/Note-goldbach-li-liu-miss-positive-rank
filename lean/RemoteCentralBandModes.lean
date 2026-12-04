import RemotePrimeRatioExpansion
import RemoteModelLineMap
import RemoteLowPrimeMass

noncomputable section
open Finset ConditionalGoldbach
open scoped ComplexConjugate

namespace LiLiuRemoteSelberg

private theorem exp_tail_doubled (z : ℂ) (m : ℕ) (hm : 2*‖z‖ ≤ (m:ℝ)) :
    ‖Complex.exp z-∑ l ∈ range m,z^l/l.factorial‖ ≤ 2*Real.exp (2*‖z‖)/(2:ℝ)^m := by
  have hs : ‖z‖/(m.succ:ℝ) ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    push_cast
    linarith
  apply (Complex.exp_bound' hs).trans
  have he := Real.pow_div_factorial_le_exp (2*‖z‖) (show 0≤2*‖z‖ by positivity) m
  rw [mul_pow] at he
  apply (le_div_iff₀ (by positivity)).mpr
  linarith only [show (‖z‖^m/m.factorial*2)*(2:ℝ)^m =
    2*((2:ℝ)^m*‖z‖^m/m.factorial) by ring,he]

private def bandMomentMap {r : ℕ} (m : ℕ) (b lam : Fin r → ℂ) :
    EuclideanSpace ℂ (Fin r) →ₗ[ℂ] (Fin m → ℂ) where
  toFun z l := ∑ j, z j * b j * lam j^(l:ℕ)
  map_add' z w := by ext l; simp [add_mul,sum_add_distrib]
  map_smul' a z := by
    ext l
    simp only [PiLp.smul_apply,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun j _ => by ring

/-- Taylor conditions for an interval with arbitrary centre and radius. -/
theorem interval_phase_modes {r m : ℕ} (t : Fin r → ℝ) (x₀ R H e : ℝ)
    (ht : ∀ j, |t j|≤H) (hm : 2*H*R≤(m:ℝ))
    (hprec : 2*H*R+e≤(m:ℝ)*Real.log 2) :
    ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
      Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ U) ≤ m ∧
      ∀ z ∈ U, ∀ x : ℝ, |x-x₀|≤R →
        ‖∑ j, z j*heightPhase (-x) (t j)‖ ≤ 2*Real.exp (-e)*(∑ j, ‖z j‖) := by
  let lam (j : Fin r) := -(t j:ℂ)*Complex.I
  let b (j : Fin r) := Complex.exp (lam j*(x₀:ℂ))
  let F := bandMomentMap m b lam
  refine ⟨LinearMap.ker F,?_,?_⟩
  · rw [F.quotKerEquivRange.finrank_eq]
    simpa only [Module.finrank_fin_fun] using (LinearMap.range F).finrank_le
  intro z hz x hx
  let y := x-x₀
  have hb (j : Fin r) : ‖b j‖=1 := by simp [b,lam,Complex.norm_exp]
  have harg (j : Fin r) : ‖lam j*(y:ℂ)‖ ≤ H*R := by
    simp only [lam,norm_mul,norm_neg,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,mul_one]
    exact mul_le_mul (ht j) hx (abs_nonneg _) ((abs_nonneg _).trans (ht j))
  let P (j : Fin r) := ∑ l ∈ range m, (lam j*(y:ℂ))^l/l.factorial
  have herr (j : Fin r) : ‖Complex.exp (lam j*(y:ℂ))-P j‖ ≤ 2*Real.exp (-e) := by
    apply (exp_tail_doubled _ _ (by linarith only [harg j,hm])).trans
    have hp : (2:ℝ)^m = Real.exp ((m:ℝ)*Real.log 2) := by
      rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
    rw [hp,mul_div_assoc,←Real.exp_sub]
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [harg j,hprec])) (by norm_num)
  have hmom (l : ℕ) (hl : l < m) : ∑ j, z j*b j*lam j^l = 0 :=
    congrFun (show F z = 0 from hz) ⟨l,hl⟩
  have hpoly : ∑ j, z j*b j*P j = 0 := by
    dsimp only [P]
    simp only [mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro l hl
    have h : (∑ j, z j*b j*((lam j*(y:ℂ))^l/l.factorial)) =
        (∑ j, z j*b j*lam j^l)*((y:ℂ)^l/l.factorial) := by
      rw [sum_mul]
      exact sum_congr rfl fun j _ => by rw [mul_pow]; ring
    rw [h,hmom l (mem_range.mp hl),zero_mul]
  have heq (j : Fin r) : heightPhase (-x) (t j) = b j*Complex.exp (lam j*(y:ℂ)) := by
    simp only [heightPhase,b,←Complex.exp_add,lam,y,Complex.ofReal_neg,Complex.ofReal_sub]
    congr 1
    ring
  simp_rw [heq,←mul_assoc]
  rw [←sub_zero (∑ j, _),←hpoly,←sum_sub_distrib]
  simp only [←mul_sub]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ j, ‖z j‖*(2*Real.exp (-e)) := by
      apply sum_le_sum fun j _ => ?_
      simp only [norm_mul,hb,mul_one]
      exact mul_le_mul_of_nonneg_left (herr j) (norm_nonneg _)
    _ = _ := by rw [←sum_mul,mul_comm]

/-- For heights at most K L, a logarithmic spatial band of radius 2 sees only
O(L) independent moment conditions up to any prescribed exponential precision. -/
theorem central_band_phase_modes {K B : ℝ} (hK : 0≤K) (hB : 0<B) :
    ∃ C : ℝ, 0<C ∧ ∀ {r : ℕ} {L : ℝ}, 0<L → ∀ t : Fin r → ℝ,
      (∀ j, |t j|≤K*L) → ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
        Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ U) ≤ ⌈C*L⌉₊ ∧
        ∀ z ∈ U, ∀ x : ℝ, |x-L|≤2 →
          ‖∑ j, z j*heightPhase (-x) (t j)‖ ≤
            2*Real.exp (-B*L)*(∑ j, ‖z j‖) := by
  let d := Real.log 2
  have hd : 0<d := Real.log_pos (by norm_num)
  let C := 4*K+(4*K+B)/d
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro r L hL t ht
  have hcast := Nat.le_ceil (C*L)
  have h1 : 4*K*L ≤ C*L :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hL.le
  have h2 := mul_le_mul_of_nonneg_right hcast hd.le
  have heq : C*L*d = 4*K*L*d+(4*K+B)*L := by dsimp [C]; field_simp
  rw [heq] at h2
  simp only [neg_mul]
  exact interval_phase_modes t L 2 (K*L) (B*L) ht
    (by linarith only [h1,hcast]) (by linarith only [h2,show 0≤4*K*L*d by positivity])

/-- The actual Selberg synthesis on the frozen central interval has arbitrarily
small polynomial size on a common subspace of logarithmic codimension. -/
theorem central_band_synthesis_modes {K B : ℝ} (hK : 0≤K) (hB : 0<B) :
    ∃ C : ℝ, 0<C ∧ ∀ {r N : ℕ}, 1<N → ∀ t : Fin r → ℝ,
      (∀ j, |t j|≤K*Real.log N) → ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
        Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ U) ≤ ⌈C*Real.log N⌉₊ ∧
        ∀ z ∈ U, ∀ (X a : ℝ), 1<X → 0≤a → ∀ n : ℕ,
          (3/8:ℝ)*N≤n → (n:ℝ)≤(5/8:ℝ)*N →
          ‖longResidueCoeff X (fun j => line a (t j)) z n‖ ≤
            2*(r:ℝ)*Real.exp (-B*Real.log N)*lowAmplitude n*‖z‖ := by
  obtain ⟨C,hC,h⟩ := central_band_phase_modes hK hB
  refine ⟨C,hC,?_⟩
  intro r N hN t ht
  have hL : 0<Real.log N := Real.log_pos (by exact_mod_cast hN)
  obtain ⟨U,hu,he⟩ := h hL t ht
  refine ⟨U,hu,?_⟩
  intro z hz X a hX ha n hlo hhi
  have hNr : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hnr : (0:ℝ)<n := by linarith
  have hnf : 0<n := by exact_mod_cast hnr
  have hlog : |Real.log n-Real.log N|≤2 := by
    have hrat : (N:ℝ)/n≤3 := (div_le_iff₀ hnr).mpr (by linarith)
    have hh := Real.log_le_sub_one_of_pos (div_pos hNr hnr)
    rw [Real.log_div hNr.ne' hnr.ne'] at hh
    exact abs_le.mpr ⟨by linarith,by linarith [Real.log_le_log hnr (show (n:ℝ)≤N by linarith)]⟩
  have hbase (j : Fin r) : longColumnCoeff X (line a (t j)) n =
      longColumnCoeff X (a:ℂ) n * heightPhase (-Real.log n) (t j) :=
    translated_column X a (t j) hnf
  have heq : longResidueCoeff X (fun j => line a (t j)) z n =
      longColumnCoeff X (a:ℂ) n * ∑ j,z j*heightPhase (-Real.log n) (t j) := by
    calc
      _ = ∑ j,z j*longColumnCoeff X (line a (t j)) n := synthesis_column ..
      _ = _ := by simp_rw [hbase]; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  have hnorm : (∑ j, ‖z j‖) ≤ (r:ℝ)*‖z‖ :=
    (sum_le_sum fun j _ => PiLp.norm_apply_le z j).trans_eq (by simp)
  have hc := longColumnCoeff_norm_le hX (s:=(a:ℂ)) ha n
  have ham := (norm_nonneg _).trans hc
  rw [heq,norm_mul]
  apply (mul_le_mul hc (he z hz _ hlog) (norm_nonneg _) ham).trans
  have hh := mul_le_mul_of_nonneg_left hnorm
    (show 0≤lowAmplitude n*(2*Real.exp (-B*Real.log N)) by
      exact mul_nonneg ham (by positivity))
  linarith only [hh]

/-- All pairs with at least one endpoint in the frozen central interval are
negligible on the same subspace, including pairs whose other endpoint is far away. -/
theorem central_incident_pair_mass {K B : ℝ} (hK : 0≤K) (hB : 0<B) :
    ∃ C : ℝ, 0<C ∧ ∀ {r N : ℕ}, 1<N → ∀ t : Fin r → ℝ,
      (∀ j, |t j|≤K*Real.log N) → ∃ U : Submodule ℂ (EuclideanSpace ℂ (Fin r)),
        Module.finrank ℂ (EuclideanSpace ℂ (Fin r) ⧸ U) ≤ ⌈C*Real.log N⌉₊ ∧
        ∀ z ∈ U, ∀ (X a : ℝ), 1<X → 0≤a → ∀ M : ℕ, 1≤M →
          let f := longResidueCoeff X (fun j => line a (t j)) z
          let P := fun n : ℕ => (3/8:ℝ)*N≤n ∧ (n:ℝ)≤(5/8:ℝ)*N
          (∑ n ∈ Icc 1 M,∑ m ∈ Icc 1 M, if P n ∨ P m then ‖f n‖*‖f m‖ else 0) ≤
            8*(Real.log 4+4)^2*(r:ℝ)^2*Real.exp (-B*Real.log N)*M*‖z‖^2 := by
  obtain ⟨C,hC,h⟩ := central_band_synthesis_modes hK hB
  refine ⟨C,hC,?_⟩
  intro r N hN t ht
  obtain ⟨U,hcod,hcent⟩ := h hN t ht
  refine ⟨U,hcod,?_⟩
  intro z hz X a hX ha M hM f P
  let w := lowAmplitude
  let S := Icc 1 M
  let H := (r:ℝ)*‖z‖
  let E := Real.exp (-B*Real.log N)
  let V := 2*E*H^2
  have hw (n : ℕ) : 0≤w n := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
  have hH : 0≤H := by dsimp [H]; positivity
  have hE : 0≤E := (Real.exp_pos _).le
  have hV : 0≤V := by dsimp [V]; positivity
  have hg (n : ℕ) : ‖f n‖ ≤ H*w n := by
    rw [show f n=_ from synthesis_column X (fun j => line a (t j)) z n]
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ _j : Fin r, ‖z‖*w n := by
        apply sum_le_sum fun j _ => ?_
        rw [norm_mul]
        have hs : 0≤(line a (t j)).re := by simpa [line] using ha
        exact mul_le_mul (PiLp.norm_apply_le z j) (longColumnCoeff_norm_le hX hs n)
          (norm_nonneg _) (norm_nonneg z)
      _ = H*w n := by simp [H,mul_assoc]
  have hlocal (n : ℕ) (hn : P n) : ‖f n‖ ≤ (2*E*H)*w n := by
    exact (hcent z hz X a hX ha n hn.1 hn.2).trans_eq (by dsimp only [E,H,w]; ring)
  have hpair (n m : ℕ) : (if P n ∨ P m then ‖f n‖*‖f m‖ else 0) ≤ V*(w n*w m) := by
    split
    · rename_i hhit
      rcases hhit with hn|hm
      · exact (mul_le_mul (hlocal n hn) (hg m) (norm_nonneg _)
          (by positivity [hw n])).trans_eq (by dsimp [V]; ring)
      · exact (mul_le_mul (hg n) (hlocal m hm) (norm_nonneg _)
          (mul_nonneg hH (hw n))).trans_eq (by dsimp [V]; ring)
    · exact mul_nonneg hV (mul_nonneg (hw n) (hw m))
  have hmass : (∑ n ∈ S, w n) ≤ 2*(Real.log 4+4)*Real.sqrt M := mangoldt_sqrt_prefix_le M hM
  calc
    _ ≤ ∑ n ∈ S, ∑ m ∈ S, V*(w n*w m) := sum_le_sum fun n _ => sum_le_sum fun m _ => hpair n m
    _ = V*(∑ n ∈ S,w n)^2 := by simp only [sq,mul_sum,sum_mul]; exact sum_comm
    _ ≤ V*(2*(Real.log 4+4)*Real.sqrt M)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sum_nonneg fun n _ => hw n) hmass 2) hV
    _ = _ := by dsimp only [V,E,H]; simp only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg M)]; ring

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.interval_phase_modes
#print axioms LiLiuRemoteSelberg.central_band_phase_modes
#print axioms LiLiuRemoteSelberg.central_band_synthesis_modes
#print axioms LiLiuRemoteSelberg.central_incident_pair_mass
