import RemoteSquareEndpointFiber

noncomputable section
open Finset

namespace LiLiuRemoteSelberg

theorem reflected_square_endpoint_mass {N A B Y X : ℕ} [NeZero N] (hA : A<N) (hB : 0<B)
    (hY : 1≤Y) (hYX : Y≤X) (hX : 1<X) (plus : Bool) (S : Finset (ℕ×ℕ))
    (hS : ∀ u∈S, 1≤u.1 ∧ u.1≤A ∧ 1≤u.2 ∧ u.1.Coprime N)
    (hT : ∀ u∈S,∃ x∈Icc Y X,reflectedEndpoint plus N u=x^2) :
    ∑ u∈S,1/(Real.sqrt u.1*Real.sqrt (reflectedEndpoint plus N u))≤
      (B:ℝ)*((4:ℝ)^16*(N:ℝ)^(1/4:ℝ)*(1/(Y:ℝ)+(1+Real.log X)/(N:ℝ)))+
      (Real.sqrt B)⁻¹*(1+Real.log X) := by
  classical
  let low := S.filter (fun u => u.1<B)
  let high := S.filter (fun u => ¬u.1<B)
  let w (u : ℕ×ℕ) := 1/(Real.sqrt u.1*Real.sqrt (reflectedEndpoint plus N u))
  let C := (4:ℝ)^16*(N:ℝ)^(1/4:ℝ)*(1/(Y:ℝ)+(1+Real.log X)/(N:ℝ))
  have hC : 0≤C := by dsimp only [C]; positivity [Real.log_natCast_nonneg X]
  have hmap (u : ℕ×ℕ) (hu : u∈low) : u.1∈range B := mem_range.mpr (mem_filter.mp hu).2
  have hlow : ∑ u∈low,w u≤(B:ℝ)*C := by
    rw [←sum_fiberwise_of_maps_to hmap w]
    apply (sum_le_sum (g:=fun _ => C) fun p _ => ?_).trans_eq
    · simp
    let U := low.filter (fun u => u.1=p)
    by_cases hn : U.Nonempty
    · obtain ⟨u,hu⟩ := hn
      obtain ⟨hul,hup⟩ := mem_filter.mp hu
      have hbase := hS u (mem_filter.mp hul).1
      rw [hup] at hbase
      have hsub (v : ℕ×ℕ) (hv : v∈U) := (mem_filter.mp (mem_filter.mp hv).1).1
      have hrow := fixed_row_square_mass hbase.2.2.2 (hbase.2.1.trans_lt hA) hY hYX hX plus U
        (fun v hv => ⟨(mem_filter.mp hv).2,(hS v (hsub v hv)).2.2.1⟩)
        (fun v hv => hT v (hsub v hv))
      apply (sum_le_sum (g:=fun v => 1/Real.sqrt (reflectedEndpoint plus N v)) fun v hv => ?_).trans hrow
      have hp : 1≤Real.sqrt v.1 := (Real.one_le_sqrt).mpr (by exact_mod_cast (hS v (hsub v hv)).1)
      dsimp only [w]; rw [one_div,mul_inv_rev,one_div]
      exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hp)
    · change ∑ u∈U,w u≤C
      simpa [not_nonempty_iff_eq_empty.mp hn] using hC
  have hhi := large_row_square_mass hA plus high
    (fun u hu => ⟨(hS u (mem_filter.mp hu).1).2.1,(hS u (mem_filter.mp hu).1).2.2.1⟩)
    (fun u hu => le_of_not_gt (mem_filter.mp hu).2)
    (fun u hu => by
      obtain ⟨x,hx,he⟩ := hT u (mem_filter.mp hu).1
      exact ⟨x,mem_Icc.mpr ⟨hY.trans (mem_Icc.mp hx).1,(mem_Icc.mp hx).2⟩,he⟩) hB
  have hharm : ∑ x∈Icc 1 X,1/(x:ℝ)≤1+Real.log X := by
    simpa only [one_div,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] using harmonic_le_one_add_log X
  rw [←sum_filter_add_sum_filter_not S (fun u => u.1<B) w]
  exact add_le_add hlow (hhi.trans (mul_le_mul_of_nonneg_left hharm (by positivity)))

end LiLiuRemoteSelberg

#print axioms LiLiuRemoteSelberg.reflected_square_endpoint_mass
