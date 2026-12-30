/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge.SU11Weights

/-!
# Exact Multiplicity-One Theorem for Irreducible Unitary `SU(1, 1)` Representations

Proves unconditionally that every strongly continuous topologically irreducible unitary
representation `(H, U)` of `SU(1, 1)` on ANY complex Hilbert space `H` satisfies:
1. **Density of `U(1)`-finite vectors (`su11KFinite_dense`):** via the approximate identity
   `((1 + cos(θ / 2)) / 2)^n` on `[0, 4π]`.
2. **Exact multiplicity-one (`su11_irred_weightSpace_finrank_le_one`):** the spherical Hecke
   operators `T_k(g) = P_k U(g) P_k` on `su11WeightSpace U k` satisfy `T_k(gᵀ) = T_k(g)` (from
   Cartan `KAK`), commute pairwise, are `*`-closed (`T_k(g)* = T_k(g⁻¹)`), and act topologically
   irreducibly on `su11WeightSpace U k`, yielding `FiniteDimensional ℂ (su11WeightSpace U k)` and
   `Module.finrank ℂ (su11WeightSpace U k) ≤ 1` for every `k : ℤ`.
-/

namespace SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
open SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.Symmetries
open Complex Matrix MeasureTheory Filter
open scoped Matrix InnerProductSpace Topology Real
noncomputable section

section MultiplicityOne
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Section 1: Approximate-Identity Nonvanishing & Density of `U(1)`-Finite Vectors -/

private lemma su11_bump_in_exp_span (n : ℕ) :
    ∃ c : Fin (2 * n + 1) → ℂ, ∀ θ : ℝ,
      ((((1 + Real.cos (θ / 2)) / 2) ^ n : ℝ) : ℂ) =
        ∑ j : Fin (2 * n + 1), c j * Complex.exp (-(I * (((((j.1 : ℤ) - (n : ℤ)) : ℝ) / 2 * θ : ℝ) : ℂ))) := by
  have hpow (θ : ℝ) : (((1 + Real.cos (θ / 2)) / 2 : ℝ) : ℂ) =
      ((1 / 2 : ℂ) * (Complex.exp (-(I * (((θ / 4 : ℝ) : ℂ)))) +
        Complex.exp (I * (((θ / 4 : ℝ) : ℂ))))) ^ 2 := by
    have hcos : (Real.cos (θ / 2) : ℂ) =
        (Complex.exp (((θ / 2 : ℝ) : ℂ) * I) + Complex.exp (-(((θ / 2 : ℝ) : ℂ) * I))) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos, neg_mul]
    rw [mul_pow, add_sq, pow_two (Complex.exp _), pow_two (Complex.exp _), ← Complex.exp_add,
      ← Complex.exp_add, mul_assoc (2 : ℂ), ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    rw [show -(I * ((θ / 4 : ℝ) : ℂ)) + -(I * ((θ / 4 : ℝ) : ℂ)) = -(((θ / 2 : ℝ) : ℂ) * I) by push_cast; ring,
      show I * ((θ / 4 : ℝ) : ℂ) + I * ((θ / 4 : ℝ) : ℂ) = ((θ / 2 : ℝ) : ℂ) * I by push_cast; ring,
      Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_ofNat, hcos]
    ring
  refine ⟨fun j => ((2 * n).choose j.1 : ℂ) * (1 / 2 : ℂ) ^ (2 * n), fun θ => ?_⟩
  rw [Complex.ofReal_pow, hpow θ, ← pow_mul, mul_pow, add_pow, Finset.mul_sum]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => ((2 * n).choose j : ℂ) * (1 / 2 : ℂ) ^ (2 * n) *
    Complex.exp (-(I * (((((j : ℤ) - (n : ℤ)) : ℝ) / 2 * θ : ℝ) : ℂ)))) (2 * n + 1)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : j ≤ 2 * n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  have hsub : ((2 * n - j : ℕ) : ℂ) = 2 * (n : ℂ) - (j : ℂ) := by
    rw [Nat.cast_sub hjle]; push_cast; ring
  have hexp : (j : ℂ) * -(I * ((θ / 4 : ℝ) : ℂ)) + ((2 * n - j : ℕ) : ℂ) * (I * ((θ / 4 : ℝ) : ℂ)) =
      -(I * (((((j : ℤ) - (n : ℤ)) : ℝ) / 2 * θ : ℝ) : ℂ)) := by
    rw [hsub]; push_cast; ring
  rw [hexp]; ring

/-- **Approximate-Identity Nonvanishing for `SU(1, 1)`:** for any nonzero vector `v : H`, some
`U(1)` weight-space projection `su11WeightProj U hU k v` is nonzero. -/
theorem su11_exists_weightProj_ne_zero (U : SU11 →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SU11 => U g v) {v : H} (hv : v ≠ 0) :
    ∃ k : ℤ, su11WeightProj U hU k v ≠ 0 := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let φ : ℝ → ℝ := fun θ => (1 + Real.cos (θ / 2)) / 2
  have hφ_cont : Continuous φ := (continuous_const.add (Real.continuous_cos.comp (continuous_id.div_const 2))).div_const 2
  have hφ_nn (θ : ℝ) : 0 ≤ φ θ := by dsimp [φ]; linarith [Real.neg_one_le_cos (θ / 2)]
  have hφ_per : Function.Periodic φ (4 * Real.pi) := fun θ => by
    dsimp [φ]; rw [show (θ + 4 * Real.pi) / 2 = θ / 2 + 2 * Real.pi by ring, Real.cos_add_two_pi]
  have hcont_at : ContinuousAt (fun θ : ℝ => U (su11Rot θ) v) 0 := ((hU v).comp continuous_su11Rot).continuousAt
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousAt_iff.mp hcont_at (‖v‖ / 2) (by positivity)
  let δ : ℝ := min δ₀ Real.pi
  have hδ_pos : 0 < δ := lt_min hδ₀_pos Real.pi_pos
  have hδ_le_pi : δ ≤ Real.pi := min_le_right _ _
  have hsmall : ∀ θ : ℝ, |θ| < δ → ‖U (su11Rot θ) v - v‖ < ‖v‖ / 2 := fun θ hθ => by
    have h1 := hδ₀ (show dist θ 0 < δ₀ by rw [Real.dist_eq, sub_zero]; exact hθ.trans_le (min_le_left _ _))
    rw [dist_eq_norm, su11Rot_zero, map_one] at h1; exact h1
  let M : ℝ := (1 + Real.cos (δ / 2)) / 2
  let r : ℝ := (1 + Real.cos (δ / 4)) / 2
  have hM_nn : 0 ≤ M := hφ_nn δ
  have hMr_lt : M < r := by
    dsimp [M, r]
    have hcos := Real.strictAntiOn_cos
      (show δ / 4 ∈ Set.Icc 0 Real.pi by constructor <;> linarith)
      (show δ / 2 ∈ Set.Icc 0 Real.pi by constructor <;> linarith)
      (by linarith)
    linarith
  have hr_pos : 0 < r := lt_of_le_of_lt hM_nn hMr_lt
  have hMr : M / r < 1 := (div_lt_one hr_pos).mpr hMr_lt
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hM_nn hr_pos.le) hMr)
    (δ / (32 * Real.pi)) (by positivity)
  have hratio : (M / r) ^ n < δ / (32 * Real.pi) := by
    have h1 := hn n le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (div_nonneg hM_nn hr_pos.le) n)] at h1
  have hbn_ne : ∫ θ in (0 : ℝ)..(4 * Real.pi), ((φ θ ^ n : ℝ) : ℂ) • U (su11Rot θ) v ≠ 0 := by
    intro hzero
    have hper_vec : Function.Periodic (fun θ : ℝ => ((φ θ ^ n : ℝ) : ℂ) • U (su11Rot θ) v) (4 * Real.pi) := fun θ => by
      dsimp only; rw [hφ_per θ, su11Rot_add_four_pi]
    have hzero_sym : ∫ θ in (-2 * Real.pi : ℝ)..(2 * Real.pi), ((φ θ ^ n : ℝ) : ℂ) • U (su11Rot θ) v = 0 := by
      have h1 := hper_vec.intervalIntegral_add_eq (-2 * Real.pi) 0
      rw [zero_add, show (-2 * Real.pi : ℝ) + 4 * Real.pi = 2 * Real.pi by ring] at h1
      rw [h1, hzero]
    let I : ℝ := ∫ θ in (-2 * Real.pi : ℝ)..(2 * Real.pi), φ θ ^ n
    have hφ_on_small : ∀ θ ∈ Set.Icc (-(δ / 2)) (δ / 2), r ≤ φ θ := fun θ hθ => by
      dsimp [φ, r]
      have habs : |θ / 2| ≤ δ / 4 := by
        rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2]
      have hcos : Real.cos (δ / 4) ≤ Real.cos |θ / 2| :=
        Real.strictAntiOn_cos.antitoneOn
          (⟨abs_nonneg _, habs.trans (by linarith)⟩) (⟨by linarith, by linarith⟩) habs
      rw [Real.cos_abs] at hcos; linarith
    have hφ_on_big : ∀ θ ∈ Set.Icc (-2 * Real.pi) (2 * Real.pi), δ ≤ |θ| → φ θ ≤ M := fun θ hθ hbig => by
      dsimp [φ, M]
      have habs_le : |θ / 2| ≤ Real.pi := by rw [abs_le]; constructor <;> linarith [hθ.1, hθ.2]
      have habs_ge : δ / 2 ≤ |θ / 2| := by rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]; linarith
      have hcos : Real.cos |θ / 2| ≤ Real.cos (δ / 2) :=
        Real.strictAntiOn_cos.antitoneOn
          (⟨by linarith, by linarith⟩) (⟨abs_nonneg _, habs_le⟩) habs_ge
      rw [Real.cos_abs] at hcos; linarith
    have hI_ge : r ^ n * δ ≤ I := by
      have hint_sub : ∫ θ in (-(δ / 2))..(δ / 2), r ^ n ≤ ∫ θ in (-(δ / 2))..(δ / 2), φ θ ^ n :=
        intervalIntegral.integral_mono_on (by linarith) (continuous_const.intervalIntegrable _ _)
          ((hφ_cont.pow n).intervalIntegrable _ _) fun θ hθ => pow_le_pow_left₀ hr_pos.le (hφ_on_small θ hθ) n
      have hconst : ∫ _θ in (-(δ / 2))..(δ / 2), r ^ n = r ^ n * δ := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      have hle1 : ∫ θ in (-(δ / 2))..(δ / 2), φ θ ^ n ≤ ∫ θ in (-2 * Real.pi : ℝ)..(2 * Real.pi), φ θ ^ n := by
        have h1 : 0 ≤ ∫ θ in (-2 * Real.pi : ℝ)..(-(δ / 2)), φ θ ^ n :=
          intervalIntegral.integral_nonneg (by linarith) fun θ _ => pow_nonneg (hφ_nn θ) n
        have h2 : 0 ≤ ∫ θ in (δ / 2)..(2 * Real.pi), φ θ ^ n :=
          intervalIntegral.integral_nonneg (by linarith) fun θ _ => pow_nonneg (hφ_nn θ) n
        have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
          ((hφ_cont.pow n).intervalIntegrable (μ := volume) (-2 * Real.pi) (-(δ / 2)))
          ((hφ_cont.pow n).intervalIntegrable (μ := volume) (-(δ / 2)) (δ / 2))
        have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
          ((hφ_cont.pow n).intervalIntegrable (μ := volume) (-2 * Real.pi) (δ / 2))
          ((hφ_cont.pow n).intervalIntegrable (μ := volume) (δ / 2) (2 * Real.pi))
        simp only [Pi.pow_apply] at hsplit1 hsplit2
        linarith
      linarith
    have hI_pos : 0 < I := lt_of_lt_of_le (mul_pos (pow_pos hr_pos n) hδ_pos) hI_ge
    have hdiff_eq : -((I : ℂ) • v) =
        ∫ θ in (-2 * Real.pi : ℝ)..(2 * Real.pi), ((φ θ ^ n : ℝ) : ℂ) • (U (su11Rot θ) v - v) := by
      have h1 : ∫ θ in (-2 * Real.pi : ℝ)..(2 * Real.pi), ((φ θ ^ n : ℝ) : ℂ) • (U (su11Rot θ) v - v) =
          (∫ θ in (-2 * Real.pi : ℝ)..(2 * Real.pi), ((φ θ ^ n : ℝ) : ℂ) • U (su11Rot θ) v) -
          ∫ θ in (-2 * Real.pi : ℝ)..(2 * Real.pi), ((φ θ ^ n : ℝ) : ℂ) • v := by
        simp_rw [smul_sub]
        exact intervalIntegral.integral_sub
          (((Complex.continuous_ofReal.comp (hφ_cont.pow n)).smul ((hU v).comp continuous_su11Rot)).intervalIntegrable _ _)
          (((Complex.continuous_ofReal.comp (hφ_cont.pow n)).smul continuous_const).intervalIntegrable _ _)
      rw [h1, hzero_sym, zero_sub, intervalIntegral.integral_smul_const,
        show ∫ θ in (-2 * Real.pi : ℝ)..(2 * Real.pi), ((φ θ ^ n : ℝ) : ℂ) = (I : ℂ) from intervalIntegral.integral_ofReal]
    have hnorm_le : I * ‖v‖ ≤ ∫ θ in (-2 * Real.pi : ℝ)..(2 * Real.pi), φ θ ^ n * ‖U (su11Rot θ) v - v‖ := by
      rw [show I * ‖v‖ = ‖-((I : ℂ) • v)‖ by rw [norm_neg, norm_smul, Complex.norm_real, Real.norm_of_nonneg hI_pos.le],
        hdiff_eq]
      refine (intervalIntegral.norm_integral_le_integral_norm (by linarith)).trans (le_of_eq (intervalIntegral.integral_congr fun θ _ => ?_))
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (hφ_nn θ) n)]
    let g : ℝ → ℝ := fun θ => φ θ ^ n * ‖U (su11Rot θ) v - v‖
    have hg_cont : Continuous g := (hφ_cont.pow n).mul (((hU v).comp continuous_su11Rot).sub continuous_const).norm
    have hpt : ∀ θ ∈ Set.Icc (-2 * Real.pi) (2 * Real.pi),
        g θ ≤ (‖v‖ / 2) * φ θ ^ n + (2 * ‖v‖) * M ^ n := fun θ hθ => by
      by_cases hlt : |θ| < δ
      · have h1 : g θ ≤ φ θ ^ n * (‖v‖ / 2) :=
          mul_le_mul_of_nonneg_left (hsmall θ hlt).le (pow_nonneg (hφ_nn θ) n)
        have h2 : 0 ≤ (2 * ‖v‖) * M ^ n := mul_nonneg (by positivity) (pow_nonneg hM_nn n)
        linarith
      · push Not at hlt
        have hnorm2 : ‖U (su11Rot θ) v - v‖ ≤ 2 * ‖v‖ :=
          (norm_sub_le _ _).trans (by rw [(U (su11Rot θ)).norm_map]; linarith)
        have h1 : g θ ≤ M ^ n * (2 * ‖v‖) :=
          mul_le_mul (pow_le_pow_left₀ (hφ_nn θ) (hφ_on_big θ hθ hlt) n) hnorm2 (norm_nonneg _) (pow_nonneg hM_nn n)
        have h2 : 0 ≤ (‖v‖ / 2) * φ θ ^ n := mul_nonneg (by positivity) (pow_nonneg (hφ_nn θ) n)
        linarith
    have hint_bound : ∫ θ in (-2 * Real.pi : ℝ)..(2 * Real.pi), g θ ≤
        (‖v‖ / 2) * I + (8 * Real.pi * ‖v‖) * M ^ n := by
      have hint_a : IntervalIntegrable (fun u : ℝ => ‖v‖ / 2 * φ u ^ n) volume (-2 * Real.pi) (2 * Real.pi) :=
        (continuous_const.mul (hφ_cont.pow n)).intervalIntegrable _ _
      have hint_b : IntervalIntegrable (fun _u : ℝ => 2 * ‖v‖ * M ^ n) volume (-2 * Real.pi) (2 * Real.pi) :=
        continuous_const.intervalIntegrable _ _
      have hmono := intervalIntegral.integral_mono_on (by linarith) (hg_cont.intervalIntegrable (μ := volume) _ _)
        (hint_a.add hint_b) hpt
      rw [intervalIntegral.integral_add hint_a hint_b,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hmono
      linarith
    have hMn_lt : 8 * Real.pi * M ^ n < I / 4 := by
      have hmul := (div_lt_iff₀ (pow_pos hr_pos n)).mp (by rwa [← div_pow] : M ^ n / r ^ n < δ / (32 * Real.pi))
      have h1 : 32 * Real.pi * M ^ n < r ^ n * δ := by
        have := mul_lt_mul_of_pos_left hmul (show 0 < 32 * Real.pi by positivity)
        rwa [show 32 * Real.pi * (δ / (32 * Real.pi) * r ^ n) = r ^ n * δ by field_simp [Real.pi_ne_zero]] at this
      linarith
    nlinarith [hnorm_le, hint_bound, hMn_lt]
  obtain ⟨c, hc⟩ := su11_bump_in_exp_span n
  have hexp : ∫ θ in (0 : ℝ)..(4 * Real.pi), ((φ θ ^ n : ℝ) : ℂ) • U (su11Rot θ) v =
      ∑ j : Fin (2 * n + 1), (c j * ((4 * Real.pi : ℝ) : ℂ)) •
        su11WeightProj U hU ((j.1 : ℤ) - (n : ℤ)) v := by
    simp_rw [show ∀ θ : ℝ, ((φ θ ^ n : ℝ) : ℂ) =
        ∑ j : Fin (2 * n + 1), c j * Complex.exp (-(I * (((((j.1 : ℤ) - (n : ℤ) : ℤ) : ℝ) / 2 * θ : ℝ) : ℂ))) from
      fun θ => by simpa only [Int.cast_sub, Int.cast_natCast] using hc θ,
      Finset.sum_smul, mul_smul]
    have hint (j : Fin (2 * n + 1)) : IntervalIntegrable
        (fun θ : ℝ => c j • Complex.exp (-(I * (((((j.1 : ℤ) - (n : ℤ) : ℤ) : ℝ) / 2 * θ : ℝ) : ℂ))) • U (su11Rot θ) v)
        volume 0 (4 * Real.pi) :=
      ((continuous_su11WeightIntegrand U hU ((j.1 : ℤ) - (n : ℤ)) v).const_smul (c j)).intervalIntegrable (μ := volume) 0 (4 * Real.pi)
    rw [intervalIntegral.integral_finsetSum fun j _ => hint j]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [intervalIntegral.integral_smul]
    have hproj : su11WeightProj U hU ((j.1 : ℤ) - (n : ℤ)) v =
        (((4 * Real.pi : ℝ) : ℂ)⁻¹) • ∫ θ in (0 : ℝ)..(4 * Real.pi),
          Complex.exp (-(I * (((((j.1 : ℤ) - (n : ℤ) : ℤ) : ℝ) / 2 * θ : ℝ) : ℂ))) • U (su11Rot θ) v := rfl
    rw [hproj, smul_smul, smul_smul, mul_assoc,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity)), mul_one]
  rw [hexp] at hbn_ne
  obtain ⟨j, _, hj_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hbn_ne
  exact ⟨(j.1 : ℤ) - (n : ℤ), right_ne_zero_of_smul hj_ne⟩

/-- The `U(1)`-finite subspace `H_K = span_ℂ (⋃ k, H(k))` is dense in `H`. -/
theorem su11KFinite_dense (U : SU11 →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SU11 => U g v) :
    (Submodule.span ℂ (⋃ k : ℤ, (su11WeightSpace U k : Set H))).topologicalClosure = ⊤ := by
  let S := Submodule.span ℂ (⋃ k : ℤ, (su11WeightSpace U k : Set H))
  have hcl : IsClosed (S.topologicalClosure : Set H) := S.isClosed_topologicalClosure
  have : CompleteSpace S.topologicalClosure := hcl.completeSpace_coe
  rw [← Submodule.orthogonal_eq_bot_iff]
  refine eq_bot_iff.mpr fun v hv => ?_
  by_contra hv0
  obtain ⟨k, hk_ne⟩ := su11_exists_weightProj_ne_zero U hU hv0
  have hmem : su11WeightProj U hU k v ∈ S.topologicalClosure :=
    S.le_topologicalClosure (Submodule.subset_span (Set.mem_iUnion.mpr ⟨k, su11WeightProj_mem U hU k v⟩))
  have horth : ⟪su11WeightProj U hU k v, v⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp hv _ hmem
  have hsq : ⟪su11WeightProj U hU k v, su11WeightProj U hU k v⟫_ℂ = 0 := by
    rw [su11WeightProj_selfAdj, su11WeightProj_idem, horth]
  exact hk_ne (inner_self_eq_zero (𝕜 := ℂ) |>.mp hsq)

/-! ### Section 2: Commutative Spherical Hecke Operators & Multiplicity-One Theorem -/

/-- The `k`-th compressed spherical Hecke operator `T_k(g) = P_k U(g) P_k` on `su11WeightSpace U k`. -/
def su11HeckeOp (U : SU11 →* (H →ₗᵢ[ℂ] H)) (hU : ∀ v : H, Continuous fun g : SU11 => U g v)
    (k : ℤ) (g : SU11) : su11WeightSpace U k →L[ℂ] su11WeightSpace U k :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨su11WeightProj U hU k (U g v.1), su11WeightProj_mem U hU k _⟩
      map_add' := fun u v => Subtype.ext (by simp)
      map_smul' := fun c v => Subtype.ext (by simp) }
    1 fun v => by
      change ‖su11WeightProj U hU k (U g v.1)‖ ≤ 1 * ‖v.1‖
      calc ‖su11WeightProj U hU k (U g v.1)‖ ≤ ‖su11WeightProj U hU k‖ * ‖U g v.1‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖U g v.1‖ := mul_le_mul_of_nonneg_right
            (LinearMap.mkContinuous_norm_le _ zero_le_one _) (norm_nonneg _)
        _ = 1 * ‖v.1‖ := by rw [(U g).norm_map]

lemma su11HeckeOp_apply (U : SU11 →* (H →ₗᵢ[ℂ] H)) (hU : ∀ v : H, Continuous fun g : SU11 => U g v)
    (k : ℤ) (g : SU11) (v : su11WeightSpace U k) :
    (su11HeckeOp U hU k g v).1 = su11WeightProj U hU k (U g v.1) := rfl

/-- Key transpose invariance: `P_k U(gᵀ) P_k = P_k U(g) P_k` for every `g ∈ SU(1, 1)` (from `KAK`). -/
lemma su11HeckeOp_transpose (U : SU11 →* (H →ₗᵢ[ℂ] H)) (hU : ∀ v : H, Continuous fun g : SU11 => U g v)
    (k : ℤ) (g : SU11) :
    su11HeckeOp U hU k (su11Transpose g) = su11HeckeOp U hU k g := by
  obtain ⟨θ₁, t, θ₂, rfl⟩ := su11_exists_KAK g
  have htr : su11Transpose (su11Rot θ₁ * su11Boost t * su11Rot θ₂) =
      su11Rot θ₂ * su11Boost t * su11Rot θ₁ := by
    rw [su11Transpose_mul, su11Transpose_mul, su11Transpose_rot, su11Transpose_boost, su11Transpose_rot, mul_assoc]
  rw [htr]
  ext v
  simp only [su11HeckeOp_apply, map_mul]
  change su11WeightProj U hU k (U (su11Rot θ₂) (U (su11Boost t) (U (su11Rot θ₁) v.1))) =
    su11WeightProj U hU k (U (su11Rot θ₁) (U (su11Boost t) (U (su11Rot θ₂) v.1)))
  rw [v.2 θ₁, v.2 θ₂, map_smul, map_smul, map_smul, map_smul, map_smul, map_smul,
    su11WeightProj_rot_right, su11WeightProj_rot_right, smul_smul, smul_smul, mul_comm]

/-- **Commutativity of the Spherical Hecke Family:** `T_k(g₁) T_k(g₂) = T_k(g₂) T_k(g₁)` for all
`g₁, g₂ ∈ SU(1, 1)`. -/
theorem su11HeckeOp_comm (U : SU11 →* (H →ₗᵢ[ℂ] H)) (hU : ∀ v : H, Continuous fun g : SU11 => U g v)
    (k : ℤ) (g₁ g₂ : SU11) :
    Commute (su11HeckeOp U hU k g₁) (su11HeckeOp U hU k g₂) := by
  have hmul : ∀ a b : SU11, ∀ v : su11WeightSpace U k,
      ((su11HeckeOp U hU k a * su11HeckeOp U hU k b) v).1 =
        (((4 * Real.pi : ℝ) : ℂ)⁻¹) • ∫ θ in (0 : ℝ)..(4 * Real.pi),
          Complex.exp (-(I * (((k : ℝ) / 2 * θ : ℝ) : ℂ))) • (su11HeckeOp U hU k (a * su11Rot θ * b) v).1 := by
    intro a b v
    change su11WeightProj U hU k (U a (su11WeightProj U hU k (U b v.1))) = _
    let L : H →L[ℂ] H := (su11WeightProj U hU k).comp (U a).toContinuousLinearMap
    change L ((((4 * Real.pi : ℝ) : ℂ)⁻¹) • _) = _
    rw [map_smul, ← L.intervalIntegral_comp_comm
      ((continuous_su11WeightIntegrand U hU k (U b v.1)).intervalIntegrable 0 (4 * Real.pi))]
    congr 1; refine intervalIntegral.integral_congr fun θ _ => ?_
    change su11WeightProj U hU k (U a (Complex.exp (-(I * (((k : ℝ) / 2 * θ : ℝ) : ℂ))) • U (su11Rot θ) (U b v.1))) = _
    rw [map_smul, map_smul]
    congr 1; rw [su11HeckeOp_apply, map_mul, map_mul]; rfl
  rw [commute_iff_eq]
  calc su11HeckeOp U hU k g₁ * su11HeckeOp U hU k g₂
      = su11HeckeOp U hU k (su11Transpose g₂) * su11HeckeOp U hU k (su11Transpose g₁) := by
          ext v
          rw [hmul g₁ g₂ v, hmul (su11Transpose g₂) (su11Transpose g₁) v]
          congr 1; refine intervalIntegral.integral_congr fun θ _ => ?_
          have htr : su11Transpose (g₁ * su11Rot θ * g₂) = su11Transpose g₂ * su11Rot θ * su11Transpose g₁ := by
            rw [su11Transpose_mul, su11Transpose_mul, su11Transpose_rot, mul_assoc]
          rw [← htr, su11HeckeOp_transpose]
    _ = su11HeckeOp U hU k g₂ * su11HeckeOp U hU k g₁ := by
          rw [su11HeckeOp_transpose, su11HeckeOp_transpose]

/-- `*`-closure of the spherical Hecke family: `star (T_k(g)) = T_k(g⁻¹)`. -/
lemma su11HeckeOp_star (U : SU11 →* (H →ₗᵢ[ℂ] H)) (hU : ∀ v : H, Continuous fun g : SU11 => U g v)
    (k : ℤ) (g : SU11) :
    star (su11HeckeOp U hU k g) = su11HeckeOp U hU k g⁻¹ := by
  change ContinuousLinearMap.adjoint (su11HeckeOp U hU k g) = su11HeckeOp U hU k g⁻¹
  symm; rw [ContinuousLinearMap.eq_adjoint_iff]
  intro u v
  change ⟪(su11HeckeOp U hU k g⁻¹ u).1, v.1⟫_ℂ = ⟪u.1, (su11HeckeOp U hU k g v).1⟫_ℂ
  simp only [su11HeckeOp_apply]
  rw [← su11WeightProj_selfAdj, su11WeightProj_eq_self U hU v.2,
    su11WeightProj_selfAdj, su11WeightProj_eq_self U hU u.2]
  have hinv : U g (U g⁻¹ u.1) = u.1 := by
    change (U g * U g⁻¹) u.1 = u.1; rw [← map_mul, mul_inv_cancel, map_one]; rfl
  conv_rhs => rw [← hinv]
  exact ((U g).inner_map_map _ _).symm

/-- Topological irreducibility of `(H, U)` passes to the spherical Hecke family on `su11WeightSpace U k`. -/
lemma su11HeckeOp_irred (U : SU11 →* (H →ₗᵢ[ℂ] H)) (hU : ∀ v : H, Continuous fun g : SU11 => U g v)
    (hirr : IsUnitaryIrreducible U) (k : ℤ) :
    IsTopologicallyIrreducibleFamily (Set.range (su11HeckeOp U hU k)) := by
  intro W hW_cl hW_inv
  by_cases hW_bot : W = ⊥
  · exact Or.inl hW_bot
  · right
    obtain ⟨w, hwW, hw0⟩ : ∃ w ∈ W, w ≠ 0 := by
      by_contra h; push Not at h; exact hW_bot (eq_bot_iff.mpr h)
    let M : Submodule ℂ H := (Submodule.span ℂ {x : H | ∃ g : SU11, x = U g w.1}).topologicalClosure
    have hM_cl : IsClosed (M : Set H) := Submodule.isClosed_topologicalClosure _
    have hM_inv : ∀ h : SU11, ∀ x ∈ M, U h x ∈ M := fun h x hx => by
      have hspan : ∀ y ∈ Submodule.span ℂ {x : H | ∃ g : SU11, x = U g w.1},
          U h y ∈ Submodule.span ℂ {x : H | ∃ g : SU11, x = U g w.1} := fun y hy =>
        Submodule.span_induction
          (by rintro _ ⟨g, rfl⟩; exact Submodule.subset_span ⟨h * g, by rw [map_mul]; rfl⟩)
          (by simp) (fun _ _ _ _ h1 h2 => by rw [map_add]; exact Submodule.add_mem _ h1 h2)
          (fun c _ _ h1 => by rw [map_smul]; exact Submodule.smul_mem _ c h1) hy
      have hcont : Continuous fun y : H => U h y := (U h).continuous
      have hsub : (Submodule.span ℂ {x : H | ∃ g : SU11, x = U g w.1} : Set H) ⊆ (U h) ⁻¹' (M : Set H) :=
        fun y hy => Submodule.le_topologicalClosure _ (hspan y hy)
      exact (hM_cl.preimage hcont).closure_subset_iff.mpr hsub hx
    have hM_ne : M ≠ ⊥ := fun hbot => hw0 (Subtype.ext ((Submodule.mem_bot ℂ).mp
      (hbot ▸ Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨1, by simp⟩))))
    have hM_top : M = ⊤ := (hirr.2 M hM_cl hM_inv).resolve_left hM_ne
    let P_to : H →L[ℂ] su11WeightSpace U k :=
      (su11WeightProj U hU k).codRestrict (su11WeightSpace U k) (su11WeightProj_mem U hU k)
    have hP_maps : ∀ x ∈ Submodule.span ℂ {x : H | ∃ g : SU11, x = U g w.1}, P_to x ∈ W := fun x hx =>
      Submodule.span_induction
        (by rintro _ ⟨g, rfl⟩; exact hW_inv _ ⟨g, rfl⟩ w hwW)
        (by simp) (fun _ _ _ _ h1 h2 => by rw [map_add]; exact W.add_mem h1 h2)
        (fun c _ _ h1 => by rw [map_smul]; exact W.smul_mem c h1) hx
    have hP_cl : ∀ x ∈ M, P_to x ∈ W :=
      (hW_cl.preimage P_to.continuous).closure_subset_iff.mpr hP_maps
    refine eq_top_iff.mpr fun v _ => ?_
    have hv_eq : P_to v.1 = v := Subtype.ext (su11WeightProj_eq_self U hU v.2)
    rw [← hv_eq]
    exact hP_cl v.1 (hM_top ▸ Submodule.mem_top)

/-- **Unconditional Multiplicity-One Theorem for `SU(1, 1)`:**
For EVERY strongly continuous topologically irreducible unitary representation `(H, U)` of
`SU(1, 1)` on ANY complex Hilbert space `H` and EVERY half-integer weight `k / 2` (`k : ℤ`),
the `U(1)` weight space `su11WeightSpace U k` is finite-dimensional with `dim_ℂ ≤ 1`. -/
theorem su11_irred_weightSpace_finrank_le_one (U : SU11 →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ v : H, Continuous fun g : SU11 => U g v)
    (hirr : IsUnitaryIrreducible U) (k : ℤ) :
    FiniteDimensional ℂ (su11WeightSpace U k) ∧ Module.finrank ℂ (su11WeightSpace U k) ≤ 1 := by
  refine hilbert_commutative_schur_finrank_le_one (su11HeckeOp_irred U hU hirr k) ?_ ?_
  · rintro _ ⟨g₁, rfl⟩ _ ⟨g₂, rfl⟩; exact su11HeckeOp_comm U hU k g₁ g₂
  · rintro _ ⟨g, rfl⟩; exact ⟨g⁻¹, (su11HeckeOp_star U hU k g).symm⟩

end MultiplicityOne

end
end SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
