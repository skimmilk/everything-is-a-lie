/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT.GeneralDynamicalCPTMaster

/-!
# 4D Weak Local Commutativity at Real Jost Points & Distributional CPT from WLC

Defines Weak Local Commutativity (`WeakLocalCommutativity4D`) on the real Jost set and strict
distributional spacelike locality (`StrictSpacelikeSeparated`, `StrictRightStatisticsLocality`)
for any `StandardWightmanField4D ρ H`, proves that spacelike locality implies WLC, and transfers
WLC directly to global extended-tube and distributional CPT symmetry (without any locality
hypothesis):

1. **Weak Local Commutativity (`WeakLocalCommutativity4D`) & Strict Spacelike Locality:**
   Exact Jost reversal identity for `wightmanExt F b α` at every real Jost point `ξ` for all `m`,
   `b`, and `α`. Proves `RightStatisticsLocality F → StrictRightStatisticsLocality F` and
   `RightStatisticsLocality F → WeakLocalCommutativity4D F`.
2. **Distributional CPT from WLC (`wightmanExt_cpt_extendedTube_of_wlc`,
   `wightmanDiffDist_cpt_of_wlc`, `wightmanDist_cpt_of_wlc`, `evalPureStarWord_vac_cpt_of_wlc`):**
   Transfers Jost-point WLC to global extended-tube CPT symmetry, difference distributions,
   `(m + 1)`-point Wightman distributions, and mixed Borchers-word vacuum expectations.
3. **Borchers-Word Reversal & Adjoint Helpers (`wlcAdjWord`, `inner_evalPureStarWord_eq_vac_wlc`,
   `pureCptWordEval_ofFn_wlc`):**
   Shared algebraic lemmas used by both the forward (`WLC ⟹ CPT`) and converse (`CPT ⟹ WLC`)
   directions.
-/

namespace SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix InnerProductSpace

noncomputable section

/-! ### Section 1: Weak Local Commutativity & Strict Spacelike Locality -/

/-- **Weak Local Commutativity (WLC) at Real Jost Points:**
For every `m : ℕ`, every mixed field/adjoint word `b : Fin (m + 1) → Bool`, every spinor
multi-index `α : Fin (m + 1) → Fin d`, and every real Jost configuration `ξ : Fin m → Momentum`,
the extended-tube holomorphic Wightman function `wightmanExt F b α` satisfies the exact Jost
reversal identity with spin-statistics sign `(-1)^(ρ.parity * ((m + 1) * m / 2))`. -/
def WeakLocalCommutativity4D {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) : Prop :=
  ∀ {m : ℕ} (b : Fin (m + 1) → Bool) (α : Fin (m + 1) → Fin d)
    (ξ : Fin m → Momentum), IsJostPoint m ξ →
    wightmanExt F b α (ofRealConfig ξ) =
      ((-1 : ℂ) ^ (ρ.parity * ((m + 1) * m / 2))) *
        wightmanExt F (fun k => b (Fin.rev k)) (fun k => α (Fin.rev k))
          (ofRealConfig (-revRealConfig ξ))

/-- Strict distributional spacelike separation: the topological supports `tsupport f` and
`tsupport g` (closures of `{x | f x ≠ 0}` and `{y | g y ≠ 0}`) are strictly spacelike separated. -/
def StrictSpacelikeSeparated (f g : TestFn4D) : Prop :=
  ∀ x ∈ tsupport (f : Momentum → ℂ), ∀ y ∈ tsupport (g : Momentum → ℂ),
    (x - y) ∈ SpacelikeSet

lemma strictSpacelikeSeparated_symm {f g : TestFn4D} (h : StrictSpacelikeSeparated f g) :
    StrictSpacelikeSeparated g f := fun y hy x hx => by
  have hxy := h x hx y hy
  change minkNormSq (y - x) < 0
  rwa [show minkNormSq (y - x) = minkNormSq (x - y) by simp [minkNormSq_eq]; ring]

lemma spacelikeSeparated_of_strict {f g : TestFn4D} (h : StrictSpacelikeSeparated f g) :
    SpacelikeSeparated f g := fun x y hx hy =>
  h x (subset_closure hx) y (subset_closure hy)

/-- Right-statistics all-pair operator locality on strictly spacelike-separated test functions
(`tsupport f` spacelike to `tsupport g`). -/
def StrictRightStatisticsLocality {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) : Prop :=
  ∀ (b₁ b₂ : Bool) (α β : Fin d) (f g : TestFn4D), StrictSpacelikeSeparated f g → ∀ ψ : F.domain,
    pureFieldOrAdj F.toPureWightmanField4D b₁ α f (pureFieldOrAdj F.toPureWightmanField4D b₂ β g ψ) =
      ((-1 : ℂ) ^ ρ.parity) •
        pureFieldOrAdj F.toPureWightmanField4D b₂ β g (pureFieldOrAdj F.toPureWightmanField4D b₁ α f ψ)

/-- Standard `RightStatisticsLocality` immediately implies `StrictRightStatisticsLocality`. -/
theorem strictRightStatisticsLocality_of_rightStatisticsLocality {d : ℕ} {ρ : SpinorRep d}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : StandardWightmanField4D ρ H} (hloc : RightStatisticsLocality F) :
    StrictRightStatisticsLocality F := fun b₁ b₂ α β f g hsep ψ => by
  by_cases hev : Even ρ.parity
  · rw [hev.neg_one_pow, one_smul]
    exact sub_eq_zero.mp (hloc.1 hev b₁ b₂ α β f g (spacelikeSeparated_of_strict hsep) ψ)
  · have hodd : Odd ρ.parity := Nat.not_even_iff_odd.mp hev
    rw [hodd.neg_one_pow, neg_one_smul]
    exact eq_neg_of_add_eq_zero_left (hloc.2 hodd b₁ b₂ α β f g (spacelikeSeparated_of_strict hsep) ψ)

/-- Full spacelike locality (`RightStatisticsLocality F`) implies `WeakLocalCommutativity4D F`. -/
theorem weakLocalCommutativity_of_locality {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hρ : IsHolomorphicSpinorRep ρ)
    (hloc : RightStatisticsLocality F) :
    WeakLocalCommutativity4D F :=
  fun b α ξ hξ => wightmanExt_jost_wlc F hρ hloc b α ξ hξ

/-! ### Section 2: Distributional CPT Symmetry Directly from `WeakLocalCommutativity4D` -/

section WLCBase
variable {d : ℕ} {ρ : SpinorRep d} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Global extended-tube CPT symmetry derived directly from `WeakLocalCommutativity4D F`
(without any locality hypothesis). -/
theorem wightmanExt_cpt_extendedTube_of_wlc (F : StandardWightmanField4D ρ H)
    (hρ : IsHolomorphicSpinorRep ρ) (hwlc : WeakLocalCommutativity4D F)
    {m : ℕ} (b : Fin (m + 1) → Bool) (α : Fin (m + 1) → Fin d)
    {z : Fin m → (Fin 4 → ℂ)} (hz : z ∈ Spacetime.WightmanTube.ExtendedTube m) :
    wightmanExt F b α z =
      ((-1 : ℂ) ^ (ρ.parity * ((m + 1) * m / 2))) *
        ∑ β : Fin (m + 1) → Fin d,
          (∏ k : Fin (m + 1), slotHoloRep ρ (b (Fin.rev k)) (-1, 1) (α (Fin.rev k)) (β k)) *
            wightmanExt F (fun k => b (Fin.rev k)) β (revConfig z) := by
  let b_rev : Fin (m + 1) → Bool := fun k => b (Fin.rev k)
  let σ : ℂ := (-1 : ℂ) ^ (ρ.parity * ((m + 1) * m / 2))
  obtain ⟨hdh1, _, _, _⟩ := wightmanExt_bhw_package F hρ b
  obtain ⟨hdh2, _, _, hpt2⟩ := wightmanExt_bhw_package F hρ b_rev
  have hdiff_rhs : DifferentiableOn ℂ (fun w : Fin m → (Fin 4 → ℂ) =>
      σ * ∑ β : Fin (m + 1) → Fin d,
        (∏ k : Fin (m + 1), slotHoloRep ρ (b_rev k) (-1, 1) (α (Fin.rev k)) (β k)) *
          wightmanExt F b_rev β (revConfig w)) (Spacetime.WightmanTube.ExtendedTube m) :=
    (DifferentiableOn.fun_sum fun β _ =>
      ((hdh2 β).comp (differentiable_revConfig m).differentiableOn fun _ hw =>
        revConfig_mem_extendedTube hw).const_mul _).const_mul σ
  refine extendedTube_eqOn_of_jost (hdh1 α) hdiff_rhs (fun ξ hξ => ?_) z hz
  rw [hwlc b α ξ hξ, ofRealConfig_neg,
    hpt2 (ofRealConfig (revRealConfig ξ)) (revRealConfig_mem_extendedTube hξ) (fun k => α (Fin.rev k))]
  rfl

/-- Global difference-distribution CPT symmetry derived directly from `WeakLocalCommutativity4D F`. -/
theorem wightmanDiffDist_cpt_of_wlc (F : StandardWightmanField4D ρ H)
    (hρ : IsHolomorphicSpinorRep ρ) (hwlc : WeakLocalCommutativity4D F)
    {m : ℕ} (b : Fin (m + 1) → Bool) (α : Fin (m + 1) → Fin d) (φ : SchwartzConfig m) :
    wightmanDiffDist F b α φ =
      cptPhaseScalar ρ ^ (m + 1) *
        ∑ β : Fin (m + 1) → Fin d,
          (∏ k : Fin (m + 1), slotHoloRep ρ (b (Fin.rev k)) (-1, 1) (α (Fin.rev k)) (β k)) *
            wightmanDiffDist F (fun k => b (Fin.rev k)) β (revSchwartz m φ) := by
  by_cases hcase : Even ρ.parity ∨ Even (m + 1)
  · rw [cptPhaseScalar_pow_eq_jostSign_of_even_or_even ρ hcase, Nat.add_sub_cancel]
    let b_rev : Fin (m + 1) → Bool := fun k => b (Fin.rev k)
    let σ : ℂ := (-1 : ℂ) ^ (ρ.parity * ((m + 1) * m / 2))
    obtain ⟨hdh1, hft1, _, _⟩ := wightmanExt_bhw_package F hρ b
    obtain ⟨hdh2, hft2, _, _⟩ := wightmanExt_bhw_package F hρ b_rev
    have hsch1 : Tendsto (fun ε : ℝ => ∫ x : Fin m → Momentum,
        φ x * wightmanExt F b α (ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig (timeUnitConfig m)))
        (𝓝[>] (0 : ℝ)) (𝓝 (wightmanDiffDist F b α φ)) :=
      (tendsto_tubeLaplace_schwartz_e0 (wightmanDiffDist_fourierSupport F b α) φ).congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) =>
          integral_congr_ae (ae_of_all _ fun x => by
            dsimp only
            rw [hft1 α _ (ofReal_add_imag_mem_forwardTube x (timeUnitConfig_mem_forwardCone m) hε)]))
    have hsch2 (β : Fin (m + 1) → Fin d) : Tendsto (fun ε : ℝ => ∫ x : Fin m → Momentum,
        revSchwartz m φ x * wightmanExt F b_rev β (ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig (timeUnitConfig m)))
        (𝓝[>] (0 : ℝ)) (𝓝 (wightmanDiffDist F b_rev β (revSchwartz m φ))) :=
      (tendsto_tubeLaplace_schwartz_e0 (wightmanDiffDist_fourierSupport F b_rev β) (revSchwartz m φ)).congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) =>
          integral_congr_ae (ae_of_all _ fun x => by
            dsimp only
            rw [hft2 β _ (ofReal_add_imag_mem_forwardTube x (timeUnitConfig_mem_forwardCone m) hε)]))
    have hhemb : MeasurableEmbedding (revRealConfig (m := m)) :=
      (revRealConfigCLE m).toHomeomorph.toMeasurableEquiv.measurableEmbedding
    refine tendsto_nhds_unique hsch1
      (((tendsto_finsetSum Finset.univ fun β _ => (hsch2 β).const_mul _).const_mul σ).congr'
        (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) => ?_))
    have hint_b (β : Fin (m + 1) → Fin d) :
        Integrable (fun x : Fin m → Momentum =>
          revSchwartz m φ x * wightmanExt F b_rev β (ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig (timeUnitConfig m))) volume := by
      obtain ⟨C, P, Q, hC, hbd⟩ := tubeLaplace_poly_growth (wightmanDiffDist_fourierSupport F b_rev β)
      let K_ε : ℝ := C * (1 + (min 1 ε)⁻¹) ^ Q * (2 : ℝ) ^ P * (1 + ε) ^ P
      have hcont : Continuous fun x : Fin m → Momentum =>
          wightmanExt F b_rev β (ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig (timeUnitConfig m)) :=
        (hdh2 β).continuousOn.comp_continuous ((continuous_ofRealConfig m).add continuous_const) fun x =>
          Spacetime.WightmanTube.forwardTube_subset_extendedTube m
            (ofReal_add_imag_mem_forwardTube x (timeUnitConfig_mem_forwardCone m) hε)
      have hdom : Integrable (fun x : Fin m → Momentum =>
          K_ε * (‖revSchwartz m φ x‖ + ‖x‖ ^ P * ‖revSchwartz m φ x‖)) volume :=
        ((schwartz_config_integrable (revSchwartz m φ)).norm.add
          (schwartz_config_integrable_pow_mul (revSchwartz m φ) P)).const_mul K_ε
      refine hdom.mono' ((revSchwartz m φ).continuous.aestronglyMeasurable.mul hcont.aestronglyMeasurable)
        (ae_of_all _ fun x => ?_)
      rw [norm_mul]
      set z_x := ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig (timeUnitConfig m)
      have hz_x := ofReal_add_imag_mem_forwardTube x (timeUnitConfig_mem_forwardCone m) hε
      have hnorm_z : ‖z_x‖ ≤ ‖x‖ + ε := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun k =>
            (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun μ => by
              simpa [ofRealConfig, ofRealVec] using (norm_le_pi_norm (x k) μ).trans (norm_le_pi_norm x k)
        · exact (pi_norm_le_iff_of_nonneg hε.le).mpr fun k =>
            (pi_norm_le_iff_of_nonneg hε.le).mpr fun μ => by
              fin_cases μ <;> simp [ofRealConfig, ofRealVec, timeUnitConfig, abs_of_pos hε, hε.le]
      have hmarg_le : min 1 ε ≤ configConeMargin z_x := by
        unfold configConeMargin; by_cases hm : m = 0
        · simp [hm]
        · simp only [dif_neg hm]
          refine Finset.le_inf' _ _ fun k _ => ?_
          have him : imVec (z_x k) = ![ε, 0, 0, 0] := by
            ext μ; fin_cases μ <;> simp [z_x, imVec, ofRealConfig, ofRealVec, timeUnitConfig]
          rw [him]; simp [coneMargin]
      have hmarg : (configConeMargin z_x)⁻¹ ≤ (min 1 ε)⁻¹ := inv_anti₀ (lt_min zero_lt_one hε) hmarg_le
      have h1 : (1 + ‖z_x‖) ^ P ≤ (1 + ε) ^ P * (2 : ℝ) ^ P * (1 + ‖x‖ ^ P) := by
        have hle : 1 + ‖z_x‖ ≤ (1 + ε) * (1 + ‖x‖) := by nlinarith [norm_nonneg x]
        calc (1 + ‖z_x‖) ^ P ≤ ((1 + ε) * (1 + ‖x‖)) ^ P := pow_le_pow_left₀ (by positivity) hle P
          _ = (1 + ε) ^ P * (1 + ‖x‖) ^ P := mul_pow _ _ P
          _ ≤ (1 + ε) ^ P * ((2 : ℝ) ^ P * (1 + ‖x‖ ^ P)) :=
              mul_le_mul_of_nonneg_left (one_add_pow_le_two_pow ‖x‖ (norm_nonneg x) P) (by positivity)
          _ = _ := by ring
      have hW_bd : ‖wightmanExt F b_rev β z_x‖ ≤ K_ε * (1 + ‖x‖ ^ P) := by
        rw [hft2 β z_x hz_x]
        have hmarg_nn : 0 ≤ 1 + (configConeMargin z_x)⁻¹ := by linarith [inv_pos.mpr (configConeMargin_pos hz_x)]
        calc ‖tubeLaplace m (wightmanDiffDist F b_rev β) z_x‖
            ≤ C * (1 + ‖z_x‖) ^ P * (1 + (configConeMargin z_x)⁻¹) ^ Q := hbd z_x hz_x
          _ ≤ C * ((1 + ε) ^ P * (2 : ℝ) ^ P * (1 + ‖x‖ ^ P)) * (1 + (min 1 ε)⁻¹) ^ Q :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1 hC) (pow_le_pow_left₀ hmarg_nn (by linarith) Q)
                (pow_nonneg hmarg_nn Q) (mul_nonneg hC (by positivity))
          _ = K_ε * (1 + ‖x‖ ^ P) := by dsimp only [K_ε]; ring
      calc ‖revSchwartz m φ x‖ * ‖wightmanExt F b_rev β z_x‖
          ≤ ‖revSchwartz m φ x‖ * (K_ε * (1 + ‖x‖ ^ P)) := mul_le_mul_of_nonneg_left hW_bd (norm_nonneg _)
        _ = K_ε * (‖revSchwartz m φ x‖ + ‖x‖ ^ P * ‖revSchwartz m φ x‖) := by ring
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun β _ => (hint_b β).const_mul _, ← integral_const_mul,
      ← (measurePreserving_revRealConfig m).integral_comp hhemb]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [revSchwartz_apply]
    have hrev_x : revRealConfig (revRealConfig x) = x := by funext k; simp [revRealConfig]
    have hz_mem := Spacetime.WightmanTube.forwardTube_subset_extendedTube m
      (ofReal_add_imag_mem_forwardTube x (timeUnitConfig_mem_forwardCone m) hε)
    have hz_rev : revConfig (ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig (timeUnitConfig m)) =
        ofRealConfig (revRealConfig x) + ((ε : ℂ) * I) • ofRealConfig (timeUnitConfig m) := by
      funext k; simp [revConfig, ofRealConfig, revRealConfig, timeUnitConfig]
    rw [hrev_x, wightmanExt_cpt_extendedTube_of_wlc F hρ hwlc b α hz_mem, hz_rev, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => by ring
  · rw [not_or, Nat.not_even_iff_odd, Nat.not_even_iff_odd] at hcase
    rw [wightmanDiffDist_eq_zero_of_odd_parity_odd_len F hcase.1 hcase.2 b α φ]
    simp_rw [wightmanDiffDist_eq_zero_of_odd_parity_odd_len F hcase.1 hcase.2 _ _ (revSchwartz m φ)]
    simp

/-- Global `(m + 1)`-point distributional CPT symmetry derived directly from `WeakLocalCommutativity4D F`. -/
theorem wightmanDist_cpt_of_wlc (F : StandardWightmanField4D ρ H)
    (hρ : IsHolomorphicSpinorRep ρ) (hwlc : WeakLocalCommutativity4D F)
    {m : ℕ} (b : Fin (m + 1) → Bool) (α : Fin (m + 1) → Fin d) (Φ : SchwartzConfig (m + 1)) :
    wightmanDist F b α Φ =
      cptPhaseScalar ρ ^ (m + 1) *
        ∑ β : Fin (m + 1) → Fin d,
          (∏ k : Fin (m + 1), slotHoloRep ρ (b (Fin.rev k)) (-1, 1) (α (Fin.rev k)) (β k)) *
            wightmanDist F (fun k => b (Fin.rev k)) β (cptRevSchwartz (m + 1) Φ) := by
  simp_rw [wightmanDiffDist_marginal, diffMarginal_cptRevSchwartz]
  exact wightmanDiffDist_cpt_of_wlc F hρ hwlc b α (diffMarginal m Φ)

/-- Global vacuum-expectation CPT symmetry on mixed Borchers words derived directly from
`WeakLocalCommutativity4D F`. -/
theorem evalPureStarWord_vac_cpt_of_wlc (F : StandardWightmanField4D ρ H)
    (hρ : IsHolomorphicSpinorRep ρ) (hwlc : WeakLocalCommutativity4D F)
    {m : ℕ} (b : Fin (m + 1) → Bool) (α : Fin (m + 1) → Fin d) (f : Fin (m + 1) → TestFn4D) :
    ⟪F.Ω, (evalPureStarWord F.toPureWightmanField4D (List.ofFn fun k => (b k, α k, f k)) : H)⟫_ℂ =
      cptPhaseScalar ρ ^ (m + 1) *
        ∑ β : Fin (m + 1) → Fin d,
          (∏ k : Fin (m + 1), slotHoloRep ρ (b (Fin.rev k)) (-1, 1) (α (Fin.rev k)) (β k)) *
            ⟪F.Ω, (evalPureStarWord F.toPureWightmanField4D
              (List.ofFn fun k => (b (Fin.rev k), β k,
                SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ)
                  (f (Fin.rev k)))) : H)⟫_ℂ := by
  have h := wightmanDist_cpt_of_wlc F hρ hwlc b α (prodSchwartz f)
  have hprod : cptRevSchwartz (m + 1) (prodSchwartz f) =
      prodSchwartz (fun k => SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.neg ℝ) (f (Fin.rev k))) := by
    ext x; rw [cptRevSchwartz_apply]
    change (∏ k : Fin (m + 1), f k (-x (Fin.rev k))) = ∏ k : Fin (m + 1), f (Fin.rev k) (-x k)
    simpa [Fin.rev_rev] using
      (Equiv.prod_comp Fin.revPerm fun k : Fin (m + 1) => f k (-x (Fin.rev k))).symm
  rw [hprod, wightmanDist_prodSchwartz] at h
  simpa only [wightmanDist_prodSchwartz] using h

/-! ### Section 3: Shared Borchers-Word Adjoint & CPT Expansion Helpers -/

private lemma conjTestFn_invol_base (f : TestFn4D) : conjTestFn (conjTestFn f) = f := by
  ext x; simp [conjTestFn_apply]

def wlcAdjWord (w : BorchersWord d) : BorchersWord d :=
  w.reverse.map fun p => (!p.1, p.2.1, conjTestFn p.2.2)

lemma inner_evalPureStarWord_eq_vac_wlc (F : PureWightmanField4D ρ H)
    (w₂ w₁ : BorchersWord d) :
    ⟪(evalPureStarWord F w₂ : H), (evalPureStarWord F w₁ : H)⟫_ℂ =
      ⟪F.Ω, (evalPureStarWord F (wlcAdjWord w₂ ++ w₁) : H)⟫_ℂ := by
  induction w₂ generalizing w₁ with
  | nil => simp [wlcAdjWord, evalPureStarWord]
  | cons p w₂' ih =>
    rcases p with ⟨b, α, f⟩
    simp only [evalPureStarWord, wlcAdjWord, List.reverse_cons, List.map_append,
      List.map_singleton, List.append_assoc, List.singleton_append]
    have hadj (ψ χ : F.domain) :
        ⟪(pureFieldOrAdj F b α f ψ : H), (χ : H)⟫_ℂ =
          ⟪(ψ : H), (pureFieldOrAdj F (!b) α (conjTestFn f) χ : H)⟫_ℂ := by
      cases b
      · exact F.field_adj_inner α f ψ χ
      · rw [← inner_conj_symm, ← inner_conj_symm (x := (ψ : H))]; congr 1
        have h := F.field_adj_inner α (conjTestFn f) χ ψ; rw [conjTestFn_invol_base] at h; exact h.symm
    rw [hadj]; exact ih ((!b, α, conjTestFn f) :: w₁)

lemma pureCptWordEval_ofFn_wlc (F : PureWightmanField4D ρ H) :
    ∀ {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d) (f : Fin n → TestFn4D),
      (pureCptWordEval F (List.ofFn fun i => (b i, α i, f i)) : H) =
        ∑ β : Fin n → Fin d,
          (∏ i : Fin n, cptSpinorMatrix ρ (b i) (α i) (β i)) •
            (evalPureStarWord F (List.ofFn fun i => (!(b i), β i, cptTestFn (f i))) : H)
  | 0, _, _, _ => by
      simp only [List.ofFn_zero, pureCptWordEval, evalPureStarWord, Finset.univ_unique,
        Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty, one_smul]
  | n + 1, b, α, f => by
      conv_lhs => simp only [List.ofFn_succ, pureCptWordEval, Submodule.coe_sum, Submodule.coe_smul_of_tower]
      have htail : pureCptWordEval F (List.ofFn fun i : Fin n => (b i.succ, α i.succ, f i.succ)) =
          ∑ β' : Fin n → Fin d,
            (∏ i : Fin n, cptSpinorMatrix ρ (b i.succ) (α i.succ) (β' i)) •
              evalPureStarWord F (List.ofFn fun i : Fin n => (!(b i.succ), β' i, cptTestFn (f i.succ))) := by
        apply Subtype.ext
        rw [pureCptWordEval_ofFn_wlc F (fun i => b i.succ) (fun i => α i.succ) (fun i => f i.succ)]
        simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower]
      simp_rw [htail, map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul_of_tower,
        Finset.smul_sum, smul_smul]
      let e : (Fin d × (Fin n → Fin d)) ≃ (Fin (n + 1) → Fin d) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun β => (β 0, fun j => β j.succ)
          left_inv := fun p => Prod.ext (by simp) (funext fun j => by simp)
          right_inv := fun β => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
      rw [← Fintype.sum_prod_type']
      refine (Finset.sum_congr rfl fun p _ => ?_).trans
        (Equiv.sum_comp e fun β : Fin (n + 1) → Fin d =>
          (∏ i : Fin (n + 1), cptSpinorMatrix ρ (b i) (α i) (β i)) •
            (evalPureStarWord F (List.ofFn fun i => (!(b i), β i, cptTestFn (f i))) : H))
      rw [Fin.prod_univ_succ]; simp [e, List.ofFn_succ, evalPureStarWord]

end WLCBase
end
end SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D
