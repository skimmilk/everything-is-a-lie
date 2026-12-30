/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDWightmanNPointBounds

/-!
# Multi-Point 2D Forward-Tube Analytic Continuation (`dirHDBoundedNPointTube`, `dirHDNPointLaplaceTube`)

Constructs full `(n - 1)`-variable 2D forward-tube analytic continuations on `ForwardTube2D m`
and `ClosedForwardTube2D m`:

1. **Unconditional `n`-Point Bounded-Observable Tube (`dirHDBoundedNPointTube`):**
   for all `k : ℕ` (`n = k + 1`) and bounded operators `A : Fin (k + 1) → (DirHDOSHilbertC →L[ℂ] DirHDOSHilbertC)`,
   proves uniform boundedness (`≤ ∏ i, ‖A i‖`), joint continuity on `ClosedForwardTube2D k` up to the
   Minkowski `n`-point boundary `⟪Ω, A_0 W(t_0, a_0) ⋯ W(t_{k-1}, a_{k-1}) A_k Ω⟫_ℂ`, and Fréchet
   holomorphy in every 2D separation variable `ζ_j ∈ euclidTube2D`.
2. **Jointly Fréchet-Holomorphic `n`-Point Laplace–Fourier Tube (`DirHDNPointSpectralData`,
   `dirHDNPointLaplaceTube`):**
   for any finite cone-supported spectral measure data `D : DirHDNPointSpectralData m`, proves full
   joint Fréchet `DifferentiableOn ℂ` on `ForwardTube2D m` and joint continuity on
   `ClosedForwardTube2D m`, discharged unconditionally for all interacting `n = 2` (`m > 0, lam ≥ 0`)
   Schwinger functions via `dirHDTwoPointSpectralData`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology Classical
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

section MultiPointTubes

variable {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)

/-! ### 1. Unconditional Full `n`-Point Bounded-Observable Forward-Tube Continuation -/

/-- Recursive `k`-step forward-tube operator chain `A_0 T(ζ_0) A_1 ⋯ T(ζ_{k-1}) A_k` on
`DirHDOSHilbertC`. -/
def dirHDBoundedChain : ∀ (k : ℕ),
    (Fin (k + 1) → (DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam) →L[ℂ]
      DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam))) →
    (ζ : Fin k → ℂ × ℂ) → (ζ ∈ ClosedForwardTube2D k) →
    (DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam) →L[ℂ]
      DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam))
  | 0, A, _, _ => A 0
  | k + 1, A, ζ, hζ =>
    (A 0).comp ((dirHDConeClosedC (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam) (ζ 0) (hζ 0)).comp
      (dirHDBoundedChain k (fun i => A i.succ) (fun i => ζ i.succ) (fun i => hζ i.succ)))

/-- Unconditional `(k + 1)`-point bounded-observable Wightman tube functional
`ζ ↦ ⟪Ω, A_0 T(ζ_0) A_1 ⋯ T(ζ_{k-1}) A_k Ω⟫_ℂ` on `ClosedForwardTube2D k`. -/
def dirHDBoundedNPointTube (k : ℕ)
    (A : Fin (k + 1) → (DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam) →L[ℂ]
      DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam)))
    (ζ : Fin k → ℂ × ℂ) : ℂ :=
  if hζ : ζ ∈ ClosedForwardTube2D k then
    ⟪dirHDOSVacuumC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam),
      dirHDBoundedChain hm hlam k A ζ hζ
        (dirHDOSVacuumC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam))⟫_ℂ
  else 0

theorem dirHDBoundedChain_norm_le (k : ℕ)
    (A : Fin (k + 1) → (DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam) →L[ℂ]
      DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam)))
    {ζ : Fin k → ℂ × ℂ} (hζ : ζ ∈ ClosedForwardTube2D k) :
    ‖dirHDBoundedChain hm hlam k A ζ hζ‖ ≤ ∏ i : Fin (k + 1), ‖A i‖ := by
  induction k with
  | zero => simp [dirHDBoundedChain]
  | succ k ih =>
    rw [dirHDBoundedChain, Fin.prod_univ_succ]
    calc ‖(A 0).comp ((dirHDConeClosedC _ (ζ 0) (hζ 0)).comp (dirHDBoundedChain hm hlam k _ _ _))‖
        ≤ ‖A 0‖ * ‖(dirHDConeClosedC _ (ζ 0) (hζ 0)).comp (dirHDBoundedChain hm hlam k _ _ _)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖A 0‖ * (‖dirHDConeClosedC _ (ζ 0) (hζ 0)‖ * ‖dirHDBoundedChain hm hlam k _ _ _‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ ‖A 0‖ * (1 * ∏ i : Fin (k + 1), ‖A i.succ‖) := by
          gcongr
          · exact dirHDConeClosedC_norm_le _ (hζ 0)
          · exact ih (fun i => A i.succ) (fun i => hζ i.succ)
      _ = ‖A 0‖ * ∏ i : Fin (k + 1), ‖A i.succ‖ := by rw [one_mul]

theorem dirHDBoundedNPointTube_norm_le (k : ℕ)
    (A : Fin (k + 1) → (DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam) →L[ℂ]
      DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam)))
    {ζ : Fin k → ℂ × ℂ} (hζ : ζ ∈ ClosedForwardTube2D k) :
    ‖dirHDBoundedNPointTube hm hlam k A ζ‖ ≤ ∏ i : Fin (k + 1), ‖A i‖ := by
  unfold dirHDBoundedNPointTube; rw [dif_pos hζ]
  set Ω := dirHDOSVacuumC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam)
  have hΩ : ‖Ω‖ = 1 := dirHDOSVacuumC_norm _
  calc _ ≤ ‖Ω‖ * ‖dirHDBoundedChain hm hlam k A ζ hζ Ω‖ := norm_inner_le_norm _ _
    _ ≤ ‖Ω‖ * (‖dirHDBoundedChain hm hlam k A ζ hζ‖ * ‖Ω‖) :=
        mul_le_mul_of_nonneg_left ((dirHDBoundedChain hm hlam k A ζ hζ).le_opNorm Ω) (norm_nonneg _)
    _ = ‖dirHDBoundedChain hm hlam k A ζ hζ‖ := by rw [hΩ]; ring
    _ ≤ ∏ i : Fin (k + 1), ‖A i‖ := dirHDBoundedChain_norm_le hm hlam k A hζ

theorem dirHDBoundedChain_strongContinuous (k : ℕ)
    (A : Fin (k + 1) → (DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam) →L[ℂ]
      DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam)))
    (u : DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam)) :
    Continuous (fun ζ : {ζ : Fin k → ℂ × ℂ // ζ ∈ ClosedForwardTube2D k} =>
      dirHDBoundedChain hm hlam k A ζ.1 ζ.2 u) := by
  induction k with
  | zero => exact continuous_const (y := A 0 u)
  | succ k ih =>
    have htail : Continuous (fun ζ : {ζ : Fin (k + 1) → ℂ × ℂ // ζ ∈ ClosedForwardTube2D (k + 1)} =>
        dirHDBoundedChain hm hlam k (fun i => A i.succ) (fun i => ζ.1 i.succ) (fun i => ζ.2 i.succ) u) := by
      let proj : {ζ : Fin (k + 1) → ℂ × ℂ // ζ ∈ ClosedForwardTube2D (k + 1)} →
          {ζ : Fin k → ℂ × ℂ // ζ ∈ ClosedForwardTube2D k} :=
        fun ζ => ⟨fun i => ζ.1 i.succ, fun i => ζ.2 i.succ⟩
      have hproj : Continuous proj :=
        Continuous.subtype_mk (continuous_pi fun i : Fin k => (continuous_apply i.succ).comp
          (continuous_subtype_val (p := fun ζ : Fin (k + 1) → ℂ × ℂ => ζ ∈ ClosedForwardTube2D (k + 1)))) _
      exact (ih (fun i : Fin (k + 1) => A i.succ)).comp hproj
    have hmid : Continuous (fun ζ : {ζ : Fin (k + 1) → ℂ × ℂ // ζ ∈ ClosedForwardTube2D (k + 1)} =>
        dirHDConeClosedC (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam) (ζ.1 0) (ζ.2 0)
          (dirHDBoundedChain hm hlam k (fun i => A i.succ) (fun i => ζ.1 i.succ) (fun i => ζ.2 i.succ) u)) := by
      rw [continuous_iff_continuousAt]; intro ζ₀
      rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
      set v₀ := dirHDBoundedChain hm hlam k (fun i => A i.succ) (fun i => ζ₀.1 i.succ) (fun i => ζ₀.2 i.succ) u
      have hbound (ζ : {ζ : Fin (k + 1) → ℂ × ℂ // ζ ∈ ClosedForwardTube2D (k + 1)}) :
          ‖dirHDConeClosedC _ (ζ.1 0) (ζ.2 0) (dirHDBoundedChain hm hlam k (fun i => A i.succ) (fun i => ζ.1 i.succ) (fun i => ζ.2 i.succ) u) -
            dirHDConeClosedC _ (ζ₀.1 0) (ζ₀.2 0) v₀‖ ≤
          ‖dirHDBoundedChain hm hlam k (fun i => A i.succ) (fun i => ζ.1 i.succ) (fun i => ζ.2 i.succ) u - v₀‖ +
          ‖dirHDConeClosedC _ (ζ.1 0) (ζ.2 0) v₀ - dirHDConeClosedC _ (ζ₀.1 0) (ζ₀.2 0) v₀‖ := by
        have hsplit : dirHDConeClosedC _ (ζ.1 0) (ζ.2 0) (dirHDBoundedChain hm hlam k (fun i => A i.succ) (fun i => ζ.1 i.succ) (fun i => ζ.2 i.succ) u) -
            dirHDConeClosedC _ (ζ₀.1 0) (ζ₀.2 0) v₀ =
            dirHDConeClosedC _ (ζ.1 0) (ζ.2 0) (dirHDBoundedChain hm hlam k (fun i => A i.succ) (fun i => ζ.1 i.succ) (fun i => ζ.2 i.succ) u - v₀) +
            (dirHDConeClosedC _ (ζ.1 0) (ζ.2 0) v₀ - dirHDConeClosedC _ (ζ₀.1 0) (ζ₀.2 0) v₀) := by rw [map_sub]; abel
        rw [hsplit]
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact ((dirHDConeClosedC _ (ζ.1 0) (ζ.2 0)).le_opNorm _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (dirHDConeClosedC_norm_le _ (ζ.2 0)))
      have ht1 : Tendsto (fun ζ : {ζ : Fin (k + 1) → ℂ × ℂ // ζ ∈ ClosedForwardTube2D (k + 1)} =>
          ‖dirHDBoundedChain hm hlam k (fun i => A i.succ) (fun i => ζ.1 i.succ) (fun i => ζ.2 i.succ) u - v₀‖)
          (𝓝 ζ₀) (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp (htail.tendsto ζ₀)
      have h0cont : Continuous (fun ζ : {ζ : Fin (k + 1) → ℂ × ℂ // ζ ∈ ClosedForwardTube2D (k + 1)} =>
          (⟨ζ.1 0, ζ.2 0⟩ : {w : ℂ × ℂ // w ∈ closedEuclidTube2D})) :=
        Continuous.subtype_mk ((continuous_apply 0).comp continuous_subtype_val) _
      have ht2 : Tendsto (fun ζ : {ζ : Fin (k + 1) → ℂ × ℂ // ζ ∈ ClosedForwardTube2D (k + 1)} =>
          ‖dirHDConeClosedC _ (ζ.1 0) (ζ.2 0) v₀ - dirHDConeClosedC _ (ζ₀.1 0) (ζ₀.2 0) v₀‖)
          (𝓝 ζ₀) (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp (((dirHDConeClosedC_strongContinuous _ v₀).comp h0cont).tendsto ζ₀)
      exact squeeze_zero (fun _ => norm_nonneg _) hbound (by simpa using ht1.add ht2)
    exact (A 0).continuous.comp hmid

theorem dirHDBoundedNPointTube_continuousOn (k : ℕ)
    (A : Fin (k + 1) → (DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam) →L[ℂ]
      DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam))) :
    ContinuousOn (dirHDBoundedNPointTube hm hlam k A) (ClosedForwardTube2D k) := by
  rw [continuousOn_iff_continuous_domRestrict]
  set Ω := dirHDOSVacuumC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam)
  have hc := (innerSL ℂ Ω).continuous.comp (dirHDBoundedChain_strongContinuous hm hlam k A Ω)
  exact hc.congr fun ζ => by
    change ⟪Ω, dirHDBoundedChain hm hlam k A ζ.1 ζ.2 Ω⟫_ℂ = dirHDBoundedNPointTube hm hlam k A ζ.1
    unfold dirHDBoundedNPointTube; rw [dif_pos ζ.2]

/-- Separate Fréchet holomorphy of `dirHDBoundedNPointTube` in every 2D separation variable
`ζ_j ∈ euclidTube2D`. -/
theorem dirHDBoundedNPointTube_separately_differentiableOn (k : ℕ)
    (A : Fin (k + 1) → (DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam) →L[ℂ]
      DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam)))
    {ζ : Fin k → ℂ × ℂ} (hζ : ζ ∈ ClosedForwardTube2D k) (j : Fin k) :
    DifferentiableOn ℂ (fun w : ℂ × ℂ => dirHDBoundedNPointTube hm hlam k A (Function.update ζ j w)) euclidTube2D := by
  let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
  have hchain : ∀ (n : ℕ) (B : Fin (n + 1) → (DirHDOSHilbertC m hm lam hlam hMB →L[ℂ] DirHDOSHilbertC m hm lam hlam hMB))
      (η : Fin n → ℂ × ℂ) (hη : η ∈ ClosedForwardTube2D n) (idx : Fin n)
      (u v : DirHDOSHilbertC m hm lam hlam hMB),
      ∃ uL vR : DirHDOSHilbertC m hm lam hlam hMB,
        ∀ w (hw : w ∈ closedEuclidTube2D),
          ⟪u, dirHDBoundedChain hm hlam n B (Function.update η idx w)
            (fun i => by by_cases h : i = idx; subst h; simpa using hw; simpa [h] using hη i) v⟫_ℂ =
          dirHDConeForm hMB w uL vR := by
    intro n
    induction n with
    | zero => intro _ _ _ idx; exact idx.elim0
    | succ n ih =>
      intro B η hη idx u v
      refine Fin.cases ?_ ?_ idx
      · refine ⟨(B 0).adjoint u, dirHDBoundedChain hm hlam n (fun i => B i.succ)
            (fun i => η i.succ) (fun i => hη i.succ) v, fun w hw => ?_⟩
        dsimp only [dirHDBoundedChain]
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          ← ContinuousLinearMap.adjoint_inner_left]
        have hupd : (fun i : Fin n => Function.update η 0 w i.succ) = fun i => η i.succ := funext fun i => by
          simp [Fin.succ_ne_zero]
        have hchain_eq : dirHDBoundedChain hm hlam n (fun i => B i.succ) (fun i => Function.update η 0 w i.succ)
            (fun i => by simpa [Fin.succ_ne_zero] using hη i.succ) v =
            dirHDBoundedChain hm hlam n (fun i => B i.succ) (fun i => η i.succ) (fun i => hη i.succ) v := by
          congr 1
        rw [hchain_eq, dirHDConeClosedC_inner, Function.update_self]
      · intro idx'
        set u' := (dirHDConeClosedC hMB (η 0) (hη 0)).adjoint ((B 0).adjoint u)
        obtain ⟨uL, vR, hrec⟩ := ih (fun i => B i.succ) (fun i => η i.succ) (fun i => hη i.succ) idx' u' v
        refine ⟨uL, vR, fun w hw => ?_⟩
        dsimp only [dirHDBoundedChain]
        rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
          ← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.adjoint_inner_left]
        have h0 : Function.update η idx'.succ w 0 = η 0 := Function.update_of_ne (Fin.succ_ne_zero idx').symm _ _
        have hupd : (fun i : Fin n => Function.update η idx'.succ w i.succ) =
            Function.update (fun i => η i.succ) idx' w := funext fun i => by
          by_cases h : i = idx'
          · subst h; simp
          · simp [h, (Fin.succ_injective n).ne h]
        have heq1 : (dirHDConeClosedC hMB (Function.update η idx'.succ w 0) (by rw [h0]; exact hη 0)).adjoint ((B 0).adjoint u) = u' := by
          dsimp only [u']; congr 2
        have heq2 : dirHDBoundedChain hm hlam n (fun i => B i.succ)
            (fun i => Function.update η idx'.succ w i.succ)
            (fun i => by dsimp only; by_cases h : i.succ = idx'.succ; rw [h]; simpa using hw; simpa [h] using hη i.succ) v =
            dirHDBoundedChain hm hlam n (fun i => B i.succ)
              (Function.update (fun i => η i.succ) idx' w)
              (fun i => by by_cases h : i = idx'; subst h; simpa using hw; simpa [h] using hη i.succ) v := by
          congr 1; simp_rw [hupd]
        rw [heq1, heq2]; exact hrec w hw
  obtain ⟨uL, vR, hform⟩ := hchain k A ζ hζ j
    (dirHDOSVacuumC m hm lam hlam hMB) (dirHDOSVacuumC m hm lam hlam hMB)
  refine (dirHDConeForm_differentiableOn hMB uL vR).congr fun w hw => ?_
  have hw' : Function.update ζ j w ∈ ClosedForwardTube2D k := fun i => by
    by_cases h : i = j
    · subst h; simpa using euclidTube2D_subset_closed hw
    · simpa [h] using hζ i
  unfold dirHDBoundedNPointTube; rw [dif_pos hw']
  exact hform w (euclidTube2D_subset_closed hw)

/-! ### 2. Jointly Fréchet-Holomorphic `n`-Point Laplace–Fourier Tube & Unconditional `n = 2` Discharge -/

/-- Cone-supported finite spectral measure data for a jointly Fréchet-holomorphic `(m)`-variable
2D Wightman tube function on `ForwardTube2D m`. -/
structure DirHDNPointSpectralData (m : ℕ) where
  ν : Measure (Fin m → ℂ)
  isFinite : IsFiniteMeasure ν
  coneSupp : ∀ᵐ p ∂ν, ∀ k : Fin m, |(p k).im| ≤ (p k).re
  ρ : (Fin m → ℂ) → ℂ
  ρ_meas : AEStronglyMeasurable ρ ν
  ρ_bound : ℝ
  ρ_bound_nonneg : 0 ≤ ρ_bound
  ρ_le : ∀ᵐ p ∂ν, ‖ρ p‖ ≤ ρ_bound

/-- Joint `(m)`-variable Laplace–Fourier tube function associated to `D : DirHDNPointSpectralData m`. -/
def dirHDNPointLaplaceTube {m : ℕ} (D : DirHDNPointSpectralData m) (ζ : Fin m → ℂ × ℂ) : ℂ :=
  ∫ p, D.ρ p * (∏ k : Fin m, coneExpKernel (ζ k) (p k)) ∂D.ν

lemma dirHDNPointLaplaceTube_integrable {m : ℕ} (D : DirHDNPointSpectralData m)
    {ζ : Fin m → ℂ × ℂ} (hζ : ζ ∈ ClosedForwardTube2D m) :
    Integrable (fun p => D.ρ p * (∏ k : Fin m, coneExpKernel (ζ k) (p k))) D.ν := by
  have : IsFiniteMeasure D.ν := D.isFinite
  have hprod_m : AEStronglyMeasurable (fun p : Fin m → ℂ => ∏ k : Fin m, coneExpKernel (ζ k) (p k)) D.ν :=
    Continuous.aestronglyMeasurable (continuous_finsetProd Finset.univ fun k _ => by unfold coneExpKernel; fun_prop)
  refine (integrable_const D.ρ_bound).mono' (D.ρ_meas.mul hprod_m)
    ((D.coneSupp.and D.ρ_le).mono fun p ⟨hcone, hρ⟩ => by
      rw [norm_mul, norm_prod]
      have hple : (∏ k : Fin m, ‖coneExpKernel (ζ k) (p k)‖) ≤ 1 :=
        Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun k _ => coneExpKernel_norm_le_one (hζ k) (hcone k))
      exact (mul_le_mul_of_nonneg_left hple (norm_nonneg _)).trans (by linarith))

theorem dirHDNPointLaplaceTube_continuousOn {m : ℕ} (D : DirHDNPointSpectralData m) :
    ContinuousOn (dirHDNPointLaplaceTube D) (ClosedForwardTube2D m) := by
  have : IsFiniteMeasure D.ν := D.isFinite
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_of_dominated (bound := fun _ => D.ρ_bound)
    (fun ζ => (dirHDNPointLaplaceTube_integrable D ζ.2).aestronglyMeasurable)
    (fun ζ => (D.coneSupp.and D.ρ_le).mono fun p ⟨hcone, hρ⟩ => by
      rw [norm_mul, norm_prod]
      have hple : (∏ k : Fin m, ‖coneExpKernel (ζ.1 k) (p k)‖) ≤ 1 :=
        Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun k _ => coneExpKernel_norm_le_one (ζ.2 k) (hcone k))
      exact (mul_le_mul_of_nonneg_left hple (norm_nonneg _)).trans (by linarith))
    (integrable_const D.ρ_bound)
    (ae_of_all _ fun p => continuous_const.mul (continuous_finsetProd Finset.univ fun k _ => by
      unfold coneExpKernel
      have hk : Continuous (fun ζ : {ζ : Fin m → ℂ × ℂ // ζ ∈ ClosedForwardTube2D m} => ζ.1 k) :=
        (continuous_apply k).comp continuous_subtype_val
      exact Complex.continuous_exp.comp
        (((continuous_fst.comp hk).neg.mul continuous_const).add
          ((continuous_const.mul (continuous_snd.comp hk)).mul continuous_const))))

/-- **Joint Fréchet Holomorphy on `ForwardTube2D m`** for every `D : DirHDNPointSpectralData m`. -/
theorem dirHDNPointLaplaceTube_differentiableOn {m : ℕ} (D : DirHDNPointSpectralData m) :
    DifferentiableOn ℂ (dirHDNPointLaplaceTube D) (ForwardTube2D m) := by
  have : IsFiniteMeasure D.ν := D.isFinite
  intro ζ₀ hζ₀
  let δ : ℝ := if h : m = 0 then 1 else
    (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero h⟩⟩)
      fun k : Fin m => (ζ₀ k).1.re - |(ζ₀ k).2.im|) / 4
  have hδ : 0 < δ := by
    dsimp only [δ]; split_ifs with hm0
    · exact one_pos
    · refine div_pos ?_ (by norm_num)
      rw [Finset.lt_inf'_iff]; intro k _; exact sub_pos.mpr (hζ₀ k)
  have hδ_le (k : Fin m) : 4 * δ ≤ (ζ₀ k).1.re - |(ζ₀ k).2.im| := by
    have hm0 : m ≠ 0 := fun h => by subst h; exact Fin.elim0 k
    dsimp only [δ]; rw [dif_neg hm0]
    have hinf := Finset.inf'_le (f := fun j : Fin m => (ζ₀ j).1.re - |(ζ₀ j).2.im|) (Finset.mem_univ k)
    linarith
  let projK (k : Fin m) : (Fin m → ℂ × ℂ) →L[ℂ] ℂ × ℂ :=
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ × ℂ) k
  let lin (p : Fin m → ℂ) : (Fin m → ℂ × ℂ) →L[ℂ] ℂ :=
    ∑ k : Fin m, ((-(p k).re : ℂ) • (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (projK k) +
      (I * ((p k).im : ℂ)) • (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (projK k))
  let F' (p : Fin m → ℂ) (ζ : Fin m → ℂ × ℂ) : (Fin m → ℂ × ℂ) →L[ℂ] ℂ :=
    (D.ρ p * ∏ k : Fin m, coneExpKernel (ζ k) (p k)) • lin p
  have hderiv (p : Fin m → ℂ) (ζ : Fin m → ℂ × ℂ) :
      HasFDerivAt (fun η : Fin m → ℂ × ℂ => D.ρ p * ∏ k : Fin m, coneExpKernel (η k) (p k)) (F' p ζ) ζ := by
    have hsum_eq (η : Fin m → ℂ × ℂ) : (∏ k : Fin m, coneExpKernel (η k) (p k)) =
        Complex.exp (∑ k : Fin m, (-((η k).1) * ((p k).re : ℂ) + I * ((η k).2) * ((p k).im : ℂ))) := by
      rw [Complex.exp_sum]; rfl
    simp_rw [hsum_eq]
    have harg : HasFDerivAt (fun η : Fin m → ℂ × ℂ =>
        ∑ k : Fin m, (-((η k).1) * ((p k).re : ℂ) + I * ((η k).2) * ((p k).im : ℂ))) (lin p) ζ := by
      have hterm (k : Fin m) : HasFDerivAt (fun η : Fin m → ℂ × ℂ =>
          -((η k).1) * ((p k).re : ℂ) + I * ((η k).2) * ((p k).im : ℂ))
          ((-(p k).re : ℂ) • (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (projK k) +
            (I * ((p k).im : ℂ)) • (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (projK k)) ζ := by
        have hp_f : HasFDerivAt (fun η : Fin m → ℂ × ℂ => (η k).1)
            ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (projK k)) ζ :=
          (hasFDerivAt_fst (𝕜 := ℂ) (p := ζ k)).comp ζ (projK k).hasFDerivAt
        have hp_s : HasFDerivAt (fun η : Fin m → ℂ × ℂ => (η k).2)
            ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (projK k)) ζ :=
          (hasFDerivAt_snd (𝕜 := ℂ) (p := ζ k)).comp ζ (projK k).hasFDerivAt
        have h12 := (hp_f.const_mul (-(p k).re : ℂ)).add (hp_s.const_mul (I * ((p k).im : ℂ)))
        exact h12.congr_of_eventuallyEq (Eventually.of_forall fun η => by simp only [Pi.add_apply]; ring)
      exact (HasFDerivAt.sum fun k _ => hterm k).congr_of_eventuallyEq
        (Eventually.of_forall fun η => by simp)
    have hexp := ((Complex.hasDerivAt_exp _).hasFDerivAt.comp ζ harg).const_mul (D.ρ p)
    refine hexp.congr_fderiv ?_
    ext v; simp [F', hsum_eq]; ring
  have hfst_le : ‖ContinuousLinearMap.fst ℂ ℂ ℂ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by simpa using norm_fst_le p
  have hsnd_le : ‖ContinuousLinearMap.snd ℂ ℂ ℂ‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by simpa using norm_snd_le p
  have hproj_le (k : Fin m) : ‖projK k‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simpa [projK] using norm_le_pi_norm v k
  have hball_bd : ∀ᵐ p ∂D.ν, ∀ ζ ∈ Metric.ball ζ₀ δ, ‖F' p ζ‖ ≤ D.ρ_bound * (2 / (Real.exp 1 * δ)) :=
    (D.coneSupp.and D.ρ_le).mono fun p ⟨hcone, hρ⟩ ζ hζ => by
      have hdist : ‖ζ - ζ₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hζ
      have hgap_k (k : Fin m) : 2 * δ ≤ (ζ k).1.re - |(ζ k).2.im| := by
        have hk_dist : ‖ζ k - ζ₀ k‖ ≤ ‖ζ - ζ₀‖ := norm_le_pi_norm (ζ - ζ₀) k
        have hre : (ζ₀ k).1.re - δ < (ζ k).1.re := by
          have h1 := (Complex.abs_re_le_norm ((ζ k).1 - (ζ₀ k).1)).trans ((norm_fst_le (ζ k - ζ₀ k)).trans hk_dist)
          rw [Complex.sub_re] at h1; linarith [(abs_le.mp h1).1]
        have him : |(ζ k).2.im| < |(ζ₀ k).2.im| + δ := by
          have h1 := (Complex.abs_im_le_norm ((ζ k).2 - (ζ₀ k).2)).trans ((norm_snd_le (ζ k - ζ₀ k)).trans hk_dist)
          rw [Complex.sub_im] at h1
          have h2 : |(ζ k).2.im| - |(ζ₀ k).2.im| ≤ |(ζ k).2.im - (ζ₀ k).2.im| := abs_sub_abs_le_abs_sub _ _
          linarith
        linarith [hδ_le k]
      have hprod_le : ‖∏ k : Fin m, coneExpKernel (ζ k) (p k)‖ ≤
          Real.exp (-(δ * ∑ k : Fin m, (p k).re)) := by
        rw [norm_prod, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
        refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun k _ => ?_
        rw [coneExpKernel, Complex.norm_exp, coneExpKernel_re]
        refine Real.exp_le_exp.mpr ?_
        have hpk_nn : 0 ≤ (p k).re := (abs_nonneg _).trans (hcone k)
        have h1 : -((ζ k).2.im * (p k).im) ≤ |(ζ k).2.im| * |(p k).im| := by rw [← abs_mul]; exact neg_le_abs _
        have h2 : |(ζ k).2.im| * |(p k).im| ≤ |(ζ k).2.im| * (p k).re :=
          mul_le_mul_of_nonneg_left (hcone k) (abs_nonneg _)
        nlinarith [hgap_k k]
      have hlin_le : ‖lin p‖ ≤ 2 * ∑ k : Fin m, (p k).re := by
        rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        have hpk_nn : 0 ≤ (p k).re := (abs_nonneg _).trans (hcone k)
        refine (norm_add_le _ _).trans ?_
        have h1 : ‖(-(p k).re : ℂ) • ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (projK k))‖ ≤ (p k).re := by
          rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hpk_nn]
          exact mul_le_of_le_one_right hpk_nn ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_one₀ hfst_le (norm_nonneg _) (hproj_le k)))
        have h2 : ‖(I * ((p k).im : ℂ)) • ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (projK k))‖ ≤ (p k).re := by
          rw [norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_of_le_one_right (abs_nonneg _) ((ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_one₀ hsnd_le (norm_nonneg _) (hproj_le k)))).trans (hcone k)
        linarith
      set S : ℝ := ∑ k : Fin m, (p k).re
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun k _ => (abs_nonneg _).trans (hcone k)
      have hxe : δ * S * Real.exp (-(δ * S)) ≤ Real.exp (-1) := by
        have h2 : δ * S ≤ Real.exp (δ * S - 1) := by linarith [Real.add_one_le_exp (δ * S - 1)]
        calc _ ≤ Real.exp (δ * S - 1) * Real.exp (-(δ * S)) := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
          _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
      have hfin : S * Real.exp (-(δ * S)) ≤ 1 / (Real.exp 1 * δ) := by
        rw [le_div_iff₀ (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left hxe (Real.exp_pos 1).le
        have hexp1 : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
        nlinarith
      calc ‖F' p ζ‖ = ‖D.ρ p‖ * ‖∏ k : Fin m, coneExpKernel (ζ k) (p k)‖ * ‖lin p‖ := by
            dsimp only [F']; rw [norm_smul, norm_mul]
        _ ≤ D.ρ_bound * Real.exp (-(δ * S)) * (2 * S) :=
            mul_le_mul (mul_le_mul hρ hprod_le (norm_nonneg _) D.ρ_bound_nonneg)
              hlin_le (norm_nonneg _) (mul_nonneg D.ρ_bound_nonneg (Real.exp_pos _).le)
        _ = D.ρ_bound * (2 * (S * Real.exp (-(δ * S)))) := by ring
        _ ≤ D.ρ_bound * (2 * (1 / (Real.exp 1 * δ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfin zero_le_two) D.ρ_bound_nonneg
        _ = D.ρ_bound * (2 / (Real.exp 1 * δ)) := by ring
  have hcont_ker (ζ : Fin m → ℂ × ℂ) : Continuous (fun p : Fin m → ℂ => ∏ k : Fin m, coneExpKernel (ζ k) (p k)) :=
    continuous_finsetProd Finset.univ fun k _ => by
      unfold coneExpKernel
      exact Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp (Complex.continuous_re.comp (continuous_apply k)))).add
          (continuous_const.mul (Complex.continuous_ofReal.comp (Complex.continuous_im.comp (continuous_apply k)))))
  have hF'_meas : AEStronglyMeasurable (fun p => F' p ζ₀) D.ν := by
    have hlin_m : AEStronglyMeasurable lin D.ν :=
      Continuous.aestronglyMeasurable (continuous_finsetSum Finset.univ fun k _ =>
        (((Complex.continuous_ofReal.comp (Complex.continuous_re.comp (continuous_apply k))).neg).smul continuous_const).add
          ((continuous_const.mul (Complex.continuous_ofReal.comp (Complex.continuous_im.comp (continuous_apply k)))).smul continuous_const))
    exact (D.ρ_meas.mul (hcont_ker ζ₀).aestronglyMeasurable).smul hlin_m
  have hd := hasFDerivAt_integral_of_dominated_of_fderiv_le (Metric.ball_mem_nhds ζ₀ hδ)
    (Eventually.of_forall fun ζ => D.ρ_meas.mul (hcont_ker ζ).aestronglyMeasurable)
    (dirHDNPointLaplaceTube_integrable D (forwardTube2D_subset_closed m hζ₀))
    hF'_meas hball_bd (integrable_const _) (ae_of_all _ fun p ζ _ => hderiv p ζ)
  exact hd.differentiableAt.differentiableWithinAt

/-- **Unconditional `n = 2` Spectral Data Discharge** for every interacting `φ⁴₂` (`m > 0, lam ≥ 0`)
and every `f : PosTestFnR2`, matching `dirHDTwoPointTube hm hlam f f` identically on
`ClosedForwardTube2D 1`. -/
def dirHDTwoPointSpectralData (f : PosTestFnR2) : DirHDNPointSpectralData 1 where
  ν := (dirHDDiagMeasure (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam)
      (dirHDOSMkC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam)
        (Finsupp.single [f] 1))).map (fun z : ℂ => fun _ : Fin 1 => z)
  isFinite := Measure.isFiniteMeasure_map _ _
  coneSupp := by
    have hf_meas : Measurable (fun z : ℂ => fun _ : Fin 1 => z) :=
      measurable_pi_lambda _ fun _ => measurable_id
    have hms : MeasurableSet {p : Fin 1 → ℂ | ∀ k : Fin 1, |(p k).im| ≤ (p k).re} := by
      rw [show {p : Fin 1 → ℂ | ∀ k : Fin 1, |(p k).im| ≤ (p k).re} =
          ⋂ k : Fin 1, {p : Fin 1 → ℂ | |(p k).im| ≤ (p k).re} by ext; simp]
      exact MeasurableSet.iInter fun k => measurableSet_le
        ((Complex.continuous_im.comp (continuous_apply k)).abs.measurable)
        (Complex.continuous_re.comp (continuous_apply k)).measurable
    exact (ae_map_iff hf_meas.aemeasurable hms).mpr
      ((dirHDSpectralMeasure_ae_forward_cone _ _).mono fun z hz _ => hz)
  ρ := fun _ => 1
  ρ_meas := aestronglyMeasurable_const
  ρ_bound := 1
  ρ_bound_nonneg := zero_le_one
  ρ_le := ae_of_all _ fun _ => by simp

theorem dirHDTwoPointSpectralData_eq_twoPointTube (f : PosTestFnR2) (ζ : Fin 1 → ℂ × ℂ) :
    dirHDNPointLaplaceTube (dirHDTwoPointSpectralData hm hlam f) ζ =
      dirHDTwoPointTube hm hlam f f (ζ 0) := by
  unfold dirHDNPointLaplaceTube dirHDTwoPointSpectralData dirHDTwoPointTube dirHDMultiCutTube
  dsimp only
  have hf_meas : Measurable (fun z : ℂ => fun _ : Fin 1 => z) :=
    measurable_pi_lambda _ fun _ => measurable_id
  have hcont : Continuous (fun p : Fin 1 → ℂ => (1 : ℂ) * ∏ k : Fin 1, coneExpKernel (ζ k) (p k)) :=
    continuous_const.mul (continuous_finsetProd Finset.univ fun k _ => by
      unfold coneExpKernel
      exact Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp (Complex.continuous_re.comp (continuous_apply k)))).add
          (continuous_const.mul (Complex.continuous_ofReal.comp (Complex.continuous_im.comp (continuous_apply k))))))
  rw [dirHDConeForm_self, integral_map hf_meas.aemeasurable hcont.aestronglyMeasurable]
  simp

end MultiPointTubes

end

end SymmetryPhysics.QFT2D.Phi42D
