/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Lie.CompactLieGeneralHaarSchur

/-!
# General Compact-Group Schur Conjugacy-Averaging, Character Convolution, and Handle-Gluing

Establishes the general compact topological group `(G, μ)` harmonic-analysis foundation for
2D Yang–Mills theory from an arbitrary finite-dimensional complex irreducible continuous
representation `ρ : G →* Module.End ℂ W`:

1. **Haar-Averaged Intertwiner & Schur Averaging:**
   `∫ A, ρ A ∘ T ∘ ρ A⁻¹ dμ(A) = (Tr T / dim W) • I`.
2. **Schur Conjugacy-Averaging & Character Convolution:**
   - `∫ A, χ(A * B * A⁻¹ * C) dμ(A) = (χ(B) / dim W) * χ(C)`,
   - `∫ V, χ(U * V⁻¹) * χ(V) dμ(V) = (1 / dim W) * χ(U)`,
   - `∫ V, χ₁(U * V⁻¹) * χ₂(V) dμ(V) = 0` for non-intertwining representations,
   - unitary character norm bound `‖χ(g)‖ ≤ dim W`.
3. **Single-Handle Commutator & Iterated `g`-Handle Integration:**
   - `∫ A, ∫ B, χ(A * B * A⁻¹ * B⁻¹ * C) dμ(B) dμ(A) = (1 / (dim W)²) * χ(C)`,
   - `handleWordG` and `iterHandleIntegralG`, product-measure equality
     `iterHandleIntegralG_eq_pi_integral`, and the exact `g`-handle formula
     `iterHandleIntegralG μ g (fun W => χ(W * C)) = (1 / (dim W)^{2g}) * χ(C)`.
-/

namespace EverythingIsALie.Bridge.YangMills2DCompactGroup

open scoped Matrix Real ENNReal BigOperators
open MeasureTheory EverythingIsALie.Lie EverythingIsALie.Lie.CompactLieGeneralHaar
noncomputable section

private lemma continuous_integral_compact_complex {X Y : Type*}
    [TopologicalSpace X] [FirstCountableTopology X] [CompactSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] {F : X × Y → ℂ} (hF : Continuous F) :
    Continuous (fun x : X => ∫ y : Y, F (x, y) ∂μ) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  refine continuous_of_dominated (bound := fun _ => M) ?_ ?_ (integrable_const _) ?_
  · intro x; exact (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · intro x; exact Filter.Eventually.of_forall fun y => hM (x, y) (Set.mem_univ _)
  · exact Filter.Eventually.of_forall fun y => hF.comp (continuous_id.prodMk continuous_const)

/-! ### 1. Haar-Averaged Intertwiners and Schur Averaging -/

/-- The Haar average `∫ g, ρ₂ g ∘ A ∘ ρ₁ g⁻¹ dμ(g)` of a linear map `A : W₁ →L[ℂ] W₂` is
integrable and intertwines `ρ₁` and `ρ₂`. -/
theorem compact_rep_haar_average_equivariant {G W₁ W₂ : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup W₁] [NormedSpace ℂ W₁] [FiniteDimensional ℂ W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℂ W₂] [FiniteDimensional ℂ W₂]
    (μ : Measure G) [Measure.IsMulLeftInvariant μ] [IsProbabilityMeasure μ]
    (ρ₁ : G →* Module.End ℂ W₁) (hρ₁ : Continuous fun g => LinearMap.toContinuousLinearMap (ρ₁ g))
    (ρ₂ : G →* Module.End ℂ W₂) (hρ₂ : Continuous fun g => LinearMap.toContinuousLinearMap (ρ₂ g))
    (A : W₁ →L[ℂ] W₂) :
    let F : G → (W₁ →L[ℂ] W₂) := fun g =>
      (LinearMap.toContinuousLinearMap (ρ₂ g)).comp (A.comp (LinearMap.toContinuousLinearMap (ρ₁ g⁻¹)))
    Integrable F μ ∧
    ∀ h : G, (∫ g : G, F g ∂μ).toLinearMap.comp (ρ₁ h) = (ρ₂ h).comp (∫ g : G, F g ∂μ).toLinearMap := by
  intro F
  have hcontF : Continuous F := by
    have h1 : Continuous (fun g : G => A.comp (LinearMap.toContinuousLinearMap (ρ₁ g⁻¹))) :=
      ((ContinuousLinearMap.compL ℂ W₁ W₁ W₂) A).continuous.comp (hρ₁.comp continuous_inv)
    exact (ContinuousLinearMap.compL ℂ W₁ W₂ W₂).continuous₂.comp (hρ₂.prodMk h1)
  have hInt : Integrable F μ := hcontF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hInt, fun h => ?_⟩
  let Φ : (W₁ →L[ℂ] W₂) →L[ℂ] (W₁ →L[ℂ] W₂) :=
    ((ContinuousLinearMap.compL ℂ W₁ W₂ W₂) (LinearMap.toContinuousLinearMap (ρ₂ h))).comp
      (((ContinuousLinearMap.compL ℂ W₁ W₁ W₂).flip) (LinearMap.toContinuousLinearMap (ρ₁ h⁻¹)))
  have hΦ_eq (g : G) : Φ (F g) = F (h * g) := ContinuousLinearMap.ext fun v => by
    change ρ₂ h (ρ₂ g (A (ρ₁ g⁻¹ (ρ₁ h⁻¹ v)))) = ρ₂ (h * g) (A (ρ₁ (h * g)⁻¹ v))
    rw [mul_inv_rev, map_mul ρ₂, map_mul ρ₁]; rfl
  have hinv : Φ (∫ g : G, F g ∂μ) = ∫ g : G, F g ∂μ := by
    rw [← Φ.integral_comp_comm hInt, show (fun g => Φ (F g)) = fun g => F (h * g) from funext hΦ_eq,
      integral_mul_left_eq_self F h]
  refine LinearMap.ext fun v => ?_
  have hv := congrArg (fun X : W₁ →L[ℂ] W₂ => X (ρ₁ h v)) hinv
  change ρ₂ h ((∫ g : G, F g ∂μ) (ρ₁ h⁻¹ (ρ₁ h v))) = (∫ g : G, F g ∂μ) (ρ₁ h v) at hv
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at hv
  exact hv.symm

/-- **Haar–Schur averaging identity:** for any finite-dimensional nontrivial continuous complex
representation `ρ` satisfying Schur's lemma, `∫ A, ρ A ∘ T ∘ ρ A⁻¹ dμ(A) = (Tr T / dim W) • I`. -/
theorem compact_rep_schur_average {G W : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] [Nontrivial W]
    (μ : Measure G) [Measure.IsMulLeftInvariant μ] [IsProbabilityMeasure μ]
    (ρ : G →* Module.End ℂ W) (hρ : Continuous fun g => LinearMap.toContinuousLinearMap (ρ g))
    (hschur : ∀ P : Module.End ℂ W, (∀ g : G, P.comp (ρ g) = (ρ g).comp P) → ∃ c : ℂ, P = c • LinearMap.id)
    (T : W →L[ℂ] W) :
    (∫ A : G, (LinearMap.toContinuousLinearMap (ρ A)).comp
        (T.comp (LinearMap.toContinuousLinearMap (ρ A⁻¹))) ∂μ).toLinearMap =
      (LinearMap.trace ℂ W T.toLinearMap / (Module.finrank ℂ W : ℂ)) • LinearMap.id := by
  obtain ⟨hInt, hcomm⟩ := compact_rep_haar_average_equivariant μ ρ hρ ρ hρ T
  set P : W →L[ℂ] W := ∫ A : G, (LinearMap.toContinuousLinearMap (ρ A)).comp
    (T.comp (LinearMap.toContinuousLinearMap (ρ A⁻¹))) ∂μ
  obtain ⟨c, hc⟩ := hschur P.toLinearMap hcomm
  let trL : (W →L[ℂ] W) →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap ((LinearMap.trace ℂ W).comp (ContinuousLinearMap.coeLM ℂ))
  have htr_P : LinearMap.trace ℂ W P.toLinearMap = LinearMap.trace ℂ W T.toLinearMap := by
    have h1 := trL.integral_comp_comm hInt
    have hconst : (fun A : G => trL ((LinearMap.toContinuousLinearMap (ρ A)).comp
        (T.comp (LinearMap.toContinuousLinearMap (ρ A⁻¹))))) =
        fun _ => LinearMap.trace ℂ W T.toLinearMap := funext fun A => by
      change LinearMap.trace ℂ W (ρ A * (T.toLinearMap * ρ A⁻¹)) = _
      rw [← mul_assoc, LinearMap.trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul]
    rw [hconst, integral_const, probReal_univ, one_smul] at h1
    exact h1.symm
  have hd_ne : (Module.finrank ℂ W : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos_iff.mpr inferInstance).ne'
  rw [hc, map_smul, LinearMap.trace_id, smul_eq_mul] at htr_P
  rw [hc, eq_div_of_mul_eq hd_ne htr_P]

/-! ### 2. Schur Conjugacy-Averaging, Character Convolution, and Unitary Norm Bound -/

/-- **General compact-group Schur conjugacy-averaging identity:**
`∫ A, χ(A * B * A⁻¹ * C) dμ(A) = (χ(B) / dim W) * χ(C)`. -/
theorem compact_rep_char_conj_mul {G W : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] [Nontrivial W]
    (μ : Measure G) [Measure.IsMulLeftInvariant μ] [IsProbabilityMeasure μ]
    (ρ : G →* Module.End ℂ W) (hρ : Continuous fun g => LinearMap.toContinuousLinearMap (ρ g))
    (hschur : ∀ P : Module.End ℂ W, (∀ g : G, P.comp (ρ g) = (ρ g).comp P) → ∃ c : ℂ, P = c • LinearMap.id)
    (B C : G) :
    ∫ A : G, LinearMap.trace ℂ W (ρ (A * B * A⁻¹ * C)) ∂μ =
      (LinearMap.trace ℂ W (ρ B) / (Module.finrank ℂ W : ℂ)) * LinearMap.trace ℂ W (ρ C) := by
  let T : W →L[ℂ] W := LinearMap.toContinuousLinearMap (ρ B)
  have hInt := (compact_rep_haar_average_equivariant μ ρ hρ ρ hρ T).1
  have havg := compact_rep_schur_average μ ρ hρ hschur T
  let Φ : (W →L[ℂ] W) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun X => LinearMap.trace ℂ W (X.toLinearMap.comp (ρ C))
      map_add' := fun X Y => by simp [LinearMap.add_comp, map_add]
      map_smul' := fun c X => by simp [LinearMap.smul_comp, map_smul] }
  have hcomm := Φ.integral_comp_comm hInt
  have hlhs : (fun A : G => Φ ((LinearMap.toContinuousLinearMap (ρ A)).comp
      (T.comp (LinearMap.toContinuousLinearMap (ρ A⁻¹))))) =
      fun A => LinearMap.trace ℂ W (ρ (A * B * A⁻¹ * C)) := funext fun A => by
    change LinearMap.trace ℂ W ((ρ A * (ρ B * ρ A⁻¹)) * ρ C) = _
    simp only [map_mul, mul_assoc]
  rw [hlhs] at hcomm
  rw [hcomm]
  change LinearMap.trace ℂ W ((∫ A : G, (LinearMap.toContinuousLinearMap (ρ A)).comp
      (T.comp (LinearMap.toContinuousLinearMap (ρ A⁻¹))) ∂μ).toLinearMap.comp (ρ C)) = _
  rw [havg, LinearMap.smul_comp, LinearMap.id_comp, map_smul, smul_eq_mul]; rfl

private lemma haar_char_conv_eq_sum_P {G W₁ W₂ : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup W₁] [NormedSpace ℂ W₁] [FiniteDimensional ℂ W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℂ W₂] [FiniteDimensional ℂ W₂]
    (μ : Measure G) [Measure.IsMulLeftInvariant μ] [IsProbabilityMeasure μ]
    (ρ₁ : G →* Module.End ℂ W₁) (hρ₁ : Continuous fun g => LinearMap.toContinuousLinearMap (ρ₁ g))
    (ρ₂ : G →* Module.End ℂ W₂) (hρ₂ : Continuous fun g => LinearMap.toContinuousLinearMap (ρ₂ g))
    (U : G) :
    let B₁ := Module.finBasis ℂ W₁
    let B₂ := Module.finBasis ℂ W₂
    let E (a : Fin (Module.finrank ℂ W₂)) (b : Fin (Module.finrank ℂ W₁)) : W₁ →L[ℂ] W₂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v => (B₁.repr v b) • B₂ a
          map_add' := fun _ _ => by simp [add_smul]
          map_smul' := fun _ _ => by simp [smul_smul] }
    let P (a : Fin (Module.finrank ℂ W₂)) (b : Fin (Module.finrank ℂ W₁)) : W₁ →L[ℂ] W₂ :=
      ∫ V : G, (LinearMap.toContinuousLinearMap (ρ₂ V)).comp
        ((E a b).comp (LinearMap.toContinuousLinearMap (ρ₁ V⁻¹))) ∂μ
    ∑ a : Fin (Module.finrank ℂ W₂), ∑ b : Fin (Module.finrank ℂ W₁), B₂.repr (P a b (ρ₁ U (B₁ b))) a =
      ∫ V : G, LinearMap.trace ℂ W₁ (ρ₁ (U * V⁻¹)) * LinearMap.trace ℂ W₂ (ρ₂ V) ∂μ := by
  intro B₁ B₂ E P
  have hP_entry (a b) : B₂.repr (P a b (ρ₁ U (B₁ b))) a =
      ∫ V : G, B₁.repr (ρ₁ (V⁻¹ * U) (B₁ b)) b * B₂.repr (ρ₂ V (B₂ a)) a ∂μ := by
    let ev : (W₁ →L[ℂ] W₂) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
      { toFun := fun X => B₂.repr (X (ρ₁ U (B₁ b))) a
        map_add' := fun _ _ => by simp
        map_smul' := fun _ _ => by simp }
    have hcomm := ev.integral_comp_comm (compact_rep_haar_average_equivariant μ ρ₁ hρ₁ ρ₂ hρ₂ (E a b)).1
    refine hcomm.symm.trans (congrArg (fun f => ∫ V : G, f V ∂μ) (funext fun V => ?_))
    change B₂.repr (ρ₂ V ((B₁.repr (ρ₁ V⁻¹ (ρ₁ U (B₁ b))) b) • B₂ a)) a = _
    rw [← Module.End.mul_apply, ← map_mul, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hcont_prod (a b) :
      Continuous (fun V : G => B₁.repr (ρ₁ (V⁻¹ * U) (B₁ b)) b * B₂.repr (ρ₂ V (B₂ a)) a) := by
    let ev₁ : (W₁ →L[ℂ] W₁) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
      { toFun := fun X => B₁.repr (X (B₁ b)) b, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by simp }
    let ev₂ : (W₂ →L[ℂ] W₂) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
      { toFun := fun X => B₂.repr (X (B₂ a)) a, map_add' := fun _ _ => by simp, map_smul' := fun _ _ => by simp }
    exact (ev₁.continuous.comp (hρ₁.comp (continuous_inv.mul continuous_const))).mul (ev₂.continuous.comp hρ₂)
  simp_rw [hP_entry]
  have hinner (a) : (∑ b, ∫ V : G, B₁.repr (ρ₁ (V⁻¹ * U) (B₁ b)) b * B₂.repr (ρ₂ V (B₂ a)) a ∂μ) =
      ∫ V : G, ∑ b, B₁.repr (ρ₁ (V⁻¹ * U) (B₁ b)) b * B₂.repr (ρ₂ V (B₂ a)) a ∂μ :=
    (integral_finsetSum _ fun b _ => (hcont_prod a b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).symm
  simp_rw [hinner]
  rw [(integral_finsetSum _ fun a _ =>
    (continuous_finsetSum _ fun b _ => hcont_prod a b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).symm]
  congr 1; funext V
  have htr_comm : LinearMap.trace ℂ W₁ (ρ₁ (U * V⁻¹)) = LinearMap.trace ℂ W₁ (ρ₁ (V⁻¹ * U)) := by
    rw [map_mul ρ₁, map_mul ρ₁, LinearMap.trace_mul_comm]
  rw [htr_comm, LinearMap.trace_eq_matrix_trace ℂ B₁, LinearMap.trace_eq_matrix_trace ℂ B₂,
    Matrix.trace, Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_; rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by simp [Matrix.diag_apply, LinearMap.toMatrix_apply]

/-- **General compact-group character self-convolution identity:**
`∫ V, χ(U * V⁻¹) * χ(V) dμ(V) = (1 / dim W) * χ(U)`. -/
theorem compact_rep_char_conv_self {G W : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] [Nontrivial W]
    (μ : Measure G) [Measure.IsMulLeftInvariant μ] [IsProbabilityMeasure μ]
    (ρ : G →* Module.End ℂ W) (hρ : Continuous fun g => LinearMap.toContinuousLinearMap (ρ g))
    (hschur : ∀ P : Module.End ℂ W, (∀ g : G, P.comp (ρ g) = (ρ g).comp P) → ∃ c : ℂ, P = c • LinearMap.id)
    (U : G) :
    ∫ V : G, LinearMap.trace ℂ W (ρ (U * V⁻¹)) * LinearMap.trace ℂ W (ρ V) ∂μ =
      (1 / (Module.finrank ℂ W : ℂ)) * LinearMap.trace ℂ W (ρ U) := by
  rw [← haar_char_conv_eq_sum_P μ ρ hρ ρ hρ U]
  let B := Module.finBasis ℂ W
  let E (a b : Fin (Module.finrank ℂ W)) : W →L[ℂ] W := LinearMap.toContinuousLinearMap
    { toFun := fun v => (B.repr v b) • B a, map_add' := fun _ _ => by simp [add_smul], map_smul' := fun _ _ => by simp [smul_smul] }
  have htr_E (a b : Fin (Module.finrank ℂ W)) :
      LinearMap.trace ℂ W (E a b).toLinearMap = if a = b then 1 else 0 := by
    rw [LinearMap.trace_eq_matrix_trace ℂ B, Matrix.trace]
    have hdiag (k) : LinearMap.toMatrix B B (E a b).toLinearMap k k = if k = b ∧ k = a then 1 else 0 := by
      rw [LinearMap.toMatrix_apply]
      have hEk : (E a b).toLinearMap (B k) = (if k = b then (1 : ℂ) else 0) • B a := by
        change (B.repr (B k) b) • B a = _; rw [B.repr_self, Finsupp.single_apply, eq_comm]
      rw [hEk, map_smul, B.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
      by_cases hkb : k = b <;> by_cases hka : k = a <;> simp [hkb, hka, eq_comm]
    simp_rw [Matrix.diag_apply, hdiag]
    by_cases hab : a = b
    · subst hab; simp
    · rw [if_neg hab]; exact Finset.sum_eq_zero fun k _ => if_neg fun ⟨h1, h2⟩ => hab (h2.symm.trans h1)
  have hterm (a b : Fin (Module.finrank ℂ W)) :
      B.repr ((∫ V : G, (LinearMap.toContinuousLinearMap (ρ V)).comp
        ((E a b).comp (LinearMap.toContinuousLinearMap (ρ V⁻¹))) ∂μ) (ρ U (B b))) a =
      if b = a then (1 / (Module.finrank ℂ W : ℂ)) * B.repr (ρ U (B a)) a else 0 := by
    have havg := LinearMap.congr_fun (compact_rep_schur_average μ ρ hρ hschur (E a b)) (ρ U (B b))
    change (∫ V : G, (LinearMap.toContinuousLinearMap (ρ V)).comp
        ((E a b).comp (LinearMap.toContinuousLinearMap (ρ V⁻¹))) ∂μ) (ρ U (B b)) =
      (LinearMap.trace ℂ W (E a b).toLinearMap / (Module.finrank ℂ W : ℂ)) • ρ U (B b) at havg
    rw [havg, htr_E a b, map_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases hab : b = a
    · subst hab; simp only [ite_true, one_div]
    · simp only [if_neg hab, if_neg (Ne.symm hab), zero_div, zero_mul]
  change ∑ a : Fin (Module.finrank ℂ W), ∑ b : Fin (Module.finrank ℂ W),
      B.repr ((∫ V : G, (LinearMap.toContinuousLinearMap (ρ V)).comp
        ((E a b).comp (LinearMap.toContinuousLinearMap (ρ V⁻¹))) ∂μ) (ρ U (B b))) a = _
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.mul_sum]
  congr 1
  rw [LinearMap.trace_eq_matrix_trace ℂ B, Matrix.trace]
  exact Finset.sum_congr rfl fun a _ => by simp [Matrix.diag_apply, LinearMap.toMatrix_apply]

/-- **General compact-group character cross-convolution vanishing (distinct irreps):**
if every `G`-equivariant linear map `W₁ →ₗ[ℂ] W₂` is zero, then
`∫ V, χ₁(U * V⁻¹) * χ₂(V) dμ(V) = 0`. -/
theorem compact_rep_char_conv_ne {G W₁ W₂ : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup W₁] [NormedSpace ℂ W₁] [FiniteDimensional ℂ W₁]
    [NormedAddCommGroup W₂] [NormedSpace ℂ W₂] [FiniteDimensional ℂ W₂]
    (μ : Measure G) [Measure.IsMulLeftInvariant μ] [IsProbabilityMeasure μ]
    (ρ₁ : G →* Module.End ℂ W₁) (hρ₁ : Continuous fun g => LinearMap.toContinuousLinearMap (ρ₁ g))
    (ρ₂ : G →* Module.End ℂ W₂) (hρ₂ : Continuous fun g => LinearMap.toContinuousLinearMap (ρ₂ g))
    (hschur : ∀ T : W₁ →ₗ[ℂ] W₂, (∀ g : G, T.comp (ρ₁ g) = (ρ₂ g).comp T) → T = 0)
    (U : G) :
    ∫ V : G, LinearMap.trace ℂ W₁ (ρ₁ (U * V⁻¹)) * LinearMap.trace ℂ W₂ (ρ₂ V) ∂μ = 0 := by
  rw [← haar_char_conv_eq_sum_P μ ρ₁ hρ₁ ρ₂ hρ₂ U]
  let B₁ := Module.finBasis ℂ W₁; let B₂ := Module.finBasis ℂ W₂
  let E (a : Fin (Module.finrank ℂ W₂)) (b : Fin (Module.finrank ℂ W₁)) : W₁ →L[ℂ] W₂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v => (B₁.repr v b) • B₂ a, map_add' := fun _ _ => by simp [add_smul], map_smul' := fun _ _ => by simp [smul_smul] }
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  have hP0 := hschur _ (compact_rep_haar_average_equivariant μ ρ₁ hρ₁ ρ₂ hρ₂ (E a b)).2
  have hPa := LinearMap.congr_fun hP0 (ρ₁ U (B₁ b))
  change (∫ V : G, (LinearMap.toContinuousLinearMap (ρ₂ V)).comp
    ((E a b).comp (LinearMap.toContinuousLinearMap (ρ₁ V⁻¹))) ∂μ) (ρ₁ U (B₁ b)) = 0 at hPa
  rw [hPa, map_zero, Finsupp.zero_apply]

/-- Unitary character norm bound: `‖Tr(ρ g)‖ ≤ dim W` for any finite-dimensional unitary
representation `ρ` on an inner product space `W`. -/
theorem norm_unitary_rep_char_le {G W : Type*} [Group G]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (ρ : G →* Module.End ℂ W) (hunit : ∀ g (u v : W), inner ℂ (ρ g u) (ρ g v) = inner ℂ u v) (g : G) :
    ‖LinearMap.trace ℂ W (ρ g)‖ ≤ (Module.finrank ℂ W : ℝ) := by
  let b := stdOrthonormalBasis ℂ W
  have htr : LinearMap.trace ℂ W (ρ g) = ∑ i, inner ℂ (b i) (ρ g (b i)) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ b.toBasis, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply, b.coe_toBasis]
  rw [htr]
  calc ‖∑ i, inner ℂ (b i) (ρ g (b i))‖
      ≤ ∑ i, ‖inner ℂ (b i) (ρ g (b i))‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (Module.finrank ℂ W), (1 : ℝ) := Finset.sum_le_sum fun i _ => by
        have hbi : ‖b i‖ = 1 := b.orthonormal.1 i
        have hρbi : ‖ρ g (b i)‖ = 1 := by
          have hsq : ‖ρ g (b i)‖ ^ 2 = ‖b i‖ ^ 2 := by
            have := congrArg Complex.re (hunit g (b i) (b i))
            simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using this
          nlinarith [norm_nonneg (ρ g (b i)), hbi]
        exact (norm_inner_le_norm (b i) (ρ g (b i))).trans (by rw [hbi, hρbi, mul_one])
    _ = (Module.finrank ℂ W : ℝ) := by simp

/-! ### 3. Single-Handle Commutator and Iterated `g`-Handle Integration -/

/-- **General compact-group single-handle commutator identity:**
`∫ A, ∫ B, χ(A B A⁻¹ B⁻¹ C) dμ(B) dμ(A) = (1 / (dim W)²) * χ(C)`. -/
theorem compact_rep_char_comm_mul {G W : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] [Nontrivial W]
    (μ : Measure G) [Measure.IsMulLeftInvariant μ] [IsProbabilityMeasure μ]
    (ρ : G →* Module.End ℂ W) (hρ : Continuous fun g => LinearMap.toContinuousLinearMap (ρ g))
    (hschur : ∀ P : Module.End ℂ W, (∀ g : G, P.comp (ρ g) = (ρ g).comp P) → ∃ c : ℂ, P = c • LinearMap.id)
    (C : G) :
    ∫ A : G, (∫ B : G, LinearMap.trace ℂ W (ρ (A * B * A⁻¹ * B⁻¹ * C)) ∂μ) ∂μ =
      (1 / (Module.finrank ℂ W : ℂ) ^ 2) * LinearMap.trace ℂ W (ρ C) := by
  have hchar_cont : Continuous (fun g : G => LinearMap.trace ℂ W (ρ g)) := continuous_rep_char ρ hρ
  have hswap : ∫ A : G, (∫ B : G, LinearMap.trace ℂ W (ρ (A * B * A⁻¹ * B⁻¹ * C)) ∂μ) ∂μ =
      ∫ B : G, (∫ A : G, LinearMap.trace ℂ W (ρ (A * B * A⁻¹ * (B⁻¹ * C))) ∂μ) ∂μ := by
    simp_rw [show ∀ A B : G, A * B * A⁻¹ * B⁻¹ * C = A * B * A⁻¹ * (B⁻¹ * C) from fun _ _ => by group]
    exact integral_integral_swap ((hchar_cont.comp
      (((continuous_fst.mul continuous_snd).mul continuous_fst.inv).mul
        (continuous_snd.inv.mul continuous_const))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
  rw [hswap]
  simp_rw [compact_rep_char_conj_mul μ ρ hρ hschur]
  have hrew : (fun B : G => (LinearMap.trace ℂ W (ρ B) / (Module.finrank ℂ W : ℂ)) *
      LinearMap.trace ℂ W (ρ (B⁻¹ * C))) =
      fun B => (1 / (Module.finrank ℂ W : ℂ)) *
        (LinearMap.trace ℂ W (ρ (C * B⁻¹)) * LinearMap.trace ℂ W (ρ B)) := funext fun B => by
    have hcomm : LinearMap.trace ℂ W (ρ (B⁻¹ * C)) = LinearMap.trace ℂ W (ρ (C * B⁻¹)) := by
      rw [map_mul ρ, map_mul ρ, LinearMap.trace_mul_comm]
    rw [hcomm]; ring
  rw [hrew, integral_const_mul, compact_rep_char_conv_self μ ρ hρ hschur C]
  ring

/-- Ordered `4g`-gon commutator word `∏_{i=0}^{g-1} A_i B_i A_i⁻¹ B_i⁻¹` on a group `G`. -/
def handleWordG {G : Type*} [Group G] : (g : ℕ) → (Fin g → G) → (Fin g → G) → G
  | 0, _, _ => 1
  | g + 1, A, B => (A 0 * B 0 * (A 0)⁻¹ * (B 0)⁻¹) * handleWordG g (fun i => A i.succ) (fun i => B i.succ)

lemma continuous_handleWordG {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    ∀ g : ℕ, Continuous (fun p : (Fin g → G) × (Fin g → G) => handleWordG g p.1 p.2)
  | 0 => continuous_const
  | g + 1 =>
    ((((continuous_apply 0 |>.comp continuous_fst).mul (continuous_apply 0 |>.comp continuous_snd)).mul
      ((continuous_apply 0 |>.comp continuous_fst).inv)).mul ((continuous_apply 0 |>.comp continuous_snd).inv)).mul
      ((continuous_handleWordG g).comp ((continuous_pi fun i => (continuous_apply i.succ).comp continuous_fst).prodMk
        (continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd)))

/-- Iterated `g`-handle Haar integral of `f : G → ℂ` against a Borel probability measure `μ`. -/
def iterHandleIntegralG {G : Type*} [Group G] [MeasurableSpace G] (μ : Measure G) :
    (g : ℕ) → (G → ℂ) → ℂ
  | 0, f => f 1
  | g + 1, f =>
      ∫ A : G, (∫ B : G, iterHandleIntegralG μ g (fun W => f (A * B * A⁻¹ * B⁻¹ * W)) ∂μ) ∂μ

/-- `iterHandleIntegralG μ g f` equals the product Haar integral of `f (handleWordG g A B)` over
`G^g × G^g` for every continuous `f : G → ℂ`. -/
theorem iterHandleIntegralG_eq_pi_integral {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] (g : ℕ) :
    ∀ {f : G → ℂ}, Continuous f →
      iterHandleIntegralG μ g f =
        ∫ p : (Fin g → G) × (Fin g → G), f (handleWordG g p.1 p.2)
          ∂((Measure.pi fun _ : Fin g => μ).prod (Measure.pi fun _ : Fin g => μ)) := by
  induction g with
  | zero => intro f _; simp only [iterHandleIntegralG, handleWordG, integral_const, probReal_univ, one_smul]
  | succ g ih =>
    intro f hf
    let e : (Fin (g + 1) → G) ≃ᵐ G × (Fin g → G) := MeasurableEquiv.piFinSuccAbove (fun _ => G) 0
    have he_mp : MeasurePreserving e (Measure.pi fun _ : Fin (g + 1) => μ)
        (μ.prod (Measure.pi fun _ : Fin g => μ)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (g + 1) => μ) 0
    rw [integral_prod (fun p : (Fin (g + 1) → G) × (Fin (g + 1) → G) => f (handleWordG (g + 1) p.1 p.2))
      ((hf.comp (continuous_handleWordG (g + 1))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    have hsplitB : ∀ A : Fin (g + 1) → G,
        ∫ B : Fin (g + 1) → G, f (handleWordG (g + 1) A B) ∂(Measure.pi fun _ : Fin (g + 1) => μ) =
          ∫ B0 : G, (∫ B' : Fin g → G,
            f (A 0 * B0 * (A 0)⁻¹ * B0⁻¹ * handleWordG g (fun i => A i.succ) B')
              ∂(Measure.pi fun _ : Fin g => μ)) ∂μ := fun A => by
      let φ : G × (Fin g → G) → ℂ :=
        fun q => f (A 0 * q.1 * (A 0)⁻¹ * q.1⁻¹ * handleWordG g (fun i => A i.succ) q.2)
      have hφ_cont : Continuous φ :=
        hf.comp ((((continuous_const.mul continuous_fst).mul continuous_const).mul continuous_fst.inv).mul
          ((continuous_handleWordG g).comp (continuous_const.prodMk continuous_snd)))
      have hrew : ∀ B : Fin (g + 1) → G, f (handleWordG (g + 1) A B) = φ (e B) := fun _ => rfl
      simp_rw [hrew]
      rw [he_mp.integral_comp' φ, integral_prod φ (hφ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simp_rw [hsplitB]
    let inner : (G × (Fin g → G)) × G → ℂ := fun r =>
      ∫ B' : Fin g → G, f (r.1.1 * r.2 * r.1.1⁻¹ * r.2⁻¹ * handleWordG g r.1.2 B')
        ∂(Measure.pi fun _ : Fin g => μ)
    have hinner_cont : Continuous inner :=
      continuous_integral_compact_complex
        (F := fun p : ((G × (Fin g → G)) × G) × (Fin g → G) =>
          f (p.1.1.1 * p.1.2 * p.1.1.1⁻¹ * p.1.2⁻¹ * handleWordG g p.1.1.2 p.2))
        (hf.comp ((((((continuous_fst.comp (continuous_fst.comp continuous_fst)).mul (continuous_snd.comp continuous_fst)).mul
          (continuous_fst.comp (continuous_fst.comp continuous_fst)).inv).mul (continuous_snd.comp continuous_fst).inv).mul
          ((continuous_handleWordG g).comp ((continuous_snd.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd)))))
    let ψ : G × (Fin g → G) → ℂ := fun q => ∫ B0 : G, inner (q, B0) ∂μ
    have hψ_cont : Continuous ψ := continuous_integral_compact_complex hinner_cont
    have hψ_rew : ∀ A : Fin (g + 1) → G,
        (∫ B0 : G, (∫ B' : Fin g → G,
          f (A 0 * B0 * (A 0)⁻¹ * B0⁻¹ * handleWordG g (fun i => A i.succ) B')
            ∂(Measure.pi fun _ : Fin g => μ)) ∂μ) = ψ (e A) := fun _ => rfl
    simp_rw [hψ_rew]
    rw [he_mp.integral_comp' ψ, integral_prod ψ (hψ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simp only [iterHandleIntegralG]
    refine integral_congr_ae (Filter.Eventually.of_forall fun A0 => ?_)
    dsimp only [ψ]
    have hsub_cont : Continuous (Function.uncurry fun (A' : Fin g → G) (B0 : G) => inner ((A0, A'), B0)) :=
      hinner_cont.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)
    rw [integral_integral_swap (hsub_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun B0 => ?_)
    dsimp only [inner]
    have hf' : Continuous (fun W : G => f (A0 * B0 * A0⁻¹ * B0⁻¹ * W)) := hf.comp (continuous_const.mul continuous_id)
    rw [ih hf', integral_prod (fun p : (Fin g → G) × (Fin g → G) =>
        f (A0 * B0 * A0⁻¹ * B0⁻¹ * handleWordG g p.1 p.2))
        ((hf'.comp (continuous_handleWordG g)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]

/-- Generic iterated `g`-handle integral for any class function satisfying the single-handle
commutator identity with dimension parameter `d`. -/
theorem iterHandleIntegralG_class_comm_mul {G : Type*} [Group G] [MeasurableSpace G]
    (μ : Measure G) {χ : G → ℂ} {d : ℂ} (hd : d ≠ 0)
    (hcomm : ∀ X Y : G, χ (X * Y) = χ (Y * X))
    (hhandle : ∀ C : G, ∫ A : G, (∫ B : G, χ (A * B * A⁻¹ * B⁻¹ * C) ∂μ) ∂μ = (1 / d ^ 2) * χ C)
    (g : ℕ) :
    ∀ C : G, iterHandleIntegralG μ g (fun W => χ (W * C)) = (1 / d ^ (2 * g)) * χ C := by
  induction g with
  | zero => intro C; simp [iterHandleIntegralG]
  | succ g ih =>
    intro C; simp only [iterHandleIntegralG]
    have hinner : ∀ A B : G,
        iterHandleIntegralG μ g (fun W => χ (A * B * A⁻¹ * B⁻¹ * W * C)) =
          (1 / d ^ (2 * g)) * χ (A * B * A⁻¹ * B⁻¹ * C) := fun A B => by
      set X : G := A * B * A⁻¹ * B⁻¹
      have hrew : (fun W => χ (X * W * C)) = fun W => χ (W * (C * X)) :=
        funext fun W => by rw [mul_assoc X W C, hcomm X (W * C), mul_assoc W C X]
      rw [hrew, ih (C * X), hcomm C X]
    simp_rw [hinner, integral_const_mul, hhandle C]
    rw [show 2 * (g + 1) = 2 * g + 2 by omega, pow_add]; field_simp [hd]

/-- **General compact-group iterated `g`-handle character identity:**
for any irreducible continuous representation `ρ` on `W`,
`iterHandleIntegralG μ g (fun X => χ(X * C)) = (1 / (dim W)^{2g}) * χ(C)`. -/
theorem iterHandleIntegralG_rep_char_mul {G W : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] [Nontrivial W]
    (μ : Measure G) [Measure.IsMulLeftInvariant μ] [IsProbabilityMeasure μ]
    (ρ : G →* Module.End ℂ W) (hρ : Continuous fun g => LinearMap.toContinuousLinearMap (ρ g))
    (hschur : ∀ P : Module.End ℂ W, (∀ g : G, P.comp (ρ g) = (ρ g).comp P) → ∃ c : ℂ, P = c • LinearMap.id)
    (g : ℕ) (C : G) :
    iterHandleIntegralG μ g (fun X => LinearMap.trace ℂ W (ρ (X * C))) =
      (1 / (Module.finrank ℂ W : ℂ) ^ (2 * g)) * LinearMap.trace ℂ W (ρ C) :=
  iterHandleIntegralG_class_comm_mul μ
    (χ := fun X => LinearMap.trace ℂ W (ρ X)) (d := (Module.finrank ℂ W : ℂ))
    (Nat.cast_ne_zero.mpr (Module.finrank_pos_iff.mpr inferInstance).ne')
    (fun X Y => by rw [map_mul ρ, map_mul ρ, LinearMap.trace_mul_comm])
    (compact_rep_char_comm_mul μ ρ hρ hschur) g C

/-! ### 4. General Compact-Group 2D Yang–Mills System (`CompactYM2DSystem`) -/

/-- Concrete spectral and harmonic-analysis data for continuum 2D heat-kernel Yang–Mills theory on
a compact topological group `(G, μ)` with countable irreducible representation spectrum `Λ`. -/
structure CompactYM2DSystem (G : Type*) (Λ : Type*)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [Countable Λ] [DecidableEq Λ] where
  μ : Measure G
  μ_prob : IsProbabilityMeasure μ
  μ_left : Measure.IsMulLeftInvariant μ
  μ_right : Measure.IsMulRightInvariant μ
  char : Λ → G → ℂ
  dim : Λ → ℕ
  casimir : Λ → ℝ
  dim_pos : ∀ l : Λ, 1 ≤ dim l
  casimir_nonneg : ∀ l : Λ, 0 ≤ casimir l
  char_cont : ∀ l : Λ, Continuous (char l)
  char_conj : ∀ (l : Λ) (U V : G), char l (V * U * V⁻¹) = char l U
  char_one : ∀ l : Λ, char l 1 = (dim l : ℂ)
  char_norm_le : ∀ (l : Λ) (U : G), ‖char l U‖ ≤ (dim l : ℝ)
  char_inv : ∀ (l : Λ) (U : G), char l U⁻¹ = star (char l U)
  char_conj_avg : ∀ (l : Λ) (B C : G),
    ∫ A : G, char l (A * B * A⁻¹ * C) ∂μ = (char l B / (dim l : ℂ)) * char l C
  char_conv : ∀ (l m : Λ) (U : G),
    ∫ V : G, char l (U * V⁻¹) * char m V ∂μ =
      if l = m then (1 / (dim l : ℂ)) * char l U else 0
  heat_summable : ∀ t : ℝ, 0 < t → Summable (fun l : Λ => (dim l : ℝ) ^ 2 * Real.exp (-t * casimir l))

section SystemBase

variable {G Λ : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [Countable Λ] [DecidableEq Λ]

lemma CompactYM2DSystem.dim_ne_zero (S : CompactYM2DSystem G Λ) (l : Λ) : (S.dim l : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (by have := S.dim_pos l; omega)

lemma CompactYM2DSystem.char_mul_comm (S : CompactYM2DSystem G Λ) (l : Λ) (X Y : G) :
    S.char l (X * Y) = S.char l (Y * X) := by
  have h := S.char_conj l (X * Y) X⁻¹
  rw [show X⁻¹ * (X * Y) * X⁻¹⁻¹ = Y * X by group] at h; exact h.symm

lemma CompactYM2DSystem.char_orthog_star_left (S : CompactYM2DSystem G Λ) (l m : Λ) :
    ∫ V : G, star (S.char l V) * S.char m V ∂S.μ = if l = m then 1 else 0 := by
  have h := S.char_conv l m 1
  simp_rw [one_mul, S.char_inv] at h
  rw [h, S.char_one]
  split_ifs with hlm
  · exact one_div_mul_cancel (S.dim_ne_zero l)
  · rfl

lemma CompactYM2DSystem.char_orthog_star_right (S : CompactYM2DSystem G Λ) (l m : Λ) :
    ∫ V : G, S.char l V * star (S.char m V) ∂S.μ = if l = m then 1 else 0 := by
  simp_rw [mul_comm (S.char l _)]
  rw [S.char_orthog_star_left m l]; split_ifs with h1 h2 <;> simp_all

lemma CompactYM2DSystem.char_comm_mul (S : CompactYM2DSystem G Λ) (l : Λ) (C : G) :
    ∫ A : G, (∫ B : G, S.char l (A * B * A⁻¹ * B⁻¹ * C) ∂S.μ) ∂S.μ =
      (1 / (S.dim l : ℂ) ^ 2) * S.char l C := by
  have := S.μ_prob
  have hswap : ∫ A : G, (∫ B : G, S.char l (A * B * A⁻¹ * B⁻¹ * C) ∂S.μ) ∂S.μ =
      ∫ B : G, (∫ A : G, S.char l (A * B * A⁻¹ * (B⁻¹ * C)) ∂S.μ) ∂S.μ := by
    simp_rw [show ∀ A B : G, A * B * A⁻¹ * B⁻¹ * C = A * B * A⁻¹ * (B⁻¹ * C) from fun _ _ => by group]
    exact integral_integral_swap (((S.char_cont l).comp
      (((continuous_fst.mul continuous_snd).mul continuous_fst.inv).mul
        (continuous_snd.inv.mul continuous_const))).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
  rw [hswap]
  simp_rw [S.char_conj_avg l]
  have hrew : (fun B : G => (S.char l B / (S.dim l : ℂ)) * S.char l (B⁻¹ * C)) =
      fun B => (1 / (S.dim l : ℂ)) * (S.char l (C * B⁻¹) * S.char l B) := funext fun B => by
    rw [S.char_mul_comm l B⁻¹ C]; ring
  rw [hrew, integral_const_mul, S.char_conv l l C, if_pos rfl]; ring

theorem CompactYM2DSystem.iterHandleIntegralG_char_mul (S : CompactYM2DSystem G Λ)
    (g : ℕ) (l : Λ) (C : G) :
    iterHandleIntegralG S.μ g (fun W => S.char l (W * C)) =
      (1 / (S.dim l : ℂ) ^ (2 * g)) * S.char l C :=
  iterHandleIntegralG_class_comm_mul S.μ (S.dim_ne_zero l) (S.char_mul_comm l) (S.char_comm_mul l) g C

theorem CompactYM2DSystem.iterHandleIntegralG_char (S : CompactYM2DSystem G Λ) (g : ℕ) (l : Λ) :
    iterHandleIntegralG S.μ g (S.char l) = (1 / (S.dim l : ℂ) ^ (2 * g)) * (S.dim l : ℂ) := by
  simpa [mul_one, S.char_one] using S.iterHandleIntegralG_char_mul g l 1

end SystemBase

end
end EverythingIsALie.Bridge.YangMills2DCompactGroup
