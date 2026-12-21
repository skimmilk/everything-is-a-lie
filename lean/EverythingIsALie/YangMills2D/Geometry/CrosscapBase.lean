/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Continuum.CompactGroupHeatKernel
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# General Compact-Group Frobenius–Schur Indicator, Crosscap Gluing, and Non-Orientable 2D Yang–Mills

Establishes the general compact topological group `(G, μ)` harmonic-analysis foundation for
continuum 2D Yang–Mills theory on arbitrary closed non-orientable surfaces `N_k = #^k ℝℙ²`
of Euler characteristic `χ(N_k) = 2 - k`:

1. **Frobenius–Schur Indicator, Exact Crosscap Gluing, and Trichotomy:**
   - `frobeniusSchurInd μ ρ := ∫ U, Tr(ρ (U * U)) ∂μ`,
   - exact crosscap Schur gluing integral `compact_rep_char_sq_mul`:
     `∫ U, Tr(ρ (U * U * C)) ∂μ = (frobeniusSchurInd μ ρ / dim W) * Tr(ρ C)`,
   - complete Frobenius–Schur trichotomy (`frobeniusSchurInd_trichotomy`):
     `frobeniusSchurInd μ ρ ∈ {-1, 0, 1}`, real (`star = self`), and vanishes if and only if
     `ρ` is not self-dual (`∃ g, Tr(ρ g) ≠ star (Tr(ρ g))`).
2. **Iterated `k`-Crosscap Integration:**
   - `crosscapWordG k U := U_0² * U_1² * … * U_{k-1}²` and `iterCrosscapIntegralG μ k f`,
   - product-measure equivalence `iterCrosscapIntegralG_eq_pi_integral` and exact character
     evaluation `iterCrosscapIntegralG_rep_char_mul`.
3. **General Compact-Group Non-Orientable Migdal–Witten Formula (`CrosscapYM2DSystem`, `nonOrientableZ`):**
   - `hasSum_nonOrientableZ`:
     `nonOrientableZ S k A = ∑' lam, (fsInd S lam)^k * (dim lam)^{2 - k} * exp(-A * C₂(lam))`,
   - exact finite-subdivision invariance `nonOrientableZ_subdivision_invariant` on `N_k`,
   - exact Klein-bottle polygon equivalence `nonOrientableZ_klein_eq_commutator`:
     `∫ A, ∫ B, K_A(A B A⁻¹ B) dμ(B) dμ(A) = nonOrientableZ S 2 A`.
-/

namespace EverythingIsALie.YangMills2D.NonOrientable
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix Real ENNReal BigOperators
open MeasureTheory EverythingIsALie.Lie EverythingIsALie.CompactLie.LieGeneralHaar
open EverythingIsALie.YangMills2D.CompactGroup
noncomputable section

/-! ### 1. Frobenius–Schur Indicator, Exact Crosscap Gluing, and Trichotomy -/

/-- Frobenius–Schur indicator `ν(ρ) = ∫_G Tr(ρ(U²)) dμ(U)` of a finite-dimensional complex
representation `ρ : G →* Module.End ℂ W` with respect to Haar probability measure `μ`. -/
def frobeniusSchurInd {G W : Type*} [Group G] [MeasurableSpace G]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (μ : Measure G) (ρ : G →* Module.End ℂ W) : ℂ :=
  ∫ U : G, LinearMap.trace ℂ W (ρ (U * U)) ∂μ

/-- **Exact Compact-Group Crosscap Gluing Integral:**
for any finite-dimensional nontrivial continuous complex representation `ρ` satisfying Schur's
lemma on a compact group `(G, μ)` with bi-invariant Haar probability measure `μ`,
`∫ U, Tr(ρ(U * U * C)) dμ(U) = (frobeniusSchurInd μ ρ / dim W) * Tr(ρ C)`. -/
theorem compact_rep_char_sq_mul {G W : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] [Nontrivial W]
    (μ : Measure G) [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    [IsProbabilityMeasure μ]
    (ρ : G →* Module.End ℂ W) (hρ : Continuous fun g => LinearMap.toContinuousLinearMap (ρ g))
    (hschur : ∀ P : Module.End ℂ W, (∀ g : G, P.comp (ρ g) = (ρ g).comp P) → ∃ c : ℂ, P = c • LinearMap.id)
    (C : G) :
    ∫ U : G, LinearMap.trace ℂ W (ρ (U * U * C)) ∂μ =
      (frobeniusSchurInd μ ρ / (Module.finrank ℂ W : ℂ)) * LinearMap.trace ℂ W (ρ C) := by
  let F : G → (W →L[ℂ] W) := fun U => LinearMap.toContinuousLinearMap (ρ (U * U))
  have hInt : Integrable F μ :=
    (hρ.comp (continuous_id.mul continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  set T : W →L[ℂ] W := ∫ U : G, F U ∂μ
  have hcomm : ∀ g : G, T.toLinearMap.comp (ρ g) = (ρ g).comp T.toLinearMap := fun g => by
    let Φ : (W →L[ℂ] W) →L[ℂ] (W →L[ℂ] W) :=
      ((ContinuousLinearMap.compL ℂ W W W) (LinearMap.toContinuousLinearMap (ρ g))).comp
        (((ContinuousLinearMap.compL ℂ W W W).flip) (LinearMap.toContinuousLinearMap (ρ g⁻¹)))
    have hΦ_eq (U : G) : Φ (F U) = F (g * U * g⁻¹) := ContinuousLinearMap.ext fun v => by
      change ρ g (ρ (U * U) (ρ g⁻¹ v)) = ρ ((g * U * g⁻¹) * (g * U * g⁻¹)) v
      rw [show (g * U * g⁻¹) * (g * U * g⁻¹) = g * (U * U) * g⁻¹ by group]
      simp only [map_mul, Module.End.mul_apply]
    have hinv : Φ T = T := by
      rw [← Φ.integral_comp_comm hInt, show (fun U => Φ (F U)) = fun U => F (g * (U * g⁻¹)) from
          funext fun U => by rw [hΦ_eq U, mul_assoc],
        integral_mul_right_eq_self (fun U => F (g * U)) g⁻¹, integral_mul_left_eq_self F g]
    refine LinearMap.ext fun v => ?_
    have hv := congrArg (fun X : W →L[ℂ] W => X (ρ g v)) hinv
    change ρ g (T (ρ g⁻¹ (ρ g v))) = T (ρ g v) at hv
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at hv
    exact hv.symm
  obtain ⟨c, hc⟩ := hschur T.toLinearMap hcomm
  let trL : (W →L[ℂ] W) →L[ℂ] ℂ :=
    LinearMap.toContinuousLinearMap ((LinearMap.trace ℂ W).comp (ContinuousLinearMap.coeLM ℂ))
  have htrT : LinearMap.trace ℂ W T.toLinearMap = frobeniusSchurInd μ ρ :=
    (trL.integral_comp_comm hInt).symm
  have hd_ne : (Module.finrank ℂ W : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Module.finrank_pos_iff.mpr inferInstance).ne'
  rw [hc, map_smul, LinearMap.trace_id, smul_eq_mul] at htrT
  have hc_eq : c = frobeniusSchurInd μ ρ / (Module.finrank ℂ W : ℂ) := eq_div_of_mul_eq hd_ne htrT
  let Ψ : (W →L[ℂ] W) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun X => LinearMap.trace ℂ W (X.toLinearMap.comp (ρ C))
      map_add' := fun X Y => by simp [LinearMap.add_comp, map_add]
      map_smul' := fun a X => by simp [LinearMap.smul_comp, map_smul] }
  have hΨ := Ψ.integral_comp_comm hInt
  have hlhs : (fun U : G => Ψ (F U)) = fun U => LinearMap.trace ℂ W (ρ (U * U * C)) := funext fun U => by
    change LinearMap.trace ℂ W (ρ (U * U) * ρ C) = _; rw [← map_mul]
  rw [hlhs] at hΨ
  rw [hΨ]
  change LinearMap.trace ℂ W (T.toLinearMap.comp (ρ C)) = _
  rw [hc, hc_eq, LinearMap.smul_comp, LinearMap.id_comp, map_smul, smul_eq_mul]

private lemma matrix_frobeniusSchur_trichotomy {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [Measure.IsMulLeftInvariant μ] [IsProbabilityMeasure μ]
    (d : ℕ) (hd_pos : 0 < d) (M : G → Matrix (Fin d) (Fin d) ℂ)
    (hM_cont : Continuous M) (hM_one : M 1 = 1) (hM_mul : ∀ g h, M (g * h) = M g * M h)
    (hM_unit : ∀ g, (M g)ᴴ * M g = 1)
    (hM_schur : ∀ P : Matrix (Fin d) (Fin d) ℂ, (∀ g, P * M g = M g * P) → ∃ c : ℂ, P = c • 1)
    (hconv1 : ∫ g : G, (M g⁻¹).trace * (M g).trace ∂μ = 1) :
    let ν : ℂ := ∫ g : G, (M (g * g)).trace ∂μ
    (ν = 1 ∨ ν = -1 ∨ ν = 0) ∧
    (ν = 0 ↔ ∃ g : G, (M g).trace ≠ star (M g).trace) ∧
    star ν = ν := by
  intro ν
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hM_inv (g : G) : M g⁻¹ = (M g)ᴴ := by
    calc M g⁻¹ = 1 * M g⁻¹ := (Matrix.one_mul _).symm
      _ = ((M g)ᴴ * M g) * M g⁻¹ := by rw [hM_unit g]
      _ = (M g)ᴴ * (M g * M g⁻¹) := Matrix.mul_assoc _ _ _
      _ = (M g)ᴴ := by rw [← hM_mul, mul_inv_cancel, hM_one, Matrix.mul_one]
  let Mc : G → Matrix (Fin d) (Fin d) ℂ := fun g => (M g).map (starRingEnd ℂ)
  have hT_eq_Mc (g : G) : (M g)ᵀ = Mc g⁻¹ := by ext i j; simp [Mc, hM_inv, Matrix.conjTranspose_apply]
  have hMc_mul_T (g : G) : Mc g * (M g)ᵀ = 1 := by
    rw [hT_eq_Mc, ← Matrix.map_mul, ← hM_mul, mul_inv_cancel, hM_one,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hT_mul_Mc (g : G) : (M g)ᵀ * Mc g = 1 := by
    rw [hT_eq_Mc, ← Matrix.map_mul, ← hM_mul, inv_mul_cancel, hM_one,
      Matrix.map_one _ (map_zero _) (map_one _)]
  have hMc_schur (P : Matrix (Fin d) (Fin d) ℂ) (hP : ∀ g, P * Mc g = Mc g * P) : ∃ c : ℂ, P = c • 1 := by
    obtain ⟨c, hc⟩ := hM_schur (P.map (starRingEnd ℂ)) fun g => by
      have h := congrArg (Matrix.map · (starRingEnd ℂ)) (hP g)
      have hMg : (Mc g).map (starRingEnd ℂ) = M g := by ext i j; simp [Mc]
      simpa only [Matrix.map_mul, hMg] using h
    refine ⟨star c, ?_⟩
    have h := congrArg (Matrix.map · (starRingEnd ℂ)) hc
    ext i j
    have hij := congrFun (congrFun h i) j
    by_cases h' : i = j <;> simpa [h', Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply] using hij
  let B : Matrix (Fin d) (Fin d) ℂ → Matrix (Fin d) (Fin d) ℂ := fun A =>
    Matrix.of fun r s => ∫ g : G, (M g * A * (M g)ᵀ) r s ∂μ
  have hM_entry_cont (r s : Fin d) : Continuous (fun g : G => M g r s) :=
    (continuous_apply s).comp ((continuous_apply r).comp hM_cont)
  have hB_entry_int (A : Matrix (Fin d) (Fin d) ℂ) (r s : Fin d) :
      Integrable (fun g : G => (M g * A * (M g)ᵀ) r s) μ := by
    have hT : Continuous (fun g : G => (M g)ᵀ) :=
      continuous_pi fun i => continuous_pi fun j => hM_entry_cont j i
    exact ((continuous_apply s).comp ((continuous_apply r).comp
      ((hM_cont.mul continuous_const).mul hT))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hB_intertwine (A : Matrix (Fin d) (Fin d) ℂ) (h : G) : M h * B A = B A * Mc h := by
    have hinv : M h * B A * (M h)ᵀ = B A := by
      ext r s
      change ∑ b : Fin d, (∑ a : Fin d, M h r a * ∫ g : G, (M g * A * (M g)ᵀ) a b ∂μ) * M h s b =
        ∫ g : G, (M g * A * (M g)ᵀ) r s ∂μ
      simp_rw [← integral_const_mul, ← integral_finsetSum _ fun a _ => (hB_entry_int A a _).const_mul _,
        ← integral_mul_const, ← integral_finsetSum _ fun b _ =>
          (integrable_finsetSum _ fun a _ => (hB_entry_int A a b).const_mul _).mul_const _]
      have hrew : (fun g : G => ∑ b : Fin d, (∑ a : Fin d, M h r a * (M g * A * (M g)ᵀ) a b) * M h s b) =
          fun g => (M (h * g) * A * (M (h * g))ᵀ) r s := funext fun g => by
        rw [hM_mul, Matrix.transpose_mul]
        change (M h * (M g * A * (M g)ᵀ) * (M h)ᵀ) r s = _
        simp only [Matrix.mul_assoc]
      rw [hrew, integral_mul_left_eq_self (fun g => (M g * A * (M g)ᵀ) r s) h]
    calc M h * B A = M h * B A * ((M h)ᵀ * Mc h) := by rw [hT_mul_Mc, Matrix.mul_one]
      _ = (M h * B A * (M h)ᵀ) * Mc h := by simp only [Matrix.mul_assoc]
      _ = B A * Mc h := by rw [hinv]
  have hsingle_entry (i j r s : Fin d) (g : G) :
      (M g * Matrix.single i j (1 : ℂ) * (M g)ᵀ) r s = M g r i * M g s j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.single, Matrix.of_apply]
    rw [Finset.sum_eq_single j (fun b _ hb => by
        have : ∑ a : Fin d, M g r a * (if i = a ∧ j = b then (1 : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun a _ => by simp [hb.symm]
        rw [this, zero_mul]) (fun h => (h (Finset.mem_univ _)).elim)]
    rw [Finset.sum_eq_single i (fun a _ ha => by simp [ha.symm]) (fun h => (h (Finset.mem_univ _)).elim)]
    simp
  have hfs_eq : ν = ∑ i : Fin d, ∑ j : Fin d, B (Matrix.single i j 1) j i := by
    simp_rw [show ∀ i j : Fin d, B (Matrix.single i j 1) j i = ∫ g : G, M g j i * M g i j ∂μ from
      fun i j => integral_congr_ae (Filter.Eventually.of_forall fun g => hsingle_entry i j j i g)]
    have hint_ij (i j : Fin d) : Integrable (fun g : G => M g j i * M g i j) μ :=
      ((hM_entry_cont j i).mul (hM_entry_cont i j)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp_rw [← integral_finsetSum _ fun j _ => hint_ij _ j]
    rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_ij i j]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    dsimp only; rw [hM_mul, Matrix.trace, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => by simp [Matrix.diag_apply, Matrix.mul_apply]
  have htr_sq_eq : ∫ g : G, (M g).trace * (M g).trace ∂μ =
      ∑ i : Fin d, ∑ j : Fin d, B (Matrix.single i j 1) i j := by
    simp_rw [show ∀ i j : Fin d, B (Matrix.single i j 1) i j = ∫ g : G, M g i i * M g j j ∂μ from
      fun i j => integral_congr_ae (Filter.Eventually.of_forall fun g => hsingle_entry i j i j g)]
    have hint_ij (i j : Fin d) : Integrable (fun g : G => M g i i * M g j j) μ :=
      ((hM_entry_cont i i).mul (hM_entry_cont j j)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    simp_rw [← integral_finsetSum _ fun j _ => hint_ij _ j]
    rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_ij i j]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    dsimp only; rw [Matrix.trace, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; rfl
  by_cases hJ : ∃ J : Matrix (Fin d) (Fin d) ℂ, J ≠ 0 ∧ ∀ g, M g * J = J * Mc g
  · obtain ⟨J, hJ_ne, hJ_comm⟩ := hJ
    have hJh_comm (g : G) : Jᴴ * M g = Mc g * Jᴴ := by
      have h1 := congrArg Matrix.conjTranspose (hJ_comm g⁻¹)
      have hMc_h : (Mc g⁻¹)ᴴ = Mc g := by ext i j; simp [Mc, hM_inv, Matrix.conjTranspose_apply]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hM_inv, Matrix.conjTranspose_conjTranspose, hMc_h] at h1
      exact h1
    obtain ⟨c, hc⟩ := hMc_schur (Jᴴ * J) fun g => by
      rw [Matrix.mul_assoc, ← hJ_comm, ← Matrix.mul_assoc, hJh_comm, Matrix.mul_assoc]
    obtain ⟨c', hc'⟩ := hM_schur (J * Jᴴ) fun g => by
      rw [Matrix.mul_assoc, hJh_comm, ← Matrix.mul_assoc, ← hJ_comm, Matrix.mul_assoc]
    have hc_ne : c ≠ 0 := by
      intro hc0; apply hJ_ne; ext i j
      have hjj : (Jᴴ * J) j j = 0 := by rw [hc, hc0, zero_smul]; rfl
      have hre : (∑ k : Fin d, ‖J k j‖ ^ 2 : ℝ) = 0 := by
        have h := congrArg Complex.re hjj
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.zero_re] at h
        simpa only [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] using h
      have hle : ‖J i j‖ ^ 2 ≤ ∑ k : Fin d, ‖J k j‖ ^ 2 :=
        Finset.single_le_sum (f := fun k : Fin d => ‖J k j‖ ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (J i j)])
    have hcc' : c' = c := by
      have h1 : (c' - c) • J = 0 := by
        rw [sub_smul, show c' • J = (c' • (1 : Matrix (Fin d) (Fin d) ℂ)) * J by simp, ← hc',
          Matrix.mul_assoc, hc, Matrix.mul_smul, Matrix.mul_one, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hJ_ne)
    let Jinv : Matrix (Fin d) (Fin d) ℂ := c⁻¹ • Jᴴ
    have hJinv_J : Jinv * J = 1 := by simp [Jinv, hc, smul_smul, inv_mul_cancel₀ hc_ne]
    have hJ_Jinv : J * Jinv = 1 := by simp [Jinv, hc', hcc', smul_smul, inv_mul_cancel₀ hc_ne]
    have hJinv_comm (g : G) : Jinv * M g = Mc g * Jinv := by simp [Jinv, hJh_comm]
    have hself_dual (g : G) : (M g).trace = star (M g).trace := by
      have htr_c : (Mc g).trace = star (M g).trace := by simp [Mc, Matrix.trace]
      rw [← htr_c, show Mc g = Jinv * M g * J by rw [hJinv_comm, Matrix.mul_assoc, hJinv_J, Matrix.mul_one],
        Matrix.trace_mul_cycle, hJ_Jinv, Matrix.one_mul]
    have hJT_comm (g : G) : M g * Jᵀ = Jᵀ * Mc g := by
      have h1 : M g * J * (M g)ᵀ = J := by rw [hJ_comm, Matrix.mul_assoc, hMc_mul_T, Matrix.mul_one]
      have h2 := congrArg Matrix.transpose h1
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc] at h2
      calc M g * Jᵀ = M g * Jᵀ * ((M g)ᵀ * Mc g) := by rw [hT_mul_Mc, Matrix.mul_one]
        _ = (M g * (Jᵀ * (M g)ᵀ)) * Mc g := by simp only [Matrix.mul_assoc]
        _ = Jᵀ * Mc g := by rw [h2]
    obtain ⟨ε, hε⟩ := hMc_schur (Jinv * Jᵀ) fun g => by
      rw [Matrix.mul_assoc, ← hJT_comm, ← Matrix.mul_assoc, hJinv_comm, Matrix.mul_assoc]
    have hJT_eq : Jᵀ = ε • J := by
      calc Jᵀ = (J * Jinv) * Jᵀ := by rw [hJ_Jinv, Matrix.one_mul]
        _ = J * (Jinv * Jᵀ) := Matrix.mul_assoc _ _ _
        _ = ε • J := by rw [hε, Matrix.mul_smul, Matrix.mul_one]
    have hε_sq : ε = 1 ∨ ε = -1 := by
      have h1 : (ε * ε - 1) • J = 0 := by
        have hTT := congrArg Matrix.transpose hJT_eq
        rw [Matrix.transpose_transpose, Matrix.transpose_smul, hJT_eq, smul_smul] at hTT
        rw [sub_smul, one_smul, ← hTT, sub_self]
      have h2 : (ε - 1) * (ε + 1) = 0 := by
        have := (smul_eq_zero.mp h1).resolve_right hJ_ne; linear_combination this
      rcases mul_eq_zero.mp h2 with h | h
      · left; linear_combination h
      · right; linear_combination h
    have hB_eval (A : Matrix (Fin d) (Fin d) ℂ) : B A = ((Jinv * A).trace / (d : ℂ)) • J := by
      obtain ⟨a, ha⟩ := hMc_schur (Jinv * B A) fun g => by
        rw [Matrix.mul_assoc, ← hB_intertwine, ← Matrix.mul_assoc, hJinv_comm, Matrix.mul_assoc]
      have htrB : (Jinv * B A).trace = (Jinv * A).trace := by
        change ∑ i : Fin d, ∑ k : Fin d, Jinv i k * ∫ g : G, (M g * A * (M g)ᵀ) k i ∂μ = _
        have hinner (i : Fin d) :
            ∑ k : Fin d, Jinv i k * ∫ g : G, (M g * A * (M g)ᵀ) k i ∂μ =
              ∫ g : G, ∑ k : Fin d, Jinv i k * (M g * A * (M g)ᵀ) k i ∂μ := by
          simp_rw [← integral_const_mul]
          exact (integral_finsetSum _ fun k _ => (hB_entry_int A k i).const_mul _).symm
        simp_rw [hinner]
        have houter := (integral_finsetSum (s := (Finset.univ : Finset (Fin d)))
          (f := fun i g => ∑ k : Fin d, Jinv i k * (M g * A * (M g)ᵀ) k i)
          (fun i _ => integrable_finsetSum _ fun k _ => (hB_entry_int A k i).const_mul _)).symm
        rw [houter]
        have hconst : (fun g : G => ∑ i : Fin d, ∑ k : Fin d, Jinv i k * (M g * A * (M g)ᵀ) k i) =
            fun _ => (Jinv * A).trace := funext fun g => by
          change (Jinv * (M g * A * (M g)ᵀ)).trace = _
          rw [show Jinv * (M g * A * (M g)ᵀ) = (Jinv * M g * A) * (M g)ᵀ by simp only [Matrix.mul_assoc],
            Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
            Matrix.mul_assoc (M g)ᵀ Jinv (M g), hJinv_comm, ← Matrix.mul_assoc (M g)ᵀ (Mc g) Jinv,
            hT_mul_Mc, Matrix.one_mul]
        rw [hconst, integral_const, probReal_univ, one_smul]
      rw [ha, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul] at htrB
      have ha_eq : a = (Jinv * A).trace / (d : ℂ) := eq_div_of_mul_eq hd_ne htrB
      calc B A = (J * Jinv) * B A := by rw [hJ_Jinv, Matrix.one_mul]
        _ = J * (Jinv * B A) := Matrix.mul_assoc _ _ _
        _ = ((Jinv * A).trace / (d : ℂ)) • J := by rw [ha, ha_eq, Matrix.mul_smul, Matrix.mul_one]
    have hfs_val : ν = ε := by
      rw [hfs_eq]
      have hterm (i j : Fin d) : B (Matrix.single i j 1) j i = (ε / (d : ℂ)) * (Jinv j i * J i j) := by
        rw [hB_eval, Matrix.smul_apply, smul_eq_mul]
        have htr_s : (Jinv * Matrix.single i j (1 : ℂ)).trace = Jinv j i := by
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single, Matrix.of_apply]
          rw [Finset.sum_eq_single j (fun r _ hr => Finset.sum_eq_zero fun k _ => by simp [hr.symm])
            (fun h => (h (Finset.mem_univ _)).elim)]
          rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk.symm]) (fun h => (h (Finset.mem_univ _)).elim)]
          simp
        have hJ_ji : J j i = ε * J i j := by
          have := congrFun (congrFun hJT_eq i) j; simpa [Matrix.transpose_apply] using this
        rw [htr_s, hJ_ji]; ring
      simp_rw [hterm, ← Finset.mul_sum]
      have hsum : ∑ i : Fin d, ∑ j : Fin d, Jinv j i * J i j = (d : ℂ) := by
        rw [Finset.sum_comm]
        have : ∑ j : Fin d, ∑ i : Fin d, Jinv j i * J i j = (Jinv * J).trace := by
          simp [Matrix.trace, Matrix.mul_apply]
        rw [this, hJinv_J, Matrix.trace_one, Fintype.card_fin]
      rw [hsum, div_mul_cancel₀ _ hd_ne]
    refine ⟨?_, ⟨fun h0 => by rw [hfs_val] at h0; rcases hε_sq with rfl | rfl <;> norm_num at h0,
      fun ⟨g, hg⟩ => absurd (hself_dual g) hg⟩, ?_⟩
    · rcases hε_sq with h | h <;> rw [hfs_val, h]
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rcases hε_sq with h | h <;> rw [hfs_val, h] <;> simp
  · push Not at hJ
    have hB0 (A : Matrix (Fin d) (Fin d) ℂ) : B A = 0 := by
      by_contra hne; obtain ⟨g, hg⟩ := hJ (B A) hne; exact hg (hB_intertwine A g)
    have hfs0 : ν = 0 := by rw [hfs_eq]; simp [hB0]
    have htr_sq0 : ∫ g : G, (M g).trace * (M g).trace ∂μ = 0 := by rw [htr_sq_eq]; simp [hB0]
    have hnot_sd : ∃ g : G, (M g).trace ≠ star (M g).trace := by
      by_contra hsd; push Not at hsd
      have hrew : (fun g : G => (M g⁻¹).trace * (M g).trace) = fun g => (M g).trace * (M g).trace :=
        funext fun g => by rw [hM_inv, Matrix.trace_conjTranspose, ← hsd g]
      rw [hrew, htr_sq0] at hconv1; exact zero_ne_one hconv1
    exact ⟨Or.inr (Or.inr hfs0), ⟨fun _ => hnot_sd, fun _ => hfs0⟩, by rw [hfs0, star_zero]⟩

/-- **Complete Compact-Group Frobenius–Schur Trichotomy Theorem:**
for any finite-dimensional nontrivial continuous unitary representation `ρ` satisfying Schur's
lemma on a compact group `(G, μ)` with Haar probability measure `μ`:
1. `frobeniusSchurInd μ ρ ∈ {1, -1, 0}` (real, pseudoreal, or complex),
2. `frobeniusSchurInd μ ρ = 0` if and only if `ρ` is not self-dual (`∃ g, Tr(ρ g) ≠ star (Tr(ρ g))`),
3. `star (frobeniusSchurInd μ ρ) = frobeniusSchurInd μ ρ`. -/
theorem frobeniusSchurInd_trichotomy {G W : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] [Nontrivial W]
    (μ : Measure G) [Measure.IsMulLeftInvariant μ] [IsProbabilityMeasure μ]
    (ρ : G →* Module.End ℂ W) (hρ : Continuous fun g => LinearMap.toContinuousLinearMap (ρ g))
    (hunit : ∀ g (u v : W), inner ℂ (ρ g u) (ρ g v) = inner ℂ u v)
    (hschur : ∀ P : Module.End ℂ W, (∀ g : G, P.comp (ρ g) = (ρ g).comp P) → ∃ c : ℂ, P = c • LinearMap.id) :
    (frobeniusSchurInd μ ρ = 1 ∨ frobeniusSchurInd μ ρ = -1 ∨ frobeniusSchurInd μ ρ = 0) ∧
    (frobeniusSchurInd μ ρ = 0 ↔ ∃ g : G, LinearMap.trace ℂ W (ρ g) ≠ star (LinearMap.trace ℂ W (ρ g))) ∧
    star (frobeniusSchurInd μ ρ) = frobeniusSchurInd μ ρ := by
  let b := stdOrthonormalBasis ℂ W
  let M : G → Matrix (Fin (Module.finrank ℂ W)) (Fin (Module.finrank ℂ W)) ℂ :=
    fun g => LinearMap.toMatrix b.toBasis b.toBasis (ρ g)
  have hM_entry (g : G) (k l : Fin (Module.finrank ℂ W)) : M g k l = inner ℂ (b k) (ρ g (b l)) := by
    dsimp only [M]; rw [LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply, b.coe_toBasis]
  have hM_cont : Continuous M := continuous_pi fun k => continuous_pi fun l => by
    simp_rw [hM_entry]
    exact continuous_const.inner ((ContinuousLinearMap.apply ℂ W (b l)).continuous.comp hρ)
  have hM_tr (g : G) : (M g).trace = LinearMap.trace ℂ W (ρ g) :=
    (LinearMap.trace_eq_matrix_trace ℂ b.toBasis (ρ g)).symm
  have hd_pos : 0 < Module.finrank ℂ W := Module.finrank_pos_iff.mpr inferInstance
  have hd_ne : (Module.finrank ℂ W : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hres := matrix_frobeniusSchur_trichotomy μ (Module.finrank ℂ W) hd_pos M
    hM_cont (by simp [M]) (fun g h => by dsimp only [M]; rw [map_mul, LinearMap.toMatrix_mul])
    (fun g => by
      ext i j; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
      simp_rw [hM_entry, RCLike.star_def, inner_conj_symm]
      rw [b.sum_inner_mul_inner, hunit g (b i) (b j), orthonormal_iff_ite.mp b.orthonormal i j])
    (fun P hP => by
      let PL : Module.End ℂ W := (LinearMap.toMatrix b.toBasis b.toBasis).symm P
      have hPL : ∀ g, PL.comp (ρ g) = (ρ g).comp PL := fun g =>
        (LinearMap.toMatrix b.toBasis b.toBasis).injective <| by
          change LinearMap.toMatrix b.toBasis b.toBasis (PL * ρ g) = LinearMap.toMatrix b.toBasis b.toBasis (ρ g * PL)
          rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, LinearEquiv.apply_symm_apply]; exact hP g
      obtain ⟨c, hc⟩ := hschur PL hPL
      refine ⟨c, ?_⟩
      have h1 := congrArg (LinearMap.toMatrix b.toBasis b.toBasis) hc
      rwa [LinearEquiv.apply_symm_apply, map_smul, LinearMap.toMatrix_id] at h1)
    (by
      have hconv := compact_rep_char_conv_self μ ρ hρ hschur 1
      rw [map_one, show (1 : Module.End ℂ W) = LinearMap.id from rfl, LinearMap.trace_id,
        one_div_mul_cancel hd_ne] at hconv
      simpa only [hM_tr, one_mul] using hconv)
  simpa only [frobeniusSchurInd, hM_tr] using hres

/-! ### 2. Iterated `k`-Crosscap Word and Integration -/

/-- Ordered `k`-crosscap fundamental polygon boundary word `U_0² * U_1² * … * U_{k-1}²` for the
closed non-orientable surface `N_k = #^k ℝℙ²` (`χ = 2 - k`). -/
def crosscapWordG {G : Type*} [Group G] : (k : ℕ) → (Fin k → G) → G
  | 0, _ => 1
  | k + 1, U => (U 0 * U 0) * crosscapWordG k (fun i => U i.succ)

lemma continuous_crosscapWordG {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    ∀ k : ℕ, Continuous (crosscapWordG (G := G) k)
  | 0 => continuous_const
  | k + 1 =>
    ((continuous_apply 0).mul (continuous_apply 0)).mul
      ((continuous_crosscapWordG k).comp (continuous_pi fun i => continuous_apply i.succ))

/-- Iterated `k`-crosscap Haar integral of `f : G → ℂ` against a Borel probability measure `μ`. -/
def iterCrosscapIntegralG {G : Type*} [Group G] [MeasurableSpace G] (μ : Measure G) :
    (k : ℕ) → (G → ℂ) → ℂ
  | 0, f => f 1
  | k + 1, f => ∫ U : G, iterCrosscapIntegralG μ k (fun W => f (U * U * W)) ∂μ

/-- `iterCrosscapIntegralG μ k f` equals the product Haar integral of `f (crosscapWordG k U)`
over `G^k` for every continuous `f : G → ℂ`. -/
theorem iterCrosscapIntegralG_eq_pi_integral {G : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] (k : ℕ) :
    ∀ {f : G → ℂ}, Continuous f →
      iterCrosscapIntegralG μ k f =
        ∫ U : Fin k → G, f (crosscapWordG k U) ∂(Measure.pi fun _ : Fin k => μ) := by
  induction k with
  | zero => intro f _; simp [iterCrosscapIntegralG, crosscapWordG]
  | succ k ih =>
    intro f hf
    let e : (Fin (k + 1) → G) ≃ᵐ G × (Fin k → G) := MeasurableEquiv.piFinSuccAbove (fun _ => G) 0
    have he_mp : MeasurePreserving e (Measure.pi fun _ : Fin (k + 1) => μ)
        (μ.prod (Measure.pi fun _ : Fin k => μ)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => μ) 0
    let φ : G × (Fin k → G) → ℂ := fun q => f ((q.1 * q.1) * crosscapWordG k q.2)
    have hφ_cont : Continuous φ :=
      hf.comp ((continuous_fst.mul continuous_fst).mul ((continuous_crosscapWordG k).comp continuous_snd))
    have hrew : ∀ U : Fin (k + 1) → G, f (crosscapWordG (k + 1) U) = φ (e U) := fun _ => rfl
    simp_rw [hrew]
    rw [he_mp.integral_comp' φ,
      integral_prod φ (hφ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
    simp only [iterCrosscapIntegralG]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U0 => ?_)
    have hf' : Continuous (fun W : G => f (U0 * U0 * W)) := hf.comp (continuous_const.mul continuous_id)
    exact ih hf'

/-- Generic iterated `k`-crosscap integral for any class function satisfying the single-crosscap
gluing identity with Frobenius–Schur indicator `ν` and dimension `d`. -/
theorem iterCrosscapIntegralG_class_sq_mul {G : Type*} [Group G] [MeasurableSpace G]
    (μ : Measure G) {χ : G → ℂ} {ν d : ℂ}
    (hcomm : ∀ X Y : G, χ (X * Y) = χ (Y * X))
    (hcrosscap : ∀ C : G, ∫ U : G, χ (U * U * C) ∂μ = (ν / d) * χ C) (k : ℕ) :
    ∀ C : G, iterCrosscapIntegralG μ k (fun W => χ (W * C)) = (ν / d) ^ k * χ C := by
  induction k with
  | zero => intro C; simp [iterCrosscapIntegralG]
  | succ k ih =>
    intro C; simp only [iterCrosscapIntegralG]
    have hinner (U : G) :
        iterCrosscapIntegralG μ k (fun W => χ (U * U * W * C)) = (ν / d) ^ k * χ (U * U * C) := by
      have hrew : (fun W => χ (U * U * W * C)) = fun W => χ (W * (C * (U * U))) :=
        funext fun W => by rw [mul_assoc (U * U) W C, hcomm (U * U) (W * C), mul_assoc W C (U * U)]
      rw [hrew, ih (C * (U * U)), hcomm C (U * U)]
    simp_rw [hinner, integral_const_mul, hcrosscap C]; rw [pow_succ]; ring

/-- **General Compact-Group Iterated `k`-Crosscap Character Identity:**
for any irreducible continuous representation `ρ` on `W`,
`iterCrosscapIntegralG μ k (fun W => χ(W * C)) = (frobeniusSchurInd μ ρ / dim W)^k * χ(C)`. -/
theorem iterCrosscapIntegralG_rep_char_mul {G W : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] [Nontrivial W]
    (μ : Measure G) [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    [IsProbabilityMeasure μ]
    (ρ : G →* Module.End ℂ W) (hρ : Continuous fun g => LinearMap.toContinuousLinearMap (ρ g))
    (hschur : ∀ P : Module.End ℂ W, (∀ g : G, P.comp (ρ g) = (ρ g).comp P) → ∃ c : ℂ, P = c • LinearMap.id)
    (k : ℕ) (C : G) :
    iterCrosscapIntegralG μ k (fun X => LinearMap.trace ℂ W (ρ (X * C))) =
      (frobeniusSchurInd μ ρ / (Module.finrank ℂ W : ℂ)) ^ k * LinearMap.trace ℂ W (ρ C) :=
  iterCrosscapIntegralG_class_sq_mul μ (χ := fun X => LinearMap.trace ℂ W (ρ X))
    (fun X Y => by rw [map_mul ρ, map_mul ρ, LinearMap.trace_mul_comm])
    (compact_rep_char_sq_mul μ ρ hρ hschur) k C

/-! ### 3. General Compact-Group Non-Orientable Migdal–Witten Formula (`CrosscapYM2DSystem`) -/

/-- A `CompactYM2DSystem G Λ` equipped with the exact single-crosscap Schur gluing identity on
each irreducible character `char l`. -/
structure CrosscapYM2DSystem (G : Type*) (Λ : Type*)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [Countable Λ] [DecidableEq Λ] extends CompactYM2DSystem G Λ where
  char_sq_avg : ∀ (l : Λ) (C : G),
    ∫ U : G, char l (U * U * C) ∂μ = ((∫ U : G, char l (U * U) ∂μ) / (dim l : ℂ)) * char l C

section NonOrientableEngine

variable {G Λ : Type*}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [Countable Λ] [DecidableEq Λ]

/-- Frobenius–Schur indicator `ν_l = ∫_G χ_l(U²) dμ(U)` of representation `l : Λ` in `S`. -/
def fsInd (S : CrosscapYM2DSystem G Λ) (l : Λ) : ℂ :=
  ∫ U : G, S.char l (U * U) ∂S.μ

lemma CrosscapYM2DSystem.iterCrosscapIntegralG_char_mul (S : CrosscapYM2DSystem G Λ)
    (k : ℕ) (l : Λ) (C : G) :
    iterCrosscapIntegralG S.μ k (fun W => S.char l (W * C)) =
      (fsInd S l / (S.dim l : ℂ)) ^ k * S.char l C :=
  iterCrosscapIntegralG_class_sq_mul S.μ (S.toCompactYM2DSystem.char_mul_comm l) (S.char_sq_avg l) k C

lemma CrosscapYM2DSystem.iterCrosscapIntegralG_char (S : CrosscapYM2DSystem G Λ) (k : ℕ) (l : Λ) :
    iterCrosscapIntegralG S.μ k (S.char l) = (fsInd S l / (S.dim l : ℂ)) ^ k * (S.dim l : ℂ) := by
  simpa [mul_one, S.char_one] using S.iterCrosscapIntegralG_char_mul k l 1

/-- Exact general-`G` 2D continuum Yang–Mills partition function on the closed non-orientable
`k`-crosscap surface `N_k = #^k ℝℙ²` (`χ = 2 - k`) of area `A`. -/
def nonOrientableZ (S : CrosscapYM2DSystem G Λ) (k : ℕ) (A : ℝ) : ℂ :=
  iterCrosscapIntegralG S.μ k (heatKernelG S.toCompactYM2DSystem A)

/-- **General Compact-Group Non-Orientable Migdal–Witten Formula (Witten 1991, Rusakov 1990):**
for every `k : ℕ` and continuum area `A > 0`,
`nonOrientableZ S k A = ∑' lam, (fsInd S lam)^k * (S.dim lam)^{2 - k} * exp(-A * S.casimir lam)`. -/
theorem hasSum_nonOrientableZ (S : CrosscapYM2DSystem G Λ) (k : ℕ) {A : ℝ} (hA : 0 < A) :
    HasSum
      (fun lam : Λ => (fsInd S lam) ^ k * (S.dim lam : ℂ) ^ (2 - (k : ℤ)) * (Real.exp (-A * S.casimir lam) : ℂ))
      (nonOrientableZ S k A) := by
  have := S.μ_prob
  have hf : Continuous (heatKernelG S.toCompactYM2DSystem A) := continuous_heatKernelG S.toCompactYM2DSystem hA
  let μk : Measure (Fin k → G) := Measure.pi fun _ : Fin k => S.μ
  let F : Λ → G → ℂ := fun l U => (S.dim l : ℂ) * (Real.exp (-A * S.casimir l) : ℂ) * S.char l U
  have hF_cont : ∀ l : Λ, Continuous (F l) := fun l => continuous_const.mul (S.char_cont l)
  have hG_int : ∀ l : Λ, Integrable (fun U : Fin k → G => F l (crosscapWordG k U)) μk := fun l =>
    ((hF_cont l).comp (continuous_crosscapWordG k)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hhi := hasSum_integral_of_summable_integral_norm hG_int <|
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun l => by
      calc ∫ U, ‖F l (crosscapWordG k U)‖ ∂μk
          ≤ ∫ _U, (S.dim l : ℝ) ^ 2 * Real.exp (-A * S.casimir l) ∂μk :=
            integral_mono (hG_int l).norm (integrable_const _) fun U => by
              simp only [F, norm_mul, Complex.norm_natCast, Complex.norm_real,
                Real.norm_of_nonneg (Real.exp_pos _).le]
              exact (mul_le_mul_of_nonneg_left (S.char_norm_le l _) (by positivity)).trans_eq (by ring)
        _ = (S.dim l : ℝ) ^ 2 * Real.exp (-A * S.casimir l) := by simp [μk])
      (S.heat_summable A hA)
  rw [show (∫ U, ∑' l : Λ, F l (crosscapWordG k U) ∂μk) =
      ∫ U, heatKernelG S.toCompactYM2DSystem A (crosscapWordG k U) ∂μk from
    integral_congr_ae (Filter.Eventually.of_forall fun U => (hasSum_heatKernelG S.toCompactYM2DSystem hA _).tsum_eq),
    ← iterCrosscapIntegralG_eq_pi_integral S.μ k hf] at hhi
  refine hhi.congr_fun fun l => ?_
  rw [← iterCrosscapIntegralG_eq_pi_integral S.μ k (hF_cont l)]
  have hscale : iterCrosscapIntegralG S.μ k (F l) =
      ((S.dim l : ℂ) * (Real.exp (-A * S.casimir l) : ℂ)) * iterCrosscapIntegralG S.μ k (S.char l) := by
    rw [iterCrosscapIntegralG_eq_pi_integral S.μ k (hF_cont l),
      iterCrosscapIntegralG_eq_pi_integral S.μ k (S.char_cont l), ← integral_const_mul]
  rw [hscale, S.iterCrosscapIntegralG_char k l]
  have hd : (S.dim l : ℂ) ≠ 0 := S.toCompactYM2DSystem.dim_ne_zero l
  rw [zpow_sub₀ hd, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, zpow_natCast, div_pow]
  field_simp [hd]

/-- **Exact Subdivision / Triangulation Invariance on `N_k`:**
gluing any finite list of positive-area heat-kernel plaquettes on `N_k` yields
`nonOrientableZ S k (t₀ + ts.sum)`. -/
theorem nonOrientableZ_subdivision_invariant (S : CrosscapYM2DSystem G Λ) (k : ℕ)
    {t₀ : ℝ} {ts : List ℝ} (ht₀ : 0 < t₀) (hts : ∀ t ∈ ts, 0 < t) :
    iterCrosscapIntegralG S.μ k
        (convListG S.μ (heatKernelG S.toCompactYM2DSystem t₀) (ts.map (heatKernelG S.toCompactYM2DSystem))) =
      nonOrientableZ S k (t₀ + ts.sum) := by
  rw [show convListG S.μ (heatKernelG S.toCompactYM2DSystem t₀) (ts.map (heatKernelG S.toCompactYM2DSystem)) =
      heatKernelG S.toCompactYM2DSystem (t₀ + ts.sum) from
    funext fun U => convListG_heatKernelG S.toCompactYM2DSystem ht₀ hts U, nonOrientableZ]

/-- **Klein-Bottle Fundamental Polygon Equivalence (`A B A⁻¹ B = X² Y²`):**
under left-invariant Haar measure `μ`, the change of variables `Y = A⁻¹ B` identifies the
standard Klein-bottle relation `A B A⁻¹ B` with the 2-crosscap word `X² Y²`. -/
theorem iterCrosscapIntegralG_two_eq_klein {G : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] (μ : Measure G) [Measure.IsMulLeftInvariant μ] (f : G → ℂ) :
    ∫ A : G, (∫ B : G, f (A * B * A⁻¹ * B) ∂μ) ∂μ = iterCrosscapIntegralG μ 2 f := by
  simp only [iterCrosscapIntegralG, mul_one]
  refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
  dsimp only
  rw [← integral_mul_left_eq_self (μ := μ) (fun Y => f (A * A * (Y * Y))) A⁻¹]
  refine integral_congr_ae (Filter.Eventually.of_forall fun B => ?_)
  exact congrArg f (by group)

/-- **Exact Klein-Bottle Partition Function Identity:**
`∫ A, ∫ B, K_A(A B A⁻¹ B) dμ(B) dμ(A) = nonOrientableZ S 2 A`. -/
theorem nonOrientableZ_klein_eq_commutator (S : CrosscapYM2DSystem G Λ) (A : ℝ) :
    ∫ U : G, (∫ V : G, heatKernelG S.toCompactYM2DSystem A (U * V * U⁻¹ * V) ∂S.μ) ∂S.μ =
      nonOrientableZ S 2 A := by
  have := S.μ_left
  exact iterCrosscapIntegralG_two_eq_klein S.μ (heatKernelG S.toCompactYM2DSystem A)

end NonOrientableEngine

end
end EverythingIsALie.YangMills2D.NonOrientable
