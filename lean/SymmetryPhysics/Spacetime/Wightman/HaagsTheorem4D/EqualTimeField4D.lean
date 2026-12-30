/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.SchwartzKernel.WightmanDiffDistMaster
import SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder.StandardFreeScalarInstance

/-!
# Sharp-Time (`t = 0`) Scalar Field Interface, 3D Euclidean Subgroup, & Free Fock Vacuum Uniqueness

Provides the spatial test-function and sharp-time (`t = 0`) field infrastructure for 4D Haag's
theorem on top of `StandardWightmanField4D scalarSpinorRep H`:

1. **3D/1D Schwartz Test Functions & `E(3) = SU(2) ⋉ ℝ³ ↪ PoincareCover`:**
   Embeds spatial slices `embedT0 : (Fin 3 → ℝ) → Momentum`, proves that `SU2Subgroup` preserves
   time coordinates `sl2Act R.1 x 0 = x 0`, defines the induced 3D spatial rotation equivalence
   `rot3D R : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)` and 3D Euclidean test-function action
   `euclid3DTestAct`, and constructs `timeSpaceProd : TestFn1D → TestFn3D → TestFn4D` with exact
   `E(3)`-equivariance `poincareTestAct (euclid3DToPoincare R a) (timeSpaceProd χ f) =
   timeSpaceProd χ (euclid3DTestAct R a f)`.
2. **Normalized Compactly Supported 1D Time Mollifier (`timeBump1D`):**
   Explicit smooth real nonnegative compactly supported 1D bump supported in `[-r, r]` with unit
   integral `∫ t, timeBump1D hr t = 1`.
3. **Sharp-Time Scalar Field Interface (`EqualTimeScalarField4D`):**
   Packages a `ℂ`-linear sharp-time (`t = 0`) field `φ₀ : TestFn3D →ₗ[ℂ] (F.domain →ₗ[ℂ] F.domain)`
   satisfying exact 3D Euclidean covariance (`euclid3D_covariant`) and sharp-time `n`-point
   convergence (`sharp_time_tendsto`) recovering `equalTimeWightman` from `wightmanDist F` as
   `ε → 0⁺`. Note that existence of a sharp-time (`t = 0`) field is an explicit hypothesis that
   holds for the free massive scalar field (`m > 0`) but can fail for general interacting 4D
   Wightman fields.
4. **Spatial-Translation Vacuum Uniqueness on `BosonicFockHilbert m`:**
   Proves directly (`freeScalar_unique_spatial_translation_vacuum`) that for every `m > 0`,
   `bosonicFockVac m` is the unique `ℝ³`-spatial-translation-invariant vector in
   `BosonicFockHilbert m` up to scalar multiple, because on every `n ≥ 1`-particle sector
   `L²((ℝ³)^n, μ_m^{⊗n})` the zero total 3-momentum locus `p₁ + … + p_n = 0` has measure zero.
-/

namespace SymmetryPhysics.Spacetime.Wightman.HaagsTheorem4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
open MeasureTheory Filter Topology Metric Complex
open scoped Classical InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: 3D/1D Schwartz Test Functions & `E(3) ↪ PoincareCover` -/

/-- Smooth rapidly decaying 3D spatial test functions `𝓢(ℝ³, ℂ)`. -/
abbrev TestFn3D := SchwartzMap (Fin 3 → ℝ) ℂ

/-- Smooth rapidly decaying 1D time test functions `𝓢(ℝ, ℂ)`. -/
abbrev TestFn1D := SchwartzMap ℝ ℂ

/-- Embed a 3D spatial point into the `t = 0` hyperplane of 4D Minkowski space. -/
def embedT0 (a : Fin 3 → ℝ) : Momentum := Fin.cases 0 a

/-- Extract the 3D spatial coordinates `(x₁, x₂, x₃)` of a 4-vector `x`. -/
def spatialPart (x : Momentum) : Fin 3 → ℝ := fun i => x i.succ

@[simp] lemma embedT0_zero (a : Fin 3 → ℝ) : embedT0 a 0 = 0 := rfl
@[simp] lemma embedT0_succ (a : Fin 3 → ℝ) (i : Fin 3) : embedT0 a i.succ = a i := rfl
@[simp] lemma spatialPart_embedT0 (a : Fin 3 → ℝ) : spatialPart (embedT0 a) = a := rfl
@[simp] lemma embedT0_zero_vec : embedT0 0 = 0 := by ext μ; refine Fin.cases rfl (fun _ => rfl) μ
@[simp] lemma embedT0_add (a b : Fin 3 → ℝ) : embedT0 (a + b) = embedT0 a + embedT0 b := by
  ext μ; refine Fin.cases (by simp [embedT0]) (fun _ => rfl) μ
@[simp] lemma embedT0_neg (a : Fin 3 → ℝ) : embedT0 (-a) = -embedT0 a := by
  ext μ; refine Fin.cases (by simp [embedT0]) (fun _ => rfl) μ
@[simp] lemma embedT0_smul (c : ℝ) (a : Fin 3 → ℝ) : embedT0 (c • a) = c • embedT0 a := by
  ext μ; refine Fin.cases (by simp [embedT0]) (fun _ => rfl) μ
@[simp] lemma spatialPart_add (x y : Momentum) : spatialPart (x + y) = spatialPart x + spatialPart y := rfl
@[simp] lemma spatialPart_sub (x y : Momentum) : spatialPart (x - y) = spatialPart x - spatialPart y := rfl
@[simp] lemma spatialPart_smul (c : ℝ) (x : Momentum) : spatialPart (c • x) = c • spatialPart x := rfl

lemma momentum_decomp_time_space (x : Momentum) :
    x = x 0 • (![1, 0, 0, 0] : Momentum) + embedT0 (spatialPart x) := by
  ext μ; fin_cases μ <;> simp [embedT0] <;> rfl

/-- Continuous `ℝ`-linear splitting `Momentum ≃L[ℝ] ℝ × (Fin 3 → ℝ)`. -/
def timeSpaceEquiv : Momentum ≃L[ℝ] ℝ × (Fin 3 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (x 0, spatialPart x)
      invFun := fun p => Fin.cases p.1 p.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => by ext μ; refine Fin.cases rfl (fun _ => rfl) μ
      right_inv := fun p => Prod.ext rfl rfl }

/-- Embed the 3D Euclidean double cover `SU(2) ⋉ ℝ³` into `PoincareCover` as the `t = 0` subgroup. -/
def euclid3DToPoincare (R : SU2) (a : Fin 3 → ℝ) : PoincareCover := ⟨R.1, embedT0 a⟩

lemma sl2Act_su2_e0 (R : SU2) : sl2Act R.1 (![1, 0, 0, 0] : Momentum) = ![1, 0, 0, 0] :=
  (stabilizer_massive_eq_SU2 one_ne_zero R.1).mpr R.2

/-- Every spatial rotation `R ∈ SU(2)` preserves the time coordinate `x 0` of any 4-vector `x`. -/
lemma sl2Act_su2_time_eq (R : SU2) (x : Momentum) : sl2Act R.1 x 0 = x 0 := by
  have hdot : minkDot (sl2Act R.1 x) (![1, 0, 0, 0] : Momentum) =
      minkDot x (![1, 0, 0, 0] : Momentum) := by
    rw [minkDot_sl2Act_left, show R.1⁻¹ = (R⁻¹).1 from rfl, sl2Act_su2_e0 R⁻¹]
  simpa [minkDot] using hdot

lemma sl2Act_su2_embedT0 (R : SU2) (y : Fin 3 → ℝ) :
    sl2Act R.1 (embedT0 y) = embedT0 (spatialPart (sl2Act R.1 (embedT0 y))) := by
  ext μ; refine Fin.cases ?_ (fun _ => rfl) μ
  rw [sl2Act_su2_time_eq R (embedT0 y)]; rfl

/-- Spatial `SO(3)` rotation equivalence on `ℝ³` induced by `R ∈ SU(2)`. -/
def rot3D (R : SU2) : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => spatialPart (sl2Act R.1 (embedT0 y))
      invFun := fun y => spatialPart (sl2Act R⁻¹.1 (embedT0 y))
      map_add' := fun y₁ y₂ => by
        change spatialPart (sl2Act R.1 (embedT0 (y₁ + y₂))) = _
        rw [embedT0_add, sl2Act_add, spatialPart_add]
      map_smul' := fun c y => by
        change spatialPart (sl2Act R.1 (embedT0 (c • y))) = c • _
        rw [embedT0_smul, sl2Act_smul, spatialPart_smul]
      left_inv := fun y => by
        dsimp only
        rw [← sl2Act_su2_embedT0 R y]
        change spatialPart (sl2Act R.1⁻¹ (sl2Act R.1 (embedT0 y))) = y
        rw [← sl2Act_mul, inv_mul_cancel, sl2Act_one, spatialPart_embedT0]
      right_inv := fun y => by
        dsimp only
        rw [← sl2Act_su2_embedT0 R⁻¹ y]
        change spatialPart (sl2Act R.1 (sl2Act R.1⁻¹ (embedT0 y))) = y
        rw [← sl2Act_mul, mul_inv_cancel, sl2Act_one, spatialPart_embedT0] }

lemma rot3D_symm_eq (R : SU2) (y : Fin 3 → ℝ) : (rot3D R).symm y = rot3D R⁻¹ y := rfl

lemma spatialPart_sl2Act_su2 (R : SU2) (x : Momentum) :
    spatialPart (sl2Act R.1 x) = rot3D R (spatialPart x) := by
  conv_lhs => rw [momentum_decomp_time_space x]
  rw [sl2Act_add, sl2Act_smul, sl2Act_su2_e0 R, spatialPart_add, spatialPart_smul]
  have he0 : spatialPart (![1, 0, 0, 0] : Momentum) = 0 := by ext i; fin_cases i <;> rfl
  rw [he0, smul_zero, zero_add]; rfl

/-- 3D Euclidean action `((R, a) · f)(y) = f(R⁻¹(y - a))` on `TestFn3D`. -/
def euclid3DTestAct (R : SU2) (a : Fin 3 → ℝ) (f : TestFn3D) : TestFn3D :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (rot3D R⁻¹) f).compSubConstCLM ℂ a

lemma euclid3DTestAct_apply (R : SU2) (a : Fin 3 → ℝ) (f : TestFn3D) (y : Fin 3 → ℝ) :
    euclid3DTestAct R a f y = f (rot3D R⁻¹ (y - a)) := rfl

/-- Tensor product `(χ ⊗ f)(t, y) = χ(t) · f(y)` as a 4D Schwartz test function in `TestFn4D`. -/
def timeSpaceProd (χ : TestFn1D) (f : TestFn3D) : TestFn4D where
  toFun x := χ (x 0) * f (spatialPart x)
  smooth' :=
    ((χ.smooth ⊤).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).contDiff).mul
      ((f.smooth ⊤).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ) |>.comp
        timeSpaceEquiv.toContinuousLinearMap).contDiff)
  decay' k n := by
    let p₀ : Momentum →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0
    let pₛ : Momentum →L[ℝ] (Fin 3 → ℝ) :=
      (ContinuousLinearMap.snd ℝ ℝ (Fin 3 → ℝ)).comp timeSpaceEquiv.toContinuousLinearMap
    let χ' : Momentum → ℂ := fun x => χ (p₀ x)
    let f' : Momentum → ℂ := fun x => f (pₛ x)
    have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ' := (χ.smooth ⊤).comp p₀.contDiff
    have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f' := (f.smooth ⊤).comp pₛ.contDiff
    have hp₀_norm : ‖p₀‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul]; exact norm_le_pi_norm x 0
    have hpₛ_norm : ‖pₛ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul]; exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => norm_le_pi_norm x i.succ
    let C : ℝ := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
      (SchwartzMap.seminorm ℂ k i χ * SchwartzMap.seminorm ℂ 0 (n - i) f +
       SchwartzMap.seminorm ℂ 0 i χ * SchwartzMap.seminorm ℂ k (n - i) f)
    refine ⟨C, fun x => ?_⟩
    have hleib : ‖iteratedFDeriv ℝ n (fun y => χ' y * f' y) x‖ ≤
        ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i χ' x‖ * ‖iteratedFDeriv ℝ (n - i) f' x‖ :=
      norm_iteratedFDeriv_mul_le (𝕜 := ℝ) hχ_cd hf_cd x (WithTop.coe_le_coe.mpr le_top)
    have hχ_d (i : ℕ) : ‖iteratedFDeriv ℝ i χ' x‖ ≤ ‖iteratedFDeriv ℝ i χ (x 0)‖ := by
      change ‖iteratedFDeriv ℝ i (⇑χ ∘ ⇑p₀) x‖ ≤ _
      rw [p₀.iteratedFDeriv_comp_right (n := (i : ℕ∞)) ((χ.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)) x (by rfl)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hp₀_norm)
    have hf_d (j : ℕ) : ‖iteratedFDeriv ℝ j f' x‖ ≤ ‖iteratedFDeriv ℝ j f (spatialPart x)‖ := by
      change ‖iteratedFDeriv ℝ j (⇑f ∘ ⇑pₛ) x‖ ≤ _
      rw [pₛ.iteratedFDeriv_comp_right (n := (j : ℕ∞)) ((f.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)) x (by rfl)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hpₛ_norm)
    have hnorm_le : ‖x‖ ^ k ≤ ‖x 0‖ ^ k + ‖spatialPart x‖ ^ k := by
      have hmax : ‖x‖ ≤ max ‖x 0‖ ‖spatialPart x‖ := by
        refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg _))).mpr fun μ => ?_
        refine Fin.cases (le_max_left _ _) (fun i => le_max_of_le_right (norm_le_pi_norm (spatialPart x) i)) μ
      rcases le_total ‖x 0‖ ‖spatialPart x‖ with h | h
      · have hx : ‖x‖ ≤ ‖spatialPart x‖ := hmax.trans (max_eq_right h).le
        exact (pow_le_pow_left₀ (norm_nonneg x) hx k).trans (le_add_of_nonneg_left (pow_nonneg (norm_nonneg _) k))
      · have hx : ‖x‖ ≤ ‖x 0‖ := hmax.trans (max_eq_left h).le
        exact (pow_le_pow_left₀ (norm_nonneg x) hx k).trans (le_add_of_nonneg_right (pow_nonneg (norm_nonneg _) k))
    calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y => χ' y * f' y) x‖
        ≤ ‖x‖ ^ k * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i χ' x‖ * ‖iteratedFDeriv ℝ (n - i) f' x‖ :=
          mul_le_mul_of_nonneg_left hleib (pow_nonneg (norm_nonneg x) k)
      _ = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
            (‖x‖ ^ k * (‖iteratedFDeriv ℝ i χ' x‖ * ‖iteratedFDeriv ℝ (n - i) f' x‖)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ C := Finset.sum_le_sum fun i _ => by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          calc ‖x‖ ^ k * (‖iteratedFDeriv ℝ i χ' x‖ * ‖iteratedFDeriv ℝ (n - i) f' x‖)
              ≤ (‖x 0‖ ^ k + ‖spatialPart x‖ ^ k) *
                  (‖iteratedFDeriv ℝ i χ (x 0)‖ * ‖iteratedFDeriv ℝ (n - i) f (spatialPart x)‖) :=
                mul_le_mul hnorm_le (mul_le_mul (hχ_d i) (hf_d (n - i)) (norm_nonneg _) (norm_nonneg _))
                  (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (add_nonneg (pow_nonneg (norm_nonneg _) k) (pow_nonneg (norm_nonneg _) k))
            _ = (‖x 0‖ ^ k * ‖iteratedFDeriv ℝ i χ (x 0)‖) * (‖spatialPart x‖ ^ 0 * ‖iteratedFDeriv ℝ (n - i) f (spatialPart x)‖) +
                (‖x 0‖ ^ 0 * ‖iteratedFDeriv ℝ i χ (x 0)‖) * (‖spatialPart x‖ ^ k * ‖iteratedFDeriv ℝ (n - i) f (spatialPart x)‖) := by
                simp only [pow_zero, one_mul]; ring
            _ ≤ SchwartzMap.seminorm ℂ k i χ * SchwartzMap.seminorm ℂ 0 (n - i) f +
                SchwartzMap.seminorm ℂ 0 i χ * SchwartzMap.seminorm ℂ k (n - i) f :=
                add_le_add
                  (mul_le_mul (SchwartzMap.le_seminorm ℂ k i χ (x 0)) (SchwartzMap.le_seminorm ℂ 0 (n - i) f (spatialPart x))
                    (mul_nonneg (pow_nonneg (norm_nonneg _) 0) (norm_nonneg _)) (apply_nonneg _ _))
                  (mul_le_mul (SchwartzMap.le_seminorm ℂ 0 i χ (x 0)) (SchwartzMap.le_seminorm ℂ k (n - i) f (spatialPart x))
                    (mul_nonneg (pow_nonneg (norm_nonneg _) k) (norm_nonneg _)) (apply_nonneg _ _))

@[simp] lemma timeSpaceProd_apply (χ : TestFn1D) (f : TestFn3D) (x : Momentum) :
    timeSpaceProd χ f x = χ (x 0) * f (spatialPart x) := rfl

/-- Exact `E(3)`-equivariance of `timeSpaceProd`: 3D Euclidean transformations act purely on the
spatial factor `f` and leave the time factor `χ` invariant. -/
theorem poincareTestAct_euclid3D_timeSpaceProd (R : SU2) (a : Fin 3 → ℝ) (χ : TestFn1D) (f : TestFn3D) :
    poincareTestAct (euclid3DToPoincare R a) (timeSpaceProd χ f) =
      timeSpaceProd χ (euclid3DTestAct R a f) := by
  ext x
  simp only [poincareTestAct_apply, euclid3DToPoincare, timeSpaceProd_apply, euclid3DTestAct_apply]
  have htime : sl2Act R.1⁻¹ (x - embedT0 a) 0 = x 0 := by
    have h := sl2Act_su2_time_eq R⁻¹ (x - embedT0 a)
    simpa [embedT0] using h
  have hspace : spatialPart (sl2Act R.1⁻¹ (x - embedT0 a)) = rot3D R⁻¹ (spatialPart x - a) := by
    have h := spatialPart_sl2Act_su2 R⁻¹ (x - embedT0 a)
    simpa [spatialPart_sub, spatialPart_embedT0] using h
  rw [htime, hspace]

/-! ### Section 2: Normalized Compactly Supported 1D Time Mollifier -/

private def rawTimeBump1D (r : ℝ) (t : ℝ) : ℝ :=
  Real.smoothTransition (1 - t ^ 2 / r ^ 2)

private lemma contDiff_rawTimeBump1D (r : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (rawTimeBump1D r) :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    (contDiff_const.sub ((contDiff_id.pow 2).div_const (r ^ 2)))

private lemma rawTimeBump1D_eq_zero_of_abs_ge {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : r ≤ |t|) :
    rawTimeBump1D r t = 0 := by
  have hsq : r ^ 2 ≤ t ^ 2 := by rw [← sq_abs t]; nlinarith [abs_nonneg t]
  have hdiv : 1 ≤ t ^ 2 / r ^ 2 := (one_le_div (pow_pos hr 2)).mpr hsq
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma hasCompactSupport_rawTimeBump1D {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (rawTimeBump1D r) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -r) (b := r)) fun t ht => by
    by_contra hnot
    have hge : r ≤ |t| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with hlt | hgt
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    exact ht (rawTimeBump1D_eq_zero_of_abs_ge hr hge)

private lemma integral_rawTimeBump1D_pos {r : ℝ} (hr : 0 < r) :
    0 < ∫ t : ℝ, rawTimeBump1D r t :=
  (contDiff_rawTimeBump1D r).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    (hasCompactSupport_rawTimeBump1D hr) (fun _ => Real.smoothTransition.nonneg _) (x := 0)
    (by simp [rawTimeBump1D, Real.smoothTransition.one_of_one_le le_rfl])

/-- Explicit smooth real nonnegative compactly supported 1D time mollifier supported in `[-r, r]`
with unit integral `∫ t, timeBump1D hr t = 1`. -/
def timeBump1D {r : ℝ} (hr : 0 < r) : TestFn1D :=
  let c : ℝ := (∫ t : ℝ, rawTimeBump1D r t)⁻¹
  { toFun := fun t => ((c * rawTimeBump1D r t : ℝ) : ℂ)
    smooth' := Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (contDiff_rawTimeBump1D r))
    decay' := fun k n => by
      have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ => ((c * rawTimeBump1D r s : ℝ) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp ((contDiff_const (c := c)).mul (contDiff_rawTimeBump1D r))
      have hcont : Continuous fun t : ℝ =>
          ‖t‖ ^ k * ‖iteratedFDeriv ℝ n (fun s : ℝ => ((c * rawTimeBump1D r s : ℝ) : ℂ)) t‖ :=
        (continuous_norm.pow k).mul ((hcd.continuous_iteratedFDeriv (m := n) (WithTop.coe_le_coe.mpr le_top)).norm)
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := -(r + 1)) (b := r + 1)).exists_bound_of_continuousOn hcont.continuousOn
      refine ⟨max C 0, fun t => ?_⟩
      by_cases ht : |t| ≤ r + 1
      · have hmem : t ∈ Set.Icc (-(r + 1)) (r + 1) := abs_le.mp ht
        have hbd := hC t hmem
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg t) k) (norm_nonneg _))] at hbd
        exact hbd.trans (le_max_left _ _)
      · push Not at ht
        have hopen : IsOpen { s : ℝ | r < |s| } := isOpen_lt continuous_const continuous_abs
        have hev : (fun s : ℝ => ((c * rawTimeBump1D r s : ℝ) : ℂ)) =ᶠ[𝓝 t] fun _ => (0 : ℂ) :=
          Filter.eventually_of_mem (hopen.mem_nhds (show r < |t| by linarith)) fun s hs => by
            simp [rawTimeBump1D_eq_zero_of_abs_ge hr hs.le]
        rw [(hev.iteratedFDeriv ℝ n).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
        exact le_max_right _ _ }

lemma timeBump1D_eq_zero_of_abs_ge {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : r ≤ |t|) :
    timeBump1D hr t = 0 := by
  change (((∫ s : ℝ, rawTimeBump1D r s)⁻¹ * rawTimeBump1D r t : ℝ) : ℂ) = 0
  rw [rawTimeBump1D_eq_zero_of_abs_ge hr ht, mul_zero, Complex.ofReal_zero]

lemma timeBump1D_re_nonneg {r : ℝ} (hr : 0 < r) (t : ℝ) : 0 ≤ (timeBump1D hr t).re :=
  mul_nonneg (inv_nonneg.mpr (integral_rawTimeBump1D_pos hr).le) (Real.smoothTransition.nonneg _)

lemma timeBump1D_real {r : ℝ} (hr : 0 < r) (t : ℝ) :
    timeBump1D hr t = ((timeBump1D hr t).re : ℂ) := rfl

lemma timeBump1D_norm_eq_re {r : ℝ} (hr : 0 < r) (t : ℝ) :
    ‖timeBump1D hr t‖ = (timeBump1D hr t).re := by
  have hnn : 0 ≤ (∫ s : ℝ, rawTimeBump1D r s)⁻¹ * rawTimeBump1D r t := timeBump1D_re_nonneg hr t
  change ‖(((∫ s : ℝ, rawTimeBump1D r s)⁻¹ * rawTimeBump1D r t : ℝ) : ℂ)‖ =
    (∫ s : ℝ, rawTimeBump1D r s)⁻¹ * rawTimeBump1D r t
  rw [Complex.norm_real, Real.norm_of_nonneg hnn]

lemma integral_timeBump1D {r : ℝ} (hr : 0 < r) : ∫ t : ℝ, timeBump1D hr t = 1 := by
  have hintR : Integrable (fun t : ℝ => (∫ s : ℝ, rawTimeBump1D r s)⁻¹ * rawTimeBump1D r t) volume :=
    ((contDiff_rawTimeBump1D r).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_rawTimeBump1D hr)).const_mul _
  change ∫ t : ℝ, Complex.ofRealCLM ((∫ s : ℝ, rawTimeBump1D r s)⁻¹ * rawTimeBump1D r t) = 1
  rw [Complex.ofRealCLM.integral_comp_comm hintR, integral_const_mul,
    inv_mul_cancel₀ (integral_rawTimeBump1D_pos hr).ne']
  rfl

lemma integral_norm_timeBump1D {r : ℝ} (hr : 0 < r) : ∫ t : ℝ, ‖timeBump1D hr t‖ = 1 := by
  have h1 := congr_arg Complex.re (integral_timeBump1D hr)
  rw [Complex.one_re, ← Complex.reCLM_apply,
    ← Complex.reCLM.integral_comp_comm (timeBump1D hr).integrable] at h1
  simpa only [timeBump1D_norm_eq_re hr, Complex.reCLM_apply] using h1

/-! ### Section 3: Sharp-Time (`t = 0`) Scalar Field Structure -/

/-- Recursive evaluation of a product of `n` sharp-time (`t = 0`) field operators on a domain vector. -/
def evalEqualTimeWordAux {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} (φ₀ : TestFn3D →ₗ[ℂ] (D →ₗ[ℂ] D)) (v : D) :
    ∀ {n : ℕ}, (Fin n → TestFn3D) → D
  | 0, _ => v
  | _ + 1, f => φ₀ (f 0) (evalEqualTimeWordAux φ₀ v (fun k => f k.succ))

/-- Equal-time (`t = 0`) `n`-point vacuum expectation value `⟪Ω, φ₀(f₀) ⋯ φ₀(f_{n-1}) Ω⟫_ℂ`. -/
def equalTimeWightmanOf {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} (φ₀ : TestFn3D →ₗ[ℂ] (D →ₗ[ℂ] D)) (Ω : H) (hΩ : Ω ∈ D)
    (n : ℕ) (f : Fin n → TestFn3D) : ℂ :=
  ⟪Ω, (evalEqualTimeWordAux φ₀ ⟨Ω, hΩ⟩ f : H)⟫_ℂ

/-- Sharp-time (`t = 0`) scalar field interface attached to a 4D scalar `StandardWightmanField4D`.
Packages:
- `φ₀`: `ℂ`-linear sharp-time field operators preserving `F.domain`;
- `euclid3D_covariant`: exact 3D Euclidean (`SU(2) ⋉ ℝ³`) covariance induced by restricting `F.U`
  to the `t = 0` subgroup `E(3) ↪ PoincareCover`;
- `sharp_time_tendsto`: sharp-time compatibility recovering every `n`-point equal-time vacuum
  expectation value from the 4D Wightman distribution `wightmanDist F` smeared against
  `timeBump1D hε ⊗ f_k` as `ε → 0⁺`. -/
structure EqualTimeScalarField4D {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (F : StandardWightmanField4D scalarSpinorRep H) where
  φ₀ : TestFn3D →ₗ[ℂ] (F.domain →ₗ[ℂ] F.domain)
  euclid3D_covariant : ∀ (R : SU2) (a : Fin 3 → ℝ) (f : TestFn3D) (ψ : F.domain),
    F.U (euclid3DToPoincare R a) (φ₀ f ψ : H) =
      (φ₀ (euclid3DTestAct R a f)
        ⟨F.U (euclid3DToPoincare R a) (ψ : H), F.domain_poincare_inv _ ψ.2⟩ : H)
  sharp_time_tendsto : ∀ (n : ℕ) (f : Fin n → TestFn3D),
    Tendsto
      (fun ε : ℝ =>
        if hε : 0 < ε then
          wightmanDist F (fun _ => false) (fun _ => 0)
            (prodSchwartz fun k => timeSpaceProd (timeBump1D hε) (f k))
        else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (equalTimeWightmanOf φ₀ F.Ω F.Ω_mem_domain n f))

/-- Equal-time word vector `φ₀(f₀) ⋯ φ₀(f_{n-1}) Ω ∈ F.domain`. -/
def evalEqualTimeWord {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : StandardWightmanField4D scalarSpinorRep H} (E : EqualTimeScalarField4D F)
    (n : ℕ) (f : Fin n → TestFn3D) : F.domain :=
  evalEqualTimeWordAux E.φ₀ ⟨F.Ω, F.Ω_mem_domain⟩ f

/-- Equal-time `n`-point Wightman functional `⟪F.Ω, φ₀(f₀) ⋯ φ₀(f_{n-1}) F.Ω⟫_ℂ`. -/
def equalTimeWightman {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : StandardWightmanField4D scalarSpinorRep H} (E : EqualTimeScalarField4D F)
    (n : ℕ) (f : Fin n → TestFn3D) : ℂ :=
  equalTimeWightmanOf E.φ₀ F.Ω F.Ω_mem_domain n f

/-! ### Section 4: `ℝ³`-Spatial-Translation Vacuum Uniqueness on `BosonicFockHilbert m` -/

/-- A 4D Wightman field has a unique `ℝ³`-spatial-translation-invariant vacuum if every vector
fixed by all spatial translations `U(0, a)` (`a ∈ ℝ³`) is a scalar multiple of `F.Ω`. -/
def HasUniqueSpatialTranslationVacuum {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) : Prop :=
  ∀ ψ : H, (∀ a : Fin 3 → ℝ, F.U (poincareTrans (embedT0 a)) ψ = ψ) → ∃ c : ℂ, ψ = c • F.Ω

private lemma exists_rat_exp_ne_one {x : ℝ} (hx : x ≠ 0) :
    ∃ r : ℚ, Complex.exp (-I * ((r : ℝ) * x : ℝ)) ≠ 1 := by
  let N : ℕ := Nat.ceil |x| + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let r : ℚ := (N : ℚ)⁻¹
  refine ⟨r, fun h1 => ?_⟩
  rw [Complex.exp_eq_one_iff] at h1
  rcases h1 with ⟨k, hk⟩
  have him := congr_arg Complex.im hk
  simp [Complex.mul_im, Complex.mul_re] at him
  have hrx : ((r : ℝ) * x) = -(k * (2 * Real.pi)) := by linarith
  have habs_lt : |(r : ℝ) * x| < 1 := by
    rw [abs_mul]
    have hr_val : (r : ℝ) = (N : ℝ)⁻¹ := by simp [r]
    rw [hr_val, abs_of_pos (inv_pos.mpr hN_pos), inv_mul_lt_iff₀ hN_pos, mul_one]
    have hceil : |x| ≤ (Nat.ceil |x| : ℝ) := Nat.le_ceil |x|
    have hN_eq : (N : ℝ) = (Nat.ceil |x| : ℝ) + 1 := by push_cast [N]; rfl
    linarith
  have hk0 : k = 0 := by
    by_contra hk_ne
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk_ne
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hge : 1 ≤ |((r : ℝ) * x)| := by
      rw [hrx, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
      nlinarith
    linarith
  rw [hk0] at hrx
  simp only [Int.cast_zero, zero_mul, neg_zero] at hrx
  have hr_ne : (r : ℝ) ≠ 0 := by simp [r, hN_pos.ne']
  exact hx ((mul_eq_zero.mp hrx).resolve_left hr_ne)

private lemma onShellMeasure_hyperplane_zero (m c : ℝ) :
    onShellMeasure m { p : Fin 3 → ℝ | p 0 = c } = 0 := by
  have hvol : (volume : Measure (Fin 3 → ℝ)) { p : Fin 3 → ℝ | p 0 = c } = 0 := by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (0 : Fin 3)
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => (volume : Measure ℝ)) (0 : Fin 3)
    have hpre : { p : Fin 3 → ℝ | p 0 = c } = e ⁻¹' ({c} ×ˢ Set.univ) := by ext p; simp [e]
    rw [volume_pi, hpre, ← Measure.map_apply e.measurable (measurableSet_singleton c |>.prod MeasurableSet.univ),
      hmp.map_eq, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have habs : onShellMeasure m ≪ volume := withDensity_absolutelyContinuous _ _
  exact habs hvol

private lemma prodMeasure_totalMomentumZero_null (m : ℝ) (k : ℕ) :
    prodMeasure (onShellMeasure m) (k + 1)
      { q : Fin (k + 1) → (Fin 3 → ℝ) | ∑ j : Fin (k + 1), q j 0 = 0 } = 0 := by
  let S : Set (Fin (k + 1) → (Fin 3 → ℝ)) := { q | ∑ j : Fin (k + 1), q j 0 = 0 }
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => (Fin 3 → ℝ)) (0 : Fin (k + 1))
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => onShellMeasure m) (0 : Fin (k + 1))
  have hS_meas : MeasurableSet S :=
    isClosed_eq (continuous_finsetSum _ fun j _ => (continuous_apply 0).comp (continuous_apply j))
      continuous_const |>.measurableSet
  have hpre : S = e ⁻¹' (e '' S) := (e.preimage_image S).symm
  have heq_meas : prodMeasure (onShellMeasure m) (k + 1) S =
      ((onShellMeasure m).prod (prodMeasure (onShellMeasure m) k)) (e '' S) := by
    conv_lhs => rw [hpre]
    rw [← Measure.map_apply e.measurable (e.measurableEmbedding.measurableSet_image.mpr hS_meas)]
    exact congr_arg (fun μ => μ (e '' S)) hmp.map_eq
  rw [heq_meas, Measure.prod_apply_symm (e.measurableEmbedding.measurableSet_image.mpr hS_meas)]
  have hzero_sec : ∀ q' : Fin k → (Fin 3 → ℝ),
      onShellMeasure m ((fun p => (p, q')) ⁻¹' (e '' S)) = 0 := fun q' => by
    have hsec : (fun p => (p, q')) ⁻¹' (e '' S) = { p : Fin 3 → ℝ | p 0 = -(∑ j : Fin k, q' j 0) } := by
      ext p
      simp only [Set.mem_preimage]
      constructor
      · rintro ⟨q, hq, hqe⟩
        have hp0 : q 0 = p := congr_arg Prod.fst hqe
        have hq' : (fun j : Fin k => q j.succ) = q' := congr_arg Prod.snd hqe
        have hsum : p 0 + ∑ j : Fin k, q' j 0 = 0 := by
          have h : ∑ j : Fin (k + 1), q j 0 = 0 := hq
          rw [Fin.sum_univ_succ] at h
          simpa [hp0, ← hq'] using h
        change p 0 = -(∑ j : Fin k, q' j 0)
        linarith
      · intro hp
        have hp' : p 0 = -(∑ j : Fin k, q' j 0) := hp
        refine ⟨e.symm (p, q'), ?_, e.apply_symm_apply (p, q')⟩
        change ∑ j : Fin (k + 1), (e.symm (p, q')) j 0 = 0
        rw [Fin.sum_univ_succ]
        have h0 : e.symm (p, q') 0 = p := congr_arg Prod.fst (e.apply_symm_apply (p, q'))
        have hs : ∀ j : Fin k, e.symm (p, q') j.succ = q' j := fun j =>
          congr_fun (congr_arg Prod.snd (e.apply_symm_apply (p, q'))) j
        simp only [h0, hs]
        linarith
    rw [hsec]
    exact onShellMeasure_hyperplane_zero m (-(∑ j : Fin k, q' j 0))
  simp [hzero_sec]

/-- **Direct Proof of `ℝ³`-Spatial-Translation Vacuum Uniqueness on `BosonicFockHilbert m`:**
For every `m > 0`, `bosonicFockVac m` is the unique vector in `BosonicFockHilbert m` invariant
under all 3D spatial translations `bosonicFockPoincareRep hm (poincareTrans (embedT0 a))`
(up to a complex scalar multiple). -/
theorem freeScalar_unique_spatial_translation_vacuum {m : ℝ} (hm : 0 < m) :
    HasUniqueSpatialTranslationVacuum (freeScalarStandardWightmanField hm) := by
  intro Ψ hinv
  have hsector_zero : ∀ k : ℕ, Ψ (k + 1) = 0 := fun k => by
    apply Subtype.ext
    apply Lp.ext
    set μ := prodMeasure (onShellMeasure m) (k + 1)
    have hstep (r : ℚ) : (fun q : Fin (k + 1) → (Fin 3 → ℝ) =>
        Complex.exp (-I * ((r : ℝ) * (∑ j : Fin (k + 1), q j 0) : ℝ)) * (Ψ (k + 1)).1 q) =ᵐ[μ]
        (Ψ (k + 1)).1 := by
      let a : Fin 3 → ℝ := ![((r : ℝ)), 0, 0]
      have hsect : fockLpUnitary hm (k + 1) (poincareTrans (embedT0 a)) (Ψ (k + 1)).1 = (Ψ (k + 1)).1 :=
        congr_arg Subtype.val (congr_arg (fun Φ : BosonicFockHilbert m => Φ (k + 1)) (hinv a))
      have hcoe := fockLpUnitary_coeFn hm (k + 1) (poincareTrans (embedT0 a)) (Ψ (k + 1)).1
      filter_upwards [hcoe, Lp.ext_iff.mp hsect] with q h1 h2
      have hboost : boostSpatialPi hm (poincareTrans (embedT0 a)).rot⁻¹ q = q := funext fun j => by
        change boostSpatial hm (1 : SL2C)⁻¹ (q j) = q j; rw [inv_one, boostSpatial_one]; rfl
      have hdot : minkDot (embedT0 a) (∑ j : Fin (k + 1), onShellFourMom hm (q j)) =
          -((r : ℝ) * ∑ j : Fin (k + 1), q j 0) := by
        have ha0 : embedT0 a 0 = 0 := rfl
        have ha1 : embedT0 a 1 = (r : ℝ) := rfl
        have ha2 : embedT0 a 2 = 0 := rfl
        have ha3 : embedT0 a 3 = 0 := rfl
        simp only [minkDot, ha0, ha1, ha2, ha3, Finset.sum_apply, onShellFourMom_one,
          zero_mul, sub_zero, zero_sub]
      have hph : Complex.exp (-I * ((r : ℝ) * (∑ j : Fin (k + 1), q j 0) : ℝ)) =
          fockPhase hm (poincareTrans (embedT0 a)).trans q := by
        unfold fockPhase totalFourMom; congr 1
        change -I * (((r : ℝ) * ∑ j : Fin (k + 1), q j 0 : ℝ) : ℂ) =
          I * (minkDot (embedT0 a) (∑ j : Fin (k + 1), onShellFourMom hm (q j)) : ℂ)
        rw [hdot]; push_cast; ring
      rw [hboost] at h1
      rw [hph, ← h1, h2]
    have hall : ∀ᵐ q ∂μ, ∀ r : ℚ,
        Complex.exp (-I * ((r : ℝ) * (∑ j : Fin (k + 1), q j 0) : ℝ)) * (Ψ (k + 1)).1 q =
          (Ψ (k + 1)).1 q :=
      ae_all_iff.mpr hstep
    have hnull : ∀ᵐ q ∂μ, ∑ j : Fin (k + 1), q j 0 ≠ 0 := by
      rw [ae_iff]
      simpa only [not_not] using prodMeasure_totalMomentumZero_null m k
    filter_upwards [hall, hnull, Lp.coeFn_zero ℂ 2 μ] with q hq hne hz
    change ((Ψ (k + 1)).1 : (Fin (k + 1) → (Fin 3 → ℝ)) → ℂ) q = ((0 : Lp ℂ 2 μ) : _ → ℂ) q
    rw [hz, Pi.zero_apply]
    by_contra hψ_ne
    obtain ⟨r, hr⟩ := exists_rat_exp_ne_one hne
    have h1 := hq r
    have hmul : (Complex.exp (-I * ((r : ℝ) * (∑ j : Fin (k + 1), q j 0) : ℝ)) - 1) * (Ψ (k + 1)).1 q = 0 := by
      linear_combination h1
    exact hr (sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hψ_ne))
  -- Sector 0 lives on the singleton space `Fin 0 → (Fin 3 → ℝ)`, hence is spanned by `bosonicFockVac m`
  refine ⟨⟪bosonicFockVac m, Ψ⟫_ℂ, ?_⟩
  have hvac_ne0 (k : ℕ) (hk : k ≠ 0) : bosonicFockVac m k = 0 :=
    DFinsupp.single_eq_of_ne hk
  apply lp.ext
  funext n
  cases n with
  | succ k =>
    rw [hsector_zero k]
    change (0 : SectorLp (onShellMeasure m) true (k + 1)) =
      ⟪bosonicFockVac m, Ψ⟫_ℂ • (bosonicFockVac m (k + 1))
    rw [hvac_ne0 (k + 1) (Nat.succ_ne_zero k), smul_zero]
  | zero =>
    let p0 : Fin 0 → (Fin 3 → ℝ) := Fin.elim0
    have huniq : ∀ q : Fin 0 → (Fin 3 → ℝ), q = p0 := fun q => funext fun i => Fin.elim0 i
    let c : ℂ := (Ψ 0).1 p0
    have hΨ0 : (Ψ 0).1 = c • (bosonicFockVac m 0).1 := by
      apply Lp.ext
      have hvac0 : (bosonicFockVac m 0).1 =ᵐ[prodMeasure (onShellMeasure m) 0] fun _ => (1 : ℂ) := by
        change (memLp_const (1 : ℂ)).toLp _ =ᵐ[_] _
        exact (memLp_const (1 : ℂ)).coeFn_toLp
      filter_upwards [Lp.coeFn_smul c (bosonicFockVac m 0).1, hvac0] with q hsmul hv
      rw [hsmul, Pi.smul_apply, hv, smul_eq_mul, mul_one, huniq q]
    have hinner : ⟪bosonicFockVac m, Ψ⟫_ℂ = c := by
      rw [lp.inner_eq_tsum, tsum_eq_single 0]
      · change ⟪(bosonicFockVac m 0).1, (Ψ 0).1⟫_ℂ = c
        rw [hΨ0, inner_smul_right]
        have hnorm1 : ⟪(bosonicFockVac m 0).1, (bosonicFockVac m 0).1⟫_ℂ = 1 := by
          have ht : ⟪bosonicFockVac m, bosonicFockVac m⟫_ℂ = 1 := by
            rw [inner_self_eq_norm_sq_to_K, bosonicFockVac_norm m]; norm_num
          rw [lp.inner_eq_tsum, tsum_eq_single 0] at ht
          · exact ht
          · intro k hk; rw [hvac_ne0 k hk, inner_zero_left]
        rw [hnorm1, mul_one]
      · intro k hk; rw [hvac_ne0 k hk, inner_zero_left]
    change Ψ 0 = ⟪bosonicFockVac m, Ψ⟫_ℂ • bosonicFockVac m 0
    rw [hinner]
    exact Subtype.ext hΨ0

end
end SymmetryPhysics.Spacetime.Wightman.HaagsTheorem4D
