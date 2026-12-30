/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.GFFAndTorus.TestFnR2
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Continuum `ℝ²` Euclidean `ISO(2)` Covariance and Dirichlet Green Function Monotonicity

Establishes the continuum `ℝ²` Euclidean isometry group `ISO(2) = ℝ² ⋊ SO(2)` action on points,
sets, and smooth compactly supported test functions `TestFnR2`, together with two exact
region-monotone, `ISO(2)`-covariant continuum Dirichlet Green operators on arbitrary regions
`Ω ⊆ ℝ²`:

1. **Euclidean Isometries `ISO(2)` (`rot2D`, `euclidIsom`, `TestFnR2.rotate`, `TestFnR2.euclidAct`,
   `measurePreserving_euclidIsom`):** rotations `R_θ ∈ SO(2)` and rigid motions `x ↦ R_θ x + a`
   on `ℝ × ℝ`, exact Lebesgue measure preservation (`det R_θ = 1`), open disk invariance, and
   exact gradient-norm invariance `|∇(u.euclidAct θ a)(g x)|² = |∇u(x)|²`.
2. **Exact Local Continuum Dirichlet Green Quadratic Form (`dirichletGreenForm`):**
   `⟨f, (-Δ_Ω + m²)⁻¹ f⟩_{L²} = sSup { 2 ⟨f, u⟩_{L²} - ∫ (|∇u|² + m² u²) | u ∈ C_c^∞(Ω) }`,
   proving `0 ≤ C_{Ω₁}(f, f) ≤ C_{Ω₂}(f, f) ≤ ‖f‖_{L²}² / m²`, exact `ISO(2)` covariance, and
   strict positivity.
3. **Killed Gaussian-Walk Dirichlet Green Bilinear Form (`killedDirichletGreen`):**
   `C_Ω(f, g) = ∑' n, γ^(n+1) ∫_Ω f(x) (P_Ω^n g)(x) dx` (`γ = (1 + m² σ²)⁻¹`), proving full
   bilinear monotonicity `0 ≤ C_{Ω₁}(f, g) ≤ C_{Ω₂}(f, g) ≤ C_{ℝ²}(f, g)` for all measurable
   `Ω₁ ⊆ Ω₂` and nonnegative `f, g : TestFnR2`, exact `ISO(2)` covariance, and strict positivity.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators ContDiff Topology
open MeasureTheory Filter Set

noncomputable section

/-! ### 1. Euclidean Isometries `ISO(2)` on `ℝ × ℝ` and `TestFnR2` -/

/-- Counterclockwise rotation by angle `θ` on `ℝ × ℝ`. -/
def rot2D (θ : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos θ * x.1 - Real.sin θ * x.2, Real.sin θ * x.1 + Real.cos θ * x.2)

/-- Rigid Euclidean motion `(R_θ, a) ∈ ISO(2)` acting by `x ↦ R_θ x + a` on `ℝ × ℝ`. -/
def euclidIsom (θ : ℝ) (a : ℝ × ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  ((rot2D θ x).1 + a.1, (rot2D θ x).2 + a.2)

/-- Open Euclidean disk of radius `r` centered at the origin in `ℝ × ℝ`. -/
def euclidOpenDisk (r : ℝ) : Set (ℝ × ℝ) := {x : ℝ × ℝ | x.1 ^ 2 + x.2 ^ 2 < r ^ 2}

theorem rot2D_zero (x : ℝ × ℝ) : rot2D 0 x = x := by ext <;> simp [rot2D]
theorem rot2D_add (θ₁ θ₂ : ℝ) (x : ℝ × ℝ) : rot2D (θ₁ + θ₂) x = rot2D θ₁ (rot2D θ₂ x) := by
  ext <;> simp only [rot2D, Real.cos_add, Real.sin_add] <;> ring
theorem rot2D_neg_rot2D (θ : ℝ) (x : ℝ × ℝ) : rot2D (-θ) (rot2D θ x) = x := by
  rw [← rot2D_add, neg_add_cancel, rot2D_zero]
theorem rot2D_rot2D_neg (θ : ℝ) (x : ℝ × ℝ) : rot2D θ (rot2D (-θ) x) = x := by
  rw [← rot2D_add, add_neg_cancel, rot2D_zero]
theorem rot2D_sq_norm (θ : ℝ) (x : ℝ × ℝ) : (rot2D θ x).1 ^ 2 + (rot2D θ x).2 ^ 2 = x.1 ^ 2 + x.2 ^ 2 := by
  simp only [rot2D]; linear_combination (x.1 ^ 2 + x.2 ^ 2) * Real.sin_sq_add_cos_sq θ
theorem euclidIsom_sq_dist (θ : ℝ) (a x y : ℝ × ℝ) :
    ((euclidIsom θ a x).1 - (euclidIsom θ a y).1) ^ 2 + ((euclidIsom θ a x).2 - (euclidIsom θ a y).2) ^ 2 =
      (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2 := by
  simp only [euclidIsom, add_sub_add_right_eq_sub, rot2D]
  linear_combination ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) * Real.sin_sq_add_cos_sq θ

theorem rot2D_norm_le (θ : ℝ) (x : ℝ × ℝ) : ‖rot2D θ x‖ ≤ 2 * ‖x‖ := by
  rw [Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
  dsimp only [rot2D]
  have hc := Real.abs_cos_le_one θ; have hs := Real.abs_sin_le_one θ
  have hx1 := le_max_left |x.1| |x.2|; have hx2 := le_max_right |x.1| |x.2|
  have ha := abs_sub (Real.cos θ * x.1) (Real.sin θ * x.2)
  have hb := abs_add_le (Real.sin θ * x.1) (Real.cos θ * x.2)
  simp only [abs_mul] at ha hb
  exact max_le (by nlinarith [abs_nonneg x.1, abs_nonneg x.2]) (by nlinarith [abs_nonneg x.1, abs_nonneg x.2])

/-- Rotation `rot2D θ` packaged as a linear map on `ℝ × ℝ`. -/
def rot2DLinearMap (θ : ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun := rot2D θ
  map_add' x y := by ext <;> simp only [rot2D, Prod.fst_add, Prod.snd_add] <;> ring
  map_smul' c x := by
    ext <;> simp only [rot2D, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply] <;> ring

/-- Rotation `rot2D θ` packaged as a homeomorphism on `ℝ × ℝ`. -/
def rot2DHomeomorph (θ : ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := rot2D θ
  invFun := rot2D (-θ)
  left_inv := rot2D_neg_rot2D θ
  right_inv := rot2D_rot2D_neg θ
  continuous_toFun := by unfold rot2D; fun_prop
  continuous_invFun := by unfold rot2D; fun_prop

def euclidIsomHomeomorph (θ : ℝ) (a : ℝ × ℝ) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := (rot2DHomeomorph θ).trans (Homeomorph.addRight a)
def euclidIsomMeasurableEquiv (θ : ℝ) (a : ℝ × ℝ) : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) := (euclidIsomHomeomorph θ a).toMeasurableEquiv
@[simp] theorem euclidIsomHomeomorph_apply (θ : ℝ) (a x : ℝ × ℝ) : euclidIsomHomeomorph θ a x = euclidIsom θ a x := rfl
@[simp] theorem euclidIsomMeasurableEquiv_apply (θ : ℝ) (a x : ℝ × ℝ) : euclidIsomMeasurableEquiv θ a x = euclidIsom θ a x := rfl

theorem det_rot2DLinearMap (θ : ℝ) : LinearMap.det (rot2DLinearMap θ) = 1 := by
  let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
    Module.Basis.ofEquivFun (LinearEquiv.finTwoArrow ℝ ℝ).symm
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have h0 : b 0 = (1, 0) := (LinearEquiv.finTwoArrow ℝ ℝ).symm.injective
    (by ext i; fin_cases i <;> simp [b, LinearEquiv.finTwoArrow])
  have h1 : b 1 = (0, 1) := (LinearEquiv.finTwoArrow ℝ ℝ).symm.injective
    (by ext i; fin_cases i <;> simp [b, LinearEquiv.finTwoArrow])
  have hrep : ∀ i j : Fin 2, LinearMap.toMatrix b b (rot2DLinearMap θ) i j =
      ((LinearEquiv.finTwoArrow ℝ ℝ).symm (rot2D θ (b j))) i := fun i j => by
    simp [LinearMap.toMatrix_apply, b, rot2DLinearMap]
  rw [hrep 0 0, hrep 1 1, hrep 0 1, hrep 1 0, h0, h1]
  simp only [rot2D, LinearEquiv.finTwoArrow, mul_one, mul_zero, sub_zero, zero_add, add_zero, zero_sub]
  change Real.cos θ * Real.cos θ - -Real.sin θ * Real.sin θ = 1
  linear_combination Real.sin_sq_add_cos_sq θ

theorem measurePreserving_rot2D (θ : ℝ) : MeasurePreserving (rot2D θ) volume volume where
  measurable := (rot2DHomeomorph θ).continuous.measurable
  map_eq := by
    have hdet : LinearMap.det (rot2DLinearMap θ) ≠ 0 := by rw [det_rot2DLinearMap]; exact one_ne_zero
    have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure (ℝ × ℝ))) hdet
    rw [det_rot2DLinearMap, inv_one, abs_one, ENNReal.ofReal_one, one_smul] at hmap; exact hmap

theorem measurePreserving_euclidIsom (θ : ℝ) (a : ℝ × ℝ) :
    MeasurePreserving (euclidIsom θ a) volume volume :=
  (measurePreserving_add_right (volume : Measure (ℝ × ℝ)) a).comp (measurePreserving_rot2D θ)

theorem isBounded_image_euclidIsom {θ : ℝ} {a : ℝ × ℝ} {s : Set (ℝ × ℝ)}
    (hs : Bornology.IsBounded s) : Bornology.IsBounded (euclidIsom θ a '' s) := by
  obtain ⟨r, hr⟩ := hs.subset_closedBall (0 : ℝ × ℝ)
  refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mpr ⟨2 * max r 0 + ‖a‖, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hxr : ‖x‖ ≤ max r 0 := by
    have h1 := Metric.mem_closedBall.mp (hr hx); rw [dist_zero_right] at h1; exact h1.trans (le_max_left r 0)
  rw [Metric.mem_closedBall, dist_zero_right]; change ‖rot2D θ x + a‖ ≤ _
  linarith [norm_add_le (rot2D θ x) a, rot2D_norm_le θ x]

theorem isOpen_image_euclidIsom {θ : ℝ} {a : ℝ × ℝ} {s : Set (ℝ × ℝ)} (hs : IsOpen s) :
    IsOpen (euclidIsom θ a '' s) := (euclidIsomHomeomorph θ a).isOpenMap s hs
theorem isOpen_euclidOpenDisk (r : ℝ) : IsOpen (euclidOpenDisk r) :=
  isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
theorem rot2D_image_euclidOpenDisk (θ r : ℝ) : rot2D θ '' euclidOpenDisk r = euclidOpenDisk r := by
  ext x; constructor
  · rintro ⟨y, hy, rfl⟩; change (rot2D θ y).1 ^ 2 + (rot2D θ y).2 ^ 2 < r ^ 2; rw [rot2D_sq_norm]; exact hy
  · intro hx; exact ⟨rot2D (-θ) x, by
      change (rot2D (-θ) x).1 ^ 2 + (rot2D (-θ) x).2 ^ 2 < r ^ 2; rw [rot2D_sq_norm]; exact hx, rot2D_rot2D_neg θ x⟩
theorem isBounded_euclidOpenDisk (r : ℝ) : Bornology.IsBounded (euclidOpenDisk r) := by
  refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mpr ⟨|r|, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  have hx' : x.1 ^ 2 + x.2 ^ 2 < r ^ 2 := hx
  exact max_le (by rw [← sq_le_sq]; nlinarith [sq_nonneg x.2]) (by rw [← sq_le_sq]; nlinarith [sq_nonneg x.1])

/-- Rotation pullback `(R_θ^* f)(x) = f(R_{-θ} x)` on `TestFnR2`. -/
def TestFnR2.rotate (θ : ℝ) (f : TestFnR2) : TestFnR2 where
  toFun := fun x => f.toFun (rot2D (-θ) x)
  contDiff := f.contDiff.comp (by
    unfold rot2D
    exact ((contDiff_const.mul contDiff_fst).sub (contDiff_const.mul contDiff_snd)).prodMk
      ((contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)))
  hasCompactSupport := f.hasCompactSupport.comp_homeomorph (rot2DHomeomorph (-θ))

/-- Full `ISO(2)` pullback `((R_θ, a)^* f)(x) = f(R_{-θ}(x - a))` on `TestFnR2`. -/
def TestFnR2.euclidAct (θ : ℝ) (a : ℝ × ℝ) (f : TestFnR2) : TestFnR2 := (f.rotate θ).translate a

@[simp] theorem TestFnR2.rotate_toFun (θ : ℝ) (f : TestFnR2) (x : ℝ × ℝ) : (f.rotate θ).toFun x = f.toFun (rot2D (-θ) x) := rfl
@[simp] theorem TestFnR2.euclidAct_toFun (θ : ℝ) (a : ℝ × ℝ) (f : TestFnR2) (x : ℝ × ℝ) :
    (f.euclidAct θ a).toFun x = f.toFun (rot2D (-θ) (x.1 - a.1, x.2 - a.2)) := rfl
theorem TestFnR2.euclidAct_eval (θ : ℝ) (a : ℝ × ℝ) (f : TestFnR2) (x : ℝ × ℝ) :
    (f.euclidAct θ a).toFun (euclidIsom θ a x) = f.toFun x := by
  simp only [euclidAct_toFun, euclidIsom, add_sub_cancel_right, Prod.mk.eta, rot2D_neg_rot2D]
theorem TestFnR2.euclidAct_zero_trans (θ : ℝ) (f : TestFnR2) : f.euclidAct θ (0, 0) = f.rotate θ := by ext x; simp [euclidAct]
theorem TestFnR2.euclidAct_zero_rot (a : ℝ × ℝ) (f : TestFnR2) : f.euclidAct 0 a = f.translate a := by ext x; simp [euclidAct, rot2D_zero]

theorem TestFnR2.euclidAct_inv (θ : ℝ) (a : ℝ × ℝ) (f : TestFnR2) :
    (f.euclidAct (-θ) (rot2D (-θ) (-a))).euclidAct θ a = f := by
  ext x; simp only [euclidAct_toFun]; congr 1
  have hp : ((rot2D (-θ) (x.1 - a.1, x.2 - a.2)).1 - (rot2D (-θ) (-a)).1,
      (rot2D (-θ) (x.1 - a.1, x.2 - a.2)).2 - (rot2D (-θ) (-a)).2) = rot2D (-θ) x := by
    ext <;> simp only [rot2D, Prod.fst_neg, Prod.snd_neg] <;> ring
  rw [hp, neg_neg, rot2D_rot2D_neg]

theorem TestFnR2.tsupport_euclidAct (θ : ℝ) (a : ℝ × ℝ) (f : TestFnR2) :
    tsupport (f.euclidAct θ a).toFun = euclidIsom θ a '' tsupport f.toFun := by
  have heq : (f.euclidAct θ a).toFun = f.toFun ∘ (euclidIsomHomeomorph θ a).symm := funext fun _ => rfl
  rw [heq, tsupport_comp_eq_preimage _ (euclidIsomHomeomorph θ a).symm]
  ext x; constructor
  · intro hx; exact ⟨(euclidIsomHomeomorph θ a).symm x, hx, (euclidIsomHomeomorph θ a).apply_symm_apply x⟩
  · rintro ⟨y, hy, rfl⟩
    change (euclidIsomHomeomorph θ a).symm (euclidIsomHomeomorph θ a y) ∈ tsupport f.toFun
    rw [Homeomorph.symm_apply_apply]; exact hy

theorem TestFnR2.l2Inner_euclidAct (θ : ℝ) (a : ℝ × ℝ) (f g : TestFnR2) :
    TestFnR2.l2Inner (f.euclidAct θ a) (g.euclidAct θ a) = TestFnR2.l2Inner f g := by
  unfold TestFnR2.l2Inner
  rw [← (measurePreserving_euclidIsom θ a).integral_comp' (f := euclidIsomMeasurableEquiv θ a)]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    simp only [euclidIsomMeasurableEquiv_apply, TestFnR2.euclidAct_eval])

/-! ### 2. Exact Local Continuum Dirichlet Green Quadratic Form (`dirichletGreenForm`) -/

/-- Local Dirichlet energy `E_m(u) = ∫_{ℝ²} (|∇u(x)|² + m² u(x)²) dx` on `TestFnR2`. -/
def dirichletEnergy (m : ℝ) (u : TestFnR2) : ℝ :=
  ∫ x : ℝ × ℝ, (u.partial1.toFun x) ^ 2 + (u.partial2.toFun x) ^ 2 + m ^ 2 * (u.toFun x) ^ 2

/-- Exact variational Dirichlet Green quadratic form
`C_Ω(f, f) = ⟨f, (-Δ_Ω + m²)⁻¹ f⟩_{L²} = sup_{u ∈ C_c^∞(Ω)} (2 ⟨f, u⟩_{L²} - E_m(u))`. -/
def dirichletGreenForm (m : ℝ) (Ω : Set (ℝ × ℝ)) (f : TestFnR2) : ℝ :=
  sSup {y : ℝ | ∃ u : TestFnR2, tsupport u.toFun ⊆ Ω ∧
    y = 2 * TestFnR2.l2Inner f u - dirichletEnergy m u}

private lemma dirichletEnergy_integrable (m : ℝ) (u : TestFnR2) :
    Integrable (fun x : ℝ × ℝ => (u.partial1.toFun x) ^ 2 + (u.partial2.toFun x) ^ 2 +
      m ^ 2 * (u.toFun x) ^ 2) volume :=
  (((u.partial1.integrable_mul u.partial1).add (u.partial2.integrable_mul u.partial2)).add
    ((u.integrable_mul u).const_mul (m ^ 2))).congr (Eventually.of_forall fun _ => by simp only [Pi.add_apply]; ring)

theorem dirichletEnergy_nonneg (m : ℝ) (u : TestFnR2) : 0 ≤ dirichletEnergy m u :=
  integral_nonneg fun _ => by positivity

theorem dirichletEnergy_zero (m : ℝ) : dirichletEnergy m 0 = 0 := by
  have hp : ∀ v : ℝ × ℝ, (TestFnR2.dirDeriv v 0) = 0 := fun v => by
    ext x; dsimp [TestFnR2.dirDeriv]
    rw [show (0 : TestFnR2).toFun = fun _ => (0 : ℝ) from rfl, fderiv_const_apply]; rfl
  simp [dirichletEnergy, TestFnR2.partial1, TestFnR2.partial2, hp]

theorem dirichletEnergy_smul (m c : ℝ) (u : TestFnR2) :
    dirichletEnergy m (c • u) = c ^ 2 * dirichletEnergy m u := by
  have hp1 : (c • u).partial1 = c • u.partial1 := by
    ext x; exact ((c • u).hasDerivAt_fst x).unique ((u.hasDerivAt_fst x).const_mul c)
  have hp2 : (c • u).partial2 = c • u.partial2 := by
    ext x; exact ((c • u).hasDerivAt_snd x).unique ((u.hasDerivAt_snd x).const_mul c)
  unfold dirichletEnergy; rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by rw [hp1, hp2]; simp only [TestFnR2.smul_toFun]; ring)

theorem dirichletEnergy_euclidAct (m θ : ℝ) (a : ℝ × ℝ) (u : TestFnR2) :
    dirichletEnergy m (u.euclidAct θ a) = dirichletEnergy m u := by
  have hgrad : ∀ x : ℝ × ℝ,
      ((u.euclidAct θ a).partial1.toFun (euclidIsom θ a x)) ^ 2 +
        ((u.euclidAct θ a).partial2.toFun (euclidIsom θ a x)) ^ 2 =
        (u.partial1.toFun x) ^ 2 + (u.partial2.toFun x) ^ 2 := fun x => by
    let p := euclidIsom θ a x
    have hpt : rot2D (-θ) (p.1 - a.1, p.2 - a.2) = x := by
      simp only [p, euclidIsom, add_sub_cancel_right, Prod.mk.eta, rot2D_neg_rot2D]
    have hf : HasFDerivAt u.toFun (fderiv ℝ u.toFun x) (rot2D (-θ) (p.1 - a.1, p.2 - a.2)) :=
      hpt.symm ▸ (u.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hlin : ∀ (c d t₀ s₀ : ℝ), HasDerivAt (fun s : ℝ => c * (s - t₀) + d) c s₀ := fun c d t₀ s₀ => by
      simpa using (((hasDerivAt_id s₀).sub_const t₀).const_mul c).add_const d
    have h1c : HasDerivAt (fun s : ℝ => rot2D (-θ) (s - a.1, p.2 - a.2)) (Real.cos θ, -Real.sin θ) p.1 := by
      unfold rot2D; simp only [Real.cos_neg, Real.sin_neg, neg_mul, sub_neg_eq_add]
      exact (hlin (Real.cos θ) (Real.sin θ * (p.2 - a.2)) a.1 p.1).prodMk
        (by simpa [neg_mul] using hlin (-Real.sin θ) (Real.cos θ * (p.2 - a.2)) a.1 p.1)
    have h2c : HasDerivAt (fun s : ℝ => rot2D (-θ) (p.1 - a.1, s - a.2)) (Real.sin θ, Real.cos θ) p.2 := by
      unfold rot2D; simp only [Real.cos_neg, Real.sin_neg, neg_mul, sub_neg_eq_add]
      have h2a : HasDerivAt (fun s : ℝ => Real.cos θ * (p.1 - a.1) + Real.sin θ * (s - a.2)) (Real.sin θ) p.2 := by
        simpa [add_comm] using hlin (Real.sin θ) (Real.cos θ * (p.1 - a.1)) a.2 p.2
      have h2b : HasDerivAt (fun s : ℝ => -(Real.sin θ * (p.1 - a.1)) + Real.cos θ * (s - a.2)) (Real.cos θ) p.2 := by
        simpa [add_comm] using hlin (Real.cos θ) (-(Real.sin θ * (p.1 - a.1))) a.2 p.2
      exact h2a.prodMk h2b
    have hd1' := hf.comp_hasDerivAt p.1 h1c
    have hd2' := hf.comp_hasDerivAt p.2 h2c
    change HasDerivAt (fun s => (u.euclidAct θ a).toFun (s, p.2)) _ p.1 at hd1'
    change HasDerivAt (fun s => (u.euclidAct θ a).toFun (p.1, s)) _ p.2 at hd2'
    have hd1 := ((u.euclidAct θ a).hasDerivAt_fst p).unique hd1'
    have hd2 := ((u.euclidAct θ a).hasDerivAt_snd p).unique hd2'
    have hv1 : (Real.cos θ, -Real.sin θ) = Real.cos θ • ((1 : ℝ), (0 : ℝ)) + (-Real.sin θ) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    have hv2 : (Real.sin θ, Real.cos θ) = Real.sin θ • ((1 : ℝ), (0 : ℝ)) + Real.cos θ • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hv1, map_add, map_smul, map_smul] at hd1; rw [hv2, map_add, map_smul, map_smul] at hd2
    change (u.euclidAct θ a).partial1.toFun p = Real.cos θ * u.partial1.toFun x + -Real.sin θ * u.partial2.toFun x at hd1
    change (u.euclidAct θ a).partial2.toFun p = Real.sin θ * u.partial1.toFun x + Real.cos θ * u.partial2.toFun x at hd2
    rw [hd1, hd2]
    linear_combination ((u.partial1.toFun x) ^ 2 + (u.partial2.toFun x) ^ 2) * Real.sin_sq_add_cos_sq θ
  unfold dirichletEnergy
  rw [← (measurePreserving_euclidIsom θ a).integral_comp' (f := euclidIsomMeasurableEquiv θ a)]
  exact integral_congr_ae (Eventually.of_forall fun x => by
    simp only [euclidIsomMeasurableEquiv_apply, TestFnR2.euclidAct_eval, hgrad x])

private lemma two_l2Inner_sub_dirichletEnergy_le {m : ℝ} (hm : 0 < m) (f u : TestFnR2) :
    2 * TestFnR2.l2Inner f u - dirichletEnergy m u ≤ TestFnR2.l2Inner f f / m ^ 2 := by
  have h1 : 2 * TestFnR2.l2Inner f u - dirichletEnergy m u =
      ∫ x : ℝ × ℝ, (2 * (f.toFun x * u.toFun x) -
        ((u.partial1.toFun x) ^ 2 + (u.partial2.toFun x) ^ 2 + m ^ 2 * (u.toFun x) ^ 2)) := by
    unfold TestFnR2.l2Inner dirichletEnergy
    rw [← integral_const_mul, ← integral_sub ((f.integrable_mul u).const_mul 2) (dirichletEnergy_integrable m u)]
  rw [h1, show TestFnR2.l2Inner f f / m ^ 2 = ∫ x : ℝ × ℝ, (f.toFun x * f.toFun x) / m ^ 2 from by
    unfold TestFnR2.l2Inner; rw [integral_div]]
  refine integral_mono (((f.integrable_mul u).const_mul 2).sub (dirichletEnergy_integrable m u))
    ((f.integrable_mul f).div_const (m ^ 2)) fun x => ?_
  rw [le_div_iff₀ (sq_pos_of_pos hm)]
  nlinarith [sq_nonneg (m ^ 2 * u.toFun x - f.toFun x), sq_nonneg (u.partial1.toFun x), sq_nonneg (u.partial2.toFun x)]

private lemma dirichletGreenForm_bddAbove {m : ℝ} (hm : 0 < m) (Ω : Set (ℝ × ℝ)) (f : TestFnR2) :
    BddAbove {y : ℝ | ∃ u : TestFnR2, tsupport u.toFun ⊆ Ω ∧ y = 2 * TestFnR2.l2Inner f u - dirichletEnergy m u} :=
  ⟨TestFnR2.l2Inner f f / m ^ 2, fun _ ⟨u, _, hy⟩ => hy ▸ two_l2Inner_sub_dirichletEnergy_le hm f u⟩
private lemma dirichletGreenForm_zero_mem (m : ℝ) (Ω : Set (ℝ × ℝ)) (f : TestFnR2) :
    (0 : ℝ) ∈ {y : ℝ | ∃ u : TestFnR2, tsupport u.toFun ⊆ Ω ∧ y = 2 * TestFnR2.l2Inner f u - dirichletEnergy m u} :=
  ⟨0, by change closure (Function.support fun _ : ℝ × ℝ => (0 : ℝ)) ⊆ Ω; simp [Function.support],
    by simp [TestFnR2.l2Inner, dirichletEnergy_zero]⟩
theorem dirichletGreenForm_nonneg {m : ℝ} (hm : 0 < m) (Ω : Set (ℝ × ℝ)) (f : TestFnR2) :
    0 ≤ dirichletGreenForm m Ω f := le_csSup (dirichletGreenForm_bddAbove hm Ω f) (dirichletGreenForm_zero_mem m Ω f)
theorem dirichletGreenForm_le_l2 {m : ℝ} (hm : 0 < m) (Ω : Set (ℝ × ℝ)) (f : TestFnR2) :
    dirichletGreenForm m Ω f ≤ TestFnR2.l2Inner f f / m ^ 2 :=
  csSup_le ⟨0, dirichletGreenForm_zero_mem m Ω f⟩ fun _ ⟨u, _, hy⟩ => hy ▸ two_l2Inner_sub_dirichletEnergy_le hm f u
/-- **Dirichlet Green Quadratic Form Monotonicity:** enlarging `Ω₁ ⊆ Ω₂` increases `⟨f, (-Δ_Ω + m²)⁻¹ f⟩_{L²}`. -/
theorem dirichletGreenForm_mono {m : ℝ} (hm : 0 < m) {Ω₁ Ω₂ : Set (ℝ × ℝ)} (hsub : Ω₁ ⊆ Ω₂) (f : TestFnR2) :
    dirichletGreenForm m Ω₁ f ≤ dirichletGreenForm m Ω₂ f :=
  csSup_le_csSup (dirichletGreenForm_bddAbove hm Ω₂ f) ⟨0, dirichletGreenForm_zero_mem m Ω₁ f⟩
    fun _ ⟨u, hu, hy⟩ => ⟨u, hu.trans hsub, hy⟩

/-- **Exact `ISO(2)` Covariance of `dirichletGreenForm`:** `C_{g '' Ω}(g^* f, g^* f) = C_Ω(f, f)`. -/
theorem dirichletGreenForm_euclidAct (m θ : ℝ) (a : ℝ × ℝ) (Ω : Set (ℝ × ℝ)) (f : TestFnR2) :
    dirichletGreenForm m (euclidIsom θ a '' Ω) (f.euclidAct θ a) = dirichletGreenForm m Ω f := by
  unfold dirichletGreenForm; congr 1; ext y; constructor
  · rintro ⟨u, hu, rfl⟩
    let v : TestFnR2 := u.euclidAct (-θ) (rot2D (-θ) (-a))
    have huv : v.euclidAct θ a = u := u.euclidAct_inv θ a
    refine ⟨v, fun x hx => ?_, by rw [← huv, TestFnR2.l2Inner_euclidAct, dirichletEnergy_euclidAct]⟩
    have hmem : euclidIsom θ a x ∈ tsupport u.toFun := by
      rw [← huv, TestFnR2.tsupport_euclidAct]; exact mem_image_of_mem _ hx
    obtain ⟨z, hz, hzx⟩ := hu hmem
    exact (euclidIsomHomeomorph θ a).injective hzx ▸ hz
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u.euclidAct θ a, by rw [TestFnR2.tsupport_euclidAct]; exact image_mono hu,
      by rw [TestFnR2.l2Inner_euclidAct, dirichletEnergy_euclidAct]⟩

theorem dirichletGreenForm_pos_of_mem {m : ℝ} (hm : 0 < m) {Ω : Set (ℝ × ℝ)} {f : TestFnR2}
    (hsupp : tsupport f.toFun ⊆ Ω) (hne : ∃ x, f.toFun x ≠ 0) :
    0 < dirichletGreenForm m Ω f := by
  have hI : 0 < TestFnR2.l2Inner f f := TestFnR2.l2Inner_self_pos hne
  have hE : 0 ≤ dirichletEnergy m f := dirichletEnergy_nonneg m f
  let ε : ℝ := TestFnR2.l2Inner f f / (dirichletEnergy m f + 1)
  have hε : 0 < ε := div_pos hI (by linarith)
  have hsupp_ε : tsupport (ε • f).toFun ⊆ Ω :=
    (closure_mono fun x hx => by
      simp only [Function.mem_support, TestFnR2.smul_toFun, ne_eq, mul_eq_zero, not_or] at hx; exact hx.2).trans hsupp
  have hin : TestFnR2.l2Inner f (ε • f) = ε * TestFnR2.l2Inner f f := by
    unfold TestFnR2.l2Inner; rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp [TestFnR2.smul_toFun]; ring)
  have hpos : 0 < 2 * TestFnR2.l2Inner f (ε • f) - dirichletEnergy m (ε • f) := by
    rw [hin, dirichletEnergy_smul]
    have hle : ε * dirichletEnergy m f ≤ TestFnR2.l2Inner f f := by
      dsimp only [ε]; rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
    nlinarith
  exact lt_of_lt_of_le hpos (le_csSup (dirichletGreenForm_bddAbove hm Ω f) ⟨ε • f, hsupp_ε, rfl⟩)

/-! ### 3. Killed Gaussian-Walk Dirichlet Green Bilinear Form (`killedDirichletGreen`) -/

/-- Normalized `SO(2)`-invariant 2D Gaussian transition kernel with step width `σ > 0`. -/
def gaussKernel2D (σ : ℝ) (x y : ℝ × ℝ) : ℝ :=
  (2 * Real.pi * σ ^ 2)⁻¹ * Real.exp (-(((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2) / (2 * σ ^ 2)))
theorem gaussKernel2D_pos {σ : ℝ} (hσ : 0 < σ) (x y : ℝ × ℝ) : 0 < gaussKernel2D σ x y := by unfold gaussKernel2D; positivity
theorem gaussKernel2D_euclidIsom (σ θ : ℝ) (a x y : ℝ × ℝ) :
    gaussKernel2D σ (euclidIsom θ a x) (euclidIsom θ a y) = gaussKernel2D σ x y := by unfold gaussKernel2D; rw [euclidIsom_sq_dist]

private lemma integrable_gaussKernel2D {σ : ℝ} (hσ : 0 < σ) (x : ℝ × ℝ) :
    Integrable (fun y : ℝ × ℝ => gaussKernel2D σ x y) volume := by
  have hb : 0 < (2 * σ ^ 2)⁻¹ := by positivity
  have h1d : ∀ c : ℝ, Integrable (fun t : ℝ => Real.exp (-((2 * σ ^ 2)⁻¹ * (c - t) ^ 2))) volume := fun c =>
    ((integrable_exp_neg_mul_sq hb).comp_sub_right c).congr (Eventually.of_forall fun t => by
      dsimp only [Function.comp_apply]; congr 1; ring)
  rw [Measure.volume_eq_prod]
  exact (((h1d x.1).mul_prod (h1d x.2)).const_mul (2 * Real.pi * σ ^ 2)⁻¹).congr
    (Eventually.of_forall fun y => by dsimp only [gaussKernel2D]; rw [← Real.exp_add]; congr 2; ring)

theorem integral_gaussKernel2D {σ : ℝ} (hσ : 0 < σ) (x : ℝ × ℝ) :
    ∫ y : ℝ × ℝ, gaussKernel2D σ x y = 1 := by
  have h1d : ∀ c : ℝ, ∫ t : ℝ, Real.exp (-((2 * σ ^ 2)⁻¹ * (c - t) ^ 2)) =
      Real.sqrt (2 * Real.pi * σ ^ 2) := fun c => by
    rw [show (fun t : ℝ => Real.exp (-((2 * σ ^ 2)⁻¹ * (c - t) ^ 2))) =
        fun t : ℝ => Real.exp (-(2 * σ ^ 2)⁻¹ * (t - c) ^ 2) from funext fun _ => by congr 1; ring,
      integral_sub_right_eq_self (f := fun s : ℝ => Real.exp (-(2 * σ ^ 2)⁻¹ * s ^ 2)) c,
      integral_gaussian, div_inv_eq_mul]; congr 1; ring
  have hsplit : (fun y : ℝ × ℝ => gaussKernel2D σ x y) = fun y =>
      (2 * Real.pi * σ ^ 2)⁻¹ * (Real.exp (-((2 * σ ^ 2)⁻¹ * (x.1 - y.1) ^ 2)) *
        Real.exp (-((2 * σ ^ 2)⁻¹ * (x.2 - y.2) ^ 2))) := funext fun y => by
    unfold gaussKernel2D; rw [← Real.exp_add]; congr 2; ring
  rw [hsplit, integral_const_mul, Measure.volume_eq_prod,
    integral_prod_mul (f := fun t => Real.exp (-((2 * σ ^ 2)⁻¹ * (x.1 - t) ^ 2)))
      (g := fun t => Real.exp (-((2 * σ ^ 2)⁻¹ * (x.2 - t) ^ 2))),
    h1d x.1, h1d x.2, Real.mul_self_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]

/-- Killed-at-`∂Ω` `n`-step Gaussian transition operator on `Ω ⊆ ℝ²`. -/
def killedStep (σ : ℝ) (Ω : Set (ℝ × ℝ)) : ℕ → (ℝ × ℝ → ℝ) → (ℝ × ℝ → ℝ)
  | 0, g => Ω.indicator g
  | n + 1, g => Ω.indicator (fun x => ∫ y in Ω, gaussKernel2D σ x y * killedStep σ Ω n g y)

private lemma integrableOn_gauss_mul_bdd {σ : ℝ} (hσ : 0 < σ) {Ω : Set (ℝ × ℝ)}
    {h : ℝ × ℝ → ℝ} (hm : Measurable h) (hnn : ∀ y, 0 ≤ h y) {M : ℝ} (hbd : ∀ y, h y ≤ M) (x : ℝ × ℝ) :
    IntegrableOn (fun y => gaussKernel2D σ x y * h y) Ω volume :=
  ((integrable_gaussKernel2D hσ x).mul_const M).integrableOn.mono'
    (((by unfold gaussKernel2D; fun_prop : Continuous _).measurable).mul hm).aestronglyMeasurable
    (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (gaussKernel2D_pos hσ x y).le (hnn y))]
      exact mul_le_mul_of_nonneg_left (hbd y) (gaussKernel2D_pos hσ x y).le)

private lemma killedStep_props {σ : ℝ} (hσ : 0 < σ) {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω)
    {g : TestFnR2} (hg : ∀ x, 0 ≤ g.toFun x) :
    ∀ n : ℕ, Measurable (killedStep σ Ω n g.toFun) ∧ (∀ x, 0 ≤ killedStep σ Ω n g.toFun x) ∧
      (∀ x, killedStep σ Ω n g.toFun x ≤ g.supNorm) := by
  intro n; induction n with
  | zero =>
    refine ⟨g.measurable.indicator hΩ, fun x => indicator_nonneg (fun y _ => hg y) x, fun x => ?_⟩
    by_cases hx : x ∈ Ω <;> simp [killedStep, hx, (le_abs_self _).trans (g.abs_le_supNorm x), g.supNorm_nonneg]
  | succ n ih =>
    obtain ⟨hm, hnn, hbd⟩ := ih
    have hk_cont : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => gaussKernel2D σ p.1 p.2) := by unfold gaussKernel2D; fun_prop
    have hmeas : Measurable (fun x => ∫ y in Ω, gaussKernel2D σ x y * killedStep σ Ω n g.toFun y) :=
      ((hk_cont.measurable.mul (hm.comp measurable_snd)).stronglyMeasurable).integral_prod_right'.measurable
    refine ⟨hmeas.indicator hΩ, fun x => indicator_nonneg (fun z _ =>
      integral_nonneg fun y => mul_nonneg (gaussKernel2D_pos hσ z y).le (hnn y)) x, fun x => ?_⟩
    by_cases hx : x ∈ Ω
    · simp only [killedStep, indicator_of_mem hx]
      calc ∫ y in Ω, gaussKernel2D σ x y * killedStep σ Ω n g.toFun y
          ≤ ∫ y in Ω, gaussKernel2D σ x y * g.supNorm :=
            integral_mono (integrableOn_gauss_mul_bdd hσ hm hnn hbd x)
              ((integrable_gaussKernel2D hσ x).mul_const g.supNorm).integrableOn fun y =>
                mul_le_mul_of_nonneg_left (hbd y) (gaussKernel2D_pos hσ x y).le
        _ ≤ ∫ y : ℝ × ℝ, gaussKernel2D σ x y * g.supNorm :=
            setIntegral_le_integral ((integrable_gaussKernel2D hσ x).mul_const g.supNorm)
              (Eventually.of_forall fun y => mul_nonneg (gaussKernel2D_pos hσ x y).le g.supNorm_nonneg)
        _ = g.supNorm := by rw [integral_mul_const, integral_gaussKernel2D hσ x, one_mul]
    · simp [killedStep, hx, g.supNorm_nonneg]

private lemma killedStep_mono {σ : ℝ} (hσ : 0 < σ) {Ω₁ Ω₂ : Set (ℝ × ℝ)}
    (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂) (hsub : Ω₁ ⊆ Ω₂)
    {g : TestFnR2} (hg : ∀ x, 0 ≤ g.toFun x) :
    ∀ (n : ℕ) (x : ℝ × ℝ), killedStep σ Ω₁ n g.toFun x ≤ killedStep σ Ω₂ n g.toFun x := by
  intro n; induction n with
  | zero => exact fun x => indicator_le_indicator_of_subset hsub (fun y => hg y) x
  | succ n ih =>
    obtain ⟨hm1, hnn1, hbd1⟩ := killedStep_props hσ hΩ₁ hg n
    obtain ⟨hm2, hnn2, hbd2⟩ := killedStep_props hσ hΩ₂ hg n
    intro x; by_cases hx : x ∈ Ω₁
    · simp only [killedStep, indicator_of_mem hx, indicator_of_mem (hsub hx)]
      calc ∫ y in Ω₁, gaussKernel2D σ x y * killedStep σ Ω₁ n g.toFun y
          ≤ ∫ y in Ω₁, gaussKernel2D σ x y * killedStep σ Ω₂ n g.toFun y :=
            integral_mono (integrableOn_gauss_mul_bdd hσ hm1 hnn1 hbd1 x)
              ((integrableOn_gauss_mul_bdd hσ hm2 hnn2 hbd2 x).mono_set hsub) fun y =>
                mul_le_mul_of_nonneg_left (ih y) (gaussKernel2D_pos hσ x y).le
        _ ≤ ∫ y in Ω₂, gaussKernel2D σ x y * killedStep σ Ω₂ n g.toFun y :=
            setIntegral_mono_set (integrableOn_gauss_mul_bdd hσ hm2 hnn2 hbd2 x)
              (Eventually.of_forall fun y => mul_nonneg (gaussKernel2D_pos hσ x y).le (hnn2 y)) hsub.eventuallyLE
    · simp only [killedStep, indicator_of_notMem hx]
      exact indicator_nonneg (fun z _ => integral_nonneg fun y => mul_nonneg (gaussKernel2D_pos hσ z y).le (hnn2 y)) x

private lemma killedStep_euclidIsom (σ θ : ℝ) (a : ℝ × ℝ) (Ω : Set (ℝ × ℝ)) (g : TestFnR2) :
    ∀ (n : ℕ) (x : ℝ × ℝ),
      killedStep σ (euclidIsom θ a '' Ω) n (g.euclidAct θ a).toFun (euclidIsom θ a x) =
        killedStep σ Ω n g.toFun x := by
  have hnot_mem : ∀ x, x ∉ Ω → euclidIsom θ a x ∉ euclidIsom θ a '' Ω := fun x hx ⟨y, hy, hyx⟩ =>
    hx ((euclidIsomHomeomorph θ a).injective hyx ▸ hy)
  intro n; induction n with
  | zero =>
    intro x; by_cases hx : x ∈ Ω
    · simp only [killedStep, indicator_of_mem hx, indicator_of_mem (mem_image_of_mem _ hx), TestFnR2.euclidAct_eval]
    · simp [killedStep, hx, hnot_mem x hx]
  | succ n ih =>
    intro x; by_cases hx : x ∈ Ω
    · simp only [killedStep, indicator_of_mem hx, indicator_of_mem (mem_image_of_mem _ hx)]
      have hmp := (measurePreserving_euclidIsom θ a).restrict_image_emb (euclidIsomMeasurableEquiv θ a).measurableEmbedding Ω
      rw [← hmp.integral_comp (euclidIsomMeasurableEquiv θ a).measurableEmbedding
        (fun y => gaussKernel2D σ (euclidIsom θ a x) y * killedStep σ (euclidIsom θ a '' Ω) n (g.euclidAct θ a).toFun y)]
      exact integral_congr_ae (Eventually.of_forall fun y => by
        change gaussKernel2D σ (euclidIsom θ a x) (euclidIsom θ a y) *
            killedStep σ (euclidIsom θ a '' Ω) n (g.euclidAct θ a).toFun (euclidIsom θ a y) = _
        rw [gaussKernel2D_euclidIsom, ih y])
    · simp [killedStep, hx, hnot_mem x hx]

/-- Killed Gaussian-walk Dirichlet Green bilinear form on `Ω ⊆ ℝ²` with mass `m > 0` and step
scale `σ > 0`, defined as `∑' n, γ^(n+1) ∫_Ω f(x) (P_Ω^n g)(x) dx` where `γ = (1 + m² σ²)⁻¹`. -/
def killedDirichletGreen (m σ : ℝ) (Ω : Set (ℝ × ℝ)) (f g : TestFnR2) : ℝ :=
  ∑' n : ℕ, ((1 + m ^ 2 * σ ^ 2)⁻¹) ^ (n + 1) * ∫ x in Ω, f.toFun x * killedStep σ Ω n g.toFun x

private lemma integrableOn_test_mul_killedStep {σ : ℝ} (hσ : 0 < σ) {Ω : Set (ℝ × ℝ)}
    (hΩ : MeasurableSet Ω) {f g : TestFnR2} (hf : ∀ x, 0 ≤ f.toFun x) (hg : ∀ x, 0 ≤ g.toFun x) (n : ℕ) :
    IntegrableOn (fun x => f.toFun x * killedStep σ Ω n g.toFun x) Ω volume := by
  obtain ⟨hm_n, hnn_n, hbd_n⟩ := killedStep_props hσ hΩ hg n
  exact (f.integrable.mul_const g.supNorm).integrableOn.mono' (f.measurable.mul hm_n).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf x) (hnn_n x))]
      exact mul_le_mul_of_nonneg_left (hbd_n x) (hf x))

private lemma killedDirichletGreen_term_bounds {m σ : ℝ} (hm : 0 < m) (hσ : 0 < σ)
    {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω) {f g : TestFnR2}
    (hf : ∀ x, 0 ≤ f.toFun x) (hg : ∀ x, 0 ≤ g.toFun x) (n : ℕ) :
    0 ≤ ((1 + m ^ 2 * σ ^ 2)⁻¹) ^ (n + 1) * ∫ x in Ω, f.toFun x * killedStep σ Ω n g.toFun x ∧
    ((1 + m ^ 2 * σ ^ 2)⁻¹) ^ (n + 1) * ∫ x in Ω, f.toFun x * killedStep σ Ω n g.toFun x ≤
      ((1 + m ^ 2 * σ ^ 2)⁻¹) ^ (n + 1) * ((∫ x, f.toFun x) * g.supNorm) := by
  obtain ⟨_, hnn_n, hbd_n⟩ := killedStep_props hσ hΩ hg n
  refine ⟨mul_nonneg (by positivity) (integral_nonneg fun x => mul_nonneg (hf x) (hnn_n x)),
    mul_le_mul_of_nonneg_left ?_ (by positivity)⟩
  calc ∫ x in Ω, f.toFun x * killedStep σ Ω n g.toFun x
      ≤ ∫ x in Ω, f.toFun x * g.supNorm :=
        integral_mono (integrableOn_test_mul_killedStep hσ hΩ hf hg n)
          (f.integrable.mul_const g.supNorm).integrableOn fun x => mul_le_mul_of_nonneg_left (hbd_n x) (hf x)
    _ ≤ ∫ x, f.toFun x * g.supNorm :=
        setIntegral_le_integral (f.integrable.mul_const g.supNorm)
          (Eventually.of_forall fun x => mul_nonneg (hf x) g.supNorm_nonneg)
    _ = (∫ x, f.toFun x) * g.supNorm := integral_mul_const _ _

private lemma killedDirichletGreen_summable {m σ : ℝ} (hm : 0 < m) (hσ : 0 < σ)
    {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω) {f g : TestFnR2}
    (hf : ∀ x, 0 ≤ f.toFun x) (hg : ∀ x, 0 ≤ g.toFun x) :
    Summable (fun n : ℕ => ((1 + m ^ 2 * σ ^ 2)⁻¹) ^ (n + 1) *
      ∫ x in Ω, f.toFun x * killedStep σ Ω n g.toFun x) := by
  let γ : ℝ := (1 + m ^ 2 * σ ^ 2)⁻¹
  have hγ_lt : γ < 1 := inv_lt_one_of_one_lt₀ (by nlinarith [mul_pos (sq_pos_of_pos hm) (sq_pos_of_pos hσ)])
  have hgeom : Summable (fun n : ℕ => γ ^ (n + 1) * ((∫ x, f.toFun x) * g.supNorm)) :=
    ((summable_geometric_of_lt_one (by positivity) hγ_lt).mul_right
      (γ * ((∫ x, f.toFun x) * g.supNorm))).congr fun n => by rw [pow_succ γ n]; ring
  exact Summable.of_nonneg_of_le (fun n => (killedDirichletGreen_term_bounds hm hσ hΩ hf hg n).1)
    (fun n => (killedDirichletGreen_term_bounds hm hσ hΩ hf hg n).2) hgeom

theorem killedDirichletGreen_nonneg {m σ : ℝ} (hm : 0 < m) (hσ : 0 < σ)
    {Ω : Set (ℝ × ℝ)} (hΩ : MeasurableSet Ω) {f g : TestFnR2}
    (hf : ∀ x, 0 ≤ f.toFun x) (hg : ∀ x, 0 ≤ g.toFun x) : 0 ≤ killedDirichletGreen m σ Ω f g :=
  tsum_nonneg fun n => (killedDirichletGreen_term_bounds hm hσ hΩ hf hg n).1

/-- **Killed Gaussian-Walk Dirichlet Green Bilinear Monotonicity (`0 ≤ C_{Ω₁}(f, g) ≤ C_{Ω₂}(f, g)`):**
for every mass `m > 0`, scale `σ > 0`, measurable regions `Ω₁ ⊆ Ω₂ ⊆ ℝ²`, and nonnegative test
functions `f, g : TestFnR2`, `killedDirichletGreen m σ Ω₁ f g ≤ killedDirichletGreen m σ Ω₂ f g`. -/
theorem killedDirichletGreen_mono {m σ : ℝ} (hm : 0 < m) (hσ : 0 < σ)
    {Ω₁ Ω₂ : Set (ℝ × ℝ)} (hΩ₁ : MeasurableSet Ω₁) (hΩ₂ : MeasurableSet Ω₂) (hsub : Ω₁ ⊆ Ω₂)
    {f g : TestFnR2} (hf : ∀ x, 0 ≤ f.toFun x) (hg : ∀ x, 0 ≤ g.toFun x) :
    killedDirichletGreen m σ Ω₁ f g ≤ killedDirichletGreen m σ Ω₂ f g := by
  refine Summable.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left ?_ (by positivity))
    (killedDirichletGreen_summable hm hσ hΩ₁ hf hg) (killedDirichletGreen_summable hm hσ hΩ₂ hf hg)
  obtain ⟨_, hnn2, _⟩ := killedStep_props hσ hΩ₂ hg n
  calc ∫ x in Ω₁, f.toFun x * killedStep σ Ω₁ n g.toFun x
      ≤ ∫ x in Ω₁, f.toFun x * killedStep σ Ω₂ n g.toFun x :=
        integral_mono (integrableOn_test_mul_killedStep hσ hΩ₁ hf hg n)
          ((integrableOn_test_mul_killedStep hσ hΩ₂ hf hg n).mono_set hsub) fun x =>
            mul_le_mul_of_nonneg_left (killedStep_mono hσ hΩ₁ hΩ₂ hsub hg n x) (hf x)
    _ ≤ ∫ x in Ω₂, f.toFun x * killedStep σ Ω₂ n g.toFun x :=
        setIntegral_mono_set (integrableOn_test_mul_killedStep hσ hΩ₂ hf hg n)
          (Eventually.of_forall fun x => mul_nonneg (hf x) (hnn2 x)) hsub.eventuallyLE

/-- **Exact `ISO(2)` Covariance of `killedDirichletGreen`:**
`C_{g '' Ω}(g^* f, g^* h) = C_Ω(f, h)` for every rotation `θ`, translation `a`, and region `Ω`. -/
theorem killedDirichletGreen_euclidAct (m σ θ : ℝ) (a : ℝ × ℝ) (Ω : Set (ℝ × ℝ)) (f g : TestFnR2) :
    killedDirichletGreen m σ (euclidIsom θ a '' Ω) (f.euclidAct θ a) (g.euclidAct θ a) =
      killedDirichletGreen m σ Ω f g := by
  unfold killedDirichletGreen; refine tsum_congr fun n => congrArg _ ?_
  have hmp := (measurePreserving_euclidIsom θ a).restrict_image_emb
    (euclidIsomMeasurableEquiv θ a).measurableEmbedding Ω
  rw [← hmp.integral_comp (euclidIsomMeasurableEquiv θ a).measurableEmbedding
    (fun x => (f.euclidAct θ a).toFun x *
      killedStep σ (euclidIsom θ a '' Ω) n (g.euclidAct θ a).toFun x)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change (f.euclidAct θ a).toFun (euclidIsom θ a x) *
      killedStep σ (euclidIsom θ a '' Ω) n (g.euclidAct θ a).toFun (euclidIsom θ a x) = _
  rw [TestFnR2.euclidAct_eval, killedStep_euclidIsom]

/-- **Strict Positivity of `killedDirichletGreen`:** for any open region `Ω` containing points
where `f, g ≥ 0` are strictly positive, `0 < killedDirichletGreen m σ Ω f g`. -/
theorem killedDirichletGreen_pos {m σ : ℝ} (hm : 0 < m) (hσ : 0 < σ)
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {f g : TestFnR2}
    (hf : ∀ x, 0 ≤ f.toFun x) (hg : ∀ x, 0 ≤ g.toFun x)
    {x₀ y₀ : ℝ × ℝ} (hx₀ : x₀ ∈ Ω) (hy₀ : y₀ ∈ Ω) (hfx₀ : 0 < f.toFun x₀) (hgy₀ : 0 < g.toFun y₀) :
    0 < killedDirichletGreen m σ Ω f g := by
  have hstep1 : ∀ x ∈ Ω, 0 < killedStep σ Ω 1 g.toFun x := fun x hx => by
    simp only [killedStep, indicator_of_mem hx]
    rw [setIntegral_congr_fun hΩ.measurableSet (f := fun y => gaussKernel2D σ x y * Ω.indicator g.toFun y)
      (g := fun y => gaussKernel2D σ x y * g.toFun y) fun y hy => by simp [hy]]
    have hcont : Continuous (fun y => gaussKernel2D σ x y * g.toFun y) :=
      (by unfold gaussKernel2D; fun_prop : Continuous _).mul g.continuous
    have hint := integrableOn_gauss_mul_bdd (Ω := Ω) hσ g.measurable hg
      (fun y => (le_abs_self _).trans (g.abs_le_supNorm y)) x
    rw [integral_pos_iff_support_of_nonneg (fun y => mul_nonneg (gaussKernel2D_pos hσ x y).le (hg y)) hint,
      Measure.restrict_apply hcont.isOpen_support.measurableSet]
    exact (hcont.isOpen_support.inter hΩ).measure_pos volume
      ⟨y₀, (mul_pos (gaussKernel2D_pos hσ x y₀) hgy₀).ne', hy₀⟩
  obtain ⟨hm1, hnn1, _⟩ := killedStep_props hσ hΩ.measurableSet hg 1
  have hterm1 : 0 < ((1 + m ^ 2 * σ ^ 2)⁻¹) ^ 2 * ∫ x in Ω, f.toFun x * killedStep σ Ω 1 g.toFun x := by
    refine mul_pos (by positivity) ?_
    rw [integral_pos_iff_support_of_nonneg (fun x => mul_nonneg (hf x) (hnn1 x))
      (integrableOn_test_mul_killedStep hσ hΩ.measurableSet hf hg 1)]
    have hsm : MeasurableSet (Function.support fun x => f.toFun x * killedStep σ Ω 1 g.toFun x) :=
      measurableSet_support (f.measurable.mul hm1)
    rw [Measure.restrict_apply hsm]
    refine lt_of_lt_of_le ((f.continuous.isOpen_support.inter hΩ).measure_pos volume ⟨x₀, hfx₀.ne', hx₀⟩)
      (measure_mono fun x ⟨hfx, hxΩ⟩ => ⟨mul_ne_zero hfx (hstep1 x hxΩ).ne', hxΩ⟩)
  exact lt_of_lt_of_le hterm1 (Summable.le_tsum (killedDirichletGreen_summable hm hσ hΩ.measurableSet hf hg) 1
    fun n _ => (killedDirichletGreen_term_bounds hm hσ hΩ.measurableSet hf hg n).1)

end

end SymmetryPhysics.QFT2D.Phi42D
