/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Geometry.Manifold.Bordism
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Smooth Spheres and Real Projective Spaces

This file constructs smooth closed manifold structures and `SingularManifold PUnit ∞` instances
for:
1. Unit spheres `S^n = Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1`, together with the
   smooth fixed-point-free antipodal diffeomorphism `x ↦ -x`.
2. Real projective spaces `ℝℙ^n = S^n / (x ~ -x)`, equipped with their explicit atlas of `n + 1`
   standard affine charts `U_i = {[x] | x_i ≠ 0} → EuclideanSpace ℝ (Fin n)`, together with
   `CompactSpace`, `T2Space`, `ChartedSpace`, `IsManifold (𝓡 n) ω` (and hence `∞`),
   `BoundarylessManifold`, and the smooth local-diffeomorphism covering projection `S^n → ℝℙ^n`.
-/

noncomputable section

open Metric Set Function Topology
open scoped Manifold ContDiff

namespace SymmetryPhysics.Topology.GeometricBordism.Generators

/-! ### 1. Smooth spheres `S^n` -/

/-- The smooth `n`-sphere as the unit sphere in `EuclideanSpace ℝ (Fin (n + 1))`. -/
abbrev SmoothSphere (n : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- Basepoint `e_0 ∈ S^n`. -/
def smoothSphereBasepoint (n : ℕ) : SmoothSphere n :=
  ⟨EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ), by simp⟩

instance (n : ℕ) : Nonempty (SmoothSphere n) := ⟨smoothSphereBasepoint n⟩

instance (n : ℕ) : CompactSpace (SmoothSphere n) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

/-- The `n`-sphere packaged as a smooth closed `SingularManifold` over a point. -/
def smoothSphere (n : ℕ) : SingularManifold PUnit ∞ (𝓡 n) where
  M := SmoothSphere n
  f := fun _ => PUnit.unit
  hf := continuous_const

/-- The antipodal map `x ↦ -x` on `S^n` as a smooth diffeomorphism. -/
def antipodalSphereDiffeomorph (n : ℕ) :
    Diffeomorph (𝓡 n) (𝓡 n) (SmoothSphere n) (SmoothSphere n) ∞ where
  toFun := fun x => -x
  invFun := fun x => -x
  left_inv := neg_neg
  right_inv := neg_neg
  contMDiff_toFun :=
    haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
    contMDiff_neg_sphere
  contMDiff_invFun :=
    haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
      Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
    contMDiff_neg_sphere

@[simp]
theorem antipodalSphereDiffeomorph_apply (n : ℕ) (x : SmoothSphere n) :
    antipodalSphereDiffeomorph n x = -x := rfl

/-- The antipodal diffeomorphism on `S^n` has no fixed points. -/
theorem antipodalSphereDiffeomorph_fixedPointFree (n : ℕ) (x : SmoothSphere n) :
    antipodalSphereDiffeomorph n x ≠ x :=
  (ne_neg_of_mem_unit_sphere ℝ x).symm

/-! ### 2. Real projective spaces `ℝℙ^n` -/

/-- Antipodal equivalence relation `x ~ y ↔ x = y ∨ x = -y` on `S^n`. -/
def antipodalSetoid (n : ℕ) : Setoid (SmoothSphere n) where
  r x y := x = y ∨ x = -y
  iseqv :=
    { refl := fun x => Or.inl rfl
      symm := fun {x y} h => by
        rcases h with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (neg_neg y).symm
      trans := fun {x y z} h₁ h₂ => by
        rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl (neg_neg z) }

/-- Real projective space `ℝℙ^n` defined as the quotient of `S^n` by the antipodal relation. -/
def RealProjManifold (n : ℕ) : Type :=
  Quotient (antipodalSetoid n)

instance (n : ℕ) : TopologicalSpace (RealProjManifold n) :=
  inferInstanceAs (TopologicalSpace (Quotient (antipodalSetoid n)))

/-- The canonical two-sheeted covering projection `S^n → ℝℙ^n`. -/
def rpProj (n : ℕ) : SmoothSphere n → RealProjManifold n :=
  Quotient.mk (antipodalSetoid n)

/-- Basepoint `[e_0] ∈ ℝℙ^n`. -/
def rpBasepoint (n : ℕ) : RealProjManifold n :=
  rpProj n (smoothSphereBasepoint n)

instance (n : ℕ) : Nonempty (RealProjManifold n) := ⟨rpBasepoint n⟩

instance (n : ℕ) : CompactSpace (RealProjManifold n) :=
  inferInstanceAs (CompactSpace (Quotient (antipodalSetoid n)))

theorem rpProj_eq_iff {n : ℕ} {x y : SmoothSphere n} :
    rpProj n x = rpProj n y ↔ x = y ∨ x = -y :=
  Quotient.eq'

theorem rpProj_neg (n : ℕ) (x : SmoothSphere n) :
    rpProj n (-x) = rpProj n x :=
  rpProj_eq_iff.mpr (Or.inr rfl)

theorem continuous_rpProj (n : ℕ) : Continuous (rpProj n) :=
  continuous_quotient_mk'

theorem isQuotientMap_rpProj (n : ℕ) : IsQuotientMap (rpProj n) :=
  isQuotientMap_quotient_mk'

theorem rpProj_preimage_image (n : ℕ) (U : Set (SmoothSphere n)) :
    rpProj n ⁻¹' (rpProj n '' U) = U ∪ (fun x : SmoothSphere n => -x) ⁻¹' U := by
  ext x
  simp only [mem_preimage, mem_image, mem_union, rpProj_eq_iff]
  constructor
  · rintro ⟨y, hy, rfl | h⟩
    · exact Or.inl hy
    · right
      simpa [h.symm] using hy
  · rintro (hx | hx)
    · exact ⟨x, hx, Or.inl rfl⟩
    · exact ⟨-x, hx, Or.inr rfl⟩

theorem isOpenMap_rpProj (n : ℕ) : IsOpenMap (rpProj n) := by
  intro U hU
  rw [← (isQuotientMap_rpProj n).isOpen_preimage, rpProj_preimage_image]
  exact hU.union (hU.preimage continuous_neg)

theorem isOpenQuotientMap_rpProj (n : ℕ) : IsOpenQuotientMap (rpProj n) :=
  ⟨Quotient.mk_surjective, continuous_rpProj n, isOpenMap_rpProj n⟩

/-- The symmetric rank-one projector `[x] ↦ (x_i x_j)_{i,j}` embeds `ℝℙ^n` into matrices,
yielding the Hausdorff property. -/
private def rpProjector (n : ℕ) :
    RealProjManifold n → (Fin (n + 1) → Fin (n + 1) → ℝ) :=
  Quotient.lift (fun x i j => x.1 i * x.1 j) (by
    intro x y h
    funext i j
    rcases h with rfl | rfl
    · rfl
    · simp)

private theorem continuous_rpProjector (n : ℕ) : Continuous (rpProjector n) := by
  refine (isQuotientMap_rpProj n).continuous_iff.mpr ?_
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have hc : ∀ k : Fin (n + 1), Continuous (fun x : SmoothSphere n => x.1 k) := fun k =>
    (EuclideanSpace.proj k).continuous.comp continuous_subtype_val
  exact (hc i).mul (hc j)

private theorem injective_rpProjector (n : ℕ) : Injective (rpProjector n) := by
  intro p q hpq
  induction p using Quotient.inductionOn with
  | h x =>
    induction q using Quotient.inductionOn with
    | h y =>
      have hxy : ∀ i j, x.1 i * x.1 j = y.1 i * y.1 j := fun i j =>
        congrFun (congrFun hpq i) j
      have hx_ne : x.1 ≠ 0 := ne_zero_of_mem_unit_sphere x
      obtain ⟨k, hk⟩ : ∃ k : Fin (n + 1), x.1 k ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hx_ne (PiLp.ext hall)
      have hsq : (x.1 k) ^ 2 = (y.1 k) ^ 2 := by
        simpa [sq] using hxy k k
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
      · apply rpProj_eq_iff.mpr; left
        apply Subtype.ext; apply PiLp.ext; intro i
        have hi := hxy i k
        rw [← hpos] at hi
        exact mul_right_cancel₀ hk hi
      · apply rpProj_eq_iff.mpr; right
        apply Subtype.ext; apply PiLp.ext; intro i
        have hi := hxy i k
        rw [show y.1 k = -(x.1 k) by linarith] at hi
        have hi' : x.1 i * x.1 k = (-(y.1 i)) * x.1 k := by linarith
        simpa using mul_right_cancel₀ hk hi'

instance (n : ℕ) : T2Space (RealProjManifold n) :=
  T2Space.of_injective_continuous (injective_rpProjector n) (continuous_rpProjector n)

/-! ### Standard affine charts on `ℝℙ^n` -/

/-- Domain of the `i`-th standard affine chart `U_i = {[x] ∈ ℝℙ^n | x_i ≠ 0}`. -/
def rpChartSource (n : ℕ) (i : Fin (n + 1)) : Set (RealProjManifold n) :=
  {p | Quotient.liftOn p (fun x : SmoothSphere n => x.1 i ≠ 0) (by
    intro x y h
    rcases h with rfl | rfl
    · rfl
    · simp)}

@[simp]
theorem mem_rpChartSource_iff {n : ℕ} {i : Fin (n + 1)} {x : SmoothSphere n} :
    rpProj n x ∈ rpChartSource n i ↔ x.1 i ≠ 0 :=
  Iff.rfl

theorem isOpen_rpChartSource (n : ℕ) (i : Fin (n + 1)) : IsOpen (rpChartSource n i) := by
  rw [← (isQuotientMap_rpProj n).isOpen_preimage]
  have hpre : rpProj n ⁻¹' rpChartSource n i = {x : SmoothSphere n | x.1 i ≠ 0} := rfl
  rw [hpre]
  exact isOpen_ne.preimage ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val)

/-- Raw homogeneous lift `y ↦ (y_0, …, 1, …, y_{n-1}) ∈ ℝ^{n+1}` inserting `1` at index `i`. -/
def rpLiftVec (n : ℕ) (i : Fin (n + 1)) (y : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) i (1 : ℝ) (fun j => y j))

@[simp]
theorem rpLiftVec_apply_self (n : ℕ) (i : Fin (n + 1)) (y : EuclideanSpace ℝ (Fin n)) :
    rpLiftVec n i y i = 1 := by
  simp [rpLiftVec]

@[simp]
theorem rpLiftVec_apply_succAbove (n : ℕ) (i : Fin (n + 1)) (y : EuclideanSpace ℝ (Fin n))
    (j : Fin n) :
    rpLiftVec n i y (i.succAbove j) = y j := by
  simp [rpLiftVec]

theorem rpLiftVec_ne_zero (n : ℕ) (i : Fin (n + 1)) (y : EuclideanSpace ℝ (Fin n)) :
    rpLiftVec n i y ≠ 0 := by
  intro h
  have h1 : rpLiftVec n i y i = 0 := by rw [h]; rfl
  simp at h1

theorem contDiff_rpLiftVec (n : ℕ) (i : Fin (n + 1)) :
    ContDiff ℝ ω (rpLiftVec n i) := by
  have hpi : ContDiff ℝ ω (fun y : EuclideanSpace ℝ (Fin n) =>
      Fin.insertNth (α := fun _ => ℝ) i (1 : ℝ) (fun j => y j)) := by
    rw [contDiff_pi]
    intro k
    refine i.succAboveCases ?_ ?_ k
    · simpa using (contDiff_const : ContDiff ℝ ω (fun _ : EuclideanSpace ℝ (Fin n) => (1 : ℝ)))
    · intro j
      simpa using (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  exact (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.contDiff.comp hpi

/-- Normalized lift `y ↦ rpLiftVec / ‖rpLiftVec‖ ∈ S^n`. -/
def rpNormLift (n : ℕ) (i : Fin (n + 1)) (y : EuclideanSpace ℝ (Fin n)) : SmoothSphere n :=
  ⟨‖rpLiftVec n i y‖⁻¹ • rpLiftVec n i y, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (rpLiftVec_ne_zero n i y))]⟩

theorem contDiff_rpNormLift_val (n : ℕ) (i : Fin (n + 1)) :
    ContDiff ℝ ω (fun y => (rpNormLift n i y : EuclideanSpace ℝ (Fin (n + 1)))) := by
  have hnorm : ContDiff ℝ ω (fun y => ‖rpLiftVec n i y‖) :=
    (contDiff_rpLiftVec n i).norm ℝ (rpLiftVec_ne_zero n i)
  exact (hnorm.inv (fun y => norm_ne_zero_iff.mpr (rpLiftVec_ne_zero n i y))).smul
    (contDiff_rpLiftVec n i)

theorem continuous_rpNormLift (n : ℕ) (i : Fin (n + 1)) :
    Continuous (rpNormLift n i) :=
  continuous_induced_rng.mpr (contDiff_rpNormLift_val n i).continuous

/-- Forward affine coordinate map `[x] ↦ (x_{i.succAbove j} / x_i)_j`. -/
def rpChartToFun (n : ℕ) (i : Fin (n + 1)) :
    RealProjManifold n → EuclideanSpace ℝ (Fin n) :=
  Quotient.lift (fun x : SmoothSphere n =>
    WithLp.toLp 2 (fun j : Fin n => x.1 (i.succAbove j) / x.1 i)) (by
      intro x y h
      rcases h with rfl | rfl
      · rfl
      · apply PiLp.ext; intro j
        simp [neg_div_neg_eq])

@[simp]
theorem rpChartToFun_mk (n : ℕ) (i : Fin (n + 1)) (x : SmoothSphere n) (j : Fin n) :
    rpChartToFun n i (rpProj n x) j = x.1 (i.succAbove j) / x.1 i :=
  rfl

/-- Inverse affine coordinate map `y ↦ [rpNormLift n i y]`. -/
def rpChartInvFun (n : ℕ) (i : Fin (n + 1)) (y : EuclideanSpace ℝ (Fin n)) :
    RealProjManifold n :=
  rpProj n (rpNormLift n i y)

theorem rpChart_left_inv (n : ℕ) (i : Fin (n + 1)) {p : RealProjManifold n}
    (hp : p ∈ rpChartSource n i) :
    rpChartInvFun n i (rpChartToFun n i p) = p := by
  obtain ⟨x, rfl⟩ : ∃ x : SmoothSphere n, rpProj n x = p := Quotient.mk_surjective p
  have hxi : x.1 i ≠ 0 := hp
  have hvec : rpLiftVec n i (rpChartToFun n i (rpProj n x)) = (x.1 i)⁻¹ • x.1 := by
    apply PiLp.ext; intro k
    refine i.succAboveCases ?_ ?_ k
    · simp [inv_mul_cancel₀ hxi]
    · intro j
      simp [div_eq_inv_mul]
  have hxnorm : ‖x.1‖ = 1 := norm_eq_of_mem_sphere x
  have hnorm : ‖rpLiftVec n i (rpChartToFun n i (rpProj n x))‖ = |x.1 i|⁻¹ := by
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_inv, hxnorm, mul_one]
  have hsmul : (rpNormLift n i (rpChartToFun n i (rpProj n x))).1 =
      (|x.1 i| * (x.1 i)⁻¹) • x.1 := by
    change ‖rpLiftVec n i (rpChartToFun n i (rpProj n x))‖⁻¹ •
        rpLiftVec n i (rpChartToFun n i (rpProj n x)) = _
    rw [hnorm, inv_inv, hvec, smul_smul]
  apply rpProj_eq_iff.mpr
  rcases lt_or_gt_of_ne hxi with hneg | hpos
  · right
    apply Subtype.ext
    rw [hsmul, abs_of_neg hneg, neg_mul, mul_inv_cancel₀ hxi]
    simp
  · left
    apply Subtype.ext
    rw [hsmul, abs_of_pos hpos, mul_inv_cancel₀ hxi, one_smul]

theorem rpChart_right_inv (n : ℕ) (i : Fin (n + 1)) (y : EuclideanSpace ℝ (Fin n)) :
    rpChartToFun n i (rpChartInvFun n i y) = y := by
  apply PiLp.ext; intro j
  have hne : ‖rpLiftVec n i y‖ ≠ 0 := norm_ne_zero_iff.mpr (rpLiftVec_ne_zero n i y)
  simp [rpChartInvFun, rpNormLift]
  field_simp [hne]

theorem continuousOn_rpChartToFun (n : ℕ) (i : Fin (n + 1)) :
    ContinuousOn (rpChartToFun n i) (rpChartSource n i) := by
  have hcomp : ContinuousOn (rpChartToFun n i ∘ rpProj n) (rpProj n ⁻¹' rpChartSource n i) := by
    have hpi : ContinuousOn (fun x : SmoothSphere n =>
        fun j : Fin n => x.1 (i.succAbove j) / x.1 i) {x : SmoothSphere n | x.1 i ≠ 0} := by
      rw [continuousOn_pi]
      intro j
      exact (((EuclideanSpace.proj (i.succAbove j)).continuous.comp
        continuous_subtype_val).continuousOn).div
        (((EuclideanSpace.proj i).continuous.comp continuous_subtype_val).continuousOn)
        (fun x hx => hx)
    exact (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp_continuousOn hpi
  intro p hp
  have hU := isOpen_rpChartSource n i
  rw [continuousWithinAt_iff_continuousAt (hU.mem_nhds hp)]
  obtain ⟨x, rfl⟩ : ∃ x : SmoothSphere n, rpProj n x = p := Quotient.mk_surjective p
  have hx : x ∈ rpProj n ⁻¹' rpChartSource n i := hp
  have hcontAt : ContinuousAt (rpChartToFun n i ∘ rpProj n) x :=
    (hcomp x hx).continuousAt ((hU.preimage (continuous_rpProj n)).mem_nhds hx)
  rw [ContinuousAt, _root_.tendsto_nhds]
  intro V hV hmem
  have hpre : (rpChartToFun n i ∘ rpProj n) ⁻¹' V ∈ 𝓝 x :=
    hcontAt (hV.mem_nhds hmem)
  obtain ⟨W, hWsub, hWopen, hxW⟩ := _root_.mem_nhds_iff.mp hpre
  refine _root_.mem_nhds_iff.mpr ⟨rpProj n '' W, ?_, isOpenMap_rpProj n W hWopen, ⟨x, hxW, rfl⟩⟩
  rintro _ ⟨z, hzW, rfl⟩
  exact hWsub hzW

/-- The `i`-th standard affine chart `U_i → ℝ^n` on `ℝℙ^n`. -/
def rpAffineChart (n : ℕ) (i : Fin (n + 1)) :
    OpenPartialHomeomorph (RealProjManifold n) (EuclideanSpace ℝ (Fin n)) where
  toFun := rpChartToFun n i
  invFun := rpChartInvFun n i
  source := rpChartSource n i
  target := Set.univ
  map_source' := fun _ _ => mem_univ _
  map_target' := fun y _ => by
    change (rpNormLift n i y).1 i ≠ 0
    simp [rpNormLift, norm_ne_zero_iff.mpr (rpLiftVec_ne_zero n i y)]
  left_inv' := fun _ hp => rpChart_left_inv n i hp
  right_inv' := fun y _ => rpChart_right_inv n i y
  open_source := isOpen_rpChartSource n i
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_rpChartToFun n i
  continuousOn_invFun :=
    ((continuous_rpProj n).comp (continuous_rpNormLift n i)).continuousOn

theorem rpAffineChart_exists_mem (n : ℕ) (p : RealProjManifold n) :
    ∃ i : Fin (n + 1), p ∈ (rpAffineChart n i).source := by
  obtain ⟨x, rfl⟩ : ∃ x : SmoothSphere n, rpProj n x = p := Quotient.mk_surjective p
  have hx_ne : x.1 ≠ 0 := ne_zero_of_mem_unit_sphere x
  by_contra hall
  push Not at hall
  apply hx_ne
  apply PiLp.ext
  intro i
  have hi : ¬ (x.1 i ≠ 0) := hall i
  exact not_not.mp hi

/-- Charted space structure on `ℝℙ^n` with the finite atlas of `n + 1` standard affine charts. -/
instance instChartedSpaceRealProjManifold (n : ℕ) :
    ChartedSpace (EuclideanSpace ℝ (Fin n)) (RealProjManifold n) where
  atlas := Set.range (rpAffineChart n)
  chartAt p := rpAffineChart n (Classical.choose (rpAffineChart_exists_mem n p))
  mem_chart_source p := Classical.choose_spec (rpAffineChart_exists_mem n p)
  chart_mem_atlas _ := ⟨_, rfl⟩

/-- Explicit rational formula for chart transitions on `ℝℙ^n`. -/
theorem rpAffineChart_transition_eq (n : ℕ) (i j : Fin (n + 1))
    (y : EuclideanSpace ℝ (Fin n)) :
    ((rpAffineChart n i).symm.trans (rpAffineChart n j)) y =
      WithLp.toLp 2 (fun k : Fin n => rpLiftVec n i y (j.succAbove k) / rpLiftVec n i y j) := by
  apply PiLp.ext; intro k
  have hne : ‖rpLiftVec n i y‖⁻¹ ≠ 0 :=
    inv_ne_zero (norm_ne_zero_iff.mpr (rpLiftVec_ne_zero n i y))
  change (‖rpLiftVec n i y‖⁻¹ * rpLiftVec n i y (j.succAbove k)) /
      (‖rpLiftVec n i y‖⁻¹ * rpLiftVec n i y j) = _
  exact mul_div_mul_left _ _ hne

/-- `ℝℙ^n` is a real-analytic (and hence `C^∞` smooth) `n`-manifold. -/
instance instIsManifoldRealProjManifold (n : ℕ) :
    IsManifold (𝓡 n) ω (RealProjManifold n) := by
  refine isManifold_of_contDiffOn (𝓡 n) ω (RealProjManifold n) ?_
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  have hsrc : ((rpAffineChart n i).symm.trans (rpAffineChart n j)).source =
      {y : EuclideanSpace ℝ (Fin n) | rpLiftVec n i y j ≠ 0} := by
    ext y
    have hne : ‖rpLiftVec n i y‖⁻¹ ≠ 0 :=
      inv_ne_zero (norm_ne_zero_iff.mpr (rpLiftVec_ne_zero n i y))
    simp [rpAffineChart, rpChartInvFun, rpNormLift, hne]
  have hfun : ContDiffOn ℝ ω
      (fun y : EuclideanSpace ℝ (Fin n) =>
        WithLp.toLp 2 (fun k : Fin n => rpLiftVec n i y (j.succAbove k) / rpLiftVec n i y j))
      {y : EuclideanSpace ℝ (Fin n) | rpLiftVec n i y j ≠ 0} := by
    refine (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp_contDiffOn ?_
    rw [contDiffOn_pi]
    intro k
    exact (((EuclideanSpace.proj (j.succAbove k)).contDiff.comp
      (contDiff_rpLiftVec n i)).contDiffOn).div
      (((EuclideanSpace.proj j).contDiff.comp (contDiff_rpLiftVec n i)).contDiffOn)
      (fun y hy => hy)
  refine hfun.congr_mono ?_ ?_
  · intro y _
    simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using
      rpAffineChart_transition_eq n i j y
  · intro y hy
    have hy' : y ∈ ((rpAffineChart n i).symm.trans (rpAffineChart n j)).source := by
      simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using hy
    rwa [hsrc] at hy'

/-- `ℝℙ^n` packaged as a smooth closed `SingularManifold` over a point. -/
def rpSingularManifold (n : ℕ) : SingularManifold PUnit ∞ (𝓡 n) where
  M := RealProjManifold n
  f := fun _ => PUnit.unit
  hf := continuous_const

/-! ### Smooth covering projection `S^n → ℝℙ^n` -/

/-- The covering projection `S^n → ℝℙ^n` is `C^∞` smooth. -/
theorem contMDiff_rpProj (n : ℕ) : ContMDiff (𝓡 n) (𝓡 n) ∞ (rpProj n) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  intro x
  obtain ⟨i, hi⟩ := rpAffineChart_exists_mem n (rpProj n x)
  have hchart_mem : rpAffineChart n i ∈ IsManifold.maximalAtlas (𝓡 n) ∞ (RealProjManifold n) :=
    IsManifold.subset_maximalAtlas (⟨i, rfl⟩ : rpAffineChart n i ∈ atlas _ (RealProjManifold n))
  have hU : IsOpen {z : SmoothSphere n | z.1 i ≠ 0} :=
    isOpen_ne.preimage ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val)
  have hrat : ContDiffOn ℝ ∞
      (fun v : EuclideanSpace ℝ (Fin (n + 1)) =>
        WithLp.toLp 2 (fun j : Fin n => v (i.succAbove j) / v i))
      {v | v i ≠ 0} := by
    refine (EuclideanSpace.equiv (Fin n) ℝ).symm.contDiff.comp_contDiffOn ?_
    rw [contDiffOn_pi]
    intro j
    exact ((EuclideanSpace.proj (𝕜 := ℝ) (i.succAbove j)).contDiff.contDiffOn).div
      ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contDiffOn) (fun v hv => hv)
  have hcoord : ContMDiffAt (𝓡 n) (𝓡 n) ∞
      (fun z : SmoothSphere n =>
        WithLp.toLp 2 (fun j : Fin n => z.1 (i.succAbove j) / z.1 i)) x :=
    ((hrat.contMDiffOn).comp (contMDiff_coe_sphere (m := ∞)).contMDiffOn
      (fun z hz => hz)).contMDiffAt (hU.mem_nhds hi)
  have hsymm : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (rpAffineChart n i).symm
      (WithLp.toLp 2 (fun j : Fin n => x.1 (i.succAbove j) / x.1 i)) :=
    (contMDiffOn_symm_of_mem_maximalAtlas hchart_mem).contMDiffAt
      ((rpAffineChart n i).open_target.mem_nhds (mem_univ _))
  have hcomp : ContMDiffAt (𝓡 n) (𝓡 n) ∞
      (fun z : SmoothSphere n =>
        (rpAffineChart n i).symm (WithLp.toLp 2 (fun j : Fin n => z.1 (i.succAbove j) / z.1 i)))
      x :=
    hsymm.comp x hcoord
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hi] with z hz
  exact ((rpAffineChart n i).left_inv (show rpProj n z ∈ (rpAffineChart n i).source from hz)).symm

/-- On each open hemisphere `{z ∈ S^n | 0 < s * z_i}` (`s ∈ {±1}`), the covering projection
`S^n → ℝℙ^n` restricts to a smooth diffeomorphism onto the affine chart `U_i`. -/
def rpHemispherePartialDiffeomorph (n : ℕ) (i : Fin (n + 1)) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    PartialDiffeomorph (𝓡 n) (𝓡 n) (SmoothSphere n) (RealProjManifold n) ∞ :=
  haveI : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have hs_sq : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hlift_mem : ∀ y : EuclideanSpace ℝ (Fin n),
      s • (rpNormLift n i y : EuclideanSpace ℝ (Fin (n + 1))) ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := fun y => by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, hs_abs, one_mul]
    exact norm_eq_of_mem_sphere _
  { toFun := rpProj n
    invFun := fun p => ⟨s • (rpNormLift n i (rpAffineChart n i p) : _), hlift_mem _⟩
    source := {z : SmoothSphere n | 0 < s * z.1 i}
    target := rpChartSource n i
    map_source' := fun z hz => by
      change z.1 i ≠ 0
      intro h0
      simp [h0] at hz
    map_target' := fun p _ => by
      simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, rpNormLift, rpLiftVec_apply_self]
      rw [← mul_assoc, hs_sq, one_mul, mul_one]
      exact inv_pos.mpr (norm_pos_iff.mpr (rpLiftVec_ne_zero n i _))
    left_inv' := fun z hz => by
      have hzi : z.1 i ≠ 0 := by intro h0; simp [h0] at hz
      have hvec : rpLiftVec n i (rpAffineChart n i (rpProj n z)) = (z.1 i)⁻¹ • z.1 := by
        apply PiLp.ext; intro k
        refine i.succAboveCases ?_ ?_ k
        · simp [rpAffineChart, inv_mul_cancel₀ hzi]
        · intro j
          rw [rpLiftVec_apply_succAbove]
          change rpChartToFun n i (rpProj n z) j = _
          simp [div_eq_inv_mul]
      have hnorm : ‖rpLiftVec n i (rpAffineChart n i (rpProj n z))‖ = |z.1 i|⁻¹ := by
        rw [hvec, norm_smul, Real.norm_eq_abs, abs_inv, norm_eq_of_mem_sphere z, mul_one]
      have hsz : s * |z.1 i| * (z.1 i)⁻¹ = 1 := by
        rcases hs with rfl | rfl
        · have hpos : 0 < z.1 i := by simpa using hz
          rw [one_mul, abs_of_pos hpos, mul_inv_cancel₀ hzi]
        · have hneg : z.1 i < 0 := by linarith [show 0 < (-1 : ℝ) * z.1 i from hz]
          rw [abs_of_neg hneg]
          field_simp [hzi]
      apply Subtype.ext
      change s • (‖rpLiftVec n i (rpAffineChart n i (rpProj n z))‖⁻¹ •
        rpLiftVec n i (rpAffineChart n i (rpProj n z))) = z.1
      rw [hnorm, inv_inv, hvec, smul_smul, smul_smul, hsz, one_smul]
    right_inv' := fun p hp => by
      have h1 : rpProj n ⟨s • (rpNormLift n i (rpAffineChart n i p) : _), hlift_mem _⟩ =
          rpProj n (rpNormLift n i (rpAffineChart n i p)) := by
        apply rpProj_eq_iff.mpr
        rcases hs with rfl | rfl
        · left; apply Subtype.ext; simp
        · right; apply Subtype.ext; simp
      rw [h1]
      exact rpChart_left_inv n i hp
    open_source :=
      isOpen_lt continuous_const
        (continuous_const.mul ((EuclideanSpace.proj i).continuous.comp continuous_subtype_val))
    open_target := isOpen_rpChartSource n i
    contMDiffOn_toFun := (contMDiff_rpProj n).contMDiffOn
    contMDiffOn_invFun := by
      have hchart_smooth : ContMDiffOn (𝓡 n) (𝓡 n) ∞
          (rpAffineChart n i) (rpChartSource n i) := by
        have hmem : rpAffineChart n i ∈ IsManifold.maximalAtlas (𝓡 n) ∞ (RealProjManifold n) :=
          IsManifold.subset_maximalAtlas
            (⟨i, rfl⟩ : rpAffineChart n i ∈ atlas _ (RealProjManifold n))
        exact contMDiffOn_of_mem_maximalAtlas hmem
      have hlift : ContDiff ℝ ∞ (fun y : EuclideanSpace ℝ (Fin n) =>
          s • (rpNormLift n i y : EuclideanSpace ℝ (Fin (n + 1)))) :=
        ((contDiff_rpNormLift_val n i).const_smul s).of_le le_top
      have hsec : ContMDiff (𝓡 n) (𝓡 n) ∞
          (Set.codRestrict _ _ hlift_mem : EuclideanSpace ℝ (Fin n) → SmoothSphere n) :=
        hlift.contMDiff.codRestrict_sphere (n := n) hlift_mem
      exact hsec.comp_contMDiffOn hchart_smooth }

/-- The covering projection `S^n → ℝℙ^n` is a `C^∞` local diffeomorphism. -/
theorem isLocalDiffeomorph_rpProj (n : ℕ) :
    IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ (rpProj n) := by
  intro x
  obtain ⟨i, hi⟩ := rpAffineChart_exists_mem n (rpProj n x)
  have hxi : x.1 i ≠ 0 := hi
  rcases lt_or_gt_of_ne hxi with hneg | hpos
  · refine ⟨rpHemispherePartialDiffeomorph n i (-1) (Or.inr rfl), ?_, fun _ _ => rfl⟩
    change 0 < (-1 : ℝ) * x.1 i
    linarith
  · refine ⟨rpHemispherePartialDiffeomorph n i 1 (Or.inl rfl), ?_, fun _ _ => rfl⟩
    change 0 < (1 : ℝ) * x.1 i
    linarith

/-! ### Concrete instantiations and sanity checks -/

/-- The smooth circle `S¹` as a closed `1`-dimensional `SingularManifold` over a point. -/
def smoothS1 : SingularManifold PUnit ∞ (𝓡 1) := smoothSphere 1

/-- The smooth `2`-sphere `S²` as a closed `2`-dimensional `SingularManifold` over a point. -/
def smoothS2 : SingularManifold PUnit ∞ (𝓡 2) := smoothSphere 2

/-- The real projective plane `ℝℙ²` as a closed `2`-dimensional `SingularManifold` over a point. -/
def smoothRP2 : SingularManifold PUnit ∞ (𝓡 2) := rpSingularManifold 2

/-- Real projective `4`-space `ℝℙ⁴` as a closed `4`-dimensional `SingularManifold` over a point. -/
def smoothRP4 : SingularManifold PUnit ∞ (𝓡 4) := rpSingularManifold 4

theorem rpProj_surjective (n : ℕ) : Surjective (rpProj n) := Quotient.mk_surjective

/-- For `n ≥ 1`, `ℝℙ^n` has at least two distinct points (`[e_0] ≠ [e_1]`). -/
instance instNontrivialRealProjManifold (n : ℕ) : Nontrivial (RealProjManifold (n + 1)) := by
  let e0 : SmoothSphere (n + 1) := ⟨EuclideanSpace.single 0 1, by simp⟩
  let e1 : SmoothSphere (n + 1) := ⟨EuclideanSpace.single 1 1, by simp⟩
  refine ⟨rpProj (n + 1) e0, rpProj (n + 1) e1, ?_⟩
  intro h
  rcases rpProj_eq_iff.mp h with heq | hneg
  · have h0 := congrArg (fun x : SmoothSphere (n + 1) => x.1 0) heq
    simp [e0, e1] at h0
  · have h0 := congrArg (fun x : SmoothSphere (n + 1) => x.1 0) hneg
    simp [e0, e1] at h0

end SymmetryPhysics.Topology.GeometricBordism.Generators
