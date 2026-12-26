/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Circle
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.ThomSpaces

/-!
# Smooth Complex Projective Spaces `ℂℙ^n` and Their Tautological Line Bundles

This module constructs:
1. **Smooth manifold structure on `ComplexProjManifold n` (`ℂℙ^n`):** quotient of the unit sphere
   `S^{2n+1} ⊂ ℂ^{n+1}` by the free isometric `Circle` (`U(1)`) action, equipped with
   `CompactSpace`, `T2Space`, `ChartedSpace (EuclideanSpace ℝ (Fin (2 * n)))`,
   `IsManifold (𝓡 (2 * n)) ω` (hence `∞`), and `BoundarylessManifold (𝓡 (2 * n))` via
   homogeneous affine charts `z_i ≠ 0`.
2. **Tautological complex line bundle `TautComplexLineFiber n`:** rank-2 real
   `VectorBundle ℝ (EuclideanSpace ℝ (Fin 2))` over `ComplexProjManifold n` with continuous
   fiber norm `continuous_tautComplexLineFiber_norm`.
3. **Sphere bundle identification:**
   - `sphereTautComplexLineHomeomorphSphere : SphereBundle _ (TautComplexLineFiber n) ≃ₜ SmoothSphere (2 * n + 1)`
   - `cpZeroHomeomorphPUnit : ComplexProjManifold 0 ≃ₜ PUnit`
-/

noncomputable section

open Metric Set Function Topology FiberBundle
open scoped Manifold ContDiff BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.ComplexProj

open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.Thom

/-! ### 1. Real-Linear Isometries `ℂ^n ≃ₗᵢ[ℝ] ℝ^{2n}` and Complex Unit Spheres -/

def mkCircle (c : ℂ) (hc : ‖c‖ = 1) : Circle :=
  ⟨c, by show c ∈ Metric.sphere (0 : ℂ) 1; rw [mem_sphere_zero_iff_norm]; exact hc⟩

lemma circle_mul_star (u : Circle) : (u : ℂ) * star (u : ℂ) = 1 := by
  rw [RCLike.star_def, Complex.mul_conj', Circle.norm_coe]; simp

lemma circle_star_mul (u : Circle) : star (u : ℂ) * (u : ℂ) = 1 := by
  rw [mul_comm, circle_mul_star]

/-- Real-linear isometry `ℂ ≃ₗᵢ[ℝ] ℝ^2` mapping `c ↦ (c.re, c.im)`. -/
def complexToRealOne : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun c := WithLp.toLp 2 ![c.re, c.im]
  invFun v := ⟨v 0, v 1⟩
  map_add' _ _ := by apply PiLp.ext; intro i; fin_cases i <;> simp
  map_smul' _ _ := by apply PiLp.ext; intro i; fin_cases i <;> simp
  left_inv _ := Complex.ext rfl rfl
  right_inv _ := by apply PiLp.ext; intro i; fin_cases i <;> rfl
  norm_map' c := by
    change ‖WithLp.toLp 2 ![c.re, c.im]‖ = ‖c‖
    have hsq : ‖WithLp.toLp 2 ![c.re, c.im]‖ ^ 2 = ‖c‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![c.re, c.im]), norm_nonneg c]

private def complexPart (c : ℂ) (a : Fin 2) : ℝ := if a = 0 then c.re else c.im

/-- Real-linear isometry `ℂ^n ≃ₗᵢ[ℝ] ℝ^{2n}` via `finProdFinEquiv : Fin 2 × Fin n ≃ Fin (2 * n)`. -/
def complexToRealEquiv (n : ℕ) : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (2 * n)) where
  toFun z := WithLp.toLp 2 fun idx =>
    complexPart (z (finProdFinEquiv.symm idx).2) (finProdFinEquiv.symm idx).1
  invFun y := WithLp.toLp 2 fun j =>
    ⟨y (finProdFinEquiv (0, j)), y (finProdFinEquiv (1, j))⟩
  map_add' _ _ := by apply PiLp.ext; intro idx; change complexPart (_ + _) _ = complexPart _ _ + complexPart _ _; dsimp only [complexPart]; split_ifs <;> simp
  map_smul' _ _ := by apply PiLp.ext; intro idx; change complexPart (_ * _) _ = _ * complexPart _ _; dsimp only [complexPart]; split_ifs <;> simp
  left_inv _ := by apply PiLp.ext; intro j; apply Complex.ext <;> simp [complexPart]
  right_inv y := by
    apply PiLp.ext; intro idx
    change complexPart ⟨y (finProdFinEquiv (0, (finProdFinEquiv.symm idx).2)),
      y (finProdFinEquiv (1, (finProdFinEquiv.symm idx).2))⟩ (finProdFinEquiv.symm idx).1 = y idx
    rcases h : finProdFinEquiv.symm idx with ⟨a, j⟩
    have hidx : finProdFinEquiv (a, j) = idx := by rw [← h, Equiv.apply_symm_apply]
    fin_cases a <;> exact congrArg y.ofLp hidx
  norm_map' z := by
    change ‖WithLp.toLp 2 fun idx : Fin (2 * n) =>
      complexPart (z (finProdFinEquiv.symm idx).2) (finProdFinEquiv.symm idx).1‖ = ‖z‖
    have hsq : ‖WithLp.toLp 2 fun idx : Fin (2 * n) =>
        complexPart (z (finProdFinEquiv.symm idx).2) (finProdFinEquiv.symm idx).1‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← finProdFinEquiv.sum_comp,
        Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Equiv.symm_apply_apply, complexPart, ↓reduceIte, Fin.isValue, one_ne_zero, Real.norm_eq_abs, sq_abs]
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    nlinarith [norm_nonneg z, norm_nonneg (WithLp.toLp 2 fun idx : Fin (2 * n) =>
      complexPart (z (finProdFinEquiv.symm idx).2) (finProdFinEquiv.symm idx).1)]

/-- The unit sphere `S^{2n+1} ⊂ ℂ^{n+1}`. -/
abbrev ComplexSphere (n : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1

/-- Basepoint `e_0 ∈ S^{2n+1} ⊂ ℂ^{n+1}`. -/
def complexSphereBasepoint (n : ℕ) : ComplexSphere n := ⟨EuclideanSpace.single 0 (1 : ℂ), by simp⟩

instance (n : ℕ) : Nonempty (ComplexSphere n) := ⟨complexSphereBasepoint n⟩
instance (n : ℕ) : CompactSpace (ComplexSphere n) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)

/-- Homeomorphism `ComplexSphere n ≃ₜ SmoothSphere (2 * n + 1)`. -/
def complexSphereHomeomorphSmoothSphere (n : ℕ) : ComplexSphere n ≃ₜ SmoothSphere (2 * n + 1) :=
  let e : EuclideanSpace ℂ (Fin (n + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin ((2 * n + 1) + 1)) :=
    (complexToRealEquiv (n + 1)).trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (by omega : 2 * (n + 1) = (2 * n + 1) + 1)))
  { toFun := fun z => ⟨e z.1, by rw [Metric.mem_sphere, dist_zero_right, e.norm_map]; exact norm_eq_of_mem_sphere z⟩
    invFun := fun x => ⟨e.symm x.1, by rw [Metric.mem_sphere, dist_zero_right, e.symm.norm_map]; exact norm_eq_of_mem_sphere x⟩
    left_inv := fun z => Subtype.ext (e.symm_apply_apply z.1)
    right_inv := fun x => Subtype.ext (e.apply_symm_apply x.1)
    continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk fun z => by
      change e z.1 ∈ Metric.sphere 0 1; rw [Metric.mem_sphere, dist_zero_right, e.norm_map]; exact norm_eq_of_mem_sphere z
    continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk fun x => by
      change e.symm x.1 ∈ Metric.sphere 0 1; rw [Metric.mem_sphere, dist_zero_right, e.symm.norm_map]; exact norm_eq_of_mem_sphere x }

/-- Free isometric `Circle` (`U(1)`) action on `ComplexSphere n`. -/
def circleActSphere (n : ℕ) (u : Circle) (z : ComplexSphere n) : ComplexSphere n :=
  ⟨(u : ℂ) • z.1, by rw [Metric.mem_sphere, dist_zero_right, norm_smul, Circle.norm_coe, one_mul]; exact norm_eq_of_mem_sphere z⟩

lemma continuous_circleActSphere (n : ℕ) (u : Circle) : Continuous (circleActSphere n u) :=
  ((continuous_const : Continuous fun _ : ComplexSphere n => (u : ℂ)).smul continuous_subtype_val).subtype_mk _

/-! ### 2. Complex Projective Space `ℂℙ^n` as a Smooth Closed `2n`-Manifold -/

/-- `U(1)`-orbit equivalence relation on `ComplexSphere n`. -/
def cpSetoid (n : ℕ) : Setoid (ComplexSphere n) where
  r z w := ∃ u : Circle, (u : ℂ) • z.1 = w.1
  iseqv :=
    { refl := fun z => ⟨1, by simp⟩
      symm := fun {z w} ⟨u, hu⟩ => ⟨u⁻¹, by
        rw [← hu, Circle.coe_inv_eq_conj, smul_smul, ← RCLike.star_def, circle_star_mul, one_smul]⟩
      trans := fun {z w v} ⟨u₁, h₁⟩ ⟨u₂, h₂⟩ => ⟨u₂ * u₁, by rw [Circle.coe_mul, mul_smul, h₁, h₂]⟩ }

/-- `ComplexProjManifold n` (`ℂℙ^n`) is the quotient `S^{2n+1} / U(1)`. -/
def ComplexProjManifold (n : ℕ) : Type := Quotient (cpSetoid n)
instance (n : ℕ) : TopologicalSpace (ComplexProjManifold n) := inferInstanceAs (TopologicalSpace (Quotient (cpSetoid n)))
/-- Quotient projection `S^{2n+1} → ℂℙ^n`. -/
def cpProj (n : ℕ) : ComplexSphere n → ComplexProjManifold n := Quotient.mk (cpSetoid n)
/-- Basepoint `[e_0] ∈ ℂℙ^n`. -/
def cpBasepoint (n : ℕ) : ComplexProjManifold n := cpProj n (complexSphereBasepoint n)
instance (n : ℕ) : Nonempty (ComplexProjManifold n) := ⟨cpBasepoint n⟩
instance (n : ℕ) : CompactSpace (ComplexProjManifold n) := inferInstanceAs (CompactSpace (Quotient (cpSetoid n)))
lemma cpProj_eq_iff {n : ℕ} {z w : ComplexSphere n} : cpProj n z = cpProj n w ↔ ∃ u : Circle, (u : ℂ) • z.1 = w.1 := Quotient.eq'
lemma continuous_cpProj (n : ℕ) : Continuous (cpProj n) := continuous_quotient_mk'
lemma isQuotientMap_cpProj (n : ℕ) : IsQuotientMap (cpProj n) := isQuotientMap_quotient_mk'

lemma isOpenMap_cpProj (n : ℕ) : IsOpenMap (cpProj n) := by
  intro U hU; rw [← (isQuotientMap_cpProj n).isOpen_preimage]
  have hpre : cpProj n ⁻¹' (cpProj n '' U) = ⋃ u : Circle, circleActSphere n u ⁻¹' U := by
    ext z; simp only [mem_preimage, mem_image, mem_iUnion, cpProj_eq_iff]
    refine ⟨fun ⟨w, hw, u, hu⟩ => ⟨u⁻¹, ?_⟩, fun ⟨u, hu⟩ => ⟨circleActSphere n u z, hu, u⁻¹, ?_⟩⟩
    · have : circleActSphere n u⁻¹ z = w := Subtype.ext (by
        change ((u⁻¹ : Circle) : ℂ) • z.1 = w.1
        rw [← hu, Circle.coe_inv_eq_conj, smul_smul, ← RCLike.star_def, circle_star_mul, one_smul])
      rwa [this]
    · change ((u⁻¹ : Circle) : ℂ) • ((u : ℂ) • z.1) = z.1
      rw [Circle.coe_inv_eq_conj, smul_smul, ← RCLike.star_def, circle_star_mul, one_smul]
  rw [hpre]; exact isOpen_iUnion fun u => hU.preimage (continuous_circleActSphere n u)

/-- Hermitian rank-one projection matrix `[z] ↦ (z_a * conj z_b)_{a, b}`. -/
def cpProjector (n : ℕ) : ComplexProjManifold n → (Fin (n + 1) → Fin (n + 1) → ℂ) :=
  Quotient.lift (fun z a b => z.1 a * star (z.1 b)) fun z w ⟨u, hu⟩ => by
    funext a b
    have hwa : w.1 a = (u : ℂ) * z.1 a := (congrArg (fun v : EuclideanSpace ℂ (Fin (n + 1)) => v a) hu).symm
    have hwb : w.1 b = (u : ℂ) * z.1 b := (congrArg (fun v : EuclideanSpace ℂ (Fin (n + 1)) => v b) hu).symm
    rw [hwa, hwb, star_mul]
    calc z.1 a * star (z.1 b) = ((u : ℂ) * star (u : ℂ)) * (z.1 a * star (z.1 b)) := by rw [circle_mul_star, one_mul]
      _ = (u : ℂ) * z.1 a * (star (z.1 b) * star (u : ℂ)) := by ring

lemma continuous_cpProjector (n : ℕ) : Continuous (cpProjector n) :=
  (isQuotientMap_cpProj n).continuous_iff.mpr <| continuous_pi fun a => continuous_pi fun b =>
    ((EuclideanSpace.proj (𝕜 := ℂ) a).continuous.comp continuous_subtype_val).mul
      (continuous_star.comp ((EuclideanSpace.proj (𝕜 := ℂ) b).continuous.comp continuous_subtype_val))

private lemma injective_cpProjector (n : ℕ) : Injective (cpProjector n) := by
  intro p q hpq
  obtain ⟨z, rfl⟩ : ∃ z, cpProj n z = p := Quotient.mk_surjective p
  obtain ⟨w, rfl⟩ : ∃ w, cpProj n w = q := Quotient.mk_surjective q
  have hzw : ∀ a b, z.1 a * star (z.1 b) = w.1 a * star (w.1 b) := fun a b => congrFun (congrFun hpq a) b
  obtain ⟨k, hk⟩ : ∃ k : Fin (n + 1), z.1 k ≠ 0 := by
    by_contra hall; push Not at hall; exact ne_zero_of_mem_unit_sphere z (PiLp.ext hall)
  have hnorm_eq : ‖w.1 k‖ = ‖z.1 k‖ := by
    have hkk := hzw k k
    simp only [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow] at hkk
    have hsq : ‖z.1 k‖ ^ 2 = ‖w.1 k‖ ^ 2 := Complex.ofReal_injective hkk
    nlinarith [norm_nonneg (z.1 k), norm_nonneg (w.1 k)]
  have hwk : w.1 k ≠ 0 := norm_ne_zero_iff.mp (hnorm_eq ▸ norm_ne_zero_iff.mpr hk)
  let u : Circle := mkCircle (w.1 k / z.1 k) (by rw [norm_div, hnorm_eq, div_self (norm_ne_zero_iff.mpr hk)])
  refine cpProj_eq_iff.mpr ⟨u, PiLp.ext fun a => ?_⟩
  have h1 : (w.1 k / z.1 k) * star (w.1 k) = star (z.1 k) := by
    rw [div_mul_eq_mul_div, ← hzw k k, mul_div_cancel_left₀ _ hk]
  exact mul_right_cancel₀ (star_ne_zero.mpr hwk) <| by
    change ((w.1 k / z.1 k) * z.1 a) * star (w.1 k) = w.1 a * star (w.1 k)
    calc ((w.1 k / z.1 k) * z.1 a) * star (w.1 k) = z.1 a * ((w.1 k / z.1 k) * star (w.1 k)) := by ring
      _ = z.1 a * star (z.1 k) := by rw [h1]
      _ = w.1 a * star (w.1 k) := hzw a k

instance (n : ℕ) : T2Space (ComplexProjManifold n) :=
  T2Space.of_injective_continuous (injective_cpProjector n) (continuous_cpProjector n)

/-! ### 3. Standard Affine Charts and Smooth Manifold Structure on `ℂℙ^n` -/

/-- Domain `U_i = {[z] ∈ ℂℙ^n | z_i ≠ 0}` of the `i`-th affine chart. -/
def cpChartSource (n : ℕ) (i : Fin (n + 1)) : Set (ComplexProjManifold n) :=
  {p | Quotient.liftOn p (fun z : ComplexSphere n => z.1 i ≠ 0) fun z w ⟨u, hu⟩ => by
    have hwi : w.1 i = (u : ℂ) * z.1 i := (congrArg (fun v : EuclideanSpace ℂ (Fin (n + 1)) => v i) hu).symm
    rw [hwi]; exact propext (mul_ne_zero_iff_left (Circle.coe_ne_zero u)).symm}

@[simp] lemma mem_cpChartSource_iff {n : ℕ} {i : Fin (n + 1)} {z : ComplexSphere n} :
    cpProj n z ∈ cpChartSource n i ↔ z.1 i ≠ 0 := Iff.rfl

lemma isOpen_cpChartSource (n : ℕ) (i : Fin (n + 1)) : IsOpen (cpChartSource n i) := by
  rw [← (isQuotientMap_cpProj n).isOpen_preimage]
  exact isOpen_ne.preimage ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp continuous_subtype_val)

/-- Homogeneous lift inserting `1 : ℂ` at index `i`. -/
def cpLiftVec (n : ℕ) (i : Fin (n + 1)) (w : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℂ) i (1 : ℂ) (fun j => w j))

@[simp] lemma cpLiftVec_apply_self (n : ℕ) (i : Fin (n + 1)) (w : EuclideanSpace ℂ (Fin n)) : cpLiftVec n i w i = 1 := by simp [cpLiftVec]
@[simp] lemma cpLiftVec_apply_succAbove (n : ℕ) (i : Fin (n + 1)) (w : EuclideanSpace ℂ (Fin n)) (j : Fin n) : cpLiftVec n i w (i.succAbove j) = w j := by simp [cpLiftVec]
lemma cpLiftVec_ne_zero (n : ℕ) (i : Fin (n + 1)) (w : EuclideanSpace ℂ (Fin n)) : cpLiftVec n i w ≠ 0 := by
  intro h; have h1 : cpLiftVec n i w i = 0 := by rw [h]; rfl
  simp at h1

/-- Normalized lift `w ↦ cpLiftVec / ‖cpLiftVec‖ ∈ S^{2n+1}`. -/
def cpNormLift (n : ℕ) (i : Fin (n + 1)) (w : EuclideanSpace ℂ (Fin n)) : ComplexSphere n :=
  ⟨((‖cpLiftVec n i w‖⁻¹ : ℝ) : ℂ) • cpLiftVec n i w, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (cpLiftVec_ne_zero n i w))]⟩

def piToComplexEuclid (n : ℕ) : (Fin n → ℂ) →L[ℝ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.toContinuousLinearMap { toFun := WithLp.toLp 2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

private lemma continuous_cpLiftVec (n : ℕ) (i : Fin (n + 1)) : Continuous (cpLiftVec n i) :=
  (piToComplexEuclid (n + 1)).continuous.comp <| continuous_pi fun k =>
    i.succAboveCases (by simpa using (continuous_const : Continuous fun _ : EuclideanSpace ℂ (Fin n) => (1 : ℂ)))
      (fun j => by simpa using (EuclideanSpace.proj (𝕜 := ℂ) j).continuous) k

private lemma continuous_cpNormLift (n : ℕ) (i : Fin (n + 1)) : Continuous (cpNormLift n i) :=
  ((Complex.continuous_ofReal.comp ((continuous_norm.comp (continuous_cpLiftVec n i)).inv₀
    fun w => norm_ne_zero_iff.mpr (cpLiftVec_ne_zero n i w))).smul (continuous_cpLiftVec n i)).subtype_mk _

/-- Forward affine coordinate map `[z] ↦ complexToRealEquiv n (z_{i.succAbove j} / z_i)`. -/
def cpChartToFun (n : ℕ) (i : Fin (n + 1)) : ComplexProjManifold n → EuclideanSpace ℝ (Fin (2 * n)) :=
  Quotient.lift (fun z : ComplexSphere n =>
    complexToRealEquiv n (WithLp.toLp 2 fun j : Fin n => z.1 (i.succAbove j) / z.1 i))
    fun z w ⟨u, hu⟩ => by
      congr 1; apply PiLp.ext; intro j
      have h1 : w.1 (i.succAbove j) = (u : ℂ) * z.1 (i.succAbove j) :=
        (congrArg (fun v : EuclideanSpace ℂ (Fin (n + 1)) => v (i.succAbove j)) hu).symm
      have h2 : w.1 i = (u : ℂ) * z.1 i := (congrArg (fun v : EuclideanSpace ℂ (Fin (n + 1)) => v i) hu).symm
      change z.1 (i.succAbove j) / z.1 i = w.1 (i.succAbove j) / w.1 i
      rw [h1, h2, mul_div_mul_left _ _ (Circle.coe_ne_zero u)]

/-- Inverse affine coordinate map `y ↦ [cpNormLift n i ((complexToRealEquiv n).symm y)]`. -/
def cpChartInvFun (n : ℕ) (i : Fin (n + 1)) (y : EuclideanSpace ℝ (Fin (2 * n))) : ComplexProjManifold n :=
  cpProj n (cpNormLift n i ((complexToRealEquiv n).symm y))

/-- The `i`-th standard affine chart `U_i → ℝ^{2n}` on `ℂℙ^n`. -/
def cpAffineChart (n : ℕ) (i : Fin (n + 1)) :
    OpenPartialHomeomorph (ComplexProjManifold n) (EuclideanSpace ℝ (Fin (2 * n))) where
  toFun := cpChartToFun n i
  invFun := cpChartInvFun n i
  source := cpChartSource n i
  target := Set.univ
  map_source' _ _ := mem_univ _
  map_target' y _ := by
    show (cpNormLift n i ((complexToRealEquiv n).symm y)).1 i ≠ 0
    simp only [cpNormLift, PiLp.smul_apply, cpLiftVec_apply_self, smul_eq_mul, mul_one, Complex.ofReal_ne_zero]
    exact inv_ne_zero (norm_ne_zero_iff.mpr (cpLiftVec_ne_zero n i _))
  left_inv' p hp := by
    obtain ⟨z, rfl⟩ : ∃ z, cpProj n z = p := Quotient.mk_surjective p
    have hzi : z.1 i ≠ 0 := hp
    have hvec : cpLiftVec n i ((complexToRealEquiv n).symm (cpChartToFun n i (cpProj n z))) = (z.1 i)⁻¹ • z.1 := by
      apply PiLp.ext; intro k
      refine i.succAboveCases (by simp [inv_mul_cancel₀ hzi]) (fun j => ?_) k
      rw [cpLiftVec_apply_succAbove]
      change ((complexToRealEquiv n).symm (complexToRealEquiv n
        (WithLp.toLp 2 fun j : Fin n => z.1 (i.succAbove j) / z.1 i))) j = (z.1 i)⁻¹ * z.1 (i.succAbove j)
      rw [LinearIsometryEquiv.symm_apply_apply]; exact div_eq_inv_mul _ _
    have hnorm : ‖cpLiftVec n i ((complexToRealEquiv n).symm (cpChartToFun n i (cpProj n z)))‖ = ‖z.1 i‖⁻¹ := by
      rw [hvec, norm_smul, norm_inv, norm_eq_of_mem_sphere z, mul_one]
    let u : Circle := mkCircle (z.1 i / (‖z.1 i‖ : ℂ)) (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hzi)])
    refine cpProj_eq_iff.mpr ⟨u, ?_⟩
    show (u : ℂ) • (((‖cpLiftVec n i ((complexToRealEquiv n).symm (cpChartToFun n i (cpProj n z)))‖⁻¹ : ℝ) : ℂ) •
      cpLiftVec n i ((complexToRealEquiv n).symm (cpChartToFun n i (cpProj n z)))) = z.1
    rw [hnorm, inv_inv, hvec, smul_smul, smul_smul]
    have h1 : (u : ℂ) * (‖z.1 i‖ : ℂ) * (z.1 i)⁻¹ = 1 := by
      change (z.1 i / (‖z.1 i‖ : ℂ)) * (‖z.1 i‖ : ℂ) * (z.1 i)⁻¹ = 1
      rw [div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hzi)), mul_inv_cancel₀ hzi]
    rw [h1, one_smul]
  right_inv' y _ := by
    apply (complexToRealEquiv n).symm.injective
    change (complexToRealEquiv n).symm (complexToRealEquiv n _) = (complexToRealEquiv n).symm y
    rw [LinearIsometryEquiv.symm_apply_apply]; apply PiLp.ext; intro j
    have hne : ((‖cpLiftVec n i ((complexToRealEquiv n).symm y)‖⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (cpLiftVec_ne_zero n i _)))
    simp only [cpNormLift, PiLp.smul_apply, cpLiftVec_apply_succAbove, cpLiftVec_apply_self, smul_eq_mul, mul_one]
    exact mul_div_cancel_left₀ _ hne
  open_source := isOpen_cpChartSource n i
  open_target := isOpen_univ
  continuousOn_toFun := by
    have hcomp : ContinuousOn (cpChartToFun n i ∘ cpProj n) (cpProj n ⁻¹' cpChartSource n i) := by
      refine (complexToRealEquiv n).continuous.comp_continuousOn ((piToComplexEuclid n).continuous.comp_continuousOn ?_)
      rw [continuousOn_pi]; intro j
      exact (((EuclideanSpace.proj (𝕜 := ℂ) (i.succAbove j)).continuous.comp continuous_subtype_val).continuousOn).div
        (((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp continuous_subtype_val).continuousOn) (fun _ hz => hz)
    intro p hp; have hU := isOpen_cpChartSource n i
    rw [continuousWithinAt_iff_continuousAt (hU.mem_nhds hp)]
    obtain ⟨z, rfl⟩ : ∃ z, cpProj n z = p := Quotient.mk_surjective p
    have hcontAt := (hcomp z hp).continuousAt ((hU.preimage (continuous_cpProj n)).mem_nhds hp)
    rw [continuousAt_def]; intro V hV
    obtain ⟨W, hWsub, hWopen, hzW⟩ := _root_.mem_nhds_iff.mp (hcontAt hV)
    exact _root_.mem_nhds_iff.mpr ⟨cpProj n '' W, fun _ ⟨w, hw, h⟩ => h ▸ hWsub hw,
      isOpenMap_cpProj n W hWopen, ⟨z, hzW, rfl⟩⟩
  continuousOn_invFun :=
    ((continuous_cpProj n).comp ((continuous_cpNormLift n i).comp (complexToRealEquiv n).symm.continuous)).continuousOn

lemma cpAffineChart_exists_mem (n : ℕ) (p : ComplexProjManifold n) :
    ∃ i : Fin (n + 1), p ∈ (cpAffineChart n i).source := by
  obtain ⟨z, rfl⟩ : ∃ z, cpProj n z = p := Quotient.mk_surjective p
  by_contra hall; push Not at hall
  exact ne_zero_of_mem_unit_sphere z (PiLp.ext fun i => not_not.mp (hall i))

instance instChartedSpaceComplexProjManifold (n : ℕ) :
    ChartedSpace (EuclideanSpace ℝ (Fin (2 * n))) (ComplexProjManifold n) where
  atlas := Set.range (cpAffineChart n)
  chartAt p := cpAffineChart n (Classical.choose (cpAffineChart_exists_mem n p))
  mem_chart_source p := Classical.choose_spec (cpAffineChart_exists_mem n p)
  chart_mem_atlas _ := ⟨_, rfl⟩

/-- `ℂℙ^n` is a smooth (`C^ω`, hence `C^∞`) `2n`-dimensional manifold without boundary. -/
instance instIsManifoldComplexProjManifold (n : ℕ) :
    IsManifold (𝓡 (2 * n)) ω (ComplexProjManifold n) := by
  refine isManifold_of_contDiffOn (𝓡 (2 * n)) ω (ComplexProjManifold n) ?_
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  let g : EuclideanSpace ℝ (Fin (2 * n)) → EuclideanSpace ℂ (Fin (n + 1)) :=
    fun y => cpLiftVec n i ((complexToRealEquiv n).symm y)
  have hg_smooth : ContDiff ℝ ω g := by
    refine (piToComplexEuclid (n + 1)).contDiff.comp (contDiff_pi.mpr fun k => ?_)
    refine i.succAboveCases (by simpa using (contDiff_const : ContDiff ℝ ω fun _ : EuclideanSpace ℝ (Fin (2 * n)) => (1 : ℂ)))
      (fun a => ?_) k
    simp only [Fin.insertNth_apply_succAbove]
    exact ((EuclideanSpace.proj (𝕜 := ℂ) a).restrictScalars ℝ).contDiff.comp
      (complexToRealEquiv n).symm.toContinuousLinearEquiv.contDiff
  have hfun : ContDiffOn ℝ ω
      (fun y : EuclideanSpace ℝ (Fin (2 * n)) =>
        complexToRealEquiv n (WithLp.toLp 2 fun k : Fin n => g y (j.succAbove k) / g y j)) {y | g y j ≠ 0} := by
    refine (complexToRealEquiv n).toContinuousLinearEquiv.contDiff.comp_contDiffOn
      ((piToComplexEuclid n).contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun k => ?_))
    have hnum : ContDiffOn ℝ ω (fun y => g y (j.succAbove k)) {y | g y j ≠ 0} :=
      (((EuclideanSpace.proj (𝕜 := ℂ) (j.succAbove k)).restrictScalars ℝ).contDiff.comp hg_smooth).contDiffOn
    have hden : ContDiffOn ℝ ω (fun y => g y j) {y | g y j ≠ 0} :=
      (((EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ).contDiff.comp hg_smooth).contDiffOn
    exact hnum.mul (((contDiffOn_inv (𝕜 := ℂ)).restrict_scalars ℝ).comp hden fun _ hy => hy)
  refine hfun.congr_mono ?_ ?_
  · intro y _
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm]
    change complexToRealEquiv n (WithLp.toLp 2 fun k : Fin n =>
      (cpNormLift n i ((complexToRealEquiv n).symm y)).1 (j.succAbove k) /
      (cpNormLift n i ((complexToRealEquiv n).symm y)).1 j) = _
    congr 1; apply PiLp.ext; intro k
    have hne : ((‖g y‖⁻¹ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr (cpLiftVec_ne_zero n i _)))
    change (((‖g y‖⁻¹ : ℝ) : ℂ) * g y (j.succAbove k)) / (((‖g y‖⁻¹ : ℝ) : ℂ) * g y j) = _
    exact mul_div_mul_left _ _ hne
  · intro y hy
    have hy' : cpChartInvFun n i y ∈ cpChartSource n j := by
      simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, cpAffineChart] using hy
    exact right_ne_zero_of_mul (show ((‖g y‖⁻¹ : ℝ) : ℂ) * g y j ≠ 0 from hy')

instance instBoundarylessComplexProjManifold (n : ℕ) :
    BoundarylessManifold (𝓡 (2 * n)) (ComplexProjManifold n) := inferInstance

/-! ### 4. Tautological Complex Line Bundle `TautComplexLineFiber n` -/

/-- The tautological complex line `ℂ · z ⊆ ℂ^{n+1}` over `[z] ∈ ℂℙ^n` as a real submodule. -/
def TautComplexSubmodule (n : ℕ) (p : ComplexProjManifold n) :
    Submodule ℝ (EuclideanSpace ℂ (Fin (n + 1))) where
  carrier := {v | ∀ a : Fin (n + 1), ∑ b : Fin (n + 1), cpProjector n p a b * v b = v a}
  add_mem' {u v} hu hv a := by simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib, hu a, hv a]
  zero_mem' a := by simp
  smul_mem' r {v} hv a := by
    simp only [PiLp.smul_apply, Complex.real_smul]
    calc ∑ b, cpProjector n p a b * ((r : ℂ) * v b)
        = (r : ℂ) * ∑ b, cpProjector n p a b * v b := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = (r : ℂ) * v a := by rw [hv a]

lemma smul_mem_tautComplexSubmodule (n : ℕ) (z : ComplexSphere n) (c : ℂ) :
    c • z.1 ∈ TautComplexSubmodule n (cpProj n z) := by
  intro a
  have hsq : ∑ b : Fin (n + 1), star (z.1 b) * z.1 b = 1 := by
    have h1 := congrArg (· ^ 2) (norm_eq_of_mem_sphere z); rw [EuclideanSpace.norm_sq_eq] at h1
    have h2 : ∑ b : Fin (n + 1), star (z.1 b) * z.1 b = ((∑ b : Fin (n + 1), ‖z.1 b‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun b _ => ?_
      rw [RCLike.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
    rw [h2, h1]; simp
  calc ∑ b, (z.1 a * star (z.1 b)) * (c * z.1 b)
      = c * z.1 a * ∑ b, star (z.1 b) * z.1 b := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = c * z.1 a := by rw [hsq, mul_one]

lemma mem_tautComplexSubmodule_iff (n : ℕ) (z : ComplexSphere n) (v : EuclideanSpace ℂ (Fin (n + 1))) :
    v ∈ TautComplexSubmodule n (cpProj n z) ↔ ∃ c : ℂ, v = c • z.1 := by
  refine ⟨fun hv => ⟨∑ b, star (z.1 b) * v b, PiLp.ext fun a => ?_⟩,
    fun ⟨c, hc⟩ => hc ▸ smul_mem_tautComplexSubmodule n z c⟩
  rw [← hv a]; change ∑ b, (z.1 a * star (z.1 b)) * v b = (∑ b, star (z.1 b) * v b) * z.1 a
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- Fiber of the tautological complex line bundle over `ℂℙ^n`. -/
def TautComplexLineFiber (n : ℕ) (p : ComplexProjManifold n) : Type := ↥(TautComplexSubmodule n p)
instance (n : ℕ) (p : ComplexProjManifold n) : NormedAddCommGroup (TautComplexLineFiber n p) := inferInstanceAs (NormedAddCommGroup ↥(TautComplexSubmodule n p))
instance (n : ℕ) (p : ComplexProjManifold n) : NormedSpace ℝ (TautComplexLineFiber n p) := inferInstanceAs (NormedSpace ℝ ↥(TautComplexSubmodule n p))
/-- Ambient embedding `TotalSpace ℝ^2 (TautComplexLineFiber n) → ℂℙ^n × ℂ^{n+1}`. -/
def cpTautEmbed (n : ℕ) (p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 2)) (TautComplexLineFiber n)) :
    ComplexProjManifold n × EuclideanSpace ℂ (Fin (n + 1)) := (p.1, p.2.1)
instance instTopologicalSpaceTautComplexTotal (n : ℕ) :
    TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 2)) (TautComplexLineFiber n)) :=
  TopologicalSpace.induced (cpTautEmbed n) inferInstance
lemma isInducing_cpTautEmbed (n : ℕ) : IsInducing (cpTautEmbed n) := ⟨rfl⟩
/-- The fiber norm on `TautComplexLineFiber n` is continuous on the total space. -/
lemma continuous_tautComplexLineFiber_norm (n : ℕ) :
    Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 2)) (TautComplexLineFiber n) => ‖p.2‖) :=
  continuous_norm.comp (continuous_snd.comp (isInducing_cpTautEmbed n).continuous)

private def cpTautLift (n : ℕ) (i : Fin (n + 1)) (p : ComplexProjManifold n)
    (w : EuclideanSpace ℝ (Fin 2)) : TautComplexLineFiber n p :=
  ⟨WithLp.toLp 2 fun a => complexToRealOne.symm w * (cpProjector n p a i / cpProjector n p i i), by
    obtain ⟨z, rfl⟩ : ∃ z, cpProj n z = p := Quotient.mk_surjective p
    by_cases hzi : z.1 i = 0
    · have hz0 : (WithLp.toLp 2 fun a => complexToRealOne.symm w *
          (cpProjector n (cpProj n z) a i / cpProjector n (cpProj n z) i i)) = 0 := by
        apply PiLp.ext; intro a; change complexToRealOne.symm w * (z.1 a * star (z.1 i) / (z.1 i * star (z.1 i))) = 0; simp [hzi]
      rw [hz0]; exact (TautComplexSubmodule n (cpProj n z)).zero_mem
    · have heq : (WithLp.toLp 2 fun a => complexToRealOne.symm w *
          (cpProjector n (cpProj n z) a i / cpProjector n (cpProj n z) i i)) =
          (complexToRealOne.symm w / z.1 i) • z.1 := by
        apply PiLp.ext; intro a
        change complexToRealOne.symm w * ((z.1 a * star (z.1 i)) / (z.1 i * star (z.1 i))) = (complexToRealOne.symm w / z.1 i) * z.1 a
        rw [mul_div_mul_right _ _ (star_ne_zero.mpr hzi)]; ring
      rw [heq]; exact smul_mem_tautComplexSubmodule n z _⟩

/-- Local linear trivialization of `TautComplexLineFiber n` over `cpChartSource n i`. -/
def cpTautTriv (n : ℕ) (i : Fin (n + 1)) :
    Bundle.Trivialization (EuclideanSpace ℝ (Fin 2))
      (Bundle.TotalSpace.proj :
        Bundle.TotalSpace (EuclideanSpace ℝ (Fin 2)) (TautComplexLineFiber n) → ComplexProjManifold n) where
  toFun p := (p.1, complexToRealOne (p.2.1 i))
  invFun q := Bundle.TotalSpace.mk q.1 (cpTautLift n i q.1 q.2)
  source := Bundle.TotalSpace.proj ⁻¹' cpChartSource n i
  target := cpChartSource n i ×ˢ Set.univ
  map_source' _ hp := ⟨hp, mem_univ _⟩
  map_target' _ hq := hq.1
  left_inv' p hp := by
    rcases p with ⟨p, v⟩; obtain ⟨z, rfl⟩ : ∃ z, cpProj n z = p := Quotient.mk_surjective p
    have hzi : z.1 i ≠ 0 := hp
    obtain ⟨c, hc⟩ := (mem_tautComplexSubmodule_iff n z v.1).mp v.2
    refine Bundle.TotalSpace.ext rfl (heq_of_eq (Subtype.ext (PiLp.ext fun a => ?_)))
    change complexToRealOne.symm (complexToRealOne (v.1 i)) * ((z.1 a * star (z.1 i)) / (z.1 i * star (z.1 i))) = v.1 a
    rw [LinearIsometryEquiv.symm_apply_apply, mul_div_mul_right _ _ (star_ne_zero.mpr hzi), hc]
    change (c * z.1 i) * (z.1 a / z.1 i) = c * z.1 a; field_simp [hzi]
  right_inv' q hq := by
    rcases q with ⟨p, w⟩; obtain ⟨z, rfl⟩ : ∃ z, cpProj n z = p := Quotient.mk_surjective p
    have hzi : z.1 i ≠ 0 := hq.1; refine Prod.ext rfl ?_
    change complexToRealOne (complexToRealOne.symm w * ((z.1 i * star (z.1 i)) / (z.1 i * star (z.1 i)))) = w
    rw [div_self (mul_ne_zero hzi (star_ne_zero.mpr hzi)), mul_one, LinearIsometryEquiv.apply_symm_apply]
  open_source := (isOpen_cpChartSource n i).preimage (continuous_fst.comp (isInducing_cpTautEmbed n).continuous)
  open_target := (isOpen_cpChartSource n i).prod isOpen_univ
  continuousOn_toFun :=
    ((continuous_fst.comp (isInducing_cpTautEmbed n).continuous).prodMk
      (complexToRealOne.continuous.comp ((EuclideanSpace.proj (𝕜 := ℂ) i).continuous.comp
        (continuous_snd.comp (isInducing_cpTautEmbed n).continuous)))).continuousOn
  continuousOn_invFun := by
    rw [(isInducing_cpTautEmbed n).continuousOn_iff]
    refine continuousOn_fst.prodMk ((piToComplexEuclid (n + 1)).continuous.comp_continuousOn (continuousOn_pi.mpr fun a => ?_))
    have hP : ∀ r c, ContinuousOn (fun q : ComplexProjManifold n × EuclideanSpace ℝ (Fin 2) =>
        cpProjector n q.1 r c) (cpChartSource n i ×ˢ Set.univ) := fun r c =>
      (((continuous_apply c).comp ((continuous_apply r).comp (continuous_cpProjector n))).comp continuous_fst).continuousOn
    refine (complexToRealOne.symm.continuous.comp continuous_snd).continuousOn.mul ((hP a i).div (hP i i) fun q hq => ?_)
    obtain ⟨z, hz⟩ : ∃ z, cpProj n z = q.1 := Quotient.mk_surjective q.1
    have hq1 : q.1 ∈ cpChartSource n i := hq.1; rw [← hz] at hq1 ⊢
    exact mul_ne_zero hq1 (star_ne_zero.mpr hq1)
  baseSet := cpChartSource n i
  open_baseSet := isOpen_cpChartSource n i
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

instance instCpTautTrivIsLinear (n : ℕ) (i : Fin (n + 1)) : (cpTautTriv n i).IsLinear ℝ where
  linear _ _ :=
    { map_add := fun u v => by change complexToRealOne (u.1 i + v.1 i) = complexToRealOne (u.1 i) + complexToRealOne (v.1 i); exact map_add _ _ _
      map_smul := fun r v => by change complexToRealOne (r • v.1 i) = r • complexToRealOne (v.1 i); exact map_smul _ _ _ }

instance instFiberBundleTautComplexLine (n : ℕ) :
    FiberBundle (EuclideanSpace ℝ (Fin 2)) (TautComplexLineFiber n) where
  totalSpaceMk_isInducing' p := by
    rw [isInducing_iff_nhds]; intro v; rw [(isInducing_cpTautEmbed n).nhds_eq_comap, Filter.comap_comap]
    have hcomp : cpTautEmbed n ∘ Bundle.TotalSpace.mk p = fun w : TautComplexLineFiber n p => (p, w.1) := rfl
    rw [hcomp, nhds_prod_eq, Filter.comap_prod]; dsimp only [Function.comp_def, cpTautEmbed]
    rw [Filter.comap_const_of_mem (fun _ ht => mem_of_mem_nhds ht), top_inf_eq]
    exact IsInducing.subtypeVal.nhds_eq_comap (x := (v : ↥(TautComplexSubmodule n p)))
  trivializationAtlas' := Set.range (cpTautTriv n)
  trivializationAt' p := cpTautTriv n (Classical.choose (cpAffineChart_exists_mem n p))
  mem_baseSet_trivializationAt' p := Classical.choose_spec (cpAffineChart_exists_mem n p)
  trivialization_mem_atlas' _ := ⟨_, rfl⟩

private def complexMulToCLM : ℂ →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) where
  toFun c := complexToRealOne.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.mul ℝ ℂ c).comp complexToRealOne.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  map_add' a b := by ext w; change (complexToRealOne ((a + b) * complexToRealOne.symm w)) _ = _; rw [add_mul, map_add]; rfl
  map_smul' r a := by ext w; change (complexToRealOne ((r • a) * complexToRealOne.symm w)) _ = _; rw [smul_mul_assoc, map_smul]; rfl

instance instVectorBundleTautComplexLine (n : ℕ) :
    VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) (TautComplexLineFiber n) where
  trivialization_linear' t ht := by rcases ht.out with ⟨i, rfl⟩; infer_instance
  continuousOn_coordChange' t₁ t₂ ht₁ ht₂ := by
    rcases ht₁.out with ⟨i₁, rfl⟩; rcases ht₂.out with ⟨i₂, rfl⟩
    let φ : ComplexProjManifold n → ℂ := fun p => cpProjector n p i₂ i₁ / cpProjector n p i₁ i₁
    have hφ : ContinuousOn φ (cpChartSource n i₁ ∩ cpChartSource n i₂) := by
      have hP : ∀ r c, ContinuousOn (fun p => cpProjector n p r c) (cpChartSource n i₁ ∩ cpChartSource n i₂) :=
        fun r c => ((continuous_apply c).comp ((continuous_apply r).comp (continuous_cpProjector n))).continuousOn
      refine (hP i₂ i₁).div (hP i₁ i₁) fun p hp => ?_
      obtain ⟨z, rfl⟩ : ∃ z, cpProj n z = p := Quotient.mk_surjective p; exact mul_ne_zero hp.1 (star_ne_zero.mpr hp.1)
    refine (complexMulToCLM.continuous_of_finiteDimensional.comp_continuousOn hφ).congr fun p hp => ?_
    ext w j
    have hcc := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z j)
      (Bundle.Trivialization.coordChangeL_apply' (R := ℝ) (cpTautTriv n i₁) (cpTautTriv n i₂) hp w)
    change (Bundle.Trivialization.coordChangeL ℝ (cpTautTriv n i₁) (cpTautTriv n i₂) p w) j = _
    rw [hcc]; change (complexToRealOne (complexToRealOne.symm w * φ p)) j = (complexToRealOne (φ p * complexToRealOne.symm w)) j
    rw [mul_comm]

/-! ### 5. Sphere Bundle `S(γ_ℂ) ≃ₜ S^{2n+1}` and Thom Space `Th(γ_ℂ) ≃ₜ ℂℙ^{n+1}` -/

/-- The unit sphere bundle of `TautComplexLineFiber n` is homeomorphic to `S^{2n+1}`. -/
def sphereTautComplexLineHomeomorphSphere (n : ℕ) :
    SphereBundle (EuclideanSpace ℝ (Fin 2)) (TautComplexLineFiber n) ≃ₜ SmoothSphere (2 * n + 1) :=
  let eC : SphereBundle (EuclideanSpace ℝ (Fin 2)) (TautComplexLineFiber n) ≃ₜ ComplexSphere n :=
    { toFun := fun s => ⟨s.1.2.1, by rw [Metric.mem_sphere, dist_zero_right]; exact s.2⟩
      invFun := fun z => ⟨Bundle.TotalSpace.mk (cpProj n z)
          ⟨z.1, by simpa using smul_mem_tautComplexSubmodule n z 1⟩, norm_eq_of_mem_sphere z⟩
      left_inv := fun ⟨⟨p, v⟩, hv⟩ => by
        obtain ⟨z, rfl⟩ : ∃ z, cpProj n z = p := Quotient.mk_surjective p
        obtain ⟨c, hc⟩ := (mem_tautComplexSubmodule_iff n z v.1).mp v.2
        have hc_norm : ‖c‖ = 1 := by have h1 : ‖v.1‖ = 1 := hv; rwa [hc, norm_smul, norm_eq_of_mem_sphere z, mul_one] at h1
        have hp_eq : cpProj n ⟨v.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hv⟩ = cpProj n z :=
          (cpProj_eq_iff.mpr ⟨mkCircle c hc_norm, hc.symm⟩).symm
        exact Subtype.ext (Bundle.TotalSpace.ext hp_eq ((Subtype.heq_iff_coe_eq fun _ => by dsimp only; rw [hp_eq]).mpr rfl))
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_snd.comp ((isInducing_cpTautEmbed n).continuous.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := Continuous.subtype_mk (by rw [(isInducing_cpTautEmbed n).continuous_iff]; exact (continuous_cpProj n).prodMk continuous_subtype_val) _ }
  eC.trans (complexSphereHomeomorphSmoothSphere n)

/-- `ℂℙ⁰` is homeomorphic to `PUnit`. -/
def cpZeroHomeomorphPUnit : ComplexProjManifold 0 ≃ₜ PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := cpBasepoint 0
  left_inv p := by
    obtain ⟨z, rfl⟩ : ∃ z, cpProj 0 z = p := Quotient.mk_surjective p
    have hnorm : ‖z.1 0‖ = 1 := by
      have h1 := congrArg (· ^ 2) (norm_eq_of_mem_sphere z)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one] at h1; nlinarith [norm_nonneg (z.1 0)]
    exact cpProj_eq_iff.mpr ⟨mkCircle (z.1 0) hnorm, PiLp.ext fun i => by fin_cases i; simp [complexSphereBasepoint, mkCircle]⟩
  right_inv _ := rfl
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

/-- Concrete sanity check: `ℂℙ¹` is nontrivial (`[e_0] ≠ [e_1]`) and `S(γ_ℂ over ℂℙ¹) ≃ₜ S³`. -/
theorem complexProj_sanity :
    Nonempty (SphereBundle (EuclideanSpace ℝ (Fin 2)) (TautComplexLineFiber 1) ≃ₜ SmoothSphere 3) ∧
    Nontrivial (ComplexProjManifold 1) := by
  refine ⟨⟨sphereTautComplexLineHomeomorphSphere 1⟩, ?_⟩
  let e0 : ComplexSphere 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  let e1 : ComplexSphere 1 := ⟨EuclideanSpace.single 1 1, by simp⟩
  refine ⟨cpProj 1 e0, cpProj 1 e1, fun h => ?_⟩
  obtain ⟨u, hu⟩ := cpProj_eq_iff.mp h
  have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v 0) hu
  simp [e0, e1, Circle.coe_ne_zero u] at h0

end SymmetryPhysics.Topology.GeometricBordism.ComplexProj
