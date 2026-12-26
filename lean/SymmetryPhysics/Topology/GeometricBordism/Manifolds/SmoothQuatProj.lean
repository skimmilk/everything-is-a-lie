/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Quaternion
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.ThomSpaces

/-!
# Smooth Quaternionic Projective Spaces `ℍℙ^n` and Their Tautological Line Bundles

This module constructs:
1. **Smooth manifold structure on `QuatProjManifold n` (`ℍℙ^n`):** quotient of the unit sphere
   `S^{4n+3} ⊂ ℍ^{n+1}` by the free isometric right action of unit quaternions `Sp(1) ≃ SU(2)`,
   equipped with `CompactSpace`, `T2Space`, `ChartedSpace (EuclideanSpace ℝ (Fin (4 * n)))`,
   `IsManifold (𝓡 (4 * n)) ω` (hence `∞`), and `BoundarylessManifold (𝓡 (4 * n))` via
   homogeneous affine charts `z_i ≠ 0`.
2. **Tautological quaternionic line bundle `TautQuatLineFiber n`:** rank-4 real
   `VectorBundle ℝ (EuclideanSpace ℝ (Fin 4))` over `QuatProjManifold n` with continuous
   fiber norm `continuous_tautQuatLineFiber_norm`.
3. **Sphere bundle and basepoint identifications:**
   - `sphereTautQuatLineHomeomorphSphere : SphereBundle _ (TautQuatLineFiber n) ≃ₜ SmoothSphere (4 * n + 3)`
   - `hpZeroHomeomorphPUnit : QuatProjManifold 0 ≃ₜ PUnit`
-/

noncomputable section

open Metric Set Function Topology FiberBundle
open scoped Manifold ContDiff BigOperators Quaternion

namespace SymmetryPhysics.Topology.GeometricBordism.QuatProj

open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.Thom

/-! ### 1. Quaternionic Euclidean Spaces, `Sp(1)`, and `S^{4n+3}` -/

/-- The `L²` normed real space `ℍ^n = PiLp 2 (fun _ : Fin n => ℍ)`. -/
abbrev QuatSpace (n : ℕ) : Type := PiLp 2 (fun _ : Fin n => ℍ)

/-- Unit quaternions `Sp(1) ≃ SU(2)`. -/
abbrev UnitQuat : Type := Metric.sphere (0 : ℍ) 1

lemma quat_mul_star_eq_norm_sq (q : ℍ) : q * star q = ((‖q‖ ^ 2 : ℝ) : ℍ) := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self]; ext <;> simp [Quaternion.normSq_def] <;> ring
lemma quat_star_mul_eq_norm_sq (q : ℍ) : star q * q = ((‖q‖ ^ 2 : ℝ) : ℍ) := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self]; ext <;> simp [Quaternion.normSq_def] <;> ring
lemma unitQuat_mul_star (q : UnitQuat) : q.1 * star q.1 = 1 := by
  rw [quat_mul_star_eq_norm_sq, norm_eq_of_mem_sphere q]; simp
lemma unitQuat_star_mul (q : UnitQuat) : star q.1 * q.1 = 1 := by
  rw [quat_star_mul_eq_norm_sq, norm_eq_of_mem_sphere q]; simp
lemma quat_inv_eq_smul_star (q : ℍ) : q⁻¹ = (‖q‖ ^ 2)⁻¹ • star q := by
  by_cases hq : q = 0
  · subst hq; simp
  · have hns : ‖q‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hq)
    refine mul_left_cancel₀ hq ?_
    rw [mul_inv_cancel₀ hq, mul_smul_comm, quat_mul_star_eq_norm_sq, Algebra.smul_def]
    change (1 : ℍ) = (((‖q‖ ^ 2)⁻¹ : ℝ) : ℍ) * ((‖q‖ ^ 2 : ℝ) : ℍ)
    rw [← Quaternion.coe_mul, inv_mul_cancel₀ hns, Quaternion.coe_one]

/-- Real-linear isometry `ℍ^n ≃ₗᵢ[ℝ] ℝ^{4n}` via `finProdFinEquiv : Fin 4 × Fin n ≃ Fin (4 * n)`. -/
def quatToRealEquiv (n : ℕ) : QuatSpace n ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (4 * n)) where
  toFun z := WithLp.toLp 2 fun idx =>
    Quaternion.linearIsometryEquivTuple (z (finProdFinEquiv.symm idx).2) (finProdFinEquiv.symm idx).1
  invFun y := WithLp.toLp 2 fun j =>
    Quaternion.linearIsometryEquivTuple.symm (WithLp.toLp 2 fun a : Fin 4 => y (finProdFinEquiv (a, j)))
  map_add' _ _ := by apply PiLp.ext; intro idx; change Quaternion.linearIsometryEquivTuple (_ + _) _ = _; rw [map_add]; rfl
  map_smul' (r : ℝ) _ := by apply PiLp.ext; intro idx; change Quaternion.linearIsometryEquivTuple (r • _) _ = _; rw [map_smul]; rfl
  left_inv z := by
    apply PiLp.ext; intro j
    change Quaternion.linearIsometryEquivTuple.symm (WithLp.toLp 2 fun a : Fin 4 =>
      Quaternion.linearIsometryEquivTuple (z (finProdFinEquiv.symm (finProdFinEquiv (a, j))).2)
        (finProdFinEquiv.symm (finProdFinEquiv (a, j))).1) = z j
    simp only [Equiv.symm_apply_apply]
    exact Quaternion.linearIsometryEquivTuple.symm_apply_apply (z j)
  right_inv y := by
    apply PiLp.ext; intro idx
    rcases h : finProdFinEquiv.symm idx with ⟨a, j⟩
    have hidx : finProdFinEquiv (a, j) = idx := by rw [← h, Equiv.apply_symm_apply]
    change Quaternion.linearIsometryEquivTuple (Quaternion.linearIsometryEquivTuple.symm
      (WithLp.toLp 2 fun a' : Fin 4 => y (finProdFinEquiv (a', (finProdFinEquiv.symm idx).2))))
      (finProdFinEquiv.symm idx).1 = y idx
    rw [Quaternion.linearIsometryEquivTuple.apply_symm_apply, h]; exact congrArg y.ofLp hidx
  norm_map' z := by
    change ‖WithLp.toLp 2 fun idx : Fin (4 * n) =>
      Quaternion.linearIsometryEquivTuple (z (finProdFinEquiv.symm idx).2) (finProdFinEquiv.symm idx).1‖ = ‖z‖
    have hsq : ‖WithLp.toLp 2 fun idx : Fin (4 * n) =>
        Quaternion.linearIsometryEquivTuple (z (finProdFinEquiv.symm idx).2) (finProdFinEquiv.symm idx).1‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, PiLp.norm_sq_eq_of_L2, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := congrArg (· ^ 2) (Quaternion.linearIsometryEquivTuple.norm_map (z j))
      rw [EuclideanSpace.norm_sq_eq] at hj
      simpa only [Equiv.symm_apply_apply, Real.norm_eq_abs, sq_abs] using hj
    nlinarith [norm_nonneg z, norm_nonneg (WithLp.toLp 2 fun idx : Fin (4 * n) =>
      Quaternion.linearIsometryEquivTuple (z (finProdFinEquiv.symm idx).2) (finProdFinEquiv.symm idx).1)]

/-- Componentwise right quaternionic multiplication `v · c` on `ℍ^n`. -/
def quatRightMul {n : ℕ} (v : QuatSpace n) (c : ℍ) : QuatSpace n := WithLp.toLp 2 fun j => v j * c
lemma quatRightMul_mul {n : ℕ} (v : QuatSpace n) (c₁ c₂ : ℍ) : quatRightMul (quatRightMul v c₁) c₂ = quatRightMul v (c₁ * c₂) :=
  PiLp.ext fun j => mul_assoc (v j) c₁ c₂
lemma quatRightMul_one {n : ℕ} (v : QuatSpace n) : quatRightMul v 1 = v := PiLp.ext fun j => mul_one (v j)
lemma norm_quatRightMul {n : ℕ} (v : QuatSpace n) (c : ℍ) : ‖quatRightMul v c‖ = ‖v‖ * ‖c‖ := by
  have hsq : ‖quatRightMul v c‖ ^ 2 = (‖v‖ * ‖c‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_; change ‖v j * c‖ ^ 2 = ‖v j‖ ^ 2 * ‖c‖ ^ 2; rw [norm_mul, mul_pow]
  nlinarith [norm_nonneg (quatRightMul v c), mul_nonneg (norm_nonneg v) (norm_nonneg c)]
lemma quatRightMul_injective_right {n : ℕ} {v : QuatSpace n} (hv : v ≠ 0) {c₁ c₂ : ℍ}
    (h : quatRightMul v c₁ = quatRightMul v c₂) : c₁ = c₂ := by
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by by_contra hall; push Not at hall; exact hv (PiLp.ext hall)
  exact mul_left_cancel₀ hk (congrArg (fun w : QuatSpace n => w k) h)
/-- Continuous `ℝ`-linear map `WithLp.toLp 2 : (Fin n → ℍ) →L[ℝ] QuatSpace n`. -/
def piToQuatSpace (n : ℕ) : (Fin n → ℍ) →L[ℝ] QuatSpace n :=
  LinearMap.toContinuousLinearMap { toFun := WithLp.toLp 2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
/-- Continuous `ℝ`-linear coordinate projection `QuatSpace n →L[ℝ] ℍ`. -/
def quatProjCLM {n : ℕ} (i : Fin n) : QuatSpace n →L[ℝ] ℍ :=
  LinearMap.toContinuousLinearMap { toFun := fun v => v i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
lemma continuous_quatRightMul {X : Type*} [TopologicalSpace X] {n : ℕ} {f : X → QuatSpace n} {g : X → ℍ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => quatRightMul (f x) (g x)) :=
  (piToQuatSpace n).continuous.comp (continuous_pi fun j => ((quatProjCLM j).continuous.comp hf).mul hg)
/-- The unit sphere `S^{4n+3} ⊂ ℍ^{n+1}`. -/
abbrev QuatSphere (n : ℕ) : Type := Metric.sphere (0 : QuatSpace (n + 1)) 1
/-- Basepoint `e_0 ∈ S^{4n+3} ⊂ ℍ^{n+1}`. -/
def quatSphereBasepoint (n : ℕ) : QuatSphere n :=
  ⟨WithLp.toLp 2 (Pi.single (0 : Fin (n + 1)) (1 : ℍ)), by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖(WithLp.toLp 2 (Pi.single (0 : Fin (n + 1)) (1 : ℍ)) : QuatSpace (n + 1))‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single (0 : Fin (n + 1))]
      · simp
      · intro j _ hj; simp [Pi.single_eq_of_ne hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    nlinarith [norm_nonneg (WithLp.toLp 2 (Pi.single (0 : Fin (n + 1)) (1 : ℍ)) : QuatSpace (n + 1))]⟩
instance (n : ℕ) : Nonempty (QuatSphere n) := ⟨quatSphereBasepoint n⟩
instance (n : ℕ) : CompactSpace (QuatSphere n) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : QuatSpace (n + 1)) 1)

/-- Homeomorphism `QuatSphere n ≃ₜ SmoothSphere (4 * n + 3)`. -/
def quatSphereHomeomorphSmoothSphere (n : ℕ) : QuatSphere n ≃ₜ SmoothSphere (4 * n + 3) :=
  let e : QuatSpace (n + 1) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin ((4 * n + 3) + 1)) :=
    (quatToRealEquiv (n + 1)).trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr (by omega : 4 * (n + 1) = (4 * n + 3) + 1)))
  { toFun := fun z => ⟨e z.1, by rw [Metric.mem_sphere, dist_zero_right, e.norm_map]; exact norm_eq_of_mem_sphere z⟩
    invFun := fun x => ⟨e.symm x.1, by rw [Metric.mem_sphere, dist_zero_right, e.symm.norm_map]; exact norm_eq_of_mem_sphere x⟩
    left_inv := fun z => Subtype.ext (e.symm_apply_apply z.1)
    right_inv := fun x => Subtype.ext (e.apply_symm_apply x.1)
    continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk fun z => by
      change e z.1 ∈ Metric.sphere 0 1; rw [Metric.mem_sphere, dist_zero_right, e.norm_map]; exact norm_eq_of_mem_sphere z
    continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk fun x => by
      change e.symm x.1 ∈ Metric.sphere 0 1; rw [Metric.mem_sphere, dist_zero_right, e.symm.norm_map]; exact norm_eq_of_mem_sphere x }

/-- Free isometric right `Sp(1)` action on `QuatSphere n`. -/
def sp1ActSphere (n : ℕ) (q : UnitQuat) (z : QuatSphere n) : QuatSphere n :=
  ⟨quatRightMul z.1 q.1, by rw [Metric.mem_sphere, dist_zero_right, norm_quatRightMul, norm_eq_of_mem_sphere z, norm_eq_of_mem_sphere q, mul_one]⟩

lemma continuous_sp1ActSphere (n : ℕ) (q : UnitQuat) : Continuous (sp1ActSphere n q) :=
  (continuous_quatRightMul continuous_subtype_val continuous_const).subtype_mk _

/-! ### 2. Quaternionic Projective Space `ℍℙ^n` as a Smooth Closed `4n`-Manifold -/

/-- Right `Sp(1)`-orbit equivalence relation on `QuatSphere n`. -/
def hpSetoid (n : ℕ) : Setoid (QuatSphere n) where
  r z w := ∃ q : UnitQuat, quatRightMul z.1 q.1 = w.1
  iseqv :=
    { refl := fun z => ⟨⟨1, by simp⟩, quatRightMul_one z.1⟩
      symm := fun {z w} ⟨q, hq⟩ => ⟨⟨star q.1, by rw [Metric.mem_sphere, dist_zero_right, Quaternion.norm_star]; exact norm_eq_of_mem_sphere q⟩, by
        rw [← hq, quatRightMul_mul, unitQuat_mul_star, quatRightMul_one]⟩
      trans := fun {z w v} ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ =>
        ⟨⟨q₁.1 * q₂.1, by rw [Metric.mem_sphere, dist_zero_right, norm_mul, norm_eq_of_mem_sphere q₁, norm_eq_of_mem_sphere q₂, mul_one]⟩,
         by rw [← quatRightMul_mul, h₁, h₂]⟩ }

/-- Quaternionic projective space `ℍℙ^n = S^{4n+3} / Sp(1)`. -/
def QuatProjManifold (n : ℕ) : Type := Quotient (hpSetoid n)
instance (n : ℕ) : TopologicalSpace (QuatProjManifold n) := inferInstanceAs (TopologicalSpace (Quotient (hpSetoid n)))
/-- Quotient projection `S^{4n+3} → ℍℙ^n`. -/
def hpProj (n : ℕ) : QuatSphere n → QuatProjManifold n := Quotient.mk (hpSetoid n)
/-- Basepoint `[e_0] ∈ ℍℙ^n`. -/
def hpBasepoint (n : ℕ) : QuatProjManifold n := hpProj n (quatSphereBasepoint n)
instance (n : ℕ) : Nonempty (QuatProjManifold n) := ⟨hpBasepoint n⟩
instance (n : ℕ) : CompactSpace (QuatProjManifold n) := inferInstanceAs (CompactSpace (Quotient (hpSetoid n)))
lemma hpProj_eq_iff {n : ℕ} {z w : QuatSphere n} : hpProj n z = hpProj n w ↔ ∃ q : UnitQuat, quatRightMul z.1 q.1 = w.1 := Quotient.eq'
lemma continuous_hpProj (n : ℕ) : Continuous (hpProj n) := continuous_quotient_mk'
lemma isQuotientMap_hpProj (n : ℕ) : IsQuotientMap (hpProj n) := isQuotientMap_quotient_mk'

lemma isOpenMap_hpProj (n : ℕ) : IsOpenMap (hpProj n) := by
  intro U hU; rw [← (isQuotientMap_hpProj n).isOpen_preimage]
  have hpre : hpProj n ⁻¹' (hpProj n '' U) = ⋃ q : UnitQuat, sp1ActSphere n q ⁻¹' U := by
    ext z; simp only [mem_preimage, mem_image, mem_iUnion, hpProj_eq_iff]
    refine ⟨fun ⟨w, hw, q, hq⟩ => ?_, fun ⟨q, hq⟩ => ?_⟩
    · let q' : UnitQuat := ⟨star q.1, by rw [Metric.mem_sphere, dist_zero_right, Quaternion.norm_star]; exact norm_eq_of_mem_sphere q⟩
      refine ⟨q', ?_⟩
      have : sp1ActSphere n q' z = w := Subtype.ext (by
        change quatRightMul z.1 (star q.1) = w.1; rw [← hq, quatRightMul_mul, unitQuat_mul_star, quatRightMul_one])
      rwa [this]
    · let q' : UnitQuat := ⟨star q.1, by rw [Metric.mem_sphere, dist_zero_right, Quaternion.norm_star]; exact norm_eq_of_mem_sphere q⟩
      exact ⟨sp1ActSphere n q z, hq, q', by
        change quatRightMul (quatRightMul z.1 q.1) (star q.1) = z.1; rw [quatRightMul_mul, unitQuat_mul_star, quatRightMul_one]⟩
  rw [hpre]; exact isOpen_iUnion fun q => hU.preimage (continuous_sp1ActSphere n q)

/-- Quaternionic Hermitian rank-one projector `[z] ↦ (z_a * star (z_b))_{a, b}`. -/
def hpProjector (n : ℕ) : QuatProjManifold n → (Fin (n + 1) → Fin (n + 1) → ℍ) :=
  Quotient.lift (fun z a b => z.1 a * star (z.1 b)) fun z w ⟨q, hq⟩ => by
    funext a b
    have hwa : w.1 a = z.1 a * q.1 := (congrArg (fun v : QuatSpace (n + 1) => v a) hq).symm
    have hwb : w.1 b = z.1 b * q.1 := (congrArg (fun v : QuatSpace (n + 1) => v b) hq).symm
    rw [hwa, hwb, star_mul, mul_assoc (z.1 a), ← mul_assoc q.1, unitQuat_mul_star, one_mul]

lemma continuous_hpProjector (n : ℕ) : Continuous (hpProjector n) :=
  (isQuotientMap_hpProj n).continuous_iff.mpr <| continuous_pi fun a => continuous_pi fun b =>
    ((quatProjCLM a).continuous.comp continuous_subtype_val).mul
      (continuous_star.comp ((quatProjCLM b).continuous.comp continuous_subtype_val))

private lemma injective_hpProjector (n : ℕ) : Injective (hpProjector n) := by
  intro p q hpq
  obtain ⟨z, rfl⟩ : ∃ z, hpProj n z = p := Quotient.mk_surjective p
  obtain ⟨w, rfl⟩ : ∃ w, hpProj n w = q := Quotient.mk_surjective q
  have hzw : ∀ a b, z.1 a * star (z.1 b) = w.1 a * star (w.1 b) := fun a b => congrFun (congrFun hpq a) b
  obtain ⟨k, hk⟩ : ∃ k : Fin (n + 1), z.1 k ≠ 0 := by
    by_contra hall; push Not at hall; exact ne_zero_of_mem_unit_sphere z (PiLp.ext hall)
  have hnorm_eq : ‖w.1 k‖ = ‖z.1 k‖ := by
    have hkk := hzw k k; rw [quat_mul_star_eq_norm_sq, quat_mul_star_eq_norm_sq] at hkk
    have hsq : ‖z.1 k‖ ^ 2 = ‖w.1 k‖ ^ 2 := Quaternion.coe_injective hkk
    nlinarith [norm_nonneg (z.1 k), norm_nonneg (w.1 k)]
  have hwk : w.1 k ≠ 0 := norm_ne_zero_iff.mp (hnorm_eq ▸ norm_ne_zero_iff.mpr hk)
  let u : UnitQuat := ⟨(z.1 k)⁻¹ * w.1 k, by
    rw [Metric.mem_sphere, dist_zero_right, norm_mul, norm_inv, hnorm_eq, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hk)]⟩
  refine hpProj_eq_iff.mpr ⟨u, PiLp.ext fun a => ?_⟩
  exact mul_right_cancel₀ (star_ne_zero.mpr hwk) <| by
    change (z.1 a * ((z.1 k)⁻¹ * w.1 k)) * star (w.1 k) = w.1 a * star (w.1 k)
    rw [mul_assoc (z.1 a), mul_assoc (z.1 k)⁻¹, ← hzw k k, ← mul_assoc (z.1 k)⁻¹, inv_mul_cancel₀ hk, one_mul, hzw a k]

instance (n : ℕ) : T2Space (QuatProjManifold n) :=
  T2Space.of_injective_continuous (injective_hpProjector n) (continuous_hpProjector n)

/-! ### 3. Standard Affine Charts and Smooth Manifold Structure on `ℍℙ^n` -/

/-- Domain `U_i = {[z] ∈ ℍℙ^n | z_i ≠ 0}` of the `i`-th affine chart. -/
def hpChartSource (n : ℕ) (i : Fin (n + 1)) : Set (QuatProjManifold n) :=
  {p | Quotient.liftOn p (fun z : QuatSphere n => z.1 i ≠ 0) fun z w ⟨q, hq⟩ => by
    have hwi : w.1 i = z.1 i * q.1 := (congrArg (fun v : QuatSpace (n + 1) => v i) hq).symm
    rw [hwi]; exact propext (mul_ne_zero_iff_right (ne_zero_of_mem_unit_sphere q)).symm}

@[simp] lemma mem_hpChartSource_iff {n : ℕ} {i : Fin (n + 1)} {z : QuatSphere n} : hpProj n z ∈ hpChartSource n i ↔ z.1 i ≠ 0 := Iff.rfl
lemma isOpen_hpChartSource (n : ℕ) (i : Fin (n + 1)) : IsOpen (hpChartSource n i) := by
  rw [← (isQuotientMap_hpProj n).isOpen_preimage]; exact isOpen_ne.preimage ((quatProjCLM i).continuous.comp continuous_subtype_val)
/-- Homogeneous lift inserting `1 : ℍ` at index `i`. -/
def hpLiftVec (n : ℕ) (i : Fin (n + 1)) (w : QuatSpace n) : QuatSpace (n + 1) :=
  WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℍ) i (1 : ℍ) (fun j => w j))
@[simp] lemma hpLiftVec_apply_self (n : ℕ) (i : Fin (n + 1)) (w : QuatSpace n) : hpLiftVec n i w i = 1 := by simp [hpLiftVec]
@[simp] lemma hpLiftVec_apply_succAbove (n : ℕ) (i : Fin (n + 1)) (w : QuatSpace n) (j : Fin n) : hpLiftVec n i w (i.succAbove j) = w j := by simp [hpLiftVec]
lemma hpLiftVec_ne_zero (n : ℕ) (i : Fin (n + 1)) (w : QuatSpace n) : hpLiftVec n i w ≠ 0 := by
  intro h; have h1 : hpLiftVec n i w i = 0 := by rw [h]; rfl
  simp at h1
/-- Normalized lift `w ↦ ‖hpLiftVec‖⁻¹ • hpLiftVec ∈ S^{4n+3}`. -/
def hpNormLift (n : ℕ) (i : Fin (n + 1)) (w : QuatSpace n) : QuatSphere n :=
  ⟨‖hpLiftVec n i w‖⁻¹ • hpLiftVec n i w, by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hpLiftVec_ne_zero n i w))]⟩
private lemma continuous_hpLiftVec (n : ℕ) (i : Fin (n + 1)) : Continuous (hpLiftVec n i) :=
  (piToQuatSpace (n + 1)).continuous.comp <| continuous_pi fun k =>
    i.succAboveCases (by simpa using (continuous_const : Continuous fun _ : QuatSpace n => (1 : ℍ)))
      (fun j => by simp only [Fin.insertNth_apply_succAbove]; exact (quatProjCLM j).continuous) k
private lemma continuous_hpNormLift (n : ℕ) (i : Fin (n + 1)) : Continuous (hpNormLift n i) :=
  (((continuous_norm.comp (continuous_hpLiftVec n i)).inv₀
    fun w => norm_ne_zero_iff.mpr (hpLiftVec_ne_zero n i w)).smul (continuous_hpLiftVec n i)).subtype_mk _
/-- Forward affine coordinate map `[z] ↦ quatToRealEquiv n (z_{i.succAbove j} * z_i⁻¹)`. -/
def hpChartToFun (n : ℕ) (i : Fin (n + 1)) : QuatProjManifold n → EuclideanSpace ℝ (Fin (4 * n)) :=
  Quotient.lift (fun z : QuatSphere n => quatToRealEquiv n (WithLp.toLp 2 fun j : Fin n => z.1 (i.succAbove j) * (z.1 i)⁻¹))
    fun z w ⟨q, hq⟩ => by
      congr 1; apply PiLp.ext; intro j
      have h1 : w.1 (i.succAbove j) = z.1 (i.succAbove j) * q.1 := (congrArg (fun v : QuatSpace (n + 1) => v (i.succAbove j)) hq).symm
      have h2 : w.1 i = z.1 i * q.1 := (congrArg (fun v : QuatSpace (n + 1) => v i) hq).symm
      change z.1 (i.succAbove j) * (z.1 i)⁻¹ = w.1 (i.succAbove j) * (w.1 i)⁻¹
      rw [h1, h2, mul_inv_rev, mul_assoc (z.1 (i.succAbove j)), ← mul_assoc q.1, mul_inv_cancel₀ (ne_zero_of_mem_unit_sphere q), one_mul]
/-- Inverse affine coordinate map `y ↦ [hpNormLift n i ((quatToRealEquiv n).symm y)]`. -/
def hpChartInvFun (n : ℕ) (i : Fin (n + 1)) (y : EuclideanSpace ℝ (Fin (4 * n))) : QuatProjManifold n :=
  hpProj n (hpNormLift n i ((quatToRealEquiv n).symm y))

/-- The `i`-th standard affine chart `U_i → ℝ^{4n}` on `ℍℙ^n`. -/
def hpAffineChart (n : ℕ) (i : Fin (n + 1)) :
    OpenPartialHomeomorph (QuatProjManifold n) (EuclideanSpace ℝ (Fin (4 * n))) where
  toFun := hpChartToFun n i
  invFun := hpChartInvFun n i
  source := hpChartSource n i
  target := Set.univ
  map_source' _ _ := mem_univ _
  map_target' y _ := by
    show (hpNormLift n i ((quatToRealEquiv n).symm y)).1 i ≠ 0
    simp only [hpNormLift, PiLp.smul_apply, hpLiftVec_apply_self]
    exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (hpLiftVec_ne_zero n i _))) one_ne_zero
  left_inv' p hp := by
    obtain ⟨z, rfl⟩ : ∃ z, hpProj n z = p := Quotient.mk_surjective p
    have hzi : z.1 i ≠ 0 := hp
    have hvec : hpLiftVec n i ((quatToRealEquiv n).symm (hpChartToFun n i (hpProj n z))) =
        quatRightMul z.1 (z.1 i)⁻¹ := by
      apply PiLp.ext; intro k
      refine i.succAboveCases (by simp [mul_inv_cancel₀ hzi, quatRightMul]) (fun j => ?_) k
      rw [hpLiftVec_apply_succAbove]
      change ((quatToRealEquiv n).symm (quatToRealEquiv n
        (WithLp.toLp 2 fun j : Fin n => z.1 (i.succAbove j) * (z.1 i)⁻¹))) j = z.1 (i.succAbove j) * (z.1 i)⁻¹
      rw [LinearIsometryEquiv.symm_apply_apply]
    have hnorm : ‖hpLiftVec n i ((quatToRealEquiv n).symm (hpChartToFun n i (hpProj n z)))‖ = ‖z.1 i‖⁻¹ := by
      rw [hvec, norm_quatRightMul, norm_eq_of_mem_sphere z, one_mul, norm_inv]
    let u : UnitQuat := ⟨‖z.1 i‖⁻¹ • z.1 i, by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hzi)]⟩
    refine hpProj_eq_iff.mpr ⟨u, PiLp.ext fun k => ?_⟩
    change (‖hpLiftVec n i ((quatToRealEquiv n).symm (hpChartToFun n i (hpProj n z)))‖⁻¹ •
      hpLiftVec n i ((quatToRealEquiv n).symm (hpChartToFun n i (hpProj n z))) k) * (‖z.1 i‖⁻¹ • z.1 i) = z.1 k
    rw [hnorm, inv_inv, hvec, smul_mul_smul_comm, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hzi), one_smul]
    change (z.1 k * (z.1 i)⁻¹) * z.1 i = z.1 k
    rw [mul_assoc, inv_mul_cancel₀ hzi, mul_one]
  right_inv' y _ := by
    apply (quatToRealEquiv n).symm.injective
    change (quatToRealEquiv n).symm (quatToRealEquiv n _) = (quatToRealEquiv n).symm y
    rw [LinearIsometryEquiv.symm_apply_apply]; apply PiLp.ext; intro j
    have hne : ‖hpLiftVec n i ((quatToRealEquiv n).symm y)‖⁻¹ ≠ 0 :=
      inv_ne_zero (norm_ne_zero_iff.mpr (hpLiftVec_ne_zero n i _))
    simp only [hpNormLift, PiLp.smul_apply, hpLiftVec_apply_succAbove, hpLiftVec_apply_self]
    rw [smul_inv₀, inv_one, smul_mul_smul_comm, mul_inv_cancel₀ hne, one_smul, mul_one]
  open_source := isOpen_hpChartSource n i
  open_target := isOpen_univ
  continuousOn_toFun := by
    have hcomp : ContinuousOn (hpChartToFun n i ∘ hpProj n) (hpProj n ⁻¹' hpChartSource n i) := by
      refine (quatToRealEquiv n).continuous.comp_continuousOn ((piToQuatSpace n).continuous.comp_continuousOn ?_)
      rw [continuousOn_pi]; intro j
      exact (((quatProjCLM (i.succAbove j)).continuous.comp continuous_subtype_val).continuousOn).mul
        ((((quatProjCLM i).continuous.comp continuous_subtype_val).continuousOn).inv₀ fun _ hz => hz)
    intro p hp; have hU := isOpen_hpChartSource n i
    rw [continuousWithinAt_iff_continuousAt (hU.mem_nhds hp)]
    obtain ⟨z, rfl⟩ : ∃ z, hpProj n z = p := Quotient.mk_surjective p
    have hcontAt := (hcomp z hp).continuousAt ((hU.preimage (continuous_hpProj n)).mem_nhds hp)
    rw [continuousAt_def]; intro V hV
    obtain ⟨W, hWsub, hWopen, hzW⟩ := _root_.mem_nhds_iff.mp (hcontAt hV)
    exact _root_.mem_nhds_iff.mpr ⟨hpProj n '' W, fun _ ⟨w, hw, h⟩ => h ▸ hWsub hw,
      isOpenMap_hpProj n W hWopen, ⟨z, hzW, rfl⟩⟩
  continuousOn_invFun :=
    ((continuous_hpProj n).comp ((continuous_hpNormLift n i).comp (quatToRealEquiv n).symm.continuous)).continuousOn

lemma hpAffineChart_exists_mem (n : ℕ) (p : QuatProjManifold n) :
    ∃ i : Fin (n + 1), p ∈ (hpAffineChart n i).source := by
  obtain ⟨z, rfl⟩ : ∃ z, hpProj n z = p := Quotient.mk_surjective p
  by_contra hall; push Not at hall
  exact ne_zero_of_mem_unit_sphere z (PiLp.ext fun i => not_not.mp (hall i))

instance instChartedSpaceQuatProjManifold (n : ℕ) :
    ChartedSpace (EuclideanSpace ℝ (Fin (4 * n))) (QuatProjManifold n) where
  atlas := Set.range (hpAffineChart n)
  chartAt p := hpAffineChart n (Classical.choose (hpAffineChart_exists_mem n p))
  mem_chart_source p := Classical.choose_spec (hpAffineChart_exists_mem n p)
  chart_mem_atlas _ := ⟨_, rfl⟩

private lemma contDiffOn_quat_inv : ContDiffOn ℝ ω (fun q : ℍ => q⁻¹) {q : ℍ | q ≠ 0} := by
  have hnormSq : ContDiff ℝ ω (fun q : ℍ => ‖q‖ ^ 2) := by
    have heq : (fun q : ℍ => ‖q‖ ^ 2) = fun q => ∑ a : Fin 4, (Quaternion.linearIsometryEquivTuple q a) ^ 2 := by
      funext q; rw [← Quaternion.linearIsometryEquivTuple.norm_map q, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun a _ => by simp [Real.norm_eq_abs, sq_abs]
    rw [heq]; exact ContDiff.sum fun a _ =>
      ((EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.comp Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv.contDiff).pow 2
  have hstar : ContDiff ℝ ω (fun q : ℍ => star q) :=
    (LinearMap.toContinuousLinearMap ({ toFun := star, map_add' := star_add, map_smul' := fun r q => by simp } : ℍ →ₗ[ℝ] ℍ)).contDiff
  exact ((hnormSq.contDiffOn.inv fun q hq => pow_ne_zero 2 (norm_ne_zero_iff.mpr hq)).smul hstar.contDiffOn).congr
    fun q _ => quat_inv_eq_smul_star q

/-- `ℍℙ^n` is a smooth (`C^ω`, hence `C^∞`) `4n`-dimensional manifold without boundary. -/
instance instIsManifoldQuatProjManifold (n : ℕ) :
    IsManifold (𝓡 (4 * n)) ω (QuatProjManifold n) := by
  refine isManifold_of_contDiffOn (𝓡 (4 * n)) ω (QuatProjManifold n) ?_
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
  let g : EuclideanSpace ℝ (Fin (4 * n)) → QuatSpace (n + 1) := fun y => hpLiftVec n i ((quatToRealEquiv n).symm y)
  have hg_smooth : ContDiff ℝ ω g := by
    refine (piToQuatSpace (n + 1)).contDiff.comp (contDiff_pi.mpr fun k => ?_)
    refine i.succAboveCases (by simpa using (contDiff_const : ContDiff ℝ ω fun _ : EuclideanSpace ℝ (Fin (4 * n)) => (1 : ℍ)))
      (fun a => ?_) k
    simp only [Fin.insertNth_apply_succAbove]
    exact (quatProjCLM a).contDiff.comp (quatToRealEquiv n).symm.toContinuousLinearEquiv.contDiff
  have hfun : ContDiffOn ℝ ω
      (fun y : EuclideanSpace ℝ (Fin (4 * n)) =>
        quatToRealEquiv n (WithLp.toLp 2 fun k : Fin n => g y (j.succAbove k) * (g y j)⁻¹)) {y | g y j ≠ 0} := by
    refine (quatToRealEquiv n).toContinuousLinearEquiv.contDiff.comp_contDiffOn
      ((piToQuatSpace n).contDiff.comp_contDiffOn (contDiffOn_pi.mpr fun k => ?_))
    have hnum : ContDiffOn ℝ ω (fun y => g y (j.succAbove k)) {y | g y j ≠ 0} :=
      ((quatProjCLM (j.succAbove k)).contDiff.comp hg_smooth).contDiffOn
    have hden : ContDiffOn ℝ ω (fun y => g y j) {y | g y j ≠ 0} :=
      ((quatProjCLM j).contDiff.comp hg_smooth).contDiffOn
    exact hnum.mul (contDiffOn_quat_inv.comp hden fun _ hy => hy)
  refine hfun.congr_mono ?_ ?_
  · intro y _
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm]
    change quatToRealEquiv n (WithLp.toLp 2 fun k : Fin n =>
      (hpNormLift n i ((quatToRealEquiv n).symm y)).1 (j.succAbove k) *
      ((hpNormLift n i ((quatToRealEquiv n).symm y)).1 j)⁻¹) = _
    congr 1; apply PiLp.ext; intro k
    have hne : ‖g y‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr (hpLiftVec_ne_zero n i _))
    change (‖g y‖⁻¹ • g y (j.succAbove k)) * (‖g y‖⁻¹ • g y j)⁻¹ = g y (j.succAbove k) * (g y j)⁻¹
    rw [smul_inv₀, smul_mul_smul_comm, mul_inv_cancel₀ hne, one_smul]
  · intro y hy
    have hy' : hpChartInvFun n i y ∈ hpChartSource n j := by
      simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, hpAffineChart] using hy
    exact fun h0 => hy' (by change ‖g y‖⁻¹ • g y j = 0; rw [h0, smul_zero])

instance instBoundarylessQuatProjManifold (n : ℕ) :
    BoundarylessManifold (𝓡 (4 * n)) (QuatProjManifold n) := inferInstance

/-! ### 4. Tautological Quaternionic Line Bundle `TautQuatLineFiber n` -/

/-- The tautological quaternionic line `z · ℍ ⊆ ℍ^{n+1}` over `[z] ∈ ℍℙ^n` as a real submodule. -/
def TautQuatSubmodule (n : ℕ) (p : QuatProjManifold n) : Submodule ℝ (QuatSpace (n + 1)) where
  carrier := {v | ∀ a : Fin (n + 1), ∑ b : Fin (n + 1), hpProjector n p a b * v b = v a}
  add_mem' {u v} hu hv a := by simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib, hu a, hv a]
  zero_mem' a := by simp
  smul_mem' r {v} hv a := by simp only [PiLp.smul_apply, mul_smul_comm, ← Finset.smul_sum, hv a]
lemma rightMul_mem_tautQuatSubmodule (n : ℕ) (z : QuatSphere n) (c : ℍ) : quatRightMul z.1 c ∈ TautQuatSubmodule n (hpProj n z) := by
  intro a
  have hsq : ∑ b : Fin (n + 1), star (z.1 b) * z.1 b = 1 := by
    have h1 := congrArg (· ^ 2) (norm_eq_of_mem_sphere z); rw [PiLp.norm_sq_eq_of_L2] at h1
    have h2 : ∑ b : Fin (n + 1), star (z.1 b) * z.1 b = ((∑ b : Fin (n + 1), ‖z.1 b‖ ^ 2 : ℝ) : ℍ) := by
      change _ = algebraMap ℝ ℍ (∑ b : Fin (n + 1), ‖z.1 b‖ ^ 2); rw [map_sum]
      exact Finset.sum_congr rfl fun b _ => quat_star_mul_eq_norm_sq (z.1 b)
    rw [h2, h1]; simp
  calc ∑ b, (z.1 a * star (z.1 b)) * (z.1 b * c)
      = z.1 a * (∑ b, star (z.1 b) * z.1 b) * c := by rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by simp only [mul_assoc]
    _ = z.1 a * c := by rw [hsq, mul_one]
lemma mem_tautQuatSubmodule_iff (n : ℕ) (z : QuatSphere n) (v : QuatSpace (n + 1)) :
    v ∈ TautQuatSubmodule n (hpProj n z) ↔ ∃ c : ℍ, v = quatRightMul z.1 c := by
  refine ⟨fun hv => ⟨∑ b, star (z.1 b) * v b, PiLp.ext fun a => ?_⟩, fun ⟨c, hc⟩ => hc ▸ rightMul_mem_tautQuatSubmodule n z c⟩
  rw [← hv a]; change ∑ b, (z.1 a * star (z.1 b)) * v b = z.1 a * ∑ b, star (z.1 b) * v b
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

/-- Fiber of the tautological quaternionic line bundle over `ℍℙ^n`. -/
def TautQuatLineFiber (n : ℕ) (p : QuatProjManifold n) : Type := ↥(TautQuatSubmodule n p)
instance (n : ℕ) (p : QuatProjManifold n) : NormedAddCommGroup (TautQuatLineFiber n p) := inferInstanceAs (NormedAddCommGroup ↥(TautQuatSubmodule n p))
instance (n : ℕ) (p : QuatProjManifold n) : NormedSpace ℝ (TautQuatLineFiber n p) := inferInstanceAs (NormedSpace ℝ ↥(TautQuatSubmodule n p))
/-- Ambient embedding `TotalSpace ℝ^4 (TautQuatLineFiber n) → ℍℙ^n × ℍ^{n+1}`. -/
def hpTautEmbed (n : ℕ) (p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4)) (TautQuatLineFiber n)) :
    QuatProjManifold n × QuatSpace (n + 1) := (p.1, p.2.1)
instance instTopologicalSpaceTautQuatTotal (n : ℕ) :
    TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4)) (TautQuatLineFiber n)) :=
  TopologicalSpace.induced (hpTautEmbed n) inferInstance
lemma isInducing_hpTautEmbed (n : ℕ) : IsInducing (hpTautEmbed n) := ⟨rfl⟩
/-- The fiber norm on `TautQuatLineFiber n` is continuous on the total space. -/
lemma continuous_tautQuatLineFiber_norm (n : ℕ) :
    Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4)) (TautQuatLineFiber n) => ‖p.2‖) :=
  continuous_norm.comp (continuous_snd.comp (isInducing_hpTautEmbed n).continuous)

private def hpTautLift (n : ℕ) (i : Fin (n + 1)) (p : QuatProjManifold n)
    (w : EuclideanSpace ℝ (Fin 4)) : TautQuatLineFiber n p :=
  ⟨WithLp.toLp 2 fun a => (hpProjector n p a i * (hpProjector n p i i)⁻¹) * Quaternion.linearIsometryEquivTuple.symm w, by
    obtain ⟨z, rfl⟩ : ∃ z, hpProj n z = p := Quotient.mk_surjective p
    by_cases hzi : z.1 i = 0
    · have hz0 : (WithLp.toLp 2 fun a => (hpProjector n (hpProj n z) a i * (hpProjector n (hpProj n z) i i)⁻¹) *
          Quaternion.linearIsometryEquivTuple.symm w) = 0 := by
        apply PiLp.ext; intro a; change ((z.1 a * star (z.1 i)) * (z.1 i * star (z.1 i))⁻¹) * _ = 0; simp [hzi]; exact zero_mul _
      rw [hz0]; exact (TautQuatSubmodule n (hpProj n z)).zero_mem
    · have heq : (WithLp.toLp 2 fun a => (hpProjector n (hpProj n z) a i * (hpProjector n (hpProj n z) i i)⁻¹) *
          Quaternion.linearIsometryEquivTuple.symm w) =
          quatRightMul z.1 ((z.1 i)⁻¹ * Quaternion.linearIsometryEquivTuple.symm w) := by
        apply PiLp.ext; intro a
        change ((z.1 a * star (z.1 i)) * (z.1 i * star (z.1 i))⁻¹) * _ = z.1 a * ((z.1 i)⁻¹ * _)
        rw [mul_inv_rev, mul_assoc (z.1 a), ← mul_assoc (star (z.1 i)),
          mul_inv_cancel₀ (star_ne_zero.mpr hzi), one_mul, mul_assoc]
      rw [heq]; exact rightMul_mem_tautQuatSubmodule n z _⟩

/-- Local linear trivialization of `TautQuatLineFiber n` over `hpChartSource n i`. -/
def hpTautTriv (n : ℕ) (i : Fin (n + 1)) :
    Bundle.Trivialization (EuclideanSpace ℝ (Fin 4))
      (Bundle.TotalSpace.proj :
        Bundle.TotalSpace (EuclideanSpace ℝ (Fin 4)) (TautQuatLineFiber n) → QuatProjManifold n) where
  toFun p := (p.1, Quaternion.linearIsometryEquivTuple (p.2.1 i))
  invFun q := Bundle.TotalSpace.mk q.1 (hpTautLift n i q.1 q.2)
  source := Bundle.TotalSpace.proj ⁻¹' hpChartSource n i
  target := hpChartSource n i ×ˢ Set.univ
  map_source' _ hp := ⟨hp, mem_univ _⟩
  map_target' _ hq := hq.1
  left_inv' p hp := by
    rcases p with ⟨p, v⟩; obtain ⟨z, rfl⟩ : ∃ z, hpProj n z = p := Quotient.mk_surjective p
    have hzi : z.1 i ≠ 0 := hp; obtain ⟨c, hc⟩ := (mem_tautQuatSubmodule_iff n z v.1).mp v.2
    refine Bundle.TotalSpace.ext rfl (heq_of_eq (Subtype.ext (PiLp.ext fun a => ?_)))
    change ((z.1 a * star (z.1 i)) * (z.1 i * star (z.1 i))⁻¹) *
      Quaternion.linearIsometryEquivTuple.symm (Quaternion.linearIsometryEquivTuple (v.1 i)) = v.1 a
    rw [Quaternion.linearIsometryEquivTuple.symm_apply_apply, mul_inv_rev, mul_assoc (z.1 a),
      ← mul_assoc (star (z.1 i)), mul_inv_cancel₀ (star_ne_zero.mpr hzi), one_mul, hc]
    change (z.1 a * (z.1 i)⁻¹) * (z.1 i * c) = z.1 a * c
    rw [mul_assoc, ← mul_assoc (z.1 i)⁻¹, inv_mul_cancel₀ hzi, one_mul]
  right_inv' q hq := by
    rcases q with ⟨p, w⟩; obtain ⟨z, rfl⟩ : ∃ z, hpProj n z = p := Quotient.mk_surjective p
    have hzi : z.1 i ≠ 0 := hq.1; refine Prod.ext rfl ?_
    change Quaternion.linearIsometryEquivTuple (((z.1 i * star (z.1 i)) * (z.1 i * star (z.1 i))⁻¹) *
      Quaternion.linearIsometryEquivTuple.symm w) = w
    rw [mul_inv_cancel₀ (mul_ne_zero hzi (star_ne_zero.mpr hzi)), one_mul, Quaternion.linearIsometryEquivTuple.apply_symm_apply]
  open_source := (isOpen_hpChartSource n i).preimage (continuous_fst.comp (isInducing_hpTautEmbed n).continuous)
  open_target := (isOpen_hpChartSource n i).prod isOpen_univ
  continuousOn_toFun :=
    ((continuous_fst.comp (isInducing_hpTautEmbed n).continuous).prodMk
      (Quaternion.linearIsometryEquivTuple.continuous.comp ((quatProjCLM i).continuous.comp
        (continuous_snd.comp (isInducing_hpTautEmbed n).continuous)))).continuousOn
  continuousOn_invFun := by
    rw [(isInducing_hpTautEmbed n).continuousOn_iff]
    refine continuousOn_fst.prodMk ((piToQuatSpace (n + 1)).continuous.comp_continuousOn (continuousOn_pi.mpr fun a => ?_))
    have hP : ∀ r c, ContinuousOn (fun q : QuatProjManifold n × EuclideanSpace ℝ (Fin 4) =>
        hpProjector n q.1 r c) (hpChartSource n i ×ˢ Set.univ) := fun r c =>
      (((continuous_apply c).comp ((continuous_apply r).comp (continuous_hpProjector n))).comp continuous_fst).continuousOn
    refine ((hP a i).mul ((hP i i).inv₀ fun q hq => ?_)).mul (Quaternion.linearIsometryEquivTuple.symm.continuous.comp continuous_snd).continuousOn
    obtain ⟨z, hz⟩ : ∃ z, hpProj n z = q.1 := Quotient.mk_surjective q.1
    have hq1 : q.1 ∈ hpChartSource n i := hq.1; rw [← hz] at hq1 ⊢
    exact mul_ne_zero hq1 (star_ne_zero.mpr hq1)
  baseSet := hpChartSource n i
  open_baseSet := isOpen_hpChartSource n i
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

instance instHpTautTrivIsLinear (n : ℕ) (i : Fin (n + 1)) : (hpTautTriv n i).IsLinear ℝ where
  linear _ _ :=
    { map_add := fun u v => by change Quaternion.linearIsometryEquivTuple (u.1 i + v.1 i) = _; exact map_add _ _ _
      map_smul := fun r v => by change Quaternion.linearIsometryEquivTuple (r • v.1 i) = _; exact map_smul _ _ _ }

instance instFiberBundleTautQuatLine (n : ℕ) : FiberBundle (EuclideanSpace ℝ (Fin 4)) (TautQuatLineFiber n) where
  totalSpaceMk_isInducing' p := by
    rw [isInducing_iff_nhds]; intro v; rw [(isInducing_hpTautEmbed n).nhds_eq_comap, Filter.comap_comap]
    have hcomp : hpTautEmbed n ∘ Bundle.TotalSpace.mk p = fun w : TautQuatLineFiber n p => (p, w.1) := rfl
    rw [hcomp, nhds_prod_eq, Filter.comap_prod]; dsimp only [Function.comp_def, hpTautEmbed]
    rw [Filter.comap_const_of_mem (fun _ ht => mem_of_mem_nhds ht), top_inf_eq]
    exact IsInducing.subtypeVal.nhds_eq_comap (x := (v : ↥(TautQuatSubmodule n p)))
  trivializationAtlas' := Set.range (hpTautTriv n)
  trivializationAt' p := hpTautTriv n (Classical.choose (hpAffineChart_exists_mem n p))
  mem_baseSet_trivializationAt' p := Classical.choose_spec (hpAffineChart_exists_mem n p)
  trivialization_mem_atlas' _ := ⟨_, rfl⟩

private def quatLeftMulToCLM : ℍ →ₗ[ℝ] (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) where
  toFun c := Quaternion.linearIsometryEquivTuple.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((ContinuousLinearMap.mul ℝ ℍ c).comp Quaternion.linearIsometryEquivTuple.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  map_add' a b := by ext w; change (Quaternion.linearIsometryEquivTuple ((a + b) * _)) _ = _; rw [add_mul, map_add]; rfl
  map_smul' r a := by ext w; change (Quaternion.linearIsometryEquivTuple ((r • a) * _)) _ = _; rw [smul_mul_assoc, map_smul]; rfl

instance instVectorBundleTautQuatLine (n : ℕ) : VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) (TautQuatLineFiber n) where
  trivialization_linear' t ht := by rcases ht.out with ⟨i, rfl⟩; infer_instance
  continuousOn_coordChange' t₁ t₂ ht₁ ht₂ := by
    rcases ht₁.out with ⟨i₁, rfl⟩; rcases ht₂.out with ⟨i₂, rfl⟩
    let φ : QuatProjManifold n → ℍ := fun p => hpProjector n p i₂ i₁ * (hpProjector n p i₁ i₁)⁻¹
    have hφ : ContinuousOn φ (hpChartSource n i₁ ∩ hpChartSource n i₂) := by
      have hP : ∀ r c, ContinuousOn (fun p => hpProjector n p r c) (hpChartSource n i₁ ∩ hpChartSource n i₂) :=
        fun r c => ((continuous_apply c).comp ((continuous_apply r).comp (continuous_hpProjector n))).continuousOn
      refine (hP i₂ i₁).mul ((hP i₁ i₁).inv₀ fun p hp => ?_)
      obtain ⟨z, rfl⟩ : ∃ z, hpProj n z = p := Quotient.mk_surjective p; exact mul_ne_zero hp.1 (star_ne_zero.mpr hp.1)
    refine (quatLeftMulToCLM.continuous_of_finiteDimensional.comp_continuousOn hφ).congr fun p hp => ?_
    ext w j
    have hcc := congrArg (fun z : EuclideanSpace ℝ (Fin 4) => z j)
      (Bundle.Trivialization.coordChangeL_apply' (R := ℝ) (hpTautTriv n i₁) (hpTautTriv n i₂) hp w)
    change (Bundle.Trivialization.coordChangeL ℝ (hpTautTriv n i₁) (hpTautTriv n i₂) p w) j = _
    rw [hcc]; rfl

/-! ### 5. Sphere Bundle `S(γ_ℍ) ≃ₜ S^{4n+3}` and `ℍℙ⁰ ≃ₜ PUnit` -/

/-- The unit sphere bundle of `TautQuatLineFiber n` is homeomorphic to `S^{4n+3}`. -/
def sphereTautQuatLineHomeomorphSphere (n : ℕ) :
    SphereBundle (EuclideanSpace ℝ (Fin 4)) (TautQuatLineFiber n) ≃ₜ SmoothSphere (4 * n + 3) :=
  let eH : SphereBundle (EuclideanSpace ℝ (Fin 4)) (TautQuatLineFiber n) ≃ₜ QuatSphere n :=
    { toFun := fun s => ⟨s.1.2.1, by rw [Metric.mem_sphere, dist_zero_right]; exact s.2⟩
      invFun := fun z => ⟨Bundle.TotalSpace.mk (hpProj n z)
          ⟨z.1, by simpa [quatRightMul_one] using rightMul_mem_tautQuatSubmodule n z 1⟩, norm_eq_of_mem_sphere z⟩
      left_inv := fun ⟨⟨p, v⟩, hv⟩ => by
        obtain ⟨z, rfl⟩ : ∃ z, hpProj n z = p := Quotient.mk_surjective p
        obtain ⟨c, hc⟩ := (mem_tautQuatSubmodule_iff n z v.1).mp v.2
        have hc_norm : ‖c‖ = 1 := by have h1 : ‖v.1‖ = 1 := hv; rwa [hc, norm_quatRightMul, norm_eq_of_mem_sphere z, one_mul] at h1
        have hp_eq : hpProj n ⟨v.1, by rw [Metric.mem_sphere, dist_zero_right]; exact hv⟩ = hpProj n z :=
          (hpProj_eq_iff.mpr ⟨⟨c, by rw [Metric.mem_sphere, dist_zero_right]; exact hc_norm⟩, hc.symm⟩).symm
        exact Subtype.ext (Bundle.TotalSpace.ext hp_eq ((Subtype.heq_iff_coe_eq fun _ => by dsimp only; rw [hp_eq]).mpr rfl))
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_snd.comp ((isInducing_hpTautEmbed n).continuous.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun := Continuous.subtype_mk (by rw [(isInducing_hpTautEmbed n).continuous_iff]; exact (continuous_hpProj n).prodMk continuous_subtype_val) _ }
  eH.trans (quatSphereHomeomorphSmoothSphere n)

/-- `ℍℙ⁰` is homeomorphic to `PUnit`. -/
def hpZeroHomeomorphPUnit : QuatProjManifold 0 ≃ₜ PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := hpBasepoint 0
  left_inv p := by
    obtain ⟨z, rfl⟩ : ∃ z, hpProj 0 z = p := Quotient.mk_surjective p
    have hnorm : ‖z.1 0‖ = 1 := by
      have h1 := congrArg (· ^ 2) (norm_eq_of_mem_sphere z); rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one] at h1; nlinarith [norm_nonneg (z.1 0)]
    refine hpProj_eq_iff.mpr ⟨⟨z.1 0, by rw [Metric.mem_sphere, dist_zero_right]; exact hnorm⟩, PiLp.ext fun i => by fin_cases i; simp [quatSphereBasepoint, quatRightMul]⟩
  right_inv _ := rfl
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

/-- Concrete sanity check: `ℍℙ¹` is nontrivial (`[e_0] ≠ [e_1]`) and `S(γ_ℍ over ℍℙ¹) ≃ₜ S⁷`. -/
theorem quatProj_sanity :
    Nonempty (SphereBundle (EuclideanSpace ℝ (Fin 4)) (TautQuatLineFiber 1) ≃ₜ SmoothSphere 7) ∧
    Nontrivial (QuatProjManifold 1) := by
  refine ⟨⟨sphereTautQuatLineHomeomorphSphere 1⟩, hpProj 1 (quatSphereBasepoint 1),
    hpProj 1 ⟨WithLp.toLp 2 (Pi.single (1 : Fin 2) (1 : ℍ)), by
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖(WithLp.toLp 2 (Pi.single (1 : Fin 2) (1 : ℍ)) : QuatSpace 2)‖ ^ 2 = 1 := by rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp
      nlinarith [norm_nonneg (WithLp.toLp 2 (Pi.single (1 : Fin 2) (1 : ℍ)) : QuatSpace 2)]⟩, fun h => ?_⟩
  obtain ⟨q, hq⟩ := hpProj_eq_iff.mp h
  have h0 := congrArg (fun v : QuatSpace 2 => v 0) hq
  simp [quatSphereBasepoint, quatRightMul] at h0
  exact ne_zero_of_mem_unit_sphere q h0

end SymmetryPhysics.Topology.GeometricBordism.QuatProj
