/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Analysis.Matrix.Spectrum
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralPoincareDuality
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralCupComm

/-!
# Real Intersection Form and Sylvester's Law of Inertia

1. **Real cohomology (`RealCohomology M n`):** base-change `ℝ ⊗[ℤ] H^n(M; ℤ)`, canonically
   isomorphic to `ℝ ⊗[ℤ] (H^n(M; ℤ) / tors)` and finite-dimensional over `ℝ` for every compact
   oriented manifold `M`.
2. **Real intersection form (`realIntersectionForm k M O`):** the symmetric nondegenerate bilinear
   form `(x, y) ↦ ⟨x ⌣ y, [M]_ℤ⟩` on `H^{2k}(M; ℝ)` for a compact oriented `4k`-manifold `(M, O)`
   (`realIntersectionForm_symm_nondegenerate`).
3. **Sylvester's law of inertia (`IsPosNegSplitting`, `finrank_eq_of_isPosNegSplitting`,
   `exists_isPosNegSplitting`, `bilinSignature`):** unique positive/negative definite splitting
   dimensions constructed from the real symmetric spectral theorem.
-/

noncomputable section

open Topology

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open CategoryTheory Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open scoped BigOperators TensorProduct Matrix

/-! ### 1. Real Cohomology and Finite-Dimensional Free Basis -/

/-- Real singular cohomology obtained by base-change `ℝ ⊗[ℤ] H^n(M; ℤ)`. -/
abbrev RealCohomology (M : Type) [TopologicalSpace M] (n : ℕ) : Type :=
  TensorProduct ℤ ℝ (IntTopCohomology M n)

lemma tmul_zsmul_eq {A : Type*} [AddCommGroup A] (m : ℤ) (r : ℝ) (a : A) :
    (m • r) ⊗ₜ[ℤ] a = r ⊗ₜ[ℤ] (m • a) :=
  (TensorProduct.smul_tmul' m r a).trans ((TensorProduct.mk ℤ ℝ A r).map_smul m a).symm

/-- `ℝ`-linear lift of a `ℤ`-bilinear map `ℝ →ₗ[ℤ] A →ₗ[ℤ] W` that is `ℝ`-linear in the first slot. -/
def liftRealTensor {A W : Type*} [AddCommGroup A] [AddCommGroup W] [Module ℝ W]
    (f : ℝ →ₗ[ℤ] A →ₗ[ℤ] W) (hsmul : ∀ (c r : ℝ) (a : A), f (c * r) a = c • f r a) :
    TensorProduct ℤ ℝ A →ₗ[ℝ] W where
  toFun := TensorProduct.lift f
  map_add' := map_add _
  map_smul' c x := by
    refine TensorProduct.induction_on x (by simp) (fun r a => ?_) (fun u v hu hv => by simp [smul_add, map_add, hu, hv])
    change TensorProduct.lift f ((c * r) ⊗ₜ[ℤ] a) = c • TensorProduct.lift f (r ⊗ₜ[ℤ] a)
    simp only [TensorProduct.lift.tmul]; exact hsmul c r a

/-- Functorial `ℝ`-linear map `ℝ ⊗[ℤ] A →ₗ[ℝ] ℝ ⊗[ℤ] B` induced by `g : A →ₗ[ℤ] B`. -/
def mapRealTensor {A B : Type*} [AddCommGroup A] [AddCommGroup B] (g : A →ₗ[ℤ] B) :
    TensorProduct ℤ ℝ A →ₗ[ℝ] TensorProduct ℤ ℝ B :=
  liftRealTensor
    { toFun := fun r => (TensorProduct.mk ℤ ℝ B r).comp g
      map_add' := fun r₁ r₂ => LinearMap.ext fun a => TensorProduct.add_tmul r₁ r₂ (g a)
      map_smul' := fun m r => LinearMap.ext fun a => TensorProduct.smul_tmul' m r (g a) }
    (fun _ _ _ => rfl)

private lemma tensor_real_torsion_eq_zero {A : Type*} [AddCommGroup A] (r : ℝ) {a : A}
    (ha : a ∈ Submodule.torsion ℤ A) : (r ⊗ₜ[ℤ] a : TensorProduct ℤ ℝ A) = 0 := by
  rcases ha with ⟨⟨m, hm⟩, hma⟩
  have hmR : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp hm)
  calc r ⊗ₜ[ℤ] a = (m • (r / (m : ℝ))) ⊗ₜ[ℤ] a := by congr 1; rw [zsmul_eq_mul, mul_div_cancel₀ r hmR]
    _ = (r / (m : ℝ)) ⊗ₜ[ℤ] (m • a) := tmul_zsmul_eq m (r / (m : ℝ)) a
    _ = (r / (m : ℝ)) ⊗ₜ[ℤ] 0 := by rw [show m • a = 0 from hma]
    _ = 0 := TensorProduct.tmul_zero _ _

/-- Base-change to `ℝ` kills torsion: `ℝ ⊗[ℤ] H^n(M; ℤ) ≃ₗ[ℝ] ℝ ⊗[ℤ] (H^n(M; ℤ) / tors)`. -/
def realCohomologyEquivFree (M : Type) [TopologicalSpace M] (n : ℕ) :
    RealCohomology M n ≃ₗ[ℝ] TensorProduct ℤ ℝ (IntCohomologyFree M n) := by
  let T := Submodule.torsion ℤ (IntTopCohomology M n)
  let fwd := mapRealTensor T.mkQ
  let bwd : TensorProduct ℤ ℝ (IntCohomologyFree M n) →ₗ[ℝ] RealCohomology M n :=
    liftRealTensor
      { toFun := fun r => Submodule.liftQ T (TensorProduct.mk ℤ ℝ (IntTopCohomology M n) r)
          (fun a ha => tensor_real_torsion_eq_zero r ha)
        map_add' := fun r₁ r₂ => LinearMap.ext fun q => Quotient.inductionOn' q fun a => TensorProduct.add_tmul r₁ r₂ a
        map_smul' := fun m r => LinearMap.ext fun q => Quotient.inductionOn' q fun a => TensorProduct.smul_tmul' m r a }
      (fun _ _ q => Quotient.inductionOn' q fun _ => rfl)
  exact LinearEquiv.ofLinearMap fwd bwd
    (LinearMap.ext fun x => TensorProduct.induction_on x (by simp)
      (fun _ q => Quotient.inductionOn' q fun _ => rfl) (fun _ _ hu hv => by simp [map_add, hu, hv]))
    (LinearMap.ext fun x => TensorProduct.induction_on x (by simp) (fun _ _ => rfl)
      (fun _ _ hu hv => by simp [map_add, hu, hv]))

private lemma intCohomologyFree_isTorsionFree (M : Type) [TopologicalSpace M] (n : ℕ) :
    Module.IsTorsionFree ℤ (IntCohomologyFree M n) := by
  refine Module.isTorsionFree_iff_smul_eq_zero.mpr fun m q hmq => ?_
  by_cases hm : m = 0
  · exact Or.inl hm
  · refine Or.inr (Quotient.inductionOn' q (fun a hma => ?_) hmq)
    rcases (Submodule.Quotient.mk_eq_zero _).mp hma with ⟨⟨b, hb⟩, hba⟩
    refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨b * m, mem_nonZeroDivisors_iff_ne_zero.mpr
      (mul_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp hb) hm)⟩, ?_⟩
    change (b * m) • a = 0; rw [mul_smul]; exact hba

private def tensorBasisEquivFun {F : Type*} [AddCommGroup F] {r : ℕ} (b : Module.Basis (Fin r) ℤ F) :
    TensorProduct ℤ ℝ F ≃ₗ[ℝ] (Fin r → ℝ) := by
  let fwd : TensorProduct ℤ ℝ F →ₗ[ℝ] (Fin r → ℝ) :=
    liftRealTensor
      { toFun := fun c =>
          { toFun := fun f i => c * (b.repr f i : ℝ)
            map_add' := fun f₁ f₂ => funext fun i => by simp [map_add, mul_add]
            map_smul' := fun m f => funext fun i => by simp [zsmul_eq_mul]; ring }
        map_add' := fun c₁ c₂ => LinearMap.ext fun f => funext fun i => by simp [add_mul]
        map_smul' := fun m c => LinearMap.ext fun f => funext fun i => by simp [zsmul_eq_mul]; ring }
      (fun s c f => funext fun i => by simp [mul_assoc])
  let bwd : (Fin r → ℝ) →ₗ[ℝ] TensorProduct ℤ ℝ F :=
    { toFun := fun v => ∑ i : Fin r, v i ⊗ₜ[ℤ] b i
      map_add' := fun v w => by simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ => by change (c * v i) ⊗ₜ[ℤ] b i = c • (v i ⊗ₜ[ℤ] b i); rfl }
  refine LinearEquiv.ofLinearMap fwd bwd (LinearMap.ext fun v => funext fun j => ?_)
    (LinearMap.ext fun x => TensorProduct.induction_on x (by simp) (fun c f => ?_)
      (fun _ _ hu hv => by simp [map_add, hu, hv]))
  · change fwd (∑ i : Fin r, v i ⊗ₜ[ℤ] b i) j = v j
    rw [map_sum, Finset.sum_apply]
    have hterm : ∀ i : Fin r, fwd (v i ⊗ₜ[ℤ] b i) j = v i * (b.repr (b i) j : ℝ) := fun _ => rfl
    simp [hterm, b.repr_self, Finsupp.single_apply]
  · change (∑ i : Fin r, (c * (b.repr f i : ℝ)) ⊗ₜ[ℤ] b i) = c ⊗ₜ[ℤ] f
    calc ∑ i : Fin r, (c * (b.repr f i : ℝ)) ⊗ₜ[ℤ] b i
        = ∑ i : Fin r, ((b.repr f i) • c) ⊗ₜ[ℤ] b i := Finset.sum_congr rfl fun i _ => by rw [zsmul_eq_mul, mul_comm]
      _ = ∑ i : Fin r, c ⊗ₜ[ℤ] (b.repr f i • b i) := Finset.sum_congr rfl fun i _ => tmul_zsmul_eq _ _ _
      _ = c ⊗ₜ[ℤ] (∑ i : Fin r, b.repr f i • b i) := (TensorProduct.tmul_sum c _ _).symm
      _ = c ⊗ₜ[ℤ] f := by rw [b.sum_repr]

/-- Every compact oriented `d`-manifold has finite-dimensional real cohomology `H^n(M; ℝ)`. -/
theorem realCohomology_finite (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (O : IntManifoldOrientation d M) (n : ℕ) :
    Module.Finite ℝ (RealCohomology M n) := by
  have : Module.Finite ℤ (IntTopCohomology M n) := intManifold_cohomology_finite d M O n
  have : Module.Finite ℤ (IntCohomologyFree M n) := Module.Finite.of_surjective _ (Submodule.mkQ_surjective _)
  have : Module.IsTorsionFree ℤ (IntCohomologyFree M n) := intCohomologyFree_isTorsionFree M n
  obtain ⟨r, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := IntCohomologyFree M n)
  exact Module.Finite.equiv ((realCohomologyEquivFree M n).trans (tensorBasisEquivFun b)).symm

/-! ### 2. Integral and Real Intersection Forms -/

/-- Integral cup-product intersection pairing `H^{2k}(M; ℤ) × H^{2k}(M; ℤ) → ℤ`,
`(x, y) ↦ ⟨x ⌣ y, [M]_ℤ⟩`. -/
def intIntersectionPairing (k : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (4 * k))) M] (O : IntManifoldOrientation (4 * k) M) :
    IntTopCohomology M (2 * k) →ₗ[ℤ] IntTopCohomology M (2 * k) →ₗ[ℤ] ℤ :=
  let μ := intHomologyCast (topSSet M) (by omega : 4 * k = 2 * k + 2 * k) (intManifoldFundamentalClass (4 * k) M O)
  { toFun := fun x =>
      { toFun := fun y => intHomologyKronecker (topSSet M) (2 * k + 2 * k) (intCup (topSSet M) x y) μ
        map_add' := fun y₁ y₂ => by rw [map_add, map_add, LinearMap.add_apply]
        map_smul' := fun m y => by rw [LinearMap.map_smul, LinearMap.map_smul, LinearMap.smul_apply]; rfl }
    map_add' := fun x₁ x₂ => LinearMap.ext fun y => by
      change intHomologyKronecker _ _ (intCup _ (x₁ + x₂) y) μ =
        intHomologyKronecker _ _ (intCup _ x₁ y) μ + intHomologyKronecker _ _ (intCup _ x₂ y) μ
      rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply]
    map_smul' := fun m x => LinearMap.ext fun y => by
      change intHomologyKronecker _ _ (intCup _ (m • x) y) μ = m • intHomologyKronecker _ _ (intCup _ x y) μ
      have h1 : intCup (topSSet M) (m • x) y = m • intCup (topSSet M) x y := by rw [map_zsmul]; rfl
      rw [h1, map_zsmul]; rfl }

lemma intIntersectionPairing_apply {k : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (4 * k))) M] (O : IntManifoldOrientation (4 * k) M)
    (x y : IntTopCohomology M (2 * k)) :
    intIntersectionPairing k M O x y =
      intHomologyKronecker (topSSet M) (2 * k + 2 * k) (intCup (topSSet M) x y)
        (intHomologyCast (topSSet M) (by omega : 4 * k = 2 * k + 2 * k) (intManifoldFundamentalClass (4 * k) M O)) := rfl

lemma intIntersectionPairing_symm {k : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (4 * k))) M] (O : IntManifoldOrientation (4 * k) M)
    (x y : IntTopCohomology M (2 * k)) :
    intIntersectionPairing k M O x y = intIntersectionPairing k M O y x := by
  simp only [intIntersectionPairing_apply]
  have hcup : intCup (topSSet M) x y = intCup (topSSet M) y x := by
    rw [intCup_comm (topSSet M) x y]
    have hpow : (-1 : ℤ) ^ ((2 * k) * (2 * k)) = 1 := by
      rw [show (2 * k) * (2 * k) = 2 * (2 * k * k) by ring, pow_mul]; norm_num
    rw [hpow, one_smul]; rfl
  rw [hcup]

lemma intIntersectionPairing_reverse {k : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (4 * k))) M] (O : IntManifoldOrientation (4 * k) M)
    (x y : IntTopCohomology M (2 * k)) :
    intIntersectionPairing k M O.reverse x y = -intIntersectionPairing k M O x y := by
  simp only [intIntersectionPairing_apply, intManifoldFundamentalClass_reverse, map_neg]

private def liftRealBilinSlot {A : Type*} [AddCommGroup A] (B : A →ₗ[ℤ] A →ₗ[ℤ] ℤ) (r₁ : ℝ) (x : A) :
    TensorProduct ℤ ℝ A →ₗ[ℝ] ℝ :=
  liftRealTensor
    { toFun := fun r₂ =>
        { toFun := fun y => r₁ * r₂ * (B x y : ℝ)
          map_add' := fun y₁ y₂ => by simp [map_add, mul_add]
          map_smul' := fun m y => by simp [zsmul_eq_mul]; ring }
      map_add' := fun a b => LinearMap.ext fun y => by change r₁ * (a + b) * _ = r₁ * a * _ + r₁ * b * _; ring
      map_smul' := fun m a => LinearMap.ext fun y => by change r₁ * (m • a) * _ = m • (r₁ * a * _); simp [zsmul_eq_mul]; ring }
    (fun c r₂ y => by change r₁ * (c * r₂) * _ = c * (r₁ * r₂ * _); ring)

private lemma liftRealBilinSlot_add_right {A : Type*} [AddCommGroup A] (B : A →ₗ[ℤ] A →ₗ[ℤ] ℤ) (r₁ : ℝ) (x₁ x₂ : A) :
    liftRealBilinSlot B r₁ (x₁ + x₂) = liftRealBilinSlot B r₁ x₁ + liftRealBilinSlot B r₁ x₂ :=
  LinearMap.ext fun w => TensorProduct.induction_on w (by simp)
    (fun r₂ y => by change r₁ * r₂ * (B (x₁ + x₂) y : ℝ) = r₁ * r₂ * (B x₁ y : ℝ) + r₁ * r₂ * (B x₂ y : ℝ); simp [map_add, mul_add])
    (fun _ _ hu hv => by simp only [map_add, LinearMap.add_apply] at hu hv ⊢; rw [hu, hv])

private lemma liftRealBilinSlot_zsmul_right {A : Type*} [AddCommGroup A] (B : A →ₗ[ℤ] A →ₗ[ℤ] ℤ) (r₁ : ℝ) (m : ℤ) (x : A) :
    liftRealBilinSlot B r₁ (m • x) = m • liftRealBilinSlot B r₁ x :=
  LinearMap.ext fun w => TensorProduct.induction_on w (by simp)
    (fun r₂ y => by change r₁ * r₂ * (B (m • x) y : ℝ) = m • (r₁ * r₂ * (B x y : ℝ)); simp [zsmul_eq_mul]; ring)
    (fun _ _ hu hv => by simp only [map_add, LinearMap.smul_apply] at hu hv ⊢; rw [hu, hv])

private lemma liftRealBilinSlot_add_left {A : Type*} [AddCommGroup A] (B : A →ₗ[ℤ] A →ₗ[ℤ] ℤ) (a b : ℝ) (x : A) :
    liftRealBilinSlot B (a + b) x = liftRealBilinSlot B a x + liftRealBilinSlot B b x :=
  LinearMap.ext fun w => TensorProduct.induction_on w (by simp)
    (fun r₂ y => by change (a + b) * r₂ * _ = a * r₂ * _ + b * r₂ * _; ring)
    (fun _ _ hu hv => by simp only [map_add, LinearMap.add_apply] at hu hv ⊢; rw [hu, hv])

private lemma liftRealBilinSlot_smul_left {A : Type*} [AddCommGroup A] (B : A →ₗ[ℤ] A →ₗ[ℤ] ℤ) (c r₁ : ℝ) (x : A) :
    liftRealBilinSlot B (c * r₁) x = c • liftRealBilinSlot B r₁ x :=
  LinearMap.ext fun w => TensorProduct.induction_on w (by simp)
    (fun r₂ y => by change (c * r₁) * r₂ * _ = c * (r₁ * r₂ * _); ring)
    (fun _ _ hu hv => by simp only [map_add, LinearMap.smul_apply] at hu hv ⊢; rw [hu, hv])

private def liftRealBilin {A : Type*} [AddCommGroup A] (B : A →ₗ[ℤ] A →ₗ[ℤ] ℤ) :
    TensorProduct ℤ ℝ A →ₗ[ℝ] TensorProduct ℤ ℝ A →ₗ[ℝ] ℝ :=
  liftRealTensor
    { toFun := fun r₁ =>
        { toFun := fun x => liftRealBilinSlot B r₁ x
          map_add' := fun x₁ x₂ => liftRealBilinSlot_add_right B r₁ x₁ x₂
          map_smul' := fun m x => liftRealBilinSlot_zsmul_right B r₁ m x }
      map_add' := fun a b => LinearMap.ext fun x => liftRealBilinSlot_add_left B a b x
      map_smul' := fun m a => LinearMap.ext fun x => by
        change liftRealBilinSlot B (m • a) x = m • liftRealBilinSlot B a x
        rw [zsmul_eq_mul, liftRealBilinSlot_smul_left]; ext w; simp [zsmul_eq_mul] }
    (fun c r₁ x => liftRealBilinSlot_smul_left B c r₁ x)

/-- Real intersection form `Q_ℝ : H^{2k}(M; ℝ) × H^{2k}(M; ℝ) → ℝ` induced by `intIntersectionPairing`. -/
def realIntersectionForm (k : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (4 * k))) M] (O : IntManifoldOrientation (4 * k) M) :
    RealCohomology M (2 * k) →ₗ[ℝ] RealCohomology M (2 * k) →ₗ[ℝ] ℝ :=
  liftRealBilin (intIntersectionPairing k M O)

lemma realIntersectionForm_tmul {k : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (4 * k))) M] (O : IntManifoldOrientation (4 * k) M)
    (r₁ r₂ : ℝ) (x y : IntTopCohomology M (2 * k)) :
    realIntersectionForm k M O (r₁ ⊗ₜ[ℤ] x) (r₂ ⊗ₜ[ℤ] y) =
      r₁ * r₂ * (intIntersectionPairing k M O x y : ℝ) := rfl

lemma realIntersectionForm_reverse {k : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (4 * k))) M] (O : IntManifoldOrientation (4 * k) M)
    (x y : RealCohomology M (2 * k)) :
    realIntersectionForm k M O.reverse x y = -realIntersectionForm k M O x y := by
  refine TensorProduct.induction_on x (by simp) (fun r₁ a => ?_)
    (fun u v hu hv => by simp only [map_add, LinearMap.add_apply, hu, hv]; ring)
  refine TensorProduct.induction_on y (by simp) (fun r₂ b => ?_)
    (fun u v hu hv => by simp only [map_add, hu, hv]; ring)
  simp only [realIntersectionForm_tmul, intIntersectionPairing_reverse, Int.cast_neg, mul_neg]

private def intIntersectionFreeEquiv (k : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (4 * k))) M] (O : IntManifoldOrientation (4 * k) M) :
    IntCohomologyFree M (2 * k) ≃ₗ[ℤ] (IntCohomologyFree M (2 * k) →ₗ[ℤ] ℤ) := by
  have hm : 4 * k - 2 * k = 2 * k := by omega
  have hcast : ∀ {a b : ℕ} (h : a = b) (x : IntTopCohomology M a),
      intCohomologyCast (topSSet M) h.symm (intCohomologyCast (topSSet M) h x) = x := by
    rintro _ _ rfl _; rfl
  let eC : IntTopCohomology M (2 * k) ≃ₗ[ℤ] IntTopCohomology M (4 * k - 2 * k) :=
    LinearEquiv.ofLinearMap (intCohomologyCast (topSSet M) hm.symm) (intCohomologyCast (topSSet M) hm)
      (LinearMap.ext fun x => hcast hm x) (LinearMap.ext fun x => hcast hm.symm x)
  let eFree : IntCohomologyFree M (2 * k) ≃ₗ[ℤ] IntCohomologyFree M (4 * k - 2 * k) :=
    LinearEquiv.ofLinearMap
      (Submodule.mapQ _ _ eC.toLinearMap fun x ⟨⟨m, hm0⟩, hmx⟩ =>
        ⟨⟨m, hm0⟩, by change m • eC x = 0; rw [← map_zsmul, show m • x = 0 from hmx, map_zero]⟩)
      (Submodule.mapQ _ _ eC.symm.toLinearMap fun y ⟨⟨m, hm0⟩, hmy⟩ =>
        ⟨⟨m, hm0⟩, by change m • eC.symm y = 0; rw [← map_zsmul, show m • y = 0 from hmy, map_zero]⟩)
      (LinearMap.ext fun q => Quotient.inductionOn' q fun y => congrArg Submodule.Quotient.mk (eC.apply_symm_apply y))
      (LinearMap.ext fun q => Quotient.inductionOn' q fun x => congrArg Submodule.Quotient.mk (eC.symm_apply_apply x))
  exact eFree.trans (intPoincareDuality_cup_unimodular (4 * k) M O (2 * k) (by omega))

private lemma intIntersectionFreeEquiv_apply {k : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (4 * k))) M] (O : IntManifoldOrientation (4 * k) M)
    (x y : IntTopCohomology M (2 * k)) :
    intIntersectionFreeEquiv k M O (Submodule.Quotient.mk x) (Submodule.Quotient.mk y) =
      intIntersectionPairing k M O x y := by
  dsimp only [intIntersectionFreeEquiv, LinearEquiv.trans_apply]
  change intPoincareDuality_cup_unimodular (4 * k) M O (2 * k) (by omega)
      (Submodule.Quotient.mk (intCohomologyCast (topSSet M) (by omega) x)) (Submodule.Quotient.mk y) = _
  rw [intPoincareDuality_cup_unimodular_apply]
  have haux : ∀ (m : ℕ) (hm : m = 2 * k) (hadd : 4 * k = m + 2 * k) (w : IntTopCohomology M (2 * k)),
      intHomologyKronecker (topSSet M) (m + 2 * k) (intCup (topSSet M) (intCohomologyCast (topSSet M) hm.symm w) y)
        (intHomologyCast (topSSet M) hadd (intManifoldFundamentalClass (4 * k) M O)) =
      intIntersectionPairing k M O w y := by
    rintro _ rfl hadd w; simp only [intCohomologyCast, LinearEquiv.refl_apply]; rfl
  exact haux (4 * k - 2 * k) (by omega) (Nat.sub_add_cancel (by omega : 2 * k ≤ 4 * k)).symm x

/-- **Symmetry and Nondegeneracy of the Real Intersection Form:** for every compact oriented
`4k`-manifold `(M, O)`, `realIntersectionForm k M O` on `H^{2k}(M; ℝ)` is symmetric and nondegenerate. -/
theorem realIntersectionForm_symm_nondegenerate
    (k : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (4 * k))) M] (O : IntManifoldOrientation (4 * k) M) :
    (∀ x y, realIntersectionForm k M O x y = realIntersectionForm k M O y x) ∧
    (∀ x, (∀ y, realIntersectionForm k M O x y = 0) → x = 0) := by
  have hSymm : ∀ x y, realIntersectionForm k M O x y = realIntersectionForm k M O y x := fun x y => by
    refine TensorProduct.induction_on x (by simp) (fun r₁ a => ?_) (fun u v hu hv => by simp [map_add, hu, hv])
    refine TensorProduct.induction_on y (by simp) (fun r₂ b => ?_) (fun u v hu hv => by simp [map_add, hu, hv])
    simp only [realIntersectionForm_tmul, intIntersectionPairing_symm O a b]; ring
  refine ⟨hSymm, fun x hx => ?_⟩
  have : Module.Finite ℤ (IntTopCohomology M (2 * k)) := intManifold_cohomology_finite (4 * k) M O (2 * k)
  have : Module.Finite ℤ (IntCohomologyFree M (2 * k)) := Module.Finite.of_surjective _ (Submodule.mkQ_surjective _)
  have : Module.IsTorsionFree ℤ (IntCohomologyFree M (2 * k)) := intCohomologyFree_isTorsionFree M (2 * k)
  obtain ⟨r, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := IntCohomologyFree M (2 * k))
  let Φ := intIntersectionFreeEquiv k M O
  let e : RealCohomology M (2 * k) ≃ₗ[ℝ] (Fin r → ℝ) := (realCohomologyEquivFree M (2 * k)).trans (tensorBasisEquivFun b)
  let Q : Matrix (Fin r) (Fin r) ℤ := fun i j => Φ (b i) (b j)
  let R : Matrix (Fin r) (Fin r) ℤ := fun i j => b.repr (Φ.symm (b.coord i)) j
  have hRQ : R * Q = 1 := by
    ext i j; simp only [Matrix.one_apply, R, Q]
    calc ∑ l : Fin r, b.repr (Φ.symm (b.coord i)) l * Φ (b l) (b j)
        = Φ (∑ l : Fin r, b.repr (Φ.symm (b.coord i)) l • b l) (b j) := by
          simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      _ = Φ (Φ.symm (b.coord i)) (b j) := by rw [b.sum_repr]
      _ = b.coord i (b j) := by rw [Φ.apply_symm_apply]
      _ = if i = j then 1 else 0 := by simp [b.coord_apply, b.repr_self, Finsupp.single_apply, eq_comm]
  have hB_eq : ∀ (u w : RealCohomology M (2 * k)),
      realIntersectionForm k M O u w = ∑ i : Fin r, ∑ j : Fin r, e u i * e w j * (Q i j : ℝ) := fun u w => by
    refine TensorProduct.induction_on u (by simp) (fun r₁ a => ?_)
      (fun u₁ u₂ h1 h2 => by simp only [map_add, LinearMap.add_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib, h1, h2])
    refine TensorProduct.induction_on w (by simp) (fun r₂ c => ?_)
      (fun w₁ w₂ h1 h2 => by simp only [map_add, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib, h1, h2])
    rw [realIntersectionForm_tmul, ← intIntersectionFreeEquiv_apply O a c]
    have ha : Submodule.Quotient.mk a = ∑ i : Fin r, b.repr (Submodule.Quotient.mk a) i • b i := (b.sum_repr _).symm
    have hc : Submodule.Quotient.mk c = ∑ j : Fin r, b.repr (Submodule.Quotient.mk c) j • b j := (b.sum_repr _).symm
    conv_lhs => rw [ha, hc]
    simp only [map_sum, map_zsmul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change r₁ * r₂ * ((b.repr (Submodule.Quotient.mk c) j : ℝ) * ((b.repr (Submodule.Quotient.mk a) i : ℝ) * (Q i j : ℝ))) =
      (r₁ * (b.repr (Submodule.Quotient.mk a) i : ℝ)) * (r₂ * (b.repr (Submodule.Quotient.mk c) j : ℝ)) * (Q i j : ℝ)
    ring
  have hQ_zero : ∀ j : Fin r, ∑ i : Fin r, (Q i j : ℝ) * e x i = 0 := fun j => by
    have h0 := hx (e.symm (Pi.single (M := fun _ => ℝ) j (1 : ℝ)))
    rw [hB_eq, e.apply_symm_apply] at h0
    have h1 : (∑ i : Fin r, ∑ l : Fin r, e x i * Pi.single (M := fun _ => ℝ) j (1 : ℝ) l * (Q i l : ℝ)) =
        ∑ i : Fin r, (Q i j : ℝ) * e x i :=
      Finset.sum_congr rfl fun i _ => by simp [Pi.single_apply, mul_comm]
    exact h1.symm.trans h0
  apply e.injective; rw [map_zero]; funext i
  have hQR_real : (R.map (Int.castRingHom ℝ)) * (Q.map (Int.castRingHom ℝ)) = 1 := by
    rw [← Matrix.map_mul, hRQ, Matrix.map_one (Int.castRingHom ℝ) (map_zero _) (map_one _)]
  have hQT : Qᵀ = Q := by
    ext a c; change Φ (b c) (b a) = Φ (b a) (b c)
    obtain ⟨ua, hua⟩ := Submodule.Quotient.mk_surjective _ (b a)
    obtain ⟨uc, huc⟩ := Submodule.Quotient.mk_surjective _ (b c)
    rw [← hua, ← huc, intIntersectionFreeEquiv_apply, intIntersectionFreeEquiv_apply, intIntersectionPairing_symm]
  have hQmapT : (Q.map (Int.castRingHom ℝ))ᵀ = Q.map (Int.castRingHom ℝ) := by
    ext a c; exact congrArg (Int.castRingHom ℝ) (congrFun (congrFun hQT a) c)
  have hv : (R.map (Int.castRingHom ℝ)).mulVec ((Q.map (Int.castRingHom ℝ))ᵀ.mulVec (e x)) = e x := by
    rw [hQmapT, Matrix.mulVec_mulVec, hQR_real, Matrix.one_mulVec]
  have hmul0 : (Q.map (Int.castRingHom ℝ))ᵀ.mulVec (e x) = 0 := funext fun j => by
    change ∑ l : Fin r, (Q l j : ℝ) * e x l = 0; exact hQ_zero j
  rw [hmul0, Matrix.mulVec_zero] at hv; exact congrFun hv.symm i

/-! ### 3. Sylvester's Law of Inertia and Signature of Symmetric Nondegenerate Forms -/

/-- A complementary splitting `V = P ⊕ N` into positive-definite and negative-definite subspaces. -/
def IsPosNegSplitting {V : Type*} [AddCommGroup V] [Module ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (P N : Submodule ℝ V) : Prop :=
  IsCompl P N ∧ (∀ x ∈ P, x ≠ 0 → 0 < B x x) ∧ (∀ x ∈ N, x ≠ 0 → B x x < 0)

/-- **Sylvester's Law of Inertia:** any two positive/negative splittings of `B` on a finite-dimensional
real vector space have the same dimensions `(finrank P, finrank N)`. -/
theorem finrank_eq_of_isPosNegSplitting {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {P₁ N₁ P₂ N₂ : Submodule ℝ V}
    (h₁ : IsPosNegSplitting B P₁ N₁) (h₂ : IsPosNegSplitting B P₂ N₂) :
    Module.finrank ℝ P₁ = Module.finrank ℝ P₂ ∧ Module.finrank ℝ N₁ = Module.finrank ℝ N₂ := by
  have hle : ∀ {P N P' N' : Submodule ℝ V}, IsPosNegSplitting B P N → IsPosNegSplitting B P' N' →
      Module.finrank ℝ P ≤ Module.finrank ℝ P' := fun {P N P' N'} h h' => by
    have hinf : P ⊓ N' = ⊥ := eq_bot_iff.mpr fun x ⟨hxP, hxN'⟩ => by
      by_contra hx0; linarith [h.2.1 x hxP hx0, h'.2.2 x hxN' hx0]
    have hsum1 := Submodule.finrank_sup_add_finrank_inf_eq P N'
    rw [hinf, finrank_bot, add_zero] at hsum1
    have hsum2 := Submodule.finrank_sup_add_finrank_inf_eq P' N'
    rw [h'.1.sup_eq_top, h'.1.inf_eq_bot, finrank_top, finrank_bot, add_zero] at hsum2
    have htop : Module.finrank ℝ ↥(P ⊔ N') ≤ Module.finrank ℝ V := Submodule.finrank_le (P ⊔ N')
    omega
  have hP : Module.finrank ℝ P₁ = Module.finrank ℝ P₂ := le_antisymm (hle h₁ h₂) (hle h₂ h₁)
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq P₁ N₁
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq P₂ N₂
  rw [h₁.1.sup_eq_top, h₁.1.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h1
  rw [h₂.1.sup_eq_top, h₂.1.inf_eq_bot, finrank_top, finrank_bot, add_zero] at h2
  exact ⟨hP, by omega⟩

/-- Existence of a positive/negative splitting via the real symmetric spectral theorem. -/
theorem exists_isPosNegSplitting {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hSymm : ∀ x y, B x y = B y x) (hND : ∀ x, (∀ y, B x y = 0) → x = 0) :
    ∃ P N : Submodule ℝ V, IsPosNegSplitting B P N := by
  let e : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V := Module.finBasis ℝ V
  let r := Module.finrank ℝ V
  let A : Matrix (Fin r) (Fin r) ℝ := fun i j => B (e i) (e j)
  have hA : A.IsHermitian := by ext i j; exact hSymm (e j) (e i)
  let u := hA.eigenvectorBasis
  let lam : Fin r → ℝ := hA.eigenvalues
  let toV : EuclideanSpace ℝ (Fin r) ≃ₗ[ℝ] V := (EuclideanSpace.equiv (Fin r) ℝ).toLinearEquiv.trans e.equivFun.symm
  let vb : Module.Basis (Fin r) ℝ V := u.toBasis.map toV
  have hBe : ∀ (x y : V), B x y = dotProduct (e.repr x) (A.mulVec (e.repr y)) := fun x y => by
    conv_lhs => rw [← e.sum_repr x, ← e.sum_repr y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, dotProduct, Matrix.mulVec,
      Finset.mul_sum, A]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hBvb : ∀ i j : Fin r, B (vb i) (vb j) = if i = j then lam i else 0 := fun i j => by
    have hev : ∀ k, (e.repr (vb k) : Fin r → ℝ) = (u k).ofLp := fun k => by
      change (e.equivFun (toV (u k))) = (u k).ofLp
      simp only [toV, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]; rfl
    rw [hBe, hev i, hev j, hA.mulVec_eigenvectorBasis j, dotProduct_smul, smul_eq_mul]
    have hdot : dotProduct (u i).ofLp (u j).ofLp = inner ℝ (u i) (u j) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct_comm]
    rw [hdot, orthonormal_iff_ite.mp u.orthonormal i j]; dsimp only [lam]
    split_ifs with h
    · subst h; simp
    · simp
  have hlam_ne : ∀ i : Fin r, lam i ≠ 0 := fun i hi0 => vb.ne_zero i <| hND (vb i) fun y => by
    rw [← vb.sum_repr y, map_sum]
    exact Finset.sum_eq_zero fun j _ => by
      rw [map_smul, hBvb i j]; split_ifs with h
      · subst h; simp [hi0]
      · simp
  have hBdiag : ∀ x : V, B x x = ∑ i : Fin r, (vb.repr x i) ^ 2 * lam i := fun x => by
    conv_lhs => rw [← vb.sum_repr x]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hBvb]
    refine Finset.sum_congr rfl fun i _ => by simp [sq]; ring
  let P : Submodule ℝ V :=
    { carrier := {x | ∀ i, lam i < 0 → vb.repr x i = 0}
      add_mem' := fun hx hy i hi => by simp [hx i hi, hy i hi]
      zero_mem' := fun _ _ => by simp
      smul_mem' := fun _ _ hx i hi => by simp [hx i hi] }
  let N : Submodule ℝ V :=
    { carrier := {x | ∀ i, 0 < lam i → vb.repr x i = 0}
      add_mem' := fun hx hy i hi => by simp [hx i hi, hy i hi]
      zero_mem' := fun _ _ => by simp
      smul_mem' := fun _ _ hx i hi => by simp [hx i hi] }
  refine ⟨P, N, ⟨disjoint_iff.mpr (eq_bot_iff.mpr fun x ⟨hxP, hxN⟩ => vb.repr.injective (by
      ext i; rw [map_zero, Finsupp.zero_apply]
      rcases lt_or_gt_of_ne (hlam_ne i) with hlt | hgt; exact hxP i hlt; exact hxN i hgt)),
    codisjoint_iff.mpr (eq_top_iff.mpr fun x _ => by
      let xp : V := ∑ i : Fin r, (if 0 < lam i then vb.repr x i else 0) • vb i
      let xn : V := ∑ i : Fin r, (if lam i < 0 then vb.repr x i else 0) • vb i
      have hxp : xp ∈ P := fun j hj => by
        simp only [xp, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
        exact Finset.sum_eq_zero fun i _ => by
          split_ifs with hi
          · rw [map_smul, vb.repr_self, Finsupp.smul_apply, Finsupp.single_apply, if_neg (fun (h : i = j) => not_lt.mpr hj.le (h ▸ hi))]; simp
          · simp
      have hxn : xn ∈ N := fun j hj => by
        simp only [xn, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
        exact Finset.sum_eq_zero fun i _ => by
          split_ifs with hi
          · rw [map_smul, vb.repr_self, Finsupp.smul_apply, Finsupp.single_apply, if_neg (fun (h : i = j) => not_lt.mpr hj.le (h ▸ hi))]; simp
          · simp
      have hsum : xp + xn = x := by
        rw [← vb.sum_repr x, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases lt_or_gt_of_ne (hlam_ne i) with hlt | hgt
        · simp [hlt, not_lt.mpr hlt.le]
        · simp [hgt, not_lt.mpr hgt.le]
      exact hsum ▸ Submodule.add_mem_sup hxp hxn)⟩,
    fun x hxP hx0 => by
      rw [hBdiag]
      have hnn : ∀ i ∈ (Finset.univ : Finset (Fin r)), 0 ≤ (vb.repr x i) ^ 2 * lam i := fun i _ => by
        rcases lt_or_gt_of_ne (hlam_ne i) with hlt | hgt
        · rw [hxP i hlt]; norm_num
        · exact mul_nonneg (sq_nonneg _) hgt.le
      have hex : ∃ i ∈ (Finset.univ : Finset (Fin r)), 0 < (vb.repr x i) ^ 2 * lam i := by
        by_contra hall; push Not at hall
        apply hx0; apply vb.repr.injective; ext i; rw [map_zero, Finsupp.zero_apply]
        rcases lt_or_gt_of_ne (hlam_ne i) with hlt | hgt
        · exact hxP i hlt
        · exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_left (hall i (Finset.mem_univ i)) hgt) (sq_nonneg _))
      exact Finset.sum_pos' hnn hex,
    fun x hxN hx0 => by
      rw [hBdiag]
      have hnp : ∀ i ∈ (Finset.univ : Finset (Fin r)), 0 ≤ -((vb.repr x i) ^ 2 * lam i) := fun i _ => by
        rcases lt_or_gt_of_ne (hlam_ne i) with hlt | hgt
        · have : 0 ≤ (vb.repr x i) ^ 2 * (-lam i) := mul_nonneg (sq_nonneg _) (neg_pos.mpr hlt).le; linarith
        · rw [hxN i hgt]; norm_num
      have hex : ∃ i ∈ (Finset.univ : Finset (Fin r)), 0 < -((vb.repr x i) ^ 2 * lam i) := by
        by_contra hall; push Not at hall
        apply hx0; apply vb.repr.injective; ext i; rw [map_zero, Finsupp.zero_apply]
        rcases lt_or_gt_of_ne (hlam_ne i) with hlt | hgt
        · have hle : (vb.repr x i) ^ 2 * (-lam i) ≤ 0 := by linarith [hall i (Finset.mem_univ i)]
          exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_left hle (neg_pos.mpr hlt)) (sq_nonneg _))
        · exact hxN i hgt
      linarith [Finset.sum_pos' hnp hex, Finset.sum_neg_distrib (s := Finset.univ) (f := fun i : Fin r => (vb.repr x i) ^ 2 * lam i)]⟩

/-- Signature `b₊ - b₋ ∈ ℤ` of a symmetric nondegenerate bilinear form on a finite-dimensional `ℝ`-space. -/
def bilinSignature {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hSymm : ∀ x y, B x y = B y x) (hND : ∀ x, (∀ y, B x y = 0) → x = 0) : ℤ :=
  let h := exists_isPosNegSplitting B hSymm hND
  (Module.finrank ℝ h.choose : ℤ) - (Module.finrank ℝ h.choose_spec.choose : ℤ)

lemma bilinSignature_eq_of_splitting {V : Type*} [AddCommGroup V] [Module ℝ V] [Module.Finite ℝ V]
    {B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} (hSymm : ∀ x y, B x y = B y x) (hND : ∀ x, (∀ y, B x y = 0) → x = 0)
    {P N : Submodule ℝ V} (hPN : IsPosNegSplitting B P N) :
    bilinSignature B hSymm hND = (Module.finrank ℝ P : ℤ) - (Module.finrank ℝ N : ℤ) := by
  have h := exists_isPosNegSplitting B hSymm hND
  obtain ⟨hP, hN⟩ := finrank_eq_of_isPosNegSplitting h.choose_spec.choose_spec hPN
  dsimp only [bilinSignature]; rw [hP, hN]

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
