/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic
import EverythingIsALie.Lie.Anomalies.IsKillingWeylAnomalyComplete

/-!
# Unconditional `[LieAlgebra.IsKilling K L]` Weyl-Invariant-Cubic Criterion & Root-Basis Engine

1. **General `W`-Invariant `Sym3FormK` Criterion (`§1`):** `isKilling_repCartanSym3FormK_weyl_invariant`
   and `isKilling_no_nonzero_weyl_cubic_implies_all_reps_anomaly_free` (`_of_isAlgClosed`), covering
   BOTH `-1 ∈ W` algebras AND `D_{2k+1}` (`SO(10)`) & `E_6` where `-1 ∉ W`.
2. **Coordinate Bridge to `CubicAnomalyClassification.lean` (`§2`):**
   `isKilling_matching_weyl_type_all_reps_anomaly_free`, `isKilling_matching_weyl_equiv_all_reps_anomaly_free`,
   `isKilling_D_ge_four_all_reps_anomaly_free`, and `isKilling_E6_all_reps_anomaly_free`.
3. **Zero-Determinant Root-Basis `[IsKilling]`, Splitting Cartan & Orthogonal `-1 ∈ W` Engine (`§3`).**
-/

namespace EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Algebras
open scoped Matrix
open LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. General `W`-Invariant Symmetric Trilinear Cubic Criterion on `[LieAlgebra.IsKilling K L]` -/
section WeylInvariantSym3
/-- A symmetric `K`-trilinear form on a `K`-module `M`. -/
structure Sym3FormK (K M : Type*) [CommRing K] [AddCommGroup M] [Module K M] where
  toFun : M →ₗ[K] M →ₗ[K] M →ₗ[K] K
  symm12 : ∀ x y z : M, toFun y x z = toFun x y z
  symm23 : ∀ x y z : M, toFun x z y = toFun x y z
instance {K M : Type*} [CommRing K] [AddCommGroup M] [Module K M] :
    CoeFun (Sym3FormK K M) (fun _ => M → M → M → K) := ⟨fun T x y z => T.toFun x y z⟩
/-- Restrict `repSymCubicTraceK K ρ` to a Cartan subalgebra `H` as a `Sym3FormK K H`. -/
noncomputable def repCartanSym3FormK (K : Type*) [CommRing K] {L V : Type*} [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V] (H : LieSubalgebra K L) (ρ : L →ₗ⁅K⁆ Module.End K V) : Sym3FormK K H where
  toFun :=
    { toFun := fun h₁ =>
        { toFun := fun h₂ =>
            { toFun := fun h₃ => repSymCubicTraceK K ρ h₁ h₂ h₃
              map_add' := fun _ _ => (repSymCubicFormK K ρ).add₃ _ _ _ _
              map_smul' := fun _ _ => by simp only [RingHom.id_apply]; exact (repSymCubicFormK K ρ).smul₃ _ _ _ _ }
          map_add' := fun _ _ => LinearMap.ext fun _ => (repSymCubicFormK K ρ).add₂ _ _ _ _
          map_smul' := fun _ _ => LinearMap.ext fun _ => by simp only [LinearMap.smul_apply, smul_eq_mul]; exact (repSymCubicFormK K ρ).smul₂ _ _ _ _ }
      map_add' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => (repSymCubicFormK K ρ).add₁ _ _ _ _
      map_smul' := fun _ _ => LinearMap.ext fun _ => LinearMap.ext fun _ => by simp only [LinearMap.smul_apply, smul_eq_mul]; exact (repSymCubicFormK K ρ).smul₁ _ _ _ _ }
  symm12 := fun h₁ h₂ h₃ => repSymCubicTraceK_symm12 K ρ h₁ h₂ h₃
  symm23 := fun h₁ h₂ h₃ => repSymCubicTraceK_symm23 K ρ h₁ h₂ h₃
@[simp] theorem repCartanSym3FormK_apply (K : Type*) [CommRing K] {L V : Type*} [LieRing L] [LieAlgebra K L]
    [AddCommGroup V] [Module K V] (H : LieSubalgebra K L) (ρ : L →ₗ⁅K⁆ Module.End K V) (h₁ h₂ h₃ : H) :
    repCartanSym3FormK K H ρ h₁ h₂ h₃ = repSymCubicTraceK K ρ h₁ h₂ h₃ := rfl

/-- **Strict `W`-Invariance of `repCartanSym3FormK` (`Sym³(H*)^W`):** polarizes
`isKilling_cartan_trace_cube_weyl_invariant` across Mathlib's `(IsKilling.rootSystem H).weylGroup`. -/
theorem isKilling_repCartanSym3FormK_weyl_invariant {K L V : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [LieAlgebra.IsKilling K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
    [LieModule.IsTriangularizable K H L] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (ρ : L →ₗ⁅K⁆ Module.End K V) :
    ∀ w ∈ (LieAlgebra.IsKilling.rootSystem H).weylGroup, ∀ h₁ h₂ h₃ : H,
      repCartanSym3FormK K H ρ (w.coweightMap h₁) (w.coweightMap h₂) (w.coweightMap h₃) = repCartanSym3FormK K H ρ h₁ h₂ h₃ := by
  intro w hw h₁ h₂ h₃
  have hdiag : ∀ h : H, repSymCubicFormK K ρ (w.coweightMap h : L) (w.coweightMap h : L) (w.coweightMap h : L) =
      repSymCubicFormK K ρ (h : L) (h : L) (h : L) := fun h => by
    simp only [repSymCubicFormK_apply, repSymCubicTraceK_diag]; rw [isKilling_cartan_trace_cube_weyl_invariant H ρ w hw h]
  have hp1 := invSym3K_polarize (repSymCubicFormK K ρ) (w.coweightMap h₁ : L) (w.coweightMap h₂ : L) (w.coweightMap h₃ : L)
  have hp2 := invSym3K_polarize (repSymCubicFormK K ρ) (h₁ : L) (h₂ : L) (h₃ : L)
  have hadd : ∀ a b : H, ((w.coweightMap a : H) : L) + ((w.coweightMap b : H) : L) = ((w.coweightMap (a + b) : H) : L) := fun a b => by rw [map_add]; rfl
  have hcoe : ∀ a b : H, ((a + b : H) : L) = (a : L) + (b : L) := fun _ _ => rfl
  rw [hadd h₁ h₂, hadd (h₁ + h₂) h₃, hadd h₁ h₃, hadd h₂ h₃, hdiag (h₁ + h₂ + h₃), hdiag (h₁ + h₂),
    hdiag (h₁ + h₃), hdiag (h₂ + h₃), hdiag h₁, hdiag h₂, hdiag h₃, hcoe, hcoe, hcoe, hcoe] at hp1
  have h6 : (6 : K) * (repCartanSym3FormK K H ρ (w.coweightMap h₁) (w.coweightMap h₂) (w.coweightMap h₃) - repCartanSym3FormK K H ρ h₁ h₂ h₃) = 0 := by
    change (6 : K) * (repSymCubicFormK K ρ (w.coweightMap h₁ : L) (w.coweightMap h₂ : L) (w.coweightMap h₃ : L) - repSymCubicFormK K ρ (h₁ : L) (h₂ : L) (h₃ : L)) = 0
    rw [mul_sub, hp1, hp2, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h6).resolve_left (by norm_num))

/-- **Headline Theorem 1 (General `W`-Invariant Cubic Vanishing ⇒ All-Rep Anomaly Freedom):**
Covers EVERY `[LieAlgebra.IsKilling K L]` with no nonzero `W`-invariant symmetric cubic on `H`
— including BOTH `-1 ∈ W` algebras AND `D_{2k+1}` (`SO(10)`) & `E_6` where `-1 ∉ W`. -/
theorem isKilling_no_nonzero_weyl_cubic_implies_all_reps_anomaly_free {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] [LieAlgebra.IsKilling K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
    (hNoCubic : ∀ T : Sym3FormK K H, (∀ w ∈ (LieAlgebra.IsKilling.rootSystem H).weylGroup,
      ∀ h₁ h₂ h₃ : H, T (w.coweightMap h₁) (w.coweightMap h₂) (w.coweightMap h₃) = T h₁ h₂ h₃) → ∀ h : H, T h h h = 0)
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] (ρ : L →ₗ⁅K⁆ Module.End K V) :
    (∀ x y z : L, repSymCubicTraceK K ρ x y z = 0) ∧ (∀ x : L, LinearMap.trace K V ((ρ x) ^ 3) = 0) := by
  have hCartan : ∀ h ∈ H, LinearMap.trace K V ((ρ h) ^ 3) = 0 := fun h hh => by
    have h0 := hNoCubic (repCartanSym3FormK K H ρ) (isKilling_repCartanSym3FormK_weyl_invariant H ρ) ⟨h, hh⟩
    rw [repCartanSym3FormK_apply, repSymCubicTraceK_diag] at h0; exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
  have hAll := (isKilling_repSymCubicTrace_eq_zero_iff_cartan H ρ).mp hCartan
  exact ⟨hAll, fun x => (mul_eq_zero.mp (by rw [← repSymCubicTraceK_diag]; exact hAll x x x)).resolve_left (by norm_num)⟩

/-- Algebraically closed (`ℂ`) form where `IsTriangularizable` is automatic. -/
theorem isKilling_no_nonzero_weyl_cubic_implies_all_reps_anomaly_free_of_isAlgClosed {K L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.IsKilling K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
    (hNoCubic : ∀ T : Sym3FormK K H, (∀ w ∈ (LieAlgebra.IsKilling.rootSystem H).weylGroup,
      ∀ h₁ h₂ h₃ : H, T (w.coweightMap h₁) (w.coweightMap h₂) (w.coweightMap h₃) = T h₁ h₂ h₃) → ∀ h : H, T h h h = 0)
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V] (ρ : L →ₗ⁅K⁆ Module.End K V) :
    (∀ x y z : L, repSymCubicTraceK K ρ x y z = 0) ∧ (∀ x : L, LinearMap.trace K V ((ρ x) ^ 3) = 0) :=
  isKilling_no_nonzero_weyl_cubic_implies_all_reps_anomaly_free H hNoCubic ρ
end WeylInvariantSym3

/-! ### 2. Coordinate Bridge to `CubicAnomalyClassification.lean` (`D_{2k+1}`, `E_6`, & All Non-`A_{n≥2}`) -/
section CoordinateCubicBridge
/-- Pull back a `Sym3FormK ℚ M` along `ψ : (Fin r → ℚ) →ₗ[ℚ] M` to a `HomogCubic r`. -/
def sym3FormToHomogCubic {r : ℕ} {M : Type*} [AddCommGroup M] [Module ℚ M] (T : Sym3FormK ℚ M) (ψ : (Fin r → ℚ) →ₗ[ℚ] M) : HomogCubic r where
  coeff i j k := T (ψ (cartanBasisVec i)) (ψ (cartanBasisVec j)) (ψ (cartanBasisVec k))
  symm12 _ _ _ := T.symm12 _ _ _
  symm23 _ _ _ := T.symm23 _ _ _
lemma sym3FormToHomogCubic_eval {r : ℕ} {M : Type*} [AddCommGroup M] [Module ℚ M]
    (T : Sym3FormK ℚ M) (ψ : (Fin r → ℚ) →ₗ[ℚ] M) (x : Fin r → ℚ) : (sym3FormToHomogCubic T ψ).eval x = T (ψ x) (ψ x) (ψ x) := by
  have hψ : ψ x = ∑ i : Fin r, x i • ψ (cartanBasisVec i) := by
    have hx : x = ∑ i : Fin r, x i • cartanBasisVec i := by funext j; simp [cartanBasisVec]
    conv_lhs => rw [hx]; simp only [map_sum, map_smul]
  change ∑ i, ∑ j, ∑ k, T.toFun (ψ (cartanBasisVec i)) (ψ (cartanBasisVec j)) (ψ (cartanBasisVec k)) * x i * x j * x k = T.toFun (ψ x) (ψ x) (ψ x)
  rw [hψ]; simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  have hsym : T.toFun (ψ (cartanBasisVec k)) (ψ (cartanBasisVec j)) (ψ (cartanBasisVec i)) =
      T.toFun (ψ (cartanBasisVec i)) (ψ (cartanBasisVec j)) (ψ (cartanBasisVec k)) := by rw [T.symm23, T.symm12, T.symm23]
  rw [hsym]; ring
/-- **Headline Theorem 2 (Coordinate Bridge to `weyl_invariant_cubic_classification`):**
For ANY `[LieAlgebra.IsKilling ℚ L]` with splitting Cartan `H` whose Weyl group realizes `simpleReflectionSet g`
of ANY non-`A_{n≥2}` `g : SimpleLieType` (`A₁, B_n, C_n, D_n (n ≥ 4), G₂, F₄, E₆, E₇, E₈`), EVERY finite-dimensional
`ρ : L →ₗ⁅ℚ⁆ Module.End ℚ V` is completely anomaly-free on ALL of `L × L × L`. -/
theorem isKilling_matching_weyl_type_all_reps_anomaly_free {L : Type*} [LieRing L] [LieAlgebra ℚ L] [FiniteDimensional ℚ L]
    [LieAlgebra.IsKilling ℚ L] (H : LieSubalgebra ℚ L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℚ H L]
    (g : SimpleLieType) (hNotAnGe2 : ¬ ∃ (n : ℕ) (hn : 1 ≤ n), g = .A n hn ∧ 2 ≤ n)
    (ψ : (Fin (cartanDim g) → ℚ) →ₗ[ℚ] H) (hSurj : ∀ h : H, ∃ x : Fin (cartanDim g) → ℚ, CartanTraceCond g x ∧ ψ x = h)
    (hIntertwine : ∀ f ∈ simpleReflectionSet g, ∃ w ∈ (LieAlgebra.IsKilling.rootSystem H).weylGroup, ∀ x, ψ (f x) = w.coweightMap (ψ x))
    {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (ρ : L →ₗ⁅ℚ⁆ Module.End ℚ V) :
    (∀ x y z : L, repSymCubicTraceK ℚ ρ x y z = 0) ∧ (∀ x : L, LinearMap.trace ℚ V ((ρ x) ^ 3) = 0) := by
  refine isKilling_no_nonzero_weyl_cubic_implies_all_reps_anomaly_free H (fun T hT h => ?_) ρ
  have hNoInv : ¬ HasNonzeroWeylInvariantCubic g := mt (weyl_invariant_cubic_classification g).mp hNotAnGe2
  let P : HomogCubic (cartanDim g) := sym3FormToHomogCubic T ψ
  have hPinv : ∀ f ∈ simpleReflectionSet g, ∀ x, P.eval (f x) = P.eval x := fun f hf x => by
    obtain ⟨w, hw, hwf⟩ := hIntertwine f hf; simp only [P, sym3FormToHomogCubic_eval, hwf x, hT w hw]
  obtain ⟨x, hxTr, hxEq⟩ := hSurj h; by_contra hne
  have hPne : P.eval x ≠ 0 := by rwa [sym3FormToHomogCubic_eval, hxEq]
  apply hNoInv; cases g with | A n hn => exact ⟨P, hPinv, x, hxTr, hPne⟩ | _ => exact ⟨P, hPinv, x, hPne⟩
/-- `LinearEquiv` form (`φ : H ≃ₗ[ℚ] (Fin (cartanDim g) → ℚ)`) for `B_n, C_n, D_n (n ≥ 4), G₂, F₄, E₆, E₇, E₈`. -/
theorem isKilling_matching_weyl_equiv_all_reps_anomaly_free {L : Type*} [LieRing L] [LieAlgebra ℚ L] [FiniteDimensional ℚ L]
    [LieAlgebra.IsKilling ℚ L] (H : LieSubalgebra ℚ L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℚ H L]
    (g : SimpleLieType) (hNotAn : ∀ n hn, g ≠ .A n hn) (φ : H ≃ₗ[ℚ] (Fin (cartanDim g) → ℚ))
    (hIntertwine : ∀ f ∈ simpleReflectionSet g, ∃ w ∈ (LieAlgebra.IsKilling.rootSystem H).weylGroup, ∀ h : H, φ (w.coweightMap h) = f (φ h))
    {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (ρ : L →ₗ⁅ℚ⁆ Module.End ℚ V) :
    (∀ x y z : L, repSymCubicTraceK ℚ ρ x y z = 0) ∧ (∀ x : L, LinearMap.trace ℚ V ((ρ x) ^ 3) = 0) :=
  isKilling_matching_weyl_type_all_reps_anomaly_free H g (fun ⟨n, hn, hEq, _⟩ => hNotAn n hn hEq)
    φ.symm.toLinearMap (fun h => ⟨φ h, by cases g with | A n hn => exact absurd rfl (hNotAn n hn) | _ => trivial, φ.symm_apply_apply h⟩)
    (fun f hf => by obtain ⟨w, hw, hwf⟩ := hIntertwine f hf; exact ⟨w, hw, fun x => φ.injective (by simp [hwf (φ.symm x)])⟩) ρ
/-- Explicit `D_{m ≥ 4}` (including `SO(10) = D₅` and all `D_{2k+1}`) unconditional all-rep theorem. -/
theorem isKilling_D_ge_four_all_reps_anomaly_free {L : Type*} [LieRing L] [LieAlgebra ℚ L] [FiniteDimensional ℚ L]
    [LieAlgebra.IsKilling ℚ L] (H : LieSubalgebra ℚ L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℚ H L]
    {m : ℕ} (hm : 4 ≤ m) (φ : H ≃ₗ[ℚ] (Fin m → ℚ))
    (hIntertwine : ∀ f ∈ dnSimples m (by omega), ∃ w ∈ (LieAlgebra.IsKilling.rootSystem H).weylGroup, ∀ h : H, φ (w.coweightMap h) = f (φ h))
    {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (ρ : L →ₗ⁅ℚ⁆ Module.End ℚ V) :
    (∀ x y z : L, repSymCubicTraceK ℚ ρ x y z = 0) ∧ (∀ x : L, LinearMap.trace ℚ V ((ρ x) ^ 3) = 0) :=
  isKilling_matching_weyl_equiv_all_reps_anomaly_free H (.D m hm) (by intro _ _ h; cases h) φ hIntertwine ρ
/-- Explicit `E₆` (where `-1 ∉ W(E₆)`) unconditional all-rep anomaly vanishing theorem. -/
theorem isKilling_E6_all_reps_anomaly_free {L : Type*} [LieRing L] [LieAlgebra ℚ L] [FiniteDimensional ℚ L]
    [LieAlgebra.IsKilling ℚ L] (H : LieSubalgebra ℚ L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℚ H L] (φ : H ≃ₗ[ℚ] (Fin 6 → ℚ))
    (hIntertwine : ∀ f ∈ e6Simples, ∃ w ∈ (LieAlgebra.IsKilling.rootSystem H).weylGroup, ∀ h : H, φ (w.coweightMap h) = f (φ h))
    {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] (ρ : L →ₗ⁅ℚ⁆ Module.End ℚ V) :
    (∀ x y z : L, repSymCubicTraceK ℚ ρ x y z = 0) ∧ (∀ x : L, LinearMap.trace ℚ V ((ρ x) ^ 3) = 0) :=
  isKilling_matching_weyl_equiv_all_reps_anomaly_free H .E6 (by intro _ _ h; cases h) φ hIntertwine ρ
end CoordinateCubicBridge

/-! ### 3. General Root-Basis `[IsKilling]`, Splitting Cartan & Orthogonal `-1 ∈ W` Engine -/
section RootBasisKillingEngine
/-- Defining representation of any matrix Lie subalgebra `S ≤ Matrix ι ι ℚ` on `ι → ℚ`. -/
def matLieSubalgebraStdRep {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : LieSubalgebra ℚ (Matrix ι ι ℚ)) : S →ₗ⁅ℚ⁆ Module.End ℚ (ι → ℚ) where
  toFun A := Matrix.toLin' A.val
  map_add' A B := map_add Matrix.toLin' A.val B.val
  map_smul' c A := map_smul Matrix.toLin' c A.val
  map_lie' {A B} := by
    change Matrix.toLin' (A.val * B.val - B.val * A.val) =
      Matrix.toLin' A.val * Matrix.toLin' B.val - Matrix.toLin' B.val * Matrix.toLin' A.val
    rw [map_sub, Matrix.toLin'_mul, Matrix.toLin'_mul]; rfl

/-- Off-Cartan cubic anomaly vanishing for the defining 2D representation of `sl (Fin 2) ℚ`. -/
theorem sl2_std_rep_full_off_cartan_cubic_anomaly_vanishes :
    (sl2GenHK ℚ + sl2GenEK ℚ + sl2GenFK ℚ ∉ (sl2CartanLie ℚ : Set _)) ∧
      ∀ x y z : SpecialLinear.sl (Fin 2) ℚ, repSymCubicTrace (slStdRep 2) x y z = 0 := by
  refine ⟨fun hmem => ?_,
    (isKilling_neg_one_in_weyl_all_reps_anomaly_free (sl2CartanLie ℚ) (sl2_neg_one_in_weylGroup ℚ) (slStdRep 2)).1⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have h01 := congrArg (fun A : SpecialLinear.sl (Fin 2) ℚ => A.val 0 1) hc
  simp [sl2GenHK, sl2GenEK, sl2GenFK] at h01

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L]
/-- Promote the Abelian Cartan submodule `D.H` of any `RootSpaceDecomp` to a `LieSubalgebra ℚ L`. -/
def cartanLieOfDecomp {ι : Type*} (D : RootSpaceDecomp L ι) : LieSubalgebra ℚ L where
  toSubmodule := D.H; lie_mem' {x y} hx hy := by rw [D.H_abelian ⟨x, hx⟩ ⟨y, hy⟩]; exact Submodule.zero_mem _
instance cartanLieOfDecomp_abelian {ι : Type*} (D : RootSpaceDecomp L ι) : IsLieAbelian (cartanLieOfDecomp D) :=
  ⟨fun h₁ h₂ => Subtype.ext (D.H_abelian ⟨h₁.1, h₁.2⟩ ⟨h₂.1, h₂.2⟩)⟩
/-- Every `RootSpaceDecomp` Cartan subalgebra automatically splits `L` (`IsTriangularizable`). -/
theorem cartanLieOfDecomp_isTriangularizable {ι : Type*} (D : RootSpaceDecomp L ι) :
    LieModule.IsTriangularizable ℚ (cartanLieOfDecomp D) L where
  maxGenEigenspace_eq_top h := by
    rw [eq_top_iff, ← D.span_eq_top]; refine sup_le ?_ (Submodule.span_le.mpr ?_)
    · intro x hx; refine Submodule.mem_iSup_of_mem (0 : ℚ) ((Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨1, ?_⟩)
      simp [pow_one, LieModule.toEnd_apply_apply, D.H_abelian ⟨h.1, h.2⟩ ⟨x, hx⟩]
    · rintro _ ⟨k, rfl⟩; refine Submodule.mem_iSup_of_mem (D.root k ⟨h.1, h.2⟩) ((Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨1, ?_⟩)
      simp [pow_one, LieModule.toEnd_apply_apply, D.isRootVec k ⟨h.1, h.2⟩]
/-- Any `RootSpaceDecomp` Cartan subalgebra with a regular element and root basis is `IsCartanSubalgebra`. -/
theorem cartanLieOfDecomp_isCartan {r n : ℕ} (D : RootSpaceDecomp L (Fin n))
    (b : Module.Basis (Fin r ⊕ Fin n) ℚ L) (hbH : ∀ i, b (Sum.inl i) ∈ D.H) (hbV : ∀ k, b (Sum.inr k) = D.vec k)
    (hReg : D.H) (hRegNe : ∀ k, D.root k hReg ≠ 0) : (cartanLieOfDecomp D).IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := by
    apply le_antisymm _ (LieSubalgebra.le_normalizer _); intro z hz
    have hbrH : ⁅(hReg : L), z⁆ ∈ D.H := by rw [← lie_skew]; exact D.H.neg_mem ((LieSubalgebra.mem_normalizer_iff _ _).mp hz hReg.1 hReg.2)
    have hact : ∀ (u : L) (k : Fin n), b.repr ⁅(hReg : L), u⁆ (Sum.inr k) = D.root k hReg * b.repr u (Sum.inr k) := fun u k => by
      conv_lhs => rw [← b.sum_repr u, Fintype.sum_sum_type]
      rw [lie_add, lie_sum, lie_sum, map_add, map_sum, map_sum, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.finsetSum_apply,
        Finset.sum_eq_zero fun i _ => by rw [lie_smul, D.H_abelian hReg ⟨_, hbH i⟩, smul_zero, map_zero, Finsupp.zero_apply], zero_add]
      trans ∑ j : Fin n, b.repr u (Sum.inr j) * (D.root j hReg * if j = k then (1 : ℚ) else 0)
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [lie_smul, hbV j, D.isRootVec j hReg, ← hbV j, smul_smul, map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul]
        by_cases hjk : j = k <;> simp [hjk]
      · simp [mul_comm]
    have hcoeff : ∀ k : Fin n, b.repr z (Sum.inr k) = 0 := fun k => by
      have hw : b.repr ⁅(hReg : L), z⁆ (Sum.inr k) = 0 := by
        have h1 := hact ⁅(hReg : L), z⁆ k; rw [D.H_abelian hReg ⟨_, hbrH⟩, map_zero, Finsupp.zero_apply] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left (hRegNe k)
      have h2 := hact z k; rw [hw] at h2; exact (mul_eq_zero.mp h2.symm).resolve_left (hRegNe k)
    have hV0 : ∑ k : Fin n, b.repr z (Sum.inr k) • b (Sum.inr k) = 0 := Finset.sum_eq_zero fun k _ => by rw [hcoeff k, zero_smul]
    rw [← b.sum_repr z, Fintype.sum_sum_type, hV0, add_zero]; exact Submodule.sum_mem _ fun i _ => D.H.smul_mem _ (hbH i)
private lemma killingForm_eq_zero_of_weight_sum_ne_zero {H : Submodule ℚ L} {α β : H → ℚ} {x y : L}
    (hx : ∀ h : H, ⁅(h : L), x⁆ = α h • x) (hy : ∀ h : H, ⁅(h : L), y⁆ = β h • y) {h₀ : H} (hne : α h₀ + β h₀ ≠ 0) :
    killingForm ℚ L x y = 0 := by
  have hinv : killingForm ℚ L ⁅(h₀ : L), x⁆ y + killingForm ℚ L x ⁅(h₀ : L), y⁆ = 0 := by
    change LieModule.traceForm ℚ L L ⁅(h₀ : L), x⁆ y + LieModule.traceForm ℚ L L x ⁅(h₀ : L), y⁆ = 0
    rw [LieModule.traceForm_apply_lie_apply', neg_add_cancel]
  rw [hx h₀, hy h₀, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, ← add_mul] at hinv
  exact (mul_eq_zero.mp hinv).resolve_left hne
private lemma killingForm_root_pair_identity {H : Submodule ℚ L} {α : H → ℚ} {x y : L}
    (hx : ∀ h : H, ⁅(h : L), x⁆ = α h • x) (h : H) : α h * killingForm ℚ L x y = killingForm ℚ L (h : L) ⁅x, y⁆ := by
  have hinv : killingForm ℚ L ⁅x, (h : L)⁆ y + killingForm ℚ L (h : L) ⁅x, y⁆ = 0 := by
    change LieModule.traceForm ℚ L L ⁅x, (h : L)⁆ y + LieModule.traceForm ℚ L L (h : L) ⁅x, y⁆ = 0
    rw [LieModule.traceForm_apply_lie_apply', neg_add_cancel]
  rw [← lie_skew, hx h, map_neg, LinearMap.neg_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at hinv; linarith
private lemma killingForm_cartan_eq_sum_roots {r n : ℕ} (D : RootSpaceDecomp L (Fin n))
    (b : Module.Basis (Fin r ⊕ Fin n) ℚ L) (hbH : ∀ i, b (Sum.inl i) ∈ D.H) (hbV : ∀ k, b (Sum.inr k) = D.vec k)
    (h₁ h₂ : D.H) : killingForm ℚ L (h₁ : L) (h₂ : L) = ∑ k : Fin n, D.root k h₁ * D.root k h₂ := by
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℚ b, Matrix.trace, Fintype.sum_sum_type]
  have hL : ∑ i : Fin r, Matrix.diag (LinearMap.toMatrix b b (LieAlgebra.ad ℚ L h₁ ∘ₗ LieAlgebra.ad ℚ L h₂)) (Sum.inl i) = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [Matrix.diag_apply, LinearMap.toMatrix_apply, D.H_abelian h₂ ⟨_, hbH i⟩]
  rw [hL, zero_add]; refine Finset.sum_congr rfl fun k _ => ?_
  have hact : (LieAlgebra.ad ℚ L h₁ ∘ₗ LieAlgebra.ad ℚ L h₂) (b (Sum.inr k)) = (D.root k h₁ * D.root k h₂) • b (Sum.inr k) := by
    change ⁅(h₁ : L), ⁅(h₂ : L), b (Sum.inr k)⁆⁆ = _; rw [hbV k, D.isRootVec k h₂, lie_smul, D.isRootVec k h₁, smul_smul, mul_comm]
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hact, map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- **Zero-Determinant `[LieAlgebra.IsKilling ℚ L]` Criterion on Any Root Basis:**
Proves nondegeneracy of `killingForm ℚ L` purely from weight orthogonality and Cartan/root-pair invariance. -/
theorem isKilling_of_rootBasis {r n : ℕ} (D : RootSpaceDecomp L (Fin n)) (b : Module.Basis (Fin r ⊕ Fin n) ℚ L)
    (hbH : ∀ i, b (Sum.inl i) ∈ D.H) (hbV : ∀ k, b (Sum.inr k) = D.vec k)
    (pair : Fin n → Fin n) (hPairRoot : ∀ k, D.root (pair k) = -D.root k) (hRootInj : Function.Injective D.root)
    (hCartanND : ∀ c : Fin r → ℚ, (∀ i : Fin r, ∑ j : Fin r, c j * (∑ k : Fin n, D.root k ⟨_, hbH j⟩ * D.root k ⟨_, hbH i⟩) = 0) → ∀ j : Fin r, c j = 0)
    (hPairNZ : ∀ k : Fin n, ∃ h : D.H, killingForm ℚ L (h : L) ⁅D.vec (pair k), D.vec k⁆ ≠ 0) : LieAlgebra.IsKilling ℚ L := by
  constructor; ext A; simp only [LieIdeal.mem_killingCompl, LieSubmodule.mem_top, forall_true_left, LieSubmodule.mem_bot]
  refine ⟨fun hA => ?_, fun h0 B => by rw [h0, map_zero]⟩
  have hwt0 : ∀ (i : Fin r) (h : D.H), ⁅(h : L), b (Sum.inl i)⁆ = (0 : D.H → ℚ) h • b (Sum.inl i) := fun i h => by simp [D.H_abelian h ⟨_, hbH i⟩]
  have hne0 : ∀ k, ∃ h : D.H, D.root k h ≠ 0 := fun k => by by_contra h; push Not at h; exact D.root_ne_zero k (LinearMap.ext h)
  have hK_HV : ∀ i k, killingForm ℚ L (b (Sum.inl i)) (D.vec k) = 0 := fun i k => by obtain ⟨h, hh⟩ := hne0 k; exact killingForm_eq_zero_of_weight_sum_ne_zero (hwt0 i) (D.isRootVec k) (by simpa using hh)
  have hK_VH : ∀ k i, killingForm ℚ L (D.vec k) (b (Sum.inl i)) = 0 := fun k i => by obtain ⟨h, hh⟩ := hne0 k; exact killingForm_eq_zero_of_weight_sum_ne_zero (D.isRootVec k) (hwt0 i) (by simpa using hh)
  have hK_VV : ∀ m k, m ≠ k → killingForm ℚ L (D.vec (pair k)) (D.vec m) = 0 := fun m k hmk => by
    have hsum_ne : D.root (pair k) + D.root m ≠ 0 := fun h0 => hmk (hRootInj (by rw [hPairRoot k] at h0; exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, add_comm] using h0)))
    have ⟨h, hh⟩ : ∃ h : D.H, D.root (pair k) h + D.root m h ≠ 0 := by by_contra hall; push Not at hall; exact hsum_ne (LinearMap.ext hall)
    exact killingForm_eq_zero_of_weight_sum_ne_zero (D.isRootVec (pair k)) (D.isRootVec m) hh
  have hcH : ∀ j : Fin r, b.repr A (Sum.inl j) = 0 := hCartanND _ fun i => by
    have h0 := hA (b (Sum.inl i)); conv_lhs at h0 => rw [← b.sum_repr A, Fintype.sum_sum_type]
    rw [map_add, map_sum, map_sum] at h0; simp only [map_smul, smul_eq_mul] at h0
    have hV0 : ∑ k : Fin n, b.repr A (Sum.inr k) * killingForm ℚ L (b (Sum.inl i)) (b (Sum.inr k)) = 0 := Finset.sum_eq_zero fun k _ => by rw [hbV k, hK_HV i k, mul_zero]
    rw [hV0, add_zero] at h0; refine (Finset.sum_congr rfl fun j _ => ?_).trans h0
    rw [killingForm_cartan_eq_sum_roots D b hbH hbV ⟨_, hbH i⟩ ⟨_, hbH j⟩]
    exact congrArg (b.repr A (Sum.inl j) * ·) (Finset.sum_congr rfl fun k _ => mul_comm _ _)
  have hcV : ∀ k : Fin n, b.repr A (Sum.inr k) = 0 := fun k => by
    have h0 := hA (D.vec (pair k)); conv_lhs at h0 => rw [← b.sum_repr A, Fintype.sum_sum_type]
    rw [map_add, map_sum, map_sum] at h0; simp only [map_smul, smul_eq_mul] at h0
    have hH0 : ∑ j : Fin r, b.repr A (Sum.inl j) * killingForm ℚ L (D.vec (pair k)) (b (Sum.inl j)) = 0 := Finset.sum_eq_zero fun j _ => by rw [hK_VH (pair k) j, mul_zero]
    rw [hH0, zero_add, Finset.sum_eq_single k (fun m _ hmk => by rw [hbV m, hK_VV m k hmk, mul_zero]) (fun hk => absurd (Finset.mem_univ k) hk), hbV k] at h0
    obtain ⟨h, hh⟩ := hPairNZ k
    have hpair_ne : killingForm ℚ L (D.vec (pair k)) (D.vec k) ≠ 0 := fun hz => by
      have hid := killingForm_root_pair_identity (y := D.vec k) (D.isRootVec (pair k)) h; rw [hz, mul_zero] at hid; exact hh hid.symm
    exact (mul_eq_zero.mp h0).resolve_right hpair_ne
  rw [← b.sum_repr A, Fintype.sum_sum_type]; simp [hcH, hcV]

/-- **Two Orthogonal `sl₂`-Triples ⇒ `-1 ∈ (IsKilling.rootSystem H).weylGroup`:**
Realizes `-1` on `H = span {h₀, h₁}` as the product of the two orthogonal root reflections `s_{α₀} * s_{α₁}`. -/
theorem neg_one_in_weylGroup_of_two_orth_sl2Triples [FiniteDimensional ℚ L] [LieAlgebra.IsKilling ℚ L]
    (H : LieSubalgebra ℚ L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℚ H L]
    {h₀ h₁ : H} (hSpan : ∀ h : H, ∃ a b : ℚ, h = a • h₀ + b • h₁)
    {e₀ f₀ e₁ f₁ : L} (ht₀ : IsSl2Triple (h₀ : L) e₀ f₀) (ht₁ : IsSl2Triple (h₁ : L) e₁ f₁) (α₀ α₁ : H → ℚ)
    (he₀ : ∀ h : H, ⁅(h : L), e₀⁆ = α₀ h • e₀) (hf₀ : ∀ h : H, ⁅(h : L), f₀⁆ = (-α₀ h) • f₀)
    (he₁ : ∀ h : H, ⁅(h : L), e₁⁆ = α₁ h • e₁) (hf₁ : ∀ h : H, ⁅(h : L), f₁⁆ = (-α₁ h) • f₁) (h01 : α₀ h₁ = 0) (h10 : α₁ h₀ = 0) :
    ∃ w ∈ (LieAlgebra.IsKilling.rootSystem H).weylGroup, ∀ h : H, w.coweightMap h = -h := by
  let P := LieAlgebra.IsKilling.rootSystem H
  have mkRoot : ∀ {hA : H} {e f : L} (ht : IsSl2Triple (hA : L) e f) (α : H → ℚ) (he : ∀ h : H, ⁅(h : L), e⁆ = α h • e)
      (hf : ∀ h : H, ⁅(h : L), f⁆ = (-α h) • f), ∃ r : H.root, (∀ h : H, (r.1 : H → ℚ) h = α h) ∧ P.coroot r = hA := fun {hA e f} ht α he hf => by
    have he_mem : e ∈ LieAlgebra.rootSpace H α := by rw [LieAlgebra.rootSpace, LieModule.mem_genWeightSpace]; exact fun h => ⟨1, by simp [pow_one, LieModule.toEnd_apply_apply, he h]⟩
    have hf_mem : f ∈ LieAlgebra.rootSpace H (-α) := by rw [LieAlgebra.rootSpace, LieModule.mem_genWeightSpace]; exact fun h => ⟨1, by simp [pow_one, LieModule.toEnd_apply_apply, Pi.neg_apply, hf h]⟩
    let w : LieModule.Weight ℚ H L := ⟨α, fun hbot => ht.e_ne_zero (by simpa [hbot] using he_mem)⟩
    have h1 := he hA; rw [ht.lie_h_e_smul (R := ℚ)] at h1; have hα_hA : α hA = 2 := smul_left_injective ℚ ht.e_ne_zero h1.symm
    have hw_nz : w.IsNonZero := fun hz => by have h0 : α hA = 0 := congrFun hz.eq hA; rw [hα_hA] at h0; norm_num at h0
    exact ⟨⟨w, by simpa [LieSubalgebra.root] using hw_nz⟩, fun _ => rfl, Subtype.ext (ht.h_eq_coroot hw_nz he_mem hf_mem).symm⟩
  obtain ⟨r₀, hr₀_val, hr₀_cor⟩ := mkRoot ht₀ α₀ he₀ hf₀; obtain ⟨r₁, hr₁_val, hr₁_cor⟩ := mkRoot ht₁ α₁ he₁ hf₁
  have h00' := he₀ h₀; rw [ht₀.lie_h_e_smul (R := ℚ)] at h00'; have hα00 : α₀ h₀ = 2 := smul_left_injective ℚ ht₀.e_ne_zero h00'.symm
  have h11' := he₁ h₁; rw [ht₁.lie_h_e_smul (R := ℚ)] at h11'; have hα11 : α₁ h₁ = 2 := smul_left_injective ℚ ht₁.e_ne_zero h11'.symm
  let w := RootPairing.Equiv.reflection P r₀ * RootPairing.Equiv.reflection P r₁
  refine ⟨w, Subgroup.mul_mem _ (P.reflection_mem_weylGroup r₀) (P.reflection_mem_weylGroup r₁), fun h => ?_⟩
  obtain ⟨a, b, rfl⟩ := hSpan h
  have hs₀ : ∀ x : H, P.coreflection r₀ x = x - α₀ x • h₀ := fun x => by rw [RootPairing.coreflection_apply, hr₀_cor]; exact congrArg (fun c => x - c • h₀) (hr₀_val x)
  have hs₁ : ∀ x : H, P.coreflection r₁ x = x - α₁ x • h₁ := fun x => by rw [RootPairing.coreflection_apply, hr₁_cor]; exact congrArg (fun c => x - c • h₁) (hr₁_val x)
  have hw_apply : w.coweightMap (a • h₀ + b • h₁) = P.coreflection r₁ (P.coreflection r₀ (a • h₀ + b • h₁)) := rfl
  rw [hw_apply, map_add, map_smul, map_smul, hs₀ h₀, hs₀ h₁, hα00, h01, zero_smul, sub_zero,
    map_add, map_smul, map_smul, map_sub, map_smul, hs₁ h₀, hs₁ h₁, h10, hα11, zero_smul, sub_zero]; module
end RootBasisKillingEngine

end EverythingIsALie.Lie.Anomalies