/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D.WeylAlgebra4D
import SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D.PolynomialWedgeBW4D

/-!
# Bounded Weyl *-Algebras `𝒜_W(W_R)`, `𝒜_W(W_L)`, Commutants, and Von Neumann Algebras `ℛ(W_R)`, `ℛ(W_L)`

Defines the bounded Weyl *-algebras `𝒜_W(W_R)` and `𝒜_W(W_L)` in `B(BosonicFockHilbert m)`,
their von Neumann bicommutants `ℛ(W_R) := 𝒜_W(W_R)''` and `ℛ(W_L) := 𝒜_W(W_L)''`, the geometric
modular automorphisms `conjByJ` (`A ↦ J A J`) and `boostAut` (`A ↦ U(Λ₁(t)) A U(Λ₁(-t))`),
proves `wedge_modular_action_vn`, Reeh–Schlieder cyclicity of `𝒜_W(W_R) Ω` and `𝒜_W(W_L) Ω`,
wedge locality `𝒜_W(W_L) ⊆ 𝒜_W(W_R)'`, and the exact action `J Δ^{1/2} (A Ω) = A† Ω` on
`𝒜_W(W_R)`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D

open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Symmetries
open SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology Set
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: Polymorphic Operator Algebra Helpers on Complex Hilbert Spaces -/

/-- Bounded operator type `B(BosonicFockHilbert m)`. -/
abbrev FockOp (m : ℝ) := BosonicFockHilbert m →L[ℂ] BosonicFockHilbert m

def clmZero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] : E →L[ℂ] E := 0
def clmAdd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (A B : E →L[ℂ] E) : E →L[ℂ] E := A + B
def clmSub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (A B : E →L[ℂ] E) : E →L[ℂ] E := A - B
def clmSmul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (c : ℂ) (A : E →L[ℂ] E) : E →L[ℂ] E := c • A
def clmAdj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) : E →L[ℂ] E := A.adjoint

lemma clmZero_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (x : E) :
    (clmZero : E →L[ℂ] E) x = 0 := rfl
lemma clmAdd_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (A B : E →L[ℂ] E) (x : E) :
    clmAdd A B x = A x + B x := rfl
lemma clmSub_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (A B : E →L[ℂ] E) (x : E) :
    clmSub A B x = A x - B x := rfl
lemma clmSmul_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (c : ℂ) (A : E →L[ℂ] E) (x : E) :
    clmSmul c A x = c • A x := rfl
lemma clmSub_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {A B : E →L[ℂ] E} :
    clmSub A B = clmZero → A = B := sub_eq_zero.mp
lemma clmZero_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (A : E →L[ℂ] E) :
    clmAdd clmZero A = A := zero_add A
lemma clmAdd_assoc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (A B C : E →L[ℂ] E) :
    clmAdd (clmAdd A B) C = clmAdd A (clmAdd B C) := add_assoc A B C
lemma clmSmul_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (c : ℂ) :
    clmSmul c (clmZero : E →L[ℂ] E) = clmZero := smul_zero c
lemma clmSmul_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (c : ℂ) (A B : E →L[ℂ] E) :
    clmSmul c (clmAdd A B) = clmAdd (clmSmul c A) (clmSmul c B) := smul_add c A B
lemma clmSmul_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (c d : ℂ) (A : E →L[ℂ] E) :
    clmSmul c (clmSmul d A) = clmSmul (c * d) A := smul_smul c d A
lemma clmAdd_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (A B C : E →L[ℂ] E) :
    (clmAdd A B).comp C = clmAdd (A.comp C) (B.comp C) := ContinuousLinearMap.add_comp A B C
lemma clmComp_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (A B C : E →L[ℂ] E) :
    A.comp (clmAdd B C) = clmAdd (A.comp B) (A.comp C) := ContinuousLinearMap.comp_add A B C
lemma clmZero_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (A : E →L[ℂ] E) :
    (clmZero : E →L[ℂ] E).comp A = clmZero := ContinuousLinearMap.zero_comp A
lemma clmComp_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (A : E →L[ℂ] E) :
    A.comp (clmZero : E →L[ℂ] E) = clmZero := ContinuousLinearMap.comp_zero A
lemma clmAdj_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :
    clmAdj (ContinuousLinearMap.id ℂ E) = ContinuousLinearMap.id ℂ E := ContinuousLinearMap.adjoint_id
lemma clmAdj_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] :
    clmAdj (clmZero : E →L[ℂ] E) = clmZero := map_zero ContinuousLinearMap.adjoint
lemma clmAdj_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A B : E →L[ℂ] E) : clmAdj (clmAdd A B) = clmAdd (clmAdj A) (clmAdj B) :=
  map_add ContinuousLinearMap.adjoint A B
lemma clmAdj_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (c : ℂ) (A : E →L[ℂ] E) : clmAdj (clmSmul c A) = clmSmul (starRingEnd ℂ c) (clmAdj A) :=
  ContinuousLinearMap.adjoint.map_smulₛₗ c A
lemma clmAdj_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A B : E →L[ℂ] E) : clmAdj (A.comp B) = (clmAdj B).comp (clmAdj A) :=
  ContinuousLinearMap.adjoint_comp A B
lemma clmAdj_adj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) : clmAdj (clmAdj A) = A := ContinuousLinearMap.adjoint_adjoint A
lemma clmAdj_eq_of_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {A B : E →L[ℂ] E} (h : ∀ x y : E, ⟪A x, y⟫_ℂ = ⟪x, B y⟫_ℂ) :
    clmAdj A = B := by
  refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  rw [clmAdj, ContinuousLinearMap.adjoint_inner_right]; exact h x y

/-! ### Section 2: Bounded Weyl *-Algebras `𝒜_W(K)`, Commutant `𝒮'`, and Von Neumann Algebras `ℛ(W_R)`, `ℛ(W_L)` -/

/-- Bounded Weyl unitary operator `W(h)` viewed in `FockOp m = B(BosonicFockHilbert m)`. -/
def weylOpCLM {m : ℝ} (hm : 0 < m) (h : Lp ℂ 2 (onShellMeasure m)) : FockOp m :=
  (weylOp hm h).toLinearIsometry.toContinuousLinearMap

@[simp] lemma weylOpCLM_apply {m : ℝ} (hm : 0 < m) (h : Lp ℂ 2 (onShellMeasure m))
    (Ψ : BosonicFockHilbert m) : weylOpCLM hm h Ψ = weylOp hm h Ψ := rfl

/-- Bounded Weyl *-algebra `𝒜_W(K) ⊆ B(BosonicFockHilbert m)` generated by `{W(h) | h ∈ K}`. -/
inductive IsWeylAlg {m : ℝ} (hm : 0 < m) (K : Submodule ℝ (Lp ℂ 2 (onShellMeasure m))) : FockOp m → Prop
  | id : IsWeylAlg hm K (ContinuousLinearMap.id ℂ (BosonicFockHilbert m))
  | weyl (h : Lp ℂ 2 (onShellMeasure m)) (hh : h ∈ K) : IsWeylAlg hm K (weylOpCLM hm h)
  | add {A B} : IsWeylAlg hm K A → IsWeylAlg hm K B → IsWeylAlg hm K (clmAdd A B)
  | smul (c : ℂ) {A} : IsWeylAlg hm K A → IsWeylAlg hm K (clmSmul c A)
  | comp {A B} : IsWeylAlg hm K A → IsWeylAlg hm K B → IsWeylAlg hm K (A.comp B)

/-- Right-wedge and left-wedge bounded Weyl *-algebras `𝒜_W(W_R)` and `𝒜_W(W_L)`. -/
def weylAlgR {m : ℝ} (hm : 0 < m) : Set (FockOp m) := { A | IsWeylAlg hm (wedgeRealSubspace hm) A }
def weylAlgL {m : ℝ} (hm : 0 < m) : Set (FockOp m) := { A | IsWeylAlg hm (leftWedgeRealSubspace hm) A }

/-- Operator commutant `𝒮' = {A ∈ B(ℋ) | ∀ B ∈ 𝒮, A B = B A}`. -/
def opCommutant {m : ℝ} (𝒮 : Set (FockOp m)) : Set (FockOp m) :=
  { A | ∀ B ∈ 𝒮, A.comp B = B.comp A }

/-- Von Neumann wedge algebras `ℛ(W_R) := 𝒜_W(W_R)''` and `ℛ(W_L) := 𝒜_W(W_L)''`. -/
def wedgeVNAlgR {m : ℝ} (hm : 0 < m) : Set (FockOp m) := opCommutant (opCommutant (weylAlgR hm))
def wedgeVNAlgL {m : ℝ} (hm : 0 < m) : Set (FockOp m) := opCommutant (opCommutant (weylAlgL hm))

lemma weylOpCLM_adjoint {m : ℝ} (hm : 0 < m) (h : Lp ℂ 2 (onShellMeasure m)) :
    clmAdj (weylOpCLM hm h) = weylOpCLM hm (-h) :=
  clmAdj_eq_of_inner fun x y => weylOp_adj hm h x y

lemma isWeylAlg_adjoint {m : ℝ} (hm : 0 < m) {K : Submodule ℝ (Lp ℂ 2 (onShellMeasure m))}
    {A : FockOp m} (hA : IsWeylAlg hm K A) : IsWeylAlg hm K (clmAdj A) := by
  induction hA with
  | id => rw [clmAdj_id]; exact IsWeylAlg.id
  | weyl h hh => rw [weylOpCLM_adjoint]; exact IsWeylAlg.weyl (-h) (K.neg_mem hh)
  | @add A B _ _ ihA ihB => rw [clmAdj_add A B]; exact IsWeylAlg.add ihA ihB
  | @smul c A _ ihA => rw [clmAdj_smul c A]; exact IsWeylAlg.smul (starRingEnd ℂ c) ihA
  | @comp A B _ _ ihA ihB => rw [clmAdj_comp A B]; exact IsWeylAlg.comp ihB ihA

lemma opCommutant_anti {m : ℝ} {𝒮₁ 𝒮₂ : Set (FockOp m)} (h : 𝒮₁ ⊆ 𝒮₂) :
    opCommutant 𝒮₂ ⊆ opCommutant 𝒮₁ := fun _ hA B hB => hA B (h hB)

lemma subset_bicommutant {m : ℝ} (𝒮 : Set (FockOp m)) : 𝒮 ⊆ opCommutant (opCommutant 𝒮) :=
  fun A hA _ hB => (hB A hA).symm

lemma opCommutant_tricomm {m : ℝ} (𝒮 : Set (FockOp m)) :
    opCommutant (opCommutant (opCommutant 𝒮)) = opCommutant 𝒮 :=
  Set.Subset.antisymm (opCommutant_anti (subset_bicommutant 𝒮)) (subset_bicommutant (opCommutant 𝒮))

lemma opCommutant_adjoint {m : ℝ} {𝒮 : Set (FockOp m)} (h𝒮 : ∀ B ∈ 𝒮, clmAdj B ∈ 𝒮)
    {A : FockOp m} (hA : A ∈ opCommutant 𝒮) : clmAdj A ∈ opCommutant 𝒮 := fun B hB => by
  have h1 := congr_arg clmAdj (hA (clmAdj B) (h𝒮 B hB))
  rw [clmAdj_comp, clmAdj_comp, clmAdj_adj] at h1
  exact h1.symm

lemma wedgeVNAlgR_adjoint {m : ℝ} (hm : 0 < m) {A : FockOp m} (hA : A ∈ wedgeVNAlgR hm) :
    clmAdj A ∈ wedgeVNAlgR hm :=
  opCommutant_adjoint (fun _ hB => opCommutant_adjoint (fun _ hC => isWeylAlg_adjoint hm hC) hB) hA

lemma wedgeVNAlgL_adjoint {m : ℝ} (hm : 0 < m) {A : FockOp m} (hA : A ∈ wedgeVNAlgL hm) :
    clmAdj A ∈ wedgeVNAlgL hm :=
  opCommutant_adjoint (fun _ hB => opCommutant_adjoint (fun _ hC => isWeylAlg_adjoint hm hC) hB) hA

private def conjByAntiIso {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (J : E ≃ₗᵢ⋆[ℂ] E) (A : E →L[ℂ] E) : E →L[ℂ] E :=
  LinearMap.mkContinuous
    { toFun := fun x => J (A (J x))
      map_add' := fun x y => by rw [J.map_add, A.map_add, J.map_add]
      map_smul' := fun c x => by rw [J.map_smulₛₗ, A.map_smul, J.map_smulₛₗ, RingHom.id_apply, starRingEnd_self_apply] }
    ‖A‖ fun x => by
      change ‖J (A (J x))‖ ≤ ‖A‖ * ‖x‖
      rw [J.norm_map]; exact (A.le_opNorm (J x)).trans_eq (by rw [J.norm_map])

/-- Conjugation `A ↦ J A J` on `B(BosonicFockHilbert m)` (`ℂ`-linear *-automorphism). -/
def conjByJ {m : ℝ} (hm : 0 < m) (A : FockOp m) : FockOp m := conjByAntiIso (wedgeConjFock hm) A

@[simp] lemma conjByJ_apply {m : ℝ} (hm : 0 < m) (A : FockOp m) (Ψ : BosonicFockHilbert m) :
    conjByJ hm A Ψ = wedgeConjFock hm (A (wedgeConjFock hm Ψ)) := rfl

lemma conjByJ_involutive {m : ℝ} (hm : 0 < m) (A : FockOp m) : conjByJ hm (conjByJ hm A) = A :=
  ContinuousLinearMap.ext fun Ψ =>
    (wedgeConjFock_involutive hm (A (wedgeConjFock hm (wedgeConjFock hm Ψ)))).trans
      (congr_arg A (wedgeConjFock_involutive hm Ψ))

lemma conjByJ_comp {m : ℝ} (hm : 0 < m) (A B : FockOp m) :
    conjByJ hm (A.comp B) = (conjByJ hm A).comp (conjByJ hm B) :=
  ContinuousLinearMap.ext fun Ψ =>
    congr_arg (wedgeConjFock hm) (congr_arg A (wedgeConjFock_involutive hm (B (wedgeConjFock hm Ψ))).symm)

private lemma conjByAntiIso_adjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (J : E ≃ₗᵢ⋆[ℂ] E) (hJinv : ∀ x, J (J x) = x) (hJinn : ∀ x y, ⟪J x, J y⟫_ℂ = ⟪y, x⟫_ℂ)
    (A : E →L[ℂ] E) : clmAdj (conjByAntiIso J A) = conjByAntiIso J (clmAdj A) :=
  clmAdj_eq_of_inner fun x y => by
    change ⟪J (A (J x)), y⟫_ℂ = ⟪x, J (A.adjoint (J y))⟫_ℂ
    calc ⟪J (A (J x)), y⟫_ℂ
        = ⟪J (A (J x)), J (J y)⟫_ℂ := by rw [hJinv y]
      _ = ⟪J y, A (J x)⟫_ℂ := hJinn _ _
      _ = ⟪A.adjoint (J y), J x⟫_ℂ := (ContinuousLinearMap.adjoint_inner_left A (J x) (J y)).symm
      _ = ⟪J (J (A.adjoint (J y))), J x⟫_ℂ := by rw [hJinv]
      _ = ⟪x, J (A.adjoint (J y))⟫_ℂ := hJinn _ _

lemma conjByJ_adjoint {m : ℝ} (hm : 0 < m) (A : FockOp m) :
    clmAdj (conjByJ hm A) = conjByJ hm (clmAdj A) :=
  conjByAntiIso_adjoint (wedgeConjFock hm) (wedgeConjFock_involutive hm) (wedgeConjFock_inner hm) A

lemma conjByJ_weylOpCLM {m : ℝ} (hm : 0 < m) (h : Lp ℂ 2 (onShellMeasure m)) :
    conjByJ hm (weylOpCLM hm h) = weylOpCLM hm (-wedgeConjOneParticle hm h) :=
  ContinuousLinearMap.ext fun Ψ =>
    (wedgeConjFock_weylOp hm h (wedgeConjFock hm Ψ)).trans
      (congr_arg (weylOp hm (-wedgeConjOneParticle hm h)) (wedgeConjFock_involutive hm Ψ))

/-- Boost automorphism `α_t(A) = U(Λ₁(t)) A U(Λ₁(-t))` on `B(BosonicFockHilbert m)`. -/
def boostAut {m : ℝ} (hm : 0 < m) (t : ℝ) (A : FockOp m) : FockOp m :=
  ((boostFock hm t).toLinearIsometry.toContinuousLinearMap).comp
    (A.comp (boostFock hm (-t)).toLinearIsometry.toContinuousLinearMap)

@[simp] lemma boostAut_apply {m : ℝ} (hm : 0 < m) (t : ℝ) (A : FockOp m) (Ψ : BosonicFockHilbert m) :
    boostAut hm t A Ψ = boostFock hm t (A (boostFock hm (-t) Ψ)) := rfl

lemma boostAut_weylOpCLM {m : ℝ} (hm : 0 < m) (t : ℝ) (h : Lp ℂ 2 (onShellMeasure m)) :
    boostAut hm t (weylOpCLM hm h) = weylOpCLM hm (boostOneParticle hm t h) :=
  ContinuousLinearMap.ext fun Ψ =>
    (boostFock_weylOp hm t h (boostFock hm (-t) Ψ)).trans
      (congr_arg (weylOp hm (boostOneParticle hm t h))
        ((boostFock_add hm t (-t) Ψ).symm.trans ((congr_arg (fun r => boostFock hm r Ψ) (add_neg_cancel t)).trans (boostFock_zero hm Ψ))))

lemma boostAut_comp {m : ℝ} (hm : 0 < m) (t : ℝ) (A B : FockOp m) :
    boostAut hm t (A.comp B) = (boostAut hm t A).comp (boostAut hm t B) :=
  ContinuousLinearMap.ext fun Ψ =>
    congr_arg (boostFock hm t) (congr_arg A ((boostFock_add hm (-t) t (B (boostFock hm (-t) Ψ))).symm.trans
      ((congr_arg (fun r => boostFock hm r _) (neg_add_cancel t)).trans (boostFock_zero hm _))).symm)

lemma boostAut_add_param {m : ℝ} (hm : 0 < m) (s t : ℝ) (A : FockOp m) :
    boostAut hm s (boostAut hm t A) = boostAut hm (s + t) A :=
  ContinuousLinearMap.ext fun Ψ =>
    ((boostFock_add hm s t _).symm.trans
      (congr_arg (boostFock hm (s + t)) (congr_arg A
        ((boostFock_add hm (-t) (-s) Ψ).symm.trans (congr_arg (fun r => boostFock hm r Ψ) (by ring))))))

lemma boostAut_zero_param {m : ℝ} (hm : 0 < m) (A : FockOp m) : boostAut hm 0 A = A :=
  ContinuousLinearMap.ext fun Ψ =>
    (boostFock_zero hm _).trans (congr_arg A ((congr_arg (fun r => boostFock hm r Ψ) neg_zero).trans (boostFock_zero hm Ψ)))

private lemma conjByJ_maps_weylAlg {m : ℝ} (hm : 0 < m)
    {K₁ K₂ : Submodule ℝ (Lp ℂ 2 (onShellMeasure m))}
    (hK : ∀ h ∈ K₁, wedgeConjOneParticle hm h ∈ K₂) {A : FockOp m} (hA : IsWeylAlg hm K₁ A) :
    IsWeylAlg hm K₂ (conjByJ hm A) := by
  induction hA with
  | id =>
    have hid : conjByJ hm (ContinuousLinearMap.id ℂ (BosonicFockHilbert m)) =
        ContinuousLinearMap.id ℂ (BosonicFockHilbert m) :=
      ContinuousLinearMap.ext fun Ψ => wedgeConjFock_involutive hm Ψ
    rw [hid]; exact IsWeylAlg.id
  | weyl h hh => rw [conjByJ_weylOpCLM]; exact IsWeylAlg.weyl _ (K₂.neg_mem (hK h hh))
  | @add A B _ _ ihA ihB =>
    have hadd : conjByJ hm (clmAdd A B) = clmAdd (conjByJ hm A) (conjByJ hm B) :=
      ContinuousLinearMap.ext fun Ψ => (wedgeConjFock hm).map_add (A (wedgeConjFock hm Ψ)) (B (wedgeConjFock hm Ψ))
    rw [hadd]; exact IsWeylAlg.add ihA ihB
  | @smul c A _ ihA =>
    have hsm : conjByJ hm (clmSmul c A) = clmSmul (starRingEnd ℂ c) (conjByJ hm A) :=
      ContinuousLinearMap.ext fun Ψ => (wedgeConjFock hm).map_smulₛₗ c (A (wedgeConjFock hm Ψ))
    rw [hsm]; exact IsWeylAlg.smul _ ihA
  | comp _ _ ihA ihB => rw [conjByJ_comp]; exact IsWeylAlg.comp ihA ihB

lemma conjByJ_maps_weylAlgR {m : ℝ} (hm : 0 < m) {A : FockOp m} (hA : A ∈ weylAlgR hm) :
    conjByJ hm A ∈ weylAlgL hm :=
  conjByJ_maps_weylAlg hm (fun h hh => (wedgeConjOneParticle_mem_left_iff hm h).mpr hh) hA

lemma conjByJ_maps_weylAlgL {m : ℝ} (hm : 0 < m) {A : FockOp m} (hA : A ∈ weylAlgL hm) :
    conjByJ hm A ∈ weylAlgR hm :=
  conjByJ_maps_weylAlg hm (fun h hh =>
    (wedgeConjOneParticle_mem_left_iff hm (wedgeConjOneParticle hm h)).mp
      (by simpa [wedgeConjOneParticle_involutive] using hh)) hA

lemma boostAut_preserves_weylAlgR {m : ℝ} (hm : 0 < m) (t : ℝ) {A : FockOp m} (hA : A ∈ weylAlgR hm) :
    boostAut hm t A ∈ weylAlgR hm := by
  induction hA with
  | id =>
    have hid : boostAut hm t (ContinuousLinearMap.id ℂ (BosonicFockHilbert m)) =
        ContinuousLinearMap.id ℂ (BosonicFockHilbert m) :=
      ContinuousLinearMap.ext fun Ψ =>
        (boostFock_add hm t (-t) Ψ).symm.trans ((congr_arg (fun r => boostFock hm r Ψ) (add_neg_cancel t)).trans (boostFock_zero hm Ψ))
    rw [hid]; exact IsWeylAlg.id
  | weyl h hh =>
    rw [boostAut_weylOpCLM]
    exact IsWeylAlg.weyl _ (boostOneParticle_preserves_wedgeRealSubspace hm t hh)
  | @add A B _ _ ihA ihB =>
    have hadd : boostAut hm t (clmAdd A B) = clmAdd (boostAut hm t A) (boostAut hm t B) :=
      ContinuousLinearMap.ext fun Ψ => (boostFock hm t).map_add _ _
    rw [hadd]; exact IsWeylAlg.add ihA ihB
  | @smul c A _ ihA =>
    have hsm : boostAut hm t (clmSmul c A) = clmSmul c (boostAut hm t A) :=
      ContinuousLinearMap.ext fun Ψ => (boostFock hm t).map_smul c _
    rw [hsm]; exact IsWeylAlg.smul c ihA
  | comp _ _ ihA ihB => rw [boostAut_comp]; exact IsWeylAlg.comp ihA ihB

/-- **Geometric Modular Action on `ℛ(W_R)`:**
`J ℛ(W_R) J = ℛ(W_L)` and `U(Λ₁(t)) ℛ(W_R) U(Λ₁(-t)) = ℛ(W_R)` (in particular `Δ^{it} ℛ(W_R) Δ^{-it} = ℛ(W_R)`). -/
theorem wedge_modular_action_vn {m : ℝ} (hm : 0 < m) :
    (∀ A : FockOp m, A ∈ wedgeVNAlgR hm ↔ conjByJ hm A ∈ wedgeVNAlgL hm) ∧
    (∀ (t : ℝ) (A : FockOp m), A ∈ wedgeVNAlgR hm ↔ boostAut hm t A ∈ wedgeVNAlgR hm) := by
  have hcomm_J (𝒮₁ 𝒮₂ : Set (FockOp m)) (h12 : ∀ X ∈ 𝒮₁, conjByJ hm X ∈ 𝒮₂)
      (h21 : ∀ Y ∈ 𝒮₂, conjByJ hm Y ∈ 𝒮₁) (A : FockOp m) :
      A ∈ opCommutant 𝒮₁ ↔ conjByJ hm A ∈ opCommutant 𝒮₂ := by
    constructor
    · intro hA B hB
      have h1 := congr_arg (conjByJ hm) (hA (conjByJ hm B) (h21 B hB))
      simpa [conjByJ_comp, conjByJ_involutive] using h1
    · intro hA B hB
      have h1 := congr_arg (conjByJ hm) (hA (conjByJ hm B) (h12 B hB))
      simpa [conjByJ_comp, conjByJ_involutive] using h1
  have hcomm_boost (t : ℝ) (𝒮 : Set (FockOp m)) (hinv : ∀ (s : ℝ) (X : FockOp m), X ∈ 𝒮 → boostAut hm s X ∈ 𝒮)
      (A : FockOp m) : A ∈ opCommutant 𝒮 ↔ boostAut hm t A ∈ opCommutant 𝒮 := by
    constructor
    · intro hA B hB
      have h1 := congr_arg (boostAut hm t) (hA (boostAut hm (-t) B) (hinv (-t) B hB))
      simpa [boostAut_comp, boostAut_add_param, boostAut_zero_param] using h1
    · intro hA B hB
      have h1 := congr_arg (boostAut hm (-t)) (hA (boostAut hm t B) (hinv t B hB))
      simpa [boostAut_comp, boostAut_add_param, boostAut_zero_param] using h1
  refine ⟨fun A => hcomm_J (opCommutant (weylAlgR hm)) (opCommutant (weylAlgL hm))
      (fun X hX => (hcomm_J (weylAlgR hm) (weylAlgL hm) (fun _ h => conjByJ_maps_weylAlgR hm h)
        (fun _ h => conjByJ_maps_weylAlgL hm h) X).mp hX)
      (fun Y hY => (hcomm_J (weylAlgL hm) (weylAlgR hm) (fun _ h => conjByJ_maps_weylAlgL hm h)
        (fun _ h => conjByJ_maps_weylAlgR hm h) Y).mp hY) A,
    fun t A => hcomm_boost t (opCommutant (weylAlgR hm))
      (fun s X hX => (hcomm_boost s (weylAlgR hm) (fun r _ h => boostAut_preserves_weylAlgR hm r h) X).mp hX) A⟩

/-! ### Section 3: Cyclicity, Locality & Action of `J · Δ^{1/2}` on `𝒜_W(W_R)` -/

private lemma clm_comm_add_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B₁ B₂ A : E →L[ℂ] E} (h1 : B₁.comp A = A.comp B₁) (h2 : B₂.comp A = A.comp B₂) :
    (clmAdd B₁ B₂).comp A = A.comp (clmAdd B₁ B₂) := by
  rw [clmAdd_comp, clmComp_add, h1, h2]

private lemma clm_comm_smul_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℂ) {B₁ A : E →L[ℂ] E} (h1 : B₁.comp A = A.comp B₁) :
    (clmSmul c B₁).comp A = A.comp (clmSmul c B₁) :=
  ContinuousLinearMap.ext fun x => by
    have hx : B₁ (A x) = A (B₁ x) := congr_arg (fun T : E →L[ℂ] E => T x) h1
    change c • B₁ (A x) = A (c • B₁ x)
    rw [A.map_smul, hx]

private lemma clm_comm_comp_left {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B₁ B₂ A : E →L[ℂ] E} (h1 : B₁.comp A = A.comp B₁) (h2 : B₂.comp A = A.comp B₂) :
    (B₁.comp B₂).comp A = A.comp (B₁.comp B₂) :=
  ContinuousLinearMap.ext fun x => by
    have hx2 : B₂ (A x) = A (B₂ x) := congr_arg (fun T : E →L[ℂ] E => T x) h2
    have hx1 : B₁ (A (B₂ x)) = A (B₁ (B₂ x)) := congr_arg (fun T : E →L[ℂ] E => T (B₂ x)) h1
    change B₁ (B₂ (A x)) = A (B₁ (B₂ x))
    rw [hx2, hx1]

private lemma clm_comm_add_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B A₁ A₂ : E →L[ℂ] E} (h1 : B.comp A₁ = A₁.comp B) (h2 : B.comp A₂ = A₂.comp B) :
    B.comp (clmAdd A₁ A₂) = (clmAdd A₁ A₂).comp B := (clm_comm_add_left h1.symm h2.symm).symm

private lemma clm_comm_smul_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (c : ℂ) {B A₁ : E →L[ℂ] E} (h1 : B.comp A₁ = A₁.comp B) :
    B.comp (clmSmul c A₁) = (clmSmul c A₁).comp B := (clm_comm_smul_left c h1.symm).symm

private lemma clm_comm_comp_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {B A₁ A₂ : E →L[ℂ] E} (h1 : B.comp A₁ = A₁.comp B) (h2 : B.comp A₂ = A₂.comp B) :
    B.comp (A₁.comp A₂) = (A₁.comp A₂).comp B := (clm_comm_comp_left h1.symm h2.symm).symm

private def vacOrbitSubmodule {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) (𝒮 : Set (E →L[ℂ] E))
    (hid : ContinuousLinearMap.id ℂ E ∈ 𝒮)
    (hadd : ∀ {A B}, A ∈ 𝒮 → B ∈ 𝒮 → clmAdd A B ∈ 𝒮)
    (hsmul : ∀ (c : ℂ) {A}, A ∈ 𝒮 → clmSmul c A ∈ 𝒮) : Submodule ℂ E where
  carrier := { x | ∃ A ∈ 𝒮, A v = x }
  zero_mem' := ⟨clmSmul (0 : ℂ) (ContinuousLinearMap.id ℂ E), hsmul 0 hid, zero_smul ℂ v⟩
  add_mem' := fun ⟨A, hA, hAe⟩ ⟨B, hB, hBe⟩ =>
    ⟨clmAdd A B, hadd hA hB, by change A v + B v = _; rw [hAe, hBe]⟩
  smul_mem' c := fun ⟨A, hA, hAe⟩ =>
    ⟨clmSmul c A, hsmul c hA, by change c • A v = _; rw [hAe]⟩

/-- Submodules `𝒜_W(W_R) Ω` and `𝒜_W(W_L) Ω` in `BosonicFockHilbert m`. -/
def weylVacSubmoduleR {m : ℝ} (hm : 0 < m) : Submodule ℂ (BosonicFockHilbert m) :=
  vacOrbitSubmodule (bosonicFockVac m) (weylAlgR hm) IsWeylAlg.id IsWeylAlg.add IsWeylAlg.smul

def weylVacSubmoduleL {m : ℝ} (hm : 0 < m) : Submodule ℂ (BosonicFockHilbert m) :=
  vacOrbitSubmodule (bosonicFockVac m) (weylAlgL hm) IsWeylAlg.id IsWeylAlg.add IsWeylAlg.smul

lemma mem_weylVacSubmoduleR {m : ℝ} (hm : 0 < m) {Ψ : BosonicFockHilbert m} :
    Ψ ∈ weylVacSubmoduleR hm ↔ ∃ A ∈ weylAlgR hm, A (bosonicFockVac m) = Ψ := Iff.rfl

lemma mem_weylVacSubmoduleL {m : ℝ} (hm : 0 < m) {Ψ : BosonicFockHilbert m} :
    Ψ ∈ weylVacSubmoduleL hm ↔ ∃ A ∈ weylAlgL hm, A (bosonicFockVac m) = Ψ := Iff.rfl

private lemma exp_cancel_smul {E : Type*} [AddCommMonoid E] [Module ℂ E] (a : ℂ) (x : E) :
    Complex.exp a • (Complex.exp (-a) • x) = x := by
  rw [smul_smul, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_smul]

theorem weylVacSubmoduleR_dense {m : ℝ} (hm : 0 < m) :
    Dense (weylVacSubmoduleR hm : Set (BosonicFockHilbert m)) := by
  have hsub : Submodule.span ℂ { Ψ : BosonicFockHilbert m | ∃ h ∈ wedgeRealSubspace hm, cohVec m (I • h) = Ψ } ≤
      weylVacSubmoduleR hm := Submodule.span_le.mpr (by
    rintro _ ⟨h, hh, rfl⟩
    refine (mem_weylVacSubmoduleR hm).mpr ⟨clmSmul (Complex.exp ((‖h‖ ^ 2 / 2 : ℝ) : ℂ)) (weylOpCLM hm h),
      IsWeylAlg.smul _ (IsWeylAlg.weyl h hh), ?_⟩
    exact (congr_arg (Complex.exp ((‖h‖ ^ 2 / 2 : ℝ) : ℂ) • ·) (weylOp_vac hm h)).trans (exp_cancel_smul _ _))
  exact (cohVec_dense_of_real_subspace hm (wedgeRealSubspace hm)
    (oneParticle_reeh_schlieder_cyclicity hm)).mono hsub

theorem weylVacSubmoduleL_dense {m : ℝ} (hm : 0 < m) :
    Dense (weylVacSubmoduleL hm : Set (BosonicFockHilbert m)) := by
  intro Ψ
  have hcl := weylVacSubmoduleR_dense hm (wedgeConjFock hm Ψ)
  have hmem : Ψ ∈ (wedgeConjFock hm).toHomeomorph '' closure (weylVacSubmoduleR hm : Set (BosonicFockHilbert m)) :=
    ⟨wedgeConjFock hm Ψ, hcl, wedgeConjFock_involutive hm Ψ⟩
  rw [(wedgeConjFock hm).toHomeomorph.image_closure] at hmem
  have himg : (wedgeConjFock hm).toHomeomorph '' (weylVacSubmoduleR hm : Set (BosonicFockHilbert m)) ⊆
      (weylVacSubmoduleL hm : Set (BosonicFockHilbert m)) := by
    rintro _ ⟨_, hR, rfl⟩
    rcases (mem_weylVacSubmoduleR hm).mp hR with ⟨A, hA, rfl⟩
    exact (mem_weylVacSubmoduleL hm).mpr ⟨conjByJ hm A, conjByJ_maps_weylAlgR hm hA,
      congr_arg (wedgeConjFock hm) (congr_arg A (wedgeConjFock_vac hm))⟩
  exact closure_mono himg hmem

theorem weylAlgL_subset_commutant_weylAlgR {m : ℝ} (hm : 0 < m) :
    weylAlgL hm ⊆ opCommutant (weylAlgR hm) := by
  intro B hB A hA
  induction hA with
  | id => exact ContinuousLinearMap.ext fun _ => rfl
  | weyl h hh =>
    induction hB with
    | id => exact ContinuousLinearMap.ext fun _ => rfl
    | weyl v hv =>
      refine ContinuousLinearMap.ext fun Ψ => ?_
      have him : (⟪v, h⟫_ℂ).im = 0 := by
        have hsym := leftWedgeRealSubspace_le_sympCompl hm hv h hh
        rw [← inner_conj_symm v h, Complex.conj_im, hsym, neg_zero]
      exact weylOp_comm_of_im_zero hm him Ψ
    | add _ _ ih1 ih2 => exact clm_comm_add_left ih1 ih2
    | smul c _ ih1 => exact clm_comm_smul_left c ih1
    | comp _ _ ih1 ih2 => exact clm_comm_comp_left ih1 ih2
  | add _ _ ih1 ih2 => exact clm_comm_add_right ih1 ih2
  | smul c _ ih1 => exact clm_comm_smul_right c ih1
  | comp _ _ ih1 ih2 => exact clm_comm_comp_right ih1 ih2

private lemma weyl_deltaHalf_add' {m : ℝ} (hm : 0 < m) {x₁ x₂ y₁ y₂ : BosonicFockHilbert m}
    (h₁ : ∃ hx₁ : x₁ ∈ fockDeltaHalfDomain hm, wedgeConjFock hm (fockDeltaHalf hm ⟨x₁, hx₁⟩) = y₁)
    (h₂ : ∃ hx₂ : x₂ ∈ fockDeltaHalfDomain hm, wedgeConjFock hm (fockDeltaHalf hm ⟨x₂, hx₂⟩) = y₂) :
    ∃ hadd : x₁ + x₂ ∈ fockDeltaHalfDomain hm,
      wedgeConjFock hm (fockDeltaHalf hm ⟨x₁ + x₂, hadd⟩) = y₁ + y₂ :=
  h₁.elim fun hx₁ heq₁ => h₂.elim fun hx₂ heq₂ =>
    ⟨(fockDeltaHalfDomain hm).add_mem hx₁ hx₂,
      ((congr_arg (wedgeConjFock hm) ((fockDeltaHalf hm).map_add ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩)).trans
        ((wedgeConjFock hm).map_add _ _)).trans (congr_arg₂ (· + ·) heq₁ heq₂)⟩

private lemma weyl_deltaHalf_smul' {m : ℝ} (hm : 0 < m) (c : ℂ) {x y : BosonicFockHilbert m}
    (h : ∃ hx : x ∈ fockDeltaHalfDomain hm, wedgeConjFock hm (fockDeltaHalf hm ⟨x, hx⟩) = y) :
    ∃ hsm : c • x ∈ fockDeltaHalfDomain hm,
      wedgeConjFock hm (fockDeltaHalf hm ⟨c • x, hsm⟩) = starRingEnd ℂ c • y :=
  h.elim fun hx heq =>
    ⟨(fockDeltaHalfDomain hm).smul_mem c hx,
      ((congr_arg (wedgeConjFock hm) ((fockDeltaHalf hm).map_smul c ⟨x, hx⟩)).trans
        ((wedgeConjFock hm).map_smulₛₗ c _)).trans (congr_arg (starRingEnd ℂ c • ·) heq)⟩

private lemma weyl_deltaHalf_eq' {m : ℝ} (hm : 0 < m) {x x' y y' : BosonicFockHilbert m}
    (hx : x = x') (hy : y = y')
    (h : ∃ hd : x' ∈ fockDeltaHalfDomain hm, wedgeConjFock hm (fockDeltaHalf hm ⟨x', hd⟩) = y') :
    ∃ hd : x ∈ fockDeltaHalfDomain hm, wedgeConjFock hm (fockDeltaHalf hm ⟨x, hd⟩) = y := by
  subst hx; subst hy; exact h

private def weylLinearComb {m : ℝ} (hm : 0 < m) : List (ℂ × Lp ℂ 2 (onShellMeasure m)) → FockOp m
  | [] => clmZero
  | p :: ps => clmAdd (clmSmul p.1 (weylOpCLM hm p.2)) (weylLinearComb hm ps)

private lemma weylLinearComb_append {m : ℝ} (hm : 0 < m)
    (L₁ L₂ : List (ℂ × Lp ℂ 2 (onShellMeasure m))) :
    weylLinearComb hm (L₁ ++ L₂) = clmAdd (weylLinearComb hm L₁) (weylLinearComb hm L₂) := by
  induction L₁ with
  | nil => exact (clmZero_add _).symm
  | cons p ps ih => exact (congr_arg (clmAdd _) ih).trans (clmAdd_assoc _ _ _).symm

private lemma weylLinearComb_smul {m : ℝ} (hm : 0 < m) (c : ℂ)
    (L : List (ℂ × Lp ℂ 2 (onShellMeasure m))) :
    clmSmul c (weylLinearComb hm L) = weylLinearComb hm (L.map fun p => (c * p.1, p.2)) := by
  induction L with
  | nil => exact clmSmul_zero c
  | cons p ps ih => exact (clmSmul_add c _ _).trans (congr_arg₂ clmAdd (clmSmul_smul c p.1 _) ih)

private lemma smul_smul_poly {E : Type*} [AddCommMonoid E] [Module ℂ E] (a b c : ℂ) (x : E) :
    a • (b • (c • x)) = (a * b * c) • x := by
  rw [smul_smul, smul_smul, mul_assoc]

private lemma weylLinearComb_comp {m : ℝ} (hm : 0 < m)
    (L₁ L₂ : List (ℂ × Lp ℂ 2 (onShellMeasure m))) :
    (weylLinearComb hm L₁).comp (weylLinearComb hm L₂) =
      weylLinearComb hm (L₁.flatMap fun p => L₂.map fun q =>
        (p.1 * q.1 * Complex.exp (-I * ((⟪p.2, q.2⟫_ℂ).im : ℂ)), p.2 + q.2)) := by
  induction L₁ with
  | nil => exact clmZero_comp _
  | cons p ps ih =>
    refine (clmAdd_comp _ _ _).trans ((congr_arg₂ clmAdd ?_ ih).trans (weylLinearComb_append hm _ _).symm)
    clear ih; induction L₂ with
    | nil => exact clmComp_zero _
    | cons q qs ih2 =>
      refine (clmComp_add _ _ _).trans (congr_arg₂ clmAdd ?_ ih2)
      refine ContinuousLinearMap.ext fun Ψ => ?_
      change p.1 • weylOp hm p.2 (q.1 • weylOp hm q.2 Ψ) =
        (p.1 * q.1 * Complex.exp (-I * ((⟪p.2, q.2⟫_ℂ).im : ℂ))) • weylOp hm (p.2 + q.2) Ψ
      exact (congr_arg (p.1 • ·) (((weylOp hm p.2).map_smul q.1 _).trans
        (congr_arg (q.1 • ·) (weylOp_ccr hm p.2 q.2 Ψ)))).trans (smul_smul_poly _ _ _ _)

private lemma isWeylAlgR_eq_weylLinearComb {m : ℝ} (hm : 0 < m) {T : FockOp m} (hT : T ∈ weylAlgR hm) :
    ∃ L : List (ℂ × Lp ℂ 2 (onShellMeasure m)),
      (∀ p ∈ L, p.2 ∈ wedgeRealSubspace hm) ∧ T = weylLinearComb hm L := by
  induction hT with
  | id =>
    refine ⟨[(1, 0)], fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact (wedgeRealSubspace hm).zero_mem, ?_⟩
    exact ContinuousLinearMap.ext fun Ψ => by
      change Ψ = (1 : ℂ) • weylOp hm 0 Ψ + 0
      rw [weylOp_zero, one_smul, add_zero]
  | weyl h hh =>
    refine ⟨[(1, h)], fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact hh, ?_⟩
    exact ContinuousLinearMap.ext fun Ψ => by
      change weylOp hm h Ψ = (1 : ℂ) • weylOp hm h Ψ + 0
      rw [one_smul, add_zero]
  | add _ _ ih1 ih2 =>
    rcases ih1 with ⟨L₁, hL₁, rfl⟩; rcases ih2 with ⟨L₂, hL₂, rfl⟩
    exact ⟨L₁ ++ L₂, fun p hp => (List.mem_append.mp hp).elim (hL₁ p) (hL₂ p), (weylLinearComb_append hm L₁ L₂).symm⟩
  | smul c _ ih1 =>
    rcases ih1 with ⟨L, hL, rfl⟩
    exact ⟨L.map fun p => (c * p.1, p.2), fun p hp => by rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact hL q hq,
      weylLinearComb_smul hm c L⟩
  | comp _ _ ih1 ih2 =>
    rcases ih1 with ⟨L₁, hL₁, rfl⟩; rcases ih2 with ⟨L₂, hL₂, rfl⟩
    refine ⟨L₁.flatMap fun p => L₂.map fun q => (p.1 * q.1 * Complex.exp (-I * ((⟪p.2, q.2⟫_ℂ).im : ℂ)), p.2 + q.2), ?_,
      weylLinearComb_comp hm L₁ L₂⟩
    intro r hr; rcases List.mem_flatMap.mp hr with ⟨p, hp, hr'⟩; rcases List.mem_map.mp hr' with ⟨q, hq, rfl⟩
    exact (wedgeRealSubspace hm).add_mem (hL₁ p hp) (hL₂ q hq)

private lemma weylLinearComb_mem_deltaHalfDomain {m : ℝ} (hm : 0 < m)
    (L : List (ℂ × Lp ℂ 2 (onShellMeasure m))) (hL : ∀ p ∈ L, p.2 ∈ wedgeRealSubspace hm) :
    ∃ hdom : weylLinearComb hm L (bosonicFockVac m) ∈ fockDeltaHalfDomain hm,
      wedgeConjFock hm (fockDeltaHalf hm ⟨weylLinearComb hm L (bosonicFockVac m), hdom⟩) =
        clmAdj (weylLinearComb hm L) (bosonicFockVac m) := by
  induction L with
  | nil =>
    refine ⟨(fockDeltaHalfDomain hm).zero_mem, ?_⟩
    have hz : (⟨0, (fockDeltaHalfDomain hm).zero_mem⟩ : fockDeltaHalfDomain hm) = 0 := rfl
    have hadj0 : clmAdj (clmZero : FockOp m) (bosonicFockVac m) = 0 :=
      (congr_arg (fun T : FockOp m => T (bosonicFockVac m)) clmAdj_zero).trans (clmZero_apply _)
    exact ((congr_arg (wedgeConjFock hm) ((congr_arg (fockDeltaHalf hm) hz).trans (fockDeltaHalf hm).map_zero)).trans
      (wedgeConjFock hm).map_zero).trans hadj0.symm
  | cons p ps ih =>
    have h1 := weyl_deltaHalf_smul' hm p.1 (weylOp_vac_mem_deltaHalfDomain hm (hL p List.mem_cons_self))
    have h2 := ih fun q hq => hL q (List.mem_cons_of_mem p hq)
    have hadj_op : clmAdj (weylLinearComb hm (p :: ps)) =
        clmAdd (clmSmul (starRingEnd ℂ p.1) (weylOpCLM hm (-p.2))) (clmAdj (weylLinearComb hm ps)) :=
      (clmAdj_add _ _).trans (congr_arg (fun T => clmAdd T _) ((clmAdj_smul p.1 _).trans (congr_arg (clmSmul _) (weylOpCLM_adjoint hm p.2))))
    have hadj : clmAdj (weylLinearComb hm (p :: ps)) (bosonicFockVac m) =
        starRingEnd ℂ p.1 • weylOp hm (-p.2) (bosonicFockVac m) + clmAdj (weylLinearComb hm ps) (bosonicFockVac m) :=
      congr_arg (fun T : FockOp m => T (bosonicFockVac m)) hadj_op
    exact weyl_deltaHalf_eq' hm rfl hadj (weyl_deltaHalf_add' hm h1 h2)

lemma weylAlgR_mem_deltaHalfDomain {m : ℝ} (hm : 0 < m) {A : FockOp m} (hA : A ∈ weylAlgR hm) :
    ∃ hdom : A (bosonicFockVac m) ∈ fockDeltaHalfDomain hm,
      wedgeConjFock hm (fockDeltaHalf hm ⟨A (bosonicFockVac m), hdom⟩) = clmAdj A (bosonicFockVac m) :=
  (isWeylAlgR_eq_weylLinearComb hm hA).elim fun L h =>
    h.2.symm ▸ weylLinearComb_mem_deltaHalfDomain hm L h.1

end
end SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
