/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic
import Mathlib.Topology.Instances.Matrix

/-!
# Compact Lie Groups and Their Characters

Constructs compact special unitary groups `SU(n)`, complex group characters, all-`n` `SU(n)`
representations with exact character-ring identities on the full group, all-spin `SU(2)`
representations on homogeneous binary polynomials with the exact Weyl character formula and
Weyl-measure orthogonality on `[0, π]`, and the `SU(2) → SO(3)` double-cover spinor parity.
-/

namespace EverythingIsALie.CompactLie
open scoped Matrix

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-! ### 1. Compact `SU(n)` and Complex Group Characters -/

/-- The compact special unitary group `SU(n)` as a subgroup of `Matrix (Fin n) (Fin n) ℂ`. -/
abbrev CompactSU (n : ℕ) := Matrix.specialUnitaryGroup (Fin n) ℂ

private lemma isClosed_unitaryGroup_set (n : ℕ) :
    IsClosed (Matrix.unitaryGroup (Fin n) ℂ : Set (Mat n)) := by
  have hEq : (Matrix.unitaryGroup (Fin n) ℂ : Set (Mat n)) =
      (fun U : Mat n => U * star U) ⁻¹' {1} := Set.ext fun _ => Matrix.mem_unitaryGroup_iff
  exact hEq ▸ isClosed_singleton.preimage (continuous_id.mul continuous_star)

private lemma isCompact_unitaryGroup_set (n : ℕ) :
    IsCompact (Matrix.unitaryGroup (Fin n) ℂ : Set (Mat n)) :=
  (isCompact_univ_pi fun _ : Fin n => isCompact_univ_pi fun _ : Fin n =>
      isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    (isClosed_unitaryGroup_set n) fun _ hU i _ j _ => by
      simpa [Metric.mem_closedBall, dist_zero_right] using entry_norm_bound_of_unitary hU i j

/-- `U(n)` is a compact topological space. -/
instance compactSpace_unitaryGroup (n : ℕ) : CompactSpace (Matrix.unitaryGroup (Fin n) ℂ) :=
  isCompact_iff_compactSpace.mp (isCompact_unitaryGroup_set n)

/-- `SU(n)` is a closed subset of `Matrix (Fin n) (Fin n) ℂ`. -/
theorem isClosed_compactSU (n : ℕ) : IsClosed (CompactSU n : Set (Mat n)) := by
  have hEq : (CompactSU n : Set (Mat n)) =
      (Matrix.unitaryGroup (Fin n) ℂ : Set (Mat n)) ∩ (Matrix.det ⁻¹' {1}) :=
    Set.ext fun _ => Matrix.mem_specialUnitaryGroup_iff
  exact hEq ▸ (isClosed_unitaryGroup_set n).inter (isClosed_singleton.preimage continuous_id.matrix_det)

/-- `SU(n)` is a compact topological space. -/
instance compactSpace_compactSU (n : ℕ) : CompactSpace (CompactSU n) :=
  isCompact_iff_compactSpace.mp <|
    (isCompact_unitaryGroup_set n).of_isClosed_subset (isClosed_compactSU n) fun _ h => h.1

/-- The character of a complex linear group representation `ρ : G →* (V →ₗ[ℂ] V)`. -/
noncomputable def groupChar {G : Type*} [Group G] {V : Type*}
    [AddCommGroup V] [Module ℂ V] (ρ : G →* (V →ₗ[ℂ] V)) (g : G) : ℂ := LinearMap.trace ℂ V (ρ g)
/-- The character at the group identity equals the complex dimension of the representation. -/
theorem groupChar_one {G : Type*} [Group G] {V : Type*}
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] (ρ : G →* (V →ₗ[ℂ] V)) :
    groupChar ρ 1 = (Module.finrank ℂ V : ℂ) := by
  simp only [groupChar, map_one]; exact LinearMap.trace_id ℂ V
/-- Group characters are class functions: invariant under conjugation in `G`. -/
theorem groupChar_conj {G : Type*} [Group G] {V : Type*}
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] (ρ : G →* (V →ₗ[ℂ] V)) (h g : G) :
    groupChar ρ (h * g * h⁻¹) = groupChar ρ g := by
  simp only [groupChar, map_mul]
  change LinearMap.trace ℂ V ((ρ h ∘ₗ ρ g) ∘ₗ ρ h⁻¹) = LinearMap.trace ℂ V (ρ g)
  rw [LinearMap.trace_comp_comm', ← LinearMap.comp_assoc]
  change LinearMap.trace ℂ V ((ρ h⁻¹ * ρ h) * ρ g) = LinearMap.trace ℂ V (ρ g)
  rw [← map_mul, inv_mul_cancel, map_one, one_mul]

/-! ### 2. Projection Trace Reduction and Matrix Bilinear Trace Lemmas -/

private theorem trace_restrict_of_proj_comm {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (f P : V →ₗ[ℂ] V) (hP : P.comp P = P) (hcomm : P.comp f = f.comp P)
    (W : Submodule ℂ V) (hW : W = LinearMap.range P) (hfW : ∀ x ∈ W, f x ∈ W) :
    LinearMap.trace ℂ W (f.restrict hfW) = LinearMap.trace ℂ V (P.comp f) := by
  subst hW
  have hPu : ∀ u : V, P (P u) = P u := LinearMap.congr_fun hP
  have hcompl : IsCompl (LinearMap.range P) (LinearMap.ker P) :=
    ⟨Submodule.disjoint_def.mpr fun _ ⟨u, hu⟩ hv => hu ▸ (hPu u).symm.trans (hu ▸ hv),
      codisjoint_iff.mpr (eq_top_iff.mpr fun v _ => Submodule.mem_sup.mpr
        ⟨P v, ⟨v, rfl⟩, v - P v, by simp [LinearMap.mem_ker, hPu], add_sub_cancel _ _⟩)⟩
  let e := Submodule.prodEquivOfIsCompl (LinearMap.range P) (LinearMap.ker P) hcompl
  have heq : e.toLinearMap.comp (LinearMap.prodMap (f.restrict hfW)
      (0 : LinearMap.ker P →ₗ[ℂ] LinearMap.ker P)) = (P.comp f).comp e.toLinearMap := by
    apply LinearMap.ext; rintro ⟨⟨_, ⟨u, rfl⟩⟩, ⟨w, hw⟩⟩
    have hw0 : P w = 0 := hw
    have hfp : ∀ x, P (f x) = f (P x) := LinearMap.congr_fun hcomm
    simp [e, hfp, hw0, hPu]
  have hconj : e.conj (LinearMap.prodMap (f.restrict hfW)
      (0 : LinearMap.ker P →ₗ[ℂ] LinearMap.ker P)) = P.comp f :=
    LinearMap.ext fun v => by simpa [LinearEquiv.conj_apply] using LinearMap.congr_fun heq (e.symm v)
  rw [← hconj, LinearMap.trace_conj', LinearMap.trace_prodMap', map_zero, add_zero]

private def matLR {n : ℕ} (A B : Mat n) : Mat n →ₗ[ℂ] Mat n where
  toFun X := A * X * B
  map_add' _ _ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp
private def matLRTranspose {n : ℕ} (A B : Mat n) : Mat n →ₗ[ℂ] Mat n where
  toFun X := A * Xᵀ * B
  map_add' _ _ := by rw [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp [Matrix.transpose_smul]
private def matTrans (n : ℕ) : Mat n →ₗ[ℂ] Mat n where
  toFun := Matrix.transpose
  map_add' := Matrix.transpose_add
  map_smul' := Matrix.transpose_smul

private lemma trace_matEndo {n : ℕ} (f : Mat n →ₗ[ℂ] Mat n) :
    LinearMap.trace ℂ (Mat n) f = ∑ i : Fin n, ∑ j : Fin n, f (Matrix.single i j 1) i j := by
  let b := Matrix.stdBasis ℂ (Fin n) (Fin n)
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hrepr : ∀ M : Mat n, b.repr M (i, j) = M i j := fun M => by simp [b, Matrix.stdBasis]
  rw [hrepr, Matrix.stdBasis_eq_single]
private lemma mul_single_mul_apply {n : ℕ} (A B : Mat n) (a b i j : Fin n) :
    (A * Matrix.single a b (1 : ℂ) * B) i j = A i a * B b j := by
  simp [Matrix.mul_apply, Matrix.single, mul_ite, ite_and, ite_mul]
private lemma trace_matLR {n : ℕ} (A B : Mat n) :
    LinearMap.trace ℂ (Mat n) (matLR A B) = A.trace * B.trace := by
  rw [trace_matEndo]; simp_rw [matLR, LinearMap.coe_mk, AddHom.coe_mk, mul_single_mul_apply,
    ← Finset.mul_sum, ← Finset.sum_mul, Matrix.trace, Matrix.diag_apply]
private lemma trace_matLRTranspose {n : ℕ} (A : Mat n) :
    LinearMap.trace ℂ (Mat n) (matLRTranspose A Aᵀ) = (A * A).trace := by
  rw [trace_matEndo]
  have hst : ∀ i j : Fin n, (Matrix.single i j (1 : ℂ))ᵀ = Matrix.single j i 1 := fun i j => by
    ext r c; simp [Matrix.single, and_comm]
  simp_rw [matLRTranspose, LinearMap.coe_mk, AddHom.coe_mk, hst, mul_single_mul_apply]
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]

/-! ### 3. All-`n` `SU(n)` Compact Group Representations and Character Identities -/

/-- Fundamental `n`-dimensional representation of `SU(n)` on `ℂⁿ`. -/
def suFundGroupRep (n : ℕ) : CompactSU n →* ((Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) where
  toFun U := Matrix.toLin' U.1
  map_one' := Matrix.toLin'_one
  map_mul' U V := Matrix.toLin'_mul U.1 V.1
/-- Antifundamental (complex conjugate) representation of `SU(n)` on `ℂⁿ`. -/
def suAntifundGroupRep (n : ℕ) : CompactSU n →* ((Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ)) where
  toFun U := Matrix.toLin' (U.1.map star)
  map_one' := by
    have h1 : (1 : Mat n).map star = 1 := by ext i j; simp [Matrix.one_apply]
    change Matrix.toLin' ((1 : Mat n).map star) = LinearMap.id; rw [h1, Matrix.toLin'_one]
  map_mul' U V := by
    have hmul : (U.1 * V.1).map star = U.1.map star * V.1.map star := by
      ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
    change Matrix.toLin' ((U.1 * V.1).map star) =
      (Matrix.toLin' (U.1.map star)).comp (Matrix.toLin' (V.1.map star))
    rw [hmul, Matrix.toLin'_mul]
/-- The subspace `sl(n, ℂ)` of traceless `n × n` complex matrices. -/
def tracelessMat (n : ℕ) : Submodule ℂ (Mat n) :=
  LinearMap.ker (Matrix.traceLinearMap (Fin n) ℂ ℂ)
/-- Adjoint representation of `SU(n)` on `sl(n, ℂ)` by conjugation `X ↦ U X U⁻¹`. -/
def suAdjGroupRep (n : ℕ) : CompactSU n →* (tracelessMat n →ₗ[ℂ] tracelessMat n) where
  toFun U := (matLR U.1 (star U.1)).restrict fun X hX => by
    change (U.1 * X * star U.1).trace = 0
    rw [Matrix.trace_mul_cycle, U.2.1.1, Matrix.one_mul]; exact hX
  map_one' := by ext X; simp [matLR]
  map_mul' U V := by ext X; simp [matLR, Matrix.mul_assoc]

/-- The subspace of symmetric `n × n` complex matrices (`Xᵀ = X`), realizing `Sym²(ℂⁿ)`. -/
def symMat (n : ℕ) : Submodule ℂ (Mat n) := LinearMap.ker (matTrans n - LinearMap.id)
/-- The subspace of skew-symmetric `n × n` complex matrices (`Xᵀ = -X`), realizing `Λ²(ℂⁿ)`. -/
def skewMat (n : ℕ) : Submodule ℂ (Mat n) := LinearMap.ker (matTrans n + LinearMap.id)

private lemma mem_symMat_iff {n : ℕ} {X : Mat n} : X ∈ symMat n ↔ Xᵀ = X := by
  simp [symMat, matTrans, sub_eq_zero]
private lemma mem_skewMat_iff {n : ℕ} {X : Mat n} : X ∈ skewMat n ↔ Xᵀ = -X := by
  simp [skewMat, matTrans, add_eq_zero_iff_eq_neg]

/-- The symmetric-square representation `Sym²` of `SU(n)` via `X ↦ U X Uᵀ` on `symMat n`. -/
def suSym2GroupRep (n : ℕ) : CompactSU n →* (symMat n →ₗ[ℂ] symMat n) where
  toFun U := (matLR U.1 U.1ᵀ).restrict fun X hX => by
    rw [mem_symMat_iff] at hX ⊢; change (U.1 * X * U.1ᵀ)ᵀ = U.1 * X * U.1ᵀ
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hX, Matrix.mul_assoc]
  map_one' := by ext X; simp [matLR]
  map_mul' U V := by ext X; simp [matLR, Matrix.transpose_mul, Matrix.mul_assoc]
/-- The antisymmetric-square representation `Λ²` of `SU(n)` via `X ↦ U X Uᵀ` on `skewMat n`. -/
def suAntisym2GroupRep (n : ℕ) : CompactSU n →* (skewMat n →ₗ[ℂ] skewMat n) where
  toFun U := (matLR U.1 U.1ᵀ).restrict fun X hX => by
    rw [mem_skewMat_iff] at hX ⊢; change (U.1 * X * U.1ᵀ)ᵀ = -(U.1 * X * U.1ᵀ)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hX]
    simp [Matrix.mul_assoc]
  map_one' := by ext X; simp [matLR]
  map_mul' U V := by ext X; simp [matLR, Matrix.transpose_mul, Matrix.mul_assoc]

/-- Fundamental character: `χ_fund(U) = Tr(U)` for every `U ∈ SU(n)`. -/
theorem char_suFundGroupRep (n : ℕ) (U : CompactSU n) :
    groupChar (suFundGroupRep n) U = U.1.trace := by simp [groupChar, suFundGroupRep]
/-- Antifundamental character: `χ_antifund(U) = conj(Tr(U))` for every `U ∈ SU(n)`. -/
theorem char_suAntifundGroupRep (n : ℕ) (U : CompactSU n) :
    groupChar (suAntifundGroupRep n) U = star U.1.trace := by
  simp [groupChar, suAntifundGroupRep, Matrix.trace]

/-- Adjoint character: `χ_adj(U) = Tr(U) · conj(Tr(U)) - 1` for every `n ≠ 0` and `U ∈ SU(n)`. -/
theorem char_suAdjGroupRep {n : ℕ} (hn : n ≠ 0) (U : CompactSU n) :
    groupChar (suAdjGroupRep n) U = U.1.trace * star U.1.trace - 1 := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  let trProj : Mat n →ₗ[ℂ] Mat n := ((n : ℂ)⁻¹ • Matrix.traceLinearMap (Fin n) ℂ ℂ).smulRight 1
  let P : Mat n →ₗ[ℂ] Mat n := LinearMap.id - trProj
  have h1tr : (1 : Mat n).trace = (n : ℂ) := by simp [Matrix.trace]
  have htr : ∀ X, (U.1 * X * star U.1).trace = X.trace := fun X => by
    rw [Matrix.trace_mul_cycle, U.2.1.1, Matrix.one_mul]
  have hP_tr : ∀ Y : Mat n, (P Y).trace = 0 := fun Y => by
    change (Y - ((n : ℂ)⁻¹ * Y.trace) • (1 : Mat n)).trace = 0
    simp only [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, h1tr]; field_simp [hnC]; ring
  have hP_idemp : P.comp P = P := LinearMap.ext fun X => by
    change P X - ((n : ℂ)⁻¹ * (P X).trace) • (1 : Mat n) = P X; simp [hP_tr]
  have hP_comm : P.comp (matLR U.1 (star U.1)) = (matLR U.1 (star U.1)).comp P :=
    LinearMap.ext fun X => by
      change U.1 * X * star U.1 - ((n : ℂ)⁻¹ * (U.1 * X * star U.1).trace) • 1 =
        U.1 * (X - ((n : ℂ)⁻¹ * X.trace) • 1) * star U.1
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, htr,
        Matrix.mul_one, U.2.1.2]
  have hrange : tracelessMat n = LinearMap.range P :=
    Submodule.ext fun X => ⟨fun hX => ⟨X, by have hX' : X.trace = 0 := hX; simp [P, trProj, hX']⟩,
      fun ⟨Y, hY⟩ => hY ▸ hP_tr Y⟩
  unfold groupChar suAdjGroupRep; dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
  rw [trace_restrict_of_proj_comm (matLR U.1 (star U.1)) P hP_idemp hP_comm (tracelessMat n) hrange _,
    show P.comp (matLR U.1 (star U.1)) = matLR U.1 (star U.1) - trProj from
      LinearMap.ext fun X => by simp [P, trProj, matLR, htr],
    map_sub, trace_matLR, LinearMap.trace_smulRight]
  have hstar_tr : (star U.1).trace = star U.1.trace := by
    rw [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
  simp [h1tr, hnC, hstar_tr]

/-- Exact Clebsch–Gordan character identity `χ_fund(U) · χ_antifund(U) = χ_adj(U) + 1` on `SU(n)`. -/
theorem char_suFund_mul_antifund {n : ℕ} (hn : n ≠ 0) (U : CompactSU n) :
    groupChar (suFundGroupRep n) U * groupChar (suAntifundGroupRep n) U =
      groupChar (suAdjGroupRep n) U + 1 := by
  rw [char_suFundGroupRep, char_suAntifundGroupRep, char_suAdjGroupRep hn]; ring

private lemma trace_restrict_symSkew {n : ℕ} (U : CompactSU n) (s : ℂ) (hs : s * s = 1)
    (W : Submodule ℂ (Mat n)) (hW : ∀ X, X ∈ W ↔ Xᵀ = s • X)
    (hfW : ∀ X ∈ W, matLR U.1 U.1ᵀ X ∈ W) :
    LinearMap.trace ℂ W ((matLR U.1 U.1ᵀ).restrict hfW) =
      ((U.1.trace) ^ 2 + s * (U.1 * U.1).trace) / 2 := by
  let P : Mat n →ₗ[ℂ] Mat n := (2 : ℂ)⁻¹ • (LinearMap.id + s • matTrans n)
  have hP_val : ∀ X : Mat n, ∀ i j, P X i j = (2 : ℂ)⁻¹ * (X i j + s * X j i) := fun X i j => by
    simp [P, matTrans]; ring
  have hP_idemp : P.comp P = P := LinearMap.ext fun X => Matrix.ext fun i j => by
    simp only [LinearMap.comp_apply, hP_val]; linear_combination (2 : ℂ)⁻¹ * (2 : ℂ)⁻¹ * X i j * hs
  have hP_comm : P.comp (matLR U.1 U.1ᵀ) = (matLR U.1 U.1ᵀ).comp P := LinearMap.ext fun X => by
    simp [P, matTrans, matLR, Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  have hrange : W = LinearMap.range P := by
    ext X; rw [hW]; constructor
    · intro hX; refine ⟨X, Matrix.ext fun i j => ?_⟩
      have hXij : X j i = s * X i j := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hX i) j
      rw [hP_val, hXij]; linear_combination (2 : ℂ)⁻¹ * X i j * hs
    · rintro ⟨Y, rfl⟩; ext i j
      simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, hP_val]
      linear_combination -(2 : ℂ)⁻¹ * Y j i * hs
  have hcomp : P.comp (matLR U.1 U.1ᵀ) =
      (2 : ℂ)⁻¹ • (matLR U.1 U.1ᵀ + s • matLRTranspose U.1 U.1ᵀ) := LinearMap.ext fun X => by
    simp [P, matTrans, matLR, matLRTranspose, Matrix.transpose_mul, Matrix.mul_assoc]
  rw [trace_restrict_of_proj_comm (matLR U.1 U.1ᵀ) P hP_idemp hP_comm W hrange hfW,
    hcomp, map_smul, map_add, map_smul, trace_matLR, trace_matLRTranspose,
    Matrix.trace_transpose, smul_eq_mul, smul_eq_mul]; ring

/-- Exact `Sym²` character: `χ_Sym²(U) = ((Tr U)² + Tr(U²)) / 2` for every `U ∈ SU(n)`. -/
theorem char_suSym2GroupRep (n : ℕ) (U : CompactSU n) :
    groupChar (suSym2GroupRep n) U = ((U.1.trace) ^ 2 + (U.1 * U.1).trace) / 2 := by
  unfold groupChar suSym2GroupRep; dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
  simpa using trace_restrict_symSkew U 1 (by norm_num) (symMat n)
    (fun X => by simpa using mem_symMat_iff (X := X)) _
/-- Exact `Λ²` character: `χ_Λ²(U) = ((Tr U)² - Tr(U²)) / 2` for every `U ∈ SU(n)`. -/
theorem char_suAntisym2GroupRep (n : ℕ) (U : CompactSU n) :
    groupChar (suAntisym2GroupRep n) U = ((U.1.trace) ^ 2 - (U.1 * U.1).trace) / 2 := by
  unfold groupChar suAntisym2GroupRep; dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
  simpa [sub_eq_add_neg] using trace_restrict_symSkew U (-1) (by norm_num) (skewMat n)
    (fun X => by simpa using mem_skewMat_iff (X := X)) _
/-- Tensor square decomposition on characters: `χ_fund(U)² = χ_Sym²(U) + χ_Λ²(U)`. -/
theorem char_suFund_sq_eq_sym2_add_antisym2 (n : ℕ) (U : CompactSU n) :
    (groupChar (suFundGroupRep n) U) ^ 2 =
      groupChar (suSym2GroupRep n) U + groupChar (suAntisym2GroupRep n) U := by
  rw [char_suFundGroupRep, char_suSym2GroupRep, char_suAntisym2GroupRep]; ring

/-! ### 4. All-Spin `SU(2)` Representations, Weyl Character Formula, and Orthogonality -/

/-- Maximal torus element `diag(e^{iθ}, e^{-iθ}) ∈ SU(2)`. -/
noncomputable def su2Torus (θ : ℝ) : CompactSU 2 :=
  ⟨Matrix.diagonal ![Complex.exp ((θ : ℂ) * Complex.I), Complex.exp (-((θ : ℂ) * Complex.I))], by
    refine ⟨?_, by simp [Matrix.det_diagonal, ← Complex.exp_add]⟩
    change _ ∈ Matrix.unitaryGroup (Fin 2) ℂ; rw [Matrix.mem_unitaryGroup_iff]
    have hstar : star (Matrix.diagonal
        ![Complex.exp ((θ : ℂ) * Complex.I), Complex.exp (-((θ : ℂ) * Complex.I))]) =
        Matrix.diagonal
          ![Complex.exp (-((θ : ℂ) * Complex.I)), Complex.exp ((θ : ℂ) * Complex.I)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [← Complex.exp_conj, Complex.conj_I]
    rw [hstar, Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [← Complex.exp_add]⟩

theorem su2Torus_zero : su2Torus 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [su2Torus]
theorem su2Torus_add (θ φ : ℝ) : su2Torus (θ + φ) = su2Torus θ * su2Torus φ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [su2Torus, ← Complex.exp_add] <;> ring_nf

/-- The `(n + 1)`-dimensional space of homogeneous degree-`n` binary polynomials (spin `j = n / 2`). -/
abbrev SU2SpinSpace (n : ℕ) := MvPolynomial.homogeneousSubmodule (Fin 2) ℂ n

private noncomputable def spinExp (n : ℕ) (k : Fin (n + 1)) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 (n - k.1) + Finsupp.single 1 k.1
private lemma fin2_degree_eq (d : Fin 2 →₀ ℕ) : d.degree = d 0 + d 1 := by
  rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
    simpa [Finsupp.notMem_support_iff] using hi, Fin.sum_univ_two]
private lemma spinExp_degree (n : ℕ) (k : Fin (n + 1)) : (spinExp n k).degree = n := by
  rw [fin2_degree_eq]; simp [spinExp]; omega
private lemma spinExp_injective (n : ℕ) : Function.Injective (spinExp n) := fun _ _ hab => by
  have h1 := congrFun (congrArg DFunLike.coe hab) 1; simp [spinExp] at h1; exact Fin.ext h1

private noncomputable def su2SpinCoordEquiv (n : ℕ) :
    SU2SpinSpace n ≃ₗ[ℂ] (Fin (n + 1) → ℂ) where
  toFun p k := MvPolynomial.coeff (spinExp n k) p.1
  map_add' _ _ := funext fun _ => by simp
  map_smul' _ _ := funext fun _ => by simp
  invFun v := ⟨∑ k : Fin (n + 1), v k • MvPolynomial.monomial (spinExp n k) (1 : ℂ),
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ <|
      MvPolynomial.isHomogeneous_monomial (1 : ℂ) (spinExp_degree n k)⟩
  left_inv p := Subtype.ext <| MvPolynomial.ext _ _ fun d => by
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul,
      MvPolynomial.coeff_monomial]
    by_cases hd : d.degree = n
    · have hsum : d 0 + d 1 = n := (fin2_degree_eq d).symm.trans hd
      let k₀ : Fin (n + 1) := ⟨d 1, by omega⟩
      have hk₀ : spinExp n k₀ = d := by
        ext i; fin_cases i
        · simp [k₀, spinExp]; omega
        · simp [k₀, spinExp]
      rw [Finset.sum_eq_single k₀ (fun k _ hk => by
          simp [show spinExp n k ≠ d from fun h => hk (spinExp_injective n (h.trans hk₀.symm))])
        (fun h => (h (Finset.mem_univ _)).elim)]; simp [hk₀]
    · rw [p.2.coeff_eq_zero hd]
      exact Finset.sum_eq_zero fun k _ => by simp [show spinExp n k ≠ d from fun h => hd (h ▸ spinExp_degree n k)]
  right_inv v := funext fun j => by
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single j (fun k _ hk => by
        simp [show spinExp n k ≠ spinExp n j from fun h => hk (spinExp_injective n h)])
      (fun h => (h (Finset.mem_univ _)).elim)]; simp

/-- Standard monomial basis `{X₀^{n-k} X₁^k}` of `SU2SpinSpace n`. -/
noncomputable def su2SpinBasis (n : ℕ) : Module.Basis (Fin (n + 1)) ℂ (SU2SpinSpace n) :=
  (Pi.basisFun ℂ (Fin (n + 1))).map (su2SpinCoordEquiv n).symm
instance su2SpinSpace_finite (n : ℕ) : Module.Finite ℂ (SU2SpinSpace n) :=
  Module.Finite.of_basis (su2SpinBasis n)
theorem finrank_su2SpinSpace (n : ℕ) : Module.finrank ℂ (SU2SpinSpace n) = n + 1 := by
  simpa using Module.finrank_eq_card_basis (su2SpinBasis n)

private lemma su2SpinBasis_val (n : ℕ) (k : Fin (n + 1)) :
    (su2SpinBasis n k).1 = MvPolynomial.X 0 ^ (n - k.1) * MvPolynomial.X 1 ^ k.1 := by
  simp only [su2SpinBasis, Module.Basis.map_apply, Pi.basisFun_apply]
  change (∑ j : Fin (n + 1),
    (Pi.single (M := fun _ => ℂ) k (1 : ℂ) j) • MvPolynomial.monomial (spinExp n j) (1 : ℂ)) = _
  rw [Finset.sum_eq_single k (fun _ _ hj => by simp [Pi.single_eq_of_ne hj])
      (fun h => (h (Finset.mem_univ _)).elim),
    Pi.single_eq_same, one_smul, MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
    MvPolynomial.monomial_mul]; simp [spinExp]

private noncomputable def su2PolyAct (U : Mat 2) :
    MvPolynomial (Fin 2) ℂ →ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.aeval fun i : Fin 2 => ∑ j : Fin 2, MvPolynomial.C (U j i) * MvPolynomial.X j
private lemma su2PolyAct_one : su2PolyAct (1 : Mat 2) = AlgHom.id ℂ _ := by
  apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [su2PolyAct, Fin.sum_univ_two]
private lemma su2PolyAct_mul (U V : Mat 2) : su2PolyAct (U * V) = (su2PolyAct U).comp (su2PolyAct V) := by
  apply MvPolynomial.algHom_ext; intro i
  simp only [AlgHom.comp_apply, su2PolyAct, MvPolynomial.aeval_X, Fin.sum_univ_two, map_add,
    map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, Matrix.mul_apply]; ring
private lemma su2PolyAct_isHomogeneous (U : Mat 2) {n : ℕ} {p : MvPolynomial (Fin 2) ℂ}
    (hp : p.IsHomogeneous n) : (su2PolyAct U p).IsHomogeneous n := by
  have hg : ∀ i : Fin 2,
      (∑ j : Fin 2, MvPolynomial.C (U j i) * MvPolynomial.X j).IsHomogeneous 1 := fun i =>
    MvPolynomial.IsHomogeneous.sum _ _ 1 fun j _ => MvPolynomial.isHomogeneous_C_mul_X (U j i) j
  simpa [su2PolyAct] using hp.aeval _ hg

/-- The genuine `(n + 1)`-dimensional compact `SU(2)` representation of spin `j = n / 2`. -/
noncomputable def su2SpinGroupRep (n : ℕ) :
    CompactSU 2 →* (SU2SpinSpace n →ₗ[ℂ] SU2SpinSpace n) where
  toFun U := (su2PolyAct U.1).toLinearMap.restrict fun _ hp => su2PolyAct_isHomogeneous U.1 hp
  map_one' := LinearMap.ext fun p => Subtype.ext (AlgHom.congr_fun su2PolyAct_one p.1)
  map_mul' U V := LinearMap.ext fun p => Subtype.ext (AlgHom.congr_fun (su2PolyAct_mul U.1 V.1) p.1)

/-- Diagonal action of the maximal torus `su2Torus θ` on the weight basis `su2SpinBasis n`. -/
theorem su2SpinGroupRep_torus_diag (n : ℕ) (θ : ℝ) (k : Fin (n + 1)) :
    su2SpinGroupRep n (su2Torus θ) (su2SpinBasis n k) =
      Complex.exp (((n : ℤ) - 2 * (k : ℤ)) * (θ : ℂ) * Complex.I) • su2SpinBasis n k := by
  apply Subtype.ext
  change su2PolyAct (su2Torus θ).1 (su2SpinBasis n k).1 =
    Complex.exp (((n : ℤ) - 2 * (k : ℤ)) * (θ : ℂ) * Complex.I) • (su2SpinBasis n k).1
  rw [su2SpinBasis_val, map_mul, map_pow, map_pow,
    show su2PolyAct (su2Torus θ).1 (MvPolynomial.X 0) =
      MvPolynomial.C (Complex.exp ((θ : ℂ) * Complex.I)) * MvPolynomial.X 0 by
      simp [su2PolyAct, su2Torus, Fin.sum_univ_two],
    show su2PolyAct (su2Torus θ).1 (MvPolynomial.X 1) =
      MvPolynomial.C (Complex.exp (-((θ : ℂ) * Complex.I))) * MvPolynomial.X 1 by
      simp [su2PolyAct, su2Torus, Fin.sum_univ_two],
    mul_pow, mul_pow, ← map_pow, ← map_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    MvPolynomial.smul_eq_C_mul,
    show Complex.exp (((n : ℤ) - 2 * (k : ℤ)) * (θ : ℂ) * Complex.I) =
      Complex.exp (↑(n - k.1) * ((θ : ℂ) * Complex.I)) *
        Complex.exp (↑k.1 * -((θ : ℂ) * Complex.I)) by
      rw [← Complex.exp_add]; congr 1; rw [Nat.cast_sub (Nat.lt_succ_iff.mp k.2)]; push_cast; ring,
    map_mul]; ring

/-- Weight-sum formula for the spin-`n/2` `SU(2)` character on the maximal torus. -/
theorem su2SpinGroupRep_char_torus (n : ℕ) (θ : ℝ) :
    groupChar (su2SpinGroupRep n) (su2Torus θ) =
      ∑ k : Fin (n + 1), Complex.exp (((n : ℤ) - 2 * (k : ℤ)) * (θ : ℂ) * Complex.I) := by
  rw [groupChar, LinearMap.trace_eq_matrix_trace ℂ (su2SpinBasis n), Matrix.trace]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, su2SpinGroupRep_torus_diag, map_smul,
    Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- Character dimension at the identity: `χ_n(1) = n + 1`. -/
theorem su2SpinGroupRep_char_one (n : ℕ) : groupChar (su2SpinGroupRep n) 1 = (n + 1 : ℂ) := by
  rw [groupChar_one, finrank_su2SpinSpace]; push_cast; rfl

/-- **Exact Weyl Character Formula for Compact `SU(2)`:** for every `n : ℕ` and every `θ : ℝ`,
`sin(θ) · χ_n(diag(e^{iθ}, e^{-iθ})) = sin((n + 1) θ)`. -/
theorem su2_compact_weyl_character_formula (n : ℕ) (θ : ℝ) :
    (Real.sin θ : ℂ) * groupChar (su2SpinGroupRep n) (su2Torus θ) =
      (Real.sin (((n + 1 : ℕ) : ℝ) * θ) : ℂ) := by
  rw [su2SpinGroupRep_char_torus]
  apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) Complex.I_ne_zero)
  have hsin_eq : ∀ t : ℝ, (2 : ℂ) * Complex.I * (Real.sin t : ℂ) =
      Complex.exp ((t : ℂ) * Complex.I) - Complex.exp (-((t : ℂ) * Complex.I)) := fun t => by
    rw [Complex.ofReal_sin, Complex.sin]; field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  rw [← mul_assoc, hsin_eq θ, hsin_eq (((n + 1 : ℕ) : ℝ) * θ)]
  let f : ℕ → ℂ := fun k => Complex.exp (((n + 1 : ℤ) - 2 * (k : ℤ)) * (θ : ℂ) * Complex.I)
  rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun k : ℕ =>
      (Complex.exp ((θ : ℂ) * Complex.I) - Complex.exp (-((θ : ℂ) * Complex.I))) *
        Complex.exp (((n : ℤ) - 2 * (k : ℤ)) * (θ : ℂ) * Complex.I)),
    Finset.sum_congr rfl fun k _ => show _ = f k - f (k + 1) by
      rw [sub_mul, ← Complex.exp_add, ← Complex.exp_add]; simp only [f]
      congr 1 <;> congr 1 <;> push_cast <;> ring,
    Finset.sum_range_sub']; simp only [f]; congr 1 <;> congr 1 <;> push_cast <;> ring

/-- Real-valued restriction of the spin-`n/2` `SU(2)` character to the maximal torus. -/
noncomputable def su2SpinCharReal (n : ℕ) (θ : ℝ) : ℝ :=
  (groupChar (su2SpinGroupRep n) (su2Torus θ)).re
/-- The `SU(2)` character on the maximal torus is purely real. -/
theorem su2SpinCharReal_coe (n : ℕ) (θ : ℝ) :
    (su2SpinCharReal n θ : ℂ) = groupChar (su2SpinGroupRep n) (su2Torus θ) := by
  refine Complex.ext rfl ?_; simp only [Complex.ofReal_im]; symm
  rw [su2SpinGroupRep_char_torus, Complex.im_sum]
  have hterm : ∀ k : Fin (n + 1), (Complex.exp (((n : ℤ) - 2 * (k : ℤ)) * (θ : ℂ) * Complex.I)).im =
      Real.sin (((n : ℤ) - 2 * (k : ℤ)) * θ) := fun k => by
    rw [show (((n : ℤ) - 2 * (k : ℤ)) * (θ : ℂ) * Complex.I) =
      ((((n : ℤ) - 2 * (k : ℤ)) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im]
  simp_rw [hterm]
  have hrev : ∑ k : Fin (n + 1), Real.sin (((n : ℤ) - 2 * (k : ℤ)) * θ) =
      -(∑ k : Fin (n + 1), Real.sin (((n : ℤ) - 2 * (k : ℤ)) * θ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_equiv Fin.revPerm _ _ fun k => ?_
    have hle : k.1 ≤ n := Nat.lt_succ_iff.mp k.2
    have hcast : (((Fin.revPerm k : Fin (n + 1)) : ℕ) : ℤ) = (n : ℤ) - (k : ℤ) := by
      simp only [Fin.revPerm_apply, Fin.val_rev]; omega
    rw [show (((n : ℤ) - 2 * ((Fin.revPerm k : Fin (n + 1)) : ℤ)) * θ) =
        -(((n : ℤ) - 2 * (k : ℤ)) * θ) by rw [hcast]; push_cast; ring, Real.sin_neg, neg_neg]
  linarith
/-- Real Weyl character formula: `sin(θ) · χ_n(θ) = sin((n + 1) θ)` for all `θ : ℝ`. -/
theorem su2_weyl_character_formula_real (n : ℕ) (θ : ℝ) :
    Real.sin θ * su2SpinCharReal n θ = Real.sin (((n + 1 : ℕ) : ℝ) * θ) := by
  have h := congrArg Complex.re (su2_compact_weyl_character_formula n θ)
  rwa [← su2SpinCharReal_coe, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re] at h
private lemma integral_cos_int_mul_zero_pi (k : ℤ) :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos ((k : ℝ) * θ) = if k = 0 then Real.pi else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · rw [if_neg hk, intervalIntegral.integral_comp_mul_left (f := Real.cos) (Int.cast_ne_zero.mpr hk),
      integral_cos, mul_zero, Real.sin_zero, sub_zero, Real.sin_int_mul_pi, smul_zero]

/-- **Exact Weyl-Measure Character Orthogonality for Compact `SU(2)`:**
`(2 / π) ∫_0^π χ_m(θ) χ_n(θ) sin²(θ) dθ = δ_{m, n}` for all `m, n : ℕ`. -/
theorem su2_weyl_character_orthogonality (m n : ℕ) :
    (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
        su2SpinCharReal m θ * su2SpinCharReal n θ * (Real.sin θ) ^ 2 =
      if m = n then 1 else 0 := by
  have hinteg : ∀ θ : ℝ, su2SpinCharReal m θ * su2SpinCharReal n θ * (Real.sin θ) ^ 2 =
      (Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ) -
        Real.cos ((((m + n + 2 : ℤ) : ℤ) : ℝ) * θ)) / 2 := fun θ => by
    rw [show su2SpinCharReal m θ * su2SpinCharReal n θ * (Real.sin θ) ^ 2 =
        (Real.sin θ * su2SpinCharReal m θ) * (Real.sin θ * su2SpinCharReal n θ) by ring,
      su2_weyl_character_formula_real, su2_weyl_character_formula_real,
      show ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * θ) =
        (((m + 1 : ℕ) : ℝ) * θ) - (((n + 1 : ℕ) : ℝ) * θ) by push_cast; ring,
      show ((((m + n + 2 : ℤ) : ℤ) : ℝ) * θ) =
        (((m + 1 : ℕ) : ℝ) * θ) + (((n + 1 : ℕ) : ℝ) * θ) by push_cast; ring,
      Real.cos_sub, Real.cos_add]; ring
  have hint : ∀ c : ℝ, IntervalIntegrable (fun θ : ℝ => Real.cos (c * θ))
      MeasureTheory.volume 0 Real.pi := fun c =>
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 Real.pi
  simp_rw [hinteg]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (hint _) (hint _),
    integral_cos_int_mul_zero_pi ((m : ℤ) - (n : ℤ)), integral_cos_int_mul_zero_pi ((m : ℤ) + (n : ℤ) + 2),
    if_neg (by omega : ((m : ℤ) + (n : ℤ) + 2) ≠ 0), sub_zero]
  by_cases hmn : m = n
  · subst hmn; simp [Real.pi_ne_zero]
  · rw [if_neg (by omega : ((m : ℤ) - (n : ℤ)) ≠ 0)]; simp [hmn]

/-! ### 5. The `SU(2) → SO(3)` Double Cover and Spinor vs. Tensor Parity -/

/-- The central involution `-1 ∈ SU(2)`. -/
def su2NegOne : CompactSU 2 :=
  ⟨(-1 : Mat 2), ⟨by change (-1 : Mat 2) ∈ Matrix.unitaryGroup (Fin 2) ℂ; rw [Matrix.mem_unitaryGroup_iff]; simp,
    by simp [Matrix.det_neg]⟩⟩

theorem su2Torus_pi : su2Torus Real.pi = su2NegOne := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [su2Torus, su2NegOne, Complex.exp_pi_mul_I, Complex.exp_neg]
theorem su2NegOne_sq : su2NegOne * su2NegOne = 1 := by ext i j; simp [su2NegOne]
theorem su2NegOne_center (U : CompactSU 2) : su2NegOne * U = U * su2NegOne := by
  ext i j; simp [su2NegOne]

/-- Central element `-1 ∈ SU(2)` acts on spin `j = n / 2` as `(-1)^n · id`. -/
theorem su2SpinGroupRep_negOne (n : ℕ) :
    su2SpinGroupRep n su2NegOne = ((-1 : ℂ) ^ n) • LinearMap.id := by
  apply (su2SpinBasis n).ext; intro k
  rw [← su2Torus_pi, su2SpinGroupRep_torus_diag, LinearMap.smul_apply, LinearMap.id_apply]
  congr 1
  rw [show (((n : ℤ) - 2 * (k : ℤ)) * (Real.pi : ℂ) * Complex.I) =
      ((((n : ℤ) - 2 * (k : ℤ) : ℤ) : ℂ)) * ((Real.pi : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_int_mul, Complex.exp_pi_mul_I, zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0),
    show ((-1 : ℂ) ^ (2 * (k : ℤ))) = 1 by rw [zpow_mul]; norm_num, div_one, zpow_natCast]

/-- Integer-spin representations (`n = 2k`) send `-1 ↦ +1` and descend to `SO(3)`. -/
theorem su2SpinGroupRep_negOne_even (k : ℕ) : su2SpinGroupRep (2 * k) su2NegOne = LinearMap.id := by
  rw [su2SpinGroupRep_negOne, pow_mul]; norm_num
/-- Half-integer-spin representations (`n = 2k + 1`) send `-1 ↦ -1` (spinor double cover). -/
theorem su2SpinGroupRep_negOne_odd (k : ℕ) :
    su2SpinGroupRep (2 * k + 1) su2NegOne = -LinearMap.id := by
  rw [su2SpinGroupRep_negOne, pow_succ, pow_mul]; norm_num
  exact neg_one_smul ℂ (LinearMap.id : SU2SpinSpace (2 * k + 1) →ₗ[ℂ] SU2SpinSpace (2 * k + 1))
/-- Half-integer-spin representations act non-trivially at `-1 ∈ SU(2)`. -/
theorem su2SpinGroupRep_negOne_odd_ne_id (k : ℕ) :
    su2SpinGroupRep (2 * k + 1) su2NegOne ≠ LinearMap.id := by
  intro h; rw [su2SpinGroupRep_negOne_odd] at h
  have h0 := LinearMap.congr_fun h (su2SpinBasis (2 * k + 1) 0)
  simp only [LinearMap.neg_apply, LinearMap.id_apply] at h0
  exact (su2SpinBasis (2 * k + 1)).ne_zero 0 <|
    (smul_eq_zero_iff_right (show (2 : ℂ) ≠ 0 by norm_num)).mp <| by
      rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h0.symm

/-! ### 6. Master Summary Theorem -/

/-- Master summary of compact `SU(n)` group characters, all-`n` character-ring identities,
all-spin `SU(2)` Weyl character formula and Weyl-measure orthogonality, and `SU(2) → SO(3)`
spinor parity. -/
theorem compact_group_characters_master :
    (∀ n : ℕ, CompactSpace (CompactSU n)) ∧
    (∀ (n : ℕ), n ≠ 0 → ∀ U : CompactSU n,
      groupChar (suFundGroupRep n) U * groupChar (suAntifundGroupRep n) U =
        groupChar (suAdjGroupRep n) U + 1) ∧
    (∀ (n : ℕ) (U : CompactSU n), (groupChar (suFundGroupRep n) U) ^ 2 =
      groupChar (suSym2GroupRep n) U + groupChar (suAntisym2GroupRep n) U) ∧
    (∀ (n : ℕ) (θ : ℝ), (Real.sin θ : ℂ) * groupChar (su2SpinGroupRep n) (su2Torus θ) =
      (Real.sin (((n + 1 : ℕ) : ℝ) * θ) : ℂ)) ∧
    (∀ m n : ℕ, (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi,
        su2SpinCharReal m θ * su2SpinCharReal n θ * (Real.sin θ) ^ 2 =
      if m = n then 1 else 0) ∧
    (∀ k : ℕ, su2SpinGroupRep (2 * k) su2NegOne = LinearMap.id ∧
      su2SpinGroupRep (2 * k + 1) su2NegOne = -LinearMap.id ∧
      su2SpinGroupRep (2 * k + 1) su2NegOne ≠ LinearMap.id) :=
  ⟨fun _ => inferInstance, fun _ hn U => char_suFund_mul_antifund hn U,
    char_suFund_sq_eq_sym2_add_antisym2, su2_compact_weyl_character_formula,
    su2_weyl_character_orthogonality, fun k =>
      ⟨su2SpinGroupRep_negOne_even k, su2SpinGroupRep_negOne_odd k,
        su2SpinGroupRep_negOne_odd_ne_id k⟩⟩

end EverythingIsALie.CompactLie