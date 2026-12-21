/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Symmetries.PoincarePauliLubanski
import Mathlib.Algebra.Lie.Character
import Mathlib.Algebra.Lie.Prod

/-!
# Algebraic Last Step of Coleman–Mandula: Lorentz-Invariant Internal Symmetries and the Dilatation Loophole

This file formalizes the **algebraic last step** of the Coleman–Mandula no-go theorem, assuming as
explicit hypotheses the S-matrix input (analyticity, finitely many particle types below any mass,
and nontrivial scattering) that forces the internal symmetry subalgebra `G_int` to commute with the
Lorentz algebra `so(1, 3)` and normalize the translation ideal `ℝ^{1,3}`.

1. **Irreducibility & Real Schur's Lemma for `so(1, 3)` on `ℝ^{1,3}`:** `lorentz_vec_isIrreducible`
   and `lorentz_intertwiner_eq_smul_id`.
2. **Simplicity & Perfectness of `so(1, 3)`:** `lorentzAlg_derivedSeries_one_eq_top`,
   `lorentzAlg_center_eq_bot`, and `lorentzAlg_isSimple : LieAlgebra.IsSimple ℝ LorentzAlg`.
3. **Direct-Sum Theorems for Lorentz-Invariant Internal Subalgebras:** For any real Lie algebra `G`
   containing the Poincaré algebra of 4D spacetime (10 generators) via an injective homomorphism
   `ι_P` and a subalgebra `G_int` commuting with `LorentzAlg` and normalizing `translationIdeal`:
   `internal_acts_as_dilatation` (unique Lie character `dilChar : G_int →ₗ⁅ℝ⁆ ℝ`),
   `lorentz_invariant_derived_commutes` / `direct_sum_of_lorentz_invariant_semisimple` (`[G_int, G_int]`
   and any semisimple `G_int` commute with all of `PoincareAlg`), and
   `direct_sum_of_lorentz_invariant_massive` (infinitesimal invariance of a non-null
   `minkNormSq p ≠ 0` forces `dilChar = 0` on all of `G_int`, yielding
   `(PoincareAlg × G_int) ≃ₗ⁅ℝ⁆ ↥(ι_P.range ⊔ G_int)` when `ι_P.range ⊓ G_int = ⊥`).
4. **Sharp Conformal/Dilatation Loophole (`WeylDilatationAlg`):** The 11-generator Weyl algebra
   extending `PoincareAlg` by `D = diag(1, 1, 1, 1, 0)` satisfies `[D, M_{μν}] = 0`, `[D, P_μ] = P_μ`
   (`dilChar D = 1 ≠ 0`), is centerless and non-isomorphic to `PoincareAlg × ℝ`, breaks mass-squared
   invariance at every non-null momentum, and preserves the massless light cone `minkNormSq p = 0`.
-/

namespace EverythingIsALie.Spacetime.Symmetries
open EverythingIsALie.Spacetime.Wigner
open Matrix
open scoped Matrix BigOperators
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

/-! ### Section 1: Irreducibility of `ℝ^{1,3}` under `so(1, 3)` and Real Schur's Lemma -/

def lorentzR1 : LorentzAlg := lorentzGen 2 3
def lorentzR2 : LorentzAlg := lorentzGen 3 1
def lorentzR3 : LorentzAlg := lorentzGen 1 2
def lorentzK1 : LorentzAlg := lorentzGen 1 0
def lorentzK2 : LorentzAlg := lorentzGen 2 0
def lorentzK3 : LorentzAlg := lorentzGen 3 0
private def eVec (μ : Fin 4) : Fin 4 → ℝ := Pi.single μ 1
/-- Defining `so(1, 3)` Lie module structure on 4D Minkowski vectors `Fin 4 → ℝ`. -/
instance lorentzVecLieRingModule : LieRingModule LorentzAlg (Fin 4 → ℝ) :=
  { bracket := fun X v => X.1 *ᵥ v, add_lie := fun X Y v => Matrix.add_mulVec X.1 Y.1 v,
    lie_add := fun X v w => Matrix.mulVec_add X.1 v w,
    leibniz_lie := fun X Y v => by change X.1 *ᵥ (Y.1 *ᵥ v) = (X.1 * Y.1 - Y.1 * X.1) *ᵥ v + Y.1 *ᵥ (X.1 *ᵥ v); rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, sub_add_cancel] }
instance lorentzVecLieModule : LieModule ℝ LorentzAlg (Fin 4 → ℝ) :=
  { smul_lie := fun c X v => Matrix.smul_mulVec c X.1 v, lie_smul := fun c X v => Matrix.mulVec_smul X.1 c v }
private lemma lorentzGen_mulVec (μ ν : Fin 4) (v : Fin 4 → ℝ) (α : Fin 4) :
    ((lorentzGen μ ν).1 *ᵥ v) α = (if α = μ then etaDiag ν * v ν else 0) - (if α = ν then etaDiag μ * v μ else 0) := by
  simp only [lorentzGen, lorentzGenMat, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, eta, Matrix.diagonal_apply]; split_ifs <;> simp
private lemma lorentz_R_K_mulVec (v : Fin 4 → ℝ) :
    (lorentzR1.1 *ᵥ v = ![0, 0, -v 3, v 2]) ∧ (lorentzR2.1 *ᵥ v = ![0, v 3, 0, -v 1]) ∧
    (lorentzR3.1 *ᵥ v = ![0, -v 2, v 1, 0]) ∧ (lorentzK1.1 *ᵥ v = ![v 1, v 0, 0, 0]) ∧
    (lorentzK2.1 *ᵥ v = ![v 2, 0, v 0, 0]) ∧ (lorentzK3.1 *ᵥ v = ![v 3, 0, 0, v 0]) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (ext α; dsimp only [lorentzR1, lorentzR2, lorentzR3, lorentzK1, lorentzK2, lorentzK3]; rw [lorentzGen_mulVec]; fin_cases α <;> simp [etaDiag])
private lemma vec4_decomp (v : Fin 4 → ℝ) : v = v 0 • eVec 0 + v 1 • eVec 1 + v 2 • eVec 2 + v 3 • eVec 3 := by ext α; fin_cases α <;> simp [eVec]
private lemma lorentzK_eVec0 : lorentzK1.1 *ᵥ eVec 0 = eVec 1 ∧ lorentzK2.1 *ᵥ eVec 0 = eVec 2 ∧ lorentzK3.1 *ᵥ eVec 0 = eVec 3 :=
  ⟨by rw [(lorentz_R_K_mulVec _).2.2.2.1]; ext α; fin_cases α <;> simp [eVec],
   by rw [(lorentz_R_K_mulVec _).2.2.2.2.1]; ext α; fin_cases α <;> simp [eVec],
   by rw [(lorentz_R_K_mulVec _).2.2.2.2.2]; ext α; fin_cases α <;> simp [eVec]⟩

/-- **Irreducibility of `ℝ^{1,3}` under `so(1, 3)`:** Only `⊥` and `⊤` are `LorentzAlg`-invariant. -/
theorem lorentz_vec_isIrreducible : LieModule.IsIrreducible ℝ LorentzAlg (Fin 4 → ℝ) := by
  refine LieModule.IsIrreducible.mk fun N hN => ?_; rw [eq_top_iff]; intro w _
  obtain ⟨v, hvN, hv0⟩ : ∃ v ∈ N, v ≠ 0 := by by_contra! h; exact hN (eq_bot_iff.mpr h)
  have he0_of_u0 : ∀ u ∈ N, u 0 ≠ 0 → eVec 0 ∈ N := fun u hu hu0 => by
    have hR3 : ⁅lorentzR3, ⁅lorentzK1, u⁆⁆ = u 0 • eVec 2 := by
      change lorentzR3.1 *ᵥ (lorentzK1.1 *ᵥ u) = _; rw [(lorentz_R_K_mulVec u).2.2.2.1, (lorentz_R_K_mulVec _).2.2.1]; ext α; fin_cases α <;> simp [eVec]
    have he2 : eVec 2 ∈ N := by have h := N.smul_mem (u 0)⁻¹ (hR3 ▸ N.lie_mem (N.lie_mem hu)); rwa [smul_smul, inv_mul_cancel₀ hu0, one_smul] at h
    exact (show ⁅lorentzK2, eVec 2⁆ = eVec 0 by change lorentzK2.1 *ᵥ eVec 2 = _; rw [(lorentz_R_K_mulVec _).2.2.2.2.1]; ext α; fin_cases α <;> simp [eVec]) ▸ N.lie_mem he2
  have he0 : eVec 0 ∈ N := by
    by_cases h0 : v 0 ≠ 0; · exact he0_of_u0 v hvN h0
    by_cases h1 : v 1 ≠ 0; · exact he0_of_u0 ⁅lorentzK1, v⁆ (N.lie_mem hvN) (by change (lorentzK1.1 *ᵥ v) 0 ≠ 0; rw [(lorentz_R_K_mulVec v).2.2.2.1]; exact h1)
    by_cases h2 : v 2 ≠ 0; · exact he0_of_u0 ⁅lorentzK2, v⁆ (N.lie_mem hvN) (by change (lorentzK2.1 *ᵥ v) 0 ≠ 0; rw [(lorentz_R_K_mulVec v).2.2.2.2.1]; exact h2)
    have h3 : v 3 ≠ 0 := fun h3 => by push Not at h0 h1 h2; exact hv0 (by ext α; fin_cases α <;> assumption)
    exact he0_of_u0 ⁅lorentzK3, v⁆ (N.lie_mem hvN) (by change (lorentzK3.1 *ᵥ v) 0 ≠ 0; rw [(lorentz_R_K_mulVec v).2.2.2.2.2]; exact h3)
  rw [vec4_decomp w]
  exact N.add_mem (N.add_mem (N.add_mem (N.smul_mem _ he0) (N.smul_mem _ (lorentzK_eVec0.1 ▸ N.lie_mem (x := lorentzK1) he0)))
    (N.smul_mem _ (lorentzK_eVec0.2.1 ▸ N.lie_mem (x := lorentzK2) he0))) (N.smul_mem _ (lorentzK_eVec0.2.2 ▸ N.lie_mem (x := lorentzK3) he0))
/-- **Real Schur's Lemma for `so(1, 3)` on `ℝ^{1,3}`:** Every `LorentzAlg`-intertwiner is a real scalar multiple of `id`. -/
theorem lorentz_intertwiner_eq_smul_id (T : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))
    (hT : ∀ X : LorentzAlg, ∀ v : Fin 4 → ℝ, T (X.1 *ᵥ v) = X.1 *ᵥ (T v)) : ∃ c : ℝ, T = c • LinearMap.id := by
  set c := T (eVec 0) 0
  have hR1 : lorentzR1.1 *ᵥ (T (eVec 0)) = 0 := by rw [← hT lorentzR1, (lorentz_R_K_mulVec _).1, show (![0, 0, -(eVec 0 3), eVec 0 2] : Fin 4 → ℝ) = 0 by ext α; fin_cases α <;> simp [eVec], map_zero]
  have hR2 : lorentzR2.1 *ᵥ (T (eVec 0)) = 0 := by rw [← hT lorentzR2, (lorentz_R_K_mulVec _).2.1, show (![0, eVec 0 3, 0, -(eVec 0 1)] : Fin 4 → ℝ) = 0 by ext α; fin_cases α <;> simp [eVec], map_zero]
  have hT0 : T (eVec 0) = c • eVec 0 := by
    rw [(lorentz_R_K_mulVec _).1] at hR1; rw [(lorentz_R_K_mulVec _).2.1] at hR2
    have h1 : T (eVec 0) 1 = 0 := by simpa using congr_fun hR2 3
    have h2 : T (eVec 0) 2 = 0 := by simpa using congr_fun hR1 3
    have h3 : T (eVec 0) 3 = 0 := by simpa using congr_fun hR1 2
    ext α; fin_cases α <;> dsimp <;> first | (rw [h1]; simp [eVec]) | (rw [h2]; simp [eVec]) | (rw [h3]; simp [eVec]) | simp [eVec, c]
  have hT1 : T (eVec 1) = c • eVec 1 := by rw [← lorentzK_eVec0.1, hT lorentzK1, hT0, Matrix.mulVec_smul, lorentzK_eVec0.1]
  have hT2 : T (eVec 2) = c • eVec 2 := by rw [← lorentzK_eVec0.2.1, hT lorentzK2, hT0, Matrix.mulVec_smul, lorentzK_eVec0.2.1]
  have hT3 : T (eVec 3) = c • eVec 3 := by rw [← lorentzK_eVec0.2.2, hT lorentzK3, hT0, Matrix.mulVec_smul, lorentzK_eVec0.2.2]
  refine ⟨c, LinearMap.ext fun v => ?_⟩
  (conv_lhs => rw [vec4_decomp v]); (conv_rhs => rw [LinearMap.smul_apply, LinearMap.id_apply, vec4_decomp v])
  simp only [map_add, map_smul, hT0, hT1, hT2, hT3]; module

/-! ### Section 2: Perfectness, Centerlessness, and Simplicity of `so(1, 3)` -/

private lemma lorentzGen_bracket (μ ν ρ σ : Fin 4) :
    ⁅lorentzGen μ ν, lorentzGen ρ σ⁆ = eta ν ρ • lorentzGen μ σ - eta μ ρ • lorentzGen ν σ -
      eta ν σ • lorentzGen μ ρ + eta μ σ • lorentzGen ν ρ := Subtype.ext (lorentzGenMat_comm μ ν ρ σ)
private lemma lorentz_basis_brackets :
    (⁅lorentzR1, lorentzR2⁆ = lorentzR3 ∧ ⁅lorentzR2, lorentzR3⁆ = lorentzR1 ∧ ⁅lorentzR3, lorentzR1⁆ = lorentzR2) ∧
    (⁅lorentzR1, lorentzK1⁆ = 0 ∧ ⁅lorentzR1, lorentzK2⁆ = lorentzK3 ∧ ⁅lorentzR1, lorentzK3⁆ = -lorentzK2) ∧
    (⁅lorentzR2, lorentzK1⁆ = -lorentzK3 ∧ ⁅lorentzR2, lorentzK2⁆ = 0 ∧ ⁅lorentzR2, lorentzK3⁆ = lorentzK1) ∧
    (⁅lorentzR3, lorentzK1⁆ = lorentzK2 ∧ ⁅lorentzR3, lorentzK2⁆ = -lorentzK1 ∧ ⁅lorentzR3, lorentzK3⁆ = 0) ∧
    (⁅lorentzK1, lorentzK2⁆ = -lorentzR3 ∧ ⁅lorentzK2, lorentzK3⁆ = -lorentzR1 ∧ ⁅lorentzK3, lorentzK1⁆ = -lorentzR2) := by
  have ha (μ ν : Fin 4) : lorentzGen ν μ = -lorentzGen μ ν := Subtype.ext (lorentzGenMat_antisymm μ ν)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    simp [lorentzR1, lorentzR2, lorentzR3, lorentzK1, lorentzK2, lorentzK3, lorentzGen_bracket, eta, etaDiag, ha 1 2, ha 2 3, ha 3 1]
private lemma lorentz_decomp (X : LorentzAlg) :
    X = (-X.1 2 3) • lorentzR1 + (X.1 1 3) • lorentzR2 + (-X.1 1 2) • lorentzR3 +
        (X.1 0 1) • lorentzK1 + (X.1 0 2) • lorentzK2 + (X.1 0 3) • lorentzK3 := by
  apply lorentzEquivFin6.injective; ext k; fin_cases k <;>
    simp [lorentzEquivFin6, lorentzR1, lorentzR2, lorentzR3, lorentzK1, lorentzK2, lorentzK3, lorentzGen, lorentzGenMat, eta, etaDiag]
private lemma sq_add_sq_zero {u v : ℝ} (h : u ^ 2 + v ^ 2 = 0) : u = 0 ∧ v = 0 :=
  let ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (sq_nonneg u) (sq_nonneg v)).mp h; ⟨sq_eq_zero_iff.mp h1, sq_eq_zero_iff.mp h2⟩
/-- **Perfectness of `so(1, 3)`:** `[LorentzAlg, LorentzAlg] = LorentzAlg`. -/
theorem lorentzAlg_derivedSeries_one_eq_top : LieAlgebra.derivedSeries ℝ LorentzAlg 1 = ⊤ := by
  obtain ⟨⟨hR12, hR23, hR31⟩, ⟨_, hRK12, _⟩, ⟨_, _, hRK23⟩, ⟨hRK31, _, _⟩, _⟩ := lorentz_basis_brackets
  set D := LieAlgebra.derivedSeries ℝ LorentzAlg 1
  have hm (Y Z : LorentzAlg) : ⁅Y, Z⁆ ∈ D := LieSubmodule.lie_mem_lie (LieSubmodule.mem_top Y) (LieSubmodule.mem_top Z)
  rw [eq_top_iff]; intro X _; rw [lorentz_decomp X]
  exact D.add_mem (D.add_mem (D.add_mem (D.add_mem (D.add_mem (D.smul_mem _ (hR23 ▸ hm _ _))
    (D.smul_mem _ (hR31 ▸ hm _ _))) (D.smul_mem _ (hR12 ▸ hm _ _))) (D.smul_mem _ (hRK23 ▸ hm _ _)))
    (D.smul_mem _ (hRK31 ▸ hm _ _))) (D.smul_mem _ (hRK12 ▸ hm _ _))
/-- **Simplicity of `so(1, 3)`:** `LorentzAlg` is a simple 6-dimensional real Lie algebra. -/
theorem lorentzAlg_isSimple : LieAlgebra.IsSimple ℝ LorentzAlg where
  non_abelian := lorentzAlg_nonabelian
  eq_bot_or_eq_top I := by
    by_cases hI : I = ⊥; · exact Or.inl hI
    right
    obtain ⟨⟨hR12, hR23, hR31⟩, ⟨hRK11, hRK12, hRK13⟩, ⟨hRK21, hRK22, hRK23⟩, ⟨hRK31, hRK32, hRK33⟩, ⟨_, _, hK31⟩⟩ := lorentz_basis_brackets
    have hR21 : ⁅lorentzR2, lorentzR1⁆ = -lorentzR3 := by rw [← lie_skew, hR12]
    have hR32 : ⁅lorentzR3, lorentzR2⁆ = -lorentzR1 := by rw [← lie_skew, hR23]
    have hR13 : ⁅lorentzR1, lorentzR3⁆ = -lorentzR2 := by rw [← lie_skew, hR31]
    have hK1R3 : ⁅lorentzK1, lorentzR3⁆ = -lorentzK2 := by rw [← lie_skew, hRK31]
    have hK1K3 : ⁅lorentzK1, lorentzK3⁆ = lorentzR2 := by rw [← lie_skew, hK31, neg_neg]
    obtain ⟨X, hXI, hX0⟩ : ∃ X ∈ I, X ≠ 0 := by by_contra! h; exact hI (eq_bot_iff.mpr h)
    set a1 := -X.1 2 3; set a2 := X.1 1 3; set a3 := -X.1 1 2; set b1 := X.1 0 1; set b2 := X.1 0 2; set b3 := X.1 0 3
    have hXeq : X = a1 • lorentzR1 + a2 • lorentzR2 + a3 • lorentzR3 + b1 • lorentzK1 + b2 • lorentzK2 + b3 • lorentzK3 := lorentz_decomp X
    have hP3 : a3 • lorentzR3 + b3 • lorentzK3 ∈ I :=
      (show X + ⁅lorentzR3, ⁅lorentzR3, X⁆⁆ = a3 • lorentzR3 + b3 • lorentzK3 by (conv_lhs => rw [hXeq]); simp only [lie_add, lie_smul, lie_neg, hR31, hR32, lie_self, hRK31, hRK32, hRK33, smul_zero, smul_neg, add_zero]; module) ▸
      I.add_mem hXI (I.lie_mem (I.lie_mem hXI : ⁅lorentzR3, X⁆ ∈ I) : ⁅lorentzR3, ⁅lorentzR3, X⁆⁆ ∈ I)
    have hP1 : a1 • lorentzR1 + b1 • lorentzK1 ∈ I :=
      (show X + ⁅lorentzR1, ⁅lorentzR1, X⁆⁆ = a1 • lorentzR1 + b1 • lorentzK1 by (conv_lhs => rw [hXeq]); simp only [lie_add, lie_smul, lie_neg, lie_self, hR12, hR13, hRK11, hRK12, hRK13, smul_zero, smul_neg, zero_add, add_zero]; module) ▸
      I.add_mem hXI (I.lie_mem (I.lie_mem hXI : ⁅lorentzR1, X⁆ ∈ I) : ⁅lorentzR1, ⁅lorentzR1, X⁆⁆ ∈ I)
    have hP2 : a2 • lorentzR2 + b2 • lorentzK2 ∈ I :=
      (show X + ⁅lorentzR2, ⁅lorentzR2, X⁆⁆ = a2 • lorentzR2 + b2 • lorentzK2 by (conv_lhs => rw [hXeq]); simp only [lie_add, lie_smul, lie_neg, lie_self, hR21, hR23, hRK21, hRK22, hRK23, smul_zero, smul_neg, add_zero]; module) ▸
      I.add_mem hXI (I.lie_mem (I.lie_mem hXI : ⁅lorentzR2, X⁆ ∈ I) : ⁅lorentzR2, ⁅lorentzR2, X⁆⁆ ∈ I)
    have hZ : ∃ α β : ℝ, α ^ 2 + β ^ 2 ≠ 0 ∧ α • lorentzR3 + β • lorentzK3 ∈ I := by
      by_cases h3 : a3 ^ 2 + b3 ^ 2 ≠ 0; · exact ⟨a3, b3, h3, hP3⟩
      by_cases h1 : a1 ^ 2 + b1 ^ 2 ≠ 0
      · refine ⟨-a1, -b1, by simpa using h1, ?_⟩
        have h := I.lie_mem hP1 (x := lorentzR2); rwa [lie_add, lie_smul, lie_smul, hR21, hRK21, smul_neg, smul_neg, ← neg_smul, ← neg_smul] at h
      · have h2 : a2 ^ 2 + b2 ^ 2 ≠ 0 := fun h2 => by
          push Not at h1 h3; obtain ⟨ha1, hb1⟩ := sq_add_sq_zero h1; obtain ⟨ha2, hb2⟩ := sq_add_sq_zero h2; obtain ⟨ha3, hb3⟩ := sq_add_sq_zero h3
          apply hX0; rw [hXeq, ha1, ha2, ha3, hb1, hb2, hb3]; simp
        refine ⟨a2, b2, h2, ?_⟩; have h := I.lie_mem hP2 (x := lorentzR1); rwa [lie_add, lie_smul, lie_smul, hR12, hRK12] at h
    obtain ⟨α, β, hαβ, hZI⟩ := hZ
    have hZ1 : (-α) • lorentzR2 + (-β) • lorentzK2 ∈ I := by have h := I.lie_mem hZI (x := lorentzR1); rwa [lie_add, lie_smul, lie_smul, hR13, hRK13, smul_neg, smul_neg, ← neg_smul, ← neg_smul] at h
    have hZ2 : β • lorentzR2 + (-α) • lorentzK2 ∈ I := by have h := I.lie_mem hZI (x := lorentzK1); rwa [lie_add, lie_smul, lie_smul, hK1R3, hK1K3, smul_neg, ← neg_smul, add_comm] at h
    have hR2 : lorentzR2 ∈ I := by
      have h := I.smul_mem (α ^ 2 + β ^ 2)⁻¹ ((show (-α) • ((-α) • lorentzR2 + (-β) • lorentzK2) + β • (β • lorentzR2 + (-α) • lorentzK2) = (α ^ 2 + β ^ 2) • lorentzR2 by module) ▸ I.add_mem (I.smul_mem (-α) hZ1) (I.smul_mem β hZ2))
      rwa [smul_smul, inv_mul_cancel₀ hαβ, one_smul] at h
    have hK2 : lorentzK2 ∈ I := by
      have h := I.smul_mem (α ^ 2 + β ^ 2)⁻¹ ((show (-β) • ((-α) • lorentzR2 + (-β) • lorentzK2) + (-α) • (β • lorentzR2 + (-α) • lorentzK2) = (α ^ 2 + β ^ 2) • lorentzK2 by module) ▸ I.add_mem (I.smul_mem (-β) hZ1) (I.smul_mem (-α) hZ2))
      rwa [smul_smul, inv_mul_cancel₀ hαβ, one_smul] at h
    have hR1 : lorentzR1 ∈ I := by have h := I.neg_mem (I.lie_mem hR2 (x := lorentzR3)); rwa [hR32, neg_neg] at h
    have hK1 : lorentzK1 ∈ I := by have h := I.neg_mem (I.lie_mem hK2 (x := lorentzR3)); rwa [hRK32, neg_neg] at h
    rw [eq_top_iff]; intro Y _; rw [lorentz_decomp Y]
    exact I.add_mem (I.add_mem (I.add_mem (I.add_mem (I.add_mem (I.smul_mem _ hR1) (I.smul_mem _ hR2))
      (I.smul_mem _ (hR12 ▸ I.lie_mem hR2 (x := lorentzR1)))) (I.smul_mem _ hK1)) (I.smul_mem _ hK2)) (I.smul_mem _ (hRK12 ▸ I.lie_mem hK2 (x := lorentzR1)))
/-- `so(1, 3)` has trivial center. -/
theorem lorentzAlg_center_eq_bot : LieAlgebra.center ℝ LorentzAlg = ⊥ := by
  have : LieAlgebra.IsSimple ℝ LorentzAlg := lorentzAlg_isSimple
  exact (LieAlgebra.IsSimple.eq_bot_or_eq_top (R := ℝ) (LieAlgebra.center ℝ LorentzAlg)).resolve_right
    fun htop => lorentzAlg_nonabelian ((LieAlgebra.isLieAbelian_iff_center_eq_top ℝ LorentzAlg).mpr htop)

/-! ### Section 3: Algebraic Coleman–Mandula Direct-Sum Theorems -/

private lemma block4Of5_mul_zr {M N : Matrix (Fin 5) (Fin 5) ℝ} (hN : ∀ j, N 4 j = 0) : block4Of5 (M * N) = block4Of5 M * block4Of5 N := by
  ext i j; simp [block4Of5, Matrix.mul_apply, Fin.sum_univ_castSucc, show Fin.last 4 = (4 : Fin 5) from rfl, hN]
private lemma transOf5_mul_zr {M N : Matrix (Fin 5) (Fin 5) ℝ} (hN : ∀ j, N 4 j = 0) : transOf5 (M * N) = block4Of5 M *ᵥ transOf5 N := by
  ext i; simp [transOf5, block4Of5, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, show Fin.last 4 = (4 : Fin 5) from rfl, hN]
private lemma block4Of5_mkAffine5 (L : Matrix (Fin 4) (Fin 4) ℝ) (a : Fin 4 → ℝ) : block4Of5 (mkAffine5 L a) = L := by ext i j; simp [block4Of5, mkAffine5, i.2, j.2]
private lemma transOf5_mkAffine5 (L : Matrix (Fin 4) (Fin 4) ℝ) (a : Fin 4 → ℝ) : transOf5 (mkAffine5 L a) = a := by ext i; simp [transOf5, mkAffine5, i.2]
private lemma mkAffine5_row4 (L : Matrix (Fin 4) (Fin 4) ℝ) (a : Fin 4 → ℝ) (j : Fin 5) : mkAffine5 L a 4 j = 0 := by simp [mkAffine5]
private lemma mkAffine5_zero : mkAffine5 (0 : Matrix (Fin 4) (Fin 4) ℝ) 0 = 0 := by ext i j; simp [mkAffine5]
private lemma mkAffine5_comm (L₁ L₂ : Matrix (Fin 4) (Fin 4) ℝ) (a₁ a₂ : Fin 4 → ℝ) :
    mkAffine5 L₁ a₁ * mkAffine5 L₂ a₂ - mkAffine5 L₂ a₂ * mkAffine5 L₁ a₁ = mkAffine5 (L₁ * L₂ - L₂ * L₁) (L₁ *ᵥ a₂ - L₂ *ᵥ a₁) := by
  have hB : block4Of5 (mkAffine5 L₁ a₁ * mkAffine5 L₂ a₂ - mkAffine5 L₂ a₂ * mkAffine5 L₁ a₁) = L₁ * L₂ - L₂ * L₁ := by
    change block4Of5 (mkAffine5 L₁ a₁ * mkAffine5 L₂ a₂) - block4Of5 (mkAffine5 L₂ a₂ * mkAffine5 L₁ a₁) = _
    rw [block4Of5_mul_zr (mkAffine5_row4 _ _), block4Of5_mul_zr (mkAffine5_row4 _ _), block4Of5_mkAffine5, block4Of5_mkAffine5]
  have hT : transOf5 (mkAffine5 L₁ a₁ * mkAffine5 L₂ a₂ - mkAffine5 L₂ a₂ * mkAffine5 L₁ a₁) = L₁ *ᵥ a₂ - L₂ *ᵥ a₁ := by
    change transOf5 (mkAffine5 L₁ a₁ * mkAffine5 L₂ a₂) - transOf5 (mkAffine5 L₂ a₂ * mkAffine5 L₁ a₁) = _
    rw [transOf5_mul_zr (mkAffine5_row4 _ _), transOf5_mul_zr (mkAffine5_row4 _ _), block4Of5_mkAffine5, block4Of5_mkAffine5, transOf5_mkAffine5, transOf5_mkAffine5]
  ext i j; refine Fin.lastCases (by rw [show Fin.last 4 = (4 : Fin 5) from rfl, mkAffine5_row4]; simp [Matrix.mul_apply, mkAffine5_row4])
    (fun i' => Fin.lastCases (by rw [show Fin.last 4 = (4 : Fin 5) from rfl]; exact (congr_fun hT i').trans (congr_fun (transOf5_mkAffine5 _ _).symm i'))
      (fun j' => (congr_fun (congr_fun hB i') j').trans (congr_fun (congr_fun (block4Of5_mkAffine5 _ _).symm i') j')) j) i

/-- Canonical embeddings `so(1, 3) →ₗ⁅ℝ⁆ iso(1, 3)` and `ℝ^{1,3} →ₗ[ℝ] iso(1, 3)` onto `translationIdeal`. -/
def lorentzToPoincare : LorentzAlg →ₗ⁅ℝ⁆ PoincareAlg :=
  { toFun := fun L => poincareEquivProd.symm (L, 0), map_add' := fun _ _ => by simp [← map_add], map_smul' := fun _ _ => by simp [← map_smul],
    map_lie' := fun {L₁ L₂} => Subtype.ext (by change mkAffine5 (L₁.1 * L₂.1 - L₂.1 * L₁.1) 0 = mkAffine5 L₁.1 0 * mkAffine5 L₂.1 0 - mkAffine5 L₂.1 0 * mkAffine5 L₁.1 0; rw [mkAffine5_comm]; simp) }
def vecToPoincare : (Fin 4 → ℝ) →ₗ[ℝ] PoincareAlg :=
  { toFun := fun v => poincareEquivProd.symm (0, v), map_add' := fun _ _ => by simp [← map_add], map_smul' := fun _ _ => by simp [← map_smul] }
lemma vecToPoincare_injective : Function.Injective vecToPoincare := fun _ _ h => congr_arg Prod.snd (poincareEquivProd.symm.injective h)
lemma vecToPoincare_mem_translationIdeal (v : Fin 4 → ℝ) : vecToPoincare v ∈ translationIdeal := Subtype.ext (block4Of5_mkAffine5 0 v)
lemma mem_translationIdeal_iff (p : PoincareAlg) : p ∈ translationIdeal ↔ ∃ v, vecToPoincare v = p := by
  refine ⟨fun hp => ⟨transOf5 p.1, poincareEquivProd.injective (Prod.ext (Subtype.ext ?_) (transOf5_mkAffine5 0 _))⟩, fun ⟨v, hv⟩ => hv ▸ vecToPoincare_mem_translationIdeal v⟩
  have h0 : block4Of5 p.1 = 0 := congr_arg Subtype.val hp; change block4Of5 (mkAffine5 0 (transOf5 p.1)) = block4Of5 p.1; rw [block4Of5_mkAffine5, h0]
lemma poincare_eq_lorentz_add_trans (Y : PoincareAlg) : Y = lorentzToPoincare (poincareToLorentz Y) + vecToPoincare (transOf5 Y.1) := by
  apply poincareEquivProd.injective; rw [map_add]; dsimp [lorentzToPoincare, vecToPoincare]
  rw [poincareEquivProd.apply_symm_apply, poincareEquivProd.apply_symm_apply]
  exact Prod.ext (by change poincareToLorentz Y = poincareToLorentz Y + 0; simp) (by change transOf5 Y.1 = 0 + transOf5 Y.1; simp)
lemma poincare_bracket_lorentz_vec (L : LorentzAlg) (v : Fin 4 → ℝ) : ⁅lorentzToPoincare L, vecToPoincare v⁆ = vecToPoincare (L.1 *ᵥ v) :=
  Subtype.ext (by change mkAffine5 L.1 0 * mkAffine5 0 v - mkAffine5 0 v * mkAffine5 L.1 0 = mkAffine5 0 (L.1 *ᵥ v); rw [mkAffine5_comm]; simp)

section ColemanMandulaAlgebra
variable {G : Type*} [LieRing G] [LieAlgebra ℝ G]
variable (ι_P : PoincareAlg →ₗ⁅ℝ⁆ G) (hι : Function.Injective ι_P) (G_int : LieSubalgebra ℝ G)
variable (hLorentz : ∀ X ∈ G_int, ∀ L : LorentzAlg, ⁅X, ι_P (lorentzToPoincare L)⁆ = 0)
variable (hTrans : ∀ X ∈ G_int, ∀ p ∈ translationIdeal, ∃ q ∈ translationIdeal, ⁅X, ι_P p⁆ = ι_P q)
include hι in private lemma trans_embed_inj {u v : Fin 4 → ℝ} (h : ι_P (vecToPoincare u) = ι_P (vecToPoincare v)) : u = v := vecToPoincare_injective (hι h)
include hTrans in private lemma exists_adTrans (X : G_int) (v : Fin 4 → ℝ) : ∃ w, ⁅(X : G), ι_P (vecToPoincare v)⁆ = ι_P (vecToPoincare w) := by
  obtain ⟨q, hq, hEq⟩ := hTrans X.1 X.2 (vecToPoincare v) (vecToPoincare_mem_translationIdeal v); obtain ⟨w, rfl⟩ := (mem_translationIdeal_iff q).mp hq; exact ⟨w, hEq⟩
include hTrans in private def adTransFun (X : G_int) (v : Fin 4 → ℝ) : Fin 4 → ℝ := (exists_adTrans ι_P G_int hTrans X v).choose
include hTrans in private lemma adTransFun_spec (X : G_int) (v : Fin 4 → ℝ) : ι_P (vecToPoincare (adTransFun ι_P G_int hTrans X v)) = ⁅(X : G), ι_P (vecToPoincare v)⁆ :=
  (exists_adTrans ι_P G_int hTrans X v).choose_spec.symm
include hι hTrans in private def adTrans (X : G_int) : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) :=
  { toFun := adTransFun ι_P G_int hTrans X,
    map_add' := fun v₁ v₂ => trans_embed_inj ι_P hι (by rw [adTransFun_spec, map_add, map_add, lie_add, ← adTransFun_spec, ← adTransFun_spec, ← map_add, ← map_add]),
    map_smul' := fun c v => trans_embed_inj ι_P hι (by rw [adTransFun_spec, map_smul, map_smul, lie_smul, ← adTransFun_spec, RingHom.id_apply, ← map_smul, ← map_smul]) }
include hι hTrans in private lemma adTrans_spec (X : G_int) (v : Fin 4 → ℝ) : ι_P (vecToPoincare (adTrans ι_P hι G_int hTrans X v)) = ⁅(X : G), ι_P (vecToPoincare v)⁆ :=
  adTransFun_spec ι_P G_int hTrans X v
include hι hLorentz hTrans in private lemma adTrans_intertwines (X : G_int) (L : LorentzAlg) (v : Fin 4 → ℝ) :
    adTrans ι_P hι G_int hTrans X (L.1 *ᵥ v) = L.1 *ᵥ (adTrans ι_P hι G_int hTrans X v) :=
  trans_embed_inj ι_P hι (by rw [adTrans_spec, ← poincare_bracket_lorentz_vec, LieHom.map_lie,
    leibniz_lie (X : G) (ι_P (lorentzToPoincare L)) (ι_P (vecToPoincare v)), hLorentz X.1 X.2 L, zero_lie, zero_add, ← adTrans_spec, ← LieHom.map_lie, poincare_bracket_lorentz_vec])

include hι hLorentz hTrans in /-- The unique dilatation Lie character `G_int →ₗ⁅ℝ⁆ ℝ` induced on translations. -/
def internalDilChar : LieAlgebra.LieCharacter ℝ G_int where
  toFun X := adTrans ι_P hι G_int hTrans X (eVec 0) 0
  map_add' X Y := by
    have hEq : adTrans ι_P hι G_int hTrans (X + Y) = adTrans ι_P hι G_int hTrans X + adTrans ι_P hι G_int hTrans Y :=
      LinearMap.ext fun v => trans_embed_inj ι_P hι (by simp only [LinearMap.add_apply, map_add, adTrans_spec]; change ⁅(X : G) + (Y : G), _⁆ = _; rw [add_lie])
    simp [hEq]
  map_smul' c X := by
    have hEq : adTrans ι_P hι G_int hTrans (c • X) = c • adTrans ι_P hι G_int hTrans X :=
      LinearMap.ext fun v => trans_embed_inj ι_P hι (by simp only [LinearMap.smul_apply, map_smul, adTrans_spec]; change ⁅c • (X : G), _⁆ = _; rw [smul_lie])
    simp [hEq]
  map_lie' {X Y} := by
    obtain ⟨cX, hcX⟩ := lorentz_intertwiner_eq_smul_id _ (adTrans_intertwines ι_P hι G_int hLorentz hTrans X)
    obtain ⟨cY, hcY⟩ := lorentz_intertwiner_eq_smul_id _ (adTrans_intertwines ι_P hι G_int hLorentz hTrans Y)
    have hXa (v : Fin 4 → ℝ) : ⁅(X : G), ι_P (vecToPoincare v)⁆ = cX • ι_P (vecToPoincare v) := by rw [← adTrans_spec ι_P hι G_int hTrans, hcX]; simp
    have hYa (v : Fin 4 → ℝ) : ⁅(Y : G), ι_P (vecToPoincare v)⁆ = cY • ι_P (vecToPoincare v) := by rw [← adTrans_spec ι_P hι G_int hTrans, hcY]; simp
    have hbr : adTrans ι_P hι G_int hTrans ⁅X, Y⁆ (eVec 0) = 0 := trans_embed_inj ι_P hι (by
      rw [adTrans_spec, LieSubalgebra.coe_bracket, lie_lie, hYa, hXa, lie_smul, lie_smul, hXa, hYa, smul_smul, smul_smul, mul_comm cX cY, sub_self, map_zero, map_zero])
    rw [hbr, Pi.zero_apply, LieRing.of_associative_ring_bracket, mul_comm, sub_self]
include hι hLorentz hTrans in lemma internalDilChar_act_vec (X : G_int) (v : Fin 4 → ℝ) :
    ⁅(X : G), ι_P (vecToPoincare v)⁆ = (internalDilChar ι_P hι G_int hLorentz hTrans X) • ι_P (vecToPoincare v) := by
  obtain ⟨c, hc⟩ := lorentz_intertwiner_eq_smul_id _ (adTrans_intertwines ι_P hι G_int hLorentz hTrans X)
  have hcv : internalDilChar ι_P hι G_int hLorentz hTrans X = c := by change adTrans ι_P hι G_int hTrans X (eVec 0) 0 = c; rw [hc]; simp [eVec]
  rw [hcv, ← adTrans_spec ι_P hι G_int hTrans, hc]; simp
include hι hLorentz hTrans in /-- **Dilatation Character Theorem:** Every Lorentz-commuting internal symmetry subalgebra normalizing
`translationIdeal` acts on all translations by a unique Lie character `dilChar : G_int →ₗ⁅ℝ⁆ ℝ`. -/
theorem internal_acts_as_dilatation :
    ∃! dilChar : LieAlgebra.LieCharacter ℝ G_int, ∀ (X : G_int), ∀ p ∈ translationIdeal, ⁅(X : G), ι_P p⁆ = (dilChar X) • ι_P p := by
  refine ⟨internalDilChar ι_P hι G_int hLorentz hTrans, fun X p hp => ?_, fun χ hχ => ?_⟩
  · obtain ⟨v, rfl⟩ := (mem_translationIdeal_iff p).mp hp; exact internalDilChar_act_vec ι_P hι G_int hLorentz hTrans X v
  · ext X
    have h1 := hχ X (vecToPoincare (eVec 0)) (vecToPoincare_mem_translationIdeal _)
    have h2 := internalDilChar_act_vec ι_P hι G_int hLorentz hTrans X (eVec 0)
    have heq : χ X • eVec 0 = internalDilChar ι_P hι G_int hLorentz hTrans X • eVec 0 :=
      trans_embed_inj ι_P hι (by rw [map_smul, map_smul, map_smul, map_smul, ← h1, h2])
    simpa [eVec] using congr_fun heq 0
include hι hLorentz hTrans in private lemma commutes_poincare_of_dilChar_zero (X : G_int) (h0 : internalDilChar ι_P hι G_int hLorentz hTrans X = 0) (Y : PoincareAlg) : ⁅(X : G), ι_P Y⁆ = 0 := by
  rw [poincare_eq_lorentz_add_trans Y, map_add, lie_add, hLorentz X.1 X.2, zero_add, internalDilChar_act_vec ι_P hι G_int hLorentz hTrans, h0, zero_smul]
include hι hLorentz hTrans in /-- **Derived-Subalgebra Commutation:** Under the Lorentz-commutation and translation-normalization
hypotheses, every element of `[G_int, G_int]` has `dilChar = 0` and commutes with the entire
Poincaré algebra of 4D spacetime (10 generators). -/
theorem lorentz_invariant_derived_commutes (X : G_int) (hX : X ∈ LieAlgebra.derivedSeries ℝ G_int 1) :
    internalDilChar ι_P hι G_int hLorentz hTrans X = 0 ∧ ∀ Y : PoincareAlg, ⁅(X : G), ι_P Y⁆ = 0 :=
  have h0 := LieAlgebra.lieCharacter_apply_of_mem_derived (internalDilChar ι_P hι G_int hLorentz hTrans) hX
  ⟨h0, commutes_poincare_of_dilChar_zero ι_P hι G_int hLorentz hTrans X h0⟩
/-- Every semisimple Lie algebra over `ℝ` is perfect (`[L, L] = L`). -/
lemma derivedSeries_one_eq_top_of_isSemisimple {L : Type*} [LieRing L] [LieAlgebra ℝ L] [LieAlgebra.IsSemisimple ℝ L] :
    LieAlgebra.derivedSeries ℝ L 1 = ⊤ := by
  rw [eq_top_iff, ← LieAlgebra.IsSemisimple.sSup_atoms_eq_top (R := ℝ) (L := L), sSup_le_iff]; rintro I (hI : IsAtom I)
  have hne : ⁅I, I⁆ ≠ ⊥ := fun hbot => LieAlgebra.IsSemisimple.non_abelian_of_isAtom I hI ⟨fun x y =>
    Subtype.ext ((LieSubmodule.mem_bot (R := ℝ) _).mp (hbot ▸ LieSubmodule.lie_mem_lie x.2 y.2))⟩
  rw [← (hI.le_iff.mp (LieSubmodule.lie_le_right I I)).resolve_left hne, LieAlgebra.derivedSeries_def,
    LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero]; exact LieSubmodule.mono_lie le_top le_top
include hι in /-- **Direct-Product Lie Isomorphism:** Whenever `G_int` commutes with `ι_P '' PoincareAlg` and
`ι_P.range ⊓ G_int = ⊥`, `(PoincareAlg × G_int) ≃ₗ⁅ℝ⁆ ↥(ι_P.range ⊔ G_int)`. -/
def directProdEquivOfCommutes (hcomm : ∀ X ∈ G_int, ∀ Y : PoincareAlg, ⁅X, ι_P Y⁆ = 0)
    (hdisj : ι_P.range ⊓ G_int = ⊥) : (PoincareAlg × G_int) ≃ₗ⁅ℝ⁆ ↥(ι_P.range ⊔ G_int) := by
  let Φ : (PoincareAlg × G_int) →ₗ⁅ℝ⁆ ↥(ι_P.range ⊔ G_int) :=
    { toFun := fun p => ⟨ι_P p.1 + (p.2 : G), add_mem ((le_sup_left : ι_P.range ≤ ι_P.range ⊔ G_int) ⟨p.1, rfl⟩) ((le_sup_right : G_int ≤ ι_P.range ⊔ G_int) p.2.2)⟩,
      map_add' := fun _ _ => Subtype.ext (by simp [map_add]; abel), map_smul' := fun _ _ => Subtype.ext (by simp [map_smul, smul_add]),
      map_lie' := fun {p q} => Subtype.ext (by
        change ι_P ⁅p.1, q.1⁆ + ⁅(p.2 : G), (q.2 : G)⁆ = ⁅ι_P p.1 + (p.2 : G), ι_P q.1 + (q.2 : G)⁆
        have h1 : ⁅ι_P p.1, (q.2 : G)⁆ = 0 := by rw [← lie_skew, hcomm q.2.1 q.2.2 p.1, neg_zero]
        rw [add_lie, lie_add, lie_add, h1, hcomm p.2.1 p.2.2 q.1, LieHom.map_lie]; abel) }
  refine LieEquiv.ofBijective Φ ⟨fun p q hpq => ?_, fun z => ?_⟩
  · have hval : ι_P (p.1 - q.1) = -((p.2 - q.2 : G_int) : G) := by
      have h := congr_arg Subtype.val hpq; dsimp [Φ] at h; rw [map_sub]
      exact eq_neg_of_add_eq_zero_left (by change (ι_P p.1 - ι_P q.1) + ((p.2 : G) - (q.2 : G)) = 0; rw [sub_add_sub_comm, sub_eq_zero]; exact h)
    have hmem : ι_P (p.1 - q.1) ∈ ι_P.range ⊓ G_int := ⟨⟨p.1 - q.1, rfl⟩, hval ▸ G_int.neg_mem (p.2 - q.2).2⟩
    rw [hdisj, LieSubalgebra.mem_bot] at hmem
    exact Prod.ext (sub_eq_zero.mp (hι (hmem.trans (map_zero ι_P).symm))) (sub_eq_zero.mp (Subtype.ext (neg_eq_zero.mp (hval.symm.trans hmem))))
  · let S : LieSubalgebra ℝ G := { (ι_P.range.toSubmodule ⊔ G_int.toSubmodule : Submodule ℝ G) with
      lie_mem' := fun {x y} hx hy => by
        change x ∈ (ι_P.range.toSubmodule ⊔ G_int.toSubmodule : Submodule ℝ G) at hx
        change y ∈ (ι_P.range.toSubmodule ⊔ G_int.toSubmodule : Submodule ℝ G) at hy
        rw [Submodule.mem_sup] at hx hy; obtain ⟨_, ⟨Y₁, rfl⟩, b₁, hb₁, rfl⟩ := hx; obtain ⟨_, ⟨Y₂, rfl⟩, b₂, hb₂, rfl⟩ := hy
        have h1 : ⁅ι_P Y₁, b₂⁆ = 0 := by rw [← lie_skew, hcomm b₂ hb₂ Y₁, neg_zero]
        change ⁅ι_P Y₁ + b₁, ι_P Y₂ + b₂⁆ ∈ (ι_P.range.toSubmodule ⊔ G_int.toSubmodule : Submodule ℝ G)
        rw [add_lie, lie_add, lie_add, h1, hcomm b₁ hb₁ Y₂, add_zero, zero_add, ← LieHom.map_lie]
        exact Submodule.add_mem_sup ⟨⁅Y₁, Y₂⁆, rfl⟩ (G_int.lie_mem hb₁ hb₂) }
    have hle : ι_P.range ⊔ G_int ≤ S := sup_le (fun _ hx => Submodule.mem_sup_left hx) (fun _ hx => Submodule.mem_sup_right hx)
    have hzS : (z : G) ∈ (ι_P.range.toSubmodule ⊔ G_int.toSubmodule : Submodule ℝ G) := hle z.2
    rw [Submodule.mem_sup] at hzS; obtain ⟨_, ⟨Y, rfl⟩, b, hb, hEq⟩ := hzS; exact ⟨(Y, ⟨b, hb⟩), Subtype.ext hEq⟩
include hι hLorentz hTrans in /-- **Direct Sum for Semisimple Lorentz-Invariant Internal Symmetries:** Under the Lorentz-commutation
and translation-normalization hypotheses, every semisimple `G_int` commutes with all of `PoincareAlg`
and yields `(PoincareAlg × G_int) ≃ₗ⁅ℝ⁆ ↥(ι_P.range ⊔ G_int)` when `ι_P.range ⊓ G_int = ⊥`. -/
theorem direct_sum_of_lorentz_invariant_semisimple [LieAlgebra.IsSemisimple ℝ G_int] (hdisj : ι_P.range ⊓ G_int = ⊥) :
    (∀ X : G_int, internalDilChar ι_P hι G_int hLorentz hTrans X = 0) ∧
    (∀ X ∈ G_int, ∀ Y : PoincareAlg, ⁅X, ι_P Y⁆ = 0) ∧ Nonempty ((PoincareAlg × G_int) ≃ₗ⁅ℝ⁆ ↥(ι_P.range ⊔ G_int)) := by
  have h0 : ∀ X : G_int, internalDilChar ι_P hι G_int hLorentz hTrans X = 0 := fun X =>
    (lorentz_invariant_derived_commutes ι_P hι G_int hLorentz hTrans X (by rw [derivedSeries_one_eq_top_of_isSemisimple]; trivial)).1
  have hcomm : ∀ X ∈ G_int, ∀ Y : PoincareAlg, ⁅X, ι_P Y⁆ = 0 := fun X hX => commutes_poincare_of_dilChar_zero ι_P hι G_int hLorentz hTrans ⟨X, hX⟩ (h0 ⟨X, hX⟩)
  exact ⟨h0, hcomm, ⟨directProdEquivOfCommutes ι_P hι G_int hcomm hdisj⟩⟩
include hι hLorentz hTrans in /-- **Direct Sum for Massive Lorentz-Invariant Internal Symmetries:** Under the Lorentz-commutation
and translation-normalization hypotheses, if `G_int` infinitesimally preserves `minkNormSq p ≠ 0`,
then `dilChar = 0` on ALL of `G_int` (including abelian `u(1)` factors) and `(PoincareAlg × G_int) ≃ₗ⁅ℝ⁆ ↥(ι_P.range ⊔ G_int)`. -/
theorem direct_sum_of_lorentz_invariant_massive (p : Momentum) (hp : minkNormSq p ≠ 0)
    (hmass : ∀ X ∈ G_int, ∃ w : Momentum, ⁅X, ι_P (vecToPoincare p)⁆ = ι_P (vecToPoincare w) ∧ minkDot w p = 0)
    (hdisj : ι_P.range ⊓ G_int = ⊥) :
    (∀ X : G_int, internalDilChar ι_P hι G_int hLorentz hTrans X = 0) ∧
    (∀ X ∈ G_int, ∀ Y : PoincareAlg, ⁅X, ι_P Y⁆ = 0) ∧ Nonempty ((PoincareAlg × G_int) ≃ₗ⁅ℝ⁆ ↥(ι_P.range ⊔ G_int)) := by
  have h0 : ∀ X : G_int, internalDilChar ι_P hι G_int hLorentz hTrans X = 0 := fun X => by
    obtain ⟨w, hXw, hdot⟩ := hmass X.1 X.2
    have hw : w = (internalDilChar ι_P hι G_int hLorentz hTrans X) • p :=
      trans_embed_inj ι_P hι (by rw [← hXw, internalDilChar_act_vec ι_P hι G_int hLorentz hTrans, map_smul, map_smul])
    have hmul : internalDilChar ι_P hι G_int hLorentz hTrans X * minkNormSq p = 0 := by rw [hw] at hdot; dsimp [minkNormSq, minkDot] at hdot ⊢; linarith
    exact (mul_eq_zero.mp hmul).resolve_right hp
  have hcomm : ∀ X ∈ G_int, ∀ Y : PoincareAlg, ⁅X, ι_P Y⁆ = 0 := fun X hX => commutes_poincare_of_dilChar_zero ι_P hι G_int hLorentz hTrans ⟨X, hX⟩ (h0 ⟨X, hX⟩)
  exact ⟨h0, hcomm, ⟨directProdEquivOfCommutes ι_P hι G_int hcomm hdisj⟩⟩
end ColemanMandulaAlgebra

/-! ### Section 4: Sharp Conformal/Dilatation Loophole — The 11-Generator Weyl Algebra -/

private lemma lorentz_zero_zero {L : Matrix (Fin 4) (Fin 4) ℝ} (hL : Lᵀ * eta + eta * L = 0) : L 0 0 = 0 := by
  have h := congr_fun (congr_fun hL 0) 0; simp [Matrix.mul_apply, eta, etaDiag, Fin.sum_univ_four] at h; linarith
private lemma weyl_sub_skew {A : Matrix (Fin 4) (Fin 4) ℝ} {a : ℝ} (hA : Aᵀ * eta + eta * A = (2 * a) • eta) :
    (A - a • (1 : Matrix (Fin 4) (Fin 4) ℝ))ᵀ * eta + eta * (A - a • (1 : Matrix (Fin 4) (Fin 4) ℝ)) = 0 := by
  rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  calc Aᵀ * eta - a • eta + (eta * A - a • eta) = (Aᵀ * eta + eta * A) - (2 * a) • eta := by module
    _ = 0 := by rw [hA, sub_self]
/-- The 11-generator real Weyl (Poincaré + dilatation) Lie algebra `(so(1, 3) ⊕ ℝ·D) ⋉ ℝ^{1,3}`. -/
def WeylDilatationAlg : LieSubalgebra ℝ (Matrix (Fin 5) (Fin 5) ℝ) where
  carrier := { M | (block4Of5 M)ᵀ * eta + eta * block4Of5 M = (2 * M 0 0) • eta ∧ ∀ j : Fin 5, M 4 j = 0 }
  zero_mem' := ⟨by change (0 : Matrix (Fin 4) (Fin 4) ℝ)ᵀ * eta + eta * 0 = (2 * (0 : ℝ)) • eta; simp, fun _ => rfl⟩
  add_mem' {M N} hM hN := ⟨by
    change (block4Of5 M + block4Of5 N)ᵀ * eta + eta * (block4Of5 M + block4Of5 N) = (2 * (M 0 0 + N 0 0)) • eta
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, show (block4Of5 M)ᵀ * eta + (block4Of5 N)ᵀ * eta + (eta * block4Of5 M + eta * block4Of5 N) = ((block4Of5 M)ᵀ * eta + eta * block4Of5 M) + ((block4Of5 N)ᵀ * eta + eta * block4Of5 N) by abel, hM.1, hN.1, ← add_smul]; congr 1; ring,
    fun j => by change M 4 j + N 4 j = 0; rw [hM.2 j, hN.2 j, add_zero]⟩
  smul_mem' c {M} hM := ⟨by
    change (c • block4Of5 M)ᵀ * eta + eta * (c • block4Of5 M) = (2 * (c * M 0 0)) • eta
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, hM.1, smul_smul]; congr 1; ring,
    fun j => by change c * M 4 j = 0; rw [hM.2 j, mul_zero]⟩
  lie_mem' {M N} hM hN := by
    have hbr : block4Of5 (M * N - N * M) = block4Of5 M * block4Of5 N - block4Of5 N * block4Of5 M := by change block4Of5 (M * N) - block4Of5 (N * M) = _; rw [block4Of5_mul_zr hN.2, block4Of5_mul_zr hM.2]
    have hcomm : block4Of5 M * block4Of5 N - block4Of5 N * block4Of5 M = (block4Of5 M - M 0 0 • 1) * (block4Of5 N - N 0 0 • 1) - (block4Of5 N - N 0 0 • 1) * (block4Of5 M - M 0 0 • 1) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_sub, smul_smul, mul_comm (M 0 0) (N 0 0)]; abel
    have hsk : (block4Of5 (M * N - N * M))ᵀ * eta + eta * block4Of5 (M * N - N * M) = 0 := by rw [hbr, hcomm]; exact LorentzAlg.lie_mem (weyl_sub_skew hM.1) (weyl_sub_skew hN.1)
    have h00 : (M * N - N * M) 0 0 = 0 := lorentz_zero_zero hsk
    exact ⟨by change (block4Of5 (M * N - N * M))ᵀ * eta + eta * block4Of5 (M * N - N * M) = (2 * (M * N - N * M) 0 0) • eta; rw [hsk, h00, mul_zero, zero_smul],
      fun j => by change (M * N - N * M) 4 j = 0; simp [Matrix.mul_apply, hM.2, hN.2]⟩
/-- Dilatation generator `D = diag(1, 1, 1, 1, 0)` and canonical embedding `PoincareAlg →ₗ⁅ℝ⁆ WeylDilatationAlg`. -/
def weylD : WeylDilatationAlg :=
  ⟨mkAffine5 1 0, by rw [block4Of5_mkAffine5, show mkAffine5 (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 0 0 = 1 by simp [mkAffine5], Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, mul_one, two_smul], mkAffine5_row4 1 0⟩
def poincareToWeyl : PoincareAlg →ₗ⁅ℝ⁆ WeylDilatationAlg :=
  { toFun := fun M => ⟨M.1, by have h00 : M.1 0 0 = 0 := lorentz_zero_zero M.2.1; rw [h00, mul_zero, zero_smul]; exact M.2.1, M.2.2⟩,
    map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl, map_lie' := rfl }
lemma poincareToWeyl_injective : Function.Injective poincareToWeyl := fun _ _ h => Subtype.ext (congr_arg (Subtype.val : WeylDilatationAlg → _) h)
def weylEquivProd : WeylDilatationAlg ≃ₗ[ℝ] PoincareAlg × ℝ where
  toFun X := (⟨X.1 - (X.1 0 0) • weylD.1, by
    have hb : block4Of5 (X.1 - (X.1 0 0) • weylD.1) = block4Of5 X.1 - (X.1 0 0) • 1 := by change block4Of5 X.1 - (X.1 0 0) • block4Of5 (mkAffine5 1 0) = _; rw [block4Of5_mkAffine5]
    rw [hb]; exact weyl_sub_skew X.2.1, fun j => by change X.1 4 j - X.1 0 0 * weylD.1 4 j = 0; rw [X.2.2 j, weylD.2.2 j]; ring⟩, X.1 0 0)
  invFun p := poincareToWeyl p.1 + p.2 • weylD
  map_add' X Y := Prod.ext (Subtype.ext (by change (X.1 + Y.1) - (X.1 0 0 + Y.1 0 0) • weylD.1 = (X.1 - X.1 0 0 • weylD.1) + (Y.1 - Y.1 0 0 • weylD.1); module)) rfl
  map_smul' c X := Prod.ext (Subtype.ext (by change c • X.1 - (c * X.1 0 0) • weylD.1 = c • (X.1 - X.1 0 0 • weylD.1); module)) rfl
  left_inv X := Subtype.ext (by change (X.1 - X.1 0 0 • weylD.1) + X.1 0 0 • weylD.1 = X.1; abel)
  right_inv p := by
    have hp0 : p.1.1 0 0 = 0 := lorentz_zero_zero p.1.2.1
    have h00 : (poincareToWeyl p.1 + p.2 • weylD).1 0 0 = p.2 := by change p.1.1 0 0 + p.2 * weylD.1 0 0 = p.2; rw [hp0, show weylD.1 0 0 = 1 by simp [weylD, mkAffine5]]; ring
    exact Prod.ext (Subtype.ext (by change (p.1.1 + p.2 • weylD.1) - (poincareToWeyl p.1 + p.2 • weylD).1 0 0 • weylD.1 = p.1.1; rw [h00]; abel)) h00
/-- Exact dimension `dim_ℝ WeylDilatationAlg = 11` (10 Poincaré + 1 dilatation). -/
theorem finrank_weylDilatationAlg : Module.finrank ℝ WeylDilatationAlg = 11 := by
  have : FiniteDimensional ℝ LorentzAlg := lorentzEquivFin6.symm.finiteDimensional
  have : FiniteDimensional ℝ PoincareAlg := poincareEquivProd.symm.finiteDimensional
  rw [weylEquivProd.finrank_eq, Module.finrank_prod, finrank_poincareAlg, Module.finrank_self]
theorem weylD_bracket_lorentz (L : LorentzAlg) : ⁅weylD, poincareToWeyl (lorentzToPoincare L)⁆ = 0 := Subtype.ext (by
  change mkAffine5 1 0 * mkAffine5 L.1 0 - mkAffine5 L.1 0 * mkAffine5 1 0 = 0; rw [mkAffine5_comm]; simp [mkAffine5_zero])
theorem weylD_bracket_M (μ ν : Fin 4) : ⁅weylD, poincareToWeyl (poincareM μ ν)⁆ = 0 := weylD_bracket_lorentz (lorentzGen μ ν)
theorem weylD_bracket_vec (v : Fin 4 → ℝ) : ⁅weylD, poincareToWeyl (vecToPoincare v)⁆ = poincareToWeyl (vecToPoincare v) := Subtype.ext (by
  change mkAffine5 1 0 * mkAffine5 0 v - mkAffine5 0 v * mkAffine5 1 0 = mkAffine5 0 v; rw [mkAffine5_comm]; simp)
theorem weylD_bracket_P (μ : Fin 4) : ⁅weylD, poincareToWeyl (poincareP μ)⁆ = poincareToWeyl (poincareP μ) := weylD_bracket_vec (eVec μ)
/-- The 1D abelian dilatation subalgebra `ℝ · D ⊂ WeylDilatationAlg` (`dilChar D = 1 ≠ 0`). -/
def dilSubalg : LieSubalgebra ℝ WeylDilatationAlg :=
  { carrier := { X | ∃ c : ℝ, X = c • weylD }, zero_mem' := ⟨0, (zero_smul ℝ weylD).symm⟩,
    add_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by rw [ha, hb, add_smul]⟩,
    smul_mem' := fun c _ ⟨a, ha⟩ => ⟨c * a, by rw [ha, smul_smul]⟩,
    lie_mem' := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨0, by rw [ha, hb, smul_lie, lie_smul, lie_self]; simp⟩ }
lemma dilSubalg_comm_lorentz : ∀ X ∈ dilSubalg, ∀ L : LorentzAlg, ⁅X, poincareToWeyl (lorentzToPoincare L)⁆ = 0 := by rintro _ ⟨c, rfl⟩ L; rw [smul_lie, weylD_bracket_lorentz, smul_zero]
lemma dilSubalg_norm_trans : ∀ X ∈ dilSubalg, ∀ p ∈ translationIdeal, ∃ q ∈ translationIdeal, ⁅X, poincareToWeyl p⁆ = poincareToWeyl q := by
  rintro _ ⟨c, rfl⟩ p hp; obtain ⟨v, rfl⟩ := (mem_translationIdeal_iff p).mp hp
  exact ⟨vecToPoincare (c • v), vecToPoincare_mem_translationIdeal _, by rw [smul_lie, weylD_bracket_vec, map_smul, map_smul]⟩
theorem weylD_dilChar_eq_one :
    internalDilChar poincareToWeyl poincareToWeyl_injective dilSubalg dilSubalg_comm_lorentz dilSubalg_norm_trans ⟨weylD, ⟨1, (one_smul ℝ weylD).symm⟩⟩ = 1 := by
  have hact := internalDilChar_act_vec poincareToWeyl poincareToWeyl_injective dilSubalg dilSubalg_comm_lorentz dilSubalg_norm_trans ⟨weylD, ⟨1, (one_smul ℝ weylD).symm⟩⟩ (eVec 0)
  change ⁅weylD, poincareToWeyl (vecToPoincare (eVec 0))⁆ = _ at hact; rw [weylD_bracket_vec] at hact
  have hv : (1 : ℝ) • eVec 0 = internalDilChar poincareToWeyl poincareToWeyl_injective dilSubalg dilSubalg_comm_lorentz dilSubalg_norm_trans ⟨weylD, ⟨1, (one_smul ℝ weylD).symm⟩⟩ • eVec 0 :=
    trans_embed_inj poincareToWeyl poincareToWeyl_injective (by rw [one_smul, map_smul, map_smul, ← hact])
  simpa [eVec] using (congr_fun hv 0).symm
/-- `WeylDilatationAlg` is centerless, hence non-isomorphic to `PoincareAlg × ℝ`. -/
theorem weylDilatationAlg_center_eq_bot : LieAlgebra.center ℝ WeylDilatationAlg = ⊥ := by
  rw [eq_bot_iff]; intro X hX; rw [LieSubmodule.mem_bot]
  set Y := (weylEquivProd X).1; set c := (weylEquivProd X).2
  have hXeq : X = poincareToWeyl Y + c • weylD := (weylEquivProd.symm_apply_apply X).symm
  have hYeq := poincare_eq_lorentz_add_trans Y; set L := poincareToLorentz Y; set v := transOf5 Y.1
  have hDW (M : LorentzAlg) : ⁅poincareToWeyl (lorentzToPoincare M), weylD⁆ = 0 := by rw [← lie_skew, weylD_bracket_lorentz, neg_zero]
  have hL : L = 0 := by
    have hcent : L ∈ LieAlgebra.center ℝ LorentzAlg := fun M => by
      have h0 : ⁅poincareToWeyl (lorentzToPoincare M), X⁆ = 0 := hX _
      rw [hXeq, hYeq, map_add, lie_add, lie_add, lie_smul, hDW, smul_zero, add_zero, ← LieHom.map_lie poincareToWeyl,
        ← LieHom.map_lie poincareToWeyl, ← LieHom.map_lie lorentzToPoincare, poincare_bracket_lorentz_vec, ← map_add] at h0
      have hp0 : lorentzToPoincare ⁅M, L⁆ + vecToPoincare (M.1 *ᵥ v) = 0 := poincareToWeyl_injective (h0.trans (map_zero poincareToWeyl).symm)
      have h1 := congr_arg (fun Z => (poincareEquivProd Z).1) hp0; rw [map_add, map_zero] at h1; dsimp [lorentzToPoincare, vecToPoincare] at h1
      rw [poincareEquivProd.apply_symm_apply, poincareEquivProd.apply_symm_apply] at h1; simpa using h1
    rwa [lorentzAlg_center_eq_bot, LieSubmodule.mem_bot] at hcent
  have hv : v = 0 := by
    have hM (M : LorentzAlg) : M.1 *ᵥ v = 0 := by
      have h0 : ⁅poincareToWeyl (lorentzToPoincare M), X⁆ = 0 := hX _
      rw [hXeq, hYeq, hL, map_zero, zero_add, lie_add, lie_smul, hDW, smul_zero, add_zero, ← LieHom.map_lie, poincare_bracket_lorentz_vec] at h0
      exact trans_embed_inj poincareToWeyl poincareToWeyl_injective (h0.trans (by simp))
    have hK1 := hM lorentzK1; have hK2 := hM lorentzK2; have hK3 := hM lorentzK3
    rw [(lorentz_R_K_mulVec v).2.2.2.1] at hK1; rw [(lorentz_R_K_mulVec v).2.2.2.2.1] at hK2; rw [(lorentz_R_K_mulVec v).2.2.2.2.2] at hK3
    ext α; fin_cases α <;> first | simpa using congr_fun hK1 1 | simpa using congr_fun hK1 0 | simpa using congr_fun hK2 0 | simpa using congr_fun hK3 0
  have hc : c = 0 := by
    have h0 : ⁅poincareToWeyl (poincareP 0), X⁆ = 0 := hX _
    rw [hXeq, hYeq, hL, hv, map_zero, map_zero, zero_add, map_zero, zero_add, lie_smul, ← lie_skew, weylD_bracket_P, smul_neg, neg_eq_zero] at h0
    have h1 : c • eVec 0 = 0 := trans_embed_inj poincareToWeyl poincareToWeyl_injective (by rw [map_smul, map_smul, map_zero, map_zero]; exact h0)
    simpa [eVec] using congr_fun h1 0
  rw [hXeq, hYeq, hL, hv, hc]; simp
theorem weylDilatationAlg_not_direct_prod : IsEmpty (WeylDilatationAlg ≃ₗ⁅ℝ⁆ PoincareAlg × ℝ) := ⟨fun e => by
  have hmem : e.symm (0, (1 : ℝ)) ∈ LieAlgebra.center ℝ WeylDilatationAlg := fun X => by
    apply e.injective; change e ⁅X, e.symm (0, (1 : ℝ))⁆ = e 0; rw [e.map_lie, map_zero, e.apply_symm_apply]
    exact Prod.ext (lie_zero _) (by change ⁅(e X).2, (1 : ℝ)⁆ = 0; rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self])
  rw [weylDilatationAlg_center_eq_bot, LieSubmodule.mem_bot] at hmem
  have h1 := congr_arg (fun p : PoincareAlg × ℝ => p.2) (e.apply_symm_apply (0, (1 : ℝ)))
  rw [hmem, map_zero] at h1; exact one_ne_zero h1.symm⟩
/-- **Sharp Massive vs. Massless Dichotomy for Dilatations:** `minkDot (ad_D p) p = minkNormSq p`
fails at every non-null momentum (`massiveRep m`, `m ≠ 0`) while preserving `minkNormSq p = 0`. -/
theorem weyl_dilatation_massive_vs_massless :
    (∀ p : Momentum, minkNormSq p ≠ 0 → minkDot p p ≠ 0) ∧ (∀ m : ℝ, m ≠ 0 → minkDot (massiveRep m) (massiveRep m) ≠ 0) ∧
    (∀ p : Momentum, minkNormSq p = 0 → minkDot p p = 0) ∧ (∀ E : ℝ, minkDot (E • masslessRep) (E • masslessRep) = 0) :=
  ⟨fun _ hp => hp, fun m hm => by simp [minkDot, massiveRep, hm], fun _ hp => hp, fun E => by simp [minkDot, masslessRep]⟩

/-! ### Section 5: Master Summary Theorem -/

/-- **Master Summary (Algebraic Last Step of Coleman–Mandula):** Combines irreducibility and real
Schur's lemma for `so(1, 3)` on `ℝ^{1,3}`, simplicity and perfectness of `so(1, 3)`, the
dilatation-character and direct-sum theorems for Lorentz-invariant semisimple and massive internal
subalgebras, and the sharp 11-generator Weyl dilatation counterexample distinguishing massive and
massless spectra. -/
theorem direct_sum_of_lorentz_invariant_internal_master :
    LieModule.IsIrreducible ℝ LorentzAlg (Fin 4 → ℝ) ∧
    (∀ T : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ), (∀ X : LorentzAlg, ∀ v, T (X.1 *ᵥ v) = X.1 *ᵥ (T v)) → ∃ c : ℝ, T = c • LinearMap.id) ∧
    LieAlgebra.IsSimple ℝ LorentzAlg ∧ LieAlgebra.derivedSeries ℝ LorentzAlg 1 = ⊤ ∧ LieAlgebra.center ℝ LorentzAlg = ⊥ ∧
    (∀ (G : Type) [LieRing G] [LieAlgebra ℝ G] (ι_P : PoincareAlg →ₗ⁅ℝ⁆ G) (_ : Function.Injective ι_P) (G_int : LieSubalgebra ℝ G)
        (_ : ∀ X ∈ G_int, ∀ L : LorentzAlg, ⁅X, ι_P (lorentzToPoincare L)⁆ = 0)
        (_ : ∀ X ∈ G_int, ∀ p ∈ translationIdeal, ∃ q ∈ translationIdeal, ⁅X, ι_P p⁆ = ι_P q),
      (∃! dilChar : LieAlgebra.LieCharacter ℝ G_int, ∀ (X : G_int), ∀ p ∈ translationIdeal, ⁅(X : G), ι_P p⁆ = (dilChar X) • ι_P p) ∧
      (∀ (X : G_int), X ∈ LieAlgebra.derivedSeries ℝ G_int 1 → ∀ Y : PoincareAlg, ⁅(X : G), ι_P Y⁆ = 0) ∧
      (∀ (p : Momentum), minkNormSq p ≠ 0 →
        (∀ X ∈ G_int, ∃ w : Momentum, ⁅X, ι_P (vecToPoincare p)⁆ = ι_P (vecToPoincare w) ∧ minkDot w p = 0) →
        ι_P.range ⊓ G_int = ⊥ →
        (∀ X ∈ G_int, ∀ Y : PoincareAlg, ⁅X, ι_P Y⁆ = 0) ∧ Nonempty ((PoincareAlg × G_int) ≃ₗ⁅ℝ⁆ ↥(ι_P.range ⊔ G_int)))) ∧
    Module.finrank ℝ WeylDilatationAlg = 11 ∧ (∀ μ ν, ⁅weylD, poincareToWeyl (poincareM μ ν)⁆ = 0) ∧
    (∀ μ, ⁅weylD, poincareToWeyl (poincareP μ)⁆ = poincareToWeyl (poincareP μ)) ∧
    IsEmpty (WeylDilatationAlg ≃ₗ⁅ℝ⁆ PoincareAlg × ℝ) ∧
    ((∀ m : ℝ, m ≠ 0 → minkDot (massiveRep m) (massiveRep m) ≠ 0) ∧ (∀ E : ℝ, minkDot (E • masslessRep) (E • masslessRep) = 0)) :=
  ⟨lorentz_vec_isIrreducible, lorentz_intertwiner_eq_smul_id, lorentzAlg_isSimple, lorentzAlg_derivedSeries_one_eq_top,
    lorentzAlg_center_eq_bot,
    fun _ _ _ ι_P hι G_int hL hT => ⟨internal_acts_as_dilatation ι_P hι G_int hL hT,
      fun X hX => (lorentz_invariant_derived_commutes ι_P hι G_int hL hT X hX).2,
      fun p hp hm hd => let h := direct_sum_of_lorentz_invariant_massive ι_P hι G_int hL hT p hp hm hd; ⟨h.2.1, h.2.2⟩⟩,
    finrank_weylDilatationAlg, weylD_bracket_M, weylD_bracket_P, weylDilatationAlg_not_direct_prod,
    ⟨weyl_dilatation_massive_vs_massless.2.1, weyl_dilatation_massive_vs_massless.2.2.2⟩⟩

end
end EverythingIsALie.Spacetime.Symmetries