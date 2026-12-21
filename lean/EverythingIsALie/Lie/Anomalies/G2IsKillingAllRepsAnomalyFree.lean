/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic
import EverythingIsALie.Lie.Algebras.SO8TrialityAut
import EverythingIsALie.Lie.Anomalies.IsKillingWeylCubicBridge
import EverythingIsALie.Lie.Anomalies.UniversalWhiteheadIsKilling
import EverythingIsALie.Lie.Anomalies.UniversalCartan3Cocycle
import EverythingIsALie.Lie.Representations.BargmannCentralExtensions

/-!
# Exceptional Simple Lie Algebra `G₂ = g2InsideD4`: Root-Space Decomposition, `[IsKilling]`, `-1 ∈ W(G₂)`, Universal Cohomology, & Unconditional All-Rep Anomaly Freedom

1. **Concrete 2D Cartan + 12 Root Vectors (`§1`):** `g2H0, g2H1 ∈ g2InsideD4`, `12` root eigenvectors
   `g2RootVec : Fin 12 → g2InsideD4` (`6` long + `6` short, `3 : 1` squared-length ratio),
   `g2RootSpaceDecomp : RootSpaceDecomp g2InsideD4 (Fin 12)`, and `g2Basis`.
2. **Concrete `[LieAlgebra.IsKilling ℚ g2InsideD4]` & Splitting Cartan (`§2`):** exact `2 × 2` Cartan
   Killing Gram matrix `[[16, 8], [8, 16]]` (`det = 192 ≠ 0`), `g2InsideD4_isKilling`,
   `g2CartanLie_isCartanSubalgebra`, and `g2CartanLie_isTriangularizable`.
3. **Two Orthogonal `sl₂`-Triples → `-1 ∈ W(G₂)` (`§3`):** `g2InsideD4_neg_one_in_weylGroup` via
   long-root `(H₀ - H₁, E₂, E₃)` and perpendicular short-root `(H₀ + H₁, E₁₀, E₁₃)` triples.
4. **Headline Unconditional `G₂` Theorems (`§4`):** `g2_all_fin_dim_reps_anomaly_free`,
   `g2_all_fin_dim_reps_odd_cartan_trace_zero`, `g2_universal_cohomology_and_structure`
   (trivial center, `[G₂, G₂] = G₂`, Whitehead `H¹ = H² = 0`, Bargmann `H²(G₂, ℚ) = 0`, Cartan
   3-cocycle `H³(G₂, ℚ) ≠ 0` with `casimirPairing3 = 14`), `g2_octonion_8d_fixes_unit_line`
   (`8 = 1 ⊕ 7`), `g2_octonion_8d_rep_anomaly_free`, and `g2_adjoint_14d_rep_anomaly_free`.
-/

namespace EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Algebras
open scoped Matrix
open LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Concrete 2D Cartan, 12 Root Vectors (`6` Long + `6` Short), & `RootSpaceDecomp` of `G₂` -/
section G2RootSpaceDecomposition

instance g2InsideD4_nontrivial : Nontrivial g2InsideD4 :=
  ⟨⟨g2EquivFin14.symm (Pi.single 0 1), 0, fun h => by
    have h0 := congrArg (fun X => g2EquivFin14 X 0) h; simp at h0⟩⟩

/-- The `14` canonical basis generators of `G₂ = g2InsideD4` via `g2EquivFin14.symm`. -/
def g2Gen (k : Fin 14) : g2InsideD4 := g2EquivFin14.symm (Pi.single k 1)
/-- First diagonal Cartan generator `H₀ = diag(1, 1, 0, 0; -1, -1, 0, 0) ∈ g2InsideD4`. -/
def g2H0 : g2InsideD4 := g2Gen 0
/-- Second diagonal Cartan generator `H₁ = diag(1, 0, 1, 0; -1, 0, -1, 0) ∈ g2InsideD4`. -/
def g2H1 : g2InsideD4 := g2Gen 1
/-- The `12` root eigenvectors of `G₂` (`0..5` long roots, `6..11` short roots). -/
def g2RootVec (k : Fin 12) : g2InsideD4 := g2Gen ⟨k.1 + 2, by omega⟩
/-- The 2-dimensional diagonal Cartan submodule `𝔥 = span_ℚ {g2H0, g2H1} ⊂ g2InsideD4`. -/
def g2Cartan : Submodule ℚ g2InsideD4 := Submodule.span ℚ {g2H0, g2H1}

/-- Exact `(α(H₀), α(H₁))` root coordinates for the `12` roots of `G₂` (`0..5` long, `6..11` short). -/
def g2RootCoeff : Fin 12 → ℚ × ℚ
  | 0  => (1, -1)  | 1  => (-1, 1)  | 2  => (2, 1)   | 3  => (1, 2)
  | 4  => (-2, -1) | 5  => (-1, -2) | 6  => (0, 1)   | 7  => (1, 0)
  | 8  => (1, 1)   | 9  => (0, -1)  | 10 => (-1, 0)  | 11 => (-1, -1)

/-- The `12` `ℚ`-linear root functionals `g2Root k : g2Cartan →ₗ[ℚ] ℚ`. -/
def g2Root (k : Fin 12) : g2Cartan →ₗ[ℚ] ℚ where
  toFun h := (g2RootCoeff k).1 * g2EquivFin14 h.1 0 + (g2RootCoeff k).2 * g2EquivFin14 h.1 1
  map_add' x y := by simp only [Submodule.coe_add, map_add, Pi.add_apply]; ring
  map_smul' c x := by simp only [SetLike.val_smul, map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

private def g2CoordIdx : Fin 14 → (Fin 4 ⊕ Fin 4) × (Fin 4 ⊕ Fin 4)
  | 0  => (Sum.inl 1, Sum.inl 1) | 1  => (Sum.inl 2, Sum.inl 2)
  | 2  => (Sum.inl 1, Sum.inl 2) | 3  => (Sum.inl 2, Sum.inl 1)
  | 4  => (Sum.inl 0, Sum.inr 1) | 5  => (Sum.inl 0, Sum.inr 2)
  | 6  => (Sum.inr 0, Sum.inl 1) | 7  => (Sum.inr 0, Sum.inl 2)
  | 8  => (Sum.inl 0, Sum.inl 1) | 9  => (Sum.inl 0, Sum.inl 2)
  | 10 => (Sum.inl 0, Sum.inl 3) | 11 => (Sum.inl 1, Sum.inl 0)
  | 12 => (Sum.inl 2, Sum.inl 0) | 13 => (Sum.inl 3, Sum.inl 0)

private lemma g2Coords_eq_entry (X : g2InsideD4) (m : Fin 14) :
    g2EquivFin14 X m = X.val.val (g2CoordIdx m).1 (g2CoordIdx m).2 := by fin_cases m <;> rfl

private lemma g2EquivFin14_gen (k m : Fin 14) :
    g2EquivFin14 (g2Gen k) m = if m = k then 1 else 0 := by simp [g2Gen, Pi.single_apply]

private def g2MatA (v : Fin 14 → ℚ) : Matrix (Fin 4) (Fin 4) ℚ
  | 0, 0 => v 0 + v 1 | 0, 1 => v 8   | 0, 2 => v 9  | 0, 3 => v 10
  | 1, 0 => v 11      | 1, 1 => v 0   | 1, 2 => v 2  | 1, 3 => -v 9
  | 2, 0 => v 12      | 2, 1 => v 3   | 2, 2 => v 1  | 2, 3 => v 8
  | 3, 0 => v 13      | 3, 1 => -v 12 | 3, 2 => v 11 | 3, 3 => 0
private def g2MatB (v : Fin 14 → ℚ) : Fin 6 → ℚ
  | 0 => v 4 | 1 => v 5 | 2 => v 10 | 3 => v 10 | 4 => -v 9 | 5 => v 8
private def g2MatC (v : Fin 14 → ℚ) : Fin 6 → ℚ
  | 0 => v 6 | 1 => v 7 | 2 => -v 13 | 3 => -v 13 | 4 => v 12 | 5 => -v 11
private def g2Mat (v : Fin 14 → ℚ) : Matrix (Fin 4 ⊕ Fin 4) (Fin 4 ⊕ Fin 4) ℚ :=
  Matrix.fromBlocks (g2MatA v) (skew4 (g2MatB v)) (skew4 (g2MatC v)) (-(g2MatA v)ᵀ)
private lemma g2ParamMat_eq_g2Mat (v : Fin 14 → ℚ) : g2ParamMat v = g2Mat v := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> rfl
private def g2E (k : ℕ) (m : Fin 14) : ℚ := if m.1 = k then 1 else 0
private lemma g2Gen_val (k : Fin 14) : (g2Gen k).val.val = g2Mat (g2E k.1) := by
  change g2ParamMat (Pi.single k 1) = g2Mat (g2E k.1)
  rw [g2ParamMat_eq_g2Mat]; congr 1; funext m; simp [g2E, Pi.single_apply, Fin.ext_iff]
private lemma sum_fin12 (f : Fin 12 → ℚ) :
    ∑ k : Fin 12, f k = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 := by
  simp [Fin.sum_univ_succ]; ring
private def g2DiagVec (a b : ℚ) : Fin 4 ⊕ Fin 4 → ℚ := Sum.elim ![a + b, a, b, 0] ![-(a + b), -a, -b, 0]
private lemma g2H0_val : g2H0.val.val = Matrix.diagonal (g2DiagVec 1 0) := by
  rw [g2H0, g2Gen_val]; ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [g2Mat, g2MatA, g2MatB, g2MatC, skew4, g2DiagVec, g2E]
private lemma g2H1_val : g2H1.val.val = Matrix.diagonal (g2DiagVec 0 1) := by
  rw [g2H1, g2Gen_val]; ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [g2Mat, g2MatA, g2MatB, g2MatC, skew4, g2DiagVec, g2E]

private lemma g2Cartan_lincomb_val (a b : ℚ) :
    (a • g2H0 + b • g2H1).val.val = Matrix.diagonal (g2DiagVec a b) := by
  change a • g2H0.val.val + b • g2H1.val.val = _; rw [g2H0_val, g2H1_val]
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> (simp [Matrix.diagonal, g2DiagVec]; try ring)

private lemma mem_g2Cartan_iff (h : g2InsideD4) :
    h ∈ g2Cartan ↔ ∃ a b : ℚ, h = a • g2H0 + b • g2H1 := by
  constructor
  · intro hh; refine Submodule.span_induction ?_ ⟨0, 0, by simp⟩ ?_ ?_ hh
    · rintro _ (rfl | rfl); exacts [⟨1, 0, by simp⟩, ⟨0, 1, by simp⟩]
    · rintro _ _ _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩; exact ⟨a₁ + a₂, b₁ + b₂, by module⟩
    · rintro c _ _ ⟨a, b, rfl⟩; exact ⟨c * a, c * b, by module⟩
  · rintro ⟨a, b, rfl⟩
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

private lemma g2Cartan_bracket_entry (a b : ℚ) (X : g2InsideD4) (x y : Fin 4 ⊕ Fin 4) :
    ⁅a • g2H0 + b • g2H1, X⁆.val.val x y = (g2DiagVec a b x - g2DiagVec a b y) * X.val.val x y := by
  change ((a • g2H0 + b • g2H1).val.val * X.val.val - X.val.val * (a • g2H0 + b • g2H1).val.val) x y = _
  rw [g2Cartan_lincomb_val, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring

private lemma g2Cartan_abelian (h₁ h₂ : g2Cartan) : ⁅(h₁ : g2InsideD4), (h₂ : g2InsideD4)⁆ = 0 := by
  obtain ⟨a₁, b₁, heq₁⟩ := (mem_g2Cartan_iff h₁.1).mp h₁.2
  obtain ⟨a₂, b₂, heq₂⟩ := (mem_g2Cartan_iff h₂.1).mp h₂.2
  apply Subtype.ext; apply Subtype.ext; ext x y
  rw [heq₁, heq₂, g2Cartan_bracket_entry, g2Cartan_lincomb_val]
  by_cases hxy : x = y <;> simp [Matrix.diagonal, hxy]

private lemma g2Root_lincomb (k : Fin 12) (a b : ℚ) (hab : a • g2H0 + b • g2H1 ∈ g2Cartan) :
    g2Root k ⟨a • g2H0 + b • g2H1, hab⟩ = (g2RootCoeff k).1 * a + (g2RootCoeff k).2 * b := by
  simp only [g2Root, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, g2H0, g2H1, g2EquivFin14_gen]; norm_num

private lemma g2DiagVec_diff_coord (a b : ℚ) (k : Fin 12) :
    g2DiagVec a b (g2CoordIdx ⟨k.1 + 2, by omega⟩).1 - g2DiagVec a b (g2CoordIdx ⟨k.1 + 2, by omega⟩).2 =
      (g2RootCoeff k).1 * a + (g2RootCoeff k).2 * b := by
  fin_cases k <;> simp [g2CoordIdx, g2DiagVec, g2RootCoeff] <;> ring

/-- Exact root-eigenvector equation `⁅h, g2RootVec k⁆ = g2Root k h • g2RootVec k` for all `k : Fin 12`. -/
theorem g2RootVec_isRootVec (k : Fin 12) : IsRootVec g2Cartan (g2Root k) (g2RootVec k) := by
  intro h; obtain ⟨a, b, heq⟩ := (mem_g2Cartan_iff h.1).mp h.2
  have hsub : h = ⟨a • g2H0 + b • g2H1, heq ▸ h.2⟩ := Subtype.ext heq
  rw [hsub, g2Root_lincomb]; apply g2EquivFin14.injective; funext m
  rw [map_smul, Pi.smul_apply, smul_eq_mul, g2Coords_eq_entry, g2Cartan_bracket_entry, ← g2Coords_eq_entry]
  simp only [g2RootVec, g2EquivFin14_gen]
  by_cases hm : m = ⟨k.1 + 2, by omega⟩
  · subst hm; simp [g2DiagVec_diff_coord]
  · simp [hm]

/-- Canonical decomposition of every `z : g2InsideD4` into Cartan plus the `12` root vectors. -/
theorem g2_decomp (z : g2InsideD4) :
    z = (g2EquivFin14 z 0 • g2H0 + g2EquivFin14 z 1 • g2H1) +
      ∑ k : Fin 12, g2EquivFin14 z ⟨k.1 + 2, by omega⟩ • g2RootVec k := by
  apply g2EquivFin14.injective; funext m
  simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    g2H0, g2H1, g2RootVec, g2EquivFin14_gen]
  fin_cases m <;> simp [sum_fin12]

/-- Regular Cartan witness `3 H₀ + H₁ ∈ g2Cartan` where all `12` roots of `G₂` are nonzero. -/
def g2HReg : g2Cartan := ⟨(3 : ℚ) • g2H0 + (1 : ℚ) • g2H1, (mem_g2Cartan_iff _).mpr ⟨3, 1, rfl⟩⟩

theorem g2Root_reg_ne_zero (k : Fin 12) : g2Root k g2HReg ≠ 0 := by
  rw [g2HReg, g2Root_lincomb]; fin_cases k <;> norm_num [g2RootCoeff]

/-- **Concrete `RootSpaceDecomp g2InsideD4 (Fin 12)`** for the exceptional 14D Lie algebra `G₂`. -/
def g2RootSpaceDecomp : RootSpaceDecomp g2InsideD4 (Fin 12) where
  H := g2Cartan; H_abelian := g2Cartan_abelian; vec := g2RootVec; root := g2Root; isRootVec := g2RootVec_isRootVec
  root_ne_zero k hz := g2Root_reg_ne_zero k (by simpa using LinearMap.congr_fun hz g2HReg)
  zero_weight_mem_H z hz := by
    have hdec := g2_decomp z
    have hHmem : g2EquivFin14 z 0 • g2H0 + g2EquivFin14 z 1 • g2H1 ∈ g2Cartan :=
      (mem_g2Cartan_iff _).mpr ⟨g2EquivFin14 z 0, g2EquivFin14 z 1, rfl⟩
    have hsum0 : ∑ k : Fin 12, (g2EquivFin14 z ⟨k.1 + 2, by omega⟩ * g2Root k g2HReg) • g2RootVec k = 0 := by
      have h0 := hz g2HReg; conv_lhs at h0 => rw [hdec]
      rw [lie_add, g2Cartan_abelian g2HReg ⟨_, hHmem⟩, zero_add, lie_sum] at h0
      rw [← h0]; refine Finset.sum_congr rfl fun k _ => by rw [lie_smul, g2RootVec_isRootVec k g2HReg, smul_smul]
    have hc : ∀ j : Fin 12, g2EquivFin14 z ⟨j.1 + 2, by omega⟩ = 0 := fun j => by
      have hp := congrArg (fun X => g2EquivFin14 X ⟨j.1 + 2, by omega⟩) hsum0
      simp only [map_sum, map_smul, map_zero, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
        smul_eq_mul, g2RootVec, g2EquivFin14_gen] at hp
      have hfilt : (∑ k : Fin 12, g2EquivFin14 z ⟨k.1 + 2, by omega⟩ * g2Root k g2HReg *
          if (⟨j.1 + 2, by omega⟩ : Fin 14) = ⟨k.1 + 2, by omega⟩ then (1 : ℚ) else 0) =
          g2EquivFin14 z ⟨j.1 + 2, by omega⟩ * g2Root j g2HReg := by
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj; have hne : (⟨j.1 + 2, by omega⟩ : Fin 14) ≠ ⟨k.1 + 2, by omega⟩ :=
            fun h => hkj (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          simp [hne]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      rw [hfilt] at hp; exact (mul_eq_zero.mp hp).resolve_right (g2Root_reg_ne_zero j)
    rw [hdec]; simpa [hc] using hHmem
  span_eq_top := by
    rw [eq_top_iff]; intro z _; rw [g2_decomp z]
    exact Submodule.add_mem_sup ((mem_g2Cartan_iff _).mpr ⟨g2EquivFin14 z 0, g2EquivFin14 z 1, rfl⟩)
      (Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))

/-- Index equivalence `Fin 2 ⊕ Fin 12 ≃ Fin 14` separating the 2 Cartan generators from the 12 roots. -/
def g2IdxEquiv : Fin 2 ⊕ Fin 12 ≃ Fin 14 where
  toFun | Sum.inl i => ⟨i.1, by omega⟩ | Sum.inr k => ⟨k.1 + 2, by omega⟩
  invFun m := if h : m.1 < 2 then Sum.inl ⟨m.1, h⟩ else Sum.inr ⟨m.1 - 2, by omega⟩
  left_inv x := by
    rcases x with i | k
    · simp [i.2]
    · have h : ¬ k.1 + 2 < 2 := by omega
      simp [h]
  right_inv m := by
    by_cases h : m.1 < 2
    · simp [h]
    · simp only [h, ↓reduceDIte]; ext; dsimp; omega

/-- **Exact Root-Space Basis** `g2Basis : Module.Basis (Fin 2 ⊕ Fin 12) ℚ g2InsideD4`. -/
noncomputable def g2Basis : Module.Basis (Fin 2 ⊕ Fin 12) ℚ g2InsideD4 :=
  ((Pi.basisFun ℚ (Fin 14)).map g2EquivFin14.symm).reindex g2IdxEquiv.symm

lemma g2Basis_inl_zero : g2Basis (Sum.inl 0) = g2H0 := by simp [g2Basis, g2IdxEquiv, g2H0, g2Gen]
lemma g2Basis_inl_one : g2Basis (Sum.inl 1) = g2H1 := by simp [g2Basis, g2IdxEquiv, g2H1, g2Gen]
lemma g2Basis_inr (k : Fin 12) : g2Basis (Sum.inr k) = g2RootVec k := by simp [g2Basis, g2IdxEquiv, g2RootVec, g2Gen]

end G2RootSpaceDecomposition

/-! ### 2. Concrete `[LieAlgebra.IsKilling ℚ g2InsideD4]`, Splitting Cartan, & `3 : 1` Root Lengths -/

section G2IsKillingAndCartan

/-- Opposite-root involution `α ↦ -α` on `Fin 12`. -/
def g2Pair : Fin 12 → Fin 12
  | 0 => 1 | 1 => 0 | 2 => 4 | 3 => 5 | 4 => 2 | 5 => 3
  | 6 => 9 | 7 => 10 | 8 => 11 | 9 => 6 | 10 => 7 | 11 => 8

private lemma g2Pair_root (k : Fin 12) : g2Root (g2Pair k) = -g2Root k := by
  ext h; simp only [g2Root, LinearMap.neg_apply, LinearMap.coe_mk, AddHom.coe_mk]
  fin_cases k <;> simp [g2Pair, g2RootCoeff] <;> ring

private lemma g2Root_injective : Function.Injective g2Root := by
  intro j k hjk
  have h0 := LinearMap.congr_fun hjk ⟨g2H0, Submodule.subset_span (by simp)⟩
  have h1 := LinearMap.congr_fun hjk ⟨g2H1, Submodule.subset_span (by simp)⟩
  have h0' : (g2RootCoeff j).1 = (g2RootCoeff k).1 := by simpa [g2Root, g2H0, g2Gen] using h0
  have h1' : (g2RootCoeff j).2 = (g2RootCoeff k).2 := by simpa [g2Root, g2H1, g2Gen] using h1
  fin_cases j <;> fin_cases k <;> (try rfl) <;> simp [g2RootCoeff] at h0' h1' <;> exfalso <;> linarith

private lemma g2Basis_inl_mem (i : Fin 2) : g2Basis (Sum.inl i) ∈ g2Cartan := by
  fin_cases i
  · change g2Basis (Sum.inl 0) ∈ g2Cartan; rw [g2Basis_inl_zero]; exact Submodule.subset_span (by simp)
  · change g2Basis (Sum.inl 1) ∈ g2Cartan; rw [g2Basis_inl_one]; exact Submodule.subset_span (by simp)

private lemma killingForm_cartan_of_rootBasis {L : Type*} [LieRing L] [LieAlgebra ℚ L] {r n : ℕ}
    (D : RootSpaceDecomp L (Fin n)) (b : Module.Basis (Fin r ⊕ Fin n) ℚ L)
    (hbH : ∀ i, b (Sum.inl i) ∈ D.H) (hbV : ∀ k, b (Sum.inr k) = D.vec k) (h₁ h₂ : D.H) :
    killingForm ℚ L (h₁ : L) (h₂ : L) = ∑ k : Fin n, D.root k h₁ * D.root k h₂ := by
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℚ b, Matrix.trace, Fintype.sum_sum_type]
  have hL : ∑ i : Fin r, Matrix.diag (LinearMap.toMatrix b b (LieAlgebra.ad ℚ L h₁ ∘ₗ LieAlgebra.ad ℚ L h₂)) (Sum.inl i) = 0 :=
    Finset.sum_eq_zero fun i _ => by simp [Matrix.diag_apply, LinearMap.toMatrix_apply, D.H_abelian h₂ ⟨_, hbH i⟩]
  rw [hL, zero_add]; refine Finset.sum_congr rfl fun k _ => ?_
  have hact : (LieAlgebra.ad ℚ L h₁ ∘ₗ LieAlgebra.ad ℚ L h₂) (b (Sum.inr k)) = (D.root k h₁ * D.root k h₂) • b (Sum.inr k) := by
    change ⁅(h₁ : L), ⁅(h₂ : L), b (Sum.inr k)⁆⁆ = _; rw [hbV k, D.isRootVec k h₂, lie_smul, D.isRootVec k h₁, smul_smul, mul_comm]
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hact, map_smul, b.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]

private lemma g2_killingForm_cartan (h₁ h₂ : g2Cartan) :
    killingForm ℚ g2InsideD4 (h₁ : g2InsideD4) (h₂ : g2InsideD4) = ∑ k : Fin 12, g2Root k h₁ * g2Root k h₂ :=
  killingForm_cartan_of_rootBasis g2RootSpaceDecomp g2Basis g2Basis_inl_mem g2Basis_inr h₁ h₂

/-- Exact `2 × 2` Cartan Killing Gram matrix `G = [[16, 8], [8, 16]]` (`det = 192 ≠ 0`) on `G₂`. -/
theorem g2_killingForm_cartan_gram :
    killingForm ℚ g2InsideD4 g2H0 g2H0 = 16 ∧
    killingForm ℚ g2InsideD4 g2H0 g2H1 = 8 ∧
    killingForm ℚ g2InsideD4 g2H1 g2H1 = 16 := by
  have h0m : g2H0 ∈ g2Cartan := Submodule.subset_span (by simp)
  have h1m : g2H1 ∈ g2Cartan := Submodule.subset_span (by simp)
  have hev0 : ∀ k : Fin 12, g2Root k ⟨g2H0, h0m⟩ = (g2RootCoeff k).1 := fun k => by simp [g2Root, g2H0, g2Gen]
  have hev1 : ∀ k : Fin 12, g2Root k ⟨g2H1, h1m⟩ = (g2RootCoeff k).2 := fun k => by simp [g2Root, g2H1, g2Gen]
  refine ⟨?_, ?_, ?_⟩
  · change killingForm ℚ g2InsideD4 (⟨g2H0, h0m⟩ : g2Cartan) (⟨g2H0, h0m⟩ : g2Cartan) = 16
    rw [g2_killingForm_cartan, sum_fin12]; simp only [hev0, g2RootCoeff]; norm_num
  · change killingForm ℚ g2InsideD4 (⟨g2H0, h0m⟩ : g2Cartan) (⟨g2H1, h1m⟩ : g2Cartan) = 8
    rw [g2_killingForm_cartan, sum_fin12]; simp only [hev0, hev1, g2RootCoeff]; norm_num
  · change killingForm ℚ g2InsideD4 (⟨g2H1, h1m⟩ : g2Cartan) (⟨g2H1, h1m⟩ : g2Cartan) = 16
    rw [g2_killingForm_cartan, sum_fin12]; simp only [hev1, g2RootCoeff]; norm_num

private def g2MatF (v : Fin 14 → ℚ) : Fin 4 ⊕ Fin 4 → Fin 4 ⊕ Fin 4 → ℚ
  | Sum.inl i, Sum.inl j => g2MatA v i j      | Sum.inl i, Sum.inr j => skew4 (g2MatB v) i j
  | Sum.inr i, Sum.inl j => skew4 (g2MatC v) i j | Sum.inr i, Sum.inr j => -g2MatA v j i

private lemma g2Mat_eq_g2MatF (v : Fin 14 → ℚ) (x y : Fin 4 ⊕ Fin 4) : g2Mat v x y = g2MatF v x y := by
  rcases x with i | i <;> rcases y with j | j <;> rfl

private def g2CommAt (k₁ k₂ : ℕ) (m : Fin 14) : ℚ :=
  let A := g2MatF (g2E k₁); let B := g2MatF (g2E k₂)
  let p := (g2CoordIdx m).1; let q := (g2CoordIdx m).2
  ((A p (Sum.inl 0) * B (Sum.inl 0) q + A p (Sum.inl 1) * B (Sum.inl 1) q +
    A p (Sum.inl 2) * B (Sum.inl 2) q + A p (Sum.inl 3) * B (Sum.inl 3) q) +
   (A p (Sum.inr 0) * B (Sum.inr 0) q + A p (Sum.inr 1) * B (Sum.inr 1) q +
    A p (Sum.inr 2) * B (Sum.inr 2) q + A p (Sum.inr 3) * B (Sum.inr 3) q)) -
  ((B p (Sum.inl 0) * A (Sum.inl 0) q + B p (Sum.inl 1) * A (Sum.inl 1) q +
    B p (Sum.inl 2) * A (Sum.inl 2) q + B p (Sum.inl 3) * A (Sum.inl 3) q) +
   (B p (Sum.inr 0) * A (Sum.inr 0) q + B p (Sum.inr 1) * A (Sum.inr 1) q +
    B p (Sum.inr 2) * A (Sum.inr 2) q + B p (Sum.inr 3) * A (Sum.inr 3) q))

private lemma g2_root_bracket_of_comm (a b : Fin 12) (c0 c1 : ℚ)
    (h : ∀ m : Fin 14, g2CommAt (a.1 + 2) (b.1 + 2) m = if m.1 = 0 then c0 else if m.1 = 1 then c1 else 0) :
    ⁅g2RootVec a, g2RootVec b⁆ = c0 • g2H0 + c1 • g2H1 := by
  apply g2EquivFin14.injective; funext m; rw [g2Coords_eq_entry]
  change ((g2RootVec a).val.val * (g2RootVec b).val.val - (g2RootVec b).val.val * (g2RootVec a).val.val)
    (g2CoordIdx m).1 (g2CoordIdx m).2 = _
  rw [g2RootVec, g2RootVec, g2Gen_val, g2Gen_val, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp_rw [Fin.sum_univ_four, g2Mat_eq_g2MatF]
  trans g2CommAt (a.1 + 2) (b.1 + 2) m
  · unfold g2CommAt; ring
  · rw [h m]
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, g2H0, g2H1, g2EquivFin14_gen]
    fin_cases m <;> norm_num

private lemma g2_br01 : ⁅g2RootVec 0, g2RootVec 1⁆ = (1 : ℚ) • g2H0 + (-1 : ℚ) • g2H1 :=
  g2_root_bracket_of_comm 0 1 1 (-1) fun m => by fin_cases m <;> (simp only [g2CommAt, g2CoordIdx, g2MatF, g2MatA, g2MatB, g2MatC, skew4, g2E]; norm_num)
private lemma g2_br24 : ⁅g2RootVec 2, g2RootVec 4⁆ = (-1 : ℚ) • g2H0 + (0 : ℚ) • g2H1 :=
  g2_root_bracket_of_comm 2 4 (-1) 0 fun m => by fin_cases m <;> (simp only [g2CommAt, g2CoordIdx, g2MatF, g2MatA, g2MatB, g2MatC, skew4, g2E]; norm_num)
private lemma g2_br35 : ⁅g2RootVec 3, g2RootVec 5⁆ = (0 : ℚ) • g2H0 + (-1 : ℚ) • g2H1 :=
  g2_root_bracket_of_comm 3 5 0 (-1) fun m => by fin_cases m <;> (simp only [g2CommAt, g2CoordIdx, g2MatF, g2MatA, g2MatB, g2MatC, skew4, g2E]; norm_num)
private lemma g2_br69 : ⁅g2RootVec 6, g2RootVec 9⁆ = (-1 : ℚ) • g2H0 + (2 : ℚ) • g2H1 :=
  g2_root_bracket_of_comm 6 9 (-1) 2 fun m => by fin_cases m <;> (simp only [g2CommAt, g2CoordIdx, g2MatF, g2MatA, g2MatB, g2MatC, skew4, g2E]; norm_num)
private lemma g2_br710 : ⁅g2RootVec 7, g2RootVec 10⁆ = (2 : ℚ) • g2H0 + (-1 : ℚ) • g2H1 :=
  g2_root_bracket_of_comm 7 10 2 (-1) fun m => by fin_cases m <;> (simp only [g2CommAt, g2CoordIdx, g2MatF, g2MatA, g2MatB, g2MatC, skew4, g2E]; norm_num)
private lemma g2_br811 : ⁅g2RootVec 8, g2RootVec 11⁆ = (1 : ℚ) • g2H0 + (1 : ℚ) • g2H1 :=
  g2_root_bracket_of_comm 8 11 1 1 fun m => by fin_cases m <;> (simp only [g2CommAt, g2CoordIdx, g2MatF, g2MatA, g2MatB, g2MatC, skew4, g2E]; norm_num)

/-- **Mathlib `[LieAlgebra.IsKilling ℚ g2InsideD4]` (`G₂`):** First exceptional simple Lie algebra
proved `[LieAlgebra.IsKilling]` directly inside Mathlib's `LieAlgebra` hierarchy! -/
instance g2InsideD4_isKilling : LieAlgebra.IsKilling ℚ g2InsideD4 := by
  have h0m : g2H0 ∈ g2Cartan := Submodule.subset_span (by simp)
  have h1m : g2H1 ∈ g2Cartan := Submodule.subset_span (by simp)
  obtain ⟨hK00, hK01, hK11⟩ := g2_killingForm_cartan_gram
  have hK10 : killingForm ℚ g2InsideD4 g2H1 g2H0 = 8 := by rw [killingForm_symm]; exact hK01
  have hS00 : ∑ k : Fin 12, g2Root k ⟨g2H0, h0m⟩ * g2Root k ⟨g2H0, h0m⟩ = 16 := (g2_killingForm_cartan _ _).symm.trans hK00
  have hS01 : ∑ k : Fin 12, g2Root k ⟨g2H0, h0m⟩ * g2Root k ⟨g2H1, h1m⟩ = 8 := (g2_killingForm_cartan _ _).symm.trans hK01
  have hS10 : ∑ k : Fin 12, g2Root k ⟨g2H1, h1m⟩ * g2Root k ⟨g2H0, h0m⟩ = 8 := (g2_killingForm_cartan _ _).symm.trans hK10
  have hS11 : ∑ k : Fin 12, g2Root k ⟨g2H1, h1m⟩ * g2Root k ⟨g2H1, h1m⟩ = 16 := (g2_killingForm_cartan _ _).symm.trans hK11
  have flip : ∀ {a b : g2InsideD4}, (∃ h : g2Cartan, killingForm ℚ g2InsideD4 (h : g2InsideD4) ⁅a, b⁆ ≠ 0) →
      ∃ h : g2Cartan, killingForm ℚ g2InsideD4 (h : g2InsideD4) ⁅b, a⁆ ≠ 0 :=
    fun ⟨h, hh⟩ => ⟨h, by rw [← lie_skew, map_neg]; exact neg_ne_zero.mpr hh⟩
  have hp01 : ∃ h : g2Cartan, killingForm ℚ g2InsideD4 (h : g2InsideD4) ⁅g2RootVec 0, g2RootVec 1⁆ ≠ 0 :=
    ⟨⟨g2H0, h0m⟩, by change killingForm ℚ _ g2H0 ⁅g2RootVec 0, g2RootVec 1⁆ ≠ 0; rw [g2_br01, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hK00, hK01]; norm_num⟩
  have hp24 : ∃ h : g2Cartan, killingForm ℚ g2InsideD4 (h : g2InsideD4) ⁅g2RootVec 2, g2RootVec 4⁆ ≠ 0 :=
    ⟨⟨g2H0, h0m⟩, by change killingForm ℚ _ g2H0 ⁅g2RootVec 2, g2RootVec 4⁆ ≠ 0; rw [g2_br24, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hK00, hK01]; norm_num⟩
  have hp35 : ∃ h : g2Cartan, killingForm ℚ g2InsideD4 (h : g2InsideD4) ⁅g2RootVec 3, g2RootVec 5⁆ ≠ 0 :=
    ⟨⟨g2H1, h1m⟩, by change killingForm ℚ _ g2H1 ⁅g2RootVec 3, g2RootVec 5⁆ ≠ 0; rw [g2_br35, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hK10, hK11]; norm_num⟩
  have hp69 : ∃ h : g2Cartan, killingForm ℚ g2InsideD4 (h : g2InsideD4) ⁅g2RootVec 6, g2RootVec 9⁆ ≠ 0 :=
    ⟨⟨g2H1, h1m⟩, by change killingForm ℚ _ g2H1 ⁅g2RootVec 6, g2RootVec 9⁆ ≠ 0; rw [g2_br69, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hK10, hK11]; norm_num⟩
  have hp710 : ∃ h : g2Cartan, killingForm ℚ g2InsideD4 (h : g2InsideD4) ⁅g2RootVec 7, g2RootVec 10⁆ ≠ 0 :=
    ⟨⟨g2H0, h0m⟩, by change killingForm ℚ _ g2H0 ⁅g2RootVec 7, g2RootVec 10⁆ ≠ 0; rw [g2_br710, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hK00, hK01]; norm_num⟩
  have hp811 : ∃ h : g2Cartan, killingForm ℚ g2InsideD4 (h : g2InsideD4) ⁅g2RootVec 8, g2RootVec 11⁆ ≠ 0 :=
    ⟨⟨g2H0, h0m⟩, by change killingForm ℚ _ g2H0 ⁅g2RootVec 8, g2RootVec 11⁆ ≠ 0; rw [g2_br811, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hK00, hK01]; norm_num⟩
  refine isKilling_of_rootBasis g2RootSpaceDecomp g2Basis g2Basis_inl_mem g2Basis_inr g2Pair g2Pair_root g2Root_injective (fun c hc j => ?_) ?_
  · have e0 := hc 0; have e1 := hc 1
    simp only [Fin.sum_univ_two, g2Basis_inl_zero, g2Basis_inl_one] at e0 e1
    change c 0 * (∑ k : Fin 12, g2Root k ⟨g2H0, h0m⟩ * g2Root k ⟨g2H0, h0m⟩) +
        c 1 * (∑ k : Fin 12, g2Root k ⟨g2H1, h1m⟩ * g2Root k ⟨g2H0, h0m⟩) = 0 at e0
    change c 0 * (∑ k : Fin 12, g2Root k ⟨g2H0, h0m⟩ * g2Root k ⟨g2H1, h1m⟩) +
        c 1 * (∑ k : Fin 12, g2Root k ⟨g2H1, h1m⟩ * g2Root k ⟨g2H1, h1m⟩) = 0 at e1
    rw [hS00, hS10] at e0; rw [hS01, hS11] at e1
    match j with | 0 => linarith | 1 => linarith
  · intro k; fin_cases k
    exacts [flip hp01, hp01, flip hp24, flip hp35, hp24, hp35, flip hp69, flip hp710, flip hp811, hp69, hp710, hp811]

/-- The 2-dimensional splitting Cartan `LieSubalgebra` of `G₂ = g2InsideD4`. -/
def g2CartanLie : LieSubalgebra ℚ g2InsideD4 := cartanLieOfDecomp g2RootSpaceDecomp
instance g2CartanLie_isTriangularizable : LieModule.IsTriangularizable ℚ g2CartanLie g2InsideD4 :=
  cartanLieOfDecomp_isTriangularizable g2RootSpaceDecomp
instance g2CartanLie_isCartanSubalgebra : g2CartanLie.IsCartanSubalgebra :=
  cartanLieOfDecomp_isCartan g2RootSpaceDecomp g2Basis g2Basis_inl_mem g2Basis_inr g2HReg g2Root_reg_ne_zero

/-- Exact `3 : 1` `G₂` coroot squared-length ratio (`κ(H_s, H_s) = 48 = 3 · 16 = 3 κ(H_l, H_l)`)
and orthogonality `κ(H_l, H_s) = 0`. -/
theorem g2_coroot_orthogonality_and_three_to_one_ratio :
    killingForm ℚ g2InsideD4 (g2H0 - g2H1) (g2H0 - g2H1) = 16 ∧
    killingForm ℚ g2InsideD4 (g2H0 + g2H1) (g2H0 + g2H1) = 48 ∧
    killingForm ℚ g2InsideD4 (g2H0 - g2H1) (g2H0 + g2H1) = 0 ∧
    killingForm ℚ g2InsideD4 (g2H0 + g2H1) (g2H0 + g2H1) =
      3 * killingForm ℚ g2InsideD4 (g2H0 - g2H1) (g2H0 - g2H1) := by
  obtain ⟨h00, h01, h11⟩ := g2_killingForm_cartan_gram
  have h10 : killingForm ℚ g2InsideD4 g2H1 g2H0 = 8 := by rw [killingForm_symm]; exact h01
  simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, h00, h01, h10, h11]; norm_num

end G2IsKillingAndCartan

/-! ### 3. Two Orthogonal `sl₂`-Triples (Long + Perpendicular Short) → `-1 ∈ W(G₂)` -/

section G2WeylNegOne

/-- Long-root coroot `H_l = H₀ - H₁ ∈ g2CartanLie` (`α_l = (1, -1)`). -/
def g2HLong : g2CartanLie := ⟨g2H0 - g2H1, (mem_g2Cartan_iff _).mpr ⟨1, -1, by module⟩⟩
/-- Perpendicular short-root coroot `H_s = H₀ + H₁ ∈ g2CartanLie` (`α_s = (1, 1)`). -/
def g2HShort : g2CartanLie := ⟨g2H0 + g2H1, (mem_g2Cartan_iff _).mpr ⟨1, 1, by module⟩⟩

/-- Exact long-root `IsSl2Triple` `(H₀ - H₁, E₂, E₃)` inside `g2InsideD4`. -/
theorem g2_long_sl2Triple : IsSl2Triple (g2HLong : g2InsideD4) (g2RootVec 0) (g2RootVec 1) :=
  ⟨fun hz => by have h0 := congrArg (fun X => g2EquivFin14 X 0) hz; simp [g2HLong, g2H0, g2H1, g2Gen] at h0,
   by rw [g2_br01]; change (1 : ℚ) • g2H0 + (-1 : ℚ) • g2H1 = g2H0 - g2H1; module,
   by rw [g2RootVec_isRootVec 0 ⟨g2HLong.1, g2HLong.2⟩]
      have h2 : g2Root 0 ⟨g2HLong.1, g2HLong.2⟩ = 2 := by simp [g2Root, g2HLong, g2H0, g2H1, g2Gen, g2RootCoeff]; norm_num
      rw [h2]; module,
   by rw [g2RootVec_isRootVec 1 ⟨g2HLong.1, g2HLong.2⟩]
      have hm2 : g2Root 1 ⟨g2HLong.1, g2HLong.2⟩ = -2 := by simp [g2Root, g2HLong, g2H0, g2H1, g2Gen, g2RootCoeff]; norm_num
      rw [hm2]; module⟩

/-- Exact perpendicular short-root `IsSl2Triple` `(H₀ + H₁, E₁₀, E₁₃)` inside `g2InsideD4`. -/
theorem g2_short_sl2Triple : IsSl2Triple (g2HShort : g2InsideD4) (g2RootVec 8) (g2RootVec 11) :=
  ⟨fun hz => by have h0 := congrArg (fun X => g2EquivFin14 X 0) hz; simp [g2HShort, g2H0, g2H1, g2Gen] at h0,
   by rw [g2_br811]; change (1 : ℚ) • g2H0 + (1 : ℚ) • g2H1 = g2H0 + g2H1; module,
   by rw [g2RootVec_isRootVec 8 ⟨g2HShort.1, g2HShort.2⟩]
      have h2 : g2Root 8 ⟨g2HShort.1, g2HShort.2⟩ = 2 := by simp [g2Root, g2HShort, g2H0, g2H1, g2Gen, g2RootCoeff]; norm_num
      rw [h2]; module,
   by rw [g2RootVec_isRootVec 11 ⟨g2HShort.1, g2HShort.2⟩]
      have hm2 : g2Root 11 ⟨g2HShort.1, g2HShort.2⟩ = -2 := by simp [g2Root, g2HShort, g2H0, g2H1, g2Gen, g2RootCoeff]; norm_num
      rw [hm2]; module⟩

/-- **`-1 ∈ W(G₂)` on `g2InsideD4`:** realized as `s_{α_l} * s_{α_s}` from the orthogonal
long-root and short-root `sl₂`-triples `(H_l, E₂, E₃)` and `(H_s, E₁₀, E₁₃)`. -/
theorem g2InsideD4_neg_one_in_weylGroup :
    ∃ w ∈ (LieAlgebra.IsKilling.rootSystem g2CartanLie).weylGroup,
      ∀ h : g2CartanLie, w.coweightMap h = -h := by
  have hSpan : ∀ h : g2CartanLie, ∃ a b : ℚ, h = a • g2HLong + b • g2HShort := fun h => by
    obtain ⟨c₀, c₁, hc⟩ := (mem_g2Cartan_iff h.1).mp h.2
    refine ⟨(c₀ - c₁) / 2, (c₀ + c₁) / 2, Subtype.ext ?_⟩
    change h.1 = ((c₀ - c₁) / 2) • (g2H0 - g2H1) + ((c₀ + c₁) / 2) • (g2H0 + g2H1); rw [hc]; module
  have hrv : ∀ (k : Fin 12) (h : g2CartanLie), ⁅(h : g2InsideD4), g2RootVec k⁆ =
      g2Root k ⟨h.1, h.2⟩ • g2RootVec k := fun k h => g2RootVec_isRootVec k ⟨h.1, h.2⟩
  exact neg_one_in_weylGroup_of_two_orth_sl2Triples g2CartanLie hSpan g2_long_sl2Triple g2_short_sl2Triple
    (fun h => g2Root 0 ⟨h.1, h.2⟩) (fun h => g2Root 8 ⟨h.1, h.2⟩) (hrv 0)
    (fun h => by rw [hrv 1 h]; have := LinearMap.congr_fun (g2Pair_root 0) ⟨h.1, h.2⟩; simpa [g2Pair] using congrArg (· • g2RootVec 1) this)
    (hrv 8)
    (fun h => by rw [hrv 11 h]; have := LinearMap.congr_fun (g2Pair_root 8) ⟨h.1, h.2⟩; simpa [g2Pair] using congrArg (· • g2RootVec 11) this)
    (by simp [g2Root, g2HShort, g2H0, g2H1, g2Gen, g2RootCoeff])
    (by simp [g2Root, g2HLong, g2H0, g2H1, g2Gen, g2RootCoeff])

end G2WeylNegOne

/-! ### 4. Headline Unconditional Theorems for Exceptional `G₂` -/

section G2HeadlineTheorems

/-- **Headline Theorem 1 (Exceptional `G₂` Unconditional All-Rep Cubic Anomaly Freedom):**
For **EVERY** finite-dimensional representation `ρ : g2InsideD4 →ₗ⁅ℚ⁆ Module.End ℚ V`
(ZERO hypotheses on `ρ` — covers the `7`-dim fundamental, `14`-dim adjoint, `27`, `64`, `77`,
and every higher representation of `G₂`) and ALL `x y z : g2InsideD4`:
`repSymCubicTraceK ℚ ρ x y z = 0 ∧ LinearMap.trace ℚ V ((ρ x) ^ 3) = 0`. -/
theorem g2_all_fin_dim_reps_anomaly_free {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (ρ : g2InsideD4 →ₗ⁅ℚ⁆ Module.End ℚ V) :
    (∀ x y z : g2InsideD4, repSymCubicTraceK ℚ ρ x y z = 0) ∧
      (∀ x : g2InsideD4, LinearMap.trace ℚ V ((ρ x) ^ 3) = 0) :=
  isKilling_neg_one_in_weyl_all_reps_anomaly_free_of_coweight g2CartanLie g2InsideD4_neg_one_in_weylGroup ρ

/-- **All Odd-Power Cartan Traces Vanish for Every Finite-Dimensional Representation of `G₂`:**
`∀ (k : ℕ) (h : g2CartanLie), Tr_V((ρ h)^(2k+1)) = 0`. -/
theorem g2_all_fin_dim_reps_odd_cartan_trace_zero {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (ρ : g2InsideD4 →ₗ⁅ℚ⁆ Module.End ℚ V) (k : ℕ) (h : g2CartanLie) :
    LinearMap.trace ℚ V ((ρ (h : g2InsideD4)) ^ (2 * k + 1)) = 0 := by
  obtain ⟨w, hwW, hcNeg⟩ := g2InsideD4_neg_one_in_weylGroup
  have hinv := isKilling_cartan_trace_pow_weyl_invariant g2CartanLie ρ (2 * k + 1) w hwW h
  rw [hcNeg h, show ((-h : g2CartanLie) : g2InsideD4) = -(h : g2InsideD4) from rfl,
    map_neg, Odd.neg_pow ⟨k, rfl⟩, map_neg] at hinv
  linarith

/-- **Headline Theorem 2 (Universal Structure & Cohomology Package for Exceptional `G₂`):**
Trivial center, `[G₂, G₂] = G₂`, Whitehead `H¹(G₂, G₂) = H²(G₂, G₂) = 0`, Bargmann `H²(G₂, ℚ) = 0`,
and non-trivial Cartan 3-cocycle `H³(G₂, ℚ) ≠ 0` with `casimirPairing3 = 14 ≠ 0`. -/
theorem g2_universal_cohomology_and_structure :
    LieAlgebra.center ℚ g2InsideD4 = ⊥ ∧
    LieAlgebra.derivedSeries ℚ g2InsideD4 1 = ⊤ ∧
    (∀ D : LieDerivation ℚ g2InsideD4 g2InsideD4, ∃! z, D = LieDerivation.ad ℚ g2InsideD4 z) ∧
    (∀ ω : g2InsideD4 →ₗ[ℚ] g2InsideD4 →ₗ[ℚ] g2InsideD4, IsCE2Cocycle ω → IsCE2Coboundary ω) ∧
    (∀ (β : g2InsideD4 →ₗ[ℚ] g2InsideD4 →ₗ[ℚ] ℚ) [IsTriv2Cocycle β], IsTriv2Coboundary β) ∧
    (∀ w x y z : g2InsideD4, ceDiff3K (cartan3CocycleK (K := ℚ)) w x y z = 0) ∧
    (¬ ∃ β : g2InsideD4 →ₗ[ℚ] g2InsideD4 →ₗ[ℚ] ℚ,
      IsAlternatingBilin β ∧ ∀ x y z, ceDiff2K β x y z = cartan3CocycleK (K := ℚ) x y z) ∧
    casimirPairing3 (Module.finBasis ℚ g2InsideD4) (cartan3CocycleK (K := ℚ)) = 14 := by
  refine ⟨isKilling_lieCenter_eq_bot, isKilling_derivedSeries_one_eq_top,
    isKilling_whitehead_first_lemma_adjoint, isKilling_whitehead_second_lemma_adjoint,
    fun β _ => isKilling_H2_trivial_coeffs_eq_zero β, cartan3CocycleK_closed,
    isKilling_cartan3Cocycle_not_coboundary, ?_⟩
  rw [casimirPairing3_finBasis_cartan3CocycleK, g2InsideD4_finrank]; norm_num

/-- Natural `8`-dimensional representation `g2InsideD4 ↪ typeD (Fin 4) ℚ → End ℚ (Fin 4 ⊕ Fin 4 → ℚ)`
(`8 = 1 ⊕ 7`, acting as octonion derivations fixing the identity line `1`). -/
def g2Octonion8Rep : g2InsideD4 →ₗ⁅ℚ⁆ Module.End ℚ (Fin 4 ⊕ Fin 4 → ℚ) :=
  (matLieSubalgebraStdRep (Orthogonal.typeD (Fin 4) ℚ)).comp g2InsideD4.incl

/-- The `1`-dimensional octonion-identity line `e_{inl 3} - e_{inr 3}` inside `8 = 1 ⊕ 7`. -/
def g2OctonionUnit : Fin 4 ⊕ Fin 4 → ℚ := Pi.single (Sum.inl 3) 1 - Pi.single (Sum.inr 3) 1

/-- Every element of `G₂ = g2InsideD4` annihilates `g2OctonionUnit`, exhibiting the `8 = 1 ⊕ 7` split. -/
theorem g2_octonion_8d_fixes_unit_line (X : g2InsideD4) : g2Octonion8Rep X g2OctonionUnit = 0 := by
  have hX : X = g2EquivFin14.symm (g2EquivFin14 X) := (g2EquivFin14.symm_apply_apply X).symm
  rw [hX]; funext x; change Matrix.mulVec (g2ParamMat (g2EquivFin14 X)) g2OctonionUnit x = 0
  rw [g2ParamMat_eq_g2Mat]
  rcases x with i | i <;> fin_cases i <;>
    (simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, g2OctonionUnit,
      Pi.single_apply, g2Mat, g2MatA, g2MatB, g2MatC, skew4]; try ring)

/-- **Concrete `8`-Dim (`8 = 1 ⊕ 7`) Witness:** `g2Octonion8Rep` is completely cubic-anomaly-free
(and has vanishing odd Cartan traces for every odd power `2k + 1`). -/
theorem g2_octonion_8d_rep_anomaly_free :
    (∀ x y z : g2InsideD4, repSymCubicTraceK ℚ g2Octonion8Rep x y z = 0) ∧
    (∀ x : g2InsideD4, LinearMap.trace ℚ (Fin 4 ⊕ Fin 4 → ℚ) ((g2Octonion8Rep x) ^ 3) = 0) ∧
    (∀ (k : ℕ) (h : g2CartanLie),
      LinearMap.trace ℚ (Fin 4 ⊕ Fin 4 → ℚ) ((g2Octonion8Rep (h : g2InsideD4)) ^ (2 * k + 1)) = 0) :=
  ⟨(g2_all_fin_dim_reps_anomaly_free g2Octonion8Rep).1,
   (g2_all_fin_dim_reps_anomaly_free g2Octonion8Rep).2,
   g2_all_fin_dim_reps_odd_cartan_trace_zero g2Octonion8Rep⟩

/-- **Concrete `14`-Dim Adjoint Witness:** `LieAlgebra.ad ℚ g2InsideD4` is completely cubic-anomaly-free. -/
theorem g2_adjoint_14d_rep_anomaly_free :
    (∀ x y z : g2InsideD4, repSymCubicTraceK ℚ (LieAlgebra.ad ℚ g2InsideD4) x y z = 0) ∧
    (∀ x : g2InsideD4, LinearMap.trace ℚ g2InsideD4 ((LieAlgebra.ad ℚ g2InsideD4 x) ^ 3) = 0) :=
  g2_all_fin_dim_reps_anomaly_free (LieAlgebra.ad ℚ g2InsideD4)

end G2HeadlineTheorems

end EverythingIsALie.Lie.Anomalies