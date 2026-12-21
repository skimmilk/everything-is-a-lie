/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.Tactic

/-!
# Mathlib-Native `LinearMap.BilinForm` & `InnerProductSpace` OS Reconstruction

Constructs the Osterwalder–Schrader (OS) GNS physical pre-Hilbert space and bounded transfer
operator directly on Mathlib's `LinearMap.BilinForm ℝ V`, `NormedAddCommGroup`,
`InnerProductSpace ℝ`, and `ContinuousLinearMap` APIs:

- **`bilinForm_cauchy_schwarz`** and **`bilinForm_self_eq_zero_iff_forall`**: Cauchy–Schwarz and
  radical equivalence for any symmetric positive-semidefinite `B : LinearMap.BilinForm ℝ V`.
- **`osBilinNull`**: zero-norm submodule `{x | B x x = 0}`, proved equal to `B.orthogonal ⊤`
  (`osBilinNull_eq_orthogonal_top`) and `LinearMap.ker B` (`osBilinNull_eq_ker`).
- **`OSPreHilbert B hSymm hPos`**: quotient `V ⧸ osBilinNull B hSymm hPos` equipped with native
  Mathlib `NormedAddCommGroup` and `InnerProductSpace ℝ` instances via `InnerProductSpace.Core`.
- **`osTransferCLM`**: lifts any bounded time-shift `τ : V →ₗ[ℝ] V` to a Mathlib
  `ContinuousLinearMap`, proving symmetry (`osTransferCLM_symm`), operator-norm bound
  (`osTransferCLM_opNorm_le`), power decay (`osTransferCLM_pow_inner_le`), and conditional
  exponential decay (`osTransferCLM_conditional_exp_decay`, strictly conditional on an explicit
  contraction hypothesis `C = Real.exp (-m)`).
- **`OSBilinearForm`**: lightweight symmetric positive-semidefinite constructor mapping directly
  to `LinearMap.BilinForm ℝ V` (`toMathlibBilinForm`), plus non-vacuity witness
  `mathlib_os_prehilbert_nontrivial_witness`.
-/

namespace EverythingIsALie.LatticeGauge

open scoped InnerProductSpace

noncomputable section

/-! ### 1. Mathlib `LinearMap.BilinForm ℝ V` OS Null Space & Quotient -/

section BilinFormOS

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

lemma bilinForm_map_add_self (B : LinearMap.BilinForm ℝ V) (hSymm : B.IsSymm) (x y : V) :
    B (x + y) (x + y) = B x x + 2 * B x y + B y y := by
  rw [B.add_left, B.add_right, B.add_right, hSymm.eq y x]; ring

lemma bilinForm_map_smul_add_self (B : LinearMap.BilinForm ℝ V) (hSymm : B.IsSymm)
    (t : ℝ) (x y : V) :
    B (t • x + y) (t • x + y) = t ^ 2 * B x x + 2 * t * B x y + B y y := by
  rw [bilinForm_map_add_self B hSymm, B.smul_left, B.smul_right, B.smul_left]; ring

variable (B : LinearMap.BilinForm ℝ V) (hSymm : B.IsSymm) (hPos : ∀ x, 0 ≤ B x x)
include hSymm hPos

/-- **Cauchy–Schwarz for Symmetric Positive-Semidefinite `LinearMap.BilinForm ℝ V`:**
`(B x y) ^ 2 ≤ B x x * B y y`. -/
theorem bilinForm_cauchy_schwarz (x y : V) : (B x y) ^ 2 ≤ B x x * B y y := by
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * B x x + 2 * t * B x y + B y y := fun t => by
    rw [← bilinForm_map_smul_add_self B hSymm t x y]; exact hPos (t • x + y)
  rcases eq_or_lt_of_le (hPos x) with hzero | hpos
  · have hBxx : B x x = 0 := hzero.symm
    have hBxy : B x y = 0 := by
      by_contra hne
      have ht := hquad (-(B y y + 1) / (2 * B x y))
      rw [hBxx, mul_zero, zero_add] at ht
      have hcancel : 2 * (-(B y y + 1) / (2 * B x y)) * B x y = -(B y y + 1) := by
        field_simp [hne]
      linarith
    rw [hBxx, hBxy]; norm_num
  · have ht := hquad (-(B x y) / B x x)
    have hne : B x x ≠ 0 := ne_of_gt hpos
    have hmul : 0 ≤ ((-(B x y) / B x x) ^ 2 * B x x +
        2 * (-(B x y) / B x x) * B x y + B y y) * B x x := mul_nonneg ht (le_of_lt hpos)
    have hsimp : ((-(B x y) / B x x) ^ 2 * B x x +
        2 * (-(B x y) / B x x) * B x y + B y y) * B x x = B x x * B y y - (B x y) ^ 2 := by
      field_simp [hne]; ring
    linarith

/-- Zero self-pairing is equivalent to orthogonality against all vectors for a symmetric
positive-semidefinite `LinearMap.BilinForm ℝ V`. -/
theorem bilinForm_self_eq_zero_iff_forall (x : V) :
    B x x = 0 ↔ ∀ y : V, B x y = 0 := by
  constructor
  · intro hx y
    have hcs := bilinForm_cauchy_schwarz B hSymm hPos x y
    rw [hx, zero_mul] at hcs
    exact sq_eq_zero_iff.mp (le_antisymm hcs (sq_nonneg _))
  · exact fun hall => hall x

/-- **OS Null / Radical Submodule (`osBilinNull`):**
The zero-norm submodule `{x ∈ V | B x x = 0}` for a symmetric positive-semidefinite
`LinearMap.BilinForm ℝ V`. -/
def osBilinNull : Submodule ℝ V where
  carrier := {x : V | B x x = 0}
  zero_mem' := B.zero_left 0
  add_mem' := by
    intro x y hx hy
    change B (x + y) (x + y) = 0
    have hxy : B x y = 0 := (bilinForm_self_eq_zero_iff_forall B hSymm hPos x).mp hx y
    rw [bilinForm_map_add_self B hSymm, hx, hy, hxy]; ring
  smul_mem' := by
    intro c x hx
    change B (c • x) (c • x) = 0
    rw [B.smul_left, B.smul_right, hx]; ring

@[simp]
theorem mem_osBilinNull_iff (x : V) : x ∈ osBilinNull B hSymm hPos ↔ B x x = 0 := Iff.rfl

/-- **Radical Characterization (`mem_osBilinNull_iff_forall`):**
`x ∈ osBilinNull B hSymm hPos ↔ ∀ y, B x y = 0`. -/
theorem mem_osBilinNull_iff_forall (x : V) :
    x ∈ osBilinNull B hSymm hPos ↔ ∀ y : V, B x y = 0 :=
  bilinForm_self_eq_zero_iff_forall B hSymm hPos x

/-- `osBilinNull` coincides identically with Mathlib's orthogonal radical `B.orthogonal ⊤`. -/
theorem osBilinNull_eq_orthogonal_top : osBilinNull B hSymm hPos = B.orthogonal ⊤ := by
  ext x
  rw [mem_osBilinNull_iff_forall, LinearMap.BilinForm.mem_orthogonal_iff]
  exact ⟨fun hx y _ => by rw [hSymm.eq y x]; exact hx y,
         fun hx y => by rw [hSymm.eq x y]; exact hx y trivial⟩

/-- `osBilinNull` coincides identically with `LinearMap.ker B`. -/
theorem osBilinNull_eq_ker : osBilinNull B hSymm hPos = LinearMap.ker B := by
  rw [osBilinNull_eq_orthogonal_top B hSymm hPos,
    LinearMap.BilinForm.orthogonal_top_eq_ker hSymm.isRefl]

/-- **OS Pre-Hilbert Quotient Space (`OSPreHilbert`):**
The quotient `V ⧸ osBilinNull B hSymm hPos`, defined as a distinct `def` so its native
`NormedAddCommGroup` and `InnerProductSpace ℝ` instances never clash with any preexisting
quotient norm on `V ⧸ N`. -/
def OSPreHilbert : Type _ := V ⧸ osBilinNull B hSymm hPos

instance instAddCommGroupOSPreHilbert : AddCommGroup (OSPreHilbert B hSymm hPos) :=
  inferInstanceAs (AddCommGroup (V ⧸ osBilinNull B hSymm hPos))

instance instModuleOSPreHilbert : Module ℝ (OSPreHilbert B hSymm hPos) :=
  inferInstanceAs (Module ℝ (V ⧸ osBilinNull B hSymm hPos))

/-- Canonical quotient linear map `V →ₗ[ℝ] OSPreHilbert B hSymm hPos`. -/
def osPreHilbertMk : V →ₗ[ℝ] OSPreHilbert B hSymm hPos :=
  (osBilinNull B hSymm hPos).mkQ

theorem osPreHilbertMk_surjective : Function.Surjective (osPreHilbertMk B hSymm hPos) :=
  Submodule.Quotient.mk_surjective (osBilinNull B hSymm hPos)

theorem osPreHilbertMk_eq_zero_iff (x : V) :
    osPreHilbertMk B hSymm hPos x = 0 ↔ B x x = 0 :=
  Submodule.Quotient.mk_eq_zero (osBilinNull B hSymm hPos)

/-! ### 2. Native Mathlib `NormedAddCommGroup` & `InnerProductSpace ℝ` Instances -/

/-- Descended real inner product on `OSPreHilbert B hSymm hPos`. -/
def osPreHilbertInner : OSPreHilbert B hSymm hPos → OSPreHilbert B hSymm hPos → ℝ :=
  @Quotient.lift₂ V V ℝ
    (Submodule.quotientRel (osBilinNull B hSymm hPos))
    (Submodule.quotientRel (osBilinNull B hSymm hPos))
    (fun x y => B x y) (by
      intro x₁ y₁ x₂ y₂ hx hy
      have hx' := (Submodule.quotientRel_def (osBilinNull B hSymm hPos)).mp hx
      have hy' := (Submodule.quotientRel_def (osBilinNull B hSymm hPos)).mp hy
      have h1 := (mem_osBilinNull_iff_forall B hSymm hPos (x₁ - x₂)).mp hx' y₁
      have h2 := (mem_osBilinNull_iff_forall B hSymm hPos (y₁ - y₂)).mp hy' x₂
      rw [B.sub_left] at h1
      rw [B.sub_left, hSymm.eq y₁ x₂, hSymm.eq y₂ x₂] at h2
      linarith)

@[simp]
theorem osPreHilbertInner_mk (x y : V) :
    osPreHilbertInner B hSymm hPos
      (osPreHilbertMk B hSymm hPos x) (osPreHilbertMk B hSymm hPos y) = B x y := rfl

/-- **Mathlib `InnerProductSpace.Core ℝ` Instance on `OSPreHilbert`:**
Verifies symmetry, nonnegativity, strict definiteness, and left bilinearity on the quotient. -/
instance instInnerProductSpaceCoreOSPreHilbert :
    InnerProductSpace.Core ℝ (OSPreHilbert B hSymm hPos) where
  inner := osPreHilbertInner B hSymm hPos
  conj_inner_symm u v := by
    rcases osPreHilbertMk_surjective B hSymm hPos u with ⟨x, rfl⟩
    rcases osPreHilbertMk_surjective B hSymm hPos v with ⟨y, rfl⟩
    exact hSymm.eq y x
  re_inner_nonneg u := by
    rcases osPreHilbertMk_surjective B hSymm hPos u with ⟨x, rfl⟩
    exact hPos x
  definite u hu := by
    rcases osPreHilbertMk_surjective B hSymm hPos u with ⟨x, rfl⟩
    exact (osPreHilbertMk_eq_zero_iff B hSymm hPos x).mpr hu
  add_left u v w := by
    rcases osPreHilbertMk_surjective B hSymm hPos u with ⟨x, rfl⟩
    rcases osPreHilbertMk_surjective B hSymm hPos v with ⟨y, rfl⟩
    rcases osPreHilbertMk_surjective B hSymm hPos w with ⟨z, rfl⟩
    rw [← map_add]; exact B.add_left x y z
  smul_left u v r := by
    rcases osPreHilbertMk_surjective B hSymm hPos u with ⟨x, rfl⟩
    rcases osPreHilbertMk_surjective B hSymm hPos v with ⟨y, rfl⟩
    rw [← map_smul]; exact B.smul_left r x y

/-- Native Mathlib `NormedAddCommGroup` instance on `OSPreHilbert B hSymm hPos`. -/
instance instNormedAddCommGroupOSPreHilbert :
    NormedAddCommGroup (OSPreHilbert B hSymm hPos) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

/-- Native Mathlib `InnerProductSpace ℝ` instance on `OSPreHilbert B hSymm hPos`. -/
instance instInnerProductSpaceOSPreHilbert :
    InnerProductSpace ℝ (OSPreHilbert B hSymm hPos) :=
  InnerProductSpace.ofCore _

@[simp]
theorem osPreHilbert_inner_mk (x y : V) :
    ⟪osPreHilbertMk B hSymm hPos x, osPreHilbertMk B hSymm hPos y⟫_ℝ = B x y := rfl

theorem osPreHilbert_norm_mk (x : V) :
    ‖osPreHilbertMk B hSymm hPos x‖ = Real.sqrt (B x x) := by
  rw [norm_eq_sqrt_real_inner, osPreHilbert_inner_mk]

theorem osPreHilbert_norm_sq_mk (x : V) :
    ‖osPreHilbertMk B hSymm hPos x‖ ^ 2 = B x x := by
  rw [← real_inner_self_eq_norm_sq, osPreHilbert_inner_mk]

/-! ### 3. Mathlib `ContinuousLinearMap` Transfer Operator -/

/-- Any linear shift `τ : V →ₗ[ℝ] V` obeying `B (τ x) (τ x) ≤ C ^ 2 * B x x` preserves
`osBilinNull B hSymm hPos`. -/
theorem tau_preserves_osBilinNull (τ : V →ₗ[ℝ] V) (C : ℝ)
    (hBound : ∀ x, B (τ x) (τ x) ≤ C ^ 2 * B x x)
    {x : V} (hx : x ∈ osBilinNull B hSymm hPos) :
    τ x ∈ osBilinNull B hSymm hPos := by
  rw [mem_osBilinNull_iff] at hx ⊢
  have hle := hBound x
  rw [hx, mul_zero] at hle
  exact le_antisymm hle (hPos (τ x))

/-- Linear transfer operator induced on `OSPreHilbert B hSymm hPos` via `Submodule.mapQ`. -/
def osTransferLin (τ : V →ₗ[ℝ] V) (C : ℝ) (hBound : ∀ x, B (τ x) (τ x) ≤ C ^ 2 * B x x) :
    OSPreHilbert B hSymm hPos →ₗ[ℝ] OSPreHilbert B hSymm hPos :=
  Submodule.mapQ (osBilinNull B hSymm hPos) (osBilinNull B hSymm hPos) τ
    (fun _ hx => tau_preserves_osBilinNull B hSymm hPos τ C hBound hx)

theorem osTransferLin_norm_le (τ : V →ₗ[ℝ] V) (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ x, B (τ x) (τ x) ≤ C ^ 2 * B x x) (u : OSPreHilbert B hSymm hPos) :
    ‖osTransferLin B hSymm hPos τ C hBound u‖ ≤ C * ‖u‖ := by
  rcases osPreHilbertMk_surjective B hSymm hPos u with ⟨x, rfl⟩
  change ‖osPreHilbertMk B hSymm hPos (τ x)‖ ≤ C * ‖osPreHilbertMk B hSymm hPos x‖
  rw [osPreHilbert_norm_mk, osPreHilbert_norm_mk]
  calc Real.sqrt (B (τ x) (τ x))
      ≤ Real.sqrt (C ^ 2 * B x x) := Real.sqrt_le_sqrt (hBound x)
    _ = Real.sqrt (C ^ 2) * Real.sqrt (B x x) := Real.sqrt_mul (sq_nonneg C) (B x x)
    _ = C * Real.sqrt (B x x) := by rw [Real.sqrt_sq hC]

/-- **Mathlib `ContinuousLinearMap` Physical Transfer Operator (`osTransferCLM`):**
Constructed via `LinearMap.mkContinuous` on the native `InnerProductSpace ℝ` `OSPreHilbert`. -/
def osTransferCLM (τ : V →ₗ[ℝ] V) (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ x, B (τ x) (τ x) ≤ C ^ 2 * B x x) :
    OSPreHilbert B hSymm hPos →L[ℝ] OSPreHilbert B hSymm hPos :=
  (osTransferLin B hSymm hPos τ C hBound).mkContinuous C
    (osTransferLin_norm_le B hSymm hPos τ C hC hBound)

@[simp]
theorem osTransferCLM_mk (τ : V →ₗ[ℝ] V) (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ x, B (τ x) (τ x) ≤ C ^ 2 * B x x) (x : V) :
    osTransferCLM B hSymm hPos τ C hC hBound (osPreHilbertMk B hSymm hPos x) =
      osPreHilbertMk B hSymm hPos (τ x) := rfl

/-- **Symmetry of `osTransferCLM`:**
If `∀ x y, B (τ x) y = B x (τ y)`, then `⟪osTransferCLM u, v⟫_ℝ = ⟪u, osTransferCLM v⟫_ℝ`. -/
theorem osTransferCLM_symm (τ : V →ₗ[ℝ] V) (hτSymm : ∀ x y, B (τ x) y = B x (τ y))
    (C : ℝ) (hC : 0 ≤ C) (hBound : ∀ x, B (τ x) (τ x) ≤ C ^ 2 * B x x)
    (u v : OSPreHilbert B hSymm hPos) :
    ⟪osTransferCLM B hSymm hPos τ C hC hBound u, v⟫_ℝ =
      ⟪u, osTransferCLM B hSymm hPos τ C hC hBound v⟫_ℝ := by
  rcases osPreHilbertMk_surjective B hSymm hPos u with ⟨x, rfl⟩
  rcases osPreHilbertMk_surjective B hSymm hPos v with ⟨y, rfl⟩
  exact hτSymm x y

/-- **Mathlib Operator Norm Bound (`osTransferCLM_opNorm_le`):**
`‖osTransferCLM B hSymm hPos τ C hC hBound‖ ≤ C`. -/
theorem osTransferCLM_opNorm_le (τ : V →ₗ[ℝ] V) (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ x, B (τ x) (τ x) ≤ C ^ 2 * B x x) :
    ‖osTransferCLM B hSymm hPos τ C hC hBound‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

/-- Pointwise norm bound on iterates `(osTransferCLM ^ t) v`. -/
theorem osTransferCLM_pow_norm_le (τ : V →ₗ[ℝ] V) (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ x, B (τ x) (τ x) ≤ C ^ 2 * B x x)
    (t : ℕ) (v : OSPreHilbert B hSymm hPos) :
    ‖(osTransferCLM B hSymm hPos τ C hC hBound ^ t) v‖ ≤ C ^ t * ‖v‖ := by
  induction t with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    calc ‖osTransferCLM B hSymm hPos τ C hC hBound
            ((osTransferCLM B hSymm hPos τ C hC hBound ^ n) v)‖
        ≤ C * ‖(osTransferCLM B hSymm hPos τ C hC hBound ^ n) v‖ :=
          osTransferLin_norm_le B hSymm hPos τ C hC hBound _
      _ ≤ C * (C ^ n * ‖v‖) := mul_le_mul_of_nonneg_left ih hC
      _ = C ^ (n + 1) * ‖v‖ := by rw [pow_succ']; ring

/-- **Matrix-Element Power Decay (`osTransferCLM_pow_inner_le`):**
Applies Mathlib's `abs_real_inner_le_norm` directly on `OSPreHilbert`. -/
theorem osTransferCLM_pow_inner_le (τ : V →ₗ[ℝ] V) (C : ℝ) (hC : 0 ≤ C)
    (hBound : ∀ x, B (τ x) (τ x) ≤ C ^ 2 * B x x)
    (t : ℕ) (u v : OSPreHilbert B hSymm hPos) :
    |⟪u, (osTransferCLM B hSymm hPos τ C hC hBound ^ t) v⟫_ℝ| ≤ C ^ t * ‖u‖ * ‖v‖ := by
  calc |⟪u, (osTransferCLM B hSymm hPos τ C hC hBound ^ t) v⟫_ℝ|
      ≤ ‖u‖ * ‖(osTransferCLM B hSymm hPos τ C hC hBound ^ t) v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖u‖ * (C ^ t * ‖v‖) :=
        mul_le_mul_of_nonneg_left (osTransferCLM_pow_norm_le B hSymm hPos τ C hC hBound t v)
          (norm_nonneg u)
    _ = C ^ t * ‖u‖ * ‖v‖ := by ring

/-- **Conditional Spectral-Gap Exponential Decay (`osTransferCLM_conditional_exp_decay`):**
Conditional on `B (τ x) (τ x) ≤ (exp (-m)) ^ 2 * B x x`, correlation matrix elements decay as
`Real.exp (-m * t) * ‖u‖ * ‖v‖` (`m` is an explicit input hypothesis). -/
theorem osTransferCLM_conditional_exp_decay (τ : V →ₗ[ℝ] V) (m : ℝ)
    (hGap : ∀ x, B (τ x) (τ x) ≤ (Real.exp (-m)) ^ 2 * B x x)
    (t : ℕ) (u v : OSPreHilbert B hSymm hPos) :
    |⟪u, (osTransferCLM B hSymm hPos τ (Real.exp (-m)) (Real.exp_pos _).le hGap ^ t) v⟫_ℝ| ≤
      Real.exp (-m * (t : ℝ)) * ‖u‖ * ‖v‖ := by
  have h := osTransferCLM_pow_inner_le B hSymm hPos τ (Real.exp (-m)) (Real.exp_pos _).le hGap t u v
  have hexp : (Real.exp (-m)) ^ t = Real.exp (-m * (t : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
  rwa [hexp] at h

end BilinFormOS

/-! ### 4. Symmetric Positive-Semidefinite Constructor & Non-Vacuity Witness -/

/-- Convenience constructor for a real symmetric positive-semidefinite bilinear form, avoiding
duplicate right-linearity proofs before converting to `LinearMap.BilinForm ℝ V`. -/
structure OSBilinearForm (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- Underlying real bilinear pairing `B(x, y)`. -/
  toFun : V → V → ℝ
  /-- Additivity in the first argument. -/
  add_left : ∀ x y z : V, toFun (x + y) z = toFun x z + toFun y z
  /-- Real homogeneity in the first argument. -/
  smul_left : ∀ (c : ℝ) (x y : V), toFun (c • x) y = c * toFun x y
  /-- Symmetry `B(x, y) = B(y, x)`. -/
  symm : ∀ x y : V, toFun x y = toFun y x
  /-- Osterwalder–Schrader reflection positivity `0 ≤ B(x, x)`. -/
  pos_semidef : ∀ x : V, 0 ≤ toFun x x

instance {V : Type*} [AddCommGroup V] [Module ℝ V] :
    CoeFun (OSBilinearForm V) (fun _ => V → V → ℝ) :=
  ⟨OSBilinearForm.toFun⟩

namespace OSBilinearForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Convert an `OSBilinearForm V` into a Mathlib `LinearMap.BilinForm ℝ V`. -/
def toMathlibBilinForm (B : OSBilinearForm V) : LinearMap.BilinForm ℝ V :=
  LinearMap.mk₂ ℝ B.toFun B.add_left B.smul_left
    (fun x y z => by rw [B.symm x (y + z), B.add_left, B.symm y x, B.symm z x])
    (fun c x y => by rw [B.symm x (c • y), B.smul_left, B.symm y x]; rfl)

@[simp]
theorem toMathlibBilinForm_apply (B : OSBilinearForm V) (x y : V) :
    B.toMathlibBilinForm x y = B x y := rfl

theorem toMathlibBilinForm_isSymm (B : OSBilinearForm V) : B.toMathlibBilinForm.IsSymm :=
  ⟨B.symm⟩

theorem toMathlibBilinForm_pos (B : OSBilinearForm V) (x : V) :
    0 ≤ B.toMathlibBilinForm x x := B.pos_semidef x

end OSBilinearForm

/-- **Non-Vacuity & Mathlib Composability Witness (`mathlib_os_prehilbert_nontrivial_witness`):**
On `V = Fin 2 → ℝ` with degenerate bilinear form `B x y = x 0 * y 0` and shift
`τ (x₀, x₁) = ((1/2) x₀, 0)`: `n = ![0, 1]` is a nonzero null vector (`mk n = 0`), `p = ![1, 0]`
survives with `‖mk p‖ = 1` and `‖mk p + mk p‖ ^ 2 = 4` (via Mathlib's `norm_add_sq_real`), and
`osTransferCLM` is symmetric with `‖T‖ ≤ 1/2` and `|⟪mk p, (T ^ t) (mk p)⟫_ℝ| ≤ (1/2) ^ t`. -/
theorem mathlib_os_prehilbert_nontrivial_witness :
    let B : LinearMap.BilinForm ℝ (Fin 2 → ℝ) :=
      LinearMap.mk₂ ℝ (fun x y => x 0 * y 0)
        (fun _ _ _ => by simp [add_mul]) (fun _ _ _ => by simp [mul_assoc])
        (fun _ _ _ => by simp [mul_add]) (fun _ _ _ => by simp; ring)
    have hSymm : B.IsSymm := ⟨fun x y => mul_comm (x 0) (y 0)⟩
    have hPos : ∀ x : Fin 2 → ℝ, 0 ≤ B x x := fun x => mul_self_nonneg (x 0)
    let τ : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun x => ![(1 / 2 : ℝ) * x 0, 0]
        map_add' := fun x y => by ext i; fin_cases i <;> simp [mul_add]
        map_smul' := fun c x => by ext i; fin_cases i <;> simp [mul_left_comm] }
    have hτSymm : ∀ x y, B (τ x) y = B x (τ y) := fun x y => by
      change ((1 / 2 : ℝ) * x 0) * y 0 = x 0 * ((1 / 2 : ℝ) * y 0); ring
    have hBound : ∀ x, B (τ x) (τ x) ≤ (1 / 2 : ℝ) ^ 2 * B x x := fun x => by
      change ((1 / 2 : ℝ) * x 0) * ((1 / 2 : ℝ) * x 0) ≤ (1 / 2 : ℝ) ^ 2 * (x 0 * x 0); nlinarith
    let T := osTransferCLM B hSymm hPos τ (1 / 2) (by norm_num) hBound
    let n : Fin 2 → ℝ := ![0, 1]
    let p : Fin 2 → ℝ := ![1, 0]
    let up := osPreHilbertMk B hSymm hPos p
    n ≠ 0 ∧ osPreHilbertMk B hSymm hPos n = 0 ∧ ‖up‖ = 1 ∧ ‖up + up‖ ^ 2 = 4 ∧
      ‖T‖ ≤ (1 / 2 : ℝ) ∧ (∀ u v, ⟪T u, v⟫_ℝ = ⟪u, T v⟫_ℝ) ∧
      (∀ t : ℕ, |⟪up, (T ^ t) up⟫_ℝ| ≤ (1 / 2 : ℝ) ^ t) := by
  intro B hSymm hPos τ hτSymm hBound T n p up
  have hn_ne : n ≠ 0 := fun h0 => by have h1 := congrFun h0 1; simp [n] at h1
  have hn_zero : osPreHilbertMk B hSymm hPos n = 0 := by
    rw [osPreHilbertMk_eq_zero_iff]; change n 0 * n 0 = 0; simp [n]
  have hup_norm : ‖up‖ = 1 := by
    rw [osPreHilbert_norm_mk]; change Real.sqrt (p 0 * p 0) = 1; simp [p]
  have hup_add : ‖up + up‖ ^ 2 = 4 := by
    rw [norm_add_sq_real, osPreHilbert_inner_mk, hup_norm]
    change 1 ^ 2 + 2 * (p 0 * p 0) + 1 ^ 2 = 4; simp [p]; norm_num
  refine ⟨hn_ne, hn_zero, hup_norm, hup_add,
    osTransferCLM_opNorm_le B hSymm hPos τ (1 / 2) (by norm_num) hBound,
    osTransferCLM_symm B hSymm hPos τ hτSymm (1 / 2) (by norm_num) hBound, fun t => ?_⟩
  have hpow := osTransferCLM_pow_inner_le B hSymm hPos τ (1 / 2) (by norm_num) hBound t up up
  rwa [hup_norm, mul_one, mul_one] at hpow

end

end EverythingIsALie.LatticeGauge
