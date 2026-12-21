/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic

/-!
# Abstract Poincaré–Steenrod–Wu Manifolds and Universal Cobordism Relations (`d = 1..5`)

1. **Abstract `𝔽₂`-Poincaré-Duality + Steenrod-Algebra + Wu-Formula Structure:**
   Defines `PoincareSteenrodManifold d`, capturing the graded commutative `𝔽₂`-cohomology algebra
   `H^*(M; 𝔽₂)` of a closed smooth `d`-manifold equipped with a nondegenerate top-degree evaluation
   `evalTop : A →ₗ[ZMod 2] ZMod 2`, Steenrod squares `Sq : ℕ → A →ₗ[ZMod 2] A` satisfying the
   Cartan formula and low-degree Adem relations (`Sq¹ Sq¹ = 0`, `Sq¹ Sq² = Sq³`, `Sq² Sq² = Sq³ Sq¹`),
   and Wu classes `v : ℕ → A` satisfying the Wu duality law `evalTop (Sq k x) = evalTop (v k * x)`.
   Stiefel–Whitney classes `w n := ∑_{i+j=n} Sq i (v j)` are defined by Wu's formula.
   Proves `v k = 0` for `2 k > d` directly from Poincaré nondegeneracy and `Sq k x = 0` (`k > deg x`),
   together with uniqueness of `v k` and `Sq¹ Sq³ = 0`.

2. **First-Principles Universal Wu–Adem Stiefel–Whitney Relations (`d = 1, 2, 3, 4, 5`):**
   Derives from Cartan, Adem, and Wu duality alone—holding for EVERY `M : PoincareSteenrodManifold d`:
   - `d = 1`: `w₁ = 0` and `evalTop w₁ = 0` (`𝔑₁ = 0`).
   - `d = 2`: `w₂ = w₁²` and `evalTop (w₁²) = evalTop w₂` (`dim ≤ 1`).
   - `d = 3`: `evalTop w₃ = 0 ∧ evalTop (w₁ w₂) = 0 ∧ evalTop (w₁³) = 0` (`𝔑₃ = 0`).
   - `d = 4`: `evalTop (w₁ w₃) = 0 ∧ evalTop (w₁² w₂) = 0 ∧ evalTop (w₄ + w₂² + w₁⁴) = 0` (`dim ≤ 2`).
   - `d = 5`: All six degree-5 numbers other than `w₂ w₃` vanish identically (`dim ≤ 1`), leaving
     `w₂ w₃[M⁵] = evalTop (Sq² Sq¹ v₂)` as the unique possibly nonzero 5D Stiefel–Whitney number;
     on every Spin 5-manifold (`w₁ = 0 ∧ w₂ = 0`), all positive-degree classes `w₁..w₅` and all 7
     degree-5 Stiefel–Whitney numbers vanish.

3. **Stiefel–Whitney Number Vectors and Subspaces (`d = 1..5`):**
   Defines `swVector1`..`swVector5` and their universal relation subspaces `swSubspace1`..`swSubspace5`,
   proving membership for every `PoincareSteenrodManifold d`.
-/

namespace EverythingIsALie.Topology.WuAdemCobordism

open scoped BigOperators

/-- Abstract mod-2 cohomology algebra `H^*(M; 𝔽₂)` of a closed smooth `d`-manifold equipped with
graded pieces, nondegenerate fundamental-class evaluation `evalTop`, Steenrod squares `Sq`
(Cartan formula and low-degree Adem relations), and Wu classes `v` satisfying Wu duality. -/
structure PoincareSteenrodManifold (d : ℕ) where
  /-- Underlying cohomology ring `H^*(M; 𝔽₂)`. -/
  A : Type
  /-- Commutative ring structure on `H^*(M; 𝔽₂)`. -/
  commRing : CommRing A
  /-- `𝔽₂`-algebra structure on `H^*(M; 𝔽₂)`. -/
  algebra : Algebra (ZMod 2) A
  /-- Homogeneous degree-`k` subspace `H^k(M; 𝔽₂)`. -/
  homog : ℕ → Submodule (ZMod 2) A
  /-- Unit `1` lies in degree `0`. -/
  one_mem_homog : (1 : A) ∈ homog 0
  /-- Cup product adds degrees: `H^i · H^j ⊆ H^{i+j}`. -/
  mul_mem_homog : ∀ {i j : ℕ} {x y : A}, x ∈ homog i → y ∈ homog j → x * y ∈ homog (i + j)
  /-- Cohomology vanishes above the manifold dimension `d`. -/
  homog_eq_zero_of_gt : ∀ {k : ℕ} {x : A}, d < k → x ∈ homog k → x = 0
  /-- Evaluation on the mod-2 fundamental class `[M] ∈ H_d(M; 𝔽₂)`. -/
  evalTop : A →ₗ[ZMod 2] ZMod 2
  /-- Fundamental-class evaluation vanishes on homogeneous classes of degree `k ≠ d`. -/
  evalTop_eq_zero_of_ne : ∀ {k : ℕ} {x : A}, k ≠ d → x ∈ homog k → evalTop x = 0
  /-- Poincaré duality nondegeneracy of the cup-product pairing `H^k × H^{d-k} → 𝔽₂`. -/
  poincare_nondeg : ∀ {k : ℕ} {x : A}, x ∈ homog k →
    (∀ y, y ∈ homog (d - k) → evalTop (x * y) = 0) → x = 0
  /-- Steenrod squares `Sq^i : H^*(M; 𝔽₂) → H^{*+i}(M; 𝔽₂)`. -/
  Sq : ℕ → A →ₗ[ZMod 2] A
  /-- `Sq^i` raises homogeneous degree by `i`. -/
  sq_mem_homog : ∀ {i k : ℕ} {x : A}, x ∈ homog k → Sq i x ∈ homog (k + i)
  /-- `Sq^0 = id`. -/
  sq_zero : ∀ x : A, Sq 0 x = x
  /-- `Sq^k x = x²` for `x ∈ H^k`. -/
  sq_self : ∀ {k : ℕ} {x : A}, x ∈ homog k → Sq k x = x ^ 2
  /-- `Sq^i x = 0` for `i > deg x`. -/
  sq_gt : ∀ {i k : ℕ} {x : A}, k < i → x ∈ homog k → Sq i x = 0
  /-- Cartan formula: `Sq^n(x y) = ∑_{i+j=n} Sq^i(x) Sq^j(y)`. -/
  cartan : ∀ (n : ℕ) (x y : A),
    Sq n (x * y) = ∑ i ∈ Finset.range (n + 1), Sq i x * Sq (n - i) y
  /-- Adem relation `Sq¹ Sq¹ = 0`. -/
  adem_1_1 : ∀ x : A, Sq 1 (Sq 1 x) = 0
  /-- Adem relation `Sq¹ Sq² = Sq³`. -/
  adem_1_2 : ∀ x : A, Sq 1 (Sq 2 x) = Sq 3 x
  /-- Adem relation `Sq² Sq² = Sq³ Sq¹`. -/
  adem_2_2 : ∀ x : A, Sq 2 (Sq 2 x) = Sq 3 (Sq 1 x)
  /-- Wu classes `v_k ∈ H^k(M; 𝔽₂)`. -/
  v : ℕ → A
  /-- `v_0 = 1`. -/
  v_zero : v 0 = 1
  /-- `v_k` is homogeneous of degree `k`. -/
  v_mem_homog : ∀ k : ℕ, v k ∈ homog k
  /-- Wu duality: `⟨Sq^k x, [M]⟩ = ⟨v_k ⌣ x, [M]⟩` for all `x ∈ H^{d-k}(M; 𝔽₂)`. -/
  wu_duality : ∀ {k : ℕ} {x : A}, k ≤ d → x ∈ homog (d - k) → evalTop (Sq k x) = evalTop (v k * x)

attribute [instance] PoincareSteenrodManifold.commRing PoincareSteenrodManifold.algebra

namespace PoincareSteenrodManifold

variable {d : ℕ} (M : PoincareSteenrodManifold d)

/-! ### Part 1: Characteristic-2, Steenrod, Wu, and Stiefel–Whitney Foundations -/

/-- Characteristic-2 cancellation in `H^*(M; 𝔽₂)`: `x + x = 0`. -/
theorem add_self_eq_zero (x : M.A) : x + x = 0 := by
  have h : x + x = ((2 : ZMod 2) • x) := by
    rw [show (2 : ZMod 2) = 1 + 1 by decide, add_smul, one_smul]
  rw [h, show (2 : ZMod 2) = 0 by decide, zero_smul]

/-- In characteristic 2, `a + b = 0 ↔ a = b`. -/
theorem add_eq_zero_iff (x y : M.A) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    calc x = x + (y + y) := by rw [M.add_self_eq_zero, add_zero]
      _ = (x + y) + y := by rw [add_assoc]
      _ = y := by rw [h, zero_add]
  · rintro rfl; exact M.add_self_eq_zero x

/-- Frobenius identity `(x + y)² = x² + y²` in `H^*(M; 𝔽₂)`. -/
theorem add_sq_eq (x y : M.A) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h : (x + y) ^ 2 = x ^ 2 + y ^ 2 + (x * y + x * y) := by ring
  rw [h, M.add_self_eq_zero, add_zero]

/-- Powers of homogeneous classes are homogeneous. -/
theorem pow_mem_homog {k : ℕ} {x : M.A} (hx : x ∈ M.homog k) : ∀ m : ℕ, x ^ m ∈ M.homog (m * k)
  | 0 => by simpa using M.one_mem_homog
  | m + 1 => by
    rw [pow_succ, show (m + 1) * k = m * k + k by ring]
    exact M.mul_mem_homog (pow_mem_homog hx m) hx

/-- `Sq^i(1) = 0` for all `i ≥ 1`. -/
theorem sq_one_of_pos {i : ℕ} (hi : 0 < i) : M.Sq i 1 = 0 :=
  M.sq_gt hi M.one_mem_homog

/-- Adem consequence `Sq¹ Sq³ = 0`, derived from `Sq¹ Sq² = Sq³` and `Sq¹ Sq¹ = 0`. -/
theorem adem_1_3 (x : M.A) : M.Sq 1 (M.Sq 3 x) = 0 := by
  rw [← M.adem_1_2, M.adem_1_1]

/-- Expanded Cartan formula for `Sq¹`. -/
theorem sq1_mul (x y : M.A) : M.Sq 1 (x * y) = x * M.Sq 1 y + M.Sq 1 x * y := by
  rw [M.cartan 1 x y, Finset.sum_range_succ, Finset.sum_range_one]
  simp [M.sq_zero]

/-- Expanded Cartan formula for `Sq²`. -/
theorem sq2_mul (x y : M.A) :
    M.Sq 2 (x * y) = x * M.Sq 2 y + M.Sq 1 x * M.Sq 1 y + M.Sq 2 x * y := by
  rw [M.cartan 2 x y, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [M.sq_zero]

/-- `Sq¹(x²) = 0` for every class `x ∈ H^*(M; 𝔽₂)`. -/
theorem sq1_sq_eq_zero (x : M.A) : M.Sq 1 (x ^ 2) = 0 := by
  rw [sq, M.sq1_mul, mul_comm (M.Sq 1 x) x, M.add_self_eq_zero]

/-- `Sq²(x²) = (Sq¹ x)²` for every degree-1 class `x ∈ H^1(M; 𝔽₂)`. -/
theorem sq2_sq_of_deg1 {x : M.A} (hx : x ∈ M.homog 1) : M.Sq 2 (x ^ 2) = x ^ 4 := by
  rw [sq, M.sq2_mul, M.sq_gt (by decide : 1 < 2) hx, M.sq_self hx]
  have h : x * 0 + x ^ 2 * x ^ 2 + 0 * x = x ^ 4 := by ring
  exact h

/-- `Sq²(x³) = x⁵` for every degree-1 class `x ∈ H^1(M; 𝔽₂)`. -/
theorem sq2_cube_of_deg1 {x : M.A} (hx : x ∈ M.homog 1) : M.Sq 2 (x ^ 3) = x ^ 5 := by
  rw [show x ^ 3 = x * x ^ 2 by ring, M.sq2_mul, M.sq2_sq_of_deg1 hx, M.sq1_sq_eq_zero,
    M.sq_gt (by decide : 1 < 2) hx]
  ring

/-- **Wu Vanishing Above Half-Dimension:** `v_k = 0` whenever `2 k > d`, proved directly from
Poincaré duality nondegeneracy, Wu duality, and `Sq^k y = 0` for `k > deg y`. -/
theorem v_eq_zero_of_two_mul_gt {k : ℕ} (hk : d < 2 * k) : M.v k = 0 := by
  by_cases hkd : d < k
  · exact M.homog_eq_zero_of_gt hkd (M.v_mem_homog k)
  · refine M.poincare_nondeg (M.v_mem_homog k) fun y hy => ?_
    rw [← M.wu_duality (by omega) hy, M.sq_gt (by omega) hy, map_zero]

/-- **Uniqueness of Wu Classes:** Any degree-`k` class satisfying Wu duality equals `v_k`. -/
theorem v_unique {k : ℕ} (hk : k ≤ d) {u : M.A} (hu : u ∈ M.homog k)
    (hdu : ∀ y, y ∈ M.homog (d - k) → M.evalTop (M.Sq k y) = M.evalTop (u * y)) :
    u = M.v k := by
  rw [← M.add_eq_zero_iff]
  refine M.poincare_nondeg (Submodule.add_mem _ hu (M.v_mem_homog k)) fun y hy => ?_
  rw [add_mul, map_add, ← hdu y hy, ← M.wu_duality hk hy]
  have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
  exact h2 _

/-- **Wu's Formula:** The `n`-th Stiefel–Whitney class `w_n = ∑_{i=0}^n Sq^i(v_{n-i})`. -/
def w (n : ℕ) : M.A :=
  ∑ i ∈ Finset.range (n + 1), M.Sq i (M.v (n - i))

/-- `w_n` is homogeneous of degree `n`. -/
theorem w_mem_homog (n : ℕ) : M.w n ∈ M.homog n := by
  refine Submodule.sum_mem _ fun i hi => ?_
  have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h := M.sq_mem_homog (i := i) (M.v_mem_homog (n - i))
  rwa [Nat.sub_add_cancel hle] at h

/-- `w_0 = 1`. -/
theorem w_zero : M.w 0 = 1 := by
  simp [w, M.sq_zero, M.v_zero]

/-- `w_1 = v_1`. -/
theorem w_one : M.w 1 = M.v 1 := by
  simp [w, Finset.sum_range_succ, M.sq_zero, M.v_zero, M.sq_one_of_pos (by decide : 0 < 1)]

/-- `w_2 = v_2 + v_1²`. -/
theorem w_two : M.w 2 = M.v 2 + M.v 1 ^ 2 := by
  simp [w, Finset.sum_range_succ, M.sq_zero, M.v_zero, M.sq_self (M.v_mem_homog 1),
    M.sq_one_of_pos (by decide : 0 < 2)]

/-- `v_2 = w_2 + w_1²`. -/
theorem v_two_eq : M.v 2 = M.w 2 + M.w 1 ^ 2 := by
  rw [M.w_two, M.w_one, add_assoc, M.add_self_eq_zero, add_zero]

/-- `w_3 = v_3 + Sq¹(v_2)`. -/
theorem w_three : M.w 3 = M.v 3 + M.Sq 1 (M.v 2) := by
  simp [w, Finset.sum_range_succ, M.sq_zero, M.v_zero,
    M.sq_gt (by decide : 1 < 2) (M.v_mem_homog 1),
    M.sq_one_of_pos (by decide : 0 < 3)]

/-- `w_4 = v_4 + Sq¹(v_3) + v_2²`. -/
theorem w_four : M.w 4 = M.v 4 + M.Sq 1 (M.v 3) + M.v 2 ^ 2 := by
  simp [w, Finset.sum_range_succ, M.sq_zero, M.v_zero,
    M.sq_self (M.v_mem_homog 2),
    M.sq_gt (by decide : 1 < 3) (M.v_mem_homog 1),
    M.sq_one_of_pos (by decide : 0 < 4)]

/-- `w_5 = v_5 + Sq¹(v_4) + Sq²(v_3)`. -/
theorem w_five : M.w 5 = M.v 5 + M.Sq 1 (M.v 4) + M.Sq 2 (M.v 3) := by
  simp [w, Finset.sum_range_succ, M.sq_zero, M.v_zero,
    M.sq_gt (by decide : 2 < 3) (M.v_mem_homog 2),
    M.sq_gt (by decide : 1 < 4) (M.v_mem_homog 1),
    M.sq_one_of_pos (by decide : 0 < 5)]

/-- Universal vanishing of `⟨v₁ z², [M]⟩` whenever `2 deg(z) + 1 = d`. -/
theorem evalTop_v1_mul_sq {k : ℕ} {z : M.A} (hz : z ∈ M.homog k) (hd : 2 * k + 1 = d) :
    M.evalTop (M.v 1 * z ^ 2) = 0 := by
  have hz2 : z ^ 2 ∈ M.homog (d - 1) := by
    have h := M.pow_mem_homog hz 2
    rwa [show 2 * k = d - 1 by omega] at h
  rw [← M.wu_duality (by omega) hz2, M.sq1_sq_eq_zero, map_zero]

/-! ### Part 2: Universal Wu–Adem Cobordism Relations Across Dimensions `d = 1, 2, 3, 4, 5` -/

/-- **Dimension 1 (`𝔑₁ = 0`):** Every closed 1-manifold has `w₁ = 0` and `w₁[M¹] = 0`. -/
theorem sw_relations_dim1 (M : PoincareSteenrodManifold 1) :
    M.w 1 = 0 ∧ M.evalTop (M.w 1) = 0 := by
  have hv1 : M.v 1 = 0 := M.v_eq_zero_of_two_mul_gt (by decide)
  have hw1 : M.w 1 = 0 := by rw [M.w_one, hv1]
  exact ⟨hw1, by rw [hw1, map_zero]⟩

/-- **Dimension 2 (`dim 𝔑₂ ≤ 1`):** Every closed 2-manifold satisfies `w₂ = w₁²` in `H²(M²; 𝔽₂)`
and `w₁²[M²] = w₂[M²]`. -/
theorem sw_relations_dim2 (M : PoincareSteenrodManifold 2) :
    M.w 2 = M.w 1 ^ 2 ∧ M.evalTop (M.w 1 ^ 2) = M.evalTop (M.w 2) := by
  have hv2 : M.v 2 = 0 := M.v_eq_zero_of_two_mul_gt (by decide)
  have hw2 : M.w 2 = M.w 1 ^ 2 := by rw [M.w_two, M.w_one, hv2, zero_add]
  exact ⟨hw2, by rw [hw2]⟩

/-- **Dimension 3 (`𝔑₃ = 0`):** Every closed 3-manifold has `w₃ = 0`, `w₂ = w₁²`, and all three
degree-3 Stiefel–Whitney numbers vanish identically. -/
theorem sw_relations_dim3 (M : PoincareSteenrodManifold 3) :
    M.evalTop (M.w 3) = 0 ∧ M.evalTop (M.w 1 * M.w 2) = 0 ∧ M.evalTop (M.w 1 ^ 3) = 0 := by
  have hv2 : M.v 2 = 0 := M.v_eq_zero_of_two_mul_gt (by decide)
  have hv3 : M.v 3 = 0 := M.v_eq_zero_of_two_mul_gt (by decide)
  have hw3 : M.w 3 = 0 := by rw [M.w_three, hv2, hv3, map_zero, add_zero]
  have hw2 : M.w 2 = M.w 1 ^ 2 := by rw [M.w_two, M.w_one, hv2, zero_add]
  have hw1_cube : M.evalTop (M.w 1 ^ 3) = 0 := by
    rw [M.w_one, show M.v 1 ^ 3 = M.v 1 * M.v 1 ^ 2 by ring]
    exact M.evalTop_v1_mul_sq (M.v_mem_homog 1) rfl
  refine ⟨by rw [hw3, map_zero], ?_, hw1_cube⟩
  rw [hw2, show M.w 1 * M.w 1 ^ 2 = M.w 1 ^ 3 by ring]
  exact hw1_cube

/-- **Dimension 4 (`dim 𝔑₄ ≤ 2`):** Every closed 4-manifold satisfies all three universal linear
relations among the five degree-4 Stiefel–Whitney numbers `(w₄, w₁w₃, w₂², w₁²w₂, w₁⁴)`:
`w₁ w₃[M⁴] = 0`, `w₁² w₂[M⁴] = 0`, and `(w₄ + w₂² + w₁⁴)[M⁴] = 0` (in fact `w₄ = w₂² + w₁⁴`
in `H⁴(M⁴; 𝔽₂)`). -/
theorem sw_relations_dim4 (M : PoincareSteenrodManifold 4) :
    M.evalTop (M.w 1 * M.w 3) = 0 ∧
    M.evalTop (M.w 1 ^ 2 * M.w 2) = 0 ∧
    M.evalTop (M.w 4 + M.w 2 ^ 2 + M.w 1 ^ 4) = 0 := by
  have hv3 : M.v 3 = 0 := M.v_eq_zero_of_two_mul_gt (by decide)
  have hv4 : M.v 4 = 0 := M.v_eq_zero_of_two_mul_gt (by decide)
  have hw3 : M.w 3 = M.Sq 1 (M.v 2) := by rw [M.w_three, hv3, zero_add]
  have hw4 : M.w 4 = M.v 2 ^ 2 := by rw [M.w_four, hv3, hv4, map_zero, zero_add, zero_add]
  have h13 : M.evalTop (M.w 1 * M.w 3) = 0 := by
    rw [M.w_one, hw3]
    have hdeg : M.Sq 1 (M.v 2) ∈ M.homog (4 - 1) := M.sq_mem_homog (i := 1) (M.v_mem_homog 2)
    rw [← M.wu_duality (by decide) hdeg, M.adem_1_1, map_zero]
  have h112 : M.evalTop (M.w 1 ^ 2 * M.w 2) = 0 := by
    rw [M.w_one, M.w_two, mul_add, map_add, mul_comm (M.v 1 ^ 2) (M.v 2)]
    have hdeg : M.v 1 ^ 2 ∈ M.homog (4 - 2) := M.pow_mem_homog (M.v_mem_homog 1) 2
    rw [← M.wu_duality (by decide) hdeg, M.sq2_sq_of_deg1 (M.v_mem_homog 1),
      show M.v 1 ^ 2 * M.v 1 ^ 2 = M.v 1 ^ 4 by ring, ← map_add, M.add_self_eq_zero, map_zero]
  have h421 : M.evalTop (M.w 4 + M.w 2 ^ 2 + M.w 1 ^ 4) = 0 := by
    have hclass : M.w 4 + M.w 2 ^ 2 + M.w 1 ^ 4 = 0 := by
      rw [hw4, M.v_two_eq, M.add_sq_eq, show (M.w 1 ^ 2) ^ 2 = M.w 1 ^ 4 by ring]
      calc M.w 2 ^ 2 + M.w 1 ^ 4 + M.w 2 ^ 2 + M.w 1 ^ 4
          = (M.w 2 ^ 2 + M.w 2 ^ 2) + (M.w 1 ^ 4 + M.w 1 ^ 4) := by ring
        _ = 0 := by rw [M.add_self_eq_zero, M.add_self_eq_zero, add_zero]
    rw [hclass, map_zero]
  exact ⟨h13, h112, h421⟩

/-- Every Spin 4-manifold (`w₁ = 0 ∧ w₂ = 0`) has `w₃ = 0`, `w₄ = 0`, and all 5 degree-4
Stiefel–Whitney numbers equal to `0`. -/
theorem sw_spin_dim4_vanish (M : PoincareSteenrodManifold 4) (h1 : M.w 1 = 0) (h2 : M.w 2 = 0) :
    M.w 3 = 0 ∧ M.w 4 = 0 ∧
    M.evalTop (M.w 4) = 0 ∧ M.evalTop (M.w 1 * M.w 3) = 0 ∧ M.evalTop (M.w 2 ^ 2) = 0 ∧
    M.evalTop (M.w 1 ^ 2 * M.w 2) = 0 ∧ M.evalTop (M.w 1 ^ 4) = 0 := by
  have hv2 : M.v 2 = 0 := by rw [M.v_two_eq, h1, h2]; simp
  have hv3 : M.v 3 = 0 := M.v_eq_zero_of_two_mul_gt (by decide)
  have hv4 : M.v 4 = 0 := M.v_eq_zero_of_two_mul_gt (by decide)
  have hw3 : M.w 3 = 0 := by rw [M.w_three, hv3, hv2, map_zero, add_zero]
  have hw4 : M.w 4 = 0 := by rw [M.w_four, hv4, hv3, hv2, map_zero]; simp
  refine ⟨hw3, hw4, by simp [hw4], by simp [h1], by simp [h2],
    by simp [h1], by simp [h1]⟩

/-- **Dimension 5 (`dim 𝔑₅ ≤ 1`):** Every closed 5-manifold satisfies all six universal vanishing
laws among the seven degree-5 Stiefel–Whitney numbers, leaving `w₂ w₃[M⁵]` as the unique possibly
nonzero Stiefel–Whitney number in dimension 5. -/
theorem sw_relations_dim5 (M : PoincareSteenrodManifold 5) :
    M.evalTop (M.w 5) = 0 ∧
    M.evalTop (M.w 1 * M.w 4) = 0 ∧
    M.evalTop (M.w 1 ^ 2 * M.w 3) = 0 ∧
    M.evalTop (M.w 1 * M.w 2 ^ 2) = 0 ∧
    M.evalTop (M.w 1 ^ 3 * M.w 2) = 0 ∧
    M.evalTop (M.w 1 ^ 5) = 0 := by
  have hv3 : M.v 3 = 0 := M.v_eq_zero_of_two_mul_gt (by decide)
  have hv4 : M.v 4 = 0 := M.v_eq_zero_of_two_mul_gt (by decide)
  have hv5 : M.v 5 = 0 := M.v_eq_zero_of_two_mul_gt (by decide)
  have hw3 : M.w 3 = M.Sq 1 (M.v 2) := by rw [M.w_three, hv3, zero_add]
  have hw4 : M.w 4 = M.v 2 ^ 2 := by rw [M.w_four, hv3, hv4, map_zero, zero_add, zero_add]
  have hw5 : M.w 5 = 0 := by rw [M.w_five, hv3, hv4, hv5, map_zero, map_zero, add_zero, add_zero]
  have h14 : M.evalTop (M.w 1 * M.w 4) = 0 := by
    rw [M.w_one, hw4]
    exact M.evalTop_v1_mul_sq (M.v_mem_homog 2) rfl
  have h122 : M.evalTop (M.w 1 * M.w 2 ^ 2) = 0 := by
    rw [M.w_one]
    exact M.evalTop_v1_mul_sq (M.w_mem_homog 2) rfl
  have h15 : M.evalTop (M.w 1 ^ 5) = 0 := by
    rw [M.w_one, show M.v 1 ^ 5 = M.v 1 * (M.v 1 ^ 2) ^ 2 by ring]
    exact M.evalTop_v1_mul_sq (M.pow_mem_homog (M.v_mem_homog 1) 2) rfl
  have hv2v13 : M.evalTop (M.v 2 * M.v 1 ^ 3) = 0 := by
    have hdeg : M.v 1 ^ 3 ∈ M.homog (5 - 2) := M.pow_mem_homog (M.v_mem_homog 1) 3
    rw [← M.wu_duality (by decide) hdeg, M.sq2_cube_of_deg1 (M.v_mem_homog 1), ← M.w_one]
    exact h15
  have h113 : M.evalTop (M.w 1 ^ 2 * M.w 3) = 0 := by
    rw [M.w_one, hw3]
    have hsq : M.Sq 1 (M.v 1 ^ 2 * M.v 2) = M.v 1 ^ 2 * M.Sq 1 (M.v 2) := by
      rw [M.sq1_mul, M.sq1_sq_eq_zero, zero_mul, add_zero]
    have hdeg : M.v 1 ^ 2 * M.v 2 ∈ M.homog (5 - 1) :=
      M.mul_mem_homog (M.pow_mem_homog (M.v_mem_homog 1) 2) (M.v_mem_homog 2)
    rw [← hsq, M.wu_duality (by decide) hdeg,
      show M.v 1 * (M.v 1 ^ 2 * M.v 2) = M.v 2 * M.v 1 ^ 3 by ring]
    exact hv2v13
  have h132 : M.evalTop (M.w 1 ^ 3 * M.w 2) = 0 := by
    rw [M.w_one, M.w_two, mul_add, map_add, mul_comm (M.v 1 ^ 3) (M.v 2), hv2v13, zero_add,
      show M.v 1 ^ 3 * M.v 1 ^ 2 = M.v 1 ^ 5 by ring, ← M.w_one]
    exact h15
  exact ⟨by rw [hw5, map_zero], h14, h113, h122, h132, h15⟩

/-- Universal Steenrod-Wu expression for the unique 5D cobordism invariant:
`w₂ w₃[M⁵] = ⟨Sq² Sq¹ v₂, [M⁵]⟩`. -/
theorem sw_dim5_w2w3_eq_sq2_sq1_v2 (M : PoincareSteenrodManifold 5) :
    M.evalTop (M.w 2 * M.w 3) = M.evalTop (M.Sq 2 (M.Sq 1 (M.v 2))) := by
  have hv3 : M.v 3 = 0 := M.v_eq_zero_of_two_mul_gt (by decide)
  have hw3 : M.w 3 = M.Sq 1 (M.v 2) := by rw [M.w_three, hv3, zero_add]
  have h113 := (sw_relations_dim5 M).2.2.1
  rw [M.w_two, add_mul, map_add, ← M.w_one, h113, add_zero, hw3]
  have hdeg : M.Sq 1 (M.v 2) ∈ M.homog (5 - 2) := M.sq_mem_homog (i := 1) (M.v_mem_homog 2)
  rw [← M.wu_duality (by decide) hdeg]

/-- **Spin 5-Manifold Vanishing Theorem:** Every Spin 5-manifold (`w₁ = 0 ∧ w₂ = 0`) has
`w₁ = w₂ = w₃ = w₄ = w₅ = 0` and ALL 7 degree-5 Stiefel–Whitney numbers (including `w₂ w₃`)
equal to `0`. -/
theorem sw_spin_dim5_vanish (M : PoincareSteenrodManifold 5) (h1 : M.w 1 = 0) (h2 : M.w 2 = 0) :
    (M.w 3 = 0 ∧ M.w 4 = 0 ∧ M.w 5 = 0) ∧
    (M.evalTop (M.w 5) = 0 ∧ M.evalTop (M.w 1 * M.w 4) = 0 ∧ M.evalTop (M.w 2 * M.w 3) = 0 ∧
      M.evalTop (M.w 1 ^ 2 * M.w 3) = 0 ∧ M.evalTop (M.w 1 * M.w 2 ^ 2) = 0 ∧
      M.evalTop (M.w 1 ^ 3 * M.w 2) = 0 ∧ M.evalTop (M.w 1 ^ 5) = 0) := by
  have hv2 : M.v 2 = 0 := by rw [M.v_two_eq, h1, h2]; simp
  have hv3 : M.v 3 = 0 := M.v_eq_zero_of_two_mul_gt (by decide)
  have hv4 : M.v 4 = 0 := M.v_eq_zero_of_two_mul_gt (by decide)
  have hv5 : M.v 5 = 0 := M.v_eq_zero_of_two_mul_gt (by decide)
  have hw3 : M.w 3 = 0 := by rw [M.w_three, hv3, hv2, map_zero, add_zero]
  have hw4 : M.w 4 = 0 := by rw [M.w_four, hv4, hv3, hv2, map_zero]; simp
  have hw5 : M.w 5 = 0 := by rw [M.w_five, hv5, hv4, hv3, map_zero, map_zero]; simp
  have h5 := sw_relations_dim5 M
  refine ⟨⟨hw3, hw4, hw5⟩, h5.1, h5.2.1, by simp [h2], h5.2.2.1, h5.2.2.2.1, h5.2.2.2.2.1,
    h5.2.2.2.2.2⟩

end PoincareSteenrodManifold

/-! ### Part 3: Stiefel–Whitney Number Vectors and Universal Relation Subspaces (`d = 1..5`) -/

/-- Degree-1 Stiefel–Whitney number vector `(w₁)`. -/
def swVector1 (M : PoincareSteenrodManifold 1) : Fin 1 → ZMod 2 :=
  ![M.evalTop (M.w 1)]

/-- Degree-2 Stiefel–Whitney number vector `(w₂, w₁²)`. -/
def swVector2 (M : PoincareSteenrodManifold 2) : Fin 2 → ZMod 2 :=
  ![M.evalTop (M.w 2), M.evalTop (M.w 1 ^ 2)]

/-- Degree-3 Stiefel–Whitney number vector `(w₃, w₁ w₂, w₁³)`. -/
def swVector3 (M : PoincareSteenrodManifold 3) : Fin 3 → ZMod 2 :=
  ![M.evalTop (M.w 3), M.evalTop (M.w 1 * M.w 2), M.evalTop (M.w 1 ^ 3)]

/-- Degree-4 Stiefel–Whitney number vector `(w₄, w₁ w₃, w₂², w₁² w₂, w₁⁴)`. -/
def swVector4 (M : PoincareSteenrodManifold 4) : Fin 5 → ZMod 2 :=
  ![M.evalTop (M.w 4), M.evalTop (M.w 1 * M.w 3), M.evalTop (M.w 2 ^ 2),
    M.evalTop (M.w 1 ^ 2 * M.w 2), M.evalTop (M.w 1 ^ 4)]

/-- Degree-5 Stiefel–Whitney number vector `(w₅, w₁ w₄, w₂ w₃, w₁² w₃, w₁ w₂², w₁³ w₂, w₁⁵)`. -/
def swVector5 (M : PoincareSteenrodManifold 5) : Fin 7 → ZMod 2 :=
  ![M.evalTop (M.w 5), M.evalTop (M.w 1 * M.w 4), M.evalTop (M.w 2 * M.w 3),
    M.evalTop (M.w 1 ^ 2 * M.w 3), M.evalTop (M.w 1 * M.w 2 ^ 2),
    M.evalTop (M.w 1 ^ 3 * M.w 2), M.evalTop (M.w 1 ^ 5)]

/-- Universal Wu–Adem relation subspace in dimension 1 (`w₁ = 0`, dimension `0`). -/
def swSubspace1 : Submodule (ZMod 2) (Fin 1 → ZMod 2) where
  carrier := {v | v 0 = 0}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    change a 0 = 0 at ha; change b 0 = 0 at hb
    change a 0 + b 0 = 0; rw [ha, hb, add_zero]
  smul_mem' c {x} hx := by
    change x 0 = 0 at hx; change c * x 0 = 0; rw [hx, mul_zero]

/-- Universal Wu–Adem relation subspace in dimension 2 (`w₂ = w₁²`, dimension `1`). -/
def swSubspace2 : Submodule (ZMod 2) (Fin 2 → ZMod 2) where
  carrier := {v | v 0 = v 1}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    change a 0 = a 1 at ha; change b 0 = b 1 at hb
    change a 0 + b 0 = a 1 + b 1; rw [ha, hb]
  smul_mem' c {x} hx := by
    change x 0 = x 1 at hx; change c * x 0 = c * x 1; rw [hx]

/-- Universal Wu–Adem relation subspace in dimension 3 (all 3 numbers vanish, dimension `0`). -/
def swSubspace3 : Submodule (ZMod 2) (Fin 3 → ZMod 2) where
  carrier := {v | v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0}
  zero_mem' := ⟨rfl, rfl, rfl⟩
  add_mem' {a b} ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], by simp [ha.2.2, hb.2.2]⟩
  smul_mem' c {x} hx := ⟨by simp [hx.1], by simp [hx.2.1], by simp [hx.2.2]⟩

/-- Universal Wu–Adem relation subspace in dimension 4 (`w₁w₃ = 0`, `w₁²w₂ = 0`,
`w₄ + w₂² + w₁⁴ = 0`, dimension `2`). -/
def swSubspace4 : Submodule (ZMod 2) (Fin 5 → ZMod 2) where
  carrier := {v | v 1 = 0 ∧ v 3 = 0 ∧ v 0 + v 2 + v 4 = 0}
  zero_mem' := ⟨rfl, rfl, rfl⟩
  add_mem' {a b} ha hb := by
    refine ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], ?_⟩
    change (a 0 + b 0) + (a 2 + b 2) + (a 4 + b 4) = 0
    calc (a 0 + b 0) + (a 2 + b 2) + (a 4 + b 4)
        = (a 0 + a 2 + a 4) + (b 0 + b 2 + b 4) := by ring
      _ = 0 := by rw [ha.2.2, hb.2.2, add_zero]
  smul_mem' c {x} hx := by
    refine ⟨by simp [hx.1], by simp [hx.2.1], ?_⟩
    change c * x 0 + c * x 2 + c * x 4 = 0
    rw [← mul_add, ← mul_add, hx.2.2, mul_zero]

/-- Universal Wu–Adem relation subspace in dimension 5 (all 6 entries other than `w₂w₃` vanish,
dimension `1`). -/
def swSubspace5 : Submodule (ZMod 2) (Fin 7 → ZMod 2) where
  carrier := {v | v 0 = 0 ∧ v 1 = 0 ∧ v 3 = 0 ∧ v 4 = 0 ∧ v 5 = 0 ∧ v 6 = 0}
  zero_mem' := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  add_mem' {a b} ha hb :=
    ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], by simp [ha.2.2.1, hb.2.2.1],
     by simp [ha.2.2.2.1, hb.2.2.2.1], by simp [ha.2.2.2.2.1, hb.2.2.2.2.1],
     by simp [ha.2.2.2.2.2, hb.2.2.2.2.2]⟩
  smul_mem' c {x} hx :=
    ⟨by simp [hx.1], by simp [hx.2.1], by simp [hx.2.2.1], by simp [hx.2.2.2.1],
     by simp [hx.2.2.2.2.1], by simp [hx.2.2.2.2.2]⟩

theorem swVector1_mem (M : PoincareSteenrodManifold 1) : swVector1 M ∈ swSubspace1 :=
  (M.sw_relations_dim1).2

theorem swVector2_mem (M : PoincareSteenrodManifold 2) : swVector2 M ∈ swSubspace2 :=
  (M.sw_relations_dim2).2.symm

theorem swVector3_mem (M : PoincareSteenrodManifold 3) : swVector3 M ∈ swSubspace3 :=
  M.sw_relations_dim3

theorem swVector4_mem (M : PoincareSteenrodManifold 4) : swVector4 M ∈ swSubspace4 := by
  have h := M.sw_relations_dim4
  refine ⟨h.1, h.2.1, ?_⟩
  simpa [swVector4, map_add] using h.2.2

theorem swVector5_mem (M : PoincareSteenrodManifold 5) : swVector5 M ∈ swSubspace5 :=
  M.sw_relations_dim5

theorem swVector1_eq_zero (M : PoincareSteenrodManifold 1) : swVector1 M = 0 := by
  ext i; fin_cases i; exact (M.sw_relations_dim1).2

theorem swVector3_eq_zero (M : PoincareSteenrodManifold 3) : swVector3 M = 0 := by
  have h := M.sw_relations_dim3
  ext i; fin_cases i <;> simp [swVector3, h.1, h.2.1, h.2.2]

theorem swSubspace1_eq_bot : swSubspace1 = ⊥ := by
  ext v; constructor
  · intro hv; ext i; fin_cases i; exact hv
  · intro hv; rw [Submodule.mem_bot] at hv; rw [hv]; rfl

theorem swSubspace3_eq_bot : swSubspace3 = ⊥ := by
  ext v; constructor
  · intro hv; ext i; fin_cases i; exact hv.1; exact hv.2.1; exact hv.2.2
  · intro hv; rw [Submodule.mem_bot] at hv; rw [hv]; exact ⟨rfl, rfl, rfl⟩

end EverythingIsALie.Topology.WuAdemCobordism
