/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Topology.Cobordism.WuAdemCobordismRelations

/-!
# Universal Wu–Adem Cobordism Relations in Dimensions 6 and 7

Derives from Cartan, low-degree Adem relations (`Sq¹ Sq¹ = 0`, `Sq¹ Sq² = Sq³`,
`Sq² Sq² = Sq³ Sq¹`), and Wu duality alone—holding for EVERY `M : PoincareSteenrodManifold d`:
- **`d = 6` (`dim 𝔑₆ ≤ 3`):** All 8 universal linear relations among the 11 degree-6 Stiefel–Whitney
  numbers (`w₁w₅ = w₁²w₄ = w₁²w₂² = w₆`, `w₂w₄ = w₁⁴w₂ = w₁³w₃ = w₁⁶`, and `w₁w₂w₃ = w₂³ = w₃²`).
- **`d = 7` (`dim 𝔑₇ ≤ 1`):** All 14 universal linear relations among the 15 degree-7 Stiefel–Whitney
  numbers: 12 numbers vanish identically (`w₇`, `w₁w₆`, `w₃w₄`, `w₁²w₅`, `w₁w₃²`, `w₂²w₃`, `w₁³w₄`,
  `w₁w₂³`, `w₁⁴w₃`, `w₁³w₂²`, `w₁⁵w₂`, `w₁⁷`), while the remaining 3 satisfy
  `w₁ w₂ w₄ = w₁² w₂ w₃ = w₂ w₅`.

Defines `swVector6`, `swVector7`, `swSubspace6`, `swSubspace7`, and proves universal membership.
-/

namespace EverythingIsALie.Topology.WuAdemCobordism

open scoped BigOperators

namespace PoincareSteenrodManifold

variable {d : ℕ} (M : PoincareSteenrodManifold d)

/-- `w₆ = v₆ + Sq¹(v₅) + Sq²(v₄) + v₃²`. -/
theorem w_six : M.w 6 = M.v 6 + M.Sq 1 (M.v 5) + M.Sq 2 (M.v 4) + M.v 3 ^ 2 := by
  simp [w, Finset.sum_range_succ, M.sq_zero, M.v_zero, M.sq_self (M.v_mem_homog 3),
    M.sq_gt (by decide : 2 < 4) (M.v_mem_homog 2), M.sq_gt (by decide : 1 < 5) (M.v_mem_homog 1),
    M.sq_one_of_pos (by decide : 0 < 6)]

/-- `w₇ = v₇ + Sq¹(v₆) + Sq²(v₅) + Sq³(v₄)`. -/
theorem w_seven : M.w 7 = M.v 7 + M.Sq 1 (M.v 6) + M.Sq 2 (M.v 5) + M.Sq 3 (M.v 4) := by
  simp [w, Finset.sum_range_succ, M.sq_zero, M.v_zero,
    M.sq_gt (by decide : 3 < 4) (M.v_mem_homog 3), M.sq_gt (by decide : 2 < 5) (M.v_mem_homog 2),
    M.sq_gt (by decide : 1 < 6) (M.v_mem_homog 1), M.sq_one_of_pos (by decide : 0 < 7)]

/-- Expanded Cartan formula for `Sq³`. -/
theorem sq3_mul (x y : M.A) :
    M.Sq 3 (x * y) = x * M.Sq 3 y + M.Sq 1 x * M.Sq 2 y + M.Sq 2 x * M.Sq 1 y + M.Sq 3 x * y := by
  rw [M.cartan 3 x y, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp [M.sq_zero]

private theorem sq1_cube_of_deg1 {x : M.A} (hx : x ∈ M.homog 1) : M.Sq 1 (x ^ 3) = x ^ 4 := by
  rw [show x ^ 3 = x * x ^ 2 by ring, M.sq1_mul, M.sq1_sq_eq_zero, M.sq_self hx]; ring

private theorem sq2_pow4_of_deg1 {x : M.A} (hx : x ∈ M.homog 1) : M.Sq 2 (x ^ 4) = 0 := by
  rw [show x ^ 4 = x ^ 2 * x ^ 2 by ring, M.sq2_mul, M.sq2_sq_of_deg1 hx, M.sq1_sq_eq_zero]
  rw [mul_zero, add_zero, mul_comm (x ^ 4) (x ^ 2), M.add_self_eq_zero]

private theorem sq3_pow4_of_deg1 {x : M.A} (hx : x ∈ M.homog 1) : M.Sq 3 (x ^ 4) = 0 := by
  rw [show x ^ 4 = x ^ 2 * x ^ 2 by ring, M.sq3_mul, M.sq1_sq_eq_zero,
    M.sq_gt (by decide : 2 < 3) (M.pow_mem_homog hx 2)]
  simp

private theorem sq2_pow5_of_deg1 {x : M.A} (hx : x ∈ M.homog 1) : M.Sq 2 (x ^ 5) = 0 := by
  rw [show x ^ 5 = x * x ^ 4 by ring, M.sq2_mul, M.sq2_pow4_of_deg1 hx,
    show x ^ 4 = (x ^ 2) ^ 2 by ring, M.sq1_sq_eq_zero, M.sq_gt (by decide : 1 < 2) hx]
  simp

private theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

/-- **Dimension 6 (`dim 𝔑₆ ≤ 3`):** All 8 universal linear relations among the 11 degree-6
Stiefel–Whitney numbers, proved directly from Cartan, Adem, and Wu duality. -/
theorem sw_relations_dim6 (M : PoincareSteenrodManifold 6) :
    M.evalTop (M.w 1 * M.w 5) = M.evalTop (M.w 6) ∧
    M.evalTop (M.w 1 ^ 2 * M.w 4) = M.evalTop (M.w 6) ∧
    M.evalTop (M.w 1 ^ 2 * M.w 2 ^ 2) = M.evalTop (M.w 6) ∧
    M.evalTop (M.w 2 * M.w 4) = M.evalTop (M.w 1 ^ 6) ∧
    M.evalTop (M.w 1 ^ 4 * M.w 2) = M.evalTop (M.w 1 ^ 6) ∧
    M.evalTop (M.w 1 ^ 3 * M.w 3) = M.evalTop (M.w 1 ^ 6) ∧
    M.evalTop (M.w 1 * M.w 2 * M.w 3) = M.evalTop (M.w 3 ^ 2) ∧
    M.evalTop (M.w 2 ^ 3) = M.evalTop (M.w 3 ^ 2) := by
  have hv4 : M.v 4 = 0 := M.v_eq_zero_of_two_mul_gt (by decide)
  have hv5 : M.v 5 = 0 := M.v_eq_zero_of_two_mul_gt (by decide)
  have hv6 : M.v 6 = 0 := M.v_eq_zero_of_two_mul_gt (by decide)
  have hw4 : M.w 4 = M.Sq 1 (M.v 3) + M.v 2 ^ 2 := by rw [M.w_four, hv4, zero_add]
  have hw5 : M.w 5 = M.Sq 2 (M.v 3) := by rw [M.w_five, hv5, hv4, map_zero, add_zero, zero_add]
  have hw6 : M.w 6 = M.v 3 ^ 2 := by
    rw [M.w_six, hv6, hv5, hv4, map_zero, map_zero, add_zero, add_zero, zero_add]
  have h15 : M.evalTop (M.w 1 * M.w 5) = M.evalTop (M.w 6) := by
    rw [M.w_one, hw5, hw6, ← M.wu_duality (by decide) (M.sq_mem_homog (i := 2) (M.v_mem_homog 3)),
      M.adem_1_2, M.sq_self (M.v_mem_homog 3)]
  have hv1sq2v3 : M.evalTop (M.v 1 * M.Sq 2 (M.v 3)) = M.evalTop (M.v 3 ^ 2) := by
    rw [← M.w_one, ← hw5, h15, hw6]
  have hv14v2 : M.evalTop (M.v 2 * M.v 1 ^ 4) = 0 := by
    rw [← M.wu_duality (by decide) (M.pow_mem_homog (M.v_mem_homog 1) 4),
      M.sq2_pow4_of_deg1 (M.v_mem_homog 1), map_zero]
  have h142 : M.evalTop (M.w 1 ^ 4 * M.w 2) = M.evalTop (M.w 1 ^ 6) := by
    rw [M.w_one, M.w_two, mul_add, map_add, mul_comm (M.v 1 ^ 4) (M.v 2), hv14v2, zero_add,
      show M.v 1 ^ 4 * M.v 1 ^ 2 = M.v 1 ^ 6 by ring]
  have hv13v3 : M.evalTop (M.v 1 ^ 3 * M.v 3) = M.evalTop (M.v 1 ^ 6) := by
    rw [mul_comm, ← M.wu_duality (by decide) (M.pow_mem_homog (M.v_mem_homog 1) 3),
      M.sq_self (M.pow_mem_homog (M.v_mem_homog 1) 3), show (M.v 1 ^ 3) ^ 2 = M.v 1 ^ 6 by ring]
  have hv12sq1v3 : M.evalTop (M.v 1 ^ 2 * M.Sq 1 (M.v 3)) = M.evalTop (M.v 1 ^ 6) := by
    have hsq : M.Sq 1 (M.v 1 ^ 2 * M.v 3) = M.v 1 ^ 2 * M.Sq 1 (M.v 3) := by
      rw [M.sq1_mul, M.sq1_sq_eq_zero, zero_mul, add_zero]
    rw [← hsq, M.wu_duality (by decide) (M.mul_mem_homog (M.pow_mem_homog (M.v_mem_homog 1) 2) (M.v_mem_homog 3)),
      show M.v 1 * (M.v 1 ^ 2 * M.v 3) = M.v 1 ^ 3 * M.v 3 by ring, hv13v3]
  have hv123_a : M.evalTop (M.v 1 * M.v 2 * M.v 3) = M.evalTop (M.v 1 ^ 2 * M.v 2 ^ 2) := by
    rw [show M.v 1 * M.v 2 * M.v 3 = M.v 3 * (M.v 1 * M.v 2) by ring,
      ← M.wu_duality (by decide) (M.mul_mem_homog (M.v_mem_homog 1) (M.v_mem_homog 2)),
      M.sq3_mul, M.sq_gt (by decide : 2 < 3) (M.v_mem_homog 2), M.sq_self (M.v_mem_homog 1),
      M.sq_self (M.v_mem_homog 2), M.sq_gt (by decide : 1 < 2) (M.v_mem_homog 1),
      M.sq_gt (by decide : 1 < 3) (M.v_mem_homog 1)]
    simp
  have hv123_b : M.evalTop (M.v 1 * M.v 2 * M.v 3) = M.evalTop (M.v 3 ^ 2) + M.evalTop (M.v 1 ^ 6) := by
    rw [show M.v 1 * M.v 2 * M.v 3 = M.v 2 * (M.v 1 * M.v 3) by ring,
      ← M.wu_duality (by decide) (M.mul_mem_homog (M.v_mem_homog 1) (M.v_mem_homog 3)),
      M.sq2_mul, M.sq_self (M.v_mem_homog 1), M.sq_gt (by decide : 1 < 2) (M.v_mem_homog 1),
      zero_mul, add_zero, map_add, hv1sq2v3, hv12sq1v3]
  have hv12v22 : M.evalTop (M.v 1 ^ 2 * M.v 2 ^ 2) = M.evalTop (M.v 3 ^ 2) + M.evalTop (M.v 1 ^ 6) :=
    hv123_a.symm.trans hv123_b
  have h1222 : M.evalTop (M.w 1 ^ 2 * M.w 2 ^ 2) = M.evalTop (M.w 6) := by
    rw [M.w_one, M.w_two, M.add_sq_eq, mul_add, map_add, hv12v22, hw6,
      show M.v 1 ^ 2 * (M.v 1 ^ 2) ^ 2 = M.v 1 ^ 6 by ring, add_assoc, zmod2_add_self, add_zero]
  have h124 : M.evalTop (M.w 1 ^ 2 * M.w 4) = M.evalTop (M.w 6) := by
    rw [M.w_one, hw4, mul_add, map_add, hv12sq1v3, hv12v22, hw6, add_left_comm, zmod2_add_self, add_zero]
  have hv13sq1v2 : M.evalTop (M.v 1 ^ 3 * M.Sq 1 (M.v 2)) = 0 := by
    have hsq : M.Sq 1 (M.v 1 ^ 3 * M.v 2) = M.v 1 ^ 3 * M.Sq 1 (M.v 2) + M.v 2 * M.v 1 ^ 4 := by
      rw [M.sq1_mul, M.sq1_cube_of_deg1 (M.v_mem_homog 1), mul_comm (M.v 1 ^ 4) (M.v 2)]
    have htop := congrArg M.evalTop hsq
    rw [M.wu_duality (by decide) (M.mul_mem_homog (M.pow_mem_homog (M.v_mem_homog 1) 3) (M.v_mem_homog 2)),
      show M.v 1 * (M.v 1 ^ 3 * M.v 2) = M.v 2 * M.v 1 ^ 4 by ring, hv14v2, map_add, hv14v2, add_zero] at htop
    exact htop.symm
  have h133 : M.evalTop (M.w 1 ^ 3 * M.w 3) = M.evalTop (M.w 1 ^ 6) := by
    rw [M.w_one, M.w_three, mul_add, map_add, hv13v3, hv13sq1v2, add_zero]
  have hsq1v2_sq : M.evalTop (M.Sq 1 (M.v 2) ^ 2) = M.evalTop (M.v 2 ^ 3) := by
    rw [← M.sq_self (M.sq_mem_homog (i := 1) (M.v_mem_homog 2)), ← M.adem_2_2,
      M.sq_self (M.v_mem_homog 2), M.wu_duality (by decide) (M.pow_mem_homog (M.v_mem_homog 2) 2),
      show M.v 2 * M.v 2 ^ 2 = M.v 2 ^ 3 by ring]
  have hv3sq1v2 : M.evalTop (M.v 3 * M.Sq 1 (M.v 2)) = M.evalTop (M.v 2 ^ 3) := by
    rw [← M.wu_duality (by decide) (M.sq_mem_homog (i := 1) (M.v_mem_homog 2)),
      M.sq_self (M.sq_mem_homog (i := 1) (M.v_mem_homog 2)), hsq1v2_sq]
  have hv2sq1v3 : M.evalTop (M.v 2 * M.Sq 1 (M.v 3)) =
      M.evalTop (M.v 3 ^ 2) + M.evalTop (M.v 1 ^ 6) + M.evalTop (M.v 2 ^ 3) := by
    have hsq : M.Sq 1 (M.v 2 * M.v 3) = M.v 2 * M.Sq 1 (M.v 3) + M.v 3 * M.Sq 1 (M.v 2) := by
      rw [M.sq1_mul, mul_comm (M.Sq 1 (M.v 2)) (M.v 3)]
    have htop := congrArg M.evalTop hsq
    rw [M.wu_duality (by decide) (M.mul_mem_homog (M.v_mem_homog 2) (M.v_mem_homog 3)),
      show M.v 1 * (M.v 2 * M.v 3) = M.v 1 * M.v 2 * M.v 3 by ring, hv123_b, map_add, hv3sq1v2] at htop
    have hz : ∀ a b c : ZMod 2, a = b + c → b = a + c := by decide
    exact hz _ _ _ htop
  have h24 : M.evalTop (M.w 2 * M.w 4) = M.evalTop (M.w 1 ^ 6) := by
    have hsplit : M.w 2 * M.w 4 = M.v 2 * M.Sq 1 (M.v 3) + M.v 2 ^ 3 + M.w 1 ^ 2 * M.w 4 := by
      rw [M.w_two, M.w_one, hw4]; ring
    rw [hsplit, map_add, map_add, hv2sq1v3, h124, hw6, M.w_one]
    have hz : ∀ a b c : ZMod 2, a + b + c + c + a = b := by decide
    exact hz _ _ _
  have hw3sq : M.evalTop (M.w 3 ^ 2) = M.evalTop (M.v 3 ^ 2) + M.evalTop (M.v 2 ^ 3) := by
    rw [M.w_three, M.add_sq_eq, map_add, hsq1v2_sq]
  have h23 : M.evalTop (M.w 2 ^ 3) = M.evalTop (M.w 3 ^ 2) := by
    have hcube : M.w 2 ^ 3 = M.v 2 ^ 3 + M.v 1 ^ 2 * M.v 2 ^ 2 + M.v 2 * M.v 1 ^ 4 + M.v 1 ^ 6 := by
      rw [M.w_two, show (M.v 2 + M.v 1 ^ 2) ^ 3 = M.v 2 ^ 3 + M.v 1 ^ 2 * M.v 2 ^ 2 +
        M.v 2 * M.v 1 ^ 4 + M.v 1 ^ 6 + ((M.v 1 ^ 2 * M.v 2 ^ 2 + M.v 1 ^ 2 * M.v 2 ^ 2) +
        (M.v 2 * M.v 1 ^ 4 + M.v 2 * M.v 1 ^ 4)) by ring,
        M.add_self_eq_zero, M.add_self_eq_zero, add_zero, add_zero]
    rw [hcube, map_add, map_add, map_add, hv12v22, hv14v2, hw3sq]
    have hz : ∀ a b c : ZMod 2, a + (b + c) + 0 + c = b + a := by decide
    exact hz _ _ _
  have h123 : M.evalTop (M.w 1 * M.w 2 * M.w 3) = M.evalTop (M.w 3 ^ 2) := by
    have hsplit : M.w 1 * M.w 2 * M.w 3 =
        M.v 1 * M.v 2 * M.v 3 + M.v 1 * (M.v 2 * M.Sq 1 (M.v 2)) + M.w 1 ^ 3 * M.w 3 := by
      rw [M.w_two, M.w_one, M.w_three]; ring
    have hmid : M.evalTop (M.v 1 * (M.v 2 * M.Sq 1 (M.v 2))) = M.evalTop (M.v 2 ^ 3) := by
      rw [← M.wu_duality (by decide) (M.mul_mem_homog (M.v_mem_homog 2) (M.sq_mem_homog (i := 1) (M.v_mem_homog 2))),
        M.sq1_mul, M.adem_1_1, mul_zero, zero_add, ← sq, hsq1v2_sq]
    rw [hsplit, map_add, map_add, hv123_b, hmid, h133, M.w_one, hw3sq]
    have hz : ∀ a b c : ZMod 2, a + b + c + b = a + c := by decide
    exact hz _ _ _
  exact ⟨h15, h124, h1222, h24, h142, h133, h123, h23⟩

/-- **Dimension 7 (`dim 𝔑₇ ≤ 1`):** All 14 universal linear relations among the 15 degree-7
Stiefel–Whitney numbers (12 vanishing numbers and `w₁ w₂ w₄ = w₁² w₂ w₃ = w₂ w₅`), proved directly
from Cartan, Adem, and Wu duality. -/
theorem sw_relations_dim7 (M : PoincareSteenrodManifold 7) :
    M.evalTop (M.w 7) = 0 ∧ M.evalTop (M.w 1 * M.w 6) = 0 ∧
    M.evalTop (M.w 3 * M.w 4) = 0 ∧ M.evalTop (M.w 1 ^ 2 * M.w 5) = 0 ∧
    M.evalTop (M.w 1 * M.w 3 ^ 2) = 0 ∧ M.evalTop (M.w 2 ^ 2 * M.w 3) = 0 ∧
    M.evalTop (M.w 1 ^ 3 * M.w 4) = 0 ∧ M.evalTop (M.w 1 * M.w 2 ^ 3) = 0 ∧
    M.evalTop (M.w 1 ^ 4 * M.w 3) = 0 ∧ M.evalTop (M.w 1 ^ 3 * M.w 2 ^ 2) = 0 ∧
    M.evalTop (M.w 1 ^ 5 * M.w 2) = 0 ∧ M.evalTop (M.w 1 ^ 7) = 0 ∧
    M.evalTop (M.w 1 * M.w 2 * M.w 4) = M.evalTop (M.w 2 * M.w 5) ∧
    M.evalTop (M.w 1 ^ 2 * M.w 2 * M.w 3) = M.evalTop (M.w 2 * M.w 5) := by
  have hv4 : M.v 4 = 0 := M.v_eq_zero_of_two_mul_gt (by decide)
  have hv5 : M.v 5 = 0 := M.v_eq_zero_of_two_mul_gt (by decide)
  have hv6 : M.v 6 = 0 := M.v_eq_zero_of_two_mul_gt (by decide)
  have hv7 : M.v 7 = 0 := M.v_eq_zero_of_two_mul_gt (by decide)
  have hw4 : M.w 4 = M.Sq 1 (M.v 3) + M.v 2 ^ 2 := by rw [M.w_four, hv4, zero_add]
  have hw5 : M.w 5 = M.Sq 2 (M.v 3) := by rw [M.w_five, hv5, hv4, map_zero, add_zero, zero_add]
  have hw6 : M.w 6 = M.v 3 ^ 2 := by
    rw [M.w_six, hv6, hv5, hv4, map_zero, map_zero, add_zero, add_zero, zero_add]
  have hw7 : M.w 7 = 0 := by rw [M.w_seven, hv7, hv6, hv5, hv4, map_zero, map_zero, map_zero]; simp
  have h16 : M.evalTop (M.w 1 * M.w 6) = 0 := by rw [M.w_one, hw6]; exact M.evalTop_v1_mul_sq (M.v_mem_homog 3) rfl
  have h133 : M.evalTop (M.w 1 * M.w 3 ^ 2) = 0 := by rw [M.w_one]; exact M.evalTop_v1_mul_sq (M.w_mem_homog 3) rfl
  have h17 : M.evalTop (M.w 1 ^ 7) = 0 := by
    rw [M.w_one, show M.v 1 ^ 7 = M.v 1 * (M.v 1 ^ 3) ^ 2 by ring]
    exact M.evalTop_v1_mul_sq (M.pow_mem_homog (M.v_mem_homog 1) 3) rfl
  have h1322 : M.evalTop (M.w 1 ^ 3 * M.w 2 ^ 2) = 0 := by
    rw [M.w_one, show M.v 1 ^ 3 * M.w 2 ^ 2 = M.v 1 * (M.v 1 * M.w 2) ^ 2 by ring]
    exact M.evalTop_v1_mul_sq (M.mul_mem_homog (M.v_mem_homog 1) (M.w_mem_homog 2)) rfl
  have hv15v2 : M.evalTop (M.v 1 ^ 5 * M.v 2) = 0 := by
    rw [mul_comm, ← M.wu_duality (by decide) (M.pow_mem_homog (M.v_mem_homog 1) 5),
      M.sq2_pow5_of_deg1 (M.v_mem_homog 1), map_zero]
  have h152 : M.evalTop (M.w 1 ^ 5 * M.w 2) = 0 := by
    rw [M.w_one, M.w_two, mul_add, map_add, hv15v2, zero_add,
      show M.v 1 ^ 5 * M.v 1 ^ 2 = M.v 1 ^ 7 by ring, ← M.w_one, h17]
  have hv14v3 : M.evalTop (M.v 1 ^ 4 * M.v 3) = 0 := by
    rw [mul_comm, ← M.wu_duality (by decide) (M.pow_mem_homog (M.v_mem_homog 1) 4),
      M.sq3_pow4_of_deg1 (M.v_mem_homog 1), map_zero]
  have hv14sq1v2 : M.evalTop (M.v 1 ^ 4 * M.Sq 1 (M.v 2)) = 0 := by
    have hsq : M.Sq 1 (M.v 1 ^ 4 * M.v 2) = M.v 1 ^ 4 * M.Sq 1 (M.v 2) := by
      rw [M.sq1_mul, show M.v 1 ^ 4 = (M.v 1 ^ 2) ^ 2 by ring, M.sq1_sq_eq_zero, zero_mul, add_zero]
    rw [← hsq, M.wu_duality (by decide) (M.mul_mem_homog (M.pow_mem_homog (M.v_mem_homog 1) 4) (M.v_mem_homog 2)),
      show M.v 1 * (M.v 1 ^ 4 * M.v 2) = M.v 1 ^ 5 * M.v 2 by ring, hv15v2]
  have h143 : M.evalTop (M.w 1 ^ 4 * M.w 3) = 0 := by
    rw [M.w_one, M.w_three, mul_add, map_add, hv14v3, hv14sq1v2, add_zero]
  have hv12v2v3 : M.evalTop (M.v 1 ^ 2 * M.v 2 * M.v 3) = 0 := by
    rw [mul_comm, ← M.wu_duality (by decide) (M.mul_mem_homog (M.pow_mem_homog (M.v_mem_homog 1) 2) (M.v_mem_homog 2)),
      M.sq3_mul, M.sq_gt (by decide : 2 < 3) (M.v_mem_homog 2), M.sq1_sq_eq_zero,
      M.sq2_sq_of_deg1 (M.v_mem_homog 1), M.sq_gt (by decide : 2 < 3) (M.pow_mem_homog (M.v_mem_homog 1) 2)]
    simp [hv14sq1v2]
  have h125 : M.evalTop (M.w 1 ^ 2 * M.w 5) = 0 := by
    have hsq : M.Sq 2 (M.v 1 ^ 2 * M.v 3) = M.v 1 ^ 2 * M.Sq 2 (M.v 3) + M.v 1 ^ 4 * M.v 3 := by
      rw [M.sq2_mul, M.sq1_sq_eq_zero, M.sq2_sq_of_deg1 (M.v_mem_homog 1)]; simp
    have htop := congrArg M.evalTop hsq
    rw [M.wu_duality (by decide) (M.mul_mem_homog (M.pow_mem_homog (M.v_mem_homog 1) 2) (M.v_mem_homog 3)),
      show M.v 2 * (M.v 1 ^ 2 * M.v 3) = M.v 1 ^ 2 * M.v 2 * M.v 3 by ring, hv12v2v3,
      map_add, hv14v3, add_zero] at htop
    rw [M.w_one, hw5]; exact htop.symm
  have h134 : M.evalTop (M.w 1 ^ 3 * M.w 4) = 0 := by
    have hv13v22 : M.evalTop (M.v 1 ^ 3 * M.v 2 ^ 2) = 0 := by
      rw [show M.v 1 ^ 3 * M.v 2 ^ 2 = M.v 1 * (M.v 1 * M.v 2) ^ 2 by ring]
      exact M.evalTop_v1_mul_sq (M.mul_mem_homog (M.v_mem_homog 1) (M.v_mem_homog 2)) rfl
    have hv13sq1v3 : M.evalTop (M.v 1 ^ 3 * M.Sq 1 (M.v 3)) = 0 := by
      have hsq : M.Sq 1 (M.v 1 ^ 3 * M.v 3) = M.v 1 ^ 3 * M.Sq 1 (M.v 3) + M.v 1 ^ 4 * M.v 3 := by
        rw [M.sq1_mul, M.sq1_cube_of_deg1 (M.v_mem_homog 1)]
      have htop := congrArg M.evalTop hsq
      rw [M.wu_duality (by decide) (M.mul_mem_homog (M.pow_mem_homog (M.v_mem_homog 1) 3) (M.v_mem_homog 3)),
        show M.v 1 * (M.v 1 ^ 3 * M.v 3) = M.v 1 ^ 4 * M.v 3 by ring, hv14v3, map_add, hv14v3, add_zero] at htop
      exact htop.symm
    rw [M.w_one, hw4, mul_add, map_add, hv13sq1v3, hv13v22, add_zero]
  have hv1v23 : M.evalTop (M.v 1 * M.v 2 ^ 3) = 0 := by
    rw [show M.v 1 * M.v 2 ^ 3 = M.v 2 * (M.v 1 * M.v 2 ^ 2) by ring,
      ← M.wu_duality (by decide) (M.mul_mem_homog (M.v_mem_homog 1) (M.pow_mem_homog (M.v_mem_homog 2) 2)),
      M.sq2_mul, M.sq1_sq_eq_zero, M.sq_gt (by decide : 1 < 2) (M.v_mem_homog 1),
      ← M.sq_self (M.v_mem_homog 2), M.adem_2_2, M.sq_self (M.sq_mem_homog (i := 1) (M.v_mem_homog 2))]
    simp [M.evalTop_v1_mul_sq (M.sq_mem_homog (i := 1) (M.v_mem_homog 2)) rfl]
  have hv22sq1v2 : M.evalTop (M.v 2 ^ 2 * M.Sq 1 (M.v 2)) = 0 := by
    have hsq : M.Sq 1 (M.v 2 ^ 3) = M.v 2 ^ 2 * M.Sq 1 (M.v 2) := by
      rw [show M.v 2 ^ 3 = M.v 2 ^ 2 * M.v 2 by ring, M.sq1_mul, M.sq1_sq_eq_zero, zero_mul, add_zero]
    rw [← hsq, M.wu_duality (by decide) (M.pow_mem_homog (M.v_mem_homog 2) 3), hv1v23]
  have h1222 : M.evalTop (M.w 1 * M.w 2 ^ 3) = 0 := by
    have hcube : M.w 1 * M.w 2 ^ 3 =
        M.v 1 * M.v 2 ^ 3 + M.v 1 ^ 3 * M.v 2 ^ 2 + M.v 1 ^ 5 * M.v 2 + M.v 1 ^ 7 := by
      rw [M.w_one, M.w_two, show M.v 1 * (M.v 2 + M.v 1 ^ 2) ^ 3 =
        M.v 1 * M.v 2 ^ 3 + M.v 1 ^ 3 * M.v 2 ^ 2 + M.v 1 ^ 5 * M.v 2 + M.v 1 ^ 7 +
        ((M.v 1 ^ 3 * M.v 2 ^ 2 + M.v 1 ^ 3 * M.v 2 ^ 2) + (M.v 1 ^ 5 * M.v 2 + M.v 1 ^ 5 * M.v 2)) by ring,
        M.add_self_eq_zero, M.add_self_eq_zero, add_zero, add_zero]
    have hv13v22 : M.evalTop (M.v 1 ^ 3 * M.v 2 ^ 2) = 0 := by
      rw [show M.v 1 ^ 3 * M.v 2 ^ 2 = M.v 1 * (M.v 1 * M.v 2) ^ 2 by ring]
      exact M.evalTop_v1_mul_sq (M.mul_mem_homog (M.v_mem_homog 1) (M.v_mem_homog 2)) rfl
    rw [hcube, map_add, map_add, map_add, hv1v23, hv13v22, hv15v2, ← M.w_one, h17]; simp
  have hv22v3 : M.evalTop (M.v 2 ^ 2 * M.v 3) = 0 := by
    rw [mul_comm, ← M.wu_duality (by decide) (M.pow_mem_homog (M.v_mem_homog 2) 2),
      sq, M.sq3_mul, M.sq_gt (by decide : 2 < 3) (M.v_mem_homog 2), M.sq_self (M.v_mem_homog 2)]
    simp [mul_comm (M.Sq 1 (M.v 2)) (M.v 2 ^ 2), M.add_self_eq_zero]
  have h223 : M.evalTop (M.w 2 ^ 2 * M.w 3) = 0 := by
    have hsplit : M.w 2 ^ 2 * M.w 3 = M.v 2 ^ 2 * M.v 3 + M.v 2 ^ 2 * M.Sq 1 (M.v 2) + M.w 1 ^ 4 * M.w 3 := by
      rw [M.w_two, M.add_sq_eq, M.w_one, M.w_three]; ring
    rw [hsplit, map_add, map_add, hv22v3, hv22sq1v2, h143]; simp
  have hw25 : M.evalTop (M.w 2 * M.w 5) = M.evalTop (M.v 3 * M.Sq 1 (M.v 3)) := by
    rw [M.w_two, add_mul, map_add, ← M.w_one, h125, add_zero, hw5,
      ← M.wu_duality (by decide) (M.sq_mem_homog (i := 2) (M.v_mem_homog 3)), M.adem_2_2,
      M.wu_duality (by decide) (M.sq_mem_homog (i := 1) (M.v_mem_homog 3))]
  have hv12sq1v3 : M.evalTop (M.v 1 * M.v 2 * M.Sq 1 (M.v 3)) = M.evalTop (M.v 3 * M.Sq 1 (M.v 3)) := by
    rw [show M.v 1 * M.v 2 * M.Sq 1 (M.v 3) = M.v 2 * (M.v 1 * M.Sq 1 (M.v 3)) by ring,
      ← M.wu_duality (by decide) (M.mul_mem_homog (M.v_mem_homog 1) (M.sq_mem_homog (i := 1) (M.v_mem_homog 3))),
      M.sq2_mul, M.adem_1_1, M.sq_gt (by decide : 1 < 2) (M.v_mem_homog 1)]
    simp only [mul_zero, zero_mul, add_zero]
    rw [← M.wu_duality (by decide) (M.sq_mem_homog (i := 2) (M.sq_mem_homog (i := 1) (M.v_mem_homog 3))),
      M.adem_1_2, M.wu_duality (by decide) (M.sq_mem_homog (i := 1) (M.v_mem_homog 3))]
  have h124 : M.evalTop (M.w 1 * M.w 2 * M.w 4) = M.evalTop (M.w 2 * M.w 5) := by
    have hsplit : M.w 1 * M.w 2 * M.w 4 = M.v 1 * M.v 2 * M.Sq 1 (M.v 3) + M.v 1 * M.v 2 ^ 3 + M.w 1 ^ 3 * M.w 4 := by
      rw [M.w_two, M.w_one, hw4]; ring
    rw [hsplit, map_add, map_add, hv12sq1v3, hv1v23, h134, hw25]; simp
  have hsq1v2sq1v3 : M.evalTop (M.Sq 1 (M.v 2) * M.Sq 1 (M.v 3)) = M.evalTop (M.v 3 * M.Sq 1 (M.v 3)) := by
    have hsq : M.Sq 1 (M.v 2 * M.Sq 1 (M.v 3)) = M.Sq 1 (M.v 2) * M.Sq 1 (M.v 3) := by
      rw [M.sq1_mul, M.adem_1_1, mul_zero, zero_add]
    rw [← hsq, M.wu_duality (by decide) (M.mul_mem_homog (M.v_mem_homog 2) (M.sq_mem_homog (i := 1) (M.v_mem_homog 3))),
      ← mul_assoc, hv12sq1v3]
  have h34 : M.evalTop (M.w 3 * M.w 4) = 0 := by
    have hsplit : M.w 3 * M.w 4 =
        M.v 3 * M.Sq 1 (M.v 3) + M.v 2 ^ 2 * M.v 3 + M.Sq 1 (M.v 2) * M.Sq 1 (M.v 3) +
        M.v 2 ^ 2 * M.Sq 1 (M.v 2) := by rw [M.w_three, hw4]; ring
    rw [hsplit, map_add, map_add, map_add, hv22v3, hsq1v2sq1v3, hv22sq1v2, add_zero, add_zero, zmod2_add_self]
  have h1123 : M.evalTop (M.w 1 ^ 2 * M.w 2 * M.w 3) = M.evalTop (M.w 2 * M.w 5) := by
    have hsplit : M.w 1 ^ 2 * M.w 2 * M.w 3 =
        M.v 1 ^ 2 * M.v 2 * M.v 3 + M.v 1 ^ 2 * M.v 2 * M.Sq 1 (M.v 2) + M.w 1 ^ 4 * M.w 3 := by
      rw [M.w_two, M.w_one, M.w_three]; ring
    have hmid1 : M.evalTop (M.v 1 ^ 2 * M.v 2 * M.Sq 1 (M.v 2)) =
        M.evalTop (M.v 1 ^ 2 * M.Sq 2 (M.Sq 1 (M.v 2))) := by
      rw [show M.v 1 ^ 2 * M.v 2 * M.Sq 1 (M.v 2) = M.v 2 * (M.v 1 ^ 2 * M.Sq 1 (M.v 2)) by ring,
        ← M.wu_duality (by decide) (M.mul_mem_homog (M.pow_mem_homog (M.v_mem_homog 1) 2)
          (M.sq_mem_homog (i := 1) (M.v_mem_homog 2))),
        M.sq2_mul, M.sq1_sq_eq_zero, M.sq2_sq_of_deg1 (M.v_mem_homog 1)]
      simp [hv14sq1v2]
    have hmid2 : M.evalTop (M.v 3 * (M.v 1 * M.Sq 1 (M.v 2))) =
        M.evalTop (M.v 1 ^ 2 * M.Sq 2 (M.Sq 1 (M.v 2))) := by
      rw [← M.wu_duality (by decide) (M.mul_mem_homog (M.v_mem_homog 1) (M.sq_mem_homog (i := 1) (M.v_mem_homog 2))),
        M.sq3_mul, M.sq_self (M.sq_mem_homog (i := 1) (M.v_mem_homog 2)), M.sq_self (M.v_mem_homog 1),
        M.sq_gt (by decide : 1 < 2) (M.v_mem_homog 1), M.sq_gt (by decide : 1 < 3) (M.v_mem_homog 1)]
      simp [M.evalTop_v1_mul_sq (M.sq_mem_homog (i := 1) (M.v_mem_homog 2)) rfl]
    have hmid3 : M.evalTop (M.v 3 * (M.v 1 * M.Sq 1 (M.v 2))) = M.evalTop (M.v 3 * M.Sq 1 (M.v 3)) := by
      rw [show M.v 3 * (M.v 1 * M.Sq 1 (M.v 2)) = M.v 1 * (M.v 3 * M.Sq 1 (M.v 2)) by ring,
        ← M.wu_duality (by decide) (M.mul_mem_homog (M.v_mem_homog 3) (M.sq_mem_homog (i := 1) (M.v_mem_homog 2))),
        M.sq1_mul, M.adem_1_1, mul_zero, zero_add, mul_comm, hsq1v2sq1v3]
    rw [hsplit, map_add, map_add, hv12v2v3, hmid1, ← hmid2, hmid3, h143, hw25]; simp
  exact ⟨by rw [hw7, map_zero], h16, h34, h125, h133, h223, h134, h1222, h143, h1322, h152, h17, h124, h1123⟩

end PoincareSteenrodManifold

/-! ### Stiefel–Whitney Number Vectors and Universal Relation Subspaces (`d = 6, 7`) -/

/-- Degree-6 Stiefel–Whitney number vector
`(w₆, w₁w₅, w₂w₄, w₃², w₁²w₄, w₁w₂w₃, w₂³, w₁³w₃, w₁²w₂², w₁⁴w₂, w₁⁶)`. -/
def swVector6 (M : PoincareSteenrodManifold 6) : Fin 11 → ZMod 2 :=
  ![M.evalTop (M.w 6), M.evalTop (M.w 1 * M.w 5), M.evalTop (M.w 2 * M.w 4),
    M.evalTop (M.w 3 ^ 2), M.evalTop (M.w 1 ^ 2 * M.w 4), M.evalTop (M.w 1 * M.w 2 * M.w 3),
    M.evalTop (M.w 2 ^ 3), M.evalTop (M.w 1 ^ 3 * M.w 3), M.evalTop (M.w 1 ^ 2 * M.w 2 ^ 2),
    M.evalTop (M.w 1 ^ 4 * M.w 2), M.evalTop (M.w 1 ^ 6)]

/-- Degree-7 Stiefel–Whitney number vector
`(w₇, w₁w₆, w₂w₅, w₃w₄, w₁²w₅, w₁w₂w₄, w₁w₃², w₂²w₃, w₁³w₄, w₁²w₂w₃, w₁w₂³, w₁⁴w₃, w₁³w₂², w₁⁵w₂, w₁⁷)`. -/
def swVector7 (M : PoincareSteenrodManifold 7) : Fin 15 → ZMod 2 :=
  ![M.evalTop (M.w 7), M.evalTop (M.w 1 * M.w 6), M.evalTop (M.w 2 * M.w 5),
    M.evalTop (M.w 3 * M.w 4), M.evalTop (M.w 1 ^ 2 * M.w 5), M.evalTop (M.w 1 * M.w 2 * M.w 4),
    M.evalTop (M.w 1 * M.w 3 ^ 2), M.evalTop (M.w 2 ^ 2 * M.w 3), M.evalTop (M.w 1 ^ 3 * M.w 4),
    M.evalTop (M.w 1 ^ 2 * M.w 2 * M.w 3), M.evalTop (M.w 1 * M.w 2 ^ 3), M.evalTop (M.w 1 ^ 4 * M.w 3),
    M.evalTop (M.w 1 ^ 3 * M.w 2 ^ 2), M.evalTop (M.w 1 ^ 5 * M.w 2), M.evalTop (M.w 1 ^ 7)]

/-- Universal Wu–Adem relation subspace in dimension 6 (8 relations on 11 numbers, dimension `3`). -/
def swSubspace6 : Submodule (ZMod 2) (Fin 11 → ZMod 2) where
  carrier := {v | v 1 = v 0 ∧ v 4 = v 0 ∧ v 8 = v 0 ∧ v 2 = v 10 ∧ v 9 = v 10 ∧
    v 7 = v 10 ∧ v 5 = v 3 ∧ v 6 = v 3}
  zero_mem' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  add_mem' {a b} ha hb :=
    ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], by simp [ha.2.2.1, hb.2.2.1],
     by simp [ha.2.2.2.1, hb.2.2.2.1], by simp [ha.2.2.2.2.1, hb.2.2.2.2.1],
     by simp [ha.2.2.2.2.2.1, hb.2.2.2.2.2.1], by simp [ha.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.1],
     by simp [ha.2.2.2.2.2.2.2, hb.2.2.2.2.2.2.2]⟩
  smul_mem' c {x} hx :=
    ⟨by simp [hx.1], by simp [hx.2.1], by simp [hx.2.2.1], by simp [hx.2.2.2.1],
     by simp [hx.2.2.2.2.1], by simp [hx.2.2.2.2.2.1], by simp [hx.2.2.2.2.2.2.1],
     by simp [hx.2.2.2.2.2.2.2]⟩

/-- Universal Wu–Adem relation subspace in dimension 7 (14 relations on 15 numbers, dimension `1`). -/
def swSubspace7 : Submodule (ZMod 2) (Fin 15 → ZMod 2) where
  carrier := {v | v 0 = 0 ∧ v 1 = 0 ∧ v 3 = 0 ∧ v 4 = 0 ∧ v 6 = 0 ∧ v 7 = 0 ∧ v 8 = 0 ∧
    v 10 = 0 ∧ v 11 = 0 ∧ v 12 = 0 ∧ v 13 = 0 ∧ v 14 = 0 ∧ v 5 = v 2 ∧ v 9 = v 2}
  zero_mem' := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  add_mem' {a b} ha hb :=
    ⟨by simp [ha.1, hb.1], by simp [ha.2.1, hb.2.1], by simp [ha.2.2.1, hb.2.2.1],
     by simp [ha.2.2.2.1, hb.2.2.2.1], by simp [ha.2.2.2.2.1, hb.2.2.2.2.1],
     by simp [ha.2.2.2.2.2.1, hb.2.2.2.2.2.1], by simp [ha.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.1],
     by simp [ha.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1],
     by simp [ha.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1],
     by simp [ha.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1],
     by simp [ha.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.1],
     by simp [ha.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.1],
     by simp [ha.2.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.1],
     by simp [ha.2.2.2.2.2.2.2.2.2.2.2.2.2, hb.2.2.2.2.2.2.2.2.2.2.2.2.2]⟩
  smul_mem' c {x} hx :=
    ⟨by simp [hx.1], by simp [hx.2.1], by simp [hx.2.2.1], by simp [hx.2.2.2.1],
     by simp [hx.2.2.2.2.1], by simp [hx.2.2.2.2.2.1], by simp [hx.2.2.2.2.2.2.1],
     by simp [hx.2.2.2.2.2.2.2.1], by simp [hx.2.2.2.2.2.2.2.2.1],
     by simp [hx.2.2.2.2.2.2.2.2.2.1], by simp [hx.2.2.2.2.2.2.2.2.2.2.1],
     by simp [hx.2.2.2.2.2.2.2.2.2.2.2.1], by simp [hx.2.2.2.2.2.2.2.2.2.2.2.2.1],
     by simp [hx.2.2.2.2.2.2.2.2.2.2.2.2.2]⟩

theorem swVector6_mem (M : PoincareSteenrodManifold 6) : swVector6 M ∈ swSubspace6 :=
  M.sw_relations_dim6

theorem swVector7_mem (M : PoincareSteenrodManifold 7) : swVector7 M ∈ swSubspace7 :=
  M.sw_relations_dim7

theorem swVector6_eq_of_three (M : PoincareSteenrodManifold 6) {a b c : ZMod 2}
    (ha : M.evalTop (M.w 6) = a) (hb : M.evalTop (M.w 1 ^ 6) = b) (hc : M.evalTop (M.w 3 ^ 2) = c) :
    swVector6 M = ![a, a, b, c, a, c, c, b, a, b, b] := by
  have h := M.sw_relations_dim6
  ext i; fin_cases i <;>
    simp [swVector6, ha, hb, hc, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2]

theorem swVector7_eq_of_w2w5 (M : PoincareSteenrodManifold 7) {a : ZMod 2}
    (ha : M.evalTop (M.w 2 * M.w 5) = a) :
    swVector7 M = ![0, 0, a, 0, 0, a, 0, 0, 0, a, 0, 0, 0, 0, 0] := by
  have h := M.sw_relations_dim7
  ext i; fin_cases i <;>
    simp [swVector7, ha, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.2.2]

end EverythingIsALie.Topology.WuAdemCobordism
