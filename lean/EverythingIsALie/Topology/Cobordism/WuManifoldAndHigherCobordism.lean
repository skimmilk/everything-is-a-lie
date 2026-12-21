/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Topology.Cobordism.DoldManifoldAndThomCobordism
import EverythingIsALie.Topology.AdamsBordism.ProdRPSteenrodManifolds
import EverythingIsALie.Topology.Cobordism.WuAdemHigherCobordismRelations

/-!
# 5D Wu Manifold `W⁵ = SU(3)/SO(3)` and Exact Cobordism Bases in Dimensions 6 and 7

1. **Concrete 5D Wu Manifold `W⁵ = SU(3)/SO(3)` (`wuManifold5 : PoincareSteenrodManifold 5`):**
   Mod-2 cohomology ring `H^*(W⁵; 𝔽₂) ≅ 𝔽₂[x₂, x₃] / (x₂², x₃²)` (`deg x₂ = 2`, `deg x₃ = 3`),
   with Steenrod squares `Sq¹(x₂) = x₃`, `Sq²(x₃) = x₂ x₃`, and `Sq^r = 0` for `r ≥ 3`,
   satisfying Cartan, low-degree Adem, and Wu duality (`v = 1 + x₂`). Proves `w₀ = 1`, `w₁ = 0`
   (orientable), `w₂ = x₂ ≠ 0` (non-Spin), `w₃ = x₃`, `w₄ = w₅ = 0`, `w₂ w₃[W⁵] = 1`, and
   `swVector5 wuManifold5 = swVector5 doldManifold12` (`[W⁵] = [P(1, 2)]` in `𝔑₅` and `Ω₅^{SO}`).

2. **Exact Stiefel–Whitney Subspace Bases and `Module.finrank` (`d = 6, 7`):**
   - `d = 6`: Proves `swVector6 (cpManifold 3) = 0` (`[ℂℙ³] = 0 ∈ 𝔑₆`), evaluates `ℝℙ⁶`,
     `ℝℙ⁴ × ℝℙ²`, and `(ℝℙ² × ℝℙ²) × ℝℙ²`, and proves they form a basis of `swSubspace6` with
     `Module.finrank (ZMod 2) swSubspace6 = 3 = thomCobordismDim 6`.
   - `d = 7`: Evaluates `P(1, 2) × ℝℙ²` and `W⁵ × ℝℙ²` (`w₂ w₅ = w₁ w₂ w₄ = w₁² w₂ w₃ = 1`, all
     other 12 numbers zero), proving they generate `swSubspace7` with
     `Module.finrank (ZMod 2) swSubspace7 = 1 = thomCobordismDim 7`.

3. **Master Theorem (`wu_manifold_and_higher_cobordism_master`):**
   Packages all results for `W⁵`, `d = 6`, and `d = 7`.
-/

namespace EverythingIsALie.Topology.WuAdemCobordism

open EverythingIsALie.Topology.BordismHomology
open scoped BigOperators

/-! ### Part 1: Concrete 5D Wu Manifold `W⁵ = SU(3)/SO(3)` (`H^* ≅ 𝔽₂[x₂, x₃] / (x₂², x₃²)`) -/

/-- Generators `x₂` (`deg 2`), `x₃` (`deg 3`), and `x₂ x₃` (`deg 5`) of `H^*(W⁵; 𝔽₂)`. -/
def wuX2 : BiPoly 1 1 := TruncPoly.mono 1 (TruncPoly.mono 0 1)
def wuX3 : BiPoly 1 1 := TruncPoly.mono 0 (TruncPoly.mono 1 1)
def wuX23 : BiPoly 1 1 := TruncPoly.mono 1 (TruncPoly.mono 1 1)

private lemma wu_antidiag1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide

private lemma wu_mul_00 (x y : BiPoly 1 1) :
    ((x * y).coeff 0).coeff 0 = (x.coeff 0).coeff 0 * (y.coeff 0).coeff 0 := by
  rw [TruncPoly.mul_coeff, TruncPoly.sum_coeff]
  change ∑ p ∈ Finset.antidiagonal 0, (x.coeffNat p.1 * y.coeffNat p.2).coeff 0 = _
  simp [TruncPoly.coeffNat, TruncPoly.mul_coeff]

private lemma wu_mul_10 (x y : BiPoly 1 1) :
    ((x * y).coeff 1).coeff 0 =
      (x.coeff 0).coeff 0 * (y.coeff 1).coeff 0 + (x.coeff 1).coeff 0 * (y.coeff 0).coeff 0 := by
  rw [TruncPoly.mul_coeff, TruncPoly.sum_coeff]
  change ∑ p ∈ Finset.antidiagonal 1, (x.coeffNat p.1 * y.coeffNat p.2).coeff 0 = _
  rw [wu_antidiag1, Finset.sum_pair (by decide)]; simp [TruncPoly.coeffNat, TruncPoly.mul_coeff]

private lemma wu_mul_01 (x y : BiPoly 1 1) :
    ((x * y).coeff 0).coeff 1 =
      (x.coeff 0).coeff 0 * (y.coeff 0).coeff 1 + (x.coeff 0).coeff 1 * (y.coeff 0).coeff 0 := by
  rw [TruncPoly.mul_coeff, TruncPoly.sum_coeff]
  change ∑ p ∈ Finset.antidiagonal 0, (x.coeffNat p.1 * y.coeffNat p.2).coeff 1 = _
  simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    TruncPoly.coeffNat_of_lt _ (by decide : 0 < 2), TruncPoly.mul_coeff]
  change ∑ q ∈ Finset.antidiagonal 1, _ = _
  rw [wu_antidiag1, Finset.sum_pair (by decide)]; simp [TruncPoly.coeffNat]

private lemma wu_mul_11 (x y : BiPoly 1 1) :
    ((x * y).coeff 1).coeff 1 =
      (x.coeff 0).coeff 0 * (y.coeff 1).coeff 1 + (x.coeff 0).coeff 1 * (y.coeff 1).coeff 0 +
      (x.coeff 1).coeff 0 * (y.coeff 0).coeff 1 + (x.coeff 1).coeff 1 * (y.coeff 0).coeff 0 := by
  rw [TruncPoly.mul_coeff, TruncPoly.sum_coeff]
  change ∑ p ∈ Finset.antidiagonal 1, (x.coeffNat p.1 * y.coeffNat p.2).coeff 1 = _
  rw [wu_antidiag1, Finset.sum_pair (by decide)]
  simp only [TruncPoly.coeffNat_of_lt _ (by decide : 0 < 2),
    TruncPoly.coeffNat_of_lt _ (by decide : 1 < 2), TruncPoly.mul_coeff]
  change (∑ q ∈ Finset.antidiagonal 1, _) + (∑ q ∈ Finset.antidiagonal 1, _) = _
  rw [wu_antidiag1, Finset.sum_pair (by decide)]; simp [TruncPoly.coeffNat, add_assoc]

/-- Explicit Steenrod squares on `H^*(W⁵; 𝔽₂)`: `Sq⁰ = id`, `Sq¹(x₂) = x₃`, `Sq²(x₃) = x₂ x₃`,
and `Sq^r = 0` for `r ≥ 3`. -/
def wuSq : ℕ → BiPoly 1 1 →ₗ[ZMod 2] BiPoly 1 1
  | 0 => LinearMap.id
  | 1 =>
    { toFun := fun f => ⟨fun i => ⟨fun j => if i.1 = 0 ∧ j.1 = 1 then (f.coeff 1).coeff 0 else 0⟩⟩
      map_add' := fun _ _ => by ext i j; fin_cases i <;> fin_cases j <;> simp
      map_smul' := fun _ _ => by ext i j; fin_cases i <;> fin_cases j <;> simp }
  | 2 =>
    { toFun := fun f => ⟨fun i => ⟨fun j => if i.1 = 1 ∧ j.1 = 1 then (f.coeff 0).coeff 1 else 0⟩⟩
      map_add' := fun _ _ => by ext i j; fin_cases i <;> fin_cases j <;> simp
      map_smul' := fun _ _ => by ext i j; fin_cases i <;> fin_cases j <;> simp }
  | _ + 3 => 0

private lemma wuSq_cartan (n : ℕ) (x y : BiPoly 1 1) :
    wuSq n (x * y) = ∑ i ∈ Finset.range (n + 1), wuSq i x * wuSq (n - i) y := by
  have hz : ∀ a : ZMod 2, a + a = 0 := by decide
  match n with
  | 0 => simp [wuSq]
  | 1 =>
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [wuSq, wu_mul_00, wu_mul_10, wu_mul_01, wu_mul_11]
    exact (hz _).symm
  | 2 =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [wuSq, wu_mul_00, wu_mul_10, wu_mul_01, wu_mul_11]
  | 3 =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [wuSq, wu_mul_00, wu_mul_10, wu_mul_01, wu_mul_11]
  | 4 =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [wuSq, wu_mul_00, wu_mul_10, wu_mul_01, wu_mul_11]
  | k + 5 =>
    simp only [wuSq, LinearMap.zero_apply]; symm
    refine Finset.sum_eq_zero fun i hi => ?_
    have hle : i ≤ k + 5 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases h1 : i < 3
    · obtain ⟨t, ht⟩ : ∃ t, k + 5 - i = t + 3 := ⟨k + 5 - i - 3, by omega⟩; rw [ht]; simp
    · obtain ⟨t, ht⟩ : ∃ t, i = t + 3 := ⟨i - 3, by omega⟩; rw [ht]; simp

/-- **Concrete 5D Wu Manifold `W⁵ = SU(3)/SO(3)`:**
Exact `PoincareSteenrodManifold 5` structure on `H^*(W⁵; 𝔽₂) ≅ 𝔽₂[x₂, x₃] / (x₂², x₃²)`. -/
def wuManifold5 : PoincareSteenrodManifold 5 where
  A := BiPoly 1 1
  commRing := inferInstance
  algebra := inferInstance
  homog k :=
    { carrier := {f | ∀ (i j : Fin 2), 2 * i.1 + 3 * j.1 ≠ k → (f.coeff i).coeff j = 0}
      zero_mem' := fun _ _ _ => rfl
      add_mem' := fun {a b} ha hb i j hij => by simp [ha i j hij, hb i j hij]
      smul_mem' := fun c {x} hx i j hij => by simp [hx i j hij] }
  one_mem_homog := fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all
  mul_mem_homog := fun {a b x y} hx hy i j hij => by
    rw [TruncPoly.mul_coeff, TruncPoly.sum_coeff]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp_sum : p.1 + p.2 = i.1 := Finset.mem_antidiagonal.mp hp
    rw [TruncPoly.coeffNat_of_lt _ (by omega), TruncPoly.coeffNat_of_lt _ (by omega),
      TruncPoly.mul_coeff]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hq_sum : q.1 + q.2 = j.1 := Finset.mem_antidiagonal.mp hq
    rw [TruncPoly.coeffNat_of_lt _ (by omega), TruncPoly.coeffNat_of_lt _ (by omega)]
    by_cases h1 : 2 * p.1 + 3 * q.1 = a
    · rw [hy ⟨p.2, by omega⟩ ⟨q.2, by omega⟩ (by dsimp only; omega), mul_zero]
    · rw [hx ⟨p.1, by omega⟩ ⟨q.1, by omega⟩ h1, zero_mul]
  homog_eq_zero_of_gt := fun {k x} hk hx => by ext i j; exact hx i j (by omega)
  evalTop := ⟨⟨fun f => (f.coeff 1).coeff 1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  evalTop_eq_zero_of_ne := fun {_ _} hk hx => hx 1 1 (Ne.symm hk)
  poincare_nondeg := fun {k x} hx hpair => by
    ext i j
    by_cases hdeg : 2 * i.1 + 3 * j.1 = k
    · let y : BiPoly 1 1 := TruncPoly.mono (1 - i.1) (TruncPoly.mono (1 - j.1) 1)
      have hy : ∀ (a b : Fin 2), 2 * a.1 + 3 * b.1 ≠ 5 - k → (y.coeff a).coeff b = 0 := by
        intro a b hab; simp only [y, TruncPoly.mono_coeff]
        by_cases ha : a.1 = 1 - i.1
        · rw [if_pos ha, TruncPoly.mono_coeff, if_neg (by omega)]
        · rw [if_neg ha, TruncPoly.zero_coeff]
      have h : ((x * y).coeff 1).coeff 1 = 0 := hpair y hy
      rw [wu_mul_11] at h
      fin_cases i <;> fin_cases j <;> simpa [y, TruncPoly.mono_coeff] using h
    · exact hx i j hdeg
  Sq := wuSq
  sq_mem_homog := fun {r k x} hx i j hij => by
    match r with
    | 0 => exact hx i j hij
    | 1 =>
      change (if i.1 = 0 ∧ j.1 = 1 then (x.coeff 1).coeff 0 else 0) = 0
      split_ifs with h; exact hx 1 0 (by omega); rfl
    | 2 =>
      change (if i.1 = 1 ∧ j.1 = 1 then (x.coeff 0).coeff 1 else 0) = 0
      split_ifs with h; exact hx 0 1 (by omega); rfl
    | _ + 3 => rfl
  sq_zero := fun _ => rfl
  sq_self := fun {k x} hx => by
    ext i j; rw [sq]
    have hz : ∀ a : ZMod 2, a = a * a := by decide
    match k with
    | 0 =>
      fin_cases i <;> fin_cases j <;>
        simp [wuSq, wu_mul_00, wu_mul_10, wu_mul_01, wu_mul_11,
          hx 1 0 (by decide), hx 0 1 (by decide), hx 1 1 (by decide)]
      exact hz _
    | 1 =>
      fin_cases i <;> fin_cases j <;>
        simp [wuSq, wu_mul_00, wu_mul_10, wu_mul_01, wu_mul_11,
          hx 0 0 (by decide), hx 1 0 (by decide), hx 0 1 (by decide), hx 1 1 (by decide)]
    | 2 =>
      fin_cases i <;> fin_cases j <;>
        simp [wuSq, wu_mul_00, wu_mul_10, wu_mul_01, wu_mul_11,
          hx 0 0 (by decide), hx 0 1 (by decide), hx 1 1 (by decide)]
    | k + 3 =>
      fin_cases i <;> fin_cases j <;>
        simp [wuSq, wu_mul_00, wu_mul_10, wu_mul_01, wu_mul_11, hx 0 0 (by omega), hx 1 0 (by omega)]
  sq_gt := fun {r k x} hkr hx => by
    ext i j
    match r with
    | 0 => omega
    | 1 =>
      change (if i.1 = 0 ∧ j.1 = 1 then (x.coeff 1).coeff 0 else 0) = 0
      split_ifs with h; exact hx 1 0 (by omega); rfl
    | 2 =>
      change (if i.1 = 1 ∧ j.1 = 1 then (x.coeff 0).coeff 1 else 0) = 0
      split_ifs with h; exact hx 0 1 (by omega); rfl
    | _ + 3 => rfl
  cartan := wuSq_cartan
  adem_1_1 := fun _ => by ext i j; fin_cases i <;> fin_cases j <;> rfl
  adem_1_2 := fun _ => by ext i j; fin_cases i <;> fin_cases j <;> rfl
  adem_2_2 := fun _ => by ext i j; fin_cases i <;> fin_cases j <;> rfl
  v := fun k => match k with | 0 => 1 | 2 => wuX2 | _ => 0
  v_zero := rfl
  v_mem_homog := fun k i j hij => by
    match k with
    | 0 => fin_cases i <;> fin_cases j <;> simp_all
    | 1 => rfl
    | 2 => fin_cases i <;> fin_cases j <;> simp_all [wuX2, TruncPoly.mono_coeff]
    | _ + 3 => rfl
  wu_duality := fun {k x} hk hx => by
    match k with
    | 0 => simp [wuSq]
    | 2 =>
      change (x.coeff 0).coeff 1 = ((wuX2 * x).coeff 1).coeff 1
      rw [wu_mul_11]; simp [wuX2, TruncPoly.mono_coeff]
    | 1 | 3 | 4 | 5 => change (0 : ZMod 2) = ((0 * x).coeff 1).coeff 1; simp

/-- **Exact Stiefel–Whitney Classes of `W⁵ = SU(3)/SO(3)` and Equivalence `[W⁵] = [P(1, 2)]`:**
`w₀ = 1`, `w₁ = 0`, `w₂ = x₂ ≠ 0`, `w₃ = x₃`, `w₄ = 0`, `w₅ = 0`, `w₂ w₃[W⁵] = 1`, and
`swVector5 wuManifold5 = swVector5 doldManifold12`. -/
theorem wuManifold5_sw_classes :
    wuManifold5.w 0 = 1 ∧ wuManifold5.w 1 = 0 ∧ wuManifold5.w 2 = wuX2 ∧
    wuManifold5.w 2 ≠ 0 ∧ wuManifold5.w 3 = wuX3 ∧ wuManifold5.w 4 = 0 ∧
    wuManifold5.w 5 = 0 ∧ wuManifold5.evalTop (wuManifold5.w 2 * wuManifold5.w 3) = 1 ∧
    swVector5 wuManifold5 = ![0, 0, 1, 0, 0, 0, 0] ∧
    swVector5 wuManifold5 = swVector5 doldManifold12 := by
  have hw0 : wuManifold5.w 0 = 1 := wuManifold5.w_zero
  have hv1 : wuManifold5.v 1 = 0 := rfl
  have hw1 : wuManifold5.w 1 = 0 := by rw [wuManifold5.w_one, hv1]
  have hw2 : wuManifold5.w 2 = wuX2 := by
    rw [wuManifold5.w_two, hv1, zero_pow (by decide : 2 ≠ 0), add_zero]; rfl
  have hw2_ne : wuManifold5.w 2 ≠ 0 := fun h => by
    have hc : ((wuManifold5.w 2).coeff 1).coeff 0 = (0 : ZMod 2) := by rw [h]; rfl
    rw [hw2] at hc; exact absurd hc (by decide)
  have hw3 : wuManifold5.w 3 = wuX3 := by
    rw [wuManifold5.w_three]
    refine TruncPoly.ext (funext fun i => TruncPoly.ext (funext fun j => ?_))
    fin_cases i <;> fin_cases j <;> decide
  have hw4 : wuManifold5.w 4 = 0 := by
    rw [wuManifold5.w_four]
    refine TruncPoly.ext (funext fun i => TruncPoly.ext (funext fun j => ?_))
    fin_cases i <;> fin_cases j <;> decide
  have hw5 : wuManifold5.w 5 = 0 := by
    rw [wuManifold5.w_five]
    refine TruncPoly.ext (funext fun i => TruncPoly.ext (funext fun j => ?_))
    fin_cases i <;> fin_cases j <;> decide
  have hw23 : wuManifold5.evalTop (wuManifold5.w 2 * wuManifold5.w 3) = 1 := by
    rw [hw2, hw3]; change ((wuX2 * wuX3).coeff 1).coeff 1 = 1; decide
  have hvec : swVector5 wuManifold5 = ![0, 0, 1, 0, 0, 0, 0] := by
    have hrel := wuManifold5.sw_relations_dim5
    ext i; fin_cases i <;>
      simp [swVector5, hw23, hrel.1, hrel.2.1, hrel.2.2.1, hrel.2.2.2.1, hrel.2.2.2.2.1, hrel.2.2.2.2.2]
  exact ⟨hw0, hw1, hw2, hw2_ne, hw3, hw4, hw5, hw23, hvec,
    hvec.trans doldManifold12_sw_classes.2.2.2.2.2.2.2.2.2.symm⟩

/-! ### Part 2: Concrete Evaluations, Exact Bases, and `Module.finrank` (`d = 6, 7`) -/

theorem rpManifold_sw6 : swVector6 (rpManifold 6) = ![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1] := by
  have h1 : (rpManifold 6).w 1 = TruncPoly.mono 1 1 := by
    rw [rpManifold_w_eq_rpSW, rpSW_one 6 (by decide)]; rfl
  have h3 : (rpManifold 6).w 3 = TruncPoly.mono 3 1 := by
    rw [rpManifold_w_eq_rpSW, rpSW_eq_choose 6 3 (by decide)]
    have hc : ((7 : ℕ).choose 3 : ZMod 2) = 1 := by decide
    rw [hc]
  have h6 : (rpManifold 6).w 6 = TruncPoly.mono 6 1 := by
    rw [rpManifold_w_eq_rpSW, rpSW_top 6]; rfl
  refine swVector6_eq_of_three (rpManifold 6) ?_ ?_ ?_
  · change ((rpManifold 6).w 6).coeff ⟨6, by decide⟩ = 1; rw [h6, TruncPoly.mono_coeff]; rfl
  · change ((rpManifold 6).w 1 ^ 6).coeff ⟨6, by decide⟩ = 1
    rw [show (rpManifold 6).w 1 ^ 6 = (((rpManifold 6).w 1 * (rpManifold 6).w 1) *
      (rpManifold 6).w 1) * (((rpManifold 6).w 1 * (rpManifold 6).w 1) * (rpManifold 6).w 1) by ring, h1]
    change (((TruncPoly.mono (n := 6) 1 (1 : ZMod 2) * TruncPoly.mono 1 1) * TruncPoly.mono 1 1) *
      ((TruncPoly.mono 1 1 * TruncPoly.mono 1 1) * TruncPoly.mono 1 1)).coeff ⟨6, by decide⟩ = 1
    simp [TruncPoly.mono_mul_mono, TruncPoly.mono_coeff]
  · change ((rpManifold 6).w 3 ^ 2).coeff ⟨6, by decide⟩ = 1
    rw [sq, h3]
    change (TruncPoly.mono (n := 6) 3 (1 : ZMod 2) * TruncPoly.mono 3 1).coeff ⟨6, by decide⟩ = 1
    simp [TruncPoly.mono_mul_mono, TruncPoly.mono_coeff]

theorem rpProdManifold42_sw6 :
    swVector6 (rpProdManifold 4 2) = ![1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 1] := by
  let a1 : BiPoly 4 2 := TruncPoly.mono 1 (TruncPoly.mono 0 1)
  let b1 : BiPoly 4 2 := TruncPoly.mono 0 (TruncPoly.mono 1 1)
  let a2 : BiPoly 4 2 := TruncPoly.mono 2 (TruncPoly.mono 0 1)
  let ab : BiPoly 4 2 := TruncPoly.mono 1 (TruncPoly.mono 1 1)
  let a2b : BiPoly 4 2 := TruncPoly.mono 2 (TruncPoly.mono 1 1)
  let ab2 : BiPoly 4 2 := TruncPoly.mono 1 (TruncPoly.mono 2 1)
  have hadd : ∀ x : BiPoly 4 2, x + x = 0 := (rpProdManifold 4 2).add_self_eq_zero
  have hv1 : (rpProdManifold 4 2).v 1 = a1 + b1 := by
    refine TruncPoly.ext (funext fun i => TruncPoly.ext (funext fun j => ?_))
    fin_cases i <;> fin_cases j <;> decide
  have hv2 : (rpProdManifold 4 2).v 2 = a2 + ab := by
    refine TruncPoly.ext (funext fun i => TruncPoly.ext (funext fun j => ?_))
    fin_cases i <;> fin_cases j <;> decide
  have hv3 : (rpProdManifold 4 2).v 3 = a2b := by
    refine TruncPoly.ext (funext fun i => TruncPoly.ext (funext fun j => ?_))
    fin_cases i <;> fin_cases j <;> decide
  have hw6 : (rpProdManifold 4 2).evalTop ((rpProdManifold 4 2).w 6) = 1 := by
    have hv4 : (rpProdManifold 4 2).v 4 = 0 := (rpProdManifold 4 2).v_eq_zero_of_two_mul_gt (by decide)
    have hv5 : (rpProdManifold 4 2).v 5 = 0 := (rpProdManifold 4 2).v_eq_zero_of_two_mul_gt (by decide)
    have hv6 : (rpProdManifold 4 2).v 6 = 0 := (rpProdManifold 4 2).v_eq_zero_of_two_mul_gt (by decide)
    rw [(rpProdManifold 4 2).w_six, hv4, hv5, hv6, map_zero, map_zero, add_zero, add_zero, zero_add,
      sq, hv3]
    change ((a2b * a2b).coeff ⟨4, by decide⟩).coeff ⟨2, by decide⟩ = 1
    simp [a2b, TruncPoly.mono_mul_mono, TruncPoly.mono_coeff]
  have hw1_6 : (rpProdManifold 4 2).evalTop ((rpProdManifold 4 2).w 1 ^ 6) = 1 := by
    have h2 : (a1 + b1) ^ 2 = a2 + TruncPoly.mono 0 (TruncPoly.mono 2 1) := by
      rw [sq, add_mul, mul_add, mul_add, mul_comm a1 b1, add_assoc, ← add_assoc (b1 * a1),
        hadd (b1 * a1), zero_add]
      simp [a1, b1, a2, TruncPoly.mono_mul_mono]
    have h4 : (a1 + b1) ^ 4 = TruncPoly.mono 4 (TruncPoly.mono 0 1) := by
      rw [show (a1 + b1) ^ 4 = (a1 + b1) ^ 2 * (a1 + b1) ^ 2 by ring, h2, add_mul, mul_add, mul_add]
      have h0 : TruncPoly.mono (n := 4) 0 (TruncPoly.mono (n := 2) 2 (1 : ZMod 2)) *
          TruncPoly.mono 0 (TruncPoly.mono 2 1) = 0 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [TruncPoly.mono_mul_mono, TruncPoly.mono_coeff]
      rw [h0, add_zero, mul_comm (TruncPoly.mono 0 (TruncPoly.mono 2 1)) a2, add_assoc,
        hadd (a2 * TruncPoly.mono 0 (TruncPoly.mono 2 1)), add_zero]
      simp [a2, TruncPoly.mono_mul_mono]
    rw [(rpProdManifold 4 2).w_one, hv1]
    change (((a1 + b1) ^ 6).coeff ⟨4, by decide⟩).coeff ⟨2, by decide⟩ = 1
    rw [show (a1 + b1) ^ 6 = (a1 + b1) ^ 4 * (a1 + b1) ^ 2 by ring, h4, h2, mul_add]
    simp [a2, TruncPoly.mono_mul_mono, TruncPoly.mono_coeff]
  have hw3sq : (rpProdManifold 4 2).evalTop ((rpProdManifold 4 2).w 3 ^ 2) = 0 := by
    have hw3 : (rpProdManifold 4 2).w 3 = ab2 := by
      rw [(rpProdManifold 4 2).w_three, hv3, hv2]
      refine TruncPoly.ext (funext fun i => TruncPoly.ext (funext fun j => ?_))
      fin_cases i <;> fin_cases j <;> decide
    rw [sq, hw3]
    change ((ab2 * ab2).coeff ⟨4, by decide⟩).coeff ⟨2, by decide⟩ = 0
    simp [ab2, TruncPoly.mono_mul_mono, TruncPoly.mono_coeff]
  exact swVector6_eq_of_three (rpProdManifold 4 2) hw6 hw1_6 hw3sq

theorem rp2Cube_sw6 :
    swVector6 (prodRPManifold (rpProdManifold 2 2) 2) = ![1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 0] := by
  have h := prodRP2_dim4_sw (rpProdManifold 2 2)
  have h4 := rpProdManifold22_sw4.1
  have hw4 : (rpProdManifold 2 2).evalTop ((rpProdManifold 2 2).w 4) = 1 := congrFun h4 0
  have hw22 : (rpProdManifold 2 2).evalTop ((rpProdManifold 2 2).w 2 ^ 2) = 1 := congrFun h4 2
  have hw14 : (rpProdManifold 2 2).evalTop ((rpProdManifold 2 2).w 1 ^ 4) = 0 := congrFun h4 4
  exact swVector6_eq_of_three _ (h.1.trans hw4) (h.2.1.trans hw14) (h.2.2.trans hw22)

/-- All Stiefel–Whitney numbers of `ℂℙ³` vanish (`[ℂℙ³] = 0 ∈ 𝔑₆`). -/
theorem cpManifold3_sw6_eq_zero : swVector6 (cpManifold 3) = 0 := by
  have hv1 : (cpManifold 3).v 1 = 0 := rfl
  have hv2 : (cpManifold 3).v 2 = 0 := by
    refine TruncPoly.ext (funext fun i => ?_); fin_cases i <;> decide
  have hv3 : (cpManifold 3).v 3 = 0 := rfl
  have hv4 : (cpManifold 3).v 4 = 0 := (cpManifold 3).v_eq_zero_of_two_mul_gt (by decide)
  have hv5 : (cpManifold 3).v 5 = 0 := (cpManifold 3).v_eq_zero_of_two_mul_gt (by decide)
  have hv6 : (cpManifold 3).v 6 = 0 := (cpManifold 3).v_eq_zero_of_two_mul_gt (by decide)
  have hw1 : (cpManifold 3).w 1 = 0 := by rw [(cpManifold 3).w_one, hv1]
  have hw3 : (cpManifold 3).w 3 = 0 := by rw [(cpManifold 3).w_three, hv3, hv2, map_zero, add_zero]
  have hw6 : (cpManifold 3).w 6 = 0 := by
    rw [(cpManifold 3).w_six, hv6, hv5, hv4, hv3, map_zero, map_zero]; simp
  have hvec := swVector6_eq_of_three (a := 0) (b := 0) (c := 0) (cpManifold 3)
    (by simp [hw6]) (by simp [hw1]) (by simp [hw3])
  rw [hvec]; ext i; fin_cases i <;> rfl

/-- Exact basis and dimension of `swSubspace6` (`dim_{𝔽₂} 𝔑₆ = 3 = thomCobordismDim 6`). -/
theorem swSubspace6_basis_and_finrank :
    LinearIndependent (ZMod 2)
      ![swVector6 (rpManifold 6), swVector6 (rpProdManifold 4 2),
        swVector6 (prodRPManifold (rpProdManifold 2 2) 2)] ∧
    Submodule.span (ZMod 2)
      {swVector6 (rpManifold 6), swVector6 (rpProdManifold 4 2),
        swVector6 (prodRPManifold (rpProdManifold 2 2) 2)} = swSubspace6 ∧
    Module.finrank (ZMod 2) swSubspace6 = 3 ∧
    Module.finrank (ZMod 2) swSubspace6 = thomCobordismDim 6 := by
  have hind : LinearIndependent (ZMod 2)
      ![swVector6 (rpManifold 6), swVector6 (rpProdManifold 4 2),
        swVector6 (prodRPManifold (rpProdManifold 2 2) 2)] := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have h0 := congrFun hg 0; have h2 := congrFun hg 2; have h3 := congrFun hg 3
    rw [Fin.sum_univ_three, rpManifold_sw6, rpProdManifold42_sw6, rp2Cube_sw6] at h0 h2 h3
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, smul_eq_mul, mul_one, mul_zero, add_zero] at h0 h2 h3
    have hz : ∀ a b c : ZMod 2, a + b + c = 0 → a + b = 0 → a + c = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by decide
    rcases hz (g 0) (g 1) (g 2) h0 h2 h3 with ⟨ha, hb, hc⟩
    fin_cases i <;> assumption
  have hspan : Submodule.span (ZMod 2)
      {swVector6 (rpManifold 6), swVector6 (rpProdManifold 4 2),
        swVector6 (prodRPManifold (rpProdManifold 2 2) 2)} = swSubspace6 := by
    refine le_antisymm (Submodule.span_le.mpr fun v hv => by
      rcases hv with rfl | rfl | rfl <;> exact swVector6_mem _) ?_
    intro v hv
    have hcomb : v = (v 0 + v 10 + v 3) • swVector6 (rpManifold 6) +
        (v 0 + v 3) • swVector6 (rpProdManifold 4 2) +
        (v 0 + v 10) • swVector6 (prodRPManifold (rpProdManifold 2 2) 2) := by
      rw [rpManifold_sw6, rpProdManifold42_sw6, rp2Cube_sw6]
      have hz0 : ∀ a b : ZMod 2, b + (a + b) = a := by decide
      have hz2 : ∀ a b c : ZMod 2, (a + b + c) + (a + c) = b := by decide
      have hz3 : ∀ a b c : ZMod 2, (a + b + c) + (a + b) = c := by decide
      ext i; fin_cases i <;>
        simp [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1,
          hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2, hz0, hz2, hz3]
    rw [hcomb]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have heq : swSubspace6 ≃ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
    { toFun := fun x => ![x.1 0, x.1 10, x.1 3],
      map_add' := fun _ _ => by ext i; fin_cases i <;> rfl,
      map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl,
      invFun := fun c => ⟨![c 0, c 0, c 1, c 2, c 0, c 2, c 2, c 1, c 0, c 1, c 1],
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩,
      left_inv := fun ⟨v, hv⟩ => Subtype.ext (by
        ext i; fin_cases i <;>
          simp [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1,
            hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2]),
      right_inv := fun c => by ext i; fin_cases i <;> rfl }
  have hdim : Module.finrank (ZMod 2) swSubspace6 = 3 := by
    rw [heq.finrank_eq, Module.finrank_fin_fun]
  exact ⟨hind, hspan, hdim, hdim.trans thomCobordismDim_0_to_10.2.2.2.2.2.2.1.symm⟩

/-- Exact 7D Stiefel–Whitney vectors of `P(1, 2) × ℝℙ²` and `W⁵ × ℝℙ²`, and exact span/dimension
of `swSubspace7` (`dim_{𝔽₂} 𝔑₇ = 1 = thomCobordismDim 7`). -/
theorem swSubspace7_generators_and_finrank :
    swVector7 (prodRPManifold doldManifold12 2) = ![0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0] ∧
    swVector7 (prodRPManifold wuManifold5 2) = swVector7 (prodRPManifold doldManifold12 2) ∧
    Submodule.span (ZMod 2) {swVector7 (prodRPManifold doldManifold12 2)} = swSubspace7 ∧
    Module.finrank (ZMod 2) swSubspace7 = 1 ∧
    Module.finrank (ZMod 2) swSubspace7 = thomCobordismDim 7 := by
  have hdold : swVector7 (prodRPManifold doldManifold12 2) =
      ![0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0] :=
    swVector7_eq_of_w2w5 _ ((prodRP2_dim5_w2w5 doldManifold12).trans
      doldManifold12_sw_classes.2.2.2.2.2.2.2.2.1)
  have hwu : swVector7 (prodRPManifold wuManifold5 2) =
      ![0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0] :=
    swVector7_eq_of_w2w5 _ ((prodRP2_dim5_w2w5 wuManifold5).trans
      wuManifold5_sw_classes.2.2.2.2.2.2.2.1)
  have hspan : Submodule.span (ZMod 2) {swVector7 (prodRPManifold doldManifold12 2)} = swSubspace7 := by
    refine le_antisymm (Submodule.span_le.mpr fun v hv => by rcases hv with rfl; exact swVector7_mem _) ?_
    intro v hv; rw [Submodule.mem_span_singleton]; refine ⟨v 2, ?_⟩
    rw [hdold]; ext i; fin_cases i <;>
      simp [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1,
        hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.1,
        hv.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.1,
        hv.2.2.2.2.2.2.2.2.2.2.2.2.2]
  have heq : swSubspace7 ≃ₗ[ZMod 2] (Fin 1 → ZMod 2) :=
    { toFun := fun x => ![x.1 2],
      map_add' := fun _ _ => by ext i; fin_cases i; rfl,
      map_smul' := fun _ _ => by ext i; fin_cases i; rfl,
      invFun := fun c => ⟨![0, 0, c 0, 0, 0, c 0, 0, 0, 0, c 0, 0, 0, 0, 0, 0],
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩,
      left_inv := fun ⟨v, hv⟩ => Subtype.ext (by
        ext i; fin_cases i <;>
          simp [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2.1,
            hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.1,
            hv.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hv.2.2.2.2.2.2.2.2.2.2.2.2.2]),
      right_inv := fun c => by ext i; fin_cases i; rfl }
  have hdim : Module.finrank (ZMod 2) swSubspace7 = 1 := by
    rw [heq.finrank_eq, Module.finrank_fin_fun]
  exact ⟨hdold, hwu.trans hdold.symm, hspan, hdim,
    hdim.trans thomCobordismDim_0_to_10.2.2.2.2.2.2.2.1.symm⟩

/-! ### Part 3: Master Theorem (`wu_manifold_and_higher_cobordism_master`) -/

/-- **Master Theorem (`wu_manifold_and_higher_cobordism_master`):**
Packages the 5D Wu manifold `W⁵ = SU(3)/SO(3)` (`w₁ = 0`, `w₂ ≠ 0`, `w₂ w₃ = 1`, `[W⁵] = [P(1,2)]`),
universal Wu–Adem cobordism relations in dimensions 6 and 7, vanishing of `ℂℙ³`, concrete bases
and exact `Module.finrank` equality with `thomCobordismDim 6 = 3` and `thomCobordismDim 7 = 1`. -/
theorem wu_manifold_and_higher_cobordism_master :
    (wuManifold5.w 1 = 0 ∧ wuManifold5.w 2 ≠ 0 ∧
      wuManifold5.evalTop (wuManifold5.w 2 * wuManifold5.w 3) = 1 ∧
      swVector5 wuManifold5 = swVector5 doldManifold12) ∧
    (∀ M : PoincareSteenrodManifold 6, swVector6 M ∈ swSubspace6) ∧
    swVector6 (cpManifold 3) = 0 ∧
    LinearIndependent (ZMod 2)
      ![swVector6 (rpManifold 6), swVector6 (rpProdManifold 4 2),
        swVector6 (prodRPManifold (rpProdManifold 2 2) 2)] ∧
    Module.finrank (ZMod 2) swSubspace6 = thomCobordismDim 6 ∧
    (∀ M : PoincareSteenrodManifold 7, swVector7 M ∈ swSubspace7) ∧
    (swVector7 (prodRPManifold doldManifold12 2) = ![0, 0, 1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 0] ∧
      swVector7 (prodRPManifold wuManifold5 2) = swVector7 (prodRPManifold doldManifold12 2)) ∧
    Module.finrank (ZMod 2) swSubspace7 = thomCobordismDim 7 :=
  ⟨⟨wuManifold5_sw_classes.2.1, wuManifold5_sw_classes.2.2.2.1,
    wuManifold5_sw_classes.2.2.2.2.2.2.2.1, wuManifold5_sw_classes.2.2.2.2.2.2.2.2.2⟩,
   swVector6_mem, cpManifold3_sw6_eq_zero, swSubspace6_basis_and_finrank.1,
   swSubspace6_basis_and_finrank.2.2.2, swVector7_mem,
   ⟨swSubspace7_generators_and_finrank.1, swSubspace7_generators_and_finrank.2.1⟩,
   swSubspace7_generators_and_finrank.2.2.2.2⟩

end EverythingIsALie.Topology.WuAdemCobordism
