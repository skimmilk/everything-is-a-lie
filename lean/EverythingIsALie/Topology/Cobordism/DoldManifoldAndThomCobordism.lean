/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Topology.AdamsBordism.ProductSteenrodManifolds

/-!
# 5D Dold Manifold `P(1, 2)`, Exact SW-Subspace Bases (`d = 1..5`), and Thom's Ring `𝔑_*`

1. **Concrete 5D Dold Manifold `P(1, 2) = (S¹ × ℂℙ²) / ℤ₂` (`doldManifold12`):**
   Constructs `doldManifold12 : PoincareSteenrodManifold 5` over
   `H^*(P(1, 2); 𝔽₂) ≅ 𝔽₂[c, d] / (c², d³)` (`deg c = 1`, `deg d = 2`, `dim = 6`), with explicit
   Steenrod squares (`Sq¹ d = c d`, `Sq² d = d²`, `Sq²(c d) = c d²`, `Sq^r = 0` for `r ≥ 3`)
   satisfying the full Cartan formula, low-degree Adem relations, and Wu duality (`v = 1 + d`).
   Proves `w₁ = 0` (orientable), `w₂ = d ≠ 0` (non-Spin), `w(P(1, 2)) = (1 + c)(1 + c + d)³`,
   and `w₂ w₃[P(1, 2)] = 1`.

2. **Exact Stiefel–Whitney Subspace Bases and `Module.finrank` (`d = 1..5`):**
   Proves exact subspace spanning, linear independence, and dimensions `(0, 1, 0, 2, 1)` generated
   by `ℝℙ²` (`d = 2`), `{ℝℙ⁴, ℂℙ²}` (`d = 4`, with `[ℂℙ²] = [ℝℙ² × ℝℙ²]`), and `P(1, 2)` (`d = 5`).

3. **Thom's Non-Dyadic Partition Dimensions for `𝔑_* = 𝔽₂[x_k : k ≠ 2^r - 1]`:**
   Defines `isDyadicMinusOne`, constructs the structurally recursive duplicate-free partition list
   `nonDyadicPartLists`, proves exact membership and `Nodup`, defines `thomCobordismDim`,
   evaluates `d = 0..10` to `(1, 0, 1, 0, 2, 1, 3, 1, 5, 3, 8)`, matches `finrank swSubspace_d`
   for `d = 1..5`, and packages `wu_adem_dold_cobordism_master`.
-/

namespace EverythingIsALie.Topology.WuAdemCobordism

open scoped BigOperators

/-! ### Part 1: Concrete 5D Dold Manifold `P(1, 2)` (`H^* ≅ 𝔽₂[c, d] / (c², d³)`) -/

/-- Generators `c` (`deg 1`), `d` (`deg 2`), `c d`, `d²`, `c d²` of `H^*(P(1, 2); 𝔽₂)`. -/
def doldC : BiPoly 1 2 := TruncPoly.mono 1 (TruncPoly.mono 0 1)
def doldD : BiPoly 1 2 := TruncPoly.mono 0 (TruncPoly.mono 1 1)
def doldCD : BiPoly 1 2 := TruncPoly.mono 1 (TruncPoly.mono 1 1)
def doldD2 : BiPoly 1 2 := TruncPoly.mono 0 (TruncPoly.mono 2 1)
def doldCD2 : BiPoly 1 2 := TruncPoly.mono 1 (TruncPoly.mono 2 1)

private lemma dold_antidiag1 : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
private lemma dold_antidiag2 : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := by decide
private lemma zmod2_two_zero : (2 : ZMod 2) = 0 := by decide

private lemma dold_mul_00 (x y : BiPoly 1 2) :
    ((x * y).coeff 0).coeff 0 = (x.coeff 0).coeff 0 * (y.coeff 0).coeff 0 := by
  rw [TruncPoly.mul_coeff, TruncPoly.sum_coeff]
  change ∑ p ∈ Finset.antidiagonal 0, (x.coeffNat p.1 * y.coeffNat p.2).coeff 0 = _
  simp [TruncPoly.coeffNat, TruncPoly.mul_coeff]

private lemma dold_mul_10 (x y : BiPoly 1 2) :
    ((x * y).coeff 1).coeff 0 =
      (x.coeff 0).coeff 0 * (y.coeff 1).coeff 0 + (x.coeff 1).coeff 0 * (y.coeff 0).coeff 0 := by
  rw [TruncPoly.mul_coeff, TruncPoly.sum_coeff]
  change ∑ p ∈ Finset.antidiagonal 1, (x.coeffNat p.1 * y.coeffNat p.2).coeff 0 = _
  rw [dold_antidiag1, Finset.sum_pair (by decide)]; simp [TruncPoly.coeffNat, TruncPoly.mul_coeff]

private lemma dold_mul_01 (x y : BiPoly 1 2) :
    ((x * y).coeff 0).coeff 1 =
      (x.coeff 0).coeff 0 * (y.coeff 0).coeff 1 + (x.coeff 0).coeff 1 * (y.coeff 0).coeff 0 := by
  rw [TruncPoly.mul_coeff, TruncPoly.sum_coeff]
  change ∑ p ∈ Finset.antidiagonal 0, (x.coeffNat p.1 * y.coeffNat p.2).coeff 1 = _
  simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    TruncPoly.coeffNat_of_lt _ (by decide : 0 < 2), TruncPoly.mul_coeff]
  change ∑ q ∈ Finset.antidiagonal 1, _ = _
  rw [dold_antidiag1, Finset.sum_pair (by decide)]; simp [TruncPoly.coeffNat]

private lemma dold_mul_11 (x y : BiPoly 1 2) :
    ((x * y).coeff 1).coeff 1 =
      (x.coeff 0).coeff 0 * (y.coeff 1).coeff 1 + (x.coeff 0).coeff 1 * (y.coeff 1).coeff 0 +
      (x.coeff 1).coeff 0 * (y.coeff 0).coeff 1 + (x.coeff 1).coeff 1 * (y.coeff 0).coeff 0 := by
  rw [TruncPoly.mul_coeff, TruncPoly.sum_coeff]
  change ∑ p ∈ Finset.antidiagonal 1, (x.coeffNat p.1 * y.coeffNat p.2).coeff 1 = _
  rw [dold_antidiag1, Finset.sum_pair (by decide)]
  simp only [TruncPoly.coeffNat_of_lt _ (by decide : 0 < 2),
    TruncPoly.coeffNat_of_lt _ (by decide : 1 < 2), TruncPoly.mul_coeff]
  change (∑ q ∈ Finset.antidiagonal 1, _) + (∑ q ∈ Finset.antidiagonal 1, _) = _
  rw [dold_antidiag1, Finset.sum_pair (by decide)]; simp [TruncPoly.coeffNat, add_assoc]

private lemma dold_mul_02 (x y : BiPoly 1 2) :
    ((x * y).coeff 0).coeff 2 =
      (x.coeff 0).coeff 0 * (y.coeff 0).coeff 2 + (x.coeff 0).coeff 1 * (y.coeff 0).coeff 1 +
      (x.coeff 0).coeff 2 * (y.coeff 0).coeff 0 := by
  rw [TruncPoly.mul_coeff, TruncPoly.sum_coeff]
  change ∑ p ∈ Finset.antidiagonal 0, (x.coeffNat p.1 * y.coeffNat p.2).coeff 2 = _
  simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    TruncPoly.coeffNat_of_lt _ (by decide : 0 < 2), TruncPoly.mul_coeff]
  change ∑ q ∈ Finset.antidiagonal 2, _ = _
  rw [dold_antidiag2, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp [TruncPoly.coeffNat]; ring

private lemma dold_mul_12 (x y : BiPoly 1 2) :
    ((x * y).coeff 1).coeff 2 =
      (x.coeff 0).coeff 0 * (y.coeff 1).coeff 2 + (x.coeff 0).coeff 1 * (y.coeff 1).coeff 1 +
      (x.coeff 0).coeff 2 * (y.coeff 1).coeff 0 + (x.coeff 1).coeff 0 * (y.coeff 0).coeff 2 +
      (x.coeff 1).coeff 1 * (y.coeff 0).coeff 1 + (x.coeff 1).coeff 2 * (y.coeff 0).coeff 0 := by
  rw [TruncPoly.mul_coeff, TruncPoly.sum_coeff]
  change ∑ p ∈ Finset.antidiagonal 1, (x.coeffNat p.1 * y.coeffNat p.2).coeff 2 = _
  rw [dold_antidiag1, Finset.sum_pair (by decide)]
  simp only [TruncPoly.coeffNat_of_lt _ (by decide : 0 < 2),
    TruncPoly.coeffNat_of_lt _ (by decide : 1 < 2), TruncPoly.mul_coeff]
  change (∑ q ∈ Finset.antidiagonal 2, _) + (∑ q ∈ Finset.antidiagonal 2, _) = _
  rw [dold_antidiag2, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp [TruncPoly.coeffNat]; ring

/-- Explicit Steenrod squares on `H^*(P(1, 2); 𝔽₂)`: `Sq⁰ = id`, `Sq¹(d) = c d`,
`Sq²(d) = d²`, `Sq²(c d) = c d²`, and `Sq^r = 0` for `r ≥ 3`. -/
def doldSq : ℕ → BiPoly 1 2 →ₗ[ZMod 2] BiPoly 1 2
  | 0 => LinearMap.id
  | 1 =>
    { toFun := fun f => ⟨fun i => ⟨fun j => if i.1 = 1 ∧ j.1 = 1 then (f.coeff 0).coeff 1 else 0⟩⟩
      map_add' := fun _ _ => by ext i j; fin_cases i <;> fin_cases j <;> simp
      map_smul' := fun _ _ => by ext i j; fin_cases i <;> fin_cases j <;> simp }
  | 2 =>
    { toFun := fun f => ⟨fun i => ⟨fun j => if j.1 = 2 then (f.coeff i).coeff 1 else 0⟩⟩
      map_add' := fun _ _ => by ext i j; fin_cases i <;> fin_cases j <;> simp
      map_smul' := fun _ _ => by ext i j; fin_cases i <;> fin_cases j <;> simp }
  | _ + 3 => 0

private lemma doldSq_cartan (n : ℕ) (x y : BiPoly 1 2) :
    doldSq n (x * y) = ∑ i ∈ Finset.range (n + 1), doldSq i x * doldSq (n - i) y := by
  match n with
  | 0 => simp [doldSq]
  | 1 =>
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [doldSq, dold_mul_00, dold_mul_10, dold_mul_01, dold_mul_11, dold_mul_02, dold_mul_12]
    ring_nf; simp [zmod2_two_zero]
  | 2 =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [doldSq, dold_mul_00, dold_mul_10, dold_mul_01, dold_mul_11, dold_mul_02, dold_mul_12]
    ring
  | 3 =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [doldSq, dold_mul_00, dold_mul_10, dold_mul_01, dold_mul_11, dold_mul_02, dold_mul_12]
  | 4 =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [doldSq, dold_mul_00, dold_mul_10, dold_mul_01, dold_mul_11, dold_mul_02, dold_mul_12]
  | k + 5 =>
    simp only [doldSq, LinearMap.zero_apply]; symm
    refine Finset.sum_eq_zero fun i hi => ?_
    have hle : i ≤ k + 5 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases h1 : i < 3
    · obtain ⟨t, ht⟩ : ∃ t, k + 5 - i = t + 3 := ⟨k + 5 - i - 3, by omega⟩; rw [ht]; simp
    · obtain ⟨t, ht⟩ : ∃ t, i = t + 3 := ⟨i - 3, by omega⟩; rw [ht]; simp

/-- **Concrete 5D Dold Manifold `P(1, 2) = (S¹ × ℂℙ²) / ℤ₂`:**
Exact `PoincareSteenrodManifold 5` structure on `H^*(P(1, 2); 𝔽₂) ≅ 𝔽₂[c, d] / (c², d³)`. -/
def doldManifold12 : PoincareSteenrodManifold 5 where
  A := BiPoly 1 2
  commRing := inferInstance
  algebra := inferInstance
  homog k :=
    { carrier := {f | ∀ (i : Fin 2) (j : Fin 3), i.1 + 2 * j.1 ≠ k → (f.coeff i).coeff j = 0}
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
    by_cases h1 : p.1 + 2 * q.1 = a
    · rw [hy ⟨p.2, by omega⟩ ⟨q.2, by omega⟩ (by dsimp only; omega), mul_zero]
    · rw [hx ⟨p.1, by omega⟩ ⟨q.1, by omega⟩ h1, zero_mul]
  homog_eq_zero_of_gt := fun {k x} hk hx => by ext i j; exact hx i j (by omega)
  evalTop := ⟨⟨fun f => (f.coeff 1).coeff 2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  evalTop_eq_zero_of_ne := fun {_ _} hk hx => hx 1 2 (Ne.symm hk)
  poincare_nondeg := fun {k x} hx hpair => by
    ext i j
    by_cases hdeg : i.1 + 2 * j.1 = k
    · let y : BiPoly 1 2 := TruncPoly.mono (1 - i.1) (TruncPoly.mono (2 - j.1) 1)
      have hy : ∀ (a : Fin 2) (b : Fin 3), a.1 + 2 * b.1 ≠ 5 - k → (y.coeff a).coeff b = 0 := by
        intro a b hab; simp only [y, TruncPoly.mono_coeff]
        by_cases ha : a.1 = 1 - i.1
        · rw [if_pos ha, TruncPoly.mono_coeff, if_neg (by omega)]
        · rw [if_neg ha, TruncPoly.zero_coeff]
      have h : ((x * y).coeff 1).coeff 2 = 0 := hpair y hy
      rw [dold_mul_12] at h
      fin_cases i <;> fin_cases j <;> simpa [y, TruncPoly.mono_coeff] using h
    · exact hx i j hdeg
  Sq := doldSq
  sq_mem_homog := fun {r k x} hx i j hij => by
    match r with
    | 0 => exact hx i j hij
    | 1 =>
      change (if i.1 = 1 ∧ j.1 = 1 then (x.coeff 0).coeff 1 else 0) = 0
      split_ifs with h; exact hx 0 1 (by omega); rfl
    | 2 =>
      change (if j.1 = 2 then (x.coeff i).coeff 1 else 0) = 0
      split_ifs with h; exact hx i 1 (by omega); rfl
    | _ + 3 => rfl
  sq_zero := fun _ => rfl
  sq_self := fun {k x} hx => by
    ext i j; rw [sq]
    have hz : ∀ a : ZMod 2, a = a * a := by decide
    match k with
    | 0 =>
      fin_cases i <;> fin_cases j <;>
        simp [doldSq, dold_mul_00, dold_mul_01, dold_mul_02, dold_mul_10, dold_mul_11, dold_mul_12,
          hx 0 1 (by decide), hx 0 2 (by decide), hx 1 0 (by decide), hx 1 1 (by decide), hx 1 2 (by decide)]
      exact hz _
    | 1 =>
      fin_cases i <;> fin_cases j <;>
        simp [doldSq, dold_mul_00, dold_mul_01, dold_mul_02, dold_mul_10, dold_mul_11, dold_mul_12,
          hx 0 0 (by decide), hx 0 1 (by decide), hx 0 2 (by decide), hx 1 1 (by decide), hx 1 2 (by decide)]
    | 2 =>
      fin_cases i <;> fin_cases j <;>
        simp [doldSq, dold_mul_00, dold_mul_01, dold_mul_02, dold_mul_10, dold_mul_11, dold_mul_12,
          hx 0 0 (by decide), hx 0 2 (by decide), hx 1 0 (by decide), hx 1 1 (by decide), hx 1 2 (by decide)]
      exact hz _
    | k + 3 =>
      fin_cases i <;> fin_cases j <;>
        simp [doldSq, dold_mul_00, dold_mul_01, dold_mul_02, dold_mul_10, dold_mul_11, dold_mul_12,
          hx 0 0 (by omega), hx 0 1 (by omega), hx 1 0 (by omega)]
  sq_gt := fun {r k x} hkr hx => by
    ext i j
    match r with
    | 0 => omega
    | 1 =>
      change (if i.1 = 1 ∧ j.1 = 1 then (x.coeff 0).coeff 1 else 0) = 0
      split_ifs with h; exact hx 0 1 (by omega); rfl
    | 2 =>
      change (if j.1 = 2 then (x.coeff i).coeff 1 else 0) = 0
      split_ifs with h; exact hx i 1 (by omega); rfl
    | _ + 3 => rfl
  cartan := doldSq_cartan
  adem_1_1 := fun _ => by ext i j; fin_cases i <;> fin_cases j <;> rfl
  adem_1_2 := fun _ => by ext i j; fin_cases i <;> fin_cases j <;> rfl
  adem_2_2 := fun _ => by ext i j; fin_cases i <;> fin_cases j <;> rfl
  v := fun k => match k with | 0 => 1 | 2 => doldD | _ => 0
  v_zero := rfl
  v_mem_homog := fun k i j hij => by
    match k with
    | 0 => fin_cases i <;> fin_cases j <;> simp_all
    | 1 => rfl
    | 2 => fin_cases i <;> fin_cases j <;> simp_all [doldD, TruncPoly.mono_coeff]
    | _ + 3 => rfl
  wu_duality := fun {k x} hk hx => by
    match k with
    | 0 => simp [doldSq]
    | 2 =>
      change (x.coeff 1).coeff 1 = ((doldD * x).coeff 1).coeff 2
      rw [dold_mul_12]; simp [doldD, TruncPoly.mono_coeff]
    | 1 | 3 | 4 | 5 => change (0 : ZMod 2) = ((0 * x).coeff 1).coeff 2; simp

/-- **Exact Stiefel–Whitney Classes and Total Polynomial of `P(1, 2)`:**
`w₀ = 1`, `w₁ = 0` (**orientable**), `w₂ = d ≠ 0` (**non-Spin**), `w₃ = c d`, `w₄ = d²`, `w₅ = 0`,
`∑ w_k = (1 + c)(1 + c + d)³`, and `w₂ w₃[P(1, 2)] = 1`. -/
theorem doldManifold12_sw_classes :
    doldManifold12.w 0 = 1 ∧ doldManifold12.w 1 = 0 ∧ doldManifold12.w 2 = doldD ∧
    doldManifold12.w 2 ≠ 0 ∧ doldManifold12.w 3 = doldCD ∧ doldManifold12.w 4 = doldD2 ∧
    doldManifold12.w 5 = 0 ∧
    (doldManifold12.w 0 + doldManifold12.w 1 + doldManifold12.w 2 +
      doldManifold12.w 3 + doldManifold12.w 4 + doldManifold12.w 5 =
      ((1 + doldC) * (1 + doldC + doldD) ^ 3 : BiPoly 1 2)) ∧
    doldManifold12.evalTop (doldManifold12.w 2 * doldManifold12.w 3) = 1 ∧
    swVector5 doldManifold12 = ![0, 0, 1, 0, 0, 0, 0] := by
  have hw0 : doldManifold12.w 0 = 1 := doldManifold12.w_zero
  have hv1 : doldManifold12.v 1 = 0 := rfl
  have hw1 : doldManifold12.w 1 = 0 := by rw [doldManifold12.w_one, hv1]
  have hw2 : doldManifold12.w 2 = doldD := by
    rw [doldManifold12.w_two, hv1, zero_pow (by decide : 2 ≠ 0), add_zero]; rfl
  have hw2_ne : doldManifold12.w 2 ≠ 0 := fun h => by
    have hc : ((doldManifold12.w 2).coeff 0).coeff 1 = (0 : ZMod 2) := by rw [h]; rfl
    rw [hw2] at hc; exact absurd hc (by decide)
  have hw3 : doldManifold12.w 3 = doldCD := by
    rw [doldManifold12.w_three]; refine TruncPoly.ext (funext fun i => TruncPoly.ext (funext fun j => ?_))
    fin_cases i <;> fin_cases j <;> decide
  have hw4 : doldManifold12.w 4 = doldD2 := by
    rw [doldManifold12.w_four]; refine TruncPoly.ext (funext fun i => TruncPoly.ext (funext fun j => ?_))
    fin_cases i <;> fin_cases j <;> decide
  have hw5 : doldManifold12.w 5 = 0 := by
    rw [doldManifold12.w_five]; refine TruncPoly.ext (funext fun i => TruncPoly.ext (funext fun j => ?_))
    fin_cases i <;> fin_cases j <;> decide
  have htotal : doldManifold12.w 0 + doldManifold12.w 1 + doldManifold12.w 2 +
      doldManifold12.w 3 + doldManifold12.w 4 + doldManifold12.w 5 =
      ((1 + doldC) * (1 + doldC + doldD) ^ 3 : BiPoly 1 2) := by
    rw [hw0, hw1, hw2, hw3, hw4, hw5]
    refine TruncPoly.ext (funext fun i => TruncPoly.ext (funext fun j => ?_))
    fin_cases i <;> fin_cases j <;> decide
  have hw23 : doldManifold12.evalTop (doldManifold12.w 2 * doldManifold12.w 3) = 1 := by
    rw [hw2, hw3]; change ((doldD * doldCD).coeff 1).coeff 2 = 1; decide
  have hvec : swVector5 doldManifold12 = ![0, 0, 1, 0, 0, 0, 0] := by
    have hrel := doldManifold12.sw_relations_dim5
    ext i; fin_cases i <;>
      simp [swVector5, hw23, hrel.1, hrel.2.1, hrel.2.2.1, hrel.2.2.2.1, hrel.2.2.2.2.1, hrel.2.2.2.2.2]
  exact ⟨hw0, hw1, hw2, hw2_ne, hw3, hw4, hw5, htotal, hw23, hvec⟩

/-! ### Part 2: Exact Stiefel–Whitney Subspace Bases and `Module.finrank` (`d = 1..5`) -/

theorem swSubspace1_finrank : Module.finrank (ZMod 2) swSubspace1 = 0 := by
  rw [swSubspace1_eq_bot, finrank_bot]

theorem swSubspace2_span_and_finrank :
    Submodule.span (ZMod 2) {swVector2 (rpManifold 2)} = swSubspace2 ∧
    Module.finrank (ZMod 2) swSubspace2 = 1 := by
  have hspan : Submodule.span (ZMod 2) {swVector2 (rpManifold 2)} = swSubspace2 := by
    refine le_antisymm (Submodule.span_le.mpr fun v hv => by rcases hv with rfl; exact swVector2_mem _) ?_
    intro v hv; rw [Submodule.mem_span_singleton]; refine ⟨v 0, ?_⟩
    rw [rpManifold_sw2]; ext i; fin_cases i
    · simp
    · change v 0 * 1 = v 1; rw [mul_one]; exact hv
  have heq : swSubspace2 ≃ₗ[ZMod 2] (Fin 1 → ZMod 2) :=
    { toFun := fun x => ![x.1 0], map_add' := fun _ _ => by ext i; fin_cases i; rfl,
      map_smul' := fun _ _ => by ext i; fin_cases i; rfl, invFun := fun c => ⟨![c 0, c 0], rfl⟩,
      left_inv := fun ⟨v, hv⟩ => Subtype.ext (by ext i; fin_cases i; rfl; exact hv),
      right_inv := fun c => by ext i; fin_cases i; rfl }
  exact ⟨hspan, by rw [heq.finrank_eq, Module.finrank_fin_fun]⟩

theorem swSubspace3_finrank : Module.finrank (ZMod 2) swSubspace3 = 0 := by
  rw [swSubspace3_eq_bot, finrank_bot]

/-- In dimension 4, `swVector4 ℝℙ⁴` and `swVector4 ℂℙ²` are linearly independent over `𝔽₂` and span
the exact 2-dimensional subspace `swSubspace4` (`𝔑₄ ≅ ℤ₂²`), with `[ℂℙ²] = [ℝℙ² × ℝℙ²]`. -/
theorem swSubspace4_basis_and_finrank :
    LinearIndependent (ZMod 2) ![swVector4 (rpManifold 4), swVector4 (cpManifold 2)] ∧
    Submodule.span (ZMod 2) {swVector4 (rpManifold 4), swVector4 (cpManifold 2)} = swSubspace4 ∧
    Module.finrank (ZMod 2) swSubspace4 = 2 := by
  have hind : LinearIndependent (ZMod 2) ![swVector4 (rpManifold 4), swVector4 (cpManifold 2)] := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have h4 : (∑ j : Fin 2, g j • ![swVector4 (rpManifold 4), swVector4 (cpManifold 2)] j) 4 = 0 :=
      congrFun hg 4
    have h2 : (∑ j : Fin 2, g j • ![swVector4 (rpManifold 4), swVector4 (cpManifold 2)] j) 2 = 0 :=
      congrFun hg 2
    rw [Fin.sum_univ_two, rpManifold_sw4, cpManifold2_sw4] at h4 h2
    simp only [Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at h4 h2
    fin_cases i <;> assumption
  have hspan : Submodule.span (ZMod 2) {swVector4 (rpManifold 4), swVector4 (cpManifold 2)} =
      swSubspace4 := by
    refine le_antisymm (Submodule.span_le.mpr fun v hv => by
      rcases hv with rfl | rfl; exact swVector4_mem (rpManifold 4); exact swVector4_mem (cpManifold 2)) ?_
    intro v hv
    have hv0 : v 0 = v 4 + v 2 := by
      have hz : ∀ a b c : ZMod 2, a + b + c = 0 → a = c + b := by decide
      exact hz (v 0) (v 2) (v 4) hv.2.2
    have hcomb : v = v 4 • swVector4 (rpManifold 4) + v 2 • swVector4 (cpManifold 2) := by
      rw [rpManifold_sw4, cpManifold2_sw4]; ext i; fin_cases i <;> simp [hv0, hv.1, hv.2.1]
    rw [hcomb]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have heq : swSubspace4 ≃ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
    { toFun := fun x => ![x.1 4, x.1 2], map_add' := fun _ _ => by ext i; fin_cases i <;> rfl,
      map_smul' := fun _ _ => by ext i; fin_cases i <;> rfl,
      invFun := fun c => ⟨![c 0 + c 1, 0, c 1, 0, c 0], ⟨rfl, rfl, by
        have hz : ∀ a b : ZMod 2, (a + b) + b + a = 0 := by decide
        exact hz (c 0) (c 1)⟩⟩,
      left_inv := fun ⟨v, hv⟩ => Subtype.ext (by
        have hv0 : v 0 = v 4 + v 2 := by
          have hz : ∀ a b c : ZMod 2, a + b + c = 0 → a = c + b := by decide
          exact hz (v 0) (v 2) (v 4) hv.2.2
        ext i; fin_cases i <;> simp [hv0, hv.1, hv.2.1]),
      right_inv := fun c => by ext i; fin_cases i <;> rfl }
  exact ⟨hind, hspan, by rw [heq.finrank_eq, Module.finrank_fin_fun]⟩

/-- In dimension 5, `swVector5 P(1, 2)` spans the exact 1-dimensional subspace `swSubspace5`
(`𝔑₅ = ℤ₂`, `Ω₅^{SO}` torsion `w₂ w₃` detector). -/
theorem swSubspace5_span_and_finrank :
    Submodule.span (ZMod 2) {swVector5 doldManifold12} = swSubspace5 ∧
    Module.finrank (ZMod 2) swSubspace5 = 1 := by
  have hspan : Submodule.span (ZMod 2) {swVector5 doldManifold12} = swSubspace5 := by
    refine le_antisymm (Submodule.span_le.mpr fun v hv => by rcases hv with rfl; exact swVector5_mem _) ?_
    intro v hv; rw [Submodule.mem_span_singleton]; refine ⟨v 2, ?_⟩
    rw [doldManifold12_sw_classes.2.2.2.2.2.2.2.2.2]
    ext i; fin_cases i <;> simp [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2]
  have heq : swSubspace5 ≃ₗ[ZMod 2] (Fin 1 → ZMod 2) :=
    { toFun := fun x => ![x.1 2], map_add' := fun _ _ => by ext i; fin_cases i; rfl,
      map_smul' := fun _ _ => by ext i; fin_cases i; rfl,
      invFun := fun c => ⟨![0, 0, c 0, 0, 0, 0, 0], ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩,
      left_inv := fun ⟨v, hv⟩ => Subtype.ext (by
        ext i; fin_cases i <;> simp [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.1, hv.2.2.2.2.2]),
      right_inv := fun c => by ext i; fin_cases i; rfl }
  exact ⟨hspan, by rw [heq.finrank_eq, Module.finrank_fin_fun]⟩

/-! ### Part 3: Thom's Non-Dyadic Partition Dimensions for `𝔑_* = 𝔽₂[x_k : k ≠ 2^r - 1]` -/

/-- Predicate that `k` has the dyadic form `2^r - 1` (`k + 1 = 2^r`), excluded from Thom's
polynomial generators `𝔑_* = 𝔽₂[x_k : k ≠ 2^r - 1]`. -/
def isDyadicMinusOne (k : ℕ) : Prop := ∃ r : ℕ, k + 1 = 2 ^ r

/-- Computable boolean test for `isDyadicMinusOne k`. -/
def isDyadicMinusOneBool (k : ℕ) : Bool :=
  (List.range (k + 1)).any (fun r => k + 1 == 2 ^ r)

theorem isDyadicMinusOneBool_eq_true (k : ℕ) :
    isDyadicMinusOneBool k = true ↔ isDyadicMinusOne k := by
  simp only [isDyadicMinusOneBool, List.any_eq_true, List.mem_range, beq_iff_eq, isDyadicMinusOne]
  exact ⟨fun ⟨r, _, hr⟩ => ⟨r, hr⟩, fun ⟨r, hr⟩ => ⟨r, by have : r < 2 ^ r := Nat.lt_two_pow_self; omega, hr⟩⟩

/-- Structurally recursive partition enumerator (fuel `≥ d + m` is always sufficient). -/
def nonDyadicPartListsFuel : ℕ → ℕ → ℕ → List (List ℕ)
  | _, 0, _ => [[]]
  | _, _ + 1, 0 => []
  | 0, _ + 1, _ + 1 => []
  | fuel + 1, d + 1, m + 1 =>
    if !isDyadicMinusOneBool (m + 1) && m + 1 ≤ d + 1 then
      (nonDyadicPartListsFuel fuel (d - m) (m + 1)).map ((m + 1) :: ·) ++
        nonDyadicPartListsFuel fuel (d + 1) m
    else nonDyadicPartListsFuel fuel (d + 1) m

/-- Exact list of all non-increasing partitions of `d` into parts `1 ≤ k ≤ m` with
`¬ isDyadicMinusOne k`. -/
def nonDyadicPartLists (d m : ℕ) : List (List ℕ) := nonDyadicPartListsFuel (d + m) d m

private lemma mem_nonDyadicPartListsFuel_iff (fuel d m : ℕ) (hf : d + m ≤ fuel) (L : List ℕ) :
    L ∈ nonDyadicPartListsFuel fuel d m ↔
      L.sum = d ∧ L.Pairwise (· ≥ ·) ∧ (∀ k ∈ L, 1 ≤ k ∧ k ≤ m ∧ ¬ isDyadicMinusOne k) := by
  induction fuel generalizing d m L with
  | zero =>
    have hd : d = 0 := by omega
    subst hd; simp only [nonDyadicPartListsFuel, List.mem_singleton]
    refine ⟨by rintro rfl; simp, fun ⟨hsum, _, hmem⟩ => ?_⟩
    cases L with
    | nil => rfl
    | cons a _ => have := (hmem a List.mem_cons_self).1; simp only [List.sum_cons] at hsum; omega
  | succ fuel ih =>
    match d, m with
    | 0, m =>
      simp only [nonDyadicPartListsFuel, List.mem_singleton]
      refine ⟨by rintro rfl; simp, fun ⟨hsum, _, hmem⟩ => ?_⟩
      cases L with
      | nil => rfl
      | cons a _ => have := (hmem a List.mem_cons_self).1; simp only [List.sum_cons] at hsum; omega
    | d + 1, 0 =>
      simp only [nonDyadicPartListsFuel, List.not_mem_nil, false_iff, not_and]
      intro hsum _ hmem
      cases L with
      | nil => simp at hsum
      | cons a _ => have := hmem a List.mem_cons_self; omega
    | d + 1, m + 1 =>
      simp only [nonDyadicPartListsFuel]
      split_ifs with hcond
      · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
        have hnotd : ¬ isDyadicMinusOne (m + 1) := by
          rw [← isDyadicMinusOneBool_eq_true, hcond.1]; decide
        simp only [List.mem_append, List.mem_map]
        constructor
        · rintro (⟨t, ht, rfl⟩ | hwithout)
          · rw [ih (d - m) (m + 1) (by omega) t] at ht
            refine ⟨by simp [ht.1]; omega,
              List.pairwise_cons.mpr ⟨fun b hb => (ht.2.2 b hb).2.1, ht.2.1⟩, fun k hk => ?_⟩
            rcases List.mem_cons.mp hk with rfl | hkt
            · exact ⟨by omega, le_rfl, hnotd⟩
            · exact ht.2.2 k hkt
          · rw [ih (d + 1) m (by omega) L] at hwithout
            exact ⟨hwithout.1, hwithout.2.1, fun k hk =>
              ⟨(hwithout.2.2 k hk).1, by have := (hwithout.2.2 k hk).2.1; omega, (hwithout.2.2 k hk).2.2⟩⟩
        · rintro ⟨hsum, hpw, hmem⟩
          cases L with
          | nil => simp at hsum
          | cons a t =>
            have ha := hmem a List.mem_cons_self
            by_cases ham : a = m + 1
            · subst ham; left; refine ⟨t, ?_, rfl⟩
              rw [ih (d - m) (m + 1) (by omega) t]
              rw [List.pairwise_cons] at hpw; simp only [List.sum_cons] at hsum
              exact ⟨by omega, hpw.2, fun k hk =>
                ⟨(hmem k (List.mem_cons_of_mem _ hk)).1, hpw.1 k hk,
                  (hmem k (List.mem_cons_of_mem _ hk)).2.2⟩⟩
            · right; rw [ih (d + 1) m (by omega) (a :: t)]; rw [List.pairwise_cons] at hpw
              refine ⟨hsum, List.pairwise_cons.mpr hpw, fun k hk => ?_⟩
              rcases List.mem_cons.mp hk with rfl | hkt
              · exact ⟨ha.1, by omega, ha.2.2⟩
              · exact ⟨(hmem k hk).1, by have := hpw.1 k hkt; omega, (hmem k hk).2.2⟩
      · rw [ih (d + 1) m (by omega) L]
        refine ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun k hk =>
          ⟨(h3 k hk).1, by have := (h3 k hk).2.1; omega, (h3 k hk).2.2⟩⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun k hk => ?_⟩⟩
        have hkm := h3 k hk
        have hkne : k ≠ m + 1 := by
          intro heq; subst heq
          have hle : m + 1 ≤ d + 1 := by
            have := List.single_le_sum (fun x _ => Nat.zero_le x) (m + 1) hk; omega
          have hb : isDyadicMinusOneBool (m + 1) = false := by
            cases h : isDyadicMinusOneBool (m + 1)
            · rfl
            · exact absurd ((isDyadicMinusOneBool_eq_true _).mp h) hkm.2.2
          exact hcond (by simp [hb, hle])
        exact ⟨hkm.1, by omega, hkm.2.2⟩

/-- Exact characterization of `nonDyadicPartLists d m`. -/
theorem mem_nonDyadicPartLists_iff (d m : ℕ) (L : List ℕ) :
    L ∈ nonDyadicPartLists d m ↔
      L.sum = d ∧ L.Pairwise (· ≥ ·) ∧ (∀ k ∈ L, 1 ≤ k ∧ k ≤ m ∧ ¬ isDyadicMinusOne k) :=
  mem_nonDyadicPartListsFuel_iff (d + m) d m le_rfl L

private lemma nodup_nonDyadicPartListsFuel (fuel d m : ℕ) (hf : d + m ≤ fuel) :
    (nonDyadicPartListsFuel fuel d m).Nodup := by
  induction fuel generalizing d m with
  | zero =>
    have hd : d = 0 := by omega
    subst hd; simp [nonDyadicPartListsFuel]
  | succ fuel ih =>
    match d, m with
    | 0, _ | _ + 1, 0 => simp [nonDyadicPartListsFuel]
    | d + 1, m + 1 =>
      simp only [nonDyadicPartListsFuel]
      split_ifs with hcond
      · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
        rw [List.nodup_append]
        refine ⟨(ih (d - m) (m + 1) (by omega)).map (fun _ _ h => (List.cons.inj h).2),
          ih (d + 1) m (by omega), fun L1 hL1 L2 hL2 heq => ?_⟩
        subst heq; rcases List.mem_map.mp hL1 with ⟨t, _, rfl⟩
        have hmem := (mem_nonDyadicPartListsFuel_iff fuel (d + 1) m (by omega) ((m + 1) :: t)).mp hL2
        have := (hmem.2.2 (m + 1) List.mem_cons_self).2.1; omega
      · exact ih (d + 1) m (by omega)

/-- `nonDyadicPartLists d m` contains no duplicate partitions. -/
theorem nodup_nonDyadicPartLists (d m : ℕ) : (nonDyadicPartLists d m).Nodup :=
  nodup_nonDyadicPartListsFuel (d + m) d m le_rfl

/-- Dimension `dim_{𝔽₂} 𝔑_d` from Thom's theorem `𝔑_* = 𝔽₂[x_k : k ≠ 2^r - 1]`. -/
def thomCobordismDim (d : ℕ) : ℕ := (nonDyadicPartLists d d).length

/-- Exact Thom non-dyadic partition dimensions for `d = 0..10`: `(1, 0, 1, 0, 2, 1, 3, 1, 5, 3, 8)`. -/
theorem thomCobordismDim_0_to_10 :
    thomCobordismDim 0 = 1 ∧ thomCobordismDim 1 = 0 ∧ thomCobordismDim 2 = 1 ∧
    thomCobordismDim 3 = 0 ∧ thomCobordismDim 4 = 2 ∧ thomCobordismDim 5 = 1 ∧
    thomCobordismDim 6 = 3 ∧ thomCobordismDim 7 = 1 ∧ thomCobordismDim 8 = 5 ∧
    thomCobordismDim 9 = 3 ∧ thomCobordismDim 10 = 8 := by decide

/-- Exact match between first-principles Wu–Adem SW-subspace dimensions and `thomCobordismDim`
across `d = 1, 2, 3, 4, 5`. -/
theorem swSubspace_finrank_eq_thomCobordismDim :
    Module.finrank (ZMod 2) swSubspace1 = thomCobordismDim 1 ∧
    Module.finrank (ZMod 2) swSubspace2 = thomCobordismDim 2 ∧
    Module.finrank (ZMod 2) swSubspace3 = thomCobordismDim 3 ∧
    Module.finrank (ZMod 2) swSubspace4 = thomCobordismDim 4 ∧
    Module.finrank (ZMod 2) swSubspace5 = thomCobordismDim 5 := by
  rw [swSubspace1_finrank, swSubspace2_span_and_finrank.2, swSubspace3_finrank,
    swSubspace4_basis_and_finrank.2.2, swSubspace5_span_and_finrank.2]
  exact ⟨thomCobordismDim_0_to_10.2.1.symm, thomCobordismDim_0_to_10.2.2.1.symm,
    thomCobordismDim_0_to_10.2.2.2.1.symm, thomCobordismDim_0_to_10.2.2.2.2.1.symm,
    thomCobordismDim_0_to_10.2.2.2.2.2.1.symm⟩

/-! ### Part 4: Master Summary Theorem (`wu_adem_dold_cobordism_master`) -/

/-- **Master Theorem (`wu_adem_dold_cobordism_master`):**
Packages universal Wu–Adem cobordism relations (`d = 1..5`), Spin 5-manifold vanishing, concrete
`P(1, 2)` (`w₁ = 0`, `w₂ ≠ 0`, `w₂ w₃ = 1`, `w = (1+c)(1+c+d)³`), 4D basis `{ℝℙ⁴, ℂℙ²}` and
`[ℂℙ²] = [ℝℙ² × ℝℙ²]`, exact `finrank` agreement with `thomCobordismDim` (`d = 1..5`), and
`thomCobordismDim` for `d = 0..10`. -/
theorem wu_adem_dold_cobordism_master :
    (∀ M : PoincareSteenrodManifold 1, M.evalTop (M.w 1) = 0) ∧
    (∀ M : PoincareSteenrodManifold 2, M.evalTop (M.w 1 ^ 2) = M.evalTop (M.w 2)) ∧
    (∀ M : PoincareSteenrodManifold 3,
      M.evalTop (M.w 3) = 0 ∧ M.evalTop (M.w 1 * M.w 2) = 0 ∧ M.evalTop (M.w 1 ^ 3) = 0) ∧
    (∀ M : PoincareSteenrodManifold 4,
      M.evalTop (M.w 1 * M.w 3) = 0 ∧ M.evalTop (M.w 1 ^ 2 * M.w 2) = 0 ∧
      M.evalTop (M.w 4 + M.w 2 ^ 2 + M.w 1 ^ 4) = 0) ∧
    (∀ M : PoincareSteenrodManifold 5,
      M.evalTop (M.w 5) = 0 ∧ M.evalTop (M.w 1 * M.w 4) = 0 ∧
      M.evalTop (M.w 1 ^ 2 * M.w 3) = 0 ∧ M.evalTop (M.w 1 * M.w 2 ^ 2) = 0 ∧
      M.evalTop (M.w 1 ^ 3 * M.w 2) = 0 ∧ M.evalTop (M.w 1 ^ 5) = 0) ∧
    (∀ M : PoincareSteenrodManifold 5, M.w 1 = 0 → M.w 2 = 0 →
      M.evalTop (M.w 2 * M.w 3) = 0) ∧
    (doldManifold12.w 1 = 0 ∧ doldManifold12.w 2 ≠ 0 ∧
      doldManifold12.evalTop (doldManifold12.w 2 * doldManifold12.w 3) = 1 ∧
      swVector5 doldManifold12 = ![0, 0, 1, 0, 0, 0, 0]) ∧
    (swVector4 (rpManifold 4) = ![1, 0, 0, 0, 1] ∧
      swVector4 (cpManifold 2) = ![1, 0, 1, 0, 0] ∧
      swVector4 (rpProdManifold 2 2) = swVector4 (cpManifold 2) ∧
      LinearIndependent (ZMod 2) ![swVector4 (rpManifold 4), swVector4 (cpManifold 2)]) ∧
    (Module.finrank (ZMod 2) swSubspace1 = thomCobordismDim 1 ∧
      Module.finrank (ZMod 2) swSubspace2 = thomCobordismDim 2 ∧
      Module.finrank (ZMod 2) swSubspace3 = thomCobordismDim 3 ∧
      Module.finrank (ZMod 2) swSubspace4 = thomCobordismDim 4 ∧
      Module.finrank (ZMod 2) swSubspace5 = thomCobordismDim 5) ∧
    (thomCobordismDim 0 = 1 ∧ thomCobordismDim 1 = 0 ∧ thomCobordismDim 2 = 1 ∧
      thomCobordismDim 3 = 0 ∧ thomCobordismDim 4 = 2 ∧ thomCobordismDim 5 = 1 ∧
      thomCobordismDim 6 = 3 ∧ thomCobordismDim 7 = 1 ∧ thomCobordismDim 8 = 5 ∧
      thomCobordismDim 9 = 3 ∧ thomCobordismDim 10 = 8) :=
  ⟨fun M => M.sw_relations_dim1.2, fun M => M.sw_relations_dim2.2,
   fun M => M.sw_relations_dim3, fun M => M.sw_relations_dim4, fun M => M.sw_relations_dim5,
   fun M h1 h2 => (M.sw_spin_dim5_vanish h1 h2).2.2.2.1,
   ⟨doldManifold12_sw_classes.2.1, doldManifold12_sw_classes.2.2.2.1,
    doldManifold12_sw_classes.2.2.2.2.2.2.2.2.1, doldManifold12_sw_classes.2.2.2.2.2.2.2.2.2⟩,
   ⟨rpManifold_sw4, cpManifold2_sw4, rpProdManifold22_sw4.2, swSubspace4_basis_and_finrank.1⟩,
   swSubspace_finrank_eq_thomCobordismDim, thomCobordismDim_0_to_10⟩

end EverythingIsALie.Topology.WuAdemCobordism
