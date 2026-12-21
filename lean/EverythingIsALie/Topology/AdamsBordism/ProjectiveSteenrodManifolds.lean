/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Topology.AdamsBordism.TruncPolySteenrod
import EverythingIsALie.Topology.AdamsBordism.CyclicClassifyingHomologyAndWu

/-!
# Concrete Projective-Space Poincaré–Steenrod Manifolds: `ℝℙ^n` and `ℂℙ^n` (all `n`)

1. **Real Projective Spaces `ℝℙ^n` (`rpManifold n : PoincareSteenrodManifold n`):**
   Mod-2 cohomology ring `H^*(ℝℙ^n; 𝔽₂) ≅ 𝔽₂[a]/(a^{n+1})` (`deg a = 1`), binomial Steenrod
   squares `rpSqOp`, Wu classes `v_k = C(n-k, k) a^k`, exact bridge
   `(rpManifold n).w m = mono m (rpSW n m)` to `BordismHomology.rpSW`, and concrete evaluations:
   - `swVector2 (rpManifold 2) = ![1, 1]`
   - `swVector3 (rpManifold 3) = 0`
   - `swVector4 (rpManifold 4) = ![1, 0, 0, 0, 1]`
   - `swVector5 (rpManifold 5) = 0`.
2. **Complex Projective Spaces `ℂℙ^n` (`cpManifold n : PoincareSteenrodManifold (2 * n)`):**
   Mod-2 cohomology ring `H^*(ℂℙ^n; 𝔽₂) ≅ 𝔽₂[h]/(h^{n+1})` (`deg h = 2`), even Steenrod squares
   `Sq^{2r}(h^j) = C(j, r) h^{j+r}`, Wu classes `v_{2k} = C(n-k, k) h^k`, and concrete evaluation
   `swVector4 (cpManifold 2) = ![1, 0, 1, 0, 0]`.
-/

namespace EverythingIsALie.Topology.WuAdemCobordism

open Polynomial EverythingIsALie.Topology.BordismHomology
open scoped BigOperators

/-! ### Part 1: Real Projective Spaces `ℝℙ^n` (`n : ℕ`) -/

/-- Mod-2 cohomology algebra `H^*(ℝℙ^n; 𝔽₂) ≅ 𝔽₂[a]/(a^{n+1})` (`deg a = 1`) for every `n : ℕ`. -/
def rpManifold (n : ℕ) : PoincareSteenrodManifold n where
  A := TruncPoly (ZMod 2) n
  commRing := inferInstance
  algebra := inferInstance
  homog k :=
    { carrier := {f | ∀ i : Fin (n + 1), i.1 ≠ k → f.coeff i = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun {a b} ha hb i hi => by simp [ha i hi, hb i hi]
      smul_mem' := fun c {x} hx i hi => by simp [hx i hi] }
  one_mem_homog := fun i hi => by simp [hi]
  mul_mem_homog := fun {i j x y} hx hy k hk => by
    rw [TruncPoly.mul_coeff]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hsum : p.1 + p.2 = k.1 := Finset.mem_antidiagonal.mp hp
    rw [TruncPoly.coeffNat_of_lt _ (by omega), TruncPoly.coeffNat_of_lt _ (by omega)]
    by_cases h1 : p.1 = i
    · rw [hy ⟨p.2, by omega⟩ (by dsimp only; omega), mul_zero]
    · rw [hx ⟨p.1, by omega⟩ h1, zero_mul]
  homog_eq_zero_of_gt := fun {k x} hk hx => by ext i; exact hx i (by omega)
  evalTop := ⟨⟨fun f => f.coeff ⟨n, Nat.lt_succ_self n⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  evalTop_eq_zero_of_ne := fun {_ _} hk hx => hx ⟨n, Nat.lt_succ_self n⟩ (Ne.symm hk)
  poincare_nondeg := fun {k x} hx hpair => by
    ext i
    by_cases hik : i.1 = k
    · have hy : TruncPoly.mono (n := n) (n - k) (1 : ZMod 2) ∈
          {f : TruncPoly (ZMod 2) n | ∀ j : Fin (n + 1), j.1 ≠ n - k → f.coeff j = 0} :=
        fun j hj => by simp [TruncPoly.mono_coeff, hj]
      have h := hpair (TruncPoly.mono (n - k) 1) hy
      change (x * TruncPoly.mono (n - k) 1).coeff ⟨n, Nat.lt_succ_self n⟩ = 0 at h
      rw [TruncPoly.mul_coeff, Finset.sum_eq_single (k, n - k)] at h
      · have hkn : k < n + 1 := by omega
        have hnk : n - k < n + 1 := by omega
        simp only [TruncPoly.coeffNat_of_lt _ hkn, TruncPoly.coeffNat_of_lt _ hnk,
          TruncPoly.mono_coeff, ↓reduceIte, mul_one] at h
        rw [TruncPoly.zero_coeff, show i = ⟨k, hkn⟩ from Fin.ext hik, h]
      · intro p hp hne
        have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
        rw [TruncPoly.coeffNat_of_lt _ (by omega), TruncPoly.coeffNat_of_lt _ (by omega),
          TruncPoly.mono_coeff]
        by_cases h2 : p.2 = n - k
        · exact absurd (Prod.ext (by omega) h2) hne
        · simp [h2]
      · intro hmem; exact absurd (Finset.mem_antidiagonal.mpr (by dsimp only; omega)) hmem
    · exact hx i hik
  Sq := rpSqOp (ZMod 2) n
  sq_mem_homog := fun {i k x} hx j hj => by
    change (if h : i ≤ j.1 then ((j.1 - i).choose i : ZMod 2) • x.coeff ⟨j.1 - i, by omega⟩
      else 0) = 0
    split_ifs with h
    · rw [hx ⟨j.1 - i, by omega⟩ (by dsimp only; omega), smul_zero]
    · rfl
  sq_zero := rpSqOp_zero (ZMod 2) n
  sq_self := fun {k x} hx => by
    ext j
    change (if h : k ≤ j.1 then ((j.1 - k).choose k : ZMod 2) • x.coeff ⟨j.1 - k, by omega⟩
      else 0) = (x ^ 2).coeff j
    rw [sq, TruncPoly.mul_coeff]
    by_cases hj : j.1 = k + k
    · rw [dif_pos (by omega)]
      have hc : (((j.1 - k).choose k : ℕ) : ZMod 2) = 1 := by
        rw [show j.1 - k = k by omega, Nat.choose_self, Nat.cast_one]
      have hk : k < n + 1 := by omega
      rw [hc, one_smul, show (⟨j.1 - k, by omega⟩ : Fin (n + 1)) = ⟨k, hk⟩ from Fin.ext (by dsimp only; omega),
        Finset.sum_eq_single (k, k)]
      · rw [TruncPoly.coeffNat_of_lt _ hk]
        have hz : ∀ a : ZMod 2, a = a * a := by decide
        exact hz _
      · intro p hp hne
        have hsum : p.1 + p.2 = j.1 := Finset.mem_antidiagonal.mp hp
        rw [TruncPoly.coeffNat_of_lt _ (by omega), TruncPoly.coeffNat_of_lt _ (by omega)]
        by_cases h1 : p.1 = k
        · rw [hx ⟨p.2, by omega⟩ (fun h2 => hne (Prod.ext h1 h2)), mul_zero]
        · rw [hx ⟨p.1, by omega⟩ h1, zero_mul]
      · intro hmem; exact absurd (Finset.mem_antidiagonal.mpr hj.symm) hmem
    · have hL : (if h : k ≤ j.1 then ((j.1 - k).choose k : ZMod 2) • x.coeff ⟨j.1 - k, by omega⟩
          else 0) = 0 := by
        split_ifs with h
        · rw [hx ⟨j.1 - k, by omega⟩ (by dsimp only; omega), smul_zero]
        · rfl
      rw [hL]; symm
      refine Finset.sum_eq_zero fun p hp => ?_
      have hsum : p.1 + p.2 = j.1 := Finset.mem_antidiagonal.mp hp
      rw [TruncPoly.coeffNat_of_lt _ (by omega), TruncPoly.coeffNat_of_lt _ (by omega)]
      by_cases h1 : p.1 = k
      · rw [hx ⟨p.2, by omega⟩ (by dsimp only; omega), mul_zero]
      · rw [hx ⟨p.1, by omega⟩ h1, zero_mul]
  sq_gt := fun {i k x} hki hx => by
    ext j
    change (if h : i ≤ j.1 then ((j.1 - i).choose i : ZMod 2) • x.coeff ⟨j.1 - i, by omega⟩
      else 0) = 0
    split_ifs with h
    · by_cases heq : j.1 - i = k
      · have hc : (((j.1 - i).choose i : ℕ) : ZMod 2) = 0 := by
          rw [heq, Nat.choose_eq_zero_of_lt hki, Nat.cast_zero]
        rw [hc, zero_smul]
      · rw [hx ⟨j.1 - i, by omega⟩ heq, smul_zero]
    · rfl
  cartan := rpSqOp_cartan (ZMod 2) n
  adem_1_1 := rpSqOp_adem_1_1 (ZMod 2) n
  adem_1_2 := rpSqOp_adem_1_2 (ZMod 2) n
  adem_2_2 := rpSqOp_adem_2_2 (ZMod 2) n
  v := fun k => TruncPoly.mono k (rpWu n k)
  v_zero := by ext i; simp [TruncPoly.mono_coeff, rpWu]
  v_mem_homog := fun k i hi => by simp [TruncPoly.mono_coeff, hi]
  wu_duality := fun {k x} hkn hx => by
    change (if h : k ≤ n then ((n - k).choose k : ZMod 2) • x.coeff ⟨n - k, by omega⟩ else 0) =
      (TruncPoly.mono k (rpWu n k) * x).coeff ⟨n, Nat.lt_succ_self n⟩
    rw [dif_pos hkn, TruncPoly.mul_coeff, Finset.sum_eq_single (k, n - k)]
    · rw [TruncPoly.coeffNat_of_lt _ (by omega), TruncPoly.coeffNat_of_lt _ (by omega),
        TruncPoly.mono_coeff, if_pos rfl, rpWu, smul_eq_mul]
    · intro p hp hne
      have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
      rw [TruncPoly.coeffNat_of_lt _ (by omega), TruncPoly.coeffNat_of_lt _ (by omega),
        TruncPoly.mono_coeff]
      by_cases h1 : p.1 = k
      · exact absurd (Prod.ext h1 (by omega)) hne
      · simp [h1]
    · intro hmem; exact absurd (Finset.mem_antidiagonal.mpr (by dsimp only; omega)) hmem

/-- Exact bridge to `CyclicClassifyingHomologyAndWu.lean`: `(rpManifold n).w m = mono m (rpSW n m)`. -/
theorem rpManifold_w_eq_rpSW (n m : ℕ) :
    (rpManifold n).w m = TruncPoly.mono m (rpSW n m) := by
  by_cases hmn : m ≤ n
  · refine TruncPoly.ext (funext fun k => ?_)
    by_cases hkm : k.1 = m
    · rw [TruncPoly.mono_coeff, if_pos hkm, ← rp_wu_formula_coeff n m, rpTotalSqWu,
        Polynomial.finsetSum_coeff]
      have hL : ((rpManifold n).w m).coeff k =
          ∑ i ∈ Finset.range (m + 1), (((m - i).choose i : ℕ) : ZMod 2) * rpWu n (m - i) := by
        rw [PoincareSteenrodManifold.w]
        change (∑ i ∈ Finset.range (m + 1),
          rpSqOp (ZMod 2) n i (TruncPoly.mono (m - i) (rpWu n (m - i)))).coeff k = _
        rw [TruncPoly.sum_coeff]
        refine Finset.sum_congr rfl fun i hi => ?_
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        change (if h : i ≤ k.1 then ((k.1 - i).choose i : ZMod 2) •
          (TruncPoly.mono (n := n) (m - i) (rpWu n (m - i))).coeff ⟨k.1 - i, by omega⟩ else 0) = _
        rw [dif_pos (by omega), TruncPoly.mono_coeff, if_pos (by dsimp only; omega), hkm, smul_eq_mul]
      rw [hL]
      have hR : ∑ j ∈ Finset.range (n + 1), (C (rpWu n j) * (X * (1 + X)) ^ j).coeff m =
          ∑ j ∈ Finset.range (m + 1), rpWu n j * ((j.choose (m - j) : ℕ) : ZMod 2) := by
        rw [← Finset.sum_filter_of_ne (p := fun j => j < m + 1)]
        · have hsub : (Finset.range (n + 1)).filter (fun j => j < m + 1) = Finset.range (m + 1) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hsub]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [Polynomial.coeff_C_mul, mul_pow, Polynomial.coeff_X_pow_mul', if_pos hjm]
          have hchoose : ((1 + X : Polynomial (ZMod 2)) ^ j).coeff (m - j) =
              ((j.choose (m - j) : ℕ) : ZMod 2) := by
            rw [add_comm, add_pow, Polynomial.finsetSum_coeff]
            have ht : ∀ b : ℕ, (X ^ b * 1 ^ (j - b) * (j.choose b : Polynomial (ZMod 2))).coeff (m - j) =
                if m - j = b then (j.choose b : ZMod 2) else 0 := fun b => by
              rw [one_pow, mul_one, mul_comm, ← C_eq_natCast, coeff_C_mul_X_pow]
            simp_rw [ht]; rw [Finset.sum_ite_eq]
            split_ifs with hlt
            · rfl
            · rw [Nat.choose_eq_zero_of_lt (by simp only [Finset.mem_range, not_lt] at hlt; omega),
                Nat.cast_zero]
          rw [hchoose]
        · intro j _ hne
          rw [Polynomial.coeff_C_mul, mul_pow, Polynomial.coeff_X_pow_mul'] at hne
          by_contra hnot
          exact hne (by rw [if_neg (by omega), mul_zero])
      rw [hR]
      refine Finset.sum_nbij' (fun i => m - i) (fun j => m - j)
        (fun i hi => Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega))
        (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
        (fun i hi => by have := Finset.mem_range.mp hi; omega)
        (fun j hj => by have := Finset.mem_range.mp hj; omega)
        (fun i hi => by
          have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [show m - (m - i) = i by omega, mul_comm])
    · rw [TruncPoly.mono_coeff, if_neg hkm]
      exact (rpManifold n).w_mem_homog m k hkm
  · have hlt : n < m := by omega
    rw [(rpManifold n).homog_eq_zero_of_gt hlt ((rpManifold n).w_mem_homog m)]
    refine TruncPoly.ext (funext fun k => ?_)
    change (0 : TruncPoly (ZMod 2) n).coeff k = (TruncPoly.mono m (rpSW n m)).coeff k
    simp [TruncPoly.mono_coeff, show k.1 ≠ m by omega]

theorem rpManifold_sw2 : swVector2 (rpManifold 2) = ![1, 1] := by
  have h1 : (rpManifold 2).w 1 = TruncPoly.mono 1 1 := by
    rw [rpManifold_w_eq_rpSW, rpSW_one 2 (by decide)]; rfl
  have h2 : (rpManifold 2).w 2 = TruncPoly.mono 2 1 := by
    rw [rpManifold_w_eq_rpSW, rpSW_two 2 (by decide)]; rfl
  ext i; fin_cases i
  · change ((rpManifold 2).w 2).coeff ⟨2, by decide⟩ = 1
    rw [h2, TruncPoly.mono_coeff]; rfl
  · change (rpManifold 2).evalTop ((rpManifold 2).w 1 ^ 2) = 1
    rw [sq, h1]
    change (TruncPoly.mono (n := 2) 1 (1 : ZMod 2) * TruncPoly.mono 1 1).coeff ⟨2, by decide⟩ = 1
    rw [TruncPoly.mono_mul_mono, TruncPoly.mono_coeff]; rfl

theorem rpManifold_sw3 : swVector3 (rpManifold 3) = 0 := swVector3_eq_zero (rpManifold 3)

theorem rpManifold_sw4 : swVector4 (rpManifold 4) = ![1, 0, 0, 0, 1] := by
  have h1 : (rpManifold 4).w 1 = TruncPoly.mono 1 1 := by
    rw [rpManifold_w_eq_rpSW, rpSW_one 4 (by decide)]; rfl
  have h2 : (rpManifold 4).w 2 = 0 := by
    rw [rpManifold_w_eq_rpSW, rpSW_two 4 (by decide)]
    refine TruncPoly.ext (funext fun k => ?_)
    change (if k.1 = 2 then (((4 + 1) * 4 / 2 : ℕ) : ZMod 2) else 0) = (0 : ZMod 2)
    have h10 : (10 : ZMod 2) = 0 := by decide
    simp [h10]
  have h4 : (rpManifold 4).w 4 = TruncPoly.mono 4 1 := by
    rw [rpManifold_w_eq_rpSW, rpSW_top 4]; rfl
  have hrel := (rpManifold 4).sw_relations_dim4
  ext i; fin_cases i
  · change ((rpManifold 4).w 4).coeff ⟨4, by decide⟩ = 1; rw [h4, TruncPoly.mono_coeff]; rfl
  · exact hrel.1
  · change ((rpManifold 4).w 2 ^ 2).coeff ⟨4, by decide⟩ = 0; rw [h2]; rfl
  · exact hrel.2.1
  · change (rpManifold 4).evalTop ((rpManifold 4).w 1 ^ 4) = 1
    rw [show (rpManifold 4).w 1 ^ 4 = ((rpManifold 4).w 1 * (rpManifold 4).w 1) *
      ((rpManifold 4).w 1 * (rpManifold 4).w 1) by ring, h1]
    change ((TruncPoly.mono (n := 4) 1 (1 : ZMod 2) * TruncPoly.mono 1 1) *
      (TruncPoly.mono 1 1 * TruncPoly.mono 1 1)).coeff ⟨4, by decide⟩ = 1
    rw [TruncPoly.mono_mul_mono, TruncPoly.mono_mul_mono, TruncPoly.mono_coeff]; rfl

theorem rpManifold_sw5 : swVector5 (rpManifold 5) = 0 := by
  have h3 : (rpManifold 5).w 3 = 0 := by
    rw [rpManifold_w_eq_rpSW, rpSW_odd_dim_odd_deg 2 1]
    refine TruncPoly.ext (funext fun k => ?_)
    change (TruncPoly.mono (n := 5) 3 (0 : ZMod 2)).coeff k = (0 : ZMod 2)
    simp [TruncPoly.mono_coeff]
  have hrel := (rpManifold 5).sw_relations_dim5
  ext i; fin_cases i <;>
    simp [swVector5, hrel.1, hrel.2.1, hrel.2.2.2.1, hrel.2.2.2.2.1, hrel.2.2.2.2.2, h3]

/-! ### Part 2: Complex Projective Spaces `ℂℙ^n` (`n : ℕ`) -/

/-- Mod-2 cohomology algebra `H^*(ℂℙ^n; 𝔽₂) ≅ 𝔽₂[h]/(h^{n+1})` (`deg h = 2`) for every `n : ℕ`. -/
def cpManifold (n : ℕ) : PoincareSteenrodManifold (2 * n) where
  A := TruncPoly (ZMod 2) n
  commRing := inferInstance
  algebra := inferInstance
  homog k :=
    { carrier := {f | ∀ i : Fin (n + 1), 2 * i.1 ≠ k → f.coeff i = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun {a b} ha hb i hi => by simp [ha i hi, hb i hi]
      smul_mem' := fun c {x} hx i hi => by simp [hx i hi] }
  one_mem_homog := fun i hi => by simp [show i.1 ≠ 0 by omega]
  mul_mem_homog := fun {i j x y} hx hy k hk => by
    rw [TruncPoly.mul_coeff]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hsum : p.1 + p.2 = k.1 := Finset.mem_antidiagonal.mp hp
    rw [TruncPoly.coeffNat_of_lt _ (by omega), TruncPoly.coeffNat_of_lt _ (by omega)]
    by_cases h1 : 2 * p.1 = i
    · rw [hy ⟨p.2, by omega⟩ (by dsimp only; omega), mul_zero]
    · rw [hx ⟨p.1, by omega⟩ h1, zero_mul]
  homog_eq_zero_of_gt := fun {k x} hk hx => by ext i; exact hx i (by omega)
  evalTop := ⟨⟨fun f => f.coeff ⟨n, Nat.lt_succ_self n⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  evalTop_eq_zero_of_ne := fun {_ _} hk hx => hx ⟨n, Nat.lt_succ_self n⟩ (Ne.symm hk)
  poincare_nondeg := fun {k x} hx hpair => by
    ext i
    by_cases hik : 2 * i.1 = k
    · have hy : TruncPoly.mono (n := n) (n - i.1) (1 : ZMod 2) ∈
          {f : TruncPoly (ZMod 2) n | ∀ j : Fin (n + 1), 2 * j.1 ≠ 2 * n - k → f.coeff j = 0} :=
        fun j hj => by simp [TruncPoly.mono_coeff, show j.1 ≠ n - i.1 by omega]
      have h := hpair (TruncPoly.mono (n - i.1) 1) hy
      change (x * TruncPoly.mono (n - i.1) 1).coeff ⟨n, Nat.lt_succ_self n⟩ = 0 at h
      rw [TruncPoly.mul_coeff, Finset.sum_eq_single (i.1, n - i.1)] at h
      · simp only [TruncPoly.coeffNat_of_lt _ i.2,
          TruncPoly.coeffNat_of_lt _ (show n - i.1 < n + 1 by omega),
          TruncPoly.mono_coeff, ↓reduceIte, mul_one] at h
        exact h
      · intro p hp hne
        have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
        rw [TruncPoly.coeffNat_of_lt _ (by omega), TruncPoly.coeffNat_of_lt _ (by omega),
          TruncPoly.mono_coeff]
        by_cases h2 : p.2 = n - i.1
        · exact absurd (Prod.ext (by omega) h2) hne
        · simp [h2]
      · intro hmem; exact absurd (Finset.mem_antidiagonal.mpr (by dsimp only; omega)) hmem
    · exact hx i hik
  Sq := fun r => if r % 2 = 0 then rpSqOp (ZMod 2) n (r / 2) else 0
  sq_mem_homog := fun {i k x} hx j hj => by
    by_cases hi : i % 2 = 0
    · simp only [if_pos hi]
      change (if h : i / 2 ≤ j.1 then
        ((j.1 - i / 2).choose (i / 2) : ZMod 2) • x.coeff ⟨j.1 - i / 2, by omega⟩ else 0) = 0
      split_ifs with h
      · rw [hx ⟨j.1 - i / 2, by omega⟩ (by dsimp only; omega), smul_zero]
      · rfl
    · simp [if_neg hi]
  sq_zero := fun x => by simp [rpSqOp_zero]
  sq_self := fun {k x} hx => by
    by_cases hk : k % 2 = 0
    · simp only [if_pos hk]
      have hxh : x ∈ (rpManifold n).homog (k / 2) := fun i hi => hx i (by omega)
      exact (rpManifold n).sq_self hxh
    · simp only [if_neg hk, LinearMap.zero_apply]
      have hx0 : x = 0 := by ext i; exact hx i (by omega)
      simp [hx0]
  sq_gt := fun {i k x} hki hx => by
    by_cases hi : i % 2 = 0
    · simp only [if_pos hi]
      by_cases hk : k % 2 = 0
      · have hxh : x ∈ (rpManifold n).homog (k / 2) := fun j hj => hx j (by omega)
        exact (rpManifold n).sq_gt (show k / 2 < i / 2 by omega) hxh
      · have hx0 : x = 0 := by ext j; exact hx j (by omega)
        simp [hx0]
    · simp [if_neg hi]
  cartan := fun m x y => by
    by_cases hm : m % 2 = 0
    · simp only [if_pos hm, rpSqOp_cartan]
      symm
      rw [← Finset.sum_filter_of_ne (p := fun j => j % 2 = 0)]
      · refine Finset.sum_nbij' (fun j => j / 2) (fun i => 2 * i)
          (fun j hj => by simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega)
          (fun i hi => by simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; omega)
          (fun j hj => by simp only [Finset.mem_filter] at hj; omega)
          (fun i _ => by omega)
          (fun j hj => by
            simp only [Finset.mem_filter, Finset.mem_range] at hj
            simp [hj.2, show (m - j) % 2 = 0 by omega, show (m - j) / 2 = m / 2 - j / 2 by omega])
      · intro j _ hne; by_contra hodd; exact hne (by simp [hodd])
    · simp only [if_neg hm, LinearMap.zero_apply]; symm
      refine Finset.sum_eq_zero fun i hi => ?_
      have hle : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases hi2 : i % 2 = 0
      · simp [hi2, show (m - i) % 2 ≠ 0 by omega]
      · simp [hi2]
  adem_1_1 := fun _ => by simp
  adem_1_2 := fun _ => by simp
  adem_2_2 := fun x => by simp [rpSqOp_adem_1_1]
  v := fun k => if k % 2 = 0 then TruncPoly.mono (k / 2) (rpWu n (k / 2)) else 0
  v_zero := by ext i; simp [TruncPoly.mono_coeff, rpWu]
  v_mem_homog := fun k i hi => by
    by_cases hk : k % 2 = 0
    · simp [hk, TruncPoly.mono_coeff, show i.1 ≠ k / 2 by omega]
    · simp [hk]
  wu_duality := fun {k x} hkn hx => by
    by_cases hk : k % 2 = 0
    · simp only [if_pos hk]
      have hxh : x ∈ (rpManifold n).homog (n - k / 2) := fun i hi => hx i (by omega)
      exact (rpManifold n).wu_duality (show k / 2 ≤ n by omega) hxh
    · simp only [if_neg hk, LinearMap.zero_apply, zero_mul]

theorem cpManifold2_sw4 : swVector4 (cpManifold 2) = ![1, 0, 1, 0, 0] := by
  have hv1 : (cpManifold 2).v 1 = 0 := rfl
  have hv2 : (cpManifold 2).v 2 = TruncPoly.mono 1 1 := by
    refine TruncPoly.ext (funext fun i => ?_)
    simp [cpManifold, TruncPoly.mono_coeff, rpWu]
  have hw1 : (cpManifold 2).w 1 = 0 := by rw [(cpManifold 2).w_one, hv1]
  have hw2 : (cpManifold 2).w 2 = TruncPoly.mono 1 1 := by
    rw [(cpManifold 2).w_two, hv1, zero_pow (by decide : 2 ≠ 0), add_zero, hv2]
  have hrel := (cpManifold 2).sw_relations_dim4
  have hw2sq : (cpManifold 2).evalTop ((cpManifold 2).w 2 ^ 2) = 1 := by
    rw [sq, hw2]
    change (TruncPoly.mono (n := 2) 1 (1 : ZMod 2) * TruncPoly.mono 1 1).coeff ⟨2, by decide⟩ = 1
    rw [TruncPoly.mono_mul_mono, TruncPoly.mono_coeff]; rfl
  have hw14 : (cpManifold 2).evalTop ((cpManifold 2).w 1 ^ 4) = 0 := by simp [hw1]
  have hw4 : (cpManifold 2).evalTop ((cpManifold 2).w 4) = 1 := by
    have hsum := hrel.2.2
    rw [map_add, map_add, hw2sq, hw14, add_zero] at hsum
    have hz : ∀ a : ZMod 2, a + 1 = 0 → a = 1 := by decide
    exact hz _ hsum
  ext i; fin_cases i
  · exact hw4
  · exact hrel.1
  · exact hw2sq
  · exact hrel.2.1
  · exact hw14

end EverythingIsALie.Topology.WuAdemCobordism
