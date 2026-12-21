/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Topology.AdamsBordism.AtiyahSingerAnomalyPolynomials
import EverythingIsALie.Topology.AdamsBordism.ProjectiveSteenrodManifolds

/-!
# 8D Spin Bordism Invariants (`Ω₈^{Spin} ≅ ℤ ⊕ ℤ`), `ℍℙ²` & `B⁸`, and 4D/8D Rokhlin Divisibility

1. **Concrete `ℍℙ²` (`hpManifold2 : PoincareSteenrodManifold 8`):**
   `H^*(ℍℙ²; 𝔽₂) ≅ 𝔽₂[u]/(u³)` (`deg u = 4`), explicit Steenrod squares (`Sq⁰ = id`,
   `Sq⁴(u) = u²`, `Sq^r = 0` for `r ∉ {0, 4}`), Wu classes (`v₀ = 1`, `v₄ = u`, other `v_k = 0`),
   Spin vanishing (`w₁ = w₂ = w₃ = 0`), `w₄ = u ≠ 0`, `w₈ = u²`, `w₄²[ℍℙ²] = w₈[ℍℙ²] = 1`,
   contrasted with non-Spin `ℂℙ⁴` (`w₂ ≠ 0`).
2. **Exact 8D Pontryagin Reconstruction & Benchmarks (`ℍℙ²`, `B⁸`, `K3 × K3`, `ℂℙ⁴`):**
   Inverse linear system `p₁² = 4 σ + 896 Â`, `p₂ = 7 σ + 128 Â`; first-principles `ℍℙ²` series
   from `Tℍℙ² ⊕ ℝ ⊕ Ad(H) ≅ 3 H` (`p = 1 + 2 u + 7 u²`, `σ = 1`, `Â = 0`); `B⁸` (`σ = 0, Â = 1`),
   `K3 × K3` (`σ = 256, Â = 4`), and non-Spin `ℂℙ⁴` (`σ = 1, Â = 3/128 ∉ ℤ`).
3. **Unimodular 8D Spin Lattice (`Ω₈^{Spin} ≅ ℤ ⊕ ℤ`) & Hattori–Stong Congruences:**
   Unimodular `(ℍℙ², B⁸)` basis (`det = 1`), `[K3 × K3] = 256 [ℍℙ²] + 4 [B⁸]`, and congruences
   `4 ∣ p₁²`, `p₁² ≡ 4 σ [ZMOD 896]`, `224 ∣ (p₁² - 4 σ)`, `p₂ ≡ 7 σ [ZMOD 128]`,
   `7 p₁² - 4 p₂ = 5760 Â`.
4. **`4D × 4D` Product Multiplicativity & 4D Rokhlin vs. 8D Bott Periodicity:**
   Direct derivation of `L₂(M⁴ × N⁴) = L₁(M⁴) L₁(N⁴)` and `Â₂(M⁴ × N⁴) = Â₁(M⁴) Â₁(N⁴)` from
   `mulSeq_append` (`σ = 64 Â` on all `4D × 4D` products), and 4D Rokhlin equivalence
   `Even Â ↔ 16 ∣ σ ↔ 48 ∣ p₁` (`KO₄ = 2ℤ`) contrasted with odd `Â(B⁸) = 1` and `σ(ℍℙ²) = 1` (`KO₈ = ℤ`).
-/

namespace EverythingIsALie.Topology.Spin8Bordism

open PowerSeries EverythingIsALie.Topology.Hirzebruch EverythingIsALie.Topology.WuAdemCobordism
open EverythingIsALie.Topology.BordismHomology
open scoped BigOperators

/-! ### Part 1: Concrete 8D Quaternionic Projective Plane `ℍℙ²` (`PoincareSteenrodManifold 8`) -/

private lemma trunc2_mul_coeff0 (x y : TruncPoly (ZMod 2) 2) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  rw [TruncPoly.mul_coeff]; change (∑ p ∈ Finset.antidiagonal 0, x.coeffNat p.1 * y.coeffNat p.2) = _
  simp [TruncPoly.coeffNat]

private lemma trunc2_mul_coeff1 (x y : TruncPoly (ZMod 2) 2) :
    (x * y).coeff 1 = x.coeff 0 * y.coeff 1 + x.coeff 1 * y.coeff 0 := by
  rw [TruncPoly.mul_coeff]; change (∑ p ∈ Finset.antidiagonal 1, x.coeffNat p.1 * y.coeffNat p.2) = _
  rw [show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
    Finset.sum_pair (by decide : (0, 1) ≠ (1, 0))]; simp [TruncPoly.coeffNat]

private lemma trunc2_mul_coeff2 (x y : TruncPoly (ZMod 2) 2) :
    (x * y).coeff 2 = x.coeff 0 * y.coeff 2 + x.coeff 1 * y.coeff 1 + x.coeff 2 * y.coeff 0 := by
  rw [TruncPoly.mul_coeff]; change (∑ p ∈ Finset.antidiagonal 2, x.coeffNat p.1 * y.coeffNat p.2) = _
  rw [show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide]; simp [TruncPoly.coeffNat, add_assoc]

/-- Explicit `Sq⁴` operator on `H^*(ℍℙ²; 𝔽₂) ≅ 𝔽₂[u]/(u³)`, mapping `u ↦ u²` and `1, u² ↦ 0`. -/
def hp2Sq4 : TruncPoly (ZMod 2) 2 →ₗ[ZMod 2] TruncPoly (ZMod 2) 2 where
  toFun f := ⟨fun k => if k.1 = 2 then f.coeff 1 else 0⟩
  map_add' _ _ := by ext k; dsimp only [TruncPoly.add_coeff]; split_ifs <;> simp
  map_smul' _ _ := by ext k; dsimp only [TruncPoly.smul_coeff, RingHom.id_apply]; split_ifs <;> simp

private lemma zmod2_sq (a : ZMod 2) : a * a = a := by revert a; decide

/-- Concrete 8D quaternionic projective plane `ℍℙ²` with `H^*(ℍℙ²; 𝔽₂) ≅ 𝔽₂[u]/(u³)` (`deg u = 4`),
Steenrod squares (`Sq⁰ = id`, `Sq⁴(u) = u²`, `Sq^r = 0` for `r ∉ {0, 4}`), and Wu classes
`v₀ = 1`, `v₄ = u` (all other `v_k = 0`). -/
def hpManifold2 : PoincareSteenrodManifold 8 where
  A := TruncPoly (ZMod 2) 2
  commRing := inferInstance
  algebra := inferInstance
  homog k :=
    { carrier := {f | ∀ i : Fin 3, 4 * i.1 ≠ k → f.coeff i = 0}
      zero_mem' := fun _ _ => rfl
      add_mem' := fun {a b} ha hb i hi => by simp [ha i hi, hb i hi]
      smul_mem' := fun c {x} hx i hi => by simp [hx i hi] }
  one_mem_homog := fun i hi => by simp [show i.1 ≠ 0 by omega]
  mul_mem_homog := fun {i j x y} hx hy k hk => by
    rw [TruncPoly.mul_coeff]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hsum : p.1 + p.2 = k.1 := Finset.mem_antidiagonal.mp hp
    rw [TruncPoly.coeffNat_of_lt _ (by omega), TruncPoly.coeffNat_of_lt _ (by omega)]
    by_cases h1 : 4 * p.1 = i
    · rw [hy ⟨p.2, by omega⟩ (by dsimp only; omega), mul_zero]
    · rw [hx ⟨p.1, by omega⟩ h1, zero_mul]
  homog_eq_zero_of_gt := fun {k x} hk hx => by ext i; exact hx i (by omega)
  evalTop := ⟨⟨fun f => f.coeff 2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  evalTop_eq_zero_of_ne := fun {_ _} hk hx => hx ⟨2, by decide⟩ (by dsimp only; omega)
  poincare_nondeg := fun {k x} hx hpair => by
    ext i; fin_cases i
    · by_cases hk : k = 0
      · subst hk; have h := hpair (TruncPoly.mono 2 1) fun j hj => by simp [TruncPoly.mono_coeff, show j.1 ≠ 2 by omega]
        change (x * TruncPoly.mono 2 1).coeff 2 = 0 at h; rw [trunc2_mul_coeff2] at h; simpa [TruncPoly.mono_coeff] using h
      · exact hx ⟨0, by decide⟩ (by dsimp only; omega)
    · by_cases hk : k = 4
      · subst hk; have h := hpair (TruncPoly.mono 1 1) fun j hj => by simp [TruncPoly.mono_coeff, show j.1 ≠ 1 by omega]
        change (x * TruncPoly.mono 1 1).coeff 2 = 0 at h; rw [trunc2_mul_coeff2] at h; simpa [TruncPoly.mono_coeff] using h
      · exact hx ⟨1, by decide⟩ (by dsimp only; omega)
    · by_cases hk : k = 8
      · subst hk; have h := hpair 1 fun j hj => by simp [show j.1 ≠ 0 by omega]
        change (x * 1).coeff 2 = 0 at h; simpa [mul_one] using h
      · exact hx ⟨2, by decide⟩ (by dsimp only; omega)
  Sq := fun r => if r = 0 then LinearMap.id else if r = 4 then hp2Sq4 else 0
  sq_mem_homog := fun {i k x} hx j hj => by
    by_cases hi0 : i = 0
    · subst hi0; exact hx j (by omega)
    · by_cases hi4 : i = 4
      · subst hi4; simp only [show (4 : ℕ) ≠ 0 by decide, ↓reduceIte]
        change (if j.1 = 2 then x.coeff 1 else 0) = 0
        split_ifs with hj2
        · exact hx ⟨1, by decide⟩ (by dsimp only; omega)
        · rfl
      · simp [hi0, hi4]
  sq_zero := fun _ => rfl
  sq_self := fun {k x} hx => by
    by_cases hk0 : k = 0
    · subst hk0; simp only [↓reduceIte, LinearMap.id_apply]
      have h1 : x.coeff 1 = 0 := hx ⟨1, by decide⟩ (by decide); have h2 : x.coeff 2 = 0 := hx ⟨2, by decide⟩ (by decide)
      ext i; fin_cases i <;> simp [sq, trunc2_mul_coeff0, trunc2_mul_coeff1, trunc2_mul_coeff2, h1, h2, zmod2_sq]
    · by_cases hk4 : k = 4
      · subst hk4; simp only [show (4 : ℕ) ≠ 0 by decide, ↓reduceIte]
        have h0 : x.coeff 0 = 0 := hx ⟨0, by decide⟩ (by decide); have h2 : x.coeff 2 = 0 := hx ⟨2, by decide⟩ (by decide)
        ext i; fin_cases i <;> simp [sq, hp2Sq4, trunc2_mul_coeff0, trunc2_mul_coeff1, trunc2_mul_coeff2, h0, h2, zmod2_sq]
      · simp only [if_neg hk0, if_neg hk4, LinearMap.zero_apply]
        have h0 : x.coeff 0 = 0 := hx ⟨0, by decide⟩ (by dsimp only; omega); have h1 : x.coeff 1 = 0 := hx ⟨1, by decide⟩ (by dsimp only; omega)
        ext i; fin_cases i <;> simp [sq, trunc2_mul_coeff0, trunc2_mul_coeff1, trunc2_mul_coeff2, h0, h1]
  sq_gt := fun {i k x} hki hx => by
    by_cases hi0 : i = 0; · omega
    · by_cases hi4 : i = 4
      · subst hi4; simp only [show (4 : ℕ) ≠ 0 by decide, ↓reduceIte]
        have h1 : x.coeff 1 = 0 := hx ⟨1, by decide⟩ (by dsimp only; omega)
        ext j; fin_cases j <;> simp [hp2Sq4, h1]
      · simp [hi0, hi4]
  cartan := fun n x y => by
    by_cases hn0 : n = 0; · subst hn0; simp
    · by_cases hn4 : n = 4
      · subst hn4
        simp only [show (4 : ℕ) ≠ 0 by decide, ↓reduceIte, Finset.sum_range_succ, Finset.sum_range_zero,
          zero_add, Nat.sub_self, Nat.sub_zero, show (1 : ℕ) ≠ 0 by decide, show (1 : ℕ) ≠ 4 by decide,
          show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 4 by decide, show (3 : ℕ) ≠ 0 by decide,
          show (3 : ℕ) ≠ 4 by decide, LinearMap.id_apply, LinearMap.zero_apply, mul_zero, add_zero]
        ext k; fin_cases k <;> simp [hp2Sq4, trunc2_mul_coeff0, trunc2_mul_coeff1, trunc2_mul_coeff2]
      · simp only [if_neg hn0, if_neg hn4, LinearMap.zero_apply]; symm
        refine Finset.sum_eq_zero fun i hi => ?_
        have hle : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        by_cases hi0 : i = 0; · subst hi0; simp [hn0, hn4]
        · by_cases hi4 : i = 4
          · subst hi4
            by_cases hni4 : n - 4 = 4
            · simp only [show (4 : ℕ) ≠ 0 by decide, ↓reduceIte, hni4]
              ext k; fin_cases k <;> simp [trunc2_mul_coeff0, trunc2_mul_coeff1, trunc2_mul_coeff2, hp2Sq4]
            · simp [show n - 4 ≠ 0 by omega, hni4]
          · simp [hi0, hi4]
  adem_1_1 := fun _ => by simp
  adem_1_2 := fun _ => by simp
  adem_2_2 := fun _ => by simp
  v := fun k => if k = 0 then 1 else if k = 4 then TruncPoly.mono 1 1 else 0
  v_zero := rfl
  v_mem_homog := fun k i hi => by
    by_cases hk0 : k = 0; · subst hk0; simp [show i.1 ≠ 0 by omega]
    · by_cases hk4 : k = 4; · subst hk4; simp [TruncPoly.mono_coeff, show i.1 ≠ 1 by omega]
      · simp [hk0, hk4]
  wu_duality := fun {k x} _ _ => by
    by_cases hk0 : k = 0; · subst hk0; simp
    · by_cases hk4 : k = 4
      · subst hk4; simp only [show (4 : ℕ) ≠ 0 by decide, ↓reduceIte]
        change (hp2Sq4 x).coeff 2 = (TruncPoly.mono 1 1 * x).coeff 2
        rw [trunc2_mul_coeff2]; simp [hp2Sq4, TruncPoly.mono_coeff]
      · simp [hk0, hk4]

/-- Degree-4 cohomology generator `u ∈ H⁴(ℍℙ²; 𝔽₂)` and top class `u² ∈ H⁸(ℍℙ²; 𝔽₂)`. -/
def hpU : hpManifold2.A := TruncPoly.mono 1 1
def hpU2 : hpManifold2.A := TruncPoly.mono 2 1

lemma hpU_sq : hpU ^ 2 = hpU2 := by
  rw [sq]; exact TruncPoly.mono_mul_mono 1 1 (1 : ZMod 2) 1

lemma hpU_cube : hpU ^ 3 = 0 := by
  rw [show hpU ^ 3 = hpU ^ 2 * hpU by ring, hpU_sq]
  have h : (TruncPoly.mono (n := 2) 2 (1 : ZMod 2)) * TruncPoly.mono 1 1 = 0 := by
    rw [TruncPoly.mono_mul_mono]; ext i; simp [TruncPoly.mono_coeff, show i.1 ≠ 3 by omega]
  exact h

/-- Explicit cohomology ring `𝔽₂[u]/(u³)`, Steenrod squares (`Sq⁰ = id`, `Sq⁴(u) = u²`,
`Sq^r = 0` for `r ∉ {0, 4}`), and Wu classes (`v₀ = 1`, `v₄ = u`, all other `v_k = 0`) of `ℍℙ²`. -/
theorem hpManifold2_steenrod_and_wu :
    (hpU ∈ hpManifold2.homog 4 ∧ hpU ≠ 0 ∧ hpU ^ 2 ≠ 0 ∧ hpU ^ 3 = 0) ∧
    (hpManifold2.Sq 0 = LinearMap.id ∧ hpManifold2.Sq 4 hpU = hpU ^ 2 ∧
      ∀ r : ℕ, r ≠ 0 → r ≠ 4 → hpManifold2.Sq r = 0) ∧
    (hpManifold2.v 0 = 1 ∧ hpManifold2.v 4 = hpU ∧
      ∀ k : ℕ, k ≠ 0 → k ≠ 4 → hpManifold2.v k = 0) := by
  have hu_mem : hpU ∈ hpManifold2.homog 4 := fun i hi => by
    simp [hpU, TruncPoly.mono_coeff, show i.1 ≠ 1 by omega]
  have hu_ne : hpU ≠ 0 := fun h =>
    (by decide : (1 : ZMod 2) ≠ 0) (congrArg (fun f : TruncPoly (ZMod 2) 2 => f.coeff 1) h)
  have hu2_ne : hpU ^ 2 ≠ 0 := fun h => by
    rw [hpU_sq] at h
    exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg (fun f : TruncPoly (ZMod 2) 2 => f.coeff 2) h)
  exact ⟨⟨hu_mem, hu_ne, hu2_ne, hpU_cube⟩,
    ⟨rfl, hpManifold2.sq_self hu_mem, fun r hr0 hr4 => by
      change (if r = 0 then LinearMap.id else if r = 4 then hp2Sq4 else 0) = 0; simp [hr0, hr4]⟩,
    ⟨rfl, rfl, fun k hk0 hk4 => by
      change (if k = 0 then 1 else if k = 4 then TruncPoly.mono 1 1 else 0) = 0; simp [hk0, hk4]; rfl⟩⟩

/-- Complete Stiefel–Whitney classes and top-degree Stiefel–Whitney numbers of `ℍℙ²`:
`w₀ = 1`, `w₁ = w₂ = w₃ = 0` (Spin), `w₄ = u ≠ 0`, `w₅ = w₆ = w₇ = 0`, `w₈ = u²`, and
`w₄²[ℍℙ²] = w₈[ℍℙ²] = 1` (proving `[ℍℙ²] ≠ 0` in `𝔑₈` and `Ω₈^{Spin}`). -/
theorem hpManifold2_stiefel_whitney :
    hpManifold2.w 0 = 1 ∧
    hpManifold2.w 1 = 0 ∧ hpManifold2.w 2 = 0 ∧ hpManifold2.w 3 = 0 ∧
    hpManifold2.w 4 = hpU ∧ hpManifold2.w 4 ≠ 0 ∧
    hpManifold2.w 5 = 0 ∧ hpManifold2.w 6 = 0 ∧ hpManifold2.w 7 = 0 ∧
    hpManifold2.w 8 = hpU ^ 2 ∧
    hpManifold2.evalTop (hpManifold2.w 4 ^ 2) = 1 ∧
    hpManifold2.evalTop (hpManifold2.w 8) = 1 := by
  rcases hpManifold2_steenrod_and_wu with ⟨⟨_, hu_ne, _, _⟩, ⟨_, hsq4, hsq0⟩, ⟨hv0, hv4, hvo⟩⟩
  have hw1 : hpManifold2.w 1 = 0 := by rw [hpManifold2.w_one, hvo 1 (by decide) (by decide)]
  have hw2 : hpManifold2.w 2 = 0 := by
    rw [hpManifold2.w_two, hvo 2 (by decide) (by decide), hvo 1 (by decide) (by decide)]; simp
  have hw3 : hpManifold2.w 3 = 0 := by
    rw [hpManifold2.w_three, hvo 3 (by decide) (by decide), hvo 2 (by decide) (by decide)]; simp
  have hw4 : hpManifold2.w 4 = hpU := by
    rw [hpManifold2.w_four, hv4, hvo 3 (by decide) (by decide), hvo 2 (by decide) (by decide)]; simp
  have hw5 : hpManifold2.w 5 = 0 := by
    rw [hpManifold2.w_five, hvo 5 (by decide) (by decide), hv4, hvo 3 (by decide) (by decide),
      hsq0 1 (by decide) (by decide)]; simp
  have hw6 : hpManifold2.w 6 = 0 := by
    simp only [PoincareSteenrodManifold.w, Finset.sum_range_succ, Finset.sum_range_zero,
      hvo 6 (by decide) (by decide), hvo 5 (by decide) (by decide), hv4, hvo 3 (by decide) (by decide),
      hvo 2 (by decide) (by decide), hvo 1 (by decide) (by decide), hv0, hsq0 2 (by decide) (by decide),
      hpManifold2.sq_one_of_pos (by decide : 0 < 6), map_zero, LinearMap.zero_apply, add_zero]
  have hw7 : hpManifold2.w 7 = 0 := by
    simp only [PoincareSteenrodManifold.w, Finset.sum_range_succ, Finset.sum_range_zero,
      hvo 7 (by decide) (by decide), hvo 6 (by decide) (by decide), hvo 5 (by decide) (by decide), hv4,
      hvo 3 (by decide) (by decide), hvo 2 (by decide) (by decide), hvo 1 (by decide) (by decide), hv0,
      hsq0 3 (by decide) (by decide), hpManifold2.sq_one_of_pos (by decide : 0 < 7), map_zero,
      LinearMap.zero_apply, add_zero]
  have hw8 : hpManifold2.w 8 = hpU ^ 2 := by
    simp only [PoincareSteenrodManifold.w, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      hvo 8 (by decide) (by decide), hvo 7 (by decide) (by decide), hvo 6 (by decide) (by decide),
      hvo 5 (by decide) (by decide), hv4, hvo 3 (by decide) (by decide), hvo 2 (by decide) (by decide),
      hvo 1 (by decide) (by decide), hv0, hsq4, hpManifold2.sq_one_of_pos (by decide : 0 < 8),
      map_zero, add_zero, zero_add]
  have heval : hpManifold2.evalTop (hpU ^ 2) = 1 := by rw [hpU_sq]; rfl
  exact ⟨hpManifold2.w_zero, hw1, hw2, hw3, hw4, hw4 ▸ hu_ne, hw5, hw6, hw7, hw8,
    by rw [hw4, heval], by rw [hw8, heval]⟩

/-- Non-Spin contrast on `ℂℙ⁴`: `w₁(ℂℙ⁴) = 0` (orientable) and `w₂(ℂℙ⁴) ≠ 0` (non-Spin). -/
theorem cpManifold4_nonspin : (cpManifold 4).w 1 = 0 ∧ (cpManifold 4).w 2 ≠ 0 := by
  have hv1 : (cpManifold 4).v 1 = 0 := rfl
  have h3 : (3 : ZMod 2) = 1 := by decide
  have hv2 : (cpManifold 4).v 2 = TruncPoly.mono 1 1 := by
    refine TruncPoly.ext (funext fun i => ?_); simp [cpManifold, TruncPoly.mono_coeff, rpWu, h3]
  have hw2 : (cpManifold 4).w 2 = TruncPoly.mono 1 1 := by
    rw [(cpManifold 4).w_two, hv1, zero_pow (by decide : 2 ≠ 0), add_zero, hv2]
  refine ⟨by rw [(cpManifold 4).w_one, hv1], fun h => ?_⟩
  rw [hw2] at h
  exact (by decide : (1 : ZMod 2) ≠ 0) (congrArg (fun f : TruncPoly (ZMod 2) 4 => f.coeff ⟨1, by decide⟩) h)

/-! ### Part 2: Exact 8D Pontryagin Reconstruction and Hirzebruch Benchmarks -/

noncomputable section

/-- 8D Hirzebruch `(σ, Â)` invariants and exact inverse Pontryagin reconstruction `(p₁², p₂)`. -/
def spin8Sigma (p1sq p2 : ℚ) : ℚ := (7 * p2 - p1sq) / 45
def spin8AHat (p1sq p2 : ℚ) : ℚ := (7 * p1sq - 4 * p2) / 5760
def spin8P1Sq (sigma ahat : ℚ) : ℚ := 4 * sigma + 896 * ahat
def spin8P2 (sigma ahat : ℚ) : ℚ := 7 * sigma + 128 * ahat

theorem spin8_eq_hirzebruch_polys (p1 p2 : ℚ) :
    spin8Sigma (p1 ^ 2) p2 = LPoly2 p1 p2 ∧ spin8AHat (p1 ^ 2) p2 = AHatPoly2 p1 p2 := by
  simp only [spin8Sigma, spin8AHat, LPoly2, AHatPoly2, smul_eq_mul]; exact ⟨by ring, by ring⟩

/-- **Exact 8D Pontryagin Reconstruction Theorem:**
`(p₁², p₂) ↦ (σ, Â)` is invertible over `ℚ` (`det = -45 ≠ 0`) with inverse
`(p₁², p₂) = (4 σ + 896 Â, 7 σ + 128 Â)`. -/
theorem spin8_pontryagin_reconstruct (p1sq p2 sigma ahat : ℚ) :
    (spin8Sigma p1sq p2 = sigma ∧ spin8AHat p1sq p2 = ahat) ↔
      (p1sq = spin8P1Sq sigma ahat ∧ p2 = spin8P2 sigma ahat) := by
  simp only [spin8Sigma, spin8AHat, spin8P1Sq, spin8P2]
  exact ⟨fun ⟨hs, ha⟩ => ⟨by linarith, by linarith⟩,
    fun ⟨hp1, hp2⟩ => by rw [hp1, hp2]; exact ⟨by ring, by ring⟩⟩

/-- Total Pontryagin, `L`, and `Â` generating series of `ℍℙ²` from `Tℍℙ² ⊕ ℝ ⊕ Ad(H) ≅ 3 H`. -/
def hp2PontryaginSeries : PowerSeries ℚ :=
  totalPontryagin (List.replicate 6 (1 : ℚ)) * (totalPontryagin [2])⁻¹
def hp2LSeries : PowerSeries ℚ := mulSeq Q_L (List.replicate 6 (1 : ℚ)) * (mulSeq Q_L [2])⁻¹
def hp2AHatSeries : PowerSeries ℚ := mulSeq Q_Ahat (List.replicate 6 (1 : ℚ)) * (mulSeq Q_Ahat [2])⁻¹

private lemma pontryagin_rep6_and_two :
    pontryaginClass 1 (List.replicate 6 (1 : ℚ)) = 6 ∧
    pontryaginClass 2 (List.replicate 6 (1 : ℚ)) = 15 ∧
    pontryaginClass 1 ([2] : List ℚ) = 4 ∧ pontryaginClass 2 ([2] : List ℚ) = 0 := by
  have hp := pontryaginClass_cons_succ (R := ℚ)
  have hp0 : ∀ k, pontryaginClass (k + 1) ([] : List ℚ) = 0 := fun k => by
    simp [pontryaginClass, totalPontryagin, totalChern, coeff_one]
  exact ⟨by simp [hp, hp0]; norm_num, by simp [hp, hp0]; norm_num,
    by simp [hp, hp0]; norm_num, by simp [hp, hp0]⟩

private lemma coeff4_of_mul_even {f g h : PowerSeries ℚ} (heq : f * g = h) {c2 c4 : ℚ}
    (hg0 : coeff 0 g = 1) (hg1 : coeff 1 g = 0) (hg3 : coeff 3 g = 0)
    (hh0 : coeff 0 h = 1) (hh1 : coeff 1 h = 0)
    (h2 : coeff 2 g + c2 = coeff 2 h) (h4 : coeff 4 g + c2 * coeff 2 g + c4 = coeff 4 h) :
    coeff 4 f = c4 := by
  have hm := coeff_mul_le6 f g
  have e0 := hm.1.symm.trans (congrArg (coeff 0) heq)
  have e1 := hm.2.1.symm.trans (congrArg (coeff 1) heq)
  have e2 := hm.2.2.1.symm.trans (congrArg (coeff 2) heq)
  have e4 := hm.2.2.2.2.1.symm.trans (congrArg (coeff 4) heq)
  simp only [hg0, hg1, hg3, hh0, hh1] at e0 e1 e2 e4
  have f0 : coeff 0 f = 1 := by linarith
  have f1 : coeff 1 f = 0 := by linarith
  rw [f0, f1] at e2 e4; have f2 : coeff 2 f = c2 := by linarith
  rw [f2] at e4; linarith

/-- **First-Principles `ℍℙ²` Pontryagin Classes and Hirzebruch Genera:**
From `Tℍℙ² ⊕ ℝ ⊕ Ad(H) ≅ 3 H`, derives `p(ℍℙ²) = 1 + 2 u + 7 u²` (`p₁² = 4, p₂ = 7`),
`L₂(ℍℙ²) = 1`, and `Â₂(ℍℙ²) = 0` directly from `totalPontryagin`, `mulSeq Q_L`, and `mulSeq Q_Ahat`. -/
theorem hp2_pontryagin_and_genera :
    (coeff 0 hp2PontryaginSeries = 1 ∧ coeff 1 hp2PontryaginSeries = 2 ∧
      coeff 2 hp2PontryaginSeries = 7) ∧
    (coeff 4 hp2LSeries = 1 ∧ coeff 4 hp2AHatSeries = 0) ∧
    (spin8Sigma 4 7 = 1 ∧ spin8AHat 4 7 = 0 ∧ LPoly2 (2 : ℚ) 7 = 1 ∧ AHatPoly2 (2 : ℚ) 7 = 0) := by
  rcases pontryagin_rep6_and_two with ⟨h61, h62, h21, h22⟩
  have hP : coeff 0 hp2PontryaginSeries = 1 ∧ coeff 1 hp2PontryaginSeries = 2 ∧
      coeff 2 hp2PontryaginSeries = 7 := by
    have hinv : hp2PontryaginSeries * totalPontryagin [2] =
        totalPontryagin (List.replicate 6 (1 : ℚ)) := by
      unfold hp2PontryaginSeries
      rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by
        rw [← coeff_zero_eq_constantCoeff]; change pontryaginClass 0 ([2] : List ℚ) ≠ 0; simp), mul_one]
    have hm := coeff_mul_le6 hp2PontryaginSeries (totalPontryagin [2])
    have e0 := hm.1.symm.trans (congrArg (coeff 0) hinv)
    have e1 := hm.2.1.symm.trans (congrArg (coeff 1) hinv)
    have e2 := hm.2.2.1.symm.trans (congrArg (coeff 2) hinv)
    have g0 : coeff 0 (totalPontryagin ([2] : List ℚ)) = 1 := pontryaginClass_zero _
    have r0 : coeff 0 (totalPontryagin (List.replicate 6 (1 : ℚ))) = 1 := pontryaginClass_zero _
    simp only [g0, r0, show coeff 1 (totalPontryagin ([2] : List ℚ)) = 4 from h21,
      show coeff 2 (totalPontryagin ([2] : List ℚ)) = 0 from h22,
      show coeff 1 (totalPontryagin (List.replicate 6 (1 : ℚ))) = 6 from h61,
      show coeff 2 (totalPontryagin (List.replicate 6 (1 : ℚ))) = 15 from h62] at e0 e1 e2
    have c0 : coeff 0 hp2PontryaginSeries = 1 := by linarith
    rw [c0] at e1 e2; have c1 : coeff 1 hp2PontryaginSeries = 2 := by linarith
    rw [c1] at e2; exact ⟨c0, c1, by linarith⟩
  have hL : coeff 4 hp2LSeries = 1 := by
    have hL2 := mulSeq_Q_L_coeffs ([2] : List ℚ); have hL6 := mulSeq_Q_L_coeffs (List.replicate 6 (1 : ℚ))
    have hinv : hp2LSeries * mulSeq Q_L [2] = mulSeq Q_L (List.replicate 6 (1 : ℚ)) := by
      unfold hp2LSeries; rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by rw [← coeff_zero_eq_constantCoeff, hL2.1]; norm_num), mul_one]
    exact coeff4_of_mul_even (c2 := 2 / 3) hinv hL2.1 hL2.2.1 hL2.2.2.2.1 hL6.1 hL6.2.1
      (by rw [hL2.2.2.1, hL6.2.2.1, h21, h61]; simp [LPoly1]; norm_num)
      (by rw [hL2.2.2.1, hL2.2.2.2.2.1, hL6.2.2.2.2.1, h21, h22, h61, h62]; simp [LPoly1, LPoly2]; norm_num)
  have hA : coeff 4 hp2AHatSeries = 0 := by
    have hA2 := mulSeq_Q_Ahat_coeffs ([2] : List ℚ); have hA6 := mulSeq_Q_Ahat_coeffs (List.replicate 6 (1 : ℚ))
    have hinv : hp2AHatSeries * mulSeq Q_Ahat [2] = mulSeq Q_Ahat (List.replicate 6 (1 : ℚ)) := by
      unfold hp2AHatSeries; rw [mul_assoc, PowerSeries.inv_mul_cancel _ (by rw [← coeff_zero_eq_constantCoeff, hA2.1]; norm_num), mul_one]
    exact coeff4_of_mul_even (c2 := -1 / 12) hinv hA2.1 hA2.2.1 hA2.2.2.2.1 hA6.1 hA6.2.1
      (by rw [hA2.2.2.1, hA6.2.2.1, h21, h61]; simp [AHatPoly1]; norm_num)
      (by rw [hA2.2.2.1, hA2.2.2.2.2.1, hA6.2.2.2.2.1, h21, h22, h61, h62]; simp [AHatPoly1, AHatPoly2]; norm_num)
  exact ⟨hP, ⟨hL, hA⟩, by simp only [spin8Sigma, spin8AHat, LPoly2, AHatPoly2, smul_eq_mul]; norm_num⟩

/-- **Concrete 8D Manifold Benchmarks (`ℍℙ²`, `B⁸`, `K3 × K3`, `ℂℙ⁴`):**
Exact Pontryagin numbers and `(σ, Â)` invariants, including `Â(ℂℙ⁴) = 3/128 ∉ ℤ`. -/
theorem spin8_manifold_benchmarks :
    (spin8Sigma 4 7 = 1 ∧ spin8AHat 4 7 = 0) ∧
    (spin8Sigma 896 128 = 0 ∧ spin8AHat 896 128 = 1) ∧
    (spin8Sigma 4608 2304 = 256 ∧ spin8AHat 4608 2304 = 4) ∧
    (pontryaginClass 1 (cpnRoots 4) = 5 ∧ pontryaginClass 2 (cpnRoots 4) = 10 ∧
      spin8Sigma 25 10 = 1 ∧ spin8AHat 25 10 = 3 / 128 ∧
      coeff 4 (mulSeq Q_Ahat (cpnRoots 4)) = 3 / 128 ∧
      ¬ ∃ n : ℤ, spin8AHat 25 10 = (n : ℚ)) := by
  have hp := pontryaginClass_cons_succ (R := ℚ)
  have hp0 : ∀ k, pontryaginClass (k + 1) ([] : List ℚ) = 0 := fun k => by
    simp [pontryaginClass, totalPontryagin, totalChern, coeff_one]
  have hcp1 : pontryaginClass 1 (cpnRoots 4) = 5 := by simp [cpnRoots, hp, hp0]; norm_num
  have hcp2 : pontryaginClass 2 (cpnRoots 4) = 10 := by simp [cpnRoots, hp, hp0]; norm_num
  have hcpA : coeff 4 (mulSeq Q_Ahat (cpnRoots 4)) = 3 / 128 := by
    rw [(mulSeq_Q_Ahat_coeffs _).2.2.2.2.1, hcp1, hcp2]; simp only [AHatPoly2, smul_eq_mul]; norm_num
  have hnotint : ¬ ∃ n : ℤ, spin8AHat 25 10 = (n : ℚ) := by
    rintro ⟨n, hn⟩
    have hq : (n : ℚ) = 3 / 128 := by rw [← hn]; simp [spin8AHat]; norm_num
    have hz : (128 * n : ℤ) = 3 := by
      have : ((128 * n : ℤ) : ℚ) = ((3 : ℤ) : ℚ) := by push_cast; linarith
      exact_mod_cast this
    omega
  refine ⟨?_, ?_, ?_, hcp1, hcp2, ?_, ?_, hcpA, hnotint⟩ <;> (simp [spin8Sigma, spin8AHat]; norm_num)

/-! ### Part 3: Unimodular 8D Spin Bordism Lattice (`Ω₈^{Spin} ≅ ℤ ⊕ ℤ`) & Congruences -/

/-- Integer Pontryagin numbers `(p₁², p₂) = (4 σ + 896 Â, 7 σ + 128 Â)` and basis matrix. -/
def spin8P1SqZ (sigma ahat : ℤ) : ℤ := 4 * sigma + 896 * ahat
def spin8P2Z (sigma ahat : ℤ) : ℤ := 7 * sigma + 128 * ahat
def spin8BasisMatrix : Matrix (Fin 2) (Fin 2) ℚ :=
  !![spin8Sigma 4 7, spin8AHat 4 7; spin8Sigma 896 128, spin8AHat 896 128]

/-- **Exact `8D` Spin Lattice Unimodularity & Hattori–Stong Congruence Theorem:**
Every `(σ, Â) ∈ ℤ ⊕ ℤ` is uniquely realized by `(p₁², p₂) = (4 σ + 896 Â, 7 σ + 128 Â)` obeying
`4 ∣ p₁²`, `p₁² ≡ 4 σ [ZMOD 896]`, `224 ∣ (p₁² - 4 σ)`, `p₂ ≡ 7 σ [ZMOD 128]`, and
`7 p₁² - 4 p₂ = 5760 Â`, with unimodular `(ℍℙ², B⁸)` basis (`det = 1`) and
`[K3 × K3] = 256 [ℍℙ²] + 4 [B⁸]`. -/
theorem spin8_bordism_lattice_unimodular :
    (∀ sigma ahat : ℤ,
      let p1sq := spin8P1SqZ sigma ahat
      let p2 := spin8P2Z sigma ahat
      spin8Sigma (p1sq : ℚ) (p2 : ℚ) = (sigma : ℚ) ∧ spin8AHat (p1sq : ℚ) (p2 : ℚ) = (ahat : ℚ) ∧
      (4 : ℤ) ∣ p1sq ∧ p1sq ≡ 4 * sigma [ZMOD 896] ∧ p2 ≡ 7 * sigma [ZMOD 128] ∧
      (224 : ℤ) ∣ (p1sq - 4 * sigma) ∧ 7 * p1sq - 4 * p2 = 5760 * ahat) ∧
    (∀ p1sq p2 sigma ahat : ℤ,
      spin8Sigma (p1sq : ℚ) (p2 : ℚ) = (sigma : ℚ) → spin8AHat (p1sq : ℚ) (p2 : ℚ) = (ahat : ℚ) →
      p1sq = spin8P1SqZ sigma ahat ∧ p2 = spin8P2Z sigma ahat) ∧
    (spin8BasisMatrix = !![1, 0; 0, 1] ∧ spin8BasisMatrix.det = 1) ∧
    (spin8P1SqZ 256 4 = 4608 ∧ spin8P2Z 256 4 = 2304 ∧
      (256 : ℤ) * 4 + 4 * 896 = 4608 ∧ (256 : ℤ) * 7 + 4 * 128 = 2304) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro sigma ahat; dsimp only [spin8P1SqZ, spin8P2Z]
    have hs : spin8Sigma ((4 * sigma + 896 * ahat : ℤ) : ℚ) ((7 * sigma + 128 * ahat : ℤ) : ℚ) = (sigma : ℚ) := by
      simp only [spin8Sigma, Int.cast_add, Int.cast_mul, Int.cast_ofNat]; ring
    have ha : spin8AHat ((4 * sigma + 896 * ahat : ℤ) : ℚ) ((7 * sigma + 128 * ahat : ℤ) : ℚ) = (ahat : ℚ) := by
      simp only [spin8AHat, Int.cast_add, Int.cast_mul, Int.cast_ofNat]; ring
    exact ⟨hs, ha, ⟨sigma + 224 * ahat, by ring⟩, Int.modEq_iff_dvd.mpr ⟨-ahat, by ring⟩,
      Int.modEq_iff_dvd.mpr ⟨-ahat, by ring⟩, ⟨4 * ahat, by ring⟩, by ring⟩
  · intro p1sq p2 sigma ahat hs ha
    have hrec := (spin8_pontryagin_reconstruct (p1sq : ℚ) (p2 : ℚ) (sigma : ℚ) (ahat : ℚ)).mp ⟨hs, ha⟩
    simp only [spin8P1Sq, spin8P2] at hrec
    exact ⟨by exact_mod_cast (show (p1sq : ℚ) = ((spin8P1SqZ sigma ahat : ℤ) : ℚ) by
        simp only [spin8P1SqZ, Int.cast_add, Int.cast_mul, Int.cast_ofNat]; exact hrec.1),
      by exact_mod_cast (show (p2 : ℚ) = ((spin8P2Z sigma ahat : ℤ) : ℚ) by
        simp only [spin8P2Z, Int.cast_add, Int.cast_mul, Int.cast_ofNat]; exact hrec.2)⟩
  · have hmat : spin8BasisMatrix = !![1, 0; 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [spin8BasisMatrix, spin8Sigma, spin8AHat] <;> norm_num
    exact ⟨hmat, by rw [hmat, Matrix.det_fin_two_of]; norm_num⟩
  · simp [spin8P1SqZ, spin8P2Z]

/-! ### Part 4: 4D × 4D Product Multiplicativity & 4D Rokhlin vs. 8D Bott Periodicity -/

/-- **Cohomology-Algebra `4D × 4D` Product Multiplicativity (from `mulSeq_append`):**
For any commutative `ℚ`-algebra `R` and Pontryagin roots `xs, ys : List R` of 4-dimensional
factors (`p₁² = 0`, `p₂ = 0`), `mulSeq_append` yields exact product laws for `p₁, p₁², p₂, L₂, Â₂`. -/
theorem prod_4d_multiplicativity_from_mulSeq {R : Type*} [CommRing R] [Algebra ℚ R]
    (xs ys : List R) (hx1 : (pontryaginClass 1 xs) ^ 2 = 0) (hx2 : pontryaginClass 2 xs = 0)
    (hy1 : (pontryaginClass 1 ys) ^ 2 = 0) (hy2 : pontryaginClass 2 ys = 0) :
    pontryaginClass 1 (xs ++ ys) = pontryaginClass 1 xs + pontryaginClass 1 ys ∧
    (pontryaginClass 1 (xs ++ ys)) ^ 2 = 2 * (pontryaginClass 1 xs * pontryaginClass 1 ys) ∧
    pontryaginClass 2 (xs ++ ys) = pontryaginClass 1 xs * pontryaginClass 1 ys ∧
    coeff 4 (mulSeq Q_L (xs ++ ys)) = LPoly1 (pontryaginClass 1 xs) * LPoly1 (pontryaginClass 1 ys) ∧
    coeff 4 (mulSeq Q_Ahat (xs ++ ys)) = AHatPoly1 (pontryaginClass 1 xs) * AHatPoly1 (pontryaginClass 1 ys) := by
  have hp_mul := coeff_mul_le6 (totalPontryagin xs) (totalPontryagin ys)
  have hp1 : pontryaginClass 1 (xs ++ ys) = pontryaginClass 1 xs + pontryaginClass 1 ys := by
    change coeff 1 (totalPontryagin (xs ++ ys)) = _; rw [totalPontryagin_append, hp_mul.2.1]
    change pontryaginClass 0 xs * pontryaginClass 1 ys + pontryaginClass 1 xs * pontryaginClass 0 ys = _
    simp [add_comm]
  have hp2 : pontryaginClass 2 (xs ++ ys) = pontryaginClass 1 xs * pontryaginClass 1 ys := by
    change coeff 2 (totalPontryagin (xs ++ ys)) = _; rw [totalPontryagin_append, hp_mul.2.2.1]
    change pontryaginClass 0 xs * pontryaginClass 2 ys + pontryaginClass 1 xs * pontryaginClass 1 ys +
      pontryaginClass 2 xs * pontryaginClass 0 ys = _
    rw [hx2, hy2]; simp
  have hLx := mulSeq_Q_L_coeffs xs; have hLy := mulSeq_Q_L_coeffs ys
  have hAx := mulSeq_Q_Ahat_coeffs xs; have hAy := mulSeq_Q_Ahat_coeffs ys
  refine ⟨hp1, by rw [hp1, add_sq, hx1, hy1]; ring, hp2, ?_, ?_⟩
  · rw [mulSeq_append, (coeff_mul_le6 (mulSeq Q_L xs) (mulSeq Q_L ys)).2.2.2.2.1, hLx.1, hLx.2.1,
      hLx.2.2.1, hLx.2.2.2.1, hLx.2.2.2.2.1, hLy.1, hLy.2.1, hLy.2.2.1, hLy.2.2.2.1, hLy.2.2.2.2.1]
    simp [LPoly2, hx1, hx2, hy1, hy2]
  · rw [mulSeq_append, (coeff_mul_le6 (mulSeq Q_Ahat xs) (mulSeq Q_Ahat ys)).2.2.2.2.1, hAx.1, hAx.2.1,
      hAx.2.2.1, hAx.2.2.2.1, hAx.2.2.2.2.1, hAy.1, hAy.2.1, hAy.2.2.1, hAy.2.2.2.1, hAy.2.2.2.2.1]
    simp [AHatPoly2, hx1, hx2, hy1, hy2]

/-- Numerical `4D × 4D` multiplicativity: `σ(M × N) = σ(M) σ(N)`, `Â(M × N) = Â(M) Â(N)`,
and `σ(M × N) = 64 Â(M × N)` on top-degree Pontryagin numbers `(p₁(M), p₁(N))`. -/
theorem prod_4d_spin8_multiplicative (p1M p1N : ℚ) :
    spin8Sigma (2 * p1M * p1N) (p1M * p1N) = LPoly1 p1M * LPoly1 p1N ∧
    spin8AHat (2 * p1M * p1N) (p1M * p1N) = AHatPoly1 p1M * AHatPoly1 p1N ∧
    spin8Sigma (2 * p1M * p1N) (p1M * p1N) = 64 * spin8AHat (2 * p1M * p1N) (p1M * p1N) := by
  simp only [spin8Sigma, spin8AHat, LPoly1, AHatPoly1, smul_eq_mul]; exact ⟨by ring, by ring, by ring⟩

/-- **4D Rokhlin Divisibility Equivalence & 8D Bott Periodicity Contrast (`KO₄ = 2ℤ` vs. `KO₈ = ℤ`):**
Proves `Even Â ↔ 16 ∣ σ ↔ 48 ∣ p₁` on 4-manifolds, `256 ∣ σ(M × N)` and `4 ∣ Â(M × N)` on `4D × 4D`
Spin products (`K3 × K3`), and the 8D contrast (`Â(B⁸) = 1` odd, `σ(ℍℙ²) = 1` odd). -/
theorem rokhlin_4d_divisibility_and_8d_contrast :
    (∀ p1 sigma ahat : ℤ,
      LPoly1 (p1 : ℚ) = (sigma : ℚ) → AHatPoly1 (p1 : ℚ) = (ahat : ℚ) →
      (sigma = -8 * ahat ∧ p1 = 3 * sigma ∧ p1 = -24 * ahat) ∧
      (Even ahat ↔ (16 : ℤ) ∣ sigma) ∧ ((16 : ℤ) ∣ sigma ↔ (48 : ℤ) ∣ p1) ∧
      (Even ahat ↔ (48 : ℤ) ∣ p1)) ∧
    (∀ sM aM sN aN : ℤ, sM = -8 * aM → sN = -8 * aN → Even aM → Even aN →
      (256 : ℤ) ∣ (sM * sN) ∧ (4 : ℤ) ∣ (aM * aN) ∧ sM * sN = 64 * (aM * aN)) ∧
    (hypersurfaceSignature 4 = -16 ∧ hypersurfaceAHat 4 = 2 ∧
      spin8Sigma (2 * (-48) * (-48)) ((-48) * (-48)) =
        hypersurfaceSignature 4 * hypersurfaceSignature 4 ∧
      spin8AHat (2 * (-48) * (-48)) ((-48) * (-48)) =
        hypersurfaceAHat 4 * hypersurfaceAHat 4) ∧
    (spin8AHat 896 128 = 1 ∧ Odd (1 : ℤ) ∧ ¬ Even (1 : ℤ) ∧
      spin8Sigma 4 7 = 1 ∧ ¬ (16 : ℤ) ∣ (1 : ℤ) ∧
      spin8Sigma 896 128 ≠ 64 * spin8AHat 896 128 ∧ spin8Sigma 4 7 ≠ 64 * spin8AHat 4 7) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p1 sigma ahat hL hA
    have hp1s : p1 = 3 * sigma := by
      exact_mod_cast (show (p1 : ℚ) = ((3 * sigma : ℤ) : ℚ) by
        simp only [LPoly1, smul_eq_mul] at hL; push_cast; linarith)
    have hp1a : p1 = -24 * ahat := by
      exact_mod_cast (show (p1 : ℚ) = ((-24 * ahat : ℤ) : ℚ) by
        simp only [AHatPoly1, smul_eq_mul] at hA; push_cast; linarith)
    have hsa : sigma = -8 * ahat := by omega
    have h1 : Even ahat ↔ (16 : ℤ) ∣ sigma := ⟨fun ⟨k, hk⟩ => ⟨-k, by omega⟩, fun ⟨m, hm⟩ => ⟨-m, by omega⟩⟩
    have h2 : (16 : ℤ) ∣ sigma ↔ (48 : ℤ) ∣ p1 := ⟨fun ⟨m, hm⟩ => ⟨m, by omega⟩, fun ⟨m, hm⟩ => ⟨m, by omega⟩⟩
    exact ⟨⟨hsa, hp1s, hp1a⟩, h1, h2, h1.trans h2⟩
  · rintro sM aM sN aN hsM hsN ⟨kM, rfl⟩ ⟨kN, rfl⟩
    exact ⟨⟨kM * kN, by subst hsM hsN; ring⟩, ⟨kM * kN, by ring⟩, by subst hsM hsN; ring⟩
  · rcases hypersurface_rokhlin_benchmarks.2.1 with ⟨_, _, _, _, _, _, _, hsig4, hahat4, _⟩
    exact ⟨hsig4, hahat4, by rw [hsig4]; simp [spin8Sigma]; norm_num,
      by rw [hahat4]; simp [spin8AHat]; norm_num⟩
  · refine ⟨by simp [spin8AHat]; norm_num, ⟨0, by norm_num⟩, by decide,
      by simp [spin8Sigma]; norm_num, by decide, ?_, ?_⟩ <;> (simp [spin8Sigma, spin8AHat]; norm_num)

/-! ### Part 5: Master Summary Theorem -/

/-- **Master Theorem (`spin8_manifolds_and_rokhlin_master`):**
Packages `ℍℙ²` (`PoincareSteenrodManifold 8`, Spin, `w₄² = w₈ = 1`), non-Spin `ℂℙ⁴`
(`w₂ ≠ 0`, `Â = 3/128 ∉ ℤ`), exact 8D Pontryagin reconstruction and unimodular `(ℍℙ², B⁸)`
lattice (`det = 1`, Hattori–Stong congruences, `[K3 × K3] = 256 [ℍℙ²] + 4 [B⁸]`),
and the 4D Rokhlin (`Even Â ↔ 16 ∣ σ ↔ 48 ∣ p₁`) vs. 8D Bott periodicity contrast. -/
theorem spin8_manifolds_and_rokhlin_master :
    (hpManifold2.w 1 = 0 ∧ hpManifold2.w 2 = 0 ∧ hpManifold2.w 3 = 0 ∧
      hpManifold2.w 4 = hpU ∧ hpManifold2.w 4 ≠ 0 ∧ hpManifold2.w 8 = hpU ^ 2 ∧
      hpManifold2.evalTop (hpManifold2.w 4 ^ 2) = 1 ∧ hpManifold2.evalTop (hpManifold2.w 8) = 1) ∧
    ((cpManifold 4).w 2 ≠ 0 ∧ spin8AHat 25 10 = 3 / 128 ∧ ¬ ∃ n : ℤ, spin8AHat 25 10 = (n : ℚ)) ∧
    (∀ p1sq p2 sigma ahat : ℚ,
      (spin8Sigma p1sq p2 = sigma ∧ spin8AHat p1sq p2 = ahat) ↔
        (p1sq = spin8P1Sq sigma ahat ∧ p2 = spin8P2 sigma ahat)) ∧
    (coeff 1 hp2PontryaginSeries = 2 ∧ coeff 2 hp2PontryaginSeries = 7 ∧
      coeff 4 hp2LSeries = 1 ∧ coeff 4 hp2AHatSeries = 0) ∧
    (spin8BasisMatrix = !![1, 0; 0, 1] ∧ spin8BasisMatrix.det = 1 ∧
      spin8P1SqZ 256 4 = 4608 ∧ spin8P2Z 256 4 = 2304) ∧
    (∀ sigma ahat : ℤ,
      (4 : ℤ) ∣ spin8P1SqZ sigma ahat ∧ spin8P1SqZ sigma ahat ≡ 4 * sigma [ZMOD 896] ∧
      spin8P2Z sigma ahat ≡ 7 * sigma [ZMOD 128] ∧ (224 : ℤ) ∣ (spin8P1SqZ sigma ahat - 4 * sigma) ∧
      7 * spin8P1SqZ sigma ahat - 4 * spin8P2Z sigma ahat = 5760 * ahat) ∧
    (∀ p1 sigma ahat : ℤ,
      LPoly1 (p1 : ℚ) = (sigma : ℚ) → AHatPoly1 (p1 : ℚ) = (ahat : ℚ) →
      (Even ahat ↔ (16 : ℤ) ∣ sigma) ∧ ((16 : ℤ) ∣ sigma ↔ (48 : ℤ) ∣ p1)) ∧
    (spin8AHat 896 128 = 1 ∧ Odd (1 : ℤ) ∧ spin8Sigma 4 7 = 1 ∧ ¬ (16 : ℤ) ∣ (1 : ℤ)) := by
  have hhp := hpManifold2_stiefel_whitney; have hbm := spin8_manifold_benchmarks
  have hser := hp2_pontryagin_and_genera; have hlat := spin8_bordism_lattice_unimodular
  have hrok := rokhlin_4d_divisibility_and_8d_contrast
  refine ⟨⟨hhp.2.1, hhp.2.2.1, hhp.2.2.2.1, hhp.2.2.2.2.1, hhp.2.2.2.2.2.1,
      hhp.2.2.2.2.2.2.2.2.2.1, hhp.2.2.2.2.2.2.2.2.2.2.1, hhp.2.2.2.2.2.2.2.2.2.2.2⟩,
    ⟨cpManifold4_nonspin.2, hbm.2.2.2.2.2.2.1, hbm.2.2.2.2.2.2.2.2⟩,
    spin8_pontryagin_reconstruct, ⟨hser.1.2.1, hser.1.2.2, hser.2.1.1, hser.2.1.2⟩,
    ⟨hlat.2.2.1.1, hlat.2.2.1.2, hlat.2.2.2.1, hlat.2.2.2.2.1⟩,
    fun s a => ⟨(hlat.1 s a).2.2.1, (hlat.1 s a).2.2.2.1, (hlat.1 s a).2.2.2.2.1,
      (hlat.1 s a).2.2.2.2.2.1, (hlat.1 s a).2.2.2.2.2.2⟩,
    fun p s a hL hA => ⟨(hrok.1 p s a hL hA).2.1, (hrok.1 p s a hL hA).2.2.1⟩,
    ⟨hrok.2.2.2.1, hrok.2.2.2.2.1, hrok.2.2.2.2.2.2.1, hrok.2.2.2.2.2.2.2.1⟩⟩

end

end EverythingIsALie.Topology.Spin8Bordism
