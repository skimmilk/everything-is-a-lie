/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.Dualities.Torus2DIsingDuality
import EverythingIsALie.Topology.DiracEta.ArfBrownKervaireZ8

/-!
# Exact 2D Ising Gaiotto–Kapustin Arf Fermionization and Critical Majorana Zero-Mode Vanishing

Builds on `Torus2DIsingDuality.lean` and `ArfBrownKervaireZ8.lean` to formalize the exact 2D
Jordan–Wigner / Gaiotto–Kapustin / Karch–Tong–Turner bosonization–fermionization correspondence on
arbitrary periodic 2-tori `T²(Lx, Ly)` (`[NeZero Lx] [NeZero Ly]`, in particular `2 ≤ Lx`, `2 ≤ Ly`):

1. **Genus-1 Spin Structures & Arf Invariant (`arfT2`):**
   `arfT2 (s₁, s₂) := (1 + s₁) * (1 + s₂)` is `1` on the unique odd (Ramond–Ramond) spin structure
   `(0, 0)` and `0` on the three even spin structures, satisfies the quadratic refinement identity
   `arfT2 (s + a + b) + arfT2 (s + a) + arfT2 (s + b) + arfT2 s = t2Pairing a b`, and bridges
   identically to `ArfBrownKervaire.arfInv` (`arfT2_eq_arfBrownKervaire`) and `hypOddQuad`/`hypEvenQuad`.
2. **Bosonization–Fermionization Inversion (`bosonization_fermionization_inv`):**
   `Z_Maj Lx Ly β s := (1 / 2) * ∑ A, (-1)^{arf(A + s) + arf(s)} Z_Ising_H1 β A` inverts identically:
   `Z_Ising_H1 Lx Ly β B = (1 / 2) * ∑ s, (-1)^{arf(B + s) + arf(s)} Z_Maj Lx Ly β s`.
3. **Kramers–Wannier = Arf-Stacking Duality (`kramers_wannier_eq_arf_stacking`):**
   `(-1)^{arf(s)} * Z_Maj Lx Ly β s = (sinh (2β))^(Lx * Ly) * Z_Maj Lx Ly (dualBeta β) s`
   for EVERY `Lx, Ly ≥ 1`, EVERY `β > 0`, and EVERY `s : SpinT2`.
4. **Exact Critical Majorana Zero-Mode Vanishing (`Z_Maj_critical_odd_spin_eq_zero`):**
   `Z_Maj Lx Ly betaCrit (0, 0) = 0` (equivalently `Z_{00}(β_c) = Z_{10}(β_c) + Z_{01}(β_c) + Z_{11}(β_c)`)
   for EVERY `Lx, Ly ≥ 1`.
5. **Phase Diagnosis & Exact `T²(2, 2)` Evaluation (`Z_Maj_odd_spin_sign_dichotomy`):**
   Proves `Z_Maj 2 2 β (0, 0) = 16 * ((sinh (2β))^4 - 1)`, strictly negative in the disordered
   trivial phase `0 < β < β_c`, vanishing uniquely at `β = β_c`, and strictly positive in the
   ordered Kitaev topological phase `β > β_c`, while all three even spin structures stay positive.
-/

namespace EverythingIsALie.LatticeGauge.Ising2DDuality

open scoped BigOperators
open EverythingIsALie.LatticeGauge EverythingIsALie.LatticeGauge.WegnerDuality4D
open EverythingIsALie.Topology

/-! ### 1. Genus-1 Spin Structures, Arf Invariant, and Bridge to `ArfBrownKervaire` -/

/-- The 4 spin structures on `T²`: `(0, 0)` is odd (Ramond–Ramond), the other 3 are even. -/
abbrev SpinT2 := ZMod 2 × ZMod 2

/-- Genus-1 Arf invariant `Arf(s) ∈ ZMod 2` on `T²`: `1` at `(0, 0)` and `0` on even spin structures. -/
def arfT2 (s : SpinT2) : ZMod 2 := (1 + s.1) * (1 + s.2)

@[simp] lemma arfT2_00 : arfT2 (0, 0) = 1 := by decide
@[simp] lemma arfT2_10 : arfT2 (1, 0) = 0 := by decide
@[simp] lemma arfT2_01 : arfT2 (0, 1) = 0 := by decide
@[simp] lemma arfT2_11 : arfT2 (1, 1) = 0 := by decide

/-- **Exact Quadratic-Refinement Identity:** `arfT2` refines the Poincaré intersection pairing `t2Pairing`. -/
theorem arfT2_quad_refinement (s a b : SpinT2) :
    arfT2 (s + a + b) + arfT2 (s + a) + arfT2 (s + b) + arfT2 s = t2Pairing a b := by
  rcases s with ⟨s₁, s₂⟩; rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩
  rcases z2_cases s₁ with rfl | rfl <;> rcases z2_cases s₂ with rfl | rfl <;>
  rcases z2_cases a₁ with rfl | rfl <;> rcases z2_cases a₂ with rfl | rfl <;>
  rcases z2_cases b₁ with rfl | rfl <;> rcases z2_cases b₂ with rfl | rfl <;> decide

/-- Canonical genus-1 `ArfBrownKervaire.SympQuadZ2 1` associated to a spin structure `s : SpinT2`. -/
def spinT2ToSympQuad (s : SpinT2) : ArfBrownKervaire.SympQuadZ2 1 :=
  ArfBrownKervaire.stdSpinQuad 1 ![1 + s.2, 1 + s.1]

/-- The symplectic form of `spinT2ToSympQuad s` agrees identically with `t2Pairing`. -/
lemma spinT2ToSympQuad_ω (s a b : SpinT2) :
    (spinT2ToSympQuad s).ω ![a.1, a.2] ![b.1, b.2] = t2Pairing a b := by
  change ∑ _i : Fin 1, (a.1 * b.2 + a.2 * b.1) = a.1 * b.2 + a.2 * b.1
  simp

/-- The quadratic form of `spinT2ToSympQuad s` agrees identically with `a ↦ arfT2 (a + s) + arfT2 s`. -/
lemma spinT2ToSympQuad_q₂ (s a : SpinT2) :
    (spinT2ToSympQuad s).q₂ ![a.1, a.2] = arfT2 (a + s) + arfT2 s := by
  rcases s with ⟨s₁, s₂⟩; rcases a with ⟨a₁, a₂⟩
  simp only [spinT2ToSympQuad, ArfBrownKervaire.stdSpinQuad, Fin.sum_univ_one]
  rcases z2_cases s₁ with rfl | rfl <;> rcases z2_cases s₂ with rfl | rfl <;>
  rcases z2_cases a₁ with rfl | rfl <;> rcases z2_cases a₂ with rfl | rfl <;> decide

/-- **Exact Bridge to `ArfBrownKervaire.arfInv`:** `arfT2 s = arfInv (spinT2ToSympQuad s)` for every `s`. -/
theorem arfT2_eq_arfBrownKervaire (s : SpinT2) :
    arfT2 s = ArfBrownKervaire.arfInv (spinT2ToSympQuad s) := by
  rw [spinT2ToSympQuad, ArfBrownKervaire.arfInv_stdSpinQuad]
  simp only [Fin.sum_univ_one, arfT2]
  change (1 + s.1) * (1 + s.2) = (1 + s.2) * (1 + s.1)
  ring

/-- Exact `Spin ↪ Pin⁻` Brown–Kervaire bridge for every genus-1 spin structure on `T²`. -/
theorem brownKervaire_spinT2 (s : SpinT2) :
    ArfBrownKervaire.brownKervaire (spinT2ToSympQuad s).toQuadZ4 =
      4 * ArfBrownKervaire.lift28 (arfT2 s) := by
  rw [ArfBrownKervaire.brownKervaire_toQuadZ4, ← arfT2_eq_arfBrownKervaire]

/-- The odd spin structure `(0, 0)` matches `ArfBrownKervaire.hypOddQuad` (`H_1`, `β = 4`) and
the even spin structure `(1, 1)` matches `ArfBrownKervaire.hypEvenQuad` (`H_0`, `β = 0`). -/
theorem spinT2_matches_hyperbolic_blocks :
    (∀ x : Fin 2 → ZMod 2, (spinT2ToSympQuad (0, 0)).toQuadZ4.q x = ArfBrownKervaire.hypOddQuad.q x) ∧
    (∀ x : Fin 2 → ZMod 2, (spinT2ToSympQuad (1, 1)).toQuadZ4.q x = ArfBrownKervaire.hypEvenQuad.q x) ∧
    ArfBrownKervaire.brownKervaire (spinT2ToSympQuad (0, 0)).toQuadZ4 = 4 ∧
    ArfBrownKervaire.brownKervaire (spinT2ToSympQuad (1, 1)).toQuadZ4 = 0 := by
  refine ⟨fun x => ?_, fun x => ?_, ?_, ?_⟩
  · have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    rw [hx]; rcases z2_cases (x 0) with h0 | h0 <;> rcases z2_cases (x 1) with h1 | h1 <;>
      rw [h0, h1] <;> decide
  · have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    rw [hx]; rcases z2_cases (x 0) with h0 | h0 <;> rcases z2_cases (x 1) with h1 | h1 <;>
      rw [h0, h1] <;> decide
  · rw [brownKervaire_spinT2, arfT2_00]; decide
  · rw [brownKervaire_spinT2, arfT2_11]; decide

/-! ### 2. Fermionized Majorana Partition Function, Inversion, and Arf-Stacking Duality -/

/-- Fermionized 2D Majorana partition function `Z_Maj(β, s)` on `T²(Lx, Ly)` obtained by
Gaiotto–Kapustin Arf gauging of the 2D Ising model. -/
noncomputable def Z_Maj (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (β : ℝ) (s : SpinT2) : ℝ :=
  (1 / 2 : ℝ) * ∑ A : SpinT2, z2Spin (arfT2 (A + s) + arfT2 s) * Z_Ising_H1 Lx Ly β A

private lemma sum_spinT2 (f : SpinT2 → ℝ) :
    ∑ x : SpinT2, f x = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := by
  rw [Fintype.sum_prod_type]
  simp only [z2_univ_eq, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  ring

private lemma arf_kernel_orthog (A B : SpinT2) :
    ∑ s : SpinT2, z2Spin (arfT2 (B + s) + arfT2 s) * z2Spin (arfT2 (A + s) + arfT2 s) =
      if A = B then 4 else 0 := by
  rw [sum_spinT2]
  rcases A with ⟨a₁, a₂⟩; rcases B with ⟨b₁, b₂⟩
  rcases z2_cases a₁ with rfl | rfl <;> rcases z2_cases a₂ with rfl | rfl <;>
  rcases z2_cases b₁ with rfl | rfl <;> rcases z2_cases b₂ with rfl | rfl <;>
    simp [arfT2, z2Spin, show (1 : ZMod 2) + 1 = 0 by decide] <;> norm_num

private lemma arf_kernel_fourier (s B : SpinT2) :
    ∑ A : SpinT2, z2Spin (arfT2 (A + s) + arfT2 s) * z2Spin (t2Pairing A B) =
      2 * z2Spin (arfT2 s) * z2Spin (arfT2 (B + s) + arfT2 s) := by
  rw [sum_spinT2]
  rcases s with ⟨s₁, s₂⟩; rcases B with ⟨b₁, b₂⟩
  rcases z2_cases s₁ with rfl | rfl <;> rcases z2_cases s₂ with rfl | rfl <;>
  rcases z2_cases b₁ with rfl | rfl <;> rcases z2_cases b₂ with rfl | rfl <;>
    simp [arfT2, t2Pairing, z2Spin, show (1 : ZMod 2) + 1 = 0 by decide] <;> norm_num

/-- **Exact Bosonization–Fermionization Inversion:** gauging fermion parity `(-1)^F` on `Z_Maj`
recovers the exact twisted 2D Ising partition function `Z_Ising_H1` for every `Lx, Ly, β, B`. -/
theorem bosonization_fermionization_inv (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (β : ℝ) (B : H1T2) :
    Z_Ising_H1 Lx Ly β B =
      (1 / 2 : ℝ) * ∑ s : SpinT2, z2Spin (arfT2 (B + s) + arfT2 s) * Z_Maj Lx Ly β s := by
  unfold Z_Maj
  simp_rw [mul_left_comm (z2Spin _) (1 / 2 : ℝ), ← Finset.mul_sum]
  have hswap : (∑ s : SpinT2, z2Spin (arfT2 (B + s) + arfT2 s) *
      ∑ A : SpinT2, z2Spin (arfT2 (A + s) + arfT2 s) * Z_Ising_H1 Lx Ly β A) =
    ∑ A : SpinT2, (∑ s : SpinT2, z2Spin (arfT2 (B + s) + arfT2 s) *
        z2Spin (arfT2 (A + s) + arfT2 s)) * Z_Ising_H1 Lx Ly β A := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ => by ring
  rw [hswap]
  simp_rw [arf_kernel_orthog]
  rw [Finset.sum_eq_single B]
  · simp; ring
  · intro A _ hAB; simp [hAB]
  · intro h; exact absurd (Finset.mem_univ B) h

/-- **Exact Karch–Tong–Turner / Gaiotto–Kapustin Arf-Stacking Duality:**
under Kramers–Wannier duality `β ↔ dualBeta β`, the fermionized Majorana theory stacks with the
invertible Arf SPT phase `(-1)^{Arf(s)}` identically for every `Lx, Ly ≥ 1`, `β > 0`, and `s : SpinT2`. -/
theorem kramers_wannier_eq_arf_stacking (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly]
    {β : ℝ} (hβ : 0 < β) (s : SpinT2) :
    z2Spin (arfT2 s) * Z_Maj Lx Ly β s =
      (Real.sinh (2 * β)) ^ (Lx * Ly) * Z_Maj Lx Ly (dualBeta β) s := by
  unfold Z_Maj
  have hrhs : (Real.sinh (2 * β)) ^ (Lx * Ly) *
      ((1 / 2 : ℝ) * ∑ A : SpinT2, z2Spin (arfT2 (A + s) + arfT2 s) * Z_Ising_H1 Lx Ly (dualBeta β) A) =
      (1 / 2 : ℝ) * ∑ A : SpinT2, z2Spin (arfT2 (A + s) + arfT2 s) *
        ((Real.sinh (2 * β)) ^ (Lx * Ly) * Z_Ising_H1 Lx Ly (dualBeta β) A) := by
    rw [mul_left_comm, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hrhs]
  simp_rw [← kramers_wannier_2d_torus_duality Lx Ly hβ]
  simp_rw [mul_left_comm (z2Spin (arfT2 _ + _)) (1 / 2 : ℝ), ← Finset.mul_sum]
  have hswap : (∑ A : SpinT2, z2Spin (arfT2 (A + s) + arfT2 s) *
      ∑ B : SpinT2, z2Spin (t2Pairing B A) * Z_Ising_H1 Lx Ly β B) =
    ∑ B : SpinT2, (∑ A : SpinT2, z2Spin (arfT2 (A + s) + arfT2 s) *
        z2Spin (t2Pairing A B)) * Z_Ising_H1 Lx Ly β B := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun B _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun A _ => by rw [t2Pairing_symm B A]; ring
  rw [hswap]
  simp_rw [arf_kernel_fourier]
  have hfactor : (∑ B : SpinT2, 2 * z2Spin (arfT2 s) * z2Spin (arfT2 (B + s) + arfT2 s) *
      Z_Ising_H1 Lx Ly β B) =
    2 * z2Spin (arfT2 s) * ∑ B : SpinT2, z2Spin (arfT2 (B + s) + arfT2 s) * Z_Ising_H1 Lx Ly β B := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
  rw [hfactor]; ring

/-! ### 3. Critical Majorana Zero-Mode Vanishing & Exact Sum Rule -/

/-- Explicit Ramond–Ramond expansion:
`Z_Maj β (0, 0) = (1 / 2) * (Z_{00} - Z_{10} - Z_{01} - Z_{11})`. -/
lemma Z_Maj_odd_spin_eq (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (β : ℝ) :
    Z_Maj Lx Ly β (0, 0) =
      (1 / 2 : ℝ) * (Z_Ising_H1 Lx Ly β (0, 0) - Z_Ising_H1 Lx Ly β (1, 0) -
        Z_Ising_H1 Lx Ly β (0, 1) - Z_Ising_H1 Lx Ly β (1, 1)) := by
  unfold Z_Maj; rw [sum_spinT2]
  have h00 : arfT2 ((0, 0) + (0, 0)) + arfT2 (0, 0) = 0 := by decide
  have h01 : arfT2 ((0, 1) + (0, 0)) + arfT2 (0, 0) = 1 := by decide
  have h10 : arfT2 ((1, 0) + (0, 0)) + arfT2 (0, 0) = 1 := by decide
  have h11 : arfT2 ((1, 1) + (0, 0)) + arfT2 (0, 0) = 1 := by decide
  rw [h00, h01, h10, h11, z2Spin_zero, z2Spin_one]; ring

/-- **Exact Critical Majorana Zero-Mode Vanishing:**
on EVERY periodic 2-torus `T²(Lx, Ly)`, the Ramond–Ramond Majorana partition function vanishes
identically at `β = betaCrit = (1/2) log(1 + √2)`. -/
theorem Z_Maj_critical_odd_spin_eq_zero (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    Z_Maj Lx Ly betaCrit (0, 0) = 0 := by
  have h := kramers_wannier_eq_arf_stacking Lx Ly betaCrit_pos (0, 0)
  rw [arfT2_00, z2Spin_one, sinh_two_mul_betaCrit, one_pow, one_mul, dualBeta_betaCrit] at h
  linarith

/-- Equivalent exact Ising sum rule at the critical point `β_c`:
`Z_{00}(β_c) = Z_{10}(β_c) + Z_{01}(β_c) + Z_{11}(β_c)` for EVERY `Lx, Ly ≥ 1`. -/
theorem Z_Ising_critical_sum_rule (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    Z_Ising_H1 Lx Ly betaCrit (0, 0) =
      Z_Ising_H1 Lx Ly betaCrit (1, 0) + Z_Ising_H1 Lx Ly betaCrit (0, 1) +
        Z_Ising_H1 Lx Ly betaCrit (1, 1) := by
  have h := Z_Maj_critical_odd_spin_eq_zero Lx Ly
  rw [Z_Maj_odd_spin_eq] at h; linarith

/-- General Kramers–Wannier sign flip of the odd-spin Majorana partition function for all `Lx, Ly, β > 0`. -/
theorem Z_Maj_odd_spin_duality_sign (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] {β : ℝ} (hβ : 0 < β) :
    Z_Maj Lx Ly β (0, 0) =
      -((Real.sinh (2 * β)) ^ (Lx * Ly) * Z_Maj Lx Ly (dualBeta β) (0, 0)) := by
  have h := kramers_wannier_eq_arf_stacking Lx Ly hβ (0, 0)
  rw [arfT2_00, z2Spin_one] at h; linarith

/-! ### 4. Exact Closed-Form Evaluation on `T²(2, 2)` and Phase Sign Dichotomy -/

private noncomputable def pairWeight (β : ℝ) (u t : ZMod 2) : ℝ :=
  Real.exp (β * z2Spin u) * Real.exp (β * z2Spin (u + t))

private lemma pairWeight_one (β : ℝ) (u : ZMod 2) : pairWeight β u 1 = 1 := by
  unfold pairWeight; rcases z2_cases u with rfl | rfl
  · simp [z2Spin_zero, z2Spin_one, ← Real.exp_add]
  · simp [show (1 : ZMod 2) + 1 = 0 by decide, z2Spin_zero, z2Spin_one, ← Real.exp_add]

private lemma pairWeight_zero (β : ℝ) (u : ZMod 2) :
    pairWeight β u 0 = Real.exp (2 * β * z2Spin u) := by
  unfold pairWeight; rw [add_zero, ← Real.exp_add]; congr 1; ring

private def eC0_2x2 : C0 2 2 ≃ (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) where
  toFun σ := ((σ (0, 0), σ (1, 0)), (σ (0, 1), σ (1, 1)))
  invFun p v := match v with
    | (0, 0) => p.1.1 | (1, 0) => p.1.2 | (0, 1) => p.2.1 | (1, 1) => p.2.2
  left_inv σ := by
    ext ⟨x, y⟩; rcases z2_cases x with rfl | rfl <;> rcases z2_cases y with rfl | rfl <;> rfl
  right_inv p := by rcases p with ⟨⟨a, b⟩, ⟨c, d⟩⟩; rfl

private lemma Z_Ising_H1_2x2_expand (β : ℝ) (p q : ZMod 2) :
    Z_Ising_H1 2 2 β (p, q) =
      ∑ s00 : ZMod 2, ∑ s10 : ZMod 2, ∑ s01 : ZMod 2, ∑ s11 : ZMod 2,
        pairWeight β (s00 + s10) p * pairWeight β (s01 + s11) p *
          pairWeight β (s00 + s01) q * pairWeight β (s10 + s11) q := by
  rw [Z_Ising_H1_eq_canon]; unfold Z_Ising
  rw [← eC0_2x2.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s00 _ => Finset.sum_congr rfl fun s10 _ =>
    Finset.sum_congr rfl fun s01 _ => Finset.sum_congr rfl fun s11 _ => ?_
  rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
  simp only [z2_univ_eq, Finset.prod_pair (by decide : (0 : ZMod 2) ≠ 1), Fin.prod_univ_two]
  change (Real.exp (β * z2Spin ((s10 + s00) + (if (0 : ZMod 2) = -1 then p else 0))) *
      Real.exp (β * z2Spin ((s01 + s00) + (if (0 : ZMod 2) = -1 then q else 0)))) *
    (Real.exp (β * z2Spin ((s11 + s01) + (if (0 : ZMod 2) = -1 then p else 0))) *
      Real.exp (β * z2Spin ((s00 + s01) + (if (1 : ZMod 2) = -1 then q else 0)))) *
    ((Real.exp (β * z2Spin ((s00 + s10) + (if (1 : ZMod 2) = -1 then p else 0))) *
      Real.exp (β * z2Spin ((s11 + s10) + (if (0 : ZMod 2) = -1 then q else 0)))) *
    (Real.exp (β * z2Spin ((s01 + s11) + (if (1 : ZMod 2) = -1 then p else 0))) *
      Real.exp (β * z2Spin ((s10 + s11) + (if (1 : ZMod 2) = -1 then q else 0))))) = _
  have hneg1 : (-1 : ZMod 2) = 1 := by decide
  have h0ne1 : (0 : ZMod 2) ≠ 1 := by decide
  simp only [hneg1, h0ne1, ↓reduceIte, add_zero, pairWeight]
  rw [add_comm s10 s00, add_comm s11 s01, add_comm s01 s00, add_comm s11 s10]; ring

private lemma sum_z2_pair_exp (β : ℝ) :
    (∑ a : ZMod 2, ∑ b : ZMod 2, Real.exp (2 * β * z2Spin (a + b))) = 4 * Real.cosh (2 * β) := by
  simp only [z2_univ_eq, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1),
    zero_add, add_zero, show (1 : ZMod 2) + 1 = 0 by decide, z2Spin_zero, z2Spin_one,
    Real.cosh_eq, mul_one, mul_neg]
  ring

theorem Z_Ising_H1_2x2_11 (β : ℝ) : Z_Ising_H1 2 2 β (1, 1) = 16 := by
  rw [Z_Ising_H1_2x2_expand]
  simp [pairWeight_one, ZMod.card]; norm_num

theorem Z_Ising_H1_2x2_10 (β : ℝ) :
    Z_Ising_H1 2 2 β (1, 0) = 16 * (Real.sinh (2 * β)) ^ 2 + 16 := by
  rw [Z_Ising_H1_2x2_expand]
  simp only [pairWeight_one, pairWeight_zero, one_mul]
  have hfact : (∑ s00 : ZMod 2, ∑ s10 : ZMod 2, ∑ s01 : ZMod 2, ∑ s11 : ZMod 2,
        Real.exp (2 * β * z2Spin (s00 + s01)) * Real.exp (2 * β * z2Spin (s10 + s11))) =
      (∑ s00 : ZMod 2, ∑ s01 : ZMod 2, Real.exp (2 * β * z2Spin (s00 + s01))) *
      (∑ s10 : ZMod 2, ∑ s11 : ZMod 2, Real.exp (2 * β * z2Spin (s10 + s11))) := by
    have hswap : (∑ s00 : ZMod 2, ∑ s10 : ZMod 2, ∑ s01 : ZMod 2, ∑ s11 : ZMod 2,
          Real.exp (2 * β * z2Spin (s00 + s01)) * Real.exp (2 * β * z2Spin (s10 + s11))) =
        ∑ s00 : ZMod 2, ∑ s01 : ZMod 2, ∑ s10 : ZMod 2, ∑ s11 : ZMod 2,
          Real.exp (2 * β * z2Spin (s00 + s01)) * Real.exp (2 * β * z2Spin (s10 + s11)) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap]; simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hfact, sum_z2_pair_exp]
  have hcs := Real.cosh_sq_sub_sinh_sq (2 * β)
  nlinarith

theorem Z_Ising_H1_2x2_01 (β : ℝ) :
    Z_Ising_H1 2 2 β (0, 1) = 16 * (Real.sinh (2 * β)) ^ 2 + 16 := by
  rw [Z_Ising_H1_2x2_expand]
  simp only [pairWeight_one, pairWeight_zero, mul_one]
  have hfact : (∑ s00 : ZMod 2, ∑ s10 : ZMod 2, ∑ s01 : ZMod 2, ∑ s11 : ZMod 2,
        Real.exp (2 * β * z2Spin (s00 + s10)) * Real.exp (2 * β * z2Spin (s01 + s11))) =
      (∑ s00 : ZMod 2, ∑ s10 : ZMod 2, Real.exp (2 * β * z2Spin (s00 + s10))) *
      (∑ s01 : ZMod 2, ∑ s11 : ZMod 2, Real.exp (2 * β * z2Spin (s01 + s11))) := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [hfact, sum_z2_pair_exp]
  have hcs := Real.cosh_sq_sub_sinh_sq (2 * β)
  nlinarith

theorem Z_Ising_H1_2x2_00 (β : ℝ) :
    Z_Ising_H1 2 2 β (0, 0) = 32 * (Real.sinh (2 * β)) ^ 4 + 32 * (Real.sinh (2 * β)) ^ 2 + 16 := by
  rw [Z_Ising_H1_2x2_expand]
  simp only [pairWeight_zero, z2_univ_eq, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1),
    zero_add, add_zero, show (1 : ZMod 2) + 1 = 0 by decide, z2Spin_zero, z2Spin_one,
    mul_one, mul_neg]
  set E := Real.exp (2 * β)
  set Ei := Real.exp (-(2 * β))
  have hprod : E * Ei = 1 := by rw [← Real.exp_add]; simp
  have hsinh : Real.sinh (2 * β) = (E - Ei) / 2 := Real.sinh_eq (2 * β)
  rw [hsinh]
  linear_combination (8 * E ^ 2 + 8 * Ei ^ 2 + 16) * hprod

/-- Exact closed form of the Ramond–Ramond Majorana partition function on `T²(2, 2)`:
`Z_Maj 2 2 β (0, 0) = 16 * ((sinh (2β))^4 - 1)`. -/
theorem Z_Maj_2x2_odd (β : ℝ) :
    Z_Maj 2 2 β (0, 0) = 16 * ((Real.sinh (2 * β)) ^ 4 - 1) := by
  rw [Z_Maj_odd_spin_eq, Z_Ising_H1_2x2_00, Z_Ising_H1_2x2_10, Z_Ising_H1_2x2_01, Z_Ising_H1_2x2_11]
  ring

/-- All three even spin structures have strictly positive Majorana partition functions on `T²(2, 2)`. -/
theorem Z_Maj_2x2_even_pos (β : ℝ) :
    0 < Z_Maj 2 2 β (1, 0) ∧ 0 < Z_Maj 2 2 β (0, 1) ∧ 0 < Z_Maj 2 2 β (1, 1) := by
  have h10 : Z_Maj 2 2 β (1, 0) = 16 * ((Real.sinh (2 * β)) ^ 4 + (Real.sinh (2 * β)) ^ 2 + 1) := by
    unfold Z_Maj; rw [sum_spinT2]
    have a00 : arfT2 ((0, 0) + (1, 0)) + arfT2 (1, 0) = 0 := by decide
    have a01 : arfT2 ((0, 1) + (1, 0)) + arfT2 (1, 0) = 0 := by decide
    have a10 : arfT2 ((1, 0) + (1, 0)) + arfT2 (1, 0) = 1 := by decide
    have a11 : arfT2 ((1, 1) + (1, 0)) + arfT2 (1, 0) = 0 := by decide
    rw [a00, a01, a10, a11, z2Spin_zero, z2Spin_one,
      Z_Ising_H1_2x2_00, Z_Ising_H1_2x2_10, Z_Ising_H1_2x2_01, Z_Ising_H1_2x2_11]; ring
  have h01 : Z_Maj 2 2 β (0, 1) = 16 * ((Real.sinh (2 * β)) ^ 4 + (Real.sinh (2 * β)) ^ 2 + 1) := by
    unfold Z_Maj; rw [sum_spinT2]
    have a00 : arfT2 ((0, 0) + (0, 1)) + arfT2 (0, 1) = 0 := by decide
    have a01 : arfT2 ((0, 1) + (0, 1)) + arfT2 (0, 1) = 1 := by decide
    have a10 : arfT2 ((1, 0) + (0, 1)) + arfT2 (0, 1) = 0 := by decide
    have a11 : arfT2 ((1, 1) + (0, 1)) + arfT2 (0, 1) = 0 := by decide
    rw [a00, a01, a10, a11, z2Spin_zero, z2Spin_one,
      Z_Ising_H1_2x2_00, Z_Ising_H1_2x2_10, Z_Ising_H1_2x2_01, Z_Ising_H1_2x2_11]; ring
  have h11 : Z_Maj 2 2 β (1, 1) = 16 * ((Real.sinh (2 * β)) ^ 2 + 1) ^ 2 := by
    unfold Z_Maj; rw [sum_spinT2]
    have a00 : arfT2 ((0, 0) + (1, 1)) + arfT2 (1, 1) = 0 := by decide
    have a01 : arfT2 ((0, 1) + (1, 1)) + arfT2 (1, 1) = 0 := by decide
    have a10 : arfT2 ((1, 0) + (1, 1)) + arfT2 (1, 1) = 0 := by decide
    have a11 : arfT2 ((1, 1) + (1, 1)) + arfT2 (1, 1) = 1 := by decide
    rw [a00, a01, a10, a11, z2Spin_zero, z2Spin_one,
      Z_Ising_H1_2x2_00, Z_Ising_H1_2x2_10, Z_Ising_H1_2x2_01, Z_Ising_H1_2x2_11]; ring
  rw [h10, h01, h11]; refine ⟨by positivity, by positivity, by positivity⟩

private lemma sinh_strictMono {a b : ℝ} (h : a < b) : Real.sinh a < Real.sinh b := by
  rw [Real.sinh_eq, Real.sinh_eq]
  have h1 := Real.exp_lt_exp.mpr h
  have h2 := Real.exp_lt_exp.mpr (show -b < -a by linarith)
  linarith

/-- **Exact High-Temperature vs. Low-Temperature Phase Diagnosis by `Z_Maj(β, RR)` Sign:**
1. On EVERY `T²(Lx, Ly)`, `Z_Maj(β, (0, 0))` flips sign under `β ↔ dualBeta β`.
2. On `T²(2, 2)`, `Z_Maj 2 2 β (0, 0) = 16 * ((sinh(2β))^4 - 1)` is strictly negative in the
   disordered trivial phase (`0 < β < β_c`), vanishes uniquely at `β = β_c`, and is strictly
   positive in the ordered Kitaev topological phase (`β > β_c`). -/
theorem Z_Maj_odd_spin_sign_dichotomy :
    (∀ (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (β : ℝ), 0 < β →
      Z_Maj Lx Ly β (0, 0) = -((Real.sinh (2 * β)) ^ (Lx * Ly) * Z_Maj Lx Ly (dualBeta β) (0, 0))) ∧
    (∀ β : ℝ, 0 < β → β < betaCrit → Z_Maj 2 2 β (0, 0) < 0) ∧
    Z_Maj 2 2 betaCrit (0, 0) = 0 ∧
    (∀ β : ℝ, betaCrit < β → 0 < Z_Maj 2 2 β (0, 0)) ∧
    (∀ β : ℝ, 0 < β → (Z_Maj 2 2 β (0, 0) = 0 ↔ β = betaCrit)) := by
  refine ⟨fun Lx Ly _ _ β hβ => Z_Maj_odd_spin_duality_sign Lx Ly hβ, ?_,
    Z_Maj_critical_odd_spin_eq_zero 2 2, ?_, ?_⟩
  · intro β hβ hlt
    rw [Z_Maj_2x2_odd]
    have hs0 : 0 < Real.sinh (2 * β) := by
      rw [← Real.sinh_zero]; exact sinh_strictMono (by linarith)
    have hs1 : Real.sinh (2 * β) < 1 := by
      rw [← sinh_two_mul_betaCrit]; exact sinh_strictMono (by linarith)
    have hpow : (Real.sinh (2 * β)) ^ 4 < 1 := pow_lt_one₀ (le_of_lt hs0) hs1 (by norm_num)
    linarith
  · intro β hgt
    rw [Z_Maj_2x2_odd]
    have hs1 : 1 < Real.sinh (2 * β) := by
      rw [← sinh_two_mul_betaCrit]; exact sinh_strictMono (by linarith)
    have hpow : 1 < (Real.sinh (2 * β)) ^ 4 := one_lt_pow₀ hs1 (by norm_num)
    linarith
  · intro β hβ; constructor
    · intro hz
      rcases lt_trichotomy β betaCrit with hlt | rfl | hgt
      · exfalso; rw [Z_Maj_2x2_odd] at hz
        have hs0 : 0 < Real.sinh (2 * β) := by rw [← Real.sinh_zero]; exact sinh_strictMono (by linarith)
        have hs1 : Real.sinh (2 * β) < 1 := by rw [← sinh_two_mul_betaCrit]; exact sinh_strictMono (by linarith)
        have hpow : (Real.sinh (2 * β)) ^ 4 < 1 := pow_lt_one₀ (le_of_lt hs0) hs1 (by norm_num)
        linarith
      · rfl
      · exfalso; rw [Z_Maj_2x2_odd] at hz
        have hs1 : 1 < Real.sinh (2 * β) := by rw [← sinh_two_mul_betaCrit]; exact sinh_strictMono (by linarith)
        have hpow : 1 < (Real.sinh (2 * β)) ^ 4 := one_lt_pow₀ hs1 (by norm_num)
        linarith
    · rintro rfl; exact Z_Maj_critical_odd_spin_eq_zero 2 2

/-! ### 5. Concrete `T²(2, 2)` Sanity Check and Master Summary Theorem -/

/-- Concrete `T²(2, 2)` sanity check: Betti numbers `(1, 2, 1)`, `|H¹| = 4`, positive Ising
partition functions, exact critical Majorana zero-mode vanishing, positive even-spin sectors,
and exact genus-1 Arf match to `ArfBrownKervaire.arfInv`. -/
theorem sanity_T2_2x2 :
    Fintype.card (V2 2 2) = 4 ∧ Fintype.card (E2 2 2) = 8 ∧ Fintype.card (P2 2 2) = 4 ∧
    Fintype.card (H1Quot 2 2) = 4 ∧
    Z_Ising_H1 2 2 betaCrit (0, 0) = 80 ∧ Z_Ising_H1 2 2 betaCrit (1, 0) = 32 ∧
    Z_Ising_H1 2 2 betaCrit (0, 1) = 32 ∧ Z_Ising_H1 2 2 betaCrit (1, 1) = 16 ∧
    Z_Maj 2 2 betaCrit (0, 0) = 0 ∧
    (0 < Z_Maj 2 2 betaCrit (1, 0) ∧ 0 < Z_Maj 2 2 betaCrit (0, 1) ∧ 0 < Z_Maj 2 2 betaCrit (1, 1)) ∧
    (∀ s : SpinT2, arfT2 s = ArfBrownKervaire.arfInv (spinT2ToSympQuad s)) := by
  refine ⟨by rw [card_V2], by rw [card_E2], by rw [card_P2], card_H1Quot 2 2, ?_, ?_, ?_, ?_,
    Z_Maj_critical_odd_spin_eq_zero 2 2, Z_Maj_2x2_even_pos betaCrit, arfT2_eq_arfBrownKervaire⟩
  · rw [Z_Ising_H1_2x2_00, sinh_two_mul_betaCrit]; norm_num
  · rw [Z_Ising_H1_2x2_10, sinh_two_mul_betaCrit]; norm_num
  · rw [Z_Ising_H1_2x2_01, sinh_two_mul_betaCrit]; norm_num
  · exact Z_Ising_H1_2x2_11 betaCrit

/-- **Master Summary Theorem (`ising_2d_kw_arf_fermionization_master`):**
for EVERY periodic 2-torus `T²(Lx, Ly)` with `2 ≤ Lx`, `2 ≤ Ly`:
1. Exact `ℤ₂` Betti numbers `(b₀, b₁, b₂) = (1, 2, 1)`, `|H¹| = 4`, Euler characteristic `0`,
   and nondegenerate symplectic Poincaré intersection pairing `t2Pairing`.
2. Exact 2D Kramers–Wannier 0-form gauging self-duality for all `β > 0` and critical eigenvalue-`1`
   self-duality at `β_c = (1/2) log(1 + √2)`.
3. Exact Gaiotto–Kapustin bosonization–fermionization inversion and Karch–Tong–Turner Arf-stacking
   duality `(-1)^{Arf(s)} Z_Maj(β, s) = (sinh 2β)^{Lx Ly} Z_Maj(β*, s)`.
4. Exact critical Majorana zero-mode vanishing `Z_Maj(β_c, (0, 0)) = 0` and critical Ising sum rule.
5. Exact bridge `arfT2 = ArfBrownKervaire.arfInv` and `T²(2, 2)` phase-sign dichotomy. -/
theorem ising_2d_kw_arf_fermionization_master (Lx Ly : ℕ) (hLx : 2 ≤ Lx) (hLy : 2 ≤ Ly) :
    letI : NeZero Lx := neZero_of_two_le_nat hLx
    letI : NeZero Ly := neZero_of_two_le_nat hLy
    (Module.finrank (ZMod 2) (H0T2 Lx Ly) = 1 ∧ Module.finrank (ZMod 2) (H1Quot Lx Ly) = 2 ∧
     Module.finrank (ZMod 2) (H2T2 Lx Ly) = 1 ∧ Fintype.card (H1Quot Lx Ly) = 4 ∧
     (∀ a : H1T2, (∀ b : H1T2, t2Pairing a b = 0) → a = 0)) ∧
    (∀ β : ℝ, 0 < β → ∀ B : H1T2,
      (1 / 2 : ℝ) * ∑ A : H1T2, z2Spin (t2Pairing A B) * Z_Ising_H1 Lx Ly β A =
        (Real.sinh (2 * β)) ^ (Lx * Ly) * Z_Ising_H1 Lx Ly (dualBeta β) B) ∧
    (∀ B : H1T2,
      (1 / 2 : ℝ) * ∑ A : H1T2, z2Spin (t2Pairing A B) * Z_Ising_H1 Lx Ly betaCrit A =
        Z_Ising_H1 Lx Ly betaCrit B) ∧
    (∀ β : ℝ, ∀ B : H1T2,
      Z_Ising_H1 Lx Ly β B =
        (1 / 2 : ℝ) * ∑ s : SpinT2, z2Spin (arfT2 (B + s) + arfT2 s) * Z_Maj Lx Ly β s) ∧
    (∀ β : ℝ, 0 < β → ∀ s : SpinT2,
      z2Spin (arfT2 s) * Z_Maj Lx Ly β s =
        (Real.sinh (2 * β)) ^ (Lx * Ly) * Z_Maj Lx Ly (dualBeta β) s) ∧
    (Z_Maj Lx Ly betaCrit (0, 0) = 0 ∧
      Z_Ising_H1 Lx Ly betaCrit (0, 0) =
        Z_Ising_H1 Lx Ly betaCrit (1, 0) + Z_Ising_H1 Lx Ly betaCrit (0, 1) +
          Z_Ising_H1 Lx Ly betaCrit (1, 1)) ∧
    (∀ s : SpinT2, arfT2 s = ArfBrownKervaire.arfInv (spinT2ToSympQuad s)) ∧
    ((∀ β : ℝ, 0 < β → β < betaCrit → Z_Maj 2 2 β (0, 0) < 0) ∧
     (∀ β : ℝ, betaCrit < β → 0 < Z_Maj 2 2 β (0, 0))) := by
  let _ : NeZero Lx := neZero_of_two_le_nat hLx
  let _ : NeZero Ly := neZero_of_two_le_nat hLy
  have hb := betti_T2 Lx Ly
  have hd := Z_Maj_odd_spin_sign_dichotomy
  exact ⟨⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, fun _ ha => t2Pairing_nondegenerate ha⟩,
    fun _ hβ B => kramers_wannier_2d_torus_duality Lx Ly hβ B,
    fun B => kramers_wannier_2d_self_dual_critical Lx Ly B,
    fun β B => bosonization_fermionization_inv Lx Ly β B,
    fun _ hβ s => kramers_wannier_eq_arf_stacking Lx Ly hβ s,
    ⟨Z_Maj_critical_odd_spin_eq_zero Lx Ly, Z_Ising_critical_sum_rule Lx Ly⟩,
    arfT2_eq_arfBrownKervaire,
    ⟨hd.2.1, hd.2.2.2.1⟩⟩

end EverythingIsALie.LatticeGauge.Ising2DDuality
