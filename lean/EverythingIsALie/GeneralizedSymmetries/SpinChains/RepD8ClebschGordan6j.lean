/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.GeneralizedSymmetries.SpinChains.RepD8TamYamBridge

/-!
# Explicit `D₈`-Equivariant Clebsch–Gordan Intertwiners & Exact 6j Recoupling

Completes the non-invertible symmetry bridge **`Rep(D₈) ≃ TY(ℤ₂ × ℤ₂, χ_off, +1)`** by
constructing explicit `D₈`-equivariant Clebsch–Gordan intertwiners for all fusion channels
of the five irreducible real representations of `D₈ = DihedralGroup 4` (`1, a, b, ab, ρ`)
and verifying all eight associator / 6j recoupling identities directly from the concrete
`D₈` matrices—matching `tyFSymbol chiOff 1` with zero gauge mismatch:

- `cgCocycle u v : ℝ` (`V_u ⊗ V_v → V_{u + v}`),
- `cgMat u : Matrix (Fin 2) (Fin 2) ℝ` (`V_u ⊗ V_ρ → V_ρ`),
- `(cgMat u)ᵀ : Matrix (Fin 2) (Fin 2) ℝ` (`V_ρ ⊗ V_u → V_ρ`),
- `cgBilin u : (Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ` (`V_ρ ⊗ V_ρ → V_u`).

In particular, `cg_recoupling_6j` and `cg_recoupling_coeff_eq_tyFSymbol` establish the
nontrivial `ρ ⊗ ρ ⊗ ρ → ρ` 6j recoupling matrix `F^{ρ,ρ,ρ}_{ρ; u,v} = (+1/2) · χ_off(u, v)`
directly from the concrete `D₈` matrices, proving both `χ = χ_off` and the Frobenius–Schur
indicator `ε = +1` (separating `Rep(D₈)` from `Rep(Q₈)`).
-/

namespace EverythingIsALie.GeneralizedSymmetries.RepD8

open EverythingIsALie.Gauge Matrix

/-! ### 1. Explicit `D₈`-Equivariant Clebsch–Gordan Intertwiners -/

/-- Orthogonal Clebsch–Gordan intertwiner matrix `M_u ∈ O(2)` for `V_u ⊗ V_ρ → V_ρ`
(with `(M_u)ᵀ` realizing `V_ρ ⊗ V_u → V_ρ` and `(x, y) ↦ xᵀ M_u y` realizing `V_ρ ⊗ V_ρ → V_u`). -/
def cgMat (u : ZMod 2 × ZMod 2) : Matrix (Fin 2) (Fin 2) ℝ :=
  if u.1 = 0 then (if u.2 = 0 then 1 else rotMat)
  else (if u.2 = 0 then reflMat else !![0, 1; 1, 0])

/-- Normalized 2-cocycle `η(u, v) = (-1)^((u₁ + u₂) v₂) ∈ {±1}` defining the scalar
Clebsch–Gordan intertwiner `V_u ⊗ V_v → V_{u + v}` (`M_u M_v = η(u, v) M_{u + v}`). -/
def cgCocycle (u v : ZMod 2 × ZMod 2) : ℝ := zmod2Sign ((u.1 + u.2) * v.2)

/-- `D₈`-equivariant bilinear Clebsch–Gordan intertwiner `P_u : V_ρ ⊗ V_ρ → V_u`. -/
def cgBilin (u : ZMod 2 × ZMod 2) (x y : Fin 2 → ℝ) : ℝ :=
  dotProduct x ((cgMat u).mulVec y)

/-- Every Clebsch–Gordan matrix `M_u` is orthogonal (`M_uᵀ M_u = I` and `M_u M_uᵀ = I`). -/
theorem cgMat_orthogonal (u : ZMod 2 × ZMod 2) :
    (cgMat u)ᵀ * cgMat u = 1 ∧ cgMat u * (cgMat u)ᵀ = 1 := by
  rcases u with ⟨u1, u2⟩
  rcases zmod2_cases u1 with rfl | rfl <;> rcases zmod2_cases u2 with rfl | rfl
  all_goals
    constructor <;>
    · simp only [cgMat, ite_true, ite_false, one_ne_zero]
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [rotMat, reflMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- `D₈`-equivariance of `cgMat u : V_u ⊗ V_ρ → V_ρ`: `M_u (χ_u(g) ρ(g)) = ρ(g) M_u`. -/
theorem cgMat_equivariant (u : ZMod 2 × ZMod 2) (g : DihedralGroup 4) :
    cgMat u * (char1DHom u g • stdRepD8 g) = stdRepD8 g * cgMat u := by
  rcases stdRepD8_eval_r with ⟨hr0, hr1, hr2, hr3⟩
  rcases stdRepD8_eval_sr with ⟨hs0, hs1, hs2, hs3⟩
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases u with ⟨u1, u2⟩
  rcases zmod2_cases u1 with rfl | rfl <;> rcases zmod2_cases u2 with rfl | rfl <;>
    rcases g with k | k <;> rcases zmod4_cases k with rfl | rfl | rfl | rfl
  all_goals
    simp only [cgMat, hr0, hr1, hr2, hr3, hs0, hs1, hs2, hs3, char1DHom_r, char1DHom_sr,
      parity4_0, parity4_1, parity4_2, parity4_3, h11,
      zmod2Sign_zero, zmod2Sign_one, ite_true, ite_false, one_ne_zero,
      zero_mul, one_mul, add_zero, zero_add]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [rotMat, reflMat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]

private lemma cgMat_transpose_eq (u : ZMod 2 × ZMod 2) :
    (cgMat u)ᵀ = cgMat u ∨ (cgMat u)ᵀ = -cgMat u := by
  rcases u with ⟨u1, u2⟩
  rcases zmod2_cases u1 with rfl | rfl <;> rcases zmod2_cases u2 with rfl | rfl
  · left; ext i j; fin_cases i <;> fin_cases j <;> simp [cgMat]
  · right; ext i j; fin_cases i <;> fin_cases j <;> norm_num [cgMat, rotMat]
  · left; ext i j; fin_cases i <;> fin_cases j <;> norm_num [cgMat, reflMat]
  · left; ext i j; fin_cases i <;> fin_cases j <;> norm_num [cgMat]

/-- `D₈`-equivariance of `(cgMat u)ᵀ : V_ρ ⊗ V_u → V_ρ`. -/
theorem cgMat_transpose_equivariant (u : ZMod 2 × ZMod 2) (g : DihedralGroup 4) :
    (cgMat u)ᵀ * (char1DHom u g • stdRepD8 g) = stdRepD8 g * (cgMat u)ᵀ := by
  rcases cgMat_transpose_eq u with h | h <;> rw [h]
  · exact cgMat_equivariant u g
  · rw [Matrix.neg_mul, Matrix.mul_neg, cgMat_equivariant u g]

private lemma dotProduct_mulVec_left (A B : Matrix (Fin 2) (Fin 2) ℝ) (x y : Fin 2 → ℝ) :
    dotProduct (A.mulVec x) (B.mulVec y) = dotProduct x ((Aᵀ * B).mulVec y) := by
  simp only [dotProduct, mulVec, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]
  ring

/-- `D₈`-equivariance of `cgBilin u : V_ρ ⊗ V_ρ → V_u`:
`P_u(ρ(g) x, ρ(g) y) = χ_u(g) P_u(x, y)`. -/
theorem cgBilin_equivariant (u : ZMod 2 × ZMod 2) (g : DihedralGroup 4) (x y : Fin 2 → ℝ) :
    cgBilin u ((stdRepD8 g).mulVec x) ((stdRepD8 g).mulVec y) =
      char1DHom u g * cgBilin u x y := by
  have heq : (stdRepD8 g)ᵀ * cgMat u * stdRepD8 g = char1DHom u g • cgMat u := by
    have h1 := congrArg ((stdRepD8 g)ᵀ * ·) (cgMat_equivariant u g)
    have h2 : char1DHom u g * char1DHom u g = 1 := by
      rw [← d8Char_some, d8Char_mul_some_some]
      have huu : u + u = 0 := by
        rcases u with ⟨a, b⟩
        rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide
      rw [huu, d8Char_some]
      rcases g with k | k <;> simp [char1DHom_r, char1DHom_sr, zmod2Sign_zero]
    have h' := congrArg (char1DHom u g • ·) h1
    simp only [Matrix.mul_smul, smul_smul, h2, one_smul, ← Matrix.mul_assoc,
      stdRepD8_orthogonal, one_mul] at h'
    simpa [Matrix.mul_assoc] using h'
  unfold cgBilin
  rw [mulVec_mulVec, dotProduct_mulVec_left, ← Matrix.mul_assoc, heq,
    smul_mulVec, dotProduct_smul, smul_eq_mul]

/-! ### 2. All Eight Associator / 6j Recoupling Identities Matching `tyFSymbol chiOff 1` -/

/-- Exact 2-cocycle associativity for `cgCocycle` (`F^{u, v, w}_{u + v + w} = 1`). -/
theorem cgCocycle_assoc (u v w : ZMod 2 × ZMod 2) :
    cgCocycle u v * cgCocycle (u + v) w = cgCocycle v w * cgCocycle u (v + w) := by
  unfold cgCocycle
  rw [← zmod2Sign_add, ← zmod2Sign_add]
  congr 1; simp only [Prod.fst_add, Prod.snd_add]; ring

/-- Exact left-fusion associativity `M_u M_v = η(u, v) M_{u + v}` (`F^{u, v, ρ}_ρ = 1`). -/
theorem cgMat_mul (u v : ZMod 2 × ZMod 2) :
    cgMat u * cgMat v = cgCocycle u v • cgMat (u + v) := by
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
  rcases zmod2_cases u1 with rfl | rfl <;> rcases zmod2_cases u2 with rfl | rfl <;>
    rcases zmod2_cases v1 with rfl | rfl <;> rcases zmod2_cases v2 with rfl | rfl
  all_goals
    simp only [cgMat, cgCocycle, Prod.mk_add_mk, h11, add_zero, zero_add, mul_zero,
      mul_one, one_mul, zmod2Sign_zero, zmod2Sign_one, ite_true, ite_false, one_ne_zero]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [rotMat, reflMat, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two]

/-- Exact right-fusion associativity `(M_v)ᵀ (M_u)ᵀ = η(u, v) (M_{u + v})ᵀ` (`F^{ρ, u, v}_ρ = 1`). -/
theorem cgMat_transpose_mul (u v : ZMod 2 × ZMod 2) :
    (cgMat v)ᵀ * (cgMat u)ᵀ = cgCocycle u v • (cgMat (u + v))ᵀ := by
  rw [← Matrix.transpose_mul, cgMat_mul, Matrix.transpose_smul]

private lemma z2x2_add_self (u : ZMod 2 × ZMod 2) : u + u = 0 := by
  rcases u with ⟨a, b⟩
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide

private lemma cgCocycle_sq (u v : ZMod 2 × ZMod 2) : cgCocycle u v * cgCocycle u v = 1 := by
  unfold cgCocycle
  rcases zmod2_cases ((u.1 + u.2) * v.2) with h | h <;> rw [h] <;>
    norm_num [zmod2Sign_zero, zmod2Sign_one]

/-- Exact `(u ⊗ ρ) ⊗ ρ → v` associativity (`F^{u, ρ, ρ}_v = 1`):
`P_v(M_u x, y) = η(u, u + v) · P_{u + v}(x, y)`. -/
theorem cgBilin_left_cgMat (u v : ZMod 2 × ZMod 2) (x y : Fin 2 → ℝ) :
    cgBilin v ((cgMat u).mulVec x) y = cgCocycle u (u + v) * cgBilin (u + v) x y := by
  have hmat : (cgMat u)ᵀ * cgMat v = cgCocycle u (u + v) • cgMat (u + v) := by
    have h1 := congrArg ((cgMat u)ᵀ * ·) (cgMat_mul u (u + v))
    rw [← Matrix.mul_assoc, (cgMat_orthogonal u).1, one_mul, ← add_assoc, z2x2_add_self,
      zero_add, Matrix.mul_smul] at h1
    have h2 := congrArg (cgCocycle u (u + v) • ·) h1.symm
    simpa [smul_smul, cgCocycle_sq] using h2
  unfold cgBilin
  rw [dotProduct_mulVec_left, hmat, smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- Exact `(ρ ⊗ ρ) ⊗ v → u` associativity (`F^{ρ, ρ, v}_u = 1`):
`η(u + v, v) · P_{u + v}(x, y) = P_u(x, M_vᵀ y)`. -/
theorem cgBilin_right_cgMat_transpose (u v : ZMod 2 × ZMod 2) (x y : Fin 2 → ℝ) :
    cgCocycle (u + v) v * cgBilin (u + v) x y = cgBilin u x ((cgMat v)ᵀ.mulVec y) := by
  have hmat : cgMat u * (cgMat v)ᵀ = cgCocycle (u + v) v • cgMat (u + v) := by
    have h1 := congrArg (· * (cgMat v)ᵀ) (cgMat_mul (u + v) v)
    rw [Matrix.mul_assoc, (cgMat_orthogonal v).2, mul_one, add_assoc, z2x2_add_self,
      add_zero, Matrix.smul_mul] at h1
    have h2 := congrArg (cgCocycle (u + v) v • ·) h1.symm
    simpa [smul_smul, cgCocycle_sq] using h2
  unfold cgBilin
  rw [mulVec_mulVec, hmat, smul_mulVec, dotProduct_smul, smul_eq_mul]

private lemma cgMat_comm (u v : ZMod 2 × ZMod 2) :
    cgMat u * cgMat v = zmod2Sign (u.1 * v.2 + u.2 * v.1) • (cgMat v * cgMat u) := by
  rw [cgMat_mul, cgMat_mul, add_comm u v, smul_smul]
  congr 1; unfold cgCocycle; rw [← zmod2Sign_add]; congr 1
  rcases u with ⟨u1, u2⟩; rcases v with ⟨v1, v2⟩
  rcases zmod2_cases u1 with rfl | rfl <;> rcases zmod2_cases u2 with rfl | rfl <;>
    rcases zmod2_cases v1 with rfl | rfl <;> rcases zmod2_cases v2 with rfl | rfl <;> decide

/-- Exact commutation `F^{u, ρ, v}_ρ = χ_off(u, v)` directly from the `D₈` Clebsch–Gordan
matrices: `(M_v)ᵀ M_u = χ_off(u, v) · M_u (M_v)ᵀ`, matching `tyFSymbol chiOff 1`. -/
theorem cgMat_comm_eq_tyFSymbol (u v : ZMod 2 × ZMod 2) :
    (cgMat v)ᵀ * cgMat u = zmod2Sign (u.1 * v.2 + u.2 * v.1) • (cgMat u * (cgMat v)ᵀ) ∧
    ((zmod2Sign (u.1 * v.2 + u.2 * v.1) : ℝ) : ℂ) =
      tyFSymbol chiOff 1 (some u) none (some v) none none none := by
  refine ⟨?_, by simp [tyFSymbol, tyFusionCoeff, chiOff, zmod2Sign_cast_eq_zmodPhase2]⟩
  have hcomm := cgMat_comm v u
  have hsymm : v.1 * u.2 + v.2 * u.1 = u.1 * v.2 + u.2 * v.1 := by ring
  rw [hsymm] at hcomm
  rcases cgMat_transpose_eq v with h | h <;> rw [h]
  · exact hcomm
  · rw [Matrix.neg_mul, Matrix.mul_neg, smul_neg, hcomm]

/-- Exact middle associator `F^{ρ, u, ρ}_v = χ_off(u, v)` directly from the `D₈` bilinear
intertwiners: `P_v(M_uᵀ x, y) = χ_off(u, v) · P_v(x, M_u y)`, matching `tyFSymbol chiOff 1`. -/
theorem cgBilin_middle_eq_tyFSymbol (u v : ZMod 2 × ZMod 2) (x y : Fin 2 → ℝ) :
    cgBilin v ((cgMat u)ᵀ.mulVec x) y =
      zmod2Sign (u.1 * v.2 + u.2 * v.1) * cgBilin v x ((cgMat u).mulVec y) ∧
    ((zmod2Sign (u.1 * v.2 + u.2 * v.1) : ℝ) : ℂ) =
      tyFSymbol chiOff 1 none (some u) none (some v) none none := by
  refine ⟨?_, by simp [tyFSymbol, tyFusionCoeff, chiOff, zmod2Sign_cast_eq_zmodPhase2]⟩
  unfold cgBilin
  rw [dotProduct_mulVec_left, Matrix.transpose_transpose, cgMat_comm,
    mulVec_mulVec, smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- **Exact 6j Recoupling Identity for `ρ ⊗ ρ ⊗ ρ → ρ` in `Rep(D₈)`:**
Directly from the concrete `D₈` Clebsch–Gordan intertwiners, the left-associated tree
`P_u(x, y) • M_u z` expands in the right-associated basis `P_v(y, z) • M_vᵀ x` with exact
6j coefficients `(1 / 2) · χ_off(u, v) = tyFSymbol chiOff 1 none none none none (some u) (some v)`,
proving both `χ = χ_off` and Frobenius–Schur indicator `ε = +1` directly from `Rep(D₈)`. -/
theorem cg_recoupling_6j (u : ZMod 2 × ZMod 2) (x y z : Fin 2 → ℝ) :
    cgBilin u x y • (cgMat u).mulVec z =
      ∑ v : ZMod 2 × ZMod 2,
        ((1 / 2 : ℝ) * zmod2Sign (u.1 * v.2 + u.2 * v.1)) •
          (cgBilin v y z • (cgMat v)ᵀ.mulVec x) := by
  rw [sum_z2x2]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases u with ⟨u1, u2⟩
  rcases zmod2_cases u1 with rfl | rfl <;> rcases zmod2_cases u2 with rfl | rfl
  all_goals
    ext i; rcases hfin2 i with rfl | rfl
    all_goals
      simp only [cgBilin, cgMat, dotProduct, mulVec, Fin.sum_univ_two, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul, h11, add_zero, zero_add, mul_zero, zero_mul, mul_one, one_mul,
        zmod2Sign_zero, zmod2Sign_one, ite_true, ite_false, one_ne_zero, zero_ne_one,
        rotMat, reflMat, Matrix.transpose_apply, Matrix.one_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring

/-- The concrete `D₈` 6j recoupling coefficient `(1 / 2) · (-1)^(u₁ v₂ + u₂ v₁)` equals
`tyFSymbol chiOff 1 none none none none (some u) (some v)` for every `u, v ∈ ℤ₂ × ℤ₂`. -/
theorem cg_recoupling_coeff_eq_tyFSymbol (u v : ZMod 2 × ZMod 2) :
    (((1 / 2 : ℝ) * zmod2Sign (u.1 * v.2 + u.2 * v.1) : ℝ) : ℂ) =
      tyFSymbol chiOff 1 none none none none (some u) (some v) := by
  have hstar : star (chiOff u v) = chiOff u v := by
    unfold chiOff
    rcases zmod2_cases (u.1 * v.2 + u.2 * v.1) with h | h <;> rw [h] <;>
      simp [zmodPhase2_0, zmodPhase2_1]
  have hcard : Fintype.card (ZMod 2 × ZMod 2) = 4 := by decide
  simp only [tyFSymbol, tyFusionCoeff, and_self, ite_true, hcard, hstar]
  rw [show ((4 : ℕ) : ℝ) = 4 by norm_num, real_sqrt_4_cast, chiOff, ← zmod2Sign_cast_eq_zmodPhase2]
  push_cast; ring

/-! ### 3. Master Summary Theorem (`Rep(D₈) ≃ TY(ℤ₂ × ℤ₂, χ_off, +1)`) -/

/-- **Master Bridge Theorem (`Rep(D₈) ≃ TY(ℤ₂ × ℤ₂, χ_off, +1)`):**
Combines the concrete `D₈ = DihedralGroup 4` representations, Schur orthogonality, Burnside
completeness, exact `TY(ℤ₂ × ℤ₂)` character fusion ring, explicit `D₈`-equivariant
Clebsch–Gordan intertwiners and exact 6j recoupling matching `tyFSymbol chiOff 1` on every
channel (proving both `χ = χ_off` and `ε = +1` directly from the concrete `D₈` matrices),
full pentagon coherence for all four `TY(ℤ₂ × ℤ₂)` categories, `Rep(D₈)` vs. `Rep(Q₈)`
Frobenius–Schur separation, anomaly-free `Rep(D₈)` vs. anomalous `TY(ℤ₂)`, and the
hyperbolic Lagrangian classification separating `χ_off` from `χ_diag`. -/
theorem repD8_tamYam_bridge_master :
    Fintype.card (DihedralGroup 4) = 8 ∧
    ((DihedralGroup.r 1 : DihedralGroup 4) * DihedralGroup.sr 0 ≠
      DihedralGroup.sr 0 * DihedralGroup.r 1) ∧
    Function.Injective stdRepD8 ∧
    (∀ x y : TYObj (ZMod 2 × ZMod 2),
      (1 / 8 : ℝ) * ∑ g : DihedralGroup 4, d8Char x g * d8Char y g = if x = y then 1 else 0) ∧
    (∑ x : TYObj (ZMod 2 × ZMod 2), (d8Char x 1) ^ 2 = (Fintype.card (DihedralGroup 4) : ℝ)) ∧
    (∀ x y : TYObj (ZMod 2 × ZMod 2), ∀ g : DihedralGroup 4,
      d8Char x g * d8Char y g =
        ∑ z : TYObj (ZMod 2 × ZMod 2), (tyFusionCoeff x y z : ℝ) * d8Char z g) ∧
    (∀ x : TYObj (ZMod 2 × ZMod 2), d8Char x 1 = tyDim x) ∧
    (∀ u g, cgMat u * (char1DHom u g • stdRepD8 g) = stdRepD8 g * cgMat u) ∧
    (∀ u g x y, cgBilin u ((stdRepD8 g).mulVec x) ((stdRepD8 g).mulVec y) =
      char1DHom u g * cgBilin u x y) ∧
    (∀ u x y z, cgBilin u x y • (cgMat u).mulVec z =
      ∑ v : ZMod 2 × ZMod 2, ((1 / 2 : ℝ) * zmod2Sign (u.1 * v.2 + u.2 * v.1)) •
        (cgBilin v y z • (cgMat v)ᵀ.mulVec x)) ∧
    (∀ u v, (((1 / 2 : ℝ) * zmod2Sign (u.1 * v.2 + u.2 * v.1) : ℝ) : ℂ) =
      tyFSymbol chiOff 1 none none none none (some u) (some v)) ∧
    SatisfiesTYPentagon chiOff 1 ∧
    SatisfiesTYPentagon chiOff (-1) ∧
    SatisfiesTYPentagon chiDiag 1 ∧
    SatisfiesTYPentagon chiDiag (-1) ∧
    (tyFSymbol chiOff 1 none none none none (some 0) (some 0) = 1 / 2 ∧
      tyFSymbol chiOff (-1) none none none none (some 0) (some 0) = -1 / 2 ∧
      tyFSymbol chiOff 1 none none none none (some 0) (some 0) ≠
        tyFSymbol chiOff (-1) none none none none (some 0) (some 0)) ∧
    (1 < tyDim (none : TYObj (ZMod 2 × ZMod 2)) ∧
      ¬ TYObj.IsInvertible (none : TYObj (ZMod 2 × ZMod 2)) ∧
      (∃ n : ℕ, (n : ℝ) = tyDim (none : TYObj (ZMod 2 × ZMod 2))) ∧
      (¬ ∃ n : ℕ, (n : ℝ) = tyDim (none : TYObj (ZMod 2)))) ∧
    ((∀ u : ZMod 2 × ZMod 2, chiOff u u = 1) ∧
      IsLagrangianSubgroup chiOff leftZ2Subgroup ∧
      IsLagrangianSubgroup chiOff rightZ2Subgroup ∧
      leftZ2Subgroup ⊓ rightZ2Subgroup = ⊥ ∧
      leftZ2Subgroup ⊔ rightZ2Subgroup = ⊤ ∧
      chiDiag (1, 0) (1, 0) = -1 ∧
      IsLagrangianSubgroup chiDiag diagZ2Subgroup ∧
      (¬ ∃ L₁ L₂ : AddSubgroup (ZMod 2 × ZMod 2),
        IsIsotropicSubgroup chiDiag L₁ ∧ IsIsotropicSubgroup chiDiag L₂ ∧
        L₁ ⊓ L₂ = ⊥ ∧ L₁ ⊔ L₂ = ⊤) ∧
      (¬ ∃ φ : (ZMod 2 × ZMod 2) ≃+ (ZMod 2 × ZMod 2),
        ∀ u v, chiDiag u v = chiOff (φ u) (φ v))) :=
  ⟨d8_card, d8_nonabelian, stdRepD8_injective, d8Char_orthogonality, d8Char_completeness,
   d8Char_mul, d8Char_one_eq_tyDim,
   cgMat_equivariant, cgBilin_equivariant, cg_recoupling_6j, cg_recoupling_coeff_eq_tyFSymbol,
   repD8_pentagon, repQ8_pentagon, repH8_pentagon, ty_z2x2_chiDiag_pentagon (-1) (Or.inr rfl),
   ⟨repD8_fs_indicator, repQ8_fs_indicator, repD8_ne_repQ8_fs_indicator⟩,
   ⟨repD8_noninvertible.1, repD8_noninvertible.2,
     repD8_vs_tyZ2_anomaly_contrast.1, repD8_vs_tyZ2_anomaly_contrast.2.2⟩,
   ⟨chiOff_alternating, chiOff_hyperbolic_lagrangians.1, chiOff_hyperbolic_lagrangians.2.1,
     chiOff_hyperbolic_lagrangians.2.2.1, chiOff_hyperbolic_lagrangians.2.2.2,
     chiDiag_not_alternating.1, chiDiag_diag_lagrangian, chiDiag_no_hyperbolic_splitting,
     chiOff_not_equiv_chiDiag⟩⟩

end EverythingIsALie.GeneralizedSymmetries.RepD8
