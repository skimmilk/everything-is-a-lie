/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Lie.Anomalies.SLnIsKillingAndAnomalyContrast
import EverythingIsALie.Lie.Anomalies.SOOddAllRepsAnomalyFree
import EverythingIsALie.Lie.Anomalies.SpAllRepsAnomalyFree
import EverythingIsALie.Lie.Anomalies.SOEvenAllRepsAnomalyFree
import EverythingIsALie.Lie.Anomalies.G2IsKillingAllRepsAnomalyFree

/-!
# Mathlib-Native Cubic Anomaly Classification: Classical Families (`A_n, B_n, C_n, D_{≥4}`) + Concrete 14D `G₂`

Bundles our unconditional, **zero-hypothesis-on-`ρ`** cubic gauge-anomaly classification directly
over Mathlib's native Lie algebras (`SpecialLinear.sl`, `Orthogonal.typeB`, `Symplectic.sp`,
`Orthogonal.typeD`, and the concrete 14D triality fixed-point subalgebra `g2InsideD4 = D₄^{τ}`):
1. **Complete `A_n` Dichotomy over `ℚ` (`§1`):** `sl2_rat_all_fin_dim_reps_anomaly_free`,
   `sl_ge_three_stdRep_trace_cube_nonzero` (`-2(m-1)m(m-2) ≠ 0` for all `m ≥ 3`), and the sharp
   all-representation `iff` `sl_all_fin_dim_reps_anomaly_free_iff_eq_two` (`↔ m = 2`).
2. **Uniform `[LieAlgebra.IsKilling]` Bundle (`§2`):** `mathlib_classical_and_g2_unconditional_isKilling_master`
   across `A_{m-1}` (`m ≥ 2`), `B_n` (`n ≥ 1`), `C_n` (`n ≥ 1`), `D_n` (`n ≥ 3`), and `G₂` (`dim = 14`).
3. **Master All-Rep Anomaly Classification (`§3`):** `mathlib_classical_and_g2_all_fin_dim_reps_anomaly_master`
   (covering all 4 infinite classical families + `G₂`, including `SO(10)` where `-1 ∉ W(D₅)`) and
   `mathlib_weyl_neg_one_odd_pow_master` (all odd-power Cartan traces for `-1 ∈ W` families).
4. **Standard Model & GUT Corollary (`§4`):** `mathlib_sm_and_gut_anomaly_master` (`SU(2)_L, SO(10),
   Sp(4), SO(5), G₂` unconditionally anomaly-free vs. `SU(3)_c, SU(4), SU(5)` with `-12, -48, -120`).

**Scope:** Covers the four infinite classical families (`A_n, B_n, C_n, D_{≥4}`) and concrete
14-dimensional `G₂ = D₄^{τ}`. Concrete realizations of the remaining four exceptional Lie
algebras (`F₄, E₆, E₇, E₈`) live in `ExceptionalF4` and `ExceptionalE8E7E6`.
-/

namespace EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Algebras
open LieAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing
universe u

/-! ### 1. Complete `A_n = SpecialLinear.sl (Fin m) ℚ` Dichotomy (`m = 2` vs. `m ≥ 3`) -/

/-- **Unconditional All-Rep Cubic Anomaly Freedom for `A₁ = SpecialLinear.sl (Fin 2) ℚ`:**
For EVERY finite-dimensional `ρ : SpecialLinear.sl (Fin 2) ℚ →ₗ⁅ℚ⁆ Module.End ℚ V` (zero
hypotheses on `ρ`) and ALL `x y z`: `repSymCubicTraceK ℚ ρ x y z = 0 ∧ Tr_V((ρ x)³) = 0`. -/
theorem sl2_rat_all_fin_dim_reps_anomaly_free
    {V : Type u} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (ρ : SpecialLinear.sl (Fin 2) ℚ →ₗ⁅ℚ⁆ Module.End ℚ V) :
    (∀ x y z : SpecialLinear.sl (Fin 2) ℚ, repSymCubicTraceK ℚ ρ x y z = 0) ∧
      (∀ x : SpecialLinear.sl (Fin 2) ℚ, LinearMap.trace ℚ V ((ρ x) ^ 3) = 0) :=
  sl2_all_fin_dim_reps_anomaly_free_field ℚ ρ

/-- All odd-power Cartan traces vanish for every finite-dimensional representation of `sl(2, ℚ)`. -/
theorem sl2_rat_all_fin_dim_reps_odd_pow_cartan_zero
    {V : Type u} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (ρ : SpecialLinear.sl (Fin 2) ℚ →ₗ⁅ℚ⁆ Module.End ℚ V) (k : ℕ) (h : sl2CartanLie ℚ) :
    LinearMap.trace ℚ V ((ρ (h : SpecialLinear.sl (Fin 2) ℚ)) ^ (2 * k + 1)) = 0 :=
  isKilling_cartan_trace_odd_pow_eq_zero_of_neg_one_in_weyl (sl2CartanLie ℚ)
    (sl2_neg_one_in_weylGroup ℚ) ρ k h

/-- **Exact Nonzero Defining-Rep Cubic Trace for ALL `m ≥ 3` (`A_{m-1}`):**
`T_m = slAnomalyGen m` witnesses `Tr((slStdRep m T_m)³) ≠ 0` and
`repSymCubicTraceK ℚ (slStdRep m) T_m T_m T_m = -2 (m - 1) m (m - 2) ≠ 0`. -/
theorem sl_ge_three_stdRep_trace_cube_nonzero (m : ℕ) (hm : 3 ≤ m) :
    ∃ x : SpecialLinear.sl (Fin m) ℚ,
      LinearMap.trace ℚ (Fin m → ℚ) ((slStdRep m x) ^ 3) ≠ 0 ∧
      repSymCubicTraceK ℚ (slStdRep m) x x x = -2 * ((m : ℚ) - 1) * (m : ℚ) * ((m : ℚ) - 2) ∧
      repSymCubicTraceK ℚ (slStdRep m) x x x ≠ 0 := by
  refine ⟨slAnomalyGen m (by omega), ?_, slStdRep_anomalyGen_symCubicTrace m (by omega),
    sl_ge_three_stdRep_cubic_anomaly_nonzero m hm⟩
  rw [slStdRep_anomalyGen_trace_cube m (by omega)]
  have hm3 : (3 : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
  exact mul_ne_zero (mul_ne_zero (by linarith) (by linarith)) (by linarith)

/-- **Exact All-Representation `A_n` Dichotomy over `ℚ`:**
For every `m ≥ 2`, ALL finite-dimensional `ℚ`-representations of `SpecialLinear.sl (Fin m) ℚ` are
cubic-anomaly-free **if and only if** `m = 2`. -/
theorem sl_all_fin_dim_reps_anomaly_free_iff_eq_two (m : ℕ) (hm : 2 ≤ m) :
    (∀ (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
      (ρ : SpecialLinear.sl (Fin m) ℚ →ₗ⁅ℚ⁆ Module.End ℚ V),
      (∀ x y z : SpecialLinear.sl (Fin m) ℚ, repSymCubicTraceK ℚ ρ x y z = 0) ∧
        (∀ x : SpecialLinear.sl (Fin m) ℚ, LinearMap.trace ℚ V ((ρ x) ^ 3) = 0)) ↔ m = 2 := by
  refine ⟨fun hAll => (sl_stdRep_anomaly_free_iff_eq_two m hm).mp (hAll (Fin m → ℚ) (slStdRep m)).1,
    fun h2 => by subst h2; intro V _ _ _ ρ; exact sl2_rat_all_fin_dim_reps_anomaly_free ρ⟩

/-! ### 2. Uniform `[LieAlgebra.IsKilling]` Master Bundle Across Classical Families + `G₂` -/

/-- **Master `[LieAlgebra.IsKilling]` Theorem (All 4 Classical Families + Concrete 14D `G₂`):**
Simultaneously certifies `[LieAlgebra.IsKilling ℚ _]` across `SpecialLinear.sl (Fin m) ℚ` (`m ≥ 2`),
`Orthogonal.typeB (Fin n) ℚ` (`n ≥ 1`), `Symplectic.sp (Fin n) ℚ` (`n ≥ 1`),
`Orthogonal.typeD (Fin n) ℚ` (`n ≥ 3`), and `g2InsideD4` (`Module.finrank ℚ g2InsideD4 = 14`). -/
theorem mathlib_classical_and_g2_unconditional_isKilling_master :
    (∀ m : ℕ, 2 ≤ m → LieAlgebra.IsKilling ℚ (SpecialLinear.sl (Fin m) ℚ)) ∧
    (∀ n : ℕ, 1 ≤ n → LieAlgebra.IsKilling ℚ (Orthogonal.typeB (Fin n) ℚ)) ∧
    (∀ n : ℕ, 1 ≤ n → LieAlgebra.IsKilling ℚ (Symplectic.sp (Fin n) ℚ)) ∧
    (∀ n : ℕ, 3 ≤ n → LieAlgebra.IsKilling ℚ (Orthogonal.typeD (Fin n) ℚ)) ∧
    (LieAlgebra.IsKilling ℚ g2InsideD4 ∧ Module.finrank ℚ g2InsideD4 = 14) :=
  ⟨sl_isKilling, typeB_isKilling, sp_isKilling, typeD_isKilling,
    ⟨g2InsideD4_isKilling, g2InsideD4_finrank⟩⟩

/-! ### 3. Master Unconditional All-Rep Cubic Anomaly Classification (`A_n, B_n, C_n, D_{≥4}, G₂`) -/

/-- **Classical & `G₂` Cubic Anomaly Classification on Mathlib's Native Lie Algebras:**
Simultaneously classifies cubic anomalies across ALL FOUR infinite classical Lie-algebra families
and concrete 14D exceptional `G₂` over `ℚ`, with **ZERO hypotheses on `ρ`**:
`A₁`, `B_n` (`n ≥ 1`), `C_n` (`n ≥ 1`), `D_n` (`n ≥ 4`, incl. `SO(10)`), and `G₂` (`dim = 14`)
are unconditionally cubic-anomaly-free in every finite-dimensional representation, whereas every
`A_{m-1}` (`m ≥ 3`) carries a defining rep with nonzero cubic anomaly (`↔ m = 2`). -/
theorem mathlib_classical_and_g2_all_fin_dim_reps_anomaly_master :
    (∀ (V : Type u) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
      (ρ : SpecialLinear.sl (Fin 2) ℚ →ₗ⁅ℚ⁆ Module.End ℚ V),
      (∀ x y z : SpecialLinear.sl (Fin 2) ℚ, repSymCubicTraceK ℚ ρ x y z = 0) ∧
        (∀ x : SpecialLinear.sl (Fin 2) ℚ, LinearMap.trace ℚ V ((ρ x) ^ 3) = 0)) ∧
    ((∀ m : ℕ, 3 ≤ m → ∃ x : SpecialLinear.sl (Fin m) ℚ,
        LinearMap.trace ℚ (Fin m → ℚ) ((slStdRep m x) ^ 3) ≠ 0 ∧
        repSymCubicTraceK ℚ (slStdRep m) x x x ≠ 0) ∧
      (∀ m : ℕ, 2 ≤ m →
        ((∀ (V : Type) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
          (ρ : SpecialLinear.sl (Fin m) ℚ →ₗ⁅ℚ⁆ Module.End ℚ V),
          (∀ x y z : SpecialLinear.sl (Fin m) ℚ, repSymCubicTraceK ℚ ρ x y z = 0) ∧
            (∀ x : SpecialLinear.sl (Fin m) ℚ, LinearMap.trace ℚ V ((ρ x) ^ 3) = 0)) ↔ m = 2))) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ (V : Type u) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
      (ρ : Orthogonal.typeB (Fin n) ℚ →ₗ⁅ℚ⁆ Module.End ℚ V),
      (∀ x y z : Orthogonal.typeB (Fin n) ℚ, repSymCubicTraceK ℚ ρ x y z = 0) ∧
        (∀ x : Orthogonal.typeB (Fin n) ℚ, LinearMap.trace ℚ V ((ρ x) ^ 3) = 0)) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ (V : Type u) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
      (ρ : Symplectic.sp (Fin n) ℚ →ₗ⁅ℚ⁆ Module.End ℚ V),
      (∀ x y z : Symplectic.sp (Fin n) ℚ, repSymCubicTraceK ℚ ρ x y z = 0) ∧
        (∀ x : Symplectic.sp (Fin n) ℚ, LinearMap.trace ℚ V ((ρ x) ^ 3) = 0)) ∧
    (∀ n : ℕ, 4 ≤ n → ∀ (V : Type u) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
      (ρ : Orthogonal.typeD (Fin n) ℚ →ₗ⁅ℚ⁆ Module.End ℚ V),
      (∀ x y z : Orthogonal.typeD (Fin n) ℚ, repSymCubicTraceK ℚ ρ x y z = 0) ∧
        (∀ x : Orthogonal.typeD (Fin n) ℚ, LinearMap.trace ℚ V ((ρ x) ^ 3) = 0)) ∧
    (Module.finrank ℚ g2InsideD4 = 14 ∧
      ∀ (V : Type u) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
        (ρ : g2InsideD4 →ₗ⁅ℚ⁆ Module.End ℚ V),
        (∀ x y z : g2InsideD4, repSymCubicTraceK ℚ ρ x y z = 0) ∧
          (∀ x : g2InsideD4, LinearMap.trace ℚ V ((ρ x) ^ 3) = 0)) :=
  ⟨fun _ _ _ _ ρ => sl2_rat_all_fin_dim_reps_anomaly_free ρ,
   ⟨fun m hm => let ⟨x, htr, _, hsym⟩ := sl_ge_three_stdRep_trace_cube_nonzero m hm; ⟨x, htr, hsym⟩,
    sl_all_fin_dim_reps_anomaly_free_iff_eq_two⟩,
   fun n hn _ _ _ _ ρ => so_odd_all_fin_dim_reps_anomaly_free n hn ρ,
   fun n hn _ _ _ _ ρ => sp_all_fin_dim_reps_anomaly_free n hn ρ,
   fun n hn _ _ _ _ ρ => so_even_ge_eight_all_fin_dim_reps_anomaly_free n hn ρ,
   ⟨g2InsideD4_finrank, fun _ _ _ _ ρ => g2_all_fin_dim_reps_anomaly_free ρ⟩⟩

/-- **All Odd-Power Cartan Trace Vanishing (`Tr_V((ρ h)^(2k+1)) = 0`) for `-1 ∈ W` Families:**
Covers every finite-dimensional representation of `A₁`, `B_n` (`n ≥ 1`), `C_n` (`n ≥ 1`), and `G₂`. -/
theorem mathlib_weyl_neg_one_odd_pow_master :
    (∀ (V : Type u) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
      (ρ : SpecialLinear.sl (Fin 2) ℚ →ₗ⁅ℚ⁆ Module.End ℚ V) (k : ℕ) (h : sl2CartanLie ℚ),
      LinearMap.trace ℚ V ((ρ (h : SpecialLinear.sl (Fin 2) ℚ)) ^ (2 * k + 1)) = 0) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ (V : Type u) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
      (ρ : Orthogonal.typeB (Fin n) ℚ →ₗ⁅ℚ⁆ Module.End ℚ V) (k : ℕ) (h : typeBCartanLie n),
      LinearMap.trace ℚ V ((ρ (h : Orthogonal.typeB (Fin n) ℚ)) ^ (2 * k + 1)) = 0) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ (V : Type u) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
      (ρ : Symplectic.sp (Fin n) ℚ →ₗ⁅ℚ⁆ Module.End ℚ V) (k : ℕ) (h : spCartanLie n),
      LinearMap.trace ℚ V ((ρ (h : Symplectic.sp (Fin n) ℚ)) ^ (2 * k + 1)) = 0) ∧
    (∀ (V : Type u) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
      (ρ : g2InsideD4 →ₗ⁅ℚ⁆ Module.End ℚ V) (k : ℕ) (h : g2CartanLie),
      LinearMap.trace ℚ V ((ρ (h : g2InsideD4)) ^ (2 * k + 1)) = 0) :=
  ⟨fun _ _ _ _ ρ => sl2_rat_all_fin_dim_reps_odd_pow_cartan_zero ρ,
   fun n hn _ _ _ _ ρ => so_odd_all_fin_dim_reps_odd_pow_cartan_zero n hn ρ,
   fun n hn _ _ _ _ ρ => sp_all_fin_dim_reps_cartan_odd_pow_zero n hn ρ,
   fun _ _ _ _ ρ => g2_all_fin_dim_reps_odd_cartan_trace_zero ρ⟩

/-! ### 4. Standard Model & GUT Gauge-Chain Corollary + Concrete Non-Vacuity Witnesses -/

/-- **Physics Corollary (`mathlib_sm_and_gut_anomaly_master`):**
Specializes `mathlib_classical_and_g2_all_fin_dim_reps_anomaly_master` to the SM & GUT chain:
`SU(2)_L = A₁`, `SO(10) = D₅`, `Sp(4) = C₂`, `SO(5) = B₂`, and `G₂` are unconditionally
cubic-anomaly-free in EVERY finite-dimensional representation, contrasted against `SU(3)_c = A₂`,
`SU(4) = A₃` (Pati–Salam), and `SU(5) = A₄` (Georgi–Glashow) with defining anomalies `-12, -48, -120`. -/
theorem mathlib_sm_and_gut_anomaly_master :
    (∀ (V : Type u) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
      (ρ : SpecialLinear.sl (Fin 2) ℚ →ₗ⁅ℚ⁆ Module.End ℚ V),
      (∀ x y z, repSymCubicTraceK ℚ ρ x y z = 0) ∧ (∀ x, LinearMap.trace ℚ V ((ρ x) ^ 3) = 0)) ∧
    (∀ (V : Type u) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
      (ρ : Orthogonal.typeD (Fin 5) ℚ →ₗ⁅ℚ⁆ Module.End ℚ V),
      (∀ x y z, repSymCubicTraceK ℚ ρ x y z = 0) ∧ (∀ x, LinearMap.trace ℚ V ((ρ x) ^ 3) = 0)) ∧
    (∀ (V : Type u) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
      (ρ : Symplectic.sp (Fin 2) ℚ →ₗ⁅ℚ⁆ Module.End ℚ V),
      (∀ x y z, repSymCubicTraceK ℚ ρ x y z = 0) ∧ (∀ x, LinearMap.trace ℚ V ((ρ x) ^ 3) = 0)) ∧
    (∀ (V : Type u) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
      (ρ : Orthogonal.typeB (Fin 2) ℚ →ₗ⁅ℚ⁆ Module.End ℚ V),
      (∀ x y z, repSymCubicTraceK ℚ ρ x y z = 0) ∧ (∀ x, LinearMap.trace ℚ V ((ρ x) ^ 3) = 0)) ∧
    (∀ (V : Type u) [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
      (ρ : g2InsideD4 →ₗ⁅ℚ⁆ Module.End ℚ V),
      (∀ x y z, repSymCubicTraceK ℚ ρ x y z = 0) ∧ (∀ x, LinearMap.trace ℚ V ((ρ x) ^ 3) = 0)) ∧
    (∃ T₃ : SpecialLinear.sl (Fin 3) ℚ,
      repSymCubicTraceK ℚ (slStdRep 3) T₃ T₃ T₃ = -12 ∧ repSymCubicTraceK ℚ (slStdRep 3) T₃ T₃ T₃ ≠ 0) ∧
    (∃ T₄ : SpecialLinear.sl (Fin 4) ℚ,
      repSymCubicTraceK ℚ (slStdRep 4) T₄ T₄ T₄ = -48 ∧ repSymCubicTraceK ℚ (slStdRep 4) T₄ T₄ T₄ ≠ 0) ∧
    (∃ T₅ : SpecialLinear.sl (Fin 5) ℚ,
      repSymCubicTraceK ℚ (slStdRep 5) T₅ T₅ T₅ = -120 ∧ repSymCubicTraceK ℚ (slStdRep 5) T₅ T₅ T₅ ≠ 0) := by
  obtain ⟨hA1, _, hB, hC, hD, _, hG2⟩ := mathlib_classical_and_g2_all_fin_dim_reps_anomaly_master.{u}
  obtain ⟨h3, h4, h5⟩ := sl_stdRep_anomaly_values_3_4_5
  exact ⟨hA1, hD 5 (by decide), hC 2 (by decide), hB 2 (by decide), hG2,
    ⟨slAnomalyGen 3 (by decide), h3, sl_ge_three_stdRep_cubic_anomaly_nonzero 3 (by decide)⟩,
    ⟨slAnomalyGen 4 (by decide), h4, sl_ge_three_stdRep_cubic_anomaly_nonzero 4 (by decide)⟩,
    ⟨slAnomalyGen 5 (by decide), h5, sl_ge_three_stdRep_cubic_anomaly_nonzero 5 (by decide)⟩⟩

/-- Non-vacuity witness instantiating `mathlib_sm_and_gut_anomaly_master` on concrete defining
representations of `SU(2)_L`, `SO(10)`, `Sp(4)`, `SO(5)`, and `G₂`. -/
theorem mathlib_sm_and_gut_nonvacuity_witnesses :
    (∀ x y z : SpecialLinear.sl (Fin 2) ℚ, repSymCubicTraceK ℚ (slStdRep 2) x y z = 0) ∧
    (∀ x y z : Orthogonal.typeD (Fin 5) ℚ,
      repSymCubicTraceK ℚ (matLieSubalgebraStdRep (Orthogonal.typeD (Fin 5) ℚ)) x y z = 0) ∧
    (∀ x y z : Symplectic.sp (Fin 2) ℚ, repSymCubicTraceK ℚ (spStdRep 2) x y z = 0) ∧
    (∀ x y z : Orthogonal.typeB (Fin 2) ℚ, repSymCubicTraceK ℚ (typeBStdRep 2) x y z = 0) ∧
    (∀ x y z : g2InsideD4, repSymCubicTraceK ℚ g2Octonion8Rep x y z = 0) := by
  obtain ⟨hSU2, hSO10, hSp4, hSO5, hG2, _⟩ := mathlib_sm_and_gut_anomaly_master.{0}
  exact ⟨(hSU2 _ (slStdRep 2)).1, (hSO10 _ _).1, (hSp4 _ (spStdRep 2)).1,
    (hSO5 _ (typeBStdRep 2)).1, (hG2 _ g2Octonion8Rep).1⟩

end EverythingIsALie.Lie.Anomalies