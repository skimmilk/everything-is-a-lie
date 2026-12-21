/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Gauge.StandardModel.CertifiedReductiveEnumerator
import EverythingIsALie.Lie.Representations.HighestWeight
import EverythingIsALie.Lie.Anomalies.HighestWeightAnomalyIndices
import EverythingIsALie.Lie.Anomalies.IsKillingWeylAnomalyComplete
import EverythingIsALie.Lie.Representations.WeylDimensionFormula
import EverythingIsALie.Spacetime.Wigner.Representations

/-!
# Concrete `SU(2)` / `sl₂(ℂ)` Representation-to-Formula Bridge

Proves the exact link between actual finite-dimensional irreducible representations and the
highest-weight formulas in `WeylDimensionFormula`, `HighestWeightAnomalyIndices`, and
`CertifiedReductiveEnumerator` across the complete `SU(2)` / `sl₂(ℂ)` spin-`j` family (`n = 2j : ℕ`):
1. Concrete irreducible Mathlib `sl₂(ℂ)`-module `SpinModule n` on `SpinRep n = Fin (n + 1) → ℂ`.
2. Explicit positive root `sl2PosRoot`, base `sl2PosBase`, highest weight `spinHighestWeight n`,
   and Cartan–Weyl classification `sl2_irred_equiv_spinModule`.
3. Actual Weyl character (`sl2_weyl_character_formula`) and Weyl dimension formulas
   (`spinModule_weyl_dimension_formula`, `sl2_weyl_dimension_formula`) matching `repDim`.
4. Trace-based Dynkin index (`sl2_trace_dynkin_eq_formula`, `sl2_irred_trace_dynkin_eq_formula`),
   trace-based cubic anomaly (`sl2_trace_cubic_eq_formula`), and Casimir + Witten global parity
   bridge (`su2_spinRep_casimir_and_witten_bridge`) with concrete sanity checks (`n = 0, 1, 2, 3`).
-/

namespace EverythingIsALie.Lie.SU2SpinRepBridge
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.Spacetime.Wigner

open scoped Matrix BigOperators
open LieAlgebra EverythingIsALie.Spacetime EverythingIsALie.Lie
open EverythingIsALie.Lie.HighestWeight EverythingIsALie.Lie.WeylDimension
open EverythingIsALie.Lie.HighestWeightAnomaly EverythingIsALie.Gauge.CertifiedReductive

attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

/-! ### 1. Concrete `sl₂(ℂ)` Action on `SpinRep n` & `SpinModule n` -/

private lemma spinJPlus_JMinus_apply (n : ℕ) (c : SpinRep n) (k : Fin (n + 1)) :
    spinJPlus n (spinJMinus n c) k = ((k.1 : ℂ) + 1) * ((n : ℂ) - (k.1 : ℂ)) * c k := by
  simp only [spinJPlus, spinJMinus, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs with h1 h2
  · rw [show (⟨k.1 + 1 - 1, by omega⟩ : Fin (n + 1)) = k from Fin.ext (Nat.add_sub_cancel k.1 1),
      show n - (k.1 + 1) + 1 = n - k.1 by omega, Nat.cast_sub (Nat.le_of_lt_succ k.2)]; push_cast; ring
  · omega
  · rw [show k.1 = n by omega]; simp
private lemma spinJMinus_JPlus_apply (n : ℕ) (c : SpinRep n) (k : Fin (n + 1)) :
    spinJMinus n (spinJPlus n c) k = ((n : ℂ) - (k.1 : ℂ) + 1) * (k.1 : ℂ) * c k := by
  simp only [spinJPlus, spinJMinus, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs with h1 h2
  · rw [show (⟨k.1 - 1 + 1, by omega⟩ : Fin (n + 1)) = k from Fin.ext (by dsimp; omega),
      show k.1 - 1 + 1 = k.1 by omega, Nat.cast_add, Nat.cast_sub (Nat.le_of_lt_succ k.2), Nat.cast_one]; ring
  · omega
  · rw [show k.1 = 0 by omega]; simp
private lemma spinJ3_bracket_JPlus (n : ℕ) :
    (2 : ℂ) • spinJ3 n * spinJPlus n - spinJPlus n * ((2 : ℂ) • spinJ3 n) = (2 : ℂ) • spinJPlus n :=
  LinearMap.ext fun c => funext fun k => by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, spinJ3, spinJPlus,
      LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; split_ifs <;> push_cast <;> ring
private lemma spinJ3_bracket_JMinus (n : ℕ) :
    (2 : ℂ) • spinJ3 n * spinJMinus n - spinJMinus n * ((2 : ℂ) • spinJ3 n) = (-2 : ℂ) • spinJMinus n :=
  LinearMap.ext fun c => funext fun k => by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, spinJ3, spinJMinus,
      LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    split_ifs with h; · rw [Nat.cast_sub (by omega : 1 ≤ k.1), Nat.cast_one]; ring
    · ring
private lemma spinJPlus_bracket_JMinus (n : ℕ) :
    spinJPlus n * spinJMinus n - spinJMinus n * spinJPlus n = (2 : ℂ) • spinJ3 n :=
  LinearMap.ext fun c => funext fun k => by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.mul_apply, spinJPlus_JMinus_apply,
      spinJMinus_JPlus_apply, spinJ3, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
private lemma sl2_trace_zero (A : SpecialLinear.sl (Fin 2) ℂ) : A.val 1 1 = -A.val 0 0 :=
  eq_neg_of_add_eq_zero_right (by simpa [Matrix.traceLinearMap, Matrix.trace, Fin.sum_univ_two] using LinearMap.mem_ker.mp A.2)

/-- Concrete Lie-algebra homomorphism `SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (SpinRep n)`
realizing the `(n + 1)`-dimensional spin-`j` (`j = n / 2`) representation. -/
def sl2SpinRep (n : ℕ) : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (SpinRep n) where
  toFun A := A.val 0 0 • ((2 : ℂ) • spinJ3 n) + A.val 0 1 • spinJPlus n + A.val 1 0 • spinJMinus n
  map_add' A B := by
    change (A.val + B.val) 0 0 • ((2 : ℂ) • spinJ3 n) + (A.val + B.val) 0 1 • spinJPlus n + (A.val + B.val) 1 0 • spinJMinus n = _
    simp only [Matrix.add_apply, add_smul]; abel
  map_smul' c A := by simp only [SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul, mul_assoc]
  map_lie' {A B} := by
    have hA := sl2_trace_zero A; have hB := sl2_trace_zero B
    have h00 : ⁅A, B⁆.val 0 0 = A.val 0 1 * B.val 1 0 - A.val 1 0 * B.val 0 1 := by rw [SpecialLinear.sl_bracket]; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
    have h01 : ⁅A, B⁆.val 0 1 = 2 * (A.val 0 0 * B.val 0 1 - A.val 0 1 * B.val 0 0) := by rw [SpecialLinear.sl_bracket]; simp [Matrix.mul_apply, Fin.sum_univ_two, hA, hB]; ring
    have h10 : ⁅A, B⁆.val 1 0 = 2 * (A.val 1 0 * B.val 0 0 - A.val 0 0 * B.val 1 0) := by rw [SpecialLinear.sl_bracket]; simp [Matrix.mul_apply, Fin.sum_univ_two, hA, hB]; ring
    set H := (2 : ℂ) • spinJ3 n; set E := spinJPlus n; set F := spinJMinus n
    change ⁅A, B⁆.val 0 0 • H + ⁅A, B⁆.val 0 1 • E + ⁅A, B⁆.val 1 0 • F =
      (A.val 0 0 • H + A.val 0 1 • E + A.val 1 0 • F) * (B.val 0 0 • H + B.val 0 1 • E + B.val 1 0 • F) -
      (B.val 0 0 • H + B.val 0 1 • E + B.val 1 0 • F) * (A.val 0 0 • H + A.val 0 1 • E + A.val 1 0 • F)
    symm; calc
      (A.val 0 0 • H + A.val 0 1 • E + A.val 1 0 • F) * (B.val 0 0 • H + B.val 0 1 • E + B.val 1 0 • F) -
        (B.val 0 0 • H + B.val 0 1 • E + B.val 1 0 • F) * (A.val 0 0 • H + A.val 0 1 • E + A.val 1 0 • F)
        = (A.val 0 0 * B.val 0 1 - A.val 0 1 * B.val 0 0) • (H * E - E * H) +
          (A.val 0 0 * B.val 1 0 - A.val 1 0 * B.val 0 0) • (H * F - F * H) +
          (A.val 0 1 * B.val 1 0 - A.val 1 0 * B.val 0 1) • (E * F - F * E) := by
            simp only [add_mul, mul_add, smul_add, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, sub_smul, smul_sub, mul_comm (B.val _ _)]; abel
      _ = ⁅A, B⁆.val 0 0 • H + ⁅A, B⁆.val 0 1 • E + ⁅A, B⁆.val 1 0 • F := by
            rw [spinJ3_bracket_JPlus, spinJ3_bracket_JMinus, spinJPlus_bracket_JMinus, h00, h01, h10, smul_smul, smul_smul,
              show (A.val 0 0 * B.val 0 1 - A.val 0 1 * B.val 0 0) * 2 = 2 * (A.val 0 0 * B.val 0 1 - A.val 0 1 * B.val 0 0) by ring,
              show (A.val 0 0 * B.val 1 0 - A.val 1 0 * B.val 0 0) * (-2) = 2 * (A.val 1 0 * B.val 0 0 - A.val 0 0 * B.val 1 0) by ring]; abel

lemma sl2SpinRep_H (n : ℕ) : sl2SpinRep n (sl2GenHK ℂ) = (2 : ℂ) • spinJ3 n := by simp [sl2SpinRep, sl2GenHK]
lemma sl2SpinRep_E (n : ℕ) : sl2SpinRep n (sl2GenEK ℂ) = spinJPlus n := by simp [sl2SpinRep, sl2GenEK]
lemma sl2SpinRep_F (n : ℕ) : sl2SpinRep n (sl2GenFK ℂ) = spinJMinus n := by simp [sl2SpinRep, sl2GenFK]

/-- Wrapper carrying the canonical irreducible `LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ)` on `SpinRep n`. -/
@[ext] structure SpinModule (n : ℕ) where vec : SpinRep n

namespace SpinModule
instance (n : ℕ) : Zero (SpinModule n) := ⟨⟨0⟩⟩
instance (n : ℕ) : Add (SpinModule n) := ⟨fun u v => ⟨u.vec + v.vec⟩⟩
instance (n : ℕ) : Neg (SpinModule n) := ⟨fun u => ⟨-u.vec⟩⟩
instance (n : ℕ) : Sub (SpinModule n) := ⟨fun u v => ⟨u.vec - v.vec⟩⟩
instance (n : ℕ) : SMul ℕ (SpinModule n) := ⟨fun k u => ⟨k • u.vec⟩⟩
instance (n : ℕ) : SMul ℤ (SpinModule n) := ⟨fun k u => ⟨k • u.vec⟩⟩
instance (n : ℕ) : SMul ℂ (SpinModule n) := ⟨fun c u => ⟨c • u.vec⟩⟩
instance (n : ℕ) : AddCommGroup (SpinModule n) :=
  Function.Injective.addCommGroup SpinModule.vec (fun _ _ h => SpinModule.ext h) rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
instance (n : ℕ) : Module ℂ (SpinModule n) :=
  Function.Injective.module ℂ ⟨⟨SpinModule.vec, rfl⟩, fun _ _ => rfl⟩ (fun _ _ h => SpinModule.ext h) fun _ _ => rfl
def linearEquiv (n : ℕ) : SpinModule n ≃ₗ[ℂ] SpinRep n :=
  ⟨⟨⟨SpinModule.vec, fun _ _ => rfl⟩, fun _ _ => rfl⟩, SpinModule.mk, fun _ => rfl, fun _ => rfl⟩
instance (n : ℕ) : FiniteDimensional ℂ (SpinModule n) := (linearEquiv n).symm.finiteDimensional
instance (n : ℕ) : Nontrivial (SpinModule n) :=
  ⟨⟨⟨Pi.single 0 1⟩, ⟨0⟩, fun h => by have := congrArg (fun x : SpinModule n => x.vec 0) h; simp at this⟩⟩
theorem finrank_eq (n : ℕ) : Module.finrank ℂ (SpinModule n) = n + 1 := by rw [(linearEquiv n).finrank_eq, finrank_spinRep]

instance (n : ℕ) : LieRingModule (SpecialLinear.sl (Fin 2) ℂ) (SpinModule n) where
  bracket A v := ⟨sl2SpinRep n A v.vec⟩
  add_lie A B v := SpinModule.ext (by change sl2SpinRep n (A + B) v.vec = sl2SpinRep n A v.vec + sl2SpinRep n B v.vec; simp)
  lie_add A v w := SpinModule.ext (by change sl2SpinRep n A (v.vec + w.vec) = sl2SpinRep n A v.vec + sl2SpinRep n A w.vec; simp)
  leibniz_lie A B v := SpinModule.ext (by
    change sl2SpinRep n A (sl2SpinRep n B v.vec) = sl2SpinRep n ⁅A, B⁆ v.vec + sl2SpinRep n B (sl2SpinRep n A v.vec)
    have h := congrArg (fun f : Module.End ℂ (SpinRep n) => f v.vec) ((sl2SpinRep n).map_lie' (x := A) (y := B))
    change sl2SpinRep n ⁅A, B⁆ v.vec = sl2SpinRep n A (sl2SpinRep n B v.vec) - sl2SpinRep n B (sl2SpinRep n A v.vec) at h; rw [h]; abel)
instance (n : ℕ) : LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) (SpinModule n) where
  smul_lie c A v := SpinModule.ext (by change sl2SpinRep n (c • A) v.vec = c • sl2SpinRep n A v.vec; simp)
  lie_smul c A v := SpinModule.ext (by change sl2SpinRep n A (c • v.vec) = c • sl2SpinRep n A v.vec; simp)

/-- The lattice of `sl₂(ℂ)`-submodules of `SpinModule n` is simple for ALL `n : ℕ` (including `n = 0`). -/
instance isSimpleOrder (n : ℕ) : IsSimpleOrder (LieSubmodule ℂ (SpecialLinear.sl (Fin 2) ℂ) (SpinModule n)) :=
  LieModule.IsIrreducible.mk fun N hbot => by
    let W : Submodule ℂ (SpinRep n) := N.toSubmodule.map (linearEquiv n).toLinearMap
    have hW_ne : W ≠ ⊥ := fun hW0 => hbot (by
      rw [eq_bot_iff]; intro x hx; have hxW : (linearEquiv n) x ∈ W := ⟨x, hx, rfl⟩
      rw [hW0, Submodule.mem_bot] at hxW; exact (linearEquiv n).injective (by simpa using hxW))
    have h3 : ∀ y ∈ W, spinJ3 n y ∈ W := by
      rintro _ ⟨x, hx, rfl⟩; refine ⟨(2 : ℂ)⁻¹ • ⁅sl2GenHK ℂ, x⁆, N.smul_mem _ (N.lie_mem hx), ?_⟩
      change (2 : ℂ)⁻¹ • sl2SpinRep n (sl2GenHK ℂ) x.vec = spinJ3 n x.vec; rw [sl2SpinRep_H, LinearMap.smul_apply, smul_smul]; norm_num
    have hp : ∀ y ∈ W, spinJPlus n y ∈ W := by
      rintro _ ⟨x, hx, rfl⟩; exact ⟨⁅sl2GenEK ℂ, x⁆, N.lie_mem hx, by change sl2SpinRep n (sl2GenEK ℂ) x.vec = spinJPlus n x.vec; rw [sl2SpinRep_E]⟩
    have hm : ∀ y ∈ W, spinJMinus n y ∈ W := by
      rintro _ ⟨x, hx, rfl⟩; exact ⟨⁅sl2GenFK ℂ, x⁆, N.lie_mem hx, by change sl2SpinRep n (sl2GenFK ℂ) x.vec = spinJMinus n x.vec; rw [sl2SpinRep_F]⟩
    have hW_top : W = ⊤ := spinRep_irreducible n W h3 hp hm hW_ne
    rw [eq_top_iff]; intro x _; obtain ⟨y, hyN, hyx⟩ := (show (linearEquiv n) x ∈ W by rw [hW_top]; trivial)
    exact ((linearEquiv n).injective hyx) ▸ hyN

/-- `SpinModule n` is an irreducible Mathlib `LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ)` for every `n : ℕ`. -/
instance isIrreducible (n : ℕ) : LieModule.IsIrreducible ℂ (SpecialLinear.sl (Fin 2) ℂ) (SpinModule n) := isSimpleOrder n
end SpinModule

/-! ### 2. Explicit Positive Root, Base `sl2PosBase`, & Cartan–Weyl Classification -/

/-- Canonical diagonal generator `h₀ = diag(1, -1)` in `sl2CartanLie ℂ`. -/
noncomputable def sl2CartanH : sl2CartanLie ℂ := ⟨sl2GenHK ℂ, Submodule.subset_span rfl⟩
/-- Coordinate functional `h ↦ h₀₀` dual to `sl2CartanH` (`sl2Coord sl2CartanH = 1`). -/
noncomputable def sl2Coord : Module.Dual ℂ (sl2CartanLie ℂ) := ⟨⟨fun h => h.1.val 0 0, fun _ _ => rfl⟩, fun _ _ => rfl⟩
@[simp] lemma sl2Coord_H : sl2Coord sl2CartanH = 1 := by change (sl2GenHK ℂ).val 0 0 = 1; simp [sl2GenHK]

lemma sl2Cartan_eq_smul_H (h : sl2CartanLie ℂ) : h = sl2Coord h • sl2CartanH := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h.2
  have hc' : sl2Coord h = c := by change h.1.val 0 0 = c; have := congrArg (fun A : SpecialLinear.sl (Fin 2) ℂ => A.val 0 0) hc; simpa [sl2GenHK] using this.symm
  exact Subtype.ext (by rw [hc']; exact hc.symm)
lemma sl2Dual_eq_smul (μ : Module.Dual ℂ (sl2CartanLie ℂ)) : μ = μ sl2CartanH • sl2Coord := by
  ext h; conv_lhs => rw [sl2Cartan_eq_smul_H h]
  simp [mul_comm]
private lemma sl2_bracket_HE : ⁅sl2GenHK ℂ, sl2GenEK ℂ⁆ = (2 : ℂ) • sl2GenEK ℂ := by
  apply Subtype.ext; rw [SpecialLinear.sl_bracket]; ext i j; fin_cases i <;> fin_cases j <;> (simp [sl2GenHK, sl2GenEK]; try ring)
private lemma sl2_bracket_HF : ⁅sl2GenHK ℂ, sl2GenFK ℂ⁆ = (-2 : ℂ) • sl2GenFK ℂ := by
  apply Subtype.ext; rw [SpecialLinear.sl_bracket]; ext i j; fin_cases i <;> fin_cases j <;> (simp [sl2GenHK, sl2GenFK]; try ring)
private lemma sl2_isSl2Triple : IsSl2Triple (sl2GenHK ℂ) (sl2GenEK ℂ) (sl2GenFK ℂ) where
  h_ne_zero h := by have := congrArg (fun A : SpecialLinear.sl (Fin 2) ℂ => A.val 0 0) h; simp [sl2GenHK] at this
  lie_e_f := by apply Subtype.ext; rw [SpecialLinear.sl_bracket]; ext i j; fin_cases i <;> fin_cases j <;> simp [sl2GenHK, sl2GenEK, sl2GenFK]
  lie_h_e_nsmul := by rw [← Nat.cast_smul_eq_nsmul ℂ]; exact sl2_bracket_HE
  lie_h_f_nsmul := by rw [← Nat.cast_smul_eq_nsmul ℂ, ← neg_smul]; exact sl2_bracket_HF
private lemma sl2_mem_rootSpace {x : SpecialLinear.sl (Fin 2) ℂ} {c : ℂ} (hx : ⁅sl2GenHK ℂ, x⁆ = c • x) :
    x ∈ LieAlgebra.rootSpace (sl2CartanLie ℂ) (⇑(c • sl2Coord)) :=
  (LieModule.mem_genWeightSpace _ _ _).mpr fun h => ⟨1, by
    rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LieModule.toEnd_apply_apply]
    have hh : (h : SpecialLinear.sl (Fin 2) ℂ) = sl2Coord h • sl2GenHK ℂ := congrArg Subtype.val (sl2Cartan_eq_smul_H h)
    change ⁅(h : SpecialLinear.sl (Fin 2) ℂ), x⁆ - (c * sl2Coord h) • x = 0
    rw [hh, smul_lie, hx, smul_smul, mul_comm (sl2Coord h), sub_self]⟩
private lemma sl2GenEK_mem_rootSpace : sl2GenEK ℂ ∈ LieAlgebra.rootSpace (sl2CartanLie ℂ) (⇑((2 : ℂ) • sl2Coord)) :=
  sl2_mem_rootSpace sl2_bracket_HE
private lemma sl2GenFK_mem_rootSpace : sl2GenFK ℂ ∈ LieAlgebra.rootSpace (sl2CartanLie ℂ) (-(⇑((2 : ℂ) • sl2Coord))) := by
  have h := sl2_mem_rootSpace sl2_bracket_HF
  rwa [show (⇑((-2 : ℂ) • sl2Coord) : sl2CartanLie ℂ → ℂ) = -(⇑((2 : ℂ) • sl2Coord)) by funext x; simp] at h

/-- The unique positive root `α⁺ = 2 • sl2Coord` of `sl₂(ℂ)` relative to `sl2CartanLie ℂ`. -/
def sl2PosRoot : (sl2CartanLie ℂ).root :=
  ⟨⟨⇑((2 : ℂ) • sl2Coord), fun hbot => by
      have hmem := sl2GenEK_mem_rootSpace; rw [LieAlgebra.rootSpace, hbot] at hmem; exact sl2_isSl2Triple.e_ne_zero (by simpa using hmem)⟩,
   by simp only [LieSubalgebra.root, Finset.mem_filter, Finset.mem_univ, true_and]; intro h0; have := congrFun h0 sl2CartanH; simp at this⟩

lemma sl2PosRoot_mem : sl2GenEK ℂ ∈ LieAlgebra.rootSpace (sl2CartanLie ℂ) sl2PosRoot.1 := sl2GenEK_mem_rootSpace
lemma sl2PosRoot_apply_H : sl2PosRoot.1 sl2CartanH = 2 := by simp [sl2PosRoot]
lemma sl2PosRoot_toLinear : (LieAlgebra.IsKilling.rootSystem (sl2CartanLie ℂ)).root sl2PosRoot = (2 : ℂ) • sl2Coord := by ext h; rfl
lemma sl2PosRoot_coroot : LieAlgebra.IsKilling.coroot sl2PosRoot.1 = sl2CartanH :=
  Subtype.ext (sl2_isSl2Triple.h_eq_coroot (LieSubalgebra.isNonZero_coe_root sl2PosRoot) sl2GenEK_mem_rootSpace sl2GenFK_mem_rootSpace).symm

lemma sl2Root_eq_or_neg (α : (sl2CartanLie ℂ).root) :
    α = sl2PosRoot ∨ (LieAlgebra.IsKilling.rootSystem (sl2CartanLie ℂ)).root α = -(LieAlgebra.IsKilling.rootSystem (sl2CartanLie ℂ)).root sl2PosRoot := by
  have hsmul : (α.1 : sl2CartanLie ℂ → ℂ) = (α.1 sl2CartanH / 2) • (sl2PosRoot.1 : sl2CartanLie ℂ → ℂ) := by
    funext h; have hl := LinearMap.congr_fun (sl2Dual_eq_smul α.1.toLinear) h; change α.1 h = α.1 sl2CartanH * sl2Coord h at hl
    simp only [Pi.smul_apply, smul_eq_mul, sl2PosRoot]; change α.1 h = (α.1 sl2CartanH / 2) * (2 * sl2Coord h); rw [hl]; ring
  rcases LieAlgebra.IsKilling.eq_neg_or_eq_of_eq_smul sl2PosRoot.1 α.1 (LieSubalgebra.isNonZero_coe_root α) _ hsmul with hneg | heq
  · right; ext h; exact congrFun (congrArg DFunLike.coe hneg) h
  · left; exact Subtype.ext heq

/-- Explicit base `{sl2PosRoot}` of Mathlib's `LieAlgebra.IsKilling.rootSystem (sl2CartanLie ℂ)`. -/
def sl2PosBase : (LieAlgebra.IsKilling.rootSystem (sl2CartanLie ℂ)).Base where
  support := {sl2PosRoot}
  linearIndepOn_root := by rw [Finset.coe_singleton, linearIndepOn_singleton_iff]; exact (LieAlgebra.IsKilling.rootSystem (sl2CartanLie ℂ)).ne_zero sl2PosRoot
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton, linearIndepOn_singleton_iff]; change LieAlgebra.IsKilling.coroot sl2PosRoot.1 ≠ 0
    rw [sl2PosRoot_coroot]; exact fun h => sl2_isSl2Triple.h_ne_zero (congrArg Subtype.val h)
  root_mem_or_neg_mem α := by
    rcases sl2Root_eq_or_neg α with rfl | hneg
    · exact Or.inl (AddSubmonoid.subset_closure ⟨sl2PosRoot, by simp, rfl⟩)
    · exact Or.inr (by rw [hneg, neg_neg]; exact AddSubmonoid.subset_closure ⟨sl2PosRoot, by simp, rfl⟩)
  coroot_mem_or_neg_mem α := by
    rcases sl2Root_eq_or_neg α with rfl | hneg
    · exact Or.inl (AddSubmonoid.subset_closure ⟨sl2PosRoot, by simp, rfl⟩)
    · right; have hαneg : α.1 = -sl2PosRoot.1 := by ext h; exact LinearMap.congr_fun hneg h
      change -(LieAlgebra.IsKilling.coroot α.1) ∈ _; rw [hαneg, LieAlgebra.IsKilling.coroot_neg, neg_neg]
      exact AddSubmonoid.subset_closure ⟨sl2PosRoot, by simp, rfl⟩

lemma sl2PosBase_support : sl2PosBase.support = {sl2PosRoot} := rfl
lemma sl2PosBase_posRoots : posRoots sl2PosBase = {sl2PosRoot} := by
  ext α; simp only [mem_posRoots, Finset.mem_singleton]
  refine ⟨fun hpos => ?_, fun h => h ▸ sl2PosBase.isPos_of_mem_support (by simp [sl2PosBase])⟩
  rcases sl2Root_eq_or_neg α with rfl | hneg
  · rfl
  · exfalso
    have hrefl : (LieAlgebra.IsKilling.rootSystem (sl2CartanLie ℂ)).reflectionPerm sl2PosRoot sl2PosRoot = α :=
      (LieAlgebra.IsKilling.rootSystem (sl2CartanLie ℂ)).root.injective (by rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, hneg])
    exact not_isPos_reflectionPerm_self (b := sl2PosBase) (by simp [sl2PosBase]) (hrefl ▸ hpos)

/-- The `k`-th weight `(n - 2k) • ω₁` of `SpinModule n` (`k : Fin (n + 1)`). -/
def spinWeight (n : ℕ) (k : Fin (n + 1)) : Module.Dual ℂ (sl2CartanLie ℂ) := ((n : ℂ) - 2 * (k.1 : ℂ)) • sl2Coord
/-- Highest weight `n • ω₁` of `SpinModule n`. -/
def spinHighestWeight (n : ℕ) : Module.Dual ℂ (sl2CartanLie ℂ) := (n : ℂ) • sl2Coord
@[simp] lemma spinWeight_zero (n : ℕ) : spinWeight n 0 = spinHighestWeight n := by simp [spinWeight, spinHighestWeight]
@[simp] lemma spinHighestWeight_apply_H (n : ℕ) : spinHighestWeight n sl2CartanH = (n : ℂ) := by simp [spinHighestWeight]
@[simp] lemma spinWeight_apply_H (n : ℕ) (k : Fin (n + 1)) : spinWeight n k sl2CartanH = (n : ℂ) - 2 * (k.1 : ℂ) := by simp [spinWeight]

private lemma spinModule_lie_cartan_single (n : ℕ) (k : Fin (n + 1)) (h : sl2CartanLie ℂ) :
    ⁅h, (⟨Pi.single k (1 : ℂ)⟩ : SpinModule n)⁆ = spinWeight n k h • (⟨Pi.single k (1 : ℂ)⟩ : SpinModule n) := by
  apply SpinModule.ext; change sl2SpinRep n h.1 (Pi.single k (1 : ℂ)) = spinWeight n k h • Pi.single k (1 : ℂ)
  have hh : h.1 = sl2Coord h • sl2GenHK ℂ := congrArg Subtype.val (sl2Cartan_eq_smul_H h)
  rw [hh, map_smul, sl2SpinRep_H, LinearMap.smul_apply, LinearMap.smul_apply, spinJ3_single, smul_smul, smul_smul]
  congr 1; simp only [spinWeight, LinearMap.smul_apply, smul_eq_mul]; ring

/-- `e₀ = ⟨Pi.single 0 1⟩` is a highest-weight vector of weight `spinHighestWeight n` in `SpinModule n`. -/
theorem spinModule_isHighestWeightVector (n : ℕ) :
    IsHighestWeightVector sl2PosBase (⟨Pi.single 0 1⟩ : SpinModule n) (spinHighestWeight n) := by
  rw [isHighestWeightVector_iff_simple]
  refine ⟨fun h => by have := congrArg (fun v : SpinModule n => v.vec 0) h; change (1 : ℂ) = 0 at this; norm_num at this,
    fun h => by rw [← spinWeight_zero]; exact spinModule_lie_cartan_single n 0 h, fun α hα x hx => ?_⟩
  obtain rfl : α = sl2PosRoot := by simpa [sl2PosBase] using hα
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨sl2GenEK ℂ, sl2PosRoot_mem⟩ : LieAlgebra.rootSpace (sl2CartanLie ℂ) sl2PosRoot.1)
    (by simpa using sl2_isSl2Triple.e_ne_zero)).mp (LieAlgebra.IsKilling.finrank_rootSpace_eq_one sl2PosRoot.1 (LieSubalgebra.isNonZero_coe_root sl2PosRoot)) ⟨x, hx⟩
  have hcx : c • sl2GenEK ℂ = x := congrArg Subtype.val hc
  apply SpinModule.ext; rw [← hcx]; change sl2SpinRep n (c • sl2GenEK ℂ) (Pi.single 0 (1 : ℂ)) = 0
  rw [map_smul, sl2SpinRep_E, LinearMap.smul_apply]
  ext k; simp only [Pi.smul_apply, Pi.zero_apply, smul_eq_mul, spinJPlus, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h; · rw [Pi.single_eq_of_ne (Fin.ne_of_val_ne (Nat.succ_ne_zero k.1)), mul_zero, mul_zero]
  · simp

/-- **Cartan–Weyl Classification for `sl₂(ℂ)`:** Every finite-dimensional irreducible `sl₂(ℂ)`-module
with highest weight `μ` satisfies `μ(α^∨) = n ∈ ℕ` and is Lie-module-isomorphic to `SpinModule n`. -/
theorem sl2_irred_equiv_spinModule {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V] [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule.IsIrreducible ℂ (SpecialLinear.sl (Fin 2) ℂ) V]
    {v : V} {μ : Module.Dual ℂ (sl2CartanLie ℂ)} (hv : IsHighestWeightVector sl2PosBase v μ) :
    ∃ n : ℕ, μ (LieAlgebra.IsKilling.coroot sl2PosRoot.1) = (n : ℂ) ∧ Nonempty (V ≃ₗ⁅ℂ, SpecialLinear.sl (Fin 2) ℂ⁆ SpinModule n) := by
  obtain ⟨n, hn⟩ := hv.isDominantIntegral sl2PosBase sl2PosRoot (by simp [sl2PosBase])
  have hμ : μ = spinHighestWeight n := by rw [sl2Dual_eq_smul μ, ← sl2PosRoot_coroot, hn]; rfl
  exact ⟨n, hn, ⟨equivOfIsHighestWeightVector sl2PosBase (hμ ▸ hv) (spinModule_isHighestWeightVector n)⟩⟩

/-! ### 3. Actual Weyl Character & Weyl Dimension Formulas for `sl₂(ℂ)` -/

/-- Every weight space of `SpinModule n` at weight `spinWeight n k` is 1-dimensional. -/
theorem spinModule_weightSpace_finrank (n : ℕ) (k : Fin (n + 1)) :
    Module.finrank ℂ (LieModule.genWeightSpace (SpinModule n) (spinWeight n k)) = 1 := by
  let ek : SpinModule n := ⟨Pi.single k 1⟩
  have hek_mem : ek ∈ LieModule.genWeightSpace (SpinModule n) (spinWeight n k) :=
    (LieModule.mem_genWeightSpace _ _ _).mpr fun h => ⟨1, by
      rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LieModule.toEnd_apply_apply]
      exact sub_eq_zero.mpr (spinModule_lie_cartan_single n k h)⟩
  have hek_ne : (⟨ek, hek_mem⟩ : LieModule.genWeightSpace (SpinModule n) (spinWeight n k)) ≠ 0 := fun h => by
    have := congrArg (fun x : LieModule.genWeightSpace (SpinModule n) (spinWeight n k) => x.1.vec k) h
    change (Pi.single k (1 : ℂ) : SpinRep n) k = 0 at this; simp at this
  refine (finrank_eq_one_iff_of_nonzero' ⟨ek, hek_mem⟩ hek_ne).mpr fun ⟨w, hw⟩ => ?_
  obtain ⟨r, hr⟩ := (LieModule.mem_genWeightSpace _ _ _).mp hw sl2CartanH
  have hpow : ∀ t : ℕ, (((LieModule.toEnd ℂ (sl2CartanLie ℂ) (SpinModule n) sl2CartanH - spinWeight n k sl2CartanH • 1) ^ t) w).vec =
      fun m => (2 * ((k.1 : ℂ) - (m.1 : ℂ))) ^ t * w.vec m := by
    intro t; induction t with
    | zero => ext m; simp
    | succ t ih =>
      ext m; rw [pow_succ', Module.End.mul_apply]
      set u := ((LieModule.toEnd ℂ (sl2CartanLie ℂ) (SpinModule n) sl2CartanH - spinWeight n k sl2CartanH • 1) ^ t) w
      change (sl2SpinRep n (sl2GenHK ℂ) u.vec - spinWeight n k sl2CartanH • u.vec) m = _
      rw [sl2SpinRep_H]; simp only [LinearMap.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, spinJ3,
        LinearMap.coe_mk, AddHom.coe_mk, ih, spinWeight_apply_H, pow_succ']; ring
  refine ⟨w.vec k, Subtype.ext (SpinModule.ext (funext fun m => ?_))⟩
  change w.vec k * (Pi.single k (1 : ℂ) : SpinRep n) m = w.vec m
  by_cases hmk : m = k; · subst hmk; simp
  · have h0 : (2 * ((k.1 : ℂ) - (m.1 : ℂ))) ^ r * w.vec m = 0 := by have := congrArg (fun v : SpinModule n => v.vec m) hr; rwa [hpow r] at this
    simp [hmk, (mul_eq_zero.mp h0).resolve_left (pow_ne_zero r (mul_ne_zero two_ne_zero (sub_ne_zero.mpr (Nat.cast_injective.ne (Fin.val_ne_of_ne hmk).symm))))]

/-- Formal character `ch(SpinModule n) = ∑_{k=0}^n e^{(n - 2k) ω₁}` in `AddMonoidAlgebra ℤ 𝔥*`. -/
def spinFormalChar (n : ℕ) : AddMonoidAlgebra ℤ (Module.Dual ℂ (sl2CartanLie ℂ)) :=
  ∑ k : Fin (n + 1), AddMonoidAlgebra.single (spinWeight n k) (1 : ℤ)

private lemma sl2_reflection_eq_neg (α : (sl2CartanLie ℂ).root) (μ : Module.Dual ℂ (sl2CartanLie ℂ)) :
    (LieAlgebra.IsKilling.rootSystem (sl2CartanLie ℂ)).reflection α μ = -μ := by
  let P := LieAlgebra.IsKilling.rootSystem (sl2CartanLie ℂ)
  rw [sl2Dual_eq_smul μ, map_smul, ← smul_neg]; congr 1
  rcases sl2Root_eq_or_neg α with rfl | hneg
  · rw [P.reflection_apply]; change sl2Coord - sl2Coord (LieAlgebra.IsKilling.coroot sl2PosRoot.1) • P.root sl2PosRoot = -sl2Coord
    rw [sl2PosRoot_coroot, sl2Coord_H, one_smul, sl2PosRoot_toLinear, two_smul]; abel
  · have hαneg : α.1 = -sl2PosRoot.1 := by ext h; exact LinearMap.congr_fun hneg h
    rw [P.reflection_apply]; change sl2Coord - sl2Coord (LieAlgebra.IsKilling.coroot α.1) • P.root α = -sl2Coord
    rw [hαneg, LieAlgebra.IsKilling.coroot_neg, map_neg, sl2PosRoot_coroot, sl2Coord_H, hneg, sl2PosRoot_toLinear]
    simp only [neg_smul, smul_neg, neg_neg, one_smul, two_smul]; abel
private lemma sl2_weylGroup_eq_one_or_refl (w : (LieAlgebra.IsKilling.rootSystem (sl2CartanLie ℂ)).weylGroup) :
    w = 1 ∨ w = RootPairing.weylGroup.ofIdx (LieAlgebra.IsKilling.rootSystem (sl2CartanLie ℂ)) sl2PosRoot := by
  let P := LieAlgebra.IsKilling.rootSystem (sl2CartanLie ℂ)
  have hmem : ∀ α : (sl2CartanLie ℂ).root, RootPairing.Equiv.reflection P α = RootPairing.Equiv.reflection P sl2PosRoot := fun α =>
    RootPairing.Equiv.weightHom_injective P (LinearEquiv.ext fun μ => by
      change P.reflection α μ = P.reflection sl2PosRoot μ; rw [sl2_reflection_eq_neg α, sl2_reflection_eq_neg sl2PosRoot])
  have hs2 : RootPairing.Equiv.reflection P sl2PosRoot * RootPairing.Equiv.reflection P sl2PosRoot = 1 := by
    rw [mul_eq_one_iff_inv_eq, RootPairing.Equiv.reflection_inv]
  obtain ⟨g, hg⟩ := w
  suffices g = 1 ∨ g = RootPairing.Equiv.reflection P sl2PosRoot by rcases this with rfl | rfl; exact Or.inl rfl; exact Or.inr rfl
  induction hg using RootPairing.weylGroup.induction with
  | mem α => exact Or.inr (hmem α)
  | one => exact Or.inl rfl
  | mul _ _ _ _ ihx ihy => rcases ihx with rfl | rfl <;> rcases ihy with rfl | rfl <;> simp [hs2]
/-- Explicit `Fintype` instance for the 2-element `A₁` Weyl group `{1, s_α}`. -/
instance sl2WeylGroup_fintype : Fintype (LieAlgebra.IsKilling.rootSystem (sl2CartanLie ℂ)).weylGroup :=
  let P := LieAlgebra.IsKilling.rootSystem (sl2CartanLie ℂ)
  haveI : Finite P.weylGroup := Finite.of_surjective (fun b : Bool => if b then RootPairing.weylGroup.ofIdx P sl2PosRoot else 1)
    fun w => by rcases sl2_weylGroup_eq_one_or_refl w with rfl | rfl; exact ⟨false, rfl⟩; exact ⟨true, rfl⟩
  Fintype.ofFinite P.weylGroup
private lemma sl2_weylRho : weylRho sl2PosBase = sl2Coord := by
  unfold weylRho; rw [sl2PosBase_posRoots, Finset.sum_singleton, sl2PosRoot_toLinear, smul_smul]; norm_num
private lemma weylAlt_rank1 {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M] [Module.Finite K M]
    [AddCommGroup N] [Module K N] (P : RootPairing ι K M N) [Fintype P.weylGroup] (α : ι)
    (hW : ∀ w : P.weylGroup, w = 1 ∨ w = RootPairing.weylGroup.ofIdx P α) (hneg : ∀ μ : M, P.reflection α μ = -μ) (μ : M) :
    weylAlt P μ = AddMonoidAlgebra.single μ (1 : ℤ) - AddMonoidAlgebra.single (-μ) (1 : ℤ) := by
  classical
  let s : P.weylGroup := RootPairing.weylGroup.ofIdx P α
  have hs2 : s * s = 1 := Subtype.ext (by rw [Subgroup.coe_mul, Subgroup.coe_one, mul_eq_one_iff_inv_eq]; exact RootPairing.Equiv.reflection_inv P α)
  have h1 : weylSign P (1 : P.weylGroup) = 1 := by have hm := weylSign_mul P s s; rw [hs2, weylSign_ofIdx P α] at hm; norm_num at hm; exact hm
  have h1s : (1 : P.weylGroup) ≠ s := fun h => by have hsgn := congrArg (weylSign P) h; rw [h1, weylSign_ofIdx P α] at hsgn; norm_num at hsgn
  have huniv : (Finset.univ : Finset P.weylGroup) = {1, s} := by ext w; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]; exact hW w
  unfold weylAlt; rw [huniv, Finset.sum_pair h1s, h1, weylSign_ofIdx P α, one_smul, one_smul,
    RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul, hneg μ, neg_smul, one_smul, sub_eq_add_neg]

/-- **Actual Weyl Character Formula for `sl₂(ℂ)`:** `Δ · ch(SpinModule n) = A(μ_n + ρ)`. -/
theorem sl2_weyl_character_formula (n : ℕ) :
    weylDenom (LieAlgebra.IsKilling.rootSystem (sl2CartanLie ℂ)) sl2PosBase * spinFormalChar n =
      weylAlt (LieAlgebra.IsKilling.rootSystem (sl2CartanLie ℂ)) (spinHighestWeight n + weylRho sl2PosBase) := by
  let P := LieAlgebra.IsKilling.rootSystem (sl2CartanLie ℂ)
  have hΔ : weylDenom P sl2PosBase = AddMonoidAlgebra.single sl2Coord (1 : ℤ) - AddMonoidAlgebra.single (-sl2Coord) (1 : ℤ) := by
    unfold weylDenom; rw [sl2PosBase_posRoots, Finset.prod_singleton, sl2_weylRho, sl2PosRoot_toLinear, mul_sub, mul_one,
      AddMonoidAlgebra.single_mul_single, mul_one, show sl2Coord + -((2 : ℂ) • sl2Coord) = -sl2Coord by rw [two_smul]; abel]
  have hterm : ∀ k : Fin (n + 1), (AddMonoidAlgebra.single sl2Coord (1 : ℤ) - AddMonoidAlgebra.single (-sl2Coord) (1 : ℤ)) *
      AddMonoidAlgebra.single (spinWeight n k) (1 : ℤ) = AddMonoidAlgebra.single (((n : ℂ) + 1 - 2 * (k.1 : ℂ)) • sl2Coord) (1 : ℤ) -
      AddMonoidAlgebra.single (((n : ℂ) + 1 - 2 * ((k.1 + 1 : ℕ) : ℂ)) • sl2Coord) (1 : ℤ) := fun k => by
    rw [sub_mul, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1 <;> (congr 1; unfold spinWeight; ext h; simp; ring)
  rw [hΔ, spinFormalChar, Finset.mul_sum]; simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k => AddMonoidAlgebra.single (((n : ℂ) + 1 - 2 * (k : ℂ)) • sl2Coord) (1 : ℤ) -
      AddMonoidAlgebra.single (((n : ℂ) + 1 - 2 * ((k + 1 : ℕ) : ℂ)) • sl2Coord) (1 : ℤ)) (n + 1),
    Finset.sum_range_sub' (fun k => AddMonoidAlgebra.single (((n : ℂ) + 1 - 2 * (k : ℂ)) • sl2Coord) (1 : ℤ)) (n + 1),
    weylAlt_rank1 P sl2PosRoot sl2_weylGroup_eq_one_or_refl (sl2_reflection_eq_neg sl2PosRoot), sl2_weylRho,
    show ((n : ℂ) + 1 - 2 * ((0 : ℕ) : ℂ)) • sl2Coord = spinHighestWeight n + sl2Coord by ext h; simp [spinHighestWeight]; ring,
    show ((n : ℂ) + 1 - 2 * ((n + 1 : ℕ) : ℂ)) • sl2Coord = -(spinHighestWeight n + sl2Coord) by ext h; simp [spinHighestWeight]; ring]

private lemma listToPartition_su2_eq (n : ℕ) : listToPartition 2 [(n : ℚ), 0] = su2Weight n := by
  ext i; fin_cases i <;> simp [listToPartition, ratToNat, su2Weight, singleRowWeight]

/-- **Actual Weyl Dimension Formula for `SpinModule n`:** agrees with `weylDim`, `weylDimFromPosRoots`, and `repDim`. -/
theorem spinModule_weyl_dimension_formula (n : ℕ) :
    (Module.finrank ℂ (SpinModule n) : ℂ) = weylDim sl2PosBase (spinHighestWeight n) ∧
    (Module.finrank ℂ (SpinModule n) : ℚ) = weylDimFromPosRoots (posRootsA 1) [(n : ℚ) / 2, -(n : ℚ) / 2] ∧
    (Module.finrank ℂ (SpinModule n) : ℚ) = repDim (.su 2) [(n : ℚ), 0] := by
  have hdim := SpinModule.finrank_eq n
  refine ⟨?_, by rw [hdim, weylDim_A1]; push_cast; rfl, by rw [hdim, repDim, listToPartition_su2_eq, suWeylDim_su2]; push_cast; rfl⟩
  unfold weylDim; rw [sl2PosBase_posRoots, Finset.prod_singleton, sl2_weylRho, hdim]
  change ((n + 1 : ℕ) : ℂ) = (spinHighestWeight n + sl2Coord) (LieAlgebra.IsKilling.coroot sl2PosRoot.1) / sl2Coord (LieAlgebra.IsKilling.coroot sl2PosRoot.1)
  rw [sl2PosRoot_coroot]; simp

/-- **Actual Weyl Dimension Formula for Every Finite-Dimensional Irreducible `sl₂(ℂ)`-Module `V`.** -/
theorem sl2_weyl_dimension_formula {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V] [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule.IsIrreducible ℂ (SpecialLinear.sl (Fin 2) ℂ) V]
    {v : V} {μ : Module.Dual ℂ (sl2CartanLie ℂ)} (hv : IsHighestWeightVector sl2PosBase v μ) :
    (Module.finrank ℂ V : ℂ) = weylDim sl2PosBase μ ∧
      ∃ n : ℕ, μ (LieAlgebra.IsKilling.coroot sl2PosRoot.1) = (n : ℂ) ∧ (Module.finrank ℂ V : ℚ) = repDim (.su 2) [(n : ℚ), 0] := by
  obtain ⟨n, hn, ⟨e⟩⟩ := sl2_irred_equiv_spinModule hv
  have hμ : μ = spinHighestWeight n := by rw [sl2Dual_eq_smul μ, ← sl2PosRoot_coroot, hn]; rfl
  have hfr : Module.finrank ℂ V = Module.finrank ℂ (SpinModule n) := e.toLinearEquiv.finrank_eq
  have h := spinModule_weyl_dimension_formula n
  exact ⟨by rw [hfr, hμ, h.1], n, hn, by rw [hfr, h.2.2]⟩

/-! ### 4. Trace-Based Dynkin Index, Cubic Anomaly, Casimir, & Witten Global Parity Bridge -/

private lemma trace_spinRep_eq_sum (n : ℕ) (f : Module.End ℂ (SpinRep n)) :
    LinearMap.trace ℂ (SpinRep n) f = ∑ k : Fin (n + 1), f (Pi.single k (1 : ℂ)) k := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin (n + 1))) f, Matrix.trace]; exact Finset.sum_congr rfl fun k _ => by simp
private lemma sum_spin_ladder_pm (n : ℕ) :
    ∑ k : Fin (n + 1), ((k.1 : ℂ) + 1) * ((n : ℂ) - (k.1 : ℂ)) = (n : ℂ) * ((n : ℂ) + 1) * ((n : ℂ) + 2) / 6 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
    have hsum1 : ∑ k : Fin (m + 1), ((k.1 : ℂ) + 1) = ((m : ℂ) + 1) * ((m : ℂ) + 2) / 2 := by
      clear ih; induction m with | zero => simp | succ r ihr => rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ihr]; push_cast; ring
    have hsplit : ∑ k : Fin (m + 1), ((k.1 : ℂ) + 1) * (((m + 1 : ℕ) : ℂ) - (k.1 : ℂ)) =
        (∑ k : Fin (m + 1), ((k.1 : ℂ) + 1) * ((m : ℂ) - (k.1 : ℂ))) + ∑ k : Fin (m + 1), ((k.1 : ℂ) + 1) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by push_cast; ring
    rw [hsplit, ih, hsum1]; push_cast; ring
private lemma sum_spin_ladder_mp (n : ℕ) :
    ∑ k : Fin (n + 1), ((n : ℂ) - (k.1 : ℂ) + 1) * (k.1 : ℂ) = (n : ℂ) * ((n : ℂ) + 1) * ((n : ℂ) + 2) / 6 := by
  rw [← sum_spin_ladder_pm n, ← Equiv.sum_comp (Fin.revPerm (n := n + 1))]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hkC : ((Fin.rev k : ℕ) : ℂ) + (k.1 : ℂ) = (n : ℂ) := by exact_mod_cast (show (Fin.rev k : ℕ) + k.1 = n by simp [Fin.val_rev]; omega)
  simp only [Fin.revPerm_apply]; rw [show ((Fin.rev k : ℕ) : ℂ) = (n : ℂ) - (k.1 : ℂ) by linear_combination hkC]; ring
private lemma sum_spin_diag_sq (n : ℕ) :
    ∑ k : Fin (n + 1), ((n : ℂ) - 2 * (k.1 : ℂ)) ^ 2 = (n : ℂ) * ((n : ℂ) + 1) * ((n : ℂ) + 2) / 3 := by
  have hcas : ∑ k : Fin (n + 1), (((n : ℂ) - 2 * (k.1 : ℂ)) ^ 2 + 2 * (((k.1 : ℂ) + 1) * ((n : ℂ) - (k.1 : ℂ))) +
      2 * (((n : ℂ) - (k.1 : ℂ) + 1) * (k.1 : ℂ))) = ((n : ℂ) + 1) * ((n : ℂ) * ((n : ℂ) + 2)) := by
    simp_rw [show ∀ k : Fin (n + 1), ((n : ℂ) - 2 * (k.1 : ℂ)) ^ 2 + 2 * (((k.1 : ℂ) + 1) * ((n : ℂ) - (k.1 : ℂ))) +
      2 * (((n : ℂ) - (k.1 : ℂ) + 1) * (k.1 : ℂ)) = (n : ℂ) * ((n : ℂ) + 2) from fun _ => by ring]; simp [nsmul_eq_mul]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, sum_spin_ladder_pm, sum_spin_ladder_mp] at hcas; linear_combination hcas
private lemma sl2SpinRep_mul_diag (n : ℕ) (X Y : SpecialLinear.sl (Fin 2) ℂ) (k : Fin (n + 1)) :
    (sl2SpinRep n X * sl2SpinRep n Y) (Pi.single k (1 : ℂ)) k =
      X.val 0 0 * Y.val 0 0 * ((n : ℂ) - 2 * (k.1 : ℂ)) ^ 2 +
      X.val 0 1 * Y.val 1 0 * (((k.1 : ℂ) + 1) * ((n : ℂ) - (k.1 : ℂ))) +
      X.val 1 0 * Y.val 0 1 * (((n : ℂ) - (k.1 : ℂ) + 1) * (k.1 : ℂ)) := by
  have hE0 : spinJPlus n (Pi.single k (1 : ℂ)) k = 0 := by simp only [spinJPlus, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs <;> simp [Fin.ext_iff]
  have hF0 : spinJMinus n (Pi.single k (1 : ℂ)) k = 0 := by simp only [spinJMinus, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs <;> first | rfl | (rw [Pi.single_eq_of_ne (by simp [Fin.ext_iff]; omega), mul_zero])
  have hEE0 : spinJPlus n (spinJPlus n (Pi.single k (1 : ℂ))) k = 0 := by simp only [spinJPlus, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs <;> first | (rw [Pi.single_eq_of_ne (by simp [Fin.ext_iff]; omega)]; simp) | simp
  have hFF0 : spinJMinus n (spinJMinus n (Pi.single k (1 : ℂ))) k = 0 := by simp only [spinJMinus, LinearMap.coe_mk, AddHom.coe_mk]; split_ifs <;> first | (rw [Pi.single_eq_of_ne (by simp [Fin.ext_iff]; omega)]; simp) | simp
  have hHE0 : spinJ3 n (spinJPlus n (Pi.single k (1 : ℂ))) k = 0 := by simp [spinJ3, hE0]
  have hHF0 : spinJ3 n (spinJMinus n (Pi.single k (1 : ℂ))) k = 0 := by simp [spinJ3, hF0]
  have hEH0 : spinJPlus n (spinJ3 n (Pi.single k (1 : ℂ))) k = 0 := by rw [spinJ3_single, map_smul, Pi.smul_apply, hE0, smul_zero]
  have hFH0 : spinJMinus n (spinJ3 n (Pi.single k (1 : ℂ))) k = 0 := by rw [spinJ3_single, map_smul, Pi.smul_apply, hF0, smul_zero]
  have hHH : spinJ3 n (spinJ3 n (Pi.single k (1 : ℂ))) k = ((n : ℂ) / 2 - (k.1 : ℂ)) ^ 2 := by rw [spinJ3_single, map_smul, spinJ3_single]; simp [sq]
  simp only [sl2SpinRep, LieHom.coe_mk, Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, hHH, hHE0, hHF0, hEH0, hFH0, hEE0, hFF0, spinJPlus_JMinus_apply, spinJMinus_JPlus_apply,
    Pi.single_eq_same, mul_one]; ring

/-- **Trace-Based Dynkin Index = Highest-Weight Formula (`SpinRep n`).** -/
theorem sl2_trace_dynkin_eq_formula (n : ℕ) (X Y : SpecialLinear.sl (Fin 2) ℂ) :
    LinearMap.trace ℂ (SpinRep n) (sl2SpinRep n X * sl2SpinRep n Y) =
      2 * (repDynkinIndex (.su 2) [(n : ℚ), 0] : ℂ) * Matrix.trace (X.val * Y.val) := by
  rw [trace_spinRep_eq_sum]
  simp_rw [sl2SpinRep_mul_diag, Finset.sum_add_distrib, ← Finset.mul_sum, sum_spin_diag_sq, sum_spin_ladder_pm, sum_spin_ladder_mp]
  have hdyn : repDynkinIndex (.su 2) [(n : ℚ), 0] = (n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2) / 12 := by
    rw [repDynkinIndex, listToPartition_su2_eq, suDynkinIndex_su2, su2DynkinIndex]
  have htr : Matrix.trace (X.val * Y.val) = 2 * X.val 0 0 * Y.val 0 0 + X.val 0 1 * Y.val 1 0 + X.val 1 0 * Y.val 0 1 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, sl2_trace_zero X, sl2_trace_zero Y]; ring
  rw [hdyn, htr]; push_cast; ring

/-- **Trace-Based Dynkin Index for Every Finite-Dimensional Irreducible `sl₂(ℂ)`-Module `V`.** -/
theorem sl2_irred_trace_dynkin_eq_formula {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V] [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V]
    [LieModule.IsIrreducible ℂ (SpecialLinear.sl (Fin 2) ℂ) V]
    {v : V} {μ : Module.Dual ℂ (sl2CartanLie ℂ)} (hv : IsHighestWeightVector sl2PosBase v μ)
    {n : ℕ} (hn : μ (LieAlgebra.IsKilling.coroot sl2PosRoot.1) = (n : ℂ)) (X Y : SpecialLinear.sl (Fin 2) ℂ) :
    LinearMap.trace ℂ V (LieModule.toEnd ℂ _ V X * LieModule.toEnd ℂ _ V Y) =
      2 * (repDynkinIndex (.su 2) [(n : ℚ), 0] : ℂ) * Matrix.trace (X.val * Y.val) := by
  have hμ : μ = spinHighestWeight n := by rw [sl2Dual_eq_smul μ, ← sl2PosRoot_coroot, hn]; rfl
  let e : V ≃ₗ⁅ℂ, SpecialLinear.sl (Fin 2) ℂ⁆ SpinModule n := equivOfIsHighestWeightVector sl2PosBase (hμ ▸ hv) (spinModule_isHighestWeightVector n)
  let φ : V ≃ₗ[ℂ] SpinRep n := e.toLinearEquiv.trans (SpinModule.linearEquiv n)
  have hconj : ∀ A : SpecialLinear.sl (Fin 2) ℂ, φ.conj (LieModule.toEnd ℂ _ V A) = sl2SpinRep n A := fun A =>
    LinearMap.ext fun c => funext fun k => by
      have hlie : e ⁅A, e.symm ⟨c⟩⁆ = ⁅A, (⟨c⟩ : SpinModule n)⁆ :=
        (e.toLieModuleHom.map_lie A (e.symm ⟨c⟩)).trans (by change ⁅A, e (e.symm ⟨c⟩)⁆ = _; rw [e.apply_symm_apply])
      exact congrArg (fun u : SpinModule n => u.vec k) hlie
  have hmul : φ.conj (LieModule.toEnd ℂ _ V X * LieModule.toEnd ℂ _ V Y) = sl2SpinRep n X * sl2SpinRep n Y := by
    rw [← hconj X, ← hconj Y]; exact LinearMap.ext fun c => funext fun k => by simp [LinearEquiv.conj_apply]
  rw [← LinearMap.trace_conj' _ φ, hmul]; exact sl2_trace_dynkin_eq_formula n X Y

/-- **Trace-Based Cubic Anomaly = Highest-Weight Formula (`SpinRep n`).** -/
theorem sl2_trace_cubic_eq_formula (n : ℕ) (X Y Z : SpecialLinear.sl (Fin 2) ℂ) :
    repSymCubicTraceK ℂ (sl2SpinRep n) X Y Z = (repCubicAnomaly (.su 2) [(n : ℚ), 0] : ℂ) ∧
    repSymCubicTraceK ℂ (sl2SpinRep n) X Y Z = 0 := by
  have h0 := (sl2_all_fin_dim_reps_anomaly_free (sl2SpinRep n)).1 X Y Z; exact ⟨by simp [h0, repCubicAnomaly], h0⟩

/-- **Casimir & Witten Global Anomaly Parity Bridge (`SU(2)` Spin-`j` Family).** -/
theorem su2_spinRep_casimir_and_witten_bridge (n : ℕ) :
    (spinJ1 n * spinJ1 n + spinJ2 n * spinJ2 n + spinJ3 n * spinJ3 n = (suCasimir 2 (su2Weight n) : ℂ) • LinearMap.id) ∧
    (LinearMap.trace ℂ (SpinRep n) (spinJ3 n * spinJ3 n) = (repDynkinIndex (.su 2) [(n : ℚ), 0] : ℂ)) ∧
    (2 * LinearMap.trace ℂ (SpinRep n) (spinJ3 n * spinJ3 n) = (su2WittenIndex n : ℂ)) ∧
    (repWittenParity (.su 2) [(n : ℚ), 0] = true → su2SpinRep n su2NegOne = (-1 : ℂ) • LinearMap.id) := by
  have htr3 : LinearMap.trace ℂ (SpinRep n) (spinJ3 n * spinJ3 n) = (repDynkinIndex (.su 2) [(n : ℚ), 0] : ℂ) := by
    have hH := sl2_trace_dynkin_eq_formula n (sl2GenHK ℂ) (sl2GenHK ℂ)
    rw [sl2SpinRep_H, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, map_smul, smul_eq_mul,
      show Matrix.trace ((sl2GenHK ℂ).val * (sl2GenHK ℂ).val) = 2 by simp [sl2GenHK, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]; norm_num] at hH
    exact (mul_eq_mul_left_iff.mp (by linear_combination hH : (4 : ℂ) * _ = (4 : ℂ) * _)).resolve_right (by norm_num)
  refine ⟨by rw [spin_casimir, suCasimir_su2]; congr 1; push_cast; ring, htr3, ?_, ?_⟩
  · have h2T : 2 * repDynkinIndex (.su 2) [(n : ℚ), 0] = (su2WittenIndex n : ℚ) := by
      rw [repDynkinIndex, listToPartition_su2_eq, suDynkinIndex_su2, two_mul_su2DynkinIndex]
    rw [htr3]; exact_mod_cast h2T
  · intro hw; have hmod : n % 4 = 1 := ((wittenParity_iff_twiceDynkin_odd n).2).mp hw
    have hodd : Odd n := ⟨2 * (n / 4), by omega⟩; rw [su2SpinRep_neg_one, hodd.neg_one_pow]

/-! ### 5. Concrete Non-Vacuity Sanity Checks (`n = 0, 1, 2, 3`) -/

theorem su2_spin0_sanity :
    Module.finrank ℂ (SpinModule 0) = 1 ∧ 2 * LinearMap.trace ℂ (SpinRep 0) (spinJ3 0 * spinJ3 0) = 0 ∧
    su2SpinRep 0 su2NegOne = (1 : ℂ) • LinearMap.id ∧ repWittenParity (.su 2) [(0 : ℚ), 0] = false := by
  have h := su2_spinRep_casimir_and_witten_bridge 0; have hp := (wittenParity_iff_twiceDynkin_odd 0).2; norm_num at hp
  exact ⟨SpinModule.finrank_eq 0, by rw [h.2.2.1]; norm_num [su2WittenIndex], by simpa using su2SpinRep_neg_one 0, hp⟩
theorem su2_spin1_half_sanity :
    Module.finrank ℂ (SpinModule 1) = 2 ∧ 2 * LinearMap.trace ℂ (SpinRep 1) (spinJ3 1 * spinJ3 1) = 1 ∧
    su2SpinRep 1 su2NegOne = (-1 : ℂ) • LinearMap.id ∧ repWittenParity (.su 2) [(1 : ℚ), 0] = true := by
  have h := su2_spinRep_casimir_and_witten_bridge 1; have hw : repWittenParity (.su 2) [(1 : ℚ), 0] = true := ((wittenParity_iff_twiceDynkin_odd 1).2).mpr rfl
  exact ⟨SpinModule.finrank_eq 1, by rw [h.2.2.1]; norm_num [su2WittenIndex], h.2.2.2 hw, hw⟩
theorem su2_spin1_sanity :
    Module.finrank ℂ (SpinModule 2) = 3 ∧ 2 * LinearMap.trace ℂ (SpinRep 2) (spinJ3 2 * spinJ3 2) = 4 ∧
    su2SpinRep 2 su2NegOne = (1 : ℂ) • LinearMap.id ∧ repWittenParity (.su 2) [(2 : ℚ), 0] = false := by
  have h := su2_spinRep_casimir_and_witten_bridge 2; have hp := (wittenParity_iff_twiceDynkin_odd 2).2; norm_num at hp
  exact ⟨SpinModule.finrank_eq 2, by rw [h.2.2.1]; norm_num [su2WittenIndex], by simpa using su2SpinRep_neg_one 2, hp⟩
/-- Sharpness check (`n = 3`, spin-3/2, `dim = 4`): fermionic (`-1 ↦ -1`), yet Witten-safe (`2 Tr(J₃²) = 10` even). -/
theorem su2_spin3_half_fermionic_yet_witten_safe :
    Module.finrank ℂ (SpinModule 3) = 4 ∧ 2 * LinearMap.trace ℂ (SpinRep 3) (spinJ3 3 * spinJ3 3) = 10 ∧
    su2SpinRep 3 su2NegOne = (-1 : ℂ) • LinearMap.id ∧ repWittenParity (.su 2) [(3 : ℚ), 0] = false := by
  have h := su2_spinRep_casimir_and_witten_bridge 3; have hp := (wittenParity_iff_twiceDynkin_odd 3).2; norm_num at hp
  exact ⟨SpinModule.finrank_eq 3, by rw [h.2.2.1]; norm_num [su2WittenIndex], by rw [su2SpinRep_neg_one]; norm_num, hp⟩

end
end EverythingIsALie.Lie.SU2SpinRepBridge
