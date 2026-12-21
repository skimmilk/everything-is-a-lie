/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Tactic
import EverythingIsALie.Lie.Representations.CasimirHighestWeight
import EverythingIsALie.Lie.Representations.HighestWeight
import EverythingIsALie.Lie.Algebras.SLnSimplicity

/-!
# Universal Quadratic Dynkin Index Trace Formula

Proves the all-rank, arbitrary-highest-weight quadratic Dynkin trace formula
$$\dim(L) \cdot \operatorname{Tr}_M\bigl(\rho(X)\rho(Y)\bigr) = \dim(M) \cdot
  \bigl(\langle \lambda + \rho, \lambda + \rho \rangle_K - \langle \rho, \rho \rangle_K\bigr)
  \cdot \kappa(X, Y)$$
for every finite-dimensional irreducible `LieModule K L M` of every finite-dimensional simple
`[LieAlgebra.IsKilling K L]` Lie algebra `L` over an algebraically closed field of characteristic
zero.

## Main definitions
* `repTraceForm`: the representation trace bilinear form `X, Y ↦ Tr_M(ρ(X) ρ(Y))` on `L`.

## Main results
1. **Trace Bilinear Form & Killing Contraction (`§1`):** `repTraceForm_symm`,
   `repTraceForm_invariant`, `sum_repTraceForm_dualBasis_eq_trace_casimirEnd`,
   `sum_killingForm_dualBasis_eq_finrank`.
2. **Schur's Lemma for Invariant Bilinear Forms (`§2`):**
   `invariant_bilinForm_eq_smul_killingForm`, `invariant_bilinForm_scalar_mul_finrank`,
   `invariant_bilinForm_mul_finrank_eq`, `repTraceForm_mul_finrank_eq_trace_casimirEnd`.
3. **Universal Quadratic Dynkin Trace Formula (`§3`):**
   `universal_dynkin_trace_mul_dim`, `universal_dynkin_trace_formula`,
   `universal_dynkin_trace_adjoint`, `highestRoot_killingDualForm_eq_one`,
   `exists_highestRoot_killingDualForm_eq_one`, `universal_dynkin_ratio_eq`.
4. **Concrete Non-Vacuity Check (`§4`):** `sl2_universal_dynkin_check` on
   `SpecialLinear.sl (Fin 2) ℂ` and its 2-dimensional fundamental representation, recovering
   `Tr_fund(X Y) = (1 / 4) * κ(X, Y)` and `κ(X, Y) = 4 * Matrix.trace (X.val * Y.val)`.
-/

namespace EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Algebras
open scoped Matrix
open LieAlgebra LieModule

/-! ### 1. Representation Trace Bilinear Form and Killing Contraction -/

section TraceBilinearForm

/-- The symmetric `L`-invariant trace bilinear form `(X, Y) ↦ Tr_M(ρ(X) ρ(Y))` of a representation. -/
noncomputable def repTraceForm (K L M : Type*) [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] :
    LinearMap.BilinForm K L where
  toFun X :=
    { toFun := fun Y => LinearMap.trace K M (LieModule.toEnd K L M X * LieModule.toEnd K L M Y)
      map_add' := fun Y₁ Y₂ => by simp only [map_add, mul_add]
      map_smul' := fun c Y => by simp only [map_smul, mul_smul_comm, RingHom.id_apply] }
  map_add' X₁ X₂ := LinearMap.ext fun Y => by
    simp only [map_add, add_mul, LinearMap.add_apply]; rfl
  map_smul' c X := LinearMap.ext fun Y => by
    simp only [map_smul, smul_mul_assoc, LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]; rfl

@[simp] theorem repTraceForm_apply {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] (X Y : L) :
    repTraceForm K L M X Y =
      LinearMap.trace K M (LieModule.toEnd K L M X * LieModule.toEnd K L M Y) := rfl

/-- On the adjoint representation `M = L`, `repTraceForm K L L` equals the Killing form. -/
theorem repTraceForm_adjoint_eq_killingForm {K L : Type*} [CommRing K] [LieRing L]
    [LieAlgebra K L] (X Y : L) :
    repTraceForm K L L X Y = killingForm K L X Y := rfl

/-- Symmetry of the representation trace bilinear form: `Tr_M(ρ(X) ρ(Y)) = Tr_M(ρ(Y) ρ(X))`. -/
theorem repTraceForm_symm {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] (X Y : L) :
    repTraceForm K L M X Y = repTraceForm K L M Y X :=
  LinearMap.trace_mul_comm K (LieModule.toEnd K L M X) (LieModule.toEnd K L M Y)

/-- `L`-invariance of `repTraceForm`: `Tr_M(ρ([Z, X]) ρ(Y)) + Tr_M(ρ(X) ρ([Z, Y])) = 0`. -/
theorem repTraceForm_invariant {K L M : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M] (Z X Y : L) :
    repTraceForm K L M ⁅Z, X⁆ Y + repTraceForm K L M X ⁅Z, Y⁆ = 0 := by
  simp only [repTraceForm_apply, LieHom.map_lie, Ring.lie_def, sub_mul, mul_sub, map_sub]
  have hcyc : LinearMap.trace K M
        (LieModule.toEnd K L M Z * LieModule.toEnd K L M X * LieModule.toEnd K L M Y) =
      LinearMap.trace K M
        (LieModule.toEnd K L M X * LieModule.toEnd K L M Y * LieModule.toEnd K L M Z) := by
    rw [mul_assoc, LinearMap.trace_mul_comm K (LieModule.toEnd K L M Z)]
  rw [hcyc]
  simp only [mul_assoc]
  abel

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.IsKilling K L]

/-- Contracting `repTraceForm K L M` over any Killing-dual bases yields `Tr_M(casimirEnd)`. -/
theorem sum_repTraceForm_dualBasis_eq_trace_casimirEnd {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (e : Module.Basis ι K L) (f : ι → L)
    (hdual : ∀ i j : ι, killingForm K L (e i) (f j) = if i = j then 1 else 0) :
    ∑ i : ι, repTraceForm K L M (e i) (f i) = LinearMap.trace K M (casimirEnd K L M) := by
  rw [casimirEnd_eq_sum_dual e f hdual, map_sum]
  rfl

omit [FiniteDimensional K L] [LieAlgebra.IsKilling K L] in
/-- Contracting the Killing form over any Killing-dual bases yields `dim(L)`. -/
theorem sum_killingForm_dualBasis_eq_finrank {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : Module.Basis ι K L) (f : ι → L)
    (hdual : ∀ i j : ι, killingForm K L (e i) (f j) = if i = j then 1 else 0) :
    ∑ i : ι, killingForm K L (e i) (f i) = (Module.finrank K L : K) := by
  simp [hdual, ← Module.finrank_eq_card_basis e]

omit [FiniteDimensional K L] [LieAlgebra.IsKilling K L] in
/-- The proportionality scalar `c` satisfies `c * dim(L) = ∑ i, B (e i) (f i)` for any dual pair. -/
theorem invariant_bilinForm_scalar_mul_finrank {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm K L) (c : K) (hBc : ∀ X Y : L, B X Y = c * killingForm K L X Y)
    (e : Module.Basis ι K L) (f : ι → L)
    (hdual : ∀ i j : ι, killingForm K L (e i) (f j) = if i = j then 1 else 0) :
    c * (Module.finrank K L : K) = ∑ i : ι, B (e i) (f i) := by
  calc c * (Module.finrank K L : K)
      = c * ∑ i : ι, killingForm K L (e i) (f i) := by
        rw [sum_killingForm_dualBasis_eq_finrank e f hdual]
    _ = ∑ i : ι, c * killingForm K L (e i) (f i) := Finset.mul_sum ..
    _ = ∑ i : ι, B (e i) (f i) := Finset.sum_congr rfl fun i _ => (hBc (e i) (f i)).symm

end TraceBilinearForm

/-! ### 2. Schur's Lemma for Invariant Bilinear Forms on Simple Killing Algebras -/

section InvariantBilinFormSchur

variable {K L : Type*} [Field K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.IsSimple K L] [LieAlgebra.IsKilling K L]

/-- **Schur's Lemma for Invariant Bilinear Forms:** on a finite-dimensional simple
`[LieAlgebra.IsKilling K L]` algebra over an algebraically closed field, every `L`-invariant
bilinear form is a scalar multiple of the Killing form. -/
theorem invariant_bilinForm_eq_smul_killingForm (B : LinearMap.BilinForm K L)
    (hB : ∀ Z X Y : L, B ⁅Z, X⁆ Y + B X ⁅Z, Y⁆ = 0) :
    ∃ c : K, ∀ X Y : L, B X Y = c * killingForm K L X Y := by
  let e := Module.finBasis K L
  let T : Module.End K L :=
    { toFun := fun X => ∑ i, B X (killingDualBasis e i) • e i
      map_add' := fun X₁ X₂ => by
        simp only [map_add, LinearMap.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c X => by
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_smul,
          ← Finset.smul_sum, RingHom.id_apply] }
  have hT_pair : ∀ X Y : L, killingForm K L (T X) Y = B X Y := fun X Y => by
    calc killingForm K L (T X) Y
        = ∑ i, B X (killingDualBasis e i) * killingForm K L (e i) Y := by
          simp [T, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      _ = B X (∑ i, killingForm K L (e i) Y • killingDualBasis e i) := by
          simp [map_sum, map_smul, smul_eq_mul, mul_comm]
      _ = B X Y := by rw [killingForm_dual_sum_left e Y]
  have hT_lie : ∀ Z X : L, T ⁅Z, X⁆ = ⁅Z, T X⁆ := fun Z X => by
    have hker : T ⁅Z, X⁆ - ⁅Z, T X⁆ ∈ LinearMap.ker (killingForm K L) := by
      rw [LinearMap.mem_ker]
      ext Y
      rw [map_sub, LinearMap.sub_apply, LinearMap.zero_apply, hT_pair,
        killingForm_lie_left, hT_pair, sub_neg_eq_add, hB Z X Y]
    rw [LieAlgebra.IsKilling.ker_killingForm_eq_bot] at hker
    exact sub_eq_zero.mp hker
  have : Nontrivial L := LieAlgebra.IsSimple.nontrivial K (L := L)
  obtain ⟨c, hc⟩ := T.exists_eigenvalue
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  let eigIdeal : LieIdeal K L :=
    { toSubmodule := LinearMap.ker (T - c • (LinearMap.id : Module.End K L))
      lie_mem := fun {Z X} hX => by
        change (T - c • (LinearMap.id : Module.End K L)) X = 0 at hX
        change (T - c • (LinearMap.id : Module.End K L)) ⁅Z, X⁆ = 0
        rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hX ⊢
        rw [hT_lie, hX, lie_smul] }
  have hv_mem : v ∈ eigIdeal := by
    change T v - c • v = 0
    rw [hv.apply_eq_smul, sub_self]
  have htop : eigIdeal = ⊤ :=
    (LieAlgebra.IsSimple.eq_bot_or_eq_top (R := K) eigIdeal).resolve_left fun hbot =>
      hv.2 (by rw [hbot] at hv_mem; exact hv_mem)
  refine ⟨c, fun X Y => ?_⟩
  have hX : T X = c • X := by
    have hxmem : X ∈ eigIdeal := by rw [htop]; trivial
    exact sub_eq_zero.mp hxmem
  rw [← hT_pair X Y, hX, map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- Explicit contraction identity: `dim(L) * B X Y = (∑ i, B (e i) (f i)) * κ(X, Y)`. -/
theorem invariant_bilinForm_mul_finrank_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm K L) (hB : ∀ Z X Y : L, B ⁅Z, X⁆ Y + B X ⁅Z, Y⁆ = 0)
    (e : Module.Basis ι K L) (f : ι → L)
    (hdual : ∀ i j : ι, killingForm K L (e i) (f j) = if i = j then 1 else 0) (X Y : L) :
    (Module.finrank K L : K) * B X Y = (∑ i : ι, B (e i) (f i)) * killingForm K L X Y := by
  obtain ⟨c, hc⟩ := invariant_bilinForm_eq_smul_killingForm B hB
  rw [hc X Y, ← invariant_bilinForm_scalar_mul_finrank B c hc e f hdual]
  ring

/-- For any `L`-module `M`, `dim(L) * Tr_M(ρ(X) ρ(Y)) = Tr_M(C_M) * κ(X, Y)`. -/
theorem repTraceForm_mul_finrank_eq_trace_casimirEnd {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M] (X Y : L) :
    (Module.finrank K L : K) * repTraceForm K L M X Y =
      LinearMap.trace K M (casimirEnd K L M) * killingForm K L X Y := by
  let e := Module.finBasis K L
  rw [← sum_repTraceForm_dualBasis_eq_trace_casimirEnd e (killingDualBasis e)
    (killingForm_basis_dual e)]
  exact invariant_bilinForm_mul_finrank_eq (repTraceForm K L M) (repTraceForm_invariant) e
    (killingDualBasis e) (killingForm_basis_dual e) X Y

/-- When `casimirEnd K L M = c • id`, `dim(L) * Tr_M(ρ(X) ρ(Y)) = dim(M) * c * κ(X, Y)`. -/
theorem repTraceForm_mul_finrank_eq_of_casimirEnd_smul {M : Type*} [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] [LieRingModule L M] [LieModule K L M] {c : K}
    (hcas : casimirEnd K L M = c • LinearMap.id) (X Y : L) :
    (Module.finrank K L : K) * repTraceForm K L M X Y =
      (Module.finrank K M : K) * c * killingForm K L X Y := by
  rw [repTraceForm_mul_finrank_eq_trace_casimirEnd X Y, hcas, map_smul, LinearMap.trace_id,
    smul_eq_mul, mul_comm c]

end InvariantBilinFormSchur

/-! ### 3. Universal All-Rank, Arbitrary-Highest-Weight Quadratic Dynkin Trace Formula -/

section UniversalDynkinTraceFormula

variable {K L : Type*} [Field K] [IsAlgClosed K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.IsSimple K L] [LieAlgebra.IsKilling K L]
  (H : LieSubalgebra K L) [H.IsCartanSubalgebra]

omit [LieAlgebra.IsSimple K L] in
/-- On an irreducible module with highest-weight vector `hv`, `casimirEnd` acts by
`⟨λ + ρ, λ + ρ⟩_K - ⟨ρ, ρ⟩_K`. -/
theorem casimirEnd_eq_highestWeight_smul_id {M : Type*} [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M] [LieModule.IsIrreducible K L M]
    (b : (IsKilling.rootSystem H).Base) (lam : Module.Dual K H) {v : M}
    (hv : HighestWeight.IsHighestWeightVector b v lam) :
    casimirEnd K L M =
      (killingDualForm H (lam + WeylDimension.weylRho b) (lam + WeylDimension.weylRho b) -
        killingDualForm H (WeylDimension.weylRho b) (WeylDimension.weylRho b)) • LinearMap.id := by
  ext w
  rw [LinearMap.smul_apply, LinearMap.id_apply]
  exact casimirEnd_eq_eigenvalue_on_irred H b lam hv.ne_zero hv.lie_cartan
    (fun α hα x hx => hv.lie_pos_root α (WeylDimension.mem_posRoots.mp hα) x hx) w

/-- **Universal Quadratic Dynkin Trace Identity (Cross-Multiplied Form):**
for every finite-dimensional irreducible `L`-module `M` with highest weight `λ`,
`dim(L) * Tr_M(ρ(X) ρ(Y)) = dim(M) * (⟨λ + ρ, λ + ρ⟩_K - ⟨ρ, ρ⟩_K) * κ(X, Y)`. -/
theorem universal_dynkin_trace_mul_dim {M : Type*} [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] [LieRingModule L M] [LieModule K L M] [LieModule.IsIrreducible K L M]
    (b : (IsKilling.rootSystem H).Base) (lam : Module.Dual K H) {v : M}
    (hv : HighestWeight.IsHighestWeightVector b v lam) (X Y : L) :
    (Module.finrank K L : K) *
        LinearMap.trace K M (LieModule.toEnd K L M X * LieModule.toEnd K L M Y) =
      (Module.finrank K M : K) *
        (killingDualForm H (lam + WeylDimension.weylRho b) (lam + WeylDimension.weylRho b) -
          killingDualForm H (WeylDimension.weylRho b) (WeylDimension.weylRho b)) *
        killingForm K L X Y :=
  repTraceForm_mul_finrank_eq_of_casimirEnd_smul (casimirEnd_eq_highestWeight_smul_id H b lam hv) X Y

omit [IsAlgClosed K] [LieAlgebra.IsKilling K L] in
private lemma finrank_cast_ne_zero_of_isSimple : (Module.finrank K L : K) ≠ 0 := by
  have : Nontrivial L := LieAlgebra.IsSimple.nontrivial K (L := L)
  exact Nat.cast_ne_zero.mpr (Module.finrank_pos (R := K) (M := L)).ne'

/-- **Universal All-Rank, Arbitrary-Highest-Weight Quadratic Dynkin Trace Formula:**
`Tr_M(ρ(X) ρ(Y)) = (dim(M) * (⟨λ + ρ, λ + ρ⟩_K - ⟨ρ, ρ⟩_K) / dim(L)) * κ(X, Y)`. -/
theorem universal_dynkin_trace_formula {M : Type*} [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] [LieRingModule L M] [LieModule K L M] [LieModule.IsIrreducible K L M]
    (b : (IsKilling.rootSystem H).Base) (lam : Module.Dual K H) {v : M}
    (hv : HighestWeight.IsHighestWeightVector b v lam) (X Y : L) :
    LinearMap.trace K M (LieModule.toEnd K L M X * LieModule.toEnd K L M Y) =
      ((Module.finrank K M : K) *
        (killingDualForm H (lam + WeylDimension.weylRho b) (lam + WeylDimension.weylRho b) -
          killingDualForm H (WeylDimension.weylRho b) (WeylDimension.weylRho b)) /
        (Module.finrank K L : K)) * killingForm K L X Y := by
  have hdim : (Module.finrank K L : K) ≠ 0 := finrank_cast_ne_zero_of_isSimple
  have h := universal_dynkin_trace_mul_dim H b lam hv X Y
  field_simp [hdim]
  linear_combination h

/-- **Adjoint Specialization (Universal Killing Normalization of the Highest Root):**
applying `universal_dynkin_trace_mul_dim` to the adjoint representation `M = L` proves
`⟨θ + ρ, θ + ρ⟩_K - ⟨ρ, ρ⟩_K = 1` for every highest root `θ`. -/
theorem universal_dynkin_trace_adjoint (b : (IsKilling.rootSystem H).Base)
    (θ : Module.Dual K H) {v : L} (hv : HighestWeight.IsHighestWeightVector b v θ) :
    killingDualForm H (θ + WeylDimension.weylRho b) (θ + WeylDimension.weylRho b) -
      killingDualForm H (WeylDimension.weylRho b) (WeylDimension.weylRho b) = 1 := by
  have : Nontrivial L := LieAlgebra.IsSimple.nontrivial K (L := L)
  have : LieModule.IsIrreducible K L L :=
    ⟨LieAlgebra.IsSimple.eq_bot_or_eq_top (R := K)⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : L)
  have hx_nker : x ∉ LinearMap.ker (killingForm K L) := by
    rw [LieAlgebra.IsKilling.ker_killingForm_eq_bot, Submodule.mem_bot]
    exact hx
  rw [LinearMap.mem_ker] at hx_nker
  obtain ⟨y, hxy⟩ : ∃ y : L, killingForm K L x y ≠ 0 := by
    by_contra! hzero
    exact hx_nker (LinearMap.ext hzero)
  have hdim : (Module.finrank K L : K) ≠ 0 := finrank_cast_ne_zero_of_isSimple
  have hadj := universal_dynkin_trace_mul_dim H b θ hv x y
  change (Module.finrank K L : K) * killingForm K L x y =
    (Module.finrank K L : K) *
      (killingDualForm H (θ + WeylDimension.weylRho b) (θ + WeylDimension.weylRho b) -
        killingDualForm H (WeylDimension.weylRho b) (WeylDimension.weylRho b)) *
      killingForm K L x y at hadj
  have hfactor : (Module.finrank K L : K) * killingForm K L x y ≠ 0 := mul_ne_zero hdim hxy
  exact mul_right_cancel₀ hfactor (by linear_combination -hadj)

/-- Equivalent inner-product form of the adjoint normalization: `⟨θ, θ + 2ρ⟩_K = 1`. -/
theorem highestRoot_killingDualForm_eq_one (b : (IsKilling.rootSystem H).Base)
    (θ : Module.Dual K H) {v : L} (hv : HighestWeight.IsHighestWeightVector b v θ) :
    killingDualForm H θ (θ + (2 : K) • WeylDimension.weylRho b) = 1 := by
  have h := universal_dynkin_trace_adjoint H b θ hv
  set ρ := WeylDimension.weylRho b
  have hexp : killingDualForm H θ (θ + (2 : K) • ρ) =
      killingDualForm H (θ + ρ) (θ + ρ) - killingDualForm H ρ ρ := by
    simp only [map_add, map_smul, LinearMap.add_apply, smul_eq_mul]
    rw [killingDualForm_symm H ρ θ]
    ring
  rw [hexp, h]

/-- Every finite-dimensional simple `[LieAlgebra.IsKilling K L]` algebra has a positive dominant
integral highest root `θ` satisfying `⟨θ + ρ, θ + ρ⟩_K - ⟨ρ, ρ⟩_K = 1`. -/
theorem exists_highestRoot_killingDualForm_eq_one (b : (IsKilling.rootSystem H).Base) :
    ∃ θ : H.root, b.IsPos θ ∧ HighestWeight.IsDominantIntegral b θ.1.toLinear ∧
      killingDualForm H (θ.1.toLinear + WeylDimension.weylRho b)
        (θ.1.toLinear + WeylDimension.weylRho b) -
        killingDualForm H (WeylDimension.weylRho b) (WeylDimension.weylRho b) = 1 := by
  have : Nontrivial L := LieAlgebra.IsSimple.nontrivial K (L := L)
  obtain ⟨θ, hpos, hdom, v, _, hv⟩ := HighestWeight.exists_highestRoot b
  exact ⟨θ, hpos, hdom, universal_dynkin_trace_adjoint H b θ.1.toLinear hv⟩

/-- **Universal Dynkin Index Ratio Theorem:** comparing any two finite-dimensional irreducible
representations `M₁, M₂` of `L` with highest weights `λ₁, λ₂`, the Killing form cancels
completely in cross-multiplied form. -/
theorem universal_dynkin_ratio_eq {M₁ M₂ : Type*}
    [AddCommGroup M₁] [Module K M₁] [FiniteDimensional K M₁]
    [LieRingModule L M₁] [LieModule K L M₁] [LieModule.IsIrreducible K L M₁]
    [AddCommGroup M₂] [Module K M₂] [FiniteDimensional K M₂]
    [LieRingModule L M₂] [LieModule K L M₂] [LieModule.IsIrreducible K L M₂]
    (b : (IsKilling.rootSystem H).Base) (lam₁ lam₂ : Module.Dual K H) {v₁ : M₁} {v₂ : M₂}
    (hv₁ : HighestWeight.IsHighestWeightVector b v₁ lam₁)
    (hv₂ : HighestWeight.IsHighestWeightVector b v₂ lam₂) (X Y : L) :
    LinearMap.trace K M₁ (LieModule.toEnd K L M₁ X * LieModule.toEnd K L M₁ Y) *
        ((Module.finrank K M₂ : K) *
          (killingDualForm H (lam₂ + WeylDimension.weylRho b) (lam₂ + WeylDimension.weylRho b) -
            killingDualForm H (WeylDimension.weylRho b) (WeylDimension.weylRho b))) =
      LinearMap.trace K M₂ (LieModule.toEnd K L M₂ X * LieModule.toEnd K L M₂ Y) *
        ((Module.finrank K M₁ : K) *
          (killingDualForm H (lam₁ + WeylDimension.weylRho b) (lam₁ + WeylDimension.weylRho b) -
            killingDualForm H (WeylDimension.weylRho b) (WeylDimension.weylRho b))) := by
  have h1 := universal_dynkin_trace_mul_dim H b lam₁ hv₁ X Y
  have h2 := universal_dynkin_trace_mul_dim H b lam₂ hv₂ X Y
  have hdim : (Module.finrank K L : K) ≠ 0 := finrank_cast_ne_zero_of_isSimple
  apply mul_left_cancel₀ hdim
  calc (Module.finrank K L : K) *
        (LinearMap.trace K M₁ (LieModule.toEnd K L M₁ X * LieModule.toEnd K L M₁ Y) *
          ((Module.finrank K M₂ : K) *
            (killingDualForm H (lam₂ + WeylDimension.weylRho b) (lam₂ + WeylDimension.weylRho b) -
              killingDualForm H (WeylDimension.weylRho b) (WeylDimension.weylRho b))))
      = ((Module.finrank K L : K) *
          LinearMap.trace K M₁ (LieModule.toEnd K L M₁ X * LieModule.toEnd K L M₁ Y)) *
          ((Module.finrank K M₂ : K) *
            (killingDualForm H (lam₂ + WeylDimension.weylRho b) (lam₂ + WeylDimension.weylRho b) -
              killingDualForm H (WeylDimension.weylRho b) (WeylDimension.weylRho b))) := by ring
    _ = ((Module.finrank K L : K) *
          LinearMap.trace K M₂ (LieModule.toEnd K L M₂ X * LieModule.toEnd K L M₂ Y)) *
          ((Module.finrank K M₁ : K) *
            (killingDualForm H (lam₁ + WeylDimension.weylRho b) (lam₁ + WeylDimension.weylRho b) -
              killingDualForm H (WeylDimension.weylRho b) (WeylDimension.weylRho b))) := by
        rw [h1, h2]; ring
    _ = (Module.finrank K L : K) *
        (LinearMap.trace K M₂ (LieModule.toEnd K L M₂ X * LieModule.toEnd K L M₂ Y) *
          ((Module.finrank K M₁ : K) *
            (killingDualForm H (lam₁ + WeylDimension.weylRho b) (lam₁ + WeylDimension.weylRho b) -
              killingDualForm H (WeylDimension.weylRho b) (WeylDimension.weylRho b)))) := by ring

end UniversalDynkinTraceFormula

/-! ### 4. Concrete Non-Vacuity Sanity Check on `sl(2, ℂ)` -/

section ConcreteSL2DynkinCheck

noncomputable local instance : LieRingModule (SpecialLinear.sl (Fin 2) ℂ) (SL2Fund ℂ) :=
  sl2FundLieRingModule ℂ
noncomputable local instance : LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) (SL2Fund ℂ) :=
  sl2FundLieModule ℂ

/-- **Concrete Check on `sl(2, ℂ)`:** instantiates `universal_dynkin_trace_formula` on the
2-dimensional fundamental representation (`dim L = 3`, `dim M = 2`, Casimir `3/8`), yielding
`Tr_fund(X Y) = (1 / 4) * κ(X, Y)` and `κ(X, Y) = 4 * Matrix.trace (X.val * Y.val)`. -/
theorem sl2_universal_dynkin_check (X Y : SpecialLinear.sl (Fin 2) ℂ) :
    LinearMap.trace ℂ (SL2Fund ℂ)
        (LieModule.toEnd ℂ (SpecialLinear.sl (Fin 2) ℂ) (SL2Fund ℂ) X *
          LieModule.toEnd ℂ (SpecialLinear.sl (Fin 2) ℂ) (SL2Fund ℂ) Y) =
      ((1 : ℂ) / 4) * killingForm ℂ (SpecialLinear.sl (Fin 2) ℂ) X Y ∧
    killingForm ℂ (SpecialLinear.sl (Fin 2) ℂ) X Y = 4 * Matrix.trace (X.val * Y.val) := by
  have : LieAlgebra.IsSimple ℂ (SpecialLinear.sl (Fin 2) ℂ) := sl_isSimple 2 (by norm_num)
  have : LieModule.IsIrreducible ℂ (SpecialLinear.sl (Fin 2) ℂ) (SL2Fund ℂ) :=
    sl2_fund_isIrreducible ℂ
  obtain ⟨b, lam, v, hv, hwt, hpos, hcas⟩ := sl2_fund_highestWeight_formula_eq_three_eighths ℂ
  have hv' : HighestWeight.IsHighestWeightVector b v lam :=
    ⟨hv, hwt, fun α hα => hpos α (WeylDimension.mem_posRoots.mpr hα)⟩
  have hform := universal_dynkin_trace_formula (sl2CartanLie ℂ) b lam hv' X Y
  have hdimL : Module.finrank ℂ (SpecialLinear.sl (Fin 2) ℂ) = 3 := by
    simpa using sl_finrank_eq_field (K := ℂ) 2 (by norm_num)
  have hdimM : Module.finrank ℂ (SL2Fund ℂ) = 2 := by
    simp [SL2Fund]
  have htr_eq : LinearMap.trace ℂ (SL2Fund ℂ)
        (LieModule.toEnd ℂ (SpecialLinear.sl (Fin 2) ℂ) (SL2Fund ℂ) X *
          LieModule.toEnd ℂ (SpecialLinear.sl (Fin 2) ℂ) (SL2Fund ℂ) Y) =
      ((1 : ℂ) / 4) * killingForm ℂ (SpecialLinear.sl (Fin 2) ℂ) X Y := by
    rw [hform, hdimL, hdimM, hcas]
    norm_num
  have hmat : LinearMap.trace ℂ (SL2Fund ℂ)
        (LieModule.toEnd ℂ (SpecialLinear.sl (Fin 2) ℂ) (SL2Fund ℂ) X *
          LieModule.toEnd ℂ (SpecialLinear.sl (Fin 2) ℂ) (SL2Fund ℂ) Y) =
      Matrix.trace (X.val * Y.val) := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 2))]
    congr 1
    ext i j
    rw [LinearMap.toMatrix_apply]
    change (X.val *ᵥ (Y.val *ᵥ Pi.basisFun ℂ (Fin 2) j)) i = (X.val * Y.val) i j
    rw [Matrix.mulVec_mulVec]
    fin_cases j <;> simp [Matrix.mulVec, dotProduct, Pi.basisFun_apply]
  refine ⟨htr_eq, ?_⟩
  rw [← hmat]
  linear_combination -4 * htr_eq

end ConcreteSL2DynkinCheck

end EverythingIsALie.Lie.Anomalies