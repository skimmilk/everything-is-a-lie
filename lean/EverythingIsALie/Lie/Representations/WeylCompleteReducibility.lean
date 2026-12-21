/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.Lie.Submodule
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic
import EverythingIsALie.Lie.Anomalies.UniversalWhiteheadIsKilling

/-!
# Weyl's Complete Reducibility Splitting & Casimir–Fitting Decomposition

Establishes the cohomological extension-splitting bridge and Casimir–Fitting decomposition on
Mathlib's abstract `[LieAlgebra.IsKilling K L]` typeclass, reusing `killingDualBasis`, `casimirOp`,
`casimirOp_lie`, and `isKilling_whitehead_first_lemma_of_casimir_invertible` / `_second_lemma_`
from `UniversalWhiteheadIsKilling.lean`.

1. **Retraction-Cocycle Lemma (`§1`):** `homVanishingOn`, `exists_linear_retraction`,
   `retractionCocycle`, `retractionCocycle_is_cocycle`, `retraction_gives_complement`,
   `retraction_cocycle_splitting`.
2. **Casimir-Invertible Weyl Splitting (`§2`):** `casimirOpLieHom`, `casimirOp_coe_lieSubmodule`,
   `weyl_submodule_has_complement_of_casimir_invertible`, `weyl_adjoint_trivialQuot_extension_splits`.
3. **Casimir–Fitting Decomposition (`§3`):** `lieEndPow`, `casimir_fitting_lieSubmodule_split`,
   `isKilling_invariant_submodule_complement_of_zero_casimir_trivial` (`M = M_nilp ⊕ M_inv` with
   unconditional `H¹(L, M_inv) = 0` and `H²(L, M_inv) = 0`), `weyl_submodule_has_complement_of_casimir_inj`.
4. **Concrete Witnesses & Abelian Counterexample (`§4`):** `sl2_adjoint_extension_splits`,
   `sl2_twisted_extension_splits_nontrivially`, `abelian_non_split_2d_rep_counterexample`.

Scope: pure Lie representation theory; makes no claim about parameter counting in gauge or flavor models.
-/

namespace EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open scoped Matrix
open LieAlgebra

/-! ### 1. `homVanishingOn W` & Exact Retraction-Cocycle Splitting -/

section RetractionCocycle
variable {K L V : Type*} [Field K] [LieRing L] [LieAlgebra K L]
variable [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]

/-- The `LieSubmodule` of `K`-linear maps `V →ₗ[K] W` vanishing identically on `W`. -/
def homVanishingOn (W : LieSubmodule K L V) : LieSubmodule K L (V →ₗ[K] W) where
  toSubmodule :=
    { carrier := {f : V →ₗ[K] W | ∀ w : W, f (w : V) = 0}
      add_mem' := fun hf hg w => by simp [hf w, hg w]
      zero_mem' := fun _ => rfl, smul_mem' := fun c _ hf w => by simp [hf w] }
  lie_mem := fun {x f} hf w => by
    change ⁅x, f (w : V)⁆ - f ((⁅x, w⁆ : W) : V) = 0; rw [hf w, lie_zero, hf ⁅x, w⁆, sub_self]

@[simp] theorem mem_homVanishingOn {W : LieSubmodule K L V} {f : V →ₗ[K] W} :
    f ∈ homVanishingOn W ↔ ∀ w : W, f (w : V) = 0 := Iff.rfl

omit [LieAlgebra K L] [LieModule K L V] in
/-- Over a field `K`, every `LieSubmodule` `W` admits a `K`-linear retraction `r₀ : V →ₗ[K] W`. -/
theorem exists_linear_retraction (W : LieSubmodule K L V) :
    ∃ r₀ : V →ₗ[K] W, ∀ w : W, r₀ (w : V) = w := by
  let i : W →ₗ[K] V := (W.incl : W →ₗ[K] V)
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (LinearMap.range i)
  exact ⟨LinearMap.linearProjOfIsCompl q i Subtype.val_injective hq,
    LinearMap.linearProjOfIsCompl_apply_left q i Subtype.val_injective hq⟩

/-- Given a `K`-linear retraction `r₀ : V →ₗ[K] W`, `x ↦ ⁅x, r₀⁆` lands in `homVanishingOn W`. -/
def retractionCocycle (W : LieSubmodule K L V) (r₀ : V →ₗ[K] W)
    (hr₀ : ∀ w : W, r₀ (w : V) = w) : L →ₗ[K] homVanishingOn W where
  toFun x := ⟨⁅x, r₀⁆, fun w => by
    change ⁅x, r₀ (w : V)⁆ - r₀ ((⁅x, w⁆ : W) : V) = 0; rw [hr₀ w, hr₀ ⁅x, w⁆, sub_self]⟩
  map_add' x y := Subtype.ext (add_lie x y r₀)
  map_smul' c x := Subtype.ext (smul_lie c x r₀)

theorem retractionCocycle_is_cocycle (W : LieSubmodule K L V) (r₀ : V →ₗ[K] W)
    (hr₀ : ∀ w : W, r₀ (w : V) = w) (x y : L) :
    retractionCocycle W r₀ hr₀ ⁅x, y⁆ =
      ⁅x, retractionCocycle W r₀ hr₀ y⁆ - ⁅y, retractionCocycle W r₀ hr₀ x⁆ :=
  Subtype.ext (lie_lie x y r₀)

omit [LieAlgebra K L] [LieModule K L V] in
/-- Any `L`-equivariant retraction `r : V →ₗ⁅K, L⁆ W` gives a complementary `LieSubmodule` `r.ker`. -/
theorem retraction_gives_complement {W : LieSubmodule K L V} (r : V →ₗ⁅K, L⁆ W)
    (hr : ∀ w : W, r (w : V) = w) : IsCompl W r.ker := by
  rw [← LieSubmodule.isCompl_toSubmodule, isCompl_iff]; refine ⟨?_, ?_⟩
  · rw [disjoint_iff, eq_bot_iff]; rintro v ⟨hvW, hvK⟩
    exact congrArg Subtype.val ((hr ⟨v, hvW⟩).symm.trans hvK)
  · rw [codisjoint_iff, eq_top_iff]; intro v _
    rw [show v = ((r v : W) : V) + (v - ((r v : W) : V)) by abel]
    refine Submodule.add_mem_sup (r v).2 ?_
    change r (v - ((r v : W) : V)) = 0; rw [map_sub, hr (r v), sub_self]

/-- **Exact Retraction-Cocycle Splitting Lemma:** if `retractionCocycle W r₀ hr₀` is a coboundary
`⁅·, g⁆` with `g ∈ homVanishingOn W`, then `r := r₀ - g` is `L`-equivariant and `IsCompl W r.ker`. -/
theorem retraction_cocycle_splitting (W : LieSubmodule K L V) (r₀ : V →ₗ[K] W)
    (hr₀ : ∀ w : W, r₀ (w : V) = w)
    (hcob : ∃ g : homVanishingOn W, ∀ x : L, retractionCocycle W r₀ hr₀ x = ⁅x, g⁆) :
    ∃ r : V →ₗ⁅K, L⁆ W, (∀ w : W, r (w : V) = w) ∧ IsCompl W r.ker := by
  rcases hcob with ⟨g, hg⟩
  let r : V →ₗ⁅K, L⁆ W :=
    { toLinearMap := r₀ - g.1
      map_lie' := fun {x v} => by
        have hSub : ⁅x, r₀ - g.1⁆ = 0 := by rw [lie_sub, show ⁅x, r₀⁆ = ⁅x, g.1⁆ from congrArg Subtype.val (hg x), sub_self]
        have hv : ⁅x, r₀ - g.1⁆ v = 0 := by rw [hSub]; rfl
        change ⁅x, (r₀ - g.1) v⁆ - (r₀ - g.1) ⁅x, v⁆ = 0 at hv
        exact (sub_eq_zero.mp hv).symm }
  have hr : ∀ w : W, r (w : V) = w := fun w => by
    change r₀ (w : V) - g.1 (w : V) = w; rw [hr₀ w, g.2 w, sub_zero]
  exact ⟨r, hr, retraction_gives_complement r hr⟩
end RetractionCocycle

/-! ### 2. Casimir-Invertible Weyl Splitting on Every `[LieAlgebra.IsKilling K L]` -/

section CasimirWeylSplitting
variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [LieAlgebra.IsKilling K L]

/-- The quadratic Casimir operator packaged as an `L`-equivariant endomorphism `M →ₗ⁅K, L⁆ M`. -/
noncomputable def casimirOpLieHom {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (b : Module.Basis ι K L) : M →ₗ⁅K, L⁆ M where
  toLinearMap := casimirOp b
  map_lie' := fun {x m} => (casimirOp_lie b x m).symm

@[simp] theorem casimirOpLieHom_apply {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (b : Module.Basis ι K L) (m : M) : casimirOpLieHom b m = casimirOp b m := rfl

/-- On any `LieSubmodule N`, the intrinsic `casimirOp b` agrees with the ambient `casimirOp b`. -/
theorem casimirOp_coe_lieSubmodule {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    (b : Module.Basis ι K L) (N : LieSubmodule K L M) (m : N) :
    ((casimirOp (M := N) b m : N) : M) = casimirOp b (m : M) := by
  rw [casimirOp_apply, casimirOp_apply]
  change (N.incl : N →ₗ[K] M) (∑ i : ι, ⁅b i, ⁅killingDualBasis b i, m⁆⁆) = _
  rw [map_sum]; exact Finset.sum_congr rfl fun _ _ => rfl

/-- **Casimir-Invertible Weyl Splitting Theorem:**
For every `[LieAlgebra.IsKilling K L]` and `LieSubmodule K L V` `W` such that `casimirOp b` is
bijective on `homVanishingOn W`, `W` admits a complementary `LieSubmodule` `U` (`IsCompl W U`). -/
theorem weyl_submodule_has_complement_of_casimir_invertible
    {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
    (b : Module.Basis ι K L) (W : LieSubmodule K L V)
    (hbij : Function.Bijective (casimirOp (M := homVanishingOn W) b)) :
    ∃ U : LieSubmodule K L V, IsCompl W U := by
  obtain ⟨r₀, hr₀⟩ := exists_linear_retraction W
  let e : homVanishingOn W ≃ₗ[K] homVanishingOn W := LinearEquiv.ofBijective _ hbij
  have hcob := isKilling_whitehead_first_lemma_of_casimir_invertible b e (fun _ => rfl)
    (retractionCocycle W r₀ hr₀) (retractionCocycle_is_cocycle W r₀ hr₀)
  obtain ⟨r, _, hcompl⟩ := retraction_cocycle_splitting W r₀ hr₀ hcob
  exact ⟨r.ker, hcompl⟩

/-- **Universal Adjoint-Extension Splitting Theorem:**
For EVERY finite-dimensional `[LieAlgebra.IsKilling K L]` and EVERY `L`-module `V` with
`W ≃ₗ⁅K, L⁆ L` and trivial quotient action (`∀ x v, ⁅x, v⁆ ∈ W`), `casimirOp = id` on
`homVanishingOn W` and `W` admits a complementary `LieSubmodule` `U`. -/
theorem weyl_adjoint_trivialQuot_extension_splits
    [FiniteDimensional K L] {V : Type*}
    [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
    (W : LieSubmodule K L V) (eW : W ≃ₗ⁅K, L⁆ L)
    (hquot : ∀ (x : L) (v : V), ⁅x, v⁆ ∈ W) :
    ∃ U : LieSubmodule K L V, IsCompl W U := by
  let b := Module.finBasis K L
  have hact : ∀ (x : L) (f : homVanishingOn W) (v : V),
      (⁅x, f⁆ : homVanishingOn W).1 v = ⁅x, f.1 v⁆ := fun x f v => by
    change ⁅x, f.1 v⁆ - f.1 ⁅x, v⁆ = ⁅x, f.1 v⁆; rw [f.2 ⟨⁅x, v⁆, hquot x v⟩, sub_zero]
  have hcas : ∀ f : homVanishingOn W, casimirOp (M := homVanishingOn W) b f = f := fun f => by
    apply Subtype.ext; apply LinearMap.ext; intro v; apply eW.injective
    have hsum : (casimirOp (M := homVanishingOn W) b f).1 =
        ∑ i, (⁅b i, ⁅killingDualBasis b i, f⁆⁆ : homVanishingOn W).1 := by
      rw [casimirOp_apply]
      exact map_sum ((homVanishingOn W).incl : homVanishingOn W →ₗ[K] (V →ₗ[K] W)) _ _
    have hval : (casimirOp (M := homVanishingOn W) b f).1 v =
        ∑ i : Fin (Module.finrank K L), ⁅b i, ⁅killingDualBasis b i, f.1 v⁆⁆ := by
      rw [hsum, LinearMap.sum_apply]; exact Finset.sum_congr rfl fun i _ => by rw [hact, hact]
    rw [hval, map_sum]
    have hterm : ∀ i, eW ⁅b i, ⁅killingDualBasis b i, f.1 v⁆⁆ =
        ⁅b i, ⁅killingDualBasis b i, eW (f.1 v)⁆⁆ := fun i =>
      (eW.toLieModuleHom.map_lie (b i) _).trans
        (congrArg (fun z => ⁅b i, z⁆) (eW.toLieModuleHom.map_lie (killingDualBasis b i) (f.1 v)))
    simp_rw [hterm]; exact isKilling_casimir_ad_eq_id b (eW (f.1 v))
  exact weyl_submodule_has_complement_of_casimir_invertible b W
    (by rw [show (casimirOp (M := homVanishingOn W) b : _ → _) = id from funext hcas]
        exact Function.bijective_id)
end CasimirWeylSplitting

/-! ### 3. Exact Casimir–Fitting Direct-Sum Decomposition -/

section CasimirFitting
variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
variable [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

/-- The `k`-th iterate `C ^ k` of `C : M →ₗ⁅K, L⁆ M`. -/
def lieEndPow (C : M →ₗ⁅K, L⁆ M) : ℕ → (M →ₗ⁅K, L⁆ M)
  | 0 => LieModuleHom.id | k + 1 => C.comp (lieEndPow C k)
omit [LieAlgebra K L] [LieModule K L M] in
theorem lieEndPow_toLinearMap (C : M →ₗ⁅K, L⁆ M) : ∀ k : ℕ, (lieEndPow C k : M →ₗ[K] M) = (C : M →ₗ[K] M) ^ k
  | 0 => rfl | k + 1 => by change (C : M →ₗ[K] M) ∘ₗ (lieEndPow C k : M →ₗ[K] M) = _; rw [lieEndPow_toLinearMap C k, pow_succ']; rfl
omit [LieAlgebra K L] [LieModule K L M] in
theorem lieEndPow_comm_apply (C : M →ₗ⁅K, L⁆ M) (k : ℕ) (m : M) : C (lieEndPow C k m) = lieEndPow C k (C m) := by
  induction k with | zero => rfl | succ k ih => change C (C (lieEndPow C k m)) = C (lieEndPow C k (C m)); rw [ih]

/-- Restriction of `C : M →ₗ⁅K, L⁆ M` to `(lieEndPow C n).ker`. -/
def lieEndRestrictKer (C : M →ₗ⁅K, L⁆ M) (n : ℕ) : (lieEndPow C n).ker →ₗ⁅K, L⁆ (lieEndPow C n).ker where
  toFun m := ⟨C m.1, by change lieEndPow C n (C m.1) = 0; rw [← lieEndPow_comm_apply, show lieEndPow C n m.1 = 0 from m.2, map_zero]⟩
  map_add' _ _ := Subtype.ext (map_add C _ _); map_smul' c _ := Subtype.ext (map_smul C c _)
  map_lie' := fun {x m} => Subtype.ext (C.map_lie x m.1)

/-- Restriction of `C : M →ₗ⁅K, L⁆ M` to `(lieEndPow C n).range`. -/
def lieEndRestrictRange (C : M →ₗ⁅K, L⁆ M) (n : ℕ) : (lieEndPow C n).range →ₗ⁅K, L⁆ (lieEndPow C n).range where
  toFun m := ⟨C m.1, by rcases m.2 with ⟨y, hy⟩; exact ⟨C y, by rw [← lieEndPow_comm_apply, hy]⟩⟩
  map_add' _ _ := Subtype.ext (map_add C _ _); map_smul' c _ := Subtype.ext (map_smul C c _)
  map_lie' := fun {x m} => Subtype.ext (C.map_lie x m.1)

private lemma ker_pow_mono (f : Module.End K M) {i j : ℕ} (h : i ≤ j) :
    LinearMap.ker (f ^ i) ≤ LinearMap.ker (f ^ j) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; intro x hx
  rw [LinearMap.mem_ker, add_comm, pow_add, Module.End.mul_apply, LinearMap.mem_ker.mp hx, map_zero]

private lemma ker_pow_stabilize (f : Module.End K M) {k : ℕ}
    (hk : LinearMap.ker (f ^ k) = LinearMap.ker (f ^ (k + 1))) :
    ∀ m : ℕ, LinearMap.ker (f ^ (k + m)) = LinearMap.ker (f ^ k)
  | 0 => rfl
  | m + 1 => by
      have ih := ker_pow_stabilize f hk m
      refine le_antisymm ?_ (ker_pow_mono f (Nat.le_add_right k (m + 1)))
      intro x hx
      have h1 : f x ∈ LinearMap.ker (f ^ (k + m)) := by
        rw [LinearMap.mem_ker, ← Module.End.mul_apply, ← pow_succ]; exact LinearMap.mem_ker.mp hx
      rw [ih] at h1
      have h2 : x ∈ LinearMap.ker (f ^ (k + 1)) := by
        rw [LinearMap.mem_ker, pow_succ, Module.End.mul_apply]; exact LinearMap.mem_ker.mp h1
      rwa [← hk] at h2

private lemma ker_pow_finrank_eq_succ [FiniteDimensional K M] (f : Module.End K M) :
    LinearMap.ker (f ^ Module.finrank K M) = LinearMap.ker (f ^ (Module.finrank K M + 1)) := by
  set n := Module.finrank K M
  by_cases h : ∃ k < n, LinearMap.ker (f ^ k) = LinearMap.ker (f ^ (k + 1))
  · rcases h with ⟨k, hkn, hk⟩
    have h1 := ker_pow_stabilize f hk (n - k); have h2 := ker_pow_stabilize f hk (n - k + 1)
    rw [Nat.add_sub_of_le (le_of_lt hkn)] at h1
    rw [show k + (n - k + 1) = n + 1 by omega] at h2; exact h1.trans h2.symm
  · push Not at h
    have hstep : ∀ k ≤ n, k ≤ Module.finrank K (LinearMap.ker (f ^ k)) := by
      intro k; induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
          intro hkn
          have hlt := lt_of_le_of_ne (ker_pow_mono f (Nat.le_succ k)) (h k (Nat.lt_of_succ_le hkn))
          exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.le_of_succ_le hkn))
            (Submodule.finrank_lt_finrank_of_lt hlt))
    have htop : LinearMap.ker (f ^ n) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (hstep n le_rfl))
    refine le_antisymm (ker_pow_mono f (Nat.le_succ n)) ?_; rw [htop]; exact le_top

private lemma isCompl_ker_pow_range_pow_finrank [FiniteDimensional K M] (f : Module.End K M) :
    IsCompl (LinearMap.ker (f ^ Module.finrank K M)) (LinearMap.range (f ^ Module.finrank K M)) := by
  set n := Module.finrank K M
  have h2n := ker_pow_stabilize f (ker_pow_finrank_eq_succ f) n
  have hdisj : Disjoint (LinearMap.ker (f ^ n)) (LinearMap.range (f ^ n)) := by
    rw [disjoint_iff, eq_bot_iff]; rintro x ⟨hxK, y, hy⟩
    have hy2n : y ∈ LinearMap.ker (f ^ (n + n)) := by
      rw [LinearMap.mem_ker, pow_add, Module.End.mul_apply, hy]; exact LinearMap.mem_ker.mp hxK
    rw [h2n, LinearMap.mem_ker] at hy2n; exact hy.symm.trans hy2n
  refine isCompl_iff.mpr ⟨hdisj, ?_⟩
  rw [codisjoint_iff]; apply Submodule.eq_top_of_finrank_eq
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker (f ^ n)) (LinearMap.range (f ^ n))
  rw [disjoint_iff.mp hdisj, finrank_bot, add_zero] at hadd
  have hrn := LinearMap.finrank_range_add_finrank_ker (f ^ n); omega

omit [LieAlgebra K L] [LieModule K L M] in
/-- **Exact Casimir–Fitting Direct-Sum Decomposition (`LieSubmodule` Form):**
For any finite-dimensional `L`-module `M` and `C : M →ₗ⁅K, L⁆ M` with `n := Module.finrank K M`:
`IsCompl (lieEndPow C n).ker (lieEndPow C n).range`, `C` is nilpotent on `ker (C ^ n)`, and
`C` is bijective on `range (C ^ n)`. -/
theorem casimir_fitting_lieSubmodule_split [FiniteDimensional K M] (C : M →ₗ⁅K, L⁆ M) :
    let n := Module.finrank K M
    IsCompl (lieEndPow C n).ker (lieEndPow C n).range ∧
    IsNilpotent (lieEndRestrictKer C n).toLinearMap ∧
    Function.Bijective (lieEndRestrictRange C n) := by
  set n := Module.finrank K M; set f : Module.End K M := (C : M →ₗ[K] M)
  have hker : ((lieEndPow C n).ker : Submodule K M) = LinearMap.ker (f ^ n) := by
    rw [LieModuleHom.ker_toSubmodule, lieEndPow_toLinearMap]
  have hrange : ((lieEndPow C n).range : Submodule K M) = LinearMap.range (f ^ n) := by
    rw [LieModuleHom.toSubmodule_range, lieEndPow_toLinearMap]
  have hcompl : IsCompl (lieEndPow C n).ker (lieEndPow C n).range :=
    LieSubmodule.isCompl_toSubmodule.mp (by rw [hker, hrange]; exact isCompl_ker_pow_range_pow_finrank f)
  set gK : Module.End K (lieEndPow C n).ker := (lieEndRestrictKer C n).toLinearMap
  have hnilp : IsNilpotent gK := by
    refine ⟨n, ?_⟩; ext m
    have hpow : ∀ k : ℕ, ((gK ^ k) m).1 = (f ^ k) m.1 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
          rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
          change C ((gK ^ k) m).1 = C ((f ^ k) m.1); rw [ih]
    exact (hpow n).trans (LinearMap.mem_ker.mp (by rw [← hker]; exact m.2))
  have hinj : Function.Injective (lieEndRestrictRange C n).toLinearMap := by
    intro a b hab; apply Subtype.ext; set x : M := a.1 - b.1
    have hsub : f x = 0 := by rw [map_sub, sub_eq_zero]; exact congrArg Subtype.val hab
    have hmemK : x ∈ LinearMap.ker (f ^ n) := by
      by_cases hn : n = 0
      · have : Subsingleton M := Module.finrank_zero_iff.mp hn; exact Subsingleton.elim _ _
      · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
        rw [LinearMap.mem_ker, hk, pow_succ, Module.End.mul_apply, hsub, map_zero]
    have hmemR : x ∈ LinearMap.range (f ^ n) := by rw [← hrange]; exact sub_mem a.2 b.2
    exact sub_eq_zero.mp ((isCompl_ker_pow_range_pow_finrank f).disjoint.le_bot ⟨hmemK, hmemR⟩)
  exact ⟨hcompl, hnilp, ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩⟩

/-- **Casimir–Fitting Decomposition & Unconditional Whitehead Vanishing on `M_inv`:**
For EVERY `[LieAlgebra.IsKilling K L]` with finite basis `b` and EVERY finite-dimensional `M`,
`M = M_nilp ⊕ M_inv` as `LieSubmodule`s where `casimirOp b` is nilpotent on `M_nilp` and bijective
on `M_inv` — yielding unconditional `H¹(L, M_inv) = 0` and `H²(L, M_inv) = 0`. -/
theorem isKilling_invariant_submodule_complement_of_zero_casimir_trivial
    [LieAlgebra.IsKilling K L] {ι : Type*} [Fintype ι] [DecidableEq ι]
    [FiniteDimensional K M] (b : Module.Basis ι K L) :
    ∃ M_nilp M_inv : LieSubmodule K L M,
      IsCompl M_nilp M_inv ∧ IsNilpotent (casimirOp (M := M_nilp) b) ∧
      Function.Bijective (casimirOp (M := M_inv) b) ∧
      (∀ D : L →ₗ[K] M_inv, (∀ x y : L, D ⁅x, y⁆ = ⁅x, D y⁆ - ⁅y, D x⁆) →
        ∃ m₀ : M_inv, ∀ x : L, D x = ⁅x, m₀⁆) ∧
      (∀ ω : L →ₗ[K] L →ₗ[K] M_inv, IsCE2Cocycle ω → IsCE2Coboundary ω) := by
  let C := casimirOpLieHom (M := M) b; let n := Module.finrank K M
  obtain ⟨hcompl, hnilp, hbij⟩ := casimir_fitting_lieSubmodule_split C
  have hEqNilp : casimirOp (M := (lieEndPow C n).ker) b = (lieEndRestrictKer C n).toLinearMap := by
    ext m; exact casimirOp_coe_lieSubmodule b (lieEndPow C n).ker m
  have hEqInv : casimirOp (M := (lieEndPow C n).range) b = (lieEndRestrictRange C n).toLinearMap := by
    ext m; exact casimirOp_coe_lieSubmodule b (lieEndPow C n).range m
  rw [← hEqNilp] at hnilp
  have hbij' : Function.Bijective (casimirOp (M := (lieEndPow C n).range) b) := by rw [hEqInv]; exact hbij
  let e : (lieEndPow C n).range ≃ₗ[K] (lieEndPow C n).range := LinearEquiv.ofBijective _ hbij'
  exact ⟨(lieEndPow C n).ker, (lieEndPow C n).range, hcompl, hnilp, hbij',
    fun D hD => isKilling_whitehead_first_lemma_of_casimir_invertible b e (fun _ => rfl) D hD,
    fun ω hω => isKilling_whitehead_second_lemma_of_casimir_invertible b e (fun _ => rfl) ω hω⟩

/-- Finite-dimensional corollary: if `casimirOp b` is injective on `homVanishingOn W`, then
`W` admits a complementary `LieSubmodule` `U`. -/
theorem weyl_submodule_has_complement_of_casimir_inj
    [LieAlgebra.IsKilling K L] {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
    [FiniteDimensional K V] (b : Module.Basis ι K L) (W : LieSubmodule K L V)
    (hinj : Function.Injective (casimirOp (M := homVanishingOn W) b)) :
    ∃ U : LieSubmodule K L V, IsCompl W U :=
  weyl_submodule_has_complement_of_casimir_invertible b W ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
end CasimirFitting

/-! ### 4. Concrete Non-Vacuity Witnesses (`sl₂(ℚ)`) & Sharp Abelian Counterexample -/

section ConcreteWitnesses

/-- **Positive Witness 1 (`sl₂(ℚ)` Adjoint Extensions Split):**
Every extension of a trivial `sl (Fin 2) ℚ`-module by `sl (Fin 2) ℚ` splits into `IsCompl W U`. -/
theorem sl2_adjoint_extension_splits {V : Type*}
    [AddCommGroup V] [Module ℚ V] [LieRingModule (SpecialLinear.sl (Fin 2) ℚ) V]
    [LieModule ℚ (SpecialLinear.sl (Fin 2) ℚ) V]
    (W : LieSubmodule ℚ (SpecialLinear.sl (Fin 2) ℚ) V)
    (eW : W ≃ₗ⁅ℚ, SpecialLinear.sl (Fin 2) ℚ⁆ SpecialLinear.sl (Fin 2) ℚ)
    (hquot : ∀ (x : SpecialLinear.sl (Fin 2) ℚ) (v : V), ⁅x, v⁆ ∈ W) :
    ∃ U : LieSubmodule ℚ (SpecialLinear.sl (Fin 2) ℚ) V, IsCompl W U :=
  weyl_adjoint_trivialQuot_extension_splits W eW hquot

/-- Twisted `sl (Fin 2) ℚ`-module on `sl (Fin 2) ℚ × ℚ` with `⁅x, (y, t)⁆ = (⁅x, y⁆ + t • ⁅x, E⁆, 0)`. -/
def TwistedSL2Ext : Type := SpecialLinear.sl (Fin 2) ℚ × ℚ
instance : AddCommGroup TwistedSL2Ext := inferInstanceAs (AddCommGroup (SpecialLinear.sl (Fin 2) ℚ × ℚ))
instance : Module ℚ TwistedSL2Ext := inferInstanceAs (Module ℚ (SpecialLinear.sl (Fin 2) ℚ × ℚ))

instance : LieRingModule (SpecialLinear.sl (Fin 2) ℚ) TwistedSL2Ext where
  bracket x a := (⁅x, a.1⁆ + a.2 • ⁅x, sl2GenEK ℚ⁆, 0)
  add_lie x y a := Prod.ext (show ⁅x + y, a.1⁆ + a.2 • ⁅x + y, sl2GenEK ℚ⁆ =
    (⁅x, a.1⁆ + a.2 • ⁅x, sl2GenEK ℚ⁆) + (⁅y, a.1⁆ + a.2 • ⁅y, sl2GenEK ℚ⁆) by
    rw [add_lie, add_lie, smul_add]; abel) (show (0 : ℚ) = 0 + 0 by simp)
  lie_add x a b := Prod.ext (show ⁅x, a.1 + b.1⁆ + (a.2 + b.2) • ⁅x, sl2GenEK ℚ⁆ =
    (⁅x, a.1⁆ + a.2 • ⁅x, sl2GenEK ℚ⁆) + (⁅x, b.1⁆ + b.2 • ⁅x, sl2GenEK ℚ⁆) by
    rw [lie_add, add_smul]; abel) (show (0 : ℚ) = 0 + 0 by simp)
  leibniz_lie x y a := Prod.ext (show ⁅x, ⁅y, a.1⁆ + a.2 • ⁅y, sl2GenEK ℚ⁆⁆ + (0 : ℚ) • ⁅x, sl2GenEK ℚ⁆ =
    (⁅⁅x, y⁆, a.1⁆ + a.2 • ⁅⁅x, y⁆, sl2GenEK ℚ⁆) +
      (⁅y, ⁅x, a.1⁆ + a.2 • ⁅x, sl2GenEK ℚ⁆⁆ + (0 : ℚ) • ⁅y, sl2GenEK ℚ⁆) by
    rw [zero_smul, zero_smul, add_zero, add_zero, lie_add, lie_add, lie_smul, lie_smul,
      leibniz_lie x y a.1, leibniz_lie x y (sl2GenEK ℚ), smul_add]; abel) (show (0 : ℚ) = 0 + 0 by simp)

instance : LieModule ℚ (SpecialLinear.sl (Fin 2) ℚ) TwistedSL2Ext where
  smul_lie c x a := Prod.ext (show ⁅c • x, a.1⁆ + a.2 • ⁅c • x, sl2GenEK ℚ⁆ =
    c • (⁅x, a.1⁆ + a.2 • ⁅x, sl2GenEK ℚ⁆) by rw [smul_lie, smul_lie, smul_add, smul_comm])
    (show (0 : ℚ) = c * 0 by simp)
  lie_smul c x a := Prod.ext (show ⁅x, c • a.1⁆ + (c * a.2) • ⁅x, sl2GenEK ℚ⁆ =
    c • (⁅x, a.1⁆ + a.2 • ⁅x, sl2GenEK ℚ⁆) by rw [lie_smul, smul_add, mul_smul])
    (show (0 : ℚ) = c * 0 by simp)

/-- **Positive Witness 2:** in `TwistedSL2Ext`, `{0} × ℚ` is NOT `sl₂`-invariant
(`⁅H, (0, 1)⁆.1 ≠ 0`), yet `sl2_adjoint_extension_splits` produces a complementary `LieSubmodule` `U`. -/
theorem sl2_twisted_extension_splits_nontrivially :
    ∃ W : LieSubmodule ℚ (SpecialLinear.sl (Fin 2) ℚ) TwistedSL2Ext,
      (∃ U : LieSubmodule ℚ (SpecialLinear.sl (Fin 2) ℚ) TwistedSL2Ext, IsCompl W U) ∧
      (⁅sl2GenHK ℚ, ((0, 1) : TwistedSL2Ext)⁆ : TwistedSL2Ext).1 ≠ 0 := by
  let W : LieSubmodule ℚ (SpecialLinear.sl (Fin 2) ℚ) TwistedSL2Ext :=
    { toSubmodule :=
        { carrier := {a : TwistedSL2Ext | a.2 = 0}
          add_mem' := fun {a b} ha hb => by change a.2 + b.2 = 0; rw [ha, hb, add_zero]
          zero_mem' := rfl
          smul_mem' := fun c {a} ha => by change c * a.2 = 0; rw [ha, mul_zero] }
      lie_mem := fun {_ _} _ => rfl }
  let eW : W ≃ₗ⁅ℚ, SpecialLinear.sl (Fin 2) ℚ⁆ SpecialLinear.sl (Fin 2) ℚ :=
    { toFun := fun a => a.1.1, invFun := fun y => ⟨(y, 0), rfl⟩
      left_inv := fun ⟨⟨_, _⟩, ht⟩ => Subtype.ext (Prod.ext rfl ht.symm)
      right_inv := fun _ => rfl, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
      map_lie' := fun {x a} => by
        change ⁅x, a.1.1⁆ + a.1.2 • ⁅x, sl2GenEK ℚ⁆ = ⁅x, a.1.1⁆; rw [a.2, zero_smul, add_zero] }
  refine ⟨W, sl2_adjoint_extension_splits W eW (fun _ _ => rfl), fun h0 => ?_⟩
  have h01 := congrArg (fun M : SpecialLinear.sl (Fin 2) ℚ => M.val 0 1) h0
  change (⁅sl2GenHK ℚ, (0 : SpecialLinear.sl (Fin 2) ℚ)⁆ +
    (1 : ℚ) • ⁅sl2GenHK ℚ, sl2GenEK ℚ⁆).val 0 1 = 0 at h01
  rw [lie_zero, zero_add, one_smul, SpecialLinear.sl_bracket] at h01
  simp [sl2GenHK, sl2GenEK, Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- 2D Jordan-block module `ℚ²` for the 1D Abelian Lie algebra `ℚ` (`⁅a, v⁆ = (a • J) *ᵥ v`). -/
def Jordan2D : Type := Fin 2 → ℚ
instance : AddCommGroup Jordan2D := inferInstanceAs (AddCommGroup (Fin 2 → ℚ))
instance : Module ℚ Jordan2D := inferInstanceAs (Module ℚ (Fin 2 → ℚ))

section AbelianCounterexample
attribute [local instance 100] LieRing.ofAssociativeRing

private def jMul (a : ℚ) (u : Jordan2D) : Jordan2D :=
  (a • (![![0, 1], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℚ)) *ᵥ (u : Fin 2 → ℚ)
private lemma jMul0 (a : ℚ) (u : Jordan2D) : jMul a u 0 = a * u 1 := by
  change ((a • (![![0, 1], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℚ)) *ᵥ (u : Fin 2 → ℚ)) 0 = a * u 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply]
private lemma jMul1 (a : ℚ) (u : Jordan2D) : jMul a u 1 = 0 := by
  change ((a • (![![0, 1], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℚ)) *ᵥ (u : Fin 2 → ℚ)) 1 = 0
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply]
private lemma jExt {u v : Jordan2D} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v :=
  funext fun i => by fin_cases i; exact h0; exact h1

instance : LieRingModule ℚ Jordan2D where
  bracket a u := jMul a u
  add_lie a b u := jExt (by change jMul (a + b) u 0 = jMul a u 0 + jMul b u 0; rw [jMul0, jMul0, jMul0, add_mul])
    (by change jMul (a + b) u 1 = jMul a u 1 + jMul b u 1; rw [jMul1, jMul1, jMul1, add_zero])
  lie_add a u v := jExt (by change jMul a (u + v) 0 = jMul a u 0 + jMul a v 0; rw [jMul0, jMul0, jMul0]; exact mul_add a (u 1) (v 1))
    (by change jMul a (u + v) 1 = jMul a u 1 + jMul a v 1; rw [jMul1, jMul1, jMul1, add_zero])
  leibniz_lie a b u := jExt
    (by have h0 : ⁅a, b⁆ = (0 : ℚ) := by rw [Ring.lie_def, mul_comm, sub_self]
        change jMul a (jMul b u) 0 = jMul ⁅a, b⁆ u 0 + jMul b (jMul a u) 0; rw [h0, jMul0, jMul0, jMul0, jMul1, jMul1]; ring)
    (by change jMul a (jMul b u) 1 = jMul ⁅a, b⁆ u 1 + jMul b (jMul a u) 1; rw [jMul1, jMul1, jMul1, add_zero])

instance : LieModule ℚ ℚ Jordan2D where
  smul_lie c a u := jExt (by change jMul (c * a) u 0 = c * jMul a u 0; rw [jMul0, jMul0, mul_assoc])
    (by change jMul (c * a) u 1 = c * jMul a u 1; rw [jMul1, jMul1, mul_zero])
  lie_smul c a u := jExt (by change jMul a (c • u) 0 = c * jMul a u 0; rw [jMul0, jMul0]; exact mul_left_comm a c (u 1))
    (by change jMul a (c • u) 1 = c * jMul a u 1; rw [jMul1, jMul1, mul_zero])

/-- **Sharp Abelian Counterexample (`[LieAlgebra.IsKilling K L]` Is Essential):**
On the 1D Abelian Lie algebra `ℚ` acting on `ℚ²` (`Jordan2D`) by `![![0, 1], ![0, 0]]`, the 1D
`LieSubmodule` `W = span{e₀}` (`v 1 = 0`) has **NO complementary `LieSubmodule`** (`¬ ∃ U, IsCompl W U`). -/
theorem abelian_non_split_2d_rep_counterexample :
    ∃ W : LieSubmodule ℚ ℚ Jordan2D,
      (∃ w : Jordan2D, w ∈ W ∧ w ≠ 0) ∧ (¬ ∃ U : LieSubmodule ℚ ℚ Jordan2D, IsCompl W U) := by
  let e0 : Jordan2D := (![1, 0] : Fin 2 → ℚ); let e1 : Jordan2D := (![0, 1] : Fin 2 → ℚ)
  let W : LieSubmodule ℚ ℚ Jordan2D :=
    { toSubmodule :=
        { carrier := {u : Jordan2D | u 1 = 0}
          add_mem' := fun {u v} hu hv => by change u 1 + v 1 = 0; rw [hu, hv, add_zero]
          zero_mem' := rfl
          smul_mem' := fun c {u} hu => by change c * u 1 = 0; rw [hu, mul_zero] }
      lie_mem := fun {a u} _ => jMul1 a u }
  refine ⟨W, ⟨e0, rfl, fun h => by
    have h0 : (e0 : Fin 2 → ℚ) 0 = (0 : Fin 2 → ℚ) 0 := congrFun h 0; norm_num [e0] at h0⟩, ?_⟩
  rintro ⟨U, hWU⟩
  have htop : e1 ∈ (W : Submodule ℚ Jordan2D) ⊔ (U : Submodule ℚ Jordan2D) := by
    rw [(LieSubmodule.isCompl_toSubmodule.mpr hWU).codisjoint.eq_top]; trivial
  rcases Submodule.mem_sup.mp htop with ⟨w, hwW, u, huU, hwu⟩
  have hu1 : u 1 = 1 := by
    have h1 : w 1 + u 1 = (e1 : Fin 2 → ℚ) 1 := congrFun hwu 1
    rw [show w 1 = 0 from hwW, zero_add] at h1; exact h1
  have hmemU : ⁅(1 : ℚ), u⁆ ∈ U := U.lie_mem huU
  have heq : ⁅(1 : ℚ), u⁆ = e0 := jExt
    (by change jMul 1 u 0 = 1; rw [jMul0, one_mul, hu1]) (by change jMul 1 u 1 = 0; exact jMul1 1 u)
  rw [heq] at hmemU
  have hzero : e0 = 0 := (LieSubmodule.isCompl_toSubmodule.mpr hWU).disjoint.le_bot ⟨rfl, hmemU⟩
  have h0 : (e0 : Fin 2 → ℚ) 0 = (0 : Fin 2 → ℚ) 0 := congrFun hzero 0
  norm_num [e0] at h0
end AbelianCounterexample
end ConcreteWitnesses

end EverythingIsALie.Lie.Representations