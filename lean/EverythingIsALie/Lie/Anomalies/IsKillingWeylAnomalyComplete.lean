/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic
import EverythingIsALie.Lie.Anomalies.IsKillingChevalleyBridge

/-!
# Unconditional Mathlib `[LieAlgebra.IsKilling K L]` Weyl-Reflection Trace Invariance & `-1 ∈ W` Anomaly Vanishing

Connects Mathlib's native `LieAlgebra.IsKilling.rootSystem`, `IsSl2Triple`,
`RootPairing.coreflection`, and `RootPairing.weylGroup` directly to `repSymCubicTraceK`,
requiring no external weight-basis or root-space-decomposition hypotheses:

1. **Automatic Nilpotency of Root-Vector Actions (`Section 1`):** `isNilpotent_of_eigen_lie_bracket`
   proves via `ad_A (B ^ k) = (k * c) • B ^ k` and linear independence of distinct-eigenvalue
   eigenvectors in finite-dimensional `Module.End K V` that `[A, B] = c • B` (`c ≠ 0`) forces
   `IsNilpotent B` over ANY `[Field K] [CharZero K]` and ANY `[FiniteDimensional K V]` (no `IsAlgClosed`
   needed). Consequently `isSl2Triple_rep_nilpotent` yields `IsNilpotent (ρ e) ∧ IsNilpotent (ρ f)`
   for every `IsSl2Triple h e f`.
2. **General `CharZero` Field Lift of Chevalley Weyl Conjugation (`Section 2`):** lifts `nilpExp` /
   `sl2WeylElem` from `ℚ` to any `[Field K] [CharZero K]` (`nilpExpK`, `sl2WeylEquivK : V ≃ₗ[K] V`),
   proves `sl2Triple_weyl_conj_cartan` (`w_α.conj (ρ x) = ρ (x - a • h_α)`) and
   `sl2Triple_weyl_conj_cartan_trace` (`Tr_V((ρ (x - a • h_α))^m) = Tr_V((ρ x)^m)`).
3. **Unconditional Weyl-Group Invariance & `-1 ∈ W` Off-Cartan Anomaly Vanishing (`Section 3`):**
   proves `isKilling_cartan_trace_pow_weyl_invariant` and `isKilling_cartan_trace_cube_weyl_invariant`
   across Mathlib's `W := (IsKilling.rootSystem H).weylGroup`, establishes the weight/coweight duality
   `rootSystem_coweightMap_eq_neg_iff`, and composes with `isKilling_neg_cartan_cubic_vanishes` to
   prove `isKilling_neg_one_in_weyl_all_reps_anomaly_free` (and `_of_isAlgClosed` over `ℂ`).
4. **Concrete Non-Vacuity Instantiation (`Section 4`):** proves `-1 ∈ W` on Mathlib's
   `SpecialLinear.sl (Fin 2) K` (`sl2_neg_one_in_weylGroup`) and deduces
   `sl2_all_fin_dim_reps_anomaly_free` unconditionally for every finite-dimensional representation
   `ρ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V`, instantiated on the 2D standard rep.
-/

namespace EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Algebras
open scoped Matrix
open LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Automatic Nilpotency of Eigen-Bracket Operators over Any `CharZero` Field -/

section AutomaticNilpotency

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]

/-- **Automatic Nilpotency from Eigen-Commutator:** Over any `[Field K] [CharZero K]` and any
finite-dimensional `V`, if `A * B - B * A = c • B` with `c ≠ 0`, then `B` is nilpotent.
Proved directly via `ad_A (B ^ k) = (k * c) • B ^ k` and linear independence of eigenvectors
with distinct eigenvalues inside the finite-dimensional space `Module.End K V`. -/
theorem isNilpotent_of_eigen_lie_bracket [FiniteDimensional K V]
    {A B : Module.End K V} {c : K} (hc : c ≠ 0) (hAB : A * B - B * A = c • B) :
    IsNilpotent B := by
  let adA : Module.End K (Module.End K V) :=
    { toFun := fun X => A * X - X * A
      map_add' := fun X Y => by simp only [mul_add, add_mul]; abel
      map_smul' := fun r X => by
        simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc, RingHom.id_apply, smul_sub] }
  have hpow : ∀ k : ℕ, adA (B ^ k) = ((k : K) * c) • B ^ k := by
    intro k; induction k with
    | zero => change A * 1 - 1 * A = _; simp
    | succ k ih =>
      have hstep : adA (B ^ (k + 1)) = adA (B ^ k) * B + B ^ k * (A * B - B * A) := by
        change A * (B ^ k * B) - (B ^ k * B) * A = (A * B ^ k - B ^ k * A) * B + B ^ k * (A * B - B * A)
        simp only [sub_mul, mul_sub, mul_assoc]; abel
      rw [hstep, ih, hAB, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← add_smul, ← pow_succ]
      congr 1; push_cast; ring
  by_contra hnot
  have hne : ∀ k : ℕ, B ^ k ≠ 0 := fun k hk => hnot ⟨k, hk⟩
  let n : ℕ := Module.finrank K (Module.End K V) + 1
  let μ : Fin n → K := fun i => (i.1 : K) * c
  let v : Fin n → Module.End K V := fun i => B ^ i.1
  have hμ : Function.Injective μ := fun i j hij =>
    Fin.ext (Nat.cast_injective (mul_right_cancel₀ hc hij))
  have heig : ∀ i : Fin n, adA.HasEigenvector (μ i) (v i) := fun i =>
    ⟨Module.End.mem_eigenspace_iff.mpr (hpow i.1), hne i.1⟩
  have hli : LinearIndependent K v := adA.eigenvectors_linearIndependent' μ hμ v heig
  have hcard : Fintype.card (Fin n) ≤ Module.finrank K (Module.End K V) :=
    hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  omega

/-- Every finite-dimensional representation of a Lie algebra over `[Field K] [CharZero K]` maps the
raising and lowering operators `e, f` of any Mathlib `IsSl2Triple h e f` to nilpotent endomorphisms. -/
theorem isSl2Triple_rep_nilpotent
    {L : Type*} [LieRing L] [LieAlgebra K L] [FiniteDimensional K V]
    (ρ : L →ₗ⁅K⁆ Module.End K V) {h e f : L} (ht : IsSl2Triple h e f) :
    IsNilpotent (ρ e) ∧ IsNilpotent (ρ f) := by
  have hE : ρ h * ρ e - ρ e * ρ h = (2 : K) • ρ e := by
    have := congrArg ρ (ht.lie_h_e_smul (R := K))
    simpa [LieHom.map_lie, LieRing.of_associative_ring_bracket, map_smul] using this
  have hF : ρ h * ρ f - ρ f * ρ h = (-2 : K) • ρ f := by
    have := congrArg ρ (ht.lie_lie_smul_f (R := K))
    simpa [LieHom.map_lie, LieRing.of_associative_ring_bracket, map_smul, neg_smul] using this
  exact ⟨isNilpotent_of_eigen_lie_bracket (by norm_num : (2 : K) ≠ 0) hE,
    isNilpotent_of_eigen_lie_bracket (by norm_num : (-2 : K) ≠ 0) hF⟩

end AutomaticNilpotency

/-! ### 2. `CharZero` Field Lift of Nilpotent `sl₂`-Triple Weyl Conjugation -/

section FieldSL2Weyl

variable (K : Type*) [Field K]

/-- Truncated exponential `∑_{k < N} (k!)⁻¹ • X^k` in any `K`-algebra `A`. -/
def nilpExpK {A : Type*} [Ring A] [Algebra K A] (N : ℕ) (X : A) : A :=
  ∑ k ∈ Finset.range N, ((Nat.factorial k : K)⁻¹) • X ^ k

/-- Chevalley Weyl element `w = exp(E) exp(-F) exp(E)` in any `K`-algebra `A`. -/
def sl2WeylElemK {A : Type*} [Ring A] [Algebra K A] (N : ℕ) (E F : A) : A :=
  nilpExpK K N E * nilpExpK K N (-F) * nilpExpK K N E

/-- Explicit inverse `w⁻¹ = exp(-E) exp(F) exp(-E)` of `sl2WeylElemK`. -/
def sl2WeylElemInvK {A : Type*} [Ring A] [Algebra K A] (N : ℕ) (E F : A) : A :=
  nilpExpK K N (-E) * nilpExpK K N F * nilpExpK K N (-E)

private lemma nilpExpK_eq_rat [CharZero K] {A : Type*} [Ring A] [Algebra K A] (N : ℕ) (X : A) :
    let _ : Algebra ℚ A := Algebra.compHom A (algebraMap ℚ K)
    nilpExpK K N X = nilpExp N X := by
  let _ : Algebra ℚ A := Algebra.compHom A (algebraMap ℚ K)
  unfold nilpExpK nilpExp
  refine Finset.sum_congr rfl fun k _ => ?_
  change ((Nat.factorial k : K)⁻¹) • X ^ k = algebraMap ℚ K ((Nat.factorial k : ℚ)⁻¹) • X ^ k
  simp [map_inv₀]

theorem sl2_weyl_element_mul_inv_K [CharZero K] {A : Type*} [Ring A] [Algebra K A]
    {N : ℕ} {E F : A} (hE : E ^ N = 0) (hF : F ^ N = 0) :
    sl2WeylElemK K N E F * sl2WeylElemInvK K N E F = 1 ∧
      sl2WeylElemInvK K N E F * sl2WeylElemK K N E F = 1 := by
  let _ : Algebra ℚ A := Algebra.compHom A (algebraMap ℚ K)
  simpa only [sl2WeylElemK, sl2WeylElemInvK, sl2WeylElem, sl2WeylElemInv, nilpExpK_eq_rat K] using
    sl2_weyl_element_mul_inv (A := A) hE hF

theorem sl2_weyl_element_conj_H_K [CharZero K] {A : Type*} [Ring A] [Algebra K A]
    {N : ℕ} {H E F : A}
    (hHE : H * E - E * H = (2 : K) • E) (hHF : H * F - F * H = -(2 : K) • F)
    (hEF : E * F - F * E = H) (hEN : E ^ N = 0) (hFN : F ^ N = 0) :
    sl2WeylElemK K N E F * H * sl2WeylElemInvK K N E F = -H := by
  let _ : Algebra ℚ A := Algebra.compHom A (algebraMap ℚ K)
  have hHEq : H * E - E * H = (2 : ℚ) • E := by
    change H * E - E * H = algebraMap ℚ K (2 : ℚ) • E; simpa using hHE
  have hHFq : H * F - F * H = -(2 : ℚ) • F := by
    change H * F - F * H = algebraMap ℚ K (-(2 : ℚ)) • F; simpa [neg_smul] using hHF
  simpa only [sl2WeylElemK, sl2WeylElemInvK, sl2WeylElem, sl2WeylElemInv, nilpExpK_eq_rat K] using
    sl2_weyl_element_conj_H (A := A) hHEq hHFq hEF hEN hFN

theorem sl2_weyl_element_conj_comm_K [CharZero K] {A : Type*} [Ring A] [Algebra K A]
    {N : ℕ} {E F C : A}
    (hEN : E ^ N = 0) (hFN : F ^ N = 0) (hCE : C * E = E * C) (hCF : C * F = F * C) :
    sl2WeylElemK K N E F * C * sl2WeylElemInvK K N E F = C := by
  let _ : Algebra ℚ A := Algebra.compHom A (algebraMap ℚ K)
  simpa only [sl2WeylElemK, sl2WeylElemInvK, sl2WeylElem, sl2WeylElemInv, nilpExpK_eq_rat K] using
    sl2_weyl_element_conj_comm (A := A) hEN hFN hCE hCF

/-- Invertible Chevalley Weyl-reflection operator `w_α = exp(E) exp(-F) exp(E) : V ≃ₗ[K] V`. -/
def sl2WeylEquivK [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]
    {N : ℕ} {E F : Module.End K V} (hE : E ^ N = 0) (hF : F ^ N = 0) : V ≃ₗ[K] V :=
  LinearEquiv.ofLinearMap (sl2WeylElemK K N E F) (sl2WeylElemInvK K N E F)
    (sl2_weyl_element_mul_inv_K K hE hF).1 (sl2_weyl_element_mul_inv_K K hE hF).2

private lemma sl2WeylEquivK_conj [CharZero K] {V : Type*} [AddCommGroup V] [Module K V]
    {N : ℕ} {E F : Module.End K V} (hE : E ^ N = 0) (hF : F ^ N = 0) (X : Module.End K V) :
    (sl2WeylEquivK K hE hF).conj X = sl2WeylElemK K N E F * X * sl2WeylElemInvK K N E F := by
  ext v; rfl

private lemma linearEquiv_conj_pow {V : Type*} [AddCommGroup V] [Module K V]
    (e : V ≃ₗ[K] V) (X : Module.End K V) (m : ℕ) :
    e.conj (X ^ m) = (e.conj X) ^ m := by
  induction m with
  | zero => ext v; simp [LinearEquiv.conj_apply]
  | succ m ih =>
    rw [pow_succ, pow_succ, ← ih]
    ext v; simp [LinearEquiv.conj_apply]

/-- **Coordinate-Free `sl₂`-Triple Weyl Conjugation over Any `[Field K] [CharZero K]`:**
If `(h_α, e, f)` is an `IsSl2Triple` in `L` and `x : L` satisfies `⁅x, e⁆ = a • e`, `⁅x, f⁆ = (-a) • f`,
then for any finite-dimensional representation `ρ : L →ₗ⁅K⁆ Module.End K V`, there is an invertible
operator `w : V ≃ₗ[K] V` (the Chevalley exponential `exp(ρ e) exp(-ρ f) exp(ρ e)`) such that
`w.conj (ρ x) = ρ (x - a • h_α)`. -/
theorem sl2Triple_weyl_conj_cartan [CharZero K]
    {L V : Type*} [LieRing L] [LieAlgebra K L] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : L →ₗ⁅K⁆ Module.End K V) {h_α e f : L} (ht : IsSl2Triple h_α e f) :
    ∃ w : V ≃ₗ[K] V, ∀ (x : L) (a : K), ⁅x, e⁆ = a • e → ⁅x, f⁆ = (-a) • f →
      w.conj (ρ x) = ρ (x - a • h_α) := by
  obtain ⟨⟨nE, hnE⟩, ⟨nF, hnF⟩⟩ := isSl2Triple_rep_nilpotent ρ ht
  let N : ℕ := max nE nF
  have hEN : (ρ e) ^ N = 0 := by
    rw [show N = nE + (N - nE) by omega, pow_add, hnE, zero_mul]
  have hFN : (ρ f) ^ N = 0 := by
    rw [show N = nF + (N - nF) by omega, pow_add, hnF, zero_mul]
  have hHE : ρ h_α * ρ e - ρ e * ρ h_α = (2 : K) • ρ e := by
    have := congrArg ρ (ht.lie_h_e_smul (R := K))
    simpa [LieHom.map_lie, LieRing.of_associative_ring_bracket, map_smul] using this
  have hHF : ρ h_α * ρ f - ρ f * ρ h_α = -(2 : K) • ρ f := by
    have := congrArg ρ (ht.lie_lie_smul_f (R := K))
    simpa [LieHom.map_lie, LieRing.of_associative_ring_bracket, map_smul, neg_smul] using this
  have hEF : ρ e * ρ f - ρ f * ρ e = ρ h_α := by
    have := congrArg ρ ht.lie_e_f
    simpa [LieHom.map_lie, LieRing.of_associative_ring_bracket] using this
  refine ⟨sl2WeylEquivK K hEN hFN, fun x a hxe hxf => ?_⟩
  let xperp : L := x - (a / 2) • h_α
  have hperpE : ρ xperp * ρ e = ρ e * ρ xperp := by
    have hbr : ⁅xperp, e⁆ = 0 := by
      simp only [xperp, sub_lie, smul_lie, hxe, ht.lie_h_e_smul (R := K), smul_smul]
      rw [div_mul_cancel₀ a (by norm_num : (2 : K) ≠ 0), sub_self]
    have h0 := congrArg ρ hbr
    simp only [LieHom.map_lie, LieRing.of_associative_ring_bracket, map_zero] at h0
    exact sub_eq_zero.mp h0
  have hperpF : ρ xperp * ρ f = ρ f * ρ xperp := by
    have hbr : ⁅xperp, f⁆ = 0 := by
      simp only [xperp, sub_lie, smul_lie, hxf, ht.lie_lie_smul_f (R := K), smul_neg, smul_smul,
        sub_neg_eq_add]
      rw [div_mul_cancel₀ a (by norm_num : (2 : K) ≠ 0), neg_smul, neg_add_cancel]
    have h0 := congrArg ρ hbr
    simp only [LieHom.map_lie, LieRing.of_associative_ring_bracket, map_zero] at h0
    exact sub_eq_zero.mp h0
  have hx_eq : x = (a / 2) • h_α + xperp := by
    simp only [xperp, add_sub_cancel]
  have hrefl_eq : x - a • h_α = -((a / 2) • h_α) + xperp := by
    have h2 : a = a / 2 + a / 2 := by ring
    simp only [xperp]
    conv_lhs => rw [h2, add_smul]
    abel
  rw [sl2WeylEquivK_conj, hrefl_eq]
  conv_lhs => rw [hx_eq]
  rw [map_add, map_add, map_neg, map_smul, mul_add, add_mul,
    Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    sl2_weyl_element_conj_H_K K hHE hHF hEF hEN hFN,
    sl2_weyl_element_conj_comm_K K hEN hFN hperpE hperpF, smul_neg]

/-- **Trace Invariance under `sl₂`-Triple Weyl Reflection (All Powers `m : ℕ`):**
`Tr_V((ρ (x - a • h_α))^m) = Tr_V((ρ x)^m)` (and in particular for `m = 3`). -/
theorem sl2Triple_weyl_conj_cartan_trace [CharZero K]
    {L V : Type*} [LieRing L] [LieAlgebra K L] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : L →ₗ⁅K⁆ Module.End K V) {h_α e f : L} (ht : IsSl2Triple h_α e f)
    (x : L) (a : K) (hxe : ⁅x, e⁆ = a • e) (hxf : ⁅x, f⁆ = (-a) • f) (m : ℕ) :
    LinearMap.trace K V ((ρ (x - a • h_α)) ^ m) = LinearMap.trace K V ((ρ x) ^ m) := by
  obtain ⟨w, hw⟩ := sl2Triple_weyl_conj_cartan K ρ ht
  rw [← hw x a hxe hxf, ← linearEquiv_conj_pow K w (ρ x) m, LinearMap.trace_conj' ((ρ x) ^ m) w]

end FieldSL2Weyl

/-! ### 3. Unconditional Mathlib `[LieAlgebra.IsKilling K L]` Weyl Invariance & `-1 ∈ W` Vanishing -/

section IsKillingWeylInvariance

variable {K L V : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
variable [AddCommGroup V] [Module K V]

/-- **Single Root Coreflection Conjugation on `[LieAlgebra.IsKilling K L]`:**
For every root `α : H.root`, the Chevalley operator `w_α = exp(ρ e) exp(-ρ f) exp(ρ e) : V ≃ₗ[K] V`
conjugates `ρ h` to `ρ (s_α h)` for ALL `h : H`, where `s_α = (IsKilling.rootSystem H).coreflection α`. -/
theorem isKilling_coreflection_conj_cartan
    [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
    [FiniteDimensional K V] (ρ : L →ₗ⁅K⁆ Module.End K V) (α : H.root) :
    ∃ U : V ≃ₗ[K] V, ∀ h : H,
      U.conj (ρ (h : L)) = ρ (((LieAlgebra.IsKilling.rootSystem H).coreflection α h : H) : L) := by
  have hα : α.1.IsNonZero := H.isNonZero_coe_root α
  obtain ⟨h_α, e, f, ht, he, hf⟩ :=
    LieAlgebra.IsKilling.exists_isSl2Triple_of_weight_isNonZero hα
  have hh_eq : h_α = (LieAlgebra.IsKilling.coroot α.1 : L) := ht.h_eq_coroot hα he hf
  obtain ⟨U, hU⟩ := sl2Triple_weyl_conj_cartan K ρ ht
  refine ⟨U, fun h => ?_⟩
  have hxe : ⁅(h : L), e⁆ = α.1 h • e :=
    LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace he h
  have hxf : ⁅(h : L), f⁆ = (-(α.1 h)) • f := by
    simpa [Pi.neg_apply] using LieAlgebra.IsKilling.lie_eq_smul_of_mem_rootSpace hf h
  have hcorefl :
      (((LieAlgebra.IsKilling.rootSystem H).coreflection α h : H) : L) =
        (h : L) - α.1 h • h_α := by
    rw [RootPairing.coreflection_apply, hh_eq]; rfl
  rw [hcorefl]
  exact hU (h : L) (α.1 h) hxe hxf

/-- **Full Weyl-Group Simultaneous Conjugation on `H` (`U_w ∈ GL(V)`):**
For EVERY `w ∈ (IsKilling.rootSystem H).weylGroup`, there exists a single invertible operator
`U : V ≃ₗ[K] V` conjugating `ρ h` to `ρ (w.coweightMap h)` simultaneously for ALL `h : H`. -/
theorem isKilling_weyl_conj_cartan
    [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
    [FiniteDimensional K V] (ρ : L →ₗ⁅K⁆ Module.End K V) :
    ∀ w ∈ (LieAlgebra.IsKilling.rootSystem H).weylGroup,
      ∃ U : V ≃ₗ[K] V, ∀ h : H, U.conj (ρ (h : L)) = ρ ((w.coweightMap h : H) : L) := by
  intro w hw
  induction hw using RootPairing.weylGroup.induction with
  | mem α => exact isKilling_coreflection_conj_cartan H ρ α
  | one => exact ⟨LinearEquiv.refl K V, fun h => by ext v; rfl⟩
  | mul w₁ w₂ _ _ ih₁ ih₂ =>
    obtain ⟨U₁, hU₁⟩ := ih₁
    obtain ⟨U₂, hU₂⟩ := ih₂
    refine ⟨U₁.trans U₂, fun h => ?_⟩
    have hcomp : (U₁.trans U₂).conj (ρ (h : L)) = U₂.conj (U₁.conj (ρ (h : L))) := by
      ext v; rfl
    rw [hcomp, hU₁ h, hU₂ (w₁.coweightMap h)]; rfl

/-- **Single Root Coreflection Trace Invariance on `[LieAlgebra.IsKilling K L]`:**
For every root `α : H.root`, every `h : H`, and every power `m : ℕ`,
`Tr_V((ρ (s_α h))^m) = Tr_V((ρ h)^m)`, where `s_α = (IsKilling.rootSystem H).coreflection α`. -/
theorem isKilling_cartan_trace_pow_coreflection_invariant
    [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
    [FiniteDimensional K V] (ρ : L →ₗ⁅K⁆ Module.End K V)
    (α : H.root) (h : H) (m : ℕ) :
    LinearMap.trace K V ((ρ (((LieAlgebra.IsKilling.rootSystem H).coreflection α h : H) : L)) ^ m) =
      LinearMap.trace K V ((ρ (h : L)) ^ m) := by
  obtain ⟨U, hU⟩ := isKilling_coreflection_conj_cartan H ρ α
  rw [← hU h, ← linearEquiv_conj_pow K U (ρ (h : L)) m, LinearMap.trace_conj' ((ρ (h : L)) ^ m) U]

/-- **Unconditional Mathlib Weyl-Group Trace Invariance (All Powers `m : ℕ`):**
For EVERY finite-dimensional `[LieAlgebra.IsKilling K L]`, EVERY splitting Cartan `H`, EVERY
finite-dimensional representation `ρ : L →ₗ⁅K⁆ Module.End K V`, and EVERY element
`w ∈ (IsKilling.rootSystem H).weylGroup`,
`Tr_V((ρ (w.coweightMap h))^m) = Tr_V((ρ h)^m)` for all `h : H`. -/
theorem isKilling_cartan_trace_pow_weyl_invariant
    [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
    [FiniteDimensional K V] (ρ : L →ₗ⁅K⁆ Module.End K V) (m : ℕ) :
    ∀ w ∈ (LieAlgebra.IsKilling.rootSystem H).weylGroup, ∀ h : H,
      LinearMap.trace K V ((ρ ((w.coweightMap h : H) : L)) ^ m) =
        LinearMap.trace K V ((ρ (h : L)) ^ m) := by
  intro w hw h
  obtain ⟨U, hU⟩ := isKilling_weyl_conj_cartan H ρ w hw
  rw [← hU h, ← linearEquiv_conj_pow K U (ρ (h : L)) m, LinearMap.trace_conj' ((ρ (h : L)) ^ m) U]

/-- **Headline Theorem 1 (Unconditional Weyl-Group Cubic-Trace Invariance on `[IsKilling]`):**
`∀ w ∈ (IsKilling.rootSystem H).weylGroup, ∀ h : H, Tr_V((ρ (w.coweightMap h))³) = Tr_V((ρ h)³)`. -/
theorem isKilling_cartan_trace_cube_weyl_invariant
    [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
    [FiniteDimensional K V] (ρ : L →ₗ⁅K⁆ Module.End K V) :
    ∀ w ∈ (LieAlgebra.IsKilling.rootSystem H).weylGroup, ∀ h : H,
      LinearMap.trace K V ((ρ ((w.coweightMap h : H) : L)) ^ 3) =
        LinearMap.trace K V ((ρ (h : L)) ^ 3) :=
  isKilling_cartan_trace_pow_weyl_invariant H ρ 3

/-- Duality equivalence between "`w = -1` on the Cartan subalgebra `H`" and "`w = -1` on the weight
space `Module.Dual K H`" for any automorphism `w` of `IsKilling.rootSystem H`. -/
theorem rootSystem_coweightMap_eq_neg_iff
    [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
    (w : RootPairing.Aut (LieAlgebra.IsKilling.rootSystem H)) :
    (∀ h : H, w.coweightMap h = -h) ↔ (∀ α : Module.Dual K H, w • α = -α) := by
  let P := LieAlgebra.IsKilling.rootSystem H
  constructor
  · intro hc α
    ext h
    have ht := LinearMap.congr_fun (w.toHom.weight_coweight_transpose_apply P P h) α
    change (w • α) h = α (w.coweightMap h) at ht
    rw [ht, hc h, map_neg]; rfl
  · intro hw h
    apply P.flip.toPerfPair.injective
    ext α
    have ht := LinearMap.congr_fun (w.toHom.weight_coweight_transpose_apply P P h) α
    change (w • α) h = α (w.coweightMap h) at ht
    change α (w.coweightMap h) = α (-h)
    rw [← ht, hw α, LinearMap.neg_apply, map_neg]

/-- **Headline Theorem 2 (`-1 ∈ W` Full Off-Cartan Cubic Anomaly Vanishing — Coweight Form):**
If `W = (IsKilling.rootSystem H).weylGroup` contains an element acting as `-id` on `H`, then for
EVERY finite-dimensional representation `ρ : L →ₗ⁅K⁆ Module.End K V` (no weight-basis, no
`RootSL2Triple`, no `RootSpaceDecomp` hypothesis!) and ALL `x y z : L`:
`repSymCubicTraceK K ρ x y z = 0 ∧ Tr_V((ρ x)³) = 0`. -/
theorem isKilling_neg_one_in_weyl_all_reps_anomaly_free_of_coweight
    [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
    (hNegW : ∃ w ∈ (LieAlgebra.IsKilling.rootSystem H).weylGroup,
      ∀ h : H, w.coweightMap h = -h)
    [FiniteDimensional K V] (ρ : L →ₗ⁅K⁆ Module.End K V) :
    (∀ x y z : L, repSymCubicTraceK K ρ x y z = 0) ∧
      (∀ x : L, LinearMap.trace K V ((ρ x) ^ 3) = 0) := by
  obtain ⟨w, hwW, hwNeg⟩ := hNegW
  refine isKilling_neg_cartan_cubic_vanishes H ρ fun h hh => ?_
  have hinv := isKilling_cartan_trace_cube_weyl_invariant H ρ w hwW ⟨h, hh⟩
  simpa [hwNeg ⟨h, hh⟩] using hinv

/-- **Headline Theorem 3 (Unconditional `-1 ∈ W` Full Off-Cartan Cubic Anomaly Vanishing):**
If `W = (IsKilling.rootSystem H).weylGroup` contains `-1` on the weight space `Module.Dual K H`,
then EVERY finite-dimensional representation `ρ : L →ₗ⁅K⁆ Module.End K V` has identically vanishing
symmetrized cubic anomaly trace `repSymCubicTraceK K ρ x y z = 0` and `Tr_V((ρ x)³) = 0` on all of `L`. -/
theorem isKilling_neg_one_in_weyl_all_reps_anomaly_free
    [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
    (hNegW : ∃ w ∈ (LieAlgebra.IsKilling.rootSystem H).weylGroup,
      ∀ α : Module.Dual K H, w • α = -α)
    [FiniteDimensional K V] (ρ : L →ₗ⁅K⁆ Module.End K V) :
    (∀ x y z : L, repSymCubicTraceK K ρ x y z = 0) ∧
      (∀ x : L, LinearMap.trace K V ((ρ x) ^ 3) = 0) := by
  obtain ⟨w, hwW, hwNeg⟩ := hNegW
  exact isKilling_neg_one_in_weyl_all_reps_anomaly_free_of_coweight H
    ⟨w, hwW, (rootSystem_coweightMap_eq_neg_iff H w).mpr hwNeg⟩ ρ

/-- Over any algebraically closed `CharZero` field (such as `ℂ`), `IsTriangularizable` is automatic. -/
theorem isKilling_neg_one_in_weyl_all_reps_anomaly_free_of_isAlgClosed
    [IsAlgClosed K] [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
    (hNegW : ∃ w ∈ (LieAlgebra.IsKilling.rootSystem H).weylGroup,
      ∀ α : Module.Dual K H, w • α = -α)
    [FiniteDimensional K V] (ρ : L →ₗ⁅K⁆ Module.End K V) :
    (∀ x y z : L, repSymCubicTraceK K ρ x y z = 0) ∧
      (∀ x : L, LinearMap.trace K V ((ρ x) ^ 3) = 0) :=
  isKilling_neg_one_in_weyl_all_reps_anomaly_free H hNegW ρ

/-- **All Odd-Degree Cartan Anomaly Vanishing when `-1 ∈ W`:**
For EVERY odd degree `2 * k + 1` (covering 4D cubic `k = 1`, 6D/8D/10D higher-dimensional odd
Casimir traces `k ≥ 2`) and EVERY finite-dimensional `ρ`, `Tr_V((ρ h)^(2k+1)) = 0` on `H`. -/
theorem isKilling_cartan_trace_odd_pow_eq_zero_of_neg_one_in_weyl
    [FiniteDimensional K L] [LieAlgebra.IsKilling K L]
    (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [LieModule.IsTriangularizable K H L]
    (hNegW : ∃ w ∈ (LieAlgebra.IsKilling.rootSystem H).weylGroup,
      ∀ α : Module.Dual K H, w • α = -α)
    [FiniteDimensional K V] (ρ : L →ₗ⁅K⁆ Module.End K V) (k : ℕ) (h : H) :
    LinearMap.trace K V ((ρ (h : L)) ^ (2 * k + 1)) = 0 := by
  obtain ⟨w, hwW, hwNeg⟩ := hNegW
  have hcNeg := (rootSystem_coweightMap_eq_neg_iff H w).mpr hwNeg h
  have hinv := isKilling_cartan_trace_pow_weyl_invariant H ρ (2 * k + 1) w hwW h
  rw [hcNeg, show ((-h : H) : L) = -(h : L) from rfl, map_neg, Odd.neg_pow ⟨k, rfl⟩, map_neg] at hinv
  have h2 : (2 : K) * LinearMap.trace K V ((ρ (h : L)) ^ (2 * k + 1)) = 0 := by
    calc (2 : K) * LinearMap.trace K V ((ρ (h : L)) ^ (2 * k + 1))
        = LinearMap.trace K V ((ρ (h : L)) ^ (2 * k + 1)) -
            (-LinearMap.trace K V ((ρ (h : L)) ^ (2 * k + 1))) := by ring
      _ = 0 := by rw [hinv, sub_self]
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

end IsKillingWeylInvariance

/-! ### 4. Concrete Non-Vacuity Instantiation: `SpecialLinear.sl (Fin 2) K` & `sl (Fin 2) ℂ` -/

section ConcreteSL2Complete

/-- For ANY `[Field K] [CharZero K]`, Mathlib's `WeylGroup` of `SpecialLinear.sl (Fin 2) K`
relative to the diagonal Cartan `sl2CartanLie K` contains `-1` (realized by the unique root reflection). -/
theorem sl2_neg_one_in_weylGroup (K : Type*) [Field K] [CharZero K] :
    ∃ w ∈ (LieAlgebra.IsKilling.rootSystem (sl2CartanLie K)).weylGroup,
      ∀ α : Module.Dual K (sl2CartanLie K), w • α = -α := by
  let P := LieAlgebra.IsKilling.rootSystem (sl2CartanLie K)
  let h₀ : sl2CartanLie K := ⟨sl2GenHK K, Submodule.subset_span rfl⟩
  have hh₀_ne : h₀ ≠ 0 := by
    intro h0
    have hval := congrArg (fun x : sl2CartanLie K => x.1.1 0 0) h0
    simp [h₀, sl2GenHK] at hval
  have hnonempty : Nonempty (sl2CartanLie K).root := by
    by_contra hempty
    have hbot : Submodule.span K (Set.range P.coroot) = ⊥ := by
      have hr : Set.range P.coroot = ∅ := Set.range_eq_empty_iff.mpr (not_nonempty_iff.mp hempty)
      rw [hr, Submodule.span_empty]
    have htop : Submodule.span K (Set.range P.coroot) = ⊤ :=
      RootPairing.IsRootSystem.span_coroot_eq_top (P := P)
    have hmem : h₀ ∈ (⊥ : Submodule K (sl2CartanLie K)) := by
      rw [← hbot, htop]; trivial
    exact hh₀_ne (by simpa using hmem)
  obtain ⟨α⟩ := hnonempty
  refine ⟨RootPairing.Equiv.reflection P α, P.reflection_mem_weylGroup α, ?_⟩
  rw [← rootSystem_coweightMap_eq_neg_iff (sl2CartanLie K)]
  intro h
  have hcor_ne : P.coroot α ≠ 0 := by
    intro hc0
    have h2 : P.toLinearMap (P.root α) (P.coroot α) = 2 := P.root_coroot_two α
    rw [hc0, map_zero] at h2
    exact (by norm_num : (0 : K) ≠ 2) h2
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (P.coroot α).2
  have ht_sub : P.coroot α = t • h₀ := Subtype.ext ht.symm
  have ht_ne : t ≠ 0 := fun ht0 => hcor_ne (by rw [ht_sub, ht0, zero_smul])
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h.2
  have hh_sub : h = (c * t⁻¹) • P.coroot α := by
    apply Subtype.ext
    change h.1 = (c * t⁻¹) • (P.coroot α).1
    rw [← hc, ← ht, smul_smul, mul_assoc, inv_mul_cancel₀ ht_ne, mul_one]
  change P.coreflection α h = -h
  rw [hh_sub, map_smul, P.coreflection_apply_self, smul_neg]

/-- **Headline Concrete Theorem (`sl₂(K)` All Finite-Dimensional Representations):**
Over ANY `[Field K] [CharZero K]`, EVERY finite-dimensional representation
`ρ : SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V` (zero extra hypotheses on `ρ`!) satisfies
`repSymCubicTraceK K ρ x y z = 0 ∧ Tr_V((ρ x)³) = 0` for all `x y z : sl (Fin 2) K`. -/
theorem sl2_all_fin_dim_reps_anomaly_free_field (K : Type*) [Field K] [CharZero K]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : SpecialLinear.sl (Fin 2) K →ₗ⁅K⁆ Module.End K V) :
    (∀ x y z : SpecialLinear.sl (Fin 2) K, repSymCubicTraceK K ρ x y z = 0) ∧
      (∀ x : SpecialLinear.sl (Fin 2) K, LinearMap.trace K V ((ρ x) ^ 3) = 0) :=
  isKilling_neg_one_in_weyl_all_reps_anomaly_free (sl2CartanLie K)
    (sl2_neg_one_in_weylGroup K) ρ

/-- **Headline Concrete Theorem (`sl₂(ℂ)` All Finite-Dimensional Representations):**
For EVERY finite-dimensional complex representation `ρ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V`
(arbitrary finite-dimensional `V`, ZERO extra hypotheses on `ρ`!) and ALL `x y z : sl (Fin 2) ℂ`:
`repSymCubicTraceK ℂ ρ x y z = 0 ∧ Tr_V((ρ x)³) = 0`. -/
theorem sl2_all_fin_dim_reps_anomaly_free
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V) :
    (∀ x y z : SpecialLinear.sl (Fin 2) ℂ, repSymCubicTraceK ℂ ρ x y z = 0) ∧
      (∀ x : SpecialLinear.sl (Fin 2) ℂ, LinearMap.trace ℂ V ((ρ x) ^ 3) = 0) :=
  sl2_all_fin_dim_reps_anomaly_free_field ℂ ρ

/-- Standard `2`-dimensional defining representation of Mathlib's `SpecialLinear.sl (Fin 2) ℂ`. -/
noncomputable def sl2ComplexStdRep :
    SpecialLinear.sl (Fin 2) ℂ →ₗ⁅ℂ⁆ Module.End ℂ (Fin 2 → ℂ) where
  toFun A := Matrix.toLin' A.val
  map_add' _ _ := map_add Matrix.toLin' _ _
  map_smul' _ _ := map_smul Matrix.toLin' _ _
  map_lie' {A B} := by
    change Matrix.toLin' (A.val * B.val - B.val * A.val) =
      Matrix.toLin' A.val * Matrix.toLin' B.val - Matrix.toLin' B.val * Matrix.toLin' A.val
    rw [map_sub, Matrix.toLin'_mul, Matrix.toLin'_mul]; rfl

/-- Non-vacuity witness: `sl2_all_fin_dim_reps_anomaly_free` instantiated on the 2D defining
representation `sl2ComplexStdRep` of `SpecialLinear.sl (Fin 2) ℂ`. -/
theorem sl2_complex_stdRep_anomaly_free :
    (∀ x y z : SpecialLinear.sl (Fin 2) ℂ, repSymCubicTraceK ℂ sl2ComplexStdRep x y z = 0) ∧
      (∀ x : SpecialLinear.sl (Fin 2) ℂ, LinearMap.trace ℂ (Fin 2 → ℂ) ((sl2ComplexStdRep x) ^ 3) = 0) :=
  sl2_all_fin_dim_reps_anomaly_free sl2ComplexStdRep

end ConcreteSL2Complete

end EverythingIsALie.Lie.Anomalies