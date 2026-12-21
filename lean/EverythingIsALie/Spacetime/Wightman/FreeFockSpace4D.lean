/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.DFinsupp.Module
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-!
# Bosonic (CCR) and Fermionic (CAR) Fock Spaces over `L²(X, μ)`

Constructs the finite-particle symmetric (bosonic, `isBoson = true`) and antisymmetric
(fermionic, `isBoson = false`) Fock spaces over any `SigmaFinite` measure space `(X, μ)`:

1. **Graded `L²` Sectors `SectorLp μ isBoson n`:** Permutation-equivariant subspaces of
   `Lp ℂ 2 (Measure.pi fun _ : Fin n => μ)`, assembled into `FockDom μ isBoson := Π₀ n, SectorLp μ isBoson n`
   with positive-definite inner product `fockInner` and unit vacuum `fockVac`.
2. **Creation & Annihilation Operators (`createOp`, `annihilOp`):** Genuine `L²` sector-raising and
   sector-lowering linear operators for every 1-particle wavepacket `ψ : Lp ℂ 2 μ`, proved mutually
   adjoint (`fockInner_createOp_left`).
3. **Exact Unified CCR / CAR Algebra:**
   - Bosonic CCR (`isBoson = true`): `[a(ψ), a†(χ)] = ⟪ψ, χ⟫_ℂ · id`, `[a, a] = [a†, a†] = 0`.
   - Fermionic CAR (`isBoson = false`): `{c(ψ), c†(χ)} = ⟪ψ, χ⟫_ℂ · id`, `{c, c} = {c†, c†} = 0`.
-/

namespace EverythingIsALie.Spacetime.WightmanTube
open Complex MeasureTheory
open scoped Classical InnerProductSpace ENNReal
noncomputable section

section PermHelpers

/-- Statistics sign `+1` for bosons (`isBoson = true`) and `-1` for fermions (`isBoson = false`). -/
def statSign (isBoson : Bool) : ℂ := if isBoson then 1 else -1
/-- Permutation character: trivial for bosons, `Equiv.Perm.sign` for fermions. -/
def permSign (isBoson : Bool) {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℂ :=
  if isBoson then 1 else ((Equiv.Perm.sign σ : ℤ) : ℂ)

@[simp] lemma statSign_sq (isBoson : Bool) : statSign isBoson * statSign isBoson = 1 := by cases isBoson <;> simp [statSign]
@[simp] lemma statSign_pow_two (isBoson : Bool) : statSign isBoson ^ 2 = 1 := by cases isBoson <;> simp [statSign]
@[simp] lemma statSign_pow_sq (isBoson : Bool) (k : ℕ) : statSign isBoson ^ k * statSign isBoson ^ k = 1 := by
  rw [← pow_add, ← two_mul, pow_mul, statSign_pow_two, one_pow]
@[simp] lemma star_statSign (isBoson : Bool) : star (statSign isBoson) = statSign isBoson := by cases isBoson <;> simp [statSign]
@[simp] lemma permSign_one (isBoson : Bool) (n : ℕ) : permSign isBoson (1 : Equiv.Perm (Fin n)) = 1 := by cases isBoson <;> simp [permSign]
lemma permSign_mul (isBoson : Bool) {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : permSign isBoson (σ * τ) = permSign isBoson σ * permSign isBoson τ := by cases isBoson <;> simp [permSign, map_mul]
lemma permSign_inv (isBoson : Bool) {n : ℕ} (σ : Equiv.Perm (Fin n)) : permSign isBoson σ⁻¹ = permSign isBoson σ := by cases isBoson <;> simp [permSign]
/-- Canonical permutation moving `0 ↦ k` and `i.succ ↦ k.succAbove i`. -/
def insertZeroPerm {n : ℕ} (k : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) := (Fin.cycleRange k)⁻¹
@[simp] lemma insertZeroPerm_zero {n : ℕ} (k : Fin (n + 1)) : insertZeroPerm k 0 = k := Fin.cycleRange_symm_zero k
@[simp] lemma insertZeroPerm_succ {n : ℕ} (k : Fin (n + 1)) (i : Fin n) : insertZeroPerm k i.succ = k.succAbove i := Fin.cycleRange_symm_succ k i
/-- Lift a permutation of `Fin n` to `Fin (n + 1)` fixing `0`. -/
def consPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) := Equiv.Perm.decomposeFin.symm (0, σ)
@[simp] lemma consPerm_zero {n : ℕ} (σ : Equiv.Perm (Fin n)) : consPerm σ 0 = 0 := by simp [consPerm]
@[simp] lemma consPerm_succ {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) : consPerm σ i.succ = (σ i).succ := by simp [consPerm]
lemma permSign_insertZeroPerm (isBoson : Bool) {n : ℕ} (k : Fin (n + 1)) : permSign isBoson (insertZeroPerm k) = statSign isBoson ^ k.val := by cases isBoson <;> simp [permSign, statSign, insertZeroPerm]
lemma permSign_consPerm (isBoson : Bool) {n : ℕ} (σ : Equiv.Perm (Fin n)) : permSign isBoson (consPerm σ) = permSign isBoson σ := by
  cases isBoson <;> simp [permSign, consPerm, Equiv.Perm.decomposeFin.symm_sign]
lemma perm_comp_insertZeroPerm {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) (k : Fin (n + 1)) :
    ∃ τ : Equiv.Perm (Fin n), σ * insertZeroPerm k = insertZeroPerm (σ k) * consPerm τ := by
  let ρ : Equiv.Perm (Fin (n + 1)) := (insertZeroPerm (σ k))⁻¹ * (σ * insertZeroPerm k)
  have hρ0 : ρ 0 = 0 := by simp [ρ, insertZeroPerm]
  refine ⟨(Equiv.Perm.decomposeFin ρ).2, ?_⟩
  have hdec : consPerm (Equiv.Perm.decomposeFin ρ).2 = ρ := by
    unfold consPerm; rw [← show (Equiv.Perm.decomposeFin ρ).1 = 0 by simpa [Equiv.Perm.decomposeFin] using hρ0, Equiv.symm_apply_apply]
  rw [hdec]; simp [ρ]
private lemma fin_succAbove_val {m : ℕ} (a : Fin (m + 1)) (b : Fin m) :
    (a.succAbove b).val = if b.val < a.val then b.val else b.val + 1 := by
  by_cases h : b.castSucc < a
  · rw [Fin.succAbove_of_castSucc_lt a b h, if_pos (show b.val < a.val from h)]; rfl
  · rw [Fin.succAbove_of_le_castSucc a b (not_lt.mp h), if_neg (show ¬ b.val < a.val from h)]; rfl
/-- Involution on `Fin (n + 2) × Fin (n + 1)` exchanging `(k, j)` with `(k.succAbove j, j')`. -/
def succAboveSwap {n : ℕ} : Fin (n + 2) × Fin (n + 1) → Fin (n + 2) × Fin (n + 1) := fun p =>
  if h : p.2.val < p.1.val then (p.2.castSucc, ⟨p.1.val - 1, by omega⟩) else (p.2.succ, ⟨p.1.val, by omega⟩)
lemma succAboveSwap_involutive {n : ℕ} : Function.Involutive (@succAboveSwap n) := by
  rintro ⟨k, j⟩; unfold succAboveSwap
  by_cases h : j.val < k.val
  · simp only [h, ↓reduceDIte, show ¬ k.val - 1 < j.val by omega, Fin.val_castSucc]; exact Prod.ext (Fin.ext (by simp; omega)) (Fin.ext rfl)
  · simp only [h, ↓reduceDIte, show k.val < j.val + 1 by omega, Fin.val_succ]; exact Prod.ext (Fin.ext rfl) (Fin.ext (by simp))
def succAboveSwapEquiv {n : ℕ} : Equiv.Perm (Fin (n + 2) × Fin (n + 1)) := succAboveSwap_involutive.toPerm succAboveSwap

lemma succAboveSwap_props (isBoson : Bool) {n : ℕ} (k : Fin (n + 2)) (j : Fin (n + 1)) :
    let p := succAboveSwapEquiv (k, j)
    p.1 = k.succAbove j ∧ p.1.succAbove p.2 = k ∧ k.succAbove ∘ j.succAbove = p.1.succAbove ∘ p.2.succAbove ∧
      statSign isBoson ^ (p.1.val + p.2.val) = statSign isBoson * statSign isBoson ^ (k.val + j.val) := by
  dsimp only [succAboveSwapEquiv, Function.Involutive.coe_toPerm]
  by_cases h : j.val < k.val
  · simp only [succAboveSwap, h, ↓reduceDIte]
    refine ⟨Fin.ext (by rw [fin_succAbove_val, if_pos h]; rfl), Fin.ext (by rw [fin_succAbove_val]; simp only [Fin.val_castSucc]; split_ifs <;> omega),
      funext fun i => Fin.ext (by simp only [Function.comp_apply, fin_succAbove_val, Fin.val_castSucc]; split_ifs <;> omega), ?_⟩
    rw [show k.val + j.val = (j.castSucc.val + (k.val - 1)) + 1 by simp; omega, pow_succ, mul_comm (statSign isBoson ^ _), ← mul_assoc, statSign_sq, one_mul]
  · simp only [succAboveSwap, h, ↓reduceDIte]
    refine ⟨Fin.ext (by rw [fin_succAbove_val, if_neg h]; rfl), Fin.ext (by rw [fin_succAbove_val]; simp only [Fin.val_succ]; split_ifs <;> omega),
      funext fun i => Fin.ext (by simp only [Function.comp_apply, fin_succAbove_val, Fin.val_succ]; split_ifs <;> omega), ?_⟩
    rw [show j.succ.val + k.val = (k.val + j.val) + 1 by simp; omega, pow_succ, mul_comm]

end PermHelpers

/-! ### Section 1: Graded `L²` Fock Sectors and Finite-Particle Domain -/

section FockSpace
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

/-- `n`-fold product measure `μ⊗n` on `Fin n → X` and unitary permutation action on `Lp`. -/
abbrev prodMeasure (n : ℕ) : Measure (Fin n → X) := Measure.pi (fun _ : Fin n => μ)
instance instIsProbabilityMeasure_prodMeasure_zero : IsProbabilityMeasure (prodMeasure μ 0) := ⟨by simp [prodMeasure]⟩
def permEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) : (Fin n → X) ≃ᵐ (Fin n → X) := MeasurableEquiv.piCongrLeft (fun _ : Fin n => X) σ.symm
@[simp] lemma permEquiv_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → X) : permEquiv σ x = x ∘ σ := by
  ext i; simp [permEquiv, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
lemma measurePreserving_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) : MeasurePreserving (permEquiv (X := X) σ) (prodMeasure μ n) (prodMeasure μ n) :=
  measurePreserving_piCongrLeft (fun _ : Fin n => μ) σ.symm
def permComp {n : ℕ} (σ : Equiv.Perm (Fin n)) : Lp ℂ 2 (prodMeasure μ n) →ₗᵢ[ℂ] Lp ℂ 2 (prodMeasure μ n) :=
  Lp.compMeasurePreservingₗᵢ ℂ (permEquiv σ) (measurePreserving_perm μ σ)
lemma permComp_coeFn {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Lp ℂ 2 (prodMeasure μ n)) : permComp μ σ f =ᵐ[prodMeasure μ n] fun x => f (x ∘ σ) :=
  (Lp.coeFn_compMeasurePreserving f (measurePreserving_perm μ σ)).mono fun x hx => by
    change (Lp.compMeasurePreservingₗᵢ ℂ (permEquiv σ) (measurePreserving_perm μ σ) f) x = _; simpa using hx
/-- Symmetric (`isBoson = true`) or antisymmetric (`isBoson = false`) `n`-particle `L²` subspace. -/
def SectorLp (isBoson : Bool) (n : ℕ) : Submodule ℂ (Lp ℂ 2 (prodMeasure μ n)) where
  carrier := { f | ∀ σ : Equiv.Perm (Fin n), permComp μ σ f = permSign isBoson σ • f }
  add_mem' {f g} hf hg σ := by rw [map_add, hf σ, hg σ, smul_add]
  zero_mem' σ := by rw [map_zero, smul_zero]
  smul_mem' c {f} hf σ := by rw [map_smul, hf σ, smul_comm]
/-- Finite-particle bosonic (`isBoson = true`) or fermionic (`isBoson = false`) Fock domain and inner product. -/
abbrev FockDom (isBoson : Bool) := Π₀ n : ℕ, SectorLp μ isBoson n
def fockInner {isBoson : Bool} (Φ Ψ : FockDom μ isBoson) : ℂ :=
  Φ.sum fun n f => ⟪(f : Lp ℂ 2 (prodMeasure μ n)), (Ψ n : Lp ℂ 2 (prodMeasure μ n))⟫_ℂ
lemma fockInner_eq_sum {isBoson : Bool} (Φ Ψ : FockDom μ isBoson) {s : Finset ℕ} (hs : Φ.support ⊆ s) :
    fockInner μ Φ Ψ = ∑ n ∈ s, ⟪(Φ n : Lp ℂ 2 (prodMeasure μ n)), (Ψ n : Lp ℂ 2 (prodMeasure μ n))⟫_ℂ := by
  unfold fockInner; rw [DFinsupp.sum, Finset.sum_subset hs]; intro n _ hn; rw [DFinsupp.notMem_support_iff.mp hn]; simp

theorem fockInner_conj_symm {isBoson : Bool} (Φ Ψ : FockDom μ isBoson) : star (fockInner μ Φ Ψ) = fockInner μ Ψ Φ := by
  rw [fockInner_eq_sum μ Φ Ψ (s := Φ.support ∪ Ψ.support) Finset.subset_union_left,
      fockInner_eq_sum μ Ψ Φ (s := Φ.support ∪ Ψ.support) Finset.subset_union_right, star_sum]
  exact Finset.sum_congr rfl fun n _ => inner_conj_symm _ _
theorem fockInner_self_nonneg {isBoson : Bool} (Φ : FockDom μ isBoson) : 0 ≤ (fockInner μ Φ Φ).re := by
  rw [fockInner_eq_sum μ Φ Φ (Finset.Subset.refl _), Complex.re_sum]
  exact Finset.sum_nonneg fun n _ => RCLike.re_eq_complex_re ▸ inner_self_nonneg (𝕜 := ℂ)
theorem fockInner_self_eq_zero_iff {isBoson : Bool} (Φ : FockDom μ isBoson) : fockInner μ Φ Φ = 0 ↔ Φ = 0 := by
  refine ⟨fun h => ?_, fun h => by subst h; simp [fockInner]⟩
  have hre : ∑ n ∈ Φ.support, (⟪(Φ n : Lp ℂ 2 (prodMeasure μ n)), (Φ n : Lp ℂ 2 (prodMeasure μ n))⟫_ℂ).re = 0 := by
    have := congr_arg Complex.re h; rwa [fockInner_eq_sum μ Φ Φ (Finset.Subset.refl _), Complex.re_sum, Complex.zero_re] at this
  refine DFinsupp.ext fun n => ?_
  by_cases hn : n ∈ Φ.support
  · have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => RCLike.re_eq_complex_re ▸ inner_self_nonneg (𝕜 := ℂ))).mp hre n hn
    exact Subtype.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp (by simpa only [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] using h0)))
  · exact DFinsupp.notMem_support_iff.mp hn
theorem fockInner_add_left {isBoson : Bool} (Φ₁ Φ₂ Ψ : FockDom μ isBoson) : fockInner μ (Φ₁ + Φ₂) Ψ = fockInner μ Φ₁ Ψ + fockInner μ Φ₂ Ψ := by
  rw [fockInner_eq_sum μ (Φ₁ + Φ₂) Ψ (s := Φ₁.support ∪ Φ₂.support) DFinsupp.support_add,
      fockInner_eq_sum μ Φ₁ Ψ (s := Φ₁.support ∪ Φ₂.support) Finset.subset_union_left,
      fockInner_eq_sum μ Φ₂ Ψ (s := Φ₁.support ∪ Φ₂.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ => by simp [inner_add_left]
theorem fockInner_add_right {isBoson : Bool} (Φ Ψ₁ Ψ₂ : FockDom μ isBoson) : fockInner μ Φ (Ψ₁ + Ψ₂) = fockInner μ Φ Ψ₁ + fockInner μ Φ Ψ₂ := by
  rw [fockInner_eq_sum μ Φ (Ψ₁ + Ψ₂) (Finset.Subset.refl _), fockInner_eq_sum μ Φ Ψ₁ (Finset.Subset.refl _),
      fockInner_eq_sum μ Φ Ψ₂ (Finset.Subset.refl _), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ => by simp [inner_add_right]
theorem fockInner_smul_left {isBoson : Bool} (c : ℂ) (Φ Ψ : FockDom μ isBoson) : fockInner μ (c • Φ) Ψ = star c * fockInner μ Φ Ψ := by
  rw [fockInner_eq_sum μ (c • Φ) Ψ (s := Φ.support) (DFinsupp.support_smul c Φ), fockInner_eq_sum μ Φ Ψ (Finset.Subset.refl _), Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => by simp [inner_smul_left]
theorem fockInner_smul_right {isBoson : Bool} (c : ℂ) (Φ Ψ : FockDom μ isBoson) : fockInner μ Φ (c • Ψ) = c * fockInner μ Φ Ψ := by
  rw [fockInner_eq_sum μ Φ (c • Ψ) (Finset.Subset.refl _), fockInner_eq_sum μ Φ Ψ (Finset.Subset.refl _), Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ => by simp [inner_smul_right]
@[simp] lemma fockInner_zero_left {isBoson : Bool} (Ψ : FockDom μ isBoson) : fockInner μ 0 Ψ = 0 := by simp [fockInner, DFinsupp.sum_zero_index]
@[simp] lemma fockInner_zero_right {isBoson : Bool} (Φ : FockDom μ isBoson) : fockInner μ Φ 0 = 0 := by
  rw [← star_star (fockInner μ Φ 0), fockInner_conj_symm, fockInner_zero_left, star_zero]

/-- Unit vacuum vector `Ω ∈ FockDom μ isBoson` in the 0-particle sector. -/
def vacSector (isBoson : Bool) : SectorLp μ isBoson 0 :=
  ⟨MemLp.toLp (fun _ : Fin 0 → X => (1 : ℂ)) (memLp_const (1 : ℂ)), fun σ => by
    have hσ : σ = 1 := Subsingleton.elim σ 1; subst hσ
    apply Lp.ext; filter_upwards [permComp_coeFn μ 1 (MemLp.toLp (fun _ : Fin 0 → X => (1 : ℂ)) (memLp_const 1))] with x hx
    rw [hx]; simp⟩

def fockVac (isBoson : Bool) : FockDom μ isBoson := DFinsupp.single 0 (vacSector μ isBoson)

theorem fockInner_vac_vac (isBoson : Bool) : fockInner μ (fockVac μ isBoson) (fockVac μ isBoson) = 1 := by
  have hmem : MemLp (fun _ : Fin 0 → X => (1 : ℂ)) 2 (prodMeasure μ 0) := memLp_const (1 : ℂ)
  unfold fockVac; rw [fockInner_eq_sum μ _ _ (s := {0}) DFinsupp.support_single_subset, Finset.sum_singleton]
  simp only [DFinsupp.single_eq_same, vacSector]; rw [L2.inner_def]
  have hae : (fun x : Fin 0 → X => inner ℂ (hmem.toLp (fun _ => (1 : ℂ)) x) (hmem.toLp (fun _ => (1 : ℂ)) x))
      =ᵐ[prodMeasure μ 0] fun _ => (1 : ℂ) := hmem.coeFn_toLp.mono fun x hx => by dsimp only; rw [hx]; simp
  rw [integral_congr_ae hae, integral_const]; simp [Measure.real, prodMeasure]

/-! ### Section 2: Creation and Annihilation Operators on `L²` Sectors -/

private def consEquiv (n : ℕ) : X × (Fin n → X) ≃ᵐ (Fin (n + 1) → X) := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) 0).symm
private lemma consEquiv_apply {n : ℕ} (p : X × (Fin n → X)) : consEquiv n p = Fin.cons p.1 p.2 := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [consEquiv]
private lemma mp_consEquiv {n : ℕ} : MeasurePreserving (consEquiv (X := X) n) (μ.prod (prodMeasure μ n)) (prodMeasure μ (n + 1)) :=
  (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
private lemma qmp_succAbove {n : ℕ} (k : Fin (n + 1)) : Measure.QuasiMeasurePreserving (fun x : Fin (n + 1) → X => x ∘ k.succAbove) (prodMeasure μ (n + 1)) (prodMeasure μ n) :=
  (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := prodMeasure μ n)).comp (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) k).quasiMeasurePreserving
private lemma ae_cons_of_ae {n : ℕ} {P : (Fin (n + 1) → X) → Prop} (h : ∀ᵐ y ∂(prodMeasure μ (n + 1)), P y) : ∀ᵐ x ∂(prodMeasure μ n), ∀ᵐ q ∂μ, P (Fin.cons q x) :=
  Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae (((mp_consEquiv μ).quasiMeasurePreserving.ae h).mono fun p hp => by simpa [consEquiv_apply] using hp))
private lemma ae_memLp_cons_slice {n : ℕ} (g : Lp ℂ 2 (prodMeasure μ (n + 1))) : ∀ᵐ x ∂(prodMeasure μ n), MemLp (fun q : X => g (Fin.cons q x)) 2 μ := by
  have hg_sq : Integrable (fun p : X × (Fin n → X) => ‖g (Fin.cons p.1 p.2)‖ ^ 2) (μ.prod (prodMeasure μ n)) :=
    (((Lp.memLp g).comp_measurePreserving (mp_consEquiv μ)).norm.integrable_sq).congr (ae_of_all _ fun p => by simp [consEquiv_apply])
  have hg_meas : AEStronglyMeasurable (fun p : (Fin n → X) × X => g (Fin.cons p.2 p.1)) ((prodMeasure μ n).prod μ) :=
    (((Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving (mp_consEquiv μ).quasiMeasurePreserving).comp_quasiMeasurePreserving
      Measure.measurePreserving_swap.quasiMeasurePreserving).congr (ae_of_all _ fun p => by simp [consEquiv_apply])
  filter_upwards [hg_sq.prod_left_ae, Measure.ae_ae_of_ae_prod hg_meas.ae_eq_mk] with x hsq hm
  exact (memLp_two_iff_integrable_sq_norm ⟨fun q => hg_meas.mk _ (x, q), hg_meas.stronglyMeasurable_mk.comp_measurable (measurable_const.prodMk measurable_id), hm⟩).mpr hsq
private lemma ae_integrable_annihil_slice {n : ℕ} (ψ : Lp ℂ 2 μ) (g : Lp ℂ 2 (prodMeasure μ (n + 1))) :
    ∀ᵐ x ∂(prodMeasure μ n), Integrable (fun q : X => star (ψ q) * g (Fin.cons q x)) μ :=
  (ae_memLp_cons_slice μ g).mono fun _ hgx => ((Lp.memLp ψ).star).integrable_mul hgx
private lemma memLp_prod_term {n : ℕ} (ψ : Lp ℂ 2 μ) (f : Lp ℂ 2 (prodMeasure μ n)) (k : Fin (n + 1)) :
    MemLp (fun x : Fin (n + 1) → X => ψ (x k) * f (x ∘ k.succAbove)) 2 (prodMeasure μ (n + 1)) := by
  have hg : MemLp (fun p : X × (Fin n → X) => ψ p.1 * f p.2) 2 (μ.prod (prodMeasure μ n)) :=
    (memLp_two_iff_integrable_sq_norm (((Lp.aestronglyMeasurable ψ).comp_fst).mul ((Lp.aestronglyMeasurable f).comp_snd))).mpr
      (by simpa [norm_mul, mul_pow] using ((Lp.memLp ψ).norm.integrable_sq).mul_prod ((Lp.memLp f).norm.integrable_sq))
  exact (hg.comp_measurePreserving (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) k)).ae_eq (ae_of_all _ fun _ => rfl)
/-- Raw `(n + 1)`-particle creation wavefunction `a†(ψ) f` (or `c†(ψ) f`). -/
def createRaw (isBoson : Bool) {n : ℕ} (ψ : Lp ℂ 2 μ) (f : Lp ℂ 2 (prodMeasure μ n)) (x : Fin (n + 1) → X) : ℂ :=
  ((Real.sqrt (n + 1 : ℝ) : ℂ)⁻¹) * ∑ k : Fin (n + 1), statSign isBoson ^ k.val * ψ (x k) * f (x ∘ k.succAbove)
private lemma createRaw_memLp (isBoson : Bool) {n : ℕ} (ψ : Lp ℂ 2 μ) (f : Lp ℂ 2 (prodMeasure μ n)) :
    MemLp (createRaw μ isBoson ψ f) 2 (prodMeasure μ (n + 1)) := by
  unfold createRaw; refine MemLp.const_mul ?_ _
  exact (memLp_finsetSum (s := (Finset.univ : Finset (Fin (n + 1))))
    (f := fun k (x : Fin (n + 1) → X) => statSign isBoson ^ k.val * (ψ (x k) * f (x ∘ k.succAbove)))
    (fun k _ => (memLp_prod_term μ ψ f k).const_mul _)).ae_eq (ae_of_all _ fun x => Finset.sum_congr rfl fun k _ => by ring)
private lemma sector_ae_perm {isBoson : Bool} {n : ℕ} (f : SectorLp μ isBoson n) (τ : Equiv.Perm (Fin n)) :
    ∀ᵐ y ∂(prodMeasure μ n), f.1 (y ∘ τ) = permSign isBoson τ * f.1 y := by
  filter_upwards [permComp_coeFn μ τ f.1, Lp.ext_iff.mp (f.2 τ), Lp.coeFn_smul (permSign isBoson τ) f.1] with y hy he hs
  rw [← hy, he, hs]; rfl

/-- Sector-raising creation linear map `SectorLp n →ₗ[ℂ] SectorLp (n + 1)`. -/
def createSector (isBoson : Bool) {n : ℕ} (ψ : Lp ℂ 2 μ) :
    SectorLp μ isBoson n →ₗ[ℂ] SectorLp μ isBoson (n + 1) where
  toFun f :=
    ⟨(createRaw_memLp μ isBoson ψ f.1).toLp _, fun σ => by
      apply Lp.ext
      have hterm : ∀ k : Fin (n + 1), ∀ᵐ x ∂(prodMeasure μ (n + 1)),
          statSign isBoson ^ k.val * ψ (x (σ k)) * f.1 ((x ∘ σ) ∘ k.succAbove) =
            permSign isBoson σ * (statSign isBoson ^ (σ k).val * ψ (x (σ k)) * f.1 (x ∘ (σ k).succAbove)) := fun k => by
        obtain ⟨τ, hτ⟩ := perm_comp_insertZeroPerm σ k
        have hcomp : ∀ i : Fin n, σ (k.succAbove i) = (σ k).succAbove (τ i) := fun i => by
          simpa [Equiv.Perm.mul_apply] using congr_arg (fun p : Equiv.Perm (Fin (n + 1)) => p i.succ) hτ
        have hsign : permSign isBoson σ * statSign isBoson ^ (σ k).val = statSign isBoson ^ k.val * permSign isBoson τ := by
          have hs := congr_arg (permSign isBoson) hτ
          rw [permSign_mul, permSign_mul, permSign_insertZeroPerm, permSign_insertZeroPerm, permSign_consPerm] at hs
          calc permSign isBoson σ * statSign isBoson ^ (σ k).val
              = (permSign isBoson σ * statSign isBoson ^ k.val) * (statSign isBoson ^ k.val * statSign isBoson ^ (σ k).val) := by
                rw [mul_assoc (permSign isBoson σ), ← mul_assoc (statSign isBoson ^ k.val), statSign_pow_sq, one_mul]
            _ = statSign isBoson ^ k.val * permSign isBoson τ * (statSign isBoson ^ (σ k).val * statSign isBoson ^ (σ k).val) := by rw [hs]; ring
            _ = statSign isBoson ^ k.val * permSign isBoson τ := by rw [statSign_pow_sq, mul_one]
        filter_upwards [(qmp_succAbove μ (σ k)).ae (sector_ae_perm μ f τ)] with x hx
        rw [show (x ∘ σ) ∘ k.succAbove = (x ∘ (σ k).succAbove) ∘ τ from funext fun i => congr_arg x (hcomp i), hx]
        calc statSign isBoson ^ k.val * ψ (x (σ k)) * (permSign isBoson τ * f.1 (x ∘ (σ k).succAbove))
            = (statSign isBoson ^ k.val * permSign isBoson τ) * (ψ (x (σ k)) * f.1 (x ∘ (σ k).succAbove)) := by ring
          _ = permSign isBoson σ * (statSign isBoson ^ (σ k).val * ψ (x (σ k)) * f.1 (x ∘ (σ k).succAbove)) := by rw [← hsign]; ring
      filter_upwards [permComp_coeFn μ σ ((createRaw_memLp μ isBoson ψ f.1).toLp _),
        (measurePreserving_perm μ σ).quasiMeasurePreserving.ae (createRaw_memLp μ isBoson ψ f.1).coeFn_toLp,
        Lp.coeFn_smul (permSign isBoson σ) ((createRaw_memLp μ isBoson ψ f.1).toLp _),
        (createRaw_memLp μ isBoson ψ f.1).coeFn_toLp, ae_all_iff.mpr hterm] with x h1 h2 h3 h4 h5
      have h2' : ((createRaw_memLp μ isBoson ψ f.1).toLp _) (x ∘ σ) = createRaw μ isBoson ψ f.1 (x ∘ σ) := by simpa using h2
      rw [h1, h2', h3, Pi.smul_apply, h4, smul_eq_mul]; simp only [createRaw, Function.comp_apply]
      rw [Finset.sum_congr rfl fun k _ => h5 k, ← Finset.mul_sum,
          Equiv.sum_comp σ (fun j => statSign isBoson ^ j.val * ψ (x j) * f.1 (x ∘ j.succAbove))]; ring⟩
  map_add' f g := Subtype.ext (Lp.ext (by
    filter_upwards [(createRaw_memLp μ isBoson ψ (f.1 + g.1)).coeFn_toLp,
      Lp.coeFn_add ((createRaw_memLp μ isBoson ψ f.1).toLp _) ((createRaw_memLp μ isBoson ψ g.1).toLp _),
      (createRaw_memLp μ isBoson ψ f.1).coeFn_toLp, (createRaw_memLp μ isBoson ψ g.1).coeFn_toLp,
      ae_all_iff.mpr fun k : Fin (n + 1) => (qmp_succAbove μ k).ae (Lp.coeFn_add f.1 g.1)] with x h12 ha h1 h2 hfg
    change ((createRaw_memLp μ isBoson ψ (f.1 + g.1)).toLp _) x =
      (((createRaw_memLp μ isBoson ψ f.1).toLp _) + ((createRaw_memLp μ isBoson ψ g.1).toLp _)) x
    rw [h12, ha, Pi.add_apply, h1, h2]; simp only [createRaw, hfg, Pi.add_apply, mul_add, Finset.sum_add_distrib]))
  map_smul' c f := Subtype.ext (Lp.ext (by
    filter_upwards [(createRaw_memLp μ isBoson ψ (c • f.1)).coeFn_toLp,
      Lp.coeFn_smul c ((createRaw_memLp μ isBoson ψ f.1).toLp _), (createRaw_memLp μ isBoson ψ f.1).coeFn_toLp,
      ae_all_iff.mpr fun k : Fin (n + 1) => (qmp_succAbove μ k).ae (Lp.coeFn_smul c f.1)] with x h1 hs h2 hcf
    change ((createRaw_memLp μ isBoson ψ (c • f.1)).toLp _) x = (c • ((createRaw_memLp μ isBoson ψ f.1).toLp _)) x
    rw [h1, hs, Pi.smul_apply, h2, smul_eq_mul]; simp only [createRaw, hcf, Pi.smul_apply, smul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring))

/-- Raw `n`-particle annihilation wavefunction `a(ψ) g` (or `c(ψ) g`). -/
def annihilRaw {n : ℕ} (ψ : Lp ℂ 2 μ) (g : Lp ℂ 2 (prodMeasure μ (n + 1))) (x : Fin n → X) : ℂ :=
  (Real.sqrt (n + 1 : ℝ) : ℂ) * ∫ q : X, star (ψ q) * g (Fin.cons q x) ∂μ

private lemma annihilRaw_memLp {n : ℕ} (ψ : Lp ℂ 2 μ) (g : Lp ℂ 2 (prodMeasure μ (n + 1))) :
    MemLp (annihilRaw μ ψ g) 2 (prodMeasure μ n) := by
  have hg_prod : AEStronglyMeasurable (fun p : (Fin n → X) × X => star (ψ p.2) * g (Fin.cons p.2 p.1)) ((prodMeasure μ n).prod μ) :=
    ((Lp.aestronglyMeasurable ψ).comp_snd.star).mul
      ((((Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving (mp_consEquiv μ).quasiMeasurePreserving).comp_quasiMeasurePreserving
        Measure.measurePreserving_swap.quasiMeasurePreserving).congr (ae_of_all _ fun p => by simp [consEquiv_apply]))
  have hmeas_int : AEStronglyMeasurable (fun x : Fin n → X => ∫ q : X, star (ψ q) * g (Fin.cons q x) ∂μ) (prodMeasure μ n) :=
    ⟨fun x => ∫ q : X, hg_prod.mk _ (x, q) ∂μ, hg_prod.stronglyMeasurable_mk.integral_prod_right',
      (Measure.ae_ae_of_ae_prod hg_prod.ae_eq_mk).mono fun x hx => integral_congr_ae hx⟩
  have hg_sq : Integrable (fun p : X × (Fin n → X) => ‖g (Fin.cons p.1 p.2)‖ ^ 2) (μ.prod (prodMeasure μ n)) :=
    (((Lp.memLp g).comp_measurePreserving (mp_consEquiv μ)).norm.integrable_sq).congr (ae_of_all _ fun p => by simp [consEquiv_apply])
  have hbound : ∀ᵐ x ∂(prodMeasure μ n),
      ‖∫ q : X, star (ψ q) * g (Fin.cons q x) ∂μ‖ ^ 2 ≤ ‖ψ‖ ^ 2 * ∫ q : X, ‖g (Fin.cons q x)‖ ^ 2 ∂μ := by
    filter_upwards [ae_memLp_cons_slice μ g] with x hgx
    set gx : Lp ℂ 2 μ := hgx.toLp _
    have hint : ∫ q : X, star (ψ q) * g (Fin.cons q x) ∂μ = ⟪ψ, gx⟫_ℂ := by
      rw [L2.inner_def]; exact integral_congr_ae (hgx.coeFn_toLp.mono fun q hq => by
        change star (ψ q) * g (Fin.cons q x) = inner ℂ (ψ q) (hgx.toLp _ q); rw [hq, RCLike.inner_apply, mul_comm]; rfl)
    have hnorm_gx : ‖gx‖ ^ 2 = ∫ q : X, ‖g (Fin.cons q x)‖ ^ 2 ∂μ := by
      have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) gx gx)
      rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) gx gx)] at hi
      rw [show ‖gx‖ ^ 2 = ∫ q, ‖gx q‖ ^ 2 ∂μ by simpa only [inner_self_eq_norm_sq] using hi]
      exact integral_congr_ae (hgx.coeFn_toLp.mono fun q hq => by change ‖hgx.toLp _ q‖ ^ 2 = _; rw [hq])
    rw [hint, ← hnorm_gx]; have hcs := norm_inner_le_norm (𝕜 := ℂ) ψ gx
    nlinarith [norm_nonneg (⟪ψ, gx⟫_ℂ), norm_nonneg ψ, norm_nonneg gx]
  exact ((memLp_two_iff_integrable_sq_norm hmeas_int).mpr
    (((hg_sq.integral_prod_right).const_mul (‖ψ‖ ^ 2)).mono' (hmeas_int.norm.pow 2)
      (hbound.mono fun x hx => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hx))).const_mul _

/-- Sector-lowering annihilation linear map `SectorLp (n + 1) →ₗ[ℂ] SectorLp n`. -/
def annihilSector (isBoson : Bool) {n : ℕ} (ψ : Lp ℂ 2 μ) :
    SectorLp μ isBoson (n + 1) →ₗ[ℂ] SectorLp μ isBoson n where
  toFun g :=
    ⟨(annihilRaw_memLp μ ψ g.1).toLp _, fun σ => by
      apply Lp.ext
      have hae_x : ∀ᵐ x ∂(prodMeasure μ n), ∀ᵐ q ∂μ, g.1 (Fin.cons q (x ∘ σ)) = permSign isBoson σ * g.1 (Fin.cons q x) :=
        (ae_cons_of_ae μ (sector_ae_perm μ g (consPerm σ))).mono fun x hx => hx.mono fun q hq => by
          rw [permSign_consPerm] at hq
          rwa [show Fin.cons q x ∘ consPerm σ = Fin.cons q (x ∘ σ) by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp] at hq
      filter_upwards [permComp_coeFn μ σ ((annihilRaw_memLp μ ψ g.1).toLp _),
        (measurePreserving_perm μ σ).quasiMeasurePreserving.ae (annihilRaw_memLp μ ψ g.1).coeFn_toLp,
        Lp.coeFn_smul (permSign isBoson σ) ((annihilRaw_memLp μ ψ g.1).toLp _),
        (annihilRaw_memLp μ ψ g.1).coeFn_toLp, hae_x] with x h1 h2 h3 h4 hx
      have h2' : ((annihilRaw_memLp μ ψ g.1).toLp _) (x ∘ σ) = annihilRaw μ ψ g.1 (x ∘ σ) := by simpa using h2
      rw [h1, h2', h3, Pi.smul_apply, h4, smul_eq_mul]; simp only [annihilRaw]
      have hint : ∫ q : X, star (ψ q) * g.1 (Fin.cons q (x ∘ σ)) ∂μ = permSign isBoson σ * ∫ q : X, star (ψ q) * g.1 (Fin.cons q x) ∂μ := by
        rw [← integral_const_mul]; exact integral_congr_ae (hx.mono fun q hq => by dsimp only; rw [hq]; ring)
      rw [hint]; ring⟩
  map_add' g₁ g₂ := Subtype.ext (Lp.ext (by
    filter_upwards [(annihilRaw_memLp μ ψ (g₁.1 + g₂.1)).coeFn_toLp,
      Lp.coeFn_add ((annihilRaw_memLp μ ψ g₁.1).toLp _) ((annihilRaw_memLp μ ψ g₂.1).toLp _),
      (annihilRaw_memLp μ ψ g₁.1).coeFn_toLp, (annihilRaw_memLp μ ψ g₂.1).coeFn_toLp,
      ae_cons_of_ae μ (Lp.coeFn_add g₁.1 g₂.1),
      ae_integrable_annihil_slice μ ψ g₁.1, ae_integrable_annihil_slice μ ψ g₂.1] with x h12 ha h1 h2 hx hi1 hi2
    change ((annihilRaw_memLp μ ψ (g₁.1 + g₂.1)).toLp _) x =
      (((annihilRaw_memLp μ ψ g₁.1).toLp _) + ((annihilRaw_memLp μ ψ g₂.1).toLp _)) x
    rw [h12, ha, Pi.add_apply, h1, h2]; simp only [annihilRaw]
    have hint : ∫ q : X, star (ψ q) * (g₁.1 + g₂.1) (Fin.cons q x) ∂μ =
        (∫ q : X, star (ψ q) * g₁.1 (Fin.cons q x) ∂μ) + ∫ q : X, star (ψ q) * g₂.1 (Fin.cons q x) ∂μ := by
      rw [← integral_add hi1 hi2]; exact integral_congr_ae (hx.mono fun q hq => by dsimp only; rw [hq, Pi.add_apply, mul_add])
    rw [hint, mul_add]))
  map_smul' c g := Subtype.ext (Lp.ext (by
    filter_upwards [(annihilRaw_memLp μ ψ (c • g.1)).coeFn_toLp,
      Lp.coeFn_smul c ((annihilRaw_memLp μ ψ g.1).toLp _),
      (annihilRaw_memLp μ ψ g.1).coeFn_toLp, ae_cons_of_ae μ (Lp.coeFn_smul c g.1)] with x h1 hs h2 hx
    change ((annihilRaw_memLp μ ψ (c • g.1)).toLp _) x = (c • ((annihilRaw_memLp μ ψ g.1).toLp _)) x
    rw [h1, hs, Pi.smul_apply, h2, smul_eq_mul]; simp only [annihilRaw]
    have hint : ∫ q : X, star (ψ q) * (c • g.1) (Fin.cons q x) ∂μ = c * ∫ q : X, star (ψ q) * g.1 (Fin.cons q x) ∂μ := by
      rw [← integral_const_mul]; exact integral_congr_ae (hx.mono fun q hq => by dsimp only; rw [hq, Pi.smul_apply, smul_eq_mul]; ring)
    rw [hint]; ring))

/-! ### Section 3: Exact Sector Adjointness and Unified CCR / CAR Identities -/

theorem inner_createSector_left (isBoson : Bool) {n : ℕ} (ψ : Lp ℂ 2 μ)
    (f : SectorLp μ isBoson n) (g : SectorLp μ isBoson (n + 1)) :
    ⟪(createSector μ isBoson ψ f).1, g.1⟫_ℂ = ⟪f.1, (annihilSector μ isBoson ψ g).1⟫_ℂ := by
  have hsqrt_ne : (Real.sqrt (n + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hlhs : ⟪(createSector μ isBoson ψ f).1, g.1⟫_ℂ = ∫ x, star (createRaw μ isBoson ψ f.1 x) * g.1 x ∂(prodMeasure μ (n + 1)) := by
    rw [L2.inner_def]; exact integral_congr_ae ((createRaw_memLp μ isBoson ψ f.1).coeFn_toLp.mono fun x hx => by
      change inner ℂ ((createRaw_memLp μ isBoson ψ f.1).toLp _ x) (g.1 x) = _; rw [hx, RCLike.inner_apply, mul_comm]; rfl)
  have hrhs : ⟪f.1, (annihilSector μ isBoson ψ g).1⟫_ℂ = ∫ x, star (f.1 x) * annihilRaw μ ψ g.1 x ∂(prodMeasure μ n) := by
    rw [L2.inner_def]; exact integral_congr_ae ((annihilRaw_memLp μ ψ g.1).coeFn_toLp.mono fun x hx => by
      change inner ℂ (f.1 x) ((annihilRaw_memLp μ ψ g.1).toLp _ x) = _; rw [hx, RCLike.inner_apply, mul_comm]; rfl)
  have hterm_int : ∀ k : Fin (n + 1), Integrable (fun x : Fin (n + 1) → X =>
      statSign isBoson ^ k.val * (star (ψ (x k)) * star (f.1 (x ∘ k.succAbove)) * g.1 x)) (prodMeasure μ (n + 1)) := fun k =>
    ((((memLp_prod_term μ ψ f.1 k).star).integrable_mul (Lp.memLp g.1)).congr
      (ae_of_all _ fun x => by simp [star_mul, mul_comm, mul_assoc])).const_mul _
  have hterm_eq : ∀ k : Fin (n + 1),
      statSign isBoson ^ k.val * ∫ x, star (ψ (x k)) * star (f.1 (x ∘ k.succAbove)) * g.1 x ∂(prodMeasure μ (n + 1)) =
        ∫ y, star (ψ (y 0)) * star (f.1 (y ∘ Fin.succ)) * g.1 y ∂(prodMeasure μ (n + 1)) := fun k => by
    let σk : Equiv.Perm (Fin (n + 1)) := (insertZeroPerm k)⁻¹
    rw [← (measurePreserving_perm μ σk).integral_comp' (g := fun x => star (ψ (x k)) * star (f.1 (x ∘ k.succAbove)) * g.1 x), ← integral_const_mul]
    refine integral_congr_ae ((sector_ae_perm μ g σk).mono fun y hy => ?_)
    rw [permSign_inv, permSign_insertZeroPerm] at hy
    have h0 : σk k = 0 := (Equiv.symm_apply_eq (insertZeroPerm k)).mpr (insertZeroPerm_zero k).symm
    have hsucc : ∀ i : Fin n, σk (k.succAbove i) = i.succ := fun i => (Equiv.symm_apply_eq (insertZeroPerm k)).mpr (insertZeroPerm_succ k i).symm
    dsimp only; simp only [permEquiv_apply, show (y ∘ σk) k = y 0 from congr_arg y h0,
      show (y ∘ σk) ∘ k.succAbove = y ∘ Fin.succ from funext fun i => congr_arg y (hsucc i), hy]
    calc statSign isBoson ^ k.val * (star (ψ (y 0)) * star (f.1 (y ∘ Fin.succ)) * (statSign isBoson ^ k.val * g.1 y))
        = (statSign isBoson ^ k.val * statSign isBoson ^ k.val) * (star (ψ (y 0)) * star (f.1 (y ∘ Fin.succ)) * g.1 y) := by ring
      _ = star (ψ (y 0)) * star (f.1 (y ∘ Fin.succ)) * g.1 y := by rw [statSign_pow_sq, one_mul]
  rw [hlhs, hrhs]
  have hraw : (fun x : Fin (n + 1) → X => star (createRaw μ isBoson ψ f.1 x) * g.1 x) =
      fun x => ((Real.sqrt (n + 1 : ℝ) : ℂ)⁻¹) * ∑ k : Fin (n + 1), statSign isBoson ^ k.val * (star (ψ (x k)) * star (f.1 (x ∘ k.succAbove)) * g.1 x) := by
    ext x; unfold createRaw
    rw [star_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, star_sum, mul_assoc, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_; rw [star_mul, star_mul, star_pow, star_statSign]; ring
  rw [hraw, integral_const_mul, integral_finsetSum _ fun k _ => hterm_int k]
  simp_rw [integral_const_mul, hterm_eq]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsq : ((n + 1 : ℕ) : ℂ) = (Real.sqrt (n + 1 : ℝ) : ℂ) * (Real.sqrt (n + 1 : ℝ) : ℂ) := by
    exact_mod_cast (Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (n + 1 : ℝ))).symm
  rw [show ((Real.sqrt (n + 1 : ℝ) : ℂ)⁻¹) * (((n + 1 : ℕ) : ℂ) * ∫ y, star (ψ (y 0)) * star (f.1 (y ∘ Fin.succ)) * g.1 y ∂(prodMeasure μ (n + 1))) =
      (Real.sqrt (n + 1 : ℝ) : ℂ) * ∫ y, star (ψ (y 0)) * star (f.1 (y ∘ Fin.succ)) * g.1 y ∂(prodMeasure μ (n + 1)) by rw [hsq]; field_simp [hsqrt_ne]]
  have h0_int : Integrable (fun y : Fin (n + 1) → X => star (ψ (y 0)) * star (f.1 (y ∘ Fin.succ)) * g.1 y) (prodMeasure μ (n + 1)) :=
    (((memLp_prod_term μ ψ f.1 0).star).integrable_mul (Lp.memLp g.1)).congr (ae_of_all _ fun y => by simp [star_mul, mul_comm, mul_assoc, Fin.succAbove_zero])
  have hfub : ∫ y, star (ψ (y 0)) * star (f.1 (y ∘ Fin.succ)) * g.1 y ∂(prodMeasure μ (n + 1)) =
      ∫ x, star (f.1 x) * ∫ q, star (ψ q) * g.1 (Fin.cons q x) ∂μ ∂(prodMeasure μ n) := by
    rw [← (mp_consEquiv μ).integral_comp' (g := fun y => star (ψ (y 0)) * star (f.1 (y ∘ Fin.succ)) * g.1 y),
        integral_prod_symm (fun p : X × (Fin n → X) => star (ψ (consEquiv n p 0)) * star (f.1 (consEquiv n p ∘ Fin.succ)) * g.1 (consEquiv n p))
          (((mp_consEquiv μ).integrable_comp_emb (consEquiv n).measurableEmbedding).mpr h0_int)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_); dsimp only; rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun q => by dsimp only; simp only [consEquiv_apply, Fin.cons_zero, Fin.cons_comp_succ]; ring)
  rw [hfub, ← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun x => by simp only [annihilRaw]; ring)
theorem annihilSector_createSector_zero (isBoson : Bool) (ψ χ : Lp ℂ 2 μ) (f : SectorLp μ isBoson 0) :
    annihilSector μ isBoson ψ (createSector μ isBoson χ f) = ⟪ψ, χ⟫_ℂ • f := by
  apply Subtype.ext; apply Lp.ext
  have hae_x : ∀ᵐ x ∂(prodMeasure μ 0), ∀ᵐ q ∂μ, (createSector μ isBoson χ f).1 (Fin.cons q x) = χ q * f.1 x :=
    (ae_cons_of_ae μ (createRaw_memLp μ isBoson χ f.1).coeFn_toLp).mono fun x hx => hx.mono fun q hq => by
      change (createRaw_memLp μ isBoson χ f.1).toLp _ (Fin.cons q x) = _; rw [hq, createRaw]; simp
  filter_upwards [(annihilRaw_memLp μ ψ (createSector μ isBoson χ f).1).coeFn_toLp, Lp.coeFn_smul (⟪ψ, χ⟫_ℂ) f.1, hae_x] with x h1 h2 hx
  change (annihilRaw_memLp μ ψ (createSector μ isBoson χ f).1).toLp _ x = (⟪ψ, χ⟫_ℂ • f.1) x
  rw [h1, h2, Pi.smul_apply, smul_eq_mul]; simp only [annihilRaw, Nat.cast_zero, zero_add, Real.sqrt_one, Complex.ofReal_one, one_mul]
  rw [show ∫ q : X, star (ψ q) * (createSector μ isBoson χ f).1 (Fin.cons q x) ∂μ = (∫ q : X, star (ψ q) * χ q ∂μ) * f.1 x by
    rw [← integral_mul_const]; exact integral_congr_ae (hx.mono fun q hq => by dsimp only; rw [hq, mul_assoc]), L2.inner_def]
  congr 1; exact integral_congr_ae (ae_of_all _ fun q => by simp [RCLike.inner_apply, mul_comm])
theorem annihilSector_createSector_succ (isBoson : Bool) {n : ℕ} (ψ χ : Lp ℂ 2 μ) (f : SectorLp μ isBoson (n + 1)) :
    annihilSector μ isBoson ψ (createSector μ isBoson χ f) -
      statSign isBoson • createSector μ isBoson χ (annihilSector μ isBoson ψ f) = ⟪ψ, χ⟫_ℂ • f := by
  apply Subtype.ext; apply Lp.ext
  have hsq1 : (Real.sqrt (n + 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq2 : (Real.sqrt (n + 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have hj_slice : ∀ j : Fin (n + 1), ∀ᵐ x ∂(prodMeasure μ (n + 1)),
      Integrable (fun q : X => star (ψ q) * f.1 (Fin.cons q (x ∘ j.succAbove))) μ ∧
        (annihilSector μ isBoson ψ f).1 (x ∘ j.succAbove) = annihilRaw μ ψ f.1 (x ∘ j.succAbove) := fun j =>
    ((qmp_succAbove μ j).ae (ae_integrable_annihil_slice μ ψ f.1)).and ((qmp_succAbove μ j).ae (annihilRaw_memLp μ ψ f.1).coeFn_toLp)
  have hψχ_int : Integrable (fun q : X => star (ψ q) * χ q) μ := ((Lp.memLp ψ).star).integrable_mul (Lp.memLp χ)
  filter_upwards [Lp.coeFn_sub (annihilSector μ isBoson ψ (createSector μ isBoson χ f)).1 (statSign isBoson • createSector μ isBoson χ (annihilSector μ isBoson ψ f)).1,
    (annihilRaw_memLp μ ψ (createSector μ isBoson χ f).1).coeFn_toLp, Lp.coeFn_smul (statSign isBoson) (createSector μ isBoson χ (annihilSector μ isBoson ψ f)).1,
    (createRaw_memLp μ isBoson χ (annihilSector μ isBoson ψ f).1).coeFn_toLp, Lp.coeFn_smul (⟪ψ, χ⟫_ℂ) f.1,
    ae_cons_of_ae μ (createRaw_memLp μ isBoson χ f.1).coeFn_toLp, ae_all_iff.mpr hj_slice] with x hsub ha hsm hc hsmr hcr hj
  change ((annihilSector μ isBoson ψ (createSector μ isBoson χ f)).1 - (statSign isBoson • createSector μ isBoson χ (annihilSector μ isBoson ψ f)).1) x = (⟪ψ, χ⟫_ℂ • f.1) x
  rw [hsub, Pi.sub_apply]
  change (annihilRaw_memLp μ ψ (createSector μ isBoson χ f).1).toLp _ x - (statSign isBoson • (createSector μ isBoson χ (annihilSector μ isBoson ψ f)).1) x = _
  rw [ha, hsm, Pi.smul_apply]
  change annihilRaw μ ψ (createSector μ isBoson χ f).1 x - statSign isBoson • (createRaw_memLp μ isBoson χ (annihilSector μ isBoson ψ f).1).toLp _ x = _
  rw [hc, hsmr, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; simp only [annihilRaw, createRaw, Nat.cast_add, Nat.cast_one]
  have hcast : ((n : ℝ) + 1 + 1) = (n + 2 : ℝ) := by ring
  have hcons_sa : ∀ (q : X) (j : Fin (n + 1)), Fin.cons q x ∘ j.succ.succAbove = Fin.cons q (x ∘ j.succAbove) := fun q j => by
    ext i; refine Fin.cases (by simp [Fin.succAbove_of_castSucc_lt j.succ 0 (Fin.succ_pos j)]) (fun r => ?_) i
    by_cases hlt : r.castSucc < j
    · simp [Fin.succAbove_of_castSucc_lt j.succ r.succ (by simpa [Fin.lt_def] using hlt), Fin.succAbove_of_castSucc_lt j r hlt]
    · simp [Fin.succAbove_of_le_castSucc j.succ r.succ (by simpa [Fin.le_def] using not_lt.mp hlt), Fin.succAbove_of_le_castSucc j r (not_lt.mp hlt)]
  have hint_eq : ∫ q : X, star (ψ q) * (createSector μ isBoson χ f).1 (Fin.cons q x) ∂μ =
      ((Real.sqrt (n + 2 : ℝ) : ℂ)⁻¹) * (⟪ψ, χ⟫_ℂ * f.1 x + statSign isBoson * ∑ j : Fin (n + 1), statSign isBoson ^ j.val * χ (x j) *
            ∫ q : X, star (ψ q) * f.1 (Fin.cons q (x ∘ j.succAbove)) ∂μ) := by
    have hpt : (fun q : X => star (ψ q) * (createSector μ isBoson χ f).1 (Fin.cons q x)) =ᵐ[μ]
        fun q => ((Real.sqrt (n + 2 : ℝ) : ℂ)⁻¹) * (star (ψ q) * χ q * f.1 x +
            ∑ j : Fin (n + 1), (statSign isBoson * statSign isBoson ^ j.val * χ (x j)) * (star (ψ q) * f.1 (Fin.cons q (x ∘ j.succAbove)))) :=
      hcr.mono fun q hq => by
        change star (ψ q) * ((createRaw_memLp μ isBoson χ f.1).toLp _ (Fin.cons q x)) = _; rw [hq, createRaw, Fin.sum_univ_succ]
        simp only [Nat.cast_add, Nat.cast_one, hcast, Fin.val_zero, pow_zero, one_mul, Fin.cons_zero, Fin.succAbove_zero, Fin.cons_comp_succ, Fin.cons_succ, Fin.val_succ, pow_succ, hcons_sa]
        rw [mul_left_comm (star (ψ q)), mul_add]; congr 1
        refine congrArg₂ (· + ·) (by ring) ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [integral_congr_ae hpt, integral_const_mul]; congr 1
    rw [integral_add (hψχ_int.mul_const (f.1 x)) (integrable_finsetSum _ fun j _ => (hj j).1.const_mul _),
        integral_mul_const, integral_finsetSum _ fun j _ => (hj j).1.const_mul _,
        show ∫ q : X, star (ψ q) * χ q ∂μ = ⟪ψ, χ⟫_ℂ by rw [L2.inner_def]; exact integral_congr_ae (ae_of_all _ fun q => by simp [RCLike.inner_apply, mul_comm]),
        Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun j _ => ?_; rw [integral_const_mul]; ring
  rw [hcast, hint_eq, show ∑ j : Fin (n + 1), statSign isBoson ^ j.val * χ (x j) * (annihilSector μ isBoson ψ f).1 (x ∘ j.succAbove) =
      (Real.sqrt (n + 1 : ℝ) : ℂ) * ∑ j : Fin (n + 1), statSign isBoson ^ j.val * χ (x j) * ∫ q : X, star (ψ q) * f.1 (Fin.cons q (x ∘ j.succAbove)) ∂μ by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; rw [(hj j).2, annihilRaw]; ring]; field_simp [hsq1, hsq2]; ring
theorem createSector_createSector (isBoson : Bool) {n : ℕ} (ψ χ : Lp ℂ 2 μ) (f : SectorLp μ isBoson n) :
    createSector μ isBoson ψ (createSector μ isBoson χ f) = statSign isBoson • createSector μ isBoson χ (createSector μ isBoson ψ f) := by
  apply Subtype.ext; apply Lp.ext
  have hcr_j : ∀ (φ : Lp ℂ 2 μ) (k : Fin (n + 2)), ∀ᵐ x ∂(prodMeasure μ (n + 2)), (createSector μ isBoson φ f).1 (x ∘ k.succAbove) = createRaw μ isBoson φ f.1 (x ∘ k.succAbove) :=
    fun φ k => (qmp_succAbove μ k).ae (createRaw_memLp μ isBoson φ f.1).coeFn_toLp
  filter_upwards [(createRaw_memLp μ isBoson ψ (createSector μ isBoson χ f).1).coeFn_toLp,
    Lp.coeFn_smul (statSign isBoson) (createSector μ isBoson χ (createSector μ isBoson ψ f)).1,
    (createRaw_memLp μ isBoson χ (createSector μ isBoson ψ f).1).coeFn_toLp, ae_all_iff.mpr (hcr_j χ), ae_all_iff.mpr (hcr_j ψ)] with x h1 hsm h2 hc1 hc2
  change (createRaw_memLp μ isBoson ψ (createSector μ isBoson χ f).1).toLp _ x = (statSign isBoson • (createSector μ isBoson χ (createSector μ isBoson ψ f)).1) x
  rw [h1, hsm, Pi.smul_apply]
  change createRaw μ isBoson ψ (createSector μ isBoson χ f).1 x = statSign isBoson • (createRaw_memLp μ isBoson χ (createSector μ isBoson ψ f).1).toLp _ x
  rw [h2, smul_eq_mul]; simp only [createRaw]
  have hexp : ∀ (φ₁ φ₂ : Lp ℂ 2 μ), (∀ k : Fin (n + 2), (createSector μ isBoson φ₂ f).1 (x ∘ k.succAbove) = createRaw μ isBoson φ₂ f.1 (x ∘ k.succAbove)) →
      ∑ k : Fin (n + 2), statSign isBoson ^ k.val * φ₁ (x k) * (createSector μ isBoson φ₂ f).1 (x ∘ k.succAbove) =
        ((Real.sqrt (n + 1 : ℝ) : ℂ)⁻¹) * ∑ p : Fin (n + 2) × Fin (n + 1), statSign isBoson ^ (p.1.val + p.2.val) * φ₁ (x p.1) * φ₂ (x (p.1.succAbove p.2)) * f.1 (x ∘ p.1.succAbove ∘ p.2.succAbove) :=
    fun φ₁ φ₂ h => by
      rw [Fintype.sum_prod_type (f := fun p : Fin (n + 2) × Fin (n + 1) => statSign isBoson ^ (p.1.val + p.2.val) * φ₁ (x p.1) * φ₂ (x (p.1.succAbove p.2)) * f.1 (x ∘ p.1.succAbove ∘ p.2.succAbove)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_; rw [h k, createRaw, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_; simp only [Function.comp_apply, Function.comp_assoc, pow_add]; ring
  rw [hexp ψ χ hc1, hexp χ ψ hc2]
  have hswap : ∑ p : Fin (n + 2) × Fin (n + 1),
        statSign isBoson ^ (p.1.val + p.2.val) * ψ (x p.1) * χ (x (p.1.succAbove p.2)) * f.1 (x ∘ p.1.succAbove ∘ p.2.succAbove) =
      statSign isBoson * ∑ p : Fin (n + 2) × Fin (n + 1),
        statSign isBoson ^ (p.1.val + p.2.val) * χ (x p.1) * ψ (x (p.1.succAbove p.2)) * f.1 (x ∘ p.1.succAbove ∘ p.2.succAbove) := by
    rw [← Equiv.sum_comp succAboveSwapEquiv (fun p : Fin (n + 2) × Fin (n + 1) =>
      statSign isBoson ^ (p.1.val + p.2.val) * χ (x p.1) * ψ (x (p.1.succAbove p.2)) * f.1 (x ∘ p.1.succAbove ∘ p.2.succAbove)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨k, j⟩ _ => ?_
    rcases succAboveSwap_props isBoson k j with ⟨h1, h2, h3, h4⟩
    have hcomp : x ∘ (succAboveSwapEquiv (k, j)).1.succAbove ∘ (succAboveSwapEquiv (k, j)).2.succAbove = x ∘ k.succAbove ∘ j.succAbove := by
      rw [← h3]
    rw [h4, h2, hcomp, h1]; ring_nf; rw [statSign_pow_two]; ring
  rw [hswap]; ring

theorem annihilSector_annihilSector (isBoson : Bool) {n : ℕ} (ψ χ : Lp ℂ 2 μ) (g : SectorLp μ isBoson (n + 2)) :
    annihilSector μ isBoson ψ (annihilSector μ isBoson χ g) =
      statSign isBoson • annihilSector μ isBoson χ (annihilSector μ isBoson ψ g) := by
  set d := annihilSector μ isBoson ψ (annihilSector μ isBoson χ g) -
    statSign isBoson • annihilSector μ isBoson χ (annihilSector μ isBoson ψ g)
  have hinner : ⟪d.1, d.1⟫_ℂ = 0 := by
    have h1 : ⟪d.1, (annihilSector μ isBoson ψ (annihilSector μ isBoson χ g)).1⟫_ℂ =
        ⟪d.1, (statSign isBoson • annihilSector μ isBoson χ (annihilSector μ isBoson ψ g)).1⟫_ℂ := by
      rw [← inner_createSector_left, ← inner_createSector_left, createSector_createSector,
          Submodule.coe_smul, inner_smul_left, ← Complex.star_def, star_statSign,
          inner_createSector_left, inner_createSector_left, ← inner_smul_right]; rfl
    change ⟪d.1, (annihilSector μ isBoson ψ (annihilSector μ isBoson χ g)).1 -
      (statSign isBoson • annihilSector μ isBoson χ (annihilSector μ isBoson ψ g)).1⟫_ℂ = 0
    rw [inner_sub_right, h1, sub_self]
  exact sub_eq_zero.mp (Subtype.ext (inner_self_eq_zero.mp hinner))

/-! ### Section 4: Full Fock-Domain Operators and Unified CCR / CAR Algebra -/

/-- Creation `a†(ψ)` / `c†(ψ)` and annihilation `a(ψ)` / `c(ψ)` linear operators on `FockDom μ isBoson`. -/
def createOp (isBoson : Bool) (ψ : Lp ℂ 2 μ) : FockDom μ isBoson →ₗ[ℂ] FockDom μ isBoson :=
  DFinsupp.lsum ℂ fun n => (DFinsupp.lsingle (n + 1)).comp (createSector μ isBoson ψ)
def annihilOp (isBoson : Bool) (ψ : Lp ℂ 2 μ) : FockDom μ isBoson →ₗ[ℂ] FockDom μ isBoson :=
  DFinsupp.lsum ℂ fun n => match n with | 0 => 0 | k + 1 => (DFinsupp.lsingle k).comp (annihilSector μ isBoson ψ)
@[simp] theorem createOp_single (isBoson : Bool) (ψ : Lp ℂ 2 μ) {n : ℕ} (f : SectorLp μ isBoson n) :
    createOp μ isBoson ψ (DFinsupp.single n f) = DFinsupp.single (n + 1) (createSector μ isBoson ψ f) := by simp [createOp]
@[simp] theorem annihilOp_single_zero (isBoson : Bool) (ψ : Lp ℂ 2 μ) (f : SectorLp μ isBoson 0) :
    annihilOp μ isBoson ψ (DFinsupp.single 0 f) = 0 := by simp [annihilOp]
@[simp] theorem annihilOp_single_succ (isBoson : Bool) (ψ : Lp ℂ 2 μ) {n : ℕ} (f : SectorLp μ isBoson (n + 1)) :
    annihilOp μ isBoson ψ (DFinsupp.single (n + 1) f) = DFinsupp.single n (annihilSector μ isBoson ψ f) := by simp [annihilOp]
@[simp] theorem annihilOp_vac (isBoson : Bool) (ψ : Lp ℂ 2 μ) : annihilOp μ isBoson ψ (fockVac μ isBoson) = 0 := annihilOp_single_zero μ isBoson ψ _
theorem fockInner_single_same {isBoson : Bool} {n : ℕ} (f g : SectorLp μ isBoson n) :
    fockInner μ (DFinsupp.single n f) (DFinsupp.single n g) = ⟪f.1, g.1⟫_ℂ := by
  rw [fockInner_eq_sum μ _ _ (s := {n}) DFinsupp.support_single_subset]; simp
theorem fockInner_single_ne {isBoson : Bool} {m n : ℕ} (h : m ≠ n) (f : SectorLp μ isBoson m) (g : SectorLp μ isBoson n) :
    fockInner μ (DFinsupp.single m f) (DFinsupp.single n g) = 0 := by
  rw [fockInner_eq_sum μ _ _ (s := {m}) DFinsupp.support_single_subset, Finset.sum_singleton]; simp [h.symm]
/-- **Exact Mutual Adjointness:** `⟪a†(ψ) Φ, Ψ⟫ = ⟪Φ, a(ψ) Ψ⟫` (and `⟪c†(ψ) Φ, Ψ⟫ = ⟪Φ, c(ψ) Ψ⟫`). -/
theorem fockInner_createOp_left (isBoson : Bool) (ψ : Lp ℂ 2 μ) (Φ Ψ : FockDom μ isBoson) :
    fockInner μ (createOp μ isBoson ψ Φ) Ψ = fockInner μ Φ (annihilOp μ isBoson ψ Ψ) := by
  induction Φ using DFinsupp.induction with
  | h0 => simp
  | ha n f Φ' _ _ ih =>
    rw [map_add, fockInner_add_left, fockInner_add_left, ih]; congr 1; clear ih
    induction Ψ using DFinsupp.induction with
    | h0 => simp
    | ha m g Ψ' _ _ ih2 =>
      rw [map_add, fockInner_add_right, fockInner_add_right, ih2]; congr 1; rw [createOp_single]
      cases m with
      | zero => rw [annihilOp_single_zero, fockInner_single_ne μ (Nat.succ_ne_zero n), fockInner_zero_right]
      | succ k =>
        rw [annihilOp_single_succ]
        by_cases h : n = k
        · subst h; rw [fockInner_single_same, fockInner_single_same, inner_createSector_left]
        · rw [fockInner_single_ne μ (by omega), fockInner_single_ne μ h]
/-- **Exact Unified CCR / CAR Algebra on Full Fock Domain:**
`a(ψ) a†(χ) - s · a†(χ) a(ψ) = ⟪ψ, χ⟫_ℂ · id` (`s = +1` bosonic CCR, `s = -1` fermionic CAR). -/
theorem annihilOp_createOp_relation (isBoson : Bool) (ψ χ : Lp ℂ 2 μ) (Φ : FockDom μ isBoson) :
    annihilOp μ isBoson ψ (createOp μ isBoson χ Φ) - statSign isBoson • createOp μ isBoson χ (annihilOp μ isBoson ψ Φ) = ⟪ψ, χ⟫_ℂ • Φ := by
  have hlin : (annihilOp μ isBoson ψ).comp (createOp μ isBoson χ) -
      statSign isBoson • ((createOp μ isBoson χ).comp (annihilOp μ isBoson ψ)) = ⟪ψ, χ⟫_ℂ • LinearMap.id := by
    refine DFinsupp.lhom_ext' fun n => LinearMap.ext fun f => ?_
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, DFinsupp.lsingle_apply]
    cases n with
    | zero => rw [createOp_single, annihilOp_single_succ, annihilOp_single_zero, map_zero, smul_zero, sub_zero,
        annihilSector_createSector_zero, DFinsupp.single_smul]
    | succ k => rw [createOp_single, annihilOp_single_succ, annihilOp_single_succ, createOp_single,
        ← DFinsupp.single_smul, ← DFinsupp.single_sub, annihilSector_createSector_succ, DFinsupp.single_smul]
  simpa only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] using LinearMap.congr_fun hlin Φ
/-- **Creation & Annihilation Commutation / Anticommutation:** `a†(ψ) a†(χ) = s · a†(χ) a†(ψ)` and `a(ψ) a(χ) = s · a(χ) a(ψ)`. -/
theorem createOp_createOp_relation (isBoson : Bool) (ψ χ : Lp ℂ 2 μ) (Φ : FockDom μ isBoson) :
    createOp μ isBoson ψ (createOp μ isBoson χ Φ) = statSign isBoson • createOp μ isBoson χ (createOp μ isBoson ψ Φ) := by
  have hlin : (createOp μ isBoson ψ).comp (createOp μ isBoson χ) = statSign isBoson • ((createOp μ isBoson χ).comp (createOp μ isBoson ψ)) := by
    refine DFinsupp.lhom_ext' fun n => LinearMap.ext fun f => ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, DFinsupp.lsingle_apply]
    rw [createOp_single, createOp_single, createOp_single, createOp_single, createSector_createSector, DFinsupp.single_smul]
  simpa only [LinearMap.comp_apply, LinearMap.smul_apply] using LinearMap.congr_fun hlin Φ
theorem annihilOp_annihilOp_relation (isBoson : Bool) (ψ χ : Lp ℂ 2 μ) (Φ : FockDom μ isBoson) :
    annihilOp μ isBoson ψ (annihilOp μ isBoson χ Φ) = statSign isBoson • annihilOp μ isBoson χ (annihilOp μ isBoson ψ Φ) := by
  have hlin : (annihilOp μ isBoson ψ).comp (annihilOp μ isBoson χ) = statSign isBoson • ((annihilOp μ isBoson χ).comp (annihilOp μ isBoson ψ)) := by
    refine DFinsupp.lhom_ext' fun n => LinearMap.ext fun f => ?_
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, DFinsupp.lsingle_apply]
    rcases n with _ | _ | k
    · simp
    · simp
    · rw [annihilOp_single_succ, annihilOp_single_succ, annihilOp_single_succ, annihilOp_single_succ, annihilSector_annihilSector, DFinsupp.single_smul]
  simpa only [LinearMap.comp_apply, LinearMap.smul_apply] using LinearMap.congr_fun hlin Φ
/-- Vacuum 2-point expectation `⟪Ω, a(ψ) a†(χ) Ω⟫ = ⟪ψ, χ⟫_ℂ` and 1-particle overlap `⟪a†(ψ) Ω, a†(χ) Ω⟫ = ⟪ψ, χ⟫_ℂ`. -/
theorem fockInner_vac_annihil_create (isBoson : Bool) (ψ χ : Lp ℂ 2 μ) :
    fockInner μ (fockVac μ isBoson) (annihilOp μ isBoson ψ (createOp μ isBoson χ (fockVac μ isBoson))) = ⟪ψ, χ⟫_ℂ := by
  have h := annihilOp_createOp_relation μ isBoson ψ χ (fockVac μ isBoson)
  rw [annihilOp_vac, map_zero, smul_zero, sub_zero] at h; rw [h, fockInner_smul_right, fockInner_vac_vac, mul_one]
theorem fockInner_create_vac_create_vac (isBoson : Bool) (ψ χ : Lp ℂ 2 μ) :
    fockInner μ (createOp μ isBoson ψ (fockVac μ isBoson)) (createOp μ isBoson χ (fockVac μ isBoson)) = ⟪ψ, χ⟫_ℂ := by
  rw [fockInner_createOp_left, fockInner_vac_annihil_create]

end FockSpace
end
end EverythingIsALie.Spacetime.WightmanTube