/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D.JostWLCConverseAndIff4D

/-!
# Shared Wightman Backgrounds, Relative Locality & Direct-Sum Multi-Field Systems

Provides the multi-field axiomatic framework on a fixed Hilbert space, unitary Poincaré
representation, vacuum, and dense invariant domain for the 4D Borchers Equivalence Class Theorem:

1. **Shared Background & Compatible Fields (`WightmanBackground4D`, `FieldOnBackground4D`):**
   A `WightmanBackground4D H` fixes `(U, spectral_condition, Ω, domain)`. A `FieldOnBackground4D bg ρ`
   is a covariant, adjoint-paired, weakly Schwartz-continuous field on `bg.domain` (NOT requiring
   vacuum cyclicity). Every `StandardWightmanField4D` extracts a background and field, and every
   vacuum-cyclic `FieldOnBackground4D` promotes back to `StandardWightmanField4D`.
2. **Relative Spacelike Locality (`RelativelyLocal4D`):**
   All-pair relative locality on `bg.domain` with normal-statistics sign `(-1)^(ρ₁.parity * ρ₂.parity)`
   for strictly spacelike-separated test functions (`tsupport f` spacelike to `tsupport g`).
3. **Direct-Sum Spinor Representation & Joint Field (`directSumSpinorRep`, `directSumField`):**
   Combines two same-parity fields `(φ, ψ)` (`Even ρ₁.parity ↔ Even ρ₂.parity`) into a single
   `StandardWightmanField4D (directSumSpinorRep ρ₁ ρ₂ hpar) H` inheriting vacuum cyclicity from `φ`,
   so all extended-tube BHW and Jost `WLC ⟺ CPT` machinery applies directly to mixed words.
-/

namespace SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix InnerProductSpace

noncomputable section

/-! ### Section 1: Shared Wightman Background, Compatible Fields & Relative Locality -/

/-- Shared 4D Wightman Hilbert-space background `(H, U, Ω, 𝒟)`: unitary Poincaré representation
obeying the SNAG forward-cone spectral condition, normalized invariant vacuum `Ω`, and dense
Poincaré-invariant domain `domain` containing `Ω`. -/
structure WightmanBackground4D (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  U : PoincareCover →* (H →ₗᵢ[ℂ] H)
  U_trans_cont : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ
  spectral_condition : (snagCovariantMomentumPVM U U_trans_cont).E ClosedForwardCone = 1
  Ω : H
  Ω_norm : ‖Ω‖ = 1
  Ω_inv : ∀ g : PoincareCover, U g Ω = Ω
  domain : Submodule ℂ H
  domain_dense : Dense (domain : Set H)
  Ω_mem_domain : Ω ∈ domain
  domain_poincare_inv : ∀ (g : PoincareCover) {ψ : H}, ψ ∈ domain → U g ψ ∈ domain

/-- A 4D covariant, adjoint-paired, weakly Schwartz-continuous quantum field transforming in
`ρ : SpinorRep d` on a fixed `WightmanBackground4D H` (NOT requiring vacuum cyclicity). -/
structure FieldOnBackground4D {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (bg : WightmanBackground4D H) {d : ℕ} (ρ : SpinorRep d) where
  field : Fin d → TestFn4D →ₗ[ℂ] (bg.domain →ₗ[ℂ] bg.domain)
  fieldAdj : Fin d → TestFn4D →ₗ[ℂ] (bg.domain →ₗ[ℂ] bg.domain)
  field_adj_inner : ∀ α f (ψ χ : bg.domain),
    ⟪(field α f ψ : H), (χ : H)⟫_ℂ = ⟪(ψ : H), (fieldAdj α (conjTestFn f) χ : H)⟫_ℂ
  poincare_covariant : ∀ (g : PoincareCover) (α : Fin d) (f : TestFn4D) (ψ : bg.domain),
    bg.U g (field α f ψ : H) =
      ∑ β : Fin d, (ρ.toRealRep g.rot⁻¹ α β) •
        (field β (poincareTestAct g f) ⟨bg.U g (ψ : H), bg.domain_poincare_inv g ψ.2⟩ : H)
  field_weak_continuous : ∀ (α : Fin d) (φ ψ : bg.domain),
    Continuous fun f : TestFn4D => ⟪(φ : H), (field α f ψ : H)⟫_ℂ

section BackgroundOps
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {bg : WightmanBackground4D H}

/-- Unified field (`b = false`) or adjoint (`b = true`) operator on `bg.domain`. -/
def FieldOnBackground4D.op {d : ℕ} {ρ : SpinorRep d} (ψ : FieldOnBackground4D bg ρ)
    (b : Bool) (α : Fin d) (f : TestFn4D) : bg.domain →ₗ[ℂ] bg.domain :=
  if b then ψ.fieldAdj α f else ψ.field α f

lemma FieldOnBackground4D.op_adj_inner {d : ℕ} {ρ : SpinorRep d} (ψ : FieldOnBackground4D bg ρ)
    (b : Bool) (α : Fin d) (f : TestFn4D) (u v : bg.domain) :
    ⟪(ψ.op b α f u : H), (v : H)⟫_ℂ = ⟪(u : H), (ψ.op (!b) α (conjTestFn f) v : H)⟫_ℂ := by
  cases b
  · exact ψ.field_adj_inner α f u v
  · rw [← inner_conj_symm, ← inner_conj_symm (x := (u : H))]; congr 1
    have h := ψ.field_adj_inner α (conjTestFn f) v u
    have hcc : conjTestFn (conjTestFn f) = f := by ext x; simp [conjTestFn_apply]
    rw [hcc] at h; exact h.symm

lemma FieldOnBackground4D.field_domain_continuous {d : ℕ} {ρ : SpinorRep d}
    (ψ : FieldOnBackground4D bg ρ) (α : Fin d) (u : bg.domain) :
    Continuous fun f : TestFn4D => (ψ.field α f u : H) := by
  let T : TestFn4D →ₗ[ℂ] H :=
    { toFun := fun f => (ψ.field α f u : H)
      map_add' := fun f g => by rw [map_add, LinearMap.add_apply, Submodule.coe_add]
      map_smul' := fun c f => by rw [map_smul, LinearMap.smul_apply, Submodule.coe_smul_of_tower]; rfl }
  exact continuous_of_dense_weak_continuous bg.domain bg.domain_dense T fun φ =>
    ψ.field_weak_continuous α φ u

lemma FieldOnBackground4D.fieldAdj_domain_continuous {d : ℕ} {ρ : SpinorRep d}
    (ψ : FieldOnBackground4D bg ρ) (α : Fin d) (u : bg.domain) :
    Continuous fun f : TestFn4D => (ψ.fieldAdj α f u : H) := by
  let T : TestFn4D →ₗ[ℂ] H :=
    { toFun := fun f => (ψ.fieldAdj α f u : H)
      map_add' := fun f g => by rw [map_add, LinearMap.add_apply, Submodule.coe_add]
      map_smul' := fun c f => by rw [map_smul, LinearMap.smul_apply, Submodule.coe_smul_of_tower]; rfl }
  refine continuous_of_dense_weak_continuous bg.domain bg.domain_dense T fun φ => ?_
  have heq : (fun f : TestFn4D => ⟪(φ : H), T f⟫_ℂ) =
      fun f => starRingEnd ℂ ⟪(u : H), (ψ.field α (conjTestFn f) φ : H)⟫_ℂ := funext fun f => by
    have hcc : conjTestFn (conjTestFn f) = f := by ext x; simp [conjTestFn_apply]
    have h := ψ.field_adj_inner α (conjTestFn f) φ u; rw [hcc] at h
    change ⟪(φ : H), (ψ.fieldAdj α f u : H)⟫_ℂ = _; rw [← h, inner_conj_symm]
  rw [heq]; exact Complex.continuous_conj.comp ((ψ.field_weak_continuous α u φ).comp continuous_conjTestFn)

lemma FieldOnBackground4D.op_domain_continuous {d : ℕ} {ρ : SpinorRep d}
    (ψ : FieldOnBackground4D bg ρ) (b : Bool) (α : Fin d) (u : bg.domain) :
    Continuous fun f : TestFn4D => (ψ.op b α f u : H) := by
  cases b
  · exact ψ.field_domain_continuous α u
  · exact ψ.fieldAdj_domain_continuous α u

/-- Promotes a `FieldOnBackground4D` to a `PureWightmanField4D`. -/
def FieldOnBackground4D.toPureWightmanField4D {d : ℕ} {ρ : SpinorRep d}
    (ψ : FieldOnBackground4D bg ρ) : PureWightmanField4D ρ H where
  U := bg.U
  U_trans_cont := bg.U_trans_cont
  spectral_condition := bg.spectral_condition
  Ω := bg.Ω
  Ω_norm := bg.Ω_norm
  Ω_inv := bg.Ω_inv
  domain := bg.domain
  domain_dense := bg.domain_dense
  Ω_mem_domain := bg.Ω_mem_domain
  domain_poincare_inv := bg.domain_poincare_inv
  field := ψ.field
  fieldAdj := ψ.fieldAdj
  field_adj_inner := ψ.field_adj_inner
  poincare_covariant := ψ.poincare_covariant
  field_vac_continuous α := ψ.field_domain_continuous α ⟨bg.Ω, bg.Ω_mem_domain⟩
  fieldAdj_vac_continuous α := ψ.fieldAdj_domain_continuous α ⟨bg.Ω, bg.Ω_mem_domain⟩

/-- Promotes a vacuum-cyclic `FieldOnBackground4D` to a `StandardWightmanField4D`. -/
def FieldOnBackground4D.toStandardWightmanField4D {d : ℕ} {ρ : SpinorRep d}
    (ψ : FieldOnBackground4D bg ρ)
    (hcyc : Dense (Submodule.span ℂ
      (localPureStarFieldMonomials ψ.toPureWightmanField4D Set.univ) : Set H)) :
    StandardWightmanField4D ρ H where
  toPureWightmanField4D := ψ.toPureWightmanField4D
  field_weak_continuous := ψ.field_weak_continuous
  vacuum_cyclic := hcyc

/-- Extracts the shared `WightmanBackground4D` from any `StandardWightmanField4D`. -/
def backgroundOfStandardField {d : ℕ} {ρ : SpinorRep d}
    (F : StandardWightmanField4D ρ H) : WightmanBackground4D H where
  U := F.U
  U_trans_cont := F.U_trans_cont
  spectral_condition := F.spectral_condition
  Ω := F.Ω
  Ω_norm := F.Ω_norm
  Ω_inv := F.Ω_inv
  domain := F.domain
  domain_dense := F.domain_dense
  Ω_mem_domain := F.Ω_mem_domain
  domain_poincare_inv := F.domain_poincare_inv

/-- Views any `StandardWightmanField4D` as a `FieldOnBackground4D` over its own background. -/
def fieldOnBackgroundOfStandardField {d : ℕ} {ρ : SpinorRep d}
    (F : StandardWightmanField4D ρ H) : FieldOnBackground4D (backgroundOfStandardField F) ρ where
  field := F.field
  fieldAdj := F.fieldAdj
  field_adj_inner := F.field_adj_inner
  poincare_covariant := F.poincare_covariant
  field_weak_continuous := F.field_weak_continuous

/-- **Relative Spacelike Locality (`RelativelyLocal4D`):**
Two fields `ψ₁, ψ₂` on the same `WightmanBackground4D H` are relatively spacelike local if all
field/adjoint pairs obey the normal-statistics graded commutation relation
`ψ₁(f) ψ₂(g) = (-1)^(ρ₁.parity * ρ₂.parity) • ψ₂(g) ψ₁(f)` on `bg.domain` whenever
`StrictSpacelikeSeparated f g` (`tsupport f` spacelike to `tsupport g`). -/
def RelativelyLocal4D {d₁ d₂ : ℕ} {ρ₁ : SpinorRep d₁} {ρ₂ : SpinorRep d₂}
    (ψ₁ : FieldOnBackground4D bg ρ₁) (ψ₂ : FieldOnBackground4D bg ρ₂) : Prop :=
  ∀ (b₁ b₂ : Bool) (α : Fin d₁) (β : Fin d₂) (f g : TestFn4D),
    StrictSpacelikeSeparated f g → ∀ u : bg.domain,
      ψ₁.op b₁ α f (ψ₂.op b₂ β g u) =
        ((-1 : ℂ) ^ (ρ₁.parity * ρ₂.parity)) • ψ₂.op b₂ β g (ψ₁.op b₁ α f u)

lemma relativelyLocal4D_symm {d₁ d₂ : ℕ} {ρ₁ : SpinorRep d₁} {ρ₂ : SpinorRep d₂}
    {ψ₁ : FieldOnBackground4D bg ρ₁} {ψ₂ : FieldOnBackground4D bg ρ₂}
    (h : RelativelyLocal4D ψ₁ ψ₂) : RelativelyLocal4D ψ₂ ψ₁ := by
  intro b₂ b₁ β α g f hsep u
  have h1 := h b₁ b₂ α β f g (strictSpacelikeSeparated_symm hsep) u
  have hsq : ((-1 : ℂ) ^ (ρ₂.parity * ρ₁.parity)) * ((-1 : ℂ) ^ (ρ₁.parity * ρ₂.parity)) = 1 := by
    rw [mul_comm ρ₂.parity ρ₁.parity, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have h2 := congr_arg (((-1 : ℂ) ^ (ρ₂.parity * ρ₁.parity)) • ·) h1
  rw [smul_smul, hsq, one_smul] at h2
  exact h2.symm

lemma relativelyLocal4D_self_iff_strictLocal {d : ℕ} {ρ : SpinorRep d}
    (ψ : FieldOnBackground4D bg ρ)
    (hcyc : Dense (Submodule.span ℂ
      (localPureStarFieldMonomials ψ.toPureWightmanField4D Set.univ) : Set H)) :
    RelativelyLocal4D ψ ψ ↔ StrictRightStatisticsLocality (ψ.toStandardWightmanField4D hcyc) := by
  have hpar : ((-1 : ℂ) ^ (ρ.parity * ρ.parity)) = (-1 : ℂ) ^ ρ.parity := by
    by_cases h : Even ρ.parity
    · rw [(h.mul_right _).neg_one_pow, h.neg_one_pow]
    · have ho := Nat.not_even_iff_odd.mp h
      rw [(ho.mul ho).neg_one_pow, ho.neg_one_pow]
  constructor
  · intro h b₁ b₂ α β f g hsep u
    have h1 := h b₁ b₂ α β f g hsep u
    rw [hpar] at h1
    cases b₁ <;> cases b₂ <;> exact h1
  · intro h b₁ b₂ α β f g hsep u
    have h1 := h b₁ b₂ α β f g hsep u
    rw [hpar]
    cases b₁ <;> cases b₂ <;> exact h1

/-! ### Section 2: Direct-Sum Spinor Representation & Joint Multi-Field System -/

private lemma neg_one_pow_eq_of_even_iff {p₁ p₂ : ℕ} (hpar : Even p₁ ↔ Even p₂) :
    ((-1 : ℂ) ^ p₁) = (-1 : ℂ) ^ p₂ := by
  by_cases h : Even p₁
  · rw [h.neg_one_pow, (hpar.mp h).neg_one_pow]
  · rw [(Nat.not_even_iff_odd.mp h).neg_one_pow,
      (Nat.not_even_iff_odd.mp (mt hpar.mpr h)).neg_one_pow]

/-- Block-diagonal direct sum `ρ₁ ⊕ ρ₂ : SpinorRep (d₁ + d₂)` of two same-parity spinor
representations (`Even ρ₁.parity ↔ Even ρ₂.parity`). -/
def directSumSpinorRep {d₁ d₂ : ℕ} (ρ₁ : SpinorRep d₁) (ρ₂ : SpinorRep d₂)
    (hpar : Even ρ₁.parity ↔ Even ρ₂.parity) : SpinorRep (d₁ + d₂) where
  holoRep :=
    { toFun := fun g i j =>
        match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
        | Sum.inl i₁, Sum.inl j₁ => ρ₁.holoRep g i₁ j₁
        | Sum.inr i₂, Sum.inr j₂ => ρ₂.holoRep g i₂ j₂
        | _, _ => 0
      map_one' := by
        ext i j; simp only [Matrix.one_apply]
        cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j <;>
          simp only [map_one, Matrix.one_apply]
        · by_cases h : i = j
          · subst h; rw [hi] at hj; cases hj; simp
          · rw [if_neg h, if_neg fun h' => h (finSumFinEquiv.symm.injective (by rw [hi, hj, h']))]
        · rw [if_neg fun h => by subst h; rw [hi] at hj; cases hj]
        · rw [if_neg fun h => by subst h; rw [hi] at hj; cases hj]
        · by_cases h : i = j
          · subst h; rw [hi] at hj; cases hj; simp
          · rw [if_neg h, if_neg fun h' => h (finSumFinEquiv.symm.injective (by rw [hi, hj, h']))]
      map_mul' := fun g₁ g₂ => by
        ext i j
        change (match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
            | Sum.inl i₁, Sum.inl j₁ => ρ₁.holoRep (g₁ * g₂) i₁ j₁
            | Sum.inr i₂, Sum.inr j₂ => ρ₂.holoRep (g₁ * g₂) i₂ j₂
            | _, _ => 0) =
          ∑ k : Fin (d₁ + d₂),
            (match finSumFinEquiv.symm i, finSumFinEquiv.symm k with
              | Sum.inl i₁, Sum.inl k₁ => ρ₁.holoRep g₁ i₁ k₁
              | Sum.inr i₂, Sum.inr k₂ => ρ₂.holoRep g₁ i₂ k₂
              | _, _ => 0) *
            (match finSumFinEquiv.symm k, finSumFinEquiv.symm j with
              | Sum.inl k₁, Sum.inl j₁ => ρ₁.holoRep g₂ k₁ j₁
              | Sum.inr k₂, Sum.inr j₂ => ρ₂.holoRep g₂ k₂ j₂
              | _, _ => 0)
        rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
        cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j <;>
          simp only [Equiv.symm_apply_apply, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
        · exact congr_fun (congr_fun (map_mul ρ₁.holoRep g₁ g₂) _) _
        · exact congr_fun (congr_fun (map_mul ρ₂.holoRep g₁ g₂) _) _ }
  parity := ρ₁.parity
  adj_compat := fun A => by
    ext i j
    change star (match finSumFinEquiv.symm j, finSumFinEquiv.symm i with
        | Sum.inl j₁, Sum.inl i₁ => ρ₁.holoRep (A, sl2cAdjInv A) j₁ i₁
        | Sum.inr j₂, Sum.inr i₂ => ρ₂.holoRep (A, sl2cAdjInv A) j₂ i₂
        | _, _ => 0) =
      match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
      | Sum.inl i₁, Sum.inl j₁ => ρ₁.holoRep ((sl2cAdjInv A)⁻¹, A⁻¹) i₁ j₁
      | Sum.inr i₂, Sum.inr j₂ => ρ₂.holoRep ((sl2cAdjInv A)⁻¹, A⁻¹) i₂ j₂
      | _, _ => 0
    cases hi : finSumFinEquiv.symm i with
    | inl i₁ =>
      cases hj : finSumFinEquiv.symm j with
      | inl j₁ => exact congr_fun (congr_fun (ρ₁.adj_compat A) i₁) j₁
      | inr j₂ => exact star_zero ℂ
    | inr i₂ =>
      cases hj : finSumFinEquiv.symm j with
      | inl j₁ => exact star_zero ℂ
      | inr j₂ => exact congr_fun (congr_fun (ρ₂.adj_compat A) i₂) j₂
  map_neg_one := by
    ext i j
    change (match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
        | Sum.inl i₁, Sum.inl j₁ => ρ₁.holoRep (-1, -1) i₁ j₁
        | Sum.inr i₂, Sum.inr j₂ => ρ₂.holoRep (-1, -1) i₂ j₂
        | _, _ => 0) =
      ((-1 : ℂ) ^ ρ₁.parity) * if i = j then 1 else 0
    cases hi : finSumFinEquiv.symm i with
    | inl i₁ =>
      cases hj : finSumFinEquiv.symm j with
      | inl j₁ =>
        dsimp only
        have h1 := congr_fun (congr_fun ρ₁.map_neg_one i₁) j₁
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h1; rw [h1]
        by_cases h : i = j
        · subst h; rw [hi] at hj; cases hj; simp
        · rw [if_neg h, if_neg fun h' => h (finSumFinEquiv.symm.injective (by rw [hi, hj, h']))]
      | inr j₂ => rw [if_neg fun h => by subst h; rw [hi] at hj; cases hj]; simp
    | inr i₂ =>
      cases hj : finSumFinEquiv.symm j with
      | inl j₁ => rw [if_neg fun h => by subst h; rw [hi] at hj; cases hj]; simp
      | inr j₂ =>
        dsimp only
        have h2 := congr_fun (congr_fun ρ₂.map_neg_one i₂) j₂
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h2
        rw [h2, neg_one_pow_eq_of_even_iff hpar]
        by_cases h : i = j
        · subst h; rw [hi] at hj; cases hj; simp
        · rw [if_neg h, if_neg fun h' => h (finSumFinEquiv.symm.injective (by rw [hi, hj, h']))]

lemma directSumSpinorRep_holoRep_apply {d₁ d₂ : ℕ} (ρ₁ : SpinorRep d₁) (ρ₂ : SpinorRep d₂)
    (hpar : Even ρ₁.parity ↔ Even ρ₂.parity) (g : SL2C × SL2C) (i j : Fin (d₁ + d₂)) :
    (directSumSpinorRep ρ₁ ρ₂ hpar).holoRep g i j =
      match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
      | Sum.inl i₁, Sum.inl j₁ => ρ₁.holoRep g i₁ j₁
      | Sum.inr i₂, Sum.inr j₂ => ρ₂.holoRep g i₂ j₂
      | _, _ => 0 := rfl

lemma isHolomorphicSpinorRep_directSum {d₁ d₂ : ℕ} {ρ₁ : SpinorRep d₁} {ρ₂ : SpinorRep d₂}
    (hρ₁ : IsHolomorphicSpinorRep ρ₁) (hρ₂ : IsHolomorphicSpinorRep ρ₂)
    (hpar : Even ρ₁.parity ↔ Even ρ₂.parity) :
    IsHolomorphicSpinorRep (directSumSpinorRep ρ₁ ρ₂ hpar) := by
  rcases hρ₁ with ⟨F₁, hF₁_diff, hF₁_eq⟩; rcases hρ₂ with ⟨F₂, hF₂_diff, hF₂_eq⟩
  refine ⟨fun u v i j => match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
    | Sum.inl i₁, Sum.inl j₁ => F₁ u v i₁ j₁
    | Sum.inr i₂, Sum.inr j₂ => F₂ u v i₂ j₂
    | _, _ => 0, fun i j => ?_, fun A B => ?_⟩
  · cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j <;> simp only [hi, hj]
    · exact hF₁_diff _ _
    · exact differentiable_const _
    · exact differentiable_const _
    · exact hF₂_diff _ _
  · ext i j
    change (match finSumFinEquiv.symm i, finSumFinEquiv.symm j with
        | Sum.inl i₁, Sum.inl j₁ => ρ₁.holoRep (A, B) i₁ j₁
        | Sum.inr i₂, Sum.inr j₂ => ρ₂.holoRep (A, B) i₂ j₂
        | _, _ => 0) = _
    cases hi : finSumFinEquiv.symm i <;> cases hj : finSumFinEquiv.symm j <;> simp only [hi, hj]
    · exact congr_fun (congr_fun (hF₁_eq A B) _) _
    · exact congr_fun (congr_fun (hF₂_eq A B) _) _

lemma slotHoloRep_directSum_inl {d₁ d₂ : ℕ} (ρ₁ : SpinorRep d₁) (ρ₂ : SpinorRep d₂)
    (hpar : Even ρ₁.parity ↔ Even ρ₂.parity) (b : Bool) (g : SL2C × SL2C) (i₁ : Fin d₁) (j : Fin (d₁ + d₂)) :
    slotHoloRep (directSumSpinorRep ρ₁ ρ₂ hpar) b g (finSumFinEquiv (Sum.inl i₁)) j =
      match finSumFinEquiv.symm j with
      | Sum.inl j₁ => slotHoloRep ρ₁ b g i₁ j₁
      | Sum.inr _ => 0 := by
  cases b
  · change (match finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i₁)), finSumFinEquiv.symm j with
      | Sum.inl a, Sum.inl c => ρ₁.holoRep g a c
      | Sum.inr a, Sum.inr c => ρ₂.holoRep g a c
      | _, _ => 0) = _
    rw [Equiv.symm_apply_apply]; cases finSumFinEquiv.symm j <;> rfl
  · change (match finSumFinEquiv.symm j, finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i₁)) with
      | Sum.inl a, Sum.inl c => ρ₁.holoRep (g.2⁻¹, g.1⁻¹) a c
      | Sum.inr a, Sum.inr c => ρ₂.holoRep (g.2⁻¹, g.1⁻¹) a c
      | _, _ => 0) = _
    rw [Equiv.symm_apply_apply]; cases finSumFinEquiv.symm j <;> rfl

lemma slotHoloRep_directSum_inr {d₁ d₂ : ℕ} (ρ₁ : SpinorRep d₁) (ρ₂ : SpinorRep d₂)
    (hpar : Even ρ₁.parity ↔ Even ρ₂.parity) (b : Bool) (g : SL2C × SL2C) (i₂ : Fin d₂) (j : Fin (d₁ + d₂)) :
    slotHoloRep (directSumSpinorRep ρ₁ ρ₂ hpar) b g (finSumFinEquiv (Sum.inr i₂)) j =
      match finSumFinEquiv.symm j with
      | Sum.inl _ => 0
      | Sum.inr j₂ => slotHoloRep ρ₂ b g i₂ j₂ := by
  cases b
  · change (match finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i₂)), finSumFinEquiv.symm j with
      | Sum.inl a, Sum.inl c => ρ₁.holoRep g a c
      | Sum.inr a, Sum.inr c => ρ₂.holoRep g a c
      | _, _ => 0) = _
    rw [Equiv.symm_apply_apply]; cases finSumFinEquiv.symm j <;> rfl
  · change (match finSumFinEquiv.symm j, finSumFinEquiv.symm (finSumFinEquiv (Sum.inr i₂)) with
      | Sum.inl a, Sum.inl c => ρ₁.holoRep (g.2⁻¹, g.1⁻¹) a c
      | Sum.inr a, Sum.inr c => ρ₂.holoRep (g.2⁻¹, g.1⁻¹) a c
      | _, _ => 0) = _
    rw [Equiv.symm_apply_apply]; cases finSumFinEquiv.symm j <;> rfl

lemma cptSpinorMatrix_directSum_inl {d₁ d₂ : ℕ} (ρ₁ : SpinorRep d₁) (ρ₂ : SpinorRep d₂)
    (hpar : Even ρ₁.parity ↔ Even ρ₂.parity) (b : Bool) (i₁ : Fin d₁) (j : Fin (d₁ + d₂)) :
    cptSpinorMatrix (directSumSpinorRep ρ₁ ρ₂ hpar) b (finSumFinEquiv (Sum.inl i₁)) j =
      match finSumFinEquiv.symm j with
      | Sum.inl j₁ => cptSpinorMatrix ρ₁ b i₁ j₁
      | Sum.inr _ => 0 := by
  unfold cptSpinorMatrix
  simp only [Matrix.smul_apply, smul_eq_mul, slotHoloRep_directSum_inl]
  have hphase : cptPhaseScalar (directSumSpinorRep ρ₁ ρ₂ hpar) = cptPhaseScalar ρ₁ := rfl
  rw [hphase]
  cases finSumFinEquiv.symm j <;> simp

lemma cptSpinorMatrix_directSum_inr {d₁ d₂ : ℕ} (ρ₁ : SpinorRep d₁) (ρ₂ : SpinorRep d₂)
    (hpar : Even ρ₁.parity ↔ Even ρ₂.parity) (b : Bool) (i₂ : Fin d₂) (j : Fin (d₁ + d₂)) :
    cptSpinorMatrix (directSumSpinorRep ρ₁ ρ₂ hpar) b (finSumFinEquiv (Sum.inr i₂)) j =
      match finSumFinEquiv.symm j with
      | Sum.inl _ => 0
      | Sum.inr j₂ => cptSpinorMatrix ρ₂ b i₂ j₂ := by
  unfold cptSpinorMatrix
  simp only [Matrix.smul_apply, smul_eq_mul, slotHoloRep_directSum_inr]
  have hphase : cptPhaseScalar (directSumSpinorRep ρ₁ ρ₂ hpar) = cptPhaseScalar ρ₂ := by
    unfold cptPhaseScalar; simp only [directSumSpinorRep, hpar]
  rw [hphase]
  cases finSumFinEquiv.symm j <;> simp

/-- Joint direct-sum field `ψ₁ ⊕ ψ₂` on `bg` in `directSumSpinorRep ρ₁ ρ₂ hpar`. -/
def directSumFieldOnBg {d₁ d₂ : ℕ} {ρ₁ : SpinorRep d₁} {ρ₂ : SpinorRep d₂}
    (ψ₁ : FieldOnBackground4D bg ρ₁) (ψ₂ : FieldOnBackground4D bg ρ₂)
    (hpar : Even ρ₁.parity ↔ Even ρ₂.parity) :
    FieldOnBackground4D bg (directSumSpinorRep ρ₁ ρ₂ hpar) where
  field α := match finSumFinEquiv.symm α with
    | Sum.inl i => ψ₁.field i
    | Sum.inr j => ψ₂.field j
  fieldAdj α := match finSumFinEquiv.symm α with
    | Sum.inl i => ψ₁.fieldAdj i
    | Sum.inr j => ψ₂.fieldAdj j
  field_adj_inner α f u v := by cases finSumFinEquiv.symm α <;> [exact ψ₁.field_adj_inner _ f u v; exact ψ₂.field_adj_inner _ f u v]
  poincare_covariant g α f u := by
    rw [← Equiv.sum_comp finSumFinEquiv, Fintype.sum_sum_type]
    simp only [SpinorRep.toRealRep, MonoidHom.comp_apply, directSumSpinorRep_holoRep_apply,
      Equiv.symm_apply_apply]
    cases hα : finSumFinEquiv.symm α with
    | inl i =>
      simp only [zero_smul, Finset.sum_const_zero, add_zero]
      exact ψ₁.poincare_covariant g i f u
    | inr j =>
      simp only [zero_smul, Finset.sum_const_zero, zero_add]
      exact ψ₂.poincare_covariant g j f u
  field_weak_continuous α u v := by cases finSumFinEquiv.symm α <;> [exact ψ₁.field_weak_continuous _ u v; exact ψ₂.field_weak_continuous _ u v]

private lemma evalPureStarWord_directSumField_inl {d₁ d₂ : ℕ} {ρ₁ : SpinorRep d₁} {ρ₂ : SpinorRep d₂}
    (ψ₁ : FieldOnBackground4D bg ρ₁) (ψ₂ : FieldOnBackground4D bg ρ₂)
    (hpar : Even ρ₁.parity ↔ Even ρ₂.parity) (w : BorchersWord d₁) :
    evalPureStarWord (directSumFieldOnBg ψ₁ ψ₂ hpar).toPureWightmanField4D
      (w.map fun p => (p.1, finSumFinEquiv (Sum.inl p.2.1), p.2.2)) =
      evalPureStarWord ψ₁.toPureWightmanField4D w := by
  induction w with
  | nil => rfl
  | cons p w' ih =>
    rcases p with ⟨b, α, f⟩
    simp only [List.map_cons, evalPureStarWord, ih]
    cases b
    · change (match finSumFinEquiv.symm (finSumFinEquiv (Sum.inl α)) with
        | Sum.inl i => ψ₁.field i | Sum.inr j => ψ₂.field j) f _ = ψ₁.field α f _
      rw [Equiv.symm_apply_apply]
    · change (match finSumFinEquiv.symm (finSumFinEquiv (Sum.inl α)) with
        | Sum.inl i => ψ₁.fieldAdj i | Sum.inr j => ψ₂.fieldAdj j) f _ = ψ₁.fieldAdj α f _
      rw [Equiv.symm_apply_apply]

/-- Promotes `directSumFieldOnBg ψ₁ ψ₂ hpar` to a `StandardWightmanField4D` when `ψ₁` is cyclic. -/
def directSumStandardField {d₁ d₂ : ℕ} {ρ₁ : SpinorRep d₁} {ρ₂ : SpinorRep d₂}
    (ψ₁ : FieldOnBackground4D bg ρ₁)
    (hcyc₁ : Dense (Submodule.span ℂ
      (localPureStarFieldMonomials ψ₁.toPureWightmanField4D Set.univ) : Set H))
    (ψ₂ : FieldOnBackground4D bg ρ₂) (hpar : Even ρ₁.parity ↔ Even ρ₂.parity) :
    StandardWightmanField4D (directSumSpinorRep ρ₁ ρ₂ hpar) H :=
  (directSumFieldOnBg ψ₁ ψ₂ hpar).toStandardWightmanField4D (by
    refine hcyc₁.mono (Submodule.span_mono ?_)
    rintro _ ⟨w, _, rfl⟩
    refine ⟨w.map fun p => (p.1, finSumFinEquiv (Sum.inl p.2.1), p.2.2), fun _ _ => Set.subset_univ _, ?_⟩
    exact congr_arg Subtype.val (evalPureStarWord_directSumField_inl ψ₁ ψ₂ hpar w).symm)

lemma evalPureStarWord_directSum_inl {d₁ d₂ : ℕ} {ρ₁ : SpinorRep d₁} {ρ₂ : SpinorRep d₂}
    (ψ₁ : FieldOnBackground4D bg ρ₁)
    (hcyc₁ : Dense (Submodule.span ℂ
      (localPureStarFieldMonomials ψ₁.toPureWightmanField4D Set.univ) : Set H))
    (ψ₂ : FieldOnBackground4D bg ρ₂) (hpar : Even ρ₁.parity ↔ Even ρ₂.parity)
    (w : BorchersWord d₁) :
    (evalPureStarWord (directSumStandardField ψ₁ hcyc₁ ψ₂ hpar).toPureWightmanField4D
      (w.map fun p => (p.1, finSumFinEquiv (Sum.inl p.2.1), p.2.2)) : H) =
      (evalPureStarWord ψ₁.toPureWightmanField4D w : H) :=
  congr_arg Subtype.val (evalPureStarWord_directSumField_inl ψ₁ ψ₂ hpar w)

end BackgroundOps
end
end SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D
