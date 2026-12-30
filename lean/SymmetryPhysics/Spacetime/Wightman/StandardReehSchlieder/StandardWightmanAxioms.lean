/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder.SchwartzFrechet
import SymmetryPhysics.Spacetime.Wightman.UnconditionalNPointWightmanSNAG

/-!
# Standard Textbook 4D Wightman Axioms & Derived `n`-Point Tempering

Defines `StandardWightmanField4D`, extending `PureWightmanField4D` with two additional standard
Streater–Wightman axioms (locality is taken as an explicit separate hypothesis for separability,
and neither locality nor vacuum uniqueness is needed for Reeh–Schlieder cyclicity):
1. **Weak domain temperedness** (`field_weak_continuous`): `f ↦ ⟪φ, field α f ψ⟫_ℂ` is continuous
   on `TestFn4D` for all `φ, ψ ∈ domain`.
2. **Global vacuum cyclicity of the field `*-algebra`** (`vacuum_cyclic`): the linear span of
   `localPureStarFieldMonomials toPureWightmanField4D Set.univ` (fields and adjoints over all of
   `TestFn4D`) is dense in `H`.

From `field_weak_continuous` alone (with zero `n`-point continuity or polynomial-growth axioms),
using `BarrelledSpace ℂ TestFn4D` (`Seminorm.continuous_iSup` and `WithSeminorms.banach_steinhaus`):
- Derives strong domain continuity of both `field` and `fieldAdj` on every `ψ ∈ domain`
  (`field_domain_continuous`, `fieldAdj_domain_continuous`).
- Proves closed-graph / weak-to-strong continuity of `f ↦ pureFieldOrAdj F b α g (S f)` for any
  continuous linear map `S : TestFn4D →L[ℂ] H` taking values in `F.domain`
  (`continuous_pureFieldOrAdj_comp_clm`).
- Proves separate continuity, joint continuity, and multilinear Schwartz seminorm bounds for all
  `n`-point mixed Borchers words (`evalPureStarWord_joint_bound`, `evalPureStarWord_continuous`).
- Discharges `htemp`: continuity and polynomial growth of `ξ ↦ (shiftedGapWordVec F b α f ξ : H)`
  for all `n, b, α, f` (`shiftedGapWordVec_tempered`).
-/

namespace SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
open Filter Topology Metric Complex
open scoped InnerProductSpace

noncomputable section

/-! ### Section 1: Standard Textbook 4D Wightman Field Structure -/

/-- Standard textbook 4D Wightman quantum field (Streater–Wightman axioms) transforming in
`ρ : SpinorRep d` on a complex Hilbert space `H`. Extends `PureWightmanField4D ρ H` with:
- `field_weak_continuous`: weak Schwartz continuity `f ↦ ⟪φ, field α f ψ⟫_ℂ` for all `φ, ψ ∈ domain`
  (Streater–Wightman Axiom II);
- `vacuum_cyclic`: global vacuum cyclicity of the field `*-algebra` (fields and adjoints) over all
  of `TestFn4D`. -/
structure StandardWightmanField4D {d : ℕ} (ρ : SpinorRep d) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    extends PureWightmanField4D ρ H where
  field_weak_continuous : ∀ (α : Fin d) (φ ψ : domain),
    Continuous fun f : TestFn4D => ⟪(φ : H), (field α f ψ : H)⟫_ℂ
  vacuum_cyclic : Dense (Submodule.span ℂ
    (localPureStarFieldMonomials toPureWightmanField4D Set.univ) : Set H)

/-- All-pair operator-level spacelike commutativity for both fields and adjoints on `F.domain`. -/
def PureStarOpSpacelikeComm {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) : Prop :=
  ∀ (b₁ b₂ : Bool) (α β : Fin d) (f g : TestFn4D), SpacelikeSeparated f g → ∀ ψ : F.domain,
    pureFieldOrAdj F b₁ α f (pureFieldOrAdj F b₂ β g ψ) -
      pureFieldOrAdj F b₂ β g (pureFieldOrAdj F b₁ α f ψ) = 0

/-- All-pair operator-level spacelike anticommutativity for both fields and adjoints on `F.domain`. -/
def PureStarOpSpacelikeAnticomm {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) : Prop :=
  ∀ (b₁ b₂ : Bool) (α β : Fin d) (f g : TestFn4D), SpacelikeSeparated f g → ∀ ψ : F.domain,
    pureFieldOrAdj F b₁ α f (pureFieldOrAdj F b₂ β g ψ) +
      pureFieldOrAdj F b₂ β g (pureFieldOrAdj F b₁ α f ψ) = 0

/-! ### Section 2: Weak-to-Strong Continuity on `TestFn4D` via Barrelledness -/

/-- **Barrelledness Weak-to-Strong Continuity Theorem on `TestFn4D`:**
Any linear map `T : TestFn4D →ₗ[ℂ] H` into a Hilbert space `H` whose matrix elements
`f ↦ ⟪v, T f⟫_ℂ` are continuous for all `v` in a dense subspace `D ⊆ H` is strongly continuous
`TestFn4D → H`. -/
theorem continuous_of_dense_weak_continuous {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (D : Submodule ℂ H) (hD : Dense (D : Set H)) (T : TestFn4D →ₗ[ℂ] H)
    (hweak : ∀ v : D, Continuous fun f : TestFn4D => ⟪(v : H), T f⟫_ℂ) :
    Continuous T := by
  have : BarrelledSpace ℂ TestFn4D := barrelledSpace_testFn4D
  let I : Type _ := { v : D // ‖(v : H)‖ ≤ 1 }
  have hI_ne : Nonempty I := ⟨⟨0, by simp⟩⟩
  let p : I → Seminorm ℂ TestFn4D := fun v =>
    (normSeminorm ℂ ℂ).comp ((innerSL ℂ (v.1 : H)).toLinearMap.comp T)
  have hp_cont : ∀ v : I, Continuous (p v) := fun v =>
    continuous_norm.comp (hweak v.1)
  have hp_le : ∀ (v : I) (f : TestFn4D), p v f ≤ ‖T f‖ := fun v f => by
    change ‖⟪(v.1 : H), T f⟫_ℂ‖ ≤ ‖T f‖
    exact (norm_inner_le_norm (v.1 : H) (T f)).trans
      (mul_le_of_le_one_left (norm_nonneg _) v.2)
  have hp_bdd : BddAbove (Set.range p) :=
    ⟨(normSeminorm ℂ H).comp T, by rintro _ ⟨v, rfl⟩ f; exact hp_le v f⟩
  have hsup_eq : ∀ f : TestFn4D, (⨆ v : I, p v f) = ‖T f‖ := fun f => by
    refine le_antisymm (ciSup_le fun v => hp_le v f) ?_
    by_cases hTf : T f = 0
    · rw [hTf, norm_zero]
      exact le_ciSup_of_le (by
        refine ⟨‖T f‖, ?_⟩
        rintro _ ⟨v, rfl⟩; exact hp_le v f) ⟨0, by simp⟩ (apply_nonneg _ _)
    · have hnorm_pos : 0 < ‖T f‖ := norm_pos_iff.mpr hTf
      let u : H := ((‖T f‖⁻¹ : ℝ) : ℂ) • T f
      have hu_norm : ‖u‖ = 1 := by
        dsimp only [u]
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
          inv_mul_cancel₀ hnorm_pos.ne']
      obtain ⟨seq, hseq_mem, hseq_tend⟩ :
          ∃ seq : ℕ → H, (∀ k, seq k ∈ D) ∧ Tendsto seq atTop (𝓝 u) := by
        have hmem : u ∈ closure (D : Set H) := by rw [hD.closure_eq]; trivial
        exact mem_closure_iff_seq_limit.mp hmem
      let w : ℕ → I := fun k =>
        ⟨(((max ‖seq k‖ 1 : ℝ)⁻¹ : ℝ) : ℂ) • ⟨seq k, hseq_mem k⟩, by
          change ‖(((max ‖seq k‖ 1 : ℝ)⁻¹ : ℝ) : ℂ) • seq k‖ ≤ 1
          have hm_pos : 0 < max ‖seq k‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le),
            inv_mul_eq_div, div_le_one hm_pos]
          exact le_max_left _ _⟩
      have hw_tend : Tendsto (fun k => ((w k).1 : H)) atTop (𝓝 u) := by
        have hmax : Tendsto (fun k => max ‖seq k‖ 1) atTop (𝓝 1) := by
          have hc : Continuous fun v : H => max ‖v‖ (1 : ℝ) := continuous_norm.max continuous_const
          simpa only [Function.comp_def, hu_norm, max_self] using (hc.tendsto u).comp hseq_tend
        have hinv : Tendsto (fun k => (max ‖seq k‖ 1)⁻¹) atTop (𝓝 1) := by
          simpa only [inv_one] using hmax.inv₀ one_ne_zero
        have hscale : Tendsto (fun k => (((max ‖seq k‖ 1 : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
          simpa only [Function.comp_def, Complex.ofReal_one] using (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hinv
        change Tendsto (fun k => (((max ‖seq k‖ 1 : ℝ)⁻¹ : ℝ) : ℂ) • seq k) atTop (𝓝 u)
        simpa only [one_smul] using hscale.smul hseq_tend
      have hp_tend : Tendsto (fun k => p (w k) f) atTop (𝓝 ‖T f‖) := by
        have hinner : ‖⟪u, T f⟫_ℂ‖ = ‖T f‖ := by
          dsimp only [u]
          rw [inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K, norm_mul,
            norm_pow, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hnorm_pos.le),
            RCLike.norm_ofReal, abs_of_nonneg hnorm_pos.le,
            sq, ← mul_assoc, inv_mul_cancel₀ hnorm_pos.ne', one_mul]
        have hc : Continuous fun v : H => ‖⟪v, T f⟫_ℂ‖ :=
          ((continuous_id (X := H)).inner continuous_const).norm
        rw [← hinner]
        exact (hc.tendsto u).comp hw_tend
      have hbdd_f : BddAbove (Set.range fun v : I => p v f) :=
        ⟨‖T f‖, by rintro _ ⟨v, rfl⟩; exact hp_le v f⟩
      exact le_of_tendsto hp_tend (Filter.Eventually.of_forall fun k => le_ciSup hbdd_f (w k))
  have hnorm_cont : Continuous fun f : TestFn4D => ‖T f‖ := by
    have h := Seminorm.continuous_iSup p hp_cont hp_bdd
    have heq : ⇑(⨆ v : I, p v) = fun f => ‖T f‖ := funext fun f => by
      rw [Seminorm.coe_iSup_eq hp_bdd, iSup_apply]
      exact hsup_eq f
    have h' : Continuous ⇑(⨆ v : I, p v) := by
      rwa [Seminorm.coe_iSup_eq hp_bdd]
    rwa [heq] at h'
  refine continuous_of_continuousAt_zero T.toAddMonoidHom ?_
  rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
  have h0 : ContinuousAt (fun f : TestFn4D => ‖T f‖) 0 := hnorm_cont.continuousAt
  rw [ContinuousAt, map_zero, norm_zero] at h0
  exact h0

private lemma pureFieldOrAdj_adj_inner' {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) (b : Bool) (α : Fin d) (f : TestFn4D) (ψ χ : F.domain) :
    ⟪(pureFieldOrAdj F b α f ψ : H), (χ : H)⟫_ℂ =
      ⟪(ψ : H), (pureFieldOrAdj F (!b) α (conjTestFn f) χ : H)⟫_ℂ := by
  cases b
  · exact F.field_adj_inner α f ψ χ
  · rw [← inner_conj_symm, ← inner_conj_symm (x := (ψ : H))]; congr 1
    have h := F.field_adj_inner α (conjTestFn f) χ ψ
    have hcc : conjTestFn (conjTestFn f) = f := by ext x; simp [conjTestFn_apply]
    rw [hcc] at h; exact h.symm

/-- Strong domain Schwartz continuity of `field α · ψ` derived from `field_weak_continuous`. -/
theorem StandardWightmanField4D.field_domain_continuous {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (α : Fin d) (ψ : F.domain) :
    Continuous fun f : TestFn4D => (F.field α f ψ : H) := by
  let T : TestFn4D →ₗ[ℂ] H :=
    { toFun := fun f => (F.field α f ψ : H)
      map_add' := fun f g => by rw [map_add]; rfl
      map_smul' := fun c f => by rw [map_smul]; rfl }
  exact continuous_of_dense_weak_continuous F.domain F.domain_dense T fun φ =>
    F.field_weak_continuous α φ ψ

/-- Strong domain Schwartz continuity of `fieldAdj α · ψ` derived from `field_weak_continuous`,
`field_adj_inner`, and `continuous_conjTestFn`. -/
theorem StandardWightmanField4D.fieldAdj_domain_continuous {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (α : Fin d) (ψ : F.domain) :
    Continuous fun f : TestFn4D => (F.fieldAdj α f ψ : H) := by
  let T : TestFn4D →ₗ[ℂ] H :=
    { toFun := fun f => (F.fieldAdj α f ψ : H)
      map_add' := fun f g => by rw [map_add]; rfl
      map_smul' := fun c f => by rw [map_smul]; rfl }
  refine continuous_of_dense_weak_continuous F.domain F.domain_dense T fun φ => ?_
  have heq : (fun f : TestFn4D => ⟪(φ : H), T f⟫_ℂ) =
      fun f => starRingEnd ℂ ⟪(ψ : H), (F.field α (conjTestFn f) φ : H)⟫_ℂ := by
    funext f
    have hcc : conjTestFn (conjTestFn f) = f := by ext x; simp [conjTestFn_apply]
    have h := F.field_adj_inner α (conjTestFn f) φ ψ
    rw [hcc] at h
    change ⟪(φ : H), (F.fieldAdj α f ψ : H)⟫_ℂ = _
    rw [← h, inner_conj_symm]
  rw [heq]
  exact Complex.continuous_conj.comp ((F.field_weak_continuous α ψ φ).comp continuous_conjTestFn)

/-- Unified strong domain Schwartz continuity of `pureFieldOrAdj` for both `field` and `fieldAdj`. -/
theorem StandardWightmanField4D.pureFieldOrAdj_domain_continuous {d : ℕ} {ρ : SpinorRep d}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (b : Bool) (α : Fin d) (ψ : F.domain) :
    Continuous fun f : TestFn4D => (pureFieldOrAdj F.toPureWightmanField4D b α f ψ : H) := by
  cases b
  · exact F.field_domain_continuous α ψ
  · exact F.fieldAdj_domain_continuous α ψ

/-- **Closed-Graph / Weak-to-Strong Composition Continuity:**
If `S : TestFn4D →L[ℂ] H` takes values in `F.domain`, then for every field or adjoint operator
`A = pureFieldOrAdj F b α g`, the composed linear map `f ↦ (A ⟨S f, hS f⟩ : H)` is strongly
continuous `TestFn4D → H` (and has closed graph in `TestFn4D × H`). -/
theorem continuous_pureFieldOrAdj_comp_clm {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) (b : Bool) (α : Fin d) (g : TestFn4D)
    (S : TestFn4D →L[ℂ] H) (hS : ∀ f : TestFn4D, S f ∈ F.domain) :
    Continuous fun f : TestFn4D => (pureFieldOrAdj F b α g ⟨S f, hS f⟩ : H) := by
  let T : TestFn4D →ₗ[ℂ] H :=
    { toFun := fun f => (pureFieldOrAdj F b α g ⟨S f, hS f⟩ : H)
      map_add' := fun f₁ f₂ => by
        have h : (⟨S (f₁ + f₂), hS (f₁ + f₂)⟩ : F.domain) = ⟨S f₁, hS f₁⟩ + ⟨S f₂, hS f₂⟩ :=
          Subtype.ext (map_add S f₁ f₂)
        rw [h, map_add]; rfl
      map_smul' := fun c f => by
        have h : (⟨S (c • f), hS (c • f)⟩ : F.domain) = c • ⟨S f, hS f⟩ :=
          Subtype.ext (map_smul S c f)
        rw [h, map_smul]; rfl }
  refine continuous_of_dense_weak_continuous F.domain F.domain_dense T fun φ => ?_
  have heq : (fun f : TestFn4D => ⟪(φ : H), T f⟫_ℂ) =
      fun f => ⟪(pureFieldOrAdj F (!b) α (conjTestFn g) φ : H), S f⟫_ℂ := by
    funext f
    change ⟪(φ : H), (pureFieldOrAdj F b α g ⟨S f, hS f⟩ : H)⟫_ℂ = _
    rw [← inner_conj_symm, pureFieldOrAdj_adj_inner', inner_conj_symm]
  rw [heq]
  exact (continuous_const.inner S.continuous)

/-! ### Section 3: Multilinear Joint Continuity and Polynomial Tempering of `n`-Point Words -/

private lemma evalPureStarWord_update_add {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) :
    ∀ {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d) (f : Fin n → TestFn4D)
      (k : Fin n) (g₁ g₂ : TestFn4D),
      evalPureStarWord F (List.ofFn fun j => (b j, α j, Function.update f k (g₁ + g₂) j)) =
        evalPureStarWord F (List.ofFn fun j => (b j, α j, Function.update f k g₁ j)) +
        evalPureStarWord F (List.ofFn fun j => (b j, α j, Function.update f k g₂ j))
  | 0, _, _, _, k, _, _ => Fin.elim0 k
  | n + 1, b, α, f, k, g₁, g₂ => by
    refine Fin.cases ?_ (fun k' => ?_) k
    · simp only [List.ofFn_succ, evalPureStarWord, Function.update_self]
      have htail (h : TestFn4D) :
          (fun j : Fin n => (b j.succ, α j.succ, Function.update f 0 h j.succ)) =
            fun j => (b j.succ, α j.succ, f j.succ) := funext fun j => by simp
      rw [htail (g₁ + g₂), htail g₁, htail g₂]
      cases b 0 <;> simp [pureFieldOrAdj]
    · simp only [List.ofFn_succ, evalPureStarWord,
        Function.update_of_ne (Fin.succ_ne_zero k').symm]
      have htail (h : TestFn4D) :
          (fun j : Fin n => (b j.succ, α j.succ, Function.update f k'.succ h j.succ)) =
            fun j => (b j.succ, α j.succ, Function.update (fun i => f i.succ) k' h j) :=
        funext fun j => by
          by_cases hj : j = k'
          · subst hj; simp
          · simp [Function.update_of_ne hj, Function.update_of_ne ((Fin.succ_injective n).ne hj)]
      rw [htail (g₁ + g₂), htail g₁, htail g₂,
        evalPureStarWord_update_add F (fun j => b j.succ) (fun j => α j.succ) (fun i => f i.succ) k' g₁ g₂,
        map_add]

private lemma evalPureStarWord_update_smul {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) :
    ∀ {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d) (f : Fin n → TestFn4D)
      (k : Fin n) (c : ℂ) (g : TestFn4D),
      evalPureStarWord F (List.ofFn fun j => (b j, α j, Function.update f k (c • g) j)) =
        c • evalPureStarWord F (List.ofFn fun j => (b j, α j, Function.update f k g j))
  | 0, _, _, _, k, _, _ => Fin.elim0 k
  | n + 1, b, α, f, k, c, g => by
    refine Fin.cases ?_ (fun k' => ?_) k
    · simp only [List.ofFn_succ, evalPureStarWord, Function.update_self]
      have htail (h : TestFn4D) :
          (fun j : Fin n => (b j.succ, α j.succ, Function.update f 0 h j.succ)) =
            fun j => (b j.succ, α j.succ, f j.succ) := funext fun j => by simp
      rw [htail (c • g), htail g]
      cases b 0 <;> simp [pureFieldOrAdj]
    · simp only [List.ofFn_succ, evalPureStarWord,
        Function.update_of_ne (Fin.succ_ne_zero k').symm]
      have htail (h : TestFn4D) :
          (fun j : Fin n => (b j.succ, α j.succ, Function.update f k'.succ h j.succ)) =
            fun j => (b j.succ, α j.succ, Function.update (fun i => f i.succ) k' h j) :=
        funext fun j => by
          by_cases hj : j = k'
          · subst hj; simp
          · simp [Function.update_of_ne hj, Function.update_of_ne ((Fin.succ_injective n).ne hj)]
      rw [htail (c • g), htail g,
        evalPureStarWord_update_smul F (fun j => b j.succ) (fun j => α j.succ) (fun i => f i.succ) k' c g,
        map_smul]

/-- The `n`-linear map `g ↦ (evalPureStarWord F (List.ofFn fun k => (b k, α k, g k)) : H)`
associated to a fixed word pattern `(b, α)`. -/
def evalPureStarWordMLM {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d) :
    MultilinearMap ℂ (fun _ : Fin n => TestFn4D) H where
  toFun f := (evalPureStarWord F (List.ofFn fun k => (b k, α k, f k)) : H)
  map_update_add' := fun {hdec} f k g₁ g₂ => by
    cases Subsingleton.elim hdec (instDecidableEqFin n)
    exact congr_arg Subtype.val (evalPureStarWord_update_add F b α f k g₁ g₂)
  map_update_smul' := fun {hdec} f k c g => by
    cases Subsingleton.elim hdec (instDecidableEqFin n)
    exact congr_arg Subtype.val (evalPureStarWord_update_smul F b α f k c g)

lemma evalPureStarWordMLM_apply {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d)
    (f : Fin n → TestFn4D) :
    evalPureStarWordMLM F b α f = (evalPureStarWord F (List.ofFn fun k => (b k, α k, f k)) : H) := rfl

/-- **Separate Continuity of `n`-Point Mixed Borchers Words:**
For every `StandardWightmanField4D`, `evalPureStarWordMLM` is continuous in each Schwartz test
function argument separately. -/
theorem evalPureStarWord_separately_continuous {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) :
    ∀ {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d) (k : Fin n) (f : Fin n → TestFn4D),
      Continuous fun g : TestFn4D =>
        evalPureStarWordMLM F.toPureWightmanField4D b α (Function.update f k g)
  | 0, _, _, k, _ => Fin.elim0 k
  | n + 1, b, α, k, f => by
    refine Fin.cases ?_ (fun k' => ?_) k
    · have hfun : (fun g : TestFn4D =>
          evalPureStarWordMLM F.toPureWightmanField4D b α (Function.update f 0 g)) =
          fun g => (pureFieldOrAdj F.toPureWightmanField4D (b 0) (α 0) g
            (evalPureStarWord F.toPureWightmanField4D
              (List.ofFn fun j : Fin n => (b j.succ, α j.succ, f j.succ))) : H) := by
        funext g
        simp only [evalPureStarWordMLM_apply, List.ofFn_succ, evalPureStarWord,
          Function.update_self]
        congr 3
      rw [hfun]
      exact F.pureFieldOrAdj_domain_continuous (b 0) (α 0) _
    · have hS_cont : Continuous fun g : TestFn4D =>
          evalPureStarWordMLM F.toPureWightmanField4D (fun j => b j.succ) (fun j => α j.succ)
            (Function.update (fun i => f i.succ) k' g) :=
        evalPureStarWord_separately_continuous F (fun j => b j.succ) (fun j => α j.succ) k'
          (fun i => f i.succ)
      let S : TestFn4D →L[ℂ] H :=
        { toFun := fun g =>
            evalPureStarWordMLM F.toPureWightmanField4D (fun j => b j.succ) (fun j => α j.succ)
              (Function.update (fun i => f i.succ) k' g)
          map_add' := fun g₁ g₂ =>
            (evalPureStarWordMLM F.toPureWightmanField4D (fun j => b j.succ) (fun j => α j.succ)).map_update_add
              (fun i => f i.succ) k' g₁ g₂
          map_smul' := fun c g =>
            (evalPureStarWordMLM F.toPureWightmanField4D (fun j => b j.succ) (fun j => α j.succ)).map_update_smul
              (fun i => f i.succ) k' c g
          cont := hS_cont }
      have hS_mem : ∀ g : TestFn4D, S g ∈ F.domain := fun g =>
        (evalPureStarWord F.toPureWightmanField4D _).2
      have hfun : (fun g : TestFn4D =>
          evalPureStarWordMLM F.toPureWightmanField4D b α (Function.update f k'.succ g)) =
          fun g => (pureFieldOrAdj F.toPureWightmanField4D (b 0) (α 0) (f 0) ⟨S g, hS_mem g⟩ : H) := by
        funext g
        simp only [evalPureStarWordMLM_apply, List.ofFn_succ, evalPureStarWord,
          Function.update_of_ne (Fin.succ_ne_zero k').symm]
        congr 2
        apply Subtype.ext
        change (evalPureStarWord F.toPureWightmanField4D _ : H) =
          (evalPureStarWord F.toPureWightmanField4D _ : H)
        congr 2
        congr 1; funext j
        by_cases hj : j = k'
        · subst hj; simp
        · simp [Function.update_of_ne hj, Function.update_of_ne ((Fin.succ_injective n).ne hj)]
      rw [hfun]
      exact continuous_pureFieldOrAdj_comp_clm F.toPureWightmanField4D (b 0) (α 0) (f 0) S hS_mem

/-- **Joint Continuity and Multilinear Schwartz Seminorm Bound for `n`-Point Words:**
Derived unconditionally from `StandardWightmanField4D` via `BarrelledSpace ℂ TestFn4D` and
Banach–Steinhaus (no nuclear theorem required). -/
theorem evalPureStarWord_joint_bound {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d) :
    (∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ f : Fin n → TestFn4D,
        ‖(evalPureStarWord F.toPureWightmanField4D (List.ofFn fun k => (b k, α k, f k)) : H)‖ ≤
          C * ∏ k : Fin n, (s.sup (schwartzSeminormFamily ℂ Momentum ℂ)) (f k)) ∧
    Continuous fun f : Fin n → TestFn4D =>
      (evalPureStarWord F.toPureWightmanField4D (List.ofFn fun k => (b k, α k, f k)) : H) :=
  joint_seminorm_bound_of_separately_continuous
    (evalPureStarWordMLM F.toPureWightmanField4D b α)
    (evalPureStarWord_separately_continuous F b α)

private lemma shiftGapConfig_prefixSumConfig {n : ℕ} (ξ : Fin n → Momentum) :
    shiftGapConfig (prefixSumConfig ξ) = ξ := by
  funext k
  unfold shiftGapConfig
  by_cases hk : k.1 = 0
  · rw [dif_pos hk]; unfold prefixSumConfig
    simp_rw [show ∀ j : Fin n, (if j.1 ≤ k.1 then ξ j else 0) = if j = k then ξ j else 0 from
      fun j => by
        by_cases hj : j = k
        · subst hj; simp
        · simp [hj, show ¬ j.1 ≤ k.1 by intro h; exact hj (Fin.ext (by omega))]]
    simp
  · rw [dif_neg hk]; unfold prefixSumConfig; rw [← Finset.sum_sub_distrib]
    simp_rw [show ∀ j : Fin n,
        (if j.1 ≤ k.1 then ξ j else 0) - (if j.1 ≤ k.1 - 1 then ξ j else 0) =
          if j = k then ξ j else 0 from fun j => by
      by_cases hj : j = k
      · subst hj; simp [show ¬ j.1 ≤ j.1 - 1 by omega]
      · by_cases hle : j.1 ≤ k.1
        · simp [hj, hle, show j.1 ≤ k.1 - 1 by
            have hne : j.1 ≠ k.1 := fun h => hj (Fin.ext h); omega]
        · simp [hj, hle, show ¬ j.1 ≤ k.1 - 1 by omega]]
    simp

/-- **Unconditional `n`-Point Tempering (`htemp`) from Standard Wightman Axioms:**
For every `StandardWightmanField4D`, every `n : ℕ`, `b : Fin n → Bool`, `α : Fin n → Fin d`, and
`f : Fin n → TestFn4D`, the gap-shifted field word `ξ ↦ (shiftedGapWordVec F b α f ξ : H)` is
continuous and polynomially bounded in `ξ`. -/
theorem shiftedGapWordVec_tempered {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d)
    (f : Fin n → TestFn4D) :
    Continuous (fun ξ : Fin n → Momentum => (shiftedGapWordVec F.toPureWightmanField4D b α f ξ : H)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∃ deg : ℕ, ∀ ξ : Fin n → Momentum,
      ‖(shiftedGapWordVec F.toPureWightmanField4D b α f ξ : H)‖ ≤ C * (1 + ‖ξ‖) ^ deg := by
  have hrep : ∀ ξ : Fin n → Momentum,
      (shiftedGapWordVec F.toPureWightmanField4D b α f ξ : H) =
        (evalPureStarWord F.toPureWightmanField4D
          (List.ofFn fun k => (b k, α k, poincareTestAct (poincareTrans (prefixSumConfig ξ k)) (f k))) : H) := by
    intro ξ
    rw [evalPureStarWord_trans_eq_shiftedGapWordVec, shiftGapConfig_prefixSumConfig]
  obtain ⟨⟨s, C₀, hC₀, hbd⟩, hjoint_cont⟩ := evalPureStarWord_joint_bound F b α
  have hpref_cont (k : Fin n) : Continuous fun ξ : Fin n → Momentum => prefixSumConfig ξ k := by
    unfold prefixSumConfig
    refine continuous_finsetSum _ fun j _ => ?_
    split_ifs
    · exact continuous_apply j
    · exact continuous_const
  constructor
  · simp_rw [hrep]
    exact hjoint_cont.comp (continuous_pi fun k =>
      (continuous_poincareTrans_testFn (f k)).comp (hpref_cont k))
  · let K : ℕ := s.sup Prod.fst
    let M : Fin n → ℝ := fun k =>
      ∑ km ∈ s, (2 : ℝ) ^ km.1 * (SchwartzMap.seminorm ℂ km.1 km.2 (f k) +
        ((n : ℝ) + 1) ^ km.1 * SchwartzMap.seminorm ℂ 0 km.2 (f k))
    have hM_nn (k : Fin n) : 0 ≤ M k :=
      Finset.sum_nonneg fun km _ => by positivity
    have hpref_norm (ξ : Fin n → Momentum) (k : Fin n) :
        ‖prefixSumConfig ξ k‖ ≤ ((n : ℝ) + 1) * ‖ξ‖ := by
      unfold prefixSumConfig
      calc ‖∑ j : Fin n, if j.1 ≤ k.1 then ξ j else 0‖
          ≤ ∑ j : Fin n, ‖if j.1 ≤ k.1 then ξ j else 0‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin n, ‖ξ‖ := Finset.sum_le_sum fun j _ => by
            split_ifs
            · exact norm_le_pi_norm ξ j
            · rw [norm_zero]; exact norm_nonneg ξ
        _ = (n : ℝ) * ‖ξ‖ := by simp
        _ ≤ ((n : ℝ) + 1) * ‖ξ‖ := by nlinarith [norm_nonneg ξ]
    have hsup_le (ξ : Fin n → Momentum) (k : Fin n) :
        (s.sup (schwartzSeminormFamily ℂ Momentum ℂ))
          (poincareTestAct (poincareTrans (prefixSumConfig ξ k)) (f k)) ≤
        M k * (1 + ‖ξ‖) ^ K := by
      have hsum_dom : ∀ (t : Finset (ℕ × ℕ)) (h : TestFn4D),
          (t.sup (schwartzSeminormFamily ℂ Momentum ℂ)) h ≤
            ∑ km ∈ t, SchwartzMap.seminorm ℂ km.1 km.2 h := by
        intro t h
        induction t using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.sup_insert, Finset.sum_insert ha, Seminorm.sup_apply]
          exact max_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => apply_nonneg _ _))
            (ih.trans (le_add_of_nonneg_left (apply_nonneg _ _)))
      refine (hsum_dom s _).trans ?_
      dsimp only [M]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun km hkm => ?_
      have hkm_le : km.1 ≤ K := Finset.le_sup (f := Prod.fst) hkm
      have h1_le : (1 : ℝ) ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
      have hpow1 : (1 : ℝ) ≤ (1 + ‖ξ‖) ^ K := one_le_pow₀ h1_le
      have hpow2 : ‖prefixSumConfig ξ k‖ ^ km.1 ≤ ((n : ℝ) + 1) ^ km.1 * (1 + ‖ξ‖) ^ K := by
        have h1 : ‖prefixSumConfig ξ k‖ ^ km.1 ≤ (((n : ℝ) + 1) * ‖ξ‖) ^ km.1 :=
          pow_le_pow_left₀ (norm_nonneg _) (hpref_norm ξ k) km.1
        have h2 : ‖ξ‖ ^ km.1 ≤ (1 + ‖ξ‖) ^ K :=
          (pow_le_pow_left₀ (norm_nonneg ξ) (by linarith : ‖ξ‖ ≤ 1 + ‖ξ‖) km.1).trans
            (pow_le_pow_right₀ h1_le hkm_le)
        rw [mul_pow] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      calc SchwartzMap.seminorm ℂ km.1 km.2 (poincareTestAct (poincareTrans (prefixSumConfig ξ k)) (f k))
          ≤ (2 : ℝ) ^ km.1 * (SchwartzMap.seminorm ℂ km.1 km.2 (f k) +
              ‖prefixSumConfig ξ k‖ ^ km.1 * SchwartzMap.seminorm ℂ 0 km.2 (f k)) :=
            seminorm_poincareTrans_le km.1 km.2 _ (f k)
        _ ≤ (2 : ℝ) ^ km.1 * (SchwartzMap.seminorm ℂ km.1 km.2 (f k) * (1 + ‖ξ‖) ^ K +
              (((n : ℝ) + 1) ^ km.1 * (1 + ‖ξ‖) ^ K) * SchwartzMap.seminorm ℂ 0 km.2 (f k)) :=
            mul_le_mul_of_nonneg_left (add_le_add
              (le_mul_of_one_le_right (apply_nonneg _ _) hpow1)
              (mul_le_mul_of_nonneg_right hpow2 (apply_nonneg _ _))) (by positivity)
        _ = (2 : ℝ) ^ km.1 * (SchwartzMap.seminorm ℂ km.1 km.2 (f k) +
              ((n : ℝ) + 1) ^ km.1 * SchwartzMap.seminorm ℂ 0 km.2 (f k)) * (1 + ‖ξ‖) ^ K := by ring
    refine ⟨C₀ * ∏ k : Fin n, M k, mul_nonneg hC₀ (Finset.prod_nonneg fun k _ => hM_nn k), n * K, fun ξ => ?_⟩
    rw [hrep ξ]
    refine (hbd _).trans ?_
    have hprod : ∏ k : Fin n, (s.sup (schwartzSeminormFamily ℂ Momentum ℂ))
          (poincareTestAct (poincareTrans (prefixSumConfig ξ k)) (f k)) ≤
        (∏ k : Fin n, M k) * (1 + ‖ξ‖) ^ (n * K) := by
      calc ∏ k : Fin n, (s.sup (schwartzSeminormFamily ℂ Momentum ℂ))
              (poincareTestAct (poincareTrans (prefixSumConfig ξ k)) (f k))
          ≤ ∏ k : Fin n, (M k * (1 + ‖ξ‖) ^ K) :=
            Finset.prod_le_prod (fun k _ => apply_nonneg _ _) (fun k _ => hsup_le ξ k)
        _ = (∏ k : Fin n, M k) * ∏ _k : Fin n, (1 + ‖ξ‖) ^ K := Finset.prod_mul_distrib
        _ = (∏ k : Fin n, M k) * (1 + ‖ξ‖) ^ (n * K) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm K n]
    calc C₀ * ∏ k : Fin n, (s.sup (schwartzSeminormFamily ℂ Momentum ℂ))
            (poincareTestAct (poincareTrans (prefixSumConfig ξ k)) (f k))
        ≤ C₀ * ((∏ k : Fin n, M k) * (1 + ‖ξ‖) ^ (n * K)) := mul_le_mul_of_nonneg_left hprod hC₀
      _ = (C₀ * ∏ k : Fin n, M k) * (1 + ‖ξ‖) ^ (n * K) := by ring

end
end SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
