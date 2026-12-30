/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterBBFBound
import SymmetryPhysics.LatticeGauge.AbelianAndCluster.PolymerClusterExpansion
import Mathlib.Data.Prod.Lex

/-!
# Bulk Polymer Equivalence via Canonical-Root BBF Expansion

Connects the rooted BBF cluster expansion directly to the Kotecký–Preiss polymer engine
`PolymerCluster.polymerZ`:

1. **Congruence helpers (`bbfAct_congr`, `blockZ_congr`):**
   localize `bbfAct` and `blockZ` to the blocks actually present.
2. **Bulk polymer identity (`normBulkZ_eq_polymerZ`):**
   using canonical `Prod.Lex`-minimal roots on `ℤ × ℤ`, the normalized bulk partition function
   `bulkZ S / ∏ Δ ∈ S, sqZ0 Δ` coincides identically with `PolymerCluster.polymerZ` on
   `polyBox S = {γ ⊆ S | 2 ≤ γ.card}` with incompatibility `γ₁ = γ₂ ∨ ¬ Disjoint γ₁ γ₂`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology
open SymmetryPhysics.LatticeGauge.PolymerCluster

noncomputable section

/-! ### 1. Congruence Helpers and Bulk Weights -/

theorem bbfAct_congr {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m) (Λ₀ : Finset (ℤ × ℤ))
    {w₁ w₂ : Finset (ℤ × ℤ) → (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ} :
    ∀ (n : ℕ) (Γ' : Finset (Finset (ℤ × ℤ))), Γ'.card = n →
      (∀ B ∈ Γ', w₁ B = w₂ B) →
      ∀ {k : ℕ} (blocks : Fin (k + 1) → Finset (ℤ × ℤ)) (t : Fin k → ℝ)
        (Φ : (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ),
        bbfAct hM hm Λ₀ w₁ blocks t Φ Γ' = bbfAct hM hm Λ₀ w₂ blocks t Φ Γ'
  | 0, Γ', hcard, _, _, blocks, t, Φ => by
    have hΓ : Γ' = ∅ := Finset.card_eq_zero.mp hcard
    subst hΓ; rw [bbfAct_empty, bbfAct_empty]
  | n + 1, Γ', hcard, hw, k, blocks, t, Φ => by
    have hΓ : Γ' ≠ ∅ := by intro h; rw [h, Finset.card_empty] at hcard; omega
    rw [bbfAct_nonempty hM hm Λ₀ w₁ blocks t Φ hΓ, bbfAct_nonempty hM hm Λ₀ w₂ blocks t Φ hΓ]
    refine Finset.sum_congr rfl fun B' hB' => Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine intervalIntegral.integral_congr fun u _ => ?_
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    split_ifs with hxy
    · congr 1
      rw [hw B' hB']
      exact bbfAct_congr hM hm Λ₀ n (Γ'.erase B') (by rw [Finset.card_erase_of_mem hB', hcard]; simp)
        (fun B hB => hw B (Finset.mem_of_mem_erase hB))
        (snocBlock blocks B') (snocReal t u) _
    · rfl

theorem blockZ_congr {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m) (Λ₀ : Finset (ℤ × ℤ))
    {w₁ w₂ : Finset (ℤ × ℤ) → (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ}
    {R : Finset (Finset (ℤ × ℤ))} (hw : ∀ B ∈ R, w₁ B = w₂ B) :
    blockZ hM hm Λ₀ w₁ R = blockZ hM hm Λ₀ w₂ R := by
  unfold blockZ
  refine integral_congr_ae (Filter.Eventually.of_forall fun φ => ?_)
  exact Finset.prod_congr rfl fun B hB => congrFun (hw B hB) φ

/-- Single-square Boltzmann weight `exp(-lam * sqActionHD Δ φ)`. -/
def bulkW (M : ℕ) (m : ℝ) (Λ₀ : Finset (ℤ × ℤ)) (lam : ℝ) (Δ : ℤ × ℤ)
    (φ : ↥(unionUnitSquares M Λ₀) → ℝ) : ℝ :=
  Real.exp (-lam * sqActionHD M m Λ₀ Δ φ)

/-- Product of single-square Boltzmann weights over a block `B`. -/
def blockBulkW (M : ℕ) (m : ℝ) (Λ₀ : Finset (ℤ × ℤ)) (lam : ℝ) (B : Finset (ℤ × ℤ))
    (φ : ↥(unionUnitSquares M Λ₀) → ℝ) : ℝ :=
  ∏ Δ ∈ B, bulkW M m Λ₀ lam Δ φ

theorem blockBulkW_singleton (M : ℕ) (m : ℝ) (Λ₀ : Finset (ℤ × ℤ)) (lam : ℝ) (Δ : ℤ × ℤ) :
    blockBulkW M m Λ₀ lam {Δ} = bulkW M m Λ₀ lam Δ := by
  funext φ; simp [blockBulkW]

theorem isSmoothPoly_blockBulkW (M : ℕ) (m : ℝ) (Λ₀ : Finset (ℤ × ℤ))
    {lam : ℝ} (hlam : 0 ≤ lam) (B : Finset (ℤ × ℤ)) :
    IsSmoothPoly (blockBulkW M m Λ₀ lam B) :=
  IsSmoothPoly.finsetProd B fun Δ _ => isSmoothPoly_exp_neg_sqActionHD M m Λ₀ hlam Δ

theorem dependsOnlyOn_blockBulkW (M : ℕ) (m : ℝ) (Λ₀ : Finset (ℤ × ℤ)) (lam : ℝ)
    (B : Finset (ℤ × ℤ)) :
    DependsOnlyOn M Λ₀ B (blockBulkW M m Λ₀ lam B) := fun φ ψ h => by
  unfold blockBulkW bulkW sqActionHD
  refine Finset.prod_congr rfl fun Δ hΔ => ?_
  congr 2; congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : sqOf M x.1 = Δ
  · simp only [hx, ↓reduceIte]; rw [h x (hx.symm ▸ hΔ)]
  · simp only [hx, ↓reduceIte]

/-- Lift a finite set of unit squares `S` to the disjoint block family of singletons `{{Δ} | Δ ∈ S}`. -/
def toSingletons (S : Finset (ℤ × ℤ)) : Finset (Finset (ℤ × ℤ)) :=
  S.image fun Δ => ({Δ} : Finset (ℤ × ℤ))

theorem toSingletons_injective : Function.Injective (fun Δ : ℤ × ℤ => ({Δ} : Finset (ℤ × ℤ))) :=
  fun _ _ h => Finset.singleton_injective h

theorem mem_toSingletons {S : Finset (ℤ × ℤ)} {B : Finset (ℤ × ℤ)} :
    B ∈ toSingletons S ↔ ∃ Δ ∈ S, B = {Δ} := by
  simp [toSingletons, eq_comm]

theorem disjointBlockFamily_toSingletons (S : Finset (ℤ × ℤ)) :
    DisjointBlockFamily (toSingletons S) := by
  intro A hA B hB hAB
  obtain ⟨a, _, rfl⟩ := mem_toSingletons.mp hA
  obtain ⟨b, _, rfl⟩ := mem_toSingletons.mp hB
  rw [Finset.disjoint_singleton]
  intro hab; exact hAB (congrArg _ hab)

theorem biUnion_toSingletons (S : Finset (ℤ × ℤ)) :
    (toSingletons S).biUnion id = S := by
  ext ⟨a, b⟩; simp [toSingletons]

/-- Single-square decoupled partition function `Z₀(Δ)`. -/
def sqZ0 {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m) (Λ₀ : Finset (ℤ × ℤ)) (lam : ℝ)
    (Δ : ℤ × ℤ) : ℝ :=
  blockZ hM hm Λ₀ (blockBulkW M m Λ₀ lam) {{Δ}}

/-- Bulk partition function on a subset of unit squares `S ⊆ Λ₀`. -/
def bulkZ {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m) (Λ₀ : Finset (ℤ × ℤ)) (lam : ℝ)
    (S : Finset (ℤ × ℤ)) : ℝ :=
  blockZ hM hm Λ₀ (blockBulkW M m Λ₀ lam) (toSingletons S)

theorem sqZ0_ge_exp {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm1 : 1 ≤ m) (hmδ : m * (M : ℝ)⁻¹ ≤ 1)
    (Λ₀ : Finset (ℤ × ℤ)) {lam : ℝ} (hlam : 0 ≤ lam) {Δ : ℤ × ℤ} (hΔ : Δ ∈ Λ₀) :
    Real.exp (-3 * lam * wickShiftL2Const / Real.sqrt m) ≤
      sqZ0 hM (lt_of_lt_of_le zero_lt_one hm1) Λ₀ lam Δ := by
  have hm : 0 < m := lt_of_lt_of_le zero_lt_one hm1
  unfold sqZ0 blockZ
  let S1 : Finset (Finset (ℤ × ℤ)) := {{Δ}}
  have hsub := subCov_psd_and_le_blockNeu hM hm Λ₀ (S1.biUnion id)
  have hsp := isSmoothPoly_exp_neg_sqActionHD M m Λ₀ hlam Δ
  have hint := HasPolyBound.integrable (hsp.contDiff 0).continuous hsp.hasPolyBound
    (subCov M m Λ₀ (S1.biUnion id)) hsub.1
  have hge := singleSquare_Z0_ge_exp hM hm1 hmδ Λ₀ hΔ hlam hsub.1 hint
    (subCov_diag M m Λ₀ (S1.biUnion id))
  have heq : (fun φ => ∏ B ∈ S1, blockBulkW M m Λ₀ lam B φ) =
      (fun φ => Real.exp (-lam * sqActionHD M m Λ₀ Δ φ)) := by
    funext φ; simp [S1, blockBulkW, bulkW]
  change Real.exp (-3 * lam * wickShiftL2Const / Real.sqrt m) ≤
    ∫ φ, (∏ B ∈ S1, blockBulkW M m Λ₀ lam B φ) ∂gaussianMeasureOfCov (subCov M m Λ₀ (S1.biUnion id)) _
  rwa [heq]

theorem sqZ0_pos {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm1 : 1 ≤ m) (hmδ : m * (M : ℝ)⁻¹ ≤ 1)
    (Λ₀ : Finset (ℤ × ℤ)) {lam : ℝ} (hlam : 0 ≤ lam) {Δ : ℤ × ℤ} (hΔ : Δ ∈ Λ₀) :
    0 < sqZ0 hM (lt_of_lt_of_le zero_lt_one hm1) Λ₀ lam Δ :=
  lt_of_lt_of_le (Real.exp_pos _) (sqZ0_ge_exp hM hm1 hmδ Λ₀ hlam hΔ)

/-- Normalized bulk partition function `bulkZ S / ∏ Δ ∈ S, sqZ0 Δ`. -/
def normBulkZ {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m) (Λ₀ : Finset (ℤ × ℤ)) (lam : ℝ)
    (S : Finset (ℤ × ℤ)) : ℝ :=
  bulkZ hM hm Λ₀ lam S / ∏ Δ ∈ S, sqZ0 hM hm Λ₀ lam Δ

/-! ### 2. Canonical-Root Bulk Polymer Activity and `PolymerCluster.polymerZ` Equivalence -/

/-- Polymer incompatibility on `Finset (ℤ × ℤ)`: equal or overlapping (`γ₁ = γ₂ ∨ ¬ Disjoint γ₁ γ₂`).
Reflexive and symmetric on all finite sets, and identical to `¬ Disjoint γ₁ γ₂` on nonempty polymers. -/
def polyIncompat (γ₁ γ₂ : Finset (ℤ × ℤ)) : Prop :=
  γ₁ = γ₂ ∨ ¬ Disjoint γ₁ γ₂

instance instDecidablePolyIncompat : DecidableRel polyIncompat := fun _ _ => by
  unfold polyIncompat; infer_instance

theorem polyIncompat_refl (γ : Finset (ℤ × ℤ)) : polyIncompat γ γ := Or.inl rfl

theorem polyIncompat_symm {γ₁ γ₂ : Finset (ℤ × ℤ)} (h : polyIncompat γ₁ γ₂) :
    polyIncompat γ₂ γ₁ :=
  h.elim (fun heq => Or.inl heq.symm) (fun hd => Or.inr fun h' => hd h'.symm)

theorem polyIncompat_iff_not_disjoint {γ₁ γ₂ : Finset (ℤ × ℤ)} (h₁ : γ₁.Nonempty) :
    polyIncompat γ₁ γ₂ ↔ ¬ Disjoint γ₁ γ₂ :=
  ⟨fun h => h.elim (fun heq => by subst heq; exact Finset.not_disjoint_iff.mpr ⟨h₁.choose, h₁.choose_spec, h₁.choose_spec⟩) id,
    Or.inr⟩

/-- Finite polymer box of all subsets of `S` of cardinality at least `2`. -/
def polyBox (S : Finset (ℤ × ℤ)) : Finset (Finset (ℤ × ℤ)) :=
  S.powerset.filter fun γ => 2 ≤ γ.card

/-- Lexicographically minimal unit square in a nonempty finite set `γ ⊆ ℤ × ℤ`. -/
def lexMin (γ : Finset (ℤ × ℤ)) (hγ : γ.Nonempty) : ℤ × ℤ :=
  ofLex ((γ.image toLex).min' (hγ.image toLex))

theorem lexMin_mem (γ : Finset (ℤ × ℤ)) (hγ : γ.Nonempty) : lexMin γ hγ ∈ γ := by
  have hm := Finset.min'_mem (γ.image toLex) (hγ.image toLex)
  obtain ⟨Δ, hΔ, heq⟩ := Finset.mem_image.mp hm
  unfold lexMin; rw [← heq]; exact hΔ

theorem lexMin_le {γ : Finset (ℤ × ℤ)} (hγ : γ.Nonempty) {Δ : ℤ × ℤ} (hΔ : Δ ∈ γ) :
    toLex (lexMin γ hγ) ≤ toLex Δ := by
  unfold lexMin
  rw [toLex_ofLex]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hΔ)

theorem lexMin_eq_of_subset {γ S : Finset (ℤ × ℤ)} (hγ : γ.Nonempty) (hS : S.Nonempty)
    (hsub : γ ⊆ S) (hmem : lexMin S hS ∈ γ) :
    lexMin γ hγ = lexMin S hS := by
  have h1 := lexMin_le hγ hmem
  have h2 := lexMin_le hS (hsub (lexMin_mem γ hγ))
  exact toLex.injective (le_antisymm h1 h2)

/-- Canonical-root bulk polymer activity on `γ : Finset (ℤ × ℤ)` (supported on `2 ≤ γ.card`). -/
def bulkPolyAct {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m) (Λ₀ : Finset (ℤ × ℤ)) (lam : ℝ)
    (γ : Finset (ℤ × ℤ)) : ℝ :=
  if hγ : 2 ≤ γ.card then
    let Δ₀ := lexMin γ (Finset.card_pos.mp (by omega))
    bbfAct hM hm Λ₀ (blockBulkW M m Λ₀ lam) (fun _ : Fin 1 => {Δ₀}) (fun i : Fin 0 => Fin.elim0 i)
      (blockBulkW M m Λ₀ lam {Δ₀}) (toSingletons (γ.erase Δ₀)) /
      ∏ Δ ∈ γ, sqZ0 hM hm Λ₀ lam Δ
  else 0

/-- Exact equivalence between the normalized bulk partition function `normBulkZ S` and the
Kotecký–Preiss polymer partition function `polymerZ polyIncompat z (polyBox S)`. -/
theorem normBulkZ_eq_polymerZ {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm1 : 1 ≤ m) (hmδ : m * (M : ℝ)⁻¹ ≤ 1)
    (Λ₀ : Finset (ℤ × ℤ)) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∀ (n : ℕ) (S : Finset (ℤ × ℤ)), S.card = n → S ⊆ Λ₀ →
      (normBulkZ hM (lt_of_lt_of_le zero_lt_one hm1) Λ₀ lam S : ℂ) =
        polymerZ polyIncompat
          (fun γ => (bulkPolyAct hM (lt_of_lt_of_le zero_lt_one hm1) Λ₀ lam γ : ℂ)) (polyBox S) := by
  have hm : 0 < m := lt_of_lt_of_le zero_lt_one hm1
  intro n
  refine Nat.strong_induction_on n fun n ih S hcard hS_sub => ?_
  by_cases hS0 : S = ∅
  · subst hS0
    have hpb : polyBox ∅ = ∅ := by ext γ; simp only [polyBox, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_empty, Finset.notMem_empty, iff_false, not_and]; rintro rfl; decide
    rw [hpb, polymerZ_empty]
    unfold normBulkZ bulkZ toSingletons
    simp [blockZ_empty]
  · have hS_ne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS0
    set Δ₀ := lexMin S hS_ne
    have hΔ₀_mem : Δ₀ ∈ S := lexMin_mem S hS_ne
    set S' := S.erase Δ₀
    have hZ0_pos : ∀ Δ ∈ S, 0 < sqZ0 hM hm Λ₀ lam Δ :=
      fun Δ hΔ => sqZ0_pos hM hm1 hmδ Λ₀ hlam (hS_sub hΔ)
    have hprod_ne : ∀ U ⊆ S, (∏ Δ ∈ U, sqZ0 hM hm Λ₀ lam Δ) ≠ 0 :=
      fun U hU => Finset.prod_ne_zero_iff.mpr fun Δ hΔ => (hZ0_pos Δ (hU hΔ)).ne'
    have hS_ins : toSingletons S = insert ({Δ₀} : Finset (ℤ × ℤ)) (toSingletons S') := by
      ext B; simp only [toSingletons, Finset.mem_image, Finset.mem_insert]
      constructor
      · rintro ⟨Δ, hΔ, rfl⟩
        by_cases h : Δ = Δ₀
        · left; rw [h]
        · right; exact ⟨Δ, Finset.mem_erase.mpr ⟨h, hΔ⟩, rfl⟩
      · rintro (rfl | ⟨Δ, hΔ, rfl⟩)
        · exact ⟨Δ₀, hΔ₀_mem, rfl⟩
        · exact ⟨Δ, Finset.mem_of_mem_erase hΔ, rfl⟩
    have hnot_mem : ({Δ₀} : Finset (ℤ × ℤ)) ∉ toSingletons S' := by
      intro h; obtain ⟨Δ, hΔ, heq⟩ := mem_toSingletons.mp h
      exact (Finset.mem_erase.mp hΔ).1 (Finset.singleton_injective heq.symm)
    have hbbf := bbf_blockZ_expansion hM hm Λ₀ (blockBulkW M m Λ₀ lam) hnot_mem
      (hS_ins ▸ disjointBlockFamily_toSingletons S)
      (fun B _ => ⟨isSmoothPoly_blockBulkW M m Λ₀ hlam B, dependsOnlyOn_blockBulkW M m Λ₀ lam B⟩)
    -- Reindex `Γ' ∈ (toSingletons S').powerset` via `γ' ∈ S'.powerset`
    have hreidx : bulkZ hM hm Λ₀ lam S =
        ∑ γ' ∈ S'.powerset,
          bbfAct hM hm Λ₀ (blockBulkW M m Λ₀ lam) (fun _ : Fin 1 => {Δ₀}) (fun i : Fin 0 => Fin.elim0 i)
            (blockBulkW M m Λ₀ lam {Δ₀}) (toSingletons γ') *
          bulkZ hM hm Λ₀ lam (S' \ γ') := by
      unfold bulkZ
      rw [hS_ins, hbbf]
      refine Finset.sum_bij (fun Γ' _ => Γ'.biUnion id) ?_ ?_ ?_ ?_
      · intro Γ' hΓ'
        rw [Finset.mem_powerset] at hΓ' ⊢
        intro Δ hΔ
        obtain ⟨B, hB, hΔB⟩ := Finset.mem_biUnion.mp hΔ
        obtain ⟨Δ', hΔ', rfl⟩ := mem_toSingletons.mp (hΓ' hB)
        simpa [Finset.mem_singleton.mp hΔB] using hΔ'
      · intro Γ₁ hΓ₁ Γ₂ hΓ₂ heq
        rw [Finset.mem_powerset] at hΓ₁ hΓ₂
        have hrec : ∀ Γ, Γ ⊆ toSingletons S' → toSingletons (Γ.biUnion id) = Γ := fun Γ hΓ => by
          ext B; simp only [toSingletons, Finset.mem_image, Finset.mem_biUnion]
          constructor
          · rintro ⟨Δ, ⟨B', hB', hΔB'⟩, rfl⟩
            obtain ⟨Δ', _, rfl⟩ := mem_toSingletons.mp (hΓ hB')
            simpa [Finset.mem_singleton.mp hΔB'] using hB'
          · intro hB
            obtain ⟨Δ', _, rfl⟩ := mem_toSingletons.mp (hΓ hB)
            exact ⟨Δ', ⟨{Δ'}, hB, Finset.mem_singleton_self _⟩, rfl⟩
        rw [← hrec Γ₁ hΓ₁, ← hrec Γ₂ hΓ₂, heq]
      · intro γ' hγ'
        rw [Finset.mem_powerset] at hγ'
        refine ⟨toSingletons γ', Finset.mem_powerset.mpr (Finset.image_subset_image hγ'),
          biUnion_toSingletons γ'⟩
      · intro Γ' hΓ'
        rw [Finset.mem_powerset] at hΓ'
        have hto : toSingletons (Γ'.biUnion id) = Γ' := by
          ext B; simp only [toSingletons, Finset.mem_image, Finset.mem_biUnion]
          constructor
          · rintro ⟨Δ, ⟨B', hB', hΔB'⟩, rfl⟩
            obtain ⟨Δ', _, rfl⟩ := mem_toSingletons.mp (hΓ' hB')
            simpa [Finset.mem_singleton.mp hΔB'] using hB'
          · intro hB
            obtain ⟨Δ', _, rfl⟩ := mem_toSingletons.mp (hΓ' hB)
            exact ⟨Δ', ⟨{Δ'}, hB, Finset.mem_singleton_self _⟩, rfl⟩
        have hsdiff : toSingletons S' \ Γ' = toSingletons (S' \ Γ'.biUnion id) := by
          calc toSingletons S' \ Γ' = toSingletons S' \ toSingletons (Γ'.biUnion id) := by rw [hto]
            _ = toSingletons (S' \ Γ'.biUnion id) := by
              ext B
              simp only [Finset.mem_sdiff, toSingletons, Finset.mem_image]
              constructor
              · rintro ⟨⟨Δ, hΔ, rfl⟩, hnot⟩
                exact ⟨Δ, ⟨hΔ, fun h => hnot ⟨Δ, h, rfl⟩⟩, rfl⟩
              · rintro ⟨Δ, ⟨hΔ, hnot⟩, rfl⟩
                exact ⟨⟨Δ, hΔ, rfl⟩, fun ⟨Δ', hΔ', heq⟩ => hnot (Finset.singleton_injective heq ▸ hΔ')⟩
        rw [hto, hsdiff]
    -- Split `γ' = ∅` vs `γ' ≠ ∅` and divide by `∏ Δ ∈ S, sqZ0 Δ`
    have hnorm_split : normBulkZ hM hm Λ₀ lam S =
        normBulkZ hM hm Λ₀ lam S' +
        ∑ γ ∈ (polyBox S).filter (fun γ => Δ₀ ∈ γ),
          bulkPolyAct hM hm Λ₀ lam γ * normBulkZ hM hm Λ₀ lam (S \ γ) := by
      unfold normBulkZ
      rw [hreidx, Finset.sum_div]
      rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset S')]
      congr 1
      · have hact0 : bbfAct hM hm Λ₀ (blockBulkW M m Λ₀ lam) (fun _ : Fin 1 => {Δ₀})
            (fun i : Fin 0 => Fin.elim0 i) (blockBulkW M m Λ₀ lam {Δ₀}) (toSingletons ∅) =
            sqZ0 hM hm Λ₀ lam Δ₀ := by
          simp only [toSingletons, Finset.image_empty, bbfAct_empty, sqZ0, blockZ]
          have hcov : chainCov M m Λ₀ (fun _ : Fin 1 => {Δ₀}) (fun i : Fin 0 => Fin.elim0 i) =
              subCov M m Λ₀ (({{Δ₀}} : Finset (Finset (ℤ × ℤ))).biUnion id) := by
            ext x y; simp [chainCov, subCov]
          have hfn : (fun φ => blockBulkW M m Λ₀ lam {Δ₀} φ) =
              (fun φ => ∏ B ∈ ({{Δ₀}} : Finset (Finset (ℤ × ℤ))), blockBulkW M m Λ₀ lam B φ) := by
            funext φ; simp
          rw [← hfn]; exact congrArg (fun μ => ∫ φ, blockBulkW M m Λ₀ lam {Δ₀} φ ∂μ)
            (gaussianMeasureOfCov_congr _ _ hcov)
        rw [hact0, Finset.sdiff_empty, ← Finset.mul_prod_erase S _ hΔ₀_mem]
        have hz0 : sqZ0 hM hm Λ₀ lam Δ₀ ≠ 0 := (hZ0_pos Δ₀ hΔ₀_mem).ne'
        have hpS' : (∏ Δ ∈ S', sqZ0 hM hm Λ₀ lam Δ) ≠ 0 := hprod_ne S' (Finset.erase_subset _ _)
        change (sqZ0 hM hm Λ₀ lam Δ₀ * bulkZ hM hm Λ₀ lam S') /
            (sqZ0 hM hm Λ₀ lam Δ₀ * ∏ Δ ∈ S', sqZ0 hM hm Λ₀ lam Δ) =
          bulkZ hM hm Λ₀ lam S' / ∏ Δ ∈ S', sqZ0 hM hm Λ₀ lam Δ
        field_simp [hz0, hpS']
      · refine Finset.sum_bij (fun γ' _ => insert Δ₀ γ') ?_ ?_ ?_ ?_
        · intro γ' hγ'
          have hne : γ' ≠ ∅ := (Finset.mem_erase.mp hγ').1
          have hsub : γ' ⊆ S' := Finset.mem_powerset.mp (Finset.mem_erase.mp hγ').2
          have hnot : Δ₀ ∉ γ' := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩,
            Finset.mem_insert_self _ _⟩
          · exact Finset.insert_subset hΔ₀_mem (hsub.trans (Finset.erase_subset _ _))
          · rw [Finset.card_insert_of_notMem hnot]
            have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne); omega
        · intro a ha b hb heq
          have ha_not : Δ₀ ∉ a := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp (Finset.mem_erase.mp ha).2 h)).1 rfl
          have hb_not : Δ₀ ∉ b := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp (Finset.mem_erase.mp hb).2 h)).1 rfl
          have := congrArg (fun s => s.erase Δ₀) heq
          simpa [Finset.erase_insert ha_not, Finset.erase_insert hb_not] using this
        · intro γ hγ
          have hΔ₀γ : Δ₀ ∈ γ := (Finset.mem_filter.mp hγ).2
          have hγ_sub : γ ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1
          have hγ_card : 2 ≤ γ.card := (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2
          refine ⟨γ.erase Δ₀, Finset.mem_erase.mpr ⟨?_, Finset.mem_powerset.mpr (Finset.erase_subset_erase Δ₀ hγ_sub)⟩,
            Finset.insert_erase hΔ₀γ⟩
          intro hemp
          have : γ.card = 1 := by
            have := Finset.card_erase_of_mem hΔ₀γ; rw [hemp, Finset.card_empty] at this; omega
          omega
        · intro γ' hγ'
          have hne : γ' ≠ ∅ := (Finset.mem_erase.mp hγ').1
          have hsub : γ' ⊆ S' := Finset.mem_powerset.mp (Finset.mem_erase.mp hγ').2
          have hnot : Δ₀ ∉ γ' := fun h => (Finset.mem_erase.mp (hsub h)).1 rfl
          set γ := insert Δ₀ γ'
          have hγ_card : 2 ≤ γ.card := by
            rw [Finset.card_insert_of_notMem hnot]
            have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne); omega
          have hγ_sub : γ ⊆ S := Finset.insert_subset hΔ₀_mem (hsub.trans (Finset.erase_subset _ _))
          have hmin : lexMin γ (Finset.card_pos.mp (by omega)) = Δ₀ :=
            lexMin_eq_of_subset _ hS_ne hγ_sub (Finset.mem_insert_self _ _)
          have hsdiff_eq : S' \ γ' = S \ γ := by
            ext x; simp only [S', γ, Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
          have hprod_split : (∏ Δ ∈ S, sqZ0 hM hm Λ₀ lam Δ) =
              (∏ Δ ∈ γ, sqZ0 hM hm Λ₀ lam Δ) * (∏ Δ ∈ S \ γ, sqZ0 hM hm Λ₀ lam Δ) := by
            rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hγ_sub]
          unfold bulkPolyAct
          rw [dif_pos hγ_card]
          dsimp only
          rw [hmin, Finset.erase_insert hnot, hsdiff_eq, hprod_split]
          have hp1 := hprod_ne γ hγ_sub
          have hp2 := hprod_ne (S \ γ) Finset.sdiff_subset
          field_simp [hp1, hp2]
    -- Apply strong IH to `S'` and `S \ γ`, then compare with `polymerZ` split at `Δ₀`
    have hIH_S' : (normBulkZ hM hm Λ₀ lam S' : ℂ) =
        polymerZ polyIncompat (fun γ => (bulkPolyAct hM hm Λ₀ lam γ : ℂ)) (polyBox S') :=
      ih S'.card (hcard ▸ Finset.card_erase_lt_of_mem hΔ₀_mem) S' rfl
        ((Finset.erase_subset _ _).trans hS_sub)
    have hIH_sdiff : ∀ γ ∈ (polyBox S).filter (fun γ => Δ₀ ∈ γ),
        (normBulkZ hM hm Λ₀ lam (S \ γ) : ℂ) =
          polymerZ polyIncompat (fun γ => (bulkPolyAct hM hm Λ₀ lam γ : ℂ)) (polyBox (S \ γ)) := by
      intro γ hγ
      have hΔ₀γ : Δ₀ ∈ γ := (Finset.mem_filter.mp hγ).2
      have hγ_sub : γ ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1
      have hlt : (S \ γ).card < n := hcard ▸ Finset.card_lt_card
        (Finset.sdiff_ssubset hγ_sub ⟨Δ₀, hΔ₀γ⟩)
      exact ih (S \ γ).card hlt (S \ γ) rfl (Finset.sdiff_subset.trans hS_sub)
    rw [hnorm_split, Complex.ofReal_add, Complex.ofReal_sum, hIH_S']
    have hsum_cast : (∑ γ ∈ (polyBox S).filter (fun γ => Δ₀ ∈ γ),
        ((bulkPolyAct hM hm Λ₀ lam γ * normBulkZ hM hm Λ₀ lam (S \ γ) : ℝ) : ℂ)) =
        ∑ γ ∈ (polyBox S).filter (fun γ => Δ₀ ∈ γ),
          (bulkPolyAct hM hm Λ₀ lam γ : ℂ) *
            polymerZ polyIncompat (fun γ => (bulkPolyAct hM hm Λ₀ lam γ : ℂ)) (polyBox (S \ γ)) :=
      Finset.sum_congr rfl fun γ hγ => by rw [Complex.ofReal_mul, hIH_sdiff γ hγ]
    rw [hsum_cast]
    -- Split `polymerZ ... (polyBox S)` by whether some `γ ∈ Γ` contains `Δ₀`
    symm
    let z : Finset (ℤ × ℤ) → ℂ := fun γ => (bulkPolyAct hM hm Λ₀ lam γ : ℂ)
    change polymerZ polyIncompat z (polyBox S) =
      polymerZ polyIncompat z (polyBox S') +
      ∑ γ₀ ∈ (polyBox S).filter (fun γ => Δ₀ ∈ γ), z γ₀ * polymerZ polyIncompat z (polyBox (S \ γ₀))
    unfold polymerZ
    rw [← Finset.sum_filter_add_sum_filter_not
      ((polyBox S).powerset.filter (IsCompatible polyIncompat)) (fun Γ => ∀ γ ∈ Γ, Δ₀ ∉ γ)]
    congr 1
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext Γ; simp only [Finset.mem_filter, Finset.mem_powerset, polyBox, S']
      constructor
      · rintro ⟨⟨hsub, hcomp⟩, hno⟩
        refine ⟨fun γ hγ => ?_, hcomp⟩
        have h := Finset.mem_filter.mp (hsub hγ)
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun x hx =>
          Finset.mem_erase.mpr ⟨fun heq => hno γ hγ (heq ▸ hx), Finset.mem_powerset.mp h.1 hx⟩, h.2⟩
      · rintro ⟨hsub, hcomp⟩
        refine ⟨⟨fun γ hγ => ?_, hcomp⟩, fun γ hγ hΔ₀ => ?_⟩
        · have h := Finset.mem_filter.mp (hsub hγ)
          exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
            ((Finset.mem_powerset.mp h.1).trans (Finset.erase_subset _ _)), h.2⟩
        · have h := Finset.mem_filter.mp (hsub hγ)
          exact (Finset.mem_erase.mp (Finset.mem_powerset.mp h.1 hΔ₀)).1 rfl
    · -- Second term: compatible `Γ` with a unique `γ₀ ∈ Γ` containing `Δ₀`
      have hsum_sigma : (∑ γ₀ ∈ (polyBox S).filter (fun γ => Δ₀ ∈ γ),
            z γ₀ * ∑ Γ' ∈ (polyBox (S \ γ₀)).powerset.filter (IsCompatible polyIncompat), ∏ γ ∈ Γ', z γ) =
          ∑ p ∈ ((polyBox S).filter (fun γ => Δ₀ ∈ γ)).sigma
            (fun γ₀ => (polyBox (S \ γ₀)).powerset.filter (IsCompatible polyIncompat)),
            z p.1 * ∏ γ ∈ p.2, z γ := by
        rw [Finset.sum_sigma]
        exact Finset.sum_congr rfl fun γ₀ _ => Finset.mul_sum _ _ _
      rw [hsum_sigma]
      symm
      refine Finset.sum_bij (fun p _ => insert p.1 p.2) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
        have hγ₀_box := (Finset.mem_filter.mp hp1).1
        have hΔ₀_γ₀ := (Finset.mem_filter.mp hp1).2
        have hp2_sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hp2).1
        have hp2_comp := (Finset.mem_filter.mp hp2).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩, ?_⟩
        · intro γ hγ
          rcases Finset.mem_insert.mp hγ with rfl | hγ'
          · exact hγ₀_box
          · have h := Finset.mem_filter.mp (hp2_sub hγ')
            exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
              ((Finset.mem_powerset.mp h.1).trans Finset.sdiff_subset), h.2⟩
        · intro γ₁ h₁ γ₂ h₂ hne
          rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
          rcases Finset.mem_insert.mp h₂ with rfl | h₂'
          · exact absurd rfl hne
          · have h2sub : γ₂ ⊆ S \ p.1 := Finset.mem_powerset.mp (Finset.mem_filter.mp (hp2_sub h₂')).1
            intro hinc; rcases hinc with rfl | hnd
            · exact hne rfl
            · exact hnd (Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp (h2sub hx2)).2 hx1)
          · have h1sub : γ₁ ⊆ S \ p.1 := Finset.mem_powerset.mp (Finset.mem_filter.mp (hp2_sub h₁')).1
            intro hinc; rcases hinc with rfl | hnd
            · exact hne rfl
            · exact hnd (Finset.disjoint_left.mpr fun x hx1 hx2 => (Finset.mem_sdiff.mp (h1sub hx1)).2 hx2)
          · exact hp2_comp γ₁ h₁' γ₂ h₂' hne
        · push Not; exact ⟨p.1, Finset.mem_insert_self _ _, hΔ₀_γ₀⟩
      · intro p hp q hq heq
        rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
        rcases Finset.mem_sigma.mp hq with ⟨hq1, hq2⟩
        have hp1_not : p.1 ∉ p.2 := fun hm => by
          have hsub : p.1 ⊆ S \ p.1 := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hp2).1 hm)).1
          exact (Finset.mem_sdiff.mp (hsub (Finset.mem_filter.mp hp1).2)).2 (Finset.mem_filter.mp hp1).2
        have hq1_not : q.1 ∉ q.2 := fun hm => by
          have hsub : q.1 ⊆ S \ q.1 := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hq2).1 hm)).1
          exact (Finset.mem_sdiff.mp (hsub (Finset.mem_filter.mp hq1).2)).2 (Finset.mem_filter.mp hq1).2
        have hpq1 : p.1 = q.1 := by
          have hm : p.1 ∈ insert q.1 q.2 := heq ▸ Finset.mem_insert_self _ _
          rcases Finset.mem_insert.mp hm with h | h
          · exact h
          · have hsub : p.1 ⊆ S \ q.1 := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hq2).1 h)).1
            exact absurd (Finset.mem_filter.mp hq1).2 (Finset.mem_sdiff.mp (hsub (Finset.mem_filter.mp hp1).2)).2
        have hpq2 : p.2 = q.2 := by
          have := congrArg (fun s => s.erase p.1) heq
          rw [Finset.erase_insert hp1_not, hpq1, Finset.erase_insert hq1_not] at this
          exact this
        exact Sigma.ext hpq1 (heq_of_eq hpq2)
      · intro Γ hΓ
        rcases Finset.mem_filter.mp hΓ with ⟨hΓ_c, hnot⟩
        push Not at hnot
        obtain ⟨γ₀, hγ₀Γ, hΔ₀γ₀⟩ := hnot
        have hΓ_sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ_c).1
        have hΓ_comp := (Finset.mem_filter.mp hΓ_c).2
        refine ⟨⟨γ₀, Γ.erase γ₀⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hΓ_sub hγ₀Γ, hΔ₀γ₀⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
            isCompatible_subset (Finset.erase_subset _ _) hΓ_comp⟩⟩,
          Finset.insert_erase hγ₀Γ⟩
        intro γ hγ
        have hγ_box := hΓ_sub (Finset.mem_of_mem_erase hγ)
        have hγ_sub := Finset.mem_powerset.mp (Finset.mem_filter.mp hγ_box).1
        have hdisj : Disjoint γ₀ γ := by
          by_contra hnd
          exact hΓ_comp γ₀ hγ₀Γ γ (Finset.mem_of_mem_erase hγ) (Finset.mem_erase.mp hγ).1.symm (Or.inr hnd)
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun x hx =>
          Finset.mem_sdiff.mpr ⟨hγ_sub hx, Finset.disjoint_right.mp hdisj hx⟩,
          (Finset.mem_filter.mp hγ_box).2⟩
      · intro p hp
        rcases Finset.mem_sigma.mp hp with ⟨hp1, hp2⟩
        have hp1_not : p.1 ∉ p.2 := fun hm => by
          have hsub : p.1 ⊆ S \ p.1 := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hp2).1 hm)).1
          exact (Finset.mem_sdiff.mp (hsub (Finset.mem_filter.mp hp1).2)).2 (Finset.mem_filter.mp hp1).2
        rw [Finset.prod_insert hp1_not]

end

end SymmetryPhysics.QFT2D.Phi42D
