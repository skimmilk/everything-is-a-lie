/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop.TorusGreen4D
import SymmetryPhysics.LatticeGauge.U1ThooftDuality.U1ThooftGreenSobolev
import SymmetryPhysics.LatticeGauge.U1ThooftDuality.U1ThooftSmallBetaPerimeter

/-!
# Exact 16-Orthant Folded Green's Convolution Representation of `op3Inv` on `Λ_N`

Combines the 16-orthant half-integer reflection fold `fold3 N` (`U1ThooftGreenSobolev.lean`)
with the 4D periodic torus scalar Green's function `torusGreen4D` (`TorusGreen4D.lean`) to
represent `(op3Inv (isoL N) (bd2ToW3 (isoL N) f)).1.ofLp c` explicitly as a 16-orthant image
convolution with `torusGreen4D (2 * N)`:

1. `hodgeLap1_dual1Of3_apply`: pointwise identity
   `hodgeLap1 (dual1Of3 ω) (edgeCell μ x) = sd 2 (sdAdj 2 ω) (dir3Compl μ, x) + sdAdj 3 (sd 3 ω) (dir3Compl μ, x)`,
   recovered cleanly by polarizing `cochainDot_dual1Of3_hodgeLap1_eq`.
2. `hodgeLap1_dual1Of3_fold3_op3Inv`: for `v = op3Inv (isoL N) (bd2ToW3 (isoL N) f)`,
   `hodgeLap1 ℝ (isoL (2 * N)) (dual1Of3 (fold3 N v.1.ofLp)) = dual1Of3 (fold3 N (bd ℝ (isoL N) 2 f))`.
3. `torus_green_conv`: any zero-mean solution `hodgeLap1 A = J` on `T⁴(M)` satisfies
   `A (edgeCell μ x) = ∑ y, torusGreen4D M (x - y) * J (edgeCell μ y)`.
4. `abs_op3Inv_bd2_le_sum_torusGreen4D`: explicit pointwise upper bound on `|(op3Inv (bd2ToW3 f)) c|`
   as a 16-reflection sum over `c' ∈ suppBd2 (isoL N) f` with `c'.1.1 = c.1.1`.
-/

open scoped Real BigOperators

namespace SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop

open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1NoMassGap
open SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb
open SymmetryPhysics.LatticeGauge.U1ThooftDuality

noncomputable section

/-! ### 1. Pointwise 3-Form Hodge Laplacian Identity via Polarization -/

section FoldedPDE

private lemma cochainDot_add_left' {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {k : ℕ} (a b c : SCochain ℝ L k) :
    cochainDot ℝ (a + b) c = cochainDot ℝ a c + cochainDot ℝ b c := by
  unfold cochainDot; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma cochainDot_add_right' {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {k : ℕ} (a b c : SCochain ℝ L k) :
    cochainDot ℝ a (b + c) = cochainDot ℝ a b + cochainDot ℝ a c := by
  unfold cochainDot; simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma cochainDot_comm' {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] {k : ℕ} (a b : SCochain ℝ L k) :
    cochainDot ℝ a b = cochainDot ℝ b a := by
  unfold cochainDot; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private lemma cochainDot_hodgeLap1_symm {M : ℕ} [NeZero M] (A B : SCochain ℝ (isoL M) 1) :
    cochainDot ℝ A (hodgeLap1 ℝ (isoL M) B) = cochainDot ℝ B (hodgeLap1 ℝ (isoL M) A) := by
  have hExpand : ∀ X Y : SCochain ℝ (isoL M) 1,
      cochainDot ℝ X (hodgeLap1 ℝ (isoL M) Y) =
        cochainDot ℝ (sdAdj ℝ (isoL M) 0 X) (sdAdj ℝ (isoL M) 0 Y) +
        cochainDot ℝ (sd ℝ (isoL M) 1 X) (sd ℝ (isoL M) 1 Y) := fun X Y => by
    simp only [hodgeLap1, LinearMap.add_apply, LinearMap.comp_apply, cochainDot_add_right']
    rw [cochainDot_comm' X (sd ℝ (isoL M) 0 _), cochainDot_sd_eq_sdAdj,
      cochainDot_comm' (sdAdj ℝ (isoL M) 0 Y) (sdAdj ℝ (isoL M) 0 X),
      ← cochainDot_sd_eq_sdAdj ℝ X (sd ℝ (isoL M) 1 Y)]
  rw [hExpand A B, hExpand B A, cochainDot_comm' (sdAdj ℝ (isoL M) 0 A),
    cochainDot_comm' (sd ℝ (isoL M) 1 A)]

/-- Pointwise 3-form Hodge Laplacian identity on `T⁴(M)`, recovered by polarizing
`cochainDot_dual1Of3_hodgeLap1_eq`. -/
theorem hodgeLap1_dual1Of3_apply {M : ℕ} [NeZero M] (ω : SCochain ℝ (isoL M) 3)
    (μ : Fin 4) (x : Vertex (isoL M)) :
    hodgeLap1 ℝ (isoL M) (dual1Of3 ω) (edgeCell (isoL M) μ x) =
      sd ℝ (isoL M) 2 (sdAdj ℝ (isoL M) 2 ω) (dir3Compl μ, x) +
        sdAdj ℝ (isoL M) 3 (sd ℝ (isoL M) 3 ω) (dir3Compl μ, x) := by
  let δ : SCochain ℝ (isoL M) 3 := Pi.single (dir3Compl μ, x) (1 : ℝ)
  have hAddDual : dual1Of3 (ω + δ) = dual1Of3 ω + dual1Of3 δ := by ext e; rfl
  have hQ0 := cochainDot_dual1Of3_hodgeLap1_eq ω
  have hQ1 := cochainDot_dual1Of3_hodgeLap1_eq δ
  have hQ2 := cochainDot_dual1Of3_hodgeLap1_eq (ω + δ)
  rw [hAddDual, map_add, map_add, map_add,
    cochainDot_add_left', cochainDot_add_right', cochainDot_add_right',
    cochainDot_add_left', cochainDot_add_right', cochainDot_add_right',
    cochainDot_add_left', cochainDot_add_right', cochainDot_add_right',
    cochainDot_hodgeLap1_symm (dual1Of3 ω) (dual1Of3 δ),
    cochainDot_comm' (sdAdj ℝ (isoL M) 2 ω) (sdAdj ℝ (isoL M) 2 δ),
    cochainDot_comm' (sd ℝ (isoL M) 3 ω) (sd ℝ (isoL M) 3 δ)] at hQ2
  have hBilin : cochainDot ℝ (dual1Of3 δ) (hodgeLap1 ℝ (isoL M) (dual1Of3 ω)) =
      cochainDot ℝ (sdAdj ℝ (isoL M) 2 δ) (sdAdj ℝ (isoL M) 2 ω) +
        cochainDot ℝ (sd ℝ (isoL M) 3 δ) (sd ℝ (isoL M) 3 ω) := by linarith
  have hDualδ : dual1Of3 δ = Pi.single (edgeCell (isoL M) μ x) (1 : ℝ) := by
    ext e
    by_cases h : e = edgeCell (isoL M) μ x
    · subst h; rw [dual1Of3_edgeCell, Pi.single_eq_same]; simp [δ]
    · rw [Pi.single_eq_of_ne h]; unfold dual1Of3 δ
      have hNe : (dir3Compl (dir1Equiv.symm e.1), e.2) ≠ (dir3Compl μ, x) := fun hEq => h (by
        have h1 : dir1Equiv.symm e.1 = μ := dir3ComplEquiv.injective (congrArg Prod.fst hEq)
        have h2 : e.2 = x := congrArg Prod.snd hEq
        exact Prod.ext (by rw [← h1]; exact (Equiv.apply_symm_apply dir1Equiv e.1).symm) h2)
      exact Pi.single_eq_of_ne (M := fun _ => ℝ) hNe (1 : ℝ)
  have hLHS : cochainDot ℝ (dual1Of3 δ) (hodgeLap1 ℝ (isoL M) (dual1Of3 ω)) =
      hodgeLap1 ℝ (isoL M) (dual1Of3 ω) (edgeCell (isoL M) μ x) := by
    rw [hDualδ]; unfold cochainDot
    rw [Finset.sum_eq_single (edgeCell (isoL M) μ x)
      (fun e _ hne => by simp [Pi.single_eq_of_ne hne]) (fun h => absurd (Finset.mem_univ _) h)]
    simp
  have hRHS : cochainDot ℝ (sdAdj ℝ (isoL M) 2 δ) (sdAdj ℝ (isoL M) 2 ω) +
        cochainDot ℝ (sd ℝ (isoL M) 3 δ) (sd ℝ (isoL M) 3 ω) =
      sd ℝ (isoL M) 2 (sdAdj ℝ (isoL M) 2 ω) (dir3Compl μ, x) +
        sdAdj ℝ (isoL M) 3 (sd ℝ (isoL M) 3 ω) (dir3Compl μ, x) := by
    rw [cochainDot_comm' (sdAdj ℝ (isoL M) 2 δ), ← cochainDot_sd_eq_sdAdj,
      cochainDot_comm' (sd ℝ (isoL M) 2 _), cochainDot_sd_eq_sdAdj, ← cochainDot_add_right']
    unfold cochainDot δ
    rw [Finset.sum_eq_single (dir3Compl μ, x)
      (fun c _ hne => by simp [Pi.single_eq_of_ne hne]) (fun h => absurd (Finset.mem_univ _) h)]
    simp
  rw [hLHS, hRHS] at hBilin; exact hBilin

/-- On embedded plaquettes `embBoxCell N p`, `sdAdj 2 (fold3 N v)` agrees with `bdAdj 2 v`. -/
lemma sdAdj_fold3_embBoxCell (N : ℕ) [NeZero N] [NeZero (2 * N)] (hN : 2 ≤ N)
    (v : BCochain ℝ (isoL N) 3) (p : BoxCell (isoL N) 2) :
    sdAdj ℝ (isoL (2 * N)) 2 (fold3 N v) (embBoxCell N p) = bdAdj ℝ (isoL N) 2 v p := by
  have hVal : ∀ (ρ : Fin 4) (hρ : ρ ∉ p.1.1.1),
      fold3 N v (⟨insert ρ p.1.1.1, card_insert_of_not_mem p.1.1.2 hρ⟩,
        (embBoxCell N p).2 - stepVec (isoL (2 * N)) ρ) =
        (if hpos : 0 < (p.1.2 ρ).val then v (boxCofaceBack p ρ hρ hpos) else 0) ∧
      fold3 N v (⟨insert ρ p.1.1.1, card_insert_of_not_mem p.1.1.2 hρ⟩, (embBoxCell N p).2) =
        (if hlt : (p.1.2 ρ).val + 1 < N then v (boxCofaceFwd p ρ hρ hlt) else 0) := fun ρ hρ => by
    constructor
    · by_cases hpos : 0 < (p.1.2 ρ).val
      · rw [dif_pos hpos, ← fold3_embBoxCell N hN v (boxCofaceBack p ρ hρ hpos)]
        congr 1; refine Prod.ext rfl (funext fun σ => ?_)
        by_cases hσ : σ = ρ
        · subst hσ; simp only [embBoxCell, boxCofaceBack, boxStepBack_self, Pi.sub_apply, stepVec, Pi.single_eq_same]
          rw [Nat.cast_sub hpos, Nat.cast_one]
        · simp only [embBoxCell, boxCofaceBack, boxStepBack_ne _ hpos hσ, Pi.sub_apply, stepVec, Pi.single_eq_of_ne hσ, sub_zero]
      · rw [dif_neg hpos]
        let c : Cell (isoL (2 * N)) 3 := (⟨insert ρ p.1.1.1, card_insert_of_not_mem p.1.1.2 hρ⟩,
          (embBoxCell N p).2 - stepVec (isoL (2 * N)) ρ)
        let g : Fin 4 → Bool := fun σ => decide (σ = ρ)
        have hFix : reflectCell N g c = c := Prod.ext rfl (funext fun σ => by
          dsimp only [c, reflectCell, g]
          by_cases hσ : σ = ρ
          · subst hσ; simp only [decide_true, ↓reduceIte, Finset.mem_insert_self, embBoxCell,
              Pi.sub_apply, stepVec, Pi.single_eq_same, show (p.1.2 σ).val = 0 by omega, Nat.cast_zero, zero_sub]
            ring
          · simp [hσ])
        have hSign : reflectSign g c.1.1 = -1 := by
          unfold reflectSign; dsimp only [c]
          have hF : ((insert ρ p.1.1.1).filter fun σ => g σ) = {ρ} := by
            ext σ; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, g, decide_eq_true_eq]
            exact ⟨fun h => h.2, fun h => ⟨Or.inl h, h⟩⟩
          rw [hF, Finset.card_singleton, pow_one]
        have hInv := congrFun (reflectCochain_fold3 N v g) c
        unfold reflectCochain at hInv; rw [hFix, hSign] at hInv; linarith
    · by_cases hlt : (p.1.2 ρ).val + 1 < N
      · rw [dif_pos hlt, ← fold3_embBoxCell N hN v (boxCofaceFwd p ρ hρ hlt)]
        rfl
      · rw [dif_neg hlt]
        let c : Cell (isoL (2 * N)) 3 := (⟨insert ρ p.1.1.1, card_insert_of_not_mem p.1.1.2 hρ⟩, (embBoxCell N p).2)
        let g : Fin 4 → Bool := fun σ => decide (σ = ρ)
        have hFix : reflectCell N g c = c := Prod.ext rfl (funext fun σ => by
          dsimp only [c, reflectCell, g]
          by_cases hσ : σ = ρ
          · subst hσ; simp only [decide_true, ↓reduceIte, Finset.mem_insert_self, embBoxCell]
            have hVal : (p.1.2 σ).val = N - 1 := by
              have hLt : (p.1.2 σ).val < N := (p.1.2 σ).isLt
              omega
            rw [hVal]
            have hNat : (N - 1) + (N - 1) + 2 = 2 * N := by omega
            have hC : ((((N - 1) + (N - 1) + 2 : ℕ) : ZMod (2 * N))) = 0 := by rw [hNat, ZMod.natCast_self]
            push_cast at hC; linear_combination -hC
          · simp [hσ])
        have hSign : reflectSign g c.1.1 = -1 := by
          unfold reflectSign; dsimp only [c]
          have hF : ((insert ρ p.1.1.1).filter fun σ => g σ) = {ρ} := by
            ext σ; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, g, decide_eq_true_eq]
            exact ⟨fun h => h.2, fun h => ⟨Or.inl h, h⟩⟩
          rw [hF, Finset.card_singleton, pow_one]
        have hInv := congrFun (reflectCochain_fold3 N v g) c
        unfold reflectCochain at hInv; rw [hFix, hSign] at hInv; linarith
  simp only [sdAdj, bdAdj, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have hFst : (embBoxCell N p).1 = p.1.1 := rfl
  simp only [hFst]
  by_cases hρ : ρ ∉ p.1.1.1
  · rw [dif_pos hρ, dif_pos hρ, (hVal ρ hρ).1, (hVal ρ hρ).2]
  · rw [dif_neg hρ, dif_neg hρ]

/-- **Exact 16-Orthant Folded PDE on `T⁴(2N)`:**
For `v = op3Inv (isoL N) (bd2ToW3 (isoL N) f)`,
`hodgeLap1 ℝ (isoL (2 * N)) (dual1Of3 (fold3 N v.1.ofLp)) = dual1Of3 (fold3 N (bd ℝ (isoL N) 2 f))`. -/
theorem hodgeLap1_dual1Of3_fold3_op3Inv {N : ℕ} [NeZero N] [NeZero (2 * N)] (hN : 2 ≤ N)
    (f : BCochain ℝ (isoL N) 2) :
    hodgeLap1 ℝ (isoL (2 * N)) (dual1Of3 (fold3 N (op3Inv (isoL N) (bd2ToW3 (isoL N) f)).1.ofLp)) =
      dual1Of3 (fold3 N (bd ℝ (isoL N) 2 f)) := by
  set v := op3Inv (isoL N) (bd2ToW3 (isoL N) f)
  have hSd3 : sd ℝ (isoL (2 * N)) 3 (fold3 N v.1.ofLp) = 0 := sd_fold3_eq_zero N hN v
  have hOp3 : bd ℝ (isoL N) 2 (bdAdj ℝ (isoL N) 2 v.1.ofLp) = bd ℝ (isoL N) 2 f := by
    have h := symmPosDefInv_apply_left (op3_isSymmetric (isoL N)) (fun _ hne => op3_posDef (isoL N) hne)
      (bd2ToW3 (isoL N) f)
    ext c; exact congrFun (congrArg (fun x : W3 (isoL N) => x.1.ofLp) h) c
  have hSd2Eq : sd ℝ (isoL (2 * N)) 2 (sdAdj ℝ (isoL (2 * N)) 2 (fold3 N v.1.ofLp)) =
      fold3 N (bd ℝ (isoL N) 2 f) := by
    ext c
    have hInvL : ∀ g : Fin 4 → Bool,
        reflectCochain N g (sd ℝ (isoL (2 * N)) 2 (sdAdj ℝ (isoL (2 * N)) 2 (fold3 N v.1.ofLp))) =
          sd ℝ (isoL (2 * N)) 2 (sdAdj ℝ (isoL (2 * N)) 2 (fold3 N v.1.ofLp)) := fun g => by
      rw [← sd_reflectCochain, ← sdAdj_reflectCochain, reflectCochain_fold3]
    by_cases hCut : ∃ μ ∈ c.1.1, (c.2 μ).val = N - 1 ∨ (c.2 μ).val = 2 * N - 1
    · obtain ⟨μ, hμIn, hμVal⟩ := hCut
      let g : Fin 4 → Bool := fun ρ => decide (ρ = μ)
      have hFix : reflectCell N g c = c := Prod.ext rfl (funext fun ρ => by
        dsimp only [reflectCell, g]
        by_cases hρ : ρ = μ
        · subst hρ; simp only [decide_true, ↓reduceIte, hμIn]
          rcases hμVal with h1 | h2
          · have hN1 : c.2 ρ = ((N - 1 : ℕ) : ZMod (2 * N)) := by rw [← h1, ZMod.natCast_zmod_val]
            rw [hN1]; have hNat : (N - 1) + (N - 1) + 2 = 2 * N := by omega
            have hC : ((((N - 1) + (N - 1) + 2 : ℕ) : ZMod (2 * N))) = 0 := by rw [hNat, ZMod.natCast_self]
            push_cast at hC; linear_combination -hC
          · have hN2 : c.2 ρ = ((2 * N - 1 : ℕ) : ZMod (2 * N)) := by rw [← h2, ZMod.natCast_zmod_val]
            rw [hN2]; have hNat : (2 * N - 1) + (2 * N - 1) + 2 = 2 * (2 * N) := by omega
            have hC : ((((2 * N - 1) + (2 * N - 1) + 2 : ℕ) : ZMod (2 * N))) = 0 := by
              rw [hNat, Nat.cast_mul, ZMod.natCast_self, mul_zero]
            push_cast at hC; linear_combination -hC
        · simp [hρ])
      have hSign : reflectSign g c.1.1 = -1 := by
        unfold reflectSign
        have hF : (c.1.1.filter fun ρ => g ρ) = {μ} := by
          ext ρ; simp only [Finset.mem_filter, Finset.mem_singleton, g, decide_eq_true_eq]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hμIn, h⟩⟩
        rw [hF, Finset.card_singleton, pow_one]
      have hL0 : sd ℝ (isoL (2 * N)) 2 (sdAdj ℝ (isoL (2 * N)) 2 (fold3 N v.1.ofLp)) c = 0 := by
        have h := congrFun (hInvL g) c; unfold reflectCochain at h; rw [hFix, hSign] at h; linarith
      have hR0 : fold3 N (bd ℝ (isoL N) 2 f) c = 0 := by
        have h := congrFun (reflectCochain_fold3 N (bd ℝ (isoL N) 2 f) g) c
        unfold reflectCochain at h; rw [hFix, hSign] at h; linarith
      rw [hL0, hR0]
    · push Not at hCut
      let g : Fin 4 → Bool := fun ρ => decide (N ≤ (c.2 ρ).val)
      let c' := reflectCell N g c
      have hInBox : ∀ ρ : Fin 4, (c'.2 ρ).val < N ∧ (ρ ∈ c.1.1 → (c'.2 ρ).val + 1 < N) := fun ρ => by
        have hLt : (c.2 ρ).val < 2 * N := (c.2 ρ).val_lt
        dsimp only [c', reflectCell, g]
        by_cases hGe : N ≤ (c.2 ρ).val
        · rw [if_pos (decide_eq_true hGe)]
          by_cases hρIn : ρ ∈ c.1.1
          · rw [if_pos hρIn]
            have hNe := (hCut ρ hρIn).2
            have hEqZ : -c.2 ρ - 2 = (((2 * N - 2 - (c.2 ρ).val : ℕ) : ZMod (2 * N))) := by
              have hNat : (2 * N - 2 - (c.2 ρ).val) + (c.2 ρ).val + 2 = 2 * N := by omega
              have hC : (((2 * N - 2 - (c.2 ρ).val + (c.2 ρ).val + 2 : ℕ) : ZMod (2 * N))) = 0 := by
                rw [hNat, ZMod.natCast_self]
              push_cast at hC; rw [ZMod.natCast_zmod_val] at hC; linear_combination -hC
            rw [hEqZ, ZMod.val_natCast_of_lt (by dsimp [isoL]; omega)]; exact ⟨by omega, fun _ => by omega⟩
          · rw [if_neg hρIn]
            have hEqZ : -c.2 ρ - 1 = (((2 * N - 1 - (c.2 ρ).val : ℕ) : ZMod (2 * N))) := by
              have hNat : (2 * N - 1 - (c.2 ρ).val) + (c.2 ρ).val + 1 = 2 * N := by omega
              have hC : (((2 * N - 1 - (c.2 ρ).val + (c.2 ρ).val + 1 : ℕ) : ZMod (2 * N))) = 0 := by
                rw [hNat, ZMod.natCast_self]
              push_cast at hC; rw [ZMod.natCast_zmod_val] at hC; linear_combination -hC
            rw [hEqZ, ZMod.val_natCast_of_lt (by dsimp [isoL]; omega)]
            exact ⟨by omega, fun h => absurd h hρIn⟩
        · rw [if_neg (by simp [hGe])]
          exact ⟨by omega, fun hρIn => by have := (hCut ρ hρIn).1; omega⟩
      let cBox : BoxCell (isoL N) 3 :=
        ⟨(c'.1, fun ρ => ⟨(c'.2 ρ).val, (hInBox ρ).1⟩), fun ρ hρ => (hInBox ρ).2 hρ⟩
      have hc'Eq : c' = embBoxCell N cBox := Prod.ext rfl (funext fun ρ => by simp [embBoxCell, cBox])
      have hEmbEq : sd ℝ (isoL (2 * N)) 2 (sdAdj ℝ (isoL (2 * N)) 2 (fold3 N v.1.ofLp)) (embBoxCell N cBox) =
          fold3 N (bd ℝ (isoL N) 2 f) (embBoxCell N cBox) := by
        rw [fold3_embBoxCell N hN, ← hOp3]
        simp only [sd, bd, LinearMap.coe_mk, AddHom.coe_mk]
        refine Finset.sum_congr rfl fun μ _ => ?_
        have hFst : (embBoxCell N cBox).1 = cBox.1.1 := rfl
        simp only [hFst]
        by_cases hμ : μ ∈ cBox.1.1.1
        · rw [dif_pos hμ, dif_pos hμ]
          have hP : embBoxCell N (boxFacePlus cBox μ hμ) =
              (⟨cBox.1.1.1.erase μ, card_erase_of_mem cBox.1.1.2 hμ⟩, (embBoxCell N cBox).2 + stepVec (isoL (2 * N)) μ) :=
            Prod.ext rfl (funext fun ρ => by
              by_cases hρ : ρ = μ
              · subst hρ; simp [embBoxCell, boxFacePlus, boxStep, stepVec]
              · simp [embBoxCell, boxFacePlus, boxStep, stepVec, hρ])
          have hM : embBoxCell N (boxFaceMinus cBox μ hμ) =
              (⟨cBox.1.1.1.erase μ, card_erase_of_mem cBox.1.1.2 hμ⟩, (embBoxCell N cBox).2) := rfl
          rw [← hP, ← hM, sdAdj_fold3_embBoxCell N hN, sdAdj_fold3_embBoxCell N hN]
        · rw [dif_neg hμ, dif_neg hμ]
      have hL := congrFun (hInvL g) c
      have hR := congrFun (reflectCochain_fold3 N (bd ℝ (isoL N) 2 f) g) c
      unfold reflectCochain at hL hR
      rw [show reflectCell N g c = c' from rfl, hc'Eq] at hL hR
      rw [← hL, ← hR, hEmbEq]
  ext e
  have hEdge : e = edgeCell (isoL (2 * N)) (dir1Equiv.symm e.1) e.2 :=
    Prod.ext (Equiv.apply_symm_apply dir1Equiv e.1).symm rfl
  conv_lhs => rw [hEdge]
  conv_rhs => rw [hEdge]
  rw [hodgeLap1_dual1Of3_apply, hSd2Eq, hSd3, map_zero, Pi.zero_apply, add_zero, dual1Of3_edgeCell]

end FoldedPDE

/-! ### 2. Torus Green's Convolution Formula & Pointwise `op3Inv` Bound -/

section GreenConvolution

/-- Exact 4D torus Green's convolution identity: any zero-mean solution of `hodgeLap1 A = J`
on `T⁴(M)` (`M ≥ 2`) satisfies `A (edgeCell μ x) = ∑ y, torusGreen4D M (x - y) * J (edgeCell μ y)`. -/
theorem torus_green_conv (M : ℕ) [NeZero M] (hM : 2 ≤ M) (A J : SCochain ℝ (isoL M) 1)
    (hZero : ∀ μ : Fin 4, ∑ x : Vertex (isoL M), A (edgeCell (isoL M) μ x) = 0)
    (hPDE : hodgeLap1 ℝ (isoL M) A = J) (μ : Fin 4) (x : Vertex (isoL M)) :
    A (edgeCell (isoL M) μ x) =
      ∑ y : Vertex (isoL M), torusGreen4D M (x - y) * J (edgeCell (isoL M) μ y) := by
  have hF0 : fourierCoeff1 M A μ 0 = 0 := by
    unfold fourierCoeff1
    simp only [torusChar, Pi.zero_apply, ZMod.val_zero, zero_mul, Finset.sum_const_zero,
      Nat.cast_zero, mul_zero, zero_div, Complex.exp_zero, star_one, mul_one]
    rw [← Complex.ofReal_sum, hZero μ, Complex.ofReal_zero]
  have hFp : ∀ p ∈ (Finset.univ : Finset (Vertex (isoL M))).erase 0,
      fourierCoeff1 M A μ p = ((1 / lapEig M p : ℝ) : ℂ) * fourierCoeff1 M J μ p := fun p hp => by
    have hL := fourierCoeff1_hodgeLap1 M hM A μ p
    rw [hPDE] at hL
    have hlp : (lapEig M p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lapEig_pos_of_ne_zero M (Finset.ne_of_mem_erase hp)).ne'
    rw [hL, Complex.ofReal_div, Complex.ofReal_one]
    field_simp [hlp]
  have hCharDiff : ∀ (p y : Vertex (isoL M)),
      star (torusChar M p y) * torusChar M p x = torusChar M p (x - y) := fun p y => by
    unfold torusChar
    have hStar : star (Complex.exp ((2 * (Real.pi : ℂ) * Complex.I *
          ∑ ν : Fin 4, (((p ν).val * (y ν).val : ℕ) : ℂ)) / (M : ℂ))) =
        Complex.exp (-((2 * (Real.pi : ℂ) * Complex.I *
          ∑ ν : Fin 4, (((p ν).val * (y ν).val : ℕ) : ℂ)) / (M : ℂ))) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_div₀, map_mul, map_sum, map_natCast, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hStar, ← Complex.exp_add]
    have hL : -((2 * (Real.pi : ℂ) * Complex.I * ∑ ν : Fin 4, (((p ν).val * (y ν).val : ℕ) : ℂ)) / (M : ℂ)) +
        (2 * (Real.pi : ℂ) * Complex.I * ∑ ν : Fin 4, (((p ν).val * (x ν).val : ℕ) : ℂ)) / (M : ℂ) =
        2 * Real.pi * Complex.I * (((∑ ν : Fin 4, ((p ν).val : ℤ) * ((x ν).val - (y ν).val) : ℤ)) : ℂ) / (M : ℂ) := by
      push_cast; simp_rw [mul_sub]; rw [Finset.sum_sub_distrib]; ring
    have hR : (2 * (Real.pi : ℂ) * Complex.I * ∑ ν : Fin 4, (((p ν).val * ((x - y) ν).val : ℕ) : ℂ)) / (M : ℂ) =
        2 * Real.pi * Complex.I * (((∑ ν : Fin 4, ((p ν).val : ℤ) * ((x - y) ν).val : ℤ)) : ℂ) / (M : ℂ) := by
      push_cast; ring
    rw [hL, hR]
    have hM0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    have hMod : ((∑ ν : Fin 4, ((p ν).val : ℤ) * ((x ν).val - (y ν).val) : ℤ) : ZMod M) =
        ((∑ ν : Fin 4, ((p ν).val : ℤ) * ((x - y) ν).val : ℤ) : ZMod M) := by
      push_cast; refine Finset.sum_congr rfl fun ν _ => ?_; simp [Pi.sub_apply]
    obtain ⟨r, hr⟩ := Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff _ _ M).mp hMod).symm
    have hrC : ((∑ ν : Fin 4, ((p ν).val : ℤ) * ((x ν).val - (y ν).val) : ℤ) : ℂ) =
        ((∑ ν : Fin 4, ((p ν).val : ℤ) * ((x - y) ν).val : ℤ) : ℂ) + (M : ℂ) * (r : ℂ) := by
      have : (∑ ν : Fin 4, ((p ν).val : ℤ) * ((x ν).val - (y ν).val)) =
          (∑ ν : Fin 4, ((p ν).val : ℤ) * ((x - y) ν).val) + (M : ℤ) * r := by linarith
      exact_mod_cast this
    rw [hrC, show 2 * (Real.pi : ℂ) * Complex.I * (((∑ ν : Fin 4, ((p ν).val : ℤ) * ((x - y) ν).val : ℤ) : ℂ) +
        (M : ℂ) * (r : ℂ)) / (M : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * ((∑ ν : Fin 4, ((p ν).val : ℤ) * ((x - y) ν).val : ℤ) : ℂ) / (M : ℂ) +
        (r : ℂ) * (2 * Real.pi * Complex.I) by field_simp [hM0],
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hInv := fourier_inversion1 M A μ x
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Vertex (isoL M))), hF0, zero_mul, zero_add] at hInv
  have hSub : (∑ p ∈ (Finset.univ : Finset (Vertex (isoL M))).erase 0, fourierCoeff1 M A μ p * torusChar M p x) =
      ∑ y : Vertex (isoL M), (J (edgeCell (isoL M) μ y) : ℂ) *
        ∑ p ∈ (Finset.univ : Finset (Vertex (isoL M))).erase 0,
          ((1 / lapEig M p : ℝ) : ℂ) * torusChar M p (x - y) := by
    calc _ = ∑ p ∈ (Finset.univ : Finset (Vertex (isoL M))).erase 0,
            ∑ y : Vertex (isoL M), (J (edgeCell (isoL M) μ y) : ℂ) *
              (((1 / lapEig M p : ℝ) : ℂ) * torusChar M p (x - y)) := by
          refine Finset.sum_congr rfl fun p hp => ?_
          rw [hFp p hp]; unfold fourierCoeff1
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← hCharDiff p y]; ring
      _ = _ := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
  rw [hSub, Finset.mul_sum] at hInv
  have hRe := congrArg Complex.re hInv
  rw [Complex.ofReal_re, Complex.re_sum] at hRe
  rw [hRe]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hPre : (1 / (M : ℂ) ^ 4) * ((J (edgeCell (isoL M) μ y) : ℂ) *
      ∑ p ∈ (Finset.univ : Finset (Vertex (isoL M))).erase 0, ((1 / lapEig M p : ℝ) : ℂ) * torusChar M p (x - y)) =
      (((1 / (M : ℝ) ^ 4) * J (edgeCell (isoL M) μ y) : ℝ) : ℂ) *
        ∑ p ∈ (Finset.univ : Finset (Vertex (isoL M))).erase 0, ((1 / lapEig M p : ℝ) : ℂ) * torusChar M p (x - y) := by
    push_cast; ring
  rw [hPre, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
  unfold torusGreen4D
  have hEach : ∀ p ∈ (Finset.univ : Finset (Vertex (isoL M))).erase 0,
      (((1 / lapEig M p : ℝ) : ℂ) * torusChar M p (x - y)).re =
        (1 / lapEig M p) * Real.cos (2 * Real.pi * ((∑ ν : Fin 4, (p ν).val * ((x - y) ν).val : ℕ) : ℝ) / (M : ℝ)) := fun p _ => by
    unfold torusChar
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      show (2 * (Real.pi : ℂ) * Complex.I * ∑ ν : Fin 4, (((p ν).val * ((x - y) ν).val : ℕ) : ℂ)) / (M : ℂ) =
        ((2 * Real.pi * ((∑ ν : Fin 4, (p ν).val * ((x - y) ν).val : ℕ) : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.exp_ofReal_mul_I_re]
  rw [Finset.sum_congr rfl hEach]; ring

/-- **16-Reflection Torus-Green Pointwise Bound on `op3Inv (isoL N) (bd2ToW3 (isoL N) f)`:**
For EVERY `N ≥ 2`, `f : BCochain ℝ (isoL N) 2`, and `c : BoxCell (isoL N) 3`:
`|(op3Inv (isoL N) (bd2ToW3 (isoL N) f)).1.ofLp c| ≤`
`∑ g : Fin 4 → Bool, ∑ c' ∈ (suppBd2 (isoL N) f).filter (fun c' => c'.1.1 = c.1.1),`
  `|torusGreen4D (2 * N) ((embBoxCell N c).2 - (reflectCell N g (embBoxCell N c')).2)| * |bd ℝ (isoL N) 2 f c'|`. -/
theorem abs_op3Inv_bd2_le_sum_torusGreen4D {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (f : BCochain ℝ (isoL N) 2) (c : BoxCell (isoL N) 3) :
    |(op3Inv (isoL N) (bd2ToW3 (isoL N) f)).1.ofLp c| ≤
      ∑ g : Fin 4 → Bool,
        ∑ c' ∈ (suppBd2 (isoL N) f).filter (fun c' => c'.1.1 = c.1.1),
          |torusGreen4D (2 * N) ((embBoxCell N c).2 - (reflectCell N g (embBoxCell N c')).2)| *
            |bd ℝ (isoL N) 2 f c'| := by
  have : NeZero (2 * N) := ⟨by omega⟩
  set v := op3Inv (isoL N) (bd2ToW3 (isoL N) f)
  let A := dual1Of3 (fold3 N v.1.ofLp)
  let J := dual1Of3 (fold3 N (bd ℝ (isoL N) 2 f))
  have hZero : ∀ μ : Fin 4, ∑ x : Vertex (isoL (2 * N)), A (edgeCell (isoL (2 * N)) μ x) = 0 := fun μ => by
    obtain ⟨ν, hν⟩ : ∃ ν : Fin 4, ν ∈ (dir3Compl μ).1 :=
      Finset.card_pos.mp (by rw [(dir3Compl μ).2]; decide)
    let g : Fin 4 → Bool := fun ρ => decide (ρ = ν)
    have hSign : reflectSign g (dir3Compl μ).1 = -1 := by
      unfold reflectSign
      have hF : (dir3Compl μ).1.filter (fun ρ => g ρ) = {ν} := by
        ext ρ; simp only [Finset.mem_filter, Finset.mem_singleton, g, decide_eq_true_eq]
        exact ⟨fun h => h.2, fun h => ⟨h ▸ hν, h⟩⟩
      rw [hF, Finset.card_singleton, pow_one]
    let eqvX : Vertex (isoL (2 * N)) ≃ Vertex (isoL (2 * N)) :=
      { toFun := fun x => (reflectCell N g (dir3Compl μ, x)).2
        invFun := fun x => (reflectCell N g (dir3Compl μ, x)).2
        left_inv := fun x => congrArg Prod.snd (reflectCell_invol N g (dir3Compl μ, x))
        right_inv := fun x => congrArg Prod.snd (reflectCell_invol N g (dir3Compl μ, x)) }
    have hNeg : (∑ x : Vertex (isoL (2 * N)), A (edgeCell (isoL (2 * N)) μ x)) =
        -(∑ x : Vertex (isoL (2 * N)), A (edgeCell (isoL (2 * N)) μ x)) := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv eqvX _ _ fun x => ?_
      simp only [A, dual1Of3_edgeCell]
      have hInv := congrFun (reflectCochain_fold3 N v.1.ofLp g) (dir3Compl μ, x)
      unfold reflectCochain at hInv; rw [hSign] at hInv
      change fold3 N v.1.ofLp (dir3Compl μ, x) = -fold3 N v.1.ofLp (reflectCell N g (dir3Compl μ, x))
      linarith
    linarith
  let μ := dir3ComplEquiv.symm c.1.1
  have hDir : dir3Compl μ = c.1.1 := dir3ComplEquiv.apply_symm_apply c.1.1
  have hVal : v.1.ofLp c = A (edgeCell (isoL (2 * N)) μ (embBoxCell N c).2) := by
    dsimp only [A]; rw [← fold3_embBoxCell N hN v.1.ofLp c, dual1Of3_edgeCell]
    exact congrArg (fold3 N v.1.ofLp) (Prod.ext hDir.symm rfl)
  rw [hVal, torus_green_conv (2 * N) (by omega) A J hZero (hodgeLap1_dual1Of3_fold3_op3Inv hN f)]
  have hJExpand : ∀ y : Vertex (isoL (2 * N)),
      J (edgeCell (isoL (2 * N)) μ y) =
        ∑ g : Fin 4 → Bool, reflectCochain N g (extZero3 N (bd ℝ (isoL N) 2 f)) (c.1.1, y) := fun y => by
    dsimp only [J]; rw [dual1Of3_edgeCell, hDir]; rfl
  simp_rw [hJExpand, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun g _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  let embY (c' : BoxCell (isoL N) 3) : Vertex (isoL (2 * N)) := (reflectCell N g (embBoxCell N c')).2
  have hInj : Set.InjOn embY ((suppBd2 (isoL N) f).filter fun c' => c'.1.1 = c.1.1) := fun c₁ hc₁ c₂ hc₂ hEq => by
    have hd1 := (Finset.mem_filter.mp hc₁).2; have hd2 := (Finset.mem_filter.mp hc₂).2
    have hCell : reflectCell N g (embBoxCell N c₁) = reflectCell N g (embBoxCell N c₂) :=
      Prod.ext (by change c₁.1.1 = c₂.1.1; rw [hd1, hd2]) hEq
    exact (reflectCell_embBoxCell_inj N hN hCell).2
  have hSupp : ∀ y : Vertex (isoL (2 * N)),
      |torusGreen4D (2 * N) ((embBoxCell N c).2 - y) *
        reflectCochain N g (extZero3 N (bd ℝ (isoL N) 2 f)) (c.1.1, y)| ≠ 0 →
      y ∈ ((suppBd2 (isoL N) f).filter fun c' => c'.1.1 = c.1.1).image embY := fun y hy => by
    have hNZ : extZero3 N (bd ℝ (isoL N) 2 f) (reflectCell N g (c.1.1, y)) ≠ 0 := by
      intro h0; apply hy; simp [reflectCochain, h0]
    unfold extZero3 at hNZ
    split_ifs at hNZ with hc
    · let c' : BoxCell (isoL N) 3 :=
        ⟨((reflectCell N g (c.1.1, y)).1, fun ρ => ⟨((reflectCell N g (c.1.1, y)).2 ρ).val, (hc ρ).1⟩),
         fun ρ hρ => (hc ρ).2 hρ⟩
      have hEmbEq : embBoxCell N c' = reflectCell N g (c.1.1, y) :=
        Prod.ext rfl (funext fun ρ => by simp [embBoxCell, c'])
      refine Finset.mem_image.mpr ⟨c', Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNZ⟩, rfl⟩, ?_⟩
      dsimp only [embY]; rw [hEmbEq, reflectCell_invol]
    · exact absurd rfl hNZ
  rw [← Finset.sum_subset (Finset.subset_univ (((suppBd2 (isoL N) f).filter fun c' => c'.1.1 = c.1.1).image embY))
      (fun y _ hy => by by_contra hne; exact hy (hSupp y hne)),
    Finset.sum_image hInj]
  refine Finset.sum_le_sum fun c' hc' => ?_
  have hd : c'.1.1 = c.1.1 := (Finset.mem_filter.mp hc').2
  have hReflCell : reflectCell N g (c.1.1, embY c') = embBoxCell N c' := by
    have hEq : (c.1.1, embY c') = reflectCell N g (embBoxCell N c') := Prod.ext hd.symm rfl
    rw [hEq, reflectCell_invol]
  have hExt : extZero3 N (bd ℝ (isoL N) 2 f) (embBoxCell N c') = bd ℝ (isoL N) 2 f c' := by
    unfold extZero3
    have hCond : ∀ ρ : Fin 4, ((embBoxCell N c').2 ρ).val < N ∧
        (ρ ∈ (embBoxCell N c').1.1 → ((embBoxCell N c').2 ρ).val + 1 < N) := fun ρ => by
      have hLt : (c'.1.2 ρ).val < N := (c'.1.2 ρ).isLt
      change ((c'.1.2 ρ).val : ZMod (2 * N)).val < N ∧ (ρ ∈ c'.1.1.1 → ((c'.1.2 ρ).val : ZMod (2 * N)).val + 1 < N)
      rw [ZMod.val_natCast_of_lt (by omega)]; exact ⟨hLt, fun hρ => c'.2 ρ hρ⟩
    rw [dif_pos hCond]
    exact congrArg (bd ℝ (isoL N) 2 f) (boxCell_ext rfl fun ρ => by
      have hLt : (c'.1.2 ρ).val < N := (c'.1.2 ρ).isLt
      change ((c'.1.2 ρ).val : ZMod (2 * N)).val = (c'.1.2 ρ).val
      exact ZMod.val_natCast_of_lt (by omega))
  have hSignAbs : |reflectSign g c.1.1| = 1 := by
    rcases mul_self_eq_one_iff.mp (reflectSign_sq g c.1.1) with h | h <;> rw [h] <;> norm_num
  unfold reflectCochain
  rw [hReflCell, hExt, abs_mul, abs_mul, hSignAbs, one_mul]

end GreenConvolution

end
end SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop
