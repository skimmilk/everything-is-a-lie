/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1Coulomb.U1CoulombPerimeterLaw

/-!
# Interior Rectangular `R × T` Wilson Loops & Large-`β` Perimeter Law on `Λ_N`

Extends the free-boundary rectangular `R × T` Wilson loop from corner placement (`x₁ = x₂ = 0`)
to an arbitrary interior base site `x₀ : Fin 4 → ℕ` in any 4D free-boundary box `Λ_L`, and proves
a volume-uniform and position-uniform large-`β` perimeter law (`β ≥ 170`) on `Λ_N = [0, N - 1]^4`:

1. `boxInteriorRectSurface L x₀ R T` and `boxInteriorRectLoopCurrent L x₀ R T := d₁* Σ`
   with exact edge-by-edge formula (`boxInteriorRectLoopCurrent_apply`) under
   `InteriorRectValid L x₀ R T`.
2. Translation-equivariant 16-fold method-of-images spin-wave bound
   (`exists_boxInteriorRect_spinWave_bound`, `boxSpinWaveEnergy_interiorRect_le`):
   `‖B_J‖₂² ≤ 108 (2 R + 2 T)` uniformly in `N ≥ 2`, `x₀`, `R`, `T`.
3. Position- and volume-uniform large-`β` perimeter law (`boxVillain_interiorRect_perimeter_law`):
   for every `β ≥ 170`, `q : ℤ`, `N ≥ 2`, and valid interior rectangle `(x₀, R, T)` in `Λ_N`,
   `exp(-((1 / (2 β) + 1) q² · 108 · (2 R + 2 T))) ≤ Re⟨W_{q, R×T}(x₀)⟩_{Λ_N, β} ≤ 1`.
-/

namespace SymmetryPhysics.LatticeGauge.U1Deconfinement

open scoped Real BigOperators
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1Coulomb

noncomputable section

/-! ### 1. Interior Rectangular `R × T` Spanning Surface & Loop Current on `Λ_L` -/

section InteriorRect

/-- Validity predicate for an interior `R × T` rectangle anchored at `x₀` in the `(0, 3)` plane
inside the free-boundary 4D cubical box `Λ_L`. -/
def InteriorRectValid (L : Fin 4 → ℕ) (x₀ : Fin 4 → ℕ) (R T : ℕ) : Prop :=
  1 ≤ R ∧ x₀ 0 + R < L 0 ∧ x₀ 1 < L 1 ∧ x₀ 2 < L 2 ∧ 1 ≤ T ∧ x₀ 3 + T < L 3

/-- Flat interior rectangular `R × T` spanning 2-cochain anchored at `x₀` in the `(0, 3)` plane
on the free-boundary 4D box `Λ_L`. -/
def boxInteriorRectSurface (L : Fin 4 → ℕ) (x₀ : Fin 4 → ℕ) (R T : ℕ) : BCochain ℤ L 2 := fun p =>
  if p.1.1 = dir03 ∧
      x₀ 0 ≤ (p.1.2 0).val ∧ (p.1.2 0).val < x₀ 0 + R ∧
      (p.1.2 1).val = x₀ 1 ∧ (p.1.2 2).val = x₀ 2 ∧
      x₀ 3 ≤ (p.1.2 3).val ∧ (p.1.2 3).val < x₀ 3 + T
  then 1 else 0

/-- Oriented charge-1 interior rectangular `R × T` Wilson-loop current `J := d₁* Σ` at `x₀`. -/
def boxInteriorRectLoopCurrent (L : Fin 4 → ℕ) (x₀ : Fin 4 → ℕ) (R T : ℕ) : BCochain ℤ L 1 :=
  bdAdj ℤ L 1 (boxInteriorRectSurface L x₀ R T)

theorem bdAdj_boxInteriorRectLoopCurrent (L : Fin 4 → ℕ) (x₀ : Fin 4 → ℕ) (R T : ℕ) :
    bdAdj ℤ L 0 (boxInteriorRectLoopCurrent L x₀ R T) = 0 :=
  bdAdj_comp_bdAdj ℤ (boxInteriorRectSurface L x₀ R T)

/-- Explicit edge-by-edge evaluation of `boxInteriorRectLoopCurrent L x₀ R T`. -/
theorem boxInteriorRectLoopCurrent_apply (L : Fin 4 → ℕ) (x₀ : Fin 4 → ℕ) (R T : ℕ)
    (hV : InteriorRectValid L x₀ R T) (e : BoxCell L 1) :
    boxInteriorRectLoopCurrent L x₀ R T e =
      if e.1.1 = dir1 0 then
        if x₀ 0 ≤ (e.1.2 0).val ∧ (e.1.2 0).val < x₀ 0 + R ∧
            (e.1.2 1).val = x₀ 1 ∧ (e.1.2 2).val = x₀ 2 ∧ (e.1.2 3).val = x₀ 3 then 1
        else if x₀ 0 ≤ (e.1.2 0).val ∧ (e.1.2 0).val < x₀ 0 + R ∧
            (e.1.2 1).val = x₀ 1 ∧ (e.1.2 2).val = x₀ 2 ∧ (e.1.2 3).val = x₀ 3 + T then -1 else 0
      else if e.1.1 = dir1 3 then
        if (e.1.2 0).val = x₀ 0 + R ∧ (e.1.2 1).val = x₀ 1 ∧ (e.1.2 2).val = x₀ 2 ∧
            x₀ 3 ≤ (e.1.2 3).val ∧ (e.1.2 3).val < x₀ 3 + T then 1
        else if (e.1.2 0).val = x₀ 0 ∧ (e.1.2 1).val = x₀ 1 ∧ (e.1.2 2).val = x₀ 2 ∧
            x₀ 3 ≤ (e.1.2 3).val ∧ (e.1.2 3).val < x₀ 3 + T then -1 else 0
      else 0 := by
  rcases hV with ⟨hR, hRL, _, _, hT, hTL⟩
  obtain ⟨μ, hμ⟩ := dir1Equiv.surjective e.1.1
  have hDirE : e.1.1 = dir1 μ := hμ.symm
  have hSetE : e.1.1.1 = {μ} := congrArg Subtype.val hDirE
  have hKill : ∀ ν : Fin 4, insert ν e.1.1.1 ≠ ({0, 3} : Finset (Fin 4)) →
      (if h : ν ∉ e.1.1.1 then (orientSign ν (insert ν e.1.1.1) : ℤ) *
        ((if hpos : 0 < (e.1.2 ν).val then boxInteriorRectSurface L x₀ R T (boxCofaceBack e ν h hpos) else 0) -
         (if hlt : (e.1.2 ν).val + 1 < L ν then boxInteriorRectSurface L x₀ R T (boxCofaceFwd e ν h hlt) else 0)) else 0) = 0 := by
    intro ν hne; by_cases hν : ν ∉ e.1.1.1
    · rw [dif_pos hν]
      have hNot03 : (⟨insert ν e.1.1.1, card_insert_of_not_mem e.1.1.2 hν⟩ : Dir 2) ≠ dir03 :=
        fun h => hne (congrArg Subtype.val h)
      have h1 : (if hpos : 0 < (e.1.2 ν).val then boxInteriorRectSurface L x₀ R T (boxCofaceBack e ν hν hpos) else 0) = 0 := by
        split_ifs; (unfold boxInteriorRectSurface; simp [boxCofaceBack, hNot03]); rfl
      have h2 : (if hlt : (e.1.2 ν).val + 1 < L ν then boxInteriorRectSurface L x₀ R T (boxCofaceFwd e ν hν hlt) else 0) = 0 := by
        split_ifs; (unfold boxInteriorRectSurface; simp [boxCofaceFwd, hNot03]); rfl
      rw [h1, h2, sub_self, mul_zero]
    · rw [dif_neg hν]
  unfold boxInteriorRectLoopCurrent; simp only [bdAdj, LinearMap.coe_mk, AddHom.coe_mk]
  fin_cases μ <;> dsimp only at hDirE hSetE
  · rw [if_pos (by rw [hDirE]; rfl), Finset.sum_eq_single (3 : Fin 4)]
    · have h3not : (3 : Fin 4) ∉ e.1.1.1 := by rw [hSetE]; decide
      rw [dif_pos h3not, show orientSign 3 (insert 3 e.1.1.1) = -1 by rw [hSetE]; unfold orientSign; decide]
      have hIns : (⟨insert 3 e.1.1.1, card_insert_of_not_mem e.1.1.2 h3not⟩ : Dir 2) = dir03 :=
        Subtype.ext (by change insert 3 e.1.1.1 = {0, 3}; rw [hSetE]; decide)
      have hBack : (if hpos : 0 < (e.1.2 3).val then boxInteriorRectSurface L x₀ R T (boxCofaceBack e 3 h3not hpos) else 0) =
          if x₀ 0 ≤ (e.1.2 0).val ∧ (e.1.2 0).val < x₀ 0 + R ∧ (e.1.2 1).val = x₀ 1 ∧ (e.1.2 2).val = x₀ 2 ∧
            x₀ 3 < (e.1.2 3).val ∧ (e.1.2 3).val ≤ x₀ 3 + T then 1 else 0 := by
        by_cases hpos : 0 < (e.1.2 3).val
        · rw [dif_pos hpos]; unfold boxInteriorRectSurface
          simp only [boxCofaceBack, hIns, boxStepBack_self, boxStepBack_ne _ _ (by decide : (0 : Fin 4) ≠ 3),
            boxStepBack_ne _ _ (by decide : (1 : Fin 4) ≠ 3), boxStepBack_ne _ _ (by decide : (2 : Fin 4) ≠ 3), true_and]
          by_cases hc : x₀ 0 ≤ (e.1.2 0).val ∧ (e.1.2 0).val < x₀ 0 + R ∧ (e.1.2 1).val = x₀ 1 ∧ (e.1.2 2).val = x₀ 2 <;>
            by_cases ht1 : x₀ 3 < (e.1.2 3).val <;> by_cases ht2 : (e.1.2 3).val ≤ x₀ 3 + T <;>
            simp [hc, ht1, ht2] <;> omega
        · rw [dif_neg hpos]; simp [show ¬ x₀ 3 < (e.1.2 3).val by omega]
      have hFwd : (if hlt : (e.1.2 3).val + 1 < L 3 then boxInteriorRectSurface L x₀ R T (boxCofaceFwd e 3 h3not hlt) else 0) =
          if x₀ 0 ≤ (e.1.2 0).val ∧ (e.1.2 0).val < x₀ 0 + R ∧ (e.1.2 1).val = x₀ 1 ∧ (e.1.2 2).val = x₀ 2 ∧
            x₀ 3 ≤ (e.1.2 3).val ∧ (e.1.2 3).val < x₀ 3 + T then 1 else 0 := by
        by_cases hlt : (e.1.2 3).val + 1 < L 3
        · rw [dif_pos hlt]; unfold boxInteriorRectSurface; simp only [boxCofaceFwd, hIns, true_and]
        · rw [dif_neg hlt]; simp [show ¬ (e.1.2 3).val < x₀ 3 + T by omega]
      rw [hBack, hFwd]
      by_cases hc : x₀ 0 ≤ (e.1.2 0).val ∧ (e.1.2 0).val < x₀ 0 + R ∧ (e.1.2 1).val = x₀ 1 ∧ (e.1.2 2).val = x₀ 2
      · by_cases hEq3 : (e.1.2 3).val = x₀ 3
        · simp [hc, hEq3, (by omega : 0 < T)]
        · by_cases hEqT : (e.1.2 3).val = x₀ 3 + T
          · simp [hc, hEqT, (by omega : 0 < T)]; omega
          · by_cases hIn : x₀ 3 < (e.1.2 3).val ∧ (e.1.2 3).val < x₀ 3 + T
            · simp [hc, hEq3, hEqT, hIn.1, hIn.1.le, hIn.2, hIn.2.le]
            · simp [hc, hEq3, hEqT, show ¬ (x₀ 3 < (e.1.2 3).val ∧ (e.1.2 3).val ≤ x₀ 3 + T) by omega,
                show ¬ (x₀ 3 ≤ (e.1.2 3).val ∧ (e.1.2 3).val < x₀ 3 + T) by omega]
      · split_ifs <;> simp_all
    · intro ν _ hne; exact hKill ν (by rw [hSetE]; fin_cases ν <;> first | exact absurd rfl hne | decide)
    · intro h; exact absurd (Finset.mem_univ 3) h
  · rw [if_neg (by rw [hDirE]; decide), if_neg (by rw [hDirE]; decide)]
    exact Finset.sum_eq_zero fun ν _ => hKill ν (by rw [hSetE]; fin_cases ν <;> decide)
  · rw [if_neg (by rw [hDirE]; decide), if_neg (by rw [hDirE]; decide)]
    exact Finset.sum_eq_zero fun ν _ => hKill ν (by rw [hSetE]; fin_cases ν <;> decide)
  · rw [if_neg (by rw [hDirE]; decide), if_pos (by rw [hDirE]; rfl), Finset.sum_eq_single (0 : Fin 4)]
    · have h0not : (0 : Fin 4) ∉ e.1.1.1 := by rw [hSetE]; decide
      rw [dif_pos h0not, show orientSign 0 (insert 0 e.1.1.1) = 1 by rw [hSetE]; unfold orientSign; decide, Int.cast_one, one_mul]
      have hIns : (⟨insert 0 e.1.1.1, card_insert_of_not_mem e.1.1.2 h0not⟩ : Dir 2) = dir03 :=
        Subtype.ext (by change insert 0 e.1.1.1 = {0, 3}; rw [hSetE]; decide)
      have hBack : (if hpos : 0 < (e.1.2 0).val then boxInteriorRectSurface L x₀ R T (boxCofaceBack e 0 h0not hpos) else 0) =
          if x₀ 0 < (e.1.2 0).val ∧ (e.1.2 0).val ≤ x₀ 0 + R ∧ (e.1.2 1).val = x₀ 1 ∧ (e.1.2 2).val = x₀ 2 ∧
            x₀ 3 ≤ (e.1.2 3).val ∧ (e.1.2 3).val < x₀ 3 + T then 1 else 0 := by
        by_cases hpos : 0 < (e.1.2 0).val
        · rw [dif_pos hpos]; unfold boxInteriorRectSurface
          simp only [boxCofaceBack, hIns, boxStepBack_self, boxStepBack_ne _ _ (by decide : (1 : Fin 4) ≠ 0),
            boxStepBack_ne _ _ (by decide : (2 : Fin 4) ≠ 0), boxStepBack_ne _ _ (by decide : (3 : Fin 4) ≠ 0), true_and]
          by_cases hc : (e.1.2 1).val = x₀ 1 ∧ (e.1.2 2).val = x₀ 2 ∧ x₀ 3 ≤ (e.1.2 3).val ∧ (e.1.2 3).val < x₀ 3 + T <;>
            by_cases hr1 : x₀ 0 < (e.1.2 0).val <;> by_cases hr2 : (e.1.2 0).val ≤ x₀ 0 + R <;>
            simp [hc, hr1, hr2] <;> omega
        · rw [dif_neg hpos]; simp [show ¬ x₀ 0 < (e.1.2 0).val by omega]
      have hFwd : (if hlt : (e.1.2 0).val + 1 < L 0 then boxInteriorRectSurface L x₀ R T (boxCofaceFwd e 0 h0not hlt) else 0) =
          if x₀ 0 ≤ (e.1.2 0).val ∧ (e.1.2 0).val < x₀ 0 + R ∧ (e.1.2 1).val = x₀ 1 ∧ (e.1.2 2).val = x₀ 2 ∧
            x₀ 3 ≤ (e.1.2 3).val ∧ (e.1.2 3).val < x₀ 3 + T then 1 else 0 := by
        by_cases hlt : (e.1.2 0).val + 1 < L 0
        · rw [dif_pos hlt]; unfold boxInteriorRectSurface; simp only [boxCofaceFwd, hIns, true_and]
        · rw [dif_neg hlt]; simp [show ¬ (e.1.2 0).val < x₀ 0 + R by omega]
      rw [hBack, hFwd]
      by_cases hc : (e.1.2 1).val = x₀ 1 ∧ (e.1.2 2).val = x₀ 2 ∧ x₀ 3 ≤ (e.1.2 3).val ∧ (e.1.2 3).val < x₀ 3 + T
      · by_cases hEqR : (e.1.2 0).val = x₀ 0 + R
        · simp [hc, hEqR, (by omega : 0 < R)]
        · by_cases hEq0 : (e.1.2 0).val = x₀ 0
          · simp [hc, hEq0, (by omega : 0 < R)]; omega
          · by_cases hIn : x₀ 0 < (e.1.2 0).val ∧ (e.1.2 0).val < x₀ 0 + R
            · simp [hc, hEqR, hEq0, hIn.1, hIn.1.le, hIn.2, hIn.2.le]
            · simp [hc, hEqR, hEq0, show ¬ (x₀ 0 < (e.1.2 0).val ∧ (e.1.2 0).val ≤ x₀ 0 + R) by omega,
                show ¬ (x₀ 0 ≤ (e.1.2 0).val ∧ (e.1.2 0).val < x₀ 0 + R) by omega]
      · split_ifs <;> simp_all
    · intro ν _ hne; exact hKill ν (by rw [hSetE]; fin_cases ν <;> first | exact absurd rfl hne | decide)
    · intro h; exact absurd (Finset.mem_univ 0) h

end InteriorRect

/-! ### 2. Torus Translation & Position-Uniform Spin-Wave Perimeter Bound on `Λ_N` -/

section InteriorSpinWave

/-- Translation of a `k`-cochain on `T⁴(M)` by a vertex shift `a`. -/
def translateCochain (M : ℕ) (a : Vertex (isoL M)) {k : ℕ} (ω : SCochain ℝ (isoL M) k) :
    SCochain ℝ (isoL M) k :=
  fun c => ω (c.1, c.2 - a)

lemma sdAdj_translateCochain (M : ℕ) (a : Vertex (isoL M)) {k : ℕ} (η : SCochain ℝ (isoL M) (k + 1)) :
    sdAdj ℝ (isoL M) k (translateCochain M a η) = translateCochain M a (sdAdj ℝ (isoL M) k η) := by
  ext ⟨I, x⟩
  simp only [sdAdj, LinearMap.coe_mk, AddHom.coe_mk, translateCochain]
  refine Finset.sum_congr rfl fun μ _ => ?_
  by_cases hμ : μ ∉ I.1
  · rw [dif_pos hμ, dif_pos hμ]
    have hSub : x - stepVec (isoL M) μ - a = x - a - stepVec (isoL M) μ := by abel
    rw [hSub]
  · rw [dif_neg hμ, dif_neg hμ]

lemma cochainDot_translateCochain (M : ℕ) [NeZero M] (a : Vertex (isoL M)) {k : ℕ}
    (α : SCochain ℝ (isoL M) k) :
    cochainDot ℝ (translateCochain M a α) (translateCochain M a α) = cochainDot ℝ α α := by
  unfold cochainDot translateCochain
  let eqv : Cell (isoL M) k ≃ Cell (isoL M) k :=
    { toFun := fun c => (c.1, c.2 - a)
      invFun := fun c => (c.1, c.2 + a)
      left_inv := fun ⟨I, x⟩ => Prod.ext rfl (sub_add_cancel x a)
      right_inv := fun ⟨I, x⟩ => Prod.ext rfl (add_sub_cancel_right x a) }
  exact Fintype.sum_equiv eqv _ _ fun _ => rfl

/-- On `T⁴(2N)`, `rectLoopCurrent (2 * N) R T` is the codifferential of a 2-cochain `B₀`
with `‖B₀‖₂² ≤ (27 / 4) (2 R + 2 T)`. -/
private lemma exists_torus_rect_B0 (N R T : ℕ) (hN : 2 ≤ N)
    (hR : 1 ≤ R) (hRN : R < N) (hT : 1 ≤ T) (hTN : T < N) :
    have : NeZero (2 * N) := ⟨by omega⟩
    ∃ B₀ : SCochain ℝ (isoL (2 * N)) 2,
      sdAdj ℝ (isoL (2 * N)) 1 B₀ = rectLoopCurrent (2 * N) R T ∧
      cochainDot ℝ B₀ B₀ ≤ (27 / 4 : ℝ) * (2 * (R : ℝ) + 2 * (T : ℝ)) := by
  have : NeZero (2 * N) := ⟨by omega⟩
  let Jzm := rectLoopCurrentZM (2 * N) R T hR (by omega) hT (by omega)
  obtain ⟨Φ, hΦ⟩ := exists_spinWave_solve (isoL (2 * N)) Jzm
  let B₀ : SCochain ℝ (isoL (2 * N)) 2 := sd ℝ (isoL (2 * N)) 1 Φ.1.ofLp
  let S₀ : SCochain ℝ (isoL (2 * N)) 2 := fun p =>
    if p.1 = dir03 ∧ (p.2 0).val < R ∧ p.2 1 = 0 ∧ p.2 2 = 0 ∧ (p.2 3).val < T then 1 else 0
  have hJeqS : rectLoopCurrent (2 * N) R T = sdAdj ℝ (isoL (2 * N)) 1 S₀ := by
    ext ⟨I, x⟩; obtain ⟨μ, rfl⟩ := dir1Equiv.surjective I
    have hRne : (R : ZMod (2 * N)) ≠ 0 := fun h => by
      have := (ZMod.val_eq_zero _).mpr h; rw [ZMod.val_natCast_of_lt (by omega)] at this; omega
    have hTne : (T : ZMod (2 * N)) ≠ 0 := fun h => by
      have := (ZMod.val_eq_zero _).mpr h; rw [ZMod.val_natCast_of_lt (by omega)] at this; omega
    have hKillT : ∀ ν : Fin 4, insert ν (dir1 μ).1 ≠ ({0, 3} : Finset (Fin 4)) →
        (if h : ν ∉ (dir1 μ).1 then (orientSign ν (insert ν (dir1 μ).1) : ℝ) *
          (S₀ (⟨insert ν (dir1 μ).1, card_insert_of_not_mem (dir1 μ).2 h⟩, x - stepVec (isoL (2 * N)) ν) -
           S₀ (⟨insert ν (dir1 μ).1, card_insert_of_not_mem (dir1 μ).2 h⟩, x)) else 0) = 0 := fun ν hne => by
      by_cases hν : ν ∉ (dir1 μ).1
      · rw [dif_pos hν]
        have hNot : (⟨insert ν (dir1 μ).1, card_insert_of_not_mem (dir1 μ).2 hν⟩ : Dir 2) ≠ dir03 :=
          fun h => hne (congrArg Subtype.val h)
        simp [S₀, hNot]
      · rw [dif_neg hν]
    simp only [rectLoopCurrent, sdAdj, LinearMap.coe_mk, AddHom.coe_mk, dir1Equiv, Equiv.coe_fn_mk]
    obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> simp
    · rw [if_pos rfl, Finset.sum_eq_single (3 : Fin 4)]
      · have h3not : (3 : Fin 4) ∉ (dir1 0).1 := by decide
        rw [dif_pos h3not, show orientSign 3 (insert 3 (dir1 0).1) = -1 by unfold orientSign dir1; decide]
        have hIns : (⟨insert 3 (dir1 0).1, card_insert_of_not_mem (dir1 0).2 h3not⟩ : Dir 2) = dir03 :=
          Subtype.ext (by dsimp only; decide)
        have hSub3 : (x - stepVec (isoL (2 * N)) 3) 3 = x 3 - 1 := by simp [stepVec]
        have hSubO : ∀ ρ : Fin 4, ρ ≠ 3 → (x - stepVec (isoL (2 * N)) 3) ρ = x ρ := fun ρ hρ => by simp [stepVec, hρ]
        have hEq1 : S₀ (⟨insert 3 (dir1 0).1, card_insert_of_not_mem (dir1 0).2 h3not⟩, x - stepVec (isoL (2 * N)) 3) =
            if (x 0).val < R ∧ x 1 = 0 ∧ x 2 = 0 ∧ (x 3 - 1).val < T then 1 else 0 := by
          dsimp only [S₀]; rw [hIns]; simp [hSub3, hSubO 0 (by decide), hSubO 1 (by decide), hSubO 2 (by decide)]
        have hEq2 : S₀ (⟨insert 3 (dir1 0).1, card_insert_of_not_mem (dir1 0).2 h3not⟩, x) =
            if (x 0).val < R ∧ x 1 = 0 ∧ x 2 = 0 ∧ (x 3).val < T then 1 else 0 := by
          dsimp only [S₀]; rw [hIns]; simp
        rw [hEq1, hEq2]; push_cast
        by_cases hc : (x 0).val < R ∧ x 1 = 0 ∧ x 2 = 0
        · by_cases hz : x 3 = 0
          · have hM1 : (x 3 - 1).val = 2 * N - 1 := by
              simpa [hz] using zmod_neg_sub_val (N := N) (a := 0) (k := 1) (by omega) (by omega)
            rw [hM1, show (x 3).val = 0 by rw [hz]; exact ZMod.val_zero]
            simp [hc, hz, show ¬ (2 * N - 1) < T by omega, show (0 : ℕ) < T by omega]
          · have hTiff : x 3 = (T : ZMod (2 * N)) ↔ (x 3).val = T :=
              ⟨fun h => by rw [h]; change ((T : ZMod (2 * N))).val = T; exact ZMod.val_natCast_of_lt (by omega),
               fun h => by rw [← h, ZMod.natCast_zmod_val]⟩
            rw [zmod_sub_one_val hz]
            rcases lt_trichotomy (x 3).val T with hlt | heq | hgt
            · simp [hc, hz, hlt, show (x 3).val - 1 < T by omega, show x 3 ≠ (T : ZMod (2 * N)) from mt hTiff.mp hlt.ne]
            · rw [heq]; simp [hc, hTiff.mpr heq, hTne, show T - 1 < T by omega]
            · simp [hc, hz, show ¬ (x 3).val < T by omega, show ¬ (x 3).val - 1 < T by omega,
                show x 3 ≠ (T : ZMod (2 * N)) from mt hTiff.mp hgt.ne']
        · rcases not_and_or.mp hc with h | h
          · simp [h]
          · rcases not_and_or.mp h with h | h <;> simp [h]
      · intro ν _ hne; exact hKillT ν (by fin_cases ν <;> first | exact absurd rfl hne | decide)
      · intro h; exact absurd (Finset.mem_univ 3) h
    · rw [if_neg (by decide), if_neg (by decide)]
      exact (Finset.sum_eq_zero fun ν _ => hKillT ν (by fin_cases ν <;> decide)).symm
    · rw [if_neg (by decide), if_neg (by decide)]
      exact (Finset.sum_eq_zero fun ν _ => hKillT ν (by fin_cases ν <;> decide)).symm
    · rw [if_neg (by decide), if_pos rfl, Finset.sum_eq_single (0 : Fin 4)]
      · have h0not : (0 : Fin 4) ∉ (dir1 3).1 := by decide
        rw [dif_pos h0not, show orientSign 0 (insert 0 (dir1 3).1) = 1 by unfold orientSign dir1; decide, Int.cast_one, one_mul]
        have hIns : (⟨insert 0 (dir1 3).1, card_insert_of_not_mem (dir1 3).2 h0not⟩ : Dir 2) = dir03 :=
          Subtype.ext (by dsimp only; decide)
        have hSub0 : (x - stepVec (isoL (2 * N)) 0) 0 = x 0 - 1 := by simp [stepVec]
        have hSubO : ∀ ρ : Fin 4, ρ ≠ 0 → (x - stepVec (isoL (2 * N)) 0) ρ = x ρ := fun ρ hρ => by simp [stepVec, hρ]
        have hEq1 : S₀ (⟨insert 0 (dir1 3).1, card_insert_of_not_mem (dir1 3).2 h0not⟩, x - stepVec (isoL (2 * N)) 0) =
            if (x 0 - 1).val < R ∧ x 1 = 0 ∧ x 2 = 0 ∧ (x 3).val < T then 1 else 0 := by
          dsimp only [S₀]; rw [hIns]; simp [hSub0, hSubO 1 (by decide), hSubO 2 (by decide), hSubO 3 (by decide)]
        have hEq2 : S₀ (⟨insert 0 (dir1 3).1, card_insert_of_not_mem (dir1 3).2 h0not⟩, x) =
            if (x 0).val < R ∧ x 1 = 0 ∧ x 2 = 0 ∧ (x 3).val < T then 1 else 0 := by
          dsimp only [S₀]; rw [hIns]; simp
        rw [hEq1, hEq2]
        by_cases hc : x 1 = 0 ∧ x 2 = 0 ∧ (x 3).val < T
        · by_cases hz : x 0 = 0
          · have hM1 : (x 0 - 1).val = 2 * N - 1 := by
              simpa [hz] using zmod_neg_sub_val (N := N) (a := 0) (k := 1) (by omega) (by omega)
            rw [hM1, show (x 0).val = 0 by rw [hz]; exact ZMod.val_zero]
            simp [hc, hz, hRne.symm, show ¬ (2 * N - 1) < R by omega, show (0 : ℕ) < R by omega]
          · have hRiff : x 0 = (R : ZMod (2 * N)) ↔ (x 0).val = R :=
              ⟨fun h => by rw [h]; change ((R : ZMod (2 * N))).val = R; exact ZMod.val_natCast_of_lt (by omega),
               fun h => by rw [← h, ZMod.natCast_zmod_val]⟩
            rw [zmod_sub_one_val hz]
            rcases lt_trichotomy (x 0).val R with hlt | heq | hgt
            · simp [hc, hz, hlt, show (x 0).val - 1 < R by omega, show x 0 ≠ (R : ZMod (2 * N)) from mt hRiff.mp hlt.ne]
            · rw [heq]; simp [hc, hRiff.mpr heq, show R - 1 < R by omega]
            · simp [hc, hz, show ¬ (x 0).val < R by omega, show ¬ (x 0).val - 1 < R by omega,
                show x 0 ≠ (R : ZMod (2 * N)) from mt hRiff.mp hgt.ne']
        · rcases not_and_or.mp hc with h | h
          · simp [h]
          · rcases not_and_or.mp h with h | h <;> simp [h]
      · intro ν _ hne; exact hKillT ν (by fin_cases ν <;> first | exact absurd rfl hne | decide)
      · intro h; exact absurd (Finset.mem_univ 0) h
  have hAdjJ : sdAdj ℝ (isoL (2 * N)) 0 Jzm.1.ofLp = 0 := by
    change sdAdj ℝ (isoL (2 * N)) 0 (rectLoopCurrent (2 * N) R T) = 0
    rw [hJeqS]; exact sdAdj_comp_sdAdj ℝ S₀
  have hLapΦ : hodgeLap1 ℝ (isoL (2 * N)) Φ.1.ofLp = Jzm.1.ofLp :=
    congrArg (fun X : ZeroMean1 (isoL (2 * N)) => X.1.ofLp) hΦ
  have hLongZero : sd ℝ (isoL (2 * N)) 0 (sdAdj ℝ (isoL (2 * N)) 0 Φ.1.ofLp) = 0 := by
    have h1 : sdAdj ℝ (isoL (2 * N)) 0 (sd ℝ (isoL (2 * N)) 0 (sdAdj ℝ (isoL (2 * N)) 0 Φ.1.ofLp)) = 0 := by
      have h0 : sdAdj ℝ (isoL (2 * N)) 0 (hodgeLap1 ℝ (isoL (2 * N)) Φ.1.ofLp) = 0 := by rw [hLapΦ, hAdjJ]
      simp only [hodgeLap1, LinearMap.add_apply, LinearMap.comp_apply, map_add, sdAdj_comp_sdAdj, add_zero] at h0
      exact h0
    have hDot : cochainDot ℝ (sd ℝ (isoL (2 * N)) 0 (sdAdj ℝ (isoL (2 * N)) 0 Φ.1.ofLp))
        (sd ℝ (isoL (2 * N)) 0 (sdAdj ℝ (isoL (2 * N)) 0 Φ.1.ofLp)) = 0 := by
      rw [cochainDot_sd_eq_sdAdj, h1]; unfold cochainDot; simp
    ext e; have hSq := (Finset.sum_eq_zero_iff_of_nonneg fun c _ =>
      mul_self_nonneg (sd ℝ (isoL (2 * N)) 0 (sdAdj ℝ (isoL (2 * N)) 0 Φ.1.ofLp) c)).mp hDot e (Finset.mem_univ e)
    exact mul_self_eq_zero.mp hSq
  have hAdjB₀ : sdAdj ℝ (isoL (2 * N)) 1 B₀ = rectLoopCurrent (2 * N) R T := by
    change sdAdj ℝ (isoL (2 * N)) 1 (sd ℝ (isoL (2 * N)) 1 Φ.1.ofLp) = Jzm.1.ofLp
    rw [← hLapΦ]; simp only [hodgeLap1, LinearMap.add_apply, LinearMap.comp_apply, hLongZero, zero_add]
  have hNormB₀ : cochainDot ℝ B₀ B₀ ≤ (27 / 4 : ℝ) * (2 * (R : ℝ) + 2 * (T : ℝ)) := by
    have hEq : cochainDot ℝ B₀ B₀ = spinWaveGreenForm (isoL (2 * N)) Jzm := by
      rw [spinWaveGreenForm_eq_of_solve (isoL (2 * N)) hΦ, inner_zeroMean1_eq_cochainDot]
      change cochainDot ℝ (sd ℝ (isoL (2 * N)) 1 Φ.1.ofLp) (sd ℝ (isoL (2 * N)) 1 Φ.1.ofLp) =
        cochainDot ℝ Jzm.1.ofLp Φ.1.ofLp
      rw [cochainDot_sd_eq_sdAdj, show sdAdj ℝ (isoL (2 * N)) 1 (sd ℝ (isoL (2 * N)) 1 Φ.1.ofLp) = Jzm.1.ofLp from hAdjB₀]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hEq]
    exact (spinWave_rect_perimeter_law (2 * N) R T (by omega) hR (by omega) hT (by omega) zero_lt_one 1).1
  exact ⟨B₀, hAdjB₀, hNormB₀⟩

/-- **Position- and Volume-Uniform Free-Boundary Spin-Wave Perimeter Bound on `Λ_N`:**
For every `N ≥ 2` and every valid interior rectangular `R × T` Wilson loop at `x₀` in `Λ_N`,
there exists a real 2-cochain `B` on `Λ_N` with `d₁* B = J_{R×T}(x₀)` and `‖B‖₂² ≤ 108 (2 R + 2 T)`. -/
theorem exists_boxInteriorRect_spinWave_bound (N : ℕ) (x₀ : Fin 4 → ℕ) (R T : ℕ)
    (hN : 2 ≤ N) (hV : InteriorRectValid (isoL N) x₀ R T) :
    ∃ B : BCochain ℝ (isoL N) 2,
      bdAdj ℝ (isoL N) 1 B = (fun e => (boxInteriorRectLoopCurrent (isoL N) x₀ R T e : ℝ)) ∧
      bDot ℝ B B ≤ 108 * (2 * (R : ℝ) + 2 * (T : ℝ)) := by
  have : NeZero (2 * N) := ⟨by omega⟩
  rcases hV with ⟨hR, hRN, h1N, h2N, hT, hTN⟩
  dsimp only [isoL] at hRN h1N h2N hTN
  obtain ⟨B₀, hAdjB₀, hNormB₀⟩ := exists_torus_rect_B0 N R T hN hR (by omega) hT (by omega)
  let a : Vertex (isoL (2 * N)) := fun μ => ((x₀ μ : ℕ) : ZMod (2 * N))
  let B₁ : SCochain ℝ (isoL (2 * N)) 2 := translateCochain (2 * N) a B₀
  have hAdjB₁ : sdAdj ℝ (isoL (2 * N)) 1 B₁ = translateCochain (2 * N) a (rectLoopCurrent (2 * N) R T) := by
    rw [sdAdj_translateCochain, hAdjB₀]
  have hNormB₁ : cochainDot ℝ B₁ B₁ ≤ (27 / 4 : ℝ) * (2 * (R : ℝ) + 2 * (T : ℝ)) := by
    rwa [cochainDot_translateCochain]
  have hSubValLt : ∀ (v a₀ M : ℕ), v < N → a₀ + M < N →
      ((((v : ZMod (2 * N)) - (a₀ : ZMod (2 * N))).val < M) ↔ (a₀ ≤ v ∧ v < a₀ + M)) := fun v a₀ M hv haM => by
    by_cases hle : a₀ ≤ v
    · have hCast : ((v : ZMod (2 * N)) - (a₀ : ZMod (2 * N))) = (((v - a₀ : ℕ) : ZMod (2 * N))) := by
        rw [Nat.cast_sub hle]
      rw [hCast, ZMod.val_natCast_of_lt (by omega)]; omega
    · have hNat : (2 * N + v - a₀) + a₀ = 2 * N + v := by omega
      have hC : (((2 * N + v - a₀ + a₀ : ℕ) : ZMod (2 * N))) = ((v : ZMod (2 * N))) := by
        rw [hNat, Nat.cast_add, ZMod.natCast_self, zero_add]
      push_cast at hC
      have hCast : ((v : ZMod (2 * N)) - (a₀ : ZMod (2 * N))) = (((2 * N + v - a₀ : ℕ) : ZMod (2 * N))) := by
        linear_combination -hC
      rw [hCast, ZMod.val_natCast_of_lt (by omega)]; omega
  have hSubEq : ∀ (v a₀ k : ℕ), v < N → a₀ + k < N →
      (((v : ZMod (2 * N)) - (a₀ : ZMod (2 * N)) = (k : ZMod (2 * N))) ↔ v = a₀ + k) := fun v a₀ k hv haK => by
    constructor
    · intro h
      have h' : (v : ZMod (2 * N)) = ((a₀ + k : ℕ) : ZMod (2 * N)) := by push_cast; linear_combination h
      have hV' := congrArg ZMod.val h'
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hV'
    · intro h; rw [h, Nat.cast_add]; ring
  refine ⟨restrictBox2 N (fold2 N B₁), ?_, ?_⟩
  · ext e
    rw [bdAdj_restrict_fold2 N hN B₁ e]
    have hSumAdj : sdAdj ℝ (isoL (2 * N)) 1 (fold2 N B₁) (embBoxCell N e) =
        ∑ g : Fin 4 → Bool, reflectCochain N g (translateCochain (2 * N) a (rectLoopCurrent (2 * N) R T)) (embBoxCell N e) := by
      have hLin : fold2 N B₁ = ∑ g : Fin 4 → Bool, reflectCochain N g B₁ := by ext p; simp [fold2]
      rw [hLin, map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun g _ => by rw [sdAdj_reflectCochain, hAdjB₁]
    rw [hSumAdj, Finset.sum_eq_single (fun _ => false)]
    · have hId : reflectCochain N (fun _ => false) (translateCochain (2 * N) a (rectLoopCurrent (2 * N) R T)) (embBoxCell N e) =
          rectLoopCurrent (2 * N) R T ((embBoxCell N e).1, (embBoxCell N e).2 - a) := by
        unfold reflectCochain reflectSign reflectCell translateCochain; simp
      rw [hId, boxInteriorRectLoopCurrent_apply (isoL N) x₀ R T ⟨hR, hRN, h1N, h2N, hT, hTN⟩ e]
      unfold rectLoopCurrent embBoxCell
      have h0lt : (e.1.2 0).val < N := (e.1.2 0).isLt
      have h1lt : (e.1.2 1).val < N := (e.1.2 1).isLt
      have h2lt : (e.1.2 2).val < N := (e.1.2 2).isLt
      have h3lt : (e.1.2 3).val < N := (e.1.2 3).isLt
      have h0R : (((e.1.2 0).val : ZMod (2 * N)) - a 0).val < R ↔
          x₀ 0 ≤ (e.1.2 0).val ∧ (e.1.2 0).val < x₀ 0 + R := hSubValLt (e.1.2 0).val (x₀ 0) R h0lt hRN
      have h3T : (((e.1.2 3).val : ZMod (2 * N)) - a 3).val < T ↔
          x₀ 3 ≤ (e.1.2 3).val ∧ (e.1.2 3).val < x₀ 3 + T := hSubValLt (e.1.2 3).val (x₀ 3) T h3lt hTN
      have h10 : ((e.1.2 1).val : ZMod (2 * N)) - a 1 = 0 ↔ (e.1.2 1).val = x₀ 1 := by
        simpa [a] using hSubEq (e.1.2 1).val (x₀ 1) 0 h1lt (by omega)
      have h20 : ((e.1.2 2).val : ZMod (2 * N)) - a 2 = 0 ↔ (e.1.2 2).val = x₀ 2 := by
        simpa [a] using hSubEq (e.1.2 2).val (x₀ 2) 0 h2lt (by omega)
      have h30 : ((e.1.2 3).val : ZMod (2 * N)) - a 3 = 0 ↔ (e.1.2 3).val = x₀ 3 := by
        simpa [a] using hSubEq (e.1.2 3).val (x₀ 3) 0 h3lt (by omega)
      have h3EqT : ((e.1.2 3).val : ZMod (2 * N)) - a 3 = (T : ZMod (2 * N)) ↔ (e.1.2 3).val = x₀ 3 + T :=
        hSubEq (e.1.2 3).val (x₀ 3) T h3lt hTN
      have h00 : ((e.1.2 0).val : ZMod (2 * N)) - a 0 = 0 ↔ (e.1.2 0).val = x₀ 0 := by
        simpa [a] using hSubEq (e.1.2 0).val (x₀ 0) 0 h0lt (by omega)
      have h0EqR : ((e.1.2 0).val : ZMod (2 * N)) - a 0 = (R : ZMod (2 * N)) ↔ (e.1.2 0).val = x₀ 0 + R :=
        hSubEq (e.1.2 0).val (x₀ 0) R h0lt hRN
      simp only [Pi.sub_apply, h0R, h3T, h10, h20, h30, h3EqT, h00, h0EqR, and_assoc]
      split_ifs <;> norm_num
    · intro g _ hgNe
      obtain ⟨μ, hμg⟩ : ∃ μ : Fin 4, g μ = true := by
        by_contra h; push Not at h; exact hgNe (funext fun μ => Bool.eq_false_iff.mpr (h μ))
      unfold reflectCochain translateCochain; refine mul_eq_zero_of_right _ ?_
      have hGeN : N ≤ ((reflectCell N g (embBoxCell N e)).2 μ).val := by
        dsimp only [reflectCell, embBoxCell]; rw [if_pos hμg]
        by_cases hm : μ ∈ e.1.1.1
        · rw [if_pos hm]; have hValid : (e.1.2 μ).val + 1 < N := e.2 μ hm
          have h := zmod_neg_sub_val (N := N) (a := (e.1.2 μ).val) (k := 2) (by omega) (by omega)
          norm_num at h; change (-((e.1.2 μ).val : ZMod (2 * N)) - 2).val ≥ N; rw [h]; omega
        · rw [if_neg hm]; have hLt : (e.1.2 μ).val < N := (e.1.2 μ).isLt
          have h := zmod_neg_sub_val (N := N) (a := (e.1.2 μ).val) (k := 1) (by omega) (by omega)
          norm_num at h; change (-((e.1.2 μ).val : ZMod (2 * N)) - 1).val ≥ N; rw [h]; omega
      have hNotInRange : ∀ (k : ℕ), x₀ μ + k < N →
          ((reflectCell N g (embBoxCell N e)).2 μ - a μ) ≠ (k : ZMod (2 * N)) := fun k hk hEq => by
        have hEq' : (reflectCell N g (embBoxCell N e)).2 μ = ((x₀ μ + k : ℕ) : ZMod (2 * N)) := by
          dsimp only [a] at hEq; push_cast; linear_combination hEq
        have hV' := congrArg ZMod.val hEq'
        rw [ZMod.val_natCast_of_lt (by dsimp only [isoL]; omega)] at hV'; omega
      have hNotLt : ∀ (M : ℕ), x₀ μ + M < N →
          ¬ (((reflectCell N g (embBoxCell N e)).2 μ - a μ).val < M) := fun M hM hLt => by
        set k := ((reflectCell N g (embBoxCell N e)).2 μ - a μ).val
        have hk : (reflectCell N g (embBoxCell N e)).2 μ - a μ = (k : ZMod (2 * N)) :=
          (ZMod.natCast_zmod_val _).symm
        exact hNotInRange k (by omega) hk
      unfold rectLoopCurrent
      obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> simp
      · have hNot0 : (reflectCell N g (embBoxCell N e)).2 0 - a 0 ≠ 0 := by simpa using hNotInRange 0 (by omega)
        simp [Pi.sub_apply, hNot0, hNotInRange R hRN, hNotLt R hRN]
      · have hNot0 : (reflectCell N g (embBoxCell N e)).2 1 - a 1 ≠ 0 := by simpa using hNotInRange 0 (by omega)
        simp [Pi.sub_apply, hNot0]
      · have hNot0 : (reflectCell N g (embBoxCell N e)).2 2 - a 2 ≠ 0 := by simpa using hNotInRange 0 (by omega)
        simp [Pi.sub_apply, hNot0]
      · have hNot0 : (reflectCell N g (embBoxCell N e)).2 3 - a 3 ≠ 0 := by simpa using hNotInRange 0 (by omega)
        simp [Pi.sub_apply, hNot0, hNotInRange T hTN, hNotLt T hTN]
    · intro h; exact absurd (Finset.mem_univ _) h
  · calc bDot ℝ (restrictBox2 N (fold2 N B₁)) (restrictBox2 N (fold2 N B₁))
        ≤ 16 * cochainDot ℝ B₁ B₁ := bDot_restrict_fold2_le N hN B₁
      _ ≤ 16 * ((27 / 4 : ℝ) * (2 * (R : ℝ) + 2 * (T : ℝ))) :=
          mul_le_mul_of_nonneg_left hNormB₁ (by norm_num)
      _ = 108 * (2 * (R : ℝ) + 2 * (T : ℝ)) := by ring

/-- **Variational Corollary:** For ANY 1-cochain `A` on `Λ_N` solving `d₁* (d₁ A) = J_{R×T}(x₀)`,
the exact spin-wave energy `‖d₁ A‖₂²` is uniformly bounded by `108 (2 R + 2 T)`. -/
theorem boxSpinWaveEnergy_interiorRect_le (N : ℕ) (x₀ : Fin 4 → ℕ) (R T : ℕ)
    (hN : 2 ≤ N) (hV : InteriorRectValid (isoL N) x₀ R T)
    {A : BCochain ℝ (isoL N) 1}
    (hA : bdAdj ℝ (isoL N) 1 (bd ℝ (isoL N) 1 A) = (fun e => (boxInteriorRectLoopCurrent (isoL N) x₀ R T e : ℝ))) :
    bDot ℝ (bd ℝ (isoL N) 1 A) (bd ℝ (isoL N) 1 A) ≤ 108 * (2 * (R : ℝ) + 2 * (T : ℝ)) := by
  obtain ⟨B, hB, hBnorm⟩ := exists_boxInteriorRect_spinWave_bound N x₀ R T hN hV
  have hDiffAdj : bdAdj ℝ (isoL N) 1 (B - bd ℝ (isoL N) 1 A) = 0 := by rw [map_sub, hB, hA, sub_self]
  have hOrth : bDot ℝ (bd ℝ (isoL N) 1 A) (B - bd ℝ (isoL N) 1 A) = 0 := by
    rw [bDot_bd_eq_bdAdj, hDiffAdj]; unfold bDot; simp
  have hPyth : bDot ℝ B B = bDot ℝ (bd ℝ (isoL N) 1 A) (bd ℝ (isoL N) 1 A) +
      bDot ℝ (B - bd ℝ (isoL N) 1 A) (B - bd ℝ (isoL N) 1 A) := by
    conv_lhs => rw [show B = bd ℝ (isoL N) 1 A + (B - bd ℝ (isoL N) 1 A) by abel]
    rw [bDot_add_left, bDot_add_right, bDot_add_right, hOrth,
      bDot_comm ℝ (B - bd ℝ (isoL N) 1 A) (bd ℝ (isoL N) 1 A), hOrth]; ring
  linarith [bDot_nonneg (B - bd ℝ (isoL N) 1 A)]

end InteriorSpinWave

/-! ### 3. Position- and Volume-Uniform Large-`β` Perimeter Law on `Λ_N` -/

section InteriorPerimeterLaw

/-- **Position- and Volume-Uniform Large-`β` Interior Perimeter Law on `Λ_N`:**
For every universal `β ≥ 170`, every integer charge `q : ℤ`, every box size `N ≥ 2`, and every
valid interior rectangular `R × T` Wilson loop anchored at `x₀` in `Λ_N`,
`Real.exp (-((1 / (2 * β) + 1) * q² * 108 * (2 R + 2 T))) ≤ Re⟨W_{q, R×T}(x₀)⟩_{Λ_N, β} ≤ 1`. -/
theorem boxVillain_interiorRect_perimeter_law {β : ℝ} (hβ : 170 ≤ β) (q : ℤ)
    (N : ℕ) (x₀ : Fin 4 → ℕ) (R T : ℕ) (hN : 2 ≤ N) (hV : InteriorRectValid (isoL N) x₀ R T) :
    Real.exp (-((1 / (2 * β) + 1) * (q : ℝ) ^ 2 * 108 * (2 * (R : ℝ) + 2 * (T : ℝ)))) ≤
      (boxVillainWilsonExpect (isoL N) β q (boxInteriorRectLoopCurrent (isoL N) x₀ R T)).re ∧
    (boxVillainWilsonExpect (isoL N) β q (boxInteriorRectLoopCurrent (isoL N) x₀ R T)).re ≤ 1 := by
  have : NeZero N := ⟨by omega⟩
  have hβPos : 0 < β := by linarith
  refine ⟨?_, boxVillainWilsonExpect_re_le_one (isoL N) hβPos q (boxInteriorRectLoopCurrent (isoL N) x₀ R T)⟩
  let S := boxInteriorRectSurface (isoL N) x₀ R T
  have hB : bDot ℝ (spinWaveField2 (isoL N) (fun p => (S p : ℝ)))
      (spinWaveField2 (isoL N) (fun p => (S p : ℝ))) ≤ 108 * (2 * (R : ℝ) + 2 * (T : ℝ)) := by
    let SR : BCochain ℝ (isoL N) 2 := fun p => (S p : ℝ)
    let rhs : Free1 (isoL N) := ⟨WithLp.toLp 2 (fun e => if isTreeEdge e then 0 else bdAdj ℝ (isoL N) 1 SR e),
      fun e he => by simp [he]⟩
    let A := (symmPosDefInv (freeOp1_isSymmetric (isoL N)) (fun _ h => freeOp1_posDef (isoL N) h) rhs).1.ofLp
    have hEqB : spinWaveField2 (isoL N) SR = bd ℝ (isoL N) 1 A := rfl
    have hSolve : bdAdj ℝ (isoL N) 1 (bd ℝ (isoL N) 1 A) =
        (fun e => (boxInteriorRectLoopCurrent (isoL N) x₀ R T e : ℝ)) := by
      rw [← hEqB, bdAdj_spinWaveField2 (isoL N) SR]
      ext e; simp only [boxInteriorRectLoopCurrent, S, SR, bdAdj, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_sum]
      refine Finset.sum_congr rfl fun ν _ => ?_; split_ifs <;> push_cast <;> ring
    rw [hEqB]; exact boxSpinWaveEnergy_interiorRect_le N x₀ R T hN hV hSolve
  have hLo := boxVillain_coulomb_lower_bound hN hβ q S
  refine le_trans (Real.exp_le_exp.mpr ?_) hLo
  have hCoeff : 0 ≤ (1 / (2 * β) + 1) * (q : ℝ) ^ 2 := by positivity
  nlinarith

end InteriorPerimeterLaw

end
end SymmetryPhysics.LatticeGauge.U1Deconfinement
