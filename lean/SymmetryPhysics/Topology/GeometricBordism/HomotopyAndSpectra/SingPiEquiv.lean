/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SingKanComplex

/-!
# Isomorphism Between Simplicial and Topological Homotopy Groups of Singular Sets

Establishes the natural group isomorphism between the Kan-complex homotopy groups of the
singular simplicial set `TopCat.toSSet.obj (TopCat.of X)` and the topological homotopy groups
`HomotopyGroup.Pi (m + 1) X x₀` / `PointedHomotopyGroup (m + 1) X x₀`:

1. `mulCubeH`: explicit continuous homotopy `I^{m+1} × I → Δ^{m+2}` comparing Kan horn
   multiplication (`PtSimplex.MulStruct`) with cube concatenation (`GenLoop.transAt 0`).
2. `singPtSimplexToGenLoop` and `genLoopToSingPtSimplex`: mutually inverse bijections between
   pointed singular simplices and generalized loops via recursive stick-breaking.
3. `singPiMulEquiv`, `singPiAddEquiv`, and `singPiAddEquiv_natural`: natural multiplicative and
   additive group isomorphisms `kanPi (Sing X) x₀ (m + 1) ≃* π_{m+1} X x₀` and
   `Additive (kanPi (Sing X) x₀ (m + 1)) ≃+ PointedHomotopyGroup (m + 1) X x₀`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial Set Filter Topology
open scoped unitInterval Topology Topology.Homotopy BigOperators
open SymmetryPhysics.Topology.GeometricBordism.KanHomotopy
open SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups

namespace SymmetryPhysics.Topology.GeometricBordism.SingKan

/-! ### 1. Explicit Cube Homotopy for `PtSimplex.MulStruct` -/

section MulCubeHomotopy

private lemma stdSimplex_map_succ_succAbove_zero {k : ℕ} (j : Fin (k + 2))
    (z : stdSimplex ℝ (Fin (k + 2))) : (stdSimplex.map j.succ.succAbove z).1 0 = z.1 0 := by
  have h : (0 : Fin (k + 3)) = j.succ.succAbove 0 := by simp [Fin.succAbove]
  rw [h, stdSimplex_map_succAbove_succAbove]

private lemma stdSimplex_map_succ_succAbove_scaled {k : ℕ} (j : Fin (k + 2))
    (z : stdSimplex ℝ (Fin (k + 2))) (w : stdSimplex ℝ (Fin (k + 1))) (c : ℝ)
    (hzw : ∀ a : Fin (k + 1), z.1 a.succ = c * w.1 a) (r : Fin (k + 2)) :
    (stdSimplex.map j.succ.succAbove z).1 r.succ = c * (stdSimplex.map j.succAbove w).1 r := by
  by_cases hr : r = j
  · subst hr; rw [stdSimplex_map_succAbove_self, stdSimplex_map_succAbove_self, mul_zero]
  · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hr
    rw [show (j.succAbove a).succ = j.succ.succAbove a.succ by simp [Fin.succ_succAbove_succ],
      stdSimplex_map_succAbove_succAbove, stdSimplex_map_succAbove_succAbove, hzw a]

/-- Base-case `m = 0` homotopy `I^1 × I → Δ^2` from `δ_1 ∘ Φ_1` (`τ = 0`) to the
concatenation `δ_0 ∘ Φ_1(2s)` / `δ_2 ∘ Φ_1(2s - 1)` (`τ = 1`). -/
def mulCubeH0 : C((I^(Fin 1)) × I, stdSimplex ℝ (Fin 3)) :=
  let v0 : (I^(Fin 1)) × I → Fin 3 → ℝ := fun p => ![(p.1 0 : ℝ), 0, 1 - (p.1 0 : ℝ)]
  let v1 : (I^(Fin 1)) × I → Fin 3 → ℝ := fun p =>
    ![max 0 (2 * (p.1 0 : ℝ) - 1), min (2 * (p.1 0 : ℝ)) (2 - 2 * (p.1 0 : ℝ)), max 0 (1 - 2 * (p.1 0 : ℝ))]
  ⟨fun p => ⟨fun j => (1 - (p.2 : ℝ)) * v0 p j + (p.2 : ℝ) * v1 p j,
     fun j => add_nonneg (mul_nonneg (sub_nonneg.mpr p.2.2.2) (by
         have := (p.1 0).2.1; have := (p.1 0).2.2; fin_cases j <;> dsimp [v0] <;> linarith))
       (mul_nonneg p.2.2.1 (by
         have := (p.1 0).2.1; have := (p.1 0).2.2
         fin_cases j <;> dsimp [v1] <;> [exact le_max_left _ _; exact le_min (by linarith) (by linarith); exact le_max_left _ _])),
     by
       rw [Fin.sum_univ_three]
       have hv1sum : v1 p 0 + v1 p 1 + v1 p 2 = 1 := by
         dsimp [v1]; by_cases h : (p.1 0 : ℝ) ≤ 1 / 2
         · rw [max_eq_left (by linarith), min_eq_left (by linarith), max_eq_right (by linarith)]; ring
         · rw [max_eq_right (by linarith), min_eq_right (by linarith), max_eq_left (by linarith)]; ring
       have hv0sum : v0 p 0 + v0 p 1 + v0 p 2 = 1 := by dsimp [v0]; ring
       linear_combination (1 - (p.2 : ℝ)) * hv0sum + (p.2 : ℝ) * hv1sum⟩,
   Continuous.subtype_mk (continuous_pi fun j => by
     have ht : Continuous (fun p : (I^(Fin 1)) × I => (p.1 0 : ℝ)) :=
       continuous_subtype_val.comp ((continuous_apply 0).comp continuous_fst)
     have hτ : Continuous (fun p : (I^(Fin 1)) × I => (p.2 : ℝ)) := continuous_subtype_val.comp continuous_snd
     refine ((continuous_const.sub hτ).mul ?_).add (hτ.mul ?_)
     · fin_cases j <;> dsimp [v0] <;> [exact ht; exact continuous_const; exact continuous_const.sub ht]
     · fin_cases j <;> dsimp [v1]
       · exact continuous_const.max ((continuous_const.mul ht).sub continuous_const)
       · exact (continuous_const.mul ht).min (continuous_const.sub (continuous_const.mul ht))
       · exact continuous_const.max (continuous_const.sub (continuous_const.mul ht))) _⟩

/-- Recursive cube homotopy `I^{m+1} × I → Δ^{m+2}` comparing `PtSimplex.MulStruct` at `Fin.last m`
with `GenLoop.transAt 0`. -/
def mulCubeH (m : ℕ) : C((I^(Fin (m + 1))) × I, stdSimplex ℝ (Fin (m + 3))) :=
  match m with
  | 0 => mulCubeH0
  | m + 1 =>
    ⟨fun p =>
      let u : ℝ := p.1 (Fin.last (m + 1))
      let rest := mulCubeH m (fun i : Fin (m + 1) => p.1 i.castSucc, p.2)
      ⟨Fin.cases u (fun a => (1 - u) * rest.1 a),
       fun r => Fin.cases (p.1 (Fin.last (m + 1))).2.1
         (fun a => mul_nonneg (sub_nonneg.mpr (p.1 (Fin.last (m + 1))).2.2) (rest.2.1 a)) r,
       by rw [Fin.sum_univ_succ]; simp only [Fin.cases_zero, Fin.cases_succ, ← Finset.mul_sum, rest.2.2, mul_one]; ring⟩,
     Continuous.subtype_mk (continuous_pi fun r => by
       refine Fin.cases ?_ (fun a => ?_) r
       · simp only [Fin.cases_zero]
         exact continuous_subtype_val.comp ((continuous_apply (Fin.last (m + 1))).comp continuous_fst)
       · simp only [Fin.cases_succ]
         exact (continuous_const.sub (continuous_subtype_val.comp
             ((continuous_apply (Fin.last (m + 1))).comp continuous_fst))).mul
           (((continuous_apply a).comp continuous_subtype_val).comp
             ((mulCubeH m).continuous.comp
               ((continuous_pi fun i : Fin (m + 1) => (continuous_apply i.castSucc).comp continuous_fst).prodMk
                 continuous_snd)))) _⟩

lemma mulCubeH_zero {m : ℕ} (s : I^(Fin (m + 1))) :
    mulCubeH m (s, 0) = stdSimplex.map (Fin.last m).succ.castSucc.succAbove (stickBreak (m + 1) s) := by
  induction m with
  | zero =>
    apply Subtype.ext; funext r; fin_cases r <;> dsimp only
    · rw [show (⟨0, by decide⟩ : Fin 3) = (Fin.last 0).succ.castSucc.succAbove 0 from by decide, stdSimplex_map_succAbove_succAbove]
      simp [mulCubeH, mulCubeH0, stickBreak]
    · rw [show (⟨1, by decide⟩ : Fin 3) = (Fin.last 0).succ.castSucc from by decide, stdSimplex_map_succAbove_self]
      simp [mulCubeH, mulCubeH0]
    · rw [show (⟨2, by decide⟩ : Fin 3) = (Fin.last 0).succ.castSucc.succAbove 1 from by decide, stdSimplex_map_succAbove_succAbove]
      simp [mulCubeH, mulCubeH0, stickBreak]; rfl
  | succ m ih =>
    apply Subtype.ext; funext r
    rw [show (Fin.last (m + 1)).succ.castSucc = (Fin.last m).succ.castSucc.succ from Fin.ext (by simp [Fin.last])]
    refine Fin.cases (by rw [stdSimplex_map_succ_succAbove_zero]; rfl) (fun a => ?_) r
    rw [stdSimplex_map_succ_succAbove_scaled _ _ (stickBreak (m + 1) (fun i => s i.castSucc))
      (1 - (s (Fin.last (m + 1)) : ℝ)) (fun b => stickBreak_succ_succ s b)]
    exact congrArg (fun x => (1 - (s (Fin.last (m + 1)) : ℝ)) * x.1 a) (ih (fun i => s i.castSucc))

private lemma mulCubeH_succ_update {m : ℕ} (j : Fin (m + 3)) (s : I^(Fin (m + 2))) (v : I)
    (ih : mulCubeH m (fun i => s i.castSucc, 1) =
      stdSimplex.map j.succAbove (stickBreak (m + 1) (Function.update (fun i => s i.castSucc) 0 v))) :
    mulCubeH (m + 1) (s, 1) = stdSimplex.map j.succ.succAbove (stickBreak (m + 2) (Function.update s 0 v)) := by
  have hlast : Function.update s 0 v (Fin.last (m + 1)) = s (Fin.last (m + 1)) := by
    simp [Function.update, show Fin.last (m + 1) ≠ (0 : Fin (m + 2)) from fun h => by have := congrArg Fin.val h; simp at this]
  have hrest : (fun i : Fin (m + 1) => Function.update s 0 v i.castSucc) =
      Function.update (fun i : Fin (m + 1) => s i.castSucc) 0 v := funext fun i => by
    by_cases hi : i = 0
    · subst hi; simp
    · simp [hi, show i.castSucc ≠ (0 : Fin (m + 2)) from fun h => hi (Fin.castSucc_injective _ h)]
  apply Subtype.ext; funext r
  refine Fin.cases (by rw [stdSimplex_map_succ_succAbove_zero, stickBreak_succ_zero, hlast]; rfl) (fun a => ?_) r
  rw [stdSimplex_map_succ_succAbove_scaled _ _ (stickBreak (m + 1) (fun i => Function.update s 0 v i.castSucc))
    (1 - (s (Fin.last (m + 1)) : ℝ)) (fun b => by rw [stickBreak_succ_succ, hlast]), hrest]
  exact congrArg (fun x => (1 - (s (Fin.last (m + 1)) : ℝ)) * x.1 a) ih

lemma mulCubeH_one_le {m : ℕ} (s : I^(Fin (m + 1))) (hs : (s 0 : ℝ) ≤ 1 / 2) :
    mulCubeH m (s, 1) = stdSimplex.map (Fin.last m).castSucc.castSucc.succAbove
      (stickBreak (m + 1) (Function.update s 0 (Set.projIcc 0 1 zero_le_one (2 * (s 0 : ℝ))))) := by
  have hproj : (Set.projIcc 0 1 zero_le_one (2 * (s 0 : ℝ)) : ℝ) = 2 * (s 0 : ℝ) :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (⟨by linarith [(s 0).2.1], by linarith⟩ : 2 * (s 0 : ℝ) ∈ I))
  induction m with
  | zero =>
    apply Subtype.ext; funext r; fin_cases r <;> dsimp only
    · rw [show (⟨0, by decide⟩ : Fin 3) = (Fin.last 0).castSucc.castSucc from by decide, stdSimplex_map_succAbove_self]
      change (1 - (1 : ℝ)) * _ + 1 * max 0 (2 * (s 0 : ℝ) - 1) = 0; rw [max_eq_left (by linarith)]; ring
    · rw [show (⟨1, by decide⟩ : Fin 3) = (Fin.last 0).castSucc.castSucc.succAbove 0 from by decide, stdSimplex_map_succAbove_succAbove]
      change (1 - (1 : ℝ)) * 0 + 1 * min (2 * (s 0 : ℝ)) (2 - 2 * (s 0 : ℝ)) = (Function.update s 0 _ 0 : ℝ)
      rw [Function.update_self, hproj, min_eq_left (by linarith)]; ring
    · rw [show (⟨2, by decide⟩ : Fin 3) = (Fin.last 0).castSucc.castSucc.succAbove 1 from by decide, stdSimplex_map_succAbove_succAbove]
      change (1 - (1 : ℝ)) * (1 - (s 0 : ℝ)) + 1 * max 0 (1 - 2 * (s 0 : ℝ)) = (1 - (Function.update s 0 _ 0 : ℝ)) * 1
      rw [Function.update_self, hproj, max_eq_right (by linarith)]; ring
  | succ m ih =>
    rw [show (Fin.last (m + 1)).castSucc.castSucc = (Fin.last m).castSucc.castSucc.succ from Fin.ext (by simp [Fin.last])]
    exact mulCubeH_succ_update _ s _ (ih (fun i => s i.castSucc) hs hproj)

lemma mulCubeH_one_ge {m : ℕ} (s : I^(Fin (m + 1))) (hs : 1 / 2 ≤ (s 0 : ℝ)) :
    mulCubeH m (s, 1) = stdSimplex.map (Fin.last m).succ.succ.succAbove
      (stickBreak (m + 1) (Function.update s 0 (Set.projIcc 0 1 zero_le_one (2 * (s 0 : ℝ) - 1)))) := by
  have hproj : (Set.projIcc 0 1 zero_le_one (2 * (s 0 : ℝ) - 1) : ℝ) = 2 * (s 0 : ℝ) - 1 :=
    congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (⟨by linarith, by linarith [(s 0).2.2]⟩ : 2 * (s 0 : ℝ) - 1 ∈ I))
  induction m with
  | zero =>
    apply Subtype.ext; funext r; fin_cases r <;> dsimp only
    · rw [show (⟨0, by decide⟩ : Fin 3) = (Fin.last 0).succ.succ.succAbove 0 from by decide, stdSimplex_map_succAbove_succAbove]
      change (1 - (1 : ℝ)) * _ + 1 * max 0 (2 * (s 0 : ℝ) - 1) = (Function.update s 0 _ 0 : ℝ)
      rw [Function.update_self, hproj, max_eq_right (by linarith)]; ring
    · rw [show (⟨1, by decide⟩ : Fin 3) = (Fin.last 0).succ.succ.succAbove 1 from by decide, stdSimplex_map_succAbove_succAbove]
      change (1 - (1 : ℝ)) * 0 + 1 * min (2 * (s 0 : ℝ)) (2 - 2 * (s 0 : ℝ)) = (1 - (Function.update s 0 _ 0 : ℝ)) * 1
      rw [Function.update_self, hproj, min_eq_right (by linarith)]; ring
    · rw [show (⟨2, by decide⟩ : Fin 3) = (Fin.last 0).succ.succ from by decide, stdSimplex_map_succAbove_self]
      change (1 - (1 : ℝ)) * (1 - (s 0 : ℝ)) + 1 * max 0 (1 - 2 * (s 0 : ℝ)) = 0; rw [max_eq_left (by linarith)]; ring
  | succ m ih =>
    rw [show (Fin.last (m + 1)).succ.succ = (Fin.last m).succ.succ.succ from Fin.ext (by simp [Fin.last])]
    exact mulCubeH_succ_update _ s _ (ih (fun i => s i.castSucc) hs hproj)

lemma mulCubeH_boundary {m : ℕ} (s : I^(Fin (m + 1))) (hs : s ∈ Cube.boundary (Fin (m + 1))) (τ : I) :
    (∃ j : Fin (m + 3), j.1 < m ∧ (mulCubeH m (s, τ)).1 j = 0) ∨
      (∃ j₁ j₂ : Fin (m + 3), j₁ ≠ j₂ ∧ (mulCubeH m (s, τ)).1 j₁ = 0 ∧ (mulCubeH m (s, τ)).1 j₂ = 0) := by
  induction m with
  | zero =>
    right; rcases hs with ⟨i, hi⟩; have hi0 : i = 0 := Fin.ext (by omega); subst hi0
    rcases hi.imp (congrArg Subtype.val) (congrArg Subtype.val) with h0 | h1
    · refine ⟨0, 1, by decide,
        by change (1 - (τ : ℝ)) * (s 0 : ℝ) + (τ : ℝ) * max 0 (2 * (s 0 : ℝ) - 1) = 0; rw [h0]; norm_num,
        by change (1 - (τ : ℝ)) * 0 + (τ : ℝ) * min (2 * (s 0 : ℝ)) (2 - 2 * (s 0 : ℝ)) = 0; rw [h0]; norm_num⟩
    · refine ⟨1, 2, by decide,
        by change (1 - (τ : ℝ)) * 0 + (τ : ℝ) * min (2 * (s 0 : ℝ)) (2 - 2 * (s 0 : ℝ)) = 0; rw [h1]; norm_num,
        by change (1 - (τ : ℝ)) * (1 - (s 0 : ℝ)) + (τ : ℝ) * max 0 (1 - 2 * (s 0 : ℝ)) = 0; rw [h1]; norm_num⟩
  | succ m ih =>
    rcases hs with ⟨r, hr⟩
    refine Fin.lastCases (fun hlast => ?_) (fun i hi => ?_) r hr
    · rcases hlast with h0 | h1
      · left; exact ⟨0, Nat.succ_pos m, by change (s (Fin.last (m + 1)) : ℝ) = 0; simp [h0]⟩
      · right; refine ⟨(0 : Fin (m + 3)).succ, (1 : Fin (m + 3)).succ, fun h => by
            have := congrArg Fin.val (Fin.succ_injective _ h); simp [Nat.mod_eq_of_lt (show 1 < m + 3 by omega)] at this,
          by change (1 - (s (Fin.last (m + 1)) : ℝ)) * _ = 0; simp [h1],
          by change (1 - (s (Fin.last (m + 1)) : ℝ)) * _ = 0; simp [h1]⟩
    · rcases ih (fun j => s j.castSucc) ⟨i, hi⟩ with ⟨j, hjlt, hj0⟩ | ⟨j₁, j₂, hne, h1, h2⟩
      · left; exact ⟨j.succ, Nat.succ_lt_succ hjlt, by
          change (1 - (s (Fin.last (m + 1)) : ℝ)) * (mulCubeH m (fun j => s j.castSucc, τ)).1 j = 0; rw [hj0, mul_zero]⟩
      · right; refine ⟨j₁.succ, j₂.succ, fun h => hne (Fin.succ_injective _ h),
          by change (1 - (s (Fin.last (m + 1)) : ℝ)) * (mulCubeH m (fun j => s j.castSucc, τ)).1 j₁ = 0; rw [h1, mul_zero],
          by change (1 - (s (Fin.last (m + 1)) : ℝ)) * (mulCubeH m (fun j => s j.castSucc, τ)).1 j₂ = 0; rw [h2, mul_zero]⟩

end MulCubeHomotopy

/-! ### 2. Bijection Between Singular Pointed Simplices and Generalized Loops -/

section SingPiBijection

variable {X : Type} [TopologicalSpace X] {x₀ : X}

/-- Underlying continuous map `Δ^{m+1} → X` of a pointed singular `(m + 1)`-simplex. -/
def ptSimplexTop {m : ℕ}
    (f : (TopCat.toSSet.obj (TopCat.of X)).PtSimplex (m + 1) (TopCat.toSSetObj₀Equiv.symm x₀)) :
    C(stdSimplex ℝ (Fin (m + 2)), X) :=
  TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋m + 1⦌) (SSet.yonedaEquiv f.map)

private lemma toSSetObjEquiv_δ_comp {d : ℕ} (j : Fin (d + 2))
    (g : Δ[d + 1] ⟶ TopCat.toSSet.obj (TopCat.of X)) (z : stdSimplex ℝ (Fin (d + 1))) :
    TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋d + 1⦌) (SSet.yonedaEquiv g) (stdSimplex.map j.succAbove z) =
      TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋d⦌) (SSet.yonedaEquiv (SSet.stdSimplex.δ j ≫ g)) z := by
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, TopCat.toSSetObjEquiv_δ_apply]

private lemma toSSetObjEquiv_const_apply {d : ℕ} (z : stdSimplex ℝ (Fin (d + 1))) :
    TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋d⦌)
      (SSet.yonedaEquiv (SSet.const (TopCat.toSSetObj₀Equiv.symm x₀) : Δ[d] ⟶ TopCat.toSSet.obj (TopCat.of X))) z =
      x₀ := by
  have h1 : SSet.yonedaEquiv (SSet.const (TopCat.toSSetObj₀Equiv.symm x₀) : Δ[d] ⟶ TopCat.toSSet.obj (TopCat.of X)) =
      (TopCat.toSSet.obj (TopCat.of X)).map (⦋d⦌.const ⦋0⦌ 0).op (TopCat.toSSetObj₀Equiv.symm x₀) := rfl
  rw [h1, TopCat.toSSetObjEquiv_naturality_apply]
  have hv : stdSimplex.map (⇑(ConcreteCategory.hom (⦋d⦌.const ⦋0⦌ 0))) z = stdSimplex.vertex (0 : Fin 1) := by
    apply Subtype.ext; funext i; fin_cases i
    have hsum := (stdSimplex.map (⇑(ConcreteCategory.hom (⦋d⦌.const ⦋0⦌ 0))) z).2.2
    rw [Fin.sum_univ_one] at hsum; exact hsum.trans (by simp)
  rw [hv]; exact (TopCat.toSSetObj₀Equiv (X := TopCat.of X)).apply_symm_apply x₀

lemma ptSimplexTop_boundary {m : ℕ}
    (f : (TopCat.toSSet.obj (TopCat.of X)).PtSimplex (m + 1) (TopCat.toSSetObj₀Equiv.symm x₀))
    (t : stdSimplex ℝ (Fin (m + 2))) (ht : t ∉ simplexInterior (m + 1)) : ptSimplexTop f t = x₀ := by
  have hex : ∃ j : Fin (m + 2), t.1 j = 0 := by
    by_contra hall; push Not at hall; exact ht fun j => lt_of_le_of_ne (t.2.1 j) (Ne.symm (hall j))
  obtain ⟨j, hj⟩ := hex
  rw [← map_succAbove_dropZeroCoord j t hj, ptSimplexTop, toSSetObjEquiv_δ_comp, SSet.PtSimplex.δ_map,
    toSSetObjEquiv_const_apply]

/-- Convert a pointed singular `(m + 1)`-simplex to a generalized loop in `Ω^(Fin (m + 1)) X x₀`. -/
def singPtSimplexToGenLoop {m : ℕ}
    (f : (TopCat.toSSet.obj (TopCat.of X)).PtSimplex (m + 1) (TopCat.toSSetObj₀Equiv.symm x₀)) : Ω^ (Fin (m + 1)) X x₀ :=
  ⟨(ptSimplexTop f).comp (stickBreak (m + 1)), fun s hs =>
    ptSimplexTop_boundary f (stickBreak (m + 1) s) (stickBreak_mem_boundary_of_cubeBoundary s hs)⟩

/-- Convert a generalized loop in `Ω^(Fin (m + 1)) X x₀` to a pointed singular `(m + 1)`-simplex. -/
def genLoopToSingPtSimplex {m : ℕ} (p : Ω^ (Fin (m + 1)) X x₀) :
    (TopCat.toSSet.obj (TopCat.of X)).PtSimplex (m + 1) (TopCat.toSSetObj₀Equiv.symm x₀) :=
  ptSimplexOfFaces (SSet.yonedaEquiv.symm ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋m + 1⦌)).symm (stickBreakLift p)))
    fun j => by
      apply SSet.yonedaEquiv.injective; apply (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋m⦌)).injective
      ext z; rw [← toSSetObjEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, toSSetObjEquiv_const_apply]
      exact stickBreakLift_boundary p _ fun hint => lt_irrefl 0 (by simpa [stdSimplex_map_succAbove_self j z] using hint j)

lemma ptSimplexTop_genLoopToSingPtSimplex {m : ℕ} (p : Ω^ (Fin (m + 1)) X x₀) :
    ptSimplexTop (genLoopToSingPtSimplex p) = stickBreakLift p := by
  dsimp only [ptSimplexTop, genLoopToSingPtSimplex, ptSimplexOfFaces]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

lemma singPtSimplexToGenLoop_genLoopToSingPtSimplex {m : ℕ} (p : Ω^ (Fin (m + 1)) X x₀) :
    singPtSimplexToGenLoop (genLoopToSingPtSimplex p) = p := by
  ext s; change ptSimplexTop (genLoopToSingPtSimplex p) (stickBreak (m + 1) s) = p s
  rw [ptSimplexTop_genLoopToSingPtSimplex, stickBreakLift_comp_stickBreak]

lemma genLoopToSingPtSimplex_singPtSimplexToGenLoop {m : ℕ}
    (f : (TopCat.toSSet.obj (TopCat.of X)).PtSimplex (m + 1) (TopCat.toSSetObj₀Equiv.symm x₀)) :
    genLoopToSingPtSimplex (singPtSimplexToGenLoop f) = f := by
  apply SSet.RelativeMorphism.ext; apply SSet.yonedaEquiv.injective; apply (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋m + 1⦌)).injective
  change ptSimplexTop (genLoopToSingPtSimplex (singPtSimplexToGenLoop f)) = ptSimplexTop f
  rw [ptSimplexTop_genLoopToSingPtSimplex]; ext t
  by_cases ht : t ∈ simplexInterior (m + 1)
  · have h1 := stickBreakLift_comp_stickBreak (singPtSimplexToGenLoop f) (stickBreakInv (m + 1) ⟨t, ht⟩)
    rw [stickBreak_inv_right ⟨t, ht⟩] at h1; exact h1.trans (congrArg (ptSimplexTop f) (stickBreak_inv_right ⟨t, ht⟩))
  · exact (stickBreakLift_boundary _ t ht).trans (ptSimplexTop_boundary f t ht).symm

private lemma succAbove_castSucc_i {m : ℕ} (i : Fin (m + 1)) :
    (Fin.last (m + 1)).castSucc.succAbove i.castSucc = i.castSucc.castSucc :=
  Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr i.castSucc_lt_last)

private lemma succAbove_succ_i {m : ℕ} (i : Fin (m + 1)) :
    (Fin.last (m + 1)).succ.succAbove i.castSucc = i.castSucc.castSucc :=
  Fin.succAbove_of_castSucc_lt _ _ (lt_trans (Fin.castSucc_lt_castSucc_iff.mpr i.castSucc_lt_last) Fin.castSucc_lt_succ)

private lemma succAbove_castSucc_last (m : ℕ) :
    (Fin.last (m + 1)).castSucc.succAbove (Fin.last (m + 1)) = Fin.last (m + 2) :=
  Fin.ext (by simp [Fin.succAbove, Fin.last])

private lemma succAbove_succ_last (m : ℕ) :
    (Fin.last (m + 1)).succ.succAbove (Fin.last (m + 1)) = (Fin.last (m + 1)).castSucc :=
  Fin.succAbove_of_castSucc_lt _ _ Fin.castSucc_lt_succ

/-- Explicit homotopy `I × Δ^{m+1} → Δ^{m+2}` sending `τ = 0` to `δ_{m+1}` and `τ = 1` to `δ_{m+2}`. -/
private def relSimplexHomotopy (m : ℕ) : C(I × stdSimplex ℝ (Fin (m + 2)), stdSimplex ℝ (Fin (m + 3))) :=
  ⟨fun q => ⟨Fin.lastCases ((1 - (q.1 : ℝ)) * q.2.1 (Fin.last (m + 1)))
      (Fin.lastCases ((q.1 : ℝ) * q.2.1 (Fin.last (m + 1))) (fun i : Fin (m + 1) => q.2.1 i.castSucc)),
     fun r => by
       refine Fin.lastCases ?_ (fun r' => Fin.lastCases ?_ (fun i => ?_) r') r
       · simp only [Fin.lastCases_last]; exact mul_nonneg (sub_nonneg.mpr q.1.2.2) (q.2.2.1 _)
       · simp only [Fin.lastCases_castSucc, Fin.lastCases_last]; exact mul_nonneg q.1.2.1 (q.2.2.1 _)
       · simp only [Fin.lastCases_castSucc]; exact q.2.2.1 i.castSucc,
     by rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]; simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        have hsum := q.2.2.2; rw [Fin.sum_univ_castSucc] at hsum; linarith⟩,
   Continuous.subtype_mk (continuous_pi fun r => by
     refine Fin.lastCases ?_ (fun r' => Fin.lastCases ?_ (fun i => ?_) r') r
     · simp only [Fin.lastCases_last]
       exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
         (((continuous_apply (Fin.last (m + 1))).comp continuous_subtype_val).comp continuous_snd)
     · simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
       exact (continuous_subtype_val.comp continuous_fst).mul
         (((continuous_apply (Fin.last (m + 1))).comp continuous_subtype_val).comp continuous_snd)
     · simp only [Fin.lastCases_castSucc]
       exact ((continuous_apply i.castSucc).comp continuous_subtype_val).comp continuous_snd) _⟩

private lemma relSimplexHomotopy_zero {m : ℕ} (t : stdSimplex ℝ (Fin (m + 2))) :
    relSimplexHomotopy m (0, t) = stdSimplex.map (Fin.last (m + 1)).castSucc.succAbove t := by
  apply Subtype.ext; funext k
  refine Fin.lastCases ?_ (fun k' => Fin.lastCases ?_ (fun i => ?_) k') k
  · rw [← succAbove_castSucc_last, stdSimplex_map_succAbove_succAbove, succAbove_castSucc_last]; simp [relSimplexHomotopy]
  · rw [stdSimplex_map_succAbove_self]; simp [relSimplexHomotopy]
  · rw [← succAbove_castSucc_i, stdSimplex_map_succAbove_succAbove, succAbove_castSucc_i]; simp [relSimplexHomotopy]

private lemma relSimplexHomotopy_succ {m : ℕ} (τ : I) (t : stdSimplex ℝ (Fin (m + 2)))
    (h : τ = 1 ∨ t.1 (Fin.last (m + 1)) = 0) :
    relSimplexHomotopy m (τ, t) = stdSimplex.map (Fin.last (m + 1)).succ.succAbove t := by
  apply Subtype.ext; funext k
  refine Fin.lastCases ?_ (fun k' => Fin.lastCases ?_ (fun i => ?_) k') k
  · rw [← Fin.succ_last, stdSimplex_map_succAbove_self, Fin.succ_last]
    simp only [relSimplexHomotopy, ContinuousMap.coe_mk, Fin.lastCases_last]; rcases h with rfl | ht <;> [simp; simp [ht]]
  · rw [← succAbove_succ_last, stdSimplex_map_succAbove_succAbove, succAbove_succ_last]
    simp only [relSimplexHomotopy, ContinuousMap.coe_mk, Fin.lastCases_castSucc, Fin.lastCases_last]
    rcases h with rfl | ht <;> [simp; simp [ht]]
  · rw [← succAbove_succ_i, stdSimplex_map_succAbove_succAbove, succAbove_succ_i]; simp [relSimplexHomotopy]

/-- Projection `Δ^{m+2} → Δ^{m+1}` summing the last two coordinates. -/
private def projLastTwo (m : ℕ) : C(stdSimplex ℝ (Fin (m + 3)), stdSimplex ℝ (Fin (m + 2))) :=
  ⟨fun y => ⟨Fin.lastCases (y.1 (Fin.last (m + 1)).castSucc + y.1 (Fin.last (m + 2)))
      (fun i : Fin (m + 1) => y.1 i.castSucc.castSucc),
     fun r => by refine Fin.lastCases ?_ (fun i => ?_) r
                 · simp only [Fin.lastCases_last]; exact add_nonneg (y.2.1 _) (y.2.1 _)
                 · simp only [Fin.lastCases_castSucc]; exact y.2.1 _,
     by rw [Fin.sum_univ_castSucc]; simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        have hsum := y.2.2; rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hsum; linarith⟩,
   Continuous.subtype_mk (continuous_pi fun r => by
     refine Fin.lastCases ?_ (fun i => ?_) r
     · simp only [Fin.lastCases_last]
       exact ((continuous_apply (Fin.last (m + 1)).castSucc).comp continuous_subtype_val).add
         ((continuous_apply (Fin.last (m + 2))).comp continuous_subtype_val)
     · simp only [Fin.lastCases_castSucc]; exact (continuous_apply i.castSucc.castSucc).comp continuous_subtype_val) _⟩

private lemma projLastTwo_map_last_castSucc {m : ℕ} (z : stdSimplex ℝ (Fin (m + 2))) :
    projLastTwo m (stdSimplex.map (Fin.last (m + 1)).castSucc.succAbove z) = z := by
  apply Subtype.ext; funext r; refine Fin.lastCases ?_ (fun i => ?_) r
  · simp only [projLastTwo, ContinuousMap.coe_mk, Fin.lastCases_last]
    rw [stdSimplex_map_succAbove_self, ← succAbove_castSucc_last, stdSimplex_map_succAbove_succAbove, zero_add]
  · simp only [projLastTwo, ContinuousMap.coe_mk, Fin.lastCases_castSucc]
    rw [← succAbove_castSucc_i, stdSimplex_map_succAbove_succAbove]

private lemma projLastTwo_map_last_succ {m : ℕ} (z : stdSimplex ℝ (Fin (m + 2))) :
    projLastTwo m (stdSimplex.map (Fin.last (m + 1)).succ.succAbove z) = z := by
  apply Subtype.ext; funext r; refine Fin.lastCases ?_ (fun i => ?_) r
  · simp only [projLastTwo, ContinuousMap.coe_mk, Fin.lastCases_last]
    rw [← succAbove_succ_last, stdSimplex_map_succAbove_succAbove,
      show Fin.last (m + 2) = (Fin.last (m + 1)).succ from (Fin.succ_last (m + 1)).symm,
      stdSimplex_map_succAbove_self, add_zero]
  · simp only [projLastTwo, ContinuousMap.coe_mk, Fin.lastCases_castSucc]
    rw [← succAbove_succ_i, stdSimplex_map_succAbove_succAbove]

private lemma singPtSimplexToGenLoop_wellDef {m : ℕ}
    {f g : (TopCat.toSSet.obj (TopCat.of X)).PtSimplex (m + 1) (TopCat.toSSetObj₀Equiv.symm x₀)}
    (r : SSet.PtSimplex.RelStruct f g (Fin.last (m + 1))) :
    GenLoop.Homotopic (singPtSimplexToGenLoop f) (singPtSimplexToGenLoop g) := by
  let RTop : C(stdSimplex ℝ (Fin (m + 3)), X) := TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋m + 2⦌) (SSet.yonedaEquiv r.map)
  have hδ_lt : ∀ (j : Fin (m + 3)), j.1 < m + 1 → ∀ z, RTop (stdSimplex.map j.succAbove z) = x₀ := fun j hj z => by
    rw [show RTop _ = _ from toSSetObjEquiv_δ_comp j r.map z, r.δ_map_of_lt j hj, toSSetObjEquiv_const_apply]
  have hδ_cs : ∀ z, RTop (stdSimplex.map (Fin.last (m + 1)).castSucc.succAbove z) = ptSimplexTop f z := fun z => by
    rw [show RTop _ = _ from toSSetObjEquiv_δ_comp _ r.map z, r.δ_castSucc_map]; rfl
  have hδ_sc : ∀ z, RTop (stdSimplex.map (Fin.last (m + 1)).succ.succAbove z) = ptSimplexTop g z := fun z => by
    rw [show RTop _ = _ from toSSetObjEquiv_δ_comp _ r.map z, r.δ_succ_map]; rfl
  refine ⟨{
    toFun := fun q => RTop (relSimplexHomotopy m (q.1, stickBreak (m + 1) q.2))
    continuous_toFun := RTop.continuous.comp ((relSimplexHomotopy m).continuous.comp
      (continuous_fst.prodMk ((stickBreak (m + 1)).continuous.comp continuous_snd)))
    map_zero_left := fun s => by rw [relSimplexHomotopy_zero, hδ_cs]; rfl
    map_one_left := fun s => by rw [relSimplexHomotopy_succ _ _ (Or.inl rfl), hδ_sc]; rfl
    prop' := fun τ s hs => by
      have hnot := stickBreak_mem_boundary_of_cubeBoundary s hs
      have hex : ∃ j : Fin (m + 2), (stickBreak (m + 1) s).1 j = 0 := by
        by_contra hall; push Not at hall; exact hnot fun j => lt_of_le_of_ne ((stickBreak (m + 1) s).2.1 j) (Ne.symm (hall j))
      obtain ⟨j, hj⟩ := hex
      have hgoal : RTop (relSimplexHomotopy m (τ, stickBreak (m + 1) s)) = x₀ :=
        Fin.lastCases (fun hlast => by rw [relSimplexHomotopy_succ _ _ (Or.inr hlast), hδ_sc]; exact ptSimplexTop_boundary g _ hnot)
          (fun i hi => by
            have h0 : (relSimplexHomotopy m (τ, stickBreak (m + 1) s)).1 i.castSucc.castSucc = 0 := by simpa [relSimplexHomotopy] using hi
            rw [← map_succAbove_dropZeroCoord i.castSucc.castSucc _ h0]; exact hδ_lt i.castSucc.castSucc i.2 _) j hj
      exact hgoal.trans ((singPtSimplexToGenLoop f).2 s hs).symm }⟩

private lemma genLoopToSingPtSimplex_wellDef {m : ℕ} {p q : Ω^ (Fin (m + 1)) X x₀}
    (h : GenLoop.Homotopic p q) : kanPiMk (genLoopToSingPtSimplex p) = kanPiMk (genLoopToSingPtSimplex q) := by
  classical
  rcases h with ⟨H⟩
  let H' : C((I^(Fin (m + 1))) × I, X) := ⟨fun q => H (q.2, q.1), H.continuous.comp (continuous_snd.prodMk continuous_fst)⟩
  have hH' : ∀ s ∈ Cube.boundary (Fin (m + 1)), ∀ τ : I, H' (s, τ) = x₀ := fun s hs τ => (H.eq_fst τ hs).trans (p.2 s hs)
  let K : C(stdSimplex ℝ (Fin (m + 2)) × I, X) := stickBreakLiftProd H' hH'
  have hK_bd : ∀ t ∉ simplexInterior (m + 1), ∀ τ : I, K (t, τ) = x₀ := fun t ht τ => by
    dsimp only [K, stickBreakLiftProd, ContinuousMap.coe_mk]; rw [dif_neg ht]
  have hK_end : ∀ (τ : I) (r : Ω^ (Fin (m + 1)) X x₀), (∀ s, H (τ, s) = r s) → ∀ t, K (t, τ) = stickBreakLift r t := fun τ r hr t => by
    by_cases ht : t ∈ simplexInterior (m + 1)
    · have h1 := stickBreakLiftProd_comp H' hH' (stickBreakInv (m + 1) ⟨t, ht⟩) τ
      have h2 := stickBreakLift_comp_stickBreak r (stickBreakInv (m + 1) ⟨t, ht⟩)
      rw [stickBreak_inv_right ⟨t, ht⟩] at h1 h2; exact h1.trans ((hr _).trans h2.symm)
    · exact (hK_bd t ht τ).trans (stickBreakLift_boundary r t ht).symm
  let denom : stdSimplex ℝ (Fin (m + 3)) → ℝ := fun y => y.1 (Fin.last (m + 1)).castSucc + y.1 (Fin.last (m + 2))
  have hdenom_cont : Continuous denom :=
    ((continuous_apply (Fin.last (m + 1)).castSucc).comp continuous_subtype_val).add
      ((continuous_apply (Fin.last (m + 2))).comp continuous_subtype_val)
  let Rfun : stdSimplex ℝ (Fin (m + 3)) → X := fun y =>
    if hpos : 0 < denom y then K (projLastTwo m y, ⟨y.1 (Fin.last (m + 1)).castSucc / denom y,
      div_nonneg (y.2.1 _) (le_of_lt hpos), (div_le_one hpos).mpr (le_add_of_nonneg_right (y.2.1 _))⟩) else x₀
  have hR_cont : Continuous Rfun := by
    rw [continuous_iff_continuousAt]; intro y; rw [ContinuousAt]; intro U hU; show Rfun ⁻¹' U ∈ 𝓝 y
    by_cases hpos : 0 < denom y
    · let posSet : Set (stdSimplex ℝ (Fin (m + 3))) := Set.ofPred fun y' => 0 < denom y'
      let gPos : C(posSet, X) :=
        ⟨fun y' => K (projLastTwo m y'.1, ⟨y'.1.1 (Fin.last (m + 1)).castSucc / denom y'.1,
            div_nonneg (y'.1.2.1 _) (le_of_lt y'.2), (div_le_one y'.2).mpr (le_add_of_nonneg_right (y'.1.2.1 _))⟩),
         K.continuous.comp (((projLastTwo m).continuous.comp continuous_subtype_val).prodMk
           (Continuous.subtype_mk
             ((((continuous_apply (Fin.last (m + 1)).castSucc).comp continuous_subtype_val).comp
               continuous_subtype_val).div (hdenom_cont.comp continuous_subtype_val) fun y' => ne_of_gt y'.2) _))⟩
      have hgU : gPos ⁻¹' U ∈ 𝓝 (⟨y, hpos⟩ : posSet) := gPos.continuous.continuousAt (by simpa [Rfun, hpos, gPos] using hU)
      rw [nhds_induced] at hgU; rcases hgU with ⟨A, hA, hAsub⟩
      refine Filter.mem_of_superset (Filter.inter_mem hA ((isOpen_lt continuous_const hdenom_cont).mem_nhds hpos)) ?_
      rintro y' ⟨hy'A, hy'pos⟩; have hpos' : 0 < denom y' := hy'pos; have hmem : gPos ⟨y', hpos'⟩ ∈ U := hAsub hy'A
      show Rfun y' ∈ U; dsimp only [Rfun]; rw [dif_pos hpos']; exact hmem
    · obtain ⟨U₀, hU₀sub, hU₀open, hx0U₀⟩ := mem_nhds_iff.mp hU
      have hx0U₀' : x₀ ∈ U₀ := by simpa [Rfun, dif_neg hpos] using hx0U₀
      have hnot : projLastTwo m y ∉ simplexInterior (m + 1) := fun hint =>
        hpos (by simpa [projLastTwo, denom] using hint (Fin.last (m + 1)))
      obtain ⟨V, _, hVopen, _, hyV, hIW, hVW⟩ :=
        generalized_tube_lemma (isCompact_singleton (x := projLastTwo m y)) isCompact_univ
          (hU₀open.preimage K.continuous) (by
            rintro ⟨t', τ'⟩ ⟨ht', _⟩
            change K (t', τ') ∈ U₀; rw [show t' = projLastTwo m y from mem_singleton_iff.mp ht', hK_bd _ hnot τ']; exact hx0U₀')
      refine Filter.mem_of_superset ((hVopen.preimage (projLastTwo m).continuous).mem_nhds (hyV rfl)) fun y' hy'V => ?_
      show Rfun y' ∈ U; apply hU₀sub; dsimp only [Rfun]
      split_ifs with hy'pos <;> [exact hVW ⟨hy'V, hIW (mem_univ _)⟩; exact hx0U₀']
  let Rmap : Δ[m + 2] ⟶ TopCat.toSSet.obj (TopCat.of X) :=
    SSet.yonedaEquiv.symm ((TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋m + 2⦌)).symm ⟨Rfun, hR_cont⟩)
  have hface : ∀ (j : Fin (m + 3)) (r : Ω^ (Fin (m + 1)) X x₀) (τ : I),
      (∀ s, H (τ, s) = r s) → (∀ z, projLastTwo m (stdSimplex.map j.succAbove z) = z) →
      (∀ z (hpos : 0 < denom (stdSimplex.map j.succAbove z)),
        (stdSimplex.map j.succAbove z).1 (Fin.last (m + 1)).castSucc / denom (stdSimplex.map j.succAbove z) = τ) →
      SSet.stdSimplex.δ j ≫ Rmap = (genLoopToSingPtSimplex r).map := fun j r τ hr hproj hrat => by
    apply SSet.yonedaEquiv.injective; apply (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋m + 1⦌)).injective
    ext z; rw [← toSSetObjEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    change Rfun (stdSimplex.map j.succAbove z) = ptSimplexTop (genLoopToSingPtSimplex r) z
    rw [ptSimplexTop_genLoopToSingPtSimplex]; dsimp only [Rfun]; split_ifs with hpos
    · rw [hproj z]; exact (congrArg (fun u => K (z, u)) (Subtype.ext (hrat z hpos))).trans (hK_end τ r hr z)
    · have hz0 : z.1 (Fin.last (m + 1)) = 0 := by
        have := congrArg (fun u : stdSimplex ℝ (Fin (m + 2)) => u.1 (Fin.last (m + 1))) (hproj z)
        simp only [projLastTwo, ContinuousMap.coe_mk, Fin.lastCases_last] at this
        dsimp [denom] at hpos; linarith [z.2.1 (Fin.last (m + 1))]
      exact (stickBreakLift_boundary r z fun hint => lt_irrefl 0 (hz0 ▸ hint (Fin.last (m + 1)))).symm
  refine kanPiMk_eq_of_relStruct_last (f := genLoopToSingPtSimplex p) (g := genLoopToSingPtSimplex q)
    { map := Rmap
      δ_castSucc_map := hface _ p 0 H.apply_zero projLastTwo_map_last_castSucc fun z _ => by simp [stdSimplex_map_succAbove_self]
      δ_succ_map := hface _ q 1 H.apply_one projLastTwo_map_last_succ fun z hpos => by
        dsimp [denom] at hpos ⊢
        rw [show Fin.last (m + 2) = (Fin.last (m + 1)).succ from (Fin.succ_last (m + 1)).symm] at hpos ⊢
        rw [stdSimplex_map_succAbove_self] at hpos ⊢; rw [add_zero, div_self (by linarith)]
      δ_map_of_lt := fun j hj => by
        apply SSet.yonedaEquiv.injective; apply (TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋m + 1⦌)).injective
        ext z; rw [← toSSetObjEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, toSSetObjEquiv_const_apply]
        change Rfun (stdSimplex.map j.succAbove z) = x₀; let j' : Fin (m + 1) := ⟨j.1, hj⟩
        have hnot : projLastTwo m (stdSimplex.map j.succAbove z) ∉ simplexInterior (m + 1) := fun hint => by
          have h0 : (projLastTwo m (stdSimplex.map j.succAbove z)).1 j'.castSucc = 0 := by
            simp only [projLastTwo, ContinuousMap.coe_mk, Fin.lastCases_castSucc]
            rw [show j'.castSucc.castSucc = j from Fin.ext rfl, stdSimplex_map_succAbove_self]
          exact lt_irrefl 0 (h0 ▸ hint j'.castSucc)
        dsimp only [Rfun]; split_ifs with hpos <;> [exact hK_bd _ hnot _; rfl]
      δ_map_of_gt := fun j hj => by exfalso; have := j.2; have : m + 2 < j.1 := hj; omega }

end SingPiBijection

/-! ### 3. Natural Multiplicative and Additive Group Isomorphisms -/

section SingPiEquiv

private def singPiToFun (m : ℕ) (X : Type) [TopologicalSpace X] (x₀ : X) :
    kanPi (TopCat.toSSet.obj (TopCat.of X)) (TopCat.toSSetObj₀Equiv.symm x₀) (m + 1) →
      HomotopyGroup.Pi (m + 1) X x₀ :=
  Quot.lift (fun f => ⟦singPtSimplexToGenLoop f⟧) fun _ _ ⟨H⟩ =>
    Quotient.sound (singPtSimplexToGenLoop_wellDef (kanPiMk_eq_iff.mp H.eq).some)

/-- Multiplicative isomorphism `kanPi (TopCat.toSSet.obj (TopCat.of X)) x₀ (m + 1) ≃* π_(m + 1) X x₀`. -/
def singPiMulEquiv (m : ℕ) (X : Type) [TopologicalSpace X] (x₀ : X) :
    kanPi (TopCat.toSSet.obj (TopCat.of X)) (TopCat.toSSetObj₀Equiv.symm x₀) (m + 1) ≃*
      HomotopyGroup.Pi (m + 1) X x₀ where
  toFun := singPiToFun m X x₀
  invFun := Quotient.lift (fun p => kanPiMk (genLoopToSingPtSimplex p)) fun _ _ h => genLoopToSingPtSimplex_wellDef h
  left_inv c := Quot.inductionOn c fun f => by
    let f' : (TopCat.toSSet.obj (TopCat.of X)).PtSimplex (m + 1) (TopCat.toSSetObj₀Equiv.symm x₀) := f
    exact congrArg kanPiMk (genLoopToSingPtSimplex_singPtSimplexToGenLoop f')
  right_inv c := Quotient.inductionOn c fun p =>
    congrArg (Quotient.mk _) (singPtSimplexToGenLoop_genLoopToSingPtSimplex p)
  map_mul' a b := Quot.inductionOn a fun f => Quot.inductionOn b fun g => by
    let f' : (TopCat.toSSet.obj (TopCat.of X)).PtSimplex (m + 1) (TopCat.toSSetObj₀Equiv.symm x₀) := f
    let g' : (TopCat.toSSet.obj (TopCat.of X)).PtSimplex (m + 1) (TopCat.toSSetObj₀Equiv.symm x₀) := g
    obtain ⟨fg, ⟨M⟩⟩ := exists_mulStruct f' g'
    change singPiToFun m X x₀ (kanPiMk f' * kanPiMk g') =
      ((· * ·) : π_ (m + 1) X x₀ → π_ (m + 1) X x₀ → π_ (m + 1) X x₀)
        ⟦singPtSimplexToGenLoop f'⟧ ⟦singPtSimplexToGenLoop g'⟧
    rw [kanPi_mul_eq_of_mulStruct M, HomotopyGroup.mul_spec (i := (0 : Fin (m + 1)))]
    let WTop : C(stdSimplex ℝ (Fin (m + 3)), X) := TopCat.toSSetObjEquiv (TopCat.of X) (op ⦋m + 2⦌) (SSet.yonedaEquiv M.map)
    have hW_lt : ∀ (j : Fin (m + 3)), j.1 < m → ∀ z, WTop (stdSimplex.map j.succAbove z) = x₀ := fun j hj z => by
      rw [show WTop _ = _ from toSSetObjEquiv_δ_comp j M.map z, M.δ_map_of_lt j hj, toSSetObjEquiv_const_apply]
    have hW_g : ∀ z, WTop (stdSimplex.map (Fin.last m).castSucc.castSucc.succAbove z) = ptSimplexTop g' z := fun z => by
      rw [show WTop _ = _ from toSSetObjEquiv_δ_comp _ M.map z, M.δ_castSucc_castSucc_map]; rfl
    have hW_fg : ∀ z, WTop (stdSimplex.map (Fin.last m).succ.castSucc.succAbove z) = ptSimplexTop fg z := fun z => by
      rw [show WTop _ = _ from toSSetObjEquiv_δ_comp _ M.map z, ← Fin.succ_castSucc, M.δ_succ_castSucc_map]; rfl
    have hW_f : ∀ z, WTop (stdSimplex.map (Fin.last m).succ.succ.succAbove z) = ptSimplexTop f' z := fun z => by
      rw [show WTop _ = _ from toSSetObjEquiv_δ_comp _ M.map z, M.δ_succ_succ_map]; rfl
    refine Quotient.sound ⟨{
      toFun := fun q => WTop (mulCubeH m (q.2, q.1))
      continuous_toFun := WTop.continuous.comp ((mulCubeH m).continuous.comp (continuous_snd.prodMk continuous_fst))
      map_zero_left := fun s => by rw [mulCubeH_zero, hW_fg]; rfl
      map_one_left := fun s => by
        change WTop (mulCubeH m (s, 1)) = if (s 0 : ℝ) ≤ 1 / 2 then singPtSimplexToGenLoop g' _ else singPtSimplexToGenLoop f' _
        split_ifs with h
        · rw [mulCubeH_one_le s h, hW_g]; rfl
        · rw [mulCubeH_one_ge s (le_of_not_ge h), hW_f]; rfl
      prop' := fun τ s hs => by
        have hbd : WTop (mulCubeH m (s, τ)) = x₀ := by
          rcases mulCubeH_boundary s hs τ with ⟨j, hjlt, hj0⟩ | ⟨j₁, j₂, hne, h1, h2⟩
          · rw [← map_succAbove_dropZeroCoord j _ hj0]; exact hW_lt j hjlt _
          · rw [← map_succAbove_dropZeroCoord j₁ _ h1]
            by_cases hlt : j₁.1 < m
            · exact hW_lt j₁ hlt _
            · obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hne.symm
              have hnot : dropZeroCoord j₁ _ h1 ∉ simplexInterior (m + 1) := fun hint =>
                lt_irrefl 0 (by simpa [dropZeroCoord, ha, h2] using hint a)
              have hcases : j₁ = (Fin.last m).castSucc.castSucc ∨ j₁ = (Fin.last m).succ.castSucc ∨ j₁ = (Fin.last m).succ.succ := by
                have := j₁.2; by_cases h0 : j₁.1 = m; · exact Or.inl (Fin.ext h0)
                · by_cases h1' : j₁.1 = m + 1; · exact Or.inr (Or.inl (Fin.ext h1'))
                  · exact Or.inr (Or.inr (Fin.ext (by simp [Fin.last]; omega)))
              rcases hcases with rfl | rfl | rfl
              · rw [hW_g]; exact ptSimplexTop_boundary g' _ hnot
              · rw [hW_fg]; exact ptSimplexTop_boundary fg _ hnot
              · rw [hW_f]; exact ptSimplexTop_boundary f' _ hnot
        exact hbd.trans ((singPtSimplexToGenLoop fg).2 s hs).symm }⟩

/-- Additive isomorphism `Additive (kanPi (Sing X) x₀ (m + 1)) ≃+ PointedHomotopyGroup (m + 1) X x₀`. -/
def singPiAddEquiv (m : ℕ) (X : Type) [TopologicalSpace X] (x₀ : X) :
    Additive (kanPi (TopCat.toSSet.obj (TopCat.of X)) (TopCat.toSSetObj₀Equiv.symm x₀) (m + 1)) ≃+
      PointedHomotopyGroup (m + 1) X x₀ :=
  MulEquiv.toAdditive (singPiMulEquiv m X x₀)

/-- Naturality of `singPiAddEquiv` with respect to pointed continuous maps `f : C(X, Y)`. -/
theorem singPiAddEquiv_natural (m : ℕ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x₀ : X} {y₀ : Y} (f : C(X, Y)) (hf : f x₀ = y₀)
    (c : Additive (kanPi (TopCat.toSSet.obj (TopCat.of X)) (TopCat.toSSetObj₀Equiv.symm x₀) (m + 1))) :
    singPiAddEquiv m Y y₀
      (Additive.ofMul (kanPiMap (TopCat.toSSet.map (TopCat.ofHom f))
        (by apply TopCat.toSSetObj₀Equiv.injective; change f x₀ = y₀; exact hf)
        (m + 1) (Additive.toMul c))) =
      inducedAddHom (m + 1) f hf (singPiAddEquiv m X x₀ c) := by
  rcases c with c
  refine Quot.inductionOn c fun s => ?_
  change Additive.ofMul (⟦singPtSimplexToGenLoop (ptSimplexMap (TopCat.toSSet.map (TopCat.ofHom f)) _ s)⟧ :
      π_ (m + 1) Y y₀) =
    Additive.ofMul (inducedMap (m + 1) f hf ⟦singPtSimplexToGenLoop s⟧)
  apply congrArg Additive.ofMul; apply congrArg (Quotient.mk _); ext u; rfl

/-- Concrete sanity check: `singPiAddEquiv 0 PUnit.{1} PUnit.unit` maps `0` to `0` and has a
`Subsingleton` target. -/
theorem singPiEquiv_sanity :
    singPiAddEquiv 0 PUnit.{1} PUnit.unit 0 = 0 ∧
    Subsingleton (PointedHomotopyGroup 1 PUnit.{1} PUnit.unit) :=
  ⟨map_zero (singPiAddEquiv 0 PUnit.{1} PUnit.unit),
   ⟨fun a b => Quotient.inductionOn₂ a b fun p q => congrArg (Quotient.mk _) (by ext _)⟩⟩

end SingPiEquiv

end SymmetryPhysics.Topology.GeometricBordism.SingKan
