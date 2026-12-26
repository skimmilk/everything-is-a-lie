/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.SmoothRealProj
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Covering Space Structure and Simplex Lifting for `S^n → ℝℙ^n`

This file proves that the quotient projection `rpProj n : SmoothSphere n → RealProjManifold n` is
a covering map (`IsCoveringMap (rpProj n)`) with discrete 2-point fibers, equips the standard
topological `m`-simplex `stdSimplex ℝ (Fin (m + 1))` with `SimplyConnectedSpace` and
`LocallyPathConnectedSpace` instances, and deduces unique continuous lifting of maps from
topological simplices into `RealProjManifold n`, together with the global sign trichotomy
`F₁ = F₂ ∨ F₁ = -F₂` for any two lifts on a connected domain.
-/

noncomputable section

open Metric Set Function Topology
open SymmetryPhysics.Topology.GeometricBordism.Generators

namespace SymmetryPhysics.Topology.GeometricBordism.RP2Cohomology

/-! ### 1. Local trivialization and covering map property of `rpProj n` -/

/-- Local trivialization of `rpProj n` over the `i`-th affine chart `U_i = {[x] | x_i ≠ 0}`,
splitting the preimage into the upper (`true`) and lower (`false`) open hemispheres. -/
def rpChartTriv (n : ℕ) (i : Fin (n + 1)) :
    (rpProj n ⁻¹' rpChartSource n i) ≃ₜ rpChartSource n i × Bool :=
  let φPos := rpHemispherePartialDiffeomorph n i 1 (Or.inl rfl)
  let φNeg := rpHemispherePartialDiffeomorph n i (-1) (Or.inr rfl)
  { toFun := fun z => (⟨rpProj n z.1, z.2⟩, decide (0 < z.1.1 i))
    invFun := fun qb =>
      ⟨if qb.2 then φPos.invFun qb.1.1 else φNeg.invFun qb.1.1, by
        cases qb.2
        · have h : rpProj n (φNeg.invFun qb.1.1) = qb.1.1 := φNeg.right_inv' qb.1.2
          change rpProj n (if false = true then φPos.invFun qb.1.1 else φNeg.invFun qb.1.1) ∈
            rpChartSource n i
          rw [if_neg Bool.false_ne_true, h]
          exact qb.1.2
        · have h : rpProj n (φPos.invFun qb.1.1) = qb.1.1 := φPos.right_inv' qb.1.2
          change rpProj n (if true = true then φPos.invFun qb.1.1 else φNeg.invFun qb.1.1) ∈
            rpChartSource n i
          rw [if_pos rfl, h]
          exact qb.1.2⟩
    left_inv := fun z => by
      apply Subtype.ext
      by_cases hpos : 0 < z.1.1 i
      · have hz : z.1 ∈ φPos.source := by
          change 0 < (1 : ℝ) * z.1.1 i
          simpa using hpos
        have h := φPos.left_inv' hz
        change φPos.invFun (rpProj n z.1) = z.1 at h
        change (if decide (0 < z.1.1 i) = true then φPos.invFun (rpProj n z.1)
          else φNeg.invFun (rpProj n z.1)) = z.1
        rw [decide_eq_true hpos, if_pos rfl, h]
      · have hne : z.1.1 i ≠ 0 := mem_rpChartSource_iff.mp z.2
        have hneg : z.1.1 i < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
        have hz : z.1 ∈ φNeg.source := by
          change 0 < (-1 : ℝ) * z.1.1 i
          linarith
        have h := φNeg.left_inv' hz
        change φNeg.invFun (rpProj n z.1) = z.1 at h
        change (if decide (0 < z.1.1 i) = true then φPos.invFun (rpProj n z.1)
          else φNeg.invFun (rpProj n z.1)) = z.1
        rw [decide_eq_false hpos, if_neg Bool.false_ne_true, h]
    right_inv := fun qb => by
      rcases qb with ⟨q, b⟩
      cases b
      · apply Prod.ext
        · apply Subtype.ext
          exact φNeg.right_inv' q.2
        · have hmem : φNeg.invFun q.1 ∈ φNeg.source := φNeg.map_target' q.2
          have hlt : (φNeg.invFun q.1).1 i < 0 := by
            have h : 0 < (-1 : ℝ) * (φNeg.invFun q.1).1 i := hmem
            linarith
          change decide (0 < (φNeg.invFun q.1).1 i) = false
          exact decide_eq_false (not_lt.mpr hlt.le)
      · apply Prod.ext
        · apply Subtype.ext
          exact φPos.right_inv' q.2
        · have hmem : φPos.invFun q.1 ∈ φPos.source := φPos.map_target' q.2
          have hgt : 0 < (φPos.invFun q.1).1 i := by
            have h : 0 < (1 : ℝ) * (φPos.invFun q.1).1 i := hmem
            linarith
          change decide (0 < (φPos.invFun q.1).1 i) = true
          exact decide_eq_true hgt
    continuous_toFun := by
      refine Continuous.prodMk ?_ ?_
      · exact ((continuous_rpProj n).comp continuous_subtype_val).subtype_mk _
      · rw [continuous_discrete_rng]
        intro b
        have hcoord : Continuous (fun z : rpProj n ⁻¹' rpChartSource n i => z.1.1 i) :=
          (EuclideanSpace.proj i).continuous.comp
            (continuous_subtype_val.comp continuous_subtype_val)
        cases b
        · have hset :
              (fun z : rpProj n ⁻¹' rpChartSource n i => decide (0 < z.1.1 i)) ⁻¹' {false} =
                {z | z.1.1 i < 0} := by
            ext z
            simp only [mem_preimage, mem_singleton_iff, decide_eq_false_iff_not, mem_ofPred_eq]
            have hne : z.1.1 i ≠ 0 := mem_rpChartSource_iff.mp z.2
            exact ⟨fun h => lt_of_le_of_ne (not_lt.mp h) hne, fun h => not_lt.mpr h.le⟩
          rw [hset]
          exact isOpen_lt hcoord continuous_const
        · have hset :
              (fun z : rpProj n ⁻¹' rpChartSource n i => decide (0 < z.1.1 i)) ⁻¹' {true} =
                {z | 0 < z.1.1 i} := by
            ext z
            simp
          rw [hset]
          exact isOpen_lt continuous_const hcoord
    continuous_invFun := by
      refine Continuous.subtype_mk ?_ _
      rw [continuous_iff_continuousAt]
      rintro ⟨q, b⟩
      have hpos_cont : Continuous (fun u : rpChartSource n i => φPos.invFun u.1) :=
        continuousOn_iff_continuous_domRestrict.mp φPos.contMDiffOn_invFun.continuousOn
      have hneg_cont : Continuous (fun u : rpChartSource n i => φNeg.invFun u.1) :=
        continuousOn_iff_continuous_domRestrict.mp φNeg.contMDiffOn_invFun.continuousOn
      have hnhds : (Set.univ ×ˢ ({b} : Set Bool)) ∈ 𝓝 (q, b) :=
        (isOpen_univ.prod (isOpen_discrete {b})).mem_nhds ⟨trivial, rfl⟩
      cases b
      · refine (hneg_cont.comp continuous_fst).continuousAt.congr ?_
        filter_upwards [hnhds] with p hp
        have hp2 : p.2 = false := mem_singleton_iff.mp hp.2
        simp [hp2]
      · refine (hpos_cont.comp continuous_fst).continuousAt.congr ?_
        filter_upwards [hnhds] with p hp
        have hp2 : p.2 = true := mem_singleton_iff.mp hp.2
        simp [hp2] }

/-- Every point of `RealProjManifold n` is evenly covered by `rpProj n` with fiber `Bool`. -/
theorem isEvenlyCovered_rpProj_bool (n : ℕ) (p : RealProjManifold n) :
    IsEvenlyCovered (rpProj n) p Bool := by
  obtain ⟨i, hi⟩ := rpAffineChart_exists_mem n p
  exact ⟨inferInstance, rpChartSource n i, hi, isOpen_rpChartSource n i,
    (isOpen_rpChartSource n i).preimage (continuous_rpProj n), rpChartTriv n i, fun _ => rfl⟩

/-- The antipodal quotient projection `S^n → ℝℙ^n` is a covering map. -/
theorem isCoveringMap_rpProj (n : ℕ) : IsCoveringMap (rpProj n) :=
  fun p => (isEvenlyCovered_rpProj_bool n p).to_isEvenlyCovered_preimage

/-! ### 2. Simple connectedness and local path-connectedness of `stdSimplex` -/

/-- The standard topological `m`-simplex is contractible (being nonempty and convex). -/
instance instContractibleSpaceStdSimplex (m : ℕ) :
    ContractibleSpace (stdSimplex ℝ (Fin (m + 1))) :=
  (convex_stdSimplex ℝ (Fin (m + 1))).contractibleSpace ⟨_, single_mem_stdSimplex ℝ 0⟩

/-- The standard topological `m`-simplex is simply connected. -/
instance instSimplyConnectedSpaceStdSimplex (m : ℕ) :
    SimplyConnectedSpace (stdSimplex ℝ (Fin (m + 1))) :=
  SimplyConnectedSpace.ofContractible _

/-- Every open metric ball in `stdSimplex ℝ (Fin (m + 1))` is path-connected via straight lines. -/
theorem isPathConnected_ball_stdSimplex (m : ℕ) (x : stdSimplex ℝ (Fin (m + 1)))
    {ε : ℝ} (hε : 0 < ε) :
    IsPathConnected (Metric.ball x ε) := by
  refine ⟨x, Metric.mem_ball_self hε, ?_⟩
  intro y hy
  have hmem : ∀ t : unitInterval,
      (1 - (t : ℝ)) • x.val + (t : ℝ) • y.val ∈ stdSimplex ℝ (Fin (m + 1)) := fun t =>
    convex_stdSimplex ℝ (Fin (m + 1)) x.2 y.2
      (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel (1 : ℝ) (t : ℝ))
  let γ : Path x y :=
    { toFun := fun t => ⟨_, hmem t⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
          (continuous_subtype_val.smul continuous_const)
      source' := by apply Subtype.ext; simp
      target' := by apply Subtype.ext; simp }
  refine ⟨γ, fun t => ?_⟩
  have hxball : x.val ∈ Metric.ball x.val ε := Metric.mem_ball_self hε
  have hyball : y.val ∈ Metric.ball x.val ε := hy
  exact convex_ball x.val ε hxball hyball
    (sub_nonneg.mpr t.2.2) t.2.1 (sub_add_cancel (1 : ℝ) (t : ℝ))

/-- The standard topological `m`-simplex is locally path-connected. -/
instance instLocallyPathConnectedSpaceStdSimplex (m : ℕ) :
    LocallyPathConnectedSpace (stdSimplex ℝ (Fin (m + 1))) :=
  LocallyPathConnectedSpace.of_bases
    (fun x => Metric.nhds_basis_ball (x := x))
    (fun x _ hε => isPathConnected_ball_stdSimplex m x hε)

/-! ### 3. Unique lifting and global sign relation for lifts -/

/-- Any continuous map from a simply-connected, locally path-connected space into
`RealProjManifold n` admits a unique continuous lift to `SmoothSphere n` with prescribed value at
a chosen basepoint. -/
theorem rpProj_existsUnique_lift {n : ℕ} {A : Type*} [TopologicalSpace A]
    [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    (f : C(A, RealProjManifold n)) (a₀ : A) (e₀ : SmoothSphere n)
    (he : rpProj n e₀ = f a₀) :
    ∃! F : C(A, SmoothSphere n), F a₀ = e₀ ∧ rpProj n ∘ F = f :=
  (isCoveringMap_rpProj n).existsUnique_continuousMap_lifts f a₀ e₀ he

/-- Any continuous map from a standard topological `m`-simplex into `RealProjManifold n` admits a
unique continuous lift to `SmoothSphere n` with prescribed basepoint value. -/
theorem rpProj_existsUnique_simplex_lift {n m : ℕ}
    (f : C(stdSimplex ℝ (Fin (m + 1)), RealProjManifold n))
    (a₀ : stdSimplex ℝ (Fin (m + 1))) (e₀ : SmoothSphere n)
    (he : rpProj n e₀ = f a₀) :
    ∃! F : C(stdSimplex ℝ (Fin (m + 1)), SmoothSphere n), F a₀ = e₀ ∧ rpProj n ∘ F = f :=
  rpProj_existsUnique_lift f a₀ e₀ he

/-- Any two continuous lifts of the same map from a connected space into `RealProjManifold n`
are either globally equal or globally antipodal. -/
theorem rpProj_lift_eq_or_neg {n : ℕ} {A : Type*} [TopologicalSpace A] [ConnectedSpace A]
    (F₁ F₂ : C(A, SmoothSphere n))
    (h : ∀ a, rpProj n (F₁ a) = rpProj n (F₂ a)) :
    (∀ a, F₁ a = F₂ a) ∨ (∀ a, F₁ a = -F₂ a) := by
  let S : Set A := {a | F₁ a = F₂ a}
  let T : Set A := {a | F₁ a = -F₂ a}
  have hS_closed : IsClosed S := isClosed_eq F₁.continuous F₂.continuous
  have hneg_cont : Continuous (fun x : SmoothSphere n => -x) :=
    (antipodalSphereDiffeomorph n).continuous
  have hT_closed : IsClosed T := isClosed_eq F₁.continuous (hneg_cont.comp F₂.continuous)
  have hcompl : Sᶜ = T := by
    ext a
    simp only [mem_compl_iff, mem_ofPred_eq, S, T]
    constructor
    · intro hne
      exact (rpProj_eq_iff.mp (h a)).resolve_left hne
    · intro hneg heq
      exact antipodalSphereDiffeomorph_fixedPointFree n (F₂ a) (hneg.symm.trans heq)
  have hS_clopen : IsClopen S :=
    ⟨hS_closed, isClosed_compl_iff.mp (hcompl.symm ▸ hT_closed)⟩
  rcases isClopen_iff.mp hS_clopen with hEmpty | hUniv
  · right
    intro a
    have ha : a ∈ Sᶜ := by simp [hEmpty]
    rw [hcompl] at ha
    exact ha
  · left
    intro a
    have ha : a ∈ S := by simp [hUniv]
    exact ha

/-! ### 4. Concrete sanity check -/

/-- Sanity check: the constant map to `rpBasepoint 2` on `Δ¹` lifts uniquely to the constant map
to `smoothSphereBasepoint 2`. -/
theorem rpProj_const_simplex_lift_unique :
    ∀ F : C(stdSimplex ℝ (Fin 2), SmoothSphere 2),
      F (stdSimplex.vertex 0) = smoothSphereBasepoint 2 →
      rpProj 2 ∘ F = ContinuousMap.const _ (rpBasepoint 2) →
      F = ContinuousMap.const _ (smoothSphereBasepoint 2) := by
  intro F h0 hcomp
  have hU := rpProj_existsUnique_simplex_lift
    (ContinuousMap.const (stdSimplex ℝ (Fin 2)) (rpBasepoint 2))
    (stdSimplex.vertex 0) (smoothSphereBasepoint 2) rfl
  exact hU.unique ⟨h0, hcomp⟩ ⟨rfl, rfl⟩

end SymmetryPhysics.Topology.GeometricBordism.RP2Cohomology
