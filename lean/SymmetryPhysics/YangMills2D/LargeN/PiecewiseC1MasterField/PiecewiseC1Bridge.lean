/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1MasterField.PiecewiseC1FaceAreas
import SymmetryPhysics.YangMills2D.LargeN.PlanarMapTriangulation.PlanarMapTriangulationMaster
import SymmetryPhysics.YangMills2D.LargeN.LevyMasterFieldSummary

/-!
# Bridge from Planar Piecewise-`C¹` Maps to `PlanarMapTriangulation` and Lévy's Master Field

Maps every `P : PlanarPiecewiseC1Map V E` canonically into `CombinatorialPlanarMap (E × Bool)`
with Green's-theorem bounded-face weights `A_f = faceSignedArea f > 0`, and transfers the full
`PlanarMapTriangulation` / `PlanarGraphReduction` / `LevyMasterField` pipeline to arbitrary closed
piecewise-`C¹` loops in `P`:

1. **Canonical Bridge (`toCombinatorialPlanarMap`, `toPlanarGraph`, `cycleToFinWalk`):**
   zero hand-supplied spanning-tree, rotation-system, or triangular-order data.
2. **Transferred Finite-`N` and Large-`N` Master-Field Theorems:**
   primal/dual spanning-tree duality, exact `U(N)`/`SU(N)`/`SU(2)` Haar and `SU(2)` Borel measure
   pushforwards, `Z = 1`, Driver's reduction, uniform compact-box `O(1 / N²)` convergence,
   all-tuple multi-trace factorization, and `O(1 / N²)` two-loop covariance decay.
3. **Exact Reparametrization and `ISO⁺(2)` Invariance of the Master Field & Finite-`N` Loops:**
   proves that orientation-preserving `C¹` reparametrization (`reparam`), translation (`translate`),
   and `SO(2)` rotation (`rotate`) preserve `toCombinatorialPlanarMap`, every `masterField C`,
   `uNLoopExpect N Cs`, and `suNLoopExpect N h2 Cs` identically.
4. **Universal Bounded-Face Area Law (`masterField_faceBoundary`):**
   proves that for every bounded face `f` of `P`, `P.masterField` evaluated on its face boundary
   equals `Real.exp (-P.faceSignedArea f / 2)`.
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.CompactLie
open SymmetryPhysics.YangMills2D.LevyMasterField
open SymmetryPhysics.YangMills2D.PlanarGraphReduction
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.ProjectiveHolonomyField
open SymmetryPhysics.LatticeGauge.SU2Temporal

noncomputable section

open Classical

/-! ### 1. Free-Group Word Cancellation Helper for Lévy's Master Field -/

lemma levyMasterField_cancel_wordInv_self {r : ℕ} (u S v : FaceWord r) {t : Fin r → ℝ}
    (ht : ∀ i, 0 < t i) :
    levyMasterField (u ++ wordInv S ++ S ++ v) t = levyMasterField (u ++ v) t := by
  induction S generalizing u v with
  | nil => simp [wordInv]
  | cons a S ih =>
    rcases a with ⟨c, b⟩
    have hinv : wordInv ((c, b) :: S) = wordInv S ++ [(c, !b)] := by
      simp [wordInv]
    rw [hinv]
    have hassoc : u ++ (wordInv S ++ [(c, !b)]) ++ ((c, b) :: S) ++ v =
        (u ++ wordInv S) ++ [(c, !b), (c, b)] ++ (S ++ v) := by
      simp [List.append_assoc]
    rw [hassoc]
    have hstep :
        levyMasterField ((u ++ wordInv S) ++ [(c, !b), (c, b)] ++ (S ++ v)) t =
          levyMasterField ((u ++ wordInv S) ++ (S ++ v)) t := by
      cases b
      · exact levyMasterField_cancel_pos_neg (u ++ wordInv S) (S ++ v) c ht
      · exact levyMasterField_cancel_neg_pos (u ++ wordInv S) (S ++ v) c ht
    rw [hstep]
    simpa [List.append_assoc] using ih u v

lemma wordInv_wordInv {r : ℕ} (S : FaceWord r) : wordInv (wordInv S) = S := by
  unfold wordInv
  rw [List.map_reverse, List.map_map]
  have hfn : ((fun l : Fin r × Bool => (l.1, !l.2)) ∘ (fun l : Fin r × Bool => (l.1, !l.2))) = id := by
    funext ⟨c, b⟩; cases b <;> rfl
  rw [hfn, List.map_id, List.reverse_reverse]

lemma levyMasterField_cancel_self_wordInv {r : ℕ} (u S v : FaceWord r) {t : Fin r → ℝ}
    (ht : ∀ i, 0 < t i) :
    levyMasterField (u ++ S ++ wordInv S ++ v) t = levyMasterField (u ++ v) t := by
  have h := levyMasterField_cancel_wordInv_self u (wordInv S) v ht
  rwa [wordInv_wordInv] at h

/-! ### 2. Canonical Bridge `PlanarPiecewiseC1Map → CombinatorialPlanarMap → PlanarGraph` -/

lemma combinatorialPlanarMap_eq {D : Type} [Fintype D] [DecidableEq D]
    {M₁ M₂ : CombinatorialPlanarMap D}
    (hα : M₁.α = M₂.α) (hσ : M₁.σ = M₂.σ)
    (hout : PlanarPiecewiseC1Map.permOrbitCast (congrArg₂ (· * ·) hσ hα) M₁.outerFace = M₂.outerFace) :
    M₁ = M₂ := by
  cases M₁; cases M₂
  dsimp only at hα hσ hout
  subst hα; subst hσ
  simpa [PlanarPiecewiseC1Map.permOrbitCast] using hout

namespace PlanarPiecewiseC1Map

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (P : PlanarPiecewiseC1Map V E)

/-- Canonical `CombinatorialPlanarMap (E × Bool)` derived from the geometric tangent-angle
rotation system of `P`. -/
def toCombinatorialPlanarMap : CombinatorialPlanarMap (E × Bool) where
  nonempty := P.toEmbeddedPiecewiseC1Graph.nonempty_dart
  α := P.toEmbeddedPiecewiseC1Graph.α
  σ := P.toEmbeddedPiecewiseC1Graph.σ
  α_involution := P.toEmbeddedPiecewiseC1Graph.α_involution
  α_no_fixed := P.toEmbeddedPiecewiseC1Graph.α_no_fixed
  connected := P.toEmbeddedPiecewiseC1Graph.dartConnected
  euler_sphere := by
    rw [P.toEmbeddedPiecewiseC1Graph.card_vertexOrbit, P.toEmbeddedPiecewiseC1Graph.card_edgeOrbit]
    exact P.euler_planar
  outerFace := P.outerFace

/-- Exact Green's-theorem area weight on every bounded face of `P.toCombinatorialPlanarMap`. -/
def boundedFaceArea (f : P.toCombinatorialPlanarMap.BoundedFace) : ℝ :=
  P.toEmbeddedPiecewiseC1Graph.faceSignedArea f.1

lemma boundedFaceArea_pos (f : P.toCombinatorialPlanarMap.BoundedFace) :
    0 < P.boundedFaceArea f :=
  P.boundedFace_area_pos f.1 f.2

/-- Canonical triangulated `PlanarGraph` built automatically via `CombinatorialPlanarMap.toPlanarGraph`
with Green's-theorem bounded-face areas. -/
def toPlanarGraph :
    PlanarGraph P.toCombinatorialPlanarMap.numVertices P.toCombinatorialPlanarMap.numEdges
      (P.toCombinatorialPlanarMap.numFaces - 1) :=
  P.toCombinatorialPlanarMap.toPlanarGraph P.boundedFaceArea P.boundedFaceArea_pos

lemma numVertices_eq : P.toCombinatorialPlanarMap.numVertices = Fintype.card V :=
  P.toEmbeddedPiecewiseC1Graph.card_vertexOrbit

lemma numEdges_eq : P.toCombinatorialPlanarMap.numEdges = Fintype.card E :=
  P.toEmbeddedPiecewiseC1Graph.card_edgeOrbit

lemma numFaces_eq : P.toCombinatorialPlanarMap.numFaces = Nat.card P.toEmbeddedPiecewiseC1Graph.Face :=
  rfl

/-- Translate an oriented dart walk `C : List (E × Bool)` in `P` to a `Fin`-indexed edge walk on
`P.toPlanarGraph`. -/
def cycleToFinWalk (C : List (E × Bool)) :
    List (Fin P.toCombinatorialPlanarMap.numEdges × Bool) :=
  C.map P.toCombinatorialPlanarMap.dartToFinStep

lemma vertexOf_eq_symm_dartVertex (d : E × Bool) :
    P.toCombinatorialPlanarMap.vertexOf d =
      P.toEmbeddedPiecewiseC1Graph.vertexOrbitEquiv.symm (P.toEmbeddedPiecewiseC1Graph.dartVertex d) := by
  apply P.toEmbeddedPiecewiseC1Graph.vertexOrbitEquiv.injective
  rw [Equiv.apply_symm_apply]
  rfl

lemma isDartWalk_to_isWalk {u v : V} {C : List (E × Bool)}
    (hC : P.toEmbeddedPiecewiseC1Graph.IsDartWalk u v C) :
    IsWalk P.toCombinatorialPlanarMap.finSrc P.toCombinatorialPlanarMap.finTgt
      (P.toCombinatorialPlanarMap.vertexEquiv (P.toEmbeddedPiecewiseC1Graph.vertexOrbitEquiv.symm u))
      (P.toCombinatorialPlanarMap.vertexEquiv (P.toEmbeddedPiecewiseC1Graph.vertexOrbitEquiv.symm v))
      (P.cycleToFinWalk C) := by
  induction C generalizing u with
  | nil =>
    subst hC; rfl
  | cons d rest ih =>
    refine ⟨?_, ?_⟩
    · rw [P.toCombinatorialPlanarMap.walkStepSrc_dartToFinStep d,
        P.vertexOf_eq_symm_dartVertex d, hC.1]
    · rw [P.toCombinatorialPlanarMap.walkStepTgt_dartToFinStep d,
        P.vertexOf_eq_symm_dartVertex (P.toCombinatorialPlanarMap.α d)]
      exact ih hC.2

lemma isClosedCycle_to_isClosedWalk {v₀ : V} {C : List (E × Bool)}
    (hC : P.toEmbeddedPiecewiseC1Graph.IsClosedCycle v₀ C) :
    IsClosedWalk P.toCombinatorialPlanarMap.finSrc P.toCombinatorialPlanarMap.finTgt
      (P.toCombinatorialPlanarMap.vertexEquiv (P.toEmbeddedPiecewiseC1Graph.vertexOrbitEquiv.symm v₀))
      (P.cycleToFinWalk C) :=
  P.isDartWalk_to_isWalk hC

/-- Lévy's master field `Φ(C)` evaluated on an oriented piecewise-`C¹` closed cycle `C` in `P`. -/
def masterField (C : List (E × Bool)) : ℝ :=
  levyMasterField (P.toPlanarGraph.loopToFaceWord (P.cycleToFinWalk C)) P.toPlanarGraph.area

/-- Finite-`N` `U(N)` multi-loop Wilson expectation on `P` for piecewise-`C¹` cycles `Cs`. -/
def uNLoopExpect (N : ℕ) (Cs : List (List (E × Bool))) : ℂ :=
  uNPlanarLoopExpect N P.toPlanarGraph (Cs.map P.cycleToFinWalk)

/-- Finite-`N` `SU(N)` multi-loop Wilson expectation on `P` for piecewise-`C¹` cycles `Cs`. -/
def suNLoopExpect (N : ℕ) (h2 : 2 ≤ N) (Cs : List (List (E × Bool))) : ℂ :=
  suNPlanarLoopExpect N h2 P.toPlanarGraph (Cs.map P.cycleToFinWalk)

/-! ### 3. Exact Reparametrization and `ISO⁺(2)` Invariance of `masterField` and Finite-`N` Loops -/

lemma toCombinatorialPlanarMap_reparam (ψ : E → C1Reparam) :
    (P.reparam ψ).toCombinatorialPlanarMap = P.toCombinatorialPlanarMap :=
  combinatorialPlanarMap_eq rfl (P.toEmbeddedPiecewiseC1Graph.σ_reparam ψ) (by
    change permOrbitCast (congrArg₂ (· * ·) (P.toEmbeddedPiecewiseC1Graph.σ_reparam ψ) rfl)
      (permOrbitCast (P.toEmbeddedPiecewiseC1Graph.φ_reparam ψ).symm P.outerFace) = P.outerFace
    obtain ⟨d, hd⟩ := permOrbitMk_surjective _ P.outerFace
    rw [← hd, permOrbitCast_mk]
    exact permOrbitCast_mk _ d)

lemma toCombinatorialPlanarMap_translate (a : ℝ × ℝ) :
    (P.translate a).toCombinatorialPlanarMap = P.toCombinatorialPlanarMap :=
  combinatorialPlanarMap_eq rfl rfl (by simp [permOrbitCast]; rfl)

lemma toCombinatorialPlanarMap_rotate (θ : ℝ) :
    (P.rotate θ).toCombinatorialPlanarMap = P.toCombinatorialPlanarMap :=
  combinatorialPlanarMap_eq rfl (P.toEmbeddedPiecewiseC1Graph.σ_rotate θ) (by
    change permOrbitCast (congrArg₂ (· * ·) (P.toEmbeddedPiecewiseC1Graph.σ_rotate θ) rfl)
      (permOrbitCast (P.toEmbeddedPiecewiseC1Graph.φ_rotate θ).symm P.outerFace) = P.outerFace
    obtain ⟨d, hd⟩ := permOrbitMk_surjective _ P.outerFace
    rw [← hd, permOrbitCast_mk]
    exact permOrbitCast_mk _ d)

private lemma invariants_eq_of_map_eq {P₁ P₂ : PlanarPiecewiseC1Map V E}
    (hM : P₁.toCombinatorialPlanarMap = P₂.toCombinatorialPlanarMap)
    (hA : ∀ d : E × Bool,
      P₁.toEmbeddedPiecewiseC1Graph.faceSignedArea (permOrbitMk P₁.toEmbeddedPiecewiseC1Graph.φ d) =
      P₂.toEmbeddedPiecewiseC1Graph.faceSignedArea (permOrbitMk P₂.toEmbeddedPiecewiseC1Graph.φ d)) :
    (∀ C, P₁.masterField C = P₂.masterField C) ∧
    (∀ N Cs, P₁.uNLoopExpect N Cs = P₂.uNLoopExpect N Cs) ∧
    (∀ N h2 Cs, P₁.suNLoopExpect N h2 Cs = P₂.suNLoopExpect N h2 Cs) := by
  have hgen : ∀ (M₁ M₂ : CombinatorialPlanarMap (E × Bool))
      (a₁ : M₁.BoundedFace → ℝ) (ha₁ : ∀ f, 0 < a₁ f)
      (a₂ : M₂.BoundedFace → ℝ) (ha₂ : ∀ f, 0 < a₂ f),
      M₁ = M₂ →
      (∀ d : E × Bool, ∀ (h₁ : permOrbitMk M₁.φ d ≠ M₁.outerFace)
        (h₂ : permOrbitMk M₂.φ d ≠ M₂.outerFace), a₁ ⟨_, h₁⟩ = a₂ ⟨_, h₂⟩) →
      (∀ C : List (E × Bool),
        levyMasterField ((M₁.toPlanarGraph a₁ ha₁).loopToFaceWord (C.map M₁.dartToFinStep))
          (M₁.toPlanarGraph a₁ ha₁).area =
        levyMasterField ((M₂.toPlanarGraph a₂ ha₂).loopToFaceWord (C.map M₂.dartToFinStep))
          (M₂.toPlanarGraph a₂ ha₂).area) ∧
      (∀ (N : ℕ) (Cs : List (List (E × Bool))),
        uNPlanarLoopExpect N (M₁.toPlanarGraph a₁ ha₁) (Cs.map fun C => C.map M₁.dartToFinStep) =
        uNPlanarLoopExpect N (M₂.toPlanarGraph a₂ ha₂) (Cs.map fun C => C.map M₂.dartToFinStep)) ∧
      (∀ (N : ℕ) (h2 : 2 ≤ N) (Cs : List (List (E × Bool))),
        suNPlanarLoopExpect N h2 (M₁.toPlanarGraph a₁ ha₁) (Cs.map fun C => C.map M₁.dartToFinStep) =
        suNPlanarLoopExpect N h2 (M₂.toPlanarGraph a₂ ha₂) (Cs.map fun C => C.map M₂.dartToFinStep)) := by
    intro M₁ M₂ a₁ ha₁ a₂ ha₂ hMeq haeq
    subst hMeq
    have ha_fun : a₁ = a₂ := by
      funext ⟨f, hf⟩
      obtain ⟨d, rfl⟩ := permOrbitMk_surjective _ f
      exact haeq d hf hf
    subst ha_fun
    exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩
  exact hgen P₁.toCombinatorialPlanarMap P₂.toCombinatorialPlanarMap
    P₁.boundedFaceArea P₁.boundedFaceArea_pos P₂.boundedFaceArea P₂.boundedFaceArea_pos
    hM (fun d _ _ => hA d)

/-- **Orientation-preserving `C¹` reparametrization invariance** of Lévy's master field and all
finite-`N` `U(N)`/`SU(N)` Wilson-loop expectations on `P`. -/
theorem reparam_invariance (ψ : E → C1Reparam) :
    (∀ C, (P.reparam ψ).masterField C = P.masterField C) ∧
    (∀ N Cs, (P.reparam ψ).uNLoopExpect N Cs = P.uNLoopExpect N Cs) ∧
    (∀ N h2 Cs, (P.reparam ψ).suNLoopExpect N h2 Cs = P.suNLoopExpect N h2 Cs) :=
  invariants_eq_of_map_eq (P.toCombinatorialPlanarMap_reparam ψ)
    (fun d => P.toEmbeddedPiecewiseC1Graph.faceSignedArea_reparam ψ d)

/-- **Euclidean translation invariance** of Lévy's master field and all finite-`N` expectations. -/
theorem translate_invariance (a : ℝ × ℝ) :
    (∀ C, (P.translate a).masterField C = P.masterField C) ∧
    (∀ N Cs, (P.translate a).uNLoopExpect N Cs = P.uNLoopExpect N Cs) ∧
    (∀ N h2 Cs, (P.translate a).suNLoopExpect N h2 Cs = P.suNLoopExpect N h2 Cs) :=
  invariants_eq_of_map_eq (P.toCombinatorialPlanarMap_translate a)
    (fun d => P.toEmbeddedPiecewiseC1Graph.faceSignedArea_translate a d)

/-- **Euclidean `SO(2)` rotation invariance** of Lévy's master field and all finite-`N`
expectations. -/
theorem rotate_invariance (θ : ℝ) :
    (∀ C, (P.rotate θ).masterField C = P.masterField C) ∧
    (∀ N Cs, (P.rotate θ).uNLoopExpect N Cs = P.uNLoopExpect N Cs) ∧
    (∀ N h2 Cs, (P.rotate θ).suNLoopExpect N h2 Cs = P.suNLoopExpect N h2 Cs) :=
  invariants_eq_of_map_eq (P.toCombinatorialPlanarMap_rotate θ)
    (fun d => P.toEmbeddedPiecewiseC1Graph.faceSignedArea_rotate θ d)

/-! ### 4. Transferred Master-Field Theorems & Universal Bounded-Face Area Law -/

/-- Exact primal/dual spanning-tree duality and `V - E + F = 2` for `P`. -/
theorem primal_dual_tree_duality :
    2 * P.toCombinatorialPlanarMap.numEdges = Fintype.card (E × Bool) ∧
    P.toCombinatorialPlanarMap.primalTree.edgeFinset.card =
      P.toCombinatorialPlanarMap.numVertices - 1 ∧
    Fintype.card P.toCombinatorialPlanarMap.NonTreeEdge =
      P.toCombinatorialPlanarMap.numFaces - 1 ∧
    P.toCombinatorialPlanarMap.dualTree.edgeFinset = Finset.univ ∧
    (∀ e : P.toCombinatorialPlanarMap.NonTreeEdge,
      P.toCombinatorialPlanarMap.faceLeft e.1 ≠ P.toCombinatorialPlanarMap.faceRight e.1) ∧
    (∀ e : P.toCombinatorialPlanarMap.Edge,
      P.toCombinatorialPlanarMap.faceLeft e = P.toCombinatorialPlanarMap.faceRight e →
      e ∈ P.toCombinatorialPlanarMap.primalTree.edgeFinset) :=
  yang_mills_2d_combinatorial_planar_map_master.1 P.toCombinatorialPlanarMap

/-- Exact Haar pushforwards, `SU(2)` Borel measure pushforward, and `Z = 1` for `P`. -/
theorem haar_and_measure_pushforward :
    let Γ := P.toPlanarGraph
    ((∀ {N : ℕ}, 1 ≤ N →
        MeasurePreserving (Γ.lassoMap (G := CompactU N))
          (Measure.pi fun _ => uNHaarMeasure N) (Measure.pi fun _ => uNHaarMeasure N)) ∧
      (∀ N : ℕ,
        MeasurePreserving (Γ.lassoMap (G := CompactSU N))
          (Measure.pi fun _ => suNHaarMeasure N) (Measure.pi fun _ => suNHaarMeasure N)) ∧
      MeasurePreserving (Γ.lassoMap (G := CompactSU 2))
        (Measure.pi fun _ => su2HaarMeasure) (Measure.pi fun _ => su2HaarMeasure)) ∧
    (Measure.map (Γ.lassoMap (G := CompactSU 2)) (ym2DMeasure Γ.toPlanarGraphYM) =
        Measure.pi (fun f => su2HeatKernelMeasure (Γ.area f)) ∧
      IsProbabilityMeasure (ym2DMeasure Γ.toPlanarGraphYM)) ∧
    ((∀ {N : ℕ}, 1 ≤ N → uNPlanarExpect N Γ (fun _ => 1) = 1) ∧
      (∀ {N : ℕ} (h2 : 2 ≤ N), suNPlanarExpect N h2 Γ (fun _ => 1) = 1)) :=
  yang_mills_2d_combinatorial_planar_map_master.2.1 P.toCombinatorialPlanarMap
    P.boundedFaceArea P.boundedFaceArea_pos

/-- Exact Driver reduction, uniform compact-box `O(1 / N²)` convergence, and all-tuple
factorization to `P.masterField` for every finite family of closed piecewise-`C¹` cycles `Cs`. -/
theorem driver_reduction_and_levy_factorization (Cs : List (List (E × Bool)))
    (hclosed : ∀ C ∈ Cs, ∃ v₀ : V, P.toEmbeddedPiecewiseC1Graph.IsClosedCycle v₀ C) :
    let Γ := P.toPlanarGraph
    ((∀ {N : ℕ}, 1 ≤ N →
        P.uNLoopExpect N Cs =
          uNMultiWordExpect N (configOfList ((Cs.map P.cycleToFinWalk).map Γ.loopToFaceWord)) Γ.area) ∧
      (∀ {N : ℕ} (h2 : 2 ≤ N),
        P.suNLoopExpect N h2 Cs =
          suNMultiWordExpect N (configOfList ((Cs.map P.cycleToFinWalk).map Γ.loopToFaceWord)) Γ.area)) ∧
    (∀ {B : ℝ}, 0 < B →
      (∃ C : ℝ, 0 ≤ C ∧ ∀ {A : Fin (P.toCombinatorialPlanarMap.numFaces - 1) → ℝ}
          (hA : ∀ f, 0 < A f ∧ A f ≤ B),
        ∀ {N : ℕ}, 1 ≤ N →
          ‖uNPlanarLoopExpect N (Γ.withAreas A (fun f => (hA f).1)) (Cs.map P.cycleToFinWalk) -
            (Cs.map fun c => (levyMasterField (Γ.loopToFaceWord (P.cycleToFinWalk c)) A : ℂ)).prod‖ ≤
            C / (N : ℝ) ^ 2) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ {A : Fin (P.toCombinatorialPlanarMap.numFaces - 1) → ℝ}
          (hA : ∀ f, 0 < A f ∧ A f ≤ B),
        ∀ {N : ℕ} (h2 : 2 ≤ N),
          ‖suNPlanarLoopExpect N h2 (Γ.withAreas A (fun f => (hA f).1)) (Cs.map P.cycleToFinWalk) -
            (Cs.map fun c => (levyMasterField (Γ.loopToFaceWord (P.cycleToFinWalk c)) A : ℂ)).prod‖ ≤
            C / (N : ℝ) ^ 2)) ∧
    (Tendsto (fun N : ℕ => P.uNLoopExpect N Cs) atTop
        (nhds ((Cs.map fun C => (P.masterField C : ℂ)).prod)) ∧
      Tendsto (fun N : ℕ => if h2 : 2 ≤ N then P.suNLoopExpect N h2 Cs else 0) atTop
        (nhds ((Cs.map fun C => (P.masterField C : ℂ)).prod))) := by
  have hcl : ∀ γ ∈ Cs.map P.cycleToFinWalk,
      ∃ v₀ : Fin P.toCombinatorialPlanarMap.numVertices,
        IsClosedWalk P.toCombinatorialPlanarMap.finSrc P.toCombinatorialPlanarMap.finTgt v₀ γ := by
    intro γ hγ
    rcases List.mem_map.mp hγ with ⟨C, hC, rfl⟩
    rcases hclosed C hC with ⟨v₀, hv₀⟩
    exact ⟨_, P.isClosedCycle_to_isClosedWalk hv₀⟩
  have hM := yang_mills_2d_combinatorial_planar_map_master.2.2.1 P.toCombinatorialPlanarMap
    P.boundedFaceArea P.boundedFaceArea_pos (Cs.map P.cycleToFinWalk) hcl
  simpa only [List.map_map, Function.comp_def, uNLoopExpect, suNLoopExpect, masterField,
    toPlanarGraph] using hM

/-- Explicit `O(1 / N²)` two-loop covariance decay for any pair of closed piecewise-`C¹` cycles. -/
theorem twoLoop_cov_rate {v₁ v₂ : V} {C₁ C₂ : List (E × Bool)}
    (h₁ : P.toEmbeddedPiecewiseC1Graph.IsClosedCycle v₁ C₁)
    (h₂ : P.toEmbeddedPiecewiseC1Graph.IsClosedCycle v₂ C₂) :
    (∃ K : ℝ, 0 ≤ K ∧ ∀ {N : ℕ}, 1 ≤ N →
      ‖P.uNLoopExpect N [C₁, C₂] - P.uNLoopExpect N [C₁] * P.uNLoopExpect N [C₂]‖ ≤
        K / (N : ℝ) ^ 2) ∧
    (∃ K : ℝ, 0 ≤ K ∧ ∀ {N : ℕ} (h2 : 2 ≤ N),
      ‖P.suNLoopExpect N h2 [C₁, C₂] - P.suNLoopExpect N h2 [C₁] * P.suNLoopExpect N h2 [C₂]‖ ≤
        K / (N : ℝ) ^ 2) :=
  yang_mills_2d_combinatorial_planar_map_master.2.2.2.1 P.toCombinatorialPlanarMap
    P.boundedFaceArea P.boundedFaceArea_pos
    (P.isClosedCycle_to_isClosedWalk h₁) (P.isClosedCycle_to_isClosedWalk h₂)

/-- **Universal Bounded-Face Area Law:**
for every peeled bounded face `i` of `P`, Lévy's master field evaluated on the counterclockwise
boundary cycle of face `i` equals `Real.exp (-P.boundedFaceArea (peeledFace i) / 2)`. -/
theorem masterField_peeledFaceBoundary
    (i : Fin (P.toCombinatorialPlanarMap.numFaces - 1)) :
    P.masterField (permOrbitList P.toEmbeddedPiecewiseC1Graph.φ
      (P.toCombinatorialPlanarMap.peeledAnchorDart i)) =
      Real.exp (-P.toPlanarGraph.area i / 2) := by
  let Γ := P.toPlanarGraph
  let S := Γ.expandNonTreeWord (Γ.faceSuffix i)
  have hwalk : P.cycleToFinWalk
      (permOrbitList P.toEmbeddedPiecewiseC1Graph.φ (P.toCombinatorialPlanarMap.peeledAnchorDart i)) =
      Γ.faceBoundary i := rfl
  have hword : Γ.loopToFaceWord (Γ.faceBoundary i) = [(i, true)] ++ wordInv S ++ S := by
    unfold PlanarGraph.loopToFaceWord
    rw [Γ.faceBoundary_nonTree i]
    have hpre : Γ.facePrefix i = [] := rfl
    rw [hpre, List.nil_append, Γ.expandNonTreeWord_append, Γ.expandNonTreeWord_cons,
      Γ.expandNonTreeWord_nil, List.append_nil]
    rw [Γ.nonTreeToFaceWord_eq i, hpre, Γ.expandNonTreeWord_nil]
    cases hsign : Γ.faceSign i
    · simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil, wordInv, List.reverse_append,
        List.reverse_singleton, List.map_cons, Bool.not_false, List.singleton_append,
        List.map_reverse]
      rfl
    · simp only [↓reduceIte, wordInv, List.reverse_nil, List.map_nil, List.nil_append]
      simp [S]
  unfold masterField
  change levyMasterField (Γ.loopToFaceWord (P.cycleToFinWalk _)) Γ.area = _
  rw [hwalk, hword]
  have hcancel := levyMasterField_cancel_wordInv_self [(i, true)] S [] Γ.area_pos
  rw [List.append_nil, List.append_nil] at hcancel
  rw [hcancel, levyMasterField_single]

end PlanarPiecewiseC1Map

end

end SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
