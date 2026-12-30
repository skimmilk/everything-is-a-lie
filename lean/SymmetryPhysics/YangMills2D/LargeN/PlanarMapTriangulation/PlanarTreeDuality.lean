/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PlanarMapTriangulation.CombinatorialPlanarMap
import SymmetryPhysics.YangMills2D.LargeN.PlanarMapTriangulation.MultigraphSpanningTree

/-!
# Primal Spanning Tree, Dual Spanning Tree, and von Staudt's Planar Duality

For any finite connected combinatorial planar map `M : CombinatorialPlanarMap D` (handling
arbitrary self-loops, parallel edges, bridges, and trees with `F = 1` uniformly):

1. **Primal Spanning Tree (`primalTree`):** builds a rooted spanning tree `T ⊆ M.Edge` with
   `|T| = |V| - 1` (`card_primalTree_edges`), unique root-to-vertex tree paths, and acyclicity.
2. **Euler Complementary Count (`card_nonTreeEdge`):** Euler's sphere formula `|V| - |E| + |F| = 2`
   gives `|E \ T| = |F| - 1`.
3. **Dual Connectivity (`dualNonTreeConnected`):** using `faceOf (σ d) = faceOf (α d)` and
   `even_flips_of_perm`, any face cut avoided by `E \ T` yields a nonempty even-degree edge subset
   of `T`, contradicting `primalTree.no_even_subset`.
4. **von Staudt's Dual Spanning Tree (`dualTree`, `dualTree_edgeFinset_eq_univ`,
   `nonTreeEdge_distinct_faces`, `bridge_mem_primalTree`):** every non-tree edge belongs to the
   dual spanning tree `T*` rooted at `M.outerFace`, every non-tree edge separates two distinct
   faces, and every bridge (edge with the same face on both sides) automatically belongs to `T`.
-/

namespace SymmetryPhysics.YangMills2D.PlanarMapTriangulation

namespace CombinatorialPlanarMap

noncomputable section Duality

open Classical

variable {D : Type} [Fintype D] [DecidableEq D] (M : CombinatorialPlanarMap D)

/-- Chosen root vertex of `M` (from `M.nonempty`). -/
noncomputable def rootVertex : M.Vertex :=
  M.vertexOf (Classical.choice M.nonempty)

/-- The primal graph `(M.Vertex, M.Edge)` of a connected combinatorial planar map is connected. -/
theorem primalConnected : MGConnected M.srcEdge M.tgtEdge := by
  intro u v
  rcases permOrbitMk_surjective M.σ u with ⟨d₁, rfl⟩
  rcases permOrbitMk_surjective M.σ v with ⟨d₂, rfl⟩
  change ∃ w, IsMGWalk M.srcEdge M.tgtEdge (M.vertexOf d₁) (M.vertexOf d₂) w
  refine Relation.ReflTransGen.head_induction_on (M.connected d₁ d₂) ⟨[], rfl⟩ ?_
  intro a b hab _ ⟨w, hw⟩
  rcases hab with rfl | rfl
  · refine ⟨(M.edgeOf a, M.dartDir a) :: w, ?_, ?_⟩
    · simp only [mgWalkSrc]
      have h1 := M.vertexOf_dartEquiv_inv (M.dartEquivEdgeBool a)
      rw [M.dartEquivEdgeBool.symm_apply_apply] at h1
      exact h1.symm
    · have ht : mgWalkTgt M.srcEdge M.tgtEdge (M.edgeOf a, M.dartDir a) = M.vertexOf (M.α a) := by
        simp only [mgWalkTgt]
        have h1 := M.vertexOf_α_dartEquiv_inv (M.dartEquivEdgeBool a)
        rw [M.dartEquivEdgeBool.symm_apply_apply] at h1
        exact h1.symm
      rw [ht]; exact hw
  · rw [M.vertexOf_σ] at hw
    exact ⟨w, hw⟩

/-- Rooted primal spanning tree `T` constructed automatically from `M` (zero tree input). -/
noncomputable def primalTreePair :
    { T : PartialTree M.srcEdge M.tgtEdge M.rootVertex // T.discovered = Finset.univ } :=
  buildSpanningTree M.primalConnected M.rootVertex

/-- The primal spanning tree `T` of `M`. -/
noncomputable def primalTree : PartialTree M.srcEdge M.tgtEdge M.rootVertex :=
  M.primalTreePair.1

lemma primalTree_discovered : M.primalTree.discovered = Finset.univ :=
  M.primalTreePair.2

/-- The number of primal spanning-tree edges is `|V| - 1`. -/
theorem card_primalTree_edges : M.primalTree.edgeFinset.card = M.numVertices - 1 := by
  have h1 := M.primalTree.discovered_card
  rw [M.primalTree_discovered, Finset.card_univ, ← Nat.card_eq_fintype_card] at h1
  rw [M.primalTree.edgeFinset_card]
  change M.numVertices = M.primalTree.steps.length + 1 at h1
  omega

/-- Subtype of non-tree edges `E \ T`. -/
abbrev NonTreeEdge : Type := { e : M.Edge // e ∉ M.primalTree.edgeFinset }

/-- By Euler's sphere formula `|V| - |E| + |F| = 2`, there are exactly `|F| - 1` non-tree edges. -/
theorem card_nonTreeEdge : Fintype.card M.NonTreeEdge = M.numFaces - 1 := by
  have hcard : Fintype.card M.NonTreeEdge = M.numEdges - M.primalTree.edgeFinset.card := by
    rw [Fintype.card_subtype_compl, ← Nat.card_eq_fintype_card (α := M.Edge), Fintype.card_coe]
    rfl
  have hT := M.card_primalTree_edges
  have heul := M.euler_nat
  have hv := M.numVertices_pos
  have hf := M.numFaces_pos
  omega

/-- Dual-graph endpoints of a non-tree edge `e ∈ E \ T`. -/
noncomputable def dualSrc (e : M.NonTreeEdge) : M.Face := M.faceLeft e.1
noncomputable def dualTgt (e : M.NonTreeEdge) : M.Face := M.faceRight e.1

/-- Dart-degree equality: for any edge subset `C ⊆ M.Edge` and vertex `v`, the number of darts
at `v` belonging to edges in `C` equals `|{e ∈ C | src e = v}| + |{e ∈ C | tgt e = v}|`. -/
lemma dartDegree_eq_sum_filter (C : Finset M.Edge) (v : M.Vertex) :
    (Finset.univ.filter fun d : D => M.vertexOf d = v ∧ M.edgeOf d ∈ C).card =
      (C.filter fun e => M.srcEdge e = v).card + (C.filter fun e => M.tgtEdge e = v).card := by
  let L := Finset.univ.filter fun d : D => M.vertexOf d = v ∧ M.edgeOf d ∈ C
  let A := C.filter fun e => M.srcEdge e = v
  let B := C.filter fun e => M.tgtEdge e = v
  rw [← Fintype.card_coe L, ← Fintype.card_coe A, ← Fintype.card_coe B, ← Fintype.card_sum]
  refine Fintype.card_congr
    { toFun := fun ⟨d, hd⟩ =>
        have hd' : M.vertexOf d = v ∧ M.edgeOf d ∈ C := (Finset.mem_filter.mp hd).2
        if hb : M.dartDir d = true then
          Sum.inl ⟨M.edgeOf d, Finset.mem_filter.mpr ⟨hd'.2, by
            have h1 := M.vertexOf_dartEquiv_inv (M.dartEquivEdgeBool d)
            rw [M.dartEquivEdgeBool.symm_apply_apply] at h1
            have hsrc : M.vertexOf d = M.srcEdge (M.edgeOf d) := by
              simpa [dartEquivEdgeBool, hb] using h1
            exact hsrc.symm.trans hd'.1⟩⟩
        else
          Sum.inr ⟨M.edgeOf d, Finset.mem_filter.mpr ⟨hd'.2, by
            have h1 := M.vertexOf_dartEquiv_inv (M.dartEquivEdgeBool d)
            rw [M.dartEquivEdgeBool.symm_apply_apply] at h1
            have hbf : M.dartDir d = false := Bool.eq_false_iff.mpr hb
            have htgt : M.vertexOf d = M.tgtEdge (M.edgeOf d) := by
              simpa [dartEquivEdgeBool, hbf] using h1
            exact htgt.symm.trans hd'.1⟩⟩
      invFun := Sum.elim
        (fun ⟨e, he⟩ => ⟨M.repDart e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp he).2, by simp [(Finset.mem_filter.mp he).1]⟩⟩)
        (fun ⟨e, he⟩ => ⟨M.α (M.repDart e), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp he).2, by simp [(Finset.mem_filter.mp he).1]⟩⟩)
      left_inv := fun ⟨d, hd⟩ => by
        dsimp only
        by_cases hb : M.dartDir d = true
        · rw [dif_pos hb]
          apply Subtype.ext
          have h := M.dartEquiv_symm_toFun d
          simpa [hb] using h
        · rw [dif_neg hb]
          apply Subtype.ext
          have hbf : M.dartDir d = false := Bool.eq_false_iff.mpr hb
          have h := M.dartEquiv_symm_toFun d
          simpa [hbf] using h
      right_inv := fun x => by
        rcases x with ⟨e, he⟩ | ⟨e, he⟩
        · simp only [Sum.elim_inl, edgeOf_repDart]
          have hd : M.dartDir (M.repDart e) = true := by
            unfold dartDir; rw [M.edgeOf_repDart, decide_eq_true rfl]
          simp [hd]
        · simp only [Sum.elim_inr, edgeOf_α, edgeOf_repDart]
          have hd : M.dartDir (M.α (M.repDart e)) = false := by
            unfold dartDir; rw [M.edgeOf_α, M.edgeOf_repDart, decide_eq_false (M.α_no_fixed _)]
          simp [hd] }

/-- **Dual Connectivity Theorem (von Staudt Core):**
the complementary edges `E \ T` connect all faces `M.Face` in the dual graph. -/
theorem dualNonTreeConnected : MGConnected M.dualSrc M.dualTgt := by
  let reach (f₁ f₂ : M.Face) : Prop := ∃ w, IsMGWalk M.dualSrc M.dualTgt f₁ f₂ w
  have hreach_refl : ∀ f, reach f f := fun f => ⟨[], rfl⟩
  have hreach_trans : ∀ {f₁ f₂ f₃}, reach f₁ f₂ → reach f₂ f₃ → reach f₁ f₃ :=
    fun ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ => ⟨w₁ ++ w₂, isMGWalk_append h₁ h₂⟩
  have hreach_symm : ∀ {f₁ f₂}, reach f₁ f₂ → reach f₂ f₁ := by
    intro f₁ f₂ ⟨w, hw⟩
    induction w generalizing f₁ with
    | nil => exact ⟨[], hw.symm⟩
    | cons s w ih =>
      obtain ⟨w', hw'⟩ := ih hw.2
      have hstep : IsMGWalk M.dualSrc M.dualTgt (mgWalkTgt M.dualSrc M.dualTgt s)
          (mgWalkSrc M.dualSrc M.dualTgt s) [(s.1, !s.2)] := by
        rcases s with ⟨e, b⟩; cases b <;> simp [IsMGWalk, mgWalkSrc, mgWalkTgt]
      exact ⟨w' ++ [(s.1, !s.2)], isMGWalk_append hw' (hw.1 ▸ hstep)⟩
  have hall : ∀ f : M.Face, reach M.outerFace f := by
    let A : Finset M.Face := Finset.univ.filter fun f => reach M.outerFace f
    by_contra hnotall
    push Not at hnotall
    rcases hnotall with ⟨fOut, hfOut⟩
    have hA_outer : M.outerFace ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach_refl _⟩
    have hA_fOut : fOut ∉ A := by simp [A, hfOut]
    let C : Finset M.Edge := Finset.univ.filter fun e =>
      decide (M.faceLeft e ∈ A) ≠ decide (M.faceRight e ∈ A)
    have hC_sub_T : ∀ e ∈ C, e ∈ M.primalTree.steps.map Prod.snd := by
      intro e heC
      rw [← M.primalTree.mem_edgeFinset_iff]
      by_contra hnotT
      have hne := (Finset.mem_filter.mp heC).2
      let eNT : M.NonTreeEdge := ⟨e, hnotT⟩
      have hstep_lr : reach (M.faceLeft e) (M.faceRight e) :=
        ⟨[(eNT, true)], rfl, rfl⟩
      have hstep_rl : reach (M.faceRight e) (M.faceLeft e) :=
        ⟨[(eNT, false)], rfl, rfl⟩
      have hiff : M.faceLeft e ∈ A ↔ M.faceRight e ∈ A := by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => hreach_trans h hstep_lr, fun h => hreach_trans h hstep_rl⟩
      exact hne (by simp [hiff])
    have hmem_C_iff : ∀ d : D,
        M.edgeOf d ∈ C ↔ (decide (M.faceOf d ∈ A) ≠ decide (M.faceOf (M.σ d) ∈ A)) := by
      intro d
      rw [M.faceOf_σ d]
      simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hrep : d = M.repDart (M.edgeOf d)
      · rw [faceLeft, faceRight, ← hrep]
      · have hd : d = M.α (M.repDart (M.edgeOf d)) := by
          rcases (M.edgeOf_eq_iff d (M.repDart (M.edgeOf d))).mp
              (M.edgeOf_repDart (M.edgeOf d)).symm with h1 | h2
          · exact absurd h1 hrep
          · exact h2
        have hαd : M.α d = M.repDart (M.edgeOf d) := by
          conv_lhs => rw [hd]
          exact M.α_involution _
        rw [faceLeft, faceRight, ← hαd, M.α_involution]
        exact ne_comm
    have hC_even : ∀ v : M.Vertex,
        Even ((C.filter fun e => M.srcEdge e = v).card +
          (C.filter fun e => M.tgtEdge e = v).card) := by
      intro v
      rw [← M.dartDegree_eq_sum_filter C v]
      let X := { d : D // M.vertexOf d = v }
      let π : Equiv.Perm X :=
        { toFun := fun ⟨d, hd⟩ => ⟨M.σ d, by rw [M.vertexOf_σ, hd]⟩
          invFun := fun ⟨d, hd⟩ => ⟨M.σ.symm d, by
            have h1 : M.vertexOf (M.σ (M.σ.symm d)) = M.vertexOf (M.σ.symm d) :=
              M.vertexOf_σ (M.σ.symm d)
            rw [M.σ.apply_symm_apply] at h1
            exact h1.symm.trans hd⟩
          left_inv := fun ⟨d, _⟩ => Subtype.ext (M.σ.symm_apply_apply d)
          right_inv := fun ⟨d, _⟩ => Subtype.ext (M.σ.apply_symm_apply d) }
      let P : X → Bool := fun x => decide (M.faceOf x.1 ∈ A)
      have hcard_eq : (Finset.univ.filter fun d : D => M.vertexOf d = v ∧ M.edgeOf d ∈ C).card =
          (Finset.univ.filter fun x : X => P x ≠ P (π x)).card := by
        refine Finset.card_bij (fun d hd => ⟨d, (Finset.mem_filter.mp hd).2.1⟩) ?_ ?_ ?_
        · intro d hd
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
          exact (hmem_C_iff d).mp hd.2
        · intro d₁ _ d₂ _ h; exact congrArg Subtype.val h
        · intro ⟨d, hd⟩ hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd, (hmem_C_iff d).mpr hx⟩, rfl⟩
      rw [hcard_eq]
      exact even_flips_of_perm π P
    have hC_empty : C = ∅ := M.primalTree.no_even_subset C hC_sub_T hC_even
    rcases permOrbitMk_surjective M.φ M.outerFace with ⟨d₁, hd₁⟩
    rcases permOrbitMk_surjective M.φ fOut with ⟨d₂, hd₂⟩
    have h1 : M.faceOf d₁ ∈ A := by rwa [show M.faceOf d₁ = M.outerFace from hd₁]
    have h2 : M.faceOf d₂ ∉ A := by rwa [show M.faceOf d₂ = fOut from hd₂]
    have hex_cut : ∃ d : D, decide (M.faceOf d ∈ A) ≠ decide (M.faceOf (M.α d) ∈ A) := by
      refine Relation.ReflTransGen.head_induction_on (M.connected_α_φ d₁ d₂)
        (fun h1' => absurd h1' h2) ?_ h1
      intro a b hab _ ih ha
      rcases hab with rfl | rfl
      · by_cases hb : M.faceOf (M.α a) ∈ A
        · exact ih hb
        · exact ⟨a, by simp [ha, hb]⟩
      · exact ih (by rwa [M.faceOf_φ])
    rcases hex_cut with ⟨d, hd⟩
    have heC : M.edgeOf d ∈ C := by
      rw [hmem_C_iff d, M.faceOf_σ d]; exact hd
    rw [hC_empty] at heC
    exact nomatch heC
  intro f₁ f₂
  exact hreach_trans (hreach_symm (hall f₁)) (hall f₂)

/-- Dual spanning tree `T*` rooted at `M.outerFace` built on the non-tree edges `E \ T`. -/
noncomputable def dualTreePair :
    { T : PartialTree M.dualSrc M.dualTgt M.outerFace // T.discovered = Finset.univ } :=
  buildSpanningTree M.dualNonTreeConnected M.outerFace

/-- The dual spanning tree `T*` of `M`. -/
noncomputable def dualTree : PartialTree M.dualSrc M.dualTgt M.outerFace :=
  M.dualTreePair.1

lemma dualTree_discovered : M.dualTree.discovered = Finset.univ :=
  M.dualTreePair.2

/-- The dual spanning tree has `|F| - 1` steps. -/
theorem dualTree_steps_length : M.dualTree.steps.length = M.numFaces - 1 := by
  have h1 := M.dualTree.discovered_card
  rw [M.dualTree_discovered, Finset.card_univ, ← Nat.card_eq_fintype_card] at h1
  change M.numFaces = M.dualTree.steps.length + 1 at h1
  omega

/-- **von Staudt's Planar Spanning-Tree Duality:**
every non-tree edge `e ∈ E \ T` belongs to the dual spanning tree `T*`. -/
theorem dualTree_edgeFinset_eq_univ : M.dualTree.edgeFinset = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [M.dualTree.edgeFinset_card, M.dualTree_steps_length, M.card_nonTreeEdge]

/-- Every non-tree edge separates two strictly distinct faces (`faceLeft e ≠ faceRight e`). -/
theorem nonTreeEdge_distinct_faces (e : M.NonTreeEdge) :
    M.faceLeft e.1 ≠ M.faceRight e.1 := by
  have he : e ∈ M.dualTree.steps.map Prod.snd := by
    rw [← M.dualTree.mem_edgeFinset_iff, M.dualTree_edgeFinset_eq_univ]
    exact Finset.mem_univ e
  rcases List.mem_map.mp he with ⟨p, hp, rfl⟩
  rcases List.mem_iff_getElem.mp hp with ⟨k, hk, rfl⟩
  exact M.dualTree.edge_src_ne_tgt hk

/-- **Automatic Bridge Inclusion:** every bridge (edge having the same face on both sides)
automatically belongs to the primal spanning tree `T`. -/
theorem bridge_mem_primalTree {e : M.Edge} (hbridge : M.faceLeft e = M.faceRight e) :
    e ∈ M.primalTree.edgeFinset := by
  by_contra hnot
  exact M.nonTreeEdge_distinct_faces ⟨e, hnot⟩ hbridge

end Duality

end CombinatorialPlanarMap

end SymmetryPhysics.YangMills2D.PlanarMapTriangulation
