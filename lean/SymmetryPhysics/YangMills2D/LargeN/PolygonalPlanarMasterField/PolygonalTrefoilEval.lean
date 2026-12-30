/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PolygonalPlanarMasterField.PolygonalFaceEval

/-!
# Spanning-Tree-Independent Evaluation for Trefoil-Shadow Planar Maps

Proves `PlanarPiecewiseC1Map.masterField_trefoilShadow`: on any planar piecewise-`C¹` map
containing a central triangular face `f_c` (area `t > 0`, boundary `[t₁, t₂, t₃]`) surrounded by
three distinct petal faces `f₁, f₂, f₃` (areas `p₁, p₂, p₃ > 0`, boundaries `O_k ++ [α t_k]`, with
every opposite dart of `O_k` lying in `outerFace`), the master field evaluated on the canonical
trefoil-shadow walk `O₁ ++ [t₂] ++ O₃ ++ [t₁] ++ O₂ ++ [t₃]` equals
`Real.exp (-(p₁ + p₂ + p₃) / 2 - t) * (1 - t)`, independent of the spanning tree and peeling order.
-/

namespace SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

open scoped BigOperators Real
open SymmetryPhysics.YangMills2D.LevyMasterField
open SymmetryPhysics.YangMills2D.PlanarGraphReduction
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

noncomputable section

open Classical

namespace PlanarPiecewiseC1Map

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (P : PlanarPiecewiseC1Map V E)

/-- Helper: if `w` contains `a` once at the start (`[(a, true)] ++ rest`, with `a ∉ rest`),
`levyMasterField ([(a, true)] ++ rest) t = Real.exp (-t a / 2) * levyMasterField rest t`. -/
private lemma levyMasterField_cons_fresh {r : ℕ} (a : Fin r) (b : Bool) (rest : FaceWord r)
    (t : Fin r → ℝ) (hfresh : ∀ x ∈ rest, x.1 ≠ a) :
    levyMasterField ((a, b) :: rest) t = Real.exp (-t a / 2) * levyMasterField rest t := by
  have h := levyMasterField_insert_fresh a b [] rest t (by simpa using hfresh)
  simpa using h

/-- Helper: algebraic evaluation of the four spanning-tree subcases of the trefoil-shadow word
`[(i₁, true)] ++ w₁ ++ w₂ ++ u₃ ++ w₁ ++ u₂ ++ w₃` where
`w₁ = [(i_c, true)] ++ wordInv w₃ ++ wordInv w₂` and `(u_k, w_k)` is either `([(i_k, true)], [])`
or `([], [(i_k, false)])` for `k ∈ {2, 3}`. -/
private lemma levyMasterField_trefoil_word {r : ℕ} (i_c i₁ i₂ i₃ : Fin r)
    (t : Fin r → ℝ) (ht : ∀ i, 0 < t i)
    (h_c1 : i_c ≠ i₁) (h_c2 : i_c ≠ i₂) (h_c3 : i_c ≠ i₃)
    (h_12 : i₁ ≠ i₂) (h_13 : i₁ ≠ i₃) (h_23 : i₂ ≠ i₃)
    (u₂ w₂ u₃ w₃ : FaceWord r)
    (h2 : (u₂ = [(i₂, true)] ∧ w₂ = []) ∨ (u₂ = [] ∧ w₂ = [(i₂, false)]))
    (h3 : (u₃ = [(i₃, true)] ∧ w₃ = []) ∨ (u₃ = [] ∧ w₃ = [(i₃, false)])) :
    let w₁ := [(i_c, true)] ++ wordInv w₃ ++ wordInv w₂
    levyMasterField ([(i₁, true)] ++ w₁ ++ w₂ ++ u₃ ++ w₁ ++ u₂ ++ w₃) t =
      Real.exp (-(t i₁ + t i₂ + t i₃) / 2 - t i_c) * (1 - t i_c) := by
  intro w₁
  have hexp_combine :
      Real.exp (-t i₁ / 2) * (Real.exp (-t i₂ / 2) * (Real.exp (-t i₃ / 2) *
        ((1 - t i_c) * Real.exp (-t i_c)))) =
      Real.exp (-(t i₁ + t i₂ + t i₃) / 2 - t i_c) * (1 - t i_c) := by
    have hsum : -(t i₁ + t i₂ + t i₃) / 2 - t i_c =
        (-t i₁ / 2 + (-t i₂ / 2 + (-t i₃ / 2 + -t i_c))) := by ring
    rw [hsum, Real.exp_add, Real.exp_add, Real.exp_add]; ring
  -- Helper to evaluate `[i₁⁺, i_c⁺, i₃⁺, i_c⁺, i₂⁺]`.
  have hbase : levyMasterField
      [(i₁, true), (i_c, true), (i₃, true), (i_c, true), (i₂, true)] t =
      Real.exp (-(t i₁ + t i₂ + t i₃) / 2 - t i_c) * (1 - t i_c) := by
    rw [levyMasterField_cons_fresh i₁ true _ t (by simp [h_c1, h_13.symm, h_12.symm])]
    have h2' := levyMasterField_insert_fresh i₂ true
      [(i_c, true), (i₃, true), (i_c, true)] [] t (by simp [h_c2, h_23.symm])
    simp only [List.append_nil, List.cons_append, List.nil_append] at h2'
    rw [h2']
    have h3' := levyMasterField_insert_fresh i₃ true
      [(i_c, true)] [(i_c, true)] t (by simp [h_c3])
    simp only [List.cons_append, List.nil_append] at h3'
    rw [h3', levyMasterField_double_self]
    exact hexp_combine
  -- Helper to evaluate `[i₁⁺, i_c⁺, i₃⁺, i_c⁺, i₃⁺, i₂⁺, i₃⁻]`.
  have hcase3B : levyMasterField
      [(i₁, true), (i_c, true), (i₃, true), (i_c, true), (i₃, true), (i₂, true), (i₃, false)] t =
      Real.exp (-(t i₁ + t i₂ + t i₃) / 2 - t i_c) * (1 - t i_c) := by
    rw [levyMasterField_cons_fresh i₁ true _ t (by simp [h_c1, h_13.symm, h_12.symm])]
    have h2' := levyMasterField_insert_fresh i₂ true
      [(i_c, true), (i₃, true), (i_c, true), (i₃, true)] [(i₃, false)] t
      (by simp [h_c2, h_23.symm])
    simp only [List.cons_append, List.nil_append] at h2'
    rw [h2']
    have hcancel := levyMasterField_cancel_wordInv_self
      [(i_c, true), (i₃, true), (i_c, true)] [(i₃, false)] [] ht
    simp only [wordInv, List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons,
      List.map_nil, Bool.not_false, List.cons_append, List.append_nil] at hcancel
    rw [hcancel]
    have h3' := levyMasterField_insert_fresh i₃ true
      [(i_c, true)] [(i_c, true)] t (by simp [h_c3])
    simp only [List.cons_append, List.nil_append] at h3'
    rw [h3', levyMasterField_double_self]
    exact hexp_combine
  rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · -- (2A, 3A)
    simpa [w₁, wordInv] using hbase
  · -- (2A, 3B)
    simpa [w₁, wordInv] using hcase3B
  · -- (2B, 3A)
    have hsimp : [(i₁, true)] ++ w₁ ++ [(i₂, false)] ++ [(i₃, true)] ++ w₁ ++ [] ++ [] =
        [(i₁, true), (i_c, true)] ++ wordInv [(i₂, false)] ++ [(i₂, false)] ++
        [(i₃, true), (i_c, true), (i₂, true)] := by simp [w₁, wordInv]
    rw [hsimp]
    have hc := levyMasterField_cancel_wordInv_self [(i₁, true), (i_c, true)] [(i₂, false)]
      [(i₃, true), (i_c, true), (i₂, true)] ht
    simp only [List.append_assoc] at hc ⊢
    rw [hc]
    simpa [List.append_assoc] using hbase
  · -- (2B, 3B)
    have hsimp : [(i₁, true)] ++ w₁ ++ [(i₂, false)] ++ [] ++ w₁ ++ [] ++ [(i₃, false)] =
        [(i₁, true), (i_c, true), (i₃, true)] ++ wordInv [(i₂, false)] ++ [(i₂, false)] ++
        [(i_c, true), (i₃, true), (i₂, true), (i₃, false)] := by simp [w₁, wordInv]
    rw [hsimp]
    have hc := levyMasterField_cancel_wordInv_self [(i₁, true), (i_c, true), (i₃, true)]
      [(i₂, false)] [(i_c, true), (i₃, true), (i₂, true), (i₃, false)] ht
    simp only [List.append_assoc] at hc ⊢
    rw [hc]
    simpa [List.append_assoc] using hcase3B

/-- Helper for petal `k ∈ {2, 3}` when `peeledAnchorDart i_c = t₁`: determines `(dartListWord P O_k,
dartListWord P [t_k])` as either `([(i_k, true)], [])` or `([], [(i_k, false)])`. -/
private lemma petal_word_dichotomy
    {i_c i_k : Fin (P.toCombinatorialPlanarMap.numFaces - 1)}
    {f_c f_k : P.toEmbeddedPiecewiseC1Graph.Face}
    {t_k : E × Bool} {O_k : List (E × Bool)}
    (hi_c : (P.toCombinatorialPlanarMap.peeledFace i_c).1 = f_c)
    (hi_k : (P.toCombinatorialPlanarMap.peeledFace i_k).1 = f_k)
    (ht_ne_anchor : t_k ≠ P.toCombinatorialPlanarMap.peeledAnchorDart i_c)
    (ht_face : permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ t_k = f_c)
    (hαt_face : permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ (P.toEmbeddedPiecewiseC1Graph.α t_k) = f_k)
    (hcov_k : ∀ d, permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ d = f_k →
      d ∈ O_k ∨ d = P.toEmbeddedPiecewiseC1Graph.α t_k)
    (hface_k : ∀ d ∈ O_k, permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ d = f_k ∧
      permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ (P.toEmbeddedPiecewiseC1Graph.α d) = P.outerFace)
    (hcyc_k : ∀ U V d, d ∈ O_k → O_k = U ++ [d] ++ V →
      (permOrbitList P.toEmbeddedPiecewiseC1Graph.φ d).tail =
        V ++ [P.toEmbeddedPiecewiseC1Graph.α t_k] ++ U)
    (htail_αt : (permOrbitList P.toEmbeddedPiecewiseC1Graph.φ
      (P.toEmbeddedPiecewiseC1Graph.α t_k)).tail = O_k) :
    (dartListWord P O_k = [(i_k, true)] ∧ dartListWord P [t_k] = []) ∨
    (dartListWord P O_k = [] ∧ dartListWord P [t_k] = [(i_k, false)]) := by
  let M := P.toCombinatorialPlanarMap
  have hαα : ∀ d : E × Bool, P.toEmbeddedPiecewiseC1Graph.α (P.toEmbeddedPiecewiseC1Graph.α d) = d := by
    rintro ⟨_, dir⟩; cases dir <;> rfl
  rcases hcov_k (M.peeledAnchorDart i_k) ((M.faceOf_peeledAnchorDart i_k).trans hi_k) with hO | hα
  · left
    have hαt_ne_anch : P.toEmbeddedPiecewiseC1Graph.α t_k ≠ M.peeledAnchorDart i_k := by
      intro heq
      have hα_out : permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ
          (P.toEmbeddedPiecewiseC1Graph.α (M.peeledAnchorDart i_k)) = P.outerFace :=
        (hface_k _ hO).2
      rw [← heq, hαα, ht_face] at hα_out
      exact (M.peeledFace i_c).2 (hi_c.trans hα_out)
    have hwt : dartListWord P [t_k] = [] := by
      refine dartListWord_eq_nil_of_not_anchor P t_k fun j => ⟨?_, ?_⟩
      · intro heq
        have hfj : (M.peeledFace j).1 = (M.peeledFace i_c).1 := by
          rw [← M.faceOf_peeledAnchorDart j, ← heq, hi_c]; exact ht_face
        exact ht_ne_anchor (by rw [heq, M.peeledFace_injective (Subtype.ext hfj)])
      · intro heq
        have h1 : P.toEmbeddedPiecewiseC1Graph.α t_k = M.peeledAnchorDart j := by
          rw [heq, hαα]
        have hfj : (M.peeledFace j).1 = (M.peeledFace i_k).1 := by
          rw [← M.faceOf_peeledAnchorDart j, ← h1, hi_k]; exact hαt_face
        exact hαt_ne_anch (by rw [h1, M.peeledFace_injective (Subtype.ext hfj)])
    have hwO : dartListWord P O_k = [(i_k, true)] := by
      have h := dartListWord_outerChain_hit P (R := [P.toEmbeddedPiecewiseC1Graph.α t_k]) hO
        (fun d hd hne' => dartListWord_eq_nil_of_outerChain_other P (hi_k.symm ▸ (hface_k d hd).1)
          (hface_k d hd).2 hne')
        (fun U V hUV => hcyc_k U V _ hO hUV)
      rw [h, dartListWord_dart_α, wordInv_wordInv, hwt, List.append_nil]
    exact ⟨hwO, hwt⟩
  · right
    have hwO : dartListWord P O_k = [] := by
      have hnil : ∀ L : List (E × Bool), (∀ d ∈ L, dartListWord P [d] = []) → dartListWord P L = [] := by
        intro L hL; induction L with
        | nil => exact dartListWord_nil P
        | cons x xs ih =>
          rw [show x :: xs = [x] ++ xs from rfl, dartListWord_append P [x] xs,
            hL x List.mem_cons_self, ih (fun y hy => hL y (List.mem_cons_of_mem x hy)), List.nil_append]
      refine hnil O_k fun d hd => dartListWord_eq_nil_of_outerChain_other P
        (hi_k.symm ▸ (hface_k d hd).1) (hface_k d hd).2 ?_
      intro heq
      rw [hα] at heq
      have h1 := (hface_k d hd).2
      rw [heq, hαα, ht_face] at h1
      exact (M.peeledFace i_c).2 (hi_c.trans h1)
    have hwαt : dartListWord P [P.toEmbeddedPiecewiseC1Graph.α t_k] = [(i_k, true)] := by
      have hanch := dartListWord_peeledAnchorDart P i_k
      change dartListWord P [M.peeledAnchorDart i_k] = [(i_k, true)] ++ wordInv (dartListWord P _) at hanch
      rw [hα, htail_αt, hwO] at hanch
      simpa [wordInv] using hanch
    have hwt : dartListWord P [t_k] = [(i_k, false)] := by
      rw [← hαα t_k, dartListWord_dart_α, hwαt]; rfl
    exact ⟨hwO, hwt⟩

/-- Anchored trefoil-shadow case (`M.peeledAnchorDart i_c = t₁`). -/
private theorem masterField_trefoilShadow_anchored
    {t₁ t₂ t₃ : E × Bool} {O₁ O₂ O₃ : List (E × Bool)}
    {f_c f₁ f₂ f₃ : P.toEmbeddedPiecewiseC1Graph.Face}
    (hf_c : f_c ≠ P.outerFace) (hf₁ : f₁ ≠ P.outerFace) (hf₂ : f₂ ≠ P.outerFace)
    (hf₃ : f₃ ≠ P.outerFace)
    (h_c1 : f_c ≠ f₁) (h_c2 : f_c ≠ f₂) (h_c3 : f_c ≠ f₃)
    (h_12 : f₁ ≠ f₂) (h_13 : f₁ ≠ f₃) (h_23 : f₂ ≠ f₃)
    (ht_face : permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ t₁ = f_c ∧
      permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ t₂ = f_c ∧
      permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ t₃ = f_c)
    (hαt_face : permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ (P.toEmbeddedPiecewiseC1Graph.α t₁) = f₁ ∧
      permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ (P.toEmbeddedPiecewiseC1Graph.α t₂) = f₂ ∧
      permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ (P.toEmbeddedPiecewiseC1Graph.α t₃) = f₃)
    (ht_ne : t₁ ≠ t₂ ∧ t₁ ≠ t₃)
    (htail_t₁ : (permOrbitList P.toEmbeddedPiecewiseC1Graph.φ t₁).tail = [t₂, t₃])
    (hcov₁ : ∀ d, permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ d = f₁ →
      d ∈ O₁ ∨ d = P.toEmbeddedPiecewiseC1Graph.α t₁)
    (hcov₂ : ∀ d, permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ d = f₂ →
      d ∈ O₂ ∨ d = P.toEmbeddedPiecewiseC1Graph.α t₂)
    (hcov₃ : ∀ d, permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ d = f₃ →
      d ∈ O₃ ∨ d = P.toEmbeddedPiecewiseC1Graph.α t₃)
    (hface₁ : ∀ d ∈ O₁, permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ d = f₁ ∧
      permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ (P.toEmbeddedPiecewiseC1Graph.α d) = P.outerFace)
    (hface₂ : ∀ d ∈ O₂, permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ d = f₂ ∧
      permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ (P.toEmbeddedPiecewiseC1Graph.α d) = P.outerFace)
    (hface₃ : ∀ d ∈ O₃, permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ d = f₃ ∧
      permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ (P.toEmbeddedPiecewiseC1Graph.α d) = P.outerFace)
    (hcyc₁ : ∀ U V d, d ∈ O₁ → O₁ = U ++ [d] ++ V →
      (permOrbitList P.toEmbeddedPiecewiseC1Graph.φ d).tail =
        V ++ [P.toEmbeddedPiecewiseC1Graph.α t₁] ++ U)
    (hcyc₂ : ∀ U V d, d ∈ O₂ → O₂ = U ++ [d] ++ V →
      (permOrbitList P.toEmbeddedPiecewiseC1Graph.φ d).tail =
        V ++ [P.toEmbeddedPiecewiseC1Graph.α t₂] ++ U)
    (hcyc₃ : ∀ U V d, d ∈ O₃ → O₃ = U ++ [d] ++ V →
      (permOrbitList P.toEmbeddedPiecewiseC1Graph.φ d).tail =
        V ++ [P.toEmbeddedPiecewiseC1Graph.α t₃] ++ U)
    (htail_αt₂ : (permOrbitList P.toEmbeddedPiecewiseC1Graph.φ
      (P.toEmbeddedPiecewiseC1Graph.α t₂)).tail = O₂)
    (htail_αt₃ : (permOrbitList P.toEmbeddedPiecewiseC1Graph.φ
      (P.toEmbeddedPiecewiseC1Graph.α t₃)).tail = O₃)
    (hanch_c : ∀ i_c : Fin (P.toCombinatorialPlanarMap.numFaces - 1),
      (P.toCombinatorialPlanarMap.peeledFace i_c).1 = f_c →
      P.toCombinatorialPlanarMap.peeledAnchorDart i_c = t₁) :
    P.masterField (O₁ ++ [t₂] ++ O₃ ++ [t₁] ++ O₂ ++ [t₃]) =
      Real.exp (-(P.toEmbeddedPiecewiseC1Graph.faceSignedArea f₁ +
        P.toEmbeddedPiecewiseC1Graph.faceSignedArea f₂ +
        P.toEmbeddedPiecewiseC1Graph.faceSignedArea f₃) / 2 -
        P.toEmbeddedPiecewiseC1Graph.faceSignedArea f_c) *
        (1 - P.toEmbeddedPiecewiseC1Graph.faceSignedArea f_c) := by
  let M := P.toCombinatorialPlanarMap
  obtain ⟨i_c, hi_c, hA_c⟩ := exists_peeledIndex P hf_c
  obtain ⟨i₁, hi₁, hA₁⟩ := exists_peeledIndex P hf₁
  obtain ⟨i₂, hi₂, hA₂⟩ := exists_peeledIndex P hf₂
  obtain ⟨i₃, hi₃, hA₃⟩ := exists_peeledIndex P hf₃
  have hne_idx : ∀ {a b : Fin (M.numFaces - 1)} {fa fb : P.toEmbeddedPiecewiseC1Graph.Face},
      (M.peeledFace a).1 = fa → (M.peeledFace b).1 = fb → fa ≠ fb → a ≠ b :=
    fun ha hb hfab h => hfab (ha.symm.trans (by rw [h]; exact hb))
  have h_ic1 : i_c ≠ i₁ := hne_idx hi_c hi₁ h_c1
  have h_ic2 : i_c ≠ i₂ := hne_idx hi_c hi₂ h_c2
  have h_ic3 : i_c ≠ i₃ := hne_idx hi_c hi₃ h_c3
  have h_i12 : i₁ ≠ i₂ := hne_idx hi₁ hi₂ h_12
  have h_i13 : i₁ ≠ i₃ := hne_idx hi₁ hi₃ h_13
  have h_i23 : i₂ ≠ i₃ := hne_idx hi₂ hi₃ h_23
  have hanch_t₁ : M.peeledAnchorDart i_c = t₁ := hanch_c i_c hi_c
  -- `peeledAnchorDart i₁` cannot be `α t₁` because `t₁ = peeledAnchorDart i_c` uses the same edge!
  have hm₁ : M.peeledAnchorDart i₁ ∈ O₁ := by
    rcases hcov₁ (M.peeledAnchorDart i₁) ((M.faceOf_peeledAnchorDart i₁).trans hi₁) with hO | hα
    · exact hO
    · exfalso
      have hedge : (M.peeledNonTree i₁).1 = (M.peeledNonTree i_c).1 := by
        rw [← M.edgeOf_peeledAnchorDart i₁, hα]
        change M.edgeOf (M.α t₁) = _
        rw [M.edgeOf_α, ← hanch_t₁, M.edgeOf_peeledAnchorDart]
      exact h_ic1.symm (M.peeledNonTree_injective (Subtype.ext hedge))
  -- Compute `dartListWord P [t₁]` and `dartListWord P O₁`.
  have hwt₁ : dartListWord P [t₁] =
      [(i_c, true)] ++ wordInv (dartListWord P [t₃]) ++ wordInv (dartListWord P [t₂]) := by
    have hanch := dartListWord_peeledAnchorDart P i_c
    change dartListWord P [M.peeledAnchorDart i_c] = [(i_c, true)] ++ wordInv (dartListWord P _) at hanch
    rw [hanch_t₁, htail_t₁] at hanch
    rw [hanch, show [t₂, t₃] = [t₂] ++ [t₃] from rfl, dartListWord_append, wordInv_append,
      List.append_assoc]
  have hwO₁ : dartListWord P O₁ = [(i₁, true)] ++ dartListWord P [t₁] := by
    have h := dartListWord_outerChain_hit P (R := [P.toEmbeddedPiecewiseC1Graph.α t₁]) hm₁
      (fun d hd hne' => dartListWord_eq_nil_of_outerChain_other P (hi₁.symm ▸ (hface₁ d hd).1)
        (hface₁ d hd).2 hne')
      (fun U V hUV => hcyc₁ U V _ hm₁ hUV)
    rw [h, dartListWord_dart_α, wordInv_wordInv]
  -- Dichotomy for petals 2 and 3.
  have hdich₂ := petal_word_dichotomy P hi_c hi₂ (by rw [hanch_t₁]; exact ht_ne.1.symm)
    ht_face.2.1 hαt_face.2.1 hcov₂ hface₂ hcyc₂ htail_αt₂
  have hdich₃ := petal_word_dichotomy P hi_c hi₃ (by rw [hanch_t₁]; exact ht_ne.2.symm)
    ht_face.2.2 hαt_face.2.2 hcov₃ hface₃ hcyc₃ htail_αt₃
  -- Evaluate `P.masterField` via `levyMasterField_trefoil_word`.
  rw [masterField_eq_levy]
  simp only [dartListWord_append, hwO₁, hwt₁]
  have heval := levyMasterField_trefoil_word i_c i₁ i₂ i₃ P.toPlanarGraph.area
    P.toPlanarGraph.area_pos h_ic1 h_ic2 h_ic3 h_i12 h_i13 h_i23
    (dartListWord P O₂) (dartListWord P [t₂]) (dartListWord P O₃) (dartListWord P [t₃])
    hdich₂ hdich₃
  rw [← hA_c, ← hA₁, ← hA₂, ← hA₃]
  simpa [List.append_assoc] using heval

/-- **Template 4 (Trefoil Shadow):** for a central triangular face `f_c` (area `t`, boundary
`[t₁, t₂, t₃]`) surrounded by three petal faces `f₁, f₂, f₃` (areas `p₁, p₂, p₃`, boundaries
`O_k ++ [α t_k]`), the canonical trefoil-shadow loop `O₁ ++ [t₂] ++ O₃ ++ [t₁] ++ O₂ ++ [t₃]` has
master field `Real.exp (-(p₁ + p₂ + p₃) / 2 - t) * (1 - t)`. -/
theorem masterField_trefoilShadow
    {t₁ t₂ t₃ : E × Bool} {O₁ O₂ O₃ : List (E × Bool)}
    {f_c f₁ f₂ f₃ : P.toEmbeddedPiecewiseC1Graph.Face}
    (hf_c : f_c ≠ P.outerFace) (hf₁ : f₁ ≠ P.outerFace) (hf₂ : f₂ ≠ P.outerFace)
    (hf₃ : f₃ ≠ P.outerFace)
    (h_c1 : f_c ≠ f₁) (h_c2 : f_c ≠ f₂) (h_c3 : f_c ≠ f₃)
    (h_12 : f₁ ≠ f₂) (h_13 : f₁ ≠ f₃) (h_23 : f₂ ≠ f₃)
    (hcov_c : ∀ d, permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ d = f_c →
      d = t₁ ∨ d = t₂ ∨ d = t₃)
    (ht_face : permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ t₁ = f_c ∧
      permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ t₂ = f_c ∧
      permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ t₃ = f_c)
    (hαt_face : permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ (P.toEmbeddedPiecewiseC1Graph.α t₁) = f₁ ∧
      permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ (P.toEmbeddedPiecewiseC1Graph.α t₂) = f₂ ∧
      permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ (P.toEmbeddedPiecewiseC1Graph.α t₃) = f₃)
    (ht_ne : t₁ ≠ t₂ ∧ t₁ ≠ t₃ ∧ t₂ ≠ t₃)
    (htail_t : (permOrbitList P.toEmbeddedPiecewiseC1Graph.φ t₁).tail = [t₂, t₃] ∧
      (permOrbitList P.toEmbeddedPiecewiseC1Graph.φ t₂).tail = [t₃, t₁] ∧
      (permOrbitList P.toEmbeddedPiecewiseC1Graph.φ t₃).tail = [t₁, t₂])
    (hcov₁ : ∀ d, permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ d = f₁ →
      d ∈ O₁ ∨ d = P.toEmbeddedPiecewiseC1Graph.α t₁)
    (hcov₂ : ∀ d, permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ d = f₂ →
      d ∈ O₂ ∨ d = P.toEmbeddedPiecewiseC1Graph.α t₂)
    (hcov₃ : ∀ d, permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ d = f₃ →
      d ∈ O₃ ∨ d = P.toEmbeddedPiecewiseC1Graph.α t₃)
    (hface₁ : ∀ d ∈ O₁, permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ d = f₁ ∧
      permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ (P.toEmbeddedPiecewiseC1Graph.α d) = P.outerFace)
    (hface₂ : ∀ d ∈ O₂, permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ d = f₂ ∧
      permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ (P.toEmbeddedPiecewiseC1Graph.α d) = P.outerFace)
    (hface₃ : ∀ d ∈ O₃, permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ d = f₃ ∧
      permOrbitMk P.toEmbeddedPiecewiseC1Graph.φ (P.toEmbeddedPiecewiseC1Graph.α d) = P.outerFace)
    (hcyc₁ : ∀ U V d, d ∈ O₁ → O₁ = U ++ [d] ++ V →
      (permOrbitList P.toEmbeddedPiecewiseC1Graph.φ d).tail =
        V ++ [P.toEmbeddedPiecewiseC1Graph.α t₁] ++ U)
    (hcyc₂ : ∀ U V d, d ∈ O₂ → O₂ = U ++ [d] ++ V →
      (permOrbitList P.toEmbeddedPiecewiseC1Graph.φ d).tail =
        V ++ [P.toEmbeddedPiecewiseC1Graph.α t₂] ++ U)
    (hcyc₃ : ∀ U V d, d ∈ O₃ → O₃ = U ++ [d] ++ V →
      (permOrbitList P.toEmbeddedPiecewiseC1Graph.φ d).tail =
        V ++ [P.toEmbeddedPiecewiseC1Graph.α t₃] ++ U)
    (htail_αt : (permOrbitList P.toEmbeddedPiecewiseC1Graph.φ
        (P.toEmbeddedPiecewiseC1Graph.α t₁)).tail = O₁ ∧
      (permOrbitList P.toEmbeddedPiecewiseC1Graph.φ
        (P.toEmbeddedPiecewiseC1Graph.α t₂)).tail = O₂ ∧
      (permOrbitList P.toEmbeddedPiecewiseC1Graph.φ
        (P.toEmbeddedPiecewiseC1Graph.α t₃)).tail = O₃) :
    P.masterField (O₁ ++ [t₂] ++ O₃ ++ [t₁] ++ O₂ ++ [t₃]) =
      Real.exp (-(P.toEmbeddedPiecewiseC1Graph.faceSignedArea f₁ +
        P.toEmbeddedPiecewiseC1Graph.faceSignedArea f₂ +
        P.toEmbeddedPiecewiseC1Graph.faceSignedArea f₃) / 2 -
        P.toEmbeddedPiecewiseC1Graph.faceSignedArea f_c) *
        (1 - P.toEmbeddedPiecewiseC1Graph.faceSignedArea f_c) := by
  let M := P.toCombinatorialPlanarMap
  obtain ⟨i₀, hi₀, _⟩ := exists_peeledIndex P hf_c
  have huniq : ∀ i, (M.peeledFace i).1 = f_c → i = i₀ := fun i hi =>
    M.peeledFace_injective (Subtype.ext (hi.trans hi₀.symm))
  rcases hcov_c (M.peeledAnchorDart i₀) ((M.faceOf_peeledAnchorDart i₀).trans hi₀) with h1 | h2 | h3
  · exact masterField_trefoilShadow_anchored P hf_c hf₁ hf₂ hf₃ h_c1 h_c2 h_c3 h_12 h_13 h_23
      ht_face hαt_face ⟨ht_ne.1, ht_ne.2.1⟩ htail_t.1 hcov₁ hcov₂ hcov₃ hface₁ hface₂ hface₃
      hcyc₁ hcyc₂ hcyc₃ htail_αt.2.1 htail_αt.2.2 (fun i hi => by rw [huniq i hi]; exact h1)
  · have hshift : P.masterField (O₁ ++ [t₂] ++ O₃ ++ [t₁] ++ O₂ ++ [t₃]) =
        P.masterField (O₂ ++ [t₃] ++ O₁ ++ [t₂] ++ O₃ ++ [t₁]) := by
      have h1 := masterField_append_comm P (O₁ ++ [t₂] ++ O₃ ++ [t₁]) (O₂ ++ [t₃])
      simpa [List.append_assoc] using h1
    rw [hshift]
    have h := masterField_trefoilShadow_anchored P hf_c hf₂ hf₃ hf₁ h_c2 h_c3 h_c1 h_23 h_12.symm h_13.symm
      ⟨ht_face.2.1, ht_face.2.2, ht_face.1⟩ ⟨hαt_face.2.1, hαt_face.2.2, hαt_face.1⟩
      ⟨ht_ne.2.2, ht_ne.1.symm⟩ htail_t.2.1 hcov₂ hcov₃ hcov₁ hface₂ hface₃ hface₁
      hcyc₂ hcyc₃ hcyc₁ htail_αt.2.2 htail_αt.1 (fun i hi => by rw [huniq i hi]; exact h2)
    rw [h]; congr 2; ring
  · have hshift : P.masterField (O₁ ++ [t₂] ++ O₃ ++ [t₁] ++ O₂ ++ [t₃]) =
        P.masterField (O₃ ++ [t₁] ++ O₂ ++ [t₃] ++ O₁ ++ [t₂]) := by
      have h1 := masterField_append_comm P (O₁ ++ [t₂]) (O₃ ++ [t₁] ++ O₂ ++ [t₃])
      simpa [List.append_assoc] using h1
    rw [hshift]
    have h := masterField_trefoilShadow_anchored P hf_c hf₃ hf₁ hf₂ h_c3 h_c1 h_c2 h_13.symm h_23.symm h_12
      ⟨ht_face.2.2, ht_face.1, ht_face.2.1⟩ ⟨hαt_face.2.2, hαt_face.1, hαt_face.2.1⟩
      ⟨ht_ne.2.1.symm, ht_ne.2.2.symm⟩ htail_t.2.2 hcov₃ hcov₁ hcov₂ hface₃ hface₁ hface₂
      hcyc₃ hcyc₁ hcyc₂ htail_αt.1 htail_αt.2.1 (fun i hi => by rw [huniq i hi]; exact h3)
    rw [h]; congr 2; ring

end PlanarPiecewiseC1Map

end

end SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
