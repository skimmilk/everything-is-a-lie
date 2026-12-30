/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.CurvedC1Approximation.ImmersedC1PlanarMap
import SymmetryPhysics.YangMills2D.LargeN.CurvedC1Approximation.ImmersedC1WalkRot
import SymmetryPhysics.YangMills2D.LargeN.CurvedC1Approximation.SubdivisionMasterField

/-!
# Exact Polygonal-to-Curved Master-Field Subdivision Identity

Proves `FineInscribedData.masterField_eq_levy`: whenever a fine inscribed polygon `P` of a generic
immersed `C¹` closed loop `γ` has stabilized outer face (`D.faceEquiv (γ.toPlanarMap hne).outerFace
= P.toStraightLineGraph.outerFace`), its Lévy master field `P.toPlanarMap.masterField P.canonicalWalk`
equals `levyMasterField` of the **intrinsic curved planar map's** face word evaluated at the
polygonal bounded-face areas.
-/

namespace SymmetryPhysics.YangMills2D.CurvedC1Approximation

open scoped BigOperators Real
open SymmetryPhysics.CompactLie
open SymmetryPhysics.YangMills2D.LevyMasterField
open SymmetryPhysics.YangMills2D.PlanarGraphReduction
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
open SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

noncomputable section

open Classical

private lemma masterField_subdivision_eq_of_eq {V₁ E₁ V₂ E₂ F₁ F₂ : ℕ} (hF : F₁ = F₂)
    (Γ₁ : PlanarGraph V₁ E₁ F₁) (Γ₂ : PlanarGraph V₂ E₂ F₂)
    (faceEquiv : Fin F₁ ≃ Fin F₂)
    (harea : ∀ f : Fin F₁, Γ₂.area (faceEquiv f) = Γ₁.area f)
    (chain : Fin E₁ → List (Fin E₂ × Bool))
    (hne : ∀ e, chain e ≠ [])
    (part : (Σ e : Fin E₁, Fin (chain e).length) ≃ Fin E₂)
    (hpart : ∀ e (k : Fin (chain e).length), ((chain e)[k.1]'k.2).1 = part ⟨e, k⟩)
    (hface_conj : ∀ (N : ℕ) (f : Fin F₁) (U : Fin E₂ → CompactU N),
      ∃ g : CompactU N, edgePathHol U (Γ₂.faceBoundary (faceEquiv f)) =
        g * edgePathHol (fun e => edgePathHol U (chain e)) (Γ₁.faceBoundary f) * g⁻¹)
    {C₁ : List (Fin E₁ × Bool)} {C₂ : List (Fin E₂ × Bool)}
    (hC₁ : ∃ v₁ : Fin V₁, IsClosedWalk Γ₁.src Γ₁.tgt v₁ C₁)
    (hC₂ : ∃ v₂ : Fin V₂, IsClosedWalk Γ₂.src Γ₂.tgt v₂ C₂)
    (hloop_conj : ∀ (N : ℕ) (U : Fin E₂ → CompactU N),
      ∃ g : CompactU N, edgePathHol U C₂ =
        g * edgePathHol (fun e => edgePathHol U (chain e)) C₁ * g⁻¹) :
    levyMasterField (Γ₂.loopToFaceWord C₂) Γ₂.area =
      levyMasterField (Γ₁.loopToFaceWord C₁) Γ₁.area := by
  subst hF
  exact masterField_subdivision_eq Γ₁ Γ₂ faceEquiv harea chain hne part hpart hface_conj hC₁ hC₂ hloop_conj

namespace GenericImmersedC1Loop

namespace FineInscribedData

variable {γ : GenericImmersedC1Loop} {hne : γ.crossings ≠ []}
  {n : ℕ} {α : ℝ} {P : GenericPolygonalLoop}

/-- `Fin`-indexed edge subdivision chain mapping each undirected edge of `(γ.toPlanarMap hne)`
to its oriented chain of `Fin`-indexed edges in `P.toPlanarMap`. -/
def finChain (D : FineInscribedData γ hne n α P)
    (e₁ : Fin (γ.toPlanarMap hne).toCombinatorialPlanarMap.numEdges) :
    List (Fin P.toPlanarMap.toCombinatorialPlanarMap.numEdges × Bool) :=
  let Mγ := (γ.toPlanarMap hne).toCombinatorialPlanarMap
  let Mn := P.toPlanarMap.toCombinatorialPlanarMap
  (D.dartChain (Mγ.repDart (Mγ.edgeEquiv.symm e₁))).map Mn.dartToFinStep

lemma finChain_ne_nil (D : FineInscribedData γ hne n α P)
    (e₁ : Fin (γ.toPlanarMap hne).toCombinatorialPlanarMap.numEdges) :
    D.finChain e₁ ≠ [] := by
  simp only [finChain, ne_eq, List.map_eq_nil_iff]
  exact D.dartChain_ne_nil _

private lemma dartChain_α (D : FineInscribedData γ hne n α P)
    (d : Fin (2 * γ.crossings.length) × Bool) :
    D.dartChain ((γ.toPlanarMap hne).toCombinatorialPlanarMap.α d) =
      (D.dartChain d).reverse.map P.toPlanarMap.toCombinatorialPlanarMap.α := by
  rcases d with ⟨r, b⟩; cases b
  · change D.dartChain (r, true) =
      (D.dartChain (r, false)).reverse.map P.toPlanarMap.toCombinatorialPlanarMap.α
    simp only [dartChain, Bool.false_eq_true, ↓reduceIte, ← List.map_reverse, List.map_map,
      List.reverse_reverse]
    have hαα : ((⇑P.toPlanarMap.toCombinatorialPlanarMap.α) ∘ (⇑P.toStraightLineGraph.α)) = id :=
      funext fun ⟨e, dir⟩ => by cases dir <;> rfl
    rw [hαα, List.map_id]
  · rfl

private lemma dartToFinStep_α {D_type : Type} [Fintype D_type] [DecidableEq D_type]
    (M : CombinatorialPlanarMap D_type) (x : D_type) :
    M.dartToFinStep (M.α x) = ((M.dartToFinStep x).1, !(M.dartToFinStep x).2) := by
  unfold CombinatorialPlanarMap.dartToFinStep
  refine Prod.ext (congrArg M.edgeEquiv (M.edgeOf_α x)) ?_
  unfold CombinatorialPlanarMap.dartDir
  rw [M.edgeOf_α]
  by_cases h : x = M.repDart (M.edgeOf x)
  · rw [decide_eq_true h, Bool.not_true, decide_eq_false]
    intro hα; exact M.α_no_fixed x (hα.trans h.symm)
  · have hαx : M.α x = M.repDart (M.edgeOf x) := by
      rcases (M.edgeOf_eq_iff (M.repDart (M.edgeOf x)) x).mp (M.edgeOf_repDart _) with h1 | h2
      · exact absurd h1.symm h
      · exact h2.symm
    rw [decide_eq_false h, Bool.not_false, decide_eq_true hαx]

lemma finChain_flatMap (D : FineInscribedData γ hne n α P)
    (W : List (Fin (2 * γ.crossings.length) × Bool)) :
    (W.flatMap D.dartChain).map P.toPlanarMap.toCombinatorialPlanarMap.dartToFinStep =
      (W.map (γ.toPlanarMap hne).toCombinatorialPlanarMap.dartToFinStep).flatMap (fun s =>
        if s.2 then D.finChain s.1 else (D.finChain s.1).reverse.map fun t => (t.1, !t.2)) := by
  let Mγ := (γ.toPlanarMap hne).toCombinatorialPlanarMap
  let Mn := P.toPlanarMap.toCombinatorialPlanarMap
  induction W with
  | nil => simp
  | cons d rest ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_cons, ih]
    congr 1
    have hdt := Mγ.dartEquivEdgeBool.left_inv d
    dsimp only [CombinatorialPlanarMap.dartEquivEdgeBool, Equiv.coe_fn_mk] at hdt
    change (D.dartChain d).map Mn.dartToFinStep =
      if Mγ.dartDir d = true then D.finChain (Mγ.edgeEquiv (Mγ.edgeOf d))
      else (D.finChain (Mγ.edgeEquiv (Mγ.edgeOf d))).reverse.map fun t => (t.1, !t.2)
    by_cases hdir : Mγ.dartDir d = true
    · rw [if_pos hdir] at hdt; rw [if_pos hdir]
      dsimp only [finChain]; rw [Mγ.edgeEquiv.symm_apply_apply, hdt]
    · rw [if_neg hdir] at hdt; rw [if_neg hdir]
      rw [← hdt, D.dartChain_α, List.map_map, List.map_reverse]
      dsimp only [finChain]
      rw [Mγ.edgeEquiv.symm_apply_apply, Mγ.edgeOf_α, Mγ.edgeOf_repDart, List.map_reverse, List.map_map]
      exact congrArg List.reverse (List.map_congr_left fun x _ => dartToFinStep_α Mn x)

lemma finChain_bijective (D : FineInscribedData γ hne n α P) :
    Function.Bijective
      (fun p : Σ e₁ : Fin (γ.toPlanarMap hne).toCombinatorialPlanarMap.numEdges,
          Fin (D.finChain e₁).length =>
        ((D.finChain p.1)[p.2.1]'p.2.2).1) := by
  set Mγ := (γ.toPlanarMap hne).toCombinatorialPlanarMap
  set Mn := P.toPlanarMap.toCombinatorialPlanarMap
  have hedge_bij : ∀ e : P.Edge,
      ∃! p : Σ e₁ : Fin Mγ.numEdges, Fin (D.finChain e₁).length,
        ((D.dartChain (Mγ.repDart (Mγ.edgeEquiv.symm p.1)))[p.2.1]'(by simpa [finChain] using p.2.2)).1 = e := by
    intro e
    obtain ⟨r, hr_mem, hr_uniq⟩ := D.edge_mem_fwdChain_unique e
    let e₁ : Fin Mγ.numEdges := Mγ.edgeEquiv (Mγ.edgeOf (r, true))
    have hrep_fst : (Mγ.repDart (Mγ.edgeEquiv.symm e₁)).1 = r := by
      rw [Mγ.edgeEquiv.symm_apply_apply]
      rcases (Mγ.edgeOf_eq_iff (Mγ.repDart (Mγ.edgeOf (r, true))) (r, true)).mp
        (Mγ.edgeOf_repDart _) with h1 | h2
      · exact congrArg Prod.fst h1
      · exact congrArg Prod.fst h2
    have hmem_e : ∃ x ∈ D.dartChain (Mγ.repDart (Mγ.edgeEquiv.symm e₁)), x.1 = e := by
      cases hb : (Mγ.repDart (Mγ.edgeEquiv.symm e₁)).2
      · have heq : Mγ.repDart (Mγ.edgeEquiv.symm e₁) = (r, false) := Prod.ext hrep_fst hb
        rw [heq]; refine ⟨(e, false), ?_, rfl⟩
        dsimp only [dartChain]; exact List.mem_map.mpr ⟨(e, true), List.mem_reverse.mpr hr_mem, rfl⟩
      · have heq : Mγ.repDart (Mγ.edgeEquiv.symm e₁) = (r, true) := Prod.ext hrep_fst hb
        rw [heq]; exact ⟨(e, true), hr_mem, rfl⟩
    rcases hmem_e with ⟨x, hx_mem, hx_fst⟩
    obtain ⟨k, hk, hxk⟩ := List.mem_iff_getElem.mp hx_mem
    refine ⟨⟨e₁, ⟨k, by simpa [finChain] using hk⟩⟩, by simpa [hxk] using hx_fst, ?_⟩
    rintro ⟨e₂, k₂⟩ hk₂
    set d₂ := Mγ.repDart (Mγ.edgeEquiv.symm e₂)
    set z := (D.dartChain d₂)[k₂.1]'(by simpa [finChain] using k₂.2)
    have hz_mem : z ∈ D.dartChain d₂ := List.getElem_mem _
    have hz_fst : z.1 = e := hk₂
    have he_in_fwd : (e, true) ∈ D.fwdChain d₂.1 := by
      cases hdb : d₂.2
      · have hd2 : d₂ = (d₂.1, false) := Prod.ext rfl hdb
        rw [hd2] at hz_mem; simp only [dartChain, Bool.false_eq_true, ↓reduceIte] at hz_mem
        rcases List.mem_map.mp hz_mem with ⟨y, hy, hy_eq⟩
        rw [List.mem_reverse] at hy
        have hye : y = (e, true) := Prod.ext ((congrArg Prod.fst hy_eq).trans hz_fst) (D.fwdChain_snd_true _ hy)
        rwa [← hye]
      · have hd2 : d₂ = (d₂.1, true) := Prod.ext rfl hdb
        rw [hd2] at hz_mem
        have hye : z = (e, true) := Prod.ext hz_fst (D.fwdChain_snd_true _ hz_mem)
        rwa [← hye]
    have hd2_r : d₂.1 = r := hr_uniq d₂.1 he_in_fwd
    have he₂_eq : e₂ = e₁ := by
      dsimp only [e₁]; apply Mγ.edgeEquiv.symm.injective
      rw [Mγ.edgeEquiv.symm_apply_apply, ← Mγ.edgeOf_repDart (Mγ.edgeEquiv.symm e₂)]
      exact (Mγ.edgeOf_eq_iff d₂ (r, true)).mpr (by
        cases hb : d₂.2
        · exact Or.inr (Prod.ext hd2_r hb)
        · exact Or.inl (Prod.ext hd2_r hb))
    subst he₂_eq
    have hnd_e : ((D.dartChain (Mγ.repDart (Mγ.edgeEquiv.symm e₁))).map Prod.fst).Nodup := by
      cases hb : (Mγ.repDart (Mγ.edgeEquiv.symm e₁)).2
      · have heq : Mγ.repDart (Mγ.edgeEquiv.symm e₁) = (r, false) := Prod.ext hrep_fst hb
        rw [heq]; simp only [dartChain, Bool.false_eq_true, ↓reduceIte, List.map_map, List.map_reverse]
        have hcomp : (Prod.fst ∘ ⇑P.toStraightLineGraph.α) = (Prod.fst : P.Edge × Bool → P.Edge) := rfl
        rw [hcomp, List.nodup_reverse]
        exact List.Nodup.map_on (fun x hx y hy hxy => Prod.ext hxy
          ((D.fwdChain_snd_true r hx).trans (D.fwdChain_snd_true r hy).symm)) (D.fwdChain_nodup r)
      · have heq : Mγ.repDart (Mγ.edgeEquiv.symm e₁) = (r, true) := Prod.ext hrep_fst hb
        rw [heq]
        exact List.Nodup.map_on (fun x hx y hy hxy => Prod.ext hxy
          ((D.fwdChain_snd_true r hx).trans (D.fwdChain_snd_true r hy).symm)) (D.fwdChain_nodup r)
    have hk_eq : k₂.1 = k := by
      have hinj := List.nodup_iff_injective_getElem.mp hnd_e
      have h1 : ((D.dartChain (Mγ.repDart (Mγ.edgeEquiv.symm e₁))).map Prod.fst)[k₂.1]'(by simpa [finChain] using k₂.2) =
          ((D.dartChain (Mγ.repDart (Mγ.edgeEquiv.symm e₁))).map Prod.fst)[k]'(by simpa using hk) := by
        simp only [List.getElem_map]; exact hk₂.trans (hxk ▸ hx_fst).symm
      exact congrArg Fin.val (@hinj ⟨k₂.1, by simpa [finChain] using k₂.2⟩ ⟨k, by simpa using hk⟩ h1)
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hk_eq))
  have hedge_edgeOf_bij : Function.Bijective (fun e : P.Edge => Mn.edgeEquiv (Mn.edgeOf (e, true))) := by
    refine ⟨fun e₁ e₂ h => ?_, fun j => ?_⟩
    · have h1 := Mn.edgeEquiv.injective h
      rcases (Mn.edgeOf_eq_iff (e₁, true) (e₂, true)).mp h1 with h2 | h2
      · exact congrArg Prod.fst h2
      · exact congrArg Prod.fst h2
    · set x := Mn.repDart (Mn.edgeEquiv.symm j)
      refine ⟨x.1, ?_⟩
      have hx : Mn.edgeOf (x.1, true) = Mn.edgeOf x := by
        rcases x with ⟨e, b⟩; cases b
        · exact (Mn.edgeOf_α (e, true)).symm
        · rfl
      dsimp only; rw [hx, Mn.edgeOf_repDart, Mn.edgeEquiv.apply_symm_apply]
  have hmap_eq : ∀ p : Σ e₁ : Fin Mγ.numEdges, Fin (D.finChain e₁).length,
      ((D.finChain p.1)[p.2.1]'p.2.2).1 =
        Mn.edgeEquiv (Mn.edgeOf
          (((D.dartChain (Mγ.repDart (Mγ.edgeEquiv.symm p.1)))[p.2.1]'(by simpa [finChain] using p.2.2)).1, true)) := by
    intro ⟨e₁, k⟩
    simp only [finChain, List.getElem_map, CombinatorialPlanarMap.dartToFinStep]
    congr 1
    set x := (D.dartChain (Mγ.repDart (Mγ.edgeEquiv.symm e₁)))[k.1]'(by simpa [finChain] using k.2)
    rcases x with ⟨e, b⟩; cases b
    · exact Mn.edgeOf_α (e, true)
    · rfl
  have hbij1 : Function.Bijective (fun p : Σ e₁ : Fin Mγ.numEdges, Fin (D.finChain e₁).length =>
      ((D.dartChain (Mγ.repDart (Mγ.edgeEquiv.symm p.1)))[p.2.1]'(by simpa [finChain] using p.2.2)).1) :=
    ⟨fun p₁ p₂ h => by obtain ⟨_, _, hu⟩ := hedge_bij _; exact (hu p₁ h).trans (hu p₂ rfl).symm,
     fun e => let ⟨p, hp, _⟩ := hedge_bij e; ⟨p, hp⟩⟩
  have hcomp : (fun p : Σ e₁ : Fin Mγ.numEdges, Fin (D.finChain e₁).length => ((D.finChain p.1)[p.2.1]'p.2.2).1) =
      (fun e : P.Edge => Mn.edgeEquiv (Mn.edgeOf (e, true))) ∘
      (fun p => ((D.dartChain (Mγ.repDart (Mγ.edgeEquiv.symm p.1)))[p.2.1]'(by simpa [finChain] using p.2.2)).1) :=
    funext hmap_eq
  rw [hcomp]; exact hedge_edgeOf_bij.comp hbij1

/-- **Exact Polygonal-to-Curved Master-Field Subdivision Identity:**
whenever `D.faceEquiv` maps `(γ.toPlanarMap hne).outerFace` to `P.toStraightLineGraph.outerFace`,
`P.toPlanarMap.masterField P.canonicalWalk` equals `levyMasterField` of the intrinsic curved
planar map's face word evaluated at the polygonal bounded-face areas. -/
theorem masterField_eq_levy (D : FineInscribedData γ hne n α P)
    (hout : D.faceEquiv (γ.toPlanarMap hne).outerFace =
      P.toStraightLineGraph.outerFace P.toStraightLineGraph_isConnected P.toStraightLineGraph_nonempty) :
    let Mγ := (γ.toPlanarMap hne).toCombinatorialPlanarMap
    let Γγ := (γ.toPlanarMap hne).toPlanarGraph
    P.toPlanarMap.masterField P.canonicalWalk =
      levyMasterField (Γγ.loopToFaceWord ((γ.toPlanarMap hne).cycleToFinWalk γ.canonicalWalk))
        (fun i => P.toStraightLineGraph.faceShoelaceArea (D.faceEquiv (Mγ.peeledFace i).1)) := by
  intro Mγ Γγ
  set Mn := P.toPlanarMap.toCombinatorialPlanarMap
  set Γn := P.toPlanarMap.toPlanarGraph
  set Gn := P.toStraightLineGraph
  set hconn := P.toStraightLineGraph_isConnected
  set hneP := P.toStraightLineGraph_nonempty
  let fEmb : (γ.toPlaneGraph hne).Face ≃ Mn.Face := D.faceEquiv.trans (Gn.faceToEmbedded hconn hneP)
  have hfEmb_out : fEmb Mγ.outerFace = Mn.outerFace := by
    change Gn.faceToEmbedded hconn hneP (D.faceEquiv (γ.toPlanarMap hne).outerFace) =
      Gn.faceToEmbedded hconn hneP (Gn.outerFace hconn hneP)
    rw [hout]
  have hfEmb_mk : ∀ d, fEmb (permOrbitMk (γ.toPlaneGraph hne).φ d) =
      permOrbitMk Mn.φ ((D.dartChain d).head (D.dartChain_ne_nil d)) := fun d => by
    change Gn.faceToEmbedded hconn hneP (D.faceEquiv (permOrbitMk (γ.toPlaneGraph hne).φ d)) = _
    rw [(D.faceEquiv_spec).1 d, Gn.faceToEmbedded_mk hconn hneP]; rfl
  have hF_eq : Mγ.numFaces - 1 = Mn.numFaces - 1 := by
    have : Mγ.numFaces = Mn.numFaces := Nat.card_congr fEmb
    omega
  let bFaceEquiv : Mγ.BoundedFace ≃ Mn.BoundedFace :=
    { toFun := fun ⟨f, hf⟩ => ⟨fEmb f, fun h => hf (fEmb.injective (h.trans hfEmb_out.symm))⟩
      invFun := fun ⟨g, hg⟩ => ⟨fEmb.symm g, fun h => hg (by rw [← hfEmb_out, ← h, fEmb.apply_symm_apply])⟩
      left_inv := fun ⟨f, _⟩ => Subtype.ext (fEmb.symm_apply_apply f)
      right_inv := fun ⟨g, _⟩ => Subtype.ext (fEmb.apply_symm_apply g) }
  let finFaceEquiv : Fin (Mγ.numFaces - 1) ≃ Fin (Mn.numFaces - 1) :=
    (Mγ.boundedFaceEquiv.trans bFaceEquiv).trans Mn.boundedFaceEquiv.symm
  let A_poly : Fin (Mγ.numFaces - 1) → ℝ :=
    fun i => Gn.faceShoelaceArea (D.faceEquiv (Mγ.peeledFace i).1)
  have hA_poly_pos : ∀ i : Fin (Mγ.numFaces - 1), 0 < A_poly i := fun i =>
    (P.genericPolygonalLoop_masterField_theorem.2.1 (D.faceEquiv (Mγ.peeledFace i).1)
      (fun h => (Mγ.peeledFace i).2 (D.faceEquiv.injective (h.trans hout.symm)))).1
  let Γ₁ := Γγ.withAreas A_poly hA_poly_pos
  have harea_match : ∀ i : Fin (Mγ.numFaces - 1), Γn.area (finFaceEquiv i) = Γ₁.area i := by
    intro i
    change P.toPlanarMap.boundedFaceArea (Mn.peeledFace (finFaceEquiv i)) = A_poly i
    have hpeel : Mn.peeledFace (finFaceEquiv i) = bFaceEquiv (Mγ.peeledFace i) :=
      Mn.boundedFaceEquiv.apply_symm_apply _
    rw [hpeel]
    obtain ⟨d, hd⟩ := permOrbitMk_surjective (γ.toPlaneGraph hne).φ (Mγ.peeledFace i).1
    change (Gn.toEmbeddedGraph hconn hneP).faceSignedArea (fEmb (Mγ.peeledFace i).1) =
      Gn.faceShoelaceArea (D.faceEquiv (Mγ.peeledFace i).1)
    rw [← hd, hfEmb_mk d, (D.faceEquiv_spec).1 d]
    exact Gn.toEmbeddedGraph_faceSignedArea hconn hneP _
  let part : (Σ e₁ : Fin Mγ.numEdges, Fin (D.finChain e₁).length) ≃ Fin Mn.numEdges :=
    Equiv.ofBijective _ D.finChain_bijective
  have hface_conj : ∀ (N : ℕ) (i : Fin (Mγ.numFaces - 1)) (U : Fin Mn.numEdges → CompactU N),
      ∃ g : CompactU N, edgePathHol U (Γn.faceBoundary (finFaceEquiv i)) =
        g * edgePathHol (fun e => edgePathHol U (D.finChain e)) (Γ₁.faceBoundary i) * g⁻¹ := by
    intro N i U
    set d₁ := Mγ.peeledAnchorDart i
    set d₂ := Mn.peeledAnchorDart (finFaceEquiv i)
    have hpeel : Mn.peeledFace (finFaceEquiv i) = bFaceEquiv (Mγ.peeledFace i) :=
      Mn.boundedFaceEquiv.apply_symm_apply _
    have hmk_eq : permOrbitMk Gn.φ d₂ = permOrbitMk Gn.φ ((D.dartChain d₁).head (D.dartChain_ne_nil d₁)) := by
      apply (Gn.faceToEmbedded hconn hneP).injective
      rw [Gn.faceToEmbedded_mk hconn hneP, Gn.faceToEmbedded_mk hconn hneP]
      change Mn.faceOf d₂ = permOrbitMk Mn.φ ((D.dartChain d₁).head (D.dartChain_ne_nil d₁))
      rw [Mn.faceOf_peeledAnchorDart, hpeel]
      change fEmb (Mγ.peeledFace i).1 = _
      rw [← Mγ.faceOf_peeledAnchorDart i]; exact hfEmb_mk d₁
    obtain ⟨A, B, hAB1, hAB2⟩ := (D.faceEquiv_spec).2.2 d₁ d₂ hmk_eq
    have hMn_φ : Mn.φ = Gn.φ := Gn.toEmbeddedGraph_φ hconn hneP
    have hbd₂ : Γn.faceBoundary (finFaceEquiv i) = (B ++ A).map Mn.dartToFinStep := by
      change (permOrbitList Mn.φ d₂).map Mn.dartToFinStep = _
      rw [hMn_φ, hAB2]
    have hbd₁ : (A ++ B).map Mn.dartToFinStep =
        (Γ₁.faceBoundary i).flatMap (fun s =>
          if s.2 then D.finChain s.1 else (D.finChain s.1).reverse.map fun t => (t.1, !t.2)) := by
      rw [← hAB1]; exact D.finChain_flatMap (permOrbitList (γ.toPlaneGraph hne).φ d₁)
    rw [hbd₂, List.map_append]
    obtain ⟨g, hg⟩ := edgePathHol_append_conj U (A.map Mn.dartToFinStep) (B.map Mn.dartToFinStep)
    refine ⟨g, ?_⟩
    rw [hg, ← List.map_append, hbd₁, ← edgePathHol_flatMap_chain]
  have hloop_conj : ∀ (N : ℕ) (U : Fin Mn.numEdges → CompactU N),
      ∃ g : CompactU N, edgePathHol U (P.toPlanarMap.cycleToFinWalk P.canonicalWalk) =
        g * edgePathHol (fun e => edgePathHol U (D.finChain e))
          ((γ.toPlanarMap hne).cycleToFinWalk γ.canonicalWalk) * g⁻¹ := by
    intro N U
    obtain ⟨A, B, hAB1, hAB2⟩ := D.canonicalWalk_rot
    unfold PlanarPiecewiseC1Map.cycleToFinWalk
    rw [hAB2, List.map_append]
    obtain ⟨g, hg⟩ := edgePathHol_append_conj U (A.map Mn.dartToFinStep) (B.map Mn.dartToFinStep)
    refine ⟨g, ?_⟩
    rw [hg, ← List.map_append, ← hAB1, D.finChain_flatMap, ← edgePathHol_flatMap_chain]
  have hC₁ : ∃ v₁ : Fin Mγ.numVertices, IsClosedWalk Γ₁.src Γ₁.tgt v₁
      ((γ.toPlanarMap hne).cycleToFinWalk γ.canonicalWalk) :=
    ⟨_, (γ.toPlanarMap hne).isClosedCycle_to_isClosedWalk (γ.isClosedCycle_canonicalWalk hne)⟩
  have hC₂ : ∃ v₂ : Fin Mn.numVertices, IsClosedWalk Γn.src Γn.tgt v₂
      (P.toPlanarMap.cycleToFinWalk P.canonicalWalk) :=
    ⟨_, P.toPlanarMap.isClosedCycle_to_isClosedWalk P.isClosedCycle_canonicalWalk⟩
  have hsub := masterField_subdivision_eq_of_eq hF_eq Γ₁ Γn finFaceEquiv harea_match D.finChain
    D.finChain_ne_nil part (fun _ _ => rfl) hface_conj hC₁ hC₂ hloop_conj
  have hword_eq : Γ₁.loopToFaceWord ((γ.toPlanarMap hne).cycleToFinWalk γ.canonicalWalk) =
      Γγ.loopToFaceWord ((γ.toPlanarMap hne).cycleToFinWalk γ.canonicalWalk) :=
    Γγ.loopToFaceWord_withAreas A_poly hA_poly_pos _
  change levyMasterField (Γn.loopToFaceWord (P.toPlanarMap.cycleToFinWalk P.canonicalWalk)) Γn.area = _
  rw [hsub, hword_eq]; rfl

end FineInscribedData

end GenericImmersedC1Loop

end

end SymmetryPhysics.YangMills2D.CurvedC1Approximation
