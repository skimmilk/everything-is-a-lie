/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2DualityAndWu.DiagonalTubularLocal

/-!
# Diagonal Class and Fundamental-Class Pairing via the Tangent Tubular Neighborhood

Using the diagonal tubular neighborhood homeomorphism `D : DiagTubularData d M`
(`DiagonalTubularMap`), excision, and the tangent-bundle Thom class `U_{TM}`
(`ThomIsomorphism`, `BundleStiefelWhitney`), this module constructs:

1. `diagEquiv D k : H^k(TM, TM \ 0; 𝔽₂) ≃ₗ H^k(M × M, (M × M) \ Δ(M); 𝔽₂)` via open-set
   excision (`topRelCohomology_excision_open`) and `topPairHomeomorphEquiv D.homeo`.
2. The relative diagonal class `diagClassRel D := diagEquiv D d (thomClass d TM)` and its
   absolute image `diagClass D := relToAbs (diagClassRel D) ∈ H^d(M × M; 𝔽₂)`.
3. **Steenrod square identity (`ssetSq_diagClass`):**
   `Sq^k (diagClass D) = (p₁^* w_k(TM)) ⌣ diagClass D`.
4. **Diagonal pairing identity (`diagClass_cup_crossProd_eval`):** for all `p ≤ d`,
   `a ∈ H^p(M; 𝔽₂)`, `b ∈ H^{d - p}(M; 𝔽₂)`,
   `⟨(a × b) ⌣ diagClass D, [M × M]⟩ = ⟨a ⌣ b, [M]⟩`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology
open scoped Manifold ContDiff BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.DiagonalTubular

open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.Mod2RelativeHomology
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSquares
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
open SymmetryPhysics.Topology.GeometricBordism.Kunneth

/-! ### 1. Diagonal Excision Equivalence and Diagonal Class -/

/-- The complement of the diagonal `Δ(M)` inside `M × M`. -/
def diagCompl (M : Type) : Set (M × M) := {p | p.1 ≠ p.2}

lemma isOpen_diagCompl (M : Type) [TopologicalSpace M] [T2Space M] : IsOpen (diagCompl M) :=
  isOpen_ne_fun continuous_fst continuous_snd

section DiagClass

variable {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] [IsManifold (𝓡 d) ∞ M]

private abbrev TangentTotal (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] :=
  Bundle.TotalSpace (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d) (M := M))

private abbrev tangentNonzero (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] : Set (TangentTotal d M) :=
  nonzeroSet (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d) (M := M))

private lemma excW_subset (D : DiagTubularData d M) : D.Wᶜ ⊆ interior (tangentNonzero d M) := by
  rw [(isOpen_nonzeroSet (B := M) (F := EuclideanSpace ℝ (Fin d)) (E := TangentSpace (𝓡 d) (M := M))).interior_eq]
  intro p hp h0; apply hp
  have hp0 : p = Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin d)) p.1 0 := by
    cases p; exact congrArg (Bundle.TotalSpace.mk' _ _) h0
  rw [hp0]; exact D.zeroSection_subset_W p.1

private lemma excU_subset (D : DiagTubularData d M) : D.Uᶜ ⊆ interior (diagCompl M) := by
  rw [(isOpen_diagCompl M).interior_eq]
  rintro ⟨x, y⟩ hp hxy; apply hp; change x = y at hxy; subst hxy; exact D.diag_subset_U x

/-- Excision linear equivalence `H^k(TM, TM \ 0; 𝔽₂) ≃ₗ H^k(M × M, (M × M) \ Δ(M); 𝔽₂)` induced
by a diagonal tubular neighborhood `D : DiagTubularData d M`. -/
def diagEquiv (D : DiagTubularData d M) (k : ℕ) :
    topRelCohomology (TangentTotal d M) (tangentNonzero d M) k ≃ₗ[ZMod 2]
      topRelCohomology (M × M) (diagCompl M) k :=
  (topRelCohomology_excision_open D.isOpen_W (excW_subset D) k).trans
    ((topPairHomeomorphEquiv D.homeo (A := Subtype.val ⁻¹' diagCompl M)
        (B := Subtype.val ⁻¹' tangentNonzero d M) (fun p => D.homeo_nonzero p) k).trans
      (topRelCohomology_excision_open D.isOpen_U (excU_subset D) k).symm)

/-- The relative diagonal Thom class `δ_M ∈ H^d(M × M, (M × M) \ Δ(M); 𝔽₂)`. -/
def diagClassRel (D : DiagTubularData d M) : topRelCohomology (M × M) (diagCompl M) d :=
  diagEquiv D d (thomClass d (TangentSpace (𝓡 d) (M := M)))

/-- The absolute diagonal class `δ_M^abs ∈ H^d(M × M; 𝔽₂)`. -/
def diagClass (D : DiagTubularData d M) : topCohomology (M × M) d :=
  relToAbs (topSSet (M × M)) (subspaceSubcomplex (M × M) (diagCompl M)) d (diagClassRel D)

private lemma restrictU_diagEquiv (D : DiagTubularData d M) (k : ℕ)
    (z : topRelCohomology (TangentTotal d M) (tangentNonzero d M) k) :
    topRelCohomology_excision_open D.isOpen_U (excU_subset D) k (diagEquiv D k z) =
      topPairHomeomorphEquiv D.homeo (A := Subtype.val ⁻¹' diagCompl M)
        (B := Subtype.val ⁻¹' tangentNonzero d M) (fun p => D.homeo_nonzero p) k
        (topRelCohomology_excision_open D.isOpen_W (excW_subset D) k z) := by
  dsimp only [diagEquiv, LinearEquiv.trans_apply]
  exact (topRelCohomology_excision_open D.isOpen_U (excU_subset D) k).apply_symm_apply _

/-! ### 2. Steenrod Square Identity for the Diagonal Class -/

set_option maxHeartbeats 400000 in
private lemma relSq_diagClassRel (D : DiagTubularData d M) (k : ℕ) :
    relSq (topSSet (M × M)) (subspaceSubcomplex (M × M) (diagCompl M)) d k (diagClassRel D) =
      relCohomologyCast (topSSet (M × M)) (subspaceSubcomplex (M × M) (diagCompl M)) (Nat.add_comm k d)
        (cupRelRight (topSSet (M × M)) (subspaceSubcomplex (M × M) (diagCompl M))
          (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) k
            (bundleSWClass d (TangentSpace (𝓡 d) (M := M)) k))
          (diagClassRel D)) := by
  let eU := topRelCohomology_excision_open D.isOpen_U (excU_subset D)
  let eW := topRelCohomology_excision_open D.isOpen_W (excW_subset D)
  let eH := topPairHomeomorphEquiv D.homeo (A := Subtype.val ⁻¹' diagCompl M)
    (B := Subtype.val ⁻¹' tangentNonzero d M) (fun p => D.homeo_nonzero p)
  apply (eU (d + k)).injective
  have hspec' : relSq (topSSet (TangentTotal d M)) (subspaceSubcomplex (TangentTotal d M) (tangentNonzero d M))
      d k (thomClass d (TangentSpace (𝓡 d) (M := M))) =
      relCohomologyCast _ _ (Nat.add_comm k d)
        (cupRelRight (topSSet (TangentTotal d M)) (subspaceSubcomplex (TangentTotal d M) (tangentNonzero d M))
          (Mod2CapProduct.cohomologyMap
            (topSSetMap ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin d)) (TangentSpace (𝓡 d) (M := M))⟩) k
            (bundleSWClass d (TangentSpace (𝓡 d) (M := M)) k))
          (thomClass d (TangentSpace (𝓡 d) (M := M)))) := by
    have h1 := congrArg (relCohomologyCast _ _ (Nat.add_comm k d))
      (bundleSWClass_spec d (TangentSpace (𝓡 d) (M := M)) k)
    have hcancel : ∀ {a b : ℕ} (h : a = b) (z : topRelCohomology (TangentTotal d M) (tangentNonzero d M) a),
        relCohomologyCast _ _ h.symm (relCohomologyCast _ _ h z) = z := by rintro _ _ rfl _; rfl
    rw [hcancel (Nat.add_comm d k)] at h1; exact h1.symm
  have hL : eU (d + k) (relSq _ _ d k (diagClassRel D)) =
      eH (d + k) (eW (d + k) (relSq _ _ d k (thomClass d (TangentSpace (𝓡 d) (M := M))))) := by
    rw [excision_relSq, diagClassRel, restrictU_diagEquiv]
    have hH : eH (d + k) (relSq _ _ d k (eW d (thomClass d (TangentSpace (𝓡 d) (M := M))))) =
        relSq _ _ d k (eH d (eW d (thomClass d (TangentSpace (𝓡 d) (M := M))))) :=
      topRelCohomologyMap_relSq ⟨D.homeo, D.homeo.continuous⟩ (fun p hp => (D.homeo_nonzero p).mp hp) d k _
    rw [← hH, ← excision_relSq]
  have hcastH : ∀ z : topRelCohomology ↥D.W (Subtype.val ⁻¹' tangentNonzero d M) (k + d),
      eH (d + k) (relCohomologyCast _ _ (Nat.add_comm k d) z) =
        relCohomologyCast _ _ (Nat.add_comm k d) (eH (k + d) z) := fun z =>
    topRelCohomologyMap_cast' ⟨D.homeo, D.homeo.continuous⟩ (fun p hp => (D.homeo_nonzero p).mp hp) (Nat.add_comm k d) z
  rw [hL, hspec', excision_cast, excision_cast, hcastH]; congr 1
  rw [excision_cupRelRight, excision_cupRelRight]
  refine (topRelCohomologyMap_cupRelRight ⟨D.homeo, D.homeo.continuous⟩ (fun p hp => (D.homeo_nonzero p).mp hp) _ _).trans ?_
  apply congrArg₂ (fun a b => cupRelRight _ _ a b)
  · refine Quotient.inductionOn' (bundleSWClass d (TangentSpace (𝓡 d) (M := M)) k) fun c =>
      congrArg (Mod2CapProduct.cohomologyMk _ k) (Subtype.ext (funext fun σ =>
        congrArg c.1 (((TopCat.of M).toSSetObjEquiv _).injective (by ext t; exact D.homeo_proj _))))
  · exact (restrictU_diagEquiv D d (thomClass d (TangentSpace (𝓡 d) (M := M)))).symm

/-- **Steenrod Square Identity for the Diagonal Class:**
`Sq^k (diagClass D) = (p₁^* w_k(TM)) ⌣ diagClass D` in `H^{d + k}(M × M; 𝔽₂)`. -/
theorem ssetSq_diagClass (D : DiagTubularData d M) (k : ℕ) :
    ssetSq (topSSet (M × M)) d k (diagClass D) =
      Mod2CapProduct.cohomologyCast (topSSet (M × M)) (Nat.add_comm k d)
        (cup (topSSet (M × M))
          (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) k
            (bundleSWClass d (TangentSpace (𝓡 d) (M := M)) k))
          (diagClass D)) := by
  rw [diagClass, ← relToAbs_relSq d k (diagClassRel D), relSq_diagClassRel D k,
    relToAbs_cast, relToAbs_cupRelRight]

/-! ### 3. Diagonal Pairing Identity -/

/-- Via the tubular homotopy `p₁|_U ≃ p₂|_U`, cupping `diagClass D` with `a × b` equals cupping
`diagClass D` with `p₁^*(a ⌣ b)`. -/
lemma cup_crossProd_diagClass (D : DiagTubularData d M) {p q : ℕ}
    (a : topCohomology M p) (b : topCohomology M q) :
    cup (topSSet (M × M)) (crossProd a b) (diagClass D) =
      cup (topSSet (M × M))
        (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) (p + q) (cup (topSSet M) a b))
        (diagClass D) := by
  have hrel : cupRelRight (topSSet (M × M)) (subspaceSubcomplex (M × M) (diagCompl M))
        (crossProd a b) (diagClassRel D) =
      cupRelRight (topSSet (M × M)) (subspaceSubcomplex (M × M) (diagCompl M))
        (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) (p + q) (cup (topSSet M) a b))
        (diagClassRel D) := by
    apply (topRelCohomology_excision_open D.isOpen_U (excU_subset D) ((p + q) + d)).injective
    rw [excision_cupRelRight, excision_cupRelRight]
    refine congrArg (fun u => cupRelRight _ _ u _) ?_
    have hcomp_cup : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
        (u : topCohomology Y p) (v : topCohomology Y q),
        Mod2CapProduct.cohomologyMap (topSSetMap f) (p + q) (cup (topSSet Y) u v) =
          cup (topSSet X) (Mod2CapProduct.cohomologyMap (topSSetMap f) p u)
            (Mod2CapProduct.cohomologyMap (topSSetMap f) q v) :=
      fun _ u v => Quotient.inductionOn₂' u v fun _ _ => rfl
    have hcomp2 : ∀ {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
        (f : C(X, Y)) (g : C(Y, Z)) (k : ℕ) (u : topCohomology Z k),
        Mod2CapProduct.cohomologyMap (topSSetMap f) k (Mod2CapProduct.cohomologyMap (topSSetMap g) k u) =
          Mod2CapProduct.cohomologyMap (topSSetMap (g.comp f)) k u :=
      fun _ _ _ u => Quotient.inductionOn' u fun _ => rfl
    rw [crossProd_apply, hcomp_cup, hcomp_cup, hcomp_cup, hcomp2, hcomp2, hcomp2]
    have hhom := LinearMap.congr_fun (topCohomologyMap_eq_of_homotopy D.projHomotopy q) b
    change cup (topSSet ↥D.U)
        (Mod2CapProduct.cohomologyMap (topSSetMap ⟨fun p : ↥D.U => p.1.1, continuous_fst.comp continuous_subtype_val⟩) p a)
        (Mod2CapProduct.cohomologyMap (topSSetMap ⟨fun p : ↥D.U => p.1.2, continuous_snd.comp continuous_subtype_val⟩) q b) =
      cup (topSSet ↥D.U)
        (Mod2CapProduct.cohomologyMap (topSSetMap ⟨fun p : ↥D.U => p.1.1, continuous_fst.comp continuous_subtype_val⟩) p a)
        (Mod2CapProduct.cohomologyMap (topSSetMap ⟨fun p : ↥D.U => p.1.1, continuous_fst.comp continuous_subtype_val⟩) q b)
    rw [hhom]
  rw [diagClass, ← relToAbs_cupRelRight, hrel, relToAbs_cupRelRight]

private lemma diagLocalCup_ne_zero (D : DiagTubularData d M) (x : M)
    (α : topRelCohomology M ({x}ᶜ : Set M) d) (hα_ne : α ≠ 0) :
    openRelCup (isOpen_compl_singleton.prod isOpen_univ) (isOpen_diagCompl M)
      (topRelCohomologyMap (A := ({x}ᶜ : Set M) ×ˢ Set.univ) (B := ({x}ᶜ : Set M))
        ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) d α)
      (diagClassRel D) ≠ 0 := by
  obtain ⟨ψ₁, F_W, hψ₁_zero, hF_proj, hF_nz, hα_pull_ne, hfib_pull_ne⟩ :=
    exists_localBundleChart (TangentSpace (𝓡 d) (M := M)) D.isOpen_W D.zeroSection_subset_W x
  let hSymm : C(↥D.W, ↥D.U) := ⟨D.homeo.symm, D.homeo.symm.continuous⟩
  let F : C((Fin d → ℝ) × (Fin d → ℝ), M × M) := (subspaceInclusion D.U).comp (hSymm.comp F_W)
  have hF_fst : ∀ p, (F p).1 = ψ₁ p.1 := fun p => by
    have h1 := D.homeo_proj (D.homeo.symm (F_W p)); rw [D.homeo.apply_symm_apply] at h1
    exact h1.symm.trans (hF_proj p)
  have hF_U1 : Set.MapsTo F (finNonzero d ×ˢ Set.univ) (({x}ᶜ : Set M) ×ˢ Set.univ) := fun p hp =>
    ⟨by change (F p).1 ≠ x; rw [hF_fst p]; exact fun h => hp.1 ((hψ₁_zero p.1).mp h), trivial⟩
  have hF_diagM : Set.MapsTo F (Set.univ ×ˢ finNonzero d) (diagCompl M) := fun p hp => by
    have h1 := D.homeo_nonzero (D.homeo.symm (F_W p)); rw [D.homeo.apply_symm_apply] at h1
    exact h1.mpr ((hF_nz p).mpr hp.2)
  have hpull_α : topRelCohomologyMap (A := finNonzero d) (B := ({x}ᶜ : Set M)) ψ₁
      (fun u hu h => hu ((hψ₁_zero u).mp h)) d α = finRealThomClass d :=
    finRealThomClass_unique d _ (hα_pull_ne α hα_ne)
  have hpull_δ : topRelCohomologyMap (A := Set.univ ×ˢ finNonzero d) (B := diagCompl M) F hF_diagM d (diagClassRel D) =
      topRelCohomologyMap (A := Set.univ ×ˢ finNonzero d) (B := finNonzero d) ⟨Prod.snd, continuous_snd⟩
        (fun _ h => h.2) d (finRealThomClass d) := by
    let G : C((Fin d → ℝ) × (Fin d → ℝ), TangentTotal d M) := (subspaceInclusion D.W).comp F_W
    have hG_nz : Set.MapsTo G (Set.univ ×ˢ finNonzero d) (tangentNonzero d M) := fun p hp => (hF_nz p).mpr hp.2
    have hpull_G : topRelCohomologyMap (A := Set.univ ×ˢ finNonzero d) (B := diagCompl M) F hF_diagM d (diagClassRel D) =
        topRelCohomologyMap (A := Set.univ ×ˢ finNonzero d) (B := tangentNonzero d M) G hG_nz d
          (thomClass d (TangentSpace (𝓡 d) (M := M))) := by
      have h1 : topRelCohomologyMap (A := Set.univ ×ˢ finNonzero d) (B := diagCompl M) F hF_diagM d (diagClassRel D) =
          topRelCohomologyMap (A := Set.univ ×ˢ finNonzero d) (B := Subtype.val ⁻¹' diagCompl M) (hSymm.comp F_W)
            (fun _ hp => hF_diagM hp) d (topRelCohomology_excision_open D.isOpen_U (excU_subset D) d (diagClassRel D)) := by
        rw [topRelCohomology_excision_open_apply]
        exact topRelCohomologyMap_comp (hSymm.comp F_W) (subspaceInclusion D.U) (fun _ hp => hF_diagM hp) (fun _ h => h) d _
      rw [h1, diagClassRel, restrictU_diagEquiv, topRelCohomology_excision_open_apply]
      let hHomeo : C(↥D.U, ↥D.W) := ⟨D.homeo, D.homeo.continuous⟩
      have h2 := topRelCohomologyMap_comp (hSymm.comp F_W) hHomeo
        (fun _ hp => hF_diagM hp) (fun p hp => (D.homeo_nonzero p).mp hp) d
        (topRelCohomologyMap (subspaceInclusion D.W) (fun _ h => h) d (thomClass d (TangentSpace (𝓡 d) (M := M))))
      have h3 := topRelCohomologyMap_comp (hHomeo.comp (hSymm.comp F_W))
        (subspaceInclusion D.W) (fun _ hp => (D.homeo_nonzero _).mp (hF_diagM hp)) (fun _ h => h) d
        (thomClass d (TangentSpace (𝓡 d) (M := M)))
      exact h2.symm.trans (h3.symm.trans (topRelCohomologyMap_congr_fun
        (fun p => congrArg Subtype.val (D.homeo.apply_symm_apply (F_W p))) _ _ d _))
    rw [hpull_G]
    let eDim := ((trivialBundleThomIso (Fin d → ℝ) d 0).trans (relCohomologyCastEquiv (Nat.zero_add d))).symm.trans
      (finRealCohomologyZeroEquiv d)
    let i₀ : C(Fin d → ℝ, (Fin d → ℝ) × (Fin d → ℝ)) := ⟨fun v => (0, v), continuous_const.prodMk continuous_id⟩
    have hLHS_ne : topRelCohomologyMap (A := Set.univ ×ˢ finNonzero d) (B := tangentNonzero d M) G hG_nz d
        (thomClass d (TangentSpace (𝓡 d) (M := M))) ≠ 0 := fun h0 => hfib_pull_ne <| by
      have hc := topRelCohomologyMap_comp (A := finNonzero d) (B := Set.univ ×ˢ finNonzero d) (C := tangentNonzero d M)
        i₀ G (fun _ h => ⟨trivial, h⟩) hG_nz d (thomClass d (TangentSpace (𝓡 d) (M := M)))
      exact hc.trans (by rw [h0, map_zero])
    have hRHS_ne : topRelCohomologyMap (A := Set.univ ×ˢ finNonzero d) (B := finNonzero d) ⟨Prod.snd, continuous_snd⟩
        (fun _ h => h.2) d (finRealThomClass d) ≠ 0 := fun h0 => by
      have h1 : topRelCohomologyMap (A := finNonzero d) (B := Set.univ ×ˢ finNonzero d) i₀ (fun _ h => ⟨trivial, h⟩) d
          (topRelCohomologyMap (A := Set.univ ×ˢ finNonzero d) (B := finNonzero d) ⟨Prod.snd, continuous_snd⟩
            (fun _ h => h.2) d (finRealThomClass d)) = finRealThomClass d :=
        Quotient.inductionOn' (finRealThomClass d) fun _ => rfl
      rw [h0, map_zero] at h1; exact finRealThomClass_ne_zero d h1.symm
    exact eDim.injective (zmod2_eq_of_ne_zero
      (fun h => hLHS_ne (eDim.injective (h.trans (map_zero eDim).symm)))
      (fun h => hRHS_ne (eDim.injective (h.trans (map_zero eDim).symm))))
  intro hγ0
  have hF_nat := openRelCup_natural ((isOpen_finNonzero d).prod isOpen_univ) (isOpen_univ.prod (isOpen_finNonzero d))
    (isOpen_compl_singleton.prod isOpen_univ) (isOpen_diagCompl M) F hF_U1 hF_diagM
    (topRelCohomologyMap (A := ({x}ᶜ : Set M) ×ˢ Set.univ) (B := ({x}ᶜ : Set M)) ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) d α)
    (diagClassRel D)
  have hF_fst_pull : topRelCohomologyMap (A := finNonzero d ×ˢ Set.univ) (B := ({x}ᶜ : Set M) ×ˢ Set.univ) F hF_U1 d
      (topRelCohomologyMap (A := ({x}ᶜ : Set M) ×ˢ Set.univ) (B := ({x}ᶜ : Set M)) ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) d α) =
      topRelCohomologyMap (A := finNonzero d ×ˢ Set.univ) (B := finNonzero d) ⟨Prod.fst, continuous_fst⟩
        (fun _ h => h.1) d (finRealThomClass d) := by
    rw [← hpull_α]
    exact topRelCohomologyMap_comp_congr F ⟨Prod.fst, continuous_fst⟩ ⟨Prod.fst, continuous_fst⟩ ψ₁
      hF_U1 (fun _ h => h.1) (fun _ h => h.1) (fun u hu h => hu ((hψ₁_zero u).mp h)) hF_fst d α
  rw [hF_fst_pull, hpull_δ, ← finRealThomClass_prod d d, hγ0, map_zero] at hF_nat
  exact finRealThomClass_ne_zero (d + d)
    ((topPairHomeomorphEquiv (finAddHomeomorph d d) (finAddHomeomorph_nonzero d d) (d + d)).injective
      (hF_nat.symm.trans (map_zero _).symm))

/-- For every top-degree class `c ∈ H^d(M; 𝔽₂)`,
`⟨p₁^* c ⌣ diagClass D, [M × M]⟩ = ⟨c, [M]⟩`. -/
theorem diagClass_cup_fst_eval (D : DiagTubularData d M) (c : topCohomology M d) :
    Mod2CapProduct.homologyKronecker (topSSet (M × M)) (d + d)
        (cup (topSSet (M × M))
          (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) d c)
          (diagClass D))
        (globalFundClass (manifoldOrientationSystem (d + d) (ProdModelTransport (finAddCLE d d) (M × M)))) =
      Mod2CapProduct.homologyKronecker (topSSet M) d c
        (globalFundClass (manifoldOrientationSystem d M)) := by
  let P := ProdModelTransport (finAddCLE d d) (M × M)
  let ψ : topCohomology M d →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => Mod2CapProduct.homologyKronecker (topSSet (M × M)) (d + d)
        (cup (topSSet (M × M)) (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) d x) (diagClass D))
        (globalFundClass (manifoldOrientationSystem (d + d) P))
      map_add' := fun x y => by simp [map_add]
      map_smul' := fun r x => by simp [map_smul] }
  obtain ⟨z₀, hz₀⟩ := exists_homology_of_functional (X := M) d (manifold_homology_finite d (M := M) d) ψ
  have hz₀_eq : z₀ = manifoldFundamentalClass d M := by
    refine manifoldFundamentalClass_unique fun x => ?_
    obtain ⟨α, hα⟩ := exists_local_relClass_eval_one (d := d) M x
    have hα_ne : α ≠ 0 := fun h0 => by rw [h0, map_zero, map_zero, LinearMap.zero_apply] at hα; exact zero_ne_one hα
    let U₁ : Set (M × M) := ({x}ᶜ : Set M) ×ˢ Set.univ
    have hU₁ : IsOpen U₁ := isOpen_compl_singleton.prod isOpen_univ
    have hUn : U₁ ∪ diagCompl M = ({(x, x)}ᶜ : Set (M × M)) := by
      ext ⟨u, v⟩; simp only [U₁, diagCompl, Set.mem_union, Set.mem_prod, Set.mem_compl_iff, Set.mem_singleton_iff,
        Set.mem_univ, and_true, Set.mem_ofPred_eq, Prod.mk.injEq]
      by_cases hu : u = x <;> simp [hu, eq_comm]
    let γ₀ := openRelCup hU₁ (isOpen_diagCompl M)
      (topRelCohomologyMap (A := U₁) (B := ({x}ᶜ : Set M)) ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) d α) (diagClassRel D)
    let px : P := (x, x)
    let γ : topRelCohomology P ({px}ᶜ : Set P) (d + d) := topRelCohomologyCastSet (X := M × M) hUn (d + d) γ₀
    have hγ_ne : γ ≠ 0 := fun h0 =>
      diagLocalCup_ne_zero D x α hα_ne ((topRelCohomologyCastSet (X := M × M) hUn (d + d)).injective (h0.trans (map_zero _).symm))
    have htoAbs_γ : relToAbs (topSSet P) (subspaceSubcomplex P ({px}ᶜ : Set P)) (d + d) γ =
        cup (topSSet (M × M))
          (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) d
            (relToAbs (topSSet M) (subspaceSubcomplex M ({x}ᶜ : Set M)) d α)) (diagClass D) := by
      have hcast_abs : ∀ {A B : Set (M × M)} (hAB : A = B) (z : topRelCohomology (M × M) A (d + d)),
          relToAbs (topSSet (M × M)) (subspaceSubcomplex (M × M) B) (d + d)
            (topRelCohomologyCastSet (X := M × M) hAB (d + d) z) =
          relToAbs (topSSet (M × M)) (subspaceSubcomplex (M × M) A) (d + d) z := by rintro _ _ rfl _; rfl
      have hnat1 : relToAbs (topSSet (M × M)) (subspaceSubcomplex (M × M) U₁) d
            (topRelCohomologyMap (A := U₁) (B := ({x}ᶜ : Set M)) ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) d α) =
          Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) d
            (relToAbs (topSSet M) (subspaceSubcomplex M ({x}ᶜ : Set M)) d α) := Quotient.inductionOn' α fun _ => rfl
      refine (hcast_abs hUn γ₀).trans ((relToAbs_openRelCup hU₁ (isOpen_diagCompl M) _ _).trans ?_)
      rw [hnat1]; rfl
    have hψ_ne : ψ (relToAbs (topSSet M) (subspaceSubcomplex M ({x}ᶜ : Set M)) d α) ≠ 0 := by
      change Mod2CapProduct.homologyKronecker (topSSet P) (d + d)
        (cup (topSSet (M × M)) (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) d (relToAbs _ _ d α)) (diagClass D))
        (globalFundClass (manifoldOrientationSystem (d + d) P)) ≠ 0
      rw [← htoAbs_γ, ← relKroneckerEval_quotHomologyMap ({px}ᶜ : Set P) (d + d) γ, topHomologyEquivMod2_globalFundClass P]
      let f := Mod2RelativeHomology.relUniversalCoeffEquiv P ({px}ᶜ : Set P) (d + d)
        (topRelCohomologyEquivMod2 P ({px}ᶜ : Set P) (d + d) γ)
      have hf_ne : f ≠ 0 := fun h0 => hγ_ne <| (topRelCohomologyEquivMod2 P ({px}ᶜ : Set P) (d + d)).injective
        ((Mod2RelativeHomology.relUniversalCoeffEquiv P ({px}ᶜ : Set P) (d + d)).injective (h0.trans (by simp)))
      have hloc_ne := localHomologyMap_manifoldFundamentalClass_ne_zero (d := d + d) (M := P) px
      let eZ := localHomologyEquivZMod2 (d := d + d) (M := P) px
      intro h0; apply hf_ne; refine LinearMap.ext fun z => ?_
      by_cases hz : eZ z = 0
      · rw [eZ.injective (hz.trans (map_zero eZ).symm), map_zero, LinearMap.zero_apply]
      · rw [eZ.injective (zmod2_eq_of_ne_zero hz fun h => hloc_ne (eZ.injective (h.trans (map_zero eZ).symm)))]; exact h0
    intro hz0_loc
    have hev0 : Mod2RelativeHomology.relKroneckerEval M ({x}ᶜ : Set M) d
        (topRelCohomologyEquivMod2 M ({x}ᶜ : Set M) d α) (localHomologyMap M x d z₀) = 0 := by rw [hz0_loc, map_zero]
    rw [← (topHomologyEquivMod2 M d).apply_symm_apply z₀] at hev0
    change Mod2RelativeHomology.relKroneckerEval M ({x}ᶜ : Set M) d (topRelCohomologyEquivMod2 M ({x}ᶜ : Set M) d α)
      (Mod2RelativeHomology.quotHomologyMap M ({x}ᶜ : Set M) d
        (topHomologyEquivMod2 M d ((topHomologyEquivMod2 M d).symm z₀))) = 0 at hev0
    rw [relKroneckerEval_quotHomologyMap, hz₀] at hev0; exact hψ_ne hev0
  have hfund : (topHomologyEquivMod2 M d).symm z₀ = globalFundClass (manifoldOrientationSystem d M) := by
    rw [hz₀_eq, ← topHomologyEquivMod2_globalFundClass M, LinearEquiv.symm_apply_apply]
  exact (hz₀ c).symm.trans (by rw [hfund])

/-- **Diagonal Pairing Identity:** for all `p ≤ d`, `a ∈ H^p(M; 𝔽₂)`, `b ∈ H^{d - p}(M; 𝔽₂)`,
`⟨(a × b) ⌣ diagClass D, [M × M]⟩ = ⟨a ⌣ b, [M]⟩`. -/
theorem diagClass_cup_crossProd_eval (D : DiagTubularData d M) {p : ℕ} (hp : p ≤ d)
    (a : topCohomology M p) (b : topCohomology M (d - p)) :
    Mod2CapProduct.homologyKronecker (topSSet (M × M)) (d + d)
        (cup (topSSet (M × M))
          (Mod2CapProduct.cohomologyCast (topSSet (M × M)) (Nat.add_sub_of_le hp) (crossProd a b))
          (diagClass D))
        (globalFundClass (manifoldOrientationSystem (d + d) (ProdModelTransport (finAddCLE d d) (M × M)))) =
      Mod2CapProduct.homologyKronecker (topSSet M) d
        (Mod2CapProduct.cohomologyCast (topSSet M) (Nat.add_sub_of_le hp) (cup (topSSet M) a b))
        (globalFundClass (manifoldOrientationSystem d M)) := by
  have hcup_cast : ∀ {k l : ℕ} (hk : k = l) (u : topCohomology (M × M) k),
      cup (topSSet (M × M)) (Mod2CapProduct.cohomologyCast (topSSet (M × M)) hk u) (diagClass D) =
        Mod2CapProduct.cohomologyCast (topSSet (M × M)) (congrArg (· + d) hk)
          (cup (topSSet (M × M)) u (diagClass D)) := by rintro _ _ rfl _; rfl
  have hmap_cast : ∀ {k l : ℕ} (hk : k = l) (u : topCohomology M k),
      Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) l (Mod2CapProduct.cohomologyCast (topSSet M) hk u) =
        Mod2CapProduct.cohomologyCast (topSSet (M × M)) hk
          (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) k u) := by rintro _ _ rfl _; rfl
  rw [← diagClass_cup_fst_eval D, hmap_cast, hcup_cast, hcup_cast, cup_crossProd_diagClass D a b]

end DiagClass

end SymmetryPhysics.Topology.GeometricBordism.DiagonalTubular
