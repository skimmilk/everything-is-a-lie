/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.ReducedRelCollar

/-!
# Conical Suspension Isomorphism for Well-Pointed Spaces

Builds on `ReducedRelCollar` to prove the conical suspension isomorphism in reduced mod-2
simplicial cohomology:

1. **Conical suspension map (`coneSuspSimp`, `coneSuspCohMap`, `seqLoopCohStep_singSpectrum_eq`):**
   factors the sequential spectrum cohomology step `seqLoopCohStep (singSpectrum E)` through
   `coneSuspCohMap (E.space n) (E.base n)`.
2. **Suspension collar (`suspPointedCollar`):** lifts any `PointedCollar Y y₀` to a
   `PointedCollar` on `ReducedSuspension Y y₀`.
3. **Conical suspension isomorphism (`coneSuspCohMap_bijective`):** proves that for every
   `T1Space` `(Y, y₀)` with a `PointedCollar`,
   `coneSuspCohMap Y y₀ m : H̃^{m+1}(Σ Y, *; 𝔽₂) →ₗ H̃^m(Y, y₀; 𝔽₂)` is bijective for all `m : ℕ`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial Set Function Filter Topology Metric
open scoped BigOperators unitInterval Classical
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
  SymmetryPhysics.Topology.GeometricBordism.Mod2RelativeHomology
  SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
  SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
  SymmetryPhysics.Topology.GeometricBordism.ReducedSSetCohomology
  SymmetryPhysics.Topology.GeometricBordism.Thom
  SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
  SymmetryPhysics.Topology.GeometricBordism.KanLoop
  SymmetryPhysics.Topology.GeometricBordism.SingSpectrum
  SymmetryPhysics.Topology.GeometricBordism.SpectrumCohomology
  SymmetryPhysics.Topology.GeometricBordism.StableHomotopy

namespace SymmetryPhysics.Topology.GeometricBordism.ConeSuspCohomology

private def coneSuspApp (Y : Type) [TopologicalSpace Y] (y₀ : Y) (q : SimplexCategoryᵒᵖ)
    (x : (topSSet Y).obj q) :
    (kanLoopSpace (topSSet (ReducedSuspension Y y₀)) (topPt (suspBasepoint y₀))).obj q :=
  let fTop := (TopCat.of Y).toSSetObjEquiv q x
  let gSimp := ((TopCat.of (ReducedSuspension Y y₀)).toSSetObjEquiv (op (shiftObj q.unop))).symm (coneSuspMap y₀ fTop)
  ⟨gSimp,
    by apply (TopCat.toSSetObj₀Equiv (X := TopCat.of (ReducedSuspension Y y₀))).injective; rw [Equiv.apply_symm_apply]
       change ((TopCat.of (ReducedSuspension Y y₀)).toSSetObjEquiv (op ⦋0⦌) ((topSSet _).map (fromZero q.unop).op gSimp)) default = _
       rw [TopCat.toSSetObjEquiv_naturality_apply, Equiv.apply_symm_apply,
         show (default : stdSimplex ℝ (Fin 1)) = stdSimplex.vertex 0 from Subsingleton.elim _ _, stdSimplex.map_vertex]
       exact coneSuspMap_vertexZero y₀ fTop,
    by apply ((TopCat.of (ReducedSuspension Y y₀)).toSSetObjEquiv q).injective; ext t
       change ((TopCat.of (ReducedSuspension Y y₀)).toSSetObjEquiv q ((topSSet _).δ (0 : Fin (q.unop.len + 2)) gSimp)) t =
         ((TopCat.of (ReducedSuspension Y y₀)).toSSetObjEquiv q (constSimplex (topSSet _) (topPt (suspBasepoint y₀)) q.unop)) t
       rw [TopCat.toSSetObjEquiv_δ_apply, Equiv.apply_symm_apply, topSSetObjEquiv_constSimplex (suspBasepoint y₀) q.unop.len t]
       exact coneSuspMap_faceZero y₀ fTop t⟩

private lemma coneSuspApp_val (Y : Type) [TopologicalSpace Y] (y₀ : Y) (q : SimplexCategoryᵒᵖ)
    (x : (topSSet Y).obj q) :
    (coneSuspApp Y y₀ q x).1 =
      ((TopCat.of (ReducedSuspension Y y₀)).toSSetObjEquiv (op (shiftObj q.unop))).symm
        (coneSuspMap y₀ ((TopCat.of Y).toSSetObjEquiv q x)) := rfl

/-- Pointed simplicial map `Sing(Y) ⟶ Ω_L(Sing(Σ Y))` given by `coneSuspMap`. -/
def coneSuspSimp (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    topSSet Y ⟶ kanLoopSpace (topSSet (ReducedSuspension Y y₀)) (topPt (suspBasepoint y₀)) where
  app q := TypeCat.ofHom (coneSuspApp Y y₀ q)
  naturality q₁ q₂ φ := by
    apply ConcreteCategory.hom_ext; intro x; apply Subtype.ext
    change (coneSuspApp Y y₀ q₂ ((topSSet Y).map φ x)).1 =
      (topSSet (ReducedSuspension Y y₀)).map (shiftMap φ.unop).op (coneSuspApp Y y₀ q₁ x).1
    rw [coneSuspApp_val, coneSuspApp_val]
    apply ((TopCat.of (ReducedSuspension Y y₀)).toSSetObjEquiv (op (shiftObj q₂.unop))).injective
    apply ContinuousMap.ext; intro t
    rw [Equiv.apply_symm_apply, TopCat.toSSetObjEquiv_naturality_apply, Equiv.apply_symm_apply]
    have hnat : (TopCat.of Y).toSSetObjEquiv q₂ ((topSSet Y).map φ x) =
        ((TopCat.of Y).toSSetObjEquiv q₁ x).comp ⟨stdSimplex.map (⇑(ConcreteCategory.hom φ.unop)), stdSimplex.continuous_map _⟩ :=
      ContinuousMap.ext fun z => TopCat.toSSetObjEquiv_naturality_apply (X := TopCat.of Y) φ.unop x z
    rw [hnat, coneSuspMap_natural]

lemma coneSuspSimp_base (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    (coneSuspSimp Y y₀).app (op ⦋0⦌) (topPt y₀) =
      kanLoopBase (topSSet (ReducedSuspension Y y₀)) (topPt (suspBasepoint y₀)) := by
  apply Subtype.ext; change (coneSuspApp Y y₀ (op ⦋0⦌) (topPt y₀)).1 = _; rw [coneSuspApp_val]
  apply ((TopCat.of (ReducedSuspension Y y₀)).toSSetObjEquiv (op ⦋1⦌)).injective; ext t
  rw [Equiv.apply_symm_apply]
  change coneSuspMap y₀ ((TopCat.of Y).toSSetObjEquiv (op ⦋0⦌) (topPt y₀)) t =
    ((TopCat.of (ReducedSuspension Y y₀)).toSSetObjEquiv (op ⦋1⦌)
      (constSimplex (topSSet (ReducedSuspension Y y₀)) (topPt (suspBasepoint y₀)) ⦋1⦌)) t
  rw [topSSetObjEquiv_constSimplex (suspBasepoint y₀) 1 t]
  have hconst : (TopCat.of Y).toSSetObjEquiv (op ⦋0⦌) (topPt y₀) = ContinuousMap.const (stdSimplex ℝ (Fin 1)) y₀ :=
    ContinuousMap.ext fun z => by rw [show z = default from Subsingleton.elim _ _]; exact (TopCat.toSSetObj₀Equiv (X := TopCat.of Y)).apply_symm_apply y₀
  rw [hconst, coneSuspMap_const]

/-- Conical suspension homomorphism `H̃^{m+1}(Σ Y, *; 𝔽₂) →ₗ H̃^m(Y, y₀; 𝔽₂)`. -/
def coneSuspCohMap (Y : Type) [TopologicalSpace Y] (y₀ : Y) (m : ℕ) :
    ReducedCohomology (topSSet (ReducedSuspension Y y₀)) (topPt (suspBasepoint y₀)) (m + 1) →ₗ[ZMod 2]
      ReducedCohomology (topSSet Y) (topPt y₀) m :=
  (reducedCohomologyMap (coneSuspSimp Y y₀) (coneSuspSimp_base Y y₀) m).comp
    (loopCohomologyMap (topSSet (ReducedSuspension Y y₀)) (topPt (suspBasepoint y₀)) m)

lemma seqLoopCohStep_singSpectrum_eq (E : Spectrum) (d n : ℕ)
    (z : ReducedCohomology (topSSet (E.space (n + 1))) (topPt (E.base (n + 1))) (d + (n + 1))) :
    seqLoopCohStep (singSpectrum E).space (singSpectrum E).base (singSpectrum E).structMap
        (singSpectrum E).structMap_base d n z =
      coneSuspCohMap (E.space n) (E.base n) (d + n)
        (reducedCohomologyMap (topSSetMap (E.structMap n)) (topSSetMap_topPt (E.structMap n) (E.structMap_base n))
          (d + n + 1) (gradCast (M := ReducedCohomology _ _) (by omega) z)) :=
  Submodule.Quotient.induction_on _ z fun α => by
    change reducedCohomologyMk _ _ (d + n) _ = reducedCohomologyMk _ _ (d + n) _
    refine congrArg (reducedCohomologyMk _ _ (d + n)) (Subtype.ext (funext fun sim => ?_))
    change α.1 _ = α.1 _; congr 1

private def coneBoundary {Y : Type*} (y₀ : Y) (p : Y × I) : Prop := p.1 = y₀ ∨ p.2 = 1
private def coneSetoid (Y : Type*) (y₀ : Y) : Setoid (Y × I) where
  r p q := p = q ∨ (coneBoundary y₀ p ∧ coneBoundary y₀ q)
  iseqv := ⟨fun _ => Or.inl rfl, fun h => h.imp Eq.symm fun ⟨a, b⟩ => ⟨b, a⟩, fun h1 h2 => by
    rcases h1 with rfl | ⟨a, _⟩; exact h2; rcases h2 with rfl | ⟨_, c⟩; exact Or.inr ⟨a, ‹_›⟩; exact Or.inr ⟨a, c⟩⟩
private def ReducedCone (Y : Type*) (y₀ : Y) : Type _ := Quotient (coneSetoid Y y₀)
private instance instTopologicalSpaceReducedCone (Y : Type*) [TopologicalSpace Y] (y₀ : Y) :
    TopologicalSpace (ReducedCone Y y₀) := instTopologicalSpaceQuotient
private def coneMk {Y : Type*} (y₀ : Y) (y : Y) (s : I) : ReducedCone Y y₀ := Quotient.mk (coneSetoid Y y₀) (y, s)
private def coneBasepoint {Y : Type*} (y₀ : Y) : ReducedCone Y y₀ := coneMk y₀ y₀ 0
private lemma coneMk_eq_basepoint {Y : Type*} {y₀ y : Y} {s : I} (h : y = y₀ ∨ s = 1) :
    coneMk y₀ y s = coneBasepoint y₀ := Quotient.sound (Or.inr ⟨h, Or.inl rfl⟩)
private def coneIncl {Y : Type*} [TopologicalSpace Y] (y₀ : Y) : C(Y, ReducedCone Y y₀) :=
  ⟨fun y => coneMk y₀ y 0, continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)⟩
private lemma coneIncl_injective {Y : Type*} [TopologicalSpace Y] (y₀ : Y) : Function.Injective (coneIncl y₀) :=
  fun _ _ h => (Quotient.exact h).elim (congrArg Prod.fst) fun ⟨h1, h2⟩ =>
    (h1.resolve_right (fun r => zero_ne_one (congrArg Subtype.val r))).trans
      (h2.resolve_right (fun r => zero_ne_one (congrArg Subtype.val r))).symm

private lemma coneIncl_isInducing {Y : Type*} [TopologicalSpace Y] (y₀ : Y) : IsInducing (coneIncl y₀) := by
  rw [isInducing_iff]; refine TopologicalSpace.ext_iff.mpr fun U => ?_; simp only [isOpen_induced_iff]
  refine ⟨fun hU => ?_, fun ⟨V, hV, hVU⟩ => hVU ▸ hV.preimage (coneIncl y₀).continuous⟩
  by_cases hy0 : y₀ ∈ U
  · let V : Set (ReducedCone Y y₀) := Set.ofPred fun x => ∀ y s, coneMk y₀ y s = x → y ∈ U ∨ 1 / 2 < s.1
    have hbd : ∀ {y' : Y} {s' : I}, coneBoundary y₀ (y', s') → y' ∈ U ∨ 1 / 2 < s'.1 := fun h =>
      h.imp (fun r => by subst r; exact hy0) fun r => by rw [congrArg Subtype.val r]; norm_num
    refine ⟨V, ?_, Set.ext fun y => ⟨fun h => (h y 0 rfl).resolve_right (by norm_num), fun hy y' s' h' =>
      (Quotient.exact h').elim (fun heq => by obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact Or.inl hy) fun ⟨h1, _⟩ => hbd h1⟩⟩
    change IsOpen (Quotient.mk (coneSetoid Y y₀) ⁻¹' V)
    rw [show Quotient.mk (coneSetoid Y y₀) ⁻¹' V = (Prod.fst ⁻¹' U) ∪ Set.ofPred (fun p : Y × I => (1 / 2 : ℝ) < p.2.1) from
      Set.ext fun ⟨y, s⟩ => ⟨fun h => h y s rfl, fun h y' s' h' =>
        (Quotient.exact h').elim (fun heq => by obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq; exact h) fun ⟨h1, _⟩ => hbd h1⟩]
    exact (hU.preimage continuous_fst).union (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd))
  · let S : Set (Y × I) := U ×ˢ Set.ofPred (fun s : I => s.1 < (1 / 2 : ℝ))
    have hnot : ∀ {y' : Y} {s' : I}, y' ∈ U → s'.1 < 1 / 2 → ¬ coneBoundary y₀ (y', s') := fun hy' hs' h =>
      h.elim (fun r => hy0 (r ▸ hy')) fun r => by rw [congrArg Subtype.val r] at hs'; norm_num at hs'
    refine ⟨Quotient.mk (coneSetoid Y y₀) '' S, ?_, Set.ext fun y =>
      ⟨fun ⟨⟨y', s'⟩, ⟨hy', hs'⟩, h'⟩ => (Quotient.exact h').elim (fun heq => (Prod.mk.inj heq).1 ▸ hy') fun ⟨h1, _⟩ => False.elim (hnot hy' hs' h1),
       fun hy => ⟨(y, 0), ⟨hy, show (0 : I).1 < 1 / 2 by norm_num⟩, rfl⟩⟩⟩
    change IsOpen (Quotient.mk (coneSetoid Y y₀) ⁻¹' (Quotient.mk (coneSetoid Y y₀) '' S))
    rw [show Quotient.mk (coneSetoid Y y₀) ⁻¹' (Quotient.mk (coneSetoid Y y₀) '' S) = S from Set.ext fun ⟨y, s⟩ =>
      ⟨fun ⟨⟨y', s'⟩, ⟨hy', hs'⟩, h'⟩ => (Quotient.exact h').elim (fun heq => heq ▸ ⟨hy', hs'⟩) fun ⟨h1, _⟩ => False.elim (hnot hy' hs' h1),
       fun h => ⟨(y, s), h, rfl⟩⟩]
    exact hU.prod (isOpen_lt continuous_subtype_val continuous_const)

private def coneToSusp {Y : Type*} [TopologicalSpace Y] (y₀ : Y) : C(ReducedCone Y y₀, ReducedSuspension Y y₀) where
  toFun := Quotient.lift (fun p : Y × I => suspMk y₀ p.1 p.2) fun p q h =>
    h.elim (congrArg _) fun ⟨hp, hq⟩ => by rw [suspMk_eq_basepoint (x₀ := y₀) (hp.imp id Or.inr), suspMk_eq_basepoint (x₀ := y₀) (hq.imp id Or.inr)]
  continuous_toFun := (continuous_quotient_mk' (s := suspSetoid Y y₀)).quotient_lift _

private lemma coneToSusp_relCoh_bijective {Y : Type} [TopologicalSpace Y] {y₀ : Y}
    (c : PointedCollar Y y₀) (m : ℕ) :
    Function.Bijective (topRelCohomologyMap (A := Set.range (coneIncl y₀)) (B := {suspBasepoint y₀})
      (coneToSusp y₀) (by rintro _ ⟨y, rfl⟩; exact suspMk_eq_basepoint (x₀ := y₀) (Or.inr (Or.inl rfl))) m) := by
  let cS := suspPointedCollar c; let VC := coneToSusp y₀ ⁻¹' cS.U; let ZC := coneToSusp y₀ ⁻¹' cS.Z
  have hZC_closed : IsClosed ZC := cS.isClosed_Z.preimage (coneToSusp y₀).continuous
  have hVC_open : IsOpen VC := cS.isOpen_U.preimage (coneToSusp y₀).continuous
  let hRawC : (Y × I) × I → ReducedCone Y y₀ := fun q => coneMk y₀ (c.H (q.2, q.1.1)) (collarDeform q.2 q.1.2)
  have hRawC_cont : Continuous hRawC := (continuous_quotient_mk' (s := coneSetoid Y y₀)).comp <|
    (c.H.continuous.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))).prodMk
      (collarDeform_cont.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
  let hSwapC : ReducedCone Y y₀ × I → ReducedCone Y y₀ := fun xu =>
    Quotient.liftOn xu.1 (fun p => hRawC (p, xu.2)) fun p q h => h.elim (congrArg (fun r => hRawC (r, xu.2))) fun ⟨hp, hq⟩ => by
      have hbd : ∀ r : Y × I, coneBoundary y₀ r → hRawC (r, xu.2) = coneBasepoint y₀ := fun r hr =>
        coneMk_eq_basepoint (hr.imp (fun h1 => by rw [h1, c.H_base]) (fun h2 => by rw [h2, collarDeform_at1]))
      rw [hbd p hp, hbd q hq]
  have hSwapC_cont : Continuous hSwapC := (isQuotientMap_quotient_mk' (s := coneSetoid Y y₀)).continuous_lift_prod_left hRawC_cont
  let HC : C(I × ReducedCone Y y₀, ReducedCone Y y₀) := ⟨fun ux => hSwapC (ux.2, ux.1), hSwapC_cont.comp continuous_swap⟩
  have hRange_sub : Set.range (coneIncl y₀) ⊆ VC := by
    rintro _ ⟨y, rfl⟩; change suspMk y₀ y 0 ∈ cS.U; rw [suspMk_eq_basepoint (x₀ := y₀) (Or.inr (Or.inl rfl))]; exact cS.Z_sub_U cS.base_mem_Z
  have hBase_sub : ({suspBasepoint y₀} : Set (ReducedSuspension Y y₀)) ⊆ cS.U := by rintro _ rfl; exact cS.Z_sub_U cS.base_mem_Z
  let qExc : ↥(ZCᶜ : Set (ReducedCone Y y₀)) → ↥(cS.Zᶜ : Set (ReducedSuspension Y y₀)) := fun p => ⟨coneToSusp y₀ p.1, p.2⟩
  have hbd_not : ∀ {y : Y} {s : I}, isSuspBoundary y₀ (y, s) → suspMk y₀ y s ∈ cS.Z := fun h => by
    rw [suspMk_eq_basepoint (x₀ := y₀) h]; exact cS.base_mem_Z
  have hqExc_bij : Function.Bijective qExc :=
    ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ hab => Subtype.ext (Quotient.inductionOn₂ a b (fun ⟨_, _⟩ ⟨_, _⟩ ha _ hab =>
      (Quotient.exact (congrArg Subtype.val hab)).elim (congrArg _) fun ⟨h1, _⟩ => False.elim (ha (hbd_not h1))) ha hb hab),
     fun ⟨x, hx⟩ => by obtain ⟨⟨y, s⟩, rfl⟩ := Quotient.mk_surjective x; exact ⟨⟨coneMk y₀ y s, hx⟩, rfl⟩⟩
  have hqExc_open : IsOpenMap qExc := fun V hV => by
    obtain ⟨W, hW_open, hWV⟩ := isOpen_induced_iff.mp hV
    let W0 : Set (Y × I) := Quotient.mk (coneSetoid Y y₀) ⁻¹' (W ∩ ZCᶜ)
    have hS_open : IsOpen (Quotient.mk (suspSetoid Y y₀) '' W0) := by
      change IsOpen (Quotient.mk (suspSetoid Y y₀) ⁻¹' _)
      rw [show Quotient.mk (suspSetoid Y y₀) ⁻¹' (Quotient.mk (suspSetoid Y y₀) '' W0) = W0 from Set.ext fun ⟨y, s⟩ =>
        ⟨fun ⟨⟨_, _⟩, hp, hpeq⟩ => (Quotient.exact hpeq).elim (fun heq => heq ▸ hp) fun ⟨h1, _⟩ => False.elim (hp.2 (hbd_not h1)),
         fun hp => ⟨(y, s), hp, rfl⟩⟩]
      exact (hW_open.inter hZC_closed.isOpen_compl).preimage continuous_quotient_mk'
    refine isOpen_induced_iff.mpr ⟨Quotient.mk (suspSetoid Y y₀) '' W0, hS_open, Set.ext fun ⟨x, _⟩ =>
      ⟨fun ⟨⟨y, s⟩, ⟨hW, hZ⟩, h'⟩ => ⟨⟨coneMk y₀ y s, hZ⟩, by rw [← hWV]; exact hW, Subtype.ext h'⟩,
       fun ⟨⟨a, haZ⟩, haV, hax⟩ => by obtain ⟨⟨y, s⟩, rfl⟩ := Quotient.mk_surjective a; exact ⟨(y, s), ⟨by rw [← hWV] at haV; exact haV, haZ⟩, congrArg Subtype.val hax⟩⟩⟩
  let eExc := (Equiv.ofBijective qExc hqExc_bij).toHomeomorphOfContinuousOpen ((coneToSusp y₀).continuous.comp continuous_subtype_val |>.subtype_mk _) hqExc_open
  exact relCoh_bijective_of_excision_collar (coneToSusp y₀)
    (by rintro _ ⟨y, rfl⟩; exact suspMk_eq_basepoint (x₀ := y₀) (Or.inr (Or.inl rfl))) (fun _ h => h) hRange_sub hBase_sub
    (by change closure ZC ⊆ interior VC; rw [hZC_closed.closure_eq, hVC_open.interior_eq]; exact fun _ hx => cS.Z_sub_U hx)
    (by change closure cS.Z ⊆ interior cS.U; rw [cS.isClosed_Z.closure_eq, cS.isOpen_U.interior_eq]; exact cS.Z_sub_U)
    (pairDeform_relCoh_bijective hRange_sub HC
      (fun x => Quotient.inductionOn x fun ⟨y, s⟩ => by change coneMk y₀ (c.H (0, y)) (collarDeform 0 s) = coneMk y₀ y s; rw [c.H_zero, collarDeform_zero])
      (fun u x => Quotient.inductionOn x fun p ha => by obtain ⟨y, s⟩ := p; exact cS.H_maps_U u (suspMk y₀ y s) ha)
      (fun u x ⟨y, hy⟩ => ⟨c.H (u, y), by rw [← hy]; change coneMk y₀ (c.H (u, y)) 0 = coneMk y₀ (c.H (u, y)) (collarDeform u 0); rw [collarDeform_at0]⟩)
      (fun x => Quotient.inductionOn x fun p ha => by
        obtain ⟨y, s⟩ := p; change coneMk y₀ (c.H (1, y)) (collarDeform 1 s) ∈ Set.range (coneIncl y₀)
        rcases ha y s rfl with hU | hlt | hgt
        · exact ⟨y₀, (coneMk_eq_basepoint (Or.inl (c.H_one_U y hU))).symm⟩
        · exact ⟨c.H (1, y), by change coneMk y₀ _ 0 = _; rw [collarDeform_one_lt_half s hlt]⟩
        · exact ⟨y₀, (coneMk_eq_basepoint (Or.inr (collarDeform_one_gt_34 s hgt))).symm⟩) m)
    (pairDeform_relCoh_bijective hBase_sub cS.H cS.H_zero cS.H_maps_U
      (fun u _ hx => by rw [Set.mem_singleton_iff.mp hx, cS.H_base]; rfl) (fun x hx => cS.H_one_U x hx) m)
    eExc (fun _ => rfl) (fun _ => Iff.rfl)

private def coneContractHomotopy {Y : Type} [TopologicalSpace Y] (y₀ : Y) :
    C(ReducedCone Y y₀ × I, ReducedCone Y y₀) := by
  let fRaw : (Y × I) × I → ReducedCone Y y₀ := fun q =>
    coneMk y₀ q.1.1 ⟨1 - (1 - q.1.2.1) * (1 - q.2.1),
      by nlinarith [q.1.2.2.1, q.1.2.2.2, q.2.2.1, q.2.2.2], by nlinarith [q.1.2.2.1, q.1.2.2.2, q.2.2.1, q.2.2.2]⟩
  have hCont : Continuous fRaw := (continuous_quotient_mk' (s := coneSetoid Y y₀)).comp <|
    (continuous_fst.comp continuous_fst).prodMk (Continuous.subtype_mk
      (continuous_const.sub ((continuous_const.sub (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).mul
        (continuous_const.sub (continuous_subtype_val.comp continuous_snd)))) _)
  refine ⟨fun xu => Quotient.liftOn xu.1 (fun p => fRaw (p, xu.2)) fun p q h =>
      h.elim (congrArg (fun r => fRaw (r, xu.2))) fun ⟨hp, hq⟩ => by
        have hbd : ∀ r : Y × I, coneBoundary y₀ r → fRaw (r, xu.2) = coneBasepoint y₀ := fun r hr =>
          coneMk_eq_basepoint (hr.imp id fun h1 => Subtype.ext (by change 1 - (1 - r.2.1) * (1 - xu.2.1) = 1; rw [h1]; simp))
        rw [hbd p hp, hbd q hq],
    (isQuotientMap_quotient_mk' (s := coneSetoid Y y₀)).continuous_lift_prod_left hCont⟩

private def cTail {q : ℕ} (t : stdSimplex ℝ (Fin (q + 2))) (ht : t.1 0 < 1) : stdSimplex ℝ (Fin (q + 1)) :=
  ⟨fun a => t.1 a.succ / (1 - t.1 0), fun a => div_nonneg (t.2.1 a.succ) (sub_pos.mpr ht).le, by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]; have hsum := t.2.2; rw [Fin.sum_univ_succ] at hsum
    rw [show (∑ a : Fin (q + 1), t.1 a.succ) = 1 - t.1 0 by linarith, mul_inv_cancel₀ (sub_ne_zero.mpr (ne_of_gt ht))]⟩

private lemma stdSimplex_map_succAbove_succ_zero {q : ℕ} (j : Fin (q + 1))
    (t : stdSimplex ℝ (Fin (q + 1))) : (stdSimplex.map j.succ.succAbove t).1 0 = t.1 0 := by
  change FunOnFinite.linearMap ℝ ℝ j.succ.succAbove t.1 0 = t.1 0; rw [FunOnFinite.linearMap_apply_apply]
  have hfilt : Finset.univ.filter (fun x : Fin (q + 1) => j.succ.succAbove x = 0) = {0} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine Fin.cases (by simp) (fun a => ?_) x; rw [Fin.succ_succAbove_succ]; simp [Fin.succ_ne_zero]
  rw [hfilt, Finset.sum_singleton]

private def coneContractSimp {Y : Type} [TopologicalSpace Y] (y₀ : Y) {q : ℕ}
    (h : C(stdSimplex ℝ (Fin (q + 1)), ReducedCone Y y₀)) : C(stdSimplex ℝ (Fin (q + 2)), ReducedCone Y y₀) := by
  let f : stdSimplex ℝ (Fin (q + 2)) → ReducedCone Y y₀ := fun t =>
    if ht : t.1 0 < 1 then
      coneContractHomotopy y₀ (h (cTail t ht), ⟨t.1 0, t.2.1 0, le_trans (Finset.single_le_sum (fun r _ => t.2.1 r) (Finset.mem_univ 0)) t.2.2.le⟩)
    else coneBasepoint y₀
  refine ⟨f, continuous_iff_continuousAt.mpr fun t => ?_⟩
  rw [ContinuousAt]; intro U hU; show f ⁻¹' U ∈ 𝓝 t
  by_cases ht : t.1 0 < 1
  · let tailOpen : { t' : stdSimplex ℝ (Fin (q + 2)) // t'.1 0 < 1 } → stdSimplex ℝ (Fin (q + 1)) := fun t' => cTail t'.1 t'.2
    have htail_cont : Continuous tailOpen := Continuous.subtype_mk (continuous_pi fun (a : Fin (q + 1)) =>
      Continuous.div
        (f := fun t' : { t' : stdSimplex ℝ (Fin (q + 2)) // t'.1 0 < 1 } => t'.1.1 a.succ)
        (g := fun t' : { t' : stdSimplex ℝ (Fin (q + 2)) // t'.1 0 < 1 } => 1 - t'.1.1 0)
        ((continuous_apply a.succ).comp (continuous_subtype_val.comp continuous_subtype_val))
        (continuous_const.sub ((continuous_apply (0 : Fin (q + 2))).comp (continuous_subtype_val.comp continuous_subtype_val)))
        fun t' => sub_ne_zero.mpr (ne_of_gt t'.2)) _
    let gOpen : C({ t' : stdSimplex ℝ (Fin (q + 2)) // t'.1 0 < 1 }, ReducedCone Y y₀) :=
      ⟨fun t' => f t'.1, ((coneContractHomotopy y₀).continuous.comp <|
        (h.continuous.comp htail_cont).prodMk (Continuous.subtype_mk ((continuous_apply (0 : Fin (q + 2))).comp (continuous_subtype_val.comp continuous_subtype_val)) _)).congr
        fun t' => by dsimp only [f, tailOpen, Function.comp_apply]; rw [dif_pos t'.2]; rfl⟩
    have hgU : gOpen ⁻¹' U ∈ 𝓝 (⟨t, ht⟩ : { t' : stdSimplex ℝ (Fin (q + 2)) // t'.1 0 < 1 }) :=
      gOpen.continuous.continuousAt (x := ⟨t, ht⟩) hU
    rw [nhds_induced] at hgU; rcases hgU with ⟨A, hA, hAsub⟩
    exact Filter.mem_of_superset (Filter.inter_mem hA ((isOpen_lt ((continuous_apply 0).comp continuous_subtype_val) continuous_const).mem_nhds ht))
      fun t' ⟨ht'A, ht'lt⟩ => hAsub (a := ⟨t', ht'lt⟩) ht'A
  · obtain ⟨U₀, hU₀sub, hU₀open, hx0U₀⟩ := mem_nhds_iff.mp hU
    have hx0U₀' : coneBasepoint y₀ ∈ U₀ := by simpa [f, dif_neg ht] using hx0U₀
    let p : C(stdSimplex ℝ (Fin (q + 1)) × I, ReducedCone Y y₀) :=
      ⟨fun r => coneContractHomotopy y₀ (h r.1, r.2), (coneContractHomotopy y₀).continuous.comp ((h.continuous.comp continuous_fst).prodMk continuous_snd)⟩
    obtain ⟨U₁, V, _, hVopen, hsubU₁, h1V, hUV⟩ := generalized_tube_lemma isCompact_univ (isCompact_singleton (x := (1 : I))) (hU₀open.preimage p.continuous) (by
      rintro ⟨s, u⟩ ⟨_, hu⟩; obtain rfl : u = 1 := hu
      have h1 : p (s, 1) = coneBasepoint y₀ := by
        change coneContractHomotopy y₀ (h s, 1) = _; induction h s using Quotient.inductionOn with | h r =>
          exact coneMk_eq_basepoint (Or.inr (Subtype.ext (by change 1 - (1 - r.2.1) * (1 - 1) = 1; ring)))
      rwa [Set.mem_preimage, h1])
    let coord0 : C(stdSimplex ℝ (Fin (q + 2)), I) :=
      ⟨fun t' => ⟨t'.1 0, t'.2.1 0, le_trans (Finset.single_le_sum (fun r _ => t'.2.1 r) (Finset.mem_univ 0)) t'.2.2.le⟩,
        Continuous.subtype_mk ((continuous_apply (0 : Fin (q + 2))).comp continuous_subtype_val) _⟩
    have ht1 : coord0 t = 1 := Subtype.ext (le_antisymm (coord0 t).2.2 (not_lt.mp ht))
    refine Filter.mem_of_superset ((hVopen.preimage coord0.continuous).mem_nhds (by show coord0 t ∈ V; rw [ht1]; exact h1V rfl)) fun t' ht' => hU₀sub ?_
    by_cases ht'lt : t'.1 0 < 1
    · dsimp only [f]; rw [dif_pos ht'lt]; exact hUV (Set.mk_mem_prod (hsubU₁ (Set.mem_univ _)) ht')
    · dsimp only [f]; rw [dif_neg ht'lt]; exact hx0U₀'

private def coneContractSimpS {Y : Type} [TopologicalSpace Y] (y₀ : Y) {q : ℕ}
    (sim : (topSSet (ReducedCone Y y₀)) _⦋q⦌) : (topSSet (ReducedCone Y y₀)) _⦋q + 1⦌ :=
  ((TopCat.of (ReducedCone Y y₀)).toSSetObjEquiv (op ⦋q + 1⦌)).symm
    (coneContractSimp y₀ ((TopCat.of (ReducedCone Y y₀)).toSSetObjEquiv (op ⦋q⦌) sim))

private lemma coneContractSimpS_δ0 {Y : Type} [TopologicalSpace Y] (y₀ : Y) {q : ℕ}
    (sim : (topSSet (ReducedCone Y y₀)) _⦋q⦌) :
    (topSSet (ReducedCone Y y₀)).δ (0 : Fin (q + 2)) (coneContractSimpS y₀ sim) = sim := by
  apply ((TopCat.of (ReducedCone Y y₀)).toSSetObjEquiv (op ⦋q⦌)).injective; ext t
  rw [TopCat.toSSetObjEquiv_δ_apply, coneContractSimpS, Equiv.apply_symm_apply]
  dsimp only [coneContractSimp, ContinuousMap.coe_mk]
  have h0 : (stdSimplex.map (0 : Fin (q + 2)).succAbove t).1 0 = 0 := by
    change FunOnFinite.linearMap ℝ ℝ (0 : Fin (q + 2)).succAbove t.1 0 = 0; rw [FunOnFinite.linearMap_apply_apply]
    exact Finset.sum_eq_zero fun a ha => False.elim (Fin.succ_ne_zero a (Finset.mem_filter.mp ha).2)
  have hlt0 : (stdSimplex.map (0 : Fin (q + 2)).succAbove t).1 0 < 1 := by rw [h0]; norm_num
  rw [dif_pos hlt0]
  have htail : cTail (stdSimplex.map (0 : Fin (q + 2)).succAbove t) hlt0 = t := by
    apply Subtype.ext; funext a; dsimp only [cTail]; rw [h0, sub_zero, div_one]
    change FunOnFinite.linearMap ℝ ℝ (0 : Fin (q + 2)).succAbove t.1 a.succ = t.1 a; rw [FunOnFinite.linearMap_apply_apply]
    have hf : Finset.univ.filter (fun x : Fin (q + 1) => (0 : Fin (q + 2)).succAbove x = a.succ) = {a} := by
      ext x; simp [Fin.succ_inj]
    rw [hf, Finset.sum_singleton]
  have hzero : ∀ x : ReducedCone Y y₀, coneContractHomotopy y₀ (x, 0) = x := fun x =>
    Quotient.inductionOn x fun ⟨y, s⟩ => congrArg (coneMk y₀ y) (Subtype.ext (by change 1 - (1 - s.1) * (1 - 0) = s.1; ring))
  have h0I : (⟨(stdSimplex.map (0 : Fin (q + 2)).succAbove t).1 0,
      (stdSimplex.map (0 : Fin (q + 2)).succAbove t).2.1 0,
      le_trans (Finset.single_le_sum (fun r _ => (stdSimplex.map (0 : Fin (q + 2)).succAbove t).2.1 r) (Finset.mem_univ 0))
        (stdSimplex.map (0 : Fin (q + 2)).succAbove t).2.2.le⟩ : I) = 0 := Subtype.ext h0
  rw [htail, h0I, hzero]

private lemma coneContractSimpS_δ_succ {Y : Type} [TopologicalSpace Y] (y₀ : Y) {q : ℕ}
    (j : Fin (q + 2)) (sim : (topSSet (ReducedCone Y y₀)) _⦋q + 1⦌) :
    (topSSet (ReducedCone Y y₀)).δ j.succ (coneContractSimpS y₀ sim) =
      coneContractSimpS y₀ ((topSSet (ReducedCone Y y₀)).δ j sim) := by
  apply ((TopCat.of (ReducedCone Y y₀)).toSSetObjEquiv (op ⦋q + 1⦌)).injective; ext t
  rw [TopCat.toSSetObjEquiv_δ_apply, coneContractSimpS, coneContractSimpS, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have h0 := stdSimplex_map_succAbove_succ_zero j t
  dsimp only [coneContractSimp, ContinuousMap.coe_mk]
  by_cases ht : t.1 0 < 1
  · have ht' : (stdSimplex.map j.succ.succAbove t).1 0 < 1 := by rwa [h0]
    rw [dif_pos ht', dif_pos ht]
    have htail : cTail (stdSimplex.map j.succ.succAbove t) ht' = stdSimplex.map j.succAbove (cTail t ht) := by
      apply Subtype.ext; funext b; dsimp only [cTail]; rw [h0]
      change FunOnFinite.linearMap ℝ ℝ j.succ.succAbove t.1 b.succ / (1 - t.1 0) =
        FunOnFinite.linearMap ℝ ℝ j.succAbove (fun a => t.1 a.succ / (1 - t.1 0)) b
      rw [FunOnFinite.linearMap_apply_apply, FunOnFinite.linearMap_apply_apply, Finset.sum_div]
      have hne : ∀ x ∈ Finset.univ.filter (fun x : Fin (q + 2) => j.succ.succAbove x = b.succ), x ≠ 0 :=
        fun x hx h0x => by
          have h2 := (Finset.mem_filter.mp hx).2; rw [h0x, Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos j)] at h2
          exact Fin.succ_ne_zero b h2.symm
      refine Finset.sum_bij (fun x hx => x.pred (hne x hx)) (fun x hx => ?_) (fun x₁ hx₁ x₂ hx₂ h => ?_)
        (fun a ha => ⟨a.succ, ?_, Fin.pred_succ a⟩) (fun x hx => by rw [Fin.succ_pred x (hne x hx)])
      · obtain ⟨a, rfl⟩ := Fin.exists_succ_eq.mpr (hne x hx)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.pred_succ] at hx ⊢
        exact Fin.succ_injective _ (by simpa [Fin.succ_succAbove_succ] using hx)
      · rw [← Fin.succ_pred x₁ (hne x₁ hx₁), ← Fin.succ_pred x₂ (hne x₂ hx₂), h]
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢; rw [Fin.succ_succAbove_succ, ha]
    refine congrArg (coneContractHomotopy y₀) (Prod.ext ?_ (Subtype.ext h0))
    rw [htail]; exact (TopCat.toSSetObjEquiv_δ_apply (X := TopCat.of (ReducedCone Y y₀)) sim j (cTail t ht)).symm
  · rw [dif_neg (by rwa [h0]), dif_neg ht]

/-- **Conical Suspension Isomorphism:** for every `T1Space` `(Y, y₀)` with a `PointedCollar`,
`coneSuspCohMap Y y₀ m : H̃^{m+1}(Σ Y, *; 𝔽₂) →ₗ H̃^m(Y, y₀; 𝔽₂)` is bijective for all `m : ℕ`. -/
theorem coneSuspCohMap_bijective {Y : Type} [TopologicalSpace Y] [T1Space Y] {y₀ : Y}
    (c : PointedCollar Y y₀) (m : ℕ) : Function.Bijective (coneSuspCohMap Y y₀ m) := by
  let ιY := topSSetMap (coneIncl y₀)
  have hι_inj : ∀ {q : ℕ} {s₁ s₂ : (topSSet Y) _⦋q⦌}, ιY.app (op ⦋q⦌) s₁ = ιY.app (op ⦋q⦌) s₂ → s₁ = s₂ :=
    fun {q _ _} h => ((TopCat.of Y).toSSetObjEquiv (op ⦋q⦌)).injective <| ContinuousMap.ext fun t =>
      coneIncl_injective y₀ (congrArg (fun x => ((TopCat.of (ReducedCone Y y₀)).toSSetObjEquiv (op ⦋q⦌) x) t) h)
  have hι_mem : ∀ {q : ℕ} (s : (topSSet Y) _⦋q⦌),
      ιY.app (op ⦋q⦌) s ∈ (subspaceSubcomplex (ReducedCone Y y₀) (Set.range (coneIncl y₀))).obj (op ⦋q⦌) :=
    fun {q} s _ ⟨t, ht⟩ => ⟨((TopCat.of Y).toSSetObjEquiv (op ⦋q⦌) s) t, ht⟩
  have hι_surj : ∀ {q : ℕ} (h : (topSSet (ReducedCone Y y₀)) _⦋q⦌),
      h ∈ (subspaceSubcomplex (ReducedCone Y y₀) (Set.range (coneIncl y₀))).obj (op ⦋q⦌) →
        ∃ s : (topSSet Y) _⦋q⦌, ιY.app (op ⦋q⦌) s = h := fun {q} h hh => by
    let gTop : stdSimplex ℝ (Fin (q + 1)) → Y := fun t => (hh ⟨t, rfl⟩).choose
    have hg_eq : ∀ t, coneIncl y₀ (gTop t) = ((TopCat.of (ReducedCone Y y₀)).toSSetObjEquiv (op ⦋q⦌) h) t := fun t => (hh ⟨t, rfl⟩).choose_spec
    refine ⟨((TopCat.of Y).toSSetObjEquiv (op ⦋q⦌)).symm ⟨gTop, (coneIncl_isInducing y₀).continuous_iff.mpr <|
      (((TopCat.of (ReducedCone Y y₀)).toSSetObjEquiv (op ⦋q⦌) h).continuous).congr fun t => (hg_eq t).symm⟩, ?_⟩
    apply ((TopCat.of (ReducedCone Y y₀)).toSSetObjEquiv (op ⦋q⦌)).injective; ext t; exact hg_eq t
  have hconst_mem : ∀ (q : ℕ), coneContractSimpS y₀ (ιY.app (op ⦋q⦌) (constSimplex (topSSet Y) (topPt y₀) ⦋q⦌)) ∈
      (subspaceSubcomplex (ReducedCone Y y₀) (Set.range (coneIncl y₀))).obj (op ⦋q + 1⦌) := by
    rintro q _ ⟨t, rfl⟩; refine ⟨y₀, ?_⟩
    rw [coneContractSimpS, Equiv.apply_symm_apply]; dsimp only [coneContractSimp, ContinuousMap.coe_mk]
    split_ifs with ht
    · exact (coneMk_eq_basepoint (Or.inl (topSSetObjEquiv_constSimplex y₀ q (cTail t ht)))).symm
    · rfl
  have hcob_cone : ∀ {q : ℕ} (γ : (topSSet (ReducedCone Y y₀)) _⦋q + 1⦌ → ZMod 2)
      (_hγ : γ ∈ relCochains (topSSet (ReducedCone Y y₀)) (subspaceSubcomplex (ReducedCone Y y₀) (Set.range (coneIncl y₀))) (q + 1))
      (τ : (topSSet Y) _⦋q + 1⦌),
      Mod2CapProduct.coboundary (topSSet (ReducedCone Y y₀)) (q + 1) γ (coneContractSimpS y₀ (ιY.app (op ⦋q + 1⦌) τ)) =
        ∑ j : Fin (q + 2), γ (coneContractSimpS y₀ (ιY.app (op ⦋q⦌) ((topSSet Y).δ j τ))) := fun {q} γ hγ τ => by
    change ∑ r : Fin (q + 3), γ ((topSSet (ReducedCone Y y₀)).δ r (coneContractSimpS y₀ (ιY.app (op ⦋q + 1⦌) τ))) = _
    rw [Fin.sum_univ_succ, coneContractSimpS_δ0, (relCochains_mem_iff _ _ γ).mp hγ _ (hι_mem τ), zero_add]
    exact Finset.sum_congr rfl fun j _ => by
      rw [coneContractSimpS_δ_succ]
      exact congrArg (fun x => γ (coneContractSimpS y₀ x)) (ConcreteCategory.congr_hom (ιY.naturality (SimplexCategory.δ j).op) τ).symm
  let pullCocycle : relCocycles (topSSet (ReducedCone Y y₀)) (subspaceSubcomplex (ReducedCone Y y₀) (Set.range (coneIncl y₀))) (m + 1) →ₗ[ZMod 2]
      ReducedCocycle (topSSet Y) (topPt y₀) m :=
    ⟨⟨fun β => ⟨fun s => β.1 (coneContractSimpS y₀ (ιY.app (op ⦋m⦌) s)), (relCochains_mem_iff _ _ β.1).mp β.2.1 _ (hconst_mem m),
        funext fun τ => (hcob_cone β.1 β.2.1 τ).symm.trans (congrFun β.2.2 _)⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let coneContractCoh : topRelCohomology (ReducedCone Y y₀) (Set.range (coneIncl y₀)) (m + 1) →ₗ[ZMod 2]
      ReducedCohomology (topSSet Y) (topPt y₀) m :=
    Submodule.liftQ _ ((reducedCohomologyMk _ _ m).comp pullCocycle) fun β hβ => by
      rw [LinearMap.mem_ker]; rw [relCoboundaries, LinearMap.mem_range] at hβ; rcases hβ with ⟨γ, hγ⟩
      change reducedCohomologyMk _ _ m _ = 0; rw [reducedCohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      cases m with
      | zero =>
        rw [ReducedCoboundaryInCocycle, Submodule.mem_bot]; apply Subtype.ext; funext s
        change β.1 (coneContractSimpS y₀ (ιY.app (op ⦋0⦌) s)) = 0; rw [← congrFun (congrArg Subtype.val hγ) _]
        change ∑ r : Fin 2, γ.1 ((topSSet (ReducedCone Y y₀)).δ r (coneContractSimpS y₀ (ιY.app (op ⦋0⦌) s))) = 0
        rw [Fin.sum_univ_two, coneContractSimpS_δ0, (relCochains_mem_iff _ _ γ.1).mp γ.2 _ (hι_mem s), zero_add]
        exact (relCochains_mem_iff _ _ γ.1).mp γ.2 _ (by
          rintro _ ⟨t, rfl⟩; refine ⟨y₀, ?_⟩; rw [TopCat.toSSetObjEquiv_δ_apply, coneContractSimpS, Equiv.apply_symm_apply]
          dsimp only [coneContractSimp, ContinuousMap.coe_mk]
          have h1 : (stdSimplex.map (1 : Fin 2).succAbove t).1 0 = 1 := by
            rw [show (1 : Fin 2) = (0 : Fin 1).succ from rfl, stdSimplex_map_succAbove_succ_zero]
            have := t.2.2; simp at this; exact this
          rw [dif_neg (by linarith)]; rfl)
      | succ m' =>
        rw [ReducedCoboundaryInCocycle, LinearMap.mem_range]
        refine ⟨⟨fun s => γ.1 (coneContractSimpS y₀ (ιY.app (op ⦋m'⦌) s)), (relCochains_mem_iff _ _ γ.1).mp γ.2 _ (hconst_mem m')⟩,
          Subtype.ext <| funext fun τ => by
            rw [show (reducedCoboundaryMap _ _ m' _).1 τ = ∑ j : Fin (m' + 2), _ from rfl, ← hcob_cone γ.1 γ.2 τ]
            exact congrFun (congrArg Subtype.val hγ) _⟩
  have hfac : (coneSuspCohMap Y y₀ m : _ → _) =
      coneContractCoh ∘ topRelCohomologyMap (coneToSusp y₀)
        (by rintro _ ⟨y, rfl⟩; exact suspMk_eq_basepoint (x₀ := y₀) (Or.inr (Or.inl rfl))) (m + 1) ∘
        reducedCohomologyEquivTopRel (ReducedSuspension Y y₀) (suspBasepoint y₀) (m + 1) :=
    funext fun z => Submodule.Quotient.induction_on _ z fun α => by
      change reducedCohomologyMk _ _ m _ = reducedCohomologyMk _ _ m _
      refine congrArg (reducedCohomologyMk _ _ m) (Subtype.ext (funext fun s => congrArg α.1 ?_))
      apply ((TopCat.of (ReducedSuspension Y y₀)).toSSetObjEquiv (op ⦋m + 1⦌)).injective; ext t
      change ((TopCat.of (ReducedSuspension Y y₀)).toSSetObjEquiv (op ⦋m + 1⦌) (coneSuspApp Y y₀ (op ⦋m⦌) s).1) t =
        coneToSusp y₀ (((TopCat.of (ReducedCone Y y₀)).toSSetObjEquiv (op ⦋m + 1⦌) (coneContractSimpS y₀ (ιY.app (op ⦋m⦌) s))) t)
      rw [coneSuspApp_val, coneContractSimpS, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      dsimp only [coneSuspMap, coneContractSimp, ContinuousMap.coe_mk]
      by_cases ht : t.1 0 < 1
      · rw [dif_pos ht, dif_pos ht]; exact congrArg (suspMk y₀ _) (Subtype.ext (by change t.1 0 = 1 - (1 - 0) * (1 - t.1 0); ring))
      · rw [dif_neg ht, dif_neg ht]; rfl
  rw [hfac]
  refine Function.Bijective.comp ⟨?_, ?_⟩
    ((coneToSusp_relCoh_bijective c (m + 1)).comp (reducedCohomologyEquivTopRel _ _ (m + 1)).bijective)
  · rw [← LinearMap.ker_eq_bot]; ext z; refine Quotient.inductionOn' z fun β => ?_
    simp only [LinearMap.mem_ker, Submodule.mem_bot]
    refine ⟨fun h0 => ?_, fun h0 => by rw [h0, map_zero]⟩
    change reducedCohomologyMk _ _ m (pullCocycle β) = 0 at h0
    rw [reducedCohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    let γ₀ : (topSSet (ReducedCone Y y₀)) _⦋m⦌ → ZMod 2 := fun h => β.1 (coneContractSimpS y₀ h)
    have hdγ₀ : Mod2CapProduct.coboundary (topSSet (ReducedCone Y y₀)) m γ₀ = β.1 := funext fun τ => by
      have hβ0 : Mod2CapProduct.coboundary (topSSet (ReducedCone Y y₀)) (m + 1) β.1 (coneContractSimpS y₀ τ) = 0 := congrFun β.2.2 _
      change ∑ r : Fin (m + 3), β.1 ((topSSet (ReducedCone Y y₀)).δ r (coneContractSimpS y₀ τ)) = 0 at hβ0
      rw [Fin.sum_univ_succ, coneContractSimpS_δ0] at hβ0
      change (∑ j : Fin (m + 2), β.1 (coneContractSimpS y₀ ((topSSet (ReducedCone Y y₀)).δ j τ))) = β.1 τ
      simp_rw [← coneContractSimpS_δ_succ]
      have hadd := congrArg (β.1 τ + ·) hβ0
      rw [← add_assoc, CharTwo.add_self_eq_zero, zero_add, add_zero] at hadd; exact hadd
    change Mod2CapProduct.relCohomologyMk _ _ (m + 1) β = 0
    rw [Mod2CapProduct.relCohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, relCoboundaries, LinearMap.mem_range]
    cases m with
    | zero =>
      rw [ReducedCoboundaryInCocycle, Submodule.mem_bot] at h0
      refine ⟨⟨γ₀, (relCochains_mem_iff _ _ γ₀).mpr fun h hh => ?_⟩, Subtype.ext hdγ₀⟩
      obtain ⟨s, rfl⟩ := hι_surj h hh; exact congrFun (congrArg Subtype.val h0) s
    | succ m' =>
      rw [ReducedCoboundaryInCocycle, LinearMap.mem_range] at h0; rcases h0 with ⟨η, hη⟩
      let ηTilde : (topSSet (ReducedCone Y y₀)) _⦋m'⦌ → ZMod 2 := fun h =>
        if hex : ∃ s : (topSSet Y) _⦋m'⦌, ιY.app (op ⦋m'⦌) s = h then η.1 hex.choose else 0
      have hηTilde_ι : ∀ s : (topSSet Y) _⦋m'⦌, ηTilde (ιY.app (op ⦋m'⦌) s) = η.1 s := fun s => by
        have hex : ∃ s' : (topSSet Y) _⦋m'⦌, ιY.app (op ⦋m'⦌) s' = ιY.app (op ⦋m'⦌) s := ⟨s, rfl⟩
        dsimp only [ηTilde]; rw [dif_pos hex]; exact congrArg η.1 (hι_inj hex.choose_spec)
      refine ⟨(⟨γ₀ + Mod2CapProduct.coboundary (topSSet (ReducedCone Y y₀)) m' ηTilde,
        (relCochains_mem_iff _ _ _).mpr fun h hh => ?_⟩ :
        relCochains (topSSet (ReducedCone Y y₀)) (subspaceSubcomplex (ReducedCone Y y₀) (Set.range (coneIncl y₀))) (m' + 1)),
        Subtype.ext (by change Mod2CapProduct.coboundary _ (m' + 1) (γ₀ + Mod2CapProduct.coboundary _ m' ηTilde) = β.1
                        rw [map_add, Mod2CapProduct.coboundary_coboundary, add_zero, hdγ₀])⟩
      obtain ⟨s, rfl⟩ := hι_surj h hh
      have hηs : (∑ j : Fin (m' + 2), η.1 ((topSSet Y).δ j s)) = γ₀ (ιY.app (op ⦋m' + 1⦌) s) := congrFun (congrArg Subtype.val hη) s
      change γ₀ (ιY.app (op ⦋m' + 1⦌) s) + ∑ j : Fin (m' + 2), ηTilde ((topSSet (ReducedCone Y y₀)).δ j (ιY.app (op ⦋m' + 1⦌) s)) = 0
      rw [show (∑ j : Fin (m' + 2), ηTilde ((topSSet (ReducedCone Y y₀)).δ j (ιY.app (op ⦋m' + 1⦌) s))) =
          ∑ j : Fin (m' + 2), η.1 ((topSSet Y).δ j s) from Finset.sum_congr rfl fun j _ => by
            rw [show (topSSet (ReducedCone Y y₀)).δ j (ιY.app (op ⦋m' + 1⦌) s) = ιY.app (op ⦋m'⦌) ((topSSet Y).δ j s) from
              (ConcreteCategory.congr_hom (ιY.naturality (SimplexCategory.δ j).op) s).symm, hηTilde_ι],
        hηs, CharTwo.add_self_eq_zero]
  · intro y; refine Submodule.Quotient.induction_on _ y fun α => ?_
    let αTilde : (topSSet (ReducedCone Y y₀)) _⦋m⦌ → ZMod 2 := fun h =>
      if hex : ∃ s : (topSSet Y) _⦋m⦌, ιY.app (op ⦋m⦌) s = h then α.1 hex.choose else 0
    have hαTilde_ι : ∀ s : (topSSet Y) _⦋m⦌, αTilde (ιY.app (op ⦋m⦌) s) = α.1 s := fun s => by
      have hex : ∃ s' : (topSSet Y) _⦋m⦌, ιY.app (op ⦋m⦌) s' = ιY.app (op ⦋m⦌) s := ⟨s, rfl⟩
      dsimp only [αTilde]; rw [dif_pos hex]; exact congrArg α.1 (hι_inj hex.choose_spec)
    let β : relCocycles (topSSet (ReducedCone Y y₀)) (subspaceSubcomplex (ReducedCone Y y₀) (Set.range (coneIncl y₀))) (m + 1) :=
      ⟨Mod2CapProduct.coboundary _ m αTilde, (relCochains_mem_iff _ _ _).mpr fun h hh => by
        obtain ⟨τ, rfl⟩ := hι_surj h hh
        change ∑ j : Fin (m + 2), αTilde ((topSSet (ReducedCone Y y₀)).δ j (ιY.app (op ⦋m + 1⦌) τ)) = 0
        rw [show (∑ j : Fin (m + 2), αTilde ((topSSet (ReducedCone Y y₀)).δ j (ιY.app (op ⦋m + 1⦌) τ))) =
            ∑ j : Fin (m + 2), α.1 ((topSSet Y).δ j τ) from Finset.sum_congr rfl fun j _ => by
              rw [show (topSSet (ReducedCone Y y₀)).δ j (ιY.app (op ⦋m + 1⦌) τ) = ιY.app (op ⦋m⦌) ((topSSet Y).δ j τ) from
                (ConcreteCategory.congr_hom (ιY.naturality (SimplexCategory.δ j).op) τ).symm, hαTilde_ι]]
        exact congrFun α.2.2 τ, Mod2CapProduct.coboundary_coboundary _ m αTilde⟩
    refine ⟨Mod2CapProduct.relCohomologyMk _ _ (m + 1) β, congrArg (reducedCohomologyMk _ _ m) (Subtype.ext <| funext fun s => ?_)⟩
    change (∑ r : Fin (m + 2), αTilde ((topSSet (ReducedCone Y y₀)).δ r (coneContractSimpS y₀ (ιY.app (op ⦋m⦌) s)))) = α.1 s
    rw [Fin.sum_univ_succ, coneContractSimpS_δ0, hαTilde_ι]
    suffices hrest : ∀ j : Fin (m + 1), αTilde ((topSSet (ReducedCone Y y₀)).δ j.succ (coneContractSimpS y₀ (ιY.app (op ⦋m⦌) s))) = 0 by
      rw [Finset.sum_eq_zero fun j _ => hrest j, add_zero]
    intro j; dsimp only [αTilde]; split_ifs with hex
    · let τ := hex.choose; have hτ := hex.choose_spec
      have hrhs : ((TopCat.of (ReducedCone Y y₀)).toSSetObjEquiv (op ⦋m + 1⦌) (coneContractSimpS y₀ (ιY.app (op ⦋m⦌) s))) =
          coneContractSimp y₀ ((TopCat.of (ReducedCone Y y₀)).toSSetObjEquiv (op ⦋m⦌) (ιY.app (op ⦋m⦌) s)) :=
        Equiv.apply_symm_apply _ _
      have hval : ∀ u : stdSimplex ℝ (Fin (m + 1)), (0 : ℝ) < u.1 0 → ((TopCat.of Y).toSSetObjEquiv (op ⦋m⦌) τ) u = y₀ := fun u hu0 => by
        have he := congrArg (fun x => ((TopCat.of (ReducedCone Y y₀)).toSSetObjEquiv (op ⦋m⦌) x) u) hτ
        rw [TopCat.toSSetObjEquiv_δ_apply, hrhs] at he
        have hu0' := stdSimplex_map_succAbove_succ_zero j u
        change coneMk y₀ (((TopCat.of Y).toSSetObjEquiv (op ⦋m⦌) τ) u) 0 = coneContractSimp y₀ _ _ at he
        dsimp only [coneContractSimp, ContinuousMap.coe_mk] at he
        by_cases hu1 : (stdSimplex.map j.succ.succAbove u).1 0 < 1
        · rw [dif_pos hu1] at he
          rcases Quotient.exact he with hpair | ⟨h1, _⟩
          · exfalso; have h2 := congrArg (fun p : Y × I => p.2.1) hpair
            change (0 : ℝ) = 1 - (1 - 0) * (1 - (stdSimplex.map j.succ.succAbove u).1 0) at h2; linarith
          · exact h1.resolve_right (fun r => zero_ne_one (congrArg Subtype.val r))
        · rw [dif_neg hu1] at he; exact coneIncl_injective y₀ he
      have hconst : τ = constSimplex (topSSet Y) (topPt y₀) ⦋m⦌ := by
        apply ((TopCat.of Y).toSSetObjEquiv (op ⦋m⦌)).injective; ext t
        let fτ := (TopCat.of Y).toSSetObjEquiv (op ⦋m⦌) τ
        let sSeq : ℕ → stdSimplex ℝ (Fin (m + 1)) := fun k =>
          let ε : ℝ := 1 / ((k : ℝ) + 2)
          ⟨fun a => (1 - ε) * t.1 a + if a = 0 then ε else 0,
            fun a => by change 0 ≤ (1 - ε) * t.1 a + if a = 0 then ε else 0
                        have hε : (0 : ℝ) < ε := by positivity
                        have hε1 : ε ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
                        split_ifs <;> nlinarith [t.2.1 a],
            by rw [Finset.sum_add_distrib, ← Finset.mul_sum, t.2.2, mul_one, Finset.sum_ite_eq' Finset.univ (0 : Fin (m + 1))]; simp⟩
        have hs_tend : Tendsto sSeq atTop (𝓝 t) := by
          rw [tendsto_subtype_rng, tendsto_pi_nhds]; intro a
          have hε0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hε0).mul (tendsto_const_nhds (x := t.1 a))
          by_cases ha : a = 0; · simpa [sSeq, ha] using h1.add hε0
          · simpa [sSeq, ha] using h1.add (tendsto_const_nhds (x := (0 : ℝ)))
        exact (Set.mem_singleton_iff.mp <| isClosed_singleton.mem_of_tendsto (fτ.continuous.continuousAt.tendsto.comp hs_tend)
          (Eventually.of_forall fun k => hval (sSeq k) (by
            change 0 < (1 - 1 / ((k : ℝ) + 2)) * t.1 0 + 1 / ((k : ℝ) + 2)
            have hε : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
            have hε1 : 1 / ((k : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
            nlinarith [t.2.1 0]))).trans (topSSetObjEquiv_constSimplex y₀ m t).symm
      change α.1 τ = 0; rw [hconst]; exact α.2.1
    · rfl

end SymmetryPhysics.Topology.GeometricBordism.ConeSuspCohomology
