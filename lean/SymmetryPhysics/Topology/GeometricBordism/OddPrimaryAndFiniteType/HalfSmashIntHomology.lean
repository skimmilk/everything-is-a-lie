/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.MSpinAndWittenSU2.BSpinManifoldAndThom
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.SimplicialHomologySerreE2
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.HalfSmashKunneth

/-!
# Finite-Type Integral Homology of Products, Collared Half-Smashes, and `(ℍℙ^n)_+ ∧ MSpin_k`

Establishes finite generation of integral singular homology for:

1. **Topological products (`prod_intTopHomology_fg`):** via `topSSet (X × Y) ≅ topSSet X ⊗ topSSet Y`
   and the simplicial product theorem `prod_intHomology_fg`.
2. **Collared half-smash products (`halfSmash_intHomology_finite_of_collar`,
   `halfSmash_thomSpace_intHomology_finite`):** Mayer–Vietoris on the open cover
   `ch.Zᶜ ∪ ch.U = HalfSmash X Y y₀` induced by any `PointedCollar` on `(Y, y₀)`, specialized to
   radial collars on Thom spaces.
3. **`ℍℙ^n` and `(ℍℙ^n)_+ ∧ MSpin_k` (`quatProj_intHomology_finite`,
   `hpSmashMSpin_intHomology_finite`):** finite generation of `H_q((ℍℙ^n)_+ ∧ MSpin_k; ℤ)` for
   all `n : ℕ`, `k ≥ 1`, and `q : ℕ`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open FiberBundle Topology Metric Set Function
open scoped BigOperators unitInterval Classical
open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.Theta
open SymmetryPhysics.Topology.GeometricBordism.RationalTopology
open SymmetryPhysics.Topology.GeometricBordism.BSpinManifoldAndThom
open SymmetryPhysics.Topology.GeometricBordism.QuatProj
open SymmetryPhysics.Topology.GeometricBordism.MSpinSpec
open SymmetryPhysics.Topology.GeometricBordism.ConeSuspCohomology
open SymmetryPhysics.Topology.GeometricBordism.HalfSmashKunneth
open SymmetryPhysics.Topology.GeometricBordism.SimplicialHomologySerre

namespace SymmetryPhysics.Topology.GeometricBordism.HalfSmashIntHomology

private def isoIntHomologyEquiv' {X Y : SSet.{0}} (e : X ≅ Y) (n : ℕ) :
    IntHomology X n ≃ₗ[ℤ] IntHomology Y n :=
  LinearEquiv.ofLinearMap (intHomologyMap e.hom n) (intHomologyMap e.inv n)
    (LinearMap.ext fun x => Quotient.inductionOn' x fun _ => congrArg (intHomologyMk Y n)
      (Subtype.ext <| (intChainMap_comp e.inv e.hom n _).symm.trans (by rw [e.inv_hom_id]; exact intChainMap_id Y n _)))
    (LinearMap.ext fun x => Quotient.inductionOn' x fun _ => congrArg (intHomologyMk X n)
      (Subtype.ext <| (intChainMap_comp e.hom e.inv n _).symm.trans (by rw [e.hom_inv_id]; exact intChainMap_id X n _)))

private def topSSetProdIso (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] :
    topSSet (X × Y) ≅ topSSet X ⊗ topSSet Y where
  hom :=
    { app := fun k => TypeCat.ofHom fun s =>
        let f := (TopCat.of (X × Y)).toSSetObjEquiv k s
        (((TopCat.of X).toSSetObjEquiv k).symm (ContinuousMap.fst.comp f),
         ((TopCat.of Y).toSSetObjEquiv k).symm (ContinuousMap.snd.comp f))
      naturality := fun _ _ _ => by
        ext s
        exact Prod.ext
          (((TopCat.of X).toSSetObjEquiv _).injective (ContinuousMap.ext fun _ => rfl))
          (((TopCat.of Y).toSSetObjEquiv _).injective (ContinuousMap.ext fun _ => rfl)) }
  inv :=
    { app := fun k => TypeCat.ofHom fun p =>
        ((TopCat.of (X × Y)).toSSetObjEquiv k).symm
          (((TopCat.of X).toSSetObjEquiv k p.1).prodMk ((TopCat.of Y).toSSetObjEquiv k p.2))
      naturality := fun _ _ _ => by
        ext ⟨_, _⟩
        exact ((TopCat.of (X × Y)).toSSetObjEquiv _).injective
          (ContinuousMap.ext fun _ => Prod.ext rfl rfl) }
  hom_inv_id := by
    ext k s
    exact ((TopCat.of (X × Y)).toSSetObjEquiv k).injective
      (ContinuousMap.ext fun _ => Prod.ext rfl rfl)
  inv_hom_id := by
    apply NatTrans.ext; funext k; ext ⟨_, _⟩
    exact Prod.ext
      (((TopCat.of X).toSSetObjEquiv k).injective (ContinuousMap.ext fun _ => rfl))
      (((TopCat.of Y).toSSetObjEquiv k).injective (ContinuousMap.ext fun _ => rfl))

/-- If `H_q(X; ℤ)` and `H_q(Y; ℤ)` are finitely generated in all degrees, so is `H_q(X × Y; ℤ)`. -/
theorem prod_intTopHomology_fg {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : ∀ q, Module.Finite ℤ (IntTopHomology X q))
    (hY : ∀ q, Module.Finite ℤ (IntTopHomology Y q)) (n : ℕ) :
    Module.Finite ℤ (IntTopHomology (X × Y) n) := by
  have := prod_intHomology_fg (topSSet X) (topSSet Y) n (fun p _ => hX p) (fun q _ => hY q) n le_rfl
  exact Module.Finite.equiv (isoIntHomologyEquiv' (topSSetProdIso X Y) n).symm

private lemma intTopHomology_finite_of_retract' {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (g : C(Y, X)) (H : ContinuousMap.Homotopy (ContinuousMap.id X) (g.comp f))
    (n : ℕ) [Module.Finite ℤ (IntTopHomology Y n)] : Module.Finite ℤ (IntTopHomology X n) :=
  Module.Finite.of_surjective (intTopHomologyMap g n) fun z => ⟨intTopHomologyMap f n z, by
    have hcomp : intTopHomologyMap g n (intTopHomologyMap f n z) = intTopHomologyMap (g.comp f) n z :=
      Quotient.inductionOn' z fun c => congrArg (intHomologyMk _ n) (Subtype.ext (by
        change intChainMap (topSSetMap g) n (intChainMap (topSSetMap f) n c.1) = intChainMap (topSSetMap (g.comp f)) n c.1
        rw [← intChainMap_comp, show topSSetMap f ≫ topSSetMap g = topSSetMap (g.comp f) from by
          ext _ _; exact ((TopCat.of X).toSSetObjEquiv _).injective (ContinuousMap.ext fun _ => rfl)]))
    rw [hcomp, ← LinearMap.congr_fun (intTopHomologyMap_eq_of_homotopy H n) z]
    exact Quotient.inductionOn' z fun c => congrArg (intHomologyMk _ n) (Subtype.ext (by
      change intChainMap (topSSetMap (ContinuousMap.id X)) n c.1 = c.1
      rw [show topSSetMap (ContinuousMap.id X) = 𝟙 _ from by
        ext _ _; exact ((TopCat.of X).toSSetObjEquiv _).injective (ContinuousMap.ext fun _ => rfl), intChainMap_id]))⟩

private def halfSmashExcHomeo (X : Type) [TopologicalSpace X] {Y : Type} [TopologicalSpace Y]
    {y₀ : Y} (c : PointedCollar Y y₀) :
    X × ↥(c.Zᶜ) ≃ₜ ↥(((halfSmashPointedCollar X c).Z)ᶜ) := by
  let ch := halfSmashPointedCollar X c
  have hmem : ∀ p : X × ↥(c.Zᶜ), halfSmashMk (y₀ := y₀) p.1 p.2.1 ∈ ch.Zᶜ :=
    fun p h => p.2.2 (h p.1 p.2.1 rfl)
  have hbij : Function.Bijective (fun p : X × ↥(c.Zᶜ) => (⟨halfSmashMk (y₀ := y₀) p.1 p.2.1, hmem p⟩ : ↥(ch.Zᶜ))) := by
    refine ⟨fun p₁ p₂ h => ?_, fun ⟨q, hq⟩ => ?_⟩
    · rcases Quotient.exact (congrArg Subtype.val h) with he | ⟨h1, _⟩
      · rcases Prod.mk.inj (Sum.inl.inj he) with ⟨hx, hy⟩; exact Prod.ext hx (Subtype.ext hy)
      · exact absurd (show p₁.2.1 ∈ c.Z by rw [show p₁.2.1 = y₀ from h1]; exact c.base_mem_Z) p₁.2.2
    · refine Quotient.inductionOn q (fun a ha => ?_) hq
      cases a with
      | inr _ => exact absurd ch.base_mem_Z ha
      | inl xy =>
        have hny : xy.2 ∉ c.Z := fun hy => ha fun x' y' h' => (Quotient.exact h').elim
          (fun he => by rcases Prod.mk.inj (Sum.inl.inj he) with ⟨_, hy'⟩; rw [hy']; exact hy)
          fun ⟨h1, _⟩ => by rw [show y' = y₀ from h1]; exact c.base_mem_Z
        exact ⟨(xy.1, ⟨xy.2, hny⟩), rfl⟩
  have hopen : IsOpenMap (fun p : X × ↥(c.Zᶜ) => (⟨halfSmashMk (y₀ := y₀) p.1 p.2.1, hmem p⟩ : ↥(ch.Zᶜ))) := by
    intro W hW
    let iZ : X × ↥(c.Zᶜ) → X × Y := Prod.map id Subtype.val
    let mkU : X × Y → HalfSmash X Y y₀ := fun xy => halfSmashMk (y₀ := y₀) xy.1 xy.2
    have hW0 : IsOpen (iZ '' W) := (IsOpenMap.id.prodMap c.isClosed_Z.isOpen_compl.isOpenMap_subtype_val) W hW
    have hT : IsOpen (mkU '' (iZ '' W)) := by
      change IsOpen (Quotient.mk (halfSmashSetoid X Y y₀) ⁻¹' _); rw [isOpen_sum_iff]; refine ⟨?_, ?_⟩
      · have hpre : Sum.inl ⁻¹' (Quotient.mk (halfSmashSetoid X Y y₀) ⁻¹' (mkU '' (iZ '' W))) = iZ '' W := by
          ext ⟨x, y⟩; refine ⟨?_, fun h => ⟨(x, y), h, rfl⟩⟩
          rintro ⟨⟨_, _⟩, ⟨⟨a, ⟨b, hb⟩⟩, habW, hEq⟩, hmk⟩; cases hEq
          rcases Quotient.exact hmk with he | ⟨h1, _⟩
          · rcases Prod.mk.inj (Sum.inl.inj he) with ⟨rfl, rfl⟩; exact ⟨(a, ⟨b, hb⟩), habW, rfl⟩
          · exact absurd (show b ∈ c.Z by rw [show b = y₀ from h1]; exact c.base_mem_Z) hb
        exact hpre.symm ▸ hW0
      · convert isOpen_empty; ext _; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        rintro ⟨⟨_, _⟩, ⟨⟨a, ⟨b, hb⟩⟩, _, hEq⟩, hmk⟩; cases hEq
        exact hb (show b ∈ c.Z by rw [(halfSmashMk_eq_basepoint_iff a b).mp hmk]; exact c.base_mem_Z)
    refine isOpen_induced_iff.mpr ⟨mkU '' (iZ '' W), hT, ?_⟩
    ext ⟨q, _⟩
    refine ⟨?_, fun ⟨⟨x, y⟩, hxyW, hEq⟩ => ⟨(x, y.1), ⟨(x, y), hxyW, rfl⟩, congrArg Subtype.val hEq⟩⟩
    rintro ⟨⟨_, _⟩, ⟨⟨a, ⟨b, hb⟩⟩, habW, hEq⟩, hmk⟩; cases hEq
    exact ⟨(a, ⟨b, hb⟩), habW, Subtype.ext hmk⟩
  exact (Equiv.ofBijective _ hbij).toHomeomorphOfContinuousOpen
    ((continuous_halfSmashMk.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _) hopen

private lemma halfSmashExcHomeo_val {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {y₀ : Y} (c : PointedCollar Y y₀) (p : X × ↥(c.Zᶜ)) :
    (halfSmashExcHomeo X c p).1 = halfSmashMk (y₀ := y₀) p.1 p.2.1 := rfl

/-- If `X`, `↥(c.Zᶜ)`, and `↥(c.Zᶜ ∩ c.U)` have finitely generated integral homology in all
degrees for a `PointedCollar` `c` on `(Y, y₀)`, then so does `HalfSmash X Y y₀`. -/
theorem halfSmash_intHomology_finite_of_collar {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {y₀ : Y} (c : PointedCollar Y y₀)
    (hX : ∀ n, Module.Finite ℤ (IntTopHomology X n))
    (hZc : ∀ n, Module.Finite ℤ (IntTopHomology ↥(c.Zᶜ) n))
    (hInter : ∀ n, Module.Finite ℤ (IntTopHomology ↥(c.Zᶜ ∩ c.U) n)) (m : ℕ) :
    Module.Finite ℤ (IntTopHomology (HalfSmash X Y y₀) m) := by
  let ch := halfSmashPointedCollar X c
  let U₁ : Set (HalfSmash X Y y₀) := ch.Zᶜ; let U₂ : Set (HalfSmash X Y y₀) := ch.U
  have hU₁ : IsOpen U₁ := ch.isClosed_Z.isOpen_compl; have hU₂ : IsOpen U₂ := ch.isOpen_U
  have hCov : U₁ ∪ U₂ = Set.univ := Set.eq_univ_of_forall fun q => by
    by_cases h : q ∈ U₁; · exact Or.inl h
    · exact Or.inr (ch.Z_sub_U (not_not.mp h))
  let e1 := halfSmashExcHomeo X c
  have hFinU₁ : ∀ n, Module.Finite ℤ (IntTopHomology ↥U₁ n) := fun n => by
    have := prod_intTopHomology_fg hX hZc n; exact Module.Finite.equiv (intTopHomologyEquivOfHomeomorph e1 n)
  have hFinU₂ : ∀ n, Module.Finite ℤ (IntTopHomology ↥U₂ n) := fun n => by
    have : Module.Finite ℤ (IntTopHomology PUnit.{1} n) := by
      cases n with
      | zero => exact Module.Finite.equiv intTopHomologyPUnitZeroEquiv.symm
      | succ k => have := intTopHomology_punit_pos_subsingleton (k + 1) (by omega); exact ⟨⟨∅, by ext z; simp [Subsingleton.elim z 0]⟩⟩
    let f2 : C(↥U₂, PUnit.{1}) := ⟨fun _ => PUnit.unit, continuous_const⟩
    let g2 : C(PUnit.{1}, ↥U₂) := ⟨fun _ => ⟨halfSmashBasepoint X Y y₀, ch.Z_sub_U ch.base_mem_Z⟩, continuous_const⟩
    let H2 : ContinuousMap.Homotopy (ContinuousMap.id ↥U₂) (g2.comp f2) :=
      { toFun := fun uq => ⟨ch.H (uq.1, uq.2.1), ch.H_maps_U uq.1 uq.2.1 uq.2.2⟩
        continuous_toFun := (ch.H.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
        map_zero_left := fun q => Subtype.ext (ch.H_zero q.1)
        map_one_left := fun q => Subtype.ext (ch.H_one_U q.1 q.2) }
    exact intTopHomology_finite_of_retract' f2 g2 H2 n
  have hFinInter : ∀ n, Module.Finite ℤ (IntTopHomology ↥(U₁ ∩ U₂) n) := fun n => by
    have he1_mem : ∀ p : X × ↥(c.Zᶜ), (e1 p).1 ∈ U₂ ↔ p.2.1 ∈ c.U := fun p => by
      rw [halfSmashExcHomeo_val c p]
      refine ⟨fun h => h p.1 p.2.1 rfl, fun hy x' y' h' => (Quotient.exact h').elim
        (fun he => by rcases Prod.mk.inj (Sum.inl.inj he) with ⟨_, hy'⟩; rw [hy']; exact hy)
        fun ⟨h1, _⟩ => by rw [show y' = y₀ from h1]; exact c.Z_sub_U c.base_mem_Z⟩
    let eI : X × ↥(c.Zᶜ ∩ c.U) ≃ₜ ↥(U₁ ∩ U₂) :=
      { toFun := fun p => ⟨(e1 (p.1, ⟨p.2.1, p.2.2.1⟩)).1, (e1 _).2, (he1_mem _).mpr p.2.2.2⟩
        invFun := fun q =>
          let p := e1.symm ⟨q.1, q.2.1⟩
          (p.1, ⟨p.2.1, p.2.2, (he1_mem p).mp (by
            have h := congrArg Subtype.val (e1.apply_symm_apply ⟨q.1, q.2.1⟩)
            dsimp only [p] at h ⊢; rw [h]; exact q.2.2)⟩)
        left_inv := fun ⟨x, ⟨y, hy1, _⟩⟩ => by
          dsimp only; simp only [Subtype.coe_eta, e1.symm_apply_apply]
        right_inv := fun ⟨q, hq1, _⟩ => by
          dsimp only; simp only [Subtype.coe_eta, Prod.mk.eta, e1.apply_symm_apply]
        continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp (e1.continuous.comp
          (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk fun p => p.2.2.1)))) _
        continuous_invFun :=
          let pFn : ↥(U₁ ∩ U₂) → X × ↥(c.Zᶜ) := fun q => e1.symm ⟨q.1, q.2.1⟩
          have hpC : Continuous pFn := e1.symm.continuous.comp (continuous_subtype_val.subtype_mk fun q => q.2.1)
          (continuous_fst.comp hpC).prodMk ((continuous_subtype_val.comp (continuous_snd.comp hpC)).subtype_mk _) }
    have := prod_intTopHomology_fg hX hInter n; exact Module.Finite.equiv (intTopHomologyEquivOfHomeomorph eI n)
  have hUnivFin : Module.Finite ℤ (IntTopHomology ↥(U₁ ∪ U₂) m) := by
    have := hFinU₁ m; have := hFinU₂ m
    cases m with
    | zero => exact Module.Finite.of_surjective (intAbsMVSum U₁ U₂ 0) (intAbsMVSum_zero_surjective hU₁ hU₂)
    | succ k =>
      have := hFinInter k
      have : Module.Finite ℤ (LinearMap.range (intAbsMVConnecting hU₁ hU₂ k)) :=
        Module.Finite.of_fg_top ((Submodule.fg_top _).mpr (IsNoetherian.noetherian _))
      have : Module.Finite ℤ (LinearMap.ker (intAbsMVConnecting hU₁ hU₂ k)) := by
        rw [intAbsMV_exact_at_union hU₁ hU₂ k]; exact Module.Finite.range (intAbsMVSum U₁ U₂ (k + 1))
      have : Module.Finite ℤ (IntTopHomology ↥(U₁ ∪ U₂) (k + 1) ⧸ LinearMap.ker (intAbsMVConnecting hU₁ hU₂ k)) :=
        Module.Finite.equiv (LinearMap.quotKerEquivRange (intAbsMVConnecting hU₁ hU₂ k)).symm
      exact Module.Finite.of_submodule_quotient (LinearMap.ker (intAbsMVConnecting hU₁ hU₂ k))
  let eU : ↥(U₁ ∪ U₂) ≃ₜ HalfSmash X Y y₀ :=
    { toFun := Subtype.val, invFun := fun q => ⟨q, hCov ▸ trivial⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      continuous_toFun := continuous_subtype_val, continuous_invFun := continuous_id.subtype_mk _ }
  exact Module.Finite.equiv (intTopHomologyEquivOfHomeomorph eU m)

private def thomCollarComplZHomeo {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (E : B → Type) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
    [TopologicalSpace (Bundle.TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    (hnorm : Continuous (fun p : Bundle.TotalSpace F E => ‖p.2‖)) :
    ↥(Set.ofPred fun p : DiskBundle F E => ‖p.1.2‖ < (3 / 4 : ℝ)) ≃ₜ ↥((thomPointedCollar E hnorm).Zᶜ) := by
  let D₀ : Set (DiskBundle F E) := Set.ofPred fun p : DiskBundle F E => ‖p.1.2‖ < (3 / 4 : ℝ)
  let ZT := (thomPointedCollar E hnorm).Z
  have hmem : ∀ p : ↥D₀, thomMk p.1 ∈ ZTᶜ := fun p h => not_le.mpr (show ‖p.1.1.2‖ < 3 / 4 from p.2) (h p.1 rfl)
  have hbij : Function.Bijective (fun p : ↥D₀ => (⟨thomMk p.1, hmem p⟩ : ↥(ZTᶜ))) := by
    refine ⟨fun p₁ p₂ h => ?_, fun ⟨x, hx⟩ => ?_⟩
    · rcases (thomMk_eq_thomMk_iff p₁.1 p₂.1).mp (congrArg Subtype.val h) with he | ⟨h1, _⟩
      · exact Subtype.ext he
      · linarith [show ‖p₁.1.1.2‖ < 3 / 4 from p₁.2]
    · refine Quotient.inductionOn x (fun a ha => ?_) hx
      cases a with
      | inr _ => exact absurd (thomPointedCollar E hnorm).base_mem_Z ha
      | inl p =>
        have hlt : ‖p.1.2‖ < 3 / 4 := not_le.mp fun hle => ha fun p' hp' =>
          ((thomMk_eq_thomMk_iff p' p).mp hp').elim (fun h => h ▸ hle) fun h => by linarith
        exact ⟨⟨p, hlt⟩, rfl⟩
  have hopen : IsOpenMap (fun p : ↥D₀ => (⟨thomMk p.1, hmem p⟩ : ↥(ZTᶜ))) := by
    intro W hW; rcases isOpen_induced_iff.mp hW with ⟨V, hV, rfl⟩
    let W0 := V ∩ D₀
    have hW0 : IsOpen W0 := hV.inter (isOpen_lt (hnorm.comp continuous_subtype_val) continuous_const)
    have hT : IsOpen (thomMk '' W0) := by
      change IsOpen (Quotient.mk (thomSetoid F E) ⁻¹' _); rw [isOpen_sum_iff]; refine ⟨?_, ?_⟩
      · have heq : Sum.inl ⁻¹' (Quotient.mk (thomSetoid F E) ⁻¹' (thomMk '' W0)) = W0 := by
          ext p; refine ⟨fun ⟨p', hp', h⟩ => ?_, fun hp => ⟨p, hp, rfl⟩⟩
          rcases (thomMk_eq_thomMk_iff p' p).mp h with rfl | ⟨h1, _⟩
          · exact hp'
          · linarith [show ‖p'.1.2‖ < 3 / 4 from hp'.2]
        exact heq.symm ▸ hW0
      · convert isOpen_empty; ext _; simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        rintro ⟨p, hp, h⟩; linarith [show ‖p.1.2‖ < 3 / 4 from hp.2, (thomMk_eq_basepoint_iff p).mp h]
    refine isOpen_induced_iff.mpr ⟨thomMk '' W0, hT, ?_⟩
    ext ⟨x, _⟩; refine ⟨fun ⟨p, ⟨hV, hD⟩, h⟩ => ⟨⟨p, hD⟩, hV, Subtype.ext h⟩,
      fun ⟨⟨p, hD⟩, hV, h⟩ => ⟨p, ⟨hV, hD⟩, congrArg Subtype.val h⟩⟩
  exact (Equiv.ofBijective _ hbij).toHomeomorphOfContinuousOpen
    ((continuous_thomMk.comp continuous_subtype_val).subtype_mk _) hopen

private lemma thomCollarComplZHomeo_val {B F : Type} [TopologicalSpace B] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (E : B → Type) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
    [TopologicalSpace (Bundle.TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E]
    (hnorm : Continuous (fun p : Bundle.TotalSpace F E => ‖p.2‖))
    (p : ↥(Set.ofPred fun p : DiskBundle F E => ‖p.1.2‖ < (3 / 4 : ℝ))) :
    (thomCollarComplZHomeo E hnorm p).1 = thomMk p.1 := rfl

/-- If `X`, `B`, and `S(E)` have finitely generated integral homology in all degrees, then so does
`HalfSmash X (ThomSpace F E) (thomBasepoint F E)`. -/
theorem halfSmash_thomSpace_intHomology_finite {X B F : Type} [TopologicalSpace X] [TopologicalSpace B]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (E : B → Type) [∀ b, NormedAddCommGroup (E b)]
    [∀ b, NormedSpace ℝ (E b)] [TopologicalSpace (Bundle.TotalSpace F E)] [FiberBundle F E]
    [VectorBundle ℝ F E] (hnorm : Continuous (fun p : Bundle.TotalSpace F E => ‖p.2‖))
    (hX : ∀ n, Module.Finite ℤ (IntTopHomology X n))
    (hB : ∀ n, Module.Finite ℤ (IntTopHomology B n))
    (hS : ∀ n, Module.Finite ℤ (IntTopHomology (SphereBundle F E) n)) (m : ℕ) :
    Module.Finite ℤ (IntTopHomology (HalfSmash X (ThomSpace F E) (thomBasepoint F E)) m) := by
  let c := thomPointedCollar E hnorm; let eD := thomCollarComplZHomeo E hnorm
  let D₀ : Set (DiskBundle F E) := Set.ofPred fun p : DiskBundle F E => ‖p.1.2‖ < (3 / 4 : ℝ)
  have hZc : ∀ n, Module.Finite ℤ (IntTopHomology ↥(c.Zᶜ) n) := fun n => by
    have := hB n
    let f1 : C(↥D₀, B) := ⟨fun p => p.1.1.1, (FiberBundle.continuous_proj F E).comp (continuous_subtype_val.comp continuous_subtype_val)⟩
    let g1 : C(B, ↥D₀) := ⟨fun b => ⟨⟨Bundle.TotalSpace.mk' F b 0, by change ‖(0 : E b)‖ ≤ 1; simp⟩, by change ‖(0 : E b)‖ < 3 / 4; norm_num⟩,
      Continuous.subtype_mk (Continuous.subtype_mk (zeroSectionMap F E).continuous
        (fun b => by change ‖(0 : E b)‖ ≤ 1; simp))
        (fun b => by change ‖(0 : E b)‖ < 3 / 4; norm_num)⟩
    have hlt : ∀ (s : unitInterval) (p : ↥D₀), ‖(1 - (s : ℝ)) • p.1.1.2‖ < 3 / 4 := fun s p => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr s.2.2)]
      nlinarith [s.2.1, s.2.2, show ‖p.1.1.2‖ < 3 / 4 from p.2, norm_nonneg p.1.1.2]
    let H1 : ContinuousMap.Homotopy (ContinuousMap.id _) (g1.comp f1) :=
      { toFun := fun sp => ⟨⟨Bundle.TotalSpace.mk' F sp.2.1.1.1 ((1 - (sp.1 : ℝ)) • sp.2.1.1.2),
            le_trans (le_of_lt (hlt sp.1 sp.2)) (by norm_num)⟩, hlt sp.1 sp.2⟩
        continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk
          (continuous_bundle_smul E ((continuous_const (y := (1 : ℝ))).sub (continuous_subtype_val.comp continuous_fst))
            (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
          (fun sp => by change ‖(1 - (sp.1 : ℝ)) • sp.2.1.1.2‖ ≤ 1; exact le_trans (le_of_lt (hlt sp.1 sp.2)) (by norm_num)))
          (fun sp => hlt sp.1 sp.2)
        map_zero_left := fun p => Subtype.ext (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (by simp))))
        map_one_left := fun p => Subtype.ext (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (by simp; rfl)))) }
    have := intTopHomology_finite_of_retract' f1 g1 H1 n
    exact Module.Finite.equiv (intTopHomologyEquivOfHomeomorph eD n)
  have hInter : ∀ n, Module.Finite ℤ (IntTopHomology ↥(c.Zᶜ ∩ c.U) n) := fun n => by
    have := hS n
    let D₁ : Set (DiskBundle F E) := Set.ofPred fun p : DiskBundle F E => (1 / 2 : ℝ) < ‖p.1.2‖ ∧ ‖p.1.2‖ < 3 / 4
    have heD_mem : ∀ p : ↥D₀, (eD p).1 ∈ c.U ↔ (1 / 2 : ℝ) < ‖p.1.1.2‖ := fun p => by
      rw [thomCollarComplZHomeo_val E hnorm p]
      exact ⟨fun h => h p.1 rfl, fun hp q hq => ((thomMk_eq_thomMk_iff q p.1).mp hq).elim (fun h => h ▸ hp) fun h => by linarith⟩
    let eI : ↥D₁ ≃ₜ ↥(c.Zᶜ ∩ c.U) :=
      { toFun := fun p => ⟨(eD ⟨p.1, p.2.2⟩).1, (eD ⟨p.1, p.2.2⟩).2, (heD_mem ⟨p.1, p.2.2⟩).mpr p.2.1⟩
        invFun := fun x =>
          let p := eD.symm ⟨x.1, x.2.1⟩
          ⟨p.1, (heD_mem p).mp (by
            have h := congrArg Subtype.val (eD.apply_symm_apply ⟨x.1, x.2.1⟩)
            dsimp only [p] at h ⊢; rw [h]; exact x.2.2), p.2⟩
        left_inv := fun ⟨p, hp1, hp2⟩ => by dsimp only; simp only [Subtype.coe_eta, eD.symm_apply_apply]
        right_inv := fun ⟨x, hx1, _⟩ => by dsimp only; simp only [Subtype.coe_eta, eD.apply_symm_apply]
        continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.comp (eD.continuous.comp
          (continuous_subtype_val.subtype_mk fun p => p.2.2))) _
        continuous_invFun := Continuous.subtype_mk (continuous_subtype_val.comp (eD.symm.continuous.comp
          (continuous_subtype_val.subtype_mk fun x => x.2.1))) _ }
    have hpos : ∀ p : ↥D₁, 0 < ‖p.1.1.2‖ := fun p => lt_trans (by norm_num) p.2.1
    let fI : C(↥D₁, SphereBundle F E) := ⟨fun p => ⟨Bundle.TotalSpace.mk' F p.1.1.1 (‖p.1.1.2‖⁻¹ • p.1.1.2), by
        change ‖‖p.1.1.2‖⁻¹ • p.1.1.2‖ = 1; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hpos p)), inv_mul_cancel₀ (hpos p).ne']⟩,
      Continuous.subtype_mk (continuous_bundle_smul E ((hnorm.comp (continuous_subtype_val.comp continuous_subtype_val)).inv₀ fun p => (hpos p).ne')
        (continuous_subtype_val.comp continuous_subtype_val)) fun p => by
          change ‖‖p.1.1.2‖⁻¹ • p.1.1.2‖ = 1; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hpos p)), inv_mul_cancel₀ (hpos p).ne']⟩
    let gI : C(SphereBundle F E, ↥D₁) := ⟨fun s => ⟨⟨Bundle.TotalSpace.mk' F s.1.1 ((5 / 8 : ℝ) • s.1.2), by
        change ‖(5 / 8 : ℝ) • s.1.2‖ ≤ 1; rw [norm_smul, s.2]; norm_num⟩,
        by change (1 / 2 : ℝ) < ‖(5 / 8 : ℝ) • s.1.2‖ ∧ ‖(5 / 8 : ℝ) • s.1.2‖ < 3 / 4; rw [norm_smul, s.2]; norm_num⟩,
      Continuous.subtype_mk (Continuous.subtype_mk (continuous_bundle_smul E continuous_const continuous_subtype_val)
        (fun s => by change ‖(5 / 8 : ℝ) • s.1.2‖ ≤ 1; rw [norm_smul, s.2]; norm_num))
        (fun s => by change (1 / 2 : ℝ) < ‖(5 / 8 : ℝ) • s.1.2‖ ∧ ‖(5 / 8 : ℝ) • s.1.2‖ < 3 / 4; rw [norm_smul, s.2]; norm_num)⟩
    have hcpos : ∀ (t : unitInterval) (p : ↥D₁), 0 < (1 - (t : ℝ)) + (t : ℝ) * (5 / 8 * ‖p.1.1.2‖⁻¹) := fun t p => by
      by_cases ht : (t : ℝ) = 0; · rw [ht]; norm_num
      · nlinarith [lt_of_le_of_ne t.2.1 (Ne.symm ht), t.2.2, mul_pos (by norm_num : (0 : ℝ) < 5 / 8) (inv_pos.mpr (hpos p))]
    have hnm : ∀ (t : unitInterval) (p : ↥D₁),
        (1 / 2 : ℝ) < ‖((1 - (t : ℝ)) + (t : ℝ) * (5 / 8 * ‖p.1.1.2‖⁻¹)) • p.1.1.2‖ ∧
        ‖((1 - (t : ℝ)) + (t : ℝ) * (5 / 8 * ‖p.1.1.2‖⁻¹)) • p.1.1.2‖ < 3 / 4 := fun t p => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hcpos t p), add_mul, mul_assoc, mul_assoc, inv_mul_cancel₀ (hpos p).ne', mul_one]
      have h1 : (1 / 2 : ℝ) < ‖p.1.1.2‖ := p.2.1; have h2 : ‖p.1.1.2‖ < 3 / 4 := p.2.2
      exact ⟨by nlinarith [t.2.1, t.2.2], by nlinarith [t.2.1, t.2.2]⟩
    let HI : ContinuousMap.Homotopy (ContinuousMap.id ↥D₁) (gI.comp fI) :=
      { toFun := fun tp => ⟨⟨Bundle.TotalSpace.mk' F tp.2.1.1.1 (((1 - (tp.1 : ℝ)) + (tp.1 : ℝ) * (5 / 8 * ‖tp.2.1.1.2‖⁻¹)) • tp.2.1.1.2),
            le_trans (le_of_lt (hnm tp.1 tp.2).2) (by norm_num)⟩, hnm tp.1 tp.2⟩
        continuous_toFun := Continuous.subtype_mk (Continuous.subtype_mk (continuous_bundle_smul E
          (((continuous_const (y := (1 : ℝ))).sub (continuous_subtype_val.comp continuous_fst)).add
            ((continuous_subtype_val.comp continuous_fst).mul ((continuous_const (y := (5 / 8 : ℝ))).mul
              ((hnorm.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).inv₀ fun tp => (hpos tp.2).ne'))))
          (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
          (fun tp => by change ‖((1 - (tp.1 : ℝ)) + (tp.1 : ℝ) * (5 / 8 * ‖tp.2.1.1.2‖⁻¹)) • tp.2.1.1.2‖ ≤ 1; exact le_trans (le_of_lt (hnm tp.1 tp.2).2) (by norm_num)))
          (fun tp => hnm tp.1 tp.2)
        map_zero_left := fun p => Subtype.ext (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (by simp))))
        map_one_left := fun p => Subtype.ext (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (by
          change ((1 - (1 : ℝ)) + (1 : ℝ) * (5 / 8 * ‖p.1.1.2‖⁻¹)) • p.1.1.2 = (5 / 8 : ℝ) • (‖p.1.1.2‖⁻¹ • p.1.1.2)
          rw [smul_smul]; congr 1; ring)))) }
    have := intTopHomology_finite_of_retract' fI gI HI n
    exact Module.Finite.equiv (intTopHomologyEquivOfHomeomorph eI n)
  exact halfSmash_intHomology_finite_of_collar c hX hZc hInter m

/-- Every integral singular homology group `H_q(ℍℙ^n; ℤ)` is finitely generated. -/
theorem quatProj_intHomology_finite (n q : ℕ) :
    Module.Finite ℤ (IntTopHomology (QuatProjManifold n) q) :=
  intManifold_homology_finite (4 * n) (QuatProjManifold n) q

/-- Every integral singular homology group `H_q((ℍℙ^n)_+ ∧ MSpin_k; ℤ)` (`1 ≤ k`) is finitely
generated. -/
theorem hpSmashMSpin_intHomology_finite (n k q : ℕ) (hk : 1 ≤ k) :
    Module.Finite ℤ (IntTopHomology ((hpSmashMSpinSpectrum n).space k) q) := by
  change Module.Finite ℤ (IntTopHomology (HalfSmash (QuatProjManifold n)
    (ThomSpace (EuclideanSpace ℝ (Fin k)) (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)).tautBundle)
    (thomBasepoint _ _)) q)
  exact halfSmash_thomSpace_intHomology_finite (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)).tautBundle
    (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)).continuous_norm
    (quatProj_intHomology_finite n)
    (bSpin_intHomology_finite k (mspinAmbientDim k) (mspinSpinorMult k))
    (bSpinSphereBundle_intHomology_finite hk) q

/-- Concrete sanity check: `H_4(ℍℙ¹; ℤ)` and `H_3((ℍℙ¹)_+ ∧ MSpin_3; ℤ)` are finitely generated,
and `(ℍℙ¹)_+ ∧ MSpin_3` is inhabited. -/
theorem halfSmashIntHomology_sanity :
    Nonempty ((hpSmashMSpinSpectrum 1).space 3) ∧
    Module.Finite ℤ (IntTopHomology (QuatProjManifold 1) 4) ∧
    Module.Finite ℤ (IntTopHomology ((hpSmashMSpinSpectrum 1).space 3) 3) :=
  ⟨⟨(hpSmashMSpinSpectrum 1).base 3⟩, quatProj_intHomology_finite 1 4,
    hpSmashMSpin_intHomology_finite 1 3 3 (by omega)⟩

end SymmetryPhysics.Topology.GeometricBordism.HalfSmashIntHomology
