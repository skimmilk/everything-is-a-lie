/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.OmegaSpectrification
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.GenEMSpectrumRepresentability

/-!
# Mod-2 Cohomology Isomorphism for Simplicial `Ω`-Spectrification

Proves that for every simplicial Kan spectrum `E` with injective structure maps
(`HasInjectiveStructMaps E`), the canonical inclusion `omegaSpectrumIncl E : E ⟶ omegaSpectrum E`
induces a degreewise bijection (hence `GradedAModule` isomorphism) on mod-2 spectrum cohomology:

1. **Strict simplicial loop retraction for `K(𝔽₂, n)` (`emLoopRetract`, `genEMLoopRetract`,
   `genEMOmegaRetract`):** constructs a strict simplicial left inverse to `emLoopMap (ZMod 2) n`
   compatible on the nose with the fundamental mod-2 cocycle, descending to a retraction
   `omegaSpace (genEMKanSpectrum g) r ⟶ genEMSpace g r` compatible with `loopCohomologyMap`.
2. **Cohomology isomorphism (`omegaSpectrumIncl_coh_bijective`):** injectivity follows from
   `seqColimSSet_reducedCohomology_zero_of_stages` via stagewise coherence, and surjectivity
   follows from `genEM_representability` + functoriality of `omegaSpectrumMap` + `genEMOmegaRetract`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism
open SimplicialOrderFaces SimplicialEM SimplicialEMLoop KanLoop KanHomotopy KanLoopPi
  KanSpectrumHofib KanSpectra KanSpectrumEM KanSpectrumGenEM ReducedSSetCohomology
  SpectrumCohomology HF2Cohomology GenEMCohomology MonoKanSpectrum GenEMRepresentability
  SeqColimSSet OmegaSpectrification
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.OmegaSpectrumCohomology

/-! ### 1. Simplicial Loop Retraction on Generalized Mod-2 EM Spectra -/

section GenEMRetraction

private lemma reducedCohomologyMap_comp_apply {X Y Z : SSet.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌} {z₀ : Z _⦋0⦌}
    (hf : f.app (op ⦋0⦌) x₀ = y₀) (hg : g.app (op ⦋0⦌) y₀ = z₀) (m : ℕ)
    (u : ReducedCohomology Z z₀ m) :
    reducedCohomologyMap (f ≫ g) ((congrArg (g.app (op ⦋0⦌)) hf).trans hg) m u =
      reducedCohomologyMap f hf m (reducedCohomologyMap g hg m u) :=
  Submodule.Quotient.induction_on _ u fun _ => rfl

private lemma reducedCohomologyMap_id_apply (X : SSet.{0}) (x₀ : X _⦋0⦌) (m : ℕ)
    (u : ReducedCohomology X x₀ m) :
    reducedCohomologyMap (𝟙 X) rfl m u = u :=
  Submodule.Quotient.induction_on _ u fun _ => rfl

private lemma loopCohomologyMap_natural {X Y : SSet.{0}} (f : X ⟶ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌}
    (hf : f.app (op ⦋0⦌) x₀ = y₀) (m : ℕ) (u : ReducedCohomology Y y₀ (m + 1)) :
    loopCohomologyMap X x₀ m (reducedCohomologyMap f hf (m + 1) u) =
      reducedCohomologyMap (kanLoopMap f hf)
        (ptLoopMap (⟨f, hf⟩ : PtMap ⟨X, x₀⟩ ⟨Y, y₀⟩)).pt_eq m (loopCohomologyMap Y y₀ m u) :=
  Submodule.Quotient.induction_on _ u fun _ => rfl

private def coneZeroSimp {k r : ℕ} (ψ : (Δ[k] : SSet.{0}) _⦋r⦌) : (Δ[k + 1] : SSet.{0}) _⦋r + 1⦌ :=
  SSet.stdSimplex.objMk.{0} (m := op ⦋r + 1⦌)
    ⟨Fin.cases 0 fun a => (ψ a).succ, fun i j hij =>
      Fin.cases (fun _ => Fin.zero_le _)
        (fun a => Fin.cases (fun h => absurd h (not_le_of_gt (Fin.succ_pos a)))
          (fun _ hab => Fin.succ_le_succ_iff.mpr (SSet.stdSimplex.monotone_apply ψ (Fin.succ_le_succ_iff.mp hab))) j) i hij⟩

private def emLoopRetract (n : ℕ) :
    kanLoopSpace (simplicialEM (ZMod 2) (n + 1)) (simplicialEMBase (ZMod 2) (n + 1)) ⟶ simplicialEM (ZMod 2) n where
  app q := TypeCat.ofHom fun σ =>
    ⟨fun ψ => σ.1.1 (coneZeroSimp ψ), funext fun τ => by
      have hcoc := congrFun σ.1.2 (coneZeroSimp τ)
      rw [simEM_coboundary_eq_mod2] at hcoc ⊢
      change ∑ i : Fin (n + 2), σ.1.1 (coneZeroSimp (Δ[q.unop.len].δ i τ)) = 0
      change ∑ j : Fin (n + 3), σ.1.1 (Δ[q.unop.len + 1].δ j (coneZeroSimp τ)) = 0 at hcoc
      rw [Fin.sum_univ_succ] at hcoc
      have h0 : σ.1.1 (Δ[q.unop.len + 1].δ 0 (coneZeroSimp τ)) = 0 := by
        have hf0 : (faceZero σ.1).1 τ = 0 := congrFun (congrArg Subtype.val σ.2.2) τ
        exact (congrArg σ.1.1 (SSet.stdSimplex.ext _ _ fun _ => rfl)).trans hf0
      rw [h0, zero_add] at hcoc
      convert hcoc using 1; refine Finset.sum_congr rfl fun i _ => congrArg σ.1.1 (SSet.stdSimplex.ext _ _ fun a => ?_)
      refine Fin.cases rfl (fun a => ?_) a
      change (τ (i.succAbove a)).succ = coneZeroSimp τ (i.succ.succAbove a.succ)
      exact (congrArg (coneZeroSimp τ) (Fin.succ_succAbove_succ i a)).symm⟩
  naturality _ _ φ := by
    ext σ; apply Subtype.ext; funext ψ
    exact congrArg σ.1.1 (SSet.stdSimplex.ext _ _ fun a => Fin.cases rfl (fun _ => rfl) a)

private lemma emLoopRetract_base (n : ℕ) :
    (emLoopRetract n).app (op ⦋0⦌) (kanLoopBase (simplicialEM (ZMod 2) (n + 1)) (simplicialEMBase (ZMod 2) (n + 1))) =
      simplicialEMBase (ZMod 2) n := by
  apply Subtype.ext; funext ψ; rfl

private def predStdSimp' {k n : ℕ} (φ : (Δ[k + 1] : SSet.{0}) _⦋n⦌) (h : ∀ a : Fin (n + 1), φ a ≠ 0) :
    (Δ[k] : SSet.{0}) _⦋n⦌ :=
  SSet.stdSimplex.objMk.{0} (m := op ⦋n⦌)
    ⟨fun a => (φ a).pred (h a), fun _ _ hab => by
      change (φ _).1 - 1 ≤ (φ _).1 - 1; exact Nat.sub_le_sub_right (SSet.stdSimplex.monotone_apply φ hab) 1⟩

private lemma emLoopMap_comp_retract (n : ℕ) :
    emLoopMap (ZMod 2) n ≫ emLoopRetract n = 𝟙 (simplicialEM (ZMod 2) n) := by
  ext q α; apply Subtype.ext; funext ψ
  change ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      (if h : ∀ a : Fin (n + 1), (Δ[q.unop.len + 1].δ i (coneZeroSimp ψ)) a ≠ 0 then
        α.1 (predStdSimp' (Δ[q.unop.len + 1].δ i (coneZeroSimp ψ)) h) else 0) = α.1 ψ
  rw [Fin.sum_univ_succ]
  have h0 : ∀ a : Fin (n + 1), (Δ[q.unop.len + 1].δ 0 (coneZeroSimp ψ)) a ≠ 0 :=
    fun a => Fin.succ_ne_zero (ψ a)
  have hrest : ∀ r : Fin (n + 1), ¬ ∀ a : Fin (n + 1), (Δ[q.unop.len + 1].δ r.succ (coneZeroSimp ψ)) a ≠ 0 :=
    fun r hr => hr 0 rfl
  simp only [Fin.val_zero, pow_zero, one_zsmul, dif_pos h0]
  have hsum0 : ∑ r : Fin (n + 1), (-1 : ℤ) ^ (r.succ : ℕ) •
      (if h : ∀ a : Fin (n + 1), (Δ[q.unop.len + 1].δ r.succ (coneZeroSimp ψ)) a ≠ 0 then
        α.1 (predStdSimp' (Δ[q.unop.len + 1].δ r.succ (coneZeroSimp ψ)) h) else 0) = 0 :=
    Finset.sum_eq_zero fun r _ => by rw [dif_neg (hrest r), smul_zero]
  rw [hsum0, add_zero]
  exact congrArg α.1 (SSet.stdSimplex.ext _ _ fun a => Fin.ext rfl)

private def castEMSimp' {a b : ℕ} (h : a = b) : simplicialEM (ZMod 2) a ⟶ simplicialEM (ZMod 2) b := h ▸ 𝟙 _
private lemma castEMSimp'_base {a b : ℕ} (h : a = b) : (castEMSimp' h).app (op ⦋0⦌) (simplicialEMBase (ZMod 2) a) = simplicialEMBase (ZMod 2) b := by subst h; rfl
private lemma castEMSimp'_zero {a b : ℕ} (h : a = b) (q : SimplexCategoryᵒᵖ) : (castEMSimp' h).app q (0 : (simplicialEM (ZMod 2) a).obj q) = 0 := by subst h; rfl
private lemma castEMSimp'_vertexZero {a b : ℕ} (h : a = b) {q : SimplexCategory} (x : (simplicialEM (ZMod 2) a).obj (op (shiftObj q)))
    (hx : vertexZero x = simplicialEMBase (ZMod 2) a) : vertexZero ((castEMSimp' h).app (op (shiftObj q)) x) = simplicialEMBase (ZMod 2) b := by subst h; exact hx
private lemma castEMSimp'_faceZero {a b : ℕ} (h : a = b) {q : SimplexCategory} (x : (simplicialEM (ZMod 2) a).obj (op (shiftObj q)))
    (hx : faceZero x = constSimplex (simplicialEM (ZMod 2) a) (simplicialEMBase (ZMod 2) a) q) :
    faceZero ((castEMSimp' h).app (op (shiftObj q)) x) = constSimplex (simplicialEM (ZMod 2) b) (simplicialEMBase (ZMod 2) b) q := by subst h; exact hx

private def genEMLoopRetract (g : ℕ → ℕ) (r : ℕ) :
    kanLoopSpace (genEMSpace g (r + 1)) (genEMSpaceBase g (r + 1)) ⟶ genEMSpace g r where
  app q := TypeCat.ofHom fun σ d i =>
    (emLoopRetract (r + d)).app q
      ⟨(castEMSimp' (show r + 1 + d = r + d + 1 by omega)).app (op (shiftObj q.unop)) (σ.1 d i),
       castEMSimp'_vertexZero _ _ (congrFun (congrFun σ.2.1 d) i),
       castEMSimp'_faceZero _ _ (congrFun (congrFun σ.2.2 d) i)⟩
  naturality _ _ φ := by
    ext σ; funext d i; apply Subtype.ext; funext ψ
    have hnat : ∀ {a b : ℕ} (hab : a = b) (z : (simplicialEM (ZMod 2) a).obj (op (shiftObj _)))
        (θ : (Δ[_] : SSet.{0}) _⦋b⦌),
        ((castEMSimp' hab).app _ ((simplicialEM (ZMod 2) a).map (shiftMap φ.unop).op z)).1 θ =
        ((simplicialEM (ZMod 2) b).map (shiftMap φ.unop).op ((castEMSimp' hab).app _ z)).1 θ := by rintro _ _ rfl _ _; rfl
    exact (hnat (show r + 1 + d = r + d + 1 by omega) (σ.1 d i) (coneZeroSimp ψ)).trans
      (congrArg ((castEMSimp' (show r + 1 + d = r + d + 1 by omega)).app _ (σ.1 d i)).1
        (SSet.stdSimplex.ext _ _ fun a => Fin.cases rfl (fun _ => rfl) a))

private lemma genEMLoopRetract_base (g : ℕ → ℕ) (r : ℕ) :
    (genEMLoopRetract g r).app (op ⦋0⦌) (kanLoopBase (genEMSpace g (r + 1)) (genEMSpaceBase g (r + 1))) = genEMSpaceBase g r := by
  funext d i; apply Subtype.ext; funext ψ
  change ((castEMSimp' (show r + 1 + d = r + d + 1 by omega)).app (op ⦋1⦌)
    (0 : (simplicialEM (ZMod 2) (r + 1 + d)) _⦋1⦌)).1 (coneZeroSimp ψ) = 0
  rw [castEMSimp'_zero]; rfl

private lemma genEMLoopMap_comp_retract (g : ℕ → ℕ) (r : ℕ) :
    genEMLoopMap g r ≫ genEMLoopRetract g r = 𝟙 (genEMSpace g r) := by
  ext q x; funext d i
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (emLoopMap_comp_retract (r + d)) q) (x d i)
  refine (congrArg ((emLoopRetract (r + d)).app q) (Subtype.ext ?_)).trans h1
  have hc : ∀ {a b : ℕ} (h1 : a = b) (h2 : b = a) (z : (simplicialEM (ZMod 2) a).obj (op (shiftObj q.unop))),
      (castEMSimp' h2).app _ ((castEMSimp' h1).app _ z) = z := by rintro _ _ rfl _ _; rfl
  exact hc (show r + d + 1 = r + 1 + d by omega) (show r + 1 + d = r + d + 1 by omega) _

private def iterGenEMRetract (g : ℕ → ℕ) (k r : ℕ) :
    PtMap (omegaStage (genEMKanSpectrum g) r k) ⟨genEMSpace g r, genEMSpaceBase g r⟩ :=
  match k with
  | 0 => ⟨𝟙 (genEMSpace g r), rfl⟩
  | k + 1 =>
      let prev := iterGenEMRetract g k (r + 1)
      ⟨(ptCast (omegaStageShiftEq (genEMKanSpectrum g) r k)).hom ≫ (ptLoopMap prev).hom ≫ genEMLoopRetract g r,
       by simp [(ptCast _).pt_eq, (ptLoopMap prev).pt_eq, genEMLoopRetract_base]⟩

private lemma iterGenEMRetract_step (g : ℕ → ℕ) (k : ℕ) :
    ∀ r : ℕ, (omegaStepPt (genEMKanSpectrum g) r k).hom ≫ (iterGenEMRetract g (k + 1) r).hom =
      (iterGenEMRetract g k r).hom := by
  induction k with
  | zero =>
    intro r
    have h1 : (omegaStepPt (genEMKanSpectrum g) r 0).hom ≫ (ptCast (omegaStageShiftEq (genEMKanSpectrum g) r 0)).hom =
        genEMLoopMap g r := by
      ext q x
      have hself : ∀ {A : PtSSet} (h : A = A) (z : A.obj.obj q), (ptCast h).hom.app q z = z := fun h z => by cases h; rfl
      exact (hself (omegaStageShiftEq (genEMKanSpectrum g) r 0) ((omegaStepPt (genEMKanSpectrum g) r 0).hom.app q x)).trans
        (hself (iterLoop_ptLoop 0 ⟨genEMSpace g (r + 1), genEMSpaceBase g (r + 1)⟩) ((genEMLoopMap g r).app q x))
    have h2 : (ptLoopMap (iterGenEMRetract g 0 (r + 1))).hom = 𝟙 _ := by ext q σ; rfl
    change (omegaStepPt (genEMKanSpectrum g) r 0).hom ≫
      ((ptCast (omegaStageShiftEq (genEMKanSpectrum g) r 0)).hom ≫
        (ptLoopMap (iterGenEMRetract g 0 (r + 1))).hom ≫ genEMLoopRetract g r) = 𝟙 _
    rw [← Category.assoc, h1, h2]
    change genEMLoopMap g r ≫ 𝟙 _ ≫ genEMLoopRetract g r = 𝟙 (genEMSpace g r)
    rw [Category.id_comp]; exact genEMLoopMap_comp_retract g r
  | succ k ih =>
    intro r
    have hloop_gen : ∀ {A B C : PtSSet} (u : PtMap A B) (v : PtMap B C) (w : PtMap A C),
        u.hom ≫ v.hom = w.hom → (ptLoopMap u).hom ≫ (ptLoopMap v).hom = (ptLoopMap w).hom := by
      intro A B C u v w h; ext q σ; apply Subtype.ext
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h (op (shiftObj q.unop))) σ.1
    have hloop := hloop_gen (omegaStepPt (genEMKanSpectrum g) (r + 1) k)
      (iterGenEMRetract g (k + 1) (r + 1)) (iterGenEMRetract g k (r + 1)) (ih (r + 1))
    change (omegaStepPt (genEMKanSpectrum g) r (k + 1)).hom ≫
      ((ptCast (omegaStageShiftEq (genEMKanSpectrum g) r (k + 1))).hom ≫
        (ptLoopMap (iterGenEMRetract g (k + 1) (r + 1))).hom ≫ genEMLoopRetract g r) =
      (ptCast (omegaStageShiftEq (genEMKanSpectrum g) r k)).hom ≫
        (ptLoopMap (iterGenEMRetract g k (r + 1))).hom ≫ genEMLoopRetract g r
    ext q x
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app (omegaStepPt_shift (genEMKanSpectrum g) r k) q) x
    have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hloop q)
      ((ptCast (omegaStageShiftEq (genEMKanSpectrum g) r k)).hom.app q x)
    exact (congrArg ((genEMLoopRetract g r).app q)
      (congrArg ((ptLoopMap (iterGenEMRetract g (k + 1) (r + 1))).hom.app q) h1)).trans
      (congrArg ((genEMLoopRetract g r).app q) h2)

private def genEMOmegaRetract (g : ℕ → ℕ) (r : ℕ) :
    omegaSpace (genEMKanSpectrum g) r ⟶ genEMSpace g r :=
  seqColimDesc (fun k => (omegaStepPt (genEMKanSpectrum g) r k).hom)
    (fun k => (iterGenEMRetract g k r).hom) (fun k => iterGenEMRetract_step g k r)

private lemma genEMOmegaRetract_base (g : ℕ → ℕ) (r : ℕ) :
    (genEMOmegaRetract g r).app (op ⦋0⦌) (omegaBase (genEMKanSpectrum g) r) = genEMSpaceBase g r :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (seqColimIncl_desc (fun k => (omegaStepPt (genEMKanSpectrum g) r k).hom)
      (fun k => (iterGenEMRetract g k r).hom) (fun k => iterGenEMRetract_step g k r) 0)
    (op ⦋0⦌)) (genEMSpaceBase g r)

private lemma genEMOmegaRetract_struct (g : ℕ → ℕ) (r : ℕ) :
    omegaStructMap (genEMKanSpectrum g) r ≫
      kanLoopMap (genEMOmegaRetract g (r + 1)) (genEMOmegaRetract_base g (r + 1)) ≫
      genEMLoopRetract g r = genEMOmegaRetract g r := by
  ext q u; refine Quotient.inductionOn u fun ⟨k, x⟩ => ?_
  have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
    (seqColimIncl_desc (fun j => (omegaStepPt (genEMKanSpectrum g) r j).hom)
      (fun j => (omegaStepPt (genEMKanSpectrum g) r j).hom ≫ (ptCast (omegaStageShiftEq (genEMKanSpectrum g) r j)).hom ≫
        kanLoopMap (seqColimIncl (fun t => (omegaStepPt (genEMKanSpectrum g) (r + 1) t).hom) j)
          (omegaBase_eq (genEMKanSpectrum g) (r + 1) j))
      (fun j => by
        rw [← Category.assoc (omegaStepPt (genEMKanSpectrum g) r (j + 1)).hom, omegaStepPt_shift, Category.assoc]
        congr 1; congr 1; ext p σ; apply Subtype.ext
        exact ConcreteCategory.congr_hom (NatTrans.congr_app
          (seqColimIncl_step (fun t => (omegaStepPt (genEMKanSpectrum g) (r + 1) t).hom) j) (op (shiftObj p.unop))) σ.1)
      k) q) x
  have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app
    (seqColimIncl_desc (fun j => (omegaStepPt (genEMKanSpectrum g) (r + 1) j).hom)
      (fun j => (iterGenEMRetract g j (r + 1)).hom) (fun j => iterGenEMRetract_step g j (r + 1)) k)
    (op (shiftObj q.unop)))
    (((ptCast (omegaStageShiftEq (genEMKanSpectrum g) r k)).hom.app q ((omegaStepPt (genEMKanSpectrum g) r k).hom.app q x)).1)
  have h3 : (kanLoopMap (genEMOmegaRetract g (r + 1)) (genEMOmegaRetract_base g (r + 1))).app q
      ((omegaStructMap (genEMKanSpectrum g) r).app q ((seqColimIncl _ k).app q x)) =
      (ptLoopMap (iterGenEMRetract g k (r + 1))).hom.app q
        ((ptCast (omegaStageShiftEq (genEMKanSpectrum g) r k)).hom.app q ((omegaStepPt (genEMKanSpectrum g) r k).hom.app q x)) := by
    apply Subtype.ext
    change (genEMOmegaRetract g (r + 1)).app (op (shiftObj q.unop))
      (((omegaStructMap (genEMKanSpectrum g) r).app q ((seqColimIncl _ k).app q x)).1) = _
    have h1' : (omegaStructMap (genEMKanSpectrum g) r).app q ((seqColimIncl _ k).app q x) =
        (kanLoopMap (seqColimIncl (fun t => (omegaStepPt (genEMKanSpectrum g) (r + 1) t).hom) k)
          (omegaBase_eq (genEMKanSpectrum g) (r + 1) k)).app q
          ((ptCast (omegaStageShiftEq (genEMKanSpectrum g) r k)).hom.app q ((omegaStepPt (genEMKanSpectrum g) r k).hom.app q x)) := h1
    rw [congrArg Subtype.val h1']; exact h2
  have h4 := ConcreteCategory.congr_hom (NatTrans.congr_app
    (seqColimIncl_desc (fun j => (omegaStepPt (genEMKanSpectrum g) r j).hom)
      (fun j => (iterGenEMRetract g j r).hom) (fun j => iterGenEMRetract_step g j r) k) q) x
  have h4' : (genEMOmegaRetract g r).app q ((seqColimIncl (fun k => (omegaStepPt (genEMKanSpectrum g) r k).hom) k).app q x) =
      (iterGenEMRetract g k r).hom.app q x := h4
  change (genEMLoopRetract g r).app q ((kanLoopMap (genEMOmegaRetract g (r + 1)) (genEMOmegaRetract_base g (r + 1))).app q
    ((omegaStructMap (genEMKanSpectrum g) r).app q ((seqColimIncl _ k).app q x))) =
    (genEMOmegaRetract g r).app q ((seqColimIncl _ k).app q x)
  rw [h3, h4']
  exact ConcreteCategory.congr_hom (NatTrans.congr_app (iterGenEMRetract_step g k r) q) x

end GenEMRetraction

/-! ### 2. Mod-2 Cohomology Isomorphism Theorem -/

section CohomologyIsomorphism

private lemma omegaStepPt_injective (E : KanSpectrum) (hInj : HasInjectiveStructMaps E) (r k : ℕ)
    (q : SimplexCategoryᵒᵖ) : Function.Injective ((omegaStepPt E r k).hom.app q) := fun _ _ h => by
  let s : PtMap ⟨E.space (r + k), E.base (r + k)⟩ (ptLoop ⟨E.space (r + k + 1), E.base (r + k + 1)⟩) :=
    ⟨E.structMap (r + k), E.structMap_base (r + k)⟩
  exact iterLoopMap_injective k s (hInj (r + k)) q
    (ptCast_injective (iterLoop_ptLoop k ⟨E.space (r + k + 1), E.base (r + k + 1)⟩) q h)

private lemma omegaSpectrumIncl_stage_zero (E : KanSpectrum) (d : ℕ)
    (u : (kanSpectrumMod2Cohomology (omegaSpectrum E)).carrier d)
    (hu : (kanSpectrumMod2CohomologyMap (omegaSpectrumIncl E)).toFun d u = 0) :
    ∀ (j r : ℕ),
      reducedCohomologyMap (seqColimIncl (fun k => (omegaStepPt E r k).hom) j) (omegaBase_eq E r j) (d + r) (u.1 r) = 0 := by
  let Q := omegaSpectrum E
  intro j; induction j with
  | zero => intro r; exact congrFun (congrArg Subtype.val hu) r
  | succ j ih =>
    intro r
    have hcoh : reducedCohomologyMap (Q.structMap r) (Q.structMap_base r) (d + r)
        (loopCohomologyMap (Q.space (r + 1)) (Q.base (r + 1)) (d + r)
          (gradCast (show d + (r + 1) = d + r + 1 by omega) (u.1 (r + 1)))) = u.1 r := u.2 r
    rw [← hcoh]
    refine (reducedCohomologyMap_comp_apply (seqColimIncl (fun k => (omegaStepPt E r k).hom) (j + 1))
      (Q.structMap r) (omegaBase_eq E r (j + 1)) (Q.structMap_base r) (d + r) _).symm.trans ?_
    have hcomp : seqColimIncl (fun k => (omegaStepPt E r k).hom) (j + 1) ≫ Q.structMap r =
        (ptCast (omegaStageShiftEq E r j)).hom ≫
          kanLoopMap (seqColimIncl (fun k => (omegaStepPt E (r + 1) k).hom) j) (omegaBase_eq E (r + 1) j) := by
      change (omegaStepPt E r (j + 1)).hom ≫ (ptCast (omegaStageShiftEq E r (j + 1))).hom ≫
        kanLoopMap (seqColimIncl _ (j + 1)) (omegaBase_eq E (r + 1) (j + 1)) = _
      rw [← Category.assoc, omegaStepPt_shift, Category.assoc]; congr 1
      ext q σ; apply Subtype.ext; exact ConcreteCategory.congr_hom (NatTrans.congr_app (seqColimIncl_step (fun t => (omegaStepPt E (r + 1) t).hom) j) (op (shiftObj q.unop))) σ.1
    let inclPt : PtMap (omegaStage E (r + 1) j) ⟨Q.space (r + 1), Q.base (r + 1)⟩ :=
      ⟨seqColimIncl (fun k => (omegaStepPt E (r + 1) k).hom) j, omegaBase_eq E (r + 1) j⟩
    have hstep1 : reducedCohomologyMap (seqColimIncl _ (j + 1) ≫ Q.structMap r)
        ((congrArg ((Q.structMap r).app (op ⦋0⦌)) (omegaBase_eq E r (j + 1))).trans (Q.structMap_base r)) (d + r)
        (loopCohomologyMap (Q.space (r + 1)) (Q.base (r + 1)) (d + r) (gradCast (show d + (r + 1) = d + r + 1 by omega) (u.1 (r + 1)))) =
        reducedCohomologyMap ((ptCast (omegaStageShiftEq E r j)).hom ≫ (ptLoopMap inclPt).hom)
          ((congrArg ((ptLoopMap inclPt).hom.app (op ⦋0⦌)) (ptCast _).pt_eq).trans (ptLoopMap inclPt).pt_eq) (d + r)
          (loopCohomologyMap (Q.space (r + 1)) (Q.base (r + 1)) (d + r) (gradCast (show d + (r + 1) = d + r + 1 by omega) (u.1 (r + 1)))) :=
      Submodule.Quotient.induction_on _ (loopCohomologyMap (Q.space (r + 1)) (Q.base (r + 1)) (d + r)
        (gradCast (show d + (r + 1) = d + r + 1 by omega) (u.1 (r + 1)))) fun α =>
        congrArg (reducedCohomologyMk _ _ (d + r))
          (Subtype.ext (funext fun σ => congrArg α.1 (ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op ⦋d + r⦌)) σ)))
    refine (hstep1.trans (reducedCohomologyMap_comp_apply (ptCast (omegaStageShiftEq E r j)).hom
      (ptLoopMap inclPt).hom (ptCast _).pt_eq (ptLoopMap inclPt).pt_eq (d + r) _)).trans ?_
    have hnat_l : reducedCohomologyMap (ptLoopMap inclPt).hom (ptLoopMap inclPt).pt_eq (d + r)
        (loopCohomologyMap (Q.space (r + 1)) (Q.base (r + 1)) (d + r) (gradCast (show d + (r + 1) = d + r + 1 by omega) (u.1 (r + 1)))) =
        loopCohomologyMap (omegaStage E (r + 1) j).obj (omegaStage E (r + 1) j).pt (d + r)
          (reducedCohomologyMap inclPt.hom inclPt.pt_eq (d + r + 1) (gradCast (show d + (r + 1) = d + r + 1 by omega) (u.1 (r + 1)))) :=
      (loopCohomologyMap_natural inclPt.hom inclPt.pt_eq (d + r) _).symm
    rw [hnat_l]
    have hgc : reducedCohomologyMap inclPt.hom inclPt.pt_eq (d + r + 1)
        (gradCast (M := ReducedCohomology (Q.space (r + 1)) (Q.base (r + 1))) (show d + (r + 1) = d + r + 1 by omega) (u.1 (r + 1))) = 0 := by
      have h1 : ∀ {a b : ℕ} (hab : a = b) (x : ReducedCohomology (Q.space (r + 1)) (Q.base (r + 1)) a),
          reducedCohomologyMap inclPt.hom inclPt.pt_eq b (gradCast (M := ReducedCohomology (Q.space (r + 1)) (Q.base (r + 1))) hab x) =
          gradCast (M := ReducedCohomology (omegaStage E (r + 1) j).obj (omegaStage E (r + 1) j).pt) hab
            (reducedCohomologyMap inclPt.hom inclPt.pt_eq a x) := by rintro _ _ rfl _; rfl
      have h0 : ∀ {a b : ℕ} (hab : a = b),
          gradCast (M := ReducedCohomology (omegaStage E (r + 1) j).obj (omegaStage E (r + 1) j).pt) hab 0 = 0 := by rintro _ _ rfl; rfl
      have hih : reducedCohomologyMap inclPt.hom inclPt.pt_eq (d + (r + 1)) (u.1 (r + 1)) = 0 := ih (r + 1)
      exact (h1 (show d + (r + 1) = d + r + 1 by omega) (u.1 (r + 1))).trans
        ((congrArg (gradCast (M := ReducedCohomology (omegaStage E (r + 1) j).obj (omegaStage E (r + 1) j).pt)
          (show d + (r + 1) = d + r + 1 by omega)) hih).trans (h0 _))
    let fC := reducedCohomologyMap (ptCast (omegaStageShiftEq E r j)).hom (ptCast (omegaStageShiftEq E r j)).pt_eq (d + r)
    let fL := loopCohomologyMap (omegaStage E (r + 1) j).obj (omegaStage E (r + 1) j).pt (d + r)
    exact (congrArg fC (congrArg fL hgc)).trans ((congrArg fC (LinearMap.map_zero fL)).trans (LinearMap.map_zero fC))

private lemma omegaSpectrumIncl_coh_injective (E : KanSpectrum) (hInj : HasInjectiveStructMaps E) (d : ℕ) :
    Function.Injective ((kanSpectrumMod2CohomologyMap (omegaSpectrumIncl E)).toFun d) := by
  intro u₁ u₂ hu
  have h0 : ∀ u : (kanSpectrumMod2Cohomology (omegaSpectrum E)).carrier d,
      (kanSpectrumMod2CohomologyMap (omegaSpectrumIncl E)).toFun d u = 0 → u = 0 := fun u hu =>
    Subtype.ext (funext fun r =>
      seqColimSSet_reducedCohomology_zero_of_stages (fun k => (omegaStepPt E r k).hom)
        (omegaStepPt_injective E hInj r) (fun k => (omegaStage E r k).pt) (fun k => (omegaStepPt E r k).pt_eq)
        (d + r) (u.1 r) (fun k => omegaSpectrumIncl_stage_zero E d u hu k r))
  exact sub_eq_zero.mp (h0 (u₁ - u₂) (by rw [map_sub, hu, sub_self]))

private lemma genEMLoopRetract_fundClass (g : ℕ → ℕ) (d : ℕ) (i0 : Fin (g d)) (r : ℕ) :
    reducedCohomologyMap (genEMLoopRetract g r) (genEMLoopRetract_base g r) (d + r) ((genEMFundClass g d i0).1 r) =
      loopCohomologyMap (genEMSpace g (r + 1)) (genEMSpaceBase g (r + 1)) (d + r)
        (gradCast (show d + (r + 1) = d + r + 1 by omega) ((genEMFundClass g d i0).1 (r + 1))) := by
  have hp : ∀ n : ℕ, (genEMSpaceProj g n d i0).app (op ⦋0⦌) (genEMSpaceBase g n) = simplicialEMBase (ZMod 2) (n + d) :=
    fun _ => rfl
  have hcz : ∀ m : ℕ, coneZeroSimp (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋m⦌)) = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋m + 1⦌) :=
    fun m => SSet.stdSimplex.ext _ _ fun a => Fin.cases rfl (fun _ => rfl) a
  have hgen : ∀ (k : ℕ) (hk : r + d = k) (hk1 : r + 1 + d = k + 1),
      reducedCohomologyMap (genEMLoopRetract g r) (genEMLoopRetract_base g r) k
        (gradCast hk (reducedCohomologyMap (genEMSpaceProj g r d i0) (hp r) (r + d) (emFundClassReduced (r + d)))) =
      loopCohomologyMap (genEMSpace g (r + 1)) (genEMSpaceBase g (r + 1)) k
        (gradCast hk1 (reducedCohomologyMap (genEMSpaceProj g (r + 1) d i0) (hp (r + 1)) (r + 1 + d)
          (emFundClassReduced (r + 1 + d)))) := by
    intro k hk; subst hk; intro hk1
    have hgc : ∀ {X : SSet.{0}} {x₀ : X _⦋0⦌} {a b : ℕ} (hab : a = b) (p : X ⟶ simplicialEM (ZMod 2) a)
        (hp0 : p.app (op ⦋0⦌) x₀ = simplicialEMBase (ZMod 2) a),
        gradCast hab (reducedCohomologyMap p hp0 a (emFundClassReduced a)) =
          reducedCohomologyMap (p ≫ castEMSimp' hab) ((congrArg ((castEMSimp' hab).app (op ⦋0⦌)) hp0).trans (castEMSimp'_base hab)) b
            (emFundClassReduced b) := by
      rintro X x₀ a _ rfl p hp0
      exact Submodule.Quotient.induction_on _ (emFundClassReduced a) fun _ => rfl
    rw [hgc (x₀ := genEMSpaceBase g (r + 1)) hk1 (genEMSpaceProj g (r + 1) d i0) (hp (r + 1))]
    dsimp only [gradCast]
    refine congrArg (reducedCohomologyMk (kanLoopSpace (genEMSpace g (r + 1)) (genEMSpaceBase g (r + 1))) _ (r + d))
      (Subtype.ext (funext fun σ => ?_))
    change ((castEMSimp' hk1).app (op ⦋r + d + 1⦌) (σ.1 d i0)).1 (coneZeroSimp (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋r + d⦌))) =
      ((castEMSimp' hk1).app (op ⦋r + d + 1⦌) (σ.1 d i0)).1 (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋r + d + 1⦌))
    rw [hcz (r + d)]
  have h1 := hgen (d + r) (add_comm r d) (by omega : r + 1 + d = d + r + 1)
  have h2 : gradCast (show d + (r + 1) = d + r + 1 by omega) ((genEMFundClass g d i0).1 (r + 1)) =
      gradCast (show r + 1 + d = d + r + 1 by omega)
        (reducedCohomologyMap (genEMSpaceProj g (r + 1) d i0) (hp (r + 1)) (r + 1 + d) (emFundClassReduced (r + 1 + d))) :=
    gradCast_trans (add_comm (r + 1) d) (by omega) _
  exact h1.trans (congrArg (loopCohomologyMap (genEMSpace g (r + 1)) (genEMSpaceBase g (r + 1)) (d + r)) h2.symm)

private lemma omegaSpectrumIncl_coh_surjective (E : KanSpectrum) (hInj : HasInjectiveStructMaps E) (d : ℕ) :
    Function.Surjective ((kanSpectrumMod2CohomologyMap (omegaSpectrumIncl E)).toFun d) := by
    let ι := omegaSpectrumIncl E; intro c
    let g : ℕ → ℕ := fun k => if k = d then 1 else 0
    have hgd : 0 < g d := by simp [g]
    let i0 : Fin (g d) := ⟨0, hgd⟩
    let φ : AHom (freeAFType g) (kanSpectrumMod2Cohomology E) :=
      (freeAFTypeHomEquiv g (kanSpectrumMod2Cohomology E)).symm fun k _ => if hk : k = d then hk ▸ c else 0
    let f : KanSpectrumMap E (genEMKanSpectrum g) := genEMRepresentMap E hInj g φ; have hf := genEM_representability E hInj g φ
    let fund : (kanSpectrumMod2Cohomology (genEMKanSpectrum g)).carrier d := genEMFundClass g d i0
    let uK : (kanSpectrumMod2Cohomology (omegaSpectrum (genEMKanSpectrum g))).carrier d :=
      Subtype.mk (fun r => reducedCohomologyMap (genEMOmegaRetract g r) (genEMOmegaRetract_base g r) (d + r) (fund.1 r)) (fun r => by
        have hgc_map : ∀ {X Y : SSet.{0}} (p : X ⟶ Y) {x₀ y₀} (hp : p.app (op ⦋0⦌) x₀ = y₀) {a b : ℕ} (hab : a = b)
            (x : ReducedCohomology Y y₀ a),
            reducedCohomologyMap p hp b (gradCast hab x) = gradCast hab (reducedCohomologyMap p hp a x) := by rintro _ _ _ _ _ _ _ _ rfl _; rfl
        change reducedCohomologyMap (omegaStructMap (genEMKanSpectrum g) r) ((omegaSpectrum (genEMKanSpectrum g)).structMap_base r) (d + r)
          (loopCohomologyMap (omegaSpace (genEMKanSpectrum g) (r + 1)) (omegaBase (genEMKanSpectrum g) (r + 1)) (d + r)
            (gradCast (show d + (r + 1) = d + r + 1 by omega)
              (reducedCohomologyMap (genEMOmegaRetract g (r + 1)) (genEMOmegaRetract_base g (r + 1)) (d + (r + 1)) (fund.1 (r + 1))))) =
          reducedCohomologyMap (genEMOmegaRetract g r) (genEMOmegaRetract_base g r) (d + r) (fund.1 r)
        rw [← hgc_map (genEMOmegaRetract g (r + 1)) (genEMOmegaRetract_base g (r + 1)) (show d + (r + 1) = d + r + 1 by omega) (fund.1 (r + 1)),
          loopCohomologyMap_natural]
        refine (reducedCohomologyMap_comp_apply (omegaStructMap (genEMKanSpectrum g) r)
          (kanLoopMap (genEMOmegaRetract g (r + 1)) (genEMOmegaRetract_base g (r + 1)))
          ((omegaSpectrum (genEMKanSpectrum g)).structMap_base r) _ (d + r) _).symm.trans ?_
        rw [← genEMLoopRetract_fundClass g d i0 r]
        refine (reducedCohomologyMap_comp_apply
          (omegaStructMap (genEMKanSpectrum g) r ≫ kanLoopMap (genEMOmegaRetract g (r + 1)) (genEMOmegaRetract_base g (r + 1)))
          (genEMLoopRetract g r) _ (genEMLoopRetract_base g r) (d + r) (fund.1 r)).symm.trans ?_
        have hst := (Category.assoc (omegaStructMap (genEMKanSpectrum g) r)
          (kanLoopMap (genEMOmegaRetract g (r + 1)) (genEMOmegaRetract_base g (r + 1))) (genEMLoopRetract g r)).trans
          (genEMOmegaRetract_struct g r)
        exact Submodule.Quotient.induction_on _ (fund.1 r) fun α =>
          congrArg (reducedCohomologyMk _ _ (d + r)) (Subtype.ext (funext fun σ =>
            congrArg α.1 (ConcreteCategory.congr_hom (NatTrans.congr_app hst (op ⦋d + r⦌)) σ))))
    refine Exists.intro ((kanSpectrumMod2CohomologyMap (omegaSpectrumMap f)).toFun d uK) ?_
    have hcomp_coh : ∀ {A B C : KanSpectrum} (f₁ : KanSpectrumMap B C) (f₂ : KanSpectrumMap A B)
        (w : (kanSpectrumMod2Cohomology C).carrier d),
        (kanSpectrumMod2CohomologyMap (KanSpectrumMap.comp f₁ f₂)).toFun d w =
          (kanSpectrumMod2CohomologyMap f₂).toFun d ((kanSpectrumMod2CohomologyMap f₁).toFun d w) :=
      fun f₁ f₂ w => Subtype.ext (funext fun r =>
        reducedCohomologyMap_comp_apply (f₂.level r) (f₁.level r) (f₂.level_base r) (f₁.level_base r) (d + r) (w.1 r))
    have hnat : (kanSpectrumMod2CohomologyMap ι).toFun d ((kanSpectrumMod2CohomologyMap (omegaSpectrumMap f)).toFun d uK) =
        (kanSpectrumMod2CohomologyMap f).toFun d ((kanSpectrumMod2CohomologyMap (omegaSpectrumIncl (genEMKanSpectrum g))).toFun d uK) := by
      rw [← hcomp_coh, ← hcomp_coh, omegaSpectrumIncl_natural f]
    rw [hnat]
    have huK_res : (kanSpectrumMod2CohomologyMap (omegaSpectrumIncl (genEMKanSpectrum g))).toFun d uK = fund :=
      Subtype.ext (funext fun r => by
        change reducedCohomologyMap (seqColimIncl (fun k => (omegaStepPt (genEMKanSpectrum g) r k).hom) 0)
            (rfl : (seqColimIncl _ 0).app (op ⦋0⦌) (genEMSpaceBase g r) = _) (d + r)
          (reducedCohomologyMap (genEMOmegaRetract g r) (genEMOmegaRetract_base g r) (d + r) (fund.1 r)) = fund.1 r
        refine (reducedCohomologyMap_comp_apply (seqColimIncl (fun k => (omegaStepPt (genEMKanSpectrum g) r k).hom) 0)
          (genEMOmegaRetract g r) (rfl : (seqColimIncl _ 0).app (op ⦋0⦌) (genEMSpaceBase g r) = _)
          (genEMOmegaRetract_base g r) (d + r) (fund.1 r)).symm.trans ?_
        have hcomp_id : seqColimIncl (fun k => (omegaStepPt (genEMKanSpectrum g) r k).hom) 0 ≫ genEMOmegaRetract g r =
            𝟙 (genEMSpace g r) := seqColimIncl_desc (fun k => (omegaStepPt (genEMKanSpectrum g) r k).hom)
              (fun k => (iterGenEMRetract g k r).hom) (fun k => iterGenEMRetract_step g k r) 0
        have hmap_id : ∀ (p : genEMSpace g r ⟶ genEMSpace g r)
            (hp : p.app (op ⦋0⦌) (genEMSpaceBase g r) = genEMSpaceBase g r), p = 𝟙 _ →
            reducedCohomologyMap p hp (d + r) (fund.1 r) = fund.1 r := by
          rintro _ hp rfl; exact Submodule.Quotient.induction_on _ (fund.1 r) fun _ => rfl
        exact hmap_id _ _ hcomp_id)
    rw [huK_res]
    have hgen : (genEMFreeAFTypeEval g).toFun d (freeAFTypeGen g d i0) = fund :=
      congrFun (congrFun ((freeAFTypeHomEquiv g _).apply_symm_apply (genEMFundClass g)) d) i0
    have hfe := LinearMap.congr_fun (congrFun (congrArg AHom.toFun hf) d) (freeAFTypeGen g d i0)
    change (kanSpectrumMod2CohomologyMap f).toFun d ((genEMFreeAFTypeEval g).toFun d (freeAFTypeGen g d i0)) =
      φ.toFun d (freeAFTypeGen g d i0) at hfe
    rw [hgen] at hfe
    have hφ : φ.toFun d (freeAFTypeGen g d i0) = c := by
      have h1 := congrFun (congrFun ((freeAFTypeHomEquiv g (kanSpectrumMod2Cohomology E)).apply_symm_apply
        (fun k (_ : Fin (g k)) => if hk : k = d then hk ▸ c else 0)) d) i0
      change φ.toFun d (freeAFTypeGen g d i0) = if hk : d = d then hk ▸ c else 0 at h1
      simpa only [dite_true] using h1
    exact hfe.trans hφ

/-- Whenever `E` has injective structure maps, `omegaSpectrumIncl E` induces an isomorphism on
spectrum mod-2 cohomology `H^d(omegaSpectrum E; 𝔽₂) ≃ H^d(E; 𝔽₂)` for every `d : ℕ`. -/
theorem omegaSpectrumIncl_coh_bijective (E : KanSpectrum) (hInj : HasInjectiveStructMaps E) (d : ℕ) :
    Function.Bijective ((kanSpectrumMod2CohomologyMap (omegaSpectrumIncl E)).toFun d) :=
  ⟨omegaSpectrumIncl_coh_injective E hInj d, omegaSpectrumIncl_coh_surjective E hInj d⟩

/-! ### 3. Levelwise Homotopy Groups of `omegaSpectrum E` -/

private lemma kanPiMap_congr_hom' {X Y : SSet.{0}} [SSet.KanComplex X] [SSet.KanComplex Y]
    {f g : X ⟶ Y} (h : f = g) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌}
    (hf : f.app (op ⦋0⦌) x₀ = y₀) (hg : g.app (op ⦋0⦌) x₀ = y₀) (m : ℕ) (u : kanPi X x₀ m) :
    kanPiMap f hf m u = kanPiMap g hg m u := by subst h; rfl

/-- Levelwise `Ω`-spectrum isomorphism `π_m((omegaSpectrum E)_r) ≃ π_{m+1}((omegaSpectrum E)_{r+1})`. -/
def omegaSpectrum_structPiEquiv (E : KanSpectrum) (r m : ℕ) :
    kanPi ((omegaSpectrum E).space r) ((omegaSpectrum E).base r) m ≃
      kanPi ((omegaSpectrum E).space (r + 1)) ((omegaSpectrum E).base (r + 1)) (m + 1) :=
  let Q := omegaSpectrum E
  let iso : Q.space r ≅ kanLoopSpace (Q.space (r + 1)) (Q.base (r + 1)) :=
    NatIso.ofComponents (fun q => Equiv.toIso (Equiv.ofBijective ((Q.structMap r).app q) (omegaSpectrum_structMap_bijective E r q)))
      fun φ => by ext x; exact ConcreteCategory.congr_hom ((Q.structMap r).naturality φ) x
  have hinv_b : iso.inv.app (op ⦋0⦌) (kanLoopBase (Q.space (r + 1)) (Q.base (r + 1))) = Q.base r := by
    apply (omegaSpectrum_structMap_bijective E r (op ⦋0⦌)).1
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app iso.inv_hom_id (op ⦋0⦌)) _).trans (Q.structMap_base r).symm
  (Equiv.ofBijective (kanPiMap (Q.structMap r) (Q.structMap_base r) m)
    ⟨fun a b h => by
      have h1 : ∀ u, kanPiMap iso.inv hinv_b m (kanPiMap (Q.structMap r) (Q.structMap_base r) m u) = u := fun u => by
        rw [← kanPiMap_comp]; exact (kanPiMap_congr_hom' iso.hom_inv_id _ rfl m u).trans (kanPiMap_id (Q.base r) m u)
      rw [← h1 a, ← h1 b, h],
     fun b => ⟨kanPiMap iso.inv hinv_b m b, by
      rw [← kanPiMap_comp]; exact (kanPiMap_congr_hom' iso.inv_hom_id _ rfl m b).trans (kanPiMap_id _ m b)⟩⟩).trans
    (kanLoopPiEquiv (Q.space (r + 1)) (Q.base (r + 1)) m)

/-- Multiplicative isomorphism `π_{m+1}((omegaSpectrum E)_r) ≃* π_{m+2}((omegaSpectrum E)_{r+1})`. -/
def omegaSpectrum_structPiMulEquiv (E : KanSpectrum) (r m : ℕ) :
    kanPi ((omegaSpectrum E).space r) ((omegaSpectrum E).base r) (m + 1) ≃*
      kanPi ((omegaSpectrum E).space (r + 1)) ((omegaSpectrum E).base (r + 1)) (m + 2) :=
  { omegaSpectrum_structPiEquiv E r (m + 1) with
    map_mul' := fun a b => by
      change kanLoopPiMulEquiv _ _ m (kanPiMonoidHom _ _ m (a * b)) = _
      rw [map_mul, map_mul]; rfl }

private def omegaShiftPiEquiv (E : KanSpectrum) (r m j : ℕ) :
    kanPi ((omegaSpectrum E).space r) ((omegaSpectrum E).base r) m ≃
      kanPi ((omegaSpectrum E).space (r + j)) ((omegaSpectrum E).base (r + j)) (m + j) :=
  match j with
  | 0 => Equiv.refl _
  | j + 1 => (omegaShiftPiEquiv E r m j).trans (omegaSpectrum_structPiEquiv E (r + j) (m + j))

private def omegaShiftPiMulEquiv (E : KanSpectrum) (r m j : ℕ) :
    kanPi ((omegaSpectrum E).space r) ((omegaSpectrum E).base r) (m + 1) ≃*
      kanPi ((omegaSpectrum E).space (r + j)) ((omegaSpectrum E).base (r + j)) (m + j + 1) :=
  match j with
  | 0 => MulEquiv.refl _
  | j + 1 => (omegaShiftPiMulEquiv E r m j).trans (omegaSpectrum_structPiMulEquiv E (r + j) (m + j))

private def kanPiEquivCongr (E : KanSpectrum) {n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂) :
    kanPi (E.space n₁) (E.base n₁) m₁ ≃ kanPi (E.space n₂) (E.base n₂) m₂ := by subst hn; subst hm; exact Equiv.refl _
private def kanPiMulEquivCongr (E : KanSpectrum) {n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂) :
    kanPi (E.space n₁) (E.base n₁) (m₁ + 1) ≃* kanPi (E.space n₂) (E.base n₂) (m₂ + 1) := by subst hn; subst hm; exact MulEquiv.refl _

private def omegaLevelToStableEquiv (E : KanSpectrum) (k : ℤ) (s : ℕ) :
    kanLevelGroup (omegaSpectrum E) k s ≃+ kanStableHomotopyGroup (omegaSpectrum E) k :=
  AddEquiv.ofBijective (KanSeqColimit.of (kanStepHom (omegaSpectrum E) k) s)
    (by
      have hbij : ∀ t, Function.Bijective (kanStepHom (omegaSpectrum E) k t) := fun t =>
        (omegaSpectrum_structPiMulEquiv E (kanStableShift k + t) (kanStableDeg k - 2 + t + 1)).bijective
      have hiter : ∀ {a b : ℕ} (h : a ≤ b), Function.Bijective (iterStepTo (kanStepHom (omegaSpectrum E) k) h) := fun {a b} h =>
        Nat.le_induction
          (by have : iterStepTo (kanStepHom (omegaSpectrum E) k) (le_refl a) = AddMonoidHom.id _ :=
                AddMonoidHom.ext fun x => iterStepTo_refl (kanStepHom (omegaSpectrum E) k) a x
              rw [this]; exact Function.bijective_id)
          (fun t ht ih => by
            have : iterStepTo (kanStepHom (omegaSpectrum E) k) (Nat.le_succ_of_le ht) =
                (kanStepHom (omegaSpectrum E) k t).comp (iterStepTo (kanStepHom (omegaSpectrum E) k) ht) :=
              AddMonoidHom.ext fun x => iterStepTo_succ (kanStepHom (omegaSpectrum E) k) ht x
            rw [this]; exact (hbij t).comp ih) b h
      refine ⟨fun x y h => ?_, fun z => Quotient.inductionOn z fun ⟨t, a⟩ => ?_⟩
      · obtain ⟨M, h1, _, e⟩ := KanSeqColimit.mk_eq_iff.mp h; exact (hiter h1).1 e
      · obtain ⟨u, hu⟩ := (hiter (le_max_left s t)).2 (iterStepTo (kanStepHom (omegaSpectrum E) k) (le_max_right s t) a)
        exact ⟨u, KanSeqColimit.mk_eq_iff.mpr ⟨max s t, le_max_left s t, le_max_right s t, hu⟩⟩)

/-- For all `r, m : ℕ`, `π_m((omegaSpectrum E)_r) ≃ π_{m - r}^s(E)`. -/
def omegaSpectrum_pi_equiv (E : KanSpectrum) (r m : ℕ) :
    kanPi ((omegaSpectrum E).space r) ((omegaSpectrum E).base r) m ≃
      kanStableHomotopyGroup E ((m : ℤ) - (r : ℤ)) :=
  let k : ℤ := (m : ℤ) - (r : ℤ); let j : ℕ := kanStableShift k + 2; let s : ℕ := r + 2
  ((omegaShiftPiEquiv E r m j).trans ((kanPiEquivCongr (omegaSpectrum E) (by unfold s j; omega)
      (by unfold k j s kanStableDeg kanStableShift; omega)).trans Additive.ofMul)).trans
    ((omegaLevelToStableEquiv E k s).toEquiv.trans
      (AddEquiv.ofBijective ((omegaSpectrumIncl E).inducedHom k) (omegaSpectrumIncl_pi_bijective E k)).symm.toEquiv)

/-- For all `r, m : ℕ`, `π_{m+1}((omegaSpectrum E)_r) ≃* Multiplicative (π_{m + 1 - r}^s(E))`. -/
def omegaSpectrum_pi_mulEquiv (E : KanSpectrum) (r m : ℕ) :
    kanPi ((omegaSpectrum E).space r) ((omegaSpectrum E).base r) (m + 1) ≃*
      Multiplicative (kanStableHomotopyGroup E (((m + 1 : ℕ) : ℤ) - (r : ℤ))) :=
  let k : ℤ := ((m + 1 : ℕ) : ℤ) - (r : ℤ); let j : ℕ := kanStableShift k + 1; let s : ℕ := r + 1
  let e2 : kanPi ((omegaSpectrum E).space (kanStableShift k + s)) ((omegaSpectrum E).base (kanStableShift k + s))
        (kanStableDeg k - 2 + s + 2) ≃* Multiplicative (kanStableHomotopyGroup (omegaSpectrum E) k) :=
    (omegaLevelToStableEquiv E k s).toMultiplicative
  ((omegaShiftPiMulEquiv E r m j).trans (kanPiMulEquivCongr (omegaSpectrum E) (by unfold s j; omega)
      (by unfold k j s kanStableDeg kanStableShift; omega))).trans
    (e2.trans (AddEquiv.ofBijective ((omegaSpectrumIncl E).inducedHom k) (omegaSpectrumIncl_pi_bijective E k)).symm.toMultiplicative)

/-- Concrete sanity check: `omegaSpectrumIncl (emKanSpectrum (ZMod 2))` induces a bijection on
`H^0(-; 𝔽₂)` witnessing nontrivial `H^0` and path-connected level 1. -/
theorem omegaSpectrumCohomology_sanity :
    Nontrivial ((kanSpectrumMod2Cohomology (omegaSpectrum (emKanSpectrum (ZMod 2)))).carrier 0) ∧
    Subsingleton (kanPi ((omegaSpectrum (emKanSpectrum (ZMod 2))).space 1)
      ((omegaSpectrum (emKanSpectrum (ZMod 2))).base 1) 0) := by
  refine ⟨?_, ?_⟩
  · have hbij := omegaSpectrumIncl_coh_bijective (emKanSpectrum (ZMod 2))
      (fun n => emLoopMap_injective (ZMod 2) n) 0
    have hnt : Nontrivial ((kanSpectrumMod2Cohomology (emKanSpectrum (ZMod 2))).carrier 0) := by
      refine ⟨emSpectrumFundClass, 0, fun h => ?_⟩
      have h0 : emFundClassReduced 0 = 0 := congrFun (congrArg Subtype.val h) 0
      have h1 : emFundCocycleReduced 0 ∈ (⊥ : Submodule (ZMod 2) _) := (Submodule.Quotient.mk_eq_zero _).mp h0
      rw [Submodule.mem_bot] at h1
      have hval := congrFun (congrArg Subtype.val h1) ⟨fun _ => (1 : ZMod 2), funext fun _ => by
        change (∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • (1 : ZMod 2)) = 0; decide⟩
      exact one_ne_zero hval
    obtain ⟨x, y, hxy⟩ := hnt
    obtain ⟨u, hu⟩ := hbij.2 x; obtain ⟨v, hv⟩ := hbij.2 y
    exact ⟨u, v, fun h => hxy (hu.symm.trans ((congrArg _ h).trans hv))⟩
  · let e := omegaSpectrum_pi_equiv (emKanSpectrum (ZMod 2)) 1 0
    have hsub : Subsingleton (kanStableHomotopyGroup (emKanSpectrum (ZMod 2)) (((0 : ℕ) : ℤ) - ((1 : ℕ) : ℤ))) :=
      emKanSpectrum_pi_ne_zero (ZMod 2) (((0 : ℕ) : ℤ) - ((1 : ℕ) : ℤ)) (by decide)
    exact e.subsingleton_congr.mpr hsub

end CohomologyIsomorphism

end SymmetryPhysics.Topology.GeometricBordism.OmegaSpectrumCohomology
