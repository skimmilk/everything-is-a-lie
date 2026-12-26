/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SeqColimSSet
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.MonoKanSpectrum

/-!
# Simplicial `Ω`-Spectrification of Kan Spectra

Constructs `omegaSpectrum E` (`space r := colim_k Ω_L^k (E.space (r + k))`):
1. `omegaStage`, `omegaStepPt`, `omegaSpace`, `omegaSpectrum`, `omegaSpectrumMap`,
   `omegaSpectrumIncl`, with bijective structure maps (`omegaSpectrum_structMap_bijective`,
   `omegaSpectrum_hasInjectiveStructMaps`).
2. `omegaSpectrumIncl_pi_bijective`: `omegaSpectrumIncl E` induces bijections on all `π_k^s`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism
open SimplicialEM KanLoop KanHomotopy KanLoopPi KanSpectra KanSpectrumEM KanSpectrumGenEM
  MonoKanSpectrum SeqColimSSet
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.OmegaSpectrification

/-! ### 1. Pointed Simplicial Loop Iteration and `omegaSpectrum E` -/

section OmegaSpectrum

/-- Pointed simplicial set `(X, x₀)`. -/
structure PtSSet where
  obj : SSet.{0}
  pt : obj _⦋0⦌

/-- Left loop space on pointed simplicial sets. -/
abbrev ptLoop (P : PtSSet) : PtSSet := ⟨kanLoopSpace P.obj P.pt, kanLoopBase P.obj P.pt⟩

instance ptLoop_kanComplex (P : PtSSet) [SSet.KanComplex P.obj] : SSet.KanComplex (ptLoop P).obj :=
  kanLoopSpace_kanComplex P.obj P.pt

/-- Pointed morphism of simplicial sets. -/
@[ext]
structure PtMap (P Q : PtSSet) where
  hom : P.obj ⟶ Q.obj
  pt_eq : hom.app (op ⦋0⦌) P.pt = Q.pt

/-- Functorial left loop map on pointed simplicial sets. -/
def ptLoopMap {P Q : PtSSet} (f : PtMap P Q) : PtMap (ptLoop P) (ptLoop Q) where
  hom := kanLoopMap f.hom f.pt_eq
  pt_eq := Subtype.ext (by
    change f.hom.app (op ⦋1⦌) (constSimplex P.obj P.pt ⦋1⦌) = constSimplex Q.obj Q.pt ⦋1⦌
    exact (ConcreteCategory.congr_hom (f.hom.naturality (toZero ⦋1⦌).op) P.pt).trans
      (congrArg (Q.obj.map (toZero ⦋1⦌).op) f.pt_eq))

lemma ptLoopMap_injective {P Q : PtSSet} (f : PtMap P Q)
    (hf : ∀ q, Function.Injective (f.hom.app q)) (q : SimplexCategoryᵒᵖ) :
    Function.Injective ((ptLoopMap f).hom.app q) := fun _ _ h => Subtype.ext (hf _ (congrArg Subtype.val h))

private lemma ptLoopMap_eq_of_hom {P Q : PtSSet} {f g : PtMap P Q} (h : f.hom = g.hom) :
    (ptLoopMap f).hom = (ptLoopMap g).hom := by cases f; cases g; cases h; rfl

/-- Cast pointed map along an equality of pointed simplicial sets. -/
def ptCast {P Q : PtSSet} (h : P = Q) : PtMap P Q := ⟨h ▸ 𝟙 P.obj, by subst h; rfl⟩

lemma ptCast_injective {P Q : PtSSet} (h : P = Q) (q : SimplexCategoryᵒᵖ) :
    Function.Injective ((ptCast h).hom.app q) := by subst h; exact Function.injective_id

/-- `k`-fold iterated left loop space `Ω_L^k P`. -/
def iterLoop (k : ℕ) (P : PtSSet) : PtSSet :=
  match k with
  | 0 => P
  | k + 1 => ptLoop (iterLoop k P)

/-- `k`-fold iterated left loop map `Ω_L^k f`. -/
def iterLoopMap (k : ℕ) {P Q : PtSSet} (f : PtMap P Q) : PtMap (iterLoop k P) (iterLoop k Q) :=
  match k with
  | 0 => f
  | k + 1 => ptLoopMap (iterLoopMap k f)

lemma iterLoopMap_comp (k : ℕ) {P Q R : PtSSet} (f : PtMap P Q) (g : PtMap Q R) :
    (iterLoopMap k ⟨f.hom ≫ g.hom, (congrArg (g.hom.app (op ⦋0⦌)) f.pt_eq).trans g.pt_eq⟩).hom =
      (iterLoopMap k f).hom ≫ (iterLoopMap k g).hom := by
  induction k with
  | zero => rfl
  | succ k ih => ext q σ; apply Subtype.ext; change (iterLoopMap k ⟨f.hom ≫ g.hom, _⟩).hom.app _ σ.1 = _; rw [ih]; rfl

lemma iterLoopMap_injective (k : ℕ) {P Q : PtSSet} (f : PtMap P Q)
    (hf : ∀ q, Function.Injective (f.hom.app q)) (q : SimplexCategoryᵒᵖ) :
    Function.Injective ((iterLoopMap k f).hom.app q) := by
  induction k generalizing q with
  | zero => exact hf q
  | succ k ih => exact ptLoopMap_injective _ ih q

instance iterLoop_kanComplex (k : ℕ) (P : PtSSet) [SSet.KanComplex P.obj] :
    SSet.KanComplex (iterLoop k P).obj := by
  induction k with
  | zero => assumption
  | succ k ih => exact kanLoopSpace_kanComplex _ _

lemma iterLoop_ptLoop (k : ℕ) (P : PtSSet) : iterLoop k (ptLoop P) = iterLoop (k + 1) P := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg ptLoop ih

private lemma ptCast_ptLoopMap {P Q : PtSSet} (h : P = Q) :
    (ptCast (congrArg ptLoop h)).hom = (ptLoopMap (ptCast h)).hom := by subst h; ext q σ; rfl

lemma iterLoopMap_ptLoop (k : ℕ) {P Q : PtSSet} (f : PtMap P Q) :
    (iterLoopMap k (ptLoopMap f)).hom ≫ (ptCast (iterLoop_ptLoop k Q)).hom =
      (ptCast (iterLoop_ptLoop k P)).hom ≫ (iterLoopMap (k + 1) f).hom := by
  induction k with
  | zero => ext q σ; rfl
  | succ k ih =>
    change (ptLoopMap (iterLoopMap k (ptLoopMap f))).hom ≫ (ptCast (congrArg ptLoop (iterLoop_ptLoop k Q))).hom =
      (ptCast (congrArg ptLoop (iterLoop_ptLoop k P))).hom ≫ (ptLoopMap (iterLoopMap (k + 1) f)).hom
    rw [ptCast_ptLoopMap, ptCast_ptLoopMap]; ext q σ; apply Subtype.ext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app ih (op (shiftObj q.unop))) σ.1

/-- The `k`-th stage `Ω_L^k (E.space (r + k))` at level `r`. -/
abbrev omegaStage (E : KanSpectrum) (r k : ℕ) : PtSSet :=
  iterLoop k ⟨E.space (r + k), E.base (r + k)⟩

instance omegaStage_kanComplex (E : KanSpectrum) (r k : ℕ) :
    SSet.KanComplex (omegaStage E r k).obj :=
  iterLoop_kanComplex k ⟨E.space (r + k), E.base (r + k)⟩

/-- Transition pointed map `omegaStage E r k ⟶ omegaStage E r (k + 1)`. -/
def omegaStepPt (E : KanSpectrum) (r k : ℕ) : PtMap (omegaStage E r k) (omegaStage E r (k + 1)) :=
  let s : PtMap ⟨E.space (r + k), E.base (r + k)⟩ (ptLoop ⟨E.space (r + k + 1), E.base (r + k + 1)⟩) :=
    ⟨E.structMap (r + k), E.structMap_base (r + k)⟩
  ⟨(iterLoopMap k s).hom ≫ (ptCast (iterLoop_ptLoop k ⟨E.space (r + k + 1), E.base (r + k + 1)⟩)).hom,
   (congrArg ((ptCast _).hom.app (op ⦋0⦌)) (iterLoopMap k s).pt_eq).trans (ptCast _).pt_eq⟩

/-- Stage shift equality `omegaStage E r (k + 1) = ptLoop (omegaStage E (r + 1) k)`. -/
lemma omegaStageShiftEq (E : KanSpectrum) (r k : ℕ) :
    omegaStage E r (k + 1) = ptLoop (omegaStage E (r + 1) k) := by
  change ptLoop (iterLoop k ⟨E.space (r + (k + 1)), E.base (r + (k + 1))⟩) =
    ptLoop (iterLoop k ⟨E.space ((r + 1) + k), E.base ((r + 1) + k)⟩)
  rw [show r + (k + 1) = (r + 1) + k by omega]

lemma omegaStepPt_shift (E : KanSpectrum) (r k : ℕ) :
    (omegaStepPt E r (k + 1)).hom ≫ (ptCast (omegaStageShiftEq E r (k + 1))).hom =
      (ptCast (omegaStageShiftEq E r k)).hom ≫ (ptLoopMap (omegaStepPt E (r + 1) k)).hom := by
  have hgen : ∀ (a b : ℕ) (h : a = b) (X : ℕ → PtSSet) (g : ∀ m, PtMap (X m) (ptLoop (X (m + 1)))),
      (iterLoopMap (k + 1) (g a)).hom ≫
        (ptCast (show iterLoop (k + 1) (ptLoop (X (a + 1))) = ptLoop (iterLoop (k + 1) (X (b + 1))) by
          subst h; exact congrArg ptLoop (iterLoop_ptLoop k (X (a + 1))))).hom =
      (ptCast (show iterLoop (k + 1) (X a) = ptLoop (iterLoop k (X b)) by subst h; rfl)).hom ≫
        (ptLoopMap ⟨(iterLoopMap k (g b)).hom ≫ (ptCast (iterLoop_ptLoop k (X (b + 1)))).hom,
          (congrArg ((ptCast _).hom.app (op ⦋0⦌)) (iterLoopMap k (g b)).pt_eq).trans (ptCast _).pt_eq⟩).hom := by
    rintro a _ rfl X g
    change (ptLoopMap (iterLoopMap k (g a))).hom ≫ (ptCast (congrArg ptLoop (iterLoop_ptLoop k (X (a + 1))))).hom = _
    rw [ptCast_ptLoopMap]; ext q σ; rfl
  have h1 := hgen (r + (k + 1)) ((r + 1) + k) (by omega)
    (fun m => ⟨E.space m, E.base m⟩) (fun m => ⟨E.structMap m, E.structMap_base m⟩)
  have hc : ∀ {A B C : PtSSet} (h1 : A = B) (h2 : B = C),
      (ptCast h1).hom ≫ (ptCast h2).hom = (ptCast (h1.trans h2)).hom := by rintro _ _ _ rfl rfl; exact Category.id_comp _
  dsimp only [omegaStepPt]
  rw [Category.assoc, hc]
  exact h1

/-- The `r`-th space of `omegaSpectrum E`: `colim_k Ω_L^k (E.space (r + k))`. -/
abbrev omegaSpace (E : KanSpectrum) (r : ℕ) : SSet.{0} :=
  seqColimSSet (fun k => (omegaStepPt E r k).hom)

/-- Basepoint of `omegaSpace E r`. -/
abbrev omegaBase (E : KanSpectrum) (r : ℕ) : (omegaSpace E r) _⦋0⦌ :=
  (seqColimIncl (fun k => (omegaStepPt E r k).hom) 0).app (op ⦋0⦌) (E.base r)

lemma omegaBase_eq (E : KanSpectrum) (r k : ℕ) :
    (seqColimIncl (fun j => (omegaStepPt E r j).hom) k).app (op ⦋0⦌) (omegaStage E r k).pt = omegaBase E r :=
  seqColimIncl_base (fun j => (omegaStepPt E r j).hom) (fun j => (omegaStage E r j).pt)
    (fun j => (omegaStepPt E r j).pt_eq) k

/-- Structure map `omegaSpace E r ⟶ Ω_L (omegaSpace E (r + 1))`. -/
def omegaStructMap (E : KanSpectrum) (r : ℕ) :
    omegaSpace E r ⟶ kanLoopSpace (omegaSpace E (r + 1)) (omegaBase E (r + 1)) :=
  seqColimDesc (fun k => (omegaStepPt E r k).hom)
    (fun k => (omegaStepPt E r k).hom ≫ (ptCast (omegaStageShiftEq E r k)).hom ≫
      kanLoopMap (seqColimIncl (fun j => (omegaStepPt E (r + 1) j).hom) k) (omegaBase_eq E (r + 1) k))
    fun k => by
      rw [← Category.assoc (omegaStepPt E r (k + 1)).hom, omegaStepPt_shift E r k, Category.assoc]
      congr 1; congr 1; ext q σ; apply Subtype.ext
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (seqColimIncl_step (fun j => (omegaStepPt E (r + 1) j).hom) k) (op (shiftObj q.unop))) σ.1

/-- Simplicial `Ω`-spectrification `omegaSpectrum E` of any `KanSpectrum E`. -/
def omegaSpectrum (E : KanSpectrum) : KanSpectrum where
  space r := omegaSpace E r
  kan r := seqColimSSet_kanComplex (fun k => (omegaStepPt E r k).hom)
  base r := omegaBase E r
  structMap r := omegaStructMap E r
  structMap_base r := by
    apply Subtype.ext
    change (seqColimIncl (fun j => (omegaStepPt E (r + 1) j).hom) 0).app (op ⦋1⦌)
      (((ptCast (omegaStageShiftEq E r 0)).hom.app (op ⦋0⦌)
        ((omegaStepPt E r 0).hom.app (op ⦋0⦌) (omegaStage E r 0).pt)).1) =
      constSimplex (omegaSpace E (r + 1)) (omegaBase E (r + 1)) ⦋1⦌
    rw [(omegaStepPt E r 0).pt_eq, (ptCast (omegaStageShiftEq E r 0)).pt_eq]
    exact ConcreteCategory.congr_hom ((seqColimIncl (fun j => (omegaStepPt E (r + 1) j).hom) 0).naturality (toZero ⦋1⦌).op) (E.base (r + 1))

/-- Every structure map `(omegaSpectrum E).structMap r` is a levelwise bijection of simplicial sets. -/
theorem omegaSpectrum_structMap_bijective (E : KanSpectrum) (r : ℕ) (q : SimplexCategoryᵒᵖ) :
    Function.Bijective (((omegaSpectrum E).structMap r).app q) := by
  let τr := fun k => (omegaStepPt E r k).hom
  let τs := fun k => (omegaStepPt E (r + 1) k).hom
  have hshift_iter : ∀ {m n : ℕ} (h : m ≤ n),
      iterTrans τr (Nat.add_le_add_right h 1) ≫ (ptCast (omegaStageShiftEq E r n)).hom =
        (ptCast (omegaStageShiftEq E r m)).hom ≫
          (ptLoopMap ⟨iterTrans τs h, iterTrans_base τs (fun j => (omegaStage E (r + 1) j).pt)
            (fun j => (omegaStepPt E (r + 1) j).pt_eq) h⟩).hom := by
    intro m n h
    refine Nat.le_induction (by
      rw [iterTrans_refl, Category.id_comp]
      have h1 : (ptLoopMap ⟨iterTrans τs (le_refl m), iterTrans_base τs (fun j => (omegaStage E (r + 1) j).pt)
          (fun j => (omegaStepPt E (r + 1) j).pt_eq) (le_refl m)⟩).hom = (ptLoopMap ⟨𝟙 _, rfl⟩).hom :=
        ptLoopMap_eq_of_hom (iterTrans_refl τs m)
      rw [h1]; ext p σ; rfl) (fun j hj ih => ?_) n h
    rw [iterTrans_succ τr (Nat.add_le_add_right hj 1), Category.assoc, omegaStepPt_shift E r j, ← Category.assoc, ih, Category.assoc]
    congr 1
    have h2 : (ptLoopMap ⟨iterTrans τs (Nat.le_succ_of_le hj), iterTrans_base τs (fun j => (omegaStage E (r + 1) j).pt)
        (fun j => (omegaStepPt E (r + 1) j).pt_eq) (Nat.le_succ_of_le hj)⟩).hom =
        (ptLoopMap ⟨iterTrans τs hj ≫ τs j, by
          exact (congrArg ((τs j).app (op ⦋0⦌)) (iterTrans_base τs (fun j => (omegaStage E (r + 1) j).pt)
            (fun j => (omegaStepPt E (r + 1) j).pt_eq) hj)).trans (omegaStepPt E (r + 1) j).pt_eq⟩).hom :=
      ptLoopMap_eq_of_hom (iterTrans_succ τs hj)
    rw [h2]; ext p σ; rfl
  constructor
  · intro u₁ u₂ hu
    refine Quotient.inductionOn₂ u₁ u₂ (fun ⟨k₁, x₁⟩ ⟨k₂, x₂⟩ hu => ?_) hu
    obtain ⟨M, h1, h2, e⟩ := (seqColimIncl_eq_iff τs).mp (congrArg Subtype.val hu)
    refine Quotient.sound ⟨M + 1, le_trans (Nat.le_succ k₁) (Nat.add_le_add_right h1 1),
      le_trans (Nat.le_succ k₂) (Nat.add_le_add_right h2 1), ?_⟩
    have hstep1 : ∀ {k : ℕ} (hk : k ≤ M) (x : (omegaStage E r k).obj.obj q),
        (iterTrans τr (le_trans (Nat.le_succ k) (Nat.add_le_add_right hk 1))).app q x =
          (iterTrans τr (Nat.add_le_add_right hk 1)).app q ((τr k).app q x) := fun {k} hk x => by
      have ht : τr k = iterTrans τr (Nat.le_succ k) := by rw [iterTrans_succ τr (le_refl k), iterTrans_refl, Category.id_comp]
      rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, ht, iterTrans_trans]
    rw [hstep1 h1 x₁, hstep1 h2 x₂]
    apply ptCast_injective (omegaStageShiftEq E r M) q; apply Subtype.ext
    have hL := ConcreteCategory.congr_hom (NatTrans.congr_app (hshift_iter h1) q) ((τr k₁).app q x₁)
    have hR := ConcreteCategory.congr_hom (NatTrans.congr_app (hshift_iter h2) q) ((τr k₂).app q x₂)
    exact (congrArg Subtype.val hL).trans (e.trans (congrArg Subtype.val hR).symm)
  · intro ⟨v, hv0, hf0⟩
    obtain ⟨⟨k₀, σ₀⟩, hσ₀⟩ := Quotient.exists_rep v
    have hv0' : (seqColimIncl τs k₀).app (op ⦋0⦌) (vertexZero σ₀) =
        (seqColimIncl τs k₀).app (op ⦋0⦌) (omegaStage E (r + 1) k₀).pt := by
      have hn : (seqColimIncl τs k₀).app (op ⦋0⦌) (vertexZero σ₀) = vertexZero ((seqColimIncl τs k₀).app (op (shiftObj q.unop)) σ₀) :=
        ConcreteCategory.congr_hom ((seqColimIncl τs k₀).naturality (fromZero q.unop).op) σ₀
      exact (hn.trans (congrArg vertexZero hσ₀)).trans (hv0.trans (omegaBase_eq E (r + 1) k₀).symm)
    obtain ⟨k₁, h01, h01', ev⟩ := (seqColimIncl_eq_iff τs).mp hv0'
    let σ₁ := (iterTrans τs h01).app (op (shiftObj q.unop)) σ₀
    have hσ₁_v : vertexZero σ₁ = (omegaStage E (r + 1) k₁).pt :=
      (ConcreteCategory.congr_hom ((iterTrans τs h01).naturality (fromZero q.unop).op) σ₀).symm.trans
        (ev.trans (iterTrans_base τs (fun j => (omegaStage E (r + 1) j).pt) (fun j => (omegaStepPt E (r + 1) j).pt_eq) h01'))
    have hf0' : (seqColimIncl τs k₁).app q (faceZero σ₁) =
        (seqColimIncl τs k₁).app q (constSimplex (omegaStage E (r + 1) k₁).obj (omegaStage E (r + 1) k₁).pt q.unop) := by
      have hL : (seqColimIncl τs k₁).app q (faceZero σ₁) = faceZero v := by
        rw [← hσ₀]
        refine (ConcreteCategory.congr_hom ((seqColimIncl τs k₁).naturality (SimplexCategory.δ 0).op) σ₁).trans ?_
        exact congrArg faceZero (ConcreteCategory.congr_hom (NatTrans.congr_app (seqColimIncl_iterTrans τs h01) _) σ₀)
      have hR : (seqColimIncl τs k₁).app q (constSimplex (omegaStage E (r + 1) k₁).obj (omegaStage E (r + 1) k₁).pt q.unop) =
          constSimplex (omegaSpace E (r + 1)) (omegaBase E (r + 1)) q.unop := by
        rw [← omegaBase_eq E (r + 1) k₁]; exact ConcreteCategory.congr_hom ((seqColimIncl τs k₁).naturality (toZero q.unop).op) _
      exact hL.trans (hf0.trans hR.symm)
    obtain ⟨k₂, h12, h12', ef⟩ := (seqColimIncl_eq_iff τs).mp hf0'
    let σ₂ := (iterTrans τs h12).app (op (shiftObj q.unop)) σ₁
    have hpt12 := iterTrans_base τs (fun j => (omegaStage E (r + 1) j).pt) (fun j => (omegaStepPt E (r + 1) j).pt_eq) h12'
    have hσ₂_v : vertexZero σ₂ = (omegaStage E (r + 1) k₂).pt :=
      (ConcreteCategory.congr_hom ((iterTrans τs h12).naturality (fromZero q.unop).op) σ₁).symm.trans
        ((congrArg ((iterTrans τs h12).app (op ⦋0⦌)) hσ₁_v).trans
          (iterTrans_base τs (fun j => (omegaStage E (r + 1) j).pt) (fun j => (omegaStepPt E (r + 1) j).pt_eq) h12))
    have hσ₂_f : faceZero σ₂ = constSimplex (omegaStage E (r + 1) k₂).obj (omegaStage E (r + 1) k₂).pt q.unop :=
      (ConcreteCategory.congr_hom ((iterTrans τs h12).naturality (SimplexCategory.δ 0).op) σ₁).symm.trans
        (ef.trans ((ConcreteCategory.congr_hom ((iterTrans τs h12').naturality (toZero q.unop).op) _).trans
          (congrArg ((omegaStage E (r + 1) k₂).obj.map (toZero q.unop).op) hpt12)))
    let w : (omegaStage E r (k₂ + 1)).obj.obj q := (ptCast (omegaStageShiftEq E r k₂).symm).hom.app q ⟨σ₂, hσ₂_v, hσ₂_f⟩
    refine ⟨(seqColimIncl τr (k₂ + 1)).app q w, Subtype.ext ?_⟩
    change (seqColimIncl τs (k₂ + 1)).app (op (shiftObj q.unop))
      (((ptCast (omegaStageShiftEq E r (k₂ + 1))).hom.app q ((τr (k₂ + 1)).app q w)).1) = v
    have hsh := ConcreteCategory.congr_hom (NatTrans.congr_app (omegaStepPt_shift E r k₂) q) w
    change (ptCast (omegaStageShiftEq E r (k₂ + 1))).hom.app q ((τr (k₂ + 1)).app q w) =
      (ptLoopMap (omegaStepPt E (r + 1) k₂)).hom.app q ((ptCast (omegaStageShiftEq E r k₂)).hom.app q w) at hsh
    rw [congrArg Subtype.val hsh]
    have hcast : (ptCast (omegaStageShiftEq E r k₂)).hom.app q w = ⟨σ₂, hσ₂_v, hσ₂_f⟩ := by
      have hc : ∀ {A B : PtSSet} (h : A = B) (z : B.obj.obj q), (ptCast h).hom.app q ((ptCast h.symm).hom.app q z) = z := by
        rintro _ _ rfl _; rfl
      exact hc (omegaStageShiftEq E r k₂) ⟨σ₂, hσ₂_v, hσ₂_f⟩
    rw [hcast]
    change (τs k₂ ≫ seqColimIncl τs (k₂ + 1)).app _ σ₂ = v
    rw [seqColimIncl_step]
    change (iterTrans τs h01 ≫ iterTrans τs h12 ≫ seqColimIncl τs k₂).app _ σ₀ = v
    rw [seqColimIncl_iterTrans, seqColimIncl_iterTrans]; exact hσ₀

lemma omegaSpectrum_hasInjectiveStructMaps (E : KanSpectrum) :
    HasInjectiveStructMaps (omegaSpectrum E) := fun r q => (omegaSpectrum_structMap_bijective E r q).1

/-- Canonical inclusion `E ⟶ omegaSpectrum E` (`k = 0` stage). -/
def omegaSpectrumIncl (E : KanSpectrum) : KanSpectrumMap E (omegaSpectrum E) where
  level r := seqColimIncl (fun k => (omegaStepPt E r k).hom) 0
  level_base _ := rfl
  comm r := by
    ext q x; apply Subtype.ext
    have hc : (ptCast (omegaStageShiftEq E r 0)).hom.app q ((omegaStepPt E r 0).hom.app q x) = (E.structMap r).app q x := by
      have hself : ∀ {A : PtSSet} (h : A = A) (z : A.obj.obj q), (ptCast h).hom.app q z = z := fun h z => by cases h; rfl
      exact (hself (omegaStageShiftEq E r 0) ((omegaStepPt E r 0).hom.app q x)).trans
        (hself (iterLoop_ptLoop 0 ⟨E.space (r + 1), E.base (r + 1)⟩) ((E.structMap r).app q x))
    exact (congrArg (fun z => (seqColimIncl (fun k => (omegaStepPt E (r + 1) k).hom) 0).app (op (shiftObj q.unop)) z.1) hc).symm

private lemma omegaStepPt_natural {E F : KanSpectrum} (f : KanSpectrumMap E F) (r k : ℕ) :
    (omegaStepPt E r k).hom ≫ (iterLoopMap (k + 1) (⟨f.level (r + (k + 1)), f.level_base (r + (k + 1))⟩ :
        PtMap ⟨E.space (r + (k + 1)), E.base (r + (k + 1))⟩ ⟨F.space (r + (k + 1)), F.base (r + (k + 1))⟩)).hom =
      (iterLoopMap k (⟨f.level (r + k), f.level_base (r + k)⟩ :
        PtMap ⟨E.space (r + k), E.base (r + k)⟩ ⟨F.space (r + k), F.base (r + k)⟩)).hom ≫ (omegaStepPt F r k).hom := by
  let sE : PtMap ⟨E.space (r + k), E.base (r + k)⟩ (ptLoop ⟨E.space (r + k + 1), E.base (r + k + 1)⟩) :=
    ⟨E.structMap (r + k), E.structMap_base (r + k)⟩
  let sF : PtMap ⟨F.space (r + k), F.base (r + k)⟩ (ptLoop ⟨F.space (r + k + 1), F.base (r + k + 1)⟩) :=
    ⟨F.structMap (r + k), F.structMap_base (r + k)⟩
  let fk : PtMap ⟨E.space (r + k), E.base (r + k)⟩ ⟨F.space (r + k), F.base (r + k)⟩ :=
    ⟨f.level (r + k), f.level_base (r + k)⟩
  let fk1 : PtMap ⟨E.space (r + k + 1), E.base (r + k + 1)⟩ ⟨F.space (r + k + 1), F.base (r + k + 1)⟩ :=
    ⟨f.level (r + k + 1), f.level_base (r + k + 1)⟩
  have h1 : (iterLoopMap k sE).hom ≫ (iterLoopMap k (ptLoopMap fk1)).hom =
      (iterLoopMap k fk).hom ≫ (iterLoopMap k sF).hom := by
    rw [← iterLoopMap_comp, ← iterLoopMap_comp]
    exact congrArg (fun p => (iterLoopMap k p).hom) (PtMap.ext (f.comm (r + k)))
  change ((iterLoopMap k sE).hom ≫ (ptCast (iterLoop_ptLoop k _)).hom) ≫ (iterLoopMap (k + 1) fk1).hom =
    (iterLoopMap k fk).hom ≫ ((iterLoopMap k sF).hom ≫ (ptCast (iterLoop_ptLoop k _)).hom)
  rw [Category.assoc, ← iterLoopMap_ptLoop k fk1, ← Category.assoc, h1, Category.assoc]

/-- Functorial map `omegaSpectrum E ⟶ omegaSpectrum F` induced by `f : E ⟶ F`. -/
def omegaSpectrumMap {E F : KanSpectrum} (f : KanSpectrumMap E F) :
    KanSpectrumMap (omegaSpectrum E) (omegaSpectrum F) where
  level r := seqColimMap (fun k => (omegaStepPt E r k).hom) (fun k => (omegaStepPt F r k).hom)
    (fun k => (iterLoopMap k (⟨f.level (r + k), f.level_base (r + k)⟩ :
      PtMap ⟨E.space (r + k), E.base (r + k)⟩ ⟨F.space (r + k), F.base (r + k)⟩)).hom) (omegaStepPt_natural f r)
  level_base r := by
    change (seqColimIncl (fun k => (omegaStepPt F r k).hom) 0).app (op ⦋0⦌) ((f.level r).app (op ⦋0⦌) (E.base r)) =
      (seqColimIncl (fun k => (omegaStepPt F r k).hom) 0).app (op ⦋0⦌) (F.base r)
    rw [f.level_base r]
  comm r := by
    ext q u; refine Quotient.inductionOn u fun ⟨k, x⟩ => Subtype.ext ?_
    change (seqColimIncl _ k).app (op (shiftObj q.unop)) _ = (seqColimIncl _ k).app (op (shiftObj q.unop)) _
    congr 1
    have hstep := ConcreteCategory.congr_hom (NatTrans.congr_app (omegaStepPt_natural f r k) q) x
    have hsub : ∀ (a b : ℕ) (hab : a = b) (v : (iterLoop (k + 1) ⟨E.space a, E.base a⟩).obj.obj q),
        (((ptCast (show iterLoop (k + 1) ⟨F.space a, F.base a⟩ = ptLoop (iterLoop k ⟨F.space b, F.base b⟩) by
            subst hab; rfl)).hom.app q ((iterLoopMap (k + 1) (⟨f.level a, f.level_base a⟩ :
            PtMap ⟨E.space a, E.base a⟩ ⟨F.space a, F.base a⟩)).hom.app q v)).1) =
        (iterLoopMap k (⟨f.level b, f.level_base b⟩ : PtMap ⟨E.space b, E.base b⟩ ⟨F.space b, F.base b⟩)).hom.app (op (shiftObj q.unop))
          (((ptCast (show iterLoop (k + 1) ⟨E.space a, E.base a⟩ = ptLoop (iterLoop k ⟨E.space b, E.base b⟩) by
            subst hab; rfl)).hom.app q v).1) := by rintro a _ rfl _; rfl
    exact (hsub (r + (k + 1)) ((r + 1) + k) (by omega) ((omegaStepPt E r k).hom.app q x)).symm.trans
      (congrArg (fun z => ((ptCast (omegaStageShiftEq F r k)).hom.app q z).1) hstep)

lemma omegaSpectrumIncl_natural {E F : KanSpectrum} (f : KanSpectrumMap E F) :
    KanSpectrumMap.comp (omegaSpectrumMap f) (omegaSpectrumIncl E) =
      KanSpectrumMap.comp (omegaSpectrumIncl F) f := by cases f; rfl

end OmegaSpectrum

/-! ### 2. Homotopy Groups of `omegaSpectrum E` -/

section HomotopyGroups

private lemma kanPiMap_congr_hom {X Y : SSet.{0}} [SSet.KanComplex X] [SSet.KanComplex Y]
    {f g : X ⟶ Y} (h : f = g) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌}
    (hf : f.app (op ⦋0⦌) x₀ = y₀) (hg : g.app (op ⦋0⦌) x₀ = y₀) (m : ℕ) (u : kanPi X x₀ m) :
    kanPiMap f hf m u = kanPiMap g hg m u := by subst h; rfl

private def iterLoopPiEquiv (k : ℕ) (P : PtSSet) [SSet.KanComplex P.obj] (m : ℕ) :
    kanPi (iterLoop k P).obj (iterLoop k P).pt m ≃ kanPi P.obj P.pt (m + k) :=
  match k with
  | 0 => Equiv.refl _
  | k + 1 =>
      let eCast : kanPi (iterLoop (k + 1) P).obj (iterLoop (k + 1) P).pt m ≃
          kanPi (iterLoop k (ptLoop P)).obj (iterLoop k (ptLoop P)).pt m :=
        Equiv.cast (by rw [iterLoop_ptLoop])
      (eCast.trans (iterLoopPiEquiv k (ptLoop P) m)).trans (kanLoopPiEquiv P.obj P.pt (m + k))

private lemma kanPiMap_ptCast {A B : PtSSet} [SSet.KanComplex A.obj] [SSet.KanComplex B.obj]
    (h : A = B) (m : ℕ) (u : kanPi A.obj A.pt m) :
    kanPiMap (ptCast h).hom (ptCast h).pt_eq m u = Equiv.cast (by subst h; rfl) u := by
  subst h; exact kanPiMap_id A.pt m u

private lemma iterLoopPiEquiv_natural (k : ℕ) {P Q : PtSSet} [SSet.KanComplex P.obj] [SSet.KanComplex Q.obj]
    (f : PtMap P Q) (m : ℕ) (x : kanPi (iterLoop k P).obj (iterLoop k P).pt m) :
    iterLoopPiEquiv k Q m (kanPiMap (iterLoopMap k f).hom (iterLoopMap k f).pt_eq m x) =
      kanPiMap f.hom f.pt_eq (m + k) (iterLoopPiEquiv k P m x) := by
  induction k generalizing P Q m with
  | zero => rfl
  | succ k ih =>
    dsimp only [iterLoopPiEquiv, Equiv.trans_apply]
    have hcomm : Equiv.cast (by rw [iterLoop_ptLoop])
        (kanPiMap (iterLoopMap (k + 1) f).hom (iterLoopMap (k + 1) f).pt_eq m x) =
        kanPiMap (iterLoopMap k (ptLoopMap f)).hom (iterLoopMap k (ptLoopMap f)).pt_eq m
          (Equiv.cast (by rw [iterLoop_ptLoop]) x) := by
      rw [← kanPiMap_ptCast (iterLoop_ptLoop k Q).symm m, ← kanPiMap_ptCast (iterLoop_ptLoop k P).symm m,
        ← kanPiMap_comp, ← kanPiMap_comp]
      have hinv : (ptCast (iterLoop_ptLoop k P).symm).hom ≫ (iterLoopMap k (ptLoopMap f)).hom =
          (iterLoopMap (k + 1) f).hom ≫ (ptCast (iterLoop_ptLoop k Q).symm).hom := by
        have h1 : ∀ {A B : PtSSet} (h : A = B), (ptCast h.symm).hom ≫ (ptCast h).hom = 𝟙 B.obj := by
          rintro _ _ rfl; exact Category.id_comp _
        have h2 : ∀ {A B : PtSSet} (h : A = B), (ptCast h).hom ≫ (ptCast h.symm).hom = 𝟙 A.obj := by
          rintro _ _ rfl; exact Category.id_comp _
        calc (ptCast (iterLoop_ptLoop k P).symm).hom ≫ (iterLoopMap k (ptLoopMap f)).hom
            = (ptCast _).hom ≫ ((iterLoopMap k (ptLoopMap f)).hom ≫ (ptCast (iterLoop_ptLoop k Q)).hom) ≫
                (ptCast (iterLoop_ptLoop k Q).symm).hom := by rw [Category.assoc, h2, Category.comp_id]
          _ = ((ptCast (iterLoop_ptLoop k P).symm).hom ≫ (ptCast (iterLoop_ptLoop k P)).hom) ≫
                (iterLoopMap (k + 1) f).hom ≫ (ptCast _).hom := by rw [iterLoopMap_ptLoop, Category.assoc, Category.assoc]
          _ = _ := by rw [h1, Category.id_comp]
      exact kanPiMap_congr_hom hinv.symm _ _ m x
    rw [hcomm, ih (ptLoopMap f) m]
    exact kanLoopPiEquiv_natural f.hom f.pt_eq (m + k) _

/-- `(omegaSpectrumIncl E).inducedHom k` is bijective for every `k : ℤ`. -/
theorem omegaSpectrumIncl_pi_bijective (E : KanSpectrum) (k : ℤ) :
    Function.Bijective ((omegaSpectrumIncl E).inducedHom k) := by
  let Q := omegaSpectrum E; let ι := omegaSpectrumIncl E
  have hstep_incl : ∀ r j m (x : kanPi (omegaStage E r (j + 1)).obj (omegaStage E r (j + 1)).pt m),
      kanLoopPiEquiv (Q.space (r + 1)) (Q.base (r + 1)) m
        (kanPiMap (Q.structMap r) (Q.structMap_base r) m
          (kanPiMap (seqColimIncl _ (j + 1)) (omegaBase_eq E r (j + 1)) m x)) =
      kanPiMap (seqColimIncl _ j) (omegaBase_eq E (r + 1) j) (m + 1)
        (kanLoopPiEquiv (omegaStage E (r + 1) j).obj (omegaStage E (r + 1) j).pt m
          (kanPiMap (ptCast (omegaStageShiftEq E r j)).hom (ptCast _).pt_eq m x)) := fun r j m x => by
    rw [← kanLoopPiEquiv_natural (seqColimIncl _ j) (omegaBase_eq E (r + 1) j) m]; congr 1
    have hL : kanPiMap (Q.structMap r) (Q.structMap_base r) m
        (kanPiMap (seqColimIncl (fun t => (omegaStepPt E r t).hom) (j + 1)) (omegaBase_eq E r (j + 1)) m x) =
        kanPiMap (seqColimIncl (fun t => (omegaStepPt E r t).hom) (j + 1) ≫ Q.structMap r) _ m x :=
      (kanPiMap_comp _ _ _ _ m x).symm
    let inclPt : PtMap (omegaStage E (r + 1) j) ⟨omegaSpace E (r + 1), omegaBase E (r + 1)⟩ :=
      ⟨seqColimIncl (fun t => (omegaStepPt E (r + 1) t).hom) j, omegaBase_eq E (r + 1) j⟩
    have hR : kanPiMap (ptLoopMap inclPt).hom (ptLoopMap inclPt).pt_eq m
        (kanPiMap (ptCast (omegaStageShiftEq E r j)).hom (ptCast _).pt_eq m x) =
        kanPiMap ((ptCast (omegaStageShiftEq E r j)).hom ≫ (ptLoopMap inclPt).hom) _ m x :=
      (kanPiMap_comp (ptCast (omegaStageShiftEq E r j)).hom (ptCast _).pt_eq (ptLoopMap inclPt).hom (ptLoopMap inclPt).pt_eq m x).symm
    have hst : seqColimIncl (fun t => (omegaStepPt E r t).hom) (j + 1) ≫ Q.structMap r =
        (ptCast (omegaStageShiftEq E r j)).hom ≫ (ptLoopMap inclPt).hom := by
      change (omegaStepPt E r (j + 1)).hom ≫ (ptCast (omegaStageShiftEq E r (j + 1))).hom ≫
        kanLoopMap (seqColimIncl _ (j + 1)) (omegaBase_eq E (r + 1) (j + 1)) = _
      rw [← Category.assoc, omegaStepPt_shift, Category.assoc]; congr 1
      ext q σ; apply Subtype.ext; exact ConcreteCategory.congr_hom (NatTrans.congr_app (seqColimIncl_step (fun t => (omegaStepPt E (r + 1) t).hom) j) (op (shiftObj q.unop))) σ.1
    exact hL.trans ((kanPiMap_congr_hom hst _ _ m x).trans hR.symm)
  have hQ_iter : ∀ (j s : ℕ) (x : kanPi (omegaStage E (kanStableShift k + s) j).obj (omegaStage E (kanStableShift k + s) j).pt
        (kanStableDeg k - 2 + s + 2)),
      ∃ y : kanLevelGroup E k (s + j),
        iterStepTo (kanStepHom Q k) (Nat.le_add_right s j) (Additive.ofMul (kanPiMap (seqColimIncl _ j) (omegaBase_eq E _ j) _ x)) =
        kanSpectrumLevelMap ι (kanStableShift k + (s + j)) (kanStableDeg k - 2 + (s + j)) y := by
    intro j; induction j with
    | zero => intro s x; exact ⟨Additive.ofMul x, by rw [iterStepTo_refl]; rfl⟩
    | succ j ih =>
      intro s x
      let hx' := kanLoopPiEquiv _ _ (kanStableDeg k - 2 + s + 2)
        (kanPiMap (ptCast (omegaStageShiftEq E (kanStableShift k + s) j)).hom (ptCast _).pt_eq _ x)
      obtain ⟨y, hy⟩ := ih (s + 1) hx'
      refine ⟨kanPiAddGroupCongr E (by omega) (by omega) y, ?_⟩
      have htr : iterStepTo (kanStepHom Q k) (Nat.le_add_right s (j + 1)) =
          (iterStepTo (kanStepHom Q k) (show s + 1 ≤ s + (j + 1) by omega)).comp (kanStepHom Q k s) :=
        AddMonoidHom.ext fun u => by
          rw [AddMonoidHom.comp_apply, ← iterStepTo_trans (kanStepHom Q k) (Nat.le_succ s) (show s + 1 ≤ s + (j + 1) by omega),
            iterStepTo_succ (kanStepHom Q k) (le_refl s), iterStepTo_refl]
      rw [htr, AddMonoidHom.comp_apply,
        show kanStepHom Q k s (Additive.ofMul (kanPiMap (seqColimIncl _ (j + 1)) (omegaBase_eq E _ (j + 1)) _ x)) =
          Additive.ofMul (kanPiMap (seqColimIncl _ j) (omegaBase_eq E (kanStableShift k + (s + 1)) j) _ hx') from
          congrArg Additive.ofMul (hstep_incl (kanStableShift k + s) j (kanStableDeg k - 2 + s + 2) x)]
      have hcc : ∀ {a b : ℕ} (ha : s + 1 ≤ a) (hb : s + 1 ≤ b) (hab : a = b) (u : kanLevelGroup Q k (s + 1)),
          iterStepTo (kanStepHom Q k) ha u = kanPiAddGroupCongr Q (congrArg (kanStableShift k + ·) hab.symm)
              (congrArg (kanStableDeg k - 2 + ·) hab.symm) (iterStepTo (kanStepHom Q k) hb u) := by rintro a _ _ _ rfl _; rfl
      refine (hcc (show s + 1 ≤ s + (j + 1) by omega) (Nat.le_add_right (s + 1) j) (by omega)
        (Additive.ofMul (kanPiMap (seqColimIncl _ j) (omegaBase_eq E (kanStableShift k + (s + 1)) j) _ hx'))).trans ?_
      rw [hy]
      have hnat_c : ∀ {n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂) (u : kanPiAddGroup (E.space n₁) (E.base n₁) m₁),
          kanPiAddGroupCongr Q hn hm (kanSpectrumLevelMap ι n₁ m₁ u) =
            kanSpectrumLevelMap ι n₂ m₂ (kanPiAddGroupCongr E hn hm u) := by rintro _ _ _ _ rfl rfl _; rfl
      exact hnat_c _ _ y
  have hE_iter : ∀ (M j : ℕ) (u : kanLevelGroup E k M),
      Additive.ofMul (Equiv.cast (show kanPi (E.space (kanStableShift k + M + j)) (E.base (kanStableShift k + M + j))
          (kanStableDeg k - 2 + M + 2 + j) =
        kanPi (E.space (kanStableShift k + M + j)) (E.base (kanStableShift k + M + j))
          (kanStableDeg k - 2 + M + j + 2) by congr 1; omega)
        (iterLoopPiEquiv j ⟨E.space (kanStableShift k + M + j), E.base (kanStableShift k + M + j)⟩ (kanStableDeg k - 2 + M + 2)
          (kanPiMap (iterTrans (fun t => (omegaStepPt E (kanStableShift k + M) t).hom) (Nat.zero_le j))
            (iterTrans_base _ (fun t => (omegaStage E (kanStableShift k + M) t).pt)
              (fun t => (omegaStepPt E (kanStableShift k + M) t).pt_eq) (Nat.zero_le j)) _ (Additive.toMul u)))) =
      kanPiAddGroupCongr E (show kanStableShift k + (M + j) = kanStableShift k + M + j by omega)
        (show kanStableDeg k - 2 + (M + j) = kanStableDeg k - 2 + M + j by omega) (iterStepTo (kanStepHom E k) (Nat.le_add_right M j) u) := by
    intro M j u; induction j with
    | zero =>
      rw [iterStepTo_refl]
      change Additive.ofMul (kanPiMap (iterTrans (fun t => (omegaStepPt E (kanStableShift k + M) t).hom) (le_refl 0)) _
        (kanStableDeg k - 2 + M + 2) (Additive.toMul u)) = Additive.ofMul (Additive.toMul u)
      exact congrArg Additive.ofMul ((kanPiMap_congr_hom (iterTrans_refl (fun t => (omegaStepPt E (kanStableShift k + M) t).hom) 0) _ rfl _ (Additive.toMul u)).trans
        (kanPiMap_id (E.base (kanStableShift k + M)) (kanStableDeg k - 2 + M + 2) (Additive.toMul u)))
    | succ j ih =>
      rw [iterStepTo_succ (kanStepHom E k) (Nat.le_add_right M j)]
      have htr := iterTrans_succ (fun t => (omegaStepPt E (kanStableShift k + M) t).hom) (Nat.zero_le j)
      have hstep : ∀ (x : kanPi (omegaStage E (kanStableShift k + M) j).obj _ (kanStableDeg k - 2 + M + 2)),
          iterLoopPiEquiv (j + 1) ⟨E.space (kanStableShift k + M + (j + 1)), E.base (kanStableShift k + M + (j + 1))⟩ _
            (kanPiMap (omegaStepPt E (kanStableShift k + M) j).hom (omegaStepPt E (kanStableShift k + M) j).pt_eq _ x) =
          kanLoopPiEquiv (E.space (kanStableShift k + M + j + 1)) (E.base (kanStableShift k + M + j + 1)) _
            (kanPiMap (E.structMap (kanStableShift k + M + j)) (E.structMap_base (kanStableShift k + M + j)) _
              (iterLoopPiEquiv j ⟨E.space (kanStableShift k + M + j), E.base (kanStableShift k + M + j)⟩ _ x)) := fun x => by
        dsimp only [iterLoopPiEquiv, Equiv.trans_apply]
        apply congrArg (kanLoopPiEquiv (E.space (kanStableShift k + M + j + 1)) (E.base (kanStableShift k + M + j + 1)) _)
        let sM : PtMap ⟨E.space (kanStableShift k + M + j), E.base _⟩ (ptLoop ⟨E.space (kanStableShift k + M + j + 1), E.base _⟩) :=
          ⟨E.structMap (kanStableShift k + M + j), E.structMap_base (kanStableShift k + M + j)⟩
        have hcast : Equiv.cast (congrArg (fun P : PtSSet => kanPi P.obj P.pt (kanStableDeg k - 2 + M + 2))
              (iterLoop_ptLoop j ⟨E.space (kanStableShift k + M + (j + 1)), E.base (kanStableShift k + M + (j + 1))⟩).symm)
            (kanPiMap (omegaStepPt E (kanStableShift k + M) j).hom (omegaStepPt E (kanStableShift k + M) j).pt_eq
              (kanStableDeg k - 2 + M + 2) x) = kanPiMap (iterLoopMap j sM).hom (iterLoopMap j sM).pt_eq (kanStableDeg k - 2 + M + 2) x := by
          rw [← kanPiMap_ptCast (iterLoop_ptLoop j _).symm, ← kanPiMap_comp]
          have hinv : (omegaStepPt E (kanStableShift k + M) j).hom ≫
              (ptCast (iterLoop_ptLoop j ⟨E.space (kanStableShift k + M + j + 1), E.base _⟩).symm).hom = (iterLoopMap j sM).hom := by
            dsimp only [omegaStepPt]; rw [Category.assoc]
            have hm : ∀ {A B : PtSSet} (h : A = B), (ptCast h).hom ≫ (ptCast h.symm).hom = 𝟙 A.obj := by rintro _ _ rfl; exact Category.id_comp _
            rw [hm, Category.comp_id]
          exact kanPiMap_congr_hom hinv _ _ _ x
        rw [hcast]; exact iterLoopPiEquiv_natural j sM _ x
      have hsplit : kanPiMap (iterTrans (fun t => (omegaStepPt E (kanStableShift k + M) t).hom) (Nat.zero_le (j + 1)))
            (iterTrans_base _ (fun t => (omegaStage E (kanStableShift k + M) t).pt)
              (fun t => (omegaStepPt E (kanStableShift k + M) t).pt_eq) (Nat.zero_le (j + 1)))
            (kanStableDeg k - 2 + M + 2) (Additive.toMul u) =
          kanPiMap (omegaStepPt E (kanStableShift k + M) j).hom (omegaStepPt E (kanStableShift k + M) j).pt_eq (kanStableDeg k - 2 + M + 2)
            (kanPiMap (iterTrans (fun t => (omegaStepPt E (kanStableShift k + M) t).hom) (Nat.zero_le j))
              (iterTrans_base _ (fun t => (omegaStage E (kanStableShift k + M) t).pt)
                (fun t => (omegaStepPt E (kanStableShift k + M) t).pt_eq) (Nat.zero_le j))
              (kanStableDeg k - 2 + M + 2) (Additive.toMul u)) := by rw [← kanPiMap_comp]; exact kanPiMap_congr_hom htr _ _ _ (Additive.toMul u)
      have hcast_step : ∀ {a b : ℕ} (hab : a = b) (v : kanPi (E.space (kanStableShift k + M + j)) (E.base (kanStableShift k + M + j)) a),
          Equiv.cast (congrArg (kanPi (E.space (kanStableShift k + M + j + 1)) (E.base (kanStableShift k + M + j + 1))) (congrArg (· + 1) hab))
            (kanLoopPiEquiv (E.space (kanStableShift k + M + j + 1)) (E.base (kanStableShift k + M + j + 1)) a
              (kanPiMap (E.structMap (kanStableShift k + M + j)) (E.structMap_base (kanStableShift k + M + j)) a v)) =
          kanLoopPiEquiv (E.space (kanStableShift k + M + j + 1)) (E.base (kanStableShift k + M + j + 1)) b
            (kanPiMap (E.structMap (kanStableShift k + M + j)) (E.structMap_base (kanStableShift k + M + j)) b
              (Equiv.cast (congrArg (kanPi (E.space (kanStableShift k + M + j)) (E.base (kanStableShift k + M + j))) hab) v)) := by rintro a _ rfl _; rfl
      have ih' : Equiv.cast (show kanPi (E.space (kanStableShift k + M + j)) (E.base (kanStableShift k + M + j))
          (kanStableDeg k - 2 + M + 2 + j) = kanPi (E.space (kanStableShift k + M + j)) (E.base (kanStableShift k + M + j))
          (kanStableDeg k - 2 + M + j + 2) by congr 1; omega)
        (iterLoopPiEquiv j ⟨E.space (kanStableShift k + M + j), E.base (kanStableShift k + M + j)⟩ (kanStableDeg k - 2 + M + 2)
          (kanPiMap (iterTrans (fun t => (omegaStepPt E (kanStableShift k + M) t).hom) (Nat.zero_le j))
            (iterTrans_base _ (fun t => (omegaStage E (kanStableShift k + M) t).pt)
              (fun t => (omegaStepPt E (kanStableShift k + M) t).pt_eq) (Nat.zero_le j)) _ (Additive.toMul u))) =
        Additive.toMul (kanPiAddGroupCongr E (show kanStableShift k + (M + j) = kanStableShift k + M + j by omega)
          (show kanStableDeg k - 2 + (M + j) = kanStableDeg k - 2 + M + j by omega) (iterStepTo (kanStepHom E k) (Nat.le_add_right M j) u)) :=
        congrArg Additive.toMul ih
      rw [hsplit, hstep, hcast_step (show kanStableDeg k - 2 + M + 2 + j = kanStableDeg k - 2 + M + j + 2 by omega), ih']
      exact (kanPiAddGroupCongr_step E (show kanStableShift k + (M + j) = kanStableShift k + M + j by omega)
        (show kanStableDeg k - 2 + (M + j) = kanStableDeg k - 2 + M + j by omega) _).symm
  constructor
  · intro a b hab
    refine Quotient.inductionOn₂ a b (fun ⟨r₁, x₁⟩ ⟨r₂, x₂⟩ hab => ?_) hab
    obtain ⟨M, h1, h2, e⟩ := KanSeqColimit.mk_eq_iff.mp hab
    have e' : kanSpectrumLevelMap ι (kanStableShift k + M) (kanStableDeg k - 2 + M) (iterStepTo (kanStepHom E k) h1 x₁) =
        kanSpectrumLevelMap ι (kanStableShift k + M) (kanStableDeg k - 2 + M) (iterStepTo (kanStepHom E k) h2 x₂) := by
      have hn1 := iterStepTo_natural (kanStepHom E k) (kanStepHom Q k)
        (fun r => kanSpectrumLevelMap ι (kanStableShift k + r) (kanStableDeg k - 2 + r))
        (fun r u => kanSpectrumLevelMap_step ι _ _ u) h1 x₁
      have hn2 := iterStepTo_natural (kanStepHom E k) (kanStepHom Q k)
        (fun r => kanSpectrumLevelMap ι (kanStableShift k + r) (kanStableDeg k - 2 + r))
        (fun r u => kanSpectrumLevelMap_step ι _ _ u) h2 x₂
      exact hn1.trans (e.trans hn2.symm)
    obtain ⟨j, _, hj⟩ := seqColimSSet_pi_eq_of_eq (fun t => (omegaStepPt E (kanStableShift k + M) t).hom)
      (fun t => (omegaStage E (kanStableShift k + M) t).pt) (fun t => (omegaStepPt E (kanStableShift k + M) t).pt_eq)
      (kanStableDeg k - 2 + M + 2) 0 (Additive.toMul (iterStepTo (kanStepHom E k) h1 x₁))
      (Additive.toMul (iterStepTo (kanStepHom E k) h2 x₂)) (congrArg Additive.toMul e')
    have hE1 := hE_iter M j (iterStepTo (kanStepHom E k) h1 x₁)
    have hE2 := hE_iter M j (iterStepTo (kanStepHom E k) h2 x₂)
    have heq := (kanPiAddGroupCongr E (show kanStableShift k + (M + j) = kanStableShift k + M + j by omega)
      (show kanStableDeg k - 2 + (M + j) = kanStableDeg k - 2 + M + j by omega)).injective
      (hE1.symm.trans ((congrArg (fun z => Additive.ofMul (Equiv.cast _ (iterLoopPiEquiv j _ _ z))) hj).trans hE2))
    rw [iterStepTo_trans, iterStepTo_trans] at heq
    exact KanSeqColimit.mk_eq_iff.mpr ⟨M + j, le_trans h1 (Nat.le_add_right M j), le_trans h2 (Nat.le_add_right M j), heq⟩
  · intro y
    refine Quotient.inductionOn y fun ⟨s, a⟩ => ?_
    obtain ⟨j, b, hb⟩ := seqColimSSet_pi_lift (fun t => (omegaStepPt E (kanStableShift k + s) t).hom)
      (fun t => (omegaStage E (kanStableShift k + s) t).pt) (fun t => (omegaStepPt E (kanStableShift k + s) t).pt_eq)
      (kanStableDeg k - 2 + s + 2) (Additive.toMul a)
    obtain ⟨y', hy'⟩ := hQ_iter j s b
    refine ⟨KanSeqColimit.of (kanStepHom E k) (s + j) y', ?_⟩
    change KanSeqColimit.of (kanStepHom Q k) (s + j) (kanSpectrumLevelMap ι _ _ y') = KanSeqColimit.of (kanStepHom Q k) s a
    rw [← hy', ← KanSeqColimit.of_iterStepTo (kanStepHom Q k) (Nat.le_add_right s j)]
    exact congrArg (KanSeqColimit.of (kanStepHom Q k) (s + j))
      (congrArg (iterStepTo (kanStepHom Q k) (Nat.le_add_right s j)) (congrArg Additive.ofMul hb))

/-- Concrete sanity check: `omegaSpectrumIncl hF2KanSpectrum` witnesses nontrivial `π_0^s`. -/
theorem omegaSpectrification_sanity :
    Nontrivial (kanStableHomotopyGroup (omegaSpectrum hF2KanSpectrum) 0) :=
  let ⟨x, y, hxy⟩ := kanSpectrumGenEM_sanity.1
  ⟨(omegaSpectrumIncl hF2KanSpectrum).inducedHom 0 x, (omegaSpectrumIncl hF2KanSpectrum).inducedHom 0 y,
    fun h => hxy ((omegaSpectrumIncl_pi_bijective hF2KanSpectrum 0).1 h)⟩

end HomotopyGroups

end SymmetryPhysics.Topology.GeometricBordism.OmegaSpectrification
