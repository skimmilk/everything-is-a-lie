/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.KanLoopPiEquiv

/-!
# Right Loop Isomorphism, Simplicial Homotopy Fiber, and Levelwise Exactness

Establishes the simplicial homotopy-fiber machinery for `KanSpectrumCore`:
- `kanLoopSpaceR`, `kanLoopRPiMulEquiv`: group isomorphism `π_{n+1}(Ω_R X, *) ≃* π_{n+2}(X, x₀)`.
- `kanHofibR`, `kanHofibRDelta`, and exactness of `π_{n+2}(X) → π_{n+2}(Y) → π_{n+1}(hofib_R f) → π_{n+1}(X) → π_{n+1}(Y)`.
- `kanHofibRStructMap`, `kanHofibRDelta_natural_loop`: strict compatibility with `kanLoopSpace`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial HomotopicalAlgebra
open SymmetryPhysics.Topology.GeometricBordism
open SimplicialEM SimplicialEMLoop KanLoop KanHomotopy KanLoopPi
open scoped SSet.modelCategoryQuillen

namespace SymmetryPhysics.Topology.GeometricBordism.KanSpectrumHofib

/-! ### 1. Right Loop Space `Ω_R(X, x₀)` and `kanLoopRPiMulEquiv` -/

section RightLoopPi

/-- Right loop space `Ω_R(X, x₀) := kanFiber (kanPathProjR X x₀) x₀`. -/
abbrev kanLoopSpaceR (X : SSet.{0}) (x₀ : X _⦋0⦌) : SSet.{0} := kanFiber (kanPathProjR X x₀) x₀

/-- Basepoint of `Ω_R(X, x₀)`. -/
def kanLoopRBase (X : SSet.{0}) (x₀ : X _⦋0⦌) : (kanLoopSpaceR X x₀) _⦋0⦌ :=
  ⟨kanPathRBase X x₀, (kanFiber_mem_iff (kanPathProjR X x₀) x₀ _).mpr (by
    change faceLast (KanLoop.constSimplex X x₀ ⦋1⦌) = KanLoop.constSimplex X x₀ ⦋0⦌
    rw [faceLast, constSimplex_map])⟩

private lemma yoneda_kanLoopR_δ {X : SSet.{0}} {x₀ : X _⦋0⦌} {m : ℕ}
    (u : Δ[m + 1] ⟶ kanLoopSpaceR X x₀) (j : Fin (m + 2)) :
    (SSet.yonedaEquiv (SSet.stdSimplex.δ j ≫ u)).1.1 = X.δ j.castSucc (SSet.yonedaEquiv u).1.1 := by
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp]
  change X.map (shiftMapR (SimplexCategory.δ j)).op (SSet.yonedaEquiv u).1.1 = _; rw [shiftMapR_δ]; rfl

private lemma yoneda_kanLoopR_const {X : SSet.{0}} {x₀ : X _⦋0⦌} (m : ℕ) :
    (SSet.yonedaEquiv (SSet.const (kanLoopRBase X x₀) : Δ[m] ⟶ kanLoopSpaceR X x₀)).1.1 =
      KanLoop.constSimplex X x₀ ⦋m + 1⦌ := by
  rw [yonedaEquiv_const]
  change X.map (shiftMapR (toZero ⦋m⦌)).op (KanLoop.constSimplex X x₀ ⦋1⦌) = _; rw [constSimplex_map]

private lemma yonedaEquiv_δ_eq {Z : SSet.{0}} {m : ℕ} (j : Fin (m + 2)) (g : Δ[m + 1] ⟶ Z) :
    SSet.yonedaEquiv (SSet.stdSimplex.δ j ≫ g) = Z.δ j (SSet.yonedaEquiv g) :=
  SSet.stdSimplex.yonedaEquiv_δ_comp g j

private lemma vertexLast_of_δ_zero {X : SSet.{0}} {x₀ : X _⦋0⦌} {m : ℕ} (H : Δ[m + 1] ⟶ X)
    (h0 : SSet.stdSimplex.δ (0 : Fin (m + 2)) ≫ H = SSet.const x₀) :
    vertexLast (SSet.yonedaEquiv H) = x₀ := by
  let z0 : ⦋0⦌ ⟶ ⦋m⦌ := SimplexCategory.mkHom ⟨fun _ => Fin.last m, fun _ _ _ => le_rfl⟩
  have hfac : fromLast ⦋m⦌ = z0 ≫ SimplexCategory.δ (0 : Fin (m + 2)) := by
    ext i; fin_cases i; change m + 1 = ((0 : Fin (m + 2)).succAbove (Fin.last m)).1
    rw [Fin.succAbove_zero]; rfl
  have h0' := congrArg SSet.yonedaEquiv h0
  rw [yonedaEquiv_δ_eq, yonedaEquiv_const] at h0'
  rw [vertexLast, hfac, op_comp, X.map_comp]
  change X.map z0.op (X.δ 0 (SSet.yonedaEquiv H)) = x₀; rw [h0', constSimplex_map, constSimplex_zero]

/-- Pointed-simplex shift bijection `(Ω_R X).PtSimplex m * ≃ X.PtSimplex (m + 1) x₀`. -/
def kanLoopRPtSimplexEquiv (X : SSet.{0}) (x₀ : X _⦋0⦌) (m : ℕ) :
    (kanLoopSpaceR X x₀).PtSimplex m (kanLoopRBase X x₀) ≃ X.PtSimplex (m + 1) x₀ where
  toFun s := ptSimplexOfFaces (SSet.yonedaEquiv.symm (SSet.yonedaEquiv s.map).1.1) fun r => by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_δ_eq, Equiv.apply_symm_apply, yonedaEquiv_const]
    refine Fin.lastCases ((kanFiber_mem_iff (kanPathProjR X x₀) x₀ _).mp (SSet.yonedaEquiv s.map).2) (fun j => ?_) r
    cases m with
    | zero =>
      fin_cases j
      have h0 : fromLast ⦋0⦌ = SimplexCategory.δ (0 : Fin 2) := by ext a; fin_cases a; rfl
      have hv := (SSet.yonedaEquiv s.map).1.2; rw [vertexLast, h0] at hv; exact hv.trans (constSimplex_zero X x₀).symm
    | succ m' =>
      have hδ := congrArg (fun g : (Δ[m'] ⟶ kanLoopSpaceR X x₀) => (SSet.yonedaEquiv g).1.1) (s.δ_map j)
      rw [yoneda_kanLoopR_δ, yoneda_kanLoopR_const] at hδ; exact hδ
  invFun t :=
    let σ : (kanLoopSpaceR X x₀) _⦋m⦌ :=
      ⟨⟨SSet.yonedaEquiv t.map, vertexLast_of_δ_zero t.map (t.δ_map 0)⟩,
       (kanFiber_mem_iff (kanPathProjR X x₀) x₀ _).mpr (by
          have hl := congrArg SSet.yonedaEquiv (t.δ_map (Fin.last (m + 1)))
          rwa [yonedaEquiv_δ_eq, yonedaEquiv_const] at hl)⟩
    { map := SSet.yonedaEquiv.symm σ
      comm := by
        cases m with
        | zero => exact SSet.boundary.hom_ext₀
        | succ m' =>
          refine SSet.boundary.hom_ext fun j => ?_
          rw [← Category.assoc, SSet.boundary.ι_ι]
          apply SSet.yonedaEquiv.injective; apply Subtype.ext; apply Subtype.ext
          rw [yoneda_kanLoopR_δ]
          have hσ : (SSet.yonedaEquiv (SSet.yonedaEquiv.symm σ : Δ[m' + 1] ⟶ kanLoopSpaceR X x₀)).1.1 =
              SSet.yonedaEquiv t.map :=
            congrArg (fun z : (kanLoopSpaceR X x₀) _⦋m' + 1⦌ => z.1.1)
              (Equiv.apply_symm_apply (SSet.yonedaEquiv (X := kanLoopSpaceR X x₀)) σ)
          rw [hσ]
          have hj := congrArg SSet.yonedaEquiv (t.δ_map j.castSucc)
          rw [SSet.stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_const] at hj; rw [hj]
          have hc : SSet.boundary.ι j ≫ SSet.const (baseObj (kanLoopRBase X x₀)) ≫
              (SSet.Subcomplex.ofSimplex (kanLoopRBase X x₀)).ι = SSet.const (kanLoopRBase X x₀) := by
            ext q _; exact const_app_eq _ _ _ q.unop _
          change KanLoop.constSimplex X x₀ ⦋m' + 1⦌ =
            (SSet.yonedaEquiv (SSet.boundary.ι j ≫ SSet.const (baseObj (kanLoopRBase X x₀)) ≫
              (SSet.Subcomplex.ofSimplex (kanLoopRBase X x₀)).ι)).1.1
          rw [hc, yoneda_kanLoopR_const] }
  left_inv s := SSet.RelativeMorphism.ext (SSet.yonedaEquiv.injective (Subtype.ext (Subtype.ext (by
    exact (congrArg (fun z : (kanLoopSpaceR X x₀) _⦋m⦌ => z.1.1)
      (Equiv.apply_symm_apply (SSet.yonedaEquiv (X := kanLoopSpaceR X x₀)) _)).trans
      (Equiv.apply_symm_apply SSet.yonedaEquiv (SSet.yonedaEquiv s.map).1.1)))))
  right_inv t := SSet.RelativeMorphism.ext (SSet.yonedaEquiv.injective (by
    exact (Equiv.apply_symm_apply SSet.yonedaEquiv _).trans
      (congrArg (fun z : (kanLoopSpaceR X x₀) _⦋m⦌ => z.1.1)
        (Equiv.apply_symm_apply (SSet.yonedaEquiv (X := kanLoopSpaceR X x₀)) _))))

private lemma loopR_to_X_δ_castSucc {X : SSet.{0}} {x₀ : X _⦋0⦌} {m : ℕ}
    (u : Δ[m + 1] ⟶ kanLoopSpaceR X x₀) (j : Fin (m + 2)) :
    SSet.stdSimplex.δ j.castSucc ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv u).1.1 =
      SSet.yonedaEquiv.symm (SSet.yonedaEquiv (SSet.stdSimplex.δ j ≫ u)).1.1 := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact (yoneda_kanLoopR_δ u j).symm

private lemma loopR_to_X_δ_last {X : SSet.{0}} {x₀ : X _⦋0⦌} {m : ℕ}
    (u : Δ[m] ⟶ kanLoopSpaceR X x₀) :
    SSet.stdSimplex.δ (Fin.last (m + 1)) ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv u).1.1 = SSet.const x₀ := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, yonedaEquiv_const]
  exact (kanFiber_mem_iff (kanPathProjR X x₀) x₀ _).mp (SSet.yonedaEquiv u).2

private def kanLoopRPiFun (X : SSet.{0}) [SSet.KanComplex X] (x₀ : X _⦋0⦌) (n : ℕ) :
    kanPi (kanLoopSpaceR X x₀) (kanLoopRBase X x₀) (n + 1) → kanPi X x₀ (n + 2) :=
  Quot.lift (fun s => kanPiMk (kanLoopRPtSimplexEquiv X x₀ (n + 1) s)) fun s₁ s₂ ⟨H⟩ => by
    obtain ⟨R⟩ := homotopy_to_relStruct_last H
    have hconst : ∀ j : Fin (n + 3), j.1 < n + 1 →
        SSet.stdSimplex.δ j.castSucc ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv R.map).1.1 = SSet.const x₀ := fun j hj => by
      rw [loopR_to_X_δ_castSucc, R.δ_map_of_lt j hj, yoneda_kanLoopR_const]
      exact SSet.yonedaEquiv.injective (by rw [Equiv.apply_symm_apply, yonedaEquiv_const])
    have h := fourFace_mul_eq (n := n) (f0 := SSet.RelativeMorphism.const)
      (f1 := kanLoopRPtSimplexEquiv X x₀ (n + 1) s₁) (f2 := kanLoopRPtSimplexEquiv X x₀ (n + 1) s₂)
      (f3 := SSet.RelativeMorphism.const) (SSet.yonedaEquiv.symm (SSet.yonedaEquiv R.map).1.1)
      (fun j hj => by
        have hj' : j = (j.castPred (Fin.ne_of_lt (by change j.1 < n + 3; omega))).castSucc := Fin.ext rfl
        rw [hj']; exact hconst _ (by change j.1 < n + 1; omega))
      (hconst ⟨n, by omega⟩ (by simp))
      (by have h1 := loopR_to_X_δ_castSucc R.map (Fin.last (n + 1)).castSucc; rwa [R.δ_castSucc_map] at h1)
      (by have h1 := loopR_to_X_δ_castSucc R.map (Fin.last (n + 1)).succ; rwa [R.δ_succ_map] at h1)
      (loopR_to_X_δ_last R.map)
    simpa [← kanPi_one_eq] using h

private def kanLoopRPiHom (X : SSet.{0}) [SSet.KanComplex X] (x₀ : X _⦋0⦌) (n : ℕ) :
    kanPi (kanLoopSpaceR X x₀) (kanLoopRBase X x₀) (n + 1) →* kanPi X x₀ (n + 2) where
  toFun := kanLoopRPiFun X x₀ n
  map_one' := congrArg kanPiMk (SSet.RelativeMorphism.ext (SSet.yonedaEquiv.injective (by
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (SSet.const (kanLoopRBase X x₀) : Δ[n + 1] ⟶ _)).1.1) =
      SSet.yonedaEquiv (SSet.const x₀ : Δ[n + 2] ⟶ X)
    rw [Equiv.apply_symm_apply, yoneda_kanLoopR_const, yonedaEquiv_const])))
  map_mul' a b := Quot.inductionOn a fun s => Quot.inductionOn b fun t => by
    obtain ⟨st, ⟨M⟩⟩ := exists_mulStruct s t
    change kanLoopRPiFun X x₀ n (kanPiMk s * kanPiMk t) =
      kanPiMk (kanLoopRPtSimplexEquiv X x₀ (n + 1) s) * kanPiMk (kanLoopRPtSimplexEquiv X x₀ (n + 1) t)
    rw [kanPi_mul_eq_of_mulStruct M]
    have h := fourFace_mul_eq (n := n) (f0 := kanLoopRPtSimplexEquiv X x₀ (n + 1) t)
      (f1 := kanLoopRPtSimplexEquiv X x₀ (n + 1) st) (f2 := kanLoopRPtSimplexEquiv X x₀ (n + 1) s)
      (f3 := SSet.RelativeMorphism.const) (SSet.yonedaEquiv.symm (SSet.yonedaEquiv M.map).1.1)
      (fun j hj => by
        have hj' : j = (j.castPred (Fin.ne_of_lt (by change j.1 < n + 3; omega))).castSucc := Fin.ext rfl
        rw [hj', loopR_to_X_δ_castSucc, M.δ_map_of_lt _ (by change j.1 < n; omega), yoneda_kanLoopR_const]
        exact SSet.yonedaEquiv.injective (by rw [Equiv.apply_symm_apply, yonedaEquiv_const]))
      (by have h1 := loopR_to_X_δ_castSucc M.map (Fin.last n).castSucc.castSucc; rwa [M.δ_castSucc_castSucc_map] at h1)
      (by have h1 := loopR_to_X_δ_castSucc M.map (Fin.last n).castSucc.succ; rwa [M.δ_succ_castSucc_map] at h1)
      (by have h1 := loopR_to_X_δ_castSucc M.map (Fin.last n).succ.succ; rwa [M.δ_succ_succ_map] at h1)
      (loopR_to_X_δ_last M.map)
    rw [← kanPi_one_eq, one_mul, mul_comm] at h
    exact h

/-- Canonical group isomorphism `π_{n+1}(Ω_R X, *) ≃* π_{n+2}(X, x₀)` via `fourFace_mul_eq`. -/
def kanLoopRPiMulEquiv (X : SSet.{0}) [SSet.KanComplex X] (x₀ : X _⦋0⦌) (n : ℕ) :
    kanPi (kanLoopSpaceR X x₀) (kanLoopRBase X x₀) (n + 1) ≃* kanPi X x₀ (n + 2) :=
  MulEquiv.ofBijective (kanLoopRPiHom X x₀ n)
    ⟨(injective_iff_map_eq_one (kanLoopRPiHom X x₀ n)).mpr fun a ha => by
      refine Quot.inductionOn a (fun s hs => ?_) ha
      obtain ⟨H, hHk, hHne⟩ := (hasSingleFace_iff_eq_const (kanLoopRPtSimplexEquiv X x₀ (n + 1) s)
        (Fin.last (n + 2)).castSucc).mpr hs
      have hlast : faceLast (SSet.yonedaEquiv H) = KanLoop.constSimplex X x₀ ⦋n + 2⦌ := by
        have h1 := congrArg SSet.yonedaEquiv (hHne (Fin.last (n + 3)) (Fin.ne_of_gt (Fin.castSucc_lt_last _)))
        rwa [yonedaEquiv_δ_eq, yonedaEquiv_const] at h1
      have hvlast : vertexLast (SSet.yonedaEquiv H) = x₀ :=
        vertexLast_of_δ_zero H (hHne 0 (Fin.ne_of_lt (by change 0 < n + 2; omega)))
      let H' : Δ[n + 2] ⟶ kanLoopSpaceR X x₀ :=
        SSet.yonedaEquiv.symm ⟨⟨SSet.yonedaEquiv H, hvlast⟩, (kanFiber_mem_iff (kanPathProjR X x₀) x₀ _).mpr hlast⟩
      have hH' : (SSet.yonedaEquiv H').1.1 = SSet.yonedaEquiv H :=
        congrArg (fun z : (kanLoopSpaceR X x₀) _⦋n + 2⦌ => z.1.1)
          (Equiv.apply_symm_apply (SSet.yonedaEquiv (X := kanLoopSpaceR X x₀)) _)
      exact (hasSingleFace_iff_eq_const s (Fin.last (n + 2))).mp ⟨H',
        SSet.yonedaEquiv.injective (Subtype.ext (Subtype.ext (by
          rw [yoneda_kanLoopR_δ, hH']
          have h1 := congrArg SSet.yonedaEquiv hHk
          rw [yonedaEquiv_δ_eq] at h1
          exact h1.trans (Equiv.apply_symm_apply SSet.yonedaEquiv (SSet.yonedaEquiv s.map).1.1)))),
        fun j hj => SSet.yonedaEquiv.injective (Subtype.ext (Subtype.ext (by
          rw [yoneda_kanLoopR_δ, hH', yoneda_kanLoopR_const]
          have h1 := congrArg SSet.yonedaEquiv (hHne j.castSucc (fun h => hj (Fin.castSucc_inj.mp h)))
          rwa [yonedaEquiv_δ_eq, yonedaEquiv_const] at h1)))⟩,
     fun b => Quot.inductionOn b fun t =>
      ⟨kanPiMk ((kanLoopRPtSimplexEquiv X x₀ (n + 1)).symm t),
        congrArg kanPiMk ((kanLoopRPtSimplexEquiv X x₀ (n + 1)).apply_symm_apply t)⟩⟩

end RightLoopPi

/-! ### 2. Homotopy Fiber `hofib_R(f)` and Levelwise Exact Sequence -/

section HofibExact

/-- Right homotopy fiber `hofib_R(f) := X ×_Y P_R(Y, y₀)` of `f : X ⟶ Y`. -/
def kanHofibR {X Y : SSet.{0}} (f : X ⟶ Y) (y₀ : Y _⦋0⦌) : SSet.{0} := ssetPullback f (kanPathProjR Y y₀)

/-- Kan fibration projection `hofib_R(f) ⟶ X`. -/
def kanHofibRProj {X Y : SSet.{0}} (f : X ⟶ Y) (y₀ : Y _⦋0⦌) : kanHofibR f y₀ ⟶ X :=
  ssetPullbackFst f (kanPathProjR Y y₀)

/-- Basepoint of `hofib_R(f)` over `(x₀, *)`. -/
def kanHofibRBase {X Y : SSet.{0}} (f : X ⟶ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌}
    (hf : f.app (op ⦋0⦌) x₀ = y₀) : (kanHofibR f y₀) _⦋0⦌ :=
  ⟨(x₀, kanPathRBase Y y₀), hf.trans (by
    change y₀ = faceLast (KanLoop.constSimplex Y y₀ ⦋1⦌); rw [faceLast, constSimplex_map, constSimplex_zero])⟩

instance fibration_kanHofibRProj {X Y : SSet.{0}} [SSet.KanComplex Y] (f : X ⟶ Y) (y₀ : Y _⦋0⦌) :
    Fibration (kanHofibRProj f y₀) := fibration_pullback f

instance kanHofibR_kanComplex {X Y : SSet.{0}} [SSet.KanComplex X] [SSet.KanComplex Y]
    (f : X ⟶ Y) (y₀ : Y _⦋0⦌) : SSet.KanComplex (kanHofibR f y₀) :=
  kanComplex_of_fibration (p := kanHofibRProj f y₀)

/-- Canonical isomorphism `Ω_R Y ≅ kanFiber (kanHofibRProj f y₀) x₀`. -/
def kanLoopRIsoHofibRFiber {X Y : SSet.{0}} (f : X ⟶ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌}
    (hf : f.app (op ⦋0⦌) x₀ = y₀) : kanLoopSpaceR Y y₀ ≅ kanFiber (kanHofibRProj f y₀) x₀ where
  hom :=
    { app := fun q => TypeCat.ofHom fun σ =>
        ⟨⟨(KanLoop.constSimplex X x₀ q.unop, σ.1), by
          have h1 := ConcreteCategory.congr_hom (f.naturality (toZero q.unop).op) x₀
          have h2 : f.app q (KanLoop.constSimplex X x₀ q.unop) = KanLoop.constSimplex Y y₀ q.unop :=
            h1.trans (congrArg (Y.map (toZero q.unop).op) hf)
          exact h2.trans ((kanFiber_mem_iff (kanPathProjR Y y₀) y₀ _).mp σ.2).symm⟩,
         (kanFiber_mem_iff (kanHofibRProj f y₀) x₀ _).mpr rfl⟩
      naturality := fun _ _ φ => by
        ext σ; apply Subtype.ext; apply Subtype.ext; exact Prod.ext (constSimplex_map X x₀ φ.unop).symm rfl }
  inv :=
    { app := fun q => TypeCat.ofHom fun z =>
        ⟨z.1.1.2, (kanFiber_mem_iff (kanPathProjR Y y₀) y₀ _).mpr (by
          have h1 : z.1.1.1 = KanLoop.constSimplex X x₀ q.unop := (kanFiber_mem_iff (kanHofibRProj f y₀) x₀ _).mp z.2
          have h2 := ConcreteCategory.congr_hom (f.naturality (toZero q.unop).op) x₀
          have h3 : f.app q (KanLoop.constSimplex X x₀ q.unop) = KanLoop.constSimplex Y y₀ q.unop :=
            h2.trans (congrArg (Y.map (toZero q.unop).op) hf)
          exact z.1.2.symm.trans ((congrArg (f.app q) h1).trans h3))⟩
      naturality := fun _ _ _ => rfl }
  hom_inv_id := by ext q σ; rfl
  inv_hom_id := by
    ext q z; apply Subtype.ext; apply Subtype.ext
    exact Prod.ext ((kanFiber_mem_iff (kanHofibRProj f y₀) x₀ _).mp z.2).symm rfl

/-- Canonical fiber inclusion `Ω_R Y ⟶ hofib_R(f)`. -/
def kanHofibRFiberIncl {X Y : SSet.{0}} (f : X ⟶ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌}
    (hf : f.app (op ⦋0⦌) x₀ = y₀) : kanLoopSpaceR Y y₀ ⟶ kanHofibR f y₀ :=
  (kanLoopRIsoHofibRFiber f hf).hom ≫ (kanFiber (kanHofibRProj f y₀) x₀).ι

/-- Connecting homomorphism `δ : π_{n+2}(Y, y₀) →* π_{n+1}(hofib_R f, *)`. -/
def kanHofibRDelta {X Y : SSet.{0}} [SSet.KanComplex X] [SSet.KanComplex Y]
    (f : X ⟶ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌} (hf : f.app (op ⦋0⦌) x₀ = y₀) (n : ℕ) :
    kanPi Y y₀ (n + 2) →* kanPi (kanHofibR f y₀) (kanHofibRBase f hf) (n + 1) :=
  (kanPiMonoidHom (kanHofibRFiberIncl f hf) (by apply Subtype.ext; exact Prod.ext (constSimplex_zero X x₀) rfl) n).comp
    (kanLoopRPiMulEquiv Y y₀ n).symm.toMonoidHom

/-- **Exactness at `hofib_R(f)`:** `p_*(x) = 1 ↔ x ∈ im(δ)`. -/
theorem kanHofibR_exact_at_hofib {X Y : SSet.{0}} [SSet.KanComplex X] [SSet.KanComplex Y]
    (f : X ⟶ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌} (hf : f.app (op ⦋0⦌) x₀ = y₀) (n : ℕ)
    (x : kanPi (kanHofibR f y₀) (kanHofibRBase f hf) (n + 1)) :
    kanPiMonoidHom (kanHofibRProj f y₀) (x₀ := kanHofibRBase f hf) (y₀ := x₀) rfl n x = 1 ↔
      ∃ y, kanHofibRDelta f hf n y = x := by
  refine (kanPi_exact_at_total (kanHofibRProj f y₀) (kanHofibRBase f hf) (n + 1) x).trans ⟨?_, ?_⟩
  · rintro ⟨u, hu⟩
    let u' : kanPi (kanLoopSpaceR Y y₀) (kanLoopRBase Y y₀) (n + 1) :=
      kanPiMap (kanLoopRIsoHofibRFiber f hf).inv (by apply Subtype.ext; rfl) (n + 1) u
    refine ⟨kanLoopRPiMulEquiv Y y₀ n u', ?_⟩
    change kanPiMap (kanHofibRFiberIncl f hf) _ (n + 1) ((kanLoopRPiMulEquiv Y y₀ n).symm (kanLoopRPiMulEquiv Y y₀ n u')) = x
    rw [MulEquiv.symm_apply_apply]
    have hhi : ((kanLoopRIsoHofibRFiber f hf).hom.app (op ⦋0⦌)) (kanLoopRBase Y y₀) =
        kanFiberBase (kanHofibRProj f y₀) (kanHofibRBase f hf) := by
      apply Subtype.ext; apply Subtype.ext; exact Prod.ext (constSimplex_zero X x₀) rfl
    refine (kanPiMap_comp (kanLoopRIsoHofibRFiber f hf).hom hhi
      (kanFiber (kanHofibRProj f y₀) x₀).ι rfl (n + 1) u').trans ?_
    have hcomp_id : ∀ (g : (kanFiber (kanHofibRProj f y₀) x₀ : SSet.{0}) ⟶ kanFiber (kanHofibRProj f y₀) x₀)
        (hg : g = 𝟙 _) (h0 : g.app (op ⦋0⦌) (kanFiberBase (kanHofibRProj f y₀) (kanHofibRBase f hf)) =
          kanFiberBase (kanHofibRProj f y₀) (kanHofibRBase f hf)),
        kanPiMap g h0 (n + 1) u = u := by rintro _ rfl _; exact kanPiMap_id _ _ _
    have hu' : kanPiMap (kanLoopRIsoHofibRFiber f hf).hom hhi (n + 1) u' = u := by
      refine (kanPiMap_comp (kanLoopRIsoHofibRFiber f hf).inv (by apply Subtype.ext; rfl)
        (kanLoopRIsoHofibRFiber f hf).hom hhi (n + 1) u).symm.trans ?_
      exact hcomp_id _ (kanLoopRIsoHofibRFiber f hf).inv_hom_id _
    rw [hu']; exact hu
  · rintro ⟨y, rfl⟩
    refine ⟨kanPiMap (kanLoopRIsoHofibRFiber f hf).hom
      (by apply Subtype.ext; apply Subtype.ext; exact Prod.ext (constSimplex_zero X x₀) rfl)
      (n + 1) ((kanLoopRPiMulEquiv Y y₀ n).symm y), ?_⟩
    exact (kanPiMap_comp _ _ _ _ _ _).symm

/-- **Exactness at `X`:** `f_*(x) = 1 ↔ x ∈ im(p_*)`. -/
theorem kanHofibR_exact_at_source {X Y : SSet.{0}} [SSet.KanComplex X] [SSet.KanComplex Y]
    (f : X ⟶ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌} (hf : f.app (op ⦋0⦌) x₀ = y₀) (n : ℕ)
    (x : kanPi X x₀ (n + 1)) :
    kanPiMonoidHom f hf n x = 1 ↔
      ∃ w, kanPiMonoidHom (kanHofibRProj f y₀) (x₀ := kanHofibRBase f hf) (y₀ := x₀) rfl n w = x := by
  constructor
  · refine Quot.inductionOn x fun α h => ?_
    obtain ⟨H, hHlast, hHne⟩ := (hasSingleFace_iff_eq_const (ptSimplexMap f hf α) (Fin.last (n + 2))).mpr h
    have hvlast : vertexLast (SSet.yonedaEquiv H) = y₀ :=
      vertexLast_of_δ_zero H (hHne 0 (Fin.ne_of_lt (by change 0 < n + 2; omega)))
    let γ : Δ[n + 1] ⟶ kanPathSpaceR Y y₀ := SSet.yonedaEquiv.symm ⟨SSet.yonedaEquiv H, hvlast⟩
    have hγ : (SSet.yonedaEquiv γ).1 = SSet.yonedaEquiv H :=
      congrArg Subtype.val (Equiv.apply_symm_apply (SSet.yonedaEquiv (X := kanPathSpaceR Y y₀)) _)
    have hsq : α.map ≫ f = γ ≫ kanPathProjR Y y₀ := SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp]; change SSet.yonedaEquiv (α.map ≫ f) = faceLast (SSet.yonedaEquiv γ).1
      rw [hγ]; have h1 := congrArg SSet.yonedaEquiv hHlast; rw [yonedaEquiv_δ_eq] at h1; exact h1.symm)
    let w : (kanHofibR f y₀).PtSimplex (n + 1) (kanHofibRBase f hf) :=
      ptSimplexOfFaces (ssetPullbackLift α.map γ hsq) fun j => by
        apply SSet.yonedaEquiv.injective
        refine (yonedaEquiv_δ_eq j (ssetPullbackLift α.map γ hsq)).trans (Eq.trans ?_ (yonedaEquiv_const _ _ _).symm)
        apply Subtype.ext; apply Prod.ext
        · have h1 := congrArg (fun g : (Δ[n] ⟶ X) => SSet.yonedaEquiv g) (SSet.PtSimplex.δ_map α j)
          rw [yonedaEquiv_δ_eq, yonedaEquiv_const] at h1; exact h1
        · apply Subtype.ext
          change Y.map (shiftMapR (SimplexCategory.δ j)).op (SSet.yonedaEquiv γ).1 =
            Y.map (shiftMapR (toZero ⦋n⦌)).op (KanLoop.constSimplex Y y₀ ⦋1⦌)
          rw [hγ, shiftMapR_δ, constSimplex_map]
          have h1 := congrArg SSet.yonedaEquiv (hHne j.castSucc (Fin.castSucc_lt_last j).ne)
          rwa [yonedaEquiv_δ_eq, yonedaEquiv_const] at h1
    exact ⟨kanPiMk w, congrArg kanPiMk (SSet.RelativeMorphism.ext rfl)⟩
  · rintro ⟨w, rfl⟩
    have hcomp : kanHofibRProj f y₀ ≫ f = ssetPullbackSnd f (kanPathProjR Y y₀) ≫ kanPathProjR Y y₀ := by ext q z; exact z.2
    have hp0 : (kanPathProjR Y y₀).app (op ⦋0⦌) (kanPathRBase Y y₀) = y₀ := by
      change faceLast (KanLoop.constSimplex Y y₀ ⦋1⦌) = y₀; rw [faceLast, constSimplex_map, constSimplex_zero]
    have h1 : kanPiMap (kanHofibRProj f y₀ ≫ f) hf (n + 1) w =
        kanPiMap (ssetPullbackSnd f (kanPathProjR Y y₀) ≫ kanPathProjR Y y₀) hp0 (n + 1) w := by
      have : ∀ (g₁ g₂ : kanHofibR f y₀ ⟶ Y) (_ : g₁ = g₂)
          (h1 : g₁.app (op ⦋0⦌) (kanHofibRBase f hf) = y₀) (h2 : g₂.app (op ⦋0⦌) (kanHofibRBase f hf) = y₀),
          kanPiMap g₁ h1 (n + 1) w = kanPiMap g₂ h2 (n + 1) w := by rintro _ _ rfl _ _; rfl
      exact this _ _ hcomp _ _
    have h2 : kanPiMap f hf (n + 1) (kanPiMap (kanHofibRProj f y₀) (y₀ := x₀) rfl (n + 1) w) =
        kanPiMap (kanPathProjR Y y₀) hp0 (n + 1) (kanPiMap (ssetPullbackSnd f (kanPathProjR Y y₀)) (y₀ := kanPathRBase Y y₀) rfl (n + 1) w) :=
      (kanPiMap_comp (kanHofibRProj f y₀) (y₀ := x₀) rfl f hf (n + 1) w).symm.trans
        (h1.trans (kanPiMap_comp (ssetPullbackSnd f (kanPathProjR Y y₀)) (y₀ := kanPathRBase Y y₀) rfl (kanPathProjR Y y₀) hp0 (n + 1) w))
    change kanPiMap f hf (n + 1) (kanPiMap (kanHofibRProj f y₀) (y₀ := x₀) rfl (n + 1) w) = 1
    have htriv : kanPiMap (ssetPullbackSnd f (kanPathProjR Y y₀)) (y₀ := kanPathRBase Y y₀) rfl (n + 1) w = 1 :=
      (kanPathSpaceR_pi_subsingleton Y y₀ (n + 1)).elim _ 1
    rw [h2, htriv]; exact (kanPiMonoidHom (kanPathProjR Y y₀) hp0 n).map_one

/-- **Exactness at `Y`:** `δ(y) = 1 ↔ y ∈ im(f_*)`. -/
theorem kanHofibR_exact_at_target {X Y : SSet.{0}} [SSet.KanComplex X] [SSet.KanComplex Y]
    (f : X ⟶ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌} (hf : f.app (op ⦋0⦌) x₀ = y₀) (n : ℕ)
    (y : kanPi Y y₀ (n + 2)) :
    kanHofibRDelta f hf n y = 1 ↔ ∃ x, kanPiMonoidHom f hf (n + 1) x = y := by
  refine Quot.inductionOn y fun γ => ?_
  let t := (kanLoopRPtSimplexEquiv Y y₀ (n + 1)).symm γ
  have hδ_eq : kanHofibRDelta f hf n (kanPiMk γ) =
      kanPiMk (ptSimplexMap (kanHofibRFiberIncl f hf) (by apply Subtype.ext; exact Prod.ext (constSimplex_zero X x₀) rfl) t) := by
    have hsymm : (kanLoopRPiMulEquiv Y y₀ n).symm (kanPiMk γ) = kanPiMk t :=
      (kanLoopRPiMulEquiv Y y₀ n).injective (by
        rw [MulEquiv.apply_symm_apply]
        exact (congrArg kanPiMk ((kanLoopRPtSimplexEquiv Y y₀ (n + 1)).apply_symm_apply γ)).symm)
    change kanPiMap (kanHofibRFiberIncl f hf) _ (n + 1) ((kanLoopRPiMulEquiv Y y₀ n).symm (kanPiMk γ)) = _
    rw [hsymm]; rfl
  change kanHofibRDelta f hf n (kanPiMk γ) = 1 ↔ ∃ x, kanPiMonoidHom f hf (n + 1) x = kanPiMk γ
  rw [hδ_eq]; constructor
  · intro h
    obtain ⟨W, hWlast, hWne⟩ := (hasSingleFace_iff_eq_const _ (Fin.last (n + 2))).mpr h
    let β : X.PtSimplex (n + 2) x₀ := ptSimplexOfFaces (W ≫ kanHofibRProj f y₀) fun j => by
      by_cases hj : j = Fin.last (n + 2)
      · subst hj; rw [← Category.assoc, hWlast]; ext q _; exact const_app_eq _ X x₀ q.unop _
      · rw [← Category.assoc, hWne j hj]; ext q _; exact const_app_eq _ X x₀ q.unop _
    refine ⟨kanPiMk β, (kanPiMk_eq_of_relStruct_last
      ({ map := SSet.yonedaEquiv.symm (SSet.yonedaEquiv (W ≫ ssetPullbackSnd f (kanPathProjR Y y₀))).1
         δ_castSucc_map := SSet.yonedaEquiv.injective (by
           rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
           have h1 := congrArg (fun g : (Δ[n + 1] ⟶ kanHofibR f y₀) => (SSet.yonedaEquiv g).1.2.1) hWlast
           rw [SSet.stdSimplex.yonedaEquiv_δ_comp] at h1
           change Y.map (SimplexCategory.δ (Fin.last (n + 2)).castSucc).op _ = _
           rw [← shiftMapR_δ]; exact h1.trans (by
             change (SSet.yonedaEquiv t.map).1.1 = SSet.yonedaEquiv γ.map
             exact congrArg (fun z : (kanLoopSpaceR Y y₀) _⦋n + 1⦌ => z.1.1)
               (Equiv.apply_symm_apply (SSet.yonedaEquiv (X := kanLoopSpaceR Y y₀)) _)))
         δ_succ_map := SSet.yonedaEquiv.injective (by
           rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
           exact (SSet.yonedaEquiv W).2.symm)
         δ_map_of_lt := fun j hj => SSet.yonedaEquiv.injective (by
           rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, yonedaEquiv_const]
           have hlt : j.castPred (Fin.ne_of_lt (by change j.1 < n + 3; omega)) ≠ Fin.last (n + 2) := by
             intro heq; have := congrArg Fin.val heq; simp [Fin.last] at this; have : j.1 < n + 2 := hj; omega
           have h1 := congrArg (fun g : (Δ[n + 1] ⟶ kanHofibR f y₀) => (SSet.yonedaEquiv g).1.2.1) (hWne _ hlt)
           rw [SSet.stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_const] at h1
           have hjeq : j = (j.castPred (Fin.ne_of_lt (by change j.1 < n + 3; omega))).castSucc := Fin.ext rfl
           change Y.map (SimplexCategory.δ j).op _ = _; rw [hjeq, ← shiftMapR_δ]
           exact h1.trans (by
             change Y.map (shiftMapR (toZero ⦋n + 1⦌)).op (KanLoop.constSimplex Y y₀ ⦋1⦌) = _; rw [constSimplex_map]))
         δ_map_of_gt := fun j hj => by
           exfalso; have := j.2; have : n + 3 < j.1 := by simpa [Fin.lt_def, Fin.last] using hj
           omega } : SSet.PtSimplex.RelStruct γ (ptSimplexMap f hf β) (Fin.last (n + 2)))).symm⟩
  · rintro ⟨x, hx⟩
    refine Quot.inductionOn x (fun β hβ => ?_) hx
    have hfβ_base : (kanHofibRFiberIncl f hf).app (op ⦋0⦌) (kanLoopRBase Y y₀) = kanHofibRBase f hf := by
      apply Subtype.ext; exact Prod.ext (constSimplex_zero X x₀) rfl
    suffices h1 : kanPiMk (ptSimplexMap (kanHofibRFiberIncl f hf) hfβ_base
        ((kanLoopRPtSimplexEquiv Y y₀ (n + 1)).symm (ptSimplexMap f hf β))) = 1 by
      have ht : kanPiMk t = kanPiMk ((kanLoopRPtSimplexEquiv Y y₀ (n + 1)).symm (ptSimplexMap f hf β)) :=
        (kanLoopRPiMulEquiv Y y₀ n).injective (by
          change kanPiMk (kanLoopRPtSimplexEquiv Y y₀ (n + 1) t) =
            kanPiMk (kanLoopRPtSimplexEquiv Y y₀ (n + 1) ((kanLoopRPtSimplexEquiv Y y₀ (n + 1)).symm (ptSimplexMap f hf β)))
          rw [Equiv.apply_symm_apply (kanLoopRPtSimplexEquiv Y y₀ (n + 1)) γ,
            Equiv.apply_symm_apply (kanLoopRPtSimplexEquiv Y y₀ (n + 1)) (ptSimplexMap f hf β)]
          exact hβ.symm)
      exact (congrArg (kanPiMap (kanHofibRFiberIncl f hf) hfβ_base (n + 1)) ht).trans h1
    let Γ_raw : Y _⦋n + 3⦌ := Y.map (SimplexCategory.σ (Fin.last (n + 2))).op (SSet.yonedaEquiv (β.map ≫ f))
    have hΓ_vlast : vertexLast Γ_raw = y₀ := by
      rw [vertexLast, ← Functor.map_comp_apply, ← op_comp]
      have hfac : fromLast ⦋n + 2⦌ ≫ SimplexCategory.σ (Fin.last (n + 2)) = fromLast ⦋n + 1⦌ := by
        ext i; fin_cases i
        change ((Fin.last (n + 2)).predAbove (Fin.last (n + 3))).1 = n + 2
        rw [Fin.predAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last _)]; simp [Fin.last]
      rw [hfac]
      exact vertexLast_of_δ_zero (ptSimplexMap f hf β).map ((ptSimplexMap f hf β).δ_map 0)
    let Γ : Δ[n + 2] ⟶ kanPathSpaceR Y y₀ := SSet.yonedaEquiv.symm ⟨Γ_raw, hΓ_vlast⟩
    have hΓ : (SSet.yonedaEquiv Γ).1 = Γ_raw :=
      congrArg Subtype.val (Equiv.apply_symm_apply (SSet.yonedaEquiv (X := kanPathSpaceR Y y₀)) _)
    have hsq : β.map ≫ f = Γ ≫ kanPathProjR Y y₀ := SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp]; change SSet.yonedaEquiv (β.map ≫ f) = faceLast (SSet.yonedaEquiv Γ).1
      rw [hΓ]; change SSet.yonedaEquiv (β.map ≫ f) = Y.map (SimplexCategory.δ (Fin.last (n + 3))).op Γ_raw
      rw [← Functor.map_comp_apply, ← op_comp,
        show Fin.last (n + 3) = (Fin.last (n + 2)).succ from rfl, SimplexCategory.δ_comp_σ_succ, op_id, Y.map_id]; rfl)
    refine (hasSingleFace_iff_eq_const _ (Fin.last (n + 2))).mp
      ⟨ssetPullbackLift β.map Γ hsq, ?_, fun j hj => ?_⟩
    · apply SSet.yonedaEquiv.injective
      refine (yonedaEquiv_δ_eq (Fin.last (n + 2)) (ssetPullbackLift β.map Γ hsq)).trans (Eq.trans ?_ (SSet.yonedaEquiv_comp _ _).symm)
      apply Subtype.ext; apply Prod.ext
      · have h1 := congrArg SSet.yonedaEquiv (SSet.PtSimplex.δ_map β (Fin.last (n + 2)))
        rwa [yonedaEquiv_δ_eq, yonedaEquiv_const] at h1
      · apply Subtype.ext
        change Y.map (shiftMapR (SimplexCategory.δ (Fin.last (n + 2)))).op (SSet.yonedaEquiv Γ).1 = _
        rw [hΓ, shiftMapR_δ, ← Functor.map_comp_apply, ← op_comp, SimplexCategory.δ_comp_σ_self, op_id, Y.map_id]
        have hsymm : (SSet.yonedaEquiv ((kanLoopRPtSimplexEquiv Y y₀ (n + 1)).symm (ptSimplexMap f hf β)).map).1.1 =
            SSet.yonedaEquiv (ptSimplexMap f hf β).map :=
          congrArg (fun z : (kanLoopSpaceR Y y₀) _⦋n + 1⦌ => z.1.1)
            (Equiv.apply_symm_apply (SSet.yonedaEquiv (X := kanLoopSpaceR Y y₀)) _)
        exact hsymm.symm
    · apply SSet.yonedaEquiv.injective
      refine (yonedaEquiv_δ_eq j (ssetPullbackLift β.map Γ hsq)).trans (Eq.trans ?_ (yonedaEquiv_const _ _ _).symm)
      apply Subtype.ext; apply Prod.ext
      · have h1 := congrArg SSet.yonedaEquiv (SSet.PtSimplex.δ_map β j)
        rwa [yonedaEquiv_δ_eq, yonedaEquiv_const] at h1
      · apply Subtype.ext
        change Y.map (shiftMapR (SimplexCategory.δ j)).op (SSet.yonedaEquiv Γ).1 =
          Y.map (shiftMapR (toZero ⦋n + 1⦌)).op (KanLoop.constSimplex Y y₀ ⦋1⦌)
        let j' : Fin (n + 2) := j.castPred hj
        have hj'eq : j = j'.castSucc := (Fin.castSucc_castPred j hj).symm
        rw [hΓ, hj'eq, shiftMapR_δ, constSimplex_map, ← Functor.map_comp_apply, ← op_comp,
          show Fin.last (n + 2) = (Fin.last (n + 1)).succ from rfl,
          SimplexCategory.δ_comp_σ_of_le (i := j'.castSucc) (j := Fin.last (n + 1))
            (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last _)), op_comp, Y.map_comp]
        have hβj := congrArg SSet.yonedaEquiv ((ptSimplexMap f hf β).δ_map j'.castSucc)
        rw [yonedaEquiv_δ_eq, yonedaEquiv_const] at hβj
        change Y.map (SimplexCategory.σ (Fin.last (n + 1))).op (Y.δ j'.castSucc (SSet.yonedaEquiv (ptSimplexMap f hf β).map)) = _
        rw [hβj, constSimplex_map]

end HofibExact

/-! ### 3. Loop-Spectrum Structure Map on Homotopy Fibers -/

section HofibLoopStruct

/-- Loop structure map `hofib_R(f) ⟶ Ω_L(hofib_R(f'))` induced by a commutative loop square. -/
def kanHofibRStructMap {X Y X' Y' : SSet.{0}} {y₀ : Y _⦋0⦌} {x₀' : X' _⦋0⦌} {y₀' : Y' _⦋0⦌}
    (f : X ⟶ Y) (f' : X' ⟶ Y') (hf' : f'.app (op ⦋0⦌) x₀' = y₀') (σX : X ⟶ kanLoopSpace X' x₀')
    (σY : Y ⟶ kanLoopSpace Y' y₀') (hσY : σY.app (op ⦋0⦌) y₀ = kanLoopBase Y' y₀')
    (hcomm : σX ≫ kanLoopMap f' hf' = f ≫ σY) :
    kanHofibR f y₀ ⟶ kanLoopSpace (kanHofibR f' y₀') (kanHofibRBase f' hf') where
  app q := TypeCat.ofHom fun z =>
    let e' := σX.app q z.1.1
    let γ' := (kanPathSpaceRMap σY hσY ≫ kanPathRLoopComm Y' y₀').app q z.1.2
    ⟨⟨(e'.1, γ'.1), by
        have h1 := congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app hcomm q) z.1.1)
        have h2 := congrArg Subtype.val (congrArg (σY.app q) z.2)
        have h3 := congrArg Subtype.val (ConcreteCategory.congr_hom
          (NatTrans.congr_app (kanPathRLoopComm_proj Y' y₀') q) ((kanPathSpaceRMap σY hσY).app q z.1.2))
        have hnat := ConcreteCategory.congr_hom (σY.naturality (SimplexCategory.δ (Fin.last (q.unop.len + 1))).op) z.1.2.1
        exact h1.trans (h2.trans ((congrArg Subtype.val hnat).trans h3.symm))⟩,
     Subtype.ext (Prod.ext e'.2.1 γ'.2.1), Subtype.ext (Prod.ext e'.2.2 γ'.2.2)⟩
  naturality _ _ φ := by
    ext z; apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · exact congrArg Subtype.val (ConcreteCategory.congr_hom (σX.naturality φ) z.1.1)
    · exact congrArg (fun u : (kanLoopSpace (kanPathSpaceR Y' y₀') (kanPathRBase Y' y₀')).obj _ => u.1)
        (ConcreteCategory.congr_hom ((kanPathSpaceRMap σY hσY ≫ kanPathRLoopComm Y' y₀').naturality φ) z.1.2)

lemma kanHofibRStructMap_base {X Y X' Y' : SSet.{0}} {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌} {x₀' : X' _⦋0⦌} {y₀' : Y' _⦋0⦌}
    (f : X ⟶ Y) (hf : f.app (op ⦋0⦌) x₀ = y₀) (f' : X' ⟶ Y') (hf' : f'.app (op ⦋0⦌) x₀' = y₀')
    (σX : X ⟶ kanLoopSpace X' x₀') (hσX : σX.app (op ⦋0⦌) x₀ = kanLoopBase X' x₀')
    (σY : Y ⟶ kanLoopSpace Y' y₀') (hσY : σY.app (op ⦋0⦌) y₀ = kanLoopBase Y' y₀')
    (hcomm : σX ≫ kanLoopMap f' hf' = f ≫ σY) :
    (kanHofibRStructMap f f' hf' σX σY hσY hcomm).app (op ⦋0⦌) (kanHofibRBase f hf) =
      kanLoopBase (kanHofibR f' y₀') (kanHofibRBase f' hf') := by
  apply Subtype.ext; apply Subtype.ext; apply Prod.ext
  · exact congrArg Subtype.val hσX
  · apply Subtype.ext
    have hnat := ConcreteCategory.congr_hom (σY.naturality (toZero ⦋1⦌).op) y₀
    refine (congrArg Subtype.val (hnat.trans (congrArg ((kanLoopSpace Y' y₀').map (toZero ⦋1⦌).op) hσY))).trans ?_
    change Y'.map (shiftMap (toZero ⦋1⦌)).op (KanLoop.constSimplex Y' y₀' ⦋1⦌) =
      Y'.map (shiftMapR (toZero ⦋1⦌)).op (KanLoop.constSimplex Y' y₀' ⦋1⦌)
    rw [constSimplex_map, constSimplex_map]

lemma kanHofibRStructMap_proj {X Y X' Y' : SSet.{0}} {y₀ : Y _⦋0⦌} {x₀' : X' _⦋0⦌} {y₀' : Y' _⦋0⦌}
    (f : X ⟶ Y) (f' : X' ⟶ Y') (hf' : f'.app (op ⦋0⦌) x₀' = y₀') (σX : X ⟶ kanLoopSpace X' x₀')
    (σY : Y ⟶ kanLoopSpace Y' y₀') (hσY : σY.app (op ⦋0⦌) y₀ = kanLoopBase Y' y₀')
    (hcomm : σX ≫ kanLoopMap f' hf' = f ≫ σY) :
    kanHofibRStructMap f f' hf' σX σY hσY hcomm ≫ kanLoopMap (kanHofibRProj f' y₀') rfl =
      kanHofibRProj f y₀ ≫ σX := by ext q z; rfl

/-- Strict commutation of `kanHofibRDelta` with loop stabilization `kanLoopPiMulEquiv ∘ σ_*`. -/
theorem kanHofibRDelta_natural_loop {X Y X' Y' : SSet.{0}} [SSet.KanComplex X] [SSet.KanComplex Y]
    [SSet.KanComplex X'] [SSet.KanComplex Y'] {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌} {x₀' : X' _⦋0⦌} {y₀' : Y' _⦋0⦌}
    (f : X ⟶ Y) (hf : f.app (op ⦋0⦌) x₀ = y₀) (f' : X' ⟶ Y') (hf' : f'.app (op ⦋0⦌) x₀' = y₀')
    (σX : X ⟶ kanLoopSpace X' x₀') (hσX : σX.app (op ⦋0⦌) x₀ = kanLoopBase X' x₀')
    (σY : Y ⟶ kanLoopSpace Y' y₀') (hσY : σY.app (op ⦋0⦌) y₀ = kanLoopBase Y' y₀')
    (hcomm : σX ≫ kanLoopMap f' hf' = f ≫ σY) (n : ℕ) (y : kanPi Y y₀ (n + 2)) :
    kanLoopPiMulEquiv (kanHofibR f' y₀') (kanHofibRBase f' hf') n
      (kanPiMonoidHom (kanHofibRStructMap f f' hf' σX σY hσY hcomm)
        (kanHofibRStructMap_base f hf f' hf' σX hσX σY hσY hcomm) n (kanHofibRDelta f hf n y)) =
    kanHofibRDelta f' hf' (n + 1) (kanLoopPiMulEquiv Y' y₀' (n + 1) (kanPiMonoidHom σY hσY (n + 1) y)) := by
  refine Quot.inductionOn y fun γ => ?_
  have hL_symm : (kanLoopRPiMulEquiv Y y₀ n).symm (kanPiMk γ) = kanPiMk ((kanLoopRPtSimplexEquiv Y y₀ (n + 1)).symm γ) :=
    (kanLoopRPiMulEquiv Y y₀ n).injective (by
      rw [MulEquiv.apply_symm_apply]; exact (congrArg kanPiMk ((kanLoopRPtSimplexEquiv Y y₀ (n + 1)).apply_symm_apply γ)).symm)
  let γ' := kanLoopPtSimplexEquiv Y' y₀' (n + 2) (ptSimplexMap σY hσY γ)
  have hR_symm : (kanLoopRPiMulEquiv Y' y₀' (n + 1)).symm (kanPiMk γ') =
      kanPiMk ((kanLoopRPtSimplexEquiv Y' y₀' (n + 2)).symm γ') :=
    (kanLoopRPiMulEquiv Y' y₀' (n + 1)).injective (by
      rw [MulEquiv.apply_symm_apply]; exact (congrArg kanPiMk ((kanLoopRPtSimplexEquiv Y' y₀' (n + 2)).apply_symm_apply γ')).symm)
  change kanLoopPiEquiv _ _ (n + 1) (kanPiMap _ _ (n + 1)
      (kanPiMap (kanHofibRFiberIncl f hf) _ (n + 1) ((kanLoopRPiMulEquiv Y y₀ n).symm (kanPiMk γ)))) =
    kanPiMap (kanHofibRFiberIncl f' hf') _ (n + 2) ((kanLoopRPiMulEquiv Y' y₀' (n + 1)).symm (kanPiMk γ'))
  rw [hL_symm, hR_symm]
  refine congrArg kanPiMk (SSet.RelativeMorphism.ext (SSet.yonedaEquiv.injective ?_))
  have hL : SSet.yonedaEquiv ((kanLoopPtSimplexEquiv (kanHofibR f' y₀') (kanHofibRBase f' hf') (n + 1)
      (ptSimplexMap (kanHofibRStructMap f f' hf' σX σY hσY hcomm) (kanHofibRStructMap_base f hf f' hf' σX hσX σY hσY hcomm)
        (ptSimplexMap (kanHofibRFiberIncl f hf) (by apply Subtype.ext; exact Prod.ext (constSimplex_zero X x₀) rfl)
          ((kanLoopRPtSimplexEquiv Y y₀ (n + 1)).symm γ)))).map) =
      (SSet.yonedaEquiv ((((kanLoopRPtSimplexEquiv Y y₀ (n + 1)).symm γ).map ≫ kanHofibRFiberIncl f hf) ≫
        kanHofibRStructMap f f' hf' σX σY hσY hcomm)).1 := Equiv.apply_symm_apply SSet.yonedaEquiv _
  have hR : SSet.yonedaEquiv (ptSimplexMap (kanHofibRFiberIncl f' hf') (y₀ := kanHofibRBase f' hf')
      (by apply Subtype.ext; exact Prod.ext (constSimplex_zero X' x₀') rfl)
      ((kanLoopRPtSimplexEquiv Y' y₀' (n + 2)).symm γ')).map =
      (kanHofibRFiberIncl f' hf').app (op ⦋n + 2⦌) (SSet.yonedaEquiv ((kanLoopRPtSimplexEquiv Y' y₀' (n + 2)).symm γ').map) :=
    SSet.yonedaEquiv_comp _ _
  refine hL.trans (Eq.trans (Subtype.ext (Prod.ext ?_ ?_)) hR.symm)
  · rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
    change (σX.app (op ⦋n + 1⦌) (KanLoop.constSimplex X x₀ ⦋n + 1⦌)).1 = KanLoop.constSimplex X' x₀' ⦋n + 2⦌
    have hnat := ConcreteCategory.congr_hom (σX.naturality (toZero ⦋n + 1⦌).op) x₀
    exact (congrArg Subtype.val (hnat.trans (congrArg ((kanLoopSpace X' x₀').map (toZero ⦋n + 1⦌).op) hσX))).trans
      (constSimplex_map X' x₀' (shiftMap (toZero ⦋n + 1⦌)))
  · apply Subtype.ext; rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
    change (σY.app (op ⦋n + 2⦌) (SSet.yonedaEquiv ((kanLoopRPtSimplexEquiv Y y₀ (n + 1)).symm γ).map).1.1).1 =
      (SSet.yonedaEquiv ((kanLoopRPtSimplexEquiv Y' y₀' (n + 2)).symm γ').map).1.1
    have h1 : (SSet.yonedaEquiv ((kanLoopRPtSimplexEquiv Y y₀ (n + 1)).symm γ).map).1.1 = SSet.yonedaEquiv γ.map :=
      congrArg (fun z : (kanLoopSpaceR Y y₀) _⦋n + 1⦌ => z.1.1) (Equiv.apply_symm_apply (SSet.yonedaEquiv (X := kanLoopSpaceR Y y₀)) _)
    have h2 : (SSet.yonedaEquiv ((kanLoopRPtSimplexEquiv Y' y₀' (n + 2)).symm γ').map).1.1 = SSet.yonedaEquiv γ'.map :=
      congrArg (fun z : (kanLoopSpaceR Y' y₀') _⦋n + 2⦌ => z.1.1) (Equiv.apply_symm_apply (SSet.yonedaEquiv (X := kanLoopSpaceR Y' y₀')) _)
    have h3 : SSet.yonedaEquiv γ'.map = (SSet.yonedaEquiv (γ.map ≫ σY)).1 := Equiv.apply_symm_apply SSet.yonedaEquiv _
    rw [h1, h2, h3, SSet.yonedaEquiv_comp]

/-- Concrete sanity check: `hofib_R(𝟙 K(𝔽₂, 1))` has trivial `π_1` by exactness of `hofib_R`. -/
theorem kanSpectrumHofib_sanity :
    ∀ x : kanPi (kanHofibR (𝟙 (simplicialEM (ZMod 2) 1)) (simplicialEMBase (ZMod 2) 1))
        (kanHofibRBase (𝟙 (simplicialEM (ZMod 2) 1)) rfl) 1, x = 1 := fun x => by
  have hp1 := (kanHofibR_exact_at_source (𝟙 (simplicialEM (ZMod 2) 1)) rfl 0 _).mpr ⟨x, rfl⟩
  have hp : kanPiMonoidHom (kanHofibRProj (𝟙 (simplicialEM (ZMod 2) 1)) (simplicialEMBase (ZMod 2) 1)) rfl 0 x = 1 :=
    (kanPiMap_id _ _ _).symm.trans hp1
  obtain ⟨y, rfl⟩ := (kanHofibR_exact_at_hofib (𝟙 (simplicialEM (ZMod 2) 1)) rfl 0 x).mp hp
  exact (kanHofibR_exact_at_target (𝟙 (simplicialEM (ZMod 2) 1)) rfl 0 y).mpr ⟨y, kanPiMap_id _ _ _⟩

end HofibLoopStruct

end SymmetryPhysics.Topology.GeometricBordism.KanSpectrumHofib
