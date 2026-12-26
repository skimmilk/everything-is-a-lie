/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.KanLoopSpace
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.KanHomotopyGroups

/-!
# Simplicial Loop Isomorphism and Right Path Space

Provides the loop-homotopy isomorphism and right décalage path space for Kan complexes:

1. **Left loop isomorphism (`kanLoopPiEquiv`, `kanLoopPiMulEquiv`, `kanLoopPiEquiv_natural`):**
   canonical group isomorphism `π_{n+1}(Ω_L X, *) ≃* π_{n+2}(X, x₀)`, natural in pointed maps.
2. **Right path space (`kanPathSpaceR`, `kanPathProjR`, `fibration_kanPathProjR`,
   `kanPathSpaceR_pi_subsingleton`):** right décalage path space whose projection `P_R X ⟶ X`
   is a Mathlib Kan `Fibration` and whose homotopy groups all vanish.
3. **Strict left-right commutation (`kanPathRLoopComm`, `kanPathRLoopComm_proj`):**
   `P_R(Ω_L Y) ⟶ Ω_L(P_R Y)` acts as the identity on underlying `(q + 2)`-simplices.
-/

noncomputable section

open CategoryTheory Opposite Simplicial HomotopicalAlgebra
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEMLoop
open SymmetryPhysics.Topology.GeometricBordism.KanLoop
open SymmetryPhysics.Topology.GeometricBordism.KanHomotopy
open scoped SSet.modelCategoryQuillen

namespace SymmetryPhysics.Topology.GeometricBordism.KanLoopPi

/-! ### 1. Left Loop Homotopy-Group Isomorphism `π_{n+1}(Ω_L X) ≃* π_{n+2}(X)` -/

section LeftLoopPi

private lemma yoneda_kanLoop_δ {X : SSet.{0}} {x₀ : X _⦋0⦌} {m : ℕ}
    (u : Δ[m + 1] ⟶ kanLoopSpace X x₀) (j : Fin (m + 2)) :
    (SSet.yonedaEquiv (SSet.stdSimplex.δ j ≫ u)).1 = X.δ j.succ (SSet.yonedaEquiv u).1 := by
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp]
  change X.map (shiftMap (SimplexCategory.δ j)).op (SSet.yonedaEquiv u).1 = _; rw [shiftMap_δ]; rfl

private lemma yoneda_kanLoop_const {X : SSet.{0}} {x₀ : X _⦋0⦌} (m : ℕ) :
    (SSet.yonedaEquiv (SSet.const (kanLoopBase X x₀) : Δ[m] ⟶ kanLoopSpace X x₀)).1 =
      KanLoop.constSimplex X x₀ ⦋m + 1⦌ := by
  rw [yonedaEquiv_const]
  change X.map (shiftMap (toZero ⦋m⦌)).op (KanLoop.constSimplex X x₀ ⦋1⦌) = _; rw [constSimplex_map]

private lemma loopSimplex_to_X_δ_zero {X : SSet.{0}} {x₀ : X _⦋0⦌} {m : ℕ}
    (u : Δ[m] ⟶ kanLoopSpace X x₀) :
    SSet.stdSimplex.δ (0 : Fin (m + 2)) ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv u).1 = SSet.const x₀ := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, yonedaEquiv_const]
  exact (SSet.yonedaEquiv u).2.2

private lemma loopSimplex_to_X_δ_succ {X : SSet.{0}} {x₀ : X _⦋0⦌} {m : ℕ}
    (u : Δ[m + 1] ⟶ kanLoopSpace X x₀) (j : Fin (m + 2)) :
    SSet.stdSimplex.δ j.succ ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv u).1 =
      SSet.yonedaEquiv.symm (SSet.yonedaEquiv (SSet.stdSimplex.δ j ≫ u)).1 := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact (yoneda_kanLoop_δ u j).symm

/-- Canonical bijection `π_m(Ω_L X, *) ≃ π_{m+1}(X, x₀)` for any Kan complex `X` and `m : ℕ`. -/
def kanLoopPiEquiv (X : SSet.{0}) [SSet.KanComplex X] (x₀ : X _⦋0⦌) (m : ℕ) :
    kanPi (kanLoopSpace X x₀) (kanLoopBase X x₀) m ≃ kanPi X x₀ (m + 1) :=
  Equiv.ofBijective
    (Quot.lift (fun s => kanPiMk (kanLoopPtSimplexEquiv X x₀ m s)) fun s₁ s₂ ⟨H⟩ => by
      obtain ⟨R⟩ := homotopy_to_relStruct_last H
      refine kanPiMk_eq_of_relStruct_last
        { map := SSet.yonedaEquiv.symm (SSet.yonedaEquiv R.map).1
          δ_castSucc_map := by have h1 := loopSimplex_to_X_δ_succ R.map (Fin.last m).castSucc; rwa [R.δ_castSucc_map] at h1
          δ_succ_map := by have h1 := loopSimplex_to_X_δ_succ R.map (Fin.last m).succ; rwa [R.δ_succ_map] at h1
          δ_map_of_lt := fun j hj => by
            refine Fin.cases (fun _ => loopSimplex_to_X_δ_zero R.map) (fun i hi => ?_) j hj
            have h1 := loopSimplex_to_X_δ_succ R.map i
            rw [R.δ_map_of_lt i (by simpa [Fin.lt_def, Fin.last] using hi), yoneda_kanLoop_const] at h1
            exact h1.trans (SSet.yonedaEquiv.injective (by rw [Equiv.apply_symm_apply, yonedaEquiv_const]))
          δ_map_of_gt := fun j hj => by
            exfalso; have := j.2; have : m + 2 < j.1 := by simpa [Fin.lt_def, Fin.last] using hj
            omega })
    ⟨fun a b => Quot.inductionOn a fun s₁ => Quot.inductionOn b fun s₂ h => by
      obtain ⟨R⟩ := kanPiMk_eq_iff.mp h
      have hv0 : vertexZero (SSet.yonedaEquiv R.map) = x₀ := by
        let z0 : ⦋0⦌ ⟶ ⦋m + 1⦌ := SimplexCategory.mkHom ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
        have hfac : fromZero ⦋m + 1⦌ = z0 ≫ SimplexCategory.δ (Fin.last (m + 2)) := by
          ext i; fin_cases i
          exact congrArg Fin.val (Fin.succAbove_of_castSucc_lt (Fin.last (m + 2)) 0 (by change 0 < m + 2; omega)).symm
        have hlast : X.δ (Fin.last (m + 2)) (SSet.yonedaEquiv R.map) = (SSet.yonedaEquiv s₂.map).1 := by
          have h1 := congrArg SSet.yonedaEquiv R.δ_succ_map
          rw [SSet.stdSimplex.yonedaEquiv_δ_comp] at h1
          exact h1.trans (Equiv.apply_symm_apply SSet.yonedaEquiv (SSet.yonedaEquiv s₂.map).1)
        rw [vertexZero, hfac, op_comp, X.map_comp]
        change X.map z0.op (X.δ (Fin.last (m + 2)) (SSet.yonedaEquiv R.map)) = x₀
        rw [hlast]; exact (SSet.yonedaEquiv s₂.map).2.1
      have hf0 : faceZero (SSet.yonedaEquiv R.map) = KanLoop.constSimplex X x₀ ⦋m + 1⦌ := by
        have h1 := congrArg SSet.yonedaEquiv (R.δ_map_of_lt 0 (by change 0 < m + 1; omega))
        rwa [SSet.stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_const] at h1
      let R' : Δ[m + 1] ⟶ kanLoopSpace X x₀ := SSet.yonedaEquiv.symm ⟨SSet.yonedaEquiv R.map, hv0, hf0⟩
      have hR' : (SSet.yonedaEquiv R').1 = SSet.yonedaEquiv R.map :=
        congrArg Subtype.val (Equiv.apply_symm_apply (SSet.yonedaEquiv (X := kanLoopSpace X x₀)) _)
      refine kanPiMk_eq_of_relStruct_last
        { map := R'
          δ_castSucc_map := SSet.yonedaEquiv.injective (Subtype.ext (by
            rw [yoneda_kanLoop_δ, hR']
            have h1 := congrArg SSet.yonedaEquiv R.δ_castSucc_map
            rw [SSet.stdSimplex.yonedaEquiv_δ_comp] at h1
            exact h1.trans (Equiv.apply_symm_apply SSet.yonedaEquiv (SSet.yonedaEquiv s₁.map).1)))
          δ_succ_map := SSet.yonedaEquiv.injective (Subtype.ext (by
            rw [yoneda_kanLoop_δ, hR']
            have h1 := congrArg SSet.yonedaEquiv R.δ_succ_map
            rw [SSet.stdSimplex.yonedaEquiv_δ_comp] at h1
            exact h1.trans (Equiv.apply_symm_apply SSet.yonedaEquiv (SSet.yonedaEquiv s₂.map).1)))
          δ_map_of_lt := fun j hj => SSet.yonedaEquiv.injective (Subtype.ext (by
            rw [yoneda_kanLoop_δ, hR', yoneda_kanLoop_const]
            have h1 := congrArg SSet.yonedaEquiv (R.δ_map_of_lt j.succ (by simpa [Fin.lt_def, Fin.last] using hj))
            rwa [SSet.stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_const] at h1))
          δ_map_of_gt := fun j hj => by
            exfalso; have := j.2; have : m + 1 < j.1 := by simpa [Fin.lt_def, Fin.last] using hj
            omega },
     fun b => Quot.inductionOn b fun t =>
       ⟨kanPiMk ((kanLoopPtSimplexEquiv X x₀ m).symm t),
         congrArg kanPiMk ((kanLoopPtSimplexEquiv X x₀ m).apply_symm_apply t)⟩⟩

/-- Canonical group isomorphism `π_{n+1}(Ω_L X, *) ≃* π_{n+2}(X, x₀)` for every `n : ℕ`. -/
def kanLoopPiMulEquiv (X : SSet.{0}) [SSet.KanComplex X] (x₀ : X _⦋0⦌) (n : ℕ) :
    kanPi (kanLoopSpace X x₀) (kanLoopBase X x₀) (n + 1) ≃* kanPi X x₀ (n + 2) :=
  { kanLoopPiEquiv X x₀ (n + 1) with
    map_mul' := fun a b => Quot.inductionOn a fun s => Quot.inductionOn b fun t => by
      obtain ⟨st, ⟨M⟩⟩ := exists_mulStruct s t
      change kanLoopPiEquiv X x₀ (n + 1) (kanPiMk s * kanPiMk t) =
        kanPiMk (kanLoopPtSimplexEquiv X x₀ (n + 1) s) * kanPiMk (kanLoopPtSimplexEquiv X x₀ (n + 1) t)
      rw [kanPi_mul_eq_of_mulStruct M]
      refine (kanPi_mul_eq_of_mulStruct
        ({ map := SSet.yonedaEquiv.symm (SSet.yonedaEquiv M.map).1
           δ_castSucc_castSucc_map := by
             have h := loopSimplex_to_X_δ_succ M.map (Fin.last n).castSucc.castSucc
             rwa [M.δ_castSucc_castSucc_map] at h
           δ_succ_castSucc_map := by
             have h := loopSimplex_to_X_δ_succ M.map (Fin.last n).castSucc.succ
             rw [M.δ_succ_castSucc_map] at h
             have hidx : (Fin.last (n + 1)).castSucc.succ = (Fin.last n).castSucc.succ.succ := Fin.ext (by simp [Fin.last])
             rw [hidx]; exact h
           δ_succ_succ_map := by
             have h := loopSimplex_to_X_δ_succ M.map (Fin.last n).succ.succ
             rwa [M.δ_succ_succ_map] at h
           δ_map_of_lt := fun j hj => by
             refine Fin.cases (fun _ => loopSimplex_to_X_δ_zero M.map) (fun i hi => ?_) j hj
             have h1 := loopSimplex_to_X_δ_succ M.map i
             rw [M.δ_map_of_lt i (by simpa [Fin.lt_def, Fin.last] using hi), yoneda_kanLoop_const] at h1
             exact h1.trans (SSet.yonedaEquiv.injective (by rw [Equiv.apply_symm_apply, yonedaEquiv_const]))
           δ_map_of_gt := fun j hj => by
             exfalso; have := j.2; have : n + 3 < j.1 := by simpa [Fin.lt_def, Fin.last] using hj
             omega } :
          SSet.PtSimplex.MulStruct (kanLoopPtSimplexEquiv X x₀ (n + 1) s)
            (kanLoopPtSimplexEquiv X x₀ (n + 1) t) (kanLoopPtSimplexEquiv X x₀ (n + 1) st)
            (Fin.last (n + 1)))).symm }

lemma kanLoopPiEquiv_natural {X Y : SSet.{0}} [SSet.KanComplex X] [SSet.KanComplex Y]
    (f : X ⟶ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌} (hf : f.app (op ⦋0⦌) x₀ = y₀) (m : ℕ)
    (a : kanPi (kanLoopSpace X x₀) (kanLoopBase X x₀) m) :
    kanLoopPiEquiv Y y₀ m (kanPiMap (kanLoopMap f hf) (by
      apply Subtype.ext; exact (ConcreteCategory.congr_hom (f.naturality (toZero ⦋1⦌).op) x₀).trans
        (congrArg (Y.map (toZero ⦋1⦌).op) hf)) m a) =
    kanPiMap f hf (m + 1) (kanLoopPiEquiv X x₀ m a) :=
  Quot.inductionOn a fun s => congrArg kanPiMk (SSet.RelativeMorphism.ext (SSet.yonedaEquiv.injective (by
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (s.map ≫ kanLoopMap f hf)).1) =
      SSet.yonedaEquiv (SSet.yonedaEquiv.symm (SSet.yonedaEquiv s.map).1 ≫ f)
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl)))

end LeftLoopPi

/-! ### 2. Right Path Space `P_R(X, x₀)` and Strict `Ω_L` Commutation -/

section RightPathSpace

/-- Right décalage map `shiftMapR φ : ⦋p + 1⦌ ⟶ ⦋q + 1⦌` fixing the last vertex. -/
def shiftMapR {p q : SimplexCategory} (φ : p ⟶ q) : shiftObj p ⟶ shiftObj q :=
  SimplexCategory.mkHom
    ⟨Fin.lastCases (Fin.last (q.len + 1)) (fun i => (φ.toOrderHom i).castSucc),
     fun a b hab => by
       refine Fin.lastCases ?_ (fun i => ?_) a hab
       · refine Fin.lastCases (fun _ => le_rfl) (fun j hj => absurd hj (not_le_of_gt (Fin.castSucc_lt_last j))) b
       · refine Fin.lastCases (fun _ => by simp [Fin.lastCases_last, Fin.lastCases_castSucc, Fin.le_last])
           (fun j hij => by
             simp only [Fin.lastCases_castSucc]
             exact Fin.castSucc_le_castSucc_iff.mpr (φ.toOrderHom.monotone (Fin.castSucc_le_castSucc_iff.mp hij))) b⟩

private lemma shiftMapR_apply_last {p q : SimplexCategory} (φ : p ⟶ q) :
    (shiftMapR φ).toOrderHom (Fin.last (p.len + 1)) = Fin.last (q.len + 1) :=
  Fin.lastCases_last (motive := fun _ => Fin (q.len + 2))

private lemma shiftMapR_apply_castSucc {p q : SimplexCategory} (φ : p ⟶ q) (a : Fin (p.len + 1)) :
    (shiftMapR φ).toOrderHom a.castSucc = (φ.toOrderHom a).castSucc :=
  Fin.lastCases_castSucc (motive := fun _ => Fin (q.len + 2)) a

lemma shiftMapR_id (q : SimplexCategory) : shiftMapR (𝟙 q) = 𝟙 (shiftObj q) := by
  ext i; refine Fin.lastCases (congrArg Fin.val (shiftMapR_apply_last (𝟙 q)))
    (fun a => congrArg Fin.val (shiftMapR_apply_castSucc (𝟙 q) a)) i

lemma shiftMapR_comp {p q r : SimplexCategory} (φ : p ⟶ q) (ψ : q ⟶ r) :
    shiftMapR (φ ≫ ψ) = shiftMapR φ ≫ shiftMapR ψ := by
  ext i; refine Fin.lastCases ?_ (fun a => ?_) i
  · change ((shiftMapR (φ ≫ ψ)).toOrderHom (Fin.last (p.len + 1))).1 =
      ((shiftMapR ψ).toOrderHom ((shiftMapR φ).toOrderHom (Fin.last (p.len + 1)))).1
    rw [shiftMapR_apply_last, shiftMapR_apply_last, shiftMapR_apply_last]
  · change ((shiftMapR (φ ≫ ψ)).toOrderHom a.castSucc).1 =
      ((shiftMapR ψ).toOrderHom ((shiftMapR φ).toOrderHom a.castSucc)).1
    rw [shiftMapR_apply_castSucc, shiftMapR_apply_castSucc, shiftMapR_apply_castSucc]; rfl

lemma shiftMapR_δ {m : ℕ} (j : Fin (m + 2)) :
    shiftMapR (SimplexCategory.δ j) = SimplexCategory.δ j.castSucc := by
  ext i; refine Fin.lastCases ?_ (fun a => ?_) i
  · change ((shiftMapR (SimplexCategory.δ j)).toOrderHom (Fin.last (m + 1))).1 =
      (Fin.succAbove j.castSucc (Fin.last (m + 1))).1
    rw [shiftMapR_apply_last, Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last j))]; rfl
  · change ((shiftMapR (SimplexCategory.δ j)).toOrderHom a.castSucc).1 =
      (Fin.succAbove j.castSucc a.castSucc).1
    rw [shiftMapR_apply_castSucc]
    change (Fin.succAbove j a).1 = (Fin.succAbove j.castSucc a.castSucc).1
    by_cases h : a.castSucc < j
    · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr h)]; rfl
    · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.mp h),
        Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr (not_lt.mp h))]; rfl

lemma shiftMapR_shiftMap {p q : SimplexCategory} (φ : p ⟶ q) :
    shiftMapR (shiftMap φ) = shiftMap (shiftMapR φ) := by
  ext i; refine Fin.cases ?_ (fun a => Fin.lastCases ?_ (fun b => ?_) a) i
  · have h0 : (0 : Fin (p.len + 3)) = (0 : Fin (p.len + 2)).castSucc := rfl
    change ((shiftMapR (shiftMap φ)).toOrderHom 0).1 = 0
    rw [h0, shiftMapR_apply_castSucc]; rfl
  · have hl : (Fin.last (p.len + 1)).succ = Fin.last (p.len + 2) := Fin.ext (by simp [Fin.last])
    change ((shiftMapR (shiftMap φ)).toOrderHom (Fin.last (p.len + 1)).succ).1 =
      ((shiftMapR φ).toOrderHom (Fin.last (p.len + 1))).1 + 1
    rw [hl, shiftMapR_apply_last, shiftMapR_apply_last]; rfl
  · have hb : b.castSucc.succ = b.succ.castSucc := rfl
    change ((shiftMapR (shiftMap φ)).toOrderHom b.castSucc.succ).1 =
      ((shiftMapR φ).toOrderHom b.castSucc).1 + 1
    rw [hb, shiftMapR_apply_castSucc, shiftMapR_apply_castSucc]; rfl

/-- Inclusion of the last vertex `⦋0⦌ ⟶ ⦋q + 1⦌`. -/
def fromLast (q : SimplexCategory) : ⦋0⦌ ⟶ shiftObj q :=
  SimplexCategory.mkHom ⟨fun _ => Fin.last (q.len + 1), fun _ _ _ => le_rfl⟩

/-- Last vertex of a `(q + 1)`-simplex. -/
def vertexLast {X : SSet.{0}} {q : SimplexCategory} (σ : X.obj (op (shiftObj q))) : X _⦋0⦌ :=
  X.map (fromLast q).op σ

/-- Last face `d_{q+1}` of a `(q + 1)`-simplex. -/
def faceLast {X : SSet.{0}} {q : SimplexCategory} (σ : X.obj (op (shiftObj q))) : X.obj (op q) :=
  X.map (SimplexCategory.δ (Fin.last (q.len + 1))).op σ

private lemma vertexLast_shiftMapR {X : SSet.{0}} {p q : SimplexCategory} (φ : p ⟶ q)
    (σ : X.obj (op (shiftObj q))) : vertexLast (X.map (shiftMapR φ).op σ) = vertexLast σ := by
  have h1 : fromLast p ≫ shiftMapR φ = fromLast q := by
    ext i; fin_cases i; exact congrArg Fin.val (shiftMapR_apply_last φ)
  rw [vertexLast, ← Functor.map_comp_apply, ← op_comp, h1]; rfl

private lemma faceLast_shiftMapR {X : SSet.{0}} {p q : SimplexCategory} (φ : p ⟶ q)
    (σ : X.obj (op (shiftObj q))) : faceLast (X.map (shiftMapR φ).op σ) = X.map φ.op (faceLast σ) := by
  have h1 : SimplexCategory.δ (Fin.last (p.len + 1)) ≫ shiftMapR φ = φ ≫ SimplexCategory.δ (Fin.last (q.len + 1)) := by
    ext i
    change ((shiftMapR φ).toOrderHom ((Fin.last (p.len + 1)).succAbove i)).1 =
      ((Fin.last (q.len + 1)).succAbove (φ.toOrderHom i)).1
    rw [Fin.succAbove_last, Fin.succAbove_last, shiftMapR_apply_castSucc]
  rw [faceLast, ← Functor.map_comp_apply, ← op_comp, h1, op_comp, Functor.map_comp_apply]; rfl

/-- Right path space `P_R(X, x₀)` (simplices with last vertex `x₀`). -/
def kanPathSpaceR (X : SSet.{0}) (x₀ : X _⦋0⦌) : SSet.{0} where
  obj q := { σ : X.obj (op (shiftObj q.unop)) // vertexLast σ = x₀ }
  map φ := TypeCat.ofHom fun σ => ⟨X.map (shiftMapR φ.unop).op σ.1, (vertexLast_shiftMapR φ.unop σ.1).trans σ.2⟩
  map_id q := by ext σ; change X.map (shiftMapR (𝟙 q.unop)).op σ.1 = σ.1; rw [shiftMapR_id, op_id, X.map_id]; rfl
  map_comp φ ψ := by ext σ; change X.map (shiftMapR (ψ.unop ≫ φ.unop)).op σ.1 = _; rw [shiftMapR_comp, op_comp, X.map_comp]; rfl

/-- Basepoint `0`-simplex of `kanPathSpaceR X x₀`. -/
def kanPathRBase (X : SSet.{0}) (x₀ : X _⦋0⦌) : (kanPathSpaceR X x₀) _⦋0⦌ :=
  ⟨KanLoop.constSimplex X x₀ (shiftObj ⦋0⦌), by rw [vertexLast, constSimplex_map, constSimplex_zero]⟩

/-- Evaluation projection `P_R(X, x₀) ⟶ X` taking the last face `d_{q+1}`. -/
def kanPathProjR (X : SSet.{0}) (x₀ : X _⦋0⦌) : kanPathSpaceR X x₀ ⟶ X where
  app _ := TypeCat.ofHom fun σ => faceLast σ.1
  naturality _ _ φ := by ext σ; exact faceLast_shiftMapR φ.unop σ.1

/-- `kanPathProjR X x₀ : P_R(X, x₀) ⟶ X` is a Kan fibration whenever `X` is a Kan complex. -/
instance fibration_kanPathProjR (X : SSet.{0}) [SSet.KanComplex X] (x₀ : X _⦋0⦌) :
    Fibration (kanPathProjR X x₀) := by
  rw [fibration_iff_hornLift]; intro k i u v huv
  let faces : ∀ (j : Fin (k + 3)), j ≠ i.castSucc → (Δ[k + 1] ⟶ X) := fun j hj =>
    if hlast : j = Fin.last (k + 2) then v
    else SSet.yonedaEquiv.symm
      (SSet.yonedaEquiv (SSet.horn.ι i (j.castPred hlast)
        (fun h => hj (by rw [← h, Fin.castSucc_castPred])) ≫ u)).1
  have hcomp : SSet.horn.IsCompatible faces := by
    rw [SSet.horn.isCompatible_iff]; intro a b ha hb hab
    have ha_ne : a ≠ Fin.last (k + 2) := Fin.ne_of_lt (lt_of_lt_of_le hab (Fin.le_last _))
    dsimp only [faces]; rw [dif_neg ha_ne]
    by_cases hblast : b = Fin.last (k + 2)
    · subst hblast; rw [dif_pos rfl]
      apply SSet.yonedaEquiv.injective
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, SSet.stdSimplex.yonedaEquiv_δ_comp]
      have hsub : SSet.horn.ι i (a.castPred ha_ne) (fun h => ha (by rw [← h, Fin.castSucc_castPred])) ≫ u ≫ kanPathProjR X x₀ =
          SSet.stdSimplex.δ (a.castPred ha_ne) ≫ v := by rw [huv, ← Category.assoc, SSet.horn.ι_ι]
      have heq := congrArg (fun g : (Δ[k] ⟶ X) => SSet.yonedaEquiv g) hsub
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp] at heq
      convert heq using 1
      change X.map (SimplexCategory.δ (Fin.last (k + 1))).op _ = faceLast _
      rfl
    · rw [dif_neg hblast]
      apply SSet.yonedaEquiv.injective
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply,
        SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      cases k with
      | zero =>
        exfalso; have ha0 : a.1 < 2 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ a.2) (fun h => ha_ne (Fin.ext h))
        have hb0 : b.1 < 2 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ b.2) (fun h => hblast (Fin.ext h))
        have hi0 : i.1 < 2 := i.2
        have h1 : a.1 ≠ i.1 := fun h => ha (Fin.ext h)
        have h2 : b.1 ≠ i.1 := fun h => hb (Fin.ext h)
        have hlt : a.1 < b.1 := hab; omega
      | succ k' =>
        have hlt : a.castPred ha_ne < b.castPred hblast := Fin.castSucc_lt_castSucc_iff.mp (by simpa using hab)
        have hι_horn : SSet.stdSimplex.δ ((b.castPred hblast).pred (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hlt))) ≫
              SSet.horn.ι i (a.castPred ha_ne) (fun h => ha (by rw [← h, Fin.castSucc_castPred])) =
            SSet.stdSimplex.δ ((a.castPred ha_ne).castPred (Fin.ne_of_lt (lt_of_lt_of_le hlt (Fin.le_last _)))) ≫
              SSet.horn.ι i (b.castPred hblast) (fun h => hb (by rw [← h, Fin.castSucc_castPred])) := by
          rw [← cancel_mono Λ[k' + 2, i].ι, Category.assoc, Category.assoc, SSet.horn.ι_ι, SSet.horn.ι_ι]
          exact (stdSimplex_δ_δ_of_lt (a := (a.castPred ha_ne).castPred (Fin.ne_of_lt (lt_of_lt_of_le hlt (Fin.le_last _))))
            (b := b.castPred hblast) (show ((a.castPred ha_ne).castPred _).1 < (b.castPred hblast).1 from hlt)).symm
        have hι := congrArg (· ≫ u) hι_horn; simp only [Category.assoc] at hι
        have h1 := congrArg (fun g : (Δ[k'] ⟶ kanPathSpaceR X x₀) => (SSet.yonedaEquiv g).1) hι
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp] at h1
        change X.map (SimplexCategory.δ _).op _ = X.map (SimplexCategory.δ _).op _
        have hidx1 : ((b.castPred hblast).pred (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hlt))).castSucc =
            b.pred (Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hab)) := Fin.ext rfl
        have hidx2 : ((a.castPred ha_ne).castPred (Fin.ne_of_lt (lt_of_lt_of_le hlt (Fin.le_last _)))).castSucc =
            a.castPred ha_ne := Fin.ext rfl
        change X.map (shiftMapR (SimplexCategory.δ ((b.castPred hblast).pred _))).op _ =
          X.map (shiftMapR (SimplexCategory.δ ((a.castPred ha_ne).castPred _))).op _ at h1
        rw [shiftMapR_δ, shiftMapR_δ, hidx1, hidx2] at h1; exact h1
  obtain ⟨W, hW⟩ := SSet.KanComplex.hornFilling hcomp.desc
  have hvlast : vertexLast (SSet.yonedaEquiv W) = x₀ := by
    let j0 : Fin (k + 3) := if i.castSucc = 0 then ⟨1, by omega⟩ else 0
    have hj0_ne : j0 ≠ i.castSucc := by
      dsimp only [j0]; split_ifs with h
      · intro heq; have := congrArg Fin.val (heq.trans h); simp at this
      · exact Ne.symm h
    have hj0_nl : j0 ≠ Fin.last (k + 2) := by
      dsimp only [j0]; split_ifs
      · intro heq; have := congrArg Fin.val heq; simp [Fin.last] at this
      · intro heq; have := congrArg Fin.val heq; simp [Fin.last] at this
    have hW0 : SSet.stdSimplex.δ j0 ≫ W = faces j0 hj0_ne := by
      rw [← SSet.horn.ι_ι i.castSucc j0 hj0_ne, Category.assoc, ← hW, hcomp.ι_desc]
    have hfac : fromLast ⦋k + 1⦌ = fromLast ⦋k⦌ ≫ SimplexCategory.δ j0 := by
      ext a; fin_cases a; change k + 2 = (Fin.succAbove j0 (Fin.last (k + 1))).1
      rw [Fin.succAbove_of_le_castSucc _ _ (by
        change j0.1 ≤ k + 1; have := j0.2; have : j0.1 ≠ k + 2 := fun h => hj0_nl (Fin.ext h); omega)]; rfl
    rw [vertexLast, hfac, op_comp, X.map_comp]
    change vertexLast (X.δ j0 (SSet.yonedaEquiv W)) = x₀
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, hW0]; dsimp only [faces]; rw [dif_neg hj0_nl, Equiv.apply_symm_apply]
    exact (SSet.yonedaEquiv (SSet.horn.ι i (j0.castPred hj0_nl)
      (fun h => hj0_ne (by rw [← h, Fin.castSucc_castPred])) ≫ u)).2
  let W' : Δ[k + 1] ⟶ kanPathSpaceR X x₀ := SSet.yonedaEquiv.symm ⟨SSet.yonedaEquiv W, hvlast⟩
  have hW' : (SSet.yonedaEquiv W').1 = SSet.yonedaEquiv W :=
    congrArg Subtype.val (Equiv.apply_symm_apply (SSet.yonedaEquiv (X := kanPathSpaceR X x₀)) _)
  refine ⟨W', ?_, ?_⟩
  · apply SSet.horn.hom_ext; intro j hj
    have hface : SSet.horn.ι i j hj ≫ Λ[k + 1, i].ι ≫ W' = SSet.horn.ι i j hj ≫ u := by
      rw [← Category.assoc, SSet.horn.ι_ι]
      apply SSet.yonedaEquiv.injective; apply Subtype.ext; rw [SSet.stdSimplex.yonedaEquiv_δ_comp]
      change X.map (shiftMapR (SimplexCategory.δ j)).op (SSet.yonedaEquiv W').1 = _
      rw [hW', shiftMapR_δ]
      have hWj : SSet.stdSimplex.δ j.castSucc ≫ W = faces j.castSucc (fun h => hj (Fin.castSucc_inj.mp h)) := by
        rw [← SSet.horn.ι_ι i.castSucc j.castSucc (fun h => hj (Fin.castSucc_inj.mp h)), Category.assoc, ← hW, hcomp.ι_desc]
      have hWjy := congrArg SSet.yonedaEquiv hWj; rw [SSet.stdSimplex.yonedaEquiv_δ_comp] at hWjy
      change X.δ j.castSucc (SSet.yonedaEquiv W) = _; rw [hWjy]
      dsimp only [faces]; rw [dif_neg (Fin.castSucc_lt_last j).ne, Equiv.apply_symm_apply]
      simp only [Fin.castPred_castSucc]
    have hy := congrArg SSet.yonedaEquiv hface
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at hy; exact hy
  · apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_comp]
    change X.δ (Fin.last (k + 2)) (SSet.yonedaEquiv W').1 = SSet.yonedaEquiv v; rw [hW']
    have hWl : SSet.stdSimplex.δ (Fin.last (k + 2)) ≫ W = faces (Fin.last (k + 2)) (Fin.castSucc_lt_last i).ne' := by
      rw [← SSet.horn.ι_ι i.castSucc (Fin.last (k + 2)) (Fin.castSucc_lt_last i).ne', Category.assoc, ← hW, hcomp.ι_desc]
    have := congrArg SSet.yonedaEquiv hWl; rw [SSet.stdSimplex.yonedaEquiv_δ_comp] at this; simpa [faces] using this

instance kanPathSpaceR_kanComplex (X : SSet.{0}) [SSet.KanComplex X] (x₀ : X _⦋0⦌) :
    SSet.KanComplex (kanPathSpaceR X x₀) := kanComplex_of_fibration (p := kanPathProjR X x₀)

/-- `kanPathSpaceR X x₀` has trivial homotopy groups in all degrees `n : ℕ`. -/
theorem kanPathSpaceR_pi_subsingleton (X : SSet.{0}) [SSet.KanComplex X] (x₀ : X _⦋0⦌) (n : ℕ) :
    Subsingleton (kanPi (kanPathSpaceR X x₀) (kanPathRBase X x₀) n) := by
  refine ⟨fun a b => Quot.inductionOn a fun s => Quot.inductionOn b fun t => ?_⟩
  suffices h0 : ∀ u : (kanPathSpaceR X x₀).PtSimplex n (kanPathRBase X x₀),
      kanPiMk u = kanPiMk SSet.RelativeMorphism.const from (h0 s).trans (h0 t).symm
  intro u
  let η : Δ[n + 1] ⟶ kanPathSpaceR X x₀ :=
    SSet.yonedaEquiv.symm ⟨X.map (SimplexCategory.σ (Fin.last (n + 1))).op (SSet.yonedaEquiv u.map).1, by
      rw [vertexLast, ← Functor.map_comp_apply, ← op_comp]
      have h1 : fromLast ⦋n + 1⦌ ≫ SimplexCategory.σ (Fin.last (n + 1)) = fromLast ⦋n⦌ := by
        ext i; fin_cases i
        change ((Fin.last (n + 1)).predAbove (Fin.last (n + 2))).1 = n + 1
        rw [Fin.predAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_last _)]; simp [Fin.last]
      rw [h1]; exact (SSet.yonedaEquiv u.map).2⟩
  have hη : (SSet.yonedaEquiv η).1 = X.map (SimplexCategory.σ (Fin.last (n + 1))).op (SSet.yonedaEquiv u.map).1 :=
    congrArg Subtype.val (Equiv.apply_symm_apply (SSet.yonedaEquiv (X := kanPathSpaceR X x₀)) _)
  refine (hasSingleFace_iff_eq_const u (Fin.last (n + 1))).mp ⟨η, ?_, fun j hj => ?_⟩
  · apply SSet.yonedaEquiv.injective; apply Subtype.ext; rw [SSet.stdSimplex.yonedaEquiv_δ_comp]
    change X.map (shiftMapR (SimplexCategory.δ (Fin.last (n + 1)))).op (SSet.yonedaEquiv η).1 = _
    rw [hη, shiftMapR_δ, ← Functor.map_comp_apply, ← op_comp, SimplexCategory.δ_comp_σ_self, op_id, X.map_id]; rfl
  · cases n with
    | zero =>
      fin_cases j
      · apply SSet.yonedaEquiv.injective; apply Subtype.ext
        rw [SSet.stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_const]
        change X.map (shiftMapR (SimplexCategory.δ 0)).op (SSet.yonedaEquiv η).1 = _
        rw [hη, shiftMapR_δ, ← Functor.map_comp_apply, ← op_comp]
        have h1 : SimplexCategory.δ (0 : Fin 2).castSucc ≫ SimplexCategory.σ (Fin.last 1) =
            toZero ⦋1⦌ ≫ fromLast ⦋0⦌ := by ext i; fin_cases i <;> decide
        rw [h1, op_comp, X.map_comp]
        change X.map (toZero ⦋1⦌).op (vertexLast (SSet.yonedaEquiv u.map).1) = _
        rw [(SSet.yonedaEquiv u.map).2]
        change KanLoop.constSimplex X x₀ ⦋1⦌ = X.map (shiftMapR (toZero ⦋0⦌)).op (KanLoop.constSimplex X x₀ ⦋1⦌)
        rw [constSimplex_map]
      · exact absurd rfl hj
    | succ m =>
      apply SSet.yonedaEquiv.injective; apply Subtype.ext
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_const]
      change X.map (shiftMapR (SimplexCategory.δ j)).op (SSet.yonedaEquiv η).1 = _
      rw [hη, shiftMapR_δ, ← Functor.map_comp_apply, ← op_comp]
      let j' : Fin (m + 2) := j.castPred hj
      have hj'eq : j = j'.castSucc := (Fin.castSucc_castPred j hj).symm
      have h1 : SimplexCategory.δ j'.castSucc.castSucc ≫ SimplexCategory.σ (Fin.last (m + 2)) =
          SimplexCategory.σ (Fin.last (m + 1)) ≫ SimplexCategory.δ j'.castSucc :=
        SimplexCategory.δ_comp_σ_of_le (i := j'.castSucc) (j := Fin.last (m + 1))
          (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last _))
      rw [hj'eq, h1, op_comp, X.map_comp]
      have hu := congrArg (fun g : (Δ[m] ⟶ kanPathSpaceR X x₀) => (SSet.yonedaEquiv g).1) (u.δ_map j')
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, yonedaEquiv_const] at hu
      have hδu : X.map (SimplexCategory.δ j'.castSucc).op (SSet.yonedaEquiv u.map).1 =
          KanLoop.constSimplex X x₀ ⦋m + 1⦌ := by
        rw [← shiftMapR_δ]; exact hu.trans (by
          change X.map (shiftMapR (toZero ⦋m⦌)).op (KanLoop.constSimplex X x₀ ⦋1⦌) = _; rw [constSimplex_map])
      change X.map (SimplexCategory.σ (Fin.last (m + 1))).op (X.map (SimplexCategory.δ j'.castSucc).op _) = _
      rw [hδu, constSimplex_map]
      change KanLoop.constSimplex X x₀ ⦋m + 2⦌ = X.map (shiftMapR (toZero ⦋m + 1⦌)).op (KanLoop.constSimplex X x₀ ⦋1⦌)
      rw [constSimplex_map]

/-- Functorial map on right path spaces induced by a pointed map `f : X ⟶ Y`. -/
def kanPathSpaceRMap {X Y : SSet.{0}} (f : X ⟶ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌}
    (hf : f.app (op ⦋0⦌) x₀ = y₀) : kanPathSpaceR X x₀ ⟶ kanPathSpaceR Y y₀ where
  app q := TypeCat.ofHom fun σ =>
    ⟨f.app (op (shiftObj q.unop)) σ.1,
     (ConcreteCategory.congr_hom (f.naturality (fromLast q.unop).op) σ.1).symm.trans
       ((congrArg (f.app (op ⦋0⦌)) σ.2).trans hf)⟩
  naturality _ _ φ := by ext σ; apply Subtype.ext; exact ConcreteCategory.congr_hom (f.naturality (shiftMapR φ.unop).op) σ.1

/-- Strict commutation `P_R(Ω_L Y) ⟶ Ω_L(P_R Y)` acting as the identity on `(q + 2)`-simplices. -/
def kanPathRLoopComm (Y : SSet.{0}) (y₀ : Y _⦋0⦌) :
    kanPathSpaceR (kanLoopSpace Y y₀) (kanLoopBase Y y₀) ⟶ kanLoopSpace (kanPathSpaceR Y y₀) (kanPathRBase Y y₀) where
  app q := TypeCat.ofHom fun σ =>
    ⟨⟨σ.1.1, by
        have hv := congrArg Subtype.val σ.2
        change Y.map (shiftMap (fromLast q.unop)).op σ.1.1 = KanLoop.constSimplex Y y₀ ⦋1⦌ at hv
        have hfac : fromLast (shiftObj q.unop) = fromLast ⦋0⦌ ≫ shiftMap (fromLast q.unop) := by
          ext i; fin_cases i; rfl
        rw [vertexLast, hfac, op_comp, Y.map_comp]
        change vertexLast (Y.map (shiftMap (fromLast q.unop)).op σ.1.1) = y₀
        rw [hv, vertexLast, constSimplex_map, constSimplex_zero]⟩,
     Subtype.ext (by
        have hv := congrArg Subtype.val σ.2
        change Y.map (shiftMap (fromLast q.unop)).op σ.1.1 = KanLoop.constSimplex Y y₀ ⦋1⦌ at hv
        have hfac : shiftMapR (fromZero q.unop) = shiftMap (fromLast q.unop) := by
          ext i; refine Fin.cases ?_ (fun a => ?_) i
          · exact congrArg Fin.val (shiftMapR_apply_castSucc (fromZero q.unop) 0)
          · fin_cases a; exact congrArg Fin.val (shiftMapR_apply_last (fromZero q.unop))
        change Y.map (shiftMapR (fromZero q.unop)).op σ.1.1 = KanLoop.constSimplex Y y₀ ⦋1⦌
        rwa [hfac]),
     Subtype.ext (by
        have hf0 := σ.1.2.2
        have hfac : shiftMapR (SimplexCategory.δ (0 : Fin (q.unop.len + 2))) =
            SimplexCategory.δ (0 : Fin (q.unop.len + 3)) := by rw [shiftMapR_δ]; rfl
        change Y.map (shiftMapR (SimplexCategory.δ 0)).op σ.1.1 =
          Y.map (shiftMapR (toZero q.unop)).op (KanLoop.constSimplex Y y₀ ⦋1⦌)
        rw [hfac, constSimplex_map]; exact hf0)⟩
  naturality _ _ φ := by
    ext σ; apply Subtype.ext; apply Subtype.ext
    change Y.map (shiftMap (shiftMapR φ.unop)).op σ.1.1 = Y.map (shiftMapR (shiftMap φ.unop)).op σ.1.1
    rw [shiftMapR_shiftMap]

lemma kanPathRLoopComm_proj (Y : SSet.{0}) (y₀ : Y _⦋0⦌) :
    kanPathRLoopComm Y y₀ ≫ kanLoopMap (kanPathProjR Y y₀)
      (by change faceLast (KanLoop.constSimplex Y y₀ ⦋1⦌) = y₀; rw [faceLast, constSimplex_map, constSimplex_zero]) =
    kanPathProjR (kanLoopSpace Y y₀) (kanLoopBase Y y₀) := by
  ext q σ; apply Subtype.ext
  change faceLast σ.1.1 = Y.map (shiftMap (SimplexCategory.δ (Fin.last (q.unop.len + 1)))).op σ.1.1
  rw [shiftMap_δ]; rfl

/-- Concrete sanity check: `P_R(K(𝔽₂, 1))` has trivial `π_1` and `Ω_L(K(𝔽₂, 1))` has `π_0 ≃ π_1(K(𝔽₂, 1))`. -/
theorem kanLoopPi_sanity :
    Subsingleton (kanPi (kanPathSpaceR (simplicialEM (ZMod 2) 1) (simplicialEMBase (ZMod 2) 1))
      (kanPathRBase (simplicialEM (ZMod 2) 1) (simplicialEMBase (ZMod 2) 1)) 1) ∧
    Nonempty (kanPi (kanLoopSpace (simplicialEM (ZMod 2) 1) (simplicialEMBase (ZMod 2) 1))
      (kanLoopBase (simplicialEM (ZMod 2) 1) (simplicialEMBase (ZMod 2) 1)) 0 ≃
      kanPi (simplicialEM (ZMod 2) 1) (simplicialEMBase (ZMod 2) 1) 1) :=
  ⟨kanPathSpaceR_pi_subsingleton _ _ 1, ⟨kanLoopPiEquiv _ _ 0⟩⟩

end RightPathSpace

end SymmetryPhysics.Topology.GeometricBordism.KanLoopPi
