/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SingleGroupKanCore

/-!
# Simplicial Moore–Postnikov Stages: Kan Complex and Kan Fibration Structure

For any Kan complex `X : SSet.{0}` and `n : ℕ`, this module constructs the `n`-th simplicial
Moore–Postnikov truncation `postnikovStage X n` as the quotient of `X` identifying simplices
with identical `n`-skeleta, together with the canonical projection `postnikovProj X n` and
step projection `postnikovStep X n : postnikovStage X (n + 1) ⟶ postnikovStage X n`.

## Main Results
- `postnikovStage`, `postnikovProj`, `postnikovStep`, `postnikovBase`: definition of the
  simplicial Moore–Postnikov tower `P_n X := X / ~_n`.
- `postnikovStage_kanComplex`: every `postnikovStage X n` is a `KanComplex`, proved via a
  cone-filling skeletal extension lemma (`exists_simplex_of_sk_extends`).
- `postnikovStep_fibration`: every `postnikovStep X n : P_{n + 1} X ⟶ P_n X` is a Kan
  fibration (`HomotopicalAlgebra.Fibration`).
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial
open SSet
open SSet.KanComplex
open scoped SSet.modelCategoryQuillen
open SymmetryPhysics.Topology.GeometricBordism.KanHomotopy
open SymmetryPhysics.Topology.GeometricBordism.SingleGroupKan

namespace SymmetryPhysics.Topology.GeometricBordism.SimplicialPostnikov

/-! ### 1. The Moore–Postnikov Quotient `postnikovStage X n` -/

section PostnikovDef

/-- Two `q`-simplices of `X` are `n`-Postnikov equivalent iff they have the same restriction to
every `k`-simplex for all `k ≤ n`. -/
def postnikovRel (X : SSet.{0}) (n q : ℕ) (σ τ : X _⦋q⦌) : Prop :=
  ∀ (k : ℕ), k ≤ n → ∀ (φ : ⦋k⦌ ⟶ ⦋q⦌), X.map φ.op σ = X.map φ.op τ

/-- Setoid structure for `postnikovRel X n q`. -/
def postnikovSetoid (X : SSet.{0}) (n q : ℕ) : Setoid (X _⦋q⦌) where
  r := postnikovRel X n q
  iseqv := ⟨fun _ _ _ _ => rfl, fun h k hk φ => (h k hk φ).symm,
    fun h₁ h₂ k hk φ => (h₁ k hk φ).trans (h₂ k hk φ)⟩

lemma postnikovRel_iff_eq {X : SSet.{0}} {n q : ℕ} (hq : q ≤ n) {σ τ : X _⦋q⦌} :
    postnikovRel X n q σ τ ↔ σ = τ := by
  refine ⟨fun h => ?_, fun h => by subst h; intro _ _ _; rfl⟩
  have h1 := h q hq (𝟙 ⦋q⦌)
  rw [op_id, Functor.map_id_apply, Functor.map_id_apply] at h1
  exact h1

lemma postnikovRel_map {X : SSet.{0}} {n p q : ℕ} (ψ : ⦋p⦌ ⟶ ⦋q⦌) {σ τ : X _⦋q⦌}
    (h : postnikovRel X n q σ τ) : postnikovRel X n p (X.map ψ.op σ) (X.map ψ.op τ) := by
  intro k hk φ
  rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp]
  exact h k hk (φ ≫ ψ)

/-- The `n`-th simplicial Moore–Postnikov stage `P_n X := X / ~_n`. -/
def postnikovStage (X : SSet.{0}) (n : ℕ) : SSet.{0} where
  obj q := Quotient (postnikovSetoid X n q.unop.len)
  map ψ := TypeCat.ofHom <| Quotient.map' (X.map ψ) fun _ _ h => postnikovRel_map ψ.unop h
  map_id q := by
    ext x
    refine Quotient.inductionOn x fun σ => ?_
    change Quotient.mk (postnikovSetoid X n q.unop.len) (X.map (𝟙 q) σ) =
      Quotient.mk (postnikovSetoid X n q.unop.len) σ
    rw [Functor.map_id_apply]
  map_comp ψ₁ ψ₂ := by
    ext x
    refine Quotient.inductionOn x fun σ => ?_
    change Quotient.mk (postnikovSetoid X n _) (X.map (ψ₁ ≫ ψ₂) σ) =
      Quotient.mk (postnikovSetoid X n _) (X.map ψ₂ (X.map ψ₁ σ))
    rw [Functor.map_comp_apply]

/-- Quotient constructor for simplices of `postnikovStage X n`. -/
abbrev postnikovMk {X : SSet.{0}} {n q : ℕ} (σ : X _⦋q⦌) : (postnikovStage X n) _⦋q⦌ :=
  Quotient.mk (postnikovSetoid X n q) σ

lemma postnikovMk_eq_iff {X : SSet.{0}} {n q : ℕ} {σ τ : X _⦋q⦌} :
    postnikovMk (n := n) σ = postnikovMk (n := n) τ ↔ postnikovRel X n q σ τ :=
  Quotient.eq (r := postnikovSetoid X n q)

lemma postnikovMk_eq_iff_of_le {X : SSet.{0}} {n q : ℕ} (hq : q ≤ n) {σ τ : X _⦋q⦌} :
    postnikovMk (n := n) σ = postnikovMk (n := n) τ ↔ σ = τ :=
  postnikovMk_eq_iff.trans (postnikovRel_iff_eq hq)

lemma postnikovStage_map_mk {X : SSet.{0}} {n p q : ℕ} (ψ : ⦋p⦌ ⟶ ⦋q⦌) (σ : X _⦋q⦌) :
    (postnikovStage X n).map ψ.op (postnikovMk (n := n) σ) = postnikovMk (n := n) (X.map ψ.op σ) := rfl

/-- Canonical basepoint of `postnikovStage X n` induced by `x₀ : X _⦋0⦌`. -/
def postnikovBase (X : SSet.{0}) (n : ℕ) (x₀ : X _⦋0⦌) : (postnikovStage X n) _⦋0⦌ :=
  postnikovMk (n := n) x₀

/-- Canonical truncation projection `X ⟶ P_n X`. -/
def postnikovProj (X : SSet.{0}) (n : ℕ) : X ⟶ postnikovStage X n where
  app _ := TypeCat.ofHom (Quotient.mk _)
  naturality _ _ _ := rfl

/-- Canonical step projection `P_{n + 1} X ⟶ P_n X`. -/
def postnikovStep (X : SSet.{0}) (n : ℕ) : postnikovStage X (n + 1) ⟶ postnikovStage X n where
  app q := TypeCat.ofHom <| Quotient.lift (Quotient.mk (postnikovSetoid X n q.unop.len))
    fun _ _ h => Quotient.sound fun k hk φ => h k (Nat.le_succ_of_le hk) φ
  naturality _ _ _ := by
    ext x; exact Quotient.inductionOn x fun _ => rfl

lemma postnikovProj_comp_step (X : SSet.{0}) (n : ℕ) :
    postnikovProj X (n + 1) ≫ postnikovStep X n = postnikovProj X n := rfl

/-- In degrees `q ≤ n`, `(postnikovProj X n).app (op ⦋q⦌)` is a bijection `X _⦋q⦌ ≃ (P_n X) _⦋q⦌`. -/
def postnikovProjEquiv (X : SSet.{0}) (n q : ℕ) (hq : q ≤ n) :
    X _⦋q⦌ ≃ (postnikovStage X n) _⦋q⦌ :=
  Equiv.ofBijective ((postnikovProj X n).app (op ⦋q⦌))
    ⟨fun _ _ h => (postnikovMk_eq_iff_of_le hq).mp h,
     fun x => Quotient.inductionOn x fun σ => ⟨σ, rfl⟩⟩

lemma postnikovStep_injective_of_le (X : SSet.{0}) {n q : ℕ} (hq : q ≤ n) :
    Function.Injective ((postnikovStep X n).app (op ⦋q⦌)) := by
  intro x y
  refine Quotient.inductionOn₂ x y fun σ τ h => ?_
  have hσ : σ = τ := (postnikovMk_eq_iff_of_le hq).mp h
  rw [hσ]

lemma yonedaEquiv_δ_comp {X : SSet.{0}} {r : ℕ} (j : Fin (r + 2)) (f : Δ[r + 1] ⟶ X) :
    SSet.yonedaEquiv (stdSimplex.δ j ≫ f) = X.δ j (SSet.yonedaEquiv f) := by
  have hn := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ j).op)
    (stdSimplex.objEquiv.symm (𝟙 ⦋r + 1⦌))
  have harg : (Δ[r + 1]).map (SimplexCategory.δ j).op (stdSimplex.objEquiv.symm (𝟙 ⦋r + 1⦌)) =
      (stdSimplex.δ j).app (op ⦋r⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋r⦌)) := by
    apply stdSimplex.objEquiv.injective; ext a; rfl
  change f.app (op ⦋r⦌) ((stdSimplex.δ j).app (op ⦋r⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋r⦌))) = _
  rw [← harg]; exact hn

end PostnikovDef

/-! ### 2. Cone-Filling Extension, `KanComplex (P_n X)`, and `Fibration (postnikovStep X n)` -/

section KanAndFibration

private lemma exists_ne_notMem_range {k q : ℕ} (hkq : k < q) (i : Fin (q + 2))
    (φ : ⦋k⦌ ⟶ ⦋q + 1⦌) : ∃ j : Fin (q + 2), j ≠ i ∧ ∀ a : Fin (k + 1), φ.toOrderHom a ≠ j := by
  by_contra h; push Not at h
  have hsub : Finset.univ.erase i ⊆ Finset.univ.image φ.toOrderHom := fun j hj => by
    obtain ⟨a, ha⟩ := h j (Finset.ne_of_mem_erase hj)
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ha⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_image_le
  simp only [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hcard
  omega

private lemma factor_hom_through_δ {k q : ℕ} (φ : ⦋k⦌ ⟶ ⦋q + 1⦌) (j : Fin (q + 2))
    (hj : ∀ a : Fin (k + 1), φ.toOrderHom a ≠ j) :
    ∃ ψ : ⦋k⦌ ⟶ ⦋q⦌, ψ ≫ SimplexCategory.δ j = φ := by
  let sφ : (Δ[q + 1] : SSet.{0}) _⦋k⦌ := stdSimplex.objEquiv.symm φ
  obtain ⟨σ', hσ'⟩ := factor_through_δ_of_miss sφ j (fun a => hj a)
  refine ⟨stdSimplex.objEquiv σ', ?_⟩
  have h1 : stdSimplex.objEquiv ((stdSimplex.δ j).app (op ⦋k⦌) σ') = stdSimplex.objEquiv sφ :=
    congrArg stdSimplex.objEquiv hσ'
  rw [stdSimplex.objEquiv.apply_symm_apply] at h1
  exact h1

/-- **Cone-filling skeletal extension lemma:** in a Kan complex `X`, any assignment `g` of
`k`-simplices on the `m`-skeleton of `Δ[q]` (`m + 1 ≤ q`) that extends over every `(m + 1)`-face
extends to a `q`-simplex `σ : X _⦋q⦌`. -/
private lemma exists_simplex_of_sk_extends {X : SSet.{0}} [KanComplex X] (m q : ℕ) (hq : m + 1 ≤ q)
    (g : ∀ (k : ℕ), k ≤ m → (⦋k⦌ ⟶ ⦋q⦌) → X _⦋k⦌)
    (hext : ∀ (α : ⦋m + 1⦌ ⟶ ⦋q⦌), ∃ τ : X _⦋m + 1⦌,
      ∀ (k : ℕ) (hk : k ≤ m) (φ : ⦋k⦌ ⟶ ⦋m + 1⦌), X.map φ.op τ = g k hk (φ ≫ α)) :
    ∃ σ : X _⦋q⦌, ∀ (k : ℕ) (hk : k ≤ m) (φ : ⦋k⦌ ⟶ ⦋q⦌), X.map φ.op σ = g k hk φ := by
  obtain ⟨D, rfl⟩ : ∃ D, m + D + 1 = q := ⟨q - (m + 1), by omega⟩
  let Data : ℕ → Type := fun d =>
    { T : ∀ (α : ⦋m + d + 1⦌ ⟶ ⦋m + D + 1⦌), α.toOrderHom 0 = 0 → X _⦋m + d + 1⦌ //
      ∀ (α : ⦋m + d + 1⦌ ⟶ ⦋m + D + 1⦌) (hα0 : α.toOrderHom 0 = 0) (k : ℕ) (hk : k ≤ m)
        (φ : ⦋k⦌ ⟶ ⦋m + d + 1⦌), X.map φ.op (T α hα0) = g k hk (φ ≫ α) }
  have hδ0_zero : ∀ {r : ℕ} (j : Fin (r + 2)) (_ : j ≠ 0) (α : ⦋r + 1⦌ ⟶ ⦋m + D + 1⦌),
      α.toOrderHom 0 = 0 → (SimplexCategory.δ j ≫ α).toOrderHom 0 = 0 := by
    intro r j hj α hα0
    change α.toOrderHom (j.succAbove 0) = 0
    have h0j : (0 : Fin (r + 1)).castSucc < j := Fin.pos_of_ne_zero hj
    rw [Fin.succAbove_of_castSucc_lt _ _ h0j]; exact hα0
  have hbuild : ∀ d : ℕ, ∃ (T : ∀ i ≤ d, Data i),
      ∀ (i : ℕ) (hi : i + 1 ≤ d) (α : ⦋m + (i + 1) + 1⦌ ⟶ ⦋m + D + 1⦌) (hα0 : α.toOrderHom 0 = 0)
        (j : Fin (m + (i + 1) + 2)) (hj : j ≠ 0),
        X.δ j ((T (i + 1) hi).1 α hα0) =
          (T i (Nat.le_of_succ_le hi)).1 (SimplexCategory.δ j ≫ α) (hδ0_zero j hj α hα0) := by
    intro d
    induction d with
    | zero =>
      refine ⟨fun i hi => by
        obtain rfl : i = 0 := Nat.le_zero.mp hi
        exact ⟨fun α _ => (hext α).choose, fun α _ k hk φ => (hext α).choose_spec k hk φ⟩,
        fun _ hi => absurd hi (Nat.not_succ_le_zero _)⟩
    | succ d ih =>
      obtain ⟨T, hTface⟩ := ih
      have hstep : ∀ (α : ⦋m + (d + 1) + 1⦌ ⟶ ⦋m + D + 1⦌) (hα0 : α.toOrderHom 0 = 0),
          ∃ σ : X _⦋m + (d + 1) + 1⦌,
            (∀ (j : Fin (m + (d + 1) + 2)) (hj : j ≠ 0),
              X.δ j σ = (T d (le_refl d)).1 (SimplexCategory.δ j ≫ α) (hδ0_zero j hj α hα0)) ∧
            (∀ (k : ℕ) (hk : k ≤ m) (φ : ⦋k⦌ ⟶ ⦋m + (d + 1) + 1⦌),
              X.map φ.op σ = g k hk (φ ≫ α)) := by
        intro α hα0
        let faces : ∀ (j : Fin ((m + d) + 3)) (_ : j ≠ 0), Δ[(m + d) + 1] ⟶ X :=
          fun j hj => SSet.yonedaEquiv.symm ((T d (le_refl d)).1 (SimplexCategory.δ j ≫ α) (hδ0_zero j hj α hα0))
        have hcomp : horn.IsCompatible faces := by
          rw [horn.isCompatible_iff]; intro j l hj hl hjl
          apply SSet.yonedaEquiv.injective
          rw [yonedaEquiv_δ_comp, yonedaEquiv_δ_comp]
          dsimp only [faces]
          rw [SSet.yonedaEquiv.apply_symm_apply, SSet.yonedaEquiv.apply_symm_apply]
          have hle : j.castPred (Fin.ne_last_of_lt hjl) ≤ l.pred (Fin.ne_zero_of_lt hjl) := by
            rw [Fin.le_def]; change j.1 ≤ l.1 - 1; omega
          have hδδ : SimplexCategory.δ (l.pred (Fin.ne_zero_of_lt hjl)) ≫ SimplexCategory.δ j =
              SimplexCategory.δ (j.castPred (Fin.ne_last_of_lt hjl)) ≫ SimplexCategory.δ l := by
            have h := SimplexCategory.δ_comp_δ hle
            simpa [Fin.castSucc_castPred, Fin.succ_pred] using h.symm
          cases d with
          | zero =>
            have h1 := (T 0 (le_refl 0)).2 (SimplexCategory.δ j ≫ α) (hδ0_zero j hj α hα0) m (le_refl m)
              (SimplexCategory.δ (l.pred (Fin.ne_zero_of_lt hjl)))
            have h2 := (T 0 (le_refl 0)).2 (SimplexCategory.δ l ≫ α) (hδ0_zero l hl α hα0) m (le_refl m)
              (SimplexCategory.δ (j.castPred (Fin.ne_last_of_lt hjl)))
            change X.map (SimplexCategory.δ (l.pred (Fin.ne_zero_of_lt hjl))).op _ =
              X.map (SimplexCategory.δ (j.castPred (Fin.ne_last_of_lt hjl))).op _
            rw [h1, h2, ← Category.assoc, ← Category.assoc, hδδ]
          | succ d' =>
            have hl' : l.pred (Fin.ne_zero_of_lt hjl) ≠ 0 := by
              intro h0; have : l.1 - 1 = 0 := congrArg Fin.val h0
              have hj0 : 0 < j.1 := Nat.pos_of_ne_zero (fun e => hj (Fin.ext e))
              have hlt : j.1 < l.1 := hjl; omega
            have hj' : j.castPred (Fin.ne_last_of_lt hjl) ≠ 0 := by
              intro h0; exact hj (Fin.ext (show j.1 = 0 from congrArg Fin.val h0))
            rw [hTface d' (le_refl (d' + 1)) (SimplexCategory.δ j ≫ α) (hδ0_zero j hj α hα0) _ hl',
                hTface d' (le_refl (d' + 1)) (SimplexCategory.δ l ≫ α) (hδ0_zero l hl α hα0) _ hj']
            have hdep : ∀ (α₁ α₂ : ⦋m + d' + 1⦌ ⟶ ⦋m + D + 1⦌) (h₁ : α₁.toOrderHom 0 = 0)
                (h₂ : α₂.toOrderHom 0 = 0), α₁ = α₂ →
                (T d' (Nat.le_succ d')).1 α₁ h₁ = (T d' (Nat.le_succ d')).1 α₂ h₂ := by
              rintro _ _ _ _ rfl; rfl
            exact hdep _ _ _ _ (by rw [← Category.assoc, ← Category.assoc, hδδ])
        let σ : X _⦋m + (d + 1) + 1⦌ := SSet.yonedaEquiv hcomp.liftOfKanComplex
        have hσ_face : ∀ (j : Fin (m + (d + 1) + 2)) (hj : j ≠ 0),
            X.δ j σ = (T d (le_refl d)).1 (SimplexCategory.δ j ≫ α) (hδ0_zero j hj α hα0) := fun j hj => by
          have h1 := congrArg SSet.yonedaEquiv (hcomp.δ_liftOfKanComplex j hj)
          rw [yonedaEquiv_δ_comp] at h1
          exact h1.trans (SSet.yonedaEquiv.apply_symm_apply _)
        refine ⟨σ, hσ_face, fun k hk φ => ?_⟩
        obtain ⟨j, hj0, hjmiss⟩ := exists_ne_notMem_range (k := k) (q := m + d + 1) (by omega) 0 φ
        obtain ⟨ψ, hψ⟩ := factor_hom_through_δ φ j hjmiss
        rw [← hψ, op_comp, Functor.map_comp_apply]
        change X.map ψ.op (X.δ j σ) = g k hk ((ψ ≫ SimplexCategory.δ j) ≫ α)
        rw [hσ_face j hj0, (T d (le_refl d)).2 _ _ k hk ψ, Category.assoc]
      let next : Data (d + 1) :=
        ⟨fun α hα0 => (hstep α hα0).choose, fun α hα0 => (hstep α hα0).choose_spec.2⟩
      refine ⟨fun i hi => if h : i ≤ d then T i h else by
        obtain rfl : i = d + 1 := by omega
        exact next, fun i hi α hα0 j hj => ?_⟩
      dsimp only
      by_cases hid : i + 1 ≤ d
      · rw [dif_pos hid, dif_pos (Nat.le_of_succ_le hid)]
        exact hTface i hid α hα0 j hj
      · have hid_eq : i = d := by omega
        subst hid_eq
        rw [dif_neg (Nat.not_succ_le_self i), dif_pos (le_refl i)]
        exact (hstep α hα0).choose_spec.1 j hj
  obtain ⟨T, _⟩ := hbuild D
  refine ⟨(T D (le_refl D)).1 (𝟙 ⦋m + D + 1⦌) rfl, fun k hk φ => ?_⟩
  rw [(T D (le_refl D)).2 (𝟙 ⦋m + D + 1⦌) rfl k hk φ, Category.comp_id]

/-- Horn lifting for `postnikovStage X m` (for any Kan complex `X` and `m : ℕ`). -/
private lemma postnikovStage_horn_lift {X : SSet.{0}} [KanComplex X] (m q : ℕ) (i : Fin (q + 2))
    (f : (Λ[q + 1, i] : SSet.{0}) ⟶ postnikovStage X m) :
    ∃ l : Δ[q + 1] ⟶ postnikovStage X m, Λ[q + 1, i].ι ≫ l = f := by
  by_cases hq : q ≤ m + 1
  · let faceRep : ∀ (j : Fin (q + 2)) (_ : j ≠ i), X _⦋q⦌ := fun j hj =>
      (Quotient.exists_rep (SSet.yonedaEquiv (horn.ι i j hj ≫ f))).choose
    have hfaceRep : ∀ (j : Fin (q + 2)) (hj : j ≠ i),
        postnikovMk (n := m) (faceRep j hj) = SSet.yonedaEquiv (horn.ι i j hj ≫ f) :=
      fun j hj => (Quotient.exists_rep _).choose_spec
    let faces : ∀ (j : Fin (q + 2)) (_ : j ≠ i), Δ[q] ⟶ X :=
      fun j hj => SSet.yonedaEquiv.symm (faceRep j hj)
    have hcomp : horn.IsCompatible faces := by
      cases q with
      | zero => simp
      | succ q' =>
        rw [horn.isCompatible_iff]; intro j l hj hl hjl
        apply SSet.yonedaEquiv.injective
        rw [yonedaEquiv_δ_comp, yonedaEquiv_δ_comp]
        dsimp only [faces]
        rw [SSet.yonedaEquiv.apply_symm_apply, SSet.yonedaEquiv.apply_symm_apply]
        rw [← postnikovMk_eq_iff_of_le (n := m) (by omega)]
        change (postnikovStage X m).δ (l.pred (Fin.ne_zero_of_lt hjl)) (postnikovMk (n := m) (faceRep j hj)) =
          (postnikovStage X m).δ (j.castPred (Fin.ne_last_of_lt hjl)) (postnikovMk (n := m) (faceRep l hl))
        rw [hfaceRep j hj, hfaceRep l hl, ← yonedaEquiv_δ_comp, ← yonedaEquiv_δ_comp]
        have hle : j.castPred (Fin.ne_last_of_lt hjl) ≤ l.pred (Fin.ne_zero_of_lt hjl) := by
          rw [Fin.le_def]; change j.1 ≤ l.1 - 1; omega
        have hδδ : stdSimplex.δ (l.pred (Fin.ne_zero_of_lt hjl)) ≫ horn.ι i j hj =
            stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjl)) ≫ horn.ι i l hl := by
          rw [← cancel_mono Λ[q' + 2, i].ι, Category.assoc, Category.assoc, horn.ι_ι, horn.ι_ι]
          simpa [Fin.castSucc_castPred, Fin.succ_pred] using (stdSimplex.δ_comp_δ hle).symm
        rw [← Category.assoc, ← Category.assoc, hδδ]
    let σ : X _⦋q + 1⦌ := SSet.yonedaEquiv hcomp.liftOfKanComplex
    refine ⟨SSet.yonedaEquiv.symm (postnikovMk (n := m) σ), ?_⟩
    ext ⟨⟨r⟩⟩ ⟨ψ, hψ⟩
    obtain ⟨j, hj, hjmiss⟩ := (SSet.mem_horn_iff_notMem_range ψ i).mp hψ
    obtain ⟨ψ', hψ'⟩ := factor_through_δ_of_miss ψ j (fun a ha => hjmiss ⟨a, ha⟩)
    have hδj : stdSimplex.δ j ≫ SSet.yonedaEquiv.symm (postnikovMk (n := m) σ) = horn.ι i j hj ≫ f := by
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_δ_comp, SSet.yonedaEquiv.apply_symm_apply]
      have h2 : X.δ j σ = faceRep j hj := by
        have h1 := congrArg SSet.yonedaEquiv (hcomp.δ_liftOfKanComplex j hj)
        rw [yonedaEquiv_δ_comp] at h1
        exact h1.trans (SSet.yonedaEquiv.apply_symm_apply _)
      change postnikovMk (n := m) (X.δ j σ) = _
      rw [h2, hfaceRep j hj]
    have hψ_eq : (⟨ψ, hψ⟩ : (Λ[q + 1, i] : SSet.{0}) _⦋r⦌) = (horn.ι i j hj).app (op ⦋r⦌) ψ' :=
      Subtype.ext hψ'.symm
    change (SSet.yonedaEquiv.symm (postnikovMk (n := m) σ)).app (op ⦋r⦌) ψ = f.app (op ⦋r⦌) ⟨ψ, hψ⟩
    rw [hψ_eq, ← hψ']
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hδj (op ⦋r⦌)) ψ'
  · have hq' : m + 2 ≤ q := by omega
    have hmem_horn : ∀ {r : ℕ} (_ : r ≤ m + 1) (φ : ⦋r⦌ ⟶ ⦋q + 1⦌),
        stdSimplex.objEquiv.symm φ ∈ (Λ[q + 1, i] : Δ[q + 1].Subcomplex).obj (op ⦋r⦌) := by
      intro r hr φ
      rw [SSet.horn_obj_eq_univ i r (by omega)]; trivial
    let g : ∀ (k : ℕ), k ≤ m → (⦋k⦌ ⟶ ⦋q + 1⦌) → X _⦋k⦌ := fun k hk φ =>
      (postnikovProjEquiv X m k hk).symm (f.app (op ⦋k⦌) ⟨stdSimplex.objEquiv.symm φ, hmem_horn (by omega) φ⟩)
    have hg_mk : ∀ (k : ℕ) (hk : k ≤ m) (φ : ⦋k⦌ ⟶ ⦋q + 1⦌),
        postnikovMk (n := m) (g k hk φ) = f.app (op ⦋k⦌) ⟨stdSimplex.objEquiv.symm φ, hmem_horn (by omega) φ⟩ :=
      fun k hk φ => (postnikovProjEquiv X m k hk).apply_symm_apply _
    obtain ⟨σ, hσ⟩ := exists_simplex_of_sk_extends m (q + 1) (by omega) g fun α => by
      obtain ⟨τ, hτ⟩ := Quotient.exists_rep (f.app (op ⦋m + 1⦌) ⟨stdSimplex.objEquiv.symm α, hmem_horn (le_refl _) α⟩)
      refine ⟨τ, fun k hk φ => ?_⟩
      rw [← postnikovMk_eq_iff_of_le (n := m) hk, hg_mk k hk (φ ≫ α)]
      have hτ' : postnikovMk (n := m) τ = f.app (op ⦋m + 1⦌) ⟨stdSimplex.objEquiv.symm α, hmem_horn (le_refl _) α⟩ := hτ
      change (postnikovStage X m).map φ.op (postnikovMk (n := m) τ) = _
      rw [hτ']
      have hnat := ConcreteCategory.congr_hom (f.naturality φ.op)
        ⟨stdSimplex.objEquiv.symm α, hmem_horn (le_refl _) α⟩
      exact hnat.symm.trans (congrArg (f.app (op ⦋k⦌)) (Subtype.ext (by
        apply stdSimplex.objEquiv.injective; ext a; rfl)))
    refine ⟨SSet.yonedaEquiv.symm (postnikovMk (n := m) σ), ?_⟩
    ext ⟨⟨r⟩⟩ ⟨ψ, hψ⟩
    obtain ⟨u, hu⟩ := Quotient.exists_rep (f.app (op ⦋r⦌) ⟨ψ, hψ⟩)
    have hu' : postnikovMk (n := m) u = f.app (op ⦋r⦌) ⟨ψ, hψ⟩ := hu
    change postnikovMk (n := m) (X.map (stdSimplex.objEquiv ψ).op σ) = f.app (op ⦋r⦌) ⟨ψ, hψ⟩
    rw [← hu', postnikovMk_eq_iff]
    intro k hk φ
    rw [← Functor.map_comp_apply, ← op_comp, hσ k hk (φ ≫ stdSimplex.objEquiv ψ),
        ← postnikovMk_eq_iff_of_le (n := m) hk, hg_mk k hk (φ ≫ stdSimplex.objEquiv ψ)]
    change _ = (postnikovStage X m).map φ.op (postnikovMk (n := m) u)
    rw [hu']
    have hnat := ConcreteCategory.congr_hom (f.naturality φ.op) ⟨ψ, hψ⟩
    exact (congrArg (f.app (op ⦋k⦌)) (Subtype.ext (by
      apply stdSimplex.objEquiv.injective; ext a; rfl))).trans hnat

/-- Every Moore–Postnikov stage `postnikovStage X n` of a Kan complex `X` is a Kan complex. -/
instance postnikovStage_kanComplex (X : SSet.{0}) [KanComplex X] (n : ℕ) :
    KanComplex (postnikovStage X n) := by
  rw [SSet.KanComplex.iff]
  intro q i faces hf
  obtain ⟨l, hl⟩ := postnikovStage_horn_lift n q i hf.desc
  refine ⟨l, fun j hj => ?_⟩
  rw [← horn.ι_ι i j hj, Category.assoc, hl, hf.ι_desc j hj]

/-- Every Moore–Postnikov step projection `postnikovStep X n : P_{n + 1} X ⟶ P_n X` is a
Kan fibration (`HomotopicalAlgebra.Fibration`). -/
instance postnikovStep_fibration (K : SSet.{0}) [KanComplex K] (n : ℕ) :
    HomotopicalAlgebra.Fibration (postnikovStep K n) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  rintro A B u h
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at h
  obtain ⟨q, ⟨i⟩⟩ := h
  refine ⟨fun {f b} sq => ?_⟩
  by_cases hq : q ≤ n
  · obtain ⟨β, hβ⟩ := Quotient.exists_rep (SSet.yonedaEquiv b)
    let l : Δ[q + 1] ⟶ postnikovStage K (n + 1) := SSet.yonedaEquiv.symm (postnikovMk (n := n + 1) β)
    have hbot : l ≫ postnikovStep K n = b := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv.apply_symm_apply]
      exact hβ
    have htop : Λ[q + 1, i].ι ≫ l = f := by
      ext ⟨⟨r⟩⟩ ⟨ψ, hψ⟩
      obtain ⟨j, hj, hjmiss⟩ := (SSet.mem_horn_iff_notMem_range ψ i).mp hψ
      obtain ⟨ψ', hψ'⟩ := factor_through_δ_of_miss ψ j (fun a ha => hjmiss ⟨a, ha⟩)
      have hface : (stdSimplex.δ j ≫ l).app (op ⦋q⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋q⦌)) =
          (horn.ι i j hj ≫ f).app (op ⦋q⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋q⦌)) := by
        apply postnikovStep_injective_of_le K hq
        change ((stdSimplex.δ j ≫ l) ≫ postnikovStep K n).app (op ⦋q⦌) _ =
          ((horn.ι i j hj ≫ f) ≫ postnikovStep K n).app (op ⦋q⦌) _
        rw [Category.assoc, hbot, Category.assoc, sq.w, ← Category.assoc, horn.ι_ι]
      have hface_hom : stdSimplex.δ j ≫ l = horn.ι i j hj ≫ f := SSet.yonedaEquiv.injective hface
      have hψ_eq : (⟨ψ, hψ⟩ : (Λ[q + 1, i] : SSet.{0}) _⦋r⦌) = (horn.ι i j hj).app (op ⦋r⦌) ψ' :=
        Subtype.ext hψ'.symm
      change l.app (op ⦋r⦌) ψ = f.app (op ⦋r⦌) ⟨ψ, hψ⟩
      rw [hψ_eq, ← hψ']
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hface_hom (op ⦋r⦌)) ψ'
    exact ⟨⟨{ l := l, fac_left := htop, fac_right := hbot }⟩⟩
  · obtain ⟨l, htop⟩ := postnikovStage_horn_lift (X := K) (n + 1) q i f
    have hbot : l ≫ postnikovStep K n = b := by
      apply SSet.yonedaEquiv.injective
      obtain ⟨σ, hσ⟩ := Quotient.exists_rep (SSet.yonedaEquiv l)
      obtain ⟨β, hβ⟩ := Quotient.exists_rep (SSet.yonedaEquiv b)
      change (postnikovStep K n).app (op ⦋q + 1⦌) (SSet.yonedaEquiv l) = SSet.yonedaEquiv b
      rw [← hσ, ← hβ]
      change postnikovMk (n := n) σ = postnikovMk (n := n) β
      rw [postnikovMk_eq_iff]
      intro k hk φ
      rw [← postnikovMk_eq_iff_of_le (n := n) hk]
      have hmem : stdSimplex.objEquiv.symm φ ∈ (Λ[q + 1, i] : Δ[q + 1].Subcomplex).obj (op ⦋k⦌) := by
        rw [SSet.horn_obj_eq_univ i k (by omega)]; trivial
      have hL : (l ≫ postnikovStep K n).app (op ⦋k⦌) (stdSimplex.objEquiv.symm φ) =
          postnikovMk (n := n) (K.map φ.op σ) := by
        have h1 : l.app (op ⦋k⦌) (stdSimplex.objEquiv.symm φ) = postnikovMk (n := n + 1) (K.map φ.op σ) := by
          have hn : l.app (op ⦋k⦌) ((Δ[q + 1]).map φ.op (stdSimplex.objEquiv.symm (𝟙 ⦋q + 1⦌))) =
              (postnikovStage K (n + 1)).map φ.op (l.app (op ⦋q + 1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋q + 1⦌))) :=
            ConcreteCategory.congr_hom (l.naturality φ.op) (stdSimplex.objEquiv.symm (𝟙 ⦋q + 1⦌))
          have harg : (Δ[q + 1]).map φ.op (stdSimplex.objEquiv.symm (𝟙 ⦋q + 1⦌)) = stdSimplex.objEquiv.symm φ := by
            apply stdSimplex.objEquiv.injective; ext a; rfl
          rw [harg] at hn
          exact hn.trans (by change (postnikovStage K (n + 1)).map φ.op (SSet.yonedaEquiv l) = _; rw [← hσ]; rfl)
        change (postnikovStep K n).app (op ⦋k⦌) (l.app (op ⦋k⦌) (stdSimplex.objEquiv.symm φ)) = _
        rw [h1]; rfl
      have hR : b.app (op ⦋k⦌) (stdSimplex.objEquiv.symm φ) = postnikovMk (n := n) (K.map φ.op β) := by
        have hn : b.app (op ⦋k⦌) ((Δ[q + 1]).map φ.op (stdSimplex.objEquiv.symm (𝟙 ⦋q + 1⦌))) =
            (postnikovStage K n).map φ.op (b.app (op ⦋q + 1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋q + 1⦌))) :=
          ConcreteCategory.congr_hom (b.naturality φ.op) (stdSimplex.objEquiv.symm (𝟙 ⦋q + 1⦌))
        have harg : (Δ[q + 1]).map φ.op (stdSimplex.objEquiv.symm (𝟙 ⦋q + 1⦌)) = stdSimplex.objEquiv.symm φ := by
          apply stdSimplex.objEquiv.injective; ext a; rfl
        rw [harg] at hn
        exact hn.trans (by change (postnikovStage K n).map φ.op (SSet.yonedaEquiv b) = _; rw [← hβ]; rfl)
      have hsq_eq : Λ[q + 1, i].ι ≫ l ≫ postnikovStep K n = Λ[q + 1, i].ι ≫ b := by
        rw [← Category.assoc, htop, sq.w]
      have hsq : (l ≫ postnikovStep K n).app (op ⦋k⦌) (stdSimplex.objEquiv.symm φ) =
          b.app (op ⦋k⦌) (stdSimplex.objEquiv.symm φ) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hsq_eq (op ⦋k⦌))
          ⟨stdSimplex.objEquiv.symm φ, hmem⟩
      rw [← hL, ← hR]; exact hsq
    exact ⟨⟨{ l := l, fac_left := htop, fac_right := hbot }⟩⟩

end KanAndFibration

end SymmetryPhysics.Topology.GeometricBordism.SimplicialPostnikov
