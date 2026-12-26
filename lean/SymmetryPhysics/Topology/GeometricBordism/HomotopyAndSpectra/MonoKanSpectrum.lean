/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.KanSpectrumGenEM
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SimplicialAdemRelations

/-!
# Monomorphic Replacement of Simplicial Kan Spectra

Constructs a canonical replacement `monoKanSpectrum E` of any `KanSpectrum E` whose loop-spectrum
structure maps `(monoKanSpectrum E).structMap n` are levelwise injective (`HasInjectiveStructMaps`),
together with a weak equivalence `monoKanSpectrumProj E : KanSpectrumMap (monoKanSpectrum E) E`
inducing bijections on all stable homotopy groups `π_k^s` and all mod-2 spectrum cohomology
groups `H^d(-; 𝔽₂)`:

1. `HasInjectiveStructMaps`, `emLoopMap_injective`, `genEMKanSpectrum_hasInjectiveStructMaps`,
   and `kanSpectrumHofib_hasInjectiveStructMaps`.
2. `contractibleEmbedTarget`, `embedIntoLoop`, `monoKanSpectrum`, `monoKanSpectrumProj`,
   `monoKanSpectrumProj_pi_bijective`, `reducedCohomologyMap_eq_of_homotopy`, and
   `monoKanSpectrumProj_coh_bijective`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
open SymmetryPhysics.Topology.GeometricBordism SimplicialOrderFaces SimplicialEM SimplicialEMLoop
  KanLoop KanHomotopy KanLoopPi KanSpectrumHofib KanSpectra KanSpectrumEM KanSpectrumGenEM
  ReducedSSetCohomology SpectrumCohomology
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.MonoKanSpectrum

private lemma neg_one_pow_zsmul_zmod2 (k : ℕ) (x : ZMod 2) : (-1 : ℤ) ^ k • x = x := by
  rcases Nat.even_or_odd k with h | h
  · rw [h.neg_one_pow, one_zsmul]
  · rw [h.neg_one_pow, neg_one_zsmul, Mod2CapProduct.zmod2_neg_eq]

lemma simEM_coboundary_eq_mod2 (X : SSet.{0}) (m : ℕ) (α : X _⦋m⦌ → ZMod 2) :
    SimplicialEM.coboundary (ZMod 2) X m α = SimplicialOrderFaces.coboundary (ofSSet X) m α := by
  funext σ; change ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • α (X.δ i σ) = ∑ i : Fin (m + 2), α (X.δ i σ)
  exact Finset.sum_congr rfl fun i _ => neg_one_pow_zsmul_zmod2 i.1 _

/-! ### 1. Injective Spectrum Structure Maps -/

/-- A `KanSpectrum` has injective structure maps if `(E.structMap n).app q` is injective at every `(n, q)`. -/
def HasInjectiveStructMaps (E : KanSpectrum) : Prop :=
  ∀ (n : ℕ) (q : SimplexCategoryᵒᵖ), Function.Injective ((E.structMap n).app q)

private def coneZero {k n : ℕ} (ψ : (Δ[k] : SSet.{0}) _⦋n⦌) : (Δ[k + 1] : SSet.{0}) _⦋n + 1⦌ :=
  SSet.stdSimplex.objMk.{0} (m := op ⦋n + 1⦌)
    ⟨Fin.cases 0 fun a => (ψ a).succ, fun i j hij =>
      Fin.cases (fun _ => Fin.zero_le _)
        (fun a => Fin.cases (fun h => absurd h (not_le_of_gt (Fin.succ_pos a)))
          (fun _ hab => Fin.succ_le_succ_iff.mpr (SSet.stdSimplex.monotone_apply ψ (Fin.succ_le_succ_iff.mp hab))) j) i hij⟩

private def predStdSimp {k n : ℕ} (φ : (Δ[k + 1] : SSet.{0}) _⦋n⦌) (h : ∀ a : Fin (n + 1), φ a ≠ 0) :
    (Δ[k] : SSet.{0}) _⦋n⦌ :=
  SSet.stdSimplex.objMk.{0} (m := op ⦋n⦌)
    ⟨fun a => (φ a).pred (h a), fun _ _ hab => by
      change (φ _).1 - 1 ≤ (φ _).1 - 1; exact Nat.sub_le_sub_right (SSet.stdSimplex.monotone_apply φ hab) 1⟩

/-- `emLoopMap G n` is levelwise injective at every simplex dimension `q`. -/
lemma emLoopMap_injective (G : Type) [AddCommGroup G] (n : ℕ) (q : SimplexCategoryᵒᵖ) :
    Function.Injective ((emLoopMap G n).app q) := by
  intro α β h; apply Subtype.ext; funext ψ
  have heval : ∀ (γ : (simplicialEM G n).obj q),
      (((emLoopMap G n).app q γ).1.1 (coneZero ψ)) = γ.1 ψ := fun γ => by
    change ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        (if h : ∀ a : Fin (n + 1), (Δ[q.unop.len + 1].δ i (coneZero ψ)) a ≠ 0 then
          γ.1 (predStdSimp (Δ[q.unop.len + 1].δ i (coneZero ψ)) h) else 0) = γ.1 ψ
    rw [Fin.sum_univ_succ]
    have h0 : ∀ a : Fin (n + 1), (Δ[q.unop.len + 1].δ 0 (coneZero ψ)) a ≠ 0 :=
      fun a => Fin.succ_ne_zero (ψ a)
    have hrest : ∀ r : Fin (n + 1), ¬ ∀ a : Fin (n + 1), (Δ[q.unop.len + 1].δ r.succ (coneZero ψ)) a ≠ 0 :=
      fun r hr => hr 0 rfl
    simp only [Fin.val_zero, pow_zero, one_zsmul, dif_pos h0]
    have hsum0 : ∑ r : Fin (n + 1), (-1 : ℤ) ^ (r.succ : ℕ) •
        (if h : ∀ a : Fin (n + 1), (Δ[q.unop.len + 1].δ r.succ (coneZero ψ)) a ≠ 0 then
          γ.1 (predStdSimp (Δ[q.unop.len + 1].δ r.succ (coneZero ψ)) h) else 0) = 0 :=
      Finset.sum_eq_zero fun r _ => by rw [dif_neg (hrest r), smul_zero]
    rw [hsum0, add_zero]
    exact congrArg γ.1 (SSet.stdSimplex.ext _ _ fun a => Fin.ext rfl)
  rw [← heval α, ← heval β, h]

/-- Every generalized EM Kan spectrum has injective structure maps. -/
theorem genEMKanSpectrum_hasInjectiveStructMaps (g : ℕ → ℕ) :
    HasInjectiveStructMaps (genEMKanSpectrum g) := by
  intro n q x y h; funext d i
  have hdi : ((genEMLoopMap g n).app q x).1 d i = ((genEMLoopMap g n).app q y).1 d i :=
    congrFun (congrFun (congrArg Subtype.val h) d) i
  have hcast : ∀ {a b : ℕ} (hab : a = b) (u v : (simplicialEM (ZMod 2) a).obj (op (shiftObj q.unop))),
      ((hab ▸ 𝟙 (simplicialEM (ZMod 2) a) : simplicialEM (ZMod 2) a ⟶ simplicialEM (ZMod 2) b).app _ u =
       (hab ▸ 𝟙 (simplicialEM (ZMod 2) a) : simplicialEM (ZMod 2) a ⟶ simplicialEM (ZMod 2) b).app _ v) → u = v := by
    rintro _ _ rfl _ _ huv; exact huv
  exact emLoopMap_injective (ZMod 2) (n + d) q (Subtype.ext (hcast (by omega) _ _ hdi))

/-- Homotopy fiber `kanSpectrumHofib f` preserves `HasInjectiveStructMaps`. -/
theorem kanSpectrumHofib_hasInjectiveStructMaps {E F : KanSpectrum} (f : KanSpectrumMap E F)
    (hE : HasInjectiveStructMaps E) (hF : HasInjectiveStructMaps F) :
    HasInjectiveStructMaps (kanSpectrumHofib f) := by
  intro n q z₁ z₂ h
  have h1 : ((E.structMap n).app q z₁.1.1).1 = ((E.structMap n).app q z₂.1.1).1 :=
    congrArg (fun u => u.1.1.1) h
  have h2 : ((F.structMap n).app (op (shiftObj q.unop)) z₁.1.2.1).1 =
      ((F.structMap n).app (op (shiftObj q.unop)) z₂.1.2.1).1 :=
    congrArg (fun u => u.1.1.2.1) h
  exact Subtype.ext (Prod.ext (hE n q (Subtype.ext h1)) (Subtype.ext (hF n (op (shiftObj q.unop)) (Subtype.ext h2))))

/-! ### 2. Contractible Target `contractibleEmbedTarget` and Pointed Monomorphism -/

/-- Contractible target `∏_{r : ℕ} W K(X_r → 𝔽₂, r + 1)` receiving a pointed monomorphism from `X`. -/
def contractibleEmbedTarget (X : SSet.{0}) : SSet.{0} where
  obj q := ∀ r : ℕ, (simplicialEMPath (X _⦋r⦌ → ZMod 2) (r + 1)).obj q
  map φ := TypeCat.ofHom fun w r => (simplicialEMPath (X _⦋r⦌ → ZMod 2) (r + 1)).map φ (w r)
  map_id q := by ext w r; exact ConcreteCategory.congr_hom ((simplicialEMPath (X _⦋r⦌ → ZMod 2) (r + 1)).map_id q) (w r)
  map_comp φ ψ := by ext w r; exact ConcreteCategory.congr_hom ((simplicialEMPath (X _⦋r⦌ → ZMod 2) (r + 1)).map_comp φ ψ) (w r)

/-- Basepoint `0` of `contractibleEmbedTarget X`. -/
def contractibleEmbedTargetBase (X : SSet.{0}) : (contractibleEmbedTarget X) _⦋0⦌ := fun r => simplicialEMPathBase (X _⦋r⦌ → ZMod 2) (r + 1)
private instance simplicialEMPath_kanComplex (G : Type) [AddCommGroup G] (m : ℕ) : SSet.KanComplex (simplicialEMPath G m) := by
  rw [SSet.KanComplex.iff]; intro k i f hf
  let α : Cochain G Λ[k + 1, i] m := simplicialEMPathHomEquivCochain G Λ[k + 1, i] m hf.desc
  let β : Cochain G Δ[k + 1] m := fun σ => if h : ∃ τ : (Λ[k + 1, i] : SSet.{0}) _⦋m⦌, Λ[k + 1, i].ι.app (op ⦋m⦌) τ = σ then α h.choose else 0
  let w : Δ[k + 1] ⟶ simplicialEMPath G m := (simplicialEMPathHomEquivCochain G Δ[k + 1] m).symm β
  have hιw : Λ[k + 1, i].ι ≫ w = hf.desc := by
    apply (simplicialEMPathHomEquivCochain G Λ[k + 1, i] m).injective
    rw [simplicialEMPathHomEquivCochain_natural, (simplicialEMPathHomEquivCochain G Δ[k + 1] m).apply_symm_apply]
    funext τ; change β (Λ[k + 1, i].ι.app (op ⦋m⦌) τ) = α τ
    have hex : ∃ τ' : (Λ[k + 1, i] : SSet.{0}) _⦋m⦌, Λ[k + 1, i].ι.app (op ⦋m⦌) τ' = Λ[k + 1, i].ι.app (op ⦋m⦌) τ := ⟨τ, rfl⟩
    simp only [β, dif_pos hex]; exact congrArg α (Subtype.ext hex.choose_spec)
  refine ⟨w, fun j hj => by rw [← SSet.horn.ι_ι i j hj, Category.assoc, hιw, hf.ι_desc j hj]⟩
instance contractibleEmbedTarget_kanComplex (X : SSet.{0}) : SSet.KanComplex (contractibleEmbedTarget X) := by
  rw [SSet.KanComplex.iff]; intro k i f hf
  let proj : ∀ r : ℕ, contractibleEmbedTarget X ⟶ simplicialEMPath (X _⦋r⦌ → ZMod 2) (r + 1) :=
    fun r => { app := fun _ => TypeCat.ofHom fun w => w r, naturality := fun _ _ _ => rfl }
  have hcomp : ∀ r : ℕ, ∃ w : Δ[k + 1] ⟶ simplicialEMPath (X _⦋r⦌ → ZMod 2) (r + 1), Λ[k + 1, i].ι ≫ w = hf.desc ≫ proj r :=
    fun r => by obtain ⟨w, hw⟩ := SSet.KanComplex.hornFilling (hf.desc ≫ proj r); exact ⟨w, hw.symm⟩
  choose w hw using hcomp
  refine ⟨{ app := fun q => TypeCat.ofHom fun σ r => (w r).app q σ
            naturality := fun _ _ φ => by ext σ; funext r; exact ConcreteCategory.congr_hom ((w r).naturality φ) σ }, fun j hj => ?_⟩
  ext q σ; funext r
  have h1 : SSet.stdSimplex.δ j ≫ w r = f j hj ≫ proj r := by rw [← SSet.horn.ι_ι i j hj, Category.assoc, hw r, ← Category.assoc, hf.ι_desc j hj]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h1 q) σ

/-- Pointed contraction of `contractibleEmbedTarget X` fixing `contractibleEmbedTargetBase X` strictly. -/
def contractibleEmbedTarget_contr (X : SSet.{0}) :
    SSet.Homotopy (𝟙 (contractibleEmbedTarget X)) (SSet.const (contractibleEmbedTargetBase X)) where
  h := { app := fun q => TypeCat.ofHom fun p r =>
           let pt : (simplicialEMPath (X _⦋r⦌ → ZMod 2) (r + 1) ⊗ Δ[1]).obj q := (p.1 r, p.2)
           (simplicialEMPath_contractible (X _⦋r⦌ → ZMod 2) (r + 1)).h.app q pt
         naturality := fun q₁ q₂ φ => by
           ext ⟨w, t⟩; funext r
           let pt : (simplicialEMPath (X _⦋r⦌ → ZMod 2) (r + 1) ⊗ Δ[1]).obj q₁ := (w r, t)
           exact ConcreteCategory.congr_hom ((simplicialEMPath_contractible (X _⦋r⦌ → ZMod 2) (r + 1)).h.naturality φ) pt }
  h₀ := by ext q w; funext r; exact ConcreteCategory.congr_hom (NatTrans.congr_app (simplicialEMPath_contractible _ (r + 1)).h₀ q) (w r)
  h₁ := by ext q w; funext r; exact ConcreteCategory.congr_hom (NatTrans.congr_app (simplicialEMPath_contractible _ (r + 1)).h₁ q) (w r)
  rel := by ext q ⟨⟨_, hx⟩, _⟩; exact hx.elim

private lemma simplicialEMPath_contr_zero (G : Type) [AddCommGroup G] (m : ℕ)
    (q : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{0}).obj q) :
    let pt : (simplicialEMPath G m ⊗ Δ[1]).obj q := (constSimplex (simplicialEMPath G m) (simplicialEMPathBase G m) q.unop, t)
    (simplicialEMPath_contractible G m).h.app q pt = constSimplex (simplicialEMPath G m) (simplicialEMPathBase G m) q.unop := by
  intro pt; funext φ
  change (if (Δ[1].map (SSet.stdSimplex.objEquiv φ).op t) 0 = 0 then (0 : G) else 0) = 0
  split_ifs <;> rfl

private lemma contractibleEmbedTarget_contr_base (X : SSet.{0}) (q : SimplexCategoryᵒᵖ) (t : (Δ[1] : SSet.{0}).obj q) :
    let pt : (contractibleEmbedTarget X ⊗ Δ[1]).obj q :=
      (constSimplex (contractibleEmbedTarget X) (contractibleEmbedTargetBase X) q.unop, t)
    (contractibleEmbedTarget_contr X).h.app q pt =
      constSimplex (contractibleEmbedTarget X) (contractibleEmbedTargetBase X) q.unop := by
  intro pt; funext r; exact simplicialEMPath_contr_zero (X _⦋r⦌ → ZMod 2) (r + 1) q t

private def predHom {qLen r : ℕ} (φ : (Δ[qLen + 1] : SSet.{0}) _⦋r + 1⦌)
    (h : ∀ a : Fin (r + 1), φ a.succ ≠ 0) : ⦋r⦌ ⟶ ⦋qLen⦌ :=
  SimplexCategory.mkHom
    ⟨fun a => (φ a.succ).pred (h a), fun _ _ hab => by
      change (φ _).1 - 1 ≤ (φ _).1 - 1
      exact Nat.sub_le_sub_right (SSet.stdSimplex.monotone_apply φ (Fin.succ_le_succ_iff.mpr hab)) 1⟩

/-- Pointed levelwise-injective map `X ⟶ Ω_L(contractibleEmbedTarget X)`. -/
def embedIntoLoop (X : SSet.{0}) (x₀ : X _⦋0⦌) :
    X ⟶ kanLoopSpace (contractibleEmbedTarget X) (contractibleEmbedTargetBase X) where
  app q := TypeCat.ofHom fun x =>
    ⟨fun r φ =>
      if h : φ 0 = 0 ∧ ∀ a : Fin (r + 1), φ a.succ ≠ 0 then
        fun y => (if X.map (predHom φ h.2).op x = y then (1 : ZMod 2) else 0) +
          (if constSimplex X x₀ ⦋r⦌ = y then 1 else 0)
      else 0,
     funext fun r => funext fun φ => by
       let φ0 : (Δ[q.unop.len + 1] : SSet.{0}) _⦋r + 1⦌ :=
         (SSet.stdSimplex.map (fromZero q.unop)).app (op ⦋r + 1⦌) φ
       exact (dif_neg (fun h => h.2 0 rfl) :
         (if h : φ0 0 = 0 ∧ ∀ a : Fin (r + 1), φ0 a.succ ≠ 0 then
           fun y => (if X.map (predHom φ0 h.2).op x = y then (1 : ZMod 2) else 0) + (if constSimplex X x₀ ⦋r⦌ = y then 1 else 0)
         else 0) = 0),
     funext fun r => funext fun φ => by
       let φ0 : (Δ[q.unop.len + 1] : SSet.{0}) _⦋r + 1⦌ :=
         (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin (q.unop.len + 2)))).app (op ⦋r + 1⦌) φ
       exact (dif_neg (fun h => Fin.succ_ne_zero (φ 0) h.1) :
         (if h : φ0 0 = 0 ∧ ∀ a : Fin (r + 1), φ0 a.succ ≠ 0 then
           fun y => (if X.map (predHom φ0 h.2).op x = y then (1 : ZMod 2) else 0) + (if constSimplex X x₀ ⦋r⦌ = y then 1 else 0)
         else 0) = 0)⟩
  naturality q₁ q₂ f := by
    ext x; apply Subtype.ext; funext r φ
    have hiff : ((SSet.stdSimplex.map (shiftMap f.unop)).app (op ⦋r + 1⦌) φ 0 = 0 ∧
        ∀ a : Fin (r + 1), (SSet.stdSimplex.map (shiftMap f.unop)).app (op ⦋r + 1⦌) φ a.succ ≠ 0) ↔
        (φ 0 = 0 ∧ ∀ a : Fin (r + 1), φ a.succ ≠ 0) := by
      have h0 : ∀ v : Fin (q₂.unop.len + 2), ((shiftMap f.unop).toOrderHom v = 0) ↔ v = 0 := fun v =>
        Fin.cases ⟨fun _ => rfl, fun _ => rfl⟩
          (fun j => ⟨fun h => absurd h (Fin.succ_ne_zero _), fun h => absurd h (Fin.succ_ne_zero _)⟩) v
      exact and_congr (h0 (φ 0)) (forall_congr' fun a => not_congr (h0 (φ a.succ)))
    by_cases hφ : φ 0 = 0 ∧ ∀ a : Fin (r + 1), φ a.succ ≠ 0
    · change (if h : φ 0 = 0 ∧ ∀ a : Fin (r + 1), φ a.succ ≠ 0 then
          fun y => (if X.map (predHom φ h.2).op (X.map f x) = y then (1 : ZMod 2) else 0) + (if constSimplex X x₀ ⦋r⦌ = y then 1 else 0) else 0) =
        (if h : ((SSet.stdSimplex.map (shiftMap f.unop)).app (op ⦋r + 1⦌) φ) 0 = 0 ∧ ∀ a : Fin (r + 1), ((SSet.stdSimplex.map (shiftMap f.unop)).app (op ⦋r + 1⦌) φ) a.succ ≠ 0 then
          fun y => (if X.map (predHom ((SSet.stdSimplex.map (shiftMap f.unop)).app (op ⦋r + 1⦌) φ) h.2).op x = y then (1 : ZMod 2) else 0) + (if constSimplex X x₀ ⦋r⦌ = y then 1 else 0) else 0)
      rw [dif_pos hφ, dif_pos (hiff.mpr hφ)]; funext y
      have hcomp : predHom φ hφ.2 ≫ f.unop = predHom ((SSet.stdSimplex.map (shiftMap f.unop)).app (op ⦋r + 1⦌) φ) (hiff.mpr hφ).2 := by
        ext a; change (f.unop.toOrderHom ((φ a.succ).pred (hφ.2 a))).1 = (((shiftMap f.unop).toOrderHom (φ a.succ)).1 - 1)
        conv_rhs => rw [(Fin.succ_pred (φ a.succ) (hφ.2 a)).symm]
        rfl
      rw [← hcomp, op_comp, X.map_comp]; rfl
    · change (if h : φ 0 = 0 ∧ ∀ a : Fin (r + 1), φ a.succ ≠ 0 then
          fun y => (if X.map (predHom φ h.2).op (X.map f x) = y then (1 : ZMod 2) else 0) + (if constSimplex X x₀ ⦋r⦌ = y then 1 else 0) else 0) =
        (if h : ((SSet.stdSimplex.map (shiftMap f.unop)).app (op ⦋r + 1⦌) φ) 0 = 0 ∧ ∀ a : Fin (r + 1), ((SSet.stdSimplex.map (shiftMap f.unop)).app (op ⦋r + 1⦌) φ) a.succ ≠ 0 then
          fun y => (if X.map (predHom ((SSet.stdSimplex.map (shiftMap f.unop)).app (op ⦋r + 1⦌) φ) h.2).op x = y then (1 : ZMod 2) else 0) + (if constSimplex X x₀ ⦋r⦌ = y then 1 else 0) else 0)
      rw [dif_neg hφ, dif_neg (fun h => hφ (hiff.mp h))]

lemma embedIntoLoop_base (X : SSet.{0}) (x₀ : X _⦋0⦌) :
    (embedIntoLoop X x₀).app (op ⦋0⦌) x₀ =
      kanLoopBase (contractibleEmbedTarget X) (contractibleEmbedTargetBase X) := by
  apply Subtype.ext; funext r φ
  change (if h : φ 0 = 0 ∧ ∀ a : Fin (r + 1), φ a.succ ≠ 0 then _ else 0) = 0
  split_ifs with h
  · funext y
    change (if X.map (predHom φ h.2).op x₀ = y then (1 : ZMod 2) else 0) + (if constSimplex X x₀ ⦋r⦌ = y then 1 else 0) = 0
    have hx : X.map (predHom φ h.2).op x₀ = constSimplex X x₀ ⦋r⦌ := by
      have : predHom φ h.2 = toZero ⦋r⦌ := by ext a; exact congrArg Fin.val (Fin.eq_zero _)
      rw [this]; rfl
    rw [hx, Mod2CapProduct.zmod2_add_self]
  · rfl

lemma embedIntoLoop_injective (X : SSet.{0}) (x₀ : X _⦋0⦌) (q : SimplexCategoryᵒᵖ) :
    Function.Injective ((embedIntoLoop X x₀).app q) := by
  intro x₁ x₂ h
  let r := q.unop.len
  let φid : (Δ[r + 1] : SSet.{0}) _⦋r + 1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋r + 1⦌)
  have hφ : φid 0 = 0 ∧ ∀ a : Fin (r + 1), φid a.succ ≠ 0 := ⟨rfl, fun a => Fin.succ_ne_zero a⟩
  have heval : ∀ (x : X.obj q) (y : X _⦋r⦌),
      ((embedIntoLoop X x₀).app q x).1 r φid y =
        (if X.map (𝟙 q.unop).op x = y then (1 : ZMod 2) else 0) + (if constSimplex X x₀ ⦋r⦌ = y then 1 else 0) := by
    intro x y; change (if h : φid 0 = 0 ∧ ∀ a : Fin (r + 1), φid a.succ ≠ 0 then _ else (0 : X _⦋r⦌ → ZMod 2)) y = _
    rw [dif_pos hφ]
    have hid : predHom φid hφ.2 = 𝟙 q.unop := by ext a; rfl
    rw [hid]
  have heq : ∀ y : X _⦋r⦌,
      (if x₁ = y then (1 : ZMod 2) else 0) = (if x₂ = y then 1 else 0) := fun y => by
    have hy := congrFun (congrFun (congrFun (congrArg Subtype.val h) r) φid) y
    rw [heval x₁ y, heval x₂ y, op_id, X.map_id] at hy
    exact add_right_cancel hy
  have h1 := heq x₁; rw [if_pos rfl] at h1
  by_contra hne; rw [if_neg (Ne.symm hne)] at h1; exact one_ne_zero h1

/-! ### 3. Monomorphic Replacement `monoKanSpectrum` and Weak Equivalence -/

/-- Level-`n` space of the monomorphic replacement `monoKanSpectrum E`. -/
def monoKanSpace (E : KanSpectrum) (n : ℕ) : SSet.{0} :=
  match n with
  | 0 => E.space 0
  | n + 1 => E.space (n + 1) ⊗ contractibleEmbedTarget (monoKanSpace E n)

/-- Basepoint of `monoKanSpace E n`. -/
def monoKanBase (E : KanSpectrum) (n : ℕ) : (monoKanSpace E n) _⦋0⦌ :=
  match n with
  | 0 => E.base 0
  | n + 1 => (E.base (n + 1), contractibleEmbedTargetBase (monoKanSpace E n))

instance monoKanSpace_kan (E : KanSpectrum) (n : ℕ) : SSet.KanComplex (monoKanSpace E n) :=
  match n with
  | 0 => E.kan 0
  | n + 1 => by
    have := E.kan (n + 1); have := contractibleEmbedTarget_kanComplex (monoKanSpace E n)
    rw [SSet.KanComplex.iff]; intro k i f hf
    obtain ⟨w₁, hw₁⟩ := SSet.KanComplex.hornFilling (hf.desc ≫ fst _ _)
    obtain ⟨w₂, hw₂⟩ := SSet.KanComplex.hornFilling (hf.desc ≫ snd _ _)
    refine ⟨{ app := fun q => TypeCat.ofHom fun σ => (w₁.app q σ, w₂.app q σ)
              naturality := fun _ _ φ => by
                ext σ; change (_, _) = (_, _)
                exact Prod.ext (ConcreteCategory.congr_hom (w₁.naturality φ) σ) (ConcreteCategory.congr_hom (w₂.naturality φ) σ) },
      fun j hj => ?_⟩
    ext q σ; change (_, _) = _
    apply Prod.ext
    · have h1 : SSet.stdSimplex.δ j ≫ w₁ = f j hj ≫ fst _ _ :=
        calc SSet.stdSimplex.δ j ≫ w₁ = (SSet.horn.ι i j hj ≫ Λ[k + 1, i].ι) ≫ w₁ := by rw [SSet.horn.ι_ι]
          _ = SSet.horn.ι i j hj ≫ Λ[k + 1, i].ι ≫ w₁ := Category.assoc _ _ _
          _ = SSet.horn.ι i j hj ≫ hf.desc ≫ fst _ _ := by rw [← hw₁]
          _ = (SSet.horn.ι i j hj ≫ hf.desc) ≫ fst _ _ := (Category.assoc _ _ _).symm
          _ = f j hj ≫ fst _ _ := by rw [hf.ι_desc j hj]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h1 q) σ
    · have h2 : SSet.stdSimplex.δ j ≫ w₂ = f j hj ≫ snd _ _ :=
        calc SSet.stdSimplex.δ j ≫ w₂ = (SSet.horn.ι i j hj ≫ Λ[k + 1, i].ι) ≫ w₂ := by rw [SSet.horn.ι_ι]
          _ = SSet.horn.ι i j hj ≫ Λ[k + 1, i].ι ≫ w₂ := Category.assoc _ _ _
          _ = SSet.horn.ι i j hj ≫ hf.desc ≫ snd _ _ := by rw [← hw₂]
          _ = (SSet.horn.ι i j hj ≫ hf.desc) ≫ snd _ _ := (Category.assoc _ _ _).symm
          _ = f j hj ≫ snd _ _ := by rw [hf.ι_desc j hj]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h2 q) σ

/-- Level-`n` projection `monoKanSpace E n ⟶ E.space n`. -/
def monoKanProjLevel (E : KanSpectrum) (n : ℕ) : monoKanSpace E n ⟶ E.space n :=
  match n with
  | 0 => 𝟙 (E.space 0)
  | n + 1 => fst (E.space (n + 1)) (contractibleEmbedTarget (monoKanSpace E n))

lemma monoKanProjLevel_base (E : KanSpectrum) (n : ℕ) :
    (monoKanProjLevel E n).app (op ⦋0⦌) (monoKanBase E n) = E.base n :=
  match n with
  | 0 => rfl
  | _ + 1 => rfl

/-- Level-`n` section `E.space n ⟶ monoKanSpace E n` inserting basepoint `0`. -/
def monoKanInclLevel (E : KanSpectrum) (n : ℕ) : E.space n ⟶ monoKanSpace E n :=
  match n with
  | 0 => 𝟙 (E.space 0)
  | n + 1 =>
    { app := fun q => TypeCat.ofHom fun x => (x, constSimplex (contractibleEmbedTarget (monoKanSpace E n)) (contractibleEmbedTargetBase _) q.unop)
      naturality := fun _ _ φ => by ext x; exact Prod.ext rfl (constSimplex_map _ _ φ.unop).symm }

lemma monoKanInclLevel_base (E : KanSpectrum) (n : ℕ) :
    (monoKanInclLevel E n).app (op ⦋0⦌) (E.base n) = monoKanBase E n :=
  match n with
  | 0 => rfl
  | n + 1 => Prod.ext rfl (constSimplex_zero (contractibleEmbedTarget (monoKanSpace E n)) (contractibleEmbedTargetBase _))

lemma monoKanIncl_comp_proj (E : KanSpectrum) (n : ℕ) :
    monoKanInclLevel E n ≫ monoKanProjLevel E n = 𝟙 (E.space n) :=
  match n with
  | 0 => Category.id_comp _
  | _ + 1 => rfl

/-- Pointed contraction homotopy `𝟙 (monoKanSpace E n) ≃ monoKanProjLevel E n ≫ monoKanInclLevel E n`. -/
def monoKanLevel_homotopy (E : KanSpectrum) (n : ℕ) :
    SSet.Homotopy (𝟙 (monoKanSpace E n)) (monoKanProjLevel E n ≫ monoKanInclLevel E n) :=
  match n with
  | 0 => { h := fst (E.space 0) Δ[1], h₀ := by ext q x; rfl, h₁ := by ext q x; rfl,
           rel := by ext q ⟨⟨_, hx⟩, _⟩; exact hx.elim }
  | n + 1 =>
    let A := E.space (n + 1); let W := contractibleEmbedTarget (monoKanSpace E n)
    let H := contractibleEmbedTarget_contr (monoKanSpace E n)
    let h : (A ⊗ W) ⊗ Δ[1] ⟶ A ⊗ W :=
      lift (fst (A ⊗ W) Δ[1] ≫ fst A W) (lift (fst (A ⊗ W) Δ[1] ≫ snd A W) (snd (A ⊗ W) Δ[1]) ≫ H.h)
    have hι0_snd : SSet.ι₀ (X := A ⊗ W) ≫ lift (fst (A ⊗ W) Δ[1] ≫ snd A W) (snd (A ⊗ W) Δ[1]) = snd A W ≫ SSet.ι₀ (X := W) :=
      hom_ext _ _ (by simp [SSet.ι₀]) (by simp [SSet.ι₀])
    have hι1_snd : SSet.ι₁ (X := A ⊗ W) ≫ lift (fst (A ⊗ W) Δ[1] ≫ snd A W) (snd (A ⊗ W) Δ[1]) = snd A W ≫ SSet.ι₁ (X := W) :=
      hom_ext _ _ (by simp [SSet.ι₁]) (by simp [SSet.ι₁])
    { h := h
      h₀ := hom_ext _ _
        ((Category.assoc (SSet.ι₀ (X := A ⊗ W)) h (fst A W)).trans ((congrArg (SSet.ι₀ (X := A ⊗ W) ≫ ·) (lift_fst _ _)).trans
          ((Category.assoc _ _ _).symm.trans (by simp [SSet.ι₀]; exact (Category.id_comp _).symm))))
        ((Category.assoc (SSet.ι₀ (X := A ⊗ W)) h (snd A W)).trans ((congrArg (SSet.ι₀ (X := A ⊗ W) ≫ ·) (lift_snd _ _)).trans
          ((Category.assoc _ _ _).symm.trans (by rw [hι0_snd, Category.assoc, H.h₀, Category.comp_id]; exact (Category.id_comp _).symm))))
      h₁ := hom_ext _ _
        ((Category.assoc (SSet.ι₁ (X := A ⊗ W)) h (fst A W)).trans ((congrArg (SSet.ι₁ (X := A ⊗ W) ≫ ·) (lift_fst _ _)).trans
          ((Category.assoc _ _ _).symm.trans (by simp [SSet.ι₁]; rfl))))
        ((Category.assoc (SSet.ι₁ (X := A ⊗ W)) h (snd A W)).trans ((congrArg (SSet.ι₁ (X := A ⊗ W) ≫ ·) (lift_snd _ _)).trans
          ((Category.assoc _ _ _).symm.trans (by rw [hι1_snd, Category.assoc, H.h₁]; ext q p; exact const_app_eq W W (contractibleEmbedTargetBase (monoKanSpace E n)) q.unop p.2))))
      rel := by ext q ⟨⟨_, hx⟩, _⟩; exact hx.elim }

/-- Monomorphic replacement `monoKanSpectrum E` of any `KanSpectrum E`. -/
def monoKanSpectrum (E : KanSpectrum) : KanSpectrum where
  space := monoKanSpace E
  kan := monoKanSpace_kan E
  base := monoKanBase E
  structMap n :=
    { app := fun q => TypeCat.ofHom fun x =>
        let e := (E.structMap n).app q ((monoKanProjLevel E n).app q x)
        let w := (embedIntoLoop (monoKanSpace E n) (monoKanBase E n)).app q x
        ⟨(e.1, w.1), Prod.ext e.2.1 w.2.1, Prod.ext e.2.2 w.2.2⟩
      naturality := fun _ _ φ => by
        ext x; apply Subtype.ext; apply Prod.ext
        · have h1 := ConcreteCategory.congr_hom ((monoKanProjLevel E n).naturality φ) x
          have h2 := ConcreteCategory.congr_hom ((E.structMap n).naturality φ) ((monoKanProjLevel E n).app _ x)
          exact congrArg Subtype.val ((congrArg ((E.structMap n).app _) h1).trans h2)
        · exact congrArg Subtype.val (ConcreteCategory.congr_hom ((embedIntoLoop _ _).naturality φ) x) }
  structMap_base n := by
    apply Subtype.ext; apply Prod.ext
    · change ((E.structMap n).app (op ⦋0⦌) ((monoKanProjLevel E n).app (op ⦋0⦌) (monoKanBase E n))).1 = _
      rw [monoKanProjLevel_base E n, E.structMap_base n]; rfl
    · exact congrArg Subtype.val (embedIntoLoop_base (monoKanSpace E n) (monoKanBase E n))

theorem monoKanSpectrum_hasInjectiveStructMaps (E : KanSpectrum) :
    HasInjectiveStructMaps (monoKanSpectrum E) := fun n q _ _ h =>
  embedIntoLoop_injective (monoKanSpace E n) (monoKanBase E n) q
    (Subtype.ext (congrArg (fun (u : (kanLoopSpace (monoKanSpace E (n + 1)) (monoKanBase E (n + 1))).obj q) => u.1.2) h))

/-- Canonical weak-equivalence projection `monoKanSpectrum E ⟶ E`. -/
def monoKanSpectrumProj (E : KanSpectrum) : KanSpectrumMap (monoKanSpectrum E) E where
  level := monoKanProjLevel E
  level_base := monoKanProjLevel_base E
  comm _ := by ext q x; rfl

/-- `monoKanSpectrumProj E` induces an isomorphism on all stable homotopy groups `π_k^s`. -/
theorem monoKanSpectrumProj_pi_bijective (E : KanSpectrum) (k : ℤ) :
    Function.Bijective ((monoKanSpectrumProj E).inducedHom k) := by
  have hlvl : ∀ (n m : ℕ), Function.Bijective (kanSpectrumLevelMap (monoKanSpectrumProj E) n m) := fun n m => by
    refine ⟨fun x₁ x₂ h => ?_, fun y => ⟨Additive.ofMul (kanPiMap (monoKanInclLevel E n) (monoKanInclLevel_base E n) (m + 2) (Additive.toMul y)), ?_⟩⟩
    · refine congrArg Additive.ofMul ?_
      have hmul : kanPiMap (monoKanProjLevel E n) (monoKanProjLevel_base E n) (m + 2) (Additive.toMul x₁) =
          kanPiMap (monoKanProjLevel E n) (monoKanProjLevel_base E n) (m + 2) (Additive.toMul x₂) :=
        congrArg Additive.toMul h
      have hpi_id : ∀ u : kanPi (monoKanSpace E n) (monoKanBase E n) (m + 2),
          kanPiMap (monoKanProjLevel E n ≫ monoKanInclLevel E n)
            (by rw [NatTrans.comp_app, types_comp_apply, monoKanProjLevel_base, monoKanInclLevel_base]) (m + 2) u = u := fun u => by
        refine Quot.inductionOn u fun s => (Quot.sound ⟨?_⟩).symm
        cases n with
        | zero => exact SSet.RelativeMorphism.Homotopy.refl s
        | succ n' =>
          let A := E.space (n' + 1); let W := contractibleEmbedTarget (monoKanSpace E n')
          let H := contractibleEmbedTarget_contr (monoKanSpace E n')
          let h : Δ[m + 2] ⊗ Δ[1] ⟶ A ⊗ W :=
            lift (fst Δ[m + 2] Δ[1] ≫ s.map ≫ fst A W)
              (lift (fst Δ[m + 2] Δ[1] ≫ s.map ≫ snd A W) (snd Δ[m + 2] Δ[1]) ≫ H.h)
          have hι0_snd : SSet.ι₀ (X := Δ[m + 2]) ≫ lift (fst Δ[m + 2] Δ[1] ≫ s.map ≫ snd A W) (snd Δ[m + 2] Δ[1]) =
              (s.map ≫ snd A W) ≫ SSet.ι₀ (X := W) := hom_ext _ _ (by simp [SSet.ι₀]) (by simp [SSet.ι₀])
          have hι1_snd : SSet.ι₁ (X := Δ[m + 2]) ≫ lift (fst Δ[m + 2] Δ[1] ≫ s.map ≫ snd A W) (snd Δ[m + 2] Δ[1]) =
              (s.map ≫ snd A W) ≫ SSet.ι₁ (X := W) := hom_ext _ _ (by simp [SSet.ι₁]) (by simp [SSet.ι₁])
          exact {
            h := h
            h₀ := hom_ext _ _
              ((Category.assoc (SSet.ι₀ (X := Δ[m + 2])) h (fst A W)).trans ((congrArg (SSet.ι₀ (X := Δ[m + 2]) ≫ ·) (lift_fst _ _)).trans
                ((Category.assoc _ _ _).symm.trans (by simp [SSet.ι₀]; rfl))))
              ((Category.assoc (SSet.ι₀ (X := Δ[m + 2])) h (snd A W)).trans ((congrArg (SSet.ι₀ (X := Δ[m + 2]) ≫ ·) (lift_snd _ _)).trans
                ((Category.assoc _ _ _).symm.trans (by rw [hι0_snd, Category.assoc, H.h₀, Category.comp_id]; rfl))))
            h₁ := hom_ext _ _
              ((Category.assoc (SSet.ι₁ (X := Δ[m + 2])) h (fst A W)).trans ((congrArg (SSet.ι₁ (X := Δ[m + 2]) ≫ ·) (lift_fst _ _)).trans
                ((Category.assoc _ _ _).symm.trans (by simp [SSet.ι₁]; rfl))))
              ((Category.assoc (SSet.ι₁ (X := Δ[m + 2])) h (snd A W)).trans ((congrArg (SSet.ι₁ (X := Δ[m + 2]) ≫ ·) (lift_snd _ _)).trans
                ((Category.assoc _ _ _).symm.trans (by rw [hι1_snd, Category.assoc, H.h₁]; ext q σ; exact const_app_eq W W (contractibleEmbedTargetBase (monoKanSpace E n')) q.unop (s.map.app q σ).2))))
            rel := hom_ext _ _
              ((Category.assoc (∂Δ[m + 2].ι ▷ Δ[1]) h (fst A W)).trans ((congrArg (∂Δ[m + 2].ι ▷ Δ[1] ≫ ·) (lift_fst _ _)).trans
                ((Category.assoc _ _ _).symm.trans (by
                  rw [whiskerRight_fst, Category.assoc]
                  exact (congrArg (fst ∂Δ[m + 2].toSSet Δ[1] ≫ ·)
                    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ fst A W) s.comm))).trans (Category.assoc _ _ _).symm))))
              ((Category.assoc (∂Δ[m + 2].ι ▷ Δ[1]) h (snd A W)).trans ((congrArg (∂Δ[m + 2].ι ▷ Δ[1] ≫ ·) (lift_snd _ _)).trans (by
                ext q ⟨⟨σ, hσ⟩, t⟩
                let b : (∂Δ[m + 2] : SSet.{0}).obj q := ⟨σ, hσ⟩
                have hbd := congrArg Prod.snd (ConcreteCategory.congr_hom (NatTrans.congr_app s.comm q) b)
                have hconst_snd : (((SSet.const (baseObj (monoKanBase E (n' + 1))) ≫
                      (SSet.Subcomplex.ofSimplex (monoKanBase E (n' + 1))).ι).app q) b).2 =
                    constSimplex W (contractibleEmbedTargetBase _) q.unop :=
                  congrArg (fun z : (SSet.Subcomplex.ofSimplex (monoKanBase E (n' + 1)) : SSet.{0}).obj q => z.1.2)
                    (const_app_eq (∂Δ[m + 2] : SSet.{0}) (SSet.Subcomplex.ofSimplex (monoKanBase E (n' + 1)) : SSet.{0})
                      (baseObj (monoKanBase E (n' + 1))) q.unop b)
                have hbd2 : (s.map.app q σ).2 = constSimplex W (contractibleEmbedTargetBase _) q.unop := hbd.trans hconst_snd
                have hL : ((∂Δ[m + 2].ι ▷ Δ[1] ≫ lift (fst Δ[m + 2] Δ[1] ≫ s.map ≫ snd A W) (snd Δ[m + 2] Δ[1]) ≫ H.h).app q) (b, t) =
                    H.h.app q ((s.map.app q σ).2, t) := rfl
                have hmid : H.h.app q ((s.map.app q σ).2, t) = constSimplex W (contractibleEmbedTargetBase _) q.unop := by
                  rw [hbd2]; exact contractibleEmbedTarget_contr_base (monoKanSpace E n') q t
                exact hL.trans (hmid.trans hconst_snd.symm)))) }
      let u₁ : kanPi (monoKanSpace E n) (monoKanBase E n) (m + 2) := Additive.toMul x₁
      let u₂ : kanPi (monoKanSpace E n) (monoKanBase E n) (m + 2) := Additive.toMul x₂
      change u₁ = u₂
      rw [← hpi_id u₁, ← hpi_id u₂,
        kanPiMap_comp (monoKanProjLevel E n) (monoKanProjLevel_base E n) (monoKanInclLevel E n) (monoKanInclLevel_base E n),
        kanPiMap_comp (monoKanProjLevel E n) (monoKanProjLevel_base E n) (monoKanInclLevel E n) (monoKanInclLevel_base E n), hmul]
    · change Additive.ofMul (kanPiMap (monoKanProjLevel E n) (monoKanProjLevel_base E n) (m + 2)
        (kanPiMap (monoKanInclLevel E n) (monoKanInclLevel_base E n) (m + 2) (Additive.toMul y))) = y
      rw [← kanPiMap_comp (monoKanInclLevel E n) (monoKanInclLevel_base E n) (monoKanProjLevel E n) (monoKanProjLevel_base E n)]
      have heq : ∀ (g : E.space n ⟶ E.space n) (hg : g = 𝟙 _) (h0 : g.app (op ⦋0⦌) (E.base n) = E.base n),
          kanPiMap g h0 (m + 2) (Additive.toMul y) = Additive.toMul y := by rintro _ rfl _; exact kanPiMap_id _ _ _
      exact congrArg Additive.ofMul (heq _ (monoKanIncl_comp_proj E n) _)
  refine ⟨fun x₁ x₂ h => Quotient.inductionOn₂ x₁ x₂ (fun ⟨r₁, a₁⟩ ⟨r₂, a₂⟩ h => ?_) h, fun y => Quotient.inductionOn y fun ⟨r, b⟩ => ?_⟩
  · obtain ⟨K, h1, h2, hK⟩ := KanSeqColimit.mk_eq_iff.mp h
    let fLvl : ∀ r, kanLevelGroup (monoKanSpectrum E) k r →+ kanLevelGroup E k r :=
      fun r => kanSpectrumLevelMap (monoKanSpectrumProj E) (kanStableShift k + r) (kanStableDeg k - 2 + r)
    refine KanSeqColimit.mk_eq_iff.mpr ⟨K, h1, h2, (hlvl (kanStableShift k + K) (kanStableDeg k - 2 + K)).1 ?_⟩
    exact (iterStepTo_natural (kanStepHom (monoKanSpectrum E) k) (kanStepHom E k) fLvl
        (fun r u => kanSpectrumLevelMap_step (monoKanSpectrumProj E) _ _ u) h1 a₁).trans
      (hK.trans (iterStepTo_natural (kanStepHom (monoKanSpectrum E) k) (kanStepHom E k) fLvl
        (fun r u => kanSpectrumLevelMap_step (monoKanSpectrumProj E) _ _ u) h2 a₂).symm)
  · obtain ⟨a, ha⟩ := (hlvl (kanStableShift k + r) (kanStableDeg k - 2 + r)).2 b
    exact ⟨KanSeqColimit.mk r a, congrArg (KanSeqColimit.mk r) ha⟩

/-- Simplicially homotopic pointed maps induce identical maps on `ReducedCohomology`. -/
lemma reducedCohomologyMap_eq_of_homotopy {X Y : SSet.{0}} {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌}
    {f g : X ⟶ Y} (hf : f.app (op ⦋0⦌) x₀ = y₀) (hg : g.app (op ⦋0⦌) x₀ = y₀)
    (H : SSet.Homotopy f g) (m : ℕ) (u : ReducedCohomology Y y₀ m) :
    reducedCohomologyMap f hf m u = reducedCohomologyMap g hg m u := by
  apply reducedToAbs_injective X x₀ m
  refine Submodule.Quotient.induction_on _ u fun α => ?_
  change cohomologyClass (pullback (ofSSetHom f) m α.1) (by rw [← pullback_coboundary, show SimplicialOrderFaces.coboundary (ofSSet Y) m α.1 = 0 from α.2.2]; rfl) =
    cohomologyClass (pullback (ofSSetHom g) m α.1) (by rw [← pullback_coboundary, show SimplicialOrderFaces.coboundary (ofSSet Y) m α.1 = 0 from α.2.2]; rfl)
  apply sub_eq_zero.mp
  have hcoc : SimplicialEM.coboundary (ZMod 2) Y m α.1 = 0 := (simEM_coboundary_eq_mod2 Y m α.1).trans α.2.2
  have hdiff : cohomologyClass (pullback (ofSSetHom f) m α.1 - pullback (ofSSetHom g) m α.1)
      (by rw [map_sub, ← pullback_coboundary, ← pullback_coboundary, show SimplicialOrderFaces.coboundary (ofSSet Y) m α.1 = 0 from α.2.2]; simp) = 0 := by
    cases m with
    | zero =>
      refine (cohomologyClass_eq_zero_iff _ _).mpr ?_; funext σ
      have hd : SimplicialEM.coboundary (ZMod 2) (X ⊗ Δ[1]) 0 (cochainMap (ZMod 2) H.h 0 α.1) = 0 := by
        rw [← SimplicialEM.cochainMap_coboundary, hcoc, map_zero]
      have hσ1 := congrFun hd (X.σ 0 σ, SSet.stdSimplex.objMk₁ (1 : Fin 3))
      have hσ : α.1 (H.h.app (op ⦋0⦌) ((X ⊗ Δ[1]).δ 0 (X.σ 0 σ, SSet.stdSimplex.objMk₁ (1 : Fin 3)))) +
          α.1 (H.h.app (op ⦋0⦌) ((X ⊗ Δ[1]).δ 1 (X.σ 0 σ, SSet.stdSimplex.objMk₁ (1 : Fin 3)))) = 0 := by
        change ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • α.1 (H.h.app (op ⦋0⦌) ((X ⊗ Δ[1]).δ i (X.σ 0 σ, SSet.stdSimplex.objMk₁ (1 : Fin 3)))) = 0 at hσ1
        rwa [Fin.sum_univ_two, neg_one_pow_zsmul_zmod2, neg_one_pow_zsmul_zmod2] at hσ1
      have hδ0 : (X ⊗ Δ[1]).δ 0 (X.σ 0 σ, SSet.stdSimplex.objMk₁ (1 : Fin 3)) = (SSet.ι₁ (X := X)).app (op ⦋0⦌) σ := by
        change (X.δ (Fin.castSucc (0 : Fin 1)) (X.σ 0 σ), Δ[1].δ 0 (SSet.stdSimplex.objMk₁ (1 : Fin 3))) = (σ, _)
        exact Prod.ext (ConcreteCategory.congr_hom (X.δ_comp_σ_self (i := 0)) σ) (SSet.stdSimplex.ext _ _ fun a => by fin_cases a; rfl)
      have hδ1 : (X ⊗ Δ[1]).δ 1 (X.σ 0 σ, SSet.stdSimplex.objMk₁ (1 : Fin 3)) = (SSet.ι₀ (X := X)).app (op ⦋0⦌) σ := by
        change (X.δ (Fin.succ (0 : Fin 1)) (X.σ 0 σ), Δ[1].δ 1 (SSet.stdSimplex.objMk₁ (1 : Fin 3))) = (σ, _)
        exact Prod.ext (ConcreteCategory.congr_hom (X.δ_comp_σ_succ (i := 0)) σ) (SSet.stdSimplex.ext _ _ fun a => by fin_cases a; rfl)
      rw [hδ0, hδ1] at hσ
      have hL : H.h.app (op ⦋0⦌) ((SSet.ι₀ (X := X)).app (op ⦋0⦌) σ) = f.app (op ⦋0⦌) σ :=
        ConcreteCategory.congr_hom (NatTrans.congr_app H.h₀ (op ⦋0⦌)) σ
      have hR : H.h.app (op ⦋0⦌) ((SSet.ι₁ (X := X)).app (op ⦋0⦌) σ) = g.app (op ⦋0⦌) σ :=
        ConcreteCategory.congr_hom (NatTrans.congr_app H.h₁ (op ⦋0⦌)) σ
      rw [hL, hR] at hσ
      change α.1 (f.app (op ⦋0⦌) σ) - α.1 (g.app (op ⦋0⦌) σ) = 0
      rw [sub_eq_add_neg, Mod2CapProduct.zmod2_neg_eq, add_comm]; exact hσ
    | succ m' =>
      refine (cohomologyClass_eq_zero_iff _ _).mpr ⟨prismHomotopy (ZMod 2) X m' (cochainMap (ZMod 2) H.h (m' + 1) α.1), ?_⟩
      have hid := prismHomotopy_identity (ZMod 2) X m' (cochainMap (ZMod 2) H.h (m' + 1) α.1)
      rw [← SimplicialEM.cochainMap_coboundary, hcoc, map_zero, map_zero, add_zero, simEM_coboundary_eq_mod2] at hid
      rw [hid]; funext σ
      have hL : H.h.app (op ⦋m' + 1⦌) ((SSet.ι₀ (X := X)).app (op ⦋m' + 1⦌) σ) = f.app (op ⦋m' + 1⦌) σ :=
        ConcreteCategory.congr_hom (NatTrans.congr_app H.h₀ (op ⦋m' + 1⦌)) σ
      have hR : H.h.app (op ⦋m' + 1⦌) ((SSet.ι₁ (X := X)).app (op ⦋m' + 1⦌) σ) = g.app (op ⦋m' + 1⦌) σ :=
        ConcreteCategory.congr_hom (NatTrans.congr_app H.h₁ (op ⦋m' + 1⦌)) σ
      change α.1 (H.h.app (op ⦋m' + 1⦌) ((SSet.ι₁ (X := X)).app (op ⦋m' + 1⦌) σ)) -
          α.1 (H.h.app (op ⦋m' + 1⦌) ((SSet.ι₀ (X := X)).app (op ⦋m' + 1⦌) σ)) =
        α.1 (f.app (op ⦋m' + 1⦌) σ) - α.1 (g.app (op ⦋m' + 1⦌) σ)
      rw [hL, hR, sub_eq_add_neg, sub_eq_add_neg, Mod2CapProduct.zmod2_neg_eq, Mod2CapProduct.zmod2_neg_eq, add_comm]
  exact hdiff

/-- `monoKanSpectrumProj E` induces an isomorphism on mod-2 spectrum cohomology `H^d(-; 𝔽₂)`. -/
theorem monoKanSpectrumProj_coh_bijective (E : KanSpectrum) (d : ℕ) :
    Function.Bijective ((kanSpectrumMod2CohomologyMap (monoKanSpectrumProj E)).toFun d) := by
  have hlvl : ∀ (n m : ℕ), Function.Bijective (reducedCohomologyMap (monoKanProjLevel E n) (monoKanProjLevel_base E n) m) := fun n m => by
    refine ⟨fun u₁ u₂ h => ?_, fun v => ⟨reducedCohomologyMap (monoKanInclLevel E n) (monoKanInclLevel_base E n) m v, ?_⟩⟩
    · have h1 := congrArg (reducedCohomologyMap (monoKanInclLevel E n) (monoKanInclLevel_base E n) m) h
      have hcomp : ∀ u, reducedCohomologyMap (monoKanInclLevel E n) (monoKanInclLevel_base E n) m
          (reducedCohomologyMap (monoKanProjLevel E n) (monoKanProjLevel_base E n) m u) = u := fun u =>
        Submodule.Quotient.induction_on _ u fun α => congrArg (reducedCohomologyMk _ _ m) (Subtype.ext (funext fun σ =>
          congrArg α.1 (ConcreteCategory.congr_hom (NatTrans.congr_app (monoKanIncl_comp_proj E n) (op ⦋m⦌)) σ)))
      rw [hcomp u₁, hcomp u₂] at h1; exact h1
    · have hcomp : reducedCohomologyMap (monoKanProjLevel E n) (monoKanProjLevel_base E n) m
          (reducedCohomologyMap (monoKanInclLevel E n) (monoKanInclLevel_base E n) m v) =
        reducedCohomologyMap (monoKanProjLevel E n ≫ monoKanInclLevel E n)
          (by rw [NatTrans.comp_app, types_comp_apply, monoKanProjLevel_base, monoKanInclLevel_base]) m v :=
        Submodule.Quotient.induction_on _ v fun _ => rfl
      rw [hcomp]
      exact (reducedCohomologyMap_eq_of_homotopy (f := 𝟙 (monoKanSpace E n)) (g := monoKanProjLevel E n ≫ monoKanInclLevel E n)
        rfl _ (monoKanLevel_homotopy E n) m v).symm.trans (Submodule.Quotient.induction_on _ v fun _ => rfl)
  refine ⟨fun u₁ u₂ h => Subtype.ext (funext fun n => (hlvl n (d + n)).1 (congrArg (fun c => c.1 n) h)), fun v => ?_⟩
  let e : ∀ n, ReducedCohomology (E.space n) (E.base n) (d + n) ≃ₗ[ZMod 2]
      ReducedCohomology (monoKanSpace E n) (monoKanBase E n) (d + n) :=
    fun n => LinearEquiv.ofBijective _ (hlvl n (d + n))
  refine ⟨⟨fun n => (e n).symm (v.1 n), fun n => (e n).injective ?_⟩,
    Subtype.ext (funext fun n => (e n).apply_symm_apply (v.1 n))⟩
  change reducedCohomologyMap (monoKanProjLevel E n) (monoKanProjLevel_base E n) (d + n)
      (reducedCohomologyMap (E.structMap n) (E.structMap_base n) (d + n)
        (loopCohomologyMap (E.space (n + 1)) (E.base (n + 1)) (d + n)
          (gradCast (show d + (n + 1) = d + n + 1 by omega) ((e (n + 1)).symm (v.1 (n + 1)))))) =
    e n ((e n).symm (v.1 n))
  rw [(e n).apply_symm_apply (v.1 n), ← v.2 n]
  have hnat : ∀ w : ReducedCohomology (E.space (n + 1)) (E.base (n + 1)) (d + (n + 1)),
      reducedCohomologyMap (monoKanProjLevel E n) (monoKanProjLevel_base E n) (d + n)
        (reducedCohomologyMap (E.structMap n) (E.structMap_base n) (d + n)
          (loopCohomologyMap (E.space (n + 1)) (E.base (n + 1)) (d + n) (gradCast (show d + (n + 1) = d + n + 1 by omega) w))) =
      reducedCohomologyMap ((monoKanSpectrum E).structMap n) ((monoKanSpectrum E).structMap_base n) (d + n)
        (loopCohomologyMap (monoKanSpace E (n + 1)) (monoKanBase E (n + 1)) (d + n)
          (gradCast (show d + (n + 1) = d + n + 1 by omega) (reducedCohomologyMap (monoKanProjLevel E (n + 1)) (monoKanProjLevel_base E (n + 1)) (d + (n + 1)) w))) := by
    have hcast : ∀ {a : ℕ} (ha : a = d + n + 1) (u : ReducedCohomology (E.space (n + 1)) (E.base (n + 1)) a),
        reducedCohomologyMap (monoKanProjLevel E n) (monoKanProjLevel_base E n) (d + n)
          (reducedCohomologyMap (E.structMap n) (E.structMap_base n) (d + n) (loopCohomologyMap (E.space (n + 1)) (E.base (n + 1)) (d + n) (gradCast ha u))) =
        reducedCohomologyMap ((monoKanSpectrum E).structMap n) ((monoKanSpectrum E).structMap_base n) (d + n)
          (loopCohomologyMap (monoKanSpace E (n + 1)) (monoKanBase E (n + 1)) (d + n)
            (gradCast ha (reducedCohomologyMap (monoKanProjLevel E (n + 1)) (monoKanProjLevel_base E (n + 1)) a u))) := by
      rintro _ rfl u; exact Submodule.Quotient.induction_on _ u fun _ => rfl
    exact fun w => hcast (show d + (n + 1) = d + n + 1 by omega) w
  have he1 : reducedCohomologyMap (monoKanProjLevel E (n + 1)) (monoKanProjLevel_base E (n + 1)) (d + (n + 1))
      ((e (n + 1)).symm (v.1 (n + 1))) = v.1 (n + 1) := (e (n + 1)).apply_symm_apply (v.1 (n + 1))
  rw [hnat, he1]; rfl

/-- Concrete sanity check: `monoKanSpectrum hF2KanSpectrum` has injective structure maps and
its projection to `hF2KanSpectrum` is a bijection on `π_0^s` and `H^0(-; 𝔽₂)`. -/
theorem monoKanSpectrum_sanity :
    HasInjectiveStructMaps (monoKanSpectrum hF2KanSpectrum) ∧
    Function.Bijective ((monoKanSpectrumProj hF2KanSpectrum).inducedHom 0) ∧
    Function.Bijective ((kanSpectrumMod2CohomologyMap (monoKanSpectrumProj hF2KanSpectrum)).toFun 0) :=
  ⟨monoKanSpectrum_hasInjectiveStructMaps hF2KanSpectrum,
   monoKanSpectrumProj_pi_bijective hF2KanSpectrum 0,
   monoKanSpectrumProj_coh_bijective hF2KanSpectrum 0⟩

end SymmetryPhysics.Topology.GeometricBordism.MonoKanSpectrum
