/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.TangentialStructure
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.ThomDiskExpansion

/-!
# Half-Smash Product `X_+ ∧ Y` and Open-Disk / Radial-Scaling Structure on `X_+ ∧ Mθ`

Defines the pointed half-smash product `HalfSmash X Y y₀` (`X_+ ∧ Y`) as the quotient of
`(X × Y) ⊕ PUnit` collapsing `(X × {y₀}) ⊔ {∞}` to the canonical basepoint
`halfSmashBasepoint X Y y₀` (working uniformly even when `X` is empty), and establishes:

1. **Core quotient API & functoriality:** `halfSmashMk`, `halfSmashLift`, `halfSmashMap`
   (functorial in both `X` and pointed `Y`), `halfSmashPUnitHomeomorph : HalfSmash PUnit Y y₀ ≃ₜ Y`,
   and `halfSmashEmptyHomeomorph : HalfSmash PEmpty Y y₀ ≃ₜ PUnit`.
2. **Open-disk embeddings:** `OpenDiskTheta θ`, `openDiskToMTheta : OpenDiskTheta θ ↪ Mθ θ`,
   and `openDiskToHalfSmash : X × OpenDiskTheta θ ↪ HalfSmash X (Mθ θ) (mthetaBase θ)` with range
   equal to the complement of the basepoint (requiring no compactness on `X` or `θ.B`).
3. **Canonical `MO` projection & `mkMTheta`:** `halfSmashToMO : C(HalfSmash X (Mθ θ) _, MO k N)`
   and `mkMTheta : θ.B → ℝ^N → Mθ θ`.
4. **Radial Thom scaling on `HalfSmash X (Mθ θ)`:** `mthetaScale` and `halfSmashThomScale`
   scaling fiber vectors by `1 + s * (a - 1)` (`1 ≤ a`), collapsing outside an `r`-disk when
   `1 ≤ a * r`.
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped unitInterval Classical
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### 1. Half-Smash Product `X_+ ∧ Y` -/

section HalfSmashCore

/-- Basepoint-collapse predicate on `(X × Y) ⊕ PUnit` selecting `X × {y₀}` and `∞`. -/
def isHalfSmashBase {X Y : Type*} (y₀ : Y) : (X × Y) ⊕ PUnit.{1} → Prop
  | Sum.inl p => p.2 = y₀
  | Sum.inr _ => True

/-- Setoid on `(X × Y) ⊕ PUnit` collapsing `(X × {y₀}) ⊔ {∞}` to a single point. -/
def halfSmashSetoid (X Y : Type*) (y₀ : Y) : Setoid ((X × Y) ⊕ PUnit.{1}) where
  r a b := a = b ∨ (isHalfSmashBase y₀ a ∧ isHalfSmashBase y₀ b)
  iseqv :=
    { refl := fun _ => Or.inl rfl
      symm := fun h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr ⟨h.2, h.1⟩)
      trans := fun h₁ h₂ => by
        rcases h₁ with rfl | ⟨hx, _⟩
        · exact h₂
        · rcases h₂ with rfl | ⟨_, hz⟩
          · exact Or.inr ⟨hx, ‹_›⟩
          · exact Or.inr ⟨hx, hz⟩ }

/-- The half-smash product `X_+ ∧ Y = (X × Y) / (X × {y₀})`, with an explicit basepoint even
when `X` is empty. -/
def HalfSmash (X Y : Type*) (y₀ : Y) : Type _ :=
  Quotient (halfSmashSetoid X Y y₀)

instance instTopologicalSpaceHalfSmash {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {y₀ : Y} : TopologicalSpace (HalfSmash X Y y₀) :=
  inferInstanceAs (TopologicalSpace (Quotient (halfSmashSetoid X Y y₀)))

/-- Canonical basepoint `* ∈ X_+ ∧ Y`. -/
def halfSmashBasepoint (X Y : Type*) (y₀ : Y) : HalfSmash X Y y₀ :=
  Quotient.mk (halfSmashSetoid X Y y₀) (Sum.inr PUnit.unit)

/-- Quotient map `X × Y → X_+ ∧ Y`. -/
def halfSmashMk {X Y : Type*} {y₀ : Y} (x : X) (y : Y) : HalfSmash X Y y₀ :=
  Quotient.mk (halfSmashSetoid X Y y₀) (Sum.inl (x, y))

@[simp] lemma halfSmashMk_base {X Y : Type*} {y₀ : Y} (x : X) :
    halfSmashMk (y₀ := y₀) x y₀ = halfSmashBasepoint X Y y₀ :=
  Quotient.sound (Or.inr ⟨rfl, trivial⟩)

lemma halfSmashMk_eq_basepoint_iff {X Y : Type*} {y₀ : Y} (x : X) (y : Y) :
    halfSmashMk (y₀ := y₀) x y = halfSmashBasepoint X Y y₀ ↔ y = y₀ := by
  constructor
  · intro h
    rcases Quotient.exact h with h1 | ⟨h2, _⟩
    · exact nomatch h1
    · exact h2
  · rintro rfl; exact halfSmashMk_base x

lemma halfSmashMk_eq_halfSmashMk_iff {X Y : Type*} {y₀ : Y}
    (x₁ x₂ : X) (y₁ y₂ : Y) :
    halfSmashMk (y₀ := y₀) x₁ y₁ = halfSmashMk x₂ y₂ ↔
      (x₁ = x₂ ∧ y₁ = y₂) ∨ (y₁ = y₀ ∧ y₂ = y₀) := by
  constructor
  · intro h
    rcases Quotient.exact h with h1 | h2
    · exact Or.inl (Prod.mk.inj (Sum.inl.inj h1))
    · exact Or.inr h2
  · rintro (⟨rfl, rfl⟩ | h)
    · rfl
    · exact Quotient.sound (Or.inr h)

lemma continuous_halfSmashMk {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {y₀ : Y} :
    Continuous (fun p : X × Y => halfSmashMk (y₀ := y₀) p.1 p.2) :=
  continuous_quotient_mk'.comp continuous_inl

/-- Descend a map `f : X × Y → Z` taking `X × {y₀}` to `z₀` to `HalfSmash X Y y₀ → Z`. -/
def halfSmashLift {X Y Z : Type*} {y₀ : Y} (z₀ : Z) (f : X × Y → Z)
    (hbase : ∀ x, f (x, y₀) = z₀) : HalfSmash X Y y₀ → Z :=
  Quotient.lift (Sum.elim f fun _ => z₀) fun a b h => by
    rcases h with rfl | ⟨ha, hb⟩
    · rfl
    · cases a with
      | inr _ => cases b with
        | inr _ => rfl
        | inl q => exact (show f q = z₀ by rcases q with ⟨x, y⟩; change y = y₀ at hb; subst hb; exact hbase x).symm
      | inl p => cases b with
        | inr _ => rcases p with ⟨x, y⟩; change y = y₀ at ha; subst ha; exact hbase x
        | inl q =>
          rcases p with ⟨x₁, y₁⟩; rcases q with ⟨x₂, y₂⟩
          change y₁ = y₀ at ha; change y₂ = y₀ at hb; subst ha; subst hb
          exact (hbase x₁).trans (hbase x₂).symm

@[simp] lemma halfSmashLift_mk {X Y Z : Type*} {y₀ : Y} (z₀ : Z) (f : X × Y → Z)
    (hbase : ∀ x, f (x, y₀) = z₀) (x : X) (y : Y) :
    halfSmashLift z₀ f hbase (halfSmashMk x y) = f (x, y) := rfl

@[simp] lemma halfSmashLift_basepoint {X Y Z : Type*} {y₀ : Y} (z₀ : Z) (f : X × Y → Z)
    (hbase : ∀ x, f (x, y₀) = z₀) :
    halfSmashLift z₀ f hbase (halfSmashBasepoint X Y y₀) = z₀ := rfl

lemma continuous_halfSmashLift {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {y₀ : Y} {z₀ : Z} {f : X × Y → Z} (hf : Continuous f)
    (hbase : ∀ x, f (x, y₀) = z₀) : Continuous (halfSmashLift z₀ f hbase) :=
  (hf.sumElim continuous_const).quotient_lift _

/-- Bifunctorial pointed continuous map `HalfSmash X₁ Y₁ y₁ → HalfSmash X₂ Y₂ y₂`. -/
def halfSmashMap {X₁ X₂ Y₁ Y₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] {y₁ : Y₁} {y₂ : Y₂}
    (φ : C(X₁, X₂)) (ψ : C(Y₁, Y₂)) (hψ : ψ y₁ = y₂) :
    C(HalfSmash X₁ Y₁ y₁, HalfSmash X₂ Y₂ y₂) where
  toFun := halfSmashLift (halfSmashBasepoint X₂ Y₂ y₂)
    (fun p => halfSmashMk (φ p.1) (ψ p.2))
    fun x => by dsimp only; rw [hψ, halfSmashMk_base]
  continuous_toFun := continuous_halfSmashLift
    (continuous_halfSmashMk.comp (φ.continuous.prodMap ψ.continuous)) _

@[simp] lemma halfSmashMap_mk {X₁ X₂ Y₁ Y₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] {y₁ : Y₁} {y₂ : Y₂}
    (φ : C(X₁, X₂)) (ψ : C(Y₁, Y₂)) (hψ : ψ y₁ = y₂) (x : X₁) (y : Y₁) :
    halfSmashMap φ ψ hψ (halfSmashMk x y) = halfSmashMk (φ x) (ψ y) := rfl

@[simp] lemma halfSmashMap_basepoint {X₁ X₂ Y₁ Y₂ : Type*} [TopologicalSpace X₁]
    [TopologicalSpace X₂] [TopologicalSpace Y₁] [TopologicalSpace Y₂] {y₁ : Y₁} {y₂ : Y₂}
    (φ : C(X₁, X₂)) (ψ : C(Y₁, Y₂)) (hψ : ψ y₁ = y₂) :
    halfSmashMap φ ψ hψ (halfSmashBasepoint X₁ Y₁ y₁) = halfSmashBasepoint X₂ Y₂ y₂ := rfl

lemma halfSmashMap_id {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (y₀ : Y) :
    halfSmashMap (ContinuousMap.id X) (ContinuousMap.id Y) (rfl : y₀ = y₀) =
      ContinuousMap.id (HalfSmash X Y y₀) := by
  ext z; induction z using Quotient.inductionOn with
  | h o => cases o <;> rfl

lemma halfSmashMap_comp {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Type*}
    [TopologicalSpace X₁] [TopologicalSpace X₂] [TopologicalSpace X₃]
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] [TopologicalSpace Y₃]
    {y₁ : Y₁} {y₂ : Y₂} {y₃ : Y₃}
    (φ₂ : C(X₂, X₃)) (ψ₂ : C(Y₂, Y₃)) (hψ₂ : ψ₂ y₂ = y₃)
    (φ₁ : C(X₁, X₂)) (ψ₁ : C(Y₁, Y₂)) (hψ₁ : ψ₁ y₁ = y₂) :
    halfSmashMap (φ₂.comp φ₁) (ψ₂.comp ψ₁) (by simp [hψ₁, hψ₂]) =
      (halfSmashMap φ₂ ψ₂ hψ₂).comp (halfSmashMap φ₁ ψ₁ hψ₁) := by
  ext z; induction z using Quotient.inductionOn with
  | h o => cases o <;> rfl

/-- Canonical pointed homeomorphism `PUnit_+ ∧ Y ≃ₜ Y`. -/
def halfSmashPUnitHomeomorph (Y : Type*) [TopologicalSpace Y] (y₀ : Y) :
    HalfSmash PUnit Y y₀ ≃ₜ Y where
  toFun := halfSmashLift y₀ Prod.snd (fun _ => rfl)
  invFun := fun y => halfSmashMk PUnit.unit y
  left_inv z := by
    induction z using Quotient.inductionOn with
    | h o => cases o with
      | inr _ => exact halfSmashMk_base PUnit.unit
      | inl p => rcases p with ⟨⟨⟩, y⟩; rfl
  right_inv _ := rfl
  continuous_toFun := continuous_halfSmashLift continuous_snd (fun _ => rfl)
  continuous_invFun := continuous_halfSmashMk.comp (continuous_const.prodMk continuous_id)

@[simp] lemma halfSmashPUnitHomeomorph_basepoint (Y : Type*) [TopologicalSpace Y] (y₀ : Y) :
    halfSmashPUnitHomeomorph Y y₀ (halfSmashBasepoint PUnit Y y₀) = y₀ := rfl

@[simp] lemma halfSmashPUnitHomeomorph_mk (Y : Type*) [TopologicalSpace Y] (y₀ y : Y) :
    halfSmashPUnitHomeomorph Y y₀ (halfSmashMk PUnit.unit y) = y := rfl

/-- Sanity check: `PEmpty_+ ∧ Y ≃ₜ PUnit` (collapsing to the single basepoint). -/
def halfSmashEmptyHomeomorph (Y : Type*) [TopologicalSpace Y] (y₀ : Y) :
    HalfSmash PEmpty Y y₀ ≃ₜ PUnit where
  toFun := fun _ => PUnit.unit
  invFun := fun _ => halfSmashBasepoint PEmpty Y y₀
  left_inv z := by
    induction z using Quotient.inductionOn with
    | h o => cases o with
      | inr _ => rfl
      | inl p => exact p.1.elim
  right_inv _ := rfl
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

end HalfSmashCore

/-! ### 2. Open-Disk Embeddings and `mkMTheta` for `Mθ θ` and `HalfSmash X (Mθ θ)` -/

section OpenDiskTheta

/-- Open unit disk bundle `{ (b, v) ∈ TotalSpace θ.tautBundle | ‖v‖ < 1 }`. -/
abbrev OpenDiskTheta {k N : ℕ} (θ : TangentialStructure k N) : Type :=
  {p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) θ.tautBundle // ‖p.2‖ < 1}

/-- Canonical inclusion `OpenDiskTheta θ → Mθ θ`. -/
def openDiskToMTheta {k N : ℕ} (θ : TangentialStructure k N) (p : OpenDiskTheta θ) : Mθ θ :=
  thomMk ⟨p.1, p.2.le⟩

lemma openDiskToMTheta_ne_base {k N : ℕ} (θ : TangentialStructure k N) (p : OpenDiskTheta θ) :
    openDiskToMTheta θ p ≠ mthetaBase θ := fun h =>
  p.2.ne ((thomMk_eq_basepoint_iff ⟨p.1, p.2.le⟩).mp h)

/-- `openDiskToMTheta θ` is an open embedding onto `Mθ θ \ {mthetaBase θ}`. -/
theorem isOpenEmbedding_openDiskToMTheta {k N : ℕ} (θ : TangentialStructure k N) :
    IsOpenEmbedding (openDiskToMTheta θ) := by
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact continuous_thomMk.comp (continuous_subtype_val.subtype_mk _)
  · intro p q h
    rcases (thomMk_eq_thomMk_iff ⟨p.1, p.2.le⟩ ⟨q.1, q.2.le⟩).mp h with h1 | ⟨h2, _⟩
    · exact Subtype.ext (congrArg (Subtype.val : DiskBundle (EuclideanSpace ℝ (Fin k)) θ.tautBundle → _) h1)
    · exact absurd h2 p.2.ne
  · intro U hU
    refine (isQuotientMap_quotient_mk' (s := thomSetoid (EuclideanSpace ℝ (Fin k)) θ.tautBundle)).isOpen_preimage.mp ?_
    let embD : OpenDiskTheta θ → DiskBundle (EuclideanSpace ℝ (Fin k)) θ.tautBundle :=
      fun p => ⟨p.1, p.2.le⟩
    have hembD_open : IsOpenEmbedding embD := by
      refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
        (continuous_subtype_val.subtype_mk _)
        (fun _ _ h => Subtype.ext (congrArg (Subtype.val : DiskBundle (EuclideanSpace ℝ (Fin k)) θ.tautBundle → _) h)) ?_
      intro V hV
      obtain ⟨W, hW_open, rfl⟩ := isOpen_induced_iff.mp hV
      have heq : embD '' (Subtype.val ⁻¹' W) =
          Subtype.val ⁻¹' (W ∩ {q : Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) θ.tautBundle | ‖q.2‖ < 1}) := by
        ext d; constructor
        · rintro ⟨p, hp, rfl⟩; exact ⟨hp, p.2⟩
        · rintro ⟨hdW, hdlt⟩; exact ⟨⟨d.1, hdlt⟩, hdW, rfl⟩
      rw [heq]
      exact (hW_open.inter (isOpen_lt θ.continuous_norm continuous_const)).preimage continuous_subtype_val
    have hpre : Quotient.mk (thomSetoid (EuclideanSpace ℝ (Fin k)) θ.tautBundle) ⁻¹'
        (openDiskToMTheta θ '' U) = Sum.inl '' (embD '' U) := by
      ext o; constructor
      · rintro ⟨p, hpU, hpEq⟩
        cases o with
        | inr _ => exact absurd hpEq (openDiskToMTheta_ne_base θ p)
        | inl d =>
          rcases (thomMk_eq_thomMk_iff ⟨p.1, p.2.le⟩ d).mp hpEq with h1 | ⟨h2, _⟩
          · exact ⟨d, ⟨p, hpU, h1⟩, rfl⟩
          · exact absurd h2 p.2.ne
      · rintro ⟨_, ⟨p, hpU, rfl⟩, rfl⟩
        exact ⟨p, hpU, rfl⟩
    change IsOpen (Quotient.mk (thomSetoid (EuclideanSpace ℝ (Fin k)) θ.tautBundle) ⁻¹' (openDiskToMTheta θ '' U))
    rw [hpre]
    exact IsOpenEmbedding.inl.isOpenMap _ (hembD_open.isOpenMap _ hU)

/-- Canonical inclusion `X × OpenDiskTheta θ → HalfSmash X (Mθ θ) (mthetaBase θ)`. -/
def openDiskToHalfSmash (X : Type*) {k N : ℕ} (θ : TangentialStructure k N)
    (p : X × OpenDiskTheta θ) : HalfSmash X (Mθ θ) (mthetaBase θ) :=
  halfSmashMk p.1 (openDiskToMTheta θ p.2)

lemma openDiskToHalfSmash_ne_base {X : Type*} {k N : ℕ} (θ : TangentialStructure k N)
    (p : X × OpenDiskTheta θ) :
    openDiskToHalfSmash X θ p ≠ halfSmashBasepoint X (Mθ θ) (mthetaBase θ) :=
  fun h => openDiskToMTheta_ne_base θ p.2 ((halfSmashMk_eq_basepoint_iff p.1 _).mp h)

/-- `openDiskToHalfSmash X θ` is an open embedding onto the complement of the basepoint. -/
theorem isOpenEmbedding_openDiskToHalfSmash {X : Type*} [TopologicalSpace X] {k N : ℕ}
    (θ : TangentialStructure k N) :
    IsOpenEmbedding (openDiskToHalfSmash X θ) := by
  have hprod : IsOpenEmbedding (Prod.map (id : X → X) (openDiskToMTheta θ)) :=
    IsOpenEmbedding.id.prodMap (isOpenEmbedding_openDiskToMTheta θ)
  refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact continuous_halfSmashMk.comp hprod.continuous
  · intro p q h
    rcases (halfSmashMk_eq_halfSmashMk_iff p.1 q.1 _ _).mp h with ⟨hx, hy⟩ | ⟨hy, _⟩
    · exact Prod.ext hx ((isOpenEmbedding_openDiskToMTheta θ).injective hy)
    · exact absurd hy (openDiskToMTheta_ne_base θ p.2)
  · intro U hU
    refine (isQuotientMap_quotient_mk' (s := halfSmashSetoid X (Mθ θ) (mthetaBase θ))).isOpen_preimage.mp ?_
    have hpre : Quotient.mk (halfSmashSetoid X (Mθ θ) (mthetaBase θ)) ⁻¹'
        (openDiskToHalfSmash X θ '' U) = Sum.inl '' (Prod.map id (openDiskToMTheta θ) '' U) := by
      ext o; constructor
      · rintro ⟨p, hpU, hpEq⟩
        cases o with
        | inr _ => exact absurd hpEq (openDiskToHalfSmash_ne_base θ p)
        | inl q =>
          rcases (halfSmashMk_eq_halfSmashMk_iff p.1 q.1 _ _).mp hpEq with ⟨hx, hy⟩ | ⟨hy, _⟩
          · exact ⟨q, ⟨p, hpU, Prod.ext hx hy⟩, rfl⟩
          · exact absurd hy (openDiskToMTheta_ne_base θ p.2)
      · rintro ⟨_, ⟨p, hpU, rfl⟩, rfl⟩
        exact ⟨p, hpU, rfl⟩
    change IsOpen (Quotient.mk (halfSmashSetoid X (Mθ θ) (mthetaBase θ)) ⁻¹' (openDiskToHalfSmash X θ '' U))
    rw [hpre]
    exact IsOpenEmbedding.inl.isOpenMap _ (hprod.isOpenMap _ hU)

lemma range_openDiskToHalfSmash (X : Type*) {k N : ℕ} (θ : TangentialStructure k N) :
    Set.range (openDiskToHalfSmash X θ) =
      {z : HalfSmash X (Mθ θ) (mthetaBase θ) | z ≠ halfSmashBasepoint X (Mθ θ) (mthetaBase θ)} := by
  ext z; constructor
  · rintro ⟨p, rfl⟩; exact openDiskToHalfSmash_ne_base θ p
  · intro hz
    induction z using Quotient.inductionOn with
    | h o => cases o with
      | inr _ => exact absurd rfl hz
      | inl q =>
        rcases q with ⟨x, y⟩
        induction y using Quotient.inductionOn with
        | h oy => cases oy with
          | inr _ => exact absurd (halfSmashMk_base x) hz
          | inl d =>
            have hlt : ‖d.1.2‖ < 1 := lt_of_le_of_ne d.2 fun h1 =>
              hz (by
                change halfSmashMk x (thomMk d) = halfSmashBasepoint X (Mθ θ) (mthetaBase θ)
                rw [thomMk_eq_basepoint_of_norm_eq_one d h1]; exact halfSmashMk_base x)
            exact ⟨(x, ⟨d.1, hlt⟩), rfl⟩

/-- Canonical continuous pointed projection `X_+ ∧ Mθ → MO(k, N)`. -/
def halfSmashToMO (X : Type*) [TopologicalSpace X] {k N : ℕ} (θ : TangentialStructure k N) :
    C(HalfSmash X (Mθ θ) (mthetaBase θ), MO k N) where
  toFun := halfSmashLift (moBase k N) (fun p => θ.thomMap p.2) (fun _ => θ.thomMap_basepoint)
  continuous_toFun := continuous_halfSmashLift (θ.thomMap.continuous.comp continuous_snd) _

@[simp] lemma halfSmashToMO_basepoint (X : Type*) [TopologicalSpace X] {k N : ℕ}
    (θ : TangentialStructure k N) :
    halfSmashToMO X θ (halfSmashBasepoint X (Mθ θ) (mthetaBase θ)) = moBase k N := rfl

@[simp] lemma halfSmashToMO_mk {X : Type*} [TopologicalSpace X] {k N : ℕ}
    {θ : TangentialStructure k N} (x : X) (y : Mθ θ) :
    halfSmashToMO X θ (halfSmashMk x y) = θ.thomMap y := rfl

lemma halfSmashToMO_mem_openDiskMO_iff {X : Type*} [TopologicalSpace X] {k N : ℕ}
    {θ : TangentialStructure k N} (z : HalfSmash X (Mθ θ) (mthetaBase θ)) :
    halfSmashToMO X θ z ∈ openDiskMO k N 1 ↔
      z ≠ halfSmashBasepoint X (Mθ θ) (mthetaBase θ) := by
  constructor
  · rintro ⟨p, hp, heq⟩ rfl
    have h1 : ‖p.1.2‖ = 1 := (thomMk_eq_basepoint_iff p).mp heq.symm
    linarith
  · intro hz
    have hmem : z ∈ Set.range (openDiskToHalfSmash X θ) := by rw [range_openDiskToHalfSmash]; exact hz
    obtain ⟨⟨x, p⟩, rfl⟩ := hmem
    exact ⟨⟨Bundle.Pullback.lift θ.map p.1, p.2.le⟩, p.2, rfl⟩

/-- Lift a point `z ∈ X_+ ∧ Mθ` away from the basepoint to `X × OpenDiskTheta θ`. -/
def liftHalfSmashOpen {X : Type*} {k N : ℕ} {θ : TangentialStructure k N}
    {z : HalfSmash X (Mθ θ) (mthetaBase θ)}
    (hz : z ≠ halfSmashBasepoint X (Mθ θ) (mthetaBase θ)) : X × OpenDiskTheta θ :=
  Classical.choose (show z ∈ Set.range (openDiskToHalfSmash X θ) by rw [range_openDiskToHalfSmash]; exact hz)

lemma openDiskToHalfSmash_liftHalfSmashOpen {X : Type*} {k N : ℕ}
    {θ : TangentialStructure k N} {z : HalfSmash X (Mθ θ) (mthetaBase θ)}
    (hz : z ≠ halfSmashBasepoint X (Mθ θ) (mthetaBase θ)) :
    openDiskToHalfSmash X θ (liftHalfSmashOpen hz) = z :=
  Classical.choose_spec (show z ∈ Set.range (openDiskToHalfSmash X θ) by rw [range_openDiskToHalfSmash]; exact hz)

lemma liftHalfSmashOpen_openDiskToHalfSmash {X : Type*} [TopologicalSpace X] {k N : ℕ}
    {θ : TangentialStructure k N} (p : X × OpenDiskTheta θ) :
    liftHalfSmashOpen (openDiskToHalfSmash_ne_base θ p) = p :=
  (isOpenEmbedding_openDiskToHalfSmash θ).injective (openDiskToHalfSmash_liftHalfSmashOpen _)

lemma liftOpenDisk_halfSmashToMO {X : Type*} [TopologicalSpace X] {k N : ℕ}
    {θ : TangentialStructure k N} {z : HalfSmash X (Mθ θ) (mthetaBase θ)}
    (hz : z ≠ halfSmashBasepoint X (Mθ θ) (mthetaBase θ)) :
    liftOpenDisk ((halfSmashToMO_mem_openDiskMO_iff z).mpr hz) =
      ⟨Bundle.Pullback.lift θ.map (liftHalfSmashOpen hz).2.1, (liftHalfSmashOpen hz).2.2⟩ := by
  apply (isOpenEmbedding_openDiskToMO k N).injective
  rw [openDiskToMO_liftOpenDisk]
  conv_lhs => rw [← openDiskToHalfSmash_liftHalfSmashOpen hz]
  rfl

/-- Construct a point of `Mθ θ` from `b : θ.B` and any ambient vector `v : ℝ^N`, projecting `v`
orthogonally into `θ.tautBundle b` and collapsing to `mthetaBase θ` whenever `‖P v‖ ≥ 1`. -/
def mkMTheta {k N : ℕ} {θ : TangentialStructure k N} (b : θ.B)
    (v : EuclideanSpace ℝ (Fin N)) : Mθ θ :=
  let w : θ.tautBundle b := grProjFiber (θ.map b) v
  if h : ‖w‖ ≤ 1 then thomMk ⟨Bundle.TotalSpace.mk b w, h⟩ else mthetaBase θ

lemma mkMTheta_of_norm_le_one {k N : ℕ} {θ : TangentialStructure k N} {b : θ.B}
    {v : EuclideanSpace ℝ (Fin N)} (h : ‖grProjVec (θ.map b) v‖ ≤ 1) :
    mkMTheta b v = thomMk ⟨Bundle.TotalSpace.mk b (grProjFiber (θ.map b) v), h⟩ :=
  dif_pos h

lemma mkMTheta_of_one_le_norm {k N : ℕ} {θ : TangentialStructure k N} {b : θ.B}
    {v : EuclideanSpace ℝ (Fin N)} (h : 1 ≤ ‖grProjVec (θ.map b) v‖) :
    mkMTheta b v = mthetaBase θ := by
  dsimp only [mkMTheta]; split_ifs with hle
  · exact thomMk_eq_basepoint_of_norm_eq_one _ (le_antisymm hle h)
  · rfl

lemma thomMap_mkMTheta {k N : ℕ} {θ : TangentialStructure k N} (b : θ.B)
    (v : EuclideanSpace ℝ (Fin N)) :
    θ.thomMap (mkMTheta b v) = mkMO (θ.map b) v := by
  by_cases h : ‖grProjVec (θ.map b) v‖ ≤ 1
  · rw [mkMTheta_of_norm_le_one h, mkMO_of_norm_le_one h]; rfl
  · rw [mkMTheta_of_one_le_norm (le_of_not_ge h), mkMO_of_one_le_norm (le_of_not_ge h)]; rfl

lemma continuous_mkMTheta {k N : ℕ} (θ : TangentialStructure k N) :
    Continuous (fun p : θ.B × EuclideanSpace ℝ (Fin N) => mkMTheta p.1 p.2) := by
  let S₁ : Set (θ.B × EuclideanSpace ℝ (Fin N)) := {p | ‖grProjVec (θ.map p.1) p.2‖ ≤ 1}
  let S₂ : Set (θ.B × EuclideanSpace ℝ (Fin N)) := {p | 1 ≤ ‖grProjVec (θ.map p.1) p.2‖}
  have hgv_cont : Continuous (fun p : θ.B × EuclideanSpace ℝ (Fin N) => grProjVec (θ.map p.1) p.2) :=
    (continuous_grProjVec k N).comp ((θ.map.continuous.comp continuous_fst).prodMk continuous_snd)
  have hS₁ : IsClosed S₁ := isClosed_le hgv_cont.norm continuous_const
  have hS₂ : IsClosed S₂ := isClosed_le continuous_const hgv_cont.norm
  rw [← continuousOn_univ, ← (eq_univ_of_forall fun p => le_total ‖grProjVec (θ.map p.1) p.2‖ 1 : S₁ ∪ S₂ = univ)]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hS₁ hS₂
  · rw [continuousOn_iff_continuous_domRestrict]
    have htot : Continuous (fun p : S₁ =>
        (⟨Bundle.TotalSpace.mk p.1.1 (grProjFiber (θ.map p.1.1) p.1.2), p.2⟩ :
          DiskBundle (EuclideanSpace ℝ (Fin k)) θ.tautBundle)) := by
      refine Continuous.subtype_mk ?_ _
      rw [(inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin k))
        (TautFiber k N) θ.map).continuous_iff]
      refine (continuous_fst.comp continuous_subtype_val).prodMk ?_
      rw [(isInducing_tautEmbed k N).continuous_iff]
      exact (θ.map.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (hgv_cont.comp continuous_subtype_val)
    exact (continuous_thomMk.comp htot).congr fun p => (mkMTheta_of_norm_le_one p.2).symm
  · exact (continuousOn_const (c := mthetaBase θ)).congr fun p hp => mkMTheta_of_one_le_norm hp

end OpenDiskTheta

/-! ### 3. Radial Thom Scaling on `Mθ θ` and `HalfSmash X (Mθ θ)` -/

section RadialScaling

private def mthetaScaleRaw {k N : ℕ} (θ : TangentialStructure k N) (a : ℝ) :
    (DiskBundle (EuclideanSpace ℝ (Fin k)) θ.tautBundle ⊕ PUnit.{1}) × unitInterval → Mθ θ
  | (Sum.inr _, _) => mthetaBase θ
  | (Sum.inl p, s) => mkMTheta p.1.1 (((1 : ℝ) + (s : ℝ) * (a - 1)) • p.1.2.1)

private lemma continuous_mthetaScaleRaw {k N : ℕ} (θ : TangentialStructure k N) (a : ℝ) :
    Continuous (mthetaScaleRaw θ a) := by
  let e : (DiskBundle (EuclideanSpace ℝ (Fin k)) θ.tautBundle ⊕ PUnit.{1}) × unitInterval ≃ₜ
      (DiskBundle (EuclideanSpace ℝ (Fin k)) θ.tautBundle × unitInterval) ⊕
        (PUnit.{1} × unitInterval) := Homeomorph.sumProdDistrib
  have hproj : Continuous (fun q : DiskBundle (EuclideanSpace ℝ (Fin k)) θ.tautBundle × unitInterval =>
      q.1.1.1) := (Pullback.continuous_proj _ _ θ.map).comp (continuous_subtype_val.comp continuous_fst)
  have hvec : Continuous (fun q : DiskBundle (EuclideanSpace ℝ (Fin k)) θ.tautBundle × unitInterval =>
      q.1.1.2.1) :=
    continuous_snd.comp ((isInducing_tautEmbed k N).continuous.comp
      ((Pullback.continuous_lift _ _ θ.map).comp (continuous_subtype_val.comp continuous_fst)))
  have hfac : Continuous (fun q : DiskBundle (EuclideanSpace ℝ (Fin k)) θ.tautBundle × unitInterval =>
      (1 : ℝ) + (q.2 : ℝ) * (a - 1)) :=
    continuous_const.add ((continuous_subtype_val.comp continuous_snd).mul continuous_const)
  have h1 : Continuous (fun q : DiskBundle (EuclideanSpace ℝ (Fin k)) θ.tautBundle × unitInterval =>
      mthetaScaleRaw θ a (Sum.inl q.1, q.2)) :=
    ((continuous_mkMTheta θ).comp (hproj.prodMk (hfac.smul hvec))).congr fun _ => rfl
  have hcomp : Continuous (mthetaScaleRaw θ a ∘ e.symm) :=
    (h1.sumElim continuous_const).congr fun x => by cases x <;> rfl
  exact (hcomp.comp e.continuous).congr fun x => by simp

/-- Generalized radial Thom scaling `(s, z) ↦ (1 + s * (a - 1)) • z` on `Mθ θ` (`1 ≤ a`). -/
def mthetaScale {k N : ℕ} (θ : TangentialStructure k N) (a : ℝ) (ha : 1 ≤ a) :
    C(unitInterval × Mθ θ, Mθ θ) := by
  let flip : Mθ θ × unitInterval → Mθ θ := fun ⟨z, s⟩ =>
    Quotient.liftOn z (fun o => mthetaScaleRaw θ a (o, s)) fun o₁ o₂ h => by
      rcases h with rfl | ⟨h₁, h₂⟩
      · rfl
      · have hbd : ∀ o, isThomBoundary o → mthetaScaleRaw θ a (o, s) = mthetaBase θ := fun o ho => by
          cases o with
          | inr _ => rfl
          | inl p =>
            apply mkMTheta_of_one_le_norm
            have hfac_ge : 1 ≤ (1 : ℝ) + (s : ℝ) * (a - 1) := by nlinarith [s.2.1, ha]
            rw [grProjVec_smul, grProjVec_eq_self p.1.2.2, norm_smul, Real.norm_eq_abs,
              abs_of_nonneg (by linarith)]
            have hp1 : ‖p.1.2.1‖ = 1 := ho
            rw [hp1, mul_one]; exact hfac_ge
        rw [hbd o₁ h₁, hbd o₂ h₂]
  have hflip_cont : Continuous flip :=
    isQuotientMap_quotient_mk'.continuous_lift_prod_left (continuous_mthetaScaleRaw θ a)
  exact ⟨fun p => flip (p.2, p.1), hflip_cont.comp (continuous_snd.prodMk continuous_fst)⟩

@[simp] lemma mthetaScale_zero {k N : ℕ} (θ : TangentialStructure k N) (a : ℝ) (ha : 1 ≤ a)
    (z : Mθ θ) : mthetaScale θ a ha (0, z) = z := by
  induction z using Quotient.inductionOn with
  | h o => cases o with
    | inr _ => rfl
    | inl p =>
      change mkMTheta p.1.1 (((1 : ℝ) + (0 : ℝ) * (a - 1)) • p.1.2.1) = thomMk p
      have hv : grProjVec (θ.map p.1.1) (((1 : ℝ) + (0 : ℝ) * (a - 1)) • p.1.2.1) = p.1.2.1 := by
        rw [grProjVec_smul, grProjVec_eq_self p.1.2.2]; simp
      have hle : ‖grProjVec (θ.map p.1.1) (((1 : ℝ) + (0 : ℝ) * (a - 1)) • p.1.2.1)‖ ≤ 1 := by
        rw [hv]; exact p.2
      rw [mkMTheta_of_norm_le_one hle]
      exact congrArg thomMk (Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (Subtype.ext hv))))

@[simp] lemma mthetaScale_base {k N : ℕ} (θ : TangentialStructure k N) (a : ℝ) (ha : 1 ≤ a)
    (s : unitInterval) : mthetaScale θ a ha (s, mthetaBase θ) = mthetaBase θ := rfl

lemma mthetaScale_one_mkMTheta {k N : ℕ} {θ : TangentialStructure k N} {a : ℝ} (ha : 1 ≤ a)
    {b : θ.B} {v : EuclideanSpace ℝ (Fin N)}
    (hv_mem : (θ.map b).1 *ᵥ v = (v : Fin N → ℝ)) (hv_lt : ‖v‖ < 1) :
    mthetaScale θ a ha (1, mkMTheta b v) = mkMTheta b (a • v) := by
  have hle : ‖grProjVec (θ.map b) v‖ ≤ 1 := by rw [grProjVec_eq_self hv_mem]; exact hv_lt.le
  rw [mkMTheta_of_norm_le_one hle]
  change mkMTheta b (((1 : ℝ) + (1 : ℝ) * (a - 1)) • grProjVec (θ.map b) v) = mkMTheta b (a • v)
  rw [show (1 : ℝ) + (1 : ℝ) * (a - 1) = a by ring, grProjVec_eq_self hv_mem]

/-- Radial Thom scaling lifted to `HalfSmash X (Mθ θ) (mthetaBase θ)` (`1 ≤ a`), fixing the `X`
coordinate and requiring no compactness on `X` or `θ.B`. -/
def halfSmashThomScale (X : Type*) [TopologicalSpace X] {k N : ℕ}
    (θ : TangentialStructure k N) (a : ℝ) (ha : 1 ≤ a) :
    C(unitInterval × HalfSmash X (Mθ θ) (mthetaBase θ), HalfSmash X (Mθ θ) (mthetaBase θ)) := by
  let raw : ((X × Mθ θ) ⊕ PUnit.{1}) × unitInterval → HalfSmash X (Mθ θ) (mthetaBase θ)
    | (Sum.inr _, _) => halfSmashBasepoint X (Mθ θ) (mthetaBase θ)
    | (Sum.inl p, s) => halfSmashMk p.1 (mthetaScale θ a ha (s, p.2))
  have hraw_cont : Continuous raw := by
    let e : ((X × Mθ θ) ⊕ PUnit.{1}) × unitInterval ≃ₜ
        ((X × Mθ θ) × unitInterval) ⊕ (PUnit.{1} × unitInterval) := Homeomorph.sumProdDistrib
    have h1 : Continuous (fun q : (X × Mθ θ) × unitInterval => raw (Sum.inl q.1, q.2)) :=
      continuous_halfSmashMk.comp
        ((continuous_fst.comp continuous_fst).prodMk
          ((mthetaScale θ a ha).continuous.comp
            (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
    have hcomp : Continuous (raw ∘ e.symm) :=
      (h1.sumElim continuous_const).congr fun x => by cases x <;> rfl
    exact (hcomp.comp e.continuous).congr fun x => by simp
  let flip : HalfSmash X (Mθ θ) (mthetaBase θ) × unitInterval →
      HalfSmash X (Mθ θ) (mthetaBase θ) := fun ⟨z, s⟩ =>
    Quotient.liftOn z (fun o => raw (o, s)) fun o₁ o₂ h => by
      rcases h with rfl | ⟨h₁, h₂⟩
      · rfl
      · have hbd : ∀ o, isHalfSmashBase (mthetaBase θ) o →
            raw (o, s) = halfSmashBasepoint X (Mθ θ) (mthetaBase θ) := fun o ho => by
          cases o with
          | inr _ => rfl
          | inl p =>
            rcases p with ⟨x, y⟩; change y = mthetaBase θ at ho; subst ho
            change halfSmashMk x (mthetaScale θ a ha (s, mthetaBase θ)) = _
            rw [mthetaScale_base, halfSmashMk_base]
        rw [hbd o₁ h₁, hbd o₂ h₂]
  have hflip_cont : Continuous flip :=
    isQuotientMap_quotient_mk'.continuous_lift_prod_left hraw_cont
  exact ⟨fun p => flip (p.2, p.1), hflip_cont.comp (continuous_snd.prodMk continuous_fst)⟩

@[simp] lemma halfSmashThomScale_zero (X : Type*) [TopologicalSpace X] {k N : ℕ}
    (θ : TangentialStructure k N) (a : ℝ) (ha : 1 ≤ a) (z : HalfSmash X (Mθ θ) (mthetaBase θ)) :
    halfSmashThomScale X θ a ha (0, z) = z := by
  induction z using Quotient.inductionOn with
  | h o => cases o with
    | inr _ => rfl
    | inl p => rcases p with ⟨x, y⟩; exact congrArg (halfSmashMk x) (mthetaScale_zero θ a ha y)

@[simp] lemma halfSmashThomScale_base (X : Type*) [TopologicalSpace X] {k N : ℕ}
    (θ : TangentialStructure k N) (a : ℝ) (ha : 1 ≤ a) (s : unitInterval) :
    halfSmashThomScale X θ a ha (s, halfSmashBasepoint X (Mθ θ) (mthetaBase θ)) =
      halfSmashBasepoint X (Mθ θ) (mthetaBase θ) := rfl

lemma halfSmashThomScale_one_of_notMem_openDisk {X : Type*} [TopologicalSpace X] {k N : ℕ}
    {θ : TangentialStructure k N} {a r : ℝ} (ha : 1 ≤ a) (har : 1 ≤ a * r)
    {z : HalfSmash X (Mθ θ) (mthetaBase θ)} (hz : halfSmashToMO X θ z ∉ openDiskMO k N r) :
    halfSmashThomScale X θ a ha (1, z) = halfSmashBasepoint X (Mθ θ) (mthetaBase θ) := by
  induction z using Quotient.inductionOn with
  | h o => cases o with
    | inr _ => rfl
    | inl q => rcases q with ⟨x, y⟩; induction y using Quotient.inductionOn with
      | h oy => cases oy with
        | inr _ => exact halfSmashMk_base x
        | inl d =>
          change halfSmashMk x (mkMTheta d.1.1 (((1 : ℝ) + (1 : ℝ) * (a - 1)) • d.1.2.1)) = _
          rw [mkMTheta_of_one_le_norm (by
            rw [show (1 : ℝ) + (1 : ℝ) * (a - 1) = a by ring, grProjVec_smul,
              grProjVec_eq_self d.1.2.2, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
            have hge : r ≤ ‖d.1.2.1‖ := not_lt.mp fun hlt => hz ⟨⟨Bundle.Pullback.lift θ.map d.1, d.2⟩, hlt, rfl⟩
            nlinarith), halfSmashMk_base]

lemma halfSmashThomScale_one_mkMTheta {X : Type*} [TopologicalSpace X] {k N : ℕ}
    {θ : TangentialStructure k N} {a : ℝ} (ha : 1 ≤ a) (x : X) {b : θ.B} {v : EuclideanSpace ℝ (Fin N)}
    (hv_mem : (θ.map b).1 *ᵥ v = (v : Fin N → ℝ)) (hv_lt : ‖v‖ < 1) :
    halfSmashThomScale X θ a ha (1, halfSmashMk x (mkMTheta b v)) = halfSmashMk x (mkMTheta b (a • v)) :=
  congrArg (halfSmashMk x) (mthetaScale_one_mkMTheta ha hv_mem hv_lt)

end RadialScaling

end SymmetryPhysics.Topology.GeometricBordism.Theta
