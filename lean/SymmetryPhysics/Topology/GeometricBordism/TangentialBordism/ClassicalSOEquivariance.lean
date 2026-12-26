/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ClassicalTangentialStructures
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.SOEquivariantStructure

/-!
# Ambient `SO(N)`-Equivariance for Principal and Classical Tangential Structures

Equips every principal tangential structure `principalTangentialStructure (N := N) ρ hρ E` with a
canonical `SOEquivariantStructure` instance via left multiplication `stiefelLeftMul A` on the
`Stiefel k N` factor of `PrincipalTotal G ρ E N`, upgrades `principalTangentialHom` and
`principalToOrientedHom` to `SOEquivariantTangentialHom`, and exports ready-to-use
`SOEquivariantStructure` instances, bundled `EquivTangentialStructure`s, and `SO(N)`-equivariant
forgetful morphisms for `Spin`, `Spinᶜ`, `Pin⁺`, and `Pin⁻`.
-/

noncomputable section

open Set Function Filter Topology Matrix
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.Tangential

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### 1. Unified `SO(N)`-Equivariance for `principalTangentialStructure` -/

/-- Left multiplication of `SO(N)` on `Stiefel k N` commutes with the right `O(k)` action. -/
lemma stiefelLeftMul_comm_orthogonal {k N : ℕ} (A : Matrix.specialOrthogonalGroup (Fin N) ℝ)
    (B : Matrix.orthogonalGroup (Fin k) ℝ) (F : Stiefel k N) :
    stiefelLeftMul A (B • F) = B • stiefelLeftMul A F :=
  Subtype.ext (Matrix.mul_assoc A.1 F.1 B.1ᵀ).symm

/-- The orbit-quotient map `X → Quotient (MulAction.orbitRel G X)` of any continuous group action
is an open quotient map. -/
lemma isOpenQuotientMap_orbitRel_mk {G X : Type*} [Group G] [MulAction G X]
    [TopologicalSpace X] [ContinuousConstSMul G X] :
    IsOpenQuotientMap (Quotient.mk (MulAction.orbitRel G X)) := by
  refine ⟨Quotient.mk_surjective, continuous_quotient_mk', fun U hU => ?_⟩
  rw [← isQuotientMap_quotient_mk'.isOpen_preimage]
  have hpre : Quotient.mk (MulAction.orbitRel G X) ⁻¹' (Quotient.mk (MulAction.orbitRel G X) '' U) =
      ⋃ g : G, (fun x : X => g • x) ⁻¹' U := by
    ext x
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨y, hy, hxy⟩
      obtain ⟨g, rfl⟩ := Quotient.exact hxy
      exact ⟨g, hy⟩
    · rintro ⟨g, hgx⟩
      exact ⟨g • x, hgx, Quotient.sound ⟨g, rfl⟩⟩
  change IsOpen (Quotient.mk (MulAction.orbitRel G X) ⁻¹' (Quotient.mk (MulAction.orbitRel G X) '' U))
  rw [hpre]
  exact isOpen_iUnion fun g => hU.preimage (continuous_const_smul g)

section PrincipalSOEquivariance

variable {G : Type} [Group G] {k N : ℕ} {ρ : G →* Matrix.orthogonalGroup (Fin k) ℝ} {E : Type}

/-- Ambient `SO(N)` left action on `PrincipalTotal G ρ E N`, acting on the frame factor only. -/
def principalTotalLeftMul (A : Matrix.specialOrthogonalGroup (Fin N) ℝ)
    (p : PrincipalTotal G ρ E N) : PrincipalTotal G ρ E N :=
  ⟨stiefelLeftMul A p.frame, p.fiber⟩

lemma principalTotalLeftMul_comm_right [MulAction G E] (A : Matrix.specialOrthogonalGroup (Fin N) ℝ)
    (g : G) (p : PrincipalTotal G ρ E N) :
    principalTotalLeftMul A (g • p) = g • principalTotalLeftMul A p := by
  apply principalTotalEquivProd.injective
  exact Prod.ext (stiefelLeftMul_comm_orthogonal A (ρ g) p.frame) rfl

lemma continuous_principalTotalLeftMul [TopologicalSpace E] :
    Continuous (fun q : Matrix.specialOrthogonalGroup (Fin N) ℝ × PrincipalTotal G ρ E N =>
      principalTotalLeftMul q.1 q.2) :=
  principalTotalHomeoProd.isInducing.continuous_iff.mpr <|
    ((continuous_stiefelLeftMul k N).comp
      (continuous_fst.prodMk (continuous_fst.comp
        (principalTotalHomeoProd.continuous.comp continuous_snd)))).prodMk
      (continuous_snd.comp (principalTotalHomeoProd.continuous.comp continuous_snd))

/-- Induced ambient `SO(N)` action on `PrincipalClassifyingSpace G ρ E N`. -/
def principalClassifyingAct [MulAction G E] (A : Matrix.specialOrthogonalGroup (Fin N) ℝ) :
    PrincipalClassifyingSpace G ρ E N → PrincipalClassifyingSpace G ρ E N :=
  Quotient.map' (principalTotalLeftMul A) fun _ _ ⟨g, hg⟩ =>
    ⟨g, by
      change g • principalTotalLeftMul A _ = principalTotalLeftMul A _
      rw [← principalTotalLeftMul_comm_right]
      exact congrArg (principalTotalLeftMul A) hg⟩

@[simp] lemma principalClassifyingAct_mk [MulAction G E] (A : Matrix.specialOrthogonalGroup (Fin N) ℝ)
    (p : PrincipalTotal G ρ E N) :
    principalClassifyingAct A (Quotient.mk _ p) = Quotient.mk _ (principalTotalLeftMul A p) := rfl

lemma continuous_principalClassifyingAct [TopologicalSpace G] (hρ : Continuous ρ)
    [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E] :
    Continuous (fun q : Matrix.specialOrthogonalGroup (Fin N) ℝ × PrincipalClassifyingSpace G ρ E N =>
      principalClassifyingAct q.1 q.2) := by
  have : ContinuousSMul G (PrincipalTotal G ρ E N) := continuousSMul_principalTotal hρ
  have hπ : IsOpenQuotientMap (Prod.map (id : Matrix.specialOrthogonalGroup (Fin N) ℝ → _)
      (Quotient.mk (MulAction.orbitRel G (PrincipalTotal G ρ E N)))) :=
    IsOpenQuotientMap.id.prodMap isOpenQuotientMap_orbitRel_mk
  exact hπ.isQuotientMap.continuous_iff.mpr
    (continuous_quotient_mk'.comp continuous_principalTotalLeftMul)

/-- Unified `SOEquivariantStructure` instance for every `principalTangentialStructure`. -/
instance instSOEquivariantPrincipal [TopologicalSpace G] [CompactSpace G]
    (ρ : G →* Matrix.orthogonalGroup (Fin k) ℝ)
    (hρ : Continuous ρ) (E : Type) [TopologicalSpace E] [T2Space E]
    [MulAction G E] [ContinuousSMul G E] :
    SOEquivariantStructure (principalTangentialStructure (N := N) ρ hρ E) where
  act := principalClassifyingAct
  one_act b := Quotient.inductionOn' b fun p =>
    congrArg (Quotient.mk _) <| principalTotalEquivProd.injective <|
      Prod.ext (Subtype.ext (Matrix.one_mul p.frame.1)) rfl
  mul_act A B b := Quotient.inductionOn' b fun p =>
    congrArg (Quotient.mk _) <| principalTotalEquivProd.injective <|
      Prod.ext (Subtype.ext (Matrix.mul_assoc A.1 B.1 p.frame.1)) rfl
  continuous_act := continuous_principalClassifyingAct hρ
  map_act A b := Quotient.inductionOn' b fun p => stiefelToGr_leftMul A p.frame

/-- Bundled `EquivTangentialStructure` for any principal tangential structure. -/
def principalEquivTangentialStructure [TopologicalSpace G] [CompactSpace G]
    (ρ : G →* Matrix.orthogonalGroup (Fin k) ℝ)
    (hρ : Continuous ρ) (E : Type) [TopologicalSpace E] [T2Space E]
    [MulAction G E] [ContinuousSMul G E] : EquivTangentialStructure k N where
  toTangentialStructure := principalTangentialStructure (N := N) ρ hρ E
  soEquiv := instSOEquivariantPrincipal ρ hρ E

end PrincipalSOEquivariance

/-! ### 2. `SO(N)`-Equivariant Morphisms Between Principal Tangential Structures -/

/-- Functorial upgrade of `principalTangentialHom` to an `SO(N)`-equivariant morphism. -/
def principalTangentialHomEquiv {G₁ G₂ : Type} [Group G₁] [TopologicalSpace G₁] [CompactSpace G₁]
    [Group G₂] [TopologicalSpace G₂] [CompactSpace G₂] {k N : ℕ}
    {ρ₁ : G₁ →* Matrix.orthogonalGroup (Fin k) ℝ} (hρ₁ : Continuous ρ₁)
    {ρ₂ : G₂ →* Matrix.orthogonalGroup (Fin k) ℝ} (hρ₂ : Continuous ρ₂)
    {E₁ E₂ : Type} [TopologicalSpace E₁] [T2Space E₁] [MulAction G₁ E₁] [ContinuousSMul G₁ E₁]
    [TopologicalSpace E₂] [T2Space E₂] [MulAction G₂ E₂] [ContinuousSMul G₂ E₂]
    (φ : G₁ →* G₂) (hφ : ∀ g, ρ₂ (φ g) = ρ₁ g)
    (ψ : C(E₁, E₂)) (hψ : ∀ g s, ψ (g • s) = φ g • ψ s) :
    SOEquivariantTangentialHom
      (θ₁ := principalTangentialStructure (N := N) ρ₁ hρ₁ E₁)
      (θ₂ := principalTangentialStructure (N := N) ρ₂ hρ₂ E₂) where
  toTangentialHom := principalTangentialHom hρ₁ hρ₂ φ hφ ψ hψ
  act_compat _ b := Quotient.inductionOn' b fun _ => rfl

/-- Upgrade of `principalToOrientedHom` to an `SO(N)`-equivariant morphism into `SO(k)`. -/
def principalToOrientedHomEquiv {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    {k N : ℕ} (ρ : G →* Matrix.orthogonalGroup (Fin k) ℝ) (hρ : Continuous ρ)
    (hdet : ∀ g : G, (ρ g).1.det = 1)
    (E : Type) [TopologicalSpace E] [T2Space E] [MulAction G E] [ContinuousSMul G E] :
    SOEquivariantTangentialHom
      (θ₁ := principalTangentialStructure (N := N) ρ hρ E)
      (θ₂ := orientedStructure k N) where
  toTangentialHom := principalToOrientedHom ρ hρ hdet E
  act_compat _ b := Quotient.inductionOn' b fun _ => rfl

/-- Any `SO(N)`-equivariant tangential structure has a canonical `SO(N)`-equivariant forgetful
morphism to `unorientedStructure k N`. -/
def toUnorientedEquiv {k N : ℕ} (θ : TangentialStructure k N) [SOEquivariantStructure θ] :
    SOEquivariantTangentialHom (θ₁ := θ) (θ₂ := unorientedStructure k N) where
  toFun := θ.map
  map_comp _ := rfl
  act_compat A b := SOEquivariantStructure.map_act A b

/-- Composition of `SO(N)`-equivariant tangential morphisms. -/
def SOEquivariantTangentialHom.comp {k N : ℕ} {θ₁ θ₂ θ₃ : TangentialStructure k N}
    [SOEquivariantStructure θ₁] [SOEquivariantStructure θ₂] [SOEquivariantStructure θ₃]
    (g : SOEquivariantTangentialHom (θ₁ := θ₂) (θ₂ := θ₃))
    (f : SOEquivariantTangentialHom (θ₁ := θ₁) (θ₂ := θ₂)) :
    SOEquivariantTangentialHom (θ₁ := θ₁) (θ₂ := θ₃) where
  toTangentialHom := g.toTangentialHom.comp f.toTangentialHom
  act_compat A b := by
    change g.toFun (f.toFun (SOEquivariantStructure.act A b)) =
      SOEquivariantStructure.act A (g.toFun (f.toFun b))
    rw [f.act_compat A b, g.act_compat A (f.toFun b)]

/-! ### 3. Ready-to-Use Instances, Bundled Structures, and Classical Forgetful Morphisms -/

instance instSOEquivariantSpin (k N m : ℕ) :
    SOEquivariantStructure (spinStructure k N m) :=
  instSOEquivariantPrincipal _ _ _

instance instSOEquivariantSpinC (k N m : ℕ) :
    SOEquivariantStructure (spincStructure k N m) :=
  instSOEquivariantPrincipal _ _ _

instance instSOEquivariantNormalPinPlus (k N m : ℕ) :
    SOEquivariantStructure (normalPinPlusStructure k N m) :=
  instSOEquivariantPrincipal _ _ _

instance instSOEquivariantNormalPinMinus (k N m : ℕ) :
    SOEquivariantStructure (normalPinMinusStructure k N m) :=
  instSOEquivariantPrincipal _ _ _

/-- Bundled `SO(N)`-equivariant `O` tangential structure. -/
def unorientedEquivStructure (k N : ℕ) : EquivTangentialStructure k N :=
  ⟨unorientedStructure k N⟩

/-- Bundled `SO(N)`-equivariant `SO` tangential structure. -/
def orientedEquivStructure (k N : ℕ) : EquivTangentialStructure k N :=
  ⟨orientedStructure k N⟩

/-- Bundled `SO(N)`-equivariant `Spin` tangential structure. -/
def spinEquivStructure (k N m : ℕ) : EquivTangentialStructure k N :=
  ⟨spinStructure k N m⟩

/-- Bundled `SO(N)`-equivariant `Spinᶜ` tangential structure. -/
def spincEquivStructure (k N m : ℕ) : EquivTangentialStructure k N :=
  ⟨spincStructure k N m⟩

/-- Bundled `SO(N)`-equivariant normal `Pin⁺` (= tangential `Pin⁻`) tangential structure. -/
def normalPinPlusEquivStructure (k N m : ℕ) : EquivTangentialStructure k N :=
  ⟨normalPinPlusStructure k N m⟩

/-- Bundled `SO(N)`-equivariant normal `Pin⁻` (= tangential `Pin⁺`) tangential structure. -/
def normalPinMinusEquivStructure (k N m : ℕ) : EquivTangentialStructure k N :=
  ⟨normalPinMinusStructure k N m⟩

/-- Bundled `SO(N)`-equivariant tangential `Pin⁺` structure (= normal `Pin⁻`). -/
abbrev tangentialPinPlusEquivStructure (k N m : ℕ) : EquivTangentialStructure k N :=
  normalPinMinusEquivStructure k N m

/-- Bundled `SO(N)`-equivariant tangential `Pin⁻` structure (= normal `Pin⁺`). -/
abbrev tangentialPinMinusEquivStructure (k N m : ℕ) : EquivTangentialStructure k N :=
  normalPinPlusEquivStructure k N m

/-- `SO(N)`-equivariant forgetful morphism `Spin → SO`. -/
def spinToOrientedEquiv (k N m : ℕ) :
    SOEquivariantTangentialHom (θ₁ := spinStructure k N m) (θ₂ := orientedStructure k N) where
  toTangentialHom := spinToOriented k N m
  act_compat _ b := Quotient.inductionOn' b fun _ => rfl

/-- `SO(N)`-equivariant forgetful morphism `Spinᶜ → SO`. -/
def spincToOrientedEquiv (k N m : ℕ) :
    SOEquivariantTangentialHom (θ₁ := spincStructure k N m) (θ₂ := orientedStructure k N) where
  toTangentialHom := spincToOriented k N m
  act_compat _ b := Quotient.inductionOn' b fun _ => rfl

/-- `SO(N)`-equivariant forgetful morphism `Spin → Spinᶜ`. -/
def spinToSpinCEquiv (k N m : ℕ) :
    SOEquivariantTangentialHom (θ₁ := spinStructure k N m) (θ₂ := spincStructure k N m) where
  toTangentialHom := spinToSpinCHom k N m
  act_compat _ b := Quotient.inductionOn' b fun _ => rfl

/-- `SO(N)`-equivariant forgetful morphism `Spin → normal Pin⁻` (= tangential `Pin⁺`). -/
def spinToNormalPinMinusEquiv (k N m : ℕ) :
    SOEquivariantTangentialHom (θ₁ := spinStructure k N m) (θ₂ := normalPinMinusStructure k N m) where
  toTangentialHom := spinToNormalPinMinus k N m
  act_compat _ b := Quotient.inductionOn' b fun _ => rfl

/-- `SO(N)`-equivariant forgetful morphism `normal Pin⁺ → O` (= tangential `Pin⁻ → O`). -/
def normalPinPlusToUnorientedEquiv (k N m : ℕ) :
    SOEquivariantTangentialHom (θ₁ := normalPinPlusStructure k N m) (θ₂ := unorientedStructure k N) :=
  toUnorientedEquiv (normalPinPlusStructure k N m)

/-- `SO(N)`-equivariant forgetful morphism `normal Pin⁻ → O` (= tangential `Pin⁺ → O`). -/
def normalPinMinusToUnorientedEquiv (k N m : ℕ) :
    SOEquivariantTangentialHom (θ₁ := normalPinMinusStructure k N m) (θ₂ := unorientedStructure k N) :=
  toUnorientedEquiv (normalPinMinusStructure k N m)

/-- `SO(N)`-equivariant forgetful morphism `Spin → O`. -/
def spinToUnorientedEquiv (k N m : ℕ) :
    SOEquivariantTangentialHom (θ₁ := spinStructure k N m) (θ₂ := unorientedStructure k N) :=
  (orientedToUnorientedEquiv k N).comp (spinToOrientedEquiv k N m)

/-- `SO(N)`-equivariant forgetful morphism `Spinᶜ → O`. -/
def spincToUnorientedEquiv (k N m : ℕ) :
    SOEquivariantTangentialHom (θ₁ := spincStructure k N m) (θ₂ := unorientedStructure k N) :=
  (orientedToUnorientedEquiv k N).comp (spincToOrientedEquiv k N m)

/-! ### 4. Concrete Non-Vacuous Sanity Checks -/

/-- `Spin → Spinᶜ → SO` agrees pointwise with `Spin → SO`. -/
theorem spincToOrientedEquiv_comp_spinToSpinCEquiv (k N m : ℕ)
    (b : (spinStructure k N m).B) :
    (spincToOrientedEquiv k N m).toFun ((spinToSpinCEquiv k N m).toFun b) =
      (spinToOrientedEquiv k N m).toFun b :=
  Quotient.inductionOn' b fun _ => rfl

/-- `Spin → normal Pin⁻ → O` agrees pointwise with `Spin → O`. -/
theorem normalPinMinusToUnorientedEquiv_comp_spinToNormalPinMinusEquiv (k N m : ℕ)
    (b : (spinStructure k N m).B) :
    (normalPinMinusToUnorientedEquiv k N m).toFun ((spinToNormalPinMinusEquiv k N m).toFun b) =
      (spinToUnorientedEquiv k N m).toFun b :=
  Quotient.inductionOn' b fun _ => rfl

/-- Non-vacuous check: the `SO(4)` planar rotation by `π` acts nontrivially on `BSpin(2, 4, 0)`
by flipping the underlying oriented `2`-plane. -/
theorem planarRot_act_spin_nontrivial :
    ∃ (A : Matrix.specialOrthogonalGroup (Fin 4) ℝ) (b : (spinStructure 2 4 0).B),
      SOEquivariantStructure.act A b ≠ b := by
  let F : Stiefel 2 4 :=
    ⟨Matrix.of fun i j => if i.1 = j.1 then (1 : ℝ) else 0, by
      ext a b
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
      fin_cases a <;> fin_cases b <;> norm_num [Fin.sum_univ_four]⟩
  let s₀ : RealSpinorSphere 2 1 := Classical.arbitrary _
  let b : (spinStructure 2 4 0).B := Quotient.mk _ ⟨F, s₀⟩
  let R := planarRot (N := 4) ⟨0, by omega⟩ ⟨2, by omega⟩ (by decide) Real.pi
  refine ⟨R, b, fun heq => ?_⟩
  have hor := congrArg (spinToOrientedEquiv 2 4 0).toFun heq
  rw [(spinToOrientedEquiv 2 4 0).act_compat R b] at hor
  obtain ⟨B, hB⟩ := Quotient.exact hor
  have hB' : B • F = stiefelLeftMul R F := hB
  have hmul : F.1ᵀ * (stiefelLeftMul R F).1 = B.1ᵀ := by
    rw [← hB']
    change F.1ᵀ * (F.1 * B.1ᵀ) = B.1ᵀ
    rw [← Matrix.mul_assoc, F.2, Matrix.one_mul]
  have hM : F.1ᵀ * (stiefelLeftMul R F).1 = Matrix.diagonal ![-1, 1] := by
    ext i j
    change (F.1ᵀ * (R.1 * F.1)) i j = Matrix.diagonal ![-1, 1] i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, F, Matrix.of_apply,
      R, planarRot, planarRotMat, Matrix.diagonal]
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_four, Real.cos_pi, Real.sin_pi]
  have hdet := congrArg Matrix.det (hM.symm.trans hmul)
  have hdetB : B.1.det = 1 := B.2.2
  rw [Matrix.det_diagonal, Matrix.det_transpose, hdetB] at hdet
  norm_num [Fin.prod_univ_two] at hdet

/-! ### 5. Stiefel Padding and First-Coordinate Reflection Helpers -/

/-- Pad an orthonormal `k`-frame in `ℝ^M` by zero rows to an orthonormal `k`-frame in `ℝ^N` (`M ≤ N`). -/
def padStiefel {k M N : ℕ} (hMN : M ≤ N) (F : Stiefel k M) : Stiefel k N :=
  ⟨Matrix.of fun i a => if h : i.1 < M then F.1 ⟨i.1, h⟩ a else 0, by
    ext a b; rw [Matrix.mul_apply]
    let eqN : Fin (M + (N - M)) ≃ Fin N := finCongr (Nat.add_sub_of_le hMN)
    rw [← eqN.sum_comp, Fin.sum_univ_add]
    have h1 : (∑ j : Fin M,
        (Matrix.of fun (i : Fin N) (c : Fin k) => if h : i.1 < M then F.1 ⟨i.1, h⟩ c else 0)ᵀ a
          (eqN (Fin.castAdd (N - M) j)) *
        (Matrix.of fun (i : Fin N) (c : Fin k) => if h : i.1 < M then F.1 ⟨i.1, h⟩ c else 0)
          (eqN (Fin.castAdd (N - M) j)) b) = (F.1ᵀ * F.1) a b := by
      rw [Matrix.mul_apply]; refine Finset.sum_congr rfl fun j _ => ?_
      have hj : (eqN (Fin.castAdd (N - M) j)).1 < M := by simp [eqN]
      simp only [Matrix.transpose_apply, Matrix.of_apply, dif_pos hj]; rfl
    have h2 : (∑ j : Fin (N - M),
        (Matrix.of fun (i : Fin N) (c : Fin k) => if h : i.1 < M then F.1 ⟨i.1, h⟩ c else 0)ᵀ a
          (eqN (Fin.natAdd M j)) *
        (Matrix.of fun (i : Fin N) (c : Fin k) => if h : i.1 < M then F.1 ⟨i.1, h⟩ c else 0)
          (eqN (Fin.natAdd M j)) b) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [show ¬ (eqN (Fin.natAdd M j)).1 < M by simp [eqN]]
    rw [h1, h2, add_zero, F.2]⟩

lemma continuous_padStiefel {k M N : ℕ} (hMN : M ≤ N) :
    Continuous (padStiefel (k := k) hMN) :=
  Continuous.subtype_mk (continuous_matrix fun i a => by
    change Continuous (fun F : Stiefel k M => if h : i.1 < M then F.1 ⟨i.1, h⟩ a else 0)
    split_ifs with h
    · exact (continuous_apply a).comp ((continuous_apply (⟨i.1, h⟩ : Fin M)).comp continuous_subtype_val)
    · exact continuous_const) _

lemma padStiefel_smul {k M N : ℕ} (hMN : M ≤ N) (A : Matrix.orthogonalGroup (Fin k) ℝ)
    (F : Stiefel k M) : padStiefel hMN (A • F) = A • padStiefel hMN F := by
  apply Subtype.ext; ext i a
  change (if h : i.1 < M then (F.1 * A.1ᵀ) ⟨i.1, h⟩ a else 0) = ((padStiefel hMN F).1 * A.1ᵀ) i a
  rw [Matrix.mul_apply]; by_cases h : i.1 < M
  · rw [dif_pos h, Matrix.mul_apply]; exact Finset.sum_congr rfl fun c _ => by
      change F.1 ⟨i.1, h⟩ c * A.1ᵀ c a = (if h' : i.1 < M then F.1 ⟨i.1, h'⟩ c else 0) * A.1ᵀ c a; rw [dif_pos h]
  · rw [dif_neg h]; symm; refine Finset.sum_eq_zero fun c _ => ?_
    change (if h' : i.1 < M then F.1 ⟨i.1, h'⟩ c else 0) * A.1ᵀ c a = 0; rw [dif_neg h, zero_mul]

/-- The `a`-th column of `F : Stiefel k M` as a vector in `EuclideanSpace ℝ (Fin M)`. -/
def stiefelCol {k M : ℕ} (F : Stiefel k M) (a : Fin k) : EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 fun i => F.1 i a

/-- Reflection `diag(-1, 1, …, 1) ∈ O(k)` reversing the first coordinate (identity for `k = 0`). -/
def reflectFirstOrth (k : ℕ) : Matrix.orthogonalGroup (Fin k) ℝ :=
  ⟨Matrix.diagonal fun a : Fin k => if a.1 = 0 then (-1 : ℝ) else 1,
    (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mpr (by
      ext a b; rw [Matrix.mul_apply, Finset.sum_eq_single a]
      · by_cases hab : a = b
        · subst hab; simp only [Matrix.transpose_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]; split_ifs <;> norm_num
        · simp [Matrix.transpose_apply, Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab]
      · intro c _ hca; simp [Matrix.transpose_apply, Matrix.diagonal_apply_ne _ hca]
      · intro h; exact absurd (Finset.mem_univ a) h)⟩

lemma reflectFirstOrth_smul_apply {k N : ℕ} (F : Stiefel k N) (i : Fin N) (a : Fin k) :
    (reflectFirstOrth k • F).1 i a = (if a.1 = 0 then (-1 : ℝ) else 1) * F.1 i a := by
  change (F.1 * (reflectFirstOrth k).1ᵀ) i a = _
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · simp [reflectFirstOrth, Matrix.transpose_apply, mul_comm]
  · intro c _ hca; simp [reflectFirstOrth, Matrix.transpose_apply, Matrix.diagonal_apply_ne _ hca.symm]
  · intro h; exact absurd (Finset.mem_univ a) h

end SymmetryPhysics.Topology.GeometricBordism.Theta
