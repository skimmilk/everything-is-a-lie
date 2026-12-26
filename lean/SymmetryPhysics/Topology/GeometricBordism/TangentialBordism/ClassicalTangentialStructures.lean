/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.CliffordPinSurjectivity

/-!
# Classical Tangential Structures: `O`, `SO`, `Spin`, `Spinᶜ`, `Pin⁺`, and `Pin⁻`

Constructs finite-dimensional compact Hausdorff classifying spaces and tangential structures for
all six classical structure groups via one unified principal quotient construction:

- `principalTangentialStructure`: for compact Hausdorff `G`, continuous `ρ : G →* O(k)`, and
  compact Hausdorff `G`-space `E` on which `ker ρ` acts freely, `B_G(k, N; E) = (Stiefel k N × E)/G`
  is compact Hausdorff with continuous classifying map `[F, s] ↦ F Fᵀ ∈ Gr_k(ℝ^N)`, functorial
  under equivariant maps (`principalTangentialHom`) and factoring through `Gr̃_k(ℝ^N)` when
  `ρ(G) ⊆ SO(k)`.
- `RealSpinorSphere k m` and `ComplexSpinorSphere k m`: continuous isometric `Pin±`/`Spin`/`Spinᶜ`
  spheres on which `ker ρ` acts freely.
- All six structures: `unorientedStructure` (`O`), `orientedStructure` (`SO`), `spinStructure`,
  `spincStructure`, `normalPinPlusStructure` (`Pin⁺`, `e² = +1` on `ν`, `w₂(ν) = 0`), and
  `normalPinMinusStructure` (`Pin⁻`, `e² = -1` on `ν`, `w₂(ν) + w₁(ν)² = 0`). Because
  `TM ⊕ ν ≅ ℝ^{n+k}` swaps `w₂` and `w₂ + w₁²`, we also export
  `tangentialPinPlusStructure := normalPinMinusStructure` and
  `tangentialPinMinusStructure := normalPinPlusStructure`.
- Witness: `bSpinOneHomeomorphProdSphereRP : (spinStructure 1 (n + 1) m).B ≃ₜ S^n × ℝℙ^{2m + 1}`.
-/

noncomputable section

open Matrix Set Metric FiberBundle Topology CliffordAlgebra
open scoped RealInnerProductSpace

namespace SymmetryPhysics.Topology.GeometricBordism.Tangential

open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.Generators

/-! ### 1. Unified Principal Classifying Space Construction `(Stiefel k N × E) / G → Gr_k(ℝ^N)` -/

/-- Wrapper for `Stiefel k N × E` carrying the diagonal `G`-action `g • (F, s) = (ρ g • F, g • s)`. -/
structure PrincipalTotal (G : Type) [Group G] {k : ℕ}
    (ρ : G →* Matrix.orthogonalGroup (Fin k) ℝ) (E : Type) (N : ℕ) where
  frame : Stiefel k N
  fiber : E

section PrincipalTotalAPI
variable {G : Type} [Group G] {k N : ℕ} {ρ : G →* Matrix.orthogonalGroup (Fin k) ℝ} {E : Type}

/-- Underlying product equivalence `PrincipalTotal G ρ E N ≃ Stiefel k N × E`. -/
def principalTotalEquivProd : PrincipalTotal G ρ E N ≃ Stiefel k N × E :=
  ⟨fun p => (p.frame, p.fiber), fun p => ⟨p.1, p.2⟩, fun _ => rfl, fun _ => rfl⟩

instance instTopologicalSpacePrincipalTotal [TopologicalSpace E] :
    TopologicalSpace (PrincipalTotal G ρ E N) :=
  TopologicalSpace.induced principalTotalEquivProd inferInstance

def principalTotalHomeoProd [TopologicalSpace E] : PrincipalTotal G ρ E N ≃ₜ Stiefel k N × E :=
  ⟨principalTotalEquivProd, continuous_induced_dom, continuous_induced_rng.mpr continuous_id⟩

instance instCompactSpacePrincipalTotal [TopologicalSpace E] [CompactSpace E] :
    CompactSpace (PrincipalTotal G ρ E N) :=
  principalTotalHomeoProd.symm.compactSpace

instance instT2SpacePrincipalTotal [TopologicalSpace E] [T2Space E] :
    T2Space (PrincipalTotal G ρ E N) :=
  T2Space.of_injective_continuous principalTotalHomeoProd.injective principalTotalHomeoProd.continuous

instance instMulActionPrincipalTotal [MulAction G E] : MulAction G (PrincipalTotal G ρ E N) where
  smul g p := ⟨ρ g • p.frame, g • p.fiber⟩
  one_smul p := principalTotalEquivProd.injective <| by
    change (ρ 1 • p.frame, 1 • p.fiber) = (p.frame, p.fiber); rw [map_one, one_smul, one_smul]
  mul_smul g₁ g₂ p := principalTotalEquivProd.injective <| by
    change (ρ (g₁ * g₂) • p.frame, (g₁ * g₂) • p.fiber) =
      (ρ g₁ • (ρ g₂ • p.frame), g₁ • (g₂ • p.fiber))
    rw [map_mul, mul_smul, mul_smul]

lemma continuousSMul_principalTotal [TopologicalSpace G] (hρ : Continuous ρ)
    [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E] :
    ContinuousSMul G (PrincipalTotal G ρ E N) :=
  ⟨principalTotalHomeoProd.isInducing.continuous_iff.mpr <|
    ((continuous_smul (M := Matrix.orthogonalGroup (Fin k) ℝ) (X := Stiefel k N)).comp
      ((hρ.comp continuous_fst).prodMk (continuous_fst.comp
        (principalTotalHomeoProd.continuous.comp continuous_snd)))).prodMk
    (continuous_smul.comp (continuous_fst.prodMk (continuous_snd.comp
      (principalTotalHomeoProd.continuous.comp continuous_snd))))⟩

/-- If `ker ρ` acts freely on `E`, then `G` acts freely on `PrincipalTotal G ρ E N`. -/
lemma principalTotal_action_free [MulAction G E]
    (hfree : ∀ (g : G) (s : E), ρ g = 1 → g • s = s → g = 1)
    {g : G} {p : PrincipalTotal G ρ E N} (h : g • p = p) : g = 1 := by
  have hF : ρ g • p.frame = p.frame := congrArg PrincipalTotal.frame h
  have hρ1 : ρ g = 1 := by
    have hmat : p.frame.1 * (ρ g).1ᵀ = p.frame.1 := congrArg Subtype.val hF
    have hT : (ρ g).1ᵀ = 1 := by
      calc (ρ g).1ᵀ = (p.frame.1ᵀ * p.frame.1) * (ρ g).1ᵀ := by rw [p.frame.2, Matrix.one_mul]
        _ = p.frame.1ᵀ * (p.frame.1 * (ρ g).1ᵀ) := by rw [Matrix.mul_assoc]
        _ = 1 := by rw [hmat, p.frame.2]
    exact Subtype.ext (by simpa using congrArg Matrix.transpose hT)
  exact hfree g p.fiber hρ1 (congrArg PrincipalTotal.fiber h)

end PrincipalTotalAPI

/-- Finite-dimensional principal classifying space `B_G(k, N; E) = (Stiefel k N × E) / G`. -/
def PrincipalClassifyingSpace (G : Type) [Group G] {k : ℕ}
    (ρ : G →* Matrix.orthogonalGroup (Fin k) ℝ) (E : Type) [MulAction G E] (N : ℕ) : Type :=
  Quotient (MulAction.orbitRel G (PrincipalTotal G ρ E N))

section PrincipalClassifyingAPI
variable {G : Type} [Group G] {k N : ℕ} {ρ : G →* Matrix.orthogonalGroup (Fin k) ℝ} {E : Type}

instance instTopologicalSpacePrincipalClassifyingSpace [TopologicalSpace E] [MulAction G E] :
    TopologicalSpace (PrincipalClassifyingSpace G ρ E N) :=
  inferInstanceAs (TopologicalSpace (Quotient (MulAction.orbitRel _ _)))

instance instCompactSpacePrincipalClassifyingSpace [TopologicalSpace E] [CompactSpace E]
    [MulAction G E] : CompactSpace (PrincipalClassifyingSpace G ρ E N) :=
  inferInstanceAs (CompactSpace (Quotient (MulAction.orbitRel _ _)))

lemma t2Space_principalClassifyingSpace [TopologicalSpace G] [CompactSpace G] (hρ : Continuous ρ)
    [TopologicalSpace E] [T2Space E] [MulAction G E] [ContinuousSMul G E] :
    T2Space (PrincipalClassifyingSpace G ρ E N) := by
  have : ContinuousSMul G (PrincipalTotal G ρ E N) := continuousSMul_principalTotal hρ
  have : ProperSMul G (PrincipalTotal G ρ E N) := properSMul_of_compactSpace
  exact t2Space_quotient_mulAction_of_properSMul

/-- Canonical classifying map `B_G(k, N; E) → Gr_k(ℝ^N)` sending `[F, s] ↦ F Fᵀ`. -/
def principalClassifyingMap [TopologicalSpace E] [MulAction G E] :
    C(PrincipalClassifyingSpace G ρ E N, Grassmannian k N) where
  toFun := Quotient.lift (fun p : PrincipalTotal G ρ E N => stiefelToGr p.frame)
    fun _ _ ⟨g, hg⟩ => by dsimp only at hg; rw [← hg]; exact stiefelToGr_smul (ρ g) _
  continuous_toFun :=
    ((continuous_stiefelToGr k N).comp (continuous_fst.comp principalTotalHomeoProd.continuous)).quotient_lift _

end PrincipalClassifyingAPI

/-- Unified `TangentialStructure k N` for any compact group `G`, continuous `ρ : G →* O(k)`, and
compact Hausdorff `G`-space `E`. -/
def principalTangentialStructure {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    {k N : ℕ} (ρ : G →* Matrix.orthogonalGroup (Fin k) ℝ) (hρ : Continuous ρ)
    (E : Type) [TopologicalSpace E] [T2Space E] [MulAction G E] [ContinuousSMul G E] :
    TangentialStructure k N where
  B := PrincipalClassifyingSpace G ρ E N
  t2B := t2Space_principalClassifyingSpace hρ
  map := principalClassifyingMap

/-- Functorial `TangentialHom` induced by `φ : G₁ →* G₂` (`ρ₂ ∘ φ = ρ₁`) and continuous
`φ`-equivariant `ψ : E₁ → E₂`. -/
def principalTangentialHom {G₁ G₂ : Type} [Group G₁] [TopologicalSpace G₁] [CompactSpace G₁]
    [Group G₂] [TopologicalSpace G₂] [CompactSpace G₂] {k N : ℕ}
    {ρ₁ : G₁ →* Matrix.orthogonalGroup (Fin k) ℝ} (hρ₁ : Continuous ρ₁)
    {ρ₂ : G₂ →* Matrix.orthogonalGroup (Fin k) ℝ} (hρ₂ : Continuous ρ₂)
    {E₁ E₂ : Type} [TopologicalSpace E₁] [T2Space E₁] [MulAction G₁ E₁] [ContinuousSMul G₁ E₁]
    [TopologicalSpace E₂] [T2Space E₂] [MulAction G₂ E₂] [ContinuousSMul G₂ E₂]
    (φ : G₁ →* G₂) (hφ : ∀ g, ρ₂ (φ g) = ρ₁ g)
    (ψ : C(E₁, E₂)) (hψ : ∀ g s, ψ (g • s) = φ g • ψ s) :
    TangentialHom (principalTangentialStructure (N := N) ρ₁ hρ₁ E₁)
      (principalTangentialStructure (N := N) ρ₂ hρ₂ E₂) where
  toFun :=
    { toFun := Quotient.lift (fun p : PrincipalTotal G₁ ρ₁ E₁ N =>
        Quotient.mk _ (⟨p.frame, ψ p.fiber⟩ : PrincipalTotal G₂ ρ₂ E₂ N))
        fun _ p₂ ⟨g, hg⟩ => Quotient.sound ⟨φ g, by
          dsimp only at hg ⊢; rw [← hg]
          change PrincipalTotal.mk (ρ₂ (φ g) • p₂.frame) (φ g • ψ p₂.fiber) =
            PrincipalTotal.mk (ρ₁ g • p₂.frame) (ψ (g • p₂.fiber))
          rw [hφ g, hψ g p₂.fiber]⟩
      continuous_toFun := by
        refine (continuous_quotient_mk'.comp ?_).quotient_lift _
        exact principalTotalHomeoProd.isInducing.continuous_iff.mpr <|
          (continuous_fst.comp principalTotalHomeoProd.continuous).prodMk
            (ψ.continuous.comp (continuous_snd.comp principalTotalHomeoProd.continuous)) }
  map_comp b := by induction b using Quotient.inductionOn with | h _ => rfl

/-- Orientation forgetful morphism `B_G(k, N; E) → Gr̃_k(ℝ^N)` whenever `ρ(G) ⊆ SO(k)`. -/
def principalToOrientedHom {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]
    {k N : ℕ} (ρ : G →* Matrix.orthogonalGroup (Fin k) ℝ) (hρ : Continuous ρ)
    (hdet : ∀ g : G, (ρ g).1.det = 1)
    (E : Type) [TopologicalSpace E] [T2Space E] [MulAction G E] [ContinuousSMul G E] :
    TangentialHom (principalTangentialStructure (N := N) ρ hρ E) (orientedStructure k N) where
  toFun :=
    { toFun := Quotient.lift (fun p : PrincipalTotal G ρ E N =>
        (Quotient.mk _ p.frame : OrientedGrassmannian k N))
        fun _ _ ⟨g, hg⟩ => Quotient.sound ⟨⟨(ρ g).1, (ρ g).2, hdet g⟩, by
          dsimp only at hg ⊢; rw [← hg]; rfl⟩
      continuous_toFun :=
        (continuous_quotient_mk'.comp (continuous_fst.comp principalTotalHomeoProd.continuous)).quotient_lift _ }
  map_comp b := by induction b using Quotient.inductionOn with | h _ => rfl

/-! ### 2. Real and Complex `m`-Fold Spinor Spheres -/

/-- The `m`-fold real spinor sphere `S((ℝ^{2^k})^m)` of dimension `m * 2^k - 1`. -/
abbrev RealSpinorSphere (k m : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin m × Finset (Fin k))) 1

/-- Componentwise `PinGroup b k`-action on `EuclideanSpace ℝ (Fin m × Finset (Fin k))`. -/
def pinActRealVec (b : Bool) {k m : ℕ} (g : PinGroup b k)
    (u : EuclideanSpace ℝ (Fin m × Finset (Fin k))) :
    EuclideanSpace ℝ (Fin m × Finset (Fin k)) :=
  (EuclideanSpace.equiv (Fin m × Finset (Fin k)) ℝ).symm fun ⟨j, S⟩ =>
    cliffordRep b k g.1 ((EuclideanSpace.equiv (Finset (Fin k)) ℝ).symm fun T => u (j, T)) S

lemma norm_pinActRealVec (b : Bool) {k m : ℕ} (g : PinGroup b k)
    (u : EuclideanSpace ℝ (Fin m × Finset (Fin k))) : ‖pinActRealVec b g u‖ = ‖u‖ := by
  have hsq : ‖pinActRealVec b g u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    let uj : SpinorSpace k := (EuclideanSpace.equiv (Finset (Fin k)) ℝ).symm fun T => u (j, T)
    have hnorm := congrArg (· ^ 2) (norm_cliffordRep_pin b g uj)
    simpa [EuclideanSpace.norm_sq_eq, pinActRealVec, uj] using hnorm
  nlinarith [norm_nonneg (pinActRealVec b g u), norm_nonneg u]

instance instCompactSpaceRealSpinorSphere (k m : ℕ) : CompactSpace (RealSpinorSphere k m) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

instance instNonemptyRealSpinorSphere (k m : ℕ) : Nonempty (RealSpinorSphere k (m + 1)) :=
  ⟨⟨EuclideanSpace.single ((0 : Fin (m + 1)), (∅ : Finset (Fin k))) 1, by simp⟩⟩

instance instMulActionPinRealSpinor (b : Bool) (k m : ℕ) :
    MulAction (PinGroup b k) (RealSpinorSphere k m) where
  smul g s := ⟨pinActRealVec b g s.1, by
    rw [mem_sphere_zero_iff_norm, norm_pinActRealVec]; exact mem_sphere_zero_iff_norm.mp s.2⟩
  one_smul s := Subtype.ext <| PiLp.ext fun ⟨j, S⟩ => by
    change cliffordRep b k 1 ((EuclideanSpace.equiv _ ℝ).symm fun T => s.1 (j, T)) S = s.1 (j, S); simp
  mul_smul g₁ g₂ s := Subtype.ext <| PiLp.ext fun ⟨j, S⟩ => by
    change cliffordRep b k (g₁.1 * g₂.1) ((EuclideanSpace.equiv _ ℝ).symm fun T => s.1 (j, T)) S =
      cliffordRep b k g₁.1 ((EuclideanSpace.equiv _ ℝ).symm fun T =>
        cliffordRep b k g₂.1 ((EuclideanSpace.equiv _ ℝ).symm fun U => s.1 (j, U)) T) S
    rw [map_mul, Module.End.mul_apply]; rfl

instance instContinuousSMulPinRealSpinor (b : Bool) (k m : ℕ) :
    ContinuousSMul (PinGroup b k) (RealSpinorSphere k m) where
  continuous_smul := Continuous.subtype_mk
    ((EuclideanSpace.equiv (Fin m × Finset (Fin k)) ℝ).symm.continuous.comp <|
      continuous_pi fun ⟨j, S⟩ =>
        ((EuclideanSpace.proj S).continuous.comp (continuous_cliffordRep b k)).comp <|
          (continuous_subtype_val.comp continuous_fst).prodMk
            ((EuclideanSpace.equiv (Finset (Fin k)) ℝ).symm.continuous.comp <|
              continuous_pi fun T => (EuclideanSpace.proj (j, T)).continuous.comp
                (continuous_subtype_val.comp continuous_snd))) _

lemma pinRealSpinor_ker_free (b : Bool) {k m : ℕ} (g : PinGroup b k) (s : RealSpinorSphere k m)
    (hρ : pinToOrthogonal b k g = 1) (hs : g • s = s) : g = 1 := by
  rcases (pinToOrthogonal_eq_one_iff b g).mp hρ with rfl | rfl
  · rfl
  · exfalso
    have hneg : (-1 : PinGroup b k) • s = -s := Subtype.ext <| PiLp.ext fun ⟨j, S⟩ => by
      change cliffordRep b k (-1) ((EuclideanSpace.equiv _ ℝ).symm fun T => s.1 (j, T)) S = -(s.1 (j, S))
      simp
    exact ne_neg_of_mem_unit_sphere ℝ s (hs.symm.trans hneg)

instance instMulActionSpinRealSpinor (k m : ℕ) : MulAction (SpinGroup k) (RealSpinorSphere k m) where
  smul g s := g.1 • s
  one_smul s := one_smul (PinMinus k) s
  mul_smul g₁ g₂ s := mul_smul g₁.1 g₂.1 s

instance instContinuousSMulSpinRealSpinor (k m : ℕ) :
    ContinuousSMul (SpinGroup k) (RealSpinorSphere k m) :=
  ⟨(continuous_smul (M := PinMinus k)).comp (continuous_subtype_val.prodMap continuous_id)⟩

/-- The `m`-fold complex spinor sphere `S((ℂ^{2^k})^m)` of real dimension `2 * m * 2^k - 1`. -/
abbrev ComplexSpinorSphere (k m : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℂ (Fin m × Finset (Fin k))) 1

instance instCompactSpaceComplexSpinorSphere (k m : ℕ) : CompactSpace (ComplexSpinorSphere k m) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

instance instNonemptyComplexSpinorSphere (k m : ℕ) : Nonempty (ComplexSpinorSphere k (m + 1)) :=
  ⟨⟨EuclideanSpace.single ((0 : Fin (m + 1)), (∅ : Finset (Fin k))) 1, by simp⟩⟩

/-- Componentwise `Spin(k) × U(1)`-action on `EuclideanSpace ℂ (Fin m × Finset (Fin k))`. -/
def spincActComplexVec {k m : ℕ} (g : SpinGroup k) (u : Circle)
    (z : EuclideanSpace ℂ (Fin m × Finset (Fin k))) :
    EuclideanSpace ℂ (Fin m × Finset (Fin k)) :=
  (u : ℂ) • (EuclideanSpace.equiv (Fin m × Finset (Fin k)) ℂ).symm fun ⟨j, S⟩ =>
    ⟨cliffordRep false k g.1.1 ((EuclideanSpace.equiv (Finset (Fin k)) ℝ).symm fun T => (z (j, T)).re) S,
     cliffordRep false k g.1.1 ((EuclideanSpace.equiv (Finset (Fin k)) ℝ).symm fun T => (z (j, T)).im) S⟩

lemma norm_spincActComplexVec {k m : ℕ} (g : SpinGroup k) (u : Circle)
    (z : EuclideanSpace ℂ (Fin m × Finset (Fin k))) : ‖spincActComplexVec g u z‖ = ‖z‖ := by
  have hsq : ‖spincActComplexVec g u z‖ ^ 2 = ‖z‖ ^ 2 := by
    rw [spincActComplexVec, norm_smul, Circle.norm_coe, one_mul,
      EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    let zr : SpinorSpace k := (EuclideanSpace.equiv (Finset (Fin k)) ℝ).symm fun T => (z (j, T)).re
    let zi : SpinorSpace k := (EuclideanSpace.equiv (Finset (Fin k)) ℝ).symm fun T => (z (j, T)).im
    have hre := congrArg (· ^ 2) (norm_cliffordRep_pin false g.1 zr)
    have him := congrArg (· ^ 2) (norm_cliffordRep_pin false g.1 zi)
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hre him
    have hsplit : ∀ w : Finset (Fin k) → ℂ,
        ∑ S, ‖w S‖ ^ 2 = (∑ S, ‖(w S).re‖ ^ 2) + ∑ S, ‖(w S).im‖ ^ 2 := fun w => by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun S _ => by rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    change ∑ S : Finset (Fin k), ‖(⟨cliffordRep false k g.1.1 zr S, cliffordRep false k g.1.1 zi S⟩ : ℂ)‖ ^ 2 =
      ∑ S : Finset (Fin k), ‖z (j, S)‖ ^ 2
    rw [hsplit, hsplit]; exact congrArg₂ (· + ·) hre him
  nlinarith [norm_nonneg (spincActComplexVec g u z), norm_nonneg z]

private lemma spincActComplexVec_mul {k m : ℕ} (g₁ g₂ : SpinGroup k) (u₁ u₂ : Circle)
    (z : EuclideanSpace ℂ (Fin m × Finset (Fin k))) :
    spincActComplexVec (g₁ * g₂) (u₁ * u₂) z = spincActComplexVec g₁ u₁ (spincActComplexVec g₂ u₂ z) := by
  apply PiLp.ext; intro ⟨j, S⟩
  have hlin : ∀ (a b : ℝ) (x y : SpinorSpace k), cliffordRep false k g₁.1.1 (a • x + b • y) S =
      a * cliffordRep false k g₁.1.1 x S + b * cliffordRep false k g₁.1.1 y S := fun a b x y => by
    rw [map_add, map_smul, map_smul]; rfl
  let zr : SpinorSpace k := (EuclideanSpace.equiv (Finset (Fin k)) ℝ).symm fun T => (z (j, T)).re
  let zi : SpinorSpace k := (EuclideanSpace.equiv (Finset (Fin k)) ℝ).symm fun T => (z (j, T)).im
  have hre2 : (EuclideanSpace.equiv (Finset (Fin k)) ℝ).symm (fun T => (spincActComplexVec g₂ u₂ z (j, T)).re) =
      u₂.1.re • cliffordRep false k g₂.1.1 zr + (-u₂.1.im) • cliffordRep false k g₂.1.1 zi := PiLp.ext fun T => by
    change ((u₂ : ℂ) * ⟨cliffordRep false k g₂.1.1 zr T, cliffordRep false k g₂.1.1 zi T⟩).re = _
    simp [Complex.mul_re, sub_eq_add_neg]
  have him2 : (EuclideanSpace.equiv (Finset (Fin k)) ℝ).symm (fun T => (spincActComplexVec g₂ u₂ z (j, T)).im) =
      u₂.1.im • cliffordRep false k g₂.1.1 zr + u₂.1.re • cliffordRep false k g₂.1.1 zi := PiLp.ext fun T => by
    change ((u₂ : ℂ) * ⟨cliffordRep false k g₂.1.1 zr T, cliffordRep false k g₂.1.1 zi T⟩).im = _
    simp [Complex.mul_im, add_comm]
  change ((u₁ : ℂ) * (u₂ : ℂ)) * ⟨cliffordRep false k (g₁.1.1 * g₂.1.1) zr S,
      cliffordRep false k (g₁.1.1 * g₂.1.1) zi S⟩ =
    (u₁ : ℂ) * ⟨cliffordRep false k g₁.1.1 _ S, cliffordRep false k g₁.1.1 _ S⟩
  rw [hre2, him2, hlin, hlin, map_mul, Module.End.mul_apply, Module.End.mul_apply]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

private def spincActSphereRaw {k m : ℕ} (p : SpinGroup k × Circle)
    (s : ComplexSpinorSphere k m) : ComplexSpinorSphere k m :=
  ⟨spincActComplexVec p.1 p.2 s.1, by
    rw [mem_sphere_zero_iff_norm, norm_spincActComplexVec]; exact mem_sphere_zero_iff_norm.mp s.2⟩

private lemma spincActSphereRaw_wellDef {k m : ℕ} {p₁ p₂ : SpinGroup k × Circle}
    (h : (QuotientGroup.mk p₁ : SpinCGroup k) = QuotientGroup.mk p₂)
    (s : ComplexSpinorSphere k m) : spincActSphereRaw p₁ s = spincActSphereRaw p₂ s := by
  have hmem : p₁⁻¹ * p₂ ∈ spinCDiagSubgroup k := (QuotientGroup.eq).mp h
  have hdiag : ∀ q ∈ spinCDiagSubgroup k, spincActSphereRaw q s = s := by
    rintro ⟨g, u⟩ (h1 | h1) <;> simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h1 <;>
      rcases h1 with ⟨rfl, rfl⟩
    · exact Subtype.ext <| PiLp.ext fun ⟨j, S⟩ => by
        change (1 : ℂ) * ⟨cliffordRep false k 1 _ S, cliffordRep false k 1 _ S⟩ = s.1 (j, S); simp
    · exact Subtype.ext <| PiLp.ext fun ⟨j, S⟩ => by
        change (-1 : ℂ) * ⟨cliffordRep false k (-1) _ S, cliffordRep false k (-1) _ S⟩ = s.1 (j, S)
        apply Complex.ext <;> simp
  calc spincActSphereRaw p₁ s = spincActSphereRaw p₁ (spincActSphereRaw (p₁⁻¹ * p₂) s) := by rw [hdiag _ hmem]
    _ = spincActSphereRaw (p₁ * (p₁⁻¹ * p₂)) s :=
        (Subtype.ext (spincActComplexVec_mul p₁.1 (p₁⁻¹ * p₂).1 p₁.2 (p₁⁻¹ * p₂).2 s.1)).symm
    _ = spincActSphereRaw p₂ s := by rw [mul_inv_cancel_left]

instance instMulActionSpinCComplexSpinor (k m : ℕ) :
    MulAction (SpinCGroup k) (ComplexSpinorSphere k m) where
  smul x s := Quotient.liftOn' x (fun p => spincActSphereRaw p s)
    (fun _ _ h => spincActSphereRaw_wellDef (Quotient.sound h) s)
  one_smul s := Subtype.ext <| PiLp.ext fun ⟨j, S⟩ => by
    change (1 : ℂ) * ⟨cliffordRep false k 1 _ S, cliffordRep false k 1 _ S⟩ = s.1 (j, S); simp
  mul_smul x y s := by
    induction x using Quotient.inductionOn' with
    | h p₁ => induction y using Quotient.inductionOn' with
      | h p₂ => exact Subtype.ext (spincActComplexVec_mul p₁.1 p₂.1 p₁.2 p₂.2 s.1)

instance instContinuousSMulSpinCComplexSpinor (k m : ℕ) :
    ContinuousSMul (SpinCGroup k) (ComplexSpinorSphere k m) where
  continuous_smul := by
    have hcomp : ∀ (j : Fin m) (S : Finset (Fin k)) (f : ℂ → ℝ), Continuous f →
        Continuous (fun q : (SpinGroup k × Circle) × ComplexSpinorSphere k m =>
          cliffordRep false k q.1.1.1.1
            ((EuclideanSpace.equiv (Finset (Fin k)) ℝ).symm fun T => f (q.2.1 (j, T))) S) :=
      fun j S f hf => ((EuclideanSpace.proj S).continuous.comp (continuous_cliffordRep false k)).comp <|
        (continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).prodMk
          ((EuclideanSpace.equiv (Finset (Fin k)) ℝ).symm.continuous.comp <| continuous_pi fun T =>
            hf.comp ((EuclideanSpace.proj (j, T)).continuous.comp (continuous_subtype_val.comp continuous_snd)))
    exact (QuotientGroup.isOpenQuotientMap_mk.prodMap IsOpenQuotientMap.id).isQuotientMap.continuous_iff.mpr <|
      Continuous.subtype_mk ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).smul <|
        (EuclideanSpace.equiv (Fin m × Finset (Fin k)) ℂ).symm.continuous.comp <|
          continuous_pi fun ⟨j, S⟩ =>
            ((Complex.continuous_ofReal.comp (hcomp j S Complex.re Complex.continuous_re)).add
              ((Complex.continuous_ofReal.comp (hcomp j S Complex.im Complex.continuous_im)).mul
                (continuous_const (y := Complex.I)))).congr fun _ => by apply Complex.ext <;> simp) _

lemma spincComplexSpinor_ker_free {k m : ℕ} (x : SpinCGroup k) (s : ComplexSpinorSphere k m)
    (hρ : spincToSO k x = 1) (hs : x • s = s) : x = 1 := by
  induction x using Quotient.inductionOn' with
  | h p =>
    rcases p with ⟨g, u⟩
    have hs_ne : s.1 ≠ 0 := fun h0 => by
      have h1 := mem_sphere_zero_iff_norm.mp s.2; rw [h0, norm_zero] at h1; norm_num at h1
    rcases (spinToSO_eq_one_iff g).mp hρ with rfl | rfl
    · have hu_smul : (u : ℂ) • s.1 = s.1 := (PiLp.ext fun ⟨j, S⟩ => by
        change (u : ℂ) * ⟨cliffordRep false k 1 _ S, cliffordRep false k 1 _ S⟩ = (u : ℂ) * s.1 (j, S)
        simp).symm.trans (congrArg Subtype.val hs)
      have hu1 : u = 1 := Subtype.ext (smul_left_injective ℂ hs_ne (hu_smul.trans (one_smul ℂ s.1).symm))
      rw [hu1]; rfl
    · have hu_smul : (-(u : ℂ)) • s.1 = s.1 := (PiLp.ext fun ⟨j, S⟩ => by
        change (u : ℂ) * ⟨cliffordRep false k (-1) _ S, cliffordRep false k (-1) _ S⟩ = (-(u : ℂ)) * s.1 (j, S)
        apply Complex.ext <;> simp <;> ring).symm.trans (congrArg Subtype.val hs)
      have hu1 : u = -1 := Subtype.ext <| neg_eq_iff_eq_neg.mp <|
        smul_left_injective ℂ hs_ne (hu_smul.trans (one_smul ℂ s.1).symm)
      rw [hu1]
      have hinv : ((-1 : SpinGroup k), (-1 : Circle))⁻¹ * 1 = (-1, -1) := by
        rw [mul_one, inv_eq_of_mul_eq_one_right]
        exact Prod.ext (Subtype.ext (Subtype.ext (by change (-1 : RealClifford false k) * (-1) = 1; simp))) (by simp)
      exact QuotientGroup.eq.mpr (hinv.symm ▸ Or.inr rfl)

/-! ### 3. All Six Classical Tangential Structures and Forgetful Morphisms -/

/-- Orthogonal group inclusion `SO(k) →* O(k)`. -/
def soToOrthogonal (k : ℕ) : Matrix.specialOrthogonalGroup (Fin k) ℝ →* Matrix.orthogonalGroup (Fin k) ℝ :=
  ⟨⟨fun A => ⟨A.1, A.2.1⟩, rfl⟩, fun _ _ => rfl⟩

lemma continuous_soToOrthogonal (k : ℕ) : Continuous (soToOrthogonal k) :=
  continuous_subtype_val.subtype_mk _

/-- `Spin(k)` tangential structure `BSpin(k, N, m) = (Stiefel k N × S((ℝ^{2^k})^{m+1})) / Spin(k)`. -/
def spinStructure (k N m : ℕ) : TangentialStructure k N :=
  principalTangentialStructure (N := N) ((soToOrthogonal k).comp (spinToSO k))
    ((continuous_soToOrthogonal k).comp (continuous_spinToSO k)) (RealSpinorSphere k (m + 1))

/-- `Spinᶜ(k)` tangential structure `BSpinᶜ(k, N, m) = (Stiefel k N × S((ℂ^{2^k})^{m+1})) / Spinᶜ(k)`. -/
def spincStructure (k N m : ℕ) : TangentialStructure k N :=
  principalTangentialStructure (N := N) ((soToOrthogonal k).comp (spincToSO k))
    ((continuous_soToOrthogonal k).comp (continuous_spincToSO k)) (ComplexSpinorSphere k (m + 1))

/-- Normal `Pin⁺(k)` structure (`e² = +1` on `ν`, i.e., `w₂(ν) = 0`), corresponding to a
**tangential `Pin⁻` structure** (`w₂(TM) + w₁(TM)² = 0`). -/
def normalPinPlusStructure (k N m : ℕ) : TangentialStructure k N :=
  principalTangentialStructure (N := N) (pinToOrthogonal true k)
    (continuous_pinToOrthogonal true k) (RealSpinorSphere k (m + 1))

/-- Normal `Pin⁻(k)` structure (`e² = -1` on `ν`, i.e., `w₂(ν) + w₁(ν)² = 0`), corresponding to a
**tangential `Pin⁺` structure** (`w₂(TM) = 0`). -/
def normalPinMinusStructure (k N m : ℕ) : TangentialStructure k N :=
  principalTangentialStructure (N := N) (pinToOrthogonal false k)
    (continuous_pinToOrthogonal false k) (RealSpinorSphere k (m + 1))

/-- Tangential `Pin⁺` structure (`w₂(TM) = 0`), realized on the normal bundle as `normalPinMinusStructure`. -/
abbrev tangentialPinPlusStructure (k N m : ℕ) : TangentialStructure k N :=
  normalPinMinusStructure k N m

/-- Tangential `Pin⁻` structure (`w₂(TM) + w₁(TM)² = 0`), realized on the normal bundle as `normalPinPlusStructure`. -/
abbrev tangentialPinMinusStructure (k N m : ℕ) : TangentialStructure k N :=
  normalPinPlusStructure k N m

/-- Freeness of the `Pin±`, `Spin`, and `Spinᶜ` actions on their principal total spaces. -/
lemma pinTotal_action_free (b : Bool) {k N m : ℕ} {g : PinGroup b k}
    {p : PrincipalTotal (PinGroup b k) (pinToOrthogonal b k) (RealSpinorSphere k (m + 1)) N}
    (h : g • p = p) : g = 1 :=
  principalTotal_action_free (fun g s hρ hs => pinRealSpinor_ker_free b g s hρ hs) h

lemma spinTotal_action_free {k N m : ℕ} {g : SpinGroup k}
    {p : PrincipalTotal (SpinGroup k) ((soToOrthogonal k).comp (spinToSO k)) (RealSpinorSphere k (m + 1)) N}
    (h : g • p = p) : g = 1 :=
  principalTotal_action_free (fun g s hρ hs =>
    Subtype.ext <| pinRealSpinor_ker_free false g.1 s (Subtype.ext (congrArg Subtype.val hρ)) hs) h

lemma spincTotal_action_free {k N m : ℕ} {x : SpinCGroup k}
    {p : PrincipalTotal (SpinCGroup k) ((soToOrthogonal k).comp (spincToSO k)) (ComplexSpinorSphere k (m + 1)) N}
    (h : x • p = p) : x = 1 :=
  principalTotal_action_free (fun x s hρ hs =>
    spincComplexSpinor_ker_free x s (Subtype.ext (congrArg (fun M : Matrix.orthogonalGroup (Fin k) ℝ => M.1) hρ)) hs) h

/-- Forgetful morphism `Spin → SO`. -/
def spinToOriented (k N m : ℕ) : TangentialHom (spinStructure k N m) (orientedStructure k N) :=
  principalToOrientedHom ((soToOrthogonal k).comp (spinToSO k))
    ((continuous_soToOrthogonal k).comp (continuous_spinToSO k))
    (fun g => (Matrix.mem_specialOrthogonalGroup_iff.mp (spinToSO k g).2).2) (RealSpinorSphere k (m + 1))

/-- Forgetful morphism `Spinᶜ → SO`. -/
def spincToOriented (k N m : ℕ) : TangentialHom (spincStructure k N m) (orientedStructure k N) :=
  principalToOrientedHom ((soToOrthogonal k).comp (spincToSO k))
    ((continuous_soToOrthogonal k).comp (continuous_spincToSO k))
    (fun x => (Matrix.mem_specialOrthogonalGroup_iff.mp (spincToSO k x).2).2) (ComplexSpinorSphere k (m + 1))

/-- Forgetful morphism `Spin → normal Pin⁻` (= tangential `Pin⁺`). -/
def spinToNormalPinMinus (k N m : ℕ) :
    TangentialHom (spinStructure k N m) (normalPinMinusStructure k N m) :=
  principalTangentialHom _ _ (spinToPinMinus k) (fun _ => rfl) (ContinuousMap.id _) (fun _ _ => rfl)

/-- Forgetful morphism `Spin → Spinᶜ` via the real-to-complex spinor sphere inclusion. -/
def spinToSpinCHom (k N m : ℕ) : TangentialHom (spinStructure k N m) (spincStructure k N m) :=
  let ιℂ : C(RealSpinorSphere k (m + 1), ComplexSpinorSphere k (m + 1)) :=
    { toFun := fun s => ⟨(EuclideanSpace.equiv _ ℂ).symm fun p => (s.1 p : ℂ), by
        rw [mem_sphere_zero_iff_norm]
        have hsq : ‖(EuclideanSpace.equiv (Fin (m + 1) × Finset (Fin k)) ℂ).symm fun p => (s.1 p : ℂ)‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hs := congrArg (· ^ 2) (mem_sphere_zero_iff_norm.mp s.2)
          rw [EuclideanSpace.norm_sq_eq] at hs; simpa [Complex.norm_real] using hs
        nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin (m + 1) × Finset (Fin k)) ℂ).symm fun p => (s.1 p : ℂ))]⟩
      continuous_toFun := Continuous.subtype_mk ((EuclideanSpace.equiv _ ℂ).symm.continuous.comp <|
        continuous_pi fun p => Complex.continuous_ofReal.comp ((EuclideanSpace.proj p).continuous.comp continuous_subtype_val)) _ }
  principalTangentialHom _ _ (spinToSpinC k) (fun _ => rfl) ιℂ fun g s => Subtype.ext <| PiLp.ext fun ⟨j, S⟩ => by
    change ((cliffordRep false k g.1.1 _ S : ℝ) : ℂ) =
      (1 : ℂ) * ⟨cliffordRep false k g.1.1 ((EuclideanSpace.equiv _ ℝ).symm fun T => ((ιℂ s).1 (j, T)).re) S,
                 cliffordRep false k g.1.1 ((EuclideanSpace.equiv _ ℝ).symm fun T => ((ιℂ s).1 (j, T)).im) S⟩
    have hre0 : (EuclideanSpace.equiv (Finset (Fin k)) ℝ).symm (fun T => ((ιℂ s).1 (j, T)).re) =
        (EuclideanSpace.equiv (Finset (Fin k)) ℝ).symm fun T => s.1 (j, T) := PiLp.ext fun _ => rfl
    have him0 : (EuclideanSpace.equiv (Finset (Fin k)) ℝ).symm (fun T => ((ιℂ s).1 (j, T)).im) = 0 :=
      PiLp.ext fun _ => rfl
    rw [one_mul, hre0, him0, map_zero]; apply Complex.ext <;> simp

/-- Forgetful morphisms `normal Pin⁺ → O` and `normal Pin⁻ → O`. -/
def normalPinPlusToUnoriented (k N m : ℕ) :
    TangentialHom (normalPinPlusStructure k N m) (unorientedStructure k N) :=
  ⟨(normalPinPlusStructure k N m).map, fun _ => rfl⟩

def normalPinMinusToUnoriented (k N m : ℕ) :
    TangentialHom (normalPinMinusStructure k N m) (unorientedStructure k N) :=
  ⟨(normalPinMinusStructure k N m).map, fun _ => rfl⟩

/-! ### 4. Concrete Non-Vacuous Witness: `BSpin(1, n + 1, m) ≃ₜ S^n × ℝℙ^{2m + 1}` -/

private def finSpinorOneEquiv (m : ℕ) : Fin (m + 1) × Finset (Fin 1) ≃ Fin (2 * m + 2) :=
  let e1 : Finset (Fin 1) ≃ Fin 2 :=
    ⟨fun S => if S = ∅ then 0 else 1, fun i => if i = 0 then ∅ else {0}, fun S => by
      by_cases h : (0 : Fin 1) ∈ S
      · have : S = {0} := Finset.ext (fun a => by fin_cases a; simp [h]); subst this; decide
      · have : S = ∅ := Finset.ext (fun a => by fin_cases a; simp [h]); subst this; decide,
     fun i => by fin_cases i <;> decide⟩
  ((Equiv.refl (Fin (m + 1))).prodCongr e1).trans (finProdFinEquiv.trans (finCongr (by omega)))

/-- For `k = 1`, `BSpin(1, n + 1, m) ≃ₜ S^n × ℝℙ^{2m + 1}`, exhibiting the nontrivial `Bℤ₂ = ℝℙ^{2m+1}`
fiber over `Gr̃₁(ℝ^{n+1}) ≃ₜ S^n`. -/
def bSpinOneHomeomorphProdSphereRP (n m : ℕ) :
    (spinStructure 1 (n + 1) m).B ≃ₜ SmoothSphere n × RealProjManifold (2 * m + 1) := by
  let eIdx := finSpinorOneEquiv m
  let linIso : EuclideanSpace ℝ (Fin (m + 1) × Finset (Fin 1)) ≃ EuclideanSpace ℝ (Fin (2 * m + 2)) :=
    { toFun := fun u => (EuclideanSpace.equiv _ ℝ).symm fun i => u (eIdx.symm i)
      invFun := fun v => (EuclideanSpace.equiv _ ℝ).symm fun p => v (eIdx p)
      left_inv := fun u => PiLp.ext fun p => by simp
      right_inv := fun v => PiLp.ext fun i => by simp }
  have hnorm : ∀ u, ‖linIso u‖ = ‖u‖ := fun u => by
    have hsq : ‖linIso u‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp eIdx]
      exact Finset.sum_congr rfl fun p _ => by simp [linIso]
    nlinarith [norm_nonneg (linIso u), norm_nonneg u]
  let sphEquiv : RealSpinorSphere 1 (m + 1) ≃ₜ SmoothSphere (2 * m + 1) :=
    { toFun := fun s => ⟨linIso s.1, by rw [mem_sphere_zero_iff_norm, hnorm]; exact mem_sphere_zero_iff_norm.mp s.2⟩
      invFun := fun y => ⟨linIso.symm y.1, by
        rw [mem_sphere_zero_iff_norm, ← hnorm (linIso.symm y.1), linIso.apply_symm_apply]
        exact mem_sphere_zero_iff_norm.mp y.2⟩
      left_inv := fun s => Subtype.ext (linIso.symm_apply_apply s.1)
      right_inv := fun y => Subtype.ext (linIso.apply_symm_apply y.1)
      continuous_toFun := continuous_induced_rng.mpr ((EuclideanSpace.equiv _ ℝ).symm.continuous.comp <|
        continuous_pi fun i => (EuclideanSpace.proj (eIdx.symm i)).continuous.comp continuous_subtype_val)
      continuous_invFun := continuous_induced_rng.mpr ((EuclideanSpace.equiv _ ℝ).symm.continuous.comp <|
        continuous_pi fun p => (EuclideanSpace.proj (eIdx p)).continuous.comp continuous_subtype_val) }
  have hspin1 : ∀ g : SpinGroup 1, g = 1 ∨ g = -1 := fun g => by
    rw [← spinToSO_eq_one_iff]; apply Subtype.ext; ext i j; fin_cases i; fin_cases j
    simpa [Matrix.det_fin_one] using (Matrix.mem_specialOrthogonalGroup_iff.mp (spinToSO 1 g).2).2
  have hsph_neg : ∀ s, sphEquiv ((-1 : SpinGroup 1) • s) = -(sphEquiv s) := fun s =>
    Subtype.ext <| PiLp.ext fun i => by
      change cliffordRep false 1 (-1) ((EuclideanSpace.equiv _ ℝ).symm fun T => s.1 ((eIdx.symm i).1, T))
        (eIdx.symm i).2 = -(s.1 (eIdx.symm i)); simp
  have htriv : soToOrthogonal 1 (spinToSO 1 (-1)) = 1 := by
    rw [(spinToSO_eq_one_iff (k := 1) (-1)).mpr (Or.inr rfl), map_one]
  let toSn : Stiefel 1 (n + 1) ≃ₜ SmoothSphere n :=
    { toFun := fun F => orientedGrassmannianOneHomeomorphSphere n (Quotient.mk _ F)
      invFun := fun x => ⟨(fun i _ => x.1 i : Matrix (Fin (n + 1)) (Fin 1) ℝ), by
        ext a b; fin_cases a; fin_cases b; change ∑ i : Fin (n + 1), x.1 i * x.1 i = 1
        have h := congrArg (· ^ 2) (mem_sphere_zero_iff_norm.mp x.2)
        rw [EuclideanSpace.norm_sq_eq] at h; simpa [sq] using h⟩
      left_inv := fun F => Subtype.ext (by ext i a; fin_cases a; rfl)
      right_inv := fun x => Subtype.ext (PiLp.ext fun _ => rfl)
      continuous_toFun := (orientedGrassmannianOneHomeomorphSphere n).continuous.comp continuous_quotient_mk'
      continuous_invFun := continuous_induced_rng.mpr (continuous_matrix fun i _ =>
        (EuclideanSpace.proj i).continuous.comp continuous_subtype_val) }
  let fwd : (spinStructure 1 (n + 1) m).B → SmoothSphere n × RealProjManifold (2 * m + 1) :=
    Quotient.lift (fun p => (toSn p.frame, rpProj (2 * m + 1) (sphEquiv p.fiber))) fun _ p₂ ⟨g, hg⟩ => by
      dsimp only at hg; rw [← hg]
      rcases hspin1 g with rfl | rfl
      · simp [one_smul]
      · refine Prod.ext (by change toSn (soToOrthogonal 1 (spinToSO 1 (-1)) • p₂.frame) = _; rw [htriv, one_smul]) ?_
        change rpProj (2 * m + 1) (sphEquiv ((-1 : SpinGroup 1) • p₂.fiber)) = _; rw [hsph_neg, rpProj_neg]
  have hfwd_cont : Continuous fwd :=
    ((toSn.continuous.comp (continuous_fst.comp principalTotalHomeoProd.continuous)).prodMk
      ((continuous_rpProj _).comp (sphEquiv.continuous.comp (continuous_snd.comp principalTotalHomeoProd.continuous)))).quotient_lift _
  have hfwd_inj : Function.Injective fwd := fun a b hab => by
    induction a using Quotient.inductionOn with
    | h p₁ => induction b using Quotient.inductionOn with
      | h p₂ =>
        have hF : p₁.frame = p₂.frame := toSn.injective (congrArg Prod.fst hab)
        rcases rpProj_eq_iff.mp (congrArg Prod.snd hab) with hpos | hneg
        · exact Quotient.sound ⟨1, by
            dsimp only; rw [one_smul]; exact principalTotalEquivProd.injective (Prod.ext hF.symm (sphEquiv.injective hpos).symm)⟩
        · exact Quotient.sound ⟨-1, principalTotalEquivProd.injective <| Prod.ext
            (by change soToOrthogonal 1 (spinToSO 1 (-1)) • p₂.frame = p₁.frame; rw [htriv, one_smul, hF])
            (sphEquiv.injective ((hsph_neg p₂.fiber).trans (by rw [← hneg]; rfl)))⟩
  have hfwd_surj : Function.Surjective fwd := fun ⟨x, q⟩ => by
    obtain ⟨y, rfl⟩ := Quotient.mk_surjective q
    exact ⟨Quotient.mk _ ⟨toSn.symm x, sphEquiv.symm y⟩,
      Prod.ext (toSn.apply_symm_apply x) (congrArg (rpProj _) (sphEquiv.apply_symm_apply y))⟩
  have : CompactSpace (spinStructure 1 (n + 1) m).B := instCompactSpacePrincipalClassifyingSpace
  exact hfwd_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fwd ⟨hfwd_inj, hfwd_surj⟩)

/-- Sanity check: `Mθ` stabilization applies uniformly to all classical tangential structures. -/
example (k N m : ℕ) :
    Mθ (spincStructure k N m).stabilize ≃ₜ
      ReducedSuspension (Mθ (spincStructure k N m)) (mthetaBase (spincStructure k N m)) :=
  (spincStructure k N m).mthetaStabilizeHomeomorph

end SymmetryPhysics.Topology.GeometricBordism.Tangential
