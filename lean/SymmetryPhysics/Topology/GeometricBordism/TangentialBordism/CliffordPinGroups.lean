/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Circle
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.CliffordSupercenterAndDet
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.TangentialStructure

/-!
# Compact Topological Groups `Pin⁺(k)`, `Pin⁻(k)`, `Spin(k)`, and `Spinᶜ(k)`

Building on `CliffordSpinorAlgebra` and `CliffordSupercenterAndDet`, this module constructs the
compact Hausdorff topological groups `Pin⁺(k)`, `Pin⁻(k)`, `Spin(k)`, and `Spinᶜ(k)` together with
their continuous twisted adjoint homomorphisms onto `O(k)` and `SO(k)`:

1. **`PinGroup b k` (`PinPlus k`, `PinMinus k`):** `Group`, `IsTopologicalGroup`, `CompactSpace`,
   `T2Space`, continuous twisted adjoint homomorphism `pinToOrthogonal b k : PinGroup b k →* O(k)`
   with exact kernel `{+1, -1}` (`pinToOrthogonal_eq_one_iff`) and exact determinant sign
   (`det_pinToOrthogonal_eq`: `+1` on even elements, `-1` on odd elements).
2. **`SpinGroup k := {g : PinMinus k // involute g.1 = g.1}`:** `Group`, `IsTopologicalGroup`,
   `CompactSpace`, `T2Space`, continuous double cover `spinToSO k : SpinGroup k →* SO(k)` with
   exact kernel `{+1, -1}` (`spinToSO_eq_one_iff`) and inclusion `spinToPinMinus k`.
3. **`SpinCGroup k := (SpinGroup k × Circle) ⧸ {(1, 1), (-1, -1)}`:** `CompactSpace`, `T2Space`,
   continuous homomorphism `spincToSO k : SpinCGroup k →* SO(k)` and inclusion
   `spinToSpinC k : SpinGroup k →* SpinCGroup k`.
-/

noncomputable section

open Matrix Set Metric Topology CliffordAlgebra
open scoped RealInnerProductSpace

namespace SymmetryPhysics.Topology.GeometricBordism.Tangential

open SymmetryPhysics.Topology.GeometricBordism.Thom

/-! ### 1. `PinGroup b k` (`Pin⁺(k)` and `Pin⁻(k)`) -/

/-- Algebraic defining predicate of `PinGroup b k` inside `RealClifford b k`. -/
def isPinElem (b : Bool) (k : ℕ) (g : RealClifford b k) : Prop :=
  (involute g = g ∨ involute g = -g) ∧
  cliffAdj b g * g = 1 ∧
  g * cliffAdj b g = 1 ∧
  ∀ v : Fin k → ℝ, involute g * ι (euclidQuadForm (pinSign b) k) v * cliffAdj b g ∈
    LinearMap.range (ι (euclidQuadForm (pinSign b) k))

/-- `PinGroup true k = Pin⁺(k)` and `PinGroup false k = Pin⁻(k)`. -/
abbrev PinGroup (b : Bool) (k : ℕ) : Type := {g : RealClifford b k // isPinElem b k g}
abbrev PinPlus (k : ℕ) : Type := PinGroup true k
abbrev PinMinus (k : ℕ) : Type := PinGroup false k

/-- Coordinate extraction `v i` from `ι v` via `cliffordEquivSpinor`. -/
lemma cliffordEquivSpinor_ι_singleton (b : Bool) {k : ℕ} (v : Fin k → ℝ) (i : Fin k) :
    cliffordEquivSpinor b k (ι (euclidQuadForm (pinSign b) k) v) {i} = v i := by
  have hv : v = ∑ j : Fin k, v j • Pi.single j (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  simp only [map_smul, map_sum, cliffordEquivSpinor, LinearEquiv.coe_ofLinearMap,
    cliffordToSpinor, LinearMap.coe_mk, AddHom.coe_mk, cliffordRep_ι_single,
    WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i]
  · have hfilt : ({i} : Finset (Fin k)).filter (· < i) = ∅ := by simp
    simp [gammaOp, vacSpinor, flipSign, hfilt]
  · intro j _ hji
    have : (gammaOp b j (vacSpinor k)) {i} = 0 := by
      change flipSign {i} j * _ = 0
      rw [if_neg (by simp [hji] : j ∉ ({i} : Finset (Fin k)))]; simp [vacSpinor]
    rw [this, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma cliffordEquivSpinor_algebraMap_empty (b : Bool) {k : ℕ} (r : ℝ) :
    cliffordEquivSpinor b k (algebraMap ℝ (RealClifford b k) r) ∅ = r := by
  have := congrArg (fun f : Module.End ℝ (SpinorSpace k) => f (vacSpinor k) ∅)
    (AlgHom.commutes (cliffordRep b k) r)
  simp only [cliffordEquivSpinor, LinearEquiv.coe_ofLinearMap, cliffordToSpinor, LinearMap.coe_mk,
    AddHom.coe_mk, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply,
    vacSpinor, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, ↓reduceIte, mul_one] at this ⊢
  exact this

instance instGroupPinGroup (b : Bool) (k : ℕ) : Group (PinGroup b k) where
  one := ⟨1, ⟨Or.inl (map_one _), by simp [cliffAdj_one], by simp [cliffAdj_one],
    fun v => ⟨v, by simp [cliffAdj_one]⟩⟩⟩
  mul g h := ⟨g.1 * h.1, by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases g.2.1 with hg | hg <;> rcases h.2.1 with hh | hh
      · exact Or.inl (by simp [map_mul, hg, hh])
      · exact Or.inr (by simp [map_mul, hg, hh])
      · exact Or.inr (by simp [map_mul, hg, hh])
      · exact Or.inl (by simp [map_mul, hg, hh])
    · rw [cliffAdj_mul, mul_assoc, ← mul_assoc (cliffAdj b g.1), g.2.2.1, one_mul, h.2.2.1]
    · rw [cliffAdj_mul, mul_assoc, ← mul_assoc h.1, h.2.2.2.1, one_mul, g.2.2.2.1]
    · intro v; obtain ⟨w, hw⟩ := h.2.2.2.2 v; obtain ⟨u, hu⟩ := g.2.2.2.2 w
      refine ⟨u, ?_⟩
      calc ι (euclidQuadForm (pinSign b) k) u
          = involute g.1 * ι (euclidQuadForm (pinSign b) k) w * cliffAdj b g.1 := hu
        _ = involute g.1 * (involute h.1 * ι (euclidQuadForm (pinSign b) k) v * cliffAdj b h.1) * cliffAdj b g.1 := by
            rw [hw]
        _ = involute (g.1 * h.1) * ι (euclidQuadForm (pinSign b) k) v * cliffAdj b (g.1 * h.1) := by
            rw [map_mul, cliffAdj_mul]; simp only [mul_assoc]⟩
  inv g := ⟨cliffAdj b g.1, by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rcases g.2.1 with hg | hg
      · exact Or.inl (by rw [← cliffAdj_involute, hg])
      · exact Or.inr (by rw [← cliffAdj_involute, hg, map_neg])
    · rw [cliffAdj_cliffAdj]; exact g.2.2.2.1
    · rw [cliffAdj_cliffAdj]; exact g.2.2.1
    · intro v
      have hε : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ involute g.1 = ε • g.1 :=
        g.2.1.elim (fun h => ⟨1, Or.inl rfl, by simpa using h⟩)
          (fun h => ⟨-1, Or.inr rfl, by simpa using h⟩)
      rcases hε with ⟨ε, hε1, hεg⟩
      have hεsq : ε * ε = 1 := hε1.elim (fun h => by simp [h]) (fun h => by simp [h])
      have hι_inj : Function.Injective (ι (euclidQuadForm (pinSign b) k)) := fun w₁ w₂ hw => by
        funext i; have := congrArg (fun z => cliffordEquivSpinor b k z {i}) hw
        rwa [cliffordEquivSpinor_ι_singleton, cliffordEquivSpinor_ι_singleton] at this
      have hlin : Function.Injective (fun w : Fin k → ℝ =>
          involute g.1 * ι (euclidQuadForm (pinSign b) k) w * cliffAdj b g.1) := fun w₁ w₂ hw => by
        refine hι_inj ?_
        have := congrArg (fun z => ε • (cliffAdj b g.1 * z * g.1)) hw
        simp only [hεg, smul_mul_assoc, mul_smul_comm, smul_smul, hεsq, one_smul,
          ← mul_assoc, g.2.2.1, one_mul] at this
        simpa [mul_assoc, g.2.2.1] using this
      let T : (Fin k → ℝ) →ₗ[ℝ] (Fin k → ℝ) :=
        { toFun := fun w => Classical.choose (g.2.2.2.2 w)
          map_add' := fun w₁ w₂ => hι_inj (by
            have h1 := Classical.choose_spec (g.2.2.2.2 w₁)
            have h2 := Classical.choose_spec (g.2.2.2.2 w₂)
            have h3 := Classical.choose_spec (g.2.2.2.2 (w₁ + w₂))
            calc ι (euclidQuadForm (pinSign b) k) (Classical.choose (g.2.2.2.2 (w₁ + w₂)))
                = involute g.1 * ι (euclidQuadForm (pinSign b) k) (w₁ + w₂) * cliffAdj b g.1 := h3
              _ = involute g.1 * ι (euclidQuadForm (pinSign b) k) w₁ * cliffAdj b g.1 +
                  involute g.1 * ι (euclidQuadForm (pinSign b) k) w₂ * cliffAdj b g.1 := by
                  rw [map_add, mul_add, add_mul]
              _ = ι (euclidQuadForm (pinSign b) k) (Classical.choose (g.2.2.2.2 w₁) +
                    Classical.choose (g.2.2.2.2 w₂)) := by rw [map_add, h1, h2])
          map_smul' := fun c w => hι_inj (by
            have h1 := Classical.choose_spec (g.2.2.2.2 w)
            have h2 := Classical.choose_spec (g.2.2.2.2 (c • w))
            simp only [RingHom.id_apply]
            calc ι (euclidQuadForm (pinSign b) k) (Classical.choose (g.2.2.2.2 (c • w)))
                = involute g.1 * ι (euclidQuadForm (pinSign b) k) (c • w) * cliffAdj b g.1 := h2
              _ = c • (involute g.1 * ι (euclidQuadForm (pinSign b) k) w * cliffAdj b g.1) := by
                  rw [map_smul, mul_smul_comm, smul_mul_assoc]
              _ = ι (euclidQuadForm (pinSign b) k) (c • Classical.choose (g.2.2.2.2 w)) := by
                  rw [map_smul, h1]) }
      have hT_inj : Function.Injective T := fun w₁ w₂ h => hlin (by
        have h1 := Classical.choose_spec (g.2.2.2.2 w₁)
        have h2 := Classical.choose_spec (g.2.2.2.2 w₂)
        change involute g.1 * ι _ w₁ * cliffAdj b g.1 = involute g.1 * ι _ w₂ * cliffAdj b g.1
        rw [← h1, ← h2]; exact congrArg _ h)
      obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.mp hT_inj v
      refine ⟨w, ?_⟩
      have hspec := Classical.choose_spec (g.2.2.2.2 w)
      change ι (euclidQuadForm (pinSign b) k) (T w) = _ at hspec; rw [hw] at hspec
      rw [← cliffAdj_involute, hεg, map_smul, cliffAdj_cliffAdj, hspec, hεg]
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, hεsq, one_smul, ← mul_assoc, g.2.2.1, one_mul]
      simp only [mul_assoc, g.2.2.1, mul_one]⟩
  mul_assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)
  one_mul _ := Subtype.ext (one_mul _)
  mul_one _ := Subtype.ext (mul_one _)
  inv_mul_cancel a := Subtype.ext a.2.2.1

instance instNegPinGroup (b : Bool) (k : ℕ) : Neg (PinGroup b k) where
  neg g := ⟨-g.1, ⟨g.2.1.elim (fun h => Or.inl (by simp [h])) (fun h => Or.inr (by simp [h])),
    by simp [g.2.2.1], by simp [g.2.2.2.1], fun v => by
      obtain ⟨w, hw⟩ := g.2.2.2.2 v; exact ⟨w, by simp [hw]⟩⟩⟩

/-- Every `g ∈ PinGroup b k` acts by an exact linear isometry on `SpinorSpace k`. -/
lemma norm_cliffordRep_pin (b : Bool) {k : ℕ} (g : PinGroup b k) (u : SpinorSpace k) :
    ‖cliffordRep b k g.1 u‖ = ‖u‖ := by
  have hsq : ‖cliffordRep b k g.1 u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_cliffordRep_left,
      ← Module.End.mul_apply, ← map_mul, g.2.2.1, map_one, Module.End.one_apply]
  nlinarith [norm_nonneg (cliffordRep b k g.1 u), norm_nonneg u]

instance instIsTopologicalGroupPinGroup (b : Bool) (k : ℕ) : IsTopologicalGroup (PinGroup b k) where
  continuous_mul := ((continuous_mul_realClifford b k).comp
    (continuous_subtype_val.prodMap continuous_subtype_val)).subtype_mk _
  continuous_inv := ((continuous_endo_realClifford b (cliffAdj b)).comp continuous_subtype_val).subtype_mk _

instance instCompactSpacePinGroup (b : Bool) (k : ℕ) : CompactSpace (PinGroup b k) := by
  have hclosed : IsClosed {g : RealClifford b k | isPinElem b k g} := by
    have h1 : IsClosed {g : RealClifford b k | involute g = g ∨ involute g = -g} :=
      (isClosed_eq (continuous_endo_realClifford b involute.toLinearMap) continuous_id).union
        (isClosed_eq (continuous_endo_realClifford b involute.toLinearMap)
          (continuous_endo_realClifford b (-LinearMap.id)))
    have h2 : IsClosed {g : RealClifford b k | cliffAdj b g * g = 1} :=
      isClosed_eq ((continuous_mul_realClifford b k).comp
        ((continuous_endo_realClifford b (cliffAdj b)).prodMk continuous_id)) continuous_const
    have h3 : IsClosed {g : RealClifford b k | g * cliffAdj b g = 1} :=
      isClosed_eq ((continuous_mul_realClifford b k).comp
        (continuous_id.prodMk (continuous_endo_realClifford b (cliffAdj b)))) continuous_const
    have hrange : IsClosed (LinearMap.range (ι (euclidQuadForm (pinSign b) k)) : Set (RealClifford b k)) := by
      let W : Submodule ℝ (SpinorSpace k) :=
        (LinearMap.range (ι (euclidQuadForm (pinSign b) k))).map (cliffordEquivSpinor b k).toLinearMap
      have heq : (LinearMap.range (ι (euclidQuadForm (pinSign b) k)) : Set (RealClifford b k)) =
          cliffordHomeoSpinor b k ⁻¹' (W : Set (SpinorSpace k)) := by
        ext x; simp [W, cliffordHomeoSpinor]
      rw [heq]; exact (Submodule.closed_of_finiteDimensional W).preimage (cliffordHomeoSpinor b k).continuous
    have h4 : IsClosed {g : RealClifford b k |
        ∀ v : Fin k → ℝ, involute g * ι (euclidQuadForm (pinSign b) k) v * cliffAdj b g ∈
          LinearMap.range (ι (euclidQuadForm (pinSign b) k))} := by
      rw [show {g : RealClifford b k | ∀ v, _} = ⋂ v : Fin k → ℝ,
          {g | involute g * ι (euclidQuadForm (pinSign b) k) v * cliffAdj b g ∈
            LinearMap.range (ι (euclidQuadForm (pinSign b) k))} by ext; simp]
      refine isClosed_iInter fun v => hrange.preimage ?_
      exact (continuous_mul_realClifford b k).comp
        (((continuous_mul_realClifford b k).comp
          ((continuous_endo_realClifford b involute.toLinearMap).prodMk continuous_const)).prodMk
          (continuous_endo_realClifford b (cliffAdj b)))
    exact h1.inter (h2.inter (h3.inter h4))
  have hsub : {g : RealClifford b k | isPinElem b k g} ⊆
      (cliffordHomeoSpinor b k) ⁻¹' Metric.sphere (0 : SpinorSpace k) 1 := fun g hg => by
    rw [Set.mem_preimage, Metric.mem_sphere, dist_zero_right]
    change ‖cliffordRep b k g (vacSpinor k)‖ = 1
    rw [norm_cliffordRep_pin b ⟨g, hg⟩, vacSpinor]; simp
  exact isCompact_iff_compactSpace.mp
    (((cliffordHomeoSpinor b k).isClosedEmbedding.isCompact_preimage
      (isCompact_sphere _ _)).of_isClosed_subset hclosed hsub)

/-! ### 2. Twisted Adjoint Homomorphism `PinGroup b k →* O(k)`, Exact Kernel, and Determinant Sign -/

/-- Twisted adjoint homomorphism `Ad̃ : PinGroup b k →* O(k)`. -/
def pinToOrthogonal (b : Bool) (k : ℕ) : PinGroup b k →* Matrix.orthogonalGroup (Fin k) ℝ where
  toFun g :=
    let M : Matrix (Fin k) (Fin k) ℝ := fun i j =>
      cliffordEquivSpinor b k
        (involute g.1 * ι (euclidQuadForm (pinSign b) k) (Pi.single j 1) * cliffAdj b g.1) {i}
    have hM_mulVec : ∀ v : Fin k → ℝ,
        ι (euclidQuadForm (pinSign b) k) (M *ᵥ v) =
          involute g.1 * ι (euclidQuadForm (pinSign b) k) v * cliffAdj b g.1 := fun v => by
      obtain ⟨w, hw⟩ := g.2.2.2.2 v
      suffices h : M *ᵥ v = w by rw [h, hw]
      funext i
      have hvw : v = ∑ j : Fin k, v j • Pi.single j (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [← cliffordEquivSpinor_ι_singleton b w i, hw]
      conv_rhs => rw [hvw, map_sum]
      simp only [map_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
        map_sum, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, M]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hQ : ∀ v : Fin k → ℝ, ∑ i : Fin k, (M *ᵥ v) i * (M *ᵥ v) i = ∑ i : Fin k, v i * v i := fun v => by
      have hsq : ι (euclidQuadForm (pinSign b) k) (M *ᵥ v) *
          ι (euclidQuadForm (pinSign b) k) (M *ᵥ v) =
          algebraMap ℝ _ (euclidQuadForm (pinSign b) k v) := by
        rw [hM_mulVec]
        rcases g.2.1 with hg | hg
        · calc (involute g.1 * ι _ v * cliffAdj b g.1) * (involute g.1 * ι _ v * cliffAdj b g.1)
              = g.1 * ι _ v * (cliffAdj b g.1 * g.1) * ι _ v * cliffAdj b g.1 := by rw [hg]; simp only [mul_assoc]
            _ = g.1 * (ι _ v * ι _ v) * cliffAdj b g.1 := by rw [g.2.2.1, mul_one]; simp only [mul_assoc]
            _ = algebraMap ℝ _ (euclidQuadForm (pinSign b) k v) := by
                rw [CliffordAlgebra.ι_sq_scalar, ← Algebra.commutes, mul_assoc, g.2.2.2.1, mul_one]
        · calc (involute g.1 * ι _ v * cliffAdj b g.1) * (involute g.1 * ι _ v * cliffAdj b g.1)
              = (-g.1) * ι _ v * (cliffAdj b g.1 * (-g.1)) * ι _ v * cliffAdj b g.1 := by rw [hg]; simp only [mul_assoc]
            _ = g.1 * (ι _ v * ι _ v) * cliffAdj b g.1 := by
                simp only [mul_neg, neg_mul, neg_neg, g.2.2.1, mul_one, mul_assoc]
            _ = algebraMap ℝ _ (euclidQuadForm (pinSign b) k v) := by
                rw [CliffordAlgebra.ι_sq_scalar, ← Algebra.commutes, mul_assoc, g.2.2.2.1, mul_one]
      rw [CliffordAlgebra.ι_sq_scalar] at hsq
      have hscalar := congrArg (fun z => cliffordEquivSpinor b k z ∅) hsq
      rw [cliffordEquivSpinor_algebraMap_empty, cliffordEquivSpinor_algebraMap_empty] at hscalar
      exact mul_left_cancel₀ (pinSign_ne_zero b) hscalar
    ⟨M, (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mpr <| by
      ext i j
      let ei : Fin k → ℝ := Pi.single i 1
      let ej : Fin k → ℝ := Pi.single j 1
      have hpol := hQ (ei + ej); have hi := hQ ei; have hj := hQ ej
      have h1 : ∀ u : Fin k → ℝ, ∑ r : Fin k, (M *ᵥ u) r * (M *ᵥ u) r =
          dotProduct u ((Mᵀ * M) *ᵥ u) := fun u => by
        rw [← Matrix.mulVec_mulVec, ← dotProduct_mulVec_left]; rfl
      rw [h1] at hpol hi hj
      simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct] at hpol
      have hsym : dotProduct ei ((Mᵀ * M) *ᵥ ej) = dotProduct ej ((Mᵀ * M) *ᵥ ei) := by
        rw [← Matrix.mulVec_mulVec, ← dotProduct_mulVec_left, ← Matrix.mulVec_mulVec,
          ← dotProduct_mulVec_left, dotProduct_comm]
      have hdot_e : ∀ a c : Fin k, dotProduct (Pi.single a (1 : ℝ)) ((Mᵀ * M) *ᵥ Pi.single c 1) =
          (Mᵀ * M) a c := fun a c => by simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      have hrhs : ∑ r : Fin k, (ei + ej) r * (ei + ej) r - ∑ r : Fin k, ei r * ei r -
          ∑ r : Fin k, ej r * ej r = 2 * (1 : Matrix (Fin k) (Fin k) ℝ) i j := by
        simp only [Pi.add_apply, ← Finset.sum_sub_distrib, Matrix.one_apply]
        calc ∑ r : Fin k, ((ei r + ej r) * (ei r + ej r) - ei r * ei r - ej r * ej r)
            = 2 * ∑ r : Fin k, ei r * ej r := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = 2 * if i = j then 1 else 0 := by
              congr 1; rw [Finset.sum_eq_single i]
              · simp [ei, ej, Pi.single_apply]
              · intro r _ hri; simp [ei, Pi.single_eq_of_ne hri]
              · intro h; exact absurd (Finset.mem_univ i) h
      have hMij : dotProduct ei ((Mᵀ * M) *ᵥ ej) = (Mᵀ * M) i j := hdot_e i j
      have hMji : dotProduct ej ((Mᵀ * M) *ᵥ ei) = (Mᵀ * M) j i := hdot_e j i
      have hMii : dotProduct ei ((Mᵀ * M) *ᵥ ei) = (Mᵀ * M) i i := hdot_e i i
      have hMjj : dotProduct ej ((Mᵀ * M) *ᵥ ej) = (Mᵀ * M) j j := hdot_e j j
      linarith⟩
  map_one' := Subtype.ext <| by
    ext i j; change cliffordEquivSpinor b k (involute 1 * ι _ (Pi.single j 1) * cliffAdj b 1) {i} = _
    rw [map_one, cliffAdj_one, one_mul, mul_one, cliffordEquivSpinor_ι_singleton]
    simp [Pi.single_apply, Matrix.one_apply]
  map_mul' g h := Subtype.ext <| by
    ext i j
    change cliffordEquivSpinor b k (involute (g.1 * h.1) * ι _ (Pi.single j 1) * cliffAdj b (g.1 * h.1)) {i} =
      ∑ l : Fin k, _ * _
    obtain ⟨w, hw⟩ := h.2.2.2.2 (Pi.single j 1)
    have hwc : ∀ l, cliffordEquivSpinor b k (involute h.1 * ι _ (Pi.single j 1) * cliffAdj b h.1) {l} = w l :=
      fun l => by rw [← hw, cliffordEquivSpinor_ι_singleton]
    rw [show involute (g.1 * h.1) * ι _ (Pi.single j 1) * cliffAdj b (g.1 * h.1) =
        involute g.1 * ι _ w * cliffAdj b g.1 by rw [map_mul, cliffAdj_mul, hw]; simp only [mul_assoc]]
    have hw_exp : w = ∑ l : Fin k, w l • Pi.single l (1 : ℝ) := by
      ext l; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hw_exp, map_sum]
    simp only [map_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      map_sum, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun l _ => by rw [hwc l, mul_comm]

lemma continuous_pinToOrthogonal (b : Bool) (k : ℕ) : Continuous (pinToOrthogonal b k) :=
  Continuous.subtype_mk (continuous_matrix fun i _ =>
    ((EuclideanSpace.proj ({i} : Finset (Fin k))).continuous.comp (cliffordHomeoSpinor b k).continuous).comp <|
      (continuous_mul_realClifford b k).comp
        (((continuous_mul_realClifford b k).comp
          (((continuous_endo_realClifford b involute.toLinearMap).comp continuous_subtype_val).prodMk
            continuous_const)).prodMk
          ((continuous_endo_realClifford b (cliffAdj b)).comp continuous_subtype_val))) _

lemma pinToOrthogonal_mulVec (b : Bool) {k : ℕ} (g : PinGroup b k) (v : Fin k → ℝ) :
    ι (euclidQuadForm (pinSign b) k) ((pinToOrthogonal b k g).1 *ᵥ v) =
      involute g.1 * ι (euclidQuadForm (pinSign b) k) v * cliffAdj b g.1 := by
  obtain ⟨w, hw⟩ := g.2.2.2.2 v
  suffices h : (pinToOrthogonal b k g).1 *ᵥ v = w by rw [h, hw]
  funext i
  have hvw : v = ∑ j : Fin k, v j • Pi.single j (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [← cliffordEquivSpinor_ι_singleton b w i, hw]
  conv_rhs => rw [hvw, map_sum]
  simp only [map_smul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    map_sum, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, pinToOrthogonal, MonoidHom.coe_mk, OneHom.coe_mk]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Exact kernel of `pinToOrthogonal b k` is `{+1, -1}`. -/
lemma pinToOrthogonal_eq_one_iff (b : Bool) {k : ℕ} (g : PinGroup b k) :
    pinToOrthogonal b k g = 1 ↔ g = 1 ∨ g = -1 := by
  constructor
  · intro h
    have hcomm : ∀ v : Fin k → ℝ,
        involute g.1 * ι (euclidQuadForm (pinSign b) k) v =
          ι (euclidQuadForm (pinSign b) k) v * g.1 := fun v => by
      have h1 := pinToOrthogonal_mulVec b g v
      rw [h, OneMemClass.coe_one, Matrix.one_mulVec] at h1
      have := congrArg (· * g.1) h1.symm
      simpa [mul_assoc, g.2.2.1] using this
    obtain ⟨c, hc⟩ := eq_algebraMap_of_supercomm hcomm
    have hcsq : c * c = 1 := by
      have h1 := g.2.2.1; rw [hc, cliffAdj_algebraMap, ← map_mul] at h1
      have := congrArg (fun z => cliffordEquivSpinor b k z ∅) h1
      rw [cliffordEquivSpinor_algebraMap_empty,
        show (1 : RealClifford b k) = algebraMap ℝ _ 1 from (map_one _).symm,
        cliffordEquivSpinor_algebraMap_empty] at this
      exact this
    rcases mul_self_eq_one_iff.mp hcsq with rfl | rfl
    · exact Or.inl (Subtype.ext (by change g.1 = 1; simpa using hc))
    · exact Or.inr (Subtype.ext (by change g.1 = -1; simpa using hc))
  · rintro (rfl | rfl)
    · exact map_one _
    · apply Subtype.ext; ext i j
      change cliffordEquivSpinor b k (involute (-1) * ι _ (Pi.single j 1) * cliffAdj b (-1)) {i} = _
      simp [cliffAdj_one, cliffordEquivSpinor_ι_singleton, Pi.single_apply, Matrix.one_apply]

/-- Determinant sign of `pinToOrthogonal`: `+1` on even elements, `-1` on odd elements. -/
lemma det_pinToOrthogonal_eq (b : Bool) {k : ℕ} (g : PinGroup b k) (ε : ℝ) (hε1 : ε = 1 ∨ ε = -1)
    (hinv : involute g.1 = ε • g.1) : (pinToOrthogonal b k g).1.det = ε := by
  let T := (pinToOrthogonal b k g).1
  let ω : RealClifford b k := cliffBasis b Finset.univ
  have hεsq : ε * ε = 1 := hε1.elim (fun h => by simp [h]) (fun h => by simp [h])
  have hT_vec : ∀ j : Fin k,
      g.1 * ι (euclidQuadForm (pinSign b) k) (Pi.single j 1) * cliffAdj b g.1 =
        ε • ι (euclidQuadForm (pinSign b) k) (fun i => T i j) := fun j => by
    have h1 := pinToOrthogonal_mulVec b g (Pi.single j 1)
    have hcol : T *ᵥ (Pi.single j 1) = fun i => T i j := by
      funext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hcol, hinv, smul_mul_assoc, smul_mul_assoc] at h1
    have := congrArg (ε • ·) h1.symm
    simpa [smul_smul, hεsq] using this
  have hprod_conj : g.1 * ω * cliffAdj b g.1 =
      (ε ^ k) • (List.finRange k).foldr
        (fun j acc => ι (euclidQuadForm (pinSign b) k) (fun i => T i j) * acc) 1 := by
    have hl : ∀ l : List (Fin k),
        g.1 * l.foldr (fun j acc => ι (euclidQuadForm (pinSign b) k) (Pi.single j 1) * acc) 1 *
          cliffAdj b g.1 =
        (ε ^ l.length) • l.foldr (fun j acc => ι (euclidQuadForm (pinSign b) k) (fun i => T i j) * acc) 1 := by
      intro l; induction l with
      | nil => simp [g.2.2.2.1]
      | cons a t ih =>
        let P := t.foldr (fun j acc => ι (euclidQuadForm (pinSign b) k) (Pi.single j 1) * acc) 1
        let Q := t.foldr (fun j acc => ι (euclidQuadForm (pinSign b) k) (fun i => T i j) * acc) 1
        change g.1 * (ι _ (Pi.single a 1) * P) * cliffAdj b g.1 = (ε ^ (t.length + 1)) • (ι _ (fun i => T i a) * Q)
        rw [pow_succ']
        calc g.1 * (ι _ (Pi.single a 1) * P) * cliffAdj b g.1
            = (g.1 * ι _ (Pi.single a 1) * cliffAdj b g.1) * (g.1 * P * cliffAdj b g.1) := by
              simp only [mul_assoc, ← mul_assoc (cliffAdj b g.1) g.1, g.2.2.1, one_mul]
          _ = (ε • ι _ (fun i => T i a)) * ((ε ^ t.length) • Q) := by rw [hT_vec a, ih]
          _ = (ε * ε ^ t.length) • (ι _ (fun i => T i a) * Q) := by rw [smul_mul_assoc, mul_smul_comm, smul_smul]
    have hω : ω = (List.finRange k).foldr
        (fun j acc => ι (euclidQuadForm (pinSign b) k) (Pi.single j 1) * acc) 1 := by simp [ω, cliffBasis]
    simpa [hω] using hl (List.finRange k)
  have hcomm_ω : g.1 * ω * cliffAdj b g.1 = (ε ^ (k - 1)) • ω := by
    suffices h : g.1 * ω = (ε ^ (k - 1)) • (ω * g.1) by
      rw [h, smul_mul_assoc, mul_assoc, g.2.2.2.1, mul_one]
    let u := cliffordEquivSpinor b k g.1
    have hg_eq : g.1 = ∑ S : Finset (Fin k), u S • cliffBasis b S :=
      ((cliffordEquivSpinor b k).symm_apply_apply g.1).symm
    have hpar : ∀ S : Finset (Fin k), (-1 : ℝ) ^ S.card ≠ ε → u S = 0 := fun S hne => by
      have hi := congrArg (fun z => cliffordEquivSpinor b k z S) hinv
      rw [hg_eq] at hi
      simp only [map_sum, map_smul, involute_cliffBasis, cliffordEquivSpinor,
        LinearEquiv.coe_ofLinearMap, cliffordToSpinor_cliffBasis, WithLp.ofLp_sum, Finset.sum_apply,
        PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hi
      exact (mul_eq_zero.mp (by linarith : ((-1 : ℝ) ^ S.card - ε) * u S = 0)).resolve_left
        (sub_ne_zero.mpr hne)
    rw [hg_eq, Finset.sum_mul, Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    by_cases hS : (-1 : ℝ) ^ S.card = ε
    · rw [smul_mul_assoc, mul_smul_comm, smul_smul, cliffBasis_mul_top, smul_smul]
      rw [show (-1 : ℝ) ^ ((k - 1) * S.card) = ε ^ (k - 1) by rw [mul_comm, pow_mul, hS], mul_comm]
    · simp [hpar S hS]
  have htop := congrArg (fun z => cliffordEquivSpinor b k z Finset.univ) (hprod_conj.symm.trans hcomm_ω)
  simp only [map_smul, PiLp.smul_apply, smul_eq_mul, cliffordTopForm_det] at htop
  have hω1 : cliffordEquivSpinor b k ω Finset.univ = 1 := by
    simp [ω, cliffordEquivSpinor, cliffordToSpinor_cliffBasis]
  rw [hω1, mul_one] at htop
  cases k with
  | zero =>
    rcases hε1 with rfl | rfl
    · exact Matrix.det_isEmpty
    · exfalso
      have hg_eq : g.1 = (cliffordEquivSpinor b 0 g.1 ∅) • cliffBasis b ∅ := by
        have h : g.1 = ∑ S : Finset (Fin 0), cliffordEquivSpinor b 0 g.1 S • cliffBasis b S :=
          ((cliffordEquivSpinor b 0).symm_apply_apply g.1).symm
        rw [Finset.sum_eq_single (∅ : Finset (Fin 0))] at h
        · exact h
        · intro S _ hS; exact absurd (Subsingleton.elim S ∅) hS
        · intro h'; exact absurd (Finset.mem_univ _) h'
      have hinv1 : involute g.1 = g.1 := by rw [hg_eq, map_smul, involute_cliffBasis]; simp
      have hneg : g.1 = -g.1 := by simpa [hinv1] using hinv
      have h0g : g.1 = 0 := by
        have hzero : cliffordEquivSpinor b 0 g.1 = 0 := PiLp.ext fun S => by
          have hs := congrArg (fun z => cliffordEquivSpinor b 0 z S) hneg
          rw [map_neg, PiLp.neg_apply] at hs; change _ = (0 : ℝ); linarith
        exact (cliffordEquivSpinor b 0).injective (by simpa using hzero)
      have h10 := g.2.2.1; rw [h0g, mul_zero] at h10
      have := congrArg (fun z => cliffordEquivSpinor b 0 z ∅) h10
      rw [map_zero, PiLp.zero_apply, show (1 : RealClifford b 0) = algebraMap ℝ _ 1 from (map_one _).symm,
        cliffordEquivSpinor_algebraMap_empty] at this
      norm_num at this
  | succ m =>
    have hpow_ne : ε ^ m ≠ 0 := pow_ne_zero m (hε1.elim (fun h => by simp [h]) (fun h => by simp [h]))
    simp only [Nat.add_sub_cancel, pow_succ] at htop
    have hεT : ε * T.det = 1 := mul_left_cancel₀ hpow_ne (by linarith)
    calc T.det = (ε * ε) * T.det := by rw [hεsq, one_mul]
      _ = ε * (ε * T.det) := by ring
      _ = ε := by rw [hεT, mul_one]

/-! ### 3. `SpinGroup k` and `SpinCGroup k` -/

/-- The compact Spin group `Spin(k) = Pin⁻(k) ∩ Cl⁰(ℝ^k)`. -/
abbrev SpinGroup (k : ℕ) : Type := {g : PinMinus k // involute g.1 = g.1}

instance instGroupSpinGroup (k : ℕ) : Group (SpinGroup k) where
  one := ⟨1, map_one _⟩
  mul g h := ⟨g.1 * h.1, by
    change involute (g.1.1 * h.1.1) = g.1.1 * h.1.1; rw [map_mul, g.2, h.2]⟩
  inv g := ⟨g.1⁻¹, by
    change involute (cliffAdj false g.1.1) = cliffAdj false g.1.1; rw [← cliffAdj_involute, g.2]⟩
  mul_assoc _ _ _ := Subtype.ext (mul_assoc _ _ _)
  one_mul _ := Subtype.ext (one_mul _)
  mul_one _ := Subtype.ext (mul_one _)
  inv_mul_cancel a := Subtype.ext (inv_mul_cancel a.1)

instance instNegSpinGroup (k : ℕ) : Neg (SpinGroup k) where
  neg g := ⟨-g.1, by change involute (-g.1.1) = -g.1.1; simp [g.2]⟩

instance instIsTopologicalGroupSpinGroup (k : ℕ) : IsTopologicalGroup (SpinGroup k) where
  continuous_mul := (continuous_mul.comp (continuous_subtype_val.prodMap continuous_subtype_val)).subtype_mk _
  continuous_inv := (continuous_inv.comp continuous_subtype_val).subtype_mk _

instance instCompactSpaceSpinGroup (k : ℕ) : CompactSpace (SpinGroup k) := by
  have hclosed : IsClosed {g : PinMinus k | involute g.1 = g.1} :=
    isClosed_eq ((continuous_endo_realClifford false involute.toLinearMap).comp continuous_subtype_val)
      continuous_subtype_val
  exact isCompact_iff_compactSpace.mp hclosed.isCompact

/-- Continuous inclusion `Spin(k) →* Pin⁻(k)`. -/
def spinToPinMinus (k : ℕ) : SpinGroup k →* PinMinus k where
  toFun := Subtype.val
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Continuous double-covering homomorphism `Spin(k) →* SO(k)`. -/
def spinToSO (k : ℕ) : SpinGroup k →* Matrix.specialOrthogonalGroup (Fin k) ℝ where
  toFun g := ⟨(pinToOrthogonal false k g.1).1, (pinToOrthogonal false k g.1).2,
    det_pinToOrthogonal_eq false g.1 1 (Or.inl rfl) (by simpa using g.2)⟩
  map_one' := Subtype.ext (congrArg (Subtype.val : Matrix.orthogonalGroup (Fin k) ℝ → _)
    (map_one (pinToOrthogonal false k)))
  map_mul' g h := Subtype.ext (congrArg (Subtype.val : Matrix.orthogonalGroup (Fin k) ℝ → _)
    (map_mul (pinToOrthogonal false k) g.1 h.1))

lemma continuous_spinToSO (k : ℕ) : Continuous (spinToSO k) :=
  (continuous_subtype_val.comp ((continuous_pinToOrthogonal false k).comp continuous_subtype_val)).subtype_mk _

lemma spinToSO_eq_one_iff {k : ℕ} (g : SpinGroup k) :
    spinToSO k g = 1 ↔ g = 1 ∨ g = -1 := by
  constructor
  · intro h
    have h1 : pinToOrthogonal false k g.1 = 1 :=
      Subtype.ext (congrArg (Subtype.val : Matrix.specialOrthogonalGroup (Fin k) ℝ → _) h)
    rcases (pinToOrthogonal_eq_one_iff false g.1).mp h1 with h2 | h2
    · exact Or.inl (Subtype.ext h2)
    · exact Or.inr (Subtype.ext h2)
  · rintro (rfl | rfl)
    · exact map_one _
    · exact Subtype.ext (congrArg (Subtype.val : Matrix.orthogonalGroup (Fin k) ℝ → _)
        ((pinToOrthogonal_eq_one_iff false (-1 : PinMinus k)).mpr (Or.inr rfl)))

/-- Central 2-element subgroup `{(1, 1), (-1, -1)} ⊆ Spin(k) × U(1)`. -/
def spinCDiagSubgroup (k : ℕ) : Subgroup (SpinGroup k × Circle) where
  carrier := {(1, 1), (-1, -1)}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro ⟨g₁, u₁⟩ ⟨g₂, u₂⟩ (h1 | h1) (h2 | h2) <;> simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h1 h2
    · exact Or.inl (Prod.ext (by simp [h1.1, h2.1]) (by simp [h1.2, h2.2]))
    · exact Or.inr (Prod.ext (by simp [h1.1, h2.1]) (by simp [h1.2, h2.2]))
    · exact Or.inr (Prod.ext (by simp [h1.1, h2.1]) (by simp [h1.2, h2.2]))
    · exact Or.inl (Prod.ext (by rw [h1.1, h2.1]; exact Subtype.ext (Subtype.ext (by change (-1 : RealClifford false k) * (-1) = 1; simp)))
        (by rw [h1.2, h2.2]; simp))
  inv_mem' := by
    rintro ⟨g, u⟩ (h | h) <;> simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
    · exact Or.inl (Prod.ext (by simp [h.1]) (by simp [h.2]))
    · exact Or.inr (Prod.ext (by rw [h.1]; exact Subtype.ext (Subtype.ext (by change cliffAdj false (-1 : RealClifford false k) = -1; simp [cliffAdj_one])))
        (by rw [h.2]; simp))

instance instNormalSpinCDiagSubgroup (k : ℕ) : (spinCDiagSubgroup k).Normal where
  conj_mem x hx y := by
    rcases hx with rfl | rfl
    · exact Or.inl (Prod.ext (by simp) (by simp))
    · exact Or.inr (Prod.ext (Subtype.ext (Subtype.ext (by
        change y.1.1.1 * (-1) * cliffAdj false y.1.1.1 = -1
        rw [mul_neg, mul_one, neg_mul, y.1.1.2.2.2.1]))) (by simp [mul_comm]))

lemma isClosed_spinCDiagSubgroup (k : ℕ) :
    IsClosed (spinCDiagSubgroup k : Set (SpinGroup k × Circle)) :=
  ((Set.finite_singleton _).union (Set.finite_singleton _)).isClosed

/-- Compact Hausdorff `Spinᶜ(k) = (Spin(k) × U(1)) / {(1, 1), (-1, -1)}`. -/
abbrev SpinCGroup (k : ℕ) : Type := (SpinGroup k × Circle) ⧸ spinCDiagSubgroup k

instance instCompactSpaceSpinCGroup (k : ℕ) : CompactSpace (SpinCGroup k) :=
  inferInstanceAs (CompactSpace (Quotient _))

instance instT2SpaceSpinCGroup (k : ℕ) : T2Space (SpinCGroup k) := by
  have : IsClosed (spinCDiagSubgroup k : Set (SpinGroup k × Circle)) := isClosed_spinCDiagSubgroup k
  exact QuotientGroup.instT2Space

/-- Continuous homomorphism `Spinᶜ(k) →* SO(k)`. -/
def spincToSO (k : ℕ) : SpinCGroup k →* Matrix.specialOrthogonalGroup (Fin k) ℝ :=
  QuotientGroup.lift (spinCDiagSubgroup k) ((spinToSO k).comp (MonoidHom.fst (SpinGroup k) Circle))
    fun ⟨_, _⟩ h => by
      rcases h with h | h <;> simp only [Set.mem_singleton_iff, Prod.mk.injEq] at h
      · simp [h.1]
      · simp [h.1, (spinToSO_eq_one_iff (-1)).mpr (Or.inr rfl)]

lemma continuous_spincToSO (k : ℕ) : Continuous (spincToSO k) :=
  ((continuous_spinToSO k).comp continuous_fst).quotient_lift _

/-- Continuous inclusion `Spin(k) →* Spinᶜ(k)` via `g ↦ [(g, 1)]`. -/
def spinToSpinC (k : ℕ) : SpinGroup k →* SpinCGroup k :=
  (QuotientGroup.mk' (spinCDiagSubgroup k)).comp (MonoidHom.inl (SpinGroup k) Circle)

lemma continuous_spinToSpinC (k : ℕ) : Continuous (spinToSpinC k) :=
  continuous_quotient_mk'.comp (continuous_id.prodMk continuous_const)

end SymmetryPhysics.Topology.GeometricBordism.Tangential
