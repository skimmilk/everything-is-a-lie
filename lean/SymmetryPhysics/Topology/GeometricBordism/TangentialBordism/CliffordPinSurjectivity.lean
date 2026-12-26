/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.ZMod.Basic
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.CliffordPinGroups

/-!
# Surjectivity of Classical Double Covers and Low-Dimensional Group Witnesses

Building on `CliffordPinGroups`, this module proves surjectivity of all four classical covering
homomorphisms via the Cartan–Dieudonné theorem (`LinearIsometryEquiv.reflections_generate`),
and establishes concrete low-dimensional group identifications:

1. **Double-cover surjectivity:**
   - `surjective_pinToOrthogonal b k : Function.Surjective (pinToOrthogonal b k)` (`Pin⁺(k), Pin⁻(k) ↠ O(k)`),
   - `surjective_spinToSO k : Function.Surjective (spinToSO k)` (`Spin(k) ↠ SO(k)`),
   - `surjective_spincToSO k : Function.Surjective (spincToSO k)` (`Spinᶜ(k) ↠ SO(k)`).
2. **Low-dimensional witnesses:**
   - `spinOneEquivZMod2 : SpinGroup 1 ≃* Multiplicative (ZMod 2)`,
   - `pinOneGen_sq_pos : pinOneGen true * pinOneGen true = 1`,
   - `pinOneGen_sq_neg : pinOneGen false * pinOneGen false = -1`,
   - `pinPlusOne_sq_eq_one : ∀ g : PinPlus 1, g * g = 1` (distinguishing `Pin⁺(1) ≃ ℤ/2 × ℤ/2`
     from `Pin⁻(1) ≃ ℤ/4`),
   - `circleToSpinTwo : Circle →* SpinGroup 2` and `spinTwoEquivCircle : Circle ≃* SpinGroup 2`.
-/

noncomputable section

open Matrix Set Metric Topology CliffordAlgebra
open scoped RealInnerProductSpace

namespace SymmetryPhysics.Topology.GeometricBordism.Tangential

open SymmetryPhysics.Topology.GeometricBordism.Thom

/-! ### 1. Unit-Vector Reflections and Surjectivity of `Pin± → O`, `Spin → SO`, `Spinᶜ → SO` -/

private lemma reflection_clifford_eq (b : Bool) {k : ℕ} (u : EuclideanSpace ℝ (Fin k))
    (hu : ‖u‖ = 1) (v : Fin k → ℝ) :
    involute (ι (euclidQuadForm (pinSign b) k) u) * ι (euclidQuadForm (pinSign b) k) v *
        cliffAdj b (ι (euclidQuadForm (pinSign b) k) u) =
      ι (euclidQuadForm (pinSign b) k) (fun i => v i - 2 * (∑ j : Fin k, u j * v j) * u i) := by
  have hsq : ∑ i : Fin k, u i * u i = 1 := by
    have := congrArg (· ^ 2) hu; rw [EuclideanSpace.norm_sq_eq] at this; simpa [sq] using this
  have hQ : euclidQuadForm (pinSign b) k u = pinSign b := by
    change pinSign b * ∑ i : Fin k, u i * u i = pinSign b; rw [hsq, mul_one]
  have hpol : QuadraticMap.polar (euclidQuadForm (pinSign b) k) u v =
      2 * pinSign b * ∑ j : Fin k, u j * v j := by
    simp only [QuadraticMap.polar, euclidQuadForm, QuadraticMap.coe_mk, Pi.add_apply,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have huv : ι (euclidQuadForm (pinSign b) k) u * ι (euclidQuadForm (pinSign b) k) v =
      algebraMap ℝ _ (QuadraticMap.polar (euclidQuadForm (pinSign b) k) u v) -
        ι (euclidQuadForm (pinSign b) k) v * ι (euclidQuadForm (pinSign b) k) u :=
    eq_sub_of_add_eq (ι_mul_ι_add_swap (Q := euclidQuadForm (pinSign b) k) u v)
  have hvec : (fun i : Fin k => v i - 2 * (∑ j : Fin k, u j * v j) * u i) =
      v - (2 * ∑ j : Fin k, u j * v j) • u := by ext i; simp [mul_assoc]
  rw [hvec, map_sub, map_smul, involute_ι, cliffAdj_ι, neg_mul, mul_smul_comm, neg_mul,
    huv, sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_assoc,
    ι_sq_scalar, hQ, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, hpol,
    smul_neg, smul_sub, smul_smul, smul_smul, pinSign_mul_self, one_smul, neg_sub]
  have hcoeff : pinSign b * (2 * pinSign b * ∑ j : Fin k, u j * v j) =
      2 * ∑ j : Fin k, u j * v j := by
    calc pinSign b * (2 * pinSign b * ∑ j : Fin k, u j * v j)
        = (pinSign b * pinSign b) * (2 * ∑ j : Fin k, u j * v j) := by ring
      _ = 2 * ∑ j : Fin k, u j * v j := by rw [pinSign_mul_self, one_mul]
  rw [hcoeff]

/-- Unit-vector reflection element `ι(u) ∈ PinGroup b k` for `‖u‖ = 1`. -/
def pinOfUnitVec (b : Bool) {k : ℕ} (u : EuclideanSpace ℝ (Fin k)) (hu : ‖u‖ = 1) : PinGroup b k :=
  have hsq : ∑ i : Fin k, u i * u i = 1 := by
    have := congrArg (· ^ 2) hu; rw [EuclideanSpace.norm_sq_eq] at this; simpa [sq] using this
  have hQ : euclidQuadForm (pinSign b) k u = pinSign b := by
    change pinSign b * ∑ i : Fin k, u i * u i = pinSign b; rw [hsq, mul_one]
  ⟨ι (euclidQuadForm (pinSign b) k) u,
    ⟨Or.inr (involute_ι _),
     by rw [cliffAdj_ι, smul_mul_assoc, ι_sq_scalar, hQ, Algebra.algebraMap_eq_smul_one, smul_smul,
          pinSign_mul_self, one_smul],
     by rw [cliffAdj_ι, mul_smul_comm, ι_sq_scalar, hQ, Algebra.algebraMap_eq_smul_one, smul_smul,
          pinSign_mul_self, one_smul],
     fun v => ⟨fun i => v i - 2 * (∑ j : Fin k, u j * v j) * u i,
       (reflection_clifford_eq b u hu v).symm⟩⟩⟩

/-- Surjectivity of `pinToOrthogonal b k : PinGroup b k →* O(k)` via Cartan–Dieudonné
(`LinearIsometryEquiv.reflections_generate`). -/
theorem surjective_pinToOrthogonal (b : Bool) (k : ℕ) :
    Function.Surjective (pinToOrthogonal b k) := by
  let toIso : Matrix.orthogonalGroup (Fin k) ℝ →*
      (EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)) :=
    { toFun := fun A =>
        { toFun := fun v => (EuclideanSpace.equiv (Fin k) ℝ).symm (A.1 *ᵥ v)
          invFun := fun v => (EuclideanSpace.equiv (Fin k) ℝ).symm (A.1ᵀ *ᵥ v)
          map_add' := fun u v => PiLp.ext fun i => congrFun (Matrix.mulVec_add A.1 u v) i
          map_smul' := fun c v => PiLp.ext fun i => congrFun (Matrix.mulVec_smul A.1 c v) i
          left_inv := fun v => PiLp.ext fun i => by
            change (A.1ᵀ *ᵥ (A.1 *ᵥ v)) i = v i
            rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp A.2, Matrix.one_mulVec]
          right_inv := fun v => PiLp.ext fun i => by
            change (A.1 *ᵥ (A.1ᵀ *ᵥ v)) i = v i
            rw [Matrix.mulVec_mulVec, (Matrix.mem_orthogonalGroup_iff (Fin k) ℝ).mp A.2, Matrix.one_mulVec]
          norm_map' := fun v => by
            change ‖(EuclideanSpace.equiv (Fin k) ℝ).symm (A.1 *ᵥ v)‖ = ‖v‖
            have hsq : ‖(EuclideanSpace.equiv (Fin k) ℝ).symm (A.1 *ᵥ v)‖ ^ 2 = ‖v‖ ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
              have hdot : dotProduct (A.1 *ᵥ v) (A.1 *ᵥ v) = dotProduct v v := by
                rw [dotProduct_mulVec_left, Matrix.mulVec_mulVec,
                  (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp A.2, Matrix.one_mulVec]
              simpa [dotProduct, sq] using hdot
            nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin k) ℝ).symm (A.1 *ᵥ v)), norm_nonneg v] }
      map_one' := LinearIsometryEquiv.ext fun v => PiLp.ext fun i => by
        change ((1 : Matrix (Fin k) (Fin k) ℝ) *ᵥ v) i = v i; rw [Matrix.one_mulVec]
      map_mul' := fun A B => LinearIsometryEquiv.ext fun v => PiLp.ext fun i => by
        change ((A.1 * B.1) *ᵥ v) i = (A.1 *ᵥ (B.1 *ᵥ v)) i; rw [Matrix.mulVec_mulVec] }
  have htoIso_inj : Function.Injective toIso := fun A B h => Subtype.ext <| by
    ext i j
    have hij := congrArg (fun f : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k) =>
      f (EuclideanSpace.single j (1 : ℝ)) i) h
    have hmul : ∀ M : Matrix (Fin k) (Fin k) ℝ,
        (M *ᵥ (EuclideanSpace.single j (1 : ℝ))) i = M i j := fun M => by
      simp [Matrix.mulVec, dotProduct, PiLp.single_apply]
    change (A.1 *ᵥ EuclideanSpace.single j (1 : ℝ)) i = (B.1 *ᵥ EuclideanSpace.single j (1 : ℝ)) i at hij
    rwa [hmul A.1, hmul B.1] at hij
  have hrange_top : (toIso.comp (pinToOrthogonal b k)).range = ⊤ := by
    rw [eq_top_iff, ← LinearIsometryEquiv.reflections_generate (F := EuclideanSpace ℝ (Fin k)),
      Subgroup.closure_le]
    rintro _ ⟨w, rfl⟩
    by_cases hw : w = 0
    · subst hw; refine ⟨1, ?_⟩
      rw [map_one]; apply LinearIsometryEquiv.ext; intro v
      change v = ((ℝ ∙ (0 : EuclideanSpace ℝ (Fin k)))ᗮ).reflection v
      rw [Submodule.reflection_apply]
      have hst : ((ℝ ∙ (0 : EuclideanSpace ℝ (Fin k)))ᗮ).starProjection v = v :=
        Submodule.starProjection_eq_self_iff.mpr (by simp)
      rw [hst, two_smul]; abel
    · let u : EuclideanSpace ℝ (Fin k) := ‖w‖⁻¹ • w
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
      refine ⟨pinOfUnitVec b u hu, ?_⟩
      apply LinearIsometryEquiv.ext; intro v
      change (toIso (pinToOrthogonal b k (pinOfUnitVec b u hu))) v = ((ℝ ∙ w)ᗮ).reflection v
      have hpin_v : (toIso (pinToOrthogonal b k (pinOfUnitVec b u hu))) v =
          v - (2 * ⟪u, v⟫) • u := by
        have hι := pinToOrthogonal_mulVec b (pinOfUnitVec b u hu) v
        have hrefl := reflection_clifford_eq b u hu v
        apply PiLp.ext; intro i
        have hi := congrArg (fun z => cliffordEquivSpinor b k z {i}) (hι.trans hrefl)
        rw [cliffordEquivSpinor_ι_singleton, cliffordEquivSpinor_ι_singleton] at hi
        have hinner : ⟪u, v⟫ = ∑ j : Fin k, u j * v j := by
          rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ => by simp [mul_comm]
        change ((pinToOrthogonal b k (pinOfUnitVec b u hu)).1 *ᵥ v) i = v i - (2 * ⟪u, v⟫) * u i
        rw [hi, hinner, mul_assoc]
      rw [hpin_v, Submodule.reflection_apply]
      have hproj : ((ℝ ∙ w)ᗮ).starProjection v = v - ⟪u, v⟫ • u := by
        have hmem_orth : v - ⟪u, v⟫ • u ∈ (ℝ ∙ w)ᗮ := by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
          have hw_eq : w = ‖w‖ • u := by
            simp [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw)]
          rw [hw_eq, inner_smul_left, RCLike.conj_to_real, inner_sub_right, inner_smul_right,
            real_inner_self_eq_norm_sq, hu]; ring
        have hmem_span : ⟪u, v⟫ • u ∈ ((ℝ ∙ w)ᗮ)ᗮ := by
          rw [Submodule.orthogonal_orthogonal]
          exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self w))
        have hzero : ((ℝ ∙ w)ᗮ).starProjection (⟪u, v⟫ • u) = 0 := by
          have : ⟪u, v⟫ • u ∈ LinearMap.ker ((ℝ ∙ w)ᗮ).starProjection.toLinearMap := by
            rw [Submodule.ker_starProjection]; exact hmem_span
          exact this
        have hv_split : v = (v - ⟪u, v⟫ • u) + ⟪u, v⟫ • u := by abel
        conv_lhs => rw [hv_split]
        rw [map_add, Submodule.starProjection_eq_self_iff.mpr hmem_orth, hzero, add_zero]
      rw [hproj, two_smul, sub_add_sub_comm]; module
  intro A
  obtain ⟨g, hg⟩ := ((Subgroup.eq_top_iff' _).mp hrange_top) (toIso A)
  exact ⟨g, htoIso_inj hg⟩

/-- Surjectivity of `spinToSO k : SpinGroup k →* SO(k)`. -/
theorem surjective_spinToSO (k : ℕ) : Function.Surjective (spinToSO k) := by
  intro A
  obtain ⟨g, hg⟩ := surjective_pinToOrthogonal false k ⟨A.1, A.2.1⟩
  rcases g.2.1 with heven | hodd
  · exact ⟨⟨g, heven⟩, Subtype.ext (congrArg (Subtype.val : Matrix.orthogonalGroup (Fin k) ℝ → _) hg)⟩
  · have hdet := det_pinToOrthogonal_eq false g (-1) (Or.inr rfl) (by simpa using hodd)
    have hA : (pinToOrthogonal false k g).1.det = 1 := by rw [hg]; exact A.2.2
    linarith

/-- Surjectivity of `spincToSO k : SpinCGroup k →* SO(k)`. -/
theorem surjective_spincToSO (k : ℕ) : Function.Surjective (spincToSO k) := fun A => by
  obtain ⟨g, hg⟩ := surjective_spinToSO k A
  exact ⟨QuotientGroup.mk (g, 1), hg⟩

/-! ### 2. Low-Dimensional Non-Vacuous Witnesses (`Spin(1)`, `Pin⁺(1)`, `Pin⁻(1)`, `Spin(2)`) -/

/-- `Spin(1) ≃* Multiplicative (ZMod 2)`. -/
def spinOneEquivZMod2 : SpinGroup 1 ≃* Multiplicative (ZMod 2) := by
  classical
  have hval : ∀ g : SpinGroup 1, g = 1 ∨ g = -1 := fun g => by
    rw [← spinToSO_eq_one_iff]; apply Subtype.ext; ext i j; fin_cases i; fin_cases j
    simpa [Matrix.det_fin_one] using (spinToSO 1 g).2.2
  have hne : (-1 : SpinGroup 1) ≠ 1 := fun h => by
    have h0 := congrArg (fun x : SpinGroup 1 => cliffordEquivSpinor false 1 x.1.1 ∅) h
    have hneg1 : (-1 : SpinGroup 1).1.1 = algebraMap ℝ (RealClifford false 1) (-1) := by
      change (-1 : RealClifford false 1) = _; simp
    have hone1 : (1 : SpinGroup 1).1.1 = algebraMap ℝ (RealClifford false 1) 1 := by
      change (1 : RealClifford false 1) = _; simp
    rw [hneg1, hone1, cliffordEquivSpinor_algebraMap_empty, cliffordEquivSpinor_algebraMap_empty] at h0
    norm_num at h0
  exact
    { toFun := fun g => if g = 1 then Multiplicative.ofAdd 0 else Multiplicative.ofAdd 1
      invFun := fun z => if Multiplicative.toAdd z = 0 then 1 else -1
      left_inv := fun g => by rcases hval g with rfl | rfl <;> simp [hne]
      right_inv := fun z => by fin_cases z <;> simp [hne] <;> rfl
      map_mul' := fun g h => by
        rcases hval g with rfl | rfl <;> rcases hval h with rfl | rfl
        · simp
        · simp [hne]
        · simp [hne]
        · have hsq : (-1 : SpinGroup 1) * (-1) = 1 := Subtype.ext (Subtype.ext (by
            change (-1 : RealClifford false 1) * (-1) = 1; simp))
          simp [hne, hsq]; decide }

/-- Generator `e₀ = ι(1)` in `PinGroup b 1`: `e₀² = +1` in `Pin⁺(1)` and `e₀² = -1` in `Pin⁻(1)`. -/
def pinOneGen (b : Bool) : PinGroup b 1 :=
  pinOfUnitVec b (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (by simp)

lemma pinOneGen_sq_pos : pinOneGen true * pinOneGen true = 1 := Subtype.ext (by
  change ι (euclidQuadForm (pinSign true) 1) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) *
    ι (euclidQuadForm (pinSign true) 1) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 1
  rw [ι_sq_scalar]
  have hq : euclidQuadForm (pinSign true) 1 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 1 := by
    simp [euclidQuadForm, pinSign]
  rw [hq, map_one])

lemma pinOneGen_sq_neg : pinOneGen false * pinOneGen false = -1 := Subtype.ext (by
  change ι (euclidQuadForm (pinSign false) 1) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) *
    ι (euclidQuadForm (pinSign false) 1) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = -1
  rw [ι_sq_scalar]
  have hq : euclidQuadForm (pinSign false) 1 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = -1 := by
    simp [euclidQuadForm, pinSign]
  rw [hq, map_neg, map_one])

/-- Every element of `Pin⁺(1)` squares to `1` (while `pinOneGen false ∈ Pin⁻(1)` satisfies
`e₀² = -1 ≠ 1`), witnessing `Pin⁺(1) ≃ ℤ/2 × ℤ/2 ≇ ℤ/4 ≃ Pin⁻(1)`. -/
lemma pinPlusOne_sq_eq_one (g : PinPlus 1) : g * g = 1 := by
  have hO1 : (pinToOrthogonal true 1 g).1 = 1 ∨ (pinToOrthogonal true 1 g).1 = -1 := by
    have hsq : ((pinToOrthogonal true 1 g).1 0 0) ^ 2 = 1 := by
      have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin 1) ℝ).mp
        (pinToOrthogonal true 1 g).2) 0) 0
      simpa [Matrix.mul_apply, sq] using h
    rcases sq_eq_one_iff.mp hsq with h1 | h1
    · exact Or.inl (by ext i j; fin_cases i; fin_cases j; simpa using h1)
    · exact Or.inr (by ext i j; fin_cases i; fin_cases j; simpa using h1)
  rcases hO1 with h1 | hneg1
  · rcases (pinToOrthogonal_eq_one_iff true g).mp (Subtype.ext h1) with rfl | rfl
    · simp
    · exact Subtype.ext (by change (-1 : RealClifford true 1) * (-1) = 1; simp)
  · have hprod : pinToOrthogonal true 1 (g * pinOneGen true) = 1 := by
      rw [map_mul]; apply Subtype.ext; ext i j; fin_cases i; fin_cases j
      have hgen : (pinToOrthogonal true 1 (pinOneGen true)).1 0 0 = -1 := by
        let e0 : Fin 1 → ℝ := Pi.single 0 (1 : ℝ)
        have h1 := congrArg (fun z => cliffordEquivSpinor true 1 z {0})
          (pinToOrthogonal_mulVec true (pinOneGen true) e0)
        rw [cliffordEquivSpinor_ι_singleton] at h1
        have hval : (pinToOrthogonal true 1 (pinOneGen true)).1 0 0 =
            ((pinToOrthogonal true 1 (pinOneGen true)).1 *ᵥ e0) 0 := by
          simp [e0, Matrix.mulVec, dotProduct]
        rw [hval, h1]
        have hrefl := reflection_clifford_eq true (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (by simp) e0
        change cliffordEquivSpinor true 1 (involute (ι (euclidQuadForm (pinSign true) 1) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) *
          ι (euclidQuadForm (pinSign true) 1) e0 * cliffAdj true (ι (euclidQuadForm (pinSign true) 1) (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)))) {0} = -1
        rw [hrefl, cliffordEquivSpinor_ι_singleton]; simp [e0]; norm_num
      simp [Matrix.mul_apply, hneg1, hgen]
    rcases (pinToOrthogonal_eq_one_iff true (g * pinOneGen true)).mp hprod with h | h
    · have hg : g = pinOneGen true := by
        calc g = (g * pinOneGen true) * pinOneGen true := by rw [mul_assoc, pinOneGen_sq_pos, mul_one]
          _ = pinOneGen true := by rw [h, one_mul]
      rw [hg, pinOneGen_sq_pos]
    · have hg : g = -(pinOneGen true) := by
        have := congrArg (· * pinOneGen true) h
        rw [mul_assoc, pinOneGen_sq_pos, mul_one] at this
        rw [this]; exact Subtype.ext (by change (-1 : RealClifford true 1) * _ = -_; simp)
      rw [hg]; exact Subtype.ext (by
        change (-(pinOneGen true).1) * (-(pinOneGen true).1) = 1
        rw [neg_mul_neg]; exact congrArg Subtype.val pinOneGen_sq_pos)

private def e01Two : RealClifford false 2 :=
  ι (euclidQuadForm (pinSign false) 2) (Pi.single 0 1) *
  ι (euclidQuadForm (pinSign false) 2) (Pi.single 1 1)

private lemma e01Two_eq_cliffBasis : e01Two = cliffBasis false Finset.univ := by
  simp [e01Two, cliffBasis, List.finRange_succ]

private lemma e01Two_sq : e01Two * e01Two = -1 := by
  have h01 := ι_single_mul_ι_single false (0 : Fin 2) 1
  have h00 := ι_single_mul_ι_single false (0 : Fin 2) 0
  have h11 := ι_single_mul_ι_single false (1 : Fin 2) 1
  rw [if_neg (by decide : (0 : Fin 2) ≠ 1)] at h01; rw [if_pos rfl] at h00 h11
  have h10 : ι (euclidQuadForm (pinSign false) 2) (Pi.single 1 1) *
      ι (euclidQuadForm (pinSign false) 2) (Pi.single 0 1) = -e01Two := by
    have := congrArg Neg.neg h01; simpa [e01Two] using this.symm
  have hm1 : algebraMap ℝ (RealClifford false 2) (pinSign false) = -1 := by
    simp [pinSign]
  calc e01Two * e01Two
      = ι (euclidQuadForm (pinSign false) 2) (Pi.single 0 1) *
          (ι (euclidQuadForm (pinSign false) 2) (Pi.single 1 1) *
            ι (euclidQuadForm (pinSign false) 2) (Pi.single 0 1)) *
          ι (euclidQuadForm (pinSign false) 2) (Pi.single 1 1) := by simp only [e01Two, mul_assoc]
    _ = -(ι (euclidQuadForm (pinSign false) 2) (Pi.single 0 1) *
          ι (euclidQuadForm (pinSign false) 2) (Pi.single 0 1)) *
          (ι (euclidQuadForm (pinSign false) 2) (Pi.single 1 1) *
            ι (euclidQuadForm (pinSign false) 2) (Pi.single 1 1)) := by
        rw [h10]; simp only [e01Two, mul_neg, neg_mul, mul_assoc]
    _ = -1 := by rw [h00, h11, hm1]; simp

private lemma e01Two_mul_e0 :
    e01Two * ι (euclidQuadForm (pinSign false) 2) (Pi.single 0 1) =
      ι (euclidQuadForm (pinSign false) 2) (Pi.single 1 1) := by
  have h10 := ι_single_mul_ι_single false (1 : Fin 2) 0
  have h00 := ι_single_mul_ι_single false (0 : Fin 2) 0
  rw [if_neg (by decide : (1 : Fin 2) ≠ 0)] at h10; rw [if_pos rfl] at h00
  have hm1 : algebraMap ℝ (RealClifford false 2) (pinSign false) = -1 := by simp [pinSign]
  calc e01Two * ι (euclidQuadForm (pinSign false) 2) (Pi.single 0 1)
      = ι (euclidQuadForm (pinSign false) 2) (Pi.single 0 1) *
          (ι (euclidQuadForm (pinSign false) 2) (Pi.single 1 1) *
            ι (euclidQuadForm (pinSign false) 2) (Pi.single 0 1)) := by simp only [e01Two, mul_assoc]
    _ = -(ι (euclidQuadForm (pinSign false) 2) (Pi.single 0 1) *
          ι (euclidQuadForm (pinSign false) 2) (Pi.single 0 1)) *
          ι (euclidQuadForm (pinSign false) 2) (Pi.single 1 1) := by
        rw [h10]; simp only [mul_neg, neg_mul, mul_assoc]
    _ = ι (euclidQuadForm (pinSign false) 2) (Pi.single 1 1) := by rw [h00, hm1]; simp

private lemma e01Two_mul_e1 :
    e01Two * ι (euclidQuadForm (pinSign false) 2) (Pi.single 1 1) =
      -ι (euclidQuadForm (pinSign false) 2) (Pi.single 0 1) := by
  have h11 := ι_single_mul_ι_single false (1 : Fin 2) 1; rw [if_pos rfl] at h11
  have hm1 : algebraMap ℝ (RealClifford false 2) (pinSign false) = -1 := by simp [pinSign]
  calc e01Two * ι (euclidQuadForm (pinSign false) 2) (Pi.single 1 1)
      = ι (euclidQuadForm (pinSign false) 2) (Pi.single 0 1) *
          (ι (euclidQuadForm (pinSign false) 2) (Pi.single 1 1) *
            ι (euclidQuadForm (pinSign false) 2) (Pi.single 1 1)) := by simp only [e01Two, mul_assoc]
    _ = -ι (euclidQuadForm (pinSign false) 2) (Pi.single 0 1) := by rw [h11, hm1]; simp

private lemma mul_e01Two_antidiag (v : Fin 2 → ℝ) :
    ι (euclidQuadForm (pinSign false) 2) v * e01Two =
      -(e01Two * ι (euclidQuadForm (pinSign false) 2) v) := by
  have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by ext i; fin_cases i <;> simp
  have hm1 : algebraMap ℝ (RealClifford false 2) (pinSign false) = -1 := by simp [pinSign]
  have h00 := ι_single_mul_ι_single false (0 : Fin 2) 0; rw [if_pos rfl] at h00
  have h0 : ι (euclidQuadForm (pinSign false) 2) (Pi.single 0 1) * e01Two =
      -(e01Two * ι (euclidQuadForm (pinSign false) 2) (Pi.single 0 1)) := by
    rw [e01Two_mul_e0]
    calc ι (euclidQuadForm (pinSign false) 2) (Pi.single 0 1) * e01Two
        = (ι (euclidQuadForm (pinSign false) 2) (Pi.single 0 1) *
            ι (euclidQuadForm (pinSign false) 2) (Pi.single 0 1)) *
          ι (euclidQuadForm (pinSign false) 2) (Pi.single 1 1) := by simp only [e01Two, mul_assoc]
      _ = -ι (euclidQuadForm (pinSign false) 2) (Pi.single 1 1) := by rw [h00, hm1]; simp
  have h1 : ι (euclidQuadForm (pinSign false) 2) (Pi.single 1 1) * e01Two =
      -(e01Two * ι (euclidQuadForm (pinSign false) 2) (Pi.single 1 1)) := by
    rw [e01Two_mul_e1, neg_neg]
    have h10 := ι_single_mul_ι_single false (1 : Fin 2) 0
    have h11 := ι_single_mul_ι_single false (1 : Fin 2) 1
    rw [if_neg (by decide : (1 : Fin 2) ≠ 0)] at h10; rw [if_pos rfl] at h11
    calc ι (euclidQuadForm (pinSign false) 2) (Pi.single 1 1) * e01Two
        = (ι (euclidQuadForm (pinSign false) 2) (Pi.single 1 1) *
            ι (euclidQuadForm (pinSign false) 2) (Pi.single 0 1)) *
          ι (euclidQuadForm (pinSign false) 2) (Pi.single 1 1) := by simp only [e01Two, mul_assoc]
      _ = -ι (euclidQuadForm (pinSign false) 2) (Pi.single 0 1) *
          (ι (euclidQuadForm (pinSign false) 2) (Pi.single 1 1) *
            ι (euclidQuadForm (pinSign false) 2) (Pi.single 1 1)) := by
          rw [h10]; simp only [neg_mul, mul_assoc]
      _ = ι (euclidQuadForm (pinSign false) 2) (Pi.single 0 1) := by rw [h11, hm1]; simp
  rw [hv, map_add, map_smul, map_smul, add_mul, mul_add, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, mul_smul_comm, h0, h1]; simp [smul_neg, add_comm]

private lemma spinTwo_mul_formula (a₁ b₁ a₂ b₂ : ℝ) :
    (algebraMap ℝ (RealClifford false 2) a₁ + b₁ • e01Two) *
      (algebraMap ℝ (RealClifford false 2) a₂ + b₂ • e01Two) =
    algebraMap ℝ (RealClifford false 2) (a₁ * a₂ - b₁ * b₂) + (a₁ * b₂ + b₁ * a₂) • e01Two := by
  simp only [add_mul, mul_add, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm,
    one_mul, mul_one, e01Two_sq, smul_neg]; module

/-- Explicit group homomorphism `Circle →* SpinGroup 2` (`cos θ + i sin θ ↦ cos θ + sin θ e₀ e₁`). -/
def circleToSpinTwo : Circle →* SpinGroup 2 where
  toFun u :=
    let x : RealClifford false 2 := algebraMap ℝ _ u.1.re + u.1.im • e01Two
    have he01_adj : cliffAdj false e01Two = -e01Two := by
      rw [e01Two, cliffAdj_mul, cliffAdj_ι, cliffAdj_ι, smul_mul_assoc, mul_smul_comm, smul_smul,
        pinSign_mul_self, one_smul]
      have h10 := ι_single_mul_ι_single false (1 : Fin 2) 0
      rw [if_neg (by decide : (1 : Fin 2) ≠ 0)] at h10; exact h10
    have hx_inv : involute x = x := by simp [x, e01Two, map_mul, involute_ι]
    have hx_adj : cliffAdj false x = algebraMap ℝ _ u.1.re + (-u.1.im) • e01Two := by
      simp [x, cliffAdj_algebraMap, he01_adj]
    have hnorm : u.1.re * u.1.re + u.1.im * u.1.im = 1 := by
      have h1 : Complex.normSq u.1 = 1 := by simp [Circle.normSq_coe]
      simpa [Complex.normSq_apply] using h1
    have hmul_adj : cliffAdj false x * x = 1 := by
      rw [hx_adj, spinTwo_mul_formula]
      have h1 : u.1.re * u.1.re - -u.1.im * u.1.im = 1 := by linarith
      have h2 : u.1.re * u.1.im + -u.1.im * u.1.re = 0 := by ring
      rw [h1, h2, map_one, zero_smul, add_zero]
    have hmul_adj' : x * cliffAdj false x = 1 := by
      rw [hx_adj, spinTwo_mul_formula]
      have h1 : u.1.re * u.1.re - u.1.im * -u.1.im = 1 := by linarith
      have h2 : u.1.re * -u.1.im + u.1.im * u.1.re = 0 := by ring
      rw [h1, h2, map_one, zero_smul, add_zero]
    have hconj : ∀ v : Fin 2 → ℝ, involute x * ι (euclidQuadForm (pinSign false) 2) v * cliffAdj false x ∈
          LinearMap.range (ι (euclidQuadForm (pinSign false) 2)) := fun v => by
      have hcomm : ι (euclidQuadForm (pinSign false) 2) v * cliffAdj false x =
          x * ι (euclidQuadForm (pinSign false) 2) v := by
        rw [hx_adj, mul_add, add_mul, Algebra.commutes, mul_smul_comm, smul_mul_assoc,
          mul_e01Two_antidiag]; simp
      rw [hx_inv, mul_assoc, hcomm, ← mul_assoc, spinTwo_mul_formula]
      let c := u.1.re * u.1.re - u.1.im * u.1.im
      let s := u.1.re * u.1.im + u.1.im * u.1.re
      refine ⟨fun i => if i = 0 then c * v 0 - s * v 1 else s * v 0 + c * v 1, ?_⟩
      have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by ext i; fin_cases i <;> simp
      have hw : (fun i : Fin 2 => if i = 0 then c * v 0 - s * v 1 else s * v 0 + c * v 1) =
          (c * v 0 - s * v 1) • Pi.single 0 1 + (s * v 0 + c * v 1) • Pi.single 1 1 := by
        ext i; fin_cases i <;> simp
      rw [hw]; conv_rhs => rw [hv]
      simp only [map_add, map_smul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        Algebra.algebraMap_eq_smul_one, one_mul, e01Two_mul_e0, e01Two_mul_e1, smul_neg]
      module
    ⟨⟨x, Or.inl hx_inv, hmul_adj, hmul_adj', hconj⟩, hx_inv⟩
  map_one' := Subtype.ext (Subtype.ext (by change algebraMap ℝ _ 1 + (0 : ℝ) • e01Two = 1; simp))
  map_mul' u v := Subtype.ext (Subtype.ext (by
    change algebraMap ℝ _ (u.1 * v.1).re + (u.1 * v.1).im • e01Two =
      (algebraMap ℝ _ u.1.re + u.1.im • e01Two) * (algebraMap ℝ _ v.1.re + v.1.im • e01Two)
    rw [spinTwo_mul_formula, Complex.mul_re, Complex.mul_im, add_comm (u.1.re * v.1.im)]))

/-- Group isomorphism `Circle ≃* SpinGroup 2`. -/
def spinTwoEquivCircle : Circle ≃* SpinGroup 2 :=
  MulEquiv.ofBijective circleToSpinTwo
    ⟨fun u v huv => Subtype.ext <| Complex.ext
      (by have h := congrArg (fun g : SpinGroup 2 => cliffordEquivSpinor false 2 g.1.1 ∅) huv
          have he01 : cliffordEquivSpinor false 2 e01Two ∅ = 0 := by
            rw [e01Two_eq_cliffBasis]
            simp only [cliffordEquivSpinor, LinearEquiv.coe_ofLinearMap, cliffordToSpinor_cliffBasis,
              PiLp.single_apply]
            exact if_neg (by decide : (∅ : Finset (Fin 2)) ≠ Finset.univ)
          simpa [circleToSpinTwo, map_add, map_smul, cliffordEquivSpinor_algebraMap_empty, he01] using h)
      (by have h := congrArg (fun g : SpinGroup 2 => cliffordEquivSpinor false 2 g.1.1 Finset.univ) huv
          have he01 : cliffordEquivSpinor false 2 e01Two Finset.univ = 1 := by
            rw [e01Two_eq_cliffBasis]; simp [cliffordEquivSpinor, cliffordToSpinor_cliffBasis]
          have h1 : ∀ r : ℝ, cliffordEquivSpinor false 2 (algebraMap ℝ _ r) Finset.univ = 0 := fun r => by
            have h0 : algebraMap ℝ (RealClifford false 2) r = r • cliffBasis false ∅ := by
              simp [cliffBasis, Algebra.algebraMap_eq_smul_one]
            rw [h0, map_smul]; simp only [cliffordEquivSpinor, LinearEquiv.coe_ofLinearMap,
              cliffordToSpinor_cliffBasis, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
            rw [if_neg (by decide : (Finset.univ : Finset (Fin 2)) ≠ ∅), mul_zero]
          simpa [circleToSpinTwo, map_add, map_smul, he01, h1] using h),
     fun g => by
       let a := cliffordEquivSpinor false 2 g.1.1 ∅
       let c := cliffordEquivSpinor false 2 g.1.1 Finset.univ
       have hodd : ∀ S : Finset (Fin 2), Odd S.card → cliffordEquivSpinor false 2 g.1.1 S = 0 := fun S ho => by
         have h := ((cliffordEquivSpinor false 2).symm_apply_apply g.1.1).symm
         change g.1.1 = ∑ T : Finset (Fin 2), cliffordEquivSpinor false 2 g.1.1 T • cliffBasis false T at h
         have hi := congrArg (fun z => cliffordEquivSpinor false 2 z S) g.2
         rw [h] at hi
         simp only [map_sum, map_smul, involute_cliffBasis, cliffordEquivSpinor,
           LinearEquiv.coe_ofLinearMap, cliffordToSpinor_cliffBasis, WithLp.ofLp_sum,
           Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, mul_ite, mul_one,
           mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ho.neg_one_pow] at hi
         change cliffordToSpinor false 2 g.1.1 S = 0; linarith
       have hS0 : cliffordEquivSpinor false 2 g.1.1 {0} = 0 := hodd {0} (by decide)
       have hS1 : cliffordEquivSpinor false 2 g.1.1 {1} = 0 := hodd {1} (by decide)
       have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, Finset.univ} := by decide
       have hg_eq : g.1.1 = algebraMap ℝ _ a + c • e01Two := by
         have h := ((cliffordEquivSpinor false 2).symm_apply_apply g.1.1).symm
         change g.1.1 = ∑ S : Finset (Fin 2), cliffordEquivSpinor false 2 g.1.1 S • cliffBasis false S at h
         have h0 : cliffBasis false (∅ : Finset (Fin 2)) = 1 := by simp [cliffBasis]
         rw [h, huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
           Finset.sum_insert (by decide), Finset.sum_singleton, hS0, hS1, zero_smul, zero_smul,
           zero_add, zero_add, h0, ← e01Two_eq_cliffBasis, Algebra.algebraMap_eq_smul_one]
       have hnorm : ‖(⟨a, c⟩ : ℂ)‖ = 1 := by
         have h1 := norm_cliffordRep_pin false g.1 (vacSpinor 2)
         have hsq : ‖cliffordEquivSpinor false 2 g.1.1‖ ^ 2 = 1 := by
           change ‖cliffordRep false 2 g.1.1 (vacSpinor 2)‖ ^ 2 = 1; rw [h1, vacSpinor]; simp
         rw [EuclideanSpace.norm_sq_eq, huniv, Finset.sum_insert (by decide),
           Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
           hS0, hS1] at hsq
         have hcsq : ‖(⟨a, c⟩ : ℂ)‖ ^ 2 = 1 := by
           rw [Complex.sq_norm, Complex.normSq_apply]
           simpa [a, c, sq] using hsq
         nlinarith [norm_nonneg (⟨a, c⟩ : ℂ)]
       exact ⟨⟨⟨a, c⟩, Metric.mem_sphere.mpr (by simpa [dist_zero_right] using hnorm)⟩,
         Subtype.ext (Subtype.ext hg_eq.symm)⟩⟩

end SymmetryPhysics.Topology.GeometricBordism.Tangential
