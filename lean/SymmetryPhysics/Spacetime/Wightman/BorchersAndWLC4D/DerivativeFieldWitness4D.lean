/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D.BorchersTheorem4D

/-!
# Concrete 4D Borchers-Class Witness: Free Massive Scalar `φ` and Derivative Vector Field `∂^μ φ`

Constructs the contravariant spacetime derivative **vector** field `∂^μ φ` of the 4D free massive
Klein–Gordon field `φ` (`m > 0`) on `BosonicFockHilbert m` and instantiates the 4D Borchers
Equivalence Class Theorem end-to-end:

1. `isHolomorphicSpinorRep_vector4D`: proves `vectorSpinorRep` (`parity = 2`, 4-component vector
   representation `(1/2, 1/2)`) is holomorphic (`IsHolomorphicSpinorRep vectorSpinorRep`), and
   `cptSpinorMatrix_vector4D`: computes `cptSpinorMatrix vectorSpinorRep b = -(1 : Matrix (Fin 4) (Fin 4) ℂ)`.
2. `freeScalarDerivField hm : StandardWightmanField4D vectorSpinorRep (BosonicFockHilbert m)`:
   defines `(∂^μ φ)(f) := -η^{μμ} • φ(∂_μ f)` on `bosonicFockDomain m`, proves exact
   `vectorSpinorRep` Poincaré covariance, Hermitian self-adjointness, weak Schwartz continuity, and
   global vacuum cyclicity via the exact Klein–Gordon operator identity
   `∑ μ : Fin 4, (∂^μ φ)(∂_μ f) = m² • φ(f)`.
3. `freeScalar_and_deriv_borchers_class_4d`: proves that `φ` and `∂^μ φ` are relatively spacelike
   local, lie in the same `BorchersClassRel` equivalence class, `∂^μ φ` is self-local, `∂^μ φ` is
   non-trivial (`∃ μ f, (∂^μ φ)(f) Ω ≠ 0`), and the **exact same** antiunitary CPT operator `Θ` of
   `φ` acts on `∂^μ φ` with the **explicit `-1` sign** (`∂_μ(-x) = -∂_μ`):
   `Θ ((∂^μ φ)(f) (evalPureStarWord φ w)) = -((∂^μ φ)(cptTestFn f) ⟨Θ (...), _⟩)`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix InnerProductSpace

noncomputable section

/-! ### Section 1: Holomorphicity & CPT Matrix of `vectorSpinorRep` -/

private def mat2OfVec (u : Fin 4 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![u 0, u 1; u 2, u 3]
private def adjugateMat2OfVec (v : Fin 4 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![v 3, -v 1; -v 2, v 0]

private lemma sl2c_inv_eq_adjugateMat2 (B : SL2C) :
    ((B⁻¹ : SL2C) : Matrix (Fin 2) (Fin 2) ℂ) = adjugateMat2OfVec (vecOfMat2 (B : Matrix (Fin 2) (Fin 2) ℂ)) := by
  rw [Matrix.SpecialLinearGroup.coe_inv]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [adjugateMat2OfVec, vecOfMat2, Matrix.adjugate_fin_two]

/-- The 4-vector representation `vectorSpinorRep` (`(1/2, 1/2)`, `parity = 2`) is holomorphic. -/
theorem isHolomorphicSpinorRep_vector4D : IsHolomorphicSpinorRep vectorSpinorRep := by
  refine ⟨fun u v μ ν => unhermC (mat2OfVec u * hermMatC (Pi.single ν 1) * adjugateMat2OfVec v) μ,
    fun μ ν => ?_, fun A B => ?_⟩
  · fin_cases μ <;> fin_cases ν <;>
      (simp [unhermC, mat2OfVec, adjugateMat2OfVec, hermMatC, Matrix.mul_apply, Fin.sum_univ_two]; fun_prop)
  · ext μ ν
    have hA : mat2OfVec (vecOfMat2 (A : Matrix (Fin 2) (Fin 2) ℂ)) = (A : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [mat2OfVec, vecOfMat2]
    change unhermC ((A : Matrix (Fin 2) (Fin 2) ℂ) * hermMatC (Pi.single ν 1) *
        ((B⁻¹ : SL2C) : Matrix (Fin 2) (Fin 2) ℂ)) μ =
      unhermC (mat2OfVec (vecOfMat2 (A : Matrix (Fin 2) (Fin 2) ℂ)) * hermMatC (Pi.single ν 1) *
        adjugateMat2OfVec (vecOfMat2 (B : Matrix (Fin 2) (Fin 2) ℂ))) μ
    rw [hA, sl2c_inv_eq_adjugateMat2 B]

/-- The CPT spinor matrix of `vectorSpinorRep` is `-I₄` for both `b = false` and `b = true`,
reflecting `∂_μ(-x) = -∂_μ`. -/
theorem cptSpinorMatrix_vector4D (b : Bool) :
    cptSpinorMatrix vectorSpinorRep b = -(1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hinv : (-1 : SL2C)⁻¹ = -1 :=
    inv_eq_of_mul_eq_one_right (by ext i j; fin_cases i <;> fin_cases j <;> simp)
  have hneg (A B : SL2C)
      (hAB : ∀ ν : Fin 4, (A : Matrix (Fin 2) (Fin 2) ℂ) * hermMatC (Pi.single ν 1) *
          ((B⁻¹ : SL2C) : Matrix (Fin 2) (Fin 2) ℂ) = -hermMatC (Pi.single ν 1)) :
      vectorSpinorRep.holoRep (A, B) = -(1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    ext μ ν
    change unhermC ((A : Matrix (Fin 2) (Fin 2) ℂ) * hermMatC (Pi.single ν 1) *
        ((B⁻¹ : SL2C) : Matrix (Fin 2) (Fin 2) ℂ)) μ = -(1 : Matrix (Fin 4) (Fin 4) ℂ) μ ν
    rw [hAB ν, ← hermMatC_neg, unhermC_hermMatC, Pi.neg_apply, Pi.single_apply]
    by_cases hμν : μ = ν <;> simp [hμν, Matrix.one_apply]
  have hneg1 : vectorSpinorRep.holoRep (-1, 1) = -1 := hneg (-1) 1 (fun _ => by simp)
  have h1neg : vectorSpinorRep.holoRep (1, -1) = -1 := hneg 1 (-1) (fun _ => by rw [hinv]; simp)
  unfold cptSpinorMatrix
  rw [show cptPhaseScalar vectorSpinorRep = 1 by unfold cptPhaseScalar; simp [vectorSpinorRep], one_smul]
  cases b
  · simp only [Bool.not_false, slotHoloRep, slotSpinorRep, conjSpinorRep, ↓reduceIte]
    change (vectorSpinorRep.holoRep ((1 : SL2C)⁻¹, (-1 : SL2C)⁻¹))ᵀ = -1
    rw [inv_one, hinv, h1neg, Matrix.transpose_neg, Matrix.transpose_one]
  · simp only [Bool.not_true, slotHoloRep, slotSpinorRep]; exact hneg1

/-! ### Section 2: Coordinate Derivative on `TestFn4D` & Lorentz Covariance -/

/-- Coordinate partial derivative `∂_μ : TestFn4D →L[ℂ] TestFn4D`. -/
def coordDerivTestFn (μ : Fin 4) : TestFn4D →L[ℂ] TestFn4D :=
  (SchwartzMap.evalCLM ℂ Momentum ℂ (Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ))).comp
    (SchwartzMap.fderivCLM ℂ Momentum ℂ)

private lemma coordDerivTestFn_apply (μ : Fin 4) (f : TestFn4D) (x : Momentum) :
    coordDerivTestFn μ f x = fderiv ℝ (⇑f) x (Pi.single μ 1) := rfl

private lemma coordDerivTestFn_eq_schwartzCoordDeriv (μ : Fin 4) (f : TestFn4D) :
    coordDerivTestFn μ f = schwartzCoordDeriv μ f := by
  ext x; simp [coordDerivTestFn, schwartzCoordDeriv, SchwartzMap.lineDerivOp_apply_eq_fderiv]

private lemma coordDerivTestFn_conj (μ : Fin 4) (f : TestFn4D) :
    coordDerivTestFn μ (conjTestFn f) = conjTestFn (coordDerivTestFn μ f) := by
  ext x
  rw [coordDerivTestFn_apply, conjTestFn_apply, coordDerivTestFn_apply]
  have hfn : (⇑(conjTestFn f) : Momentum → ℂ) = Complex.conjCLE ∘ (⇑f : Momentum → ℂ) :=
    funext fun y => by simp [conjTestFn_apply]
  rw [hfn]
  have hfderiv : fderiv ℝ (Complex.conjCLE ∘ (⇑f : Momentum → ℂ)) x =
      Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ (⇑f) x) :=
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x f.differentiableAt.hasFDerivAt).fderiv
  rw [hfderiv]; rfl

private lemma tsupport_coordDerivTestFn_subset (μ : Fin 4) (f : TestFn4D) :
    tsupport (coordDerivTestFn μ f : Momentum → ℂ) ⊆ tsupport (f : Momentum → ℂ) := by
  refine closure_minimal (fun x hx => ?_) isClosed_closure
  by_contra hnot
  have hev : (⇑f : Momentum → ℂ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
  have hfd : fderiv ℝ (⇑f) x = 0 := by
    rw [hev.fderiv_eq]; exact fderiv_const_apply (0 : ℂ)
  exact hx (by rw [coordDerivTestFn_apply, hfd]; rfl)

private lemma lorentzMat_metric_row_orth (A : SL2C) (μ α : Fin 4) :
    ∑ ν : Fin 4, lorentzMat A μ ν * etaDiag ν * lorentzMat A α ν =
      if μ = α then etaDiag μ else 0 := by
  let ηM : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal etaDiag
  have hdiag (M N : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
      (M * ηM * N) i j = ∑ k : Fin 4, M i k * etaDiag k * N k j := by
    rw [Matrix.mul_apply]; simp_rw [ηM, Matrix.mul_diagonal]
  have hcol (γ δ : Fin 4) :
      ∑ β : Fin 4, lorentzMat A⁻¹ β γ * etaDiag β * lorentzMat A⁻¹ β δ =
        if γ = δ then etaDiag γ else 0 := by
    have h := sl2Act_preserves_minkDot A⁻¹ (Pi.single γ 1) (Pi.single δ 1)
    rw [← lorentzMat_mulVec_eq_sl2Act, ← lorentzMat_mulVec_eq_sl2Act] at h
    have hL : minkDot (lorentzMat A⁻¹ *ᵥ Pi.single γ 1) (lorentzMat A⁻¹ *ᵥ Pi.single δ 1) =
        ∑ β : Fin 4, lorentzMat A⁻¹ β γ * etaDiag β * lorentzMat A⁻¹ β δ := by
      unfold minkDot; rw [Fin.sum_univ_four]; simp [etaDiag, Matrix.mulVec_single]; ring
    have hR : minkDot (Pi.single γ 1) (Pi.single δ 1) = if γ = δ then etaDiag γ else 0 := by
      unfold minkDot; fin_cases γ <;> fin_cases δ <;> simp [etaDiag]
    rwa [hL, hR] at h
  have hmat_inv : lorentzMat A⁻¹ * lorentzMat A = 1 := by
    rw [← lorentzMat_mul, inv_mul_cancel, lorentzMat_one]
  have hmat_inv' : lorentzMat A * lorentzMat A⁻¹ = 1 := by
    rw [← lorentzMat_mul, mul_inv_cancel, lorentzMat_one]
  have hη2 : ηM * ηM = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ηM, etaDiag, Matrix.mul_apply, Fin.sum_univ_four]
  have hpres : (lorentzMat A⁻¹)ᵀ * ηM * lorentzMat A⁻¹ = ηM := by
    ext γ δ; rw [hdiag]; simpa [ηM, Matrix.diagonal_apply, Matrix.transpose_apply] using hcol γ δ
  have hΛ_eq : lorentzMat A = ηM * (lorentzMat A⁻¹)ᵀ * ηM := by
    calc lorentzMat A = ηM * ηM * lorentzMat A := by rw [hη2, Matrix.one_mul]
      _ = ηM * ((lorentzMat A⁻¹)ᵀ * ηM * lorentzMat A⁻¹) * lorentzMat A := by rw [hpres]
      _ = ηM * (lorentzMat A⁻¹)ᵀ * ηM * (lorentzMat A⁻¹ * lorentzMat A) := by simp only [Matrix.mul_assoc]
      _ = ηM * (lorentzMat A⁻¹)ᵀ * ηM := by rw [hmat_inv, Matrix.mul_one]
  have hrow : lorentzMat A * ηM * (lorentzMat A)ᵀ = ηM := by
    calc lorentzMat A * ηM * (lorentzMat A)ᵀ
        = (ηM * (lorentzMat A⁻¹)ᵀ * ηM) * ηM * (lorentzMat A)ᵀ := by rw [← hΛ_eq]
      _ = ηM * (lorentzMat A⁻¹)ᵀ * (ηM * ηM) * (lorentzMat A)ᵀ := by simp only [Matrix.mul_assoc]
      _ = ηM * ((lorentzMat A⁻¹)ᵀ * (lorentzMat A)ᵀ) := by rw [hη2, Matrix.mul_one, Matrix.mul_assoc]
      _ = ηM * (lorentzMat A * lorentzMat A⁻¹)ᵀ := by rw [Matrix.transpose_mul]
      _ = ηM := by rw [hmat_inv', Matrix.transpose_one, Matrix.mul_one]
  have hμa := congr_fun (congr_fun hrow μ) α
  rw [hdiag] at hμa
  simpa [ηM, Matrix.diagonal_apply, Matrix.transpose_apply] using hμa

private lemma coordDerivTestFn_poincareTestAct (g : PoincareCover) (ν : Fin 4) (f : TestFn4D) :
    coordDerivTestFn ν (poincareTestAct g f) =
      ∑ α : Fin 4, ((lorentzMat g.rot⁻¹ α ν : ℝ) : ℂ) • poincareTestAct g (coordDerivTestFn α f) := by
  ext x
  rw [coordDerivTestFn_apply, _root_.sum_apply]
  let L : Momentum →L[ℝ] Momentum := (sl2ActCLE g.rot⁻¹).toContinuousLinearMap
  let aff : Momentum → Momentum := fun y => L (y - g.trans)
  have hfn : (⇑(poincareTestAct g f) : Momentum → ℂ) = (⇑f : Momentum → ℂ) ∘ aff :=
    funext fun y => by simp only [poincareTestAct_apply, Function.comp_apply, aff, L]; rfl
  have haff_fd : HasFDerivAt aff L x := by
    have hsub : HasFDerivAt (fun y : Momentum => y - g.trans) (ContinuousLinearMap.id ℝ Momentum) x :=
      (hasFDerivAt_id x).sub_const g.trans
    simpa [aff] using L.hasFDerivAt.comp x hsub
  have hcomp_fd : HasFDerivAt (⇑f ∘ aff) ((fderiv ℝ (⇑f) (aff x)).comp L) x :=
    f.differentiableAt.hasFDerivAt.comp x haff_fd
  rw [hfn, hcomp_fd.fderiv]
  change (fderiv ℝ (⇑f) (aff x)) (sl2Act g.rot⁻¹ (Pi.single ν 1)) = _
  have hdecomp : sl2Act g.rot⁻¹ (Pi.single ν 1) =
      ∑ α : Fin 4, lorentzMat g.rot⁻¹ α ν • Pi.single (M := fun _ : Fin 4 => ℝ) α (1 : ℝ) := by
    rw [← lorentzMat_mulVec_eq_sl2Act]; ext β
    rw [Matrix.mulVec_single, Finset.sum_apply]
    simp [Pi.single_apply]
  rw [hdecomp, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_smul, _root_.smul_apply, poincareTestAct_apply, coordDerivTestFn_apply, Complex.real_smul, smul_eq_mul]; rfl

/-! ### Section 3: Polymorphic Contravariant Derivative Vector Field & Borchers Class -/

private def derivOpLM {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (F₀ : StandardWightmanField4D scalarSpinorRep E) (μ : Fin 4) :
    TestFn4D →ₗ[ℂ] (F₀.domain →ₗ[ℂ] F₀.domain) :=
  (-((etaDiag μ : ℝ) : ℂ)) • (F₀.field 0).comp (coordDerivTestFn μ).toLinearMap

private def derivFieldOnBg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (F₀ : StandardWightmanField4D scalarSpinorRep E) (hself : F₀.fieldAdj = F₀.field) :
    FieldOnBackground4D (backgroundOfStandardField F₀) vectorSpinorRep where
  field := derivOpLM F₀
  fieldAdj := derivOpLM F₀
  field_adj_inner α f ψ χ := by
    change ⟪(-((etaDiag α : ℝ) : ℂ)) • (F₀.field 0 (coordDerivTestFn α f) ψ : E), (χ : E)⟫_ℂ =
      ⟪(ψ : E), (-((etaDiag α : ℝ) : ℂ)) • (F₀.field 0 (coordDerivTestFn α (conjTestFn f)) χ : E)⟫_ℂ
    rw [inner_smul_left, inner_smul_right, map_neg, Complex.conj_ofReal, coordDerivTestFn_conj]
    congr 1; simpa [hself] using F₀.field_adj_inner 0 (coordDerivTestFn α f) ψ χ
  poincare_covariant g μ f ψ := by
    have hcov0 (h : TestFn4D) : F₀.U g (F₀.field 0 h ψ : E) =
        (F₀.field 0 (poincareTestAct g h) ⟨F₀.U g (ψ : E), F₀.domain_poincare_inv g ψ.2⟩ : E) := by
      have h1 := F₀.poincare_covariant g 0 h ψ
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, scalarSpinorRep,
        SpinorRep.toRealRep, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk,
        Matrix.one_apply_eq, one_smul] at h1
      exact h1
    change F₀.U g ((-((etaDiag μ : ℝ) : ℂ)) • (F₀.field 0 (coordDerivTestFn μ f) ψ : E)) =
      ∑ ν : Fin 4, (vectorSpinorRep.toRealRep g.rot⁻¹ μ ν) •
        (derivOpLM F₀ ν (poincareTestAct g f) ⟨F₀.U g (ψ : E), F₀.domain_poincare_inv g ψ.2⟩ : E)
    rw [map_smul, hcov0 (coordDerivTestFn μ f)]
    let ψg : F₀.domain := ⟨F₀.U g (ψ : E), F₀.domain_poincare_inv g ψ.2⟩
    have hcov_rhs : ∑ ν : Fin 4, (vectorSpinorRep.toRealRep g.rot⁻¹ μ ν) •
        (derivOpLM F₀ ν (poincareTestAct g f) ψg : E) =
        ∑ α : Fin 4, (-((∑ ν : Fin 4, lorentzMat g.rot⁻¹ μ ν * etaDiag ν * lorentzMat g.rot⁻¹ α ν : ℝ) : ℂ)) •
          (F₀.field 0 (poincareTestAct g (coordDerivTestFn α f)) ψg : E) := by
      have hlin (ν : Fin 4) : (F₀.field 0
            (∑ α : Fin 4, ((lorentzMat g.rot⁻¹ α ν : ℝ) : ℂ) • poincareTestAct g (coordDerivTestFn α f)) ψg : E) =
          ∑ α : Fin 4, ((lorentzMat g.rot⁻¹ α ν : ℝ) : ℂ) •
            (F₀.field 0 (poincareTestAct g (coordDerivTestFn α f)) ψg : E) := by
        rw [map_sum, LinearMap.sum_apply, Submodule.coe_sum]
        exact Finset.sum_congr rfl fun α _ => by rw [map_smul, LinearMap.smul_apply, Submodule.coe_smul_of_tower]
      simp_rw [vectorSpinorRep_toRealRep, Matrix.map_apply, derivOpLM, LinearMap.smul_apply,
        LinearMap.comp_apply, ContinuousLinearMap.coe_coe, coordDerivTestFn_poincareTestAct,
        Submodule.coe_smul_of_tower, hlin, smul_smul, Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_smul]; congr 1
      rw [Complex.ofReal_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ν _ => by push_cast; ring
    rw [hcov_rhs]
    simp_rw [lorentzMat_metric_row_orth]
    rw [Finset.sum_eq_single μ]
    · simp [ψg]
    · intro α _ hαμ; simp [Ne.symm hαμ]
    · intro h; exact absurd (Finset.mem_univ μ) h
  field_weak_continuous α φ ψ := by
    have hcont := (F₀.field_weak_continuous 0 φ ψ).comp (coordDerivTestFn α).continuous
    have heq : (fun f : TestFn4D => ⟪(φ : E), (derivOpLM F₀ α f ψ : E)⟫_ℂ) =
        fun f => (-((etaDiag α : ℝ) : ℂ)) * ⟪(φ : E), (F₀.field 0 (coordDerivTestFn α f) ψ : E)⟫_ℂ :=
      funext fun f => by
        change ⟪(φ : E), (-((etaDiag α : ℝ) : ℂ)) • (F₀.field 0 (coordDerivTestFn α f) ψ : E)⟫_ℂ = _
        rw [inner_smul_right]
    change Continuous (fun f : TestFn4D => ⟪(φ : E), (derivOpLM F₀ α f ψ : E)⟫_ℂ)
    rw [heq]; exact continuous_const.mul hcont

private lemma deriv_vacuum_cyclic_of_kleinGordon {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (F₀ : StandardWightmanField4D scalarSpinorRep E) (hself : F₀.fieldAdj = F₀.field)
    {m : ℝ} (hm : 0 < m)
    (hkg : ∀ (f : TestFn4D) (u : F₀.domain),
      ∑ μ : Fin 4, derivOpLM F₀ μ (coordDerivTestFn μ f) u = ((m ^ 2 : ℝ) : ℂ) • F₀.field 0 f u) :
    Dense (Submodule.span ℂ
      (localPureStarFieldMonomials (derivFieldOnBg F₀ hself).toPureWightmanField4D Set.univ) : Set E) := by
  let S := Submodule.span ℂ
    (localPureStarFieldMonomials (derivFieldOnBg F₀ hself).toPureWightmanField4D Set.univ)
  let evalD : BorchersWord 4 → F₀.domain :=
    evalPureStarWord (derivFieldOnBg F₀ hself).toPureWightmanField4D
  have hcoe : ∀ (ls : List (ℂ × BorchersWord 4)),
      ((ls.map fun q => q.1 • evalD q.2).sum : E) = (ls.map fun p => p.1 • (evalD p.2 : E)).sum := by
    intro ls; induction ls with
    | nil => rfl
    | cons q ls' ih => simp only [List.map_cons, List.sum_cons, Submodule.coe_add, Submodule.coe_smul_of_tower, ih]
  have hcl : ∀ (w : BorchersWord 1), (evalPureStarWord F₀.toPureWightmanField4D w : E) ∈ S := by
    have hlin : ∀ (w : BorchersWord 1),
        ∃ (l : List (ℂ × BorchersWord 4)),
          (evalPureStarWord F₀.toPureWightmanField4D w : E) =
            (l.map fun p => p.1 • (evalD p.2 : E)).sum := by
      intro w; induction w with
      | nil => exact ⟨[(1, [])], by simp [evalPureStarWord, evalD]; rfl⟩
      | cons p w' ih =>
        rcases p with ⟨b, α, f⟩
        have hα0 : α = 0 := Fin.eq_zero α; subst hα0
        rcases ih with ⟨l, hl⟩
        have hdom_eq : evalPureStarWord F₀.toPureWightmanField4D w' =
            (l.map fun q => q.1 • evalD q.2).sum := Subtype.ext (hl.trans (hcoe l).symm)
        have hop_f : evalPureStarWord F₀.toPureWightmanField4D ((b, 0, f) :: w') =
            F₀.field 0 f (evalPureStarWord F₀.toPureWightmanField4D w') := by
          cases b; · rfl
          · simp only [evalPureStarWord, pureFieldOrAdj, ↓reduceIte, hself]
        have hm2 : ((m ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hm.ne')
        have hstep_ls : ∀ (ls : List (ℂ × BorchersWord 4)),
            (F₀.field 0 f (ls.map fun q => q.1 • evalD q.2).sum : E) =
              ((ls.flatMap fun q => (List.finRange 4).map fun μ =>
                (((m ^ 2 : ℝ) : ℂ)⁻¹ * q.1, (false, μ, coordDerivTestFn μ f) :: q.2)).map
                fun p => p.1 • (evalD p.2 : E)).sum := by
          intro ls; induction ls with
          | nil => simp
          | cons q ls' ihls =>
            simp only [List.map_cons, List.sum_cons, map_add, map_smul, List.flatMap_cons,
              List.map_append, List.sum_append, Submodule.coe_add, Submodule.coe_smul_of_tower]
            rw [ihls]; congr 1
            have hkgq := congr_arg Subtype.val (hkg f (evalD q.2))
            rw [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hkgq
            have hdiv : (F₀.field 0 f (evalD q.2) : E) =
                ((m ^ 2 : ℝ) : ℂ)⁻¹ • ∑ μ : Fin 4, (derivOpLM F₀ μ (coordDerivTestFn μ f) (evalD q.2) : E) := by
              rw [hkgq, smul_smul, inv_mul_cancel₀ hm2, one_smul]
            rw [hdiv, smul_comm, Finset.smul_sum, Finset.smul_sum]
            simp only [List.map_map, Function.comp_def, evalD, evalPureStarWord, pureFieldOrAdj,
              Bool.false_eq_true, ↓reduceIte]
            rw [← Fin.sum_univ_def]
            refine Finset.sum_congr rfl fun μ _ => by rw [smul_smul]; rfl
        exact ⟨l.flatMap fun q => (List.finRange 4).map fun μ =>
            (((m ^ 2 : ℝ) : ℂ)⁻¹ * q.1, (false, μ, coordDerivTestFn μ f) :: q.2),
          by rw [hop_f, hdom_eq]; exact hstep_ls l⟩
    intro w; rcases hlin w with ⟨l, hl⟩; rw [hl]; clear hl
    induction l with
    | nil => exact Submodule.zero_mem S
    | cons q ls' ih =>
      simp only [List.map_cons, List.sum_cons]
      exact Submodule.add_mem S (Submodule.smul_mem S q.1
        (Submodule.subset_span ⟨q.2, fun _ _ => Set.subset_univ _, rfl⟩)) ih
  exact F₀.vacuum_cyclic.mono (Submodule.span_le.mpr (by rintro _ ⟨w, _, rfl⟩; exact hcl w))

private theorem deriv_borchers_class_of_kleinGordon {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (F₀ : StandardWightmanField4D scalarSpinorRep E) (hself : F₀.fieldAdj = F₀.field)
    (hcomm : PureStarOpSpacelikeComm F₀.toPureWightmanField4D)
    {m : ℝ} (hm : 0 < m)
    (hkg : ∀ (f : TestFn4D) (u : F₀.domain),
      ∑ μ : Fin 4, derivOpLM F₀ μ (coordDerivTestFn μ f) u = ((m ^ 2 : ℝ) : ℂ) • F₀.field 0 f u)
    (hnontriv0 : ∃ f₀ : TestFn4D, (F₀.field 0 f₀ ⟨F₀.Ω, F₀.Ω_mem_domain⟩ : E) ≠ 0) :
    let φBg := fieldOnBackgroundOfStandardField F₀
    let dφBg := derivFieldOnBg F₀ hself
    let hloc0 : RightStatisticsLocality F₀ :=
      ⟨fun _ => hcomm, fun hodd => absurd ⟨0, rfl⟩ (Nat.not_even_iff_odd.mpr hodd)⟩
    let hwlc_φ : WeakLocalCommutativity4D F₀ :=
      weakLocalCommutativity_of_locality F₀ isHolomorphicSpinorRep_scalar hloc0
    let Θ := cptOpOfWLC F₀ isHolomorphicSpinorRep_scalar hwlc_φ
    RelativelyLocal4D φBg dφBg ∧
    RelativelyLocal4D dφBg dφBg ∧
    (∃ (μ : Fin 4) (f : TestFn4D), (derivOpLM F₀ μ f ⟨F₀.Ω, F₀.Ω_mem_domain⟩ : E) ≠ 0) ∧
    (∀ (μ : Fin 4) (f : TestFn4D) (w : BorchersWord 1),
      ∃ hmem : Θ (evalPureStarWord F₀.toPureWightmanField4D w : E) ∈ F₀.domain,
        Θ (derivOpLM F₀ μ f (evalPureStarWord F₀.toPureWightmanField4D w) : E) =
          -(derivOpLM F₀ μ (cptTestFn f)
              ⟨Θ (evalPureStarWord F₀.toPureWightmanField4D w : E), hmem⟩ : E)) ∧
    IsCPTOperatorOn4D (dφBg.toStandardWightmanField4D (deriv_vacuum_cyclic_of_kleinGordon F₀ hself hm hkg)) Θ := by
  intro φBg dφBg hloc0 hwlc_φ Θ
  let bg := backgroundOfStandardField F₀
  have hcomm_field (f g : TestFn4D) (hsp : SpacelikeSeparated f g) (u : F₀.domain) :
      F₀.field 0 f (F₀.field 0 g u) = F₀.field 0 g (F₀.field 0 f u) :=
    sub_eq_zero.mp (hcomm false false 0 0 f g hsp u)
  have hloc_φ : RelativelyLocal4D φBg φBg := by
    intro b₁ b₂ α β f g hsep u
    have hα0 : α = 0 := Fin.eq_zero α; have hβ0 : β = 0 := Fin.eq_zero β; subst hα0; subst hβ0
    have hsp : SpacelikeSeparated f g := fun x y hx hy =>
      hsep x (subset_tsupport _ hx) y (subset_tsupport _ hy)
    have hsign : (-1 : ℂ) ^ (scalarSpinorRep.parity * scalarSpinorRep.parity) = 1 := rfl
    have hc := hcomm_field f g hsp u
    rw [hsign, one_smul]; cases b₁ <;> cases b₂ <;>
      (simp only [FieldOnBackground4D.op, φBg, fieldOnBackgroundOfStandardField, Bool.false_eq_true, ↓reduceIte, hself]; exact hc)
  have hrel : RelativelyLocal4D φBg dφBg := by
    intro b₁ b₂ α μ f g hsep u
    have hα0 : α = 0 := Fin.eq_zero α; subst hα0
    have hsp : SpacelikeSeparated f (coordDerivTestFn μ g) := fun x y hx hy =>
      hsep x (subset_tsupport _ hx) y (tsupport_coordDerivTestFn_subset μ g (subset_tsupport _ hy))
    have hsign : (-1 : ℂ) ^ (scalarSpinorRep.parity * vectorSpinorRep.parity) = 1 := rfl
    have hc : F₀.field 0 f (derivOpLM F₀ μ g u) = derivOpLM F₀ μ g (F₀.field 0 f u) := by
      change F₀.field 0 f ((-((etaDiag μ : ℝ) : ℂ)) • F₀.field 0 (coordDerivTestFn μ g) u) =
        (-((etaDiag μ : ℝ) : ℂ)) • F₀.field 0 (coordDerivTestFn μ g) (F₀.field 0 f u)
      rw [map_smul]; exact congr_arg (((-((etaDiag μ : ℝ) : ℂ)) • ·)) (hcomm_field f (coordDerivTestFn μ g) hsp u)
    rw [hsign, one_smul]; cases b₁ <;> cases b₂ <;>
      (simp only [FieldOnBackground4D.op, φBg, fieldOnBackgroundOfStandardField, dφBg, derivFieldOnBg,
        Bool.false_eq_true, ↓reduceIte, hself]; exact hc)
  have hpar : Even scalarSpinorRep.parity ↔ Even vectorSpinorRep.parity := by
    simp [scalarSpinorRep, vectorSpinorRep]
  have hself_dφ : RelativelyLocal4D dφBg dφBg :=
    borchers_self_locality_same_parity φBg isHolomorphicSpinorRep_scalar F₀.vacuum_cyclic hloc_φ
      dφBg isHolomorphicSpinorRep_vector4D hpar hrel
  have hnontriv : ∃ (μ : Fin 4) (f : TestFn4D), (derivOpLM F₀ μ f ⟨F₀.Ω, F₀.Ω_mem_domain⟩ : E) ≠ 0 := by
    obtain ⟨f₀, hf₀_ne⟩ := hnontriv0
    by_contra hall; push Not at hall
    have hkg0 := congr_arg Subtype.val (hkg f₀ ⟨F₀.Ω, F₀.Ω_mem_domain⟩)
    rw [Submodule.coe_sum, Submodule.coe_smul_of_tower] at hkg0
    have hsum0 : ∑ μ : Fin 4, (derivOpLM F₀ μ (coordDerivTestFn μ f₀) ⟨F₀.Ω, F₀.Ω_mem_domain⟩ : E) = 0 :=
      Finset.sum_eq_zero fun μ _ => hall μ (coordDerivTestFn μ f₀)
    rw [hsum0] at hkg0
    have hm2 : ((m ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 hm.ne')
    exact hf₀_ne ((smul_eq_zero.mp hkg0.symm).resolve_left hm2)
  have hshared := borchers_shared_cpt_on_borchers φBg isHolomorphicSpinorRep_scalar F₀.vacuum_cyclic hloc_φ
    dφBg isHolomorphicSpinorRep_vector4D hpar hrel
  have hΘ_sign : ∀ (μ : Fin 4) (f : TestFn4D) (w : BorchersWord 1),
      ∃ hmem : Θ (evalPureStarWord F₀.toPureWightmanField4D w : E) ∈ F₀.domain,
        Θ (derivOpLM F₀ μ f (evalPureStarWord F₀.toPureWightmanField4D w) : E) =
          -(derivOpLM F₀ μ (cptTestFn f)
              ⟨Θ (evalPureStarWord F₀.toPureWightmanField4D w : E), hmem⟩ : E) := by
    intro μ f w
    have hmem : Θ (evalPureStarWord F₀.toPureWightmanField4D w : E) ∈ F₀.domain := by
      rw [cptOpOfWLC_apply, cptCLMOfWLC_evalPureStarWord]
      exact (pureCptWordEval F₀.toPureWightmanField4D w).2
    refine ⟨hmem, ?_⟩
    have hdom : (⟨Θ (evalPureStarWord F₀.toPureWightmanField4D w : E), hmem⟩ : F₀.domain) =
        pureCptWordEval F₀.toPureWightmanField4D w :=
      Subtype.ext ((cptOpOfWLC_apply F₀ isHolomorphicSpinorRep_scalar hwlc_φ _).trans
        (cptCLMOfWLC_evalPureStarWord F₀ isHolomorphicSpinorRep_scalar hwlc_φ w))
    have heq := hshared false μ f w
    simp only [cptSpinorMatrix_vector4D, Matrix.neg_apply, Matrix.one_apply] at heq
    rw [Finset.sum_eq_single μ] at heq
    · simp only [↓reduceIte, neg_one_smul, FieldOnBackground4D.op, Bool.false_eq_true, Bool.not_false,
        dφBg, derivFieldOnBg] at heq
      rw [hdom]
      exact heq
    · intro γ _ hγμ; simp [Ne.symm hγμ]
    · intro h; exact absurd (Finset.mem_univ μ) h
  let Cφ : CyclicLocalFieldOn bg := ⟨1, scalarSpinorRep, isHolomorphicSpinorRep_scalar, φBg, F₀.vacuum_cyclic, hloc_φ⟩
  let Cdφ : CyclicLocalFieldOn bg :=
    ⟨4, vectorSpinorRep, isHolomorphicSpinorRep_vector4D, dφBg,
      deriv_vacuum_cyclic_of_kleinGordon F₀ hself hm hkg, hself_dφ⟩
  have hΘ_dφ : IsCPTOperatorOn4D (dφBg.toStandardWightmanField4D (deriv_vacuum_cyclic_of_kleinGordon F₀ hself hm hkg)) Θ :=
    (borchersClass4D_shared_cpt bg Cφ Cdφ hrel hpar).1
  exact ⟨hrel, hself_dφ, hnontriv, hΘ_sign, hΘ_dφ⟩

/-! ### Section 4: 4D Free Massive Klein–Gordon Derivative Witness -/

private lemma fourier4D_kleinGordonTestOp (h : TestFn4D) (p : Momentum) :
    fourier4D (⇑(∑ μ : Fin 4, (-((etaDiag μ : ℝ) : ℂ)) • coordDerivTestFn μ (coordDerivTestFn μ h))) p =
      ((minkNormSq p : ℝ) : ℂ) * fourier4D (⇑h) p := by
  have hdiff (h' : TestFn4D) (μ : Fin 4) (x : Momentum) :
      Differentiable ℝ (fun t : ℝ => h' (Function.update x μ t)) := fun t =>
    h'.differentiableAt.comp t (differentiableAt_pi.mpr fun ν => by
      by_cases hν : ν = μ; · subst hν; simp [Function.update]
      · simp [Function.update, hν])
  have h2 (μ : Fin 4) : fourier4D (coordDerivTestFn μ (coordDerivTestFn μ h)) p =
      -((p μ ^ 2 : ℝ) : ℂ) * fourier4D h p := by
    rw [coordDerivTestFn_eq_schwartzCoordDeriv, coordDerivTestFn_eq_schwartzCoordDeriv,
      ← coordDeriv_schwartz_eq, ← coordDeriv_schwartz_eq,
      fourier4D_coordDeriv μ _ p (by rw [coordDeriv_schwartz_eq]; exact hdiff _ μ)
        (by rw [coordDeriv_schwartz_eq]; exact (schwartzCoordDeriv μ h).integrable)
        (by rw [coordDeriv_schwartz_eq, coordDeriv_schwartz_eq]; exact (schwartzCoordDeriv μ _).integrable),
      fourier4D_coordDeriv μ h p (hdiff h μ) h.integrable
        (by rw [coordDeriv_schwartz_eq]; exact (schwartzCoordDeriv μ h).integrable)]
    have heta2 : etaDiag μ * etaDiag μ = 1 := by fin_cases μ <;> simp [etaDiag]
    rw [← mul_assoc]; congr 1; push_cast
    linear_combination ((etaDiag μ : ℂ) * (p μ : ℂ)) ^ 2 * Complex.I_sq -
      (p μ : ℂ) ^ 2 * (by exact_mod_cast heta2 : (etaDiag μ : ℂ) * (etaDiag μ : ℂ) = 1)
  have hint_ph (h' : TestFn4D) : Integrable (fun x : Momentum => Complex.exp (I * (minkDot p x : ℂ)) * h' x) volume :=
    h'.integrable.norm.mono' ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (by unfold minkDot; fun_prop)))).aestronglyMeasurable.mul h'.continuous.aestronglyMeasurable)
      (ae_of_all _ fun x => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hfour_sum :
      fourier4D (⇑(∑ μ : Fin 4, (-((etaDiag μ : ℝ) : ℂ)) • coordDerivTestFn μ (coordDerivTestFn μ h))) p =
      ∑ μ : Fin 4, (-((etaDiag μ : ℝ) : ℂ)) * fourier4D (⇑(coordDerivTestFn μ (coordDerivTestFn μ h))) p := by
    unfold fourier4D
    have hfn : ∀ x : Momentum, Complex.exp (I * (minkDot p x : ℂ)) *
          (⇑(∑ μ : Fin 4, (-((etaDiag μ : ℝ) : ℂ)) • coordDerivTestFn μ (coordDerivTestFn μ h))) x =
        ∑ μ : Fin 4, (-((etaDiag μ : ℝ) : ℂ)) *
          (Complex.exp (I * (minkDot p x : ℂ)) * coordDerivTestFn μ (coordDerivTestFn μ h) x) := fun x => by
      rw [_root_.sum_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun μ _ => by rw [_root_.smul_apply, smul_eq_mul]; ring
    rw [integral_congr_ae (ae_of_all _ hfn)]
    rw [integral_finsetSum _ fun μ _ => (hint_ph _).const_mul _]
    exact Finset.sum_congr rfl fun μ _ => integral_const_mul _ _
  rw [hfour_sum]
  simp_rw [h2, ← mul_assoc, ← Finset.sum_mul, Fin.sum_univ_four, minkNormSq_eq]
  refine congr_arg (· * fourier4D h p) ?_
  simp only [etaDiag, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons]
  push_cast; ring

private lemma linMap_sum_smul {D : Type*} [AddCommGroup D] [Module ℂ D]
    (T : TestFn4D →ₗ[ℂ] (D →ₗ[ℂ] D)) (c : Fin 4 → ℂ) (f : Fin 4 → TestFn4D) (u : D) :
    ∑ μ : Fin 4, c μ • T (f μ) u = T (∑ μ : Fin 4, c μ • f μ) u := by
  rw [map_sum, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun μ _ => by rw [map_smul, LinearMap.smul_apply]

private lemma freeScalarDomainOp_eq_of_fourier {m : ℝ} (hm : 0 < m) (f₁ f₂ : TestFn4D)
    (hpos : ∀ q : Fin 3 → ℝ, fourierOnShell hm f₁ q = fourierOnShell hm f₂ q)
    (hneg : ∀ q : Fin 3 → ℝ, fourierOnShell hm (conjTestFn f₁) q = fourierOnShell hm (conjTestFn f₂) q)
    (u : bosonicFockDomain m) :
    freeScalarDomainOp hm f₁ u = freeScalarDomainOp hm f₂ u := by
  have hpos_lp : posShellLp hm (schwartzToFreeTestFn hm f₁) = posShellLp hm (schwartzToFreeTestFn hm f₂) := by
    unfold posShellLp; apply Lp.ext
    filter_upwards [(schwartzToFreeTestFn hm f₁).mem_pos.coeFn_toLp,
      (schwartzToFreeTestFn hm f₂).mem_pos.coeFn_toLp] with q h1 h2
    rw [h1, h2]; exact hpos q
  have hneg_lp : negShellLp hm (schwartzToFreeTestFn hm f₁) = negShellLp hm (schwartzToFreeTestFn hm f₂) := by
    unfold negShellLp; apply Lp.ext
    filter_upwards [(schwartzToFreeTestFn hm f₁).mem_neg.coeFn_toLp,
      (schwartzToFreeTestFn hm f₂).mem_neg.coeFn_toLp] with q h1 h2
    rw [h1, h2]; exact hneg q
  apply Subtype.ext
  exact congr_arg (fockDomEmbed m) (by simp only [freeScalarField, hpos_lp, hneg_lp])

/-- Smeared contravariant derivative vector field `(∂^μ φ)(f) := -η^{μμ} • φ(∂_μ f)` on
`bosonicFockDomain m`. -/
def freeScalarDerivOpLM {m : ℝ} (hm : 0 < m) (μ : Fin 4) :
    TestFn4D →ₗ[ℂ] (bosonicFockDomain m →ₗ[ℂ] bosonicFockDomain m) :=
  derivOpLM (freeScalarStandardWightmanField hm) μ

/-- Exact Klein–Gordon operator identity on `bosonicFockDomain m`:
`∑ μ : Fin 4, (∂^μ φ)(∂_μ f) u = m² • φ(f) u`. -/
theorem freeScalarDeriv_kleinGordon {m : ℝ} (hm : 0 < m) (f : TestFn4D) (u : bosonicFockDomain m) :
    ∑ μ : Fin 4, freeScalarDerivOpLM hm μ (coordDerivTestFn μ f) u =
      ((m ^ 2 : ℝ) : ℂ) • freeScalarDomainOp hm f u := by
  let g : TestFn4D := ∑ μ : Fin 4, (-((etaDiag μ : ℝ) : ℂ)) • coordDerivTestFn μ (coordDerivTestFn μ f)
  have hsum_eq : ∑ μ : Fin 4, freeScalarDerivOpLM hm μ (coordDerivTestFn μ f) u =
      freeScalarDomainOp hm g u :=
    linMap_sum_smul (freeScalarDomainOpLM hm) (fun μ => -((etaDiag μ : ℝ) : ℂ))
      (fun μ => coordDerivTestFn μ (coordDerivTestFn μ f)) u
  have hfour_smul (c : ℂ) (h : TestFn4D) (p : Momentum) :
      fourier4D (⇑(c • h)) p = c * fourier4D (⇑h) p := by
    unfold fourier4D; rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only; rw [_root_.smul_apply, smul_eq_mul]; ring
  have hconj_g : conjTestFn g =
      ∑ μ : Fin 4, (-((etaDiag μ : ℝ) : ℂ)) • coordDerivTestFn μ (coordDerivTestFn μ (conjTestFn f)) := by
    ext x
    simp only [g, conjTestFn_apply, _root_.sum_apply, _root_.smul_apply, smul_eq_mul,
      star_sum, star_mul, star_neg, Complex.star_def, Complex.conj_ofReal, coordDerivTestFn_conj]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hconj_smul : conjTestFn (((m ^ 2 : ℝ) : ℂ) • f) = ((m ^ 2 : ℝ) : ℂ) • conjTestFn f := by
    ext x; simp [conjTestFn_apply, Complex.conj_ofReal]
  have hop_eq : freeScalarDomainOp hm g u = freeScalarDomainOp hm (((m ^ 2 : ℝ) : ℂ) • f) u :=
    freeScalarDomainOp_eq_of_fourier hm g (((m ^ 2 : ℝ) : ℂ) • f)
      (fun q => by
        rw [fourierOnShell, fourierOnShell, hfour_smul, fourier4D_kleinGordonTestOp f,
          onShellFourMom_minkNormSq hm q])
      (fun q => by
        rw [fourierOnShell, fourierOnShell, hconj_g, hconj_smul, hfour_smul,
          fourier4D_kleinGordonTestOp (conjTestFn f), onShellFourMom_minkNormSq hm q]) u
  exact (hsum_eq.trans hop_eq).trans
    (LinearMap.congr_fun ((freeScalarDomainOpLM hm).map_smul ((m ^ 2 : ℝ) : ℂ) f) u)

/-- The contravariant derivative vector field `∂^μ φ` viewed as a `FieldOnBackground4D` on the
free massive scalar background. -/
def freeScalarDerivFieldOnBg {m : ℝ} (hm : 0 < m) :
    FieldOnBackground4D (backgroundOfStandardField (freeScalarStandardWightmanField hm)) vectorSpinorRep :=
  derivFieldOnBg (freeScalarStandardWightmanField hm) rfl

/-- Global vacuum cyclicity of the contravariant derivative vector field `∂^μ φ`. -/
theorem freeScalarDeriv_vacuum_cyclic {m : ℝ} (hm : 0 < m) :
    Dense (Submodule.span ℂ
      (localPureStarFieldMonomials (freeScalarDerivFieldOnBg hm).toPureWightmanField4D Set.univ) :
      Set (BosonicFockHilbert m)) :=
  deriv_vacuum_cyclic_of_kleinGordon (freeScalarStandardWightmanField hm) rfl hm
    (freeScalarDeriv_kleinGordon hm)

/-- Full `StandardWightmanField4D` instance for the contravariant derivative vector field `∂^μ φ`. -/
def freeScalarDerivField {m : ℝ} (hm : 0 < m) :
    StandardWightmanField4D vectorSpinorRep (BosonicFockHilbert m) :=
  (freeScalarDerivFieldOnBg hm).toStandardWightmanField4D (freeScalarDeriv_vacuum_cyclic hm)

/-- **Concrete 4D Borchers-Class Witness (`φ` and `∂^μ φ`):**
For every `m > 0`, on the 4D free massive Klein–Gordon Fock space `BosonicFockHilbert m`:
1. `φ` and the contravariant vector derivative field `∂^μ φ` are relatively spacelike local and
   lie in the same Borchers equivalence class (`BorchersClassRel`);
2. `∂^μ φ` is self-local (`RelativelyLocal4D`);
3. `∂^μ φ` is non-trivial (`∃ μ f, (∂^μ φ)(f) Ω ≠ 0`);
4. The **exact same** unique antiunitary CPT operator `Θ` of `φ` acts on `∂^μ φ` with the
   **explicit `-1` sign** coming from `∂_μ(-x) = -∂_μ`:
   `Θ ((∂^μ φ)(f) (evalPureStarWord φ w)) = -((∂^μ φ)(cptTestFn f) ⟨Θ (...), _⟩)`. -/
theorem freeScalar_and_deriv_borchers_class_4d {m : ℝ} (hm : 0 < m) :
    let φBg := fieldOnBackgroundOfStandardField (freeScalarStandardWightmanField hm)
    let dφBg := freeScalarDerivFieldOnBg hm
    let hloc0 : RightStatisticsLocality (freeScalarStandardWightmanField hm) :=
      ⟨fun _ => freeScalarPureWightmanField_star_comm hm,
       fun hodd => absurd ⟨0, rfl⟩ (Nat.not_even_iff_odd.mpr hodd)⟩
    let hwlc_φ : WeakLocalCommutativity4D (freeScalarStandardWightmanField hm) :=
      weakLocalCommutativity_of_locality (freeScalarStandardWightmanField hm)
        isHolomorphicSpinorRep_scalar hloc0
    let Θ := cptOpOfWLC (freeScalarStandardWightmanField hm) isHolomorphicSpinorRep_scalar hwlc_φ
    RelativelyLocal4D φBg dφBg ∧
    RelativelyLocal4D dφBg dφBg ∧
    (∃ (μ : Fin 4) (f : TestFn4D),
      (freeScalarDerivOpLM hm μ f ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ :
        BosonicFockHilbert m) ≠ 0) ∧
    (∀ (μ : Fin 4) (f : TestFn4D) (w : BorchersWord 1),
      ∃ hmem : Θ (evalPureStarWord (freeScalarPureWightmanField hm) w : BosonicFockHilbert m) ∈
          bosonicFockDomain m,
        Θ (freeScalarDerivOpLM hm μ f (evalPureStarWord (freeScalarPureWightmanField hm) w) :
            BosonicFockHilbert m) =
          -(freeScalarDerivOpLM hm μ (cptTestFn f)
              ⟨Θ (evalPureStarWord (freeScalarPureWightmanField hm) w : BosonicFockHilbert m), hmem⟩ :
              BosonicFockHilbert m)) ∧
    IsCPTOperatorOn4D (freeScalarDerivField hm) Θ :=
  (freeScalar_reeh_schlieder_unit_ball_witness hm).2.2.elim fun f₀ hf₀ =>
    deriv_borchers_class_of_kleinGordon (freeScalarStandardWightmanField hm) rfl
      (freeScalarPureWightmanField_star_comm hm) hm (freeScalarDeriv_kleinGordon hm)
      ⟨f₀, norm_pos_iff.mp hf₀.2⟩

end
end SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D
