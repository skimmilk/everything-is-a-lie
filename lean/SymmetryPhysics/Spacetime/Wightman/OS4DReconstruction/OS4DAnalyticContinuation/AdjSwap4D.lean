/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.WightmanCluster4D
import SymmetryPhysics.Spacetime.Wightman.BargmannHallWightmanN

/-!
# BHW Extended-Tube Continuation and Adjacent-Point Difference Swap

Constructs the Bargmann–Hall–Wightman extended-tube continuation `osWightmanExt4D E m` of
`tubeLaplace m (osWightmanDiff4D E m)` and the induced adjacent-point transposition `adjSwapDiff`
in difference coordinates:

1. `osWightmanExt4D`: globally holomorphic, `SL(2, ℂ) × SL(2, ℂ)`-invariant extension to
   `ExtendedTube m` agreeing with `tubeLaplace m (osWightmanDiff4D E m)` on `ForwardTube m`.
2. `complexBoost03_mulVec` & `complexBoost03_euclidWickOfDiff`: exact action of the complex
   `(0, 3)` boost `complexBoost03Pair θ := (complexBoost03SL2C θ, complexBoost03SL2C (-θ))`
   on `ℂ⁴` and its coincidence with the real `SO(4)` rotation `euclidRot03 (-θ)` on
   `euclidWickOfDiff`.
3. `adjSwapDiff`, `adjSwapDiffC`, `adjSwapDiffSchwartz`, `diffMarginal_perm_swap`, and
   `schwingerDiff4D_adjSwap_inv`: induced adjacent-point transposition in difference coordinates,
   measure preservation, and exact Euclidean invariance from `(E3)` `E.perm_inv`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
open SymmetryPhysics.QFT2D.Phi42D
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped Matrix BigOperators Classical

noncomputable section

/-! ### Bargmann–Hall–Wightman Extension `osWightmanExt4D` -/

lemma tubeLaplace_osWightmanDiff4D_sl2_inv (E : OS1975SchwingerSystem4D) (m : ℕ) (A : SL2C)
    {z : Fin m → (Fin 4 → ℂ)} (hz : z ∈ Spacetime.WightmanTube.ForwardTube m) :
    tubeLaplace m (osWightmanDiff4D E m)
      (complexLorentzActConfig (ofRealLorentz (sl2cToLorentz A)) z) =
      tubeLaplace m (osWightmanDiff4D E m) z := by
  have h1 := tubeLaplace_sl2c_covariant_general (ι := Unit) (W := fun _ => osWightmanDiff4D E m)
    (fun _ => osWightmanDiff4D_forwardConeSupport E m) A (fun _ _ => 1)
    (fun _ φ => by simp [osWightmanDiff4D_sl2_inv]) () hz
  simp only [Fintype.sum_unique, one_mul] at h1
  rwa [sl2cPairActConfig_real] at h1

/-- Globally holomorphic, `SL(2, ℂ) × SL(2, ℂ)`-invariant BHW extension of `tubeLaplace m (osWightmanDiff4D E m)`. -/
def osWightmanExt4D (E : OS1975SchwingerSystem4D) (m : ℕ) : (Fin m → (Fin 4 → ℂ)) → ℂ :=
  bhwExtendScalar (tubeLaplace m (osWightmanDiff4D E m))

lemma osWightmanExt4D_differentiableOn (E : OS1975SchwingerSystem4D) (m : ℕ) :
    DifferentiableOn ℂ (osWightmanExt4D E m) (Spacetime.WightmanTube.ExtendedTube m) :=
  (bargmann_hall_wightman_npt_scalar (differentiableOn_tubeLaplace m (osWightmanDiff4D E m))
    (fun A _ hz => tubeLaplace_osWightmanDiff4D_sl2_inv E m A hz)).1

lemma osWightmanExt4D_eq_tubeLaplace (E : OS1975SchwingerSystem4D) (m : ℕ)
    {z : Fin m → (Fin 4 → ℂ)} (hz : z ∈ Spacetime.WightmanTube.ForwardTube m) :
    osWightmanExt4D E m z = tubeLaplace m (osWightmanDiff4D E m) z :=
  (bargmann_hall_wightman_npt_scalar (differentiableOn_tubeLaplace m (osWightmanDiff4D E m))
    (fun A _ hz' => tubeLaplace_osWightmanDiff4D_sl2_inv E m A hz')).2.1 z hz

lemma osWightmanExt4D_sl2cPair_inv (E : OS1975SchwingerSystem4D) (m : ℕ) (g : SL2C × SL2C)
    {z : Fin m → (Fin 4 → ℂ)} (hz : z ∈ Spacetime.WightmanTube.ExtendedTube m) :
    osWightmanExt4D E m (sl2cPairActConfig g z) = osWightmanExt4D E m z :=
  (bargmann_hall_wightman_npt_scalar (differentiableOn_tubeLaplace m (osWightmanDiff4D E m))
    (fun A _ hz' => tubeLaplace_osWightmanDiff4D_sl2_inv E m A hz')).2.2.1 g z hz

/-! ### Complex `(0, 3)` Boost Action and Coincidence with Euclidean `euclidRot03` -/

/-- `SL(2, ℂ) × SL(2, ℂ)` pair representing the complex `(0, 3)` boost by angle `θ` under `sl2cPairActConfig`. -/
def complexBoost03Pair (θ : ℝ) : SL2C × SL2C :=
  (complexBoost03SL2C (θ : ℂ), complexBoost03SL2C ((-θ : ℝ) : ℂ))

lemma sl2cTransInv_complexBoost03 (θ : ℝ) :
    sl2cTransInv (complexBoost03SL2C ((-θ : ℝ) : ℂ)) = complexBoost03SL2C (θ : ℂ) := by
  apply Subtype.ext
  ext i j
  change ((complexBoost03SL2C ((-θ : ℝ) : ℂ)).1.adjugate)ᵀ i j = (complexBoost03SL2C (θ : ℂ)).1 i j
  fin_cases i <;> fin_cases j <;>
    simp [complexBoost03SL2C, sl2cDiagExp, Matrix.adjugate_fin_two]
  · congr 1; ring
  · congr 1; ring

private lemma diag_complexMat_mul (e f : ℂ) (z : Fin 4 → ℂ) :
    !![e, 0; 0, f] * complexMat z * !![e, 0; 0, f]ᵀ =
      complexMat ![((e * e + f * f) / 2) * z 0 + ((e * e - f * f) / 2) * z 3,
        (e * f) * z 1, (e * f) * z 2,
        ((e * e - f * f) / 2) * z 0 + ((e * e + f * f) / 2) * z 3] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [complexMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private lemma sl2cPairToComplexLorentz_val (A B : SL2C) :
    (sl2cPairToComplexLorentz (A, B)).val = Spacetime.WightmanTube.complexLorentzMat A B := rfl

/-- Exact action of the complex `(0, 3)` boost `complexBoost03SL2C θ` (`θ ∈ ℝ`) on `ℂ⁴`. -/
theorem complexBoost03_mulVec (θ : ℝ) (z : Fin 4 → ℂ) :
    (sl2cPairToComplexLorentz (complexBoost03SL2C (θ : ℂ),
      complexBoost03SL2C (θ : ℂ))).val *ᵥ z =
      ![((Real.cos θ : ℝ) : ℂ) * z 0 + I * ((Real.sin θ : ℝ) : ℂ) * z 3,
        z 1, z 2,
        I * ((Real.sin θ : ℝ) : ℂ) * z 0 + ((Real.cos θ : ℝ) : ℂ) * z 3] := by
  apply complexMat_injective
  rw [sl2cPairToComplexLorentz_val, complexMat_complexLorentzMat_mulVec]
  let e : ℂ := Complex.exp (I * (θ : ℂ) / 2)
  let f : ℂ := Complex.exp (-(I * (θ : ℂ) / 2))
  have hmat : (complexBoost03SL2C (θ : ℂ)).1 = !![e, 0; 0, f] := rfl
  rw [hmat, diag_complexMat_mul]
  have he2 : e * e = ((Real.cos θ : ℝ) : ℂ) + I * ((Real.sin θ : ℝ) : ℂ) := by
    simp only [e, ← Complex.exp_add]
    rw [show I * (θ : ℂ) / 2 + I * (θ : ℂ) / 2 = (θ : ℂ) * I by ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]; ring
  have hf2 : f * f = ((Real.cos θ : ℝ) : ℂ) - I * ((Real.sin θ : ℝ) : ℂ) := by
    simp only [f, ← Complex.exp_add]
    rw [show -(I * (θ : ℂ) / 2) + -(I * (θ : ℂ) / 2) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hef : e * f = 1 := by simp only [e, f, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  refine congrArg complexMat ?_
  ext μ; fin_cases μ <;> (simp [he2, hf2, hef]; try ring)

lemma complexBoost03Pair_act_apply {m : ℕ} (θ : ℝ) (z : Fin m → (Fin 4 → ℂ)) (j : Fin m) :
    sl2cPairActConfig (complexBoost03Pair θ) z j =
      ![((Real.cos θ : ℝ) : ℂ) * z j 0 + I * ((Real.sin θ : ℝ) : ℂ) * z j 3,
        z j 1, z j 2,
        I * ((Real.sin θ : ℝ) : ℂ) * z j 0 + ((Real.cos θ : ℝ) : ℂ) * z j 3] := by
  change (sl2cPairToComplexLorentz ((complexBoost03Pair θ).1, sl2cTransInv (complexBoost03Pair θ).2)).val *ᵥ z j = _
  dsimp only [complexBoost03Pair]
  rw [sl2cTransInv_complexBoost03, complexBoost03_mulVec]

lemma complexBoost03_euclidWickOfDiff (m : ℕ) (θ : ℝ) (ξ : Fin m → Momentum) :
    sl2cPairActConfig (complexBoost03Pair θ) (euclidWickOfDiff m ξ) =
      euclidWickOfDiff m (fun j => euclidRot03Mat (-θ) *ᵥ ξ j) := by
  ext j μ
  rw [complexBoost03Pair_act_apply]
  fin_cases μ
  · simp [euclidWickOfDiff, euclidRot03Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Real.cos_neg, Real.sin_neg]; ring
  · simp [euclidWickOfDiff, euclidRot03Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · simp [euclidWickOfDiff, euclidRot03Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · simp [euclidWickOfDiff, euclidRot03Mat, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Real.cos_neg, Real.sin_neg]
    ring_nf; rw [Complex.I_sq]; ring

/-! ### Adjacent-Point Difference Swap `adjSwapDiff` and `(E3)` Invariance -/

/-- Induced action on difference coordinates `ξ_j = x_{j+1} - x_j` of swapping adjacent points
`k.castSucc` and `k.succ` in `Fin (n + 2)`. -/
def adjSwapDiff {n : ℕ} (k : Fin (n + 1)) (ξ : Fin (n + 1) → Momentum) : Fin (n + 1) → Momentum :=
  fun j =>
    if j = k then -ξ k
    else if j.1 + 1 = k.1 ∨ j.1 = k.1 + 1 then ξ j + ξ k
    else ξ j

lemma adjSwapDiff_invol {n : ℕ} (k : Fin (n + 1)) (ξ : Fin (n + 1) → Momentum) :
    adjSwapDiff k (adjSwapDiff k ξ) = ξ := by
  ext j μ; unfold adjSwapDiff
  by_cases h1 : j = k
  · subst h1; simp
  · by_cases h2 : j.1 + 1 = k.1 ∨ j.1 = k.1 + 1 <;> simp [h1, h2]

lemma adjSwapDiff_add {n : ℕ} (k : Fin (n + 1)) (ξ η : Fin (n + 1) → Momentum) :
    adjSwapDiff k (ξ + η) = adjSwapDiff k ξ + adjSwapDiff k η := by
  ext j μ; unfold adjSwapDiff
  by_cases h1 : j = k
  · simp [h1]; ring
  · by_cases h2 : j.1 + 1 = k.1 ∨ j.1 = k.1 + 1 <;> simp [h1, h2]; ring

lemma adjSwapDiff_smul {n : ℕ} (k : Fin (n + 1)) (c : ℝ) (ξ : Fin (n + 1) → Momentum) :
    adjSwapDiff k (c • ξ) = c • adjSwapDiff k ξ := by
  ext j μ; unfold adjSwapDiff
  by_cases h1 : j = k
  · simp [h1]
  · by_cases h2 : j.1 + 1 = k.1 ∨ j.1 = k.1 + 1 <;> simp [h1, h2, mul_add]

/-- Continuous linear equivalence for `adjSwapDiff k`. -/
def adjSwapDiffCLE {n : ℕ} (k : Fin (n + 1)) :
    (Fin (n + 1) → Momentum) ≃L[ℝ] (Fin (n + 1) → Momentum) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := adjSwapDiff k
      invFun := adjSwapDiff k
      map_add' := adjSwapDiff_add k
      map_smul' := adjSwapDiff_smul k
      left_inv := adjSwapDiff_invol k
      right_inv := adjSwapDiff_invol k }

/-- Pullback of Schwartz difference-coordinate test functions under `adjSwapDiff k`. -/
def adjSwapDiffSchwartz {n : ℕ} (k : Fin (n + 1)) :
    SchwartzConfig (n + 1) ≃L[ℂ] SchwartzConfig (n + 1) :=
  schwartzCompCLE (adjSwapDiffCLE k)

lemma adjSwapDiffSchwartz_apply {n : ℕ} (k : Fin (n + 1)) (ψ : SchwartzConfig (n + 1))
    (ξ : Fin (n + 1) → Momentum) :
    adjSwapDiffSchwartz k ψ ξ = ψ (adjSwapDiff k ξ) := rfl

lemma measurePreserving_adjSwapDiff {n : ℕ} (k : Fin (n + 1)) :
    MeasurePreserving (adjSwapDiffCLE k) volume volume := by
  let L : (Fin (n + 1) → Momentum) →ₗ[ℝ] (Fin (n + 1) → Momentum) := (adjSwapDiffCLE k).toLinearMap
  have hdet_sq : LinearMap.det L ^ 2 = 1 := by
    rw [sq, ← LinearMap.det_comp]
    have hcomp : L.comp L = LinearMap.id := LinearMap.ext fun ξ => adjSwapDiff_invol k ξ
    rw [hcomp, LinearMap.det_id]
  have habs : |LinearMap.det ((adjSwapDiffCLE k).symm : (Fin (n + 1) → Momentum) →ₗ[ℝ] _)| = 1 := by
    have hsymm : ((adjSwapDiffCLE k).symm : (Fin (n + 1) → Momentum) →ₗ[ℝ] _) = L := rfl
    rw [hsymm]
    nlinarith [sq_abs (LinearMap.det L), abs_nonneg (LinearMap.det L)]
  refine ⟨(adjSwapDiffCLE k).continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (adjSwapDiffCLE k).continuous.measurable hs,
    Measure.addHaar_preimage_continuousLinearEquiv, habs, ENNReal.ofReal_one, one_mul]

/-- Complex-linear adjacent-point difference swap on `(ℂ⁴)^(n + 1)`. -/
def adjSwapDiffC {n : ℕ} (k : Fin (n + 1)) (z : Fin (n + 1) → (Fin 4 → ℂ)) :
    Fin (n + 1) → (Fin 4 → ℂ) :=
  fun j =>
    if j = k then -z k
    else if j.1 + 1 = k.1 ∨ j.1 = k.1 + 1 then z j + z k
    else z j

lemma adjSwapDiffC_invol {n : ℕ} (k : Fin (n + 1)) (z : Fin (n + 1) → (Fin 4 → ℂ)) :
    adjSwapDiffC k (adjSwapDiffC k z) = z := by
  ext j μ; unfold adjSwapDiffC
  by_cases h1 : j = k
  · subst h1; simp
  · by_cases h2 : j.1 + 1 = k.1 ∨ j.1 = k.1 + 1 <;> simp [h1, h2]

/-- Continuous `ℂ`-linear map packaging `adjSwapDiffC k`. -/
def adjSwapDiffCLM {n : ℕ} (k : Fin (n + 1)) :
    (Fin (n + 1) → (Fin 4 → ℂ)) →L[ℂ] (Fin (n + 1) → (Fin 4 → ℂ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := adjSwapDiffC k
      map_add' := fun z w => by
        ext j μ; unfold adjSwapDiffC
        by_cases h1 : j = k
        · simp [h1]; ring
        · by_cases h2 : j.1 + 1 = k.1 ∨ j.1 = k.1 + 1 <;> simp [h1, h2]; ring
      map_smul' := fun c z => by
        ext j μ; unfold adjSwapDiffC
        by_cases h1 : j = k
        · simp [h1]
        · by_cases h2 : j.1 + 1 = k.1 ∨ j.1 = k.1 + 1 <;> simp [h1, h2, mul_add] }

lemma adjSwapDiffC_differentiable {n : ℕ} (k : Fin (n + 1)) :
    Differentiable ℂ (adjSwapDiffC k) :=
  (adjSwapDiffCLM k).differentiable

lemma adjSwapDiffC_comm_sl2cPairActConfig {n : ℕ} (k : Fin (n + 1)) (g : SL2C × SL2C)
    (z : Fin (n + 1) → (Fin 4 → ℂ)) :
    adjSwapDiffC k (sl2cPairActConfig g z) = sl2cPairActConfig g (adjSwapDiffC k z) := by
  ext j μ
  unfold adjSwapDiffC sl2cPairActConfig complexLorentzActConfig
  by_cases h1 : j = k
  · simp [h1, Matrix.mulVec_neg]
  · by_cases h2 : j.1 + 1 = k.1 ∨ j.1 = k.1 + 1 <;> simp [h1, h2, Matrix.mulVec_add]

lemma adjSwapDiffC_euclidWickOfDiff {n : ℕ} (k : Fin (n + 1)) (ξ : Fin (n + 1) → Momentum) :
    adjSwapDiffC k (euclidWickOfDiff (n + 1) ξ) = euclidWickOfDiff (n + 1) (adjSwapDiff k ξ) := by
  ext j μ; unfold adjSwapDiffC adjSwapDiff euclidWickOfDiff
  by_cases h1 : j = k
  · fin_cases μ <;> simp [h1]
  · by_cases h2 : j.1 + 1 = k.1 ∨ j.1 = k.1 + 1 <;> (fin_cases μ <;> simp [h1, h2, mul_add])

lemma adjSwapDiffC_ofRealConfig {n : ℕ} (k : Fin (n + 1)) (ξ : Fin (n + 1) → Momentum) :
    adjSwapDiffC k (ofRealConfig ξ) = ofRealConfig (adjSwapDiff k ξ) := by
  ext j μ; unfold adjSwapDiffC adjSwapDiff ofRealConfig ofRealVec
  by_cases h1 : j = k
  · simp [h1]
  · by_cases h2 : j.1 + 1 = k.1 ∨ j.1 = k.1 + 1 <;> simp [h1, h2]

/-- Intertwining of `diffMarginal` with adjacent-point coordinate swap `Equiv.swap k.castSucc k.succ`. -/
theorem diffMarginal_perm_swap {n : ℕ} (k : Fin (n + 1)) (Φ : SchwartzConfig (n + 2)) :
    diffMarginal (n + 1) (permConfigSchwartz (n + 2) (Equiv.swap k.castSucc k.succ) Φ) =
      adjSwapDiffSchwartz k (diffMarginal (n + 1) Φ) := by
  ext ξ
  rw [adjSwapDiffSchwartz_apply, diffMarginal_apply_integral, diffMarginal_apply_integral]
  let σ : Equiv.Perm (Fin (n + 2)) := Equiv.swap k.castSucc k.succ
  let shift : Momentum := if k.1 = 0 then ξ 0 else 0
  rw [← MeasureTheory.integral_add_right_eq_self _ (-shift)]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  change Φ (fun i => ((diffCoordEquiv (n + 1)).symm (u + -shift, ξ)) (σ i)) =
    Φ (((diffCoordEquiv (n + 1)).symm (u, adjSwapDiff k ξ)))
  refine congrArg Φ (funext fun i => ?_)
  change (u + -shift) + ∑ j : Fin (n + 1), (if j.1 < (σ i).1 then ξ j else 0) =
    u + ∑ j : Fin (n + 1), (if j.1 < i.1 then adjSwapDiff k ξ j else 0)
  have hsum_eq : ∀ i : Fin (n + 2),
      (-shift) + ∑ j : Fin (n + 1), (if j.1 < (σ i).1 then ξ j else 0) =
        ∑ j : Fin (n + 1), (if j.1 < i.1 then adjSwapDiff k ξ j else 0) := by
    intro i
    suffices ∀ m (hm : m < n + 2),
        (-shift) + ∑ j : Fin (n + 1), (if j.1 < (σ ⟨m, hm⟩).1 then ξ j else 0) =
          ∑ j : Fin (n + 1), (if j.1 < m then adjSwapDiff k ξ j else 0) from this i.1 i.2
    intro m
    induction m with
    | zero =>
      intro hm
      have h0 : (⟨0, hm⟩ : Fin (n + 2)) = 0 := rfl
      by_cases hk0 : k.1 = 0
      · have hkc : k.castSucc = 0 := Fin.ext (by simp [hk0])
        have hks : k.succ = ⟨1, by omega⟩ := Fin.ext (by rw [Fin.val_succ, hk0])
        have hσ0 : σ ⟨0, hm⟩ = ⟨1, by omega⟩ := by
          dsimp only [σ]; rw [h0, ← hkc, Equiv.swap_apply_left, hks]
        rw [hσ0]
        have hsum1 : (∑ j : Fin (n + 1), if j.1 < 1 then ξ j else 0) = ξ 0 := by
          rw [Finset.sum_eq_single (0 : Fin (n + 1))]
          · simp
          · intro j _ hj; have hne : j.1 ≠ 0 := fun h => hj (Fin.ext h); rw [if_neg (by omega)]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum1]; simp [shift, hk0]
      · have hne1 : (0 : Fin (n + 2)) ≠ k.castSucc := fun h => hk0 (by have := congrArg Fin.val h; simpa using this.symm)
        have hne2 : (0 : Fin (n + 2)) ≠ k.succ := fun h => by have := congrArg Fin.val h; simp at this
        have hσ0 : σ ⟨0, hm⟩ = 0 := Equiv.swap_apply_of_ne_of_ne hne1 hne2
        rw [hσ0]; simp [shift, hk0]
    | succ m ih =>
      intro hm
      have hdiff_rhs : (∑ j : Fin (n + 1), if j.1 < m + 1 then adjSwapDiff k ξ j else 0) -
          (∑ j : Fin (n + 1), if j.1 < m then adjSwapDiff k ξ j else 0) = adjSwapDiff k ξ ⟨m, by omega⟩ := by
        rw [← Finset.sum_sub_distrib, Finset.sum_eq_single (⟨m, by omega⟩ : Fin (n + 1))]
        · simp
        · intro j _ hj
          have hne : j.1 ≠ m := fun h => hj (Fin.ext h)
          by_cases hlt : j.1 < m
          · rw [if_pos (by omega), if_pos hlt, sub_self]
          · rw [if_neg (by omega), if_neg hlt, sub_self]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hdiff_lhs : ((∑ j : Fin (n + 1), if j.1 < (σ ⟨m + 1, hm⟩).1 then ξ j else 0) -
          (∑ j : Fin (n + 1), if j.1 < (σ ⟨m, by omega⟩).1 then ξ j else 0)) =
          adjSwapDiff k ξ ⟨m, by omega⟩ := by
        let x : Fin (n + 2) → Momentum := fun a => ∑ j : Fin (n + 1), if j.1 < a.1 then ξ j else 0
        have hx_step (r : Fin (n + 1)) : x r.succ - x r.castSucc = ξ r := by
          dsimp only [x]; rw [← Finset.sum_sub_distrib, Finset.sum_eq_single r]
          · simp
          · intro j _ hj
            have hne : j.1 ≠ r.1 := fun h => hj (Fin.ext h)
            by_cases hlt : j.1 < r.1
            · rw [if_pos (by simp; omega), if_pos (by simp; omega), sub_self]
            · rw [if_neg (by simp; omega), if_neg (by simp; omega), sub_self]
          · intro h; exact absurd (Finset.mem_univ _) h
        change x (σ ⟨m + 1, hm⟩) - x (σ ⟨m, by omega⟩) = adjSwapDiff k ξ ⟨m, by omega⟩
        unfold adjSwapDiff
        by_cases hmk : (⟨m, by omega⟩ : Fin (n + 1)) = k
        · rw [if_pos hmk]
          have hm_eq : m = k.1 := congrArg Fin.val hmk
          have ha : (⟨m, by omega⟩ : Fin (n + 2)) = k.castSucc := Fin.ext (by simp [hm_eq])
          have hb : (⟨m + 1, hm⟩ : Fin (n + 2)) = k.succ := Fin.ext (by simp [hm_eq])
          rw [ha, hb]; dsimp only [σ]; rw [Equiv.swap_apply_left, Equiv.swap_apply_right, ← neg_sub, hx_step k]
        · rw [if_neg hmk]
          have hne_m : m ≠ k.1 := fun h => hmk (Fin.ext h)
          by_cases h1 : m + 1 = k.1
          · rw [if_pos (Or.inl h1)]
            have ha : σ ⟨m, by omega⟩ = ⟨m, by omega⟩ :=
              Equiv.swap_apply_of_ne_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega)
                (fun h => by have := congrArg Fin.val h; simp at this; omega)
            have hb : σ ⟨m + 1, hm⟩ = k.succ := by
              rw [show (⟨m + 1, hm⟩ : Fin (n + 2)) = k.castSucc from Fin.ext (by simp [h1])]
              exact Equiv.swap_apply_left _ _
            rw [ha, hb]
            have hmid : x k.succ - x ⟨m, by omega⟩ = (x k.castSucc - x ⟨m, by omega⟩) + (x k.succ - x k.castSucc) := by abel
            rw [hmid, hx_step k]
            have hkc : k.castSucc = (⟨m, by omega⟩ : Fin (n + 1)).succ := Fin.ext (by simp [h1])
            rw [hkc, show (⟨m, by omega⟩ : Fin (n + 2)) = (⟨m, by omega⟩ : Fin (n + 1)).castSucc from rfl,
              hx_step ⟨m, by omega⟩]
          · by_cases h2 : m = k.1 + 1
            · rw [if_pos (Or.inr h2)]
              have ha : σ ⟨m, by omega⟩ = k.castSucc := by
                rw [show (⟨m, by omega⟩ : Fin (n + 2)) = k.succ from Fin.ext (by simp [h2])]
                exact Equiv.swap_apply_right _ _
              have hb : σ ⟨m + 1, hm⟩ = ⟨m + 1, hm⟩ :=
                Equiv.swap_apply_of_ne_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega)
                  (fun h => by have := congrArg Fin.val h; simp at this; omega)
              rw [ha, hb]
              have hmid : x ⟨m + 1, hm⟩ - x k.castSucc = (x ⟨m + 1, hm⟩ - x k.succ) + (x k.succ - x k.castSucc) := by abel
              rw [hmid, hx_step k]
              have hks : k.succ = (⟨m, by omega⟩ : Fin (n + 1)).castSucc := Fin.ext (by simp [h2])
              rw [hks, show (⟨m + 1, hm⟩ : Fin (n + 2)) = (⟨m, by omega⟩ : Fin (n + 1)).succ from rfl,
                hx_step ⟨m, by omega⟩]
            · rw [if_neg (by tauto)]
              have ha : σ ⟨m, by omega⟩ = ⟨m, by omega⟩ :=
                Equiv.swap_apply_of_ne_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega)
                  (fun h => by have := congrArg Fin.val h; simp at this; omega)
              have hb : σ ⟨m + 1, hm⟩ = ⟨m + 1, hm⟩ :=
                Equiv.swap_apply_of_ne_of_ne (fun h => by have := congrArg Fin.val h; simp at this; omega)
                  (fun h => by have := congrArg Fin.val h; simp at this; omega)
              rw [ha, hb]; exact hx_step ⟨m, by omega⟩
      have hih := ih (by omega)
      have hsub : ((-shift) + ∑ j : Fin (n + 1), if j.1 < (σ ⟨m + 1, hm⟩).1 then ξ j else 0) -
          ((-shift) + ∑ j : Fin (n + 1), if j.1 < (σ ⟨m, by omega⟩).1 then ξ j else 0) =
          (∑ j : Fin (n + 1), if j.1 < m + 1 then adjSwapDiff k ξ j else 0) -
          (∑ j : Fin (n + 1), if j.1 < m then adjSwapDiff k ξ j else 0) := by
        rw [add_sub_add_left_eq_sub, hdiff_lhs, hdiff_rhs]
      rw [hih] at hsub
      exact eq_of_sub_eq_zero (by rw [← sub_eq_zero] at hsub; simpa [sub_sub_sub_cancel_right] using hsub)
  rw [add_assoc, hsum_eq i]

lemma adjSwapDiffSchwartz_mem_zeroAtDiffCoincidences {n : ℕ} (k : Fin (n + 1))
    {ψ : SchwartzConfig (n + 1)} (hψ : ψ ∈ ZeroAtDiffCoincidences (n + 1)) :
    adjSwapDiffSchwartz k ψ ∈ ZeroAtDiffCoincidences (n + 1) := by
  rw [mem_zeroAtDiffCoincidences_iff] at hψ ⊢
  intro a b hab ξ hsum r
  let σ : Equiv.Perm (Fin (n + 2)) := Equiv.swap k.castSucc k.succ
  let x : Fin (n + 2) → Momentum := (diffCoordEquiv (n + 1)).symm (0, ξ)
  let y : Fin (n + 2) → Momentum := (diffCoordEquiv (n + 1)).symm (0, adjSwapDiff k ξ)
  let shift : Momentum := if k.1 = 0 then ξ 0 else 0
  have hx_diff (i j : Fin (n + 2)) (hij : i ≤ j) : diffPartialSum i j ξ = x j - x i := by
    have hd : (fun m : Fin (n + 1) => x m.succ - x m.castSucc) = ξ :=
      congrArg Prod.snd ((diffCoordEquiv (n + 1)).apply_symm_apply (0, ξ))
    rw [← hd, diffPartialSum_diffVec i j hij x]
  have hy_diff (i j : Fin (n + 2)) (hij : i ≤ j) : diffPartialSum i j (adjSwapDiff k ξ) = y j - y i := by
    have hd : (fun m : Fin (n + 1) => y m.succ - y m.castSucc) = adjSwapDiff k ξ :=
      congrArg Prod.snd ((diffCoordEquiv (n + 1)).apply_symm_apply (0, adjSwapDiff k ξ))
    rw [← hd, diffPartialSum_diffVec i j hij y]
  have hxy : ∀ i : Fin (n + 2), y i = x (σ i) - shift := by
    have hstep (r : Fin (n + 1)) : x r.succ - x r.castSucc = ξ r :=
      congrFun (congrArg Prod.snd ((diffCoordEquiv (n + 1)).apply_symm_apply (0, ξ))) r
    have hystep (r : Fin (n + 1)) : y r.succ - y r.castSucc = adjSwapDiff k ξ r :=
      congrFun (congrArg Prod.snd ((diffCoordEquiv (n + 1)).apply_symm_apply (0, adjSwapDiff k ξ))) r
    have h0 : y 0 = x (σ 0) - shift := by
      have hy0 : y 0 = 0 := congrArg Prod.fst ((diffCoordEquiv (n + 1)).apply_symm_apply (0, adjSwapDiff k ξ))
      have hx0 : x 0 = 0 := congrArg Prod.fst ((diffCoordEquiv (n + 1)).apply_symm_apply (0, ξ))
      rw [hy0]; by_cases hk0 : k.1 = 0
      · have hkc : k.castSucc = 0 := Fin.ext (by simp [hk0])
        have hks : k.succ = ⟨1, by omega⟩ := Fin.ext (by rw [Fin.val_succ, hk0])
        have hσ0 : σ 0 = ⟨1, by omega⟩ := by
          dsimp [σ]; rw [← hkc, Equiv.swap_apply_left, hks]; exact Fin.ext rfl
        have hx1 : x ⟨1, by omega⟩ = ξ 0 := by
          have := hstep 0; have h0c : (0 : Fin (n + 1)).castSucc = 0 := rfl
          have h0s : (0 : Fin (n + 1)).succ = ⟨1, by omega⟩ := Fin.ext rfl
          rw [h0c, h0s, hx0, sub_zero] at this; exact this
        rw [hσ0, hx1]; simp [shift, hk0]
      · have hσ0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne
          (fun h => hk0 (by have := congrArg Fin.val h; simpa using this.symm))
          (fun h => by have := congrArg Fin.val h; simp at this)
        rw [hσ0, hx0]; simp [shift, hk0]
    suffices ∀ m (hm : m < n + 2), y ⟨m, hm⟩ = x (σ ⟨m, hm⟩) - shift from fun i => this i.1 i.2
    intro m; induction m with
    | zero => intro hm; exact h0
    | succ m ih =>
      intro hm
      have hih := ih (by omega)
      have hxd : x (σ ⟨m + 1, hm⟩) - x (σ ⟨m, by omega⟩) = adjSwapDiff k ξ ⟨m, by omega⟩ := by
        unfold adjSwapDiff
        by_cases hmk : (⟨m, by omega⟩ : Fin (n + 1)) = k
        · rw [if_pos hmk]
          have hm_eq : m = k.1 := congrArg Fin.val hmk
          rw [show (⟨m, by omega⟩ : Fin (n + 2)) = k.castSucc from Fin.ext (by simp [hm_eq]),
            show (⟨m + 1, hm⟩ : Fin (n + 2)) = k.succ from Fin.ext (by simp [hm_eq])]
          dsimp only [σ]; rw [Equiv.swap_apply_left, Equiv.swap_apply_right, ← neg_sub, hstep k]
        · rw [if_neg hmk]; have hne_m : m ≠ k.1 := fun h => hmk (Fin.ext h)
          by_cases h1 : m + 1 = k.1
          · rw [if_pos (Or.inl h1)]
            have ha : σ ⟨m, by omega⟩ = ⟨m, by omega⟩ := Equiv.swap_apply_of_ne_of_ne
              (fun h => by have := congrArg Fin.val h; simp at this; omega)
              (fun h => by have := congrArg Fin.val h; simp at this; omega)
            have hb : σ ⟨m + 1, hm⟩ = k.succ := by
              rw [show (⟨m + 1, hm⟩ : Fin (n + 2)) = k.castSucc from Fin.ext (by simp [h1])]; exact Equiv.swap_apply_left _ _
            rw [ha, hb, show x k.succ - x ⟨m, by omega⟩ = (x k.castSucc - x ⟨m, by omega⟩) + (x k.succ - x k.castSucc) by abel,
              hstep k, show k.castSucc = (⟨m, by omega⟩ : Fin (n + 1)).succ from Fin.ext (by simp [h1]),
              show (⟨m, by omega⟩ : Fin (n + 2)) = (⟨m, by omega⟩ : Fin (n + 1)).castSucc from rfl, hstep ⟨m, by omega⟩]
          · by_cases h2 : m = k.1 + 1
            · rw [if_pos (Or.inr h2)]
              have ha : σ ⟨m, by omega⟩ = k.castSucc := by
                rw [show (⟨m, by omega⟩ : Fin (n + 2)) = k.succ from Fin.ext (by simp [h2])]; exact Equiv.swap_apply_right _ _
              have hb : σ ⟨m + 1, hm⟩ = ⟨m + 1, hm⟩ := Equiv.swap_apply_of_ne_of_ne
                (fun h => by have := congrArg Fin.val h; simp at this; omega)
                (fun h => by have := congrArg Fin.val h; simp at this; omega)
              rw [ha, hb, show x ⟨m + 1, hm⟩ - x k.castSucc = (x ⟨m + 1, hm⟩ - x k.succ) + (x k.succ - x k.castSucc) by abel,
                hstep k, show k.succ = (⟨m, by omega⟩ : Fin (n + 1)).castSucc from Fin.ext (by simp [h2]),
                show (⟨m + 1, hm⟩ : Fin (n + 2)) = (⟨m, by omega⟩ : Fin (n + 1)).succ from rfl, hstep ⟨m, by omega⟩]
            · rw [if_neg (by tauto)]
              have ha : σ ⟨m, by omega⟩ = ⟨m, by omega⟩ := Equiv.swap_apply_of_ne_of_ne
                (fun h => by have := congrArg Fin.val h; simp at this; omega)
                (fun h => by have := congrArg Fin.val h; simp at this; omega)
              have hb : σ ⟨m + 1, hm⟩ = ⟨m + 1, hm⟩ := Equiv.swap_apply_of_ne_of_ne
                (fun h => by have := congrArg Fin.val h; simp at this; omega)
                (fun h => by have := congrArg Fin.val h; simp at this; omega)
              rw [ha, hb]; exact hstep ⟨m, by omega⟩
      have hyd : y ⟨m + 1, hm⟩ - y ⟨m, by omega⟩ = adjSwapDiff k ξ ⟨m, by omega⟩ := hystep ⟨m, by omega⟩
      calc y ⟨m + 1, hm⟩ = y ⟨m, by omega⟩ + (y ⟨m + 1, hm⟩ - y ⟨m, by omega⟩) := by abel
        _ = (x (σ ⟨m, by omega⟩) - shift) + (x (σ ⟨m + 1, hm⟩) - x (σ ⟨m, by omega⟩)) := by rw [hyd, ← hxd, hih]
        _ = x (σ ⟨m + 1, hm⟩) - shift := by abel
  have hxab : x b = x a := sub_eq_zero.mp (by rw [← hx_diff a b hab.le, hsum])
  have hσ_ne : σ a ≠ σ b := fun h => hab.ne (σ.injective h)
  have hy_eq : y (σ b) = y (σ a) := by
    rw [hxy (σ b), hxy (σ a), show σ (σ b) = b from Equiv.swap_apply_self _ _ _,
      show σ (σ a) = a from Equiv.swap_apply_self _ _ _, hxab]
  have hψ0 : iteratedFDeriv ℝ r (⇑ψ) (adjSwapDiff k ξ) = 0 := by
    rcases lt_or_gt_of_ne hσ_ne with hlt | hlt
    · exact hψ (σ a) (σ b) hlt (adjSwapDiff k ξ) (by rw [hy_diff _ _ hlt.le, hy_eq, sub_self]) r
    · exact hψ (σ b) (σ a) hlt (adjSwapDiff k ξ) (by rw [hy_diff _ _ hlt.le, hy_eq, sub_self]) r
  change iteratedFDeriv ℝ r (⇑ψ ∘ (adjSwapDiffCLE k).toContinuousLinearMap) ξ = 0
  rw [(adjSwapDiffCLE k).toContinuousLinearMap.iteratedFDeriv_comp_right (n := r)
    ((ψ.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)) ξ (i := r) le_rfl]
  change (iteratedFDeriv ℝ r (⇑ψ) (adjSwapDiff k ξ)).compContinuousLinearMap _ = 0
  rw [hψ0]
  ext v; simp

/-- Euclidean `(E3)` adjacent-swap invariance of `schwingerDiff4D E (n + 1)` on `S0DiffConfig (n + 1)`. -/
theorem schwingerDiff4D_adjSwap_inv (E : OS1975SchwingerSystem4D) {n : ℕ} (k : Fin (n + 1))
    (ψ : S0DiffConfig (n + 1)) :
    schwingerDiff4D E (n + 1) ⟨adjSwapDiffSchwartz k ψ.1, adjSwapDiffSchwartz_mem_zeroAtDiffCoincidences k ψ.2⟩ =
      schwingerDiff4D E (n + 1) ψ := by
  let σ : Equiv.Perm (Fin (n + 2)) := Equiv.swap k.castSucc k.succ
  let Φ : S0Config (n + 2) := diffLiftS0CLM (n + 1) unitGauss4D ψ
  have hlift : diffMarginal (n + 1) Φ.1 = ψ.1 := by
    change diffMarginal (n + 1) (diffLift (n + 1) unitGauss4D ψ.1) = ψ.1
    rw [diffMarginal_diffLift, integral_unitGauss4D, one_smul]
  have hperm_m : diffMarginal (n + 1) (permS0Config (n + 2) σ Φ).1 = adjSwapDiffSchwartz k ψ.1 := by
    change diffMarginal (n + 1) (permConfigSchwartz (n + 2) σ Φ.1) = _
    rw [diffMarginal_perm_swap, hlift]
  have hM_perm : diffMarginal (n + 1) (permS0Config (n + 2) σ Φ).1 ∈ ZeroAtDiffCoincidences (n + 1) := by
    rw [hperm_m]; exact adjSwapDiffSchwartz_mem_zeroAtDiffCoincidences k ψ.2
  have h1 := schwingerDiff4D_diffMarginal E (n + 1) (permS0Config (n + 2) σ Φ) hM_perm
  rw [E.perm_inv] at h1
  have h2 : E.S (n + 2) Φ = schwingerDiff4D E (n + 1) ψ := rfl
  rw [h2] at h1
  have hsub : (⟨diffMarginal (n + 1) (permS0Config (n + 2) σ Φ).1, hM_perm⟩ : S0DiffConfig (n + 1)) =
      ⟨adjSwapDiffSchwartz k ψ.1, adjSwapDiffSchwartz_mem_zeroAtDiffCoincidences k ψ.2⟩ :=
    Subtype.ext hperm_m
  rw [hsub] at h1
  exact h1.symm

lemma measurePreserving_so4Config (m : ℕ) (R : SO4) :
    MeasurePreserving (so4ConfigCLE m R) volume volume := by
  have h1 : MeasurePreserving (so4CLE R) volume volume := by
    have hdet : LinearMap.det ((so4CLE R).symm : Momentum →ₗ[ℝ] Momentum) = 1 := by
      have hmat : ((so4CLE R).symm : Momentum →ₗ[ℝ] Momentum) = Matrix.toLin' R.1ᵀ := rfl
      rw [hmat, LinearMap.det_toLin', Matrix.det_transpose]
      exact R.2.2
    refine ⟨(so4CLE R).continuous.measurable, ?_⟩
    ext s hs
    rw [Measure.map_apply (so4CLE R).continuous.measurable hs,
      Measure.addHaar_preimage_continuousLinearEquiv, hdet, abs_one, ENNReal.ofReal_one, one_mul]
  have hpi : MeasurePreserving (fun x : Fin m → Momentum => fun j => so4CLE R (x j)) volume volume := by
    rw [volume_pi]
    exact MeasureTheory.measurePreserving_pi _ _ (fun _ => h1)
  exact hpi

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
