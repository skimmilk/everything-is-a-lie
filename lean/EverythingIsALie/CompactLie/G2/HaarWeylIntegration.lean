/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.G2.ConjugacyAndDensity
import EverythingIsALie.CompactLie.G2.HaarSchur

/-!
# Concrete `G₂` Matrix Representations (`1, 7, 14, 27`), Haar-Measure Weyl Integration, and Schur Orthogonality

Combines maximal-torus conjugacy, concrete 12-element Weyl group realization, Stone–Weierstrass
character density, and Haar-measure Schur vanishing on compact exceptional `G₂ = CompactG2` to prove:
1. Concrete continuous finite-dimensional matrix representations of `CompactG2` for `1` (trivial),
   `7` (defining action on `ℂ⁷`), `14` (adjoint conjugation on `G2AdjSpace = G2C.toSubmodule`), and
   `27` (conjugation on traceless symmetric `7 × 7` complex matrices `Sym²₀(ℂ⁷)`), with exact
   dimensions and exact traces matching `g2Char 0 0`, `g2Char 1 0`, `g2Char 0 1`, and `g2Char 2 0`
   on `g2Torus`.
2. Linearity, normalization, character evaluation, and exact sup-norm bounds for the 2D `G₂`
   Weyl torus integral `g2WeylIntegral` (`1 / (12 (2π)²)`).
3. **Unconditional Haar-Measure Weyl Integration Formula for `CompactG2`:**
   `∫ g, f g ∂g2HaarMeasure = g2WeylIntegral (fun θ₁ θ₂ => f (g2Torus θ₁ θ₂))`.
4. **Unconditional Haar-Measure Schur Character Orthogonality for `CompactG2`** (for both
   `g2ClassChar` and `g2GroupIrrep`), concrete Haar integral checks on `1`, `7`, `14`, and `27`,
   and the master summary theorem `compact_g2_haar_weyl_integration_master`.
-/

namespace EverythingIsALie.CompactLie.G2Haar
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open LieAlgebra MeasureTheory Module EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group
noncomputable section

/-! ### 1. Concrete Continuous Matrix Representations `1`, `7`, `14`, `27` of `CompactG2` -/

private lemma g2ClassChar_low (g : CompactG2) :
    g2ClassChar 0 0 g = 1 ∧ g2ClassChar 1 0 g = g2FundChar g ∧
    g2ClassChar 0 1 g = g2AdjChar g ∧ g2ClassChar 2 0 g = g2Sym0Char g := by
  have h00 : g2ClassChar 0 0 g = 1 := by simp only [g2ClassChar]; rw [g2CharPoly]
  have h10 : g2ClassChar 1 0 g = g2FundChar g := by simp only [g2ClassChar]; rw [g2CharPoly]; rw [g2CharPoly]; simp
  have h01 : g2ClassChar 0 1 g = g2AdjChar g := by simp only [g2ClassChar]; rw [g2CharPoly]; rw [g2CharPoly]; simp
  have h20 : g2ClassChar 2 0 g = g2Sym0Char g := by
    have hstep : g2ClassChar 2 0 g = g2ClassChar 1 0 g * g2FundChar g - (g2ClassChar 1 0 g + g2ClassChar 0 0 g + g2ClassChar 0 1 g) := by
      change g2CharPoly (1 + 1) 0 (g2FundChar g) (g2AdjChar g) = _; rw [g2CharPoly]
      simp only [one_ne_zero, ↓reduceIte, show (1 : ℕ) < 2 by omega, sub_zero]; rfl
    rw [hstep, h10, h00, h01]; unfold g2Sym0Char g2AdjChar; ring
  exact ⟨h00, h10, h01, h20⟩

/-- Trivial 1-dimensional representation `1` of `CompactG2`. -/
def g2TrivGroupRep : CompactG2 →* (ℂ →ₗ[ℂ] ℂ) := ⟨⟨fun _ => LinearMap.id, rfl⟩, fun _ _ => rfl⟩

lemma g2TrivGroupRep_props :
    Module.finrank ℂ ℂ = 1 ∧ Continuous (fun g : CompactG2 => LinearMap.toContinuousLinearMap (g2TrivGroupRep g)) ∧
    (∀ g : CompactG2, LinearMap.trace ℂ ℂ (g2TrivGroupRep g) = 1) ∧
    (∀ θ₁ θ₂ : ℝ, LinearMap.trace ℂ ℂ (g2TrivGroupRep (g2Torus θ₁ θ₂)) = g2Char 0 0 θ₁ θ₂) :=
  ⟨Module.finrank_self ℂ, by change Continuous (fun _ : CompactG2 => LinearMap.toContinuousLinearMap (LinearMap.id : ℂ →ₗ[ℂ] ℂ)); exact continuous_const,
   fun _ => by simp [g2TrivGroupRep], fun θ₁ θ₂ => by rw [← g2ClassChar_torus 0 0, (g2ClassChar_low _).1]; simp [g2TrivGroupRep]⟩

/-- Defining 7-dimensional complex matrix representation `7` of `CompactG2` on `Fin 7 → ℂ`. -/
def g2FundGroupRep : CompactG2 →* ((Fin 7 → ℂ) →ₗ[ℂ] (Fin 7 → ℂ)) where
  toFun g := Matrix.mulVecLin (g.1.1.map Complex.ofReal)
  map_one' := by change Matrix.mulVecLin ((1 : Mat7R).map Complex.ofReal) = 1; rw [Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one]; exact Matrix.mulVecLin_one
  map_mul' g₁ g₂ := by
    change Matrix.mulVecLin ((g₁.1.1 * g₂.1.1).map Complex.ofReal) = _
    rw [show (g₁.1.1 * g₂.1.1).map Complex.ofReal = g₁.1.1.map Complex.ofReal * g₂.1.1.map Complex.ofReal by ext i j; simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]]
    exact Matrix.mulVecLin_mul _ _

lemma g2FundGroupRep_props :
    Module.finrank ℂ (Fin 7 → ℂ) = 7 ∧ Continuous (fun g : CompactG2 => LinearMap.toContinuousLinearMap (g2FundGroupRep g)) ∧
    (∀ g : CompactG2, LinearMap.trace ℂ (Fin 7 → ℂ) (g2FundGroupRep g) = g2FundChar g) ∧
    (∀ θ₁ θ₂ : ℝ, LinearMap.trace ℂ (Fin 7 → ℂ) (g2FundGroupRep (g2Torus θ₁ θ₂)) = g2Char 1 0 θ₁ θ₂) := by
  have htr (g : CompactG2) : LinearMap.trace ℂ (Fin 7 → ℂ) (g2FundGroupRep g) = g2FundChar g := by
    rw [g2FundGroupRep, MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 7))]
    have hmat : LinearMap.toMatrix (Pi.basisFun ℂ (Fin 7)) (Pi.basisFun ℂ (Fin 7)) (Matrix.mulVecLin (g.1.1.map Complex.ofReal)) = g.1.1.map Complex.ofReal := by
      ext i j; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hmat]; simp [g2FundChar, Matrix.trace, Matrix.diag_apply]
  have hcont : Continuous (fun g : CompactG2 => LinearMap.toContinuousLinearMap (g2FundGroupRep g)) := by
    let L : (Fin 7 → Fin 7 → ℂ) →L[ℂ] ((Fin 7 → ℂ) →L[ℂ] (Fin 7 → ℂ)) := LinearMap.toContinuousLinearMap
      { toFun := fun M => LinearMap.toContinuousLinearMap (Matrix.mulVecLin (Matrix.of M))
        map_add' := fun M₁ M₂ => ContinuousLinearMap.ext fun v => by change (Matrix.of M₁ + Matrix.of M₂) *ᵥ v = _; rw [Matrix.add_mulVec]; rfl
        map_smul' := fun c M => ContinuousLinearMap.ext fun v => by change (c • Matrix.of M) *ᵥ v = _; rw [Matrix.smul_mulVec]; rfl }
    exact L.continuous.comp (continuous_pi fun i => continuous_pi fun j => Complex.continuous_ofReal.comp ((continuous_apply j).comp ((continuous_apply i).comp continuous_compactG2_val)))
  exact ⟨by simp, hcont, htr, fun θ₁ θ₂ => by rw [htr, ← (g2ClassChar_low _).2.1, g2ClassChar_torus]⟩

private lemma g2StdMat_inv_eq_conjTranspose (g : CompactG2) : g2StdMat g⁻¹ = (g2StdMat g)ᴴ := by
  have h1 : g2StdMat g * g2StdMat g⁻¹ = 1 := by rw [← g2StdMat_mul, mul_inv_cancel, g2StdMat_one]
  calc g2StdMat g⁻¹ = 1 * g2StdMat g⁻¹ := (Matrix.one_mul _).symm
    _ = ((g2StdMat g)ᴴ * g2StdMat g) * g2StdMat g⁻¹ := by rw [g2StdMat_conjTranspose_mul]
    _ = (g2StdMat g)ᴴ * (g2StdMat g * g2StdMat g⁻¹) := Matrix.mul_assoc _ _ _
    _ = (g2StdMat g)ᴴ := by rw [h1, Matrix.mul_one]

private abbrev Mat7E := EuclideanSpace ℂ (Fin 7 × Fin 7)
private def mat7ToE : Mat7C ≃ₗ[ℂ] Mat7E :=
  { toFun := fun X => WithLp.toLp 2 (fun p : Fin 7 × Fin 7 => X p.1 p.2), invFun := fun v i j => v.ofLp (i, j),
    left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

/-- Subspace `G2AdjSpace ⊂ Mat7C` carrying the 14-dimensional adjoint representation of `CompactG2`. -/
def G2AdjSpace : Submodule ℂ Mat7C where
  carrier := G2C.carrier
  zero_mem' := G2C.zero_mem'
  add_mem' h₁ h₂ := G2C.add_mem' h₁ h₂
  smul_mem' c _ h := G2C.smul_mem' c h

private lemma g2Adj_mem_of_oneParam {γ : ℝ → CompactG2} {A : G2C} (h0 : γ 0 = 1) (hadd : ∀ s t, γ (s + t) = γ s * γ t) (hd : ∀ i j, HasDerivAt (fun t : ℝ => g2StdMat (γ t) i j) (A.1 i j) 0) (t : ℝ) {X : Mat7C} (hX : X ∈ G2C) : g2StdMat (γ t) * X * (g2StdMat (γ t))ᴴ ∈ G2C := by
  let toCLM : ((Fin 7 × Fin 7) → (Fin 7 × Fin 7) → ℂ) →ₗ[ℂ] (Mat7E →L[ℂ] Mat7E) :=
    { toFun := fun M => LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Matrix.of M))
      map_add' := fun M₁ M₂ => ContinuousLinearMap.ext fun w => by change Matrix.toEuclideanLin (Matrix.of M₁ + Matrix.of M₂) w = _; rw [map_add]; rfl
      map_smul' := fun c M => ContinuousLinearMap.ext fun w => by change Matrix.toEuclideanLin (c • Matrix.of M) w = _; rw [map_smul]; rfl }
  let P : ℝ → (Mat7E →L[ℂ] Mat7E) := fun u => toCLM (fun p q => g2StdMat (γ u) p.1 q.1 * (g2StdMat (γ u))ᴴ q.2 p.2)
  let ad : Mat7E →L[ℂ] Mat7E := toCLM (fun p q => A.1 p.1 q.1 * (if q.2 = p.2 then 1 else 0) + (if p.1 = q.1 then 1 else 0) * (-A.1 q.2 p.2))
  have hP_act (u : ℝ) (Y : Mat7C) : P u (mat7ToE Y) = mat7ToE (g2StdMat (γ u) * Y * (g2StdMat (γ u))ᴴ) := by
    apply WithLp.ofLp_injective; ext ⟨i, j⟩
    change ∑ q : Fin 7 × Fin 7, (g2StdMat (γ u) i q.1 * (g2StdMat (γ u))ᴴ q.2 j) * Y q.1 q.2 = (g2StdMat (γ u) * Y * (g2StdMat (γ u))ᴴ) i j
    rw [Fintype.sum_prod_type]; simp only [Matrix.mul_apply, Finset.sum_mul]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have had_act (Y : Mat7C) : ad (mat7ToE Y) = mat7ToE (A.1 * Y - Y * A.1) := by
    apply WithLp.ofLp_injective; ext ⟨i, j⟩
    change ∑ q : Fin 7 × Fin 7, (A.1 i q.1 * (if q.2 = j then 1 else 0) + (if i = q.1 then 1 else 0) * (-A.1 q.2 j)) * Y q.1 q.2 = (A.1 * Y - Y * A.1) i j
    rw [Fintype.sum_prod_type]; simp only [Matrix.sub_apply, Matrix.mul_apply, add_mul, mul_ite, ite_mul, mul_one, one_mul, mul_zero, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.sum_comm]; simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_mul, Finset.sum_neg_distrib, ← sub_eq_add_neg]; congr 1; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hP0 : P 0 = 1 := ContinuousLinearMap.ext fun w => by rw [show w = mat7ToE (mat7ToE.symm w) from (mat7ToE.apply_symm_apply w).symm, hP_act, h0, g2StdMat_one]; simp
  have hPadd (s u : ℝ) : P (s + u) = P s * P u := ContinuousLinearMap.ext fun w => by change P (s + u) w = P s (P u w); rw [show w = mat7ToE (mat7ToE.symm w) from (mat7ToE.apply_symm_apply w).symm, hP_act, hP_act, hP_act, hadd s u, g2StdMat_mul, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have hneg_eq (u : ℝ) : (g2StdMat (γ u))ᴴ = g2StdMat (γ (-u)) := by rw [← g2StdMat_inv_eq_conjTranspose, show (γ u)⁻¹ = γ (-u) from (eq_inv_of_mul_eq_one_left (by rw [← hadd, neg_add_cancel, h0])).symm]
  have hd_ct (i j : Fin 7) : HasDerivAt (fun u : ℝ => (g2StdMat (γ u))ᴴ i j) (-A.1 i j) 0 := by simp_rw [hneg_eq]; exact ((show HasDerivAt (fun u : ℝ => g2StdMat (γ u) i j) (A.1 i j) (-(0 : ℝ)) by rw [neg_zero]; exact hd i j).scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).congr_deriv (by simp)
  have h1 (i j : Fin 7) : g2StdMat (γ 0) i j = if i = j then 1 else 0 := by rw [h0, g2StdMat_one, Matrix.one_apply]
  have h1c (i j : Fin 7) : (g2StdMat (γ 0))ᴴ i j = if i = j then 1 else 0 := by rw [h0, g2StdMat_one, Matrix.conjTranspose_one, Matrix.one_apply]
  have hPderiv0 : HasDerivAt P ad 0 := (LinearMap.toContinuousLinearMap toCLM).restrictScalars ℝ |>.hasFDerivAt.comp_hasDerivAt 0 <| hasDerivAt_pi.mpr fun p => hasDerivAt_pi.mpr fun q => ((hd p.1 q.1).mul (hd_ct q.2 p.2)).congr_deriv (by rw [h1, h1c])
  have hPneg (s : ℝ) : HasDerivAt (fun u : ℝ => P (-u)) (-(P (-s) * ad)) s := by
    have hneg0 : HasDerivAt (fun h : ℝ => P (-h)) (-ad) 0 := ((show HasDerivAt P ad (-(0 : ℝ)) by rw [neg_zero]; exact hPderiv0).scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).congr_deriv (neg_one_smul ℝ ad)
    have h0' : HasDerivAt (fun h => P (-s) * P (-h)) (P (-s) * (-ad)) ((fun x : ℝ => x - s) s) := by dsimp only; rw [sub_self]; exact hneg0.const_mul (P (-s))
    have hshift : HasDerivAt (fun u : ℝ => P (-s) * P (-(u - s))) (P (-s) * (-ad)) s := (h0'.scomp (h := fun x : ℝ => x - s) s ((hasDerivAt_id' s).sub_const s)).congr_deriv (one_smul ℝ _)
    rw [show (fun u : ℝ => P (-s) * P (-(u - s))) = fun u => P (-u) from funext fun u => by rw [← hPadd, show -s + -(u - s) = -u by ring]] at hshift; exact hshift.congr_deriv (ContinuousLinearMap.ext fun w => by simp)
  let F : ℝ → (Mat7E →L[ℂ] Mat7E) := fun u => P (-u) * NormedSpace.exp (u • ad)
  have hFd (s : ℝ) : HasDerivAt F 0 s := ((hPneg s).mul (hasDerivAt_exp_smul_const' ad s)).congr_deriv (ContinuousLinearMap.ext fun w => by simp)
  have hPeq : P t = NormedSpace.exp (t • ad) := by
    have h1' : P t * F t = P t * 1 := by rw [is_const_of_deriv_eq_zero (fun s => (hFd s).differentiableAt) (fun s => (hFd s).deriv) t 0]; dsimp only [F]; rw [neg_zero, hP0, zero_smul ℝ ad, NormedSpace.exp_zero, one_mul]
    simp only [F, ← mul_assoc, ← hPadd, add_neg_cancel, hP0, one_mul, mul_one] at h1'; exact h1'.symm
  let VE : Submodule ℂ Mat7E := G2AdjSpace.map mat7ToE.toLinearMap
  have hpow : ∀ n : ℕ, ((t • ad) ^ n) (mat7ToE X) ∈ VE := fun n => by
    induction n with
    | zero => exact ⟨X, hX, rfl⟩
    | succ n ih => obtain ⟨Y, hY, hYe⟩ := ih; rw [pow_succ']; change (t • ad) (((t • ad) ^ n) (mat7ToE X)) ∈ VE; rw [← hYe]; change (t : ℝ) • ad (mat7ToE Y) ∈ VE; rw [had_act]; exact ⟨(t : ℂ) • (A.1 * Y - Y * A.1), G2C.smul_mem' (t : ℂ) (⁅A, (⟨Y, hY⟩ : G2C)⁆ : G2C).2, by rw [map_smul]; rfl⟩
  have hmemE : P t (mat7ToE X) ∈ VE := VE.closed_of_finiteDimensional.mem_of_tendsto (hPeq ▸ ((ContinuousLinearMap.apply ℂ Mat7E (mat7ToE X)).continuous.tendsto _).comp (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • ad))) <|
    Filter.Eventually.of_forall fun s => by dsimp only [Function.comp_def, ContinuousLinearMap.apply_apply]; rw [show (∑ n ∈ s, (n.factorial : ℝ)⁻¹ • (t • ad) ^ n) (mat7ToE X) = ∑ n ∈ s, (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ) • ((t • ad) ^ n) (mat7ToE X) by simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply]; rfl]; exact Submodule.sum_mem VE fun n _ => VE.smul_mem _ (hpow n)
  rw [hP_act] at hmemE; obtain ⟨Y, hY, hYe⟩ := hmemE; exact (mat7ToE.injective hYe) ▸ hY

private lemma g2Adj_mem (g : CompactG2) {X : Mat7C} (hX : X ∈ G2C) : g2StdMat g * X * (g2StdMat g)ᴴ ∈ G2C := by
  let Stab : Subgroup CompactG2 :=
    { carrier := {x | (∀ Y ∈ G2C, g2StdMat x * Y * (g2StdMat x)ᴴ ∈ G2C) ∧ (∀ Y ∈ G2C, g2StdMat x⁻¹ * Y * (g2StdMat x⁻¹)ᴴ ∈ G2C)}
      one_mem' := ⟨fun Y hY => by simpa [g2StdMat_one] using hY, fun Y hY => by simpa [g2StdMat_one] using hY⟩
      mul_mem' := fun {a b} h₁ h₂ => ⟨fun Y hY => by rw [g2StdMat_mul, Matrix.conjTranspose_mul, show g2StdMat a * g2StdMat b * Y * ((g2StdMat b)ᴴ * (g2StdMat a)ᴴ) = g2StdMat a * (g2StdMat b * Y * (g2StdMat b)ᴴ) * (g2StdMat a)ᴴ by simp only [Matrix.mul_assoc]]; exact h₁.1 _ (h₂.1 Y hY),
        fun Y hY => by rw [mul_inv_rev, g2StdMat_mul, Matrix.conjTranspose_mul, show g2StdMat b⁻¹ * g2StdMat a⁻¹ * Y * ((g2StdMat a⁻¹)ᴴ * (g2StdMat b⁻¹)ᴴ) = g2StdMat b⁻¹ * (g2StdMat a⁻¹ * Y * (g2StdMat a⁻¹)ᴴ) * (g2StdMat b⁻¹)ᴴ by simp only [Matrix.mul_assoc]]; exact h₂.2 _ (h₁.2 Y hY)⟩
      inv_mem' := fun hx => ⟨hx.2, by simpa using hx.1⟩ }
  have h1p (γ : ℝ → CompactG2) (A : G2C) (h0 : γ 0 = 1) (hadd : ∀ s t, γ (s + t) = γ s * γ t) (hd : ∀ i j, HasDerivAt (fun t : ℝ => g2StdMat (γ t) i j) (A.1 i j) 0) (t : ℝ) : γ t ∈ Stab :=
    ⟨fun Y hY => g2Adj_mem_of_oneParam h0 hadd hd t hY, by rw [show (γ t)⁻¹ = γ (-t) from (eq_inv_of_mul_eq_one_left (by rw [← hadd, neg_add_cancel, h0])).symm]; exact fun Y hY => g2Adj_mem_of_oneParam h0 hadd hd (-t) hY⟩
  have hle : g2GenSubgroup ≤ Stab := (Subgroup.closure_le Stab).mpr fun x hx => by
    rcases hx with ((⟨θ₁, θ₂, rfl⟩ | ⟨t, rfl⟩) | ⟨t, rfl⟩) | ⟨t, rfl⟩
    · simpa using h1p (fun t => g2Torus (t * θ₁) (t * θ₂)) (((θ₁ : ℂ) * Complex.I) • g2H 0 + ((θ₂ : ℂ) * Complex.I) • g2H 1) (by simp [g2Torus_zero]) (fun s t => by simp only [add_mul, g2Torus_add]) (hasDerivAt_g2Torus_stdMat θ₁ θ₂) 1
    · exact h1p g2SU3Rot01 (g2Ea2 - g2Fa2) g2_oneParam_laws.1.1 g2_oneParam_laws.1.2 hasDerivAt_g2SU3Rot01_stdMat t
    · exact h1p g2SU3Rot12 (g2El12 - g2Fl12) g2_oneParam_laws.2.1.1 g2_oneParam_laws.2.1.2 hasDerivAt_g2SU3Rot12_stdMat t
    · exact h1p g2Rot01 ((1 / 2 : ℂ) • (g2Es10 - g2Fs10) - (Complex.I / 2 : ℂ) • (g2El12 + g2Fl12)) g2_oneParam_laws.2.2.1 g2_oneParam_laws.2.2.2 hasDerivAt_g2Rot01_stdMat t
  rw [g2_generated_by_oneParam] at hle; exact (hle (Subgroup.mem_top g)).1 X hX

/-- Concrete 14-dimensional adjoint matrix representation `14` of `CompactG2` on `G2AdjSpace`. -/
def g2AdjGroupRep : CompactG2 →* (G2AdjSpace →ₗ[ℂ] G2AdjSpace) where
  toFun g :=
    { toFun := fun X => ⟨g2StdMat g * X.1 * (g2StdMat g)ᴴ, g2Adj_mem g X.2⟩
      map_add' := fun X Y => Subtype.ext <| by change g2StdMat g * (X.1 + Y.1) * (g2StdMat g)ᴴ = g2StdMat g * X.1 * (g2StdMat g)ᴴ + g2StdMat g * Y.1 * (g2StdMat g)ᴴ; rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => Subtype.ext <| by change g2StdMat g * (c • X.1) * (g2StdMat g)ᴴ = c • (g2StdMat g * X.1 * (g2StdMat g)ᴴ); simp }
  map_one' := LinearMap.ext fun X => Subtype.ext <| by change g2StdMat 1 * X.1 * (g2StdMat 1)ᴴ = X.1; rw [g2StdMat_one]; simp
  map_mul' g₁ g₂ := LinearMap.ext fun X => Subtype.ext <| by
    change g2StdMat (g₁ * g₂) * X.1 * (g2StdMat (g₁ * g₂))ᴴ = g2StdMat g₁ * (g2StdMat g₂ * X.1 * (g2StdMat g₂)ᴴ) * (g2StdMat g₁)ᴴ
    rw [g2StdMat_mul, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]

lemma g2AdjGroupRep_props :
    Module.finrank ℂ G2AdjSpace = 14 ∧ Continuous (fun g : CompactG2 => LinearMap.toContinuousLinearMap (g2AdjGroupRep g)) ∧
    (∀ g : CompactG2, LinearMap.trace ℂ G2AdjSpace (g2AdjGroupRep g) = g2AdjChar g) ∧
    (∀ θ₁ θ₂ : ℝ, LinearMap.trace ℂ G2AdjSpace (g2AdjGroupRep (g2Torus θ₁ θ₂)) = g2Char 0 1 θ₁ θ₂) := by
  let eAdj : G2C ≃ₗ[ℂ] G2AdjSpace := { toFun := fun X => ⟨X.1, X.2⟩, invFun := fun X => ⟨X.1, X.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have htr_torus (θ₁ θ₂ : ℝ) : LinearMap.trace ℂ G2AdjSpace (g2AdjGroupRep (g2Torus θ₁ θ₂)) = g2AdjChar (g2Torus θ₁ θ₂) := by
    let B : Basis (Fin 14) ℂ G2AdjSpace := (Basis.mk g2Basis14_linearIndep g2Basis14_span_eq_top.ge).map eAdj
    let H : g2CartanLie := ((θ₁ : ℂ) * Complex.I) • g2CartanH 0 + ((θ₂ : ℂ) * Complex.I) • g2CartanH 1
    let d : Fin 7 → ℂ := ![((θ₁ : ℂ) + (θ₂ : ℂ)) * Complex.I, (θ₁ : ℂ) * Complex.I, (θ₂ : ℂ) * Complex.I, 0, -((θ₂ : ℂ) * Complex.I), -((θ₁ : ℂ) * Complex.I), -(((θ₁ : ℂ) + (θ₂ : ℂ)) * Complex.I)]
    have hHdiag : H.1.1 = Matrix.diagonal d := by
      rw [g2Cartan_val_eq_diagonal H]; have h1 : H.1.1 1 1 = (θ₁ : ℂ) * Complex.I := by simp [H]
      have h2 : H.1.1 2 2 = (θ₂ : ℂ) * Complex.I := by simp [H]
      congr 1; funext i; fin_cases i <;> simp [d, h1, h2] <;> ring
    have hD : g2StdMat (g2Torus θ₁ θ₂) = Matrix.diagonal (fun i => Complex.exp (d i)) := by rw [g2StdMat_torus]; congr 1; funext i; fin_cases i <;> simp [g2TorusDiag7, d]
    have hDct : (g2StdMat (g2Torus θ₁ θ₂))ᴴ = Matrix.diagonal (fun i => Complex.exp (-d i)) := by
      rw [← g2StdMat_inv_eq_conjTranspose, show (g2Torus θ₁ θ₂)⁻¹ = g2Torus (-θ₁) (-θ₂) from (eq_inv_of_mul_eq_one_left (by rw [← g2Torus_add, neg_add_cancel, neg_add_cancel, g2Torus_zero])).symm, g2StdMat_torus]
      congr 1; funext i; fin_cases i <;> simp [g2TorusDiag7, d] <;> congr 1 <;> ring
    have heig (k : Fin 14) (r₁ r₂ : ℂ) (hbr : ⁅(H : G2C), g2Basis14 k⁆ = g2WtFun r₁ r₂ H • g2Basis14 k) :
        LinearMap.toMatrix B B (g2AdjGroupRep (g2Torus θ₁ θ₂)) k k = Complex.exp (r₁ * (θ₁ : ℂ) * Complex.I + r₂ * (θ₂ : ℂ) * Complex.I) := by
      have hact : g2AdjGroupRep (g2Torus θ₁ θ₂) (B k) = Complex.exp (r₁ * (θ₁ : ℂ) * Complex.I + r₂ * (θ₂ : ℂ) * Complex.I) • B k := by
        apply Subtype.ext; ext i j
        have hM : (g2AdjGroupRep (g2Torus θ₁ θ₂) (B k)).1 = g2StdMat (g2Torus θ₁ θ₂) * (g2Basis14 k).1 * (g2StdMat (g2Torus θ₁ θ₂))ᴴ := by simp [B, eAdj, g2AdjGroupRep]
        have hBk : (B k).1 = (g2Basis14 k).1 := by simp [B, eAdj]
        rw [hM, hDct, hD, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_right_comm, ← Complex.exp_add]
        have hij := congrFun (congrFun (congrArg Subtype.val hbr) i) j
        change (H.1.1 * (g2Basis14 k).1 - (g2Basis14 k).1 * H.1.1) i j = (g2WtFun r₁ r₂ H) * (g2Basis14 k).1 i j at hij
        rw [hHdiag, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
        change _ = Complex.exp (r₁ * (θ₁ : ℂ) * Complex.I + r₂ * (θ₂ : ℂ) * Complex.I) * (B k).1 i j; rw [hBk]
        by_cases hx : (g2Basis14 k).1 i j = 0; · simp [hx]
        · have hwt : g2WtFun r₁ r₂ H = r₁ * (θ₁ : ℂ) * Complex.I + r₂ * (θ₂ : ℂ) * Complex.I := by simp [H, g2WtFun]; ring
          rw [hwt] at hij; rw [mul_right_cancel₀ hx (by linear_combination hij : (d i + -d j) * (g2Basis14 k).1 i j = (r₁ * (θ₁ : ℂ) * Complex.I + r₂ * (θ₂ : ℂ) * Complex.I) * (g2Basis14 k).1 i j)]
      rw [LinearMap.toMatrix_apply, hact, map_smul, B.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    have hbr := g2_cartan_brackets H
    have hH0 : ⁅(H : G2C), g2H 0⁆ = g2WtFun 0 0 H • g2H 0 := by rw [show g2WtFun 0 0 H = 0 by simp [g2WtFun], zero_smul]; exact congrArg Subtype.val (g2CartanLie_isLieAbelian.trivial H (g2CartanH 0))
    have hH1 : ⁅(H : G2C), g2H 1⁆ = g2WtFun 0 0 H • g2H 1 := by rw [show g2WtFun 0 0 H = 0 by simp [g2WtFun], zero_smul]; exact congrArg Subtype.val (g2CartanLie_isLieAbelian.trivial H (g2CartanH 1))
    set x := Complex.exp ((θ₁ : ℂ) * Complex.I); set y := Complex.exp ((θ₂ : ℂ) * Complex.I)
    have hxne : x ≠ 0 := Complex.exp_ne_zero _; have hyne : y ≠ 0 := Complex.exp_ne_zero _
    have hpow (a b : ℤ) : Complex.exp ((a : ℂ) * (θ₁ : ℂ) * Complex.I + (b : ℂ) * (θ₂ : ℂ) * Complex.I) = x ^ a * y ^ b := by
      rw [Complex.exp_add, show (a : ℂ) * (θ₁ : ℂ) * Complex.I = (a : ℂ) * ((θ₁ : ℂ) * Complex.I) by ring,
        show (b : ℂ) * (θ₂ : ℂ) * Complex.I = (b : ℂ) * ((θ₂ : ℂ) * Complex.I) by ring, Complex.exp_int_mul, Complex.exp_int_mul]
    have heig' (k : Fin 14) (a b : ℤ) (h : ⁅(H : G2C), g2Basis14 k⁆ = g2WtFun (a : ℂ) (b : ℂ) H • g2Basis14 k) :
        LinearMap.toMatrix B B (g2AdjGroupRep (g2Torus θ₁ θ₂)) k k = x ^ a * y ^ b := by rw [heig k a b h, hpow]
    let wts : Fin 14 → ℤ × ℤ := ![(0,0),(0,0),(0,1),(0,-1),(1,-1),(-1,1),(1,0),(-1,0),(1,1),(-1,-1),(1,2),(-1,-2),(2,1),(-2,-1)]
    have hk (k : Fin 14) : LinearMap.toMatrix B B (g2AdjGroupRep (g2Torus θ₁ θ₂)) k k = x ^ (wts k).1 * y ^ (wts k).2 := by
      fin_cases k
      exacts [heig' 0 0 0 (by simpa [g2Basis14] using hH0), heig' 1 0 0 (by simpa [g2Basis14] using hH1), heig' 2 0 1 (by simpa [g2Basis14] using hbr.1.1),
        heig' 3 0 (-1) (by simpa [g2Basis14] using hbr.1.2), heig' 4 1 (-1) (by simpa [g2Basis14] using hbr.2.1.1), heig' 5 (-1) 1 (by simpa [g2Basis14] using hbr.2.1.2),
        heig' 6 1 0 (by simpa [g2Basis14] using hbr.2.2.1.1), heig' 7 (-1) 0 (by simpa [g2Basis14] using hbr.2.2.1.2), heig' 8 1 1 (by simpa [g2Basis14] using hbr.2.2.2.1.1),
        heig' 9 (-1) (-1) (by simpa [g2Basis14] using hbr.2.2.2.1.2), heig' 10 1 2 (by simpa [g2Basis14] using hbr.2.2.2.2.1.1),
        heig' 11 (-1) (-2) (by simpa [g2Basis14] using hbr.2.2.2.2.1.2), heig' 12 2 1 (by simpa [g2Basis14] using hbr.2.2.2.2.2.1),
        heig' 13 (-2) (-1) (by simpa [g2Basis14] using hbr.2.2.2.2.2.2)]
    rw [LinearMap.trace_eq_matrix_trace ℂ B, Matrix.trace]; simp only [Matrix.diag_apply, hk]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, wts, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
    have hsq : ((g2Torus θ₁ θ₂).1.1 * (g2Torus θ₁ θ₂).1.1).trace = (g2Torus (θ₁ + θ₁) (θ₂ + θ₂)).1.1.trace := congrArg (fun x : CompactG2 => x.1.1.trace) (g2Torus_add θ₁ θ₂ θ₁ θ₂).symm
    have htr1 (a b : ℝ) : (((g2Torus a b).1.1.trace : ℝ) : ℂ) = 1 + Complex.exp ((a : ℂ) * Complex.I) + Complex.exp (-((a : ℂ) * Complex.I)) + Complex.exp ((b : ℂ) * Complex.I) + Complex.exp (-((b : ℂ) * Complex.I)) + Complex.exp (((a : ℂ) + (b : ℂ)) * Complex.I) + Complex.exp (-(((a : ℂ) + (b : ℂ)) * Complex.I)) := by
      have hc (t : ℝ) : Complex.exp ((t : ℂ) * Complex.I) + Complex.exp (-((t : ℂ) * Complex.I)) = 2 * Complex.cos (t : ℂ) := by rw [Complex.cos, neg_mul]; ring
      rw [g2Torus_trace]; push_cast
      rw [show 1 + Complex.exp ((a : ℂ) * Complex.I) + Complex.exp (-((a : ℂ) * Complex.I)) + Complex.exp ((b : ℂ) * Complex.I) + Complex.exp (-((b : ℂ) * Complex.I)) + Complex.exp (((a : ℂ) + (b : ℂ)) * Complex.I) + Complex.exp (-(((a : ℂ) + (b : ℂ)) * Complex.I)) = 1 + (Complex.exp ((a : ℂ) * Complex.I) + Complex.exp (-((a : ℂ) * Complex.I))) + (Complex.exp ((b : ℂ) * Complex.I) + Complex.exp (-((b : ℂ) * Complex.I))) + (Complex.exp (((a + b : ℝ) : ℂ) * Complex.I) + Complex.exp (-(((a + b : ℝ) : ℂ) * Complex.I))) by push_cast; ring, hc a, hc b, hc (a + b), Complex.ofReal_add]
    unfold g2AdjChar g2FundChar; rw [hsq, htr1 θ₁ θ₂, htr1 (θ₁ + θ₁) (θ₂ + θ₂)]
    have hxi : Complex.exp (-((θ₁ : ℂ) * Complex.I)) = x⁻¹ := Complex.exp_neg _; have hyi : Complex.exp (-((θ₂ : ℂ) * Complex.I)) = y⁻¹ := Complex.exp_neg _
    have hxy : Complex.exp (((θ₁ : ℂ) + (θ₂ : ℂ)) * Complex.I) = x * y := by rw [add_mul, Complex.exp_add]
    have hxyi : Complex.exp (-(((θ₁ : ℂ) + (θ₂ : ℂ)) * Complex.I)) = (x * y)⁻¹ := by rw [Complex.exp_neg, hxy]
    have h2x : Complex.exp ((((θ₁ + θ₁ : ℝ) : ℂ)) * Complex.I) = x ^ 2 := by push_cast; rw [add_mul, Complex.exp_add, sq]
    have h2y : Complex.exp ((((θ₂ + θ₂ : ℝ) : ℂ)) * Complex.I) = y ^ 2 := by push_cast; rw [add_mul, Complex.exp_add, sq]
    have h2xi : Complex.exp (-((((θ₁ + θ₁ : ℝ) : ℂ)) * Complex.I)) = (x ^ 2)⁻¹ := by rw [Complex.exp_neg, h2x]
    have h2yi : Complex.exp (-((((θ₂ + θ₂ : ℝ) : ℂ)) * Complex.I)) = (y ^ 2)⁻¹ := by rw [Complex.exp_neg, h2y]
    have h2xy : Complex.exp ((((θ₁ + θ₁ : ℝ) : ℂ) + ((θ₂ + θ₂ : ℝ) : ℂ)) * Complex.I) = (x * y) ^ 2 := by push_cast; rw [show (↑θ₁ + ↑θ₁ + (↑θ₂ + ↑θ₂)) * Complex.I = ((↑θ₁ + ↑θ₂) * Complex.I) + ((↑θ₁ + ↑θ₂) * Complex.I) by ring, Complex.exp_add, hxy, sq]
    have h2xyi : Complex.exp (-((((θ₁ + θ₁ : ℝ) : ℂ) + ((θ₂ + θ₂ : ℝ) : ℂ)) * Complex.I)) = ((x * y) ^ 2)⁻¹ := by rw [Complex.exp_neg, h2xy]
    rw [hxi, hyi, hxy, hxyi, h2x, h2y, h2xi, h2yi, h2xy, h2xyi, show Complex.exp ((θ₁ : ℂ) * Complex.I) = x from rfl, show Complex.exp ((θ₂ : ℂ) * Complex.I) = y from rfl]
    simp only [zpow_neg, zpow_ofNat]; field_simp [hxne, hyne]; ring
  have htr (g : CompactG2) : LinearMap.trace ℂ G2AdjSpace (g2AdjGroupRep g) = g2AdjChar g := by
    obtain ⟨h, θ₁, θ₂, hh⟩ := g2_exists_conj_torus g
    have htr_c : LinearMap.trace ℂ G2AdjSpace (g2AdjGroupRep (h * g * h⁻¹)) = LinearMap.trace ℂ G2AdjSpace (g2AdjGroupRep g) := by
      rw [map_mul g2AdjGroupRep, map_mul g2AdjGroupRep, LinearMap.trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul]
    rw [← g2AdjChar_conj h g, ← htr_c, hh, htr_torus]
  have hcont : Continuous (fun g : CompactG2 => LinearMap.toContinuousLinearMap (g2AdjGroupRep g)) := by
    obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective G2AdjSpace.subtype (Submodule.ker_subtype _)
    let L : (Mat7E →L[ℂ] Mat7E) →L[ℂ] (G2AdjSpace →L[ℂ] G2AdjSpace) := LinearMap.toContinuousLinearMap
      { toFun := fun T => LinearMap.toContinuousLinearMap ((π.comp (mat7ToE.symm.toLinearMap.comp (T.toLinearMap.comp mat7ToE.toLinearMap))).comp G2AdjSpace.subtype)
        map_add' := fun _ _ => ContinuousLinearMap.ext fun _ => by simp
        map_smul' := fun _ _ => ContinuousLinearMap.ext fun _ => by simp }
    have hcont_entry (i j : Fin 7) : Continuous (fun g : CompactG2 => g2StdMat g i j) := by
      have hval (g : CompactG2) : g2StdMat g i j = ∑ l, ∑ k, g2WittUᴴ i k * (g.1.1 k l : ℂ) * g2WittU l j := by simp only [g2StdMat, Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul]
      simp_rw [hval]; exact continuous_finsetSum _ fun l _ => continuous_finsetSum _ fun k _ => (continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_apply l).comp ((continuous_apply k).comp continuous_compactG2_val)))).mul continuous_const
    let toCLM : ((Fin 7 × Fin 7) → (Fin 7 × Fin 7) → ℂ) →L[ℂ] (Mat7E →L[ℂ] Mat7E) := LinearMap.toContinuousLinearMap
      { toFun := fun M => LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Matrix.of M))
        map_add' := fun M₁ M₂ => ContinuousLinearMap.ext fun w => by change Matrix.toEuclideanLin (Matrix.of M₁ + Matrix.of M₂) w = _; rw [map_add]; rfl
        map_smul' := fun c M => ContinuousLinearMap.ext fun w => by change Matrix.toEuclideanLin (c • Matrix.of M) w = _; rw [map_smul]; rfl }
    have heq : (fun g : CompactG2 => LinearMap.toContinuousLinearMap (g2AdjGroupRep g)) = fun g => L (toCLM (fun p q => g2StdMat g p.1 q.1 * star (g2StdMat g p.2 q.2))) := funext fun g => ContinuousLinearMap.ext fun X => by
      have h1 : mat7ToE.symm (toCLM (fun p q => g2StdMat g p.1 q.1 * star (g2StdMat g p.2 q.2)) (mat7ToE X.1)) = (g2AdjGroupRep g X).1 := by
        ext i j; change ∑ q : Fin 7 × Fin 7, (g2StdMat g i q.1 * star (g2StdMat g j q.2)) * X.1 q.1 q.2 = (g2StdMat g * X.1 * (g2StdMat g)ᴴ) i j
        rw [Fintype.sum_prod_type]; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      change g2AdjGroupRep g X = π (mat7ToE.symm (toCLM (fun p q => g2StdMat g p.1 q.1 * star (g2StdMat g p.2 q.2)) (mat7ToE X.1)))
      rw [h1]; exact (LinearMap.congr_fun hπ (g2AdjGroupRep g X)).symm
    rw [heq]; exact (L.continuous.comp toCLM.continuous).comp (continuous_pi fun p => continuous_pi fun q => (hcont_entry p.1 q.1).mul (continuous_star.comp (hcont_entry p.2 q.2)))
  exact ⟨eAdj.finrank_eq.symm.trans finrank_G2C, hcont, htr, fun θ₁ θ₂ => by rw [htr, ← (g2ClassChar_low _).2.2.1, g2ClassChar_torus]⟩

/-- Traceless symmetric `7 × 7` complex matrices `Sym²₀(ℂ⁷)` carrying the 27-dimensional `G₂` irrep. -/
def g2Sym0Space : Submodule ℂ Mat7C where
  carrier := {S : Mat7C | Sᵀ = S ∧ Matrix.trace S = 0}
  zero_mem' := ⟨Matrix.transpose_zero, Matrix.trace_zero _ _⟩
  add_mem' := fun h₁ h₂ => ⟨by rw [Matrix.transpose_add, h₁.1, h₂.1], by rw [Matrix.trace_add, h₁.2, h₂.2, add_zero]⟩
  smul_mem' := fun c _ h => ⟨by rw [Matrix.transpose_smul, h.1], by rw [Matrix.trace_smul, h.2, smul_zero]⟩

private lemma g2MatC_orth (g : CompactG2) :
    g.1.1.map Complex.ofReal * (g.1.1.map Complex.ofReal)ᵀ = 1 ∧ (g.1.1.map Complex.ofReal)ᵀ * g.1.1.map Complex.ofReal = 1 := by
  have h1 : g.1.1 * g.1.1ᵀ = 1 := by have h := g.1.2; rwa [Matrix.mem_orthogonalGroup_iff] at h
  have h2 : g.1.1ᵀ * g.1.1 = 1 := by have h := g.1.2; rwa [Matrix.mem_orthogonalGroup_iff'] at h
  have hm (A B : Mat7R) : (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by ext i j; simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  have ht (A : Mat7R) : (Aᵀ).map Complex.ofReal = (A.map Complex.ofReal)ᵀ := by ext i j; rfl
  exact ⟨by rw [← ht, ← hm, h1, Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one], by rw [← ht, ← hm, h2, Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one]⟩

/-- Concrete 27-dimensional representation `27` of `CompactG2` on traceless symmetric `7 × 7` matrices. -/
def g2Sym0GroupRep : CompactG2 →* (g2Sym0Space →ₗ[ℂ] g2Sym0Space) where
  toFun g :=
    let G := g.1.1.map Complex.ofReal
    { toFun := fun S => ⟨G * S.1 * Gᵀ, ⟨by rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, S.2.1, Matrix.mul_assoc],
        by rw [Matrix.trace_mul_cycle, (g2MatC_orth g).2, Matrix.one_mul, S.2.2]⟩⟩
      map_add' := fun S₁ S₂ => Subtype.ext <| by change G * (S₁.1 + S₂.1) * Gᵀ = G * S₁.1 * Gᵀ + G * S₂.1 * Gᵀ; rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c S => Subtype.ext <| by change G * (c • S.1) * Gᵀ = c • (G * S.1 * Gᵀ); simp }
  map_one' := LinearMap.ext fun S => Subtype.ext <| by change (1 : Mat7R).map Complex.ofReal * S.1 * ((1 : Mat7R).map Complex.ofReal)ᵀ = S.1; rw [Matrix.map_one Complex.ofReal Complex.ofReal_zero Complex.ofReal_one]; simp
  map_mul' g₁ g₂ := LinearMap.ext fun S => Subtype.ext <| by
    have hm : (g₁.1.1 * g₂.1.1).map Complex.ofReal = g₁.1.1.map Complex.ofReal * g₂.1.1.map Complex.ofReal := by ext i j; simp [Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    change (g₁.1.1 * g₂.1.1).map Complex.ofReal * S.1 * ((g₁.1.1 * g₂.1.1).map Complex.ofReal)ᵀ = g₁.1.1.map Complex.ofReal * (g₂.1.1.map Complex.ofReal * S.1 * (g₂.1.1.map Complex.ofReal)ᵀ) * (g₁.1.1.map Complex.ofReal)ᵀ
    rw [hm, Matrix.transpose_mul]; simp only [Matrix.mul_assoc]

private abbrev Sym0Idx := Fin 6 ⊕ Pair7
private def sym0BMat : Sym0Idx → Mat7C
  | Sum.inl i => Matrix.of fun a b => (if a = i.castSucc ∧ b = i.castSucc then 1 else 0) - (if a = 6 ∧ b = 6 then 1 else 0)
  | Sum.inr p => Matrix.of fun a b => (if a = p.1.1 ∧ b = p.1.2 then 1 else 0) + (if a = p.1.2 ∧ b = p.1.1 then 1 else 0)
private def sym0BVec (idx : Sym0Idx) : g2Sym0Space := ⟨sym0BMat idx, by
  cases idx with
  | inl i => exact ⟨by ext a b; simp [sym0BMat, and_comm], by simp only [sym0BMat, Matrix.trace, Matrix.diag_apply, Matrix.of_apply, and_self, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_self]⟩
  | inr p => exact ⟨by ext a b; simp [sym0BMat, and_comm, add_comm], by simp only [sym0BMat, Matrix.trace, Matrix.diag_apply, Matrix.of_apply]; exact Finset.sum_eq_zero fun k _ => by have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2; simp [show ¬(k = p.1.1 ∧ k = p.1.2) from fun ⟨h1, h2⟩ => hne (h1.symm.trans h2), show ¬(k = p.1.2 ∧ k = p.1.1) from fun ⟨h1, h2⟩ => hne (h2.symm.trans h1)]⟩⟩
private def sym0Coord : g2Sym0Space →ₗ[ℂ] (Sym0Idx → ℂ) where
  toFun S idx := match idx with | Sum.inl i => S.1 i.castSucc i.castSucc | Sum.inr p => S.1 p.1.1 p.1.2
  map_add' _ _ := funext fun x => by cases x <;> rfl
  map_smul' _ _ := funext fun x => by cases x <;> rfl
private def sym0Equiv : g2Sym0Space ≃ₗ[ℂ] (Sym0Idx → ℂ) := LinearEquiv.ofLinearMap sym0Coord (Fintype.linearCombination ℂ sym0BVec)
  (LinearMap.ext fun f => funext fun idx => by
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Fintype.linearCombination_apply]
    have hc : sym0Coord (∑ j, f j • sym0BVec j) idx = ∑ j, f j * sym0Coord (sym0BVec j) idx := by rw [map_sum, Finset.sum_apply]; exact Finset.sum_congr rfl fun _ _ => by simp
    have hne6 (i : Fin 6) : i.castSucc ≠ (6 : Fin 7) := Fin.castSucc_ne_last i
    rw [hc, Finset.sum_eq_single idx]
    · cases idx with | inl i => simp [sym0Coord, sym0BVec, sym0BMat, hne6 i] | inr p => simp [sym0Coord, sym0BVec, sym0BMat, ne_of_lt p.2, ne_of_gt p.2]
    · intro j _ hj; cases idx with
      | inl i => cases j with
        | inl k => have hki : i.castSucc ≠ k.castSucc := fun h => hj (congrArg Sum.inl (Fin.castSucc_injective _ h.symm)); simp [sym0Coord, sym0BVec, sym0BMat, hki, hne6 i]
        | inr p => have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2; simp [sym0Coord, sym0BVec, sym0BMat, show ¬(i.castSucc = p.1.1 ∧ i.castSucc = p.1.2) from fun ⟨h1, h2⟩ => hne (h1.symm.trans h2), show ¬(i.castSucc = p.1.2 ∧ i.castSucc = p.1.1) from fun ⟨h1, h2⟩ => hne (h2.symm.trans h1)]
      | inr p => cases j with
        | inl k => have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2; simp [sym0Coord, sym0BVec, sym0BMat, show ¬(p.1.1 = k.castSucc ∧ p.1.2 = k.castSucc) from fun ⟨h1, h2⟩ => hne (h1.trans h2.symm), show ¬(p.1.1 = 6 ∧ p.1.2 = 6) from fun ⟨h1, h2⟩ => hne (h1.trans h2.symm)]
        | inr q => simp [sym0Coord, sym0BVec, sym0BMat, show ¬(p.1.1 = q.1.1 ∧ p.1.2 = q.1.2) from fun ⟨h1, h2⟩ => hj (congrArg Sum.inr (Subtype.ext (Prod.ext h1.symm h2.symm))), show ¬(p.1.1 = q.1.2 ∧ p.1.2 = q.1.1) from fun ⟨h1, h2⟩ => not_lt.mpr (le_of_lt q.2) (h1 ▸ h2 ▸ p.2)]
    · intro h; exact (h (Finset.mem_univ _)).elim)
  (LinearMap.ext fun S => Subtype.ext <| by
    ext a b; simp only [LinearMap.comp_apply, LinearMap.id_apply, Fintype.linearCombination_apply]
    have hsum : (∑ j : Sym0Idx, sym0Coord S j • sym0BVec j).1 a b = (∑ i : Fin 6, S.1 i.castSucc i.castSucc * (if a = i.castSucc ∧ b = i.castSucc then 1 else 0) - ∑ i : Fin 6, S.1 i.castSucc i.castSucc * (if a = 6 ∧ b = 6 then 1 else 0)) +
        ∑ p : Pair7, S.1 p.1.1 p.1.2 * ((if a = p.1.1 ∧ b = p.1.2 then 1 else 0) + (if a = p.1.2 ∧ b = p.1.1 then 1 else 0)) := by
      have h1 : (∑ j : Sym0Idx, sym0Coord S j • sym0BVec j).1 = ∑ j : Sym0Idx, sym0Coord S j • (sym0BVec j).1 := by rw [AddSubmonoidClass.coe_finsetSum]; rfl
      rw [h1, Matrix.sum_apply, Fintype.sum_sum_type]; simp only [Matrix.smul_apply, smul_eq_mul, sym0Coord, LinearMap.coe_mk, AddHom.coe_mk, sym0BVec, sym0BMat, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib]
    rw [hsum]; have htr0 : ∑ i : Fin 6, S.1 i.castSucc i.castSucc + S.1 6 6 = 0 := by simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_castSucc] using S.2.2
    by_cases hab : a = b
    · subst hab
      have hpair0 : ∑ p : Pair7, S.1 p.1.1 p.1.2 * ((if a = p.1.1 ∧ a = p.1.2 then (1 : ℂ) else 0) + (if a = p.1.2 ∧ a = p.1.1 then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun p _ => by have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2; simp [show ¬(a = p.1.1 ∧ a = p.1.2) from fun ⟨h1, h2⟩ => hne (h1.symm.trans h2), show ¬(a = p.1.2 ∧ a = p.1.1) from fun ⟨h1, h2⟩ => hne (h2.symm.trans h1)]
      rw [hpair0, add_zero]
      by_cases ha6 : a = 6
      · subst ha6; have h0 : ∑ i : Fin 6, S.1 i.castSucc i.castSucc * (if (6 : Fin 7) = i.castSucc ∧ (6 : Fin 7) = i.castSucc then (1 : ℂ) else 0) = 0 := Finset.sum_eq_zero fun i _ => by simp [show (6 : Fin 7) ≠ i.castSucc from (Fin.castSucc_ne_last i).symm]
        rw [h0]; simp only [and_self, ↓reduceIte, mul_one, zero_sub]; linear_combination -htr0
      · obtain ⟨i₀, rfl⟩ : ∃ i₀ : Fin 6, a = i₀.castSucc := ⟨⟨a.1, by omega⟩, Fin.ext rfl⟩
        simp only [ha6, false_and, ↓reduceIte, mul_zero, Finset.sum_const_zero, sub_zero]
        rw [Finset.sum_eq_single i₀] <;> simp (config := { contextual := true }) [show ∀ j : Fin 6, j ≠ i₀ → i₀.castSucc ≠ j.castSucc from fun j hji h => hji (Fin.castSucc_injective _ h).symm]
    · have hd1 : ∑ i : Fin 6, S.1 i.castSucc i.castSucc * (if a = i.castSucc ∧ b = i.castSucc then (1 : ℂ) else 0) = 0 := Finset.sum_eq_zero fun i _ => by simp [show ¬(a = i.castSucc ∧ b = i.castSucc) from fun ⟨h1, h2⟩ => hab (h1.trans h2.symm)]
      have hd2 : ∑ i : Fin 6, S.1 i.castSucc i.castSucc * (if a = 6 ∧ b = 6 then (1 : ℂ) else 0) = 0 := Finset.sum_eq_zero fun i _ => by simp [show ¬(a = 6 ∧ b = 6) from fun ⟨h1, h2⟩ => hab (h1.trans h2.symm)]
      rw [hd1, hd2, sub_self, zero_add]
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · refine (Finset.sum_eq_single (⟨(a, b), hlt⟩ : Pair7) (fun p _ hp => by simp [show ¬(a = p.1.1 ∧ b = p.1.2) from fun ⟨h1, h2⟩ => hp (Subtype.ext (Prod.ext h1.symm h2.symm)), show ¬(a = p.1.2 ∧ b = p.1.1) from fun ⟨h1, h2⟩ => not_lt.mpr (le_of_lt p.2) (h1 ▸ h2 ▸ hlt)]) (fun h => (h (Finset.mem_univ _)).elim)).trans (by simp [ne_of_lt hlt])
      · refine (Finset.sum_eq_single (⟨(b, a), hgt⟩ : Pair7) (fun p _ hp => by simp [show ¬(a = p.1.1 ∧ b = p.1.2) from fun ⟨h1, h2⟩ => not_lt.mpr (le_of_lt p.2) (h1 ▸ h2 ▸ hgt), show ¬(a = p.1.2 ∧ b = p.1.1) from fun ⟨h1, h2⟩ => hp (Subtype.ext (Prod.ext h2.symm h1.symm))]) (fun h => (h (Finset.mem_univ _)).elim)).trans (by simp [ne_of_lt hgt]; exact congrFun (congrFun S.2.1.symm b) a))

lemma g2Sym0GroupRep_props :
    Module.finrank ℂ g2Sym0Space = 27 ∧ Continuous (fun g : CompactG2 => LinearMap.toContinuousLinearMap (g2Sym0GroupRep g)) ∧
    (∀ g : CompactG2, LinearMap.trace ℂ g2Sym0Space (g2Sym0GroupRep g) = g2Sym0Char g) ∧
    (∀ θ₁ θ₂ : ℝ, LinearMap.trace ℂ g2Sym0Space (g2Sym0GroupRep (g2Torus θ₁ θ₂)) = g2Char 2 0 θ₁ θ₂) := by
  have hdim : Module.finrank ℂ g2Sym0Space = 27 := by rw [sym0Equiv.finrank_eq, Module.finrank_pi]; decide
  have htr (g : CompactG2) : LinearMap.trace ℂ g2Sym0Space (g2Sym0GroupRep g) = g2Sym0Char g := by
    let B := (Pi.basisFun ℂ Sym0Idx).map sym0Equiv.symm
    let G : Mat7C := g.1.1.map Complex.ofReal
    have hBeq (idx : Sym0Idx) : B idx = sym0BVec idx := by
      rw [Basis.map_apply, Pi.basisFun_apply]; change (Fintype.linearCombination ℂ sym0BVec) (Pi.single idx 1) = sym0BVec idx
      rw [Fintype.linearCombination_apply, Finset.sum_eq_single idx] <;> simp (config := { contextual := true })
    have hdiag (idx : Sym0Idx) : LinearMap.toMatrix B B (g2Sym0GroupRep g) idx idx = sym0Coord (g2Sym0GroupRep g (sym0BVec idx)) idx := by
      rw [LinearMap.toMatrix_apply, hBeq]; simp [B, Pi.basisFun_repr, sym0Equiv]
    rw [LinearMap.trace_eq_matrix_trace ℂ B, Matrix.trace, Fintype.sum_sum_type]; simp only [Matrix.diag_apply, hdiag]
    have hcell (a b q r : Fin 7) : ∑ x : Fin 7, (∑ y : Fin 7, G a y * (if y = q ∧ x = r then (1 : ℂ) else 0)) * G b x = G a q * G b r := by
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single q] <;> simp (config := { contextual := true })
      · intro x _ hxr; simp [hxr]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hinl (i : Fin 6) : sym0Coord (g2Sym0GroupRep g (sym0BVec (Sum.inl i))) (Sum.inl i) = G i.castSucc i.castSucc * G i.castSucc i.castSucc - G i.castSucc 6 * G i.castSucc 6 := by
      change (G * sym0BMat (Sum.inl i) * Gᵀ) i.castSucc i.castSucc = _
      rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Matrix.transpose_apply, sym0BMat, Matrix.of_apply, mul_sub, Finset.sum_sub_distrib, sub_mul, Finset.sum_sub_distrib, hcell]
    have hinr (p : Pair7) : sym0Coord (g2Sym0GroupRep g (sym0BVec (Sum.inr p))) (Sum.inr p) = G p.1.1 p.1.1 * G p.1.2 p.1.2 + G p.1.1 p.1.2 * G p.1.2 p.1.1 := by
      change (G * sym0BMat (Sum.inr p) * Gᵀ) p.1.1 p.1.2 = _
      rw [Matrix.mul_apply]; simp_rw [Matrix.mul_apply, Matrix.transpose_apply, sym0BMat, Matrix.of_apply, mul_add, Finset.sum_add_distrib, add_mul, Finset.sum_add_distrib, hcell]
    simp_rw [hinl, hinr, Finset.sum_sub_distrib]
    have hcol6 : ∑ i : Fin 6, G i.castSucc 6 * G i.castSucc 6 + G 6 6 * G 6 6 = 1 := by simpa [G, Matrix.mul_apply, Fin.sum_univ_castSucc] using congrFun (congrFun (g2MatC_orth g).2 6) 6
    have h2sum : 2 * ∑ p : Pair7, (G p.1.1 p.1.1 * G p.1.2 p.1.2 + G p.1.1 p.1.2 * G p.1.2 p.1.1) = ∑ i : Fin 7, ∑ j : Fin 7, (if i = j then 0 else G i i * G j j + G i j * G j i) := by
      let Slt := Finset.univ.filter (fun p : Fin 7 × Fin 7 => p.1 < p.2)
      let Sgt := Finset.univ.filter (fun p : Fin 7 × Fin 7 => p.2 < p.1)
      have hlt : ∑ p : Pair7, (G p.1.1 p.1.1 * G p.1.2 p.1.2 + G p.1.1 p.1.2 * G p.1.2 p.1.1) = ∑ p ∈ Slt, (G p.1 p.1 * G p.2 p.2 + G p.1 p.2 * G p.2 p.1) :=
        (Finset.sum_subtype Slt (fun _ => by simp [Slt]) (fun p : Fin 7 × Fin 7 => G p.1 p.1 * G p.2 p.2 + G p.1 p.2 * G p.2 p.1)).symm
      have hgt : ∑ p ∈ Sgt, (G p.1 p.1 * G p.2 p.2 + G p.1 p.2 * G p.2 p.1) = ∑ p ∈ Slt, (G p.1 p.1 * G p.2 p.2 + G p.1 p.2 * G p.2 p.1) :=
        Finset.sum_bij (fun p _ => (p.2, p.1)) (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
          (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)) (fun p hp => ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩) (fun p _ => by ring)
      rw [hlt, two_mul]; conv_lhs => rhs; rw [← hgt]
      rw [← Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2), ← Fintype.sum_prod_type']
      refine (Finset.sum_congr rfl fun p hp => ?_).trans (Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_)
      · rcases Finset.mem_union.mp hp with h | h
        · rw [if_neg (ne_of_lt (Finset.mem_filter.mp h).2)]
        · rw [if_neg (ne_of_gt (Finset.mem_filter.mp h).2)]
      · rw [if_pos (le_antisymm (not_lt.mp fun h => hp (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))) (not_lt.mp fun h => hp (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))))]
    have htot : (∑ i : Fin 7, ∑ j : Fin 7, (if i = j then (0 : ℂ) else G i i * G j j + G i j * G j i)) + 2 * ∑ i : Fin 7, G i i * G i i = (Matrix.trace G) ^ 2 + Matrix.trace (G * G) := by
      have hs : ∑ i : Fin 7, ∑ j : Fin 7, (G i i * G j j + G i j * G j i) = (Matrix.trace G) ^ 2 + Matrix.trace (G * G) := by
        simp only [Finset.sum_add_distrib, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, sq, Finset.sum_mul, Finset.mul_sum]; congr 1; exact Finset.sum_comm
      rw [← hs, two_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase (s := Finset.univ) (fun j => G i i * G j j + G i j * G j i) (Finset.mem_univ i)]
      simp only [↓reduceIte, zero_add]; rw [add_comm]; congr 1; exact Finset.sum_congr rfl fun j hj => by rw [if_neg (Ne.symm (Finset.mem_erase.mp hj).1)]
    have hdiag7 : ∑ i : Fin 7, G i i * G i i = ∑ i : Fin 6, G i.castSucc i.castSucc * G i.castSucc i.castSucc + G 6 6 * G 6 6 := Fin.sum_univ_castSucc _
    have htrG : Matrix.trace G = g2FundChar g := by simp [G, g2FundChar, Matrix.trace, Matrix.diag_apply]
    have htrG2 : Matrix.trace (G * G) = ((g.1.1 * g.1.1).trace : ℂ) := by
      rw [show G * G = (g.1.1 * g.1.1).map Complex.ofReal by ext i j; simp [G, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]]; simp [Matrix.trace, Matrix.diag_apply]
    unfold g2Sym0Char; rw [← htrG, ← htrG2]; linear_combination (h2sum + htot - 2 * hdiag7 - 2 * hcol6) / 2
  have hcont : Continuous (fun g : CompactG2 => LinearMap.toContinuousLinearMap (g2Sym0GroupRep g)) := by
    let L : (Sym0Idx → Sym0Idx → ℂ) →L[ℂ] (g2Sym0Space →L[ℂ] g2Sym0Space) := LinearMap.toContinuousLinearMap
      { toFun := fun M => LinearMap.toContinuousLinearMap (sym0Equiv.symm.toLinearMap.comp ((Matrix.mulVecLin (Matrix.of M)).comp sym0Equiv.toLinearMap))
        map_add' := fun M₁ M₂ => ContinuousLinearMap.ext fun S => by change sym0Equiv.symm ((Matrix.of M₁ + Matrix.of M₂) *ᵥ sym0Equiv S) = _; rw [Matrix.add_mulVec, map_add]; rfl
        map_smul' := fun c M => ContinuousLinearMap.ext fun S => by change sym0Equiv.symm ((c • Matrix.of M) *ᵥ sym0Equiv S) = _; rw [Matrix.smul_mulVec, map_smul]; rfl }
    have hcontG (i j : Fin 7) : Continuous (fun g : CompactG2 => (g.1.1.map Complex.ofReal) i j) := Complex.continuous_ofReal.comp ((continuous_apply j).comp ((continuous_apply i).comp continuous_compactG2_val))
    have hcontM (i j : Sym0Idx) : Continuous (fun g : CompactG2 => sym0Coord (g2Sym0GroupRep g (sym0BVec j)) i) := by
      have hcell (a b : Fin 7) : Continuous (fun g : CompactG2 => (g2Sym0GroupRep g (sym0BVec j)).1 a b) := by
        have hval (g : CompactG2) : (g2Sym0GroupRep g (sym0BVec j)).1 a b = ∑ k, ∑ l, (g.1.1.map Complex.ofReal) a l * (sym0BVec j).1 l k * (g.1.1.map Complex.ofReal) b k := by
          change (g.1.1.map Complex.ofReal * (sym0BVec j).1 * (g.1.1.map Complex.ofReal)ᵀ) a b = _; simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        simp_rw [hval]; exact continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ => ((hcontG a l).mul continuous_const).mul (hcontG b k)
      cases i with | inl i => exact hcell i.castSucc i.castSucc | inr p => exact hcell p.1.1 p.1.2
    have heq : (fun g : CompactG2 => LinearMap.toContinuousLinearMap (g2Sym0GroupRep g)) = fun g => L (fun i j => sym0Coord (g2Sym0GroupRep g (sym0BVec j)) i) := funext fun g => ContinuousLinearMap.ext fun S => by
      have hS : S = ∑ j : Sym0Idx, sym0Coord S j • sym0BVec j := (sym0Equiv.symm_apply_apply S).symm
      change g2Sym0GroupRep g S = ∑ i : Sym0Idx, (∑ j : Sym0Idx, sym0Coord (g2Sym0GroupRep g (sym0BVec j)) i * sym0Coord S j) • sym0BVec i
      conv_lhs => rw [hS, map_sum]
      rw [show (∑ j : Sym0Idx, g2Sym0GroupRep g (sym0Coord S j • sym0BVec j)) = ∑ j : Sym0Idx, sym0Coord S j • g2Sym0GroupRep g (sym0BVec j) from Finset.sum_congr rfl fun _ _ => map_smul _ _ _]
      conv_lhs => rw [← sym0Equiv.symm_apply_apply (∑ j, _)]
      change ∑ i : Sym0Idx, sym0Coord (∑ j, sym0Coord S j • g2Sym0GroupRep g (sym0BVec j)) i • sym0BVec i = _
      refine Finset.sum_congr rfl fun i _ => ?_; congr 1; rw [map_sum, Finset.sum_apply]; exact Finset.sum_congr rfl fun j _ => by simp [mul_comm]
    rw [heq]; exact L.continuous.comp (continuous_pi fun i => continuous_pi fun j => hcontM i j)
  exact ⟨hdim, hcont, htr, fun θ₁ θ₂ => by rw [htr, ← (g2ClassChar_low _).2.2.2, g2ClassChar_torus]⟩

/-! ### 2. The 2D `G₂` Weyl Torus Integral Functional -/

/-- Normalized 2D Weyl torus integral on `T² = [0, 2π]²` for compact exceptional `G₂`:
`(1 / (12 (2π)²)) ∫₀^{2π} ∫₀^{2π} g(θ₁, θ₂) |Δ_{G₂}(θ₁, θ₂)|² dθ₂ dθ₁`. -/
def g2WeylIntegral (g : ℝ → ℝ → ℂ) : ℂ :=
  ((1 : ℂ) / (12 * (2 * Real.pi : ℂ) ^ 2)) * ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), g θ₁ θ₂ * ((‖g2WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ)

private lemma continuous_g2WeylDenom : Continuous (fun p : ℝ × ℝ => g2WeylDenom p.1 p.2) := by
  have heq : (fun p : ℝ × ℝ => g2WeylDenom p.1 p.2) = fun p => ((-64 * Real.sin (p.1 / 2) * Real.sin (p.2 / 2) * Real.sin ((p.1 + p.2) / 2) * Real.sin ((p.1 - p.2) / 2) * Real.sin ((2 * p.1 + p.2) / 2) * Real.sin ((p.1 + 2 * p.2) / 2) : ℝ) : ℂ) := funext fun p => g2WeylDenom_eq_trig p.1 p.2
  rw [heq]; fun_prop
private lemma continuous_g2WeylWeightReal : Continuous (fun p : ℝ × ℝ => ‖g2WeylDenom p.1 p.2‖ ^ 2) := (continuous_norm.comp continuous_g2WeylDenom).pow 2
private lemma continuous_g2WeylWeight : Continuous (fun p : ℝ × ℝ => ((‖g2WeylDenom p.1 p.2‖ ^ 2 : ℝ) : ℂ)) := Complex.continuous_ofReal.comp continuous_g2WeylWeightReal
private lemma g2WeylIntegral_eq_inner_zero (g : ℝ → ℝ → ℂ) : g2WeylIntegral g = g2WeylInner g 0 0 := by
  have h00 (θ₁ θ₂ : ℝ) : g2Char 0 0 θ₁ θ₂ = 1 := by rw [← g2ClassChar_torus]; exact (g2ClassChar_low _).1
  unfold g2WeylIntegral g2WeylInner; simp_rw [h00, star_one, mul_one]

/-- The 2D Weyl torus integral of `g2Char a b` equals `1` if `(a, b) = (0, 0)` and `0` otherwise. -/
theorem g2WeylIntegral_char (a b : ℕ) : g2WeylIntegral (g2Char a b) = if a = 0 ∧ b = 0 then (1 : ℂ) else 0 := by rw [g2WeylIntegral_eq_inner_zero, g2_weyl_character_orthogonality]
/-- Normalization of the 2D `G₂` Weyl torus integral: `g2WeylIntegral 1 = 1`. -/
theorem g2WeylIntegral_one : g2WeylIntegral (fun _ _ => 1) = 1 := by
  rw [show (fun θ₁ θ₂ : ℝ => (1 : ℂ)) = g2Char 0 0 from funext fun _ => funext fun _ => by rw [← g2ClassChar_torus]; exact (g2ClassChar_low _).1.symm, g2WeylIntegral_char]; simp
private lemma integral_g2WeylWeightReal : ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), ‖g2WeylDenom θ₁ θ₂‖ ^ 2 = 12 * (2 * Real.pi) ^ 2 := by
  have h1 := g2WeylIntegral_one; unfold g2WeylIntegral at h1; simp only [one_mul, intervalIntegral.integral_ofReal] at h1
  have hne : (12 * (2 * Real.pi : ℂ) ^ 2) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
  have hmul := congrArg (fun z : ℂ => (12 * (2 * Real.pi : ℂ) ^ 2) * z) h1
  rw [← mul_assoc, mul_one_div_cancel hne, one_mul, mul_one] at hmul; exact Complex.ofReal_injective (by exact_mod_cast hmul)
theorem g2WeylIntegral_zero : g2WeylIntegral (fun _ _ => 0) = 0 := by simp [g2WeylIntegral]
theorem g2WeylIntegral_const_mul (c : ℂ) (g : ℝ → ℝ → ℂ) : g2WeylIntegral (fun θ₁ θ₂ => c * g θ₁ θ₂) = c * g2WeylIntegral g := by unfold g2WeylIntegral; simp_rw [mul_assoc, intervalIntegral.integral_const_mul]; ring

theorem g2WeylIntegral_add {g₁ g₂ : ℝ → ℝ → ℂ} (h₁ : Continuous fun p : ℝ × ℝ => g₁ p.1 p.2) (h₂ : Continuous fun p : ℝ × ℝ => g₂ p.1 p.2) :
    g2WeylIntegral (fun θ₁ θ₂ => g₁ θ₁ θ₂ + g₂ θ₁ θ₂) = g2WeylIntegral g₁ + g2WeylIntegral g₂ := by
  unfold g2WeylIntegral; let F : ℝ → ℝ → ℂ := fun θ₁ θ₂ => g₁ θ₁ θ₂ * ((‖g2WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ); let G : ℝ → ℝ → ℂ := fun θ₁ θ₂ => g₂ θ₁ θ₂ * ((‖g2WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ)
  have hF : Continuous (Function.uncurry F) := h₁.mul continuous_g2WeylWeight; have hG : Continuous (Function.uncurry G) := h₂.mul continuous_g2WeylWeight
  have hinner (θ₁ : ℝ) : ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), (g₁ θ₁ θ₂ + g₂ θ₁ θ₂) * ((‖g2WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ) = (∫ θ₂ in (0 : ℝ)..(2 * Real.pi), F θ₁ θ₂) + (∫ θ₂ in (0 : ℝ)..(2 * Real.pi), G θ₁ θ₂) := by
    rw [show (fun θ₂ : ℝ => (g₁ θ₁ θ₂ + g₂ θ₁ θ₂) * ((‖g2WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ)) = fun θ₂ => F θ₁ θ₂ + G θ₁ θ₂ from funext fun _ => add_mul _ _ _]
    exact intervalIntegral.integral_add ((hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _) ((hG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
  simp_rw [hinner]
  rw [intervalIntegral.integral_add ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF (0 : ℝ) (2 * Real.pi)).intervalIntegrable _ _) ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hG (0 : ℝ) (2 * Real.pi)).intervalIntegrable _ _), mul_add]

theorem g2WeylIntegral_sub {g₁ g₂ : ℝ → ℝ → ℂ} (h₁ : Continuous fun p : ℝ × ℝ => g₁ p.1 p.2) (h₂ : Continuous fun p : ℝ × ℝ => g₂ p.1 p.2) :
    g2WeylIntegral (fun θ₁ θ₂ => g₁ θ₁ θ₂ - g₂ θ₁ θ₂) = g2WeylIntegral g₁ - g2WeylIntegral g₂ := by
  rw [show (fun θ₁ θ₂ => g₁ θ₁ θ₂ - g₂ θ₁ θ₂) = fun θ₁ θ₂ => g₁ θ₁ θ₂ + (-1 : ℂ) * g₂ θ₁ θ₂ from funext fun _ => funext fun _ => by ring, g2WeylIntegral_add (g₂ := fun θ₁ θ₂ => (-1 : ℂ) * g₂ θ₁ θ₂) h₁ (continuous_const.mul h₂), g2WeylIntegral_const_mul]; ring

theorem g2WeylIntegral_finset_sum {ι : Type*} (S : Finset ι) (g : ι → ℝ → ℝ → ℂ) (hg : ∀ i ∈ S, Continuous fun p : ℝ × ℝ => g i p.1 p.2) :
    g2WeylIntegral (fun θ₁ θ₂ => ∑ i ∈ S, g i θ₁ θ₂) = ∑ i ∈ S, g2WeylIntegral (g i) := by
  classical
  induction S using Finset.induction with
  | empty => simp [g2WeylIntegral_zero]
  | insert a s ha ih => simp_rw [Finset.sum_insert ha]; rw [g2WeylIntegral_add (hg a (Finset.mem_insert_self a s)) (continuous_finsetSum s fun i hi => hg i (Finset.mem_insert_of_mem hi)), ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

theorem norm_g2WeylIntegral_le {g : ℝ → ℝ → ℂ} (hg : Continuous fun p : ℝ × ℝ => g p.1 p.2) {C : ℝ} (hbound : ∀ θ₁ θ₂ : ℝ, ‖g θ₁ θ₂‖ ≤ C) : ‖g2WeylIntegral g‖ ≤ C := by
  have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hden_pos : (0 : ℝ) < 12 * (2 * Real.pi) ^ 2 := by positivity
  let F : ℝ → ℝ → ℂ := fun θ₁ θ₂ => g θ₁ θ₂ * ((‖g2WeylDenom θ₁ θ₂‖ ^ 2 : ℝ) : ℂ)
  have hF : Continuous (Function.uncurry F) := hg.mul continuous_g2WeylWeight; have hW : Continuous (Function.uncurry fun θ₁ θ₂ : ℝ => C * ‖g2WeylDenom θ₁ θ₂‖ ^ 2) := continuous_const.mul continuous_g2WeylWeightReal
  have hinner (θ₁ : ℝ) : ‖∫ θ₂ in (0 : ℝ)..(2 * Real.pi), F θ₁ θ₂‖ ≤ ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), C * ‖g2WeylDenom θ₁ θ₂‖ ^ 2 :=
    (intervalIntegral.norm_integral_le_integral_norm h2pi).trans <| intervalIntegral.integral_mono_on h2pi ((continuous_norm.comp (hF.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _) ((hW.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _) fun θ₂ _ => by simp only [F, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]; exact mul_le_mul_of_nonneg_right (hbound θ₁ θ₂) (sq_nonneg _)
  have houter : ‖∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), F θ₁ θ₂‖ ≤ C * (12 * (2 * Real.pi) ^ 2) := calc
    _ ≤ ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ‖∫ θ₂ in (0 : ℝ)..(2 * Real.pi), F θ₁ θ₂‖ := intervalIntegral.norm_integral_le_integral_norm h2pi
    _ ≤ ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), C * ‖g2WeylDenom θ₁ θ₂‖ ^ 2 := intervalIntegral.integral_mono_on h2pi ((continuous_norm.comp (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hF (0 : ℝ) (2 * Real.pi))).intervalIntegrable _ _) ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hW (0 : ℝ) (2 * Real.pi)).intervalIntegrable _ _) fun θ₁ _ => hinner θ₁
    _ = C * (12 * (2 * Real.pi) ^ 2) := by simp_rw [intervalIntegral.integral_const_mul, integral_g2WeylWeightReal]
  have hnorm_coeff : ‖(1 : ℂ) / (12 * (2 * Real.pi : ℂ) ^ 2)‖ = (12 * (2 * Real.pi) ^ 2)⁻¹ := by rw [show (12 * (2 * Real.pi : ℂ) ^ 2) = ((12 * (2 * Real.pi) ^ 2 : ℝ) : ℂ) by push_cast; rfl, one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
  calc ‖g2WeylIntegral g‖ = (12 * (2 * Real.pi) ^ 2)⁻¹ * ‖∫ θ₁ in (0 : ℝ)..(2 * Real.pi), ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), F θ₁ θ₂‖ := by rw [g2WeylIntegral, norm_mul, hnorm_coeff]
    _ ≤ (12 * (2 * Real.pi) ^ 2)⁻¹ * (C * (12 * (2 * Real.pi) ^ 2)) := mul_le_mul_of_nonneg_left houter (inv_nonneg.mpr hden_pos.le)
    _ = C := by field_simp [hden_pos.ne']

/-! ### 3. Unconditional Mathlib Haar-Measure Weyl Integration and Schur Orthogonality on `CompactG2` -/

/-- Full-group agreement between `g2ClassChar a b` and `g ↦ Tr(g2GroupIrrep a b g)` across `CompactG2`. -/
theorem g2ClassChar_eq_irrep_char (a b : ℕ) (g : CompactG2) : g2ClassChar a b g = LinearMap.trace ℂ (g2GroupIrrepSpace a b) (g2GroupIrrep a b g) := by
  obtain ⟨h, θ₁, θ₂, hh⟩ := g2_exists_conj_torus g
  have htr_conj : LinearMap.trace ℂ (g2GroupIrrepSpace a b) (g2GroupIrrep a b (h * g * h⁻¹)) = LinearMap.trace ℂ (g2GroupIrrepSpace a b) (g2GroupIrrep a b g) := by
    rw [map_mul (g2GroupIrrep a b), map_mul (g2GroupIrrep a b), LinearMap.trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul]
  rw [← g2ClassChar_conj a b h g, ← htr_conj, hh, g2ClassChar_torus, g2GroupIrrep_torus_char]

/-- Exact Haar-measure average of every irreducible class character `g2ClassChar a b` on `CompactG2`. -/
theorem g2_haar_integral_classChar (a b : ℕ) : ∫ g : CompactG2, g2ClassChar a b g ∂g2HaarMeasure = if a = 0 ∧ b = 0 then (1 : ℂ) else 0 := by
  simp_rw [g2ClassChar_eq_irrep_char]; exact g2_haar_integral_irrep_char a b g2HaarMeasure

/-- Exact equality of the Haar integral and 2D torus Weyl integral on every `g2ClassChar a b`. -/
theorem g2_haar_eq_weyl_on_classChar (a b : ℕ) : ∫ g : CompactG2, g2ClassChar a b g ∂g2HaarMeasure = g2WeylIntegral (fun θ₁ θ₂ => g2ClassChar a b (g2Torus θ₁ θ₂)) := by
  simp_rw [g2ClassChar_torus, g2_haar_integral_classChar, g2WeylIntegral_char]

/-- **Unconditional Mathlib Haar-Measure Weyl Integration Formula for Compact Exceptional `G₂`:**
for every continuous class function `f : CompactG2 → ℂ`,
`∫ g, f g ∂g2HaarMeasure = (1 / (12 (2π)²)) ∫₀^{2π} ∫₀^{2π} f(g2Torus θ₁ θ₂) |Δ_{G₂}(θ₁, θ₂)|² dθ₂ dθ₁`. -/
theorem compactG2_haar_weyl_integration (f : CompactG2 → ℂ) (hcont : Continuous f) (hclass : ∀ g h, f (h * g * h⁻¹) = f g) :
    ∫ g : CompactG2, f g ∂g2HaarMeasure = g2WeylIntegral (fun θ₁ θ₂ => f (g2Torus θ₁ θ₂)) := by
  apply sub_eq_zero.mp; apply norm_eq_zero.mp; refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _); rw [zero_add]
  obtain ⟨S, c, happrox⟩ := g2_class_function_uniform_approx_by_chars f hcont hclass (half_pos hε)
  let h : CompactG2 → ℂ := fun g => ∑ p ∈ S, c p * g2ClassChar p.1 p.2 g
  have hterm_cont : ∀ p ∈ S, Continuous (fun g : CompactG2 => c p * g2ClassChar p.1 p.2 g) := fun p _ => continuous_const.mul (continuous_g2ClassChar p.1 p.2)
  have hh_cont : Continuous h := continuous_finsetSum S hterm_cont
  have hf_int : Integrable f g2HaarMeasure := hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh_int : Integrable h g2HaarMeasure := hh_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h_eq : ∫ g : CompactG2, h g ∂g2HaarMeasure = g2WeylIntegral (fun θ₁ θ₂ => h (g2Torus θ₁ θ₂)) := by
    rw [integral_finsetSum S fun p hp => (hterm_cont p hp).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
      g2WeylIntegral_finset_sum S (fun p θ₁ θ₂ => c p * g2ClassChar p.1 p.2 (g2Torus θ₁ θ₂)) (fun p hp => (hterm_cont p hp).comp continuous_g2Torus)]
    exact Finset.sum_congr rfl fun p _ => by rw [integral_const_mul, g2WeylIntegral_const_mul, g2_haar_eq_weyl_on_classChar]
  have hdiff : (∫ g : CompactG2, f g ∂g2HaarMeasure) - g2WeylIntegral (fun θ₁ θ₂ => f (g2Torus θ₁ θ₂)) =
      (∫ g : CompactG2, (f g - h g) ∂g2HaarMeasure) - g2WeylIntegral (fun θ₁ θ₂ => f (g2Torus θ₁ θ₂) - h (g2Torus θ₁ θ₂)) := by
    rw [integral_sub hf_int hh_int, g2WeylIntegral_sub (hcont.comp continuous_g2Torus) (hh_cont.comp continuous_g2Torus), h_eq]; ring
  rw [hdiff]
  have hH_le : ‖∫ g : CompactG2, (f g - h g) ∂g2HaarMeasure‖ ≤ ε / 2 := by simpa [probReal_univ] using norm_integral_le_of_norm_le_const (μ := g2HaarMeasure) (Filter.Eventually.of_forall fun g => (happrox g).le)
  calc ‖(∫ g : CompactG2, (f g - h g) ∂g2HaarMeasure) - g2WeylIntegral (fun θ₁ θ₂ => f (g2Torus θ₁ θ₂) - h (g2Torus θ₁ θ₂))‖
      ≤ ‖∫ g : CompactG2, (f g - h g) ∂g2HaarMeasure‖ + ‖g2WeylIntegral (fun θ₁ θ₂ => f (g2Torus θ₁ θ₂) - h (g2Torus θ₁ θ₂))‖ := norm_sub_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hH_le (norm_g2WeylIntegral_le ((hcont.sub hh_cont).comp continuous_g2Torus) fun θ₁ θ₂ => (happrox (g2Torus θ₁ θ₂)).le)
    _ = ε := add_halves ε

/-- **Haar-Measure Schur Character Orthogonality for Compact `G₂` (class characters).** -/
theorem compactG2_haar_schur_orthogonality (a₁ b₁ a₂ b₂ : ℕ) :
    ∫ g : CompactG2, star (g2ClassChar a₁ b₁ g) * g2ClassChar a₂ b₂ g ∂g2HaarMeasure = if a₁ = a₂ ∧ b₁ = b₂ then (1 : ℂ) else 0 := by
  rw [compactG2_haar_weyl_integration (fun g => star (g2ClassChar a₁ b₁ g) * g2ClassChar a₂ b₂ g)
    ((continuous_star.comp (continuous_g2ClassChar a₁ b₁)).mul (continuous_g2ClassChar a₂ b₂)) (fun g h => by rw [g2ClassChar_conj, g2ClassChar_conj])]
  have hcomm : g2WeylIntegral (fun θ₁ θ₂ => star (g2ClassChar a₁ b₁ (g2Torus θ₁ θ₂)) * g2ClassChar a₂ b₂ (g2Torus θ₁ θ₂)) = g2WeylInner (g2Char a₂ b₂) a₁ b₁ := by
    unfold g2WeylIntegral g2WeylInner; simp_rw [g2ClassChar_torus, mul_comm (star (g2Char a₁ b₁ _ _))]
  rw [hcomm, g2_weyl_character_orthogonality]; by_cases h : a₁ = a₂ ∧ b₁ = b₂
  · rcases h with ⟨rfl, rfl⟩; simp
  · have h' : ¬(a₂ = a₁ ∧ b₂ = b₁) := fun ⟨h1, h2⟩ => h ⟨h1.symm, h2.symm⟩; simp [h, h']

/-- **Haar-Measure Schur Character Orthogonality for Compact `G₂` (irreducible group representations).** -/
theorem compactG2_haar_irrep_char_orthogonality (a₁ b₁ a₂ b₂ : ℕ) :
    ∫ g : CompactG2, star (LinearMap.trace ℂ (g2GroupIrrepSpace a₁ b₁) (g2GroupIrrep a₁ b₁ g)) *
      LinearMap.trace ℂ (g2GroupIrrepSpace a₂ b₂) (g2GroupIrrep a₂ b₂ g) ∂g2HaarMeasure = if a₁ = a₂ ∧ b₁ = b₂ then (1 : ℂ) else 0 := by
  simp_rw [← g2ClassChar_eq_irrep_char]; exact compactG2_haar_schur_orthogonality a₁ b₁ a₂ b₂

/-- Concrete Haar integral checks on `1`, `7`, `14`, and `27` over `CompactG2`. -/
theorem compactG2_haar_concrete_sanity :
    (∫ _ : CompactG2, (1 : ℂ) ∂g2HaarMeasure = 1) ∧
    (∫ g : CompactG2, g2FundChar g ∂g2HaarMeasure = 0) ∧ (∫ g : CompactG2, ((‖g2FundChar g‖ ^ 2 : ℝ) : ℂ) ∂g2HaarMeasure = 1) ∧
    (∫ g : CompactG2, g2AdjChar g ∂g2HaarMeasure = 0) ∧ (∫ g : CompactG2, ((‖g2AdjChar g‖ ^ 2 : ℝ) : ℂ) ∂g2HaarMeasure = 1) ∧
    (∫ g : CompactG2, g2Sym0Char g ∂g2HaarMeasure = 0) ∧ (∫ g : CompactG2, ((‖g2Sym0Char g‖ ^ 2 : ℝ) : ℂ) ∂g2HaarMeasure = 1) := by
  have hnorm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
  refine ⟨by rw [integral_const, probReal_univ, one_smul],
    by simpa [(g2ClassChar_low _).2.1] using g2_haar_integral_classChar 1 0,
    by simp_rw [hnorm_sq, fun g => ((g2ClassChar_low g).2.1).symm]; simpa using compactG2_haar_schur_orthogonality 1 0 1 0,
    by simpa [(g2ClassChar_low _).2.2.1] using g2_haar_integral_classChar 0 1,
    by simp_rw [hnorm_sq, fun g => ((g2ClassChar_low g).2.2.1).symm]; simpa using compactG2_haar_schur_orthogonality 0 1 0 1,
    by simpa [(g2ClassChar_low _).2.2.2] using g2_haar_integral_classChar 2 0,
    by simp_rw [hnorm_sq, fun g => ((g2ClassChar_low g).2.2.2).symm]; simpa using compactG2_haar_schur_orthogonality 2 0 2 0⟩

/-- **Master Theorem for Compact Exceptional `G₂`:** bundles maximal-torus conjugacy, concrete
12-element Weyl group realization inside `N_{G₂}(T²)`, concrete continuous matrix representations
`1`, `7`, `14`, and `27`, Haar-measure Weyl integration, and Haar-measure Schur character orthogonality. -/
theorem compact_g2_haar_weyl_integration_master :
    (∀ g : CompactG2, ∃ h : CompactG2, ∃ θ₁ θ₂ : ℝ, h⁻¹ * g * h = g2Torus θ₁ θ₂) ∧
    (∀ (w : WeylG2) (θ₁ θ₂ : ℝ), g2WeylConj w * g2Torus θ₁ θ₂ * (g2WeylConj w)⁻¹ = g2Torus (weylG2TorusAct1 w θ₁ θ₂) (weylG2TorusAct2 w θ₁ θ₂)) ∧
    (∀ (f : CompactG2 → ℂ), (∀ g h, f (h * g * h⁻¹) = f g) → ∀ (w : WeylG2) (θ₁ θ₂ : ℝ), f (g2Torus (weylG2TorusAct1 w θ₁ θ₂) (weylG2TorusAct2 w θ₁ θ₂)) = f (g2Torus θ₁ θ₂)) ∧
    (Module.finrank ℂ ℂ = 1 ∧ Module.finrank ℂ (Fin 7 → ℂ) = 7 ∧ Module.finrank ℂ G2AdjSpace = 14 ∧ Module.finrank ℂ g2Sym0Space = 27) ∧
    (∀ θ₁ θ₂ : ℝ, LinearMap.trace ℂ ℂ (g2TrivGroupRep (g2Torus θ₁ θ₂)) = g2Char 0 0 θ₁ θ₂ ∧
      LinearMap.trace ℂ (Fin 7 → ℂ) (g2FundGroupRep (g2Torus θ₁ θ₂)) = g2Char 1 0 θ₁ θ₂ ∧
      LinearMap.trace ℂ G2AdjSpace (g2AdjGroupRep (g2Torus θ₁ θ₂)) = g2Char 0 1 θ₁ θ₂ ∧
      LinearMap.trace ℂ g2Sym0Space (g2Sym0GroupRep (g2Torus θ₁ θ₂)) = g2Char 2 0 θ₁ θ₂) ∧
    (∀ μ : Measure CompactG2, [Measure.IsHaarMeasure μ] → [IsProbabilityMeasure μ] → μ = g2HaarMeasure) ∧
    (∀ (f : CompactG2 → ℂ), Continuous f → (∀ g h, f (h * g * h⁻¹) = f g) →
      ∫ g : CompactG2, f g ∂g2HaarMeasure = g2WeylIntegral (fun θ₁ θ₂ => f (g2Torus θ₁ θ₂))) ∧
    (∀ a₁ b₁ a₂ b₂ : ℕ, ∫ g : CompactG2, star (g2ClassChar a₁ b₁ g) * g2ClassChar a₂ b₂ g ∂g2HaarMeasure = if a₁ = a₂ ∧ b₁ = b₂ then (1 : ℂ) else 0) ∧
    (∀ a₁ b₁ a₂ b₂ : ℕ, ∫ g : CompactG2, star (LinearMap.trace ℂ (g2GroupIrrepSpace a₁ b₁) (g2GroupIrrep a₁ b₁ g)) *
      LinearMap.trace ℂ (g2GroupIrrepSpace a₂ b₂) (g2GroupIrrep a₂ b₂ g) ∂g2HaarMeasure = if a₁ = a₂ ∧ b₁ = b₂ then (1 : ℂ) else 0) :=
  ⟨g2_exists_inv_conj_torus, g2WeylConj_conj_torus, g2_class_function_weyl_invariant,
   ⟨g2TrivGroupRep_props.1, g2FundGroupRep_props.1, g2AdjGroupRep_props.1, g2Sym0GroupRep_props.1⟩,
   fun θ₁ θ₂ => ⟨g2TrivGroupRep_props.2.2.2 θ₁ θ₂, g2FundGroupRep_props.2.2.2 θ₁ θ₂, g2AdjGroupRep_props.2.2.2 θ₁ θ₂, g2Sym0GroupRep_props.2.2.2 θ₁ θ₂⟩,
   fun μ _ _ => g2HaarMeasure_unique μ, compactG2_haar_weyl_integration, compactG2_haar_schur_orthogonality, compactG2_haar_irrep_char_orthogonality⟩

end
end EverythingIsALie.CompactLie.G2Haar
