/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1Deconfinement.GinibreU1
import SymmetryPhysics.LatticeGauge.U1Deconfinement.InteriorRectLoop

/-!
# Plaquette-Subset Monotonicity, `S¹` Villain Semigroup & Torus Approximate Identity

Core analytic and correlation-inequality ingredients for volume and coupling monotonicity of 4D
compact `U(1)` Villain lattice gauge theory on any free-boundary box `Λ_L`:

1. **Plaquette-Subset Monotonicity** (`boxVillainSubsetExpectRe_mono`):
   For any `P₁ ⊆ P₂ ⊆ C²(Λ_L)`, `β > 0`, `q : ℤ`, and `J`, turning on additional Villain
   plaquettes monotonically increases `Re⟨W_{q, J}⟩`.
2. **Exact `S¹` Villain Heat-Kernel Convolution Semigroup** (`integral_villainWeightU1_mul_shift`):
   For `0 < β₁ < β₂` and `γ = β₁ β₂ / (β₂ - β₁)`,
   `∫ ψ, V_{β₂}(φ - ψ) V_γ(ψ) dψ = √(β₁ / (2π β₂ γ)) * V_{β₁}(φ)`.
3. **Torus Approximate Identity** (`tendsto_approxId_u1Torus`):
   For every continuous `F : U1Torus ι → ℝ`, the normalized expectation against `∏_i (1 + cos ψ_i)^N`
   converges to `F 0` as `N → ∞`.
-/

namespace SymmetryPhysics.LatticeGauge.U1Deconfinement

open scoped Real ENNReal BigOperators
open MeasureTheory Filter
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain SymmetryPhysics.LatticeGauge.U1Coulomb

noncomputable section

/-! ### 1. Linear `U(1)` Homomorphisms & Plaquette-Subset Monotonicity -/

section SubsetMonotonicity

/-- Continuous additive homomorphism `θ ↦ ∑_i k_i • θ_i` on `U1Torus ι`. -/
def linearU1Hom {ι : Type*} [Fintype ι] (k : ι → ℤ) : U1Torus ι →+ U1 where
  toFun θ := ∑ i : ι, k i • θ i
  map_zero' := by simp
  map_add' u v := by simp [Finset.sum_add_distrib]

@[fun_prop] lemma continuous_linearU1Hom {ι : Type*} [Fintype ι] (k : ι → ℤ) :
    Continuous (linearU1Hom k) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).zsmul (k i)

/-- Signed incidence coefficient `plaqInc L p e ∈ {-1, 0, 1}` of edge `e` in plaquette `p`. -/
def plaqInc (L : Fin 4 → ℕ) (p : BoxCell L 2) (e : BoxCell L 1) : ℤ :=
  ∑ μ : Fin 4, if h : μ ∈ p.1.1.1 then
    orientSign μ p.1.1.1 * ((if boxFacePlus p μ h = e then 1 else 0) - (if boxFaceMinus p μ h = e then 1 else 0))
  else 0

lemma boxPlaqAngle_eq_linearU1Hom (L : Fin 4 → ℕ) (p : BoxCell L 2) (A : BoxConfig4D L) :
    boxPlaqAngle L A p = linearU1Hom (plaqInc L p) A := by
  classical
  unfold boxPlaqAngle linearU1Hom plaqInc
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  by_cases h : μ ∈ p.1.1.1
  · simp only [dif_pos h, mul_zsmul, ← Finset.smul_sum]
    congr 1
    rw [show (∑ x : BoxCell L 1, ((if boxFacePlus p μ h = x then (1 : ℤ) else 0) -
        (if boxFaceMinus p μ h = x then (1 : ℤ) else 0)) • A x) =
        (∑ x : BoxCell L 1, if boxFacePlus p μ h = x then A x else 0) -
        (∑ x : BoxCell L 1, if boxFaceMinus p μ h = x then A x else 0) by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h1 : boxFacePlus p μ h = x <;> by_cases h2 : boxFaceMinus p μ h = x <;>
        simp [h1, h2]]
    simp
  · simp [dif_neg h]

/-- Villain Boltzmann weight restricted to a subset `P` of plaquettes on `Λ_L`. -/
def boxVillainSubsetWeight (L : Fin 4 → ℕ) (P : Finset (BoxCell L 2)) (β : ℝ) (A : BoxConfig4D L) : ℝ :=
  ∏ p ∈ P, villainWeightU1 β (boxPlaqAngle L A p)

/-- Partition function restricted to plaquette subset `P`. -/
def boxVillainSubsetZ (L : Fin 4 → ℕ) (P : Finset (BoxCell L 2)) (β : ℝ) : ℝ :=
  ∫ A : BoxConfig4D L, boxVillainSubsetWeight L P β A ∂(μBox4D L)

/-- Real Wilson-loop expectation on `Λ_L` with plaquette subset `P`. -/
def boxVillainSubsetExpectRe (L : Fin 4 → ℕ) (P : Finset (BoxCell L 2)) (β : ℝ)
    (q : ℤ) (J : BCochain ℤ L 1) : ℝ :=
  (∫ A : BoxConfig4D L, u1TorusCos (fun e => q * J e) A * boxVillainSubsetWeight L P β A ∂(μBox4D L)) /
    boxVillainSubsetZ L P β

lemma boxVillainSubsetWeight_pos (L : Fin 4 → ℕ) (P : Finset (BoxCell L 2)) {β : ℝ} (hβ : 0 < β)
    (A : BoxConfig4D L) : 0 < boxVillainSubsetWeight L P β A :=
  Finset.prod_pos fun _ _ => villainWeightU1_pos hβ _

lemma continuous_boxVillainSubsetWeight (L : Fin 4 → ℕ) (P : Finset (BoxCell L 2)) {β : ℝ} (hβ : 0 < β) :
    Continuous (boxVillainSubsetWeight L P β) :=
  continuous_finsetProd P fun p _ => (continuous_villainWeightU1 hβ).comp (continuous_boxPlaqAngle L p)

lemma boxVillainSubsetZ_pos (L : Fin 4 → ℕ) (P : Finset (BoxCell L 2)) {β : ℝ} (hβ : 0 < β) :
    0 < boxVillainSubsetZ L P β := by
  have hCont := continuous_boxVillainSubsetWeight L P hβ
  obtain ⟨A₀, _, hMin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hCont.continuousOn
  have hPos0 : 0 < boxVillainSubsetWeight L P β A₀ := boxVillainSubsetWeight_pos L P hβ A₀
  have hLe : boxVillainSubsetWeight L P β A₀ ≤ boxVillainSubsetZ L P β := by
    have hConst : boxVillainSubsetWeight L P β A₀ = ∫ _A : BoxConfig4D L, boxVillainSubsetWeight L P β A₀ ∂(μBox4D L) := by
      simp
    rw [hConst]
    exact integral_mono (integrable_const _)
      (hCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      fun A => hMin (Set.mem_univ A)
  exact lt_of_lt_of_le hPos0 hLe

lemma boxVillainSubsetExpectRe_univ (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β)
    (q : ℤ) (J : BCochain ℤ L 1) :
    boxVillainSubsetExpectRe L Finset.univ β q J = (boxVillainWilsonExpect L β q J).re := by
  have hContW : Continuous (boxVillainWeight L β) :=
    continuous_boxVillainSubsetWeight L Finset.univ hβ
  have hIntC : Integrable (fun A : BoxConfig4D L => boxWilsonLoop L q J A * (boxVillainWeight L β A : ℂ)) (μBox4D L) :=
    ((continuous_boxWilsonLoop L q J).mul (Complex.continuous_ofReal.comp hContW)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hReNum : (∫ A : BoxConfig4D L, boxWilsonLoop L q J A * (boxVillainWeight L β A : ℂ) ∂(μBox4D L)).re =
      ∫ A : BoxConfig4D L, u1TorusCos (fun e => q * J e) A * boxVillainWeight L β A ∂(μBox4D L) := by
    have h := (Complex.reCLM.integral_comp_comm hIntC).symm
    refine h.trans (integral_congr_ae (Filter.Eventually.of_forall fun A => ?_))
    change (boxWilsonLoop L q J A * (boxVillainWeight L β A : ℂ)).re = _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]; rfl
  unfold boxVillainSubsetExpectRe boxVillainWilsonExpect boxVillainSubsetZ boxVillainSubsetWeight
  rw [Complex.div_ofReal_re, hReNum]; rfl

/-- **Plaquette-Subset Monotonicity via Ginibre `G₂`:** For every `β > 0`, `q : ℤ`, `J`, and
`P₁ ⊆ P₂ ⊆ C²(Λ_L)`, `boxVillainSubsetExpectRe L P₁ β q J ≤ boxVillainSubsetExpectRe L P₂ β q J`. -/
theorem boxVillainSubsetExpectRe_mono (L : Fin 4 → ℕ) {P₁ P₂ : Finset (BoxCell L 2)}
    (hSub : P₁ ⊆ P₂) {β : ℝ} (hβ : 0 < β) (q : ℤ) (J : BCochain ℤ L 1) :
    boxVillainSubsetExpectRe L P₁ β q J ≤ boxVillainSubsetExpectRe L P₂ β q J := by
  classical
  have hW : IsGinibreWeight (boxVillainSubsetWeight L P₁ β) := by
    refine isGinibreWeight_finset_prod P₁ (fun p A => villainWeightU1 β (boxPlaqAngle L A p)) fun p _ => ?_
    simpa only [boxPlaqAngle_eq_linearU1Hom] using
      isGinibreWeight_villainWeightU1_comp hβ (linearU1Hom (plaqInc L p)) (continuous_linearU1Hom _)
  have hG : IsPosCos (boxVillainSubsetWeight L (P₂ \ P₁) β) := by
    refine isPosCos_finset_prod (P₂ \ P₁) (fun p A => villainWeightU1 β (boxPlaqAngle L A p)) fun p _ => ?_
    simpa only [boxPlaqAngle_eq_linearU1Hom, linearU1Hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] using
      isPosCos_villainWeightU1_linear hβ (plaqInc L p)
  have hProd : ∀ A : BoxConfig4D L,
      boxVillainSubsetWeight L (P₂ \ P₁) β A * boxVillainSubsetWeight L P₁ β A =
        boxVillainSubsetWeight L P₂ β A := fun A => by
    unfold boxVillainSubsetWeight
    rw [← Finset.prod_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hSub]
  have hG2 := ginibre_G2_posCos hW (isPosCos_u1TorusCos (fun e => q * J e)) hG
  have hEq1 : (∫ A : BoxConfig4D L, boxVillainSubsetWeight L (P₂ \ P₁) β A * boxVillainSubsetWeight L P₁ β A ∂(μBox4D L)) =
      boxVillainSubsetZ L P₂ β := integral_congr_ae (Filter.Eventually.of_forall hProd)
  have hEq2 : (∫ A : BoxConfig4D L, u1TorusCos (fun e => q * J e) A * boxVillainSubsetWeight L (P₂ \ P₁) β A *
        boxVillainSubsetWeight L P₁ β A ∂(μBox4D L)) =
      ∫ A : BoxConfig4D L, u1TorusCos (fun e => q * J e) A * boxVillainSubsetWeight L P₂ β A ∂(μBox4D L) :=
    integral_congr_ae (Filter.Eventually.of_forall fun A => by dsimp only; rw [mul_assoc, hProd A])
  change (∫ A, u1TorusCos (fun e => q * J e) A * boxVillainSubsetWeight L P₁ β A ∂(μBox4D L)) *
      (∫ A, boxVillainSubsetWeight L (P₂ \ P₁) β A * boxVillainSubsetWeight L P₁ β A ∂(μBox4D L)) ≤
    (∫ A, boxVillainSubsetWeight L P₁ β A ∂(μBox4D L)) *
      (∫ A, u1TorusCos (fun e => q * J e) A * boxVillainSubsetWeight L (P₂ \ P₁) β A *
        boxVillainSubsetWeight L P₁ β A ∂(μBox4D L)) at hG2
  rw [hEq1, hEq2] at hG2
  change _ * boxVillainSubsetZ L P₂ β ≤ boxVillainSubsetZ L P₁ β * _ at hG2
  unfold boxVillainSubsetExpectRe
  rw [div_le_div_iff₀ (boxVillainSubsetZ_pos L P₁ hβ) (boxVillainSubsetZ_pos L P₂ hβ)]
  linarith

end SubsetMonotonicity

/-! ### 2. Exact `S¹` Villain Convolution Semigroup & Torus Approximate Identity -/

section SemigroupAndApproxId

private lemma villainWeightU1_mul_shift_fourier {β₂ γ : ℝ} (hβ₂ : 0 < β₂) (hγ : 0 < γ) (φ ψ : U1) :
    ((villainWeightU1 β₂ (φ - ψ) * villainWeightU1 γ ψ : ℝ) : ℂ) =
      ((Real.sqrt (1 / (2 * Real.pi * β₂)) * Real.sqrt (1 / (2 * Real.pi * γ)) : ℝ) : ℂ) *
        ∑' p : ℤ × ℤ,
          ((Real.exp (-((p.1 : ℝ) ^ 2 / (2 * β₂))) * Real.exp (-((p.2 : ℝ) ^ 2 / (2 * γ))) : ℝ) : ℂ) *
            (u1Char p.1 φ * u1Char (p.2 - p.1) ψ) := by
  have hS2 := summable_exp_neg_sq_div hβ₂
  have hSg := summable_exp_neg_sq_div hγ
  have hSP := summable_prod_nonneg hS2 hSg (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have hA : Summable (fun m : ℤ => (Real.exp (-((m : ℝ) ^ 2 / (2 * β₂))) : ℂ) * u1Char m (φ - ψ)) :=
    Summable.of_norm_bounded hS2 fun m => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_u1Char, mul_one]
  have hB : Summable (fun n : ℤ => (Real.exp (-((n : ℝ) ^ 2 / (2 * γ))) : ℂ) * u1Char n ψ) :=
    Summable.of_norm_bounded hSg fun n => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_u1Char, mul_one]
  have hAB : Summable (fun p : ℤ × ℤ =>
      ((Real.exp (-((p.1 : ℝ) ^ 2 / (2 * β₂))) : ℂ) * u1Char p.1 (φ - ψ)) *
      ((Real.exp (-((p.2 : ℝ) ^ 2 / (2 * γ))) : ℂ) * u1Char p.2 ψ)) :=
    Summable.of_norm_bounded hSP fun p => by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
        norm_u1Char, norm_u1Char, mul_one, mul_one]
  rw [Complex.ofReal_mul, villainWeightU1_poisson_expansion hβ₂, villainWeightU1_poisson_expansion hγ]
  calc ((Real.sqrt (1 / (2 * Real.pi * β₂)) : ℂ) *
          ∑' m : ℤ, (Real.exp (-((m : ℝ) ^ 2 / (2 * β₂))) : ℂ) * u1Char m (φ - ψ)) *
        ((Real.sqrt (1 / (2 * Real.pi * γ)) : ℂ) *
          ∑' n : ℤ, (Real.exp (-((n : ℝ) ^ 2 / (2 * γ))) : ℂ) * u1Char n ψ)
      = ((Real.sqrt (1 / (2 * Real.pi * β₂)) * Real.sqrt (1 / (2 * Real.pi * γ)) : ℝ) : ℂ) *
          ((∑' m : ℤ, (Real.exp (-((m : ℝ) ^ 2 / (2 * β₂))) : ℂ) * u1Char m (φ - ψ)) *
            (∑' n : ℤ, (Real.exp (-((n : ℝ) ^ 2 / (2 * γ))) : ℂ) * u1Char n ψ)) := by push_cast; ring
    _ = ((Real.sqrt (1 / (2 * Real.pi * β₂)) * Real.sqrt (1 / (2 * Real.pi * γ)) : ℝ) : ℂ) *
          ∑' p : ℤ × ℤ,
            ((Real.exp (-((p.1 : ℝ) ^ 2 / (2 * β₂))) * Real.exp (-((p.2 : ℝ) ^ 2 / (2 * γ))) : ℝ) : ℂ) *
              (u1Char p.1 φ * u1Char (p.2 - p.1) ψ) := by
        rw [hA.tsum_mul_tsum hB hAB]; congr 1; refine tsum_congr fun ⟨m, n⟩ => ?_
        dsimp only
        rw [u1Char_sub, show u1Char (n - m) ψ = u1Char (-m) ψ * u1Char n ψ by
          rw [← u1Char_add_charge]; congr 1; ring]
        push_cast; ring

/-- **Exact `S¹` Villain Heat-Kernel Convolution Semigroup:**
For `0 < β₁ < β₂` and `γ = β₁ β₂ / (β₂ - β₁)`,
`∫ ψ, V_{β₂}(φ - ψ) V_γ(ψ) dψ = √(β₁ / (2π β₂ γ)) * V_{β₁}(φ)`. -/
theorem integral_villainWeightU1_mul_shift {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hLt : β₁ < β₂) (φ : U1) :
    let γ : ℝ := β₁ * β₂ / (β₂ - β₁)
    ∫ ψ : U1, villainWeightU1 β₂ (φ - ψ) * villainWeightU1 γ ψ ∂u1HaarMeasure =
      Real.sqrt (β₁ / (2 * Real.pi * β₂ * γ)) * villainWeightU1 β₁ φ := by
  intro γ
  have hβ₂ : 0 < β₂ := lt_trans hβ₁ hLt
  have hγ : 0 < γ := div_pos (mul_pos hβ₁ hβ₂) (sub_pos.mpr hLt)
  have hInv : 1 / (2 * β₂) + 1 / (2 * γ) = 1 / (2 * β₁) := by
    have hSub : β₂ - β₁ ≠ 0 := (sub_pos.mpr hLt).ne'
    dsimp only [γ]; field_simp [hβ₁.ne', hβ₂.ne', hSub]; ring
  have hExpEq : ∀ m : ℤ, -((m : ℝ) ^ 2 / (2 * β₂)) + -((m : ℝ) ^ 2 / (2 * γ)) = -((m : ℝ) ^ 2 / (2 * β₁)) :=
    fun m => by
      calc -((m : ℝ) ^ 2 / (2 * β₂)) + -((m : ℝ) ^ 2 / (2 * γ))
          = -((m : ℝ) ^ 2) * (1 / (2 * β₂) + 1 / (2 * γ)) := by ring
        _ = -((m : ℝ) ^ 2) * (1 / (2 * β₁)) := by rw [hInv]
        _ = -((m : ℝ) ^ 2 / (2 * β₁)) := by ring
  apply Complex.ofReal_injective
  have hLift : ((∫ ψ : U1, villainWeightU1 β₂ (φ - ψ) * villainWeightU1 γ ψ ∂u1HaarMeasure : ℝ) : ℂ) =
      ∫ ψ : U1, ((villainWeightU1 β₂ (φ - ψ) * villainWeightU1 γ ψ : ℝ) : ℂ) ∂u1HaarMeasure :=
    integral_ofReal.symm
  rw [hLift]
  have hSP := summable_prod_nonneg (summable_exp_neg_sq_div hβ₂) (summable_exp_neg_sq_div hγ)
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  let c : ℂ := ((Real.sqrt (1 / (2 * Real.pi * β₂)) * Real.sqrt (1 / (2 * Real.pi * γ)) : ℝ) : ℂ)
  let f : ℤ × ℤ → U1 → ℂ := fun p ψ =>
    ((Real.exp (-((p.1 : ℝ) ^ 2 / (2 * β₂))) * Real.exp (-((p.2 : ℝ) ^ 2 / (2 * γ))) : ℝ) : ℂ) *
      (u1Char p.1 φ * u1Char (p.2 - p.1) ψ)
  have hRwPt : (∫ ψ : U1, ((villainWeightU1 β₂ (φ - ψ) * villainWeightU1 γ ψ : ℝ) : ℂ) ∂u1HaarMeasure) =
      c * ∫ ψ : U1, ∑' p : ℤ × ℤ, f p ψ ∂u1HaarMeasure := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ψ =>
      villainWeightU1_mul_shift_fourier hβ₂ hγ φ ψ)
  have hMeasF : ∀ p : ℤ × ℤ, AEStronglyMeasurable (f p) u1HaarMeasure := fun p =>
    (continuous_const.mul (continuous_const.mul (continuous_u1Char (p.2 - p.1)))).aestronglyMeasurable
  have hLIntNeTop : (∑' p : ℤ × ℤ, ∫⁻ ψ : U1, ‖f p ψ‖ₑ ∂u1HaarMeasure) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (∑' p : ℤ × ℤ,
      Real.exp (-((p.1 : ℝ) ^ 2 / (2 * β₂))) * Real.exp (-((p.2 : ℝ) ^ 2 / (2 * γ)))))
      ENNReal.ofReal_ne_top ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun p => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hSP]
    refine ENNReal.tsum_le_tsum fun p => ?_
    have hEq : ∫⁻ ψ : U1, ‖f p ψ‖ₑ ∂u1HaarMeasure =
        ∫⁻ _ψ : U1, ENNReal.ofReal (Real.exp (-((p.1 : ℝ) ^ 2 / (2 * β₂))) * Real.exp (-((p.2 : ℝ) ^ 2 / (2 * γ)))) ∂u1HaarMeasure :=
      lintegral_congr fun ψ => by
        dsimp only [f]
        rw [← ofReal_norm, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
          norm_u1Char, norm_u1Char, mul_one, mul_one]
    rw [hEq]; simp
  have hSwap : (∫ ψ : U1, ∑' p : ℤ × ℤ, f p ψ ∂u1HaarMeasure) = ∑' p : ℤ × ℤ, ∫ ψ : U1, f p ψ ∂u1HaarMeasure :=
    integral_tsum hMeasF hLIntNeTop
  have hIntTerm : ∀ p : ℤ × ℤ, ∫ ψ : U1, f p ψ ∂u1HaarMeasure =
      if p.2 = p.1 then (Real.exp (-((p.1 : ℝ) ^ 2 / (2 * β₁))) : ℂ) * u1Char p.1 φ else 0 := fun ⟨m, n⟩ => by
    dsimp only [f]
    simp_rw [← mul_assoc]; rw [integral_const_mul, integral_u1Char]
    by_cases hmn : n = m
    · subst hmn; simp only [sub_self, ↓reduceIte, mul_one]
      rw [← Real.exp_add, hExpEq n]
    · simp [hmn, sub_ne_zero.mpr hmn]
  have hSumDiag : Summable (fun p : ℤ × ℤ =>
      if p.2 = p.1 then (Real.exp (-((p.1 : ℝ) ^ 2 / (2 * β₁))) : ℂ) * u1Char p.1 φ else 0) :=
    Summable.of_norm_bounded hSP fun ⟨m, n⟩ => by
      dsimp only
      by_cases hmn : n = m
      · subst hmn
        rw [if_pos rfl, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          norm_u1Char, mul_one, ← Real.exp_add, hExpEq n]
      · rw [if_neg hmn, norm_zero]; positivity
  have hDiag : (∑' p : ℤ × ℤ, ∫ ψ : U1, f p ψ ∂u1HaarMeasure) =
      ∑' m : ℤ, (Real.exp (-((m : ℝ) ^ 2 / (2 * β₁))) : ℂ) * u1Char m φ := by
    simp_rw [hIntTerm]
    rw [hSumDiag.tsum_prod' (fun b => by simpa using (hasSum_ite_eq b _).summable)]
    refine tsum_congr fun m => by simp only [tsum_ite_eq]
  have hScalR : Real.sqrt (1 / (2 * Real.pi * β₂)) * Real.sqrt (1 / (2 * Real.pi * γ)) =
      Real.sqrt (β₁ / (2 * Real.pi * β₂ * γ)) * Real.sqrt (1 / (2 * Real.pi * β₁)) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1
    have hEq1 : β₁ / (2 * Real.pi * β₂ * γ) * (1 / (2 * Real.pi * β₁)) =
        β₁ / (β₁ * (4 * Real.pi ^ 2 * β₂ * γ)) := by ring
    have hEq2 : 1 / (2 * Real.pi * β₂) * (1 / (2 * Real.pi * γ)) =
        1 / (4 * Real.pi ^ 2 * β₂ * γ) := by ring
    rw [hEq1, hEq2]
    exact (show β₁ / (β₁ * (4 * Real.pi ^ 2 * β₂ * γ)) = 1 / (4 * Real.pi ^ 2 * β₂ * γ) by
      rw [div_mul_eq_div_div, div_self hβ₁.ne']).symm
  rw [hRwPt, hSwap, hDiag, Complex.ofReal_mul, villainWeightU1_poisson_expansion hβ₁ φ, ← mul_assoc]
  congr 1
  dsimp only [c]
  rw [← Complex.ofReal_mul, hScalR]

lemma u1Cos_eq_one_iff (u : U1) : u1Cos u = 1 ↔ u = 0 := by
  induction u using QuotientAddGroup.induction_on with | H φ =>
  rw [u1Cos_coe, Real.cos_eq_one_iff, QuotientAddGroup.eq_zero_iff]
  exact ⟨fun ⟨k, hk⟩ => ⟨k, by dsimp only; rw [zsmul_eq_mul, hk]⟩,
    fun ⟨k, hk⟩ => ⟨k, by dsimp only at hk; rw [← hk, zsmul_eq_mul]⟩⟩

/-- One-dimensional approximate identity kernel `(1 + cos u)^N` on `U1`. -/
def approxKernel1 (N : ℕ) (u : U1) : ℝ := (1 + u1Cos u) ^ N
lemma approxKernel1_nonneg (N : ℕ) (u : U1) : 0 ≤ approxKernel1 N u :=
  pow_nonneg (by linarith [(abs_le.mp (abs_u1Cos_le_one u)).1]) N
@[fun_prop] lemma continuous_approxKernel1 (N : ℕ) : Continuous (approxKernel1 N) :=
  (continuous_const.add continuous_u1Cos).pow N

lemma integral_approxKernel1_pos (N : ℕ) : 0 < ∫ u : U1, approxKernel1 N u ∂u1HaarMeasure := by
  let U : Set U1 := { u : U1 | 0 < u1Cos u }
  have hOpen : IsOpen U := isOpen_lt continuous_const continuous_u1Cos
  have hMeasPos : 0 < (u1HaarMeasure U).toReal :=
    ENNReal.toReal_pos (hOpen.measure_pos u1HaarMeasure ⟨0, by simp [U, u1Cos_zero]⟩).ne' (measure_ne_top _ _)
  have hLe := integral_mono ((integrable_const (μ := u1HaarMeasure) (1 : ℝ)).indicator hOpen.measurableSet)
    ((continuous_approxKernel1 N).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    fun u => by
      by_cases hu : u ∈ U
      · rw [Set.indicator_of_mem hu]; exact one_le_pow₀ (by have : 0 < u1Cos u := hu; linarith)
      · rw [Set.indicator_of_notMem hu]; exact approxKernel1_nonneg N u
  rw [integral_indicator_const (1 : ℝ) hOpen.measurableSet, smul_eq_mul, mul_one, Measure.real_def] at hLe
  exact lt_of_lt_of_le hMeasPos hLe

/-- Uniform exponential decay of `(1 + cos u)^N / ∫ (1 + cos)^N` away from `u = 0`. -/
lemma approxKernel1_ratio_tendsto_zero {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ C r : ℝ, 0 ≤ C ∧ 0 ≤ r ∧ r < 1 ∧
      ∀ (N : ℕ) (u : U1), u1Cos u ≤ 1 - 2 * η →
        approxKernel1 N u / (∫ v : U1, approxKernel1 N v ∂u1HaarMeasure) ≤ C * r ^ N := by
  let U : Set U1 := { v : U1 | 1 - η < u1Cos v }
  have hOpen : IsOpen U := isOpen_lt continuous_const continuous_u1Cos
  have hMeasPos : 0 < (u1HaarMeasure U).toReal :=
    ENNReal.toReal_pos (hOpen.measure_pos u1HaarMeasure ⟨0, by simp [U, u1Cos_zero]; linarith⟩).ne' (measure_ne_top _ _)
  refine ⟨(u1HaarMeasure U).toReal⁻¹, max 0 ((2 - 2 * η) / (2 - η)), by positivity, le_max_left _ _,
    max_lt zero_lt_one (by rw [div_lt_one (by linarith)]; linarith), fun N u hu => ?_⟩
  have hZge : (u1HaarMeasure U).toReal * (2 - η) ^ N ≤ ∫ v : U1, approxKernel1 N v ∂u1HaarMeasure := by
    have hLe := integral_mono ((integrable_const (μ := u1HaarMeasure) ((2 - η) ^ N)).indicator hOpen.measurableSet)
      ((continuous_approxKernel1 N).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      fun v => by
        by_cases hv : v ∈ U
        · rw [Set.indicator_of_mem hv]; exact pow_le_pow_left₀ (by linarith) (by have : 1 - η < u1Cos v := hv; linarith) N
        · rw [Set.indicator_of_notMem hv]; exact approxKernel1_nonneg N v
    rwa [integral_indicator_const _ hOpen.measurableSet, smul_eq_mul, Measure.real_def] at hLe
  have hNumLe : approxKernel1 N u ≤ (max 0 (2 - 2 * η)) ^ N :=
    pow_le_pow_left₀ (by linarith [(abs_le.mp (abs_u1Cos_le_one u)).1]) (le_trans (by linarith) (le_max_right _ _)) N
  have hDenPos : 0 < (u1HaarMeasure U).toReal * (2 - η) ^ N := mul_pos hMeasPos (pow_pos (by linarith) N)
  calc approxKernel1 N u / (∫ v : U1, approxKernel1 N v ∂u1HaarMeasure)
      ≤ (max 0 (2 - 2 * η)) ^ N / ((u1HaarMeasure U).toReal * (2 - η) ^ N) :=
        div_le_div₀ (pow_nonneg (le_max_left _ _) N) hNumLe hDenPos hZge
    _ = (u1HaarMeasure U).toReal⁻¹ * (max 0 (2 - 2 * η) / (2 - η)) ^ N := by
        rw [div_pow]; field_simp [hMeasPos.ne', (pow_pos (by linarith : 0 < 2 - η) N).ne']
    _ = (u1HaarMeasure U).toReal⁻¹ * (max 0 ((2 - 2 * η) / (2 - η))) ^ N := by
        congr 2
        rcases le_total (2 - 2 * η) 0 with h | h
        · rw [max_eq_left h, zero_div, max_eq_left (div_nonpos_of_nonpos_of_nonneg h (by linarith))]
        · rw [max_eq_right h, max_eq_right (div_nonneg h (by linarith))]

/-- **Multi-Dimensional Torus Approximate Identity** for `∏_i (1 + cos ψ_i)^N` on `U1Torus ι`. -/
theorem tendsto_approxId_u1Torus {ι : Type*} [Fintype ι] (F : U1Torus ι → ℝ) (hF : Continuous F) :
    Tendsto (fun N : ℕ =>
      (∫ ψ : U1Torus ι, F ψ * (∏ i : ι, approxKernel1 N (ψ i)) ∂(μU1Torus ι)) /
        (∫ ψ : U1Torus ι, (∏ i : ι, approxKernel1 N (ψ i)) ∂(μU1Torus ι)))
      atTop (nhds (F 0)) := by
  classical
  have hDenEq : ∀ N : ℕ, (∫ ψ : U1Torus ι, (∏ i : ι, approxKernel1 N (ψ i)) ∂(μU1Torus ι)) =
      (∫ u : U1, approxKernel1 N u ∂u1HaarMeasure) ^ Fintype.card ι := fun N => by
    unfold μU1Torus; rw [integral_fintype_prod_eq_prod]; simp
  have hDenPos : ∀ N : ℕ, 0 < ∫ ψ : U1Torus ι, (∏ i : ι, approxKernel1 N (ψ i)) ∂(μU1Torus ι) := fun N => by
    rw [hDenEq N]; exact pow_pos (integral_approxKernel1_pos N) _
  by_cases hEmpty : IsEmpty ι
  · have hEq : ∀ N : ℕ, (∫ ψ : U1Torus ι, F ψ * (∏ i : ι, approxKernel1 N (ψ i)) ∂(μU1Torus ι)) /
        (∫ ψ : U1Torus ι, (∏ i : ι, approxKernel1 N (ψ i)) ∂(μU1Torus ι)) = F 0 := fun N => by
      have h0 : ∀ ψ : U1Torus ι, ψ = 0 := fun ψ => funext fun i => (hEmpty.false i).elim
      simp_rw [show ∀ ψ : U1Torus ι, F ψ = F 0 from fun ψ => congrArg F (h0 ψ)]
      rw [integral_const_mul, mul_div_cancel_right₀ _ (hDenPos N).ne']
    simp_rw [hEq]; exact tendsto_const_nhds
  · have hCardPos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr (not_isEmpty_iff.mp hEmpty)
    rw [Metric.tendsto_atTop]; intro ε hε
    let V : Set (U1Torus ι) := { ψ : U1Torus ι | |F ψ - F 0| < ε / 2 }
    have hOpenV : IsOpen V := isOpen_lt (continuous_abs.comp (hF.sub continuous_const)) continuous_const
    have h0V : (0 : U1Torus ι) ∈ V := by simp [V]; linarith
    obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (hF.sub continuous_const).continuousOn
    have hMnn : 0 ≤ M := (norm_nonneg _).trans (hM 0 (Set.mem_univ _))
    have hDiffEq : ∀ N : ℕ, (∫ ψ, F ψ * (∏ i, approxKernel1 N (ψ i)) ∂(μU1Torus ι)) /
          (∫ ψ, (∏ i, approxKernel1 N (ψ i)) ∂(μU1Torus ι)) - F 0 =
        (∫ ψ, (F ψ - F 0) * (∏ i, approxKernel1 N (ψ i)) ∂(μU1Torus ι)) /
          (∫ ψ, (∏ i, approxKernel1 N (ψ i)) ∂(μU1Torus ι)) := fun N => by
      have hKCont : Continuous (fun ψ : U1Torus ι => ∏ i, approxKernel1 N (ψ i)) :=
        continuous_finsetProd _ fun i _ => (continuous_approxKernel1 N).comp (continuous_apply i)
      have hIF : Integrable (fun ψ : U1Torus ι => F ψ * (∏ i, approxKernel1 N (ψ i))) (μU1Torus ι) :=
        (hF.mul hKCont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hIC : Integrable (fun ψ : U1Torus ι => (∏ i, approxKernel1 N (ψ i)) * F 0) (μU1Torus ι) :=
        (hKCont.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [div_sub' (hDenPos N).ne', ← integral_mul_const, ← integral_sub hIF hIC]
      congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun ψ => by ring)
    by_cases hVcEmpty : Vᶜ = ∅
    · refine ⟨0, fun N _ => ?_⟩
      have hAll : ∀ ψ : U1Torus ι, |F ψ - F 0| ≤ ε / 2 := fun ψ =>
        le_of_lt (by by_contra hNot; exact Set.eq_empty_iff_forall_notMem.mp hVcEmpty ψ hNot)
      rw [Real.dist_eq, hDiffEq N, abs_div, abs_of_pos (hDenPos N), div_lt_iff₀ (hDenPos N)]
      have hLe : |∫ ψ, (F ψ - F 0) * (∏ i, approxKernel1 N (ψ i)) ∂(μU1Torus ι)| ≤
          (ε / 2) * ∫ ψ, (∏ i, approxKernel1 N (ψ i)) ∂(μU1Torus ι) := by
        calc _ = ‖∫ ψ, (F ψ - F 0) * (∏ i, approxKernel1 N (ψ i)) ∂(μU1Torus ι)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ ψ, ‖(F ψ - F 0) * (∏ i, approxKernel1 N (ψ i))‖ ∂(μU1Torus ι) := norm_integral_le_integral_norm _
          _ ≤ ∫ ψ, (ε / 2) * (∏ i, approxKernel1 N (ψ i)) ∂(μU1Torus ι) := integral_mono
              (((hF.sub continuous_const).mul (continuous_finsetProd _ fun i _ => (continuous_approxKernel1 N).comp (continuous_apply i))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).norm
              ((continuous_const.mul (continuous_finsetProd _ fun i _ => (continuous_approxKernel1 N).comp (continuous_apply i))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              fun ψ => by
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ => approxKernel1_nonneg N (ψ i))]
                exact mul_le_mul_of_nonneg_right (hAll ψ) (Finset.prod_nonneg fun i _ => approxKernel1_nonneg N (ψ i))
          _ = (ε / 2) * ∫ ψ, (∏ i, approxKernel1 N (ψ i)) ∂(μU1Torus ι) := integral_const_mul _ _
      nlinarith [hDenPos N]
    · have hVcNe : Vᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr hVcEmpty
      let Φ : U1Torus ι → ℝ := fun ψ => ∑ i : ι, (1 - u1Cos (ψ i))
      have hContΦ : Continuous Φ := continuous_finsetSum _ fun i _ => continuous_const.sub (continuous_u1Cos.comp (continuous_apply i))
      obtain ⟨ψ₀, hψ₀Vc, hMinΦ⟩ := (hOpenV.isClosed_compl.isCompact).exists_isMinOn hVcNe hContΦ.continuousOn
      have hΦpos : 0 < Φ ψ₀ := by
        have hnn : ∀ i : ι, 0 ≤ 1 - u1Cos (ψ₀ i) := fun i => by linarith [(abs_le.mp (abs_u1Cos_le_one (ψ₀ i))).2]
        refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => hnn i) fun h0 => hψ₀Vc ?_
        have hEq0 : ψ₀ = 0 := funext fun i => (u1Cos_eq_one_iff (ψ₀ i)).mp (by
          have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn j).mp h0.symm i (Finset.mem_univ i); linarith)
        rwa [hEq0]
      let η : ℝ := min (1 / 2) (Φ ψ₀ / (2 * (Fintype.card ι : ℝ)))
      have hη0 : 0 < η := lt_min (by norm_num) (div_pos hΦpos (by positivity))
      have hη1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      obtain ⟨C, r, hCnn, hr0, hr1, hTail⟩ := approxKernel1_ratio_tendsto_zero hη0 hη1
      have hGeom : Tendsto (fun N : ℕ => M * (Fintype.card ι : ℝ) * C * r ^ N) atTop (nhds 0) := by
        simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (M * (Fintype.card ι : ℝ) * C)
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hGeom (ε / 2) (by linarith)
      refine ⟨N₀, fun N hN => ?_⟩
      have hBoundN : M * (Fintype.card ι : ℝ) * C * r ^ N < ε / 2 := by
        have h := hN₀ N hN; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h; exact h
      rw [Real.dist_eq, hDiffEq N, abs_div, abs_of_pos (hDenPos N)]
      let Z1 : ℝ := ∫ u : U1, approxKernel1 N u ∂u1HaarMeasure
      have hZ1pos : 0 < Z1 := integral_approxKernel1_pos N
      let pN : U1 → ℝ := fun u => approxKernel1 N u / Z1
      have hpNnn : ∀ u, 0 ≤ pN u := fun u => div_nonneg (approxKernel1_nonneg N u) hZ1pos.le
      have hpNint : ∫ u : U1, pN u ∂u1HaarMeasure = 1 := by dsimp only [pN]; rw [integral_div, div_self hZ1pos.ne']
      have hPtLe : ∀ ψ : U1Torus ι,
          |(F ψ - F 0) * (∏ i, pN (ψ i))| ≤
            (ε / 2) * (∏ i, pN (ψ i)) + M * ∑ j : ι, (C * r ^ N) * (∏ i ∈ Finset.univ.erase j, pN (ψ i)) := fun ψ => by
        rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg fun i _ => hpNnn (ψ i))]
        by_cases hψ : ψ ∈ V
        · have h1 := mul_le_mul_of_nonneg_right (le_of_lt hψ) (Finset.prod_nonneg (s := Finset.univ) fun i _ => hpNnn (ψ i))
          have h2 : 0 ≤ M * ∑ j : ι, (C * r ^ N) * (∏ i ∈ Finset.univ.erase j, pN (ψ i)) :=
            mul_nonneg hMnn (Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => hpNnn (ψ i)))
          linarith
        · have hΦge : Φ ψ₀ ≤ Φ ψ := hMinΦ hψ
          obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ι, u1Cos (ψ j₀) ≤ 1 - 2 * η := by
            have : Nonempty ι := not_isEmpty_iff.mp hEmpty
            by_contra hAll; push Not at hAll
            have hSumLt : Φ ψ < (Fintype.card ι : ℝ) * (2 * η) := by
              calc Φ ψ = ∑ i : ι, (1 - u1Cos (ψ i)) := rfl
                _ < ∑ _i : ι, (2 * η) := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => by linarith [hAll i]
                _ = (Fintype.card ι : ℝ) * (2 * η) := by simp
            have hLeΦ : (Fintype.card ι : ℝ) * (2 * η) ≤ Φ ψ₀ := by
              have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (Fintype.card ι : ℝ))).mp (min_le_right (1 / 2) (Φ ψ₀ / (2 * (Fintype.card ι : ℝ)))); linarith
            linarith
          have hProdLe : (∏ i : ι, pN (ψ i)) ≤ (C * r ^ N) * (∏ i ∈ Finset.univ.erase j₀, pN (ψ i)) := by
            rw [← Finset.mul_prod_erase Finset.univ (fun i => pN (ψ i)) (Finset.mem_univ j₀)]
            exact mul_le_mul_of_nonneg_right (hTail N (ψ j₀) hj₀) (Finset.prod_nonneg fun i _ => hpNnn (ψ i))
          have hSingleLe := Finset.single_le_sum (f := fun j => (C * r ^ N) * (∏ i ∈ Finset.univ.erase j, pN (ψ i)))
            (fun j _ => mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => hpNnn (ψ i))) (Finset.mem_univ j₀)
          have h1 := mul_le_mul (by simpa [Real.norm_eq_abs] using hM ψ (Set.mem_univ _))
            (hProdLe.trans hSingleLe) (Finset.prod_nonneg fun i _ => hpNnn (ψ i)) hMnn
          have h2 : 0 ≤ (ε / 2) * (∏ i, pN (ψ i)) := mul_nonneg (by linarith) (Finset.prod_nonneg fun i _ => hpNnn (ψ i))
          linarith
      have hDivEq : |∫ ψ, (F ψ - F 0) * (∏ i, approxKernel1 N (ψ i)) ∂(μU1Torus ι)| /
            (∫ ψ, (∏ i, approxKernel1 N (ψ i)) ∂(μU1Torus ι)) =
          |∫ ψ, (F ψ - F 0) * (∏ i, pN (ψ i)) ∂(μU1Torus ι)| := by
        rw [hDenEq N, show (∫ ψ, (F ψ - F 0) * (∏ i, pN (ψ i)) ∂(μU1Torus ι)) =
            (∫ ψ, (F ψ - F 0) * (∏ i, approxKernel1 N (ψ i)) ∂(μU1Torus ι)) / Z1 ^ Fintype.card ι from by
          rw [← integral_div]; refine integral_congr_ae (Filter.Eventually.of_forall fun ψ => ?_)
          dsimp only [pN]; rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]; ring,
          abs_div, abs_of_pos (pow_pos hZ1pos _)]
      rw [hDivEq]
      have hIntProd1 : ∫ ψ : U1Torus ι, (∏ i, pN (ψ i)) ∂(μU1Torus ι) = 1 := by
        unfold μU1Torus; rw [integral_fintype_prod_eq_prod]; simp [hpNint]
      have hIntErase : ∀ j : ι, ∫ ψ : U1Torus ι, (∏ i ∈ Finset.univ.erase j, pN (ψ i)) ∂(μU1Torus ι) = 1 := fun j => by
        have hEq : (fun ψ : U1Torus ι => ∏ i ∈ Finset.univ.erase j, pN (ψ i)) =
            fun ψ => ∏ i : ι, (if i = j then 1 else pN (ψ i)) := funext fun ψ => by
          rw [← Finset.mul_prod_erase Finset.univ (fun i => if i = j then 1 else pN (ψ i)) (Finset.mem_univ j),
            if_pos rfl, one_mul]
          exact Finset.prod_congr rfl fun i hi => (if_neg (Finset.ne_of_mem_erase hi)).symm
        rw [hEq]; unfold μU1Torus
        rw [integral_fintype_prod_eq_prod (f := fun i u => if i = j then 1 else pN u)]
        exact Finset.prod_eq_one fun i _ => by by_cases hij : i = j <;> simp [hij, hpNint]
      have hContPN : Continuous pN := (continuous_approxKernel1 N).div_const Z1
      have hI1 : Integrable (fun ψ : U1Torus ι => (ε / 2) * (∏ i, pN (ψ i))) (μU1Torus ι) :=
        (continuous_const.mul (continuous_finsetProd _ fun i _ => hContPN.comp (continuous_apply i))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hI2 : Integrable (fun ψ : U1Torus ι => M * ∑ j : ι, (C * r ^ N) * (∏ i ∈ Finset.univ.erase j, pN (ψ i))) (μU1Torus ι) :=
        (continuous_const.mul (continuous_finsetSum _ fun j _ =>
          continuous_const.mul (continuous_finsetProd _ fun i _ => hContPN.comp (continuous_apply i)))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      calc |∫ ψ, (F ψ - F 0) * (∏ i, pN (ψ i)) ∂(μU1Torus ι)|
          = ‖∫ ψ, (F ψ - F 0) * (∏ i, pN (ψ i)) ∂(μU1Torus ι)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ ψ, ‖(F ψ - F 0) * (∏ i, pN (ψ i))‖ ∂(μU1Torus ι) := norm_integral_le_integral_norm _
        _ ≤ ∫ ψ, ((ε / 2) * (∏ i, pN (ψ i)) + M * ∑ j : ι, (C * r ^ N) * (∏ i ∈ Finset.univ.erase j, pN (ψ i))) ∂(μU1Torus ι) :=
            integral_mono (((hF.sub continuous_const).mul (continuous_finsetProd _ fun i _ => hContPN.comp (continuous_apply i))).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)).norm (hI1.add hI2) fun ψ => by rw [Real.norm_eq_abs]; exact hPtLe ψ
        _ = ε / 2 + M * (Fintype.card ι : ℝ) * C * r ^ N := by
            rw [integral_add hI1 hI2, integral_const_mul, hIntProd1, mul_one, integral_const_mul,
              integral_finsetSum (f := fun j (ψ : U1Torus ι) => (C * r ^ N) * (∏ i ∈ Finset.univ.erase j, pN (ψ i))) _
                fun j _ => (continuous_const.mul (continuous_finsetProd _ fun i _ => hContPN.comp (continuous_apply i))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
            simp_rw [integral_const_mul, hIntErase, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            ring
        _ < ε := by linarith

end SemigroupAndApproxId

end
end SymmetryPhysics.LatticeGauge.U1Deconfinement
