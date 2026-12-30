/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction.WightmanReconstructionMaster
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Lorentz Boost Absolute Continuity and Vector-Level Spacelike Cluster Decay

Proves the spectral measure-theoretic core of the 4D Wightman spacelike cluster property
without any mass-gap assumption:

1. **Definitions (`spatialShift`, `IsUnitSpatialVec`, `SatisfiesSpacelikeCluster`,
   `HasUniqueVacuum`):**
   - `SatisfiesSpacelikeCluster S` is formulated directly on the `n`-point tempered distributions
     `S.W` for arbitrary mixed field/adjoint words.
   - `HasUniqueVacuum F` requires uniqueness among all spacetime-translation-invariant vectors.
2. **Explicit `SU(2)` Spatial Rotation & 1-Parameter `SL(2, ℂ)` Boost (`su2RotateZToUnit`,
   `boostZ`, `boostZ_slice_null`):**
   For every `p ∈ ClosedForwardCone \ {0}`, the boosted `p₃`-coordinate `t ↦ sl2Act (boostZ t)⁻¹ p 3`
   has strictly negative derivative everywhere on `ℝ`, so its preimage of any Lebesgue-null Borel
   set has Lebesgue measure zero.
3. **1D Pushforward Absolute Continuity (`spectralMeasure_pushforward_z_ac`) & Vector Cluster
   Decay (`vector_cluster_of_unique_vacuum`):**
   Tonelli along `boostZ t` + Lorentz covariance of the SNAG momentum PVM yields
   `Measure.map (fun p => p 3) μ_ψ ≪ volume` for every `ψ ⊥ F.Ω` (arbitrary forward-cone
   spectrum, no mass gap), and Mathlib's 1D Riemann–Lebesgue lemma yields cluster decay along
   every unit spatial direction `v ∈ S²`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace ENNReal FourierTransform Real

noncomputable section

/-! ### Section 1: Core Definitions -/

/-- Purely spatial 4-vector `a(r) = (0, r v)` for `r : ℝ` and `v : Fin 3 → ℝ`. -/
def spatialShift (r : ℝ) (v : Fin 3 → ℝ) : Momentum :=
  ![0, r * v 0, r * v 1, r * v 2]

/-- Unit spatial direction `v ∈ S² ⊂ ℝ³`. -/
def IsUnitSpatialVec (v : Fin 3 → ℝ) : Prop :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1

/-- **Distributional 4D Spacelike Cluster Property:**
For every pair of mixed field/adjoint words `(b₁, α₁, f₁)` and `(b₂, α₂, f₂)` and every unit
spatial direction `v ∈ S²`, translating the second block by `(0, r v)` factorizes the
`(n₁ + n₂)`-point Wightman distribution as `r → ∞`. -/
def SatisfiesSpacelikeCluster {d : ℕ} {ρ : SpinorRep d} (S : WightmanDistSystem ρ) : Prop :=
  ∀ {n₁ n₂ : ℕ} (b₁ : Fin n₁ → Bool) (b₂ : Fin n₂ → Bool)
    (α₁ : Fin n₁ → Fin d) (α₂ : Fin n₂ → Fin d)
    (f₁ : Fin n₁ → TestFn4D) (f₂ : Fin n₂ → TestFn4D)
    (v : Fin 3 → ℝ), IsUnitSpatialVec v →
    Tendsto (fun r : ℝ =>
      S.W (Fin.append b₁ b₂) (Fin.append α₁ α₂)
        (prodSchwartz (Fin.append f₁
          (fun j => poincareTestAct (poincareTrans (spatialShift r v)) (f₂ j)))))
      atTop (𝓝 (S.W b₁ α₁ (prodSchwartz f₁) * S.W b₂ α₂ (prodSchwartz f₂)))

/-- **Unique Translation-Invariant Vacuum Ray:**
Every vector in `H` invariant under all spacetime translations `F.U (poincareTrans a)` belongs
to the vacuum ray `ℂ ∙ F.Ω`. -/
def HasUniqueVacuum {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) : Prop :=
  ∀ ψ : H, (∀ a : Momentum, F.U (poincareTrans a) ψ = ψ) → ψ ∈ Submodule.span ℂ {F.Ω}

/-! ### Section 2: `SU(2)` Spatial Rotation and 1-Parameter `SL(2, ℂ)` Boost -/

private lemma su2_params {v : Fin 3 → ℝ} (hv : IsUnitSpatialVec v) (hneg : v 2 ≠ -1) :
    0 < 1 + v 2 ∧ v 0 ^ 2 + v 1 ^ 2 = (1 - v 2) * (1 + v 2) := by
  have hu : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := hv
  have hv2_ge : -1 ≤ v 2 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  exact ⟨lt_of_le_of_ne (by linarith) (fun h => hneg (by linarith)), by nlinarith⟩

private def su2RotateZToUnitMat (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if v 2 = -1 then
    !![0, (1 : ℂ); -1, 0]
  else
    let a : ℝ := Real.sqrt ((1 + v 2) / 2)
    let b : ℂ := ((v 0 : ℂ) + I * (v 1 : ℂ)) / (2 * (a : ℂ))
    !![(a : ℂ), -star b; b, (a : ℂ)]

/-- Explicit `SU(2) ⊂ SL(2, ℂ)` rotation sending `e₃ = (0, 0, 1)` to any unit spatial vector `v`. -/
private def su2RotateZToUnit (v : Fin 3 → ℝ) (hv : IsUnitSpatialVec v) : SL2C :=
  ⟨su2RotateZToUnitMat v, by
    unfold su2RotateZToUnitMat
    split_ifs with hneg
    · rw [Matrix.det_fin_two]; simp
    · set a : ℝ := Real.sqrt ((1 + v 2) / 2)
      set b : ℂ := ((v 0 : ℂ) + I * (v 1 : ℂ)) / (2 * (a : ℂ))
      obtain ⟨hpos, hsq_sum⟩ := su2_params hv hneg
      have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
      have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
      have ha_sq : (a : ℂ) ^ 2 = (1 + (v 2 : ℂ)) / 2 := by
        have h : a ^ 2 = (1 + v 2) / 2 := Real.sq_sqrt (by positivity)
        exact_mod_cast h
      have hnum : ((v 0 : ℂ) - I * (v 1 : ℂ)) * ((v 0 : ℂ) + I * (v 1 : ℂ)) =
          (1 - (v 2 : ℂ)) * (1 + (v 2 : ℂ)) := by
        have h1 : ((v 0 ^ 2 + v 1 ^ 2 : ℝ) : ℂ) = (((1 - v 2) * (1 + v 2) : ℝ) : ℂ) := by
          exact_mod_cast hsq_sum
        push_cast at h1; linear_combination h1 - (v 1 : ℂ) ^ 2 * Complex.I_sq
      have hbb : star b * b = (1 - (v 2 : ℂ)) / 2 := by
        have h1v_ne : (1 + (v 2 : ℂ)) ≠ 0 := by exact_mod_cast hpos.ne'
        have hbc : star b = ((v 0 : ℂ) - I * (v 1 : ℂ)) / (2 * (a : ℂ)) := by
          simp only [b, Complex.star_def, map_div₀, map_add, map_mul, Complex.conj_ofReal,
            Complex.conj_I, map_ofNat]; ring
        rw [hbc]; dsimp only [b]
        rw [div_mul_div_comm, hnum, show 2 * (a : ℂ) * (2 * (a : ℂ)) = 4 * (a : ℂ) ^ 2 by ring, ha_sq]
        field_simp [h1v_ne]; ring
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination ha_sq + hbb⟩

private lemma su2RotateZToUnit_val_neg {v : Fin 3 → ℝ} (hv : IsUnitSpatialVec v) (hneg : v 2 = -1) :
    (su2RotateZToUnit v hv).1 = !![0, (1 : ℂ); -1, 0] := by
  change su2RotateZToUnitMat v = _; unfold su2RotateZToUnitMat; rw [if_pos hneg]

private lemma su2RotateZToUnit_val_ne {v : Fin 3 → ℝ} (hv : IsUnitSpatialVec v) (hneg : v 2 ≠ -1) :
    let a : ℝ := Real.sqrt ((1 + v 2) / 2)
    let b : ℂ := ((v 0 : ℂ) + I * (v 1 : ℂ)) / (2 * (a : ℂ))
    (su2RotateZToUnit v hv).1 = !![(a : ℂ), -star b; b, (a : ℂ)] := by
  change su2RotateZToUnitMat v = _; unfold su2RotateZToUnitMat; rw [if_neg hneg]

private lemma sl2Act_su2RotateZToUnit (v : Fin 3 → ℝ) (hv : IsUnitSpatialVec v) (r : ℝ) :
    sl2Act (su2RotateZToUnit v hv) (spatialShift r ![0, 0, 1]) = spatialShift r v := by
  apply pauliMat_injective
  rw [pauliMat_sl2Act]
  by_cases hneg : v 2 = -1
  · rw [su2RotateZToUnit_val_neg hv hneg]
    have hu : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := hv
    have hv0 : v 0 = 0 := by nlinarith [hneg, sq_nonneg (v 0), sq_nonneg (v 1)]
    have hv1 : v 1 = 0 := by nlinarith [hneg, sq_nonneg (v 0), sq_nonneg (v 1)]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [pauliMat, spatialShift, hneg, hv0, hv1, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply]
  · rw [su2RotateZToUnit_val_ne hv hneg]
    set a : ℝ := Real.sqrt ((1 + v 2) / 2)
    set b : ℂ := ((v 0 : ℂ) + I * (v 1 : ℂ)) / (2 * (a : ℂ))
    obtain ⟨hpos, hsq_sum⟩ := su2_params hv hneg
    have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
    have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha_pos.ne'
    have ha_sq : (a : ℂ) ^ 2 = (1 + (v 2 : ℂ)) / 2 := by
      have : a ^ 2 = (1 + v 2) / 2 := Real.sq_sqrt (by positivity)
      exact_mod_cast this
    have hbc : (starRingEnd ℂ) b = ((v 0 : ℂ) - I * (v 1 : ℂ)) / (2 * (a : ℂ)) := by
      simp only [b, map_div₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; ring
    have hbb : b * (starRingEnd ℂ) b = (1 - (v 2 : ℂ)) / 2 := by
      have hnum : ((v 0 : ℂ) + I * (v 1 : ℂ)) * ((v 0 : ℂ) - I * (v 1 : ℂ)) =
          (1 - (v 2 : ℂ)) * (1 + (v 2 : ℂ)) := by
        have h1 : ((v 0 ^ 2 + v 1 ^ 2 : ℝ) : ℂ) = (((1 - v 2) * (1 + v 2) : ℝ) : ℂ) := by
          exact_mod_cast hsq_sum
        push_cast at h1; linear_combination h1 - (v 1 : ℂ) ^ 2 * Complex.I_sq
      have h1v_ne : (1 + (v 2 : ℂ)) ≠ 0 := by exact_mod_cast hpos.ne'
      rw [hbc]; dsimp only [b]
      rw [div_mul_div_comm, hnum, show 2 * (a : ℂ) * (2 * (a : ℂ)) = 4 * (a : ℂ) ^ 2 by ring, ha_sq]
      field_simp [h1v_ne]; ring
    have h2ab : 2 * (a : ℂ) * b = (v 0 : ℂ) + I * (v 1 : ℂ) := by simp only [b]; field_simp [ha_ne]
    have h2ab' : 2 * (a : ℂ) * (starRingEnd ℂ) b = (v 0 : ℂ) - I * (v 1 : ℂ) := by
      rw [hbc]; field_simp [ha_ne]
    let M : Matrix (Fin 2) (Fin 2) ℂ := !![(a : ℂ), -(starRingEnd ℂ) b; b, (a : ℂ)]
    change M * pauliMat (spatialShift r ![0, 0, 1]) * Mᴴ = pauliMat (spatialShift r v)
    have hP : pauliMat (spatialShift r ![0, 0, 1]) = !![(r : ℂ), 0; 0, -(r : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, spatialShift]
    rw [hP]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, M, pauliMat, spatialShift, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Complex.star_def, Complex.conj_ofReal, map_neg,
        starRingEnd_self_apply, mul_zero, zero_add, add_zero, Complex.ofReal_mul]
    · linear_combination (r : ℂ) * (ha_sq - hbb)
    · linear_combination (r : ℂ) * h2ab'
    · linear_combination (r : ℂ) * h2ab
    · push_cast; linear_combination (r : ℂ) * (hbb - ha_sq)

/-- 1-parameter Lorentz boost along the `x₃`-axis in `SL(2, ℂ)`. -/
private def boostZ (t : ℝ) : SL2C :=
  ⟨!![(Real.exp (t / 2) : ℂ), 0; 0, (Real.exp (-t / 2) : ℂ)], by
    rw [Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, sub_zero, ← Complex.ofReal_mul, ← Real.exp_add]
    have : t / 2 + -t / 2 = 0 := by ring
    rw [this, Real.exp_zero, Complex.ofReal_one]⟩

private lemma continuous_boostZ : Continuous boostZ :=
  Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => by
    fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, Matrix.cons_val'] <;> fun_prop) _

private lemma boostZ_zero : boostZ 0 = 1 := Subtype.ext <| by
  ext i j; fin_cases i <;> fin_cases j <;> simp [boostZ]

private lemma boostZ_inv (t : ℝ) : (boostZ t)⁻¹ = boostZ (-t) := by
  refine inv_eq_of_mul_eq_one_right (Subtype.ext ?_)
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [boostZ, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add]
  · rw [show ((t : ℂ) / 2) + (-(t : ℂ) / 2) = 0 by ring, Complex.exp_zero]
  · rw [show (-(t : ℂ) / 2) + ((t : ℂ) / 2) = 0 by ring, Complex.exp_zero]

private lemma sl2Act_boostZ_inv_three (t : ℝ) (p : Momentum) :
    sl2Act (boostZ t)⁻¹ p 3 =
      (Real.exp (-t) * (p 0 + p 3) - Real.exp t * (p 0 - p 3)) / 2 := by
  rw [boostZ_inv]
  have h := pauliMat_sl2Act (boostZ (-t)) p
  have hB : (boostZ (-t)).1 = !![(Real.exp (-t / 2) : ℂ), 0; 0, (Real.exp (t / 2) : ℂ)] := by
    simp [boostZ]
  rw [hB] at h
  have h00 : sl2Act (boostZ (-t)) p 0 + sl2Act (boostZ (-t)) p 3 = Real.exp (-t) * (p 0 + p 3) := by
    have hre := congr_arg Complex.re (congr_fun (congr_fun h 0) 0)
    simp only [pauliMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.star_def, Complex.conj_ofReal, map_zero, mul_zero, zero_mul, add_zero,
      ← Complex.ofReal_mul, Complex.ofReal_re] at hre
    have hexp : Real.exp (-t / 2) * Real.exp (-t / 2) = Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; ring
    calc sl2Act (boostZ (-t)) p 0 + sl2Act (boostZ (-t)) p 3
        = Real.exp (-t / 2) * (p 0 + p 3) * Real.exp (-t / 2) := hre
      _ = (Real.exp (-t / 2) * Real.exp (-t / 2)) * (p 0 + p 3) := by ring
      _ = Real.exp (-t) * (p 0 + p 3) := by rw [hexp]
  have h11 : sl2Act (boostZ (-t)) p 0 - sl2Act (boostZ (-t)) p 3 = Real.exp t * (p 0 - p 3) := by
    have hre := congr_arg Complex.re (congr_fun (congr_fun h 1) 1)
    simp only [pauliMat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.star_def, Complex.conj_ofReal, map_zero, mul_zero, zero_mul, zero_add,
      ← Complex.ofReal_mul, Complex.ofReal_re] at hre
    have hexp : Real.exp (t / 2) * Real.exp (t / 2) = Real.exp t := by
      rw [← Real.exp_add]; congr 1; ring
    calc sl2Act (boostZ (-t)) p 0 - sl2Act (boostZ (-t)) p 3
        = Real.exp (t / 2) * (p 0 - p 3) * Real.exp (t / 2) := hre
      _ = (Real.exp (t / 2) * Real.exp (t / 2)) * (p 0 - p 3) := by ring
      _ = Real.exp t * (p 0 - p 3) := by rw [hexp]
  linarith

private lemma boostZ_slice_null {p : Momentum} (hp : p ∈ ClosedForwardCone) (hp0 : p ≠ 0)
    {E : Set ℝ} (hE : MeasurableSet E) (hE0 : (volume : Measure ℝ) E = 0) :
    (volume : Measure ℝ) {t : ℝ | sl2Act (boostZ t)⁻¹ p 3 ∈ E} = 0 := by
  have hp_pos : 0 < p 0 := by
    refine lt_of_le_of_ne hp.1 fun h0 => hp0 ?_
    have hsq := hp.2; rw [minkNormSq_eq, ← h0] at hsq
    ext μ; fin_cases μ
    · exact h0.symm
    · change p 1 = 0; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
    · change p 2 = 0; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
    · change p 3 = 0; nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
  have hadd_nn : 0 ≤ p 0 + p 3 := by
    have hsq := hp.2; rw [minkNormSq_eq] at hsq
    nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 0 + p 3)]
  have hsub_nn : 0 ≤ p 0 - p 3 := by
    have hsq := hp.2; rw [minkNormSq_eq] at hsq
    nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 0 - p 3)]
  let φ : ℝ → ℝ := fun t => (Real.exp (-t) * (p 0 + p 3) - Real.exp t * (p 0 - p 3)) / 2
  let φ' : ℝ → ℝ := fun t => -(Real.exp (-t) * (p 0 + p 3) + Real.exp t * (p 0 - p 3)) / 2
  have hderiv (t : ℝ) : HasDerivAt φ (φ' t) t := by
    have h1 : HasDerivAt (fun s : ℝ => Real.exp (-s) * (p 0 + p 3))
        ((-Real.exp (-t)) * (p 0 + p 3)) t := by
      simpa using ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).mul_const (p 0 + p 3)
    have h2 : HasDerivAt (fun s : ℝ => Real.exp s * (p 0 - p 3))
        (Real.exp t * (p 0 - p 3)) t := (Real.hasDerivAt_exp t).mul_const (p 0 - p 3)
    have h3 := (h1.sub h2).div_const 2
    exact h3.congr_deriv (by dsimp only [φ']; ring)
  have hφ'_neg (t : ℝ) : φ' t < 0 := by
    have hsum_pos : 0 < Real.exp (-t) * (p 0 + p 3) + Real.exp t * (p 0 - p 3) := by
      have ha := mul_nonneg (Real.exp_pos (-t)).le hadd_nn
      have hb := mul_nonneg (Real.exp_pos t).le hsub_nn
      refine lt_of_le_of_ne (add_nonneg ha hb) fun h0 => ?_
      have h1 : Real.exp (-t) * (p 0 + p 3) = 0 := by linarith
      have h2 : Real.exp t * (p 0 - p 3) = 0 := by linarith
      have h3 : p 0 + p 3 = 0 := (mul_eq_zero.mp h1).resolve_left (Real.exp_pos _).ne'
      have h4 : p 0 - p 3 = 0 := (mul_eq_zero.mp h2).resolve_left (Real.exp_pos _).ne'
      linarith
    dsimp only [φ']; linarith
  have hanti : StrictAnti φ := strictAnti_of_deriv_neg (fun t => by rw [(hderiv t).deriv]; exact hφ'_neg t)
  have hset : {t : ℝ | sl2Act (boostZ t)⁻¹ p 3 ∈ E} = φ ⁻¹' E := by
    ext t; simp [φ, sl2Act_boostZ_inv_three]
  rw [hset]
  have hcont_φ : Continuous φ := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  have hsm : MeasurableSet (φ ⁻¹' E) := hcont_φ.measurable hE
  have hchg := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul hsm
    (fun t _ => (hderiv t).hasDerivWithinAt) hanti.injective.injOn (fun _ => (1 : ℝ≥0∞))
  simp only [mul_one, setLIntegral_one] at hchg
  have himg0 : (volume : Measure ℝ) (φ '' (φ ⁻¹' E)) = 0 :=
    measure_mono_null (Set.image_preimage_subset φ E) hE0
  rw [himg0] at hchg
  have hae : ∀ᵐ t ∂(volume.restrict (φ ⁻¹' E)), ENNReal.ofReal |φ' t| = 0 :=
    (lintegral_eq_zero_iff (by
      have hc : Continuous φ' := by unfold φ'; fun_prop
      exact hc.abs.measurable.ennreal_ofReal)).mp hchg.symm
  rw [ae_iff] at hae
  have huniv : {t : ℝ | ¬ ENNReal.ofReal |φ' t| = 0} = Set.univ :=
    Set.eq_univ_of_forall fun t => (ENNReal.ofReal_pos.mpr (abs_pos.mpr (hφ'_neg t).ne)).ne'
  rw [huniv, Measure.restrict_apply_univ] at hae
  exact hae

/-! ### Section 3: 1D Pushforward Absolute Continuity and Vector Cluster Decay -/

private lemma pvm_zero_eq_zero_of_orth {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (P : CovariantMomentumPVM F.U)
    (hvac : HasUniqueVacuum F) {ψ : H} (hψ : ⟪F.Ω, ψ⟫_ℂ = 0) :
    P.E {0} ψ = 0 := by
  have htr (a : Momentum) : F.U (poincareTrans a) (P.E {0} ψ) = P.E {0} ψ := by
    let φ := P.E {0} ψ
    have hφ_supp : P.toMomentumPVM.spectralMeasure φ {0}ᶜ = 0 := by
      rw [P.toMomentumPVM.spectralMeasure_apply φ (measurableSet_singleton 0).compl]
      have hinter : P.E {0}ᶜ φ = 0 := by
        dsimp only [φ]
        rw [← ContinuousLinearMap.comp_apply,
          ← P.inter (measurableSet_singleton 0).compl (measurableSet_singleton 0),
          Set.compl_inter_self, P.empty]; rfl
      rw [hinter, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]
    have hinner : ⟪φ, F.U (poincareTrans a) φ⟫_ℂ = ⟪φ, φ⟫_ℂ := by
      rw [P.trans_spectral a φ,
        ← integral_add_compl (measurableSet_singleton 0) (integrable_cexp_minkDot a _),
        setIntegral_measure_zero _ hφ_supp, add_zero]
      have hsing : ∫ p in ({0} : Set Momentum), Complex.exp (I * (minkDot a p : ℂ))
            ∂(P.toMomentumPVM.spectralMeasure φ) =
          ∫ _ in ({0} : Set Momentum), (1 : ℂ) ∂(P.toMomentumPVM.spectralMeasure φ) :=
        setIntegral_congr_fun (measurableSet_singleton 0) fun p hp => by
          rw [Set.mem_singleton_iff.mp hp]; simp [minkDot]
      rw [hsing, setIntegral_const, Complex.real_smul, mul_one, Measure.real,
        P.toMomentumPVM.spectralMeasure_apply φ (measurableSet_singleton 0)]
      have hEφ : P.E {0} φ = φ :=
        congr_arg (fun L : H →L[ℂ] H => L ψ) (P.idem (measurableSet_singleton 0))
      rw [hEφ, ENNReal.toReal_ofReal (sq_nonneg _), inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
      rfl
    have hsq : ‖F.U (poincareTrans a) φ - φ‖ ^ 2 = 0 := by
      have h := norm_sub_sq (𝕜 := ℂ) (F.U (poincareTrans a) φ) φ
      rw [(F.U _).norm_map, RCLike.re_eq_complex_re, ← inner_conj_symm, hinner,
        Complex.conj_re] at h
      have hre : (⟪φ, φ⟫_ℂ).re = ‖φ‖ ^ 2 := by
        rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
      rw [hre] at h; linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hvac (P.E {0} ψ) htr)
  have hEΩ : P.E {0} F.Ω = F.Ω := by
    have hμΩ : P.toMomentumPVM.spectralMeasure F.Ω = Measure.dirac 0 := by
      refine measure_eq_of_minkFourier_eq fun a => ?_
      rw [← P.trans_spectral a F.Ω, F.Ω_inv, inner_self_eq_norm_sq_to_K, F.Ω_norm,
        integral_dirac]; simp [minkDot]
    have hcompl : ‖P.E {0}ᶜ F.Ω‖ ^ 2 = 0 := by
      have h1 := P.toMomentumPVM.spectralMeasure_apply F.Ω (measurableSet_singleton 0).compl
      rw [hμΩ, Measure.dirac_apply' _ (measurableSet_singleton 0).compl] at h1
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_true_eq_false,
        Set.indicator_of_notMem, not_false_eq_true] at h1
      exact le_antisymm (ENNReal.ofReal_eq_zero.mp h1.symm) (sq_nonneg _)
    have hcomp := congr_arg (fun L : H →L[ℂ] H => L F.Ω) (pvm_compl P (measurableSet_singleton 0))
    change P.E {0}ᶜ F.Ω = F.Ω - P.E {0} F.Ω at hcomp
    rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hcompl)] at hcomp
    exact (sub_eq_zero.mp hcomp.symm).symm
  have hinner0 : ⟪F.Ω, P.E {0} ψ⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left, P.selfAdj (measurableSet_singleton 0), hEΩ, hψ]
  rw [← hc, inner_smul_right, inner_self_eq_norm_sq_to_K, F.Ω_norm] at hinner0
  have hc0 : c = 0 := by simpa using hinner0
  rw [← hc, hc0, zero_smul]

private lemma spectralMeasure_pushforward_z_ac_of_pvm {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (P : CovariantMomentumPVM F.U)
    (hspec : P.E ClosedForwardCone = 1)
    (hrot_cont : ∀ ψ : H, Continuous fun A : SL2C => F.U (poincareRot A) ψ)
    (hvac : HasUniqueVacuum F) {ψ : H} (hψ : ⟪F.Ω, ψ⟫_ℂ = 0) :
    Measure.map (fun p : Momentum => p 3) (P.toMomentumPVM.spectralMeasure ψ) ≪ volume := by
  intro E hE0
  obtain ⟨F₀, hEF₀, hF₀m, hF₀0⟩ := exists_measurable_superset_of_null hE0
  refine measure_mono_null hEF₀ ?_
  rw [Measure.map_apply (continuous_apply (3 : Fin 4)).measurable hF₀m]
  let S : Set Momentum := (fun p : Momentum => p 3) ⁻¹' F₀
  have hSm : MeasurableSet S := (continuous_apply (3 : Fin 4)).measurable hF₀m
  have hzero_inv : P.E {0} ψ = 0 := pvm_zero_eq_zero_of_orth F P hvac hψ
  have hμ_supp : ∀ᵐ p ∂(P.toMomentumPVM.spectralMeasure ψ), p ∈ ClosedForwardCone ∧ p ≠ 0 := by
    have h1 : P.toMomentumPVM.spectralMeasure ψ ClosedForwardConeᶜ = 0 := by
      rw [P.toMomentumPVM.spectralMeasure_apply ψ closedForwardCone_measurable.compl,
        pvm_compl P closedForwardCone_measurable, hspec, sub_self]; simp
    have h2 : P.toMomentumPVM.spectralMeasure ψ {a : Momentum | ¬a ≠ 0} = 0 := by
      have hset : {a : Momentum | ¬a ≠ 0} = {0} := by ext a; simp
      rw [hset, P.toMomentumPVM.spectralMeasure_apply ψ (measurableSet_singleton 0), hzero_inv]; simp
    exact (ae_iff.mpr h1).and (ae_iff.mpr h2)
  have hcont_act : Continuous fun tp : ℝ × Momentum => sl2Act (boostZ tp.1)⁻¹ tp.2 := by
    have hsl2 : Continuous fun p : SL2C × Momentum => sl2Act p.1 p.2 := by
      have hM : Continuous fun p : SL2C × Momentum => p.1.1 * pauliMat p.2 * p.1.1ᴴ := by
        have hA : Continuous fun p : SL2C × Momentum => p.1.1 := continuous_subtype_val.comp continuous_fst
        have hP : Continuous fun p : SL2C × Momentum => pauliMat p.2 := continuous_pi fun i => continuous_pi fun j => by
          fin_cases i <;> fin_cases j <;> simp only [pauliMat, Matrix.of_apply, Matrix.cons_val'] <;> fun_prop
        have hH : Continuous fun p : SL2C × Momentum => p.1.1ᴴ := continuous_pi fun i => continuous_pi fun j =>
          Complex.continuous_conj.comp ((continuous_apply i).comp ((continuous_apply j).comp hA))
        exact (hA.mul hP).mul hH
      have hE' (i j : Fin 2) : Continuous fun p : SL2C × Momentum => pauliMat (sl2Act p.1 p.2) i j := by
        simp_rw [pauliMat_sl2Act]; exact (continuous_apply j).comp ((continuous_apply i).comp hM)
      refine continuous_pi fun μ => ?_
      have hq : ∀ q : Momentum, q = ![((pauliMat q 0 0).re + (pauliMat q 1 1).re) / 2,
            ((pauliMat q 0 1).re + (pauliMat q 1 0).re) / 2,
            ((pauliMat q 1 0).im - (pauliMat q 0 1).im) / 2,
            ((pauliMat q 0 0).re - (pauliMat q 1 1).re) / 2] := fun q => by
        ext ν; fin_cases ν <;> simp [pauliMat]
      have hfun : (fun p : SL2C × Momentum => sl2Act p.1 p.2 μ) = fun p =>
          (![((pauliMat (sl2Act p.1 p.2) 0 0).re + (pauliMat (sl2Act p.1 p.2) 1 1).re) / 2,
             ((pauliMat (sl2Act p.1 p.2) 0 1).re + (pauliMat (sl2Act p.1 p.2) 1 0).re) / 2,
             ((pauliMat (sl2Act p.1 p.2) 1 0).im - (pauliMat (sl2Act p.1 p.2) 0 1).im) / 2,
             ((pauliMat (sl2Act p.1 p.2) 0 0).re - (pauliMat (sl2Act p.1 p.2) 1 1).re) / 2] : Momentum) μ :=
        funext fun p => congr_fun (hq (sl2Act p.1 p.2)) μ
      rw [hfun]; fin_cases μ
      · exact ((Complex.continuous_re.comp (hE' 0 0)).add (Complex.continuous_re.comp (hE' 1 1))).div_const 2
      · exact ((Complex.continuous_re.comp (hE' 0 1)).add (Complex.continuous_re.comp (hE' 1 0))).div_const 2
      · exact ((Complex.continuous_im.comp (hE' 1 0)).sub (Complex.continuous_im.comp (hE' 0 1))).div_const 2
      · exact ((Complex.continuous_re.comp (hE' 0 0)).sub (Complex.continuous_re.comp (hE' 1 1))).div_const 2
    exact (hsl2.comp ((continuous_boostZ.comp (continuous_neg.comp continuous_fst)).prodMk continuous_snd)).congr
      fun tp => by simp [boostZ_inv]
  let f : ℝ → Momentum → ℝ≥0∞ := fun t p => S.indicator (1 : Momentum → ℝ≥0∞) (sl2Act (boostZ t)⁻¹ p)
  have hf_m : Measurable (Function.uncurry f) :=
    (measurable_const.indicator hSm : Measurable (S.indicator (1 : Momentum → ℝ≥0∞))).comp hcont_act.measurable
  have hswap := lintegral_lintegral_swap (μ := (volume : Measure ℝ))
    (ν := P.toMomentumPVM.spectralMeasure ψ) hf_m.aemeasurable
  have hlhs (t : ℝ) : ∫⁻ p, f t p ∂(P.toMomentumPVM.spectralMeasure ψ) =
      ENNReal.ofReal (‖P.E S (F.U (poincareRot (boostZ t)⁻¹) ψ)‖ ^ 2) := by
    have hpre : (fun p => f t p) = (sl2Act (boostZ t) '' S).indicator (1 : Momentum → ℝ≥0∞) := funext fun p => by
      have hiff : sl2Act (boostZ t)⁻¹ p ∈ S ↔ p ∈ sl2Act (boostZ t) '' S := by rw [sl2Act_image_eq_preimage]; rfl
      by_cases hp : p ∈ sl2Act (boostZ t) '' S
      · simp only [f, Set.indicator_of_mem hp, Set.indicator_of_mem (hiff.mpr hp)]; rfl
      · simp only [f, Set.indicator_of_notMem hp, Set.indicator_of_notMem (mt hiff.mp hp)]
    rw [hpre, lintegral_indicator_one (measurableSet_sl2Act_image (boostZ t) hSm),
      P.toMomentumPVM.spectralMeasure_apply ψ (measurableSet_sl2Act_image (boostZ t) hSm)]
    have hcov := congr_arg (fun L : H →L[ℂ] H => L ψ) (P.covariant (boostZ t) hSm)
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] at hcov
    rw [← hcov, (F.U (poincareRot (boostZ t))).norm_map]
  have hrhs (p : Momentum) : ∫⁻ t, f t p ∂volume =
      (volume : Measure ℝ) {t : ℝ | sl2Act (boostZ t)⁻¹ p 3 ∈ F₀} := by
    have hpre : (fun t => f t p) = ({t : ℝ | sl2Act (boostZ t)⁻¹ p 3 ∈ F₀}).indicator (1 : ℝ → ℝ≥0∞) :=
      funext fun t => by by_cases ht : sl2Act (boostZ t)⁻¹ p 3 ∈ F₀ <;> simp [f, S, Set.indicator, ht]
    have hsm : MeasurableSet {t : ℝ | sl2Act (boostZ t)⁻¹ p 3 ∈ F₀} :=
      ((continuous_apply (3 : Fin 4)).comp (hcont_act.comp (continuous_id.prodMk continuous_const))).measurable hF₀m
    rw [hpre, lintegral_indicator_one hsm]
  simp_rw [hlhs, hrhs] at hswap
  have hrhs0 : ∫⁻ p, (volume : Measure ℝ) {t : ℝ | sl2Act (boostZ t)⁻¹ p 3 ∈ F₀}
      ∂(P.toMomentumPVM.spectralMeasure ψ) = 0 :=
    (lintegral_congr_ae (hμ_supp.mono fun p hp => boostZ_slice_null hp.1 hp.2 hF₀m hF₀0)).trans lintegral_zero
  let g : ℝ → ℝ := fun t => ‖P.E S (F.U (poincareRot (boostZ t)⁻¹) ψ)‖ ^ 2
  have hcont_g : Continuous g := by
    have h1 : Continuous fun t : ℝ => F.U (poincareRot (boostZ (-t))) ψ :=
      (hrot_cont ψ).comp (continuous_boostZ.comp continuous_neg)
    have h2 : Continuous fun t : ℝ => F.U (poincareRot (boostZ t)⁻¹) ψ := by simpa only [boostZ_inv] using h1
    exact (((P.E S).continuous.comp h2).norm).pow 2
  have hae0 : ∀ᵐ t ∂(volume : Measure ℝ), g t = 0 :=
    ((lintegral_eq_zero_iff hcont_g.measurable.ennreal_ofReal).mp (hswap.trans hrhs0)).mono fun t ht =>
      le_antisymm (ENNReal.ofReal_eq_zero.mp ht) (sq_nonneg _)
  have hg0 : g 0 = 0 := by
    by_contra hne
    have hpos : 0 < g 0 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hcont_g.continuousAt.eventually (Ioi_mem_nhds hpos))
    have hsub : Metric.ball (0 : ℝ) δ ⊆ {t : ℝ | ¬ g t = 0} := fun t ht => (hball ht).ne'
    have hpos_m : (0 : ℝ≥0∞) < volume (Metric.ball (0 : ℝ) δ) := Metric.measure_ball_pos volume 0 hδ
    have hzero_m : volume (Metric.ball (0 : ℝ) δ) = 0 := measure_mono_null hsub (ae_iff.mp hae0)
    exact hpos_m.ne' hzero_m
  dsimp only [g] at hg0
  rw [boostZ_zero, inv_one, show poincareRot 1 = 1 from rfl, map_one] at hg0
  rw [P.toMomentumPVM.spectralMeasure_apply ψ hSm]
  change ENNReal.ofReal (‖P.E S ((1 : H →ₗᵢ[ℂ] H) ψ)‖ ^ 2) = 0
  rw [hg0, ENNReal.ofReal_zero]

private lemma poincareRot_inv (A : SL2C) : (poincareRot A)⁻¹ = poincareRot A⁻¹ :=
  inv_eq_of_mul_eq_one_right (PoincareCover.ext (mul_inv_cancel A)
    (by change 0 + sl2Act A 0 = 0; rw [sl2Act_zero, add_zero]))

/-- **Vector-Level Spacelike Cluster Decay (NO Mass Gap):**
Under `HasUniqueVacuum F` and strong continuity of `SL(2, ℂ)`, every matrix element
`⟪φ, F.U (poincareTrans (spatialShift r v)) ψ⟫_ℂ` converges to `⟪φ, F.Ω⟫_ℂ * ⟪F.Ω, ψ⟫_ℂ`
as `r → ∞` along any unit spatial direction `v ∈ S²`. -/
theorem vector_cluster_of_unique_vacuum {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H)
    (hrot_cont : ∀ ψ : H, Continuous fun A : SL2C => F.U (poincareRot A) ψ)
    (hvac : HasUniqueVacuum F) (v : Fin 3 → ℝ) (hv : IsUnitSpatialVec v) (φ ψ : H) :
    Tendsto (fun r : ℝ => ⟪φ, F.U (poincareTrans (spatialShift r v)) ψ⟫_ℂ)
      atTop (𝓝 (⟪φ, F.Ω⟫_ℂ * ⟪F.Ω, ψ⟫_ℂ)) := by
  let P := snagCovariantMomentumPVM F.U F.U_trans_cont
  have hdiag_e3 : ∀ u : H, ⟪F.Ω, u⟫_ℂ = 0 →
      Tendsto (fun r : ℝ => ⟪u, F.U (poincareTrans (spatialShift r ![0, 0, 1])) u⟫_ℂ)
        atTop (𝓝 0) := by
    intro u hu
    let ν : Measure ℝ := Measure.map (fun p : Momentum => p 3) (P.toMomentumPVM.spectralMeasure u)
    have hν_ac : ν ≪ volume :=
      spectralMeasure_pushforward_z_ac_of_pvm F P F.spectral_condition hrot_cont hvac hu
    have hν_fin : IsFiniteMeasure ν := Measure.isFiniteMeasure_map (P.toMomentumPVM.spectralMeasure u) _
    let g : ℝ → ℂ := fun y => ((ν.rnDeriv volume y).toReal : ℂ)
    have hinner_eq (r : ℝ) :
        ⟪u, F.U (poincareTrans (spatialShift r ![0, 0, 1])) u⟫_ℂ =
          ∫ y : ℝ, Real.fourierChar (-(y * (r / (2 * Real.pi))) : ℝ) • g y ∂volume := by
      rw [P.trans_spectral (spatialShift r ![0, 0, 1]) u]
      have hmd (p : Momentum) : minkDot (spatialShift r ![0, 0, 1]) p = -(r * p 3) := by
        simp [minkDot, spatialShift]
      simp_rw [hmd]
      have hmap : ∫ p : Momentum, Complex.exp (I * (-(r * p 3) : ℝ)) ∂(P.toMomentumPVM.spectralMeasure u) =
          ∫ y : ℝ, Complex.exp (I * (-(r * y) : ℝ)) ∂ν :=
        (integral_map (μ := P.toMomentumPVM.spectralMeasure u) (φ := fun p : Momentum => p 3)
          (f := fun y : ℝ => Complex.exp (I * (-(r * y) : ℝ)))
          (continuous_apply (3 : Fin 4)).measurable.aemeasurable
          (by fun_prop : Continuous fun y : ℝ => Complex.exp (I * (-(r * y) : ℝ))).aestronglyMeasurable).symm
      rw [hmap, ← Measure.withDensity_rnDeriv_eq ν volume hν_ac,
        integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv ν volume)
          (Measure.rnDeriv_lt_top ν volume)]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only [g]
      rw [Complex.real_smul, Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_comm]
      congr 2; push_cast
      have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (show 2 * Real.pi ≠ 0 by positivity)
      field_simp [hpi]
    simp_rw [hinner_eq]
    have hscale : Tendsto (fun r : ℝ => r / (2 * Real.pi)) atTop (cocompact ℝ) :=
      (tendsto_id.atTop_div_const (by positivity)).mono_right atTop_le_cocompact
    exact (Real.tendsto_integral_exp_smul_cocompact g).comp hscale
  have hdiag_v : ∀ u : H, ⟪F.Ω, u⟫_ℂ = 0 →
      Tendsto (fun r : ℝ => ⟪u, F.U (poincareTrans (spatialShift r v)) u⟫_ℂ) atTop (𝓝 0) := by
    intro u hu
    let R : SL2C := su2RotateZToUnit v hv
    let u' : H := F.U (poincareRot R⁻¹) u
    have hu' : ⟪F.Ω, u'⟫_ℂ = 0 := by
      dsimp only [u']; rw [unitary_inner_inv_left, poincareRot_inv, inv_inv, F.Ω_inv, hu]
    have hconj (r : ℝ) :
        ⟪u, F.U (poincareTrans (spatialShift r v)) u⟫_ℂ =
          ⟪u', F.U (poincareTrans (spatialShift r ![0, 0, 1])) u'⟫_ℂ := by
      dsimp only [u']
      have hmul : poincareRot R * poincareTrans (spatialShift r ![0, 0, 1]) * poincareRot R⁻¹ =
          poincareTrans (spatialShift r v) := by
        apply PoincareCover.ext
        · change R * 1 * R⁻¹ = 1; simp
        · change (0 + sl2Act R (spatialShift r ![0, 0, 1])) + sl2Act (R * 1) 0 = spatialShift r v
          rw [zero_add, sl2Act_zero, add_zero]; exact sl2Act_su2RotateZToUnit v hv r
      rw [← hmul, map_mul, map_mul]
      change ⟪u, F.U (poincareRot R) (F.U (poincareTrans (spatialShift r ![0, 0, 1])) (F.U (poincareRot R⁻¹) u))⟫_ℂ = _
      rw [unitary_inner_inv_left, poincareRot_inv]
    simp_rw [hconj]; exact hdiag_e3 u' hu'
  let φPerp : H := φ - ⟪F.Ω, φ⟫_ℂ • F.Ω
  let ψPerp : H := ψ - ⟪F.Ω, ψ⟫_ℂ • F.Ω
  have hφPerp : ⟪F.Ω, φPerp⟫_ℂ = 0 := by
    simp only [φPerp, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, F.Ω_norm]; norm_num
  have hψPerp : ⟪F.Ω, ψPerp⟫_ℂ = 0 := by
    simp only [ψPerp, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, F.Ω_norm]; norm_num
  have hpolar (r : ℝ) :
      ⟪φ, F.U (poincareTrans (spatialShift r v)) ψ⟫_ℂ =
        ⟪φ, F.Ω⟫_ℂ * ⟪F.Ω, ψ⟫_ℂ +
        (1 / 4 : ℂ) * (⟪φPerp + ψPerp, F.U (poincareTrans (spatialShift r v)) (φPerp + ψPerp)⟫_ℂ -
          ⟪φPerp - ψPerp, F.U (poincareTrans (spatialShift r v)) (φPerp - ψPerp)⟫_ℂ -
          I * ⟪φPerp + I • ψPerp, F.U (poincareTrans (spatialShift r v)) (φPerp + I • ψPerp)⟫_ℂ +
          I * ⟪φPerp - I • ψPerp, F.U (poincareTrans (spatialShift r v)) (φPerp - I • ψPerp)⟫_ℂ) := by
    have hφ_eq : φ = ⟪F.Ω, φ⟫_ℂ • F.Ω + φPerp := by simp [φPerp]
    have hψ_eq : ψ = ⟪F.Ω, ψ⟫_ℂ • F.Ω + ψPerp := by simp [ψPerp]
    have hΩψ (a : Momentum) : ⟪F.Ω, F.U (poincareTrans a) ψPerp⟫_ℂ = 0 := by
      rw [unitary_inner_inv_left, F.Ω_inv, hψPerp]
    have hφΩ : ⟪φPerp, F.Ω⟫_ℂ = 0 := by rw [← inner_conj_symm, hφPerp, map_zero]
    have hpol : (1 / 4 : ℂ) * (⟪φPerp + ψPerp, F.U (poincareTrans (spatialShift r v)) (φPerp + ψPerp)⟫_ℂ -
          ⟪φPerp - ψPerp, F.U (poincareTrans (spatialShift r v)) (φPerp - ψPerp)⟫_ℂ -
          I * ⟪φPerp + I • ψPerp, F.U (poincareTrans (spatialShift r v)) (φPerp + I • ψPerp)⟫_ℂ +
          I * ⟪φPerp - I • ψPerp, F.U (poincareTrans (spatialShift r v)) (φPerp - I • ψPerp)⟫_ℂ) =
        ⟪φPerp, F.U (poincareTrans (spatialShift r v)) ψPerp⟫_ℂ := by
      simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
      linear_combination (-(1 / 2 : ℂ)) * ⟪φPerp, F.U (poincareTrans (spatialShift r v)) ψPerp⟫_ℂ * Complex.I_sq +
        (1 / 2 : ℂ) * ⟪ψPerp, F.U (poincareTrans (spatialShift r v)) φPerp⟫_ℂ * Complex.I_sq
    rw [hpol]
    conv_lhs => rw [hφ_eq, hψ_eq]
    simp only [map_add, map_smul, F.Ω_inv, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, inner_self_eq_norm_sq_to_K, F.Ω_norm, hΩψ, hφΩ]
    rw [← inner_conj_symm (x := φ) (y := F.Ω)]; norm_num; ring
  simp_rw [hpolar]
  have h01 := hdiag_v (φPerp + ψPerp) (by rw [inner_add_right, hφPerp, hψPerp, add_zero])
  have h02 := hdiag_v (φPerp - ψPerp) (by rw [inner_sub_right, hφPerp, hψPerp, sub_zero])
  have h03 := hdiag_v (φPerp + I • ψPerp) (by rw [inner_add_right, inner_smul_right, hφPerp, hψPerp, mul_zero, add_zero])
  have h04 := hdiag_v (φPerp - I • ψPerp) (by rw [inner_sub_right, inner_smul_right, hφPerp, hψPerp, mul_zero, sub_zero])
  have hzero : Tendsto (fun r : ℝ =>
      (1 / 4 : ℂ) * (⟪φPerp + ψPerp, F.U (poincareTrans (spatialShift r v)) (φPerp + ψPerp)⟫_ℂ -
        ⟪φPerp - ψPerp, F.U (poincareTrans (spatialShift r v)) (φPerp - ψPerp)⟫_ℂ -
        I * ⟪φPerp + I • ψPerp, F.U (poincareTrans (spatialShift r v)) (φPerp + I • ψPerp)⟫_ℂ +
        I * ⟪φPerp - I • ψPerp, F.U (poincareTrans (spatialShift r v)) (φPerp - I • ψPerp)⟫_ℂ)) atTop (𝓝 0) := by
    simpa using (((h01.sub h02).sub (h03.const_mul I)).add (h04.const_mul I)).const_mul (1 / 4 : ℂ)
  simpa using tendsto_const_nhds.add hzero

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
