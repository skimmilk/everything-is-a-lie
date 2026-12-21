/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wigner.L2Inequivalence
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Wigner's Zero-Momentum ($p = 0$) Unitary Poincaré Representations & `SL(2, ℂ)` Principal Series

1. **Trivial 1D Vacuum Representation:** `wignerZeroTrivialRep` of `PoincareCover` on `ℂ`.
2. **No Nontrivial Finite-Dimensional Continuous Unitary Rep of `SL(2, ℂ)`:** Elementary proof via
   diagonal boost conjugation of upper/lower unipotent transvections (`sl2c_finite_dim_unitary_trivial`).
3. **Genuine Infinite-Dimensional Unitary Principal Series:** `sl2cPrincipalSeriesRep ν m` on
   `L²(ℂ, volume)` via Möbius transformations with exact real Jacobian `|det D(z ↦ (az+b)/(cz+d))| = |cz+d|⁻⁴`,
   induced $p = 0$ `PoincareCover` representation `wignerZeroPrincipalSeriesRep ν m`, global `(-1)^m`
   parity, and explicit nontriviality witness.
-/

namespace EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Complex Matrix MeasureTheory
open scoped Matrix InnerProductSpace ENNReal Topology
noncomputable section

lemma sl2c_inv_val (A : SL2C) : (A⁻¹).1 = Matrix.adjugate A.1 := by
  have h1 : A.1 * Matrix.adjugate A.1 = 1 := by rw [Matrix.mul_adjugate, A.2, one_smul]
  calc (A⁻¹).1 = (A⁻¹).1 * (A.1 * Matrix.adjugate A.1) := by rw [h1, Matrix.mul_one]
    _ = ((A⁻¹).1 * A.1) * Matrix.adjugate A.1 := (Matrix.mul_assoc _ _ _).symm
    _ = Matrix.adjugate A.1 := by rw [show (A⁻¹).1 * A.1 = 1 from congr_arg Subtype.val (inv_mul_cancel A), Matrix.one_mul]

lemma sl2c_neg_one_inv : (-1 : SL2C)⁻¹ = -1 :=
  inv_eq_of_mul_eq_one_left (Subtype.ext (by change (-1 : Matrix (Fin 2) (Fin 2) ℂ) * (-1) = 1; simp))

/-! ### Section 1: Trivial 1D Rep & Impossibility of Nontrivial Finite-Dim Unitary `SL(2, ℂ)` Reps -/

/-- Trivial 1D unitary representation of `PoincareCover` on `ℂ` (zero-momentum vacuum sector). -/
def wignerZeroTrivialRep : PoincareCover →* (ℂ →ₗᵢ[ℂ] ℂ) where
  toFun _ := LinearIsometry.id
  map_one' := rfl
  map_mul' _ _ := rfl

private def upperUnip (z : ℂ) : SL2C := ⟨!![1, z; 0, 1], by rw [Matrix.det_fin_two]; simp⟩
private def lowerUnip (z : ℂ) : SL2C := ⟨!![1, 0; z, 1], by rw [Matrix.det_fin_two]; simp⟩
private def diagSL2 (a : ℂ) (ha : a ≠ 0) : SL2C := ⟨!![a, 0; 0, a⁻¹], by rw [Matrix.det_fin_two]; simp [ha]⟩

private lemma upperUnip_zero : upperUnip 0 = 1 := Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [upperUnip])
private lemma lowerUnip_zero : lowerUnip 0 = 1 := Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [lowerUnip])
private lemma continuous_upperUnip : Continuous upperUnip := continuous_induced_rng.mpr <| continuous_pi fun i => continuous_pi fun j => by
  fin_cases i <;> fin_cases j <;> [exact continuous_const; exact continuous_id; exact continuous_const; exact continuous_const]
private lemma continuous_lowerUnip : Continuous lowerUnip := continuous_induced_rng.mpr <| continuous_pi fun i => continuous_pi fun j => by
  fin_cases i <;> fin_cases j <;> [exact continuous_const; exact continuous_const; exact continuous_id; exact continuous_const]

private lemma upperUnip_conj (a : ℂ) (ha : a ≠ 0) (z : ℂ) :
    upperUnip (a ^ 2 * z) * diagSL2 a ha = diagSL2 a ha * upperUnip z := Subtype.ext <| by
  change (upperUnip (a ^ 2 * z)).1 * (diagSL2 a ha).1 = (diagSL2 a ha).1 * (upperUnip z).1
  ext i j; fin_cases i <;> fin_cases j <;> simp [upperUnip, diagSL2, Matrix.mul_apply, Fin.sum_univ_two]; field_simp [ha]

private lemma lowerUnip_conj (a : ℂ) (ha : a ≠ 0) (z : ℂ) :
    lowerUnip (a ^ 2 * z) * diagSL2 a⁻¹ (inv_ne_zero ha) = diagSL2 a⁻¹ (inv_ne_zero ha) * lowerUnip z := Subtype.ext <| by
  change (lowerUnip (a ^ 2 * z)).1 * (diagSL2 a⁻¹ (inv_ne_zero ha)).1 = (diagSL2 a⁻¹ (inv_ne_zero ha)).1 * (lowerUnip z).1
  ext i j; fin_cases i <;> fin_cases j <;> simp [lowerUnip, diagSL2, Matrix.mul_apply, Fin.sum_univ_two]; field_simp [ha]

/-- **No Nontrivial Finite-Dimensional Continuous Unitary Representation of `SL(2, ℂ)`:**
Every finite-dimensional strongly continuous unitary representation of `SL(2, ℂ)` is trivial. -/
theorem sl2c_finite_dim_unitary_trivial {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (ρ : SL2C →* (E →ₗᵢ[ℂ] E)) (hcont : ∀ v : E, Continuous fun A : SL2C => ρ A v) (A : SL2C) :
    ρ A = 1 := by
  let b := stdOrthonormalBasis ℂ E
  have hnorm_bound (S : E →ₗᵢ[ℂ] E) (w : E) : ‖S w - w‖ ≤ (∑ i, ‖S (b i) - b i‖) * ‖w‖ := by
    have hw : w = ∑ i, ⟪b i, w⟫_ℂ • b i := (b.sum_repr' w).symm
    have hdiff : S w - w = ∑ i, ⟪b i, w⟫_ℂ • (S (b i) - b i) := by
      conv_lhs => rw [hw]
      rw [map_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_sub]
    rw [hdiff, Finset.sum_mul]
    exact (norm_sum_le _ _).trans <| Finset.sum_le_sum fun i _ => by
      rw [norm_smul, mul_comm (‖S (b i) - b i‖)]
      exact mul_le_mul_of_nonneg_right ((norm_inner_le_norm (b i) w).trans (by rw [b.orthonormal.1 i, one_mul])) (norm_nonneg _)
  have hkill (u : ℂ → SL2C) (hu0 : u 0 = 1) (huc : Continuous u)
      (hconj : ∀ (n : ℕ) (z : ℂ), ∃ D : SL2C, u ((((n + 1 : ℝ) : ℂ)⁻¹) ^ 2 * z) * D = D * u z) (z : ℂ) :
      ρ (u z) = 1 := by
    ext v; refine sub_eq_zero.mp (norm_le_zero_iff.mp ?_)
    have hseq : ∀ n : ℕ, ‖ρ (u z) v - v‖ ≤ (∑ i, ‖ρ (u ((((n + 1 : ℝ) : ℂ)⁻¹) ^ 2 * z)) (b i) - b i‖) * ‖v‖ := fun n => by
      obtain ⟨D, hD⟩ := hconj n z
      have hcomm : ρ (u ((((n + 1 : ℝ) : ℂ)⁻¹) ^ 2 * z)) (ρ D v) = ρ D (ρ (u z) v) := by
        simpa [map_mul] using congr_arg (fun f : E →ₗᵢ[ℂ] E => f v) (congr_arg ρ hD)
      calc ‖ρ (u z) v - v‖ = ‖ρ D (ρ (u z) v - v)‖ := ((ρ D).norm_map _).symm
        _ = ‖ρ (u ((((n + 1 : ℝ) : ℂ)⁻¹) ^ 2 * z)) (ρ D v) - ρ D v‖ := by rw [map_sub, hcomm]
        _ ≤ (∑ i, ‖ρ (u ((((n + 1 : ℝ) : ℂ)⁻¹) ^ 2 * z)) (b i) - b i‖) * ‖ρ D v‖ := hnorm_bound _ _
        _ = (∑ i, ‖ρ (u ((((n + 1 : ℝ) : ℂ)⁻¹) ^ 2 * z)) (b i) - b i‖) * ‖v‖ := by rw [(ρ D).norm_map]
    have htend_z : Filter.Tendsto (fun n : ℕ => (((n + 1 : ℝ) : ℂ)⁻¹) ^ 2 * z) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (((Complex.continuous_ofReal.tendsto 0).comp h1).pow 2).mul_const z
    have htend_rhs : Filter.Tendsto (fun n : ℕ => (∑ i, ‖ρ (u ((((n + 1 : ℝ) : ℂ)⁻¹) ^ 2 * z)) (b i) - b i‖) * ‖v‖)
        Filter.atTop (nhds 0) := by
      have hsum : Filter.Tendsto (fun n : ℕ => ∑ i, ‖ρ (u ((((n + 1 : ℝ) : ℂ)⁻¹) ^ 2 * z)) (b i) - b i‖)
          Filter.atTop (nhds (∑ _ : Fin (Module.finrank ℂ E), (0 : ℝ))) :=
        tendsto_finsetSum Finset.univ fun i _ => by
          have hc : Continuous fun w : ℂ => ‖ρ (u w) (b i) - b i‖ := (((hcont (b i)).comp huc).sub continuous_const).norm
          have hval : ‖ρ (u 0) (b i) - b i‖ = 0 := by rw [hu0, map_one]; simp
          simpa [Function.comp_def, hval] using hc.continuousAt.tendsto.comp htend_z
      simpa using hsum.mul_const ‖v‖
    exact ge_of_tendsto' htend_rhs hseq
  have hU : ∀ z, ρ (upperUnip z) = 1 := hkill upperUnip upperUnip_zero continuous_upperUnip fun n z =>
    ⟨diagSL2 (((n + 1 : ℝ) : ℂ)⁻¹) (inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))), upperUnip_conj _ _ z⟩
  have hL : ∀ z, ρ (lowerUnip z) = 1 := hkill lowerUnip lowerUnip_zero continuous_lowerUnip fun n z =>
    let ha : (((n + 1 : ℝ) : ℂ)⁻¹) ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
    ⟨diagSL2 ((((n + 1 : ℝ) : ℂ)⁻¹)⁻¹) (inv_ne_zero ha), lowerUnip_conj _ ha z⟩
  have hinv : ∀ B, ρ B = 1 → ρ B⁻¹ = 1 := fun B hB => by
    have := congr_arg (ρ B⁻¹ * ·) hB; rw [mul_one, ← map_mul, inv_mul_cancel, map_one] at this; exact this.symm
  let W : SL2C := upperUnip 1 * lowerUnip (-1) * upperUnip 1
  have hW_val : W.1 = !![(0 : ℂ), 1; -1, 0] := by
    change ((upperUnip 1).1 * (lowerUnip (-1)).1) * (upperUnip 1).1 = _
    ext i j; fin_cases i <;> fin_cases j <;> simp [upperUnip, lowerUnip, Matrix.mul_apply, Fin.sum_univ_two]
  have hW : ρ W = 1 := by simp [W, map_mul, hU, hL]
  have hD : ∀ (a : ℂ) (ha : a ≠ 0), ρ (diagSL2 a ha) = 1 := fun a ha => by
    have heq : diagSL2 a ha = upperUnip a * lowerUnip (-a⁻¹) * upperUnip a * W⁻¹ := by
      apply Subtype.ext
      change (diagSL2 a ha).1 = (((upperUnip a).1 * (lowerUnip (-a⁻¹)).1) * (upperUnip a).1) * (W⁻¹).1
      rw [sl2c_inv_val, hW_val]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [diagSL2, upperUnip, lowerUnip, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, ha]
    rw [heq, map_mul, map_mul, map_mul, hU, hL, hinv W hW]; simp
  have hnonzero : ∀ B : SL2C, B.1 0 0 ≠ 0 → ρ B = 1 := fun B h00 => by
    have hdet : B.1 0 0 * B.1 1 1 - B.1 0 1 * B.1 1 0 = 1 := by have h := B.2; rwa [Matrix.det_fin_two] at h
    have heq : B = lowerUnip (B.1 1 0 / B.1 0 0) * diagSL2 (B.1 0 0) h00 * upperUnip (B.1 0 1 / B.1 0 0) := by
      apply Subtype.ext; change B.1 = ((lowerUnip _).1 * (diagSL2 _ _).1) * (upperUnip _).1
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [lowerUnip, diagSL2, upperUnip, Matrix.mul_apply, Fin.sum_univ_two, h00]
      · field_simp [h00]
      · field_simp [h00]; linear_combination hdet
    rw [heq, map_mul, map_mul, hL, hD, hU]; simp
  by_cases h00 : A.1 0 0 ≠ 0
  · exact hnonzero A h00
  · push Not at h00
    have h10 : (W * A).1 0 0 ≠ 0 := by
      have hdet : -(A.1 0 1 * A.1 1 0) = 1 := by have h := A.2; rw [Matrix.det_fin_two, h00, zero_mul, zero_sub] at h; exact h
      have hWA00 : (W * A).1 0 0 = A.1 1 0 := by
        change (W.1 * A.1) 0 0 = _; rw [hW_val]; simp [Matrix.mul_apply, Fin.sum_univ_two]
      rw [hWA00]; intro h; rw [h, mul_zero, neg_zero] at hdet; norm_num at hdet
    have hWA : ρ (W * A) = 1 := hnonzero (W * A) h10
    have heq : A = W⁻¹ * (W * A) := by group
    rw [heq, map_mul, hinv W hW, hWA, one_mul]

/-! ### Section 2: Infinite-Dimensional Unitary Principal-Series Representation of `SL(2, ℂ)` -/

/-- Genuine separable Hilbert space `L²(ℂ, volume)` carrying the `SL(2, ℂ)` principal series. -/
abbrev SL2CPrincipalSeriesL2 := MeasureTheory.Lp ℂ 2 (volume : Measure ℂ)

/-- Möbius denominator `c z + d`, fractional linear action `(a z + b)/(c z + d)`, and domain `{z | c z + d ≠ 0}`. -/
def mobiusDenom (A : SL2C) (z : ℂ) : ℂ := A.1 1 0 * z + A.1 1 1
def mobiusAct (A : SL2C) (z : ℂ) : ℂ := (A.1 0 0 * z + A.1 0 1) / mobiusDenom A z
def mobiusDom (A : SL2C) : Set ℂ := {z : ℂ | mobiusDenom A z ≠ 0}

private lemma isOpen_mobiusDom (A : SL2C) : IsOpen (mobiusDom A) :=
  isOpen_ne.preimage ((continuous_const.mul continuous_id).add continuous_const)

private lemma volume_compl_mobiusDom (A : SL2C) : (volume : Measure ℂ) (mobiusDom A)ᶜ = 0 := by
  by_cases hc : A.1 1 0 = 0
  · have hd : A.1 1 1 ≠ 0 := by
      have hdet := A.2; rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
      exact right_ne_zero_of_mul_eq_one hdet
    have hempty : (mobiusDom A)ᶜ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun z hz => by
      simp [mobiusDom, mobiusDenom, hc, hd] at hz
    rw [hempty, measure_empty]
  · have hsing : (mobiusDom A)ᶜ = {-(A.1 1 1) / A.1 1 0} := by
      ext z; simp only [Set.mem_compl_iff, mobiusDom, Set.mem_ofPred_eq, not_not, mobiusDenom, Set.mem_singleton_iff]
      exact ⟨fun h => by field_simp [hc]; linear_combination h, fun h => by rw [h, mul_div_cancel₀ _ hc]; ring⟩
    rw [hsing]; exact measure_singleton _

private lemma mobius_inv_mem_and_cancel (A : SL2C) {z : ℂ} (hz : z ∈ mobiusDom A) :
    mobiusAct A z ∈ mobiusDom A⁻¹ ∧ mobiusAct A⁻¹ (mobiusAct A z) = z := by
  have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by have h := A.2; rwa [Matrix.det_fin_two] at h
  have hne : A.1 1 0 * z + A.1 1 1 ≠ 0 := hz
  have hden : mobiusDenom A⁻¹ (mobiusAct A z) = (mobiusDenom A z)⁻¹ := by
    simp only [mobiusDenom, mobiusAct, sl2c_inv_val, Matrix.adjugate_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hne]; linear_combination hdet
  refine ⟨by rw [mobiusDom, Set.mem_ofPred_eq, hden]; exact inv_ne_zero hz, ?_⟩
  rw [mobiusAct, hden, div_inv_eq_mul]; simp only [mobiusAct, mobiusDenom, sl2c_inv_val, Matrix.adjugate_fin_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hne' : z * A.1 1 0 + A.1 1 1 ≠ 0 := by rwa [mul_comm]
  field_simp [hne, hne']; linear_combination z * hdet

private lemma mobius_bijOn (A : SL2C) : Set.BijOn (mobiusAct A) (mobiusDom A) (mobiusDom A⁻¹) :=
  ⟨fun _ hz => (mobius_inv_mem_and_cancel A hz).1,
   fun _ hx _ hy h => by rw [← (mobius_inv_mem_and_cancel A hx).2, ← (mobius_inv_mem_and_cancel A hy).2, h],
   fun w hw => ⟨mobiusAct A⁻¹ w, by simpa using (mobius_inv_mem_and_cancel A⁻¹ hw).1,
     by simpa using (mobius_inv_mem_and_cancel A⁻¹ hw).2⟩⟩

private lemma mobius_mul (A B : SL2C) {z : ℂ} (hz : z ∈ mobiusDom B) (hBz : mobiusAct B z ∈ mobiusDom A) :
    mobiusDenom (A * B) z = mobiusDenom A (mobiusAct B z) * mobiusDenom B z ∧
    mobiusAct (A * B) z = mobiusAct A (mobiusAct B z) := by
  have hne : B.1 1 0 * z + B.1 1 1 ≠ 0 := hz
  have h1 : mobiusDenom (A * B) z = mobiusDenom A (mobiusAct B z) * mobiusDenom B z := by
    change (A.1 * B.1) 1 0 * z + (A.1 * B.1) 1 1 = _
    simp only [mobiusDenom, mobiusAct, Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hne]; ring
  refine ⟨h1, ?_⟩
  have hne2 : mobiusDenom A (mobiusAct B z) ≠ 0 := hBz
  change ((A.1 * B.1) 0 0 * z + (A.1 * B.1) 0 1) / mobiusDenom (A * B) z = _
  rw [h1]; simp only [mobiusAct, mobiusDenom, Matrix.mul_apply, Fin.sum_univ_two] at hne2 ⊢
  field_simp [hne, hne2]; ring

private lemma det_complex_toSpanSingleton_real (w : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ w).restrictScalars ℝ).det = ‖w‖ ^ 2 := by
  let L : ℂ →ₗ[ℝ] ℂ := ((ContinuousLinearMap.toSpanSingleton ℂ w).restrictScalars ℝ).toLinearMap
  change L.det = ‖w‖ ^ 2
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  have h00 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L 0 0 = w.re := by simp [L, LinearMap.toMatrix_apply, Complex.basisOneI]
  have h10 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L 1 0 = w.im := by simp [L, LinearMap.toMatrix_apply, Complex.basisOneI]
  have h01 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L 0 1 = -w.im := by simp [L, LinearMap.toMatrix_apply, Complex.basisOneI]
  have h11 : LinearMap.toMatrix Complex.basisOneI Complex.basisOneI L 1 1 = w.re := by simp [L, LinearMap.toMatrix_apply, Complex.basisOneI]
  rw [h00, h10, h01, h11, Complex.sq_norm, Complex.normSq_apply]; ring

private lemma hasDerivAt_mobiusAct (A : SL2C) {z : ℂ} (hz : z ∈ mobiusDom A) :
    HasDerivAt (mobiusAct A) ((mobiusDenom A z) ^ 2)⁻¹ z := by
  have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by have h := A.2; rwa [Matrix.det_fin_two] at h
  have hnum : HasDerivAt (fun x : ℂ => A.1 0 0 * x + A.1 0 1) (A.1 0 0) z := by
    simpa using ((hasDerivAt_id z).const_mul (A.1 0 0)).add_const (A.1 0 1)
  have hden : HasDerivAt (fun x : ℂ => A.1 1 0 * x + A.1 1 1) (A.1 1 0) z := by
    simpa using ((hasDerivAt_id z).const_mul (A.1 1 0)).add_const (A.1 1 1)
  have hdiv : HasDerivAt (mobiusAct A) ((A.1 0 0 * (A.1 1 0 * z + A.1 1 1) - (A.1 0 0 * z + A.1 0 1) * A.1 1 0) /
      (A.1 1 0 * z + A.1 1 1) ^ 2) z := hnum.div hden hz
  convert hdiv using 1
  have hne : A.1 1 0 * z + A.1 1 1 ≠ 0 := hz
  simp only [mobiusDenom]; field_simp [hne]; linear_combination -hdet

private lemma lintegral_mobius_change (A : SL2C) (g : ℂ → ℝ≥0∞) :
    ∫⁻ z, ENNReal.ofReal (((‖mobiusDenom A z‖ ^ 2)⁻¹) ^ 2) * g (mobiusAct A z) ∂(volume : Measure ℂ) =
      ∫⁻ w, g w ∂(volume : Measure ℂ) := by
  have hdom : ∀ s : Set ℂ, (volume : Measure ℂ) sᶜ = 0 → ∀ f : ℂ → ℝ≥0∞, ∫⁻ x in s, f x ∂volume = ∫⁻ x, f x ∂volume :=
    fun s hs f => (setLIntegral_congr (MeasureTheory.ae_eq_univ.mpr hs)).trans (setLIntegral_univ f)
  rw [← hdom (mobiusDom A) (volume_compl_mobiusDom A), ← hdom (mobiusDom A⁻¹) (volume_compl_mobiusDom A⁻¹),
    ← (mobius_bijOn A).image_eq, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume (isOpen_mobiusDom A).measurableSet
    (fun z hz => ((hasDerivAt_mobiusAct A hz).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt) (mobius_bijOn A).injOn g]
  refine setLIntegral_congr_fun (isOpen_mobiusDom A).measurableSet fun z _ => ?_
  rw [det_complex_toSpanSingleton_real, abs_of_nonneg (sq_nonneg _), norm_inv, norm_pow, inv_pow, sq]

private lemma qmp_mobiusAct (A : SL2C) : Measure.QuasiMeasurePreserving (mobiusAct A) (volume : Measure ℂ) volume := by
  have hmeas : Measurable (mobiusAct A) :=
    ((measurable_const.mul measurable_id).add measurable_const).div ((measurable_const.mul measurable_id).add measurable_const)
  refine ⟨hmeas, Measure.AbsolutelyContinuous.mk fun s hs h0 => ?_⟩
  have hlint : ∫⁻ z, ENNReal.ofReal (((‖mobiusDenom A z‖ ^ 2)⁻¹) ^ 2) * s.indicator (fun _ => (1 : ℝ≥0∞)) (mobiusAct A z) ∂volume = 0 := by
    rw [lintegral_mobius_change A, lintegral_indicator hs, lintegral_one, Measure.restrict_apply_univ, h0]
  have hmeas_w : Measurable fun z : ℂ => ENNReal.ofReal (((‖mobiusDenom A z‖ ^ 2)⁻¹) ^ 2) :=
    ((((continuous_norm.comp ((continuous_const.mul continuous_id).add continuous_const)).measurable.pow_const 2).inv).pow_const 2).ennreal_ofReal
  have hae : ∀ᵐ z ∂(volume : Measure ℂ),
      ENNReal.ofReal (((‖mobiusDenom A z‖ ^ 2)⁻¹) ^ 2) * s.indicator (fun _ => (1 : ℝ≥0∞)) (mobiusAct A z) = 0 :=
    (lintegral_eq_zero_iff (hmeas_w.mul ((measurable_const.indicator hs).comp hmeas))).mp hlint
  have hae_dom : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ mobiusDom A := by rw [ae_iff]; exact volume_compl_mobiusDom A
  rw [Measure.map_apply hmeas hs]
  have hzero_set := ae_iff.mp (hae.and hae_dom)
  refine measure_mono_null (fun z hz => ?_) hzero_set; intro hgood
  have hpos : ENNReal.ofReal (((‖mobiusDenom A z‖ ^ 2)⁻¹) ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (by positivity [norm_pos_iff.mpr hgood.2])).ne'
  have hzero := hgood.1; rw [Set.indicator_of_mem (Set.mem_preimage.mp hz), mul_one] at hzero; exact hpos hzero

/-- Principal-series character `w ↦ |w|^{-2 + i ν} (w / |w|)^m` (0 at `w = 0`). -/
def psChar (ν : ℝ) (m : ℤ) (w : ℂ) : ℂ :=
  if w = 0 then 0 else (((‖w‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * Complex.exp (I * ((ν * Real.log ‖w‖ : ℝ) : ℂ)) * (w / (‖w‖ : ℂ)) ^ m

private lemma psChar_norm (ν : ℝ) (m : ℤ) {w : ℂ} (hw : w ≠ 0) : ‖psChar ν m w‖ = (‖w‖ ^ 2)⁻¹ := by
  have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  simp only [psChar, hw, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),
    show ‖Complex.exp (I * ((ν * Real.log ‖w‖ : ℝ) : ℂ))‖ = 1 by rw [mul_comm, Complex.norm_exp_ofReal_mul_I],
    norm_zpow, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w), div_self hnw, _root_.one_zpow, mul_one]

private lemma psChar_mul (ν : ℝ) (m : ℤ) {w₁ w₂ : ℂ} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) :
    psChar ν m (w₁ * w₂) = psChar ν m w₁ * psChar ν m w₂ := by
  have hnw₁ : ‖w₁‖ ≠ 0 := norm_ne_zero_iff.mpr hw₁; have hnw₂ : ‖w₂‖ ≠ 0 := norm_ne_zero_iff.mpr hw₂
  simp only [psChar, mul_ne_zero hw₁ hw₂, hw₁, hw₂, ↓reduceIte, norm_mul, mul_pow, mul_inv,
    Real.log_mul hnw₁ hnw₂, Complex.ofReal_mul, mul_add, Complex.ofReal_add, Complex.exp_add]
  rw [show w₁ * w₂ / ((‖w₁‖ : ℂ) * (‖w₂‖ : ℂ)) = (w₁ / (‖w₁‖ : ℂ)) * (w₂ / (‖w₂‖ : ℂ)) by ring, mul_zpow]; ring

private lemma measurable_psChar (ν : ℝ) (m : ℤ) : Measurable (psChar ν m) := by
  have hzpow : Measurable fun z : ℂ => z ^ m := by
    cases m with | ofNat n => exact measurable_id.pow_const n | negSucc n => simp only [zpow_negSucc]; exact (measurable_id.pow_const (n + 1)).inv
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  have hnorm : Measurable fun w : ℂ => ‖w‖ := continuous_norm.measurable
  exact ((Complex.continuous_ofReal.measurable.comp ((hnorm.pow_const 2).inv)).mul
    (Complex.continuous_exp.measurable.comp (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_const.mul (Real.measurable_log.comp hnorm)))))).mul
    (hzpow.comp (measurable_id.div (Complex.continuous_ofReal.measurable.comp hnorm)))

private lemma ps_eLpNorm_eq (ν : ℝ) (m : ℤ) (A : SL2C) (φ : SL2CPrincipalSeriesL2) :
    eLpNorm (fun z => psChar ν m (mobiusDenom A⁻¹ z) * φ (mobiusAct A⁻¹ z)) 2 (volume : Measure ℂ) = eLpNorm φ 2 volume := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  congr 1; simp only [ENNReal.toReal_ofNat]
  have hae : (fun z => ‖psChar ν m (mobiusDenom A⁻¹ z) * φ (mobiusAct A⁻¹ z)‖ₑ ^ (2 : ℝ)) =ᵐ[volume]
      fun z => ENNReal.ofReal (((‖mobiusDenom A⁻¹ z‖ ^ 2)⁻¹) ^ 2) * ‖φ (mobiusAct A⁻¹ z)‖ₑ ^ (2 : ℝ) := by
    have hdom : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ mobiusDom A⁻¹ := by rw [ae_iff]; exact volume_compl_mobiusDom A⁻¹
    filter_upwards [hdom] with z hz
    rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ofReal_norm, psChar_norm ν m hz,
      ENNReal.rpow_two, ← ENNReal.ofReal_pow (inv_nonneg.mpr (sq_nonneg _)), ENNReal.rpow_two]
  rw [lintegral_congr_ae hae]; exact lintegral_mobius_change A⁻¹ (fun w => ‖φ w‖ₑ ^ (2 : ℝ))

private lemma memLp_ps (ν : ℝ) (m : ℤ) (A : SL2C) (φ : SL2CPrincipalSeriesL2) :
    MemLp (fun z => psChar ν m (mobiusDenom A⁻¹ z) * φ (mobiusAct A⁻¹ z)) 2 (volume : Measure ℂ) := by
  refine ⟨((measurable_psChar ν m).comp ((measurable_const.mul measurable_id).add measurable_const)).aestronglyMeasurable.mul
    ((Lp.aestronglyMeasurable φ).comp_quasiMeasurePreserving (qmp_mobiusAct A⁻¹)), ?_⟩
  rw [ps_eLpNorm_eq]; exact Lp.eLpNorm_lt_top φ

/-- **Unitary Principal-Series Representation of `SL(2, ℂ)` on `L²(ℂ, volume)`** with continuous
parameter `ν : ℝ` and integer helicity/spin parameter `m : ℤ`. -/
def sl2cPrincipalSeriesOp (ν : ℝ) (m : ℤ) (A : SL2C) : SL2CPrincipalSeriesL2 →ₗᵢ[ℂ] SL2CPrincipalSeriesL2 where
  toLinearMap :=
    { toFun := fun φ => (memLp_ps ν m A φ).toLp _
      map_add' := fun φ₁ φ₂ => by
        let f₁ := (memLp_ps ν m A φ₁).toLp _; let f₂ := (memLp_ps ν m A φ₂).toLp _; apply Lp.ext
        filter_upwards [(memLp_ps ν m A (φ₁ + φ₂)).coeFn_toLp, (memLp_ps ν m A φ₁).coeFn_toLp,
          (memLp_ps ν m A φ₂).coeFn_toLp, (qmp_mobiusAct A⁻¹).ae_eq_comp (Lp.coeFn_add φ₁ φ₂), Lp.coeFn_add f₁ f₂]
          with z h12 h1 h2 ha1 ha2
        simp only [Function.comp_apply, Pi.add_apply] at ha1 ha2
        change ((memLp_ps ν m A (φ₁ + φ₂)).toLp _) z = (f₁ + f₂) z; rw [h12, ha2, ha1, mul_add, h1, h2]
      map_smul' := fun c φ => by
        let f := (memLp_ps ν m A φ).toLp _; apply Lp.ext
        filter_upwards [(memLp_ps ν m A (c • φ)).coeFn_toLp, (memLp_ps ν m A φ).coeFn_toLp,
          (qmp_mobiusAct A⁻¹).ae_eq_comp (Lp.coeFn_smul c φ), Lp.coeFn_smul c f] with z h1 h2 hs1 hs2
        simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at hs1 hs2
        change ((memLp_ps ν m A (c • φ)).toLp _) z = (c • f) z; rw [h1, hs2, hs1, h2]; ring }
  norm_map' φ := by
    change ‖(memLp_ps ν m A φ).toLp _‖ = ‖φ‖; rw [Lp.norm_toLp, Lp.norm_def, ps_eLpNorm_eq]

def sl2cPrincipalSeriesRep (ν : ℝ) (m : ℤ) : SL2C →* (SL2CPrincipalSeriesL2 →ₗᵢ[ℂ] SL2CPrincipalSeriesL2) where
  toFun := sl2cPrincipalSeriesOp ν m
  map_one' := LinearIsometry.ext fun φ => Lp.ext <| by
    filter_upwards [(memLp_ps ν m 1 φ).coeFn_toLp] with z hz
    change ((memLp_ps ν m 1 φ).toLp _) z = φ z; rw [hz]
    have hden : mobiusDenom (1 : SL2C)⁻¹ z = 1 := by simp [mobiusDenom]
    have hact : mobiusAct (1 : SL2C)⁻¹ z = z := by simp [mobiusAct, mobiusDenom]
    rw [hden, hact]; simp [psChar]
  map_mul' A B := LinearIsometry.ext fun φ => Lp.ext <| by
    have hdomA : ∀ᵐ z ∂(volume : Measure ℂ), z ∈ mobiusDom A⁻¹ := by rw [ae_iff]; exact volume_compl_mobiusDom A⁻¹
    have hdomB : ∀ᵐ z ∂(volume : Measure ℂ), mobiusAct A⁻¹ z ∈ mobiusDom B⁻¹ :=
      (qmp_mobiusAct A⁻¹).ae (by rw [ae_iff]; exact volume_compl_mobiusDom B⁻¹)
    filter_upwards [(memLp_ps ν m (A * B) φ).coeFn_toLp, (memLp_ps ν m A (sl2cPrincipalSeriesOp ν m B φ)).coeFn_toLp,
      (qmp_mobiusAct A⁻¹).ae_eq_comp (memLp_ps ν m B φ).coeFn_toLp, hdomA, hdomB] with z hAB hA hB hzA hzB
    change ((memLp_ps ν m (A * B) φ).toLp _) z = ((memLp_ps ν m A (sl2cPrincipalSeriesOp ν m B φ)).toLp _) z
    simp only [Function.comp_apply] at hB
    rw [hAB, hA]; change _ = _ * ((memLp_ps ν m B φ).toLp _) (mobiusAct A⁻¹ z); rw [hB, _root_.mul_inv_rev]
    obtain ⟨hd, ha⟩ := mobius_mul B⁻¹ A⁻¹ hzA hzB
    rw [hd, ha, psChar_mul ν m hzB hzA]; ring

/-- Induced zero-momentum ($p = 0$) principal-series unitary `PoincareCover` representation. -/
def wignerZeroPrincipalSeriesRep (ν : ℝ) (m : ℤ) :
    PoincareCover →* (SL2CPrincipalSeriesL2 →ₗᵢ[ℂ] SL2CPrincipalSeriesL2) :=
  (sl2cPrincipalSeriesRep ν m).comp poincareToSL2C

theorem wignerZeroPrincipalSeriesRep_trans (ν : ℝ) (m : ℤ) (a : Momentum) :
    wignerZeroPrincipalSeriesRep ν m (poincareTrans a) = 1 := by
  change sl2cPrincipalSeriesRep ν m 1 = 1; exact map_one _

theorem wignerZeroPrincipalSeriesRep_neg_one (ν : ℝ) (m : ℤ) (ψ : SL2CPrincipalSeriesL2) :
    wignerZeroPrincipalSeriesRep ν m (poincareRot (-1)) ψ = ((-1 : ℂ) ^ m) • ψ := by
  apply Lp.ext
  filter_upwards [(memLp_ps ν m (-1) ψ).coeFn_toLp, Lp.coeFn_smul ((-1 : ℂ) ^ m) ψ] with z hz hs
  rw [hs, Pi.smul_apply, smul_eq_mul]
  change ((memLp_ps ν m (-1) ψ).toLp _) z = _; rw [hz, sl2c_neg_one_inv]
  have hden : mobiusDenom (-1 : SL2C) z = -1 := by simp [mobiusDenom]
  have hact : mobiusAct (-1 : SL2C) z = z := by simp [mobiusAct, mobiusDenom]
  rw [hden, hact]; simp [psChar]

/-- Every principal-series representation `sl2cPrincipalSeriesRep ν m` is genuinely nontrivial
(and hence infinite-dimensional by `sl2c_finite_dim_unitary_trivial`). -/
theorem sl2cPrincipalSeriesRep_nontrivial (ν : ℝ) (m : ℤ) : ∃ A : SL2C, sl2cPrincipalSeriesRep ν m A ≠ 1 := by
  refine ⟨upperUnip 1, fun h1 => ?_⟩
  let B : Set ℂ := Metric.ball 0 (1 / 4)
  have hmem : MemLp (B.indicator fun _ => (1 : ℂ)) 2 (volume : Measure ℂ) :=
    memLp_indicator_const 2 measurableSet_ball (1 : ℂ)
      (Or.inr ((measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall (0 : ℂ) (1 / 4)).measure_lt_top).ne)
  let ψ : SL2CPrincipalSeriesL2 := hmem.toLp _
  have heq : sl2cPrincipalSeriesRep ν m (upperUnip 1) ψ = ψ := by rw [h1]; rfl
  have hae : (fun z => psChar ν m (mobiusDenom (upperUnip 1)⁻¹ z) * ψ (mobiusAct (upperUnip 1)⁻¹ z)) =ᵐ[volume] ψ := by
    have := (memLp_ps ν m (upperUnip 1) ψ).coeFn_toLp
    rw [show (memLp_ps ν m (upperUnip 1) ψ).toLp _ = ψ from heq] at this; exact this.symm
  have hnull : (volume : Measure ℂ) B = 0 := by
    have hzero_set := ae_iff.mp ((hae.and hmem.coeFn_toLp).and ((qmp_mobiusAct (upperUnip 1)⁻¹).ae_eq_comp hmem.coeFn_toLp))
    refine measure_mono_null (fun z hz => ?_) hzero_set; intro hgood
    rcases hgood with ⟨⟨hact, hψ⟩, hψ_shift⟩
    have hinv1 : (upperUnip 1)⁻¹ = upperUnip (-1) := inv_eq_of_mul_eq_one_left (Subtype.ext <| by
      change (upperUnip (-1)).1 * (upperUnip 1).1 = 1
      ext i j; fin_cases i <;> fin_cases j <;> simp [upperUnip, Matrix.mul_apply, Fin.sum_univ_two])
    have hden : mobiusDenom (upperUnip 1)⁻¹ z = 1 := by rw [hinv1]; simp [mobiusDenom, upperUnip]
    have hmob : mobiusAct (upperUnip 1)⁻¹ z = z - 1 := by rw [hinv1]; simp [mobiusAct, mobiusDenom, upperUnip, sub_eq_add_neg]
    have hnot : z - 1 ∉ B := by
      simp only [B, Metric.mem_ball, dist_zero_right] at hz ⊢
      have := norm_sub_norm_le (1 : ℂ) z; rw [norm_sub_rev] at this; norm_num at this; linarith
    simp only [Function.comp_apply, hden, hmob] at hact hψ_shift
    rw [hψ, hψ_shift, Set.indicator_of_mem hz, Set.indicator_of_notMem hnot, mul_zero] at hact
    exact zero_ne_one hact
  exact (Metric.measure_ball_pos (volume : Measure ℂ) 0 (by norm_num)).ne' hnull

end
end EverythingIsALie.Spacetime.Wigner