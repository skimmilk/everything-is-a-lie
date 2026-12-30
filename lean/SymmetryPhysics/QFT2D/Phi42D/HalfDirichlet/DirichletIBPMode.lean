/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletIBPComplete
import SymmetryPhysics.QFT2D.Phi42D.GFFAndTorus.GaussianIBP

/-!
# Coordinate-Wise GFF Stein IBP on `posBox2D K` and Mode Derivatives of `dirWick`

Establishes coordinate-wise Gaussian integration by parts on `posBox2D K` and computes the exact
coordinate derivatives of `dirWick m K n f` (`n ≤ 3`, general `L¹` weight `f`), `dirWick m K 4 1`,
and `dirHDActionCutoff m K` with respect to mode `ω j` (`j ∈ posBox2D K`).
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-! ### 1. Coordinate-Wise GFF Stein's Lemma on `posBox2D K` -/

private def patchPosBox2D (K : ℕ) (j : ℤ × ℤ) (x : ℝ) (y : (posBox2D K).erase j → ℝ) : GFFSample :=
  fun k => if k = j then x else if hk : k ∈ (posBox2D K).erase j then y ⟨k, hk⟩ else 0

private lemma measurable_patchPosBox2D (K : ℕ) (j : ℤ × ℤ) :
    Measurable (fun p : ℝ × ((posBox2D K).erase j → ℝ) => patchPosBox2D K j p.1 p.2) := by
  refine measurable_pi_lambda _ fun k => ?_
  unfold patchPosBox2D
  by_cases h1 : k = j
  · simp only [h1, ↓reduceIte]; exact measurable_fst
  · simp only [h1, ↓reduceIte]
    by_cases h2 : k ∈ (posBox2D K).erase j
    · simp only [h2, ↓reduceDIte]; exact (measurable_pi_apply (⟨k, h2⟩ : {i // i ∈ (posBox2D K).erase j})).comp measurable_snd
    · simp only [h2, ↓reduceDIte]; exact measurable_const

private lemma patchPosBox2D_eq_update (K : ℕ) (j : ℤ × ℤ) (x : ℝ) (y : (posBox2D K).erase j → ℝ) :
    patchPosBox2D K j x y = Function.update (patchPosBox2D K j 0 y) j x := by
  ext k; unfold patchPosBox2D
  by_cases h : k = j
  · subst h; simp
  · simp [Function.update, h]

private lemma patchPosBox2D_agree (K : ℕ) (j : ℤ × ℤ) (ω : GFFSample)
    (k : ℤ × ℤ) (hk : k ∈ posBox2D K) :
    patchPosBox2D K j (ω j) (fun i : (posBox2D K).erase j => ω i.1) k = ω k := by
  unfold patchPosBox2D
  by_cases h : k = j
  · subst h; simp
  · have hmem : k ∈ (posBox2D K).erase j := Finset.mem_erase.mpr ⟨h, hk⟩
    simp [h, hmem]

/-- Coordinate-wise GFF Stein's lemma on `posBox2D K`. -/
theorem gffMeasure_stein_ibp_posBox2D (m : ℝ) (hm : 0 < m) (K : ℕ) {j : ℤ × ℤ} (_hj : j ∈ posBox2D K)
    {F F' : GFFSample → ℝ} (hF_meas : Measurable F) (hF'_meas : Measurable F')
    (hF_dep : ∀ ω₁ ω₂, (∀ k ∈ posBox2D K, ω₁ k = ω₂ k) → F ω₁ = F ω₂)
    (hF'_dep : ∀ ω₁ ω₂, (∀ k ∈ posBox2D K, ω₁ k = ω₂ k) → F' ω₁ = F' ω₂)
    (hderiv : ∀ ω t, HasDerivAt (fun s => F (Function.update ω j s)) (F' (Function.update ω j t)) t)
    (hcont' : ∀ ω, Continuous (fun t => F' (Function.update ω j t)))
    (hpoly : ∀ ω, ∃ C ≥ 0, ∃ d : ℕ, ∀ t,
      |F (Function.update ω j t)| ≤ C * (1 + |t|) ^ d ∧ |F' (Function.update ω j t)| ≤ C * (1 + |t|) ^ d)
    (hF_int : Integrable (fun ω => ω j * F ω) (gffMeasure m hm))
    (hF'_int : Integrable F' (gffMeasure m hm)) :
    ∫ ω, ω j * F ω ∂gffMeasure m hm = (gffEig m j)⁻¹ * ∫ ω, F' ω ∂gffMeasure m hm := by
  let μ := gffMeasure m hm
  let Y : GFFSample → ((posBox2D K).erase j → ℝ) := fun ω k => ω k.1
  have hY_meas : Measurable Y := measurable_pi_lambda _ fun k => measurable_pi_apply k.1
  have hind : IndepFun (fun ω : GFFSample => ω j) Y μ := by
    have hfin := (gff_iIndepFun m hm).indepFun_finset ({j} : Finset (ℤ × ℤ)) ((posBox2D K).erase j)
      (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase j _)) (fun _ => measurable_pi_apply _)
    exact hfin.comp (measurable_pi_apply ⟨j, Finset.mem_singleton_self j⟩) measurable_id
  have hmap_prod : μ.map (fun ω => (ω j, Y ω)) =
      (gaussianReal 0 (gffModeVar m hm j)).prod (μ.map Y) := by
    rw [← gffMeasure_map_eval m hm j]
    exact (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply j).aemeasurable hY_meas.aemeasurable).mp hind
  have : IsProbabilityMeasure (μ.map Y) := Measure.isProbabilityMeasure_map hY_meas.aemeasurable
  let Φ : ℝ × ((posBox2D K).erase j → ℝ) → ℝ := fun p => p.1 * F (patchPosBox2D K j p.1 p.2)
  let Ψ : ℝ × ((posBox2D K).erase j → ℝ) → ℝ := fun p => F' (patchPosBox2D K j p.1 p.2)
  have hΦ_meas : Measurable Φ := measurable_fst.mul (hF_meas.comp (measurable_patchPosBox2D K j))
  have hΨ_meas : Measurable Ψ := hF'_meas.comp (measurable_patchPosBox2D K j)
  have hΦ_eq : ∀ ω, Φ (ω j, Y ω) = ω j * F ω := fun ω => by
    simp only [Φ, Y]; congr 1; exact hF_dep _ _ (patchPosBox2D_agree K j ω)
  have hΨ_eq : ∀ ω, Ψ (ω j, Y ω) = F' ω := fun ω => hF'_dep _ _ (patchPosBox2D_agree K j ω)
  have hΦ_int_prod : Integrable Φ ((gaussianReal 0 (gffModeVar m hm j)).prod (μ.map Y)) := by
    rw [← hmap_prod, integrable_map_measure hΦ_meas.aestronglyMeasurable
      ((measurable_pi_apply j).prodMk hY_meas).aemeasurable]
    exact hF_int.congr (Eventually.of_forall fun ω => (hΦ_eq ω).symm)
  have hΨ_int_prod : Integrable Ψ ((gaussianReal 0 (gffModeVar m hm j)).prod (μ.map Y)) := by
    rw [← hmap_prod, integrable_map_measure hΨ_meas.aestronglyMeasurable
      ((measurable_pi_apply j).prodMk hY_meas).aemeasurable]
    exact hF'_int.congr (Eventually.of_forall fun ω => (hΨ_eq ω).symm)
  have hLHS : ∫ ω, ω j * F ω ∂μ = ∫ y, (∫ x, x * F (patchPosBox2D K j x y) ∂gaussianReal 0 (gffModeVar m hm j)) ∂(μ.map Y) := by
    calc ∫ ω, ω j * F ω ∂μ = ∫ ω, Φ (ω j, Y ω) ∂μ := integral_congr_ae (Eventually.of_forall fun ω => (hΦ_eq ω).symm)
      _ = ∫ p, Φ p ∂(μ.map (fun ω => (ω j, Y ω))) :=
          (integral_map ((measurable_pi_apply j).prodMk hY_meas).aemeasurable hΦ_meas.aestronglyMeasurable).symm
      _ = ∫ p, Φ p ∂((gaussianReal 0 (gffModeVar m hm j)).prod (μ.map Y)) := by rw [hmap_prod]
      _ = ∫ y, (∫ x, x * F (patchPosBox2D K j x y) ∂gaussianReal 0 (gffModeVar m hm j)) ∂(μ.map Y) :=
          integral_prod_symm Φ hΦ_int_prod
  have hRHS : ∫ ω, F' ω ∂μ = ∫ y, (∫ x, F' (patchPosBox2D K j x y) ∂gaussianReal 0 (gffModeVar m hm j)) ∂(μ.map Y) := by
    calc ∫ ω, F' ω ∂μ = ∫ ω, Ψ (ω j, Y ω) ∂μ := integral_congr_ae (Eventually.of_forall fun ω => (hΨ_eq ω).symm)
      _ = ∫ p, Ψ p ∂(μ.map (fun ω => (ω j, Y ω))) :=
          (integral_map ((measurable_pi_apply j).prodMk hY_meas).aemeasurable hΨ_meas.aestronglyMeasurable).symm
      _ = ∫ p, Ψ p ∂((gaussianReal 0 (gffModeVar m hm j)).prod (μ.map Y)) := by rw [hmap_prod]
      _ = ∫ y, (∫ x, F' (patchPosBox2D K j x y) ∂gaussianReal 0 (gffModeVar m hm j)) ∂(μ.map Y) :=
          integral_prod_symm Ψ hΨ_int_prod
  rw [hLHS, hRHS, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  let ω₀ := patchPosBox2D K j 0 y
  obtain ⟨C, hC, d, hbd⟩ := hpoly ω₀
  have h1d := gaussianReal_stein_ibp (v := gffModeVar m hm j) (gffModeVar_pos hm j).ne'
    (H := fun x => F (Function.update ω₀ j x)) (H' := fun x => F' (Function.update ω₀ j x))
    (hderiv ω₀) (hcont' ω₀) hC (fun x => (hbd x).1) (fun x => (hbd x).2)
  change ∫ x, x * F (patchPosBox2D K j x y) ∂gaussianReal 0 (gffModeVar m hm j) =
    (gffModeVar m hm j : ℝ) * ∫ x, F' (patchPosBox2D K j x y) ∂gaussianReal 0 (gffModeVar m hm j)
  simpa only [ω₀, ← patchPosBox2D_eq_update] using h1d

/-! ### 2. Exact Mode Derivatives of `dirWick` and `dirHDActionCutoff` -/

private lemma phiDir_update_eq (K : ℕ) {j : ℤ × ℤ} (hj : j ∈ posBox2D K) (ω : GFFSample) (s : ℝ) (x : ℝ × ℝ) :
    phiDir K (Function.update ω j s) x =
      (∑ k ∈ (posBox2D K).erase j, 2 * sin2D (k.1.toNat, k.2.toNat) x * ω k) +
        s * (2 * sin2D (j.1.toNat, j.2.toNat) x) := by
  unfold phiDir linMode
  rw [← Finset.add_sum_erase _ _ hj, Function.update_self, add_comm]
  congr 1
  · exact Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  · ring

theorem integrableOn_cont_mul_L1 {q f : ℝ × ℝ → ℝ} (hq : Continuous q)
    (hf_int : IntegrableOn f unitSquare volume) :
    IntegrableOn (fun x => q x * f x) unitSquare volume := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).exists_bound_of_continuousOn hq.continuousOn
  exact (hf_int.norm.const_mul (max C 0)).mono' (hq.aestronglyMeasurable.mul hf_int.aestronglyMeasurable)
    ((ae_restrict_mem measurableSet_unitSquare).mono fun x hx => by
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((by simpa [Real.norm_eq_abs] using hC x hx : |_| ≤ C).trans (le_max_left _ _)) (abs_nonneg _))

theorem hasDerivAt_dirWick_le_three (m : ℝ) (K : ℕ) {j : ℤ × ℤ} (hj : j ∈ posBox2D K)
    {n : ℕ} (hn : n ≤ 3) {f : ℝ × ℝ → ℝ} (hf_int : IntegrableOn f unitSquare volume)
    (ω : GFFSample) (t : ℝ) :
    HasDerivAt (fun s => dirWick m K n f (Function.update ω j s))
      (2 * (n : ℝ) * dirWick m K (n - 1) (fun x => f x * sin2D (j.1.toNat, j.2.toNat) x) (Function.update ω j t)) t := by
  let A : ℝ × ℝ → ℝ := fun x => ∑ k ∈ (posBox2D K).erase j, 2 * sin2D (k.1.toNat, k.2.toNat) x * ω k
  let e : ℝ × ℝ → ℝ := fun x => 2 * sin2D (j.1.toNat, j.2.toNat) x
  let v : ℝ × ℝ → ℝ := dirVar m K
  have hA : Continuous A := continuous_finsetSum _ fun _ _ => (continuous_const.mul (continuous_sin2D _)).mul continuous_const
  have he : Continuous e := continuous_const.mul (continuous_sin2D _)
  have hv : Continuous v := continuous_dirVar m K
  match n with
  | 0 =>
    have hconst : (fun s => dirWick m K 0 f (Function.update ω j s)) = fun _ => ∫ x in unitSquare, f x :=
      funext fun s => by unfold dirWick; simp [wickPoly]
    rw [hconst]; simpa using hasDerivAt_const t (∫ x in unitSquare, f x)
  | 1 =>
    have hi0 := integrableOn_cont_mul_L1 hA hf_int
    have hi1 := integrableOn_cont_mul_L1 he hf_int
    have hpoly : ∀ s : ℝ, dirWick m K 1 f (Function.update ω j s) =
        (∫ x in unitSquare, A x * f x) + s * (∫ x in unitSquare, e x * f x) := fun s => by
      unfold dirWick
      have hpt : (fun x => wickPoly 1 (v x) (phiDir K (Function.update ω j s) x) * f x) =
          fun x => A x * f x + s * (e x * f x) := funext fun x => by
        rw [wickPoly_one, phiDir_update_eq K hj]; dsimp only [A, e]; ring
      rw [hpt, integral_add hi0 (hi1.const_mul s), integral_const_mul]
    have hder : 2 * ((1 : ℕ) : ℝ) * dirWick m K 0 (fun x => f x * sin2D (j.1.toNat, j.2.toNat) x) (Function.update ω j t) =
        ∫ x in unitSquare, e x * f x := by
      unfold dirWick; rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_unitSquare fun x _ => by
        simp only [wickPoly, one_mul, Nat.cast_one, mul_one]; dsimp only [e]; ring
    rw [show (fun s => dirWick m K 1 f (Function.update ω j s)) = _ from funext hpoly, hder]
    exact ((hasDerivAt_const t _).add ((hasDerivAt_id t).mul_const _)).congr_deriv (by ring)
  | 2 =>
    have hi0 := integrableOn_cont_mul_L1 (q := fun x => A x ^ 2 - v x) (by fun_prop) hf_int
    have hi1 := integrableOn_cont_mul_L1 (q := fun x => 2 * A x * e x) (by fun_prop) hf_int
    have hi2 := integrableOn_cont_mul_L1 (q := fun x => e x ^ 2) (by fun_prop) hf_int
    have hpoly : ∀ s : ℝ, dirWick m K 2 f (Function.update ω j s) =
        (∫ x in unitSquare, (A x ^ 2 - v x) * f x) + s * (∫ x in unitSquare, (2 * A x * e x) * f x) +
        s ^ 2 * (∫ x in unitSquare, (e x ^ 2) * f x) := fun s => by
      unfold dirWick
      have hpt : (fun x => wickPoly 2 (v x) (phiDir K (Function.update ω j s) x) * f x) =
          fun x => ((A x ^ 2 - v x) * f x + s * ((2 * A x * e x) * f x)) + s ^ 2 * ((e x ^ 2) * f x) := funext fun x => by
        rw [wickPoly_two, phiDir_update_eq K hj]; dsimp only [A, e]; ring
      have ha1 := integral_add hi0 (hi1.const_mul s)
      have ha2 := integral_add (hi0.add (hi1.const_mul s)) (hi2.const_mul (s ^ 2))
      simp only [Pi.add_apply, integral_const_mul] at ha1 ha2; rw [hpt, ha2, ha1]
    have hder : 2 * ((2 : ℕ) : ℝ) * dirWick m K 1 (fun x => f x * sin2D (j.1.toNat, j.2.toNat) x) (Function.update ω j t) =
        (∫ x in unitSquare, (2 * A x * e x) * f x) + 2 * t * (∫ x in unitSquare, (e x ^ 2) * f x) := by
      unfold dirWick; rw [← integral_const_mul]
      have hpt : (fun x => 2 * ((2 : ℕ) : ℝ) * (wickPoly 1 (v x) (phiDir K (Function.update ω j t) x) * (f x * sin2D (j.1.toNat, j.2.toNat) x))) =
          fun x => (2 * A x * e x) * f x + (2 * t) * ((e x ^ 2) * f x) := funext fun x => by
        rw [wickPoly_one, phiDir_update_eq K hj]; dsimp only [A, e]; push_cast; ring
      have ha := integral_add hi1 (hi2.const_mul (2 * t)); simp only [integral_const_mul] at ha; rw [hpt, ha]
    rw [show (fun s => dirWick m K 2 f (Function.update ω j s)) = _ from funext hpoly, hder]
    exact (((hasDerivAt_const t _).add ((hasDerivAt_id t).mul_const _)).add ((hasDerivAt_pow 2 t).mul_const _)).congr_deriv
      (by simp only [Nat.cast_ofNat]; ring)
  | 3 =>
    have hi0 := integrableOn_cont_mul_L1 (q := fun x => A x ^ 3 - 3 * v x * A x) (by fun_prop) hf_int
    have hi1 := integrableOn_cont_mul_L1 (q := fun x => 3 * (A x ^ 2 - v x) * e x) (by fun_prop) hf_int
    have hi2 := integrableOn_cont_mul_L1 (q := fun x => 3 * A x * e x ^ 2) (by fun_prop) hf_int
    have hi3 := integrableOn_cont_mul_L1 (q := fun x => e x ^ 3) (by fun_prop) hf_int
    have hpoly : ∀ s : ℝ, dirWick m K 3 f (Function.update ω j s) =
        (∫ x in unitSquare, (A x ^ 3 - 3 * v x * A x) * f x) +
        s * (∫ x in unitSquare, (3 * (A x ^ 2 - v x) * e x) * f x) +
        s ^ 2 * (∫ x in unitSquare, (3 * A x * e x ^ 2) * f x) +
        s ^ 3 * (∫ x in unitSquare, (e x ^ 3) * f x) := fun s => by
      unfold dirWick
      have hpt : (fun x => wickPoly 3 (v x) (phiDir K (Function.update ω j s) x) * f x) =
          fun x => (((A x ^ 3 - 3 * v x * A x) * f x + s * ((3 * (A x ^ 2 - v x) * e x) * f x)) +
            s ^ 2 * ((3 * A x * e x ^ 2) * f x)) + s ^ 3 * ((e x ^ 3) * f x) := funext fun x => by
        rw [wickPoly_three, phiDir_update_eq K hj]; dsimp only [A, e]; ring
      have ha1 := integral_add hi0 (hi1.const_mul s)
      have ha2 := integral_add (hi0.add (hi1.const_mul s)) (hi2.const_mul (s ^ 2))
      have ha3 := integral_add ((hi0.add (hi1.const_mul s)).add (hi2.const_mul (s ^ 2))) (hi3.const_mul (s ^ 3))
      simp only [Pi.add_apply, integral_const_mul] at ha1 ha2 ha3; rw [hpt, ha3, ha2, ha1]
    have hder : 2 * ((3 : ℕ) : ℝ) * dirWick m K 2 (fun x => f x * sin2D (j.1.toNat, j.2.toNat) x) (Function.update ω j t) =
        (∫ x in unitSquare, (3 * (A x ^ 2 - v x) * e x) * f x) +
        2 * t * (∫ x in unitSquare, (3 * A x * e x ^ 2) * f x) +
        3 * t ^ 2 * (∫ x in unitSquare, (e x ^ 3) * f x) := by
      unfold dirWick; rw [← integral_const_mul]
      have hpt : (fun x => 2 * ((3 : ℕ) : ℝ) * (wickPoly 2 (v x) (phiDir K (Function.update ω j t) x) * (f x * sin2D (j.1.toNat, j.2.toNat) x))) =
          fun x => ((3 * (A x ^ 2 - v x) * e x) * f x + (2 * t) * ((3 * A x * e x ^ 2) * f x)) +
            (3 * t ^ 2) * ((e x ^ 3) * f x) := funext fun x => by
        rw [wickPoly_two, phiDir_update_eq K hj]; dsimp only [A, e]; push_cast; ring
      have ha1 := integral_add hi1 (hi2.const_mul (2 * t))
      have ha2 := integral_add (hi1.add (hi2.const_mul (2 * t))) (hi3.const_mul (3 * t ^ 2))
      simp only [Pi.add_apply, integral_const_mul] at ha1 ha2; rw [hpt, ha2, ha1]
    rw [show (fun s => dirWick m K 3 f (Function.update ω j s)) = _ from funext hpoly, hder]
    exact ((((hasDerivAt_const t _).add ((hasDerivAt_id t).mul_const _)).add ((hasDerivAt_pow 2 t).mul_const _)).add
      ((hasDerivAt_pow 3 t).mul_const _)).congr_deriv (by simp only [Nat.cast_ofNat]; ring)

theorem hasDerivAt_dirWick_four_one (m : ℝ) (K : ℕ) {j : ℤ × ℤ} (hj : j ∈ posBox2D K)
    (ω : GFFSample) (t : ℝ) :
    HasDerivAt (fun s => dirWick m K 4 (fun _ => 1) (Function.update ω j s))
      (8 * dirWick m K 3 (sin2D (j.1.toNat, j.2.toNat)) (Function.update ω j t)) t := by
  let A : ℝ × ℝ → ℝ := fun x => ∑ k ∈ (posBox2D K).erase j, 2 * sin2D (k.1.toNat, k.2.toNat) x * ω k
  let e : ℝ × ℝ → ℝ := fun x => 2 * sin2D (j.1.toNat, j.2.toNat) x
  let v : ℝ × ℝ → ℝ := dirVar m K
  have hA : Continuous A := continuous_finsetSum _ fun _ _ => (continuous_const.mul (continuous_sin2D _)).mul continuous_const
  have he : Continuous e := continuous_const.mul (continuous_sin2D _)
  have hv : Continuous v := continuous_dirVar m K
  have hint_c : ∀ q : ℝ × ℝ → ℝ, Continuous q → IntegrableOn q unitSquare volume := fun q hq =>
    hq.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  let c0 : ℝ × ℝ → ℝ := fun x => A x ^ 4 - 6 * v x * A x ^ 2 + 3 * v x ^ 2
  let c1 : ℝ × ℝ → ℝ := fun x => 4 * (A x ^ 3 - 3 * v x * A x) * e x
  let c2 : ℝ × ℝ → ℝ := fun x => 6 * (A x ^ 2 - v x) * e x ^ 2
  let c3 : ℝ × ℝ → ℝ := fun x => 4 * A x * e x ^ 3
  let c4 : ℝ × ℝ → ℝ := fun x => e x ^ 4
  have hi0 := hint_c c0 (by fun_prop); have hi1 := hint_c c1 (by fun_prop)
  have hi2 := hint_c c2 (by fun_prop); have hi3 := hint_c c3 (by fun_prop); have hi4 := hint_c c4 (by fun_prop)
  have hpoly : ∀ s : ℝ, dirWick m K 4 (fun _ => 1) (Function.update ω j s) =
      (∫ x in unitSquare, c0 x) + s * (∫ x in unitSquare, c1 x) + s ^ 2 * (∫ x in unitSquare, c2 x) +
      s ^ 3 * (∫ x in unitSquare, c3 x) + s ^ 4 * (∫ x in unitSquare, c4 x) := fun s => by
    unfold dirWick
    have hpt : (fun x => wickPoly 4 (v x) (phiDir K (Function.update ω j s) x) * 1) =
        fun x => (((c0 x + s * c1 x) + s ^ 2 * c2 x) + s ^ 3 * c3 x) + s ^ 4 * c4 x := funext fun x => by
      rw [mul_one, wickPoly_four, phiDir_update_eq K hj]; dsimp only [A, e, c0, c1, c2, c3, c4]; ring
    have ha1 := integral_add hi0 (hi1.const_mul s)
    have ha2 := integral_add (hi0.add (hi1.const_mul s)) (hi2.const_mul (s ^ 2))
    have ha3 := integral_add ((hi0.add (hi1.const_mul s)).add (hi2.const_mul (s ^ 2))) (hi3.const_mul (s ^ 3))
    have ha4 := integral_add (((hi0.add (hi1.const_mul s)).add (hi2.const_mul (s ^ 2))).add (hi3.const_mul (s ^ 3))) (hi4.const_mul (s ^ 4))
    simp only [Pi.add_apply, integral_const_mul] at ha1 ha2 ha3 ha4; rw [hpt, ha4, ha3, ha2, ha1]
  have hder : 8 * dirWick m K 3 (sin2D (j.1.toNat, j.2.toNat)) (Function.update ω j t) =
      (∫ x in unitSquare, c1 x) + 2 * t * (∫ x in unitSquare, c2 x) +
      3 * t ^ 2 * (∫ x in unitSquare, c3 x) + 4 * t ^ 3 * (∫ x in unitSquare, c4 x) := by
    unfold dirWick; rw [← integral_const_mul]
    have hpt : (fun x => 8 * (wickPoly 3 (v x) (phiDir K (Function.update ω j t) x) * sin2D (j.1.toNat, j.2.toNat) x)) =
        fun x => ((c1 x + (2 * t) * c2 x) + (3 * t ^ 2) * c3 x) + (4 * t ^ 3) * c4 x := funext fun x => by
      rw [wickPoly_three, phiDir_update_eq K hj]; dsimp only [A, e, c1, c2, c3, c4]; ring
    have ha1 := integral_add hi1 (hi2.const_mul (2 * t))
    have ha2 := integral_add (hi1.add (hi2.const_mul (2 * t))) (hi3.const_mul (3 * t ^ 2))
    have ha3 := integral_add ((hi1.add (hi2.const_mul (2 * t))).add (hi3.const_mul (3 * t ^ 2))) (hi4.const_mul (4 * t ^ 3))
    simp only [Pi.add_apply, integral_const_mul] at ha1 ha2 ha3; rw [hpt, ha3, ha2, ha1]
  rw [show (fun s => dirWick m K 4 (fun _ => 1) (Function.update ω j s)) = _ from funext hpoly, hder]
  exact (((((hasDerivAt_const t _).add ((hasDerivAt_id t).mul_const _)).add ((hasDerivAt_pow 2 t).mul_const _)).add
    ((hasDerivAt_pow 3 t).mul_const _)).add ((hasDerivAt_pow 4 t).mul_const _)).congr_deriv
    (by simp only [Nat.cast_ofNat]; ring)

theorem hasDerivAt_dirHDActionCutoff (m : ℝ) (hm : 0 < m) (K : ℕ) {j : ℤ × ℤ} (hj : j ∈ posBox2D K)
    (ω : GFFSample) (t : ℝ) :
    HasDerivAt (fun s => dirHDActionCutoff m K (Function.update ω j s))
      (8 * (dirWick m K 3 (sin2D (j.1.toNat, j.2.toNat)) (Function.update ω j t) -
        3 * dirWick m K 1 (fun x => dirWickShiftUnit m x * sin2D (j.1.toNat, j.2.toNat) x) (Function.update ω j t))) t := by
  have hd4 := hasDerivAt_dirWick_four_one m K hj ω t
  have hd2 := hasDerivAt_dirWick_le_three m K hj (by omega : 2 ≤ 3) (dirWickShiftUnit_integrableOn_sq hm).2.1 ω t
  exact ((hd4.sub (hd2.const_mul 6)).add_const _).congr_deriv (by norm_num; ring)

end

end SymmetryPhysics.QFT2D.Phi42D
