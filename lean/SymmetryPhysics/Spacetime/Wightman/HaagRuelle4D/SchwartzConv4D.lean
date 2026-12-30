/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D.RuelleDispersive4D
import SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder.StandardWightmanAxioms
import SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D.MultiFieldBackground4D
import SymmetryPhysics.Spacetime.Wightman.UnconditionalNPointWightmanRiemann

/-!
# 4D Schwartz Convolution, SNAG Spectral Smearing & Isolated Mass-Shell Filtering

Establishes the spectral-filtering operator infrastructure for the 4D Haag–Ruelle scattering
construction:

1. **4D Minkowski Fourier CLE & Schwartz Convolution (`minkFourierPosCLE`, `schwartzConv4D`):**
   Defines 4D Schwartz convolution via `minkFourierPosCLE`, proves `minkFourierPos (h * G) =
   minkFourierPos G * minkFourierPos h`, compatibility with `conjTestFn` and `poincareTestAct`,
   and the exact distributional pairing `clm_schwartzConv4D_eq_integral` derived from
   `integral_schwartz_mul_apply_modulateSchwartz`.
2. **`k`-Point Convolution Integral Formula (`word_schwartzConv4D_eq_integral`):**
   Expresses vacuum matrix elements of convolved Borchers words as `(ℝ⁴)^k` integrals of translated
   words against `∏ j, G j (x j)`.
3. **SNAG Spectral Smearing & Isolated Mass-Shell Hypotheses (`specSmear`, `HasMassGap`,
   `HasIsolatedMassShell`, `IsMassShellFilter`):**
   Proves `‖specSmear U hcont G ψ‖² = ∫ ‖minkFourierPos G p‖² dμ_ψ(p)`, constructs explicit smooth
   mass-shell filters `exists_massShellFilter_eq_one_on_compact`, and proves the five core
   Haag–Ruelle vacuum identities:
   - `filtered_op_adj_vac_eq_zero`: `B(G)† Ω = 0` for all `G : TestFn4D`,
   - `inner_vac_filtered_op_vac_eq_zero`: `⟪Ω, B(G) Ω⟫ = 0`,
   - `filtered_packet_vac_const`: `B(covTimeSmearedPacket hm χ t g) Ω` is strictly independent of `t`,
   - `filtered_packet_deriv_vac_eq_zero`: `B(covTimeSmearedPacket hm χ.negDeriv t g) Ω = 0`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D
open MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: 4D Minkowski Fourier CLE & Schwartz Convolution -/

/-- Continuous linear equivalence `(Fin 1 → Momentum) ≃L[ℝ] Momentum`. -/
def fin1MomCLE : (Fin 1 → Momentum) ≃L[ℝ] Momentum :=
  ContinuousLinearEquiv.funUnique (Fin 1) ℝ Momentum

/-- 4D Minkowski Fourier transform as a continuous linear equivalence `TestFn4D ≃L[ℂ] TestFn4D`. -/
def minkFourierPosCLE : TestFn4D ≃L[ℂ] TestFn4D :=
  (schwartzCompCLE fin1MomCLE).trans
    ((nPointMinkFourierPosCLE 1).trans (schwartzCompCLE fin1MomCLE.symm))

lemma minkFourierPosCLE_apply (f : TestFn4D) (p : Momentum) :
    minkFourierPosCLE f p = minkFourierPos f p := by
  change nPointMinkFourierPosCLE 1 (schwartzCompCLE fin1MomCLE f) (fun _ => p) = minkFourierPos f p
  rw [nPointMinkFourierPosCLE_apply]
  unfold nPointMinkFourierPos minkFourierPos
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) Momentum) volume volume :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) Momentum
  rw [← hmp.integral_comp' (g := fun x : Momentum => f x * Complex.exp (I * (minkDot p x : ℂ)))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp [schwartzCompCLE_apply, fin1MomCLE, minkowskiBilin]

/-- 4D Schwartz convolution `schwartzConv4D h F` defined by pointwise multiplication in 4D Minkowski
Fourier space: `minkFourierPos (schwartzConv4D h F) p = minkFourierPos F p * minkFourierPos h p`. -/
def schwartzConv4D (h F : TestFn4D) : TestFn4D :=
  minkFourierPosCLE.symm (SchwartzMap.smulLeftCLM ℂ (minkFourierPosCLE F) (minkFourierPosCLE h))

lemma minkFourierPos_schwartzConv4D (h F : TestFn4D) (p : Momentum) :
    minkFourierPos (schwartzConv4D h F) p = minkFourierPos F p * minkFourierPos h p := by
  rw [← minkFourierPosCLE_apply, schwartzConv4D, minkFourierPosCLE.apply_symm_apply,
    SchwartzMap.smulLeftCLM_apply_apply (minkFourierPosCLE F).hasTemperateGrowth, smul_eq_mul,
    minkFourierPosCLE_apply, minkFourierPosCLE_apply]

lemma schwartzConv4D_comm (h F : TestFn4D) : schwartzConv4D h F = schwartzConv4D F h := by
  apply minkFourierPosCLE.injective
  ext p; rw [minkFourierPosCLE_apply, minkFourierPosCLE_apply,
    minkFourierPos_schwartzConv4D, minkFourierPos_schwartzConv4D, mul_comm]

/-- Convolution with a fixed `h : TestFn4D` as a continuous linear map `TestFn4D →L[ℂ] TestFn4D`. -/
def schwartzConv4DCLM (h : TestFn4D) : TestFn4D →L[ℂ] TestFn4D :=
  minkFourierPosCLE.symm.toContinuousLinearMap.comp
    ((SchwartzMap.smulLeftCLM ℂ (minkFourierPosCLE h)).comp minkFourierPosCLE.toContinuousLinearMap)

lemma schwartzConv4DCLM_apply (h F : TestFn4D) : schwartzConv4DCLM h F = schwartzConv4D h F := by
  apply minkFourierPosCLE.injective
  ext p
  simp only [schwartzConv4DCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
    SchwartzMap.smulLeftCLM_apply_apply (minkFourierPosCLE h).hasTemperateGrowth, smul_eq_mul,
    minkFourierPosCLE_apply, minkFourierPos_schwartzConv4D, mul_comm]

lemma minkFourierPos_conjTestFn (f : TestFn4D) (p : Momentum) :
    minkFourierPos (conjTestFn f) p = star (minkFourierPos f (-p)) := by
  unfold minkFourierPos
  rw [Complex.star_def, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [conjTestFn_apply, map_mul, ← Complex.exp_conj]
  congr 2; rw [Complex.conj_I, Complex.conj_ofReal]
  have hneg : minkDot (-p) x = -minkDot p x := by unfold minkDot; simp; ring
  rw [hneg]; push_cast; ring

lemma conjTestFn_schwartzConv4D (h F : TestFn4D) :
    conjTestFn (schwartzConv4D h F) = schwartzConv4D (conjTestFn h) (conjTestFn F) := by
  apply minkFourierPosCLE.injective; ext p
  rw [minkFourierPosCLE_apply, minkFourierPosCLE_apply, minkFourierPos_conjTestFn,
    minkFourierPos_schwartzConv4D, minkFourierPos_schwartzConv4D,
    minkFourierPos_conjTestFn, minkFourierPos_conjTestFn, star_mul', mul_comm]

lemma minkFourierPos_poincareTestAct_trans (a : Momentum) (f : TestFn4D) (p : Momentum) :
    minkFourierPos (poincareTestAct (poincareTrans a) f) p =
      Complex.exp (I * (minkDot p a : ℂ)) * minkFourierPos f p := by
  unfold minkFourierPos
  rw [← integral_const_mul]
  have hact (x : Momentum) : poincareTestAct (poincareTrans a) f x = f (x - a) := by
    simp [poincareTestAct_apply, poincareTrans, sl2Act_one]
  simp_rw [hact]
  rw [← MeasureTheory.integral_add_right_eq_self
    (fun y : Momentum => f (y - a) * Complex.exp (I * (minkDot p y : ℂ))) a]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only; rw [add_sub_cancel_right]
  have hdot : minkDot p (y + a) = minkDot p y + minkDot p a := by unfold minkDot; simp; ring
  rw [hdot, Complex.ofReal_add, mul_add, Complex.exp_add]; ring

lemma minkFourierPos_poincareTestAct_rot (A : SL2C) (f : TestFn4D) (p : Momentum) :
    minkFourierPos (poincareTestAct (poincareRot A) f) p = minkFourierPos f (sl2Act A⁻¹ p) := by
  unfold minkFourierPos
  have hact (x : Momentum) : poincareTestAct (poincareRot A) f x = f (sl2Act A⁻¹ x) := by
    simp [poincareTestAct_apply, poincareRot]
  simp_rw [hact]
  have hmp : MeasurePreserving (sl2ActCLE A⁻¹) volume volume := by
    refine ⟨(sl2ActCLE A⁻¹).continuous.measurable, Measure.ext fun s hs => ?_⟩
    have hdet : LinearMap.det (sl2ActCLE A⁻¹).toLinearEquiv.symm.toLinearMap = 1 := by
      have hmat : (sl2ActCLE A⁻¹).toLinearEquiv.symm.toLinearMap = Matrix.toLin' (lorentzMat A) :=
        LinearMap.ext fun y => by simpa [sl2ActCLE] using (lorentzMat_mulVec_eq_sl2Act A y).symm
      rw [hmat, LinearMap.det_toLin', lorentzMat_det]
    rw [Measure.map_apply (sl2ActCLE A⁻¹).continuous.measurable hs]
    change volume ((sl2ActCLE A⁻¹).toLinearEquiv ⁻¹' s) = volume s
    rw [Measure.addHaar_preimage_linearEquiv, hdet]; simp
  have hcont : Continuous fun x : Momentum => f x * Complex.exp (I * (minkDot (sl2Act A⁻¹ p) x : ℂ)) :=
    f.continuous.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (by unfold minkDot; fun_prop))))
  have hchg := integral_map (μ := (volume : Measure Momentum)) (sl2ActCLE A⁻¹).continuous.measurable.aemeasurable hcont.aestronglyMeasurable
  rw [hmp.map_eq] at hchg; rw [hchg]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only; congr 4; exact (minkowskiBilin_sl2Act A⁻¹ p x).symm

lemma poincareTestAct_schwartzConv4D (g : PoincareCover) (h F : TestFn4D) :
    poincareTestAct g (schwartzConv4D h F) =
      schwartzConv4D (poincareTestAct (poincareRot g.rot) h) (poincareTestAct g F) := by
  have hcomp (f : TestFn4D) :
      poincareTestAct g f = poincareTestAct (poincareTrans g.trans) (poincareTestAct (poincareRot g.rot) f) := by
    ext x; simp [poincareTestAct_apply, poincareTrans, poincareRot, sl2Act_one]
  apply minkFourierPosCLE.injective; ext p
  rw [minkFourierPosCLE_apply, minkFourierPosCLE_apply, hcomp, hcomp F,
    minkFourierPos_poincareTestAct_trans, minkFourierPos_poincareTestAct_rot,
    minkFourierPos_schwartzConv4D, minkFourierPos_schwartzConv4D,
    minkFourierPos_poincareTestAct_trans, minkFourierPos_poincareTestAct_rot,
    minkFourierPos_poincareTestAct_rot]
  ring

/-- **Exact Distributional Pairing with 4D Schwartz Convolution:**
For every continuous linear functional `T : TestFn4D →L[ℂ] ℂ` and `h, F : TestFn4D`,
`T (schwartzConv4D h F) = ∫ y : Momentum, F y * T (poincareTestAct (poincareTrans y) h)`. -/
theorem clm_schwartzConv4D_eq_integral (T : TestFn4D →L[ℂ] ℂ) (h F : TestFn4D) :
    T (schwartzConv4D h F) = ∫ y : Momentum, F y * T (poincareTestAct (poincareTrans y) h) := by
  let T_hat : SchwartzConfig 1 →L[ℂ] ℂ :=
    T.comp ((schwartzCompCLE fin1MomCLE.symm).toContinuousLinearMap.comp
      (nPointMinkFourierPosCLE 1).symm.toContinuousLinearMap)
  let A : SchwartzConfig 1 := nPointMinkFourierPosCLE 1 (schwartzCompCLE fin1MomCLE h)
  let φ : SchwartzConfig 1 := schwartzCompCLE fin1MomCLE F
  have hpair := integral_schwartz_mul_apply_modulateSchwartz (m := 1) T_hat A φ
  have hmod (x : Fin 1 → Momentum) :
      T_hat (modulateSchwartz A x) = T (poincareTestAct (poincareTrans (x 0)) h) := by
    dsimp only [T_hat, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    congr 1; apply (schwartzCompCLE fin1MomCLE).injective
    apply (nPointMinkFourierPosCLE 1).injective
    have hl : schwartzCompCLE fin1MomCLE ((schwartzCompCLE fin1MomCLE.symm)
        ((nPointMinkFourierPosCLE 1).symm (modulateSchwartz A x))) =
        (nPointMinkFourierPosCLE 1).symm (modulateSchwartz A x) := rfl
    rw [hl, (nPointMinkFourierPosCLE 1).apply_symm_apply]
    ext p
    rw [modulateSchwartz_apply]
    have hA_p : A p = minkFourierPos h (p 0) := by
      change minkFourierPosCLE h (p 0) = _; exact minkFourierPosCLE_apply h (p 0)
    have hR_p : nPointMinkFourierPosCLE 1 (schwartzCompCLE fin1MomCLE (poincareTestAct (poincareTrans (x 0)) h)) p =
        minkFourierPos (poincareTestAct (poincareTrans (x 0)) h) (p 0) := by
      change minkFourierPosCLE (poincareTestAct (poincareTrans (x 0)) h) (p 0) = _
      exact minkFourierPosCLE_apply _ (p 0)
    rw [hA_p, hR_p, minkFourierPos_poincareTestAct_trans]
    have hph : phaseCLM (ofRealConfig x) p = I * (minkDot (p 0) (x 0) : ℂ) := by
      rw [phaseCLM_apply]; simp [minkowskiBilinC, minkDot, ofRealConfig, ofRealVec]
    rw [hph, mul_comm]
  have hrhs : T_hat (SchwartzMap.smulLeftCLM ℂ (nPointMinkFourierPosCLE 1 φ) A) =
      T (schwartzConv4D h F) := by
    dsimp only [T_hat, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
    congr 1; apply minkFourierPosCLE.injective; ext p
    rw [minkFourierPosCLE_apply (schwartzConv4D h F), minkFourierPos_schwartzConv4D]
    change nPointMinkFourierPosCLE 1 (schwartzCompCLE fin1MomCLE
      (schwartzCompCLE fin1MomCLE.symm ((nPointMinkFourierPosCLE 1).symm
        (SchwartzMap.smulLeftCLM ℂ (nPointMinkFourierPosCLE 1 φ) A)))) (fun _ => p) = _
    have hl : schwartzCompCLE fin1MomCLE (schwartzCompCLE fin1MomCLE.symm
        ((nPointMinkFourierPosCLE 1).symm (SchwartzMap.smulLeftCLM ℂ (nPointMinkFourierPosCLE 1 φ) A))) =
        (nPointMinkFourierPosCLE 1).symm (SchwartzMap.smulLeftCLM ℂ (nPointMinkFourierPosCLE 1 φ) A) := rfl
    rw [hl, (nPointMinkFourierPosCLE 1).apply_symm_apply,
      SchwartzMap.smulLeftCLM_apply_apply (nPointMinkFourierPosCLE 1 φ).hasTemperateGrowth, smul_eq_mul]
    have h1 : nPointMinkFourierPosCLE 1 φ (fun _ => p) = minkFourierPos F p := by
      change minkFourierPosCLE F p = _; exact minkFourierPosCLE_apply F p
    have h2 : A (fun _ => p) = minkFourierPos h p := by
      change minkFourierPosCLE h p = _; exact minkFourierPosCLE_apply h p
    rw [h1, h2]
  rw [← hrhs, ← hpair]
  simp_rw [hmod]
  have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) Momentum) volume volume :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) Momentum
  rw [← hmp.integral_comp' (g := fun y : Momentum => F y * T (poincareTestAct (poincareTrans y) h))]
  rfl

/-! ### Section 2: `k`-Point Convolution Integral Formula for Borchers Words -/

lemma schwartz_norm_mul_pow_integrable (G : TestFn4D) (K : ℕ) :
    Integrable (fun y : Momentum => ‖G y‖ * (1 + ‖y‖) ^ K) volume := by
  have hpow : Integrable (fun y : Momentum => ‖y‖ ^ K * ‖G y‖) volume := by
    have h := schwartz_config_integrable_pow_mul (schwartzCompCLE fin1MomCLE G) K
    have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) Momentum) volume volume :=
      MeasureTheory.volume_preserving_funUnique (Fin 1) Momentum
    have h2 := hmp.symm.integrable_comp_of_integrable h
    exact h2.congr (ae_of_all _ fun y => by
      change ‖(fun _ : Fin 1 => y)‖ ^ K * ‖G y‖ = ‖y‖ ^ K * ‖G y‖
      have hn : ‖(fun _ : Fin 1 => y)‖ = ‖y‖ :=
        le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun _ => le_rfl)
          (norm_le_pi_norm (fun _ : Fin 1 => y) 0)
      rw [hn])
  have hdom : Integrable (fun y : Momentum => (2 : ℝ) ^ K * (‖G y‖ + ‖y‖ ^ K * ‖G y‖)) volume :=
    (G.integrable.norm.add hpow).const_mul _
  refine hdom.mono' (G.continuous.norm.mul ((continuous_const.add continuous_norm).pow K)).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : (1 + ‖y‖) ^ K ≤ (2 : ℝ) ^ K * (1 + ‖y‖ ^ K) := by
    rcases le_total 1 ‖y‖ with hy | hy
    · have := (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖y‖ ≤ 2 * ‖y‖) K).trans_eq (mul_pow 2 _ K)
      nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) K]
    · have := (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖y‖ ≤ 2) K)
      nlinarith [pow_nonneg (norm_nonneg y) K, pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) K]
  calc ‖G y‖ * (1 + ‖y‖) ^ K ≤ ‖G y‖ * ((2 : ℝ) ^ K * (1 + ‖y‖ ^ K)) :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = (2 : ℝ) ^ K * (‖G y‖ + ‖y‖ ^ K * ‖G y‖) := by ring

lemma integrable_fin_prod_mom :
    ∀ {k : ℕ} (f : Fin k → Momentum → ℝ),
      (∀ j, Integrable (f j) volume) → Integrable (fun x : Fin k → Momentum => ∏ j : Fin k, f j (x j)) volume
  | 0, _, _ => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
      have hfin : (volume (Set.univ : Set (Fin 0 → Momentum))) < ⊤ := by
        rw [MeasureTheory.volume_pi, Measure.pi_univ]; simp
      exact integrable_const_iff.mpr (Or.inr ⟨hfin⟩)
  | k + 1, f, hf => by
      have ih := integrable_fin_prod_mom (fun j : Fin k => f j.succ) (fun j => hf j.succ)
      have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => Momentum) 0
      have hprod : Integrable (fun q : Momentum × (Fin k → Momentum) =>
          f 0 q.1 * ∏ j : Fin k, f j.succ (q.2 j)) volume := by
        rw [Measure.volume_eq_prod]; exact (hf 0).mul_prod ih
      have hcomp := hmp.integrable_comp_of_integrable hprod
      refine hcomp.congr (ae_of_all _ fun x => ?_)
      simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_apply, Fin.prod_univ_succ]; rfl

/-- **`k`-Point Convolution Integral Representation:**
For any `StandardWightmanField4D`, any `φ ∈ F.domain`, and any `k` filtered test functions
`schwartzConv4D (h j) (G j)`, the matrix element against `φ` is the `(ℝ⁴)^k` Bochner integral of
translated words weighted by `∏ j, G j (x j)`. -/
theorem word_schwartzConv4D_eq_integral {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) :
    ∀ {k : ℕ} (b : Fin k → Bool) (α : Fin k → Fin d) (h G : Fin k → TestFn4D) (φ : F.domain),
      ⟪(φ : H), (evalPureStarWord F.toPureWightmanField4D
          (List.ofFn fun j => (b j, α j, schwartzConv4D (h j) (G j))) : H)⟫_ℂ =
        ∫ x : Fin k → Momentum, (∏ j : Fin k, G j (x j)) *
          ⟪(φ : H), (evalPureStarWord F.toPureWightmanField4D
            (List.ofFn fun j => (b j, α j, poincareTestAct (poincareTrans (x j)) (h j))) : H)⟫_ℂ
  | 0, _, _, _, _, φ => by
    simp only [List.ofFn_zero, evalPureStarWord, Finset.univ_eq_empty, Finset.prod_empty, one_mul,
      integral_const, Measure.real]
    have hvol : (volume (Set.univ : Set (Fin 0 → Momentum))).toReal = 1 := by
      rw [MeasureTheory.volume_pi, Measure.pi_univ]; simp
    rw [hvol, one_smul]
  | k + 1, b, α, h, G, φ => by
    let tailConv : F.domain := evalPureStarWord F.toPureWightmanField4D
      (List.ofFn fun j : Fin k => (b j.succ, α j.succ, schwartzConv4D (h j.succ) (G j.succ)))
    let T0 : TestFn4D →L[ℂ] ℂ :=
      { toFun := fun f => ⟪(φ : H), (pureFieldOrAdj F.toPureWightmanField4D (b 0) (α 0) f tailConv : H)⟫_ℂ
        map_add' := fun f₁ f₂ => by
          have : (pureFieldOrAdj F.toPureWightmanField4D (b 0) (α 0) (f₁ + f₂) tailConv : H) =
              (pureFieldOrAdj F.toPureWightmanField4D (b 0) (α 0) f₁ tailConv : H) +
              (pureFieldOrAdj F.toPureWightmanField4D (b 0) (α 0) f₂ tailConv : H) := by
            cases b 0 <;> simp [pureFieldOrAdj]
          rw [this, inner_add_right]
        map_smul' := fun c f => by
          have : (pureFieldOrAdj F.toPureWightmanField4D (b 0) (α 0) (c • f) tailConv : H) =
              c • (pureFieldOrAdj F.toPureWightmanField4D (b 0) (α 0) f tailConv : H) := by
            cases b 0 <;> simp [pureFieldOrAdj]
          rw [this, inner_smul_right]; rfl
        cont := continuous_const.inner (F.pureFieldOrAdj_domain_continuous (b 0) (α 0) tailConv) }
    have hstep0 : ⟪(φ : H), (evalPureStarWord F.toPureWightmanField4D
          (List.ofFn fun j : Fin (k + 1) => (b j, α j, schwartzConv4D (h j) (G j))) : H)⟫_ℂ =
        ∫ y : Momentum, G 0 y * ⟪(φ : H), (pureFieldOrAdj F.toPureWightmanField4D (b 0) (α 0)
          (poincareTestAct (poincareTrans y) (h 0)) tailConv : H)⟫_ℂ := by
      simpa [T0, List.ofFn_succ, evalPureStarWord] using clm_schwartzConv4D_eq_integral T0 (h 0) (G 0)
    have hpull (y : Momentum) (u : F.domain) :
        ⟪(φ : H), (pureFieldOrAdj F.toPureWightmanField4D (b 0) (α 0)
          (poincareTestAct (poincareTrans y) (h 0)) u : H)⟫_ℂ =
        ⟪(pureFieldOrAdj F.toPureWightmanField4D (!(b 0)) (α 0)
          (conjTestFn (poincareTestAct (poincareTrans y) (h 0))) φ : H), (u : H)⟫_ℂ := by
      rw [← inner_conj_symm]
      have hadj : ∀ (b' : Bool) (α' : Fin d) (f' : TestFn4D) (v w : F.domain),
          ⟪(pureFieldOrAdj F.toPureWightmanField4D b' α' f' v : H), (w : H)⟫_ℂ =
            ⟪(v : H), (pureFieldOrAdj F.toPureWightmanField4D (!b') α' (conjTestFn f') w : H)⟫_ℂ := by
        intro b' α' f' v w; cases b'
        · exact F.field_adj_inner α' f' v w
        · rw [← inner_conj_symm, ← inner_conj_symm (x := (v : H))]; congr 1
          have h1 := F.field_adj_inner α' (conjTestFn f') w v
          have hcc : conjTestFn (conjTestFn f') = f' := by ext z; simp [conjTestFn_apply]
          rw [hcc] at h1; exact h1.symm
      rw [hadj, inner_conj_symm]
    rw [hstep0]
    have hinner_eq (y : Momentum) :
        G 0 y * ⟪(φ : H), (pureFieldOrAdj F.toPureWightmanField4D (b 0) (α 0)
          (poincareTestAct (poincareTrans y) (h 0)) tailConv : H)⟫_ℂ =
        ∫ z : Fin k → Momentum, (G 0 y * ∏ j : Fin k, G j.succ (z j)) *
          ⟪(φ : H), (evalPureStarWord F.toPureWightmanField4D
            (List.ofFn fun j : Fin (k + 1) =>
              (b j, α j, poincareTestAct (poincareTrans (Fin.cons (α := fun _ => Momentum) y z j)) (h j))) : H)⟫_ℂ := by
      rw [hpull y tailConv, word_schwartzConv4D_eq_integral F (fun j => b j.succ) (fun j => α j.succ)
        (fun j => h j.succ) (fun j => G j.succ) _, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      simp only [List.ofFn_succ, evalPureStarWord, Fin.cons_zero, Fin.cons_succ]
      rw [hpull y]; ring
    simp_rw [hinner_eq]
    -- Reassemble iterated integral via Fubini on Momentum × (Fin k → Momentum) ≃ Fin (k + 1) → Momentum
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => Momentum) 0
    have hmp := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => Momentum) 0
    have he_eq (y : Momentum) (z : Fin k → Momentum) : e.symm (y, z) = Fin.cons y z := by
      funext j; refine Fin.cases ?_ (fun i => ?_) j
      · change (0 : Fin (k + 1)).insertNth (α := fun _ => Momentum) y z 0 = y
        exact Fin.insertNth_apply_same _ _ _
      · change (0 : Fin (k + 1)).insertNth (α := fun _ => Momentum) y z i.succ = z i
        exact Fin.insertNth_apply_succAbove _ _ _ _
    let Integrand : (Fin (k + 1) → Momentum) → ℂ := fun x =>
      (∏ j : Fin (k + 1), G j (x j)) *
        ⟪(φ : H), (evalPureStarWord F.toPureWightmanField4D
          (List.ofFn fun j => (b j, α j, poincareTestAct (poincareTrans (x j)) (h j))) : H)⟫_ℂ
    have hInt_all : Integrable Integrand volume := by
      obtain ⟨⟨s, C₀, hC₀, hbd⟩, hjoint⟩ := evalPureStarWord_joint_bound F b α
      have hcont : Continuous Integrand :=
        (continuous_finsetProd _ fun j _ => (G j).continuous.comp (continuous_apply j)).mul
          (continuous_const.inner (hjoint.comp (continuous_pi fun j =>
            (continuous_poincareTrans_testFn (h j)).comp (continuous_apply j))))
      let K : ℕ := s.sup Prod.fst
      let M : Fin (k + 1) → ℝ := fun j =>
        ∑ km ∈ s, (2 : ℝ) ^ km.1 * (SchwartzMap.seminorm ℂ km.1 km.2 (h j) +
          SchwartzMap.seminorm ℂ 0 km.2 (h j))
      have hM_nn (j : Fin (k + 1)) : 0 ≤ M j := Finset.sum_nonneg fun km _ => by positivity
      have hsem_le (j : Fin (k + 1)) (y : Momentum) :
          (s.sup (schwartzSeminormFamily ℂ Momentum ℂ)) (poincareTestAct (poincareTrans y) (h j)) ≤
            M j * (1 + ‖y‖) ^ K := by
        have hsum_dom : ∀ (t : Finset (ℕ × ℕ)) (f' : TestFn4D),
            (t.sup (schwartzSeminormFamily ℂ Momentum ℂ)) f' ≤
              ∑ km ∈ t, SchwartzMap.seminorm ℂ km.1 km.2 f' := by
          intro t f'; induction t using Finset.induction_on with
          | empty => simp
          | insert a t ha ih =>
            rw [Finset.sup_insert, Finset.sum_insert ha, Seminorm.sup_apply]
            exact max_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => apply_nonneg _ _))
              (ih.trans (le_add_of_nonneg_left (apply_nonneg _ _)))
        refine (hsum_dom s _).trans ?_
        dsimp only [M]; rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun km hkm => ?_
        have hkm_le : km.1 ≤ K := Finset.le_sup (f := Prod.fst) hkm
        have h1_le : (1 : ℝ) ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
        have hpow1 : (1 : ℝ) ≤ (1 + ‖y‖) ^ K := one_le_pow₀ h1_le
        have hpow2 : ‖y‖ ^ km.1 ≤ (1 + ‖y‖) ^ K :=
          (pow_le_pow_left₀ (norm_nonneg y) (by linarith : ‖y‖ ≤ 1 + ‖y‖) km.1).trans (pow_le_pow_right₀ h1_le hkm_le)
        calc SchwartzMap.seminorm ℂ km.1 km.2 (poincareTestAct (poincareTrans y) (h j))
            ≤ (2 : ℝ) ^ km.1 * (SchwartzMap.seminorm ℂ km.1 km.2 (h j) +
                ‖y‖ ^ km.1 * SchwartzMap.seminorm ℂ 0 km.2 (h j)) := seminorm_poincareTrans_le km.1 km.2 y (h j)
          _ ≤ (2 : ℝ) ^ km.1 * (SchwartzMap.seminorm ℂ km.1 km.2 (h j) * (1 + ‖y‖) ^ K +
                (1 + ‖y‖) ^ K * SchwartzMap.seminorm ℂ 0 km.2 (h j)) :=
              mul_le_mul_of_nonneg_left (add_le_add (le_mul_of_one_le_right (apply_nonneg _ _) hpow1)
                (mul_le_mul_of_nonneg_right hpow2 (apply_nonneg _ _))) (by positivity)
          _ = _ := by ring
      have hprod_int : Integrable (fun x : Fin (k + 1) → Momentum =>
          ∏ j : Fin (k + 1), (‖G j (x j)‖ * (1 + ‖x j‖) ^ K)) volume :=
        integrable_fin_prod_mom (fun j y => ‖G j y‖ * (1 + ‖y‖) ^ K)
          (fun j => schwartz_norm_mul_pow_integrable (G j) K)
      refine (hprod_int.const_mul (‖(φ : H)‖ * C₀ * ∏ j : Fin (k + 1), M j)).mono' hcont.aestronglyMeasurable
        (ae_of_all _ fun x => ?_)
      dsimp only [Integrand]
      rw [norm_mul, norm_prod]
      have hword := (norm_inner_le_norm (𝕜 := ℂ) (φ : H) _).trans
        (mul_le_mul_of_nonneg_left ((hbd _).trans (mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod (fun j _ => apply_nonneg _ _) (fun j _ => hsem_le j (x j))) hC₀)) (norm_nonneg _))
      rw [Finset.prod_mul_distrib] at hword
      calc (∏ j : Fin (k + 1), ‖G j (x j)‖) * ‖⟪(φ : H), _⟫_ℂ‖
          ≤ (∏ j : Fin (k + 1), ‖G j (x j)‖) * (‖(φ : H)‖ * (C₀ * ((∏ j, M j) * ∏ j, (1 + ‖x j‖) ^ K))) :=
            mul_le_mul_of_nonneg_left hword (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        _ = ‖(φ : H)‖ * C₀ * (∏ j, M j) * ∏ j : Fin (k + 1), (‖G j (x j)‖ * (1 + ‖x j‖) ^ K) := by
            rw [Finset.prod_mul_distrib]; ring
    have hcomp_int : Integrable (fun q : Momentum × (Fin k → Momentum) => Integrand (e.symm q)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]; exact hmp.symm.integrable_comp_of_integrable hInt_all
    rw [← hmp.symm.integral_comp' (g := Integrand), Measure.volume_eq_prod, integral_prod _ hcomp_int]
    refine integral_congr_ae (ae_of_all _ fun y => integral_congr_ae (ae_of_all _ fun z => ?_))
    dsimp only [Integrand]; rw [he_eq y z, Fin.prod_univ_succ]; simp


end
end SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D
