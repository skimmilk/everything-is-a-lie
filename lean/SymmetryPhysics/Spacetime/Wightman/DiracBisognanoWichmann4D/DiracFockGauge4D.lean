/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D.DiracRapiditySpectral4D
import SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D.FockRapiditySpectral4D

/-!
# `n`-Particle Dirac Finite-Fiber Slicing & Rapidity-Adapted Spinor Gauge

Constructs the `n`-particle Dirac finite-fiber slicing `diracSliceEquivN m n` and the `n`-particle
rapidity-adapted `SU(2)` spinor gauge `diracRapidityGaugeN hm n` on
`Lp ℂ 2 (prodMeasure (diracModeMeasure m) n)`:

1. **Finite-Fiber Slicing (`diracModeAssocN`, `diracSliceEquivN`):**
   Splits `Fin n → DiracModeIdx` into discrete `(Fin n → Bool × Fin 2)` and momenta
   `Fin n → (Fin 3 → ℝ)`, yielding a unitary equivalence into `4ⁿ` momentum-space `L²` fibers.
2. **Rapidity-Adapted `SU(2)` Gauge (`diracRapidityGaugeN`):**
   Applies `(rapidityGaugeRot hm (q k))⁻¹` fiberwise to every particle `k : Fin n`, decoupling
   all `(0, 1)`-boost Wigner rotations on `n`-particle Dirac sectors.
-/

namespace SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D

open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology Matrix
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal Matrix

noncomputable section

/-! ### Section 1: `n`-Particle Finite-Fiber Slicing `diracSliceEquivN` -/

/-- Measurable equivalence splitting `Fin n → DiracModeIdx` into discrete indices and momenta. -/
def diracModeAssocN (n : ℕ) :
    (Fin n → DiracModeIdx) ≃ᵐ (Fin n → Bool × Fin 2) × (Fin n → (Fin 3 → ℝ)) where
  toFun x := (fun k => ((x k).1, (x k).2.1), fun k => (x k).2.2)
  invFun p k := ((p.1 k).1, (p.1 k).2, p.2 k)
  left_inv x := funext fun k => Prod.ext rfl (Prod.ext rfl rfl)
  right_inv p := by rcases p with ⟨bs, q⟩; ext k <;> rfl
  measurable_toFun :=
    (measurable_pi_lambda _ fun k => ((measurable_fst.comp (measurable_pi_apply k)).prodMk
      (measurable_fst.comp (measurable_snd.comp (measurable_pi_apply k))))).prodMk
      (measurable_pi_lambda _ fun k => measurable_snd.comp (measurable_snd.comp (measurable_pi_apply k)))
  measurable_invFun := measurable_pi_lambda _ fun k =>
    (measurable_fst.comp ((measurable_pi_apply k).comp measurable_fst)).prodMk
      ((measurable_snd.comp ((measurable_pi_apply k).comp measurable_fst)).prodMk
        ((measurable_pi_apply k).comp measurable_snd))

lemma measurePreserving_diracModeAssocN_symm (m : ℝ) (n : ℕ) :
    MeasurePreserving (diracModeAssocN n).symm
      ((Measure.count : Measure (Fin n → Bool × Fin 2)).prod (prodMeasure (onShellMeasure m) n))
      (prodMeasure (diracModeMeasure m) n) := by
  refine ⟨(diracModeAssocN n).symm.measurable, (Measure.pi_eq fun A hA => ?_).symm⟩
  rw [Measure.map_apply (diracModeAssocN n).symm.measurable (MeasurableSet.univ_pi hA),
    Measure.prod_apply ((diracModeAssocN n).symm.measurable (MeasurableSet.univ_pi hA)),
    lintegral_count, tsum_fintype]
  have hslice (bs : Fin n → Bool × Fin 2) :
      prodMeasure (onShellMeasure m) n (Prod.mk bs ⁻¹' ((diracModeAssocN n).symm ⁻¹' Set.univ.pi A)) =
        ∏ k : Fin n, onShellMeasure m {q : Fin 3 → ℝ | ((bs k).1, (bs k).2, q) ∈ A k} := by
    have hset : Prod.mk bs ⁻¹' ((diracModeAssocN n).symm ⁻¹' Set.univ.pi A) =
        Set.univ.pi (fun k : Fin n => {q : Fin 3 → ℝ | ((bs k).1, (bs k).2, q) ∈ A k}) := by
      ext q; simp [diracModeAssocN]
    rw [hset]; exact Measure.pi_pi (μ := fun _ : Fin n => onShellMeasure m)
      (fun k : Fin n => {q : Fin 3 → ℝ | ((bs k).1, (bs k).2, q) ∈ A k})
  simp_rw [hslice]
  rw [← Fintype.prod_sum (fun (k : Fin n) (p : Bool × Fin 2) =>
    onShellMeasure m {q : Fin 3 → ℝ | (p.1, p.2, q) ∈ A k})]
  refine Finset.prod_congr rfl fun k _ => ?_
  have h1 := (measurePreserving_diracModeAssoc m).symm.measure_preimage (hA k).nullMeasurableSet
  rw [Measure.prod_apply ((diracModeAssoc).symm.measurable (hA k)), lintegral_count, tsum_fintype] at h1
  exact h1

lemma measurePreserving_diracModeAssocN (m : ℝ) (n : ℕ) :
    MeasurePreserving (diracModeAssocN n) (prodMeasure (diracModeMeasure m) n)
      ((Measure.count : Measure (Fin n → Bool × Fin 2)).prod (prodMeasure (onShellMeasure m) n)) :=
  (measurePreserving_diracModeAssocN_symm m n).symm (diracModeAssocN n).symm

lemma ae_diracModeN_slice {m : ℝ} {n : ℕ} {P : (Fin n → DiracModeIdx) → Prop}
    (h : ∀ᵐ x ∂(prodMeasure (diracModeMeasure m) n), P x) (bs : Fin n → Bool × Fin 2) :
    ∀ᵐ q ∂(prodMeasure (onShellMeasure m) n), P (fun k => ((bs k).1, (bs k).2, q k)) :=
  (ae_count_prod_iff.mp ((measurePreserving_diracModeAssocN_symm m n).quasiMeasurePreserving.ae h)) bs

/-- Unitary slicing of `n`-particle Dirac `L²` into `4ⁿ` momentum-space `L²` fibers. -/
def diracSliceEquivN (m : ℝ) (n : ℕ) :
    Lp ℂ 2 (prodMeasure (diracModeMeasure m) n) ≃ₗᵢ[ℂ]
      PiLp 2 (fun _ : Fin n → Bool × Fin 2 => Lp ℂ 2 (prodMeasure (onShellMeasure m) n)) :=
  let eq1 : Lp ℂ 2 (prodMeasure (diracModeMeasure m) n) ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((Measure.count : Measure (Fin n → Bool × Fin 2)).prod (prodMeasure (onShellMeasure m) n)) :=
    { toLinearEquiv :=
        { toFun := Lp.compMeasurePreservingₗᵢ ℂ (diracModeAssocN n).symm (measurePreserving_diracModeAssocN_symm m n)
          invFun := Lp.compMeasurePreservingₗᵢ ℂ (diracModeAssocN n) (measurePreserving_diracModeAssocN m n)
          map_add' := fun f₁ f₂ => map_add (Lp.compMeasurePreservingₗᵢ ℂ (diracModeAssocN n).symm (measurePreserving_diracModeAssocN_symm m n)) f₁ f₂
          map_smul' := fun c f => map_smul (Lp.compMeasurePreservingₗᵢ ℂ (diracModeAssocN n).symm (measurePreserving_diracModeAssocN_symm m n)) c f
          left_inv := fun f => Lp.ext (by
            filter_upwards [Lp.coeFn_compMeasurePreserving
                (Lp.compMeasurePreservingₗᵢ ℂ (diracModeAssocN n).symm (measurePreserving_diracModeAssocN_symm m n) f)
                (measurePreserving_diracModeAssocN m n),
              (measurePreserving_diracModeAssocN m n).quasiMeasurePreserving.ae_eq_comp
                (Lp.coeFn_compMeasurePreserving f (measurePreserving_diracModeAssocN_symm m n))] with x h1 h2
            simp only [Function.comp_apply, MeasurableEquiv.symm_apply_apply] at h2
            exact h1.trans h2)
          right_inv := fun g => Lp.ext (by
            filter_upwards [Lp.coeFn_compMeasurePreserving
                (Lp.compMeasurePreservingₗᵢ ℂ (diracModeAssocN n) (measurePreserving_diracModeAssocN m n) g)
                (measurePreserving_diracModeAssocN_symm m n),
              (measurePreserving_diracModeAssocN_symm m n).quasiMeasurePreserving.ae_eq_comp
                (Lp.coeFn_compMeasurePreserving g (measurePreserving_diracModeAssocN m n))] with p h1 h2
            simp only [Function.comp_apply, MeasurableEquiv.apply_symm_apply] at h2
            exact h1.trans h2) }
      norm_map' := (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_diracModeAssocN_symm m n)).norm_map }
  eq1.trans (lpCountProdEquiv (Fin n → Bool × Fin 2) (prodMeasure (onShellMeasure m) n))

lemma diracSliceEquivN_coeFn (m : ℝ) (n : ℕ)
    (f : Lp ℂ 2 (prodMeasure (diracModeMeasure m) n)) (bs : Fin n → Bool × Fin 2) :
    (diracSliceEquivN m n f bs : (Fin n → (Fin 3 → ℝ)) → ℂ) =ᵐ[prodMeasure (onShellMeasure m) n]
      fun q => f (fun k => ((bs k).1, (bs k).2, q k)) := by
  let g := Lp.compMeasurePreservingₗᵢ ℂ (diracModeAssocN n).symm (measurePreserving_diracModeAssocN_symm m n) f
  filter_upwards [lpCountProdEquiv_coeFn g bs,
    (ae_count_prod_iff.mp (Lp.coeFn_compMeasurePreserving f (measurePreserving_diracModeAssocN_symm m n))) bs] with q h1 h2
  exact h1.trans h2

/-! ### Section 2: `n`-Particle Rapidity-Adapted Spinor Gauge `diracRapidityGaugeN` -/

private def diracRapidityGaugeNRaw {m : ℝ} (hm : 0 < m) {n : ℕ} (isInv : Bool)
    (f : Lp ℂ 2 (prodMeasure (diracModeMeasure m) n)) (x : Fin n → DiracModeIdx) : ℂ :=
  ∑ s' : Fin n → Fin 2,
    (∏ k : Fin n, wignerSpinHalfMat (x k).1
      (if isInv then rapidityGaugeRot hm (x k).2.2 else (rapidityGaugeRot hm (x k).2.2)⁻¹)
      (x k).2.1 (s' k)) * f (fun k => ((x k).1, s' k, (x k).2.2))

private lemma diracRapidityGaugeNRaw_eq_shiftSum {m : ℝ} (hm : 0 < m) {n : ℕ} (isInv : Bool)
    (f : Lp ℂ 2 (prodMeasure (diracModeMeasure m) n)) (x : Fin n → DiracModeIdx) :
    diracRapidityGaugeNRaw hm isInv f x =
      ∑ τ : Fin n → Fin 2,
        (∏ k : Fin n, wignerSpinHalfMat (x k).1
          (if isInv then rapidityGaugeRot hm (x k).2.2 else (rapidityGaugeRot hm (x k).2.2)⁻¹)
          (x k).2.1 ((x k).2.1 + τ k)) * f (diracModeShiftPi hm 1 τ x) := by
  unfold diracRapidityGaugeNRaw
  let e : (Fin n → Fin 2) ≃ (Fin n → Fin 2) :=
    { toFun := fun τ k => (x k).2.1 + τ k, invFun := fun s' k => s' k - (x k).2.1,
      left_inv := fun τ => funext fun k => add_sub_cancel_left _ _,
      right_inv := fun s' => funext fun k => add_sub_cancel _ _ }
  rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun τ _ => ?_
  congr 1; congr 1; funext k
  change ((x k).1, (x k).2.1 + τ k, (x k).2.2) = ((x k).1, (x k).2.1 + τ k, boostSpatial hm 1 (x k).2.2)
  rw [congr_fun (boostSpatial_one hm) _]; rfl

private lemma continuous_rapidityGauge_entry {m : ℝ} (hm : 0 < m) (isInv : Bool) (t : Fin 2) :
    Continuous fun x : DiracModeIdx =>
      wignerSpinHalfMat x.1 (if isInv then rapidityGaugeRot hm x.2.2 else (rapidityGaugeRot hm x.2.2)⁻¹)
        x.2.1 (x.2.1 + t) := by
  have hmat : Continuous fun q : Fin 3 → ℝ =>
      (if isInv then rapidityGaugeRot hm q else (rapidityGaugeRot hm q)⁻¹).1.1 := by
    cases isInv
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hconj : (fun q : Fin 3 → ℝ => ((rapidityGaugeRot hm q)⁻¹).1.1) =
          fun q => (rapidityGaugeRot hm q).1.1ᴴ := funext fun q => by
        have h1 : (rapidityGaugeRot hm q).1.1ᴴ * (rapidityGaugeRot hm q).1.1 = 1 :=
          mul_eq_one_comm.mp (rapidityGaugeRot hm q).2
        have h2 : (rapidityGaugeRot hm q).1.1 * ((rapidityGaugeRot hm q)⁻¹).1.1 = 1 :=
          congr_arg (fun U : SU2 => U.1.1) (mul_inv_cancel (rapidityGaugeRot hm q))
        calc ((rapidityGaugeRot hm q)⁻¹).1.1
            = ((rapidityGaugeRot hm q).1.1ᴴ * (rapidityGaugeRot hm q).1.1) * ((rapidityGaugeRot hm q)⁻¹).1.1 := by rw [h1, Matrix.one_mul]
          _ = (rapidityGaugeRot hm q).1.1ᴴ * ((rapidityGaugeRot hm q).1.1 * ((rapidityGaugeRot hm q)⁻¹).1.1) := Matrix.mul_assoc _ _ _
          _ = (rapidityGaugeRot hm q).1.1ᴴ := by rw [h2, Matrix.mul_one]
      rw [hconj]; refine continuous_pi fun i => continuous_pi fun j => ?_
      exact Complex.continuous_conj.comp ((continuous_apply i).comp ((continuous_apply j).comp (continuous_rapidityGaugeRot_val hm)))
    · simp only [↓reduceIte]; exact continuous_rapidityGaugeRot_val hm
  have h1 (b : Bool) (s : Fin 2) : Continuous fun q : Fin 3 → ℝ =>
      wignerSpinHalfMat b (if isInv then rapidityGaugeRot hm q else (rapidityGaugeRot hm q)⁻¹) s (s + t) := by
    have hM := (continuous_apply (s + t)).comp ((continuous_apply s).comp hmat)
    cases b; · exact hM
    · exact Complex.continuous_conj.comp hM
  rw [continuous_iff_continuousAt]; intro ⟨b, s, q⟩
  have hopen : IsOpen (({b} : Set Bool) ×ˢ (({s} : Set (Fin 2)) ×ˢ (Set.univ : Set (Fin 3 → ℝ)))) :=
    (isOpen_discrete {b}).prod ((isOpen_discrete {s}).prod isOpen_univ)
  exact ((h1 b s).comp (continuous_snd.comp continuous_snd)).continuousAt.congr
    (Filter.eventually_of_mem (hopen.mem_nhds ⟨rfl, rfl, trivial⟩)
      fun ⟨b', s', q'⟩ ⟨hb, hs, _⟩ => by rw [Set.mem_singleton_iff] at hb hs; subst hb hs; rfl)

private lemma diracRapidityGaugeNRaw_memLp {m : ℝ} (hm : 0 < m) {n : ℕ} (isInv : Bool)
    (f : Lp ℂ 2 (prodMeasure (diracModeMeasure m) n)) :
    MemLp (diracRapidityGaugeNRaw hm isInv f) 2 (prodMeasure (diracModeMeasure m) n) := by
  rw [show diracRapidityGaugeNRaw hm isInv f = _ from funext (diracRapidityGaugeNRaw_eq_shiftSum hm isInv f)]
  refine memLp_finsetSum Finset.univ fun τ _ => ?_
  have hc : Continuous fun x : Fin n → DiracModeIdx =>
      ∏ k : Fin n, wignerSpinHalfMat (x k).1
        (if isInv then rapidityGaugeRot hm (x k).2.2 else (rapidityGaugeRot hm (x k).2.2)⁻¹)
        (x k).2.1 ((x k).2.1 + τ k) :=
    continuous_finsetProd _ fun k _ => (continuous_rapidityGauge_entry hm isInv (τ k)).comp (continuous_apply k)
  have hf_shift : MemLp (fun x => f (diracModeShiftPi hm 1 τ x)) 2 (prodMeasure (diracModeMeasure m) n) :=
    (Lp.memLp f).comp_measurePreserving (measurePreserving_diracModeShiftPi hm n 1 τ)
  refine MemLp.mono' hf_shift.norm (hc.aestronglyMeasurable.mul hf_shift.1) (ae_of_all _ fun x => ?_)
  rw [norm_mul]
  refine mul_le_of_le_one_left (norm_nonneg _) ?_
  rw [norm_prod]
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun k _ => norm_wignerSpinHalfMat_entry_le_one _ _ _ _

private lemma prod_unitary_orth_dirac {n : ℕ} (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (hU : ∀ k, (U k)ᴴ * U k = 1) (s' s'' : Fin n → Fin 2) :
    (∑ s : Fin n → Fin 2, ∏ k : Fin n, star (U k (s k) (s' k)) * U k (s k) (s'' k)) =
      if s'' = s' then 1 else 0 := by
  rw [← Fintype.prod_sum fun k t => star (U k t (s' k)) * U k t (s'' k)]
  have hent (k : Fin n) : (∑ t : Fin 2, star (U k t (s' k)) * U k t (s'' k)) = if s' k = s'' k then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using congr_fun (congr_fun (hU k) (s' k)) (s'' k)
  simp_rw [hent]; by_cases h : s'' = s'
  · subst h; simp
  · rw [if_neg h]; obtain ⟨k, hk⟩ : ∃ k, s' k ≠ s'' k := by
      by_contra hall; push Not at hall; exact h (funext fun k => (hall k).symm)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)

private lemma sum_unitary_prod_norm_sq_dirac {n : ℕ} (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (hU : ∀ k, (U k)ᴴ * U k = 1) (c : (Fin n → Fin 2) → ℂ) :
    ∑ s : Fin n → Fin 2, ‖∑ s' : Fin n → Fin 2, (∏ k : Fin n, U k (s k) (s' k)) * c s'‖ ^ 2 =
      ∑ s' : Fin n → Fin 2, ‖c s'‖ ^ 2 := by
  refine Complex.ofReal_injective ?_; push_cast
  have hsq (z : ℂ) : (‖z‖ : ℂ) ^ 2 = star z * z := by rw [Complex.star_def, Complex.conj_mul']
  simp_rw [hsq]
  have h1 : ∀ s : Fin n → Fin 2,
      star (∑ s', (∏ k, U k (s k) (s' k)) * c s') * (∑ s'', (∏ k, U k (s k) (s'' k)) * c s'') =
      ∑ s', ∑ s'', (star (c s') * c s'') * (∏ k, star (U k (s k) (s' k)) * U k (s k) (s'' k)) := fun s => by
    rw [star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun s' _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s'' _ => ?_
    rw [star_mul, star_prod, Finset.prod_mul_distrib]; ring
  simp_rw [h1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [Finset.sum_comm]
  have h2 : ∑ s'' : Fin n → Fin 2, ∑ s : Fin n → Fin 2,
      (star (c s') * c s'') * (∏ k, star (U k (s k) (s' k)) * U k (s k) (s'' k)) =
      ∑ s'' : Fin n → Fin 2, (star (c s') * c s'') * (if s'' = s' then 1 else 0) :=
    Finset.sum_congr rfl fun s'' _ => by rw [← Finset.mul_sum, prod_unitary_orth_dirac U hU s' s'']
  rw [h2, Finset.sum_eq_single s' (fun s'' _ hne => by simp [hne]) (by simp)]; simp

private lemma diracRapidityGaugeNRaw_comp_inv {m : ℝ} (hm : 0 < m) {n : ℕ} (isInv : Bool)
    (f : Lp ℂ 2 (prodMeasure (diracModeMeasure m) n)) :
    (diracRapidityGaugeNRaw_memLp hm (!isInv) ((diracRapidityGaugeNRaw_memLp hm isInv f).toLp _)).toLp _ = f := by
  let g := (diracRapidityGaugeNRaw_memLp hm isInv f).toLp _
  have hshift (τ : Fin n → Fin 2) : ∀ᵐ x ∂(prodMeasure (diracModeMeasure m) n),
      g (diracModeShiftPi hm 1 τ x) = diracRapidityGaugeNRaw hm isInv f (diracModeShiftPi hm 1 τ x) :=
    (measurePreserving_diracModeShiftPi hm n 1 τ).quasiMeasurePreserving.ae (diracRapidityGaugeNRaw_memLp hm isInv f).coeFn_toLp
  apply Lp.ext
  filter_upwards [(diracRapidityGaugeNRaw_memLp hm (!isInv) g).coeFn_toLp, ae_all_iff.mpr hshift] with x h1 h2
  change ((diracRapidityGaugeNRaw_memLp hm (!isInv) g).toLp _) x = f x
  rw [h1, diracRapidityGaugeNRaw_eq_shiftSum]
  have h2' (s' : Fin n → Fin 2) : g (fun k => ((x k).1, s' k, (x k).2.2)) =
      diracRapidityGaugeNRaw hm isInv f (fun k => ((x k).1, s' k, (x k).2.2)) := by
    have hτ := h2 (fun k => s' k - (x k).2.1)
    have harg : diracModeShiftPi hm 1 (fun k => s' k - (x k).2.1) x = fun k => ((x k).1, s' k, (x k).2.2) :=
      funext fun k => Prod.ext rfl (Prod.ext (add_sub_cancel _ _) (congr_fun (boostSpatial_one hm) _))
    rwa [harg] at hτ
  rw [← diracRapidityGaugeNRaw_eq_shiftSum]; unfold diracRapidityGaugeNRaw
  rw [show (∑ s' : Fin n → Fin 2,
      (∏ k, wignerSpinHalfMat (x k).1 (if !isInv then rapidityGaugeRot hm (x k).2.2 else (rapidityGaugeRot hm (x k).2.2)⁻¹) (x k).2.1 (s' k)) *
        g (fun k => ((x k).1, s' k, (x k).2.2))) =
      ∑ s' : Fin n → Fin 2, ∑ s'' : Fin n → Fin 2,
        (∏ k, wignerSpinHalfMat (x k).1 (if !isInv then rapidityGaugeRot hm (x k).2.2 else (rapidityGaugeRot hm (x k).2.2)⁻¹) (x k).2.1 (s' k)) *
        (∏ k, wignerSpinHalfMat (x k).1 (if isInv then rapidityGaugeRot hm (x k).2.2 else (rapidityGaugeRot hm (x k).2.2)⁻¹) (s' k) (s'' k)) *
        f (fun k => ((x k).1, s'' k, (x k).2.2)) from Finset.sum_congr rfl fun s' _ => by
      rw [h2' s']; unfold diracRapidityGaugeNRaw; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s'' _ => (mul_assoc _ _ _).symm]
  rw [Finset.sum_comm]
  have hterm (s'' : Fin n → Fin 2) :
      (∑ s' : Fin n → Fin 2,
        (∏ k, wignerSpinHalfMat (x k).1 (if !isInv then rapidityGaugeRot hm (x k).2.2 else (rapidityGaugeRot hm (x k).2.2)⁻¹) (x k).2.1 (s' k)) *
        (∏ k, wignerSpinHalfMat (x k).1 (if isInv then rapidityGaugeRot hm (x k).2.2 else (rapidityGaugeRot hm (x k).2.2)⁻¹) (s' k) (s'' k)) *
        f (fun k => ((x k).1, s'' k, (x k).2.2))) =
      (if (fun k => (x k).2.1) = s'' then 1 else 0) * f (fun k => ((x k).1, s'' k, (x k).2.2)) := by
    rw [← Finset.sum_mul]; congr 1
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum fun k t =>
      wignerSpinHalfMat (x k).1 (if !isInv then rapidityGaugeRot hm (x k).2.2 else (rapidityGaugeRot hm (x k).2.2)⁻¹) (x k).2.1 t *
      wignerSpinHalfMat (x k).1 (if isInv then rapidityGaugeRot hm (x k).2.2 else (rapidityGaugeRot hm (x k).2.2)⁻¹) t (s'' k)]
    have hmul (k : Fin n) : (∑ t : Fin 2,
        wignerSpinHalfMat (x k).1 (if !isInv then rapidityGaugeRot hm (x k).2.2 else (rapidityGaugeRot hm (x k).2.2)⁻¹) (x k).2.1 t *
        wignerSpinHalfMat (x k).1 (if isInv then rapidityGaugeRot hm (x k).2.2 else (rapidityGaugeRot hm (x k).2.2)⁻¹) t (s'' k)) =
        if (x k).2.1 = s'' k then 1 else 0 := by
      have hprod : (if !isInv then rapidityGaugeRot hm (x k).2.2 else (rapidityGaugeRot hm (x k).2.2)⁻¹) *
          (if isInv then rapidityGaugeRot hm (x k).2.2 else (rapidityGaugeRot hm (x k).2.2)⁻¹) = 1 := by
        cases isInv
        · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, mul_inv_cancel]
        · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, inv_mul_cancel]
      have h := congr_fun (congr_fun (wignerSpinHalfMat_mul (x k).1
        (if !isInv then rapidityGaugeRot hm (x k).2.2 else (rapidityGaugeRot hm (x k).2.2)⁻¹)
        (if isInv then rapidityGaugeRot hm (x k).2.2 else (rapidityGaugeRot hm (x k).2.2)⁻¹)) (x k).2.1) (s'' k)
      rw [hprod, wignerSpinHalfMat_one, Matrix.mul_apply, Matrix.one_apply] at h; exact h.symm
    simp_rw [hmul]; by_cases h : (fun k => (x k).2.1) = s''
    · rw [if_pos h]; refine Finset.prod_eq_one fun k _ => if_pos (congr_fun h k)
    · rw [if_neg h]; obtain ⟨k, hk⟩ : ∃ k, (x k).2.1 ≠ s'' k := by
        by_contra hall; push Not at hall; exact h (funext hall)
      exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)
  simp_rw [hterm]
  rw [Finset.sum_eq_single (fun k => (x k).2.1) (fun s'' _ hne => by rw [if_neg hne.symm, zero_mul]) (by simp),
    if_pos rfl, one_mul]

/-- `n`-particle rapidity-adapted `SU(2)` spinor gauge `diracRapidityGaugeN hm n`. -/
def diracRapidityGaugeN {m : ℝ} (hm : 0 < m) (n : ℕ) :
    Lp ℂ 2 (prodMeasure (diracModeMeasure m) n) ≃ₗᵢ[ℂ] Lp ℂ 2 (prodMeasure (diracModeMeasure m) n) where
  toLinearEquiv :=
    { toFun := fun f => (diracRapidityGaugeNRaw_memLp hm false f).toLp _
      invFun := fun f => (diracRapidityGaugeNRaw_memLp hm true f).toLp _
      map_add' := fun f₁ f₂ => Lp.ext (by
        have hshift (τ : Fin n → Fin 2) := (measurePreserving_diracModeShiftPi hm n 1 τ).quasiMeasurePreserving.ae (Lp.coeFn_add f₁ f₂)
        filter_upwards [(diracRapidityGaugeNRaw_memLp hm false (f₁ + f₂)).coeFn_toLp,
          Lp.coeFn_add ((diracRapidityGaugeNRaw_memLp hm false f₁).toLp _) ((diracRapidityGaugeNRaw_memLp hm false f₂).toLp _),
          (diracRapidityGaugeNRaw_memLp hm false f₁).coeFn_toLp, (diracRapidityGaugeNRaw_memLp hm false f₂).coeFn_toLp,
          ae_all_iff.mpr hshift] with x h12 ha h1 h2 hfa
        change ((diracRapidityGaugeNRaw_memLp hm false (f₁ + f₂)).toLp _) x = _
        rw [h12, ha, Pi.add_apply, h1, h2, diracRapidityGaugeNRaw_eq_shiftSum, diracRapidityGaugeNRaw_eq_shiftSum,
          diracRapidityGaugeNRaw_eq_shiftSum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun τ _ => by rw [hfa τ, Pi.add_apply, mul_add])
      map_smul' := fun c f => Lp.ext (by
        have hshift (τ : Fin n → Fin 2) := (measurePreserving_diracModeShiftPi hm n 1 τ).quasiMeasurePreserving.ae (Lp.coeFn_smul c f)
        filter_upwards [(diracRapidityGaugeNRaw_memLp hm false (c • f)).coeFn_toLp,
          Lp.coeFn_smul c ((diracRapidityGaugeNRaw_memLp hm false f).toLp _),
          (diracRapidityGaugeNRaw_memLp hm false f).coeFn_toLp, ae_all_iff.mpr hshift] with x h1 hs h2 hfc
        change ((diracRapidityGaugeNRaw_memLp hm false (c • f)).toLp _) x = _
        rw [h1, RingHom.id_apply, hs, Pi.smul_apply, smul_eq_mul, h2, diracRapidityGaugeNRaw_eq_shiftSum, diracRapidityGaugeNRaw_eq_shiftSum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun τ _ => by rw [hfc τ, Pi.smul_apply, smul_eq_mul]; ring)
      left_inv := fun f => diracRapidityGaugeNRaw_comp_inv hm false f
      right_inv := fun f => diracRapidityGaugeNRaw_comp_inv hm true f }
  norm_map' f := by
    let g := (diracRapidityGaugeNRaw_memLp hm false f).toLp _
    have hsq : ‖g‖ ^ 2 = ‖f‖ ^ 2 := by
      have hcard : (Fintype.card (Fin n → Fin 2) : ℝ) ≠ 0 := by positivity
      refine mul_left_cancel₀ hcard ?_
      let hsh_eq (τ : Fin n → Fin 2) : (Fin n → DiracModeIdx) ≃ᵐ (Fin n → DiracModeIdx) :=
        { toFun := diracModeShiftPi hm 1 τ
          invFun := diracModeShiftPi hm 1 (fun k => -τ k)
          left_inv := fun x => funext fun k => Prod.ext rfl (Prod.ext (add_neg_cancel_right _ _)
            (by change boostSpatial hm 1 (boostSpatial hm 1 (x k).2.2) = (x k).2.2; rw [congr_fun (boostSpatial_one hm), congr_fun (boostSpatial_one hm)]; rfl))
          right_inv := fun x => funext fun k => Prod.ext rfl (Prod.ext (neg_add_cancel_right _ _)
            (by change boostSpatial hm 1 (boostSpatial hm 1 (x k).2.2) = (x k).2.2; rw [congr_fun (boostSpatial_one hm), congr_fun (boostSpatial_one hm)]; rfl))
          measurable_toFun := (measurePreserving_diracModeShiftPi hm n 1 τ).measurable
          measurable_invFun := (measurePreserving_diracModeShiftPi hm n 1 (fun k => -τ k)).measurable }
      have hL : (Fintype.card (Fin n → Fin 2) : ℝ) * ‖g‖ ^ 2 =
          ∫ x, ∑ τ : Fin n → Fin 2, ‖g (diracModeShiftPi hm 1 τ x)‖ ^ 2 ∂(prodMeasure (diracModeMeasure m) n) := by
        rw [integral_finsetSum Finset.univ (f := fun τ x => ‖g (diracModeShiftPi hm 1 τ x)‖ ^ 2) fun τ _ =>
          ((Lp.memLp g).comp_measurePreserving (measurePreserving_diracModeShiftPi hm n 1 τ)).norm.integrable_sq]
        have hterm (τ : Fin n → Fin 2) : ∫ x, ‖g (diracModeShiftPi hm 1 τ x)‖ ^ 2 ∂(prodMeasure (diracModeMeasure m) n) = ‖g‖ ^ 2 := by
          rw [(measurePreserving_diracModeShiftPi hm n 1 τ).integral_comp (hsh_eq τ).measurableEmbedding (fun x => ‖g x‖ ^ 2),
            ← lp_norm_sq_eq_integral_dirac]
        simp_rw [hterm]; simp
      have hR : (Fintype.card (Fin n → Fin 2) : ℝ) * ‖f‖ ^ 2 =
          ∫ x, ∑ τ : Fin n → Fin 2, ‖f (diracModeShiftPi hm 1 τ x)‖ ^ 2 ∂(prodMeasure (diracModeMeasure m) n) := by
        rw [integral_finsetSum Finset.univ (f := fun τ x => ‖f (diracModeShiftPi hm 1 τ x)‖ ^ 2) fun τ _ =>
          ((Lp.memLp f).comp_measurePreserving (measurePreserving_diracModeShiftPi hm n 1 τ)).norm.integrable_sq]
        have hterm (τ : Fin n → Fin 2) : ∫ x, ‖f (diracModeShiftPi hm 1 τ x)‖ ^ 2 ∂(prodMeasure (diracModeMeasure m) n) = ‖f‖ ^ 2 := by
          rw [(measurePreserving_diracModeShiftPi hm n 1 τ).integral_comp (hsh_eq τ).measurableEmbedding (fun x => ‖f x‖ ^ 2),
            ← lp_norm_sq_eq_integral_dirac]
        simp_rw [hterm]; simp
      rw [hL, hR]; refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.mpr fun τ : Fin n → Fin 2 =>
        (measurePreserving_diracModeShiftPi hm n 1 τ).quasiMeasurePreserving.ae (diracRapidityGaugeNRaw_memLp hm false f).coeFn_toLp] with x hx
      let e : (Fin n → Fin 2) ≃ (Fin n → Fin 2) :=
        { toFun := fun τ k => (x k).2.1 + τ k, invFun := fun s k => s k - (x k).2.1,
          left_inv := fun τ => funext fun k => add_sub_cancel_left _ _,
          right_inv := fun s => funext fun k => add_sub_cancel _ _ }
      have hb (k : Fin n) : boostSpatial hm 1 (x k).2.2 = (x k).2.2 := congr_fun (boostSpatial_one hm) _
      have harg (s : Fin n → Fin 2) : diracModeShiftPi hm 1 (e.symm s) x = fun k => ((x k).1, s k, (x k).2.2) :=
        funext fun k => Prod.ext rfl (Prod.ext (by change (x k).2.1 + (s k - (x k).2.1) = s k; exact add_sub_cancel _ _) (hb k))
      have h1 : ∑ τ : Fin n → Fin 2, ‖g (diracModeShiftPi hm 1 τ x)‖ ^ 2 =
          ∑ s : Fin n → Fin 2, ‖∑ s' : Fin n → Fin 2,
            (∏ k, wignerSpinHalfMat (x k).1 (rapidityGaugeRot hm (x k).2.2)⁻¹ (s k) (s' k)) *
              f (fun k => ((x k).1, s' k, (x k).2.2))‖ ^ 2 := by
        rw [← Equiv.sum_comp e.symm]; refine Finset.sum_congr rfl fun s _ => ?_
        rw [hx (e.symm s), harg s]; rfl
      have h2 : ∑ τ : Fin n → Fin 2, ‖f (diracModeShiftPi hm 1 τ x)‖ ^ 2 =
          ∑ s' : Fin n → Fin 2, ‖f (fun k => ((x k).1, s' k, (x k).2.2))‖ ^ 2 := by
        rw [← Equiv.sum_comp e.symm]; refine Finset.sum_congr rfl fun s _ => by rw [harg s]
      rw [h1, h2]
      exact sum_unitary_prod_norm_sq_dirac (fun k => wignerSpinHalfMat (x k).1 (rapidityGaugeRot hm (x k).2.2)⁻¹)
        (fun k => wignerSpinHalfMat_conjTranspose_mul _ _) _
    change ‖g‖ = ‖f‖; nlinarith [norm_nonneg g, norm_nonneg f]

lemma diracRapidityGaugeN_coeFn {m : ℝ} (hm : 0 < m) (n : ℕ)
    (f : Lp ℂ 2 (prodMeasure (diracModeMeasure m) n)) :
    (diracRapidityGaugeN hm n f : (Fin n → DiracModeIdx) → ℂ) =ᵐ[prodMeasure (diracModeMeasure m) n]
      fun x => ∑ s' : Fin n → Fin 2,
        (∏ k : Fin n, wignerSpinHalfMat (x k).1 (rapidityGaugeRot hm (x k).2.2)⁻¹ (x k).2.1 (s' k)) *
          f (fun k => ((x k).1, s' k, (x k).2.2)) :=
  (diracRapidityGaugeNRaw_memLp hm false f).coeFn_toLp

end
end SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D
