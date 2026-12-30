/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDGeneralWightmanNPointBridge

/-!
# Non-Vacuous Multi-Point & Non-Measure Tempered-Distribution Witnesses

Provides two explicit non-vacuous witnesses for the finite-order tempered forward-cone
distribution framework `DirHDTemperedNPointData`:

1. **`massiveShellTemperedData M hM k d` (`∀ M > 0, k : ℕ, d : ℕ`):**
   product of `k` copies of the 1+1D massive hyperboloid measure `dη` (`z = M cosh η + i M sinh η`)
   with arbitrary derivative order `d : ℕ`, proving both holomorphy on `ForwardTube2D k` and exact
   `SO⁺(1, 1)` boost invariance of `dirHDTemperedTube` for all `k, d : ℕ`.
2. **`diracDerivOrderOne` & `diracDerivOrderOne_not_represented_by_orderZero`:**
   an explicit `derivOrder = 1` tempered distribution supported at `(1, 0) ∈ Γ_+` whose smeared
   2-point functional grows quadratically under large spatial separation `R → ∞`, together with a
   proof that NO `derivOrder = 0` cone-supported measure with bounded density can represent it.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology Classical
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

section NPointWitnesses

/-! ### 1. `∀ k, d : ℕ` 1+1D Massive-Shell Tempered Witness -/

/-- **Non-Vacuous `∀ k, d : ℕ` Multi-Point Massive-Shell Tempered Witness:**
product of `k` copies of the 1+1D massive hyperboloid measure `dη` (`z = M cosh η + i M sinh η`,
`M > 0`) at arbitrary derivative order `d : ℕ`. -/
def massiveShellTemperedData (M : ℝ) (hM : 0 < M) (k d : ℕ) : DirHDTemperedNPointData k where
  derivOrder := d
  ν := (volume : Measure (Fin k → ℝ)).map
    fun η j => ((M * Real.cosh (η j) : ℝ) : ℂ) + I * ((M * Real.sinh (η j) : ℝ) : ℂ)
  coneSupp := by
    have hm_map : Measurable (fun (η : Fin k → ℝ) (j : Fin k) =>
        ((M * Real.cosh (η j) : ℝ) : ℂ) + I * ((M * Real.sinh (η j) : ℝ) : ℂ)) :=
      measurable_pi_lambda _ fun j => by fun_prop
    have hms : MeasurableSet {p : Fin k → ℂ | ∀ j : Fin k, |(p j).im| ≤ (p j).re} := by
      rw [show {p : Fin k → ℂ | ∀ j : Fin k, |(p j).im| ≤ (p j).re} =
          ⋂ j : Fin k, {p : Fin k → ℂ | |(p j).im| ≤ (p j).re} by ext; simp]
      exact MeasurableSet.iInter fun j => measurableSet_le
        ((Complex.continuous_im.comp (continuous_apply j)).abs.measurable)
        (Complex.continuous_re.comp (continuous_apply j)).measurable
    refine (ae_map_iff hm_map.aemeasurable hms).mpr (ae_of_all _ fun η j => ?_)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
      Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, one_mul, zero_add]
    rw [abs_mul, abs_of_pos hM]
    refine mul_le_mul_of_nonneg_left ?_ hM.le
    rw [abs_le, Real.sinh_eq, Real.cosh_eq]
    constructor <;> linarith [Real.exp_pos (η j), Real.exp_pos (-(η j))]
  deg := 1
  tempered := by
    have hm_map : Measurable (fun (η : Fin k → ℝ) (j : Fin k) =>
        ((M * Real.cosh (η j) : ℝ) : ℂ) + I * ((M * Real.sinh (η j) : ℝ) : ℂ)) :=
      measurable_pi_lambda _ fun j => by fun_prop
    have hmf : Measurable (fun p : Fin k → ℂ => ∏ j : Fin k, (1 + (p j).re)⁻¹ ^ 1) :=
      Finset.measurable_prod Finset.univ fun j _ =>
        (measurable_const.add (Complex.continuous_re.comp (continuous_apply j)).measurable).inv.pow_const 1
    rw [integrable_map_measure hmf.aestronglyMeasurable hm_map.aemeasurable]
    have h1d : Integrable (fun t : ℝ => (1 + M * Real.cosh t)⁻¹) (volume : Measure ℝ) := by
      have hexp_int : Integrable (fun t : ℝ => (2 / M) * Real.exp (-|t|)) (volume : Measure ℝ) := by
        have hpos : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Set.Ioi 0) volume :=
          integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0 |>.congr_fun
            (fun t _ => by simp) measurableSet_Ioi
        have hneg : IntegrableOn (fun t : ℝ => Real.exp t) (Set.Iic 0) volume :=
          integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1) 0 |>.congr_fun
            (fun t _ => by simp) measurableSet_Iic
        have hboth : Integrable (fun t : ℝ => Real.exp (-|t|)) (volume : Measure ℝ) := by
          rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
          refine ⟨hneg.congr_fun (fun t ht => by simp [abs_of_nonpos (Set.mem_Iic.mp ht)]) measurableSet_Iic,
            hpos.congr_fun (fun t ht => by simp [abs_of_pos (Set.mem_Ioi.mp ht)]) measurableSet_Ioi⟩
        exact hboth.const_mul (2 / M)
      refine hexp_int.mono'
        ((continuous_const.add (continuous_const.mul Real.continuous_cosh)).inv₀
          (fun t => by have := Real.cosh_pos t; exact (by nlinarith : (0 : ℝ) < 1 + M * Real.cosh t).ne')).aestronglyMeasurable
        (ae_of_all _ fun t => ?_)
      have hc : (1 / 2 : ℝ) * Real.exp |t| ≤ Real.cosh t := by
        rw [Real.cosh_eq]
        rcases le_total 0 t with ht | ht
        · rw [abs_of_nonneg ht]; linarith [Real.exp_pos (-t)]
        · rw [abs_of_nonpos ht]; linarith [Real.exp_pos t]
      have hpos : 0 < 1 + M * Real.cosh t := by nlinarith [Real.exp_pos |t|]
      rw [Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_le_iff_one_le_mul₀ hpos]
      have hmul : Real.exp (-|t|) * Real.exp |t| = 1 := by rw [← Real.exp_add]; simp
      calc (1 : ℝ) = (2 / M) * ((M / 2) * (Real.exp (-|t|) * Real.exp |t|)) := by
            rw [hmul, mul_one]; field_simp [hM.ne']
        _ = (2 / M) * Real.exp (-|t|) * (M * ((1 / 2 : ℝ) * Real.exp |t|)) := by ring
        _ ≤ (2 / M) * Real.exp (-|t|) * (1 + M * Real.cosh t) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    exact (Integrable.fintype_prod fun _ : Fin k => h1d).congr (ae_of_all _ fun η =>
      Finset.prod_congr rfl fun j _ => by simp)
  ρ := fun _ => 1
  ρ_meas := aestronglyMeasurable_const
  ρ_bound := 1
  ρ_bound_nonneg := zero_le_one
  ρ_le := ae_of_all _ fun _ => by simp

/-- Exact `SO⁺(1, 1)` boost invariance of `dirHDTemperedTube (massiveShellTemperedData M hM k d)`
on `ForwardTube2D k` for every `M > 0`, `k : ℕ`, and derivative order `d : ℕ`. -/
theorem massiveShellTemperedData_lorentzBoost_invariant (M : ℝ) (hM : 0 < M) (k d : ℕ)
    (β : ℝ) (ζ : Fin k → ℂ × ℂ) :
    dirHDTemperedTube (massiveShellTemperedData M hM k d) (lorentzBoost2DVec k β ζ) =
      dirHDTemperedTube (massiveShellTemperedData M hM k d) ζ := by
  unfold dirHDTemperedTube massiveShellTemperedData; dsimp only
  rw [tubeDerivPoly_lorentzBoost2DVec]; congr 1
  have hm_map : Measurable (fun (η : Fin k → ℝ) (j : Fin k) =>
      ((M * Real.cosh (η j) : ℝ) : ℂ) + I * ((M * Real.sinh (η j) : ℝ) : ℂ)) :=
    measurable_pi_lambda _ fun j => by fun_prop
  have hcont (w : Fin k → ℂ × ℂ) : Continuous (fun p : Fin k → ℂ => (1 : ℂ) * ∏ j : Fin k, coneExpKernel (w j) (p j)) :=
    continuous_const.mul (continuous_finsetProd Finset.univ
      (f := fun j (p : Fin k → ℂ) => coneExpKernel (w j) (p j)) fun j _ => by unfold coneExpKernel; fun_prop)
  rw [integral_map hm_map.aemeasurable (hcont _).aestronglyMeasurable,
    integral_map hm_map.aemeasurable (hcont _).aestronglyMeasurable]
  let e : (Fin k → ℝ) ≃ᵐ (Fin k → ℝ) := MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.addRight (-β)
  have hmp : MeasurePreserving e volume volume := by
    refine ⟨e.measurable, ?_⟩
    change Measure.map (fun η j => η j + (-β)) (Measure.pi fun _ => volume) = Measure.pi fun _ => volume
    rw [Measure.pi_map_pi fun _ => (measurable_add_const (-β)).aemeasurable]
    congr 1; funext _; exact (measurePreserving_add_right volume (-β)).map_eq
  rw [← hmp.integral_comp' (f := e)]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  dsimp only; rw [one_mul, one_mul]
  refine Finset.prod_congr rfl fun j _ => ?_
  change coneExpKernel (lorentzBoost2D β (ζ j))
      (((M * Real.cosh (η j + (-β)) : ℝ) : ℂ) + I * ((M * Real.sinh (η j + (-β)) : ℝ) : ℂ)) = _
  rw [coneExpKernel_lorentzBoost2D]
  congr 1
  unfold minkMomBoost
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, one_mul]
    rw [show η j + -β = η j - β by ring, Real.cosh_sub, Real.sinh_sub]
    have hch := Real.cosh_sq_sub_sinh_sq β
    linear_combination M * Real.cosh (η j) * hch
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero, Complex.add_im, Complex.mul_im, one_mul]
    rw [show η j + -β = η j - β by ring, Real.cosh_sub, Real.sinh_sub]
    have hch := Real.cosh_sq_sub_sinh_sq β
    linear_combination M * Real.sinh (η j) * hch

/-! ### 2. Explicit Non-Measure (`derivOrder = 1`) Tempered-Distribution Witness -/

/-- Explicit `derivOrder = 1` tempered distribution supported at `(1, 0) ∈ Γ_+`:
`T = -(∂_E^2 - ∂_p^2) δ(E - 1, p)`, whose Laplace–Fourier tube function is
`((ζ 0).1 ^ 2 + (ζ 0).2 ^ 2) * exp(-(ζ 0).1)`. -/
def diracDerivOrderOne : DirHDTemperedNPointData 1 where
  derivOrder := 1
  ν := Measure.dirac (fun _ : Fin 1 => (1 : ℂ))
  coneSupp := by
    have hms : MeasurableSet {p : Fin 1 → ℂ | ∀ k : Fin 1, |(p k).im| ≤ (p k).re} := by
      rw [show {p : Fin 1 → ℂ | ∀ k : Fin 1, |(p k).im| ≤ (p k).re} =
          ⋂ k : Fin 1, {p : Fin 1 → ℂ | |(p k).im| ≤ (p k).re} by ext; simp]
      exact MeasurableSet.iInter fun k => measurableSet_le
        ((Complex.continuous_im.comp (continuous_apply k)).abs.measurable)
        (Complex.continuous_re.comp (continuous_apply k)).measurable
    rw [ae_dirac_iff hms]
    intro _; simp
  deg := 0
  tempered := integrable_dirac (by simp)
  ρ := fun _ => 1
  ρ_meas := aestronglyMeasurable_const
  ρ_bound := 1
  ρ_bound_nonneg := zero_le_one
  ρ_le := ae_of_all _ fun _ => by simp

/-- **Non-Measure Separation Witness:**
NO `derivOrder = 0` tempered cone distribution (i.e., no polynomially tempered cone-supported
measure with bounded density) can reproduce the smeared 2-point Wightman functional of
`diracDerivOrderOne`, because `diracDerivOrderOne` grows quadratically under large spatial
translations `R → ∞` while every `derivOrder = 0` functional stays uniformly bounded in `R`. -/
theorem diracDerivOrderOne_not_represented_by_orderZero :
    ¬ ∃ D₀ : DirHDTemperedNPointData 1, D₀.derivOrder = 0 ∧
      ∀ f : Fin 2 → TestFnR2, dirHDTemperedWightman D₀ f = dirHDTemperedWightman diracDerivOrderOne f := by
  rintro ⟨D₀, hd0, heq⟩
  let g : TestFnR2 := (scaledRadialDisk (1 / 4) (by norm_num)).fn
  have hg_nn : ∀ x, 0 ≤ g.toFun x := scaledRadialDisk_nonneg (by norm_num)
  have hg_int : ∫ x : ℝ × ℝ, g.toFun x = 1 := scaledRadialDisk_integral (by norm_num)
  have hg_supp : ∀ x, x ∉ euclidOpenDisk (1 / 4) → g.toFun x = 0 :=
    (scaledRadialDisk (1 / 4) (by norm_num)).diskSupp
  let fR (R : ℝ) : Fin 2 → TestFnR2 := ![g, g.translate (0, R)]
  -- Step 1: Any `derivOrder = 0` representation is uniformly bounded in `R`
  let M : ℝ := ∫ p : Fin 1 → ℂ, ‖D₀.ρ p * nPointMinkFourier ![g, g] p‖ ∂D₀.ν
  have hM_nn : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have hD0_le (R : ℝ) : ‖dirHDTemperedWightman D₀ (fR R)‖ ≤ M := by
    rw [dirHDTemperedWightman_zero_order D₀ hd0]
    refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun p => ?_))
    dsimp only [fR, nPointMinkFourier]
    rw [Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, norm_mul]
    rw [minkFourier_translate, norm_mul]
    have hker : ‖coneExpKernel (I * ((0 : ℝ) : ℂ), (R : ℂ)) (vertexMom p 1)‖ = 1 := by
      unfold coneExpKernel; rw [Complex.norm_exp]; simp
    rw [hker, one_mul]
  -- Step 2: `diracDerivOrderOne` has `(W(g, g.translate (0, R))).re ≥ (R² - R) / 2` for `R ≥ 2`
  have hD1_ge (R : ℝ) (hR : 2 ≤ R) :
      (R ^ 2 - R) / 2 ≤ (dirHDTemperedWightman diracDerivOrderOne (fR R)).re := by
    have hval : dirHDTemperedWightman diracDerivOrderOne (fR R) =
        nPointWeightedMinkFourier 1 (fR R) (fun _ => 1) := by
      unfold dirHDTemperedWightman diracDerivOrderOne; dsimp only
      rw [integral_dirac]; simp
    rw [hval]
    unfold nPointWeightedMinkFourier nPointShiftedWeightedMinkFourier
    change _ ≤ Complex.reCLM _
    have hint : Integrable (fun x : Fin 2 → ℝ × ℝ =>
        tubeDerivPoly 1 (fun k => (0, 0) +
          (I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ),
            (((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ))) *
        (∏ i : Fin 2, (((fR R i).toFun (x i) : ℝ) : ℂ)) *
        (∏ k : Fin 1, coneExpKernel
          (I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ),
            (((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ)) (1 : ℂ))) volume := by
      have hP : Continuous (fun x : Fin 2 → ℝ × ℝ =>
          tubeDerivPoly 1 (fun k => (0, 0) +
            (I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ),
              (((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ))) *
          (∏ k : Fin 1, coneExpKernel
            (I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ),
              (((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ)) (1 : ℂ))) :=
        ((differentiable_tubeDerivPoly 1).continuous.comp (continuous_pi fun _ => by fun_prop)).mul
          (continuous_finsetProd Finset.univ fun _ _ => by unfold coneExpKernel; fun_prop)
      have hF : Continuous (fun x : Fin 2 → ℝ × ℝ => ∏ i : Fin 2, (((fR R i).toFun (x i) : ℝ) : ℂ)) :=
        continuous_finsetProd Finset.univ fun i _ =>
          Complex.continuous_ofReal.comp ((fR R i).continuous.comp (continuous_apply i))
      have hcs : HasCompactSupport (fun x : Fin 2 → ℝ × ℝ => ∏ i : Fin 2, (((fR R i).toFun (x i) : ℝ) : ℂ)) := by
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_univ_pi fun i => (fR R i).hasCompactSupport) fun x hx i _ => ?_
        by_contra hni
        apply hx
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [image_eq_zero_of_notMem_tsupport hni])
      exact (hF.mul hP).integrable_of_hasCompactSupport hcs.mul_right |>.congr
        (ae_of_all _ fun x => by dsimp only [Pi.mul_apply]; ring)
    rw [← Complex.reCLM.integral_comp_comm hint]
    have htr_int : ∫ y : ℝ × ℝ, (g.translate (0, R)).toFun y = 1 := by
      have hsub : (fun y : ℝ × ℝ => (g.translate (0, R)).toFun y) = fun y => g.toFun (y - (0, R)) :=
        funext fun y => TestFnR2.translate_toFun _ _ _
      rw [hsub, integral_sub_right_eq_self]
      exact hg_int
    have hprod_int : (∫ x : Fin 2 → ℝ × ℝ, g.toFun (x 0) * (g.translate (0, R)).toFun (x 1)) = 1 := by
      have hf2 := integral_fintype_prod_eq_prod (ι := Fin 2)
        (μ := fun _ : Fin 2 => (volume : Measure (ℝ × ℝ)))
        (f := fun i y => if i = 0 then g.toFun y else (g.translate (0, R)).toFun y)
      simp only [Fin.prod_univ_two, ↓reduceIte, (by decide : (1 : Fin 2) ≠ 0), hg_int, htr_int, mul_one] at hf2
      exact hf2
    have hdom_int : Integrable (fun x : Fin 2 → ℝ × ℝ =>
        ((R ^ 2 - R) / 2) * (g.toFun (x 0) * (g.translate (0, R)).toFun (x 1))) volume := by
      have hi_f : ∀ i : Fin 2, Integrable (fun y : ℝ × ℝ =>
          if i = 0 then g.toFun y else (g.translate (0, R)).toFun y) (volume : Measure (ℝ × ℝ)) := fun i => by
        fin_cases i
        · exact g.integrable
        · exact (g.translate (0, R)).integrable
      exact ((Integrable.fintype_prod (ι := Fin 2)
        (μ := fun _ : Fin 2 => (volume : Measure (ℝ × ℝ))) hi_f).congr
        (ae_of_all _ fun x => by simp [Fin.prod_univ_two])).const_mul _
    calc (R ^ 2 - R) / 2
        = ∫ x : Fin 2 → ℝ × ℝ, ((R ^ 2 - R) / 2) * (g.toFun (x 0) * (g.translate (0, R)).toFun (x 1)) := by
          rw [integral_const_mul, hprod_int, mul_one]
      _ ≤ ∫ x : Fin 2 → ℝ × ℝ, Complex.reCLM _ := by
          refine integral_mono hdom_int (Complex.reCLM.integrable_comp hint) fun x => ?_
          dsimp only [Complex.reCLM_apply]
          by_cases hx0 : x 0 ∈ euclidOpenDisk (1 / 4)
          · by_cases hx1 : x 1 - (0, R) ∈ euclidOpenDisk (1 / 4)
            · have hre_val : (tubeDerivPoly 1 (fun k => (0, 0) +
                  (I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ),
                    (((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ))) *
                  (∏ i : Fin 2, (((fR R i).toFun (x i) : ℝ) : ℂ)) *
                  (∏ k : Fin 1, coneExpKernel
                    (I * (((x k.succ).1 - (x k.castSucc).1 : ℝ) : ℂ),
                      (((x k.succ).2 - (x k.castSucc).2 : ℝ) : ℂ)) (1 : ℂ))).re =
                  (-((x 1).1 - (x 0).1) ^ 2 + ((x 1).2 - (x 0).2) ^ 2) *
                    (g.toFun (x 0) * (g.translate (0, R)).toFun (x 1)) *
                    Real.cos (-((x 1).1 - (x 0).1)) := by
                simp only [tubeDerivPoly, Fin.prod_univ_one, Fin.prod_univ_two, Fin.succ_zero_eq_one,
                  Fin.castSucc_zero, pow_one, fR, Matrix.cons_val_zero, Matrix.cons_val_one, Prod.fst_add,
                  Prod.snd_add, zero_add, coneExpKernel, Complex.one_re, Complex.one_im, Complex.ofReal_one,
                  Complex.ofReal_zero, mul_one, mul_zero, add_zero]
                have hsq : (I * (((x 1).1 - (x 0).1 : ℝ) : ℂ)) ^ 2 + (((x 1).2 - (x 0).2 : ℝ) : ℂ) ^ 2 =
                    ((-((x 1).1 - (x 0).1) ^ 2 + ((x 1).2 - (x 0).2) ^ 2 : ℝ) : ℂ) := by
                  rw [mul_pow, Complex.I_sq]; push_cast; ring
                rw [hsq, show -(I * (((x 1).1 - (x 0).1 : ℝ) : ℂ)) = ((-((x 1).1 - (x 0).1) : ℝ) : ℂ) * I by
                  push_cast; ring, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.re_ofReal_mul,
                  Complex.exp_ofReal_mul_I_re]
              rw [hre_val]
              have hx0' : (x 0).1 ^ 2 + (x 0).2 ^ 2 < (1 / 4 : ℝ) ^ 2 := hx0
              have hx1' : (x 1).1 ^ 2 + ((x 1).2 - R) ^ 2 < (1 / 4 : ℝ) ^ 2 := by
                simpa [euclidOpenDisk] using hx1
              have ht0 : |(x 0).1| ≤ 1 / 4 := by
                rw [← abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), ← sq_le_sq]; nlinarith [sq_nonneg (x 0).2]
              have hs0 : |(x 0).2| ≤ 1 / 4 := by
                rw [← abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), ← sq_le_sq]; nlinarith [sq_nonneg (x 0).1]
              have ht1 : |(x 1).1| ≤ 1 / 4 := by
                rw [← abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), ← sq_le_sq]; nlinarith [sq_nonneg ((x 1).2 - R)]
              have hs1 : |(x 1).2 - R| ≤ 1 / 4 := by
                rw [← abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4), ← sq_le_sq]; nlinarith [sq_nonneg (x 1).1]
              have hdt : |((x 1).1 - (x 0).1)| ≤ 1 / 2 := by
                have h1 := abs_sub ((x 1).1) ((x 0).1)
                linarith
              have hcos : (1 / 2 : ℝ) ≤ Real.cos (-((x 1).1 - (x 0).1)) := by
                rw [Real.cos_neg, ← Real.cos_pi_div_three, ← Real.cos_abs ((x 1).1 - (x 0).1)]
                exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, by linarith [Real.two_le_pi]⟩
                  ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [Real.two_le_pi])
              have hds : R - 1 / 2 ≤ (x 1).2 - (x 0).2 := by
                have h1 := (abs_le.mp hs0).2
                have h2 := (abs_le.mp hs1).1
                linarith
              have hint_ge : R ^ 2 - R ≤ -((x 1).1 - (x 0).1) ^ 2 + ((x 1).2 - (x 0).2) ^ 2 := by
                have hdt2 : ((x 1).1 - (x 0).1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
                  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hdt 2
                have hds2 : (R - 1 / 2) ^ 2 ≤ ((x 1).2 - (x 0).2) ^ 2 :=
                  pow_le_pow_left₀ (by linarith) hds 2
                nlinarith
              have hgf_nn : 0 ≤ g.toFun (x 0) * (g.translate (0, R)).toFun (x 1) :=
                mul_nonneg (hg_nn _) (hg_nn _)
              have hR2 : 0 ≤ R ^ 2 - R := by nlinarith
              calc (R ^ 2 - R) / 2 * (g.toFun (x 0) * (g.translate (0, R)).toFun (x 1))
                  = (R ^ 2 - R) * (g.toFun (x 0) * (g.translate (0, R)).toFun (x 1)) * (1 / 2) := by ring
                _ ≤ (-((x 1).1 - (x 0).1) ^ 2 + ((x 1).2 - (x 0).2) ^ 2) *
                    (g.toFun (x 0) * (g.translate (0, R)).toFun (x 1)) *
                    Real.cos (-((x 1).1 - (x 0).1)) :=
                  mul_le_mul (mul_le_mul_of_nonneg_right hint_ge hgf_nn) hcos (by norm_num)
                    (mul_nonneg (hR2.trans hint_ge) hgf_nn)
            · have h0 : (g.translate (0, R)).toFun (x 1) = 0 := by
                rw [TestFnR2.translate_toFun]; exact hg_supp _ hx1
              simp only [fR, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h0,
                mul_zero, Complex.ofReal_zero, zero_mul, Complex.zero_re, le_rfl]
          · have h0 : g.toFun (x 0) = 0 := hg_supp _ hx0
            simp only [fR, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, h0,
              zero_mul, mul_zero, Complex.ofReal_zero, Complex.zero_re, le_rfl]
  -- Step 3: Contradiction at `R = max 2 (2 * M + 2)`
  let R : ℝ := max 2 (2 * M + 2)
  have hR2 : 2 ≤ R := le_max_left _ _
  have hRM : 2 * M + 2 ≤ R := le_max_right _ _
  have h1 := hD1_ge R hR2
  rw [← heq (fR R)] at h1
  have h2 : (dirHDTemperedWightman D₀ (fR R)).re ≤ M :=
    (Complex.re_le_norm _).trans (hD0_le R)
  nlinarith

end NPointWitnesses

end

end SymmetryPhysics.QFT2D.Phi42D
