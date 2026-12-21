/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wigner.MackeyCore

/-!
# Intertwiners and Commutant Classification for Massive (`m > 0`) Induced Poincaré Systems

1. **General Induced Massive System `(inducedMassiveRep hm σ hσ, inducedMassivePVM hm σ hσ)`:**
   Constructed on `Lp K 2 (lorentzInvMeasure m)` for any finite-dimensional complex Hilbert space `K`
   and strongly continuous unitary representation `σ : SU2 →* (K →ₗᵢ[ℂ] K)`, with spectral projection
   `1` on the mass shell `momentumOrbit (massiveRep m)`.
2. **Massive Mackey Intertwiner Classification (`massive_mackey_intertwiner_classification`):**
   Every bounded system-of-imprimitivity intertwiner is uniquely pointwise multiplication by a
   constant `SU(2)`-intertwiner `T₀ : K₁ →L[ℂ] K₂`, and is unitary iff `T₀` is unitary.
3. **Irreducibility, Unitary Equivalence & Concrete Bridge:**
   `inducedMassive_irreducible_iff`, `inducedMassive_equiv_iff`, and
   `inducedMassive_spinRep_equiv_wignerMassiveL2` recovering `(wignerMassiveL2Rep hm n, wignerMassiveL2PVM hm n)`.
-/

namespace EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Complex Matrix MeasureTheory Function
open scoped Matrix InnerProductSpace ENNReal
noncomputable section

/-! ### Section 1: General Induced Massive Representation & Covariant Momentum PVM -/

private lemma continuous_massShellChart_val'' {m : ℝ} (hm : 0 < m) : Continuous fun q : Fin 3 → ℝ => (massShellChart hm q).1 :=
  continuous_pi fun μ => by
    fin_cases μ
    · change Continuous fun q => (massShellChart hm q).1 0; simpa only [massShellChart_zero] using continuous_massShellEnergy m
    · change Continuous fun q => (massShellChart hm q).1 (0 : Fin 3).succ; simpa only [massShellChart_succ] using continuous_apply (0 : Fin 3)
    · change Continuous fun q => (massShellChart hm q).1 (1 : Fin 3).succ; simpa only [massShellChart_succ] using continuous_apply (1 : Fin 3)
    · change Continuous fun q => (massShellChart hm q).1 (2 : Fin 3).succ; simpa only [massShellChart_succ] using continuous_apply (2 : Fin 3)

private lemma continuous_massiveBoost_val' {m : ℝ} (hm : 0 < m) : Continuous fun q : Fin 3 → ℝ => (massiveBoost hm (massShellChart hm q)).1 := by
  have hc (μ : Fin 4) := (continuous_apply μ).comp (continuous_massShellChart_val'' hm)
  have hden : Continuous fun q : Fin 3 → ℝ => (Real.sqrt (2 * m * ((massShellChart hm q).1 0 + m)) : ℂ)⁻¹ :=
    (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.mul ((hc 0).add continuous_const)))).inv₀
      fun q => Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos (by positivity) (add_pos (massShellChart hm q).2.2 hm))).ne'
  have hp : Continuous fun q : Fin 3 → ℝ => pauliMat (massShellChart hm q).1 :=
    continuous_pi fun i => continuous_pi fun j => by
      fin_cases i <;> fin_cases j
      · exact Complex.continuous_ofReal.comp ((hc 0).add (hc 3))
      · exact (Complex.continuous_ofReal.comp (hc 1)).sub ((Complex.continuous_ofReal.comp (hc 2)).mul continuous_const)
      · exact (Complex.continuous_ofReal.comp (hc 1)).add ((Complex.continuous_ofReal.comp (hc 2)).mul continuous_const)
      · exact Complex.continuous_ofReal.comp ((hc 0).sub (hc 3))
  exact hden.smul (hp.add continuous_const)

private lemma continuous_wignerRotSU2 {m : ℝ} (hm : 0 < m) (A : SL2C) :
    Continuous fun q : Fin 3 → ℝ => wignerRotSU2 hm A (massShellChart hm q) := by
  refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
  have hL := continuous_massiveBoost_val' hm
  have hLA : Continuous fun q : Fin 3 → ℝ => (massiveBoost hm (sl2ActMassShell A (massShellChart hm q))).1 := by
    rw [show (fun q => (massiveBoost hm (sl2ActMassShell A (massShellChart hm q))).1) =
        fun q => (massiveBoost hm (massShellChart hm (boostSpatial hm A q))).1 from funext fun q => by rw [boostSpatial, massShellChart_spatialOfMassShell]]
    exact hL.comp (continuous_boostSpatial hm A)
  exact ((continuous_sl2_inv_val hLA).mul continuous_const).mul hL

private lemma continuous_minkDot_chart' {m : ℝ} (hm : 0 < m) (b : Momentum) :
    Continuous fun q : Fin 3 → ℝ => minkDot b (massShellChart hm q).1 := by
  have hc (μ : Fin 4) := (continuous_apply μ).comp (continuous_massShellChart_val'' hm); unfold minkDot
  exact (((continuous_const.mul (hc 0)).sub (continuous_const.mul (hc 1))).sub (continuous_const.mul (hc 2))).sub (continuous_const.mul (hc 3))

lemma continuous_unitary_toCLM {X K : Type*} [TopologicalSpace X] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] (f : X → (K →ₗᵢ[ℂ] K))
    (hf : ∀ v : K, Continuous fun x : X => f x v) : Continuous fun x : X => (f x).toContinuousLinearMap := by
  let b := Module.finBasis ℂ K
  have heq : (fun x : X => (f x).toContinuousLinearMap) = fun x => ∑ i, (b.coord i).toContinuousLinearMap.smulRight (f x (b i)) :=
    funext fun x => ContinuousLinearMap.ext fun v => by
      simp only [LinearIsometry.coe_toContinuousLinearMap, _root_.sum_apply, ContinuousLinearMap.smulRight_apply]
      conv_lhs => rw [← b.sum_repr v]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul (f x) _ _
  rw [heq]; exact continuous_finsetSum _ fun i _ => (ContinuousLinearMap.smulRightL ℂ K K (b.coord i).toContinuousLinearMap).continuous.comp (hf (b i))

/-- Pointwise unitary fiber operator `e^{i a·p(q)} · σ(W(A, A⁻¹ p(q)))` on an arbitrary fiber `K`. -/
def inducedMassiveFiber {m : ℝ} (hm : 0 < m) {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (σ : SU2 →* (K →ₗᵢ[ℂ] K)) (g : PoincareCover) (q : Fin 3 → ℝ) : K →ₗᵢ[ℂ] K where
  toLinearMap := Complex.exp (I * (minkDot g.trans (massShellChart hm q).1 : ℂ)) •
    (σ (wignerRotSU2 hm g.rot (massShellChart hm (boostSpatial hm g.rot⁻¹ q)))).toLinearMap
  norm_map' v := by
    simp only [LinearMap.smul_apply, LinearIsometry.coe_toLinearMap, norm_smul,
      show ‖Complex.exp (I * (minkDot g.trans (massShellChart hm q).1 : ℂ))‖ = 1 by rw [mul_comm, Complex.norm_exp_ofReal_mul_I],
      one_mul, LinearIsometry.norm_map]

private lemma memLp_inducedMassiveFiber {m : ℝ} (hm : 0 < m) {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [FiniteDimensional ℂ K] (σ : SU2 →* (K →ₗᵢ[ℂ] K))
    (hσ : ∀ v : K, Continuous fun R : SU2 => σ R v) (g : PoincareCover) (φ : Lp K 2 (lorentzInvMeasure m)) :
    MemLp (fun q => inducedMassiveFiber hm σ g q (φ q)) 2 (lorentzInvMeasure m) := by
  refine ⟨?_, ?_⟩
  · let b := Module.finBasis ℂ K
    have hdec : ∀ q, inducedMassiveFiber hm σ g q (φ q) = ∑ i, b.repr (φ q) i • inducedMassiveFiber hm σ g q (b i) := fun q => by
      conv_lhs => rw [← b.sum_repr (φ q)]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul (inducedMassiveFiber hm σ g q) _ _
    simp_rw [hdec]; refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ => ?_
    have hcont : Continuous fun q => inducedMassiveFiber hm σ g q (b i) :=
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_minkDot_chart' hm g.trans)))).smul
        ((hσ (b i)).comp ((continuous_wignerRotSU2 hm g.rot).comp (continuous_boostSpatial hm g.rot⁻¹)))
    exact ((b.coord i).toContinuousLinearMap.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable φ)).smul hcont.aestronglyMeasurable
  · rw [eLpNorm_congr_norm_ae (ae_of_all _ fun q => (inducedMassiveFiber hm σ g q).norm_map (φ q))]; exact Lp.eLpNorm_lt_top φ

/-- General induced unitary massive (`m > 0`) `PoincareCover` operator on `Lp K 2 (lorentzInvMeasure m)`. -/
def inducedMassiveOp {m : ℝ} (hm : 0 < m) {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] (σ : SU2 →* (K →ₗᵢ[ℂ] K)) (hσ : ∀ v : K, Continuous fun R : SU2 => σ R v)
    (g : PoincareCover) : Lp K 2 (lorentzInvMeasure m) →ₗᵢ[ℂ] Lp K 2 (lorentzInvMeasure m) :=
  LinearIsometry.comp
    { toLinearMap :=
        { toFun := fun φ => (memLp_inducedMassiveFiber hm σ hσ g φ).toLp _
          map_add' := fun φ₁ φ₂ => by
            let f₁ := (memLp_inducedMassiveFiber hm σ hσ g φ₁).toLp _; let f₂ := (memLp_inducedMassiveFiber hm σ hσ g φ₂).toLp _
            exact Lp.ext (by
              filter_upwards [(memLp_inducedMassiveFiber hm σ hσ g (φ₁ + φ₂)).coeFn_toLp, (memLp_inducedMassiveFiber hm σ hσ g φ₁).coeFn_toLp,
                (memLp_inducedMassiveFiber hm σ hσ g φ₂).coeFn_toLp, Lp.coeFn_add φ₁ φ₂, Lp.coeFn_add f₁ f₂] with q h12 h1 h2 ha1 ha2
              change ((memLp_inducedMassiveFiber hm σ hσ g (φ₁ + φ₂)).toLp _) q = (f₁ + f₂) q; rw [h12, ha2, Pi.add_apply, ha1, Pi.add_apply, map_add, h1, h2])
          map_smul' := fun c φ => by
            let f := (memLp_inducedMassiveFiber hm σ hσ g φ).toLp _
            exact Lp.ext (by
              filter_upwards [(memLp_inducedMassiveFiber hm σ hσ g (c • φ)).coeFn_toLp, (memLp_inducedMassiveFiber hm σ hσ g φ).coeFn_toLp,
                Lp.coeFn_smul c φ, Lp.coeFn_smul c f] with q h1 h2 hs1 hs2
              change ((memLp_inducedMassiveFiber hm σ hσ g (c • φ)).toLp _) q = (c • f) q; rw [h1, hs2, Pi.smul_apply, hs1, Pi.smul_apply, map_smul, h2]) }
      norm_map' := fun φ => by
        change ‖(memLp_inducedMassiveFiber hm σ hσ g φ).toLp _‖ = ‖φ‖; rw [Lp.norm_toLp, Lp.norm_def]
        exact congr_arg ENNReal.toReal (eLpNorm_congr_norm_ae (ae_of_all _ fun q => (inducedMassiveFiber hm σ g q).norm_map (φ q))) }
    (Lp.compMeasurePreservingₗᵢ ℂ (boostSpatial hm g.rot⁻¹) (measurePreserving_boostSpatial hm g.rot⁻¹))

theorem inducedMassiveOp_coeFn {m : ℝ} (hm : 0 < m) {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] (σ : SU2 →* (K →ₗᵢ[ℂ] K)) (hσ : ∀ v : K, Continuous fun R : SU2 => σ R v)
    (g : PoincareCover) (ψ : Lp K 2 (lorentzInvMeasure m)) :
    inducedMassiveOp hm σ hσ g ψ =ᵐ[lorentzInvMeasure m] fun q => inducedMassiveFiber hm σ g q (ψ (boostSpatial hm g.rot⁻¹ q)) := by
  let φ := Lp.compMeasurePreservingₗᵢ ℂ (boostSpatial hm g.rot⁻¹) (measurePreserving_boostSpatial hm g.rot⁻¹) ψ
  filter_upwards [(memLp_inducedMassiveFiber hm σ hσ g φ).coeFn_toLp, Lp.coeFn_compMeasurePreserving ψ (measurePreserving_boostSpatial hm g.rot⁻¹)] with q h1 h2
  exact h1.trans (congr_arg (inducedMassiveFiber hm σ g q) h2)

/-- General induced unitary massive (`m > 0`) `PoincareCover` representation from a strongly continuous `SU(2)` rep `σ`. -/
def inducedMassiveRep {m : ℝ} (hm : 0 < m) {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [FiniteDimensional ℂ K] (σ : SU2 →* (K →ₗᵢ[ℂ] K)) (hσ : ∀ v : K, Continuous fun R : SU2 => σ R v) :
    PoincareCover →* (Lp K 2 (lorentzInvMeasure m) →ₗᵢ[ℂ] Lp K 2 (lorentzInvMeasure m)) where
  toFun := inducedMassiveOp hm σ hσ
  map_one' := LinearIsometry.ext fun ψ => Lp.ext (by
    filter_upwards [inducedMassiveOp_coeFn hm σ hσ 1 ψ] with q hq
    change (inducedMassiveOp hm σ hσ 1 ψ) q = ψ q; rw [hq]
    have hrot : (1 : PoincareCover).rot = 1 := rfl; have htrans : (1 : PoincareCover).trans = 0 := rfl
    have h1 : boostSpatial hm (1 : PoincareCover).rot⁻¹ q = q := by rw [hrot, inv_one, boostSpatial_one]; rfl
    change Complex.exp (I * (minkDot (1 : PoincareCover).trans (massShellChart hm q).1 : ℂ)) •
      σ (wignerRotSU2 hm (1 : PoincareCover).rot (massShellChart hm (boostSpatial hm (1 : PoincareCover).rot⁻¹ q)))
        (ψ (boostSpatial hm (1 : PoincareCover).rot⁻¹ q)) = ψ q
    rw [htrans, h1, hrot, minkDot_zero_left, wignerRotSU2_one]; simp)
  map_mul' g₁ g₂ := LinearIsometry.ext fun ψ => Lp.ext (by
    filter_upwards [inducedMassiveOp_coeFn hm σ hσ (g₁ * g₂) ψ, inducedMassiveOp_coeFn hm σ hσ g₁ (inducedMassiveOp hm σ hσ g₂ ψ),
      (measurePreserving_boostSpatial hm g₁.rot⁻¹).quasiMeasurePreserving.ae_eq_comp (inducedMassiveOp_coeFn hm σ hσ g₂ ψ)] with q h12 h1 h2
    simp only [Function.comp_apply] at h2
    change (inducedMassiveOp hm σ hσ (g₁ * g₂) ψ) q = (inducedMassiveOp hm σ hσ g₁ (inducedMassiveOp hm σ hσ g₂ ψ)) q; rw [h12, h1, h2]
    set p := massShellChart hm q; set p₁ := sl2ActMassShell g₁.rot⁻¹ p; set p₂ := sl2ActMassShell g₂.rot⁻¹ p₁
    have hq1_c : massShellChart hm (boostSpatial hm g₁.rot⁻¹ q) = p₁ := by rw [boostSpatial, massShellChart_spatialOfMassShell]
    have hq12_pt : boostSpatial hm (g₁ * g₂).rot⁻¹ q = boostSpatial hm g₂.rot⁻¹ (boostSpatial hm g₁.rot⁻¹ q) := by
      change boostSpatial hm (g₁.rot * g₂.rot)⁻¹ q = _; rw [_root_.mul_inv_rev, boostSpatial_mul]; rfl
    have hq2_c : massShellChart hm (boostSpatial hm g₂.rot⁻¹ (boostSpatial hm g₁.rot⁻¹ q)) = p₂ := by rw [boostSpatial, hq1_c, massShellChart_spatialOfMassShell]
    have hp1_eq : sl2ActMassShell g₂.rot p₂ = p₁ := by simp only [p₂, ← sl2ActMassShell_mul, mul_inv_cancel, sl2ActMassShell_one]
    have hrot : wignerRotSU2 hm (g₁ * g₂).rot p₂ = wignerRotSU2 hm g₁.rot p₁ * wignerRotSU2 hm g₂.rot p₂ := by
      change wignerRotSU2 hm (g₁.rot * g₂.rot) p₂ = _; rw [wignerRotSU2_mul, hp1_eq]
    have hexp : Complex.exp (I * (minkDot (g₁ * g₂).trans p.1 : ℂ)) = Complex.exp (I * (minkDot g₁.trans p.1 : ℂ)) * Complex.exp (I * (minkDot g₂.trans p₁.1 : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; change I * (minkDot (g₁.trans + sl2Act g₁.rot g₂.trans) p.1 : ℂ) = _
      rw [minkDot_add_left, minkDot_sl2Act_left]; push_cast; change I * ((minkDot g₁.trans p.1 : ℂ) + (minkDot g₂.trans p₁.1 : ℂ)) = _; ring
    change Complex.exp (I * (minkDot (g₁ * g₂).trans p.1 : ℂ)) •
        σ (wignerRotSU2 hm (g₁ * g₂).rot (massShellChart hm (boostSpatial hm (g₁ * g₂).rot⁻¹ q))) (ψ (boostSpatial hm (g₁ * g₂).rot⁻¹ q)) =
      Complex.exp (I * (minkDot g₁.trans p.1 : ℂ)) • σ (wignerRotSU2 hm g₁.rot (massShellChart hm (boostSpatial hm g₁.rot⁻¹ q)))
        (Complex.exp (I * (minkDot g₂.trans (massShellChart hm (boostSpatial hm g₁.rot⁻¹ q)).1 : ℂ)) •
          σ (wignerRotSU2 hm g₂.rot (massShellChart hm (boostSpatial hm g₂.rot⁻¹ (boostSpatial hm g₁.rot⁻¹ q)))) (ψ (boostSpatial hm g₂.rot⁻¹ (boostSpatial hm g₁.rot⁻¹ q))))
    rw [hq12_pt, hq1_c, hq2_c, hexp, hrot, map_mul, map_smul, smul_smul]; rfl)

/-- Canonical covariant momentum PVM for `inducedMassiveRep hm σ hσ`. -/
def inducedMassivePVM {m : ℝ} (hm : 0 < m) {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [FiniteDimensional ℂ K] (σ : SU2 →* (K →ₗᵢ[ℂ] K))
    (hσ : ∀ v : K, Continuous fun R : SU2 => σ R v) : CovariantMomentumPVM (inducedMassiveRep hm σ hσ) :=
  chartPVM (fun q => (massShellChart hm q).1) (continuous_massShellChart_val'' hm).measurable (boostSpatial hm)
    (measurePreserving_boostSpatial hm) (fun A => ae_of_all _ fun q => by rw [boostSpatial, massShellChart_spatialOfMassShell]; rfl)
    (fun g q => (inducedMassiveFiber hm σ g q).toLinearMap) (inducedMassiveOp_coeFn hm σ hσ)
    (fun a ψ => (inducedMassiveOp_coeFn hm σ hσ (poincareTrans a) ψ).mono fun q hq => by
      change (inducedMassiveOp hm σ hσ (poincareTrans a) ψ) q = _; rw [hq]; simp [inducedMassiveFiber, poincareTrans, wignerRotSU2_one])

theorem inducedMassivePVM_orbit {m : ℝ} (hm : 0 < m) {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] [FiniteDimensional ℂ K] (σ : SU2 →* (K →ₗᵢ[ℂ] K)) (hσ : ∀ v : K, Continuous fun R : SU2 => σ R v) :
    (inducedMassivePVM hm σ hσ).E (momentumOrbit (massiveRep m)) = 1 := by
  have hpre : (fun q => (massShellChart hm q).1) ⁻¹' (momentumOrbit (massiveRep m)) = Set.univ :=
    Set.ext fun q => by simp only [Set.mem_preimage, Set.mem_univ, iff_true, momentumOrbit_massiveRep_pos hm, Set.mem_ofPred_eq]; exact (massShellChart hm q).2
  change indMulOp (E := K) (lorentzInvMeasure m) ((fun q => (massShellChart hm q).1) ⁻¹' momentumOrbit (massiveRep m)) = 1
  rw [hpre]; exact (inducedMassivePVM hm σ hσ).univ

/-- Pointwise induced intertwiner on `Lp` from an `SU(2)`-intertwiner `T₀ : K₁ →L[ℂ] K₂`. -/
def induceMassiveIntertwiner (m : ℝ) {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] (T₀ : K₁ →L[ℂ] K₂) :
    Lp K₁ 2 (lorentzInvMeasure m) →L[ℂ] Lp K₂ 2 (lorentzInvMeasure m) := constMulCLM (lorentzInvMeasure m) T₀

/-! ### Section 2: Massive Iwasawa Parametrization & Mackey Intertwiner Classification -/

private def massiveBChart (m : ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![m * Real.exp (x 0) * x 1, m * Real.exp (x 0) * x 2, (m / 2) * (Real.exp (2 * x 0) - x 1 ^ 2 - x 2 ^ 2 - Real.exp (-2 * x 0))]
private def massiveBInv (m : ℝ) (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let s := Real.sqrt ((massShellEnergy m q + q 2) / m); ![Real.log s, q 0 / (m * s), q 1 / (m * s)]

private lemma massShellEnergy_add_q2_pos {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) : 0 < massShellEnergy m q + q 2 := by
  have hsq : q 2 ^ 2 < massShellEnergy m q ^ 2 := by
    rw [massShellEnergy, Real.sq_sqrt (massShellEnergy_sq_arg_pos hm q).le, Fin.sum_univ_three]; nlinarith [sq_pos_of_pos hm, sq_nonneg (q 0), sq_nonneg (q 1)]
  nlinarith [massShellEnergy_pos hm q]

private lemma massShellEnergy_massiveBChart {m : ℝ} (hm : 0 < m) (x : Fin 3 → ℝ) :
    massShellEnergy m (massiveBChart m x) = (m / 2) * (Real.exp (2 * x 0) + x 1 ^ 2 + x 2 ^ 2 + Real.exp (-2 * x 0)) := by
  unfold massShellEnergy; rw [Fin.sum_univ_three]
  have h1 : Real.exp (2 * x 0) * Real.exp (-2 * x 0) = 1 := by rw [← Real.exp_add]; simp
  have h2 : Real.exp (x 0) ^ 2 = Real.exp (2 * x 0) := by rw [sq, ← Real.exp_add]; congr 1; ring
  have hsq : m ^ 2 + (massiveBChart m x 0 ^ 2 + massiveBChart m x 1 ^ 2 + massiveBChart m x 2 ^ 2) =
      ((m / 2) * (Real.exp (2 * x 0) + x 1 ^ 2 + x 2 ^ 2 + Real.exp (-2 * x 0))) ^ 2 := by
    simp only [massiveBChart, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination (m ^ 2 * x 1 ^ 2 + m ^ 2 * x 2 ^ 2) * h2 - m ^ 2 * h1
  rw [hsq, Real.sqrt_sq (by positivity)]

private lemma sl2Act_bMat_massiveRep {m : ℝ} (hm : 0 < m) (x : Fin 3 → ℝ) :
    sl2Act (bMat x) (massiveRep m) = (massShellChart hm (massiveBChart m x)).1 := by
  apply pauliMat_injective; rw [pauliMat_sl2Act]
  have hrep : pauliMat (massiveRep m) = (m : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, massiveRep]
  rw [hrep, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hE := massShellEnergy_massiveBChart hm x
  have h0 : (massShellChart hm (massiveBChart m x)).1 0 = massShellEnergy m (massiveBChart m x) := massShellChart_zero hm _
  have h1 : (massShellChart hm (massiveBChart m x)).1 1 = massiveBChart m x 0 := massShellChart_succ hm _ 0
  have h2 : (massShellChart hm (massiveBChart m x)).1 2 = massiveBChart m x 1 := massShellChart_succ hm _ 1
  have h3 : (massShellChart hm (massiveBChart m x)).1 3 = massiveBChart m x 2 := massShellChart_succ hm _ 2
  have hexp2 : (Real.exp (x 0) : ℂ) * (Real.exp (x 0) : ℂ) = (Real.exp (2 * x 0) : ℂ) := by rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  have hexpn2 : (Real.exp (-x 0) : ℂ) * (Real.exp (-x 0) : ℂ) = (Real.exp (-2 * x 0) : ℂ) := by rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, smul_eq_mul, pauliMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [h0, h3, hE]; simp only [bMat, massiveBChart, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.star_def, Complex.conj_ofReal]
    rw [hexp2]; push_cast; ring
  · rw [h1, h2]; simp [bMat, massiveBChart, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]; ring
  · rw [h1, h2]; simp only [bMat, massiveBChart, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, Complex.conj_ofReal, map_zero]; push_cast; ring
  · rw [h0, h3, hE]; simp only [bMat, massiveBChart, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Complex.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    rw [hexpn2]; push_cast; linear_combination -(m : ℂ) * (x 2 : ℂ) ^ 2 * Complex.I_sq

private lemma massiveBInv_massiveBChart {m : ℝ} (hm : 0 < m) (x : Fin 3 → ℝ) : massiveBInv m (massiveBChart m x) = x := by
  have hs : Real.sqrt ((massShellEnergy m (massiveBChart m x) + massiveBChart m x 2) / m) = Real.exp (x 0) := by
    have hnum : (massShellEnergy m (massiveBChart m x) + massiveBChart m x 2) / m = Real.exp (x 0) ^ 2 := by
      rw [massShellEnergy_massiveBChart hm x, show Real.exp (x 0) ^ 2 = Real.exp (2 * x 0) by rw [sq, ← Real.exp_add]; congr 1; ring]
      simp only [massiveBChart, Matrix.cons_val]; field_simp [hm.ne']; ring
    rw [hnum, Real.sqrt_sq (Real.exp_pos _).le]
  ext i; fin_cases i
  · change Real.log (Real.sqrt ((massShellEnergy m (massiveBChart m x) + massiveBChart m x 2) / m)) = x 0; rw [hs, Real.log_exp]
  · change massiveBChart m x 0 / (m * Real.sqrt ((massShellEnergy m (massiveBChart m x) + massiveBChart m x 2) / m)) = x 1
    rw [hs]; simp only [massiveBChart, Matrix.cons_val_zero]; field_simp [hm.ne', Real.exp_ne_zero]
  · change massiveBChart m x 1 / (m * Real.sqrt ((massShellEnergy m (massiveBChart m x) + massiveBChart m x 2) / m)) = x 2
    rw [hs]; simp only [massiveBChart, Matrix.cons_val_one, Matrix.cons_val_zero]; field_simp [hm.ne', Real.exp_ne_zero]

private lemma massiveBChart_massiveBInv {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) : massiveBChart m (massiveBInv m q) = q := by
  set s := Real.sqrt ((massShellEnergy m q + q 2) / m)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (div_pos (massShellEnergy_add_q2_pos hm q) hm)
  have hs_sq : s ^ 2 = (massShellEnergy m q + q 2) / m := Real.sq_sqrt (div_pos (massShellEnergy_add_q2_pos hm q) hm).le
  have hexp1 : Real.exp (Real.log s) = s := Real.exp_log hs_pos
  have hexp2 : Real.exp (2 * Real.log s) = s ^ 2 := by rw [show 2 * Real.log s = Real.log s + Real.log s by ring, Real.exp_add, hexp1, sq]
  have hexpn2 : Real.exp (-2 * Real.log s) = (s ^ 2)⁻¹ := by rw [show -2 * Real.log s = -(2 * Real.log s) by ring, Real.exp_neg, hexp2]
  have hEsq : massShellEnergy m q ^ 2 = m ^ 2 + q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
    rw [massShellEnergy, Real.sq_sqrt (massShellEnergy_sq_arg_pos hm q).le, Fin.sum_univ_three]; ring
  ext i; fin_cases i
  · change m * Real.exp (Real.log s) * (q 0 / (m * s)) = q 0; rw [hexp1]; field_simp [hm.ne', hs_pos.ne']
  · change m * Real.exp (Real.log s) * (q 1 / (m * s)) = q 1; rw [hexp1]; field_simp [hm.ne', hs_pos.ne']
  · change m / 2 * (Real.exp (2 * Real.log s) - (q 0 / (m * s)) ^ 2 - (q 1 / (m * s)) ^ 2 - Real.exp (-2 * Real.log s)) = q 2
    rw [hexp2, hexpn2, div_pow, div_pow, mul_pow, hs_sq]
    field_simp [hm.ne', (massShellEnergy_add_q2_pos hm q).ne']; linear_combination hEsq

private lemma boostSpatial_bMat_massiveBChart {m : ℝ} (hm : 0 < m) (x y : Fin 3 → ℝ) :
    boostSpatial hm (bMat x) (massiveBChart m y) = massiveBChart m (bMul x y) := by
  have h1 : massShellChart hm (boostSpatial hm (bMat x) (massiveBChart m y)) = massShellChart hm (massiveBChart m (bMul x y)) :=
    Subtype.ext (by rw [boostSpatial, massShellChart_spatialOfMassShell]; change sl2Act (bMat x) (massShellChart hm (massiveBChart m y)).1 = _; rw [← sl2Act_bMat_massiveRep hm y, ← sl2Act_mul, ← bMat_mul, sl2Act_bMat_massiveRep hm])
  simpa only [spatialOfMassShell_massShellChart] using congr_arg spatialOfMassShell h1

private lemma continuous_massiveBInv {m : ℝ} (hm : 0 < m) : Continuous (massiveBInv m) := by
  have hs_c : Continuous fun q : Fin 3 → ℝ => Real.sqrt ((massShellEnergy m q + q 2) / m) :=
    Real.continuous_sqrt.comp (((continuous_massShellEnergy m).add (continuous_apply 2)).div_const m)
  have hs_ne : ∀ q, Real.sqrt ((massShellEnergy m q + q 2) / m) ≠ 0 := fun q => (Real.sqrt_pos.mpr (div_pos (massShellEnergy_add_q2_pos hm q) hm)).ne'
  refine continuous_pi fun i => ?_; fin_cases i
  · exact hs_c.log hs_ne
  · exact (continuous_apply 0).div (continuous_const.mul hs_c) fun q => mul_ne_zero hm.ne' (hs_ne q)
  · exact (continuous_apply 1).div (continuous_const.mul hs_c) fun q => mul_ne_zero hm.ne' (hs_ne q)

private lemma massiveBChart_null_iff {m : ℝ} (hm : 0 < m) {s : Set (Fin 3 → ℝ)} (hs : MeasurableSet s) :
    lorentzInvMeasure m (massiveBChart m '' s) = 0 ↔ volume s = 0 := by
  have hl_iff (t : Set (Fin 3 → ℝ)) (ht : MeasurableSet t) : lorentzInvMeasure m t = 0 ↔ volume t = 0 := by
    rw [lorentzInvMeasure, withDensity_apply _ ht]
    exact ⟨fun h0 => measure_mono_null (fun q hqt => show ¬(q ∈ t → ENNReal.ofReal (invEnergyDensity m q) = 0) from fun hf => (ENNReal.ofReal_pos.mpr (invEnergyDensity_pos hm q)).ne' (hf hqt))
      ((ae_restrict_iff' ht).mp ((lintegral_eq_zero_iff (continuous_invEnergyDensity hm).measurable.ennreal_ofReal).mp h0)), fun h0 => by rw [Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]⟩
  have hbij : Function.Bijective (massiveBChart m) := Function.bijective_iff_has_inverse.mpr ⟨massiveBInv m, massiveBInv_massiveBChart hm, massiveBChart_massiveBInv hm⟩
  have himg_m : MeasurableSet (massiveBChart m '' s) := by
    rw [show massiveBChart m '' s = massiveBInv m ⁻¹' s from Set.ext fun q =>
      ⟨fun ⟨x, hxs, hx⟩ => by rw [Set.mem_preimage, ← hx, massiveBInv_massiveBChart hm]; exact hxs, fun hq => ⟨massiveBInv m q, hq, massiveBChart_massiveBInv hm q⟩⟩]
    exact (continuous_massiveBInv hm).measurable hs
  rw [hl_iff _ himg_m]
  let J : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ := fun x =>
    !![m * Real.exp (x 0) * x 1, m * Real.exp (x 0), 0; m * Real.exp (x 0) * x 2, 0, m * Real.exp (x 0); m * (Real.exp (2 * x 0) + Real.exp (-2 * x 0)), -m * x 1, -m * x 2]
  have hderiv (x : Fin 3 → ℝ) : HasFDerivAt (massiveBChart m) (Matrix.toLin' (J x)).toContinuousLinearMap x := by
    let p0 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (0 : Fin 3)
    let p1 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (1 : Fin 3)
    let p2 := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (2 : Fin 3)
    let L := (Matrix.toLin' (J x)).toContinuousLinearMap
    refine ((hasFDerivAt_pi (φ' := fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i).comp L)).mpr fun i => ?_).congr_fderiv (by ext v i; rfl)
    fin_cases i
    · have h0 := (((Real.hasDerivAt_exp (x 0)).comp_hasFDerivAt x (p0.hasFDerivAt (x := x))).const_mul m).mul (p1.hasFDerivAt (x := x))
      have heq : (m * Real.exp (x 0)) • p1 + x 1 • (m • (Real.exp (x 0) • p0)) = p0.comp L := ContinuousLinearMap.ext fun v => by simp [L, J, p0, p1, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]; ring
      change HasFDerivAt (fun t : Fin 3 → ℝ => m * Real.exp (t 0) * t 1) (p0.comp L) x; rwa [← heq]
    · have h1 := (((Real.hasDerivAt_exp (x 0)).comp_hasFDerivAt x (p0.hasFDerivAt (x := x))).const_mul m).mul (p2.hasFDerivAt (x := x))
      have heq : (m * Real.exp (x 0)) • p2 + x 2 • (m • (Real.exp (x 0) • p0)) = p1.comp L := ContinuousLinearMap.ext fun v => by simp [L, J, p0, p1, p2, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]; ring
      change HasFDerivAt (fun t : Fin 3 → ℝ => m * Real.exp (t 0) * t 2) (p1.comp L) x; rwa [← heq]
    · have he1 := (Real.hasDerivAt_exp (2 * x 0)).comp_hasFDerivAt x ((p0.hasFDerivAt (x := x)).const_mul 2)
      have he2 := (Real.hasDerivAt_exp (-2 * x 0)).comp_hasFDerivAt x ((p0.hasFDerivAt (x := x)).const_mul (-2))
      have h2 := (((he1.sub ((p1.hasFDerivAt (x := x)).pow 2)).sub ((p2.hasFDerivAt (x := x)).pow 2)).sub he2).const_mul (m / 2)
      have heq : (m / 2) • ((((Real.exp (2 * x 0) • ((2 : ℝ) • p0)) - ((2 : ℕ) • x 1 ^ (2 - 1)) • p1) - ((2 : ℕ) • x 2 ^ (2 - 1)) • p2) - (Real.exp (-2 * x 0) • ((-2 : ℝ) • p0))) = p2.comp L :=
        ContinuousLinearMap.ext fun v => by simp [L, J, p0, p1, p2, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]; ring
      change HasFDerivAt (fun t : Fin 3 → ℝ => (m / 2) * (Real.exp (2 * t 0) - t 1 ^ 2 - t 2 ^ 2 - Real.exp (-2 * t 0))) (p2.comp L) x; rwa [← heq]
  have hdet_eq (x : Fin 3 → ℝ) : (J x).det = m ^ 3 * Real.exp (x 0) ^ 2 * (Real.exp (2 * x 0) + Real.exp (-2 * x 0) + x 1 ^ 2 + x 2 ^ 2) := by rw [Matrix.det_fin_three]; simp [J]; ring
  exact volume_image_eq_zero_iff_of_det_pos hbij.1 hderiv (by simp_rw [hdet_eq]; fun_prop) (fun x => by rw [hdet_eq]; positivity) hs

private def massiveGauge {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) : SU2 :=
  ⟨(massiveBoost hm (massShellChart hm q))⁻¹ * bMat (massiveBInv m q), by
    rw [← stabilizer_massive_eq_SU2 hm.ne', sl2Act_mul, sl2Act_bMat_massiveRep hm, massiveBChart_massiveBInv hm,
      ← sl2Act_massiveBoost hm (massShellChart hm q), ← sl2Act_mul, inv_mul_cancel, sl2Act_one]⟩

private lemma massShellChart_zero_eq_restPoint {m : ℝ} (hm : 0 < m) : massShellChart hm 0 = restPoint hm := Subtype.ext (by
  ext μ; fin_cases μ
  · simp [massShellChart_zero, massShellEnergy, restPoint, massiveRep, Real.sqrt_sq hm.le]
  · exact massShellChart_succ hm 0 0
  · exact massShellChart_succ hm 0 1
  · exact massShellChart_succ hm 0 2)

private lemma massiveGauge_zero {m : ℝ} (hm : 0 < m) : massiveGauge hm 0 = 1 := Subtype.ext (by
  have hinv0 : massiveBInv m 0 = 0 := by ext i; fin_cases i <;> simp [massiveBInv, massShellEnergy, Real.sqrt_sq hm.le, div_self hm.ne']
  change (massiveBoost hm (massShellChart hm 0))⁻¹ * bMat (massiveBInv m 0) = 1
  rw [massShellChart_zero_eq_restPoint hm, massiveBoost_restPoint hm, hinv0, bMat_zero]; simp)

private lemma massiveGauge_bMat_cocycle {m : ℝ} (hm : 0 < m) (x q : Fin 3 → ℝ) :
    (massiveGauge hm (boostSpatial hm (bMat x) q))⁻¹ * wignerRotSU2 hm (bMat x) (massShellChart hm q) * massiveGauge hm q = 1 :=
  Subtype.ext (by
    have hinv : massiveBInv m (boostSpatial hm (bMat x) q) = bMul x (massiveBInv m q) := by
      conv_lhs => rw [← massiveBChart_massiveBInv hm q]; rw [boostSpatial_bMat_massiveBChart hm, massiveBInv_massiveBChart hm]
    have hchart : massShellChart hm (boostSpatial hm (bMat x) q) = sl2ActMassShell (bMat x) (massShellChart hm q) := by rw [boostSpatial, massShellChart_spatialOfMassShell]
    change ((massiveBoost hm (massShellChart hm (boostSpatial hm (bMat x) q)))⁻¹ * bMat (massiveBInv m (boostSpatial hm (bMat x) q)))⁻¹ *
        ((massiveBoost hm (sl2ActMassShell (bMat x) (massShellChart hm q)))⁻¹ * bMat x * massiveBoost hm (massShellChart hm q)) *
        ((massiveBoost hm (massShellChart hm q))⁻¹ * bMat (massiveBInv m q)) = 1
    rw [hchart, hinv, bMat_mul]; group)

private lemma lorentzInvMeasure_open_pos {m : ℝ} (hm : 0 < m) {U : Set (Fin 3 → ℝ)} (hUo : IsOpen U) (hne : U.Nonempty) :
    0 < lorentzInvMeasure m U := by
  rw [lorentzInvMeasure, withDensity_apply _ hUo.measurableSet]
  refine (setLIntegral_pos_iff (continuous_invEnergyDensity hm).measurable.ennreal_ofReal).mpr ?_
  have hsupp : Function.support (fun x : Fin 3 → ℝ => ENNReal.ofReal (invEnergyDensity m x)) = Set.univ :=
    Set.eq_univ_of_forall fun q => (ENNReal.ofReal_pos.mpr (invEnergyDensity_pos hm q)).ne'
  rw [hsupp, Set.univ_inter]; exact hUo.measure_pos volume hne

private lemma lorentzInvMeasure_ball_pos_fin {m : ℝ} (hm : 0 < m) :
    MeasurableSet (Metric.ball (0 : Fin 3 → ℝ) 1) ∧ 0 < lorentzInvMeasure m (Metric.ball (0 : Fin 3 → ℝ) 1) ∧
      lorentzInvMeasure m (Metric.ball (0 : Fin 3 → ℝ) 1) < ∞ :=
  ⟨measurableSet_ball, lorentzInvMeasure_open_pos hm Metric.isOpen_ball ⟨0, Metric.mem_ball_self one_pos⟩,
    (lorentzInvMeasure_le_volume hm _).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)⟩

/-- **Massive Mackey Intertwiner Classification:** Every system-of-imprimitivity intertwiner
between massive induced systems is uniquely induced by a constant `SU(2)`-intertwiner
`T₀ : K₁ →L[ℂ] K₂`, and is unitary iff `T₀` is unitary. -/
theorem massive_mackey_intertwiner_classification {m : ℝ} (hm : 0 < m) {K₁ K₂ : Type*}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁] [FiniteDimensional ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂] [FiniteDimensional ℂ K₂]
    (σ₁ : SU2 →* (K₁ →ₗᵢ[ℂ] K₁)) (hσ₁ : ∀ v : K₁, Continuous fun R : SU2 => σ₁ R v)
    (σ₂ : SU2 →* (K₂ →ₗᵢ[ℂ] K₂)) (hσ₂ : ∀ v : K₂, Continuous fun R : SU2 => σ₂ R v) :
    (∀ T₀ : K₁ →L[ℂ] K₂, IntertwinesRep σ₁ σ₂ T₀ →
      IntertwinesSystem (inducedMassivePVM hm σ₁ hσ₁) (inducedMassivePVM hm σ₂ hσ₂) (induceMassiveIntertwiner m T₀)) ∧
    (∀ T₀ : K₁ →L[ℂ] K₂,
      (∃ W : Lp K₁ 2 (lorentzInvMeasure m) ≃ₗᵢ[ℂ] Lp K₂ 2 (lorentzInvMeasure m), W.toLinearIsometry.toContinuousLinearMap = induceMassiveIntertwiner m T₀) ↔
      (∃ W₀ : K₁ ≃ₗᵢ[ℂ] K₂, W₀.toLinearIsometry.toContinuousLinearMap = T₀)) ∧
    (∀ T : Lp K₁ 2 (lorentzInvMeasure m) →L[ℂ] Lp K₂ 2 (lorentzInvMeasure m),
      IntertwinesSystem (inducedMassivePVM hm σ₁ hσ₁) (inducedMassivePVM hm σ₂ hσ₂) T →
      ∃! T₀ : K₁ →L[ℂ] K₂, IntertwinesRep σ₁ σ₂ T₀ ∧ T = induceMassiveIntertwiner m T₀) := by
  obtain ⟨hBm, hBpos, hBfin⟩ := lorentzInvMeasure_ball_pos_fin hm
  have hfwd : ∀ T₀ : K₁ →L[ℂ] K₂, IntertwinesRep σ₁ σ₂ T₀ →
      IntertwinesSystem (inducedMassivePVM hm σ₁ hσ₁) (inducedMassivePVM hm σ₂ hσ₂) (induceMassiveIntertwiner m T₀) := fun T₀ hT₀ =>
    ⟨fun g => ContinuousLinearMap.ext fun ψ => Lp.ext (by
        filter_upwards [constMulCLM_coeFn (lorentzInvMeasure m) T₀ (inducedMassiveOp hm σ₁ hσ₁ g ψ), inducedMassiveOp_coeFn hm σ₁ hσ₁ g ψ,
          inducedMassiveOp_coeFn hm σ₂ hσ₂ g (constMulCLM (lorentzInvMeasure m) T₀ ψ), (measurePreserving_boostSpatial hm g.rot⁻¹).quasiMeasurePreserving.ae_eq_comp (constMulCLM_coeFn (lorentzInvMeasure m) T₀ ψ)] with q h1 h2 h3 h4
        simp only [Function.comp_apply] at h4
        change (constMulCLM (lorentzInvMeasure m) T₀ (inducedMassiveOp hm σ₁ hσ₁ g ψ)) q = (inducedMassiveOp hm σ₂ hσ₂ g (constMulCLM (lorentzInvMeasure m) T₀ ψ)) q
        rw [h1, h2, h3, h4]; change T₀ (Complex.exp _ • σ₁ _ _) = Complex.exp _ • σ₂ _ (T₀ _); rw [map_smul]; congr 1; exact congr_arg (fun L : K₁ →L[ℂ] K₂ => L _) (hT₀ _)),
      fun s hs => constMulCLM_comm_indMul (lorentzInvMeasure m) T₀ ((continuous_massShellChart_val'' hm).measurable hs)⟩
  refine ⟨hfwd, fun T₀ => constMulCLM_unitary_iff hBm hBpos hBfin T₀, fun T ⟨hU_comm, hP_comm⟩ => ?_⟩
  let D : ℕ → Set (Fin 3 → ℝ) := fun n => if n = 0 then Metric.ball 0 1 else Metric.ball 0 (n + 1 : ℝ) \ Metric.ball 0 (n : ℝ)
  have hDm (n : ℕ) : MeasurableSet (D n) := by dsimp [D]; split_ifs <;> [exact measurableSet_ball; exact measurableSet_ball.diff measurableSet_ball]
  have hDd : Pairwise (Disjoint on D) := fun i j hij => Set.disjoint_left.mpr fun q hi hj => by
    wlog hlt : i < j generalizing i j; · exact this j i hij.symm hj hi (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    dsimp [D] at hi hj; split_ifs at hi hj with h1 h2
    · omega
    · exact hj.2 (Metric.mem_ball.mpr ((Metric.mem_ball.mp hi).trans_le (by exact_mod_cast Nat.succ_le_of_lt (h1 ▸ hlt))))
    · omega
    · exact hj.2 (Metric.mem_ball.mpr ((Metric.mem_ball.mp hi.1).trans_le (by exact_mod_cast Nat.succ_le_of_lt hlt)))
  have hDfin (n : ℕ) : lorentzInvMeasure m (D n) < ∞ :=
    ((measure_mono (show D n ⊆ Metric.ball (0 : Fin 3 → ℝ) (n + 1 : ℝ) by dsimp [D]; split_ifs <;> [exact Metric.ball_subset_ball (by norm_num); exact Set.sdiff_subset])).trans
      (lorentzInvMeasure_le_volume hm _)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)
  have hDae : ∀ᵐ q ∂lorentzInvMeasure m, ∃ n, q ∈ D n := ae_of_all _ fun q => by
    refine ⟨⌊dist q (0 : Fin 3 → ℝ)⌋₊, ?_⟩; dsimp [D]; split_ifs with h0
    · rw [Metric.mem_ball]; have := Nat.lt_floor_add_one (dist q (0 : Fin 3 → ℝ)); rw [h0] at this; simpa using this
    · exact ⟨Metric.mem_ball.mpr (Nat.lt_floor_add_one _), fun h => not_lt_of_ge (Nat.floor_le dist_nonneg) (Metric.mem_ball.mp h)⟩
  have hcomm_ind (t : Set (Fin 3 → ℝ)) (ht : MeasurableSet t) : T ∘L indMulOp (E := K₁) (lorentzInvMeasure m) t = indMulOp (E := K₂) (lorentzInvMeasure m) t ∘L T := by
    let proj : Momentum → (Fin 3 → ℝ) := fun p i => p i.succ
    have hpre : (fun q => (massShellChart hm q).1) ⁻¹' (proj ⁻¹' t) = t := Set.ext fun q => by simp only [Set.mem_preimage, proj]; rw [show (fun i : Fin 3 => (massShellChart hm q).1 i.succ) = q from funext (massShellChart_succ hm q)]
    simpa [inducedMassivePVM, chartPVM, hpre] using hP_comm (proj ⁻¹' t) ((continuous_pi fun i => continuous_apply i.succ).measurable ht)
  obtain ⟨M, hM_sm, hTM⟩ := intertwiner_eq_pointwise_of_comm_indMul hDm hDd hDfin hDae T hcomm_ind
  have hM_cov (A : SL2C) : ∀ᵐ q ∂lorentzInvMeasure m, M (boostSpatial hm A q) =
      (σ₂ (wignerRotSU2 hm A (massShellChart hm q))).toContinuousLinearMap ∘L M q ∘L (σ₁ (wignerRotSU2 hm A (massShellChart hm q))⁻¹).toContinuousLinearMap := by
    let b := Module.finBasis ℂ K₁
    have hvec (i : Fin (Module.finrank ℂ K₁)) : ∀ᵐ q ∂lorentzInvMeasure m,
        M (boostSpatial hm A q) (σ₁ (wignerRotSU2 hm A (massShellChart hm q)) (b i)) = σ₂ (wignerRotSU2 hm A (massShellChart hm q)) (M q (b i)) := by
      have hpiece (n : ℕ) : ∀ᵐ q ∂lorentzInvMeasure m, q ∈ D n →
          M (boostSpatial hm A q) (σ₁ (wignerRotSU2 hm A (massShellChart hm q)) (b i)) = σ₂ (wignerRotSU2 hm A (massShellChart hm q)) (M q (b i)) := by
        let ψ := indicatorConstLp 2 (hDm n) (hDfin n).ne (b i)
        have hEq := congr_arg (fun L : Lp K₁ 2 (lorentzInvMeasure m) →L[ℂ] Lp K₂ 2 (lorentzInvMeasure m) => L ψ) (hU_comm (poincareRot A))
        have hLHS := (hTM (inducedMassiveOp hm σ₁ hσ₁ (poincareRot A) ψ)).trans ((inducedMassiveOp_coeFn hm σ₁ hσ₁ (poincareRot A) ψ).mono fun q hq => congr_arg (M q) hq)
        have hRHS := (inducedMassiveOp_coeFn hm σ₂ hσ₂ (poincareRot A) (T ψ)).trans
          (((measurePreserving_boostSpatial hm A⁻¹).quasiMeasurePreserving.ae_eq_comp (hTM ψ)).mono fun q hq => congr_arg (inducedMassiveFiber hm σ₂ (poincareRot A) q) hq)
        have hcomb : ∀ᵐ q' ∂lorentzInvMeasure m, M q' (σ₁ (wignerRotSU2 hm A (massShellChart hm (boostSpatial hm A⁻¹ q'))) (ψ (boostSpatial hm A⁻¹ q'))) =
            σ₂ (wignerRotSU2 hm A (massShellChart hm (boostSpatial hm A⁻¹ q'))) (M (boostSpatial hm A⁻¹ q') (ψ (boostSpatial hm A⁻¹ q'))) := by
          filter_upwards [hLHS, hRHS] with q' h1 h2
          simp only [Function.comp_apply] at h2
          have h12 : M q' (inducedMassiveFiber hm σ₁ (poincareRot A) q' (ψ (boostSpatial hm (poincareRot A).rot⁻¹ q'))) =
              inducedMassiveFiber hm σ₂ (poincareRot A) q' (M (boostSpatial hm A⁻¹ q') (ψ (boostSpatial hm A⁻¹ q'))) := by
            rw [← h1, ← h2]; exact congr_arg (fun χ : Lp K₂ 2 (lorentzInvMeasure m) => χ q') hEq
          simpa [inducedMassiveFiber, poincareRot, minkDot_zero_left] using h12
        filter_upwards [(measurePreserving_boostSpatial hm A).quasiMeasurePreserving.ae_eq_comp hcomb, indicatorConstLp_coeFn (p := 2) (hs := hDm n) (hμs := (hDfin n).ne) (c := b i)] with q hq hi hqD
        have hinv : boostSpatial hm A⁻¹ (boostSpatial hm A q) = q := by rw [← Function.comp_apply (f := boostSpatial hm A⁻¹), ← boostSpatial_mul, inv_mul_cancel, boostSpatial_one]; rfl
        simp only [Function.comp_apply, hinv] at hq; rwa [hi, Set.indicator_of_mem hqD] at hq
      filter_upwards [hDae, ae_all_iff.mpr hpiece] with q ⟨n, hqn⟩ hall; exact hall n hqn
    filter_upwards [ae_all_iff.mpr hvec] with q hq; refine ContinuousLinearMap.ext fun v => ?_
    have hinv_s : σ₁ (wignerRotSU2 hm A (massShellChart hm q)) (σ₁ (wignerRotSU2 hm A (massShellChart hm q))⁻¹ v) = v := by
      simpa using congr_arg (fun L : K₁ →ₗᵢ[ℂ] K₁ => L v) (by rw [← map_mul, mul_inv_cancel, map_one] : σ₁ _ * σ₁ _ = 1)
    conv_lhs => rw [← hinv_s, ← b.sum_repr (σ₁ (wignerRotSU2 hm A (massShellChart hm q))⁻¹ v), map_sum, map_sum]
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, map_smul]
    conv_rhs => rw [← b.sum_repr (σ₁ (wignerRotSU2 hm A (massShellChart hm q))⁻¹ v), map_sum, map_sum]
    simp only [map_smul]; exact Finset.sum_congr rfl fun i _ => by rw [hq i]
  let Mt : (Fin 3 → ℝ) → (K₁ →L[ℂ] K₂) := fun q => (σ₂ (massiveGauge hm q)⁻¹).toContinuousLinearMap ∘L M q ∘L (σ₁ (massiveGauge hm q)).toContinuousLinearMap
  have hcont_gauge : Continuous (massiveGauge hm) := Continuous.subtype_mk (Continuous.subtype_mk
    ((continuous_sl2_inv_val (continuous_massiveBoost_val' hm)).mul ((continuous_pi fun i => continuous_pi fun j => by fin_cases i <;> fin_cases j <;> simp [bMat] <;> fun_prop : Continuous fun x : Fin 3 → ℝ => (bMat x).1).comp (continuous_massiveBInv hm))) _) _
  have hcont_inv_su2 : Continuous fun R : SU2 => R⁻¹ := Continuous.subtype_mk (Continuous.subtype_mk (continuous_sl2_inv_val (continuous_subtype_val.comp continuous_subtype_val)) _) _
  have hMt_sm : StronglyMeasurable Mt :=
    (ContinuousLinearMap.compL ℂ K₁ K₂ K₂).isBoundedBilinearMap.continuous.comp_stronglyMeasurable
      (((continuous_unitary_toCLM σ₂ hσ₂).comp (hcont_inv_su2.comp hcont_gauge)).stronglyMeasurable.prodMk
        ((ContinuousLinearMap.compL ℂ K₁ K₁ K₂).isBoundedBilinearMap.continuous.comp_stronglyMeasurable
          (hM_sm.prodMk ((continuous_unitary_toCLM σ₁ hσ₁).comp hcont_gauge).stronglyMeasurable)))
  have hcont_bChart : Continuous (massiveBChart m) := continuous_pi fun i => by fin_cases i <;> dsimp [massiveBChart] <;> fun_prop
  have hMt_bInv (x : Fin 3 → ℝ) : ∀ᵐ y ∂volume, Mt (massiveBChart m (bMul x y)) = Mt (massiveBChart m y) := by
    have hq_ae : ∀ᵐ q ∂lorentzInvMeasure m, Mt (boostSpatial hm (bMat x) q) = Mt q := (hM_cov (bMat x)).mono fun q hq => by
      have hcoc := massiveGauge_bMat_cocycle hm x q
      have hcoc1 : (massiveGauge hm (boostSpatial hm (bMat x) q))⁻¹ * wignerRotSU2 hm (bMat x) (massShellChart hm q) = (massiveGauge hm q)⁻¹ := by
        calc _ = ((massiveGauge hm (boostSpatial hm (bMat x) q))⁻¹ * wignerRotSU2 hm (bMat x) (massShellChart hm q) * massiveGauge hm q) * (massiveGauge hm q)⁻¹ := by group
          _ = (massiveGauge hm q)⁻¹ := by rw [hcoc, one_mul]
      have hcoc2 : (wignerRotSU2 hm (bMat x) (massShellChart hm q))⁻¹ * massiveGauge hm (boostSpatial hm (bMat x) q) = massiveGauge hm q := by
        calc _ = (wignerRotSU2 hm (bMat x) (massShellChart hm q))⁻¹ * massiveGauge hm (boostSpatial hm (bMat x) q) *
            ((massiveGauge hm (boostSpatial hm (bMat x) q))⁻¹ * wignerRotSU2 hm (bMat x) (massShellChart hm q) * massiveGauge hm q) := by rw [hcoc, mul_one]
          _ = massiveGauge hm q := by group
      refine ContinuousLinearMap.ext fun v => ?_; simp only [Mt, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, hq]
      have h2 : σ₁ (wignerRotSU2 hm (bMat x) (massShellChart hm q))⁻¹ (σ₁ (massiveGauge hm (boostSpatial hm (bMat x) q)) v) = σ₁ (massiveGauge hm q) v := by rw [← hcoc2, map_mul]; rfl
      have h1 (u : K₂) : σ₂ (massiveGauge hm (boostSpatial hm (bMat x) q))⁻¹ (σ₂ (wignerRotSU2 hm (bMat x) (massShellChart hm q)) u) = σ₂ (massiveGauge hm q)⁻¹ u := by rw [← hcoc1, map_mul]; rfl
      rw [h2, h1]
    let N := {y : Fin 3 → ℝ | Mt (massiveBChart m (bMul x y)) ≠ Mt (massiveBChart m y)}
    have hNm : MeasurableSet N := by
      have hsm : StronglyMeasurable fun y => ‖Mt (massiveBChart m (bMul x y)) - Mt (massiveBChart m y)‖ :=
        ((hMt_sm.comp_measurable (hcont_bChart.comp (continuous_bMul.comp (continuous_const.prodMk continuous_id))).measurable).sub (hMt_sm.comp_measurable hcont_bChart.measurable)).norm
      convert (measurableSet_singleton (0 : ℝ)).compl.preimage hsm.measurable using 1; ext y; simp [N, sub_eq_zero]
    rw [ae_iff]; change volume N = 0; rw [← massiveBChart_null_iff hm hNm]
    refine measure_mono_null (fun q ⟨y, hyN, hy⟩ => ?_) hq_ae; rw [← hy]
    change Mt (boostSpatial hm (bMat x) (massiveBChart m y)) ≠ Mt (massiveBChart m y); rwa [boostSpatial_bMat_massiveBChart hm]
  obtain ⟨T₀, hT₀_vol⟩ := ae_const_of_bMul_invariant (hMt_sm.comp_measurable hcont_bChart.measurable) hMt_bInv
  have hMt_ae : ∀ᵐ q ∂lorentzInvMeasure m, Mt q = T₀ := by
    let N := {y : Fin 3 → ℝ | Mt (massiveBChart m y) ≠ T₀}
    have hNm : MeasurableSet N := by
      have hsm : StronglyMeasurable fun y => ‖Mt (massiveBChart m y) - T₀‖ := ((hMt_sm.comp_measurable hcont_bChart.measurable).sub stronglyMeasurable_const).norm
      convert (measurableSet_singleton (0 : ℝ)).compl.preimage hsm.measurable using 1; ext y; simp [N, sub_eq_zero]
    rw [ae_iff]; exact measure_mono_null (t := massiveBChart m '' N)
      (fun q hq => ⟨massiveBInv m q, show Mt (massiveBChart m (massiveBInv m q)) ≠ T₀ by rw [massiveBChart_massiveBInv hm]; exact hq, massiveBChart_massiveBInv hm q⟩)
      ((massiveBChart_null_iff hm hNm).mpr (by simpa [ae_iff, N] using hT₀_vol))
  have hT₀_rep : IntertwinesRep σ₁ σ₂ T₀ := fun R => by
    let hR : (Fin 3 → ℝ) → SU2 := fun q => (massiveGauge hm (boostSpatial hm R.1 q))⁻¹ * wignerRotSU2 hm R.1 (massShellChart hm q) * massiveGauge hm q
    have hR0 : hR 0 = R := Subtype.ext (by
      have hb0 : boostSpatial hm R.1 0 = 0 := by
        rw [boostSpatial, massShellChart_zero_eq_restPoint hm, show sl2ActMassShell R.1 (restPoint hm) = restPoint hm from Subtype.ext ((stabilizer_massive_eq_SU2 hm.ne' R.1).mpr R.2), ← massShellChart_zero_eq_restPoint hm, spatialOfMassShell_massShellChart]
      simp [hR, hb0, massiveGauge_zero hm, massShellChart_zero_eq_restPoint hm, wignerRotSU2, wignerRot_at_rest_su2 hm R.2])
    have hR_ae : ∀ᵐ q ∂lorentzInvMeasure m, (σ₂ (hR q)).toContinuousLinearMap ∘L T₀ ∘L (σ₁ (hR q)⁻¹).toContinuousLinearMap = T₀ := by
      filter_upwards [hM_cov R.1, hMt_ae, (measurePreserving_boostSpatial hm R.1).quasiMeasurePreserving.ae_eq_comp hMt_ae] with q hcov h1 h2
      simp only [Function.comp_apply] at h2; refine ContinuousLinearMap.ext fun v => ?_
      have hM_eq (x : Fin 3 → ℝ) (hx : Mt x = T₀) (w : K₁) : M x w = σ₂ (massiveGauge hm x) (T₀ (σ₁ (massiveGauge hm x)⁻¹ w)) := by
        have h := congr_arg (fun L : K₁ →L[ℂ] K₂ => σ₂ (massiveGauge hm x) (L (σ₁ (massiveGauge hm x)⁻¹ w))) hx
        have hi2 (u : K₂) : σ₂ (massiveGauge hm x) (σ₂ (massiveGauge hm x)⁻¹ u) = u := by simpa using congr_arg (fun L : K₂ →ₗᵢ[ℂ] K₂ => L u) (by rw [← map_mul, mul_inv_cancel, map_one] : σ₂ _ * σ₂ _ = 1)
        have hi1 (u : K₁) : σ₁ (massiveGauge hm x) (σ₁ (massiveGauge hm x)⁻¹ u) = u := by simpa using congr_arg (fun L : K₁ →ₗᵢ[ℂ] K₁ => L u) (by rw [← map_mul, mul_inv_cancel, map_one] : σ₁ _ * σ₁ _ = 1)
        simpa [Mt, hi1, hi2] using h
      have hstep := congr_arg (fun L : K₁ →L[ℂ] K₂ => σ₂ (massiveGauge hm (boostSpatial hm R.1 q))⁻¹ (L (σ₁ (massiveGauge hm (boostSpatial hm R.1 q)) v))) hcov
      simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap] at hstep ⊢
      rw [show σ₂ (massiveGauge hm (boostSpatial hm R.1 q))⁻¹ (M (boostSpatial hm R.1 q) (σ₁ (massiveGauge hm (boostSpatial hm R.1 q)) v)) = T₀ v from congr_arg (fun L : K₁ →L[ℂ] K₂ => L v) h2, hM_eq q h1] at hstep
      have hmul2 (u : K₂) : σ₂ (hR q) u = σ₂ (massiveGauge hm (boostSpatial hm R.1 q))⁻¹ (σ₂ (wignerRotSU2 hm R.1 (massShellChart hm q)) (σ₂ (massiveGauge hm q) u)) := by simp [hR, map_mul]
      have hmul1 : σ₁ (hR q)⁻¹ v = σ₁ (massiveGauge hm q)⁻¹ (σ₁ (wignerRotSU2 hm R.1 (massShellChart hm q))⁻¹ (σ₁ (massiveGauge hm (boostSpatial hm R.1 q)) v)) := by
        rw [show (hR q)⁻¹ = (massiveGauge hm q)⁻¹ * (wignerRotSU2 hm R.1 (massShellChart hm q))⁻¹ * massiveGauge hm (boostSpatial hm R.1 q) by simp [hR, mul_assoc], map_mul, map_mul]; rfl
      rw [hmul2, hmul1]; exact hstep.symm
    have hR_cont : Continuous hR := ((hcont_inv_su2.comp (hcont_gauge.comp (continuous_boostSpatial hm R.1))).mul (continuous_wignerRotSU2 hm R.1)).mul hcont_gauge
    have hf_cont : Continuous fun q => (σ₂ (hR q)).toContinuousLinearMap ∘L T₀ ∘L (σ₁ (hR q)⁻¹).toContinuousLinearMap :=
      (ContinuousLinearMap.compL ℂ K₁ K₂ K₂).isBoundedBilinearMap.continuous.comp
        (((continuous_unitary_toCLM σ₂ hσ₂).comp hR_cont).prodMk
          ((ContinuousLinearMap.compL ℂ K₁ K₁ K₂).isBoundedBilinearMap.continuous.comp
            (continuous_const.prodMk ((continuous_unitary_toCLM σ₁ hσ₁).comp (hcont_inv_su2.comp hR_cont)))))
    have hat0 := eq_const_of_ae_eq_of_continuousAt hf_cont.continuousAt hR_ae fun U hUo h0U => lorentzInvMeasure_open_pos hm hUo ⟨0, h0U⟩
    rw [hR0] at hat0; refine ContinuousLinearMap.ext fun v => ?_
    have hi : σ₁ R⁻¹ (σ₁ R v) = v := by simpa using congr_arg (fun L : K₁ →ₗᵢ[ℂ] K₁ => L v) (by rw [← map_mul, inv_mul_cancel, map_one] : σ₁ R⁻¹ * σ₁ R = 1)
    simpa [hi] using (congr_arg (fun L : K₁ →L[ℂ] K₂ => L (σ₁ R v)) hat0).symm
  have hT_eq : T = induceMassiveIntertwiner m T₀ := ContinuousLinearMap.ext fun ψ => Lp.ext (by
    filter_upwards [hTM ψ, constMulCLM_coeFn (lorentzInvMeasure m) T₀ ψ, hMt_ae] with q h1 h2 h3
    change (T ψ) q = (constMulCLM (lorentzInvMeasure m) T₀ ψ) q; rw [h1, h2]
    have h := congr_arg (fun L : K₁ →L[ℂ] K₂ => σ₂ (massiveGauge hm q) (L (σ₁ (massiveGauge hm q)⁻¹ (ψ q)))) h3
    have hi2 (u : K₂) : σ₂ (massiveGauge hm q) (σ₂ (massiveGauge hm q)⁻¹ u) = u := by simpa using congr_arg (fun L : K₂ →ₗᵢ[ℂ] K₂ => L u) (by rw [← map_mul, mul_inv_cancel, map_one] : σ₂ _ * σ₂ _ = 1)
    have hi1 (u : K₁) : σ₁ (massiveGauge hm q) (σ₁ (massiveGauge hm q)⁻¹ u) = u := by simpa using congr_arg (fun L : K₁ →ₗᵢ[ℂ] K₁ => L u) (by rw [← map_mul, mul_inv_cancel, map_one] : σ₁ _ * σ₁ _ = 1)
    have hint := congr_arg (fun L : K₁ →L[ℂ] K₂ => L (σ₁ (massiveGauge hm q)⁻¹ (ψ q))) (hT₀_rep (massiveGauge hm q))
    simp only [Mt, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, hi1, hi2] at h hint
    rw [h, ← hint])
  exact ⟨T₀, ⟨hT₀_rep, hT_eq⟩, fun S₀ ⟨_, hS⟩ => constMulCLM_injective hBm hBpos hBfin (hS.symm.trans hT_eq)⟩

/-! ### Section 3: Irreducibility, Unitary Equivalence & Concrete Spin-`j` Bridge -/

/-- **Massive Mackey Irreducibility Equivalence:** `(inducedMassiveRep hm σ hσ, inducedMassivePVM hm σ hσ)`
is jointly irreducible iff `σ` is irreducible on `K`. -/
theorem inducedMassive_irreducible_iff {m : ℝ} (hm : 0 < m) {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [FiniteDimensional ℂ K]
    (σ : SU2 →* (K →ₗᵢ[ℂ] K)) (hσ : ∀ v : K, Continuous fun R : SU2 => σ R v) :
    IsSystemIrreducible (inducedMassivePVM hm σ hσ) ↔ IsUnitaryIrreducible σ := by
  obtain ⟨hBm, hBpos, hBfin⟩ := lorentzInvMeasure_ball_pos_fin hm
  have hc := massive_mackey_intertwiner_classification hm σ hσ σ hσ
  exact irreducible_iff_of_intertwiner_class hBm hBpos hBfin (inducedMassivePVM hm σ hσ)
    fun T => ⟨fun hT => let ⟨T₀, h1, _⟩ := hc.2.2 T hT; ⟨T₀, h1⟩, fun ⟨T₀, h1, h2⟩ => h2 ▸ hc.1 T₀ h1⟩

/-- **Massive Mackey Equivalence Theorem:** Two massive induced systems are unitarily equivalent
iff their `SU(2)` little-group representations are unitarily equivalent. -/
theorem inducedMassive_equiv_iff {m : ℝ} (hm : 0 < m) {K₁ K₂ : Type*}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁] [FiniteDimensional ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂] [FiniteDimensional ℂ K₂]
    (σ₁ : SU2 →* (K₁ →ₗᵢ[ℂ] K₁)) (hσ₁ : ∀ v : K₁, Continuous fun R : SU2 => σ₁ R v)
    (σ₂ : SU2 →* (K₂ →ₗᵢ[ℂ] K₂)) (hσ₂ : ∀ v : K₂, Continuous fun R : SU2 => σ₂ R v) :
    (∃ W : Lp K₁ 2 (lorentzInvMeasure m) ≃ₗᵢ[ℂ] Lp K₂ 2 (lorentzInvMeasure m),
      IsSystemEquiv (inducedMassivePVM hm σ₁ hσ₁) (inducedMassivePVM hm σ₂ hσ₂) W) ↔
    (∃ W₀ : K₁ ≃ₗᵢ[ℂ] K₂, IsUnitaryEquiv σ₁ σ₂ W₀) := by
  obtain ⟨hBm, hBpos, hBfin⟩ := lorentzInvMeasure_ball_pos_fin hm
  have hc := massive_mackey_intertwiner_classification hm σ₁ hσ₁ σ₂ hσ₂
  exact equiv_iff_of_intertwiner_class hBm hBpos hBfin (inducedMassivePVM hm σ₁ hσ₁) (inducedMassivePVM hm σ₂ hσ₂)
    fun T => ⟨fun hT => let ⟨T₀, h1, _⟩ := hc.2.2 T hT; ⟨T₀, h1⟩, fun ⟨T₀, h1, h2⟩ => h2 ▸ hc.1 T₀ h1⟩

end
end EverythingIsALie.Spacetime.Wigner