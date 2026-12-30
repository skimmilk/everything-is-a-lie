/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1Coulomb.Box4DPoincare
import SymmetryPhysics.LatticeGauge.AbelianAndCluster.U1D4VillainDuality

/-!
# 4D Compact `U(1)` Villain Lattice Gauge Theory on the Free-Boundary Box `Λ_L`

Defines the 4D compact `U(1)` Villain lattice gauge theory on the finite free-boundary cubical box
`Λ_L = ∏_{μ=0}^3 {0, ..., L_μ - 1}` (in particular the isotropic box `Λ_N = [0, N - 1]^4` when
`L = isoL N`), where `H²(Λ_L; ℤ) = H³(Λ_L; ℤ) = 0`:

1. Gauge field `BoxConfig4D L := BoxCell L 1 → U1`, product Haar measure `μBox4D L`, plaquette
   holonomy `boxPlaqAngle L A p`, Villain Boltzmann weight `boxVillainWeight L β A`, partition
   function `boxVillainZ L β > 0`, and charge-`q` Wilson loop `boxWilsonLoop L q J A` with
   normalized expectation `boxVillainWilsonExpect L β q J`.
2. Exact local `U(1)` gauge invariance (`boxPlaqAngle_gaugeAct`, `boxWilsonLoop_gaugeAct`) and
   exact maximal-spanning-tree gauge fixing (`integral_boxConfig_eq_free`).
3. Rectangular `R × T` spanning surface `boxRectSurface N R T` and oriented boundary loop current
   `boxRectLoopCurrent N R T := d₁* (boxRectSurface N R T)` (`1 ≤ R, T < N`) with explicit
   edge-by-edge formula (`boxRectLoopCurrent_apply`) matching `U1D4SpinWave.rectLoopCurrent`.
4. Exact Banks–Myerson–Kogut / Peskin dual coclosed `m`-expansion on `Λ_L`:
   `boxVillainWilsonExpect L β q J = (∑'_{d₁* m = -q J} exp(-‖m‖₂² / (2β))) / (∑'_{d₁* m = 0} exp(-‖m‖₂² / (2β)))`,
   and strict positivity `0 < (boxVillainWilsonExpect L β q J).re` whenever `J = d₁* Σ`.
-/

namespace SymmetryPhysics.LatticeGauge.U1Coulomb

open scoped Real ENNReal BigOperators
open MeasureTheory SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain

noncomputable section

/-! ### 1. Compact `U(1)` Villain Model, Gauge Invariance & Tree Gauge Fixing on `Λ_L` -/

section VillainBox

/-- Compact `U(1)` 1-form gauge configuration on the free-boundary 4D box `Λ_L`. -/
abbrev BoxConfig4D (L : Fin 4 → ℕ) := BoxCell L 1 → U1

/-- Normalized product Haar probability measure on `BoxConfig4D L`. -/
def μBox4D (L : Fin 4 → ℕ) : Measure (BoxConfig4D L) :=
  Measure.pi fun _ : BoxCell L 1 => u1HaarMeasure

instance instProbμBox4D (L : Fin 4 → ℕ) : IsProbabilityMeasure (μBox4D L) := by
  unfold μBox4D; infer_instance

/-- Plaquette holonomy angle `(d₁ A)_p ∈ U(1)` on `Λ_L`. -/
def boxPlaqAngle (L : Fin 4 → ℕ) (A : BoxConfig4D L) (p : BoxCell L 2) : U1 :=
  ∑ μ : Fin 4, if h : μ ∈ p.1.1.1 then
    (orientSign μ p.1.1.1) • (A (boxFacePlus p μ h) - A (boxFaceMinus p μ h)) else 0

@[fun_prop] lemma continuous_boxPlaqAngle (L : Fin 4 → ℕ) (p : BoxCell L 2) :
    Continuous (fun A : BoxConfig4D L => boxPlaqAngle L A p) := by
  unfold boxPlaqAngle; refine continuous_finsetSum _ fun μ _ => ?_
  by_cases h : μ ∈ p.1.1.1
  · simp only [dif_pos h]
    exact ((continuous_apply (boxFacePlus p μ h)).sub (continuous_apply (boxFaceMinus p μ h))).zsmul _
  · simp only [dif_neg h]; exact continuous_const

/-- Local `U(1)` gauge transformation `A ↦ A + d₀ χ` on `Λ_L`. -/
def boxGaugeAct (L : Fin 4 → ℕ) (χ : BoxCell L 0 → U1) (A : BoxConfig4D L) : BoxConfig4D L :=
  fun e => A e + ∑ μ : Fin 4, if h : μ ∈ e.1.1.1 then
    (orientSign μ e.1.1.1) • (χ (boxFacePlus e μ h) - χ (boxFaceMinus e μ h)) else 0

/-- Exact `U(1)` gauge invariance of `boxPlaqAngle` on `Λ_L`. -/
theorem boxPlaqAngle_gaugeAct (L : Fin 4 → ℕ) (χ : BoxCell L 0 → U1) (A : BoxConfig4D L)
    (p : BoxCell L 2) : boxPlaqAngle L (boxGaugeAct L χ A) p = boxPlaqAngle L A p := by
  have hLiftA : ∀ e : BoxCell L 1, ∃ a : ℝ, (a : U1) = A e := fun e => QuotientAddGroup.mk_surjective (A e)
  have hLiftχ : ∀ v : BoxCell L 0, ∃ c : ℝ, (c : U1) = χ v := fun v => QuotientAddGroup.mk_surjective (χ v)
  choose a ha using hLiftA; choose c hc using hLiftχ
  have hAct : ∀ e : BoxCell L 1, boxGaugeAct L χ A e = ((a e + bd ℝ L 0 c e : ℝ) : U1) := fun e => by
    unfold boxGaugeAct; simp only [bd, LinearMap.coe_mk, AddHom.coe_mk, QuotientAddGroup.mk_add, ha, QuotientAddGroup.mk_sum]
    congr 1; refine Finset.sum_congr rfl fun μ _ => ?_; split_ifs with h
    · rw [← hc, ← hc, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
    · rfl
  have hPlaq : ∀ (f : BCochain ℝ L 1), boxPlaqAngle L (fun e => (f e : U1)) p = ((bd ℝ L 1 f p : ℝ) : U1) := fun f => by
    unfold boxPlaqAngle; simp only [bd, LinearMap.coe_mk, AddHom.coe_mk, QuotientAddGroup.mk_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_; split_ifs with h
    · rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
    · rfl
  rw [show boxGaugeAct L χ A = fun e => ((a + bd ℝ L 0 c) e : U1) from funext hAct,
    show A = fun e => (a e : U1) from funext fun e => (ha e).symm, hPlaq, hPlaq, map_add, bd_comp_bd, add_zero]

/-- Charge-`q` Wilson loop `W_{q, J}(A) = ∏_e exp(i q J(e) A(e))` on `Λ_L`. -/
def boxWilsonLoop (L : Fin 4 → ℕ) (q : ℤ) (J : BCochain ℤ L 1) (A : BoxConfig4D L) : ℂ :=
  ∏ e : BoxCell L 1, u1Char (q * J e) (A e)

@[fun_prop] lemma continuous_boxWilsonLoop (L : Fin 4 → ℕ) (q : ℤ) (J : BCochain ℤ L 1) :
    Continuous (boxWilsonLoop L q J) :=
  continuous_finsetProd _ fun e _ => (continuous_u1Char (q * J e)).comp (continuous_apply e)

lemma norm_boxWilsonLoop (L : Fin 4 → ℕ) (q : ℤ) (J : BCochain ℤ L 1) (A : BoxConfig4D L) :
    ‖boxWilsonLoop L q J A‖ = 1 := by
  unfold boxWilsonLoop; rw [norm_prod]; exact Finset.prod_eq_one fun e _ => norm_u1Char _ _

/-- Exact `U(1)` gauge invariance of `boxWilsonLoop` for every conserved current `d₀* J = 0`. -/
theorem boxWilsonLoop_gaugeAct (L : Fin 4 → ℕ) (q : ℤ) {J : BCochain ℤ L 1}
    (hJ : bdAdj ℤ L 0 J = 0) (χ : BoxCell L 0 → U1) (A : BoxConfig4D L) :
    boxWilsonLoop L q J (boxGaugeAct L χ A) = boxWilsonLoop L q J A := by
  have hLiftA : ∀ e : BoxCell L 1, ∃ a : ℝ, (a : U1) = A e := fun e => QuotientAddGroup.mk_surjective (A e)
  have hLiftχ : ∀ v : BoxCell L 0, ∃ c : ℝ, (c : U1) = χ v := fun v => QuotientAddGroup.mk_surjective (χ v)
  choose a ha using hLiftA; choose c hc using hLiftχ
  have hAct : ∀ e : BoxCell L 1, boxGaugeAct L χ A e = ((a e + bd ℝ L 0 c e : ℝ) : U1) := fun e => by
    unfold boxGaugeAct; simp only [bd, LinearMap.coe_mk, AddHom.coe_mk, QuotientAddGroup.mk_add, ha, QuotientAddGroup.mk_sum]
    congr 1; refine Finset.sum_congr rfl fun μ _ => ?_; split_ifs with h
    · rw [← hc, ← hc, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
    · rfl
  have hDot0 : bDot ℝ (bd ℝ L 0 c) (fun e => (J e : ℝ)) = 0 := by
    rw [bDot_bd_eq_bdAdj]; unfold bDot; refine Finset.sum_eq_zero fun v _ => ?_
    have hCast : bdAdj ℝ L 0 (fun e => (J e : ℝ)) v = (bdAdj ℤ L 0 J v : ℝ) := by
      simp only [bdAdj, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_; split_ifs <;> push_cast <;> ring
    rw [hCast, hJ, Pi.zero_apply, Int.cast_zero, mul_zero]
  unfold boxWilsonLoop
  simp_rw [hAct, ← ha, u1Char_coe, ← Complex.exp_sum]
  congr 1
  have hDiff : (∑ e : BoxCell L 1, Complex.I * ((q * J e : ℤ) : ℂ) * ((a e + bd ℝ L 0 c e : ℝ) : ℂ)) -
      (∑ e : BoxCell L 1, Complex.I * ((q * J e : ℤ) : ℂ) * (a e : ℂ)) =
      Complex.I * (q : ℂ) * ((bDot ℝ (bd ℝ L 0 c) (fun e => (J e : ℝ)) : ℝ) : ℂ) := by
    rw [← Finset.sum_sub_distrib]; unfold bDot; rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => by push_cast; ring
  rw [hDot0, Complex.ofReal_zero, mul_zero] at hDiff
  exact sub_eq_zero.mp hDiff

/-- 4D Villain Boltzmann weight `∏_p villainWeightU1 β ((d₁ A)_p)` on `Λ_L`. -/
def boxVillainWeight (L : Fin 4 → ℕ) (β : ℝ) (A : BoxConfig4D L) : ℝ :=
  ∏ p : BoxCell L 2, villainWeightU1 β (boxPlaqAngle L A p)

lemma boxVillainWeight_pos (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β) (A : BoxConfig4D L) :
    0 < boxVillainWeight L β A :=
  Finset.prod_pos fun p _ => villainWeightU1_pos hβ (boxPlaqAngle L A p)

lemma boxVillainWeight_gaugeAct (L : Fin 4 → ℕ) (β : ℝ) (χ : BoxCell L 0 → U1) (A : BoxConfig4D L) :
    boxVillainWeight L β (boxGaugeAct L χ A) = boxVillainWeight L β A :=
  Finset.prod_congr rfl fun p _ => by rw [boxPlaqAngle_gaugeAct]

/-- 4D compact `U(1)` Villain partition function on the free-boundary box `Λ_L`. -/
def boxVillainZ (L : Fin 4 → ℕ) (β : ℝ) : ℝ :=
  ∫ A : BoxConfig4D L, boxVillainWeight L β A ∂(μBox4D L)

/-- Normalized complex Wilson-loop expectation `⟨W_{q, J}⟩_{Villain, Λ_L}(β)`. -/
def boxVillainWilsonExpect (L : Fin 4 → ℕ) (β : ℝ) (q : ℤ) (J : BCochain ℤ L 1) : ℂ :=
  (∫ A : BoxConfig4D L, boxWilsonLoop L q J A * (boxVillainWeight L β A : ℂ) ∂(μBox4D L)) /
    (boxVillainZ L β : ℂ)

/-- Non-tree (gauge-free) link configurations on `Λ_L`. -/
abbrev BoxFreeConfig4D (L : Fin 4 → ℕ) := { e : BoxCell L 1 // ¬ isTreeEdge e } → U1

/-- Normalized product Haar measure on non-tree links `E_free`. -/
def μBoxFree4D (L : Fin 4 → ℕ) : Measure (BoxFreeConfig4D L) :=
  Measure.pi fun _ : { e : BoxCell L 1 // ¬ isTreeEdge e } => u1HaarMeasure

instance instProbμBoxFree4D (L : Fin 4 → ℕ) : IsProbabilityMeasure (μBoxFree4D L) := by
  unfold μBoxFree4D; infer_instance

/-- Extend a non-tree link configuration by `0` on every tree edge. -/
def extendTreeZero {L : Fin 4 → ℕ} (A : BoxFreeConfig4D L) : BoxConfig4D L :=
  fun e => if h : isTreeEdge e then 0 else A ⟨e, h⟩

/-- Exact maximal-spanning-tree gauge fixing for any gauge-invariant integrable observable on `Λ_L`. -/
theorem integral_boxConfig_eq_free (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (F : BoxConfig4D L → E)
    (hInv : ∀ (χ : BoxCell L 0 → U1) (A : BoxConfig4D L), F (boxGaugeAct L χ A) = F A)
    (hInt : Integrable F (μBox4D L)) :
    ∫ A : BoxConfig4D L, F A ∂(μBox4D L) = ∫ A : BoxFreeConfig4D L, F (extendTreeZero A) ∂(μBoxFree4D L) := by
  let p : BoxCell L 1 → Prop := isTreeEdge
  let eqv := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : BoxCell L 1 => U1) p
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : BoxCell L 1 => u1HaarMeasure) p
  have hmpSymm := hmp.symm
  have hEq1 : ∫ A : BoxConfig4D L, F A ∂(μBox4D L) =
      ∫ z : (Subtype p → U1) × ({ e : BoxCell L 1 // ¬ p e } → U1), (F ∘ eqv.symm) z
        ∂((Measure.pi fun _ : Subtype p => u1HaarMeasure).prod (μBoxFree4D L)) :=
    (hmpSymm.integral_comp' (g := F)).symm
  rw [hEq1]
  change ∫ z : (Subtype p → U1) × ({ e : BoxCell L 1 // ¬ p e } → U1), (F ∘ eqv.symm) z
      ∂((Measure.pi fun _ : Subtype p => u1HaarMeasure).prod (Measure.pi fun _ : { e : BoxCell L 1 // ¬ p e } => u1HaarMeasure)) = _
  rw [integral_prod (f := F ∘ eqv.symm) (hmpSymm.integrable_comp_of_integrable hInt)]
  have hInner : ∀ u : Subtype p → U1,
      ∫ v : BoxFreeConfig4D L, (F ∘ eqv.symm) (u, v) ∂(μBoxFree4D L) =
        ∫ v : BoxFreeConfig4D L, F (extendTreeZero v) ∂(μBoxFree4D L) := fun u => by
    have hLiftU : ∀ e : Subtype p, ∃ r : ℝ, (r : U1) = u e := fun e => QuotientAddGroup.mk_surjective (u e)
    choose r hr using hLiftU
    let g : BCochain ℝ L 1 := fun e => if h : isTreeEdge e then r ⟨e, h⟩ else 0
    let χ : BoxCell L 0 → U1 := fun v => ((-poincareH ℝ L 0 g v : ℝ) : U1)
    let shift : BoxFreeConfig4D L := fun e => ((-bd ℝ L 0 (poincareH ℝ L 0 g) e.1 : ℝ) : U1)
    have hGaugeEq : ∀ v : BoxFreeConfig4D L,
        boxGaugeAct L χ (eqv.symm (u, v)) = extendTreeZero (fun e => v e + shift e) := fun v => by
      funext e; obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective (eqv.symm (u, v) e)
      have hStep : boxGaugeAct L χ (eqv.symm (u, v)) e = ((a + (-bd ℝ L 0 (poincareH ℝ L 0 g) e) : ℝ) : U1) := by
        unfold boxGaugeAct; simp only [bd, LinearMap.coe_mk, AddHom.coe_mk, χ]
        rw [← ha, QuotientAddGroup.mk_add, ← Finset.sum_neg_distrib, QuotientAddGroup.mk_sum]
        congr 1; refine Finset.sum_congr rfl fun μ _ => ?_; split_ifs with h
        · rw [← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]; congr 1; ring
        · simp
      rw [hStep]
      by_cases he : isTreeEdge e
      · have hHom := congrFun (poincareH_homotopy ℝ L 0 g) e
        rw [Pi.add_apply, poincareH_one_eq_zero_on_tree ℝ L (bd ℝ L 1 g) he, add_zero] at hHom
        have hEqA : (a : U1) = (g e : U1) := by
          rw [ha]; simp only [eqv, p, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_pos he, g, hr]
        rw [extendTreeZero, dif_pos he, hHom, QuotientAddGroup.mk_add, hEqA,
          ← QuotientAddGroup.mk_add, add_neg_cancel, QuotientAddGroup.mk_zero]
      · rw [extendTreeZero, dif_neg he, QuotientAddGroup.mk_add, ha]
        simp only [eqv, p, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_neg he, shift]
    let shiftEquiv : BoxFreeConfig4D L ≃ᵐ BoxFreeConfig4D L :=
      { toFun := fun v e => v e + shift e
        invFun := fun v e => v e - shift e
        left_inv := fun v => funext fun e => add_sub_cancel_right _ _
        right_inv := fun v => funext fun e => sub_add_cancel _ _
        measurable_toFun := measurable_pi_lambda _ fun e => (continuous_id.add continuous_const).measurable.comp (measurable_pi_apply e)
        measurable_invFun := measurable_pi_lambda _ fun e => (continuous_id.sub continuous_const).measurable.comp (measurable_pi_apply e) }
    have hShiftMP : MeasurePreserving shiftEquiv (μBoxFree4D L) (μBoxFree4D L) :=
      measurePreserving_pi _ _ (f := fun (e : { e : BoxCell L 1 // ¬ isTreeEdge e }) (x : U1) => x + shift e) fun e => by
        simpa [add_comm] using measurePreserving_add_left_u1 (shift e)
    calc ∫ v : BoxFreeConfig4D L, (F ∘ eqv.symm) (u, v) ∂(μBoxFree4D L)
        = ∫ v : BoxFreeConfig4D L, F (boxGaugeAct L χ (eqv.symm (u, v))) ∂(μBoxFree4D L) :=
          integral_congr_ae (Filter.Eventually.of_forall fun v => (hInv χ _).symm)
      _ = ∫ v : BoxFreeConfig4D L, F (extendTreeZero (shiftEquiv v)) ∂(μBoxFree4D L) :=
          integral_congr_ae (Filter.Eventually.of_forall fun v => congrArg F (hGaugeEq v))
      _ = ∫ v : BoxFreeConfig4D L, F (extendTreeZero v) ∂(μBoxFree4D L) :=
          hShiftMP.integral_comp' (g := fun v => F (extendTreeZero v))
  have hInner' : ∀ u : Subtype p → U1,
      ∫ v : { e : BoxCell L 1 // ¬ p e } → U1, (F ∘ eqv.symm) (u, v) ∂(Measure.pi fun _ => u1HaarMeasure) =
        ∫ v : BoxFreeConfig4D L, F (extendTreeZero v) ∂(μBoxFree4D L) := hInner
  simp_rw [hInner']; rw [integral_const, probReal_univ, one_smul]

end VillainBox

/-! ### 2. Exact Dual Coclosed `m`-Expansion on `Λ_L` -/

section DualExpansion

/-- Exact character-pairing duality on `Λ_L`: `∏_p χ_{m_p}((d₁ A)_p) = ∏_e χ_{(d₁* m)_e}(A_e)`. -/
theorem boxPlaqAngle_char_pairing (L : Fin 4 → ℕ) (m : BCochain ℤ L 2) (A : BoxConfig4D L) :
    ∏ p : BoxCell L 2, u1Char (m p) (boxPlaqAngle L A p) =
      ∏ e : BoxCell L 1, u1Char (bdAdj ℤ L 1 m e) (A e) := by
  have hLift : ∀ e : BoxCell L 1, ∃ a : ℝ, (a : U1) = A e := fun e => QuotientAddGroup.mk_surjective (A e)
  choose a ha using hLift
  have hAngle : ∀ p : BoxCell L 2, boxPlaqAngle L A p = ((bd ℝ L 1 a p : ℝ) : U1) := fun p => by
    unfold boxPlaqAngle; simp only [bd, LinearMap.coe_mk, AddHom.coe_mk, QuotientAddGroup.mk_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_; split_ifs with h
    · rw [← ha, ← ha, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
    · rfl
  have hCastAdj : ∀ e : BoxCell L 1, (bdAdj ℤ L 1 m e : ℝ) = bdAdj ℝ L 1 (fun p => (m p : ℝ)) e := fun e => by
    simp only [bdAdj, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_; split_ifs <;> push_cast <;> ring
  simp_rw [hAngle, u1Char_coe, ← Complex.exp_sum, ← ha, u1Char_coe, ← Complex.exp_sum]
  congr 1
  have hDot := bDot_bd_eq_bdAdj ℝ a (fun p => (m p : ℝ))
  have hL : ∑ p : BoxCell L 2, Complex.I * (m p : ℂ) * (bd ℝ L 1 a p : ℂ) =
      Complex.I * ((bDot ℝ (bd ℝ L 1 a) (fun p => (m p : ℝ)) : ℝ) : ℂ) := by
    unfold bDot; rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by push_cast; ring
  have hR : ∑ e : BoxCell L 1, Complex.I * (bdAdj ℤ L 1 m e : ℂ) * (a e : ℂ) =
      Complex.I * ((bDot ℝ a (bdAdj ℝ L 1 (fun p => (m p : ℝ))) : ℝ) : ℂ) := by
    unfold bDot; rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => by rw [← hCastAdj e]; push_cast; ring
  rw [hL, hR, hDot]

/-- Exact Gauss-law projection on `Λ_L` with external charge current `q J`. -/
theorem integral_boxWilson_mul_plaqChar (L : Fin 4 → ℕ) (q : ℤ) (J : BCochain ℤ L 1) (m : BCochain ℤ L 2) :
    ∫ A : BoxConfig4D L,
        boxWilsonLoop L q J A * (∏ p : BoxCell L 2, u1Char (m p) (boxPlaqAngle L A p)) ∂(μBox4D L) =
      if bdAdj ℤ L 1 m = -(q • J) then 1 else 0 := by
  have hComb : ∀ A : BoxConfig4D L,
      boxWilsonLoop L q J A * (∏ p : BoxCell L 2, u1Char (m p) (boxPlaqAngle L A p)) =
        ∏ e : BoxCell L 1, u1Char (q * J e + bdAdj ℤ L 1 m e) (A e) := fun A => by
    rw [boxPlaqAngle_char_pairing L m A, boxWilsonLoop, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    induction A e using QuotientAddGroup.induction_on with | H φ =>
    rw [u1Char_coe, u1Char_coe, u1Char_coe, ← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hComb]; unfold μBox4D
  rw [integral_fintype_prod_eq_prod (f := fun (e : BoxCell L 1) (u : U1) => u1Char (q * J e + bdAdj ℤ L 1 m e) u)]
  simp_rw [integral_u1Char]
  by_cases h : bdAdj ℤ L 1 m = -(q • J)
  · rw [if_pos h]
    refine Finset.prod_eq_one fun e _ => ?_
    have he : bdAdj ℤ L 1 m e = -(q * J e) := congrFun h e
    rw [he, add_neg_cancel, if_pos rfl]
  · rw [if_neg h]
    obtain ⟨e, he⟩ : ∃ e : BoxCell L 1, q * J e + bdAdj ℤ L 1 m e ≠ 0 := by
      by_contra h0; push Not at h0
      exact h (funext fun e => by have := h0 e; change bdAdj ℤ L 1 m e = -(q * J e); linarith)
    exact Finset.prod_eq_zero (Finset.mem_univ e) (if_neg he)

private lemma summable_prod_mul_nonneg' {α β : Type*} (u : α → ℝ) (v : β → ℝ)
    (hu : Summable u) (hv : Summable v) (hu0 : ∀ a, 0 ≤ u a) (hv0 : ∀ b, 0 ≤ v b) :
    Summable (fun p : α × β => u p.1 * v p.2) := by
  classical
  refine summable_of_sum_le (fun p => mul_nonneg (hu0 p.1) (hv0 p.2)) (c := (∑' a, u a) * (∑' b, v b)) fun F => ?_
  calc ∑ p ∈ F, u p.1 * v p.2
      ≤ ∑ p ∈ F.image Prod.fst ×ˢ F.image Prod.snd, u p.1 * v p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩) fun p _ _ => mul_nonneg (hu0 p.1) (hv0 p.2)
    _ = (∑ a ∈ F.image Prod.fst, u a) * (∑ b ∈ F.image Prod.snd, v b) := by rw [Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ (∑' a, u a) * (∑' b, v b) := mul_le_mul (hu.sum_le_tsum _ fun a _ => hu0 a) (hv.sum_le_tsum _ fun b _ => hv0 b) (Finset.sum_nonneg fun b _ => hv0 b) (tsum_nonneg hu0)

private lemma summable_and_prod_tsum_finset' {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ → ℂ)
    (hf : ∀ i, Summable (fun n : ℤ => ‖f i n‖)) :
    Summable (fun m : s → ℤ => ∏ i : s, ‖f i.1 (m i)‖) ∧ (∏ i ∈ s, ∑' n : ℤ, f i n) = ∑' m : s → ℤ, ∏ i : s, f i.1 (m i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨summable_of_hasFiniteSupport (Set.toFinite _), by simp [tsum_fintype]⟩
  | @insert a s ha ih =>
      obtain ⟨hSumS, hEqS⟩ := ih
      let eqv : (↑(insert a s) → ℤ) ≃ ℤ × (s → ℤ) :=
        { toFun := fun m => (m ⟨a, Finset.mem_insert_self a s⟩, fun i => m ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
          invFun := fun p i => if h : i.1 = a then p.1 else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
          left_inv := fun m => funext fun ⟨x, hx⟩ => by by_cases h : x = a; (subst h; simp); simp [h]
          right_inv := fun ⟨n, m⟩ => Prod.ext (by simp) (funext fun ⟨x, hx⟩ => by have hne : x ≠ a := fun h => ha (h ▸ hx); simp [hne]) }
      have hSplit : ∀ m : ↑(insert a s) → ℤ, (∏ i : ↑(insert a s), f i.1 (m i)) = f a (eqv m).1 * ∏ i : s, f i.1 ((eqv m).2 i) := fun m => by
        let G : ι → ℂ := fun i => if h : i ∈ insert a s then f i (m ⟨i, h⟩) else 0
        rw [(Finset.prod_congr rfl fun i _ => by simp only [G, dif_pos i.2]).trans (Finset.prod_coe_sort (insert a s) G), Finset.prod_insert ha,
          show G a = f a (eqv m).1 by simp only [G, dif_pos (Finset.mem_insert_self a s), eqv]; rfl,
          show (∏ i ∈ s, G i) = ∏ i : s, f i.1 ((eqv m).2 i) from
            (Finset.prod_coe_sort s G).symm.trans (Finset.prod_congr rfl fun i _ => by simp only [G, dif_pos (Finset.mem_insert_of_mem i.2)]; rfl)]
      have hSumProd := summable_prod_mul_nonneg' (fun n => ‖f a n‖) (fun m : s → ℤ => ∏ i : s, ‖f i.1 (m i)‖)
          (hf a) hSumS (fun _ => norm_nonneg _) (fun _ => Finset.prod_nonneg fun _ _ => norm_nonneg _)
      refine ⟨by simp_rw [show ∀ m : ↑(insert a s) → ℤ, (∏ i : ↑(insert a s), ‖f i.1 (m i)‖) = ‖f a (eqv m).1‖ * ∏ i : s, ‖f i.1 ((eqv m).2 i)‖ from fun m => by rw [(norm_prod _ _).symm, hSplit m, norm_mul, norm_prod]]; exact hSumProd.comp_injective eqv.injective, ?_⟩
      rw [Finset.prod_insert ha, hEqS, (hf a).of_norm.tsum_mul_tsum
        (hSumS.of_norm_bounded (f := fun m : s → ℤ => ∏ i : s, f i.1 (m i)) fun m => by rw [norm_prod])
        (hSumProd.of_norm_bounded (f := fun p : ℤ × (s → ℤ) => f a p.1 * ∏ i : s, f i.1 (p.2 i)) fun p => by rw [norm_mul, norm_prod]),
        ← eqv.tsum_eq]
      exact tsum_congr fun m => (hSplit m).symm

lemma prod_tsum_eq_tsum_pi_int {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℤ → ℂ)
    (hf : ∀ i, Summable (fun n : ℤ => ‖f i n‖)) :
    Summable (fun m : ι → ℤ => ∏ i : ι, ‖f i (m i)‖) ∧ (∏ i : ι, ∑' n : ℤ, f i n) = ∑' m : ι → ℤ, ∏ i : ι, f i (m i) := by
  let U : Finset ι := Finset.univ; obtain ⟨hS, hE⟩ := summable_and_prod_tsum_finset' U f hf
  let eqv : (ι → ℤ) ≃ (U → ℤ) := ⟨fun m i => m i.1, fun m i => m ⟨i, Finset.mem_univ i⟩, fun _ => rfl, fun _ => rfl⟩
  refine ⟨by simp_rw [show ∀ m : ι → ℤ, (∏ i : ι, ‖f i (m i)‖) = ∏ i : U, ‖f i.1 (eqv m i)‖ from fun m => (Finset.prod_coe_sort U _).symm]; exact hS.comp_injective eqv.injective, ?_⟩
  rw [hE, ← eqv.tsum_eq]; exact tsum_congr fun m => Finset.prod_coe_sort U (fun i => f i (m i))

/-- Summability of the dual Boltzmann weights `exp(-‖m‖₂² / (2β))` over `BCochain ℤ L 2`. -/
lemma summable_dual_m_weight (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β) :
    Summable (fun m : BCochain ℤ L 2 => Real.exp (-((bDot ℤ m m : ℝ) / (2 * β)))) := by
  have hSum1 := summable_exp_neg_sq_div hβ
  have h := (prod_tsum_eq_tsum_pi_int (fun (_ : BoxCell L 2) (n : ℤ) => (Real.exp (-((n : ℝ) ^ 2 / (2 * β))) : ℂ))
    (fun _ => hSum1.congr fun n => by rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le])).1
  refine h.congr fun m => ?_
  rw [show (∏ p : BoxCell L 2, ‖(Real.exp (-((m p : ℝ) ^ 2 / (2 * β))) : ℂ)‖) =
      ∏ p : BoxCell L 2, Real.exp (-((m p : ℝ) ^ 2 / (2 * β))) from
    Finset.prod_congr rfl fun p _ => by rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le],
    ← Real.exp_sum]
  congr 1; unfold bDot; rw [Int.cast_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun p _ => by push_cast; ring

/-- Exact dual `m`-expansion for the Villain Wilson-loop numerator on `Λ_L`. -/
theorem boxVillainWilsonNum_eq_dual_m (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β)
    (q : ℤ) (J : BCochain ℤ L 1) :
    ∫ A : BoxConfig4D L, boxWilsonLoop L q J A * (boxVillainWeight L β A : ℂ) ∂(μBox4D L) =
      (((Real.sqrt (1 / (2 * Real.pi * β))) ^ Fintype.card (BoxCell L 2) *
        ∑' m : { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = -(q • J) },
          Real.exp (-((bDot ℤ m.1 m.1 : ℝ) / (2 * β))) : ℝ) : ℂ) := by
  have hSum1 := summable_exp_neg_sq_div hβ
  have hSumW := summable_dual_m_weight L hβ
  let w : BCochain ℤ L 2 → ℝ := fun m => Real.exp (-((bDot ℤ m m : ℝ) / (2 * β)))
  have hwProd : ∀ m : BCochain ℤ L 2, ∏ p : BoxCell L 2, Real.exp (-((m p : ℝ) ^ 2 / (2 * β))) = w m := fun m => by
    dsimp only [w]; rw [← Real.exp_sum]; congr 1; unfold bDot
    rw [Int.cast_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ => by push_cast; ring
  let g : BCochain ℤ L 2 → BoxConfig4D L → ℂ := fun m A =>
    (w m : ℂ) * (boxWilsonLoop L q J A * ∏ p : BoxCell L 2, u1Char (m p) (boxPlaqAngle L A p))
  have hPointwise : ∀ A : BoxConfig4D L,
      boxWilsonLoop L q J A * (boxVillainWeight L β A : ℂ) =
        ((Real.sqrt (1 / (2 * Real.pi * β)) : ℝ) : ℂ) ^ Fintype.card (BoxCell L 2) * ∑' m : BCochain ℤ L 2, g m A := fun A => by
    unfold boxVillainWeight; rw [Complex.ofReal_prod]
    simp_rw [villainWeightU1_poisson_expansion hβ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    rw [mul_left_comm]; congr 1
    have hSumN : ∀ p : BoxCell L 2, Summable (fun n : ℤ => ‖(Real.exp (-((n : ℝ) ^ 2 / (2 * β))) : ℂ) * u1Char n (boxPlaqAngle L A p)‖) :=
      fun p => hSum1.congr fun n => by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_u1Char, mul_one]
    rw [(prod_tsum_eq_tsum_pi_int (fun p n => (Real.exp (-((n : ℝ) ^ 2 / (2 * β))) : ℂ) * u1Char n (boxPlaqAngle L A p)) hSumN).2,
      ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    simp only [g, Finset.prod_mul_distrib, ← Complex.ofReal_prod, hwProd m]; ring
  have hMeas : ∀ m : BCochain ℤ L 2, AEStronglyMeasurable (g m) (μBox4D L) := fun m =>
    (continuous_const.mul ((continuous_boxWilsonLoop L q J).mul
      (continuous_finsetProd _ fun p _ => (continuous_u1Char (m p)).comp (continuous_boxPlaqAngle L p)))).aestronglyMeasurable
  have hNormG : ∀ m : BCochain ℤ L 2, ∀ A : BoxConfig4D L, ‖g m A‖ₑ = ENNReal.ofReal (w m) := fun m A => by
    have hR : ‖g m A‖ = w m := by
      have hwPos : 0 ≤ w m := (Real.exp_pos _).le
      simp only [g, norm_mul, Complex.norm_real, norm_boxWilsonLoop, norm_prod, norm_u1Char, Finset.prod_const_one, mul_one]
      exact Real.norm_of_nonneg hwPos
    rw [← ofReal_norm, hR]
  have hSumTop : (∑' m : BCochain ℤ L 2, ∫⁻ A : BoxConfig4D L, ‖g m A‖ₑ ∂(μBox4D L)) ≠ ⊤ := by
    simp_rw [hNormG, lintegral_const, measure_univ, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => (Real.exp_pos _).le) hSumW]
    exact ENNReal.ofReal_ne_top
  simp_rw [hPointwise]; rw [integral_const_mul, integral_tsum hMeas hSumTop]
  push_cast; congr 1
  have hIntG : ∀ m : BCochain ℤ L 2, ∫ A : BoxConfig4D L, g m A ∂(μBox4D L) =
      if bdAdj ℤ L 1 m = -(q • J) then (w m : ℂ) else 0 := fun m => by
    simp only [g, integral_const_mul, integral_boxWilson_mul_plaqChar L q J m]; split_ifs <;> simp
  simp_rw [hIntG]
  rw [show (∑' i : BCochain ℤ L 2, if bdAdj ℤ L 1 i = -(q • J) then (w i : ℂ) else 0) =
      ∑' i : BCochain ℤ L 2, Set.indicator { m : BCochain ℤ L 2 | bdAdj ℤ L 1 m = -(q • J) } (fun m => (w m : ℂ)) i from
      tsum_congr fun i => by simp [Set.indicator],
    ← tsum_subtype { m : BCochain ℤ L 2 | bdAdj ℤ L 1 m = -(q • J) } (fun m => (w m : ℂ))]
  exact tsum_congr fun a => by dsimp only [w]; rw [Complex.ofReal_exp]; push_cast; rfl

/-- Exact dual coclosed `m`-expansion for the Villain partition function `boxVillainZ L β`. -/
theorem boxVillainZ_eq_dual_m (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β) :
    boxVillainZ L β =
      (Real.sqrt (1 / (2 * Real.pi * β))) ^ Fintype.card (BoxCell L 2) *
        ∑' m : { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = 0 },
          Real.exp (-((bDot ℤ m.1 m.1 : ℝ) / (2 * β))) := by
  have h := boxVillainWilsonNum_eq_dual_m L hβ 0 0
  have hW : ∀ A : BoxConfig4D L, boxWilsonLoop L 0 0 A = 1 := fun A => by
    unfold boxWilsonLoop; exact Finset.prod_eq_one fun e _ => by rw [zero_mul, u1Char_zero_charge]
  simp only [hW, one_mul] at h
  have hLift : ((boxVillainZ L β : ℝ) : ℂ) = ∫ A : BoxConfig4D L, (boxVillainWeight L β A : ℂ) ∂(μBox4D L) :=
    integral_ofReal.symm
  rw [← hLift] at h
  exact Complex.ofReal_injective h

theorem boxVillainZ_pos (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β) : 0 < boxVillainZ L β := by
  rw [boxVillainZ_eq_dual_m L hβ]
  have hSum : Summable (fun m : { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = 0 } =>
      Real.exp (-((bDot ℤ m.1 m.1 : ℝ) / (2 * β)))) :=
    (summable_dual_m_weight L hβ).comp_injective Subtype.val_injective
  have hZero : (⟨0, map_zero _⟩ : { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = 0 }) = ⟨0, map_zero _⟩ := rfl
  have hPosSum : 0 < ∑' m : { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = 0 },
      Real.exp (-((bDot ℤ m.1 m.1 : ℝ) / (2 * β))) :=
    lt_of_lt_of_le (Real.exp_pos _) (hSum.le_tsum ⟨0, map_zero _⟩ fun _ _ => (Real.exp_pos _).le)
  exact mul_pos (pow_pos (Real.sqrt_pos.mpr (by positivity)) _) hPosSum

/-- **Exact Dual Coclosed `m`-Expansion** of `⟨W_{q, J}⟩_{Villain, Λ_L}(β)`:
real-valued ratio of dual integer 2-cochain sums `d₁* m = -q J` over `d₁* m = 0`. -/
theorem boxVillainWilsonExpect_eq_dual_m (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β)
    (q : ℤ) (J : BCochain ℤ L 1) :
    boxVillainWilsonExpect L β q J =
      (((∑' m : { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = -(q • J) },
          Real.exp (-((bDot ℤ m.1 m.1 : ℝ) / (2 * β)))) /
        (∑' m : { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = 0 },
          Real.exp (-((bDot ℤ m.1 m.1 : ℝ) / (2 * β)))) : ℝ) : ℂ) := by
  unfold boxVillainWilsonExpect
  rw [boxVillainWilsonNum_eq_dual_m L hβ q J, boxVillainZ_eq_dual_m L hβ,
    Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_div]
  have hPre : (((Real.sqrt (1 / (2 * Real.pi * β))) ^ Fintype.card (BoxCell L 2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (Real.sqrt_pos.mpr (by positivity)).ne')
  exact mul_div_mul_left _ _ hPre

theorem boxVillainWilsonExpect_re_pos (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β)
    (q : ℤ) {J : BCochain ℤ L 1} (S : BCochain ℤ L 2) (hS : bdAdj ℤ L 1 S = J) :
    0 < (boxVillainWilsonExpect L β q J).re := by
  rw [boxVillainWilsonExpect_eq_dual_m L hβ q J, Complex.ofReal_re]
  have hSumNum : Summable (fun m : { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = -(q • J) } =>
      Real.exp (-((bDot ℤ m.1 m.1 : ℝ) / (2 * β)))) :=
    (summable_dual_m_weight L hβ).comp_injective Subtype.val_injective
  have hSumDen : Summable (fun m : { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = 0 } =>
      Real.exp (-((bDot ℤ m.1 m.1 : ℝ) / (2 * β)))) :=
    (summable_dual_m_weight L hβ).comp_injective Subtype.val_injective
  have hm0 : bdAdj ℤ L 1 (-(q • S)) = -(q • J) := by rw [map_neg, map_smul, hS]
  exact div_pos
    (lt_of_lt_of_le (Real.exp_pos _) (hSumNum.le_tsum ⟨-(q • S), hm0⟩ fun _ _ => (Real.exp_pos _).le))
    (lt_of_lt_of_le (Real.exp_pos _) (hSumDen.le_tsum ⟨0, map_zero _⟩ fun _ _ => (Real.exp_pos _).le))

end DualExpansion

/-! ### 3. Rectangular `R × T` Spanning Surface & Boundary Wilson Loop on `Λ_N` -/

section RectLoop

/-- Coordinate plane direction `{0, 3}` for rectangular `R × T` Wilson loops. -/
def dir03 : Dir 2 := ⟨{0, 3}, by decide⟩

/-- Flat corner/boundary rectangular `R × T` spanning 2-cochain `Σ_{R×T}` in the `(0, 3)` plane
at transverse coordinates `x₁ = x₂ = 0` on `Λ_N`. -/
def boxRectSurface (N R T : ℕ) : BCochain ℤ (isoL N) 2 := fun p =>
  if p.1.1 = dir03 ∧ (p.1.2 0).val < R ∧ (p.1.2 1).val = 0 ∧ (p.1.2 2).val = 0 ∧ (p.1.2 3).val < T
  then 1 else 0

/-- Oriented charge-1 corner/boundary rectangular `R × T` Wilson-loop current
`J_{R×T} := d₁* Σ_{R×T}` at `x₁ = x₂ = 0` on `Λ_N`. -/
def boxRectLoopCurrent (N R T : ℕ) : BCochain ℤ (isoL N) 1 :=
  bdAdj ℤ (isoL N) 1 (boxRectSurface N R T)

theorem bdAdj_boxRectLoopCurrent (N R T : ℕ) :
    bdAdj ℤ (isoL N) 0 (boxRectLoopCurrent N R T) = 0 :=
  bdAdj_comp_bdAdj ℤ (boxRectSurface N R T)

/-- Explicit edge-by-edge evaluation of `boxRectLoopCurrent N R T` for `1 ≤ R, T < N`. -/
theorem boxRectLoopCurrent_apply (N R T : ℕ) (hR : 1 ≤ R) (hRN : R < N) (hT : 1 ≤ T) (hTN : T < N)
    (e : BoxCell (isoL N) 1) :
    boxRectLoopCurrent N R T e =
      if e.1.1 = dir1 0 then
        if (e.1.2 0).val < R ∧ (e.1.2 1).val = 0 ∧ (e.1.2 2).val = 0 ∧ (e.1.2 3).val = 0 then 1
        else if (e.1.2 0).val < R ∧ (e.1.2 1).val = 0 ∧ (e.1.2 2).val = 0 ∧ (e.1.2 3).val = T then -1 else 0
      else if e.1.1 = dir1 3 then
        if (e.1.2 0).val = R ∧ (e.1.2 1).val = 0 ∧ (e.1.2 2).val = 0 ∧ (e.1.2 3).val < T then 1
        else if (e.1.2 0).val = 0 ∧ (e.1.2 1).val = 0 ∧ (e.1.2 2).val = 0 ∧ (e.1.2 3).val < T then -1 else 0
      else 0 := by
  obtain ⟨μ, hμ⟩ := dir1Equiv.surjective e.1.1
  have hDirE : e.1.1 = dir1 μ := hμ.symm
  have hSetE : e.1.1.1 = {μ} := congrArg Subtype.val hDirE
  have hKill : ∀ ν : Fin 4, insert ν e.1.1.1 ≠ ({0, 3} : Finset (Fin 4)) →
      (if h : ν ∉ e.1.1.1 then (orientSign ν (insert ν e.1.1.1) : ℤ) *
        ((if hpos : 0 < (e.1.2 ν).val then boxRectSurface N R T (boxCofaceBack e ν h hpos) else 0) -
         (if hlt : (e.1.2 ν).val + 1 < N then boxRectSurface N R T (boxCofaceFwd e ν h hlt) else 0)) else 0) = 0 := by
    intro ν hne; by_cases hν : ν ∉ e.1.1.1
    · rw [dif_pos hν]
      have hNot03 : (⟨insert ν e.1.1.1, card_insert_of_not_mem e.1.1.2 hν⟩ : Dir 2) ≠ dir03 :=
        fun h => hne (congrArg Subtype.val h)
      have h1 : (if hpos : 0 < (e.1.2 ν).val then boxRectSurface N R T (boxCofaceBack e ν hν hpos) else 0) = 0 := by
        split_ifs; (unfold boxRectSurface; simp [boxCofaceBack, hNot03]); rfl
      have h2 : (if hlt : (e.1.2 ν).val + 1 < N then boxRectSurface N R T (boxCofaceFwd e ν hν hlt) else 0) = 0 := by
        split_ifs; (unfold boxRectSurface; simp [boxCofaceFwd, hNot03]); rfl
      rw [h1, h2, sub_self, mul_zero]
    · rw [dif_neg hν]
  unfold boxRectLoopCurrent; simp only [bdAdj, LinearMap.coe_mk, AddHom.coe_mk]
  fin_cases μ <;> dsimp only at hDirE hSetE
  · rw [if_pos (by rw [hDirE]; rfl), Finset.sum_eq_single (3 : Fin 4)]
    · have h3not : (3 : Fin 4) ∉ e.1.1.1 := by rw [hSetE]; decide
      rw [dif_pos h3not, show orientSign 3 (insert 3 e.1.1.1) = -1 by rw [hSetE]; unfold orientSign; decide]
      have hIns : (⟨insert 3 e.1.1.1, card_insert_of_not_mem e.1.1.2 h3not⟩ : Dir 2) = dir03 :=
        Subtype.ext (by change insert 3 e.1.1.1 = {0, 3}; rw [hSetE]; decide)
      have hBack : (if hpos : 0 < (e.1.2 3).val then boxRectSurface N R T (boxCofaceBack e 3 h3not hpos) else 0) =
          if (e.1.2 0).val < R ∧ (e.1.2 1).val = 0 ∧ (e.1.2 2).val = 0 ∧ 0 < (e.1.2 3).val ∧ (e.1.2 3).val ≤ T then 1 else 0 := by
        by_cases hpos : 0 < (e.1.2 3).val
        · rw [dif_pos hpos]; unfold boxRectSurface
          simp only [boxCofaceBack, hIns, boxStepBack_self, boxStepBack_ne _ _ (by decide : (0 : Fin 4) ≠ 3),
            boxStepBack_ne _ _ (by decide : (1 : Fin 4) ≠ 3), boxStepBack_ne _ _ (by decide : (2 : Fin 4) ≠ 3), true_and]
          by_cases hc : (e.1.2 0).val < R ∧ (e.1.2 1).val = 0 ∧ (e.1.2 2).val = 0 <;>
            by_cases ht : (e.1.2 3).val ≤ T <;> simp [hc, hpos, ht] <;> omega
        · rw [dif_neg hpos]; simp [hpos]
      have hFwd : (if hlt : (e.1.2 3).val + 1 < N then boxRectSurface N R T (boxCofaceFwd e 3 h3not hlt) else 0) =
          if (e.1.2 0).val < R ∧ (e.1.2 1).val = 0 ∧ (e.1.2 2).val = 0 ∧ (e.1.2 3).val < T then 1 else 0 := by
        by_cases hlt : (e.1.2 3).val + 1 < N
        · rw [dif_pos hlt]; unfold boxRectSurface; simp only [boxCofaceFwd, hIns, true_and]
        · rw [dif_neg hlt]; simp [show ¬ (e.1.2 3).val < T by omega]
      rw [hBack, hFwd]
      by_cases hc : (e.1.2 0).val < R ∧ (e.1.2 1).val = 0 ∧ (e.1.2 2).val = 0
      · rcases Nat.eq_zero_or_pos (e.1.2 3).val with hz | hp
        · simp [hc, hz, (by omega : 0 < T)]
        · rcases lt_trichotomy (e.1.2 3).val T with hlt | heq | hgt
          · simp [hc, hp, hlt, hlt.le, hp.ne', hlt.ne]
          · simp [hc, heq, (by omega : 0 < T)]; omega
          · simp [hc, show ¬ (e.1.2 3).val ≤ T by omega, show ¬ (e.1.2 3).val < T by omega,
              show (e.1.2 3).val ≠ T by omega, hp.ne']
      · split_ifs <;> simp_all
    · intro ν _ hne; exact hKill ν (by rw [hSetE]; fin_cases ν <;> first | exact absurd rfl hne | decide)
    · intro h; exact absurd (Finset.mem_univ 3) h
  · rw [if_neg (by rw [hDirE]; decide), if_neg (by rw [hDirE]; decide)]
    exact Finset.sum_eq_zero fun ν _ => hKill ν (by rw [hSetE]; fin_cases ν <;> decide)
  · rw [if_neg (by rw [hDirE]; decide), if_neg (by rw [hDirE]; decide)]
    exact Finset.sum_eq_zero fun ν _ => hKill ν (by rw [hSetE]; fin_cases ν <;> decide)
  · rw [if_neg (by rw [hDirE]; decide), if_pos (by rw [hDirE]; rfl), Finset.sum_eq_single (0 : Fin 4)]
    · have h0not : (0 : Fin 4) ∉ e.1.1.1 := by rw [hSetE]; decide
      rw [dif_pos h0not, show orientSign 0 (insert 0 e.1.1.1) = 1 by rw [hSetE]; unfold orientSign; decide, Int.cast_one, one_mul]
      have hIns : (⟨insert 0 e.1.1.1, card_insert_of_not_mem e.1.1.2 h0not⟩ : Dir 2) = dir03 :=
        Subtype.ext (by change insert 0 e.1.1.1 = {0, 3}; rw [hSetE]; decide)
      have hBack : (if hpos : 0 < (e.1.2 0).val then boxRectSurface N R T (boxCofaceBack e 0 h0not hpos) else 0) =
          if 0 < (e.1.2 0).val ∧ (e.1.2 0).val ≤ R ∧ (e.1.2 1).val = 0 ∧ (e.1.2 2).val = 0 ∧ (e.1.2 3).val < T then 1 else 0 := by
        by_cases hpos : 0 < (e.1.2 0).val
        · rw [dif_pos hpos]; unfold boxRectSurface
          simp only [boxCofaceBack, hIns, boxStepBack_self, boxStepBack_ne _ _ (by decide : (1 : Fin 4) ≠ 0),
            boxStepBack_ne _ _ (by decide : (2 : Fin 4) ≠ 0), boxStepBack_ne _ _ (by decide : (3 : Fin 4) ≠ 0), true_and]
          by_cases hc : (e.1.2 1).val = 0 ∧ (e.1.2 2).val = 0 ∧ (e.1.2 3).val < T <;>
            by_cases hr : (e.1.2 0).val ≤ R <;> simp [hc, hpos, hr] <;> omega
        · rw [dif_neg hpos]; simp [hpos]
      have hFwd : (if hlt : (e.1.2 0).val + 1 < N then boxRectSurface N R T (boxCofaceFwd e 0 h0not hlt) else 0) =
          if (e.1.2 0).val < R ∧ (e.1.2 1).val = 0 ∧ (e.1.2 2).val = 0 ∧ (e.1.2 3).val < T then 1 else 0 := by
        by_cases hlt : (e.1.2 0).val + 1 < N
        · rw [dif_pos hlt]; unfold boxRectSurface; simp only [boxCofaceFwd, hIns, true_and]
        · rw [dif_neg hlt]; simp [show ¬ (e.1.2 0).val < R by omega]
      rw [hBack, hFwd]
      by_cases hc : (e.1.2 1).val = 0 ∧ (e.1.2 2).val = 0 ∧ (e.1.2 3).val < T
      · rcases Nat.eq_zero_or_pos (e.1.2 0).val with hz | hp
        · simp [hc, hz, (by omega : 0 < R)]; omega
        · rcases lt_trichotomy (e.1.2 0).val R with hlt | heq | hgt
          · simp [hc, hp, hlt, hlt.le, hp.ne', hlt.ne]
          · simp [hc, heq]; omega
          · simp [hc, show ¬ (e.1.2 0).val ≤ R by omega, show ¬ (e.1.2 0).val < R by omega,
              show (e.1.2 0).val ≠ R by omega, hp.ne']
      · simp only [hc, and_false, ↓reduceIte, sub_self]
    · intro ν _ hne; exact hKill ν (by rw [hSetE]; fin_cases ν <;> first | exact absurd rfl hne | decide)
    · intro h; exact absurd (Finset.mem_univ 0) h

end RectLoop

end
end SymmetryPhysics.LatticeGauge.U1Coulomb
