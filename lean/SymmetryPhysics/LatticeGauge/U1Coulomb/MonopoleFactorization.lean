/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1Coulomb.Box4DTiling

/-!
# Exact Tree-Gauge Spin-Wave × Monopole Factorization on the Free-Boundary Box `Λ_L`

Proves the exact Banks–Myerson–Kogut / Peskin / Fröhlich–Spencer spin-wave + integer magnetic
monopole factorization for 4D compact `U(1)` Villain lattice gauge theory on the contractible
free-boundary cubical box `Λ_L = ∏_{μ=0}^3 {0, ..., L_μ - 1}` (`H²(Λ_L; ℤ) = H³(Λ_L; ℤ) = 0`):

`boxVillainWilsonExpect L β q (bdAdj ℤ L 1 S) =`
`  (Real.exp (-((q : ℝ)^2 / (2 * β)) * bDot ℝ B_J B_J) * monopoleExpect L β q S : ℂ)`

via tree-gauge fixing (`integral_boxConfig_eq_free`), the exact discrete Poincaré bijection
`box2DecompEquiv ℤ L`, `2π`-shift tiling (`integral_pi_u1_tsum_eq_volume`), and exact orthogonal
Hodge splitting of `2π H₂(ρ)` into `im(d₁) ⊕ im(d₁)⊥`.
-/

namespace SymmetryPhysics.LatticeGauge.U1Coulomb

open scoped Real ENNReal BigOperators
open MeasureTheory SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain

noncomputable section

private lemma free1MeasEquiv_apply (L : Fin 4 → ℕ)
    (x : { e : BoxCell L 1 // ¬ isTreeEdge e } → ℝ) (e : BoxCell L 1) :
    (free1MeasEquiv L x).1.ofLp e = if h : isTreeEdge e then 0 else x ⟨e, h⟩ := rfl

/-- **Exact Tree-Gauge Spin-Wave × Monopole Factorization on the Free-Boundary Box `Λ_L`:**
For every `β > 0`, integer charge `q : ℤ`, and integer spanning surface `S ∈ ℤ^{C²(Λ_L)}`,
`boxVillainWilsonExpect L β q (bdAdj ℤ L 1 S) = (Real.exp (-((q : ℝ)^2 / (2 * β)) * ‖B_J‖₂²) * monopoleExpect L β q S : ℂ)`. -/
theorem boxVillainWilsonExpect_eq_spinWave_mul_monopole (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)]
    {β : ℝ} (hβ : 0 < β) (q : ℤ) (S : BCochain ℤ L 2) :
    boxVillainWilsonExpect L β q (bdAdj ℤ L 1 S) =
      (Real.exp (-((q : ℝ) ^ 2 / (2 * β)) *
        bDot ℝ (spinWaveField2 L (fun p => (S p : ℝ))) (spinWaveField2 L (fun p => (S p : ℝ)))) *
        monopoleExpect L β q S : ℂ) := by
  let J := bdAdj ℤ L 1 S
  let μFree := μBoxFree4D L
  let Efree := { e : BoxCell L 1 // ¬ isTreeEdge e }
  let K3 := { ρ : BCochain ℤ L 3 // bd ℤ L 3 ρ = 0 }
  let gaussInt (c : ℤ) : ℂ :=
    ∫ u : Free1 L, Complex.exp ((-(β / 2) * inner ℝ u (freeOp1 L u) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (c : ℂ) * (bDot ℝ u.1.ofLp (fun e => (J e : ℝ)) : ℂ))
  let monSum (c : ℤ) : ℂ :=
    ∑' ρ : K3, (Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ (intToW3 ρ) (monopolePhaseVec L c S) : ℂ))
  have hFactor : ∀ c : ℤ,
      (∫ A : BoxFreeConfig4D L, boxWilsonLoop L c J (extendTreeZero A) *
          (boxVillainWeight L β (extendTreeZero A) : ℂ) ∂μFree) =
      ((1 / (2 * Real.pi)) ^ Fintype.card Efree : ℝ) • (monSum c * gaussInt c) := fun c => by
    let liftA (A : BoxFreeConfig4D L) : Efree → ℝ := fun e => (AddCircle.equivIco (2 * Real.pi) 0 (A e) : ℝ)
    let F_ρ (ρ : K3) (x : Efree → ℝ) : ℂ :=
      let u := free1MeasEquiv L x
      let nρ : BCochain ℝ L 2 := fun p => (poincareH ℤ L 2 ρ.1 p : ℝ)
      (Real.exp (-(β / 2) * bDot ℝ (bd ℝ L 1 u.1.ofLp - (2 * Real.pi) • nρ) (bd ℝ L 1 u.1.ofLp - (2 * Real.pi) • nρ)) : ℂ) *
        Complex.exp (Complex.I * (c : ℂ) * (bDot ℝ u.1.ofLp (fun e => (J e : ℝ)) : ℂ))
    have hFρ_eq : ∀ (ρ : K3) (x : Efree → ℝ),
        let nρ : BCochain ℝ L 2 := fun p => (poincareH ℤ L 2 ρ.1 p : ℝ)
        let yρ : BCochain ℝ L 2 := bdAdj ℝ L 2 (op3Inv L (intToW3 ρ)).1.ofLp
        let Aρ : Free1 L := ⟨WithLp.toLp 2 (poincareH ℝ L 1 (nρ - yρ)), fun e he => poincareH_one_eq_zero_on_tree ℝ L _ he⟩
        let w : Free1 L := free1MeasEquiv L x - (2 * Real.pi) • Aρ
        F_ρ ρ x = (Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ (intToW3 ρ) (monopolePhaseVec L c S) : ℂ)) *
          (Complex.exp ((-(β / 2) * inner ℝ w (freeOp1 L w) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (c : ℂ) * (bDot ℝ w.1.ofLp (fun e => (J e : ℝ)) : ℂ))) := fun ρ x => by
      dsimp only [F_ρ]
      let nρ : BCochain ℝ L 2 := fun p => (poincareH ℤ L 2 ρ.1 p : ℝ)
      let yρ : BCochain ℝ L 2 := bdAdj ℝ L 2 (op3Inv L (intToW3 ρ)).1.ofLp
      let Aρ : Free1 L := ⟨WithLp.toLp 2 (poincareH ℝ L 1 (nρ - yρ)), fun e he => poincareH_one_eq_zero_on_tree ℝ L _ he⟩
      let u : Free1 L := free1MeasEquiv L x
      let w : Free1 L := u - (2 * Real.pi) • Aρ
      have hdn : bd ℝ L 2 nρ = (intToW3 ρ).1.ofLp := by
        have h1 := bd_poincareH_of_closed ℤ L ρ.2
        ext cell; have h := congrFun h1 cell; simp only [bd, LinearMap.coe_mk, AddHom.coe_mk, nρ, intToW3] at h ⊢
        have hCast : (∑ μ : Fin 4, if hμ : μ ∈ cell.1.1.1 then (orientSign μ cell.1.1.1 : ℝ) *
            ((poincareH ℤ L 2 ρ.1 (boxFacePlus cell μ hμ) : ℝ) - (poincareH ℤ L 2 ρ.1 (boxFaceMinus cell μ hμ) : ℝ)) else 0) =
            ((∑ μ : Fin 4, if hμ : μ ∈ cell.1.1.1 then orientSign μ cell.1.1.1 *
              (poincareH ℤ L 2 ρ.1 (boxFacePlus cell μ hμ) - poincareH ℤ L 2 ρ.1 (boxFaceMinus cell μ hμ)) else 0 : ℤ) : ℝ) := by
          rw [Int.cast_sum]; refine Finset.sum_congr rfl fun μ _ => ?_; split_ifs <;> push_cast <;> ring
        exact hCast.trans (congrArg (Int.cast : ℤ → ℝ) h)
      have hdy : bd ℝ L 2 yρ = (intToW3 ρ).1.ofLp :=
        congrArg (fun X : W3 L => X.1.ofLp) (symmPosDefInv_apply_left (op3_isSymmetric L) (fun _ h => op3_posDef L h) (intToW3 ρ))
      have hdA : bd ℝ L 1 Aρ.1.ofLp = nρ - yρ := bd_poincareH_of_closed ℝ L (by rw [map_sub, hdn, hdy, sub_self])
      have hShift : bd ℝ L 1 u.1.ofLp - (2 * Real.pi) • nρ = bd ℝ L 1 w.1.ofLp - (2 * Real.pi) • yρ := by
        have huw : u.1.ofLp = w.1.ofLp + (2 * Real.pi) • Aρ.1.ofLp := by ext e; simp [w]
        rw [huw, map_add, map_smul, hdA]; ext p; simp; ring
      have hOrth : bDot ℝ (bd ℝ L 1 w.1.ofLp) yρ = 0 := by
        rw [bDot_bd_eq_bdAdj]; dsimp only [yρ]; rw [bdAdj_comp_bdAdj]; unfold bDot; simp
      have hNormSq : bDot ℝ (bd ℝ L 1 u.1.ofLp - (2 * Real.pi) • nρ) (bd ℝ L 1 u.1.ofLp - (2 * Real.pi) • nρ) =
          inner ℝ w (freeOp1 L w) + 4 * Real.pi ^ 2 * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ)) := by
        rw [hShift, inner_freeOp1_eq_bDot_bd]
        have hyDot : bDot ℝ yρ yρ = inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ)) := by
          rw [← op3Inv_isSymmetric L, inner_w3_eq_bDot, bDot_comm, show (intToW3 ρ).1.ofLp = bd ℝ L 2 yρ from hdy.symm]
          exact (bDot_bd_eq_bdAdj ℝ yρ (op3Inv L (intToW3 ρ)).1.ofLp).symm.trans (bDot_comm _ _ _)
        rw [← hyDot]; unfold bDot
        have hExp : ∀ p, (bd ℝ L 1 w.1.ofLp p - 2 * Real.pi * yρ p) * (bd ℝ L 1 w.1.ofLp p - 2 * Real.pi * yρ p) =
            bd ℝ L 1 w.1.ofLp p * bd ℝ L 1 w.1.ofLp p - 4 * Real.pi * (bd ℝ L 1 w.1.ofLp p * yρ p) +
              4 * Real.pi ^ 2 * (yρ p * yρ p) := fun _ => by ring
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hExp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum]
        have hO : ∑ p, bd ℝ L 1 w.1.ofLp p * yρ p = 0 := hOrth
        rw [hO]; ring
      have hPhase : Complex.exp (Complex.I * (c : ℂ) * (bDot ℝ u.1.ofLp (fun e => (J e : ℝ)) : ℂ)) =
          Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ (intToW3 ρ) (monopolePhaseVec L c S) : ℂ)) *
          Complex.exp (Complex.I * (c : ℂ) * (bDot ℝ w.1.ofLp (fun e => (J e : ℝ)) : ℂ)) := by
        have hJcast : (fun e => (J e : ℝ)) = bdAdj ℝ L 1 (fun p => (S p : ℝ)) := by
          ext e; simp only [J, bdAdj, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_sum]
          refine Finset.sum_congr rfl fun ν _ => ?_; split_ifs <;> push_cast <;> ring
        have hDotU : bDot ℝ u.1.ofLp (fun e => (J e : ℝ)) =
            bDot ℝ w.1.ofLp (fun e => (J e : ℝ)) + 2 * Real.pi * (bDot ℤ (poincareH ℤ L 2 ρ.1) S : ℝ) -
              2 * Real.pi * bDot ℝ yρ (fun p => (S p : ℝ)) := by
          have huw : u.1.ofLp = w.1.ofLp + (2 * Real.pi) • Aρ.1.ofLp := by ext e; simp [w]
          rw [huw, bDot_add_left, bDot_smul_left]
          have hA : bDot ℝ Aρ.1.ofLp (fun e => (J e : ℝ)) = bDot ℝ (bd ℝ L 1 Aρ.1.ofLp) (fun p => (S p : ℝ)) := by
            rw [hJcast, ← bDot_bd_eq_bdAdj]
          rw [hA, hdA]
          have hSub : bDot ℝ (nρ - yρ) (fun p => (S p : ℝ)) = (bDot ℤ (poincareH ℤ L 2 ρ.1) S : ℝ) - bDot ℝ yρ (fun p => (S p : ℝ)) := by
            unfold bDot; simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Int.cast_sum, Int.cast_mul, nρ]
          rw [hSub]; ring
        have hyS : (c : ℝ) * bDot ℝ yρ (fun p => (S p : ℝ)) = inner ℝ (intToW3 ρ) (monopolePhaseVec L c S) := by
          let dS : W3 L := ⟨WithLp.toLp 2 (bd ℝ L 2 (fun p => (S p : ℝ))), bd_comp_bd ℝ L 2 _⟩
          change (c : ℝ) * bDot ℝ yρ (fun p => (S p : ℝ)) = inner ℝ (intToW3 ρ) ((c : ℝ) • op3Inv L dS)
          rw [real_inner_smul_right (intToW3 ρ) (op3Inv L dS) (c : ℝ), ← op3Inv_isSymmetric L, inner_w3_eq_bDot]
          exact congrArg ((c : ℝ) * ·) (((bDot_comm ℝ yρ (fun p => (S p : ℝ))).trans
            (bDot_bd_eq_bdAdj ℝ (fun p => (S p : ℝ)) (op3Inv L (intToW3 ρ)).1.ofLp).symm).trans (bDot_comm _ _ _))
        rw [hDotU, ← Complex.exp_add]; push_cast
        have hInt2pi : Complex.exp (Complex.I * (c : ℂ) * (2 * ↑Real.pi * ((bDot ℤ (poincareH ℤ L 2 ρ.1) S : ℤ) : ℂ))) = 1 := by
          rw [show Complex.I * (c : ℂ) * (2 * ↑Real.pi * ((bDot ℤ (poincareH ℤ L 2 ρ.1) S : ℤ) : ℂ)) =
              (((c * bDot ℤ (poincareH ℤ L 2 ρ.1) S : ℤ) : ℂ)) * (2 * ↑Real.pi * Complex.I) by push_cast; ring]
          exact Complex.exp_int_mul_two_pi_mul_I _
        rw [show Complex.I * (c : ℂ) * ((bDot ℝ w.1.ofLp (fun e => (J e : ℝ)) : ℂ) +
              2 * ↑Real.pi * ((bDot ℤ (poincareH ℤ L 2 ρ.1) S : ℤ) : ℂ) -
              2 * ↑Real.pi * (bDot ℝ yρ (fun p => (S p : ℝ)) : ℂ)) =
            Complex.I * (c : ℂ) * (2 * ↑Real.pi * ((bDot ℤ (poincareH ℤ L 2 ρ.1) S : ℤ) : ℂ)) +
            (-2 * ↑Real.pi * Complex.I * (inner ℝ (intToW3 ρ) (monopolePhaseVec L c S) : ℂ) +
              Complex.I * (c : ℂ) * (bDot ℝ w.1.ofLp (fun e => (J e : ℝ)) : ℂ)) by
          rw [← hyS]; push_cast; ring, Complex.exp_add, hInt2pi, one_mul]
      rw [hNormSq, hPhase, show -(β / 2) * (inner ℝ w (freeOp1 L w) + 4 * Real.pi ^ 2 * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) =
          (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) + (-(β / 2) * inner ℝ w (freeOp1 L w)) by ring,
        Real.exp_add, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_exp]
      ring
    have hFρ_int : ∀ ρ : K3, Integrable (F_ρ ρ) volume ∧
        (∫ x : Efree → ℝ, F_ρ ρ x) =
          (Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ (intToW3 ρ) (monopolePhaseVec L c S) : ℂ)) * gaussInt c := fun ρ => by
      let nρ : BCochain ℝ L 2 := fun p => (poincareH ℤ L 2 ρ.1 p : ℝ)
      let yρ : BCochain ℝ L 2 := bdAdj ℝ L 2 (op3Inv L (intToW3 ρ)).1.ofLp
      let Aρ : Free1 L := ⟨WithLp.toLp 2 (poincareH ℝ L 1 (nρ - yρ)), fun e he => poincareH_one_eq_zero_on_tree ℝ L _ he⟩
      let eqv := (free1MeasEquiv L).trans (MeasurableEquiv.subRight ((2 * Real.pi) • Aρ))
      have hMP : MeasurePreserving eqv volume volume :=
        (measurePreserving_sub_right volume ((2 * Real.pi) • Aρ)).comp (measurePreserving_free1MeasEquiv L)
      let G : Free1 L → ℂ := fun w =>
        Complex.exp ((-(β / 2) * inner ℝ w (freeOp1 L w) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (c : ℂ) * (bDot ℝ w.1.ofLp (fun e => (J e : ℝ)) : ℂ))
      have hGInt : Integrable G volume := by
        refine (integrable_free1_gaussian L hβ).1.mono ?_ (Filter.Eventually.of_forall fun w => ?_)
        · exact (Continuous.aestronglyMeasurable (by
            refine Continuous.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.comp ?_))
              (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp ?_)))
            · exact continuous_const.mul (continuous_id.inner ((freeOp1 L).continuous_of_finiteDimensional))
            · exact continuous_finsetSum _ fun e _ => (((EuclideanSpace.proj e).continuous.comp continuous_subtype_val).mul continuous_const)))
        · simp only [G, norm_mul, Complex.norm_exp_ofReal, Real.norm_of_nonneg (Real.exp_pos _).le]
          rw [show Complex.I * (c : ℂ) * (bDot ℝ w.1.ofLp (fun e => (J e : ℝ)) : ℂ) =
              (((c : ℝ) * bDot ℝ w.1.ofLp (fun e => (J e : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]
      let coeff : ℂ := (Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ (intToW3 ρ) (monopolePhaseVec L c S) : ℂ))
      have hFeq : F_ρ ρ = fun x => coeff * G (eqv x) := funext fun x => hFρ_eq ρ x
      rw [hFeq]
      refine ⟨((hMP.integrable_comp_emb eqv.measurableEmbedding).mpr hGInt).const_mul coeff, ?_⟩
      rw [integral_const_mul, hMP.integral_comp']
    have hPt : ∀ A : BoxFreeConfig4D L,
        boxWilsonLoop L c J (extendTreeZero A) * (boxVillainWeight L β (extendTreeZero A) : ℂ) =
        ∑' ρ : K3, ∑' g : Efree → ℤ, F_ρ ρ (fun e => liftA A e + 2 * Real.pi * (g e : ℝ)) := fun A => by
      let a : BCochain ℝ L 1 := (free1MeasEquiv L (liftA A)).1.ofLp
      have hPlaq : ∀ p : BoxCell L 2, boxPlaqAngle L (extendTreeZero A) p = ((bd ℝ L 1 a p : ℝ) : U1) := fun p => by
        unfold boxPlaqAngle bd; simp only [LinearMap.coe_mk, AddHom.coe_mk]
        rw [QuotientAddGroup.mk_sum]; refine Finset.sum_congr rfl fun μ _ => ?_
        by_cases hμ : μ ∈ p.1.1.1
        · rw [dif_pos hμ, dif_pos hμ]
          have hEdge : ∀ e : BoxCell L 1, extendTreeZero A e = ((a e : ℝ) : U1) := fun e => by
            dsimp only [extendTreeZero, a, liftA]; rw [free1MeasEquiv_apply]
            by_cases he : isTreeEdge e
            · simp [he]
            · simp only [he, ↓reduceDIte]
              exact ((AddCircle.equivIco (2 * Real.pi) 0).symm_apply_apply (A ⟨e, he⟩)).symm
          rw [hEdge, hEdge, ← QuotientAddGroup.mk_sub, ← QuotientAddGroup.mk_zsmul]
          congr 1; rw [zsmul_eq_mul]
        · rw [dif_neg hμ, dif_neg hμ]; rfl
      have hW : boxWilsonLoop L c J (extendTreeZero A) =
          Complex.exp (Complex.I * (c : ℂ) * (bDot ℝ a (fun e => (J e : ℝ)) : ℂ)) := by
        have hEachE : ∀ e : BoxCell L 1, u1Char (c * J e) (extendTreeZero A e) =
            Complex.exp (Complex.I * (c : ℂ) * ((a e * (J e : ℝ) : ℝ) : ℂ)) := fun e => by
          dsimp only [extendTreeZero, a]
          by_cases he : isTreeEdge e
          · simp [he, free1MeasEquiv_apply, u1Char]
          · rw [dif_neg he, free1MeasEquiv_apply, dif_neg he]
            dsimp only [liftA]
            have hCoe : A ⟨e, he⟩ = (((AddCircle.equivIco (2 * Real.pi) 0 (A ⟨e, he⟩) : ℝ) : U1)) :=
              ((AddCircle.equivIco (2 * Real.pi) 0).symm_apply_apply (A ⟨e, he⟩)).symm
            conv_lhs => rw [hCoe]
            rw [u1Char_coe]; congr 1; push_cast; ring
        unfold boxWilsonLoop; simp_rw [hEachE]; rw [← Complex.exp_sum]; congr 1
        unfold bDot; rw [Complex.ofReal_sum, Finset.mul_sum]
      have hV : (boxVillainWeight L β (extendTreeZero A) : ℂ) =
          ∑' n : BCochain ℤ L 2, (Real.exp (-(β / 2) * bDot ℝ (bd ℝ L 1 a - (2 * Real.pi) • fun p => (n p : ℝ))
            (bd ℝ L 1 a - (2 * Real.pi) • fun p => (n p : ℝ))) : ℂ) := by
        unfold boxVillainWeight
        have hEach : ∀ p : BoxCell L 2, (villainWeightU1 β (boxPlaqAngle L (extendTreeZero A) p) : ℂ) =
            ∑' n : ℤ, (Real.exp (-(β / 2) * (bd ℝ L 1 a p - 2 * Real.pi * (n : ℝ)) ^ 2) : ℂ) := fun p => by
          rw [hPlaq p, villainWeightU1_coe, villainWeight, Complex.ofReal_tsum]
        rw [Complex.ofReal_prod]; simp_rw [hEach]
        rw [(prod_tsum_eq_tsum_pi_int (fun p n => (Real.exp (-(β / 2) * (bd ℝ L 1 a p - 2 * Real.pi * (n : ℝ)) ^ 2) : ℂ))
          (fun p => (summable_villainWeight hβ (bd ℝ L 1 a p)).congr fun n => by
            rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le])).2]
        refine tsum_congr fun n => ?_
        rw [← Complex.ofReal_prod, ← Real.exp_sum]; congr 2
        unfold bDot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hW, hV, ← tsum_mul_left]
      let gEquiv : (Efree → ℤ) ≃ { g : BCochain ℤ L 1 // ∀ e, isTreeEdge e → g e = 0 } :=
        { toFun := fun g => ⟨fun e => if h : isTreeEdge e then 0 else -g ⟨e, h⟩, fun e he => by simp [he]⟩
          invFun := fun g e => -g.1 e.1
          left_inv := fun g => funext fun ⟨e, he⟩ => by simp [he]
          right_inv := fun g => Subtype.ext (funext fun e => by by_cases he : isTreeEdge e; (simp [he, g.2 e he]); simp [he]) }
      let eqN : K3 × (Efree → ℤ) ≃ BCochain ℤ L 2 :=
        (Equiv.prodCongr (Equiv.refl K3) gEquiv).trans (box2DecompEquiv ℤ L)
      have hTermEq : ∀ p : K3 × (Efree → ℤ),
          Complex.exp (Complex.I * (c : ℂ) * (bDot ℝ a (fun e => (J e : ℝ)) : ℂ)) *
            (Real.exp (-(β / 2) * bDot ℝ (bd ℝ L 1 a - (2 * Real.pi) • fun q => (eqN p q : ℝ))
              (bd ℝ L 1 a - (2 * Real.pi) • fun q => (eqN p q : ℝ))) : ℂ) =
          F_ρ p.1 (fun e => liftA A e + 2 * Real.pi * (p.2 e : ℝ)) := fun ⟨ρ, g⟩ => by
        rw [mul_comm]; dsimp only [F_ρ]
        let gExt : BCochain ℤ L 1 := fun e => if h : isTreeEdge e then 0 else g ⟨e, h⟩
        have huEq : (free1MeasEquiv L (fun e => liftA A e + 2 * Real.pi * (g e : ℝ))).1.ofLp =
            a + (2 * Real.pi) • fun e => (gExt e : ℝ) := by
          ext e; dsimp only [a, gExt]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, free1MeasEquiv_apply]
          by_cases he : isTreeEdge e <;> simp [he]
        have hEqN : (fun q => (eqN (ρ, g) q : ℝ)) =
            (fun q => (poincareH ℤ L 2 ρ.1 q : ℝ)) - bd ℝ L 1 (fun e => (gExt e : ℝ)) := by
          ext q
          change ((poincareH ℤ L 2 ρ.1 q + bd ℤ L 1 (fun e => if h : isTreeEdge e then 0 else -g ⟨e, h⟩) q : ℤ) : ℝ) =
            (poincareH ℤ L 2 ρ.1 q : ℝ) - bd ℝ L 1 (fun e => (gExt e : ℝ)) q
          simp only [bd, LinearMap.coe_mk, AddHom.coe_mk, gExt, Int.cast_add, Int.cast_sum, sub_eq_add_neg,
            ← Finset.sum_neg_distrib]
          congr 1; refine Finset.sum_congr rfl fun μ _ => ?_; split_ifs <;> push_cast <;> ring
        have hDiff : bd ℝ L 1 (free1MeasEquiv L (fun e => liftA A e + 2 * Real.pi * (g e : ℝ))).1.ofLp -
            (2 * Real.pi) • (fun q => (poincareH ℤ L 2 ρ.1 q : ℝ)) =
            bd ℝ L 1 a - (2 * Real.pi) • (fun q => (eqN (ρ, g) q : ℝ)) := by
          rw [huEq, hEqN, map_add, map_smul]; ext q; simp; ring
        have hWShift : Complex.exp (Complex.I * (c : ℂ) * (bDot ℝ (free1MeasEquiv L (fun e => liftA A e + 2 * Real.pi * (g e : ℝ))).1.ofLp (fun e => (J e : ℝ)) : ℂ)) =
            Complex.exp (Complex.I * (c : ℂ) * (bDot ℝ a (fun e => (J e : ℝ)) : ℂ)) := by
          rw [huEq, bDot_add_left, bDot_smul_left]
          have hDotG : bDot ℝ (fun e => (gExt e : ℝ)) (fun e => (J e : ℝ)) = (bDot ℤ gExt J : ℝ) := by
            unfold bDot; push_cast; rfl
          rw [hDotG]; push_cast
          rw [show Complex.I * (c : ℂ) * ((bDot ℝ a (fun e => (J e : ℝ)) : ℂ) + 2 * ↑Real.pi * ((bDot ℤ gExt J : ℤ) : ℂ)) =
              Complex.I * (c : ℂ) * (bDot ℝ a (fun e => (J e : ℝ)) : ℂ) +
              (((c * bDot ℤ gExt J : ℤ) : ℂ)) * (2 * ↑Real.pi * Complex.I) by push_cast; ring,
            Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        rw [hDiff, hWShift]
      have hSumAllN : Summable (fun n : BCochain ℤ L 2 =>
          Complex.exp (Complex.I * (c : ℂ) * (bDot ℝ a (fun e => (J e : ℝ)) : ℂ)) *
            (Real.exp (-(β / 2) * bDot ℝ (bd ℝ L 1 a - (2 * Real.pi) • fun q => (n q : ℝ))
              (bd ℝ L 1 a - (2 * Real.pi) • fun q => (n q : ℝ))) : ℂ)) := by
        refine Summable.mul_left _ ?_
        have h := (prod_tsum_eq_tsum_pi_int (fun p n => (Real.exp (-(β / 2) * (bd ℝ L 1 a p - 2 * Real.pi * (n : ℝ)) ^ 2) : ℂ))
          (fun p => (summable_villainWeight hβ (bd ℝ L 1 a p)).congr fun n => by
            rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le])).1
        refine Summable.of_norm (h.congr fun n => ?_)
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          show (∏ p : BoxCell L 2, ‖(Real.exp (-(β / 2) * (bd ℝ L 1 a p - 2 * Real.pi * (n p : ℝ)) ^ 2) : ℂ)‖) =
            ∏ p : BoxCell L 2, Real.exp (-(β / 2) * (bd ℝ L 1 a p - 2 * Real.pi * (n p : ℝ)) ^ 2) from
            Finset.prod_congr rfl fun p _ => by rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le], ← Real.exp_sum]
        congr 1; unfold bDot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hSumProd : Summable (fun p : K3 × (Efree → ℤ) => F_ρ p.1 (fun e => liftA A e + 2 * Real.pi * (p.2 e : ℝ))) :=
        (hSumAllN.comp_injective eqN.injective).congr hTermEq
      rw [← eqN.tsum_eq]; simp_rw [hTermEq]
      exact hSumProd.tsum_prod' fun ρ => hSumProd.comp_injective
        (show Function.Injective (fun g : Efree → ℤ => (ρ, g)) from fun _ _ h => (Prod.mk.inj h).2)
    simp_rw [hPt]
    have hContF : ∀ ρ : K3, Continuous (F_ρ ρ) := fun ρ => by
      have hU : Continuous (fun x : Efree → ℝ => free1MeasEquiv L x) :=
        (free1LinearIsometry L).continuous.comp (EuclideanSpace.equiv Efree ℝ).symm.continuous
      let nρ : BCochain ℝ L 2 := fun p => (poincareH ℤ L 2 ρ.1 p : ℝ)
      let yρ : BCochain ℝ L 2 := bdAdj ℝ L 2 (op3Inv L (intToW3 ρ)).1.ofLp
      let Aρ : Free1 L := ⟨WithLp.toLp 2 (poincareH ℝ L 1 (nρ - yρ)), fun e he => poincareH_one_eq_zero_on_tree ℝ L _ he⟩
      have hEq : F_ρ ρ = fun x =>
          (Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ (intToW3 ρ) (monopolePhaseVec L c S) : ℂ)) *
            (Complex.exp ((-(β / 2) * inner ℝ (free1MeasEquiv L x - (2 * Real.pi) • Aρ)
                (freeOp1 L (free1MeasEquiv L x - (2 * Real.pi) • Aρ)) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (c : ℂ) * (bDot ℝ (free1MeasEquiv L x - (2 * Real.pi) • Aρ).1.ofLp (fun e => (J e : ℝ)) : ℂ))) :=
        funext fun x => hFρ_eq ρ x
      rw [hEq]
      have hW : Continuous (fun x : Efree → ℝ => free1MeasEquiv L x - (2 * Real.pi) • Aρ) := hU.sub continuous_const
      refine continuous_const.mul (Continuous.mul
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.comp
          (continuous_const.mul (hW.inner ((freeOp1 L).continuous_of_finiteDimensional.comp hW)))))
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_finsetSum _ fun e _ => (((EuclideanSpace.proj e).continuous.comp (continuous_subtype_val.comp hW)).mul continuous_const))))))
    have hSwap : (∫ A : BoxFreeConfig4D L, (∑' ρ : K3, ∑' g : Efree → ℤ, F_ρ ρ (fun e => liftA A e + 2 * Real.pi * (g e : ℝ))) ∂μFree) =
        ∑' ρ : K3, ∫ A : BoxFreeConfig4D L, (∑' g : Efree → ℤ, F_ρ ρ (fun e => liftA A e + 2 * Real.pi * (g e : ℝ))) ∂μFree := by
      have hLiftMeas : Measurable liftA :=
        measurable_pi_lambda _ fun e => (measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * Real.pi) 0).measurable).comp (measurable_pi_apply e)
      have hSummableG : ∀ (ρ : K3) (A : BoxFreeConfig4D L),
          Summable (fun g : Efree → ℤ => ‖F_ρ ρ (fun e => liftA A e + 2 * Real.pi * (g e : ℝ))‖) := fun ρ A => by
        let a : BCochain ℝ L 1 := (free1MeasEquiv L (liftA A)).1.ofLp
        have hS1 := (prod_tsum_eq_tsum_pi_int (fun p n => (Real.exp (-(β / 2) * (bd ℝ L 1 a p - 2 * Real.pi * (n : ℝ)) ^ 2) : ℂ))
          (fun p => (summable_villainWeight hβ (bd ℝ L 1 a p)).congr fun n => by
            rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le])).1
        let injG : (Efree → ℤ) → BCochain ℤ L 2 := fun g =>
          poincareH ℤ L 2 ρ.1 + bd ℤ L 1 (fun e => if h : isTreeEdge e then 0 else -g ⟨e, h⟩)
        have hInjG : Function.Injective injG := fun g₁ g₂ hEq => by
          have h1 := (box2DecompEquiv ℤ L).injective (a₁ := (ρ, ⟨fun e => if h : isTreeEdge e then 0 else -g₁ ⟨e, h⟩, fun e he => by simp [he]⟩))
            (a₂ := (ρ, ⟨fun e => if h : isTreeEdge e then 0 else -g₂ ⟨e, h⟩, fun e he => by simp [he]⟩)) hEq
          funext ⟨e, he⟩; have h2 := congrFun (congrArg Subtype.val (Prod.mk.inj h1).2) e; simp [he] at h2; exact h2
        refine (hS1.comp_injective hInjG).congr fun g => ?_
        dsimp only [Function.comp_apply]
        have hNormF : ‖F_ρ ρ (fun e => liftA A e + 2 * Real.pi * (g e : ℝ))‖ =
            Real.exp (-(β / 2) * bDot ℝ (bd ℝ L 1 a - (2 * Real.pi) • fun q => (injG g q : ℝ))
              (bd ℝ L 1 a - (2 * Real.pi) • fun q => (injG g q : ℝ))) := by
          dsimp only [F_ρ]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          rw [show Complex.I * (c : ℂ) * (bDot ℝ (free1MeasEquiv L (fun e => liftA A e + 2 * Real.pi * (g e : ℝ))).1.ofLp (fun e => (J e : ℝ)) : ℂ) =
              (((c : ℝ) * bDot ℝ (free1MeasEquiv L (fun e => liftA A e + 2 * Real.pi * (g e : ℝ))).1.ofLp (fun e => (J e : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, mul_one]; congr 2
          have huEq : (free1MeasEquiv L (fun e => liftA A e + 2 * Real.pi * (g e : ℝ))).1.ofLp =
              a + (2 * Real.pi) • fun e => ((if h : isTreeEdge e then 0 else g ⟨e, h⟩ : ℤ) : ℝ) := by
            ext e; dsimp only [a]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, free1MeasEquiv_apply]
            by_cases he : isTreeEdge e <;> simp [he]
          have hEqN : (fun q => (injG g q : ℝ)) =
              (fun q => (poincareH ℤ L 2 ρ.1 q : ℝ)) - bd ℝ L 1 (fun e => ((if h : isTreeEdge e then 0 else g ⟨e, h⟩ : ℤ) : ℝ)) := by
            ext q
            change ((poincareH ℤ L 2 ρ.1 q + bd ℤ L 1 (fun e => if h : isTreeEdge e then 0 else -g ⟨e, h⟩) q : ℤ) : ℝ) =
              (poincareH ℤ L 2 ρ.1 q : ℝ) - bd ℝ L 1 (fun e => ((if h : isTreeEdge e then 0 else g ⟨e, h⟩ : ℤ) : ℝ)) q
            rw [Int.cast_add, sub_eq_add_neg]; congr 1
            simp only [bd, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_sum]
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun μ _ => ?_; split_ifs <;> push_cast <;> ring
          rw [huEq, hEqN, map_add, map_smul]; congr 1 <;> (ext q; simp; ring)
        rw [hNormF, show (∏ p : BoxCell L 2, ‖(Real.exp (-(β / 2) * (bd ℝ L 1 a p - 2 * Real.pi * (injG g p : ℝ)) ^ 2) : ℂ)‖) =
            ∏ p : BoxCell L 2, Real.exp (-(β / 2) * (bd ℝ L 1 a p - 2 * Real.pi * (injG g p : ℝ)) ^ 2) from
            Finset.prod_congr rfl fun p _ => by rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le], ← Real.exp_sum]
        congr 1; unfold bDot; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by
          simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hAESM : ∀ ρ : K3, AEStronglyMeasurable
          (fun A : BoxFreeConfig4D L => ∑' g : Efree → ℤ, F_ρ ρ (fun e => liftA A e + 2 * Real.pi * (g e : ℝ))) μFree := fun ρ => by
        obtain ⟨enum, hSurj⟩ := exists_surjective_nat (Efree → ℤ)
        refine aestronglyMeasurable_of_tendsto_ae Filter.atTop
          (f := fun n A => ∑ g ∈ (Finset.range n).image enum, F_ρ ρ (fun e => liftA A e + 2 * Real.pi * (g e : ℝ)))
          (fun n => (Finset.measurable_sum _ fun g _ =>
            (hContF ρ).measurable.comp (measurable_pi_lambda _ fun e =>
              (measurable_pi_apply e |>.comp hLiftMeas).add measurable_const)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun A => ?_)
        refine (Summable.of_norm (hSummableG ρ A)).hasSum.comp (Filter.tendsto_atTop_atTop.mpr fun s => ?_)
        have hIdx : ∀ g ∈ s, ∃ k : ℕ, enum k = g := fun g _ => hSurj g
        choose idx hidx using hIdx
        refine ⟨(s.attach.sup fun g => idx g.1 g.2) + 1, fun n hn g hg => Finset.mem_image.mpr ⟨idx g hg, Finset.mem_range.mpr ?_, hidx g hg⟩⟩
        have hLe := Finset.le_sup (f := fun x : { g // g ∈ s } => idx x.1 x.2) (Finset.mem_attach s ⟨g, hg⟩)
        dsimp only at hLe; omega
      have hEachInt : ∀ ρ : K3,
          (∫⁻ A : BoxFreeConfig4D L, ‖∑' g : Efree → ℤ, F_ρ ρ (fun e => liftA A e + 2 * Real.pi * (g e : ℝ))‖ₑ ∂μFree) ≤
          ENNReal.ofReal (((1 / (2 * Real.pi)) ^ Fintype.card Efree : ℝ) *
            Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
            ∫ w : Free1 L, Real.exp (-(β / 2) * inner ℝ w (freeOp1 L w))) := fun ρ => by
        have hBoundPt : ∀ A : BoxFreeConfig4D L,
            ‖∑' g : Efree → ℤ, F_ρ ρ (fun e => liftA A e + 2 * Real.pi * (g e : ℝ))‖ₑ ≤
            ∑' g : Efree → ℤ, ‖F_ρ ρ (fun e => liftA A e + 2 * Real.pi * (g e : ℝ))‖ₑ := fun A => by
          rw [← ofReal_norm, ← tsum_congr fun g => ofReal_norm _,
            ← ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) (hSummableG ρ A)]
          exact ENNReal.ofReal_le_ofReal (norm_tsum_le_tsum_norm (hSummableG ρ A))
        have hVolNorm : (∫⁻ x : Efree → ℝ, ‖F_ρ ρ x‖ₑ) =
            ENNReal.ofReal (Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
              ∫ w : Free1 L, Real.exp (-(β / 2) * inner ℝ w (freeOp1 L w))) := by
          let nρ : BCochain ℝ L 2 := fun p => (poincareH ℤ L 2 ρ.1 p : ℝ)
          let yρ : BCochain ℝ L 2 := bdAdj ℝ L 2 (op3Inv L (intToW3 ρ)).1.ofLp
          let Aρ : Free1 L := ⟨WithLp.toLp 2 (poincareH ℝ L 1 (nρ - yρ)), fun e he => poincareH_one_eq_zero_on_tree ℝ L _ he⟩
          let eqv := (free1MeasEquiv L).trans (MeasurableEquiv.subRight ((2 * Real.pi) • Aρ))
          have hMP : MeasurePreserving eqv volume volume :=
            (measurePreserving_sub_right volume ((2 * Real.pi) • Aρ)).comp (measurePreserving_free1MeasEquiv L)
          have hPtNorm : ∀ x : Efree → ℝ, ‖F_ρ ρ x‖ₑ =
              ENNReal.ofReal (Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ)))) *
                ENNReal.ofReal (Real.exp (-(β / 2) * inner ℝ (eqv x) (freeOp1 L (eqv x)))) := fun x => by
            rw [← ofReal_norm, hFρ_eq ρ x, norm_mul, norm_mul, norm_mul,
              Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Complex.norm_exp_ofReal,
              show -2 * ↑Real.pi * Complex.I * (inner ℝ (intToW3 ρ) (monopolePhaseVec L c S) : ℂ) =
                ((-2 * Real.pi * inner ℝ (intToW3 ρ) (monopolePhaseVec L c S) : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one]
            change ENNReal.ofReal (Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
              (Real.exp (-(β / 2) * inner ℝ (eqv x) (freeOp1 L (eqv x))) *
                ‖Complex.exp (Complex.I * (c : ℂ) * (bDot ℝ (eqv x).1.ofLp (fun e => (J e : ℝ)) : ℂ))‖)) = _
            rw [show Complex.I * (c : ℂ) * (bDot ℝ (eqv x).1.ofLp (fun e => (J e : ℝ)) : ℂ) =
                (((c : ℝ) * bDot ℝ (eqv x).1.ofLp (fun e => (J e : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring,
              Complex.norm_exp_ofReal_mul_I, mul_one, ENNReal.ofReal_mul (Real.exp_pos _).le]
          simp_rw [hPtNorm]
          have hMeasEqv : Measurable (fun x : Efree → ℝ =>
              ENNReal.ofReal (Real.exp (-(β / 2) * inner ℝ (eqv x) (freeOp1 L (eqv x))))) :=
            ((Real.continuous_exp.comp (continuous_const.mul
              (continuous_id.inner (freeOp1 L).continuous_of_finiteDimensional))).measurable.ennreal_ofReal).comp eqv.measurable
          rw [lintegral_const_mul _ hMeasEqv,
            hMP.lintegral_comp_emb eqv.measurableEmbedding
              (fun w : Free1 L => ENNReal.ofReal (Real.exp (-(β / 2) * inner ℝ w (freeOp1 L w)))),
            ← ofReal_integral_eq_lintegral_ofReal (integrable_free1_gaussian L hβ).1 (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le),
            ← ENNReal.ofReal_mul (Real.exp_pos _).le]
        calc (∫⁻ A : BoxFreeConfig4D L, ‖∑' g : Efree → ℤ, F_ρ ρ (fun e => liftA A e + 2 * Real.pi * (g e : ℝ))‖ₑ ∂μFree)
            ≤ ∫⁻ A : BoxFreeConfig4D L, ∑' g : Efree → ℤ, ‖F_ρ ρ (fun e => liftA A e + 2 * Real.pi * (g e : ℝ))‖ₑ ∂μFree :=
              lintegral_mono hBoundPt
          _ = ENNReal.ofReal (1 / (2 * Real.pi)) ^ Fintype.card Efree * ∫⁻ x : Efree → ℝ, ‖F_ρ ρ x‖ₑ :=
              lintegral_pi_u1_tsum_enorm_eq_volume (F_ρ ρ) (hContF ρ)
          _ = ENNReal.ofReal (((1 / (2 * Real.pi)) ^ Fintype.card Efree : ℝ) *
                Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
                ∫ w : Free1 L, Real.exp (-(β / 2) * inner ℝ w (freeOp1 L w))) := by
              rw [hVolNorm, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
      have hSumAllρ : (∑' ρ : K3, ∫⁻ A : BoxFreeConfig4D L, ‖∑' g : Efree → ℤ, F_ρ ρ (fun e => liftA A e + 2 * Real.pi * (g e : ℝ))‖ₑ ∂μFree) ≠ ⊤ := by
        refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hEachInt)
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by have := (integrable_free1_gaussian L hβ).2; positivity)
          (((summable_monopole_weight L hβ).mul_left _).mul_right _)]
        exact ENNReal.ofReal_ne_top
      exact integral_tsum hAESM hSumAllρ
    rw [hSwap]
    have hEachρ : ∀ ρ : K3, (∫ A : BoxFreeConfig4D L,
        (∑' g : Efree → ℤ, F_ρ ρ (fun e => liftA A e + 2 * Real.pi * (g e : ℝ))) ∂μFree) =
        ((1 / (2 * Real.pi)) ^ Fintype.card Efree : ℝ) •
          ((Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) : ℂ) *
            Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ (intToW3 ρ) (monopolePhaseVec L c S) : ℂ)) * gaussInt c) := fun ρ => by
      change (∫ A : Efree → U1, (∑' g : Efree → ℤ, F_ρ ρ (fun e => ((AddCircle.equivIco (2 * Real.pi) 0 (A e) : ℝ) + 2 * Real.pi * (g e : ℝ))))
        ∂(Measure.pi fun _ : Efree => u1HaarMeasure)) = _
      rw [integral_pi_u1_tsum_eq_volume (F_ρ ρ) (hContF ρ) (hFρ_int ρ).1, (hFρ_int ρ).2]
    simp_rw [hEachρ]
    rw [tsum_const_smul'' ((1 / (2 * Real.pi)) ^ Fintype.card Efree : ℝ), tsum_mul_right]
  have hContVil : Continuous (boxVillainWeight L β) := by
    have hV1 : Continuous (villainWeightU1 β) := by
      have hC : Continuous (fun u : U1 => (villainWeightU1 β u : ℂ)) := by
        have hEq : (fun u : U1 => (villainWeightU1 β u : ℂ)) = fun u =>
            (Real.sqrt (1 / (2 * Real.pi * β)) : ℂ) * ∑' m : ℤ, (Real.exp (-((m : ℝ) ^ 2 / (2 * β))) : ℂ) * u1Char m u :=
          funext fun u => villainWeightU1_poisson_expansion hβ u
        rw [hEq]
        refine continuous_const.mul (continuous_tsum (fun m => continuous_const.mul (continuous_u1Char m))
          (summable_exp_neg_mul_sq (by positivity : (0 : ℝ) < 1 / (2 * β))) fun m u => ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_u1Char, mul_one]
        exact le_of_eq (by congr 1; ring)
      exact Complex.continuous_re.comp hC
    exact continuous_finsetProd _ fun p _ => hV1.comp (continuous_boxPlaqAngle L p)
  have hIntVil : Integrable (boxVillainWeight L β) (μBox4D L) :=
    hContVil.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hIntObs : Integrable (fun A : BoxConfig4D L => boxWilsonLoop L q J A * (boxVillainWeight L β A : ℂ)) (μBox4D L) :=
    ((continuous_boxWilsonLoop L q J).mul (Complex.continuous_ofReal.comp hContVil)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hInvObs : ∀ (χ : BoxCell L 0 → U1) (A : BoxConfig4D L),
      boxWilsonLoop L q J (boxGaugeAct L χ A) * (boxVillainWeight L β (boxGaugeAct L χ A) : ℂ) =
        boxWilsonLoop L q J A * (boxVillainWeight L β A : ℂ) := fun χ A => by
    rw [boxWilsonLoop_gaugeAct L q (bdAdj_comp_bdAdj ℤ S), boxVillainWeight_gaugeAct]
  unfold boxVillainWilsonExpect boxVillainZ
  rw [integral_boxConfig_eq_free L (fun A => boxWilsonLoop L q J A * (boxVillainWeight L β A : ℂ)) hInvObs hIntObs,
    integral_boxConfig_eq_free L (boxVillainWeight L β) (boxVillainWeight_gaugeAct L β) hIntVil]
  have hNum := hFactor q
  have hDenEq : ((∫ A : BoxFreeConfig4D L, boxVillainWeight L β (extendTreeZero A) ∂μBoxFree4D L : ℝ) : ℂ) =
      ((1 / (2 * Real.pi)) ^ Fintype.card Efree : ℝ) • (monSum 0 * gaussInt 0) := by
    rw [show ((∫ A : BoxFreeConfig4D L, boxVillainWeight L β (extendTreeZero A) ∂μBoxFree4D L : ℝ) : ℂ) =
        ∫ A : BoxFreeConfig4D L, (boxVillainWeight L β (extendTreeZero A) : ℂ) ∂μFree from integral_ofReal.symm]
    have h0 := hFactor 0
    have hW0 : ∀ A : BoxConfig4D L, boxWilsonLoop L 0 J A = 1 := fun A => by
      unfold boxWilsonLoop; exact Finset.prod_eq_one fun e _ => by simp [u1Char]
    simp_rw [hW0, one_mul] at h0; exact h0
  rw [hNum, hDenEq, Complex.real_smul, Complex.real_smul]
  have hScaleNe : (((1 / (2 * Real.pi)) ^ Fintype.card Efree : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show (0 : ℝ) < (1 / (2 * Real.pi)) ^ Fintype.card Efree by positivity).ne'
  rw [mul_div_mul_left _ _ hScaleNe, mul_div_mul_comm]
  have hGaussRatio : gaussInt q / gaussInt 0 =
      (Real.exp (-((q : ℝ) ^ 2 / (2 * β)) *
        bDot ℝ (spinWaveField2 L (fun p => (S p : ℝ))) (spinWaveField2 L (fun p => (S p : ℝ)))) : ℂ) := by
    dsimp only [gaussInt, J]
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one]
    exact free1_gaussian_ratio L hβ q S
  rw [hGaussRatio]
  have hMon0 : monSum 0 = ((∑' ρ : K3, Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    simp only [monSum, monopolePhaseVec, Int.cast_zero, zero_smul, inner_zero_right, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one]
  have hMonQ : monSum q = ((∑' ρ : K3, Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
      Real.cos (2 * Real.pi * inner ℝ (intToW3 ρ) (monopolePhaseVec L q S)) : ℝ) : ℂ) := by
    let negK3 : K3 ≃ K3 :=
      { toFun := fun ρ => ⟨-ρ.1, by rw [map_neg, ρ.2, neg_zero]⟩
        invFun := fun ρ => ⟨-ρ.1, by rw [map_neg, ρ.2, neg_zero]⟩
        left_inv := fun ρ => Subtype.ext (neg_neg _)
        right_inv := fun ρ => Subtype.ext (neg_neg _) }
    have hNegInt : ∀ ρ : K3, intToW3 (negK3 ρ) = -(intToW3 ρ) := fun ρ => Subtype.ext (by ext c; simp [intToW3, negK3])
    have hSumM : Summable (fun ρ : K3 => (Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ (intToW3 ρ) (monopolePhaseVec L q S) : ℂ))) := by
      refine Summable.of_norm ((summable_monopole_weight L hβ).congr fun ρ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        show -2 * ↑Real.pi * Complex.I * (inner ℝ (intToW3 ρ) (monopolePhaseVec L q S) : ℂ) =
          ((-2 * Real.pi * inner ℝ (intToW3 ρ) (monopolePhaseVec L q S) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hSumP : Summable (fun ρ : K3 => (Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (intToW3 ρ) (monopolePhaseVec L q S) : ℂ))) := by
      refine Summable.of_norm ((summable_monopole_weight L hβ).congr fun ρ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        show 2 * ↑Real.pi * Complex.I * (inner ℝ (intToW3 ρ) (monopolePhaseVec L q S) : ℂ) =
          ((2 * Real.pi * inner ℝ (intToW3 ρ) (monopolePhaseVec L q S) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hEqNeg : monSum q = ∑' ρ : K3, (Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (intToW3 ρ) (monopolePhaseVec L q S) : ℂ)) := by
      unfold monSum; rw [← negK3.tsum_eq]
      refine tsum_congr fun ρ => ?_
      rw [hNegInt ρ, map_neg, inner_neg_left, inner_neg_right, neg_neg, inner_neg_left]; push_cast; ring_nf
    have hAdd : (2 : ℂ) * monSum q = (2 : ℂ) * ((∑' ρ : K3, Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
        Real.cos (2 * Real.pi * inner ℝ (intToW3 ρ) (monopolePhaseVec L q S)) : ℝ) : ℂ) := by
      rw [two_mul]
      calc monSum q + monSum q
          = (∑' ρ : K3, (Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) : ℂ) *
              Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ (intToW3 ρ) (monopolePhaseVec L q S) : ℂ))) +
            (∑' ρ : K3, (Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (intToW3 ρ) (monopolePhaseVec L q S) : ℂ))) := by
            conv_rhs => rw [← hEqNeg]
        _ = ∑' ρ : K3, (Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) : ℂ) *
              (Complex.exp (-2 * Real.pi * Complex.I * (inner ℝ (intToW3 ρ) (monopolePhaseVec L q S) : ℂ)) +
               Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (intToW3 ρ) (monopolePhaseVec L q S) : ℂ))) := by
            rw [← hSumM.tsum_add hSumP]; exact tsum_congr fun _ => by ring
        _ = ∑' ρ : K3, (2 : ℂ) * ((Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
              Real.cos (2 * Real.pi * inner ℝ (intToW3 ρ) (monopolePhaseVec L q S)) : ℝ) : ℂ) := by
            refine tsum_congr fun ρ => ?_
            have hCos : Complex.exp (-2 * ↑Real.pi * Complex.I * (inner ℝ (intToW3 ρ) (monopolePhaseVec L q S) : ℂ)) +
                Complex.exp (2 * ↑Real.pi * Complex.I * (inner ℝ (intToW3 ρ) (monopolePhaseVec L q S) : ℂ)) =
                2 * (Real.cos (2 * Real.pi * inner ℝ (intToW3 ρ) (monopolePhaseVec L q S)) : ℂ) := by
              rw [Complex.ofReal_cos, Complex.cos]; push_cast
              have h1 : (2 * Real.pi * inner ℝ (intToW3 ρ) (monopolePhaseVec L q S) : ℂ) * Complex.I =
                  2 * ↑Real.pi * Complex.I * (inner ℝ (intToW3 ρ) (monopolePhaseVec L q S) : ℂ) := by ring
              have h2 : -(2 * Real.pi * inner ℝ (intToW3 ρ) (monopolePhaseVec L q S) : ℂ) * Complex.I =
                  -2 * ↑Real.pi * Complex.I * (inner ℝ (intToW3 ρ) (monopolePhaseVec L q S) : ℂ) := by ring
              rw [h1, h2]; ring
            rw [hCos]; push_cast; ring
        _ = (2 : ℂ) * ((∑' ρ : K3, Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv L (intToW3 ρ))) *
              Real.cos (2 * Real.pi * inner ℝ (intToW3 ρ) (monopolePhaseVec L q S)) : ℝ) : ℂ) := by
            rw [tsum_mul_left, Complex.ofReal_tsum]
    exact mul_left_cancel₀ two_ne_zero hAdd
  rw [hMonQ, hMon0, ← Complex.ofReal_div, mul_comm]; rfl

end
end SymmetryPhysics.LatticeGauge.U1Coulomb
