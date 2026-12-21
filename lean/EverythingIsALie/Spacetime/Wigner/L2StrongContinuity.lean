/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wigner.L2Representations
import EverythingIsALie.Spacetime.Wigner.MasslessL2Representations
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Topology.Algebra.Group.Matrix

/-!
# Full Strong Continuity of Massive and Massless Wigner `L²` Representations

1. **Topological Group `PoincareCover` & One-Parameter Subgroups:** Product topology `PoincareCover ≃ₜ Momentum × SL2C`,
   `IsTopologicalGroup PoincareCover`, joint continuity of `sl2Act` and `lorentzMat`, plus `boostZ` and `rotZ`.
2. **Joint Continuity of Massive Boosts & Fiber Unitaries:** Continuity of `boostSpatial`, `wignerRotSU2`, and `wignerFiberUnitary`.
3. **Full Strong Continuity of Massive `WignerMassiveL2 m n`:** Regularity of `lorentzInvMeasure m`, density of `C_c(ℝ³, SpinHilb n)`,
   dominated convergence at `1`, and `ε/3` extension to all of `PoincareCover`.
4. **Full Strong Continuity of Massless `WignerMasslessL2`:** Measure-zero slit complement `nullRegOpen`, continuity of
   `wignerPhaseCircle` on `nullWignerOpen`, regularity of `lorentzNullMeasure`, density of `C_c(nullRegOpen)`, and strong continuity.
-/

namespace EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Complex Matrix MeasureTheory
open scoped Matrix InnerProductSpace ENNReal Topology
noncomputable section

/-! ### Section 1: Topology on `PoincareCover`, Joint Continuity & One-Parameter Subgroups -/

def poincareCoverEquiv : PoincareCover ≃ Momentum × SL2C where
  toFun g := (g.trans, g.rot); invFun p := ⟨p.2, p.1⟩; left_inv _ := rfl; right_inv _ := rfl
instance instFirstCountableSL2C : FirstCountableTopology SL2C := by
  have : FirstCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) := inferInstanceAs (FirstCountableTopology (Fin 2 → Fin 2 → ℂ))
  exact Topology.IsInducing.subtypeVal.firstCountableTopology
instance instTopologicalSpacePoincareCover : TopologicalSpace PoincareCover := TopologicalSpace.induced poincareCoverEquiv inferInstance
def poincareCoverHomeo : PoincareCover ≃ₜ Momentum × SL2C where
  toEquiv := poincareCoverEquiv; continuous_toFun := continuous_induced_dom; continuous_invFun := continuous_induced_rng.mpr continuous_id
instance instFirstCountablePoincareCover : FirstCountableTopology PoincareCover := poincareCoverHomeo.isInducing.firstCountableTopology
lemma continuous_poincareCover_trans : Continuous PoincareCover.trans := continuous_fst.comp poincareCoverHomeo.continuous
lemma continuous_poincareCover_rot : Continuous PoincareCover.rot := continuous_snd.comp poincareCoverHomeo.continuous
lemma continuous_poincareTrans : Continuous poincareTrans := poincareCoverHomeo.symm.continuous.comp (continuous_id.prodMk continuous_const)
lemma continuous_poincareRot : Continuous poincareRot := poincareCoverHomeo.symm.continuous.comp (continuous_const.prodMk continuous_id)

lemma continuous_pauliMat : Continuous pauliMat := continuous_pi fun i => continuous_pi fun j => by
  fin_cases i <;> fin_cases j <;>
    [exact Complex.continuous_ofReal.comp ((continuous_apply 0).add (continuous_apply 3));
     exact (Complex.continuous_ofReal.comp (continuous_apply 1)).sub ((Complex.continuous_ofReal.comp (continuous_apply 2)).mul continuous_const);
     exact (Complex.continuous_ofReal.comp (continuous_apply 1)).add ((Complex.continuous_ofReal.comp (continuous_apply 2)).mul continuous_const);
     exact Complex.continuous_ofReal.comp ((continuous_apply 0).sub (continuous_apply 3))]
lemma continuous_fromPauliMat : Continuous fromPauliMat := continuous_pi fun μ => by
  have hent (r c : Fin 2) : Continuous fun M : Matrix (Fin 2) (Fin 2) ℂ => M r c := (continuous_apply c).comp (continuous_apply r)
  fin_cases μ <;>
    [exact (Complex.continuous_re.comp ((hent 0 0).add (hent 1 1))).div_const 2; exact Complex.continuous_re.comp (hent 0 1);
     exact (Complex.continuous_im.comp (hent 0 1)).neg; exact (Complex.continuous_re.comp ((hent 0 0).sub (hent 1 1))).div_const 2]
private lemma continuous_conjTranspose_mat : Continuous fun M : Matrix (Fin 2) (Fin 2) ℂ => Mᴴ :=
  continuous_pi fun i => continuous_pi fun j => continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
theorem continuous_sl2Act_joint : Continuous fun p : SL2C × Momentum => sl2Act p.1 p.2 := by
  have hval : Continuous fun p : SL2C × Momentum => p.1.1 := continuous_subtype_val.comp continuous_fst
  exact continuous_fromPauliMat.comp ((hval.mul (continuous_pauliMat.comp continuous_snd)).mul (continuous_conjTranspose_mat.comp hval))
theorem continuous_lorentzMat : Continuous lorentzMat := continuous_pi fun μ => continuous_pi fun ν =>
  (continuous_apply μ).comp (continuous_fromPauliMat.comp
    ((continuous_subtype_val.mul (continuous_const (y := pauliSigma ν))).mul (continuous_conjTranspose_mat.comp continuous_subtype_val)))
/-- `PoincareCover = SL(2, ℂ) ⋉ ℝ^{1,3}` is a topological group under the product topology. -/
instance instIsTopologicalGroupPoincareCover : IsTopologicalGroup PoincareCover where
  continuous_mul := poincareCoverHomeo.isInducing.continuous_iff.mpr <|
    ((continuous_poincareCover_trans.comp continuous_fst).add
      (continuous_sl2Act_joint.comp ((continuous_poincareCover_rot.comp continuous_fst).prodMk (continuous_poincareCover_trans.comp continuous_snd)))).prodMk
      ((continuous_poincareCover_rot.comp continuous_fst).mul (continuous_poincareCover_rot.comp continuous_snd))
  continuous_inv := poincareCoverHomeo.isInducing.continuous_iff.mpr <|
    (continuous_sl2Act_joint.comp ((continuous_inv.comp continuous_poincareCover_rot).prodMk continuous_poincareCover_trans)).neg.prodMk
      (continuous_inv.comp continuous_poincareCover_rot)
/-- Pure Lorentz boost along the `z`-axis with rapidity `η`: `diag(e^{η/2}, e^{-η/2}) ∈ SL(2, ℂ)`. -/
def boostZ (η : ℝ) : SL2C :=
  ⟨!![Complex.exp ((η / 2 : ℝ) : ℂ), 0; 0, Complex.exp (-((η / 2 : ℝ) : ℂ))], by rw [Matrix.det_fin_two]; simp [← Complex.exp_add]⟩
lemma boostZ_zero : boostZ 0 = 1 := Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [boostZ])
lemma boostZ_add (η₁ η₂ : ℝ) : boostZ (η₁ + η₂) = boostZ η₁ * boostZ η₂ := Subtype.ext (by
  change (boostZ (η₁ + η₂)).1 = (boostZ η₁).1 * (boostZ η₂).1
  ext i j; fin_cases i <;> fin_cases j <;> simp [boostZ, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add] <;> congr 1 <;> ring)
theorem continuous_boostZ : Continuous boostZ := continuous_induced_rng.mpr <| continuous_pi fun i => continuous_pi fun j => by
  fin_cases i <;> fin_cases j <;>
    [exact Complex.continuous_exp.comp (Complex.continuous_ofReal.comp (continuous_id.div_const 2)); exact continuous_const;
     exact continuous_const; exact Complex.continuous_exp.comp (Complex.continuous_ofReal.comp (continuous_id.div_const 2)).neg]
/-- Spatial rotation around the `z`-axis by angle `θ`: `diag(e^{iθ/2}, e^{-iθ/2}) ∈ SU(2) ⊂ SL(2, ℂ)`. -/
def rotZ (θ : ℝ) : SL2C :=
  ⟨!![Complex.exp (I * ((θ / 2 : ℝ) : ℂ)), 0; 0, Complex.exp (-(I * ((θ / 2 : ℝ) : ℂ)))], by rw [Matrix.det_fin_two]; simp [← Complex.exp_add]⟩
lemma rotZ_zero : rotZ 0 = 1 := Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [rotZ])
lemma rotZ_add (θ₁ θ₂ : ℝ) : rotZ (θ₁ + θ₂) = rotZ θ₁ * rotZ θ₂ := Subtype.ext (by
  change (rotZ (θ₁ + θ₂)).1 = (rotZ θ₁).1 * (rotZ θ₂).1
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotZ, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add] <;> congr 1 <;> ring)
lemma rotZ_two_pi : rotZ (2 * Real.pi) = -1 := Subtype.ext (by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotZ, show (2 * Real.pi / 2 : ℝ) = Real.pi by ring, mul_comm I, Complex.exp_neg])
lemma rotZ_mem_su2 (θ : ℝ) : rotZ θ ∈ SU2Subgroup := by
  change (rotZ θ).1 * (rotZ θ).1ᴴ = 1; ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotZ, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, ← Complex.exp_conj, ← Complex.exp_add, map_ofNat]
theorem continuous_rotZ : Continuous rotZ := continuous_induced_rng.mpr <| continuous_pi fun i => continuous_pi fun j => by
  fin_cases i <;> fin_cases j <;>
    [exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.div_const 2))); exact continuous_const;
     exact continuous_const; exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_id.div_const 2))).neg]

/-! ### Section 2: Joint Continuity of Massive Boosts, Wigner Rotations & Fiber Unitaries -/

theorem continuous_boostSpatial_joint {m : ℝ} (hm : 0 < m) : Continuous fun p : SL2C × (Fin 3 → ℝ) => boostSpatial hm p.1 p.2 :=
  continuous_pi fun i => by
    have hΛ (μ ν : Fin 4) : Continuous fun p : SL2C × (Fin 3 → ℝ) => lorentzMat p.1 μ ν :=
      ((continuous_apply ν).comp ((continuous_apply μ).comp continuous_lorentzMat)).comp continuous_fst
    simp_rw [boostSpatial_apply hm _ _ i]
    exact ((hΛ i.succ 0).mul ((continuous_massShellEnergy m).comp continuous_snd)).add
      (continuous_finsetSum _ fun j _ => (hΛ i.succ j.succ).mul ((continuous_apply j).comp continuous_snd))
private lemma continuous_massShellChart_val_pub {m : ℝ} (hm : 0 < m) : Continuous fun q : Fin 3 → ℝ => (massShellChart hm q).1 :=
  continuous_pi fun μ => by
    fin_cases μ
    · change Continuous fun q => (massShellChart hm q).1 0; simpa only [massShellChart_zero] using continuous_massShellEnergy m
    · change Continuous fun q => (massShellChart hm q).1 (0 : Fin 3).succ; simpa only [massShellChart_succ] using continuous_apply (0 : Fin 3)
    · change Continuous fun q => (massShellChart hm q).1 (1 : Fin 3).succ; simpa only [massShellChart_succ] using continuous_apply (1 : Fin 3)
    · change Continuous fun q => (massShellChart hm q).1 (2 : Fin 3).succ; simpa only [massShellChart_succ] using continuous_apply (2 : Fin 3)
private lemma continuous_massiveBoost_chart {m : ℝ} (hm : 0 < m) : Continuous fun q : Fin 3 → ℝ => massiveBoost hm (massShellChart hm q) :=
  continuous_induced_rng.mpr <|
    ((Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.mul
      (((continuous_apply 0).comp (continuous_massShellChart_val_pub hm)).add continuous_const)))).inv₀
      fun q => Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos (by positivity) (add_pos (massShellChart hm q).2.2 hm))).ne').smul
      ((continuous_pauliMat.comp (continuous_massShellChart_val_pub hm)).add continuous_const)
theorem continuous_wignerRotSU2_joint {m : ℝ} (hm : 0 < m) :
    Continuous fun p : SL2C × (Fin 3 → ℝ) => wignerRotSU2 hm p.1 (massShellChart hm p.2) :=
  continuous_induced_rng.mpr <| by
    have hL := continuous_massiveBoost_chart hm
    have hLA : Continuous fun p : SL2C × (Fin 3 → ℝ) => massiveBoost hm (sl2ActMassShell p.1 (massShellChart hm p.2)) :=
      (hL.comp (continuous_boostSpatial_joint hm)).congr fun p => by simp only [Function.comp_apply, boostSpatial, massShellChart_spatialOfMassShell]
    exact ((continuous_inv.comp hLA).mul continuous_fst).mul (hL.comp continuous_snd)
private lemma continuous_matEndo_coeff_pub (P : MvPolynomial (Fin 2) ℂ) :
    ∀ d : Fin 2 →₀ ℕ, Continuous fun M : Matrix (Fin 2) (Fin 2) ℂ => MvPolynomial.coeff d (MvPolynomial.aeval
      ![MvPolynomial.C (M 0 0) * MvPolynomial.X 0 + MvPolynomial.C (M 1 0) * MvPolynomial.X 1,
        MvPolynomial.C (M 0 1) * MvPolynomial.X 0 + MvPolynomial.C (M 1 1) * MvPolynomial.X 1] P) :=
  MvPolynomial.induction_on (motive := fun P => ∀ d : Fin 2 →₀ ℕ, Continuous fun M : Matrix (Fin 2) (Fin 2) ℂ =>
      MvPolynomial.coeff d (MvPolynomial.aeval ![MvPolynomial.C (M 0 0) * MvPolynomial.X 0 + MvPolynomial.C (M 1 0) * MvPolynomial.X 1,
        MvPolynomial.C (M 0 1) * MvPolynomial.X 0 + MvPolynomial.C (M 1 1) * MvPolynomial.X 1] P)) P
    (fun _ _ => by simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]; exact continuous_const)
    (fun _ _ ihp ihq d => by simp only [map_add, MvPolynomial.coeff_add]; exact (ihp d).add (ihq d))
    (fun _ i ihp d => by
      have hent (r c : Fin 2) : Continuous fun M : Matrix (Fin 2) (Fin 2) ℂ => M r c := (continuous_apply c).comp (continuous_apply r)
      simp only [map_mul, MvPolynomial.aeval_X, MvPolynomial.coeff_mul]; refine continuous_finsetSum _ fun x _ => (ihp x.1).mul ?_
      fin_cases i
      · change Continuous fun M : Matrix (Fin 2) (Fin 2) ℂ => MvPolynomial.coeff x.2 (MvPolynomial.C (M 0 0) * MvPolynomial.X 0 + MvPolynomial.C (M 1 0) * MvPolynomial.X 1)
        simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul]; exact ((hent 0 0).mul continuous_const).add ((hent 1 0).mul continuous_const)
      · change Continuous fun M : Matrix (Fin 2) (Fin 2) ℂ => MvPolynomial.coeff x.2 (MvPolynomial.C (M 0 1) * MvPolynomial.X 0 + MvPolynomial.C (M 1 1) * MvPolynomial.X 1)
        simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul]; exact ((hent 0 1).mul continuous_const).add ((hent 1 1).mul continuous_const))
private lemma continuous_minkDot_joint : Continuous fun p : Momentum × Momentum => minkDot p.1 p.2 := by
  have h1 (μ : Fin 4) : Continuous fun p : Momentum × Momentum => p.1 μ := (continuous_apply μ).comp continuous_fst
  have h2 (μ : Fin 4) : Continuous fun p : Momentum × Momentum => p.2 μ := (continuous_apply μ).comp continuous_snd
  unfold minkDot; exact ((((h1 0).mul (h2 0)).sub ((h1 1).mul (h2 1))).sub ((h1 2).mul (h2 2))).sub ((h1 3).mul (h2 3))

theorem continuous_wignerFiberUnitary_apply_joint {m : ℝ} (hm : 0 < m) (n : ℕ) (v : SpinHilb n) :
    Continuous fun p : PoincareCover × (Fin 3 → ℝ) => wignerFiberUnitary hm n p.1 p.2 v := by
  have hphase : Continuous fun p : PoincareCover × (Fin 3 → ℝ) => Complex.exp (I * (minkDot p.1.trans (massShellChart hm p.2).1 : ℂ)) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_minkDot_joint.comp ((continuous_poincareCover_trans.comp continuous_fst).prodMk ((continuous_massShellChart_val_pub hm).comp continuous_snd)))))
  have hrot1 : Continuous fun p : PoincareCover × (Fin 3 → ℝ) => p.1.rot := continuous_poincareCover_rot.comp continuous_fst
  have hrot_inv : Continuous fun p : PoincareCover × (Fin 3 → ℝ) => p.1.rot⁻¹ := continuous_inv.comp hrot1
  have hboost : Continuous fun p : PoincareCover × (Fin 3 → ℝ) => boostSpatial hm p.1.rot⁻¹ p.2 := continuous_pi fun i => by
    have hΛ (μ ν : Fin 4) : Continuous fun p : PoincareCover × (Fin 3 → ℝ) => lorentzMat p.1.rot⁻¹ μ ν :=
      ((continuous_apply ν).comp ((continuous_apply μ).comp continuous_lorentzMat)).comp hrot_inv
    simp_rw [boostSpatial_apply hm _ _ i]
    exact ((hΛ i.succ 0).mul ((continuous_massShellEnergy m).comp continuous_snd)).add
      (continuous_finsetSum _ fun j _ => (hΛ i.succ j.succ).mul ((continuous_apply j).comp continuous_snd))
  have hW_mat : Continuous fun p : PoincareCover × (Fin 3 → ℝ) => (wignerRot hm p.1.rot (massShellChart hm (boostSpatial hm p.1.rot⁻¹ p.2))).1 :=
    (continuous_subtype_val.comp (((continuous_inv.comp ((continuous_massiveBoost_chart hm).comp continuous_snd)).mul hrot1).mul
      ((continuous_massiveBoost_chart hm).comp hboost))).congr fun p => by
        change ((massiveBoost hm (massShellChart hm p.2))⁻¹ * p.1.rot * massiveBoost hm (massShellChart hm (boostSpatial hm p.1.rot⁻¹ p.2))).1 = _
        simp only [wignerRot, boostSpatial, massShellChart_spatialOfMassShell, ← sl2ActMassShell_mul, mul_inv_cancel, sl2ActMassShell_one]
  exact hphase.smul (((spinEquiv n).toLinearMap.continuous_of_finiteDimensional).comp
    ((continuous_pi fun _ => continuous_matEndo_coeff_pub (spinPoly n ((spinEquiv n).symm v)) _).comp hW_mat))

/-- Operator-norm joint continuity of the massive Wigner fiber unitary `(g, q) ↦ wignerFiberUnitary hm n g q`. -/
theorem continuous_wignerFiberUnitary_joint {m : ℝ} (hm : 0 < m) (n : ℕ) :
    Continuous fun p : PoincareCover × (Fin 3 → ℝ) => (wignerFiberUnitary hm n p.1 p.2).toContinuousLinearMap := by
  let e : Fin (n + 1) → SpinHilb n := fun k => WithLp.toLp 2 (Pi.single k (1 : ℂ))
  let proj : Fin (n + 1) → (SpinHilb n →L[ℂ] ℂ) := fun k => PiLp.proj 2 (fun _ : Fin (n + 1) => ℂ) k
  rw [show (fun p : PoincareCover × (Fin 3 → ℝ) => (wignerFiberUnitary hm n p.1 p.2).toContinuousLinearMap) =
      fun p => ∑ k : Fin (n + 1), (proj k).smulRight (wignerFiberUnitary hm n p.1 p.2 (e k)) from funext fun p => by
    ext v; simp only [_root_.sum_apply, ContinuousLinearMap.smulRight_apply, LinearIsometry.coe_toContinuousLinearMap]
    have hv : v = ∑ k : Fin (n + 1), (v.ofLp k) • e k := by ext j; simp [e, Pi.single_apply]
    conv_lhs => rw [hv]
    simp [proj, PiLp.proj, PiLp.projₗ, map_sum, map_smul]]
  exact continuous_finsetSum _ fun k _ =>
    ((ContinuousLinearMap.smulRightL ℂ (SpinHilb n) (SpinHilb n) (proj k)).continuous).comp (continuous_wignerFiberUnitary_apply_joint hm n (e k))

/-! ### Section 3: General Strong-Continuity Helpers & Massive `WignerMassiveL2 m n` Continuity -/

private lemma l2_norm_sq_eq_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {μ : Measure (Fin 3 → ℝ)} (δ : Lp E 2 μ) :
    ‖δ‖ ^ 2 = ∫ q, ‖δ q‖ ^ 2 ∂μ := by
  have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) δ δ)
  rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) δ δ)] at hi; simpa only [inner_self_eq_norm_sq] using hi
private lemma continuous_of_dense_tendsto_one {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] (U : PoincareCover →* (H →ₗᵢ[ℂ] H))
    (hdense : ∀ (ψ : H) {ε : ℝ}, 0 < ε → ∃ φ : H, ‖ψ - φ‖ < ε ∧ Filter.Tendsto (fun g : PoincareCover => U g φ) (nhds 1) (nhds φ))
    (ψ : H) : Continuous fun g : PoincareCover => U g ψ := by
  have h1 (χ : H) : Filter.Tendsto (fun g : PoincareCover => U g χ) (nhds 1) (nhds χ) := by
    rw [Metric.tendsto_nhds]; intro ε hε; obtain ⟨φ, hφ_dist, hφ_tend⟩ := hdense χ (by positivity : 0 < ε / 3)
    filter_upwards [Metric.tendsto_nhds.mp hφ_tend (ε / 3) (by positivity)] with g hg
    rw [dist_eq_norm] at hg ⊢; rw [show U g χ - χ = U g (χ - φ) + (U g φ - φ) + (φ - χ) by rw [map_sub]; abel]
    have h1' := norm_add_le (U g (χ - φ) + (U g φ - φ)) (φ - χ); have h2' := norm_add_le (U g (χ - φ)) (U g φ - φ)
    rw [norm_sub_rev] at h1'; rw [(U g).norm_map] at h2'; linarith
  refine continuous_iff_continuousAt.mpr fun g₀ => ?_
  have ht := (h1 ψ).comp (by simpa only [inv_mul_cancel] using (continuous_const_mul g₀⁻¹).tendsto g₀ : Filter.Tendsto (fun g => g₀⁻¹ * g) (nhds g₀) (nhds 1))
  change Filter.Tendsto (fun g => U g ψ) (nhds g₀) (nhds (U g₀ ψ)); rw [Metric.tendsto_nhds] at ht ⊢
  intro ε hε; filter_upwards [ht ε hε] with g hg; rw [dist_eq_norm] at hg ⊢
  have hstep : U g ψ - U g₀ ψ = U g₀ (U (g₀⁻¹ * g) ψ - ψ) := by
    rw [map_sub]; congr 1; simpa [mul_inv_cancel_left] using congr_arg (fun T : H →ₗᵢ[ℂ] H => T ψ) (map_mul U g₀ (g₀⁻¹ * g))
  rwa [hstep, (U g₀).norm_map]
private lemma tendsto_one_of_compact_dominated {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {μ : Measure (Fin 3 → ℝ)} [IsLocallyFiniteMeasure μ]
    (act : SL2C → (Fin 3 → ℝ) → (Fin 3 → ℝ)) (hact_cont : Continuous fun p : SL2C × (Fin 3 → ℝ) => act p.1 p.2)
    (hact_one : ∀ q, act 1 q = q) (hact_inv : ∀ A q, act A (act A⁻¹ q) = q)
    (T : PoincareCover → (Fin 3 → ℝ) → E → E) (hT_norm : ∀ g q v, ‖T g q v‖ = ‖v‖) (U : PoincareCover → Lp E 2 μ → Lp E 2 μ)
    {f : (Fin 3 → ℝ) → E} (hf_supp : HasCompactSupport f) (hf_cont : Continuous f) (hf_mem : MemLp f 2 μ)
    (hU_ae : ∀ g : PoincareCover, U g (hf_mem.toLp f) =ᵐ[μ] fun q => T g q (f (act g.rot⁻¹ q)))
    (hlim : ∀ (g : ℕ → PoincareCover), Filter.Tendsto g Filter.atTop (nhds 1) →
      ∀ᵐ q ∂μ, Filter.Tendsto (fun n => ‖T (g n) q (f (act (g n).rot⁻¹ q)) - f q‖ ^ 2) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun g : PoincareCover => U g (hf_mem.toLp f)) (nhds 1) (nhds (hf_mem.toLp f)) := by
  refine tendsto_nhds_iff_seq_tendsto.mpr fun g hg => ?_; rw [tendsto_iff_norm_sub_tendsto_zero]
  let F : ℕ → (Fin 3 → ℝ) → ℝ := fun n q => ‖T (g n) q (f (act (g n).rot⁻¹ q)) - f q‖ ^ 2
  have hnorm_sq (n : ℕ) : ‖U (g n) (hf_mem.toLp f) - hf_mem.toLp f‖ ^ 2 = ∫ q, F n q ∂μ := by
    rw [l2_norm_sq_eq_integral]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (U (g n) (hf_mem.toLp f)) (hf_mem.toLp f), hU_ae (g n), hf_mem.coeFn_toLp] with q hsub hop hf0; rw [hsub, Pi.sub_apply, hop, hf0]
  have hmeas (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    ((((Lp.aestronglyMeasurable (U (g n) (hf_mem.toLp f))).congr (hU_ae (g n))).sub hf_cont.aestronglyMeasurable).norm).pow 2
  obtain ⟨M, hM⟩ := hf_supp.exists_bound_of_continuous hf_cont
  have hS : IsCompact (insert (1 : SL2C) (Set.range fun n => (g n).rot)) := (continuous_poincareCover_rot.continuousAt.tendsto.comp hg).isCompact_insert_range
  let K' : Set (Fin 3 → ℝ) := (fun p : SL2C × (Fin 3 → ℝ) => act p.1 p.2) '' (insert 1 (Set.range fun n => (g n).rot) ×ˢ tsupport f)
  have hK'_comp : IsCompact K' := (hS.prod hf_supp).image hact_cont
  have hbound_int : Integrable (K'.indicator fun _ => (2 * M) ^ 2) μ :=
    (integrableOn_const (hs := hK'_comp.measure_lt_top.ne)).integrable_indicator hK'_comp.isClosed.measurableSet
  have hbound (n : ℕ) : ∀ᵐ q ∂μ, ‖F n q‖ ≤ K'.indicator (fun _ => (2 * M) ^ 2) q := ae_of_all _ fun q => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hq : q ∈ K'
    · rw [Set.indicator_of_mem hq]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      have := norm_sub_le (T (g n) q (f (act (g n).rot⁻¹ q))) (f q); rw [hT_norm] at this; linarith [hM (act (g n).rot⁻¹ q), hM q]
    · rw [Set.indicator_of_notMem hq]
      have hfq : f q = 0 := image_eq_zero_of_notMem_tsupport fun hm => hq ⟨(1, q), ⟨Set.mem_insert 1 _, hm⟩, hact_one q⟩
      have hfAq : f (act (g n).rot⁻¹ q) = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
        hq ⟨((g n).rot, act (g n).rot⁻¹ q), ⟨Set.mem_insert_of_mem 1 ⟨n, rfl⟩, hm⟩, hact_inv (g n).rot q⟩
      have hT0 : T (g n) q 0 = 0 := norm_eq_zero.mp (by rw [hT_norm, norm_zero]); simp [hfq, hfAq, hT0]
  have htend_sq : Filter.Tendsto (fun n => ‖U (g n) (hf_mem.toLp f) - hf_mem.toLp f‖ ^ 2) Filter.atTop (nhds 0) := by
    simp_rw [hnorm_sq]; simpa using tendsto_integral_of_dominated_convergence _ hmeas hbound_int hbound (hlim g hg)
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp htend_sq
theorem lorentzInvMeasure_isLocallyFinite {m : ℝ} (hm : 0 < m) : IsLocallyFiniteMeasure (lorentzInvMeasure m) :=
  ⟨fun q => ⟨Metric.ball q 1, Metric.ball_mem_nhds q zero_lt_one,
    (lorentzInvMeasure_le_volume hm (Metric.ball q 1)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)⟩⟩
theorem lorentzInvMeasure_regular {m : ℝ} (hm : 0 < m) : (lorentzInvMeasure m).Regular :=
  have : IsLocallyFiniteMeasure (lorentzInvMeasure m) := lorentzInvMeasure_isLocallyFinite hm
  Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
/-- Density of compactly supported continuous functions `C_c(ℝ³, SpinHilb n)` in `WignerMassiveL2 m n`. -/
theorem exists_hasCompactSupport_massive_dist_lt {m : ℝ} (hm : 0 < m) (n : ℕ) (ψ : WignerMassiveL2 m n) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : (Fin 3 → ℝ) → SpinHilb n) (hf_mem : MemLp f 2 (lorentzInvMeasure m)), HasCompactSupport f ∧ Continuous f ∧ ‖ψ - hf_mem.toLp f‖ < ε := by
  have : (lorentzInvMeasure m).Regular := lorentzInvMeasure_regular hm
  obtain ⟨f, hf_supp, hf_dist, hf_cont, hf_mem⟩ :=
    (Lp.memLp ψ).exists_hasCompactSupport_eLpNorm_sub_le (by simp) (by simp [half_pos hε] : ENNReal.ofReal (ε / 2) ≠ 0)
  refine ⟨f, hf_mem, hf_supp, hf_cont, ?_⟩
  have hnorm : ‖ψ - hf_mem.toLp f‖ = (eLpNorm ((ψ : (Fin 3 → ℝ) → SpinHilb n) - f) 2 (lorentzInvMeasure m)).toReal := by
    rw [Lp.norm_def]; congr 1; refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ψ (hf_mem.toLp f), hf_mem.coeFn_toLp] with q hsub hto; rw [hsub, Pi.sub_apply, hto]; rfl
  rw [hnorm]; exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hf_dist).trans_eq (ENNReal.toReal_ofReal (half_pos hε).le)).trans_lt (half_lt_self hε)

/-- **Full Strong Continuity of Massive Spin-`j` Wigner `L²` Representations on `PoincareCover`.** -/
theorem wignerMassiveL2Rep_continuous {m : ℝ} (hm : 0 < m) (n : ℕ) (ψ : WignerMassiveL2 m n) :
    Continuous fun g : PoincareCover => wignerMassiveL2Rep hm n g ψ := by
  have : IsLocallyFiniteMeasure (lorentzInvMeasure m) := lorentzInvMeasure_isLocallyFinite hm
  refine continuous_of_dense_tendsto_one (wignerMassiveL2Rep hm n) (fun χ _ hε => ?_) ψ
  obtain ⟨f, hf_mem, hf_supp, hf_cont, hdist⟩ := exists_hasCompactSupport_massive_dist_lt hm n χ hε
  refine ⟨hf_mem.toLp f, hdist, tendsto_one_of_compact_dominated (boostSpatial hm) (continuous_boostSpatial_joint hm)
    (fun q => by simp) (fun A q => by rw [← Function.comp_apply (f := boostSpatial hm A), ← boostSpatial_mul, mul_inv_cancel, boostSpatial_one]; rfl)
    (fun g q v => wignerFiberUnitary hm n g q v) (fun g q v => (wignerFiberUnitary hm n g q).norm_map v)
    (fun g => wignerMassiveL2Rep hm n g) hf_supp hf_cont hf_mem (fun g => by
      filter_upwards [wignerMassiveL2Op_coeFn hm n g (hf_mem.toLp f),
        (measurePreserving_boostSpatial hm g.rot⁻¹).quasiMeasurePreserving.ae_eq_comp hf_mem.coeFn_toLp] with q hop hcomp
      change (wignerMassiveL2Op hm n g (hf_mem.toLp f)) q = _; rw [hop]; exact congr_arg _ hcomp)
    (fun g hg => ae_of_all _ fun q => by
      have hrot_inv : Continuous fun h : PoincareCover => h.rot⁻¹ := continuous_inv.comp continuous_poincareCover_rot
      have hc : Continuous fun h : PoincareCover => ‖wignerFiberUnitary hm n h q (f (boostSpatial hm h.rot⁻¹ q)) - f q‖ ^ 2 :=
        ((((continuous_wignerFiberUnitary_joint hm n).comp (continuous_id.prodMk continuous_const)).clm_apply
          (hf_cont.comp ((continuous_boostSpatial_joint hm).comp (hrot_inv.prodMk continuous_const)))).sub continuous_const).norm.pow 2
      have hval1 : ‖wignerFiberUnitary hm n 1 q (f (boostSpatial hm (1 : PoincareCover).rot⁻¹ q)) - f q‖ ^ 2 = 0 := by
        simp [wignerFiberUnitary, show (1 : PoincareCover).rot = 1 from rfl, show (1 : PoincareCover).trans = 0 from rfl, minkDot_zero_left, wignerRotSU2_one]
      simpa [Function.comp_def, hval1] using hc.continuousAt.tendsto.comp hg)⟩
theorem wignerMassiveL2Rep_boost_continuous {m : ℝ} (hm : 0 < m) (n : ℕ) (ψ : WignerMassiveL2 m n) : Continuous fun A : SL2C => wignerMassiveL2Rep hm n (poincareRot A) ψ := (wignerMassiveL2Rep_continuous hm n ψ).comp continuous_poincareRot
theorem wignerMassiveL2Rep_boostZ_continuous {m : ℝ} (hm : 0 < m) (n : ℕ) (ψ : WignerMassiveL2 m n) : Continuous fun η : ℝ => wignerMassiveL2Rep hm n (poincareRot (boostZ η)) ψ := (wignerMassiveL2Rep_boost_continuous hm n ψ).comp continuous_boostZ
theorem wignerMassiveL2Rep_rotZ_continuous {m : ℝ} (hm : 0 < m) (n : ℕ) (ψ : WignerMassiveL2 m n) : Continuous fun θ : ℝ => wignerMassiveL2Rep hm n (poincareRot (rotZ θ)) ψ := (wignerMassiveL2Rep_boost_continuous hm n ψ).comp continuous_rotZ

/-! ### Section 4: Massless Slit Complement, Cocycle Continuity & Full Strong Continuity -/

/-- Open slit complement `ℝ³ \ {(0, 0, q₂) | q₂ ≤ 0}` where the massless boost section is continuous. -/
def nullRegOpen : Set (Fin 3 → ℝ) := {q : Fin 3 → ℝ | ¬ (q 0 = 0 ∧ q 1 = 0 ∧ q 2 ≤ 0)}
theorem nullRegOpen_iff (q : Fin 3 → ℝ) : q ∈ nullRegOpen ↔ 0 < lightConeEnergy q + q 2 := by
  have hge : 0 ≤ lightConeEnergy q + q 2 := by
    have : q 2 ^ 2 ≤ lightConeEnergy q ^ 2 := by rw [lightConeEnergy_sq, Fin.sum_univ_three]; nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
    nlinarith [lightConeEnergy_nonneg q, sq_nonneg (lightConeEnergy q + q 2)]
  refine ⟨fun hreg => ?_, fun hpos ⟨h0, h1, h2⟩ => ?_⟩
  · by_contra hle; push Not at hle
    have hsq : q 0 ^ 2 + q 1 ^ 2 = 0 := by have := lightConeEnergy_sq q; rw [show lightConeEnergy q = -q 2 by linarith, Fin.sum_univ_three] at this; linarith
    exact hreg ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]),
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]), by linarith [lightConeEnergy_nonneg q]⟩
  · have hE : lightConeEnergy q = -q 2 := by
      rw [lightConeEnergy, Fin.sum_univ_three, h0, h1]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      rw [Real.sqrt_sq_eq_abs, abs_of_nonpos h2]
    linarith
lemma ne_zero_of_mem_nullRegOpen {q : Fin 3 → ℝ} (hq : q ∈ nullRegOpen) : q ≠ 0 := fun h0 => hq ⟨by simp [h0], by simp [h0], by simp [h0]⟩
theorem isOpen_nullRegOpen : IsOpen nullRegOpen := by
  rw [show nullRegOpen = {q : Fin 3 → ℝ | 0 < lightConeEnergy q + q 2} from Set.ext nullRegOpen_iff]
  exact isOpen_lt continuous_const (continuous_lightConeEnergy.add (continuous_apply 2))
theorem lorentzNullMeasure_compl_nullRegOpen : lorentzNullMeasure nullRegOpenᶜ = 0 := by
  have hsub : nullRegOpenᶜ ⊆ Set.univ.pi (fun i : Fin 3 => if i = 0 then ({0} : Set ℝ) else Set.univ) := fun q hq i _ => by
    have hmem : q 0 = 0 ∧ q 1 = 0 ∧ q 2 ≤ 0 := by simpa [nullRegOpen] using hq
    fin_cases i <;> simp [hmem.1]
  have hvol : (volume : Measure (Fin 3 → ℝ)) (Set.univ.pi fun i : Fin 3 => if i = 0 then ({0} : Set ℝ) else Set.univ) = 0 := by
    rw [volume_pi, Measure.pi_pi, Fin.prod_univ_three]; simp
  exact measure_mono_null hsub (withDensity_absolutelyContinuous _ _ hvol)
private lemma ae_mem_nullRegOpen : ∀ᵐ q ∂lorentzNullMeasure, q ∈ nullRegOpen := by rw [ae_iff]; exact lorentzNullMeasure_compl_nullRegOpen

theorem continuous_boostSpatialNull_joint : Continuous fun p : SL2C × (Fin 3 → ℝ) => boostSpatialNull p.1 p.2 :=
  continuous_pi fun i => by
    have hΛ (μ ν : Fin 4) : Continuous fun p : SL2C × (Fin 3 → ℝ) => lorentzMat p.1 μ ν :=
      ((continuous_apply ν).comp ((continuous_apply μ).comp continuous_lorentzMat)).comp continuous_fst
    simp_rw [boostSpatialNull_apply _ _ i]
    exact ((hΛ i.succ 0).mul (continuous_lightConeEnergy.comp continuous_snd)).add
      (continuous_finsetSum _ fun j _ => (hΛ i.succ j.succ).mul ((continuous_apply j).comp continuous_snd))
/-- Open regular domain `{(A, q) | q ∈ nullRegOpen ∧ A · q ∈ nullRegOpen}` for `wignerPhaseCircle`. -/
def nullWignerOpen : Set (SL2C × (Fin 3 → ℝ)) := {p | p.2 ∈ nullRegOpen ∧ boostSpatialNull p.1 p.2 ∈ nullRegOpen}
theorem isOpen_nullWignerOpen : IsOpen nullWignerOpen :=
  (isOpen_nullRegOpen.preimage continuous_snd).inter (isOpen_nullRegOpen.preimage continuous_boostSpatialNull_joint)
private lemma continuous_masslessBoost_on_nullRegOpen :
    Continuous fun q : nullRegOpen => masslessBoost (lightConeChart q.1 (ne_zero_of_mem_nullRegOpen q.2)) :=
  continuous_induced_rng.mpr <| by
    have hc (i : Fin 3) : Continuous fun q : nullRegOpen => q.1 i := (continuous_apply i).comp continuous_subtype_val
    have hα_pos (q : nullRegOpen) : 0 < Real.sqrt ((lightConeEnergy q.1 + q.1 2) / 2) := Real.sqrt_pos.mpr (half_pos ((nullRegOpen_iff q.1).mp q.2))
    have hα : Continuous fun q : nullRegOpen => (Real.sqrt ((lightConeEnergy q.1 + q.1 2) / 2) : ℂ) :=
      Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (((continuous_lightConeEnergy.comp continuous_subtype_val).add (hc 2)).div_const 2))
    change Continuous fun q : nullRegOpen => (masslessBoost (lightConeChart q.1 (ne_zero_of_mem_nullRegOpen q.2))).1
    rw [show (fun q : nullRegOpen => (masslessBoost (lightConeChart q.1 (ne_zero_of_mem_nullRegOpen q.2))).1) =
        fun q => !![(Real.sqrt ((lightConeEnergy q.1 + q.1 2) / 2) : ℂ), 0;
          ((q.1 0 : ℂ) + (q.1 1 : ℂ) * I) / (2 * (Real.sqrt ((lightConeEnergy q.1 + q.1 2) / 2) : ℂ)),
          (Real.sqrt ((lightConeEnergy q.1 + q.1 2) / 2) : ℂ)⁻¹] from
      funext fun q => by simp [masslessBoost, lightConeChart, lightConeVec, (nullRegOpen_iff q.1).mp q.2]]
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;>
      [exact hα; exact continuous_const;
       exact ((Complex.continuous_ofReal.comp (hc 0)).add ((Complex.continuous_ofReal.comp (hc 1)).mul continuous_const)).div
         (continuous_const.mul hα) fun q => mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (hα_pos q).ne');
       exact hα.inv₀ fun q => Complex.ofReal_ne_zero.mpr (hα_pos q).ne']
/-- Joint continuity of the massless Wigner `U(1)` phase cocycle on the open domain `nullWignerOpen`. -/
theorem continuous_wignerPhaseCircle_on_nullWignerOpen :
    Continuous fun p : nullWignerOpen => wignerPhaseCircle p.1.1 (lightConeChart p.1.2 (ne_zero_of_mem_nullRegOpen p.2.1)) :=
  continuous_induced_rng.mpr <| by
    let f₁ : nullWignerOpen → nullRegOpen := fun p => ⟨p.1.2, p.2.1⟩
    let f₂ : nullWignerOpen → nullRegOpen := fun p => ⟨boostSpatialNull p.1.1 p.1.2, p.2.2⟩
    have hL₁ := continuous_masslessBoost_on_nullRegOpen.comp (continuous_induced_rng.mpr (continuous_snd.comp continuous_subtype_val) : Continuous f₁)
    have hL₂ := continuous_masslessBoost_on_nullRegOpen.comp (continuous_induced_rng.mpr (continuous_boostSpatialNull_joint.comp continuous_subtype_val) : Continuous f₂)
    have hW : Continuous fun p : nullWignerOpen => (masslessWigner p.1.1 (lightConeChart p.1.2 (ne_zero_of_mem_nullRegOpen p.2.1))).1 :=
      (continuous_subtype_val.comp (((continuous_inv.comp hL₂).mul (continuous_fst.comp continuous_subtype_val)).mul hL₁)).congr fun p => by
        change ((masslessBoost (lightConeChart (boostSpatialNull p.1.1 p.1.2) (ne_zero_of_mem_nullRegOpen p.2.2)))⁻¹ * p.1.1 *
          masslessBoost (lightConeChart p.1.2 (ne_zero_of_mem_nullRegOpen p.2.1))).1 = _
        simp only [masslessWigner]; rw [lightConeChart_boostSpatialNull p.1.1 (ne_zero_of_mem_nullRegOpen p.2.1)]
    exact (continuous_apply (0 : Fin 2)).comp ((continuous_apply (0 : Fin 2)).comp hW)

private lemma integrable_abs_inv_sqrt_mul_exp : Integrable fun x : ℝ => |x| ^ (-(1 / 2 : ℝ)) * Real.exp (-1 * x ^ 2) := by
  have hpos' : IntegrableOn (fun x : ℝ => |x| ^ (-(1 / 2 : ℝ)) * Real.exp (-1 * x ^ 2)) (Set.Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1) (by norm_num : (-1 : ℝ) < -(1 / 2))).congr_fun
      (fun x hx => by rw [abs_of_pos (Set.mem_Ioi.mp hx)]) measurableSet_Ioi
  rw [← integrableOn_univ, ← Set.Iio_union_Ici (a := (0 : ℝ)), integrableOn_union, integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hpos'⟩; rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding]
  simpa only [Function.comp_def, abs_neg, neg_sq, Set.neg_preimage, Set.neg_Iio, neg_zero] using hpos'
private lemma integrable_invNullEnergyDensity_mul_gauss :
    Integrable (fun q : Fin 3 → ℝ => invNullEnergyDensity q * Real.exp (-(∑ i : Fin 3, q i ^ 2))) volume := by
  let g : Fin 3 → ℝ → ℝ := fun i x => if i = 2 then Real.exp (-1 * x ^ 2) else |x| ^ (-(1 / 2 : ℝ)) * Real.exp (-1 * x ^ 2)
  have hg_int : Integrable (fun q : Fin 3 → ℝ => (1 / 2 : ℝ) * ∏ i : Fin 3, g i (q i)) volume := by
    refine Integrable.const_mul ?_ (1 / 2 : ℝ); rw [volume_pi]
    exact Integrable.fin_nat_prod (μ := fun _ : Fin 3 => (volume : Measure ℝ)) (f := g) fun i => by
      fin_cases i <;> [exact integrable_abs_inv_sqrt_mul_exp; exact integrable_abs_inv_sqrt_mul_exp; exact integrable_exp_neg_mul_sq (by norm_num)]
  have hcoord (j : Fin 3) : (volume : Measure (Fin 3 → ℝ)) {q : Fin 3 → ℝ | q j = 0} = 0 := by
    rw [show {q : Fin 3 → ℝ | q j = 0} = Set.univ.pi (fun i : Fin 3 => if i = j then ({0} : Set ℝ) else Set.univ) by
      ext q; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
      exact ⟨fun h i => by split_ifs with hij <;> [exact hij ▸ h; trivial], fun h => by simpa using h j⟩, volume_pi, Measure.pi_pi, Fin.prod_univ_three]
    fin_cases j <;> simp
  refine hg_int.mono' (measurable_invNullEnergyDensity.aestronglyMeasurable.mul
    (Real.continuous_exp.comp (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).neg).aestronglyMeasurable) ?_
  filter_upwards [compl_mem_ae_iff.mpr (hcoord 0), compl_mem_ae_iff.mpr (hcoord 1)] with q h0 h1
  have hq : q ≠ 0 := fun h => h0 (by simp [h]); have hE_pos : 0 < lightConeEnergy q := lightConeEnergy_pos hq
  have ha0 : 0 < |q 0| := abs_pos.mpr h0; have ha1 : 0 < |q 1| := abs_pos.mpr h1
  have hle (i : Fin 3) : |q i| ≤ lightConeEnergy q := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun j => q j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have hinv_le : (lightConeEnergy q)⁻¹ ≤ |q 0| ^ (-(1 / 2 : ℝ)) * |q 1| ^ (-(1 / 2 : ℝ)) := by
    rw [Real.rpow_neg ha0.le, Real.rpow_neg ha1.le, ← mul_inv]
    refine inv_anti₀ (mul_pos (Real.rpow_pos_of_pos ha0 _) (Real.rpow_pos_of_pos ha1 _)) ?_
    calc |q 0| ^ (1 / 2 : ℝ) * |q 1| ^ (1 / 2 : ℝ) ≤ lightConeEnergy q ^ (1 / 2 : ℝ) * lightConeEnergy q ^ (1 / 2 : ℝ) :=
          mul_le_mul (Real.rpow_le_rpow ha0.le (hle 0) (by norm_num)) (Real.rpow_le_rpow ha1.le (hle 1) (by norm_num)) (Real.rpow_nonneg ha1.le _) (Real.rpow_nonneg hE_pos.le _)
      _ = lightConeEnergy q := by rw [← Real.rpow_add hE_pos]; norm_num
  rw [Real.norm_of_nonneg (mul_nonneg (invNullEnergyDensity_nonneg q) (Real.exp_pos _).le), Fin.prod_univ_three,
    show Real.exp (-(∑ i : Fin 3, q i ^ 2)) = Real.exp (-1 * q 0 ^ 2) * Real.exp (-1 * q 1 ^ 2) * Real.exp (-1 * q 2 ^ 2) by rw [Fin.sum_univ_three, ← Real.exp_add, ← Real.exp_add]; congr 1; ring]
  simp only [invNullEnergyDensity, hq, ↓reduceIte, g, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte]
  have hmul_le := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le (by norm_num : (0 : ℝ) ≤ 1 / 2))
    (show 0 ≤ Real.exp (-1 * q 0 ^ 2) * Real.exp (-1 * q 1 ^ 2) * Real.exp (-1 * q 2 ^ 2) by positivity)
  linarith [show 1 / (2 * lightConeEnergy q) * (Real.exp (-1 * q 0 ^ 2) * Real.exp (-1 * q 1 ^ 2) * Real.exp (-1 * q 2 ^ 2)) =
    (1 / 2 : ℝ) * (lightConeEnergy q)⁻¹ * (Real.exp (-1 * q 0 ^ 2) * Real.exp (-1 * q 1 ^ 2) * Real.exp (-1 * q 2 ^ 2)) by ring]
theorem lorentzNullMeasure_isLocallyFinite : IsLocallyFiniteMeasure lorentzNullMeasure := by
  refine ⟨fun q₀ => ⟨Metric.ball q₀ 1, Metric.ball_mem_nhds q₀ zero_lt_one, ?_⟩⟩
  rw [lorentzNullMeasure, withDensity_apply _ Metric.isOpen_ball.measurableSet]; set C : ℝ := Real.exp (3 * (‖q₀‖ + 1) ^ 2)
  have hle : ∀ q ∈ Metric.ball q₀ 1, ENNReal.ofReal (invNullEnergyDensity q) ≤
      ENNReal.ofReal C * ENNReal.ofReal (invNullEnergyDensity q * Real.exp (-(∑ i : Fin 3, q i ^ 2))) := fun q hq => by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]; refine ENNReal.ofReal_le_ofReal ?_
    have hnorm : ‖q‖ ≤ ‖q₀‖ + 1 := by
      have hd : ‖q - q₀‖ < 1 := by simpa [dist_eq_norm] using Metric.mem_ball.mp hq
      have := norm_add_le (q - q₀) q₀; rw [sub_add_cancel] at this; linarith
    have hsum : ∑ i : Fin 3, q i ^ 2 ≤ 3 * (‖q₀‖ + 1) ^ 2 := by
      have hc (i : Fin 3) : q i ^ 2 ≤ (‖q₀‖ + 1) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((show |q i| ≤ ‖q‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm q i).trans hnorm) 2
      rw [Fin.sum_univ_three]; linarith [hc 0, hc 1, hc 2]
    have h1 : 1 ≤ C * Real.exp (-(∑ i : Fin 3, q i ^ 2)) := by
      rw [show C * Real.exp (-(∑ i : Fin 3, q i ^ 2)) = Real.exp (3 * (‖q₀‖ + 1) ^ 2 - ∑ i : Fin 3, q i ^ 2) by simp only [C, ← Real.exp_add, sub_eq_add_neg]]
      exact Real.one_le_exp (by linarith)
    nlinarith [invNullEnergyDensity_nonneg q]
  have hmeas_rhs : Measurable fun q : Fin 3 → ℝ => ENNReal.ofReal (invNullEnergyDensity q * Real.exp (-(∑ i : Fin 3, q i ^ 2))) :=
    (measurable_invNullEnergyDensity.mul (Real.continuous_exp.comp (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).neg).measurable).ennreal_ofReal
  calc ∫⁻ q in Metric.ball q₀ 1, ENNReal.ofReal (invNullEnergyDensity q) ∂volume
      ≤ ∫⁻ q in Metric.ball q₀ 1, ENNReal.ofReal C * ENNReal.ofReal (invNullEnergyDensity q * Real.exp (-(∑ i : Fin 3, q i ^ 2))) ∂volume := setLIntegral_mono' Metric.isOpen_ball.measurableSet hle
    _ = ENNReal.ofReal C * ∫⁻ q in Metric.ball q₀ 1, ENNReal.ofReal (invNullEnergyDensity q * Real.exp (-(∑ i : Fin 3, q i ^ 2))) ∂volume := lintegral_const_mul (ENNReal.ofReal C) hmeas_rhs
    _ ≤ ENNReal.ofReal C * ∫⁻ q, ENNReal.ofReal (invNullEnergyDensity q * Real.exp (-(∑ i : Fin 3, q i ^ 2))) ∂volume := by gcongr; exact Measure.restrict_le_self
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_of_le_of_lt (lintegral_mono fun q => by
        rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (invNullEnergyDensity_nonneg q) (Real.exp_pos _).le)]) integrable_invNullEnergyDensity_mul_gauss.hasFiniteIntegral)
theorem lorentzNullMeasure_regular : lorentzNullMeasure.Regular :=
  have : IsLocallyFiniteMeasure lorentzNullMeasure := lorentzNullMeasure_isLocallyFinite
  Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
private def nullSlitDist (q : Fin 3 → ℝ) : ℝ := max |q 0| (max |q 1| (max 0 (q 2)))
private lemma continuous_nullSlitDist : Continuous nullSlitDist :=
  ((continuous_apply 0).abs).max (((continuous_apply 1).abs).max (continuous_const.max (continuous_apply 2)))
private lemma nullSlitDist_pos_iff (q : Fin 3 → ℝ) : 0 < nullSlitDist q ↔ q ∈ nullRegOpen := by
  simp only [nullSlitDist, nullRegOpen, Set.mem_ofPred_eq, lt_max_iff, abs_pos, lt_self_iff_false, false_or]
  by_cases h0 : q 0 = 0 <;> by_cases h1 : q 1 = 0 <;> simp [h0, h1, not_le]
/-- Density of compactly supported continuous functions supported inside `nullRegOpen` in `WignerMasslessL2`. -/
theorem exists_hasCompactSupport_subset_nullRegOpen_dist_lt (ψ : WignerMasslessL2) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : (Fin 3 → ℝ) → ℂ) (hf_mem : MemLp f 2 lorentzNullMeasure), HasCompactSupport f ∧ tsupport f ⊆ nullRegOpen ∧ Continuous f ∧ ‖ψ - hf_mem.toLp f‖ < ε := by
  have : lorentzNullMeasure.Regular := lorentzNullMeasure_regular
  obtain ⟨g, hg_supp, hg_dist, hg_cont, hg_mem⟩ :=
    (Lp.memLp ψ).exists_hasCompactSupport_eLpNorm_sub_le (by simp) (by simp [half_pos hε] : ENNReal.ofReal (ε / 2) ≠ 0)
  have hψg : ‖ψ - hg_mem.toLp g‖ ≤ ε / 2 := by
    have hnorm : ‖ψ - hg_mem.toLp g‖ = (eLpNorm ((ψ : (Fin 3 → ℝ) → ℂ) - g) 2 lorentzNullMeasure).toReal := by
      rw [Lp.norm_def]; congr 1; refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ψ (hg_mem.toLp g), hg_mem.coeFn_toLp] with q hsub hto; rw [hsub, Pi.sub_apply, hto]; rfl
    rw [hnorm]; exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_dist).trans_eq (ENNReal.toReal_ofReal (half_pos hε).le)
  let χ : ℕ → (Fin 3 → ℝ) → ℝ := fun k q => max 0 (min 1 (2 * ((k : ℝ) + 1) * nullSlitDist q - 1))
  let h : ℕ → (Fin 3 → ℝ) → ℂ := fun k q => (χ k q : ℂ) * g q
  have hχ_b (k : ℕ) (q : Fin 3 → ℝ) : 0 ≤ χ k q ∧ χ k q ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hh_cont (k : ℕ) : Continuous (h k) := (Complex.continuous_ofReal.comp
    (continuous_const.max (continuous_const.min ((continuous_const.mul continuous_nullSlitDist).sub continuous_const)))).mul hg_cont
  have hh_mem (k : ℕ) : MemLp (h k) 2 lorentzNullMeasure := hg_mem.mono (hh_cont k).aestronglyMeasurable (ae_of_all _ fun q => by
    simp only [h, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hχ_b k q).1]; exact mul_le_of_le_one_left (norm_nonneg _) (hχ_b k q).2)
  have hh_tend : Filter.Tendsto (fun k => ∫ q, ‖h k q - g q‖ ^ 2 ∂lorentzNullMeasure) Filter.atTop (nhds 0) := by
    have hint : Integrable (fun q => ‖g q‖ ^ 2) lorentzNullMeasure := ((L2.integrable_inner (𝕜 := ℂ) (hg_mem.toLp g) (hg_mem.toLp g)).re).congr (by
      filter_upwards [hg_mem.coeFn_toLp] with q hq; simp only [hq, inner_self_eq_norm_sq_to_K, RCLike.re_eq_complex_re, Complex.coe_algebraMap]; norm_cast)
    have hlim : ∀ᵐ q ∂lorentzNullMeasure, Filter.Tendsto (fun k => ‖h k q - g q‖ ^ 2) Filter.atTop (nhds 0) := by
      filter_upwards [ae_mem_nullRegOpen] with q hq
      have hpos : 0 < nullSlitDist q := (nullSlitDist_pos_iff q).mpr hq; obtain ⟨N, hN⟩ := exists_nat_gt (1 / nullSlitDist q)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk => ?_
      have hNk : (N : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hk
      have hge : 1 ≤ 2 * ((k : ℝ) + 1) * nullSlitDist q - 1 := by have := (div_lt_iff₀ hpos).mp (lt_of_lt_of_le hN hNk); linarith
      simp [h, χ, min_eq_left hge]
    simpa using tendsto_integral_of_dominated_convergence (fun q => ‖g q‖ ^ 2) (fun k => (((hh_cont k).sub hg_cont).norm.pow 2).aestronglyMeasurable) hint
      (fun k => ae_of_all _ fun q => by
        dsimp only [Pi.pow_apply, Pi.sub_apply]
        rw [Real.norm_of_nonneg (sq_nonneg _), show h k q - g q = ((χ k q - 1 : ℝ) : ℂ) * g q by simp [h]; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        have habs : |χ k q - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [(hχ_b k q).1, (hχ_b k q).2]
        exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [abs_nonneg (χ k q - 1)])) hlim
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp hh_tend ((ε / 2) ^ 2) (by positivity)
  have hgh : ‖hg_mem.toLp g - (hh_mem k).toLp (h k)‖ < ε / 2 := by
    have hsq : ‖hg_mem.toLp g - (hh_mem k).toLp (h k)‖ ^ 2 = ∫ q, ‖h k q - g q‖ ^ 2 ∂lorentzNullMeasure := by
      rw [l2_norm_sq_eq_integral]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hg_mem.toLp g) ((hh_mem k).toLp (h k)), hg_mem.coeFn_toLp, (hh_mem k).coeFn_toLp] with q hsub h1 h2; rw [hsub, Pi.sub_apply, h1, h2, norm_sub_rev]
    have hlt : ‖hg_mem.toLp g - (hh_mem k).toLp (h k)‖ ^ 2 < (ε / 2) ^ 2 := by
      have hk' := hk k le_rfl; rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hk'; rwa [hsq]
    nlinarith [norm_nonneg (hg_mem.toLp g - (hh_mem k).toLp (h k)), half_pos hε]
  refine ⟨h k, hh_mem k, hg_supp.mul_left, ?_, hh_cont k, ?_⟩
  · refine (closure_minimal (fun q hq => ?_) (isClosed_le continuous_const continuous_nullSlitDist)).trans
      fun q hq => (nullSlitDist_pos_iff q).mp (lt_of_lt_of_le (by positivity : (0 : ℝ) < 1 / (2 * ((k : ℝ) + 1))) hq)
    change 1 / (2 * ((k : ℝ) + 1)) ≤ nullSlitDist q; by_contra hlt; push Not at hlt
    have hle : 2 * ((k : ℝ) + 1) * nullSlitDist q - 1 ≤ 0 := by have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((k : ℝ) + 1))).mp hlt; linarith
    exact hq (by simp [h, χ, min_eq_right (hle.trans zero_le_one), max_eq_left hle])
  · have := norm_add_le (ψ - hg_mem.toLp g) (hg_mem.toLp g - (hh_mem k).toLp (h k)); rw [sub_add_sub_cancel] at this; linarith
private lemma continuous_circle_coe_zpow (k : ℤ) : Continuous fun z : Circle => ((z ^ k : Circle) : ℂ) := by
  have hcoe : Continuous fun z : Circle => (z : ℂ) := continuous_subtype_val
  cases k with
  | ofNat n => exact (hcoe.pow n).congr fun z => by simp
  | negSucc n => exact ((hcoe.pow (n + 1)).inv₀ fun z => pow_ne_zero _ (Circle.coe_ne_zero z)).congr fun z => by simp [zpow_negSucc]
/-- **Full Strong Continuity of Massless Helicity-`(k/2)` Wigner `L²` Representations on `PoincareCover`.** -/
theorem wignerMasslessL2Rep_continuous (k : ℤ) (ψ : WignerMasslessL2) : Continuous fun g : PoincareCover => wignerMasslessL2Rep k g ψ := by
  classical
  have : IsLocallyFiniteMeasure lorentzNullMeasure := lorentzNullMeasure_isLocallyFinite
  refine continuous_of_dense_tendsto_one (wignerMasslessL2Rep k) (fun χ _ hε => ?_) ψ
  obtain ⟨f, hf_mem, hf_supp, _, hf_cont, hdist⟩ := exists_hasCompactSupport_subset_nullRegOpen_dist_lt χ hε
  refine ⟨hf_mem.toLp f, hdist, tendsto_one_of_compact_dominated boostSpatialNull continuous_boostSpatialNull_joint
    (fun q => by simp) (fun A q => by rw [← Function.comp_apply (f := boostSpatialNull A), ← boostSpatialNull_mul, mul_inv_cancel, boostSpatialNull_one]; rfl)
    (fun g q v => wignerMasslessMultiplier k g q * v) (fun g q v => by rw [norm_mul, wignerMasslessMultiplier_norm, one_mul])
    (fun g => wignerMasslessL2Rep k g) hf_supp hf_cont hf_mem (fun g => by
      filter_upwards [wignerMasslessL2Op_coeFn k g (hf_mem.toLp f),
        (measurePreserving_boostSpatialNull g.rot⁻¹).quasiMeasurePreserving.ae_eq_comp hf_mem.coeFn_toLp] with q hop hcomp
      change (wignerMasslessL2Op k g (hf_mem.toLp f)) q = _; rw [hop]; exact congr_arg _ hcomp)
    (fun g hg => by
      filter_upwards [ae_mem_nullRegOpen] with q hq
      have hq0 : q ≠ 0 := ne_zero_of_mem_nullRegOpen hq
      have hrot_tend : Filter.Tendsto (fun n => (g n).rot) Filter.atTop (nhds 1) := continuous_poincareCover_rot.continuousAt.tendsto.comp hg
      have hq_inv_tend : Filter.Tendsto (fun n => boostSpatialNull (g n).rot⁻¹ q) Filter.atTop (nhds q) := by
        simpa [Function.comp_def] using (continuous_boostSpatialNull_joint.comp (continuous_inv.prodMk continuous_const)).continuousAt.tendsto.comp hrot_tend
      have hev_reg : ∀ᶠ n in Filter.atTop, boostSpatialNull (g n).rot⁻¹ q ∈ nullRegOpen := hq_inv_tend.eventually (isOpen_nullRegOpen.mem_nhds hq)
      have hpair_mem : (1, q) ∈ nullWignerOpen := ⟨hq, by simpa using hq⟩
      have hphase_tend : Filter.Tendsto (fun n => ((wignerPhaseCircle (g n).rot (lightConeChart (boostSpatialNull (g n).rot⁻¹ q) (boostSpatialNull_ne_zero (g n).rot⁻¹ hq0)) ^ k : Circle) : ℂ)) Filter.atTop (nhds 1) := by
        let Φ : nullWignerOpen → ℂ := fun p => ((wignerPhaseCircle p.1.1 (lightConeChart p.1.2 (ne_zero_of_mem_nullRegOpen p.2.1)) ^ k : Circle) : ℂ)
        have hΦ_cont : Continuous Φ := (continuous_circle_coe_zpow k).comp continuous_wignerPhaseCircle_on_nullWignerOpen
        have hev_pair : ∀ᶠ n in Filter.atTop, ((g n).rot, boostSpatialNull (g n).rot⁻¹ q) ∈ nullWignerOpen := by
          filter_upwards [hev_reg] with n hn; refine ⟨hn, ?_⟩; change boostSpatialNull (g n).rot (boostSpatialNull (g n).rot⁻¹ q) ∈ nullRegOpen
          rwa [← Function.comp_apply (f := boostSpatialNull (g n).rot), ← boostSpatialNull_mul, mul_inv_cancel, boostSpatialNull_one, id_eq]
        have hcont_at : ContinuousWithinAt (fun p : SL2C × (Fin 3 → ℝ) => if hp : p ∈ nullWignerOpen then Φ ⟨p, hp⟩ else 1) nullWignerOpen (1, q) := by
          rw [continuousWithinAt_iff_continuousAt_domRestrict _ hpair_mem]; exact (hΦ_cont.congr fun p => by simp [Set.domRestrict, p.2]).continuousAt
        have ht := hcont_at.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hrot_tend.prodMk_nhds hq_inv_tend) hev_pair)
        simp only [Function.comp_def, hpair_mem, ↓reduceDIte, show Φ ⟨(1, q), hpair_mem⟩ = 1 by simp [Φ, wignerPhaseCircle_one]] at ht
        exact ht.congr' (by filter_upwards [hev_pair] with n hp; simp [hp, Φ])
      have hexp_tend : Filter.Tendsto (fun n => Complex.exp (I * (minkDot (g n).trans (lightConeChart q hq0).1 : ℂ))) Filter.atTop (nhds 1) := by
        have hc : Continuous fun h : PoincareCover => Complex.exp (I * (minkDot h.trans (lightConeChart q hq0).1 : ℂ)) :=
          Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_minkDot_joint.comp (continuous_poincareCover_trans.prodMk continuous_const))))
        simpa [Function.comp_def, show (1 : PoincareCover).trans = 0 from rfl, minkDot_zero_left] using hc.continuousAt.tendsto.comp hg
      have hmul_tend : Filter.Tendsto (fun n => wignerMasslessMultiplier k (g n) q) Filter.atTop (nhds 1) := by
        simpa only [wignerMasslessMultiplier, hq0, ↓reduceDIte, mul_one] using hexp_tend.mul hphase_tend
      simpa [sub_self] using ((hmul_tend.mul (hf_cont.continuousAt.tendsto.comp hq_inv_tend)).sub (tendsto_const_nhds (x := f q))).norm.pow 2)⟩
theorem wignerMasslessL2Rep_boost_continuous (k : ℤ) (ψ : WignerMasslessL2) : Continuous fun A : SL2C => wignerMasslessL2Rep k (poincareRot A) ψ := (wignerMasslessL2Rep_continuous k ψ).comp continuous_poincareRot
theorem wignerMasslessL2Rep_boostZ_continuous (k : ℤ) (ψ : WignerMasslessL2) : Continuous fun η : ℝ => wignerMasslessL2Rep k (poincareRot (boostZ η)) ψ := (wignerMasslessL2Rep_boost_continuous k ψ).comp continuous_boostZ
theorem wignerMasslessL2Rep_rotZ_continuous (k : ℤ) (ψ : WignerMasslessL2) : Continuous fun θ : ℝ => wignerMasslessL2Rep k (poincareRot (rotZ θ)) ψ := (wignerMasslessL2Rep_boost_continuous k ψ).comp continuous_rotZ

/-! ### Section 5: Master Summary Theorem -/
/-- **Master Theorem:** Full strong continuity of massive spin-`j` and massless helicity-`(k/2)` Wigner `L²` representations on `PoincareCover`. -/
theorem wigner_l2_strong_continuity_master {m : ℝ} (hm : 0 < m) (n : ℕ) (k : ℤ) :
    IsTopologicalGroup PoincareCover ∧ (Continuous fun p : SL2C × (Fin 3 → ℝ) => boostSpatial hm p.1 p.2) ∧
    (Continuous fun p : SL2C × (Fin 3 → ℝ) => wignerRotSU2 hm p.1 (massShellChart hm p.2)) ∧
    (Continuous fun p : PoincareCover × (Fin 3 → ℝ) => (wignerFiberUnitary hm n p.1 p.2).toContinuousLinearMap) ∧
    (∀ ψ : WignerMassiveL2 m n, Continuous fun g : PoincareCover => wignerMassiveL2Rep hm n g ψ) ∧
    (∀ ψ : WignerMassiveL2 m n, Continuous fun A : SL2C => wignerMassiveL2Rep hm n (poincareRot A) ψ) ∧
    (∀ ψ : WignerMassiveL2 m n, Continuous fun η : ℝ => wignerMassiveL2Rep hm n (poincareRot (boostZ η)) ψ) ∧
    (∀ ψ : WignerMassiveL2 m n, Continuous fun θ : ℝ => wignerMassiveL2Rep hm n (poincareRot (rotZ θ)) ψ) ∧
    lorentzNullMeasure nullRegOpenᶜ = 0 ∧ (Continuous fun p : nullWignerOpen => wignerPhaseCircle p.1.1 (lightConeChart p.1.2 (ne_zero_of_mem_nullRegOpen p.2.1))) ∧
    (∀ ψ : WignerMasslessL2, Continuous fun g : PoincareCover => wignerMasslessL2Rep k g ψ) ∧
    (∀ ψ : WignerMasslessL2, Continuous fun A : SL2C => wignerMasslessL2Rep k (poincareRot A) ψ) ∧
    (∀ ψ : WignerMasslessL2, Continuous fun η : ℝ => wignerMasslessL2Rep k (poincareRot (boostZ η)) ψ) ∧
    (∀ ψ : WignerMasslessL2, Continuous fun θ : ℝ => wignerMasslessL2Rep k (poincareRot (rotZ θ)) ψ) :=
  ⟨inferInstance, continuous_boostSpatial_joint hm, continuous_wignerRotSU2_joint hm, continuous_wignerFiberUnitary_joint hm n,
   wignerMassiveL2Rep_continuous hm n, wignerMassiveL2Rep_boost_continuous hm n, wignerMassiveL2Rep_boostZ_continuous hm n,
   wignerMassiveL2Rep_rotZ_continuous hm n, lorentzNullMeasure_compl_nullRegOpen, continuous_wignerPhaseCircle_on_nullWignerOpen,
   wignerMasslessL2Rep_continuous k, wignerMasslessL2Rep_boost_continuous k, wignerMasslessL2Rep_boostZ_continuous k, wignerMasslessL2Rep_rotZ_continuous k⟩
end
end EverythingIsALie.Spacetime.Wigner