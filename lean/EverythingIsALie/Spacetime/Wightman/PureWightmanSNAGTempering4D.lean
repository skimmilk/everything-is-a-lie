/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wightman.PureWightmanSNAGDensity4D
import EverythingIsALie.Spacetime.Wightman.RealKallenLehmann2Pt

/-!
# Pure 4D Wightman Field Axioms, SNAG 2-Point Pairing, and Laplace Tempering

Defines the textbook pure 4D Wightman axioms (`PureWightmanField4D`, `PureOpSpacelikeComm`,
`PureOpSpacelikeAnticomm`) with zero spectral-data, extended-tube, or 2-point locality axioms, and
derives directly from SNAG + Schwartz continuity + translation covariance:
1. Rescaled 4D Schwartz Gaussians `gaussScale hR` with polynomial seminorm growth and uniform
   Fourier lower bounds on `closedBall 0 R`.
2. Translation smearing `smearTrans` and exact momentum-space 2-point inner products
   (`snag_twoPoint_inner`).
3. Polynomial ball growth → Laplace tempering (`snag_tempered`).
-/

namespace EverythingIsALie.Spacetime.Wightman

open EverythingIsALie.Spacetime.Symmetries EverythingIsALie.Spacetime.Wigner EverythingIsALie.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology Metric Function
open _root_.Complex hiding eta
open scoped ENNReal InnerProductSpace Matrix

noncomputable section

/-! ### Section 1: Textbook Pure 4D Wightman Field Axioms -/

/-- Textbook pure 4D Wightman quantum field transforming in `ρ : SpinorRep d` on a complex Hilbert
space `H`, assuming only the SNAG forward-cone spectral condition, invariant unit vacuum, dense
Poincaré-invariant domain, `ℂ`-linear adjoint-paired covariant field operators, and Schwartz
continuity on the vacuum (temperedness). -/
structure PureWightmanField4D {d : ℕ} (ρ : SpinorRep d) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] where
  U : PoincareCover →* (H →ₗᵢ[ℂ] H)
  U_trans_cont : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ
  spectral_condition : (snagCovariantMomentumPVM U U_trans_cont).E ClosedForwardCone = 1
  Ω : H
  Ω_norm : ‖Ω‖ = 1
  Ω_inv : ∀ g : PoincareCover, U g Ω = Ω
  domain : Submodule ℂ H
  domain_dense : Dense (domain : Set H)
  Ω_mem_domain : Ω ∈ domain
  domain_poincare_inv : ∀ (g : PoincareCover) {ψ : H}, ψ ∈ domain → U g ψ ∈ domain
  field : Fin d → TestFn4D →ₗ[ℂ] (domain →ₗ[ℂ] domain)
  fieldAdj : Fin d → TestFn4D →ₗ[ℂ] (domain →ₗ[ℂ] domain)
  field_adj_inner : ∀ (α : Fin d) (f : TestFn4D) (ψ χ : domain),
    ⟪(field α f ψ : H), (χ : H)⟫_ℂ = ⟪(ψ : H), (fieldAdj α (conjTestFn f) χ : H)⟫_ℂ
  poincare_covariant : ∀ (g : PoincareCover) (α : Fin d) (f : TestFn4D) (ψ : domain),
    U g (field α f ψ : H) =
      ∑ β : Fin d, (ρ.toRealRep g.rot⁻¹ α β) •
        (field β (poincareTestAct g f) ⟨U g (ψ : H), domain_poincare_inv g ψ.2⟩ : H)
  field_vac_continuous : ∀ α : Fin d, Continuous fun f : TestFn4D => (field α f ⟨Ω, Ω_mem_domain⟩ : H)
  fieldAdj_vac_continuous : ∀ α : Fin d, Continuous fun f : TestFn4D => (fieldAdj α f ⟨Ω, Ω_mem_domain⟩ : H)

/-- Operator-level spacelike commutation on the pure Wightman domain. -/
def PureOpSpacelikeComm {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (F : PureWightmanField4D ρ H) : Prop :=
  ∀ (α β : Fin d) (f g : TestFn4D), SpacelikeSeparated f g → ∀ ψ : F.domain,
    F.field α f (F.fieldAdj β g ψ) - F.fieldAdj β g (F.field α f ψ) = 0

/-- Operator-level spacelike anticommutation on the pure Wightman domain. -/
def PureOpSpacelikeAnticomm {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (F : PureWightmanField4D ρ H) : Prop :=
  ∀ (α β : Fin d) (f g : TestFn4D), SpacelikeSeparated f g → ∀ ψ : F.domain,
    F.field α f (F.fieldAdj β g ψ) + F.fieldAdj β g (F.field α f ψ) = 0

private lemma conjTestFn_invol (f : TestFn4D) : conjTestFn (conjTestFn f) = f := by
  ext x; simp [conjTestFn_apply]

/-- Derived Poincaré covariance of `fieldAdj` from `field_adj_inner`, `poincare_covariant`, and
`domain_dense`. -/
theorem PureWightmanField4D.fieldAdj_poincare_covariant {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) (g : PoincareCover) (α : Fin d) (f : TestFn4D) (χ : F.domain) :
    F.U g (F.fieldAdj α f χ : H) =
      ∑ β : Fin d, star (ρ.toRealRep g.rot⁻¹ α β) •
        (F.fieldAdj β (poincareTestAct g f) ⟨F.U g (χ : H), F.domain_poincare_inv g χ.2⟩ : H) := by
  set lhs : H := F.U g (F.fieldAdj α f χ : H)
  set rhs : H := ∑ β : Fin d, star (ρ.toRealRep g.rot⁻¹ α β) •
    (F.fieldAdj β (poincareTestAct g f) ⟨F.U g (χ : H), F.domain_poincare_inv g χ.2⟩ : H)
  have hinner (ψ : F.domain) : ⟪(ψ : H), lhs - rhs⟫_ℂ = 0 := by
    rw [inner_sub_right, sub_eq_zero]
    have hinv : F.U g (F.U g⁻¹ (ψ : H)) = (ψ : H) := by rw [unitary_mul_apply, mul_inv_cancel, map_one]; rfl
    have hconj : conjTestFn (poincareTestAct g f) = poincareTestAct g (conjTestFn f) := rfl
    let ψ' : F.domain := ⟨F.U g⁻¹ (ψ : H), F.domain_poincare_inv g⁻¹ ψ.2⟩
    let χ' : F.domain := ⟨F.U g (χ : H), F.domain_poincare_inv g χ.2⟩
    calc ⟪(ψ : H), lhs⟫_ℂ = ⟪(ψ' : H), (F.fieldAdj α (conjTestFn (conjTestFn f)) χ : H)⟫_ℂ := by
            rw [conjTestFn_invol]; exact unitary_inner_inv_left F.U g (ψ : H) _
      _ = ⟪(F.field α (conjTestFn f) ψ' : H), (χ : H)⟫_ℂ := (F.field_adj_inner α (conjTestFn f) ψ' χ).symm
      _ = ⟪F.U g (F.field α (conjTestFn f) ψ' : H), (χ' : H)⟫_ℂ := ((F.U g).inner_map_map _ _).symm
      _ = ⟪∑ β : Fin d, (ρ.toRealRep g.rot⁻¹ α β) • (F.field β (poincareTestAct g (conjTestFn f)) ψ : H), (χ' : H)⟫_ℂ := by
            rw [F.poincare_covariant g α (conjTestFn f) ψ']
            exact congr_arg (fun v => ⟪v, (χ' : H)⟫_ℂ) (Finset.sum_congr rfl fun β _ =>
              congr_arg (fun x => _ • (F.field β _ x : H)) (Subtype.ext hinv))
      _ = ∑ β : Fin d, star (ρ.toRealRep g.rot⁻¹ α β) * ⟪(F.field β (conjTestFn (poincareTestAct g f)) ψ : H), (χ' : H)⟫_ℂ := by
            rw [sum_inner]; exact Finset.sum_congr rfl fun β _ => by rw [inner_smul_left, Complex.star_def, hconj]
      _ = ∑ β : Fin d, star (ρ.toRealRep g.rot⁻¹ α β) * ⟪(ψ : H), (F.fieldAdj β (poincareTestAct g f) χ' : H)⟫_ℂ :=
            Finset.sum_congr rfl fun β _ => by rw [F.field_adj_inner β (conjTestFn (poincareTestAct g f)) ψ χ', conjTestFn_invol]
      _ = ⟪(ψ : H), rhs⟫_ℂ := by rw [inner_sum]; exact Finset.sum_congr rfl fun β _ => (inner_smul_right _ _ _).symm
  have hzero : ⟪lhs - rhs, lhs - rhs⟫_ℂ = 0 :=
    congr_fun (Continuous.ext_on F.domain_dense (continuous_id.inner continuous_const) continuous_const fun v hv => hinner ⟨v, hv⟩) (lhs - rhs)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

/-- Linear vacuum-smeared field and adjoint-field maps `f ↦ φ_α(f) Ω`, `f ↦ φ_α†(f) Ω`. -/
def PureWightmanField4D.fieldVacLM {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (F : PureWightmanField4D ρ H) (α : Fin d) : TestFn4D →ₗ[ℂ] H where
  toFun f := (F.field α f ⟨F.Ω, F.Ω_mem_domain⟩ : H)
  map_add' f g := by rw [map_add]; rfl
  map_smul' c f := by rw [map_smul]; rfl

def PureWightmanField4D.fieldAdjVacLM {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (F : PureWightmanField4D ρ H) (α : Fin d) : TestFn4D →ₗ[ℂ] H where
  toFun f := (F.fieldAdj α f ⟨F.Ω, F.Ω_mem_domain⟩ : H)
  map_add' f g := by rw [map_add]; rfl
  map_smul' c f := by rw [map_smul]; rfl

lemma PureWightmanField4D.fieldVacLM_trans {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (F : PureWightmanField4D ρ H) (α : Fin d) (a : Momentum) (f : TestFn4D) :
    F.U (poincareTrans a) (F.fieldVacLM α f) = F.fieldVacLM α (poincareTestAct (poincareTrans a) f) := by
  change F.U (poincareTrans a) (F.field α f ⟨F.Ω, F.Ω_mem_domain⟩ : H) = _
  rw [F.poincare_covariant (poincareTrans a) α f ⟨F.Ω, F.Ω_mem_domain⟩]
  have hrot : ρ.toRealRep (poincareTrans a).rot⁻¹ = 1 := by change ρ.toRealRep (1 : SL2C)⁻¹ = 1; rw [inv_one, map_one]
  simp only [hrot, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact congr_arg (fun x => (F.field α _ x : H)) (Subtype.ext (F.Ω_inv (poincareTrans a)))

lemma PureWightmanField4D.fieldAdjVacLM_trans {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (F : PureWightmanField4D ρ H) (α : Fin d) (a : Momentum) (f : TestFn4D) :
    F.U (poincareTrans a) (F.fieldAdjVacLM α f) = F.fieldAdjVacLM α (poincareTestAct (poincareTrans a) f) := by
  change F.U (poincareTrans a) (F.fieldAdj α f ⟨F.Ω, F.Ω_mem_domain⟩ : H) = _
  rw [F.fieldAdj_poincare_covariant (poincareTrans a) α f ⟨F.Ω, F.Ω_mem_domain⟩]
  have hrot : ρ.toRealRep (poincareTrans a).rot⁻¹ = 1 := by change ρ.toRealRep (1 : SL2C)⁻¹ = 1; rw [inv_one, map_one]
  simp only [hrot, Matrix.one_apply, apply_ite star, star_one, star_zero, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact congr_arg (fun x => (F.fieldAdj α _ x : H)) (Subtype.ext (F.Ω_inv (poincareTrans a)))

/-! ### Section 2: Rescaled Gaussians and Translation-Smeared Bochner Identities -/

private def scaleCLE {R : ℝ} (hR : 0 < R) : Momentum ≃L[ℝ] Momentum :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => R • x, invFun := fun x => R⁻¹ • x, map_add' := fun x y => smul_add R x y, map_smul' := fun c x => by dsimp; rw [smul_comm]
      left_inv := fun x => by dsimp; rw [smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
      right_inv := fun x => by dsimp; rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul] }

/-- Rescaled 4D Schwartz Gaussian `g_R(x) = R⁴ χ₀(R • x)` (`R > 0`). -/
def gaussScale {R : ℝ} (hR : 0 < R) : TestFn4D :=
  ((R ^ 4 : ℝ) : ℂ) • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (scaleCLE hR) gaussChi0
lemma gaussScale_apply {R : ℝ} (hR : 0 < R) (x : Momentum) : gaussScale hR x = ((R ^ 4 : ℝ) : ℂ) * gaussChi0 (R • x) := rfl

/-- Polynomial Schwartz seminorm growth of `gaussScale hR` for `R ≥ 1`. -/
theorem seminorm_gaussScale_le {R : ℝ} (hR : 1 ≤ R) (k n : ℕ) :
    SchwartzMap.seminorm ℂ k n (gaussScale (by linarith)) ≤ R ^ (4 + n) * SchwartzMap.seminorm ℂ k n gaussChi0 := by
  have hRpos : 0 < R := by linarith
  refine SchwartzMap.seminorm_le_bound ℂ k n _ (by positivity) fun x => ?_
  let f₀ : Momentum → ℂ := (gaussChi0 : Momentum → ℂ) ∘ (scaleCLE hRpos).toContinuousLinearMap
  have hsmul : iteratedFDeriv ℝ n (gaussScale hRpos) x = ((R ^ 4 : ℝ) : ℂ) • iteratedFDeriv ℝ n f₀ x :=
    iteratedFDeriv_const_smul_apply (a := ((R ^ 4 : ℝ) : ℂ)) ((gaussChi0.smooth n).comp (scaleCLE hRpos).contDiff).contDiffAt
  rw [hsmul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  dsimp only [f₀]; rw [(scaleCLE hRpos).toContinuousLinearMap.iteratedFDeriv_comp_right (gaussChi0.smooth n) x le_rfl]
  have hLop : ‖(scaleCLE hRpos).toContinuousLinearMap‖ ≤ R := ContinuousLinearMap.opNorm_le_bound _ hRpos.le fun v => by
    change ‖R • v‖ ≤ R * ‖v‖; rw [norm_smul, Real.norm_of_nonneg hRpos.le]
  have hmult : ‖(iteratedFDeriv ℝ n gaussChi0 (R • x)).compContinuousLinearMap (fun _ => (scaleCLE hRpos).toContinuousLinearMap)‖ ≤
      ‖iteratedFDeriv ℝ n gaussChi0 (R • x)‖ * R ^ n :=
    (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      ((mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun _ _ => hLop) (norm_nonneg _)).trans_eq (by simp))
  have hxR : ‖x‖ ^ k ≤ ‖R • x‖ ^ k :=
    pow_le_pow_left₀ (norm_nonneg x) (by rw [norm_smul, Real.norm_of_nonneg hRpos.le]; exact le_mul_of_one_le_left (norm_nonneg x) hR) k
  calc _ ≤ ‖R • x‖ ^ k * (R ^ 4 * (‖iteratedFDeriv ℝ n gaussChi0 (R • x)‖ * R ^ n)) := mul_le_mul hxR (mul_le_mul_of_nonneg_left hmult (by positivity)) (by positivity) (by positivity)
    _ = R ^ (4 + n) * (‖R • x‖ ^ k * ‖iteratedFDeriv ℝ n gaussChi0 (R • x)‖) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℂ k n gaussChi0 (R • x)) (by positivity)

/-- Exact Minkowski Fourier transform of `gaussScale hR`. -/
theorem minkFourierPos_gaussScale {R : ℝ} (hR : 0 < R) (p : Momentum) :
    minkFourierPos (gaussScale hR) p = minkFourierPos gaussChi0 (R⁻¹ • p) := by
  unfold minkFourierPos; let F : Momentum → ℂ := fun y => gaussChi0 y * Complex.exp (I * (minkDot (R⁻¹ • p) y : ℂ))
  have hL (x : Momentum) : gaussScale hR x * Complex.exp (I * (minkDot p x : ℂ)) = ((R ^ 4 : ℝ) : ℂ) • F (R • x) := by
    simp only [gaussScale_apply, F, smul_eq_mul, mul_assoc]; congr 3; unfold minkDot; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hR.ne']
  simp_rw [hL, integral_smul]; let L : Momentum →ₗ[ℝ] Momentum := R • LinearMap.id
  have hdet : LinearMap.det L = R ^ 4 := by simp [L, LinearMap.det_smul]
  have hmap : Measure.map L volume = ENNReal.ofReal ((R ^ 4)⁻¹) • (volume : Measure Momentum) := by
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hdet]; positivity), hdet, abs_of_pos (by positivity : 0 < (R ^ 4)⁻¹)]
  have hcont : Continuous F := gaussChi0.continuous.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (by unfold minkDot; fun_prop))))
  have hchg := integral_map (μ := (volume : Measure Momentum)) (LinearMap.continuous_of_finiteDimensional L).measurable.aemeasurable hcont.aestronglyMeasurable
  rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)] at hchg
  change ((R ^ 4 : ℝ) : ℂ) • (∫ x : Momentum, F (L x)) = _
  rw [← hchg, Complex.real_smul, smul_eq_mul, ← mul_assoc,
    show ((R ^ 4 : ℝ) : ℂ) * (((R ^ 4)⁻¹ : ℝ) : ℂ) = 1 from by rw [← Complex.ofReal_mul, mul_inv_cancel₀ (by positivity), Complex.ofReal_one], one_mul]

/-- Uniform positive lower bound on `‖minkFourierPos (gaussScale hR) p‖` on `closedBall 0 R`. -/
lemma norm_minkFourierPos_gaussScale_ge {R : ℝ} (hR : 0 < R) {p : Momentum} (hp : p ∈ Metric.closedBall 0 R) :
    (2 * Real.pi) ^ 2 * Real.exp (-2) ≤ ‖minkFourierPos (gaussScale hR) p‖ := by
  rw [minkFourierPos_gaussScale hR p, norm_minkFourierPos_gaussChi0]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hnorm : ‖p‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hp
  have hcoord (μ : Fin 4) : (R⁻¹ * p μ) ^ 2 ≤ 1 := by
    have hμ : |p μ| ≤ R := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm p μ) hnorm
    have h1 : |R⁻¹ * p μ| ≤ 1 := by rw [abs_mul, abs_of_pos (inv_pos.mpr hR)]; exact (mul_le_mul_of_nonneg_left hμ (inv_nonneg.mpr hR.le)).trans_eq (inv_mul_cancel₀ hR.ne')
    rw [← sq_abs]; nlinarith [abs_nonneg (R⁻¹ * p μ)]
  have hsq : eucNormSq (R⁻¹ • p) ≤ 4 := by unfold eucNormSq; simp only [Pi.smul_apply, smul_eq_mul]; linarith [hcoord 0, hcoord 1, hcoord 2, hcoord 3]
  linarith

/-- Translation-smeared vector `U(h) ψ = ∫ a, h(a) U(poincareTrans a) ψ da`. -/
def smearTrans {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : PoincareCover →* (H →ₗᵢ[ℂ] H)) (h : TestFn4D) (ψ : H) : H :=
  ∫ a : Momentum, h a • U (poincareTrans a) ψ

lemma inner_smearTrans_eq_of_density {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : PoincareCover →* (H →ₗᵢ[ℂ] H))
    (hU : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ)
    {u v : H} {μ : Measure Momentum} [SigmaFinite μ] {K : Momentum → ℂ} (hK : Integrable K μ)
    (hfour : ∀ b : Momentum, ⟪u, U (poincareTrans b) v⟫_ℂ = ∫ p : Momentum, Complex.exp (I * (minkDot b p : ℂ)) * K p ∂μ)
    (h k : TestFn4D) (b : Momentum) :
    ⟪smearTrans U h u, U (poincareTrans b) (smearTrans U k v)⟫_ℂ =
      ∫ p : Momentum, Complex.exp (I * (minkDot b p : ℂ)) *
        star (minkFourierPos h p) * minkFourierPos k p * K p ∂μ := by
  have hint_u : Integrable (fun x : Momentum => h x • U (poincareTrans x) u) volume :=
    (h.integrable.norm.mul_const ‖u‖).mono' (h.continuous.aestronglyMeasurable.smul (hU u).aestronglyMeasurable)
      (ae_of_all _ fun x => by rw [norm_smul, (U _).norm_map])
  have hint_v : Integrable (fun y : Momentum => k y • U (poincareTrans y) v) volume :=
    (k.integrable.norm.mul_const ‖v‖).mono' (k.continuous.aestronglyMeasurable.smul (hU v).aestronglyMeasurable)
      (ae_of_all _ fun y => by rw [norm_smul, (U _).norm_map])
  have h1 : ⟪smearTrans U h u, U (poincareTrans b) (smearTrans U k v)⟫_ℂ =
      ∫ x : Momentum, star (h x) * ∫ y : Momentum, k y * ⟪u, U (poincareTrans (b + y - x)) v⟫_ℂ := by
    unfold smearTrans
    change ⟪∫ a, h a • U (poincareTrans a) u, (U (poincareTrans b)).toContinuousLinearMap (∫ a, k a • U (poincareTrans a) v)⟫_ℂ = _
    rw [← (U (poincareTrans b)).toContinuousLinearMap.integral_comp_comm hint_v, ← inner_conj_symm]
    change starRingEnd ℂ ((innerSL ℂ (∫ y, (U (poincareTrans b)).toContinuousLinearMap (k y • U (poincareTrans y) v)))
      (∫ x, h x • U (poincareTrans x) u)) = _
    rw [← (innerSL ℂ (∫ y, (U (poincareTrans b)).toContinuousLinearMap (k y • U (poincareTrans y) v))).integral_comp_comm hint_u, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change starRingEnd ℂ ⟪∫ y, (U (poincareTrans b)).toContinuousLinearMap (k y • U (poincareTrans y) v), h x • U (poincareTrans x) u⟫_ℂ = _
    rw [inner_conj_symm, inner_smul_left]
    change starRingEnd ℂ (h x) * ((innerSL ℂ (U (poincareTrans x) u)) (∫ y, (U (poincareTrans b)).toContinuousLinearMap (k y • U (poincareTrans y) v))) = _
    rw [← (innerSL ℂ (U (poincareTrans x) u)).integral_comp_comm ((U (poincareTrans b)).toContinuousLinearMap.integrable_comp hint_v)]
    congr 1; refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change ⟪U (poincareTrans x) u, U (poincareTrans b) (k y • U (poincareTrans y) v)⟫_ℂ = _
    rw [map_smul, inner_smul_right, unitary_mul_apply, unitary_inner_inv_mul, poincareTrans_inv, poincareTrans_add, poincareTrans_add]
    congr 1; exact congr_arg (fun w => ⟪u, U (poincareTrans w) v⟫_ℂ) (by abel)
  have hdot (x y p : Momentum) :
      Complex.exp (I * (minkDot (b + y - x) p : ℂ)) =
        Complex.exp (I * (minkDot b p : ℂ)) * Complex.exp (-I * (minkDot p x : ℂ)) * Complex.exp (I * (minkDot p y : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
    have hlin : minkDot (b + y - x) p = minkDot b p + minkDot p y - minkDot p x := by unfold minkDot; simp; ring
    rw [hlin]; push_cast; ring
  let F : (Momentum × Momentum) → Momentum → ℂ := fun xy p =>
    star (h xy.1) * k xy.2 * Complex.exp (I * (minkDot (b + xy.2 - xy.1) p : ℂ)) * K p
  have hmd_c : Continuous fun q : (Momentum × Momentum) × Momentum => minkDot (b + q.1.2 - q.1.1) q.2 := by
    unfold minkDot; fun_prop
  have hint_prod : Integrable (Function.uncurry F) ((volume.prod volume).prod μ) :=
    ((h.integrable.norm.mul_prod k.integrable.norm).mul_prod hK.norm).mono'
      ((((((Complex.continuous_conj.comp h.continuous).comp (continuous_fst.comp continuous_fst)).mul
        (k.continuous.comp (continuous_snd.comp continuous_fst))).mul
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hmd_c)))).aestronglyMeasurable).mul
        hK.aestronglyMeasurable.comp_snd)
      (ae_of_all _ fun q => by
        simp only [Function.uncurry, F, norm_mul, Complex.star_def, Complex.norm_conj, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul, mul_assoc]; exact le_rfl)
  have hswap := integral_integral_swap hint_prod
  have hL : (∫ xy : Momentum × Momentum, ∫ p : Momentum, F xy p ∂μ ∂(volume.prod volume)) =
      ∫ x : Momentum, star (h x) * ∫ y : Momentum, k y * ⟪u, U (poincareTrans (b + y - x)) v⟫_ℂ := by
    rw [integral_prod (fun xy : Momentum × Momentum => ∫ p : Momentum, F xy p ∂μ) hint_prod.integral_prod_left]
    refine integral_congr_ae (ae_of_all _ fun x => ?_); dsimp only
    rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only [F]; rw [hfour (b + y - x), ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun p => by dsimp only; ring)
  have hR : (∫ p : Momentum, ∫ xy : Momentum × Momentum, F xy p ∂(volume.prod volume) ∂μ) =
      ∫ p : Momentum, Complex.exp (I * (minkDot b p : ℂ)) * star (minkFourierPos h p) * minkFourierPos k p * K p ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun p => ?_); dsimp only
    have hsep : (fun xy : Momentum × Momentum => F xy p) =
        fun xy => (star (h xy.1) * Complex.exp (-I * (minkDot p xy.1 : ℂ))) * (k xy.2 * Complex.exp (I * (minkDot p xy.2 : ℂ))) *
          (Complex.exp (I * (minkDot b p : ℂ)) * K p) := funext fun xy => by dsimp only [F]; rw [hdot]; ring
    rw [hsep, integral_mul_const, integral_prod_mul (f := fun x => star (h x) * Complex.exp (-I * (minkDot p x : ℂ))) (g := fun y => k y * Complex.exp (I * (minkDot p y : ℂ)))]
    have hconj_h : (∫ x : Momentum, star (h x) * Complex.exp (-I * (minkDot p x : ℂ))) = star (minkFourierPos h p) := by
      unfold minkFourierPos; rw [Complex.star_def, ← integral_conj]
      exact integral_congr_ae (ae_of_all _ fun x => by
        dsimp only; rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul])
    rw [hconj_h]; change _ * minkFourierPos k p * _ = _; ring
  rw [h1, ← hL, hswap, hR]

/-! ### Section 3: Exact 2-Point Momentum Pairing and Laplace Tempering via SNAG -/

section SNAGTempering
variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (U : PoincareCover →* (H →ₗᵢ[ℂ] H))
variable (hU : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ)

lemma continuous_minkFourierPos (h : TestFn4D) : Continuous (minkFourierPos h) :=
  continuous_of_dominated (bound := fun x => ‖h x‖)
    (fun p => (h.continuous.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (by unfold minkDot; fun_prop))))).aestronglyMeasurable)
    (fun p => ae_of_all _ fun x => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one])
    h.integrable.norm (ae_of_all _ fun x => continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (by unfold minkDot; fun_prop)))))

private lemma norm_minkFourierPos_gaussChi0_sq_le (p : Momentum) :
    ‖minkFourierPos gaussChi0 p‖ ^ 2 ≤ ((2 * Real.pi) ^ 2) ^ 2 := by
  rw [norm_minkFourierPos_gaussChi0]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (by unfold eucNormSq; nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]))) 2

private lemma snagTemperedMeasure_diag_lintegral (T : Fin d → TestFn4D →ₗ[ℂ] H)
    (hT_cont : ∀ α, Continuous (T α))
    (hT_trans : ∀ α a f, U (poincareTrans a) (T α f) = T α (poincareTestAct (poincareTrans a) f)) (f : TestFn4D) :
    (∫⁻ p : Momentum, ENNReal.ofReal (‖minkFourierPos f p‖ ^ 2) ∂(snagTemperedMeasure U hU (fun α => T α gaussChi0))) =
      ENNReal.ofReal (∑ α : Fin d, ‖T α f‖ ^ 2) := by
  let P := snagCovariantMomentumPVM U hU; let ψ : Fin d → H := fun α => T α gaussChi0
  let w : Momentum → ℝ := fun p => ‖minkFourierPos gaussChi0 p‖ ^ 2
  have hw_m : Measurable w := ((continuous_minkFourierPos gaussChi0).norm.pow 2).measurable
  have hw_inv_m : Measurable fun p : Momentum => (w p)⁻¹ := hw_m.inv
  have hf_m : Measurable fun p : Momentum => ‖minkFourierPos f p‖ ^ 2 := ((continuous_minkFourierPos f).norm.pow 2).measurable
  have hα (α : Fin d) :
      ∫⁻ p : Momentum, ENNReal.ofReal (‖minkFourierPos f p‖ ^ 2) ∂((P.toMomentumPVM.spectralMeasure (ψ α)).withDensity fun p => ENNReal.ofReal ((w p)⁻¹)) =
        ENNReal.ofReal (‖T α f‖ ^ 2) := by
    let μ₁ := P.toMomentumPVM.spectralMeasure (T α f); let μ₂ := P.toMomentumPVM.spectralMeasure (ψ α)
    have hintw : smearTrans U gaussChi0 (T α f) = smearTrans U f (ψ α) := by
      unfold smearTrans; rw [bochner_intertwine_conv U hU (T α) (hT_cont α) (hT_trans α),
        bochner_intertwine_conv U hU (T α) (hT_cont α) (hT_trans α), convTestFn_comm]
    have : IsFiniteMeasure (μ₁.withDensity fun p => ENNReal.ofReal (w p)) := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      calc ∫⁻ p, ENNReal.ofReal (w p) ∂μ₁ ≤ ∫⁻ _, ENNReal.ofReal (((2 * Real.pi) ^ 2) ^ 2) ∂μ₁ :=
              lintegral_mono fun p => ENNReal.ofReal_le_ofReal (norm_minkFourierPos_gaussChi0_sq_le p)
        _ = ENNReal.ofReal (((2 * Real.pi) ^ 2) ^ 2) * μ₁ Set.univ := lintegral_const _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
    have : IsFiniteMeasure (μ₂.withDensity fun p => ENNReal.ofReal (‖minkFourierPos f p‖ ^ 2)) := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have hmf_bd (p : Momentum) : ‖minkFourierPos f p‖ ^ 2 ≤ (∫ x : Momentum, ‖f x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((norm_integral_le_integral_norm _).trans_eq
          (integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]))) 2
      calc ∫⁻ p, ENNReal.ofReal (‖minkFourierPos f p‖ ^ 2) ∂μ₂ ≤ ∫⁻ _, ENNReal.ofReal ((∫ x : Momentum, ‖f x‖) ^ 2) ∂μ₂ :=
              lintegral_mono fun p => ENNReal.ofReal_le_ofReal (hmf_bd p)
        _ = ENNReal.ofReal ((∫ x : Momentum, ‖f x‖) ^ 2) * μ₂ Set.univ := lintegral_const _
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
    have hmeas : μ₁.withDensity (fun p => ENNReal.ofReal (w p)) = μ₂.withDensity (fun p => ENNReal.ofReal (‖minkFourierPos f p‖ ^ 2)) := by
      refine measure_eq_of_minkFourier_eq fun b => ?_
      rw [integral_withDensity_eq_integral_toReal_smul hw_m.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
        integral_withDensity_eq_integral_toReal_smul hf_m.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      have hl := inner_smearTrans_eq_of_density U hU (u := T α f) (v := T α f) (μ := μ₁) (K := fun _ => (1 : ℂ))
        (integrable_const 1) (fun c => by simpa using P.trans_spectral c (T α f)) gaussChi0 gaussChi0 b
      have hr := inner_smearTrans_eq_of_density U hU (u := ψ α) (v := ψ α) (μ := μ₂) (K := fun _ => (1 : ℂ))
        (integrable_const 1) (fun c => by simpa using P.trans_spectral c (ψ α)) f f b
      have hEq : ∫ p, Complex.exp (I * (minkDot b p : ℂ)) * star (minkFourierPos gaussChi0 p) * minkFourierPos gaussChi0 p * 1 ∂μ₁ =
          ∫ p, Complex.exp (I * (minkDot b p : ℂ)) * star (minkFourierPos f p) * minkFourierPos f p * 1 ∂μ₂ := by rw [← hl, ← hr, hintw]
      have hsq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      refine (integral_congr_ae (ae_of_all _ fun p => ?_)).trans (hEq.trans (integral_congr_ae (ae_of_all _ fun p => ?_)))
      · dsimp only [w]; rw [ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, mul_one, mul_assoc, hsq]; ring
      · dsimp only; rw [ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, mul_one, mul_assoc, hsq]; ring
    have hlin := congr_arg (fun ν : Measure Momentum => ∫⁻ p, ENNReal.ofReal ((w p)⁻¹) ∂ν) hmeas
    rw [lintegral_withDensity_eq_lintegral_mul _ hw_m.ennreal_ofReal hw_inv_m.ennreal_ofReal,
      lintegral_withDensity_eq_lintegral_mul _ hf_m.ennreal_ofReal hw_inv_m.ennreal_ofReal] at hlin
    have hL1 : (∫⁻ p, ENNReal.ofReal (w p) * ENNReal.ofReal ((w p)⁻¹) ∂μ₁) = ENNReal.ofReal (‖T α f‖ ^ 2) := by
      have h1 : (fun p => ENNReal.ofReal (w p) * ENNReal.ofReal ((w p)⁻¹)) = fun _ => 1 := funext fun p => by
        rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_inv_cancel₀ (pow_pos (norm_minkFourierPos_gaussChi0_pos p) 2).ne', ENNReal.ofReal_one]
      rw [h1, lintegral_one, P.toMomentumPVM.spectralMeasure_univ]
    rw [lintegral_withDensity_eq_lintegral_mul _ hw_inv_m.ennreal_ofReal hf_m.ennreal_ofReal]
    exact (lintegral_congr fun p => mul_comm _ _).trans (hlin.symm.trans hL1)
  rw [snagTemperedMeasure, snagRefMeasure, lintegral_withDensity_eq_lintegral_mul _ hw_inv_m.ennreal_ofReal hf_m.ennreal_ofReal,
    lintegral_finsetSum_measure, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [← lintegral_withDensity_eq_lintegral_mul _ hw_inv_m.ennreal_ofReal hf_m.ennreal_ofReal]; exact hα α

/-- Exact momentum-space 2-point inner product formula derived directly from SNAG and Schwartz
continuity (no spectral-data axiom). -/
theorem snag_twoPoint_inner (T : Fin d → TestFn4D →ₗ[ℂ] H)
    (hT_cont : ∀ α, Continuous (T α))
    (hT_trans : ∀ α a f, U (poincareTrans a) (T α f) = T α (poincareTestAct (poincareTrans a) f))
    (α β : Fin d) (f g : TestFn4D) (b : Momentum) :
    let ψ := fun γ => T γ gaussChi0
    Integrable (fun p : Momentum => star (minkFourierPos f p) * minkFourierPos g p * snagDensity U hU ψ p α β)
      (snagTemperedMeasure U hU ψ) ∧
    ⟪T α f, U (poincareTrans b) (T β g)⟫_ℂ =
      ∫ p : Momentum, Complex.exp (I * (minkDot b p : ℂ)) *
        star (minkFourierPos f p) * minkFourierPos g p * snagDensity U hU ψ p α β ∂(snagTemperedMeasure U hU ψ) := by
  dsimp only
  let ψ : Fin d → H := fun γ => T γ gaussChi0
  let μ := snagRefMeasure U hU ψ; let ν := snagTemperedMeasure U hU ψ; let M := snagDensity U hU ψ
  let w : Momentum → ℝ := fun p => ‖minkFourierPos gaussChi0 p‖ ^ 2
  have hw_m : Measurable w := ((continuous_minkFourierPos gaussChi0).norm.pow 2).measurable
  have hw_inv_m : Measurable fun p : Momentum => (w p)⁻¹ := hw_m.inv
  have hl2 (h : TestFn4D) : Integrable (fun p : Momentum => ‖minkFourierPos h p‖ ^ 2) ν := by
    refine ⟨((continuous_minkFourierPos h).norm.pow 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]; simp_rw [Real.enorm_eq_ofReal (sq_nonneg _)]
    rw [snagTemperedMeasure_diag_lintegral U hU T hT_cont hT_trans h]; exact ENNReal.ofReal_lt_top
  have hint_fg : Integrable (fun p : Momentum => star (minkFourierPos f p) * minkFourierPos g p * M p α β) ν :=
    (((hl2 f).add (hl2 g)).const_mul (1 / 2 : ℝ)).mono'
      (((Complex.continuous_conj.comp (continuous_minkFourierPos f)).mul (continuous_minkFourierPos g)).aestronglyMeasurable.mul
        (snagDensity_measurable U hU ψ α β).aestronglyMeasurable)
      (ae_of_all _ fun p => by
        rw [norm_mul, norm_mul, Complex.star_def, Complex.norm_conj]
        have hM1 : ‖M p α β‖ ≤ 1 := (snagDensity_props U hU ψ p).2.1 α β
        have hcs : ‖minkFourierPos f p‖ * ‖minkFourierPos g p‖ ≤ (1 / 2 : ℝ) * (‖minkFourierPos f p‖ ^ 2 + ‖minkFourierPos g p‖ ^ 2) := by
          nlinarith [sq_nonneg (‖minkFourierPos f p‖ - ‖minkFourierPos g p‖)]
        exact (mul_le_of_le_one_right (by positivity) hM1).trans hcs)
  refine ⟨hint_fg, ?_⟩
  obtain ⟨σ, _, K, hK_int, hK_four⟩ := exists_polar_density U hU (T α f) (T β g)
  have hintw_α : smearTrans U gaussChi0 (T α f) = smearTrans U f (ψ α) := by
    unfold smearTrans; rw [bochner_intertwine_conv U hU (T α) (hT_cont α) (hT_trans α),
      bochner_intertwine_conv U hU (T α) (hT_cont α) (hT_trans α), convTestFn_comm]
  have hintw_β : smearTrans U gaussChi0 (T β g) = smearTrans U g (ψ β) := by
    unfold smearTrans; rw [bochner_intertwine_conv U hU (T β) (hT_cont β) (hT_trans β),
      bochner_intertwine_conv U hU (T β) (hT_cont β) (hT_trans β), convTestFn_comm]
  have hEq_four (a : Momentum) :
      (∫ p, Complex.exp (I * (minkDot a p : ℂ)) * ((w p : ℂ) * K p) ∂σ) =
        ∫ p, Complex.exp (I * (minkDot a p : ℂ)) * ((w p : ℂ) * (star (minkFourierPos f p) * minkFourierPos g p * M p α β)) ∂ν := by
    have h1 := inner_smearTrans_eq_of_density U hU hK_int hK_four gaussChi0 gaussChi0 a
    have h2 := inner_smearTrans_eq_of_density U hU (snagDensity_integrable U hU ψ α β) (fun c => (snagDensity_fourier U hU ψ α β c).symm) f g a
    have h12 : (∫ p, Complex.exp (I * (minkDot a p : ℂ)) * star (minkFourierPos gaussChi0 p) * minkFourierPos gaussChi0 p * K p ∂σ) =
        ∫ p, Complex.exp (I * (minkDot a p : ℂ)) * star (minkFourierPos f p) * minkFourierPos g p * M p α β ∂μ := by rw [← h1, ← h2, hintw_α, hintw_β]
    have hL : (∫ p, Complex.exp (I * (minkDot a p : ℂ)) * ((w p : ℂ) * K p) ∂σ) =
        ∫ p, Complex.exp (I * (minkDot a p : ℂ)) * star (minkFourierPos gaussChi0 p) * minkFourierPos gaussChi0 p * K p ∂σ :=
      integral_congr_ae (ae_of_all _ fun p => by dsimp only [w]; rw [Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def]; ring)
    have hR : (∫ p, Complex.exp (I * (minkDot a p : ℂ)) * ((w p : ℂ) * (star (minkFourierPos f p) * minkFourierPos g p * M p α β)) ∂ν) =
        ∫ p, Complex.exp (I * (minkDot a p : ℂ)) * star (minkFourierPos f p) * minkFourierPos g p * M p α β ∂μ := by
      rw [show ν = μ.withDensity (fun p => ENNReal.ofReal ((w p)⁻¹)) from rfl,
        integral_withDensity_eq_integral_toReal_smul hw_inv_m.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (ae_of_all _ fun p => by
        dsimp only; rw [ENNReal.toReal_ofReal (inv_nonneg.mpr (sq_nonneg _)), Complex.real_smul]
        have hinv : (((w p)⁻¹ : ℝ) : ℂ) * ((w p : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, inv_mul_cancel₀ (pow_pos (norm_minkFourierPos_gaussChi0_pos p) 2).ne', Complex.ofReal_one]
        linear_combination (Complex.exp (I * (minkDot a p : ℂ)) * star (minkFourierPos f p) * minkFourierPos g p * M p α β) * hinv)
    rw [hL, hR, h12]
  have hwK_int : Integrable (fun p => (w p : ℂ) * K p) σ :=
    (hK_int.norm.const_mul (((2 * Real.pi) ^ 2) ^ 2)).mono' ((Complex.continuous_ofReal.measurable.comp hw_m).aestronglyMeasurable.mul hK_int.aestronglyMeasurable)
      (ae_of_all _ fun p => by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]; exact mul_le_mul_of_nonneg_right (norm_minkFourierPos_gaussChi0_sq_le p) (norm_nonneg _))
  have hwfg_int : Integrable (fun p => (w p : ℂ) * (star (minkFourierPos f p) * minkFourierPos g p * M p α β)) ν :=
    (hint_fg.norm.const_mul (((2 * Real.pi) ^ 2) ^ 2)).mono' ((Complex.continuous_ofReal.measurable.comp hw_m).aestronglyMeasurable.mul hint_fg.aestronglyMeasurable)
      (ae_of_all _ fun p => by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]; exact mul_le_mul_of_nonneg_right (norm_minkFourierPos_gaussChi0_sq_le p) (norm_nonneg _))
  let G : Momentum → ℂ := fun p => Complex.exp (I * (minkDot b p : ℂ)) * (((w p)⁻¹ : ℝ) : ℂ)
  have hG_m : Measurable G := (continuous_cexp_minkDot b).measurable.mul (Complex.continuous_ofReal.measurable.comp hw_inv_m)
  have hG_cancel (p : Momentum) : G p * (w p : ℂ) = Complex.exp (I * (minkDot b p : ℂ)) := by
    dsimp [G]; rw [mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (pow_pos (norm_minkFourierPos_gaussChi0_pos p) 2).ne', Complex.ofReal_one, mul_one]
  have hG1 : Integrable (fun p => G p * ((w p : ℂ) * K p)) σ := by
    have h1 : Integrable (fun p => Complex.exp (I * (minkDot b p : ℂ)) * K p) σ :=
      hK_int.norm.mono' ((continuous_cexp_minkDot b).aestronglyMeasurable.mul hK_int.aestronglyMeasurable)
        (ae_of_all _ fun p => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul])
    exact h1.congr (ae_of_all _ fun p => by dsimp only; rw [← mul_assoc (G p), hG_cancel])
  have hG2 : Integrable (fun p => G p * ((w p : ℂ) * (star (minkFourierPos f p) * minkFourierPos g p * M p α β))) ν := by
    have h2 : Integrable (fun p => Complex.exp (I * (minkDot b p : ℂ)) * (star (minkFourierPos f p) * minkFourierPos g p * M p α β)) ν :=
      hint_fg.norm.mono' ((continuous_cexp_minkDot b).aestronglyMeasurable.mul hint_fg.aestronglyMeasurable)
        (ae_of_all _ fun p => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul])
    exact h2.congr (ae_of_all _ fun p => by
      change Complex.exp (I * (minkDot b p : ℂ)) * (star (minkFourierPos f p) * minkFourierPos g p * M p α β) =
        G p * ((w p : ℂ) * (star (minkFourierPos f p) * minkFourierPos g p * M p α β))
      rw [← mul_assoc (G p), hG_cancel])
  have hres := complex_measure_eq_of_minkFourier_eq hwK_int hwfg_int hEq_four hG_m hG1 hG2
  rw [hK_four b]
  refine (integral_congr_ae (ae_of_all _ fun p => by rw [← mul_assoc (G p), hG_cancel])).symm.trans
    (hres.trans (integral_congr_ae (ae_of_all _ fun p => by
      change G p * ((w p : ℂ) * (star (minkFourierPos f p) * minkFourierPos g p * M p α β)) =
        Complex.exp (I * (minkDot b p : ℂ)) * star (minkFourierPos f p) * minkFourierPos g p * M p α β
      rw [← mul_assoc (G p), hG_cancel]; ring)))

private lemma integrable_exp_neg_of_ball_poly_bound {ν : Measure Momentum}
    (hsupp : ν ClosedForwardConeᶜ = 0) {C : ℝ} {K : ℕ} (hC : 0 ≤ C)
    (hball : ∀ R : ℝ, 1 ≤ R → ν (Metric.closedBall 0 R) ≤ ENNReal.ofReal (C * R ^ K))
    {r : ℝ} (hr : 0 < r) : Integrable (fun p : Momentum => Real.exp (-r * p 0)) ν := by
  refine ⟨(Real.continuous_exp.comp (continuous_const.mul (continuous_apply 0))).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]; simp_rw [Real.enorm_eq_ofReal (Real.exp_pos _).le]
  let S : ℕ → Set Momentum := fun n => { p ∈ ClosedForwardCone | (n : ℝ) ≤ p 0 ∧ p 0 < (n : ℝ) + 1 }
  have hS_sub : ClosedForwardCone ⊆ ⋃ n : ℕ, S n := fun p hp =>
    Set.mem_iUnion.mpr ⟨⌊p 0⌋₊, hp, Nat.floor_le hp.1, Nat.lt_floor_add_one (p 0)⟩
  have hS_ball (n : ℕ) : S n ⊆ Metric.closedBall 0 ((n : ℝ) + 1) := fun p ⟨hp, _, hlt⟩ => by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
    intro μ; rw [Real.norm_eq_abs]; have h2 := hp.2; rw [minkNormSq_eq] at h2
    have hμ : |p μ| ≤ p 0 := by
      fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · exact (abs_of_nonneg hp.1).le
      · rw [abs_le]; constructor <;> nlinarith [hp.1, h2, sq_nonneg (p 2), sq_nonneg (p 3)]
      · rw [abs_le]; constructor <;> nlinarith [hp.1, h2, sq_nonneg (p 1), sq_nonneg (p 3)]
      · rw [abs_le]; constructor <;> nlinarith [hp.1, h2, sq_nonneg (p 1), sq_nonneg (p 2)]
    exact hμ.trans hlt.le
  have hlin_le : (∫⁻ p, ENNReal.ofReal (Real.exp (-r * p 0)) ∂ν) ≤
      ∑' n : ℕ, ENNReal.ofReal (Real.exp (-r * (n : ℝ)) * (C * ((n : ℝ) + 1) ^ K)) := by
    calc _ = ∫⁻ p in ClosedForwardCone, ENNReal.ofReal (Real.exp (-r * p 0)) ∂ν := by
            rw [← lintegral_add_compl _ closedForwardCone_measurable, Measure.restrict_eq_zero.mpr hsupp, lintegral_zero_measure, add_zero]
      _ ≤ ∫⁻ p in ⋃ n : ℕ, S n, ENNReal.ofReal (Real.exp (-r * p 0)) ∂ν := lintegral_mono_set hS_sub
      _ ≤ ∑' n : ℕ, ∫⁻ p in S n, ENNReal.ofReal (Real.exp (-r * p 0)) ∂ν := lintegral_iUnion_le S _
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (Real.exp (-r * (n : ℝ)) * (C * ((n : ℝ) + 1) ^ K)) := ENNReal.tsum_le_tsum fun n => by
          calc _ ≤ ∫⁻ _ in S n, ENNReal.ofReal (Real.exp (-r * (n : ℝ))) ∂ν :=
                  setLIntegral_mono measurable_const fun p hp => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [hp.2.1]))
            _ = ENNReal.ofReal (Real.exp (-r * (n : ℝ))) * ν (S n) := setLIntegral_const _ _
            _ ≤ ENNReal.ofReal (Real.exp (-r * (n : ℝ))) * ENNReal.ofReal (C * ((n : ℝ) + 1) ^ K) :=
                  mul_le_mul_of_nonneg_left ((measure_mono (hS_ball n)).trans (hball ((n : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) n]))) zero_le
            _ = _ := (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
  set D : ℝ := C * (K.factorial : ℝ) * (2 / r) ^ K * Real.exp (r / 2)
  have hterm (n : ℕ) : Real.exp (-r * (n : ℝ)) * (C * ((n : ℝ) + 1) ^ K) ≤ D * (Real.exp (-(r / 2))) ^ n := by
    have hfac : (0 : ℝ) < K.factorial := Nat.cast_pos.mpr (Nat.factorial_pos K)
    have hp1 : ((r / 2) * ((n : ℝ) + 1)) ^ K ≤ (K.factorial : ℝ) * Real.exp ((r / 2) * ((n : ℝ) + 1)) := by
      have := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp ((r / 2) * ((n : ℝ) + 1)) (by positivity) K); linarith
    have hp2 : ((n : ℝ) + 1) ^ K ≤ (K.factorial : ℝ) * (2 / r) ^ K * Real.exp ((r / 2) * ((n : ℝ) + 1)) := by
      rw [mul_pow] at hp1
      have hmul := mul_le_mul_of_nonneg_left hp1 (show (0 : ℝ) ≤ (2 / r) ^ K by positivity)
      rw [← mul_assoc, ← mul_pow, show (2 / r) * (r / 2) = 1 by field_simp [hr.ne'], one_pow, one_mul] at hmul; linarith
    have hexp_eq : Real.exp (-r * (n : ℝ)) * Real.exp ((r / 2) * ((n : ℝ) + 1)) = Real.exp (r / 2) * (Real.exp (-(r / 2))) ^ n := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc _ ≤ Real.exp (-r * (n : ℝ)) * (C * ((K.factorial : ℝ) * (2 / r) ^ K * Real.exp ((r / 2) * ((n : ℝ) + 1)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp2 hC) (Real.exp_pos _).le
      _ = C * (K.factorial : ℝ) * (2 / r) ^ K * (Real.exp (-r * (n : ℝ)) * Real.exp ((r / 2) * ((n : ℝ) + 1))) := by ring
      _ = D * (Real.exp (-(r / 2))) ^ n := by rw [hexp_eq]; dsimp [D]; ring
  have hsum : Summable (fun n : ℕ => D * (Real.exp (-(r / 2))) ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))).mul_left D
  exact hlin_le.trans_lt ((ENNReal.tsum_le_tsum fun n => ENNReal.ofReal_le_ofReal (hterm n)).trans_lt
    (by rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum]; exact ENNReal.ofReal_lt_top))

/-- Laplace tempering of `snagTemperedMeasure` derived from Schwartz continuity via rescaled Gaussians. -/
theorem snag_tempered (hspec : (snagCovariantMomentumPVM U hU).E ClosedForwardCone = 1)
    (T : Fin d → TestFn4D →ₗ[ℂ] H) (hT_cont : ∀ α, Continuous (T α))
    (hT_trans : ∀ α a f, U (poincareTrans a) (T α f) = T α (poincareTestAct (poincareTrans a) f))
    (α β : Fin d) {r : ℝ} (hr : 0 < r) :
    let ψ := fun γ => T γ gaussChi0
    Integrable (fun p : Momentum => Real.exp (-r * p 0) * ‖snagDensity U hU ψ p α β‖) (snagTemperedMeasure U hU ψ) := by
  dsimp only; let ψ := fun γ => T γ gaussChi0; let ν := snagTemperedMeasure U hU ψ
  have hbd (γ : Fin d) : ∃ (s : Finset (ℕ × ℕ)) (C : NNReal), ∀ f : TestFn4D,
      ‖T γ f‖ ≤ (C : ℝ) * ∑ kn ∈ s, SchwartzMap.seminorm ℂ kn.1 kn.2 f := by
    obtain ⟨s, C, -, hq⟩ := Seminorm.bound_of_continuous (schwartz_withSeminorms ℂ Momentum ℂ) ((normSeminorm ℂ H).comp (T γ)) (continuous_norm.comp (hT_cont γ))
    refine ⟨s, C, fun f => (hq f).trans (mul_le_mul_of_nonneg_left ?_ C.coe_nonneg)⟩
    clear hq; induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sup_insert, Finset.sum_insert ha, Seminorm.sup_apply]
      exact max_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => apply_nonneg _ _)) (ih.trans (le_add_of_nonneg_left (apply_nonneg _ _)))
  choose s C hC using hbd
  let K : ℕ := 4 + Finset.univ.sup fun γ : Fin d => (s γ).sup Prod.snd
  set B : ℝ := ∑ γ : Fin d, ((C γ : ℝ) * ∑ kn ∈ s γ, SchwartzMap.seminorm ℂ kn.1 kn.2 gaussChi0) ^ 2
  set c₀ : ℝ := (2 * Real.pi) ^ 2 * Real.exp (-2); have hc₀ : 0 < c₀ := by positivity
  have hpoly (R : ℝ) (hR : 1 ≤ R) : ν (Metric.closedBall 0 R) ≤ ENNReal.ofReal ((B / c₀ ^ 2) * R ^ (2 * K)) := by
    have hRpos : 0 < R := by linarith
    have hsum_le : ∑ γ : Fin d, ‖T γ (gaussScale hRpos)‖ ^ 2 ≤ B * R ^ (2 * K) := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun γ _ => ?_
      have hTγ : ‖T γ (gaussScale hRpos)‖ ≤ ((C γ : ℝ) * ∑ kn ∈ s γ, SchwartzMap.seminorm ℂ kn.1 kn.2 gaussChi0) * R ^ K := by
        calc _ ≤ (C γ : ℝ) * ∑ kn ∈ s γ, (R ^ (4 + kn.2) * SchwartzMap.seminorm ℂ kn.1 kn.2 gaussChi0) :=
                (hC γ _).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun kn _ => seminorm_gaussScale_le hR kn.1 kn.2) (C γ).coe_nonneg)
          _ ≤ (C γ : ℝ) * ∑ kn ∈ s γ, (R ^ K * SchwartzMap.seminorm ℂ kn.1 kn.2 gaussChi0) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun kn hkn => mul_le_mul_of_nonneg_right
                  (pow_le_pow_right₀ hR (Nat.add_le_add_left ((Finset.le_sup (f := Prod.snd) hkn).trans (Finset.le_sup (f := fun γ => (s γ).sup Prod.snd) (Finset.mem_univ γ))) 4))
                  (apply_nonneg _ _)) (C γ).coe_nonneg
          _ = _ := by rw [← Finset.mul_sum]; ring
      exact (pow_le_pow_left₀ (norm_nonneg _) hTγ 2).trans_eq (by rw [mul_pow, ← pow_mul, mul_comm K 2])
    have hlin : ENNReal.ofReal (c₀ ^ 2) * ν (Metric.closedBall 0 R) ≤ ENNReal.ofReal (B * R ^ (2 * K)) := by
      calc ENNReal.ofReal (c₀ ^ 2) * ν (Metric.closedBall 0 R) = ∫⁻ _ in Metric.closedBall 0 R, ENNReal.ofReal (c₀ ^ 2) ∂ν := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ p in Metric.closedBall 0 R, ENNReal.ofReal (‖minkFourierPos (gaussScale hRpos) p‖ ^ 2) ∂ν :=
            setLIntegral_mono (((continuous_minkFourierPos _).norm.pow 2).measurable.ennreal_ofReal) fun p hp =>
              ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hc₀.le (norm_minkFourierPos_gaussScale_ge hRpos hp) 2)
        _ ≤ ∫⁻ p, ENNReal.ofReal (‖minkFourierPos (gaussScale hRpos) p‖ ^ 2) ∂ν := setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal (∑ γ : Fin d, ‖T γ (gaussScale hRpos)‖ ^ 2) := snagTemperedMeasure_diag_lintegral U hU T hT_cont hT_trans (gaussScale hRpos)
        _ ≤ ENNReal.ofReal (B * R ^ (2 * K)) := ENNReal.ofReal_le_ofReal hsum_le
    have hc_ne : ENNReal.ofReal (c₀ ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have hmul : (ENNReal.ofReal (c₀ ^ 2))⁻¹ * (ENNReal.ofReal (c₀ ^ 2) * ν (Metric.closedBall 0 R)) ≤
        (ENNReal.ofReal (c₀ ^ 2))⁻¹ * ENNReal.ofReal (B * R ^ (2 * K)) :=
      mul_le_mul_of_nonneg_left hlin (bot_le : (0 : ℝ≥0∞) ≤ _)
    rw [← mul_assoc, ENNReal.inv_mul_cancel hc_ne ENNReal.ofReal_ne_top, one_mul,
      ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)] at hmul
    exact hmul.trans_eq (by congr 1; ring)
  have hexp := integrable_exp_neg_of_ball_poly_bound (snagTemperedMeasure_support U hU hspec ψ) (by positivity) hpoly hr
  exact hexp.mono' ((Real.continuous_exp.comp (continuous_const.mul (continuous_apply 0))).aestronglyMeasurable.mul
    (snagDensity_measurable U hU ψ α β).norm.aestronglyMeasurable)
    (ae_of_all _ fun p => by
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))]
      exact mul_le_of_le_one_right (Real.exp_pos _).le ((snagDensity_props U hU ψ p).2.1 α β))

end SNAGTempering

end
end EverythingIsALie.Spacetime.Wightman
