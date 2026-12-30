/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.UnconditionalDynamicalCPT4DOp
import SymmetryPhysics.Spacetime.Wightman.FreeScalarRealSpectral4D

/-!
# Non-Constant 0+1-Particle Massive Klein–Gordon Truncation CPT Operator Witness

Constructs the genuine non-constant **0+1-particle truncation** (`freeScalar01Field hm`, `m > 0`)
on `FreeScalar01Hilbert hm ⊆ BosonicFockHilbert m` (spanned by `Ω` and `φ(f) Ω`) and instantiates
`unconditional_cpt_operator_from_spectral_wlc` on it.

**Scope note:** `freeScalar01Field hm` satisfies all `WightmanField4D` axioms (strongly continuous
`PoincareCover` representation, SNAG forward-cone spectral condition, cyclic vacuum, Poincaré
covariance, exact `onShellMomentumMeasure hm` 2-point function, and weak local commutativity of
all `n`-point vacuum expectations), while being a 0+1-particle truncation that is **not**
spacelike-local on 1-particle states (unlike the full local Fock field `freeScalarWightmanField`).

1. **Mass-shell tempering (`integrable_inv_poly6_onShellMomentumMeasure`):** `((1 + ‖p‖)^6)⁻¹ ∈ L¹`.
2. **0+1-Particle Hilbert space & truncated field (`FreeScalar01Hilbert`, `freeScalar01Field`).**
3. **Constructive antiunitary `Θ` (`freeScalar01Field_unconditional_cpt_witness`):** Polynomially-tempered
   spectral representation on `(V̄₊)^(n - 1)` + WLC at Jost points ⇒ antiunitary CPT involution `Θ`
   with `Θ Ω = Ω`, `Θ (U(a, A) ψ) = U(-a, A) (Θ ψ)`, and `Θ (φ(f) ψ) = φ†(cptTestFn f) (Θ ψ)`.
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix ENNReal InnerProductSpace

noncomputable section

/-! ### Section 1: Continuity and Polynomial Tempering of the 4D Mass-Shell Measure -/

lemma continuous_onShellFourMom_cpt {m : ℝ} (hm : 0 < m) : Continuous (onShellFourMom hm) :=
  continuous_pi fun μ => by
    fin_cases μ
    · exact (continuous_massShellEnergy m).congr fun q => (onShellFourMom_zero hm q).symm
    · exact (continuous_apply (0 : Fin 3)).congr fun q => (onShellFourMom_one hm q).symm
    · exact (continuous_apply (1 : Fin 3)).congr fun q => (onShellFourMom_two hm q).symm
    · exact (continuous_apply (2 : Fin 3)).congr fun q => (onShellFourMom_three hm q).symm
lemma omegaMass_pos_cpt {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) : 0 < omegaMass m q := by
  have h := (massShellChart hm q).2.2; rwa [show ((massShellChart hm q : Momentum) 0) = omegaMass m q from onShellFourMom_zero hm q] at h
lemma integrable_inv_poly6_onShellMomentumMeasure {m : ℝ} (hm : 0 < m) :
    Integrable (fun p : Momentum => ((1 + ‖p‖) ^ 6)⁻¹) (onShellMomentumMeasure hm) := by
  have hcont : Continuous fun p : Momentum => ((1 + ‖p‖) ^ 6)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun p => (pow_pos (by linarith [norm_nonneg p]) 6).ne'
  rw [onShellMomentumMeasure, integrable_map_measure hcont.aestronglyMeasurable (continuous_onShellFourMom_cpt hm).measurable.aemeasurable]
  have h3D : Integrable (fun q : Fin 3 → ℝ => ∏ i : Fin 3, (1 + q i ^ 2)⁻¹) volume := by
    rw [volume_pi]; exact Integrable.fin_nat_prod (μ := fun _ : Fin 3 => (volume : Measure ℝ)) fun _ => integrable_inv_one_add_sq
  refine ((h3D.smul_measure ENNReal.ofReal_ne_top).mono_measure (lorentzInvMeasure_le_volume hm)).mono'
    (hcont.comp (continuous_onShellFourMom_cpt hm)).aestronglyMeasurable (ae_of_all _ fun q => ?_)
  have hnorm : ‖onShellFourMom hm q‖ = omegaMass m q := by
    rw [norm_eq_coord_zero_of_mem_closedForwardCone (onShellFourMom_mem_closedForwardCone hm q), onShellFourMom_zero]
  have hw_nn : 0 ≤ omegaMass m q := (omegaMass_pos_cpt hm q).le
  dsimp only [Function.comp_apply]
  rw [hnorm, Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (by linarith) 6)), Finset.prod_inv_distrib (f := fun i : Fin 3 => 1 + q i ^ 2)]
  refine inv_anti₀ (Finset.prod_pos fun i _ => by positivity) ?_
  have hi (i : Fin 3) : 1 + q i ^ 2 ≤ (1 + omegaMass m q) ^ 2 := by
    have hsq : q i ^ 2 ≤ omegaMass m q ^ 2 := by rw [← sq_abs (q i)]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_le_omegaMass m q i) 2
    nlinarith
  calc ∏ i : Fin 3, (1 + q i ^ 2) ≤ ∏ _i : Fin 3, (1 + omegaMass m q) ^ 2 :=
        Finset.prod_le_prod (fun _ _ => by positivity) fun i _ => hi i
    _ = (1 + omegaMass m q) ^ 6 := by simp [← pow_mul]

/-! ### Section 2: Closed 0+1-Particle Massive Klein–Gordon Hilbert Space and Truncated Field -/

/-- Closed 0+1-particle massive Klein–Gordon subspace inside `BosonicFockHilbert m`. -/
def freeScalar01Subspace {m : ℝ} (hm : 0 < m) : Submodule ℂ (BosonicFockHilbert m) :=
  (Submodule.span ℂ ({bosonicFockVac m} ∪ Set.range fun f : TestFn4D =>
    (freeScalarDomainOp hm f ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m))).topologicalClosure
private lemma isClosed_freeScalar01Subspace {m : ℝ} (hm : 0 < m) :
    IsClosed (freeScalar01Subspace hm : Set (BosonicFockHilbert m)) := Submodule.isClosed_topologicalClosure _
/-- Complete Hilbert space `H₀₁ ⊆ BosonicFockHilbert m` spanned by the vacuum and 1-particle states. -/
def FreeScalar01Hilbert {m : ℝ} (hm : 0 < m) : Type := ↥(freeScalar01Subspace hm)
instance freeScalar01Hilbert_normedAddCommGroup {m : ℝ} (hm : 0 < m) :
    NormedAddCommGroup (FreeScalar01Hilbert hm) := Submodule.normedAddCommGroup (freeScalar01Subspace hm)
instance freeScalar01Hilbert_innerProductSpace {m : ℝ} (hm : 0 < m) :
    InnerProductSpace ℂ (FreeScalar01Hilbert hm) := Submodule.innerProductSpace (freeScalar01Subspace hm)
instance freeScalar01Hilbert_complete {m : ℝ} (hm : 0 < m) :
    CompleteSpace (FreeScalar01Hilbert hm) := (isClosed_freeScalar01Subspace hm).completeSpace_coe
/-- Underlying vector in `BosonicFockHilbert m`. -/
def freeScalar01Val {m : ℝ} {hm : 0 < m} (ψ : FreeScalar01Hilbert hm) : BosonicFockHilbert m :=
  Subtype.val (p := fun x => x ∈ freeScalar01Subspace hm) ψ
private lemma freeScalar01Val_mem {m : ℝ} {hm : 0 < m} (ψ : FreeScalar01Hilbert hm) :
    freeScalar01Val ψ ∈ freeScalar01Subspace hm := Subtype.property (p := fun x => x ∈ freeScalar01Subspace hm) ψ
private def freeScalar01Mk {m : ℝ} {hm : 0 < m} (ψ : BosonicFockHilbert m) (hψ : ψ ∈ freeScalar01Subspace hm) : FreeScalar01Hilbert hm := ⟨ψ, hψ⟩
private lemma freeScalar01_ext {m : ℝ} {hm : 0 < m} {ψ χ : FreeScalar01Hilbert hm} (h : freeScalar01Val ψ = freeScalar01Val χ) : ψ = χ := Subtype.ext h
private lemma freeScalar01Val_inner {m : ℝ} {hm : 0 < m} (ψ χ : FreeScalar01Hilbert hm) : ⟪ψ, χ⟫_ℂ = ⟪freeScalar01Val ψ, freeScalar01Val χ⟫_ℂ := rfl
private lemma freeScalar01Val_norm {m : ℝ} {hm : 0 < m} (ψ : FreeScalar01Hilbert hm) : ‖ψ‖ = ‖freeScalar01Val ψ‖ := rfl

private lemma freeScalar01Subspace_poincare_inv {m : ℝ} (hm : 0 < m) (g : PoincareCover)
    {ψ : BosonicFockHilbert m} (hψ : ψ ∈ freeScalar01Subspace hm) :
    bosonicFockPoincareRep hm g ψ ∈ freeScalar01Subspace hm := by
  have hgen : Submodule.span ℂ ({bosonicFockVac m} ∪ Set.range fun f : TestFn4D =>
      (freeScalarDomainOp hm f ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m)) ≤
      (freeScalar01Subspace hm).comap (bosonicFockPoincareRep hm g).toLinearMap := by
    refine Submodule.span_le.mpr ?_; rintro _ (rfl | ⟨f, rfl⟩)
    · change bosonicFockPoincareRep hm g (bosonicFockVac m) ∈ freeScalar01Subspace hm
      rw [bosonicFockVac_inv hm g]; exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inl rfl))
    · change bosonicFockPoincareRep hm g (freeScalarDomainOp hm f ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m) ∈ freeScalar01Subspace hm
      rw [freeScalarDomainOp_poincare_covariant hm g f]
      have hvac : (⟨bosonicFockPoincareRep hm g (bosonicFockVac m), bosonicFockDomain_poincare_inv hm g (bosonicFockVac_mem_domain m)⟩ : bosonicFockDomain m) =
          ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ := Subtype.ext (bosonicFockVac_inv hm g)
      rw [hvac]; exact Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inr ⟨poincareTestAct g f, rfl⟩))
  have hcl : IsClosed (((freeScalar01Subspace hm).comap (bosonicFockPoincareRep hm g).toLinearMap :
      Submodule ℂ (BosonicFockHilbert m)) : Set (BosonicFockHilbert m)) :=
    (isClosed_freeScalar01Subspace hm).preimage (bosonicFockPoincareRep hm g).continuous
  exact Submodule.topologicalClosure_minimal _ hgen hcl hψ

private def freeScalar01PoincareRep {m : ℝ} (hm : 0 < m) :
    PoincareCover →* (FreeScalar01Hilbert hm →ₗᵢ[ℂ] FreeScalar01Hilbert hm) where
  toFun g :=
    { toLinearMap :=
        { toFun := fun ψ => freeScalar01Mk (bosonicFockPoincareRep hm g (freeScalar01Val ψ))
            (freeScalar01Subspace_poincare_inv hm g (freeScalar01Val_mem ψ))
          map_add' := fun _ _ => freeScalar01_ext (map_add _ _ _)
          map_smul' := fun _ _ => freeScalar01_ext (map_smul _ _ _) }
      norm_map' := fun ψ => (bosonicFockPoincareRep hm g).norm_map (freeScalar01Val ψ) }
  map_one' := LinearIsometry.ext fun ψ => freeScalar01_ext (by
    change bosonicFockPoincareRep hm 1 (freeScalar01Val ψ) = freeScalar01Val ψ; simp)
  map_mul' g₁ g₂ := LinearIsometry.ext fun ψ => freeScalar01_ext (by
    change bosonicFockPoincareRep hm (g₁ * g₂) (freeScalar01Val ψ) =
      bosonicFockPoincareRep hm g₁ (bosonicFockPoincareRep hm g₂ (freeScalar01Val ψ))
    rw [map_mul]; rfl)

private lemma fockDomEquiv_symm_vac_01 (m : ℝ) :
    (fockDomEquiv m).symm ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ = bosonVac m := by
  have h := congr_arg Subtype.val ((fockDomEquiv m).apply_symm_apply ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩)
  rw [fockDomEquiv_coe] at h; exact fockDomEmbed_injective m h

private lemma freeScalarDomainOp_vac_coe {m : ℝ} (hm : 0 < m) (f : TestFn4D) :
    (freeScalarDomainOp hm f ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m) =
      fockDomEmbed m (freeScalarField hm (schwartzToFreeTestFn hm f) (bosonVac m)) := by
  change (fockDomEquiv m (freeScalarField hm (schwartzToFreeTestFn hm f)
    ((fockDomEquiv m).symm ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩)) : BosonicFockHilbert m) = _
  rw [fockDomEquiv_symm_vac_01 m, fockDomEquiv_coe]

private lemma freeScalar01Vac_orth_onePart {m : ℝ} (hm : 0 < m) (f : TestFn4D) :
    ⟪bosonicFockVac m, (freeScalarDomainOp hm f ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m)⟫_ℂ = 0 := by
  rw [freeScalarDomainOp_vac_coe hm f, ← inner_conj_symm,
    show bosonicFockVac m = fockDomEmbed m (bosonVac m) from rfl, fockDomEmbed_inner]
  simp only [freeScalarField, LinearMap.add_apply, annihilOp_vac, zero_add, fockInner_createOp_left, fockInner_zero_right, map_zero]

lemma freeScalar01_twoPoint_inner {m : ℝ} (hm : 0 < m) (f₀ f₁ : TestFn4D) :
    ⟪(freeScalarDomainOp hm (conjTestFn f₀) ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m),
      (freeScalarDomainOp hm f₁ ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m)⟫_ℂ =
      ∫ p : Momentum, minkFourierPos f₀ (-p) * minkFourierPos f₁ p ∂(onShellMomentumMeasure hm) := by
  rw [freeScalarDomainOp_vac_coe hm (conjTestFn f₀), freeScalarDomainOp_vac_coe hm f₁,
    fockDomEmbed_inner, freeScalarField_w2_sesq hm]
  unfold freeScalarW2
  have hcont_m (h : TestFn4D) : Continuous (minkFourierPos h) :=
    continuous_of_dominated (bound := fun x : Momentum => ‖h x‖)
      (fun p => (h.continuous.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (by unfold minkDot; fun_prop))))).aestronglyMeasurable)
      (fun p => ae_of_all _ fun x => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one])
      h.integrable.norm (ae_of_all _ fun x => continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (by unfold minkDot; fun_prop)))))
  have hcont_prod : Continuous fun p : Momentum => minkFourierPos f₀ (-p) * minkFourierPos f₁ p :=
    ((hcont_m f₀).comp continuous_neg).mul (hcont_m f₁)
  rw [onShellMomentumMeasure, integral_map (continuous_onShellFourMom_cpt hm).measurable.aemeasurable hcont_prod.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  dsimp only [fourierOnShell, schwartzToFreeTestFn]; rw [← minkFourierPos_eq_fourier4D, ← minkFourierPos_eq_fourier4D]; congr 1
  have hconj (p : Momentum) : star (minkFourierPos (conjTestFn f₀) p) = minkFourierPos f₀ (-p) := by
    unfold minkFourierPos
    have hstar : star (∫ x : Momentum, conjTestFn f₀ x * Complex.exp (I * (minkDot p x : ℂ))) =
        ∫ x : Momentum, star (conjTestFn f₀ x * Complex.exp (I * (minkDot p x : ℂ))) := by
      simpa [Complex.star_def] using (Complex.conjCLE.integral_comp_comm (φ := fun x : Momentum =>
        conjTestFn f₀ x * Complex.exp (I * (minkDot p x : ℂ)))).symm
    rw [hstar]; refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only; rw [Complex.star_def, map_mul, ← Complex.star_def, conjTestFn_apply, star_star, Complex.star_def, ← Complex.exp_conj]
    congr 2; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, minkDot, Pi.neg_apply]; push_cast; ring
  exact hconj (onShellFourMom hm q)

private def freeScalar01Vac {m : ℝ} (hm : 0 < m) : FreeScalar01Hilbert hm :=
  freeScalar01Mk (bosonicFockVac m) (Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inl rfl)))
private def freeScalar01OnePart {m : ℝ} (hm : 0 < m) (f : TestFn4D) : FreeScalar01Hilbert hm :=
  freeScalar01Mk (freeScalarDomainOp hm f ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m)
    (Submodule.le_topologicalClosure _ (Submodule.subset_span (Or.inr ⟨f, rfl⟩)))
private def freeScalar01Op {m : ℝ} (hm : 0 < m) (f : TestFn4D) :
    (⊤ : Submodule ℂ (FreeScalar01Hilbert hm)) →ₗ[ℂ] (⊤ : Submodule ℂ (FreeScalar01Hilbert hm)) where
  toFun ψ := ⟨⟪freeScalar01OnePart hm (conjTestFn f), ψ.1⟫_ℂ • freeScalar01Vac hm +
    ⟪freeScalar01Vac hm, ψ.1⟫_ℂ • freeScalar01OnePart hm f, trivial⟩
  map_add' _ _ := Subtype.ext (by simp [inner_add_right, add_smul]; abel)
  map_smul' _ _ := Subtype.ext (by simp [inner_smul_right, smul_add, smul_smul])
private lemma freeScalar01Op_apply {m : ℝ} (hm : 0 < m) (f : TestFn4D) (ψ : (⊤ : Submodule ℂ (FreeScalar01Hilbert hm))) :
    (freeScalar01Op hm f ψ : FreeScalar01Hilbert hm) =
      ⟪freeScalar01OnePart hm (conjTestFn f), ψ.1⟫_ℂ • freeScalar01Vac hm +
        ⟪freeScalar01Vac hm, ψ.1⟫_ℂ • freeScalar01OnePart hm f := rfl

private lemma freeScalar01Op_vac {m : ℝ} (hm : 0 < m) (f : TestFn4D) :
    (freeScalar01Op hm f ⟨freeScalar01Vac hm, trivial⟩ : FreeScalar01Hilbert hm) = freeScalar01OnePart hm f := by
  rw [freeScalar01Op_apply, freeScalar01Val_inner, freeScalar01Val_inner]
  have h1 : ⟪freeScalar01Val (freeScalar01OnePart hm (conjTestFn f)), freeScalar01Val (freeScalar01Vac hm)⟫_ℂ = 0 := by
    rw [← inner_conj_symm]; exact (congr_arg (starRingEnd ℂ) (freeScalar01Vac_orth_onePart hm (conjTestFn f))).trans (map_zero _)
  have h2 : ⟪freeScalar01Val (freeScalar01Vac hm), freeScalar01Val (freeScalar01Vac hm)⟫_ℂ = 1 := by
    change ⟪bosonicFockVac m, bosonicFockVac m⟫_ℂ = 1; rw [inner_self_eq_norm_sq_to_K, bosonicFockVac_norm m]; simp
  rw [h1, h2, zero_smul, one_smul, zero_add]

private lemma freeScalar01Op_vac_val {m : ℝ} (hm : 0 < m) (f : TestFn4D) :
    freeScalar01Val (freeScalar01Op hm f ⟨freeScalar01Vac hm, trivial⟩ : FreeScalar01Hilbert hm) =
      (freeScalarDomainOp hm f ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m) :=
  congr_arg freeScalar01Val (freeScalar01Op_vac hm f)

private lemma freeScalar01PoincareRep_trans_cont {m : ℝ} (hm : 0 < m) (ψ : FreeScalar01Hilbert hm) :
    Continuous fun a : Momentum => freeScalar01PoincareRep hm ⟨1, a⟩ ψ :=
  Metric.continuous_iff.mpr fun a ε hε => by
    obtain ⟨δ, hδ, h⟩ := Metric.continuous_iff.mp (bosonicFockPoincareRep_trans_continuous hm (freeScalar01Val ψ)) a ε hε
    exact ⟨δ, hδ, fun b hb => h b hb⟩

private lemma pvm_compl_eq_zero_of_eq_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (P : CovariantMomentumPVM U)
    {s : Set Momentum} (hs : MeasurableSet s) (h1 : P.E s = 1) : P.E sᶜ = 0 := by
  rw [pvm_compl P hs, h1, sub_self]

private lemma freeScalar01_spectral_condition {m : ℝ} (hm : 0 < m) :
    (snagCovariantMomentumPVM (freeScalar01PoincareRep hm) (freeScalar01PoincareRep_trans_cont hm)).E
      ClosedForwardCone = 1 := by
  let P0 := snagCovariantMomentumPVM (freeScalar01PoincareRep hm) (freeScalar01PoincareRep_trans_cont hm)
  let Pf := snagCovariantMomentumPVM (bosonicFockPoincareRep hm) (bosonicFockPoincareRep_trans_continuous hm)
  have hPf0 : Pf.E ClosedForwardConeᶜ = 0 :=
    pvm_compl_eq_zero_of_eq_one Pf closedForwardCone_measurable (bosonicFockPoincareRep_spectral_condition hm)
  refine ContinuousLinearMap.ext fun ψ => ?_
  have hμ : P0.spectralMeasure ψ = Pf.spectralMeasure (freeScalar01Val ψ) :=
    measure_eq_of_minkFourier_eq fun a => by rw [← P0.trans_spectral a ψ, ← Pf.trans_spectral a (freeScalar01Val ψ)]; rfl
  have hnorm : ‖P0.E ClosedForwardConeᶜ ψ‖ ^ 2 = 0 := by
    have h1 := P0.spectralMeasure_apply ψ closedForwardCone_measurable.compl
    rw [hμ, Pf.spectralMeasure_apply (freeScalar01Val ψ) closedForwardCone_measurable.compl, hPf0] at h1
    simp only [_root_.zero_apply, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero] at h1
    exact (ENNReal.ofReal_eq_zero.mp h1.symm).antisymm (sq_nonneg _)
  have hc : P0.E ClosedForwardConeᶜ ψ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  have hcomp := congr_arg (fun T : FreeScalar01Hilbert hm →L[ℂ] FreeScalar01Hilbert hm => T ψ) (pvm_compl P0 closedForwardCone_measurable)
  change P0.E ClosedForwardConeᶜ ψ = ψ - P0.E ClosedForwardCone ψ at hcomp
  rw [hc] at hcomp; exact (sub_eq_zero.mp hcomp.symm).symm

/-- **Non-Constant 0+1-Particle Massive Klein–Gordon Truncation (`WightmanField4D`, `m > 0`):**
Lives on `FreeScalar01Hilbert hm ⊆ BosonicFockHilbert m` with exact `bosonicFockPoincareRep`
action, SNAG forward-cone spectral condition, exact `onShellMomentumMeasure hm` 2-point function,
and nonzero orthogonal 1-particle state `φ(f₀) Ω` (a 0+1-particle truncation, non-local on
1-particle states). -/
def freeScalar01Field {m : ℝ} (hm : 0 < m) : WightmanField4D scalarSpinorRep (FreeScalar01Hilbert hm) where
  U := freeScalar01PoincareRep hm
  U_trans_cont := freeScalar01PoincareRep_trans_cont hm
  spectral_condition := freeScalar01_spectral_condition hm
  Ω := freeScalar01Vac hm
  Ω_norm := bosonicFockVac_norm m
  Ω_inv g := freeScalar01_ext (bosonicFockVac_inv hm g)
  domain := ⊤
  domain_dense := dense_univ
  Ω_mem_domain := trivial
  domain_poincare_inv _ _ _ := trivial
  field _ := freeScalar01Op hm
  fieldAdj _ := freeScalar01Op hm
  field_adj_inner _ f ψ χ := by
    have hcc : conjTestFn (conjTestFn f) = f := by ext x; simp [conjTestFn_apply]
    change ⟪⟪freeScalar01OnePart hm (conjTestFn f), ψ.1⟫_ℂ • freeScalar01Vac hm +
      ⟪freeScalar01Vac hm, ψ.1⟫_ℂ • freeScalar01OnePart hm f, χ.1⟫_ℂ =
      ⟪ψ.1, ⟪freeScalar01OnePart hm (conjTestFn (conjTestFn f)), χ.1⟫_ℂ • freeScalar01Vac hm +
        ⟪freeScalar01Vac hm, χ.1⟫_ℂ • freeScalar01OnePart hm (conjTestFn f)⟫_ℂ
    rw [hcc, inner_add_left, inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      inner_conj_symm ψ.1 (freeScalar01OnePart hm (conjTestFn f)), inner_conj_symm ψ.1 (freeScalar01Vac hm)]; ring
  poincare_covariant g α f ψ := by
    have h1 : ∀ β : Fin 1, scalarSpinorRep.toRealRep g.rot⁻¹ α β = 1 := fun β => by fin_cases α; fin_cases β; rfl
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, h1, one_smul]
    have hvac : freeScalar01PoincareRep hm g (freeScalar01Vac hm) = freeScalar01Vac hm :=
      freeScalar01_ext (bosonicFockVac_inv hm g)
    have hact (h : TestFn4D) : freeScalar01PoincareRep hm g (freeScalar01OnePart hm h) =
        freeScalar01OnePart hm (poincareTestAct g h) := by
      apply freeScalar01_ext
      change bosonicFockPoincareRep hm g (freeScalarDomainOp hm h ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m) = _
      rw [freeScalarDomainOp_poincare_covariant hm g h]
      have hv : (⟨bosonicFockPoincareRep hm g (bosonicFockVac m), bosonicFockDomain_poincare_inv hm g (bosonicFockVac_mem_domain m)⟩ : bosonicFockDomain m) =
          ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ := Subtype.ext (bosonicFockVac_inv hm g)
      rw [hv]; rfl
    have hpc : poincareTestAct g (conjTestFn f) = conjTestFn (poincareTestAct g f) := rfl
    change freeScalar01PoincareRep hm g (⟪freeScalar01OnePart hm (conjTestFn f), ψ.1⟫_ℂ • freeScalar01Vac hm +
      ⟪freeScalar01Vac hm, ψ.1⟫_ℂ • freeScalar01OnePart hm f) =
      ⟪freeScalar01OnePart hm (conjTestFn (poincareTestAct g f)), freeScalar01PoincareRep hm g ψ.1⟫_ℂ • freeScalar01Vac hm +
      ⟪freeScalar01Vac hm, freeScalar01PoincareRep hm g ψ.1⟫_ℂ • freeScalar01OnePart hm (poincareTestAct g f)
    rw [map_add, map_smul, map_smul, hvac, hact f,
      ← ((freeScalar01PoincareRep hm g).inner_map_map (freeScalar01OnePart hm (conjTestFn f)) ψ.1),
      ← ((freeScalar01PoincareRep hm g).inner_map_map (freeScalar01Vac hm) ψ.1), hact (conjTestFn f), hpc, hvac]
  twoPoint := freeScalarKallenLehmannTwoPoint hm
  norm_sq_field_vac _ f := by rw [freeScalar01Val_norm, freeScalar01Op_vac_val hm f]; exact freeScalarDomainOp_norm_sq_vac hm f
  norm_sq_fieldAdj_vac _ f := by rw [freeScalar01Val_norm, freeScalar01Op_vac_val hm f]; exact freeScalarDomainOp_norm_sq_vac hm f

/-! ### Section 3: Polynomially-Tempered Spectral Representation & Constructive Antiunitary `Θ` -/

private def coordMeasure01 {m : ℝ} (hm : 0 < m) (k : ℕ) : Measure Momentum :=
  if Even k then onShellMomentumMeasure hm else Measure.dirac 0

private lemma sigmaFinite_onShellMomentumMeasure {m : ℝ} (hm : 0 < m) : SigmaFinite (onShellMomentumMeasure hm) :=
  ⟨⟨{ set := fun n => { p : Momentum | ‖p‖ ≤ (n : ℝ) }, set_mem := fun _ => trivial
      finite := fun n => by
        have hc : (0 : ℝ) < ((1 + (n : ℝ)) ^ 6)⁻¹ := inv_pos.mpr (pow_pos (by positivity) 6)
        refine lt_of_le_of_lt (measure_mono fun p (hp : ‖p‖ ≤ (n : ℝ)) => ?_) ((integrable_inv_poly6_onShellMomentumMeasure hm).measure_ge_lt_top hc)
        change ((1 + (n : ℝ)) ^ 6)⁻¹ ≤ ((1 + ‖p‖) ^ 6)⁻¹; exact inv_anti₀ (pow_pos (by positivity) 6) (pow_le_pow_left₀ (by positivity) (by linarith) 6)
      spanning := Set.eq_univ_iff_forall.mpr fun p => by obtain ⟨n, hn⟩ := exists_nat_ge ‖p‖; exact Set.mem_iUnion.mpr ⟨n, hn⟩ }⟩⟩
private instance sigmaFinite_coordMeasure01 {m : ℝ} (hm : 0 < m) (k : ℕ) : SigmaFinite (coordMeasure01 hm k) := by
  unfold coordMeasure01; split_ifs; · exact sigmaFinite_onShellMomentumMeasure hm
  · infer_instance
private lemma coordMeasure01_support {m : ℝ} (hm : 0 < m) (k : ℕ) :
    coordMeasure01 hm k Spacetime.WightmanTube.ClosedForwardConeᶜ = 0 := by
  unfold coordMeasure01; split_ifs
  · rw [← closedForwardCone_eq]; exact onShellMomentumMeasure_support hm
  · have h0 : (0 : Momentum) ∈ Spacetime.WightmanTube.ClosedForwardCone := ⟨le_rfl, by simp [minkowskiQuad]⟩
    rw [← closedForwardCone_eq, Measure.dirac_apply' _ closedForwardCone_measurable.compl,
      closedForwardCone_eq, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h0)]
private lemma coordMeasure01_sl2_inv {m : ℝ} (hm : 0 < m) (k : ℕ) (A : SL2C) :
    Measure.map (sl2Act A) (coordMeasure01 hm k) = coordMeasure01 hm k := by
  unfold coordMeasure01; split_ifs
  · exact onShellMomentumMeasure_lorentz_inv hm A
  · have hmeas : Measurable (sl2Act A) := (sl2ActCLE A).continuous.measurable
    have h0 : sl2Act A 0 = 0 := (sl2ActCLE A).map_zero
    refine Measure.ext fun s hs => ?_
    rw [Measure.map_apply hmeas hs, Measure.dirac_apply' _ (hmeas hs), Measure.dirac_apply' _ hs]
    by_cases h : (0 : Momentum) ∈ s
    · rw [Set.indicator_of_mem (show (0 : Momentum) ∈ sl2Act A ⁻¹' s by simpa [h0] using h), Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem (show (0 : Momentum) ∉ sl2Act A ⁻¹' s by simpa [h0] using h), Set.indicator_of_notMem h]
private def spectralMeasure01 {m : ℝ} (hm : 0 < m) (n : ℕ) : Measure (Fin n → Momentum) :=
  if Odd n then Measure.pi fun j : Fin n => coordMeasure01 hm j.1 else 0
private def spectralDensity01 (n : ℕ) : (Fin n → Momentum) → ℂ := if Odd n then fun _ => 1 else fun _ => 0

private lemma spectralMeasure01_polyTempered {m : ℝ} (hm : 0 < m) (n : ℕ) :
    IsPolyTemperedSpectral n (spectralMeasure01 hm n) := by
  unfold spectralMeasure01; split_ifs with hodd
  · refine ⟨?_, 6 * n, ?_⟩
    · have hsub : (ClosedForwardConeConfig n)ᶜ ⊆ ⋃ j : Fin n,
          Set.univ.pi (Function.update (fun _ : Fin n => (Set.univ : Set Momentum)) j Spacetime.WightmanTube.ClosedForwardConeᶜ) := by
        intro p hp; have hex : ∃ j : Fin n, p j ∉ Spacetime.WightmanTube.ClosedForwardCone := by by_contra hall; push Not at hall; exact hp hall
        rcases hex with ⟨j, hj⟩; refine Set.mem_iUnion.mpr ⟨j, fun k _ => ?_⟩
        by_cases hkj : k = j
        · subst hkj; simpa using hj
        · simp [Function.update_of_ne hkj]
      refine measure_mono_null hsub (measure_iUnion_null fun j => ?_)
      rw [Measure.pi_pi]; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [coordMeasure01_support hm j.1])
    · have hcoord_int (j : Fin n) : Integrable (fun q : Momentum => ((1 + ‖q‖) ^ 6)⁻¹) (coordMeasure01 hm j.1) := by
        unfold coordMeasure01; split_ifs
        · exact integrable_inv_poly6_onShellMomentumMeasure hm
        · exact integrable_dirac (by simp)
      have hprod_int : Integrable (fun p : Fin n → Momentum => ∏ j : Fin n, ((1 + ‖p j‖) ^ 6)⁻¹)
          (Measure.pi fun j : Fin n => coordMeasure01 hm j.1) :=
        Integrable.fin_nat_prod (μ := fun j : Fin n => coordMeasure01 hm j.1) (fun j => hcoord_int j)
      have hcont : Continuous fun p : Fin n → Momentum => ((1 + ∑ j : Fin n, ‖p j‖) ^ (6 * n))⁻¹ :=
        Continuous.inv₀ (by fun_prop) fun p => (pow_pos (by linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => norm_nonneg (p j)]) _).ne'
      refine hprod_int.mono' hcont.aestronglyMeasurable (ae_of_all _ fun p => ?_)
      have hS : 0 ≤ ∑ j : Fin n, ‖p j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (by linarith) _)),
        Finset.prod_inv_distrib (f := fun j : Fin n => (1 + ‖p j‖) ^ 6)]
      refine inv_anti₀ (Finset.prod_pos fun j _ => pow_pos (by linarith [norm_nonneg (p j)]) 6) ?_
      calc ∏ j : Fin n, (1 + ‖p j‖) ^ 6
          ≤ ∏ _j : Fin n, (1 + ∑ i : Fin n, ‖p i‖) ^ 6 := Finset.prod_le_prod (fun _ _ => by positivity) fun j _ =>
              pow_le_pow_left₀ (by positivity) (by linarith [Finset.single_le_sum (fun i _ => norm_nonneg (p i)) (Finset.mem_univ j)]) 6
        _ = (1 + ∑ i : Fin n, ‖p i‖) ^ (6 * n) := by simp [← pow_mul]
  · exact ⟨by simp, 0, integrable_zero_measure⟩

private lemma spectralMeasure01_sl2_inv {m : ℝ} (hm : 0 < m) (n : ℕ) (A : SL2C) :
    Measure.map (sl2ActConfig A) (spectralMeasure01 hm n) = spectralMeasure01 hm n := by
  unfold spectralMeasure01; split_ifs with hodd
  · symm; refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply (continuous_sl2ActConfig A).measurable (MeasurableSet.univ_pi hs)]
    have hpre : sl2ActConfig A ⁻¹' Set.univ.pi s = Set.univ.pi (fun j => sl2Act A ⁻¹' s j) := by ext p; simp [sl2ActConfig]
    rw [hpre, Measure.pi_pi]; have hmeasA : Measurable (sl2Act A) := (sl2ActCLE A).continuous.measurable
    refine Finset.prod_congr rfl fun j _ => ?_
    have h := congr_arg (fun ν : Measure Momentum => ν (s j)) (coordMeasure01_sl2_inv hm j.1 A)
    rwa [Measure.map_apply hmeasA (hs j)] at h
  · simp

private lemma spectralMeasure01_rev_mp {m : ℝ} (hm : 0 < m) {n : ℕ} (hodd : Odd n) :
    MeasurePreserving (revRealConfig (m := n)) (spectralMeasure01 hm n) (spectralMeasure01 hm n) := by
  have hm_rev : Measurable (revRealConfig (m := n)) := (revRealConfigCLE n).continuous.measurable
  refine ⟨hm_rev, ?_⟩; simp only [spectralMeasure01, if_pos hodd]; symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm_rev (MeasurableSet.univ_pi hs)]
  have hpre : revRealConfig ⁻¹' Set.univ.pi s = Set.univ.pi (fun j => s (Fin.rev j)) := by
    ext p; simp only [Set.mem_preimage, Set.mem_univ_pi, revRealConfig]
    exact ⟨fun h j => by simpa [Fin.rev_rev] using h (Fin.rev j), fun h j => by simpa [Fin.rev_rev] using h (Fin.rev j)⟩
  rw [hpre, Measure.pi_pi]; rcases hodd with ⟨r, rfl⟩
  have hpar (j : Fin (2 * r + 1)) : coordMeasure01 hm j.1 = coordMeasure01 hm (Fin.rev j).1 := by
    unfold coordMeasure01; have hj := j.isLt
    have heq : Even j.1 ↔ Even (Fin.rev j).1 := by simp only [Nat.even_iff, Fin.val_rev]; omega
    simp [heq]
  calc ∏ j : Fin (2 * r + 1), coordMeasure01 hm j.1 (s (Fin.rev j))
      = ∏ j : Fin (2 * r + 1), coordMeasure01 hm (Fin.rev j).1 (s (Fin.rev j)) := Finset.prod_congr rfl fun j _ => by rw [hpar j]
    _ = ∏ j : Fin (2 * r + 1), coordMeasure01 hm j.1 (s j) := Equiv.prod_comp Fin.revPerm fun j => coordMeasure01 hm j.1 (s j)

private lemma two_mul_lt_odd {r : ℕ} (j : Fin (r + 1)) : 2 * j.1 < 2 * r + 1 := by have := j.isLt; omega

private lemma prod_even_fin {α : Type*} [CommMonoid α] {r : ℕ} (h : Fin (2 * r + 1) → α)
    (hodd : ∀ j : Fin (2 * r + 1), ¬ Even j.1 → h j = 1) :
    (∏ j : Fin (2 * r + 1), h j) = ∏ j : Fin (r + 1), h ⟨2 * j.1, two_mul_lt_odd j⟩ := by
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin (2 * r + 1) => Even j.1),
    Finset.prod_eq_one fun j hj => hodd j (Finset.mem_filter.mp hj).2, mul_one]
  refine Finset.prod_bij (fun j _ => ⟨j.1 / 2, by omega⟩) (fun _ _ => Finset.mem_univ _)
    (fun a ha b hb hab => by
      have hae := Nat.even_iff.mp (Finset.mem_filter.mp ha).2; have hbe := Nat.even_iff.mp (Finset.mem_filter.mp hb).2
      have hval : a.1 / 2 = b.1 / 2 := congr_arg Fin.val hab; ext; omega)
    (fun j _ => ⟨⟨2 * j.1, two_mul_lt_odd j⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨j.1, by dsimp; omega⟩⟩, by ext; dsimp; omega⟩)
    (fun j hj => by
      have hje := Nat.even_iff.mp (Finset.mem_filter.mp hj).2; congr 1; ext; dsimp; omega)

/-- **Non-Constant 0+1-Particle Massive Klein–Gordon Truncation Constructive Antiunitary CPT
Operator `Θ` Witness:**
Instantiates `unconditional_cpt_operator_from_spectral_wlc` on `freeScalar01Field hm` (`m > 0`, a
non-constant 0+1-particle truncation, non-local on 1-particle states), producing the antiunitary
CPT involution `Θ : FreeScalar01Hilbert hm ≃ₗᵢ⋆[ℂ] FreeScalar01Hilbert hm` with `Θ Ω = Ω`,
`Θ (U(a, A) ψ) = U(-a, A) (Θ ψ)`, the exact Borchers-word field transformation law
`Θ (φ(f) ψ) = φ†(cptTestFn f) (Θ ψ)`, and strict non-triviality `0 < ‖φ(f₀) Ω‖`. -/
theorem freeScalar01Field_unconditional_cpt_witness {m : ℝ} (hm : 0 < m) :
    (∃ f₀ : TestFn4D, 0 < ‖((freeScalar01Field hm).field 0 f₀ ⟨(freeScalar01Field hm).Ω, trivial⟩ : FreeScalar01Hilbert hm)‖) ∧
    ∃ Θ : FreeScalar01Hilbert hm ≃ₗᵢ⋆[ℂ] FreeScalar01Hilbert hm,
      (∀ ψ, Θ (Θ ψ) = ψ) ∧ (∀ ψ χ, ⟪Θ ψ, Θ χ⟫_ℂ = ⟪χ, ψ⟫_ℂ) ∧
      Θ (freeScalar01Field hm).Ω = (freeScalar01Field hm).Ω ∧
      (∀ (g : PoincareCover) (ψ : FreeScalar01Hilbert hm),
        Θ ((freeScalar01Field hm).U g ψ) = (freeScalar01Field hm).U ⟨g.rot, -g.trans⟩ (Θ ψ)) ∧
      (∀ (f : TestFn4D) (w : BorchersWord 1),
        Θ ((freeScalar01Field hm).field 0 f (evalWord (freeScalar01Field hm) w) : FreeScalar01Hilbert hm) =
          ((freeScalar01Field hm).fieldAdj 0 (cptTestFn f)
            ⟨Θ (evalWord (freeScalar01Field hm) w : FreeScalar01Hilbert hm), trivial⟩ : FreeScalar01Hilbert hm)) := by
  let F := freeScalar01Field hm
  let W2 (f₀ f₁ : TestFn4D) : ℂ := ∫ p : Momentum, minkFourierPos f₀ (-p) * minkFourierPos f₁ p ∂(onShellMomentumMeasure hm)
  have hvac_apply (f : TestFn4D) : freeScalar01Val (F.field 0 f ⟨F.Ω, trivial⟩ : FreeScalar01Hilbert hm) =
      (freeScalarDomainOp hm f ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m) :=
    freeScalar01Op_vac_val hm f
  have hstep2 (f₀ f₁ : TestFn4D) :
      (F.field 0 f₀ (F.field 0 f₁ ⟨F.Ω, trivial⟩) : FreeScalar01Hilbert hm) = W2 f₀ f₁ • F.Ω := by
    change (freeScalar01Op hm f₀ (freeScalar01Op hm f₁ ⟨freeScalar01Vac hm, trivial⟩) : FreeScalar01Hilbert hm) = _
    rw [freeScalar01Op_apply, show (freeScalar01Op hm f₁ ⟨freeScalar01Vac hm, trivial⟩ : FreeScalar01Hilbert hm) = freeScalar01OnePart hm f₁ from freeScalar01Op_vac hm f₁,
      freeScalar01Val_inner, freeScalar01Val_inner]
    have h0 : ⟪freeScalar01Val (freeScalar01Vac hm), freeScalar01Val (freeScalar01OnePart hm f₁)⟫_ℂ = 0 := freeScalar01Vac_orth_onePart hm f₁
    have h2 : ⟪freeScalar01Val (freeScalar01OnePart hm (conjTestFn f₀)), freeScalar01Val (freeScalar01OnePart hm f₁)⟫_ℂ = W2 f₀ f₁ :=
      freeScalar01_twoPoint_inner hm f₀ f₁
    rw [h0, h2, zero_smul, add_zero]; rfl
  have hcyc : Dense (borchersSubmodule F : Set (FreeScalar01Hilbert hm)) := by
    rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]; intro ψ _
    let emb : FreeScalar01Hilbert hm →ₗᵢ[ℂ] BosonicFockHilbert m :=
      { toLinearMap := { toFun := freeScalar01Val, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }, norm_map' := fun _ => rfl }
    have hsub : Submodule.span ℂ ({bosonicFockVac m} ∪ Set.range fun f : TestFn4D =>
        (freeScalarDomainOp hm f ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m)) ≤
        (borchersSubmodule F).topologicalClosure.map emb.toLinearMap := by
      refine Submodule.span_le.mpr ?_; rintro _ (rfl | ⟨f, rfl⟩)
      · exact ⟨F.Ω, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨[], rfl⟩), rfl⟩
      · exact ⟨(F.field 0 f ⟨F.Ω, trivial⟩ : FreeScalar01Hilbert hm),
          Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨[(false, 0, f)], rfl⟩), hvac_apply f⟩
    have hcl : IsClosed (((borchersSubmodule F).topologicalClosure.map emb.toLinearMap : Submodule ℂ (BosonicFockHilbert m)) : Set (BosonicFockHilbert m)) :=
      emb.isometry.isClosedEmbedding.isClosedMap _ (borchersSubmodule F).isClosed_topologicalClosure
    rcases Submodule.topologicalClosure_minimal _ hsub hcl (freeScalar01Val_mem ψ) with ⟨χ, hχ, hχeq⟩
    exact freeScalar01_ext hχeq ▸ hχ
  have heval_list : ∀ l : List TestFn4D,
      (Even l.length → ∃ c : ℂ, (evalWord F (l.map fun f => (false, (0 : Fin 1), f)) : FreeScalar01Hilbert hm) = c • F.Ω) ∧
      (Odd l.length → ⟪F.Ω, (evalWord F (l.map fun f => (false, (0 : Fin 1), f)) : FreeScalar01Hilbert hm)⟫_ℂ = 0) := by
    intro l; induction l using List.twoStepInduction with
    | nil => exact ⟨fun _ => ⟨1, by simp [evalWord]⟩, fun h => absurd h (by simp)⟩
    | singleton f₀ =>
      refine ⟨fun h => absurd h (by simp), fun _ => ?_⟩
      change ⟪bosonicFockVac m, freeScalar01Val (F.field 0 f₀ ⟨F.Ω, trivial⟩ : FreeScalar01Hilbert hm)⟫_ℂ = 0
      rw [hvac_apply f₀]; exact freeScalar01Vac_orth_onePart hm f₀
    | cons_cons f₀ f₁ l' ih =>
      refine ⟨fun he => ?_, fun ho => ?_⟩
      · rcases ih.1 (by simpa [Nat.even_add_one] using he) with ⟨c, hc⟩
        refine ⟨W2 f₀ f₁ * c, ?_⟩
        have hdom : evalWord F (l'.map fun f => (false, (0 : Fin 1), f)) = c • ⟨F.Ω, trivial⟩ := Subtype.ext hc
        simp only [List.map_cons, evalWord, fieldOrAdj, hdom, map_smul, Submodule.coe_smul_of_tower, hstep2, smul_smul]; ring_nf
      · have h0 := ih.2 (by simpa [Nat.odd_add_one] using ho)
        have h1 : (F.field 0 f₁ (evalWord F (l'.map fun f => (false, (0 : Fin 1), f))) : FreeScalar01Hilbert hm) =
            ⟪freeScalar01OnePart hm (conjTestFn f₁), (evalWord F (l'.map fun f => (false, (0 : Fin 1), f)) : FreeScalar01Hilbert hm)⟫_ℂ • F.Ω := by
          change _ + ⟪F.Ω, (evalWord F (l'.map fun f => (false, (0 : Fin 1), f)) : FreeScalar01Hilbert hm)⟫_ℂ • _ = _
          rw [h0, zero_smul, add_zero]; rfl
        have hdom1 : F.field 0 f₁ (evalWord F (l'.map fun f => (false, (0 : Fin 1), f))) =
            ⟪freeScalar01OnePart hm (conjTestFn f₁), (evalWord F (l'.map fun f => (false, (0 : Fin 1), f)) : FreeScalar01Hilbert hm)⟫_ℂ • ⟨F.Ω, trivial⟩ := Subtype.ext h1
        simp only [List.map_cons, evalWord, fieldOrAdj, hdom1, map_smul, Submodule.coe_smul_of_tower, inner_smul_right]
        change _ * ⟪bosonicFockVac m, freeScalar01Val (F.field 0 f₀ ⟨F.Ω, trivial⟩ : FreeScalar01Hilbert hm)⟫_ℂ = 0
        rw [hvac_apply f₀, freeScalar01Vac_orth_onePart hm f₀, mul_zero]
  have heval_even : ∀ (r : ℕ) (f : Fin (2 * r) → TestFn4D),
      (evalWord F (List.ofFn fun k => (false, (0 : Fin 1), f k)) : FreeScalar01Hilbert hm) =
        (∏ j : Fin r, W2 (f ⟨2 * j.1, by omega⟩) (f ⟨2 * j.1 + 1, by omega⟩)) • F.Ω := by
    intro r; induction r with
    | zero => intro f; simp [evalWord]
    | succ r ih =>
      intro f
      have hof : (List.ofFn fun k : Fin (2 * (r + 1)) => (false, (0 : Fin 1), f k)) =
          (false, 0, f 0) :: (false, 0, f 1) :: List.ofFn fun k : Fin (2 * r) => (false, (0 : Fin 1), f ⟨k.1 + 2, by omega⟩) := by
        refine List.ext_getElem (by simp) fun i h1 h2 => ?_
        rw [List.getElem_ofFn]; rcases i with _ | _ | i <;> simp [List.getElem_ofFn]
      rw [hof]; simp only [evalWord, fieldOrAdj]
      have hdom : evalWord F (List.ofFn fun k : Fin (2 * r) => (false, (0 : Fin 1), f ⟨k.1 + 2, by omega⟩)) =
          (∏ j : Fin r, W2 (f ⟨2 * j.1 + 2, by omega⟩) (f ⟨2 * j.1 + 3, by omega⟩)) • ⟨F.Ω, trivial⟩ :=
        Subtype.ext (ih fun k => f ⟨k.1 + 2, by omega⟩)
      rw [hdom, map_smul, map_smul, Submodule.coe_smul_of_tower, hstep2, smul_smul, Fin.prod_univ_succ]
      congr 1; rw [mul_comm]; congr 1
  have hrep : ∀ (n : ℕ) (f : Fin (n + 1) → TestFn4D),
      ⟪F.Ω, (evalWord F (List.ofFn fun k => (false, (0 : Fin 1), f k)) : FreeScalar01Hilbert hm)⟫_ℂ =
        ∫ p : Fin n → Momentum, (∏ k : Fin (n + 1), minkFourierPos (f k) (diffMom n p k)) * spectralDensity01 n p ∂(spectralMeasure01 hm n) := by
    intro n f; by_cases hodd : Odd n
    · rcases hodd with ⟨r, rfl⟩
      have hev : (evalWord F (List.ofFn fun k : Fin (2 * r + 1 + 1) => (false, (0 : Fin 1), f k)) : FreeScalar01Hilbert hm) =
          (∏ j : Fin (r + 1), W2 (f ⟨2 * j.1, by omega⟩) (f ⟨2 * j.1 + 1, by omega⟩)) • F.Ω := by
        have hlist : (List.ofFn fun k : Fin (2 * r + 1 + 1) => (false, (0 : Fin 1), f k)) =
            List.ofFn fun k : Fin (2 * (r + 1)) => (false, (0 : Fin 1), f ⟨k.1, by omega⟩) :=
          List.ext_getElem (by simp) fun i h1 h2 => by simp
        rw [hlist]; exact heval_even (r + 1) (fun k => f ⟨k.1, by omega⟩)
      have hinner_lhs : ⟪F.Ω, (evalWord F (List.ofFn fun k => (false, (0 : Fin 1), f k)) : FreeScalar01Hilbert hm)⟫_ℂ =
          ∏ j : Fin (r + 1), W2 (f ⟨2 * j.1, by omega⟩) (f ⟨2 * j.1 + 1, by omega⟩) := by
        rw [hev, inner_smul_right, inner_self_eq_norm_sq_to_K, F.Ω_norm]; simp
      have hodd_r : Odd (2 * r + 1) := ⟨r, rfl⟩
      rw [hinner_lhs]; simp only [spectralMeasure01, spectralDensity01, if_pos hodd_r, mul_one]
      have hae_odd : ∀ᵐ p ∂(Measure.pi fun j : Fin (2 * r + 1) => coordMeasure01 hm j.1),
          ∀ j : Fin (2 * r + 1), ¬ Even j.1 → p j = 0 := by
        rw [ae_all_iff]; intro j; by_cases hj : Even j.1
        · exact ae_of_all _ fun _ h => absurd hj h
        · have hnull : (Measure.pi fun i : Fin (2 * r + 1) => coordMeasure01 hm i.1) { p | p j ≠ 0 } = 0 := by
            have heq : { p : Fin (2 * r + 1) → Momentum | p j ≠ 0 } =
                Set.univ.pi (Function.update (fun _ : Fin (2 * r + 1) => (Set.univ : Set Momentum)) j ({0}ᶜ)) := by
              ext p; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
              refine ⟨fun h k => ?_, fun h => by simpa using h j⟩
              by_cases hk : k = j
              · subst hk; simpa using h
              · simp [Function.update_of_ne hk]
            rw [heq, Measure.pi_pi]; exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [coordMeasure01, hj])
          filter_upwards [ae_iff.mpr hnull] with p hp _ using hp
      let g (j : Fin (2 * r + 1)) (q : Momentum) : ℂ :=
        if Even j.1 then minkFourierPos (f ⟨j.1, by omega⟩) (-q) * minkFourierPos (f ⟨j.1 + 1, by omega⟩) q else 1
      have hprod_ae : (fun p : Fin (2 * r + 1) → Momentum => ∏ k : Fin (2 * r + 1 + 1), minkFourierPos (f k) (diffMom (2 * r + 1) p k)) =ᵐ[Measure.pi fun j : Fin (2 * r + 1) => coordMeasure01 hm j.1]
          fun p => ∏ j : Fin (2 * r + 1), g j (p j) := by
        filter_upwards [hae_odd] with p hp
        have hdm_even (j : Fin (r + 1)) :
            diffMom (2 * r + 1) p ⟨2 * j.1, Nat.lt_succ_of_lt (two_mul_lt_odd j)⟩ = -p ⟨2 * j.1, two_mul_lt_odd j⟩ := by
          have hj := two_mul_lt_odd j; unfold diffMom; dsimp only
          by_cases hj0 : 0 < 2 * j.1
          · have hnot : ¬ Even (⟨2 * j.1 - 1, by omega⟩ : Fin (2 * r + 1)).1 := by rintro ⟨k, hk⟩; dsimp at hk; omega
            rw [dif_pos hj0, dif_pos hj, hp ⟨2 * j.1 - 1, by omega⟩ hnot, zero_sub]
          · rw [dif_neg hj0, dif_pos hj, zero_sub]
        have hdm_odd (j : Fin (r + 1)) :
            diffMom (2 * r + 1) p ⟨2 * j.1 + 1, Nat.add_lt_add_right (two_mul_lt_odd j) 1⟩ = p ⟨2 * j.1, two_mul_lt_odd j⟩ := by
          have hj := two_mul_lt_odd j; unfold diffMom; dsimp only
          by_cases hjlt : 2 * j.1 + 1 < 2 * r + 1
          · have hnot : ¬ Even (⟨2 * j.1 + 1, hjlt⟩ : Fin (2 * r + 1)).1 := by rintro ⟨k, hk⟩; dsimp at hk; omega
            rw [dif_pos (Nat.succ_pos _), dif_pos hjlt, hp ⟨2 * j.1 + 1, hjlt⟩ hnot, sub_zero]; congr 1
          · rw [dif_pos (Nat.succ_pos _), dif_neg hjlt, sub_zero]; congr 1
        have hL : (∏ k : Fin (2 * r + 1 + 1), minkFourierPos (f k) (diffMom (2 * r + 1) p k)) =
            ∏ j : Fin (r + 1), (minkFourierPos (f ⟨2 * j.1, by omega⟩) (-p ⟨2 * j.1, by omega⟩) *
              minkFourierPos (f ⟨2 * j.1 + 1, by omega⟩) (p ⟨2 * j.1, by omega⟩)) := by
          let e : Fin (r + 1) × Fin 2 ≃ Fin (2 * r + 1 + 1) :=
            { toFun := fun q => ⟨2 * q.1.1 + q.2.1, by omega⟩
              invFun := fun k => (⟨k.1 / 2, by omega⟩, ⟨k.1 % 2, Nat.mod_lt _ two_pos⟩)
              left_inv := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => by ext <;> dsimp <;> omega
              right_inv := fun ⟨k, hk⟩ => by ext; dsimp; omega }
          rw [← Equiv.prod_comp e, Fintype.prod_prod_type]
          refine Finset.prod_congr rfl fun j _ => ?_; rw [Fin.prod_univ_two]; dsimp [e]; rw [hdm_even j, hdm_odd j]
        rw [hL, prod_even_fin (fun j => g j (p j)) fun j hj => if_neg hj]
        exact Finset.prod_congr rfl fun j _ => by simp only [g, if_pos (even_two_mul j.1)]
      rw [integral_congr_ae hprod_ae, MeasureTheory.integral_fintype_prod_eq_prod (f := g),
        prod_even_fin (fun j => ∫ q : Momentum, g j q ∂(coordMeasure01 hm j.1)) fun j hj => by simp [g, hj, coordMeasure01]]
      exact Finset.prod_congr rfl fun j _ => by simp only [g, coordMeasure01, if_pos (even_two_mul j.1), W2]
    · simp only [spectralMeasure01, spectralDensity01, if_neg hodd, integral_zero_measure]
      have hl : (List.ofFn fun k : Fin (n + 1) => (false, (0 : Fin 1), f k)) = (List.ofFn f).map fun g => (false, (0 : Fin 1), g) := by
        rw [List.map_ofFn]; rfl
      rw [hl]; exact (heval_list (List.ofFn f)).2 (by rw [List.length_ofFn]; exact (Nat.not_odd_iff_even.mp hodd).add_one)
  have hg_bd (n : ℕ) : IsPolyBoundedDensity (spectralMeasure01 hm n) (spectralDensity01 n) := by
    unfold spectralDensity01; split_ifs
    · exact ⟨aestronglyMeasurable_const, 1, zero_le_one, 0, ae_of_all _ fun _ => by simp⟩
    · exact ⟨aestronglyMeasurable_const, 0, le_rfl, 0, ae_of_all _ fun _ => by simp⟩
  have hg_inv (n : ℕ) (A : SL2C) : ∀ᵐ p ∂(spectralMeasure01 hm n), spectralDensity01 n (sl2ActConfig A p) = spectralDensity01 n p :=
    ae_of_all _ fun _ => by unfold spectralDensity01; split_ifs <;> rfl
  have hwlc (n : ℕ) : SatisfiesWLC n (bhwExtendScalar (nPointLaplaceWightman n (spectralMeasure01 hm n) (spectralDensity01 n))) (1 ^ (n + 1)) := by
    rw [one_pow]
    have heqv := unconditional_spectral_dynamical_cpt_scalar (η := 1) (spectralMeasure01_polyTempered hm n) (hg_bd n)
      (spectralMeasure01_sl2_inv hm n) (hg_inv n)
    refine heqv.1.mpr (heqv.2.mpr fun φ => ?_); rw [one_mul]; unfold nPointDistWightman
    by_cases hodd : Odd n
    · have hemb : MeasurableEmbedding (revRealConfig (m := n)) := (revRealConfigCLE n).toHomeomorph.toMeasurableEquiv.measurableEmbedding
      rw [← (spectralMeasure01_rev_mp hm hodd).integral_comp hemb]
      exact integral_congr_ae (ae_of_all _ fun p => by dsimp only; rw [nPointMinkFourierPos_revSchwartz]; simp [spectralDensity01, hodd])
    · simp [spectralMeasure01, hodd]
  obtain ⟨f₀, hf₀⟩ := freeScalarWightmanField_nontrivial hm
  have hf₀_pos : 0 < ‖(F.field 0 f₀ ⟨F.Ω, trivial⟩ : FreeScalar01Hilbert hm)‖ := by
    rw [freeScalar01Val_norm, hvac_apply f₀]; exact hf₀
  obtain ⟨Θ, hinv, hanti, hvac, hpoinc, hfld⟩ :=
    unconditional_cpt_operator_from_spectral_wlc F (η := 1) (by norm_num) hcyc (fun _ => rfl)
      (spectralMeasure01 hm) spectralDensity01 (spectralMeasure01_polyTempered hm) hg_bd
      (spectralMeasure01_sl2_inv hm) hg_inv hrep hwlc
  exact ⟨⟨f₀, hf₀_pos⟩, Θ, hinv, hanti, hvac, hpoinc, fun f w => by
    obtain ⟨_, h⟩ := hfld f w; simpa only [one_smul] using h⟩

end
end SymmetryPhysics.Spacetime.Wightman
