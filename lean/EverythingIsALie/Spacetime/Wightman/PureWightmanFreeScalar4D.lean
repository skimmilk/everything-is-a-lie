/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wightman.PureWightmanSNAGSpectral4D
import EverythingIsALie.Spacetime.Wightman.FreeScalarWightmanInstance4D

/-!
# Infinite-Dimensional 4D Free Massive Klein–Gordon Pure Wightman Instance

Proves `ℂ`-linearity (`freeScalarDomainOpLM`) and Schwartz vacuum continuity
(`freeScalarDomainOp_vac_continuous`) for the 4D free massive Klein–Gordon field on the
infinite-dimensional bosonic Fock space `BosonicFockHilbert m`, instantiating
`PureWightmanField4D scalarSpinorRep (BosonicFockHilbert m)` together with spacelike commutation
and strict non-triviality.
-/

namespace EverythingIsALie.Spacetime.Wightman

open EverythingIsALie.Spacetime.Symmetries EverythingIsALie.Spacetime.Wigner EverythingIsALie.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology Metric Function
open _root_.Complex hiding eta
open scoped ENNReal InnerProductSpace Matrix

noncomputable section

private lemma createRaw_memLp_boson' {m : ℝ} {n : ℕ}
    (ψ : Lp ℂ 2 (onShellMeasure m)) (f : Lp ℂ 2 (prodMeasure (onShellMeasure m) n)) :
    MemLp (createRaw (onShellMeasure m) true ψ f) 2 (prodMeasure (onShellMeasure m) (n + 1)) := by
  have hterm (k : Fin (n + 1)) :
      MemLp (fun q : Fin (n + 1) → (Fin 3 → ℝ) => statSign true ^ k.val * ψ (q k) * f (q ∘ k.succAbove))
        2 (prodMeasure (onShellMeasure m) (n + 1)) := by
    have hprod : MemLp (fun p : (Fin 3 → ℝ) × (Fin n → (Fin 3 → ℝ)) => ψ p.1 * f p.2) 2
        ((onShellMeasure m).prod (prodMeasure (onShellMeasure m) n)) :=
      (memLp_two_iff_integrable_sq_norm ((Lp.aestronglyMeasurable ψ).comp_fst.mul (Lp.aestronglyMeasurable f).comp_snd)).mpr
        (((Lp.memLp ψ).norm.integrable_sq.mul_prod (Lp.memLp f).norm.integrable_sq).congr
          (ae_of_all _ fun p => by simp only [Pi.mul_apply, norm_mul, mul_pow]))
    exact (hprod.comp_measurePreserving (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => onShellMeasure m) k)).ae_eq
      (ae_of_all _ fun q => by change ψ (q k) * f (q ∘ k.succAbove) = _; simp [statSign])
  unfold createRaw; exact (memLp_finsetSum Finset.univ fun k _ => hterm k).const_mul _

private lemma createOp_add_psi {m : ℝ} (ψ₁ ψ₂ : Lp ℂ 2 (onShellMeasure m)) (Φ : BosonicFockDom m) :
    bosonCreate m (ψ₁ + ψ₂) Φ = bosonCreate m ψ₁ Φ + bosonCreate m ψ₂ Φ := by
  induction Φ using DFinsupp.induction with
  | h0 => simp
  | ha n f Φ _ _ ih =>
    simp only [map_add, ih, createOp_single]
    have hsec : createSector (onShellMeasure m) true (ψ₁ + ψ₂) f =
        createSector (onShellMeasure m) true ψ₁ f + createSector (onShellMeasure m) true ψ₂ f := by
      apply Subtype.ext; apply Lp.ext
      have hqmp (k : Fin (n + 1)) : Measure.QuasiMeasurePreserving (fun q : Fin (n + 1) → (Fin 3 → ℝ) => q k)
          (prodMeasure (onShellMeasure m) (n + 1)) (onShellMeasure m) :=
        (Measure.quasiMeasurePreserving_fst (μ := onShellMeasure m) (ν := prodMeasure (onShellMeasure m) n)).comp
          (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => onShellMeasure m) k).quasiMeasurePreserving
      have hraw (ψ : Lp ℂ 2 (onShellMeasure m)) :
          (createSector (onShellMeasure m) true ψ f).1 =ᵐ[prodMeasure (onShellMeasure m) (n + 1)]
            createRaw (onShellMeasure m) true ψ f.1 := (createRaw_memLp_boson' ψ f.1).coeFn_toLp
      filter_upwards [hraw (ψ₁ + ψ₂), hraw ψ₁, hraw ψ₂,
        Lp.coeFn_add (createSector (onShellMeasure m) true ψ₁ f).1 (createSector (onShellMeasure m) true ψ₂ f).1,
        ae_all_iff.mpr fun k : Fin (n + 1) => (hqmp k).ae_eq_comp (Lp.coeFn_add ψ₁ ψ₂)] with q h1 h2 h3 h4 h5
      rw [h1, Submodule.coe_add, h4, Pi.add_apply, h2, h3]; unfold createRaw
      simp only [Function.comp_apply, Pi.add_apply] at h5
      rw [← mul_add, ← Finset.sum_add_distrib]; congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [h5 i]; ring
    rw [hsec, DFinsupp.single_add]; abel

private lemma createOp_smul_psi {m : ℝ} (c : ℂ) (ψ : Lp ℂ 2 (onShellMeasure m)) (Φ : BosonicFockDom m) :
    bosonCreate m (c • ψ) Φ = c • bosonCreate m ψ Φ := by
  induction Φ using DFinsupp.induction with
  | h0 => simp
  | ha n f Φ _ _ ih =>
    simp only [map_add, ih, createOp_single]
    have hsec : createSector (onShellMeasure m) true (c • ψ) f = c • createSector (onShellMeasure m) true ψ f := by
      apply Subtype.ext; apply Lp.ext
      have hqmp (k : Fin (n + 1)) : Measure.QuasiMeasurePreserving (fun q : Fin (n + 1) → (Fin 3 → ℝ) => q k)
          (prodMeasure (onShellMeasure m) (n + 1)) (onShellMeasure m) :=
        (Measure.quasiMeasurePreserving_fst (μ := onShellMeasure m) (ν := prodMeasure (onShellMeasure m) n)).comp
          (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => onShellMeasure m) k).quasiMeasurePreserving
      have hraw (χ : Lp ℂ 2 (onShellMeasure m)) :
          (createSector (onShellMeasure m) true χ f).1 =ᵐ[prodMeasure (onShellMeasure m) (n + 1)]
            createRaw (onShellMeasure m) true χ f.1 := (createRaw_memLp_boson' χ f.1).coeFn_toLp
      filter_upwards [hraw (c • ψ), hraw ψ, Lp.coeFn_smul c (createSector (onShellMeasure m) true ψ f).1,
        ae_all_iff.mpr fun k : Fin (n + 1) => (hqmp k).ae_eq_comp (Lp.coeFn_smul c ψ)] with q h1 h2 h3 h4
      rw [h1, Submodule.coe_smul, h3, Pi.smul_apply, smul_eq_mul, h2]; unfold createRaw
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h4
      rw [mul_left_comm]; congr 1
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by rw [h4 i]; ring
    rw [hsec, DFinsupp.single_smul]; exact DFinsupp.ext fun k => by simp [smul_add]

private lemma annihilOp_add_psi {m : ℝ} (ψ₁ ψ₂ : Lp ℂ 2 (onShellMeasure m)) (Φ : BosonicFockDom m) :
    bosonAnnihil m (ψ₁ + ψ₂) Φ = bosonAnnihil m ψ₁ Φ + bosonAnnihil m ψ₂ Φ := by
  refine fockDomEmbed_injective m (ext_inner_left ℂ fun v => ?_)
  have hdense : Dense (Set.range (fockDomEmbed m)) := by
    have : (bosonicFockDomain m : Set (BosonicFockHilbert m)) = Set.range (fockDomEmbed m) := rfl
    rw [← this]; exact bosonicFockDomain_dense m
  have heq : ∀ u ∈ Set.range (fockDomEmbed m), ⟪u, fockDomEmbed m (bosonAnnihil m (ψ₁ + ψ₂) Φ)⟫_ℂ =
      ⟪u, fockDomEmbed m (bosonAnnihil m ψ₁ Φ + bosonAnnihil m ψ₂ Φ)⟫_ℂ := by
    rintro _ ⟨Ψ, rfl⟩
    rw [fockDomEmbed_inner, fockDomEmbed_inner, ← fockInner_createOp_left, createOp_add_psi, fockInner_add_left,
      fockInner_createOp_left, fockInner_createOp_left, ← fockInner_add_right]
  exact congr_fun (Continuous.ext_on hdense (continuous_id.inner continuous_const) (continuous_id.inner continuous_const) heq) v

private lemma annihilOp_smul_psi {m : ℝ} (c : ℂ) (ψ : Lp ℂ 2 (onShellMeasure m)) (Φ : BosonicFockDom m) :
    bosonAnnihil m (c • ψ) Φ = star c • bosonAnnihil m ψ Φ := by
  refine fockDomEmbed_injective m (ext_inner_left ℂ fun v => ?_)
  have hdense : Dense (Set.range (fockDomEmbed m)) := by
    have : (bosonicFockDomain m : Set (BosonicFockHilbert m)) = Set.range (fockDomEmbed m) := rfl
    rw [← this]; exact bosonicFockDomain_dense m
  have heq : ∀ u ∈ Set.range (fockDomEmbed m), ⟪u, fockDomEmbed m (bosonAnnihil m (c • ψ) Φ)⟫_ℂ =
      ⟪u, fockDomEmbed m (star c • bosonAnnihil m ψ Φ)⟫_ℂ := by
    rintro _ ⟨Ψ, rfl⟩
    rw [fockDomEmbed_inner, fockDomEmbed_inner, ← fockInner_createOp_left, createOp_smul_psi, fockInner_smul_left,
      fockInner_createOp_left, fockInner_smul_right, Complex.star_def]
  exact congr_fun (Continuous.ext_on hdense (continuous_id.inner continuous_const) (continuous_id.inner continuous_const) heq) v

private lemma posShellLp_add {m : ℝ} (hm : 0 < m) (f₁ f₂ : TestFn4D) :
    posShellLp hm (schwartzToFreeTestFn hm (f₁ + f₂)) =
      posShellLp hm (schwartzToFreeTestFn hm f₁) + posShellLp hm (schwartzToFreeTestFn hm f₂) := by
  apply Lp.ext
  filter_upwards [(schwartzToFreeTestFn hm (f₁ + f₂)).mem_pos.coeFn_toLp,
    (schwartzToFreeTestFn hm f₁).mem_pos.coeFn_toLp, (schwartzToFreeTestFn hm f₂).mem_pos.coeFn_toLp,
    Lp.coeFn_add (posShellLp hm (schwartzToFreeTestFn hm f₁)) (posShellLp hm (schwartzToFreeTestFn hm f₂))] with q h1 h2 h3 h4
  rw [h4, Pi.add_apply]; change ((schwartzToFreeTestFn hm (f₁ + f₂)).mem_pos.toLp _ q) =
    ((schwartzToFreeTestFn hm f₁).mem_pos.toLp _ q) + ((schwartzToFreeTestFn hm f₂).mem_pos.toLp _ q)
  rw [h1, h2, h3]
  have hi (h : TestFn4D) : Integrable (fun x : Momentum => Complex.exp (I * (minkDot (onShellFourMom hm q) x : ℂ)) * h x) volume :=
    h.integrable.norm.mono' ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (by unfold minkDot; fun_prop)))).aestronglyMeasurable.mul h.continuous.aestronglyMeasurable)
      (ae_of_all _ fun x => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul])
  change fourierOnShell hm (f₁ + f₂) q = fourierOnShell hm f₁ q + fourierOnShell hm f₂ q
  unfold fourierOnShell fourier4D; rw [← integral_add (hi f₁) (hi f₂)]
  exact integral_congr_ae (ae_of_all _ fun x => by simp [mul_add])

private lemma posShellLp_smul {m : ℝ} (hm : 0 < m) (a : ℂ) (f₁ : TestFn4D) :
    posShellLp hm (schwartzToFreeTestFn hm (a • f₁)) = a • posShellLp hm (schwartzToFreeTestFn hm f₁) := by
  apply Lp.ext
  filter_upwards [(schwartzToFreeTestFn hm (a • f₁)).mem_pos.coeFn_toLp,
    (schwartzToFreeTestFn hm f₁).mem_pos.coeFn_toLp,
    Lp.coeFn_smul a (posShellLp hm (schwartzToFreeTestFn hm f₁))] with q h1 h2 h3
  rw [h3, Pi.smul_apply, smul_eq_mul]; change ((schwartzToFreeTestFn hm (a • f₁)).mem_pos.toLp _ q) =
    a * ((schwartzToFreeTestFn hm f₁).mem_pos.toLp _ q)
  rw [h1, h2]; change fourierOnShell hm (a • f₁) q = a * fourierOnShell hm f₁ q
  unfold fourierOnShell fourier4D; rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by simp; ring)

private lemma freeScalarDomainOp_add_val {m : ℝ} (hm : 0 < m) (f g : TestFn4D) (ψ : bosonicFockDomain m) :
    (freeScalarDomainOp hm (f + g) ψ : BosonicFockHilbert m) =
      (freeScalarDomainOp hm f ψ : BosonicFockHilbert m) + (freeScalarDomainOp hm g ψ : BosonicFockHilbert m) := by
  have hneg : negShellLp hm (schwartzToFreeTestFn hm (f + g)) =
      negShellLp hm (schwartzToFreeTestFn hm f) + negShellLp hm (schwartzToFreeTestFn hm g) := by
    have hc : conjTestFn (f + g) = conjTestFn f + conjTestFn g := by ext x; simp [conjTestFn_apply]
    change posShellLp hm (schwartzToFreeTestFn hm (conjTestFn (f + g))) =
      posShellLp hm (schwartzToFreeTestFn hm (conjTestFn f)) + posShellLp hm (schwartzToFreeTestFn hm (conjTestFn g))
    rw [hc]; exact posShellLp_add hm (conjTestFn f) (conjTestFn g)
  have hF : freeScalarField hm (schwartzToFreeTestFn hm (f + g)) ((fockDomEquiv m).symm ψ) =
      freeScalarField hm (schwartzToFreeTestFn hm f) ((fockDomEquiv m).symm ψ) +
        freeScalarField hm (schwartzToFreeTestFn hm g) ((fockDomEquiv m).symm ψ) := by
    simp only [freeScalarField, LinearMap.add_apply, posShellLp_add hm f g, hneg, annihilOp_add_psi, createOp_add_psi]; abel
  exact (congr_arg (fockDomEmbed m) hF).trans (map_add (fockDomEmbed m) _ _)

/-- `ℂ`-linear free massive Klein–Gordon field map `TestFn4D →ₗ[ℂ] (bosonicFockDomain m →ₗ[ℂ] bosonicFockDomain m)`. -/
def freeScalarDomainOpLM {m : ℝ} (hm : 0 < m) :
    TestFn4D →ₗ[ℂ] (bosonicFockDomain m →ₗ[ℂ] bosonicFockDomain m) where
  toFun := freeScalarDomainOp hm
  map_add' f g := LinearMap.ext fun ψ => Subtype.ext (freeScalarDomainOp_add_val hm f g ψ)
  map_smul' c f := LinearMap.ext fun ψ => Subtype.ext <| by
    have hneg : negShellLp hm (schwartzToFreeTestFn hm (c • f)) = star c • negShellLp hm (schwartzToFreeTestFn hm f) := by
      have hc : conjTestFn (c • f) = star c • conjTestFn f := by ext x; simp [conjTestFn_apply]
      change posShellLp hm (schwartzToFreeTestFn hm (conjTestFn (c • f))) =
        star c • posShellLp hm (schwartzToFreeTestFn hm (conjTestFn f))
      rw [hc]; exact posShellLp_smul hm (star c) (conjTestFn f)
    have hF : freeScalarField hm (schwartzToFreeTestFn hm (c • f)) ((fockDomEquiv m).symm ψ) =
        c • freeScalarField hm (schwartzToFreeTestFn hm f) ((fockDomEquiv m).symm ψ) := by
      simp only [freeScalarField, LinearMap.add_apply, posShellLp_smul hm c f, hneg, annihilOp_smul_psi, createOp_smul_psi, star_star]
      exact DFinsupp.ext fun k => by simp [smul_add]
    exact (congr_arg (fockDomEmbed m) hF).trans (map_smul (fockDomEmbed m) c _)

private def schwartzCoordDerivCLM (μ : Fin 4) : TestFn4D →L[ℂ] TestFn4D :=
  (SchwartzMap.evalCLM ℂ Momentum ℂ (Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ))).comp
    (SchwartzMap.fderivCLM ℂ Momentum ℂ)

private lemma schwartzCoordDerivCLM_eq (μ : Fin 4) (f : TestFn4D) :
    schwartzCoordDerivCLM μ f = schwartzCoordDeriv μ f := by
  ext x; simp [schwartzCoordDerivCLM, schwartzCoordDeriv, SchwartzMap.lineDerivOp_apply_eq_fderiv]

private def schwartzSpatialLaplacianOp : TestFn4D →L[ℂ] TestFn4D :=
  let L (μ : Fin 4) : TestFn4D →L[ℂ] TestFn4D :=
    ContinuousLinearMap.id ℂ TestFn4D - (schwartzCoordDerivCLM μ).comp (schwartzCoordDerivCLM μ)
  (L 1).comp ((L 2).comp (L 3))

private lemma fourier4D_schwartzSpatialLaplacianOp (f : TestFn4D) (p : Momentum) :
    ((1 + p 1 ^ 2 : ℝ) : ℂ) * ((1 + p 2 ^ 2 : ℝ) : ℂ) * ((1 + p 3 ^ 2 : ℝ) : ℂ) * fourier4D f p =
      fourier4D (schwartzSpatialLaplacianOp f) p := by
  let L (μ : Fin 4) : TestFn4D →L[ℂ] TestFn4D :=
    ContinuousLinearMap.id ℂ TestFn4D - (schwartzCoordDerivCLM μ).comp (schwartzCoordDerivCLM μ)
  have h1 (μ : Fin 4) (h : TestFn4D) : fourier4D (L μ h) p = ((1 + p μ ^ 2 : ℝ) : ℂ) * fourier4D h p := by
    have hL : L μ h = h - schwartzCoordDeriv μ (schwartzCoordDeriv μ h) := by
      simp [L, schwartzCoordDerivCLM_eq]
    have hdiff (h' : TestFn4D) (x : Momentum) : Differentiable ℝ (fun t : ℝ => h' (Function.update x μ t)) := fun t =>
      (h'.differentiableAt).comp t (differentiableAt_pi.mpr fun ν => by
        by_cases hν : ν = μ; · subst hν; simp [Function.update]
        · simp [Function.update, hν])
    have h2 : fourier4D (schwartzCoordDeriv μ (schwartzCoordDeriv μ h)) p = -((p μ ^ 2 : ℝ) : ℂ) * fourier4D h p := by
      rw [← coordDeriv_schwartz_eq, ← coordDeriv_schwartz_eq,
        fourier4D_coordDeriv μ _ p (by rw [coordDeriv_schwartz_eq]; exact hdiff _)
          (by rw [coordDeriv_schwartz_eq]; exact (schwartzCoordDeriv μ h).integrable)
          (by rw [coordDeriv_schwartz_eq, coordDeriv_schwartz_eq]; exact (schwartzCoordDeriv μ _).integrable),
        fourier4D_coordDeriv μ h p (hdiff h) h.integrable (by rw [coordDeriv_schwartz_eq]; exact (schwartzCoordDeriv μ h).integrable)]
      have heta2 : etaDiag μ * etaDiag μ = 1 := by fin_cases μ <;> simp [etaDiag]
      rw [← mul_assoc]; congr 1; push_cast
      linear_combination ((etaDiag μ : ℂ) * (p μ : ℂ)) ^ 2 * Complex.I_sq -
        (p μ : ℂ) ^ 2 * (by exact_mod_cast heta2 : (etaDiag μ : ℂ) * (etaDiag μ : ℂ) = 1)
    have hint_ph (h' : TestFn4D) : Integrable (fun x : Momentum => Complex.exp (I * (minkDot p x : ℂ)) * h' x) volume :=
      h'.integrable.norm.mono' ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (by unfold minkDot; fun_prop)))).aestronglyMeasurable.mul h'.continuous.aestronglyMeasurable)
        (ae_of_all _ fun x => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul])
    have hsub_f : fourier4D (⇑(h - schwartzCoordDeriv μ (schwartzCoordDeriv μ h))) p =
        fourier4D h p - fourier4D (schwartzCoordDeriv μ (schwartzCoordDeriv μ h)) p := by
      unfold fourier4D
      rw [show (fun x => Complex.exp (I * (minkDot p x : ℂ)) * (h - schwartzCoordDeriv μ (schwartzCoordDeriv μ h)) x) =
        fun x => Complex.exp (I * (minkDot p x : ℂ)) * h x - Complex.exp (I * (minkDot p x : ℂ)) * schwartzCoordDeriv μ (schwartzCoordDeriv μ h) x from
          funext fun x => by simp [mul_sub], integral_sub (hint_ph h) (hint_ph _)]
    rw [hL, hsub_f, h2]; push_cast; ring
  change _ = fourier4D (L 1 (L 2 (L 3 f))) p; rw [h1 1, h1 2, h1 3]; ring

private lemma schwartz_L1_le_seminorms (g : TestFn4D) :
    (∫ x : Momentum, ‖g x‖) ≤
      16 * (∫ x : Momentum, ∏ μ : Fin 4, (1 + x μ ^ 2)⁻¹) *
        (SchwartzMap.seminorm ℂ 0 0 g + SchwartzMap.seminorm ℂ 8 0 g) := by
  have hint_4 : Integrable (fun x : Momentum => ∏ μ : Fin 4, (1 + x μ ^ 2)⁻¹) volume := by
    rw [show (volume : Measure Momentum) = Measure.pi (fun _ : Fin 4 => (volume : Measure ℝ)) from rfl]
    exact Integrable.fin_nat_prod (μ := fun _ : Fin 4 => (volume : Measure ℝ)) (f := fun _ t => (1 + t ^ 2)⁻¹) fun _ => integrable_inv_one_add_sq
  calc ∫ x : Momentum, ‖g x‖ ≤ ∫ x : Momentum, (∏ μ : Fin 4, (1 + x μ ^ 2)⁻¹) *
        (16 * (SchwartzMap.seminorm ℂ 0 0 g + SchwartzMap.seminorm ℂ 8 0 g)) :=
      integral_mono g.integrable.norm (hint_4.mul_const _) fun x => by
        have hprod_le : (∏ μ : Fin 4, (1 + x μ ^ 2)) ≤ 16 * (1 + ‖x‖ ^ 8) := by
          have hμ (μ : Fin 4) : 1 + x μ ^ 2 ≤ 1 + ‖x‖ ^ 2 := by
            have h : |x μ| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x μ
            rw [← sq_abs (x μ)]; nlinarith [abs_nonneg (x μ), norm_nonneg x]
          have h4 : (∏ μ : Fin 4, (1 + x μ ^ 2)) ≤ (1 + ‖x‖ ^ 2) ^ 4 := by
            calc (∏ μ : Fin 4, (1 + x μ ^ 2)) ≤ ∏ _μ : Fin 4, (1 + ‖x‖ ^ 2) :=
                  Finset.prod_le_prod (fun _ _ => by positivity) (fun μ _ => hμ μ)
              _ = (1 + ‖x‖ ^ 2) ^ 4 := by simp
          have h2 : (1 + ‖x‖ ^ 2) ^ 4 ≤ 16 * (1 + ‖x‖ ^ 8) := by
            rcases le_total 1 ‖x‖ with h | h
            · have h1 : 1 + ‖x‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 := by nlinarith
              have := pow_le_pow_left₀ (by positivity) h1 4; rw [mul_pow, ← pow_mul] at this; norm_num at this; nlinarith [pow_nonneg (norm_nonneg x) 8]
            · have h1 : 1 + ‖x‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg x]
              have := pow_le_pow_left₀ (by positivity) h1 4; norm_num at this; nlinarith [pow_nonneg (norm_nonneg x) 8]
          exact h4.trans h2
        have hpos : 0 < ∏ μ : Fin 4, (1 + x μ ^ 2) := Finset.prod_pos fun μ _ => by positivity
        have hinv : (∏ μ : Fin 4, (1 + x μ ^ 2)⁻¹) = (∏ μ : Fin 4, (1 + x μ ^ 2))⁻¹ := Finset.prod_inv_distrib ..
        rw [hinv, inv_mul_eq_div, le_div_iff₀ hpos]
        calc ‖g x‖ * ∏ μ : Fin 4, (1 + x μ ^ 2) ≤ ‖g x‖ * (16 * (1 + ‖x‖ ^ 8)) := mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
          _ = 16 * (‖g x‖ + ‖x‖ ^ 8 * ‖g x‖) := by ring
          _ ≤ 16 * (SchwartzMap.seminorm ℂ 0 0 g + SchwartzMap.seminorm ℂ 8 0 g) :=
              mul_le_mul_of_nonneg_left (add_le_add (SchwartzMap.norm_le_seminorm ℂ g x)
                (by simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 8 0 g x)) (by norm_num)
    _ = 16 * (∫ x : Momentum, ∏ μ : Fin 4, (1 + x μ ^ 2)⁻¹) * (SchwartzMap.seminorm ℂ 0 0 g + SchwartzMap.seminorm ℂ 8 0 g) := by
      rw [integral_mul_const]; ring

private lemma integrable_onShell_prod_inv {m : ℝ} (hm : 0 < m) :
    Integrable (fun q : Fin 3 → ℝ => ∏ i : Fin 3, (1 + q i ^ 2)⁻¹) (onShellMeasure m) := by
  have hvol : Integrable (fun q : Fin 3 → ℝ => ∏ i : Fin 3, (1 + q i ^ 2)⁻¹) volume := by
    rw [volume_pi]; exact Integrable.fin_nat_prod (μ := fun _ : Fin 3 => (volume : Measure ℝ))
      (f := fun _ x => (1 + x ^ 2)⁻¹) fun _ => integrable_inv_one_add_sq
  exact (hvol.smul_measure ENNReal.ofReal_ne_top).mono_measure (lorentzInvMeasure_le_volume hm)

private lemma freeScalarDomainOp_vac_norm_le {m : ℝ} (hm : 0 < m) (f : TestFn4D) :
    ‖(freeScalarDomainOp hm f ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m)‖ ≤
      Real.sqrt (∫ q : Fin 3 → ℝ, ∏ i : Fin 3, (1 + q i ^ 2)⁻¹ ∂(onShellMeasure m)) *
        (16 * (∫ x : Momentum, ∏ μ : Fin 4, (1 + x μ ^ 2)⁻¹) *
          (SchwartzMap.seminorm ℂ 0 0 (schwartzSpatialLaplacianOp f) +
            SchwartzMap.seminorm ℂ 8 0 (schwartzSpatialLaplacianOp f))) := by
  have hint_m := integrable_onShell_prod_inv hm
  have hIm_nn : 0 ≤ ∫ q : Fin 3 → ℝ, ∏ i : Fin 3, (1 + q i ^ 2)⁻¹ ∂(onShellMeasure m) :=
    integral_nonneg fun _ => Finset.prod_nonneg fun _ _ => by positivity
  have hI4_nn : 0 ≤ ∫ x : Momentum, ∏ μ : Fin 4, (1 + x μ ^ 2)⁻¹ :=
    integral_nonneg fun _ => Finset.prod_nonneg fun _ _ => by positivity
  have hsq : ‖(freeScalarDomainOp hm f ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m)‖ ^ 2 ≤
      (∫ x : Momentum, ‖schwartzSpatialLaplacianOp f x‖) ^ 2 *
        (∫ q : Fin 3 → ℝ, ∏ i : Fin 3, (1 + q i ^ 2)⁻¹ ∂(onShellMeasure m)) := by
    rw [freeScalarDomainOp_norm_sq_vac hm f, onShellMomentumMeasure]
    have hcont_m : Continuous fun p : Momentum => ‖minkFourierPos f p‖ ^ 2 := by
      have hc : Continuous (minkFourierPos f) := continuous_of_dominated (bound := fun x => ‖f x‖)
        (fun p => (f.continuous.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (by unfold minkDot; fun_prop))))).aestronglyMeasurable)
        (fun p => ae_of_all _ fun x => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one])
        f.integrable.norm (ae_of_all _ fun x => continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (by unfold minkDot; fun_prop)))))
      exact hc.norm.pow 2
    rw [integral_map (μ := onShellMeasure m) (continuous_onShellFourMom hm).measurable.aemeasurable hcont_m.aestronglyMeasurable,
      ← integral_const_mul]
    refine integral_mono ((memLp_fourierOnShell_schwartz hm f).norm.integrable_sq.congr
      (ae_of_all _ fun q => by simp [minkFourierPos_eq_fourier4D, fourierOnShell])) (hint_m.const_mul _) fun q => ?_
    have hnorm_g : ‖fourier4D (schwartzSpatialLaplacianOp f) (onShellFourMom hm q)‖ ≤ ∫ x : Momentum, ‖schwartzSpatialLaplacianOp f x‖ :=
      (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun x => by
        dsimp only; rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul]))
    have hmul : (1 + q 0 ^ 2) * (1 + q 1 ^ 2) * (1 + q 2 ^ 2) * ‖minkFourierPos f (onShellFourMom hm q)‖ ≤
        ∫ x : Momentum, ‖schwartzSpatialLaplacianOp f x‖ := by
      have h1 := congr_arg norm (fourier4D_schwartzSpatialLaplacianOp f (onShellFourMom hm q))
      simp only [norm_mul, Complex.norm_real, onShellFourMom_one, onShellFourMom_two, onShellFourMom_three] at h1
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h1
      rw [minkFourierPos_eq_fourier4D f]; exact h1.le.trans hnorm_g
    set A := (1 + q 0 ^ 2) * (1 + q 1 ^ 2) * (1 + q 2 ^ 2); have hpos : 0 < A := by positivity
    have hge1 : 1 ≤ A := by
      have h12 : 1 ≤ (1 + q 0 ^ 2) * (1 + q 1 ^ 2) := by nlinarith [sq_nonneg (q 0), sq_nonneg (q 1)]
      nlinarith [sq_nonneg (q 2)]
    rw [Fin.prod_univ_three]
    calc ‖minkFourierPos f (onShellFourMom hm q)‖ ^ 2 ≤ ((∫ x : Momentum, ‖schwartzSpatialLaplacianOp f x‖) / A) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) ((le_div_iff₀' hpos).mpr hmul) 2
      _ = (∫ x : Momentum, ‖schwartzSpatialLaplacianOp f x‖) ^ 2 / (A * A) := by rw [div_pow, sq A]
      _ ≤ (∫ x : Momentum, ‖schwartzSpatialLaplacianOp f x‖) ^ 2 / A :=
          div_le_div_of_nonneg_left (sq_nonneg _) hpos (le_mul_of_one_le_right hpos.le hge1)
      _ = (∫ x : Momentum, ‖schwartzSpatialLaplacianOp f x‖) ^ 2 * ((1 + q 0 ^ 2)⁻¹ * (1 + q 1 ^ 2)⁻¹ * (1 + q 2 ^ 2)⁻¹) := by
          simp only [A]; field_simp [hpos.ne']
  have hsq2 : ‖(freeScalarDomainOp hm f ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m)‖ ^ 2 ≤
      (Real.sqrt (∫ q : Fin 3 → ℝ, ∏ i : Fin 3, (1 + q i ^ 2)⁻¹ ∂(onShellMeasure m)) *
        (16 * (∫ x : Momentum, ∏ μ : Fin 4, (1 + x μ ^ 2)⁻¹) *
          (SchwartzMap.seminorm ℂ 0 0 (schwartzSpatialLaplacianOp f) +
            SchwartzMap.seminorm ℂ 8 0 (schwartzSpatialLaplacianOp f)))) ^ 2 := by
    refine hsq.trans ?_
    rw [mul_pow, Real.sq_sqrt hIm_nn, mul_comm (∫ q : Fin 3 → ℝ, ∏ i : Fin 3, (1 + q i ^ 2)⁻¹ ∂(onShellMeasure m))]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (integral_nonneg fun _ => norm_nonneg _)
      (schwartz_L1_le_seminorms (schwartzSpatialLaplacianOp f)) 2) hIm_nn
  have hrhs_nn : 0 ≤ Real.sqrt (∫ q : Fin 3 → ℝ, ∏ i : Fin 3, (1 + q i ^ 2)⁻¹ ∂(onShellMeasure m)) *
      (16 * (∫ x : Momentum, ∏ μ : Fin 4, (1 + x μ ^ 2)⁻¹) *
        (SchwartzMap.seminorm ℂ 0 0 (schwartzSpatialLaplacianOp f) +
          SchwartzMap.seminorm ℂ 8 0 (schwartzSpatialLaplacianOp f))) :=
    mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (by positivity) (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)))
  exact le_of_sq_le_sq hsq2 hrhs_nn

/-- **Schwartz Vacuum Continuity of the 4D Free Massive Klein–Gordon Field:**
`f ↦ φ(f) Ω` is continuous from `TestFn4D` into the infinite-dimensional bosonic Fock Hilbert space. -/
theorem freeScalarDomainOp_vac_continuous {m : ℝ} (hm : 0 < m) :
    Continuous fun f : TestFn4D => (freeScalarDomainOp hm f ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m) := by
  rw [continuous_iff_continuousAt]; intro f₀
  rw [Metric.continuousAt_iff']; intro ε hε
  let Im : ℝ := ∫ q : Fin 3 → ℝ, ∏ i : Fin 3, (1 + q i ^ 2)⁻¹ ∂(onShellMeasure m)
  let I4 : ℝ := ∫ x : Momentum, ∏ μ : Fin 4, (1 + x μ ^ 2)⁻¹
  let B : TestFn4D → ℝ := fun f => Real.sqrt Im * (16 * I4 *
    (SchwartzMap.seminorm ℂ 0 0 (schwartzSpatialLaplacianOp (f - f₀)) +
      SchwartzMap.seminorm ℂ 8 0 (schwartzSpatialLaplacianOp (f - f₀))))
  have hB_cont : Continuous B :=
    continuous_const.mul (continuous_const.mul
      ((((schwartz_withSeminorms ℂ Momentum ℂ).continuous_seminorm (0, 0)).comp
          (schwartzSpatialLaplacianOp.continuous.comp (continuous_id.sub continuous_const))).add
       (((schwartz_withSeminorms ℂ Momentum ℂ).continuous_seminorm (8, 0)).comp
          (schwartzSpatialLaplacianOp.continuous.comp (continuous_id.sub continuous_const)))))
  have hB0 : B f₀ = 0 := by
    dsimp only [B]; rw [sub_self, map_zero, map_zero, map_zero, add_zero, mul_zero, mul_zero]
  filter_upwards [(isOpen_lt hB_cont (continuous_const (y := ε))).mem_nhds (show B f₀ < ε by rw [hB0]; exact hε)] with f hf
  have hsub : (freeScalarDomainOp hm f ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m) -
      (freeScalarDomainOp hm f₀ ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m) =
      (freeScalarDomainOp hm (f - f₀) ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m) :=
    sub_eq_of_eq_add (by simpa only [sub_add_cancel] using freeScalarDomainOp_add_val hm (f - f₀) f₀ ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩)
  rw [dist_eq_norm, hsub]; exact (freeScalarDomainOp_vac_norm_le hm (f - f₀)).trans_lt hf

/-- **Infinite-Dimensional 4D Free Massive Scalar `PureWightmanField4D` Instance (`m > 0`).** -/
def freeScalarPureWightmanField {m : ℝ} (hm : 0 < m) :
    PureWightmanField4D scalarSpinorRep (BosonicFockHilbert m) where
  U := bosonicFockPoincareRep hm
  U_trans_cont := bosonicFockPoincareRep_trans_continuous hm
  spectral_condition := bosonicFockPoincareRep_spectral_condition hm
  Ω := bosonicFockVac m
  Ω_norm := bosonicFockVac_norm m
  Ω_inv := bosonicFockVac_inv hm
  domain := bosonicFockDomain m
  domain_dense := bosonicFockDomain_dense m
  Ω_mem_domain := bosonicFockVac_mem_domain m
  domain_poincare_inv := fun g _ h => bosonicFockDomain_poincare_inv hm g h
  field := fun _ => freeScalarDomainOpLM hm
  fieldAdj := fun _ => freeScalarDomainOpLM hm
  field_adj_inner := fun _ => freeScalarDomainOp_adj hm
  poincare_covariant := fun g α f ψ => by
    have h1 : ∀ β : Fin 1, scalarSpinorRep.toRealRep g.rot⁻¹ α β = 1 := fun β => by fin_cases α; fin_cases β; rfl
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, h1, one_smul]
    exact freeScalarDomainOp_poincare_covariant hm g f ψ
  field_vac_continuous := fun _ => freeScalarDomainOp_vac_continuous hm
  fieldAdj_vac_continuous := fun _ => freeScalarDomainOp_vac_continuous hm

private lemma freeScalarDomainOp_comm_zero {m : ℝ} (hm : 0 < m) {f g : TestFn4D}
    (hsp : SpacelikeSeparated f g) (ψ : bosonicFockDomain m) :
    freeScalarDomainOp hm f (freeScalarDomainOp hm g ψ) - freeScalarDomainOp hm g (freeScalarDomainOp hm f ψ) = 0 := by
  have hcomp (h₁ h₂ : TestFn4D) :
      freeScalarDomainOp hm h₁ (freeScalarDomainOp hm h₂ ψ) =
        fockDomEquiv m (freeScalarField hm (schwartzToFreeTestFn hm h₁)
          (freeScalarField hm (schwartzToFreeTestFn hm h₂) ((fockDomEquiv m).symm ψ))) := Subtype.ext <| by
    change fockDomEmbed m (freeScalarField hm (schwartzToFreeTestFn hm h₁)
      ((fockDomEquiv m).symm (fockDomEquiv m (freeScalarField hm (schwartzToFreeTestFn hm h₂) ((fockDomEquiv m).symm ψ))))) =
        fockDomEmbed m _
    rw [(fockDomEquiv m).symm_apply_apply]
  have hsub (Φ Ψ : BosonicFockDom m) : fockDomEquiv m (Φ - Ψ) = fockDomEquiv m Φ - fockDomEquiv m Ψ :=
    Subtype.ext (map_sub (fockDomEmbed m) Φ Ψ)
  have hzero : fockDomEquiv m 0 = 0 := Subtype.ext (map_zero (fockDomEmbed m))
  have hcomm : freeScalarField hm (schwartzToFreeTestFn hm f) (freeScalarField hm (schwartzToFreeTestFn hm g) ((fockDomEquiv m).symm ψ)) -
      freeScalarField hm (schwartzToFreeTestFn hm g) (freeScalarField hm (schwartzToFreeTestFn hm f) ((fockDomEquiv m).symm ψ)) = 0 := by
    rw [freeScalarField_comm]
    have hw : freeScalarW2 hm (conjFn (schwartzToFreeTestFn hm f).fn) (schwartzToFreeTestFn hm g).fn -
        freeScalarW2 hm (conjFn (schwartzToFreeTestFn hm g).fn) (schwartzToFreeTestFn hm f).fn = 0 :=
      sub_eq_zero.mpr (freeScalarW2_spacelike_comm_zero_schwartz hm hsp)
    rw [hw]; exact DFinsupp.ext fun k => by simp
  exact ((congr_arg₂ (· - ·) (hcomp f g) (hcomp g f)).trans (hsub _ _).symm).trans
    ((congr_arg (fockDomEquiv m) hcomm).trans hzero)

theorem freeScalarPureWightmanField_comm {m : ℝ} (hm : 0 < m) :
    PureOpSpacelikeComm (freeScalarPureWightmanField hm) :=
  fun _ _ _ _ hsp ψ => freeScalarDomainOp_comm_zero hm hsp ψ

private lemma freeScalarDomainOp_gaussChi0_pos {m : ℝ} (hm : 0 < m) :
    0 < ‖(freeScalarDomainOp hm gaussChi0 ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m)‖ := by
  have hsq : 0 < ‖(freeScalarDomainOp hm gaussChi0 ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m)‖ ^ 2 := by
    rw [freeScalarDomainOp_norm_sq_vac hm gaussChi0, onShellMomentumMeasure]
    have hc : Continuous fun p : Momentum => ‖minkFourierPos gaussChi0 p‖ ^ 2 := by
      have h1 : Continuous fun p : Momentum => ((2 * Real.pi) ^ 2 * Real.exp (-eucNormSq p / 2)) ^ 2 := by
        unfold eucNormSq; fun_prop
      simpa only [norm_minkFourierPos_gaussChi0] using h1
    rw [integral_map (μ := onShellMeasure m) (continuous_onShellFourMom hm).measurable.aemeasurable hc.aestronglyMeasurable]
    have hpos_q (q : Fin 3 → ℝ) : 0 < ‖minkFourierPos gaussChi0 (onShellFourMom hm q)‖ ^ 2 :=
      pow_pos (norm_minkFourierPos_gaussChi0_pos _) 2
    have hball_pos : 0 < (onShellMeasure m) (Metric.ball (0 : Fin 3 → ℝ) 1) := by
      rw [onShellMeasure, lorentzInvMeasure, withDensity_apply _ measurableSet_ball]
      refine (setLIntegral_pos_iff (continuous_invEnergyDensity hm).measurable.ennreal_ofReal).mpr ?_
      rw [show Function.support (fun x : Fin 3 → ℝ => ENNReal.ofReal (invEnergyDensity m x)) = Set.univ from
        Set.eq_univ_of_forall fun q => (ENNReal.ofReal_pos.mpr (invEnergyDensity_pos hm q)).ne', Set.univ_inter]
      exact Metric.measure_ball_pos volume 0 zero_lt_one
    have hint_q : Integrable (fun q : Fin 3 → ℝ => ‖minkFourierPos gaussChi0 (onShellFourMom hm q)‖ ^ 2) (onShellMeasure m) :=
      (memLp_fourierOnShell_schwartz hm gaussChi0).norm.integrable_sq.congr
        (ae_of_all _ fun q => by simp [minkFourierPos_eq_fourier4D, fourierOnShell])
    exact (integral_pos_iff_support_of_nonneg (fun q => (hpos_q q).le) hint_q).mpr
      (lt_of_lt_of_le hball_pos (measure_mono fun q _ => (hpos_q q).ne'))
  nlinarith [norm_nonneg (freeScalarDomainOp hm gaussChi0 ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m)]

theorem freeScalarPureWightmanField_nontrivial {m : ℝ} (hm : 0 < m) :
    ∃ f₀ : TestFn4D, 0 < ‖((freeScalarPureWightmanField hm).field 0 f₀ ⟨(freeScalarPureWightmanField hm).Ω,
      (freeScalarPureWightmanField hm).Ω_mem_domain⟩ : BosonicFockHilbert m)‖ :=
  ⟨gaussChi0, freeScalarDomainOp_gaussChi0_pos hm⟩

end
end EverythingIsALie.Spacetime.Wightman
