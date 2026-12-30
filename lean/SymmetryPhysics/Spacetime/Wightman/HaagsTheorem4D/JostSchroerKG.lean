/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.SchwartzKernel.WightmanDiffDistMaster
import SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder.StandardReehSchliederCore

/-!
# 4D Jost–Schroer Stage 1: Klein–Gordon PDE on `F.domain` and Frequency Splitting

Establishes the first stage of the 4D Jost–Schroer characterization for a local Hermitian scalar
`StandardWightmanField4D scalarSpinorRep H` whose 2-point Wightman distribution coincides with
that of the 4D free massive Klein–Gordon field (`m > 0`):

1. **Schwartz Klein–Gordon Operator (`kgSchwartz`):**
   Constructs `kgSchwartz m : TestFn4D →L[ℂ] TestFn4D`, verifies its exact Fourier multiplier
   `fourier4D (kgSchwartz m f) p = ((m ^ 2 - minkNormSq p : ℝ) : ℂ) * fourier4D f p`, and tracks
   support containment in `tsupport f`.
2. **Klein–Gordon PDE on `F.domain` (`jost_schroer_kg_domain`):**
   Shows `F.field 0 (kgSchwartz m f) ⟨F.Ω, F.Ω_mem_domain⟩ = 0` directly from the 2-point identity,
   upgrades to `F.field 0 (kgSchwartz m f) = 0` on `F.domain` for compactly supported `f` via
   Reeh–Schlieder separability (`standardWightman_reeh_schlieder_star_field_separability`), and
   extends to all `f : TestFn4D` via `dense_hasCompactSupport_testFn4D`.
3. **Smooth Frequency Projections & Splitting (`posFreqProj`, `negFreqProj`,
   `jost_schroer_freq_split`, `jost_schroer_negFreq_vac`, `jost_schroer_conj_posFreq_vac`):**
   Constructs continuous linear positive/negative-frequency cutoffs via the 1-point Minkowski
   Fourier equivalence `minkF1 : TestFn4D ≃L[ℂ] TestFn4D`, proves `φ(f) = φ(posFreqProj hm f) +
   φ(negFreqProj hm f)` on `F.domain`, and proves `φ(negFreqProj hm f) Ω = 0` and
   `φ(conjTestFn (posFreqProj hm f)) Ω = 0`.

**Scope Note:** `(□ + m²) φ = 0` on `F.domain` is only the first stage of Jost–Schroer and does
not by itself establish that `F` is a free field; the `c`-number commutator and all-`n` Wick
contractions (including `n ≥ 5`) are proved in downstream modules.
-/

namespace SymmetryPhysics.Spacetime.Wightman.HaagsTheorem4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
open MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped InnerProductSpace

noncomputable section

/-- Any vector orthogonal to the dense domain `F.domain` vanishes. -/
lemma eq_zero_of_inner_domain_eq_zero {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {v : H}
    (hv : ∀ φ : F.domain, ⟪(φ : H), v⟫_ℂ = 0) : v = 0 :=
  inner_self_eq_zero.mp (congr_fun (Continuous.ext_on F.domain_dense
    (continuous_id.inner continuous_const) continuous_const fun u hu => hv ⟨u, hu⟩) v)

/-! ### Section 1: Schwartz Klein–Gordon Operator and Support Geometry -/

/-- Continuous coordinate partial derivative `∂_μ` on `TestFn4D`. -/
def coordDerivCLM (μ : Fin 4) : TestFn4D →L[ℂ] TestFn4D :=
  (SchwartzMap.evalCLM ℂ Momentum ℂ (Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ))).comp
    (SchwartzMap.fderivCLM ℂ Momentum ℂ)

lemma coordDerivCLM_eq_schwartzCoordDeriv (μ : Fin 4) (f : TestFn4D) :
    coordDerivCLM μ f = schwartzCoordDeriv μ f := by
  ext x; simp [coordDerivCLM, schwartzCoordDeriv, SchwartzMap.lineDerivOp_apply_eq_fderiv]

lemma coordDerivCLM_apply_eq_coordDeriv (μ : Fin 4) (f : TestFn4D) (x : Momentum) :
    coordDerivCLM μ f x = coordDeriv μ f x := by
  rw [coordDerivCLM_eq_schwartzCoordDeriv, coordDeriv_schwartz_eq]

/-- Continuous 4D Klein–Gordon differential operator `(□ + m²) : TestFn4D →L[ℂ] TestFn4D`. -/
def kgSchwartz (m : ℝ) : TestFn4D →L[ℂ] TestFn4D :=
  (coordDerivCLM 0).comp (coordDerivCLM 0) - (coordDerivCLM 1).comp (coordDerivCLM 1) -
    (coordDerivCLM 2).comp (coordDerivCLM 2) - (coordDerivCLM 3).comp (coordDerivCLM 3) +
    ((m ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ TestFn4D

private lemma fourier4D_coordDerivCLM_sq (μ : Fin 4) (f : TestFn4D) (p : Momentum) :
    fourier4D ((coordDerivCLM μ) ((coordDerivCLM μ) f)) p = -((p μ ^ 2 : ℝ) : ℂ) * fourier4D f p := by
  have hdiff (h' : TestFn4D) (x : Momentum) : Differentiable ℝ (fun t : ℝ => h' (Function.update x μ t)) := fun t =>
    (h'.differentiableAt).comp t (differentiableAt_pi.mpr fun ν => by
      by_cases hν : ν = μ; · subst hν; simp [Function.update]
      · simp [Function.update, hν])
  have h1 : (⇑(coordDerivCLM μ (coordDerivCLM μ f)) : Momentum → ℂ) = coordDeriv μ (coordDeriv μ f) :=
    funext fun x => by rw [coordDerivCLM_apply_eq_coordDeriv]; congr 1; funext y; exact coordDerivCLM_apply_eq_coordDeriv μ f y
  have hcd1 : (⇑(coordDerivCLM μ f) : Momentum → ℂ) = coordDeriv μ f :=
    funext fun y => coordDerivCLM_apply_eq_coordDeriv μ f y
  rw [h1, fourier4D_coordDeriv μ (coordDeriv μ f) p (hcd1 ▸ hdiff (coordDerivCLM μ f))
      (hcd1 ▸ (coordDerivCLM μ f).integrable) (h1 ▸ (coordDerivCLM μ (coordDerivCLM μ f)).integrable),
    fourier4D_coordDeriv μ f p (hdiff f) f.integrable (hcd1 ▸ (coordDerivCLM μ f).integrable)]
  have heta2 : etaDiag μ * etaDiag μ = 1 := by fin_cases μ <;> simp [etaDiag]
  rw [← mul_assoc]; congr 1; push_cast
  linear_combination ((etaDiag μ : ℂ) * (p μ : ℂ)) ^ 2 * Complex.I_sq -
    (p μ : ℂ) ^ 2 * (by exact_mod_cast heta2 : (etaDiag μ : ℂ) * (etaDiag μ : ℂ) = 1)

private lemma support_coordDerivCLM_subset_tsupport (μ : Fin 4) (f : TestFn4D) :
    Function.support (⇑(coordDerivCLM μ f)) ⊆ tsupport (⇑f) := by
  intro x hx; by_contra hnt
  have hev : (⇑f : Momentum → ℂ) =ᶠ[𝓝 x] fun _ => (0 : ℂ) :=
    Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hnt) fun y hy => by
      by_contra hne; exact hy (subset_closure hne)
  exact hx (by
    change (fderiv ℝ (⇑f) x) (Pi.single μ (1 : ℝ)) = 0
    rw [hev.fderiv_eq, fderiv_const_apply, zero_apply])

lemma support_kgSchwartz_subset_tsupport (m : ℝ) (f : TestFn4D) :
    Function.support (⇑(kgSchwartz m f)) ⊆ tsupport (⇑f) := by
  have h2 (μ : Fin 4) : Function.support (⇑(coordDerivCLM μ (coordDerivCLM μ f))) ⊆ tsupport (⇑f) :=
    (support_coordDerivCLM_subset_tsupport μ _).trans
      (closure_minimal (support_coordDerivCLM_subset_tsupport μ f) isClosed_closure)
  intro x hx; by_contra hnt
  have h0 (μ : Fin 4) : coordDerivCLM μ (coordDerivCLM μ f) x = 0 := by_contra fun hne => hnt (h2 μ hne)
  have hf0 : f x = 0 := by_contra fun hne => hnt (subset_closure hne)
  exact hx (by
    change (coordDerivCLM 0 (coordDerivCLM 0 f) x - coordDerivCLM 1 (coordDerivCLM 1 f) x -
      coordDerivCLM 2 (coordDerivCLM 2 f) x - coordDerivCLM 3 (coordDerivCLM 3 f) x) +
      ((m ^ 2 : ℝ) : ℂ) * f x = 0
    rw [h0 0, h0 1, h0 2, h0 3, hf0]; ring)

/-- Every point of `Metric.closedBall 0 R` (`0 ≤ R`) is strictly spacelike-separated from every
point of the nonempty open unit ball `Metric.ball ![0, 2 * R + 3, 0, 0] 1`. -/
lemma spacelike_closedBall_unitBall {R : ℝ} (hR : 0 ≤ R) :
    ∀ x ∈ Metric.closedBall (0 : Momentum) R,
      ∀ y ∈ Metric.ball (![0, 2 * R + 3, 0, 0] : Momentum) 1,
        (x - y) ∈ SpacelikeSet := by
  intro x hx y hy
  rw [Metric.mem_closedBall, dist_zero_right] at hx
  rw [Metric.mem_ball, dist_eq_norm] at hy
  have hx0 : |x 0| ≤ R := by simpa only [Real.norm_eq_abs] using (norm_le_pi_norm x 0).trans hx
  have hx1 : |x 1| ≤ R := by simpa only [Real.norm_eq_abs] using (norm_le_pi_norm x 1).trans hx
  have hy0 : |y 0| < 1 := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm (y - ![0, 2 * R + 3, 0, 0]) 0).trans_lt hy
  have hy1 : |y 1 - (2 * R + 3)| < 1 := by
    simpa [Real.norm_eq_abs] using (norm_le_pi_norm (y - ![0, 2 * R + 3, 0, 0]) 1).trans_lt hy
  rw [abs_le] at hx0 hx1; rw [abs_lt] at hy0 hy1
  change minkNormSq (x - y) < 0; rw [minkNormSq_eq]; simp only [Pi.sub_apply]
  have h0_lt : (x 0 - y 0) ^ 2 < (R + 1) ^ 2 := by nlinarith
  have h1_gt : (R + 2) ^ 2 < (x 1 - y 1) ^ 2 := by nlinarith
  nlinarith [sq_nonneg (x 2 - y 2), sq_nonneg (x 3 - y 3)]

/-! ### Section 2: 1-Point Minkowski Fourier CLE and Local Smooth Division -/

/-- Canonical equivalence `Momentum ≃L[ℝ] (Fin 1 → Momentum)`. -/
def fin1MomEquiv : Momentum ≃L[ℝ] (Fin 1 → Momentum) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x _ => x, invFun := fun p => p 0
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun p => funext fun i => by rw [Fin.eq_zero i] }

/-- 1-point Minkowski Fourier continuous linear equivalence `minkF1 : TestFn4D ≃L[ℂ] TestFn4D`. -/
def minkF1 : TestFn4D ≃L[ℂ] TestFn4D :=
  (schwartzCompCLE fin1MomEquiv.symm).trans
    ((nPointMinkFourierPosCLE 1).trans (schwartzCompCLE fin1MomEquiv))

lemma measurePreserving_fin1MomEquiv :
    MeasurePreserving fin1MomEquiv (volume : Measure Momentum)
      (volume : Measure (Fin 1 → Momentum)) := by
  have hmeas : Measurable fin1MomEquiv := fin1MomEquiv.continuous.measurable
  refine ⟨hmeas, ?_⟩
  have hv : (volume : Measure (Fin 1 → Momentum)) = Measure.pi fun _ : Fin 1 => (volume : Measure Momentum) :=
    volume_pi
  rw [hv]; symm; refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : fin1MomEquiv ⁻¹' Set.univ.pi s = s 0 := by
    ext x; simp only [Set.mem_preimage, Set.mem_univ_pi, fin1MomEquiv]
    exact ⟨fun h => h 0, fun h i => by rw [Fin.eq_zero i]; exact h⟩
  rw [hpre, Fin.prod_univ_one]

lemma minkF1_apply (f : TestFn4D) (p : Momentum) : minkF1 f p = fourier4D f p := by
  change nPointMinkFourierPosCLE 1 (schwartzCompCLE fin1MomEquiv.symm f) (fin1MomEquiv p) = _
  rw [nPointMinkFourierPosCLE_apply]; unfold nPointMinkFourierPos
  have hemb := fin1MomEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [← measurePreserving_fin1MomEquiv.integral_comp hemb]; unfold fourier4D
  exact integral_congr_ae (ae_of_all _ fun x => by
    simp [schwartzCompCLE_apply, fin1MomEquiv, minkowskiBilin, mul_comm])

/-- Exact Fourier multiplier of `kgSchwartz m`: `f̂_{(□+m²)f}(p) = (m² - p²) f̂(p)`. -/
theorem minkF1_kgSchwartz (m : ℝ) (f : TestFn4D) (p : Momentum) :
    minkF1 (kgSchwartz m f) p = ((m ^ 2 - minkNormSq p : ℝ) : ℂ) * minkF1 f p := by
  change minkF1 ((coordDerivCLM 0 (coordDerivCLM 0 f) - coordDerivCLM 1 (coordDerivCLM 1 f) -
    coordDerivCLM 2 (coordDerivCLM 2 f) - coordDerivCLM 3 (coordDerivCLM 3 f)) +
    ((m ^ 2 : ℝ) : ℂ) • f) p = _
  rw [map_add, map_sub, map_sub, map_sub, map_smul, add_apply, sub_apply, sub_apply, sub_apply,
    smul_apply, smul_eq_mul]
  simp only [minkF1_apply, fourier4D_coordDerivCLM_sq, minkNormSq_eq]
  push_cast; ring

theorem fourier4D_kgSchwartz (m : ℝ) (f : TestFn4D) (p : Momentum) :
    fourier4D (kgSchwartz m f) p = ((m ^ 2 - minkNormSq p : ℝ) : ℂ) * fourier4D f p := by
  rw [← minkF1_apply, ← minkF1_apply, minkF1_kgSchwartz]

lemma minkF1_conjTestFn (f : TestFn4D) (p : Momentum) :
    minkF1 (conjTestFn f) p = star (minkF1 f (-p)) := by
  rw [minkF1_apply, minkF1_apply]; unfold fourier4D
  rw [Complex.star_def, ← integral_conj (f := fun x : Momentum => Complex.exp (I * (minkDot (-p) x : ℂ)) * f x)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only; rw [← Complex.star_def, star_mul, mul_comm, Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, conjTestFn_apply, Complex.star_def]
  congr 2; simp [minkDot]; ring

lemma minkF1_poincareTrans (a : Momentum) (f : TestFn4D) (p : Momentum) :
    minkF1 (poincareTestAct (poincareTrans a) f) p =
      Complex.exp (I * (minkDot a p : ℂ)) * minkF1 f p := by
  rw [minkF1_apply, minkF1_apply]
  have hact : (⇑(poincareTestAct (poincareTrans a) f) : Momentum → ℂ) =
      poincareAct4D (poincareTrans a) f := rfl
  rw [hact, fourier4D_poincareAct4D]; simp [poincareTrans, sl2Act_one]

/-- Smooth division of a compactly supported Schwartz function `η` by a smooth function `A`
that is nonzero everywhere on `tsupport η`. -/
def divCompactSchwartzOnSupport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (η : SchwartzMap E ℂ) (hη : HasCompactSupport (⇑η))
    (A : E → ℂ) (hA_smooth : ContDiff ℝ (⊤ : ℕ∞) A)
    (hA_ne : ∀ p ∈ tsupport (⇑η), A p ≠ 0) : SchwartzMap E ℂ :=
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun p : E => η p / A p) := by
    rw [contDiff_iff_contDiffAt]; intro p
    by_cases hp : p ∈ tsupport (⇑η)
    · have hinv : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : E => (A q)⁻¹) p :=
        ((contDiffAt_inv (𝕜 := ℂ) (n := (⊤ : ℕ∞)) (hA_ne p hp)).restrict_scalars ℝ).comp
          p hA_smooth.contDiffAt
      simpa only [div_eq_mul_inv] using (η.smooth ⊤).contDiffAt.mul hinv
    · have hev : (fun q : E => η q / A q) =ᶠ[𝓝 p] fun _ => (0 : ℂ) :=
        Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hp) fun q hq => by
          have h0 : η q = 0 := by_contra fun hne => hq (subset_closure hne)
          simp [h0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  HasCompactSupport.toSchwartzMap
    (HasCompactSupport.of_support_subset_isCompact hη.isCompact fun p hp =>
      subset_closure (fun h0 => hp (by simp [h0]))) hcd

lemma mul_divCompactSchwartzOnSupport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (η : SchwartzMap E ℂ) (hη : HasCompactSupport (⇑η))
    (A : E → ℂ) (hA_smooth : ContDiff ℝ (⊤ : ℕ∞) A)
    (hA_ne : ∀ p ∈ tsupport (⇑η), A p ≠ 0) (p : E) :
    A p * divCompactSchwartzOnSupport η hη A hA_smooth hA_ne p = η p := by
  change A p * (η p / A p) = η p
  by_cases hp : p ∈ tsupport (⇑η)
  · exact mul_div_cancel₀ (η p) (hA_ne p hp)
  · have h0 : η p = 0 := by_contra fun hne => hp (subset_closure hne)
    simp [h0]

/-! ### Section 3: Klein–Gordon PDE on `F.domain` via Reeh–Schlieder -/

private lemma freeScalar_twoPoint_vac_inner {m : ℝ} (hm : 0 < m) (f g : TestFn4D) :
    ⟪bosonicFockVac m,
      (freeScalarDomainOp hm f (freeScalarDomainOp hm g
        ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩) : BosonicFockHilbert m)⟫_ℂ =
      freeScalarW2 hm (conjTestFn f) g := by
  have hsymm : (fockDomEquiv m).symm ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ = bosonVac m :=
    fockDomEmbed_injective m (congr_arg Subtype.val ((fockDomEquiv m).apply_symm_apply _))
  have hvac_eq (h : TestFn4D) :
      (freeScalarDomainOp hm h ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m) =
        fockDomEmbed m (freeScalarField hm (schwartzToFreeTestFn hm h) (bosonVac m)) := by
    change fockDomEmbed m (freeScalarField hm (schwartzToFreeTestFn hm h) ((fockDomEquiv m).symm _)) = _
    rw [hsymm]
  have hadj := freeScalarDomainOp_adj hm f
    (freeScalarDomainOp hm g ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩)
    ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩
  rw [← inner_conj_symm, hadj, inner_conj_symm, hvac_eq (conjTestFn f), hvac_eq g, fockDomEmbed_inner]
  exact freeScalarField_w2_sesq hm (schwartzToFreeTestFn hm (conjTestFn f)) (schwartzToFreeTestFn hm g)

lemma freeScalar_twoPoint_eq {m : ℝ} (hm : 0 < m) (f g : TestFn4D) :
    wightmanDist (freeScalarStandardWightmanField hm) (fun _ : Fin 2 => false) (fun _ => 0)
        (prodSchwartz ![f, g]) = freeScalarW2 hm (conjTestFn f) g :=
  (wightmanDist_prodSchwartz (freeScalarStandardWightmanField hm) _ _ _).trans
    (freeScalar_twoPoint_vac_inner hm f g)

lemma contDiff_minkNormSq : ContDiff ℝ (⊤ : ℕ∞) minkNormSq := by
  have hsq (μ : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (fun p : Momentum => p μ ^ 2) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).contDiff).pow 2
  rw [show minkNormSq = fun p : Momentum => p 0 ^ 2 - p 1 ^ 2 - p 2 ^ 2 - p 3 ^ 2 from funext minkNormSq_eq]
  exact (((hsq 0).sub (hsq 1)).sub (hsq 2)).sub (hsq 3)

section JostSchroerScalar
variable {m : ℝ} (hm : 0 < m) {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {F : StandardWightmanField4D scalarSpinorRep H}

lemma jost_schroer_twoPoint_eq
    (hW2 : wightmanDist F (fun _ : Fin 2 => false) (fun _ => 0) =
      wightmanDist (freeScalarStandardWightmanField hm) (fun _ : Fin 2 => false) (fun _ => 0))
    (f g : TestFn4D) :
    ⟪F.Ω, (F.field 0 f (F.field 0 g ⟨F.Ω, F.Ω_mem_domain⟩) : H)⟫_ℂ =
      freeScalarW2 hm (conjTestFn f) g := by
  have h1 := congr_arg (fun T => T (prodSchwartz ![f, g])) hW2
  rw [wightmanDist_prodSchwartz, freeScalar_twoPoint_eq hm] at h1; exact h1

lemma jost_schroer_norm_sq_vac_eq
    (hHerm : ∀ f : TestFn4D, F.fieldAdj 0 f = F.field 0 f)
    (hW2 : wightmanDist F (fun _ : Fin 2 => false) (fun _ => 0) =
      wightmanDist (freeScalarStandardWightmanField hm) (fun _ : Fin 2 => false) (fun _ => 0))
    (f : TestFn4D) :
    ‖(F.field 0 f ⟨F.Ω, F.Ω_mem_domain⟩ : H)‖ ^ 2 = (freeScalarW2 hm f f).re := by
  have hinner : ⟪(F.field 0 f ⟨F.Ω, F.Ω_mem_domain⟩ : H),
      (F.field 0 f ⟨F.Ω, F.Ω_mem_domain⟩ : H)⟫_ℂ = freeScalarW2 hm f f := by
    rw [F.field_adj_inner 0 f ⟨F.Ω, F.Ω_mem_domain⟩, hHerm (conjTestFn f),
      jost_schroer_twoPoint_eq hm hW2]
    have hcc : conjTestFn (conjTestFn f) = f := by ext x; simp [conjTestFn_apply]
    rw [hcc]
  simpa only [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] using congr_arg Complex.re hinner

lemma jost_schroer_vac_eq_zero_of_fourierOnShell_zero
    (hHerm : ∀ f : TestFn4D, F.fieldAdj 0 f = F.field 0 f)
    (hW2 : wightmanDist F (fun _ : Fin 2 => false) (fun _ => 0) =
      wightmanDist (freeScalarStandardWightmanField hm) (fun _ : Fin 2 => false) (fun _ => 0))
    {f : TestFn4D} (hf : ∀ q : Fin 3 → ℝ, fourierOnShell hm f q = 0) :
    F.field 0 f ⟨F.Ω, F.Ω_mem_domain⟩ = 0 := by
  apply Subtype.ext
  have hsq : ‖(F.field 0 f ⟨F.Ω, F.Ω_mem_domain⟩ : H)‖ ^ 2 = 0 := by
    rw [jost_schroer_norm_sq_vac_eq hm hHerm hW2 f]; unfold freeScalarW2; simp [hf]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)

lemma jost_schroer_kg_vacuum
    (hHerm : ∀ f : TestFn4D, F.fieldAdj 0 f = F.field 0 f)
    (hW2 : wightmanDist F (fun _ : Fin 2 => false) (fun _ => 0) =
      wightmanDist (freeScalarStandardWightmanField hm) (fun _ : Fin 2 => false) (fun _ => 0))
    (f : TestFn4D) :
    F.field 0 (kgSchwartz m f) ⟨F.Ω, F.Ω_mem_domain⟩ = 0 :=
  jost_schroer_vac_eq_zero_of_fourierOnShell_zero hm hHerm hW2 fun q => by
    unfold fourierOnShell; rw [fourier4D_kgSchwartz, onShellFourMom_minkNormSq]; simp

/-- **Jost–Schroer Klein–Gordon PDE on `F.domain`:**
If `F` is a local Hermitian scalar `StandardWightmanField4D` whose 2-point distribution coincides
with the 4D free massive Klein–Gordon 2-point distribution (`m > 0`), then
`F.field 0 (kgSchwartz m f) = 0` on all of `F.domain` for every `f : TestFn4D`. -/
theorem jost_schroer_kg_domain
    (hHerm : ∀ f : TestFn4D, F.fieldAdj 0 f = F.field 0 f)
    (hloc : PureStarOpSpacelikeComm F.toPureWightmanField4D)
    (hW2 : wightmanDist F (fun _ : Fin 2 => false) (fun _ => 0) =
      wightmanDist (freeScalarStandardWightmanField hm) (fun _ : Fin 2 => false) (fun _ => 0))
    (f : TestFn4D) :
    F.field 0 (kgSchwartz m f) = 0 := by
  have hcomp : ∀ g : TestFn4D, HasCompactSupport (⇑g) → F.field 0 (kgSchwartz m g) = 0 := by
    intro g hg
    obtain ⟨R, hR⟩ := hg.isCompact.isBounded.subset_closedBall (0 : Momentum)
    let R' : ℝ := max R 0
    have hsupp : Function.support (⇑(kgSchwartz m g)) ⊆ Metric.closedBall (0 : Momentum) R' :=
      (support_kgSchwartz_subset_tsupport m g).trans
        (hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0)))
    exact standardWightman_reeh_schlieder_star_field_separability F (Or.inl hloc)
      Metric.isOpen_ball ⟨![0, 2 * R' + 3, 0, 0], Metric.mem_ball_self one_pos⟩
      (spacelike_closedBall_unitBall (le_max_right R 0)) false 0 hsupp
      (jost_schroer_kg_vacuum hm hHerm hW2 g)
  refine LinearMap.ext fun ψ => Subtype.ext (eq_zero_of_inner_domain_eq_zero F fun χ => ?_)
  have hcont : Continuous fun g : TestFn4D => ⟪(χ : H), (F.field 0 (kgSchwartz m g) ψ : H)⟫_ℂ :=
    (F.field_weak_continuous 0 χ ψ).comp (kgSchwartz m).continuous
  exact congr_fun (Continuous.ext_on dense_hasCompactSupport_testFn4D hcont continuous_const
    fun g hg => by rw [hcomp g hg]; simp) f

end JostSchroerScalar

/-! ### Section 4: Smooth Frequency Cutoffs and On-Shell Splitting -/

/-- Smooth positive-frequency cutoff: `= 1` on `p 0 ≥ m / 2`, `= 0` on `p 0 ≤ m / 4`. -/
def etaPos {m : ℝ} (_hm : 0 < m) (p : Momentum) : ℂ :=
  ((Real.smoothTransition ((p 0 - m / 4) / (m / 4)) : ℝ) : ℂ)

/-- Smooth negative-frequency cutoff: `= 1` on `p 0 ≤ -(m / 2)`, `= 0` on `p 0 ≥ -(m / 4)`. -/
def etaNeg {m : ℝ} (_hm : 0 < m) (p : Momentum) : ℂ :=
  ((Real.smoothTransition ((-p 0 - m / 4) / (m / 4)) : ℝ) : ℂ)

lemma hasTemperateGrowth_etaPos {m : ℝ} (hm : 0 < m) : Function.HasTemperateGrowth (etaPos hm) := by
  have hproj : Function.HasTemperateGrowth (fun p : Momentum => p 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (0 : Fin 4)).hasTemperateGrowth
  have hlin : Function.HasTemperateGrowth (fun p : Momentum => (p 0 - m / 4) / (m / 4)) := by
    rw [show (fun p : Momentum => (p 0 - m / 4) / (m / 4)) =
      fun p => (p 0 - m / 4) * (m / 4)⁻¹ from funext fun _ => div_eq_mul_inv _ _]
    exact (hproj.sub (Function.HasTemperateGrowth.const _)).mul (Function.HasTemperateGrowth.const _)
  exact Function.Complex.hasTemperateGrowth_ofReal.comp (hasTemperateGrowth_smoothTransition.comp hlin)

lemma hasTemperateGrowth_etaNeg {m : ℝ} (hm : 0 < m) : Function.HasTemperateGrowth (etaNeg hm) := by
  have hproj : Function.HasTemperateGrowth (fun p : Momentum => p 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (0 : Fin 4)).hasTemperateGrowth
  have hlin : Function.HasTemperateGrowth (fun p : Momentum => (-p 0 - m / 4) / (m / 4)) := by
    rw [show (fun p : Momentum => (-p 0 - m / 4) / (m / 4)) =
      fun p => (-p 0 - m / 4) * (m / 4)⁻¹ from funext fun _ => div_eq_mul_inv _ _]
    exact (hproj.neg.sub (Function.HasTemperateGrowth.const _)).mul (Function.HasTemperateGrowth.const _)
  exact Function.Complex.hasTemperateGrowth_ofReal.comp (hasTemperateGrowth_smoothTransition.comp hlin)

lemma etaPos_eq_one {m : ℝ} (hm : 0 < m) {p : Momentum} (hp : m / 2 ≤ p 0) : etaPos hm p = 1 := by
  have h1 : 1 ≤ (p 0 - m / 4) / (m / 4) := (one_le_div (by positivity)).mpr (by linarith)
  unfold etaPos; simp [Real.smoothTransition.one_of_one_le h1]

lemma etaPos_eq_zero {m : ℝ} (hm : 0 < m) {p : Momentum} (hp : p 0 ≤ m / 4) : etaPos hm p = 0 := by
  have h0 : (p 0 - m / 4) / (m / 4) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  unfold etaPos; simp [Real.smoothTransition.zero_of_nonpos h0]

lemma etaNeg_eq_one {m : ℝ} (hm : 0 < m) {p : Momentum} (hp : p 0 ≤ -(m / 2)) : etaNeg hm p = 1 := by
  have h1 : 1 ≤ (-p 0 - m / 4) / (m / 4) := (one_le_div (by positivity)).mpr (by linarith)
  unfold etaNeg; simp [Real.smoothTransition.one_of_one_le h1]

lemma etaNeg_eq_zero {m : ℝ} (hm : 0 < m) {p : Momentum} (hp : -(m / 4) ≤ p 0) : etaNeg hm p = 0 := by
  have h0 : (-p 0 - m / 4) / (m / 4) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  unfold etaNeg; simp [Real.smoothTransition.zero_of_nonpos h0]

/-- Continuous positive-frequency projection on `TestFn4D`. -/
def posFreqProj {m : ℝ} (hm : 0 < m) : TestFn4D →L[ℂ] TestFn4D :=
  minkF1.symm.toContinuousLinearMap.comp
    ((SchwartzMap.smulLeftCLM ℂ (etaPos hm)).comp minkF1.toContinuousLinearMap)

/-- Continuous negative-frequency projection on `TestFn4D`. -/
def negFreqProj {m : ℝ} (hm : 0 < m) : TestFn4D →L[ℂ] TestFn4D :=
  minkF1.symm.toContinuousLinearMap.comp
    ((SchwartzMap.smulLeftCLM ℂ (etaNeg hm)).comp minkF1.toContinuousLinearMap)

lemma minkF1_posFreqProj {m : ℝ} (hm : 0 < m) (f : TestFn4D) (p : Momentum) :
    minkF1 (posFreqProj hm f) p = etaPos hm p * minkF1 f p := by
  change (minkF1 (minkF1.symm (SchwartzMap.smulLeftCLM ℂ (etaPos hm) (minkF1 f)))) p = _
  rw [ContinuousLinearEquiv.apply_symm_apply,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_etaPos hm), smul_eq_mul]

lemma minkF1_negFreqProj {m : ℝ} (hm : 0 < m) (f : TestFn4D) (p : Momentum) :
    minkF1 (negFreqProj hm f) p = etaNeg hm p * minkF1 f p := by
  change (minkF1 (minkF1.symm (SchwartzMap.smulLeftCLM ℂ (etaNeg hm) (minkF1 f)))) p = _
  rw [ContinuousLinearEquiv.apply_symm_apply,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_etaNeg hm), smul_eq_mul]

lemma conjTestFn_posFreqProj {m : ℝ} (hm : 0 < m) (f : TestFn4D) :
    conjTestFn (posFreqProj hm f) = negFreqProj hm (conjTestFn f) := by
  apply minkF1.injective; ext p
  rw [minkF1_conjTestFn, minkF1_posFreqProj, minkF1_negFreqProj, minkF1_conjTestFn, star_mul']
  simp [etaPos, etaNeg]

lemma conjTestFn_negFreqProj {m : ℝ} (hm : 0 < m) (f : TestFn4D) :
    conjTestFn (negFreqProj hm f) = posFreqProj hm (conjTestFn f) := by
  apply minkF1.injective; ext p
  rw [minkF1_conjTestFn, minkF1_negFreqProj, minkF1_posFreqProj, minkF1_conjTestFn, star_mul']
  simp [etaPos, etaNeg]

lemma posFreqProj_poincareTrans {m : ℝ} (hm : 0 < m) (a : Momentum) (f : TestFn4D) :
    posFreqProj hm (poincareTestAct (poincareTrans a) f) =
      poincareTestAct (poincareTrans a) (posFreqProj hm f) := by
  apply minkF1.injective; ext p
  rw [minkF1_posFreqProj, minkF1_poincareTrans, minkF1_poincareTrans, minkF1_posFreqProj]; ring

lemma negFreqProj_poincareTrans {m : ℝ} (hm : 0 < m) (a : Momentum) (f : TestFn4D) :
    negFreqProj hm (poincareTestAct (poincareTrans a) f) =
      poincareTestAct (poincareTrans a) (negFreqProj hm f) := by
  apply minkF1.injective; ext p
  rw [minkF1_negFreqProj, minkF1_poincareTrans, minkF1_poincareTrans, minkF1_negFreqProj]; ring

lemma fourierOnShell_posFreqProj {m : ℝ} (hm : 0 < m) (f : TestFn4D) (q : Fin 3 → ℝ) :
    fourierOnShell hm (posFreqProj hm f) q = fourierOnShell hm f q := by
  unfold fourierOnShell; rw [← minkF1_apply, ← minkF1_apply, minkF1_posFreqProj]
  have hge_m : m ≤ onShellFourMom hm q 0 := by
    rw [onShellFourMom_zero]; unfold omegaMass massShellEnergy
    exact Real.le_sqrt_of_sq_le (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (q i)])
  rw [etaPos_eq_one hm (by linarith), one_mul]

lemma fourierOnShell_negFreqProj {m : ℝ} (hm : 0 < m) (f : TestFn4D) (q : Fin 3 → ℝ) :
    fourierOnShell hm (negFreqProj hm f) q = 0 := by
  unfold fourierOnShell; rw [← minkF1_apply, minkF1_negFreqProj]
  have hge_m : m ≤ onShellFourMom hm q 0 := by
    rw [onShellFourMom_zero]; unfold omegaMass massShellEnergy
    exact Real.le_sqrt_of_sq_le (by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (q i)])
  rw [etaNeg_eq_zero hm (by linarith), zero_mul]

lemma freeScalarW2_negFreqProj_left {m : ℝ} (hm : 0 < m) (f g : TestFn4D) :
    freeScalarW2 hm (conjTestFn (negFreqProj hm f)) g = freeScalarW2 hm (conjTestFn f) g := by
  rw [conjTestFn_negFreqProj]; unfold freeScalarW2
  exact integral_congr_ae (ae_of_all _ fun q => by dsimp only; rw [fourierOnShell_posFreqProj])

lemma freeScalarW2_negFreqProj_right {m : ℝ} (hm : 0 < m) (f g : TestFn4D) :
    freeScalarW2 hm (conjTestFn f) (negFreqProj hm g) = 0 := by
  unfold freeScalarW2; simp [fourierOnShell_negFreqProj]

section JostSchroerSplit
variable {m : ℝ} (hm : 0 < m) {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {F : StandardWightmanField4D scalarSpinorRep H}

/-- **On-Shell Frequency Splitting on `F.domain`:**
Under the Jost–Schroer hypotheses, `φ(f) = φ(posFreqProj hm f) + φ(negFreqProj hm f)` identically
on `F.domain` for every `f : TestFn4D`. -/
theorem jost_schroer_freq_split
    (hHerm : ∀ f : TestFn4D, F.fieldAdj 0 f = F.field 0 f)
    (hloc : PureStarOpSpacelikeComm F.toPureWightmanField4D)
    (hW2 : wightmanDist F (fun _ : Fin 2 => false) (fun _ => 0) =
      wightmanDist (freeScalarStandardWightmanField hm) (fun _ : Fin 2 => false) (fun _ => 0))
    (f : TestFn4D) (ψ : F.domain) :
    F.field 0 f ψ = F.field 0 (posFreqProj hm f) ψ + F.field 0 (negFreqProj hm f) ψ := by
  let R_op : TestFn4D →L[ℂ] TestFn4D :=
    ContinuousLinearMap.id ℂ TestFn4D - posFreqProj hm - negFreqProj hm
  have hzero_rem : F.field 0 (R_op f) ψ = 0 := by
    apply Subtype.ext; refine eq_zero_of_inner_domain_eq_zero F fun χ => ?_
    have hcont : Continuous fun g : TestFn4D => ⟪(χ : H), (F.field 0 (R_op (minkF1.symm g)) ψ : H)⟫_ℂ :=
      (F.field_weak_continuous 0 χ ψ).comp (R_op.continuous.comp minkF1.symm.continuous)
    have hcomp : ∀ g : TestFn4D, HasCompactSupport (⇑g) →
        ⟪(χ : H), (F.field 0 (R_op (minkF1.symm g)) ψ : H)⟫_ℂ = 0 := by
      intro g hg
      let η : TestFn4D := minkF1 (R_op (minkF1.symm g))
      have hη_eq (p : Momentum) : η p = (1 - etaPos hm p - etaNeg hm p) * g p := by
        change minkF1 (minkF1.symm g - posFreqProj hm (minkF1.symm g) - negFreqProj hm (minkF1.symm g)) p = _
        rw [map_sub, map_sub, sub_apply, sub_apply, minkF1_posFreqProj, minkF1_negFreqProj,
          ContinuousLinearEquiv.apply_symm_apply]; ring
      have hη_comp : HasCompactSupport (⇑η) :=
        HasCompactSupport.of_support_subset_isCompact hg.isCompact fun p hp =>
          subset_closure (fun h0 => hp (by rw [hη_eq p, h0, mul_zero]))
      have hA_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun p : Momentum => ((m ^ 2 - minkNormSq p : ℝ) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_minkNormSq)
      have hA_ne : ∀ p ∈ tsupport (⇑η), ((m ^ 2 - minkNormSq p : ℝ) : ℂ) ≠ 0 := by
        intro p hp
        have hp_bd : |p 0| ≤ m / 2 := by
          rw [abs_le]; constructor
          · by_contra hlt; push Not at hlt
            have hev : ∀ q ∈ { q : Momentum | q 0 < -(m / 2) }, η q = 0 := fun q (hq : q 0 < -(m / 2)) => by
              rw [hη_eq q, etaPos_eq_zero hm (by linarith), etaNeg_eq_one hm hq.le]; ring
            exact (notMem_tsupport_iff_eventuallyEq.mpr
              (Filter.eventually_of_mem ((isOpen_lt (continuous_apply 0) continuous_const).mem_nhds hlt) hev)) hp
          · by_contra hlt; push Not at hlt
            have hev : ∀ q ∈ { q : Momentum | m / 2 < q 0 }, η q = 0 := fun q (hq : m / 2 < q 0) => by
              rw [hη_eq q, etaPos_eq_one hm hq.le, etaNeg_eq_zero hm (by linarith)]; ring
            exact (notMem_tsupport_iff_eventuallyEq.mpr
              (Filter.eventually_of_mem ((isOpen_lt continuous_const (continuous_apply 0)).mem_nhds hlt) hev)) hp
        have hpos : 0 < m ^ 2 - minkNormSq p := by
          rw [minkNormSq_eq]
          have h0 : p 0 ^ 2 ≤ (m / 2) ^ 2 := by
            rw [← sq_abs (p 0)]; exact pow_le_pow_left₀ (abs_nonneg _) hp_bd 2
          nlinarith [sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
        exact Complex.ofReal_ne_zero.mpr hpos.ne'
      let u : TestFn4D := minkF1.symm (divCompactSchwartzOnSupport η hη_comp _ hA_smooth hA_ne)
      have hkg_eq : R_op (minkF1.symm g) = kgSchwartz m u := by
        apply minkF1.injective; ext p; rw [minkF1_kgSchwartz]
        change η p = ((m ^ 2 - minkNormSq p : ℝ) : ℂ) *
          (minkF1 (minkF1.symm (divCompactSchwartzOnSupport η hη_comp _ hA_smooth hA_ne))) p
        rw [ContinuousLinearEquiv.apply_symm_apply]
        exact (mul_divCompactSchwartzOnSupport η hη_comp _ hA_smooth hA_ne p).symm
      rw [hkg_eq, jost_schroer_kg_domain hm hHerm hloc hW2 u]; simp
    have hval := congr_fun (Continuous.ext_on dense_hasCompactSupport_testFn4D hcont continuous_const hcomp)
      (minkF1 f)
    simpa [ContinuousLinearEquiv.symm_apply_apply] using hval
  have hsub : F.field 0 f ψ - F.field 0 (posFreqProj hm f) ψ - F.field 0 (negFreqProj hm f) ψ = 0 := by
    have hlin : F.field 0 (R_op f) ψ =
        F.field 0 f ψ - F.field 0 (posFreqProj hm f) ψ - F.field 0 (negFreqProj hm f) ψ := by
      change F.field 0 (f - posFreqProj hm f - negFreqProj hm f) ψ = _
      rw [map_sub, map_sub]; rfl
    rw [← hlin, hzero_rem]
  exact eq_of_sub_eq_zero (by simpa [sub_sub, add_comm] using hsub)

/-- Negative-frequency (annihilation) part annihilates the vacuum. -/
theorem jost_schroer_negFreq_vac
    (hHerm : ∀ f : TestFn4D, F.fieldAdj 0 f = F.field 0 f)
    (hW2 : wightmanDist F (fun _ : Fin 2 => false) (fun _ => 0) =
      wightmanDist (freeScalarStandardWightmanField hm) (fun _ : Fin 2 => false) (fun _ => 0))
    (f : TestFn4D) :
    F.field 0 (negFreqProj hm f) ⟨F.Ω, F.Ω_mem_domain⟩ = 0 :=
  jost_schroer_vac_eq_zero_of_fourierOnShell_zero hm hHerm hW2 (fourierOnShell_negFreqProj hm f)

/-- Adjoint of the positive-frequency (creation) part annihilates the vacuum. -/
theorem jost_schroer_conj_posFreq_vac
    (hHerm : ∀ f : TestFn4D, F.fieldAdj 0 f = F.field 0 f)
    (hW2 : wightmanDist F (fun _ : Fin 2 => false) (fun _ => 0) =
      wightmanDist (freeScalarStandardWightmanField hm) (fun _ : Fin 2 => false) (fun _ => 0))
    (f : TestFn4D) :
    F.field 0 (conjTestFn (posFreqProj hm f)) ⟨F.Ω, F.Ω_mem_domain⟩ = 0 := by
  rw [conjTestFn_posFreqProj]; exact jost_schroer_negFreq_vac hm hHerm hW2 (conjTestFn f)

end JostSchroerSplit

end
end SymmetryPhysics.Spacetime.Wightman.HaagsTheorem4D
