/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wightman.FreeFockSpace4D
import EverythingIsALie.Spacetime.Wightman.FreeScalarWightman4D
import EverythingIsALie.Spacetime.Wightman.PaleyWienerKG4D

/-!
# 4D Free Massive Scalar Microcausality & Bosonic Fock-Space Field

Combines the Paley–Wiener engine (`PaleyWienerKG4D`) with the 4D massive Wightman 2-point function
(`FreeScalarWightman4D`) and symmetric Fock space (`FreeFockSpace4D`) to prove:

1. **Full 4D Smeared Spacelike Microcausality (`freeScalarW2_spacelike_comm_zero`):** For any two
   compactly supported `C²` test functions separated across a spacelike slab (`2 T < c₂ - c₁`),
   `freeScalarW2 hm (conjFn f) g = freeScalarW2 hm (conjFn g) f`, lifted covariantly to any
   Poincaré-transformed spacelike configuration (`freeScalarW2_spacelike_comm_zero_poincare`).
2. **Constructive Bosonic Fock Space & Free Massive Klein–Gordon Field:** Instantiates
   `BosonicFockDom m`, creation/annihilation operators with exact CCR (`boson_ccr`), Hermitian free
   scalar field `freeScalarField hm f`, exact vacuum 2-point function (`freeScalarField_w2_vac`,
   `freeScalarField_w2_sesq`), exact Fock-domain commutator (`freeScalarField_comm`), and exact
   spacelike operator microcausality `[φ(f), φ(g)] = 0` (`freeScalarField_spacelike_comm_zero`).
-/

namespace EverythingIsALie.Spacetime.WightmanTube
open EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Complex Matrix MeasureTheory Filter
open scoped Matrix InnerProductSpace ENNReal Topology Interval
noncomputable section

/-! ### Section 1: 4D Spatial Fourier Transform & Full Smeared Spacelike Microcausality -/

private lemma integrable_phase_4D (p : Momentum) {h : (Fin 4 → ℝ) → ℂ} (hh : Integrable h volume) :
    Integrable (fun x : Fin 4 → ℝ => Complex.exp (I * (minkDot p x : ℂ)) * h x) volume :=
  hh.norm.mono' (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    (by unfold minkDot; exact ((((continuous_const.mul (continuous_apply 0)).sub (continuous_const.mul (continuous_apply 1))).sub
      (continuous_const.mul (continuous_apply 2))).sub (continuous_const.mul (continuous_apply 3))))))).aestronglyMeasurable).mul
    hh.aestronglyMeasurable) (ae_of_all _ fun x => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul])

/-- Spatial 3D Fourier transform `∫_{ℝ³} e^{i q·x⃗} f(x₀, x⃗) d³x⃗`. -/
def spatialFourierPos (f : (Fin 4 → ℝ) → ℂ) (x₀ : ℝ) (q : Fin 3 → ℝ) : ℂ :=
  ∫ x : Fin 3 → ℝ, Complex.exp (I * ((q 0 * x 0 + q 1 * x 1 + q 2 * x 2 : ℝ) : ℂ)) * f (Fin.cons x₀ x)

lemma fourierOnShell_eq_spatialFourierPos {m : ℝ} (hm : 0 < m) {f : (Fin 4 → ℝ) → ℂ}
    (hf : Integrable f volume) (q : Fin 3 → ℝ) :
    fourierOnShell hm f q =
      ∫ x₀ : ℝ, Complex.exp (I * ((omegaMass m q * x₀ : ℝ) : ℂ)) * spatialFourierPos f x₀ (-q) := by
  let e : (Fin 4 → ℝ) ≃ᵐ ℝ × (Fin 3 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  have hmp : MeasurePreserving e.symm ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)))
      (Measure.pi fun _ : Fin 4 => (volume : Measure ℝ)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin 4 => (volume : Measure ℝ)) 0).symm
  have hfi : Integrable (fun x : Fin 4 → ℝ => Complex.exp (I * (minkDot (onShellFourMom hm q) x : ℂ)) * f x) (Measure.pi fun _ => volume) := by
    rw [← volume_pi]; exact integrable_phase_4D _ hf
  have hfi_p : Integrable (fun z : ℝ × (Fin 3 → ℝ) => Complex.exp (I * (minkDot (onShellFourMom hm q) (e.symm z) : ℂ)) * f (e.symm z))
      ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ))) :=
    (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hfi
  unfold fourierOnShell fourier4D
  rw [volume_pi, ← hmp.integral_comp' (g := fun x => Complex.exp (I * (minkDot (onShellFourMom hm q) x : ℂ)) * f x),
      integral_prod _ hfi_p]
  refine integral_congr_ae (ae_of_all _ fun x₀ => ?_)
  dsimp only; unfold spatialFourierPos; rw [← volume_pi, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have he : e.symm (x₀, x) = Fin.cons x₀ x := by ext μ; cases μ using Fin.cases <;> simp [e]
  dsimp only; rw [he, ← mul_assoc, ← Complex.exp_add]; congr 2
  have hc1 : Fin.cons (α := fun _ => ℝ) x₀ x 1 = x 0 := rfl
  have hc2 : Fin.cons (α := fun _ => ℝ) x₀ x 2 = x 1 := rfl
  have hc3 : Fin.cons (α := fun _ => ℝ) x₀ x 3 = x 2 := rfl
  simp only [minkDot, onShellFourMom_zero, onShellFourMom_one, onShellFourMom_two, onShellFourMom_three,
    Fin.cons_zero, hc1, hc2, hc3, Pi.neg_apply]; push_cast; ring

lemma star_fourierOnShell_conjFn_eq {m : ℝ} (hm : 0 < m) {f : (Fin 4 → ℝ) → ℂ}
    (hf : Integrable f volume) (q : Fin 3 → ℝ) :
    star (fourierOnShell hm (conjFn f) q) =
      ∫ x₀ : ℝ, Complex.exp (-I * ((omegaMass m q * x₀ : ℝ) : ℂ)) * spatialFourierPos f x₀ q := by
  have hfc : Integrable (conjFn f) volume := Complex.conjCLE.toContinuousLinearMap.integrable_comp hf
  rw [fourierOnShell_eq_spatialFourierPos hm hfc q, Complex.star_def, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x₀ => ?_)
  dsimp only; rw [map_mul, ← Complex.exp_conj]; congr 1
  · simp [Complex.conj_I]
  · unfold spatialFourierPos; rw [← integral_conj]; refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only; rw [map_mul, ← Complex.exp_conj]; congr 1
    · congr 1; simp only [Pi.neg_apply, map_mul, Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
    · simp [conjFn]

/-- **Spacelike Slab Support + `C²` Smoothness in `x₁`:** exact hypotheses for Paley–Wiener microcausality. -/
structure SpacelikeSlabData (f g : (Fin 4 → ℝ) → ℂ) where
  (T a₁ c₁ c₂ b₂ B : ℝ)
  (hT : 0 ≤ T) (hsep : 2 * T < c₂ - c₁)
  (hf_cont : Continuous f) (hg_cont : Continuous g)
  hf_supp : ∀ x : Fin 4 → ℝ, f x ≠ 0 → |x 0| ≤ T ∧ x 1 ∈ Set.Icc a₁ c₁ ∧ |x 2| ≤ B ∧ |x 3| ≤ B
  hg_supp : ∀ y : Fin 4 → ℝ, g y ≠ 0 → |y 0| ≤ T ∧ y 1 ∈ Set.Icc c₂ b₂ ∧ |y 2| ≤ B ∧ |y 3| ≤ B
  (hg_diff1 : ∀ y : Fin 4 → ℝ, Differentiable ℝ (fun t : ℝ => g (Function.update y 1 t))) (hg_cont1 : Continuous (coordDeriv 1 g))
  (hg_diff2 : ∀ y : Fin 4 → ℝ, Differentiable ℝ (fun t : ℝ => coordDeriv 1 g (Function.update y 1 t))) (hg_cont2 : Continuous (coordDeriv 1 (coordDeriv 1 g)))
  hprod_int : Integrable (fun p : (ℝ × ℝ) × (Fin 3 → ℝ) => ‖spatialFourierPos f p.1.1 p.2‖ * ‖spatialFourierPos g p.1.2 (-p.2)‖) (volume.prod volume)

private lemma continuous_cons4 {X : Type*} [TopologicalSpace X] {a : X → ℝ} {v : X → Fin 3 → ℝ}
    (ha : Continuous a) (hv : Continuous v) : Continuous fun x : X => Fin.cons (α := fun _ => ℝ) (a x) (v x) :=
  continuous_pi fun μ => by cases μ using Fin.cases with | zero => simpa using ha | succ i => exact (continuous_apply i).comp hv

private lemma continuous_spatialFourierPos_of_box {h : (Fin 4 → ℝ) → ℂ} {T a b B : ℝ}
    (hh : Continuous h) (hsupp : ∀ x : Fin 4 → ℝ, h x ≠ 0 → |x 0| ≤ T ∧ x 1 ∈ Set.Icc a b ∧ |x 2| ≤ B ∧ |x 3| ≤ B) :
    Continuous fun p : ℝ × (Fin 3 → ℝ) => spatialFourierPos h p.1 p.2 := by
  let S3 : Set (Fin 3 → ℝ) := Set.pi Set.univ fun i : Fin 3 => match i with | 0 => Set.Icc a b | 1 => Set.Icc (-B) B | 2 => Set.Icc (-B) B
  refine continuous_integral_compact_box (S := S3) (isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc) ?_ fun p x hx => ?_
  · exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (((((continuous_apply 0).comp (continuous_snd.comp continuous_fst)).mul ((continuous_apply 0).comp continuous_snd)).add
        (((continuous_apply 1).comp (continuous_snd.comp continuous_fst)).mul ((continuous_apply 1).comp continuous_snd))).add
        (((continuous_apply 2).comp (continuous_snd.comp continuous_fst)).mul ((continuous_apply 2).comp continuous_snd)))))).mul
      (hh.comp (continuous_cons4 (continuous_fst.comp continuous_fst) continuous_snd))
  · have hs := hsupp _ (right_ne_zero_of_mul hx); simp only [Fin.cons_zero] at hs
    intro i _; fin_cases i; exact hs.2.1; exact abs_le.mp hs.2.2.1; exact abs_le.mp hs.2.2.2

private lemma integrable_of_box_support {h : (Fin 4 → ℝ) → ℂ} {T a b B : ℝ}
    (hh : Continuous h) (hsupp : ∀ x : Fin 4 → ℝ, h x ≠ 0 → |x 0| ≤ T ∧ x 1 ∈ Set.Icc a b ∧ |x 2| ≤ B ∧ |x 3| ≤ B) :
    Integrable h volume := by
  let S : Set (Fin 4 → ℝ) := Set.pi Set.univ fun μ : Fin 4 =>
    match μ with | 0 => Set.Icc (-T) T | 1 => Set.Icc a b | 2 => Set.Icc (-B) B | 3 => Set.Icc (-B) B
  refine integrable_of_compact_support (S := S) (isCompact_univ_pi fun μ => by fin_cases μ <;> exact isCompact_Icc) hh fun x hx μ _ => ?_
  rcases hsupp x hx with ⟨h0, h1, h2, h3⟩; fin_cases μ; exact abs_le.mp h0; exact h1; exact abs_le.mp h2; exact abs_le.mp h3

private lemma piFinSuccAbove0_symm_apply {α : Type*} [MeasurableSpace α] (u : α) (q : Fin 2 → α) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => α) 0).symm (u, q) = ![u, q 0, q 1] := by
  ext i; rw [MeasurableEquiv.piFinSuccAbove_symm_apply]
  change Fin.insertNth (α := fun _ => α) 0 u q i = ![u, q 0, q 1] i; rw [Fin.insertNth_zero']
  fin_cases i; exact Fin.cons_zero (α := fun _ => α) u q; exact Fin.cons_succ (α := fun _ => α) u q 0; exact Fin.cons_succ (α := fun _ => α) u q 1

private lemma spatialFourierPos_eq_laplace {h : (Fin 4 → ℝ) → ℂ} {T a b B : ℝ}
    (hh : Continuous h) (hsupp : ∀ x : Fin 4 → ℝ, h x ≠ 0 → |x 0| ≤ T ∧ x 1 ∈ Set.Icc a b ∧ |x 2| ≤ B ∧ |x 3| ≤ B)
    (t₀ u q₁ q₂ : ℝ) :
    spatialFourierPos h t₀ ![u, q₁, q₂] =
      laplaceFourier (fun x₁ => ∫ x23 : Fin 2 → ℝ, Complex.exp (I * ((q₁ * x23 0 + q₂ * x23 1 : ℝ) : ℂ)) * h ![t₀, x₁, x23 0, x23 1]) (u : ℂ) := by
  let e3 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have hmp3 : MeasurePreserving e3.symm ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)))
      (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)) := (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => (volume : Measure ℝ)) 0).symm
  let S3 : Set (Fin 3 → ℝ) := Set.pi Set.univ fun i : Fin 3 => match i with | 0 => Set.Icc a b | 1 => Set.Icc (-B) B | 2 => Set.Icc (-B) B
  have hi3 : Integrable (fun x : Fin 3 → ℝ => Complex.exp (I * ((![u, q₁, q₂] 0 * x 0 + ![u, q₁, q₂] 1 * x 1 + ![u, q₁, q₂] 2 * x 2 : ℝ) : ℂ)) * h (Fin.cons t₀ x)) (Measure.pi fun _ => volume) := by
    rw [← volume_pi]
    refine integrable_of_compact_support (S := S3) (isCompact_univ_pi fun i => by fin_cases i <;> exact isCompact_Icc)
      ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (((continuous_const.mul (continuous_apply 0)).add (continuous_const.mul (continuous_apply 1))).add (continuous_const.mul (continuous_apply 2)))))).mul
        (hh.comp (continuous_cons4 continuous_const continuous_id))) fun x hx i _ => ?_
    have hs := hsupp _ (right_ne_zero_of_mul hx); simp only [Fin.cons_zero] at hs
    fin_cases i; exact hs.2.1; exact abs_le.mp hs.2.2.1; exact abs_le.mp hs.2.2.2
  have hi3_p : Integrable (fun z : ℝ × (Fin 2 → ℝ) => Complex.exp (I * ((![u, q₁, q₂] 0 * (e3.symm z) 0 +
        ![u, q₁, q₂] 1 * (e3.symm z) 1 + ![u, q₁, q₂] 2 * (e3.symm z) 2 : ℝ) : ℂ)) * h (Fin.cons t₀ (e3.symm z)))
      ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ))) :=
    (hmp3.integrable_comp_emb e3.symm.measurableEmbedding).mpr hi3
  unfold spatialFourierPos laplaceFourier
  rw [volume_pi, ← hmp3.integral_comp' (g := fun x => Complex.exp (I * ((![u, q₁, q₂] 0 * x 0 + ![u, q₁, q₂] 1 * x 1 + ![u, q₁, q₂] 2 * x 2 : ℝ) : ℂ)) * h (Fin.cons t₀ x)),
      integral_prod _ hi3_p]
  refine integral_congr_ae (ae_of_all _ fun x₁ => ?_)
  dsimp only; rw [← volume_pi, ← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun x23 => ?_)
  have he3 : e3.symm (x₁, x23) = ![x₁, x23 0, x23 1] := piFinSuccAbove0_symm_apply x₁ x23
  have hvec : Fin.cons (α := fun _ => ℝ) t₀ ![x₁, x23 0, x23 1] = ![t₀, x₁, x23 0, x23 1] := rfl
  dsimp only; rw [he3, hvec, ← mul_assoc, ← Complex.exp_add]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  congr 1; congr 1; push_cast; ring

/-- Upper-half-plane `exp(-c₂ v) / (1 + u²)` bound for the `g`-slice Laplace–Fourier transform. -/
private lemma laplaceFourier_gslice_bound {f g : (Fin 4 → ℝ) → ℂ} (hfg : SpacelikeSlabData f g)
    (y₀ : ℝ) (qperp : Fin 2 → ℝ) :
    ∃ Cg : ℝ, 0 ≤ Cg ∧ ∀ u v : ℝ, 0 ≤ v →
      ‖laplaceFourier (fun y₁ => ∫ y23 : Fin 2 → ℝ,
          Complex.exp (-I * ((qperp 0 * y23 0 + qperp 1 * y23 1 : ℝ) : ℂ)) * g ![y₀, y₁, y23 0, y23 1]) ((u : ℂ) + I * (v : ℂ))‖ ≤
        Cg * Real.exp (-hfg.c₂ * v) / (1 + u ^ 2) := by
  let S2 : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ : Fin 2 => Set.Icc (-hfg.B) hfg.B
  have hS2 : IsCompact S2 := isCompact_univ_pi fun _ => isCompact_Icc
  let gSlice (y23 : Fin 2 → ℝ) (y₁ : ℝ) : ℂ := g ![y₀, y₁, y23 0, y23 1]
  let gSlice2 (y23 : Fin 2 → ℝ) (y₁ : ℝ) : ℂ := coordDeriv 1 (coordDeriv 1 g) ![y₀, y₁, y23 0, y23 1]
  have hvec_cont : Continuous fun p : ℝ × (Fin 2 → ℝ) => ![y₀, p.1, p.2 0, p.2 1] :=
    continuous_pi fun μ => by fin_cases μ; exact continuous_const; exact continuous_fst; exact (continuous_apply 0).comp continuous_snd; exact (continuous_apply 1).comp continuous_snd
  have hderiv_slices : ∀ y23, deriv (gSlice y23) = (fun y₁ => coordDeriv 1 g ![y₀, y₁, y23 0, y23 1]) ∧
      deriv (deriv (gSlice y23)) = gSlice2 y23 := fun y23 => by
    have hupd_eq : ∀ y₁ s : ℝ, Function.update ![y₀, y₁, y23 0, y23 1] 1 s = ![y₀, s, y23 0, y23 1] := fun y₁ s => by
      ext μ; fin_cases μ <;> simp [Function.update]
    have h1 : deriv (gSlice y23) = fun y₁ => coordDeriv 1 g ![y₀, y₁, y23 0, y23 1] := funext fun y₁ => by
      unfold gSlice coordDeriv; congr 1; exact funext fun s => congr_arg g (hupd_eq y₁ s).symm
    exact ⟨h1, funext fun y₁ => by rw [h1]; unfold gSlice2 coordDeriv; congr 1; exact funext fun s => congr_arg (coordDeriv 1 g) (hupd_eq y₁ s).symm⟩
  have hg_ibp : ∀ (y23 : Fin 2 → ℝ) (z : ℂ), laplaceFourier (gSlice2 y23) z = -(z ^ 2) * laplaceFourier (gSlice y23) z := fun y23 z => by
    have hupd : ∀ s : ℝ, Function.update ![y₀, (0 : ℝ), y23 0, y23 1] 1 s = ![y₀, s, y23 0, y23 1] := fun s => by
      ext μ; fin_cases μ <;> simp [Function.update]
    rcases hderiv_slices y23 with ⟨hd1, hd2⟩
    have hc_in : Continuous fun y₁ : ℝ => ![y₀, y₁, y23 0, y23 1] := hvec_cont.comp (continuous_id.prodMk continuous_const)
    have hsupp0 : ∀ y₁, gSlice y23 y₁ ≠ 0 → y₁ ∈ Set.Icc hfg.c₂ hfg.b₂ := fun y₁ hy => (hfg.hg_supp _ hy).2.1
    have hd_g : Differentiable ℝ (gSlice y23) := by
      convert hfg.hg_diff1 ![y₀, (0 : ℝ), y23 0, y23 1] using 1; exact funext fun s => congr_arg g (hupd s).symm
    have hd_dg : Differentiable ℝ (deriv (gSlice y23)) := by
      rw [hd1]; convert hfg.hg_diff2 ![y₀, (0 : ℝ), y23 0, y23 1] using 1; exact funext fun s => congr_arg (coordDeriv 1 g) (hupd s).symm
    rw [← hd2, laplaceFourier_deriv hd_dg (hd1 ▸ hfg.hg_cont1.comp hc_in) (hd2 ▸ hfg.hg_cont2.comp hc_in) (compact_deriv_supp hsupp0) z,
        laplaceFourier_deriv hd_g (hfg.hg_cont.comp hc_in) (hd1 ▸ hfg.hg_cont1.comp hc_in) hsupp0 z,
        ← mul_assoc, show (-I * z) * (-I * z) = -(z ^ 2) by linear_combination z ^ 2 * Complex.I_sq]
  have hbdd0 : BddAbove ((fun p : ℝ × (Fin 2 → ℝ) => ‖g ![y₀, p.1, p.2 0, p.2 1]‖) '' (Set.Icc hfg.c₂ hfg.b₂ ×ˢ S2)) :=
    ((isCompact_Icc.prod hS2).image (hfg.hg_cont.norm.comp hvec_cont)).bddAbove
  have hbdd2 : BddAbove ((fun p : ℝ × (Fin 2 → ℝ) => ‖coordDeriv 1 (coordDeriv 1 g) ![y₀, p.1, p.2 0, p.2 1]‖) '' (Set.Icc hfg.c₂ hfg.b₂ ×ˢ S2)) :=
    ((isCompact_Icc.prod hS2).image (hfg.hg_cont2.norm.comp hvec_cont)).bddAbove
  let M0 : ℝ := max (sSup ((fun p : ℝ × (Fin 2 → ℝ) => ‖g ![y₀, p.1, p.2 0, p.2 1]‖) '' (Set.Icc hfg.c₂ hfg.b₂ ×ˢ S2))) 0
  let M2 : ℝ := max (sSup ((fun p : ℝ × (Fin 2 → ℝ) => ‖coordDeriv 1 (coordDeriv 1 g) ![y₀, p.1, p.2 0, p.2 1]‖) '' (Set.Icc hfg.c₂ hfg.b₂ ×ˢ S2))) 0
  let Cg : ℝ := (M0 + M2) * (volume (Set.Icc hfg.c₂ hfg.b₂)).toReal * (volume S2).toReal
  have hM0 : 0 ≤ M0 := le_max_right _ _
  have hM2 : 0 ≤ M2 := le_max_right _ _
  refine ⟨Cg, by positivity, fun u v hv => ?_⟩
  let z : ℂ := (u : ℂ) + I * (v : ℂ)
  -- Fubini swap between y₁ and y₂₃
  let G : ℝ × (Fin 2 → ℝ) → ℂ := fun p =>
    Complex.exp (I * z * (p.1 : ℂ)) * (Complex.exp (-I * ((qperp 0 * p.2 0 + qperp 1 * p.2 1 : ℝ) : ℂ)) * g ![y₀, p.1, p.2 0, p.2 1])
  have hG_int : Integrable G (volume.prod volume) := integrable_of_compact_support (isCompact_Icc.prod hS2)
    ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).mul
      ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        ((continuous_const.mul ((continuous_apply 0).comp continuous_snd)).add (continuous_const.mul ((continuous_apply 1).comp continuous_snd)))))).mul
        (hfg.hg_cont.comp hvec_cont)))
    fun p hp => by
      have hs := hfg.hg_supp _ (right_ne_zero_of_mul (right_ne_zero_of_mul hp))
      exact ⟨hs.2.1, fun i _ => by fin_cases i; exact abs_le.mp hs.2.2.1; exact abs_le.mp hs.2.2.2⟩
  have hfub : laplaceFourier (fun y₁ => ∫ y23 : Fin 2 → ℝ,
        Complex.exp (-I * ((qperp 0 * y23 0 + qperp 1 * y23 1 : ℝ) : ℂ)) * g ![y₀, y₁, y23 0, y23 1]) z =
      ∫ y23 : Fin 2 → ℝ, Complex.exp (-I * ((qperp 0 * y23 0 + qperp 1 * y23 1 : ℝ) : ℂ)) * laplaceFourier (gSlice y23) z := by
    rw [show laplaceFourier _ z = ∫ y₁, ∫ y23, G (y₁, y23) from integral_congr_ae (ae_of_all _ fun y₁ => (integral_const_mul _ _).symm),
        integral_integral_swap hG_int]
    refine integral_congr_ae (ae_of_all _ fun y23 => ?_); dsimp only; unfold laplaceFourier gSlice; rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y₁ => by simp only [G]; ring)
  rw [hfub]
  have hslice_bd : ∀ y23 : Fin 2 → ℝ,
      ‖Complex.exp (-I * ((qperp 0 * y23 0 + qperp 1 * y23 1 : ℝ) : ℂ)) * laplaceFourier (gSlice y23) z‖ ≤
      Set.indicator S2 (fun _ => (M0 + M2) * (volume (Set.Icc hfg.c₂ hfg.b₂)).toReal * Real.exp (-hfg.c₂ * v) / (1 + u ^ 2)) y23 := fun y23 => by
    by_cases hy23 : y23 ∈ S2
    · rw [Set.indicator_of_mem hy23, norm_mul, show -I * ↑(qperp 0 * y23 0 + qperp 1 * y23 1) = ((-(qperp 0 * y23 0 + qperp 1 * y23 1) : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
      have hc_in : Continuous fun y₁ : ℝ => ![y₀, y₁, y23 0, y23 1] := hvec_cont.comp (continuous_id.prodMk continuous_const)
      have hsupp0 : ∀ y₁, gSlice y23 y₁ ≠ 0 → y₁ ∈ Set.Icc hfg.c₂ hfg.b₂ := fun y₁ hy => (hfg.hg_supp _ hy).2.1
      have hsupp2 : ∀ y₁, gSlice2 y23 y₁ ≠ 0 → y₁ ∈ Set.Icc hfg.c₂ hfg.b₂ := (hderiv_slices y23).2 ▸ compact_deriv_supp (compact_deriv_supp hsupp0)
      have h0_int : Integrable (gSlice y23) volume := integrable_of_compact_support isCompact_Icc (hfg.hg_cont.comp hc_in) hsupp0
      have h2_int : Integrable (gSlice2 y23) volume := integrable_of_compact_support isCompact_Icc (hfg.hg_cont2.comp hc_in) hsupp2
      have hnorm_z2 : u ^ 2 * ‖laplaceFourier (gSlice y23) z‖ ≤ ‖laplaceFourier (gSlice2 y23) z‖ := by
        rw [hg_ibp y23 z, norm_mul, norm_neg, norm_pow]
        exact mul_le_mul_of_nonneg_right (by rw [Complex.sq_norm, Complex.normSq_apply]; simp [z]; nlinarith [sq_nonneg v]) (norm_nonneg _)
      have hint_le : ∀ (φ' : ℝ → ℂ) (M' : ℝ), 0 ≤ M' → Integrable φ' volume → (∀ y₁, φ' y₁ ≠ 0 → y₁ ∈ Set.Icc hfg.c₂ hfg.b₂) →
          (∀ y₁ ∈ Set.Icc hfg.c₂ hfg.b₂, ‖φ' y₁‖ ≤ M') → ∫ y₁ : ℝ, ‖φ' y₁‖ ≤ M' * (volume (Set.Icc hfg.c₂ hfg.b₂)).toReal := fun φ' M' hM' hi hs hle => by
        have hdom : Integrable (Set.indicator (Set.Icc hfg.c₂ hfg.b₂) (fun _ : ℝ => M')) volume :=
          (integrableOn_const (μ := volume) (C := M') (hs := by simp [Real.volume_Icc])).integrable_indicator measurableSet_Icc
        refine (integral_mono hi.norm hdom fun y₁ => ?_).trans (by rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_comm]; rfl)
        by_cases hy : φ' y₁ = 0
        · rw [hy, norm_zero]; exact Set.indicator_nonneg (fun _ _ => hM') y₁
        · rw [Set.indicator_of_mem (hs y₁ hy)]; exact hle y₁ (hs y₁ hy)
      have hle0 := (norm_laplaceFourier_le h0_int (fun y₁ hy => (hsupp0 y₁ hy).1) u v hv).trans
        (mul_le_mul_of_nonneg_left (hint_le _ M0 hM0 h0_int hsupp0 fun y₁ hy => (le_csSup hbdd0 ⟨(y₁, y23), ⟨hy, hy23⟩, rfl⟩).trans (le_max_left _ _)) (Real.exp_pos _).le)
      have hle2 := hnorm_z2.trans ((norm_laplaceFourier_le h2_int (fun y₁ hy => (hsupp2 y₁ hy).1) u v hv).trans
        (mul_le_mul_of_nonneg_left (hint_le _ M2 hM2 h2_int hsupp2 fun y₁ hy => (le_csSup hbdd2 ⟨(y₁, y23), ⟨hy, hy23⟩, rfl⟩).trans (le_max_left _ _)) (Real.exp_pos _).le))
      rw [le_div_iff₀ (by positivity)]; linarith
    · rw [Set.indicator_of_notMem hy23]
      have hz : laplaceFourier (gSlice y23) z = 0 := integral_eq_zero_of_ae (ae_of_all _ fun y₁ => by
        have : gSlice y23 y₁ = 0 := by
          by_contra hne; have hs := hfg.hg_supp _ hne
          exact hy23 fun i _ => by fin_cases i; exact abs_le.mp hs.2.2.1; exact abs_le.mp hs.2.2.2
        simp [this])
      simp [hz]
  have hdom_S2 : Integrable (Set.indicator S2 (fun _ : Fin 2 → ℝ =>
      (M0 + M2) * (volume (Set.Icc hfg.c₂ hfg.b₂)).toReal * Real.exp (-hfg.c₂ * v) / (1 + u ^ 2))) volume :=
    (integrableOn_const (hs := hS2.measure_lt_top.ne)).integrable_indicator hS2.measurableSet
  have hcont_l : Continuous fun y23 : Fin 2 → ℝ => laplaceFourier (gSlice y23) z :=
    continuous_integral_compact_box isCompact_Icc
      ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).mul
        (hfg.hg_cont.comp (hvec_cont.comp (continuous_snd.prodMk continuous_fst))))
      fun _ y₁ hy => (hfg.hg_supp _ (right_ne_zero_of_mul hy)).2.1
  refine (norm_integral_le_integral_norm _).trans ((integral_mono (hdom_S2.mono'
    (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_const.mul (continuous_apply 0)).add (continuous_const.mul (continuous_apply 1)))))).mul hcont_l).norm).aestronglyMeasurable
    (ae_of_all _ fun y23 => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hslice_bd y23)) hdom_S2 hslice_bd).trans ?_)
  rw [integral_indicator hS2.measurableSet, setIntegral_const, smul_eq_mul]; simp only [Cg, Measure.real]; ring_nf; rfl

/-- Slice Paley–Wiener vanishing for fixed `(x₀, y₀)` with `|y₀ - x₀| < c₂ - c₁` and fixed `(q₁, q₂)`. -/
private lemma kgSinc_slice_zero {m : ℝ} {f g : (Fin 4 → ℝ) → ℂ} (hfg : SpacelikeSlabData f g)
    {x₀ y₀ : ℝ} (ht : |x₀| ≤ hfg.T ∧ |y₀| ≤ hfg.T) (qperp : Fin 2 → ℝ) :
    ∫ u : ℝ, kgSinc (Real.sqrt (m ^ 2 + qperp 0 ^ 2 + qperp 1 ^ 2)) (y₀ - x₀) (u : ℂ) *
      spatialFourierPos f x₀ ![u, qperp 0, qperp 1] * spatialFourierPos g y₀ ![-u, -qperp 0, -qperp 1] = 0 := by
  rw [← integral_neg_eq_self]
  let S2 : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ : Fin 2 => Set.Icc (-hfg.B) hfg.B
  have hS2 : IsCompact S2 := isCompact_univ_pi fun _ => isCompact_Icc
  let φ : ℝ → ℂ := fun x₁ => ∫ x23 : Fin 2 → ℝ,
    Complex.exp (I * ((qperp 0 * x23 0 + qperp 1 * x23 1 : ℝ) : ℂ)) * f ![x₀, -x₁, x23 0, x23 1]
  let ψ : ℝ → ℂ := fun y₁ => ∫ y23 : Fin 2 → ℝ,
    Complex.exp (-I * ((qperp 0 * y23 0 + qperp 1 * y23 1 : ℝ) : ℂ)) * g ![y₀, y₁, y23 0, y23 1]
  have hφ_supp : ∀ x₁, φ x₁ ≠ 0 → x₁ ∈ Set.Icc (-hfg.c₁) (-hfg.a₁) := fun x₁ hx => by
    by_contra hnot; apply hx; refine integral_eq_zero_of_ae (ae_of_all _ fun x23 => ?_)
    have : f ![x₀, -x₁, x23 0, x23 1] = 0 := by
      by_contra hne; have hs := (hfg.hf_supp _ hne).2.1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hs; exact hnot ⟨by linarith [hs.2], by linarith [hs.1]⟩
    simp [this]
  have hψ_supp : ∀ y₁, ψ y₁ ≠ 0 → y₁ ∈ Set.Icc hfg.c₂ hfg.b₂ := fun y₁ hy => by
    by_contra hnot; apply hy; refine integral_eq_zero_of_ae (ae_of_all _ fun y23 => ?_)
    have : g ![y₀, y₁, y23 0, y23 1] = 0 := by by_contra hne; exact hnot (hfg.hg_supp _ hne).2.1
    simp [this]
  have hφ_cont : Continuous φ := continuous_integral_compact_box hS2
    ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_const.mul ((continuous_apply 0).comp continuous_snd)).add (continuous_const.mul ((continuous_apply 1).comp continuous_snd)))))).mul
      (hfg.hf_cont.comp (continuous_pi fun μ => by fin_cases μ; exact continuous_const; exact continuous_fst.neg; exact (continuous_apply 0).comp continuous_snd; exact (continuous_apply 1).comp continuous_snd)))
    fun _ x23 hx => by have hs := hfg.hf_supp _ (right_ne_zero_of_mul hx); exact fun i _ => by fin_cases i; exact abs_le.mp hs.2.2.1; exact abs_le.mp hs.2.2.2
  have hψ_cont : Continuous ψ := continuous_integral_compact_box hS2
    ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((continuous_const.mul ((continuous_apply 0).comp continuous_snd)).add (continuous_const.mul ((continuous_apply 1).comp continuous_snd)))))).mul
      (hfg.hg_cont.comp (continuous_pi fun μ => by fin_cases μ; exact continuous_const; exact continuous_fst; exact (continuous_apply 0).comp continuous_snd; exact (continuous_apply 1).comp continuous_snd)))
    fun _ y23 hy => by have hs := hfg.hg_supp _ (right_ne_zero_of_mul hy); exact fun i _ => by fin_cases i; exact abs_le.mp hs.2.2.1; exact abs_le.mp hs.2.2.2
  have hrew : ∀ u : ℝ, kgSinc (Real.sqrt (m ^ 2 + qperp 0 ^ 2 + qperp 1 ^ 2)) (y₀ - x₀) ((-u : ℝ) : ℂ) *
        spatialFourierPos f x₀ ![-u, qperp 0, qperp 1] * spatialFourierPos g y₀ ![- -u, -qperp 0, -qperp 1] =
      kgSinc (Real.sqrt (m ^ 2 + qperp 0 ^ 2 + qperp 1 ^ 2)) (y₀ - x₀) (u : ℂ) * (laplaceFourier φ (u : ℂ) * laplaceFourier ψ (u : ℂ)) := fun u => by
    rw [show kgSinc (Real.sqrt (m ^ 2 + qperp 0 ^ 2 + qperp 1 ^ 2)) (y₀ - x₀) ((-u : ℝ) : ℂ) =
        kgSinc (Real.sqrt (m ^ 2 + qperp 0 ^ 2 + qperp 1 ^ 2)) (y₀ - x₀) (u : ℂ) by unfold kgSinc; simp,
        spatialFourierPos_eq_laplace hfg.hf_cont hfg.hf_supp, neg_neg,
        spatialFourierPos_eq_laplace hfg.hg_cont hfg.hg_supp, mul_assoc]
    congr 1; congr 1
    · unfold laplaceFourier; rw [← integral_neg_eq_self]; refine integral_congr_ae (ae_of_all _ fun x₁ => ?_)
      simp only [φ]; congr 2; push_cast; ring
    · unfold laplaceFourier ψ; refine integral_congr_ae (ae_of_all _ fun y₁ => ?_)
      dsimp only; congr 1; refine integral_congr_ae (ae_of_all _ fun y23 => ?_)
      dsimp only; congr 1; congr 1; push_cast; ring
  simp_rw [hrew]
  obtain ⟨Cg, hCg, hψ_bd⟩ := laplaceFourier_gslice_bound hfg y₀ qperp
  have hφ_int : Integrable φ volume := integrable_of_compact_support isCompact_Icc hφ_cont hφ_supp
  exact kgSinc_paley_wiener_zero (a := hfg.c₂ - hfg.c₁) (by linarith [abs_sub y₀ x₀, ht.1, ht.2, hfg.hsep])
    (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) hCg)
    ((differentiable_laplaceFourier hφ_cont hφ_supp).mul (differentiable_laplaceFourier hψ_cont hψ_supp))
    fun u v hv => by
      calc ‖laplaceFourier φ ((u : ℂ) + I * (v : ℂ)) * laplaceFourier ψ ((u : ℂ) + I * (v : ℂ))‖
          = ‖laplaceFourier φ ((u : ℂ) + I * (v : ℂ))‖ * ‖laplaceFourier ψ ((u : ℂ) + I * (v : ℂ))‖ := norm_mul _ _
        _ ≤ (Real.exp (-(-hfg.c₁) * v) * ∫ x₁, ‖φ x₁‖) * (Cg * Real.exp (-hfg.c₂ * v) / (1 + u ^ 2)) :=
              mul_le_mul (norm_laplaceFourier_le hφ_int (fun x₁ hx => (hφ_supp x₁ hx).1) u v hv) (hψ_bd u v hv) (norm_nonneg _) (by positivity)
        _ = ((∫ x₁ : ℝ, ‖φ x₁‖) * Cg) * (Real.exp (-(-hfg.c₁) * v) * Real.exp (-hfg.c₂ * v)) / (1 + u ^ 2) := by ring
        _ = ((∫ x₁ : ℝ, ‖φ x₁‖) * Cg) * Real.exp (-(hfg.c₂ - hfg.c₁) * v) / (1 + u ^ 2) := by
              rw [← Real.exp_add]; congr 1; congr 1; congr 1; ring

private lemma freeScalarW2_comm_pointwise_eq {m : ℝ} (hm : 0 < m) {f g : (Fin 4 → ℝ) → ℂ}
    (hfg : SpacelikeSlabData f g) (hf_int : Integrable f volume) (hg_int : Integrable g volume) (q : Fin 3 → ℝ) :
    (star (fourierOnShell hm (conjFn f) q) * fourierOnShell hm g q -
        star (fourierOnShell hm (conjFn g) (-q)) * fourierOnShell hm f (-q)) * ((2 * omegaMass m q : ℝ) : ℂ)⁻¹ =
      ∫ t : ℝ × ℝ, I * kgSinc (Real.sqrt (m ^ 2 + q 1 ^ 2 + q 2 ^ 2)) (t.2 - t.1) (q 0) *
        spatialFourierPos f t.1 q * spatialFourierPos g t.2 (-q) := by
  have h0_zero : ∀ {φ : (Fin 4 → ℝ) → ℂ} {x₀ : ℝ} {q : Fin 3 → ℝ}, (∀ x, φ (Fin.cons x₀ x) = 0) → spatialFourierPos φ x₀ q = 0 :=
    fun h => integral_eq_zero_of_ae (ae_of_all _ fun x => by simp [h x])
  have hsf_int : Integrable (fun x₀ : ℝ => spatialFourierPos f x₀ q) volume :=
    integrable_of_compact_support isCompact_Icc ((continuous_spatialFourierPos_of_box hfg.hf_cont hfg.hf_supp).comp (continuous_id.prodMk continuous_const))
      fun x₀ hx => abs_le.mp (by by_contra hnot; exact hx (h0_zero fun x => by by_contra hne; exact hnot (hfg.hf_supp _ hne).1))
  have hsg_int : Integrable (fun y₀ : ℝ => spatialFourierPos g y₀ (-q)) volume :=
    integrable_of_compact_support isCompact_Icc ((continuous_spatialFourierPos_of_box hfg.hg_cont hfg.hg_supp).comp (continuous_id.prodMk continuous_const))
      fun y₀ hy => abs_le.mp (by by_contra hnot; exact hy (h0_zero fun y => by by_contra hne; exact hnot (hfg.hg_supp _ hne).1))
  have hph : ∀ {φ : ℝ → ℂ} (c : ℝ), Integrable φ volume → Integrable (fun t : ℝ => Complex.exp (I * ((c * t : ℝ) : ℂ)) * φ t) volume :=
    fun c hφ => hφ.norm.mono' (((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable).mul hφ.aestronglyMeasurable)
      (ae_of_all _ fun t => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hω_neg : omegaMass m (-q) = omegaMass m q := by unfold omegaMass massShellEnergy; simp [Fin.sum_univ_three]
  rw [star_fourierOnShell_conjFn_eq hm hf_int q, fourierOnShell_eq_spatialFourierPos hm hg_int q,
      star_fourierOnShell_conjFn_eq hm hg_int (-q), fourierOnShell_eq_spatialFourierPos hm hf_int (-q),
      hω_neg, neg_neg, ← integral_prod_mul, ← integral_prod_mul]
  have hswap : (∫ t : ℝ × ℝ, (Complex.exp (-I * ↑(omegaMass m q * t.1)) * spatialFourierPos g t.1 (-q)) *
        (Complex.exp (I * ↑(omegaMass m q * t.2)) * spatialFourierPos f t.2 q) ∂(volume.prod volume)) =
      ∫ t : ℝ × ℝ, (Complex.exp (I * ↑(omegaMass m q * t.1)) * spatialFourierPos f t.1 q) *
        (Complex.exp (-I * ↑(omegaMass m q * t.2)) * spatialFourierPos g t.2 (-q)) ∂(volume.prod volume) := by
    rw [← (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := volume)).integral_comp MeasurableEquiv.prodComm.measurableEmbedding]
    exact integral_congr_ae (ae_of_all _ fun t => by simp [mul_comm])
  have hneg_exp : ∀ (c : ℝ) (φ : ℝ → ℂ), (fun t : ℝ => Complex.exp (-I * ↑(c * t)) * φ t) =
      fun t => Complex.exp (I * ↑((-c) * t)) * φ t := fun c φ => funext fun t => by push_cast; ring_nf
  have hf1 : Integrable (fun t : ℝ => Complex.exp (-I * ↑(omegaMass m q * t)) * spatialFourierPos f t q) volume := by
    rw [hneg_exp]; exact hph (-omegaMass m q) hsf_int
  have hg2 : Integrable (fun t : ℝ => Complex.exp (-I * ↑(omegaMass m q * t)) * spatialFourierPos g t (-q)) volume := by
    rw [hneg_exp]; exact hph (-omegaMass m q) hsg_int
  rw [hswap, ← integral_sub (hf1.mul_prod (hph (omegaMass m q) hsg_int)) ((hph (omegaMass m q) hsf_int).mul_prod hg2),
      ← integral_mul_const, ← Measure.volume_eq_prod]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  dsimp only
  have hω : Real.sqrt (q 0 ^ 2 + Real.sqrt (m ^ 2 + q 1 ^ 2 + q 2 ^ 2) ^ 2) = omegaMass m q := by
    rw [Real.sq_sqrt (by positivity)]; unfold omegaMass massShellEnergy; congr 1; rw [Fin.sum_univ_three]; ring
  have hsin : Complex.exp (I * ↑(omegaMass m q * (t.2 - t.1))) - Complex.exp (-I * ↑(omegaMass m q * (t.2 - t.1))) =
      2 * I * Complex.sin ↑((t.2 - t.1) * omegaMass m q) := by
    rw [Complex.sin]
    have ha : -(((t.2 - t.1) * omegaMass m q : ℝ) : ℂ) * I = -I * ↑(omegaMass m q * (t.2 - t.1)) := by push_cast; ring
    have hb : (((t.2 - t.1) * omegaMass m q : ℝ) : ℂ) * I = I * ↑(omegaMass m q * (t.2 - t.1)) := by push_cast; ring
    rw [ha, hb]
    linear_combination (Complex.exp (I * ↑(omegaMass m q * (t.2 - t.1))) - Complex.exp (-I * ↑(omegaMass m q * (t.2 - t.1)))) * Complex.I_sq
  have hexp1 : Complex.exp (-I * ↑(omegaMass m q * t.1)) * Complex.exp (I * ↑(omegaMass m q * t.2)) =
      Complex.exp (I * ↑(omegaMass m q * (t.2 - t.1))) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hexp2 : Complex.exp (I * ↑(omegaMass m q * t.1)) * Complex.exp (-I * ↑(omegaMass m q * t.2)) =
      Complex.exp (-I * ↑(omegaMass m q * (t.2 - t.1))) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [kgSinc_ofReal _ _ _ (by rw [hω]; exact massShellEnergy_pos hm q), hω]
  have hωne : ((omegaMass m q : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (massShellEnergy_pos hm q).ne'
  calc ((Complex.exp (-I * ↑(omegaMass m q * t.1)) * spatialFourierPos f t.1 q) * (Complex.exp (I * ↑(omegaMass m q * t.2)) * spatialFourierPos g t.2 (-q)) -
        (Complex.exp (I * ↑(omegaMass m q * t.1)) * spatialFourierPos f t.1 q) * (Complex.exp (-I * ↑(omegaMass m q * t.2)) * spatialFourierPos g t.2 (-q))) *
        ((2 * omegaMass m q : ℝ) : ℂ)⁻¹
      = (Complex.exp (I * ↑(omegaMass m q * (t.2 - t.1))) - Complex.exp (-I * ↑(omegaMass m q * (t.2 - t.1)))) *
          ((2 * omegaMass m q : ℝ) : ℂ)⁻¹ * spatialFourierPos f t.1 q * spatialFourierPos g t.2 (-q) := by
            linear_combination (hexp1 - hexp2) * (((2 * omegaMass m q : ℝ) : ℂ)⁻¹ * spatialFourierPos f t.1 q * spatialFourierPos g t.2 (-q))
    _ = I * (Complex.sin ↑((t.2 - t.1) * omegaMass m q) / ↑(omegaMass m q)) * spatialFourierPos f t.1 q * spatialFourierPos g t.2 (-q) := by
          rw [hsin]; push_cast; field_simp [hωne]

private lemma integrable_kgSinc_kernel {m : ℝ} (hm : 0 < m) {f g : (Fin 4 → ℝ) → ℂ} (hfg : SpacelikeSlabData f g) :
    Integrable (fun p : (ℝ × ℝ) × (Fin 3 → ℝ) =>
      I * kgSinc (Real.sqrt (m ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2)) (p.1.2 - p.1.1) (p.2 0) *
        spatialFourierPos f p.1.1 p.2 * spatialFourierPos g p.1.2 (-p.2)) (volume.prod volume) := by
  have hsf := continuous_spatialFourierPos_of_box hfg.hf_cont hfg.hf_supp
  have hsg := (continuous_spatialFourierPos_of_box hfg.hg_cont hfg.hg_supp).comp (continuous_fst.prodMk continuous_snd.neg)
  have hkg : Continuous fun p : (ℝ × ℝ) × (Fin 3 → ℝ) =>
      kgSinc (Real.sqrt (m ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2)) (p.1.2 - p.1.1) (p.2 0) := by
    have hrew : (fun p : (ℝ × ℝ) × (Fin 3 → ℝ) => kgSinc (Real.sqrt (m ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2)) (p.1.2 - p.1.1) (p.2 0)) =
        fun p => Complex.sin (((p.1.2 - p.1.1) * omegaMass m p.2 : ℝ) : ℂ) / (omegaMass m p.2 : ℂ) := funext fun p => by
      have hω : Real.sqrt (p.2 0 ^ 2 + Real.sqrt (m ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2) ^ 2) = omegaMass m p.2 := by
        rw [Real.sq_sqrt (by positivity)]; unfold omegaMass massShellEnergy; congr 1; rw [Fin.sum_univ_three]; ring
      rw [kgSinc_ofReal _ _ _ (by rw [hω]; exact massShellEnergy_pos hm p.2), hω]
    rw [hrew]
    exact (Complex.continuous_sin.comp (Complex.continuous_ofReal.comp
      (((continuous_snd.comp continuous_fst).sub (continuous_fst.comp continuous_fst)).mul ((continuous_massShellEnergy m).comp continuous_snd)))).div
      (Complex.continuous_ofReal.comp ((continuous_massShellEnergy m).comp continuous_snd))
      fun p => Complex.ofReal_ne_zero.mpr (massShellEnergy_pos hm p.2).ne'
  refine (hfg.hprod_int.const_mul (2 * hfg.T)).mono'
    ((((continuous_const.mul hkg).mul (hsf.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))).mul
      (hsg.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).aestronglyMeasurable) (ae_of_all _ fun p => ?_)
  by_cases hf0 : spatialFourierPos f p.1.1 p.2 = 0
  · simp [hf0]
  · by_cases hg0 : spatialFourierPos g p.1.2 (-p.2) = 0
    · simp [hg0]
    · have hx0 : |p.1.1| ≤ hfg.T := by by_contra hnot; exact hf0 (integral_eq_zero_of_ae (ae_of_all _ fun x => by simp [show f (Fin.cons p.1.1 x) = 0 by by_contra hne; exact hnot (hfg.hf_supp _ hne).1]))
      have hy0 : |p.1.2| ≤ hfg.T := by by_contra hnot; exact hg0 (integral_eq_zero_of_ae (ae_of_all _ fun y => by simp [show g (Fin.cons p.1.2 y) = 0 by by_contra hne; exact hnot (hfg.hg_supp _ hne).1]))
      have hkg_bd := norm_kgSinc_le (Real.sqrt (m ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2)) (p.1.2 - p.1.1) (p.2 0 : ℂ)
      simp only [Complex.ofReal_im, abs_zero, mul_zero, Real.exp_zero, mul_one] at hkg_bd
      calc ‖I * kgSinc (Real.sqrt (m ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2)) (p.1.2 - p.1.1) (p.2 0) *
              spatialFourierPos f p.1.1 p.2 * spatialFourierPos g p.1.2 (-p.2)‖
          = ‖kgSinc (Real.sqrt (m ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2)) (p.1.2 - p.1.1) (p.2 0)‖ *
              (‖spatialFourierPos f p.1.1 p.2‖ * ‖spatialFourierPos g p.1.2 (-p.2)‖) := by simp only [norm_mul, Complex.norm_I, one_mul]; ring
        _ ≤ (2 * hfg.T) * (‖spatialFourierPos f p.1.1 p.2‖ * ‖spatialFourierPos g p.1.2 (-p.2)‖) :=
              mul_le_mul_of_nonneg_right (hkg_bd.trans (by linarith [abs_sub p.1.2 p.1.1])) (by positivity)

private lemma kgKernel_row_eq_zero {m : ℝ} {f g : (Fin 4 → ℝ) → ℂ} (hfg : SpacelikeSlabData f g)
    (t : ℝ × ℝ)
    (hKt : Integrable (fun q : Fin 3 → ℝ => I * kgSinc (Real.sqrt (m ^ 2 + q 1 ^ 2 + q 2 ^ 2)) (t.2 - t.1) (q 0) *
      spatialFourierPos f t.1 q * spatialFourierPos g t.2 (-q)) volume) :
    ∫ q : Fin 3 → ℝ, I * kgSinc (Real.sqrt (m ^ 2 + q 1 ^ 2 + q 2 ^ 2)) (t.2 - t.1) (q 0) *
      spatialFourierPos f t.1 q * spatialFourierPos g t.2 (-q) = 0 := by
  by_cases ht : |t.1| ≤ hfg.T ∧ |t.2| ≤ hfg.T
  · let e3 : (Fin 3 → ℝ) ≃ᵐ ℝ × (Fin 2 → ℝ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
    have hmp3 : MeasurePreserving e3.symm ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)))
        (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)) := (measurePreserving_piFinSuccAbove (fun _ : Fin 3 => (volume : Measure ℝ)) 0).symm
    have hKt' : Integrable (fun q : Fin 3 → ℝ => I * kgSinc (Real.sqrt (m ^ 2 + q 1 ^ 2 + q 2 ^ 2)) (t.2 - t.1) (q 0) *
        spatialFourierPos f t.1 q * spatialFourierPos g t.2 (-q)) (Measure.pi fun _ => volume) := by rwa [← volume_pi]
    have hKt_p : Integrable (fun z : ℝ × (Fin 2 → ℝ) => I * kgSinc (Real.sqrt (m ^ 2 + (e3.symm z) 1 ^ 2 + (e3.symm z) 2 ^ 2)) (t.2 - t.1) ((e3.symm z) 0) *
        spatialFourierPos f t.1 (e3.symm z) * spatialFourierPos g t.2 (-(e3.symm z)))
        ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ))) :=
      (hmp3.integrable_comp_emb e3.symm.measurableEmbedding).mpr hKt'
    rw [volume_pi, ← hmp3.integral_comp' (g := fun q => I * kgSinc (Real.sqrt (m ^ 2 + q 1 ^ 2 + q 2 ^ 2)) (t.2 - t.1) (q 0) *
      spatialFourierPos f t.1 q * spatialFourierPos g t.2 (-q)), integral_prod_symm _ hKt_p]
    exact integral_eq_zero_of_ae (ae_of_all _ fun qperp => by
      have hK_slice : (fun u : ℝ => I * kgSinc (Real.sqrt (m ^ 2 + (e3.symm (u, qperp)) 1 ^ 2 + (e3.symm (u, qperp)) 2 ^ 2)) (t.2 - t.1) ((e3.symm (u, qperp)) 0) *
            spatialFourierPos f t.1 (e3.symm (u, qperp)) * spatialFourierPos g t.2 (-(e3.symm (u, qperp)))) = fun u : ℝ =>
          I * (kgSinc (Real.sqrt (m ^ 2 + qperp 0 ^ 2 + qperp 1 ^ 2)) (t.2 - t.1) (u : ℂ) *
            spatialFourierPos f t.1 ![u, qperp 0, qperp 1] * spatialFourierPos g t.2 ![-u, -qperp 0, -qperp 1]) := funext fun u => by
        have hvec : e3.symm (u, qperp) = ![u, qperp 0, qperp 1] := piFinSuccAbove0_symm_apply u qperp
        have hneg_vec : -![u, qperp 0, qperp 1] = ![-u, -qperp 0, -qperp 1] := by ext i; fin_cases i <;> simp
        rw [hvec, hneg_vec]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
      change ∫ u : ℝ, _ = 0
      rw [hK_slice, integral_const_mul, kgSinc_slice_zero hfg ht qperp, mul_zero])
  · exact integral_eq_zero_of_ae (ae_of_all _ fun q => by
      change _ = (0 : ℂ); rcases not_and_or.mp ht with h1 | h2
      · simp [show spatialFourierPos f t.1 q = 0 from integral_eq_zero_of_ae (ae_of_all _ fun x => by simp [show f (Fin.cons t.1 x) = 0 by by_contra hne; exact h1 (hfg.hf_supp _ hne).1])]
      · simp [show spatialFourierPos g t.2 (-q) = 0 from integral_eq_zero_of_ae (ae_of_all _ fun y => by simp [show g (Fin.cons t.2 y) = 0 by by_contra hne; exact h2 (hfg.hg_supp _ hne).1])])

private lemma negFin3_measEmb : MeasurableEmbedding (fun p : Fin 3 → ℝ => -p) :=
  negFin3Equiv.measurableEmbedding

private def kgCommKernel (m : ℝ) (f g : (Fin 4 → ℝ) → ℂ) (p : (ℝ × ℝ) × (Fin 3 → ℝ)) : ℂ :=
  I * kgSinc (Real.sqrt (m ^ 2 + p.2 1 ^ 2 + p.2 2 ^ 2)) (p.1.2 - p.1.1) (p.2 0) *
    spatialFourierPos f p.1.1 p.2 * spatialFourierPos g p.1.2 (-p.2)

/-- **Full 4D Smeared Spacelike Microcausality (Paley–Wiener + Cauchy Shift):**
for any two compactly supported `C²` test functions separated across a spacelike slab (`2 T < c₂ - c₁`),
`W₂(conjFn f, g) = W₂(conjFn g, f)`. -/
theorem freeScalarW2_spacelike_comm_zero {m : ℝ} (hm : 0 < m) {f g : (Fin 4 → ℝ) → ℂ}
    (hfg : SpacelikeSlabData f g)
    (hf_int_shell : Integrable (fun q => star (fourierOnShell hm (conjFn f) q) * fourierOnShell hm g q) (onShellMeasure m))
    (hg_int_shell : Integrable (fun q => star (fourierOnShell hm (conjFn g) q) * fourierOnShell hm f q) (onShellMeasure m)) :
    freeScalarW2 hm (conjFn f) g = freeScalarW2 hm (conjFn g) f := by
  have hf_int : Integrable f volume := integrable_of_box_support hfg.hf_cont hfg.hf_supp
  have hg_int : Integrable g volume := integrable_of_box_support hfg.hg_cont hfg.hg_supp
  have hneg : freeScalarW2 hm (conjFn g) f =
      ∫ q : Fin 3 → ℝ, star (fourierOnShell hm (conjFn g) (-q)) * fourierOnShell hm f (-q) ∂(onShellMeasure m) :=
    ((measurePreserving_neg_onShellMeasure m).integral_comp negFin3_measEmb
      (fun q => star (fourierOnShell hm (conjFn g) q) * fourierOnShell hm f q)).symm
  have hg_int_neg : Integrable (fun q => star (fourierOnShell hm (conjFn g) (-q)) * fourierOnShell hm f (-q)) (onShellMeasure m) := by
    have h := ((measurePreserving_neg_onShellMeasure m).integrable_comp_emb negFin3_measEmb).mpr hg_int_shell
    exact h.congr (ae_of_all _ fun _ => rfl)
  suffices hsub : freeScalarW2 hm (conjFn f) g - freeScalarW2 hm (conjFn g) f = 0 from sub_eq_zero.mp hsub
  have h1 : freeScalarW2 hm (conjFn f) g - freeScalarW2 hm (conjFn g) f =
      ∫ q : Fin 3 → ℝ, (star (fourierOnShell hm (conjFn f) q) * fourierOnShell hm g q -
        star (fourierOnShell hm (conjFn g) (-q)) * fourierOnShell hm f (-q)) * ((2 * omegaMass m q : ℝ) : ℂ)⁻¹ := by
    rw [hneg, freeScalarW2, ← integral_sub hf_int_shell hg_int_neg, integral_onShellMeasure_eq hm]
  have hK_int : Integrable (kgCommKernel m f g) (volume.prod volume) := integrable_kgSinc_kernel hm hfg
  rw [h1, integral_congr_ae (ae_of_all _ fun q => freeScalarW2_comm_pointwise_eq hm hfg hf_int hg_int q)]
  change ∫ q : Fin 3 → ℝ, ∫ t : ℝ × ℝ, kgCommKernel m f g (t, q) = 0
  rw [(integral_integral_swap (f := fun t q => kgCommKernel m f g (t, q)) hK_int).symm]
  exact integral_eq_zero_of_ae (hK_int.prod_right_ae.mono fun t hKt => kgKernel_row_eq_zero hfg t hKt)

/-- **Poincaré-Covariant Spacelike Microcausality:** if `poincareAct4D g⁻¹ f` and `poincareAct4D g⁻¹ h`
are separated across a spacelike slab, then `W₂(conjFn f, h) = W₂(conjFn h, f)`. -/
theorem freeScalarW2_spacelike_comm_zero_poincare {m : ℝ} (hm : 0 < m) (g : PoincareCover)
    {f h : (Fin 4 → ℝ) → ℂ} (hfh : SpacelikeSlabData (poincareAct4D g⁻¹ f) (poincareAct4D g⁻¹ h))
    (hf_int : Integrable (fun q => star (fourierOnShell hm (conjFn (poincareAct4D g⁻¹ f)) q) *
      fourierOnShell hm (poincareAct4D g⁻¹ h) q) (onShellMeasure m))
    (hh_int : Integrable (fun q => star (fourierOnShell hm (conjFn (poincareAct4D g⁻¹ h)) q) *
      fourierOnShell hm (poincareAct4D g⁻¹ f) q) (onShellMeasure m)) :
    freeScalarW2 hm (conjFn f) h = freeScalarW2 hm (conjFn h) f := by
  have hconj : ∀ φ : (Fin 4 → ℝ) → ℂ, poincareAct4D g⁻¹ (conjFn φ) = conjFn (poincareAct4D g⁻¹ φ) := fun _ => rfl
  rw [← freeScalarW2_poincare_invariant hm g⁻¹ (conjFn f) h, ← freeScalarW2_poincare_invariant hm g⁻¹ (conjFn h) f, hconj, hconj]
  exact freeScalarW2_spacelike_comm_zero hm hfh hf_int hh_int

/-! ### Section 2: Constructive Bosonic Fock Space & Free Massive Klein–Gordon Field -/

/-- Bosonic symmetric Fock domain `⨁_n Symⁿ L²(H_m⁺, d³p / (2 ω_m(p)))` and operators. -/
abbrev BosonicFockDom (m : ℝ) := FockDom (onShellMeasure m) true
abbrev bosonVac (m : ℝ) : BosonicFockDom m := fockVac (onShellMeasure m) true
abbrev bosonCreate (m : ℝ) (ψ : Lp ℂ 2 (onShellMeasure m)) : BosonicFockDom m →ₗ[ℂ] BosonicFockDom m := createOp (onShellMeasure m) true ψ
abbrev bosonAnnihil (m : ℝ) (ψ : Lp ℂ 2 (onShellMeasure m)) : BosonicFockDom m →ₗ[ℂ] BosonicFockDom m := annihilOp (onShellMeasure m) true ψ

/-- **Exact Bosonic CCR:** `[a(ψ), a†(χ)] = ⟪ψ, χ⟫_ℂ · id` on `BosonicFockDom m`. -/
theorem boson_ccr (m : ℝ) (ψ χ : Lp ℂ 2 (onShellMeasure m)) (Φ : BosonicFockDom m) :
    bosonAnnihil m ψ (bosonCreate m χ Φ) - bosonCreate m χ (bosonAnnihil m ψ Φ) = ⟪ψ, χ⟫_ℂ • Φ := by
  simpa [statSign] using annihilOp_createOp_relation (onShellMeasure m) true ψ χ Φ

lemma fockInner_annihilOp_left {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (isBoson : Bool) (ψ : Lp ℂ 2 μ) (Φ Ψ : FockDom μ isBoson) :
    fockInner μ (annihilOp μ isBoson ψ Φ) Ψ = fockInner μ Φ (createOp μ isBoson ψ Ψ) := by
  rw [← fockInner_conj_symm μ Ψ, ← fockInner_createOp_left, fockInner_conj_symm]

/-- Test function whose on-shell Fourier transforms `f̂|_{H_m⁺}` and `(f*)̂|_{H_m⁺}` lie in `L²(H_m⁺)`. -/
structure TestFn4D {m : ℝ} (hm : 0 < m) where
  fn : (Fin 4 → ℝ) → ℂ
  mem_pos : MemLp (fourierOnShell hm fn) 2 (onShellMeasure m)
  mem_neg : MemLp (fourierOnShell hm (conjFn fn)) 2 (onShellMeasure m)

def conjTestFn {m : ℝ} (hm : 0 < m) (f : TestFn4D hm) : TestFn4D hm := ⟨conjFn f.fn, f.mem_neg, by simpa [conjFn_conjFn] using f.mem_pos⟩
def gaussianTestFn4D {m : ℝ} (hm : 0 < m) : TestFn4D hm :=
  ⟨gaussianTest4D, memLp_fourierOnShell_gaussian hm, by
    have hreal : conjFn gaussianTest4D = gaussianTest4D := funext fun x => by
      simp only [conjFn, gaussianTest4D, Complex.star_def, Complex.conj_ofReal]
    rw [hreal]; exact memLp_fourierOnShell_gaussian hm⟩
def posShellLp {m : ℝ} (hm : 0 < m) (f : TestFn4D hm) : Lp ℂ 2 (onShellMeasure m) := f.mem_pos.toLp _
def negShellLp {m : ℝ} (hm : 0 < m) (f : TestFn4D hm) : Lp ℂ 2 (onShellMeasure m) := f.mem_neg.toLp _

lemma inner_shellLp_eq_freeScalarW2 {m : ℝ} (hm : 0 < m) {u v : (Fin 4 → ℝ) → ℂ}
    (hu : MemLp (fourierOnShell hm u) 2 (onShellMeasure m)) (hv : MemLp (fourierOnShell hm v) 2 (onShellMeasure m)) :
    ⟪hu.toLp _, hv.toLp _⟫_ℂ = freeScalarW2 hm u v := by
  rw [L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with q h1 h2; rw [h1, h2]; simp [RCLike.inner_apply, mul_comm]

/-- **Constructive 4D Free Massive Klein–Gordon Field:** `φ(f) = a((f*)̂|_{H_m⁺}) + a†(f̂|_{H_m⁺})`. -/
def freeScalarField {m : ℝ} (hm : 0 < m) (f : TestFn4D hm) : BosonicFockDom m →ₗ[ℂ] BosonicFockDom m :=
  bosonAnnihil m (negShellLp hm f) + bosonCreate m (posShellLp hm f)

/-- **Exact Hermitian Adjointness:** `⟪φ(f) Φ, Ψ⟫ = ⟪Φ, φ(f*) Ψ⟫` on `BosonicFockDom m`. -/
theorem freeScalarField_adjoint {m : ℝ} (hm : 0 < m) (f : TestFn4D hm) (Φ Ψ : BosonicFockDom m) :
    fockInner (onShellMeasure m) (freeScalarField hm f Φ) Ψ =
      fockInner (onShellMeasure m) Φ (freeScalarField hm (conjTestFn hm f) Ψ) := by
  have hneg : negShellLp hm (conjTestFn hm f) = posShellLp hm f := Lp.ext <|
    (conjTestFn hm f).mem_neg.coeFn_toLp.trans (by simp [conjTestFn, conjFn_conjFn]; exact f.mem_pos.coeFn_toLp.symm)
  simp only [freeScalarField, LinearMap.add_apply, fockInner_add_left, fockInner_add_right, hneg, show posShellLp hm (conjTestFn hm f) = negShellLp hm f from rfl]
  rw [fockInner_annihilOp_left, fockInner_createOp_left, add_comm]

/-- **Exact Vacuum 2-Point Function:** `⟪Ω, φ(f) φ(g) Ω⟫ = W₂(f*, g)` and `⟪φ(f) Ω, φ(g) Ω⟫ = W₂(f, g)`. -/
theorem freeScalarField_w2_vac {m : ℝ} (hm : 0 < m) (f g : TestFn4D hm) :
    fockInner (onShellMeasure m) (bosonVac m) (freeScalarField hm f (freeScalarField hm g (bosonVac m))) =
      freeScalarW2 hm (conjFn f.fn) g.fn := by
  simp only [freeScalarField, LinearMap.add_apply, annihilOp_vac, zero_add, fockInner_add_right]
  have h2 : fockInner (onShellMeasure m) (bosonVac m) (bosonCreate m (posShellLp hm f) (bosonCreate m (posShellLp hm g) (bosonVac m))) = 0 := by
    rw [← fockInner_annihilOp_left, annihilOp_vac, fockInner_zero_left]
  rw [h2, add_zero, fockInner_vac_annihil_create, negShellLp, posShellLp, inner_shellLp_eq_freeScalarW2]

theorem freeScalarField_w2_sesq {m : ℝ} (hm : 0 < m) (f g : TestFn4D hm) :
    fockInner (onShellMeasure m) (freeScalarField hm f (bosonVac m)) (freeScalarField hm g (bosonVac m)) =
      freeScalarW2 hm f.fn g.fn := by
  simp only [freeScalarField, LinearMap.add_apply, annihilOp_vac, zero_add, fockInner_create_vac_create_vac, posShellLp, inner_shellLp_eq_freeScalarW2]

/-- **Exact Fock-Domain Commutator:** `[φ(f), φ(g)] Φ = (W₂(f*, g) - W₂(g*, f)) • Φ`. -/
theorem freeScalarField_comm {m : ℝ} (hm : 0 < m) (f g : TestFn4D hm) (Φ : BosonicFockDom m) :
    freeScalarField hm f (freeScalarField hm g Φ) - freeScalarField hm g (freeScalarField hm f Φ) =
      (freeScalarW2 hm (conjFn f.fn) g.fn - freeScalarW2 hm (conjFn g.fn) f.fn) • Φ := by
  have hccr1 := boson_ccr m (negShellLp hm f) (posShellLp hm g) Φ
  have hccr2 := boson_ccr m (negShellLp hm g) (posShellLp hm f) Φ
  have haa : bosonAnnihil m (negShellLp hm f) (bosonAnnihil m (negShellLp hm g) Φ) = bosonAnnihil m (negShellLp hm g) (bosonAnnihil m (negShellLp hm f) Φ) := by
    simpa [statSign] using annihilOp_annihilOp_relation (onShellMeasure m) true (negShellLp hm f) (negShellLp hm g) Φ
  have hcc : bosonCreate m (posShellLp hm f) (bosonCreate m (posShellLp hm g) Φ) = bosonCreate m (posShellLp hm g) (bosonCreate m (posShellLp hm f) Φ) := by
    simpa [statSign] using createOp_createOp_relation (onShellMeasure m) true (posShellLp hm f) (posShellLp hm g) Φ
  have hw1 : ⟪negShellLp hm f, posShellLp hm g⟫_ℂ = freeScalarW2 hm (conjFn f.fn) g.fn := inner_shellLp_eq_freeScalarW2 hm _ _
  have hw2 : ⟪negShellLp hm g, posShellLp hm f⟫_ℂ = freeScalarW2 hm (conjFn g.fn) f.fn := inner_shellLp_eq_freeScalarW2 hm _ _
  simp only [freeScalarField, LinearMap.add_apply, map_add, hw1, hw2] at hccr1 hccr2 ⊢; rw [sub_smul, ← hccr1, ← hccr2, haa, hcc]; abel

/-- **Exact Operator Microcausality on Full Bosonic Fock Domain:** `[φ(f), φ(g)] = 0` for spacelike-separated `f, g`. -/
theorem freeScalarField_spacelike_comm_zero {m : ℝ} (hm : 0 < m) {f g : TestFn4D hm}
    (hfg : SpacelikeSlabData f.fn g.fn) (Φ : BosonicFockDom m) :
    freeScalarField hm f (freeScalarField hm g Φ) - freeScalarField hm g (freeScalarField hm f Φ) = 0 := by
  rw [freeScalarField_comm, freeScalarW2_spacelike_comm_zero hm hfg (f.mem_neg.star.integrable_mul g.mem_pos)
    (g.mem_neg.star.integrable_mul f.mem_pos), sub_self, zero_smul ℂ Φ]

end
end EverythingIsALie.Spacetime.WightmanTube