/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.FreeScalarReehSchliederWitness4D
import SymmetryPhysics.Spacetime.Wightman.ReehSchlieder4D
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv

/-!
# Base Layer for All-`n` 4D Free Massive Scalar Difference-Variable Fourier–Laplace Witness

Provides the measure-theoretic and bosonic Fock-space infrastructure used by
`FreeScalarNPointReehSchlieder4D`:

1. **Cone-Supported Fourier–Laplace Linear Space (`HasConeFL`):** Closure under `0`, scalar
   multiplication, finite sums (via Radon–Nikodym densities on sums of finite measures), and
   complex `L¹` integrals with phase maps landing in `ClosedForwardConeConfig n`.
2. **Exact All-`n` Bosonic Fock Wick Expansion (`freeScalarDomainOp_foldr_wick_expansion`):**
   Expands `φ(f_0^{a_0}) ⋯ φ(f_{n-1}^{a_{n-1}}) Ω` on `BosonicFockDom m` into normal-ordered
   creation products weighted by time-ordered (`j < k`) 2-point contractions.
3. **Exact Sector Inner Product & Gap-Variable Telescoping (`inner_sector_createSectorProd`,
   `prefixSumConfig_shiftGap`, `prefixSumConfig_sub`):** Computes `⟪g, a†(w_0) ⋯ a†(w_{r-1}) Ω⟫_ℂ`
   for any `r`-particle sector state `g` and expresses spacetime shifts in terms of `shiftGapConfig`.
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix ENNReal InnerProductSpace

noncomputable section

/-! ### Section 1: Cone-Supported Fourier–Laplace Linear Algebra -/

def flKernel {n : ℕ} (p ξ : Fin n → Momentum) : ℂ :=
  Complex.exp (I * ∑ k : Fin n, minkowskiBilinC (ofRealVec (p k)) (ofRealConfig ξ k))

lemma minkowskiBilinC_ofReal_eq (p q : Momentum) :
    minkowskiBilinC (ofRealVec p) (ofRealVec q) = (minkDot p q : ℂ) := by
  simp [minkowskiBilinC, ofRealVec, minkDot]

lemma flKernel_eq_exp_minkDot {n : ℕ} (p ξ : Fin n → Momentum) :
    flKernel p ξ = Complex.exp (I * ((∑ k : Fin n, minkDot (p k) (ξ k) : ℝ) : ℂ)) := by
  unfold flKernel; congr 2; push_cast
  exact Finset.sum_congr rfl fun k _ => minkowskiBilinC_ofReal_eq (p k) (ξ k)

lemma norm_flKernel {n : ℕ} (p ξ : Fin n → Momentum) : ‖flKernel p ξ‖ = 1 := by
  rw [flKernel_eq_exp_minkDot, mul_comm I, Complex.norm_exp_ofReal_mul_I]

lemma continuous_flKernel {n : ℕ} (ξ : Fin n → Momentum) :
    Continuous fun p : Fin n → Momentum => flKernel p ξ := by
  have hsum : Continuous fun p : Fin n → Momentum => ∑ k : Fin n, minkDot (p k) (ξ k) :=
    continuous_finsetSum _ fun k _ => by
      have hp (μ : Fin 4) : Continuous fun p : Fin n → Momentum => p k μ :=
        (continuous_apply μ).comp (continuous_apply k)
      unfold minkDot
      exact (((hp 0).mul continuous_const).sub ((hp 1).mul continuous_const)).sub
        ((hp 2).mul continuous_const) |>.sub ((hp 3).mul continuous_const)
  exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hsum))).congr
    fun p => (flKernel_eq_exp_minkDot p ξ).symm

/-- Predicate asserting that `Φ : (Fin n → Momentum) → ℂ` is represented by a finite Borel
measure `μ` supported on `ClosedForwardConeConfig n` with an `L¹(μ)` density `g`. -/
def HasConeFL (n : ℕ) (Φ : (Fin n → Momentum) → ℂ) : Prop :=
  ∃ (μ : Measure (Fin n → Momentum)) (g : (Fin n → Momentum) → ℂ),
    IsFiniteMeasure μ ∧ μ (ClosedForwardConeConfig n)ᶜ = 0 ∧ Integrable g μ ∧
    ∀ ξ : Fin n → Momentum, Φ ξ = fourierLaplace n μ g (ofRealConfig ξ)

lemma hasConeFL_zero (n : ℕ) : HasConeFL n (fun _ => 0) :=
  ⟨0, fun _ => 0, inferInstance, by simp, integrable_zero_measure, fun _ => by simp [fourierLaplace]⟩

lemma hasConeFL_smul {n : ℕ} (c : ℂ) {Φ : (Fin n → Momentum) → ℂ} (h : HasConeFL n Φ) :
    HasConeFL n (fun ξ => c * Φ ξ) := by
  rcases h with ⟨μ, g, hfin, hsupp, hg, hrep⟩
  refine ⟨μ, fun p => c * g p, hfin, hsupp, hg.const_mul c, fun ξ => ?_⟩
  dsimp only; rw [hrep ξ, fourierLaplace, fourierLaplace, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun p => by ring)

private lemma integrable_mul_flKernel {n : ℕ} {μ : Measure (Fin n → Momentum)}
    {g : (Fin n → Momentum) → ℂ} (hg : Integrable g μ) (ξ : Fin n → Momentum) :
    Integrable (fun p => g p * flKernel p ξ) μ :=
  hg.norm.mono' (hg.aestronglyMeasurable.mul (continuous_flKernel ξ).aestronglyMeasurable)
    (ae_of_all _ fun p => by rw [norm_mul, norm_flKernel, mul_one])

private lemma integrable_rnDeriv_mul {α : Type*} [MeasurableSpace α]
    {μ σ : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure σ] (hle : μ ≤ σ)
    {g : α → ℂ} (hg : Integrable g μ) :
    Integrable (fun p => ((μ.rnDeriv σ p).toReal : ℂ) * g p) σ := by
  have hac : μ ≪ σ := Measure.absolutelyContinuous_of_le hle
  have hwd : σ.withDensity (fun p => ((μ.rnDeriv σ p).toNNReal : ℝ≥0∞)) = μ := by
    calc σ.withDensity (fun p => ((μ.rnDeriv σ p).toNNReal : ℝ≥0∞))
        = σ.withDensity (μ.rnDeriv σ) := withDensity_congr_ae
            ((Measure.rnDeriv_lt_top μ σ).mono fun p hp => ENNReal.coe_toNNReal hp.ne)
      _ = μ := Measure.withDensity_rnDeriv_eq μ σ hac
  have hmeas : Measurable fun p => (μ.rnDeriv σ p).toNNReal := (Measure.measurable_rnDeriv μ σ).ennreal_toNNReal
  have h := (integrable_withDensity_iff_integrable_smul hmeas).mp (hwd.symm ▸ hg)
  exact h.congr (ae_of_all _ fun p => by change (((μ.rnDeriv σ p).toNNReal : ℝ) • g p) = _; exact Complex.real_smul)

lemma hasConeFL_add {n : ℕ} {Φ₁ Φ₂ : (Fin n → Momentum) → ℂ}
    (h₁ : HasConeFL n Φ₁) (h₂ : HasConeFL n Φ₂) :
    HasConeFL n (fun ξ => Φ₁ ξ + Φ₂ ξ) := by
  rcases h₁ with ⟨μ₁, g₁, hfin₁, hsupp₁, hg₁, hrep₁⟩
  rcases h₂ with ⟨μ₂, g₂, hfin₂, hsupp₂, hg₂, hrep₂⟩
  let σ : Measure (Fin n → Momentum) := μ₁ + μ₂
  have hfinσ : IsFiniteMeasure σ := inferInstance
  have hsuppσ : σ (ClosedForwardConeConfig n)ᶜ = 0 := by simp [σ, hsupp₁, hsupp₂]
  have hle₁ : μ₁ ≤ σ := Measure.le_add_right le_rfl
  have hle₂ : μ₂ ≤ σ := Measure.le_add_left le_rfl
  have hwd₁ : σ.withDensity (μ₁.rnDeriv σ) = μ₁ :=
    Measure.withDensity_rnDeriv_eq μ₁ σ (Measure.absolutelyContinuous_of_le hle₁)
  have hwd₂ : σ.withDensity (μ₂.rnDeriv σ) = μ₂ :=
    Measure.withDensity_rnDeriv_eq μ₂ σ (Measure.absolutelyContinuous_of_le hle₂)
  have hr₁_int := integrable_rnDeriv_mul hle₁ hg₁
  have hr₂_int := integrable_rnDeriv_mul hle₂ hg₂
  refine ⟨σ, fun p => ((μ₁.rnDeriv σ p).toReal : ℂ) * g₁ p + ((μ₂.rnDeriv σ p).toReal : ℂ) * g₂ p,
    hfinσ, hsuppσ, hr₁_int.add hr₂_int, fun ξ => ?_⟩
  dsimp only; rw [hrep₁ ξ, hrep₂ ξ]; unfold fourierLaplace
  have hi₁ : ∫ p, g₁ p * flKernel p ξ ∂μ₁ =
      ∫ p, ((μ₁.rnDeriv σ p).toReal : ℂ) * g₁ p * flKernel p ξ ∂σ := by
    conv_lhs => rw [← hwd₁]
    rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv μ₁ σ) (Measure.rnDeriv_lt_top μ₁ σ)]
    exact integral_congr_ae (ae_of_all _ fun p => by dsimp only; rw [Complex.real_smul, mul_assoc])
  have hi₂ : ∫ p, g₂ p * flKernel p ξ ∂μ₂ =
      ∫ p, ((μ₂.rnDeriv σ p).toReal : ℂ) * g₂ p * flKernel p ξ ∂σ := by
    conv_lhs => rw [← hwd₂]
    rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv μ₂ σ) (Measure.rnDeriv_lt_top μ₂ σ)]
    exact integral_congr_ae (ae_of_all _ fun p => by dsimp only; rw [Complex.real_smul, mul_assoc])
  change ∫ p, g₁ p * flKernel p ξ ∂μ₁ + ∫ p, g₂ p * flKernel p ξ ∂μ₂ =
    ∫ p, (((μ₁.rnDeriv σ p).toReal : ℂ) * g₁ p + ((μ₂.rnDeriv σ p).toReal : ℂ) * g₂ p) * flKernel p ξ ∂σ
  rw [hi₁, hi₂, ← integral_add (integrable_mul_flKernel hr₁_int ξ) (integrable_mul_flKernel hr₂_int ξ)]
  exact integral_congr_ae (ae_of_all _ fun p => by ring)

lemma hasConeFL_list_sum {n : ℕ} {ι : Type*} (l : List ι)
    (Φ : ι → (Fin n → Momentum) → ℂ) (h : ∀ x ∈ l, HasConeFL n (Φ x)) :
    HasConeFL n (fun ξ => (l.map fun x => Φ x ξ).sum) := by
  induction l with
  | nil => simpa using hasConeFL_zero n
  | cons x xs ih =>
    simpa only [List.map_cons, List.sum_cons] using
      hasConeFL_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem x hy))

private lemma hasConeFL_of_nonneg_integral {α : Type*} [MeasurableSpace α] {n : ℕ}
    (ν : Measure α) (G : α → ℝ) (P : α → (Fin n → Momentum))
    (hG_nn : ∀ x, 0 ≤ G x) (hG_int : Integrable G ν)
    (hP_meas : Measurable P) (hP_cone : ∀ x, P x ∈ ClosedForwardConeConfig n) :
    HasConeFL n (fun ξ => ∫ x, (G x : ℂ) * flKernel (P x) ξ ∂ν) := by
  let νG : Measure α := ν.withDensity (fun x => ENNReal.ofReal (G x))
  have hfin_νG : IsFiniteMeasure νG := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hG_int (ae_of_all _ hG_nn)]
    exact ENNReal.ofReal_lt_top⟩
  let μ : Measure (Fin n → Momentum) := Measure.map P νG
  have hfin_μ : IsFiniteMeasure μ := Measure.isFiniteMeasure_map νG P
  have hsupp : μ (ClosedForwardConeConfig n)ᶜ = 0 := by
    rw [Measure.map_apply hP_meas (closedForwardConeConfig_measurable n).compl,
      show P ⁻¹' (ClosedForwardConeConfig n)ᶜ = ∅ from
        Set.eq_empty_iff_forall_notMem.mpr fun x hx => hx (hP_cone x), measure_empty]
  refine ⟨μ, fun _ => 1, hfin_μ, hsupp, integrable_const 1, fun ξ => ?_⟩
  unfold fourierLaplace
  change ∫ x, (G x : ℂ) * flKernel (P x) ξ ∂ν = ∫ p, (1 : ℂ) * flKernel p ξ ∂μ
  simp_rw [one_mul]
  rw [integral_map hP_meas.aemeasurable (continuous_flKernel ξ).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ hG_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun x => by
    dsimp only; rw [ENNReal.toReal_ofReal (hG_nn x), Complex.real_smul])

lemma hasConeFL_of_complex_integral {α : Type*} [MeasurableSpace α] {n : ℕ}
    (ν : Measure α) (G : α → ℂ) (P : α → (Fin n → Momentum))
    (hG_int : Integrable G ν) (hP_meas : Measurable P)
    (hP_cone : ∀ x, P x ∈ ClosedForwardConeConfig n) :
    HasConeFL n (fun ξ => ∫ x, G x * flKernel (P x) ξ ∂ν) := by
  let G₁ : α → ℝ := fun x => max (G x).re 0
  let G₂ : α → ℝ := fun x => max (-(G x).re) 0
  let G₃ : α → ℝ := fun x => max (G x).im 0
  let G₄ : α → ℝ := fun x => max (-(G x).im) 0
  have h1 : Integrable G₁ ν := hG_int.re.sup (integrable_zero α ℝ ν)
  have h2 : Integrable G₂ ν := hG_int.re.neg.sup (integrable_zero α ℝ ν)
  have h3 : Integrable G₃ ν := hG_int.im.sup (integrable_zero α ℝ ν)
  have h4 : Integrable G₄ ν := hG_int.im.neg.sup (integrable_zero α ℝ ν)
  have hc (H : α → ℝ) (hH : Integrable H ν) (ξ : Fin n → Momentum) :
      Integrable (fun x => (H x : ℂ) * flKernel (P x) ξ) ν :=
    (Complex.ofRealCLM.integrable_comp hH).norm.mono'
      ((Complex.ofRealCLM.integrable_comp hH).aestronglyMeasurable.mul
        ((continuous_flKernel ξ).comp_aestronglyMeasurable hP_meas.aestronglyMeasurable))
      (ae_of_all _ fun x => by rw [norm_mul, norm_flKernel, mul_one]; exact le_rfl)
  have hcomb : HasConeFL n (fun ξ =>
      (∫ x, (G₁ x : ℂ) * flKernel (P x) ξ ∂ν) +
      (-1 : ℂ) * (∫ x, (G₂ x : ℂ) * flKernel (P x) ξ ∂ν) +
      I * (∫ x, (G₃ x : ℂ) * flKernel (P x) ξ ∂ν) +
      (-I) * (∫ x, (G₄ x : ℂ) * flKernel (P x) ξ ∂ν)) :=
    hasConeFL_add
      (hasConeFL_add
        (hasConeFL_add
          (hasConeFL_of_nonneg_integral ν G₁ P (fun _ => le_max_right _ _) h1 hP_meas hP_cone)
          (hasConeFL_smul (-1) (hasConeFL_of_nonneg_integral ν G₂ P (fun _ => le_max_right _ _) h2 hP_meas hP_cone)))
        (hasConeFL_smul I (hasConeFL_of_nonneg_integral ν G₃ P (fun _ => le_max_right _ _) h3 hP_meas hP_cone)))
      (hasConeFL_smul (-I) (hasConeFL_of_nonneg_integral ν G₄ P (fun _ => le_max_right _ _) h4 hP_meas hP_cone))
  rcases hcomb with ⟨μ, g, hfin, hsupp, hg, hrep⟩
  refine ⟨μ, g, hfin, hsupp, hg, fun ξ => ?_⟩
  rw [← hrep ξ]; dsimp only
  have hi12 : Integrable (fun x => (G₁ x : ℂ) * flKernel (P x) ξ + (-1 : ℂ) * ((G₂ x : ℂ) * flKernel (P x) ξ)) ν :=
    (hc G₁ h1 ξ).add ((hc G₂ h2 ξ).const_mul (-1))
  have hi123 : Integrable (fun x =>
      ((G₁ x : ℂ) * flKernel (P x) ξ + (-1 : ℂ) * ((G₂ x : ℂ) * flKernel (P x) ξ)) +
        I * ((G₃ x : ℂ) * flKernel (P x) ξ)) ν :=
    hi12.add ((hc G₃ h3 ξ).const_mul I)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hc G₁ h1 ξ) ((hc G₂ h2 ξ).const_mul (-1)),
    ← integral_add hi12 ((hc G₃ h3 ξ).const_mul I),
    ← integral_add hi123 ((hc G₄ h4 ξ).const_mul (-I))]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hdecomp : G x = (G₁ x : ℂ) + (-1 : ℂ) * (G₂ x : ℂ) + I * (G₃ x : ℂ) + (-I) * (G₄ x : ℂ) := by
    apply Complex.ext
    · simp only [G₁, G₂, G₃, G₄, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im, Complex.I_re, Complex.I_im]
      rcases le_total 0 (G x).re with h | h <;> simp [h]
    · simp only [G₁, G₂, G₃, G₄, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im, Complex.I_re, Complex.I_im]
      rcases le_total 0 (G x).im with h | h <;> simp [h]
  dsimp only; conv_lhs => rw [hdecomp]
  ring

/-! ### Section 2: Exact All-`n` Bosonic Fock Wick Expansion -/

abbrev OrderedPair (n : ℕ) := { p : Fin n × Fin n // p.1.1 < p.2.1 }

private def wickLiftPair {n : ℕ} (p : OrderedPair n) : OrderedPair (n + 1) :=
  ⟨(p.1.1.succ, p.1.2.succ), Nat.succ_lt_succ p.2⟩

private def contractCreats {n : ℕ} (pairs : List (OrderedPair (n + 1))) :
    List (Fin n) → List (List (OrderedPair (n + 1)) × List (Fin (n + 1)))
  | [] => []
  | k :: ks =>
    (⟨(0, k.succ), Nat.succ_pos k.1⟩ :: pairs, ks.map Fin.succ) ::
      (contractCreats pairs ks).map fun t => (t.1, k.succ :: t.2)

private def wickStep {n : ℕ} (t : List (OrderedPair n) × List (Fin n)) :
    List (List (OrderedPair (n + 1)) × List (Fin (n + 1))) :=
  let pairs' := t.1.map wickLiftPair
  (pairs', 0 :: t.2.map Fin.succ) :: contractCreats pairs' t.2

/-- Purely combinatorial normal-ordered Wick expansion terms for an `n`-fold field product. -/
def wickTerms : (n : ℕ) → List (List (OrderedPair n) × List (Fin n))
  | 0 => [([], [])]
  | n + 1 => (wickTerms n).flatMap wickStep

def createList (m : ℝ) : List (Lp ℂ 2 (onShellMeasure m)) → BosonicFockDom m
  | [] => bosonVac m
  | w :: ws => bosonCreate m w (createList m ws)

def shiftedPos {m : ℝ} (hm : 0 < m) (a : Momentum) (f : TestFn4D) : Lp ℂ 2 (onShellMeasure m) :=
  scalarOneParticleUnitary hm (poincareTrans a) (posShellLp hm (schwartzToFreeTestFn hm f))

def shiftedNeg {m : ℝ} (hm : 0 < m) (a : Momentum) (f : TestFn4D) : Lp ℂ 2 (onShellMeasure m) :=
  scalarOneParticleUnitary hm (poincareTrans a) (negShellLp hm (schwartzToFreeTestFn hm f))

def wickTermEval {m : ℝ} (hm : 0 < m) {n : ℕ} (f : Fin n → TestFn4D) (a : Fin n → Momentum)
    (t : List (OrderedPair n) × List (Fin n)) : BosonicFockDom m :=
  (t.1.map fun p => ⟪shiftedNeg hm (a p.1.1) (f p.1.1), shiftedPos hm (a p.1.2) (f p.1.2)⟫_ℂ).prod •
    createList m (t.2.map fun i => shiftedPos hm (a i) (f i))

private lemma wickTermEval_cons_creat {m : ℝ} (hm : 0 < m) {n : ℕ}
    (f : Fin n → TestFn4D) (a : Fin n → Momentum)
    (pairs : List (OrderedPair n)) (i : Fin n) (creats : List (Fin n)) :
    wickTermEval hm f a (pairs, i :: creats) =
      bosonCreate m (shiftedPos hm (a i) (f i)) (wickTermEval hm f a (pairs, creats)) := by
  simp [wickTermEval, createList, map_smul]

private lemma contractCreats_sum {m : ℝ} (hm : 0 < m) {n : ℕ}
    (f : Fin (n + 1) → TestFn4D) (a : Fin (n + 1) → Momentum)
    (pairs : List (OrderedPair (n + 1))) (ks : List (Fin n)) :
    ((contractCreats pairs ks).map (wickTermEval hm f a)).sum =
      bosonAnnihil m (shiftedNeg hm (a 0) (f 0))
        (wickTermEval hm f a (pairs, ks.map Fin.succ)) := by
  induction ks with
  | nil => simp [contractCreats, wickTermEval, createList, annihilOp_vac]
  | cons k ks ih =>
    simp only [contractCreats, List.map_cons, List.sum_cons, List.map_map]
    have hmap : (List.map (wickTermEval hm f a ∘ fun t => (t.1, k.succ :: t.2)) (contractCreats pairs ks)).sum =
        bosonCreate m (shiftedPos hm (a k.succ) (f k.succ))
          ((contractCreats pairs ks).map (wickTermEval hm f a)).sum := by
      have hlin : ∀ l : List (List (OrderedPair (n + 1)) × List (Fin (n + 1))),
          (l.map fun t => wickTermEval hm f a (t.1, k.succ :: t.2)).sum =
            bosonCreate m (shiftedPos hm (a k.succ) (f k.succ)) (l.map (wickTermEval hm f a)).sum := fun l => by
        induction l with
        | nil => simp
        | cons x xs ihx =>
          rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, map_add,
            wickTermEval_cons_creat, ihx]
      exact hlin (contractCreats pairs ks)
    rw [hmap, ih]
    have hccr := boson_ccr m (shiftedNeg hm (a 0) (f 0)) (shiftedPos hm (a k.succ) (f k.succ))
      (wickTermEval hm f a (pairs, ks.map Fin.succ))
    have hfirst : wickTermEval hm f a (⟨(0, k.succ), Nat.succ_pos k.1⟩ :: pairs, ks.map Fin.succ) =
        ⟪shiftedNeg hm (a 0) (f 0), shiftedPos hm (a k.succ) (f k.succ)⟫_ℂ •
          wickTermEval hm f a (pairs, ks.map Fin.succ) := by
      simp [wickTermEval, smul_smul]
    rw [hfirst, wickTermEval_cons_creat, add_comm]
    exact (eq_add_of_sub_eq' hccr).symm

private lemma wickStep_sum {m : ℝ} (hm : 0 < m) {n : ℕ}
    (f : Fin (n + 1) → TestFn4D) (a : Fin (n + 1) → Momentum)
    (t : List (OrderedPair n) × List (Fin n)) :
    ((wickStep t).map (wickTermEval hm f a)).sum =
      freeScalarField hm (schwartzToFreeTestFn hm (poincareTestAct (poincareTrans (a 0)) (f 0)))
        (wickTermEval hm (fun k => f k.succ) (fun k => a k.succ) t) := by
  have hlift : wickTermEval hm f a (t.1.map wickLiftPair, t.2.map Fin.succ) =
      wickTermEval hm (fun k => f k.succ) (fun k => a k.succ) t := by
    simp [wickTermEval, wickLiftPair, List.map_map, Function.comp_def]
  simp only [wickStep, List.map_cons, List.sum_cons, wickTermEval_cons_creat, contractCreats_sum, hlift]
  simp only [freeScalarField, LinearMap.add_apply,
    ← scalarOneParticleUnitary_posShellLp hm (poincareTrans (a 0)) (f 0),
    ← scalarOneParticleUnitary_negShellLp hm (poincareTrans (a 0)) (f 0),
    shiftedPos, shiftedNeg, add_comm]

lemma linearMap_list_sum {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (T : V →ₗ[ℂ] W) (l : List V) :
    T l.sum = (l.map T).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]

lemma fockDomEquiv_symm_vac_base (m : ℝ) :
    (fockDomEquiv m).symm ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ = bosonVac m := by
  have h := congr_arg Subtype.val
    ((fockDomEquiv m).apply_symm_apply ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩)
  rw [fockDomEquiv_coe] at h
  exact fockDomEmbed_injective m h

private lemma fockDomEquiv_symm_domainOp {m : ℝ} (hm : 0 < m) (g : TestFn4D) (u : bosonicFockDomain m) :
    (fockDomEquiv m).symm (freeScalarDomainOp hm g u) =
      freeScalarField hm (schwartzToFreeTestFn hm g) ((fockDomEquiv m).symm u) :=
  (fockDomEquiv m).symm_apply_apply _

lemma fockDomEquiv_symm_foldr {m : ℝ} (hm : 0 < m) (l : List TestFn4D) :
    (fockDomEquiv m).symm
      (l.foldr (fun g u => freeScalarDomainOp hm g u) ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩) =
    l.foldr (fun g Φ => freeScalarField hm (schwartzToFreeTestFn hm g) Φ) (bosonVac m) := by
  induction l with
  | nil => exact fockDomEquiv_symm_vac_base m
  | cons g gs ih =>
    change (fockDomEquiv m).symm (freeScalarDomainOp hm g _) = freeScalarField hm (schwartzToFreeTestFn hm g) _
    rw [fockDomEquiv_symm_domainOp, ih]

/-- **Exact All-`n` Bosonic Fock Wick Expansion:**
Expands any `n`-fold shifted `freeScalarDomainOp` product on `bosonicFockVac m` into the finite
combinatorial sum of normal-ordered creation products weighted by time-ordered (`j < k`)
2-point contractions. -/
theorem freeScalarDomainOp_foldr_wick_expansion {m : ℝ} (hm : 0 < m) :
    ∀ (n : ℕ) (f : Fin n → TestFn4D) (a : Fin n → Momentum),
      (fockDomEquiv m).symm
        ((List.ofFn fun k : Fin n => poincareTestAct (poincareTrans (a k)) (f k)).foldr
          (fun g u => freeScalarDomainOp hm g u)
          ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩) =
        ((wickTerms n).map (wickTermEval hm f a)).sum := by
  intro n f a; rw [fockDomEquiv_symm_foldr hm]
  induction n with
  | zero =>
    simp [wickTerms, wickTermEval, createList]
  | succ n ih =>
    rw [List.ofFn_succ, List.foldr_cons, ih (fun k => f k.succ) (fun k => a k.succ),
      linearMap_list_sum (freeScalarField hm (schwartzToFreeTestFn hm (poincareTestAct (poincareTrans (a 0)) (f 0))))]
    simp only [wickTerms, List.map_flatMap]
    have hflat : ∀ l : List (List (OrderedPair n) × List (Fin n)),
        (l.map fun t => freeScalarField hm (schwartzToFreeTestFn hm (poincareTestAct (poincareTrans (a 0)) (f 0)))
          (wickTermEval hm (fun k => f k.succ) (fun k => a k.succ) t)).sum =
        (l.flatMap fun t => (wickStep t).map (wickTermEval hm f a)).sum := fun l => by
      induction l with
      | nil => simp
      | cons t ts iht =>
        simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.sum_append, iht, wickStep_sum]
    simpa only [List.map_map, Function.comp_def] using hflat (wickTerms n)

/-! ### Section 3: Exact Sector Inner Product & Gap-Variable Telescoping -/

def createSectorProd {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] :
    {r : ℕ} → (Fin r → Lp ℂ 2 μ) → SectorLp μ true r
  | 0, _ => vacSector μ true
  | _ + 1, w => createSector μ true (w 0) (createSectorProd μ fun t => w t.succ)

lemma createList_ofFn_eq_single (m : ℝ) :
    ∀ {r : ℕ} (w : Fin r → Lp ℂ 2 (onShellMeasure m)),
      createList m (List.ofFn w) = DFinsupp.single r (createSectorProd (onShellMeasure m) w)
  | 0, _ => rfl
  | r + 1, w => by
    rw [List.ofFn_succ, createList, createList_ofFn_eq_single m (fun t => w t.succ), createOp_single]
    rfl

lemma memLp_fin_prod {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    {r : ℕ} (w : Fin r → Lp ℂ 2 μ) :
    MemLp (fun q : Fin r → X => ∏ t : Fin r, w t (q t)) 2 (prodMeasure μ r) := by
  have hmeas : AEStronglyMeasurable (fun q : Fin r → X => ∏ t : Fin r, w t (q t)) (prodMeasure μ r) :=
    Finset.aestronglyMeasurable_fun_prod Finset.univ fun t _ =>
      (Lp.aestronglyMeasurable (w t)).comp_quasiMeasurePreserving
        (Measure.quasiMeasurePreserving_eval (fun _ : Fin r => μ) t)
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  have hint := Integrable.fin_nat_prod (μ := fun _ : Fin r => μ) (f := fun t x => ‖w t x‖ ^ 2)
    fun t => (Lp.memLp (w t)).norm.integrable_sq
  exact hint.congr (ae_of_all _ fun q => by simp [norm_prod, Finset.prod_pow])

private lemma annihilSector_coeFn {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    {r : ℕ} (ψ : Lp ℂ 2 μ) (g : SectorLp μ true (r + 1)) :
    (annihilSector μ true ψ g).1 =ᵐ[prodMeasure μ r] annihilRaw μ ψ g.1 := by
  let e : X × (Fin r → X) ≃ᵐ (Fin (r + 1) → X) := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => X) 0).symm
  have hmp : MeasurePreserving e (μ.prod (prodMeasure μ r)) (prodMeasure μ (r + 1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) => μ) 0).symm
  have he_app : ∀ p : X × (Fin r → X), e p = Fin.cons (α := fun _ => X) p.1 p.2 := fun p => by
    ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [e]
  have hg_prod : AEStronglyMeasurable (fun p : (Fin r → X) × X => star (ψ p.2) * g.1 (Fin.cons (α := fun _ => X) p.2 p.1))
      ((prodMeasure μ r).prod μ) :=
    ((Lp.aestronglyMeasurable ψ).comp_snd.star).mul
      ((((Lp.aestronglyMeasurable g.1).comp_quasiMeasurePreserving hmp.quasiMeasurePreserving).comp_quasiMeasurePreserving
        Measure.measurePreserving_swap.quasiMeasurePreserving).congr (ae_of_all _ fun p => by simp [he_app]))
  have hmeas_int : AEStronglyMeasurable (fun x : Fin r → X => ∫ q : X, star (ψ q) * g.1 (Fin.cons (α := fun _ => X) q x) ∂μ)
      (prodMeasure μ r) :=
    ⟨fun x => ∫ q : X, hg_prod.mk _ (x, q) ∂μ, hg_prod.stronglyMeasurable_mk.integral_prod_right',
      (Measure.ae_ae_of_ae_prod hg_prod.ae_eq_mk).mono fun x hx => integral_congr_ae hx⟩
  have hg_sq : Integrable (fun p : X × (Fin r → X) => ‖g.1 (Fin.cons (α := fun _ => X) p.1 p.2)‖ ^ 2) (μ.prod (prodMeasure μ r)) :=
    (((Lp.memLp g.1).comp_measurePreserving hmp).norm.integrable_sq).congr (ae_of_all _ fun p => by simp [he_app])
  have hslice_meas : AEStronglyMeasurable (fun p : (Fin r → X) × X => g.1 (Fin.cons (α := fun _ => X) p.2 p.1))
      ((prodMeasure μ r).prod μ) :=
    (((Lp.aestronglyMeasurable g.1).comp_quasiMeasurePreserving hmp.quasiMeasurePreserving).comp_quasiMeasurePreserving
      Measure.measurePreserving_swap.quasiMeasurePreserving).congr (ae_of_all _ fun p => by simp [he_app])
  have hbound : ∀ᵐ x ∂(prodMeasure μ r),
      ‖∫ q : X, star (ψ q) * g.1 (Fin.cons (α := fun _ => X) q x) ∂μ‖ ^ 2 ≤
        ‖ψ‖ ^ 2 * ∫ q : X, ‖g.1 (Fin.cons (α := fun _ => X) q x)‖ ^ 2 ∂μ := by
    filter_upwards [hg_sq.prod_left_ae, Measure.ae_ae_of_ae_prod hslice_meas.ae_eq_mk] with x hsq hm
    have hgx : MemLp (fun q : X => g.1 (Fin.cons (α := fun _ => X) q x)) 2 μ :=
      (memLp_two_iff_integrable_sq_norm ⟨fun q => hslice_meas.mk _ (x, q),
        hslice_meas.stronglyMeasurable_mk.comp_measurable (measurable_const.prodMk measurable_id), hm⟩).mpr hsq
    set gx : Lp ℂ 2 μ := hgx.toLp _
    have hint : ∫ q : X, star (ψ q) * g.1 (Fin.cons (α := fun _ => X) q x) ∂μ = ⟪ψ, gx⟫_ℂ := by
      rw [L2.inner_def]; exact integral_congr_ae (hgx.coeFn_toLp.mono fun q hq => by
        change star (ψ q) * g.1 (Fin.cons (α := fun _ => X) q x) = inner ℂ (ψ q) (hgx.toLp _ q)
        rw [hq, RCLike.inner_apply, mul_comm]; rfl)
    have hnorm_gx : ‖gx‖ ^ 2 = ∫ q : X, ‖g.1 (Fin.cons (α := fun _ => X) q x)‖ ^ 2 ∂μ := by
      have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) gx gx)
      rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) gx gx)] at hi
      rw [show ‖gx‖ ^ 2 = ∫ q, ‖gx q‖ ^ 2 ∂μ by simpa only [inner_self_eq_norm_sq] using hi]
      exact integral_congr_ae (hgx.coeFn_toLp.mono fun q hq => by change ‖hgx.toLp _ q‖ ^ 2 = _; rw [hq])
    rw [hint, ← hnorm_gx]; have hcs := norm_inner_le_norm (𝕜 := ℂ) ψ gx
    nlinarith [norm_nonneg (⟪ψ, gx⟫_ℂ), norm_nonneg ψ, norm_nonneg gx]
  have hmem : MemLp (annihilRaw μ ψ g.1) 2 (prodMeasure μ r) :=
    ((memLp_two_iff_integrable_sq_norm hmeas_int).mpr
      (((hg_sq.integral_prod_right).const_mul (‖ψ‖ ^ 2)).mono' (hmeas_int.norm.pow 2)
        (hbound.mono fun x hx => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hx))).const_mul _
  exact hmem.coeFn_toLp

lemma inner_sector_createSectorProd {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] :
    ∀ {r : ℕ} (g : SectorLp μ true r) (w : Fin r → Lp ℂ 2 μ),
      ⟪g.1, (createSectorProd μ w).1⟫_ℂ =
        (Real.sqrt (Nat.factorial r : ℝ) : ℂ) *
          ∫ q : Fin r → X, star (g.1 q) * (∏ t : Fin r, w t (q t)) ∂(prodMeasure μ r)
  | 0, g, _ => by
    simp only [Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, one_mul,
      Finset.univ_eq_empty, Finset.prod_empty, mul_one, createSectorProd]
    rw [L2.inner_def]
    refine integral_congr_ae ((memLp_const (p := 2) (1 : ℂ)).coeFn_toLp.mono fun q hq => ?_)
    change inner ℂ (g.1 q) ((memLp_const (p := 2) (1 : ℂ)).toLp _ q) = star (g.1 q)
    rw [hq, RCLike.inner_apply]; simp
  | r + 1, g, w => by
    have hadj : ⟪g.1, (createSector μ true (w 0) (createSectorProd μ fun t => w t.succ)).1⟫_ℂ =
        ⟪(annihilSector μ true (w 0) g).1, (createSectorProd μ fun t => w t.succ).1⟫_ℂ := by
      rw [← inner_conj_symm, inner_createSector_left, inner_conj_symm]
    rw [createSectorProd, hadj, inner_sector_createSectorProd μ (annihilSector μ true (w 0) g) (fun t => w t.succ)]
    have hcoeff : (Real.sqrt (Nat.factorial r : ℝ) : ℂ) * (Real.sqrt (r + 1 : ℝ) : ℂ) =
        (Real.sqrt (Nat.factorial (r + 1) : ℝ) : ℂ) := by
      norm_cast; rw [← Real.sqrt_mul (Nat.cast_nonneg _), Nat.factorial_succ]
      push_cast; ring_nf
    have hcongr : ∫ x : Fin r → X, star ((annihilSector μ true (w 0) g).1 x) * (∏ t : Fin r, w t.succ (x t)) ∂(prodMeasure μ r) =
        (Real.sqrt (r + 1 : ℝ) : ℂ) *
          ∫ x : Fin r → X, (∫ q₀ : X, star (g.1 (Fin.cons (α := fun _ => X) q₀ x)) *
            (∏ t : Fin (r + 1), w t (Fin.cons (α := fun _ => X) q₀ x t)) ∂μ) ∂(prodMeasure μ r) := by
      rw [← integral_const_mul]
      refine integral_congr_ae ((annihilSector_coeFn μ (w 0) g).mono fun x hx => ?_)
      dsimp only; rw [hx]; unfold annihilRaw
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def]
      have hstar_int : star (∫ q₀ : X, star (w 0 q₀) * g.1 (Fin.cons (α := fun _ => X) q₀ x) ∂μ) =
          ∫ q₀ : X, star (g.1 (Fin.cons (α := fun _ => X) q₀ x)) * w 0 q₀ ∂μ := by
        simpa [Complex.star_def, mul_comm] using
          (Complex.conjCLE.integral_comp_comm (μ := μ)
            (φ := fun q₀ : X => star (w 0 q₀) * g.1 (Fin.cons (α := fun _ => X) q₀ x))).symm
      rw [hstar_int, mul_assoc, mul_left_comm, ← integral_mul_const (∏ t : Fin r, w t.succ (x t))]
      congr 1; refine integral_congr_ae (ae_of_all _ fun q₀ => ?_)
      dsimp only; rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring
    rw [hcongr, ← mul_assoc, hcoeff]
    congr 1
    let e : X × (Fin r → X) ≃ᵐ (Fin (r + 1) → X) := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 1) => X) 0).symm
    have hmp : MeasurePreserving e (μ.prod (prodMeasure μ r)) (prodMeasure μ (r + 1)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) => μ) 0).symm
    have he_app : ∀ p : X × (Fin r → X), e p = Fin.cons (α := fun _ => X) p.1 p.2 := fun p => by
      ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [e]
    have hint_tot : Integrable (fun q : Fin (r + 1) → X => star (g.1 q) * (∏ t : Fin (r + 1), w t (q t))) (prodMeasure μ (r + 1)) :=
      (Lp.memLp g.1).star.integrable_mul (memLp_fin_prod μ w)
    have hint_prod : Integrable (fun p : X × (Fin r → X) =>
        star (g.1 (Fin.cons (α := fun _ => X) p.1 p.2)) *
          (∏ t : Fin (r + 1), w t (Fin.cons (α := fun _ => X) p.1 p.2 t))) (μ.prod (prodMeasure μ r)) :=
      ((hmp.integrable_comp_emb e.measurableEmbedding).mpr hint_tot).congr (ae_of_all _ fun p => by simp [he_app])
    rw [← integral_prod_symm _ hint_prod, ← hmp.integral_comp' (g := fun q => star (g.1 q) * (∏ t : Fin (r + 1), w t (q t)))]
    exact integral_congr_ae (ae_of_all _ fun p => by simp [he_app])

def prefixSumConfig {n : ℕ} (ξ : Fin n → Momentum) : Fin n → Momentum :=
  fun k => ∑ l : Fin n, if l.1 ≤ k.1 then ξ l else 0

private lemma prefixSumConfig_shiftGap_aux {n : ℕ} (a : Fin n → Momentum) :
    ∀ (m : ℕ) (hm : m < n), prefixSumConfig (shiftGapConfig a) ⟨m, hm⟩ = a ⟨m, hm⟩
  | 0, hm => by
    unfold prefixSumConfig; rw [Finset.sum_eq_single ⟨0, hm⟩]
    · simp [shiftGapConfig]
    · intro l _ hl; rw [if_neg]; intro hle; exact hl (Fin.ext (by change l.1 = 0; change l.1 ≤ 0 at hle; omega))
    · intro h; exact (h (Finset.mem_univ _)).elim
  | m + 1, hm => by
    unfold prefixSumConfig
    have hsplit (l : Fin n) : (if l.1 ≤ m + 1 then shiftGapConfig a l else 0) =
        (if l.1 ≤ m then shiftGapConfig a l else 0) + (if l = ⟨m + 1, hm⟩ then shiftGapConfig a l else 0) := by
      by_cases hl : l = ⟨m + 1, hm⟩
      · subst hl; simp
      · have hne : l.1 ≠ m + 1 := fun h => hl (Fin.ext h)
        by_cases hle : l.1 ≤ m <;> simp [hl, hle, show l.1 ≤ m → l.1 ≤ m + 1 by omega, show ¬ l.1 ≤ m → ¬ l.1 ≤ m + 1 by omega]
    simp_rw [hsplit]; rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]
    have hprev := prefixSumConfig_shiftGap_aux a m (by omega); unfold prefixSumConfig at hprev
    rw [hprev]; unfold shiftGapConfig; simp only [Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]; abel

lemma prefixSumConfig_shiftGap {n : ℕ} (a : Fin n → Momentum) :
    prefixSumConfig (shiftGapConfig a) = a := funext fun k => prefixSumConfig_shiftGap_aux a k.1 k.isLt

lemma prefixSumConfig_sub {n : ℕ} (ξ : Fin n → Momentum) {j k : Fin n} (hjk : j.1 < k.1) :
    prefixSumConfig ξ k - prefixSumConfig ξ j = ∑ l : Fin n, if j.1 < l.1 ∧ l.1 ≤ k.1 then ξ l else 0 := by
  unfold prefixSumConfig; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h1 : l.1 ≤ j.1
  · have h2 : l.1 ≤ k.1 := by omega
    simp [h1, h2, show ¬ j.1 < l.1 by omega]
  · by_cases h2 : l.1 ≤ k.1 <;> simp [h1, h2, show j.1 < l.1 by omega]

lemma domain_coe_eq (m : ℝ) (ψ : bosonicFockDomain m) :
    (ψ : BosonicFockHilbert m) = fockDomEmbed m ((fockDomEquiv m).symm ψ) :=
  congr_arg Subtype.val ((fockDomEquiv m).apply_symm_apply ψ).symm

lemma wightman_foldr_eq_domainOp {m : ℝ} (hm : 0 < m) (l : List (Fin 1 × TestFn4D)) :
    (l.foldr (fun p u => (freeScalarWightmanField hm).field p.1 p.2 u)
      ⟨(freeScalarWightmanField hm).Ω, (freeScalarWightmanField hm).Ω_mem_domain⟩ : bosonicFockDomain m) =
    (l.map Prod.snd).foldr (fun g u => freeScalarDomainOp hm g u)
      ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ := by
  induction l with
  | nil => rfl
  | cons p ps ih => exact congr_arg (freeScalarDomainOp hm p.2) ih

end
end SymmetryPhysics.Spacetime.Wightman
