/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D.OneParticleAnalytic4D
import SymmetryPhysics.Spacetime.Wightman.FreeScalarReehSchliederCyclicity4D

/-!
# 1-Particle Real Wedge Subspaces `K(W_R)`, `K(W_L)`, & Standardness

Constructs the closed real wedge subspaces for the 4D free massive Klein–Gordon scalar field
(`m > 0`) on `L²(H_m⁺, d³p / (2 ω_m(p)))` and proves their standardness:

1. **Real Wedge Subspaces (`wedgeRealSubspace`, `leftWedgeRealSubspace`):** Defines
   `K(W_R) := closure_ℝ {posShellLp hm f | f real, supp f ⊆ W_R}` and `K(W_L)`, proves
   `K(W_R) ⊆ H_BW`, `j₁(K(W_R)) = K(W_L)`, boost invariance `u(Λ₁(t)) K(W_R) = K(W_R)`, and
   locality `K(W_L) ⊆ K(W_R)'`.
2. **Standardness (Cyclic & Separating):** Derives 1-particle Reeh–Schlieder cyclicity
   (`K₀(W_R) + i K₀(W_R)` dense in `L²(H_m⁺)`) directly from `freeScalar_reeh_schlieder_local_cyclicity`
   via CCR annihilation, and proves separability `K(W_R) ∩ i K(W_R) = {0}`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D

open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Symmetries
open SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology Set
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: Real Wedge Subspaces, Symplectic Complement, & `K(W_R) ⊆ H_BW` -/

/-- Pre-closed real subspace `K₀(W_R)` spanned over `ℝ` by on-shell wavepackets of real test
functions supported in `rightWedge`. -/
def wedgeRealSubspace0 {m : ℝ} (hm : 0 < m) : Submodule ℝ (Lp ℂ 2 (onShellMeasure m)) :=
  Submodule.span ℝ { ψ | ∃ f : TestFn4D, conjTestFn f = f ∧ Function.support f ⊆ rightWedge ∧
    ψ = posShellLp hm (schwartzToFreeTestFn hm f) }

/-- Closed real standard subspace `K(W_R) := closure_ℝ K₀(W_R)` in `L²(H_m⁺)`. -/
def wedgeRealSubspace {m : ℝ} (hm : 0 < m) : Submodule ℝ (Lp ℂ 2 (onShellMeasure m)) :=
  (wedgeRealSubspace0 hm).topologicalClosure

/-- Pre-closed and closed real subspaces `K₀(W_L)` and `K(W_L)` for the left Rindler wedge `W_L`. -/
def leftWedgeRealSubspace0 {m : ℝ} (hm : 0 < m) : Submodule ℝ (Lp ℂ 2 (onShellMeasure m)) :=
  Submodule.span ℝ { ψ | ∃ f : TestFn4D, conjTestFn f = f ∧ Function.support f ⊆ leftWedge ∧
    ψ = posShellLp hm (schwartzToFreeTestFn hm f) }

def leftWedgeRealSubspace {m : ℝ} (hm : 0 < m) : Submodule ℝ (Lp ℂ 2 (onShellMeasure m)) :=
  (leftWedgeRealSubspace0 hm).topologicalClosure

/-- Symplectic complement `K' := {v ∈ L²(H_m⁺) | ∀ h ∈ K, Im ⟪h, v⟫ = 0}`. -/
def sympCompl {m : ℝ} (K : Submodule ℝ (Lp ℂ 2 (onShellMeasure m))) :
    Submodule ℝ (Lp ℂ 2 (onShellMeasure m)) where
  carrier := { v | ∀ h ∈ K, (⟪h, v⟫_ℂ).im = 0 }
  zero_mem' h _ := by simp
  add_mem' hu hv h hh := by rw [inner_add_right, Complex.add_im, hu h hh, hv h hh, add_zero]
  smul_mem' c v hv h hh := by
    rw [show c • v = (c : ℂ) • v from rfl, inner_smul_right, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, hv h hh]; ring

/-- Closed real fixed-point subspace `H_BW := {h ∈ dom(δ^{1/2}) | j₁ (δ^{1/2} h) = h}`. -/
def bwFixedSubspace {m : ℝ} (hm : 0 < m) : Submodule ℝ (Lp ℂ 2 (onShellMeasure m)) where
  carrier := { h | ∃ hh : h ∈ deltaOneHalfDomain hm,
    wedgeConjOneParticle hm (deltaOneHalf hm ⟨h, hh⟩) = h }
  zero_mem' := ⟨(deltaOneHalfDomain hm).zero_mem, by
    change wedgeConjOneParticle hm (deltaOneHalf hm 0) = 0; rw [map_zero, map_zero]⟩
  add_mem' := by
    rintro u v ⟨hu, heu⟩ ⟨hv, hev⟩
    refine ⟨(deltaOneHalfDomain hm).add_mem hu hv, ?_⟩
    change wedgeConjOneParticle hm (deltaOneHalf hm (⟨u, hu⟩ + ⟨v, hv⟩)) = u + v
    rw [map_add, map_add, heu, hev]
  smul_mem' := by
    rintro c u ⟨hu, heu⟩
    have hc : (c : ℂ) • u ∈ deltaOneHalfDomain hm := (deltaOneHalfDomain hm).smul_mem (c : ℂ) hu
    refine ⟨hc, ?_⟩
    change wedgeConjOneParticle hm (deltaOneHalf hm ((c : ℂ) • (⟨u, hu⟩ : deltaOneHalfDomain hm))) = (c : ℂ) • u
    rw [map_smul, map_smulₛₗ, Complex.conj_ofReal, heu]

lemma bwFixedSubspace_isClosed {m : ℝ} (hm : 0 < m) :
    IsClosed (bwFixedSubspace hm : Set (Lp ℂ 2 (onShellMeasure m))) := by
  have heq : (bwFixedSubspace hm : Set (Lp ℂ 2 (onShellMeasure m))) =
      (fun h => (h, h)) ⁻¹' { p : Lp ℂ 2 (onShellMeasure m) × Lp ℂ 2 (onShellMeasure m) |
        ∃ hh : p.1 ∈ deltaOneHalfDomain hm, wedgeConjOneParticle hm (deltaOneHalf hm ⟨p.1, hh⟩) = p.2 } := rfl
  rw [heq]; exact (wedgeConj_deltaOneHalf_closed hm).preimage (continuous_id.prodMk continuous_id)

lemma wedgeRealSubspace0_le_bwFixedSubspace {m : ℝ} (hm : 0 < m) :
    wedgeRealSubspace0 hm ≤ bwFixedSubspace hm := by
  refine Submodule.span_le.mpr ?_
  rintro ψ ⟨f, hreal, hf, rfl⟩
  obtain ⟨hmem, heq⟩ := posShellLp_mem_deltaOneHalfDomain_of_rightWedge hm hreal hf
  exact ⟨hmem, by rw [heq, wedgeConjOneParticle_involutive]⟩

lemma isClosed_wedgeRealSubspace {m : ℝ} (hm : 0 < m) :
    IsClosed (wedgeRealSubspace hm : Set (Lp ℂ 2 (onShellMeasure m))) :=
  (wedgeRealSubspace0 hm).isClosed_topologicalClosure

lemma isClosed_leftWedgeRealSubspace {m : ℝ} (hm : 0 < m) :
    IsClosed (leftWedgeRealSubspace hm : Set (Lp ℂ 2 (onShellMeasure m))) :=
  (leftWedgeRealSubspace0 hm).isClosed_topologicalClosure

lemma wedgeRealSubspace_le_bwFixedSubspace {m : ℝ} (hm : 0 < m) :
    wedgeRealSubspace hm ≤ bwFixedSubspace hm :=
  (wedgeRealSubspace0 hm).topologicalClosure_minimal (wedgeRealSubspace0_le_bwFixedSubspace hm)
    (bwFixedSubspace_isClosed hm)

lemma wedgeConjOneParticle_mem_left_iff {m : ℝ} (hm : 0 < m) (h : Lp ℂ 2 (onShellMeasure m)) :
    wedgeConjOneParticle hm h ∈ leftWedgeRealSubspace hm ↔ h ∈ wedgeRealSubspace hm := by
  let J_R : Lp ℂ 2 (onShellMeasure m) →L[ℝ] Lp ℂ 2 (onShellMeasure m) :=
    { toFun := wedgeConjOneParticle hm
      map_add' := map_add _
      map_smul' := fun r x => by
        change wedgeConjOneParticle hm ((r : ℂ) • x) = (r : ℂ) • wedgeConjOneParticle hm x
        rw [map_smulₛₗ, Complex.conj_ofReal]
      cont := (wedgeConjOneParticle hm).continuous }
  have hRL : ∀ u ∈ wedgeRealSubspace hm, wedgeConjOneParticle hm u ∈ leftWedgeRealSubspace hm := by
    have h0 : wedgeRealSubspace0 hm ≤ (leftWedgeRealSubspace hm).comap J_R.toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro ψ ⟨f, hreal, hf, rfl⟩
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span
        ⟨wedgeReflectTestFn f, wedgeReflectTestFn_real hreal,
         support_wedgeReflectTestFn_subset_leftWedge hf, wedgeConjOneParticle_posShellLp hm f⟩)
    exact (wedgeRealSubspace0 hm).topologicalClosure_minimal h0
      ((isClosed_leftWedgeRealSubspace hm).preimage J_R.continuous)
  have hLR : ∀ u ∈ leftWedgeRealSubspace hm, wedgeConjOneParticle hm u ∈ wedgeRealSubspace hm := by
    have h0 : leftWedgeRealSubspace0 hm ≤ (wedgeRealSubspace hm).comap J_R.toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro ψ ⟨f, hreal, hf, rfl⟩
      exact Submodule.le_topologicalClosure _ (Submodule.subset_span
        ⟨wedgeReflectTestFn f, wedgeReflectTestFn_real hreal,
         support_wedgeReflectTestFn_subset_rightWedge hf, wedgeConjOneParticle_posShellLp hm f⟩)
    exact (leftWedgeRealSubspace0 hm).topologicalClosure_minimal h0
      ((isClosed_wedgeRealSubspace hm).preimage J_R.continuous)
  exact ⟨fun hl => by simpa [wedgeConjOneParticle_involutive] using hLR _ hl, hRL h⟩

lemma boostOneParticle_preserves_wedgeRealSubspace {m : ℝ} (hm : 0 < m) (t : ℝ)
    {h : Lp ℂ 2 (onShellMeasure m)} (hh : h ∈ wedgeRealSubspace hm) :
    boostOneParticle hm t h ∈ wedgeRealSubspace hm := by
  let U_R : Lp ℂ 2 (onShellMeasure m) →L[ℝ] Lp ℂ 2 (onShellMeasure m) :=
    { toFun := boostOneParticle hm t
      map_add' := map_add _
      map_smul' := fun r x => by
        change boostOneParticle hm t ((r : ℂ) • x) = (r : ℂ) • boostOneParticle hm t x; rw [map_smul]
      cont := (boostOneParticle hm t).continuous }
  have h0 : wedgeRealSubspace0 hm ≤ (wedgeRealSubspace hm).comap U_R.toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro ψ ⟨f, hreal, hf, rfl⟩
    have hconj : conjTestFn (poincareTestAct ⟨boost01SL2C t, 0⟩ f) = poincareTestAct ⟨boost01SL2C t, 0⟩ f := by
      ext x; simpa [poincareTestAct_apply, conjTestFn_apply] using
        congr_fun (congr_arg DFunLike.coe hreal) (sl2Act (boost01SL2C t)⁻¹ x)
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span
      ⟨poincareTestAct ⟨boost01SL2C t, 0⟩ f, hconj, support_boost_testFn_rightWedge t hf,
       boostOneParticle_posShellLp hm t f⟩)
  exact (wedgeRealSubspace0 hm).topologicalClosure_minimal h0
    ((isClosed_wedgeRealSubspace hm).preimage U_R.continuous) hh

lemma deltaOneIt_preserves_wedgeRealSubspace {m : ℝ} (hm : 0 < m) (t : ℝ)
    {h : Lp ℂ 2 (onShellMeasure m)} (hh : h ∈ wedgeRealSubspace hm) :
    deltaOneIt hm t h ∈ wedgeRealSubspace hm :=
  boostOneParticle_preserves_wedgeRealSubspace hm (-2 * Real.pi * t) hh

/-- **1-Particle Locality:** `K(W_L) ⊆ K(W_R)'`. -/
theorem leftWedgeRealSubspace_le_sympCompl {m : ℝ} (hm : 0 < m) :
    leftWedgeRealSubspace hm ≤ sympCompl (wedgeRealSubspace hm) := by
  intro v hv h hh
  obtain ⟨hhd, hheq⟩ := wedgeRealSubspace_le_bwFixedSubspace hm hh
  have hjv : wedgeConjOneParticle hm v ∈ wedgeRealSubspace hm :=
    (wedgeConjOneParticle_mem_left_iff hm (wedgeConjOneParticle hm v)).mp
      (by rwa [wedgeConjOneParticle_involutive])
  obtain ⟨hvd, hveq⟩ := wedgeRealSubspace_le_bwFixedSubspace hm hjv
  have hδh : deltaOneHalf hm ⟨h, hhd⟩ = wedgeConjOneParticle hm h := by
    simpa [wedgeConjOneParticle_involutive] using congr_arg (wedgeConjOneParticle hm) hheq
  have hδv : deltaOneHalf hm ⟨wedgeConjOneParticle hm v, hvd⟩ = v := by
    simpa [wedgeConjOneParticle_involutive] using congr_arg (wedgeConjOneParticle hm) hveq
  have hreal_inn : ⟪h, v⟫_ℂ = star ⟪h, v⟫_ℂ := by
    calc ⟪h, v⟫_ℂ = ⟪h, deltaOneHalf hm ⟨wedgeConjOneParticle hm v, hvd⟩⟫_ℂ := by rw [hδv]
      _ = ⟪deltaOneHalf hm ⟨h, hhd⟩, wedgeConjOneParticle hm v⟫_ℂ :=
          (deltaOneHalf_symm hm ⟨h, hhd⟩ ⟨wedgeConjOneParticle hm v, hvd⟩).symm
      _ = ⟪wedgeConjOneParticle hm h, wedgeConjOneParticle hm v⟫_ℂ := by rw [hδh]
      _ = ⟪v, h⟫_ℂ := wedgeConjOneParticle_inner hm h v
      _ = star ⟪h, v⟫_ℂ := (inner_conj_symm v h).symm
  have him := congr_arg Complex.im hreal_inn
  simp only [Complex.star_def, Complex.conj_im] at him; linarith

/-! ### Section 2: Standardness — 1-Particle Reeh–Schlieder Cyclicity & Separability -/

private lemma complex_testFn_split_rightWedge {f : TestFn4D} (hf : Function.support f ⊆ rightWedge) :
    ∃ f₁ f₂ : TestFn4D, conjTestFn f₁ = f₁ ∧ conjTestFn f₂ = f₂ ∧
      Function.support f₁ ⊆ rightWedge ∧ Function.support f₂ ⊆ rightWedge ∧
      f = f₁ + I • f₂ := by
  let f₁ : TestFn4D := ((1 / 2 : ℝ) : ℂ) • (f + conjTestFn f)
  let f₂ : TestFn4D := (-I / 2 : ℂ) • (f - conjTestFn f)
  have hsupp_conj : Function.support (conjTestFn f) ⊆ rightWedge := fun x hx =>
    hf (by intro h0; apply hx; simp [conjTestFn_apply, h0])
  refine ⟨f₁, f₂, ?_, ?_, ?_, ?_, ?_⟩
  · ext x; simp [f₁, conjTestFn_apply, add_comm]
  · ext x; change star ((-I / 2 : ℂ) * (f x - star (f x))) = (-I / 2 : ℂ) * (f x - star (f x))
    rw [Complex.star_def, map_mul, map_div₀, map_neg, Complex.conj_I, map_ofNat, map_sub,
      ← Complex.star_def, star_star]; ring
  · intro x hx; by_contra hnot
    have h1 : f x = 0 := by by_contra hne; exact hnot (hf hne)
    have h2 : conjTestFn f x = 0 := by by_contra hne; exact hnot (hsupp_conj hne)
    exact hx (by simp [f₁, h1, h2])
  · intro x hx; by_contra hnot
    have h1 : f x = 0 := by by_contra hne; exact hnot (hf hne)
    have h2 : conjTestFn f x = 0 := by by_contra hne; exact hnot (hsupp_conj hne)
    exact hx (by simp [f₂, h1, h2])
  · ext x
    change f x = ((1 / 2 : ℝ) : ℂ) * (f x + conjTestFn f x) + I * ((-I / 2 : ℂ) * (f x - conjTestFn f x))
    push_cast; linear_combination (1 / 2 : ℂ) * (f x - conjTestFn f x) * Complex.I_sq

private lemma posShellLp_add {m : ℝ} (hm : 0 < m) (f g : TestFn4D) :
    posShellLp hm (schwartzToFreeTestFn hm (f + g)) =
      posShellLp hm (schwartzToFreeTestFn hm f) + posShellLp hm (schwartzToFreeTestFn hm g) := by
  apply Lp.ext
  filter_upwards [(schwartzToFreeTestFn hm (f + g)).mem_pos.coeFn_toLp,
    Lp.coeFn_add (posShellLp hm (schwartzToFreeTestFn hm f)) (posShellLp hm (schwartzToFreeTestFn hm g)),
    (schwartzToFreeTestFn hm f).mem_pos.coeFn_toLp,
    (schwartzToFreeTestFn hm g).mem_pos.coeFn_toLp] with q h12 ha h1 h2
  change ((schwartzToFreeTestFn hm (f + g)).mem_pos.toLp _) q = _
  rw [h12, ha, Pi.add_apply]; unfold posShellLp; rw [h1, h2]
  change (∫ x : Momentum, Complex.exp (I * (minkDot (onShellFourMom hm q) x : ℂ)) * (f x + g x)) =
    (∫ x : Momentum, Complex.exp (I * (minkDot (onShellFourMom hm q) x : ℂ)) * f x) +
      (∫ x : Momentum, Complex.exp (I * (minkDot (onShellFourMom hm q) x : ℂ)) * g x)
  have hint (h : TestFn4D) : Integrable (fun x : Momentum =>
      Complex.exp (I * (minkDot (onShellFourMom hm q) x : ℂ)) * h x) volume :=
    h.integrable.norm.mono' ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (by unfold minkDot; fun_prop)))).aestronglyMeasurable.mul h.continuous.aestronglyMeasurable)
      (ae_of_all _ fun x => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul])
  rw [← integral_add (hint f) (hint g)]
  exact integral_congr_ae (ae_of_all _ fun x => by ring)

private lemma posShellLp_smul {m : ℝ} (hm : 0 < m) (c : ℂ) (f : TestFn4D) :
    posShellLp hm (schwartzToFreeTestFn hm (c • f)) =
      c • posShellLp hm (schwartzToFreeTestFn hm f) := by
  apply Lp.ext
  filter_upwards [(schwartzToFreeTestFn hm (c • f)).mem_pos.coeFn_toLp,
    Lp.coeFn_smul c (posShellLp hm (schwartzToFreeTestFn hm f)),
    (schwartzToFreeTestFn hm f).mem_pos.coeFn_toLp] with q h1 hs h2
  change ((schwartzToFreeTestFn hm (c • f)).mem_pos.toLp _) q = _
  rw [h1, hs, Pi.smul_apply]; unfold posShellLp; rw [h2]
  change (∫ x : Momentum, Complex.exp (I * (minkDot (onShellFourMom hm q) x : ℂ)) * (c * f x)) =
    c * ∫ x : Momentum, Complex.exp (I * (minkDot (onShellFourMom hm q) x : ℂ)) * f x
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by ring)

private lemma annihil_foldr_eq_zero_of_orth {m : ℝ} (hm : 0 < m) (ψ : Lp ℂ 2 (onShellMeasure m))
    (l : List TestFn4D)
    (horth : ∀ f ∈ l, ⟪ψ, posShellLp hm (schwartzToFreeTestFn hm f)⟫_ℂ = 0) :
    bosonAnnihil m ψ (l.foldr (fun f u => freeScalarField hm (schwartzToFreeTestFn hm f) u) (bosonVac m)) = 0 := by
  induction l with
  | nil => exact annihilOp_vac (onShellMeasure m) true ψ
  | cons f ls ih =>
    simp only [List.foldr_cons]
    set Φ := ls.foldr (fun g u => freeScalarField hm (schwartzToFreeTestFn hm g) u) (bosonVac m)
    have hΦ : bosonAnnihil m ψ Φ = 0 := ih fun g hg => horth g (List.mem_cons_of_mem f hg)
    have haa : bosonAnnihil m ψ (bosonAnnihil m (negShellLp hm (schwartzToFreeTestFn hm f)) Φ) =
        bosonAnnihil m (negShellLp hm (schwartzToFreeTestFn hm f)) (bosonAnnihil m ψ Φ) := by
      simpa [statSign] using annihilOp_annihilOp_relation (onShellMeasure m) true ψ _ Φ
    have hccr := boson_ccr m ψ (posShellLp hm (schwartzToFreeTestFn hm f)) Φ
    rw [horth f List.mem_cons_self, zero_smul ℂ Φ, sub_eq_zero] at hccr
    change bosonAnnihil m ψ (bosonAnnihil m _ Φ + bosonCreate m _ Φ) = 0
    rw [map_add, haa, hccr, hΦ, map_zero, map_zero, add_zero]

/-- **1-Particle Reeh–Schlieder Cyclicity:** `K₀(W_R) + i K₀(W_R)` (and hence `K(W_R) + i K(W_R)`)
is dense in `L²(H_m⁺)`. -/
theorem oneParticle_reeh_schlieder_cyclicity_pre {m : ℝ} (hm : 0 < m) :
    Dense (Submodule.span ℂ (wedgeRealSubspace0 hm : Set (Lp ℂ 2 (onShellMeasure m))) :
      Set (Lp ℂ 2 (onShellMeasure m))) := by
  refine dense_span_of_orth_eq_zero fun ψ hψ => ?_
  have hcomplex : ∀ f : TestFn4D, Function.support f ⊆ rightWedge →
      ⟪ψ, posShellLp hm (schwartzToFreeTestFn hm f)⟫_ℂ = 0 := fun f hf => by
    obtain ⟨f₁, f₂, hr1, hr2, hs1, hs2, rfl⟩ := complex_testFn_split_rightWedge hf
    rw [posShellLp_add, posShellLp_smul, inner_add_right, inner_smul_right,
      hψ _ (Submodule.subset_span ⟨f₁, hr1, hs1, rfl⟩),
      hψ _ (Submodule.subset_span ⟨f₂, hr2, hs2, rfl⟩), mul_zero, add_zero]
  set Ψ₁ : BosonicFockHilbert m := fockDomEmbed m (bosonCreate m ψ (bosonVac m))
  have hΨ₁_zero : Ψ₁ = 0 := by
    refine eq_zero_of_orth_dense_span
      (freeScalar_reeh_schlieder_local_cyclicity hm isOpen_rightWedge rightWedge_nonempty) ?_
    rintro _ ⟨l, hl, rfl⟩
    have hcoe : ((l.foldr (fun p u => (freeScalarWightmanField hm).field p.1 p.2 u)
        ⟨(freeScalarWightmanField hm).Ω, (freeScalarWightmanField hm).Ω_mem_domain⟩ :
        (freeScalarWightmanField hm).domain) : BosonicFockHilbert m) =
        fockDomEmbed m ((l.map Prod.snd).foldr
          (fun f u => freeScalarField hm (schwartzToFreeTestFn hm f) u) (bosonVac m)) := by
      have h1 := congr_arg Subtype.val (wightman_foldr_eq_domainOp hm l)
      have h2 := domain_coe_eq m ((l.map Prod.snd).foldr
        (fun f u => freeScalarDomainOp hm f u) ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩)
      have h3 := congr_arg (fockDomEmbed m) (fockDomEquiv_symm_foldr hm (l.map Prod.snd))
      exact h1.trans (h2.trans h3)
    rw [hcoe, fockDomEmbed_inner, fockInner_createOp_left,
      annihil_foldr_eq_zero_of_orth hm ψ (l.map Prod.snd) (fun f hf => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hf; exact hcomplex p.2 (hl p hp)),
      fockInner_zero_right]
  have hnorm : ⟪ψ, ψ⟫_ℂ = 0 := by
    have h0 : ⟪Ψ₁, Ψ₁⟫_ℂ = 0 := by rw [hΨ₁_zero, inner_zero_left]
    rwa [fockDomEmbed_inner, fockInner_create_vac_create_vac] at h0
  exact inner_self_eq_zero.mp hnorm

theorem oneParticle_reeh_schlieder_cyclicity {m : ℝ} (hm : 0 < m) :
    Dense (Submodule.span ℂ (wedgeRealSubspace hm : Set (Lp ℂ 2 (onShellMeasure m))) :
      Set (Lp ℂ 2 (onShellMeasure m))) :=
  (oneParticle_reeh_schlieder_cyclicity_pre hm).mono
    (Submodule.span_mono (Submodule.le_topologicalClosure _))

/-- **1-Particle Separability:** `H_BW ∩ i H_BW = {0}` and `K(W_R) ∩ i K(W_R) = {0}`. -/
theorem bwFixedSubspace_separating {m : ℝ} (hm : 0 < m) {h : Lp ℂ 2 (onShellMeasure m)}
    (h1 : h ∈ bwFixedSubspace hm) (h2 : I • h ∈ bwFixedSubspace hm) : h = 0 := by
  obtain ⟨hd1, he1⟩ := h1; obtain ⟨hd2, he2⟩ := h2
  have hneg : wedgeConjOneParticle hm (deltaOneHalf hm ⟨I • h, hd2⟩) = (-I) • h := by
    have hlin : deltaOneHalf hm ⟨I • h, hd2⟩ = I • deltaOneHalf hm ⟨h, hd1⟩ := by
      change deltaOneHalf hm (I • (⟨h, hd1⟩ : deltaOneHalfDomain hm)) = _
      rw [map_smul]
    rw [hlin, map_smulₛₗ, Complex.conj_I, he1]
  have hzero : (2 * I) • h = 0 := by
    have heq : I • h = (-I) • h := he2.symm.trans hneg
    calc (2 * I) • h = I • h + I • h := by rw [← add_smul]; congr 1; ring
      _ = I • h + (-I) • h := by nth_rw 2 [heq]
      _ = 0 := by rw [← add_smul, add_neg_cancel, zero_smul]
  exact (smul_eq_zero.mp hzero).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)

theorem wedgeRealSubspace_separating {m : ℝ} (hm : 0 < m) {h : Lp ℂ 2 (onShellMeasure m)}
    (h1 : h ∈ wedgeRealSubspace hm) (h2 : I • h ∈ wedgeRealSubspace hm) : h = 0 :=
  bwFixedSubspace_separating hm (wedgeRealSubspace_le_bwFixedSubspace hm h1)
    (wedgeRealSubspace_le_bwFixedSubspace hm h2)

end
end SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
