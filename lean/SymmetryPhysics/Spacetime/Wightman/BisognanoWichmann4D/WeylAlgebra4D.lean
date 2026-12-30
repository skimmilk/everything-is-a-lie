/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D.CoherentDensity4D

/-!
# Bounded Weyl CCR Unitary Operators `W(h)` on `BosonicFockHilbert m`

Constructs the bounded Weyl CCR unitaries `weylOp hm h : BosonicFockHilbert m ≃ₗᵢ[ℂ] BosonicFockHilbert m`
by extending their isometric action on the dense span of coherent vectors `cohVec m g`, and proves:

1. **Exact Weyl CCR & Adjoint (`weylOp_ccr`, `weylOp_adj`, `weylOp_comm_of_im_zero`):**
   `W(h₁) W(h₂) = exp(-i Im ⟪h₁, h₂⟫) W(h₁ + h₂)`, `W(h)* = W(-h)`, and `[W(h₁), W(h₂)] = 0`
   whenever `Im ⟪h₁, h₂⟫ = 0`.
2. **Boost & Wedge-Conjugation Covariance (`boostFock_weylOp`, `wedgeConjFock_weylOp`):**
   `U(Λ₁(t)) W(h) U(Λ₁(-t)) = W(u(Λ₁(t)) h)` and `J W(h) J = W(-j₁ h)`.
3. **Exact Modular Action on Wedge Weyl States (`weylOp_vac_mem_deltaHalfDomain`,
   `weylOp_vac_mem_deltaInvHalfDomain`):** For `h ∈ K(W_R)`, `W(h) Ω ∈ dom(Δ^{1/2})` with
   `J (Δ^{1/2} (W(h) Ω)) = W(-h) Ω`, and for `h ∈ K(W_L)`, `W(h) Ω ∈ dom(Δ^{-1/2})` with
   `J (Δ^{-1/2} (W(h) Ω)) = W(-h) Ω`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D

open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Symmetries
open SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology Set
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: Abstract Isometric Extension on Dense Spans & Coherent Action -/

private lemma extend_isometry_of_inner_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {ι : Type*} (v w : ι → E)
    (hdense : Dense (Submodule.span ℂ (Set.range v) : Set E))
    (hinner : ∀ i j, ⟪w i, w j⟫_ℂ = ⟪v i, v j⟫_ℂ) :
    ∃ U : E →L[ℂ] E, (∀ i, U (v i) = w i) ∧ ∀ x, ‖U x‖ = ‖x‖ := by
  have hnorm_eq (f : ι →₀ ℂ) : ‖Finsupp.linearCombination ℂ w f‖ = ‖Finsupp.linearCombination ℂ v f‖ := by
    have hsq : ‖Finsupp.linearCombination ℂ w f‖ ^ 2 = ‖Finsupp.linearCombination ℂ v f‖ ^ 2 := by
      have hin : ⟪Finsupp.linearCombination ℂ w f, Finsupp.linearCombination ℂ w f⟫_ℂ =
          ⟪Finsupp.linearCombination ℂ v f, Finsupp.linearCombination ℂ v f⟫_ℂ := by
        simp only [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner, inner_sum,
          inner_smul_left, inner_smul_right, hinner]
      have hre := congr_arg Complex.re hin
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hre
      simpa only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re] using hre
    nlinarith [norm_nonneg (Finsupp.linearCombination ℂ w f), norm_nonneg (Finsupp.linearCombination ℂ v f)]
  let S : Submodule ℂ E := Submodule.span ℂ (Set.range v)
  have hmem (x : E) : x ∈ S ↔ ∃ f : ι →₀ ℂ, Finsupp.linearCombination ℂ v f = x := by
    change x ∈ Submodule.span ℂ (Set.range v) ↔ _
    rw [← Finsupp.range_linearCombination]; rfl
  let U₀ : S →ₗᵢ[ℂ] E :=
    { toFun := fun x => Finsupp.linearCombination ℂ w ((hmem x.1).mp x.2).choose
      map_add' := fun x y => by
        set fx := ((hmem x.1).mp x.2).choose
        set fy := ((hmem y.1).mp y.2).choose
        set fxy := ((hmem (x + y).1).mp (x + y).2).choose
        have hd0 : Finsupp.linearCombination ℂ v (fxy - (fx + fy)) = 0 := by
          rw [map_sub, map_add, ((hmem (x + y).1).mp (x + y).2).choose_spec,
            ((hmem x.1).mp x.2).choose_spec, ((hmem y.1).mp y.2).choose_spec]; exact sub_self _
        have hn := hnorm_eq (fxy - (fx + fy))
        rw [hd0, norm_zero, norm_eq_zero, map_sub, map_add] at hn
        exact sub_eq_zero.mp hn
      map_smul' := fun c x => by
        set fx := ((hmem x.1).mp x.2).choose
        set fcx := ((hmem (c • x).1).mp (c • x).2).choose
        have hd0 : Finsupp.linearCombination ℂ v (fcx - c • fx) = 0 := by
          rw [map_sub, map_smul, ((hmem (c • x).1).mp (c • x).2).choose_spec,
            ((hmem x.1).mp x.2).choose_spec]; exact sub_self _
        have hn := hnorm_eq (fcx - c • fx)
        rw [hd0, norm_zero, norm_eq_zero, map_sub, map_smul] at hn
        exact sub_eq_zero.mp hn
      norm_map' := fun x => by
        change ‖Finsupp.linearCombination ℂ w ((hmem x.1).mp x.2).choose‖ = ‖x.1‖
        rw [hnorm_eq, ((hmem x.1).mp x.2).choose_spec] }
  have hU₀_v (i : ι) : U₀ ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩ = w i := by
    set fx := ((hmem (v i)).mp (Submodule.subset_span ⟨i, rfl⟩)).choose
    have hd0 : Finsupp.linearCombination ℂ v (fx - Finsupp.single i 1) = 0 := by
      rw [map_sub, ((hmem (v i)).mp (Submodule.subset_span ⟨i, rfl⟩)).choose_spec,
        Finsupp.linearCombination_single, one_smul, sub_self]
    have hn := hnorm_eq (fx - Finsupp.single i 1)
    rw [hd0, norm_zero, norm_eq_zero, map_sub, Finsupp.linearCombination_single, one_smul] at hn
    exact sub_eq_zero.mp hn
  have hdr : DenseRange (S.subtypeL : S →L[ℂ] E) := fun x => by
    have : Set.range (S.subtypeL : S → E) = (S : Set E) := by ext y; simp [S]
    rw [this]; exact hdense x
  let U : E →L[ℂ] E := U₀.toContinuousLinearMap.extend S.subtypeL
  have hU_S (x : S) : U x.1 = U₀ x :=
    ContinuousLinearMap.extend_eq U₀.toContinuousLinearMap hdr isometry_subtype_coe.isUniformInducing x
  refine ⟨U, fun i => (hU_S ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩).trans (hU₀_v i), fun x => ?_⟩
  exact (isClosed_eq U.continuous.norm continuous_norm).closure_subset_iff.mpr
    (fun y hy => by change ‖U y‖ = ‖y‖; rw [hU_S ⟨y, hy⟩]; exact U₀.norm_map ⟨y, hy⟩) (hdense x)

private lemma eq_of_eq_on_dense_span {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} {v : ι → E} (hdense : Dense (Submodule.span ℂ (Set.range v) : Set E))
    {F G : E → E} (hF : Continuous F) (hG : Continuous G)
    (haddF : ∀ x y, F (x + y) = F x + F y) (hsmF : ∀ (c : ℂ) x, F (c • x) = c • F x)
    (haddG : ∀ x y, G (x + y) = G x + G y) (hsmG : ∀ (c : ℂ) x, G (c • x) = c • G x)
    (hv : ∀ i, F (v i) = G (v i)) : ∀ x, F x = G x := fun x => by
  have hspan : ∀ y ∈ Submodule.span ℂ (Set.range v), F y = G y := fun y hy => by
    refine Submodule.span_induction ?_ ?_ (fun a b _ _ ha hb => by rw [haddF, haddG, ha, hb])
      (fun c a _ ha => by rw [hsmF, hsmG, ha]) hy
    · rintro _ ⟨i, rfl⟩; exact hv i
    · have h0F : F 0 = 0 := by simpa using hsmF 0 0
      have h0G : G 0 = 0 := by simpa using hsmG 0 0
      rw [h0F, h0G]
  exact (isClosed_eq hF hG).closure_subset_iff.mpr (fun y hy => hspan y hy) (hdense x)

private lemma eq_of_eq_on_dense_span_antilin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} {v : ι → E} (hdense : Dense (Submodule.span ℂ (Set.range v) : Set E))
    {F G : E → E} (hF : Continuous F) (hG : Continuous G)
    (haddF : ∀ x y, F (x + y) = F x + F y) (hsmF : ∀ (c : ℂ) x, F (c • x) = star c • F x)
    (haddG : ∀ x y, G (x + y) = G x + G y) (hsmG : ∀ (c : ℂ) x, G (c • x) = star c • G x)
    (hv : ∀ i, F (v i) = G (v i)) : ∀ x, F x = G x := fun x => by
  have hspan : ∀ y ∈ Submodule.span ℂ (Set.range v), F y = G y := fun y hy => by
    refine Submodule.span_induction ?_ ?_ (fun a b _ _ ha hb => by rw [haddF, haddG, ha, hb])
      (fun c a _ ha => by rw [hsmF, hsmG, ha]) hy
    · rintro _ ⟨i, rfl⟩; exact hv i
    · have h0F : F 0 = 0 := by simpa using hsmF 0 0
      have h0G : G 0 = 0 := by simpa using hsmG 0 0
      rw [h0F, h0G]
  exact (isClosed_eq hF hG).closure_subset_iff.mpr (fun y hy => hspan y hy) (hdense x)

private def weylOnCoh (m : ℝ) (h g : Lp ℂ 2 (onShellMeasure m)) : BosonicFockHilbert m :=
  Complex.exp (-((‖h‖ ^ 2 / 2 : ℝ) : ℂ) - ⟪I • h, g⟫_ℂ) • cohVec m (g + I • h)

private lemma inner_weylOnCoh (m : ℝ) (h g₁ g₂ : Lp ℂ 2 (onShellMeasure m)) :
    ⟪weylOnCoh m h g₁, weylOnCoh m h g₂⟫_ℂ = ⟪cohVec m g₁, cohVec m g₂⟫_ℂ := by
  unfold weylOnCoh
  rw [inner_smul_left, inner_smul_right, inner_cohVec, inner_cohVec, ← Complex.exp_conj,
    ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hnorm : ⟪h, h⟫_ℂ = ((‖h‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; simp
  have h1 : (starRingEnd ℂ) ⟪I • h, g₁⟫_ℂ = I * ⟪g₁, h⟫_ℂ := by
    rw [inner_smul_left, map_mul, Complex.conj_I, map_neg, Complex.conj_I, neg_neg, inner_conj_symm]
  have h2 : ⟪I • h, g₂⟫_ℂ = -I * ⟪h, g₂⟫_ℂ := by
    rw [inner_smul_left, Complex.conj_I]
  have h3 : ⟪g₁ + I • h, g₂ + I • h⟫_ℂ =
      ⟪g₁, g₂⟫_ℂ + I * ⟪g₁, h⟫_ℂ - I * ⟪h, g₂⟫_ℂ + ((‖h‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
      inner_smul_right, inner_smul_left, Complex.conj_I, hnorm]
    have hI2 : I * (-I * ((‖h‖ ^ 2 : ℝ) : ℂ)) = ((‖h‖ ^ 2 : ℝ) : ℂ) := by
      rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    rw [hI2]; ring
  rw [map_sub, map_neg, Complex.conj_ofReal, h1, h2, h3]; push_cast; ring

private def weylCLM {m : ℝ} (hm : 0 < m) (h : Lp ℂ 2 (onShellMeasure m)) :
    BosonicFockHilbert m →L[ℂ] BosonicFockHilbert m :=
  (extend_isometry_of_inner_eq (cohVec m) (weylOnCoh m h) (cohVec_range_dense hm) (inner_weylOnCoh m h)).choose

private lemma weylCLM_cohVec {m : ℝ} (hm : 0 < m) (h g : Lp ℂ 2 (onShellMeasure m)) :
    weylCLM hm h (cohVec m g) = weylOnCoh m h g :=
  (extend_isometry_of_inner_eq (cohVec m) (weylOnCoh m h) (cohVec_range_dense hm) (inner_weylOnCoh m h)).choose_spec.1 g

private lemma weylCLM_norm {m : ℝ} (hm : 0 < m) (h : Lp ℂ 2 (onShellMeasure m)) (Ψ : BosonicFockHilbert m) :
    ‖weylCLM hm h Ψ‖ = ‖Ψ‖ :=
  (extend_isometry_of_inner_eq (cohVec m) (weylOnCoh m h) (cohVec_range_dense hm) (inner_weylOnCoh m h)).choose_spec.2 Ψ

private lemma clm_comp_eq_smul_of_dense {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} {v : ι → E} (hdense : Dense (Submodule.span ℂ (Set.range v) : Set E))
    (A B C : E →L[ℂ] E) (a : ℂ) (hv : ∀ i, A (B (v i)) = a • C (v i)) (x : E) :
    A (B x) = a • C x :=
  eq_of_eq_on_dense_span hdense (F := fun y => A (B y)) (G := fun y => a • C y)
    (A.continuous.comp B.continuous) ((continuous_const_smul a).comp C.continuous)
    (fun _ _ => by rw [B.map_add, A.map_add]) (fun _ _ => by rw [B.map_smul, A.map_smul])
    (fun _ _ => by rw [C.map_add, smul_add]) (fun _ _ => by rw [C.map_smul, smul_comm]) hv x

private lemma linIso_comp_eq_of_dense {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} {v : ι → E} (hdense : Dense (Submodule.span ℂ (Set.range v) : Set E))
    (A B C D : E ≃ₗᵢ[ℂ] E) (hv : ∀ i, A (B (v i)) = C (D (v i))) (x : E) :
    A (B x) = C (D x) :=
  eq_of_eq_on_dense_span hdense (F := fun y => A (B y)) (G := fun y => C (D y))
    (A.continuous.comp B.continuous) (C.continuous.comp D.continuous)
    (fun _ _ => by rw [B.map_add, A.map_add]) (fun _ _ => by rw [B.map_smul, A.map_smul])
    (fun _ _ => by rw [D.map_add, C.map_add]) (fun _ _ => by rw [D.map_smul, C.map_smul]) hv x

private lemma antilinIso_comp_eq_of_dense {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} {v : ι → E} (hdense : Dense (Submodule.span ℂ (Set.range v) : Set E))
    (J : E ≃ₗᵢ⋆[ℂ] E) (B C : E ≃ₗᵢ[ℂ] E) (hv : ∀ i, J (B (v i)) = C (J (v i))) (x : E) :
    J (B x) = C (J x) :=
  eq_of_eq_on_dense_span_antilin hdense (F := fun y => J (B y)) (G := fun y => C (J y))
    (J.continuous.comp B.continuous) (C.continuous.comp J.continuous)
    (fun _ _ => by rw [B.map_add, J.map_add]) (fun _ _ => by rw [B.map_smul, J.map_smulₛₗ]; rfl)
    (fun _ _ => by rw [J.map_add, C.map_add]) (fun _ _ => by rw [J.map_smulₛₗ, C.map_smul]; rfl) hv x

private lemma exp_smul_exp_smul {E : Type*} [AddCommMonoid E] [Module ℂ E] (a b : ℂ) (x : E) :
    Complex.exp a • (Complex.exp b • x) = Complex.exp (a + b) • x := by
  rw [smul_smul, Complex.exp_add]

private lemma exp_neg_I_zero_smul {E : Type*} [AddCommMonoid E] [Module ℂ E] (x : E) :
    Complex.exp (-I * ((0 : ℝ) : ℂ)) • x = x := by
  simp

private lemma weylCLM_ccr {m : ℝ} (hm : 0 < m) (h₁ h₂ : Lp ℂ 2 (onShellMeasure m)) (Ψ : BosonicFockHilbert m) :
    weylCLM hm h₁ (weylCLM hm h₂ Ψ) =
      Complex.exp (-I * ((⟪h₁, h₂⟫_ℂ).im : ℂ)) • weylCLM hm (h₁ + h₂) Ψ := by
  refine clm_comp_eq_smul_of_dense (cohVec_range_dense hm) (weylCLM hm h₁) (weylCLM hm h₂)
    (weylCLM hm (h₁ + h₂)) (Complex.exp (-I * ((⟪h₁, h₂⟫_ℂ).im : ℂ))) (fun g => ?_) Ψ
  have hL : weylCLM hm h₁ (weylCLM hm h₂ (cohVec m g)) =
      Complex.exp ((-((‖h₂‖ ^ 2 / 2 : ℝ) : ℂ) - ⟪I • h₂, g⟫_ℂ) +
        (-((‖h₁‖ ^ 2 / 2 : ℝ) : ℂ) - ⟪I • h₁, g + I • h₂⟫_ℂ)) • cohVec m ((g + I • h₂) + I • h₁) :=
    ((congr_arg (weylCLM hm h₁) (weylCLM_cohVec hm h₂ g)).trans
      (((weylCLM hm h₁).map_smul _ _).trans
        (congr_arg (Complex.exp (-((‖h₂‖ ^ 2 / 2 : ℝ) : ℂ) - ⟪I • h₂, g⟫_ℂ) • ·)
          (weylCLM_cohVec hm h₁ (g + I • h₂))))).trans
      (exp_smul_exp_smul _ _ _)
  have hR : Complex.exp (-I * ((⟪h₁, h₂⟫_ℂ).im : ℂ)) • weylCLM hm (h₁ + h₂) (cohVec m g) =
      Complex.exp (-I * ((⟪h₁, h₂⟫_ℂ).im : ℂ) +
        (-((‖h₁ + h₂‖ ^ 2 / 2 : ℝ) : ℂ) - ⟪I • (h₁ + h₂), g⟫_ℂ)) • cohVec m (g + I • (h₁ + h₂)) :=
    (congr_arg (Complex.exp (-I * ((⟪h₁, h₂⟫_ℂ).im : ℂ)) • ·) (weylCLM_cohVec hm (h₁ + h₂) g)).trans
      (exp_smul_exp_smul _ _ _)
  have hexp : (-((‖h₂‖ ^ 2 / 2 : ℝ) : ℂ) - ⟪I • h₂, g⟫_ℂ) +
        (-((‖h₁‖ ^ 2 / 2 : ℝ) : ℂ) - ⟪I • h₁, g + I • h₂⟫_ℂ) =
      -I * ((⟪h₁, h₂⟫_ℂ).im : ℂ) + (-((‖h₁ + h₂‖ ^ 2 / 2 : ℝ) : ℂ) - ⟪I • (h₁ + h₂), g⟫_ℂ) := by
    have hnorm_add : ‖h₁ + h₂‖ ^ 2 = ‖h₁‖ ^ 2 + 2 * (⟪h₁, h₂⟫_ℂ).re + ‖h₂‖ ^ 2 := by
      have hre := congr_arg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (h₁ + h₂))
      rw [inner_add_left, inner_add_right, inner_add_right, inner_self_eq_norm_sq_to_K (𝕜 := ℂ) h₁,
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ) h₂, ← inner_conj_symm h₂ h₁] at hre
      simp only [Complex.add_re, Complex.conj_re, Complex.coe_algebraMap, ← Complex.ofReal_pow,
        Complex.ofReal_re] at hre
      linarith
    have hinner_ii : ⟪I • h₁, I • h₂⟫_ℂ = ⟪h₁, h₂⟫_ℂ := by
      rw [inner_smul_left, inner_smul_right, Complex.conj_I, ← mul_assoc]
      have : -I * I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
      rw [this, one_mul]
    rw [hnorm_add, inner_add_right, smul_add, inner_add_left, hinner_ii]
    have hreim : ⟪h₁, h₂⟫_ℂ = ((⟪h₁, h₂⟫_ℂ).re : ℂ) + ((⟪h₁, h₂⟫_ℂ).im : ℂ) * I :=
      (Complex.re_add_im ⟪h₁, h₂⟫_ℂ).symm
    conv_lhs => rw [hreim]
    push_cast; ring
  have harg : (g + I • h₂) + I • h₁ = g + I • (h₁ + h₂) := by rw [smul_add, add_assoc, add_comm (I • h₂)]
  exact hL.trans ((congr_arg₂ (fun z u => Complex.exp z • cohVec m u) hexp harg).trans hR.symm)

private lemma weylCLM_zero {m : ℝ} (hm : 0 < m) (Ψ : BosonicFockHilbert m) :
    weylCLM hm 0 Ψ = Ψ := by
  refine eq_of_eq_on_dense_span (cohVec_range_dense hm) (weylCLM hm 0).continuous continuous_id
    (fun x y => (weylCLM hm 0).map_add x y) (fun c x => (weylCLM hm 0).map_smul c x)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun g => ?_) Ψ
  rw [weylCLM_cohVec, weylOnCoh]; simp

/-! ### Section 2: Unitary Weyl Operators `weylOp hm h`, CCR, Covariance & Modular Action -/

/-- Bounded Weyl CCR unitary operator `W(h) : BosonicFockHilbert m ≃ₗᵢ[ℂ] BosonicFockHilbert m`. -/
def weylOp {m : ℝ} (hm : 0 < m) (h : Lp ℂ 2 (onShellMeasure m)) :
    BosonicFockHilbert m ≃ₗᵢ[ℂ] BosonicFockHilbert m where
  toFun := weylCLM hm h
  invFun := weylCLM hm (-h)
  map_add' := (weylCLM hm h).map_add
  map_smul' := (weylCLM hm h).map_smul
  left_inv Ψ := by
    have him0 : (⟪-h, h⟫_ℂ).im = 0 := by
      rw [inner_neg_left, inner_self_eq_norm_sq_to_K]
      simp [← Complex.ofReal_pow]
    exact (weylCLM_ccr hm (-h) h Ψ).trans
      ((congr_arg₂ (fun (z : ℝ) y => Complex.exp (-I * (z : ℂ)) • y) him0
        ((congr_arg (fun k => weylCLM hm k Ψ) (neg_add_cancel h)).trans (weylCLM_zero hm Ψ))).trans
        (exp_neg_I_zero_smul Ψ))
  right_inv Ψ := by
    have him0 : (⟪h, -h⟫_ℂ).im = 0 := by
      rw [inner_neg_right, inner_self_eq_norm_sq_to_K]
      simp [← Complex.ofReal_pow]
    exact (weylCLM_ccr hm h (-h) Ψ).trans
      ((congr_arg₂ (fun (z : ℝ) y => Complex.exp (-I * (z : ℂ)) • y) him0
        ((congr_arg (fun k => weylCLM hm k Ψ) (add_neg_cancel h)).trans (weylCLM_zero hm Ψ))).trans
        (exp_neg_I_zero_smul Ψ))
  norm_map' := weylCLM_norm hm h

lemma weylOp_cohVec {m : ℝ} (hm : 0 < m) (h g : Lp ℂ 2 (onShellMeasure m)) :
    weylOp hm h (cohVec m g) =
      Complex.exp (-((‖h‖ ^ 2 / 2 : ℝ) : ℂ) - ⟪I • h, g⟫_ℂ) • cohVec m (g + I • h) :=
  weylCLM_cohVec hm h g

lemma weylOp_vac {m : ℝ} (hm : 0 < m) (h : Lp ℂ 2 (onShellMeasure m)) :
    weylOp hm h (bosonicFockVac m) = Complex.exp (-((‖h‖ ^ 2 / 2 : ℝ) : ℂ)) • cohVec m (I • h) := by
  rw [← cohVec_zero m, weylOp_cohVec]; simp

theorem weylOp_ccr {m : ℝ} (hm : 0 < m) (h₁ h₂ : Lp ℂ 2 (onShellMeasure m)) (Ψ : BosonicFockHilbert m) :
    weylOp hm h₁ (weylOp hm h₂ Ψ) =
      Complex.exp (-I * ((⟪h₁, h₂⟫_ℂ).im : ℂ)) • weylOp hm (h₁ + h₂) Ψ :=
  weylCLM_ccr hm h₁ h₂ Ψ

lemma weylOp_zero {m : ℝ} (hm : 0 < m) (Ψ : BosonicFockHilbert m) :
    weylOp hm 0 Ψ = Ψ := weylCLM_zero hm Ψ

lemma weylOp_symm {m : ℝ} (hm : 0 < m) (h : Lp ℂ 2 (onShellMeasure m)) (Ψ : BosonicFockHilbert m) :
    (weylOp hm h).symm Ψ = weylOp hm (-h) Ψ := rfl

lemma weylOp_adj {m : ℝ} (hm : 0 < m) (h : Lp ℂ 2 (onShellMeasure m)) (Ψ Φ : BosonicFockHilbert m) :
    ⟪weylOp hm h Ψ, Φ⟫_ℂ = ⟪Ψ, weylOp hm (-h) Φ⟫_ℂ := by
  conv_lhs => rw [← (weylOp hm h).right_inv Φ]
  exact (weylOp hm h).inner_map_map Ψ (weylOp hm (-h) Φ)

theorem weylOp_comm_of_im_zero {m : ℝ} (hm : 0 < m) {h₁ h₂ : Lp ℂ 2 (onShellMeasure m)}
    (him : (⟪h₁, h₂⟫_ℂ).im = 0) (Ψ : BosonicFockHilbert m) :
    weylOp hm h₁ (weylOp hm h₂ Ψ) = weylOp hm h₂ (weylOp hm h₁ Ψ) := by
  have him2 : (⟪h₂, h₁⟫_ℂ).im = 0 := by rw [← inner_conj_symm h₂ h₁, Complex.conj_im, him, neg_zero]
  exact (weylOp_ccr hm h₁ h₂ Ψ).trans
    ((congr_arg₂ (fun (z : ℝ) k => Complex.exp (-I * (z : ℂ)) • weylOp hm k Ψ) (him.trans him2.symm)
      (add_comm h₁ h₂)).trans (weylOp_ccr hm h₂ h₁ Ψ).symm)

/-- **Boost Covariance of Weyl Unitaries:** `U(Λ₁(t)) W(h) U(Λ₁(-t)) = W(u(Λ₁(t)) h)`. -/
theorem boostFock_weylOp {m : ℝ} (hm : 0 < m) (t : ℝ) (h : Lp ℂ 2 (onShellMeasure m))
    (Ψ : BosonicFockHilbert m) :
    boostFock hm t (weylOp hm h Ψ) = weylOp hm (boostOneParticle hm t h) (boostFock hm t Ψ) := by
  refine linIso_comp_eq_of_dense (cohVec_range_dense hm) (boostFock hm t) (weylOp hm h)
    (weylOp hm (boostOneParticle hm t h)) (boostFock hm t) (fun g => ?_) Ψ
  have hcoef : -((‖h‖ ^ 2 / 2 : ℝ) : ℂ) - ⟪I • h, g⟫_ℂ =
      -((‖boostOneParticle hm t h‖ ^ 2 / 2 : ℝ) : ℂ) - ⟪I • boostOneParticle hm t h, boostOneParticle hm t g⟫_ℂ := by
    rw [(boostOneParticle hm t).norm_map, ← (boostOneParticle hm t).inner_map_map, map_smul]
  have harg : boostOneParticle hm t (g + I • h) = boostOneParticle hm t g + I • boostOneParticle hm t h := by
    rw [map_add, map_smul]
  exact ((congr_arg (boostFock hm t) (weylOp_cohVec hm h g)).trans
    (((boostFock hm t).map_smul _ _).trans
      (congr_arg₂ (fun z v => Complex.exp z • v) hcoef
        ((boostFock_cohVec hm t _).trans (congr_arg (cohVec m) harg))))).trans
    ((congr_arg (weylOp hm (boostOneParticle hm t h)) (boostFock_cohVec hm t g)).trans
      (weylOp_cohVec hm (boostOneParticle hm t h) (boostOneParticle hm t g))).symm

/-- **Wedge-Conjugation Covariance of Weyl Unitaries:** `J W(h) J = W(-j₁ h)`. -/
theorem wedgeConjFock_weylOp {m : ℝ} (hm : 0 < m) (h : Lp ℂ 2 (onShellMeasure m))
    (Ψ : BosonicFockHilbert m) :
    wedgeConjFock hm (weylOp hm h Ψ) = weylOp hm (-wedgeConjOneParticle hm h) (wedgeConjFock hm Ψ) := by
  refine antilinIso_comp_eq_of_dense (cohVec_range_dense hm) (wedgeConjFock hm) (weylOp hm h)
    (weylOp hm (-wedgeConjOneParticle hm h)) (fun g => ?_) Ψ
  have hcoef : (starRingEnd ℂ) (Complex.exp (-((‖h‖ ^ 2 / 2 : ℝ) : ℂ) - ⟪I • h, g⟫_ℂ)) =
      Complex.exp (-((‖-wedgeConjOneParticle hm h‖ ^ 2 / 2 : ℝ) : ℂ) -
        ⟪I • (-wedgeConjOneParticle hm h), wedgeConjOneParticle hm g⟫_ℂ) := by
    rw [← Complex.exp_conj, norm_neg, (wedgeConjOneParticle hm).norm_map]
    congr 1; simp only [map_sub, map_neg, Complex.conj_ofReal, inner_conj_symm]
    rw [← wedgeConjOneParticle_inner hm (I • h) g, map_smulₛₗ, Complex.conj_I, neg_smul, smul_neg]
  have harg : wedgeConjOneParticle hm (g + I • h) =
      wedgeConjOneParticle hm g + I • (-wedgeConjOneParticle hm h) := by
    rw [map_add, map_smulₛₗ, Complex.conj_I, neg_smul, smul_neg]
  exact ((congr_arg (wedgeConjFock hm) (weylOp_cohVec hm h g)).trans
    (((wedgeConjFock hm).map_smulₛₗ _ _).trans
      (congr_arg₂ (· • ·) hcoef ((wedgeConjFock_cohVec hm _).trans (congr_arg (cohVec m) harg))))).trans
    ((congr_arg (weylOp hm (-wedgeConjOneParticle hm h)) (wedgeConjFock_cohVec hm g)).trans
      (weylOp_cohVec hm (-wedgeConjOneParticle hm h) (wedgeConjOneParticle hm g))).symm

private lemma weyl_deltaHalf_transport {m : ℝ} (hm : 0 < m)
    {x x' y y' : BosonicFockHilbert m} (hx : x = x') (hy : y = y')
    (h : ∃ hd : x' ∈ fockDeltaHalfDomain hm,
      wedgeConjFock hm (fockDeltaHalf hm ⟨x', hd⟩) = y') :
    ∃ hd : x ∈ fockDeltaHalfDomain hm,
      wedgeConjFock hm (fockDeltaHalf hm ⟨x, hd⟩) = y := by
  subst hx; subst hy; exact h

private lemma weyl_deltaInvHalf_transport {m : ℝ} (hm : 0 < m)
    {x x' y y' : BosonicFockHilbert m} (hx : x = x') (hy : y = y')
    (h : ∃ hd : x' ∈ fockDeltaInvHalfDomain hm,
      wedgeConjFock hm (fockDeltaInvHalf hm ⟨x', hd⟩) = y') :
    ∃ hd : x ∈ fockDeltaInvHalfDomain hm,
      wedgeConjFock hm (fockDeltaInvHalf hm ⟨x, hd⟩) = y := by
  subst hx; subst hy; exact h

private lemma weyl_deltaHalf_smul {m : ℝ} (hm : 0 < m) (c : ℂ) {x y : BosonicFockHilbert m}
    (h : ∃ hx : x ∈ fockDeltaHalfDomain hm, wedgeConjFock hm (fockDeltaHalf hm ⟨x, hx⟩) = y) :
    ∃ hsm : c • x ∈ fockDeltaHalfDomain hm,
      wedgeConjFock hm (fockDeltaHalf hm ⟨c • x, hsm⟩) = (starRingEnd ℂ) c • y :=
  h.elim fun hx heq => ⟨(fockDeltaHalfDomain hm).smul_mem c hx,
    ((congr_arg (wedgeConjFock hm) ((fockDeltaHalf hm).map_smul c ⟨x, hx⟩)).trans
      ((wedgeConjFock hm).map_smulₛₗ c _)).trans (congr_arg ((starRingEnd ℂ) c • ·) heq)⟩

private lemma weyl_deltaInvHalf_of_wedgeConj {m : ℝ} (hm : 0 < m) {x y : BosonicFockHilbert m}
    (h : ∃ hx : x ∈ fockDeltaHalfDomain hm, wedgeConjFock hm (fockDeltaHalf hm ⟨x, hx⟩) = y) :
    ∃ hJ : wedgeConjFock hm x ∈ fockDeltaInvHalfDomain hm,
      wedgeConjFock hm (fockDeltaInvHalf hm ⟨wedgeConjFock hm x, hJ⟩) = wedgeConjFock hm y :=
  h.elim fun hx heq => ⟨wedgeConjFock_mem_deltaInvHalfDomain hm hx,
    (congr_arg (wedgeConjFock hm) (wedgeConjFock_deltaHalf_eq hm ⟨x, hx⟩).symm).trans
      (congr_arg (wedgeConjFock hm) heq)⟩

/-- **Exact Action of `J · Δ^{1/2}` on Right-Wedge Weyl States:**
For every `h ∈ K(W_R)`, `W(h) Ω ∈ dom(Δ^{1/2})` and `J (Δ^{1/2} (W(h) Ω)) = W(-h) Ω = W(h)* Ω`. -/
theorem weylOp_vac_mem_deltaHalfDomain {m : ℝ} (hm : 0 < m)
    {h : Lp ℂ 2 (onShellMeasure m)} (hh : h ∈ wedgeRealSubspace hm) :
    ∃ hdom : weylOp hm h (bosonicFockVac m) ∈ fockDeltaHalfDomain hm,
      wedgeConjFock hm (fockDeltaHalf hm ⟨weylOp hm h (bosonicFockVac m), hdom⟩) =
        weylOp hm (-h) (bosonicFockVac m) := by
  have hbw : h ∈ bwFixedSubspace hm := (wedgeRealSubspace_eq_bwFixedSubspace hm) ▸ hh
  rcases hbw with ⟨hhd, hheq⟩
  have hih : I • h ∈ deltaOneHalfDomain hm := (deltaOneHalfDomain hm).smul_mem I hhd
  have hδsm : deltaOneHalf hm ⟨I • h, hih⟩ = I • deltaOneHalf hm ⟨h, hhd⟩ := by
    have : (⟨I • h, hih⟩ : deltaOneHalfDomain hm) = I • ⟨h, hhd⟩ := rfl
    rw [this, map_smul]
  have harg : wedgeConjOneParticle hm (deltaOneHalf hm ⟨I • h, hih⟩) = I • (-h) := by
    rw [hδsm, map_smulₛₗ, Complex.conj_I, hheq, neg_smul, smul_neg]
  have hcoef : (starRingEnd ℂ) (Complex.exp (-((‖h‖ ^ 2 / 2 : ℝ) : ℂ))) =
      Complex.exp (-((‖-h‖ ^ 2 / 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_conj, map_neg, Complex.conj_ofReal, norm_neg]
  have hcoh : ∃ hcoh_d : cohVec m (I • h) ∈ fockDeltaHalfDomain hm,
      wedgeConjFock hm (fockDeltaHalf hm ⟨cohVec m (I • h), hcoh_d⟩) = cohVec m (I • (-h)) :=
    (cohVec_mem_deltaHalfDomain hm ⟨I • h, hih⟩).elim fun hcoh_d hcoh_eq =>
      ⟨hcoh_d, (congr_arg (wedgeConjFock hm) hcoh_eq).trans ((wedgeConjFock_cohVec hm _).trans (congr_arg (cohVec m) harg))⟩
  have hrhs : weylOp hm (-h) (bosonicFockVac m) =
      (starRingEnd ℂ) (Complex.exp (-((‖h‖ ^ 2 / 2 : ℝ) : ℂ))) • cohVec m (I • (-h)) :=
    (weylOp_vac hm (-h)).trans (congr_arg (· • cohVec m (I • (-h))) hcoef.symm)
  exact weyl_deltaHalf_transport hm (weylOp_vac hm h) hrhs (weyl_deltaHalf_smul hm _ hcoh)

/-- **Exact Action of `J · Δ^{-1/2}` on Left-Wedge Weyl States:**
For every `h ∈ K(W_L)`, `W(h) Ω ∈ dom(Δ^{-1/2})` and `J (Δ^{-1/2} (W(h) Ω)) = W(-h) Ω = W(h)* Ω`. -/
theorem weylOp_vac_mem_deltaInvHalfDomain {m : ℝ} (hm : 0 < m)
    {h : Lp ℂ 2 (onShellMeasure m)} (hh : h ∈ leftWedgeRealSubspace hm) :
    ∃ hdom : weylOp hm h (bosonicFockVac m) ∈ fockDeltaInvHalfDomain hm,
      wedgeConjFock hm (fockDeltaInvHalf hm ⟨weylOp hm h (bosonicFockVac m), hdom⟩) =
        weylOp hm (-h) (bosonicFockVac m) := by
  have hR : -wedgeConjOneParticle hm h ∈ wedgeRealSubspace hm := by
    have h1 : wedgeConjOneParticle hm h ∈ wedgeRealSubspace hm :=
      (wedgeConjOneParticle_mem_left_iff hm (wedgeConjOneParticle hm h)).mp
        (by simpa [wedgeConjOneParticle_involutive] using hh)
    exact (wedgeRealSubspace hm).neg_mem h1
  have harg1 : -wedgeConjOneParticle hm (-wedgeConjOneParticle hm h) = h := by
    rw [map_neg, neg_neg, wedgeConjOneParticle_involutive]
  have harg2 : -wedgeConjOneParticle hm (-(-wedgeConjOneParticle hm h)) = -h := by
    rw [neg_neg, wedgeConjOneParticle_involutive]
  have hJw : weylOp hm h (bosonicFockVac m) =
      wedgeConjFock hm (weylOp hm (-wedgeConjOneParticle hm h) (bosonicFockVac m)) :=
    ((wedgeConjFock_weylOp hm (-wedgeConjOneParticle hm h) (bosonicFockVac m)).trans
      (congr_arg₂ (fun k v => weylOp hm k v) harg1 (wedgeConjFock_vac hm))).symm
  have hJwNeg : weylOp hm (-h) (bosonicFockVac m) =
      wedgeConjFock hm (weylOp hm (-(-wedgeConjOneParticle hm h)) (bosonicFockVac m)) :=
    ((wedgeConjFock_weylOp hm (-(-wedgeConjOneParticle hm h)) (bosonicFockVac m)).trans
      (congr_arg₂ (fun k v => weylOp hm k v) harg2 (wedgeConjFock_vac hm))).symm
  exact weyl_deltaInvHalf_transport hm hJw hJwNeg
    (weyl_deltaInvHalf_of_wedgeConj hm (weylOp_vac_mem_deltaHalfDomain hm hR))

end
end SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
