/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Lie.CompactLieGeneralHaarSchur

/-!
# General Compact Lie Group Unconditional Mathlib Haar–Weyl Integration & Master Theorem

Builds on `CompactLieBurnsideBrauerBase`, `CompactLieBurnsideBrauerIrreps`, and
`CompactLieGeneralHaarSchur` to deliver the complete rank-independent Step-2 Haar–Weyl engine:
1. **Normalized `r`-dimensional Weyl Torus Integral** `weylTorusIntegral` with linearity and
   rank-independent sup-norm bound `norm_weylTorusIntegral_le`.
2. **Unconditional General Mathlib Haar–Weyl Integration** (`compact_lie_haar_weyl_integration`):
   for ANY compact topological group `(G, μ)` with maximal-torus conjugacy, class characters matching
   orthonormal torus Weyl characters, and Stone–Weierstrass uniform approximation on `Tʳ`,
   `∫ g : G, f g ∂μ = weylTorusIntegral r c_W W_denom (fun θ => f (torus θ))`.
3. **One-Stop End-to-End Master Theorem** (`compact_lie_burnside_brauer_haar_weyl_master`):
   fuses Burnside–Brauer all-weight irrep existence (`W_lam ⊆ TensorPowSpace ι k`), all-weight
   Mathlib Haar–Schur character orthogonality, and unconditional Mathlib Haar–Weyl integration.
4. **Concrete Non-Vacuity Check** (`compact_lie_general_engine_nonvacuity`) on `U(2)` / `SU(2)`.
-/

namespace EverythingIsALie.Lie.CompactLieGeneralHaar

open scoped Matrix BigOperators
open LieAlgebra LieModule Module MeasureTheory EverythingIsALie.Lie
noncomputable section

/-! ### 1. Rank-Independent Weyl Torus Integral and Sup-Norm Bound -/

/-- Normalized `r`-dimensional Weyl torus integral `(1 / c_W) * torusIntegral r (f * W_denom)`. -/
def weylTorusIntegral (r : ℕ) (c_W : ℝ) (W_denom : (Fin r → ℝ) → ℝ) (f : (Fin r → ℝ) → ℂ) : ℂ :=
  ((1 : ℂ) / (c_W : ℂ)) * torusIntegral r (fun θ => f θ * (W_denom θ : ℂ))

lemma weylTorusIntegral_zero (r : ℕ) (c_W : ℝ) (W_denom : (Fin r → ℝ) → ℝ) :
    weylTorusIntegral r c_W W_denom (fun _ => 0) = 0 := by
  simp [weylTorusIntegral, torusIntegral_zero_fun]

lemma weylTorusIntegral_const_mul (r : ℕ) (c_W : ℝ) (W_denom : (Fin r → ℝ) → ℝ) (c : ℂ) (f : (Fin r → ℝ) → ℂ) :
    weylTorusIntegral r c_W W_denom (fun θ => c * f θ) = c * weylTorusIntegral r c_W W_denom f := by
  unfold weylTorusIntegral; simp_rw [mul_assoc, torusIntegral_const_mul]; ring

lemma weylTorusIntegral_add (r : ℕ) (c_W : ℝ) {W_denom : (Fin r → ℝ) → ℝ} (hW : Continuous W_denom)
    {f g : (Fin r → ℝ) → ℂ} (hf : Continuous f) (hg : Continuous g) :
    weylTorusIntegral r c_W W_denom (fun θ => f θ + g θ) =
      weylTorusIntegral r c_W W_denom f + weylTorusIntegral r c_W W_denom g := by
  unfold weylTorusIntegral; simp_rw [add_mul]
  rw [torusIntegral_add r (f := fun θ => f θ * (W_denom θ : ℂ)) (g := fun θ => g θ * (W_denom θ : ℂ))
    (hf.mul (Complex.continuous_ofReal.comp hW)) (hg.mul (Complex.continuous_ofReal.comp hW)), mul_add]

lemma weylTorusIntegral_sub (r : ℕ) (c_W : ℝ) {W_denom : (Fin r → ℝ) → ℝ} (hW : Continuous W_denom)
    {f g : (Fin r → ℝ) → ℂ} (hf : Continuous f) (hg : Continuous g) :
    weylTorusIntegral r c_W W_denom (fun θ => f θ - g θ) =
      weylTorusIntegral r c_W W_denom f - weylTorusIntegral r c_W W_denom g := by
  rw [show (fun θ => f θ - g θ) = fun θ => f θ + (-1 : ℂ) * g θ from funext fun _ => by ring,
    weylTorusIntegral_add r c_W hW (f := f) (g := fun θ => (-1 : ℂ) * g θ) hf (continuous_const.mul hg),
    weylTorusIntegral_const_mul]; ring

lemma weylTorusIntegral_finset_sum {ι : Type*} (r : ℕ) (c_W : ℝ) {W_denom : (Fin r → ℝ) → ℝ}
    (hW : Continuous W_denom) (S : Finset ι) (f : ι → (Fin r → ℝ) → ℂ) (hf : ∀ i ∈ S, Continuous (f i)) :
    weylTorusIntegral r c_W W_denom (fun θ => ∑ i ∈ S, f i θ) = ∑ i ∈ S, weylTorusIntegral r c_W W_denom (f i) := by
  classical
  induction S using Finset.induction with
  | empty => simp [weylTorusIntegral_zero]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [weylTorusIntegral_add r c_W hW (hf a (Finset.mem_insert_self a s))
      (continuous_finsetSum s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- **Rank-Independent Sup-Norm Bound** for the normalized `r`-dimensional Weyl torus integral. -/
theorem norm_weylTorusIntegral_le (r : ℕ) {c_W : ℝ} (hcW : 0 < c_W)
    {W_denom : (Fin r → ℝ) → ℝ} (hW : Continuous W_denom) (hW_nn : ∀ θ, 0 ≤ W_denom θ)
    (hnorm1 : weylTorusIntegral r c_W W_denom (fun _ => 1) = 1)
    {g : (Fin r → ℝ) → ℂ} (hg : Continuous g) {C : ℝ} (hbound : ∀ θ, ‖g θ‖ ≤ C) :
    ‖weylTorusIntegral r c_W W_denom g‖ ≤ C := by
  have hW_int : torusIntegralReal r W_denom = c_W := by
    have hre := congrArg Complex.re (congrArg (fun z : ℂ => (c_W : ℂ) * z) hnorm1)
    simp only [weylTorusIntegral, one_mul, mul_one, ← mul_assoc,
      mul_one_div_cancel (Complex.ofReal_ne_zero.mpr hcW.ne')] at hre
    rw [torusIntegral_re_eq r (f := fun θ => (W_denom θ : ℂ)) (Complex.continuous_ofReal.comp hW)] at hre
    simpa using hre
  have hle : ‖torusIntegral r (fun θ => g θ * (W_denom θ : ℂ))‖ ≤ C * c_W := by
    calc ‖torusIntegral r (fun θ => g θ * (W_denom θ : ℂ))‖
        ≤ torusIntegralReal r (fun θ => C * W_denom θ) :=
          norm_torusIntegral_le r (hg.mul (Complex.continuous_ofReal.comp hW)) (continuous_const.mul hW) fun θ _ => by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW_nn θ)]
            exact mul_le_mul_of_nonneg_right (hbound θ) (hW_nn θ)
      _ = C * c_W := by rw [torusIntegralReal_const_mul, hW_int]
  rw [weylTorusIntegral, norm_mul, one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hcW.le]
  calc c_W⁻¹ * ‖torusIntegral r (fun θ => g θ * (W_denom θ : ℂ))‖
      ≤ c_W⁻¹ * (C * c_W) := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hcW.le)
    _ = C := by field_simp [hcW.ne']

/-! ### 2. Unconditional General Mathlib Haar–Weyl Integration and Master Theorem -/

/-- **Unconditional General Mathlib Haar–Weyl Integration Theorem:**
For ANY compact topological group `(G, μ)` with maximal-torus conjugacy, continuous class characters
`char lam` matching `weylChar lam` on `torus` whose Haar and Weyl integrals agree, and
Stone–Weierstrass uniform approximation on `Tʳ`, EVERY continuous conjugation-invariant function
`f : G → ℂ` satisfies `∫ g, f g ∂μ = weylTorusIntegral r c_W W_denom (f ∘ torus)`. -/
theorem compact_lie_haar_weyl_integration {r : ℕ} {G : Type*}
    [Group G] [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ]
    (torus : (Fin r → ℝ) → G) (htorus_cont : Continuous torus)
    (hconj : ∀ g : G, ∃ h : G, ∃ θ : Fin r → ℝ, h * g * h⁻¹ = torus θ)
    {c_W : ℝ} (hcW : 0 < c_W)
    (W_denom : (Fin r → ℝ) → ℝ) (hW_cont : Continuous W_denom) (hW_nn : ∀ θ, 0 ≤ W_denom θ)
    (hnorm1 : weylTorusIntegral r c_W W_denom (fun _ => 1) = 1)
    (weylChar : (Fin r → ℕ) → (Fin r → ℝ) → ℂ)
    (char : (Fin r → ℕ) → G → ℂ)
    (hchar_cont : ∀ lam, Continuous (char lam))
    (hchar_conj : ∀ lam g h, char lam (h * g * h⁻¹) = char lam g)
    (hchar_torus : ∀ lam θ, char lam (torus θ) = weylChar lam θ)
    (hchar_eq_int : ∀ lam, ∫ g : G, char lam g ∂μ = weylTorusIntegral r c_W W_denom (weylChar lam))
    (hdense : ∀ (f : G → ℂ), Continuous f → (∀ g h, f (h * g * h⁻¹) = f g) → ∀ ε > 0,
      ∃ (S : Finset (Fin r → ℕ)) (c : (Fin r → ℕ) → ℂ),
        ∀ θ : Fin r → ℝ, ‖f (torus θ) - ∑ lam ∈ S, c lam * weylChar lam θ‖ < ε)
    (f : G → ℂ) (hf_cont : Continuous f) (hf_class : ∀ g h, f (h * g * h⁻¹) = f g) :
    ∫ g : G, f g ∂μ = weylTorusIntegral r c_W W_denom (fun θ => f (torus θ)) := by
  apply sub_eq_zero.mp; apply norm_eq_zero.mp
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _); rw [zero_add]
  obtain ⟨S, c, happroxT⟩ := hdense f hf_cont hf_class (ε / 2) (half_pos hε)
  let h : G → ℂ := fun g => ∑ lam ∈ S, c lam * char lam g
  have hterm_cont : ∀ lam ∈ S, Continuous (fun g : G => c lam * char lam g) := fun lam _ => continuous_const.mul (hchar_cont lam)
  have hh_cont : Continuous h := continuous_finsetSum S hterm_cont
  have happroxG (g : G) : ‖f g - h g‖ < ε / 2 := by
    obtain ⟨u, θ, hu⟩ := hconj g
    have hf_eq : f g = f (torus θ) := by rw [← hu, hf_class]
    have hh_eq : h g = ∑ lam ∈ S, c lam * weylChar lam θ :=
      Finset.sum_congr rfl fun lam _ => by rw [← hchar_conj lam g u, hu, hchar_torus]
    rw [hf_eq, hh_eq]; exact happroxT θ
  have hf_int : Integrable f μ := hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh_int : Integrable h μ := hh_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h_eq : ∫ g : G, h g ∂μ = weylTorusIntegral r c_W W_denom (fun θ => h (torus θ)) := by
    rw [integral_finsetSum S fun lam hlam => (hterm_cont lam hlam).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
      weylTorusIntegral_finset_sum r c_W hW_cont S (fun lam θ => c lam * char lam (torus θ))
        (fun lam hlam => (hterm_cont lam hlam).comp htorus_cont)]
    exact Finset.sum_congr rfl fun lam _ => by
      simp_rw [hchar_torus lam]; rw [integral_const_mul, weylTorusIntegral_const_mul, hchar_eq_int lam]
  have hdiff : (∫ g : G, f g ∂μ) - weylTorusIntegral r c_W W_denom (fun θ => f (torus θ)) =
      (∫ g : G, (f g - h g) ∂μ) - weylTorusIntegral r c_W W_denom (fun θ => f (torus θ) - h (torus θ)) := by
    rw [integral_sub hf_int hh_int,
      weylTorusIntegral_sub r c_W hW_cont (f := fun θ => f (torus θ)) (g := fun θ => h (torus θ))
        (hf_cont.comp htorus_cont) (hh_cont.comp htorus_cont), h_eq]; ring
  rw [hdiff]
  have hH_le : ‖∫ g : G, (f g - h g) ∂μ‖ ≤ ε / 2 := by
    simpa [probReal_univ] using norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall fun g => (happroxG g).le)
  calc ‖(∫ g : G, (f g - h g) ∂μ) - weylTorusIntegral r c_W W_denom (fun θ => f (torus θ) - h (torus θ))‖
      ≤ ‖∫ g : G, (f g - h g) ∂μ‖ + ‖weylTorusIntegral r c_W W_denom (fun θ => f (torus θ) - h (torus θ))‖ := norm_sub_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hH_le (norm_weylTorusIntegral_le r hcW hW_cont hW_nn hnorm1
        ((hf_cont.sub hh_cont).comp htorus_cont) fun θ => (happroxG (torus θ)).le)
    _ = ε := add_halves ε

private lemma tensorPow_haar_schur_self_aux {G L ι : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [LieRing L] [LieAlgebra ℂ L] [Fintype ι] [DecidableEq ι]
    (μ : Measure G) [Measure.IsMulLeftInvariant μ] [IsProbabilityMeasure μ]
    (ρG : G →* Matrix.unitaryGroup ι ℂ) (hρG_cont : ∀ a b, Continuous fun g : G => (ρG g).1 a b)
    (ρL : L →ₗ[ℂ] Matrix ι ι ℂ) (hρL_lie : ∀ X Y, ρL ⁅X, Y⁆ = ρL X * ρL Y - ρL Y * ρL X)
    (hspan : Submodule.span ℂ {X : L | ∃ γ : ℝ → G, γ 0 = 1 ∧ (∀ s t, γ (s + t) = γ s * γ t) ∧
      ∀ a b, HasDerivAt (fun t : ℝ => (ρG (γ t)).1 a b) (ρL X a b) 0} = ⊤)
    (k : ℕ) :
    letI := tensorPowLieRingModule ρL hρL_lie k
    letI := tensorPowLieModule ρL hρL_lie k
    ∀ (W : LieSubmodule ℂ L (TensorPowSpace ι k)) [LieModule.IsIrreducible ℂ L W]
      (hW : ∀ g : G, ∀ v ∈ W.toSubmodule, Matrix.toEuclideanLin (tensorPowMat k (ρG g).1) v ∈ W.toSubmodule),
      ∫ g : G, star (LinearMap.trace ℂ W.toSubmodule (tensorPowSubRep ρG k W.toSubmodule hW g)) *
        LinearMap.trace ℂ W.toSubmodule (tensorPowSubRep ρG k W.toSubmodule hW g) ∂μ = 1 := by
  let _ := tensorPowLieRingModule ρL hρL_lie k; let _ := tensorPowLieModule ρL hρL_lie k
  intro W _ hW
  let eW : W.toSubmodule ≃ₗ[ℂ] W :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let eF := (Module.finBasis ℂ W.toSubmodule).equivFun
  have _ : Nontrivial (Fin (Module.finrank ℂ W.toSubmodule) → ℂ) := by
    by_contra hnt; rw [not_nontrivial_iff_subsingleton] at hnt
    have hsubW : Subsingleton W := (eW.symm.trans eF).injective.subsingleton
    exact (IsSimpleOrder.bot_ne_top (α := LieSubmodule ℂ L W)) (Subsingleton.elim _ _)
  simp_rw [← trace_conjSubRepToFin ρG k W.toSubmodule hW]
  exact compact_lie_haar_schur_self μ (conjSubRepToFin ρG k W.toSubmodule hW)
    (continuous_conjSubRepToFin ρG hρG_cont k W.toSubmodule hW)
    (fun g => by simp_rw [trace_conjSubRepToFin]; exact tensorPowSubRep_char_inv ρG k W.toSubmodule hW g)
    fun P hP => by
      let Psub : Module.End ℂ W.toSubmodule := eF.symm.conj P
      have hPsub : ∀ g : G, Psub.comp (tensorPowSubRep ρG k W.toSubmodule hW g) =
          (tensorPowSubRep ρG k W.toSubmodule hW g).comp Psub := fun g => LinearMap.ext fun v => by
        have hc : P (eF (tensorPowSubRep ρG k W.toSubmodule hW g (eF.symm (eF v)))) =
            eF (tensorPowSubRep ρG k W.toSubmodule hW g (eF.symm (P (eF v)))) :=
          LinearMap.congr_fun (hP g) (eF v)
        rw [eF.symm_apply_apply] at hc
        change eF.symm (P (eF (tensorPowSubRep ρG k W.toSubmodule hW g v))) =
          tensorPowSubRep ρG k W.toSubmodule hW g (eF.symm (P (eF v)))
        rw [hc, eF.symm_apply_apply]
      have hL := tensorPow_equivariant_lie_of_group ρG ρL hρL_lie hspan k k W W hW hW Psub hPsub
      let P' : Module.End ℂ W := eW.toLinearMap.comp (Psub.comp eW.symm.toLinearMap)
      obtain ⟨c, hc⟩ := lie_schur_self (W := W) P' fun Z v => Subtype.ext (hL Z (eW.symm v))
      refine ⟨c, LinearMap.ext fun x => ?_⟩
      have hv : Psub (eF.symm x) = c • eF.symm x := Subtype.ext (congrArg Subtype.val (LinearMap.congr_fun hc (eW (eF.symm x))))
      have := congrArg eF hv
      simpa [Psub, LinearEquiv.conj_apply] using this

private lemma tensorPow_haar_schur_ne_aux {G L ι : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [LieRing L] [LieAlgebra ℂ L] [Fintype ι] [DecidableEq ι]
    (μ : Measure G) [Measure.IsMulLeftInvariant μ] [IsProbabilityMeasure μ]
    (ρG : G →* Matrix.unitaryGroup ι ℂ) (hρG_cont : ∀ a b, Continuous fun g : G => (ρG g).1 a b)
    (ρL : L →ₗ[ℂ] Matrix ι ι ℂ) (hρL_lie : ∀ X Y, ρL ⁅X, Y⁆ = ρL X * ρL Y - ρL Y * ρL X)
    (hspan : Submodule.span ℂ {X : L | ∃ γ : ℝ → G, γ 0 = 1 ∧ (∀ s t, γ (s + t) = γ s * γ t) ∧
      ∀ a b, HasDerivAt (fun t : ℝ => (ρG (γ t)).1 a b) (ρL X a b) 0} = ⊤)
    (k₁ k₂ : ℕ) :
    letI := tensorPowLieRingModule ρL hρL_lie k₁
    letI := tensorPowLieModule ρL hρL_lie k₁
    letI := tensorPowLieRingModule ρL hρL_lie k₂
    letI := tensorPowLieModule ρL hρL_lie k₂
    ∀ (W₁ : LieSubmodule ℂ L (TensorPowSpace ι k₁)) [LieModule.IsIrreducible ℂ L W₁]
      (W₂ : LieSubmodule ℂ L (TensorPowSpace ι k₂)) [LieModule.IsIrreducible ℂ L W₂]
      (hW₁ : ∀ g : G, ∀ v ∈ W₁.toSubmodule, Matrix.toEuclideanLin (tensorPowMat k₁ (ρG g).1) v ∈ W₁.toSubmodule)
      (hW₂ : ∀ g : G, ∀ v ∈ W₂.toSubmodule, Matrix.toEuclideanLin (tensorPowMat k₂ (ρG g).1) v ∈ W₂.toSubmodule),
      (∃ g₀ : G, LinearMap.trace ℂ W₁.toSubmodule (tensorPowSubRep ρG k₁ W₁.toSubmodule hW₁ g₀) ≠
        LinearMap.trace ℂ W₂.toSubmodule (tensorPowSubRep ρG k₂ W₂.toSubmodule hW₂ g₀)) →
      ∫ g : G, star (LinearMap.trace ℂ W₁.toSubmodule (tensorPowSubRep ρG k₁ W₁.toSubmodule hW₁ g)) *
        LinearMap.trace ℂ W₂.toSubmodule (tensorPowSubRep ρG k₂ W₂.toSubmodule hW₂ g) ∂μ = 0 := by
  let _ := tensorPowLieRingModule ρL hρL_lie k₁; let _ := tensorPowLieModule ρL hρL_lie k₁
  let _ := tensorPowLieRingModule ρL hρL_lie k₂; let _ := tensorPowLieModule ρL hρL_lie k₂
  intro W₁ _ W₂ _ hW₁ hW₂ hdiff
  let eW₁ : W₁.toSubmodule ≃ₗ[ℂ] W₁ :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let eW₂ : W₂.toSubmodule ≃ₗ[ℂ] W₂ :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let eF₁ := (Module.finBasis ℂ W₁.toSubmodule).equivFun
  let eF₂ := (Module.finBasis ℂ W₂.toSubmodule).equivFun
  let ρ₁' : G → Module.End ℂ W₁ := fun g => eW₁.conj (tensorPowSubRep ρG k₁ W₁.toSubmodule hW₁ g)
  let ρ₂' : G → Module.End ℂ W₂ := fun g => eW₂.conj (tensorPowSubRep ρG k₂ W₂.toSubmodule hW₂ g)
  have hdiff' : ∃ g₀ : G, LinearMap.trace ℂ W₁ (ρ₁' g₀) ≠ LinearMap.trace ℂ W₂ (ρ₂' g₀) := by
    obtain ⟨g₀, hg₀⟩ := hdiff
    refine ⟨g₀, ?_⟩
    rw [show LinearMap.trace ℂ W₁ (ρ₁' g₀) = LinearMap.trace ℂ W₁.toSubmodule (tensorPowSubRep ρG k₁ W₁.toSubmodule hW₁ g₀) from
        LinearMap.trace_conj' _ eW₁,
      show LinearMap.trace ℂ W₂ (ρ₂' g₀) = LinearMap.trace ℂ W₂.toSubmodule (tensorPowSubRep ρG k₂ W₂.toSubmodule hW₂ g₀) from
        LinearMap.trace_conj' _ eW₂]
    exact hg₀
  simp_rw [← trace_conjSubRepToFin ρG k₁ W₁.toSubmodule hW₁, ← trace_conjSubRepToFin ρG k₂ W₂.toSubmodule hW₂]
  exact compact_lie_haar_schur_ne μ
    (conjSubRepToFin ρG k₁ W₁.toSubmodule hW₁) (continuous_conjSubRepToFin ρG hρG_cont k₁ W₁.toSubmodule hW₁)
    (fun g => by simp_rw [trace_conjSubRepToFin]; exact tensorPowSubRep_char_inv ρG k₁ W₁.toSubmodule hW₁ g)
    (conjSubRepToFin ρG k₂ W₂.toSubmodule hW₂) (continuous_conjSubRepToFin ρG hρG_cont k₂ W₂.toSubmodule hW₂)
    fun T hT => by
      let Tsub : W₁.toSubmodule →ₗ[ℂ] W₂.toSubmodule := eF₂.symm.toLinearMap.comp (T.comp eF₁.toLinearMap)
      have hTsub : ∀ g : G, Tsub.comp (tensorPowSubRep ρG k₁ W₁.toSubmodule hW₁ g) =
          (tensorPowSubRep ρG k₂ W₂.toSubmodule hW₂ g).comp Tsub := fun g => LinearMap.ext fun v => by
        have hc : T (eF₁ (tensorPowSubRep ρG k₁ W₁.toSubmodule hW₁ g (eF₁.symm (eF₁ v)))) =
            eF₂ (tensorPowSubRep ρG k₂ W₂.toSubmodule hW₂ g (eF₂.symm (T (eF₁ v)))) :=
          LinearMap.congr_fun (hT g) (eF₁ v)
        rw [eF₁.symm_apply_apply] at hc
        change eF₂.symm (T (eF₁ (tensorPowSubRep ρG k₁ W₁.toSubmodule hW₁ g v))) =
          tensorPowSubRep ρG k₂ W₂.toSubmodule hW₂ g (eF₂.symm (T (eF₁ v)))
        rw [hc, eF₂.symm_apply_apply]
      have hL := tensorPow_equivariant_lie_of_group ρG ρL hρL_lie hspan k₁ k₂ W₁ W₂ hW₁ hW₂ Tsub hTsub
      let T' : W₁ →ₗ[ℂ] W₂ := eW₂.toLinearMap.comp (Tsub.comp eW₁.symm.toLinearMap)
      have hT'0 : T' = 0 := lie_schur_ne (W₁ := W₁) (W₂ := W₂) ρ₁' ρ₂' T'
        (fun Z v => Subtype.ext (hL Z (eW₁.symm v)))
        (fun g => LinearMap.ext fun v => Subtype.ext (congrArg Subtype.val (LinearMap.congr_fun (hTsub g) (eW₁.symm v))))
        hdiff'
      refine LinearMap.ext fun x => ?_
      have hv : Tsub (eF₁.symm x) = 0 := Subtype.ext (congrArg Subtype.val (LinearMap.congr_fun hT'0 (eW₁ (eF₁.symm x))))
      have := congrArg eF₂ hv
      simpa [Tsub] using this

/-- **Master End-to-End Burnside–Brauer + Haar–Schur + Haar–Weyl Integration Theorem:**
For ANY compact connected matrix Lie group `(G, μ)` satisfying the standard faithful unitary
representation, `exp` surjectivity/tangent span, maximal-torus conjugacy, all-weight torus
orthonormality, Stone–Weierstrass density, and irreducible character classification hypotheses,
proves simultaneously:
1. Every dominant weight `lam : Fin r → ℕ` has a continuous conjugation-invariant irreducible unitary
   group character `char lam : G → ℂ` realized on an `L`-irreducible `G`-invariant unitary
   subrepresentation `W_lam ⊆ TensorPowSpace ι k` with `char lam (torus θ) = weylChar lam θ`;
2. All-weight Mathlib Haar–Schur character orthogonality `∫ star(char lam) * char mu ∂μ = δ_{lam, mu}`;
3. Unconditional Mathlib Haar–Weyl integration `∫ f ∂μ = weylTorusIntegral r c_W W_denom (f ∘ torus)`. -/
theorem compact_lie_burnside_brauer_haar_weyl_master {r : ℕ} {G L ι : Type*}
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [LieRing L] [LieAlgebra ℂ L] [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (μ : Measure G) [Measure.IsMulLeftInvariant μ] [IsProbabilityMeasure μ]
    (ρG : G →* Matrix.unitaryGroup ι ℂ) (hρG_cont : ∀ a b, Continuous fun g : G => (ρG g).1 a b)
    (hρG_faith : Function.Injective ρG) (hρG_real : ∀ g : G, ((ρG g).1.trace).im = 0)
    (ρL : L →ₗ[ℂ] Matrix ι ι ℂ) (hρL_lie : ∀ X Y, ρL ⁅X, Y⁆ = ρL X * ρL Y - ρL Y * ρL X)
    (hρL_star : ∀ X : L, ∃ Y : L, ρL Y = (ρL X)ᴴ)
    (hexp_gen : ∀ g : G, ∃ (γ : ℝ → G) (X : L), γ 0 = 1 ∧ (∀ s t, γ (s + t) = γ s * γ t) ∧
      γ 1 = g ∧ ∀ a b, HasDerivAt (fun t : ℝ => (ρG (γ t)).1 a b) (ρL X a b) 0)
    (hspan : Submodule.span ℂ {X : L | ∃ γ : ℝ → G, γ 0 = 1 ∧ (∀ s t, γ (s + t) = γ s * γ t) ∧
      ∀ a b, HasDerivAt (fun t : ℝ => (ρG (γ t)).1 a b) (ρL X a b) 0} = ⊤)
    (torus : (Fin r → ℝ) → G) (htorus_cont : Continuous torus) (htorus_zero : torus 0 = 1)
    (htorus_per : ∀ θ (k : Fin r → ℤ), torus (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = torus θ)
    (hconj : ∀ g : G, ∃ h : G, ∃ θ : Fin r → ℝ, h * g * h⁻¹ = torus θ)
    (W_denom : (Fin r → ℝ) → ℝ) (hW_cont : Continuous W_denom) (hW_nn : ∀ θ, 0 ≤ W_denom θ)
    (hW_per : ∀ θ (k : Fin r → ℤ), W_denom (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = W_denom θ)
    (hW_pos : ∀ δ : ℝ, 0 < δ → ∃ θ₀ : Fin r → ℝ, (∀ i, |θ₀ i| < δ) ∧ 0 < W_denom θ₀)
    {c_W : ℝ} (hcW_pos : 0 < c_W)
    (weylChar : (Fin r → ℕ) → (Fin r → ℝ) → ℂ)
    (hchar_zero : ∀ θ, weylChar 0 θ = 1)
    (hchar_cont : ∀ lam, Continuous (weylChar lam))
    (hchar_per : ∀ lam θ (k : Fin r → ℤ), weylChar lam (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = weylChar lam θ)
    (hchar_pos : ∀ lam, 0 < (weylChar lam 0).re)
    (hchar_ker : ∀ lam θ, torus θ = 1 → weylChar lam θ = weylChar lam 0)
    (hchar_ortho : ∀ lam mu : Fin r → ℕ,
      ((1 : ℂ) / (c_W : ℂ)) * torusIntegral r (fun θ => weylChar mu θ * star (weylChar lam θ) * (W_denom θ : ℂ)) =
        if mu = lam then 1 else 0)
    (hirrep_char : ∀ (k : ℕ), letI := tensorPowLieRingModule ρL hρL_lie k; letI := tensorPowLieModule ρL hρL_lie k;
      ∀ (W : LieSubmodule ℂ L (TensorPowSpace ι k)), LieModule.IsIrreducible ℂ L W →
        ∃ μ : Fin r → ℕ, ∀ θ : Fin r → ℝ,
          subTrace W.toSubmodule (Matrix.toEuclideanLin (tensorPowMat k (ρG (torus θ)).1)) = weylChar μ θ)
    (hdense : ∀ (f : G → ℂ), Continuous f → (∀ g h, f (h * g * h⁻¹) = f g) → ∀ ε > 0,
      ∃ (S : Finset (Fin r → ℕ)) (c : (Fin r → ℕ) → ℂ),
        ∀ θ : Fin r → ℝ, ‖f (torus θ) - ∑ lam ∈ S, c lam * weylChar lam θ‖ < ε) :
    ∃ (char : (Fin r → ℕ) → G → ℂ),
      (∀ lam, Continuous (char lam) ∧ (∀ g h, char lam (h * g * h⁻¹) = char lam g) ∧
        (∀ θ, char lam (torus θ) = weylChar lam θ)) ∧
      (∀ lam mu : Fin r → ℕ, ∫ g : G, star (char lam g) * char mu g ∂μ = if lam = mu then 1 else 0) ∧
      (∀ (f : G → ℂ), Continuous f → (∀ g h, f (h * g * h⁻¹) = f g) →
        ∫ g : G, f g ∂μ = weylTorusIntegral r c_W W_denom (fun θ => f (torus θ))) := by
  have hex (lam : Fin r → ℕ) := burnside_brauer_exists_irrep ρG hρG_cont hρG_faith hρG_real ρL hρL_lie
    hρL_star hexp_gen torus htorus_cont htorus_zero htorus_per W_denom hW_cont hW_nn hW_per hW_pos
    hcW_pos weylChar hchar_cont hchar_per hchar_pos hchar_ker hchar_ortho hirrep_char lam
  have hchoice : ∀ lam : Fin r → ℕ, ∃ (f : G → ℂ),
      Continuous f ∧ (∀ g h, f (h * g * h⁻¹) = f g) ∧ (∀ θ, f (torus θ) = weylChar lam θ) ∧
      ∃ (k : ℕ), letI := tensorPowLieRingModule ρL hρL_lie k; letI := tensorPowLieModule ρL hρL_lie k;
        ∃ (W : LieSubmodule ℂ L (TensorPowSpace ι k)) (_ : LieModule.IsIrreducible ℂ L W)
          (hW : ∀ g : G, ∀ v ∈ W.toSubmodule, Matrix.toEuclideanLin (tensorPowMat k (ρG g).1) v ∈ W.toSubmodule),
          ∀ g : G, f g = LinearMap.trace ℂ W.toSubmodule (tensorPowSubRep ρG k W.toSubmodule hW g) := fun lam => by
    obtain ⟨k, hrest⟩ := hex lam
    let _ := tensorPowLieRingModule ρL hρL_lie k; let _ := tensorPowLieModule ρL hρL_lie k
    obtain ⟨W, hWirr, hWG, hWtr⟩ := hrest
    let f : G → ℂ := fun g => LinearMap.trace ℂ W.toSubmodule (tensorPowSubRep ρG k W.toSubmodule hWG g)
    refine ⟨f, continuous_rep_char (W := Fin (Module.finrank ℂ W.toSubmodule) → ℂ)
        (fun g => conjSubRepToFin ρG k W.toSubmodule hWG g)
        (continuous_conjSubRepToFin ρG hρG_cont k W.toSubmodule hWG) |> fun hcont => by
          simpa [f, trace_conjSubRepToFin] using hcont,
      fun g h => rep_char_conj (tensorPowSubRep ρG k W.toSubmodule hWG) g h,
      fun θ => by
        have hst := hWtr θ
        rw [subTrace_eq_trace_restrict W.toSubmodule _ (hWG (torus θ))] at hst; exact hst,
      k, ?_⟩
    exact ⟨W, hWirr, hWG, fun _ => rfl⟩
  let char (lam : Fin r → ℕ) : G → ℂ := (hchoice lam).choose
  have hchar_props (lam : Fin r → ℕ) :
      Continuous (char lam) ∧ (∀ g h, char lam (h * g * h⁻¹) = char lam g) ∧
        (∀ θ, char lam (torus θ) = weylChar lam θ) :=
    ⟨(hchoice lam).choose_spec.1, (hchoice lam).choose_spec.2.1, (hchoice lam).choose_spec.2.2.1⟩
  have hortho (lam mu : Fin r → ℕ) :
      ∫ g : G, star (char lam g) * char mu g ∂μ = if lam = mu then 1 else 0 := by
    by_cases hlm : lam = mu
    · subst hlm; rw [if_pos rfl]
      obtain ⟨k, hrest⟩ := (hchoice lam).choose_spec.2.2.2
      let _ := tensorPowLieRingModule ρL hρL_lie k; let _ := tensorPowLieModule ρL hρL_lie k
      obtain ⟨W, hWirr, hW, hfeq⟩ := hrest
      rw [show char lam = fun g => LinearMap.trace ℂ W.toSubmodule (tensorPowSubRep ρG k W.toSubmodule hW g) from funext hfeq]
      exact tensorPow_haar_schur_self_aux μ ρG hρG_cont ρL hρL_lie hspan k W hW
    · rw [if_neg hlm]
      have hdiff_char : ∃ g₀ : G, char lam g₀ ≠ char mu g₀ := by
        by_contra hall; push Not at hall
        have htor (θ : Fin r → ℝ) : weylChar lam θ = weylChar mu θ := by
          rw [← (hchar_props lam).2.2 θ, ← (hchar_props mu).2.2 θ]; exact hall (torus θ)
        have h1 := hchar_ortho lam lam; have h2 := hchar_ortho lam mu
        simp_rw [← htor] at h2; rw [h1, if_pos rfl, if_neg (Ne.symm hlm)] at h2; exact one_ne_zero h2
      obtain ⟨k₁, hrest₁⟩ := (hchoice lam).choose_spec.2.2.2
      let _ := tensorPowLieRingModule ρL hρL_lie k₁; let _ := tensorPowLieModule ρL hρL_lie k₁
      obtain ⟨W₁, hW₁irr, hW₁, hf₁⟩ := hrest₁
      obtain ⟨k₂, hrest₂⟩ := (hchoice mu).choose_spec.2.2.2
      let _ := tensorPowLieRingModule ρL hρL_lie k₂; let _ := tensorPowLieModule ρL hρL_lie k₂
      obtain ⟨W₂, hW₂irr, hW₂, hf₂⟩ := hrest₂
      have hc₁ : char lam = fun g => LinearMap.trace ℂ W₁.toSubmodule (tensorPowSubRep ρG k₁ W₁.toSubmodule hW₁ g) := funext hf₁
      have hc₂ : char mu = fun g => LinearMap.trace ℂ W₂.toSubmodule (tensorPowSubRep ρG k₂ W₂.toSubmodule hW₂ g) := funext hf₂
      rw [hc₁, hc₂] at hdiff_char ⊢
      exact tensorPow_haar_schur_ne_aux μ ρG hρG_cont ρL hρL_lie hspan k₁ k₂ W₁ W₂ hW₁ hW₂ hdiff_char
  have hchar0_one (g : G) : char 0 g = 1 := by
    obtain ⟨h, θ, hh⟩ := hconj g; rw [← (hchar_props 0).2.1 g h, hh, (hchar_props 0).2.2 θ, hchar_zero θ]
  have hweyl_int (lam : Fin r → ℕ) : weylTorusIntegral r c_W W_denom (weylChar lam) = if lam = 0 then 1 else 0 := by
    have h := hchar_ortho 0 lam; simp_rw [hchar_zero, star_one, mul_one] at h; exact h
  have hhaar_int (lam : Fin r → ℕ) : ∫ g : G, char lam g ∂μ = if lam = 0 then 1 else 0 := by
    have h := hortho 0 lam; simp_rw [hchar0_one, star_one, one_mul] at h; rw [h]
    by_cases h0 : lam = 0; · subst h0; simp
    · simp [h0, Ne.symm h0]
  have hnorm1 : weylTorusIntegral r c_W W_denom (fun _ => 1) = 1 := by
    rw [show (fun _ : Fin r → ℝ => (1 : ℂ)) = weylChar 0 from funext fun θ => (hchar_zero θ).symm]
    simpa using hweyl_int 0
  exact ⟨char, hchar_props, hortho, fun f hf_cont hf_class =>
    compact_lie_haar_weyl_integration μ torus htorus_cont hconj hcW_pos W_denom hW_cont hW_nn hnorm1
      weylChar char (fun l => (hchar_props l).1) (fun l => (hchar_props l).2.1) (fun l => (hchar_props l).2.2)
      (fun l => by rw [hhaar_int l, hweyl_int l]) hdense f hf_cont hf_class⟩

/-! ### 3. Concrete Non-Vacuity Check on `U(2)` and `SU(2)` -/

private def su2TorusU2 (θ : Fin 1 → ℝ) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.diagonal ![Complex.exp ((θ 0 : ℂ) * Complex.I), Complex.exp (-((θ 0 : ℂ) * Complex.I))], by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    ext i j; by_cases h : i = j
    · subst h; fin_cases i <;> simp [← Complex.exp_conj, ← Complex.exp_add]
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]⟩

private def su2WeylChar (n : ℕ) (θ : Fin 1 → ℝ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1), Complex.exp (((n : ℤ) - 2 * (j : ℤ) : ℂ) * (θ 0 : ℂ) * Complex.I)

/-- **Concrete Non-Vacuity Check:** verifies unitary trace rigidity on `U(2)`, realification
`U ⊕ Ū` on complex-traced `diag(i, 1) ∈ U(2)`, Kronecker power trace `Tr(U^{⊗ 3}) = (Tr U)^3`,
`burnside_brauer_pos_multiplicity` for all spins `n : ℕ` on `SU(2)`, and `weylTorusIntegral`
normalization (`c_W = 4π`, `W_denom θ = 4 sin²(θ₀)`). -/
theorem compact_lie_general_engine_nonvacuity :
    (∀ U : Matrix.unitaryGroup (Fin 2) ℂ, (U.1.trace).re = 2 ↔ U = 1) ∧
    (∃ U : Matrix.unitaryGroup (Fin 2) ℂ, (U.1.trace).im ≠ 0 ∧ (unitaryDirectSumConj U).1.trace = 2 ∧
      (tensorPowMat 3 U.1).trace = U.1.trace ^ 3) ∧
    (∀ n : ℕ, ∃ k : ℕ, torusIntegral 1 (fun θ =>
      (((su2TorusU2 θ).1.trace).re : ℂ) ^ k * star (su2WeylChar n θ) * ((4 * Real.sin (θ 0) ^ 2 : ℝ) : ℂ)) ≠ 0) ∧
    weylTorusIntegral 1 (4 * Real.pi) (fun θ => 4 * Real.sin (θ 0) ^ 2) (fun _ => 1) = 1 := by
  have h1 : ∀ U : Matrix.unitaryGroup (Fin 2) ℂ, (U.1.trace).re = 2 ↔ U = 1 := fun U => by
    simpa using unitary_re_trace_eq_card_iff U
  have h2 : ∃ U : Matrix.unitaryGroup (Fin 2) ℂ, (U.1.trace).im ≠ 0 ∧ (unitaryDirectSumConj U).1.trace = 2 ∧
      (tensorPowMat 3 U.1).trace = U.1.trace ^ 3 := by
    let U : Matrix.unitaryGroup (Fin 2) ℂ := ⟨Matrix.diagonal ![Complex.I, 1], by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      ext i j; by_cases h : i = j
      · subst h; fin_cases i <;> simp
      · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]⟩
    have htr : U.1.trace = Complex.I + 1 := by simp [U, Matrix.trace, Fin.sum_univ_two]
    exact ⟨U, by simp [htr], by rw [trace_unitaryDirectSumConj, htr]; norm_num, trace_tensorPowMat 3 U.1⟩
  have h3 (n : ℕ) : ∃ k : ℕ, torusIntegral 1 (fun θ =>
      (((su2TorusU2 θ).1.trace).re : ℂ) ^ k * star (su2WeylChar n θ) * ((4 * Real.sin (θ 0) ^ 2 : ℝ) : ℂ)) ≠ 0 := by
    have hcontT : Continuous su2TorusU2 := continuous_induced_rng.mpr <| continuous_pi fun i => continuous_pi fun j => by
      by_cases h : i = j
      · subst h; fin_cases i <;> simp [su2TorusU2] <;> fun_prop
      · simp [su2TorusU2, Matrix.diagonal_apply_ne _ h]; exact continuous_const
    have hT0 : su2TorusU2 0 = 1 := Subtype.ext <| by
      ext i j; by_cases h : i = j
      · subst h; fin_cases i <;> simp [su2TorusU2]
      · simp [su2TorusU2, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
    have hTper (θ : Fin 1 → ℝ) (k : Fin 1 → ℤ) : su2TorusU2 (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = su2TorusU2 θ :=
      Subtype.ext <| by
        ext i j; by_cases h : i = j
        · subst h; fin_cases i
          · simp only [su2TorusU2, Matrix.diagonal_apply_eq]; change Complex.exp _ = Complex.exp _
            push_cast; rw [add_mul, Complex.exp_add,
              show 2 * (Real.pi : ℂ) * (k 0 : ℂ) * Complex.I = (k 0 : ℂ) * (2 * Real.pi * Complex.I) by ring,
              Complex.exp_int_mul_two_pi_mul_I, mul_one]
          · simp only [su2TorusU2, Matrix.diagonal_apply_eq]; change Complex.exp _ = Complex.exp _
            push_cast; rw [add_mul, neg_add, Complex.exp_add,
              show -(2 * (Real.pi : ℂ) * (k 0 : ℂ) * Complex.I) = ((-k 0 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
              Complex.exp_int_mul_two_pi_mul_I, mul_one]
        · simp [su2TorusU2, Matrix.diagonal_apply_ne _ h]
    have hχ_ker (θ : Fin 1 → ℝ) (hθ : su2TorusU2 θ = 1) : su2WeylChar n θ = su2WeylChar n 0 := by
      have hexp1 : Complex.exp ((θ 0 : ℂ) * Complex.I) = 1 := by
        simpa [su2TorusU2] using congrFun (congrFun (congrArg Subtype.val hθ) 0) 0
      unfold su2WeylChar; refine Finset.sum_congr rfl fun j _ => ?_
      rw [show ((n : ℤ) - 2 * (j : ℤ) : ℂ) * (θ 0 : ℂ) * Complex.I = ((n : ℤ) - 2 * (j : ℤ) : ℤ) * ((θ 0 : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_int_mul, hexp1, one_zpow]; simp
    exact burnside_brauer_pos_multiplicity su2TorusU2 hcontT hT0 hTper
      (fun U : Matrix.unitaryGroup (Fin 2) ℂ => (U.1.trace).re)
      (Complex.continuous_re.comp (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp ((continuous_apply i).comp continuous_subtype_val))))
      (by norm_num : (0 : ℝ) < 2) (fun U => by simpa using unitary_re_trace_bounds U) h1
      (fun θ => 4 * Real.sin (θ 0) ^ 2) (by fun_prop) (fun θ => by positivity)
      (fun θ k => by
        have hs : Real.sin (θ 0 + 2 * Real.pi * (k 0 : ℝ)) = Real.sin (θ 0) := by
          rw [mul_comm (2 * Real.pi)]; exact Real.sin_add_int_mul_two_pi (θ 0) (k 0)
        simp [hs])
      (fun δ hδ => ⟨fun _ => min (δ / 2) (Real.pi / 2), fun i => by
        rw [Fin.eq_zero i, abs_of_pos (lt_min (half_pos hδ) (by positivity))]; exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ),
        by have hpos : 0 < Real.sin (min (δ / 2) (Real.pi / 2)) :=
            Real.sin_pos_of_pos_of_lt_pi (lt_min (half_pos hδ) (by positivity))
              (lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos]))
           positivity⟩)
      (su2WeylChar n) (continuous_finsetSum _ fun _ _ => Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply 0))).mul continuous_const))
      (fun θ k => Finset.sum_congr rfl fun j _ => by
        push_cast; rw [mul_add, add_mul, Complex.exp_add,
          show ((n : ℂ) - 2 * (j : ℂ)) * (2 * (Real.pi : ℂ) * (k 0 : ℂ)) * Complex.I =
            ((((n : ℤ) - 2 * (j : ℤ)) * k 0 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_int_mul_two_pi_mul_I, mul_one])
      (by simp [su2WeylChar]; positivity) hχ_ker
  have h4 : weylTorusIntegral 1 (4 * Real.pi) (fun θ => 4 * Real.sin (θ 0) ^ 2) (fun _ => 1) = 1 := by
    have htrig (θ : Fin 1 → ℝ) : ((4 * Real.sin (θ 0) ^ 2 : ℝ) : ℂ) =
        (2 : ℂ) * torusChar 1 ![0] θ + (-1 : ℂ) * torusChar 1 ![2] θ + (-1 : ℂ) * torusChar 1 ![-2] θ := by
      have h2Isin : (2 * Complex.I) * (Real.sin (θ 0) : ℂ) =
          Complex.exp ((θ 0 : ℂ) * Complex.I) - Complex.exp (-((θ 0 : ℂ) * Complex.I)) := by
        rw [Complex.ofReal_sin, Complex.sin, neg_mul]
        linear_combination (Complex.exp (-((θ 0 : ℂ) * Complex.I)) - Complex.exp ((θ 0 : ℂ) * Complex.I)) * Complex.I_sq
      have he2 : Complex.exp ((2 : ℂ) * (θ 0 : ℂ) * Complex.I) = Complex.exp ((θ 0 : ℂ) * Complex.I) ^ 2 := by
        rw [sq, ← Complex.exp_add]; congr 1; ring
      have hem2 : Complex.exp ((-2 : ℂ) * (θ 0 : ℂ) * Complex.I) = Complex.exp (-((θ 0 : ℂ) * Complex.I)) ^ 2 := by
        rw [sq, ← Complex.exp_add]; congr 1; ring
      have hmul : Complex.exp ((θ 0 : ℂ) * Complex.I) * Complex.exp (-((θ 0 : ℂ) * Complex.I)) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      have hsq := congrArg (fun z : ℂ => -z ^ 2) h2Isin
      simp only [torusChar, Fin.prod_univ_one, Matrix.cons_val_zero, Int.cast_zero, Int.cast_ofNat, Int.cast_neg,
        zero_mul, Complex.exp_zero, mul_one, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow, he2, hem2]
      linear_combination hsq + 4 * (Real.sin (θ 0) : ℂ) ^ 2 * Complex.I_sq + 2 * hmul
    unfold weylTorusIntegral; simp_rw [one_mul, htrig]
    rw [torusIntegral_add 1
        (f := fun θ => (2 : ℂ) * torusChar 1 ![0] θ + (-1 : ℂ) * torusChar 1 ![2] θ)
        (g := fun θ => (-1 : ℂ) * torusChar 1 ![-2] θ)
        ((continuous_const.mul (continuous_torusChar 1 ![0])).add (continuous_const.mul (continuous_torusChar 1 ![2])))
        (continuous_const.mul (continuous_torusChar 1 ![-2])),
      torusIntegral_add 1
        (f := fun θ => (2 : ℂ) * torusChar 1 ![0] θ)
        (g := fun θ => (-1 : ℂ) * torusChar 1 ![2] θ)
        (continuous_const.mul (continuous_torusChar 1 ![0])) (continuous_const.mul (continuous_torusChar 1 ![2])),
      torusIntegral_const_mul, torusIntegral_const_mul, torusIntegral_const_mul]
    have h0 : torusIntegral 1 (torusChar 1 ![0]) = (2 * Real.pi : ℂ) := by
      have hf := torusIntegral_fourier 1 ![0]
      rw [if_pos (funext fun i => by fin_cases i; rfl), pow_one] at hf; exact hf
    have h2' : torusIntegral 1 (torusChar 1 ![2]) = 0 := by
      have hf := torusIntegral_fourier 1 ![2]
      rw [if_neg (by intro h; have := congrFun h 0; norm_num at this)] at hf; exact hf
    have hm2 : torusIntegral 1 (torusChar 1 ![-2]) = 0 := by
      have hf := torusIntegral_fourier 1 ![-2]
      rw [if_neg (by intro h; have := congrFun h 0; norm_num at this)] at hf; exact hf
    rw [h0, h2', hm2]; push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]; ring
  exact ⟨h1, h2, h3, h4⟩

end
end EverythingIsALie.Lie.CompactLieGeneralHaar
