/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D.NonLocalWLCAnnihil4D
import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Strictly Non-Local 4D `StandardWightmanField4D` Construction (`Φ = (σ_z ⊗ φ, σ_x ⊗ φ)`)

Constructs the concrete 2-component bosonic scalar Wightman field `nonLocalWLCField hm` on the
doubled free-scalar Fock Hilbert space `WithLp 2 (BosonicFockHilbert m × BosonicFockHilbert m)`
(`m > 0`) with diagonal Poincaré representation `U₀ ⊕ U₀` and vacuum `(Ω₀, 0)`:
`Φ₀(f) = σ_z ⊗ φ(f)` and `Φ₁(f) = σ_x ⊗ φ(f)`.

Establishes all axioms of `StandardWightmanField4D trivialBosonSpinorRep2 (DoubleBosonicHilbert m)`,
including the SNAG forward-cone spectral condition on `H₀ ⊕ H₀` and global vacuum cyclicity via
`exists_pure_annihil_vac`.

Note: this direct-sum two-copy Fock witness does **not** have a unique translation-invariant vacuum
(its translation-invariant subspace is 2-dimensional, spanned by `(Ω₀, 0)` and `(0, Ω₀)`), which is
permitted because `StandardWightmanField4D` does not require vacuum uniqueness.
-/

namespace SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix InnerProductSpace

noncomputable section

/-! ### Section 1: Trivial 2-Component Bosonic Representation & Polymorphic `E ⊕ E` Helpers -/

/-- Trivial 2-component bosonic scalar representation `(0, 0) ⊕ (0, 0)` (`parity = 0`). -/
def trivialBosonSpinorRep2 : SpinorRep 2 where
  holoRep := { toFun := fun _ => 1, map_one' := rfl, map_mul' := fun _ _ => by simp }
  parity := 0
  adj_compat _ := by simp
  map_neg_one := by simp

lemma isHolomorphicSpinorRep_trivialBoson2 : IsHolomorphicSpinorRep trivialBosonSpinorRep2 :=
  ⟨fun _ _ => 1, fun _ _ => differentiable_const _, fun _ _ => rfl⟩

lemma cptSpinorMatrix_trivialBoson2 (b : Bool) :
    cptSpinorMatrix trivialBosonSpinorRep2 b = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  unfold cptSpinorMatrix cptPhaseScalar; cases b <;> simp [trivialBosonSpinorRep2, slotHoloRep, slotSpinorRep, conjSpinorRep]

section ProdHelpers
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private def prodDiagLinearIsometry (U : E →ₗᵢ[ℂ] E) : WithLp 2 (E × E) →ₗᵢ[ℂ] WithLp 2 (E × E) where
  toFun v := WithLp.toLp 2 (U (WithLp.ofLp v).1, U (WithLp.ofLp v).2)
  map_add' u v := by
    apply WithLp.ofLp_injective
    exact Prod.ext (U.map_add (WithLp.ofLp u).1 (WithLp.ofLp v).1)
      (U.map_add (WithLp.ofLp u).2 (WithLp.ofLp v).2)
  map_smul' c v := by
    apply WithLp.ofLp_injective
    exact Prod.ext (U.map_smul c (WithLp.ofLp v).1) (U.map_smul c (WithLp.ofLp v).2)
  norm_map' v := by
    have hsq : ‖WithLp.toLp 2 (U (WithLp.ofLp v).1, U (WithLp.ofLp v).2)‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      exact congr_arg₂ (· + ·)
        (show ‖U (WithLp.ofLp v).1‖ ^ 2 = ‖(WithLp.ofLp v).1‖ ^ 2 by rw [U.norm_map])
        (show ‖U (WithLp.ofLp v).2‖ ^ 2 = ‖(WithLp.ofLp v).2‖ ^ 2 by rw [U.norm_map])
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private def prodDiagMonoidHom {G : Type*} [Monoid G] (U : G →* (E →ₗᵢ[ℂ] E)) :
    G →* (WithLp 2 (E × E) →ₗᵢ[ℂ] WithLp 2 (E × E)) where
  toFun g := prodDiagLinearIsometry (U g)
  map_one' := by
    ext v; apply WithLp.ofLp_injective
    exact Prod.ext (by change U 1 _ = _; rw [map_one]; rfl) (by change U 1 _ = _; rw [map_one]; rfl)
  map_mul' g₁ g₂ := by
    ext v; apply WithLp.ofLp_injective
    exact Prod.ext (by change U (g₁ * g₂) _ = _; rw [map_mul]; rfl)
      (by change U (g₁ * g₂) _ = _; rw [map_mul]; rfl)

omit [CompleteSpace E] in
private lemma prodDiag_trans_cont (U : PoincareCover →* (E →ₗᵢ[ℂ] E))
    (hcont : ∀ u : E, Continuous fun a : Momentum => U (poincareTrans a) u)
    (v : WithLp 2 (E × E)) :
    Continuous fun a : Momentum => prodDiagMonoidHom U (poincareTrans a) v :=
  (WithLp.prod_continuous_toLp 2 _ _).comp
    ((hcont (WithLp.ofLp v).1).prodMk (hcont (WithLp.ofLp v).2))

private lemma prodDiag_spectral_condition (U : PoincareCover →* (E →ₗᵢ[ℂ] E))
    (hcont : ∀ u : E, Continuous fun a : Momentum => U (poincareTrans a) u)
    (hspec₀ : (snagCovariantMomentumPVM U hcont).E ClosedForwardCone = 1) :
    (snagCovariantMomentumPVM (prodDiagMonoidHom U) (prodDiag_trans_cont U hcont)).E ClosedForwardCone = 1 := by
  let P := snagCovariantMomentumPVM (prodDiagMonoidHom U) (prodDiag_trans_cont U hcont)
  let P₀ := snagCovariantMomentumPVM U hcont
  refine ContinuousLinearMap.ext fun Ψ => ?_
  let μsum : Measure Momentum := P₀.spectralMeasure (WithLp.ofLp Ψ).1 + P₀.spectralMeasure (WithLp.ofLp Ψ).2
  have hfin₀ (u : E) : IsFiniteMeasure (P₀.spectralMeasure u) :=
    ⟨by rw [P₀.spectralMeasure_apply u MeasurableSet.univ]; exact ENNReal.ofReal_lt_top⟩
  have hfin_sum : IsFiniteMeasure μsum :=
    ⟨by rw [Measure.add_apply]; exact ENNReal.add_lt_top.mpr ⟨(hfin₀ _).measure_univ_lt_top, (hfin₀ _).measure_univ_lt_top⟩⟩
  have hμ : P.spectralMeasure Ψ = μsum := by
    refine measure_eq_of_minkFourier_eq fun a => ?_
    rw [← P.trans_spectral a Ψ]
    have hinner : ⟪Ψ, prodDiagMonoidHom U (poincareTrans a) Ψ⟫_ℂ =
        ⟪(WithLp.ofLp Ψ).1, U (poincareTrans a) (WithLp.ofLp Ψ).1⟫_ℂ +
        ⟪(WithLp.ofLp Ψ).2, U (poincareTrans a) (WithLp.ofLp Ψ).2⟫_ℂ := by
      rw [WithLp.prod_inner_apply]; rfl
    have hint (u : E) :
        Integrable (fun p : Momentum => Complex.exp (I * (minkDot a p : ℂ))) (P₀.spectralMeasure u) := by
      have := hfin₀ u
      refine (integrable_const (1 : ℝ)).mono'
        (Complex.continuous_exp.comp (continuous_const.mul
          (Complex.continuous_ofReal.comp (by unfold minkDot; fun_prop)))).aestronglyMeasurable
        (ae_of_all _ fun p => by rw [mul_comm I, Complex.norm_exp_ofReal_mul_I])
    rw [hinner, P₀.trans_spectral a, P₀.trans_spectral a, integral_add_measure (hint _) (hint _)]
  have hzero_comp (u : E) : P₀.spectralMeasure u ClosedForwardConeᶜ = 0 := by
    rw [P₀.spectralMeasure_apply u closedForwardCone_measurable.compl]
    have hcompl := congr_arg (fun T : E →L[ℂ] E => T u) (pvm_compl P₀ closedForwardCone_measurable)
    change P₀.E ClosedForwardConeᶜ u = u - P₀.E ClosedForwardCone u at hcompl
    rw [hspec₀] at hcompl; simp at hcompl
    rw [hcompl, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero]
  have hcompl_zero : P.spectralMeasure Ψ ClosedForwardConeᶜ = 0 := by
    rw [hμ, Measure.add_apply, hzero_comp, hzero_comp, add_zero]
  have hnorm : ‖P.E ClosedForwardConeᶜ Ψ‖ ^ 2 = 0 := by
    have h1 := P.spectralMeasure_apply Ψ closedForwardCone_measurable.compl
    rw [hcompl_zero] at h1
    exact (ENNReal.ofReal_eq_zero.mp h1.symm).antisymm (sq_nonneg _)
  have hcomp := congr_arg (fun T : WithLp 2 (E × E) →L[ℂ] WithLp 2 (E × E) => T Ψ)
    (pvm_compl P closedForwardCone_measurable)
  change P.E ClosedForwardConeᶜ Ψ = Ψ - P.E ClosedForwardCone Ψ at hcomp
  rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)] at hcomp
  exact (sub_eq_zero.mp hcomp.symm).symm

private def prodDomain (D : Submodule ℂ E) : Submodule ℂ (WithLp 2 (E × E)) where
  carrier := { v | (WithLp.ofLp v).1 ∈ D ∧ (WithLp.ofLp v).2 ∈ D }
  zero_mem' := ⟨D.zero_mem, D.zero_mem⟩
  add_mem' := fun hu hv => ⟨D.add_mem hu.1 hv.1, D.add_mem hu.2 hv.2⟩
  smul_mem' := fun c _ hv => ⟨D.smul_mem c hv.1, D.smul_mem c hv.2⟩

omit [CompleteSpace E] in
private lemma prodDomain_dense {D : Submodule ℂ E} (hD : Dense (D : Set E)) :
    Dense (prodDomain D : Set (WithLp 2 (E × E))) := by
  have hprod : Dense ((D : Set E) ×ˢ (D : Set E)) := hD.prod hD
  intro v
  have hcl : WithLp.ofLp v ∈ closure ((D : Set E) ×ˢ (D : Set E)) := by rw [hprod.closure_eq]; trivial
  have himg := image_closure_subset_closure_image (WithLp.prod_continuous_toLp 2 E E)
    (Set.mem_image_of_mem (WithLp.toLp 2) hcl)
  simpa using closure_mono (by rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩; exact ⟨ha, hb⟩) himg

omit [InnerProductSpace ℂ E] [CompleteSpace E] in
private lemma prodVac_norm {Ω : E} (hΩ : ‖Ω‖ = 1) : ‖WithLp.toLp 2 (Ω, (0 : E))‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 (Ω, (0 : E))‖ ^ 2 = 1 ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    change ‖Ω‖ ^ 2 + ‖(0 : E)‖ ^ 2 = 1 ^ 2
    rw [hΩ, norm_zero]; norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private def prodPauliOp {D : Submodule ℂ E} (α : Fin 2) (T : D →ₗ[ℂ] D) :
    prodDomain D →ₗ[ℂ] prodDomain D where
  toFun v :=
    if α = 0 then
      ⟨WithLp.toLp 2 ((T ⟨(WithLp.ofLp v.1).1, v.2.1⟩ : E), -(T ⟨(WithLp.ofLp v.1).2, v.2.2⟩ : E)),
        ⟨(T _).2, D.neg_mem (T _).2⟩⟩
    else
      ⟨WithLp.toLp 2 ((T ⟨(WithLp.ofLp v.1).2, v.2.2⟩ : E), (T ⟨(WithLp.ofLp v.1).1, v.2.1⟩ : E)),
        ⟨(T _).2, (T _).2⟩⟩
  map_add' u v := by
    apply Subtype.ext; apply WithLp.ofLp_injective; split_ifs
    · refine Prod.ext (congr_arg Subtype.val (T.map_add ⟨(WithLp.ofLp u.1).1, u.2.1⟩ ⟨(WithLp.ofLp v.1).1, v.2.1⟩)) ?_
      change -(T (⟨(WithLp.ofLp u.1).2, u.2.2⟩ + ⟨(WithLp.ofLp v.1).2, v.2.2⟩) : E) =
        -(T ⟨(WithLp.ofLp u.1).2, u.2.2⟩ : E) + -(T ⟨(WithLp.ofLp v.1).2, v.2.2⟩ : E)
      rw [map_add, Submodule.coe_add, neg_add]
    · exact Prod.ext (congr_arg Subtype.val (T.map_add ⟨(WithLp.ofLp u.1).2, u.2.2⟩ ⟨(WithLp.ofLp v.1).2, v.2.2⟩))
        (congr_arg Subtype.val (T.map_add ⟨(WithLp.ofLp u.1).1, u.2.1⟩ ⟨(WithLp.ofLp v.1).1, v.2.1⟩))
  map_smul' c v := by
    apply Subtype.ext; apply WithLp.ofLp_injective; split_ifs
    · refine Prod.ext (congr_arg Subtype.val (T.map_smul c ⟨(WithLp.ofLp v.1).1, v.2.1⟩)) ?_
      change -(T (c • ⟨(WithLp.ofLp v.1).2, v.2.2⟩) : E) = c • -(T ⟨(WithLp.ofLp v.1).2, v.2.2⟩ : E)
      rw [map_smul, Submodule.coe_smul_of_tower, smul_neg]
    · exact Prod.ext (congr_arg Subtype.val (T.map_smul c ⟨(WithLp.ofLp v.1).2, v.2.2⟩))
        (congr_arg Subtype.val (T.map_smul c ⟨(WithLp.ofLp v.1).1, v.2.1⟩))

private def prodPauliOpLM {D : Submodule ℂ E} (α : Fin 2)
    (T : TestFn4D →ₗ[ℂ] (D →ₗ[ℂ] D)) :
    TestFn4D →ₗ[ℂ] (prodDomain D →ₗ[ℂ] prodDomain D) where
  toFun f := prodPauliOp α (T f)
  map_add' f g := LinearMap.ext fun ψ => by
    apply Subtype.ext; apply WithLp.ofLp_injective
    by_cases hα : α = 0
    · subst hα
      refine Prod.ext (congr_arg Subtype.val (LinearMap.congr_fun (T.map_add f g) _)) ?_
      have h := congr_arg Subtype.val (LinearMap.congr_fun (T.map_add f g) ⟨(WithLp.ofLp ψ.1).2, ψ.2.2⟩)
      change -(T (f + g) _ : E) = -(T f _ : E) + -(T g _ : E)
      rw [h, LinearMap.add_apply, Submodule.coe_add, neg_add]
    · have h1 := congr_arg Subtype.val (LinearMap.congr_fun (T.map_add f g) ⟨(WithLp.ofLp ψ.1).2, ψ.2.2⟩)
      have h2 := congr_arg Subtype.val (LinearMap.congr_fun (T.map_add f g) ⟨(WithLp.ofLp ψ.1).1, ψ.2.1⟩)
      simp only [prodPauliOp, LinearMap.coe_mk, AddHom.coe_mk, if_neg hα, LinearMap.add_apply]
      exact Prod.ext h1 h2
  map_smul' c f := LinearMap.ext fun ψ => by
    apply Subtype.ext; apply WithLp.ofLp_injective
    by_cases hα : α = 0
    · subst hα
      refine Prod.ext (congr_arg Subtype.val (LinearMap.congr_fun (T.map_smul c f) _)) ?_
      have h := congr_arg Subtype.val (LinearMap.congr_fun (T.map_smul c f) ⟨(WithLp.ofLp ψ.1).2, ψ.2.2⟩)
      change -(T (c • f) _ : E) = c • -(T f _ : E)
      rw [h, LinearMap.smul_apply, Submodule.coe_smul_of_tower, smul_neg]
    · have h1 := congr_arg Subtype.val (LinearMap.congr_fun (T.map_smul c f) ⟨(WithLp.ofLp ψ.1).2, ψ.2.2⟩)
      have h2 := congr_arg Subtype.val (LinearMap.congr_fun (T.map_smul c f) ⟨(WithLp.ofLp ψ.1).1, ψ.2.1⟩)
      simp only [prodPauliOp, LinearMap.coe_mk, AddHom.coe_mk, if_neg hα, LinearMap.smul_apply, RingHom.id_apply]
      exact Prod.ext h1 h2

omit [CompleteSpace E] in
private lemma prodPauliOp_adj_inner {D : Submodule ℂ E} (α : Fin 2) (T₁ T₂ : D →ₗ[ℂ] D)
    (hadj : ∀ u v : D, ⟪(T₁ u : E), (v : E)⟫_ℂ = ⟪(u : E), (T₂ v : E)⟫_ℂ)
    (ψ χ : prodDomain D) :
    ⟪(prodPauliOp α T₁ ψ : WithLp 2 (E × E)), (χ : WithLp 2 (E × E))⟫_ℂ =
      ⟪(ψ : WithLp 2 (E × E)), (prodPauliOp α T₂ χ : WithLp 2 (E × E))⟫_ℂ := by
  let ψ₁ : D := ⟨(WithLp.ofLp ψ.1).1, ψ.2.1⟩
  let ψ₂ : D := ⟨(WithLp.ofLp ψ.1).2, ψ.2.2⟩
  let χ₁ : D := ⟨(WithLp.ofLp χ.1).1, χ.2.1⟩
  let χ₂ : D := ⟨(WithLp.ofLp χ.1).2, χ.2.2⟩
  by_cases hα : α = 0
  · subst hα
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change ⟪(T₁ ψ₁ : E), (χ₁ : E)⟫_ℂ + ⟪-(T₁ ψ₂ : E), (χ₂ : E)⟫_ℂ =
      ⟪(ψ₁ : E), (T₂ χ₁ : E)⟫_ℂ + ⟪(ψ₂ : E), -(T₂ χ₂ : E)⟫_ℂ
    rw [hadj ψ₁ χ₁, inner_neg_left, inner_neg_right, hadj ψ₂ χ₂]
  · simp only [prodPauliOp, LinearMap.coe_mk, AddHom.coe_mk, if_neg hα, WithLp.prod_inner_apply]
    change ⟪(T₁ ψ₂ : E), (χ₁ : E)⟫_ℂ + ⟪(T₁ ψ₁ : E), (χ₂ : E)⟫_ℂ =
      ⟪(ψ₁ : E), (T₂ χ₂ : E)⟫_ℂ + ⟪(ψ₂ : E), (T₂ χ₁ : E)⟫_ℂ
    rw [hadj ψ₂ χ₁, hadj ψ₁ χ₂, add_comm]

omit [CompleteSpace E] in
private lemma prodPauliOp_apply_ne_zero {D : Submodule ℂ E} {α : Fin 2} (hα : α ≠ 0)
    (T : D →ₗ[ℂ] D) (ψ : prodDomain D) :
    (prodPauliOp α T ψ : WithLp 2 (E × E)) =
      WithLp.toLp 2 ((T ⟨(WithLp.ofLp ψ.1).2, ψ.2.2⟩ : E), (T ⟨(WithLp.ofLp ψ.1).1, ψ.2.1⟩ : E)) := by
  simp only [prodPauliOp, LinearMap.coe_mk, AddHom.coe_mk, if_neg hα]

omit [CompleteSpace E] in
private lemma prod_inner_of_fst_zero {v : WithLp 2 (E × E)} (hv1 : (WithLp.ofLp v).1 = 0) (a b : E) :
    ⟪v, WithLp.toLp 2 (a, b)⟫_ℂ = ⟪(WithLp.ofLp v).2, b⟫_ℂ := by
  rw [WithLp.prod_inner_apply]; change ⟪(WithLp.ofLp v).1, a⟫_ℂ + ⟪(WithLp.ofLp v).2, b⟫_ℂ = _
  rw [hv1, inner_zero_left, zero_add]

omit [CompleteSpace E] in
private lemma prod_inner_snd_zero (v : WithLp 2 (E × E)) (a : E) :
    ⟪v, WithLp.toLp 2 (a, (0 : E))⟫_ℂ = ⟪(WithLp.ofLp v).1, a⟫_ℂ := by
  rw [WithLp.prod_inner_apply]; change ⟪(WithLp.ofLp v).1, a⟫_ℂ + ⟪(WithLp.ofLp v).2, 0⟫_ℂ = _
  rw [inner_zero_right, add_zero]

omit [CompleteSpace E] in
private lemma prodPauliOp_poincare_cov {D : Submodule ℂ E}
    (U : PoincareCover →* (E →ₗᵢ[ℂ] E))
    (hinv : ∀ (g : PoincareCover) {v : E}, v ∈ D → U g v ∈ D)
    (T : TestFn4D →ₗ[ℂ] (D →ₗ[ℂ] D))
    (hcov : ∀ (g : PoincareCover) (f : TestFn4D) (u : D),
      U g (T f u : E) = (T (poincareTestAct g f) ⟨U g (u : E), hinv g u.2⟩ : E))
    (g : PoincareCover) (α : Fin 2) (f : TestFn4D) (ψ : prodDomain D) :
    prodDiagMonoidHom U g (prodPauliOpLM α T f ψ : WithLp 2 (E × E)) =
      ∑ β : Fin 2, trivialBosonSpinorRep2.toRealRep g.rot⁻¹ α β •
        (prodPauliOpLM β T (poincareTestAct g f)
          ⟨prodDiagMonoidHom U g (ψ : WithLp 2 (E × E)),
            ⟨hinv g ψ.2.1, hinv g ψ.2.2⟩⟩ : WithLp 2 (E × E)) := by
  rw [Finset.sum_eq_single α]
  · simp only [trivialBosonSpinorRep2, SpinorRep.toRealRep, MonoidHom.comp_apply,
      MonoidHom.coe_mk, OneHom.coe_mk, Matrix.one_apply_eq, one_smul]
    apply WithLp.ofLp_injective
    by_cases hα : α = 0
    · subst hα
      exact Prod.ext (hcov g f ⟨(WithLp.ofLp ψ.1).1, ψ.2.1⟩)
        (by change U g (-(T f ⟨(WithLp.ofLp ψ.1).2, ψ.2.2⟩ : E)) = _; rw [map_neg, hcov g f ⟨(WithLp.ofLp ψ.1).2, ψ.2.2⟩]; rfl)
    · change WithLp.ofLp (prodDiagLinearIsometry (U g) (prodPauliOp α (T f) ψ : WithLp 2 (E × E))) =
        WithLp.ofLp (prodPauliOp α (T (poincareTestAct g f)) ⟨prodDiagLinearIsometry (U g) (ψ : WithLp 2 (E × E)),
          ⟨hinv g ψ.2.1, hinv g ψ.2.2⟩⟩ : WithLp 2 (E × E))
      rw [prodPauliOp_apply_ne_zero hα, prodPauliOp_apply_ne_zero hα]
      exact Prod.ext (hcov g f ⟨(WithLp.ofLp ψ.1).2, ψ.2.2⟩) (hcov g f ⟨(WithLp.ofLp ψ.1).1, ψ.2.1⟩)
  · intro β _ hβα; simp [trivialBosonSpinorRep2, SpinorRep.toRealRep, Matrix.one_apply_ne hβα.symm]
  · intro h; exact absurd (Finset.mem_univ α) h

end ProdHelpers

/-! ### Section 2: General Pauli-Doubled Field Construction & 4D Free-Scalar Instantiation -/

private lemma scalar_poincare_cov_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (F₀ : StandardWightmanField4D scalarSpinorRep E)
    (g : PoincareCover) (f : TestFn4D) (u : F₀.domain) :
    F₀.U g (F₀.field 0 f u : E) =
      (F₀.field 0 (poincareTestAct g f) ⟨F₀.U g (u : E), F₀.domain_poincare_inv g u.2⟩ : E) := by
  have h := F₀.poincare_covariant g 0 f u
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, scalarSpinorRep,
    SpinorRep.toRealRep, MonoidHom.comp_apply, MonoidHom.coe_mk, OneHom.coe_mk,
    Matrix.one_apply_eq, one_smul] at h
  exact h

private lemma pauliDoubled_vac_continuous {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (F₀ : StandardWightmanField4D scalarSpinorRep E) (α : Fin 2) :
    Continuous fun f : TestFn4D =>
      (prodPauliOpLM α (F₀.field 0) f ⟨WithLp.toLp 2 (F₀.Ω, 0), ⟨F₀.Ω_mem_domain, Submodule.zero_mem _⟩⟩ :
        WithLp 2 (E × E)) := by
  have hc := F₀.field_vac_continuous 0
  have h0 : (fun f : TestFn4D => (F₀.field 0 f ⟨0, Submodule.zero_mem _⟩ : E)) = fun _ => 0 :=
    funext fun f => by change (F₀.field 0 f 0 : E) = 0; rw [map_zero]; rfl
  by_cases hα : α = 0
  · subst hα
    have heq : (fun f : TestFn4D =>
        (prodPauliOpLM 0 (F₀.field 0) f ⟨WithLp.toLp 2 (F₀.Ω, 0), ⟨F₀.Ω_mem_domain, Submodule.zero_mem _⟩⟩ :
          WithLp 2 (E × E))) =
        fun f => WithLp.toLp 2 ((F₀.field 0 f ⟨F₀.Ω, F₀.Ω_mem_domain⟩ : E), 0) := funext fun f => by
      apply WithLp.ofLp_injective; refine Prod.ext rfl ?_
      change -(F₀.field 0 f ⟨0, Submodule.zero_mem _⟩ : E) = 0
      rw [congr_fun h0 f, neg_zero]
    rw [heq]; exact (WithLp.prod_continuous_toLp 2 _ _).comp (hc.prodMk continuous_const)
  · have heq : (fun f : TestFn4D =>
        (prodPauliOpLM α (F₀.field 0) f ⟨WithLp.toLp 2 (F₀.Ω, 0), ⟨F₀.Ω_mem_domain, Submodule.zero_mem _⟩⟩ :
          WithLp 2 (E × E))) =
        fun f => WithLp.toLp 2 (0, (F₀.field 0 f ⟨F₀.Ω, F₀.Ω_mem_domain⟩ : E)) := funext fun f => by
      have h1 := prodPauliOp_apply_ne_zero hα (F₀.field 0 f)
        ⟨WithLp.toLp 2 (F₀.Ω, 0), ⟨F₀.Ω_mem_domain, Submodule.zero_mem _⟩⟩
      exact h1.trans (congr_arg (WithLp.toLp 2) (Prod.ext (congr_fun h0 f) rfl))
    rw [heq]; exact (WithLp.prod_continuous_toLp 2 _ _).comp (continuous_const.prodMk hc)

/-- Pure Wightman field `(σ_z ⊗ φ, σ_x ⊗ φ)` on `WithLp 2 (E × E)` from a self-adjoint scalar field `F₀`. -/
def pauliDoubledPureField {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (F₀ : StandardWightmanField4D scalarSpinorRep E)
    (hself : F₀.fieldAdj = F₀.field) :
    PureWightmanField4D trivialBosonSpinorRep2 (WithLp 2 (E × E)) where
  U := prodDiagMonoidHom F₀.U
  U_trans_cont := prodDiag_trans_cont F₀.U F₀.U_trans_cont
  spectral_condition := prodDiag_spectral_condition F₀.U F₀.U_trans_cont F₀.spectral_condition
  Ω := WithLp.toLp 2 (F₀.Ω, 0)
  Ω_norm := prodVac_norm F₀.Ω_norm
  Ω_inv g := WithLp.ofLp_injective 2 (Prod.ext (F₀.Ω_inv g) (map_zero _))
  domain := prodDomain F₀.domain
  domain_dense := prodDomain_dense F₀.domain_dense
  Ω_mem_domain := ⟨F₀.Ω_mem_domain, Submodule.zero_mem _⟩
  domain_poincare_inv g _ hv := ⟨F₀.domain_poincare_inv g hv.1, F₀.domain_poincare_inv g hv.2⟩
  field α := prodPauliOpLM α (F₀.field 0)
  fieldAdj α := prodPauliOpLM α (F₀.field 0)
  field_adj_inner α f ψ χ :=
    prodPauliOp_adj_inner α _ _ (fun u v => by simpa [hself] using F₀.field_adj_inner 0 f u v) ψ χ
  poincare_covariant g α f ψ :=
    prodPauliOp_poincare_cov F₀.U (fun g' _ hv => F₀.domain_poincare_inv g' hv)
      (F₀.field 0) (scalar_poincare_cov_apply F₀) g α f ψ
  field_vac_continuous := pauliDoubled_vac_continuous F₀
  fieldAdj_vac_continuous := pauliDoubled_vac_continuous F₀

private lemma evalPureStarWord_pauliDoubled_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (F₀ : StandardWightmanField4D scalarSpinorRep E) (hself : F₀.fieldAdj = F₀.field)
    (w : BorchersWord 1) :
    (evalPureStarWord (pauliDoubledPureField F₀ hself)
      (w.map fun p => (p.1, (0 : Fin 2), p.2.2)) : WithLp 2 (E × E)) =
      WithLp.toLp 2 ((evalPureStarWord F₀.toPureWightmanField4D w : E), 0) := by
  induction w with
  | nil => rfl
  | cons p w' ih =>
    rcases p with ⟨b, α, f⟩
    have hα0 : α = 0 := Fin.eq_zero α
    subst hα0
    have hdom : evalPureStarWord (pauliDoubledPureField F₀ hself)
        (w'.map fun q => (q.1, (0 : Fin 2), q.2.2)) =
        ⟨WithLp.toLp 2 ((evalPureStarWord F₀.toPureWightmanField4D w' : E), 0),
          ⟨(evalPureStarWord F₀.toPureWightmanField4D w').2, Submodule.zero_mem _⟩⟩ := Subtype.ext ih
    simp only [List.map_cons, evalPureStarWord, hdom]
    cases b
    · apply WithLp.ofLp_injective; refine Prod.ext rfl ?_
      change -(F₀.field 0 f 0 : E) = 0; rw [map_zero, ZeroMemClass.coe_zero, neg_zero]
    · apply WithLp.ofLp_injective
      refine Prod.ext (by simp only [pureFieldOrAdj, ↓reduceIte, hself]; rfl) ?_
      change -(F₀.field 0 f 0 : E) = 0; rw [map_zero, ZeroMemClass.coe_zero, neg_zero]

/-- General Pauli-doubled 2-component bosonic `StandardWightmanField4D` on `WithLp 2 (E × E)` built
from any self-adjoint scalar `StandardWightmanField4D` whose smeared field can regenerate the vacuum. -/
def pauliDoubledField {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (F₀ : StandardWightmanField4D scalarSpinorRep E)
    (hself : F₀.fieldAdj = F₀.field)
    (hvac_regen : ∃ h : TestFn4D, ∃ c : ℂ, c ≠ 0 ∧
      F₀.field 0 h (F₀.field 0 (conjTestFn h) ⟨F₀.Ω, F₀.Ω_mem_domain⟩) =
        c • ⟨F₀.Ω, F₀.Ω_mem_domain⟩) :
    StandardWightmanField4D trivialBosonSpinorRep2 (WithLp 2 (E × E)) where
  toPureWightmanField4D := pauliDoubledPureField F₀ hself
  field_weak_continuous α φ ψ := by
    have hc1 := F₀.field_weak_continuous 0 ⟨(WithLp.ofLp φ.1).1, φ.2.1⟩ ⟨(WithLp.ofLp ψ.1).1, ψ.2.1⟩
    have hc2 := F₀.field_weak_continuous 0 ⟨(WithLp.ofLp φ.1).2, φ.2.2⟩ ⟨(WithLp.ofLp ψ.1).2, ψ.2.2⟩
    have hc12 := F₀.field_weak_continuous 0 ⟨(WithLp.ofLp φ.1).1, φ.2.1⟩ ⟨(WithLp.ofLp ψ.1).2, ψ.2.2⟩
    have hc21 := F₀.field_weak_continuous 0 ⟨(WithLp.ofLp φ.1).2, φ.2.2⟩ ⟨(WithLp.ofLp ψ.1).1, ψ.2.1⟩
    by_cases hα : α = 0
    · subst hα
      have heq : (fun f : TestFn4D => ⟪(φ : WithLp 2 (E × E)), (prodPauliOpLM 0 (F₀.field 0) f ψ : WithLp 2 (E × E))⟫_ℂ) =
          fun f => ⟪(WithLp.ofLp φ.1).1, (F₀.field 0 f ⟨(WithLp.ofLp ψ.1).1, ψ.2.1⟩ : E)⟫_ℂ -
            ⟪(WithLp.ofLp φ.1).2, (F₀.field 0 f ⟨(WithLp.ofLp ψ.1).2, ψ.2.2⟩ : E)⟫_ℂ :=
        funext fun f => by
          rw [WithLp.prod_inner_apply]
          change ⟪(WithLp.ofLp φ.1).1, (F₀.field 0 f ⟨(WithLp.ofLp ψ.1).1, ψ.2.1⟩ : E)⟫_ℂ +
            ⟪(WithLp.ofLp φ.1).2, -(F₀.field 0 f ⟨(WithLp.ofLp ψ.1).2, ψ.2.2⟩ : E)⟫_ℂ = _
          rw [inner_neg_right, sub_eq_add_neg]
      change Continuous (fun f : TestFn4D => ⟪(φ : WithLp 2 (E × E)), (prodPauliOpLM 0 (F₀.field 0) f ψ : WithLp 2 (E × E))⟫_ℂ)
      rw [heq]; exact hc1.sub hc2
    · have heq : (fun f : TestFn4D => ⟪(φ : WithLp 2 (E × E)), (prodPauliOpLM α (F₀.field 0) f ψ : WithLp 2 (E × E))⟫_ℂ) =
          fun f => ⟪(WithLp.ofLp φ.1).1, (F₀.field 0 f ⟨(WithLp.ofLp ψ.1).2, ψ.2.2⟩ : E)⟫_ℂ +
            ⟪(WithLp.ofLp φ.1).2, (F₀.field 0 f ⟨(WithLp.ofLp ψ.1).1, ψ.2.1⟩ : E)⟫_ℂ :=
        funext fun f => by
          have h := prodPauliOp_apply_ne_zero hα (F₀.field 0 f) ψ
          change ⟪(φ : WithLp 2 (E × E)), (prodPauliOp α (F₀.field 0 f) ψ : WithLp 2 (E × E))⟫_ℂ = _
          rw [h, WithLp.prod_inner_apply]
      change Continuous (fun f : TestFn4D => ⟪(φ : WithLp 2 (E × E)), (prodPauliOpLM α (F₀.field 0) f ψ : WithLp 2 (E × E))⟫_ℂ)
      rw [heq]; exact hc12.add hc21
  vacuum_cyclic := by
    refine dense_span_of_orth_eq_zero fun v hv => ?_
    have hv1 : (WithLp.ofLp v).1 = 0 := by
      refine eq_zero_of_orth_dense_span F₀.vacuum_cyclic ?_
      rintro _ ⟨w, _, rfl⟩
      have hmem : (evalPureStarWord (pauliDoubledPureField F₀ hself)
          (w.map fun p => (p.1, (0 : Fin 2), p.2.2)) : WithLp 2 (E × E)) ∈
          localPureStarFieldMonomials (pauliDoubledPureField F₀ hself) Set.univ :=
        ⟨_, fun _ _ => Set.subset_univ _, rfl⟩
      have horth := hv _ hmem
      rw [evalPureStarWord_pauliDoubled_zero F₀ hself w, prod_inner_snd_zero] at horth
      exact horth
    have hv2_orth_nonempty : ∀ (f : TestFn4D) (w : BorchersWord 1),
        ⟪(WithLp.ofLp v).2, (F₀.field 0 f (evalPureStarWord F₀.toPureWightmanField4D w) : E)⟫_ℂ = 0 := by
      intro f w
      have hmem : (evalPureStarWord (pauliDoubledPureField F₀ hself)
          ((false, (1 : Fin 2), f) :: w.map fun p => (p.1, (0 : Fin 2), p.2.2)) : WithLp 2 (E × E)) ∈
          localPureStarFieldMonomials (pauliDoubledPureField F₀ hself) Set.univ :=
        ⟨_, fun _ _ => Set.subset_univ _, rfl⟩
      have horth := hv _ hmem
      have hdom : evalPureStarWord (pauliDoubledPureField F₀ hself)
          (w.map fun p => (p.1, (0 : Fin 2), p.2.2)) =
          ⟨WithLp.toLp 2 ((evalPureStarWord F₀.toPureWightmanField4D w : E), 0),
            ⟨(evalPureStarWord F₀.toPureWightmanField4D w).2, Submodule.zero_mem _⟩⟩ :=
        Subtype.ext (evalPureStarWord_pauliDoubled_zero F₀ hself w)
      have h1 : (evalPureStarWord (pauliDoubledPureField F₀ hself)
          ((false, (1 : Fin 2), f) :: w.map fun p => (p.1, (0 : Fin 2), p.2.2)) : WithLp 2 (E × E)) =
          WithLp.toLp 2 ((F₀.field 0 f ⟨0, Submodule.zero_mem _⟩ : E),
            (F₀.field 0 f (evalPureStarWord F₀.toPureWightmanField4D w) : E)) := by
        simp only [evalPureStarWord, pureFieldOrAdj, Bool.false_eq_true, ↓reduceIte, hdom]
        exact prodPauliOp_apply_ne_zero (by decide : (1 : Fin 2) ≠ 0) (F₀.field 0 f) _
      rw [h1, prod_inner_of_fst_zero hv1] at horth
      exact horth
    have hv2 : (WithLp.ofLp v).2 = 0 := by
      refine eq_zero_of_orth_dense_span F₀.vacuum_cyclic ?_
      rintro _ ⟨w, _, rfl⟩
      cases w with
      | nil =>
        obtain ⟨h, c, hc, hce⟩ := hvac_regen
        have h1 := hv2_orth_nonempty h [(false, 0, conjTestFn h)]
        have h2 : (evalPureStarWord F₀.toPureWightmanField4D [(false, 0, conjTestFn h)] : F₀.domain) =
            F₀.field 0 (conjTestFn h) ⟨F₀.Ω, F₀.Ω_mem_domain⟩ := rfl
        rw [h2, hce, Submodule.coe_smul_of_tower, inner_smul_right] at h1
        exact (mul_eq_zero.mp h1).resolve_left hc
      | cons p w' =>
        rcases p with ⟨b, α, f⟩
        have hα0 : α = 0 := Fin.eq_zero α
        subst hα0
        cases b
        · exact hv2_orth_nonempty f w'
        · simp only [evalPureStarWord, pureFieldOrAdj, ↓reduceIte, hself]
          exact hv2_orth_nonempty f w'
    exact WithLp.ofLp_injective 2 (Prod.ext hv1 hv2)

lemma pauliDoubledField_field_zero_fst {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (F₀ : StandardWightmanField4D scalarSpinorRep E)
    (hself : F₀.fieldAdj = F₀.field) (hvac_regen)
    (b : Bool) (f : TestFn4D) (u : (pauliDoubledField F₀ hself hvac_regen).domain) :
    (WithLp.ofLp (pureFieldOrAdj (pauliDoubledField F₀ hself hvac_regen).toPureWightmanField4D b 0 f u :
      WithLp 2 (E × E))).1 =
      (F₀.field 0 f ⟨(WithLp.ofLp (u : WithLp 2 (E × E))).1, u.2.1⟩ : E) := by
  cases b <;> rfl

lemma pauliDoubledField_field_zero_snd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (F₀ : StandardWightmanField4D scalarSpinorRep E)
    (hself : F₀.fieldAdj = F₀.field) (hvac_regen)
    (b : Bool) (f : TestFn4D) (u : (pauliDoubledField F₀ hself hvac_regen).domain) :
    (WithLp.ofLp (pureFieldOrAdj (pauliDoubledField F₀ hself hvac_regen).toPureWightmanField4D b 0 f u :
      WithLp 2 (E × E))).2 =
      -(F₀.field 0 f ⟨(WithLp.ofLp (u : WithLp 2 (E × E))).2, u.2.2⟩ : E) := by
  cases b <;> rfl

lemma pauliDoubledField_field_one_fst {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (F₀ : StandardWightmanField4D scalarSpinorRep E)
    (hself : F₀.fieldAdj = F₀.field) (hvac_regen)
    (b : Bool) (f : TestFn4D) (u : (pauliDoubledField F₀ hself hvac_regen).domain) :
    (WithLp.ofLp (pureFieldOrAdj (pauliDoubledField F₀ hself hvac_regen).toPureWightmanField4D b 1 f u :
      WithLp 2 (E × E))).1 =
      (F₀.field 0 f ⟨(WithLp.ofLp (u : WithLp 2 (E × E))).2, u.2.2⟩ : E) := by
  cases b <;> exact congr_arg (fun v => (WithLp.ofLp v).1)
    (prodPauliOp_apply_ne_zero (by decide : (1 : Fin 2) ≠ 0) (F₀.field 0 f) u)

lemma pauliDoubledField_field_one_snd {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (F₀ : StandardWightmanField4D scalarSpinorRep E)
    (hself : F₀.fieldAdj = F₀.field) (hvac_regen)
    (b : Bool) (f : TestFn4D) (u : (pauliDoubledField F₀ hself hvac_regen).domain) :
    (WithLp.ofLp (pureFieldOrAdj (pauliDoubledField F₀ hself hvac_regen).toPureWightmanField4D b 1 f u :
      WithLp 2 (E × E))).2 =
      (F₀.field 0 f ⟨(WithLp.ofLp (u : WithLp 2 (E × E))).1, u.2.1⟩ : E) := by
  cases b <;> exact congr_arg (fun v => (WithLp.ofLp v).2)
    (prodPauliOp_apply_ne_zero (by decide : (1 : Fin 2) ≠ 0) (F₀.field 0 f) u)

/-- Doubled bosonic Fock Hilbert space `H₀ ⊕ H₀` (`WithLp 2`). -/
abbrev DoubleBosonicHilbert (m : ℝ) := WithLp 2 (BosonicFockHilbert m × BosonicFockHilbert m)

/-- **Strictly Non-Local 4D `StandardWightmanField4D` Instance (`m > 0`):**
The 2-component bosonic scalar field `Φ = (σ_z ⊗ φ, σ_x ⊗ φ)` on `H₀ ⊕ H₀`. -/
def nonLocalWLCField {m : ℝ} (hm : 0 < m) :
    StandardWightmanField4D trivialBosonSpinorRep2 (DoubleBosonicHilbert m) :=
  pauliDoubledField (freeScalarStandardWightmanField hm) rfl
    ((exists_pure_annihil_vac hm).elim fun h hc =>
      hc.elim fun c hce => ⟨h, c, hce.1, Subtype.ext hce.2⟩)

end
end SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D
