/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D.NonLocalWLCField4D

/-!
# Strict Separation Witness (`WLC + CPT` Without Locality) & Free-Field Jost Instantiations

Proves that `WeakLocalCommutativity4D` is **strictly weaker** than spacelike locality on
`StandardWightmanField4D`, and instantiates `jost_wlc_iff_cpt_4d` on 4D free massive Klein–Gordon
and 4D free massive Dirac:

1. **Explicit Antiunitary CPT Operator (`nonLocalCptOp`, `nonLocalCptOp_isCPTOperator`):**
   `Θ₀ ⊕ Θ₀` satisfies `IsCPTOperatorOn4D (nonLocalWLCField hm)`.
2. **Strict Separation Theorem (`nonlocal_wlc_cpt_strict_separation_4d`):**
   `nonLocalWLCField hm` (`m > 0`) obeys `WeakLocalCommutativity4D` and admits an antiunitary CPT
   operator, yet fails `StrictRightStatisticsLocality`, `RightStatisticsLocality`, and
   `PureStarOpSpacelikeAnticomm`. (Note: this direct-sum two-copy Fock witness does not have a
   unique translation-invariant vacuum — both `(Ω₀, 0)` and `(0, Ω₀)` are Poincaré-invariant —
   which is permitted since `StandardWightmanField4D` does not assume vacuum uniqueness.)
3. **Free-Field Instantiations (`freeScalar_and_freeDirac_jost_wlc_cpt_4d`):**
   Verifies `WeakLocalCommutativity4D`, `WeakLocalCommutativityNearJost4D`, and unique
   `IsCPTOperatorOn4D` on both 4D free massive Klein–Gordon (`m > 0`) and 4D free massive Dirac
   (`m > 0`).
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

/-! ### Section 1: Polymorphic Pauli-Doubled CPT & Strict Separation -/

private def prodDiagAntiunitary {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (Θ : E ≃ₗᵢ⋆[ℂ] E) : WithLp 2 (E × E) ≃ₗᵢ⋆[ℂ] WithLp 2 (E × E) :=
  { toFun := fun v => WithLp.toLp 2 (Θ (WithLp.ofLp v).1, Θ (WithLp.ofLp v).2)
    invFun := fun v => WithLp.toLp 2 (Θ.symm (WithLp.ofLp v).1, Θ.symm (WithLp.ofLp v).2)
    map_add' := fun u v => by
      apply WithLp.ofLp_injective; exact Prod.ext (map_add _ _ _) (map_add _ _ _)
    map_smul' := fun c v => by
      apply WithLp.ofLp_injective; exact Prod.ext (map_smulₛₗ _ _ _) (map_smulₛₗ _ _ _)
    left_inv := fun v => by
      apply WithLp.ofLp_injective; exact Prod.ext (Θ.symm_apply_apply _) (Θ.symm_apply_apply _)
    right_inv := fun v => by
      apply WithLp.ofLp_injective; exact Prod.ext (Θ.apply_symm_apply _) (Θ.apply_symm_apply _)
    norm_map' := fun v => by
      have hsq : ‖WithLp.toLp 2 (Θ (WithLp.ofLp v).1, Θ (WithLp.ofLp v).2)‖ ^ 2 = ‖v‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
        exact congrArg₂ (· + ·) (by simp [Θ.norm_map]) (by simp [Θ.norm_map])
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq }

private lemma prod_ext_of_components {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {u v : WithLp 2 (E × E)}
    (h1 : (WithLp.ofLp u).1 = (WithLp.ofLp v).1)
    (h2 : (WithLp.ofLp u).2 = (WithLp.ofLp v).2) : u = v :=
  WithLp.ofLp_injective 2 (Prod.ext h1 h2)

private lemma generalCptOp_borchers_scalar {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (F : StandardWightmanField4D scalarSpinorRep E) (hloc : RightStatisticsLocality F)
    (hself : F.fieldAdj = F.field) (f : TestFn4D) (u : F.domain)
    (hu : (u : E) ∈ pureBorchersSubmodule F.toPureWightmanField4D) :
    let Θ := generalCptOp F isHolomorphicSpinorRep_scalar hloc
    ∃ hmem : Θ (u : E) ∈ F.domain,
      Θ (F.field 0 f u : E) = (F.field 0 (cptTestFn f) ⟨Θ (u : E), hmem⟩ : E) ∧
      Θ (u : E) ∈ pureBorchersSubmodule F.toPureWightmanField4D := by
  intro Θ
  have hmst := unconditional_general_spinor_dynamical_cpt F isHolomorphicSpinorRep_scalar hloc
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp
    (v := fun w : BorchersWord 1 => (evalPureStarWord F.toPureWightmanField4D w : E))).mp hu
  have hmem_b : Θ (u : E) ∈ pureBorchersSubmodule F.toPureWightmanField4D := by
    rw [← hc, map_finsuppSum]
    refine Submodule.sum_mem _ fun w _ => ?_; dsimp only
    rw [map_smulₛₗ, generalCptOp_apply, generalCptCLM_evalPureStarWord]
    exact Submodule.smul_mem _ _ (pureCptWordEval_mem_borchers_wlc F.toPureWightmanField4D w)
  have hmem : Θ (u : E) ∈ F.domain := pureBorchersSubmodule_le_domain F.toPureWightmanField4D hmem_b
  refine ⟨hmem, ?_, hmem_b⟩
  have hu_dom : u = c.sum fun w a => a • evalPureStarWord F.toPureWightmanField4D w :=
    Subtype.ext (by simpa [Finsupp.sum] using hc.symm)
  have hΘu_dom : (⟨Θ (u : E), hmem⟩ : F.domain) =
      c.sum fun w a => star a • pureCptWordEval F.toPureWightmanField4D w := Subtype.ext (by
    simp only [Finsupp.sum, Submodule.coe_sum, Submodule.coe_smul_of_tower]
    rw [← hc, map_finsuppSum]; refine Finset.sum_congr rfl fun w _ => ?_; dsimp only
    rw [map_smulₛₗ, generalCptOp_apply, generalCptCLM_evalPureStarWord]; rfl)
  rw [hΘu_dom]
  conv_lhs => rw [hu_dom]
  rw [map_finsuppSum, map_finsuppSum]
  simp only [Finsupp.sum, Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul, map_smulₛₗ]
  refine Finset.sum_congr rfl fun w _ => ?_
  obtain ⟨hmw, heqw⟩ := hmst.2.2.2.1 false 0 f w
  have hw_dom : (⟨Θ (evalPureStarWord F.toPureWightmanField4D w : E), hmw⟩ : F.domain) =
      pureCptWordEval F.toPureWightmanField4D w :=
    Subtype.ext ((generalCptOp_apply F isHolomorphicSpinorRep_scalar hloc _).trans
      (generalCptCLM_evalPureStarWord F isHolomorphicSpinorRep_scalar hloc w))
  rw [hw_dom] at heqw
  have hmat : cptSpinorMatrix scalarSpinorRep false 0 0 = 1 := by
    simp [cptSpinorMatrix, cptPhaseScalar, scalarSpinorRep, slotHoloRep, slotSpinorRep, conjSpinorRep]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hmat, one_smul,
    pureFieldOrAdj, Bool.false_eq_true, Bool.not_false, ↓reduceIte, hself] at heqw
  exact congr_arg (fun v : E => star (c w) • v) heqw

private lemma pauliDoubled_evalPureStarWord_mem_borchers {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (F₀ : StandardWightmanField4D scalarSpinorRep E) (hself : F₀.fieldAdj = F₀.field)
    (hvac_regen) (w : BorchersWord 2) :
    (WithLp.ofLp (evalPureStarWord (pauliDoubledField F₀ hself hvac_regen).toPureWightmanField4D w :
      WithLp 2 (E × E))).1 ∈ pureBorchersSubmodule F₀.toPureWightmanField4D ∧
    (WithLp.ofLp (evalPureStarWord (pauliDoubledField F₀ hself hvac_regen).toPureWightmanField4D w :
      WithLp 2 (E × E))).2 ∈ pureBorchersSubmodule F₀.toPureWightmanField4D := by
  induction w with
  | nil => exact ⟨Submodule.subset_span ⟨[], rfl⟩, Submodule.zero_mem _⟩
  | cons p w' ih =>
    rcases p with ⟨b, α, f⟩
    have hα : α = 0 ∨ α = 1 := by fin_cases α <;> simp
    rcases hα with rfl | rfl
    · rw [evalPureStarWord, pauliDoubledField_field_zero_fst, pauliDoubledField_field_zero_snd]
      exact ⟨pureFieldOrAdj_mem_borchers_wlc F₀.toPureWightmanField4D false 0 f _ ih.1,
        Submodule.neg_mem _ (pureFieldOrAdj_mem_borchers_wlc F₀.toPureWightmanField4D false 0 f _ ih.2)⟩
    · rw [evalPureStarWord, pauliDoubledField_field_one_fst, pauliDoubledField_field_one_snd]
      exact ⟨pureFieldOrAdj_mem_borchers_wlc F₀.toPureWightmanField4D false 0 f _ ih.2,
        pureFieldOrAdj_mem_borchers_wlc F₀.toPureWightmanField4D false 0 f _ ih.1⟩

private theorem pauliDoubledCptOp_isCPTOperator {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (F₀ : StandardWightmanField4D scalarSpinorRep E) (hself : F₀.fieldAdj = F₀.field)
    (hvac_regen) (hloc0 : RightStatisticsLocality F₀) :
    IsCPTOperatorOn4D (pauliDoubledField F₀ hself hvac_regen)
      (prodDiagAntiunitary (generalCptOp F₀ isHolomorphicSpinorRep_scalar hloc0)) := by
  let Θ₀ := generalCptOp F₀ isHolomorphicSpinorRep_scalar hloc0
  have hmst := unconditional_general_spinor_dynamical_cpt F₀ isHolomorphicSpinorRep_scalar hloc0
  refine ⟨?_, ?_, ?_⟩
  · exact prod_ext_of_components hmst.2.1 (map_zero _)
  · intro g ψ; exact prod_ext_of_components (hmst.2.2.1 g _) (hmst.2.2.1 g _)
  · intro b α f w
    let u_w := evalPureStarWord (pauliDoubledField F₀ hself hvac_regen).toPureWightmanField4D w
    have hwb := pauliDoubled_evalPureStarWord_mem_borchers F₀ hself hvac_regen w
    obtain ⟨hm1, heq1, _⟩ := generalCptOp_borchers_scalar F₀ hloc0 hself f ⟨_, u_w.2.1⟩ hwb.1
    obtain ⟨hm2, heq2, _⟩ := generalCptOp_borchers_scalar F₀ hloc0 hself f ⟨_, u_w.2.2⟩ hwb.2
    refine ⟨⟨hm1, hm2⟩, ?_⟩
    let v_w : (pauliDoubledField F₀ hself hvac_regen).domain :=
      ⟨prodDiagAntiunitary Θ₀ (u_w : WithLp 2 (E × E)), ⟨hm1, hm2⟩⟩
    have hsum : (∑ β : Fin 2, cptSpinorMatrix trivialBosonSpinorRep2 b α β •
        (pureFieldOrAdj (pauliDoubledField F₀ hself hvac_regen).toPureWightmanField4D (!b) β
          (cptTestFn f) v_w : WithLp 2 (E × E))) =
        (pureFieldOrAdj (pauliDoubledField F₀ hself hvac_regen).toPureWightmanField4D (!b) α
          (cptTestFn f) v_w : WithLp 2 (E × E)) := by
      rw [Finset.sum_eq_single α]
      · have h1c : cptSpinorMatrix trivialBosonSpinorRep2 b α α = 1 := by
          cases b <;> simp [cptSpinorMatrix, cptPhaseScalar, slotHoloRep, slotSpinorRep,
            conjSpinorRep, trivialBosonSpinorRep2]
        rw [h1c, one_smul]
      · intro β _ hβα
        have h0c : cptSpinorMatrix trivialBosonSpinorRep2 b α β = 0 := by
          cases b <;> simp [cptSpinorMatrix, cptPhaseScalar, slotHoloRep, slotSpinorRep,
            conjSpinorRep, trivialBosonSpinorRep2, Matrix.one_apply_ne hβα.symm]
        rw [h0c, zero_smul]
      · intro h; exact absurd (Finset.mem_univ α) h
    rw [hsum]
    have hα : α = 0 ∨ α = 1 := by fin_cases α <;> simp
    rcases hα with rfl | rfl
    · apply prod_ext_of_components
      · rw [pauliDoubledField_field_zero_fst]
        exact (congr_arg Θ₀ (pauliDoubledField_field_zero_fst F₀ hself hvac_regen b f u_w)).trans heq1
      · rw [pauliDoubledField_field_zero_snd]
        exact (congr_arg Θ₀ (pauliDoubledField_field_zero_snd F₀ hself hvac_regen b f u_w)).trans
          ((map_neg _ _).trans (congr_arg Neg.neg heq2))
    · apply prod_ext_of_components
      · rw [pauliDoubledField_field_one_fst]
        exact (congr_arg Θ₀ (pauliDoubledField_field_one_fst F₀ hself hvac_regen b f u_w)).trans heq2
      · rw [pauliDoubledField_field_one_snd]
        exact (congr_arg Θ₀ (pauliDoubledField_field_one_snd F₀ hself hvac_regen b f u_w)).trans heq1

private lemma scalar_two_field_nonvanishing_contradiction {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (F₀ : StandardWightmanField4D scalarSpinorRep E)
    (hself : F₀.fieldAdj = F₀.field)
    (hcomm : PureStarOpSpacelikeComm F₀.toPureWightmanField4D)
    {f₀ : TestFn4D} (hf₀_supp : Function.support f₀ ⊆ Metric.ball (0 : Momentum) 1)
    (hf₀_pos : 0 < ‖(F₀.field 0 f₀ ⟨F₀.Ω, F₀.Ω_mem_domain⟩ : E)‖)
    (hvac_orth : ⟪(F₀.field 0 (conjTestFn f₀) ⟨F₀.Ω, F₀.Ω_mem_domain⟩ : E), F₀.Ω⟫_ℂ = 0)
    (hkill_one : ∀ g : TestFn4D, Function.support g ⊆ Metric.ball (![0, 10, 0, 0] : Momentum) (1 / 2) →
      F₀.field 0 f₀ (F₀.field 0 g ⟨F₀.Ω, F₀.Ω_mem_domain⟩) = 0) :
    False := by
  let a₀ : Momentum := ![0, 10, 0, 0]
  let 𝒪' : Set Momentum := Metric.ball a₀ (1 / 2)
  have hsp_pair : ∀ x ∈ Metric.closedBall (0 : Momentum) 1, ∀ y ∈ Metric.closedBall a₀ (1 / 2),
      (x - y) ∈ SpacelikeSet := fun x hx y hy => by
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have hx0 : |x 0| ≤ 1 := by simpa [Real.norm_eq_abs] using (norm_le_pi_norm x 0).trans hx
    have hx1 : |x 1| ≤ 1 := by simpa [Real.norm_eq_abs] using (norm_le_pi_norm x 1).trans hx
    have hy0 : |y 0| ≤ 1 / 2 := by simpa [a₀, Real.norm_eq_abs] using (norm_le_pi_norm (y - a₀) 0).trans hy
    have hy1 : |y 1 - 10| ≤ 1 / 2 := by simpa [a₀, Real.norm_eq_abs] using (norm_le_pi_norm (y - a₀) 1).trans hy
    have hd0 : |x 0 - y 0| ≤ 3 / 2 := by
      have htri := abs_sub_le (x 0) 0 (y 0)
      simp only [sub_zero, zero_sub, abs_neg] at htri
      linarith
    have hd1 : 8 ≤ y 1 - x 1 := by linarith [(abs_le.mp hx1).2, (abs_le.mp hy1).1]
    change minkNormSq (x - y) < 0; rw [minkNormSq_eq]; simp only [Pi.sub_apply]
    have h0sq : (x 0 - y 0) ^ 2 ≤ 9 / 4 := by
      rw [← sq_abs (x 0 - y 0)]; nlinarith [abs_nonneg (x 0 - y 0)]
    nlinarith [sq_nonneg (x 2 - y 2), sq_nonneg (x 3 - y 3)]
  have hkill_word : ∀ w : BorchersWord 1, w ≠ [] → (∀ p ∈ w, Function.support p.2.2 ⊆ 𝒪') →
      F₀.field 0 f₀ (evalPureStarWord F₀.toPureWightmanField4D w) = 0 := by
    intro w hw hsupp; induction w with
    | nil => exact absurd rfl hw
    | cons p w' ih =>
      rcases p with ⟨b, α, g⟩
      have hα0 : α = 0 := Fin.eq_zero α
      subst hα0
      cases w' with
      | nil =>
        cases b
        · exact hkill_one g (hsupp _ List.mem_cons_self)
        · simp only [evalPureStarWord, pureFieldOrAdj, ↓reduceIte, hself]
          exact hkill_one g (hsupp _ List.mem_cons_self)
      | cons q w'' =>
        have hsep : SpacelikeSeparated f₀ g := fun x y hx hy =>
          hsp_pair x (Metric.ball_subset_closedBall (hf₀_supp hx))
            y (Metric.ball_subset_closedBall (hsupp _ List.mem_cons_self hy))
        have hcomm_fg := sub_eq_zero.mp (hcomm false b 0 0 f₀ g hsep
          (evalPureStarWord F₀.toPureWightmanField4D (q :: w'')))
        have hih := ih (List.cons_ne_nil q w'') fun r hr => hsupp r (List.mem_cons_of_mem _ hr)
        simp only [evalPureStarWord]
        exact hcomm_fg.trans (by rw [show pureFieldOrAdj F₀.toPureWightmanField4D false 0 f₀
          (evalPureStarWord F₀.toPureWightmanField4D (q :: w'')) = 0 from hih, map_zero])
  have hdense := standardWightman_reeh_schlieder_star_cyclicity F₀ Metric.isOpen_ball
    (⟨a₀, Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2)⟩ : 𝒪'.Nonempty)
  have hcf0 : F₀.field 0 (conjTestFn f₀) ⟨F₀.Ω, F₀.Ω_mem_domain⟩ = 0 := by
    apply Subtype.ext; refine eq_zero_of_orth_dense_span hdense ?_
    rintro _ ⟨w, hw, rfl⟩
    cases w with
    | nil => exact hvac_orth
    | cons p w' =>
      have hadj := F₀.field_adj_inner 0 (conjTestFn f₀)
        ⟨F₀.Ω, F₀.Ω_mem_domain⟩ (evalPureStarWord F₀.toPureWightmanField4D (p :: w'))
      rw [show conjTestFn (conjTestFn f₀) = f₀ by ext x; simp [conjTestFn_apply], hself] at hadj
      rw [hadj, hkill_word (p :: w') (List.cons_ne_nil p w') hw, ZeroMemClass.coe_zero, inner_zero_right]
  have hcf_zero : F₀.field 0 (conjTestFn f₀) = 0 :=
    standardWightman_reeh_schlieder_star_field_separability F₀ (Or.inl hcomm) Metric.isOpen_ball
      ⟨a₀, Metric.mem_ball_self (by norm_num)⟩
      (fun x hx y hy => hsp_pair x (Metric.ball_subset_closedBall hx) y (Metric.ball_subset_closedBall hy))
      false 0 (f := conjTestFn f₀) (fun x hx => hf₀_supp (by simpa [conjTestFn_apply] using hx)) hcf0
  have hsq : ⟪(F₀.field 0 f₀ ⟨F₀.Ω, F₀.Ω_mem_domain⟩ : E), (F₀.field 0 f₀ ⟨F₀.Ω, F₀.Ω_mem_domain⟩ : E)⟫_ℂ = 0 := by
    rw [F₀.field_adj_inner 0 f₀, hself, hcf_zero, LinearMap.zero_apply, ZeroMemClass.coe_zero, inner_zero_right]
  rw [inner_self_eq_zero] at hsq
  exact hf₀_pos.ne' (by simp [hsq])

private theorem pauliDoubled_strict_separation_4d {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (F₀ : StandardWightmanField4D scalarSpinorRep E) (hself : F₀.fieldAdj = F₀.field)
    (hvac_regen) (hcomm : PureStarOpSpacelikeComm F₀.toPureWightmanField4D)
    {f₀ : TestFn4D} (hf₀_supp : Function.support f₀ ⊆ Metric.ball (0 : Momentum) 1)
    (hf₀_pos : 0 < ‖(F₀.field 0 f₀ ⟨F₀.Ω, F₀.Ω_mem_domain⟩ : E)‖)
    (hvac_orth : ⟪(F₀.field 0 (conjTestFn f₀) ⟨F₀.Ω, F₀.Ω_mem_domain⟩ : E), F₀.Ω⟫_ℂ = 0) :
    let F := pauliDoubledField F₀ hself hvac_regen
    WeakLocalCommutativity4D F ∧
    (∃ Θ : WithLp 2 (E × E) ≃ₗᵢ⋆[ℂ] WithLp 2 (E × E), IsCPTOperatorOn4D F Θ) ∧
    ¬ StrictRightStatisticsLocality F ∧
    ¬ RightStatisticsLocality F ∧
    ¬ PureStarOpSpacelikeAnticomm F.toPureWightmanField4D := by
  intro F
  have hloc0 : RightStatisticsLocality F₀ :=
    ⟨fun _ => hcomm, fun hodd => absurd ⟨0, rfl⟩ (Nat.not_even_iff_odd.mpr hodd)⟩
  have hΘ := pauliDoubledCptOp_isCPTOperator F₀ hself hvac_regen hloc0
  have hwlc : WeakLocalCommutativity4D F :=
    cpt_implies_wlc_4d F isHolomorphicSpinorRep_trivialBoson2 (isCPTIsometryOn4D_of_isCPTOperatorOn4D hΘ)
  let a₀ : Momentum := ![0, 10, 0, 0]
  have hsep_of_supp : ∀ g : TestFn4D, Function.support g ⊆ Metric.ball a₀ (1 / 2) →
      StrictSpacelikeSeparated f₀ g := fun g hg x hx y hy => by
    have hx' : x ∈ Metric.closedBall (0 : Momentum) 1 :=
      closure_minimal (hf₀_supp.trans Metric.ball_subset_closedBall) isClosed_closedBall hx
    have hy' : y ∈ Metric.closedBall a₀ (1 / 2) :=
      closure_minimal (hg.trans Metric.ball_subset_closedBall) isClosed_closedBall hy
    rw [Metric.mem_closedBall, dist_zero_right] at hx'
    rw [Metric.mem_closedBall, dist_eq_norm] at hy'
    have hx0 : |x 0| ≤ 1 := by simpa [Real.norm_eq_abs] using (norm_le_pi_norm x 0).trans hx'
    have hx1 : |x 1| ≤ 1 := by simpa [Real.norm_eq_abs] using (norm_le_pi_norm x 1).trans hx'
    have hy0 : |y 0| ≤ 1 / 2 := by simpa [a₀, Real.norm_eq_abs] using (norm_le_pi_norm (y - a₀) 0).trans hy'
    have hy1 : |y 1 - 10| ≤ 1 / 2 := by simpa [a₀, Real.norm_eq_abs] using (norm_le_pi_norm (y - a₀) 1).trans hy'
    have hd0 : |x 0 - y 0| ≤ 3 / 2 := by
      have htri := abs_sub_le (x 0) 0 (y 0)
      simp only [sub_zero, zero_sub, abs_neg] at htri
      linarith
    have hd1 : 8 ≤ y 1 - x 1 := by linarith [(abs_le.mp hx1).2, (abs_le.mp hy1).1]
    change minkNormSq (x - y) < 0; rw [minkNormSq_eq]; simp only [Pi.sub_apply]
    have h0sq : (x 0 - y 0) ^ 2 ≤ 9 / 4 := by
      rw [← sq_abs (x 0 - y 0)]; nlinarith [abs_nonneg (x 0 - y 0)]
    nlinarith [sq_nonneg (x 2 - y 2), sq_nonneg (x 3 - y 3)]
  have h01_snd (f g : TestFn4D) :
      (WithLp.ofLp (pureFieldOrAdj F.toPureWightmanField4D false 0 f
        (pureFieldOrAdj F.toPureWightmanField4D false 1 g ⟨F.Ω, F.Ω_mem_domain⟩) : WithLp 2 (E × E))).2 =
        -(F₀.field 0 f (F₀.field 0 g ⟨F₀.Ω, F₀.Ω_mem_domain⟩) : E) := by
    rw [pauliDoubledField_field_zero_snd]
    exact congr_arg (fun x => -(F₀.field 0 f x : E))
      (Subtype.ext (pauliDoubledField_field_one_snd F₀ hself hvac_regen false g _))
  have h10_snd (f g : TestFn4D) :
      (WithLp.ofLp (pureFieldOrAdj F.toPureWightmanField4D false 1 g
        (pureFieldOrAdj F.toPureWightmanField4D false 0 f ⟨F.Ω, F.Ω_mem_domain⟩) : WithLp 2 (E × E))).2 =
        (F₀.field 0 g (F₀.field 0 f ⟨F₀.Ω, F₀.Ω_mem_domain⟩) : E) := by
    rw [pauliDoubledField_field_one_snd]
    exact congr_arg (fun x => (F₀.field 0 g x : E))
      (Subtype.ext (pauliDoubledField_field_zero_fst F₀ hself hvac_regen false f _))
  have h00_fst (f g : TestFn4D) :
      (WithLp.ofLp (pureFieldOrAdj F.toPureWightmanField4D false 0 f
        (pureFieldOrAdj F.toPureWightmanField4D false 0 g ⟨F.Ω, F.Ω_mem_domain⟩) : WithLp 2 (E × E))).1 =
        (F₀.field 0 f (F₀.field 0 g ⟨F₀.Ω, F₀.Ω_mem_domain⟩) : E) := by
    rw [pauliDoubledField_field_zero_fst]
    exact congr_arg (fun x => (F₀.field 0 f x : E))
      (Subtype.ext (pauliDoubledField_field_zero_fst F₀ hself hvac_regen false g _))
  have hnot_strict : ¬ StrictRightStatisticsLocality F := fun hloc =>
    scalar_two_field_nonvanishing_contradiction F₀ hself hcomm hf₀_supp hf₀_pos hvac_orth fun g hg => by
      have hcomm' := hloc false false 0 1 f₀ g (hsep_of_supp g hg) ⟨F.Ω, F.Ω_mem_domain⟩
      simp only [trivialBosonSpinorRep2, pow_zero, one_smul] at hcomm'
      have h2 := (h01_snd f₀ g).symm.trans
        ((congr_arg (fun u : F.domain => (WithLp.ofLp (u : WithLp 2 (E × E))).2) hcomm').trans (h10_snd f₀ g))
      have hswap := sub_eq_zero.mp (hcomm false false 0 0 f₀ g
        (spacelikeSeparated_of_strict (hsep_of_supp g hg)) ⟨F₀.Ω, F₀.Ω_mem_domain⟩)
      simp only [pureFieldOrAdj, Bool.false_eq_true, ↓reduceIte] at hswap
      rw [← congr_arg Subtype.val hswap] at h2
      apply Subtype.ext
      have htwo : (2 : ℂ) • (F₀.field 0 f₀ (F₀.field 0 g ⟨F₀.Ω, F₀.Ω_mem_domain⟩) : E) = 0 := by
        rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp h2.symm
      exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero
  have hnot_anti : ¬ PureStarOpSpacelikeAnticomm F.toPureWightmanField4D := fun hanti =>
    scalar_two_field_nonvanishing_contradiction F₀ hself hcomm hf₀_supp hf₀_pos hvac_orth fun g hg => by
      have ha := hanti false false 0 0 f₀ g (spacelikeSeparated_of_strict (hsep_of_supp g hg)) ⟨F.Ω, F.Ω_mem_domain⟩
      have h1 := congr_arg (fun u : F.domain => (WithLp.ofLp (u : WithLp 2 (E × E))).1) ha
      rw [Submodule.coe_add, WithLp.ofLp_add, Prod.fst_add, h00_fst f₀ g, h00_fst g f₀,
        ZeroMemClass.coe_zero, WithLp.ofLp_zero, Prod.fst_zero] at h1
      have hswap := sub_eq_zero.mp (hcomm false false 0 0 f₀ g
        (spacelikeSeparated_of_strict (hsep_of_supp g hg)) ⟨F₀.Ω, F₀.Ω_mem_domain⟩)
      simp only [pureFieldOrAdj, Bool.false_eq_true, ↓reduceIte] at hswap
      rw [← congr_arg Subtype.val hswap, ← two_smul ℂ] at h1
      exact Subtype.ext ((smul_eq_zero.mp h1).resolve_left two_ne_zero)
  exact ⟨hwlc, ⟨prodDiagAntiunitary (generalCptOp F₀ isHolomorphicSpinorRep_scalar hloc0), hΘ⟩,
    hnot_strict, fun h => hnot_strict (strictRightStatisticsLocality_of_rightStatisticsLocality h), hnot_anti⟩

/-! ### Section 2: 4D Free-Scalar Strict Separation Witness & Free-Field Jost Instantiations -/

/-- Explicit diagonal antiunitary CPT operator `Θ₀ ⊕ Θ₀` on `DoubleBosonicHilbert m`. -/
def nonLocalCptOp {m : ℝ} (hm : 0 < m) :
    DoubleBosonicHilbert m ≃ₗᵢ⋆[ℂ] DoubleBosonicHilbert m :=
  let hloc0 : RightStatisticsLocality (freeScalarStandardWightmanField hm) :=
    ⟨fun _ => freeScalarPureWightmanField_star_comm hm, fun hodd => absurd ⟨0, rfl⟩ (Nat.not_even_iff_odd.mpr hodd)⟩
  prodDiagAntiunitary (generalCptOp (freeScalarStandardWightmanField hm) isHolomorphicSpinorRep_scalar hloc0)

/-- `nonLocalCptOp hm` satisfies `IsCPTOperatorOn4D (nonLocalWLCField hm)`. -/
theorem nonLocalCptOp_isCPTOperator {m : ℝ} (hm : 0 < m) :
    IsCPTOperatorOn4D (nonLocalWLCField hm) (nonLocalCptOp hm) :=
  pauliDoubledCptOp_isCPTOperator (freeScalarStandardWightmanField hm) rfl _
    ⟨fun _ => freeScalarPureWightmanField_star_comm hm, fun hodd => absurd ⟨0, rfl⟩ (Nat.not_even_iff_odd.mpr hodd)⟩

private lemma freeScalar_field_vac_orth {m : ℝ} (hm : 0 < m) (f : TestFn4D) :
    ⟪(freeScalarDomainOp hm f ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ :
        BosonicFockHilbert m), bosonicFockVac m⟫_ℂ = 0 := by
  have hsymm : (fockDomEquiv m).symm ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ = bosonVac m :=
    fockDomEmbed_injective m (congr_arg Subtype.val ((fockDomEquiv m).apply_symm_apply _))
  change ⟪fockDomEmbed m (freeScalarField hm (schwartzToFreeTestFn hm f) ((fockDomEquiv m).symm _)),
    fockDomEmbed m (bosonVac m)⟫_ℂ = 0
  rw [hsymm, fockDomEmbed_inner]
  simp only [freeScalarField, LinearMap.add_apply, bosonAnnihil, bosonCreate, bosonVac, fockVac,
    annihilOp_single_zero, zero_add, createOp_single]
  exact fockInner_single_ne (onShellMeasure m) (show (1 : ℕ) ≠ 0 by omega) _ _

/-- **Strict Separation Theorem (`WLC + CPT` Holds While Spacelike Locality Fails):**
`nonLocalWLCField hm` (`m > 0`) is a genuine 4D `StandardWightmanField4D` that:
1. admits the antiunitary CPT operator `nonLocalCptOp hm` (`IsCPTOperatorOn4D`);
2. satisfies `WeakLocalCommutativity4D` at every real Jost point for every `m, b, α`;
3. fails `StrictRightStatisticsLocality`, `RightStatisticsLocality`, and
   `PureStarOpSpacelikeAnticomm`.

Note: because this witness is built on the direct-sum Fock space `H₀ ⊕ H₀`, it does not have a
unique translation-invariant vacuum (`(Ω₀, 0)` and `(0, Ω₀)` are both Poincaré-invariant); this is
permitted because `StandardWightmanField4D` does not include a vacuum-uniqueness axiom. -/
theorem nonlocal_wlc_cpt_strict_separation_4d {m : ℝ} (hm : 0 < m) :
    WeakLocalCommutativity4D (nonLocalWLCField hm) ∧
    (∃ Θ : DoubleBosonicHilbert m ≃ₗᵢ⋆[ℂ] DoubleBosonicHilbert m,
      IsCPTOperatorOn4D (nonLocalWLCField hm) Θ) ∧
    ¬ StrictRightStatisticsLocality (nonLocalWLCField hm) ∧
    ¬ RightStatisticsLocality (nonLocalWLCField hm) ∧
    ¬ PureStarOpSpacelikeAnticomm (nonLocalWLCField hm).toPureWightmanField4D :=
  (freeScalar_reeh_schlieder_unit_ball_witness hm).2.2.elim fun f₀ hf₀ =>
    pauliDoubled_strict_separation_4d (freeScalarStandardWightmanField hm) rfl _
      (freeScalarPureWightmanField_star_comm hm) hf₀.1 hf₀.2 (freeScalar_field_vac_orth hm (conjTestFn f₀))

/-- **Concrete Free-Field Instantiations of `jost_wlc_iff_cpt_4d`:**
Both 4D free massive Klein–Gordon (`m > 0`) and 4D free massive Dirac (`m > 0`) satisfy
`WeakLocalCommutativity4D`, `WeakLocalCommutativityNearJost4D`, and unique `IsCPTOperatorOn4D`. -/
theorem freeScalar_and_freeDirac_jost_wlc_cpt_4d {m : ℝ} (hm : 0 < m) :
    let Fs := freeScalarStandardWightmanField hm
    let Fd := freeDiracStandardWightmanField hm
    (WeakLocalCommutativity4D Fs ∧ WeakLocalCommutativityNearJost4D Fs ∧
      ∃! Θ : BosonicFockHilbert m ≃ₗᵢ⋆[ℂ] BosonicFockHilbert m, IsCPTOperatorOn4D Fs Θ) ∧
    (WeakLocalCommutativity4D Fd ∧ WeakLocalCommutativityNearJost4D Fd ∧
      ∃! Θ : FermionicFockHilbert m ≃ₗᵢ⋆[ℂ] FermionicFockHilbert m, IsCPTOperatorOn4D Fd Θ) := by
  let Fs := freeScalarStandardWightmanField hm
  let Fd := freeDiracStandardWightmanField hm
  have hlocs : RightStatisticsLocality Fs :=
    ⟨fun _ => freeScalarPureWightmanField_star_comm hm, fun hodd => absurd ⟨0, rfl⟩ (Nat.not_even_iff_odd.mpr hodd)⟩
  have hlocd : RightStatisticsLocality Fd :=
    ⟨fun hev => absurd hev (Nat.not_even_iff_odd.mpr ⟨0, rfl⟩), fun _ => freeDiracPureWightmanField_star_anticomm hm⟩
  have hws : WeakLocalCommutativity4D Fs :=
    weakLocalCommutativity_of_locality Fs isHolomorphicSpinorRep_scalar hlocs
  have hwd : WeakLocalCommutativity4D Fd :=
    weakLocalCommutativity_of_locality Fd isHolomorphicSpinorRep_dirac4D hlocd
  have his := jost_wlc_iff_cpt_4d Fs isHolomorphicSpinorRep_scalar
  have hid := jost_wlc_iff_cpt_4d Fd isHolomorphicSpinorRep_dirac4D
  exact ⟨⟨hws, his.2.2.2.mpr hws, his.2.1.mp hws⟩, ⟨hwd, hid.2.2.2.mpr hwd, hid.2.1.mp hwd⟩⟩

end
end SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D
