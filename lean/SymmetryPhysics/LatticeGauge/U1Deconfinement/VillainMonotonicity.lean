/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1Deconfinement.VillainSemigroup

/-!
# Coupling `β`-Monotonicity & Minimal-Box Exact Formula for 4D `U(1)` Villain LGT

1. **Exact Coupling `β`-Monotonicity** (`boxVillainWilsonExpect_mono_beta`):
   Combines the exact `S¹` Villain heat-kernel convolution semigroup (`integral_villainWeightU1_mul_shift`),
   Ginibre's second correlation inequality (`ginibre_G2_posCos`), and the torus approximate identity
   (`tendsto_approxId_u1Torus`) to prove
   `(boxVillainWilsonExpect L β₁ q J).re ≤ (boxVillainWilsonExpect L β₂ q J).re`
   for ALL `0 < β₁ ≤ β₂`, every box `Λ_L`, every integer charge `q`, and every current `J`.
2. **Minimal-Box Exact Evaluation** (`boxVillain_minimalBox_exact`):
   On the minimal 2D box `minBoxL R T = ![R + 1, 1, 1, T + 1]`,
   `(boxVillainWilsonExpect (minBoxL R T) β q (boxInteriorRectLoopCurrent (minBoxL R T) 0 R T)).re = exp(-(q² R T) / (2 β))`.
-/

namespace SymmetryPhysics.LatticeGauge.U1Deconfinement

open scoped Real ENNReal BigOperators
open MeasureTheory Filter
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain SymmetryPhysics.LatticeGauge.U1Coulomb

noncomputable section

/-! ### 1. Coupling `β`-Monotonicity for the Exact 4D Villain Action -/

section BetaMonotonicity

private lemma sumPi_integral_eq {α β : Type*} [Fintype α] [Fintype β]
    (H : U1Torus α → U1Torus β → ℝ) (hH : Continuous (Function.uncurry H)) :
    ∫ z : U1Torus (α ⊕ β), H (z ∘ Sum.inl) (z ∘ Sum.inr) ∂(μU1Torus (α ⊕ β)) =
      ∫ A : U1Torus α, (∫ ψ : U1Torus β, H A ψ ∂(μU1Torus β)) ∂(μU1Torus α) := by
  have hmp : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : α ⊕ β => U1))
      (μU1Torus (α ⊕ β)) ((μU1Torus α).prod (μU1Torus β)) :=
    measurePreserving_sumPiEquivProdPi (fun _ : α ⊕ β => u1HaarMeasure)
  have h1 := hmp.integral_comp' (g := Function.uncurry H)
  change ∫ z : U1Torus (α ⊕ β), H (z ∘ Sum.inl) (z ∘ Sum.inr) ∂(μU1Torus (α ⊕ β)) =
      ∫ y : U1Torus α × U1Torus β, Function.uncurry H y ∂((μU1Torus α).prod (μU1Torus β)) at h1
  rw [integral_prod _ (hH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] at h1
  exact h1

private lemma betaMono_isGinibreWeight (L : Fin 4 → ℕ) {β₂ γ : ℝ} (hβ₂ : 0 < β₂) (hγ : 0 < γ) :
    IsGinibreWeight (ι := BoxCell L 1 ⊕ BoxCell L 2) (fun z =>
      (∏ p : BoxCell L 2, villainWeightU1 β₂ (boxPlaqAngle L (z ∘ Sum.inl) p - z (Sum.inr p))) *
      (∏ p : BoxCell L 2, villainWeightU1 γ (z (Sum.inr p)))) := by
  refine isGinibreWeight_mul ?_ ?_
  · refine isGinibreWeight_finset_prod Finset.univ _ fun p _ => ?_
    let L1 : U1Torus (BoxCell L 1 ⊕ BoxCell L 2) →+ U1 :=
      { toFun := fun z => linearU1Hom (plaqInc L p) (z ∘ Sum.inl) - z (Sum.inr p)
        map_zero' := by simp
        map_add' := fun u v => by
          change linearU1Hom (plaqInc L p) ((u ∘ Sum.inl) + (v ∘ Sum.inl)) - (u (Sum.inr p) + v (Sum.inr p)) = _
          rw [map_add]; abel }
    have hContL1 : Continuous L1 :=
      ((continuous_linearU1Hom (plaqInc L p)).comp (continuous_pi fun e => continuous_apply (Sum.inl e))).sub
        (continuous_apply (Sum.inr p))
    have hEq : (fun z : U1Torus (BoxCell L 1 ⊕ BoxCell L 2) =>
        villainWeightU1 β₂ (boxPlaqAngle L (z ∘ Sum.inl) p - z (Sum.inr p))) =
        fun z => villainWeightU1 β₂ (L1 z) :=
      funext fun z => by simp only [boxPlaqAngle_eq_linearU1Hom, L1, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [hEq]
    exact isGinibreWeight_villainWeightU1_comp hβ₂ L1 hContL1
  · refine isGinibreWeight_finset_prod Finset.univ _ fun p _ => ?_
    let L2 : U1Torus (BoxCell L 1 ⊕ BoxCell L 2) →+ U1 :=
      { toFun := fun z => z (Sum.inr p), map_zero' := rfl, map_add' := fun _ _ => rfl }
    exact isGinibreWeight_villainWeightU1_comp hγ L2 (continuous_apply (Sum.inr p))

private lemma betaMono_GN_isPosCos (L : Fin 4 → ℕ) (N : ℕ) :
    IsPosCos (ι := BoxCell L 1 ⊕ BoxCell L 2)
      (fun z => ∏ p : BoxCell L 2, approxKernel1 N (z (Sum.inr p))) := by
  refine isPosCos_finset_prod Finset.univ _ fun p _ => ?_
  have hBase : IsPosCos (fun z : U1Torus (BoxCell L 1 ⊕ BoxCell L 2) => 1 + u1Cos (z (Sum.inr p))) := by
    have hEq : (fun z : U1Torus (BoxCell L 1 ⊕ BoxCell L 2) => 1 + u1Cos (z (Sum.inr p))) =
        fun z => 1 + u1TorusCos (fun x => if x = Sum.inr p then (1 : ℤ) else 0) z := funext fun z => by
      congr 1; unfold u1TorusCos u1TorusChar u1Cos; congr 1
      rw [Finset.prod_eq_single (Sum.inr p) (fun x _ hx => by simp [hx])
        (fun h => absurd (Finset.mem_univ _) h)]; simp
    rw [hEq]; exact isPosCos_add (isPosCos_const zero_le_one) (isPosCos_u1TorusCos _)
  have hPow : ∀ m : ℕ, IsPosCos (fun z : U1Torus (BoxCell L 1 ⊕ BoxCell L 2) =>
      (1 + u1Cos (z (Sum.inr p))) ^ m) := fun m => by
    induction m with
    | zero => simpa using isPosCos_const (ι := BoxCell L 1 ⊕ BoxCell L 2) zero_le_one
    | succ m ih => simp_rw [pow_succ]; exact isPosCos_mul ih hBase
  exact hPow N

private lemma integral_pos_of_continuous_pos {α : Type*} [Fintype α]
    (F : U1Torus α → ℝ) (hF : Continuous F) (hPos : ∀ x, 0 < F x) :
    0 < ∫ x : U1Torus α, F x ∂(μU1Torus α) := by
  obtain ⟨x₀, _, hMin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hF.continuousOn
  have hLe : F x₀ ≤ ∫ x : U1Torus α, F x ∂(μU1Torus α) := by
    rw [show F x₀ = ∫ _x : U1Torus α, F x₀ ∂(μU1Torus α) by simp]
    exact integral_mono (integrable_const _)
      (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      fun x => hMin (Set.mem_univ x)
  exact lt_of_lt_of_le (hPos x₀) hLe

private lemma integral_mul_approxKernel_pos {α : Type*} [Fintype α]
    (F : U1Torus α → ℝ) (hF : Continuous F) (hPos : ∀ x, 0 < F x) (N : ℕ) :
    0 < ∫ ψ : U1Torus α, F ψ * (∏ i : α, approxKernel1 N (ψ i)) ∂(μU1Torus α) := by
  obtain ⟨ψ₀, _, hMin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hF.continuousOn
  have hKCont : Continuous (fun ψ : U1Torus α => ∏ i : α, approxKernel1 N (ψ i)) :=
    continuous_finsetProd _ fun i _ => (continuous_approxKernel1 N).comp (continuous_apply i)
  have hDpos : 0 < ∫ ψ : U1Torus α, (∏ i : α, approxKernel1 N (ψ i)) ∂(μU1Torus α) := by
    unfold μU1Torus; rw [integral_fintype_prod_eq_prod]
    exact Finset.prod_pos fun _ _ => integral_approxKernel1_pos N
  have hLe : F ψ₀ * (∫ ψ : U1Torus α, (∏ i : α, approxKernel1 N (ψ i)) ∂(μU1Torus α)) ≤
      ∫ ψ : U1Torus α, F ψ * (∏ i : α, approxKernel1 N (ψ i)) ∂(μU1Torus α) := by
    rw [← integral_const_mul]
    exact integral_mono ((continuous_const.mul hKCont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((hF.mul hKCont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      fun ψ => mul_le_mul_of_nonneg_right (hMin (Set.mem_univ ψ)) (Finset.prod_nonneg fun _ _ => approxKernel1_nonneg N _)
  exact lt_of_lt_of_le (mul_pos (hPos ψ₀) hDpos) hLe

private def betaMonoK (L : Fin 4 → ℕ) (β₂ γ : ℝ) (A : BoxConfig4D L) (ψ : U1Torus (BoxCell L 2)) : ℝ :=
  (∏ p : BoxCell L 2, villainWeightU1 β₂ (boxPlaqAngle L A p - ψ p)) *
  (∏ p : BoxCell L 2, villainWeightU1 γ (ψ p))

private lemma continuous_betaMonoK (L : Fin 4 → ℕ) {β₂ γ : ℝ} (hβ₂ : 0 < β₂) (hγ : 0 < γ) :
    Continuous (Function.uncurry (betaMonoK L β₂ γ)) :=
  (continuous_finsetProd _ fun p _ => (continuous_villainWeightU1 hβ₂).comp
    (((continuous_boxPlaqAngle L p).comp continuous_fst).sub ((continuous_apply p).comp continuous_snd))).mul
  (continuous_finsetProd _ fun p _ => (continuous_villainWeightU1 hγ).comp ((continuous_apply p).comp continuous_snd))

private lemma continuous_betaMonoK_swap (L : Fin 4 → ℕ) {β₂ γ : ℝ} (hβ₂ : 0 < β₂) (hγ : 0 < γ) :
    Continuous (Function.uncurry (fun (ψ : U1Torus (BoxCell L 2)) (A : BoxConfig4D L) =>
      betaMonoK L β₂ γ A ψ)) := by
  have hEq : Function.uncurry (fun (ψ : U1Torus (BoxCell L 2)) (A : BoxConfig4D L) =>
      betaMonoK L β₂ γ A ψ) = Function.uncurry (betaMonoK L β₂ γ) ∘ Prod.swap := by
    ext ⟨ψ, A⟩; rfl
  rw [hEq]
  exact (continuous_betaMonoK L hβ₂ hγ).comp continuous_swap

private lemma continuous_betaMonoK_left (L : Fin 4 → ℕ) {β₂ γ : ℝ} (hβ₂ : 0 < β₂) (hγ : 0 < γ)
    (ψ : U1Torus (BoxCell L 2)) : Continuous (fun A : BoxConfig4D L => betaMonoK L β₂ γ A ψ) := by
  have hEq : (fun A : BoxConfig4D L => betaMonoK L β₂ γ A ψ) =
      Function.uncurry (betaMonoK L β₂ γ) ∘ fun A => (A, ψ) := by
    ext A; rfl
  rw [hEq]
  exact (continuous_betaMonoK L hβ₂ hγ).comp (continuous_id.prodMk continuous_const)

private lemma integral_betaMonoK_psi (L : Fin 4 → ℕ) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hLt : β₁ < β₂)
    (A : BoxConfig4D L) :
    let γ : ℝ := β₁ * β₂ / (β₂ - β₁)
    ∫ ψ : U1Torus (BoxCell L 2), betaMonoK L β₂ γ A ψ ∂(μU1Torus (BoxCell L 2)) =
      (Real.sqrt (β₁ / (2 * Real.pi * β₂ * γ))) ^ Fintype.card (BoxCell L 2) * boxVillainWeight L β₁ A := by
  intro γ
  have hProd : ∀ ψ : U1Torus (BoxCell L 2), betaMonoK L β₂ γ A ψ =
      ∏ p : BoxCell L 2, (villainWeightU1 β₂ (boxPlaqAngle L A p - ψ p) * villainWeightU1 γ (ψ p)) := fun ψ => by
    unfold betaMonoK; rw [Finset.prod_mul_distrib]
  have hConv : ∀ φ : U1,
      ∫ u : U1, villainWeightU1 β₂ (φ - u) * villainWeightU1 γ u ∂u1HaarMeasure =
        Real.sqrt (β₁ / (2 * Real.pi * β₂ * γ)) * villainWeightU1 β₁ φ :=
    fun φ => integral_villainWeightU1_mul_shift hβ₁ hLt φ
  simp_rw [hProd]; unfold μU1Torus
  rw [integral_fintype_prod_eq_prod (f := fun p u => villainWeightU1 β₂ (boxPlaqAngle L A p - u) * villainWeightU1 γ u)]
  simp_rw [hConv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rfl

private lemma betaMono_gn_integral (L : Fin 4 → ℕ) {β₂ γ : ℝ} (hβ₂ : 0 < β₂) (hγ : 0 < γ)
    (f : BoxConfig4D L → ℝ) (hf : Continuous f) (N : ℕ) :
    ∫ z : U1Torus (BoxCell L 1 ⊕ BoxCell L 2),
      f (z ∘ Sum.inl) * (∏ p : BoxCell L 2, approxKernel1 N (z (Sum.inr p))) *
        betaMonoK L β₂ γ (z ∘ Sum.inl) (z ∘ Sum.inr) ∂(μU1Torus (BoxCell L 1 ⊕ BoxCell L 2)) =
    ∫ ψ : U1Torus (BoxCell L 2),
      (∫ A : BoxConfig4D L, f A * betaMonoK L β₂ γ A ψ ∂(μBox4D L)) *
        (∏ p : BoxCell L 2, approxKernel1 N (ψ p)) ∂(μU1Torus (BoxCell L 2)) := by
  have hContK := continuous_betaMonoK L hβ₂ hγ
  have hC : Continuous (Function.uncurry (fun (A : BoxConfig4D L) (ψ : U1Torus (BoxCell L 2)) =>
      (f A * betaMonoK L β₂ γ A ψ) * (∏ p : BoxCell L 2, approxKernel1 N (ψ p)))) :=
    ((hf.comp continuous_fst).mul hContK).mul
      (continuous_finsetProd _ fun p _ => (continuous_approxKernel1 N).comp ((continuous_apply p).comp continuous_snd))
  have h1 : (fun z : U1Torus (BoxCell L 1 ⊕ BoxCell L 2) =>
      f (z ∘ Sum.inl) * (∏ p : BoxCell L 2, approxKernel1 N (z (Sum.inr p))) *
        betaMonoK L β₂ γ (z ∘ Sum.inl) (z ∘ Sum.inr)) =
      fun z => (f (z ∘ Sum.inl) * betaMonoK L β₂ γ (z ∘ Sum.inl) (z ∘ Sum.inr)) *
        (∏ p : BoxCell L 2, approxKernel1 N ((z ∘ Sum.inr) p)) :=
    funext fun z => by dsimp only [Function.comp_apply]; ring
  rw [h1, sumPi_integral_eq (fun A ψ => (f A * betaMonoK L β₂ γ A ψ) * (∏ p, approxKernel1 N (ψ p))) hC,
    integral_integral_swap (hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ψ => integral_mul_const _ _)

private lemma betaMono_base_integral (L : Fin 4 → ℕ) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hLt : β₁ < β₂)
    (f : BoxConfig4D L → ℝ) (hf : Continuous f) :
    let γ : ℝ := β₁ * β₂ / (β₂ - β₁)
    ∫ z : U1Torus (BoxCell L 1 ⊕ BoxCell L 2),
      f (z ∘ Sum.inl) * betaMonoK L β₂ γ (z ∘ Sum.inl) (z ∘ Sum.inr) ∂(μU1Torus (BoxCell L 1 ⊕ BoxCell L 2)) =
    (Real.sqrt (β₁ / (2 * Real.pi * β₂ * γ))) ^ Fintype.card (BoxCell L 2) *
      ∫ A : BoxConfig4D L, f A * boxVillainWeight L β₁ A ∂(μBox4D L) := by
  intro γ
  have hβ₂ : 0 < β₂ := lt_trans hβ₁ hLt
  have hγ : 0 < γ := div_pos (mul_pos hβ₁ hβ₂) (sub_pos.mpr hLt)
  have hIntPsi : ∀ A : BoxConfig4D L,
      ∫ ψ : U1Torus (BoxCell L 2), betaMonoK L β₂ γ A ψ ∂(μU1Torus (BoxCell L 2)) =
        (Real.sqrt (β₁ / (2 * Real.pi * β₂ * γ))) ^ Fintype.card (BoxCell L 2) * boxVillainWeight L β₁ A :=
    fun A => integral_betaMonoK_psi L hβ₁ hLt A
  rw [sumPi_integral_eq (fun A ψ => f A * betaMonoK L β₂ γ A ψ)
    ((hf.comp continuous_fst).mul (continuous_betaMonoK L hβ₂ hγ))]
  simp_rw [integral_const_mul, hIntPsi, mul_left_comm (f _), integral_const_mul]
  rfl

private lemma betaMono_tendsto_ratio (L : Fin 4 → ℕ) {β₂ γ : ℝ} (hβ₂ : 0 < β₂) (hγ : 0 < γ)
    (q : ℤ) (J : BCochain ℤ L 1) :
    Tendsto (fun N : ℕ =>
      (∫ z : U1Torus (BoxCell L 1 ⊕ BoxCell L 2),
        u1TorusCos (fun e => q * J e) (z ∘ Sum.inl) *
          (∏ p : BoxCell L 2, approxKernel1 N (z (Sum.inr p))) *
          betaMonoK L β₂ γ (z ∘ Sum.inl) (z ∘ Sum.inr) ∂(μU1Torus (BoxCell L 1 ⊕ BoxCell L 2))) /
      (∫ z : U1Torus (BoxCell L 1 ⊕ BoxCell L 2),
        (∏ p : BoxCell L 2, approxKernel1 N (z (Sum.inr p))) *
          betaMonoK L β₂ γ (z ∘ Sum.inl) (z ∘ Sum.inr) ∂(μU1Torus (BoxCell L 1 ⊕ BoxCell L 2))))
      atTop (nhds ((boxVillainWilsonExpect L β₂ q J).re)) := by
  let Fnum : U1Torus (BoxCell L 2) → ℝ := fun ψ =>
    ∫ A : BoxConfig4D L, u1TorusCos (fun e => q * J e) A * betaMonoK L β₂ γ A ψ ∂(μBox4D L)
  let Fden : U1Torus (BoxCell L 2) → ℝ := fun ψ =>
    ∫ A : BoxConfig4D L, betaMonoK L β₂ γ A ψ ∂(μBox4D L)
  have hContFnum : Continuous Fnum :=
    continuous_integral_compact (μBox4D L) (fun ψ A => u1TorusCos (fun e => q * J e) A * betaMonoK L β₂ γ A ψ)
      (((continuous_u1TorusCos _).comp continuous_snd).mul (continuous_betaMonoK_swap L hβ₂ hγ))
  have hContFden : Continuous Fden :=
    continuous_integral_compact (μBox4D L) (fun ψ A => betaMonoK L β₂ γ A ψ)
      (continuous_betaMonoK_swap L hβ₂ hγ)
  have hFden0 : Fden 0 = (villainWeightU1 γ 0) ^ Fintype.card (BoxCell L 2) * boxVillainZ L β₂ := by
    dsimp only [Fden]; unfold betaMonoK; simp only [Pi.zero_apply, sub_zero, Finset.prod_const, Finset.card_univ]
    rw [integral_mul_const, mul_comm]; rfl
  have hFnum0 : Fnum 0 = (villainWeightU1 γ 0) ^ Fintype.card (BoxCell L 2) *
      ∫ A : BoxConfig4D L, u1TorusCos (fun e => q * J e) A * boxVillainWeight L β₂ A ∂(μBox4D L) := by
    dsimp only [Fnum]; unfold betaMonoK; simp only [Pi.zero_apply, sub_zero, Finset.prod_const, Finset.card_univ]
    simp_rw [← mul_assoc]; rw [integral_mul_const, mul_comm]; rfl
  have hFden0Pos : 0 < Fden 0 := by
    rw [hFden0]; exact mul_pos (pow_pos (villainWeightU1_pos hγ 0) _) (boxVillainZ_pos L hβ₂)
  have hTarget : Fnum 0 / Fden 0 = (boxVillainWilsonExpect L β₂ q J).re := by
    rw [hFnum0, hFden0, mul_div_mul_left _ _ (pow_pos (villainWeightU1_pos hγ 0) _).ne',
      ← boxVillainSubsetExpectRe_univ L hβ₂ q J]; rfl
  have hLimDiv : Tendsto (fun N : ℕ =>
      ((∫ ψ : U1Torus (BoxCell L 2), Fnum ψ * (∏ p : BoxCell L 2, approxKernel1 N (ψ p)) ∂(μU1Torus (BoxCell L 2))) /
        (∫ ψ : U1Torus (BoxCell L 2), (∏ p : BoxCell L 2, approxKernel1 N (ψ p)) ∂(μU1Torus (BoxCell L 2)))) /
      ((∫ ψ : U1Torus (BoxCell L 2), Fden ψ * (∏ p : BoxCell L 2, approxKernel1 N (ψ p)) ∂(μU1Torus (BoxCell L 2))) /
        (∫ ψ : U1Torus (BoxCell L 2), (∏ p : BoxCell L 2, approxKernel1 N (ψ p)) ∂(μU1Torus (BoxCell L 2)))))
      atTop (nhds (Fnum 0 / Fden 0)) :=
    (tendsto_approxId_u1Torus Fnum hContFnum).div (tendsto_approxId_u1Torus Fden hContFden) hFden0Pos.ne'
  rw [← hTarget]
  refine hLimDiv.congr fun N => ?_
  have hDpos : 0 < ∫ ψ : U1Torus (BoxCell L 2), (∏ p : BoxCell L 2, approxKernel1 N (ψ p)) ∂(μU1Torus (BoxCell L 2)) := by
    unfold μU1Torus; rw [integral_fintype_prod_eq_prod]; exact Finset.prod_pos fun _ _ => integral_approxKernel1_pos N
  have hNum := betaMono_gn_integral L hβ₂ hγ (u1TorusCos (fun e => q * J e)) (continuous_u1TorusCos _) N
  have hDen : (∫ z : U1Torus (BoxCell L 1 ⊕ BoxCell L 2),
        (∏ p : BoxCell L 2, approxKernel1 N (z (Sum.inr p))) *
          betaMonoK L β₂ γ (z ∘ Sum.inl) (z ∘ Sum.inr) ∂(μU1Torus (BoxCell L 1 ⊕ BoxCell L 2))) =
      ∫ ψ : U1Torus (BoxCell L 2), Fden ψ * (∏ p : BoxCell L 2, approxKernel1 N (ψ p)) ∂(μU1Torus (BoxCell L 2)) := by
    have h := betaMono_gn_integral L hβ₂ hγ (fun _ => 1) continuous_const N
    simp only [one_mul] at h; exact h
  rw [hNum, hDen, div_div_div_cancel_right₀ hDpos.ne']

/-- **Exact Coupling `β`-Monotonicity for 4D Compact `U(1)` Villain LGT:**
For ALL `0 < β₁ ≤ β₂`, every box `Λ_L`, every charge `q : ℤ`, and every current `J`,
`(boxVillainWilsonExpect L β₁ q J).re ≤ (boxVillainWilsonExpect L β₂ q J).re`. -/
theorem boxVillainWilsonExpect_mono_beta (L : Fin 4 → ℕ) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hLe : β₁ ≤ β₂)
    (q : ℤ) (J : BCochain ℤ L 1) :
    (boxVillainWilsonExpect L β₁ q J).re ≤ (boxVillainWilsonExpect L β₂ q J).re := by
  rcases eq_or_lt_of_le hLe with rfl | hLt
  · exact le_rfl
  have hβ₂ : 0 < β₂ := lt_trans hβ₁ hLt
  let γ : ℝ := β₁ * β₂ / (β₂ - β₁)
  have hγ : 0 < γ := div_pos (mul_pos hβ₁ hβ₂) (sub_pos.mpr hLt)
  let ι := BoxCell L 1 ⊕ BoxCell L 2
  let W0 : U1Torus ι → ℝ := fun z => betaMonoK L β₂ γ (z ∘ Sum.inl) (z ∘ Sum.inr)
  let GN : ℕ → U1Torus ι → ℝ := fun N z => ∏ p : BoxCell L 2, approxKernel1 N (z (Sum.inr p))
  let kJ : ι → ℤ := fun x => match x with | Sum.inl e => q * J e | Sum.inr _ => 0
  have hCosJ : ∀ z : U1Torus ι, u1TorusCos kJ z = u1TorusCos (fun e => q * J e) (z ∘ Sum.inl) := fun z => by
    unfold u1TorusCos u1TorusChar; congr 1; rw [Fintype.prod_sum_type]; simp [kJ]
  have hW0 : IsGinibreWeight W0 := betaMono_isGinibreWeight L hβ₂ hγ
  let cSem : ℝ := (Real.sqrt (β₁ / (2 * Real.pi * β₂ * γ))) ^ Fintype.card (BoxCell L 2)
  have hcSemPos : 0 < cSem := pow_pos (Real.sqrt_pos.mpr (by positivity)) _
  have hW0Den : ∫ z : U1Torus ι, W0 z ∂(μU1Torus ι) = cSem * boxVillainZ L β₁ := by
    have h := betaMono_base_integral L hβ₁ hLt (fun _ => 1) continuous_const
    simp only [one_mul] at h
    exact h
  have hW0Num : ∫ z : U1Torus ι, u1TorusCos kJ z * W0 z ∂(μU1Torus ι) =
      cSem * ∫ A : BoxConfig4D L, u1TorusCos (fun e => q * J e) A * boxVillainWeight L β₁ A ∂(μBox4D L) := by
    have hEq : (fun z : U1Torus ι => u1TorusCos kJ z * W0 z) =
        fun z => u1TorusCos (fun e => q * J e) (z ∘ Sum.inl) * W0 z := funext fun z => by rw [hCosJ z]
    rw [hEq]; exact betaMono_base_integral L hβ₁ hLt (u1TorusCos (fun e => q * J e)) (continuous_u1TorusCos _)
  have hW0DenPos : 0 < ∫ z : U1Torus ι, W0 z ∂(μU1Torus ι) := by
    rw [hW0Den]; exact mul_pos hcSemPos (boxVillainZ_pos L hβ₁)
  have hLHS : (boxVillainWilsonExpect L β₁ q J).re =
      (∫ z : U1Torus ι, u1TorusCos kJ z * W0 z ∂(μU1Torus ι)) / (∫ z : U1Torus ι, W0 z ∂(μU1Torus ι)) := by
    rw [hW0Num, hW0Den, mul_div_mul_left _ _ hcSemPos.ne', ← boxVillainSubsetExpectRe_univ L hβ₁ q J]; rfl
  refine ge_of_tendsto (betaMono_tendsto_ratio L hβ₂ hγ q J) (Eventually.of_forall fun N => ?_)
  have hGNDenPos : 0 < ∫ z : U1Torus ι, GN N z * W0 z ∂(μU1Torus ι) := by
    let Fden : U1Torus (BoxCell L 2) → ℝ := fun ψ =>
      ∫ A : BoxConfig4D L, betaMonoK L β₂ γ A ψ ∂(μBox4D L)
    have hDen : (∫ z : U1Torus ι, GN N z * W0 z ∂(μU1Torus ι)) =
        ∫ ψ : U1Torus (BoxCell L 2), Fden ψ * (∏ p : BoxCell L 2, approxKernel1 N (ψ p)) ∂(μU1Torus (BoxCell L 2)) := by
      have h := betaMono_gn_integral L hβ₂ hγ (fun _ => 1) continuous_const N
      simp only [one_mul] at h; exact h
    have hContFden : Continuous Fden :=
      continuous_integral_compact (μBox4D L) (fun ψ A => betaMonoK L β₂ γ A ψ)
        (continuous_betaMonoK_swap L hβ₂ hγ)
    have hPosFden : ∀ ψ : U1Torus (BoxCell L 2), 0 < Fden ψ := fun ψ =>
      integral_pos_of_continuous_pos (fun A => betaMonoK L β₂ γ A ψ)
        (continuous_betaMonoK_left L hβ₂ hγ ψ)
        fun A => mul_pos (Finset.prod_pos fun _ _ => villainWeightU1_pos hβ₂ _)
          (Finset.prod_pos fun _ _ => villainWeightU1_pos hγ _)
    rw [hDen]
    exact integral_mul_approxKernel_pos Fden hContFden hPosFden N
  have hG2 := ginibre_G2_posCos hW0 (isPosCos_u1TorusCos kJ) (betaMono_GN_isPosCos L N)
  have hNumEq : (∫ z : U1Torus ι, u1TorusCos (fun e => q * J e) (z ∘ Sum.inl) * GN N z * W0 z ∂(μU1Torus ι)) =
      ∫ z : U1Torus ι, u1TorusCos kJ z * GN N z * W0 z ∂(μU1Torus ι) :=
    integral_congr_ae (Filter.Eventually.of_forall fun z => by dsimp only; rw [hCosJ z])
  change (boxVillainWilsonExpect L β₁ q J).re ≤
    (∫ z : U1Torus ι, u1TorusCos (fun e => q * J e) (z ∘ Sum.inl) * GN N z * W0 z ∂(μU1Torus ι)) /
      (∫ z : U1Torus ι, GN N z * W0 z ∂(μU1Torus ι))
  rw [hLHS, hNumEq, div_le_div_iff₀ hW0DenPos hGNDenPos, mul_comm _ (∫ z : U1Torus ι, W0 z ∂(μU1Torus ι))]
  exact hG2

end BetaMonotonicity

/-! ### 2. Minimal 2D Box Exact Evaluation (`exp(-(q² R T)/(2β))`) -/

section MinimalBox

/-- Minimal 2D box `Λ_{min}(R, T) = [0, R] × {0} × {0} × [0, T]` containing an `R × T` rectangle. -/
def minBoxL (R T : ℕ) : Fin 4 → ℕ := ![R + 1, 1, 1, T + 1]

lemma minBoxL_valid (R T : ℕ) (hR : 1 ≤ R) (hT : 1 ≤ T) :
    InteriorRectValid (minBoxL R T) 0 R T := by
  refine ⟨hR, ?_, ?_, ?_, hT, ?_⟩ <;> simp [minBoxL]

private lemma minBoxL_cell2_dir (R T : ℕ) (p : BoxCell (minBoxL R T) 2) : p.1.1 = dir03 := by
  have h1 : (1 : Fin 4) ∉ p.1.1.1 := fun h => by have := p.2 1 h; simp [minBoxL] at this
  have h2 : (2 : Fin 4) ∉ p.1.1.1 := fun h => by have := p.2 2 h; simp [minBoxL] at this
  apply Subtype.ext; change p.1.1.1 = ({0, 3} : Finset (Fin 4))
  refine Finset.eq_of_subset_of_card_le (fun μ hμ => by fin_cases μ <;> simp_all) ?_
  rw [p.1.1.2]; decide

private lemma minBoxL_bdAdj_eq_zero (R T : ℕ) {m : BCochain ℤ (minBoxL R T) 2}
    (hm : bdAdj ℤ (minBoxL R T) 1 m = 0) : m = 0 := by
  have hInd : ∀ k : ℕ, ∀ p : BoxCell (minBoxL R T) 2, (p.1.2 0).val = k → m p = 0 := by
    intro k; induction k with
    | zero =>
      intro p hp0
      have hDir : p.1.1 = dir03 := minBoxL_cell2_dir R T p
      have h0in : (0 : Fin 4) ∈ p.1.1.1 := by rw [congrArg Subtype.val hDir]; decide
      let e : BoxCell (minBoxL R T) 1 := boxFaceMinus p 0 h0in
      have he0 : (e.1.2 0).val = 0 := hp0
      have heDir : e.1.1.1 = {3} := by change p.1.1.1.erase 0 = {3}; rw [congrArg Subtype.val hDir]; decide
      have hmE := congrFun hm e
      simp only [bdAdj, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hmE
      rw [Finset.sum_eq_single (0 : Fin 4)] at hmE
      · have h0not : (0 : Fin 4) ∉ e.1.1.1 := by rw [heDir]; decide
        have hlt0 : (e.1.2 0).val + 1 < minBoxL R T 0 := p.2 0 h0in
        have hFwd : boxCofaceFwd e 0 h0not hlt0 = p :=
          boxCell_ext (by change insert 0 (p.1.1.1.erase 0) = p.1.1.1; exact Finset.insert_erase h0in) fun _ => rfl
        rw [dif_pos h0not, dif_neg (by omega), dif_pos hlt0, hFwd,
          show orientSign 0 (insert 0 e.1.1.1) = 1 by rw [heDir]; unfold orientSign; decide] at hmE
        simp at hmE; exact hmE
      · intro ν _ hne; by_cases hν : ν ∉ e.1.1.1
        · rw [dif_pos hν]
          have h12 : ν = 1 ∨ ν = 2 := by rw [heDir] at hν; fin_cases ν <;> simp_all
          rcases h12 with rfl | rfl
          · have hVal : (e.1.2 1).val = 0 := by have := (e.1.2 1).isLt; simpa [minBoxL] using this
            rw [dif_neg (by omega), dif_neg (by simp [minBoxL]), sub_self, mul_zero]
          · have hVal : (e.1.2 2).val = 0 := by have := (e.1.2 2).isLt; simpa [minBoxL] using this
            rw [dif_neg (by omega), dif_neg (by simp [minBoxL]), sub_self, mul_zero]
        · rw [dif_neg hν]
      · intro h; exact absurd (Finset.mem_univ 0) h
    | succ k ih =>
      intro p hp0
      have hDir : p.1.1 = dir03 := minBoxL_cell2_dir R T p
      have h0in : (0 : Fin 4) ∈ p.1.1.1 := by rw [congrArg Subtype.val hDir]; decide
      let e : BoxCell (minBoxL R T) 1 := boxFaceMinus p 0 h0in
      have he0 : (e.1.2 0).val = k + 1 := hp0
      have heDir : e.1.1.1 = {3} := by change p.1.1.1.erase 0 = {3}; rw [congrArg Subtype.val hDir]; decide
      have hmE := congrFun hm e
      simp only [bdAdj, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hmE
      rw [Finset.sum_eq_single (0 : Fin 4)] at hmE
      · have h0not : (0 : Fin 4) ∉ e.1.1.1 := by rw [heDir]; decide
        have hpos0 : 0 < (e.1.2 0).val := by omega
        have hlt0 : (e.1.2 0).val + 1 < minBoxL R T 0 := p.2 0 h0in
        have hFwd : boxCofaceFwd e 0 h0not hlt0 = p :=
          boxCell_ext (by change insert 0 (p.1.1.1.erase 0) = p.1.1.1; exact Finset.insert_erase h0in) fun _ => rfl
        have hBack0 : m (boxCofaceBack e 0 h0not hpos0) = 0 := ih _ (by simp [boxCofaceBack, he0])
        rw [dif_pos h0not, dif_pos hpos0, dif_pos hlt0, hBack0, hFwd,
          show orientSign 0 (insert 0 e.1.1.1) = 1 by rw [heDir]; unfold orientSign; decide] at hmE
        simp at hmE; exact hmE
      · intro ν _ hne; by_cases hν : ν ∉ e.1.1.1
        · rw [dif_pos hν]
          have h12 : ν = 1 ∨ ν = 2 := by rw [heDir] at hν; fin_cases ν <;> simp_all
          rcases h12 with rfl | rfl
          · have hVal : (e.1.2 1).val = 0 := by have := (e.1.2 1).isLt; simpa [minBoxL] using this
            rw [dif_neg (by omega), dif_neg (by simp [minBoxL]), sub_self, mul_zero]
          · have hVal : (e.1.2 2).val = 0 := by have := (e.1.2 2).isLt; simpa [minBoxL] using this
            rw [dif_neg (by omega), dif_neg (by simp [minBoxL]), sub_self, mul_zero]
        · rw [dif_neg hν]
      · intro h; exact absurd (Finset.mem_univ 0) h
  ext p; exact hInd (p.1.2 0).val p rfl

private lemma minBoxL_card_cell2 (R T : ℕ) :
    Fintype.card (BoxCell (minBoxL R T) 2) = R * T := by
  let eqv : BoxCell (minBoxL R T) 2 ≃ Fin R × Fin T :=
    { toFun := fun p =>
        (⟨(p.1.2 0).val, by have := p.2 0 (by rw [congrArg Subtype.val (minBoxL_cell2_dir R T p)]; decide); simp [minBoxL] at this; omega⟩,
         ⟨(p.1.2 3).val, by have := p.2 3 (by rw [congrArg Subtype.val (minBoxL_cell2_dir R T p)]; decide); simp [minBoxL] at this; omega⟩)
      invFun := fun ij =>
        ⟨(dir03, fun μ =>
          if h0 : μ = 0 then ⟨ij.1.val, by subst h0; exact Nat.lt_succ_of_lt ij.1.isLt⟩
          else if h1 : μ = 1 then ⟨0, by subst h1; simp [minBoxL]⟩
          else if h2 : μ = 2 then ⟨0, by subst h2; simp [minBoxL]⟩
          else ⟨ij.2.val, by have h3 : μ = 3 := (by fin_cases μ <;> simp_all); subst h3; exact Nat.lt_succ_of_lt ij.2.isLt⟩),
          fun μ hμ => by
            have h03 : μ = 0 ∨ μ = 3 := by change μ ∈ ({0, 3} : Finset (Fin 4)) at hμ; fin_cases μ <;> simp_all
            rcases h03 with rfl | rfl
            · simp [minBoxL, ij.1.isLt]
            · simp [minBoxL, ij.2.isLt]⟩
      left_inv := fun p => by
        refine boxCell_ext (congrArg Subtype.val (minBoxL_cell2_dir R T p).symm) fun μ => ?_
        fin_cases μ <;> simp
        · have := (p.1.2 1).isLt; simp [minBoxL] at this; omega
        · have := (p.1.2 2).isLt; simp [minBoxL] at this; omega
      right_inv := fun ⟨i, j⟩ => Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp)) }
  rw [Fintype.card_congr eqv, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private lemma minBoxL_surface_eq_one (R T : ℕ) (p : BoxCell (minBoxL R T) 2) :
    boxInteriorRectSurface (minBoxL R T) 0 R T p = 1 := by
  have hDir := minBoxL_cell2_dir R T p
  have h0 : (p.1.2 0).val < R := by have := p.2 0 (by rw [congrArg Subtype.val hDir]; decide); simp [minBoxL] at this; omega
  have h1 : (p.1.2 1).val = 0 := by have := (p.1.2 1).isLt; simp [minBoxL] at this; omega
  have h2 : (p.1.2 2).val = 0 := by have := (p.1.2 2).isLt; simp [minBoxL] at this; omega
  have h3 : (p.1.2 3).val < T := by have := p.2 3 (by rw [congrArg Subtype.val hDir]; decide); simp [minBoxL] at this; omega
  simp [boxInteriorRectSurface, hDir, h0, h1, h2, h3]

private lemma minBoxL_bDot_surface (q : ℤ) (R T : ℕ) :
    bDot ℤ (-(q • boxInteriorRectSurface (minBoxL R T) 0 R T))
      (-(q • boxInteriorRectSurface (minBoxL R T) 0 R T)) = q ^ 2 * ((R * T : ℕ) : ℤ) := by
  unfold bDot
  simp_rw [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, minBoxL_surface_eq_one, mul_one, neg_mul_neg, ← sq]
  rw [Finset.sum_const, Finset.card_univ, minBoxL_card_cell2 R T, nsmul_eq_mul, mul_comm]

/-- **Exact Minimal-Box Evaluation:** on `minBoxL R T = ![R + 1, 1, 1, T + 1]`,
`Re⟨W_{q, R×T}⟩ = exp(-(q² R T) / (2 β))`. -/
theorem boxVillain_minimalBox_exact {β : ℝ} (hβ : 0 < β) (q : ℤ) (R T : ℕ) :
    (boxVillainWilsonExpect (minBoxL R T) β q (boxInteriorRectLoopCurrent (minBoxL R T) 0 R T)).re =
      Real.exp (-(((q : ℝ) ^ 2 * ((R * T : ℕ) : ℝ)) / (2 * β))) := by
  rw [boxVillainWilsonExpect_eq_dual_m (minBoxL R T) hβ q, Complex.ofReal_re]
  have hUniqDen : ∀ m : { m : BCochain ℤ (minBoxL R T) 2 // bdAdj ℤ (minBoxL R T) 1 m = 0 },
      m = ⟨0, map_zero _⟩ := fun ⟨m, hm⟩ => Subtype.ext (minBoxL_bdAdj_eq_zero R T hm)
  have hSol : bdAdj ℤ (minBoxL R T) 1 (-(q • boxInteriorRectSurface (minBoxL R T) 0 R T)) =
      -(q • boxInteriorRectLoopCurrent (minBoxL R T) 0 R T) := by
    rw [map_neg, map_smul]; rfl
  have hUniqNum : ∀ m : { m : BCochain ℤ (minBoxL R T) 2 // bdAdj ℤ (minBoxL R T) 1 m = -(q • boxInteriorRectLoopCurrent (minBoxL R T) 0 R T) },
      m = ⟨-(q • boxInteriorRectSurface (minBoxL R T) 0 R T), hSol⟩ := fun ⟨m, hm⟩ => Subtype.ext (by
    have hDiff : bdAdj ℤ (minBoxL R T) 1 (m + q • boxInteriorRectSurface (minBoxL R T) 0 R T) = 0 := by
      rw [map_add, hm, map_smul]
      change -(q • bdAdj ℤ _ 1 (boxInteriorRectSurface (minBoxL R T) 0 R T)) +
        q • bdAdj ℤ _ 1 (boxInteriorRectSurface (minBoxL R T) 0 R T) = 0; abel
    have h0 := minBoxL_bdAdj_eq_zero R T hDiff
    ext p; have := congrFun h0 p; simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at this
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; linarith)
  have hDenEq : (∑' m : { m : BCochain ℤ (minBoxL R T) 2 // bdAdj ℤ (minBoxL R T) 1 m = 0 },
      Real.exp (-((bDot ℤ m.1 m.1 : ℝ) / (2 * β)))) = 1 := by
    rw [tsum_eq_single ⟨0, map_zero _⟩ (fun m hm => absurd (hUniqDen m) hm)]; simp [bDot]
  have hNumEq : (∑' m : { m : BCochain ℤ (minBoxL R T) 2 // bdAdj ℤ (minBoxL R T) 1 m = -(q • boxInteriorRectLoopCurrent (minBoxL R T) 0 R T) },
      Real.exp (-((bDot ℤ m.1 m.1 : ℝ) / (2 * β)))) =
      Real.exp (-((bDot ℤ (-(q • boxInteriorRectSurface (minBoxL R T) 0 R T))
        (-(q • boxInteriorRectSurface (minBoxL R T) 0 R T)) : ℝ) / (2 * β))) :=
    tsum_eq_single (f := fun m : { m : BCochain ℤ (minBoxL R T) 2 //
        bdAdj ℤ (minBoxL R T) 1 m = -(q • boxInteriorRectLoopCurrent (minBoxL R T) 0 R T) } =>
      Real.exp (-((bDot ℤ m.1 m.1 : ℝ) / (2 * β))))
      ⟨-(q • boxInteriorRectSurface (minBoxL R T) 0 R T), hSol⟩ fun m hm => absurd (hUniqNum m) hm
  rw [hNumEq, hDenEq, div_one, minBoxL_bDot_surface]; congr 2; push_cast; ring

end MinimalBox

end
end SymmetryPhysics.LatticeGauge.U1Deconfinement
