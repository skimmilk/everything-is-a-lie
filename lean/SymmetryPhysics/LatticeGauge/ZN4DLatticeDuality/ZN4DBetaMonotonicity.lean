/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality.ZN4DGinibre

/-!
# Exact Coupling `β`-Monotonicity for 4D `ℤ_N` Villain LGT (Free BC & Cold BC)

Proves coupling monotonicity in `β > 0` for arbitrary finite linear-incidence `ℤ_N` Villain gauge
models (`znLinearVillainExpectRe_mono_beta`) by combining the `S¹` Villain heat-kernel semigroup,
Ginibre `G₂`, the polynomial torus approximate identity, and the exponential `ℤ_N` Dirac comb:

1. **Free-BC Coupling `β`-Monotonicity (`znFreeWilsonExpectRe_mono_beta`):**
   for all `0 < β₁ ≤ β₂`, `L`, `N ≥ 1`, and `J`,
   `znFreeWilsonExpectRe L N β₁ J ≤ znFreeWilsonExpectRe L N β₂ J`.
2. **Cold-BC Coupling `β`-Monotonicity (`znColdWilsonExpectRe_mono_beta`):**
   for all `0 < β₁ ≤ β₂`, `L`, `N ≥ 1`, and `J`,
   `znColdWilsonExpectRe L N β₁ J ≤ znColdWilsonExpectRe L N β₂ J`.
-/

namespace SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality

open scoped Real ENNReal BigOperators
open MeasureTheory Filter
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain
open SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1Deconfinement

noncomputable section

/-- Polymorphic coupling `β`-monotonicity for any finite `(E, P, inc)` `ℤ_N` Villain gauge model. -/
theorem znLinearVillainExpectRe_mono_beta {E P : Type*} [Fintype E] [DecidableEq E]
    [Fintype P] [DecidableEq P] (inc : P → E → ℤ) (N : ℕ) [NeZero N]
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hLe : β₁ ≤ β₂) (J : E → ZMod N) :
    (∑ A : E → ZMod N, u1TorusCos (fun e => (J e).val) (fun e => znToU1 N (A e)) *
        ∏ p : P, znVillainWeight N β₁ (∑ e : E, (inc p e : ZMod N) * A e)) /
      (∑ A : E → ZMod N, ∏ p : P, znVillainWeight N β₁ (∑ e : E, (inc p e : ZMod N) * A e)) ≤
    (∑ A : E → ZMod N, u1TorusCos (fun e => (J e).val) (fun e => znToU1 N (A e)) *
        ∏ p : P, znVillainWeight N β₂ (∑ e : E, (inc p e : ZMod N) * A e)) /
      (∑ A : E → ZMod N, ∏ p : P, znVillainWeight N β₂ (∑ e : E, (inc p e : ZMod N) * A e)) := by
  rcases eq_or_lt_of_le hLe with rfl | hLt
  · exact le_rfl
  have hβ₂ : 0 < β₂ := lt_trans hβ₁ hLt
  let γ : ℝ := β₁ * β₂ / (β₂ - β₁)
  have hγ : 0 < γ := div_pos (mul_pos hβ₁ hβ₂) (sub_pos.mpr hLt)
  let W : ℝ → U1Torus E → ℝ := fun β A => ∏ p : P, villainWeightU1 β (linearU1Hom (inc p) A)
  have hWcont : ∀ {β : ℝ}, 0 < β → Continuous (W β) := fun {β} hβ =>
    continuous_finsetProd _ fun p _ => (continuous_villainWeightU1 hβ).comp (continuous_linearU1Hom _)
  have hWzn : ∀ (β : ℝ) (A : E → ZMod N),
      W β (fun e => znToU1 N (A e)) = ∏ p : P, znVillainWeight N β (∑ e : E, (inc p e : ZMod N) * A e) := fun β A => by
    unfold W; refine Finset.prod_congr rfl fun p _ => ?_
    rw [← villainWeightU1_znToU1]; congr 1
    unfold linearU1Hom; simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum]
    exact Finset.sum_congr rfl fun e _ => by rw [← zsmul_eq_mul, map_zsmul]
  let F : U1Torus E → ℝ := u1TorusCos (fun e => (J e).val)
  let EM : ℕ → U1Torus E → ℝ := fun M A => ∏ e : E, expCosKernel1 M (N • A e)
  have hContEM : ∀ M, Continuous (EM M) := fun M =>
    continuous_finsetProd _ fun e _ => (continuous_expCosKernel1 M).comp ((continuous_apply e).nsmul N)
  have hFixedM : ∀ M : ℕ,
      (∫ A : U1Torus E, F A * W β₁ A * EM M A ∂(μU1Torus E)) / (∫ A : U1Torus E, W β₁ A * EM M A ∂(μU1Torus E)) ≤
      (∫ A : U1Torus E, F A * W β₂ A * EM M A ∂(μU1Torus E)) / (∫ A : U1Torus E, W β₂ A * EM M A ∂(μU1Torus E)) := by
    intro M
    let K : U1Torus E → U1Torus P → ℝ := fun A ψ =>
      (∏ p : P, villainWeightU1 β₂ (linearU1Hom (inc p) A - ψ p)) * (∏ p : P, villainWeightU1 γ (ψ p)) * EM M A
    have hContK : Continuous (Function.uncurry K) :=
      ((continuous_finsetProd _ fun p _ => (continuous_villainWeightU1 hβ₂).comp
        (((continuous_linearU1Hom (inc p)).comp continuous_fst).sub ((continuous_apply p).comp continuous_snd))).mul
       (continuous_finsetProd _ fun p _ => (continuous_villainWeightU1 hγ).comp ((continuous_apply p).comp continuous_snd))).mul
      ((hContEM M).comp continuous_fst)
    let W0 : U1Torus (E ⊕ P) → ℝ := fun z => K (z ∘ Sum.inl) (z ∘ Sum.inr)
    have hW0 : IsGinibreWeight W0 := by
      refine isGinibreWeight_mul (isGinibreWeight_mul ?_ ?_) ?_
      · refine isGinibreWeight_finset_prod Finset.univ _ fun p _ => ?_
        let L1 : U1Torus (E ⊕ P) →+ U1 :=
          { toFun := fun z => linearU1Hom (inc p) (z ∘ Sum.inl) - z (Sum.inr p)
            map_zero' := by simp
            map_add' := fun u v => by
              change linearU1Hom (inc p) ((u ∘ Sum.inl) + (v ∘ Sum.inl)) - (u (Sum.inr p) + v (Sum.inr p)) = _
              rw [map_add]; abel }
        exact isGinibreWeight_villainWeightU1_comp hβ₂ L1
          (((continuous_linearU1Hom (inc p)).comp (continuous_pi fun e => continuous_apply (Sum.inl e))).sub
            (continuous_apply (Sum.inr p)))
      · refine isGinibreWeight_finset_prod Finset.univ _ fun p _ => ?_
        let L2 : U1Torus (E ⊕ P) →+ U1 := { toFun := fun z => z (Sum.inr p), map_zero' := rfl, map_add' := fun _ _ => rfl }
        exact isGinibreWeight_villainWeightU1_comp hγ L2 (continuous_apply (Sum.inr p))
      · refine isGinibreWeight_finset_prod Finset.univ _ fun e _ => ?_
        let L3 : U1Torus (E ⊕ P) →+ U1 :=
          { toFun := fun z => N • z (Sum.inl e), map_zero' := by simp, map_add' := fun u v => by simp [smul_add] }
        exact isGinibreWeight_exp_cos_comp (Nat.cast_nonneg M) L3 ((continuous_apply (Sum.inl e)).nsmul N)
    let kJ : E ⊕ P → ℤ := fun x => match x with | Sum.inl e => (J e).val | Sum.inr _ => 0
    have hCosJ : ∀ z : U1Torus (E ⊕ P), u1TorusCos kJ z = F (z ∘ Sum.inl) := fun z => by
      unfold F u1TorusCos u1TorusChar; congr 1; rw [Fintype.prod_sum_type]; simp [kJ]
    let Gm : ℕ → U1Torus (E ⊕ P) → ℝ := fun m z => ∏ p : P, approxKernel1 m (z (Sum.inr p))
    have hGm : ∀ m : ℕ, IsPosCos (Gm m) := fun m => by
      refine isPosCos_finset_prod Finset.univ _ fun p _ => ?_
      have hBase : IsPosCos (fun z : U1Torus (E ⊕ P) => 1 + u1Cos (z (Sum.inr p))) := by
        have hEq : (fun z : U1Torus (E ⊕ P) => 1 + u1Cos (z (Sum.inr p))) =
            fun z => 1 + u1TorusCos (fun x => if x = Sum.inr p then (1 : ℤ) else 0) z := funext fun z => by
          congr 1; unfold u1TorusCos u1TorusChar u1Cos; congr 1
          rw [Finset.prod_eq_single (Sum.inr p) (fun x _ hx => by simp [hx]) (fun h => absurd (Finset.mem_univ _) h)]; simp
        rw [hEq]; exact isPosCos_add (isPosCos_const zero_le_one) (isPosCos_u1TorusCos _)
      have hPow : ∀ k : ℕ, IsPosCos (fun z : U1Torus (E ⊕ P) => (1 + u1Cos (z (Sum.inr p))) ^ k) := fun k => by
        induction k with
        | zero => simpa using isPosCos_const (ι := E ⊕ P) zero_le_one
        | succ k ih => simp_rw [pow_succ]; exact isPosCos_mul ih hBase
      exact hPow m
    let cSem : ℝ := (Real.sqrt (β₁ / (2 * Real.pi * β₂ * γ))) ^ Fintype.card P
    have hcSemPos : 0 < cSem := pow_pos (Real.sqrt_pos.mpr (by positivity)) _
    have hSumPi : ∀ (H : U1Torus E → U1Torus P → ℝ), Continuous (Function.uncurry H) →
        ∫ z : U1Torus (E ⊕ P), H (z ∘ Sum.inl) (z ∘ Sum.inr) ∂(μU1Torus (E ⊕ P)) =
          ∫ A : U1Torus E, (∫ ψ : U1Torus P, H A ψ ∂(μU1Torus P)) ∂(μU1Torus E) := fun H hH => by
      have hmp := measurePreserving_sumPiEquivProdPi (fun _ : E ⊕ P => u1HaarMeasure)
      have h1 := hmp.integral_comp' (g := Function.uncurry H)
      change ∫ z : U1Torus (E ⊕ P), H (z ∘ Sum.inl) (z ∘ Sum.inr) ∂(μU1Torus (E ⊕ P)) =
          ∫ y : U1Torus E × U1Torus P, Function.uncurry H y ∂((μU1Torus E).prod (μU1Torus P)) at h1
      rwa [integral_prod _ (hH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] at h1
    have hIntPsi : ∀ A : U1Torus E, ∫ ψ : U1Torus P, K A ψ ∂(μU1Torus P) = cSem * (W β₁ A * EM M A) := fun A => by
      have hPull : ∀ ψ : U1Torus P, K A ψ =
          (∏ p : P, villainWeightU1 β₂ (linearU1Hom (inc p) A - ψ p) * villainWeightU1 γ (ψ p)) * EM M A := fun ψ => by
        dsimp only [K]; rw [Finset.prod_mul_distrib]
      simp_rw [hPull]; rw [integral_mul_const]; unfold μU1Torus
      rw [integral_fintype_prod_eq_prod (f := fun p u => villainWeightU1 β₂ (linearU1Hom (inc p) A - u) * villainWeightU1 γ u)]
      have hConv : ∀ φ : U1,
          ∫ u : U1, villainWeightU1 β₂ (φ - u) * villainWeightU1 γ u ∂u1HaarMeasure =
            Real.sqrt (β₁ / (2 * Real.pi * β₂ * γ)) * villainWeightU1 β₁ φ :=
        fun φ => integral_villainWeightU1_mul_shift hβ₁ hLt φ
      simp_rw [hConv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      dsimp only [cSem, W]; ring
    have hBaseInt : ∀ (f : U1Torus E → ℝ), Continuous f →
        ∫ z : U1Torus (E ⊕ P), f (z ∘ Sum.inl) * W0 z ∂(μU1Torus (E ⊕ P)) =
          cSem * ∫ A : U1Torus E, f A * W β₁ A * EM M A ∂(μU1Torus E) := fun f hf => by
      rw [hSumPi (fun A ψ => f A * K A ψ) ((hf.comp continuous_fst).mul hContK)]
      simp_rw [integral_const_mul, hIntPsi,
        show ∀ A, f A * (cSem * (W β₁ A * EM M A)) = cSem * (f A * W β₁ A * EM M A) by intro A; ring]
      rw [integral_const_mul]
    have hIntPosE : ∀ {β : ℝ}, 0 < β → 0 < ∫ A : U1Torus E, W β A * EM M A ∂(μU1Torus E) := fun {β} hβ => by
      obtain ⟨A₀, _, hMin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty ((hWcont hβ).mul (hContEM M)).continuousOn
      have hPos0 : 0 < W β A₀ * EM M A₀ := mul_pos (Finset.prod_pos fun _ _ => villainWeightU1_pos hβ _)
        (Finset.prod_pos fun _ _ => expCosKernel1_pos M _)
      have hLe : W β A₀ * EM M A₀ ≤ ∫ A, W β A * EM M A ∂(μU1Torus E) := by
        rw [show W β A₀ * EM M A₀ = ∫ _A : U1Torus E, W β A₀ * EM M A₀ ∂(μU1Torus E) by simp]
        exact integral_mono (integrable_const _) (((hWcont hβ).mul (hContEM M)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) fun A => hMin (Set.mem_univ A)
      exact lt_of_lt_of_le hPos0 hLe
    let Fnum : U1Torus P → ℝ := fun ψ => ∫ A : U1Torus E, F A * K A ψ ∂(μU1Torus E)
    let Fden : U1Torus P → ℝ := fun ψ => ∫ A : U1Torus E, K A ψ ∂(μU1Torus E)
    have hContKswap : Continuous (Function.uncurry (fun (ψ : U1Torus P) (A : U1Torus E) => K A ψ)) := by
      have hEq : Function.uncurry (fun (ψ : U1Torus P) (A : U1Torus E) => K A ψ) =
          Function.uncurry K ∘ Prod.swap := by ext ⟨ψ, A⟩; rfl
      rw [hEq]; exact hContK.comp continuous_swap
    have hContFnum : Continuous Fnum :=
      continuous_integral_compact (μU1Torus E) (fun ψ A => F A * K A ψ)
        (((continuous_u1TorusCos _).comp continuous_snd).mul hContKswap)
    have hContFden : Continuous Fden :=
      continuous_integral_compact (μU1Torus E) (fun ψ A => K A ψ) hContKswap
    have hFden0 : Fden 0 = (villainWeightU1 γ 0) ^ Fintype.card P * ∫ A : U1Torus E, W β₂ A * EM M A ∂(μU1Torus E) := by
      dsimp only [Fden, K, W]; simp only [Pi.zero_apply, sub_zero, Finset.prod_const, Finset.card_univ]
      have hEq : (fun A : U1Torus E => (∏ p : P, villainWeightU1 β₂ (linearU1Hom (inc p) A)) *
          villainWeightU1 γ 0 ^ Fintype.card P * EM M A) =
          fun A => villainWeightU1 γ 0 ^ Fintype.card P * ((∏ p : P, villainWeightU1 β₂ (linearU1Hom (inc p) A)) * EM M A) :=
        funext fun A => by ring
      rw [hEq, integral_const_mul]
    have hFnum0 : Fnum 0 = (villainWeightU1 γ 0) ^ Fintype.card P * ∫ A : U1Torus E, F A * W β₂ A * EM M A ∂(μU1Torus E) := by
      dsimp only [Fnum, K, W]; simp only [Pi.zero_apply, sub_zero, Finset.prod_const, Finset.card_univ]
      have hEq : (fun A : U1Torus E => F A * ((∏ p : P, villainWeightU1 β₂ (linearU1Hom (inc p) A)) *
          villainWeightU1 γ 0 ^ Fintype.card P * EM M A)) =
          fun A => villainWeightU1 γ 0 ^ Fintype.card P * (F A * (∏ p : P, villainWeightU1 β₂ (linearU1Hom (inc p) A)) * EM M A) :=
        funext fun A => by ring
      rw [hEq, integral_const_mul]
    have hFden0Pos : 0 < Fden 0 := by rw [hFden0]; exact mul_pos (pow_pos (villainWeightU1_pos hγ 0) _) (hIntPosE hβ₂)
    have hLimRHS : Tendsto (fun m : ℕ =>
        (∫ z : U1Torus (E ⊕ P), u1TorusCos kJ z * Gm m z * W0 z ∂(μU1Torus (E ⊕ P))) /
        (∫ z : U1Torus (E ⊕ P), Gm m z * W0 z ∂(μU1Torus (E ⊕ P))))
        atTop (nhds ((∫ A : U1Torus E, F A * W β₂ A * EM M A ∂(μU1Torus E)) /
          (∫ A : U1Torus E, W β₂ A * EM M A ∂(μU1Torus E)))) := by
      have hTarget : Fnum 0 / Fden 0 =
          (∫ A : U1Torus E, F A * W β₂ A * EM M A ∂(μU1Torus E)) /
          (∫ A : U1Torus E, W β₂ A * EM M A ∂(μU1Torus E)) := by
        rw [hFnum0, hFden0, mul_div_mul_left _ _ (pow_pos (villainWeightU1_pos hγ 0) _).ne']
      rw [← hTarget]
      refine ((tendsto_approxId_u1Torus Fnum hContFnum).div (tendsto_approxId_u1Torus Fden hContFden) hFden0Pos.ne').congr fun m => ?_
      have hDP : 0 < ∫ ψ : U1Torus P, (∏ p : P, approxKernel1 m (ψ p)) ∂(μU1Torus P) := by
        unfold μU1Torus; rw [integral_fintype_prod_eq_prod]; exact Finset.prod_pos fun _ _ => integral_approxKernel1_pos m
      have hGLint : ∀ (f : U1Torus E → ℝ), Continuous f →
          ∫ z : U1Torus (E ⊕ P), f (z ∘ Sum.inl) * Gm m z * W0 z ∂(μU1Torus (E ⊕ P)) =
            ∫ ψ : U1Torus P, (∫ A : U1Torus E, f A * K A ψ ∂(μU1Torus E)) * (∏ p : P, approxKernel1 m (ψ p)) ∂(μU1Torus P) := fun f hf => by
        have hC : Continuous (Function.uncurry (fun (A : U1Torus E) (ψ : U1Torus P) =>
            (f A * K A ψ) * (∏ p : P, approxKernel1 m (ψ p)))) :=
          ((hf.comp continuous_fst).mul hContK).mul
            (continuous_finsetProd _ fun p _ => (continuous_approxKernel1 m).comp ((continuous_apply p).comp continuous_snd))
        have hEq : (fun z : U1Torus (E ⊕ P) => f (z ∘ Sum.inl) * Gm m z * W0 z) =
            fun z => (f (z ∘ Sum.inl) * K (z ∘ Sum.inl) (z ∘ Sum.inr)) * (∏ p : P, approxKernel1 m ((z ∘ Sum.inr) p)) :=
          funext fun z => by dsimp only [Gm, W0, Function.comp_apply]; ring
        rw [hEq, hSumPi _ hC, integral_integral_swap (hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
        exact integral_congr_ae (Filter.Eventually.of_forall fun ψ => integral_mul_const _ _)
      have hNumEq : (∫ z : U1Torus (E ⊕ P), u1TorusCos kJ z * Gm m z * W0 z ∂(μU1Torus (E ⊕ P))) =
          ∫ ψ : U1Torus P, Fnum ψ * (∏ p : P, approxKernel1 m (ψ p)) ∂(μU1Torus P) := by
        simp_rw [hCosJ]; exact hGLint F (continuous_u1TorusCos _)
      have hDenEq : (∫ z : U1Torus (E ⊕ P), Gm m z * W0 z ∂(μU1Torus (E ⊕ P))) =
          ∫ ψ : U1Torus P, Fden ψ * (∏ p : P, approxKernel1 m (ψ p)) ∂(μU1Torus P) := by
        simpa only [one_mul] using hGLint (fun _ => 1) continuous_const
      dsimp only [Pi.div_apply]
      rw [div_div_div_cancel_right₀ hDP.ne', hNumEq, hDenEq]
    refine ge_of_tendsto hLimRHS (Eventually.of_forall fun m => ?_)
    have hW0Den : ∫ z : U1Torus (E ⊕ P), W0 z ∂(μU1Torus (E ⊕ P)) = cSem * ∫ A : U1Torus E, W β₁ A * EM M A ∂(μU1Torus E) := by
      simpa only [one_mul] using hBaseInt (fun _ => 1) continuous_const
    have hW0Num : ∫ z : U1Torus (E ⊕ P), u1TorusCos kJ z * W0 z ∂(μU1Torus (E ⊕ P)) =
        cSem * ∫ A : U1Torus E, F A * W β₁ A * EM M A ∂(μU1Torus E) := by
      simp_rw [hCosJ]; exact hBaseInt F (continuous_u1TorusCos _)
    have hGLDenPos : 0 < ∫ z : U1Torus (E ⊕ P), Gm m z * W0 z ∂(μU1Torus (E ⊕ P)) := by
      have hC : Continuous (Function.uncurry (fun (A : U1Torus E) (ψ : U1Torus P) =>
          K A ψ * (∏ p : P, approxKernel1 m (ψ p)))) :=
        hContK.mul (continuous_finsetProd _ fun p _ => (continuous_approxKernel1 m).comp ((continuous_apply p).comp continuous_snd))
      have hEq : (∫ z : U1Torus (E ⊕ P), Gm m z * W0 z ∂(μU1Torus (E ⊕ P))) =
          ∫ ψ : U1Torus P, Fden ψ * (∏ p : P, approxKernel1 m (ψ p)) ∂(μU1Torus P) := by
        have hRw : (fun z : U1Torus (E ⊕ P) => Gm m z * W0 z) =
            fun z => K (z ∘ Sum.inl) (z ∘ Sum.inr) * (∏ p : P, approxKernel1 m ((z ∘ Sum.inr) p)) :=
          funext fun z => by dsimp only [Gm, W0, Function.comp_apply]; ring
        rw [hRw, hSumPi _ hC, integral_integral_swap (hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
        exact integral_congr_ae (Filter.Eventually.of_forall fun ψ => integral_mul_const _ _)
      rw [hEq]
      obtain ⟨ψ₀, _, hMin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hContFden.continuousOn
      have hPos0 : 0 < Fden ψ₀ := by
        obtain ⟨A₀, _, hMinA⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty
          (hContK.comp (continuous_id.prodMk continuous_const)).continuousOn
        have hP : 0 < K A₀ ψ₀ := mul_pos (mul_pos (Finset.prod_pos fun _ _ => villainWeightU1_pos hβ₂ _)
          (Finset.prod_pos fun _ _ => villainWeightU1_pos hγ _)) (Finset.prod_pos fun _ _ => expCosKernel1_pos M _)
        have hLe : K A₀ ψ₀ ≤ Fden ψ₀ := by
          rw [show K A₀ ψ₀ = ∫ _A : U1Torus E, K A₀ ψ₀ ∂(μU1Torus E) by simp]
          exact integral_mono (integrable_const _)
            ((hContK.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            fun A => hMinA (Set.mem_univ A)
        exact lt_of_lt_of_le hP hLe
      have hDP : 0 < ∫ ψ : U1Torus P, (∏ p : P, approxKernel1 m (ψ p)) ∂(μU1Torus P) := by
        unfold μU1Torus; rw [integral_fintype_prod_eq_prod]; exact Finset.prod_pos fun _ _ => integral_approxKernel1_pos m
      have hLe : Fden ψ₀ * ∫ ψ : U1Torus P, (∏ p : P, approxKernel1 m (ψ p)) ∂(μU1Torus P) ≤
          ∫ ψ : U1Torus P, Fden ψ * (∏ p : P, approxKernel1 m (ψ p)) ∂(μU1Torus P) := by
        rw [← integral_const_mul]
        exact integral_mono ((continuous_const.mul (continuous_finsetProd _ fun p _ => (continuous_approxKernel1 m).comp (continuous_apply p))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          ((hContFden.mul (continuous_finsetProd _ fun p _ => (continuous_approxKernel1 m).comp (continuous_apply p))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          fun ψ => mul_le_mul_of_nonneg_right (hMin (Set.mem_univ ψ)) (Finset.prod_nonneg fun _ _ => approxKernel1_nonneg m _)
      exact lt_of_lt_of_le (mul_pos hPos0 hDP) hLe
    have hG2 := ginibre_G2_posCos hW0 (isPosCos_u1TorusCos kJ) (hGm m)
    rw [show (∫ A : U1Torus E, F A * W β₁ A * EM M A ∂(μU1Torus E)) / (∫ A : U1Torus E, W β₁ A * EM M A ∂(μU1Torus E)) =
        (∫ z : U1Torus (E ⊕ P), u1TorusCos kJ z * W0 z ∂(μU1Torus (E ⊕ P))) / (∫ z : U1Torus (E ⊕ P), W0 z ∂(μU1Torus (E ⊕ P))) by
      rw [hW0Num, hW0Den, mul_div_mul_left _ _ hcSemPos.ne'],
      div_le_div_iff₀ (by rw [hW0Den]; exact mul_pos hcSemPos (hIntPosE hβ₁)) hGLDenPos]
    linarith [hG2]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hLimBeta : ∀ {β : ℝ}, 0 < β →
      Tendsto (fun M : ℕ =>
        (∫ A : U1Torus E, F A * W β A * EM M A ∂(μU1Torus E)) / (∫ A : U1Torus E, W β A * EM M A ∂(μU1Torus E)))
        atTop (nhds ((∑ A : E → ZMod N, F (fun e => znToU1 N (A e)) *
          ∏ p : P, znVillainWeight N β (∑ e : E, (inc p e : ZMod N) * A e)) /
        (∑ A : E → ZMod N, ∏ p : P, znVillainWeight N β (∑ e : E, (inc p e : ZMod N) * A e)))) := fun {β} hβ => by
    have hDenPos : 0 < ((N : ℝ)⁻¹) ^ Fintype.card E * ∑ A : E → ZMod N, W β (fun e => znToU1 N (A e)) := by
      simp_rw [hWzn]
      exact mul_pos (by positivity) (Finset.sum_pos (fun _ _ => Finset.prod_pos fun _ _ => znVillainWeight_pos hβ _) ⟨0, Finset.mem_univ _⟩)
    have hDiv := (tendsto_expCosComb_u1Torus N (fun A => F A * W β A) ((continuous_u1TorusCos _).mul (hWcont hβ))).div
      (tendsto_expCosComb_u1Torus N (W β) (hWcont hβ)) hDenPos.ne'
    have hTarget : (((N : ℝ)⁻¹) ^ Fintype.card E * ∑ A : E → ZMod N, F (fun e => znToU1 N (A e)) * W β (fun e => znToU1 N (A e))) /
        (((N : ℝ)⁻¹) ^ Fintype.card E * ∑ A : E → ZMod N, W β (fun e => znToU1 N (A e))) =
        (∑ A : E → ZMod N, F (fun e => znToU1 N (A e)) * ∏ p : P, znVillainWeight N β (∑ e : E, (inc p e : ZMod N) * A e)) /
        (∑ A : E → ZMod N, ∏ p : P, znVillainWeight N β (∑ e : E, (inc p e : ZMod N) * A e)) := by
      rw [mul_div_mul_left _ _ (by positivity)]; simp_rw [hWzn]
    rw [← hTarget]
    refine hDiv.congr fun M => ?_
    have hZMpos : 0 < ∫ A : U1Torus E, EM M A ∂(μU1Torus E) := by
      have hEq := integral_u1Torus_nsmul N (fun φ : U1Torus E => ∏ e, expCosKernel1 M (φ e))
        (continuous_finsetProd _ fun e _ => (continuous_expCosKernel1 M).comp (continuous_apply e))
      have hK : (∫ A : U1Torus E, EM M A ∂(μU1Torus E)) = ∫ φ : U1Torus E, (∏ e, expCosKernel1 M (φ e)) ∂(μU1Torus E) := hEq
      rw [hK]; unfold μU1Torus; rw [integral_fintype_prod_eq_prod]
      exact Finset.prod_pos fun _ _ => integral_expCosKernel1_pos M
    dsimp only [Pi.div_apply]
    exact div_div_div_cancel_right₀ hZMpos.ne' _ _
  exact le_of_tendsto_of_tendsto (hLimBeta hβ₁) (hLimBeta hβ₂) (Eventually.of_forall hFixedM)

private lemma bd_eq_sum_plaqInc (L : Fin 4 → ℕ) (N : ℕ) [NeZero N] (A : ZNBoxConfig L N) (p : BoxCell L 2) :
    bd (ZMod N) L 1 A p = ∑ e : BoxCell L 1, (plaqInc L p e : ZMod N) * A e := by
  simp only [bd, LinearMap.coe_mk, AddHom.coe_mk, plaqInc]
  simp_rw [Int.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  by_cases h : μ ∈ p.1.1.1
  · simp only [dif_pos h, Int.cast_mul, Int.cast_sub, mul_assoc, ← Finset.mul_sum]
    congr 1
    have hEq : (∑ e : BoxCell L 1, ((if boxFacePlus p μ h = e then (1 : ℤ) else 0 : ℤ) -
        (if boxFaceMinus p μ h = e then (1 : ℤ) else 0 : ℤ) : ZMod N) * A e) =
        (∑ e : BoxCell L 1, if boxFacePlus p μ h = e then A e else 0) -
        (∑ e : BoxCell L 1, if boxFaceMinus p μ h = e then A e else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h1 : boxFacePlus p μ h = e <;> by_cases h2 : boxFaceMinus p μ h = e <;> simp [h1, h2]
    rw [hEq]; simp
  · simp [dif_neg h]

/-- **Exact Free-BC Coupling `β`-Monotonicity (`∀ 0 < β₁ ≤ β₂`, `∀ L, N ≥ 1, J`).** -/
theorem znFreeWilsonExpectRe_mono_beta (L : Fin 4 → ℕ) (N : ℕ) [NeZero N]
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hLe : β₁ ≤ β₂) (J : BCochain (ZMod N) L 1) :
    znFreeWilsonExpectRe L N β₁ J ≤ znFreeWilsonExpectRe L N β₂ J := by
  have hM := znLinearVillainExpectRe_mono_beta (plaqInc L) N hβ₁ hLe J
  have hRw : ∀ β : ℝ,
      (∑ A : ZNBoxConfig L N, u1TorusCos (fun e => (J e).val) (fun e => znToU1 N (A e)) *
        ∏ p : BoxCell L 2, znVillainWeight N β (∑ e : BoxCell L 1, (plaqInc L p e : ZMod N) * A e)) /
      (∑ A : ZNBoxConfig L N, ∏ p : BoxCell L 2, znVillainWeight N β (∑ e : BoxCell L 1, (plaqInc L p e : ZMod N) * A e)) =
      znFreeWilsonExpectRe L N β J := fun β => by
    rw [znFreeWilsonExpectRe_eq_ratio]; unfold znFreeWeight
    exact div_sum_congr_fintype _ _ _ _
      (fun A => by
        rw [u1TorusCos_znToU1_eq_re_znWilsonLoop]
        exact congrArg (_ * ·) (Finset.prod_congr rfl fun p _ => by rw [bd_eq_sum_plaqInc]))
      (fun A => Finset.prod_congr rfl fun p _ => by rw [bd_eq_sum_plaqInc])
  rw [← hRw β₁, ← hRw β₂]
  refine le_trans (le_of_eq (div_sum_congr_fintype _ _ _ _ (fun _ => rfl) (fun _ => rfl)))
    (hM.trans (le_of_eq (div_sum_congr_fintype _ _ _ _ (fun _ => rfl) (fun _ => rfl))))

/-- **Exact Cold-BC Coupling `β`-Monotonicity (`∀ 0 < β₁ ≤ β₂`, `∀ L, N ≥ 1, J`).** -/
theorem znColdWilsonExpectRe_mono_beta (L : Fin 4 → ℕ) (N : ℕ) [NeZero N]
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hLe : β₁ ≤ β₂) (J : ColdIntCell L 1 → ZMod N) :
    znColdWilsonExpectRe L N β₁ J ≤ znColdWilsonExpectRe L N β₂ J := by
  let inc : ColdIntCell L 2 → ColdIntCell L 1 → ℤ := fun p e => plaqInc (boxDualL L) p.1 e.1
  have hBd : ∀ (B : ColdIntCell L 1 → ZMod N) (p : ColdIntCell L 2),
      bd (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L B) p.1 =
        ∑ e : ColdIntCell L 1, (inc p e : ZMod N) * B e := fun B p => by
    rw [bd_eq_sum_plaqInc (boxDualL L) N (extendColdZero (ZMod N) L B) p.1]
    rw [← Fintype.sum_subtype_add_sum_subtype (IsColdIntCell L)
      (fun e : BoxCell (boxDualL L) 1 => (plaqInc (boxDualL L) p.1 e : ZMod N) * extendColdZero (ZMod N) L B e)]
    have hOut : (∑ e : { e : BoxCell (boxDualL L) 1 // ¬ IsColdIntCell L e },
        (plaqInc (boxDualL L) p.1 e.1 : ZMod N) * extendColdZero (ZMod N) L B e.1) = 0 :=
      Finset.sum_eq_zero fun e _ => by simp [extendColdZero, e.2]
    rw [hOut, add_zero]
    exact Finset.sum_congr rfl fun e _ => by simp [inc, extendColdZero, e.2]
  have hCos : ∀ B : ColdIntCell L 1 → ZMod N,
      u1TorusCos (fun e => (J e).val) (fun e => znToU1 N (B e)) =
        (∏ e : ColdIntCell L 1, znChar N (J e) (B e)).re := fun B => by
    unfold u1TorusCos u1TorusChar; congr 1
  have hM := znLinearVillainExpectRe_mono_beta inc N hβ₁ hLe J
  have hRw : ∀ β : ℝ,
      (∑ B : ColdIntCell L 1 → ZMod N, u1TorusCos (fun e => (J e).val) (fun e => znToU1 N (B e)) *
        ∏ p : ColdIntCell L 2, znVillainWeight N β (∑ e : ColdIntCell L 1, (inc p e : ZMod N) * B e)) /
      (∑ B : ColdIntCell L 1 → ZMod N, ∏ p : ColdIntCell L 2, znVillainWeight N β (∑ e : ColdIntCell L 1, (inc p e : ZMod N) * B e)) =
      znColdWilsonExpectRe L N β J := fun β => by
    unfold znColdWilsonExpectRe znColdWilsonExpect znColdDualWeight
    rw [Complex.div_ofReal_re, Complex.re_sum]
    exact div_sum_congr_fintype _ _ _ _
      (fun B => by
        rw [hCos B, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        exact congrArg (_ * ·) (Finset.prod_congr rfl fun p _ => by rw [hBd]))
      (fun B => Finset.prod_congr rfl fun p _ => by rw [hBd])
  rw [← hRw β₁, ← hRw β₂]
  refine le_trans (le_of_eq (div_sum_congr_fintype _ _ _ _ (fun _ => rfl) (fun _ => rfl)))
    (hM.trans (le_of_eq (div_sum_congr_fintype _ _ _ _ (fun _ => rfl) (fun _ => rfl))))

end
end SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality
