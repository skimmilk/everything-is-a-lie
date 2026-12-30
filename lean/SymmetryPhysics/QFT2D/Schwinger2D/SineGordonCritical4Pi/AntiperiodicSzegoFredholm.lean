/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.SineGordonCritical4Pi.PlaneCauchyAndTorusDirac

/-!
# Exact Finite-Mode Fermionic Fredholm Expansion for the Twisted 2D Torus Dirac Operator

Proves the exact position-space Fredholm / Slater-determinant expansion for the UV-cutoff massive
2D Euclidean Dirac operator on `T²(L₁, L₂)` at any non-singular boundary twist `β ∈ ℝ²`
(including antiperiodic `apTwist = (1/2, 1/2)`):

1. **`L²((T²)^n)` Slater Determinant Norm & Pauli Exclusion (`torusSlaterDet`,
   `integral_norm_torusSlaterDet_sq`):** proves that for any `f : Fin n → ℤ × ℤ`,
   `∫_{(T²)^n} |det[e_{f i}(x j)]|² dx = n!` if `f` is injective and `0` otherwise.
2. **Exact `n`-Point Torus Szegő-Determinant Integral (`integral_norm_det_szegoKernelCutoff_sq`):**
   proves by `L²((T²)^n)` orthogonality that
   `∫_{(T²)^n} ∫_{(T²)^n} ‖det[S_S(x_i, y_j; β)]‖² dy dx = (n!)² ∑_{T ∈ S.powersetCard n} ∏_{k ∈ T} λ_k(β)⁻¹`.
3. **Exact UV-Cutoff Fermionic Fredholm Expansion (`prod_one_add_eq_sum_powersetCard`,
   `fermionicFredholmCutoff_eq_prod`, `single_pair_szego_integral_eq_counterterm`):**
   proves for ALL `m ∈ ℝ` and every finite mode set `S` with `λ_k(β) ≠ 0` on `S`,
   `∑_{n=0}^{|S|} (m^{2n} / (n!)²) ∫_{(T²)^n × (T²)^n} ‖det[S_S(x_i, y_j; β)]‖² dy dx = ∏_{k ∈ S} (1 + m² / λ_k(β))`,
   with the `n = 1` single-pair term identically equal to the local vacuum-energy counterterm
   `∑_{k ∈ S} m² / λ_k(β)`.

**Scope honesty:** This is an exact **fermionic** Fredholm identity for the twisted massive Dirac
operator on `T²(L₁, L₂)`. As proved in `torus_single_antiperiodic_ne_bosonic_gas`, on `T²` the
single antiperiodic Dirac determinant does not equal the bosonic Gaussian neutral gas pointwise;
matching the bosonic torus gas requires averaging over flat boundary twists `α ∈ [0, 1)²`
weighted by the massless determinant `detFlat` (not formalized here).
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.SineGordonCritical4Pi

open scoped Real ENNReal BigOperators Matrix ComplexConjugate
open MeasureTheory Filter
open SymmetryPhysics.QFT2D.Phi42D SymmetryPhysics.QFT2D.Schwinger2D
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral
open SymmetryPhysics.LatticeGauge.Grassmann

noncomputable section

/-! ### 1. Torus Product Measure & `L²((T²)^n)` Slater Determinant Norm -/

/-- Fundamental rectangle measure on `[0, L₁] × [0, L₂]` representing `T²(L₁, L₂)`. -/
def torusRectMeasure (L₁ L₂ : ℝ) : Measure (ℝ × ℝ) :=
  volume.restrict (Set.Icc (0 : ℝ) L₁ ×ˢ Set.Icc (0 : ℝ) L₂)

/-- `n`-fold product measure on `(T²(L₁, L₂))^n`. -/
def torusPowMeasure (L₁ L₂ : ℝ) (n : ℕ) : Measure (Fin n → ℝ × ℝ) :=
  Measure.pi (fun _ : Fin n => torusRectMeasure L₁ L₂)

instance instIsFiniteMeasure_torusRectMeasure (L₁ L₂ : ℝ) :
    IsFiniteMeasure (torusRectMeasure L₁ L₂) :=
  ⟨by
    rw [torusRectMeasure, Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Icc, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩

instance instIsFiniteMeasure_torusPowMeasure (L₁ L₂ : ℝ) (n : ℕ) :
    IsFiniteMeasure (torusPowMeasure L₁ L₂ n) := by
  unfold torusPowMeasure; infer_instance

/-- `n`-mode Slater determinant `Φ_f(x) = det[e_{f i}(x j)]` on `(T²(L₁, L₂))^n`. -/
def torusSlaterDet (L₁ L₂ : ℝ) (β : ℝ × ℝ) {n : ℕ} (f : Fin n → ℤ × ℤ)
    (x : Fin n → ℝ × ℝ) : ℂ :=
  (Matrix.of fun i j : Fin n =>
    torusFourierMode L₁ L₂ β (f i).1 (f i).2 ![(x j).1, (x j).2]).det

private lemma continuous_torusFourierMode_pair (L₁ L₂ : ℝ) (β : ℝ × ℝ) (k : ℤ × ℤ) :
    Continuous (fun x : ℝ × ℝ => torusFourierMode L₁ L₂ β k.1 k.2 ![x.1, x.2]) := by
  unfold torusFourierMode
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  fun_prop

private lemma integral_torusFourierMode_mul_conj {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (β : ℝ × ℝ) (k l : ℤ × ℤ) :
    ∫ x, torusFourierMode L₁ L₂ β k.1 k.2 ![x.1, x.2] *
        conj (torusFourierMode L₁ L₂ β l.1 l.2 ![x.1, x.2]) ∂torusRectMeasure L₁ L₂ =
      if k = l then 1 else 0 := by
  have hint : IntegrableOn (fun x : ℝ × ℝ =>
      torusFourierMode L₁ L₂ β k.1 k.2 ![x.1, x.2] *
        conj (torusFourierMode L₁ L₂ β l.1 l.2 ![x.1, x.2]))
      (Set.Icc (0 : ℝ) L₁ ×ˢ Set.Icc (0 : ℝ) L₂) volume :=
    ((continuous_torusFourierMode_pair L₁ L₂ β k).mul
      (Complex.continuous_conj.comp (continuous_torusFourierMode_pair L₁ L₂ β l))).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  change ∫ x in Set.Icc (0 : ℝ) L₁ ×ˢ Set.Icc (0 : ℝ) L₂, _ = _
  rw [Measure.volume_eq_prod, setIntegral_prod _ (by rwa [← Measure.volume_eq_prod])]
  simp_rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hL₁.le, ← intervalIntegral.integral_of_le hL₂.le]
  have horth := torusChiralSpinor_orthonormal hL₁ hL₂ β l.1 l.2 k.1 k.2 0 0
  have hrew : ∀ x₀ x₁ : ℝ,
      (∑ i : Fin 2, conj (torusChiralSpinor L₁ L₂ β l.1 l.2 0 ![x₀, x₁] i) *
        torusChiralSpinor L₁ L₂ β k.1 k.2 0 ![x₀, x₁] i) =
      torusFourierMode L₁ L₂ β k.1 k.2 ![x₀, x₁] *
        conj (torusFourierMode L₁ L₂ β l.1 l.2 ![x₀, x₁]) := fun x₀ x₁ => by
    rw [Fin.sum_univ_two]; simp [torusChiralSpinor, mul_comm]
  simp_rw [hrew] at horth
  rw [horth]
  rcases k with ⟨k₁, k₂⟩; rcases l with ⟨l₁, l₂⟩
  by_cases h1 : l₁ = k₁ <;> by_cases h2 : l₂ = k₂
  · subst h1; subst h2; simp
  · subst h1; simp [h2, Ne.symm h2]
  · subst h2; simp [h1, Ne.symm h1]
  · simp [h1, Ne.symm h1]

private lemma integrable_prod_torusFourierMode {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (β : ℝ × ℝ) {n : ℕ} (f g : Fin n → ℤ × ℤ) :
    Integrable (fun x : Fin n → ℝ × ℝ =>
      ∏ j : Fin n, torusFourierMode L₁ L₂ β (f j).1 (f j).2 ![(x j).1, (x j).2] *
        conj (torusFourierMode L₁ L₂ β (g j).1 (g j).2 ![(x j).1, (x j).2]))
      (torusPowMeasure L₁ L₂ n) := by
  have hbound : ∀ (k : ℤ × ℤ) (u : ℝ × ℝ), ‖torusFourierMode L₁ L₂ β k.1 k.2 ![u.1, u.2]‖ =
      (Real.sqrt (L₁ * L₂))⁻¹ := fun k u => by
    unfold torusFourierMode
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt (L₁ * L₂)),
      one_div, show -2 * (Real.pi : ℂ) * Complex.I *
        (((((k.1 : ℝ) + β.1) * (![u.1, u.2] 0) / L₁ + ((k.2 : ℝ) + β.2) * (![u.1, u.2] 1) / L₂ : ℝ)) : ℂ) =
        (((-2 * Real.pi * (((k.1 : ℝ) + β.1) * u.1 / L₁ + ((k.2 : ℝ) + β.2) * u.2 / L₂) : ℝ)) : ℂ) * Complex.I by
        simp; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  refine (integrable_const ((L₁ * L₂)⁻¹ ^ n)).mono' ?_ (Eventually.of_forall fun x => ?_)
  · exact (continuous_finsetProd _ fun j _ =>
      ((continuous_torusFourierMode_pair L₁ L₂ β (f j)).comp (continuous_apply j)).mul
        ((Complex.continuous_conj.comp (continuous_torusFourierMode_pair L₁ L₂ β (g j))).comp
          (continuous_apply j))).aestronglyMeasurable
  · rw [norm_prod]
    have hterm : ∀ j : Fin n, ‖torusFourierMode L₁ L₂ β (f j).1 (f j).2 ![(x j).1, (x j).2] *
        conj (torusFourierMode L₁ L₂ β (g j).1 (g j).2 ![(x j).1, (x j).2])‖ = (L₁ * L₂)⁻¹ := fun j => by
      rw [norm_mul, Complex.norm_conj, hbound, hbound, ← mul_inv, Real.mul_self_sqrt (by positivity)]
    simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; exact le_rfl

/-- Exact `L²((T²)^n)` norm of an `n`-mode Slater determinant: equals `n!` if `f` is injective,
and `0` otherwise (Pauli exclusion). -/
theorem integral_norm_torusSlaterDet_sq {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (β : ℝ × ℝ) {n : ℕ} (f : Fin n → ℤ × ℤ) :
    ∫ x, ((‖torusSlaterDet L₁ L₂ β f x‖ ^ 2 : ℝ) : ℂ) ∂torusPowMeasure L₁ L₂ n =
      if Function.Injective f then (n.factorial : ℂ) else 0 := by
  have hnorm : ∀ x : Fin n → ℝ × ℝ,
      ((‖torusSlaterDet L₁ L₂ β f x‖ ^ 2 : ℝ) : ℂ) =
      ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ j : Fin n, torusFourierMode L₁ L₂ β (f (σ j)).1 (f (σ j)).2 ![(x j).1, (x j).2] *
            conj (torusFourierMode L₁ L₂ β (f (τ j)).1 (f (τ j)).2 ![(x j).1, (x j).2]) := fun x => by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
    unfold torusSlaterDet
    rw [Matrix.det_apply, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
    simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul, map_mul, map_intCast, map_prod]
    rw [Finset.prod_mul_distrib]; ring
  simp_rw [hnorm]
  have hint_inner : ∀ σ τ : Equiv.Perm (Fin n), Integrable (fun x : Fin n → ℝ × ℝ =>
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
        ∏ j : Fin n, torusFourierMode L₁ L₂ β (f (σ j)).1 (f (σ j)).2 ![(x j).1, (x j).2] *
          conj (torusFourierMode L₁ L₂ β (f (τ j)).1 (f (τ j)).2 ![(x j).1, (x j).2]))
      (torusPowMeasure L₁ L₂ n) := fun σ τ =>
    (integrable_prod_torusFourierMode hL₁ hL₂ β (f ∘ σ) (f ∘ τ)).const_mul _
  rw [integral_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ => hint_inner σ τ]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      ∫ x, ∑ τ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ j : Fin n, torusFourierMode L₁ L₂ β (f (σ j)).1 (f (σ j)).2 ![(x j).1, (x j).2] *
            conj (torusFourierMode L₁ L₂ β (f (τ j)).1 (f (τ j)).2 ![(x j).1, (x j).2])
        ∂torusPowMeasure L₁ L₂ n =
      ∑ τ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          if f ∘ σ = f ∘ τ then (1 : ℂ) else 0 := fun σ => by
    rw [integral_finsetSum _ fun τ _ => hint_inner σ τ]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [integral_const_mul, torusPowMeasure,
      MeasureTheory.integral_fintype_prod_eq_prod
        (f := fun j (u : ℝ × ℝ) =>
          torusFourierMode L₁ L₂ β (f (σ j)).1 (f (σ j)).2 ![u.1, u.2] *
            conj (torusFourierMode L₁ L₂ β (f (τ j)).1 (f (τ j)).2 ![u.1, u.2]))]
    simp_rw [integral_torusFourierMode_mul_conj hL₁ hL₂ β]
    congr 1
    by_cases h : f ∘ σ = f ∘ τ
    · rw [if_pos h]
      refine Finset.prod_eq_one fun j _ => by
        rw [if_pos (by simpa [Function.comp_apply] using congrFun h j)]
    · rw [if_neg h]
      have hex : ∃ j : Fin n, f (σ j) ≠ f (τ j) := by
        by_contra hall; push Not at hall; exact h (funext hall)
      obtain ⟨j, hj⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
  simp_rw [hterm]
  by_cases hinj : Function.Injective f
  · rw [if_pos hinj]
    have hdiag : ∀ σ : Equiv.Perm (Fin n),
        ∑ τ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            (if f ∘ σ = f ∘ τ then (1 : ℂ) else 0) = 1 := fun σ => by
      rw [Finset.sum_eq_single σ]
      · simp only [↓reduceIte, mul_one]
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
      · intro τ _ hne
        have hcomp : f ∘ σ ≠ f ∘ τ := fun heq => hne (Equiv.ext fun j => (hinj (congrFun heq j)).symm)
        simp [hcomp]
      · intro h; exact (h (Finset.mem_univ σ)).elim
    simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]
  · rw [if_neg hinj]
    have hex : ∃ a b : Fin n, a ≠ b ∧ f a = f b := by
      unfold Function.Injective at hinj; push Not at hinj
      obtain ⟨a, b, hab, hne⟩ := hinj; exact ⟨a, b, hne, hab⟩
    obtain ⟨a, b, hab, hfab⟩ := hex
    let s : Equiv.Perm (Fin n) := Equiv.swap a b
    have hfs : ∀ j : Fin n, f (s j) = f j := fun j => by
      dsimp [s]
      by_cases hja : j = a
      · subst hja; rw [Equiv.swap_apply_left]; exact hfab.symm
      · by_cases hjb : j = b
        · subst hjb; rw [Equiv.swap_apply_right]; exact hfab
        · rw [Equiv.swap_apply_of_ne_of_ne hja hjb]
    have hsgn : Equiv.Perm.sign s = -1 := Equiv.Perm.sign_swap hab
    refine Finset.sum_eq_zero fun σ _ => ?_
    have hneg : ∑ τ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          (if f ∘ σ = f ∘ τ then (1 : ℂ) else 0) =
        -(∑ τ : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
            (if f ∘ σ = f ∘ τ then (1 : ℂ) else 0)) := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun τ => ?_
      have hcomp : f ∘ (s * τ) = f ∘ τ := funext fun j => hfs (τ j)
      simp only [Equiv.coe_mulLeft, map_mul, hsgn, hcomp, Units.val_mul, Units.val_neg,
        Units.val_one, Int.cast_mul, Int.cast_neg, Int.cast_one]
      ring
    have h2 : (2 : ℂ) * ∑ τ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          (if f ∘ σ = f ∘ τ then (1 : ℂ) else 0) = 0 := by
      linear_combination hneg
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-! ### 2. Exact `n`-Point Torus Szegő-Determinant Integral & Fermionic Fredholm Expansion -/

private lemma det_szegoKernelCutoff_expand (L₁ L₂ : ℝ) (β : ℝ × ℝ) (S : Finset (ℤ × ℤ))
    {n : ℕ} (x y : Fin n → ℝ × ℝ) :
    (Matrix.of fun i j : Fin n => szegoKernelCutoff L₁ L₂ β S (x i) (y j)).det =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin n => S),
        (∏ i : Fin n, Complex.I / diracEigRect L₁ L₂ β (0, 0) (f i).1 (f i).2) *
          (∏ i : Fin n, torusFourierMode L₁ L₂ β (f i).1 (f i).2 ![(x i).1, (x i).2]) *
          conj (torusSlaterDet L₁ L₂ β f y) := by
  let c : ℤ × ℤ → ℂ := fun k => Complex.I / diracEigRect L₁ L₂ β (0, 0) k.1 k.2
  rw [Matrix.det_apply]
  have hprod_sum : ∀ σ : Equiv.Perm (Fin n),
      ∏ j : Fin n, szegoKernelCutoff L₁ L₂ β S (x (σ j)) (y j) =
        ∑ f ∈ Fintype.piFinset (fun _ : Fin n => S),
          (∏ i : Fin n, c (f i)) *
            (∏ i : Fin n, torusFourierMode L₁ L₂ β (f i).1 (f i).2 ![(x i).1, (x i).2]) *
            (∏ j : Fin n, conj (torusFourierMode L₁ L₂ β (f (σ j)).1 (f (σ j)).2 ![(y j).1, (y j).2])) := fun σ => by
    simp_rw [szegoKernelCutoff]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_nbij' (fun (g : Fin n → ℤ × ℤ) i => g (σ⁻¹ i)) (fun (f : Fin n → ℤ × ℤ) j => f (σ j))
      (fun g hg => by rw [Fintype.mem_piFinset] at hg ⊢; intro i; exact hg (σ⁻¹ i))
      (fun f hf => by rw [Fintype.mem_piFinset] at hf ⊢; intro j; exact hf (σ j))
      (fun g _ => funext fun j => by simp)
      (fun f _ => funext fun i => by simp)
      (fun g _ => ?_)
    simp_rw [Finset.prod_mul_distrib]
    have hinv_s : ∀ j : Fin n, σ⁻¹ (σ j) = j := fun j => by
      change (σ⁻¹ * σ) j = j; simp
    have h1 : ∏ j : Fin n, c (g j) = ∏ i : Fin n, c (g (σ⁻¹ i)) :=
      Fintype.prod_equiv σ _ _ fun j => by rw [hinv_s j]
    have h2 : ∏ j : Fin n, torusFourierMode L₁ L₂ β (g j).1 (g j).2 ![(x (σ j)).1, (x (σ j)).2] =
        ∏ i : Fin n, torusFourierMode L₁ L₂ β (g (σ⁻¹ i)).1 (g (σ⁻¹ i)).2 ![(x i).1, (x i).2] :=
      Fintype.prod_equiv σ _ _ fun j => by rw [hinv_s j]
    have h3 : ∏ j : Fin n, conj (torusFourierMode L₁ L₂ β (g j).1 (g j).2 ![(y j).1, (y j).2]) =
        ∏ j : Fin n, conj (torusFourierMode L₁ L₂ β (g (σ⁻¹ (σ j))).1 (g (σ⁻¹ (σ j))).2 ![(y j).1, (y j).2]) :=
      Finset.prod_congr rfl fun j _ => by rw [hinv_s j]
    rw [h1, h2, h3]
  simp_rw [Matrix.of_apply, hprod_sum, Units.smul_def, zsmul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  unfold torusSlaterDet
  rw [Matrix.det_apply, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul, map_mul, map_intCast, map_prod]; ring

private lemma sum_inj_piFinset_eq_factorial_mul_powersetCard {α : Type*} [DecidableEq α]
    (S : Finset α) (w : α → ℂ) (n : ℕ) :
    ∑ f ∈ (Fintype.piFinset (fun _ : Fin n => S)).filter (fun f : Fin n → α => Function.Injective f),
        ∏ i : Fin n, w (f i) =
      (n.factorial : ℂ) * ∑ T ∈ S.powersetCard n, ∏ k ∈ T, w k := by
  let injSet := (Fintype.piFinset (fun _ : Fin n => S)).filter (fun f : Fin n → α => Function.Injective f)
  have hmap : ∀ f ∈ injSet, Finset.univ.image f ∈ S.powersetCard n := fun f hf => by
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hf
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.image_subset_iff.mpr fun i _ => hf.1 i,
      by rw [Finset.card_image_of_injective _ hf.2, Finset.card_fin]⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmap, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hcardT : T.card = n := (Finset.mem_powersetCard.mp hT).2
  have hsubT : T ⊆ S := (Finset.mem_powersetCard.mp hT).1
  have hprod_eq : ∀ f ∈ injSet.filter (fun f => Finset.univ.image f = T),
      (∏ i : Fin n, w (f i)) = ∏ k ∈ T, w k := fun f hf => by
    rw [Finset.mem_filter] at hf
    rw [← hf.2, Finset.prod_image (fun i _ j _ h => (Finset.mem_filter.mp hf.1).2 h)]
  rw [Finset.sum_congr rfl hprod_eq, Finset.sum_const, nsmul_eq_mul]
  congr 1
  have hcard_fib : (injSet.filter (fun f => Finset.univ.image f = T)).card = n.factorial := by
    let e : (Fin n ≃ T) ≃ {f // f ∈ injSet.filter (fun f => Finset.univ.image f = T)} :=
      { toFun := fun σ => ⟨fun i => (σ i).1, by
          rw [Finset.mem_filter, Finset.mem_filter, Fintype.mem_piFinset]
          refine ⟨⟨fun i => hsubT (σ i).2, fun i j h => σ.injective (Subtype.ext h)⟩, ?_⟩
          ext k; simp only [Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi⟩ => hi ▸ (σ i).2, fun hk => ⟨σ.symm ⟨k, hk⟩, by simp⟩⟩⟩
        invFun := fun f =>
          Equiv.ofBijective (fun i => ⟨f.1 i,
            (Finset.ext_iff.mp (Finset.mem_filter.mp f.2).2 (f.1 i)).mp
              (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩)
            ⟨fun i j h => (Finset.mem_filter.mp (Finset.mem_filter.mp f.2).1).2 (congrArg Subtype.val h),
             fun ⟨k, hk⟩ => by
              have hk' : k ∈ Finset.univ.image f.1 :=
                (Finset.ext_iff.mp (Finset.mem_filter.mp f.2).2 k).mpr hk
              rw [Finset.mem_image] at hk'
              obtain ⟨i, _, hi⟩ := hk'; exact ⟨i, Subtype.ext hi⟩⟩
        left_inv := fun σ => Equiv.ext fun i => Subtype.ext rfl
        right_inv := fun f => Subtype.ext (funext fun _ => rfl) }
    have eT : ↥T ≃ Fin n := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcardT])
    rw [← Fintype.card_coe, ← Fintype.card_congr e,
      Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin n)) eT),
      Fintype.card_perm, Fintype.card_fin]
  exact_mod_cast hcard_fib

/-- **Exact `n`-Point Position-Space Torus Szegő-Determinant Integral (Andréief / Cauchy–Binet):**
for every finite mode set `S` with `λ_k(β) ≠ 0` on `S`,
`∫_{(T²)^n} ∫_{(T²)^n} ‖det[S_S(x_i, y_j; β)]‖² dy dx = (n!)² ∑_{T ∈ S.powersetCard n} ∏_{k ∈ T} λ_k(β)⁻¹`. -/
theorem integral_norm_det_szegoKernelCutoff_sq {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (β : ℝ × ℝ) (S : Finset (ℤ × ℤ)) (_hnz : ∀ k ∈ S, torusLapEig L₁ L₂ β k ≠ 0) (n : ℕ) :
    ∫ x, ∫ y, ‖(Matrix.of fun i j : Fin n => szegoKernelCutoff L₁ L₂ β S (x i) (y j)).det‖ ^ 2
        ∂torusPowMeasure L₁ L₂ n ∂torusPowMeasure L₁ L₂ n =
      ((n.factorial : ℝ) ^ 2) *
        ∑ T ∈ S.powersetCard n, ∏ k ∈ T, (torusLapEig L₁ L₂ β k)⁻¹ := by
  let c : ℤ × ℤ → ℂ := fun k => Complex.I / diracEigRect L₁ L₂ β (0, 0) k.1 k.2
  have hc_sq : ∀ k : ℤ × ℤ, c k * conj (c k) = ((torusLapEig L₁ L₂ β k : ℝ)⁻¹ : ℂ) := fun k => by
    dsimp [c]
    rw [Complex.mul_conj, Complex.normSq_div, Complex.normSq_I, Complex.normSq_eq_norm_sq,
      ← torusLapEig_eq_normSq_diracEigRect]; push_cast; rw [one_div]
  have hC : ((∫ x, ∫ y, ‖(Matrix.of fun i j : Fin n => szegoKernelCutoff L₁ L₂ β S (x i) (y j)).det‖ ^ 2
        ∂torusPowMeasure L₁ L₂ n ∂torusPowMeasure L₁ L₂ n : ℝ) : ℂ) =
      (((n.factorial : ℝ) ^ 2 * ∑ T ∈ S.powersetCard n, ∏ k ∈ T, (torusLapEig L₁ L₂ β k)⁻¹ : ℝ) : ℂ) := by
    have hofR1 : ∀ x : Fin n → ℝ × ℝ, ((∫ y, ‖(Matrix.of fun i j : Fin n => szegoKernelCutoff L₁ L₂ β S (x i) (y j)).det‖ ^ 2
        ∂torusPowMeasure L₁ L₂ n : ℝ) : ℂ) =
        ∫ y, ((‖(Matrix.of fun i j : Fin n => szegoKernelCutoff L₁ L₂ β S (x i) (y j)).det‖ ^ 2 : ℝ) : ℂ)
          ∂torusPowMeasure L₁ L₂ n := fun _ => (integral_ofReal (𝕜 := ℂ)).symm
    have hofR2 : ((∫ x, ∫ y, ‖(Matrix.of fun i j : Fin n => szegoKernelCutoff L₁ L₂ β S (x i) (y j)).det‖ ^ 2
        ∂torusPowMeasure L₁ L₂ n ∂torusPowMeasure L₁ L₂ n : ℝ) : ℂ) =
        ∫ x, ((∫ y, ‖(Matrix.of fun i j : Fin n => szegoKernelCutoff L₁ L₂ β S (x i) (y j)).det‖ ^ 2
          ∂torusPowMeasure L₁ L₂ n : ℝ) : ℂ) ∂torusPowMeasure L₁ L₂ n :=
      (integral_ofReal (𝕜 := ℂ)).symm
    have hslat_int : ∀ f g : Fin n → ℤ × ℤ,
        Integrable (fun y => conj (torusSlaterDet L₁ L₂ β f y) * torusSlaterDet L₁ L₂ β g y)
          (torusPowMeasure L₁ L₂ n) := fun f g => by
      have hrew : (fun y => conj (torusSlaterDet L₁ L₂ β f y) * torusSlaterDet L₁ L₂ β g y) =
          fun y => ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
            ((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ) *
              ∏ j : Fin n, torusFourierMode L₁ L₂ β (g (τ j)).1 (g (τ j)).2 ![(y j).1, (y j).2] *
                conj (torusFourierMode L₁ L₂ β (f (σ j)).1 (f (σ j)).2 ![(y j).1, (y j).2]) := funext fun y => by
        unfold torusSlaterDet
        rw [Matrix.det_apply, Matrix.det_apply, map_sum, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
        simp only [Matrix.of_apply, Units.smul_def, zsmul_eq_mul, map_mul, map_intCast, map_prod]
        rw [Finset.prod_mul_distrib]; ring
      rw [hrew]
      exact integrable_finsetSum _ fun σ _ => integrable_finsetSum _ fun τ _ =>
        (integrable_prod_torusFourierMode hL₁ hL₂ β (g ∘ τ) (f ∘ σ)).const_mul _
    have hnorm_xy : ∀ x y : Fin n → ℝ × ℝ,
        ((‖(Matrix.of fun i j : Fin n => szegoKernelCutoff L₁ L₂ β S (x i) (y j)).det‖ ^ 2 : ℝ) : ℂ) =
        ∑ f ∈ Fintype.piFinset (fun _ : Fin n => S), ∑ g ∈ Fintype.piFinset (fun _ : Fin n => S),
          ((∏ i : Fin n, c (f i)) * conj (∏ i : Fin n, c (g i)) *
            ∏ i : Fin n, torusFourierMode L₁ L₂ β (f i).1 (f i).2 ![(x i).1, (x i).2] *
              conj (torusFourierMode L₁ L₂ β (g i).1 (g i).2 ![(x i).1, (x i).2])) *
            (conj (torusSlaterDet L₁ L₂ β f y) * torusSlaterDet L₁ L₂ β g y) := fun x y => by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, det_szegoKernelCutoff_expand, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
      simp only [map_mul, Complex.conj_conj, map_prod]
      rw [Finset.prod_mul_distrib]; ring
    rw [hofR2]; simp_rw [hofR1, hnorm_xy]
    have hIy : ∀ x : Fin n → ℝ × ℝ,
        ∫ y, ∑ f ∈ Fintype.piFinset (fun _ : Fin n => S), ∑ g ∈ Fintype.piFinset (fun _ : Fin n => S),
          ((∏ i : Fin n, c (f i)) * conj (∏ i : Fin n, c (g i)) *
            ∏ i : Fin n, torusFourierMode L₁ L₂ β (f i).1 (f i).2 ![(x i).1, (x i).2] *
              conj (torusFourierMode L₁ L₂ β (g i).1 (g i).2 ![(x i).1, (x i).2])) *
            (conj (torusSlaterDet L₁ L₂ β f y) * torusSlaterDet L₁ L₂ β g y)
          ∂torusPowMeasure L₁ L₂ n =
        ∑ f ∈ Fintype.piFinset (fun _ : Fin n => S), ∑ g ∈ Fintype.piFinset (fun _ : Fin n => S),
          (((∏ i : Fin n, c (f i)) * conj (∏ i : Fin n, c (g i))) *
            (∫ y, conj (torusSlaterDet L₁ L₂ β f y) * torusSlaterDet L₁ L₂ β g y ∂torusPowMeasure L₁ L₂ n)) *
            ∏ i : Fin n, torusFourierMode L₁ L₂ β (f i).1 (f i).2 ![(x i).1, (x i).2] *
              conj (torusFourierMode L₁ L₂ β (g i).1 (g i).2 ![(x i).1, (x i).2]) := fun x => by
      rw [integral_finsetSum _ fun f _ => integrable_finsetSum _ fun g _ => (hslat_int f g).const_mul _]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [integral_finsetSum _ fun g _ => (hslat_int f g).const_mul _]
      refine Finset.sum_congr rfl fun g _ => by rw [integral_const_mul]; ring
    simp_rw [hIy]
    rw [integral_finsetSum _ fun f _ => integrable_finsetSum _ fun g _ =>
      (integrable_prod_torusFourierMode hL₁ hL₂ β f g).const_mul _]
    have hIx : ∀ f ∈ Fintype.piFinset (fun _ : Fin n => S),
        ∫ x, ∑ g ∈ Fintype.piFinset (fun _ : Fin n => S),
          (((∏ i : Fin n, c (f i)) * conj (∏ i : Fin n, c (g i))) *
            (∫ y, conj (torusSlaterDet L₁ L₂ β f y) * torusSlaterDet L₁ L₂ β g y ∂torusPowMeasure L₁ L₂ n)) *
            ∏ i : Fin n, torusFourierMode L₁ L₂ β (f i).1 (f i).2 ![(x i).1, (x i).2] *
              conj (torusFourierMode L₁ L₂ β (g i).1 (g i).2 ![(x i).1, (x i).2])
          ∂torusPowMeasure L₁ L₂ n =
        (∏ i : Fin n, ((torusLapEig L₁ L₂ β (f i) : ℝ)⁻¹ : ℂ)) *
          if Function.Injective f then (n.factorial : ℂ) else 0 := fun f hf => by
      rw [integral_finsetSum _ fun g _ => (integrable_prod_torusFourierMode hL₁ hL₂ β f g).const_mul _]
      have hterm : ∀ g ∈ Fintype.piFinset (fun _ : Fin n => S),
          ∫ x, (((∏ i : Fin n, c (f i)) * conj (∏ i : Fin n, c (g i))) *
              (∫ y, conj (torusSlaterDet L₁ L₂ β f y) * torusSlaterDet L₁ L₂ β g y ∂torusPowMeasure L₁ L₂ n)) *
              ∏ i : Fin n, torusFourierMode L₁ L₂ β (f i).1 (f i).2 ![(x i).1, (x i).2] *
                conj (torusFourierMode L₁ L₂ β (g i).1 (g i).2 ![(x i).1, (x i).2])
            ∂torusPowMeasure L₁ L₂ n =
          if g = f then
            (∏ i : Fin n, ((torusLapEig L₁ L₂ β (f i) : ℝ)⁻¹ : ℂ)) *
              if Function.Injective f then (n.factorial : ℂ) else 0
          else 0 := fun g _ => by
        rw [integral_const_mul, torusPowMeasure,
          MeasureTheory.integral_fintype_prod_eq_prod
            (f := fun j (u : ℝ × ℝ) =>
              torusFourierMode L₁ L₂ β (f j).1 (f j).2 ![u.1, u.2] *
                conj (torusFourierMode L₁ L₂ β (g j).1 (g j).2 ![u.1, u.2]))]
        simp_rw [integral_torusFourierMode_mul_conj hL₁ hL₂ β]
        by_cases hgf : g = f
        · subst hgf
          rw [if_pos rfl, Finset.prod_eq_one (fun j _ => if_pos rfl), mul_one, map_prod,
            ← Finset.prod_mul_distrib]
          have hcc : ∏ i : Fin n, c (g i) * conj (c (g i)) =
              ∏ i : Fin n, ((torusLapEig L₁ L₂ β (g i) : ℝ)⁻¹ : ℂ) :=
            Finset.prod_congr rfl fun i _ => hc_sq (g i)
          have hy : (∫ y, conj (torusSlaterDet L₁ L₂ β g y) * torusSlaterDet L₁ L₂ β g y
              ∂Measure.pi (fun _ : Fin n => torusRectMeasure L₁ L₂)) =
              if Function.Injective g then (n.factorial : ℂ) else 0 := by
            have hrew : (fun y => conj (torusSlaterDet L₁ L₂ β g y) * torusSlaterDet L₁ L₂ β g y) =
                fun y => ((‖torusSlaterDet L₁ L₂ β g y‖ ^ 2 : ℝ) : ℂ) := funext fun y => by
              rw [Complex.conj_mul', Complex.ofReal_pow]
            rw [hrew]; exact integral_norm_torusSlaterDet_sq hL₁ hL₂ β g
          rw [hcc, hy]
        · rw [if_neg hgf]
          have hex : ∃ j : Fin n, f j ≠ g j := by
            by_contra hall; push Not at hall; exact hgf (funext fun j => (hall j).symm)
          obtain ⟨j, hj⟩ := hex
          have hp0 : (∏ i : Fin n, if f i = g i then (1 : ℂ) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
          rw [hp0, mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hf]
    rw [Finset.sum_congr rfl hIx]
    have hfilt : ∑ f ∈ Fintype.piFinset (fun _ : Fin n => S),
        (∏ i : Fin n, ((torusLapEig L₁ L₂ β (f i) : ℝ)⁻¹ : ℂ)) *
          (if Function.Injective f then (n.factorial : ℂ) else 0) =
        (n.factorial : ℂ) * ∑ f ∈ (Fintype.piFinset (fun _ : Fin n => S)).filter
          (fun f : Fin n → ℤ × ℤ => Function.Injective f),
          ∏ i : Fin n, ((torusLapEig L₁ L₂ β (f i) : ℝ)⁻¹ : ℂ) := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun f _ => by split_ifs <;> ring
    rw [hfilt, sum_inj_piFinset_eq_factorial_mul_powersetCard S
      (fun k => ((torusLapEig L₁ L₂ β k : ℝ)⁻¹ : ℂ)) n]
    push_cast; ring
  exact Complex.ofReal_injective hC

/-- **Exact Elementary-Symmetric Expansion of `∏_{k ∈ S} (1 + m² / λ_k(β))`:**
valid for every finite mode set `S`, twist `β`, and ALL `m ∈ ℝ`. -/
theorem prod_one_add_eq_sum_powersetCard (L₁ L₂ : ℝ) (β : ℝ × ℝ) (S : Finset (ℤ × ℤ)) (m : ℝ) :
    ∏ k ∈ S, (1 + m ^ 2 / torusLapEig L₁ L₂ β k) =
      ∑ n ∈ Finset.range (S.card + 1),
        m ^ (2 * n) * ∑ T ∈ S.powersetCard n, ∏ k ∈ T, (torusLapEig L₁ L₂ β k)⁻¹ := by
  have h1 : ∏ k ∈ S, (1 + m ^ 2 / torusLapEig L₁ L₂ β k) =
      ∑ T ∈ S.powerset, ∏ k ∈ T, (m ^ 2 / torusLapEig L₁ L₂ β k) := by
    have hadd := Finset.prod_add (fun k => m ^ 2 / torusLapEig L₁ L₂ β k) (fun _ => (1 : ℝ)) S
    simp only [Finset.prod_const_one, mul_one] at hadd
    simpa [add_comm] using hadd
  rw [h1]
  have hmap : ∀ T ∈ S.powerset, T.card ∈ Finset.range (S.card + 1) := fun T hT =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hT)))
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hfil : S.powerset.filter (fun T => T.card = n) = S.powersetCard n := by
    ext T; simp [Finset.mem_powersetCard]
  rw [hfil, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT => ?_
  have hcard : T.card = n := (Finset.mem_powersetCard.mp hT).2
  simp_rw [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, hcard, ← pow_mul]

/-- **Exact UV-Cutoff Fermionic Fredholm Expansion on `T²(L₁, L₂)`:**
for every finite mode set `S` with `λ_k(β) ≠ 0` on `S` and ALL `m ∈ ℝ`,
`∑_{n=0}^{|S|} (m^{2n} / (n!)²) ∫_{(T²)^n} ∫_{(T²)^n} ‖det[S_S(x_i, y_j; β)]‖² dy dx = ∏_{k ∈ S} (1 + m² / λ_k(β))`. -/
theorem fermionicFredholmCutoff_eq_prod {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (β : ℝ × ℝ) (S : Finset (ℤ × ℤ)) (hnz : ∀ k ∈ S, torusLapEig L₁ L₂ β k ≠ 0) (m : ℝ) :
    ∑ n ∈ Finset.range (S.card + 1),
      (m ^ (2 * n) / ((n.factorial : ℝ) ^ 2)) *
        ∫ x, ∫ y, ‖(Matrix.of fun i j : Fin n => szegoKernelCutoff L₁ L₂ β S (x i) (y j)).det‖ ^ 2
          ∂torusPowMeasure L₁ L₂ n ∂torusPowMeasure L₁ L₂ n =
      ∏ k ∈ S, (1 + m ^ 2 / torusLapEig L₁ L₂ β k) := by
  rw [prod_one_add_eq_sum_powersetCard]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [integral_norm_det_szegoKernelCutoff_sq hL₁ hL₂ β S hnz n]
  have hf : ((n.factorial : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  field_simp [hf]

/-- **Exact `n = 1` Single-Pair Identification with the Local Vacuum-Energy Counterterm:**
`m² ∫_{T²} ∫_{T²} ‖S_S(x, y; β)‖² dy dx = ∑_{k ∈ S} (m² / λ_k(β))`. -/
theorem single_pair_szego_integral_eq_counterterm {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (β : ℝ × ℝ) (S : Finset (ℤ × ℤ)) (hnz : ∀ k ∈ S, torusLapEig L₁ L₂ β k ≠ 0) (m : ℝ) :
    m ^ 2 * ∫ x, ∫ y, ‖(Matrix.of fun i j : Fin 1 => szegoKernelCutoff L₁ L₂ β S (x i) (y j)).det‖ ^ 2
        ∂torusPowMeasure L₁ L₂ 1 ∂torusPowMeasure L₁ L₂ 1 =
      ∑ k ∈ S, m ^ 2 / torusLapEig L₁ L₂ β k := by
  rw [integral_norm_det_szegoKernelCutoff_sq hL₁ hL₂ β S hnz 1]
  simp only [Nat.factorial_one, Nat.cast_one, one_pow, one_mul, Finset.powersetCard_one,
    Finset.sum_map, Function.Embedding.coeFn_mk, Finset.prod_singleton, Finset.mul_sum, div_eq_mul_inv]

/-- Non-vacuity witness: verifies the `n = 2` plane Cauchy–Coulomb identity, the single-mode
antiperiodic Berezin massive/massless ratio `1 + 1 / (2π²)`, and the torus half-period zero. -/
theorem antiperiodic_szego_fredholm_nonvacuity_check :
    let x : Fin 2 → ℝ × ℝ := ![(0, 0), (1, 0)]
    let y : Fin 2 → ℝ × ℝ := ![(0, 1), (1, 1)]
    planeCoulombGasWeight x y = ‖(cauchyMatrix (zOfPt ∘ x) (zOfPt ∘ y)).det‖ ^ 2 ∧
    berezinInt (gExp (fermionAction (torusMassiveDiracFinMat 1 1 apTwist {(0, 0)} 1))) /
      berezinInt (gExp (fermionAction (torusMassiveDiracFinMat 1 1 apTwist {(0, 0)} 0))) =
      ((1 + 1 / (2 * Real.pi ^ 2) : ℝ) : ℂ) ∧
    szegoKernelCutoff 1 1 apTwist (symAPBox 0) (1 / 2, 1 / 2) (0, 0) = 0 := by
  intro x y
  refine ⟨(planeCoulombGasWeight_eq_norm_det_cauchyMatrix_sq x y
    (fun i j h => by fin_cases i <;> fin_cases j <;> simp [x] at h ⊢)
    (fun i j h => by fin_cases i <;> fin_cases j <;> simp [y] at h ⊢)
    (fun i j h => by fin_cases i <;> fin_cases j <;> simp [x, y] at h)).1, ?_,
    szegoKernelCutoff_antiperiodic_halfPeriod_eq_zero zero_lt_one zero_lt_one 0⟩
  rw [berezin_massiveDirac_ratio 1 1 apTwist {(0, 0)} 1
    (fun k _ => (apLapEig_pos zero_lt_one zero_lt_one k).ne')]
  simp only [Finset.prod_singleton, one_pow, torusLapEig, apTwist, Int.cast_zero, zero_add, div_one]
  congr 1; ring

end

end SymmetryPhysics.QFT2D.Schwinger2D.SineGordonCritical4Pi
