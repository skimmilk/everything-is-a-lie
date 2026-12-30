/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975.OS1975ConvPart

/-!
# Coordinate-0 Multiplication and Translation-Decay Seminorm Bounds

Provides the coordinate-0 multiplication CLMs `mulCoord0CLM` and `mulCoord0LeftCLM`,
preservation of `ZeroAtCoincidences`, and the uniform `(1 + ‖u‖)⁻⁵` Schwartz seminorm decay
estimates used in `OS1975TranslationFact.lean`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open MeasureTheory Filter Topology Metric Complex
open scoped BigOperators NNReal

noncomputable section

/-- Multiply `Ψ : SchwartzConfig (m + 1)` by `x ↦ f (x 0)` (`f : TestFn4D`). -/
def mulCoord0CLM (m : ℕ) (f : TestFn4D) :
    SchwartzConfig (m + 1) →L[ℂ] SchwartzConfig (m + 1) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : Fin (m + 1) → Momentum => f (x 0))

lemma mulCoord0CLM_apply {m : ℕ} (f : TestFn4D) (Ψ : SchwartzConfig (m + 1))
    (x : Fin (m + 1) → Momentum) :
    mulCoord0CLM m f Ψ x = f (x 0) * Ψ x := by
  let P0 : (Fin (m + 1) → Momentum) →L[ℝ] Momentum :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => Momentum) 0
  have htg : Function.HasTemperateGrowth (fun y : Fin (m + 1) → Momentum => f (y 0)) :=
    f.hasTemperateGrowth.comp P0.hasTemperateGrowth
  rw [mulCoord0CLM, SchwartzMap.smulLeftCLM_apply_apply htg, smul_eq_mul]

lemma mulCoord0CLM_mem_zeroAtCoincidences {m : ℕ} (f : TestFn4D) {Φ : SchwartzConfig (m + 1)}
    (hΦ : Φ ∈ ZeroAtCoincidences (m + 1)) : mulCoord0CLM m f Φ ∈ ZeroAtCoincidences (m + 1) := by
  intro i j hij x hxy k
  let P0 : (Fin (m + 1) → Momentum) →L[ℝ] Momentum :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => Momentum) 0
  have hfun : (⇑(mulCoord0CLM m f Φ) : (Fin (m + 1) → Momentum) → ℂ) =
      fun y => (⇑f ∘ P0) y * Φ y := funext fun y => mulCoord0CLM_apply f Φ y
  rw [hfun]
  have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := k) (N := (⊤ : ℕ∞))
    ((f.smooth ⊤).comp P0.contDiff) (Φ.smooth ⊤) x (by exact_mod_cast le_top)
  have h0 : (∑ r ∈ Finset.range (k + 1), (k.choose r : ℝ) * ‖iteratedFDeriv ℝ r (⇑f ∘ P0) x‖ *
      ‖iteratedFDeriv ℝ (k - r) (⇑Φ) x‖) = 0 :=
    Finset.sum_eq_zero fun r _ => by rw [hΦ i j hij x hxy (k - r), norm_zero, mul_zero]
  rw [h0] at hleib
  exact norm_eq_zero.mp (le_antisymm hleib (norm_nonneg _))

/-- Continuity of `f ↦ mulCoord0CLM m f Ψ` for fixed `Ψ : SchwartzConfig (m + 1)`. -/
def mulCoord0LeftCLM (m : ℕ) (Ψ : SchwartzConfig (m + 1)) :
    TestFn4D →L[ℂ] SchwartzConfig (m + 1) := by
  let L : TestFn4D →ₗ[ℂ] SchwartzConfig (m + 1) :=
    { toFun := fun f => mulCoord0CLM m f Ψ
      map_add' := fun f₁ f₂ => by ext x; simp only [mulCoord0CLM_apply, add_apply]; ring
      map_smul' := fun c f => by
        ext x; simp only [mulCoord0CLM_apply, smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  refine ⟨L, (schwartz_withSeminorms ℂ Momentum ℂ).continuous_of_isBounded
    (schwartz_withSeminorms ℂ (Fin (m + 1) → Momentum) ℂ) L fun ⟨K, l⟩ => ?_⟩
  let P0 : (Fin (m + 1) → Momentum) →L[ℝ] Momentum :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => Momentum) 0
  have hP0_norm : ‖P0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]; exact norm_le_pi_norm v 0
  let s : Finset (ℕ × ℕ) := (Finset.range (l + 1)).image fun r => (0, r)
  let C_val : ℝ := ∑ r ∈ Finset.range (l + 1), (l.choose r : ℝ) * SchwartzMap.seminorm ℂ K (l - r) Ψ
  have hC_nn : 0 ≤ C_val := Finset.sum_nonneg fun r _ =>
    mul_nonneg (Nat.cast_nonneg _) (apply_nonneg (SchwartzMap.seminorm ℂ K (l - r)) Ψ)
  refine ⟨s, ⟨C_val, hC_nn⟩, Seminorm.le_def.mpr fun f => ?_⟩
  change SchwartzMap.seminorm ℂ K l (mulCoord0CLM m f Ψ) ≤
    C_val * (s.sup (schwartzSeminormFamily ℂ Momentum ℂ)) f
  refine SchwartzMap.seminorm_le_bound ℂ K l (mulCoord0CLM m f Ψ)
    (mul_nonneg hC_nn (apply_nonneg (s.sup (schwartzSeminormFamily ℂ Momentum ℂ)) f)) fun x => ?_
  have hfun : (⇑(mulCoord0CLM m f Ψ) : (Fin (m + 1) → Momentum) → ℂ) =
      fun y => (⇑f ∘ P0) y * Ψ y := funext fun y => mulCoord0CLM_apply f Ψ y
  rw [hfun]
  have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := l) (N := (⊤ : ℕ∞))
    ((f.smooth ⊤).comp P0.contDiff) (Ψ.smooth ⊤) x (by exact_mod_cast le_top)
  refine (mul_le_mul_of_nonneg_left hleib (pow_nonneg (norm_nonneg _) _)).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun r hr => ?_
  have hder : ‖iteratedFDeriv ℝ r (⇑f ∘ P0) x‖ ≤ (s.sup (schwartzSeminormFamily ℂ Momentum ℂ)) f := by
    rw [P0.iteratedFDeriv_comp_right (n := r) ((f.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)) x (i := r) le_rfl]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hp : (∏ _ : Fin r, ‖P0‖) ≤ 1 := Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hP0_norm)
    refine (mul_le_of_le_one_right (norm_nonneg _) hp).trans ?_
    have hsn : ‖iteratedFDeriv ℝ r (⇑f) (x 0)‖ ≤ SchwartzMap.seminorm ℂ 0 r f := by
      simpa using SchwartzMap.le_seminorm ℂ 0 r f (x 0)
    have hmem : (0, r) ∈ s := Finset.mem_image.mpr ⟨r, hr, rfl⟩
    exact hsn.trans (Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ Momentum ℂ) hmem) f)
  calc ‖x‖ ^ K * ((l.choose r : ℝ) * ‖iteratedFDeriv ℝ r (⇑f ∘ P0) x‖ * ‖iteratedFDeriv ℝ (l - r) (⇑Ψ) x‖)
      = (l.choose r : ℝ) * (‖x‖ ^ K * ‖iteratedFDeriv ℝ (l - r) (⇑Ψ) x‖) * ‖iteratedFDeriv ℝ r (⇑f ∘ P0) x‖ := by ring
    _ ≤ (l.choose r : ℝ) * SchwartzMap.seminorm ℂ K (l - r) Ψ * (s.sup (schwartzSeminormFamily ℂ Momentum ℂ)) f :=
        mul_le_mul (mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℂ K (l - r) Ψ x) (Nat.cast_nonneg _))
          hder (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (apply_nonneg (SchwartzMap.seminorm ℂ K (l - r)) Ψ))

lemma finset_sup_schwartz_le_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (t : Finset (ℕ × ℕ)) (ψ : SchwartzMap E ℂ) :
    (t.sup (schwartzSeminormFamily ℂ E ℂ)) ψ ≤ ∑ p ∈ t, SchwartzMap.seminorm ℂ p.1 p.2 ψ := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sup_insert, Seminorm.sup_apply, Finset.sum_insert ha]
    exact sup_le (le_add_of_le_of_nonneg le_rfl (Finset.sum_nonneg fun p _ => apply_nonneg (SchwartzMap.seminorm ℂ p.1 p.2) ψ))
      (le_add_of_nonneg_of_le (apply_nonneg (SchwartzMap.seminorm ℂ a.1 a.2) ψ) ih)

lemma integrable_inv_one_add_norm_pow5 :
    Integrable (fun u : Momentum => (1 + ‖u‖)⁻¹ ^ 5) volume := by
  have h1 := integrable_one_add_norm (E := Momentum) (μ := (volume : Measure Momentum)) (r := (5 : ℝ)) (by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Module.finrank_self, smul_eq_mul, mul_one]; norm_num)
  exact h1.congr (ae_of_all _ fun u => by
    dsimp only; rw [Real.rpow_neg (by positivity), show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, inv_pow])

private lemma pow5_one_add_le (t : ℝ) (ht : 0 ≤ t) : (1 + t) ^ 5 ≤ 2 ^ 5 * (1 + t ^ 5) := by
  have hm : 1 + t ≤ 2 * max 1 t := by linarith [le_max_left 1 t, le_max_right 1 t]
  calc (1 + t) ^ 5 ≤ (2 * max 1 t) ^ 5 := pow_le_pow_left₀ (by positivity) hm 5
    _ = 2 ^ 5 * (max 1 t) ^ 5 := mul_pow _ _ _
    _ ≤ 2 ^ 5 * (1 + t ^ 5) := mul_le_mul_of_nonneg_left (by
        rcases le_total 1 t with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h, one_pow]; linarith [pow_nonneg ht 5]) (by positivity)

private lemma pow5_tri_one_add (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : c ≤ a + b) :
    (1 + c) ^ 5 ≤ 2 ^ 5 * ((1 + a) ^ 5 + (1 + b) ^ 5) := by
  have h1 : 1 + c ≤ (1 + a) + (1 + b) := by linarith
  have h2 : (1 + a) + (1 + b) ≤ 2 * max (1 + a) (1 + b) := by
    linarith [le_max_left (1 + a) (1 + b), le_max_right (1 + a) (1 + b)]
  calc (1 + c) ^ 5 ≤ (2 * max (1 + a) (1 + b)) ^ 5 := pow_le_pow_left₀ (by positivity) (h1.trans h2) 5
    _ = 2 ^ 5 * (max (1 + a) (1 + b)) ^ 5 := mul_pow _ _ _
    _ ≤ 2 ^ 5 * ((1 + a) ^ 5 + (1 + b) ^ 5) := mul_le_mul_of_nonneg_left (by
        rcases le_total (1 + a) (1 + b) with hle | hle
        · rw [max_eq_right hle]; linarith [pow_nonneg (by linarith : 0 ≤ 1 + a) 5]
        · rw [max_eq_left hle]; linarith [pow_nonneg (by linarith : 0 ≤ 1 + b) 5]) (by positivity)

private lemma seminorm_le_sum_Iic {m : ℕ} {A B a b : ℕ} (ha : a ≤ A) (hb : b ≤ B)
    (Ψ : SchwartzConfig (m + 1)) :
    SchwartzMap.seminorm ℂ a b Ψ ≤
      ∑ p ∈ Finset.Iic A ×ˢ Finset.Iic B, SchwartzMap.seminorm ℂ p.1 p.2 Ψ :=
  Finset.single_le_sum (f := fun p : ℕ × ℕ => SchwartzMap.seminorm ℂ p.1 p.2 Ψ)
    (s := Finset.Iic A ×ˢ Finset.Iic B) (a := (a, b))
    (fun p _ => apply_nonneg (SchwartzMap.seminorm ℂ p.1 p.2) Ψ)
    (Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr ha, Finset.mem_Iic.mpr hb⟩)

private lemma mulCoord0_trans_term_bound {m K L r : ℕ} (u : Momentum) (Ψ : SchwartzConfig (m + 1))
    (x : Fin (m + 1) → Momentum) {S : ℝ}
    (hs1 : SchwartzMap.seminorm ℂ K (L - r) Ψ ≤ S)
    (hs2 : SchwartzMap.seminorm ℂ (K + 5) (L - r) Ψ ≤ S) :
    ((1 + ‖x 0 - u‖) ^ 5 + (1 + ‖x 0‖) ^ 5) *
        (‖x‖ ^ K * ((L.choose r : ℝ) * ‖iteratedFDeriv ℝ r (⇑unitGauss4D) (x 0 - u)‖ *
          ‖iteratedFDeriv ℝ (L - r) (⇑Ψ) x‖)) ≤
      (L.choose r : ℝ) *
        (32 * (SchwartzMap.seminorm ℂ 0 r unitGauss4D + SchwartzMap.seminorm ℂ 5 r unitGauss4D) +
          64 * SchwartzMap.seminorm ℂ 0 r unitGauss4D) * S := by
  have hx0_le : ‖x 0‖ ≤ ‖x‖ := norm_le_pi_norm x 0
  have h0g : ‖iteratedFDeriv ℝ r (⇑unitGauss4D) (x 0 - u)‖ ≤ SchwartzMap.seminorm ℂ 0 r unitGauss4D := by
    simpa using SchwartzMap.le_seminorm ℂ 0 r unitGauss4D (x 0 - u)
  have h5g : ‖x 0 - u‖ ^ 5 * ‖iteratedFDeriv ℝ r (⇑unitGauss4D) (x 0 - u)‖ ≤ SchwartzMap.seminorm ℂ 5 r unitGauss4D :=
    SchwartzMap.le_seminorm ℂ 5 r unitGauss4D (x 0 - u)
  have hA : (1 + ‖x 0 - u‖) ^ 5 * ‖iteratedFDeriv ℝ r (⇑unitGauss4D) (x 0 - u)‖ ≤
      32 * (SchwartzMap.seminorm ℂ 0 r unitGauss4D + SchwartzMap.seminorm ℂ 5 r unitGauss4D) := by
    have hp := pow5_one_add_le ‖x 0 - u‖ (norm_nonneg _)
    have hnn := norm_nonneg (iteratedFDeriv ℝ r (⇑unitGauss4D) (x 0 - u))
    have h1 := mul_le_mul_of_nonneg_right hp hnn
    linarith
  have hΨ1 : ‖x‖ ^ K * ‖iteratedFDeriv ℝ (L - r) (⇑Ψ) x‖ ≤ S :=
    (SchwartzMap.le_seminorm ℂ K (L - r) Ψ x).trans hs1
  have hΨ2 : ‖x‖ ^ K * ‖x‖ ^ 5 * ‖iteratedFDeriv ℝ (L - r) (⇑Ψ) x‖ ≤ S := by
    rw [← pow_add]; exact (SchwartzMap.le_seminorm ℂ (K + 5) (L - r) Ψ x).trans hs2
  have hB : (1 + ‖x 0‖) ^ 5 * (‖x‖ ^ K * ‖iteratedFDeriv ℝ (L - r) (⇑Ψ) x‖) ≤ 64 * S := by
    have hle : (1 + ‖x 0‖) ^ 5 ≤ 32 * (1 + ‖x‖ ^ 5) := by
      have h1 := (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖x 0‖ ≤ 1 + ‖x‖) 5).trans
        (pow5_one_add_le ‖x‖ (norm_nonneg _))
      linarith
    have h1 := mul_le_mul_of_nonneg_right hle (show 0 ≤ ‖x‖ ^ K * ‖iteratedFDeriv ℝ (L - r) (⇑Ψ) x‖ by positivity)
    linarith
  have hterm1 : (1 + ‖x 0 - u‖) ^ 5 * ‖iteratedFDeriv ℝ r (⇑unitGauss4D) (x 0 - u)‖ *
      (‖x‖ ^ K * ‖iteratedFDeriv ℝ (L - r) (⇑Ψ) x‖) ≤
      32 * (SchwartzMap.seminorm ℂ 0 r unitGauss4D + SchwartzMap.seminorm ℂ 5 r unitGauss4D) * S :=
    mul_le_mul hA hΨ1 (by positivity) (mul_nonneg (by norm_num)
      (add_nonneg (apply_nonneg (SchwartzMap.seminorm ℂ 0 r) unitGauss4D)
        (apply_nonneg (SchwartzMap.seminorm ℂ 5 r) unitGauss4D)))
  have hterm2 : ‖iteratedFDeriv ℝ r (⇑unitGauss4D) (x 0 - u)‖ *
      ((1 + ‖x 0‖) ^ 5 * (‖x‖ ^ K * ‖iteratedFDeriv ℝ (L - r) (⇑Ψ) x‖)) ≤
      SchwartzMap.seminorm ℂ 0 r unitGauss4D * (64 * S) :=
    mul_le_mul h0g hB (by positivity) (apply_nonneg (SchwartzMap.seminorm ℂ 0 r) unitGauss4D)
  have hcomb : ((1 + ‖x 0 - u‖) ^ 5 + (1 + ‖x 0‖) ^ 5) *
      (‖x‖ ^ K * ((L.choose r : ℝ) * ‖iteratedFDeriv ℝ r (⇑unitGauss4D) (x 0 - u)‖ *
        ‖iteratedFDeriv ℝ (L - r) (⇑Ψ) x‖)) =
      (L.choose r : ℝ) *
        ((1 + ‖x 0 - u‖) ^ 5 * ‖iteratedFDeriv ℝ r (⇑unitGauss4D) (x 0 - u)‖ *
          (‖x‖ ^ K * ‖iteratedFDeriv ℝ (L - r) (⇑Ψ) x‖) +
         ‖iteratedFDeriv ℝ r (⇑unitGauss4D) (x 0 - u)‖ *
          ((1 + ‖x 0‖) ^ 5 * (‖x‖ ^ K * ‖iteratedFDeriv ℝ (L - r) (⇑Ψ) x‖))) := by ring
  rw [hcomb]
  have hsum := mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) (Nat.cast_nonneg (α := ℝ) (L.choose r))
  linarith

/-- Uniform `(1 + ‖u‖)⁻⁵` decay estimate for `u ↦ mulCoord0CLM m (euclidTransTestFn u unitGauss4D) Ψ`. -/
lemma seminorm_mulCoord0_trans_le (m K L : ℕ) :
    ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), 0 ≤ C ∧
      ∀ (u : Momentum) (Ψ : SchwartzConfig (m + 1)),
        SchwartzMap.seminorm ℂ K L (mulCoord0CLM m (euclidTransTestFn u unitGauss4D) Ψ) ≤
          C * (1 + ‖u‖)⁻¹ ^ 5 * ∑ p ∈ s, SchwartzMap.seminorm ℂ p.1 p.2 Ψ := by
  let P0 : (Fin (m + 1) → Momentum) →L[ℝ] Momentum :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => Momentum) 0
  have hP0_norm : ‖P0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]; exact norm_le_pi_norm v 0
  let s : Finset (ℕ × ℕ) := Finset.Iic (K + 5) ×ˢ Finset.Iic L
  let C : ℝ := 32 * ∑ r ∈ Finset.range (L + 1), (L.choose r : ℝ) *
    (32 * (SchwartzMap.seminorm ℂ 0 r unitGauss4D + SchwartzMap.seminorm ℂ 5 r unitGauss4D) +
      64 * SchwartzMap.seminorm ℂ 0 r unitGauss4D)
  have hC_nn : 0 ≤ C := mul_nonneg (by norm_num) (Finset.sum_nonneg fun r _ =>
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg
      (mul_nonneg (by norm_num) (add_nonneg (apply_nonneg (SchwartzMap.seminorm ℂ 0 r) unitGauss4D)
        (apply_nonneg (SchwartzMap.seminorm ℂ 5 r) unitGauss4D)))
      (mul_nonneg (by norm_num) (apply_nonneg (SchwartzMap.seminorm ℂ 0 r) unitGauss4D))))
  refine ⟨C, s, hC_nn, fun u Ψ => ?_⟩
  have hpos : (0 : ℝ) < (1 + ‖u‖) ^ 5 := by positivity
  set S_Ψ : ℝ := ∑ p ∈ s, SchwartzMap.seminorm ℂ p.1 p.2 Ψ
  have hS_nn : 0 ≤ S_Ψ := Finset.sum_nonneg fun p _ => apply_nonneg (SchwartzMap.seminorm ℂ p.1 p.2) Ψ
  rw [inv_pow, mul_comm C _, mul_assoc, ← div_eq_inv_mul]
  refine SchwartzMap.seminorm_le_bound ℂ K L (mulCoord0CLM m (euclidTransTestFn u unitGauss4D) Ψ)
    (div_nonneg (mul_nonneg hC_nn hS_nn) hpos.le) fun x => ?_
  rw [le_div_iff₀ hpos]
  have hfun : (⇑(mulCoord0CLM m (euclidTransTestFn u unitGauss4D) Ψ) : (Fin (m + 1) → Momentum) → ℂ) =
      fun y => (⇑(euclidTransTestFn u unitGauss4D) ∘ P0) y * Ψ y := funext fun y => mulCoord0CLM_apply _ _ y
  rw [hfun]
  have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := L) (N := (⊤ : ℕ∞))
    (((euclidTransTestFn u unitGauss4D).smooth ⊤).comp P0.contDiff) (Ψ.smooth ⊤) x (by exact_mod_cast le_top)
  have htri : (1 + ‖u‖) ^ 5 ≤ 32 * ((1 + ‖x 0 - u‖) ^ 5 + (1 + ‖x 0‖) ^ 5) := by
    have h1 := pow5_tri_one_add ‖x 0 - u‖ ‖x 0‖ ‖u‖ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (by have := norm_sub_le (x 0) (x 0 - u); rw [sub_sub_cancel] at this; linarith)
    linarith
  have hder (r : ℕ) : ‖iteratedFDeriv ℝ r (⇑(euclidTransTestFn u unitGauss4D) ∘ P0) x‖ ≤
      ‖iteratedFDeriv ℝ r (⇑unitGauss4D) (x 0 - u)‖ := by
    rw [P0.iteratedFDeriv_comp_right (n := r) (((euclidTransTestFn u unitGauss4D).smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)) x (i := r) le_rfl]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hp : (∏ _ : Fin r, ‖P0‖) ≤ 1 := Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hP0_norm)
    refine (mul_le_of_le_one_right (norm_nonneg _) hp).trans_eq ?_
    have hf : (⇑(euclidTransTestFn u unitGauss4D) : Momentum → ℂ) = fun y => unitGauss4D (y - u) :=
      funext fun y => euclidTransTestFn_apply u unitGauss4D y
    change ‖iteratedFDeriv ℝ r (⇑(euclidTransTestFn u unitGauss4D)) (x 0)‖ = _
    rw [hf, iteratedFDeriv_comp_sub]
  have h1 : ‖iteratedFDeriv ℝ L (fun y => (⇑(euclidTransTestFn u unitGauss4D) ∘ P0) y * Ψ y) x‖ ≤
      ∑ r ∈ Finset.range (L + 1), (L.choose r : ℝ) *
        ‖iteratedFDeriv ℝ r (⇑unitGauss4D) (x 0 - u)‖ * ‖iteratedFDeriv ℝ (L - r) (⇑Ψ) x‖ :=
    hleib.trans (Finset.sum_le_sum fun r _ =>
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hder r) (Nat.cast_nonneg _)) (norm_nonneg _))
  have hstep1 : ‖x‖ ^ K * ‖iteratedFDeriv ℝ L (fun y => (⇑(euclidTransTestFn u unitGauss4D) ∘ P0) y * Ψ y) x‖ * (1 + ‖u‖) ^ 5 ≤
      32 * ∑ r ∈ Finset.range (L + 1),
        ((1 + ‖x 0 - u‖) ^ 5 + (1 + ‖x 0‖) ^ 5) *
          (‖x‖ ^ K * ((L.choose r : ℝ) * ‖iteratedFDeriv ℝ r (⇑unitGauss4D) (x 0 - u)‖ *
            ‖iteratedFDeriv ℝ (L - r) (⇑Ψ) x‖)) := by
    have ha := mul_le_mul htri (mul_le_mul_of_nonneg_left h1 (pow_nonneg (norm_nonneg x) K))
      (mul_nonneg (pow_nonneg (norm_nonneg x) K)
        (norm_nonneg (iteratedFDeriv ℝ L (fun y => (⇑(euclidTransTestFn u unitGauss4D) ∘ P0) y * Ψ y) x)))
      (by positivity)
    calc _ = (1 + ‖u‖) ^ 5 * (‖x‖ ^ K * ‖iteratedFDeriv ℝ L (fun y => (⇑(euclidTransTestFn u unitGauss4D) ∘ P0) y * Ψ y) x‖) := by ring
      _ ≤ (32 * ((1 + ‖x 0 - u‖) ^ 5 + (1 + ‖x 0‖) ^ 5)) *
            (‖x‖ ^ K * ∑ r ∈ Finset.range (L + 1), (L.choose r : ℝ) *
              ‖iteratedFDeriv ℝ r (⇑unitGauss4D) (x 0 - u)‖ * ‖iteratedFDeriv ℝ (L - r) (⇑Ψ) x‖) := ha
      _ = _ := by rw [mul_assoc (32 : ℝ), Finset.mul_sum, Finset.mul_sum]
  refine hstep1.trans ?_
  have hRHS_eq : C * S_Ψ =
      32 * ∑ r ∈ Finset.range (L + 1), (L.choose r : ℝ) *
        (32 * (SchwartzMap.seminorm ℂ 0 r unitGauss4D + SchwartzMap.seminorm ℂ 5 r unitGauss4D) +
          64 * SchwartzMap.seminorm ℂ 0 r unitGauss4D) * S_Ψ := by
    dsimp only [C]; rw [mul_assoc (32 : ℝ), Finset.sum_mul]
  rw [hRHS_eq]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) (by norm_num)
  exact mulCoord0_trans_term_bound u Ψ x
    (seminorm_le_sum_Iic (by omega) (Nat.sub_le L r) Ψ)
    (seminorm_le_sum_Iic le_rfl (Nat.sub_le L r) Ψ)

/-- Uniform `(1 + ‖u‖)⁻⁵` decay estimate for `u ↦ mulCoord0CLM m unitGauss4D (transConfigSchwartz (m + 1) (-u) Ψ)`. -/
lemma seminorm_mulCoord0_shift_le (m K L : ℕ) :
    ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), 0 ≤ C ∧
      ∀ (u : Momentum) (Ψ : SchwartzConfig (m + 1)),
        SchwartzMap.seminorm ℂ K L (mulCoord0CLM m unitGauss4D (transConfigSchwartz (m + 1) (-u) Ψ)) ≤
          C * (1 + ‖u‖)⁻¹ ^ 5 * ∑ p ∈ s, SchwartzMap.seminorm ℂ p.1 p.2 Ψ := by
  let P0 : (Fin (m + 1) → Momentum) →L[ℝ] Momentum :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => Momentum) 0
  have hP0_norm : ‖P0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]; exact norm_le_pi_norm v 0
  let s : Finset (ℕ × ℕ) := Finset.Iic (K + 5) ×ˢ Finset.Iic L
  let gSum (r : ℕ) : ℝ :=
    SchwartzMap.seminorm ℂ 0 r unitGauss4D + SchwartzMap.seminorm ℂ 5 r unitGauss4D +
    SchwartzMap.seminorm ℂ K r unitGauss4D + SchwartzMap.seminorm ℂ (K + 5) r unitGauss4D
  let C : ℝ := 2 ^ 10 * 4 ^ K * 8 * ∑ r ∈ Finset.range (L + 1), (L.choose r : ℝ) * gSum r
  have hC_nn : 0 ≤ C := mul_nonneg (by positivity) (Finset.sum_nonneg fun r _ =>
    mul_nonneg (Nat.cast_nonneg _) (add_nonneg (add_nonneg (add_nonneg
      (apply_nonneg (SchwartzMap.seminorm ℂ 0 r) unitGauss4D) (apply_nonneg (SchwartzMap.seminorm ℂ 5 r) unitGauss4D))
      (apply_nonneg (SchwartzMap.seminorm ℂ K r) unitGauss4D)) (apply_nonneg (SchwartzMap.seminorm ℂ (K + 5) r) unitGauss4D)))
  refine ⟨C, s, hC_nn, fun u Ψ => ?_⟩
  have hpos : (0 : ℝ) < (1 + ‖u‖) ^ 5 := by positivity
  set S_Ψ : ℝ := ∑ p ∈ s, SchwartzMap.seminorm ℂ p.1 p.2 Ψ
  have hS_nn : 0 ≤ S_Ψ := Finset.sum_nonneg fun p _ => apply_nonneg (SchwartzMap.seminorm ℂ p.1 p.2) Ψ
  rw [inv_pow, mul_comm C _, mul_assoc, ← div_eq_inv_mul]
  refine SchwartzMap.seminorm_le_bound ℂ K L (mulCoord0CLM m unitGauss4D (transConfigSchwartz (m + 1) (-u) Ψ))
    (div_nonneg (mul_nonneg hC_nn hS_nn) hpos.le) fun x => ?_
  rw [le_div_iff₀ hpos]
  let y : Fin (m + 1) → Momentum := fun i => x i + u
  have hfun : (⇑(mulCoord0CLM m unitGauss4D (transConfigSchwartz (m + 1) (-u) Ψ)) :
      (Fin (m + 1) → Momentum) → ℂ) =
      fun z => (⇑unitGauss4D ∘ P0) z * (⇑Ψ ∘ fun w => w - (fun _ => -u)) z := funext fun z => by
    rw [mulCoord0CLM_apply, transConfigSchwartz_apply]; rfl
  rw [hfun]
  have hΨshift_cd : ContDiff ℝ (⊤ : ℕ∞) (⇑Ψ ∘ fun w : Fin (m + 1) → Momentum => w - (fun _ => -u)) :=
    (Ψ.smooth ⊤).comp (contDiff_id.sub contDiff_const)
  have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := L) (N := (⊤ : ℕ∞))
    ((unitGauss4D.smooth ⊤).comp P0.contDiff) hΨshift_cd x (by exact_mod_cast le_top)
  have hderG (r : ℕ) : ‖iteratedFDeriv ℝ r (⇑unitGauss4D ∘ P0) x‖ ≤
      ‖iteratedFDeriv ℝ r (⇑unitGauss4D) (x 0)‖ := by
    rw [P0.iteratedFDeriv_comp_right (n := r) ((unitGauss4D.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)) x (i := r) le_rfl]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    exact mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hP0_norm))
  have hderΨ (r : ℕ) : ‖iteratedFDeriv ℝ r (⇑Ψ ∘ fun w : Fin (m + 1) → Momentum => w - (fun _ => -u)) x‖ =
      ‖iteratedFDeriv ℝ r (⇑Ψ) y‖ := by
    have hcomp : (⇑Ψ ∘ fun w : Fin (m + 1) → Momentum => w - (fun _ => -u)) =
        fun w => Ψ (w - (fun _ => -u)) := rfl
    rw [hcomp, iteratedFDeriv_comp_sub]
    congr 2; funext i; simp [y]
  have hx_le : ‖x‖ ≤ 2 * ‖y‖ + ‖x 0‖ := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have h1 : x i = (y i - y 0) + x 0 := by simp [y]
    have h2 : ‖x i‖ ≤ ‖y i‖ + ‖y 0‖ + ‖x 0‖ := by
      rw [h1]
      exact (norm_add_le (y i - y 0) (x 0)).trans (by linarith [norm_sub_le (y i) (y 0)])
    linarith [norm_le_pi_norm y i, norm_le_pi_norm y 0]
  have hxK : ‖x‖ ^ K ≤ 4 ^ K * (‖y‖ ^ K + ‖x 0‖ ^ K) := by
    have h1 : 2 * ‖y‖ + ‖x 0‖ ≤ 4 * max ‖y‖ ‖x 0‖ := by
      have hml := le_max_left ‖y‖ ‖x 0‖
      have hmr := le_max_right ‖y‖ ‖x 0‖
      have hnn := le_trans (norm_nonneg y) hml
      linarith
    calc ‖x‖ ^ K ≤ (4 * max ‖y‖ ‖x 0‖) ^ K := pow_le_pow_left₀ (norm_nonneg _) (hx_le.trans h1) K
      _ = 4 ^ K * (max ‖y‖ ‖x 0‖) ^ K := mul_pow _ _ _
      _ ≤ 4 ^ K * (‖y‖ ^ K + ‖x 0‖ ^ K) := mul_le_mul_of_nonneg_left (by
          rcases le_total ‖y‖ ‖x 0‖ with h | h
          · rw [max_eq_right h]; linarith [pow_nonneg (norm_nonneg y) K]
          · rw [max_eq_left h]; linarith [pow_nonneg (norm_nonneg (x 0)) K]) (by positivity)
  have hu5 : (1 + ‖u‖) ^ 5 ≤ 2 ^ 10 * ((1 + ‖x 0‖ ^ 5) + (1 + ‖y‖ ^ 5)) := by
    have hu_le : ‖u‖ ≤ ‖x 0‖ + ‖y‖ := by
      have h1 : u = y 0 - x 0 := by simp [y]
      rw [h1]; exact (norm_sub_le _ _).trans (by linarith [norm_le_pi_norm y 0])
    have h1 := pow5_tri_one_add ‖x 0‖ ‖y‖ ‖u‖ (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) hu_le
    have h2 := pow5_one_add_le ‖x 0‖ (norm_nonneg _)
    have h3 := pow5_one_add_le ‖y‖ (norm_nonneg _)
    calc (1 + ‖u‖) ^ 5 ≤ 2 ^ 5 * (2 ^ 5 * (1 + ‖x 0‖ ^ 5) + 2 ^ 5 * (1 + ‖y‖ ^ 5)) :=
          h1.trans (mul_le_mul_of_nonneg_left (add_le_add h2 h3) (by positivity))
      _ = 2 ^ 10 * ((1 + ‖x 0‖ ^ 5) + (1 + ‖y‖ ^ 5)) := by ring
  have hwt : ‖x‖ ^ K * (1 + ‖u‖) ^ 5 ≤
      2 ^ 10 * 4 ^ K * (((1 + ‖x 0‖ ^ 5) + (1 + ‖y‖ ^ 5)) * (‖y‖ ^ K + ‖x 0‖ ^ K)) := by
    calc ‖x‖ ^ K * (1 + ‖u‖) ^ 5
        ≤ (4 ^ K * (‖y‖ ^ K + ‖x 0‖ ^ K)) * (2 ^ 10 * ((1 + ‖x 0‖ ^ 5) + (1 + ‖y‖ ^ 5))) :=
          mul_le_mul hxK hu5 (by positivity) (by positivity)
      _ = _ := by ring
  have hleib' : ‖iteratedFDeriv ℝ L (fun z => (⇑unitGauss4D ∘ ⇑P0) z * (⇑Ψ ∘ fun w => w - fun _ => -u) z) x‖ ≤
      ∑ r ∈ Finset.range (L + 1), (L.choose r : ℝ) *
        ‖iteratedFDeriv ℝ r (⇑unitGauss4D) (x 0)‖ * ‖iteratedFDeriv ℝ (L - r) (⇑Ψ) y‖ :=
    hleib.trans (Finset.sum_le_sum fun r _ => by
      rw [hderΨ (L - r)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hderG r) (Nat.cast_nonneg _)) (norm_nonneg _))
  calc ‖x‖ ^ K * ‖iteratedFDeriv ℝ L (fun z => (⇑unitGauss4D ∘ ⇑P0) z * (⇑Ψ ∘ fun w => w - fun _ => -u) z) x‖ * (1 + ‖u‖) ^ 5
      = (‖x‖ ^ K * (1 + ‖u‖) ^ 5) * ‖iteratedFDeriv ℝ L (fun z => (⇑unitGauss4D ∘ ⇑P0) z * (⇑Ψ ∘ fun w => w - fun _ => -u) z) x‖ := by ring
    _ ≤ (2 ^ 10 * 4 ^ K * (((1 + ‖x 0‖ ^ 5) + (1 + ‖y‖ ^ 5)) * (‖y‖ ^ K + ‖x 0‖ ^ K))) *
          ∑ r ∈ Finset.range (L + 1), (L.choose r : ℝ) *
            ‖iteratedFDeriv ℝ r (⇑unitGauss4D) (x 0)‖ * ‖iteratedFDeriv ℝ (L - r) (⇑Ψ) y‖ :=
        mul_le_mul hwt hleib' (norm_nonneg _) (by positivity)
    _ ≤ C * S_Ψ := by
        have hLHS_eq : (2 ^ 10 * 4 ^ K * (((1 + ‖x 0‖ ^ 5) + (1 + ‖y‖ ^ 5)) * (‖y‖ ^ K + ‖x 0‖ ^ K))) *
            ∑ r ∈ Finset.range (L + 1), (L.choose r : ℝ) *
              ‖iteratedFDeriv ℝ r (⇑unitGauss4D) (x 0)‖ * ‖iteratedFDeriv ℝ (L - r) (⇑Ψ) y‖ =
            2 ^ 10 * 4 ^ K * ∑ r ∈ Finset.range (L + 1),
              (((1 + ‖x 0‖ ^ 5) + (1 + ‖y‖ ^ 5)) * (‖y‖ ^ K + ‖x 0‖ ^ K)) *
                ((L.choose r : ℝ) * ‖iteratedFDeriv ℝ r (⇑unitGauss4D) (x 0)‖ * ‖iteratedFDeriv ℝ (L - r) (⇑Ψ) y‖) := by
          rw [mul_assoc, Finset.mul_sum]
        have hRHS_eq : C * S_Ψ =
            2 ^ 10 * 4 ^ K * ∑ r ∈ Finset.range (L + 1), (L.choose r : ℝ) * (8 * (gSum r * S_Ψ)) := by
          dsimp only [C]
          rw [show (2 ^ 10 * 4 ^ K * 8 * ∑ r ∈ Finset.range (L + 1), (L.choose r : ℝ) * gSum r) * S_Ψ =
            2 ^ 10 * 4 ^ K * ((∑ r ∈ Finset.range (L + 1), (L.choose r : ℝ) * gSum r) * (8 * S_Ψ)) by ring,
            Finset.sum_mul]
          congr 1; refine Finset.sum_congr rfl fun r _ => by ring
        rw [hLHS_eq, hRHS_eq]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) (by positivity)
        have hΨ_le (a : ℕ) (ha : a = 0 ∨ a = 5 ∨ a = K ∨ a = K + 5) :
            ‖y‖ ^ a * ‖iteratedFDeriv ℝ (L - r) (⇑Ψ) y‖ ≤ S_Ψ :=
          (SchwartzMap.le_seminorm ℂ a (L - r) Ψ y).trans
            (seminorm_le_sum_Iic (by rcases ha with rfl | rfl | rfl | rfl <;> omega) (Nat.sub_le L r) Ψ)
        have hG_le (a : ℕ) (ha : a = 0 ∨ a = 5 ∨ a = K ∨ a = K + 5) :
            ‖x 0‖ ^ a * ‖iteratedFDeriv ℝ r (⇑unitGauss4D) (x 0)‖ ≤ gSum r := by
          have hsn := SchwartzMap.le_seminorm ℂ a r unitGauss4D (x 0)
          dsimp only [gSum]
          have h0 : 0 ≤ SchwartzMap.seminorm ℂ 0 r unitGauss4D := apply_nonneg (SchwartzMap.seminorm ℂ 0 r) _
          have h5 : 0 ≤ SchwartzMap.seminorm ℂ 5 r unitGauss4D := apply_nonneg (SchwartzMap.seminorm ℂ 5 r) _
          have hK : 0 ≤ SchwartzMap.seminorm ℂ K r unitGauss4D := apply_nonneg (SchwartzMap.seminorm ℂ K r) _
          have hK5 : 0 ≤ SchwartzMap.seminorm ℂ (K + 5) r unitGauss4D := apply_nonneg (SchwartzMap.seminorm ℂ (K + 5) r) _
          rcases ha with rfl | rfl | rfl | rfl <;> linarith
        have hg_nn : 0 ≤ gSum r := add_nonneg (add_nonneg (add_nonneg
          (apply_nonneg (SchwartzMap.seminorm ℂ 0 r) _) (apply_nonneg (SchwartzMap.seminorm ℂ 5 r) _))
          (apply_nonneg (SchwartzMap.seminorm ℂ K r) _)) (apply_nonneg (SchwartzMap.seminorm ℂ (K + 5) r) _)
        have hΨ_nn (a : ℕ) : 0 ≤ ‖y‖ ^ a * ‖iteratedFDeriv ℝ (L - r) (⇑Ψ) y‖ :=
          mul_nonneg (pow_nonneg (norm_nonneg y) a) (norm_nonneg _)
        have h00 := mul_le_mul (hG_le 0 (Or.inl rfl)) (hΨ_le K (Or.inr (Or.inr (Or.inl rfl)))) (hΨ_nn K) hg_nn
        have h50 := mul_le_mul (hG_le 5 (Or.inr (Or.inl rfl))) (hΨ_le K (Or.inr (Or.inr (Or.inl rfl)))) (hΨ_nn K) hg_nn
        have h05 := mul_le_mul (hG_le 0 (Or.inl rfl)) (hΨ_le (K + 5) (Or.inr (Or.inr (Or.inr rfl)))) (hΨ_nn (K + 5)) hg_nn
        have hK0 := mul_le_mul (hG_le K (Or.inr (Or.inr (Or.inl rfl)))) (hΨ_le 0 (Or.inl rfl)) (hΨ_nn 0) hg_nn
        have hK5 := mul_le_mul (hG_le (K + 5) (Or.inr (Or.inr (Or.inr rfl)))) (hΨ_le 0 (Or.inl rfl)) (hΨ_nn 0) hg_nn
        have hK_5 := mul_le_mul (hG_le K (Or.inr (Or.inr (Or.inl rfl)))) (hΨ_le 5 (Or.inr (Or.inl rfl))) (hΨ_nn 5) hg_nn
        simp only [pow_zero, one_mul] at h00 h05 hK0 hK5
        rw [pow_add] at h05 hK5
        have hmain : (((1 + ‖x 0‖ ^ 5) + (1 + ‖y‖ ^ 5)) * (‖y‖ ^ K + ‖x 0‖ ^ K)) *
            (‖iteratedFDeriv ℝ r (⇑unitGauss4D) (x 0)‖ * ‖iteratedFDeriv ℝ (L - r) (⇑Ψ) y‖) ≤
            8 * (gSum r * S_Ψ) := by
          have hexp : (((1 + ‖x 0‖ ^ 5) + (1 + ‖y‖ ^ 5)) * (‖y‖ ^ K + ‖x 0‖ ^ K)) *
              (‖iteratedFDeriv ℝ r (⇑unitGauss4D) (x 0)‖ * ‖iteratedFDeriv ℝ (L - r) (⇑Ψ) y‖) =
              2 * (‖iteratedFDeriv ℝ r (⇑unitGauss4D) (x 0)‖ * (‖y‖ ^ K * ‖iteratedFDeriv ℝ (L - r) (⇑Ψ) y‖)) +
              (‖x 0‖ ^ 5 * ‖iteratedFDeriv ℝ r (⇑unitGauss4D) (x 0)‖ * (‖y‖ ^ K * ‖iteratedFDeriv ℝ (L - r) (⇑Ψ) y‖)) +
              (‖iteratedFDeriv ℝ r (⇑unitGauss4D) (x 0)‖ * (‖y‖ ^ K * ‖y‖ ^ 5 * ‖iteratedFDeriv ℝ (L - r) (⇑Ψ) y‖)) +
              2 * (‖x 0‖ ^ K * ‖iteratedFDeriv ℝ r (⇑unitGauss4D) (x 0)‖ * ‖iteratedFDeriv ℝ (L - r) (⇑Ψ) y‖) +
              (‖x 0‖ ^ K * ‖x 0‖ ^ 5 * ‖iteratedFDeriv ℝ r (⇑unitGauss4D) (x 0)‖ * ‖iteratedFDeriv ℝ (L - r) (⇑Ψ) y‖) +
              (‖x 0‖ ^ K * ‖iteratedFDeriv ℝ r (⇑unitGauss4D) (x 0)‖ * (‖y‖ ^ 5 * ‖iteratedFDeriv ℝ (L - r) (⇑Ψ) y‖)) := by ring
          linarith [h00, h50, h05, hK0, hK5, hK_5]
        have hstep := mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg (α := ℝ) (L.choose r))
        linarith

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
