/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.LevyMasterFieldCrossingGeom

/-!
# 4-Face Simple Crossing Makeenko–Migdal Equations (Finite `N` and Lévy Master Field)

Connects the fixed 4-edge simple crossing graph with `m` additional independent external faces
attached at its four corners to `GeneralMakeenkoMigdal.uN_crossing_leibniz_fierz` (see
`PlanarGraphReductionMaster.lean` for the edge-variable reduction on graphs given with spanning-tree
and triangular face-edge data; constructing that data for arbitrary embedded planar graphs remains
open) and proves:
1. `makeenko_migdal_uN_planar_crossing`: exact finite-`N` (`N ≥ 1`) planar-graph 4-face crossing
   equation `(∂_{t₀} - ∂_{t₁} + ∂_{t₂} - ∂_{t₃}) E_N(w₁ ++ w₂; t) = E_N([w₁, w₂]; t)`.
2. `makeenko_migdal_levy_master_crossing`: exact planar master-field Makeenko–Migdal crossing
   equation `(∂_{t₀} - ∂_{t₁} + ∂_{t₂} - ∂_{t₃}) Φ(w₁ ++ w₂; t) = Φ(w₁; t) * Φ(w₂; t)` with zero
   `1 / N²` remainder, for every simple crossing with arbitrary `m` external faces and positive
   face areas.
-/

namespace SymmetryPhysics.YangMills2D.LevyMasterField

open scoped Matrix Real ENNReal BigOperators
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.CompactLie SymmetryPhysics.Lie
open SymmetryPhysics.YangMills2D.CompactGroup SymmetryPhysics.YangMills2D.SUN
open SymmetryPhysics.YangMills2D.UNHeatEquation
open SymmetryPhysics.YangMills2D.GeneralMakeenkoMigdal

noncomputable section

/-- **Exact Finite-`N` Planar-Graph 4-Face Simple Crossing Makeenko–Migdal Equation (`U(N)`, `N ≥ 1`):**
for ANY two valid external paths `p₁` (`v₂ → v₁`) and `p₂` (`v₃ → v₀`) around a simple 4-face crossing
with `m` external faces and positive face areas `t = Fin.append ![t₀, t₁, t₂, t₃] s`,
`(∂_{t₀} - ∂_{t₁} + ∂_{t₂} - ∂_{t₃}) E_N(w₁ ++ w₂; t) = E_N([w₁, w₂]; t)`. -/
theorem makeenko_migdal_uN_planar_crossing {N : ℕ} (hN : 1 ≤ N) {m : ℕ} (base : Fin m → Fin 4)
    (p₁ p₂ : List (ExtStep m)) (hp₁ : IsExtPath base 2 1 p₁) (hp₂ : IsExtPath base 3 0 p₂)
    {t₀ t₁ t₂ t₃ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (ht₃ : 0 < t₃)
    {s : Fin m → ℝ} (hs : ∀ k : Fin m, 0 < s k) :
    let w₁ := extPathToWord p₁
    let w₂ := extPathToWord p₂
    let t : Fin (4 + m) → ℝ := Fin.append ![t₀, t₁, t₂, t₃] s
    deriv (fun a => uNMultiWordExpect N (singleWordConfig (w₁ ++ w₂)) (Function.update t 0 a)) t₀ -
    deriv (fun a => uNMultiWordExpect N (singleWordConfig (w₁ ++ w₂)) (Function.update t 1 a)) t₁ +
    deriv (fun a => uNMultiWordExpect N (singleWordConfig (w₁ ++ w₂)) (Function.update t 2 a)) t₂ -
    deriv (fun a => uNMultiWordExpect N (singleWordConfig (w₁ ++ w₂)) (Function.update t 3 a)) t₃ =
      uNMultiWordExpect N (pairWordConfig w₁ w₂) t := by
  have : NeZero N := ⟨by omega⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  intro w₁ w₂ t
  have ht_pos : ∀ c : Fin (4 + m), 0 < t c := fun c =>
    Fin.addCases (fun i => by fin_cases i <;> simpa [t, Fin.append_left] using (by assumption))
      (fun k => by simpa [t, Fin.append_right] using hs k) c
  have ht0 : t 0 = t₀ := fin_append_zero t₀ t₁ t₂ t₃ s
  have ht1 : t 1 = t₁ := fin_append_one t₀ t₁ t₂ t₃ s
  have ht2 : t 2 = t₂ := fin_append_two t₀ t₁ t₂ t₃ s
  have ht3 : t 3 = t₃ := fin_append_three t₀ t₁ t₂ t₃ s
  have hts (k : Fin m) : t (Fin.natAdd 4 k) = s k := Fin.append_right _ _ k
  have hA₀ : 0 < t₀ / (N : ℝ) := div_pos ht₀ hNpos
  have hA₁ : 0 < t₁ / (N : ℝ) := div_pos ht₁ hNpos
  have hA₂ : 0 < t₂ / (N : ℝ) := div_pos ht₂ hNpos
  have hA₃ : 0 < t₃ / (N : ℝ) := div_pos ht₃ hNpos
  let K (A : ℝ) := uNHeatKernel N A
  let ΔK (A : ℝ) := uNGroupLaplacian N (uNHeatKernel N A)
  have hcK₀ : Continuous (K (t₀ / (N : ℝ))) := continuous_uNHeatKernel hN hA₀
  have hcK₁ : Continuous (K (t₁ / (N : ℝ))) := continuous_uNHeatKernel hN hA₁
  have hcK₂ : Continuous (K (t₂ / (N : ℝ))) := continuous_uNHeatKernel hN hA₂
  have hcK₃ : Continuous (K (t₃ / (N : ℝ))) := continuous_uNHeatKernel hN hA₃
  have hcΔ₀ : Continuous (ΔK (t₀ / (N : ℝ))) := continuous_finsetSum _ fun a _ => (uN_heatKernel_smooth_derivs hN hA₀ a).2.1
  have hcΔ₁ : Continuous (ΔK (t₁ / (N : ℝ))) := continuous_finsetSum _ fun a _ => (uN_heatKernel_smooth_derivs hN hA₁ a).2.1
  have hcΔ₂ : Continuous (ΔK (t₂ / (N : ℝ))) := continuous_finsetSum _ fun a _ => (uN_heatKernel_smooth_derivs hN hA₂ a).2.1
  have hcΔ₃ : Continuous (ΔK (t₃ / (N : ℝ))) := continuous_finsetSum _ fun a _ => (uN_heatKernel_smooth_derivs hN hA₃ a).2.1
  let Ftr (U : Fin (4 + m) → CompactU N) : ℂ := ((wordEval U w₁).1 * (wordEval U w₂).1).trace
  let Fsp (U : Fin (4 + m) → CompactU N) : ℂ := (wordEval U w₁).1.trace * (wordEval U w₂).1.trace
  have hFtr_eq (U : Fin (4 + m) → CompactU N) : uNMultiWord N (singleWordConfig (w₁ ++ w₂)) U = (1 / (N : ℂ)) * Ftr U := by
    rw [uNMultiWord_singleWordConfig hN, uNWordTrace, wordEval_append]; rfl
  have hFsp_eq (U : Fin (4 + m) → CompactU N) : uNMultiWord N (pairWordConfig w₁ w₂) U = (1 / (N : ℂ) ^ 2) * Fsp U := by
    unfold uNMultiWord pairWordConfig; dsimp only
    rw [list_prod_consNonempty (uNWordTrace_nil hN U), list_prod_consNonempty (uNWordTrace_nil hN U)]
    simp only [List.map_nil, List.prod_nil, mul_one, uNWordTrace, Fsp]; ring
  have hcFtr : Continuous Ftr := by
    have heq : Ftr = fun U => (N : ℂ) * uNWordTrace N (w₁ ++ w₂) U := funext fun U => by
      unfold uNWordTrace; rw [wordEval_append]
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      change ((wordEval U w₁).1 * (wordEval U w₂).1).trace =
        (N : ℂ) * ((1 / (N : ℂ)) * ((wordEval U w₁).1 * (wordEval U w₂).1).trace)
      field_simp [hN0]
    rw [heq]; exact continuous_const.mul (continuous_uNWordTrace _)
  have hcFsp : Continuous Fsp := by
    have heq : Fsp = fun U => (N : ℂ) ^ 2 * (uNWordTrace N w₁ U * uNWordTrace N w₂ U) := funext fun U => by
      unfold uNWordTrace Fsp
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hN0]
    rw [heq]; exact continuous_const.mul ((continuous_uNWordTrace _).mul (continuous_uNWordTrace _))
  -- Rewrite the 4 coordinate derivatives and split expectation into product-measure form
  have hd_term (j : Fin 4) :
      deriv (fun a => uNMultiWordExpect N (singleWordConfig (w₁ ++ w₂)) (Function.update t (Fin.castAdd m j) a))
        (t (Fin.castAdd m j)) =
      (1 / (N : ℂ) ^ 2) * ∫ U : Fin (4 + m) → CompactU N,
        ((match j with
        | ⟨0, _⟩ => ΔK (t₀ / (N : ℝ)) (U 0) * K (t₁ / (N : ℝ)) (U 1) * K (t₂ / (N : ℝ)) (U 2) * K (t₃ / (N : ℝ)) (U 3)
        | ⟨1, _⟩ => K (t₀ / (N : ℝ)) (U 0) * ΔK (t₁ / (N : ℝ)) (U 1) * K (t₂ / (N : ℝ)) (U 2) * K (t₃ / (N : ℝ)) (U 3)
        | ⟨2, _⟩ => K (t₀ / (N : ℝ)) (U 0) * K (t₁ / (N : ℝ)) (U 1) * ΔK (t₂ / (N : ℝ)) (U 2) * K (t₃ / (N : ℝ)) (U 3)
        | ⟨3, _⟩ => K (t₀ / (N : ℝ)) (U 0) * K (t₁ / (N : ℝ)) (U 1) * K (t₂ / (N : ℝ)) (U 2) * ΔK (t₃ / (N : ℝ)) (U 3)) *
          ∏ k : Fin m, K (s k / (N : ℝ)) (U (Fin.natAdd 4 k))) * Ftr U ∂(uNProductMeasure N (4 + m)) := by
    rw [deriv_uNMultiWordExpect_eq_laplacian hN (singleWordConfig (w₁ ++ w₂)) ht_pos (Fin.castAdd m j)]
    have hrew : (fun U : Fin (4 + m) → CompactU N =>
          (∏ i ∈ Finset.univ.erase (Fin.castAdd m j), K (t i / (N : ℝ)) (U i)) *
            ΔK (t (Fin.castAdd m j) / (N : ℝ)) (U (Fin.castAdd m j)) * uNMultiWord N (singleWordConfig (w₁ ++ w₂)) U) =
        fun U => (1 / (N : ℂ)) * (((match j with
        | ⟨0, _⟩ => ΔK (t₀ / (N : ℝ)) (U 0) * K (t₁ / (N : ℝ)) (U 1) * K (t₂ / (N : ℝ)) (U 2) * K (t₃ / (N : ℝ)) (U 3)
        | ⟨1, _⟩ => K (t₀ / (N : ℝ)) (U 0) * ΔK (t₁ / (N : ℝ)) (U 1) * K (t₂ / (N : ℝ)) (U 2) * K (t₃ / (N : ℝ)) (U 3)
        | ⟨2, _⟩ => K (t₀ / (N : ℝ)) (U 0) * K (t₁ / (N : ℝ)) (U 1) * ΔK (t₂ / (N : ℝ)) (U 2) * K (t₃ / (N : ℝ)) (U 3)
        | ⟨3, _⟩ => K (t₀ / (N : ℝ)) (U 0) * K (t₁ / (N : ℝ)) (U 1) * K (t₂ / (N : ℝ)) (U 2) * ΔK (t₃ / (N : ℝ)) (U 3)) *
          ∏ k : Fin m, K (s k / (N : ℝ)) (U (Fin.natAdd 4 k))) * Ftr U) := funext fun U => by
      have her := prod_fin_four_add_erase (fun c => K (t c / (N : ℝ)) (U c)) j
        (ΔK (t (Fin.castAdd m j) / (N : ℝ)) (U (Fin.castAdd m j)))
      rw [her, hFtr_eq U]
      simp_rw [hts, ht0, ht1, ht2, ht3]
      fin_cases j
      · rw [show Fin.castAdd m ⟨0, by omega⟩ = (0 : Fin (4 + m)) from fin_castAdd_zero m, ht0]; ring
      · rw [show Fin.castAdd m ⟨1, by omega⟩ = (1 : Fin (4 + m)) from fin_castAdd_one m, ht1]; ring
      · rw [show Fin.castAdd m ⟨2, by omega⟩ = (2 : Fin (4 + m)) from fin_castAdd_two m, ht2]; ring
      · rw [show Fin.castAdd m ⟨3, by omega⟩ = (3 : Fin (4 + m)) from fin_castAdd_three m, ht3]; ring
    rw [hrew, integral_const_mul]; ring
  have hd0 := hd_term 0; rw [fin_castAdd_zero, ht0] at hd0
  have hd1 := hd_term 1; rw [fin_castAdd_one, ht1] at hd1
  have hd2 := hd_term 2; rw [fin_castAdd_two, ht2] at hd2
  have hd3 := hd_term 3; rw [fin_castAdd_three, ht3] at hd3
  have hrhs_eq : uNMultiWordExpect N (pairWordConfig w₁ w₂) t =
      (1 / (N : ℂ) ^ 2) * ∫ U : Fin (4 + m) → CompactU N,
        (K (t₀ / (N : ℝ)) (U 0) * K (t₁ / (N : ℝ)) (U 1) * K (t₂ / (N : ℝ)) (U 2) * K (t₃ / (N : ℝ)) (U 3) *
          ∏ k : Fin m, K (s k / (N : ℝ)) (U (Fin.natAdd 4 k))) * Fsp U ∂(uNProductMeasure N (4 + m)) := by
    simp only [uNMultiWordExpect, if_pos ht_pos]
    have hrew : (fun U : Fin (4 + m) → CompactU N =>
          (∏ c : Fin (4 + m), K (t c / (N : ℝ)) (U c)) * uNMultiWord N (pairWordConfig w₁ w₂) U) =
        fun U => (1 / (N : ℂ) ^ 2) * ((K (t₀ / (N : ℝ)) (U 0) * K (t₁ / (N : ℝ)) (U 1) *
          K (t₂ / (N : ℝ)) (U 2) * K (t₃ / (N : ℝ)) (U 3) *
          ∏ k : Fin m, K (s k / (N : ℝ)) (U (Fin.natAdd 4 k))) * Fsp U) := funext fun U => by
      have hsp := prod_fin_four_add_split (fun c => K (t c / (N : ℝ)) (U c))
      rw [hsp, hFsp_eq U]
      simp_rw [hts, ht0, ht1, ht2, ht3]; ring
    rw [hrew, integral_const_mul]
  rw [hd0, hd1, hd2, hd3, hrhs_eq]
  rw [← uN_crossing_eval_eq hN base hs _ _ _ _ hcΔ₀ hcK₁ hcK₂ hcK₃ Ftr hcFtr,
      ← uN_crossing_eval_eq hN base hs _ _ _ _ hcK₀ hcΔ₁ hcK₂ hcK₃ Ftr hcFtr,
      ← uN_crossing_eval_eq hN base hs _ _ _ _ hcK₀ hcK₁ hcΔ₂ hcK₃ Ftr hcFtr,
      ← uN_crossing_eval_eq hN base hs _ _ _ _ hcK₀ hcK₁ hcK₂ hcΔ₃ Ftr hcFtr,
      ← uN_crossing_eval_eq hN base hs _ _ _ _ hcK₀ hcK₁ hcK₂ hcK₃ Fsp hcFsp]
  rw [← mul_sub, ← mul_add, ← mul_sub]; congr 1
  -- Combine the 4 outer integrals over `q = (arc, extFace)` and apply `uN_crossing_leibniz_fierz` pointwise
  let μ := uNHaarMeasure N
  let μE : Measure (EdgeConfig (CompactU N)) := μ.prod (μ.prod (μ.prod μ))
  let μQ : Measure ((Fin 4 → CompactU N) × (Fin m → CompactU N)) :=
    (uNProductMeasure N 4).prod (uNProductMeasure N m)
  have hint_q (J₀ J₁ J₂ J₃ : CompactU N → ℂ) (hJ₀ : Continuous J₀) (hJ₁ : Continuous J₁)
      (hJ₂ : Continuous J₂) (hJ₃ : Continuous J₃) :
      Integrable (fun q : (Fin 4 → CompactU N) × (Fin m → CompactU N) =>
        (∏ k : Fin m, K (s k / (N : ℝ)) (q.2 k)) *
          ∫ e : EdgeConfig (CompactU N),
            (J₀ (e.1 * q.1 0 * e.2.1⁻¹) * J₁ (e.2.1 * q.1 1 * e.2.2.1⁻¹) *
             J₂ (e.2.2.1 * q.1 2 * e.2.2.2⁻¹) * J₃ (e.2.2.2 * q.1 3 * e.1⁻¹)) *
            Ftr (Fin.append (fun i : Fin 4 => edgeAt e i * q.1 i * (edgeAt e (fin4Next i))⁻¹)
              (fun k : Fin m => edgeAt e (base k) * q.2 k * (edgeAt e (base k))⁻¹)) ∂μE) μQ := by
    have hc_joint : Continuous fun p : ((Fin 4 → CompactU N) × (Fin m → CompactU N)) × EdgeConfig (CompactU N) =>
        (∏ k : Fin m, K (s k / (N : ℝ)) (p.1.2 k)) *
          ((J₀ (p.2.1 * p.1.1 0 * p.2.2.1⁻¹) * J₁ (p.2.2.1 * p.1.1 1 * p.2.2.2.1⁻¹) *
            J₂ (p.2.2.2.1 * p.1.1 2 * p.2.2.2.2⁻¹) * J₃ (p.2.2.2.2 * p.1.1 3 * p.2.1⁻¹)) *
            Ftr (Fin.append (fun i : Fin 4 => edgeAt p.2 i * p.1.1 i * (edgeAt p.2 (fin4Next i))⁻¹)
              (fun k : Fin m => edgeAt p.2 (base k) * p.1.2 k * (edgeAt p.2 (base k))⁻¹))) :=
      ((continuous_finsetProd _ fun k _ => (continuous_uNHeatKernel hN (div_pos (hs k) hNpos)).comp
          ((continuous_apply k).comp (continuous_snd.comp continuous_fst)))).mul
        (((((hJ₀.comp (((continuous_edgeAt 0).comp continuous_snd).mul ((continuous_apply 0).comp (continuous_fst.comp continuous_fst)) |>.mul ((continuous_edgeAt 1).comp continuous_snd).inv)).mul
           (hJ₁.comp (((continuous_edgeAt 1).comp continuous_snd).mul ((continuous_apply 1).comp (continuous_fst.comp continuous_fst)) |>.mul ((continuous_edgeAt 2).comp continuous_snd).inv))).mul
           (hJ₂.comp (((continuous_edgeAt 2).comp continuous_snd).mul ((continuous_apply 2).comp (continuous_fst.comp continuous_fst)) |>.mul ((continuous_edgeAt 3).comp continuous_snd).inv))).mul
           (hJ₃.comp (((continuous_edgeAt 3).comp continuous_snd).mul ((continuous_apply 3).comp (continuous_fst.comp continuous_fst)) |>.mul ((continuous_edgeAt 0).comp continuous_snd).inv))).mul
          (hcFtr.comp (continuous_fin_append_uN.comp ((continuous_pi fun i => (((continuous_edgeAt i).comp continuous_snd).mul
              ((continuous_apply i).comp (continuous_fst.comp continuous_fst))).mul (((continuous_edgeAt (fin4Next i)).comp continuous_snd).inv)).prodMk
            (continuous_pi fun k => (((continuous_edgeAt (base k)).comp continuous_snd).mul
              ((continuous_apply k).comp (continuous_snd.comp continuous_fst))).mul (((continuous_edgeAt (base k)).comp continuous_snd).inv))))))
    have hi := (hc_joint.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      (μ := μQ.prod μE)).integral_prod_left
    exact hi.congr (Filter.Eventually.of_forall fun q => by simp [integral_const_mul])
  have hi0 := hint_q _ _ _ _ hcΔ₀ hcK₁ hcK₂ hcK₃
  have hi1 := hint_q _ _ _ _ hcK₀ hcΔ₁ hcK₂ hcK₃
  have hi2 := hint_q _ _ _ _ hcK₀ hcK₁ hcΔ₂ hcK₃
  have hi3 := hint_q _ _ _ _ hcK₀ hcK₁ hcK₂ hcΔ₃
  have halt4 : ∀ {α : Type} [MeasurableSpace α] {ν : Measure α} {f₀ f₁ f₂ f₃ : α → ℂ},
      Integrable f₀ ν → Integrable f₁ ν → Integrable f₂ ν → Integrable f₃ ν →
      (∫ x, f₀ x ∂ν) - (∫ x, f₁ x ∂ν) + (∫ x, f₂ x ∂ν) - (∫ x, f₃ x ∂ν) =
        ∫ x, (f₀ x - f₁ x + f₂ x - f₃ x) ∂ν := fun {α _ ν f₀ f₁ f₂ f₃} h0 h1 h2 h3 => by
    have h01 : Integrable (fun x => f₀ x - f₁ x) ν := h0.sub h1
    have h012 : Integrable (fun x => f₀ x - f₁ x + f₂ x) ν := h01.add h2
    rw [← integral_sub h0 h1, ← integral_add h01 h2, ← integral_sub h012 h3]
  refine (halt4 hi0 hi1 hi2 hi3).trans ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  dsimp only
  rw [← mul_sub, ← mul_add, ← mul_sub]; congr 1
  -- Apply `uN_crossing_leibniz_fierz` with `b₁ = evalExtPath q.1 q.2 p₁`, `b₂ = evalExtPath q.1 q.2 p₂`
  let b₁ : CompactU N := evalExtPath q.1 q.2 p₁
  let b₂ : CompactU N := evalExtPath q.1 q.2 p₂
  have hF_eval (e : EdgeConfig (CompactU N)) :
      let Uq := Fin.append (fun i : Fin 4 => edgeAt e i * q.1 i * (edgeAt e (fin4Next i))⁻¹)
        (fun k : Fin m => edgeAt e (base k) * q.2 k * (edgeAt e (base k))⁻¹)
      wordEval Uq w₁ = e.2.2.1 * b₁ * e.2.1⁻¹ ∧ wordEval Uq w₂ = e.2.2.2 * b₂ * e.1⁻¹ := by
    dsimp only
    have hq1 : (fun i : Fin 4 => (edgeAt e i)⁻¹ * (edgeAt e i * q.1 i * (edgeAt e (fin4Next i))⁻¹) * edgeAt e (fin4Next i)) = q.1 :=
      funext fun i => by group
    have hq2 : (fun k : Fin m => (edgeAt e (base k))⁻¹ * (edgeAt e (base k) * q.2 k * (edgeAt e (base k))⁻¹) * edgeAt e (base k)) = q.2 :=
      funext fun k => by group
    have h1 := evalExtPath_eq_wordEval base (edgeAt e)
      (fun i => edgeAt e i * q.1 i * (edgeAt e (fin4Next i))⁻¹)
      (fun k => edgeAt e (base k) * q.2 k * (edgeAt e (base k))⁻¹) p₁ hp₁
    have h2 := evalExtPath_eq_wordEval base (edgeAt e)
      (fun i => edgeAt e i * q.1 i * (edgeAt e (fin4Next i))⁻¹)
      (fun k => edgeAt e (base k) * q.2 k * (edgeAt e (base k))⁻¹) p₂ hp₂
    rw [hq1, hq2] at h1 h2
    exact ⟨h1.symm, h2.symm⟩
  have hleib := uN_crossing_leibniz_fierz (K (t₀ / (N : ℝ))) (K (t₁ / (N : ℝ))) (K (t₂ / (N : ℝ))) (K (t₃ / (N : ℝ)))
    hcK₀ hcK₁ hcK₂ hcK₃
    (uNHeatKernel_conj hN (t₀ / (N : ℝ))) (uNHeatKernel_conj hN (t₁ / (N : ℝ)))
    (uNHeatKernel_conj hN (t₂ / (N : ℝ))) (uNHeatKernel_conj hN (t₃ / (N : ℝ)))
    (fun a => (uN_heatKernel_smooth_derivs hN hA₀ a).1) (fun a => (uN_heatKernel_smooth_derivs hN hA₁ a).1)
    (fun a => (uN_heatKernel_smooth_derivs hN hA₂ a).1) (fun a => (uN_heatKernel_smooth_derivs hN hA₃ a).1)
    (fun a => (uN_heatKernel_smooth_derivs hN hA₀ a).2.1) (fun a => (uN_heatKernel_smooth_derivs hN hA₁ a).2.1)
    (fun a => (uN_heatKernel_smooth_derivs hN hA₂ a).2.1) (fun a => (uN_heatKernel_smooth_derivs hN hA₃ a).2.1)
    (fun a => (uN_heatKernel_smooth_derivs hN hA₀ a).2.2.1) (fun a => (uN_heatKernel_smooth_derivs hN hA₁ a).2.2.1)
    (fun a => (uN_heatKernel_smooth_derivs hN hA₂ a).2.2.1) (fun a => (uN_heatKernel_smooth_derivs hN hA₃ a).2.2.1)
    (fun a => (uN_heatKernel_smooth_derivs hN hA₀ a).2.2.2) (fun a => (uN_heatKernel_smooth_derivs hN hA₁ a).2.2.2)
    (fun a => (uN_heatKernel_smooth_derivs hN hA₂ a).2.2.2) (fun a => (uN_heatKernel_smooth_derivs hN hA₃ a).2.2.2)
    (q.1 0) (q.1 1) (q.1 2) (q.1 3) b₁ b₂
  have hint_e (J₀ J₁ J₂ J₃ : CompactU N → ℂ) (hJ₀ : Continuous J₀) (hJ₁ : Continuous J₁)
      (hJ₂ : Continuous J₂) (hJ₃ : Continuous J₃) :
      Integrable (fun e : EdgeConfig (CompactU N) =>
        (J₀ (e.1 * q.1 0 * e.2.1⁻¹) * J₁ (e.2.1 * q.1 1 * e.2.2.1⁻¹) *
         J₂ (e.2.2.1 * q.1 2 * e.2.2.2⁻¹) * J₃ (e.2.2.2 * q.1 3 * e.1⁻¹)) *
        ((e.2.2.1 * b₁ * e.2.1⁻¹).1 * (e.2.2.2 * b₂ * e.1⁻¹).1).trace) μE := by
    have hval : Continuous fun X : CompactU N => X.1 := continuous_subtype_val
    have hcM : Continuous fun e : EdgeConfig (CompactU N) =>
        (e.2.2.1 * b₁ * e.2.1⁻¹).1 * (e.2.2.2 * b₂ * e.1⁻¹).1 :=
      (hval.comp (((continuous_edgeAt 2).mul continuous_const).mul (continuous_edgeAt 1).inv)).mul
        (hval.comp (((continuous_edgeAt 3).mul continuous_const).mul (continuous_edgeAt 0).inv))
    have hcTr : Continuous fun e : EdgeConfig (CompactU N) =>
        ((e.2.2.1 * b₁ * e.2.1⁻¹).1 * (e.2.2.2 * b₂ * e.1⁻¹).1).trace :=
      continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp hcM)
    exact ((((hJ₀.comp (((continuous_edgeAt 0).mul continuous_const).mul (continuous_edgeAt 1).inv)).mul
      (hJ₁.comp (((continuous_edgeAt 1).mul continuous_const).mul (continuous_edgeAt 2).inv))).mul
      (hJ₂.comp (((continuous_edgeAt 2).mul continuous_const).mul (continuous_edgeAt 3).inv))).mul
      (hJ₃.comp (((continuous_edgeAt 3).mul continuous_const).mul (continuous_edgeAt 0).inv))).mul hcTr
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfe0 := hint_e _ _ _ _ hcΔ₀ hcK₁ hcK₂ hcK₃
  have hfe1 := hint_e _ _ _ _ hcK₀ hcΔ₁ hcK₂ hcK₃
  have hfe2 := hint_e _ _ _ _ hcK₀ hcK₁ hcΔ₂ hcK₃
  have hfe3 := hint_e _ _ _ _ hcK₀ hcK₁ hcK₂ hcΔ₃
  have hrew_tr (J₀ J₁ J₂ J₃ : CompactU N → ℂ) :
      ∫ e : EdgeConfig (CompactU N),
        (J₀ (e.1 * q.1 0 * e.2.1⁻¹) * J₁ (e.2.1 * q.1 1 * e.2.2.1⁻¹) *
         J₂ (e.2.2.1 * q.1 2 * e.2.2.2⁻¹) * J₃ (e.2.2.2 * q.1 3 * e.1⁻¹)) *
        Ftr (Fin.append (fun i : Fin 4 => edgeAt e i * q.1 i * (edgeAt e (fin4Next i))⁻¹)
          (fun k : Fin m => edgeAt e (base k) * q.2 k * (edgeAt e (base k))⁻¹)) ∂μE =
      ∫ e : EdgeConfig (CompactU N),
        (J₀ (e.1 * q.1 0 * e.2.1⁻¹) * J₁ (e.2.1 * q.1 1 * e.2.2.1⁻¹) *
         J₂ (e.2.2.1 * q.1 2 * e.2.2.2⁻¹) * J₃ (e.2.2.2 * q.1 3 * e.1⁻¹)) *
        ((e.2.2.1 * b₁ * e.2.1⁻¹).1 * (e.2.2.2 * b₂ * e.1⁻¹).1).trace ∂μE :=
    integral_congr_ae (Filter.Eventually.of_forall fun e => by
      dsimp only [Ftr]; rw [(hF_eval e).1, (hF_eval e).2])
  have hrew_sp :
      ∫ e : EdgeConfig (CompactU N),
        (K (t₀ / (N : ℝ)) (e.1 * q.1 0 * e.2.1⁻¹) * K (t₁ / (N : ℝ)) (e.2.1 * q.1 1 * e.2.2.1⁻¹) *
         K (t₂ / (N : ℝ)) (e.2.2.1 * q.1 2 * e.2.2.2⁻¹) * K (t₃ / (N : ℝ)) (e.2.2.2 * q.1 3 * e.1⁻¹)) *
        Fsp (Fin.append (fun i : Fin 4 => edgeAt e i * q.1 i * (edgeAt e (fin4Next i))⁻¹)
          (fun k : Fin m => edgeAt e (base k) * q.2 k * (edgeAt e (base k))⁻¹)) ∂μE =
      ∫ e : EdgeConfig (CompactU N),
        (K (t₀ / (N : ℝ)) (e.1 * q.1 0 * e.2.1⁻¹) * K (t₁ / (N : ℝ)) (e.2.1 * q.1 1 * e.2.2.1⁻¹) *
         K (t₂ / (N : ℝ)) (e.2.2.1 * q.1 2 * e.2.2.2⁻¹) * K (t₃ / (N : ℝ)) (e.2.2.2 * q.1 3 * e.1⁻¹)) *
        ((e.2.2.1 * b₁ * e.2.1⁻¹).1.trace * (e.2.2.2 * b₂ * e.1⁻¹).1.trace) ∂μE :=
    integral_congr_ae (Filter.Eventually.of_forall fun e => by
      dsimp only [Fsp]; rw [(hF_eval e).1, (hF_eval e).2])
  rw [hrew_tr, hrew_tr, hrew_tr, hrew_tr, hrew_sp]
  refine (halt4 hfe0 hfe1 hfe2 hfe3).trans ?_
  refine (integral_congr_ae (Filter.Eventually.of_forall fun e => by ring)).trans hleib

/-- **Exact Planar Master-Field Makeenko–Migdal Crossing Equation (Zero `1 / N²` Term):**
for EVERY simple 4-face crossing with `m` external faces, arbitrary valid external paths `p₁`
(`v₂ → v₁`) and `p₂` (`v₃ → v₀`), and positive face areas `t = Fin.append ![t₀, t₁, t₂, t₃] s`,
`(∂_{t₀} - ∂_{t₁} + ∂_{t₂} - ∂_{t₃}) Φ(w₁ ++ w₂; t) = Φ(w₁; t) * Φ(w₂; t)`. -/
theorem makeenko_migdal_levy_master_crossing {m : ℕ} (base : Fin m → Fin 4)
    (p₁ p₂ : List (ExtStep m)) (hp₁ : IsExtPath base 2 1 p₁) (hp₂ : IsExtPath base 3 0 p₂)
    {t₀ t₁ t₂ t₃ : ℝ} (ht₀ : 0 < t₀) (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (ht₃ : 0 < t₃)
    {s : Fin m → ℝ} (hs : ∀ k : Fin m, 0 < s k) :
    let w₁ := extPathToWord p₁
    let w₂ := extPathToWord p₂
    let t : Fin (4 + m) → ℝ := Fin.append ![t₀, t₁, t₂, t₃] s
    deriv (fun a => levyMasterField (w₁ ++ w₂) (Function.update t 0 a)) t₀ -
    deriv (fun a => levyMasterField (w₁ ++ w₂) (Function.update t 1 a)) t₁ +
    deriv (fun a => levyMasterField (w₁ ++ w₂) (Function.update t 2 a)) t₂ -
    deriv (fun a => levyMasterField (w₁ ++ w₂) (Function.update t 3 a)) t₃ =
      levyMasterField w₁ t * levyMasterField w₂ t := by
  intro w₁ w₂ t
  have ht_pos : ∀ c : Fin (4 + m), 0 < t c := fun c =>
    Fin.addCases (fun i => by fin_cases i <;> simpa [t, Fin.append_left] using (by assumption))
      (fun k => by simpa [t, Fin.append_right] using hs k) c
  have ht0 : t 0 = t₀ := fin_append_zero t₀ t₁ t₂ t₃ s
  have ht1 : t 1 = t₁ := fin_append_one t₀ t₁ t₂ t₃ s
  have ht2 : t 2 = t₂ := fin_append_two t₀ t₁ t₂ t₃ s
  have ht3 : t 3 = t₃ := fin_append_three t₀ t₁ t₂ t₃ s
  let B : ℝ := (∑ c : Fin (4 + m), t c) + 1
  have hB : 0 < B := by have : 0 ≤ ∑ c : Fin (4 + m), t c := Finset.sum_nonneg fun c _ => (ht_pos c).le; linarith
  have htB : ∀ c : Fin (4 + m), 0 < t c ∧ t c ≤ B := fun c =>
    ⟨ht_pos c, (Finset.single_le_sum (fun i _ => (ht_pos i).le) (Finset.mem_univ c)).trans (by dsimp only [B]; linarith)⟩
  obtain ⟨C, hC0, hC⟩ := uNMultiWordExpect_levy_rate_box (4 + m) (w₁ ++ w₂).length hB
  let BY : ℝ := (levyBound (w₁ ++ w₂).length B) ^ (w₁ ++ w₂).length
  have hBY : 0 ≤ BY := pow_nonneg (le_trans zero_le_one (one_le_levyBound _ hB.le)) _
  -- Each finite-`N` partial derivative converges to the corresponding master-field partial derivative
  have hd_lim (c : Fin (4 + m)) :
      Tendsto (fun N : ℕ => deriv (fun a => uNMultiWordExpect N (singleWordConfig (w₁ ++ w₂)) (Function.update t c a)) (t c))
        atTop (nhds (deriv (fun a => (levyMasterField (w₁ ++ w₂) (Function.update t c a) : ℂ)) (t c))) := by
    have hd_levy := (hasDerivAt_levyMasterField_coord (w₁ ++ w₂) ht_pos c).deriv
    rw [hd_levy]
    refine tendsto_of_inv_sq_rate (C := (((w₁ ++ w₂).length : ℝ) ^ 2 + ((w₁ ++ w₂).length : ℝ)) * (2 * C + BY))
      (by positivity) (N₀ := 1) fun N hN => ?_
    have hNsq : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hN)
    rw [(hasDerivAt_uNMultiWordExpect_coord hN (singleWordConfig (w₁ ++ w₂)) ht_pos c).deriv]
    have hsub : planarSplitGen c (fun W' => uNMultiWordExpect N W' t) (singleWordConfig (w₁ ++ w₂)) +
        (1 / (N : ℂ) ^ 2) * nonPlanarMergeOp c (fun W' => uNMultiWordExpect N W' t) (singleWordConfig (w₁ ++ w₂)) -
        planarSplitGen c (fun W' => levyMultiWord W' t) (singleWordConfig (w₁ ++ w₂)) =
        planarSplitGen c (fun W' => uNMultiWordExpect N W' t - levyMultiWord W' t) (singleWordConfig (w₁ ++ w₂)) +
        (1 / (N : ℂ) ^ 2) * nonPlanarMergeOp c (fun W' => uNMultiWordExpect N W' t) (singleWordConfig (w₁ ++ w₂)) := by
      rw [planarSplitGen_sub]; ring
    rw [hsub]
    have h1 := norm_planarSplitGen_le c (fun W' => uNMultiWordExpect N W' t - levyMultiWord W' t)
      (singleWordConfig (w₁ ++ w₂)) (by positivity) fun W' => hC htB hN W'
    have hbd (W' : WordConfig (4 + m) (w₁ ++ w₂).length) : ‖uNMultiWordExpect N W' t‖ ≤ C + BY := by
      have h1' := hC htB hN W'
      have hf : ‖levyMultiWord W' t‖ ≤ BY := by
        have h := norm_levyMultiWord_le W' hB.le (fun i => ⟨(htB i).1.le, (htB i).2⟩) zero_le_one le_rfl
        rwa [one_smul] at h
      have htri : ‖uNMultiWordExpect N W' t‖ - ‖levyMultiWord W' t‖ ≤ ‖uNMultiWordExpect N W' t - levyMultiWord W' t‖ :=
        norm_sub_norm_le _ _
      linarith [div_le_self hC0 hNsq]
    have h2 : ‖(1 / (N : ℂ) ^ 2) * nonPlanarMergeOp c (fun W' => uNMultiWordExpect N W' t) (singleWordConfig (w₁ ++ w₂))‖ ≤
        (((w₁ ++ w₂).length : ℝ) ^ 2 + ((w₁ ++ w₂).length : ℝ)) * (C + BY) / (N : ℝ) ^ 2 := by
      rw [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, one_div_mul_eq_div]
      refine div_le_div_of_nonneg_right ((norm_nonPlanarMergeOp_le c _ _ (by positivity) hbd).trans ?_) (by positivity)
      have hD : ((w₁ ++ w₂).length : ℝ) ^ 2 / 2 ≤ ((w₁ ++ w₂).length : ℝ) ^ 2 + ((w₁ ++ w₂).length : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (w₁ ++ w₂).length]
      exact mul_le_mul_of_nonneg_right hD (by positivity)
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hlhs_lim : Tendsto (fun N : ℕ =>
        deriv (fun a => uNMultiWordExpect N (singleWordConfig (w₁ ++ w₂)) (Function.update t 0 a)) t₀ -
        deriv (fun a => uNMultiWordExpect N (singleWordConfig (w₁ ++ w₂)) (Function.update t 1 a)) t₁ +
        deriv (fun a => uNMultiWordExpect N (singleWordConfig (w₁ ++ w₂)) (Function.update t 2 a)) t₂ -
        deriv (fun a => uNMultiWordExpect N (singleWordConfig (w₁ ++ w₂)) (Function.update t 3 a)) t₃)
      atTop (nhds (
        deriv (fun a => (levyMasterField (w₁ ++ w₂) (Function.update t 0 a) : ℂ)) t₀ -
        deriv (fun a => (levyMasterField (w₁ ++ w₂) (Function.update t 1 a) : ℂ)) t₁ +
        deriv (fun a => (levyMasterField (w₁ ++ w₂) (Function.update t 2 a) : ℂ)) t₂ -
        deriv (fun a => (levyMasterField (w₁ ++ w₂) (Function.update t 3 a) : ℂ)) t₃)) := by
    have h0 := hd_lim 0; rw [ht0] at h0
    have h1 := hd_lim 1; rw [ht1] at h1
    have h2 := hd_lim 2; rw [ht2] at h2
    have h3 := hd_lim 3; rw [ht3] at h3
    exact ((h0.sub h1).add h2).sub h3
  have hrhs_lim : Tendsto (fun N : ℕ => uNMultiWordExpect N (pairWordConfig w₁ w₂) t)
      atTop (nhds ((levyMasterField w₁ t : ℂ) * (levyMasterField w₂ t : ℂ))) := by
    obtain ⟨Cp, hCp0, hCp⟩ := uNMultiWordExpect_levy_rate_box (4 + m) (w₁.length + w₂.length) hB
    rw [← levyMultiWord_pairWordConfig w₁ w₂ t]
    exact tendsto_of_inv_sq_rate hCp0 (N₀ := 1) fun N hN => hCp htB hN (pairWordConfig w₁ w₂)
  have hcomplex :
      deriv (fun a => (levyMasterField (w₁ ++ w₂) (Function.update t 0 a) : ℂ)) t₀ -
      deriv (fun a => (levyMasterField (w₁ ++ w₂) (Function.update t 1 a) : ℂ)) t₁ +
      deriv (fun a => (levyMasterField (w₁ ++ w₂) (Function.update t 2 a) : ℂ)) t₂ -
      deriv (fun a => (levyMasterField (w₁ ++ w₂) (Function.update t 3 a) : ℂ)) t₃ =
        (levyMasterField w₁ t : ℂ) * (levyMasterField w₂ t : ℂ) :=
    tendsto_nhds_unique hlhs_lim (hrhs_lim.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN =>
      (makeenko_migdal_uN_planar_crossing hN base p₁ p₂ hp₁ hp₂ ht₀ ht₁ ht₂ ht₃ hs).symm⟩))
  have hreal_deriv (c : Fin (4 + m)) :
      deriv (fun a => (levyMasterField (w₁ ++ w₂) (Function.update t c a) : ℂ)) (t c) =
        Complex.ofReal (deriv (fun a => levyMasterField (w₁ ++ w₂) (Function.update t c a)) (t c)) := by
    have hd := hasDerivAt_levyMasterField_coord (w₁ ++ w₂) ht_pos c
    have hd_re : HasDerivAt (fun a => levyMasterField (w₁ ++ w₂) (Function.update t c a))
        (planarSplitGen c (fun W' => levyMultiWord W' t) (singleWordConfig (w₁ ++ w₂))).re (t c) := by
      have h1 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (t c) hd
      simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using h1
    have hcomp : HasDerivAt (fun a => (levyMasterField (w₁ ++ w₂) (Function.update t c a) : ℂ))
        (Complex.ofReal (planarSplitGen c (fun W' => levyMultiWord W' t) (singleWordConfig (w₁ ++ w₂))).re) (t c) :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (t c) hd_re
    rw [hcomp.deriv, hd_re.deriv]
  have hr0 := hreal_deriv 0; rw [ht0] at hr0
  have hr1 := hreal_deriv 1; rw [ht1] at hr1
  have hr2 := hreal_deriv 2; rw [ht2] at hr2
  have hr3 := hreal_deriv 3; rw [ht3] at hr3
  rw [hr0, hr1, hr2, hr3, ← Complex.ofReal_sub, ← Complex.ofReal_add, ← Complex.ofReal_sub, ← Complex.ofReal_mul] at hcomplex
  exact Complex.ofReal_injective hcomplex

end
end SymmetryPhysics.YangMills2D.LevyMasterField
