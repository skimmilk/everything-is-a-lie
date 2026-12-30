/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.SchwartzKernel.WightmanNPointDist
import SymmetryPhysics.Spacetime.Wightman.UnconditionalNPointWightmanDiffDist

/-!
# Difference-Coordinate Change of Variables and Translation-Invariant Distribution Factorization

Establishes the exact reduction of translation-invariant `(m + 1)`-variable tempered distributions
to `m`-variable difference distributions:

1. **Invertible Linear Change of Variables (`diffCoordEquiv`, `measurePreserving_diffCoordEquiv`):**
   `diffCoordEquiv m : (Fin (m + 1) → Momentum) ≃L[ℝ] Momentum × (Fin m → Momentum)` sending
   `(x₀, ..., x_m) ↦ (x₀, x₁ - x₀, ..., x_m - x_{m-1})` is measure-preserving.
2. **Product Lift and Fourier-Space Marginal Projection (`diffLift`, `diffLiftCLM`, `diffMarginal`):**
   `diffLift m F₀ G x = F₀ (x 0) * G (fun j => x j.succ - x j.castSucc)` and
   `diffMarginal m : SchwartzConfig (m + 1) →L[ℂ] SchwartzConfig m` satisfy
   `diffMarginal m (diffLift m F₀ G) = (∫ u, F₀ u) • G` and
   `diffMarginal m (prodSchwartz f) = diffConvSchwartz f`.
3. **Translation-Invariant Factorization (`translation_invariant_testFn4D`,
   `translation_invariant_factorization`):**
   Every translation-invariant `W : SchwartzConfig (m + 1) →L[ℂ] ℂ` factors uniquely through
   `W_diff : SchwartzConfig m →L[ℂ] ℂ`:
   `W (diffLift m F₀ G) = (∫ u, F₀ u) * W_diff G`, `W F = W_diff (diffMarginal m F)`, and
   `W (prodSchwartz f) = W_diff (diffConvSchwartz f)`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.SchwartzKernel

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology Complex

noncomputable section

/-! ### Section 1: Difference-Coordinate Equivalence and Measure Preservation -/

/-- Invertible linear change of coordinates
`diffCoordEquiv m : (Fin (m + 1) → Momentum) ≃L[ℝ] Momentum × (Fin m → Momentum)`,
mapping `(x₀, ..., x_m) ↦ (x₀, x₁ - x₀, ..., x_m - x_{m-1})`. -/
def diffCoordEquiv (m : ℕ) : (Fin (m + 1) → Momentum) ≃L[ℝ] Momentum × (Fin m → Momentum) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (x 0, fun j : Fin m => x j.succ - x j.castSucc)
      invFun := fun uξ k => uξ.1 + ∑ j : Fin m, if j.1 < k.1 then uξ.2 j else 0
      map_add' := fun x y => Prod.ext rfl (funext fun j => by dsimp only [Pi.add_apply, Prod.snd_add]; abel)
      map_smul' := fun r x => Prod.ext rfl (funext fun j => by simp [smul_sub])
      left_inv := fun x => by
        funext k
        rcases k with ⟨kv, hkv⟩
        induction kv with
        | zero => simp
        | succ kv ih =>
          have hsplit (j : Fin m) :
              (if j.1 < kv + 1 then x j.succ - x j.castSucc else 0) =
              (if j.1 < kv then x j.succ - x j.castSucc else 0) +
                if j = ⟨kv, by omega⟩ then x ⟨kv + 1, hkv⟩ - x ⟨kv, by omega⟩ else 0 := by
            by_cases hj : j = ⟨kv, by omega⟩
            · subst hj; simp
            · have hne : j.1 ≠ kv := fun h => hj (Fin.ext h)
              have hlt : j.1 < kv + 1 ↔ j.1 < kv := by omega
              simp [hj, hlt]
          dsimp only
          simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp only [Finset.mem_univ, if_true]
          dsimp only at ih
          rw [← add_assoc, ih (by omega)]; abel
      right_inv := fun ⟨u, ξ⟩ => by
        refine Prod.ext (by simp) (funext fun j => ?_)
        dsimp only
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        have hterm (i : Fin m) :
            (if i.1 < j.succ.1 then ξ i else 0) - (if i.1 < j.castSucc.1 then ξ i else 0) =
              if i = j then ξ i else 0 := by
          by_cases hi : i = j
          · subst hi; simp
          · have hne : i.1 ≠ j.1 := fun h => hi (Fin.ext h)
            have hlt : i.1 < j.1 + 1 ↔ i.1 < j.1 := by omega
            simp [hi, hlt]
        simp_rw [hterm, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, if_true] }

lemma measurePreserving_diffCoordEquiv :
    ∀ m : ℕ, MeasurePreserving (diffCoordEquiv m)
      (volume : Measure (Fin (m + 1) → Momentum))
      ((volume : Measure Momentum).prod (volume : Measure (Fin m → Momentum)))
  | 0 => by
    classical
    have hmeas : Measurable (diffCoordEquiv 0) := (diffCoordEquiv 0).continuous.measurable
    refine ⟨hmeas, ?_⟩
    symm; refine Measure.prod_eq fun s t hs ht => ?_
    rw [Measure.map_apply hmeas (hs.prod ht)]
    have hpre : diffCoordEquiv 0 ⁻¹' (s ×ˢ t) =
        if Fin.elim0 ∈ t then Set.univ.pi (fun _ : Fin 1 => s) else ∅ := by
      ext x
      by_cases h0 : Fin.elim0 ∈ t
      · simp [diffCoordEquiv, h0, Subsingleton.elim (fun j : Fin 0 => x j.succ - x j.castSucc) Fin.elim0]
      · simp [diffCoordEquiv, h0, Subsingleton.elim (fun j : Fin 0 => x j.succ - x j.castSucc) Fin.elim0]
    rw [hpre]
    by_cases h0 : Fin.elim0 ∈ t
    · rw [if_pos h0,
        show (volume : Measure (Fin 1 → Momentum)) = Measure.pi (fun _ : Fin 1 => volume) from volume_pi,
        Measure.pi_pi]
      have ht_eq : t = Set.univ := Set.eq_univ_of_forall fun y => by rwa [Subsingleton.elim y Fin.elim0]
      rw [ht_eq, show (volume : Measure (Fin 0 → Momentum)) Set.univ = 1 by
        rw [show (volume : Measure (Fin 0 → Momentum)) = Measure.pi (fun _ : Fin 0 => volume) from volume_pi,
          Measure.pi_univ]; simp]
      simp
    · rw [if_neg h0]
      have ht_eq : t = ∅ := Set.eq_empty_of_forall_notMem fun y hy => h0 (by rwa [Subsingleton.elim y Fin.elim0] at hy)
      rw [ht_eq]; simp
  | m + 1 => by
    classical
    have hmeas : Measurable (diffCoordEquiv (m + 1)) := (diffCoordEquiv (m + 1)).continuous.measurable
    refine ⟨hmeas, ?_⟩
    let splitLast : (Fin (m + 2) → Momentum) ≃ᵐ (Fin (m + 1) → Momentum) × Momentum :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => Momentum) (Fin.last (m + 1))).trans
        (MeasurableEquiv.prodComm)
    have hmp_split : MeasurePreserving splitLast
        (volume : Measure (Fin (m + 2) → Momentum))
        ((volume : Measure (Fin (m + 1) → Momentum)).prod (volume : Measure Momentum)) := by
      rw [volume_pi, volume_pi]
      exact (Measure.measurePreserving_swap).comp
        (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) => (volume : Measure Momentum)) (Fin.last (m + 1)))
    let shear : ((Fin (m + 1) → Momentum) × Momentum) ≃ᵐ ((Fin (m + 1) → Momentum) × Momentum) :=
      { toFun := fun p => (p.1, p.2 - p.1 (Fin.last m))
        invFun := fun p => (p.1, p.2 + p.1 (Fin.last m))
        left_inv := fun ⟨a, b⟩ => Prod.ext rfl (sub_add_cancel b _)
        right_inv := fun ⟨a, b⟩ => Prod.ext rfl (add_sub_cancel_right b _)
        measurable_toFun := measurable_fst.prodMk (measurable_snd.sub ((measurable_pi_apply _).comp measurable_fst))
        measurable_invFun := measurable_fst.prodMk (measurable_snd.add ((measurable_pi_apply _).comp measurable_fst)) }
    have hmp_shear : MeasurePreserving shear
        ((volume : Measure (Fin (m + 1) → Momentum)).prod (volume : Measure Momentum))
        ((volume : Measure (Fin (m + 1) → Momentum)).prod (volume : Measure Momentum)) := by
      refine ⟨shear.measurable, ?_⟩
      symm; refine Measure.prod_eq fun s t hs ht => ?_
      rw [Measure.map_apply shear.measurable (hs.prod ht), Measure.prod_apply (shear.measurable (hs.prod ht))]
      have hsec (a : Fin (m + 1) → Momentum) :
          volume (Prod.mk a ⁻¹' (shear ⁻¹' (s ×ˢ t))) = if a ∈ s then volume t else 0 := by
        by_cases ha : a ∈ s
        · rw [if_pos ha]
          have heq : Prod.mk a ⁻¹' (shear ⁻¹' (s ×ˢ t)) = (fun b => b + (-a (Fin.last m))) ⁻¹' t := by
            ext b; simp [shear, ha, sub_eq_add_neg]
          rw [heq]; exact measure_preimage_add_right volume (-a (Fin.last m)) t
        · rw [if_neg ha]
          have heq : Prod.mk a ⁻¹' (shear ⁻¹' (s ×ˢ t)) = ∅ := by ext b; simp [shear, ha]
          rw [heq, measure_empty]
      simp_rw [hsec]
      rw [show (fun a : Fin (m + 1) → Momentum => if a ∈ s then (volume : Measure Momentum) t else 0) =
          s.indicator (fun _ => volume t) from funext fun a => by simp [Set.indicator],
        lintegral_indicator_const hs, mul_comm]
    let combine : ((Momentum × (Fin m → Momentum)) × Momentum) ≃ᵐ (Momentum × (Fin (m + 1) → Momentum)) :=
      MeasurableEquiv.prodAssoc.trans
        ((MeasurableEquiv.refl Momentum).prodCongr
          ((MeasurableEquiv.prodComm).trans
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Momentum) (Fin.last m)).symm))
    have hmp_comb : MeasurePreserving combine
        (((volume : Measure Momentum).prod (volume : Measure (Fin m → Momentum))).prod (volume : Measure Momentum))
        ((volume : Measure Momentum).prod (volume : Measure (Fin (m + 1) → Momentum))) := by
      have hmp_pi : MeasurePreserving
          ((MeasurableEquiv.prodComm).trans
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Momentum) (Fin.last m)).symm)
          ((volume : Measure (Fin m → Momentum)).prod (volume : Measure Momentum))
          (volume : Measure (Fin (m + 1) → Momentum)) := by
        rw [volume_pi, volume_pi]
        exact (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure Momentum)) (Fin.last m)).symm.comp
          Measure.measurePreserving_swap
      exact ((MeasurePreserving.id _).prod hmp_pi).comp (measurePreserving_prodAssoc _ _ _)
    have hmp_mid : MeasurePreserving (Prod.map (diffCoordEquiv m) id)
        ((volume : Measure (Fin (m + 1) → Momentum)).prod (volume : Measure Momentum))
        (((volume : Measure Momentum).prod (volume : Measure (Fin m → Momentum))).prod (volume : Measure Momentum)) :=
      (measurePreserving_diffCoordEquiv m).prod (MeasurePreserving.id _)
    have hcomp_eq : (diffCoordEquiv (m + 1) : (Fin (m + 2) → Momentum) → Momentum × (Fin (m + 1) → Momentum)) =
        combine ∘ (Prod.map (diffCoordEquiv m) id) ∘ shear ∘ splitLast := by
      funext x
      refine Prod.ext ?_ (funext fun j => ?_)
      · change x 0 = Fin.init x 0; rfl
      · refine Fin.lastCases ?_ (fun j' => ?_) j
        · change x (Fin.last m).succ - x (Fin.last m).castSucc =
            Fin.insertNth (α := fun _ : Fin (m + 1) => Momentum) (Fin.last m)
              (x (Fin.last (m + 1)) - x ((Fin.last (m + 1)).succAbove (Fin.last m)))
              (fun i : Fin m => x ((Fin.last (m + 1)).succAbove i.succ) - x ((Fin.last (m + 1)).succAbove i.castSucc))
              (Fin.last m)
          rw [Fin.insertNth_apply_same, Fin.succ_last, Fin.succAbove_last]
        · change x j'.castSucc.succ - x j'.castSucc.castSucc =
            Fin.insertNth (α := fun _ : Fin (m + 1) => Momentum) (Fin.last m)
              (x (Fin.last (m + 1)) - x ((Fin.last (m + 1)).succAbove (Fin.last m)))
              (fun i : Fin m => x ((Fin.last (m + 1)).succAbove i.succ) - x ((Fin.last (m + 1)).succAbove i.castSucc))
              j'.castSucc
          rw [show j'.castSucc = (Fin.last m).succAbove j' by rw [Fin.succAbove_last],
            Fin.insertNth_apply_succAbove]
          simp only [Fin.succAbove_last, Fin.castSucc_succ]
    rw [hcomp_eq]
    exact (hmp_comb.comp (hmp_mid.comp (hmp_shear.comp hmp_split))).map_eq

/-! ### Section 2: Product Schwartz Lift `diffLift` and Fourier-Space Marginal `diffMarginal` -/

private lemma pairProd_leibniz_bound {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (F : SchwartzMap E₁ ℂ) (G : SchwartzMap E₂ ℂ) (K N : ℕ) (p : E₁ × E₂) :
    ‖p‖ ^ K * ‖iteratedFDeriv ℝ N (fun q : E₁ × E₂ => F q.1 * G q.2) p‖ ≤
      (4 : ℝ) ^ K * ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) *
        (SchwartzMap.seminorm ℂ 0 i F + SchwartzMap.seminorm ℂ K i F) *
        (SchwartzMap.seminorm ℂ 0 (N - i) G + SchwartzMap.seminorm ℂ K (N - i) G) := by
  have hfst_op : ‖ContinuousLinearMap.fst ℝ E₁ E₂‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
      simp only [ContinuousLinearMap.coe_fst', one_mul]; exact le_max_left ‖q.1‖ ‖q.2‖
  have hsnd_op : ‖ContinuousLinearMap.snd ℝ E₁ E₂‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => by
      simp only [ContinuousLinearMap.coe_snd', one_mul]; exact le_max_right ‖q.1‖ ‖q.2‖
  have hnorm : ‖p‖ ^ K ≤ (1 + ‖p.1‖) ^ K * (1 + ‖p.2‖) ^ K := by
    rw [← mul_pow]; refine pow_le_pow_left₀ (norm_nonneg p) ?_ K
    have hmax : ‖p‖ = max ‖p.1‖ ‖p.2‖ := rfl
    rw [hmax]
    exact max_le (by nlinarith [norm_nonneg p.1, norm_nonneg p.2]) (by nlinarith [norm_nonneg p.1, norm_nonneg p.2])
  have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := N) (N := (⊤ : ℕ∞))
    ((F.smooth ⊤).comp contDiff_fst) ((G.smooth ⊤).comp contDiff_snd) p (WithTop.coe_le_coe.mpr le_top)
  have h1 (i : ℕ) : (1 + ‖p.1‖) ^ K * ‖iteratedFDeriv ℝ i (fun q : E₁ × E₂ => F q.1) p‖ ≤
      (2 : ℝ) ^ K * (SchwartzMap.seminorm ℂ 0 i F + SchwartzMap.seminorm ℂ K i F) := by
    have hc : ‖iteratedFDeriv ℝ i (⇑F ∘ ⇑(ContinuousLinearMap.fst ℝ E₁ E₂)) p‖ ≤
        ‖iteratedFDeriv ℝ i (⇑F) p.1‖ := by
      rw [(ContinuousLinearMap.fst ℝ E₁ E₂).iteratedFDeriv_comp_right
        ((F.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)) p le_rfl]
      exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
        ((mul_le_mul_of_nonneg_left (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hfst_op)
          (norm_nonneg _)).trans_eq (mul_one _))
    calc (1 + ‖p.1‖) ^ K * ‖iteratedFDeriv ℝ i (fun q : E₁ × E₂ => F q.1) p‖
        ≤ ((2 : ℝ) ^ K * (1 + ‖p.1‖ ^ K)) * ‖iteratedFDeriv ℝ i (⇑F) p.1‖ :=
          mul_le_mul (one_add_pow_le_two_pow ‖p.1‖ (norm_nonneg _) K) hc (norm_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ K * (‖p.1‖ ^ 0 * ‖iteratedFDeriv ℝ i (⇑F) p.1‖ +
            ‖p.1‖ ^ K * ‖iteratedFDeriv ℝ i (⇑F) p.1‖) := by simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (add_le_add (SchwartzMap.le_seminorm ℂ 0 i F p.1) (SchwartzMap.le_seminorm ℂ K i F p.1)) (by positivity)
  have h2 (r : ℕ) : (1 + ‖p.2‖) ^ K * ‖iteratedFDeriv ℝ r (fun q : E₁ × E₂ => G q.2) p‖ ≤
      (2 : ℝ) ^ K * (SchwartzMap.seminorm ℂ 0 r G + SchwartzMap.seminorm ℂ K r G) := by
    have hc : ‖iteratedFDeriv ℝ r (⇑G ∘ ⇑(ContinuousLinearMap.snd ℝ E₁ E₂)) p‖ ≤
        ‖iteratedFDeriv ℝ r (⇑G) p.2‖ := by
      rw [(ContinuousLinearMap.snd ℝ E₁ E₂).iteratedFDeriv_comp_right
        ((G.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)) p le_rfl]
      exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
        ((mul_le_mul_of_nonneg_left (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hsnd_op)
          (norm_nonneg _)).trans_eq (mul_one _))
    calc (1 + ‖p.2‖) ^ K * ‖iteratedFDeriv ℝ r (fun q : E₁ × E₂ => G q.2) p‖
        ≤ ((2 : ℝ) ^ K * (1 + ‖p.2‖ ^ K)) * ‖iteratedFDeriv ℝ r (⇑G) p.2‖ :=
          mul_le_mul (one_add_pow_le_two_pow ‖p.2‖ (norm_nonneg _) K) hc (norm_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ K * (‖p.2‖ ^ 0 * ‖iteratedFDeriv ℝ r (⇑G) p.2‖ +
            ‖p.2‖ ^ K * ‖iteratedFDeriv ℝ r (⇑G) p.2‖) := by simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (add_le_add (SchwartzMap.le_seminorm ℂ 0 r G p.2) (SchwartzMap.le_seminorm ℂ K r G p.2)) (by positivity)
  calc ‖p‖ ^ K * ‖iteratedFDeriv ℝ N (fun q : E₁ × E₂ => F q.1 * G q.2) p‖
      ≤ ((1 + ‖p.1‖) ^ K * (1 + ‖p.2‖) ^ K) *
          ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun q : E₁ × E₂ => F q.1) p‖ *
            ‖iteratedFDeriv ℝ (N - i) (fun q : E₁ × E₂ => G q.2) p‖ :=
        mul_le_mul hnorm hleib (norm_nonneg _) (by positivity)
    _ = ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) *
          ((1 + ‖p.1‖) ^ K * ‖iteratedFDeriv ℝ i (fun q : E₁ × E₂ => F q.1) p‖) *
          ((1 + ‖p.2‖) ^ K * ‖iteratedFDeriv ℝ (N - i) (fun q : E₁ × E₂ => G q.2) p‖) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) *
          ((2 : ℝ) ^ K * (SchwartzMap.seminorm ℂ 0 i F + SchwartzMap.seminorm ℂ K i F)) *
          ((2 : ℝ) ^ K * (SchwartzMap.seminorm ℂ 0 (N - i) G + SchwartzMap.seminorm ℂ K (N - i) G)) :=
        Finset.sum_le_sum fun i _ => mul_le_mul (mul_le_mul_of_nonneg_left (h1 i) (Nat.cast_nonneg _)) (h2 (N - i))
          (by positivity) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))))
    _ = (4 : ℝ) ^ K * ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) *
          (SchwartzMap.seminorm ℂ 0 i F + SchwartzMap.seminorm ℂ K i F) *
          (SchwartzMap.seminorm ℂ 0 (N - i) G + SchwartzMap.seminorm ℂ K (N - i) G) := by
        rw [show (4 : ℝ) ^ K = (2 : ℝ) ^ K * (2 : ℝ) ^ K by rw [← mul_pow]; norm_num, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring

private def pairProdSchwartz {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (F : SchwartzMap E₁ ℂ) (G : SchwartzMap E₂ ℂ) : SchwartzMap (E₁ × E₂) ℂ where
  toFun p := F p.1 * G p.2
  smooth' := ((F.smooth ⊤).comp contDiff_fst).mul ((G.smooth ⊤).comp contDiff_snd)
  decay' K N := ⟨_, fun p => pairProd_leibniz_bound F G K N p⟩

/-- Pullback `diffLift m F₀ G x = F₀ (x 0) * G (fun j => x j.succ - x j.castSucc)` in `SchwartzConfig (m + 1)`. -/
def diffLift (m : ℕ) (F₀ : TestFn4D) (G : SchwartzConfig m) : SchwartzConfig (m + 1) :=
  schwartzCompCLE (diffCoordEquiv m) (pairProdSchwartz F₀ G)

lemma diffLift_apply {m : ℕ} (F₀ : TestFn4D) (G : SchwartzConfig m) (x : Fin (m + 1) → Momentum) :
    diffLift m F₀ G x = F₀ (x 0) * G (fun j : Fin m => x j.succ - x j.castSucc) := rfl

/-- Continuous linear map `G ↦ diffLift m F₀ G` for fixed `F₀ : TestFn4D`. -/
def diffLiftCLM (m : ℕ) (F₀ : TestFn4D) : SchwartzConfig m →L[ℂ] SchwartzConfig (m + 1) :=
  let L : SchwartzConfig m →ₗ[ℂ] SchwartzMap (Momentum × (Fin m → Momentum)) ℂ :=
    { toFun := fun G => pairProdSchwartz F₀ G
      map_add' := fun G₁ G₂ => by
        ext p; change F₀ p.1 * (G₁ p.2 + G₂ p.2) = F₀ p.1 * G₁ p.2 + F₀ p.1 * G₂ p.2; ring
      map_smul' := fun c G => by
        ext p; change F₀ p.1 * (c * G p.2) = c * (F₀ p.1 * G p.2); ring }
  have hL_cont : Continuous L := by
    refine WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℂ (Fin m → Momentum) ℂ)
      (schwartz_withSeminorms ℂ (Momentum × (Fin m → Momentum)) ℂ) L fun ⟨K, N⟩ => ?_
    let S : Finset (ℕ × ℕ) :=
      (Finset.range (N + 1)).image (fun r => (0, r)) ∪ (Finset.range (N + 1)).image (fun r => (K, r))
    let C : ℝ := 2 * (4 : ℝ) ^ K * ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) *
      (SchwartzMap.seminorm ℂ 0 i F₀ + SchwartzMap.seminorm ℂ K i F₀)
    have hC_nn : 0 ≤ C := mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
      mul_nonneg (Nat.cast_nonneg _) (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)))
    refine ⟨S, ⟨C, hC_nn⟩, Seminorm.le_def.mpr fun G => ?_⟩
    simp only [Seminorm.comp_apply, schwartzSeminormFamily]
    refine SchwartzMap.seminorm_le_bound ℂ K N (L G)
      (mul_nonneg hC_nn (apply_nonneg _ _)) fun p => (pairProd_leibniz_bound F₀ G K N p).trans ?_
    set qG : ℝ := (S.sup (schwartzSeminormFamily ℂ (Fin m → Momentum) ℂ)) G
    have hbd (i : ℕ) (hi : i ∈ Finset.range (N + 1)) :
        SchwartzMap.seminorm ℂ 0 (N - i) G + SchwartzMap.seminorm ℂ K (N - i) G ≤ 2 * qG := by
      have hmem : N - i ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega)
      have h1 : SchwartzMap.seminorm ℂ 0 (N - i) G ≤ qG :=
        Seminorm.le_def.mp (Finset.le_sup (s := S) (f := schwartzSeminormFamily ℂ (Fin m → Momentum) ℂ)
          (b := (0, N - i)) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hmem))) G
      have h2 : SchwartzMap.seminorm ℂ K (N - i) G ≤ qG :=
        Seminorm.le_def.mp (Finset.le_sup (s := S) (f := schwartzSeminormFamily ℂ (Fin m → Momentum) ℂ)
          (b := (K, N - i)) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hmem))) G
      linarith
    calc (4 : ℝ) ^ K * ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) *
          (SchwartzMap.seminorm ℂ 0 i F₀ + SchwartzMap.seminorm ℂ K i F₀) *
          (SchwartzMap.seminorm ℂ 0 (N - i) G + SchwartzMap.seminorm ℂ K (N - i) G)
        ≤ (4 : ℝ) ^ K * ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) *
            (SchwartzMap.seminorm ℂ 0 i F₀ + SchwartzMap.seminorm ℂ K i F₀) * (2 * qG) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_left (hbd i hi) (mul_nonneg (Nat.cast_nonneg _)
              (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)))) (by positivity)
      _ = C * qG := by rw [← Finset.sum_mul]; dsimp only [C]; ring
  (schwartzCompCLE (diffCoordEquiv m)).toContinuousLinearMap.comp ⟨L, hL_cont⟩

lemma diffLiftCLM_apply (m : ℕ) (F₀ : TestFn4D) (G : SchwartzConfig m) :
    diffLiftCLM m F₀ G = diffLift m F₀ G := rfl

/-- Continuous linear map `F₀ ↦ diffLift m F₀ G` for fixed `G : SchwartzConfig m`. -/
def diffLiftLeftCLM (m : ℕ) (G : SchwartzConfig m) : TestFn4D →L[ℂ] SchwartzConfig (m + 1) :=
  let L : TestFn4D →ₗ[ℂ] SchwartzMap (Momentum × (Fin m → Momentum)) ℂ :=
    { toFun := fun F₀ => pairProdSchwartz F₀ G
      map_add' := fun F₁ F₂ => by
        ext p; change (F₁ p.1 + F₂ p.1) * G p.2 = F₁ p.1 * G p.2 + F₂ p.1 * G p.2; ring
      map_smul' := fun c F₀ => by
        ext p; change (c * F₀ p.1) * G p.2 = c * (F₀ p.1 * G p.2); ring }
  have hL_cont : Continuous L := by
    refine WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℂ Momentum ℂ)
      (schwartz_withSeminorms ℂ (Momentum × (Fin m → Momentum)) ℂ) L fun ⟨K, N⟩ => ?_
    let S : Finset (ℕ × ℕ) :=
      (Finset.range (N + 1)).image (fun r => (0, r)) ∪ (Finset.range (N + 1)).image (fun r => (K, r))
    let C : ℝ := 2 * (4 : ℝ) ^ K * ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) *
      (SchwartzMap.seminorm ℂ 0 (N - i) G + SchwartzMap.seminorm ℂ K (N - i) G)
    have hC_nn : 0 ≤ C := mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
      mul_nonneg (Nat.cast_nonneg _) (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)))
    refine ⟨S, ⟨C, hC_nn⟩, Seminorm.le_def.mpr fun F₀ => ?_⟩
    simp only [Seminorm.comp_apply, schwartzSeminormFamily]
    refine SchwartzMap.seminorm_le_bound ℂ K N (L F₀)
      (mul_nonneg hC_nn (apply_nonneg _ _)) fun p => (pairProd_leibniz_bound F₀ G K N p).trans ?_
    set qF : ℝ := (S.sup (schwartzSeminormFamily ℂ Momentum ℂ)) F₀
    have hbd (i : ℕ) (hi : i ∈ Finset.range (N + 1)) :
        SchwartzMap.seminorm ℂ 0 i F₀ + SchwartzMap.seminorm ℂ K i F₀ ≤ 2 * qF := by
      have h1 : SchwartzMap.seminorm ℂ 0 i F₀ ≤ qF :=
        Seminorm.le_def.mp (Finset.le_sup (s := S) (f := schwartzSeminormFamily ℂ Momentum ℂ)
          (b := (0, i)) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi))) F₀
      have h2 : SchwartzMap.seminorm ℂ K i F₀ ≤ qF :=
        Seminorm.le_def.mp (Finset.le_sup (s := S) (f := schwartzSeminormFamily ℂ Momentum ℂ)
          (b := (K, i)) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi))) F₀
      linarith
    calc (4 : ℝ) ^ K * ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) *
          (SchwartzMap.seminorm ℂ 0 i F₀ + SchwartzMap.seminorm ℂ K i F₀) *
          (SchwartzMap.seminorm ℂ 0 (N - i) G + SchwartzMap.seminorm ℂ K (N - i) G)
        ≤ (4 : ℝ) ^ K * ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * (2 * qF) *
            (SchwartzMap.seminorm ℂ 0 (N - i) G + SchwartzMap.seminorm ℂ K (N - i) G) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi =>
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbd i hi) (Nat.cast_nonneg _))
              (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))) (by positivity)
      _ = C * qF := by
          dsimp only [C]
          calc (4 : ℝ) ^ K * ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * (2 * qF) *
                (SchwartzMap.seminorm ℂ 0 (N - i) G + SchwartzMap.seminorm ℂ K (N - i) G)
              = (4 : ℝ) ^ K * ∑ i ∈ Finset.range (N + 1), ((N.choose i : ℝ) *
                  (SchwartzMap.seminorm ℂ 0 (N - i) G + SchwartzMap.seminorm ℂ K (N - i) G)) * (2 * qF) := by
                congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
            _ = _ := by rw [← Finset.sum_mul]; ring
  (schwartzCompCLE (diffCoordEquiv m)).toContinuousLinearMap.comp ⟨L, hL_cont⟩

lemma diffLiftLeftCLM_apply (m : ℕ) (G : SchwartzConfig m) (F₀ : TestFn4D) :
    diffLiftLeftCLM m G F₀ = diffLift m F₀ G := rfl

/-- Continuous linear marginal projection `diffMarginal m : SchwartzConfig (m + 1) →L[ℂ] SchwartzConfig m`
defined in Fourier space via `diffMomCLM m`, sending `prodSchwartz f ↦ diffConvSchwartz f` and
`diffLift m F₀ G ↦ (∫ u, F₀ u) • G`. -/
def diffMarginal (m : ℕ) : SchwartzConfig (m + 1) →L[ℂ] SchwartzConfig m :=
  (nPointMinkFourierPosCLE m).symm.toContinuousLinearMap.comp
    ((SchwartzMap.compCLM ℂ (g := diffMomCLM m) (diffMomCLM m).hasTemperateGrowth
      ⟨1, (m + 1 : ℕ), fun p => by
        simpa [pow_one] using (norm_le_mul_diffMomCLM p).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))⟩).comp
      (nPointMinkFourierPosCLE (m + 1)).toContinuousLinearMap)

lemma diffMarginal_prodSchwartz_eq_diffConvSchwartz {m : ℕ} (f : Fin (m + 1) → TestFn4D) :
    diffMarginal m (prodSchwartz f) = diffConvSchwartz f := by
  apply (nPointMinkFourierPosCLE m).injective
  ext p
  change nPointMinkFourierPosCLE m ((nPointMinkFourierPosCLE m).symm _) p = _
  rw [ContinuousLinearEquiv.apply_symm_apply, nPointMinkFourierPosCLE_diffConvSchwartz]
  change nPointMinkFourierPosCLE (m + 1) (prodSchwartz f) (diffMomCLM m p) = _
  rw [nPointMinkFourierPosCLE_apply, nPointMinkFourierPos_prodSchwartz]; rfl

lemma diffMarginal_diffLift {m : ℕ} (F₀ : TestFn4D) (G : SchwartzConfig m) :
    diffMarginal m (diffLift m F₀ G) = (∫ u : Momentum, F₀ u) • G := by
  apply (nPointMinkFourierPosCLE m).injective
  ext p
  change nPointMinkFourierPosCLE m ((nPointMinkFourierPosCLE m).symm _) p = _
  rw [ContinuousLinearEquiv.apply_symm_apply, map_smul, smul_apply, smul_eq_mul,
    nPointMinkFourierPosCLE_apply]
  change nPointMinkFourierPosCLE (m + 1) (diffLift m F₀ G) (diffMomCLM m p) = _
  rw [nPointMinkFourierPosCLE_apply]
  change nPointMinkFourierPos (m + 1) (diffLift m F₀ G) (diffMom m p) = _
  unfold nPointMinkFourierPos
  have hemb : MeasurableEmbedding (diffCoordEquiv m) :=
    (diffCoordEquiv m).toHomeomorph.toMeasurableEquiv.measurableEmbedding
  let g : Momentum × (Fin m → Momentum) → ℂ := fun uξ =>
    F₀ uξ.1 * (G uξ.2 * Complex.exp (I * ∑ j : Fin m, (minkowskiBilin (p j) (uξ.2 j) : ℂ)))
  have hfn (x : Fin (m + 1) → Momentum) :
      diffLift m F₀ G x * Complex.exp (I * ∑ k : Fin (m + 1), (minkowskiBilin (diffMom m p k) (x k) : ℂ)) =
        g (diffCoordEquiv m x) := by
    change F₀ (x 0) * G (fun j : Fin m => x j.succ - x j.castSucc) *
        Complex.exp (I * ∑ k : Fin (m + 1), (minkowskiBilin (diffMom m p k) (x k) : ℂ)) =
      F₀ (x 0) * (G (fun j : Fin m => x j.succ - x j.castSucc) *
        Complex.exp (I * ∑ j : Fin m, (minkowskiBilin (p j) (x j.succ - x j.castSucc) : ℂ)))
    have hsum := congrArg Complex.ofReal (sum_minkowskiBilin_diffMom p x)
    simp only [Complex.ofReal_sum] at hsum
    rw [hsum]; ring
  simp_rw [hfn]
  rw [(measurePreserving_diffCoordEquiv m).integral_comp hemb g]
  exact MeasureTheory.integral_prod_mul F₀
    (fun ξ : Fin m → Momentum => G ξ * Complex.exp (I * ∑ j : Fin m, (minkowskiBilin (p j) (ξ j) : ℂ)))

/-! ### Section 3: Translation-Invariant Factorization Theorem -/

/-- Every translation-invariant tempered distribution `T : TestFn4D →L[ℂ] ℂ` is a constant multiple
of Lebesgue integration: `T f = (∫ u, f u) * T χ` whenever `∫ u, χ u = 1`. -/
theorem translation_invariant_testFn4D (T : TestFn4D →L[ℂ] ℂ)
    (hinv : ∀ (a : Momentum) (f : TestFn4D), T (poincareTestAct (poincareTrans a) f) = T f)
    {χ : TestFn4D} (hχ : ∫ u : Momentum, χ u = 1) (f : TestFn4D) :
    T f = (∫ u : Momentum, f u) * T χ := by
  let e1 : (Fin 1 → Momentum) ≃L[ℝ] Momentum :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun x => x 0, invFun := fun u _ => u
        map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
        left_inv := fun x => funext fun i => by rw [Fin.eq_zero i]
        right_inv := fun _ => rfl }
  let lift1 : TestFn4D ≃L[ℂ] SchwartzConfig 1 := schwartzCompCLE e1
  let T1 : SchwartzConfig 1 →L[ℂ] ℂ := T.comp lift1.symm.toContinuousLinearMap
  let T_hat : SchwartzConfig 1 →L[ℂ] ℂ := T1.comp (nPointMinkFourierPosCLE 1).symm.toContinuousLinearMap
  have hmod (g : TestFn4D) (a : Fin 1 → Momentum) :
      T_hat (modulateSchwartz (nPointMinkFourierPosCLE 1 (lift1 g)) a) = T g := by
    have htrans : modulateSchwartz (nPointMinkFourierPosCLE 1 (lift1 g)) a =
        nPointMinkFourierPosCLE 1 (lift1 (poincareTestAct (poincareTrans (a 0)) g)) := by
      ext p
      rw [modulateSchwartz_apply, nPointMinkFourierPosCLE_apply, nPointMinkFourierPosCLE_apply]
      have h1 (h : TestFn4D) : nPointMinkFourierPos 1 (lift1 h) p = minkFourierPos h (p 0) := by
        have hprod : lift1 h = prodSchwartz (fun _ : Fin 1 => h) := by
          ext x; change h (x 0) = ∏ _k : Fin 1, h (x 0); simp
        rw [hprod, nPointMinkFourierPos_prodSchwartz]; simp
      rw [h1 g, h1 (poincareTestAct (poincareTrans (a 0)) g)]
      unfold minkFourierPos
      have hact (x : Momentum) : poincareTestAct (poincareTrans (a 0)) g x = g (x - a 0) := by
        simp [poincareTestAct_apply, poincareTrans, sl2Act_one]
      simp_rw [hact]
      rw [← MeasureTheory.integral_add_right_eq_self
        (fun x => g (x - a 0) * Complex.exp (I * (minkDot (p 0) x : ℂ))) (a 0), ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun u => ?_)
      dsimp only; rw [add_sub_cancel_right]
      have hexp : Complex.exp (phaseCLM (ofRealConfig a) p) * Complex.exp (I * (minkDot (p 0) u : ℂ)) =
          Complex.exp (I * (minkDot (p 0) (u + a 0) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1
        simp [phaseCLM_apply, minkowskiBilinC, minkDot, ofRealConfig, ofRealVec]; ring
      rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, hexp]
    rw [htrans]
    change T (lift1.symm ((nPointMinkFourierPosCLE 1).symm (nPointMinkFourierPosCLE 1 (lift1 _)))) = _
    rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
    exact hinv (a 0) g
  have hint_eq (g : TestFn4D) : (∫ a : Fin 1 → Momentum, lift1 g a) = ∫ u : Momentum, g u := by
    have hmp : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) Momentum)
        (volume : Measure (Fin 1 → Momentum)) (volume : Measure Momentum) :=
      volume_preserving_funUnique (Fin 1) Momentum
    exact hmp.integral_comp (MeasurableEquiv.funUnique (Fin 1) Momentum).measurableEmbedding g
  have hcomm : SchwartzMap.smulLeftCLM ℂ (nPointMinkFourierPosCLE 1 (lift1 f)) (nPointMinkFourierPosCLE 1 (lift1 χ)) =
      SchwartzMap.smulLeftCLM ℂ (nPointMinkFourierPosCLE 1 (lift1 χ)) (nPointMinkFourierPosCLE 1 (lift1 f)) := by
    ext p
    rw [SchwartzMap.smulLeftCLM_apply_apply (nPointMinkFourierPosCLE 1 (lift1 f)).hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply (nPointMinkFourierPosCLE 1 (lift1 χ)).hasTemperateGrowth,
      smul_eq_mul, smul_eq_mul, mul_comm]
  have h1 := integral_schwartz_mul_apply_modulateSchwartz T_hat (nPointMinkFourierPosCLE 1 (lift1 χ)) (lift1 f)
  have h2 := integral_schwartz_mul_apply_modulateSchwartz T_hat (nPointMinkFourierPosCLE 1 (lift1 f)) (lift1 χ)
  simp_rw [hmod] at h1 h2
  rw [integral_mul_const, hint_eq] at h1 h2
  rw [hχ, one_mul] at h2
  rw [h2, ← hcomm, ← h1]

/-- Normalized 4D Gaussian `((2π)²)⁻¹ • gaussChi0` with `∫ u, unitGauss4D u = 1`. -/
def unitGauss4D : TestFn4D := (((2 * Real.pi) ^ 2 : ℝ) : ℂ)⁻¹ • gaussChi0

lemma integral_unitGauss4D : ∫ u : Momentum, unitGauss4D u = 1 := by
  change ∫ u : Momentum, (((2 * Real.pi) ^ 2 : ℝ) : ℂ)⁻¹ * gaussChi0 u = 1
  rw [integral_const_mul]
  have h0 : ∫ u : Momentum, gaussChi0 u = (((2 * Real.pi) ^ 2 : ℝ) : ℂ) := by
    have h := minkFourierPos_gaussChi0 0
    unfold minkFourierPos at h
    simp only [minkDot, Pi.zero_apply, zero_mul, sub_zero, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one, eucNormSq, zero_pow (by norm_num : 2 ≠ 0), add_zero, neg_zero,
      zero_div, Real.exp_zero] at h
    exact h
  rw [h0, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity))]

/-- **Translation-Invariant Factorization Theorem:**
Every translation-invariant tempered distribution `W : SchwartzConfig (m + 1) →L[ℂ] ℂ` factors
uniquely through `W_diff := W.comp (diffLiftCLM m unitGauss4D) : SchwartzConfig m →L[ℂ] ℂ`. -/
theorem translation_invariant_factorization {m : ℕ} (W : SchwartzConfig (m + 1) →L[ℂ] ℂ)
    (hinv : ∀ (a : Momentum) (F : SchwartzConfig (m + 1)), W (transConfigSchwartz (m + 1) a F) = W F) :
    let W_diff : SchwartzConfig m →L[ℂ] ℂ := W.comp (diffLiftCLM m unitGauss4D)
    (∀ (F₀ : TestFn4D) (G : SchwartzConfig m), W (diffLift m F₀ G) = (∫ u : Momentum, F₀ u) * W_diff G) ∧
    (∀ F : SchwartzConfig (m + 1), W F = W_diff (diffMarginal m F)) ∧
    (∀ f : Fin (m + 1) → TestFn4D, W (prodSchwartz f) = W_diff (diffConvSchwartz f)) ∧
    (∀ W' : SchwartzConfig m →L[ℂ] ℂ,
      (∀ (F₀ : TestFn4D) (G : SchwartzConfig m), W (diffLift m F₀ G) = (∫ u : Momentum, F₀ u) * W' G) →
      W' = W_diff) := by
  let W_diff : SchwartzConfig m →L[ℂ] ℂ := W.comp (diffLiftCLM m unitGauss4D)
  have h1 : ∀ (F₀ : TestFn4D) (G : SchwartzConfig m),
      W (diffLift m F₀ G) = (∫ u : Momentum, F₀ u) * W_diff G := fun F₀ G => by
    let T_G : TestFn4D →L[ℂ] ℂ := W.comp (diffLiftLeftCLM m G)
    have hTG_inv : ∀ (a : Momentum) (f : TestFn4D), T_G (poincareTestAct (poincareTrans a) f) = T_G f := fun a f => by
      change W (diffLiftLeftCLM m G (poincareTestAct (poincareTrans a) f)) = W (diffLiftLeftCLM m G f)
      rw [diffLiftLeftCLM_apply, diffLiftLeftCLM_apply]
      have hshift : diffLift m (poincareTestAct (poincareTrans a) f) G =
          transConfigSchwartz (m + 1) a (diffLift m f G) := by
        ext x
        simp only [diffLift_apply, transConfigSchwartz_apply, poincareTestAct_apply, poincareTrans,
          inv_one, sl2Act_one]
        congr 2; funext j; abel
      rw [hshift, hinv a]
    have h := translation_invariant_testFn4D T_G hTG_inv integral_unitGauss4D F₀
    simpa [T_G, W_diff, diffLiftLeftCLM_apply, diffLiftCLM_apply] using h
  have h2 : ∀ F : SchwartzConfig (m + 1), W F = W_diff (diffMarginal m F) := by
    let eCons : (Fin (m + 1) → Momentum) ≃L[ℝ] Momentum × (Fin m → Momentum) :=
      LinearEquiv.toContinuousLinearEquiv
        { toFun := fun y => (y 0, fun j => y j.succ)
          invFun := fun uξ => Fin.cons uξ.1 uξ.2
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
          left_inv := fun y => Fin.cons_self_tail y
          right_inv := fun ⟨u, ξ⟩ => Prod.ext rfl (funext fun _ => rfl) }
    let eChange : (Fin (m + 1) → Momentum) ≃L[ℝ] (Fin (m + 1) → Momentum) :=
      (diffCoordEquiv m).trans eCons.symm
    let U₁ : SchwartzConfig (m + 1) →L[ℂ] ℂ := W.comp (schwartzCompCLE eChange).toContinuousLinearMap
    let U₂ : SchwartzConfig (m + 1) →L[ℂ] ℂ :=
      (W_diff.comp (diffMarginal m)).comp (schwartzCompCLE eChange).toContinuousLinearMap
    have hU : U₁ = U₂ := temperedDist_ext_prodSchwartz fun g => by
      have hpull : schwartzCompCLE eChange (prodSchwartz g) =
          diffLift m (g 0) (prodSchwartz fun j : Fin m => g j.succ) := by
        ext x
        change ∏ k : Fin (m + 1), g k
            (Fin.cons (α := fun _ : Fin (m + 1) => Momentum) (x 0) (fun j => x j.succ - x j.castSucc) k) =
          g 0 (x 0) * ∏ j : Fin m, g j.succ (x j.succ - x j.castSucc)
        rw [Fin.prod_univ_succ]; simp
      change W (schwartzCompCLE eChange (prodSchwartz g)) =
        W_diff (diffMarginal m (schwartzCompCLE eChange (prodSchwartz g)))
      rw [hpull, h1, diffMarginal_diffLift, map_smul, smul_eq_mul]
    intro F
    have hF := congr_arg (fun U : SchwartzConfig (m + 1) →L[ℂ] ℂ => U ((schwartzCompCLE eChange).symm F)) hU
    simpa [U₁, U₂] using hF
  refine ⟨h1, h2, fun f => by rw [h2, diffMarginal_prodSchwartz_eq_diffConvSchwartz], fun W' hW' => ?_⟩
  ext G
  have h := hW' unitGauss4D G
  rw [integral_unitGauss4D, one_mul] at h
  exact h.symm.trans (by simp [diffLiftCLM_apply])

end
end SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
