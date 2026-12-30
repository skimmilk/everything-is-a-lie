/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DFreeScalarProp

/-!
# 4D Free Massive Euclidean Scalar Schwinger Distributions and Axioms `(E0)`, `(E0')`, `(E1)`, `(E3)`

Constructs the `n`-point 4D free massive Euclidean scalar Schwinger tempered distributions
`freeEuclidSchwingerDist hm n : SchwartzConfig n →L[ℂ] ℂ` (`m > 0`) as the Wick pairing sum of
`freePairingDist hm n P`, and proves:

1. Exact Wick product factorization on tensor products (`freeEuclidSchwingerDist_prodSchwartz`);
2. `(E0)` Vacuum normalization (`freeEuclidSchwingerDist_zero`) and exact 2-point evaluation
   (`freeEuclidSchwingerDist_two`);
3. `(E0')` Exact OS 1975 linear growth (`freeEuclidSchwingerDist_linear_growth`) with a single
   fixed per-factor Schwartz seminorm order `s` independent of `n` and `n!` constant bound;
4. `(E1)` 4D Euclidean `ISO(4)` invariance (`freeEuclidSchwingerDist_trans_inv`,
   `freeEuclidSchwingerDist_so4_inv`);
5. `(E3)` Full `Equiv.Perm (Fin n)` permutation symmetry (`freeEuclidSchwingerDist_perm_inv`).
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: Single-Pairing Tempered Distributions and `freeEuclidSchwingerDist` -/

private lemma integrable_prod_decay_pairs {n : ℕ} (P : Pairing n) :
    Integrable (fun q : pairsOf P → Momentum => ∏ e : pairsOf P, ((1 + ‖q e‖ ^ 2) ^ 4 : ℝ)⁻¹) volume := by
  let k := Fintype.card (pairsOf P)
  let eFin : pairsOf P ≃ Fin k := Fintype.equivFin (pairsOf P)
  let eMeas : (pairsOf P → Momentum) ≃ᵐ (Fin k → Momentum) :=
    MeasurableEquiv.piCongrLeft (fun _ => Momentum) eFin
  have hmp : MeasurePreserving eMeas volume volume := by
    refine ⟨eMeas.measurable, ?_⟩
    rw [volume_pi, volume_pi]; symm; refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply eMeas.measurable (MeasurableSet.univ_pi hs)]
    have hpre : eMeas ⁻¹' Set.univ.pi s = Set.univ.pi fun e => s (eFin e) := by
      ext q
      have he (j : Fin k) : eMeas q j = q (eFin.symm j) := by
        simp [eMeas, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
      simp only [Set.mem_preimage, Set.mem_univ_pi, he]
      exact ⟨fun h e => by simpa using h (eFin e), fun h j => by simpa using h (eFin.symm j)⟩
    rw [hpre, Measure.pi_pi]
    exact Equiv.prod_comp eFin fun j => volume (s j)
  have hfin : Integrable (fun q : Fin k → Momentum => ∏ j : Fin k, ((1 + ‖q j‖ ^ 2) ^ 4 : ℝ)⁻¹) volume :=
    Integrable.fin_nat_prod (μ := fun _ : Fin k => (volume : Measure Momentum))
      (f := fun _ p => ((1 + ‖p‖ ^ 2) ^ 4 : ℝ)⁻¹) (fun _ => integrable_one_div_one_add_norm_sq_four)
  have hcomp := (hmp.integrable_comp_emb eMeas.measurableEmbedding).mpr hfin
  refine hcomp.congr (ae_of_all _ fun q => ?_)
  dsimp only [Function.comp_def]
  have he (j : Fin k) : eMeas q j = q (eFin.symm j) := by
    simp [eMeas, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  simp_rw [he]
  calc ∏ j : Fin k, ((1 + ‖q (eFin.symm j)‖ ^ 2) ^ 4 : ℝ)⁻¹
      = ∏ e : pairsOf P, ((1 + ‖q (eFin.symm (eFin e))‖ ^ 2) ^ 4 : ℝ)⁻¹ :=
        (Equiv.prod_comp eFin fun j => ((1 + ‖q (eFin.symm j)‖ ^ 2) ^ 4 : ℝ)⁻¹).symm
    _ = ∏ e : pairsOf P, ((1 + ‖q e‖ ^ 2) ^ 4 : ℝ)⁻¹ :=
        Finset.prod_congr rfl fun e _ => by simp

private lemma schwartz_pairing_decay_bound {n : ℕ} (P : Pairing n) (Ψ : SchwartzConfig n)
    (q : pairsOf P → Momentum) :
    ‖Ψ (pairingMom P q)‖ ≤
      (2 : ℝ) ^ (4 * (pairsOf P).card) *
        (SchwartzMap.seminorm ℂ 0 0 Ψ + SchwartzMap.seminorm ℂ (8 * (pairsOf P).card) 0 Ψ) *
        ∏ e : pairsOf P, ((1 + ‖q e‖ ^ 2) ^ 4 : ℝ)⁻¹ := by
  let k := (pairsOf P).card
  let X := pairingMom P q
  have hpt0 : ‖Ψ X‖ ≤ SchwartzMap.seminorm ℂ 0 0 Ψ := by
    simpa using SchwartzMap.le_seminorm ℂ 0 0 Ψ X
  have hptk : ‖X‖ ^ (8 * k) * ‖Ψ X‖ ≤ SchwartzMap.seminorm ℂ (8 * k) 0 Ψ := by
    simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ (8 * k) 0 Ψ X
  have hprod_le : ∏ e : pairsOf P, (1 + ‖q e‖ ^ 2) ^ 4 ≤ (2 : ℝ) ^ (4 * k) * (1 + ‖X‖ ^ (8 * k)) := by
    have hstep1 : ∏ e : pairsOf P, (1 + ‖q e‖ ^ 2) ^ 4 ≤ (1 + ‖X‖ ^ 2) ^ (4 * k) := by
      calc ∏ e : pairsOf P, (1 + ‖q e‖ ^ 2) ^ 4
          ≤ ∏ _ : pairsOf P, (1 + ‖X‖ ^ 2) ^ 4 :=
            Finset.prod_le_prod (fun _ _ => by positivity) fun e _ =>
              pow_le_pow_left₀ (by positivity)
                (by linarith [pow_le_pow_left₀ (norm_nonneg _) (norm_le_norm_pairingMom P q e) 2]) 4
        _ = ((1 + ‖X‖ ^ 2) ^ 4) ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
        _ = (1 + ‖X‖ ^ 2) ^ (4 * k) := by rw [← pow_mul]
    have hmax : 1 + ‖X‖ ^ 2 ≤ 2 * max 1 (‖X‖ ^ 2) := by
      linarith [le_max_left (1 : ℝ) (‖X‖ ^ 2), le_max_right (1 : ℝ) (‖X‖ ^ 2)]
    have hpow := pow_le_pow_left₀ (by positivity) hmax (4 * k)
    have hmax_pow : (max (1 : ℝ) (‖X‖ ^ 2)) ^ (4 * k) ≤ 1 + ‖X‖ ^ (8 * k) := by
      rcases le_total 1 (‖X‖ ^ 2) with h | h
      · rw [max_eq_right h, ← pow_mul, show 2 * (4 * k) = 8 * k by ring]; linarith
      · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg X) (8 * k)]
    calc ∏ e : pairsOf P, (1 + ‖q e‖ ^ 2) ^ 4 ≤ (1 + ‖X‖ ^ 2) ^ (4 * k) := hstep1
      _ ≤ (2 * max 1 (‖X‖ ^ 2)) ^ (4 * k) := hpow
      _ = 2 ^ (4 * k) * (max 1 (‖X‖ ^ 2)) ^ (4 * k) := mul_pow _ _ _
      _ ≤ 2 ^ (4 * k) * (1 + ‖X‖ ^ (8 * k)) := by gcongr
  have hden_pos : 0 < ∏ e : pairsOf P, (1 + ‖q e‖ ^ 2) ^ 4 :=
    Finset.prod_pos fun _ _ => by positivity
  rw [Finset.prod_inv_distrib, ← div_eq_mul_inv, le_div_iff₀ hden_pos]
  calc ‖Ψ X‖ * ∏ e : pairsOf P, (1 + ‖q e‖ ^ 2) ^ 4
      ≤ ‖Ψ X‖ * (2 ^ (4 * k) * (1 + ‖X‖ ^ (8 * k))) := by gcongr
    _ = 2 ^ (4 * k) * (‖Ψ X‖ + ‖X‖ ^ (8 * k) * ‖Ψ X‖) := by ring
    _ ≤ 2 ^ (4 * k) * (SchwartzMap.seminorm ℂ 0 0 Ψ + SchwartzMap.seminorm ℂ (8 * k) 0 Ψ) := by gcongr

private lemma integrable_freePairing_integrand {m : ℝ} (hm : 0 < m) {n : ℕ} (P : Pairing n)
    (Φ : SchwartzConfig n) :
    Integrable (fun q : pairsOf P → Momentum =>
      euclidFourierCLE n Φ (pairingMom P q) * ∏ e : pairsOf P, (euclidPropWeight m (q e) : ℂ)) volume := by
  let Ψ := euclidFourierCLE n Φ
  let k := (pairsOf P).card
  have hcont : Continuous (fun q : pairsOf P → Momentum =>
      Ψ (pairingMom P q) * ∏ e : pairsOf P, (euclidPropWeight m (q e) : ℂ)) :=
    (Ψ.continuous.comp (continuous_pairingMom P)).mul
      (continuous_finsetProd _ fun e _ =>
        Complex.continuous_ofReal.comp ((continuous_euclidPropWeight hm).comp (continuous_apply e)))
  refine ((integrable_prod_decay_pairs P).const_mul
    ((2 : ℝ) ^ (4 * k) * (SchwartzMap.seminorm ℂ 0 0 Ψ + SchwartzMap.seminorm ℂ (8 * k) 0 Ψ) *
      ((2 * Real.pi) * m ^ 2)⁻¹ ^ k)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun q => ?_)
  rw [norm_mul, norm_prod]
  have hprod_w : ∏ e : pairsOf P, ‖(euclidPropWeight m (q e) : ℂ)‖ ≤ ((2 * Real.pi) * m ^ 2)⁻¹ ^ k := by
    calc ∏ e : pairsOf P, ‖(euclidPropWeight m (q e) : ℂ)‖
        ≤ ∏ _ : pairsOf P, ((2 * Real.pi) * m ^ 2)⁻¹ :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun e _ => by
            rw [Complex.norm_real, Real.norm_of_nonneg (euclidPropWeight_pos hm _).le]
            exact euclidPropWeight_le hm (q e)
      _ = ((2 * Real.pi) * m ^ 2)⁻¹ ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  have hψ := schwartz_pairing_decay_bound P Ψ q
  have hnn1 : 0 ≤ ∏ e : pairsOf P, ‖(euclidPropWeight m (q e) : ℂ)‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  calc ‖Ψ (pairingMom P q)‖ * ∏ e : pairsOf P, ‖(euclidPropWeight m (q e) : ℂ)‖
      ≤ ((2 : ℝ) ^ (4 * k) * (SchwartzMap.seminorm ℂ 0 0 Ψ + SchwartzMap.seminorm ℂ (8 * k) 0 Ψ) *
          ∏ e : pairsOf P, ((1 + ‖q e‖ ^ 2) ^ 4 : ℝ)⁻¹) * ((2 * Real.pi) * m ^ 2)⁻¹ ^ k := by gcongr
    _ = (2 : ℝ) ^ (4 * k) * (SchwartzMap.seminorm ℂ 0 0 Ψ + SchwartzMap.seminorm ℂ (8 * k) 0 Ψ) *
          ((2 * Real.pi) * m ^ 2)⁻¹ ^ k * ∏ e : pairsOf P, ((1 + ‖q e‖ ^ 2) ^ 4 : ℝ)⁻¹ := by ring

/-- Single-pairing Wick contribution `S_P : SchwartzConfig n →L[ℂ] ℂ`. -/
def freePairingDist {m : ℝ} (hm : 0 < m) (n : ℕ) (P : Pairing n) : SchwartzConfig n →L[ℂ] ℂ :=
  let k := (pairsOf P).card
  let I_k : ℝ := ∫ q : pairsOf P → Momentum, ∏ e : pairsOf P, ((1 + ‖q e‖ ^ 2) ^ 4 : ℝ)⁻¹
  let C_k : ℝ := (2 : ℝ) ^ (4 * k) * ((2 * Real.pi) * m ^ 2)⁻¹ ^ k * I_k
  let L : SchwartzConfig n →ₗ[ℂ] ℂ :=
    { toFun := fun Φ =>
        ∫ q : pairsOf P → Momentum,
          euclidFourierCLE n Φ (pairingMom P q) * ∏ e : pairsOf P, (euclidPropWeight m (q e) : ℂ)
      map_add' := fun Φ₁ Φ₂ => by
        have hpt (q : pairsOf P → Momentum) :
            euclidFourierCLE n (Φ₁ + Φ₂) (pairingMom P q) * ∏ e : pairsOf P, (euclidPropWeight m (q e) : ℂ) =
            euclidFourierCLE n Φ₁ (pairingMom P q) * ∏ e : pairsOf P, (euclidPropWeight m (q e) : ℂ) +
            euclidFourierCLE n Φ₂ (pairingMom P q) * ∏ e : pairsOf P, (euclidPropWeight m (q e) : ℂ) := by
          rw [map_add, _root_.add_apply, add_mul]
        simp_rw [hpt]
        exact integral_add (integrable_freePairing_integrand hm P Φ₁) (integrable_freePairing_integrand hm P Φ₂)
      map_smul' := fun c Φ => by
        have hpt (q : pairsOf P → Momentum) :
            euclidFourierCLE n (c • Φ) (pairingMom P q) * ∏ e : pairsOf P, (euclidPropWeight m (q e) : ℂ) =
            c • (euclidFourierCLE n Φ (pairingMom P q) * ∏ e : pairsOf P, (euclidPropWeight m (q e) : ℂ)) := by
          rw [map_smul, _root_.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
        simp_rw [hpt, integral_smul, RingHom.id_apply] }
  have hbound (Φ : SchwartzConfig n) :
      ‖L Φ‖ ≤ C_k * (SchwartzMap.seminorm ℂ 0 0 (euclidFourierCLE n Φ) +
          SchwartzMap.seminorm ℂ (8 * k) 0 (euclidFourierCLE n Φ)) := by
    let Ψ := euclidFourierCLE n Φ
    calc ‖L Φ‖
        ≤ ∫ q : pairsOf P → Momentum,
            ‖Ψ (pairingMom P q) * ∏ e : pairsOf P, (euclidPropWeight m (q e) : ℂ)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ q : pairsOf P → Momentum,
            ((2 : ℝ) ^ (4 * k) * (SchwartzMap.seminorm ℂ 0 0 Ψ + SchwartzMap.seminorm ℂ (8 * k) 0 Ψ) *
              ((2 * Real.pi) * m ^ 2)⁻¹ ^ k) * ∏ e : pairsOf P, ((1 + ‖q e‖ ^ 2) ^ 4 : ℝ)⁻¹ := by
          refine integral_mono (integrable_freePairing_integrand hm P Φ).norm
            ((integrable_prod_decay_pairs P).const_mul _) fun q => ?_
          rw [norm_mul, norm_prod]
          have hprod_w : ∏ e : pairsOf P, ‖(euclidPropWeight m (q e) : ℂ)‖ ≤ ((2 * Real.pi) * m ^ 2)⁻¹ ^ k := by
            calc ∏ e : pairsOf P, ‖(euclidPropWeight m (q e) : ℂ)‖
                ≤ ∏ _ : pairsOf P, ((2 * Real.pi) * m ^ 2)⁻¹ :=
                  Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun e _ => by
                    rw [Complex.norm_real, Real.norm_of_nonneg (euclidPropWeight_pos hm _).le]
                    exact euclidPropWeight_le hm (q e)
              _ = ((2 * Real.pi) * m ^ 2)⁻¹ ^ k := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
          have hψ := schwartz_pairing_decay_bound P Ψ q
          have hnn1 : 0 ≤ ∏ e : pairsOf P, ‖(euclidPropWeight m (q e) : ℂ)‖ :=
            Finset.prod_nonneg fun _ _ => norm_nonneg _
          calc ‖Ψ (pairingMom P q)‖ * ∏ e : pairsOf P, ‖(euclidPropWeight m (q e) : ℂ)‖
              ≤ ((2 : ℝ) ^ (4 * k) * (SchwartzMap.seminorm ℂ 0 0 Ψ + SchwartzMap.seminorm ℂ (8 * k) 0 Ψ) *
                  ∏ e : pairsOf P, ((1 + ‖q e‖ ^ 2) ^ 4 : ℝ)⁻¹) * ((2 * Real.pi) * m ^ 2)⁻¹ ^ k := by gcongr
            _ = (2 : ℝ) ^ (4 * k) * (SchwartzMap.seminorm ℂ 0 0 Ψ + SchwartzMap.seminorm ℂ (8 * k) 0 Ψ) *
                  ((2 * Real.pi) * m ^ 2)⁻¹ ^ k * ∏ e : pairsOf P, ((1 + ‖q e‖ ^ 2) ^ 4 : ℝ)⁻¹ := by ring
      _ = C_k * (SchwartzMap.seminorm ℂ 0 0 Ψ + SchwartzMap.seminorm ℂ (8 * k) 0 Ψ) := by
          rw [integral_const_mul]; dsimp only [C_k, I_k]; ring
  have hcont : Continuous L := by
    refine continuous_of_continuousAt_zero L.toAddMonoidHom ?_
    rw [ContinuousAt, map_zero, Metric.tendsto_nhds]
    intro ε hε
    have hws := schwartz_withSeminorms ℂ (Fin n → Momentum) ℂ
    have h0 : Continuous fun Φ : SchwartzConfig n =>
        C_k * (SchwartzMap.seminorm ℂ 0 0 (euclidFourierCLE n Φ) +
          SchwartzMap.seminorm ℂ (8 * k) 0 (euclidFourierCLE n Φ)) :=
      continuous_const.mul
        (((hws.continuous_seminorm (0, 0)).comp (euclidFourierCLE n).continuous).add
          ((hws.continuous_seminorm (8 * k, 0)).comp (euclidFourierCLE n).continuous))
    have hmem : {Φ : SchwartzConfig n |
        C_k * (SchwartzMap.seminorm ℂ 0 0 (euclidFourierCLE n Φ) +
          SchwartzMap.seminorm ℂ (8 * k) 0 (euclidFourierCLE n Φ)) < ε} ∈ 𝓝 (0 : SchwartzConfig n) := by
      refine (isOpen_lt h0 continuous_const).mem_nhds ?_
      simp [hε]
    exact Filter.mem_of_superset hmem fun Φ hΦ => by
      change dist (L Φ) 0 < ε
      rw [dist_zero_right]
      exact (hbound Φ).trans_lt hΦ
  ⟨L, hcont⟩

/-- The `n`-point 4D free massive Euclidean scalar Schwinger tempered distribution (`m > 0`). -/
def freeEuclidSchwingerDist {m : ℝ} (hm : 0 < m) (n : ℕ) : SchwartzConfig n →L[ℂ] ℂ :=
  ∑ P : Pairing n, freePairingDist hm n P

lemma freeEuclidSchwingerDist_apply {m : ℝ} (hm : 0 < m) (n : ℕ) (Φ : SchwartzConfig n) :
    freeEuclidSchwingerDist hm n Φ =
      ∑ P : Pairing n,
        ∫ q : pairsOf P → Momentum,
          euclidFourierCLE n Φ (pairingMom P q) * ∏ e : pairsOf P, (euclidPropWeight m (q e) : ℂ) := by
  simp [freeEuclidSchwingerDist, freePairingDist]

/-! ### Section 2: Wick Factorization, `(E0)`, `(E0')`, `(E1)`, and `(E3)` -/

/-- Exact Wick product factorization on tensor products `prodSchwartz f`. -/
theorem freeEuclidSchwingerDist_prodSchwartz {m : ℝ} (hm : 0 < m) {n : ℕ} (f : Fin n → TestFn4D) :
    freeEuclidSchwingerDist hm n (prodSchwartz f) =
      ∑ P : Pairing n, ∏ e : pairsOf P, euclidProp2 hm (f e.1) (f (P.1 e.1)) := by
  rw [freeEuclidSchwingerDist_apply]
  refine Finset.sum_congr rfl fun P _ => ?_
  have hpt (q : pairsOf P → Momentum) :
      euclidFourierCLE n (prodSchwartz f) (pairingMom P q) * ∏ e : pairsOf P, (euclidPropWeight m (q e) : ℂ) =
        ∏ e : pairsOf P, (euclidFourier1 (f e.1) (q e) * euclidFourier1 (f (P.1 e.1)) (-q e) *
          (euclidPropWeight m (q e) : ℂ)) := by
    rw [euclidFourierCLE_prodSchwartz]
    have hfac : ∏ r : Fin n, euclidFourier1 (f r) (pairingMom P q r) =
        ∏ e : pairsOf P, (euclidFourier1 (f e.1) (q e) * euclidFourier1 (f (P.1 e.1)) (-q e)) := by
      rw [pairsOf_partition P, Finset.prod_union (pairsOf_disjoint P),
        Finset.prod_image (fun _ _ _ _ h => P.1.injective h), ← Finset.prod_mul_distrib]
      rw [← Finset.prod_coe_sort (pairsOf P)]
      refine Finset.prod_congr rfl fun e _ => ?_
      rw [pairingMom_mem P q e, pairingMom_partner P q e]
    rw [hfac, ← Finset.prod_mul_distrib]
  simp_rw [hpt]
  rw [volume_pi, MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun (e : pairsOf P) (p : Momentum) =>
      euclidFourier1 (f e.1) p * euclidFourier1 (f (P.1 e.1)) (-p) * (euclidPropWeight m p : ℂ))]
  rfl

/-- **(E0) Vacuum Normalization:** `S 0 (prodSchwartz Fin.elim0) = 1`. -/
theorem freeEuclidSchwingerDist_zero {m : ℝ} (hm : 0 < m) :
    freeEuclidSchwingerDist hm 0 (prodSchwartz Fin.elim0) = 1 := by
  rw [freeEuclidSchwingerDist_prodSchwartz]
  let P₀ : Pairing 0 := ⟨1, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  have huniq : ∀ P : Pairing 0, P = P₀ := fun P => Subtype.ext (Equiv.ext fun i => Fin.elim0 i)
  rw [Finset.sum_eq_single P₀ (fun P _ hne => absurd (huniq P) hne) (fun h => absurd (Finset.mem_univ P₀) h)]
  simp

/-- Exact 2-point evaluation `S 2 (prodSchwartz ![f, g]) = euclidProp2 hm f g`. -/
theorem freeEuclidSchwingerDist_two {m : ℝ} (hm : 0 < m) (f g : TestFn4D) :
    freeEuclidSchwingerDist hm 2 (prodSchwartz ![f, g]) = euclidProp2 hm f g := by
  rw [freeEuclidSchwingerDist_prodSchwartz]
  let P₀ : Pairing 2 := ⟨Equiv.swap 0 1,
    fun i => by fin_cases i <;> simp,
    fun i => by fin_cases i <;> decide⟩
  have huniq : ∀ P : Pairing 2, P = P₀ := fun P => Subtype.ext (Equiv.ext fun i => by
    have h0 : P.1 0 ≠ 0 := P.2.2 0
    have h1 : P.1 1 ≠ 1 := P.2.2 1
    have h0' : P.1 0 = 1 := by omega
    have h1' : P.1 1 = 0 := by omega
    fin_cases i
    · exact h0'
    · exact h1')
  rw [Finset.sum_eq_single P₀ (fun P _ hne => absurd (huniq P) hne) (fun h => absurd (Finset.mem_univ P₀) h)]
  have hpairs : pairsOf P₀ = {0} := by
    ext i; fin_cases i <;> simp [pairsOf, P₀]
  have hsub : (Finset.univ : Finset (pairsOf P₀)) = {⟨0, by simp [hpairs]⟩} := by
    ext ⟨i, hi⟩
    simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.mk.injEq, true_iff]
    rw [hpairs, Finset.mem_singleton] at hi; exact hi
  rw [hsub, Finset.prod_singleton]
  simp [P₀]

/-- **(E0') Exact OS 1975 Linear Growth Condition:** factorial constant bound with a single fixed
per-factor Schwartz seminorm order `s : ℕ` independent of `n`. -/
theorem freeEuclidSchwingerDist_linear_growth {m : ℝ} (hm : 0 < m) :
    ∃ (C₁ C₂ β : ℝ) (s : ℕ), 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ β ∧
      ∀ (n : ℕ) (f : Fin n → TestFn4D),
        ‖freeEuclidSchwingerDist hm n (prodSchwartz f)‖ ≤
          C₁ * C₂ ^ n * ((Nat.factorial n : ℝ) ^ β) *
            ∏ i : Fin n, ∑ p ∈ Finset.Iic s ×ˢ Finset.Iic s,
              SchwartzMap.seminorm ℂ p.1 p.2 (f i) := by
  obtain ⟨Cp, s, hCp, hbd⟩ := euclidProp2_bound_seminorm hm
  let C₂ : ℝ := max 1 Cp
  refine ⟨1, C₂, 1, s, zero_le_one, le_trans zero_le_one (le_max_left _ _), zero_le_one, fun n f => ?_⟩
  rw [freeEuclidSchwingerDist_prodSchwartz, Real.rpow_one, one_mul]
  let Sf : Fin n → ℝ := fun i =>
    ∑ p ∈ Finset.Iic s ×ˢ Finset.Iic s, SchwartzMap.seminorm ℂ p.1 p.2 (f i)
  have hSf_nn (i : Fin n) : 0 ≤ Sf i := Finset.sum_nonneg fun _ _ => apply_nonneg _ _
  have hP_bd (P : Pairing n) :
      ‖∏ e : pairsOf P, euclidProp2 hm (f e.1) (f (P.1 e.1))‖ ≤ C₂ ^ n * ∏ i : Fin n, Sf i := by
    rw [norm_prod]
    calc ∏ e : pairsOf P, ‖euclidProp2 hm (f e.1) (f (P.1 e.1))‖
        ≤ ∏ e : pairsOf P, (Cp * Sf e.1 * Sf (P.1 e.1)) :=
          Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun e _ => hbd (f e.1) (f (P.1 e.1))
      _ = Cp ^ (pairsOf P).card * ∏ e : pairsOf P, (Sf e.1 * Sf (P.1 e.1)) := by
          simp_rw [mul_assoc]
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe]
      _ = Cp ^ (pairsOf P).card * ∏ i : Fin n, Sf i := by
          congr 1
          rw [pairsOf_partition P, Finset.prod_union (pairsOf_disjoint P),
            Finset.prod_image (fun _ _ _ _ h => P.1.injective h), ← Finset.prod_mul_distrib,
            ← Finset.prod_coe_sort (pairsOf P)]
      _ ≤ C₂ ^ n * ∏ i : Fin n, Sf i := by
          have hcard_le : (pairsOf P).card ≤ n := by have := card_pairsOf_mul_two P; omega
          have hpow1 : Cp ^ (pairsOf P).card ≤ C₂ ^ (pairsOf P).card :=
            pow_le_pow_left₀ hCp (le_max_right 1 Cp) _
          have hpow2 : C₂ ^ (pairsOf P).card ≤ C₂ ^ n :=
            pow_le_pow_right₀ (le_max_left 1 Cp) hcard_le
          have hprod_nn : 0 ≤ ∏ i : Fin n, Sf i := Finset.prod_nonneg fun i _ => hSf_nn i
          exact mul_le_mul_of_nonneg_right (hpow1.trans hpow2) hprod_nn
  calc ‖∑ P : Pairing n, ∏ e : pairsOf P, euclidProp2 hm (f e.1) (f (P.1 e.1))‖
      ≤ ∑ P : Pairing n, ‖∏ e : pairsOf P, euclidProp2 hm (f e.1) (f (P.1 e.1))‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Pairing n, (C₂ ^ n * ∏ i : Fin n, Sf i) := Finset.sum_le_sum fun P _ => hP_bd P
    _ = (Fintype.card (Pairing n) : ℝ) * (C₂ ^ n * ∏ i : Fin n, Sf i) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (Nat.factorial n : ℝ) * (C₂ ^ n * ∏ i : Fin n, Sf i) := by
        have hle : (Fintype.card (Pairing n) : ℝ) ≤ (Nat.factorial n : ℝ) := by
          exact_mod_cast card_pairing_le_factorial n
        have hnn : 0 ≤ C₂ ^ n * ∏ i : Fin n, Sf i :=
          mul_nonneg (pow_nonneg (le_trans zero_le_one (le_max_left _ _)) _)
            (Finset.prod_nonneg fun i _ => hSf_nn i)
        exact mul_le_mul_of_nonneg_right hle hnn
    _ = C₂ ^ n * (Nat.factorial n : ℝ) * ∏ i : Fin n, Sf i := by ring

/-- **(E1a) 4D Euclidean Translation Invariance:** `S n (transConfigSchwartz n a Φ) = S n Φ`. -/
theorem freeEuclidSchwingerDist_trans_inv {m : ℝ} (hm : 0 < m) (n : ℕ) (a : Momentum)
    (Φ : SchwartzConfig n) :
    freeEuclidSchwingerDist hm n (transConfigSchwartz n a Φ) = freeEuclidSchwingerDist hm n Φ := by
  rw [freeEuclidSchwingerDist_apply, freeEuclidSchwingerDist_apply]
  refine Finset.sum_congr rfl fun P _ => integral_congr_ae (ae_of_all _ fun q => ?_)
  dsimp only
  rw [euclidFourierCLE_trans, pairingMom_sum_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]

/-- **(E1b) 4D `SO(4)` Rotational Invariance:** `S n (so4ConfigSchwartz n R Φ) = S n Φ`. -/
theorem freeEuclidSchwingerDist_so4_inv {m : ℝ} (hm : 0 < m) (n : ℕ) (R : SO4)
    (Φ : SchwartzConfig n) :
    freeEuclidSchwingerDist hm n (so4ConfigSchwartz n R Φ) = freeEuclidSchwingerDist hm n Φ := by
  rw [freeEuclidSchwingerDist_apply, freeEuclidSchwingerDist_apply]
  refine Finset.sum_congr rfl fun P _ => ?_
  let rotPairs : (pairsOf P → Momentum) ≃L[ℝ] (pairsOf P → Momentum) :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun q e => R.1 *ᵥ q e
        invFun := fun q e => R.1ᵀ *ᵥ q e
        map_add' := fun _ _ => funext fun _ => Matrix.mulVec_add _ _ _
        map_smul' := fun c q => funext fun e => Matrix.mulVec_smul R.1 c (q e)
        left_inv := fun q => funext fun e => (so4CLE R).left_inv (q e)
        right_inv := fun q => funext fun e => (so4CLE R).right_inv (q e) }
  let eMeas : (pairsOf P → Momentum) ≃ᵐ (pairsOf P → Momentum) :=
    rotPairs.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving eMeas volume volume := by
    have hmeas : Measurable eMeas := rotPairs.continuous.measurable
    refine ⟨hmeas, ?_⟩
    rw [volume_pi]; symm; refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
    have hpre : eMeas ⁻¹' Set.univ.pi s = Set.univ.pi fun e => so4CLE R ⁻¹' s e := by
      ext q; simp [eMeas, rotPairs, so4CLE]
    rw [hpre, Measure.pi_pi]
    exact Finset.prod_congr rfl fun e _ => (measurePreserving_so4CLE R).measure_preimage (hs e).nullMeasurableSet
  rw [← hmp.integral_comp' (g := fun q : pairsOf P → Momentum =>
    euclidFourierCLE n (so4ConfigSchwartz n R Φ) (pairingMom P q) *
      ∏ e : pairsOf P, (euclidPropWeight m (q e) : ℂ))]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  dsimp only
  have he : eMeas q = fun e => R.1 *ᵥ q e := rfl
  rw [he, euclidFourierCLE_so4]
  have hmom : (fun r : Fin n => R.1ᵀ *ᵥ pairingMom P (fun e => R.1 *ᵥ q e) r) = pairingMom P q := by
    funext r; unfold pairingMom
    split_ifs with hr
    · exact (so4CLE R).left_inv (q ⟨r, hr⟩)
    · rw [Matrix.mulVec_neg]
      exact congr_arg Neg.neg ((so4CLE R).left_inv _)
  rw [hmom]
  congr 1
  exact Finset.prod_congr rfl fun e _ => by rw [euclidPropWeight_so4]

/-- **(E3) Full Permutation Symmetry:** `S n (permConfigSchwartz n σ Φ) = S n Φ`. -/
theorem freeEuclidSchwingerDist_perm_inv {m : ℝ} (hm : 0 < m) (n : ℕ) (σ : Equiv.Perm (Fin n))
    (Φ : SchwartzConfig n) :
    freeEuclidSchwingerDist hm n (permConfigSchwartz n σ Φ) = freeEuclidSchwingerDist hm n Φ := by
  rw [freeEuclidSchwingerDist_apply, freeEuclidSchwingerDist_apply]
  rw [← Equiv.sum_comp (conjPairing σ) fun P' : Pairing n =>
    ∫ q : pairsOf P' → Momentum,
      euclidFourierCLE n Φ (pairingMom P' q) * ∏ e : pairsOf P', (euclidPropWeight m (q e) : ℂ)]
  refine Finset.sum_congr rfl fun P _ => ?_
  let P' : Pairing n := conjPairing σ P
  have hP'_apply (r : Fin n) : P'.1 r = σ.symm (P.1 (σ r)) := rfl
  let mapToP (e' : pairsOf P') : pairsOf P :=
    if h : σ e'.1 ∈ pairsOf P then ⟨σ e'.1, h⟩
    else ⟨P.1 (σ e'.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hnot : ¬ σ e'.1 < P.1 (σ e'.1) := fun hlt => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      rw [P.2.1]; exact (pairing_either_lt P (σ e'.1)).resolve_left hnot⟩⟩
  let mapToP' (e : pairsOf P) : pairsOf P' :=
    if h : σ.symm e.1 ∈ pairsOf P' then ⟨σ.symm e.1, h⟩
    else ⟨P'.1 (σ.symm e.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      have hnot : ¬ σ.symm e.1 < P'.1 (σ.symm e.1) := fun hlt => h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      rw [P'.2.1]; exact (pairing_either_lt P' (σ.symm e.1)).resolve_left hnot⟩⟩
  let hpairEquiv : pairsOf P' ≃ pairsOf P :=
    { toFun := mapToP
      invFun := mapToP'
      left_inv := fun e' => Subtype.ext (by
        dsimp only [mapToP, mapToP']
        split_ifs with h1 h2 h3
        · simp
        · exact absurd (by simp [e'.2]) h2
        · have hEq : σ.symm (P.1 (σ e'.1)) = P'.1 e'.1 := rfl
          rw [hEq] at h3
          exfalso; exact Finset.disjoint_left.mp (pairsOf_disjoint P') h3 (Finset.mem_image_of_mem P'.1 e'.2)
        · change P'.1 (P'.1 e'.1) = e'.1; exact P'.2.1 e'.1)
      right_inv := fun e => Subtype.ext (by
        dsimp only [mapToP, mapToP']
        split_ifs with h1 h2 h3
        · simp
        · exact absurd (by simp [e.2]) h2
        · have hEq : σ (P'.1 (σ.symm e.1)) = P.1 e.1 := by simp [hP'_apply]
          rw [hEq] at h3
          exfalso; exact Finset.disjoint_left.mp (pairsOf_disjoint P) h3 (Finset.mem_image_of_mem P.1 e.2)
        · change P.1 (σ (P'.1 (σ.symm e.1))) = e.1
          simp [hP'_apply, P.2.1]) }
  let sgn (e' : pairsOf P') : ℝ := if σ e'.1 ∈ pairsOf P then 1 else -1
  let eMom : (pairsOf P' → Momentum) ≃ᵐ (pairsOf P → Momentum) :=
    { toFun := fun q' e => sgn (hpairEquiv.symm e) • q' (hpairEquiv.symm e)
      invFun := fun q e' => sgn e' • q (hpairEquiv e')
      left_inv := fun q' => funext fun e' => by
        simp only [Equiv.symm_apply_apply, smul_smul]
        have hs : sgn e' * sgn e' = 1 := by dsimp only [sgn]; split_ifs <;> ring
        rw [hs, one_smul]
      right_inv := fun q => funext fun e => by
        simp only [Equiv.apply_symm_apply, smul_smul]
        have hs : sgn (hpairEquiv.symm e) * sgn (hpairEquiv.symm e) = 1 := by
          dsimp only [sgn]; split_ifs <;> ring
        rw [hs, one_smul]
      measurable_toFun := measurable_pi_lambda _ fun e =>
        measurable_const.smul (measurable_pi_apply (hpairEquiv.symm e))
      measurable_invFun := measurable_pi_lambda _ fun e' =>
        measurable_const.smul (measurable_pi_apply (hpairEquiv e')) }
  have hmp : MeasurePreserving eMom volume volume := by
    refine ⟨eMom.measurable, ?_⟩
    rw [volume_pi]; symm; refine Measure.pi_eq fun s hs => ?_
    rw [Measure.map_apply eMom.measurable (MeasurableSet.univ_pi hs)]
    have hpre : eMom ⁻¹' Set.univ.pi s =
        Set.univ.pi fun e' => (fun p : Momentum => sgn e' • p) ⁻¹' s (hpairEquiv e') := by
      ext q'; simp only [Set.mem_preimage, Set.mem_univ_pi, eMom, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
      exact ⟨fun h e' => by simpa using h (hpairEquiv e'), fun h e => by simpa using h (hpairEquiv.symm e)⟩
    rw [hpre, Measure.pi_pi]
    have hstep (e' : pairsOf P') :
        volume ((fun p : Momentum => sgn e' • p) ⁻¹' s (hpairEquiv e')) = volume (s (hpairEquiv e')) := by
      dsimp only [sgn]; split_ifs
      · simp
      · have hneg : (fun p : Momentum => (-1 : ℝ) • p) = Neg.neg := funext fun p => neg_one_smul ℝ p
        rw [hneg]
        exact (Measure.measurePreserving_neg (volume : Measure Momentum)).measure_preimage
          (hs (hpairEquiv e')).nullMeasurableSet
    simp_rw [hstep]
    exact Equiv.prod_comp hpairEquiv fun e => volume (s e)
  rw [← hmp.integral_comp' (g := fun q : pairsOf P → Momentum =>
    euclidFourierCLE n (permConfigSchwartz n σ Φ) (pairingMom P q) *
      ∏ e : pairsOf P, (euclidPropWeight m (q e) : ℂ))]
  refine integral_congr_ae (ae_of_all _ fun q' => ?_)
  dsimp only
  rw [euclidFourierCLE_perm]
  have hmom : (fun k : Fin n => pairingMom P (eMom q') (σ k)) = pairingMom P' q' := by
    funext k
    by_cases hk : k ∈ pairsOf P'
    · let e' : pairsOf P' := ⟨k, hk⟩
      rw [pairingMom_mem P' q' e']
      by_cases hσ : σ k ∈ pairsOf P
      · have he : hpairEquiv e' = ⟨σ k, hσ⟩ := Subtype.ext (by simp [hpairEquiv, mapToP, e', hσ])
        rw [pairingMom_mem P (eMom q') ⟨σ k, hσ⟩]
        change sgn (hpairEquiv.symm ⟨σ k, hσ⟩) • q' (hpairEquiv.symm ⟨σ k, hσ⟩) = q' e'
        rw [← he, Equiv.symm_apply_apply]; simp [sgn, e', hσ]
      · have hpartner : P.1 (σ k) ∈ pairsOf P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hnot : ¬ σ k < P.1 (σ k) := fun hlt => hσ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
          rw [P.2.1]; exact (pairing_either_lt P (σ k)).resolve_left hnot⟩
        have he : hpairEquiv e' = ⟨P.1 (σ k), hpartner⟩ :=
          Subtype.ext (by simp [hpairEquiv, mapToP, e', hσ])
        have hEq : σ k = P.1 (P.1 (σ k)) := (P.2.1 (σ k)).symm
        conv_lhs => rw [hEq]
        rw [pairingMom_partner P (eMom q') ⟨P.1 (σ k), hpartner⟩]
        change -(sgn (hpairEquiv.symm ⟨P.1 (σ k), hpartner⟩) • q' (hpairEquiv.symm ⟨P.1 (σ k), hpartner⟩)) = q' e'
        rw [← he, Equiv.symm_apply_apply]; simp [sgn, e', hσ]
    · have hp_mem : P'.1 k ∈ pairsOf P' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hnot : ¬ k < P'.1 k := fun hlt => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        rw [P'.2.1]; exact (pairing_either_lt P' k).resolve_left hnot⟩
      let e' : pairsOf P' := ⟨P'.1 k, hp_mem⟩
      have hk_eq : k = P'.1 e'.1 := (P'.2.1 k).symm
      conv_rhs => rw [hk_eq]
      rw [pairingMom_partner P' q' e']
      have hσk : σ k = P.1 (σ e'.1) := by dsimp only [e']; simp [hP'_apply, P.2.1]
      rw [hσk]
      by_cases hσ : σ e'.1 ∈ pairsOf P
      · have he : hpairEquiv e' = ⟨σ e'.1, hσ⟩ := Subtype.ext (by simp [hpairEquiv, mapToP, hσ])
        rw [pairingMom_partner P (eMom q') ⟨σ e'.1, hσ⟩]
        change -(sgn (hpairEquiv.symm ⟨σ e'.1, hσ⟩) • q' (hpairEquiv.symm ⟨σ e'.1, hσ⟩)) = -q' e'
        rw [← he, Equiv.symm_apply_apply]; simp [sgn, hσ]
      · have hpartner : P.1 (σ e'.1) ∈ pairsOf P := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hnot : ¬ σ e'.1 < P.1 (σ e'.1) := fun hlt => hσ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
          rw [P.2.1]; exact (pairing_either_lt P (σ e'.1)).resolve_left hnot⟩
        have he : hpairEquiv e' = ⟨P.1 (σ e'.1), hpartner⟩ :=
          Subtype.ext (by simp [hpairEquiv, mapToP, hσ])
        rw [pairingMom_mem P (eMom q') ⟨P.1 (σ e'.1), hpartner⟩]
        change sgn (hpairEquiv.symm ⟨P.1 (σ e'.1), hpartner⟩) • q' (hpairEquiv.symm ⟨P.1 (σ e'.1), hpartner⟩) = -q' e'
        rw [← he, Equiv.symm_apply_apply]; simp [sgn, hσ]
  rw [hmom]
  congr 1
  rw [← Equiv.prod_comp hpairEquiv fun e : pairsOf P => (euclidPropWeight m (eMom q' e) : ℂ)]
  refine Finset.prod_congr rfl fun e' _ => ?_
  change (euclidPropWeight m (sgn (hpairEquiv.symm (hpairEquiv e')) • q' (hpairEquiv.symm (hpairEquiv e'))) : ℂ) = _
  rw [Equiv.symm_apply_apply]
  dsimp only [sgn]; split_ifs
  · simp
  · rw [neg_one_smul, euclidPropWeight_neg]

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
