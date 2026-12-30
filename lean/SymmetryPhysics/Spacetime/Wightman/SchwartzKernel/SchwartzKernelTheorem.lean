/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.SchwartzKernel.SchwartzTensorExpansion
import SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder.SchwartzFrechet

/-!
# Multilinear Schwartz Kernel Theorem on `TestFn4D`

Proves the unconditional multilinear Schwartz Kernel Theorem on 4D Schwartz space
`TestFn4D = 𝓢(ℝ⁴, ℂ)`:

1. **Multilinear Schwartz Kernel Theorem (`schwartz_kernel_theorem_4d`, `schwartzKernelDist`):**
   For every `n : ℕ` and every separately continuous `n`-linear functional
   `B : MultilinearMap ℂ (fun _ : Fin n => TestFn4D) ℂ` (with no density, measure, or joint
   growth hypotheses — joint continuity is derived automatically from `BarrelledSpace ℂ TestFn4D`),
   there exists a unique tempered distribution `W : SchwartzConfig n →L[ℂ] ℂ` satisfying
   `∀ f : Fin n → TestFn4D, W (prodSchwartz f) = B f`.
2. **Concrete Non-Vacuous Sanity Check (`diagDelta_kernel_check`):**
   Instantiates `schwartz_kernel_theorem_4d` on the bilinear diagonal pairing
   `B(f, g) = ∫ x, f x * g x`, identifying its unique kernel distribution with `F ↦ ∫ x, F ![x, x]`
   and verifying non-vanishing on `![gaussChi0, gaussChi0]`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.SchwartzKernel

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
open Filter Topology Metric Complex MeasureTheory

noncomputable section

/-! ### Section 1: Exhausting Boxes on the Lattice Index Space -/

private def lat4Box (N : ℕ) : Finset Lat4 :=
  Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-(N : ℤ)) (N : ℤ)

private lemma mem_lat4Box_iff {N : ℕ} {k : Lat4} :
    k ∈ lat4Box N ↔ ∀ μ : Fin 4, -(N : ℤ) ≤ k μ ∧ k μ ≤ (N : ℤ) := by
  simp [lat4Box, Fintype.mem_piFinset, Finset.mem_Icc]

private def pairLat4Box (N : ℕ) : Finset (Lat4 × Lat4) :=
  lat4Box N ×ˢ lat4Box N

private def configPairBox (n N : ℕ) : Finset ((Fin n → Lat4) × (Fin n → Lat4)) :=
  (Fintype.piFinset fun _ : Fin n => lat4Box N) ×ˢ (Fintype.piFinset fun _ : Fin n => lat4Box N)

private lemma tendsto_pairLat4Box_atTop :
    Tendsto pairLat4Box atTop (atTop : Filter (Finset (Lat4 × Lat4))) := by
  rw [Filter.tendsto_atTop_atTop]
  intro s
  let M : ℕ := s.sup fun p =>
    max (Finset.univ.sup fun μ : Fin 4 => (p.1 μ).natAbs)
        (Finset.univ.sup fun μ : Fin 4 => (p.2 μ).natAbs)
  refine ⟨M, fun N hN p hp => ?_⟩
  have hle : max (Finset.univ.sup fun μ : Fin 4 => (p.1 μ).natAbs)
      (Finset.univ.sup fun μ : Fin 4 => (p.2 μ).natAbs) ≤ N :=
    (Finset.le_sup (f := fun q : Lat4 × Lat4 =>
      max (Finset.univ.sup fun μ : Fin 4 => (q.1 μ).natAbs)
          (Finset.univ.sup fun μ : Fin 4 => (q.2 μ).natAbs)) hp).trans hN
  rw [pairLat4Box, Finset.mem_product, mem_lat4Box_iff, mem_lat4Box_iff]
  constructor
  · intro μ
    have h1 : (p.1 μ).natAbs ≤ N :=
      (Finset.le_sup (f := fun ν : Fin 4 => (p.1 ν).natAbs) (Finset.mem_univ μ)).trans ((le_max_left _ _).trans hle)
    omega
  · intro μ
    have h1 : (p.2 μ).natAbs ≤ N :=
      (Finset.le_sup (f := fun ν : Fin 4 => (p.2 ν).natAbs) (Finset.mem_univ μ)).trans ((le_max_right _ _).trans hle)
    omega

private lemma tendsto_configPairBox_atTop (n : ℕ) :
    Tendsto (configPairBox n) atTop (atTop : Filter (Finset ((Fin n → Lat4) × (Fin n → Lat4)))) := by
  rw [Filter.tendsto_atTop_atTop]
  intro s
  let M : ℕ := s.sup fun KM =>
    max (Finset.univ.sup fun j : Fin n => Finset.univ.sup fun μ : Fin 4 => (KM.1 j μ).natAbs)
        (Finset.univ.sup fun j : Fin n => Finset.univ.sup fun μ : Fin 4 => (KM.2 j μ).natAbs)
  refine ⟨M, fun N hN KM hKM => ?_⟩
  have hle : max (Finset.univ.sup fun j : Fin n => Finset.univ.sup fun μ : Fin 4 => (KM.1 j μ).natAbs)
      (Finset.univ.sup fun j : Fin n => Finset.univ.sup fun μ : Fin 4 => (KM.2 j μ).natAbs) ≤ N :=
    (Finset.le_sup (f := fun P : (Fin n → Lat4) × (Fin n → Lat4) =>
      max (Finset.univ.sup fun j : Fin n => Finset.univ.sup fun μ : Fin 4 => (P.1 j μ).natAbs)
          (Finset.univ.sup fun j : Fin n => Finset.univ.sup fun μ : Fin 4 => (P.2 j μ).natAbs)) hKM).trans hN
  rw [configPairBox, Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
  constructor
  · intro j; rw [mem_lat4Box_iff]; intro μ
    have h1 : (KM.1 j μ).natAbs ≤ N :=
      ((Finset.le_sup (f := fun ν : Fin 4 => (KM.1 j ν).natAbs) (Finset.mem_univ μ)).trans
        (Finset.le_sup (f := fun k : Fin n => Finset.univ.sup fun ν : Fin 4 => (KM.1 k ν).natAbs) (Finset.mem_univ j))).trans
        ((le_max_left _ _).trans hle)
    omega
  · intro j; rw [mem_lat4Box_iff]; intro μ
    have h1 : (KM.2 j μ).natAbs ≤ N :=
      ((Finset.le_sup (f := fun ν : Fin 4 => (KM.2 j ν).natAbs) (Finset.mem_univ μ)).trans
        (Finset.le_sup (f := fun k : Fin n => Finset.univ.sup fun ν : Fin 4 => (KM.2 k ν).natAbs) (Finset.mem_univ j))).trans
        ((le_max_right _ _).trans hle)
    omega

/-! ### Section 2: Construction and Uniqueness of the Schwartz Kernel Distribution -/

private lemma bound_multilinear_on_fourierBox {n : ℕ}
    (B : MultilinearMap ℂ (fun _ : Fin n => TestFn4D) ℂ)
    {s : Finset (ℕ × ℕ)} {C_B : ℝ} (hCB_nn : 0 ≤ C_B)
    (hB_bd : ∀ f : Fin n → TestFn4D,
      ‖B f‖ ≤ C_B * ∏ j : Fin n, (s.sup (schwartzSeminormFamily ℂ Momentum ℂ)) (f j)) :
    ∃ (a b : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ K M : Fin n → Lat4,
      ‖B (fun j => fourierBoxTestFn (K j) (M j))‖ ≤
        C * ((∏ j : Fin n, ∏ μ : Fin 4, (1 + |(K j μ : ℝ)|) ^ a) *
             (∏ j : Fin n, ∏ μ : Fin 4, (1 + |(M j μ : ℝ)|) ^ b)) := by
  let a : ℕ := s.sup Prod.fst
  let b : ℕ := s.sup Prod.snd
  choose Ckm hCkm_nn hCkm using fun km : ℕ × ℕ => seminorm_fourierBoxTestFn_le km.1 km.2
  let Cs : ℝ := ∑ km ∈ s, Ckm km
  have hCs_nn : 0 ≤ Cs := Finset.sum_nonneg fun km _ => hCkm_nn km
  refine ⟨a, b, C_B * Cs ^ n, by positivity, fun K M => ?_⟩
  refine (hB_bd _).trans ?_
  have hsup_le (j : Fin n) :
      (s.sup (schwartzSeminormFamily ℂ Momentum ℂ)) (fourierBoxTestFn (K j) (M j)) ≤
        Cs * ((∏ μ : Fin 4, (1 + |(K j μ : ℝ)|) ^ a) * (∏ μ : Fin 4, (1 + |(M j μ : ℝ)|) ^ b)) := by
    have hsum_dom : ∀ (t : Finset (ℕ × ℕ)) (h : TestFn4D),
        (t.sup (schwartzSeminormFamily ℂ Momentum ℂ)) h ≤
          ∑ km ∈ t, SchwartzMap.seminorm ℂ km.1 km.2 h := by
      intro t h
      induction t using Finset.induction_on with
      | empty => simp
      | insert x t hx ih =>
        rw [Finset.sup_insert, Finset.sum_insert hx, Seminorm.sup_apply]
        exact max_le (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => apply_nonneg _ _))
          (ih.trans (le_add_of_nonneg_left (apply_nonneg _ _)))
    refine (hsum_dom s _).trans ?_
    dsimp only [Cs]; rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun km hkm => (hCkm km (K j) (M j)).trans ?_
    have ha_le : km.1 ≤ a := Finset.le_sup (f := Prod.fst) hkm
    have hb_le : km.2 ≤ b := Finset.le_sup (f := Prod.snd) hkm
    have hK_le : (1 + ‖K j‖) ^ km.1 ≤ ∏ μ : Fin 4, (1 + |(K j μ : ℝ)|) ^ a := by
      rw [Finset.prod_pow]
      exact (pow_le_pow_right₀ (by linarith [norm_nonneg (K j)]) ha_le).trans
        (pow_le_pow_left₀ (by positivity) (one_add_norm_lat4_le_prod (K j)) a)
    have hM_le : (1 + ‖M j‖) ^ km.2 ≤ ∏ μ : Fin 4, (1 + |(M j μ : ℝ)|) ^ b := by
      rw [Finset.prod_pow]
      exact (pow_le_pow_right₀ (by linarith [norm_nonneg (M j)]) hb_le).trans
        (pow_le_pow_left₀ (by positivity) (one_add_norm_lat4_le_prod (M j)) b)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul hK_le hM_le (by positivity) (Finset.prod_nonneg fun _ _ => by positivity))
      (hCkm_nn km)
  calc C_B * ∏ j : Fin n, (s.sup (schwartzSeminormFamily ℂ Momentum ℂ)) (fourierBoxTestFn (K j) (M j))
      ≤ C_B * ∏ j : Fin n,
          (Cs * ((∏ μ : Fin 4, (1 + |(K j μ : ℝ)|) ^ a) * (∏ μ : Fin 4, (1 + |(M j μ : ℝ)|) ^ b))) :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_prod (fun _ _ => apply_nonneg _ _) fun j _ => hsup_le j) hCB_nn
    _ = C_B * Cs ^ n * ((∏ j : Fin n, ∏ μ : Fin 4, (1 + |(K j μ : ℝ)|) ^ a) *
                        (∏ j : Fin n, ∏ μ : Fin 4, (1 + |(M j μ : ℝ)|) ^ b)) := by
        simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring

private lemma summable_kernel_series {n : ℕ}
    (B : MultilinearMap ℂ (fun _ : Fin n => TestFn4D) ℂ)
    (hsep : ∀ (k : Fin n) (f : Fin n → TestFn4D), Continuous fun g : TestFn4D => B (Function.update f k g)) :
    ∃ (P Q : ℕ) (C_tot : ℝ), 0 ≤ C_tot ∧
      (∀ F : SchwartzConfig n, Summable (fun KM : (Fin n → Lat4) × (Fin n → Lat4) =>
        boxFourierCoeff n F KM.1 KM.2 * B (fun j => fourierBoxTestFn (KM.1 j) (KM.2 j)))) ∧
      ∀ F : SchwartzConfig n,
        ‖∑' KM : (Fin n → Lat4) × (Fin n → Lat4),
          boxFourierCoeff n F KM.1 KM.2 * B (fun j => fourierBoxTestFn (KM.1 j) (KM.2 j))‖ ≤
        C_tot * ∑ r ∈ Finset.range (Q + 1),
          (SchwartzMap.seminorm ℂ 0 r F + SchwartzMap.seminorm ℂ P r F) := by
  obtain ⟨⟨s, C_B, hCB_nn, hB_bd⟩, _⟩ := joint_seminorm_bound_of_separately_continuous B hsep
  obtain ⟨a, b, C_bas, hCbas_nn, hbas⟩ := bound_multilinear_on_fourierBox B hCB_nn hB_bd
  obtain ⟨C_dec, hCdec_nn, hdec⟩ := boxFourierCoeff_rapid_decay n (a + 2) (b + 2)
  let w : (Fin n → Lat4) × (Fin n → Lat4) → ℝ := fun KM =>
    (∏ j : Fin n, ∏ μ : Fin 4, ((1 + |(KM.1 j μ : ℝ)|) ^ 2)⁻¹) *
    (∏ j : Fin n, ∏ μ : Fin 4, ((1 + |(KM.2 j μ : ℝ)|) ^ 2)⁻¹)
  have hw_summ : Summable w := summable_configLat_inv_sq n
  set S_lat : ℝ := ∑' KM, w KM
  have hSlat_nn : 0 ≤ S_lat := tsum_nonneg fun _ =>
    mul_nonneg (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
      (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
  let cF : SchwartzConfig n → ℝ := fun F =>
    C_bas * C_dec * ∑ r ∈ Finset.range (n * 4 * (b + 2) + 1),
      (SchwartzMap.seminorm ℂ 0 r F + SchwartzMap.seminorm ℂ (n * 4 * (a + 2)) r F)
  have hterm_bd (F : SchwartzConfig n) (KM : (Fin n → Lat4) × (Fin n → Lat4)) :
      ‖boxFourierCoeff n F KM.1 KM.2 * B (fun j => fourierBoxTestFn (KM.1 j) (KM.2 j))‖ ≤
        cF F * w KM := by
    rw [norm_mul]
    set SF : ℝ := ∑ r ∈ Finset.range (n * 4 * (b + 2) + 1),
      (SchwartzMap.seminorm ℂ 0 r F + SchwartzMap.seminorm ℂ (n * 4 * (a + 2)) r F)
    have h1 := hbas KM.1 KM.2
    have h2 := hdec F KM.1 KM.2
    have hposK : 0 < ∏ j : Fin n, ∏ μ : Fin 4, (1 + |(KM.1 j μ : ℝ)|) ^ 2 :=
      Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => by positivity
    have hposM : 0 < ∏ j : Fin n, ∏ μ : Fin 4, (1 + |(KM.2 j μ : ℝ)|) ^ 2 :=
      Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => by positivity
    have hrew : (∏ j : Fin n, ∏ μ : Fin 4, (1 + |(KM.1 j μ : ℝ)|) ^ (a + 2) * (1 + |(KM.2 j μ : ℝ)|) ^ (b + 2)) =
        ((∏ j : Fin n, ∏ μ : Fin 4, (1 + |(KM.1 j μ : ℝ)|) ^ a) *
         (∏ j : Fin n, ∏ μ : Fin 4, (1 + |(KM.2 j μ : ℝ)|) ^ b)) *
        ((∏ j : Fin n, ∏ μ : Fin 4, (1 + |(KM.1 j μ : ℝ)|) ^ 2) *
         (∏ j : Fin n, ∏ μ : Fin 4, (1 + |(KM.2 j μ : ℝ)|) ^ 2)) := by
      simp_rw [pow_add, Finset.prod_mul_distrib]; ring
    rw [hrew] at h2
    have hprod_le : ‖boxFourierCoeff n F KM.1 KM.2‖ *
        ((∏ j : Fin n, ∏ μ : Fin 4, (1 + |(KM.1 j μ : ℝ)|) ^ a) *
         (∏ j : Fin n, ∏ μ : Fin 4, (1 + |(KM.2 j μ : ℝ)|) ^ b)) ≤
        (C_dec * SF) * w KM := by
      change _ ≤ (C_dec * SF) * ((∏ j : Fin n, ∏ μ : Fin 4, ((1 + |(KM.1 j μ : ℝ)|) ^ 2)⁻¹) *
                        (∏ j : Fin n, ∏ μ : Fin 4, ((1 + |(KM.2 j μ : ℝ)|) ^ 2)⁻¹))
      simp_rw [Finset.prod_inv_distrib]
      rw [← mul_inv, ← div_eq_mul_inv, le_div_iff₀ (mul_pos hposK hposM)]
      linarith [h2]
    calc ‖boxFourierCoeff n F KM.1 KM.2‖ * ‖B (fun j => fourierBoxTestFn (KM.1 j) (KM.2 j))‖
        ≤ ‖boxFourierCoeff n F KM.1 KM.2‖ *
            (C_bas * ((∏ j : Fin n, ∏ μ : Fin 4, (1 + |(KM.1 j μ : ℝ)|) ^ a) *
                      (∏ j : Fin n, ∏ μ : Fin 4, (1 + |(KM.2 j μ : ℝ)|) ^ b))) :=
          mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
      _ = C_bas * (‖boxFourierCoeff n F KM.1 KM.2‖ *
            ((∏ j : Fin n, ∏ μ : Fin 4, (1 + |(KM.1 j μ : ℝ)|) ^ a) *
             (∏ j : Fin n, ∏ μ : Fin 4, (1 + |(KM.2 j μ : ℝ)|) ^ b))) := by ring
      _ ≤ C_bas * ((C_dec * SF) * w KM) :=
          mul_le_mul_of_nonneg_left hprod_le hCbas_nn
      _ = cF F * w KM := by dsimp only [cF, SF]; ring
  refine ⟨n * 4 * (a + 2), n * 4 * (b + 2), C_bas * C_dec * S_lat, by positivity, fun F => ?_, fun F => ?_⟩
  · exact Summable.of_norm_bounded (g := fun KM => cF F * w KM) (hw_summ.mul_left (cF F)) (hterm_bd F)
  · have hsumm_norm : Summable (fun KM : (Fin n → Lat4) × (Fin n → Lat4) =>
        ‖boxFourierCoeff n F KM.1 KM.2 * B (fun j => fourierBoxTestFn (KM.1 j) (KM.2 j))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (hterm_bd F) (hw_summ.mul_left (cF F))
    calc ‖∑' KM : (Fin n → Lat4) × (Fin n → Lat4),
            boxFourierCoeff n F KM.1 KM.2 * B (fun j => fourierBoxTestFn (KM.1 j) (KM.2 j))‖
        ≤ ∑' KM : (Fin n → Lat4) × (Fin n → Lat4),
            ‖boxFourierCoeff n F KM.1 KM.2 * B (fun j => fourierBoxTestFn (KM.1 j) (KM.2 j))‖ :=
          norm_tsum_le_tsum_norm hsumm_norm
      _ ≤ ∑' KM : (Fin n → Lat4) × (Fin n → Lat4), cF F * w KM :=
          Summable.tsum_le_tsum (hterm_bd F) hsumm_norm (hw_summ.mul_left (cF F))
      _ = C_bas * C_dec * S_lat * ∑ r ∈ Finset.range (n * 4 * (b + 2) + 1),
            (SchwartzMap.seminorm ℂ 0 r F + SchwartzMap.seminorm ℂ (n * 4 * (a + 2)) r F) := by
          rw [tsum_mul_left]; dsimp only [cF, S_lat]; ring

/-- Explicit tempered distribution `W : SchwartzConfig n →L[ℂ] ℂ` constructed from a separately
continuous `n`-linear functional `B : MultilinearMap ℂ (fun _ : Fin n => TestFn4D) ℂ` via the
periodic-box Fourier expansion. -/
def schwartzKernelDist {n : ℕ}
    (B : MultilinearMap ℂ (fun _ : Fin n => TestFn4D) ℂ)
    (hsep : ∀ (k : Fin n) (f : Fin n → TestFn4D), Continuous fun g : TestFn4D => B (Function.update f k g)) :
    SchwartzConfig n →L[ℂ] ℂ :=
  let L : SchwartzConfig n →ₗ[ℂ] ℂ :=
    { toFun := fun F => ∑' KM : (Fin n → Lat4) × (Fin n → Lat4),
        boxFourierCoeff n F KM.1 KM.2 * B (fun j => fourierBoxTestFn (KM.1 j) (KM.2 j))
      map_add' := fun F G => by
        obtain ⟨_, _, _, _, hsumm, _⟩ := summable_kernel_series B hsep
        simp_rw [boxFourierCoeff_add, add_mul]
        exact (hsumm F).tsum_add (hsumm G)
      map_smul' := fun c F => by
        simp only [RingHom.id_apply, smul_eq_mul, boxFourierCoeff_smul, mul_assoc]
        exact tsum_mul_left }
  { toLinearMap := L
    cont := by
      obtain ⟨P, Q, C_tot, hC_nn, _, hbd⟩ := summable_kernel_series B hsep
      let S_idx : Finset (ℕ × ℕ) :=
        (Finset.range (Q + 1)).image (fun r => (0, r)) ∪
        (Finset.range (Q + 1)).image (fun r => (P, r))
      let M_c : NNReal := ⟨C_tot * (2 * (Q + 1 : ℕ) : ℝ), by positivity⟩
      refine WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℂ (Fin n → Momentum) ℂ)
        (norm_withSeminorms ℂ ℂ) L fun _ => ⟨S_idx, M_c, Seminorm.le_def.mpr fun F => ?_⟩
      simp only [Seminorm.comp_apply, coe_normSeminorm, smul_apply, NNReal.smul_def, smul_eq_mul]
      refine (hbd F).trans ?_
      have hterm (r : ℕ) (hr : r ∈ Finset.range (Q + 1)) :
          SchwartzMap.seminorm ℂ 0 r F + SchwartzMap.seminorm ℂ P r F ≤
            2 * (S_idx.sup (schwartzSeminormFamily ℂ (Fin n → Momentum) ℂ)) F := by
        have h1 : SchwartzMap.seminorm ℂ 0 r F ≤ (S_idx.sup (schwartzSeminormFamily ℂ (Fin n → Momentum) ℂ)) F :=
          Seminorm.le_def.mp (Finset.le_sup (s := S_idx) (f := schwartzSeminormFamily ℂ (Fin n → Momentum) ℂ)
            (b := (0, r)) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hr))) F
        have h2 : SchwartzMap.seminorm ℂ P r F ≤ (S_idx.sup (schwartzSeminormFamily ℂ (Fin n → Momentum) ℂ)) F :=
          Seminorm.le_def.mp (Finset.le_sup (s := S_idx) (f := schwartzSeminormFamily ℂ (Fin n → Momentum) ℂ)
            (b := (P, r)) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hr))) F
        linarith
      calc C_tot * ∑ r ∈ Finset.range (Q + 1), (SchwartzMap.seminorm ℂ 0 r F + SchwartzMap.seminorm ℂ P r F)
          ≤ C_tot * ∑ _r ∈ Finset.range (Q + 1),
              (2 * (S_idx.sup (schwartzSeminormFamily ℂ (Fin n → Momentum) ℂ)) F) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hC_nn
        _ = (M_c : ℝ) * (S_idx.sup (schwartzSeminormFamily ℂ (Fin n → Momentum) ℂ)) F := by
            change _ = (C_tot * (2 * (Q + 1 : ℕ) : ℝ)) * _
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring }

lemma schwartzKernelDist_prodSchwartz {n : ℕ}
    (B : MultilinearMap ℂ (fun _ : Fin n => TestFn4D) ℂ)
    (hsep : ∀ (k : Fin n) (f : Fin n → TestFn4D), Continuous fun g : TestFn4D => B (Function.update f k g))
    (f : Fin n → TestFn4D) :
    schwartzKernelDist B hsep (prodSchwartz f) = B f := by
  obtain ⟨_, hB_cont⟩ := joint_seminorm_bound_of_separately_continuous B hsep
  obtain ⟨_, _, _, _, hsumm, _⟩ := summable_kernel_series B hsep
  let approx : ℕ → Fin n → TestFn4D := fun N j =>
    ∑ km ∈ pairLat4Box N, boxFourierCoeff1D (f j) km.1 km.2 • fourierBoxTestFn km.1 km.2
  have happrox_tend : Tendsto approx atTop (𝓝 f) :=
    tendsto_pi_nhds.mpr fun j => (hasSum_testFn4D_box_expansion (f j)).comp tendsto_pairLat4Box_atTop
  have hB_tend : Tendsto (fun N => B (approx N)) atTop (𝓝 (B f)) :=
    (hB_cont.tendsto f).comp happrox_tend
  have hW_tend : Tendsto (fun N => ∑ KM ∈ configPairBox n N,
      boxFourierCoeff n (prodSchwartz f) KM.1 KM.2 * B (fun j => fourierBoxTestFn (KM.1 j) (KM.2 j)))
      atTop (𝓝 (schwartzKernelDist B hsep (prodSchwartz f))) :=
    (hsumm (prodSchwartz f)).hasSum.comp (tendsto_configPairBox_atTop n)
  have hfin_eq (N : ℕ) :
      B (approx N) = ∑ KM ∈ configPairBox n N,
        boxFourierCoeff n (prodSchwartz f) KM.1 KM.2 * B (fun j => fourierBoxTestFn (KM.1 j) (KM.2 j)) := by
    dsimp only [approx]
    rw [B.map_sum_finset]
    let e : (Fin n → Lat4 × Lat4) ≃ ((Fin n → Lat4) × (Fin n → Lat4)) :=
      { toFun := fun g => (fun j => (g j).1, fun j => (g j).2)
        invFun := fun P j => (P.1 j, P.2 j)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    refine Finset.sum_bij (fun g _ => e g) (fun g hg => ?_)
      (fun _ _ _ _ h => e.injective h)
      (fun P hP => ⟨e.symm P, ?_, e.apply_symm_apply P⟩) (fun g _ => ?_)
    · rw [Fintype.mem_piFinset] at hg
      rw [configPairBox, Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
      exact ⟨fun j => (Finset.mem_product.mp (hg j)).1, fun j => (Finset.mem_product.mp (hg j)).2⟩
    · rw [configPairBox, Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hP
      rw [Fintype.mem_piFinset]; intro j
      exact Finset.mem_product.mpr ⟨hP.1 j, hP.2 j⟩
    · rw [B.map_smul_univ, smul_eq_mul, boxFourierCoeff_prodSchwartz]; rfl
  simp_rw [hfin_eq] at hB_tend
  exact tendsto_nhds_unique hW_tend hB_tend

/-- Uniqueness of tempered distributions determined on elementary tensor products `prodSchwartz f`. -/
theorem temperedDist_ext_prodSchwartz {n : ℕ} {W₁ W₂ : SchwartzConfig n →L[ℂ] ℂ}
    (h : ∀ f : Fin n → TestFn4D, W₁ (prodSchwartz f) = W₂ (prodSchwartz f)) :
    W₁ = W₂ := by
  ext F
  have h1 := W₁.hasSum (hasSum_schwartz_tensor_expansion n F)
  have h2 := W₂.hasSum (hasSum_schwartz_tensor_expansion n F)
  refine h1.unique (h2.congr_fun fun KM => ?_)
  rw [map_smul, map_smul, h]

/-- **Multilinear Schwartz Kernel Theorem on `TestFn4D`:**
For every `n : ℕ` and every separately continuous `n`-linear functional
`B : MultilinearMap ℂ (fun _ : Fin n => TestFn4D) ℂ`, there exists a unique tempered distribution
`W : SchwartzConfig n →L[ℂ] ℂ` such that `∀ f : Fin n → TestFn4D, W (prodSchwartz f) = B f`. -/
theorem schwartz_kernel_theorem_4d {n : ℕ}
    (B : MultilinearMap ℂ (fun _ : Fin n => TestFn4D) ℂ)
    (hsep : ∀ (k : Fin n) (f : Fin n → TestFn4D), Continuous fun g : TestFn4D => B (Function.update f k g)) :
    ∃! W : SchwartzConfig n →L[ℂ] ℂ, ∀ f : Fin n → TestFn4D, W (prodSchwartz f) = B f :=
  ⟨schwartzKernelDist B hsep, schwartzKernelDist_prodSchwartz B hsep,
    fun _W hW => temperedDist_ext_prodSchwartz fun f => (hW f).trans (schwartzKernelDist_prodSchwartz B hsep f).symm⟩

/-! ### Section 3: Non-Vacuous Sanity Check — Diagonal Delta Distribution on `TestFn4D × TestFn4D` -/

/-- Diagonal bilinear pairing `B(f, g) = ∫ x : Momentum, f x * g x` on `Fin 2 → TestFn4D`. -/
def diagDeltaBilinear : MultilinearMap ℂ (fun _ : Fin 2 => TestFn4D) ℂ where
  toFun f := ∫ x : Momentum, f 0 x * f 1 x
  map_update_add' := fun {hdec} f k g₁ g₂ => by
    cases Subsingleton.elim hdec (instDecidableEqFin 2)
    fin_cases k
    · have h1 : Integrable (fun x : Momentum => g₁ x * f 1 x) volume :=
        ((g₁.integrable.norm.mul_const (SchwartzMap.seminorm ℂ 0 0 (f 1))).mono'
          (g₁.continuous.mul (f 1).continuous).aestronglyMeasurable (ae_of_all _ fun x => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left
              (by simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 0 0 (f 1) x) (norm_nonneg _)))
      have h2 : Integrable (fun x : Momentum => g₂ x * f 1 x) volume :=
        ((g₂.integrable.norm.mul_const (SchwartzMap.seminorm ℂ 0 0 (f 1))).mono'
          (g₂.continuous.mul (f 1).continuous).aestronglyMeasurable (ae_of_all _ fun x => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left
              (by simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 0 0 (f 1) x) (norm_nonneg _)))
      simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
        add_apply, add_mul]
      exact integral_add h1 h2
    · have h1 : Integrable (fun x : Momentum => f 0 x * g₁ x) volume :=
        (((f 0).integrable.norm.mul_const (SchwartzMap.seminorm ℂ 0 0 g₁)).mono'
          ((f 0).continuous.mul g₁.continuous).aestronglyMeasurable (ae_of_all _ fun x => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left
              (by simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 0 0 g₁ x) (norm_nonneg _)))
      have h2 : Integrable (fun x : Momentum => f 0 x * g₂ x) volume :=
        (((f 0).integrable.norm.mul_const (SchwartzMap.seminorm ℂ 0 0 g₂)).mono'
          ((f 0).continuous.mul g₂.continuous).aestronglyMeasurable (ae_of_all _ fun x => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left
              (by simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 0 0 g₂ x) (norm_nonneg _)))
      simp only [Fin.mk_one, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
        add_apply, mul_add]
      exact integral_add h1 h2
  map_update_smul' := fun {hdec} f k c g => by
    cases Subsingleton.elim hdec (instDecidableEqFin 2)
    fin_cases k
    · simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
        smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
    · simp only [Fin.mk_one, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
        smul_apply, smul_eq_mul]
      simp_rw [mul_left_comm (f 0 _)]
      exact integral_const_mul c _

lemma diagDeltaBilinear_separately_continuous (k : Fin 2) (f : Fin 2 → TestFn4D) :
    Continuous fun g : TestFn4D => diagDeltaBilinear (Function.update f k g) := by
  let L : TestFn4D →ₗ[ℂ] ℂ :=
    { toFun := fun g => diagDeltaBilinear (Function.update f k g)
      map_add' := fun g₁ g₂ => diagDeltaBilinear.map_update_add f k g₁ g₂
      map_smul' := fun c g => diagDeltaBilinear.map_update_smul f k c g }
  have hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ g : TestFn4D, ‖L g‖ ≤ C * SchwartzMap.seminorm ℂ 0 0 g := by
    fin_cases k
    · refine ⟨∫ x : Momentum, ‖f 1 x‖, integral_nonneg fun _ => norm_nonneg _, fun g => ?_⟩
      change ‖∫ x : Momentum, g x * f 1 x‖ ≤ (∫ x : Momentum, ‖f 1 x‖) * SchwartzMap.seminorm ℂ 0 0 g
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_mul_const]
      refine integral_mono ((g.integrable.norm.mul_const (SchwartzMap.seminorm ℂ 0 0 (f 1))).mono'
        (g.continuous.mul (f 1).continuous).norm.aestronglyMeasurable (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
          exact mul_le_mul_of_nonneg_left
            (by simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 0 0 (f 1) x) (norm_nonneg _)))
        ((f 1).integrable.norm.mul_const _) fun x => by
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_left
            (by simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 0 0 g x) (norm_nonneg _)
    · refine ⟨∫ x : Momentum, ‖f 0 x‖, integral_nonneg fun _ => norm_nonneg _, fun g => ?_⟩
      change ‖∫ x : Momentum, f 0 x * g x‖ ≤ (∫ x : Momentum, ‖f 0 x‖) * SchwartzMap.seminorm ℂ 0 0 g
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← integral_mul_const]
      refine integral_mono (((f 0).integrable.norm.mul_const (SchwartzMap.seminorm ℂ 0 0 g)).mono'
        ((f 0).continuous.mul g.continuous).norm.aestronglyMeasurable (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
          exact mul_le_mul_of_nonneg_left
            (by simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 0 0 g x) (norm_nonneg _)))
        ((f 0).integrable.norm.mul_const _) fun x => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left
            (by simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 0 0 g x) (norm_nonneg _)
  obtain ⟨C, hC_nn, hC⟩ := hbd
  exact WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℂ Momentum ℂ) (norm_withSeminorms ℂ ℂ) L
    fun _ => ⟨{(0, 0)}, ⟨C, hC_nn⟩, Seminorm.le_def.mpr fun g => by
      simp only [Seminorm.comp_apply, coe_normSeminorm, Finset.sup_singleton]
      exact hC g⟩

/-- Non-vacuous sanity check: the Schwartz kernel distribution of `diagDeltaBilinear` equals
`F ↦ ∫ x, F ![x, x]` on all `F : SchwartzConfig 2` and is nonzero on `![gaussChi0, gaussChi0]`. -/
theorem diagDelta_kernel_check :
    let W := schwartzKernelDist diagDeltaBilinear diagDeltaBilinear_separately_continuous
    (∀ F : SchwartzConfig 2, W F = ∫ x : Momentum, F ![x, x]) ∧
    W (prodSchwartz ![gaussChi0, gaussChi0]) ≠ 0 := by
  let diagCLM : Momentum →L[ℝ] (Fin 2 → Momentum) := LinearMap.toContinuousLinearMap
    { toFun := fun x => ![x, x]
      map_add' := fun x y => by ext i; fin_cases i <;> rfl
      map_smul' := fun r x => by ext i; fin_cases i <;> rfl }
  have hdiag_norm : ∀ x : Momentum, ‖x‖ ≤ ‖diagCLM x‖ := fun x => by
    have h := norm_le_pi_norm (diagCLM x) 0; simpa [diagCLM] using h
  let pullDiag : SchwartzConfig 2 →L[ℂ] TestFn4D :=
    SchwartzMap.compCLM ℂ (g := diagCLM) diagCLM.hasTemperateGrowth
      ⟨1, 1, fun x => by simpa [pow_one, one_mul] using (hdiag_norm x).trans (le_add_of_nonneg_left zero_le_one)⟩
  let W_int : SchwartzConfig 2 →L[ℂ] ℂ :=
    (SchwartzMap.integralCLM ℂ (μ := (volume : Measure Momentum))).comp pullDiag
  have heq : schwartzKernelDist diagDeltaBilinear diagDeltaBilinear_separately_continuous = W_int :=
    temperedDist_ext_prodSchwartz fun f => by
      rw [schwartzKernelDist_prodSchwartz]
      change ∫ x : Momentum, f 0 x * f 1 x = ∫ x : Momentum, ∏ k : Fin 2, f k (![x, x] k)
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only; rw [Fin.prod_univ_two]; rfl
  refine ⟨fun F => by rw [heq]; rfl, ?_⟩
  rw [schwartzKernelDist_prodSchwartz]
  change (∫ x : Momentum, gaussChi0 x * gaussChi0 x) ≠ 0
  have hreal : ∀ x : Momentum, gaussChi0 x * gaussChi0 x = ((Real.exp (-eucNormSq x) : ℝ) : ℂ) := fun x => by
    simp only [gaussChi0_apply, ← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  simp_rw [hreal]
  have hint : Integrable (fun x : Momentum => Real.exp (-eucNormSq x)) volume := by
    have h1 : Integrable (fun x : Momentum => ‖gaussChi0 x * gaussChi0 x‖) volume :=
      (gaussChi0.integrable.norm.mul_const (SchwartzMap.seminorm ℂ 0 0 gaussChi0)).mono'
        (gaussChi0.continuous.mul gaussChi0.continuous).norm.aestronglyMeasurable
        (ae_of_all _ fun x => by
          rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
          exact mul_le_mul_of_nonneg_left
            (by simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 0 0 gaussChi0 x) (norm_nonneg _))
    exact h1.congr (ae_of_all _ fun x => by
      dsimp only; rw [hreal x, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le])
  rw [show (∫ x : Momentum, ((Real.exp (-eucNormSq x) : ℝ) : ℂ)) =
      Complex.ofRealCLM (∫ x : Momentum, Real.exp (-eucNormSq x)) from
    Complex.ofRealCLM.integral_comp_comm hint]
  have hpos : 0 < ∫ x : Momentum, Real.exp (-eucNormSq x) :=
    integral_pos_of_integrable_nonneg_nonzero
      (Real.continuous_exp.comp (by unfold eucNormSq; fun_prop)) hint
      (fun _ => (Real.exp_pos _).le) (x := 0) (by simp [eucNormSq])
  exact Complex.ofReal_ne_zero.mpr hpos.ne'

end
end SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
