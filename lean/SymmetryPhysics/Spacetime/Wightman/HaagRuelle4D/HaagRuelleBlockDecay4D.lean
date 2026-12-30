/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D.HaagRuelleBlockDecayAux4D

/-!
# Dispersive Decay `O((1 + |t|)^{-3 (|S| - 2) / 2})` of Truncated `k`-Point Block Integrals

Proves `truncatedBlockIntegral_decay`: for any `k`-tuple of packet families satisfying
`IsHaagRuellePacketFamily` and any block `S` with `2 ≤ S.card`,
`‖truncatedBlockIntegral F b α h (G t) S‖ ≤ C * (1 + |t|)^{-3 (|S| - 2) / 2}`,
combining `araki_hepp_ruelle_truncated_cluster` (`N = 4 (|S| - 1)`), the uniform dispersive bound
on `|S| - 2` packets, and the uniform `L²` spatial bound on the remaining 2 packets via AM–GM.
-/

namespace SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace ENNReal

noncomputable section

private lemma integral_Icc_indicator_one (t R : ℝ) (hR : 0 ≤ R) :
    Integrable ((Set.Icc (t - R) (t + R)).indicator (fun _ : ℝ => (1 : ℝ))) volume ∧
    ∫ s : ℝ, (Set.Icc (t - R) (t + R)).indicator (fun _ : ℝ => (1 : ℝ)) s = 2 * R := by
  refine ⟨(integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc, ?_⟩
  rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
    Real.volume_Icc, show t + R - (t - R) = 2 * R by ring, ENNReal.toReal_ofReal (by linarith)]

private lemma integral_single_diff_4d (t R : ℝ) (hR : 0 ≤ R) (y₀ : Fin 3 → ℝ) :
    Integrable (fun z : Momentum =>
      (Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ)) (z 0) *
        (1 + ‖spatialVec z - y₀‖)⁻¹ ^ 4) volume ∧
    (∫ z : Momentum,
      (Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ)) (z 0) *
        (1 + ‖spatialVec z - y₀‖)⁻¹ ^ 4) =
      (2 * R) * ∫ u : Fin 3 → ℝ, (1 + ‖u‖)⁻¹ ^ 4 := by
  have hmp4 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  have h1 := (integral_Icc_indicator_one t R hR).1
  have h2 : Integrable (fun y : Fin 3 → ℝ => (1 + ‖y - y₀‖)⁻¹ ^ 4) volume :=
    integrable_inv_one_add_norm_pow_four_3d.comp_sub_right y₀
  have hprod : Integrable (fun p : ℝ × (Fin 3 → ℝ) =>
      (Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ)) p.1 * (1 + ‖p.2 - y₀‖)⁻¹ ^ 4) volume := by
    rw [Measure.volume_eq_prod]; exact h1.mul_prod h2
  have hcomp := hmp4.integrable_comp_of_integrable hprod
  have hval : ∫ p : ℝ × (Fin 3 → ℝ),
      (Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ)) p.1 * (1 + ‖p.2 - y₀‖)⁻¹ ^ 4 =
      (2 * R) * ∫ u : Fin 3 → ℝ, (1 + ‖u‖)⁻¹ ^ 4 := by
    rw [Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])]
    simp_rw [integral_const_mul]
    rw [integral_mul_const, (integral_Icc_indicator_one t R hR).2,
      integral_sub_right_eq_self (fun u : Fin 3 → ℝ => (1 + ‖u‖)⁻¹ ^ 4) y₀]
  refine ⟨hcomp.congr (ae_of_all _ fun z => rfl), ?_⟩
  exact (hmp4.integral_comp' (g := fun p : ℝ × (Fin 3 → ℝ) =>
    (Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ)) p.1 * (1 + ‖p.2 - y₀‖)⁻¹ ^ 4)).trans hval

private def singletonMomEquiv {k : ℕ} (a : Fin k) :
    ({j : Fin k // j ∈ ({a} : Finset (Fin k))} → Momentum) ≃ᵐ Momentum where
  toFun x := x ⟨a, Finset.mem_singleton_self a⟩
  invFun z _ := z
  left_inv x := by funext j; exact congr_arg x (Subtype.ext (Finset.mem_singleton.mp j.2).symm)
  right_inv _ := rfl
  measurable_toFun := measurable_pi_apply _
  measurable_invFun := measurable_pi_lambda _ fun _ => measurable_id

private lemma measurePreserving_singletonMomEquiv {k : ℕ} (a : Fin k) :
    MeasurePreserving (singletonMomEquiv a) volume volume := by
  let eIdx : {j : Fin k // j ∈ ({a} : Finset (Fin k))} ≃ Fin 1 :=
    ⟨fun _ => 0, fun _ => ⟨a, Finset.mem_singleton_self a⟩,
     fun j => Subtype.ext (Finset.mem_singleton.mp j.2).symm, fun _ => Subsingleton.elim _ _⟩
  have hcomp := (MeasureTheory.volume_preserving_funUnique (Fin 1) Momentum).comp
    (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin 1 => (volume : Measure Momentum)) eIdx)
  have heq : (⇑(MeasurableEquiv.funUnique (Fin 1) Momentum) ∘
      ⇑(MeasurableEquiv.piCongrLeft (fun _ => Momentum) eIdx)) = ⇑(singletonMomEquiv a) := by
    funext x
    change (MeasurableEquiv.piCongrLeft (fun _ => Momentum) eIdx) x 0 = x ⟨a, Finset.mem_singleton_self a⟩
    exact MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Momentum) eIdx x ⟨a, Finset.mem_singleton_self a⟩
  rwa [heq] at hcomp

private lemma integral_prod_diff_4d {k : ℕ} (T : Finset (Fin k)) (t R : ℝ) (hR : 0 ≤ R) (y₀ : Fin 3 → ℝ) :
    Integrable (fun x : {j : Fin k // j ∈ T} → Momentum =>
      ∏ j : {j : Fin k // j ∈ T},
        ((Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ)) (x j 0) *
          (1 + ‖spatialVec (x j) - y₀‖)⁻¹ ^ 4)) volume ∧
    (∫ x : {j : Fin k // j ∈ T} → Momentum,
      ∏ j : {j : Fin k // j ∈ T},
        ((Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ)) (x j 0) *
          (1 + ‖spatialVec (x j) - y₀‖)⁻¹ ^ 4)) =
      ((2 * R) * ∫ u : Fin 3 → ℝ, (1 + ‖u‖)⁻¹ ^ 4) ^ T.card := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    have hvol : volume (Set.univ : Set ({j : Fin k // j ∈ (∅ : Finset (Fin k))} → Momentum)) = 1 := by
      rw [MeasureTheory.volume_pi, Measure.pi_univ]; simp
    have h1 : ∀ x : {j : Fin k // j ∈ (∅ : Finset (Fin k))} → Momentum,
        (∏ j : {j : Fin k // j ∈ (∅ : Finset (Fin k))},
          ((Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ)) (x j 0) *
            (1 + ‖spatialVec (x j) - y₀‖)⁻¹ ^ 4)) = 1 := fun _ =>
      Finset.prod_eq_one fun j _ => (Finset.notMem_empty j.1 j.2).elim
    simp_rw [h1, Finset.card_empty, pow_zero]
    refine ⟨integrable_const_iff.mpr (Or.inr ⟨by rw [hvol]; exact ENNReal.one_lt_top⟩), ?_⟩
    rw [integral_const, Measure.real, hvol]; simp
  | insert a T ha ih =>
    have hdisj : Disjoint ({a} : Finset (Fin k)) T := Finset.disjoint_singleton_left.mpr ha
    have hunion : ({a} : Finset (Fin k)) ∪ T = insert a T := by ext y; simp
    let eUIdx : {j : Fin k // j ∈ insert a T} ≃ {j : Fin k // j ∈ ({a} : Finset (Fin k)) ∪ T} :=
      Equiv.subtypeEquivRight fun j => by rw [hunion]
    let eU : ({j : Fin k // j ∈ insert a T} → Momentum) ≃ᵐ ({j : Fin k // j ∈ ({a} : Finset (Fin k)) ∪ T} → Momentum) :=
      MeasurableEquiv.piCongrLeft (fun _ => Momentum) eUIdx
    have hmpU : MeasurePreserving eU volume volume :=
      MeasureTheory.measurePreserving_piCongrLeft (fun _ => (volume : Measure Momentum)) eUIdx
    have heU (x : {j : Fin k // j ∈ insert a T} → Momentum) (j : Fin k)
        (hj1 : j ∈ ({a} : Finset (Fin k)) ∪ T) (hj2 : j ∈ insert a T) :
        eU x ⟨j, hj1⟩ = x ⟨j, hj2⟩ :=
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Momentum) eUIdx x ⟨j, hj2⟩
    have hmpS := measurePreserving_piDisjointUnionEquiv hdisj
    have hmp1 := measurePreserving_singletonMomEquiv a
    obtain ⟨hs_int, hs_eq⟩ := integral_single_diff_4d t R hR y₀
    have ha_int := hmp1.integrable_comp_of_integrable hs_int
    have ha_eq : (∫ x₁ : {j : Fin k // j ∈ ({a} : Finset (Fin k))} → Momentum,
        ((Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ)) (x₁ ⟨a, Finset.mem_singleton_self a⟩ 0) *
          (1 + ‖spatialVec (x₁ ⟨a, Finset.mem_singleton_self a⟩) - y₀‖)⁻¹ ^ 4)) =
        (2 * R) * ∫ u : Fin 3 → ℝ, (1 + ‖u‖)⁻¹ ^ 4 :=
      (hmp1.integral_comp' (g := fun z : Momentum =>
        (Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ)) (z 0) *
          (1 + ‖spatialVec z - y₀‖)⁻¹ ^ 4)).trans hs_eq
    have hprod_int := ha_int.mul_prod ih.1
    have hpt (x : {j : Fin k // j ∈ insert a T} → Momentum) :
        (∏ j : {j : Fin k // j ∈ insert a T},
          ((Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ)) (x j 0) *
            (1 + ‖spatialVec (x j) - y₀‖)⁻¹ ^ 4)) =
        ((Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ))
            ((piDisjointUnionEquiv hdisj (eU x)).1 ⟨a, Finset.mem_singleton_self a⟩ 0) *
          (1 + ‖spatialVec ((piDisjointUnionEquiv hdisj (eU x)).1 ⟨a, Finset.mem_singleton_self a⟩) - y₀‖)⁻¹ ^ 4) *
        ∏ j : {j : Fin k // j ∈ T},
          ((Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ)) ((piDisjointUnionEquiv hdisj (eU x)).2 j 0) *
            (1 + ‖spatialVec ((piDisjointUnionEquiv hdisj (eU x)).2 j) - y₀‖)⁻¹ ^ 4) := by
      let g : Fin k → ℝ := fun j => if hj : j ∈ insert a T then
        (Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ)) (x ⟨j, hj⟩ 0) *
          (1 + ‖spatialVec (x ⟨j, hj⟩) - y₀‖)⁻¹ ^ 4 else 1
      have h1 : (∏ j : {j : Fin k // j ∈ insert a T},
          ((Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ)) (x j 0) *
            (1 + ‖spatialVec (x j) - y₀‖)⁻¹ ^ 4)) = ∏ j ∈ insert a T, g j := by
        rw [← Finset.prod_attach (insert a T) g]
        exact Finset.prod_congr rfl fun j _ => by simp only [g, dif_pos j.2]
      have h2 : (∏ j : {j : Fin k // j ∈ T},
          ((Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ)) ((piDisjointUnionEquiv hdisj (eU x)).2 j 0) *
            (1 + ‖spatialVec ((piDisjointUnionEquiv hdisj (eU x)).2 j) - y₀‖)⁻¹ ^ 4)) = ∏ j ∈ T, g j := by
        rw [← Finset.prod_attach T g]; refine Finset.prod_congr rfl fun j _ => ?_
        have hm : j.1 ∈ insert a T := Finset.mem_insert_of_mem j.2
        have hval : (piDisjointUnionEquiv hdisj (eU x)).2 j = x ⟨j.1, hm⟩ :=
          heU x j.1 (Finset.mem_union_right _ j.2) hm
        simp only [g, dif_pos hm, hval]
      have ha_val : (piDisjointUnionEquiv hdisj (eU x)).1 ⟨a, Finset.mem_singleton_self a⟩ =
          x ⟨a, Finset.mem_insert_self a T⟩ :=
        heU x a (Finset.mem_union_left _ (Finset.mem_singleton_self a)) (Finset.mem_insert_self a T)
      rw [h1, Finset.prod_insert ha, ← h2, ha_val]
      simp only [g, dif_pos (Finset.mem_insert_self a T)]
    let eAll := eU.trans (piDisjointUnionEquiv hdisj)
    have hmpAll : MeasurePreserving eAll volume (volume.prod volume) := hmpS.comp hmpU
    let gProd : ({j : Fin k // j ∈ ({a} : Finset (Fin k))} → Momentum) ×
        ({j : Fin k // j ∈ T} → Momentum) → ℝ := fun p =>
      ((Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ)) (p.1 ⟨a, Finset.mem_singleton_self a⟩ 0) *
        (1 + ‖spatialVec (p.1 ⟨a, Finset.mem_singleton_self a⟩) - y₀‖)⁻¹ ^ 4) *
      ∏ j : {j : Fin k // j ∈ T},
        ((Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ)) (p.2 j 0) *
          (1 + ‖spatialVec (p.2 j) - y₀‖)⁻¹ ^ 4)
    have hprod_int' : Integrable gProd (volume.prod volume) := hprod_int
    have hcomp := hmpAll.integrable_comp_of_integrable hprod_int'
    refine ⟨hcomp.congr (ae_of_all _ fun x => (hpt x).symm), ?_⟩
    simp_rw [hpt]
    change (∫ x, gProd (eAll x)) = _
    rw [hmpAll.integral_comp' (g := gProd), integral_prod _ hprod_int']
    simp_rw [gProd, integral_const_mul]; rw [integral_mul_const, ha_eq, ih.2, Finset.card_insert_of_notMem ha, pow_succ']

/-- **Haag–Ruelle Dispersive Decay of Truncated Block Integrals (`|S| ≥ 2`):**
For any family `G : ℝ → Fin k → TestFn4D` satisfying `IsHaagRuellePacketFamily` in every slot
and any block `S` with `2 ≤ S.card`,
`‖truncatedBlockIntegral F b α h (G t) S‖ ≤ C * (1 + |t|)^{-3 (|S| - 2) / 2}`. -/
theorem truncatedBlockIntegral_decay {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hcomm : StrictPureStarOpSpacelikeComm F.toPureWightmanField4D)
    {m : ℝ} (hm : 0 < m) (hgap : HasMassGap F.U F.U_trans_cont m) (hvac : HasUniqueVacuum F)
    {k : ℕ} (b : Fin k → Bool) (α : Fin k → Fin d) (h : Fin k → TestFn4D)
    (G : ℝ → Fin k → TestFn4D) (hG : ∀ j : Fin k, IsHaagRuellePacketFamily (fun t => G t j))
    (S : Finset (Fin k)) (hcard : 2 ≤ S.card) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ,
      ‖truncatedBlockIntegral F.toPureWightmanField4D b α h (G t) S‖ ≤
        C * (1 + |t|) ^ (-(3 : ℝ) * ((S.card : ℝ) - 2) / 2) := by
  classical
  choose R_f hRf_nn hRf_supp using fun j => (hG j).time_supp
  choose Cd_f hCdf_nn hCdf using fun j => (hG j).dispersive
  choose C2_f hC2f_nn hC2f using fun j => (hG j).spatial_L2
  let R : ℝ := ∑ j : Fin k, R_f j
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun j _ => hRf_nn j
  have hR_supp (j : Fin k) (t : ℝ) (x : Momentum) (hx : R < |x 0 - t|) : G t j x = 0 :=
    hRf_supp j t x (lt_of_le_of_lt (Finset.single_le_sum (fun j' _ => hRf_nn j') (Finset.mem_univ j)) hx)
  let Cd : ℝ := ∑ j : Fin k, Cd_f j
  have hCd_nn : 0 ≤ Cd := Finset.sum_nonneg fun j _ => hCdf_nn j
  have hCd_bd (j : Fin k) (t : ℝ) (x : Momentum) : ‖G t j x‖ ≤ Cd * (1 + |t|) ^ (-(3 : ℝ) / 2) :=
    (hCdf j t x).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j' _ => hCdf_nn j') (Finset.mem_univ j)) (by positivity))
  let C2 : ℝ := ∑ j : Fin k, C2_f j
  have hC2_nn : 0 ≤ C2 := Finset.sum_nonneg fun j _ => hC2f_nn j
  have hC2_bd (j : Fin k) (t s : ℝ) :
      Integrable (fun y : Fin 3 → ℝ => ‖G t j (mkMomentum s y)‖ ^ 2) volume ∧
      ∫ y : Fin 3 → ℝ, ‖G t j (mkMomentum s y)‖ ^ 2 ≤ C2 :=
    ⟨(hC2f j t s).1, (hC2f j t s).2.trans (Finset.single_le_sum (fun j' _ => hC2f_nn j') (Finset.mem_univ j))⟩
  obtain ⟨C_T, hCT_nn, hCT⟩ := araki_hepp_ruelle_truncated_cluster F hcomm hm hgap hvac b α h
    (R_t := 2 * R) (by linarith) S hcard (4 * (S.card - 1))
  obtain ⟨j₀, hj₀, j₁, hj₁, hj01⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  let I₃ : ℝ := ∫ u : Fin 3 → ℝ, (1 + ‖u‖)⁻¹ ^ 4
  have hI3_nn : 0 ≤ I₃ := integral_nonneg fun _ => by positivity
  have hanchor_int (a : Fin k) (ha : a ∈ S) (t : ℝ) :
      let Φ (x : {j : Fin k // j ∈ S} → Momentum) : ℝ :=
        (Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ)) (x ⟨a, ha⟩ 0) * ‖G t a (x ⟨a, ha⟩)‖ ^ 2 *
        ∏ j : {j : Fin k // j ∈ S.erase a},
          ((Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ)) (x ⟨j.1, Finset.mem_of_mem_erase j.2⟩ 0) *
            (1 + ‖spatialVec (x ⟨j.1, Finset.mem_of_mem_erase j.2⟩) - spatialVec (x ⟨a, ha⟩)‖)⁻¹ ^ 4)
      Integrable Φ volume ∧ ∫ x, Φ x ≤ (2 * R) ^ S.card * C2 * I₃ ^ (S.card - 1) := by
    intro Φ
    have hdisj : Disjoint ({a} : Finset (Fin k)) (S.erase a) := Finset.disjoint_singleton_left.mpr (Finset.notMem_erase a S)
    have hunion : ({a} : Finset (Fin k)) ∪ S.erase a = S := Finset.insert_erase ha
    let eUIdx : {j : Fin k // j ∈ S} ≃ {j : Fin k // j ∈ ({a} : Finset (Fin k)) ∪ S.erase a} :=
      Equiv.subtypeEquivRight fun j => by rw [hunion]
    let eU : ({j : Fin k // j ∈ S} → Momentum) ≃ᵐ ({j : Fin k // j ∈ ({a} : Finset (Fin k)) ∪ S.erase a} → Momentum) :=
      MeasurableEquiv.piCongrLeft (fun _ => Momentum) eUIdx
    have hmpU : MeasurePreserving eU volume volume :=
      MeasureTheory.measurePreserving_piCongrLeft (fun _ => (volume : Measure Momentum)) eUIdx
    have heU (x : {j : Fin k // j ∈ S} → Momentum) (j : Fin k)
        (hj1 : j ∈ ({a} : Finset (Fin k)) ∪ S.erase a) (hj2 : j ∈ S) :
        eU x ⟨j, hj1⟩ = x ⟨j, hj2⟩ :=
      MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Momentum) eUIdx x ⟨j, hj2⟩
    have hmpS := measurePreserving_piDisjointUnionEquiv hdisj
    have houter : Integrable (fun z : Momentum =>
        (Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ)) (z 0) * ‖G t a z‖ ^ 2) volume ∧
        ∫ z : Momentum, (Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ)) (z 0) * ‖G t a z‖ ^ 2 ≤
          (2 * R) * C2 := by
      have hint_raw : Integrable (fun z : Momentum => ‖G t a z‖ ^ 2) volume := by
        obtain ⟨M0, hM0⟩ := (G t a).decay' 0 0
        refine ((G t a).integrable.norm.const_mul (max M0 0)).mono'
          ((G t a).continuous.norm.pow 2).aestronglyMeasurable (ae_of_all _ fun z => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _), sq]
        have h1 := hM0 z; rw [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h1
        exact mul_le_mul_of_nonneg_right (h1.trans (le_max_left _ _)) (norm_nonneg _)
      have hint : Integrable (fun z : Momentum =>
          (Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ)) (z 0) * ‖G t a z‖ ^ 2) volume :=
        hint_raw.mono'
          (((measurable_const.indicator measurableSet_Icc).comp (measurable_pi_apply 0)).aestronglyMeasurable.mul
            ((G t a).continuous.norm.pow 2).aestronglyMeasurable)
          (ae_of_all _ fun z => by
            rw [Real.norm_of_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _))]
            by_cases hz : z 0 ∈ Set.Icc (t - R) (t + R)
            · rw [Set.indicator_of_mem hz, one_mul]
            · rw [Set.indicator_of_notMem hz, zero_mul]; exact sq_nonneg _)
      refine ⟨hint, ?_⟩
      let e4 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
      have hmp4 := MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
      have hcomp := hmp4.symm.integrable_comp_of_integrable hint
      rw [← hmp4.symm.integral_comp', Measure.volume_eq_prod, integral_prod _ (by rwa [← Measure.volume_eq_prod])]
      have hle_s (s : ℝ) : (∫ y : Fin 3 → ℝ,
          (Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ)) (e4.symm (s, y) 0) *
            ‖G t a (e4.symm (s, y))‖ ^ 2) ≤
          (Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ)) s * C2 := by
        have hmk (y : Fin 3 → ℝ) : e4.symm (s, y) = mkMomentum s y := by
          ext μ; fin_cases μ
          · exact Fin.insertNth_apply_same (α := fun _ => ℝ) (0 : Fin 4) s y
          · exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (0 : Fin 4) s y 0
          · exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (0 : Fin 4) s y 1
          · exact Fin.insertNth_apply_succAbove (α := fun _ => ℝ) (0 : Fin 4) s y 2
        simp_rw [hmk, show ∀ y : Fin 3 → ℝ, mkMomentum s y 0 = s from fun _ => rfl, integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hC2_bd a t s).2 (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
      calc ∫ s : ℝ, ∫ y : Fin 3 → ℝ, _ ≤ ∫ s : ℝ, (Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ)) s * C2 :=
            integral_mono_of_nonneg (ae_of_all _ fun s => integral_nonneg fun _ =>
              mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _))
              ((integral_Icc_indicator_one t R hR_nn).1.mul_const C2) (ae_of_all _ hle_s)
        _ = (2 * R) * C2 := by rw [integral_mul_const, (integral_Icc_indicator_one t R hR_nn).2]
    let e1 := singletonMomEquiv a
    have hmp1 := measurePreserving_singletonMomEquiv a
    let Ψ (p : ({j : Fin k // j ∈ ({a} : Finset (Fin k))} → Momentum) × ({j : Fin k // j ∈ S.erase a} → Momentum)) : ℝ :=
      ((Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ)) (e1 p.1 0) * ‖G t a (e1 p.1)‖ ^ 2) *
      ∏ j : {j : Fin k // j ∈ S.erase a},
        ((Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ)) (p.2 j 0) *
          (1 + ‖spatialVec (p.2 j) - spatialVec (e1 p.1)‖)⁻¹ ^ 4)
    have hΨ_meas : AEStronglyMeasurable Ψ (volume.prod volume) := by
      have hsp_meas : Measurable (spatialVec : Momentum → Fin 3 → ℝ) :=
        measurable_pi_lambda _ fun i => measurable_pi_apply i.succ
      have hinv4 : Measurable (fun u : Fin 3 → ℝ => (1 + ‖u‖)⁻¹ ^ 4) :=
        (((continuous_const.add continuous_norm).inv₀ fun u => by
          change 1 + ‖u‖ ≠ 0; linarith [norm_nonneg u]).pow 4).measurable
      have hm1 : Measurable fun p : ({j : Fin k // j ∈ ({a} : Finset (Fin k))} → Momentum) × ({j : Fin k // j ∈ S.erase a} → Momentum) =>
          (Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ)) (e1 p.1 0) * ‖G t a (e1 p.1)‖ ^ 2 :=
        ((measurable_const.indicator measurableSet_Icc).comp ((measurable_pi_apply 0).comp (e1.measurable.comp measurable_fst))).mul
          (((G t a).continuous.norm.pow 2).measurable.comp (e1.measurable.comp measurable_fst))
      have hm2 : Measurable fun p : ({j : Fin k // j ∈ ({a} : Finset (Fin k))} → Momentum) × ({j : Fin k // j ∈ S.erase a} → Momentum) =>
          ∏ j : {j : Fin k // j ∈ S.erase a},
            ((Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ)) (p.2 j 0) *
              (1 + ‖spatialVec (p.2 j) - spatialVec (e1 p.1)‖)⁻¹ ^ 4) := by
        refine Finset.measurable_prod _ fun j _ => ?_
        have h1 : Measurable fun p : ({j : Fin k // j ∈ ({a} : Finset (Fin k))} → Momentum) × ({j : Fin k // j ∈ S.erase a} → Momentum) =>
            (Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ)) (p.2 j 0) :=
          (measurable_const.indicator measurableSet_Icc).comp
            ((measurable_pi_apply 0).comp ((measurable_pi_apply j).comp measurable_snd))
        have h2 : Measurable fun p : ({j : Fin k // j ∈ ({a} : Finset (Fin k))} → Momentum) × ({j : Fin k // j ∈ S.erase a} → Momentum) =>
            (1 + ‖spatialVec (p.2 j) - spatialVec (e1 p.1)‖)⁻¹ ^ 4 :=
          hinv4.comp ((hsp_meas.comp ((measurable_pi_apply j).comp measurable_snd)).sub
            (hsp_meas.comp (e1.measurable.comp measurable_fst)))
        exact h1.mul h2
      exact (hm1.mul hm2).aestronglyMeasurable
    have hΨ_int : Integrable Ψ (volume.prod volume) := by
      rw [integrable_prod_iff hΨ_meas]
      refine ⟨ae_of_all _ fun x₁ => by
        dsimp only [Ψ]
        exact (integral_prod_diff_4d (S.erase a) t R hR_nn (spatialVec (e1 x₁))).1.const_mul _, ?_⟩
      have heq_in (x₁ : {j : Fin k // j ∈ ({a} : Finset (Fin k))} → Momentum) :
          (∫ x₂ : {j : Fin k // j ∈ S.erase a} → Momentum, ‖Ψ (x₁, x₂)‖) =
          ((Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ)) (e1 x₁ 0) * ‖G t a (e1 x₁)‖ ^ 2) *
            ((2 * R) * I₃) ^ (S.erase a).card := by
        have hnn (x₂ : {j : Fin k // j ∈ S.erase a} → Momentum) : 0 ≤ Ψ (x₁, x₂) :=
          mul_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _))
            (Finset.prod_nonneg fun _ _ => mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (by positivity))
        simp_rw [Real.norm_of_nonneg (hnn _), Ψ, integral_const_mul,
          (integral_prod_diff_4d (S.erase a) t R hR_nn (spatialVec (e1 x₁))).2]; rfl
      simp_rw [heq_in]
      exact (hmp1.integrable_comp_of_integrable houter.1).mul_const _
    have hΨ_val : ∫ p, Ψ p ∂(volume.prod volume) ≤ (2 * R) ^ S.card * C2 * I₃ ^ (S.card - 1) := by
      rw [integral_prod _ hΨ_int]
      have hinner (x₁ : {j : Fin k // j ∈ ({a} : Finset (Fin k))} → Momentum) :
          (∫ x₂, Ψ (x₁, x₂)) =
          ((Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ)) (e1 x₁ 0) * ‖G t a (e1 x₁)‖ ^ 2) *
            ((2 * R) * I₃) ^ (S.card - 1) := by
        dsimp only [Ψ]
        rw [integral_const_mul, (integral_prod_diff_4d (S.erase a) t R hR_nn (spatialVec (e1 x₁))).2,
          Finset.card_erase_of_mem ha]
      simp_rw [hinner]
      rw [integral_mul_const]
      have h1 : (∫ x₁, (Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ)) (e1 x₁ 0) * ‖G t a (e1 x₁)‖ ^ 2) ≤ (2 * R) * C2 := by
        rw [hmp1.integral_comp' (g := fun z : Momentum =>
          (Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ)) (z 0) * ‖G t a z‖ ^ 2)]
        exact houter.2
      calc _ ≤ ((2 * R) * C2) * ((2 * R) * I₃) ^ (S.card - 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (2 * R) ^ (1 + (S.card - 1)) * C2 * I₃ ^ (S.card - 1) := by rw [mul_pow, pow_add, pow_one]; ring
        _ = (2 * R) ^ S.card * C2 * I₃ ^ (S.card - 1) := by rw [show 1 + (S.card - 1) = S.card by omega]
    let eAll := eU.trans (piDisjointUnionEquiv hdisj)
    have hmpAll : MeasurePreserving eAll volume (volume.prod volume) := hmpS.comp hmpU
    have hpt (x : {j : Fin k // j ∈ S} → Momentum) : Φ x = Ψ (eAll x) := by
      have ha_eq : e1 (eAll x).1 = x ⟨a, ha⟩ :=
        heU x a (Finset.mem_union_left _ (Finset.mem_singleton_self a)) ha
      have hrest (j : {j : Fin k // j ∈ S.erase a}) :
          (eAll x).2 j = x ⟨j.1, Finset.mem_of_mem_erase j.2⟩ :=
        heU x j.1 (Finset.mem_union_right _ j.2) (Finset.mem_of_mem_erase j.2)
      simp only [Φ, Ψ, ha_eq, hrest]
    refine ⟨(hmpAll.integrable_comp_of_integrable hΨ_int).congr (ae_of_all _ fun x => (hpt x).symm), ?_⟩
    simp_rw [hpt]; rw [hmpAll.integral_comp' (g := Ψ)]; exact hΨ_val
  let K : ℝ := C_T * Cd ^ (S.card - 2) * (2 * R) ^ S.card * C2 * I₃ ^ (S.card - 1)
  refine ⟨K, by positivity, fun t => ?_⟩
  obtain ⟨hint0, hbd0⟩ := hanchor_int j₀ hj₀ t
  obtain ⟨hint1, hbd1⟩ := hanchor_int j₁ hj₁ t
  let coeff : ℝ := C_T * Cd ^ (S.card - 2) * (1 + |t|) ^ (-(3 : ℝ) * ((S.card : ℝ) - 2) / 2) / 2
  have hcoeff_nn : 0 ≤ coeff := by dsimp only [coeff]; positivity
  have hdom_pt (x : {j : Fin k // j ∈ S} → Momentum) :
      ‖(∏ j : {j : Fin k // j ∈ S}, G t j.1 (x j)) *
        truncatedExpect F.toPureWightmanField4D b α h (extendBlockConfig x) S‖ ≤
      coeff * (
        ((Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ)) (x ⟨j₀, hj₀⟩ 0) * ‖G t j₀ (x ⟨j₀, hj₀⟩)‖ ^ 2 *
          ∏ j : {j : Fin k // j ∈ S.erase j₀},
            ((Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ)) (x ⟨j.1, Finset.mem_of_mem_erase j.2⟩ 0) *
              (1 + ‖spatialVec (x ⟨j.1, Finset.mem_of_mem_erase j.2⟩) - spatialVec (x ⟨j₀, hj₀⟩)‖)⁻¹ ^ 4)) +
        ((Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ)) (x ⟨j₁, hj₁⟩ 0) * ‖G t j₁ (x ⟨j₁, hj₁⟩)‖ ^ 2 *
          ∏ j : {j : Fin k // j ∈ S.erase j₁},
            ((Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ)) (x ⟨j.1, Finset.mem_of_mem_erase j.2⟩ 0) *
              (1 + ‖spatialVec (x ⟨j.1, Finset.mem_of_mem_erase j.2⟩) - spatialVec (x ⟨j₁, hj₁⟩)‖)⁻¹ ^ 4))) := by
    by_cases hall : ∀ j : {j : Fin k // j ∈ S}, x j 0 ∈ Set.Icc (t - R) (t + R)
    · have htime : ∀ i ∈ S, ∀ j ∈ S, |extendBlockConfig x i 0 - extendBlockConfig x j 0| ≤ 2 * R := fun i hi j hj => by
        simp only [extendBlockConfig, hi, hj, ↓reduceDIte]
        have h1 := hall ⟨i, hi⟩; have h2 := hall ⟨j, hj⟩
        rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      have hT := hCT (extendBlockConfig x) htime
      have hD_nn := spatialDiam_nonneg S (extendBlockConfig x)
      have hdiam_le (a : Fin k) (ha : a ∈ S) :
          (1 + spatialDiam S (extendBlockConfig x))⁻¹ ^ (4 * (S.card - 1)) ≤
          ∏ j : {j : Fin k // j ∈ S.erase a},
            (1 + ‖spatialVec (x ⟨j.1, Finset.mem_of_mem_erase j.2⟩) - spatialVec (x ⟨a, ha⟩)‖)⁻¹ ^ 4 := by
        have hcard_er : Fintype.card {j : Fin k // j ∈ S.erase a} = S.card - 1 := by
          rw [Fintype.card_coe, Finset.card_erase_of_mem ha]
        rw [pow_mul, ← hcard_er, ← Finset.card_univ, ← Finset.prod_const]
        refine Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => ?_
        refine pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) ?_) 4
        have hsp := norm_spatialVec_sub_le_spatialDiam (extendBlockConfig x) (Finset.mem_of_mem_erase j.2) ha
        have heq : spatialVec (extendBlockConfig x j.1 - extendBlockConfig x a) =
            spatialVec (x ⟨j.1, Finset.mem_of_mem_erase j.2⟩) - spatialVec (x ⟨a, ha⟩) := by
          ext μ; simp [spatialVec, extendBlockConfig, Finset.mem_of_mem_erase j.2, ha]
        rw [heq] at hsp; linarith
      have hG_prod : (∏ j : {j : Fin k // j ∈ S}, ‖G t j.1 (x j)‖) ≤
          Cd ^ (S.card - 2) * (1 + |t|) ^ (-(3 : ℝ) * ((S.card : ℝ) - 2) / 2) *
            ((‖G t j₀ (x ⟨j₀, hj₀⟩)‖ ^ 2 + ‖G t j₁ (x ⟨j₁, hj₁⟩)‖ ^ 2) / 2) := by
        let s0 : {j : Fin k // j ∈ S} := ⟨j₀, hj₀⟩
        let s1 : {j : Fin k // j ∈ S} := ⟨j₁, hj₁⟩
        have hs01 : s0 ≠ s1 := fun h => hj01 (congr_arg Subtype.val h)
        have hsplit : (∏ j : {j : Fin k // j ∈ S}, ‖G t j.1 (x j)‖) =
            (‖G t j₀ (x s0)‖ * ‖G t j₁ (x s1)‖) *
            ∏ j ∈ (Finset.univ.erase s0).erase s1, ‖G t j.1 (x j)‖ := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s0),
            ← Finset.mul_prod_erase (Finset.univ.erase s0) _ (Finset.mem_erase.mpr ⟨hs01.symm, Finset.mem_univ s1⟩)]
          ring
        have hrest : ∏ j ∈ (Finset.univ.erase s0).erase s1, ‖G t j.1 (x j)‖ ≤
            Cd ^ (S.card - 2) * (1 + |t|) ^ (-(3 : ℝ) * ((S.card : ℝ) - 2) / 2) := by
          have hc : ((Finset.univ.erase s0).erase s1).card = S.card - 2 := by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hs01.symm, Finset.mem_univ s1⟩),
              Finset.card_erase_of_mem (Finset.mem_univ s0), Finset.card_univ, Fintype.card_coe]; omega
          refine (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => hCd_bd j.1 t (x j)).trans_eq ?_
          rw [Finset.prod_const, hc, mul_pow, ← Real.rpow_mul_natCast (by positivity)]
          congr 2; rw [Nat.cast_sub hcard]; push_cast; ring
        have ham : ‖G t j₀ (x s0)‖ * ‖G t j₁ (x s1)‖ ≤ (‖G t j₀ (x s0)‖ ^ 2 + ‖G t j₁ (x s1)‖ ^ 2) / 2 := by
          nlinarith [sq_nonneg (‖G t j₀ (x s0)‖ - ‖G t j₁ (x s1)‖)]
        rw [hsplit, mul_comm (‖G t j₀ (x s0)‖ * ‖G t j₁ (x s1)‖)]
        exact mul_le_mul hrest ham (by positivity) (by positivity)
      have hind_eq (a : Fin k) (ha : a ∈ S) :
          (Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ)) (x ⟨a, ha⟩ 0) = 1 ∧
          (∀ j : {j : Fin k // j ∈ S.erase a},
            (Set.Icc (t - R) (t + R)).indicator (fun _ => (1 : ℝ)) (x ⟨j.1, Finset.mem_of_mem_erase j.2⟩ 0) = 1) :=
        ⟨Set.indicator_of_mem (hall ⟨a, ha⟩) _, fun j => Set.indicator_of_mem (hall ⟨j.1, Finset.mem_of_mem_erase j.2⟩) _⟩
      rw [norm_mul, norm_prod, (hind_eq j₀ hj₀).1, (hind_eq j₁ hj₁).1, one_mul, one_mul]
      simp_rw [(hind_eq j₀ hj₀).2, (hind_eq j₁ hj₁).2, one_mul]
      calc (∏ j : {j : Fin k // j ∈ S}, ‖G t j.1 (x j)‖) *
            ‖truncatedExpect F.toPureWightmanField4D b α h (extendBlockConfig x) S‖
          ≤ (Cd ^ (S.card - 2) * (1 + |t|) ^ (-(3 : ℝ) * ((S.card : ℝ) - 2) / 2) *
              ((‖G t j₀ (x ⟨j₀, hj₀⟩)‖ ^ 2 + ‖G t j₁ (x ⟨j₁, hj₁⟩)‖ ^ 2) / 2)) *
            (C_T * (1 + spatialDiam S (extendBlockConfig x))⁻¹ ^ (4 * (S.card - 1))) :=
            mul_le_mul hG_prod hT (norm_nonneg _) (by positivity)
        _ = coeff * (‖G t j₀ (x ⟨j₀, hj₀⟩)‖ ^ 2 * (1 + spatialDiam S (extendBlockConfig x))⁻¹ ^ (4 * (S.card - 1)) +
              ‖G t j₁ (x ⟨j₁, hj₁⟩)‖ ^ 2 * (1 + spatialDiam S (extendBlockConfig x))⁻¹ ^ (4 * (S.card - 1))) := by
            dsimp only [coeff]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left (hdiam_le j₀ hj₀) (sq_nonneg _))
            (mul_le_mul_of_nonneg_left (hdiam_le j₁ hj₁) (sq_nonneg _))) hcoeff_nn
    · push Not at hall
      obtain ⟨j, hj⟩ := hall
      have hgt : R < |x j 0 - t| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hj
        rcases hj with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hzero : (∏ i : {j : Fin k // j ∈ S}, G t i.1 (x i)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) (hR_supp j.1 t (x j) hgt)
      rw [hzero, zero_mul, norm_zero]
      exact mul_nonneg hcoeff_nn (add_nonneg
        (mul_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _))
          (Finset.prod_nonneg fun _ _ => mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (by positivity)))
        (mul_nonneg (mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _))
          (Finset.prod_nonneg fun _ _ => mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) (by positivity))))
  unfold truncatedBlockIntegral
  calc ‖∫ x : {j : Fin k // j ∈ S} → Momentum, _‖
      ≤ ∫ x : {j : Fin k // j ∈ S} → Momentum, ‖_‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x : {j : Fin k // j ∈ S} → Momentum, coeff * (_ + _) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) ((hint0.add hint1).const_mul coeff) (ae_of_all _ hdom_pt)
    _ = coeff * ((∫ x, _) + (∫ x, _)) := by rw [integral_const_mul, integral_add hint0 hint1]
    _ ≤ coeff * (((2 * R) ^ S.card * C2 * I₃ ^ (S.card - 1)) + ((2 * R) ^ S.card * C2 * I₃ ^ (S.card - 1))) :=
        mul_le_mul_of_nonneg_left (add_le_add hbd0 hbd1) hcoeff_nn
    _ = K * (1 + |t|) ^ (-(3 : ℝ) * ((S.card : ℝ) - 2) / 2) := by dsimp only [coeff, K]; ring

end
end SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D
