/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.WightmanClusterBoost

/-!
# 4D Wightman Spacelike Cluster Property ↔ Unique Vacuum & Free-Field Witnesses

Completes the bidirectional equivalence between the 4D Wightman distributional spacelike cluster
property (`SatisfiesSpacelikeCluster`) and uniqueness of the translation-invariant vacuum ray
(`HasUniqueVacuum`), with NO mass-gap assumption:

1. **`cluster_implies_unique_vacuum`:** Unconditional for every `StandardWightmanField4D ρ H`
   via density of Borchers words and unitarity of spacetime translations.
2. **`unique_vacuum_implies_cluster` & `spacelike_cluster_iff_unique_vacuum`:** Bidirectional
   equivalence for every `StandardWightmanField4D ρ H` with strongly continuous `SL(2, ℂ)` action.
3. **`wightman_reconstruction_with_cluster` (Streater–Wightman Theorem 3-7 with Cluster):**
   When `Continuous ρ.toRealRep`, `reconstructStandardWightmanField S` has a unique
   translation-invariant vacuum ray if and only if `SatisfiesSpacelikeCluster S`.
4. **Concrete Non-Vacuous Witnesses (`freeScalar_hasUniqueVacuum_and_cluster`,
   `freeDirac_hasUniqueVacuum_and_cluster`):** Verifies `HasUniqueVacuum`,
   `SatisfiesSpacelikeCluster`, and reconstructed vacuum uniqueness for both 4D free massive
   Klein–Gordon and 4D free massive Dirac (`m > 0`).
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace ENNReal Real

noncomputable section

/-! ### Section 1: Borchers Word Pairing & Cluster `→` Unique Vacuum -/

private lemma list_ofFn_append' {α : Type*} {p q : ℕ} (u : Fin p → α) (v : Fin q → α) :
    List.ofFn u ++ List.ofFn v = List.ofFn (Fin.append u v) := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  have hi : i < p + q := by simpa using h2
  by_cases hlt : i < p
  · rw [List.getElem_append_left (by simpa using hlt), List.getElem_ofFn, List.getElem_ofFn,
      show (⟨i, hi⟩ : Fin (p + q)) = Fin.castAdd q ⟨i, hlt⟩ from Fin.ext rfl, Fin.append_left]
  · have hge : p ≤ i := Nat.le_of_not_lt hlt
    rw [List.getElem_append_right (by simpa using hge), List.getElem_ofFn, List.getElem_ofFn,
      show (⟨i, hi⟩ : Fin (p + q)) = Fin.natAdd p ⟨i - p, by omega⟩ from Fin.ext (by simp; omega),
      Fin.append_right]; simp

private lemma evalPureStarWord_trans {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) (a : Momentum) (w : ReconWord d) :
    F.U (poincareTrans a) (evalPureStarWord F w : H) =
      (evalPureStarWord F (w.map fun p => (p.1, p.2.1, poincareTestAct (poincareTrans a) p.2.2)) : H) := by
  induction w with
  | nil => simpa [evalPureStarWord] using F.Ω_inv (poincareTrans a)
  | cons p w ih =>
    rcases p with ⟨b, α, f⟩
    have hdom : (⟨F.U (poincareTrans a) (evalPureStarWord F w : H),
        F.domain_poincare_inv (poincareTrans a) (evalPureStarWord F w).2⟩ : F.domain) =
        evalPureStarWord F (w.map fun q => (q.1, q.2.1, poincareTestAct (poincareTrans a) q.2.2)) :=
      Subtype.ext ih
    have hrot : (poincareTrans a).rot⁻¹ = 1 := by simp [poincareTrans]
    simp only [evalPureStarWord, List.map_cons]
    cases b
    · change F.U (poincareTrans a) (F.field α f (evalPureStarWord F w) : H) = _
      rw [F.poincare_covariant (poincareTrans a) α f (evalPureStarWord F w), hrot, hdom]
      simp [Matrix.one_apply, pureFieldOrAdj]
    · change F.U (poincareTrans a) (F.fieldAdj α f (evalPureStarWord F w) : H) = _
      rw [F.fieldAdj_poincare_covariant (poincareTrans a) α f (evalPureStarWord F w), hrot, hdom]
      simp [Matrix.one_apply, pureFieldOrAdj]

private lemma toWightmanDistSystem_cluster_eq_inner {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {n₁ n₂ : ℕ}
    (b₁ : Fin n₁ → Bool) (b₂ : Fin n₂ → Bool)
    (α₁ : Fin n₁ → Fin d) (α₂ : Fin n₂ → Fin d)
    (f₁ : Fin n₁ → TestFn4D) (f₂ : Fin n₂ → TestFn4D) (a : Momentum) :
    let w₁ : ReconWord d := List.ofFn fun i => (b₁ i, α₁ i, f₁ i)
    let w₂ : ReconWord d := List.ofFn fun j => (b₂ j, α₂ j, f₂ j)
    (toWightmanDistSystem F).W (Fin.append b₁ b₂) (Fin.append α₁ α₂)
        (prodSchwartz (Fin.append f₁ (fun j => poincareTestAct (poincareTrans a) (f₂ j)))) =
      ⟪(evalPureStarWord F.toPureWightmanField4D (wordAdj w₁) : H),
        F.U (poincareTrans a) (evalPureStarWord F.toPureWightmanField4D w₂ : H)⟫_ℂ ∧
    (toWightmanDistSystem F).W b₁ α₁ (prodSchwartz f₁) *
        (toWightmanDistSystem F).W b₂ α₂ (prodSchwartz f₂) =
      ⟪(evalPureStarWord F.toPureWightmanField4D (wordAdj w₁) : H), F.Ω⟫_ℂ *
        ⟪F.Ω, (evalPureStarWord F.toPureWightmanField4D w₂ : H)⟫_ℂ := by
  intro w₁ w₂
  have hw₂_map : w₂.map (fun p => (p.1, p.2.1, poincareTestAct (poincareTrans a) p.2.2)) =
      List.ofFn fun j => (b₂ j, α₂ j, poincareTestAct (poincareTrans a) (f₂ j)) := by
    simp [w₂, List.map_ofFn, Function.comp_def]
  have happ : w₁ ++ w₂.map (fun p => (p.1, p.2.1, poincareTestAct (poincareTrans a) p.2.2)) =
      List.ofFn fun k => (Fin.append b₁ b₂ k, Fin.append α₁ α₂ k,
        Fin.append f₁ (fun j => poincareTestAct (poincareTrans a) (f₂ j)) k) := by
    rw [hw₂_map, list_ofFn_append']
    congr 1; funext k; refine Fin.addCases (fun i => by simp) (fun j => by simp) k
  constructor
  · rw [evalPureStarWord_trans, inner_evalPureStarWord_wordAdj, wordAdj_wordAdj, happ]
    exact wightmanDist_prodSchwartz F (Fin.append b₁ b₂) (Fin.append α₁ α₂) _
  · have h1 : (toWightmanDistSystem F).W b₁ α₁ (prodSchwartz f₁) =
        ⟪(evalPureStarWord F.toPureWightmanField4D (wordAdj w₁) : H), F.Ω⟫_ℂ := by
      change wightmanDist F b₁ α₁ (prodSchwartz f₁) = _
      rw [wightmanDist_prodSchwartz]
      have := inner_evalPureStarWord_wordAdj F.toPureWightmanField4D (wordAdj w₁) []
      rw [wordAdj_wordAdj, List.append_nil] at this
      exact this.symm
    have h2 : (toWightmanDistSystem F).W b₂ α₂ (prodSchwartz f₂) =
        ⟪F.Ω, (evalPureStarWord F.toPureWightmanField4D w₂ : H)⟫_ℂ :=
      wightmanDist_prodSchwartz F b₂ α₂ f₂
    rw [h1, h2]

/-- **Spacelike Cluster `→` Unique Translation-Invariant Vacuum (Unconditional):**
For every `StandardWightmanField4D ρ H`, the distributional spacelike cluster property forces
every spacetime-translation-invariant vector to lie in the vacuum ray `ℂ ∙ F.Ω`. -/
theorem cluster_implies_unique_vacuum {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H)
    (hclust : SatisfiesSpacelikeCluster (toWightmanDistSystem F)) :
    HasUniqueVacuum F := by
  let e₃ : Fin 3 → ℝ := ![0, 0, 1]
  have he₃ : IsUnitSpatialVec e₃ := by simp [IsUnitSpatialVec, e₃]
  let V : Submodule ℂ H := Submodule.span ℂ (localPureStarFieldMonomials F.toPureWightmanField4D Set.univ)
  have hword (w₁ w₂ : ReconWord d) :
      Tendsto (fun r : ℝ =>
        ⟪(evalPureStarWord F.toPureWightmanField4D w₁ : H),
          F.U (poincareTrans (spatialShift r e₃)) (evalPureStarWord F.toPureWightmanField4D w₂ : H)⟫_ℂ)
        atTop (𝓝 (⟪(evalPureStarWord F.toPureWightmanField4D w₁ : H), F.Ω⟫_ℂ *
          ⟪F.Ω, (evalPureStarWord F.toPureWightmanField4D w₂ : H)⟫_ℂ)) := by
    let u₁ : ReconWord d := wordAdj w₁
    let n₁ := u₁.length; let n₂ := w₂.length
    let b₁ : Fin n₁ → Bool := fun i => u₁[i.1].1
    let α₁ : Fin n₁ → Fin d := fun i => u₁[i.1].2.1
    let f₁ : Fin n₁ → TestFn4D := fun i => u₁[i.1].2.2
    let b₂ : Fin n₂ → Bool := fun j => w₂[j.1].1
    let α₂ : Fin n₂ → Fin d := fun j => w₂[j.1].2.1
    let f₂ : Fin n₂ → TestFn4D := fun j => w₂[j.1].2.2
    have hu₁ : List.ofFn (fun i => (b₁ i, α₁ i, f₁ i)) = u₁ :=
      List.ext_getElem (by simp [n₁]) fun i _ _ => by simp [b₁, α₁, f₁]
    have hw₂ : List.ofFn (fun j => (b₂ j, α₂ j, f₂ j)) = w₂ :=
      List.ext_getElem (by simp [n₂]) fun j _ _ => by simp [b₂, α₂, f₂]
    have hcl := hclust b₁ b₂ α₁ α₂ f₁ f₂ e₃ he₃
    have hbridge (r : ℝ) := toWightmanDistSystem_cluster_eq_inner F b₁ b₂ α₁ α₂ f₁ f₂ (spatialShift r e₃)
    simp only [hu₁, hw₂, u₁, wordAdj_wordAdj] at hbridge
    simp_rw [(hbridge _).1] at hcl
    rwa [(hbridge 0).2] at hcl
  have hspan (u v : H) (hu : u ∈ V) (hv : v ∈ V) :
      Tendsto (fun r : ℝ => ⟪u, F.U (poincareTrans (spatialShift r e₃)) v⟫_ℂ)
        atTop (𝓝 (⟪u, F.Ω⟫_ℂ * ⟪F.Ω, v⟫_ℂ)) := by
    induction hu using Submodule.span_induction generalizing v with
    | mem x hx =>
      rcases hx with ⟨w₁, _, rfl⟩
      induction hv using Submodule.span_induction with
      | mem y hy => rcases hy with ⟨w₂, _, rfl⟩; exact hword w₁ w₂
      | zero => simp
      | add y₁ y₂ _ _ ih₁ ih₂ => simpa only [map_add, inner_add_right, mul_add] using ih₁.add ih₂
      | smul c y _ ih => simpa only [map_smul, inner_smul_right, mul_left_comm] using ih.const_mul c
    | zero => simp
    | add x₁ x₂ _ _ ih₁ ih₂ => simpa only [inner_add_left, add_mul] using (ih₁ v hv).add (ih₂ v hv)
    | smul c x _ ih => simpa only [inner_smul_left, mul_assoc] using (ih v hv).const_mul (starRingEnd ℂ c)
  have hall (φ : H) :
      Tendsto (fun r : ℝ => ⟪φ, F.U (poincareTrans (spatialShift r e₃)) φ⟫_ℂ)
        atTop (𝓝 (⟪φ, F.Ω⟫_ℂ * ⟪F.Ω, φ⟫_ℂ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let M : ℝ := ‖φ‖ + 1
    have hM_pos : 0 < M := by positivity
    have hδ_pos : 0 < min 1 (ε / (12 * M)) := lt_min one_pos (by positivity)
    obtain ⟨u, hu_dist, huV⟩ := Metric.dense_iff.mp F.vacuum_cyclic φ (min 1 (ε / (12 * M))) hδ_pos
    have hdu : ‖φ - u‖ < min 1 (ε / (12 * M)) := by
      rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hu_dist; exact hu_dist
    have hdu1 : ‖φ - u‖ < 1 := lt_of_lt_of_le hdu (min_le_left _ _)
    have hdu2 : ‖φ - u‖ < ε / (12 * M) := lt_of_lt_of_le hdu (min_le_right _ _)
    have hu_le : ‖u‖ ≤ M := by
      have := norm_sub_norm_le u φ; rw [norm_sub_rev] at this; linarith
    obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp (hspan u u huV huV) (ε / 3) (by positivity)
    refine ⟨R, fun r hr => ?_⟩
    have h1 : ‖⟪φ, F.U (poincareTrans (spatialShift r e₃)) φ⟫_ℂ -
        ⟪u, F.U (poincareTrans (spatialShift r e₃)) u⟫_ℂ‖ ≤ (‖φ‖ + ‖u‖) * ‖φ - u‖ := by
      have hsplit : ⟪φ, F.U (poincareTrans (spatialShift r e₃)) φ⟫_ℂ -
          ⟪u, F.U (poincareTrans (spatialShift r e₃)) u⟫_ℂ =
          ⟪φ - u, F.U (poincareTrans (spatialShift r e₃)) φ⟫_ℂ +
          ⟪u, F.U (poincareTrans (spatialShift r e₃)) (φ - u)⟫_ℂ := by
        rw [inner_sub_left, map_sub, inner_sub_right]; ring
      rw [hsplit]
      calc ‖⟪φ - u, F.U (poincareTrans (spatialShift r e₃)) φ⟫_ℂ +
              ⟪u, F.U (poincareTrans (spatialShift r e₃)) (φ - u)⟫_ℂ‖
          ≤ ‖⟪φ - u, F.U (poincareTrans (spatialShift r e₃)) φ⟫_ℂ‖ +
            ‖⟪u, F.U (poincareTrans (spatialShift r e₃)) (φ - u)⟫_ℂ‖ := norm_add_le _ _
        _ ≤ ‖φ - u‖ * ‖F.U (poincareTrans (spatialShift r e₃)) φ‖ +
            ‖u‖ * ‖F.U (poincareTrans (spatialShift r e₃)) (φ - u)‖ :=
            add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
        _ = (‖φ‖ + ‖u‖) * ‖φ - u‖ := by rw [(F.U _).norm_map, (F.U _).norm_map]; ring
    have h2 : ‖⟪φ, F.Ω⟫_ℂ * ⟪F.Ω, φ⟫_ℂ - ⟪u, F.Ω⟫_ℂ * ⟪F.Ω, u⟫_ℂ‖ ≤ (‖φ‖ + ‖u‖) * ‖φ - u‖ := by
      have hsplit : ⟪φ, F.Ω⟫_ℂ * ⟪F.Ω, φ⟫_ℂ - ⟪u, F.Ω⟫_ℂ * ⟪F.Ω, u⟫_ℂ =
          ⟪φ - u, F.Ω⟫_ℂ * ⟪F.Ω, φ⟫_ℂ + ⟪u, F.Ω⟫_ℂ * ⟪F.Ω, φ - u⟫_ℂ := by
        rw [inner_sub_left, inner_sub_right]; ring
      rw [hsplit]
      calc ‖⟪φ - u, F.Ω⟫_ℂ * ⟪F.Ω, φ⟫_ℂ + ⟪u, F.Ω⟫_ℂ * ⟪F.Ω, φ - u⟫_ℂ‖
          ≤ ‖⟪φ - u, F.Ω⟫_ℂ * ⟪F.Ω, φ⟫_ℂ‖ + ‖⟪u, F.Ω⟫_ℂ * ⟪F.Ω, φ - u⟫_ℂ‖ := norm_add_le _ _
        _ = ‖⟪φ - u, F.Ω⟫_ℂ‖ * ‖⟪F.Ω, φ⟫_ℂ‖ + ‖⟪u, F.Ω⟫_ℂ‖ * ‖⟪F.Ω, φ - u⟫_ℂ‖ := by
            rw [norm_mul, norm_mul]
        _ ≤ (‖φ - u‖ * ‖F.Ω‖) * (‖F.Ω‖ * ‖φ‖) + (‖u‖ * ‖F.Ω‖) * (‖F.Ω‖ * ‖φ - u‖) :=
            add_le_add (mul_le_mul (norm_inner_le_norm _ _) (norm_inner_le_norm _ _) (norm_nonneg _) (by positivity))
              (mul_le_mul (norm_inner_le_norm _ _) (norm_inner_le_norm _ _) (norm_nonneg _) (by positivity))
        _ = (‖φ‖ + ‖u‖) * ‖φ - u‖ := by rw [F.Ω_norm]; ring
    have hprod_lt : (‖φ‖ + ‖u‖) * ‖φ - u‖ < ε / 3 := by
      have hsum_le : ‖φ‖ + ‖u‖ ≤ 2 * M := by linarith
      have hmul : (2 * M) * ‖φ - u‖ < ε / 6 := by
        have := mul_lt_mul_of_pos_left hdu2 (show 0 < 2 * M by positivity)
        have hEq : 2 * M * (ε / (12 * M)) = ε / 6 := by field_simp [hM_pos.ne']; ring
        linarith
      nlinarith [norm_nonneg (φ - u)]
    have hmid : ‖⟪u, F.U (poincareTrans (spatialShift r e₃)) u⟫_ℂ - ⟪u, F.Ω⟫_ℂ * ⟪F.Ω, u⟫_ℂ‖ < ε / 3 := by
      simpa [dist_eq_norm] using hR r hr
    rw [dist_eq_norm]
    have htri := norm_sub_le_norm_sub_add_norm_sub
      ⟪φ, F.U (poincareTrans (spatialShift r e₃)) φ⟫_ℂ
      ⟪u, F.U (poincareTrans (spatialShift r e₃)) u⟫_ℂ
      (⟪φ, F.Ω⟫_ℂ * ⟪F.Ω, φ⟫_ℂ)
    have htri2 := norm_sub_le_norm_sub_add_norm_sub
      ⟪u, F.U (poincareTrans (spatialShift r e₃)) u⟫_ℂ
      (⟪u, F.Ω⟫_ℂ * ⟪F.Ω, u⟫_ℂ)
      (⟪φ, F.Ω⟫_ℂ * ⟪F.Ω, φ⟫_ℂ)
    rw [norm_sub_rev (⟪u, F.Ω⟫_ℂ * ⟪F.Ω, u⟫_ℂ)] at htri2
    linarith
  intro ψ hψ
  let φ : H := ψ - ⟪F.Ω, ψ⟫_ℂ • F.Ω
  have hφ_orth : ⟪F.Ω, φ⟫_ℂ = 0 := by
    simp only [φ, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, F.Ω_norm]; norm_num
  have hφ_inv (a : Momentum) : F.U (poincareTrans a) φ = φ := by
    simp only [φ, map_sub, map_smul, hψ a, F.Ω_inv]
  have hconst : Tendsto (fun _ : ℝ => ⟪φ, φ⟫_ℂ) atTop (𝓝 (0 : ℂ)) := by
    have h := hall φ; simp_rw [hφ_inv, hφ_orth, mul_zero] at h; exact h
  have hφ0 : φ = 0 := inner_self_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hconst)
  rw [sub_eq_zero.mp hφ0]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

/-! ### Section 2: Unique Vacuum `→` Cluster & Streater–Wightman Theorem 3-7 with Cluster -/

/-- **Unique Translation-Invariant Vacuum `→` Spacelike Cluster (NO Mass Gap):**
For every `StandardWightmanField4D ρ H` with strongly continuous `SL(2, ℂ)` action,
`HasUniqueVacuum F` implies `SatisfiesSpacelikeCluster (toWightmanDistSystem F)`. -/
theorem unique_vacuum_implies_cluster {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H)
    (hrot_cont : ∀ ψ : H, Continuous fun A : SL2C => F.U (poincareRot A) ψ)
    (hvac : HasUniqueVacuum F) :
    SatisfiesSpacelikeCluster (toWightmanDistSystem F) := by
  intro n₁ n₂ b₁ b₂ α₁ α₂ f₁ f₂ v hv
  have hbridge (r : ℝ) := toWightmanDistSystem_cluster_eq_inner F b₁ b₂ α₁ α₂ f₁ f₂ (spatialShift r v)
  simp_rw [(hbridge _).1]
  rw [(hbridge 0).2]
  exact vector_cluster_of_unique_vacuum F hrot_cont hvac v hv _ _

/-- **Bidirectional Equivalence (`SatisfiesSpacelikeCluster ↔ HasUniqueVacuum`):**
For every `StandardWightmanField4D ρ H` with strongly continuous `SL(2, ℂ)` action (arbitrary
forward-cone spectrum, no mass-gap assumption). -/
theorem spacelike_cluster_iff_unique_vacuum {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H)
    (hrot_cont : ∀ ψ : H, Continuous fun A : SL2C => F.U (poincareRot A) ψ) :
    SatisfiesSpacelikeCluster (toWightmanDistSystem F) ↔ HasUniqueVacuum F :=
  ⟨cluster_implies_unique_vacuum F, unique_vacuum_implies_cluster F hrot_cont⟩

private lemma continuous_poincareRot_local : Continuous poincareRot := by
  refine continuous_induced_rng.mpr ?_
  change Continuous fun A : SL2C => ((0 : Momentum), A)
  exact continuous_const.prodMk continuous_id

/-- **Streater–Wightman Theorem 3-7 with Cluster Property:**
For any `S : WightmanDistSystem ρ` with continuous `ρ.toRealRep`, the reconstructed field
`reconstructStandardWightmanField S` has a unique translation-invariant vacuum ray if and only if
`S` satisfies the distributional spacelike cluster property. -/
theorem wightman_reconstruction_with_cluster {d : ℕ} {ρ : SpinorRep d}
    (S : WightmanDistSystem ρ) (hρ : Continuous ρ.toRealRep) :
    SatisfiesSpacelikeCluster S ↔ HasUniqueVacuum (reconstructStandardWightmanField S) := by
  have hiff : SatisfiesSpacelikeCluster S ↔
      SatisfiesSpacelikeCluster (toWightmanDistSystem (reconstructStandardWightmanField S)) := by
    unfold SatisfiesSpacelikeCluster
    simp only [toWightmanDistSystem, wightmanDist_reconstructStandardWightmanField]
  have hrot_cont : ∀ ψ : ReconstructedHilbert S,
      Continuous fun A : SL2C => (reconstructStandardWightmanField S).U (poincareRot A) ψ := fun ψ =>
    (reconstructedU_continuous S hρ ψ).comp continuous_poincareRot_local
  exact hiff.trans (spacelike_cluster_iff_unique_vacuum (reconstructStandardWightmanField S) hrot_cont)

/-- Strong continuity of `SL(2, ℂ)` follows automatically for any `StandardWightmanField4D`
whenever `ρ.toRealRep` is continuous, via the unique unitary equivalence with the GNS
reconstruction. -/
theorem rot_continuous_of_continuous_rep {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hρ : Continuous ρ.toRealRep) (ψ : H) :
    Continuous fun A : SL2C => F.U (poincareRot A) ψ := by
  obtain ⟨V, ⟨_, hV_U, _, _⟩, _⟩ :=
    reconstructStandardWightmanField_unique_unitary (toWightmanDistSystem F) F fun _ _ => rfl
  have hconj : (fun A : SL2C => F.U (poincareRot A) ψ) =
      fun A => V ((reconstructStandardWightmanField (toWightmanDistSystem F)).U (poincareRot A) (V.symm ψ)) :=
    funext fun A => by rw [hV_U, V.apply_symm_apply]
  rw [hconj]
  exact V.continuous.comp ((reconstructedU_continuous _ hρ (V.symm ψ)).comp continuous_poincareRot_local)

/-! ### Section 3: Concrete Non-Vacuous Witnesses (Free Massive Scalar & Dirac, `m > 0`) -/

private lemma cexp_phase_ne_one_of_pos {E : ℝ} (hE : 0 < E) :
    ∃ q : ℚ, Complex.exp (I * (((q : ℝ) * E : ℝ) : ℂ)) ≠ 1 := by
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show 1 / E < 2 / E by exact div_lt_div_of_pos_right one_lt_two hE)
  refine ⟨q, fun h => ?_⟩
  have hpos : 0 < (q : ℝ) * E := by
    have := (div_lt_iff₀ hE).mp hq1; linarith
  have hlt : (q : ℝ) * E < Real.pi := by
    have h2 : (q : ℝ) * E < 2 := (lt_div_iff₀ hE).mp hq2
    linarith [Real.pi_gt_three]
  have him := congr_arg Complex.im h
  rw [mul_comm I, Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
  exact (Real.sin_pos_of_pos_of_lt_pi hpos hlt).ne' him

private lemma fock_sector_zero_mem_span {X : Type*} [MeasurableSpace X] {μ : Measure X} [SigmaFinite μ]
    {isBoson : Bool} (Ω₀ ψ₀ : SectorLp μ isBoson 0) (hΩ₀ : ‖Ω₀.1‖ = 1) :
    ψ₀ = ⟪Ω₀.1, ψ₀.1⟫_ℂ • Ω₀ := by
  apply Subtype.ext; apply Lp.ext
  have hΩ_ne : Ω₀.1 Fin.elim0 ≠ 0 := by
    intro h0
    have hae : (Ω₀.1 : (Fin 0 → X) → ℂ) =ᵐ[prodMeasure μ 0] 0 :=
      ae_of_all _ fun q => by rw [Subsingleton.elim q Fin.elim0, h0]; rfl
    have hzero : Ω₀.1 = 0 := Lp.ext (hae.trans (Lp.coeFn_zero ℂ 2 _).symm)
    rw [hzero, norm_zero] at hΩ₀; norm_num at hΩ₀
  have hvol : (prodMeasure μ 0).real Set.univ = (‖Ω₀.1 Fin.elim0‖ ^ 2)⁻¹ := by
    have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) Ω₀.1 Ω₀.1)
    rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) Ω₀.1 Ω₀.1)] at hi
    have hL : (1 : ℝ) = ∫ x, ‖Ω₀.1 x‖ ^ 2 ∂(prodMeasure μ 0) := by
      simpa only [inner_self_eq_norm_sq, hΩ₀, one_pow] using hi
    have hpt : (fun x : Fin 0 → X => ‖Ω₀.1 x‖ ^ 2) = fun _ => ‖Ω₀.1 Fin.elim0‖ ^ 2 :=
      funext fun q => by rw [Subsingleton.elim q Fin.elim0]
    rw [hpt, integral_const, smul_eq_mul] at hL
    exact eq_inv_of_mul_eq_one_left hL.symm
  have hinner : ⟪Ω₀.1, ψ₀.1⟫_ℂ =
      (star (Ω₀.1 Fin.elim0) * ψ₀.1 Fin.elim0) * ((‖Ω₀.1 Fin.elim0‖ ^ 2 : ℝ)⁻¹ : ℂ) := by
    rw [L2.inner_def]
    have hpt : (fun x : Fin 0 → X => ⟪Ω₀.1 x, ψ₀.1 x⟫_ℂ) =
        fun _ => star (Ω₀.1 Fin.elim0) * ψ₀.1 Fin.elim0 :=
      funext fun q => by rw [Subsingleton.elim q Fin.elim0, RCLike.inner_apply]; simp [mul_comm]
    rw [hpt, integral_const, Complex.real_smul, hvol]; push_cast; ring
  filter_upwards [Lp.coeFn_smul ⟪Ω₀.1, ψ₀.1⟫_ℂ Ω₀.1] with q hq
  rw [Submodule.coe_smul_of_tower, hq, Pi.smul_apply, smul_eq_mul, hinner,
    Subsingleton.elim q Fin.elim0]
  have hne : ((‖Ω₀.1 Fin.elim0‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (sq_pos_of_pos (norm_pos_iff.mpr hΩ_ne)).ne'
  have hnorm : star (Ω₀.1 Fin.elim0) * Ω₀.1 Fin.elim0 = ((‖Ω₀.1 Fin.elim0‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  field_simp [hne]; linear_combination ψ₀.1 Fin.elim0 * hnorm.symm

/-- **Concrete Bosonic Witness — 4D Free Massive Klein–Gordon (`m > 0`):**
Has a unique translation-invariant vacuum ray and satisfies the distributional spacelike cluster
property, and its Streater–Wightman reconstruction inherits both. -/
theorem freeScalar_hasUniqueVacuum_and_cluster {m : ℝ} (hm : 0 < m) :
    let F := freeScalarStandardWightmanField hm
    HasUniqueVacuum F ∧
    SatisfiesSpacelikeCluster (toWightmanDistSystem F) ∧
    HasUniqueVacuum (reconstructStandardWightmanField (toWightmanDistSystem F)) := by
  intro F
  have hvac : HasUniqueVacuum F := by
    intro ψ hψ
    have hpos_zero (k : ℕ) (hk : 0 < k) : ψ k = 0 := by
      apply Subtype.ext; apply Lp.ext
      have hae_q (q : ℚ) : ∀ᵐ p ∂(prodMeasure (onShellMeasure m) k),
          Complex.exp (I * (((q : ℝ) * totalFourMom hm p 0 : ℝ) : ℂ)) * (ψ k).1 p = (ψ k).1 p := by
        have hsec := congr_arg (fun v : BosonicFockHilbert m => (v k).1) (hψ ![(q : ℝ), 0, 0, 0])
        change fockLpUnitary hm k (poincareTrans ![(q : ℝ), 0, 0, 0]) (ψ k).1 = (ψ k).1 at hsec
        filter_upwards [fockLpUnitary_coeFn hm k (poincareTrans ![(q : ℝ), 0, 0, 0]) (ψ k).1] with p hp
        have h1 : (fockLpUnitary hm k (poincareTrans ![(q : ℝ), 0, 0, 0]) (ψ k).1) p = (ψ k).1 p :=
          congr_fun (congr_arg (fun g : Lp ℂ 2 (prodMeasure (onShellMeasure m) k) => (g : _ → ℂ)) hsec) p
        have hboost : boostSpatialPi hm (poincareTrans ![(q : ℝ), 0, 0, 0]).rot⁻¹ p = p :=
          funext fun j => by
            change boostSpatial hm (1 : SL2C)⁻¹ (p j) = p j
            rw [inv_one, boostSpatial_one]; rfl
        have h2 : fockPhase hm (poincareTrans ![(q : ℝ), 0, 0, 0]).trans p * (ψ k).1 p = (ψ k).1 p := by
          rw [hboost] at hp; exact hp.symm.trans h1
        simpa [fockPhase, minkDot, poincareTrans] using h2
      filter_upwards [ae_all_iff.mpr hae_q, Lp.coeFn_zero ℂ 2 (prodMeasure (onShellMeasure m) k)] with p hp h0
      change (ψ k).1 p = (0 : Lp ℂ 2 (prodMeasure (onShellMeasure m) k)) p
      rw [h0, Pi.zero_apply]
      have hE_pos : 0 < totalFourMom hm p 0 := by
        simp only [totalFourMom, Finset.sum_apply, onShellFourMom_zero]
        exact Finset.sum_pos (fun i _ => massShellEnergy_pos hm (p i)) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      obtain ⟨q, hq⟩ := cexp_phase_ne_one_of_pos hE_pos
      have hsub : (Complex.exp (I * (((q : ℝ) * totalFourMom hm p 0 : ℝ) : ℂ)) - 1) * (ψ k).1 p = 0 := by
        linear_combination hp q
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hq)
    have hΩ₀_norm : ‖(F.Ω 0).1‖ = 1 := by
      have h1 : ‖(F.Ω 0).1‖ ^ 2 = 1 := by
        have hsum := bosonicFockHilbert_norm_sq_eq_tsum m F.Ω
        rw [F.Ω_norm, one_pow, tsum_eq_single 0] at hsum
        · exact hsum.symm
        · intro n hn
          rw [show F.Ω n = 0 from DFinsupp.single_eq_of_ne hn, norm_zero, zero_pow two_ne_zero]
      nlinarith [norm_nonneg (F.Ω 0).1]
    have hψ_eq : ψ = ⟪(F.Ω 0).1, (ψ 0).1⟫_ℂ • F.Ω := by
      refine lp.ext (funext fun n => ?_)
      cases n with
      | zero => exact fock_sector_zero_mem_span (F.Ω 0) (ψ 0) hΩ₀_norm
      | succ k =>
        rw [hpos_zero (k + 1) (Nat.succ_pos k)]
        change 0 = ⟪(F.Ω 0).1, (ψ 0).1⟫_ℂ • F.Ω (k + 1)
        rw [show F.Ω (k + 1) = 0 from DFinsupp.single_eq_of_ne (Nat.succ_ne_zero k), smul_zero]
    rw [hψ_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hρ_cont : Continuous scalarSpinorRep.toRealRep := continuous_const
  have hcl : SatisfiesSpacelikeCluster (toWightmanDistSystem F) :=
    unique_vacuum_implies_cluster F (rot_continuous_of_continuous_rep F hρ_cont) hvac
  exact ⟨hvac, hcl, (wightman_reconstruction_with_cluster (toWightmanDistSystem F) hρ_cont).mp hcl⟩

/-- **Concrete Fermionic Witness — 4D Free Massive Dirac (`m > 0`):**
Has a unique translation-invariant vacuum ray and satisfies the distributional spacelike cluster
property, and its Streater–Wightman reconstruction inherits both. -/
theorem freeDirac_hasUniqueVacuum_and_cluster {m : ℝ} (hm : 0 < m) :
    let F := freeDiracStandardWightmanField hm
    HasUniqueVacuum F ∧
    SatisfiesSpacelikeCluster (toWightmanDistSystem F) ∧
    HasUniqueVacuum (reconstructStandardWightmanField (toWightmanDistSystem F)) := by
  intro F
  have hvac : HasUniqueVacuum F := by
    intro ψ hψ
    have hpos_zero (k : ℕ) (hk : 0 < k) : ψ k = 0 := by
      apply Subtype.ext; apply Lp.ext
      have hae_q (q : ℚ) : ∀ᵐ x ∂(prodMeasure (diracModeMeasure m) k),
          Complex.exp (I * (((q : ℝ) * totalDiracFourMom hm x 0 : ℝ) : ℂ)) * (ψ k).1 x = (ψ k).1 x := by
        have hsec := congr_arg (fun v : FermionicFockHilbert m => (v k).1) (hψ ![(q : ℝ), 0, 0, 0])
        change diracLpUnitary hm k (poincareTrans ![(q : ℝ), 0, 0, 0]) (ψ k).1 = (ψ k).1 at hsec
        filter_upwards [diracLpUnitary_coeFn hm k (poincareTrans ![(q : ℝ), 0, 0, 0]) (ψ k).1] with x hx
        have h1 : (diracLpUnitary hm k (poincareTrans ![(q : ℝ), 0, 0, 0]) (ψ k).1) x = (ψ k).1 x :=
          congr_fun (congr_arg (fun g : Lp ℂ 2 (prodMeasure (diracModeMeasure m) k) => (g : _ → ℂ)) hsec) x
        have hW (i : Fin k) : diracWignerRot hm (poincareTrans ![(q : ℝ), 0, 0, 0]).rot (x i).2.2 = 1 :=
          wignerRotSU2_one hm _
        have hterm (s' : Fin k → Fin 2) :
            (∏ i : Fin k, wignerSpinHalfMat (x i).1 (diracWignerRot hm (poincareTrans ![(q : ℝ), 0, 0, 0]).rot (x i).2.2) (x i).2.1 (s' i)) =
              if s' = (fun i => (x i).2.1) then 1 else 0 := by
          simp_rw [hW, wignerSpinHalfMat_one, Matrix.one_apply]
          by_cases hs : s' = fun i => (x i).2.1
          · subst hs; simp
          · rw [if_neg hs]
            have hex : ∃ i : Fin k, (x i).2.1 ≠ s' i := by
              by_contra hall; push Not at hall; exact hs (funext fun i => (hall i).symm)
            rcases hex with ⟨i, hi⟩
            exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
        have hx_eq : (fun i : Fin k => ((x i).1, (x i).2.1,
            boostSpatial hm (poincareTrans ![(q : ℝ), 0, 0, 0]).rot⁻¹ (x i).2.2)) = x :=
          funext fun i => by
            change ((x i).1, (x i).2.1, boostSpatial hm (1 : SL2C)⁻¹ (x i).2.2) = x i
            rw [inv_one, boostSpatial_one]; rfl
        have hraw : diracLpUnitaryRaw hm (poincareTrans ![(q : ℝ), 0, 0, 0]) (ψ k).1 x =
            diracFockPhase hm (poincareTrans ![(q : ℝ), 0, 0, 0]).trans x * (ψ k).1 x := by
          unfold diracLpUnitaryRaw
          simp_rw [hterm, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, hx_eq]
        have h2 : diracFockPhase hm (poincareTrans ![(q : ℝ), 0, 0, 0]).trans x * (ψ k).1 x = (ψ k).1 x := by
          rw [← hraw, ← hx, h1]
        simpa [diracFockPhase, minkDot, poincareTrans] using h2
      filter_upwards [ae_all_iff.mpr hae_q, Lp.coeFn_zero ℂ 2 (prodMeasure (diracModeMeasure m) k)] with x hx h0
      change (ψ k).1 x = (0 : Lp ℂ 2 (prodMeasure (diracModeMeasure m) k)) x
      rw [h0, Pi.zero_apply]
      have hE_pos : 0 < totalDiracFourMom hm x 0 := by
        simp only [totalDiracFourMom, Finset.sum_apply, onShellFourMom_zero]
        exact Finset.sum_pos (fun i _ => massShellEnergy_pos hm (x i).2.2) ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      obtain ⟨q, hq⟩ := cexp_phase_ne_one_of_pos hE_pos
      have hsub : (Complex.exp (I * (((q : ℝ) * totalDiracFourMom hm x 0 : ℝ) : ℂ)) - 1) * (ψ k).1 x = 0 := by
        linear_combination hx q
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hq)
    have hΩ₀_norm : ‖(F.Ω 0).1‖ = 1 := by
      have h1 : ‖(F.Ω 0).1‖ ^ 2 = 1 := by
        have h := congr_arg Complex.re (fermionicDomEmbed_inner m (diracVac m) (diracVac m))
        rw [fockInner_vac_vac, Complex.one_re] at h
        have h2 : ⟪fermionicFockVac m, fermionicFockVac m⟫_ℂ = ⟪(F.Ω 0).1, (F.Ω 0).1⟫_ℂ := by
          rw [lp.inner_eq_tsum, tsum_eq_single 0]
          · rfl
          · intro n hn
            change ⟪fermionicFockVac m n, fermionicFockVac m n⟫_ℂ = 0
            rw [show fermionicFockVac m n = 0 from DFinsupp.single_eq_of_ne hn, inner_zero_left]
        have h3 := congr_arg Complex.re h2
        change (⟪fermionicFockVac m, fermionicFockVac m⟫_ℂ).re = 1 at h
        rw [h, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] at h3
        exact h3.symm
      nlinarith [norm_nonneg (F.Ω 0).1]
    have hψ_eq : ψ = ⟪(F.Ω 0).1, (ψ 0).1⟫_ℂ • F.Ω := by
      refine lp.ext (funext fun n => ?_)
      cases n with
      | zero => exact fock_sector_zero_mem_span (F.Ω 0) (ψ 0) hΩ₀_norm
      | succ k =>
        rw [hpos_zero (k + 1) (Nat.succ_pos k)]
        change 0 = ⟪(F.Ω 0).1, (ψ 0).1⟫_ℂ • F.Ω (k + 1)
        rw [show F.Ω (k + 1) = 0 from DFinsupp.single_eq_of_ne (Nat.succ_ne_zero k), smul_zero]
    rw [hψ_eq]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hρ_cont : Continuous diracSpinorRep4D.toRealRep := by
    have hA : Continuous fun A : SL2C => A.1 := continuous_subtype_val
    have hinv : Continuous fun A : SL2C => (A⁻¹).1 := hA.comp (continuous_inv (G := SL2C))
    have hA_ent (r c : Fin 2) : Continuous fun A : SL2C => A.1 r c :=
      (continuous_apply c).comp ((continuous_apply r).comp hA)
    have hinv_ent (r c : Fin 2) : Continuous fun A : SL2C => (starRingEnd ℂ) ((A⁻¹).1 r c) :=
      Complex.continuous_conj.comp ((continuous_apply c).comp ((continuous_apply r).comp hinv))
    refine continuous_pi fun i => continuous_pi fun j => ?_
    fin_cases i <;> fin_cases j <;>
      simp only [diracSpinorRep4D, SpinorRep.toRealRep, MonoidHom.comp_apply, realSL2CEmbed,
        MonoidHom.coe_mk, OneHom.coe_mk, sl2cAdjInv, block4, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.zero_apply,
        Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
      first
      | exact continuous_const
      | exact hA_ent _ _
      | exact hinv_ent _ _
  have hcl : SatisfiesSpacelikeCluster (toWightmanDistSystem F) :=
    unique_vacuum_implies_cluster F (rot_continuous_of_continuous_rep F hρ_cont) hvac
  exact ⟨hvac, hcl, (wightman_reconstruction_with_cluster (toWightmanDistSystem F) hρ_cont).mp hcl⟩

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
