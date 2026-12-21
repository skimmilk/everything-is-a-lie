/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.General.MatrixLieExpSurjChart
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Exponential-Map Surjectivity for Connected Compact Matrix Lie Groups (`G ≤ O(n)` and `G ≤ U(n)`)

Builds on `CompactMatrixLieExpSurjBase` and `CompactMatrixLieExpSurjChart` to prove surjectivity
of the matrix exponential map `NormedSpace.exp : 𝔤 → G` using only elementary calculus and
compactness (no Riemannian geometry, Hopf–Rinow, or degree theory):
1. `compact_orth_subgroup_exp_surjective`: discrete geodesic energy minimizer on `G^{m-1}` whose
   first-order variation forces `frobInner (matSinh X_k - matSinh X_{k+1}) Z = 0` for all `Z ∈ 𝔤`,
   hence `X_k = X_{k+1}` by `frobInner_matSinh_sub_ge`, yielding `g = exp (m • X_0)`.
2. `compact_unitary_subgroup_exp_surjective`: complex unitary corollary for connected closed
   subgroups `G ≤ Matrix.unitaryGroup ι ℂ` via the block realification `M ↦ [Re M, -Im M; Im M, Re M]`.
-/

namespace EverythingIsALie.CompactLie
open scoped Matrix BigOperators
noncomputable section

/-! ### 1. Discrete Geodesic Energy Minimizer and Surjectivity on Connected `G ≤ O(ι)` -/

section OrthSurj

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def chainVertex {G : Type*} [One G] (g : G) (r : ℕ) (x : Fin r → G) (k : Fin (r + 2)) : G :=
  if h0 : k.1 = 0 then 1 else if hr : k.1 ≤ r then x ⟨k.1 - 1, by omega⟩ else g

private def chainStep {G : Type*} [Group G] (g : G) (r : ℕ) (x : Fin r → G) (k : Fin (r + 1)) : G :=
  (chainVertex g r x k.castSucc)⁻¹ * chainVertex g r x k.succ

private lemma prod_chainStep_eq {G : Type*} [Group G] (g : G) (r : ℕ) (x : Fin r → G) :
    ((List.finRange (r + 1)).map (chainStep g r x)).prod = g := by
  have haux : ∀ m : ℕ, (hm : m ≤ r + 1) →
      (((List.finRange (r + 1)).take m).map (chainStep g r x)).prod =
        chainVertex g r x ⟨m, by omega⟩ := fun m => by
    induction m with
    | zero => intro _; simp [chainVertex]
    | succ k ih =>
      intro hk
      have htake : (List.finRange (r + 1)).take (k + 1) =
          (List.finRange (r + 1)).take k ++ [⟨k, by omega⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]; simp
      rw [htake, List.map_append, List.prod_append, ih (by omega), List.map_singleton,
        List.prod_singleton, chainStep]
      change chainVertex g r x ⟨k, by omega⟩ *
        ((chainVertex g r x ⟨k, by omega⟩)⁻¹ * chainVertex g r x ⟨k + 1, by omega⟩) = _
      group
  have h := haux (r + 1) le_rfl
  rw [List.take_of_length_le (by simp)] at h
  simpa [chainVertex] using h

private lemma hasDerivAt_trace_mul_exp_zero (U Z : Matrix ι ι ℝ) :
    HasDerivAt (fun t : ℝ => (U * NormedSpace.exp (t • Z)).trace) (U * Z).trace 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun k _ => ?_
  have hd := (hasDerivAt_exp_smul_entry Z k i 0).const_mul (U i k)
  simpa [zero_smul, NormedSpace.exp_zero, Matrix.mul_one] using hd

private lemma hasDerivAt_trace_exp_neg_mul_zero (U Z : Matrix ι ι ℝ) :
    HasDerivAt (fun t : ℝ => (NormedSpace.exp ((-t) • Z) * U).trace) (-(Z * U).trace) 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum (u := Finset.univ) fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum (u := Finset.univ) fun k _ => ?_
  have hneg : HasDerivAt (fun t : ℝ => -t) (-1) 0 := hasDerivAt_neg (0 : ℝ)
  have hcomp : HasDerivAt (fun t : ℝ => NormedSpace.exp ((-t) • Z) i k)
      ((Z * NormedSpace.exp ((0 : ℝ) • Z)) i k * (-1)) 0 := by
    simpa [Function.comp_def] using (hasDerivAt_exp_smul_entry Z i k (-0)).comp 0 hneg
  have hd := hcomp.mul_const (U k i)
  simpa [zero_smul, NormedSpace.exp_zero, Matrix.mul_one, neg_mul] using hd

/-- **Main Theorem (Compact Orthogonal Matrix Lie Groups):** the matrix exponential map
`NormedSpace.exp : 𝔤 → G` is surjective for every connected closed subgroup `G ≤ O(ι)`. -/
theorem compact_orth_subgroup_exp_surjective
    (G : Subgroup (Matrix.orthogonalGroup ι ℝ))
    (hG_closed : IsClosed (G : Set (Matrix.orthogonalGroup ι ℝ)))
    (hG_conn : PreconnectedSpace G)
    (𝔤 : Submodule ℝ (Matrix ι ι ℝ))
    (hskew : ∀ X ∈ 𝔤, Xᵀ = -X)
    (hexp : ∀ X ∈ 𝔤, ∀ t : ℝ, ∃ g ∈ G, g.1 = NormedSpace.exp (t • X))
    (hmax : ∀ X : Matrix ι ι ℝ, Xᵀ = -X →
      (∀ t : ℝ, ∃ g ∈ G, g.1 = NormedSpace.exp (t • X)) → X ∈ 𝔤)
    (g : G) :
    ∃ X ∈ 𝔤, g.1.1 = NormedSpace.exp X := by
  let _ : IsTopologicalGroup (Matrix.orthogonalGroup ι ℝ) := isTopologicalGroup_orthogonalGroup
  let _ : IsTopologicalGroup G := inferInstance
  let _ : CompactSpace (Matrix.orthogonalGroup ι ℝ) :=
    isCompact_iff_compactSpace.mp isCompact_orthogonalGroup_set
  let _ : CompactSpace G := isCompact_iff_compactSpace.mp hG_closed.isCompact
  obtain ⟨ε, hεpos, hlocal⟩ := compact_orth_subgroup_local_exp G hG_closed 𝔤 hskew hexp hmax
  -- Step 1: Connectedness shows `g` is a finite product of exponentials `exp X` (`X ∈ 𝔤`).
  let H : Subgroup G :=
    { carrier := { h | ∃ l : List 𝔤, h.1.1 = (l.map fun X => NormedSpace.exp X.1).prod }
      one_mem' := ⟨[], by simp⟩
      mul_mem' := fun {a b} ⟨la, hla⟩ ⟨lb, hlb⟩ =>
        ⟨la ++ lb, by change a.1.1 * b.1.1 = _; rw [hla, hlb, List.map_append, List.prod_append]⟩
      inv_mem' := fun {a} ⟨l, hl⟩ => by
        refine ⟨l.reverse.map fun X => -X, ?_⟩
        change (a.1⁻¹).1 = _
        rw [orth_inv_val_gen, hl, List.map_map]
        have hrev : ∀ L : List 𝔤, (L.map fun X => NormedSpace.exp X.1).prodᵀ =
            (L.reverse.map ((fun X : 𝔤 => NormedSpace.exp X.1) ∘ fun X => -X)).prod := fun L => by
          induction L with
          | nil => simp
          | cons X tl ih =>
            simp only [List.map_cons, List.prod_cons, Matrix.transpose_mul, List.reverse_cons,
              List.map_append, List.prod_append, List.map_nil, List.prod_nil, mul_one,
              Function.comp_apply, NegMemClass.coe_neg, exp_transpose, hskew X.1 X.2, ih]
        exact hrev l }
  have hU_open : IsOpen { u : G | frobNormSq (u.1.1 - 1) < ε ^ 2 } :=
    isOpen_lt (continuous_frobNormSq.comp
      (((continuous_subtype_val.comp continuous_subtype_val).sub continuous_const))) continuous_const
  have hU_sub : { u : G | frobNormSq (u.1.1 - 1) < ε ^ 2 } ⊆ (H : Set G) := fun u hu => by
    obtain ⟨X, hX, _, hXu⟩ := hlocal u.1 u.2 hu
    exact ⟨[⟨X, hX⟩], by simp [hXu]⟩
  have hH_open : IsOpen (H : Set G) := by
    rw [isOpen_iff_mem_nhds]; intro h hh
    have h1U : (1 : G) ∈ { u : G | frobNormSq (u.1.1 - 1) < ε ^ 2 } := by
      simp [frobNormSq, frobInner, sq_pos_of_pos hεpos]
    have hmem := ((Homeomorph.mulLeft h).isOpenMap _ hU_open).mem_nhds ⟨1, h1U, mul_one h⟩
    refine Filter.mem_of_superset hmem ?_
    rintro _ ⟨u, hu, rfl⟩; exact H.mul_mem hh (hU_sub hu)
  have hH_closed : IsClosed (H : Set G) := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]; intro x hx
    have hmem := ((Homeomorph.mulLeft x).isOpenMap _ hH_open).mem_nhds ⟨1, H.one_mem, mul_one x⟩
    refine Filter.mem_of_superset hmem ?_
    rintro _ ⟨h, hh, rfl⟩ hxh; exact hx (by simpa using H.mul_mem hxh (H.inv_mem hh))
  have hgH : g ∈ H := by
    have huniv : (H : Set G) = Set.univ := IsClopen.eq_univ ⟨hH_closed, hH_open⟩ ⟨1, H.one_mem⟩
    show g ∈ (H : Set G); rw [huniv]; trivial
  obtain ⟨l, hl⟩ := hgH
  cases l with
  | nil => exact ⟨0, 𝔤.zero_mem, by simpa [NormedSpace.exp_zero] using hl⟩
  | cons X₀ tl =>
    -- Step 2: Subdivide each factor into `N` equal steps so discrete energy `< ε²`.
    let l : List 𝔤 := X₀ :: tl
    have hp_pos : 0 < l.length := by simp [l]
    let M : ℝ := (l.map fun X => ‖FrobMat.of X.1‖).foldr max 0
    have hM_nn : 0 ≤ M := by
      have aux : ∀ L : List ℝ, 0 ≤ L.foldr max 0 := fun L => by
        induction L with | nil => exact le_rfl | cons a t ih => exact le_max_of_le_right ih
      exact aux _
    have hM_ge : ∀ X ∈ l, ‖FrobMat.of X.1‖ ≤ M := by
      have aux : ∀ (L : List ℝ) (a : ℝ), a ∈ L → a ≤ L.foldr max 0 := fun L a => by
        induction L with
        | nil => simp
        | cons b t ih =>
          intro h; rcases List.mem_cons.mp h with rfl | ht
          · exact le_max_left _ _
          · exact le_max_of_le_right (ih ht)
      intro X hX; exact aux _ _ (List.mem_map.mpr ⟨X, hX, rfl⟩)
    obtain ⟨N, hN_gt⟩ := exists_nat_gt (max (M + 1) ((l.length : ℝ) * (M * Real.exp 1) ^ 2 / ε ^ 2))
    have hN_pos : 0 < N := by
      have h1 : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_trans (by linarith) (le_max_left _ _)) hN_gt
      exact_mod_cast (by linarith : (0 : ℝ) < N)
    have hN_ge_M : M + 1 ≤ (N : ℝ) := le_of_lt ((le_max_left _ _).trans_lt hN_gt)
    have hN_en : (l.length : ℝ) * (M * Real.exp 1) ^ 2 / (N : ℝ) < ε ^ 2 := by
      have h := (le_max_right _ _).trans_lt hN_gt
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]; rw [div_lt_iff₀ (sq_pos_of_pos hεpos)] at h; linarith
    have hexp_piece (X : 𝔤) : ∃ u : G, u.1.1 = NormedSpace.exp ((N : ℝ)⁻¹ • X.1) := by
      obtain ⟨u, huG, huEq⟩ := hexp X.1 X.2 (N : ℝ)⁻¹; exact ⟨⟨u, huG⟩, huEq⟩
    choose piece hpiece using hexp_piece
    have hval_prod : ∀ L : List G, (L.prod).1.1 = (L.map fun u : G => u.1.1).prod := fun L => by
      induction L with
      | nil => rfl
      | cons a t ih =>
        simp only [List.prod_cons, List.map_cons, Subgroup.coe_mul, Submonoid.coe_mul, ih]
    let L' : List G := l.flatMap fun X => List.replicate N (piece X)
    have hL'_len : L'.length = l.length * N := by
      simp [L', List.length_flatMap, List.map_const', List.sum_replicate]
    have hL'_prod : L'.prod = g := by
      apply Subtype.ext; apply Subtype.ext; rw [hval_prod, hl]
      have hfm : ∀ L : List 𝔤,
          ((L.flatMap fun X => List.replicate N (piece X)).map fun u : G => u.1.1).prod =
            (L.map fun X => NormedSpace.exp X.1).prod := fun L => by
        induction L with
        | nil => simp
        | cons X rest ih =>
          simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_cons,
            List.prod_cons, ih, List.map_replicate, List.prod_replicate, hpiece X]
          rw [← exp_nsmul_mat, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (ne_of_gt hN_pos)),
            one_smul]
      exact hfm l
    have hL'_bound : ∀ u ∈ L', frobNormSq (u.1.1 - 1) ≤ (M * Real.exp 1 / (N : ℝ)) ^ 2 := by
      intro u hu; obtain ⟨X, hXl, hrep⟩ := List.mem_flatMap.mp hu
      rw [List.eq_of_mem_replicate hrep, hpiece X, ← FrobMat.norm_sq_eq_frobNormSq]
      have hXle : ‖FrobMat.of ((N : ℝ)⁻¹ • X.1)‖ ≤ M / (N : ℝ) := by
        rw [FrobMat.of_smul, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr hN_pos)), div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (hM_ge X hXl) (by positivity)
      have hXle1 : ‖FrobMat.of ((N : ℝ)⁻¹ • X.1)‖ ≤ 1 := hXle.trans <| by
        rw [div_le_one (Nat.cast_pos.mpr hN_pos)]; linarith
      have h1 : ‖FrobMat.of (NormedSpace.exp ((N : ℝ)⁻¹ • X.1) - 1)‖ ≤ M * Real.exp 1 / (N : ℝ) := by
        calc ‖FrobMat.of (NormedSpace.exp ((N : ℝ)⁻¹ • X.1) - 1)‖
            ≤ ‖FrobMat.of ((N : ℝ)⁻¹ • X.1)‖ * Real.exp ‖FrobMat.of ((N : ℝ)⁻¹ • X.1)‖ :=
              norm_exp_sub_one_le _
          _ ≤ (M / (N : ℝ)) * Real.exp 1 :=
              mul_le_mul hXle (Real.exp_le_exp.mpr hXle1) (le_of_lt (Real.exp_pos _)) (by positivity)
          _ = M * Real.exp 1 / (N : ℝ) := by ring
      nlinarith [norm_nonneg (FrobMat.of (NormedSpace.exp ((N : ℝ)⁻¹ • X.1) - 1))]
    -- Step 3: Minimize discrete energy `E : (Fin r → G) → ℝ` over compact `Fin r → G`.
    have hm_pos : 0 < L'.length := by rw [hL'_len]; exact Nat.mul_pos hp_pos hN_pos
    let r : ℕ := L'.length - 1
    have hr_succ : r + 1 = L'.length := Nat.sub_add_cancel hm_pos
    let E : (Fin r → G) → ℝ := fun x => ∑ k : Fin (r + 1), frobNormSq ((chainStep g r x k).1.1 - 1)
    let x_init : Fin r → G := fun i => (L'.take (i.1 + 1)).prod
    have hinit_step (k : Fin (r + 1)) : chainStep g r x_init k = L'[k.1]'(by omega) := by
      have hv (j : Fin (r + 2)) : chainVertex g r x_init j = (L'.take j.1).prod := by
        unfold chainVertex; split_ifs with h0 hr
        · simp [h0]
        · dsimp only [x_init]; congr 2; omega
        · rw [List.take_of_length_le (by omega), hL'_prod]
      rw [chainStep, hv k.castSucc, hv k.succ]
      have htake : L'.take (k.1 + 1) = L'.take k.1 ++ [L'[k.1]'(by omega)] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; simp
      change ((L'.take k.1).prod)⁻¹ * (L'.take (k.1 + 1)).prod = _
      rw [htake, List.prod_append, List.prod_singleton]; group
    have hE_init : E x_init < ε ^ 2 := by
      have hsum_le : E x_init ≤ ((r + 1 : ℕ) : ℝ) * (M * Real.exp 1 / (N : ℝ)) ^ 2 := by
        calc E x_init = ∑ k : Fin (r + 1), frobNormSq ((L'[k.1]'(by omega)).1.1 - 1) :=
              Finset.sum_congr rfl fun k _ => by rw [hinit_step k]
          _ ≤ ∑ _k : Fin (r + 1), (M * Real.exp 1 / (N : ℝ)) ^ 2 :=
              Finset.sum_le_sum fun k _ => hL'_bound _ (List.getElem_mem _)
          _ = ((r + 1 : ℕ) : ℝ) * (M * Real.exp 1 / (N : ℝ)) ^ 2 := by simp
      have hsimp : ((r + 1 : ℕ) : ℝ) * (M * Real.exp 1 / (N : ℝ)) ^ 2 =
          (l.length : ℝ) * (M * Real.exp 1) ^ 2 / (N : ℝ) := by
        rw [hr_succ, hL'_len, Nat.cast_mul]
        have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hN_pos); field_simp
      linarith
    have hE_cont : Continuous E := by
      refine continuous_finsetSum _ fun k _ => continuous_frobNormSq.comp ?_
      have hv_cont (j : Fin (r + 2)) : Continuous (fun x : Fin r → G => chainVertex g r x j) := by
        unfold chainVertex; split_ifs
        · exact continuous_const
        · exact continuous_apply _
        · exact continuous_const
      exact ((continuous_subtype_val.comp continuous_subtype_val).comp
        ((hv_cont k.castSucc).inv.mul (hv_cont k.succ))).sub continuous_const
    obtain ⟨x₀, -, hmin⟩ := isCompact_univ.exists_isMinOn ⟨fun _ => 1, Set.mem_univ _⟩ hE_cont.continuousOn
    have hE_min : E x₀ < ε ^ 2 := (hmin (Set.mem_univ x_init)).trans_lt hE_init
    have hstep_small (k : Fin (r + 1)) : frobNormSq ((chainStep g r x₀ k).1.1 - 1) < ε ^ 2 :=
      (Finset.single_le_sum (f := fun j : Fin (r + 1) => frobNormSq ((chainStep g r x₀ j).1.1 - 1))
        (fun _ _ => frobNormSq_nonneg _) (Finset.mem_univ k)).trans_lt hE_min
    have hstep_exp (k : Fin (r + 1)) : ∃ X ∈ 𝔤, frobNormSq X ≤ (1 / 2) ^ 2 ∧
        NormedSpace.exp X = (chainStep g r x₀ k).1.1 :=
      hlocal (chainStep g r x₀ k).1 (chainStep g r x₀ k).2 (hstep_small k)
    choose X hX_mem hX_le hX_eq using hstep_exp
    -- Step 4: First-order variation at each interior vertex `j : Fin r` forces `X j = X (j + 1)`.
    have hX_adj (j : Fin r) : X j.castSucc = X j.succ := by
      have horth (Z : Matrix ι ι ℝ) (hZ : Z ∈ 𝔤) :
          frobInner (matSinh (X j.castSucc) - matSinh (X j.succ)) Z = 0 := by
        have hstep_g (t : ℝ) : ∃ h : G, h.1.1 = NormedSpace.exp (t • Z) := by
          obtain ⟨h, hhG, hhEq⟩ := hexp Z hZ t; exact ⟨⟨h, hhG⟩, hhEq⟩
        choose gZ hgZ using hstep_g
        let U₁ := (chainStep g r x₀ j.castSucc).1.1
        let U₂ := (chainStep g r x₀ j.succ).1.1
        let f : ℝ → ℝ := fun t => (U₁ * NormedSpace.exp (t • Z) + NormedSpace.exp ((-t) • Z) * U₂).trace
        have hf_max : IsLocalMax f 0 := Filter.Eventually.of_forall fun t => by
          let xt : Fin r → G := Function.update x₀ j (x₀ j * gZ t)
          have hle : E x₀ ≤ E xt := hmin (Set.mem_univ xt)
          have hv_eq (v : Fin (r + 2)) (hv : v.1 ≠ j.1 + 1) :
              chainVertex g r xt v = chainVertex g r x₀ v := by
            unfold chainVertex; split_ifs with h0 hr
            · rfl
            · exact Function.update_of_ne (by intro he; apply hv; have := congrArg Fin.val he; dsimp at this; omega) _ _
            · rfl
          have hne_step (k : Fin (r + 1)) (h1 : k ≠ j.castSucc) (h2 : k ≠ j.succ) :
              chainStep g r xt k = chainStep g r x₀ k := by
            rw [chainStep, chainStep,
              hv_eq k.castSucc (by intro h; apply h2; ext; dsimp at h ⊢; omega),
              hv_eq k.succ (by intro h; apply h1; ext; dsimp at h ⊢; omega)]
          have hv1_t : chainVertex g r xt ⟨j.1 + 1, by omega⟩ = x₀ j * gZ t := by
            unfold chainVertex; simp [show j.1 + 1 ≤ r by omega, xt]
          have hv1_0 : chainVertex g r x₀ ⟨j.1 + 1, by omega⟩ = x₀ j := by
            unfold chainVertex; simp [show j.1 + 1 ≤ r by omega]
          have hst1 : (chainStep g r xt j.castSucc).1.1 = U₁ * NormedSpace.exp (t • Z) := by
            have hv0 := hv_eq j.castSucc.castSucc (by simp)
            have hgrp : chainStep g r xt j.castSucc = chainStep g r x₀ j.castSucc * gZ t := by
              rw [chainStep, chainStep, hv0]; change _ * chainVertex g r xt ⟨j.1 + 1, by omega⟩ =
                _ * chainVertex g r x₀ ⟨j.1 + 1, by omega⟩ * gZ t; rw [hv1_t, hv1_0]; group
            rw [hgrp]; change U₁ * (gZ t).1.1 = _; rw [hgZ t]
          have hst2 : (chainStep g r xt j.succ).1.1 = NormedSpace.exp ((-t) • Z) * U₂ := by
            have hv2 := hv_eq j.succ.succ (by simp)
            have hgrp : chainStep g r xt j.succ = (gZ t)⁻¹ * chainStep g r x₀ j.succ := by
              rw [chainStep, chainStep, hv2]; change (chainVertex g r xt ⟨j.1 + 1, by omega⟩)⁻¹ * _ =
                (gZ t)⁻¹ * ((chainVertex g r x₀ ⟨j.1 + 1, by omega⟩)⁻¹ * _); rw [hv1_t, hv1_0]; group
            rw [hgrp]; change ((gZ t).1⁻¹).1 * U₂ = _
            rw [orth_inv_val_gen, hgZ t, exp_transpose, Matrix.transpose_smul, hskew Z hZ, smul_neg, ← neg_smul]
          have hdiff : E xt - E x₀ =
              (frobNormSq ((chainStep g r xt j.castSucc).1.1 - 1) - frobNormSq (U₁ - 1)) +
              (frobNormSq ((chainStep g r xt j.succ).1.1 - 1) - frobNormSq (U₂ - 1)) := by
            dsimp only [E]; rw [← Finset.sum_sub_distrib]
            have hpair : ({j.castSucc, j.succ} : Finset (Fin (r + 1))) ⊆ Finset.univ := Finset.subset_univ _
            rw [← Finset.sum_subset hpair fun k _ hk => by
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
              rw [hne_step k hk.1 hk.2, sub_self]]
            rw [Finset.sum_pair (by intro h; have := congrArg Fin.val h; dsimp at this; omega)]
          rw [frobNormSq_orth_sub_one, frobNormSq_orth_sub_one, frobNormSq_orth_sub_one,
            frobNormSq_orth_sub_one, hst1, hst2] at hdiff
          have hf0 : f 0 = U₁.trace + U₂.trace := by
            simp [f, zero_smul, NormedSpace.exp_zero, Matrix.trace_add]
          dsimp only [f]; rw [Matrix.trace_add]; linarith
        have hf_deriv : HasDerivAt f ((U₁ - U₂) * Z).trace 0 := by
          have heq : f = fun t => (U₁ * NormedSpace.exp (t • Z)).trace +
              (NormedSpace.exp ((-t) • Z) * U₂).trace := funext fun t => Matrix.trace_add _ _
          rw [heq]
          refine ((hasDerivAt_trace_mul_exp_zero U₁ Z).add (hasDerivAt_trace_exp_neg_mul_zero U₂ Z)).congr_deriv ?_
          rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_mul_comm U₂ Z]; ring
        have htr0 : ((U₁ - U₂) * Z).trace = 0 := hf_max.hasDerivAt_eq_zero hf_deriv
        rw [frobInner_sub_left, frobInner_matSinh_eq_neg_trace (hskew _ (hX_mem _)) (hskew Z hZ),
          frobInner_matSinh_eq_neg_trace (hskew _ (hX_mem _)) (hskew Z hZ), hX_eq, hX_eq]
        rw [Matrix.sub_mul, Matrix.trace_sub] at htr0; linarith
      have hge := frobInner_matSinh_sub_ge (hX_le j.castSucc) (hX_le j.succ)
      rw [horth (X j.castSucc - X j.succ) (𝔤.sub_mem (hX_mem _) (hX_mem _))] at hge
      have hsq0 : frobNormSq (X j.castSucc - X j.succ) = 0 :=
        le_antisymm (by nlinarith [two_sub_exp_half_pos, frobNormSq_nonneg (X j.castSucc - X j.succ)])
          (frobNormSq_nonneg _)
      exact sub_eq_zero.mp ((frobNormSq_eq_zero_iff _).mp hsq0)
    have hX_const (k : Fin (r + 1)) : X k = X 0 := by
      rcases k with ⟨m, hm⟩
      induction m with
      | zero => rfl
      | succ n ih => exact (hX_adj ⟨n, by omega⟩).symm.trans (ih (by omega))
    refine ⟨((r + 1 : ℕ) : ℝ) • X 0, 𝔤.smul_mem _ (hX_mem 0), ?_⟩
    rw [exp_nsmul_mat]
    have hprod := congrArg (fun a : G => a.1.1) (prod_chainStep_eq g r x₀)
    rw [hval_prod, List.map_map] at hprod
    have hmap : (List.finRange (r + 1)).map ((fun u : G => u.1.1) ∘ chainStep g r x₀) =
        List.replicate (r + 1) (NormedSpace.exp (X 0)) := by
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      simp only [List.getElem_map, Function.comp_apply, List.getElem_finRange, List.getElem_replicate]
      rw [← hX_eq _, hX_const]
    rw [hmap, List.prod_replicate] at hprod
    exact hprod.symm

end OrthSurj

/-! ### 2. Complex Unitary Corollary (`G ≤ U(ι)`) via Block Realification -/

section UnitaryRealification

/-- Realification `M = A + i B ↦ [A, -B; B, A]` embedding `Matrix ι ι ℂ` into `Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ`. -/
def realifyMat {ι : Type*} (M : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks (M.map Complex.re) (-(M.map Complex.im)) (M.map Complex.im) (M.map Complex.re)

private def unRealifyMat {ι : Type*} (R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => ⟨R (Sum.inl i) (Sum.inl j), R (Sum.inr i) (Sum.inl j)⟩

private lemma unRealifyMat_realifyMat {ι : Type*} (M : Matrix ι ι ℂ) :
    unRealifyMat (realifyMat M) = M := by
  ext i j; simp [unRealifyMat, realifyMat]

private lemma realifyMat_injective {ι : Type*} : Function.Injective (realifyMat (ι := ι)) :=
  Function.LeftInverse.injective unRealifyMat_realifyMat

private lemma realifyMat_zero {ι : Type*} : realifyMat (0 : Matrix ι ι ℂ) = 0 := by
  ext (i | i) (j | j) <;> simp [realifyMat]

private lemma realifyMat_one {ι : Type*} [DecidableEq ι] : realifyMat (1 : Matrix ι ι ℂ) = 1 := by
  ext (i | i) (j | j) <;> by_cases h : i = j <;> simp [realifyMat, Matrix.one_apply, h]

private lemma realifyMat_add {ι : Type*} (M N : Matrix ι ι ℂ) :
    realifyMat (M + N) = realifyMat M + realifyMat N := by
  ext (i | i) (j | j) <;> (simp [realifyMat]; try ring)

private lemma realifyMat_smul {ι : Type*} (r : ℝ) (M : Matrix ι ι ℂ) :
    realifyMat (r • M) = r • realifyMat M := by
  ext (i | i) (j | j) <;> simp [realifyMat]

private lemma realifyMat_mul {ι : Type*} [Fintype ι] (M N : Matrix ι ι ℂ) :
    realifyMat (M * N) = realifyMat M * realifyMat N := by
  ext (i | i) (j | j) <;>
    simp [realifyMat, Matrix.mul_apply, Fintype.sum_sum_type, Complex.mul_re, Complex.mul_im,
      sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib] <;> ring

private lemma realifyMat_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (n : ℕ) :
    realifyMat (M ^ n) = (realifyMat M) ^ n := by
  induction n with | zero => exact realifyMat_one | succ k ih => rw [pow_succ, pow_succ, realifyMat_mul, ih]

private lemma realifyMat_conjTranspose {ι : Type*} (M : Matrix ι ι ℂ) :
    realifyMat Mᴴ = (realifyMat M)ᵀ := by
  ext (i | i) (j | j) <;> simp [realifyMat, Matrix.conjTranspose_apply]

private lemma continuous_realifyMat {ι : Type*} : Continuous (realifyMat (ι := ι)) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  rcases i with i | i <;> rcases j with j | j <;> simp only [realifyMat, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.neg_apply, Matrix.map_apply]
  · exact Complex.continuous_re.comp ((continuous_apply j).comp (continuous_apply i))
  · exact (Complex.continuous_im.comp ((continuous_apply j).comp (continuous_apply i))).neg
  · exact Complex.continuous_im.comp ((continuous_apply j).comp (continuous_apply i))
  · exact Complex.continuous_re.comp ((continuous_apply j).comp (continuous_apply i))

private lemma continuous_unRealifyMat {ι : Type*} : Continuous (unRealifyMat (ι := ι)) := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have heq : (fun R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ => unRealifyMat R i j) =
      fun R => (R (Sum.inl i) (Sum.inl j) : ℂ) + (R (Sum.inr i) (Sum.inl j) : ℂ) * Complex.I :=
    funext fun R => Complex.ext (by simp [unRealifyMat]) (by simp [unRealifyMat])
  rw [heq]
  exact (Complex.continuous_ofReal.comp ((continuous_apply (Sum.inl j)).comp (continuous_apply (Sum.inl i)))).add
    ((Complex.continuous_ofReal.comp ((continuous_apply (Sum.inl j)).comp (continuous_apply (Sum.inr i)))).mul continuous_const)

private lemma mem_range_realifyMat_iff {ι : Type*} (R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) :
    (∃ M : Matrix ι ι ℂ, realifyMat M = R) ↔
      (∀ i j : ι, R (Sum.inl i) (Sum.inl j) = R (Sum.inr i) (Sum.inr j) ∧
        R (Sum.inl i) (Sum.inr j) = -R (Sum.inr i) (Sum.inl j)) := by
  constructor
  · rintro ⟨M, rfl⟩ i j; simp [realifyMat]
  · intro h; refine ⟨unRealifyMat R, ?_⟩
    ext (i | i) (j | j) <;> simp [realifyMat, unRealifyMat, (h i j).1, (h i j).2]

private lemma isClosed_range_realifyMat {ι : Type*} : IsClosed (Set.range (realifyMat (ι := ι))) := by
  have heq : Set.range (realifyMat (ι := ι)) =
      ⋂ (i : ι) (j : ι), ({ R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ | R (Sum.inl i) (Sum.inl j) = R (Sum.inr i) (Sum.inr j) } ∩
        { R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ | R (Sum.inl i) (Sum.inr j) = -R (Sum.inr i) (Sum.inl j) }) := by
    ext R; simp [mem_range_realifyMat_iff]
  have hent (a b : ι ⊕ ι) : Continuous (fun R : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ => R a b) :=
    (continuous_apply b).comp (continuous_apply a)
  rw [heq]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    (isClosed_eq (hent (Sum.inl i) (Sum.inl j)) (hent (Sum.inr i) (Sum.inr j))).inter
    (isClosed_eq (hent (Sum.inl i) (Sum.inr j)) (hent (Sum.inr i) (Sum.inl j)).neg)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma realifyMat_exp (M : Matrix ι ι ℂ) :
    realifyMat (NormedSpace.exp M) = NormedSpace.exp (realifyMat M) := by
  have hsum : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • (FrobMat.of (realifyMat M)) ^ n)
      (NormedSpace.exp (FrobMat.of (realifyMat M))) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (FrobMat.of (realifyMat M))
  have hrange : NormedSpace.exp (realifyMat M) ∈ Set.range (realifyMat (ι := ι)) := by
    have ht : Filter.Tendsto
        (fun N : ℕ => ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ • (realifyMat M) ^ n)
        Filter.atTop (nhds (NormedSpace.exp (realifyMat M))) := by
      have h1 := FrobMat.continuous_toMat.continuousAt.tendsto.comp hsum.tendsto_sum_nat
      rw [FrobMat.toMat_exp] at h1
      have hfn : (FrobMat.toMat ∘ fun N => ∑ n ∈ Finset.range N,
          (n.factorial : ℝ)⁻¹ • FrobMat.of (realifyMat M) ^ n) =
          fun N => ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ • (realifyMat M) ^ n := funext fun N => by
        induction N with
        | zero => rfl
        | succ k ih =>
          simp only [Function.comp_apply, Finset.sum_range_succ]
          change (∑ n ∈ Finset.range k, (n.factorial : ℝ)⁻¹ • FrobMat.of (realifyMat M) ^ n).toMat +
            ((k.factorial : ℝ)⁻¹ • FrobMat.of (realifyMat M) ^ k).toMat = _
          rw [← ih]; rfl
      rwa [hfn] at h1
    have hmem : ∀ N : ℕ, (∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ • (realifyMat M) ^ n) ∈
        Set.range (realifyMat (ι := ι)) := fun N => by
      refine ⟨∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ • M ^ n, ?_⟩
      induction N with
      | zero => simp [realifyMat_zero]
      | succ k ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, realifyMat_add, ih, realifyMat_smul, realifyMat_pow]
    exact isClosed_range_realifyMat.mem_of_tendsto ht (Filter.Eventually.of_forall hmem)
  let f : FrobMat (ι ⊕ ι) →+ Matrix ι ι ℂ :=
    { toFun := fun A => unRealifyMat A.toMat
      map_zero' := by ext i j; exact Complex.ext (by rfl) (by rfl)
      map_add' := fun A B => by ext i j; exact Complex.ext (by rfl) (by rfl) }
  have hf_cont : Continuous f := continuous_unRealifyMat.comp FrobMat.continuous_toMat
  have hmap : HasSum (fun n : ℕ => (n.factorial : ℚ)⁻¹ • M ^ n)
      (unRealifyMat (NormedSpace.exp (realifyMat M))) := by
    have hm := hsum.map f hf_cont
    have hval : f (NormedSpace.exp (FrobMat.of (realifyMat M))) =
        unRealifyMat (NormedSpace.exp (realifyMat M)) := by
      change unRealifyMat (NormedSpace.exp (FrobMat.of (realifyMat M))).toMat = _
      rw [FrobMat.toMat_exp]
    rw [hval] at hm
    have hfn : (⇑f ∘ fun n : ℕ => (n.factorial : ℝ)⁻¹ • FrobMat.of (realifyMat M) ^ n) =
        fun n : ℕ => (n.factorial : ℚ)⁻¹ • M ^ n := funext fun n => by
      change unRealifyMat ((n.factorial : ℝ)⁻¹ • (realifyMat M) ^ n) = _
      rw [← realifyMat_pow, ← realifyMat_smul, unRealifyMat_realifyMat]
      ext i j; simp [Rat.smul_def]
    rwa [hfn] at hm
  have hexpM : NormedSpace.exp M = unRealifyMat (NormedSpace.exp (realifyMat M)) := by
    rw [NormedSpace.exp_eq_tsum ℚ]; exact hmap.tsum_eq
  rw [hexpM]; obtain ⟨K, hK⟩ := hrange; rw [← hK, unRealifyMat_realifyMat]

private def realifyUnitary : Matrix.unitaryGroup ι ℂ →* Matrix.orthogonalGroup (ι ⊕ ι) ℝ where
  toFun U := ⟨realifyMat U.1, by
    rw [Matrix.mem_orthogonalGroup_iff, ← realifyMat_conjTranspose, ← realifyMat_mul,
      ← Matrix.star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp U.2, realifyMat_one]⟩
  map_one' := Subtype.ext realifyMat_one
  map_mul' U V := Subtype.ext (realifyMat_mul U.1 V.1)

private lemma isCompact_unitaryGroup_set :
    IsCompact (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) := by
  have hcl : IsClosed (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) := by
    have heq : (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) = { U | U * Uᴴ = 1 } := by
      ext U; exact Matrix.mem_unitaryGroup_iff
    rw [heq]
    have hH : Continuous (Matrix.conjTranspose : Matrix ι ι ℂ → Matrix ι ι ℂ) :=
      continuous_pi fun i => continuous_pi fun j =>
        continuous_star.comp ((continuous_apply i).comp (continuous_apply j))
    exact isClosed_eq (continuous_id.matrix_mul hH) continuous_const
  have hpre : (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) =
      unRealifyMat '' (realifyMat '' (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ))) := by
    ext M; simp [unRealifyMat_realifyMat]
  have hsub : realifyMat '' (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) ⊆
      (Matrix.orthogonalGroup (ι ⊕ ι) ℝ : Set (Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ)) := by
    rintro _ ⟨U, hU, rfl⟩; exact (realifyUnitary ⟨U, hU⟩).2
  have hcl_img : IsClosed (realifyMat '' (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ))) := by
    have heq : realifyMat '' (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) =
        Set.range (realifyMat (ι := ι)) ∩ unRealifyMat ⁻¹' (Matrix.unitaryGroup ι ℂ : Set (Matrix ι ι ℂ)) := by
      ext R; constructor
      · rintro ⟨M, hM, rfl⟩; exact ⟨⟨M, rfl⟩, by simpa [unRealifyMat_realifyMat] using hM⟩
      · rintro ⟨⟨M, rfl⟩, hM⟩; exact ⟨M, by simpa [unRealifyMat_realifyMat] using hM, rfl⟩
    rw [heq]; exact isClosed_range_realifyMat.inter (hcl.preimage continuous_unRealifyMat)
  rw [hpre]
  exact (isCompact_orthogonalGroup_set.of_isClosed_subset hcl_img hsub).image continuous_unRealifyMat

/-- **Main Theorem (Compact Unitary Matrix Lie Groups):** the matrix exponential map
`NormedSpace.exp : 𝔤 → G` is surjective for every connected closed subgroup `G ≤ U(ι)`. -/
theorem compact_unitary_subgroup_exp_surjective
    (G : Subgroup (Matrix.unitaryGroup ι ℂ))
    (hG_closed : IsClosed (G : Set (Matrix.unitaryGroup ι ℂ)))
    (hG_conn : PreconnectedSpace G)
    (𝔤 : Submodule ℝ (Matrix ι ι ℂ))
    (hskew : ∀ X ∈ 𝔤, Xᴴ = -X)
    (hexp : ∀ X ∈ 𝔤, ∀ t : ℝ, ∃ g ∈ G, g.1 = NormedSpace.exp (t • X))
    (hmax : ∀ X : Matrix ι ι ℂ, Xᴴ = -X →
      (∀ t : ℝ, ∃ g ∈ G, g.1 = NormedSpace.exp (t • X)) → X ∈ 𝔤)
    (g : G) :
    ∃ X ∈ 𝔤, g.1.1 = NormedSpace.exp X := by
  let _ : CompactSpace (Matrix.unitaryGroup ι ℂ) :=
    isCompact_iff_compactSpace.mp isCompact_unitaryGroup_set
  let _ : CompactSpace G := isCompact_iff_compactSpace.mp hG_closed.isCompact
  let G_R : Subgroup (Matrix.orthogonalGroup (ι ⊕ ι) ℝ) := G.map realifyUnitary
  have hrealU_cont : Continuous (realifyUnitary (ι := ι)) :=
    Continuous.subtype_mk (continuous_realifyMat.comp continuous_subtype_val) _
  have hGR_closed : IsClosed (G_R : Set (Matrix.orthogonalGroup (ι ⊕ ι) ℝ)) := by
    have himg : (G_R : Set (Matrix.orthogonalGroup (ι ⊕ ι) ℝ)) =
        realifyUnitary '' (G : Set (Matrix.unitaryGroup ι ℂ)) := by ext x; simp [G_R]
    rw [himg]; exact (hG_closed.isCompact.image hrealU_cont).isClosed
  have hGR_conn : PreconnectedSpace G_R := by
    let φ : G → G_R := fun x => ⟨realifyUnitary x.1, Subgroup.mem_map_of_mem _ x.2⟩
    have hφ_cont : Continuous φ := Continuous.subtype_mk (hrealU_cont.comp continuous_subtype_val) _
    have hφ_surj : Function.Surjective φ := by rintro ⟨y, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩
    exact ⟨by simpa [hφ_surj.range_eq] using isPreconnected_univ.image φ hφ_cont.continuousOn⟩
  let realLM : Matrix ι ι ℂ →ₗ[ℝ] Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
    { toFun := realifyMat, map_add' := realifyMat_add, map_smul' := realifyMat_smul }
  let 𝔤_R : Submodule ℝ (Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ) := 𝔤.map realLM
  have hskewR : ∀ Y ∈ 𝔤_R, Yᵀ = -Y := by
    rintro _ ⟨X, hX, rfl⟩; change (realifyMat X)ᵀ = -realifyMat X
    rw [← realifyMat_conjTranspose, hskew X hX]; simpa [neg_one_smul] using realifyMat_smul (-1) X
  have hexpR : ∀ Y ∈ 𝔤_R, ∀ t : ℝ, ∃ h ∈ G_R, h.1 = NormedSpace.exp (t • Y) := by
    rintro _ ⟨X, hX, rfl⟩ t; obtain ⟨u, huG, huEq⟩ := hexp X hX t
    refine ⟨realifyUnitary u, Subgroup.mem_map_of_mem _ huG, ?_⟩
    change realifyMat u.1 = NormedSpace.exp (t • realifyMat X)
    rw [huEq, realifyMat_exp, realifyMat_smul]
  have hmaxR : ∀ Y : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ, Yᵀ = -Y →
      (∀ t : ℝ, ∃ h ∈ G_R, h.1 = NormedSpace.exp (t • Y)) → Y ∈ 𝔤_R := fun Y hYt hYexp => by
    have hYrange : ∃ X : Matrix ι ι ℂ, realifyMat X = Y := (mem_range_realifyMat_iff Y).mpr fun i j => by
      have hEq (t : ℝ) :
          NormedSpace.exp (t • Y) (Sum.inl i) (Sum.inl j) =
            NormedSpace.exp (t • Y) (Sum.inr i) (Sum.inr j) ∧
          NormedSpace.exp (t • Y) (Sum.inl i) (Sum.inr j) =
            -NormedSpace.exp (t • Y) (Sum.inr i) (Sum.inl j) := by
        obtain ⟨h, ⟨u, _, rfl⟩, hhEq⟩ := hYexp t
        rw [← hhEq]; exact (mem_range_realifyMat_iff _).mp ⟨u.1, rfl⟩ i j
      have hd1 := hasDerivAt_exp_smul_entry Y (Sum.inl i) (Sum.inl j) 0
      have hd2 := hasDerivAt_exp_smul_entry Y (Sum.inr i) (Sum.inr j) 0
      have hd3 := hasDerivAt_exp_smul_entry Y (Sum.inl i) (Sum.inr j) 0
      have hd4 := (hasDerivAt_exp_smul_entry Y (Sum.inr i) (Sum.inl j) 0).neg
      rw [show (fun t => NormedSpace.exp (t • Y) (Sum.inl i) (Sum.inl j)) =
          fun t => NormedSpace.exp (t • Y) (Sum.inr i) (Sum.inr j) from funext fun t => (hEq t).1] at hd1
      rw [show (fun t => NormedSpace.exp (t • Y) (Sum.inl i) (Sum.inr j)) =
          fun t => -NormedSpace.exp (t • Y) (Sum.inr i) (Sum.inl j) from funext fun t => (hEq t).2] at hd3
      exact ⟨by simpa [zero_smul, NormedSpace.exp_zero, Matrix.mul_one] using hd1.unique hd2,
             by simpa [zero_smul, NormedSpace.exp_zero, Matrix.mul_one] using hd3.unique hd4⟩
    obtain ⟨X, rfl⟩ := hYrange
    have hXskew : Xᴴ = -X := realifyMat_injective <| by
      rw [realifyMat_conjTranspose, hYt]; simpa [neg_one_smul] using (realifyMat_smul (-1) X).symm
    have hXexp : ∀ t : ℝ, ∃ u ∈ G, u.1 = NormedSpace.exp (t • X) := fun t => by
      obtain ⟨_, ⟨u, huG, rfl⟩, hhEq⟩ := hYexp t
      exact ⟨u, huG, realifyMat_injective (by rw [realifyMat_exp, realifyMat_smul]; exact hhEq)⟩
    exact Submodule.mem_map_of_mem (hmax X hXskew hXexp)
  obtain ⟨Y, ⟨X, hX, rfl⟩, hEq⟩ := compact_orth_subgroup_exp_surjective G_R hGR_closed hGR_conn 𝔤_R
    hskewR hexpR hmaxR ⟨realifyUnitary g.1, Subgroup.mem_map_of_mem _ g.2⟩
  refine ⟨X, hX, realifyMat_injective ?_⟩
  rw [realifyMat_exp]; exact hEq

end UnitaryRealification

end
end EverythingIsALie.CompactLie