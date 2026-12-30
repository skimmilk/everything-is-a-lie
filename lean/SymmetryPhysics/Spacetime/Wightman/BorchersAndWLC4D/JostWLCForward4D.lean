/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D.JostWLCBase4D

/-!
# Jost Forward Theorem (`WLC ⟹ CPT`): Constructing `Θ : H ≃ₗᵢ⋆[ℂ] H` from WLC Alone

Constructs the antiunitary CPT operator `cptOpOfWLC F hρ hwlc : H ≃ₗᵢ⋆[ℂ] H` directly from
`WeakLocalCommutativity4D F` without any spacelike locality hypothesis:

1. **Borchers-Word CPT Inner-Product Compatibility (`inner_pureCptWordEval_eq_of_wlc`):**
   Derives `⟪pureCptWordEval F w₁, pureCptWordEval F w₂⟫_ℂ = ⟪evalPureStarWord F w₂, evalPureStarWord F w₁⟫_ℂ`
   for all mixed Borchers words `w₁, w₂` directly from `evalPureStarWord_vac_cpt_of_wlc`.
2. **Dense Antiunitary Extension (`cptCLMOfWLC`, `cptOpOfWLC`, `cptOpOfWLC_poincare`):**
   Extends from `pureBorchersSubmodule F` to a surjective conjugate-linear isometry
   `Θ : H ≃ₗᵢ⋆[ℂ] H` with `Θ⁴ = 1`, vacuum invariance, and Poincaré CPT covariance.
3. **Jost Forward Theorem (`wlc_implies_cpt_4d`):**
   Packages antiunitarity, `Θ F.Ω = F.Ω`, `Θ (F.U g ψ) = F.U ⟨g.rot, -g.trans⟩ (Θ ψ)`, exact mixed
   field/adjoint CPT transformation on every Borchers word, and `Θ² = 1` (bosons) /
   `Θ² = (-1)^F` (fermions).
-/

namespace SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix InnerProductSpace

noncomputable section

section WLCForward
variable {d : ℕ} {ρ : SpinorRep d} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private def negTestFnWLC (f : TestFn4D) : TestFn4D :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) f
private lemma conjTestFn_cptTestFn_wlc (f : TestFn4D) : conjTestFn (cptTestFn f) = negTestFnWLC f := by
  ext x; simp [conjTestFn_apply, cptTestFn_apply, negTestFnWLC]
private lemma negTestFn_conjTestFn_wlc (f : TestFn4D) : negTestFnWLC (conjTestFn f) = cptTestFn f := by
  ext x; simp [conjTestFn_apply, cptTestFn_apply, negTestFnWLC]

/-- Exact Borchers-word CPT inner-product compatibility from `WeakLocalCommutativity4D F` alone. -/
theorem inner_pureCptWordEval_eq_of_wlc (F : StandardWightmanField4D ρ H)
    (hρ : IsHolomorphicSpinorRep ρ) (hwlc : WeakLocalCommutativity4D F) (w₁ w₂ : BorchersWord d) :
    ⟪(pureCptWordEval F.toPureWightmanField4D w₁ : H),
     (pureCptWordEval F.toPureWightmanField4D w₂ : H)⟫_ℂ =
      ⟪(evalPureStarWord F.toPureWightmanField4D w₂ : H),
       (evalPureStarWord F.toPureWightmanField4D w₁ : H)⟫_ℂ := by
  let p : ℕ := w₁.length; let q : ℕ := w₂.length
  let b₁ : Fin p → Bool := fun i => w₁[i.1].1
  let α₁ : Fin p → Fin d := fun i => w₁[i.1].2.1
  let f₁ : Fin p → TestFn4D := fun i => w₁[i.1].2.2
  let b₂ : Fin q → Bool := fun j => w₂[j.1].1
  let α₂ : Fin q → Fin d := fun j => w₂[j.1].2.1
  let f₂ : Fin q → TestFn4D := fun j => w₂[j.1].2.2
  have hw₁ : w₁ = List.ofFn fun i : Fin p => (b₁ i, α₁ i, f₁ i) :=
    List.ext_getElem (by simp [p]) fun i _ _ => by simp [b₁, α₁, f₁]
  have hw₂ : w₂ = List.ofFn fun j : Fin q => (b₂ j, α₂ j, f₂ j) :=
    List.ext_getElem (by simp [q]) fun j _ _ => by simp [b₂, α₂, f₂]
  let u : BorchersWord d := wlcAdjWord w₂ ++ w₁
  have hulen : u.length = q + p := by simp [u, wlcAdjWord, p, q]
  cases hu : u.length with
  | zero =>
    have h1 : w₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h2 : w₂ = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h1; subst h2; rfl
  | succ m =>
    have hm_eq : q + p = m + 1 := hulen ▸ hu
    have hlt_p {a : ℕ} (ha : a < p) : p - 1 - a < p :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt (Nat.zero_lt_of_lt ha) Nat.zero_lt_one)
    have hlt_q {k : Fin (m + 1)} (hk : p ≤ k.1) : k.1 - p < q :=
      Nat.sub_lt_left_of_lt_add hk (Nat.lt_of_lt_of_eq k.2 (hm_eq.symm.trans (add_comm q p)))
    let bu : Fin (m + 1) → Bool := fun k => (u[k.1]'(Nat.lt_of_lt_of_eq k.2 hu.symm)).1
    let αu : Fin (m + 1) → Fin d := fun k => (u[k.1]'(Nat.lt_of_lt_of_eq k.2 hu.symm)).2.1
    let fu : Fin (m + 1) → TestFn4D := fun k => (u[k.1]'(Nat.lt_of_lt_of_eq k.2 hu.symm)).2.2
    have hu_ofFn : u = List.ofFn fun k : Fin (m + 1) => (bu k, αu k, fu k) :=
      List.ext_getElem (by simp [hu]) fun k _ _ => by rw [List.getElem_ofFn]
    have hu_lt {k : Fin (m + 1)} (hk : k.1 < p) :
        u[(Fin.rev k).1]'(Nat.lt_of_lt_of_eq (Fin.rev k).2 hu.symm) =
          (b₁ ⟨p - 1 - k.1, hlt_p hk⟩, α₁ ⟨p - 1 - k.1, hlt_p hk⟩, f₁ ⟨p - 1 - k.1, hlt_p hk⟩) := by
      have hlen2 : (wlcAdjWord w₂).length = q := by simp [wlcAdjWord, q]
      have hge : (wlcAdjWord w₂).length ≤ (Fin.rev k).1 := by simp only [hlen2, Fin.val_rev]; omega
      have hidx : (Fin.rev k).1 - (wlcAdjWord w₂).length = p - 1 - k.1 := by simp only [hlen2, Fin.val_rev]; omega
      exact (List.getElem_append_right hge).trans (by congr 1)
    have hu_ge {k : Fin (m + 1)} (hk : p ≤ k.1) :
        u[(Fin.rev k).1]'(Nat.lt_of_lt_of_eq (Fin.rev k).2 hu.symm) =
          (!(b₂ ⟨k.1 - p, hlt_q hk⟩), α₂ ⟨k.1 - p, hlt_q hk⟩, conjTestFn (f₂ ⟨k.1 - p, hlt_q hk⟩)) := by
      have hlen2 : (wlcAdjWord w₂).length = q := by simp [wlcAdjWord, q]
      have hlt : (Fin.rev k).1 < (wlcAdjWord w₂).length := by simp only [hlen2, Fin.val_rev]; omega
      have hidx : w₂.length - 1 - (Fin.rev k).1 = k.1 - p := by simp only [show w₂.length = q from rfl, Fin.val_rev]; omega
      calc u[(Fin.rev k).1]'(Nat.lt_of_lt_of_eq (Fin.rev k).2 hu.symm)
          = (wlcAdjWord w₂)[(Fin.rev k).1]'hlt := List.getElem_append_left hlt
        _ = (fun x => (!x.1, x.2.1, conjTestFn x.2.2)) (w₂[w₂.length - 1 - (Fin.rev k).1]'(by omega)) := by
              simp only [wlcAdjWord, List.getElem_map, List.getElem_reverse]
        _ = _ := by congr 2
    let e : ((Fin p → Fin d) × (Fin q → Fin d)) ≃ (Fin (m + 1) → Fin d) :=
      { toFun := fun βp k => if hk : k.1 < p then βp.1 ⟨p - 1 - k.1, by omega⟩ else βp.2 ⟨k.1 - p, by omega⟩
        invFun := fun β => (fun i => β ⟨p - 1 - i.1, by omega⟩, fun j => β ⟨p + j.1, by omega⟩)
        left_inv := fun ⟨β₁, β₂⟩ => Prod.ext
          (funext fun i => by
            have hlt : p - 1 - i.1 < p := by omega
            dsimp only; simp only [hlt, ↓reduceDIte]; congr 1; ext; dsimp; omega)
          (funext fun j => by
            have hge : ¬ p + j.1 < p := by omega
            dsimp only; simp only [hge, ↓reduceDIte]; congr 1; ext; dsimp; omega)
        right_inv := fun β => funext fun k => by
          by_cases hk : k.1 < p
          · simp only [hk, ↓reduceDIte]; congr 1; ext; dsimp; omega
          · simp only [hk, ↓reduceDIte]; congr 1; ext; dsimp; omega }
    have hword_eq (β₁ : Fin p → Fin d) (β₂ : Fin q → Fin d) :
        wlcAdjWord (List.ofFn fun i : Fin p => (!(b₁ i), β₁ i, cptTestFn (f₁ i))) ++
          (List.ofFn fun j : Fin q => (!(b₂ j), β₂ j, cptTestFn (f₂ j))) =
        List.ofFn fun k : Fin (m + 1) => (bu (Fin.rev k), e (β₁, β₂) k, negTestFnWLC (fu (Fin.rev k))) := by
      refine List.ext_getElem (by simp [wlcAdjWord]; omega) fun k h1 h2 => ?_
      simp only [List.length_ofFn] at h2; rw [List.getElem_ofFn]
      by_cases hk : k < p
      · have hrev := hu_lt (k := ⟨k, h2⟩) hk
        rw [List.getElem_append_left (by simp [wlcAdjWord]; exact hk)]
        simp only [wlcAdjWord, List.getElem_map, List.getElem_reverse, List.length_ofFn,
          List.getElem_ofFn, Bool.not_not, conjTestFn_cptTestFn_wlc, bu, fu, hrev, e,
          Equiv.coe_fn_mk, hk, ↓reduceDIte]
      · have hrev := hu_ge (k := ⟨k, h2⟩) (by dsimp; omega)
        rw [List.getElem_append_right (by simp [wlcAdjWord]; omega)]
        simp only [wlcAdjWord, List.length_map, List.length_reverse, List.length_ofFn,
          List.getElem_ofFn, bu, fu, hrev, negTestFn_conjTestFn_wlc, e, Equiv.coe_fn_mk, hk, ↓reduceDIte]
    have hcoeff_eq (β₁ : Fin p → Fin d) (β₂ : Fin q → Fin d) :
        (starRingEnd ℂ) (∏ i : Fin p, cptSpinorMatrix ρ (b₁ i) (α₁ i) (β₁ i)) *
          (∏ j : Fin q, cptSpinorMatrix ρ (b₂ j) (α₂ j) (β₂ j)) =
        cptPhaseScalar ρ ^ (m + 1) *
          ∏ k : Fin (m + 1), slotHoloRep ρ (bu (Fin.rev k)) (-1, 1) (αu (Fin.rev k)) (e (β₁, β₂) k) := by
      rw [map_prod]
      have hp_prod : (∏ i : Fin p, (starRingEnd ℂ) (cptSpinorMatrix ρ (b₁ i) (α₁ i) (β₁ i))) =
          ∏ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => k.1 < p),
            (cptPhaseScalar ρ * slotHoloRep ρ (bu (Fin.rev k)) (-1, 1) (αu (Fin.rev k)) (e (β₁, β₂) k)) := by
        refine (Finset.prod_bij (fun (i : Fin p) _ => (⟨p - 1 - i.1, by omega⟩ : Fin (m + 1)))
          (fun i _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
          (fun i₁ _ i₂ _ h => Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))
          (fun k hk => ⟨⟨p - 1 - k.1, by simp at hk; omega⟩, Finset.mem_univ _, Fin.ext (by simp at hk ⊢; omega)⟩)
          fun i _ => ?_)
        have hk : p - 1 - i.1 < p := by omega
        have hrev := hu_lt (k := ⟨p - 1 - i.1, by omega⟩) hk
        have hi_eq : (⟨p - 1 - (p - 1 - i.1), by omega⟩ : Fin p) = i := Fin.ext (by dsimp; omega)
        simp only [bu, αu, hrev, e, Equiv.coe_fn_mk, hk, ↓reduceDIte, hi_eq]
        exact cptSpinorMatrix_star_eq hρ (b₁ i) (α₁ i) (β₁ i)
      have hq_prod : (∏ j : Fin q, cptSpinorMatrix ρ (b₂ j) (α₂ j) (β₂ j)) =
          ∏ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => ¬ k.1 < p),
            (cptPhaseScalar ρ * slotHoloRep ρ (bu (Fin.rev k)) (-1, 1) (αu (Fin.rev k)) (e (β₁, β₂) k)) := by
        refine (Finset.prod_bij (fun (j : Fin q) _ => (⟨p + j.1, by omega⟩ : Fin (m + 1)))
          (fun j _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
          (fun j₁ _ j₂ _ h => Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega))
          (fun k hk => ⟨⟨k.1 - p, by simp at hk; omega⟩, Finset.mem_univ _, Fin.ext (by simp at hk ⊢; omega)⟩)
          fun j _ => ?_)
        have hk : ¬ p + j.1 < p := by omega
        have hrev := hu_ge (k := ⟨p + j.1, by omega⟩) (by dsimp; omega)
        have hj_eq : (⟨p + j.1 - p, by omega⟩ : Fin q) = j := Fin.ext (by dsimp; omega)
        simp only [bu, αu, hrev, e, Equiv.coe_fn_mk, hk, ↓reduceDIte, hj_eq]; rfl
      rw [hp_prod, hq_prod, Finset.prod_filter_mul_prod_filter_not, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    conv_lhs => rw [hw₁, hw₂, pureCptWordEval_ofFn_wlc, pureCptWordEval_ofFn_wlc]
    rw [sum_inner]
    simp_rw [inner_sum, inner_smul_left, inner_smul_right, ← mul_assoc, inner_evalPureStarWord_eq_vac_wlc,
      hword_eq, hcoeff_eq]
    rw [← Fintype.sum_prod_type']
    have hreindex := Equiv.sum_comp e fun β : Fin (m + 1) → Fin d =>
      cptPhaseScalar ρ ^ (m + 1) *
        (∏ k : Fin (m + 1), slotHoloRep ρ (bu (Fin.rev k)) (-1, 1) (αu (Fin.rev k)) (β k)) *
        ⟪F.Ω, (evalPureStarWord F.toPureWightmanField4D
          (List.ofFn fun k : Fin (m + 1) => (bu (Fin.rev k), β k, negTestFnWLC (fu (Fin.rev k)))) : H)⟫_ℂ
    rw [hreindex]
    simp_rw [mul_assoc, ← Finset.mul_sum, negTestFnWLC]
    rw [← evalPureStarWord_vac_cpt_of_wlc F hρ hwlc bu αu fu, ← hu_ofFn, ← inner_evalPureStarWord_eq_vac_wlc]

private lemma denseRange_borchers_wlc (F : StandardWightmanField4D ρ H) :
    DenseRange (pureBorchersSubmodule F.toPureWightmanField4D).subtypeL := by
  simpa [DenseRange, Submodule.coe_subtypeL, Subtype.range_coe] using dense_pureBorchersSubmodule F

private def wlcCptLinComb (F : PureWightmanField4D ρ H) (c : BorchersWord d →₀ ℂ) : H :=
  c.sum fun w a => star a • (pureCptWordEval F w : H)

private lemma norm_wlcCptLinComb_eq (F : StandardWightmanField4D ρ H) (hρ : IsHolomorphicSpinorRep ρ)
    (hwlc : WeakLocalCommutativity4D F) (c : BorchersWord d →₀ ℂ) :
    ‖wlcCptLinComb F.toPureWightmanField4D c‖ =
      ‖c.sum fun w a => a • (evalPureStarWord F.toPureWightmanField4D w : H)‖ := by
  have hsq : ((‖wlcCptLinComb F.toPureWightmanField4D c‖ ^ 2 : ℝ) : ℂ) =
      ((‖c.sum fun w a => a • (evalPureStarWord F.toPureWightmanField4D w : H)‖ ^ 2 : ℝ) : ℂ) := by
    have hns (v : H) : ((‖v‖ ^ 2 : ℝ) : ℂ) = ⟪v, v⟫_ℂ := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [hns, hns]; simp only [wlcCptLinComb, Finsupp.sum, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, Complex.star_def, starRingEnd_self_apply, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun w₂ _ => Finset.sum_congr rfl fun w₁ _ => ?_
    rw [inner_pureCptWordEval_eq_of_wlc F hρ hwlc w₂ w₁]; ring
  have hreal : ‖wlcCptLinComb F.toPureWightmanField4D c‖ ^ 2 =
      ‖c.sum fun w a => a • (evalPureStarWord F.toPureWightmanField4D w : H)‖ ^ 2 := by exact_mod_cast hsq
  nlinarith [norm_nonneg (wlcCptLinComb F.toPureWightmanField4D c),
    norm_nonneg (c.sum fun w a => a • (evalPureStarWord F.toPureWightmanField4D w : H))]

private lemma wlcCptLinComb_wd (F : StandardWightmanField4D ρ H) (hρ : IsHolomorphicSpinorRep ρ)
    (hwlc : WeakLocalCommutativity4D F) {c₁ c₂ : BorchersWord d →₀ ℂ}
    (heq : (c₁.sum fun w a => a • (evalPureStarWord F.toPureWightmanField4D w : H)) =
      (c₂.sum fun w a => a • (evalPureStarWord F.toPureWightmanField4D w : H))) :
    wlcCptLinComb F.toPureWightmanField4D c₁ = wlcCptLinComb F.toPureWightmanField4D c₂ := by
  have hsub : wlcCptLinComb F.toPureWightmanField4D (c₁ - c₂) =
      wlcCptLinComb F.toPureWightmanField4D c₁ - wlcCptLinComb F.toPureWightmanField4D c₂ :=
    Finsupp.sum_sub_index fun _ _ _ => by rw [star_sub, sub_smul]
  have heval : ((c₁ - c₂).sum fun w a => a • (evalPureStarWord F.toPureWightmanField4D w : H)) = 0 := by
    rw [Finsupp.sum_sub_index (fun _ _ _ => sub_smul _ _ _), heq, sub_self]
  exact sub_eq_zero.mp (norm_eq_zero.mp (by rw [← hsub, norm_wlcCptLinComb_eq F hρ hwlc, heval, norm_zero]))

private lemma mem_borchers_wlc_iff (F : PureWightmanField4D ρ H) {v : H} :
    v ∈ pureBorchersSubmodule F ↔
      ∃ c : BorchersWord d →₀ ℂ, (c.sum fun x a => a • (evalPureStarWord F x : H)) = v :=
  Finsupp.mem_span_range_iff_exists_finsupp

private def wlcCptDenseCLM (F : StandardWightmanField4D ρ H) (hρ : IsHolomorphicSpinorRep ρ)
    (hwlc : WeakLocalCommutativity4D F) :
    pureBorchersSubmodule F.toPureWightmanField4D →SL[starRingEnd ℂ] H := by
  have hex (u : pureBorchersSubmodule F.toPureWightmanField4D) := (mem_borchers_wlc_iff F.toPureWightmanField4D).mp u.2
  refine LinearMap.mkContinuous
    { toFun := fun u => wlcCptLinComb F.toPureWightmanField4D (hex u).choose
      map_add' := fun u v => by
        refine (wlcCptLinComb_wd F hρ hwlc (c₂ := (hex u).choose + (hex v).choose) ?_).trans
          (Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [star_add, add_smul]))
        rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => add_smul _ _ _),
          (hex u).choose_spec, (hex v).choose_spec]; exact (hex (u + v)).choose_spec
      map_smul' := fun a u => by
        refine (wlcCptLinComb_wd F hρ hwlc (c₂ := a • (hex u).choose) ?_).trans (by
          unfold wlcCptLinComb; rw [Finsupp.sum_smul_index' (fun _ => by simp)]
          simp only [smul_eq_mul, star_mul', mul_smul, ← Finsupp.smul_sum]; rfl)
        rw [Finsupp.sum_smul_index' (fun _ => by simp)]
        change _ = (hex u).choose.sum fun w b => (a * b) • (evalPureStarWord F.toPureWightmanField4D w : H)
        simp only [mul_smul, ← Finsupp.smul_sum, (hex u).choose_spec]; exact (hex (a • u)).choose_spec }
    1 (fun u => by
      rw [one_mul]; change ‖wlcCptLinComb F.toPureWightmanField4D (hex u).choose‖ ≤ ‖u.1‖
      rw [norm_wlcCptLinComb_eq F hρ hwlc, (hex u).choose_spec])

/-- Continuous conjugate-linear CPT operator on `H` constructed from `WeakLocalCommutativity4D F`. -/
def cptCLMOfWLC (F : StandardWightmanField4D ρ H) (hρ : IsHolomorphicSpinorRep ρ)
    (hwlc : WeakLocalCommutativity4D F) : H →SL[starRingEnd ℂ] H :=
  (wlcCptDenseCLM F hρ hwlc).extend (pureBorchersSubmodule F.toPureWightmanField4D).subtypeL

lemma cptCLMOfWLC_evalPureStarWord (F : StandardWightmanField4D ρ H)
    (hρ : IsHolomorphicSpinorRep ρ) (hwlc : WeakLocalCommutativity4D F) (w : BorchersWord d) :
    cptCLMOfWLC F hρ hwlc (evalPureStarWord F.toPureWightmanField4D w : H) =
      (pureCptWordEval F.toPureWightmanField4D w : H) := by
  refine (ContinuousLinearMap.extend_eq (wlcCptDenseCLM F hρ hwlc) (denseRange_borchers_wlc F)
    isometry_subtype_coe.isUniformInducing ⟨_, Submodule.subset_span ⟨w, rfl⟩⟩).trans ?_
  dsimp only [wlcCptDenseCLM, LinearMap.mkContinuous_apply]
  refine (wlcCptLinComb_wd F hρ hwlc (c₂ := Finsupp.single w (1 : ℂ)) ?_).trans (by simp [wlcCptLinComb])
  simpa using ((mem_borchers_wlc_iff F.toPureWightmanField4D).mp
    (Submodule.subset_span ⟨w, rfl⟩ : (evalPureStarWord F.toPureWightmanField4D w : H) ∈
      pureBorchersSubmodule F.toPureWightmanField4D)).choose_spec

lemma pureFieldOrAdj_mem_borchers_wlc (F : PureWightmanField4D ρ H) (b : Bool) (α : Fin d)
    (f : TestFn4D) (u : F.domain) (hu : (u : H) ∈ pureBorchersSubmodule F) :
    (pureFieldOrAdj F b α f u : H) ∈ pureBorchersSubmodule F := by
  obtain ⟨c, hc⟩ := (mem_borchers_wlc_iff F).mp hu
  have hu_dom : u = c.sum fun x a => a • evalPureStarWord F x := Subtype.ext (by simpa [Finsupp.sum] using hc.symm)
  rw [hu_dom, map_finsuppSum, Finsupp.sum, Submodule.coe_sum]
  exact Submodule.sum_mem _ fun x _ => by
    rw [map_smul, Submodule.coe_smul_of_tower]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(b, α, f) :: x, rfl⟩)

lemma pureCptWordEval_mem_borchers_wlc (F : PureWightmanField4D ρ H) :
    ∀ w : BorchersWord d, (pureCptWordEval F w : H) ∈ pureBorchersSubmodule F
  | [] => Submodule.subset_span ⟨[], rfl⟩
  | (b, α, f) :: w' => by
      simp only [pureCptWordEval, Submodule.coe_sum, Submodule.coe_smul_of_tower]
      exact Submodule.sum_mem _ fun β _ => Submodule.smul_mem _ _
        (pureFieldOrAdj_mem_borchers_wlc F (!b) β (cptTestFn f) _ (pureCptWordEval_mem_borchers_wlc F w'))

private lemma cptCLMOfWLC_mem_borchers (F : StandardWightmanField4D ρ H)
    (hρ : IsHolomorphicSpinorRep ρ) (hwlc : WeakLocalCommutativity4D F)
    {v : H} (hv : v ∈ pureBorchersSubmodule F.toPureWightmanField4D) :
    cptCLMOfWLC F hρ hwlc v ∈ pureBorchersSubmodule F.toPureWightmanField4D := by
  obtain ⟨c, hc⟩ := (mem_borchers_wlc_iff F.toPureWightmanField4D).mp hv
  rw [← hc, map_finsuppSum]; refine Submodule.sum_mem _ fun x _ => ?_
  dsimp only; rw [map_smulₛₗ, cptCLMOfWLC_evalPureStarWord]
  exact Submodule.smul_mem _ _ (pureCptWordEval_mem_borchers_wlc F.toPureWightmanField4D x)

private lemma cptCLMOfWLC_pureFieldOrAdj_on_borchers (F : StandardWightmanField4D ρ H)
    (hρ : IsHolomorphicSpinorRep ρ) (hwlc : WeakLocalCommutativity4D F)
    (u : F.domain) (hu : (u : H) ∈ pureBorchersSubmodule F.toPureWightmanField4D)
    (b : Bool) (α : Fin d) (f : TestFn4D) :
    cptCLMOfWLC F hρ hwlc (pureFieldOrAdj F.toPureWightmanField4D b α f u : H) =
      ∑ β : Fin d, cptSpinorMatrix ρ b α β •
        (pureFieldOrAdj F.toPureWightmanField4D (!b) β (cptTestFn f)
          ⟨cptCLMOfWLC F hρ hwlc (u : H),
            pureBorchersSubmodule_le_domain F.toPureWightmanField4D
              (cptCLMOfWLC_mem_borchers F hρ hwlc hu)⟩ : H) := by
  obtain ⟨c, hc⟩ := (mem_borchers_wlc_iff F.toPureWightmanField4D).mp hu
  have hu_dom : u = c.sum fun x a => a • evalPureStarWord F.toPureWightmanField4D x :=
    Subtype.ext (by simpa [Finsupp.sum] using hc.symm)
  have hΘu : (⟨cptCLMOfWLC F hρ hwlc (u : H),
      pureBorchersSubmodule_le_domain F.toPureWightmanField4D
        (cptCLMOfWLC_mem_borchers F hρ hwlc hu)⟩ : F.domain) =
      c.sum fun x a => star a • pureCptWordEval F.toPureWightmanField4D x := Subtype.ext (by
    simp only [Finsupp.sum, Submodule.coe_sum, Submodule.coe_smul_of_tower]
    rw [← hc, map_finsuppSum]; refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only; rw [map_smulₛₗ, cptCLMOfWLC_evalPureStarWord]; rfl)
  rw [hΘu, hu_dom, map_finsuppSum]
  simp only [Finsupp.sum, Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smulₛₗ, Finset.smul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hw := cptCLMOfWLC_evalPureStarWord F hρ hwlc ((b, α, f) :: x)
  simp only [evalPureStarWord, pureCptWordEval, Submodule.coe_sum, Submodule.coe_smul_of_tower] at hw
  rw [hw, Finset.smul_sum]; refine Finset.sum_congr rfl fun β _ => by
    simp only [smul_smul, Complex.star_def, RingHom.id_apply]; congr 1; ring

lemma cptCLMOfWLC_sq_word (F : StandardWightmanField4D ρ H)
    (hρ : IsHolomorphicSpinorRep ρ) (hwlc : WeakLocalCommutativity4D F) (w : BorchersWord d) :
    cptCLMOfWLC F hρ hwlc (cptCLMOfWLC F hρ hwlc (evalPureStarWord F.toPureWightmanField4D w : H)) =
      ((-1 : ℂ) ^ (ρ.parity * w.length)) • (evalPureStarWord F.toPureWightmanField4D w : H) := by
  induction w with
  | nil =>
    simp only [evalPureStarWord, List.length_nil, mul_zero, pow_zero, one_smul]
    change cptCLMOfWLC F hρ hwlc (cptCLMOfWLC F hρ hwlc (evalPureStarWord F.toPureWightmanField4D [] : H)) = _
    rw [cptCLMOfWLC_evalPureStarWord, show (pureCptWordEval F.toPureWightmanField4D [] : H) =
      (evalPureStarWord F.toPureWightmanField4D [] : H) from rfl, cptCLMOfWLC_evalPureStarWord]; rfl
  | cons p w' ih =>
    rcases p with ⟨b, α, f⟩
    rw [cptCLMOfWLC_evalPureStarWord]
    have hcw_mem := pureCptWordEval_mem_borchers_wlc F.toPureWightmanField4D w'
    have hdom_eq : (⟨cptCLMOfWLC F hρ hwlc (pureCptWordEval F.toPureWightmanField4D w' : H),
        pureBorchersSubmodule_le_domain F.toPureWightmanField4D
          (cptCLMOfWLC_mem_borchers F hρ hwlc hcw_mem)⟩ : F.domain) =
        ((-1 : ℂ) ^ (ρ.parity * w'.length)) • evalPureStarWord F.toPureWightmanField4D w' :=
      Subtype.ext (by
        change cptCLMOfWLC F hρ hwlc (pureCptWordEval F.toPureWightmanField4D w' : H) = _
        rw [← cptCLMOfWLC_evalPureStarWord F hρ hwlc w', ih]; rfl)
    have hstep (β : Fin d) :
        cptCLMOfWLC F hρ hwlc
          (pureFieldOrAdj F.toPureWightmanField4D (!b) β (cptTestFn f)
            (pureCptWordEval F.toPureWightmanField4D w') : H) =
        ∑ γ : Fin d, cptSpinorMatrix ρ (!b) β γ •
          (((-1 : ℂ) ^ (ρ.parity * w'.length)) •
            (pureFieldOrAdj F.toPureWightmanField4D b γ f
              (evalPureStarWord F.toPureWightmanField4D w') : H)) := by
      have h1 := cptCLMOfWLC_pureFieldOrAdj_on_borchers F hρ hwlc
        (pureCptWordEval F.toPureWightmanField4D w') hcw_mem (!b) β (cptTestFn f)
      simpa [hdom_eq, cptTestFn_involutive, map_smul] using h1
    simp only [pureCptWordEval, evalPureStarWord, Submodule.coe_sum, Submodule.coe_smul_of_tower,
      map_sum, map_smulₛₗ]
    simp_rw [hstep, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
    calc ∑ γ : Fin d, ∑ β : Fin d,
            ((starRingEnd ℂ) (cptSpinorMatrix ρ b α β) * (cptSpinorMatrix ρ (!b) β γ * (-1 : ℂ) ^ (ρ.parity * w'.length))) •
              (pureFieldOrAdj F.toPureWightmanField4D b γ f (evalPureStarWord F.toPureWightmanField4D w') : H)
        = ∑ γ : Fin d,
            ((((cptSpinorMatrix ρ b).map star * cptSpinorMatrix ρ (!b)) α γ) * (-1 : ℂ) ^ (ρ.parity * w'.length)) •
              (pureFieldOrAdj F.toPureWightmanField4D b γ f (evalPureStarWord F.toPureWightmanField4D w') : H) :=
          Finset.sum_congr rfl fun γ _ => by
            rw [← Finset.sum_smul, Matrix.mul_apply, Finset.sum_mul]
            congr 1; exact Finset.sum_congr rfl fun β _ => by simp [Matrix.map_apply]; ring
      _ = ((-1 : ℂ) ^ (ρ.parity * (w'.length + 1))) •
            (pureFieldOrAdj F.toPureWightmanField4D b α f (evalPureStarWord F.toPureWightmanField4D w') : H) := by
          rw [cptSpinorMatrix_conj_mul hρ b, Finset.sum_eq_single α]
          · simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, mul_add, pow_add]
            congr 1; ring
          · intro γ _ hγα; simp [Matrix.one_apply_ne hγα.symm]
          · intro h; exact absurd (Finset.mem_univ α) h

/-- **Antiunitary CPT Operator Constructed from `WeakLocalCommutativity4D F` Alone (Zero Locality):**
Satisfies `Θ⁴ = 1`, vacuum invariance, Poincaré CPT covariance, exact mixed-word field/adjoint CPT
transformation, and `Θ² = (-1)^(ρ.parity * F)`. -/
def cptOpOfWLC (F : StandardWightmanField4D ρ H) (hρ : IsHolomorphicSpinorRep ρ)
    (hwlc : WeakLocalCommutativity4D F) : H ≃ₗᵢ⋆[ℂ] H := by
  have hde := denseRange_borchers_wlc F
  have hnorm (ψ : H) : ‖cptCLMOfWLC F hρ hwlc ψ‖ = ‖ψ‖ :=
    hde.induction_on ψ (isClosed_eq (continuous_norm.comp (cptCLMOfWLC F hρ hwlc).continuous) continuous_norm)
      fun u => by
        change ‖(wlcCptDenseCLM F hρ hwlc).extend (pureBorchersSubmodule F.toPureWightmanField4D).subtypeL
          ((pureBorchersSubmodule F.toPureWightmanField4D).subtypeL u)‖ = ‖(u : H)‖
        rw [ContinuousLinearMap.extend_eq _ hde isometry_subtype_coe.isUniformInducing u]
        change ‖wlcCptLinComb F.toPureWightmanField4D _‖ = ‖(u : H)‖
        rw [norm_wlcCptLinComb_eq F hρ hwlc]
        exact congr_arg norm ((mem_borchers_wlc_iff F.toPureWightmanField4D).mp u.2).choose_spec
  let T : H →SL[starRingEnd ℂ] H := cptCLMOfWLC F hρ hwlc
  have hfour (ψ : H) : T (T (T (T ψ))) = ψ :=
    hde.induction_on ψ
      (isClosed_eq (T.continuous.comp (T.continuous.comp (T.continuous.comp T.continuous))) continuous_id)
      fun u => by
        obtain ⟨c, hc⟩ := (mem_borchers_wlc_iff F.toPureWightmanField4D).mp u.2
        change T (T (T (T u.1))) = u.1
        rw [← hc, map_finsuppSum, map_finsuppSum, map_finsuppSum, map_finsuppSum]
        refine Finset.sum_congr rfl fun w _ => ?_; dsimp only
        rw [map_smulₛₗ, map_smulₛₗ, starRingEnd_self_apply, map_smulₛₗ, map_smulₛₗ,
          starRingEnd_self_apply, cptCLMOfWLC_sq_word F hρ hwlc w, map_smulₛₗ, map_smulₛₗ,
          starRingEnd_self_apply, cptCLMOfWLC_sq_word F hρ hwlc w, smul_smul, smul_smul, mul_assoc,
          ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
  exact ⟨⟨⟨⟨T, T.map_add⟩, T.map_smulₛₗ⟩, fun ψ => T (T (T ψ)), fun ψ => hfour ψ, fun ψ => hfour ψ⟩, hnorm⟩

lemma cptOpOfWLC_apply (F : StandardWightmanField4D ρ H) (hρ : IsHolomorphicSpinorRep ρ)
    (hwlc : WeakLocalCommutativity4D F) (ψ : H) :
    cptOpOfWLC F hρ hwlc ψ = cptCLMOfWLC F hρ hwlc ψ := rfl

lemma cptOpOfWLC_poincare (F : StandardWightmanField4D ρ H) (hρ : IsHolomorphicSpinorRep ρ)
    (hwlc : WeakLocalCommutativity4D F) (g : PoincareCover) (ψ : H) :
    cptOpOfWLC F hρ hwlc (F.U g ψ) = F.U ⟨g.rot, -g.trans⟩ (cptOpOfWLC F hρ hwlc ψ) := by
  have hde := denseRange_borchers_wlc F
  have hcov (g' : PoincareCover) (b : Bool) (α : Fin d) (f : TestFn4D) (u : F.domain) :
      F.U g' (pureFieldOrAdj F.toPureWightmanField4D b α f u : H) =
        ∑ β : Fin d, (slotSpinorRep ρ b).toRealRep g'.rot⁻¹ α β •
          (pureFieldOrAdj F.toPureWightmanField4D b β (poincareTestAct g' f)
            ⟨F.U g' (u : H), F.domain_poincare_inv g' u.2⟩ : H) := by
    cases b
    · simpa [pureFieldOrAdj, slotSpinorRep] using F.poincare_covariant g' α f u
    · simpa [pureFieldOrAdj, slotSpinorRep, conjSpinorRep_toRealRep] using
        F.fieldAdj_poincare_covariant g' α f u
  have hstar_slot (A : SL2C) (b : Bool) (α β : Fin d) :
      (starRingEnd ℂ) ((slotSpinorRep ρ b).toRealRep A α β) =
        (slotSpinorRep ρ (!b)).toRealRep A α β := by
    cases b <;> simp [slotSpinorRep, conjSpinorRep_toRealRep]
  have hword : ∀ w : BorchersWord d,
      (F.U g (evalPureStarWord F.toPureWightmanField4D w : H) ∈ pureBorchersSubmodule F.toPureWightmanField4D) ∧
      cptCLMOfWLC F hρ hwlc (F.U g (evalPureStarWord F.toPureWightmanField4D w : H)) =
        F.U ⟨g.rot, -g.trans⟩ (cptCLMOfWLC F hρ hwlc (evalPureStarWord F.toPureWightmanField4D w : H)) := by
    intro w; induction w with
    | nil =>
      refine ⟨by change F.U g F.Ω ∈ _; rw [F.Ω_inv g]; exact Submodule.subset_span ⟨[], rfl⟩, ?_⟩
      change cptCLMOfWLC F hρ hwlc (F.U g F.Ω) = F.U ⟨g.rot, -g.trans⟩ (cptCLMOfWLC F hρ hwlc F.Ω)
      rw [F.Ω_inv g, show F.Ω = (evalPureStarWord F.toPureWightmanField4D [] : H) from rfl,
        cptCLMOfWLC_evalPureStarWord, pureCptWordEval, F.Ω_inv]
    | cons p w' ih =>
      rcases p with ⟨b, α, f⟩
      refine ⟨by rw [evalPureStarWord, hcov]; exact Submodule.sum_mem _ fun β _ =>
          Submodule.smul_mem _ _ (pureFieldOrAdj_mem_borchers_wlc F.toPureWightmanField4D b β _ _ ih.1), ?_⟩
      have hΘw' : (⟨cptCLMOfWLC F hρ hwlc (F.U g (evalPureStarWord F.toPureWightmanField4D w' : H)),
          pureBorchersSubmodule_le_domain F.toPureWightmanField4D
            (cptCLMOfWLC_mem_borchers F hρ hwlc ih.1)⟩ : F.domain) =
          ⟨F.U ⟨g.rot, -g.trans⟩ (pureCptWordEval F.toPureWightmanField4D w' : H),
            F.domain_poincare_inv _ (pureCptWordEval F.toPureWightmanField4D w').2⟩ :=
        Subtype.ext (by dsimp only; rw [ih.2, cptCLMOfWLC_evalPureStarWord])
      have hstep (β : Fin d) :
          cptCLMOfWLC F hρ hwlc (pureFieldOrAdj F.toPureWightmanField4D b β (poincareTestAct g f)
            ⟨F.U g (evalPureStarWord F.toPureWightmanField4D w' : H),
              F.domain_poincare_inv g (evalPureStarWord F.toPureWightmanField4D w').2⟩ : H) =
          ∑ γ : Fin d, cptSpinorMatrix ρ b β γ •
            (pureFieldOrAdj F.toPureWightmanField4D (!b) γ (poincareTestAct ⟨g.rot, -g.trans⟩ (cptTestFn f))
              ⟨F.U ⟨g.rot, -g.trans⟩ (pureCptWordEval F.toPureWightmanField4D w' : H),
                F.domain_poincare_inv _ (pureCptWordEval F.toPureWightmanField4D w').2⟩ : H) := by
        simpa [hΘw', cptTestFn_poincare] using
          cptCLMOfWLC_pureFieldOrAdj_on_borchers F hρ hwlc
            ⟨F.U g (evalPureStarWord F.toPureWightmanField4D w' : H),
              F.domain_poincare_inv g (evalPureStarWord F.toPureWightmanField4D w').2⟩ ih.1 b β (poincareTestAct g f)
      rw [cptCLMOfWLC_evalPureStarWord, evalPureStarWord, pureCptWordEval, hcov, map_sum]
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, map_sum, map_smul, map_smulₛₗ]
      simp_rw [hstep, hcov]; simp only [Finset.smul_sum, smul_smul, hstar_slot]
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun γ _ => ?_; rw [← Finset.sum_smul, ← Finset.sum_smul]; congr 1
      have hmat := congr_fun (congr_fun (cptSpinorMatrix_comm_real ρ b g.rot⁻¹) α) γ
      simp only [Matrix.mul_apply] at hmat; exact hmat.symm
  refine hde.induction_on ψ
    (isClosed_eq ((cptOpOfWLC F hρ hwlc).continuous.comp (F.U g).continuous)
      ((F.U ⟨g.rot, -g.trans⟩).continuous.comp (cptOpOfWLC F hρ hwlc).continuous)) fun u => ?_
  obtain ⟨c, hc⟩ := (mem_borchers_wlc_iff F.toPureWightmanField4D).mp u.2
  change cptCLMOfWLC F hρ hwlc (F.U g u.1) = F.U ⟨g.rot, -g.trans⟩ (cptCLMOfWLC F hρ hwlc u.1)
  rw [← hc, map_finsuppSum, map_finsuppSum, map_finsuppSum, map_finsuppSum]
  refine Finset.sum_congr rfl fun w _ => by
    dsimp only; rw [map_smul, map_smulₛₗ, map_smulₛₗ, map_smul, (hword w).2]

/-- **Jost Forward Theorem (`WLC ⟹ CPT`):**
From `WeakLocalCommutativity4D F` alone (zero locality hypothesis!), `Θ := cptOpOfWLC F hρ hwlc`
is an antiunitary operator on `H` with `Θ Ω = Ω`, Poincaré CPT covariance, exact mixed field/adjoint
CPT transformation on every Borchers word, and `Θ² = 1` (bosons) / `Θ² = (-1)^F` (fermions). -/
theorem wlc_implies_cpt_4d (F : StandardWightmanField4D ρ H) (hρ : IsHolomorphicSpinorRep ρ)
    (hwlc : WeakLocalCommutativity4D F) :
    let Θ : H ≃ₗᵢ⋆[ℂ] H := cptOpOfWLC F hρ hwlc
    (∀ ψ χ : H, ⟪Θ ψ, Θ χ⟫_ℂ = ⟪χ, ψ⟫_ℂ) ∧
    Θ F.Ω = F.Ω ∧
    (∀ (g : PoincareCover) (ψ : H), Θ (F.U g ψ) = F.U ⟨g.rot, -g.trans⟩ (Θ ψ)) ∧
    (∀ (b : Bool) (α : Fin d) (f : TestFn4D) (w : BorchersWord d),
      ∃ hmem : Θ (evalPureStarWord F.toPureWightmanField4D w : H) ∈ F.domain,
        Θ (pureFieldOrAdj F.toPureWightmanField4D b α f
            (evalPureStarWord F.toPureWightmanField4D w) : H) =
          ∑ β : Fin d, cptSpinorMatrix ρ b α β •
            (pureFieldOrAdj F.toPureWightmanField4D (!b) β (cptTestFn f)
              ⟨Θ (evalPureStarWord F.toPureWightmanField4D w : H), hmem⟩ : H)) ∧
    (Even ρ.parity → ∀ ψ : H, Θ (Θ ψ) = ψ) ∧
    (Odd ρ.parity → ∀ w : BorchersWord d,
      Θ (Θ (evalPureStarWord F.toPureWightmanField4D w : H)) =
        ((-1 : ℂ) ^ w.length) • (evalPureStarWord F.toPureWightmanField4D w : H)) := by
  intro Θ
  have hde := denseRange_borchers_wlc F
  refine ⟨fun ψ χ => antiunitary_inner Θ ψ χ, ?_, fun g ψ => cptOpOfWLC_poincare F hρ hwlc g ψ,
    fun b α f w => ?_, fun hev ψ => ?_, fun hodd w => ?_⟩
  · change cptCLMOfWLC F hρ hwlc (evalPureStarWord F.toPureWightmanField4D [] : H) = F.Ω
    rw [cptCLMOfWLC_evalPureStarWord]; rfl
  · have hmem : Θ (evalPureStarWord F.toPureWightmanField4D w : H) ∈ F.domain := by
      rw [cptOpOfWLC_apply, cptCLMOfWLC_evalPureStarWord]
      exact (pureCptWordEval F.toPureWightmanField4D w).2
    refine ⟨hmem, ?_⟩
    have hdom : (⟨Θ (evalPureStarWord F.toPureWightmanField4D w : H), hmem⟩ : F.domain) =
        pureCptWordEval F.toPureWightmanField4D w :=
      Subtype.ext (cptCLMOfWLC_evalPureStarWord F hρ hwlc w)
    rw [hdom, cptOpOfWLC_apply]
    simpa [evalPureStarWord, pureCptWordEval, Submodule.coe_sum, Submodule.coe_smul_of_tower] using
      cptCLMOfWLC_evalPureStarWord F hρ hwlc ((b, α, f) :: w)
  · refine hde.induction_on ψ
      (isClosed_eq (Θ.continuous.comp Θ.continuous) continuous_id) fun u => ?_
    obtain ⟨c, hc⟩ := (mem_borchers_wlc_iff F.toPureWightmanField4D).mp u.2
    change cptCLMOfWLC F hρ hwlc (cptCLMOfWLC F hρ hwlc u.1) = u.1
    rw [← hc, map_finsuppSum, map_finsuppSum]
    refine Finset.sum_congr rfl fun w _ => ?_; dsimp only
    rw [map_smulₛₗ, map_smulₛₗ, starRingEnd_self_apply, cptCLMOfWLC_sq_word F hρ hwlc w,
      (hev.mul_right w.length).neg_one_pow, one_smul]
  · change cptCLMOfWLC F hρ hwlc (cptCLMOfWLC F hρ hwlc (evalPureStarWord F.toPureWightmanField4D w : H)) = _
    rw [cptCLMOfWLC_sq_word F hρ hwlc w, pow_mul, hodd.neg_one_pow]

end WLCForward
end
end SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D
