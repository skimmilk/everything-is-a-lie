/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DHilbertSpace
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Unconditional 4D Osterwalder–Schrader Self-Adjoint Positive Contraction Semigroup

For EVERY 4D Osterwalder–Schrader Schwinger system `E : OSSchwingerSystem4D`, constructs the
Euclidean time-translation contraction semigroup `osTimeT E t ht : OSHilbert E →L[ℂ] OSHilbert E`
(`t ≥ 0`) directly from `(E0')`, `(E1)`, and `(E2)`:

1. **Symmetry (`osInner_osTimeAlgAct_symm`):** `⟪T_t x, y⟫_OS = ⟪x, T_t y⟫_OS` on `OSBorchersAlg`
   from time-reflection covariance `θ (T_t f) = T_{-t} (θ f)` and Euclidean time translation
   invariance.
2. **Polynomial Growth & Iterated Cauchy–Schwarz Contraction (`osTimeAlgAct_norm_le`):**
   Proves `‖osEmbed E (osTimeAlgAct t ht x)‖ ≤ ‖osEmbed E x‖` unconditionally by iterating
   `‖T_t x‖^(2^k) ≤ ‖x‖^(2^k - 1) ‖T_{2^k t} x‖` against polynomial growth of translated
   Schwartz seminorms.
3. **Semigroup Properties (`osTimeT E`):** Proves `‖osTimeT E t ht‖ ≤ 1`, `osTimeT_zero`,
   `osTimeT_add`, `osTimeT_selfAdj`, `osTimeT_pos` (`0 ≤ (⟪ψ, T_t ψ⟫_ℂ).re`), `osTimeT_vac`,
   `osTimeT_comm_spaceU`, and strong continuity `osTimeT_continuousOn` on `[0, ∞)`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
open MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace

noncomputable section

/-! ### Section 1: Positive-Time Algebra Shift, Symmetry, and Translated Seminorm Bound -/

/-- Positive-time Euclidean shift action on `OSBorchersAlg` (`t ≥ 0`). -/
def osTimeAlgAct (t : ℝ) (ht : 0 ≤ t) : OSBorchersAlg →ₗ[ℂ] OSBorchersAlg :=
  Finsupp.lmapDomain ℂ ℂ (fun w : OSWord => w.map (posShiftTime t ht))

lemma osTimeAlgAct_single (t : ℝ) (ht : 0 ≤ t) (w : OSWord) (c : ℂ) :
    osTimeAlgAct t ht (Finsupp.single w c) = Finsupp.single (w.map (posShiftTime t ht)) c :=
  Finsupp.mapDomain_single

lemma osTimeAlgAct_congr {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (h : t₁ = t₂) :
    osTimeAlgAct t₁ ht₁ = osTimeAlgAct t₂ ht₂ := by
  subst h; rfl

lemma osTimeAlgAct_add {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (x : OSBorchersAlg) :
    osTimeAlgAct t₁ ht₁ (osTimeAlgAct t₂ ht₂ x) = osTimeAlgAct (t₁ + t₂) (add_nonneg ht₁ ht₂) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | single w c =>
    rw [osTimeAlgAct_single, osTimeAlgAct_single, osTimeAlgAct_single]
    congr 1; rw [List.map_map]; exact List.map_congr_left fun f _ => posShiftTime_add ht₁ ht₂ f

/-- **Symmetry of Euclidean Time Shifts on `OSBorchersAlg`:**
`⟪T_t x, y⟫_OS = ⟪x, T_t y⟫_OS`. -/
lemma osInner_osTimeAlgAct_symm (E : OSSchwingerSystem4D) {t : ℝ} (ht : 0 ≤ t)
    (x y : OSBorchersAlg) :
    osInner E (osTimeAlgAct t ht x) y = osInner E x (osTimeAlgAct t ht y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [osInner_zero_left]
  | add x₁ x₂ ih₁ ih₂ => simp only [map_add, osInner_add_left, ih₁, ih₂]
  | single u cu =>
    induction y using Finsupp.induction_linear with
    | zero => simp [osInner_zero_right]
    | add y₁ y₂ ih₁ ih₂ => simp only [map_add, osInner_add_right, ih₁, ih₂]
    | single v cv =>
      simp only [osTimeAlgAct_single, osInner_single_single]
      congr 1
      rw [← E.evalSchwingerList_trans (euclidTimeVec t) (osWordReflect (u.map (posShiftTime t ht)) ++ v.map Subtype.val)]
      congr 1
      simp only [osWordReflect, List.map_append, List.map_reverse, List.map_map]
      congr 1
      congr 1
      refine List.map_congr_left fun f _ => ?_
      change euclidTransTestFn (euclidTimeVec t) (thetaTestFn (euclidTransTestFn (euclidTimeVec t) f.1)) =
        thetaTestFn f.1
      rw [thetaTestFn_euclidTrans, timeReflect4D_euclidTimeVec, euclidTransTestFn_add,
        show euclidTimeVec t + euclidTimeVec (-t) = 0 by ext μ; fin_cases μ <;> simp [euclidTimeVec],
        euclidTransTestFn_zero]

/-- Polynomial seminorm growth of a translated 4D Schwartz test function. -/
lemma seminorm_euclidTransTestFn_le (k l : ℕ) (a : Momentum) (f : TestFn4D) :
    SchwartzMap.seminorm ℂ k l (euclidTransTestFn a f) ≤
      2 ^ k * (1 + ‖a‖) ^ k * (SchwartzMap.seminorm ℂ k l f + SchwartzMap.seminorm ℂ 0 l f) := by
  refine SchwartzMap.seminorm_le_bound ℂ k l (euclidTransTestFn a f) (by positivity) fun x => ?_
  have hderiv : iteratedFDeriv ℝ l (⇑(euclidTransTestFn a f)) x = iteratedFDeriv ℝ l (⇑f) (x - a) := by
    have hfun : (⇑(euclidTransTestFn a f) : Momentum → ℂ) = fun y => f (y - a) :=
      funext fun y => euclidTransTestFn_apply a f y
    rw [hfun, iteratedFDeriv_comp_sub]
  rw [hderiv]
  have hnorm_x : ‖x‖ ^ k ≤ 2 ^ k * (‖x - a‖ ^ k + ‖a‖ ^ k) := by
    have htri : ‖x‖ ≤ ‖x - a‖ + ‖a‖ := by simpa using norm_add_le (x - a) a
    have hmax : ‖x - a‖ + ‖a‖ ≤ 2 * max ‖x - a‖ ‖a‖ := by
      linarith [le_max_left ‖x - a‖ ‖a‖, le_max_right ‖x - a‖ ‖a‖]
    calc ‖x‖ ^ k ≤ (2 * max ‖x - a‖ ‖a‖) ^ k := pow_le_pow_left₀ (norm_nonneg _) (htri.trans hmax) k
      _ = 2 ^ k * (max ‖x - a‖ ‖a‖) ^ k := mul_pow _ _ _
      _ ≤ 2 ^ k * (‖x - a‖ ^ k + ‖a‖ ^ k) := mul_le_mul_of_nonneg_left (by
          rcases le_total ‖x - a‖ ‖a‖ with h | h
          · rw [max_eq_right h]; linarith [pow_nonneg (norm_nonneg (x - a)) k]
          · rw [max_eq_left h]; linarith [pow_nonneg (norm_nonneg a) k]) (by positivity)
  have h1 : ‖x - a‖ ^ k * ‖iteratedFDeriv ℝ l (⇑f) (x - a)‖ ≤ SchwartzMap.seminorm ℂ k l f :=
    SchwartzMap.le_seminorm ℂ k l f (x - a)
  have h2 : ‖iteratedFDeriv ℝ l (⇑f) (x - a)‖ ≤ SchwartzMap.seminorm ℂ 0 l f := by
    simpa using SchwartzMap.le_seminorm ℂ 0 l f (x - a)
  have ha_le : ‖a‖ ^ k ≤ (1 + ‖a‖) ^ k := pow_le_pow_left₀ (norm_nonneg _) (by linarith) k
  have h1_le : (1 : ℝ) ≤ (1 + ‖a‖) ^ k := one_le_pow₀ (by linarith [norm_nonneg a])
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ l (⇑f) (x - a)‖
      ≤ 2 ^ k * (‖x - a‖ ^ k + ‖a‖ ^ k) * ‖iteratedFDeriv ℝ l (⇑f) (x - a)‖ :=
        mul_le_mul_of_nonneg_right hnorm_x (norm_nonneg _)
    _ = 2 ^ k * (‖x - a‖ ^ k * ‖iteratedFDeriv ℝ l (⇑f) (x - a)‖ +
          ‖a‖ ^ k * ‖iteratedFDeriv ℝ l (⇑f) (x - a)‖) := by ring
    _ ≤ 2 ^ k * ((1 + ‖a‖) ^ k * SchwartzMap.seminorm ℂ k l f +
          (1 + ‖a‖) ^ k * SchwartzMap.seminorm ℂ 0 l f) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · exact h1.trans (le_mul_of_one_le_left (apply_nonneg _ _) h1_le)
        · exact mul_le_mul ha_le h2 (norm_nonneg _) (by positivity)
    _ = 2 ^ k * (1 + ‖a‖) ^ k * (SchwartzMap.seminorm ℂ k l f + SchwartzMap.seminorm ℂ 0 l f) := by ring

/-! ### Section 2: Polynomial Growth and Iterated Cauchy–Schwarz Contraction Bound -/

section OSSemigroup

variable (E : OSSchwingerSystem4D)

private lemma osInner_osTimeAlgAct_poly_bound (x : OSBorchersAlg) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 ≤ t),
      ‖osInner E x (osTimeAlgAct t ht x)‖ ≤ C * (1 + t) ^ N := by
  obtain ⟨C₁, C₂, β, s, hC₁, hC₂, hβ, hE0'⟩ := E.linear_growth
  have hword (u v : OSWord) : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 ≤ t),
      ‖evalSchwingerList E.S (osWordReflect u ++ (v.map (posShiftTime t ht)).map Subtype.val)‖ ≤
        C * (1 + t) ^ N := by
    let n : ℕ := u.length + v.length
    let M : ℕ := s
    let idx : Finset (ℕ × ℕ) := Finset.Iic M ×ˢ Finset.Iic M
    let base : Fin n → TestFn4D := fun i =>
      if hi : i.1 < u.length then (osWordReflect u)[i.1]'(by simp [osWordReflect]; exact hi)
      else (v[i.1 - u.length]'(by omega)).1
    let constProd : ℝ := ∏ i : Fin n, ∑ p ∈ idx,
      2 ^ p.1 * (SchwartzMap.seminorm ℂ p.1 p.2 (base i) + SchwartzMap.seminorm ℂ 0 p.2 (base i))
    have hconst_nn : 0 ≤ constProd :=
      Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun p _ => by
        have h1 := apply_nonneg (SchwartzMap.seminorm ℂ p.1 p.2) (base i)
        have h2 := apply_nonneg (SchwartzMap.seminorm ℂ 0 p.2) (base i)
        positivity
    refine ⟨C₁ * C₂ ^ n * ((Nat.factorial n : ℝ) ^ β) * constProd, M * n, by positivity, fun t ht => ?_⟩
    have hlen : (osWordReflect u ++ (v.map (posShiftTime t ht)).map Subtype.val).length = n := by
      simp only [List.length_append, List.length_map, osWordReflect, List.length_reverse, n]
    let f_t : Fin n → TestFn4D := fun i =>
      if hi : i.1 < u.length then base i else euclidTransTestFn (euclidTimeVec t) (base i)
    have heq : evalSchwingerList E.S (osWordReflect u ++ (v.map (posShiftTime t ht)).map Subtype.val) =
        E.S n (prodSchwartz f_t) := by
      unfold evalSchwingerList
      refine evalSchwingerList_eq_of_len_eq E.S hlen _ f_t fun i => ?_
      by_cases hi : i.1 < u.length
      · have hlu : i.1 < (osWordReflect u).length := by simp [osWordReflect]; exact hi
        simp only [List.getElem_append_left hlu, f_t, base, Fin.val_cast, dif_pos hi]
      · have hge : (osWordReflect u).length ≤ i.1 := by simp [osWordReflect]; omega
        rw [List.getElem_append_right hge]
        have hlen_ref : (osWordReflect u).length = u.length := by simp [osWordReflect]
        simp only [f_t, base, Fin.val_cast, dif_neg hi, List.getElem_map]
        have hidx : i.1 - (osWordReflect u).length = i.1 - u.length := by omega
        simp only [hidx]; rfl
    rw [heq]
    refine (hE0' n f_t).trans ?_
    have hnorm_a : ‖euclidTimeVec t‖ ≤ t := by
      rw [pi_norm_le_iff_of_nonneg ht]; intro μ; fin_cases μ <;> simp [euclidTimeVec, abs_of_nonneg ht, ht]
    have hslot (i : Fin n) :
        (∑ p ∈ idx, SchwartzMap.seminorm ℂ p.1 p.2 (f_t i)) ≤
          (1 + t) ^ M * ∑ p ∈ idx,
            2 ^ p.1 * (SchwartzMap.seminorm ℂ p.1 p.2 (base i) + SchwartzMap.seminorm ℂ 0 p.2 (base i)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun p hp => ?_
      have hp1 : p.1 ≤ M := Finset.mem_Iic.mp (Finset.mem_product.mp hp).1
      have hpow_le : (1 + t) ^ p.1 ≤ (1 + t) ^ M := pow_le_pow_right₀ (by linarith) hp1
      by_cases hi : i.1 < u.length
      · simp only [f_t, dif_pos hi]
        have h1 : (1 : ℝ) ≤ (1 + t) ^ M * 2 ^ p.1 := by
          have : (1 : ℝ) ≤ (1 + t) ^ M := one_le_pow₀ (by linarith)
          have : (1 : ℝ) ≤ 2 ^ p.1 := one_le_pow₀ (by norm_num)
          nlinarith
        nlinarith [apply_nonneg (SchwartzMap.seminorm ℂ p.1 p.2) (base i),
          apply_nonneg (SchwartzMap.seminorm ℂ 0 p.2) (base i)]
      · simp only [f_t, dif_neg hi]
        have htr := seminorm_euclidTransTestFn_le p.1 p.2 (euclidTimeVec t) (base i)
        have ha_pow : (1 + ‖euclidTimeVec t‖) ^ p.1 ≤ (1 + t) ^ M :=
          (pow_le_pow_left₀ (by positivity) (by linarith) p.1).trans hpow_le
        have hsn_nn : 0 ≤ SchwartzMap.seminorm ℂ p.1 p.2 (base i) + SchwartzMap.seminorm ℂ 0 p.2 (base i) :=
          add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
        calc SchwartzMap.seminorm ℂ p.1 p.2 (euclidTransTestFn (euclidTimeVec t) (base i))
            ≤ 2 ^ p.1 * (1 + ‖euclidTimeVec t‖) ^ p.1 *
                (SchwartzMap.seminorm ℂ p.1 p.2 (base i) + SchwartzMap.seminorm ℂ 0 p.2 (base i)) := htr
          _ ≤ 2 ^ p.1 * (1 + t) ^ M *
                (SchwartzMap.seminorm ℂ p.1 p.2 (base i) + SchwartzMap.seminorm ℂ 0 p.2 (base i)) := by
              gcongr
          _ = (1 + t) ^ M * (2 ^ p.1 *
                (SchwartzMap.seminorm ℂ p.1 p.2 (base i) + SchwartzMap.seminorm ℂ 0 p.2 (base i))) := by ring
    have hprod : (∏ i : Fin n, ∑ p ∈ idx, SchwartzMap.seminorm ℂ p.1 p.2 (f_t i)) ≤
        (1 + t) ^ (M * n) * constProd := by
      calc (∏ i : Fin n, ∑ p ∈ idx, SchwartzMap.seminorm ℂ p.1 p.2 (f_t i))
          ≤ ∏ i : Fin n, ((1 + t) ^ M * ∑ p ∈ idx,
              2 ^ p.1 * (SchwartzMap.seminorm ℂ p.1 p.2 (base i) + SchwartzMap.seminorm ℂ 0 p.2 (base i))) :=
            Finset.prod_le_prod (fun i _ => Finset.sum_nonneg fun _ _ => apply_nonneg _ _) fun i _ => hslot i
        _ = (1 + t) ^ (M * n) * constProd := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    calc C₁ * C₂ ^ n * (n.factorial : ℝ) ^ β * ∏ i : Fin n, ∑ p ∈ idx, SchwartzMap.seminorm ℂ p.1 p.2 (f_t i)
        ≤ C₁ * C₂ ^ n * (n.factorial : ℝ) ^ β * ((1 + t) ^ (M * n) * constProd) := by gcongr
      _ = C₁ * C₂ ^ n * (n.factorial : ℝ) ^ β * constProd * (1 + t) ^ (M * n) := by ring
  choose Cw Nw hCw hbd using hword
  let Nmax : ℕ := x.support.sup fun u => x.support.sup fun v => Nw u v
  let Ctot : ℝ := ∑ u ∈ x.support, ∑ v ∈ x.support, ‖x u‖ * ‖x v‖ * Cw u v
  refine ⟨Ctot, Nmax, Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
    have := hCw u v; positivity, fun t ht => ?_⟩
  have hsum_eq : osInner E x (osTimeAlgAct t ht x) =
      ∑ u ∈ x.support, ∑ v ∈ x.support,
        star (x u) * x v * evalSchwingerList E.S (osWordReflect u ++ (v.map (posShiftTime t ht)).map Subtype.val) := by
    have hx : x = ∑ u ∈ x.support, Finsupp.single u (x u) := (Finsupp.sum_single x).symm
    conv_lhs => rw [hx, map_sum]
    have hL (s : Finset OSWord) (y : OSBorchersAlg) :
        osInner E (∑ u ∈ s, Finsupp.single u (x u)) y = ∑ u ∈ s, osInner E (Finsupp.single u (x u)) y := by
      classical
      induction s using Finset.induction_on with
      | empty => simp [osInner_zero_left]
      | insert a s ha ih => rw [Finset.sum_insert ha, osInner_add_left, ih, Finset.sum_insert ha]
    have hR (s : Finset OSWord) (a : OSBorchersAlg) :
        osInner E a (∑ v ∈ s, osTimeAlgAct t ht (Finsupp.single v (x v))) =
          ∑ v ∈ s, osInner E a (osTimeAlgAct t ht (Finsupp.single v (x v))) := by
      classical
      induction s using Finset.induction_on with
      | empty => simp [osInner_zero_right]
      | insert a' s ha ih => rw [Finset.sum_insert ha, osInner_add_right, ih, Finset.sum_insert ha]
    rw [hL]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hR]
    exact Finset.sum_congr rfl fun v _ => by rw [osTimeAlgAct_single, osInner_single_single]
  rw [hsum_eq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u hu => ?_)
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun v hv => ?_)
  rw [norm_mul, norm_mul, norm_star]
  have hNle : Nw u v ≤ Nmax :=
    (Finset.le_sup (f := fun v' => Nw u v') hv).trans
      (Finset.le_sup (f := fun u' => x.support.sup fun v' => Nw u' v') hu)
  have hpow : (1 + t) ^ Nw u v ≤ (1 + t) ^ Nmax := pow_le_pow_right₀ (by linarith) hNle
  have hCw_nn := hCw u v
  calc ‖x u‖ * ‖x v‖ * ‖evalSchwingerList E.S (osWordReflect u ++ (v.map (posShiftTime t ht)).map Subtype.val)‖
      ≤ ‖x u‖ * ‖x v‖ * (Cw u v * (1 + t) ^ Nw u v) := by gcongr; exact hbd u v t ht
    _ ≤ ‖x u‖ * ‖x v‖ * (Cw u v * (1 + t) ^ Nmax) := by gcongr
    _ = ‖x u‖ * ‖x v‖ * Cw u v * (1 + t) ^ Nmax := by ring

/-- **Unconditional OS Semigroup Contraction Bound on `OSBorchersAlg`:**
`‖osEmbed E (osTimeAlgAct t ht x)‖ ≤ ‖osEmbed E x‖` for every `x : OSBorchersAlg` and `t ≥ 0`. -/
theorem osTimeAlgAct_norm_le {t : ℝ} (ht : 0 ≤ t) (x : OSBorchersAlg) :
    ‖osEmbed E (osTimeAlgAct t ht x)‖ ≤ ‖osEmbed E x‖ := by
  have hstep : ∀ (s : ℝ) (hs : 0 ≤ s),
      ‖osEmbed E (osTimeAlgAct s hs x)‖ ^ 2 ≤
        ‖osEmbed E x‖ * ‖osEmbed E (osTimeAlgAct (2 * s) (by positivity) x)‖ := fun s hs => by
    have hsq : ‖osEmbed E (osTimeAlgAct s hs x)‖ ^ 2 = (osInner E x (osTimeAlgAct (2 * s) (by positivity) x)).re := by
      rw [osEmbed_norm_sq, osInner_osTimeAlgAct_symm, osTimeAlgAct_add,
        osTimeAlgAct_congr (add_nonneg hs hs) (by positivity : 0 ≤ 2 * s) (by ring)]
    rw [hsq]
    have hcs := osInner_cauchy_schwarz E x (osTimeAlgAct (2 * s) (by positivity) x)
    rw [← osEmbed_norm_sq E x, ← osEmbed_norm_sq E (osTimeAlgAct (2 * s) (by positivity) x)] at hcs
    have hre : (osInner E x (osTimeAlgAct (2 * s) (by positivity) x)).re ≤
        ‖osInner E x (osTimeAlgAct (2 * s) (by positivity) x)‖ := Complex.re_le_norm _
    have hnorm_le : ‖osInner E x (osTimeAlgAct (2 * s) (by positivity) x)‖ ≤
        ‖osEmbed E x‖ * ‖osEmbed E (osTimeAlgAct (2 * s) (by positivity) x)‖ := by
      rw [← mul_pow] at hcs
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hcs
    exact hre.trans hnorm_le
  by_cases hx0 : ‖osEmbed E x‖ = 0
  · have h0 := hstep t ht; rw [hx0, zero_mul] at h0
    have hzero : ‖osEmbed E (osTimeAlgAct t ht x)‖ = 0 := by nlinarith [norm_nonneg (osEmbed E (osTimeAlgAct t ht x))]
    rw [hzero, hx0]
  · have hx_pos : 0 < ‖osEmbed E x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
    have hiter : ∀ k : ℕ, ‖osEmbed E (osTimeAlgAct t ht x)‖ ^ (2 ^ k) ≤
        ‖osEmbed E x‖ ^ (2 ^ k - 1) * ‖osEmbed E (osTimeAlgAct ((2 ^ k : ℝ) * t) (by positivity) x)‖ := by
      intro k; induction k with
      | zero =>
        rw [pow_zero, pow_one, Nat.sub_self, pow_zero, one_mul,
          osTimeAlgAct_congr (by positivity : 0 ≤ (2 ^ 0 : ℝ) * t) ht (by norm_num)]
      | succ k ih =>
        have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have hsq := pow_le_pow_left₀ (by positivity) ih 2
        rw [← pow_mul, mul_pow, ← pow_mul, show 2 ^ k * 2 = 2 ^ (k + 1) by ring] at hsq
        have hst := hstep ((2 ^ k : ℝ) * t) (by positivity)
        rw [osTimeAlgAct_congr (by positivity : 0 ≤ 2 * ((2 ^ k : ℝ) * t))
          (by positivity : 0 ≤ (2 ^ (k + 1) : ℝ) * t) (by ring)] at hst
        calc ‖osEmbed E (osTimeAlgAct t ht x)‖ ^ 2 ^ (k + 1)
            ≤ ‖osEmbed E x‖ ^ ((2 ^ k - 1) * 2) *
                (‖osEmbed E x‖ * ‖osEmbed E (osTimeAlgAct ((2 ^ (k + 1) : ℝ) * t) (by positivity) x)‖) :=
              hsq.trans (mul_le_mul_of_nonneg_left hst (by positivity))
          _ = ‖osEmbed E x‖ ^ (2 ^ (k + 1) - 1) *
                ‖osEmbed E (osTimeAlgAct ((2 ^ (k + 1) : ℝ) * t) (by positivity) x)‖ := by
              rw [← mul_assoc, ← pow_succ]
              congr 2; omega
    by_contra hgt
    push Not at hgt
    set r : ℝ := ‖osEmbed E (osTimeAlgAct t ht x)‖ / ‖osEmbed E x‖
    have hr : 1 < r := (one_lt_div hx_pos).mpr hgt
    obtain ⟨C, N, hC, hpoly⟩ := osInner_osTimeAlgAct_poly_bound E x
    have hnorm_poly (s : ℝ) (hs : 0 ≤ s) :
        ‖osEmbed E (osTimeAlgAct s hs x)‖ ^ 2 ≤ C * (1 + 2 * s) ^ N := by
      rw [osEmbed_norm_sq, osInner_osTimeAlgAct_symm, osTimeAlgAct_add]
      have hre := Complex.re_le_norm (osInner E x (osTimeAlgAct (s + s) (add_nonneg hs hs) x))
      have hbd := hpoly (s + s) (add_nonneg hs hs)
      exact hre.trans (hbd.trans_eq (by ring))
    have hupper (k : ℕ) : r ^ (2 ^ k) ≤ (C + 1) / ‖osEmbed E x‖ * (1 + 2 * t) ^ N * ((2 ^ k : ℕ) : ℝ) ^ N := by
      have hk := hiter k
      have hdiv : r ^ (2 ^ k) ≤ ‖osEmbed E (osTimeAlgAct ((2 ^ k : ℝ) * t) (by positivity) x)‖ / ‖osEmbed E x‖ := by
        rw [div_pow, div_le_div_iff₀ (pow_pos hx_pos _) hx_pos]
        have h1 : ‖osEmbed E x‖ ^ (2 ^ k) = ‖osEmbed E x‖ ^ (2 ^ k - 1) * ‖osEmbed E x‖ := by
          rw [← pow_succ]; congr 1; have := Nat.one_le_two_pow (n := k); omega
        have hm := mul_le_mul_of_nonneg_right hk hx_pos.le
        rw [h1]; linarith
      have hnp := hnorm_poly ((2 ^ k : ℝ) * t) (by positivity)
      have hle1 : ‖osEmbed E (osTimeAlgAct ((2 ^ k : ℝ) * t) (by positivity) x)‖ ≤
          C * (1 + 2 * ((2 ^ k : ℝ) * t)) ^ N + 1 := by
        nlinarith [sq_nonneg (‖osEmbed E (osTimeAlgAct ((2 ^ k : ℝ) * t) (by positivity) x)‖ - 1)]
      have hbase : 1 + 2 * ((2 ^ k : ℝ) * t) ≤ (1 + 2 * t) * ((2 ^ k : ℕ) : ℝ) := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        push_cast; nlinarith
      have hpow_bd : (1 + 2 * ((2 ^ k : ℝ) * t)) ^ N ≤ (1 + 2 * t) ^ N * ((2 ^ k : ℕ) : ℝ) ^ N := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hbase N
      have h1_le : (1 : ℝ) ≤ (1 + 2 * t) ^ N * ((2 ^ k : ℕ) : ℝ) ^ N := by
        have h1 : (1 : ℝ) ≤ (1 + 2 * t) ^ N := one_le_pow₀ (by linarith)
        have h2 : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ N := one_le_pow₀ (by exact_mod_cast Nat.one_le_two_pow (n := k))
        nlinarith
      have hnum : ‖osEmbed E (osTimeAlgAct ((2 ^ k : ℝ) * t) (by positivity) x)‖ ≤
          (C + 1) * ((1 + 2 * t) ^ N * ((2 ^ k : ℕ) : ℝ) ^ N) := by nlinarith
      calc r ^ (2 ^ k) ≤ ‖osEmbed E (osTimeAlgAct ((2 ^ k : ℝ) * t) (by positivity) x)‖ / ‖osEmbed E x‖ := hdiv
        _ ≤ ((C + 1) * ((1 + 2 * t) ^ N * ((2 ^ k : ℕ) : ℝ) ^ N)) / ‖osEmbed E x‖ :=
          div_le_div_of_nonneg_right hnum hx_pos.le
        _ = (C + 1) / ‖osEmbed E x‖ * (1 + 2 * t) ^ N * ((2 ^ k : ℕ) : ℝ) ^ N := by ring
    have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ N / r ^ n) atTop (𝓝 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt N hr
    have hsub : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ) ^ N / r ^ (2 ^ k)) atTop (𝓝 0) :=
      htend.comp (StrictMono.tendsto_atTop fun a b hab => Nat.pow_lt_pow_right (by norm_num) hab)
    let K : ℝ := (C + 1) / ‖osEmbed E x‖ * (1 + 2 * t) ^ N
    have hK_pos : 0 < K := by positivity
    obtain ⟨k₀, hk₀⟩ := (Metric.tendsto_atTop.mp hsub) (1 / (2 * K)) (by positivity)
    have hlt := hk₀ k₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    have hu := hupper k₀
    have hpos_r : 0 < r ^ (2 ^ k₀) := pow_pos (by linarith) _
    have hmul := (div_lt_iff₀ hpos_r).mp hlt
    have hK_cancel : 1 / (2 * K) * (K * ((2 ^ k₀ : ℕ) : ℝ) ^ N) = ((2 ^ k₀ : ℕ) : ℝ) ^ N / 2 := by
      field_simp [hK_pos.ne']
    have hpow_pos : (0 : ℝ) < ((2 ^ k₀ : ℕ) : ℝ) ^ N := pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (by positivity)) N
    have hcontra : ((2 ^ k₀ : ℕ) : ℝ) ^ N < ((2 ^ k₀ : ℕ) : ℝ) ^ N / 2 := by
      calc ((2 ^ k₀ : ℕ) : ℝ) ^ N < 1 / (2 * K) * r ^ (2 ^ k₀) := hmul
        _ ≤ 1 / (2 * K) * (K * ((2 ^ k₀ : ℕ) : ℝ) ^ N) := mul_le_mul_of_nonneg_left hu (by positivity)
        _ = ((2 ^ k₀ : ℕ) : ℝ) ^ N / 2 := hK_cancel
    linarith

/-! ### Section 3: Bounded Contraction Semigroup `osTimeT E` and Properties -/

private def osTimeTQuot (t : ℝ) (ht : 0 ≤ t) : OSGNSQuot E →L[ℂ] OSGNSQuot E :=
  let hker : osNullSpace E ≤ LinearMap.ker ((osQuotMk E).comp (osTimeAlgAct t ht)) := fun x hx => by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, osQuotMk_eq_zero_iff, mem_osNullSpace_iff]
    have hbd := osTimeAlgAct_norm_le E ht x
    have hx0 : ‖osEmbed E x‖ = 0 := by rw [← sq_eq_zero_iff, osEmbed_norm_sq, (mem_osNullSpace_iff E x).mp hx]; simp
    rw [hx0] at hbd
    have h0 : ‖osEmbed E (osTimeAlgAct t ht x)‖ = 0 := le_antisymm hbd (norm_nonneg _)
    have hre : (osInner E (osTimeAlgAct t ht x) (osTimeAlgAct t ht x)).re = 0 := by
      rw [← osEmbed_norm_sq, h0]; simp
    exact Complex.ext hre (osInner_self_im_re E _).1
  let T₀LM : OSGNSQuot E →ₗ[ℂ] OSGNSQuot E :=
    Submodule.liftQ (osNullSpace E) ((osQuotMk E).comp (osTimeAlgAct t ht)) hker
  T₀LM.mkContinuous 1 fun q => by
    obtain ⟨x, rfl⟩ := osQuotMk_surjective E q
    rw [one_mul]
    have h1 := osTimeAlgAct_norm_le E ht x
    change ‖osQuotMk E (osTimeAlgAct t ht x)‖ ≤ ‖osQuotMk E x‖
    simpa only [osEmbed, LinearMap.comp_apply, LinearIsometry.coe_toLinearMap, (osToHilbert E).norm_map] using h1

private lemma osTimeTQuot_norm_le (t : ℝ) (ht : 0 ≤ t) : ‖osTimeTQuot E t ht‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q => ?_
  obtain ⟨x, rfl⟩ := osQuotMk_surjective E q
  rw [one_mul]
  change ‖osQuotMk E (osTimeAlgAct t ht x)‖ ≤ ‖osQuotMk E x‖
  have h1 := osTimeAlgAct_norm_le E ht x
  simpa only [osEmbed, LinearMap.comp_apply, LinearIsometry.coe_toLinearMap, (osToHilbert E).norm_map] using h1

/-- **OS Contraction Semigroup Operator `T_t = e^{-t H}` (`t ≥ 0`):**
Bounded linear contraction on `OSHilbert E` with `‖osTimeT E t ht‖ ≤ 1`. -/
def osTimeT (t : ℝ) (ht : 0 ≤ t) : OSHilbert E →L[ℂ] OSHilbert E :=
  let T₀ := osTimeTQuot E t ht
  let extT : OSHilbert E → OSHilbert E := UniformSpace.Completion.map T₀
  have hcont : Continuous extT := UniformSpace.Completion.continuous_map
  have hcoe (q : OSGNSQuot E) : extT (q : OSHilbert E) = (T₀ q : OSHilbert E) :=
    UniformSpace.Completion.map_coe T₀.uniformContinuous q
  let TLM : OSHilbert E →ₗ[ℂ] OSHilbert E :=
    { toFun := extT
      map_add' := fun u v => UniformSpace.Completion.induction_on₂ u v
        (isClosed_eq (hcont.comp continuous_add) ((hcont.comp continuous_fst).add (hcont.comp continuous_snd)))
        fun x y => by
          change extT ((x : OSHilbert E) + (y : OSHilbert E)) = extT x + extT y
          rw [← UniformSpace.Completion.coe_add, hcoe, hcoe, hcoe, map_add, UniformSpace.Completion.coe_add]
      map_smul' := fun c u => UniformSpace.Completion.induction_on u
        (isClosed_eq (hcont.comp (continuous_const_smul c)) ((continuous_const_smul c).comp hcont))
        fun x => by
          change extT (c • (x : OSHilbert E)) = c • extT x
          rw [← UniformSpace.Completion.coe_smul, hcoe, hcoe, map_smul, UniformSpace.Completion.coe_smul] }
  TLM.mkContinuous 1 fun u => UniformSpace.Completion.induction_on u
    (isClosed_le (continuous_norm.comp hcont) (continuous_const.mul continuous_norm)) fun q => by
      change ‖extT q‖ ≤ 1 * ‖(q : OSHilbert E)‖
      rw [hcoe, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe, one_mul]
      exact (T₀.le_opNorm q).trans (mul_le_of_le_one_left (norm_nonneg q) (osTimeTQuot_norm_le E t ht))

lemma osTimeT_congr {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (h : t₁ = t₂) :
    osTimeT E t₁ ht₁ = osTimeT E t₂ ht₂ := by
  subst h; rfl

lemma osTimeT_embed {t : ℝ} (ht : 0 ≤ t) (x : OSBorchersAlg) :
    osTimeT E t ht (osEmbed E x) = osEmbed E (osTimeAlgAct t ht x) :=
  UniformSpace.Completion.map_coe (osTimeTQuot E t ht).uniformContinuous (osQuotMk E x)

theorem osTimeT_norm_le {t : ℝ} (ht : 0 ≤ t) : ‖osTimeT E t ht‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  exact UniformSpace.Completion.induction_on u
    (isClosed_le (continuous_norm.comp (osTimeT E t ht).continuous) (continuous_const.mul continuous_norm)) fun q => by
      obtain ⟨x, rfl⟩ := osQuotMk_surjective E q
      change ‖osTimeT E t ht (osEmbed E x)‖ ≤ 1 * ‖osEmbed E x‖
      rw [osTimeT_embed, one_mul]; exact osTimeAlgAct_norm_le E ht x

theorem osTimeT_zero (ψ : OSHilbert E) : osTimeT E 0 le_rfl ψ = ψ := by
  refine (denseRange_osEmbed E).induction_on ψ (isClosed_eq (osTimeT E 0 le_rfl).continuous continuous_id) fun x => ?_
  rw [osTimeT_embed]; congr 1
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | single w c =>
    rw [osTimeAlgAct_single]; congr 1
    exact (List.map_congr_left fun f _ => posShiftTime_zero f).trans (List.map_id w)

theorem osTimeT_add {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ψ : OSHilbert E) :
    osTimeT E (t₁ + t₂) (add_nonneg ht₁ ht₂) ψ = osTimeT E t₁ ht₁ (osTimeT E t₂ ht₂ ψ) := by
  refine (denseRange_osEmbed E).induction_on ψ
    (isClosed_eq (osTimeT E (t₁ + t₂) _).continuous ((osTimeT E t₁ ht₁).continuous.comp (osTimeT E t₂ ht₂).continuous))
    fun x => by rw [osTimeT_embed, osTimeT_embed, osTimeT_embed, osTimeAlgAct_add]

theorem osTimeT_selfAdj {t : ℝ} (ht : 0 ≤ t) (φ ψ : OSHilbert E) :
    ⟪osTimeT E t ht φ, ψ⟫_ℂ = ⟪φ, osTimeT E t ht ψ⟫_ℂ := by
  refine (denseRange_osEmbed E).induction_on φ
    (isClosed_eq ((osTimeT E t ht).continuous.inner continuous_const) (continuous_id.inner continuous_const)) fun x => ?_
  refine (denseRange_osEmbed E).induction_on ψ
    (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner (osTimeT E t ht).continuous)) fun y => ?_
  rw [osTimeT_embed, osTimeT_embed, osEmbed_inner, osEmbed_inner, osInner_osTimeAlgAct_symm]

theorem osTimeT_pos {t : ℝ} (ht : 0 ≤ t) (ψ : OSHilbert E) :
    0 ≤ (⟪ψ, osTimeT E t ht ψ⟫_ℂ).re := by
  have ht2 : 0 ≤ t / 2 := by linarith
  have hsplit : osTimeT E t ht ψ = osTimeT E (t / 2) ht2 (osTimeT E (t / 2) ht2 ψ) := by
    rw [osTimeT_congr E ht (add_nonneg ht2 ht2) (by ring)]
    exact osTimeT_add E ht2 ht2 ψ
  rw [hsplit, ← osTimeT_selfAdj E ht2, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
  exact sq_nonneg _

theorem osTimeT_vac {t : ℝ} (ht : 0 ≤ t) : osTimeT E t ht (osVac E) = osVac E := by
  rw [osVac, osTimeT_embed]; simp [osWordSingle, osTimeAlgAct_single]

private lemma osTimeAlgAct_comm_space {t : ℝ} (ht : 0 ≤ t) (a : Fin 3 → ℝ) (x : OSBorchersAlg) :
    osTimeAlgAct t ht (osSpaceAlgAct a x) = osSpaceAlgAct a (osTimeAlgAct t ht x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | single w c =>
    rw [osSpaceAlgAct_single, osTimeAlgAct_single, osTimeAlgAct_single, osSpaceAlgAct_single]
    congr 1; rw [List.map_map, List.map_map]
    exact List.map_congr_left fun f _ => posShiftTime_space_comm t ht a f

theorem osTimeT_comm_spaceU {t : ℝ} (ht : 0 ≤ t) (a : Fin 3 → ℝ) (ψ : OSHilbert E) :
    osTimeT E t ht (osSpaceU E a ψ) = osSpaceU E a (osTimeT E t ht ψ) := by
  refine (denseRange_osEmbed E).induction_on ψ
    (isClosed_eq ((osTimeT E t ht).continuous.comp (osSpaceU E a).continuous)
      ((osSpaceU E a).continuous.comp (osTimeT E t ht).continuous)) fun x => ?_
  rw [osSpaceU_embed, osTimeT_embed, osTimeT_embed, osSpaceU_embed, osTimeAlgAct_comm_space]

/-- Strong right-continuity of `t ↦ osTimeT E t ht ψ` at `0⁺` (and hence strong continuity on `[0, ∞)`). -/
theorem osTimeT_tendsto_zero (ψ : OSHilbert E) :
    Tendsto (fun t : {s : ℝ // 0 ≤ s} => osTimeT E t.1 t.2 ψ) (𝓝 ⟨0, le_rfl⟩) (𝓝 ψ) := by
  have hword_inner (w : OSWord) :
      Tendsto (fun t : {s : ℝ // 0 ≤ s} => ⟪osEmbed E (osWordSingle w), osTimeT E t.1 t.2 (osEmbed E (osWordSingle w))⟫_ℂ)
        (𝓝 ⟨0, le_rfl⟩) (𝓝 ⟪osEmbed E (osWordSingle w), osEmbed E (osWordSingle w)⟫_ℂ) := by
    let n : ℕ := w.length
    let f (t : ℝ) : Fin (n + n) → TestFn4D :=
      Fin.append (fun i => thetaTestFn (w[n - 1 - i.1]'(by omega)).1)
        (fun j => euclidTransTestFn (euclidTimeVec t) (w[j.1]).1)
    have heq (t : {s : ℝ // 0 ≤ s}) :
        ⟪osEmbed E (osWordSingle w), osTimeT E t.1 t.2 (osEmbed E (osWordSingle w))⟫_ℂ =
          E.S (n + n) (prodSchwartz (f t.1)) := by
      rw [osTimeT_embed, osWordSingle, osTimeAlgAct_single, osEmbed_inner, osInner_single_single,
        star_one, one_mul, one_mul]
      unfold evalSchwingerList
      have hlen : (osWordReflect w ++ (w.map (posShiftTime t.1 t.2)).map Subtype.val).length = n + n := by
        simp only [List.length_append, List.length_map, osWordReflect, List.length_reverse, n]
      refine evalSchwingerList_eq_of_len_eq E.S hlen _ (f t.1) fun i => ?_
      by_cases hi : i.1 < n
      · have hlu : i.1 < (osWordReflect w).length := by simp [osWordReflect]; exact hi
        rw [List.getElem_append_left hlu, show i.cast hlen = Fin.castAdd n ⟨i.1, hi⟩ from Fin.ext rfl]
        dsimp only [f]; rw [Fin.append_left]; simp [osWordReflect, n]
      · have hge : (osWordReflect w).length ≤ i.1 := by simp [osWordReflect]; omega
        rw [List.getElem_append_right hge,
          show i.cast hlen = Fin.natAdd n ⟨i.1 - n, by omega⟩ from Fin.ext (by simp; omega)]
        dsimp only [f]; rw [Fin.append_right]
        have hlen_ref : (osWordReflect w).length = n := by simp [osWordReflect, n]
        simp only [List.getElem_map, hlen_ref, posShiftTime]
    have hval0 : ⟪osEmbed E (osWordSingle w), osEmbed E (osWordSingle w)⟫_ℂ = E.S (n + n) (prodSchwartz (f 0)) := by
      rw [← heq ⟨0, le_rfl⟩, osTimeT_zero]
    rw [hval0]; simp_rw [heq]
    have hvec_cont : Continuous euclidTimeVec := continuous_pi fun μ => by
      fin_cases μ; exact continuous_id; all_goals exact continuous_const
    have hcont_f : Continuous fun t : ℝ => E.S (n + n) (prodSchwartz (f t)) :=
      (continuous_temperedDist_prodSchwartz (E.S (n + n))).comp (continuous_pi fun k =>
        Fin.addCases (fun i => by simpa only [f, Fin.append_left] using continuous_const)
          (fun j => by
            simp only [f, Fin.append_right, euclidTransTestFn]
            exact (continuous_poincareTrans_testFn (w[j.1]).1).comp hvec_cont) k)
    exact (hcont_f.comp continuous_subtype_val).tendsto ⟨0, le_rfl⟩
  have hword_tend (w : OSWord) :
      Tendsto (fun t : {s : ℝ // 0 ≤ s} => osTimeT E t.1 t.2 (osEmbed E (osWordSingle w)))
        (𝓝 ⟨0, le_rfl⟩) (𝓝 (osEmbed E (osWordSingle w))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hle_sq (t : {s : ℝ // 0 ≤ s}) :
        ‖osTimeT E t.1 t.2 (osEmbed E (osWordSingle w)) - osEmbed E (osWordSingle w)‖ ^ 2 ≤
          2 * (‖osEmbed E (osWordSingle w)‖ ^ 2 -
            (⟪osEmbed E (osWordSingle w), osTimeT E t.1 t.2 (osEmbed E (osWordSingle w))⟫_ℂ).re) := by
      have h := norm_sub_sq (𝕜 := ℂ) (osTimeT E t.1 t.2 (osEmbed E (osWordSingle w))) (osEmbed E (osWordSingle w))
      have hbd : ‖osTimeT E t.1 t.2 (osEmbed E (osWordSingle w))‖ ≤ ‖osEmbed E (osWordSingle w)‖ := by
        rw [osTimeT_embed]; exact osTimeAlgAct_norm_le E t.2 _
      have hsq_le : ‖osTimeT E t.1 t.2 (osEmbed E (osWordSingle w))‖ ^ 2 ≤ ‖osEmbed E (osWordSingle w)‖ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hbd 2
      rw [RCLike.re_eq_complex_re, ← inner_conj_symm, Complex.conj_re] at h
      linarith
    have hre : Tendsto (fun t : {s : ℝ // 0 ≤ s} =>
        2 * (‖osEmbed E (osWordSingle w)‖ ^ 2 -
          (⟪osEmbed E (osWordSingle w), osTimeT E t.1 t.2 (osEmbed E (osWordSingle w))⟫_ℂ).re))
        (𝓝 ⟨0, le_rfl⟩) (𝓝 0) := by
      have h1 := (Complex.continuous_re.tendsto _).comp (hword_inner w)
      have hself : (⟪osEmbed E (osWordSingle w), osEmbed E (osWordSingle w)⟫_ℂ).re =
          ‖osEmbed E (osWordSingle w)‖ ^ 2 := by
        rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
      rw [hself] at h1
      have h2 := ((tendsto_const_nhds (x := ‖osEmbed E (osWordSingle w)‖ ^ 2)).sub h1).const_mul (2 : ℝ)
      rw [sub_self, mul_zero] at h2
      exact h2
    rw [Metric.tendsto_nhds] at hre ⊢
    intro ε hε
    filter_upwards [hre (ε ^ 2) (sq_pos_of_pos hε)] with t ht
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    rw [Real.dist_eq, sub_zero] at ht
    have hlt := lt_of_le_of_lt (le_abs_self _) ht
    have hsq := (hle_sq t).trans_lt hlt
    nlinarith [norm_nonneg (osTimeT E t.1 t.2 (osEmbed E (osWordSingle w)) - osEmbed E (osWordSingle w))]
  have halg_tend (x : OSBorchersAlg) :
      Tendsto (fun t : {s : ℝ // 0 ≤ s} => osTimeT E t.1 t.2 (osEmbed E x)) (𝓝 ⟨0, le_rfl⟩) (𝓝 (osEmbed E x)) := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ ih₁ ih₂ => simpa only [map_add] using ih₁.add ih₂
    | single w c =>
      rw [show Finsupp.single w c = c • osWordSingle w by simp [osWordSingle]]
      simpa only [map_smul] using (hword_tend w).const_smul c
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨_, hdist, ⟨x, rfl⟩⟩ := Metric.dense_iff.mp (denseRange_osEmbed E) ψ (ε / 3) (by positivity)
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hdist
  filter_upwards [Metric.tendsto_nhds.mp (halg_tend x) (ε / 3) (by positivity)] with t ht
  rw [dist_eq_norm] at ht ⊢
  have h1 := norm_sub_le_norm_sub_add_norm_sub (osTimeT E t.1 t.2 ψ) (osTimeT E t.1 t.2 (osEmbed E x)) ψ
  have h2 := norm_sub_le_norm_sub_add_norm_sub (osTimeT E t.1 t.2 (osEmbed E x)) (osEmbed E x) ψ
  have hbd : ‖osTimeT E t.1 t.2 (ψ - osEmbed E x)‖ ≤ ‖ψ - osEmbed E x‖ :=
    ((osTimeT E t.1 t.2).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (osTimeT_norm_le E t.2))
  rw [← map_sub] at h1
  rw [norm_sub_rev (osEmbed E x) ψ] at h2
  linarith

end OSSemigroup

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
