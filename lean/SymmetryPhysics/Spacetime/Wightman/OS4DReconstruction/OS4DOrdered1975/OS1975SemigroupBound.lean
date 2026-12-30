/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975.OS1975HilbertSpace
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# OS 1975 Time-Shift Algebra Symmetry and Contraction Bound

Establishes the algebraic foundations of the Euclidean time-translation semigroup for an exact 1975
Osterwalder–Schrader system `E : OS1975SchwingerSystem4D` (defined only on `𝒮₀(ℝ^{4n})` with
strictly time-ordered reflection positivity `0 < t₁ < … < t_k`):

1. **Symmetry (`osInner1975_osTimeAlgAct_symm`):** `⟪T_t x, y⟫_OS = ⟪x, T_t y⟫_OS` on
   `OrderedBorchersAlg` from `θ (T_t f) = T_{-t} (θ f)` and translation invariance on `S0Config`.
2. **Polynomial Growth & Iterated Cauchy–Schwarz Contraction (`osTimeAlgAct1975_norm_le`):**
   Combines total-order `(E0')` linear growth (total Schwartz order `≤ s · n`) with
   `seminorm_prodSchwartz_le_sum` and iterated Cauchy–Schwarz to prove
   `‖osEmbed1975 E (osTimeAlgAct1975 t ht x)‖ ≤ ‖osEmbed1975 E x‖`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace BigOperators

noncomputable section

/-! ### Section 1: Ordered Positive-Time Shift Action and Symmetry -/

/-- Positive-time Euclidean shift action on `OrderedBorchersAlg` (`t ≥ 0`). -/
def osTimeAlgAct1975 (t : ℝ) (ht : 0 ≤ t) : OrderedBorchersAlg →ₗ[ℂ] OrderedBorchersAlg :=
  Finsupp.lmapDomain ℂ ℂ (orderedShiftTime t ht)

lemma osTimeAlgAct1975_single (t : ℝ) (ht : 0 ≤ t) (w : OrderedOSWord) (c : ℂ) :
    osTimeAlgAct1975 t ht (Finsupp.single w c) = Finsupp.single (orderedShiftTime t ht w) c :=
  Finsupp.mapDomain_single

lemma osTimeAlgAct1975_congr {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (h : t₁ = t₂) :
    osTimeAlgAct1975 t₁ ht₁ = osTimeAlgAct1975 t₂ ht₂ := by
  subst h; rfl

lemma orderedShiftTime_zero (w : OrderedOSWord) : orderedShiftTime 0 le_rfl w = w :=
  Subtype.ext ((List.map_congr_left fun f _ => posShiftTime_zero f).trans (List.map_id w.1))

lemma orderedShiftTime_add {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (w : OrderedOSWord) :
    orderedShiftTime t₁ ht₁ (orderedShiftTime t₂ ht₂ w) = orderedShiftTime (t₁ + t₂) (add_nonneg ht₁ ht₂) w :=
  Subtype.ext (by
    change (w.1.map (posShiftTime t₂ ht₂)).map (posShiftTime t₁ ht₁) =
      w.1.map (posShiftTime (t₁ + t₂) (add_nonneg ht₁ ht₂))
    rw [List.map_map]; exact List.map_congr_left fun f _ => posShiftTime_add ht₁ ht₂ f)

lemma orderedShiftTime_space_comm (t : ℝ) (ht : 0 ≤ t) (a : Fin 3 → ℝ) (w : OrderedOSWord) :
    orderedShiftTime t ht (orderedShiftSpace a w) = orderedShiftSpace a (orderedShiftTime t ht w) :=
  Subtype.ext (by
    change (w.1.map (posShiftSpace a)).map (posShiftTime t ht) =
      (w.1.map (posShiftTime t ht)).map (posShiftSpace a)
    rw [List.map_map, List.map_map]; exact List.map_congr_left fun f _ => posShiftTime_space_comm t ht a f)

lemma osTimeAlgAct1975_add {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (x : OrderedBorchersAlg) :
    osTimeAlgAct1975 t₁ ht₁ (osTimeAlgAct1975 t₂ ht₂ x) =
      osTimeAlgAct1975 (t₁ + t₂) (add_nonneg ht₁ ht₂) x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | single w c =>
    rw [osTimeAlgAct1975_single, osTimeAlgAct1975_single, osTimeAlgAct1975_single, orderedShiftTime_add]

/-- **Symmetry of Euclidean Time Shifts on `OrderedBorchersAlg`:**
`⟪T_t x, y⟫_OS = ⟪x, T_t y⟫_OS`. -/
lemma osInner1975_osTimeAlgAct_symm (E : OS1975SchwingerSystem4D) {t : ℝ} (ht : 0 ≤ t)
    (x y : OrderedBorchersAlg) :
    osInner1975 E (osTimeAlgAct1975 t ht x) y = osInner1975 E x (osTimeAlgAct1975 t ht y) := by
  induction x using Finsupp.induction_linear with
  | zero => simp [osInner1975_zero_left]
  | add x₁ x₂ ih₁ ih₂ => simp only [map_add, osInner1975_add_left, ih₁, ih₂]
  | single u cu =>
    induction y using Finsupp.induction_linear with
    | zero => simp [osInner1975_zero_right]
    | add y₁ y₂ ih₁ ih₂ => simp only [map_add, osInner1975_add_right, ih₁, ih₂]
    | single v cv =>
      simp only [osTimeAlgAct1975_single, osInner1975_single_single]
      congr 1
      have hlist : (osWordReflect (orderedShiftTime t ht u).1 ++ v.1.map Subtype.val).map
            (euclidTransTestFn (euclidTimeVec t)) =
          osWordReflect u.1 ++ (orderedShiftTime t ht v).1.map Subtype.val := by
        simp only [orderedShiftTime, osWordReflect, List.map_append, List.map_reverse, List.map_map]
        congr 1; congr 1
        refine List.map_congr_left fun f _ => ?_
        change euclidTransTestFn (euclidTimeVec t) (thetaTestFn (euclidTransTestFn (euclidTimeVec t) f.1)) =
          thetaTestFn f.1
        rw [thetaTestFn_euclidTrans, timeReflect4D_euclidTimeVec, euclidTransTestFn_add,
          show euclidTimeVec t + euclidTimeVec (-t) = 0 by ext μ; fin_cases μ <;> simp [euclidTimeVec],
          euclidTransTestFn_zero]
      have hmem' : prodSchwartz (fun k : Fin ((osWordReflect (orderedShiftTime t ht u).1 ++ v.1.map Subtype.val).map
            (euclidTransTestFn (euclidTimeVec t))).length =>
          ((osWordReflect (orderedShiftTime t ht u).1 ++ v.1.map Subtype.val).map
            (euclidTransTestFn (euclidTimeVec t)))[k.1]) ∈ ZeroAtCoincidences _ :=
        prodSchwartz_mem_zeroAtCoincidences_of_len_eq (congr_arg List.length hlist.symm)
          (orderedReflectAppend_mem_zeroAtCoincidences u (orderedShiftTime t ht v))
          (fun i => by
            have hget := congr_arg (fun l : List TestFn4D => l[i.1]?) hlist.symm
            have hlt2 : i.1 < ((osWordReflect (orderedShiftTime t ht u).1 ++ v.1.map Subtype.val).map
                (euclidTransTestFn (euclidTimeVec t))).length := congr_arg List.length hlist.symm ▸ i.2
            simp only [List.getElem?_eq_getElem i.2, List.getElem?_eq_getElem hlt2, Option.some.injEq] at hget
            exact hget)
      have hstep1 : evalOrderedPair E.S (orderedShiftTime t ht u) v =
          evalS0List E.S ((osWordReflect (orderedShiftTime t ht u).1 ++ v.1.map Subtype.val).map
            (euclidTransTestFn (euclidTimeVec t))) hmem' :=
        (E.evalS0List_trans (euclidTimeVec t) _
          (orderedReflectAppend_mem_zeroAtCoincidences (orderedShiftTime t ht u) v) hmem').symm
      rw [hstep1]
      unfold evalS0List evalOrderedPair
      refine evalS0List_eq_of_len_eq E.S (congr_arg List.length hlist) _ _ hmem' _ fun i => ?_
      have hget := congr_arg (fun l : List TestFn4D => l[i.1]?) hlist
      have hlt2 : i.1 < (osWordReflect u.1 ++ (orderedShiftTime t ht v).1.map Subtype.val).length :=
        congr_arg List.length hlist ▸ i.2
      simp only [List.getElem?_eq_getElem i.2, List.getElem?_eq_getElem hlt2, Option.some.injEq] at hget
      exact hget

/-! ### Section 2: Polynomial Growth from Total-Order `(E0')` and Iterated Cauchy–Schwarz Contraction -/

section OS1975SemigroupBound

variable (E : OS1975SchwingerSystem4D)

private lemma osInner1975_osTimeAlgAct_poly_bound (x : OrderedBorchersAlg) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 ≤ t),
      ‖osInner1975 E x (osTimeAlgAct1975 t ht x)‖ ≤ C * (1 + t) ^ N := by
  obtain ⟨C₁, C₂, β, s, hC₁, hC₂, hβ, hE0'⟩ := E.linear_growth
  have hword (u v : OrderedOSWord) : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 ≤ t),
      ‖evalOrderedPair E.S u (orderedShiftTime t ht v)‖ ≤ C * (1 + t) ^ N := by
    let n : ℕ := u.1.length + v.1.length
    by_cases hn0 : n = 0
    · have hu0 : u = orderedNil := Subtype.ext (List.eq_nil_of_length_eq_zero (by omega))
      have hv0 : v = orderedNil := Subtype.ext (List.eq_nil_of_length_eq_zero (by omega))
      subst hu0; subst hv0
      refine ⟨1, 0, zero_le_one, fun t ht => ?_⟩
      have hsh : orderedShiftTime t ht orderedNil = orderedNil := Subtype.ext (by simp [orderedShiftTime, orderedNil])
      rw [hsh, E.evalOrderedPair_nil, norm_one, pow_zero, mul_one]
    · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
      let M : ℕ := s * n
      let idx : Finset (ℕ × ℕ) := Finset.Iic M ×ˢ Finset.Iic M
      let base : Fin n → TestFn4D := fun i =>
        if hi : i.1 < u.1.length then (osWordReflect u.1)[i.1]'(by simp [osWordReflect]; exact hi)
        else (v.1[i.1 - u.1.length]'(by omega)).1
      let B_base (k l : ℕ) (i : Fin n) : ℝ :=
        2 ^ k * (SchwartzMap.seminorm ℂ k l (base i) + SchwartzMap.seminorm ℂ 0 l (base i))
      have hB_nn (k l : ℕ) (i : Fin n) : 0 ≤ B_base k l i := by
        dsimp only [B_base]
        have h1 := apply_nonneg (SchwartzMap.seminorm ℂ k l) (base i)
        have h2 := apply_nonneg (SchwartzMap.seminorm ℂ 0 l) (base i)
        positivity
      let constSum : ℝ := ∑ p ∈ idx, ∑ j₀ : Fin n, ∑ μ : Fin p.2 → Fin n,
        ∏ i : Fin n, B_base (if i = j₀ then p.1 else 0) (Finset.univ.filter (fun r => μ r = i)).card i
      have hconst_nn : 0 ≤ constSum :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.prod_nonneg fun _ _ => hB_nn _ _ _
      refine ⟨C₁ * C₂ ^ n * ((Nat.factorial n : ℝ) ^ β) * constSum, M, by positivity, fun t ht => ?_⟩
      have hlen : (osWordReflect u.1 ++ (orderedShiftTime t ht v).1.map Subtype.val).length = n := by
        simp only [orderedShiftTime, List.length_append, List.length_map, osWordReflect, List.length_reverse, n]
      let f_t : Fin n → TestFn4D := fun i =>
        if hi : i.1 < u.1.length then base i else euclidTransTestFn (euclidTimeVec t) (base i)
      have hslot (i : Fin (osWordReflect u.1 ++ (orderedShiftTime t ht v).1.map Subtype.val).length) :
          (osWordReflect u.1 ++ (orderedShiftTime t ht v).1.map Subtype.val)[i.1] = f_t (i.cast hlen) := by
        by_cases hi : i.1 < u.1.length
        · have hlu : i.1 < (osWordReflect u.1).length := by simp [osWordReflect]; exact hi
          simp only [List.getElem_append_left hlu, f_t, base, Fin.val_cast, dif_pos hi]
        · have hge : (osWordReflect u.1).length ≤ i.1 := by simp [osWordReflect]; omega
          have hi' : ¬ (i.cast hlen).1 < u.1.length := hi
          rw [List.getElem_append_right hge]
          dsimp only [f_t, base]
          rw [dif_neg hi', dif_neg hi']
          have hlen_ref : (osWordReflect u.1).length = u.1.length := by simp [osWordReflect]
          have hidx : i.1 - (osWordReflect u.1).length = i.1 - u.1.length := by omega
          simp only [List.getElem_map, orderedShiftTime, hidx]
          rfl
      have hmem : prodSchwartz f_t ∈ ZeroAtCoincidences n :=
        prodSchwartz_mem_zeroAtCoincidences_of_len_eq hlen
          (orderedReflectAppend_mem_zeroAtCoincidences u (orderedShiftTime t ht v)) hslot
      have heq : evalOrderedPair E.S u (orderedShiftTime t ht v) = E.S n ⟨prodSchwartz f_t, hmem⟩ :=
        evalS0List_eq_of_len_eq E.S hlen _ f_t _ hmem hslot
      rw [heq]
      refine (hE0' n f_t hmem).trans ?_
      have hnorm_a : ‖euclidTimeVec t‖ ≤ t := by
        rw [pi_norm_le_iff_of_nonneg ht]; intro μ; fin_cases μ <;> simp [euclidTimeVec, abs_of_nonneg ht, ht]
      have hfac (k l : ℕ) (i : Fin n) :
          SchwartzMap.seminorm ℂ k l (f_t i) ≤ (1 + t) ^ k * B_base k l i := by
        by_cases hi : i.1 < u.1.length
        · simp only [f_t, dif_pos hi, B_base]
          have h1 : (1 : ℝ) ≤ (1 + t) ^ k * 2 ^ k := by
            have : (1 : ℝ) ≤ (1 + t) ^ k := one_le_pow₀ (by linarith)
            have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
            nlinarith
          nlinarith [apply_nonneg (SchwartzMap.seminorm ℂ k l) (base i),
            apply_nonneg (SchwartzMap.seminorm ℂ 0 l) (base i)]
        · simp only [f_t, dif_neg hi, B_base]
          have htr := seminorm_euclidTransTestFn_le k l (euclidTimeVec t) (base i)
          have ha_pow : (1 + ‖euclidTimeVec t‖) ^ k ≤ (1 + t) ^ k :=
            pow_le_pow_left₀ (by positivity) (by linarith) k
          have hsn_nn : 0 ≤ SchwartzMap.seminorm ℂ k l (base i) + SchwartzMap.seminorm ℂ 0 l (base i) :=
            add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)
          calc SchwartzMap.seminorm ℂ k l (euclidTransTestFn (euclidTimeVec t) (base i))
              ≤ 2 ^ k * (1 + ‖euclidTimeVec t‖) ^ k *
                  (SchwartzMap.seminorm ℂ k l (base i) + SchwartzMap.seminorm ℂ 0 l (base i)) := htr
            _ ≤ 2 ^ k * (1 + t) ^ k *
                  (SchwartzMap.seminorm ℂ k l (base i) + SchwartzMap.seminorm ℂ 0 l (base i)) := by gcongr
            _ = (1 + t) ^ k * (2 ^ k *
                  (SchwartzMap.seminorm ℂ k l (base i) + SchwartzMap.seminorm ℂ 0 l (base i))) := by ring
      have hsum_le : (∑ p ∈ idx, SchwartzMap.seminorm ℂ p.1 p.2 (prodSchwartz f_t)) ≤
          constSum * (1 + t) ^ M := by
        dsimp only [constSum]
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun p hp => ?_
        have hp1 : p.1 ≤ M := Finset.mem_Iic.mp (Finset.mem_product.mp hp).1
        have hpow_le : (1 + t) ^ p.1 ≤ (1 + t) ^ M := pow_le_pow_right₀ (by linarith) hp1
        refine (seminorm_prodSchwartz_le_sum hn_pos p.1 p.2 f_t).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun j₀ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun μ _ => ?_
        have hprod_le : (∏ i : Fin n, SchwartzMap.seminorm ℂ (if i = j₀ then p.1 else 0)
              (Finset.univ.filter (fun r => μ r = i)).card (f_t i)) ≤
            ∏ i : Fin n, ((1 + t) ^ (if i = j₀ then p.1 else 0) *
              B_base (if i = j₀ then p.1 else 0) (Finset.univ.filter (fun r => μ r = i)).card i) :=
          Finset.prod_le_prod (fun _ _ => apply_nonneg _ _) fun i _ => hfac _ _ i
        refine hprod_le.trans ?_
        rw [Finset.prod_mul_distrib]
        have hpow_prod : (∏ i : Fin n, (1 + t) ^ (if i = j₀ then p.1 else 0)) = (1 + t) ^ p.1 := by
          rw [Finset.prod_eq_single j₀ (fun i _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ j₀) h)]
          simp
        rw [hpow_prod, mul_comm]
        exact mul_le_mul_of_nonneg_left hpow_le (Finset.prod_nonneg fun _ _ => hB_nn _ _ _)
      calc C₁ * C₂ ^ n * (n.factorial : ℝ) ^ β * ∑ p ∈ idx, SchwartzMap.seminorm ℂ p.1 p.2 (prodSchwartz f_t)
          ≤ C₁ * C₂ ^ n * (n.factorial : ℝ) ^ β * (constSum * (1 + t) ^ M) :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = C₁ * C₂ ^ n * (n.factorial : ℝ) ^ β * constSum * (1 + t) ^ M := by ring
  choose Cw Nw hCw hbd using hword
  let Nmax : ℕ := x.support.sup fun u => x.support.sup fun v => Nw u v
  let Ctot : ℝ := ∑ u ∈ x.support, ∑ v ∈ x.support, ‖x u‖ * ‖x v‖ * Cw u v
  refine ⟨Ctot, Nmax, Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => by
    have := hCw u v; positivity, fun t ht => ?_⟩
  have hsum_eq : osInner1975 E x (osTimeAlgAct1975 t ht x) =
      ∑ u ∈ x.support, ∑ v ∈ x.support,
        star (x u) * x v * evalOrderedPair E.S u (orderedShiftTime t ht v) := by
    have hx : x = ∑ u ∈ x.support, Finsupp.single u (x u) := (Finsupp.sum_single x).symm
    conv_lhs => rw [hx, map_sum]
    have hL (s : Finset OrderedOSWord) (y : OrderedBorchersAlg) :
        osInner1975 E (∑ u ∈ s, Finsupp.single u (x u)) y =
          ∑ u ∈ s, osInner1975 E (Finsupp.single u (x u)) y := by
      classical
      induction s using Finset.induction_on with
      | empty => simp [osInner1975_zero_left]
      | insert a s ha ih => rw [Finset.sum_insert ha, osInner1975_add_left, ih, Finset.sum_insert ha]
    have hR (s : Finset OrderedOSWord) (a : OrderedBorchersAlg) :
        osInner1975 E a (∑ v ∈ s, osTimeAlgAct1975 t ht (Finsupp.single v (x v))) =
          ∑ v ∈ s, osInner1975 E a (osTimeAlgAct1975 t ht (Finsupp.single v (x v))) := by
      classical
      induction s using Finset.induction_on with
      | empty => simp [osInner1975_zero_right]
      | insert a' s ha ih => rw [Finset.sum_insert ha, osInner1975_add_right, ih, Finset.sum_insert ha]
    rw [hL]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [hR]
    exact Finset.sum_congr rfl fun v _ => by rw [osTimeAlgAct1975_single, osInner1975_single_single]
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
  calc ‖x u‖ * ‖x v‖ * ‖evalOrderedPair E.S u (orderedShiftTime t ht v)‖
      ≤ ‖x u‖ * ‖x v‖ * (Cw u v * (1 + t) ^ Nw u v) := by gcongr; exact hbd u v t ht
    _ ≤ ‖x u‖ * ‖x v‖ * (Cw u v * (1 + t) ^ Nmax) := by gcongr
    _ = ‖x u‖ * ‖x v‖ * Cw u v * (1 + t) ^ Nmax := by ring

/-- **Unconditional OS 1975 Semigroup Contraction Bound on `OrderedBorchersAlg`:**
`‖osEmbed1975 E (osTimeAlgAct1975 t ht x)‖ ≤ ‖osEmbed1975 E x‖` for every `x` and `t ≥ 0`. -/
theorem osTimeAlgAct1975_norm_le {t : ℝ} (ht : 0 ≤ t) (x : OrderedBorchersAlg) :
    ‖osEmbed1975 E (osTimeAlgAct1975 t ht x)‖ ≤ ‖osEmbed1975 E x‖ := by
  have hstep : ∀ (s : ℝ) (hs : 0 ≤ s),
      ‖osEmbed1975 E (osTimeAlgAct1975 s hs x)‖ ^ 2 ≤
        ‖osEmbed1975 E x‖ * ‖osEmbed1975 E (osTimeAlgAct1975 (2 * s) (by positivity) x)‖ := fun s hs => by
    have hsq : ‖osEmbed1975 E (osTimeAlgAct1975 s hs x)‖ ^ 2 =
        (osInner1975 E x (osTimeAlgAct1975 (2 * s) (by positivity) x)).re := by
      rw [osEmbed1975_norm_sq, osInner1975_osTimeAlgAct_symm, osTimeAlgAct1975_add,
        osTimeAlgAct1975_congr (add_nonneg hs hs) (by positivity : 0 ≤ 2 * s) (by ring)]
    rw [hsq]
    have hcs := osInner1975_cauchy_schwarz E x (osTimeAlgAct1975 (2 * s) (by positivity) x)
    rw [← osEmbed1975_norm_sq E x, ← osEmbed1975_norm_sq E (osTimeAlgAct1975 (2 * s) (by positivity) x)] at hcs
    have hre : (osInner1975 E x (osTimeAlgAct1975 (2 * s) (by positivity) x)).re ≤
        ‖osInner1975 E x (osTimeAlgAct1975 (2 * s) (by positivity) x)‖ := Complex.re_le_norm _
    have hnorm_le : ‖osInner1975 E x (osTimeAlgAct1975 (2 * s) (by positivity) x)‖ ≤
        ‖osEmbed1975 E x‖ * ‖osEmbed1975 E (osTimeAlgAct1975 (2 * s) (by positivity) x)‖ := by
      rw [← mul_pow] at hcs
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hcs
    exact hre.trans hnorm_le
  by_cases hx0 : ‖osEmbed1975 E x‖ = 0
  · have h0 := hstep t ht; rw [hx0, zero_mul] at h0
    have hzero : ‖osEmbed1975 E (osTimeAlgAct1975 t ht x)‖ = 0 := by
      nlinarith [norm_nonneg (osEmbed1975 E (osTimeAlgAct1975 t ht x))]
    rw [hzero, hx0]
  · have hx_pos : 0 < ‖osEmbed1975 E x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx0)
    have hiter : ∀ k : ℕ, ‖osEmbed1975 E (osTimeAlgAct1975 t ht x)‖ ^ (2 ^ k) ≤
        ‖osEmbed1975 E x‖ ^ (2 ^ k - 1) *
          ‖osEmbed1975 E (osTimeAlgAct1975 ((2 ^ k : ℝ) * t) (by positivity) x)‖ := by
      intro k; induction k with
      | zero =>
        rw [pow_zero, pow_one, Nat.sub_self, pow_zero, one_mul,
          osTimeAlgAct1975_congr (by positivity : 0 ≤ (2 ^ 0 : ℝ) * t) ht (by norm_num)]
      | succ k ih =>
        have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        have hsq := pow_le_pow_left₀ (by positivity) ih 2
        rw [← pow_mul, mul_pow, ← pow_mul, show 2 ^ k * 2 = 2 ^ (k + 1) by ring] at hsq
        have hst := hstep ((2 ^ k : ℝ) * t) (by positivity)
        rw [osTimeAlgAct1975_congr (by positivity : 0 ≤ 2 * ((2 ^ k : ℝ) * t))
          (by positivity : 0 ≤ (2 ^ (k + 1) : ℝ) * t) (by ring)] at hst
        calc ‖osEmbed1975 E (osTimeAlgAct1975 t ht x)‖ ^ 2 ^ (k + 1)
            ≤ ‖osEmbed1975 E x‖ ^ ((2 ^ k - 1) * 2) *
                (‖osEmbed1975 E x‖ * ‖osEmbed1975 E (osTimeAlgAct1975 ((2 ^ (k + 1) : ℝ) * t) (by positivity) x)‖) :=
              hsq.trans (mul_le_mul_of_nonneg_left hst (by positivity))
          _ = ‖osEmbed1975 E x‖ ^ (2 ^ (k + 1) - 1) *
                ‖osEmbed1975 E (osTimeAlgAct1975 ((2 ^ (k + 1) : ℝ) * t) (by positivity) x)‖ := by
              rw [← mul_assoc, ← pow_succ]; congr 2; omega
    by_contra hgt; push Not at hgt
    set r : ℝ := ‖osEmbed1975 E (osTimeAlgAct1975 t ht x)‖ / ‖osEmbed1975 E x‖
    have hr : 1 < r := (one_lt_div hx_pos).mpr hgt
    obtain ⟨C, N, hC, hpoly⟩ := osInner1975_osTimeAlgAct_poly_bound E x
    have hnorm_poly (s : ℝ) (hs : 0 ≤ s) :
        ‖osEmbed1975 E (osTimeAlgAct1975 s hs x)‖ ^ 2 ≤ C * (1 + 2 * s) ^ N := by
      rw [osEmbed1975_norm_sq, osInner1975_osTimeAlgAct_symm, osTimeAlgAct1975_add]
      have hre := Complex.re_le_norm (osInner1975 E x (osTimeAlgAct1975 (s + s) (add_nonneg hs hs) x))
      exact hre.trans ((hpoly (s + s) (add_nonneg hs hs)).trans_eq (by ring))
    have hupper (k : ℕ) : r ^ (2 ^ k) ≤ (C + 1) / ‖osEmbed1975 E x‖ * (1 + 2 * t) ^ N * ((2 ^ k : ℕ) : ℝ) ^ N := by
      have hk := hiter k
      have hdiv : r ^ (2 ^ k) ≤ ‖osEmbed1975 E (osTimeAlgAct1975 ((2 ^ k : ℝ) * t) (by positivity) x)‖ / ‖osEmbed1975 E x‖ := by
        rw [div_pow, div_le_div_iff₀ (pow_pos hx_pos _) hx_pos]
        have h1 : ‖osEmbed1975 E x‖ ^ (2 ^ k) = ‖osEmbed1975 E x‖ ^ (2 ^ k - 1) * ‖osEmbed1975 E x‖ := by
          rw [← pow_succ]; congr 1; have := Nat.one_le_two_pow (n := k); omega
        have hm := mul_le_mul_of_nonneg_right hk hx_pos.le
        rw [h1]; linarith
      have hnp := hnorm_poly ((2 ^ k : ℝ) * t) (by positivity)
      have hle1 : ‖osEmbed1975 E (osTimeAlgAct1975 ((2 ^ k : ℝ) * t) (by positivity) x)‖ ≤
          C * (1 + 2 * ((2 ^ k : ℝ) * t)) ^ N + 1 := by
        nlinarith [sq_nonneg (‖osEmbed1975 E (osTimeAlgAct1975 ((2 ^ k : ℝ) * t) (by positivity) x)‖ - 1)]
      have hbase : 1 + 2 * ((2 ^ k : ℝ) * t) ≤ (1 + 2 * t) * ((2 ^ k : ℕ) : ℝ) := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        push_cast; nlinarith
      have hpow_bd : (1 + 2 * ((2 ^ k : ℝ) * t)) ^ N ≤ (1 + 2 * t) ^ N * ((2 ^ k : ℕ) : ℝ) ^ N := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hbase N
      have h1_le : (1 : ℝ) ≤ (1 + 2 * t) ^ N * ((2 ^ k : ℕ) : ℝ) ^ N := by
        have h1 : (1 : ℝ) ≤ (1 + 2 * t) ^ N := one_le_pow₀ (by linarith)
        have h2 : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) ^ N := one_le_pow₀ (by exact_mod_cast Nat.one_le_two_pow (n := k))
        nlinarith
      have hnum : ‖osEmbed1975 E (osTimeAlgAct1975 ((2 ^ k : ℝ) * t) (by positivity) x)‖ ≤
          (C + 1) * ((1 + 2 * t) ^ N * ((2 ^ k : ℕ) : ℝ) ^ N) := by nlinarith
      calc r ^ (2 ^ k) ≤ ‖osEmbed1975 E (osTimeAlgAct1975 ((2 ^ k : ℝ) * t) (by positivity) x)‖ / ‖osEmbed1975 E x‖ := hdiv
        _ ≤ ((C + 1) * ((1 + 2 * t) ^ N * ((2 ^ k : ℕ) : ℝ) ^ N)) / ‖osEmbed1975 E x‖ :=
          div_le_div_of_nonneg_right hnum hx_pos.le
        _ = (C + 1) / ‖osEmbed1975 E x‖ * (1 + 2 * t) ^ N * ((2 ^ k : ℕ) : ℝ) ^ N := by ring
    have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ N / r ^ n) atTop (𝓝 0) :=
      tendsto_pow_const_div_const_pow_of_one_lt N hr
    have hsub : Tendsto (fun k : ℕ => ((2 ^ k : ℕ) : ℝ) ^ N / r ^ (2 ^ k)) atTop (𝓝 0) :=
      htend.comp (StrictMono.tendsto_atTop fun a b hab => Nat.pow_lt_pow_right (by norm_num) hab)
    let K : ℝ := (C + 1) / ‖osEmbed1975 E x‖ * (1 + 2 * t) ^ N
    have hK_pos : 0 < K := by positivity
    obtain ⟨k₀, hk₀⟩ := (Metric.tendsto_atTop.mp hsub) (1 / (2 * K)) (by positivity)
    have hlt := hk₀ k₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    have hu := hupper k₀
    have hpos_r : 0 < r ^ (2 ^ k₀) := pow_pos (by linarith) _
    have hmul := (div_lt_iff₀ hpos_r).mp hlt
    have hK_cancel : 1 / (2 * K) * (K * ((2 ^ k₀ : ℕ) : ℝ) ^ N) = ((2 ^ k₀ : ℕ) : ℝ) ^ N / 2 := by
      field_simp [hK_pos.ne']
    have hpow_pos : (0 : ℝ) < ((2 ^ k₀ : ℕ) : ℝ) ^ N :=
      pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (by positivity)) N
    have hcontra : ((2 ^ k₀ : ℕ) : ℝ) ^ N < ((2 ^ k₀ : ℕ) : ℝ) ^ N / 2 := by
      calc ((2 ^ k₀ : ℕ) : ℝ) ^ N < 1 / (2 * K) * r ^ (2 ^ k₀) := hmul
        _ ≤ 1 / (2 * K) * (K * ((2 ^ k₀ : ℕ) : ℝ) ^ N) := mul_le_mul_of_nonneg_left hu (by positivity)
        _ = ((2 ^ k₀ : ℕ) : ℝ) ^ N / 2 := hK_cancel
    linarith

end OS1975SemigroupBound

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
