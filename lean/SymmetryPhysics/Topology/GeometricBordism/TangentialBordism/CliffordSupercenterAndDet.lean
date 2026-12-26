/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Determinant
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.CliffordSpinorAlgebra

/-!
# Supercenter and Top-Degree Determinant Lemmas for Real Clifford Algebras

Building on `CliffordSpinorAlgebra`, this module proves the graded basis multiplication identities,
the supercenter theorem, and the top-degree volume-element determinant formula for `RealClifford b k`:

1. `involute_cliffBasis`: `involute (e_S) = (-1)^|S| • e_S`.
2. `cliffBasis_mul_ι_single`: right multiplication of `e_S` by a generator `ι(e_i)`.
3. `eq_algebraMap_of_supercomm`: if `involute x * ι(v) = ι(v) * x` for all `v : Fin k → ℝ`, then
   `x = algebraMap ℝ _ c` for some `c : ℝ`.
4. `cliffBasis_mul_top`: commutation of `e_S` with the top volume element `ω = e_{univ}`.
5. `cliffordTopForm_det`: the `e_{univ}`-coefficient of `∏_{j=0}^{k-1} ι(T e_j)` equals `T.det`.
-/

noncomputable section

open Matrix Set CliffordAlgebra

namespace SymmetryPhysics.Topology.GeometricBordism.Tangential

/-! ### 1. Graded Basis Multiplication and Supercenter -/

lemma involute_cliffBasis (b : Bool) {k : ℕ} (S : Finset (Fin k)) :
    involute (cliffBasis b S) = ((-1 : ℝ) ^ S.card) • cliffBasis b S := by
  have haux : ∀ (l : List (Fin k)), l.Nodup →
      involute (l.foldr (fun i acc =>
        if i ∈ S then ι (euclidQuadForm (pinSign b) k) (Pi.single i 1) * acc else acc) 1) =
      ((-1 : ℝ) ^ (S ∩ l.toFinset).card) • l.foldr (fun i acc =>
        if i ∈ S then ι (euclidQuadForm (pinSign b) k) (Pi.single i 1) * acc else acc) 1 := by
    intro l hl; induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hl; simp only [List.foldr_cons, List.toFinset_cons]
      by_cases ha : a ∈ S
      · rw [if_pos ha, map_mul, CliffordAlgebra.involute_ι, ih hl.2, Finset.inter_insert_of_mem ha,
          Finset.card_insert_of_notMem (fun h => hl.1 (List.mem_toFinset.mp (Finset.mem_inter.mp h).2)),
          pow_succ, neg_mul, mul_smul_comm, ← neg_smul, mul_neg_one]
      · rw [if_neg ha, ih hl.2, Finset.inter_insert_of_notMem ha]
  have hfin : (List.finRange k).toFinset = Finset.univ := by ext j; simp
  simpa [cliffBasis, hfin] using haux (List.finRange k) (List.nodup_finRange k)

lemma cliffBasis_mul_ι_single (b : Bool) {k : ℕ} (S : Finset (Fin k)) (i : Fin k) :
    cliffBasis b S * ι (euclidQuadForm (pinSign b) k) (Pi.single i 1) =
      ((-1 : ℝ) ^ (S.filter (i < ·)).card * if i ∈ S then pinSign b else 1) •
        cliffBasis b (if i ∈ S then S.erase i else insert i S) := by
  have hcomm : ∀ (l : List (Fin k)), l.Nodup →
      l.foldr (fun j acc => if j ∈ S then ι (euclidQuadForm (pinSign b) k) (Pi.single j 1) * acc else acc) 1 *
        ι (euclidQuadForm (pinSign b) k) (Pi.single i 1) =
      ((-1 : ℝ) ^ ((S ∩ l.toFinset).erase i).card) •
        (ι (euclidQuadForm (pinSign b) k) (Pi.single i 1) *
          l.foldr (fun j acc => if j ∈ S then ι (euclidQuadForm (pinSign b) k) (Pi.single j 1) * acc else acc) 1) := by
    intro l hl; induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hl; simp only [List.foldr_cons, List.toFinset_cons]
      by_cases ha : a ∈ S
      · rw [if_pos ha, mul_assoc, ih hl.2, mul_smul_comm, Finset.inter_insert_of_mem ha]
        by_cases hia : a = i
        · subst hia
          have hnot : a ∉ S ∩ t.toFinset := fun h => hl.1 (List.mem_toFinset.mp (Finset.mem_inter.mp h).2)
          rw [Finset.erase_insert hnot, Finset.erase_eq_of_notMem hnot, ← mul_assoc]
        · have hswap := ι_single_mul_ι_single b a i; rw [if_neg hia] at hswap
          have hnot : a ∉ (S ∩ t.toFinset).erase i := fun h =>
            hl.1 (List.mem_toFinset.mp (Finset.mem_inter.mp (Finset.mem_of_mem_erase h)).2)
          rw [Finset.erase_insert_of_ne hia, Finset.card_insert_of_notMem hnot,
            pow_succ, ← mul_assoc, hswap, neg_mul, mul_assoc, smul_neg, ← neg_smul, mul_neg_one]
      · rw [if_neg ha, ih hl.2, Finset.inter_insert_of_notMem ha]
  have hfin : (List.finRange k).toFinset = Finset.univ := by ext j; simp
  have hcommS := hcomm (List.finRange k) (List.nodup_finRange k)
  simp only [hfin, Finset.inter_univ] at hcommS
  have hcb : cliffBasis b S * ι (euclidQuadForm (pinSign b) k) (Pi.single i 1) =
      ((-1 : ℝ) ^ (S.erase i).card) •
        (ι (euclidQuadForm (pinSign b) k) (Pi.single i 1) * cliffBasis b S) := hcommS
  rw [hcb, ι_single_mul_cliffBasis, smul_smul]; congr 1
  have hsplit := card_split_lt_gt S i
  have herase : (S.erase i).card = (S.filter (· < i)).card + (S.filter (i < ·)).card := by
    by_cases hi : i ∈ S
    · rw [Finset.card_erase_of_mem hi]; rw [if_pos hi] at hsplit; omega
    · rw [Finset.erase_eq_of_notMem hi]; rw [if_neg hi] at hsplit; omega
  have hpow : (-1 : ℝ) ^ (S.erase i).card * flipSign S i = (-1 : ℝ) ^ (S.filter (i < ·)).card := by
    rw [herase, pow_add]; simp only [flipSign]
    calc ((-1 : ℝ) ^ (S.filter (· < i)).card * (-1) ^ (S.filter (i < ·)).card) * (-1) ^ (S.filter (· < i)).card
        = ((-1 : ℝ) ^ (S.filter (· < i)).card * (-1) ^ (S.filter (· < i)).card) * (-1) ^ (S.filter (i < ·)).card := by ring
      _ = (-1) ^ (S.filter (i < ·)).card := by rw [← mul_pow]; simp
  calc (-1 : ℝ) ^ (S.erase i).card * (flipSign S i * if i ∈ S then pinSign b else 1)
      = ((-1 : ℝ) ^ (S.erase i).card * flipSign S i) * if i ∈ S then pinSign b else 1 := by ring
    _ = (-1 : ℝ) ^ (S.filter (i < ·)).card * if i ∈ S then pinSign b else 1 := by rw [hpow]

/-- Supercenter lemma: any `x ∈ Cl(ℝ^k, ±)` with `involute x * ι(v) = ι(v) * x` for all `v` is a scalar. -/
lemma eq_algebraMap_of_supercomm {b : Bool} {k : ℕ} {x : RealClifford b k}
    (hx : ∀ v : Fin k → ℝ, involute x * ι (euclidQuadForm (pinSign b) k) v =
      ι (euclidQuadForm (pinSign b) k) v * x) :
    ∃ c : ℝ, x = algebraMap ℝ (RealClifford b k) c := by
  let u := cliffordEquivSpinor b k x
  have hx_eq : x = ∑ S : Finset (Fin k), u S • cliffBasis b S :=
    ((cliffordEquivSpinor b k).symm_apply_apply x).symm
  have hzero : ∀ S : Finset (Fin k), S ≠ ∅ → u S = 0 := fun S hSne => by
    obtain ⟨i, hiS⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
    have hcoef := congrArg (fun z => cliffordEquivSpinor b k z (S.erase i)) (hx (Pi.single i 1))
    rw [hx_eq] at hcoef
    have hneq : ∀ T : Finset (Fin k), T ≠ S → (if i ∈ T then T.erase i else insert i T) ≠ S.erase i :=
      fun T hTS heq => by
        split_ifs at heq with hiT
        · exact hTS (by rw [← Finset.insert_erase hiT, heq, Finset.insert_erase hiS])
        · exact (Finset.notMem_erase i S) (heq ▸ Finset.mem_insert_self i T)
    have hlhs : cliffordEquivSpinor b k (involute (∑ T : Finset (Fin k), u T • cliffBasis b T) *
          ι (euclidQuadForm (pinSign b) k) (Pi.single i 1)) (S.erase i) =
        -(u S * (flipSign S i * pinSign b)) := by
      simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc, involute_cliffBasis,
        cliffBasis_mul_ι_single, smul_smul, cliffordEquivSpinor, LinearEquiv.coe_ofLinearMap,
        cliffordToSpinor_cliffBasis, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single S]
      · rw [if_pos hiS, if_pos hiS, PiLp.single_apply, if_pos rfl, mul_one]
        have hsplit := card_split_lt_gt S i; rw [if_pos hiS] at hsplit
        have hpar : (-1 : ℝ) ^ S.card * (-1 : ℝ) ^ (S.filter (i < ·)).card = -flipSign S i := by
          rw [hsplit, pow_succ, pow_add]; simp only [flipSign]
          calc ((-1 : ℝ) ^ (S.filter (· < i)).card * (-1) ^ (S.filter (i < ·)).card * -1) *
                (-1) ^ (S.filter (i < ·)).card
              = -((-1 : ℝ) ^ (S.filter (· < i)).card *
                ((-1) ^ (S.filter (i < ·)).card * (-1) ^ (S.filter (i < ·)).card)) := by ring
            _ = -(-1) ^ (S.filter (· < i)).card := by rw [← mul_pow]; simp
        calc u S * (-1) ^ S.card * ((-1) ^ (S.filter (i < ·)).card * pinSign b)
            = u S * (((-1) ^ S.card * (-1) ^ (S.filter (i < ·)).card) * pinSign b) := by ring
          _ = -(u S * (flipSign S i * pinSign b)) := by rw [hpar]; ring
      · intro T _ hTS; rw [PiLp.single_apply, if_neg (hneq T hTS).symm, mul_zero]
      · intro h; exact absurd (Finset.mem_univ S) h
    have hrhs : cliffordEquivSpinor b k (ι (euclidQuadForm (pinSign b) k) (Pi.single i 1) *
          ∑ T : Finset (Fin k), u T • cliffBasis b T) (S.erase i) =
        u S * (flipSign S i * pinSign b) := by
      simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, ι_single_mul_cliffBasis,
        smul_smul, cliffordEquivSpinor, LinearEquiv.coe_ofLinearMap,
        cliffordToSpinor_cliffBasis, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single S]
      · rw [if_pos hiS, if_pos hiS, PiLp.single_apply, if_pos rfl, mul_one]
      · intro T _ hTS; rw [PiLp.single_apply, if_neg (hneq T hTS).symm, mul_zero]
      · intro h; exact absurd (Finset.mem_univ S) h
    rw [hlhs, hrhs] at hcoef
    have hfs : flipSign S i ≠ 0 := by simp [flipSign]
    exact mul_right_cancel₀ (mul_ne_zero hfs (pinSign_ne_zero b)) (by linarith)
  refine ⟨u ∅, ?_⟩
  rw [hx_eq, Finset.sum_eq_single (∅ : Finset (Fin k))]
  · simp [cliffBasis, Algebra.algebraMap_eq_smul_one]
  · intro S _ hS; simp [hzero S hS]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### 2. Volume-Element Commutation and Top-Degree Determinant Lemma -/

/-- Commutation of `e_S` with the top volume element `ω = e_{univ}`:
`e_S * ω = ((-1)^(k - 1))^|S| • (ω * e_S)`. -/
lemma cliffBasis_mul_top (b : Bool) {k : ℕ} (S : Finset (Fin k)) :
    cliffBasis b S * cliffBasis b Finset.univ =
      ((-1 : ℝ) ^ ((k - 1) * S.card)) • (cliffBasis b Finset.univ * cliffBasis b S) := by
  have hι_ω : ∀ i : Fin k, ι (euclidQuadForm (pinSign b) k) (Pi.single i 1) * cliffBasis b Finset.univ =
      ((-1 : ℝ) ^ (k - 1)) • (cliffBasis b Finset.univ * ι (euclidQuadForm (pinSign b) k) (Pi.single i 1)) := fun i => by
    rw [ι_single_mul_cliffBasis, cliffBasis_mul_ι_single, smul_smul]; congr 1
    have hsplit := card_split_lt_gt (Finset.univ : Finset (Fin k)) i
    simp only [Finset.card_univ, Fintype.card_fin, Finset.mem_univ, ↓reduceIte] at hsplit ⊢
    have hlt_gt : (Finset.univ.filter (· < i)).card + (Finset.univ.filter (i < ·)).card = k - 1 := by omega
    simp only [flipSign]
    calc (-1 : ℝ) ^ (Finset.univ.filter (· < i)).card * pinSign b
        = ((-1 : ℝ) ^ (k - 1) * (-1) ^ (Finset.univ.filter (i < ·)).card) * pinSign b := by
          rw [← hlt_gt, pow_add]; congr 1
          calc (-1 : ℝ) ^ (Finset.univ.filter (· < i)).card
              = (-1) ^ (Finset.univ.filter (· < i)).card *
                  ((-1) ^ (Finset.univ.filter (i < ·)).card * (-1) ^ (Finset.univ.filter (i < ·)).card) := by
                rw [← mul_pow]; simp
            _ = _ := by ring
      _ = (-1) ^ (k - 1) * ((-1) ^ (Finset.univ.filter (i < ·)).card * pinSign b) := by ring
  have haux : ∀ (l : List (Fin k)), l.Nodup →
      l.foldr (fun i acc => if i ∈ S then ι (euclidQuadForm (pinSign b) k) (Pi.single i 1) * acc else acc) 1 *
        cliffBasis b Finset.univ =
      ((-1 : ℝ) ^ ((k - 1) * (S ∩ l.toFinset).card)) •
        (cliffBasis b Finset.univ *
          l.foldr (fun i acc => if i ∈ S then ι (euclidQuadForm (pinSign b) k) (Pi.single i 1) * acc else acc) 1) := by
    intro l hl; induction l with
    | nil => simp
    | cons a t ih =>
      rw [List.nodup_cons] at hl; simp only [List.foldr_cons, List.toFinset_cons]
      by_cases ha : a ∈ S
      · rw [if_pos ha, mul_assoc, ih hl.2, mul_smul_comm, ← mul_assoc _ (cliffBasis b Finset.univ),
          hι_ω, smul_mul_assoc, smul_smul, Finset.inter_insert_of_mem ha,
          Finset.card_insert_of_notMem (fun h => hl.1 (List.mem_toFinset.mp (Finset.mem_inter.mp h).2)),
          mul_add, mul_one, pow_add, mul_comm, mul_assoc]
      · rw [if_neg ha, ih hl.2, Finset.inter_insert_of_notMem ha]
  have hfin : (List.finRange k).toFinset = Finset.univ := by ext j; simp
  simpa [cliffBasis, hfin] using haux (List.finRange k) (List.nodup_finRange k)

private lemma exists_dup_split {α : Type*} : ∀ {l : List α}, ¬ l.Nodup →
    ∃ v l₁ l₂ l₃, l = l₁ ++ v :: l₂ ++ v :: l₃
  | [], h => absurd List.nodup_nil h
  | a :: t, h => by
    rw [List.nodup_cons] at h
    by_cases ha : a ∈ t
    · obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem ha; exact ⟨a, [], l₂, l₃, rfl⟩
    · obtain ⟨v, l₁, l₂, l₃, rfl⟩ := exists_dup_split fun hnd => h ⟨ha, hnd⟩
      exact ⟨v, a :: l₁, l₂, l₃, rfl⟩

/-- The `e_{univ}`-coefficient of `∏_{j=0}^{k-1} ι(T e_j)` equals `T.det`. -/
lemma cliffordTopForm_det (b : Bool) {k : ℕ} (T : Matrix (Fin k) (Fin k) ℝ) :
    cliffordEquivSpinor b k
      ((List.finRange k).foldr
        (fun j acc => ι (euclidQuadForm (pinSign b) k) (fun i => T i j) * acc) 1)
      Finset.univ = T.det := by
  have hrest : ∀ (l : List (Fin k)) (f g : Fin k → Fin k → ℝ), (∀ j ∈ l, g j = f j) →
      l.foldr (fun j acc => ι (euclidQuadForm (pinSign b) k) (g j) * acc) 1 =
      l.foldr (fun j acc => ι (euclidQuadForm (pinSign b) k) (f j) * acc) 1 := by
    intro l f g hg; induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.foldr_cons, hg a List.mem_cons_self,
        ih (fun j hj => hg j (List.mem_cons_of_mem _ hj))]
  have hsupp : ∀ (l : List (Fin k → ℝ)) (S : Finset (Fin k)), l.length < S.card →
      cliffordEquivSpinor b k
        (l.foldr (fun v acc => ι (euclidQuadForm (pinSign b) k) v * acc) 1) S = 0 := by
    intro l; induction l with
    | nil =>
      intro S hS
      have h1 : cliffordEquivSpinor b k (1 : RealClifford b k) = vacSpinor k := by
        simp [cliffordEquivSpinor, cliffordToSpinor]
      rw [List.foldr_nil, h1, vacSpinor, PiLp.single_apply, if_neg (Finset.card_pos.mp hS).ne_empty]
    | cons v r ih =>
      intro S hS; simp only [List.foldr_cons, List.length_cons] at hS ⊢
      have hv : v = ∑ j : Fin k, v j • Pi.single j (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hv, map_sum]; simp only [map_smul, Finset.sum_mul, smul_mul_assoc, map_sum, WithLp.ofLp_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [PiLp.smul_apply, smul_eq_mul, mul_eq_zero]; right
      have hr_eq := ((cliffordEquivSpinor b k).symm_apply_apply
        (r.foldr (fun w acc => ι (euclidQuadForm (pinSign b) k) w * acc) 1)).symm
      have hmul_eq : ι (euclidQuadForm (pinSign b) k) (Pi.single j 1) *
          r.foldr (fun w acc => ι (euclidQuadForm (pinSign b) k) w * acc) 1 =
          ∑ U : Finset (Fin k),
            (cliffordEquivSpinor b k (r.foldr (fun w acc => ι (euclidQuadForm (pinSign b) k) w * acc) 1) U) •
              (ι (euclidQuadForm (pinSign b) k) (Pi.single j 1) * cliffBasis b U) := by
        conv_lhs => rw [hr_eq]
        change _ * ∑ U : Finset (Fin k), _ = _
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun U _ => mul_smul_comm _ _ _
      rw [hmul_eq]
      simp only [ι_single_mul_cliffBasis, smul_smul, map_sum, map_smul, cliffordEquivSpinor,
        LinearEquiv.coe_ofLinearMap, cliffordToSpinor_cliffBasis, WithLp.ofLp_sum, Finset.sum_apply,
        PiLp.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun U _ => ?_
      by_cases hU : (if j ∈ U then U.erase j else insert j U) = S
      · have hcard : r.length < U.card := by
          split_ifs at hU with hjU
          · have := congrArg Finset.card hU; rw [Finset.card_erase_of_mem hjU] at this; omega
          · have := congrArg Finset.card hU; rw [Finset.card_insert_of_notMem hjU] at this; omega
        have hzero : cliffordToSpinor b k (r.foldr (fun w acc => ι (euclidQuadForm (pinSign b) k) w * acc) 1) U = 0 :=
          ih U hcard
        rw [hzero, zero_mul, zero_mul]
      · rw [PiLp.single_apply, if_neg (Ne.symm hU), mul_zero]
  let topForm : AlternatingMap ℝ (Fin k → ℝ) ℝ (Fin k) :=
    AlternatingMap.mk
      { toFun := fun f => cliffordEquivSpinor b k
          ((List.finRange k).foldr (fun j acc => ι (euclidQuadForm (pinSign b) k) (f j) * acc) 1)
          Finset.univ
        map_update_add' := fun f i x y => by
          have hl : ∀ (l : List (Fin k)), l.Nodup → i ∈ l →
              l.foldr (fun j acc => ι (euclidQuadForm (pinSign b) k) (Function.update f i (x + y) j) * acc) 1 =
              l.foldr (fun j acc => ι (euclidQuadForm (pinSign b) k) (Function.update f i x j) * acc) 1 +
              l.foldr (fun j acc => ι (euclidQuadForm (pinSign b) k) (Function.update f i y j) * acc) 1 := by
            intro l hl hi; induction l with
            | nil => cases hi
            | cons a t ih =>
              rw [List.nodup_cons] at hl; simp only [List.foldr_cons]
              by_cases hai : a = i
              · subst hai
                rw [hrest t f (Function.update f a (x + y)) (fun j hj => Function.update_of_ne (fun h : j = a => hl.1 (h ▸ hj)) _ _),
                  hrest t f (Function.update f a x) (fun j hj => Function.update_of_ne (fun h : j = a => hl.1 (h ▸ hj)) _ _),
                  hrest t f (Function.update f a y) (fun j hj => Function.update_of_ne (fun h : j = a => hl.1 (h ▸ hj)) _ _)]
                simp [map_add, add_mul]
              · rw [Function.update_of_ne hai, Function.update_of_ne hai, Function.update_of_ne hai,
                  ih hl.2 ((List.mem_cons.mp hi).resolve_left (Ne.symm hai)), mul_add]
          rw [hl (List.finRange k) (List.nodup_finRange k) (List.mem_finRange i), map_add, PiLp.add_apply]
        map_update_smul' := fun f i c x => by
          have hl : ∀ (l : List (Fin k)), l.Nodup → i ∈ l →
              l.foldr (fun j acc => ι (euclidQuadForm (pinSign b) k) (Function.update f i (c • x) j) * acc) 1 =
              c • l.foldr (fun j acc => ι (euclidQuadForm (pinSign b) k) (Function.update f i x j) * acc) 1 := by
            intro l hl hi; induction l with
            | nil => cases hi
            | cons a t ih =>
              rw [List.nodup_cons] at hl; simp only [List.foldr_cons]
              by_cases hai : a = i
              · subst hai
                rw [hrest t f (Function.update f a (c • x)) (fun j hj => Function.update_of_ne (fun h : j = a => hl.1 (h ▸ hj)) _ _),
                  hrest t f (Function.update f a x) (fun j hj => Function.update_of_ne (fun h : j = a => hl.1 (h ▸ hj)) _ _)]
                simp [map_smul]
              · rw [Function.update_of_ne hai, Function.update_of_ne hai,
                  ih hl.2 ((List.mem_cons.mp hi).resolve_left (Ne.symm hai)), mul_smul_comm]
          rw [hl (List.finRange k) (List.nodup_finRange k) (List.mem_finRange i),
            map_smul, PiLp.smul_apply, smul_eq_mul] }
      (fun f i₁ i₂ hfeq hne => by
        have hswap_top : ∀ (l₁ l₂ : List (Fin k → ℝ)) (u v : Fin k → ℝ),
            l₁.length + l₂.length + 2 = k →
            cliffordEquivSpinor b k
              ((l₁ ++ u :: v :: l₂).foldr (fun w acc => ι (euclidQuadForm (pinSign b) k) w * acc) 1) Finset.univ +
            cliffordEquivSpinor b k
              ((l₁ ++ v :: u :: l₂).foldr (fun w acc => ι (euclidQuadForm (pinSign b) k) w * acc) 1) Finset.univ = 0 := by
          intro l₁ l₂ u v hlen
          have hrel := CliffordAlgebra.ι_mul_ι_add_swap (Q := euclidQuadForm (pinSign b) k) u v
          have hmul : (l₁ ++ u :: v :: l₂).foldr (fun w acc => ι (euclidQuadForm (pinSign b) k) w * acc) 1 +
              (l₁ ++ v :: u :: l₂).foldr (fun w acc => ι (euclidQuadForm (pinSign b) k) w * acc) 1 =
              QuadraticMap.polar (euclidQuadForm (pinSign b) k) u v •
                (l₁ ++ l₂).foldr (fun w acc => ι (euclidQuadForm (pinSign b) k) w * acc) 1 := by
            clear hlen; induction l₁ with
            | nil =>
              simp only [List.nil_append, List.foldr_cons, ← mul_assoc, ← add_mul, hrel,
                Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
            | cons a t ih =>
              simp only [List.cons_append, List.foldr_cons]
              rw [← mul_add, ih, mul_smul_comm]
          rw [← PiLp.add_apply, ← map_add, hmul, map_smul, PiLp.smul_apply, smul_eq_mul,
            hsupp (l₁ ++ l₂) Finset.univ (by simp; omega), mul_zero]
        have hdup_top : ∀ (l₁ l₂ l₃ : List (Fin k → ℝ)) (v : Fin k → ℝ),
            l₁.length + l₂.length + l₃.length + 2 = k →
            cliffordEquivSpinor b k
              ((l₁ ++ v :: l₂ ++ v :: l₃).foldr (fun w acc => ι (euclidQuadForm (pinSign b) k) w * acc) 1) Finset.univ = 0 := by
          intro l₁ l₂; induction l₂ generalizing l₁ with
          | nil =>
            intro l₃ v hlen
            have := hswap_top l₁ l₃ v v (by simpa using hlen)
            have hcat : l₁ ++ [v] ++ v :: l₃ = l₁ ++ v :: v :: l₃ := by simp
            rw [hcat]; linarith
          | cons a t ih =>
            intro l₃ v hlen
            have h1 := hswap_top l₁ (t ++ v :: l₃) v a (by simp at hlen ⊢; omega)
            have h2 := ih (l₁ ++ [a]) l₃ v (by simp at hlen ⊢; omega)
            simp only [List.append_assoc, List.cons_append, List.nil_append] at h1 h2 ⊢; linarith
        have hnot_nd : ¬ ((List.finRange k).map f).Nodup := fun hnd =>
          hne ((List.nodup_map_iff_inj_on (List.nodup_finRange k)).mp hnd
            i₁ (List.mem_finRange i₁) i₂ (List.mem_finRange i₂) hfeq)
        obtain ⟨v, l₁, l₂, l₃, hsplit⟩ := exists_dup_split hnot_nd
        have hlen : l₁.length + l₂.length + l₃.length + 2 = k := by
          have := congrArg List.length hsplit; simp at this; omega
        dsimp only
        rw [show (List.finRange k).foldr (fun j acc => ι (euclidQuadForm (pinSign b) k) (f j) * acc) 1 =
            ((List.finRange k).map f).foldr (fun w acc => ι (euclidQuadForm (pinSign b) k) w * acc) 1 by
          rw [List.foldr_map], hsplit]
        exact hdup_top l₁ l₂ l₃ v hlen)
  have hdet := congrArg (fun F : AlternatingMap ℝ (Fin k → ℝ) ℝ (Fin k) => F (fun j i => T i j))
    (topForm.eq_smul_basis_det (Pi.basisFun ℝ (Fin k)))
  have htop_id : topForm (Pi.basisFun ℝ (Fin k)) = 1 := by
    have hpi : (⇑(Pi.basisFun ℝ (Fin k)) : Fin k → Fin k → ℝ) = fun j => Pi.single j 1 :=
      funext fun j => funext fun i => by simp [Pi.basisFun_apply, Pi.single_apply]
    change cliffordEquivSpinor b k
      ((List.finRange k).foldr (fun j acc => ι (euclidQuadForm (pinSign b) k) (Pi.basisFun ℝ (Fin k) j) * acc) 1)
      Finset.univ = 1
    rw [hpi]
    have heq : (List.finRange k).foldr (fun j acc => ι (euclidQuadForm (pinSign b) k) (Pi.single j 1) * acc) 1 =
        cliffBasis b Finset.univ := by simp [cliffBasis]
    rw [heq]; simp [cliffordEquivSpinor, cliffordToSpinor_cliffBasis]
  have hbdet : (Pi.basisFun ℝ (Fin k)).det (fun j i => T i j) = T.det := by
    rw [Module.Basis.det_apply]
    have hmat : (Pi.basisFun ℝ (Fin k)).toMatrix (fun j i => T i j) = T := by
      ext i j; simp [Module.Basis.toMatrix_apply]
    rw [hmat]
  simp only [AlternatingMap.smul_apply, smul_eq_mul, htop_id, one_mul, hbdet] at hdet
  exact hdet

end SymmetryPhysics.Topology.GeometricBordism.Tangential
