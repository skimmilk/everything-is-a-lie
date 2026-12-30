/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1MasterField.PiecewiseC1Bridge

/-!
# Universal Free-Group and Single-Occurrence Evaluation Lemmas for Lévy's Master Field

Provides reusable algebraic evaluation lemmas for `levyMasterField` and
`PlanarPiecewiseC1Map.masterField`:

1. **Single-Occurrence Factorization (`levyMasterField_insert_fresh`, `levyMasterField_single_conj`):**
   any face generator `a` occurring once in a face word (even conjugated by an arbitrary word `Q`
   not containing `a`) factors out as `Real.exp (-t a / 2)`.
2. **Double-Wound Generator (`levyMasterField_double_self`):**
   `levyMasterField [(a, true), (a, true)] t = (1 - t a) * Real.exp (-t a)`.
3. **Planar-Map Walk Calculus (`masterField_append_comm`, `loopToFaceWord_dart_α`):**
   cyclic shift invariance and dart-reversal inversion for `PlanarPiecewiseC1Map.masterField`.
-/

namespace SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

open scoped BigOperators Real
open SymmetryPhysics.YangMills2D.LevyMasterField
open SymmetryPhysics.YangMills2D.PlanarGraphReduction
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

noncomputable section

/-! ### 1. Exact Single-Occurrence Factorization for `levyMasterRay` and `levyMasterField` -/

private lemma wordArea_insert {r : ℕ} (a : Fin r) (b : Bool) (u v : FaceWord r) (t : Fin r → ℝ) :
    wordArea (u ++ [(a, b)] ++ v) t = t a + wordArea (u ++ v) t := by
  simp only [wordArea, List.map_append, List.sum_append, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  ring

/-- Inserting a fresh face letter `(a, b)` anywhere in a face word multiplies `levyMasterRay`
by `Real.exp (-(t a / 2) * s)`. -/
theorem levyMasterRay_insert_fresh {r : ℕ} (a : Fin r) (b : Bool) (t : Fin r → ℝ) :
    ∀ (n : ℕ) (u v : FaceWord r), (u ++ v).length ≤ n →
      (∀ x ∈ u ++ v, x.1 ≠ a) →
      ∀ s : ℝ, levyMasterRay (u ++ [(a, b)] ++ v) t s =
        Real.exp (-(t a / 2) * s) * levyMasterRay (u ++ v) t s := by
  intro n
  induction n with
  | zero =>
    intro u v hlen _ s
    have huv : u ++ v = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    have hu : u = [] := (List.append_eq_nil_iff.mp huv).1
    have hv : v = [] := (List.append_eq_nil_iff.mp huv).2
    subst hu; subst hv
    simp only [List.nil_append, List.append_nil, levyMasterRay_nil, mul_one]
    rw [levyMasterRay_eq_of_ne_nil (by simp)]
    have hforc : ∀ x : ℝ, levyForcing ([(a, b)] : FaceWord r) t x = 0 := fun x => by
      unfold levyForcing
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
      rw [dif_neg (fun h => by
        have hp : p.1 = 0 := Nat.lt_one_iff.mp p.2
        have hq : q.1 = 0 := Nat.lt_one_iff.mp q.2
        have : p.1 < q.1 := h.1
        omega)]
    simp_rw [hforc, mul_zero, intervalIntegral.integral_zero, add_zero, mul_one]
    have hwa : wordArea ([(a, b)] : FaceWord r) t = t a := by simp [wordArea]
    rw [hwa]
  | succ n ih =>
    intro u v hlen hfresh s
    let w : FaceWord r := u ++ v
    let w' : FaceWord r := u ++ [(a, b)] ++ v
    have hw'_ne : w' ≠ [] := by
      intro h; have := congrArg List.length h; simp [w'] at this
    by_cases hw : w = []
    · have hu : u = [] := (List.append_eq_nil_iff.mp hw).1
      have hv : v = [] := (List.append_eq_nil_iff.mp hw).2
      subst hu; subst hv
      exact ih [] [] (by simp) (by simp) s
    · rw [levyMasterRay_eq_of_ne_nil hw'_ne, levyMasterRay_eq_of_ne_nil hw]
      have harea : wordArea w' t = t a + wordArea w t := wordArea_insert a b u v t
      -- Show `levyForcing w' t x = Real.exp (-(t a / 2) * x) * levyForcing w t x` for all `x`!
      have hforc : ∀ x : ℝ, levyForcing w' t x = Real.exp (-(t a / 2) * x) * levyForcing w t x := by
        intro x
        let k := u.length
        have hw_len : w.length = u.length + v.length := List.length_append
        have hlen_w : w.length ≤ n + 1 := hlen
        have hlen_w' : w'.length = w.length + 1 := by simp [w', w]; omega
        -- Map indices of `w` into indices of `w'` skipping `k = u.length`.
        let emb : Fin w.length → Fin w'.length := fun i =>
          if i.1 < k then ⟨i.1, by omega⟩ else ⟨i.1 + 1, by omega⟩
        have hemb_val : ∀ i : Fin w.length, (emb i).1 = if i.1 < k then i.1 else i.1 + 1 := by
          intro i; dsimp only [emb]; split_ifs <;> rfl
        have hemb_inj : Function.Injective emb := by
          intro i j hij
          have hv := congrArg Fin.val hij
          rw [hemb_val i, hemb_val j] at hv
          apply Fin.ext; split_ifs at hv <;> omega
        have hemb_lt : ∀ i j : Fin w.length, emb i < emb j ↔ i < j := by
          intro i j; change (emb i).1 < (emb j).1 ↔ i.1 < j.1
          rw [hemb_val i, hemb_val j]; split_ifs <;> omega
        have hemb_get : ∀ i : Fin w.length, w'[emb i] = w[i] := by
          intro i
          change w'[(emb i).1]'(emb i).2 = w[i.1]'i.2
          simp only [hemb_val i]
          split_ifs with hi
          · simp only [w', w, List.append_assoc, List.getElem_append_left hi]
          · simp only [w', w, List.append_assoc, List.getElem_append_right (by omega : u.length ≤ i.1 + 1),
              List.getElem_append_right (by omega : u.length ≤ i.1),
              show i.1 + 1 - u.length = (i.1 - u.length) + 1 by omega,
              List.singleton_append, List.getElem_cons_succ]
        have hk_lt_w' : k < w'.length := by omega
        have hk_get : w'[k]'hk_lt_w' = (a, b) := by
          simp [w', k, List.append_assoc]
        have hemb_ne_k : ∀ i : Fin w.length, (emb i).1 ≠ k := by
          intro i; rw [hemb_val i]; split_ifs <;> omega
        have hsurj_ne_k : ∀ p : Fin w'.length, p.1 ≠ k → ∃ i : Fin w.length, emb i = p := by
          intro p hp
          by_cases hlt : p.1 < k
          · refine ⟨⟨p.1, by omega⟩, Fin.ext ?_⟩
            rw [hemb_val]; simp [hlt]
          · refine ⟨⟨p.1 - 1, by omega⟩, Fin.ext ?_⟩
            rw [hemb_val]; dsimp only; rw [if_neg (by omega)]; omega
        -- Termwise identity for matching pairs `(emb p, emb q)`!
        have hterm : ∀ p q : Fin w.length, p < q → (w[p]).1 = (w[q]).1 →
            levyMasterRay (splitWordLeft w' (emb p) (emb q)) t x *
              levyMasterRay (splitWordRight w' (emb p) (emb q)) t x =
            Real.exp (-(t a / 2) * x) *
              (levyMasterRay (splitWordLeft w p q) t x * levyMasterRay (splitWordRight w p q) t x) := by
          intro p q hpq hmatch
          have hp'_lt : emb p < emb q := (hemb_lt p q).mpr hpq
          have hL_lt : (splitWordLeft w p q).length ≤ n := by
            have := splitWordLeft_length_lt w hpq; omega
          have hR_lt : (splitWordRight w p q).length ≤ n := by
            have := splitWordRight_length_lt w hpq; omega
          have hfresh_L : ∀ z ∈ splitWordLeft w p q, z.1 ≠ a := fun z hz => by
            apply hfresh z
            unfold splitWordLeft at hz
            split_ifs at hz
            · rcases List.mem_cons.mp hz with rfl | hm
              · exact List.getElem_mem p.2
              · exact List.mem_of_mem_drop (List.mem_of_mem_take hm)
            · exact List.mem_of_mem_drop (List.mem_of_mem_take hz)
          have hfresh_R : ∀ z ∈ splitWordRight w p q, z.1 ≠ a := fun z hz => by
            apply hfresh z
            unfold splitWordRight at hz
            split_ifs at hz
            · rcases List.mem_cons.mp hz with rfl | hm
              · exact List.getElem_mem q.2
              · rcases List.mem_append.mp hm with h1 | h2
                · exact List.mem_of_mem_drop h1
                · exact List.mem_of_mem_take h2
            · rcases List.mem_append.mp hz with h1 | h2
              · exact List.mem_of_mem_drop h1
              · exact List.mem_of_mem_take h2
          -- Helper: express `take`/`drop` of `w' = u ++ [(a, b)] ++ v` relative to `k = u.length`.
          have htake_le : ∀ m, m ≤ k → w'.take m = w.take m := fun m hm => by
            dsimp only [w', w]; rw [List.append_assoc, List.take_append_of_le_length hm,
              List.take_append_of_le_length hm]
          have htake_gt : ∀ m, k < m → w'.take m = u ++ [(a, b)] ++ v.take (m - k - 1) := fun m hm => by
            dsimp only [w', k] at hm ⊢
            rw [List.take_append, List.take_of_length_le (by simp; omega)]
            simp only [List.length_append, List.length_singleton]
            rw [show m - (u.length + 1) = m - u.length - 1 by omega]
          have hdrop_ge : ∀ m, k < m → w'.drop m = w.drop (m - 1) := fun m hm => by
            dsimp only [w', w, k] at hm ⊢
            have h1 : (u ++ [(a, b)]).length ≤ m := by simp; omega
            have h2 : u.length ≤ m - 1 := by omega
            rw [List.drop_append, List.drop_eq_nil_of_le h1, List.nil_append,
              List.drop_append, List.drop_eq_nil_of_le h2, List.nil_append]
            simp only [List.length_append, List.length_singleton]
            rw [show m - (u.length + 1) = m - 1 - u.length by omega]
          have hdrop_le : ∀ m, m ≤ k → w'.drop m = u.drop m ++ [(a, b)] ++ v := fun m hm => by
            dsimp only [w', k]
            rw [List.append_assoc, List.drop_append_of_le_length hm, List.append_assoc]
          have hbool_eq : ((w'[emb p]).2 = (w'[emb q]).2) ↔ ((w[p]).2 = (w[q]).2) := by
            rw [hemb_get p, hemb_get q]
          by_cases hpk : p.1 < k
          · by_cases hqk : q.1 < k
            · -- Both `p, q < k`: `(a, b)` falls into `post` inside `splitWordRight`!
              have hL_eq : splitWordLeft w' (emb p) (emb q) = splitWordLeft w p q := by
                unfold splitWordLeft
                rw [hemb_get p, hemb_get q]
                have he1 : (emb p).1 = p.1 := by simp [emb, hpk]
                have he2 : (emb q).1 = q.1 := by simp [emb, hqk]
                rw [he1, he2, hdrop_le (p.1 + 1) (by omega), List.append_assoc,
                  List.take_append_of_le_length (by simp; omega)]
                dsimp only [w]
                rw [List.drop_append_of_le_length (by omega),
                  List.take_append_of_le_length (by simp; omega)]
              have hR_eq : ∃ uR vR : FaceWord r,
                  splitWordRight w' (emb p) (emb q) = uR ++ [(a, b)] ++ vR ∧
                  splitWordRight w p q = uR ++ vR := by
                have he1 : (emb p).1 = p.1 := by simp [emb, hpk]
                have he2 : (emb q).1 = q.1 := by simp [emb, hqk]
                unfold splitWordRight
                rw [hemb_get p, hemb_get q, he1, he2, htake_le p.1 (by omega),
                  hdrop_le (q.1 + 1) (by omega)]
                have hdw : w.drop (q.1 + 1) = u.drop (q.1 + 1) ++ v := by
                  dsimp only [w]; exact List.drop_append_of_le_length (by omega)
                rw [hdw]
                split_ifs
                · exact ⟨w[q] :: u.drop (q.1 + 1), v ++ w.take p.1, by simp [List.append_assoc],
                    by simp [List.append_assoc]⟩
                · exact ⟨u.drop (q.1 + 1), v ++ w.take p.1, by simp [List.append_assoc],
                    by simp [List.append_assoc]⟩
              rcases hR_eq with ⟨uR, vR, hR1, hR2⟩
              rw [hL_eq, hR1, ih uR vR (hR2 ▸ hR_lt) (hR2 ▸ hfresh_R) x, ← hR2]; ring
            · -- `p < k ≤ q`: `(a, b)` falls into `mid` inside `splitWordLeft`!
              have hR_eq : splitWordRight w' (emb p) (emb q) = splitWordRight w p q := by
                unfold splitWordRight
                have he1 : (emb p).1 = p.1 := by simp [emb, hpk]
                have he2 : (emb q).1 = q.1 + 1 := by simp [emb, hqk]
                rw [hemb_get p, hemb_get q, he1, he2, htake_le p.1 (by omega),
                  hdrop_ge (q.1 + 1 + 1) (by omega), show q.1 + 1 + 1 - 1 = q.1 + 1 from rfl]
              have hL_eq : ∃ uL vL : FaceWord r,
                  splitWordLeft w' (emb p) (emb q) = uL ++ [(a, b)] ++ vL ∧
                  splitWordLeft w p q = uL ++ vL := by
                unfold splitWordLeft
                have he1 : (emb p).1 = p.1 := by simp [emb, hpk]
                have he2 : (emb q).1 = q.1 + 1 := by simp [emb, hqk]
                rw [hemb_get p, hemb_get q, he1, he2, hdrop_le (p.1 + 1) (by omega)]
                have hpk' : p.1 < u.length := hpk
                have hqk' : u.length ≤ q.1 := Nat.le_of_not_lt hqk
                have hlen_ud : (u.drop (p.1 + 1)).length = u.length - (p.1 + 1) := by simp
                have htk' : (u.drop (p.1 + 1) ++ [(a, b)] ++ v).take (q.1 + 1 - p.1 - 1) =
                    u.drop (p.1 + 1) ++ [(a, b)] ++ v.take (q.1 - k) := by
                  have hsub1 : q.1 + 1 - p.1 - 1 = q.1 - p.1 := by omega
                  rw [hsub1]
                  have hle1 : (u.drop (p.1 + 1) ++ [(a, b)]).length ≤ q.1 - p.1 := by
                    simp only [List.length_append, hlen_ud, List.length_singleton]; omega
                  rw [List.take_append, List.take_of_length_le hle1]
                  simp only [List.length_append, hlen_ud, List.length_singleton]
                  congr 2; dsimp only [k]; omega
                have htk : (w.drop (p.1 + 1)).take (q.1 - p.1 - 1) =
                    u.drop (p.1 + 1) ++ v.take (q.1 - k) := by
                  dsimp only [w]
                  have hle2 : (u.drop (p.1 + 1)).length ≤ q.1 - p.1 - 1 := by
                    rw [hlen_ud]; omega
                  rw [List.drop_append_of_le_length (by omega), List.take_append,
                    List.take_of_length_le hle2, hlen_ud]
                  congr 2; dsimp only [k]; omega
                rw [htk', htk]
                split_ifs
                · exact ⟨w[p] :: u.drop (p.1 + 1), v.take (q.1 - k), by simp,
                    by simp⟩
                · exact ⟨u.drop (p.1 + 1), v.take (q.1 - k), rfl, rfl⟩
              rcases hL_eq with ⟨uL, vL, hL1, hL2⟩
              rw [hR_eq, hL1, ih uL vL (hL2 ▸ hL_lt) (hL2 ▸ hfresh_L) x, ← hL2]; ring
          · -- `k ≤ p < q`: `(a, b)` falls into `pre` inside `splitWordRight`!
            have hqk : ¬ q.1 < k := by omega
            have hL_eq : splitWordLeft w' (emb p) (emb q) = splitWordLeft w p q := by
              unfold splitWordLeft
              have he1 : (emb p).1 = p.1 + 1 := by simp [emb, hpk]
              have he2 : (emb q).1 = q.1 + 1 := by simp [emb, hqk]
              rw [hemb_get p, hemb_get q, he1, he2, hdrop_ge (p.1 + 1 + 1) (by omega),
                show p.1 + 1 + 1 - 1 = p.1 + 1 from rfl,
                show q.1 + 1 - (p.1 + 1) - 1 = q.1 - p.1 - 1 by omega]
            have hR_eq : ∃ uR vR : FaceWord r,
                splitWordRight w' (emb p) (emb q) = uR ++ [(a, b)] ++ vR ∧
                splitWordRight w p q = uR ++ vR := by
              unfold splitWordRight
              have he1 : (emb p).1 = p.1 + 1 := by simp [emb, hpk]
              have he2 : (emb q).1 = q.1 + 1 := by simp [emb, hqk]
              rw [hemb_get p, hemb_get q, he1, he2, htake_gt (p.1 + 1) (by omega),
                hdrop_ge (q.1 + 1 + 1) (by omega), show q.1 + 1 + 1 - 1 = q.1 + 1 from rfl,
                show p.1 + 1 - k - 1 = p.1 - k by omega]
              have htw : w.take p.1 = u ++ v.take (p.1 - k) := by
                dsimp only [w, k]; rw [List.take_append, List.take_of_length_le (by omega)]
              rw [htw]
              split_ifs
              · exact ⟨w[q] :: (w.drop (q.1 + 1) ++ u), v.take (p.1 - k), by simp [List.append_assoc],
                  by simp [List.append_assoc]⟩
              · exact ⟨w.drop (q.1 + 1) ++ u, v.take (p.1 - k), by simp [List.append_assoc],
                  by simp [List.append_assoc]⟩
            rcases hR_eq with ⟨uR, vR, hR1, hR2⟩
            rw [hL_eq, hR1, ih uR vR (hR2 ▸ hR_lt) (hR2 ▸ hfresh_R) x, ← hR2]; ring
        -- Now reindex the double sum in `levyForcing w' t x` along `emb`!
        unfold levyForcing
        rw [Finset.mul_sum]
        let pk : Fin w'.length := ⟨k, hk_lt_w'⟩
        have hsum_emb : ∀ (f : Fin w'.length → ℝ), f pk = 0 →
            ∑ i : Fin w'.length, f i = ∑ i : Fin w.length, f (emb i) := by
          intro f hfk
          rw [← Finset.sum_image (f := f) (g := emb) (fun i _ j _ hij => hemb_inj hij)]
          refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
          intro p _ hp_not
          by_cases hpk : p.1 = k
          · have : p = pk := Fin.ext hpk; rw [this, hfk]
          · exfalso; obtain ⟨i, rfl⟩ := hsurj_ne_k p hpk
            exact hp_not (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
        have hzero_p : ∀ q : Fin w'.length,
            (if h : pk < q ∧ (w'[pk]).1 = (w'[q]).1 then
              t (w'[pk]).1 * (splitSign (w'[pk]).2 (w'[q]).2 : ℝ) *
                levyMasterRay (splitWordLeft w' pk q) t x *
                levyMasterRay (splitWordRight w' pk q) t x
            else 0) = 0 := fun q => by
          rw [dif_neg]; rintro ⟨hlt, hmatch⟩
          have hq_ne : q.1 ≠ k := ne_of_gt hlt
          obtain ⟨j, rfl⟩ := hsurj_ne_k q hq_ne
          have hpk_get : w'[pk] = (a, b) := hk_get
          rw [hpk_get, hemb_get j] at hmatch
          exact hfresh w[j] (List.getElem_mem j.2) hmatch.symm
        have hzero_q : ∀ p : Fin w'.length,
            (if h : p < pk ∧ (w'[p]).1 = (w'[pk]).1 then
              t (w'[p]).1 * (splitSign (w'[p]).2 (w'[pk]).2 : ℝ) *
                levyMasterRay (splitWordLeft w' p pk) t x *
                levyMasterRay (splitWordRight w' p pk) t x
            else 0) = 0 := fun p => by
          rw [dif_neg]; rintro ⟨hlt, hmatch⟩
          have hp_ne : p.1 ≠ k := ne_of_lt hlt
          obtain ⟨i, rfl⟩ := hsurj_ne_k p hp_ne
          have hpk_get : w'[pk] = (a, b) := hk_get
          rw [hpk_get, hemb_get i] at hmatch
          exact hfresh w[i] (List.getElem_mem i.2) hmatch
        rw [hsum_emb _ (Finset.sum_eq_zero fun q _ => hzero_p q)]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum, hsum_emb _ (hzero_q (emb p))]
        refine Finset.sum_congr rfl fun q _ => ?_
        have hiff : (emb p < emb q ∧ (w'[emb p]).1 = (w'[emb q]).1) ↔ (p < q ∧ (w[p]).1 = (w[q]).1) := by
          rw [hemb_lt p q, hemb_get p, hemb_get q]
        by_cases hcond : p < q ∧ (w[p]).1 = (w[q]).1
        · rw [dif_pos (hiff.mpr hcond), dif_pos hcond, hemb_get p, hemb_get q]
          have ht_eq := hterm p q hcond.1 hcond.2
          have hmul : t (w[p]).1 * (splitSign (w[p]).2 (w[q]).2 : ℝ) *
              levyMasterRay (splitWordLeft w' (emb p) (emb q)) t x *
              levyMasterRay (splitWordRight w' (emb p) (emb q)) t x =
              (t (w[p]).1 * (splitSign (w[p]).2 (w[q]).2 : ℝ)) *
              (levyMasterRay (splitWordLeft w' (emb p) (emb q)) t x *
                levyMasterRay (splitWordRight w' (emb p) (emb q)) t x) := by ring
          rw [hmul, ht_eq]; ring
        · rw [dif_neg (fun h => hcond (hiff.mp h)), dif_neg hcond, mul_zero]
      -- Plug `harea` and `hforc` into the Duhamel integral!
      have hexp_int : ∀ x : ℝ, Real.exp ((wordArea w' t / 2) * x) * levyForcing w' t x =
          Real.exp ((wordArea w t / 2) * x) * levyForcing w t x := fun x => by
        rw [harea, hforc x]
        have h1 : Real.exp (((t a + wordArea w t) / 2) * x) * Real.exp (-(t a / 2) * x) =
            Real.exp ((wordArea w t / 2) * x) := by
          rw [← Real.exp_add]; congr 1; ring
        calc Real.exp (((t a + wordArea w t) / 2) * x) *
              (Real.exp (-(t a / 2) * x) * levyForcing w t x)
            = (Real.exp (((t a + wordArea w t) / 2) * x) * Real.exp (-(t a / 2) * x)) *
              levyForcing w t x := by ring
          _ = Real.exp ((wordArea w t / 2) * x) * levyForcing w t x := by rw [h1]
      simp_rw [hexp_int]
      rw [harea]
      have hexp_s : Real.exp (-((t a + wordArea w t) / 2) * s) =
          Real.exp (-(t a / 2) * s) * Real.exp (-(wordArea w t / 2) * s) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_s]; ring

/-- Single-occurrence factorization for `levyMasterField`. -/
theorem levyMasterField_insert_fresh {r : ℕ} (a : Fin r) (b : Bool) (u v : FaceWord r)
    (t : Fin r → ℝ) (hfresh : ∀ x ∈ u ++ v, x.1 ≠ a) :
    levyMasterField (u ++ [(a, b)] ++ v) t = Real.exp (-t a / 2) * levyMasterField (u ++ v) t := by
  have h := levyMasterRay_insert_fresh a b t (u ++ v).length u v le_rfl hfresh 1
  simpa [levyMasterField, neg_div] using h

/-- **Conjugated Single-Occurrence Factorization:**
if generator `a` occurs once in `u ++ wordInv Q ++ [(a, b)] ++ Q ++ v` (never in `u`, `Q`, or `v`),
it factors out as `Real.exp (-t a / 2)` and cancels `wordInv Q ++ Q` identically! -/
theorem levyMasterField_single_conj {r : ℕ} (a : Fin r) (b : Bool) (u Q v : FaceWord r)
    {t : Fin r → ℝ} (ht : ∀ i, 0 < t i)
    (hu : ∀ x ∈ u, x.1 ≠ a) (hQ : ∀ x ∈ Q, x.1 ≠ a) (hv : ∀ x ∈ v, x.1 ≠ a) :
    levyMasterField (u ++ wordInv Q ++ [(a, b)] ++ Q ++ v) t =
      Real.exp (-t a / 2) * levyMasterField (u ++ v) t := by
  have hQinv : ∀ x ∈ wordInv Q, x.1 ≠ a := by
    intro x hx; unfold wordInv at hx
    rcases List.mem_map.mp hx with ⟨y, hy, rfl⟩
    exact hQ y (List.mem_reverse.mp hy)
  have hfresh : ∀ x ∈ (u ++ wordInv Q) ++ (Q ++ v), x.1 ≠ a := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · rcases List.mem_append.mp h1 with h1a | h1b
      · exact hu x h1a
      · exact hQinv x h1b
    · rcases List.mem_append.mp h2 with h2a | h2b
      · exact hQ x h2a
      · exact hv x h2b
  have hassoc : u ++ wordInv Q ++ [(a, b)] ++ Q ++ v =
      (u ++ wordInv Q) ++ [(a, b)] ++ (Q ++ v) := by simp [List.append_assoc]
  rw [hassoc, levyMasterField_insert_fresh a b (u ++ wordInv Q) (Q ++ v) t hfresh]
  congr 1
  simpa [List.append_assoc] using levyMasterField_cancel_wordInv_self u Q v ht

/-- Exact closed-form evaluation of `levyMasterField` on a doubly-wound single generator
`[(a, true), (a, true)]`: `Φ([(a, true), (a, true)], t) = (1 - t a) * exp(-t a)`. -/
theorem levyMasterField_double_self {r : ℕ} (a : Fin r) (t : Fin r → ℝ) :
    levyMasterField ([(a, true), (a, true)] : FaceWord r) t = (1 - t a) * Real.exp (-t a) := by
  unfold levyMasterField
  rw [levyMasterRay_eq_of_ne_nil (by simp)]
  have harea : wordArea ([(a, true), (a, true)] : FaceWord r) t = 2 * t a := by
    simp [wordArea]; ring
  have hforc : ∀ x : ℝ, levyForcing ([(a, true), (a, true)] : FaceWord r) t x =
      -t a * Real.exp (-t a * x) := fun x => by
    unfold levyForcing
    change (∑ p : Fin 2, ∑ q : Fin 2,
      if h : p < q ∧ (([(a, true), (a, true)] : FaceWord r)[p]).1 =
          (([(a, true), (a, true)] : FaceWord r)[q]).1 then
        t (([(a, true), (a, true)] : FaceWord r)[p]).1 *
          (splitSign (([(a, true), (a, true)] : FaceWord r)[p]).2
            (([(a, true), (a, true)] : FaceWord r)[q]).2 : ℝ) *
          levyMasterRay (splitWordLeft ([(a, true), (a, true)] : FaceWord r) p q) t x *
          levyMasterRay (splitWordRight ([(a, true), (a, true)] : FaceWord r) p q) t x
      else 0) = _
    rw [Fin.sum_univ_two]
    simp only [Fin.sum_univ_two, lt_self_iff_false, false_and, ↓reduceDIte, add_zero, zero_add]
    have hcond : (0 : Fin 2) < (1 : Fin 2) ∧
        (([(a, true), (a, true)] : FaceWord r)[(0 : Fin 2)]).1 =
        (([(a, true), (a, true)] : FaceWord r)[(1 : Fin 2)]).1 := ⟨by decide, rfl⟩
    have hnot : ¬ ((1 : Fin 2) < (0 : Fin 2) ∧
        (([(a, true), (a, true)] : FaceWord r)[(1 : Fin 2)]).1 =
        (([(a, true), (a, true)] : FaceWord r)[(0 : Fin 2)]).1) := by intro h; exact absurd h.1 (by decide)
    rw [dif_pos hcond, dif_neg hnot, add_zero]
    have hL : splitWordLeft ([(a, true), (a, true)] : FaceWord r) 0 1 = [(a, true)] := by
      simp [splitWordLeft]
    have hR : splitWordRight ([(a, true), (a, true)] : FaceWord r) 0 1 = [(a, true)] := by
      simp [splitWordRight]
    have hsingle : levyMasterRay ([(a, true)] : FaceWord r) t x = Real.exp (-(t a / 2) * x) := by
      have h := levyMasterRay_insert_fresh a true t 0 [] [] le_rfl (by simp) x
      simpa using h
    rw [hL, hR, hsingle]
    have hcoeff : t (([(a, true), (a, true)] : FaceWord r)[(0 : Fin 2)]).1 *
        (splitSign (([(a, true), (a, true)] : FaceWord r)[(0 : Fin 2)]).2
          (([(a, true), (a, true)] : FaceWord r)[(1 : Fin 2)]).2 : ℝ) = -t a := by
      simp [splitSign]
    rw [hcoeff]
    have hexp : Real.exp (-(t a / 2) * x) * Real.exp (-(t a / 2) * x) = Real.exp (-t a * x) := by
      rw [← Real.exp_add]; congr 1; ring
    linear_combination -t a * hexp
  simp_rw [hforc, harea]
  have hcancel : ∀ x : ℝ, Real.exp (2 * t a / 2 * x) * (-t a * Real.exp (-t a * x)) = -t a := fun x => by
    have hexp : Real.exp (2 * t a / 2 * x) * Real.exp (-t a * x) = 1 := by
      rw [← Real.exp_add, show 2 * t a / 2 * x + -t a * x = 0 by ring, Real.exp_zero]
    linear_combination -t a * hexp
  simp_rw [hcancel, intervalIntegral.integral_const, smul_eq_mul]
  ring_nf

/-! ### 2. Planar-Map Walk Calculus for `PlanarPiecewiseC1Map.masterField` -/

namespace PlanarPiecewiseC1Map

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (P : PlanarPiecewiseC1Map V E)

/-- Cyclic-shift invariance of `P.masterField`. -/
theorem masterField_append_comm (U W : List (E × Bool)) :
    P.masterField (U ++ W) = P.masterField (W ++ U) := by
  unfold PlanarPiecewiseC1Map.masterField PlanarPiecewiseC1Map.cycleToFinWalk
  rw [List.map_append, List.map_append, PlanarGraph.loopToFaceWord_append,
    PlanarGraph.loopToFaceWord_append]
  exact levyMasterField_append_comm _ _ P.toPlanarGraph.area_pos

/-- Reversing a single dart inverts its `loopToFaceWord`. -/
lemma loopToFaceWord_dart_α (d : E × Bool) :
    P.toPlanarGraph.loopToFaceWord [P.toCombinatorialPlanarMap.dartToFinStep (P.toEmbeddedPiecewiseC1Graph.α d)] =
      wordInv (P.toPlanarGraph.loopToFaceWord [P.toCombinatorialPlanarMap.dartToFinStep d]) := by
  let Γ := P.toPlanarGraph
  let M := P.toCombinatorialPlanarMap
  have hα : P.toEmbeddedPiecewiseC1Graph.α d = M.α d := rfl
  change Γ.loopToFaceWord [M.dartToFinStep (P.toEmbeddedPiecewiseC1Graph.α d)] =
    wordInv (Γ.loopToFaceWord [M.dartToFinStep d])
  rw [hα]
  unfold PlanarGraph.loopToFaceWord CombinatorialPlanarMap.dartToFinStep
  rw [M.edgeOf_α, M.dartDir_α]
  by_cases ht : Γ.isTreeEdge (M.edgeEquiv (M.edgeOf d)) = true
  · simp [extractNonTree, ht, PlanarGraph.expandNonTreeWord_nil, wordInv]
  · have hnt : Γ.isTreeEdge (M.edgeEquiv (M.edgeOf d)) = false := Bool.eq_false_iff.mpr ht
    rw [extractNonTree, dif_pos hnt, extractNonTree, PlanarGraph.expandNonTreeWord_cons,
      PlanarGraph.expandNonTreeWord_nil, List.append_nil]
    conv_rhs => rw [extractNonTree, dif_pos hnt, extractNonTree, PlanarGraph.expandNonTreeWord_cons,
      PlanarGraph.expandNonTreeWord_nil, List.append_nil]
    cases M.dartDir d <;> simp [wordInv_wordInv]

/-- Reversing an entire dart walk (reversing the list and flipping each dart via `α`) inverts its
`loopToFaceWord`. -/
lemma loopToFaceWord_revWalk (W : List (E × Bool)) :
    P.toPlanarGraph.loopToFaceWord (P.cycleToFinWalk (W.reverse.map P.toEmbeddedPiecewiseC1Graph.α)) =
      wordInv (P.toPlanarGraph.loopToFaceWord (P.cycleToFinWalk W)) := by
  induction W with
  | nil =>
    simp [PlanarPiecewiseC1Map.cycleToFinWalk, PlanarGraph.loopToFaceWord,
      PlanarGraph.expandNonTreeWord_nil, wordInv]
  | cons d W ih =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      PlanarPiecewiseC1Map.cycleToFinWalk] at ih ⊢
    change P.toPlanarGraph.loopToFaceWord
      ((List.map P.toCombinatorialPlanarMap.dartToFinStep (List.map (⇑P.α) W.reverse)) ++
        [P.toCombinatorialPlanarMap.dartToFinStep (P.α d)]) =
      wordInv (P.toPlanarGraph.loopToFaceWord
        ([P.toCombinatorialPlanarMap.dartToFinStep d] ++
          List.map P.toCombinatorialPlanarMap.dartToFinStep W))
    rw [PlanarGraph.loopToFaceWord_append, PlanarGraph.loopToFaceWord_append,
      ih, loopToFaceWord_dart_α P d, wordInv_append]

end PlanarPiecewiseC1Map

end

end SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
