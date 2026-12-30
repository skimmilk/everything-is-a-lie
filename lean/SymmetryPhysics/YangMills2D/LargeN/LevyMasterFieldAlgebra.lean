/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.List

/-!
# Planar-Graph Free-Group Word Algebra and Large-`N` Splitting/Merging Operators

Defines the finite-dimensional combinatorial state space `WordConfig r D` of multi-trace words
of total length at most `D` in the free group on `r` planar faces, together with the exact
planar Makeenko–Migdal splitting generator `planarSplitGen` and non-planar `O(1 / N²)` genus-merging
operator `nonPlanarMergeOp`:

1. **Face words and group evaluation (`FaceWord`, `wordEval`, `wordInv`, `wordWinding`):**
   oriented closed walks in the free group of `r` planar face lassos, with exact evaluation in
   any group `G`, face-count and area functionals, and free-group inversion.
2. **Splitting and merging combinatorics (`splitWordLeft`, `splitWordRight`, `mergeWord`):**
   exact length-reducing / length-preserving cyclic splitting of a single word at two occurrences
   of the same face `c` and cyclic merging of two distinct words at face `c`.
3. **Finite state space (`WordConfig r D`) and operator bounds (`norm_planarSplitGen_le`,
   `norm_nonPlanarMergeOp_le`):**
   proves finiteness (`Fintype (WordConfig r D)`), linearity, and explicit uniform operator-norm
   bounds in terms of `D`.
-/

namespace SymmetryPhysics.YangMills2D.LevyMasterField

open scoped BigOperators

noncomputable section WordAlgebra

/-- Oriented closed loop word in the free group of `r` planar faces: `(c, true)` traverses
face `c` positively (`U_c`) and `(c, false)` traverses face `c` negatively (`U_c⁻¹`). -/
abbrev FaceWord (r : ℕ) := List (Fin r × Bool)

/-- Evaluation of a single oriented face letter `(c, dir)` in a group `G`. -/
def stepEval {G : Type*} [Group G] {r : ℕ} (U : Fin r → G) (l : Fin r × Bool) : G :=
  if l.2 then U l.1 else (U l.1)⁻¹

/-- Evaluation of a face word `w : FaceWord r` in a group `G`. -/
def wordEval {G : Type*} [Group G] {r : ℕ} (U : Fin r → G) : FaceWord r → G
  | [] => 1
  | l :: w => stepEval U l * wordEval U w

@[simp] lemma wordEval_nil {G : Type*} [Group G] {r : ℕ} (U : Fin r → G) : wordEval U ([] : FaceWord r) = 1 := rfl
@[simp] lemma wordEval_cons {G : Type*} [Group G] {r : ℕ} (U : Fin r → G) (l : Fin r × Bool) (w : FaceWord r) :
    wordEval U (l :: w) = stepEval U l * wordEval U w := rfl
lemma wordEval_singleton {G : Type*} [Group G] {r : ℕ} (U : Fin r → G) (l : Fin r × Bool) :
    wordEval U [l] = stepEval U l := by simp [wordEval]
lemma wordEval_append {G : Type*} [Group G] {r : ℕ} (U : Fin r → G) (w₁ w₂ : FaceWord r) :
    wordEval U (w₁ ++ w₂) = wordEval U w₁ * wordEval U w₂ := by
  induction w₁ with | nil => simp | cons l w ih => simp [ih, mul_assoc]

/-- Formal inverse of a face word (reversing order and flipping every orientation). -/
def wordInv {r : ℕ} (w : FaceWord r) : FaceWord r := w.reverse.map fun l => (l.1, !l.2)

@[simp] lemma wordInv_nil {r : ℕ} : wordInv ([] : FaceWord r) = [] := rfl
lemma wordInv_cons {r : ℕ} (l : Fin r × Bool) (w : FaceWord r) : wordInv (l :: w) = wordInv w ++ [(l.1, !l.2)] := by simp [wordInv]
lemma wordInv_append {r : ℕ} (w₁ w₂ : FaceWord r) : wordInv (w₁ ++ w₂) = wordInv w₂ ++ wordInv w₁ := by simp [wordInv]
lemma wordInv_length {r : ℕ} (w : FaceWord r) : (wordInv w).length = w.length := by simp [wordInv]
lemma wordInv_involutive {r : ℕ} (w : FaceWord r) : wordInv (wordInv w) = w := by
  induction w with | nil => rfl | cons l w ih => rw [wordInv_cons, wordInv_append, ih]; simp [wordInv]

lemma wordEval_wordInv {G : Type*} [Group G] {r : ℕ} (U : Fin r → G) (w : FaceWord r) :
    wordEval U (wordInv w) = (wordEval U w)⁻¹ := by
  induction w with
  | nil => simp
  | cons l w ih =>
    rw [wordInv_cons, wordEval_append, ih, wordEval_singleton, wordEval_cons, mul_inv_rev]
    congr 1; rcases l with ⟨c, b⟩; cases b <;> simp [stepEval]

/-- Number of occurrences (positive or negative) of face `c` in `w`. -/
def wordCount {r : ℕ} (c : Fin r) (w : FaceWord r) : ℕ := w.countP (fun l => decide (l.1 = c))
@[simp] lemma wordCount_nil {r : ℕ} (c : Fin r) : wordCount c ([] : FaceWord r) = 0 := rfl
lemma wordCount_cons {r : ℕ} (c : Fin r) (l : Fin r × Bool) (w : FaceWord r) :
    wordCount c (l :: w) = (if l.1 = c then 1 else 0) + wordCount c w := by
  unfold wordCount; simp only [List.countP_cons]; by_cases h : l.1 = c <;> simp [h, add_comm]
lemma wordCount_append {r : ℕ} (c : Fin r) (w₁ w₂ : FaceWord r) : wordCount c (w₁ ++ w₂) = wordCount c w₁ + wordCount c w₂ := List.countP_append
lemma wordCount_le_length {r : ℕ} (c : Fin r) (w : FaceWord r) : wordCount c w ≤ w.length := List.countP_le_length

lemma wordCount_eq_card_fin {r : ℕ} (c : Fin r) (w : FaceWord r) :
    wordCount c w = (Finset.univ.filter fun p : Fin w.length => (w[p]).1 = c).card := by
  induction w with
  | nil => simp
  | cons l w ih =>
    rw [wordCount_cons, ih, Finset.card_filter, Finset.card_filter]
    change (if l.1 = c then 1 else 0) + ∑ a : Fin w.length, (if (w[a]).1 = c then 1 else 0) =
      ∑ p : Fin (w.length + 1), (if ((l :: w)[p]).1 = c then 1 else 0)
    rw [Fin.sum_univ_succ]; rfl

/-- Net algebraic winding number of `w` around face `c`. -/
def wordWinding {r : ℕ} (c : Fin r) (w : FaceWord r) : ℤ := (w.map fun l => if l.1 = c then (if l.2 then (1 : ℤ) else -1) else 0).sum
@[simp] lemma wordWinding_nil {r : ℕ} (c : Fin r) : wordWinding c ([] : FaceWord r) = 0 := rfl
lemma wordWinding_cons {r : ℕ} (c : Fin r) (l : Fin r × Bool) (w : FaceWord r) : wordWinding c (l :: w) = (if l.1 = c then (if l.2 then 1 else -1) else 0) + wordWinding c w := rfl
lemma wordWinding_append {r : ℕ} (c : Fin r) (w₁ w₂ : FaceWord r) : wordWinding c (w₁ ++ w₂) = wordWinding c w₁ + wordWinding c w₂ := by simp [wordWinding]

/-- Total area weight `∑_{l ∈ w} t(l.1)` of a face word `w` under face areas `t : Fin r → ℝ`. -/
def wordArea {r : ℕ} (w : FaceWord r) (t : Fin r → ℝ) : ℝ := (w.map fun l => t l.1).sum
@[simp] lemma wordArea_nil {r : ℕ} (t : Fin r → ℝ) : wordArea ([] : FaceWord r) t = 0 := rfl
lemma wordArea_cons {r : ℕ} (l : Fin r × Bool) (w : FaceWord r) (t : Fin r → ℝ) : wordArea (l :: w) t = t l.1 + wordArea w t := rfl
lemma wordArea_append {r : ℕ} (w₁ w₂ : FaceWord r) (t : Fin r → ℝ) : wordArea (w₁ ++ w₂) t = wordArea w₁ t + wordArea w₂ t := by simp [wordArea]
lemma wordArea_smul {r : ℕ} (w : FaceWord r) (a : ℝ) (t : Fin r → ℝ) : wordArea w (a • t) = a * wordArea w t := by
  induction w with | nil => simp | cons l w ih => simp only [wordArea_cons, Pi.smul_apply, smul_eq_mul, ih]; ring

lemma wordArea_eq_sum_count {r : ℕ} (w : FaceWord r) (t : Fin r → ℝ) :
    wordArea w t = ∑ c : Fin r, (wordCount c w : ℝ) * t c := by
  induction w with
  | nil => simp
  | cons l w ih =>
    rw [wordArea_cons, ih]
    have hstep : ∑ c : Fin r, (wordCount c (l :: w) : ℝ) * t c =
        t l.1 + ∑ c : Fin r, (wordCount c w : ℝ) * t c := by
      simp_rw [wordCount_cons, Nat.cast_add, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single l.1]
      · simp
      · intro c _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact hstep.symm

lemma wordArea_wordInv {r : ℕ} (w : FaceWord r) (t : Fin r → ℝ) :
    wordArea (wordInv w) t = wordArea w t := by
  induction w with
  | nil => simp
  | cons l w ih =>
    rw [wordInv_cons, wordArea_append, ih, wordArea_cons, wordArea_cons, wordArea_nil, add_zero, add_comm]

/-! ### 2. Exact Cyclic Word Splitting and Merging Combinatorics -/

/-- Sign of a Fierz contraction between two occurrences with orientations `b₁, b₂`:
`-1` for same orientation `(+, +)` or `(-, -)` and `+1` for opposite orientation `(+, -)` or `(-, +)`. -/
def splitSign (b₁ b₂ : Bool) : ℤ :=
  if b₁ = b₂ then -1 else 1

@[simp] lemma splitSign_symm (b₁ b₂ : Bool) : splitSign b₁ b₂ = splitSign b₂ b₁ := by
  cases b₁ <;> cases b₂ <;> rfl

@[simp] lemma splitSign_not (b₁ b₂ : Bool) : splitSign (!b₁) (!b₂) = splitSign b₁ b₂ := by
  cases b₁ <;> cases b₂ <;> rfl

lemma abs_splitSign (b₁ b₂ : Bool) : |(splitSign b₁ b₂ : ℝ)| = 1 := by
  cases b₁ <;> cases b₂ <;> simp [splitSign]

/-- Left cyclic factor when splitting `w` at positions `p < q`. -/
def splitWordLeft {r : ℕ} (w : FaceWord r) (p q : Fin w.length) : FaceWord r :=
  let mid := (w.drop (p.1 + 1)).take (q.1 - p.1 - 1)
  if (w[p]).2 = (w[q]).2 then w[p] :: mid else mid

/-- Right cyclic factor when splitting `w` at positions `p < q`. -/
def splitWordRight {r : ℕ} (w : FaceWord r) (p q : Fin w.length) : FaceWord r :=
  let pre := w.take p.1
  let post := w.drop (q.1 + 1)
  if (w[p]).2 = (w[q]).2 then w[q] :: (post ++ pre) else post ++ pre

lemma list_split_two {α : Type*} (w : List α) {p q : Fin w.length} (hpq : p < q) :
    w = w.take p.1 ++ [w[p]] ++ (w.drop (p.1 + 1)).take (q.1 - p.1 - 1) ++ [w[q]] ++ w.drop (q.1 + 1) := by
  have hp : p.1 < w.length := p.2
  have hq : q.1 < w.length := q.2
  have hlt : p.1 < q.1 := hpq
  have h1 : w = w.take p.1 ++ w[p.1] :: w.drop (p.1 + 1) := by
    have htk := List.take_append_drop p.1 w
    have hdr : w.drop p.1 = w[p.1] :: w.drop (p.1 + 1) := List.drop_eq_getElem_cons hp
    rw [← hdr, htk]
  have hq' : q.1 - p.1 - 1 < (w.drop (p.1 + 1)).length := by simp; omega
  have h2 : w.drop (p.1 + 1) =
      (w.drop (p.1 + 1)).take (q.1 - p.1 - 1) ++
        (w.drop (p.1 + 1))[q.1 - p.1 - 1] :: (w.drop (p.1 + 1)).drop (q.1 - p.1 - 1 + 1) := by
    have htk := List.take_append_drop (q.1 - p.1 - 1) (w.drop (p.1 + 1))
    have hdr := List.drop_eq_getElem_cons hq'
    rw [← hdr, htk]
  have hget : (w.drop (p.1 + 1))[q.1 - p.1 - 1] = w[q] := by
    rw [List.getElem_drop]; congr 1; omega
  have hdrop : (w.drop (p.1 + 1)).drop (q.1 - p.1 - 1 + 1) = w.drop (q.1 + 1) := by
    rw [List.drop_drop]; congr 1; omega
  rw [hget, hdrop] at h2
  have h1' : w = w.take p.1 ++ ([w[p]] ++ w.drop (p.1 + 1)) := h1
  have h2' : w.drop (p.1 + 1) =
      (w.drop (p.1 + 1)).take (q.1 - p.1 - 1) ++ ([w[q]] ++ w.drop (q.1 + 1)) := h2
  rw [h2'] at h1'
  simpa only [List.append_assoc] using h1'

lemma splitWordLeft_length_lt {r : ℕ} (w : FaceWord r) {p q : Fin w.length} (hpq : p < q) :
    (splitWordLeft w p q).length < w.length := by
  have hp : p.1 < w.length := p.2; have hq : q.1 < w.length := q.2; have hlt : p.1 < q.1 := hpq
  unfold splitWordLeft; split_ifs <;> simp <;> omega

lemma splitWordRight_length_lt {r : ℕ} (w : FaceWord r) {p q : Fin w.length} (hpq : p < q) :
    (splitWordRight w p q).length < w.length := by
  have hp : p.1 < w.length := p.2; have hq : q.1 < w.length := q.2; have hlt : p.1 < q.1 := hpq
  unfold splitWordRight; split_ifs <;> simp <;> omega

lemma splitWord_length_sum_le {r : ℕ} (w : FaceWord r) {p q : Fin w.length} (hpq : p < q) :
    (splitWordLeft w p q).length + (splitWordRight w p q).length ≤ w.length := by
  have hp : p.1 < w.length := p.2; have hq : q.1 < w.length := q.2; have hlt : p.1 < q.1 := hpq
  unfold splitWordLeft splitWordRight; split_ifs <;> simp <;> omega

/-- Cyclic merged word when merging `w₁` at `p` and `w₂` at `q`. -/
def mergeWord {r : ℕ} (w₁ w₂ : FaceWord r) (p : Fin w₁.length) (q : Fin w₂.length) : FaceWord r :=
  let rot₁ := w₁.drop (p.1 + 1) ++ w₁.take p.1
  let rot₂ := w₂.drop (q.1 + 1) ++ w₂.take q.1
  if (w₁[p]).2 = (w₂[q]).2 then (w₁[p] :: rot₁) ++ (w₂[q] :: rot₂) else rot₁ ++ rot₂

lemma mergeWord_length_le {r : ℕ} (w₁ w₂ : FaceWord r) (p : Fin w₁.length) (q : Fin w₂.length) :
    (mergeWord w₁ w₂ p q).length ≤ w₁.length + w₂.length := by
  have hp : p.1 < w₁.length := p.2; have hq : q.1 < w₂.length := q.2
  unfold mergeWord; split_ifs <;> simp <;> omega

/-! ### 3. Finite State Space `WordConfig r D` -/

/-- Total letter length of a list of face words. -/
def totalLen {r : ℕ} (ws : List (FaceWord r)) : ℕ :=
  (ws.map List.length).sum

@[simp] lemma totalLen_nil {r : ℕ} : totalLen ([] : List (FaceWord r)) = 0 := rfl

@[simp] lemma totalLen_cons {r : ℕ} (w : FaceWord r) (ws : List (FaceWord r)) :
    totalLen (w :: ws) = w.length + totalLen ws := rfl

lemma totalLen_append {r : ℕ} (ws₁ ws₂ : List (FaceWord r)) :
    totalLen (ws₁ ++ ws₂) = totalLen ws₁ + totalLen ws₂ := by
  simp [totalLen]

/-- Prepend a word `w` to `ws` only if `w` is nonempty (dropping empty words since `τ([]) = 1`). -/
def consNonempty {r : ℕ} (w : FaceWord r) (ws : List (FaceWord r)) : List (FaceWord r) :=
  if w = [] then ws else w :: ws

lemma totalLen_consNonempty {r : ℕ} (w : FaceWord r) (ws : List (FaceWord r)) :
    totalLen (consNonempty w ws) = w.length + totalLen ws := by
  unfold consNonempty; split_ifs with hw
  · subst hw; simp
  · simp

lemma mem_consNonempty_ne_nil {r : ℕ} {w : FaceWord r} {ws : List (FaceWord r)}
    (hws : ∀ u ∈ ws, u ≠ []) : ∀ u ∈ consNonempty w ws, u ≠ [] := by
  unfold consNonempty; split_ifs with hw
  · exact hws
  · intro u hu; rcases List.mem_cons.mp hu with rfl | hu; exacts [hw, hws u hu]

/-- Finite state space of lists of nonempty face words over `Fin r` of total length at most `D`. -/
@[ext]
structure WordConfig (r D : ℕ) where
  words : List (FaceWord r)
  nonempty : ∀ w ∈ words, w ≠ []
  len_le : totalLen words ≤ D
  deriving DecidableEq

/-- Canonical `WordConfig` obtained from an arbitrary list of face words by dropping empty words. -/
def configOfList {r : ℕ} (ws : List (FaceWord r)) : WordConfig r (totalLen ws) where
  words := ws.filter (fun w => !w.isEmpty)
  nonempty := by
    intro w hw
    have h := (List.mem_filter.mp hw).2
    cases w with
    | nil => simp at h
    | cons _ _ => exact List.cons_ne_nil _ _
  len_le := by
    induction ws with
    | nil => simp
    | cons w ws ih =>
      simp only [List.filter_cons, totalLen_cons]
      cases w with
      | nil => simp; exact ih
      | cons a w => simp only [List.isEmpty_cons, Bool.not_false, ↓reduceIte, totalLen_cons]; omega

/-- Single-word configuration of length `w.length`. -/
def singleWordConfig {r : ℕ} (w : FaceWord r) : WordConfig r w.length :=
  { words := if w = [] then [] else [w]
    nonempty := by
      intro u hu; split_ifs at hu with hw
      · simp at hu
      · rw [List.mem_singleton.mp hu]; exact hw
    len_le := by split_ifs <;> simp [totalLen] }

/-- Pair-of-words configuration of total length `w₁.length + w₂.length`. -/
def pairWordConfig {r : ℕ} (w₁ w₂ : FaceWord r) : WordConfig r (w₁.length + w₂.length) :=
  { words := consNonempty w₁ (consNonempty w₂ [])
    nonempty := mem_consNonempty_ne_nil (mem_consNonempty_ne_nil (by simp))
    len_le := by rw [totalLen_consNonempty, totalLen_consNonempty, totalLen_nil]; omega }

/-- Lift a `WordConfig r D` into `WordConfig r D'` for `D ≤ D'`. -/
def WordConfig.weaken {r D D' : ℕ} (h : D ≤ D') (W : WordConfig r D) : WordConfig r D' where
  words := W.words
  nonempty := W.nonempty
  len_le := le_trans W.len_le h

lemma WordConfig.words_length_le {r D : ℕ} (W : WordConfig r D) : W.words.length ≤ D := by
  have h1 : W.words.length ≤ totalLen W.words := by
    have haux : ∀ ws : List (FaceWord r), (∀ w ∈ ws, w ≠ []) → ws.length ≤ totalLen ws := by
      intro ws hne
      induction ws with
      | nil => simp
      | cons w ws ih =>
        have hw : 1 ≤ w.length := List.length_pos_of_ne_nil (hne w List.mem_cons_self)
        have htl := ih fun u hu => hne u (List.mem_cons_of_mem _ hu)
        simp only [List.length_cons, totalLen_cons]; omega
    exact haux W.words W.nonempty
  exact le_trans h1 W.len_le

lemma WordConfig.word_length_le {r D : ℕ} (W : WordConfig r D) (i : Fin W.words.length) :
    (W.words[i]).length ≤ D := by
  have h1 : (W.words[i]).length ≤ totalLen W.words := by
    have hmem : (W.words[i]).length ∈ W.words.map List.length :=
      List.mem_map_of_mem (List.getElem_mem i.2)
    exact List.le_sum_of_mem hmem
  exact le_trans h1 W.len_le

private lemma finite_boundedWord (r D : ℕ) : Finite { w : FaceWord r // w.length ≤ D } := by
  let f : { w : FaceWord r // w.length ≤ D } → List.Vector (Option (Fin r × Bool)) D :=
    fun w => ⟨List.ofFn (fun i : Fin D => w.1[i.1]?), by simp⟩
  refine Finite.of_injective f fun a b h => Subtype.ext ?_
  have hfn : ∀ i : Fin D, a.1[i.1]? = b.1[i.1]? := fun i => by
    have h1 := congrArg (fun v : List.Vector (Option (Fin r × Bool)) D => v.1[i.1]?) h
    simpa [f] using h1
  refine List.ext_getElem? fun i => ?_
  by_cases hi : i < D
  · exact hfn ⟨i, hi⟩
  · rw [List.getElem?_eq_none (by have := a.2; omega), List.getElem?_eq_none (by have := b.2; omega)]

instance finite_wordConfig (r D : ℕ) : Finite (WordConfig r D) := by
  have : Finite { w : FaceWord r // w.length ≤ D } := finite_boundedWord r D
  let f : WordConfig r D → List.Vector (Option { w : FaceWord r // w.length ≤ D }) D :=
    fun W => ⟨List.ofFn (fun i : Fin D => if h : i.1 < W.words.length then
      some ⟨W.words[i.1], W.word_length_le ⟨i.1, h⟩⟩ else none), by simp⟩
  refine Finite.of_injective f fun A B h => WordConfig.ext ?_
  have hfn : ∀ i : Fin D, (if hi : i.1 < A.words.length then some A.words[i.1] else none) =
      (if hi : i.1 < B.words.length then some B.words[i.1] else none) := fun i => by
    have h1 := congrArg (fun v : List.Vector (Option { w : FaceWord r // w.length ≤ D }) D =>
      (v.1[i.1]?).join.map Subtype.val) h
    simpa [f] using h1
  refine List.ext_getElem? fun i => ?_
  by_cases hi : i < D
  · have hA : A.words[i]? = if h : i < A.words.length then some A.words[i] else none := by
      split_ifs with h <;> [exact List.getElem?_eq_getElem h; exact List.getElem?_eq_none (by omega)]
    have hB : B.words[i]? = if h : i < B.words.length then some B.words[i] else none := by
      split_ifs with h <;> [exact List.getElem?_eq_getElem h; exact List.getElem?_eq_none (by omega)]
    rw [hA, hB]; exact hfn ⟨i, hi⟩
  · rw [List.getElem?_eq_none (by have := A.words_length_le; omega),
      List.getElem?_eq_none (by have := B.words_length_le; omega)]

noncomputable instance fintype_wordConfig (r D : ℕ) : Fintype (WordConfig r D) :=
  Fintype.ofFinite (WordConfig r D)

private lemma totalLen_eraseIdx {r : ℕ} (ws : List (FaceWord r)) (idx : Fin ws.length) :
    (ws[idx]).length + totalLen (ws.eraseIdx idx.1) = totalLen ws := by
  induction ws with
  | nil => exact Fin.elim0 idx
  | cons w ws ih =>
    rcases idx with ⟨k, hk⟩
    cases k with
    | zero => simp [totalLen_cons]
    | succ k =>
      have hk' : k < ws.length := by simp at hk; omega
      have hrec := ih ⟨k, hk'⟩
      have hget : (w :: ws)[k + 1]'hk = ws[k]'hk' := List.getElem_cons_succ w ws k hk
      change ((w :: ws)[k + 1]'hk).length + totalLen ((w :: ws).eraseIdx (k + 1)) = totalLen (w :: ws)
      rw [hget, List.eraseIdx_cons_succ, totalLen_cons, totalLen_cons]
      have hrec' : (ws[k]'hk').length + totalLen (ws.eraseIdx k) = totalLen ws := hrec
      omega

private lemma mem_eraseIdx_ne_nil {r : ℕ} {ws : List (FaceWord r)}
    (hws : ∀ u ∈ ws, u ≠ []) (k : ℕ) : ∀ u ∈ ws.eraseIdx k, u ≠ [] :=
  fun u hu => hws u (List.mem_of_mem_eraseIdx hu)

/-- Configuration obtained by splitting word `idx` of `W` at positions `p < q`. -/
def splitConfig {r D : ℕ} (W : WordConfig r D) (idx : Fin W.words.length)
    (p q : Fin (W.words[idx]).length) (hpq : p < q) : WordConfig r D where
  words := consNonempty (splitWordLeft (W.words[idx]) p q)
    (consNonempty (splitWordRight (W.words[idx]) p q) (W.words.eraseIdx idx.1))
  nonempty := mem_consNonempty_ne_nil (mem_consNonempty_ne_nil (mem_eraseIdx_ne_nil W.nonempty idx.1))
  len_le := by
    rw [totalLen_consNonempty, totalLen_consNonempty]
    have hsum := splitWord_length_sum_le (W.words[idx]) hpq
    have her := totalLen_eraseIdx W.words idx
    have hle := W.len_le
    omega

/-- Configuration obtained by erasing two distinct indices `i ≠ j` from `ws`. -/
def eraseTwoIdx {α : Type*} (ws : List α) (i j : Fin ws.length) : List α :=
  if i.1 < j.1 then (ws.eraseIdx j.1).eraseIdx i.1 else (ws.eraseIdx i.1).eraseIdx j.1

lemma totalLen_eraseTwoIdx {r : ℕ} (ws : List (FaceWord r)) {i j : Fin ws.length} (hij : i ≠ j) :
    (ws[i]).length + (ws[j]).length + totalLen (eraseTwoIdx ws i j) = totalLen ws := by
  unfold eraseTwoIdx
  split_ifs with hlt
  · have hi_lt : i.1 < (ws.eraseIdx j.1).length := by rw [List.length_eraseIdx_of_lt j.2]; omega
    have h1 : ((ws.eraseIdx j.1)[i.1]'hi_lt).length + totalLen ((ws.eraseIdx j.1).eraseIdx i.1) = totalLen (ws.eraseIdx j.1) :=
      totalLen_eraseIdx (ws.eraseIdx j.1) ⟨i.1, hi_lt⟩
    have hget : (ws.eraseIdx j.1)[i.1]'hi_lt = ws[i] := List.getElem_eraseIdx_of_lt hi_lt hlt
    have h2 := totalLen_eraseIdx ws j
    rw [hget] at h1; omega
  · have hji : j.1 < i.1 := by have : i.1 ≠ j.1 := fun h => hij (Fin.ext h); omega
    have hj_lt : j.1 < (ws.eraseIdx i.1).length := by rw [List.length_eraseIdx_of_lt i.2]; omega
    have h1 : ((ws.eraseIdx i.1)[j.1]'hj_lt).length + totalLen ((ws.eraseIdx i.1).eraseIdx j.1) = totalLen (ws.eraseIdx i.1) :=
      totalLen_eraseIdx (ws.eraseIdx i.1) ⟨j.1, hj_lt⟩
    have hget : (ws.eraseIdx i.1)[j.1]'hj_lt = ws[j] := List.getElem_eraseIdx_of_lt hj_lt hji
    have h2 := totalLen_eraseIdx ws i
    rw [hget] at h1; omega

/-- Configuration obtained by merging distinct words `i ≠ j` of `W` at positions `p` and `q`. -/
def mergeConfig {r D : ℕ} (W : WordConfig r D) {i j : Fin W.words.length} (hij : i ≠ j)
    (p : Fin (W.words[i]).length) (q : Fin (W.words[j]).length) : WordConfig r D where
  words := consNonempty (mergeWord (W.words[i]) (W.words[j]) p q) (eraseTwoIdx W.words i j)
  nonempty := mem_consNonempty_ne_nil (by
    unfold eraseTwoIdx; split_ifs <;> exact mem_eraseIdx_ne_nil (mem_eraseIdx_ne_nil W.nonempty _) _)
  len_le := by
    rw [totalLen_consNonempty]
    have hm := mergeWord_length_le (W.words[i]) (W.words[j]) p q
    have her := totalLen_eraseTwoIdx W.words hij
    have hle := W.len_le
    omega

/-! ### 4. Planar Splitting Generator `planarSplitGen` and Non-Planar Merge Operator `nonPlanarMergeOp` -/

/-- Exact finite-dimensional linear planar splitting generator for face `c : Fin r` on `WordConfig r D → ℂ`. -/
def planarSplitGen {r D : ℕ} (c : Fin r) (v : WordConfig r D → ℂ) (W : WordConfig r D) : ℂ :=
  ∑ idx : Fin W.words.length,
    (-((wordCount c (W.words[idx]) : ℂ) / 2) * v W +
      ∑ p : Fin (W.words[idx]).length, ∑ q : Fin (W.words[idx]).length,
        if h : p < q ∧ ((W.words[idx])[p]).1 = c ∧ ((W.words[idx])[q]).1 = c then
          (splitSign ((W.words[idx])[p]).2 ((W.words[idx])[q]).2 : ℂ) * v (splitConfig W idx p q h.1)
        else 0)

/-- Exact finite-dimensional linear non-planar `O(1 / N²)` genus-merging operator for face `c : Fin r`. -/
def nonPlanarMergeOp {r D : ℕ} (c : Fin r) (v : WordConfig r D → ℂ) (W : WordConfig r D) : ℂ :=
  ∑ i : Fin W.words.length, ∑ j : Fin W.words.length,
    if hij : i ≠ j then
      ∑ p : Fin (W.words[i]).length, ∑ q : Fin (W.words[j]).length,
        if ((W.words[i])[p]).1 = c ∧ ((W.words[j])[q]).1 = c then
          ((splitSign ((W.words[i])[p]).2 ((W.words[j])[q]).2 : ℂ) / 2) * v (mergeConfig W hij p q)
        else 0
    else 0

lemma planarSplitGen_sub {r D : ℕ} (c : Fin r) (u v : WordConfig r D → ℂ) (W : WordConfig r D) :
    planarSplitGen c (fun W' => u W' - v W') W = planarSplitGen c u W - planarSplitGen c v W := by
  unfold planarSplitGen
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun idx _ => ?_
  have h2 : ∑ p : Fin (W.words[idx]).length, ∑ q : Fin (W.words[idx]).length,
        (if h : p < q ∧ ((W.words[idx])[p]).1 = c ∧ ((W.words[idx])[q]).1 = c then
          (splitSign ((W.words[idx])[p]).2 ((W.words[idx])[q]).2 : ℂ) * (u (splitConfig W idx p q h.1) - v (splitConfig W idx p q h.1))
        else 0) =
      (∑ p : Fin (W.words[idx]).length, ∑ q : Fin (W.words[idx]).length,
        if h : p < q ∧ ((W.words[idx])[p]).1 = c ∧ ((W.words[idx])[q]).1 = c then
          (splitSign ((W.words[idx])[p]).2 ((W.words[idx])[q]).2 : ℂ) * u (splitConfig W idx p q h.1)
        else 0) -
      (∑ p : Fin (W.words[idx]).length, ∑ q : Fin (W.words[idx]).length,
        if h : p < q ∧ ((W.words[idx])[p]).1 = c ∧ ((W.words[idx])[q]).1 = c then
          (splitSign ((W.words[idx])[p]).2 ((W.words[idx])[q]).2 : ℂ) * v (splitConfig W idx p q h.1)
        else 0) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> ring
  rw [h2]; ring

lemma nonPlanarMergeOp_add {r D : ℕ} (c : Fin r) (u v : WordConfig r D → ℂ) (W : WordConfig r D) :
    nonPlanarMergeOp c (fun W' => u W' + v W') W = nonPlanarMergeOp c u W + nonPlanarMergeOp c v W := by
  unfold nonPlanarMergeOp
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hij
  · rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> ring
  · simp

lemma sum_wordLength_eq_totalLen {r : ℕ} (ws : List (FaceWord r)) :
    ∑ i : Fin ws.length, (ws[i]).length = totalLen ws := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    change ∑ i : Fin (ws.length + 1), ((w :: ws)[i]).length = w.length + totalLen ws
    rw [Fin.sum_univ_succ]
    exact congrArg (w.length + ·) ih

lemma norm_planarSplitGen_le {r D : ℕ} (c : Fin r) (v : WordConfig r D → ℂ) (W : WordConfig r D)
    {M : ℝ} (hM : 0 ≤ M) (hv : ∀ W', ‖v W'‖ ≤ M) :
    ‖planarSplitGen c v W‖ ≤ ((D : ℝ) ^ 2 + (D : ℝ)) * M := by
  unfold planarSplitGen
  refine (norm_sum_le _ _).trans ?_
  have hterm (idx : Fin W.words.length) :
      ‖-((wordCount c (W.words[idx]) : ℂ) / 2) * v W +
        ∑ p : Fin (W.words[idx]).length, ∑ q : Fin (W.words[idx]).length,
          if h : p < q ∧ ((W.words[idx])[p]).1 = c ∧ ((W.words[idx])[q]).1 = c then
            (splitSign ((W.words[idx])[p]).2 ((W.words[idx])[q]).2 : ℂ) * v (splitConfig W idx p q h.1)
          else 0‖ ≤ (((W.words[idx]).length : ℝ) + ((W.words[idx]).length : ℝ) ^ 2) * M := by
    set w := W.words[idx]
    have h1 : ‖-((wordCount c w : ℂ) / 2) * v W‖ ≤ (w.length : ℝ) * M := by
      rw [norm_mul, norm_neg, norm_div, Complex.norm_natCast, Complex.norm_ofNat]
      have hcnt : (wordCount c w : ℝ) / 2 ≤ (w.length : ℝ) := by
        have hle : (wordCount c w : ℝ) ≤ (w.length : ℝ) := by exact_mod_cast wordCount_le_length c w
        linarith
      exact mul_le_mul hcnt (hv W) (norm_nonneg _) (by positivity)
    have h2 : ‖∑ p : Fin w.length, ∑ q : Fin w.length,
          if h : p < q ∧ (w[p]).1 = c ∧ (w[q]).1 = c then
            (splitSign (w[p]).2 (w[q]).2 : ℂ) * v (splitConfig W idx p q h.1)
          else 0‖ ≤ (w.length : ℝ) ^ 2 * M := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ p : Fin w.length, ‖∑ q : Fin w.length, _‖
          ≤ ∑ p : Fin w.length, ∑ q : Fin w.length, M := Finset.sum_le_sum fun p _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => by
              split_ifs with h
              · rw [norm_mul, Complex.norm_intCast, abs_splitSign, one_mul]; exact hv _
              · simpa using hM)
        _ = (w.length : ℝ) ^ 2 * M := by simp [sq, mul_assoc]
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  refine (Finset.sum_le_sum fun idx _ => hterm idx).trans ?_
  have hsum_len : ∑ idx : Fin W.words.length, ((W.words[idx]).length : ℝ) ≤ (D : ℝ) := by
    have h1 : ∑ idx : Fin W.words.length, (W.words[idx]).length ≤ D := by
      rw [sum_wordLength_eq_totalLen]; exact W.len_le
    exact_mod_cast h1
  have hsum_sq : ∑ idx : Fin W.words.length, ((W.words[idx]).length : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 := by
    have hle (idx : Fin W.words.length) : ((W.words[idx]).length : ℝ) ^ 2 ≤ ((W.words[idx]).length : ℝ) * (D : ℝ) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast W.word_length_le idx) (by positivity)
    calc ∑ idx : Fin W.words.length, ((W.words[idx]).length : ℝ) ^ 2
        ≤ ∑ idx : Fin W.words.length, ((W.words[idx]).length : ℝ) * (D : ℝ) := Finset.sum_le_sum fun i _ => hle i
      _ = (∑ idx : Fin W.words.length, ((W.words[idx]).length : ℝ)) * (D : ℝ) := (Finset.sum_mul _ _ _).symm
      _ ≤ (D : ℝ) * (D : ℝ) := mul_le_mul_of_nonneg_right hsum_len (by positivity)
      _ = (D : ℝ) ^ 2 := (sq _).symm
  rw [← Finset.sum_mul, Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_right (by linarith) hM

lemma norm_nonPlanarMergeOp_le {r D : ℕ} (c : Fin r) (v : WordConfig r D → ℂ) (W : WordConfig r D)
    {M : ℝ} (hM : 0 ≤ M) (hv : ∀ W', ‖v W'‖ ≤ M) :
    ‖nonPlanarMergeOp c v W‖ ≤ ((D : ℝ) ^ 2 / 2) * M := by
  unfold nonPlanarMergeOp
  refine (norm_sum_le _ _).trans ?_
  have hsum_len : ∑ i : Fin W.words.length, ((W.words[i]).length : ℝ) ≤ (D : ℝ) := by
    have h1 : ∑ i : Fin W.words.length, (W.words[i]).length ≤ D := by
      rw [sum_wordLength_eq_totalLen]; exact W.len_le
    exact_mod_cast h1
  calc ∑ i : Fin W.words.length, ‖∑ j : Fin W.words.length, _‖
      ≤ ∑ i : Fin W.words.length, ∑ j : Fin W.words.length,
          ((W.words[i]).length : ℝ) * ((W.words[j]).length : ℝ) * (M / 2) := by
        refine Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        split_ifs with hij
        · refine (norm_sum_le _ _).trans ?_
          calc ∑ p : Fin (W.words[i]).length, ‖∑ q : Fin (W.words[j]).length, _‖
              ≤ ∑ p : Fin (W.words[i]).length, ∑ q : Fin (W.words[j]).length, (M / 2) :=
                Finset.sum_le_sum fun p _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => by
                  split_ifs
                  · rw [norm_mul, norm_div, Complex.norm_intCast, abs_splitSign, Complex.norm_ofNat]
                    have := hv (mergeConfig W hij p q); linarith
                  · rw [norm_zero]; positivity)
            _ = ((W.words[i]).length : ℝ) * ((W.words[j]).length : ℝ) * (M / 2) := by simp [mul_assoc]
        · rw [norm_zero]; positivity
    _ = (∑ i : Fin W.words.length, ((W.words[i]).length : ℝ)) *
          (∑ j : Fin W.words.length, ((W.words[j]).length : ℝ)) * (M / 2) := by
        simp_rw [← Finset.sum_mul, ← Finset.mul_sum]; rw [← Finset.sum_mul]
    _ ≤ (D : ℝ) * (D : ℝ) * (M / 2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul hsum_len hsum_len (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)) (by positivity)
    _ = ((D : ℝ) ^ 2 / 2) * M := by ring

lemma list_prod_consNonempty {r : ℕ} {f : FaceWord r → ℂ} (hf0 : f [] = 1)
    (w : FaceWord r) (ws : List (FaceWord r)) :
    ((consNonempty w ws).map f).prod = f w * (ws.map f).prod := by
  unfold consNonempty; split_ifs with hw
  · subst hw; rw [hf0, one_mul]
  · simp

lemma list_prod_eraseIdx_mul {α : Type*} (ws : List α) (idx : Fin ws.length) (f : α → ℂ) :
    f (ws[idx]) * ((ws.eraseIdx idx.1).map f).prod = (ws.map f).prod := by
  induction ws with
  | nil => exact Fin.elim0 idx
  | cons w ws ih =>
    rcases idx with ⟨k, hk⟩; cases k with
    | zero => simp
    | succ k =>
      have hk' : k < ws.length := by simp at hk; omega
      have hrec : f (ws[k]'hk') * ((ws.eraseIdx k).map f).prod = (ws.map f).prod := ih ⟨k, hk'⟩
      change f (ws[k]'hk') * (f w * ((ws.eraseIdx k).map f).prod) = f w * (ws.map f).prod
      rw [← mul_assoc, mul_comm (f (ws[k]'hk')) (f w), mul_assoc, hrec]

lemma hasDerivAt_list_map_prod {α : Type*} (ws : List α) (f f' : α → ℝ → ℂ) {t : ℝ}
    (hd : ∀ a ∈ ws, HasDerivAt (f a) (f' a t) t) :
    HasDerivAt (fun x => (ws.map fun a => f a x).prod)
      (∑ i : Fin ws.length, f' (ws[i]) t * ((ws.eraseIdx i.1).map fun a => f a t).prod) t := by
  induction ws with
  | nil => simpa using hasDerivAt_const t (1 : ℂ)
  | cons a ws ih =>
    simp only [List.map_cons, List.prod_cons]
    refine ((hd a List.mem_cons_self).fun_mul (ih fun b hb => hd b (List.mem_cons_of_mem _ hb))).congr_deriv ?_
    change _ = ∑ i : Fin (ws.length + 1), _; rw [Fin.sum_univ_succ]; congr 1
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    change _ = f' ws[i] t * (f a t * ((ws.eraseIdx i.1).map fun b => f b t).prod); ring

end WordAlgebra

end SymmetryPhysics.YangMills2D.LevyMasterField
