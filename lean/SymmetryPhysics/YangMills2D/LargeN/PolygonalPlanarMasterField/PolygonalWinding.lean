/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Polygonal Winding Numbers and Exact Segment-Crossing Calculus

Provides the elementary 2D Euclidean primitives and exact half-open horizontal East-ray winding
number (`segWind`, `walkWind`) for arbitrary finite polygonal walks in `ℝ²`:

1. **2D Vector and Segment Primitives:** `sub2`, `add2`, `smul2`, `cross2`, `dot2`, `segPos`,
   `closedSeg`, `openSeg`, `IsClosedSegWalk`, `shoelaceArea`, and exact closed-walk telescoping.
2. **Exact Half-Open Ray-Crossing Number (`segWind`, `walkWind`):**
   - exact orientation-reversal negation `segWind b a p = -segWind a b p`;
   - vanishing to the right of all segments (`walkWind_eq_zero_of_lt_x`);
   - **Fundamental Segment-Crossing Lemma** (disjoint case `segWind_sub_of_disjoint` and transverse
     right-to-left crossing jump `segWind_sub_of_cross_rtl`);
   - exact local constancy `walkWind_eq_of_disjoint_seg` along any segment missing the walk.
-/

namespace SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

open scoped BigOperators

noncomputable section

/-! ### 1. 2D Vector and Segment Primitives -/

/-- Difference of two vectors in `ℝ²`. -/
def sub2 (a b : ℝ × ℝ) : ℝ × ℝ := (a.1 - b.1, a.2 - b.2)

/-- Sum of two vectors in `ℝ²`. -/
def add2 (a b : ℝ × ℝ) : ℝ × ℝ := (a.1 + b.1, a.2 + b.2)

/-- Scalar multiplication in `ℝ²`. -/
def smul2 (c : ℝ) (v : ℝ × ℝ) : ℝ × ℝ := (c * v.1, c * v.2)

/-- 2D signed cross product (determinant) `u₁ v₂ - u₂ v₁`. -/
def cross2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- 2D dot product `u₁ v₁ + u₂ v₂`. -/
def dot2 (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

/-- Linear parametrization `(1 - t) a + t b` of the segment from `a` to `b`. -/
def segPos (a b : ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  ((1 - t) * a.1 + t * b.1, (1 - t) * a.2 + t * b.2)

/-- Closed straight line segment `[a, b]` in `ℝ²`. -/
def closedSeg (a b : ℝ × ℝ) : Set (ℝ × ℝ) :=
  { q : ℝ × ℝ | ∃ t ∈ Set.Icc (0 : ℝ) 1, segPos a b t = q }

/-- Open straight line segment `(a, b)` in `ℝ²`. -/
def openSeg (a b : ℝ × ℝ) : Set (ℝ × ℝ) :=
  { q : ℝ × ℝ | ∃ t ∈ Set.Ioo (0 : ℝ) 1, segPos a b t = q }

lemma cross2_anticomm (u v : ℝ × ℝ) : cross2 u v = -cross2 v u := by unfold cross2; ring

lemma cross2_sub2_rev (a b p : ℝ × ℝ) :
    cross2 (sub2 a b) (sub2 p b) = -cross2 (sub2 b a) (sub2 p a) := by
  unfold cross2 sub2; ring

lemma segPos_zero (a b : ℝ × ℝ) : segPos a b 0 = a := by simp [segPos]
lemma segPos_one (a b : ℝ × ℝ) : segPos a b 1 = b := by simp [segPos]

lemma segPos_symm (a b : ℝ × ℝ) (t : ℝ) : segPos b a (1 - t) = segPos a b t := by
  ext <;> simp [segPos] <;> ring

lemma closedSeg_symm (a b : ℝ × ℝ) : closedSeg b a = closedSeg a b := by
  ext q; constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by rw [segPos_symm]⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by rw [segPos_symm]⟩

lemma openSeg_symm (a b : ℝ × ℝ) : openSeg b a = openSeg a b := by
  ext q; constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by rw [segPos_symm]⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by rw [segPos_symm]⟩

lemma left_mem_closedSeg (a b : ℝ × ℝ) : a ∈ closedSeg a b :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, segPos_zero a b⟩

lemma right_mem_closedSeg (a b : ℝ × ℝ) : b ∈ closedSeg a b :=
  ⟨1, ⟨zero_le_one, le_rfl⟩, segPos_one a b⟩

lemma openSeg_subset_closedSeg (a b : ℝ × ℝ) : openSeg a b ⊆ closedSeg a b :=
  fun _ ⟨t, ht, h⟩ => ⟨t, Set.Ioo_subset_Icc_self ht, h⟩

lemma isCompact_closedSeg (a b : ℝ × ℝ) : IsCompact (closedSeg a b) := by
  have hcont : Continuous (segPos a b) := by unfold segPos; fun_prop
  exact isCompact_Icc.image hcont

lemma isClosed_closedSeg (a b : ℝ × ℝ) : IsClosed (closedSeg a b) :=
  (isCompact_closedSeg a b).isClosed

/-- Predicate that a list of directed segments forms a closed polygonal walk. -/
def IsClosedSegWalk (W : List ((ℝ × ℝ) × (ℝ × ℝ))) : Prop :=
  ∀ i : ℕ, (hi : i < W.length) →
    (W[i]'hi).2 = (W[(i + 1) % W.length]'(Nat.mod_lt _ (by omega))).1

/-- Signed shoelace area `(1 / 2) ∑_{(a, b) ∈ W} (a₁ b₂ - a₂ b₁)` of a polygonal walk. -/
def shoelaceArea (W : List ((ℝ × ℝ) × (ℝ × ℝ))) : ℝ :=
  (1 / 2 : ℝ) * (W.map fun s => cross2 s.1 s.2).sum

/-- Exact telescoping sum `∑ (f s.2 - f s.1) = 0` on any closed polygonal walk. -/
lemma sum_sub_eq_zero_of_isClosedSegWalk {G : Type*} [AddCommGroup G]
    {W : List ((ℝ × ℝ) × (ℝ × ℝ))} (hW : IsClosedSegWalk W) (f : ℝ × ℝ → G) :
    (W.map fun s => f s.2 - f s.1).sum = 0 := by
  by_cases hlen : W.length = 0
  · rw [List.length_eq_zero_iff.mp hlen]; simp
  · have hpos : 0 < W.length := Nat.pos_of_ne_zero hlen
    have hsum : ∀ (L : List G), L.sum = ∑ i : Fin L.length, L[i.1]'i.isLt := by
      intro L
      induction L with
      | nil => simp
      | cons x xs ih =>
        rw [List.sum_cons, ih]
        have h := (Fin.sum_univ_succ fun i : Fin (xs.length + 1) => (x :: xs)[i.1]'i.isLt).symm
        simpa only [List.length_cons, Fin.val_zero, List.getElem_cons_zero, Fin.val_succ,
          List.getElem_cons_succ] using h
    have hfin : (W.map fun s => f s.2 - f s.1).sum =
        ∑ i : Fin W.length, (f (W[i.1]'i.isLt).2 - f (W[i.1]'i.isLt).1) := by
      rw [hsum]
      refine Finset.sum_equiv (finCongr (List.length_map _)) (fun _ => by simp) fun i _ => ?_
      simp
    rw [hfin, Finset.sum_sub_distrib]
    have hshift : ∑ i : Fin W.length, f (W[i.1]'i.isLt).2 =
        ∑ i : Fin W.length, f (W[(i.1 + 1) % W.length]'(Nat.mod_lt _ hpos)).1 :=
      Finset.sum_congr rfl fun i _ => congrArg f (hW i.1 i.isLt)
    rw [hshift]
    let e : Fin W.length ≃ Fin W.length :=
      { toFun := fun i => ⟨(i.1 + 1) % W.length, Nat.mod_lt _ hpos⟩
        invFun := fun i => ⟨(i.1 + W.length - 1) % W.length, Nat.mod_lt _ hpos⟩
        left_inv := fun i => Fin.ext (by
          dsimp only
          by_cases h : i.1 + 1 < W.length
          · rw [Nat.mod_eq_of_lt h, show i.1 + 1 + W.length - 1 = i.1 + W.length by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
          · have heq : i.1 + 1 = W.length := by omega
            rw [heq, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : W.length - 1 < W.length)]
            omega)
        right_inv := fun i => Fin.ext (by
          dsimp only
          by_cases h0 : i.1 = 0
          · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : W.length - 1 < W.length),
              show W.length - 1 + 1 = W.length by omega, Nat.mod_self]
          · rw [show i.1 + W.length - 1 = (i.1 - 1) + W.length by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : i.1 - 1 < W.length),
              show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt i.isLt]) }
    have hbij : ∑ i : Fin W.length, f (W[(e i).1]'(e i).isLt).1 =
        ∑ i : Fin W.length, f (W[i.1]'i.isLt).1 :=
      Equiv.sum_comp e (fun i => f (W[i.1]'i.isLt).1)
    rw [show (∑ i : Fin W.length, f (W[(i.1 + 1) % W.length]'(Nat.mod_lt _ hpos)).1) =
        ∑ i : Fin W.length, f (W[(e i).1]'(e i).isLt).1 from rfl, hbij, sub_self]

/-! ### 2. Exact Half-Open Ray-Crossing Number and Affine Separation Helpers -/

/-- Exact signed horizontal East-ray crossing number of directed segment `a → b` with respect to
point `p` (half-open `y`-interval convention). -/
def segWind (a b p : ℝ × ℝ) : ℤ :=
  if a.2 ≤ p.2 ∧ p.2 < b.2 ∧ 0 < cross2 (sub2 b a) (sub2 p a) then 1
  else if b.2 ≤ p.2 ∧ p.2 < a.2 ∧ cross2 (sub2 b a) (sub2 p a) < 0 then -1
  else 0

/-- Total signed horizontal East-ray winding number of a polygonal walk `W` around `p`. -/
def walkWind (W : List ((ℝ × ℝ) × (ℝ × ℝ))) (p : ℝ × ℝ) : ℤ :=
  (W.map fun s => segWind s.1 s.2 p).sum

/-- Exact orientation-reversal negation of `segWind` (holds unconditionally for all `p ∈ ℝ²`). -/
theorem segWind_rev (a b p : ℝ × ℝ) : segWind b a p = -segWind a b p := by
  unfold segWind
  rw [cross2_sub2_rev]
  by_cases h1 : a.2 ≤ p.2 ∧ p.2 < b.2 ∧ 0 < cross2 (sub2 b a) (sub2 p a)
  · have h1' : a.2 ≤ p.2 ∧ p.2 < b.2 ∧ -cross2 (sub2 b a) (sub2 p a) < 0 :=
      ⟨h1.1, h1.2.1, by linarith [h1.2.2]⟩
    have hn : ¬ (b.2 ≤ p.2 ∧ p.2 < a.2 ∧ 0 < -cross2 (sub2 b a) (sub2 p a)) := by
      intro h; linarith [h1.1, h1.2.1, h.1, h.2.1]
    rw [if_neg hn, if_pos h1', if_pos h1]
  · by_cases h2 : b.2 ≤ p.2 ∧ p.2 < a.2 ∧ cross2 (sub2 b a) (sub2 p a) < 0
    · have h2' : b.2 ≤ p.2 ∧ p.2 < a.2 ∧ 0 < -cross2 (sub2 b a) (sub2 p a) :=
        ⟨h2.1, h2.2.1, by linarith [h2.2.2]⟩
      rw [if_pos h2', if_neg h1, if_pos h2]; rfl
    · have hn1 : ¬ (b.2 ≤ p.2 ∧ p.2 < a.2 ∧ 0 < -cross2 (sub2 b a) (sub2 p a)) :=
        fun h => h2 ⟨h.1, h.2.1, by linarith [h.2.2]⟩
      have hn2 : ¬ (a.2 ≤ p.2 ∧ p.2 < b.2 ∧ -cross2 (sub2 b a) (sub2 p a) < 0) :=
        fun h => h1 ⟨h.1, h.2.1, by linarith [h.2.2]⟩
      rw [if_neg hn1, if_neg hn2, if_neg h1, if_neg h2]; rfl

lemma segWind_eq_zero_of_lt_x {a b p : ℝ × ℝ} (ha : a.1 < p.1) (hb : b.1 < p.1) :
    segWind a b p = 0 := by
  unfold segWind
  have h1 : ¬ (a.2 ≤ p.2 ∧ p.2 < b.2 ∧ 0 < cross2 (sub2 b a) (sub2 p a)) := by
    rintro ⟨hlo, hhi, hc⟩; unfold cross2 sub2 at hc; nlinarith
  have h2 : ¬ (b.2 ≤ p.2 ∧ p.2 < a.2 ∧ cross2 (sub2 b a) (sub2 p a) < 0) := by
    rintro ⟨hlo, hhi, hc⟩; unfold cross2 sub2 at hc; nlinarith
  rw [if_neg h1, if_neg h2]

lemma walkWind_eq_zero_of_lt_x {W : List ((ℝ × ℝ) × (ℝ × ℝ))} {p : ℝ × ℝ}
    (h : ∀ s ∈ W, s.1.1 < p.1 ∧ s.2.1 < p.1) : walkWind W p = 0 := by
  unfold walkWind
  induction W with
  | nil => simp
  | cons s rest ih =>
    simp only [List.map_cons, List.sum_cons]
    have h1 := h s List.mem_cons_self
    rw [segWind_eq_zero_of_lt_x h1.1 h1.2, ih (fun t ht => h t (List.mem_cons_of_mem s ht)), add_zero]

/-- Horizontal coordinate `x(y)` along the line through `a` and `b` (for `a.2 ≠ b.2`). -/
def xLine (a b : ℝ × ℝ) (y : ℝ) : ℝ :=
  a.1 + (y - a.2) / (b.2 - a.2) * (b.1 - a.1)

lemma xLine_left (a b : ℝ × ℝ) : xLine a b a.2 = a.1 := by simp [xLine]

lemma xLine_right {a b : ℝ × ℝ} (h : a.2 ≠ b.2) : xLine a b b.2 = b.1 := by
  unfold xLine; field_simp [sub_ne_zero.mpr (Ne.symm h)]; ring

lemma cross2_eq_xLine {a b : ℝ × ℝ} (h : a.2 < b.2) (q : ℝ × ℝ) :
    cross2 (sub2 b a) (sub2 q a) = (b.2 - a.2) * (xLine a b q.2 - q.1) := by
  unfold cross2 sub2 xLine; field_simp [(sub_pos.mpr h).ne']; ring

lemma cross2_pos_iff_xLine {a b : ℝ × ℝ} (h : a.2 < b.2) (q : ℝ × ℝ) :
    0 < cross2 (sub2 b a) (sub2 q a) ↔ q.1 < xLine a b q.2 := by
  rw [cross2_eq_xLine h, mul_pos_iff]
  have hd : 0 < b.2 - a.2 := sub_pos.mpr h
  exact ⟨fun h' => by rcases h' with ⟨_, h'⟩ | ⟨h', _⟩ <;> linarith,
    fun h' => Or.inl ⟨hd, by linarith⟩⟩

lemma cross2_neg_iff_xLine {a b : ℝ × ℝ} (h : a.2 < b.2) (q : ℝ × ℝ) :
    cross2 (sub2 b a) (sub2 q a) < 0 ↔ xLine a b q.2 < q.1 := by
  rw [cross2_eq_xLine h, mul_neg_iff]
  have hd : 0 < b.2 - a.2 := sub_pos.mpr h
  exact ⟨fun h' => by rcases h' with ⟨_, h'⟩ | ⟨h', _⟩ <;> linarith,
    fun h' => Or.inl ⟨hd, by linarith⟩⟩

lemma xLine_mem_closedSeg {a b : ℝ × ℝ} (h : a.2 < b.2) {y : ℝ} (hy : y ∈ Set.Icc a.2 b.2) :
    (xLine a b y, y) ∈ closedSeg a b := by
  have hd : 0 < b.2 - a.2 := sub_pos.mpr h
  let t := (y - a.2) / (b.2 - a.2)
  refine ⟨t, ⟨div_nonneg (by linarith [hy.1]) hd.le, (div_le_one hd).mpr (by linarith [hy.2])⟩,
    Prod.ext (by unfold segPos xLine; dsimp only [t]; field_simp [hd.ne']; ring)
      (by unfold segPos; dsimp only [t]; field_simp [hd.ne']; ring)⟩

lemma segWind_eq_of_lt {a b : ℝ × ℝ} (h : a.2 < b.2) (q : ℝ × ℝ) :
    segWind a b q = if a.2 ≤ q.2 ∧ q.2 < b.2 ∧ q.1 < xLine a b q.2 then 1 else 0 := by
  unfold segWind
  simp only [cross2_pos_iff_xLine h]
  have h2 : ¬ (b.2 ≤ q.2 ∧ q.2 < a.2 ∧ cross2 (sub2 b a) (sub2 q a) < 0) := by
    intro h'; linarith [h'.1, h'.2.1]
  simp only [h2, ↓reduceIte]

lemma segWind_eq_zero_of_eq {a b : ℝ × ℝ} (h : a.2 = b.2) (q : ℝ × ℝ) : segWind a b q = 0 := by
  unfold segWind; rw [if_neg (by intro h'; linarith), if_neg (by intro h'; linarith)]

/-- Half-open strip indicator for `p₀.2 ≤ p.2`. -/
def inStrip (p₀ p v : ℝ × ℝ) : ℤ :=
  if p₀.2 < v.2 ∧ v.2 ≤ p.2 ∧ cross2 (sub2 p p₀) (sub2 v p₀) < 0 then 1 else 0

lemma inStrip_eq_of_lt {p₀ p : ℝ × ℝ} (h : p₀.2 < p.2) (v : ℝ × ℝ) :
    inStrip p₀ p v = if p₀.2 < v.2 ∧ v.2 ≤ p.2 ∧ xLine p₀ p v.2 < v.1 then 1 else 0 := by
  unfold inStrip; simp only [cross2_neg_iff_xLine h]

lemma inStrip_eq_zero_of_eq {p₀ p : ℝ × ℝ} (h : p₀.2 = p.2) (v : ℝ × ℝ) : inStrip p₀ p v = 0 := by
  unfold inStrip; rw [if_neg (by intro h'; linarith)]

/-- Antisymmetric strip potential defined for all pairs `(p₀, p) ∈ ℝ² × ℝ²`. -/
def stripPot (p₀ p v : ℝ × ℝ) : ℤ :=
  if p₀.2 ≤ p.2 then inStrip p₀ p v else -inStrip p p₀ v

/-! ### 3. Fundamental Segment-Crossing Lemma (Disjoint & Transverse Crossing Cases) -/

private lemma segWind_sub_of_disjoint_le {a b p₀ p : ℝ × ℝ}
    (hab : a.2 ≤ b.2) (hpp : p₀.2 ≤ p.2)
    (hdisj : Disjoint (closedSeg a b) (closedSeg p₀ p)) :
    segWind a b p - segWind a b p₀ = inStrip p₀ p a - inStrip p₀ p b := by
  have ha_not : a ∉ closedSeg p₀ p := fun h => Set.disjoint_left.mp hdisj (left_mem_closedSeg a b) h
  have hb_not : b ∉ closedSeg p₀ p := fun h => Set.disjoint_left.mp hdisj (right_mem_closedSeg a b) h
  have hp0_not : p₀ ∉ closedSeg a b := fun h => Set.disjoint_left.mp hdisj h (left_mem_closedSeg p₀ p)
  have hp_not : p ∉ closedSeg a b := fun h => Set.disjoint_left.mp hdisj h (right_mem_closedSeg p₀ p)
  rcases eq_or_lt_of_le hab with hab_eq | hab_lt
  · rw [segWind_eq_zero_of_eq hab_eq p, segWind_eq_zero_of_eq hab_eq p₀, sub_self]
    by_cases hy : p₀.2 < a.2 ∧ a.2 ≤ p.2
    · have hpp_lt : p₀.2 < p.2 := lt_of_lt_of_le hy.1 hy.2
      rw [inStrip_eq_of_lt hpp_lt a, inStrip_eq_of_lt hpp_lt b, ← hab_eq]
      let xh := xLine p₀ p a.2
      have hxh_mem : (xh, a.2) ∈ closedSeg p₀ p := xLine_mem_closedSeg hpp_lt ⟨hy.1.le, hy.2⟩
      have hne_a : xh ≠ a.1 := fun h => ha_not (by rwa [h] at hxh_mem)
      have hne_b : xh ≠ b.1 := fun h => hb_not (by rwa [h, hab_eq] at hxh_mem)
      have hsame : xh < a.1 ↔ xh < b.1 := by
        constructor <;> intro h
        · by_contra hnb
          have hblt : b.1 < xh := lt_of_le_of_ne (le_of_not_gt hnb) hne_b.symm
          have hba : b.1 - a.1 < 0 := by linarith
          let t := (xh - a.1) / (b.1 - a.1)
          exact Set.disjoint_left.mp hdisj
            ⟨t, ⟨div_nonneg_of_nonpos (by linarith) hba.le, (div_le_one_of_neg hba).mpr (by linarith)⟩,
              Prod.ext (by unfold segPos; dsimp only [t]; field_simp [hba.ne]; ring)
                (by unfold segPos; rw [← hab_eq]; ring)⟩ hxh_mem
        · by_contra hna
          have halt : a.1 < xh := lt_of_le_of_ne (le_of_not_gt hna) hne_a.symm
          have hba : 0 < b.1 - a.1 := by linarith
          let t := (xh - a.1) / (b.1 - a.1)
          exact Set.disjoint_left.mp hdisj
            ⟨t, ⟨div_nonneg (by linarith) hba.le, (div_le_one hba).mpr (by linarith)⟩,
              Prod.ext (by unfold segPos; dsimp only [t]; field_simp [hba.ne']; ring)
                (by unfold segPos; rw [← hab_eq]; ring)⟩ hxh_mem
      by_cases hxa : xh < a.1
      · rw [if_pos ⟨hy.1, hy.2, hxa⟩, if_pos ⟨hy.1, hy.2, hsame.mp hxa⟩, sub_self]
      · rw [if_neg (fun h => hxa h.2.2), if_neg (fun h => hxa (hsame.mpr h.2.2)), sub_self]
    · unfold inStrip
      rw [← hab_eq, if_neg (fun h => hy ⟨h.1, h.2.1⟩), if_neg (fun h => hy ⟨h.1, h.2.1⟩), sub_self]
  · rcases eq_or_lt_of_le hpp with hpp_eq | hpp_lt
    · rw [inStrip_eq_zero_of_eq hpp_eq a, inStrip_eq_zero_of_eq hpp_eq b, sub_self,
        segWind_eq_of_lt hab_lt p, segWind_eq_of_lt hab_lt p₀, ← hpp_eq]
      by_cases hy : a.2 ≤ p₀.2 ∧ p₀.2 < b.2
      · have hx_mem : (xLine a b p₀.2, p₀.2) ∈ closedSeg a b :=
          xLine_mem_closedSeg hab_lt ⟨hy.1, hy.2.le⟩
        have hne0 : p₀.1 ≠ xLine a b p₀.2 := fun h => hp0_not (by rwa [← h] at hx_mem)
        have hne1 : p.1 ≠ xLine a b p₀.2 := fun h => hp_not (by
          rw [show p = (xLine a b p₀.2, p₀.2) from Prod.ext h hpp_eq.symm]; exact hx_mem)
        have hsame : p.1 < xLine a b p₀.2 ↔ p₀.1 < xLine a b p₀.2 := by
          constructor <;> intro h
          · by_contra hnot
            have hlt : xLine a b p₀.2 < p₀.1 := lt_of_le_of_ne (le_of_not_gt hnot) hne0.symm
            have hd : p.1 - p₀.1 < 0 := by linarith
            let s := (xLine a b p₀.2 - p₀.1) / (p.1 - p₀.1)
            exact Set.disjoint_left.mp hdisj hx_mem
              ⟨s, ⟨div_nonneg_of_nonpos (by linarith) hd.le, (div_le_one_of_neg hd).mpr (by linarith)⟩,
                Prod.ext (by unfold segPos; dsimp only [s]; field_simp [hd.ne]; ring)
                  (by unfold segPos; rw [← hpp_eq]; ring)⟩
          · by_contra hnot
            have hlt : xLine a b p₀.2 < p.1 := lt_of_le_of_ne (le_of_not_gt hnot) hne1.symm
            have hd : 0 < p.1 - p₀.1 := by linarith
            let s := (xLine a b p₀.2 - p₀.1) / (p.1 - p₀.1)
            exact Set.disjoint_left.mp hdisj hx_mem
              ⟨s, ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).mpr (by linarith)⟩,
                Prod.ext (by unfold segPos; dsimp only [s]; field_simp [hd.ne']; ring)
                  (by unfold segPos; rw [← hpp_eq]; ring)⟩
        by_cases hlt : p₀.1 < xLine a b p₀.2
        · rw [if_pos ⟨hy.1, hy.2, hsame.mpr hlt⟩, if_pos ⟨hy.1, hy.2, hlt⟩, sub_self]
        · rw [if_neg (fun h => hlt (hsame.mp h.2.2)), if_neg (fun h => hlt h.2.2), sub_self]
      · rw [if_neg (fun h => hy ⟨h.1, h.2.1⟩), if_neg (fun h => hy ⟨h.1, h.2.1⟩), sub_self]
    · by_cases hsep1 : b.2 ≤ p₀.2
      · rw [segWind_eq_of_lt hab_lt p, segWind_eq_of_lt hab_lt p₀,
          inStrip_eq_of_lt hpp_lt a, inStrip_eq_of_lt hpp_lt b,
          if_neg (by intro h; linarith), if_neg (by intro h; linarith),
          if_neg (by intro h; linarith), if_neg (by intro h; linarith)]
      · by_cases hsep2 : p.2 < a.2
        · rw [segWind_eq_of_lt hab_lt p, segWind_eq_of_lt hab_lt p₀,
            inStrip_eq_of_lt hpp_lt a, inStrip_eq_of_lt hpp_lt b,
            if_neg (by intro h; linarith), if_neg (by intro h; linarith),
            if_neg (by intro h; linarith), if_neg (by intro h; linarith)]
        · push Not at hsep1 hsep2
          let f : ℝ → ℝ := fun y => xLine a b y - xLine p₀ p y
          let ylo := max a.2 p₀.2
          let yhi := min b.2 p.2
          have hylo_le : ylo ≤ yhi :=
            max_le (le_min hab_lt.le hsep2) (le_min hsep1.le hpp_lt.le)
          have hf_ne : ∀ y ∈ Set.Icc ylo yhi, f y ≠ 0 := by
            intro y hy h0
            have hm1 := xLine_mem_closedSeg hab_lt ⟨(le_max_left _ _).trans hy.1, hy.2.trans (min_le_left _ _)⟩
            have hm2 := xLine_mem_closedSeg hpp_lt ⟨(le_max_right _ _).trans hy.1, hy.2.trans (min_le_right _ _)⟩
            rw [← sub_eq_zero.mp h0] at hm2
            exact Set.disjoint_left.mp hdisj hm1 hm2
          have hlo_eq : segWind a b p₀ + inStrip p₀ p a = if 0 < f ylo then 1 else 0 := by
            rw [segWind_eq_of_lt hab_lt p₀, inStrip_eq_of_lt hpp_lt a]
            by_cases ha_gt : p₀.2 < a.2
            · have hylo : ylo = a.2 := max_eq_left ha_gt.le
              rw [if_neg (by intro h; linarith), zero_add, hylo]
              have hc : (p₀.2 < a.2 ∧ a.2 ≤ p.2 ∧ xLine p₀ p a.2 < a.1) ↔ 0 < f a.2 := by
                dsimp only [f]; rw [xLine_left]
                exact ⟨fun h => by linarith [h.2.2], fun h => ⟨ha_gt, hsep2, by linarith⟩⟩
              by_cases h : 0 < f a.2
              · rw [if_pos (hc.mpr h), if_pos h]
              · rw [if_neg (fun h' => h (hc.mp h')), if_neg h]
            · push Not at ha_gt
              have hylo : ylo = p₀.2 := max_eq_right ha_gt
              have h0 : ¬ (p₀.2 < a.2 ∧ a.2 ≤ p.2 ∧ xLine p₀ p a.2 < a.1) := fun h => by linarith [h.1]
              rw [if_neg h0, add_zero, hylo]
              have hc : (a.2 ≤ p₀.2 ∧ p₀.2 < b.2 ∧ p₀.1 < xLine a b p₀.2) ↔ 0 < f p₀.2 := by
                dsimp only [f]; rw [xLine_left]
                exact ⟨fun h => by linarith [h.2.2], fun h => ⟨ha_gt, hsep1, by linarith⟩⟩
              by_cases h : 0 < f p₀.2
              · rw [if_pos (hc.mpr h), if_pos h]
              · rw [if_neg (fun h' => h (hc.mp h')), if_neg h]
          have hhi_eq : segWind a b p + inStrip p₀ p b = if 0 < f yhi then 1 else 0 := by
            rw [segWind_eq_of_lt hab_lt p, inStrip_eq_of_lt hpp_lt b]
            by_cases hb_le : b.2 ≤ p.2
            · have hyhi : yhi = b.2 := min_eq_left hb_le
              have h0 : ¬ (a.2 ≤ p.2 ∧ p.2 < b.2 ∧ p.1 < xLine a b p.2) := fun h => by linarith [h.2.1]
              rw [if_neg h0, zero_add, hyhi]
              have hc : (p₀.2 < b.2 ∧ b.2 ≤ p.2 ∧ xLine p₀ p b.2 < b.1) ↔ 0 < f b.2 := by
                dsimp only [f]; rw [xLine_right hab_lt.ne]
                exact ⟨fun h => by linarith [h.2.2], fun h => ⟨hsep1, hb_le, by linarith⟩⟩
              by_cases h : 0 < f b.2
              · rw [if_pos (hc.mpr h), if_pos h]
              · rw [if_neg (fun h' => h (hc.mp h')), if_neg h]
            · push Not at hb_le
              have hyhi : yhi = p.2 := min_eq_right hb_le.le
              have h0 : ¬ (p₀.2 < b.2 ∧ b.2 ≤ p.2 ∧ xLine p₀ p b.2 < b.1) := fun h => by linarith [h.2.1]
              rw [if_neg h0, add_zero, hyhi]
              have hc : (a.2 ≤ p.2 ∧ p.2 < b.2 ∧ p.1 < xLine a b p.2) ↔ 0 < f p.2 := by
                dsimp only [f]; rw [xLine_right hpp_lt.ne]
                exact ⟨fun h => by linarith [h.2.2], fun h => ⟨hsep2, hb_le, by linarith⟩⟩
              by_cases h : 0 < f p.2
              · rw [if_pos (hc.mpr h), if_pos h]
              · rw [if_neg (fun h' => h (hc.mp h')), if_neg h]
          have hf_lin : ∀ t : ℝ, f ((1 - t) * ylo + t * yhi) = (1 - t) * f ylo + t * f yhi := by
            intro t; dsimp only [f, xLine]
            field_simp [(sub_pos.mpr hab_lt).ne', (sub_pos.mpr hpp_lt).ne']; ring
          have hf_same : 0 < f yhi ↔ 0 < f ylo := by
            have hne_lo := hf_ne ylo ⟨le_rfl, hylo_le⟩
            have hne_hi := hf_ne yhi ⟨hylo_le, le_rfl⟩
            constructor <;> intro h
            · by_contra hnot
              have hlt_lo : f ylo < 0 := lt_of_le_of_ne (le_of_not_gt hnot) hne_lo
              have hd : 0 < f yhi - f ylo := by linarith
              let t := (-f ylo) / (f yhi - f ylo)
              have ht0 : 0 ≤ t := div_nonneg (by linarith) hd.le
              have ht1 : t ≤ 1 := (div_le_one hd).mpr (by linarith)
              apply hf_ne ((1 - t) * ylo + t * yhi) ⟨by nlinarith, by nlinarith⟩
              rw [hf_lin]; dsimp only [t]; field_simp [hd.ne']; ring
            · by_contra hnot
              have hlt_hi : f yhi < 0 := lt_of_le_of_ne (le_of_not_gt hnot) hne_hi
              have hd : 0 < f ylo - f yhi := by linarith
              let t := f ylo / (f ylo - f yhi)
              have ht0 : 0 ≤ t := div_nonneg h.le hd.le
              have ht1 : t ≤ 1 := (div_le_one hd).mpr (by linarith)
              apply hf_ne ((1 - t) * ylo + t * yhi) ⟨by nlinarith, by nlinarith⟩
              rw [hf_lin]; dsimp only [t]; field_simp [hd.ne']; ring
          have hsum_eq : segWind a b p + inStrip p₀ p b = segWind a b p₀ + inStrip p₀ p a := by
            rw [hhi_eq, hlo_eq]
            by_cases h : 0 < f ylo
            · rw [if_pos (hf_same.mpr h), if_pos h]
            · rw [if_neg (fun h' => h (hf_same.mp h')), if_neg h]
          linarith

/-- **Fundamental Segment-Crossing Lemma (Disjoint Case):**
for ANY two disjoint closed segments `[a, b]` and `[p₀, p]` in `ℝ²`,
`segWind a b p - segWind a b p₀ = stripPot p₀ p a - stripPot p₀ p b`. -/
theorem segWind_sub_of_disjoint {a b p₀ p : ℝ × ℝ}
    (hdisj : Disjoint (closedSeg a b) (closedSeg p₀ p)) :
    segWind a b p - segWind a b p₀ = stripPot p₀ p a - stripPot p₀ p b := by
  have hle : ∀ a b p₀ p : ℝ × ℝ, p₀.2 ≤ p.2 → Disjoint (closedSeg a b) (closedSeg p₀ p) →
      segWind a b p - segWind a b p₀ = inStrip p₀ p a - inStrip p₀ p b := by
    intro a b p₀ p hpp hd
    rcases le_total a.2 b.2 with hab | hba
    · exact segWind_sub_of_disjoint_le hab hpp hd
    · have h := segWind_sub_of_disjoint_le hba hpp (by rwa [closedSeg_symm])
      rw [segWind_rev a b p, segWind_rev a b p₀] at h; linarith
  unfold stripPot
  by_cases hpp : p₀.2 ≤ p.2
  · rw [if_pos hpp, if_pos hpp]; exact hle a b p₀ p hpp hdisj
  · rw [if_neg hpp, if_neg hpp]
    have h := hle a b p p₀ (le_of_not_ge hpp) (by rwa [closedSeg_symm p₀ p])
    linarith

/-- **Local Constancy of `walkWind` on `ℝ² \ im(W)`:**
for any closed polygonal walk `W` and any straight segment `[p₀, p]` disjoint from every segment of
`W`, `walkWind W p = walkWind W p₀`. -/
theorem walkWind_eq_of_disjoint_seg {W : List ((ℝ × ℝ) × (ℝ × ℝ))} (hW : IsClosedSegWalk W)
    {p₀ p : ℝ × ℝ} (hdisj : ∀ s ∈ W, Disjoint (closedSeg s.1 s.2) (closedSeg p₀ p)) :
    walkWind W p = walkWind W p₀ := by
  have hsub : walkWind W p - walkWind W p₀ =
      (W.map fun s => stripPot p₀ p s.1 - stripPot p₀ p s.2).sum := by
    clear hW
    unfold walkWind
    induction W with
    | nil => simp
    | cons s rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := segWind_sub_of_disjoint (hdisj s List.mem_cons_self)
      have h2 := ih (fun t ht => hdisj t (List.mem_cons_of_mem s ht))
      linarith
  have htel : (W.map fun s => stripPot p₀ p s.1 - stripPot p₀ p s.2).sum = 0 := by
    have hneg := sum_sub_eq_zero_of_isClosedSegWalk hW (fun v => -stripPot p₀ p v)
    have hrew : (W.map fun s => stripPot p₀ p s.1 - stripPot p₀ p s.2) =
        W.map fun s => (-stripPot p₀ p s.2) - (-stripPot p₀ p s.1) :=
      List.map_congr_left fun s _ => by ring
    rw [hrew, hneg]
  linarith

end

end SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField
