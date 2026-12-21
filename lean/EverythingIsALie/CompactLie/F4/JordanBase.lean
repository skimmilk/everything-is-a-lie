/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.G2.OctonionGroup

/-!
# Real Exceptional Albert Algebra `J₃(𝕆)`, Compact `F₄ = Aut(J₃(𝕆))`, Haar Measure, and `G₂ ↪ F₄`

Foundational layer for the compact exceptional Lie group `CompactF4 = Aut(J₃(𝕆))`:
1. Real octonions `OctR := Fin 8 → ℝ` over `CompactG2Group.octCross`, the 27D Albert algebra
   `J₃(𝕆)` in orthonormal off-diagonal coordinates (`Tr(X ∘ Y) = X ⬝ᵥ Y`, commutativity, unit `I₃`,
   trace-form associativity `⟨X ∘ Y, Z⟩ = ⟨X, Y ∘ Z⟩`), and the 26D traceless subspace `J₃⁰(𝕆)`.
2. `CompactF4` as the closed subgroup of `Matrix.orthogonalGroup (Fin 27) ℝ` preserving `albertMul`,
   its canonical 26D orthogonal realization `f4ToO26 : CompactF4 →* O(26)`, compactness and
   topological group structure, and its unique bi-invariant Mathlib Haar probability measure
   `f4HaarMeasure`.
3. Block-diagonal triality criterion `blockAlbert_mem_compactF4`, diagonal embedding
   `g2ToF4 : CompactG2 →* CompactF4`, and sign-flip involutions `f4Sigma1, f4Sigma2`.
-/

namespace EverythingIsALie.CompactLie.F4Group
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open MeasureTheory TopologicalSpace EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group
noncomputable section

abbrev OctR := Fin 8 → ℝ
abbrev Mat8R := Matrix (Fin 8) (Fin 8) ℝ
abbrev Vec27R := Fin 27 → ℝ
abbrev Mat27R := Matrix (Fin 27) (Fin 27) ℝ
abbrev AlbertR := (Fin 3 → ℝ) × OctR × OctR × OctR

/-! ### 1. Real Octonions `OctR` and 27D / 26D Real Albert Algebra `J₃(𝕆)` -/

def octRe (x : OctR) : ℝ := x 0
def octIm (x : OctR) : Vec7R := fun i => x i.succ
def mkOct (a : ℝ) (u : Vec7R) : OctR := Fin.cons a u
def octOne : OctR := Pi.single 0 1
def octConjR (x : OctR) : OctR := mkOct (octRe x) (-octIm x)
def octMulR (x y : OctR) : OctR :=
  mkOct (octRe x * octRe y - dotProduct (octIm x) (octIm y))
    (octRe x • octIm y + octRe y • octIm x + octCross (octIm x) (octIm y))

lemma mkOct_eta (x : OctR) : mkOct (octRe x) (octIm x) = x := Fin.cons_self_tail x
@[simp] lemma octRe_mkOct (a : ℝ) (u : Vec7R) : octRe (mkOct a u) = a := rfl
@[simp] lemma octIm_mkOct (a : ℝ) (u : Vec7R) : octIm (mkOct a u) = u := funext fun _ => rfl
@[simp] lemma octRe_zero : octRe 0 = 0 := rfl
@[simp] lemma octIm_zero : octIm 0 = 0 := rfl
lemma octExt {x y : OctR} (h0 : octRe x = octRe y) (h1 : octIm x = octIm y) : x = y := by
  rw [← mkOct_eta x, ← mkOct_eta y, h0, h1]
lemma dotProduct_oct (x y : OctR) : dotProduct x y = octRe x * octRe y + dotProduct (octIm x) (octIm y) := by
  simpa [dotProduct, octRe, octIm] using Fin.sum_univ_succ fun i : Fin 8 => x i * y i
lemma octConjR_conj (x : OctR) : octConjR (octConjR x) = x := octExt rfl (by simp [octConjR])
lemma octConjR_add (x y : OctR) : octConjR (x + y) = octConjR x + octConjR y :=
  octExt rfl (funext fun i => by change -(x i.succ + y i.succ) = -x i.succ + -y i.succ; ring)
lemma octConjR_smul (c : ℝ) (x : OctR) : octConjR (c • x) = c • octConjR x :=
  octExt rfl (funext fun i => by change -(c * x i.succ) = c * -x i.succ; ring)
@[simp] lemma octConjR_zero : octConjR 0 = 0 := octExt rfl (by simp [octConjR])
lemma octConjR_mul (x y : OctR) : octConjR (octMulR x y) = octMulR (octConjR y) (octConjR x) := by
  refine octExt (by simp [octConjR, octMulR, dotProduct_comm, mul_comm]) ?_
  have hc : octCross (-octIm y) (-octIm x) = -octCross (octIm x) (octIm y) := by
    have h1 := octCross_smul_left (-1) (octIm y) (-octIm x); have h2 := octCross_smul_right (-1) (octIm y) (octIm x)
    simp only [neg_one_smul] at h1 h2; rw [h1, h2, neg_neg, octCross_skew]
  simp only [octConjR, octMulR, octIm_mkOct, octRe_mkOct, hc]; ext i; simp; ring
lemma octRe_smul (c : ℝ) (x : OctR) : octRe (c • x) = c * octRe x := rfl
lemma octIm_smul (c : ℝ) (x : OctR) : octIm (c • x) = c • octIm x := rfl
lemma octMulR_smul_left (c : ℝ) (x y : OctR) : octMulR (c • x) y = c • octMulR x y :=
  octExt (by simp [octMulR, octRe_smul, octIm_smul, smul_dotProduct]; ring)
    (funext fun i => by simp [octMulR, octRe_smul, octIm_smul, octCross_smul_left]; ring)
lemma octMulR_smul_right (c : ℝ) (x y : OctR) : octMulR x (c • y) = c • octMulR x y :=
  octExt (by simp [octMulR, octRe_smul, octIm_smul, dotProduct_smul]; ring)
    (funext fun i => by simp [octMulR, octRe_smul, octIm_smul, octCross_smul_right]; ring)
@[simp] lemma octMulR_zero_left (y : OctR) : octMulR 0 y = 0 := by simpa using octMulR_smul_left 0 0 y
@[simp] lemma octMulR_zero_right (x : OctR) : octMulR x 0 = 0 := by simpa using octMulR_smul_right 0 x 0
lemma octMulR_one_left (x : OctR) : octMulR octOne x = x := by
  have h0 : octRe octOne = 1 := rfl; have h1 : octIm octOne = 0 := funext fun i => by simp [octIm, octOne]
  have hc : octCross 0 (octIm x) = 0 := by simpa using octCross_smul_left 0 0 (octIm x)
  exact octExt (by simp [octMulR, h0, h1]) (by simp [octMulR, h0, h1, hc])
lemma dot_octConjR (x y : OctR) : dotProduct (octConjR x) (octConjR y) = dotProduct x y := by simp [dotProduct_oct, octConjR]
lemma dot_octMulR_left (x y z : OctR) : dotProduct (octMulR x y) z = dotProduct y (octMulR (octConjR x) z) := by
  rw [dotProduct_oct, dotProduct_oct]
  simp only [octMulR, octConjR, octRe_mkOct, octIm_mkOct, add_dotProduct, smul_dotProduct, dotProduct_add,
    dotProduct_smul, dotProduct_neg, neg_dotProduct, smul_eq_mul]
  have hphi : dotProduct (octIm y) (octCross (-octIm x) (octIm z)) = dotProduct (octCross (octIm x) (octIm y)) (octIm z) := by
    rw [show octCross (-octIm x) (octIm z) = -octCross (octIm x) (octIm z) by simpa using octCross_smul_left (-1) (octIm x) (octIm z),
      dotProduct_neg, dotProduct_comm (octIm y)]
    change -octPhi (octIm x) (octIm z) (octIm y) = octPhi (octIm x) (octIm y) (octIm z)
    rw [(octPhi_antisymm (octIm x) (octIm y) (octIm z)).2, neg_neg]
  rw [hphi, dotProduct_comm (octIm x) (octIm y), dotProduct_comm (octIm y) (octIm z), dotProduct_comm (octIm x) (octIm z)]; ring
lemma dot_octConjR_mul_cyc (x y z : OctR) :
    dotProduct x (octConjR (octMulR y z)) = dotProduct y (octConjR (octMulR z x)) := by
  rw [octConjR_mul, dotProduct_comm, dot_octMulR_left, octConjR_conj, ← dot_octConjR, octConjR_conj]

/-- Coordinate equivalence `Fin 3 ⊕ (Fin 8 ⊕ (Fin 8 ⊕ Fin 8)) ≃ Fin 27` for `J₃(𝕆)`. -/
def albertEquiv : Fin 3 ⊕ (Fin 8 ⊕ (Fin 8 ⊕ Fin 8)) ≃ Fin 27 where
  toFun
    | Sum.inl k => ⟨k.1, by omega⟩
    | Sum.inr (Sum.inl i) => ⟨3 + i.1, by omega⟩
    | Sum.inr (Sum.inr (Sum.inl i)) => ⟨11 + i.1, by omega⟩
    | Sum.inr (Sum.inr (Sum.inr i)) => ⟨19 + i.1, by omega⟩
  invFun idx :=
    if h0 : idx.1 < 3 then Sum.inl ⟨idx.1, h0⟩
    else if h1 : idx.1 < 11 then Sum.inr (Sum.inl ⟨idx.1 - 3, by omega⟩)
    else if h2 : idx.1 < 19 then Sum.inr (Sum.inr (Sum.inl ⟨idx.1 - 11, by omega⟩))
    else Sum.inr (Sum.inr (Sum.inr ⟨idx.1 - 19, by omega⟩))
  left_inv x := by
    rcases x with k | i | i | i
    · simp [k.2]
    · have h1 : ¬(3 + i.1 < 3) := by omega
      have h2 : 3 + i.1 < 11 := by omega
      simp [h1, h2]
    · have h1 : ¬(11 + i.1 < 3) := by omega
      have h2 : ¬(11 + i.1 < 11) := by omega
      have h3 : 11 + i.1 < 19 := by omega
      simp [h1, h2, h3]
    · have h1 : ¬(19 + i.1 < 3) := by omega
      have h2 : ¬(19 + i.1 < 11) := by omega
      have h3 : ¬(19 + i.1 < 19) := by omega
      simp [h1, h2, h3]
  right_inv idx := by dsimp only; split_ifs <;> (ext; dsimp only; try omega)

def toAlbert (X : Vec27R) : AlbertR :=
  (fun k => X (albertEquiv (Sum.inl k)), fun i => X (albertEquiv (Sum.inr (Sum.inl i))),
   fun i => X (albertEquiv (Sum.inr (Sum.inr (Sum.inl i)))), fun i => X (albertEquiv (Sum.inr (Sum.inr (Sum.inr i)))))
def ofAlbert (a : AlbertR) : Vec27R := fun idx =>
  match albertEquiv.symm idx with
  | Sum.inl k => a.1 k | Sum.inr (Sum.inl i) => a.2.1 i
  | Sum.inr (Sum.inr (Sum.inl i)) => a.2.2.1 i | Sum.inr (Sum.inr (Sum.inr i)) => a.2.2.2 i
@[simp] lemma toAlbert_ofAlbert (a : AlbertR) : toAlbert (ofAlbert a) = a := by
  rcases a with ⟨d, u₁, u₂, u₃⟩
  exact Prod.ext (funext fun _ => by simp [toAlbert, ofAlbert])
    (Prod.ext (funext fun _ => by simp [toAlbert, ofAlbert])
      (Prod.ext (funext fun _ => by simp [toAlbert, ofAlbert]) (funext fun _ => by simp [toAlbert, ofAlbert])))
@[simp] lemma ofAlbert_toAlbert (X : Vec27R) : ofAlbert (toAlbert X) = X := by
  funext idx; simp only [ofAlbert, toAlbert]
  have e := congrArg X (albertEquiv.apply_symm_apply idx)
  cases h : albertEquiv.symm idx with
  | inl _ => rw [h] at e; exact e
  | inr r => cases r with | inl _ => rw [h] at e; exact e | inr r2 => cases r2 with | inl _ => rw [h] at e; exact e | inr _ => rw [h] at e; exact e
lemma albert_ext {X Y : Vec27R} (h : toAlbert X = toAlbert Y) : X = Y := by rw [← ofAlbert_toAlbert X, ← ofAlbert_toAlbert Y, h]
lemma toAlbert_add (X Y : Vec27R) :
    toAlbert (X + Y) = ((toAlbert X).1 + (toAlbert Y).1, (toAlbert X).2.1 + (toAlbert Y).2.1,
      (toAlbert X).2.2.1 + (toAlbert Y).2.2.1, (toAlbert X).2.2.2 + (toAlbert Y).2.2.2) := rfl
lemma toAlbert_neg (X : Vec27R) :
    toAlbert (-X) = (-(toAlbert X).1, -(toAlbert X).2.1, -(toAlbert X).2.2.1, -(toAlbert X).2.2.2) := rfl
lemma toAlbert_smul (c : ℝ) (X : Vec27R) :
    toAlbert (c • X) = (c • (toAlbert X).1, c • (toAlbert X).2.1, c • (toAlbert X).2.2.1, c • (toAlbert X).2.2.2) := rfl
lemma dotProduct_eq_albert (X Y : Vec27R) :
    dotProduct X Y = dotProduct (toAlbert X).1 (toAlbert Y).1 + dotProduct (toAlbert X).2.1 (toAlbert Y).2.1 +
      dotProduct (toAlbert X).2.2.1 (toAlbert Y).2.2.1 + dotProduct (toAlbert X).2.2.2 (toAlbert Y).2.2.2 := by
  unfold dotProduct; rw [← Equiv.sum_comp albertEquiv]; simp only [Fintype.sum_sum_type, toAlbert]; ring

/-- Trace, identity `I₃`, minimal idempotents `E_k`, off-diagonal embeddings, and orthonormal Jordan product on `J₃(𝕆)`. -/
def albertTrace (X : Vec27R) : ℝ := (toAlbert X).1 0 + (toAlbert X).1 1 + (toAlbert X).1 2
def albertOne : Vec27R := ofAlbert (![1, 1, 1], 0, 0, 0)
def albertE (k : Fin 3) : Vec27R := ofAlbert (Pi.single k 1, 0, 0, 0)
def albertOff1 (u : OctR) : Vec27R := ofAlbert (0, u, 0, 0)
def albertOff2 (u : OctR) : Vec27R := ofAlbert (0, 0, u, 0)
def albertOff3 (u : OctR) : Vec27R := ofAlbert (0, 0, 0, u)
def albertScale : ℝ := Real.sqrt 2 / 4

def albertMul (X Y : Vec27R) : Vec27R :=
  let a := toAlbert X; let b := toAlbert Y
  ofAlbert
    (![a.1 0 * b.1 0 + (dotProduct a.2.2.1 b.2.2.1 + dotProduct a.2.2.2 b.2.2.2) / 2,
       a.1 1 * b.1 1 + (dotProduct a.2.2.2 b.2.2.2 + dotProduct a.2.1 b.2.1) / 2,
       a.1 2 * b.1 2 + (dotProduct a.2.1 b.2.1 + dotProduct a.2.2.1 b.2.2.1) / 2],
     ((a.1 1 + a.1 2) / 2) • b.2.1 + ((b.1 1 + b.1 2) / 2) • a.2.1 + albertScale • (octConjR (octMulR b.2.2.1 a.2.2.2) + octConjR (octMulR a.2.2.1 b.2.2.2)),
     ((a.1 2 + a.1 0) / 2) • b.2.2.1 + ((b.1 2 + b.1 0) / 2) • a.2.2.1 + albertScale • (octConjR (octMulR b.2.2.2 a.2.1) + octConjR (octMulR a.2.2.2 b.2.1)),
     ((a.1 0 + a.1 1) / 2) • b.2.2.2 + ((b.1 0 + b.1 1) / 2) • a.2.2.2 + albertScale • (octConjR (octMulR b.2.1 a.2.2.1) + octConjR (octMulR a.2.1 b.2.2.1)))

theorem albertTrace_eq_dot (X : Vec27R) : albertTrace X = dotProduct X albertOne := by
  rw [dotProduct_eq_albert]; simp [albertTrace, albertOne, dotProduct, Fin.sum_univ_three]
theorem albertTrace_mul_eq_dot (X Y : Vec27R) : albertTrace (albertMul X Y) = dotProduct X Y := by
  rw [dotProduct_eq_albert]; simp [albertTrace, albertMul, dotProduct, Fin.sum_univ_three]; ring
theorem albertMul_comm (X Y : Vec27R) : albertMul X Y = albertMul Y X := albert_ext <| by
  simp only [albertMul, toAlbert_ofAlbert]
  exact Prod.ext (funext fun k => by fin_cases k <;> simp [dotProduct_comm] <;> ring)
    (Prod.ext (by ext i; simp; ring) (Prod.ext (by ext i; simp; ring) (by ext i; simp; ring)))
theorem albertMul_one_left (X : Vec27R) : albertMul albertOne X = X := albert_ext <| by
  simp only [albertMul, albertOne, toAlbert_ofAlbert]
  exact Prod.ext (funext fun k => by fin_cases k <;> simp) (Prod.ext (by ext i; simp) (Prod.ext (by ext i; simp) (by ext i; simp)))
theorem albertMul_one_right (X : Vec27R) : albertMul X albertOne = X := by rw [albertMul_comm, albertMul_one_left]
theorem albert_trace_assoc (X Y Z : Vec27R) : dotProduct (albertMul X Y) Z = dotProduct X (albertMul Y Z) := by
  rw [dotProduct_eq_albert, dotProduct_eq_albert]
  simp only [albertMul, toAlbert_ofAlbert, dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  have hd (a b : Fin 3 → ℝ) : dotProduct a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by simp [dotProduct, Fin.sum_univ_three]
  rw [hd _ (toAlbert Z).1, hd (toAlbert X).1 _]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hc1 (a b c : OctR) : dotProduct (octConjR (octMulR b c)) a = dotProduct c (octConjR (octMulR a b)) := by
    rw [dotProduct_comm, dot_octConjR_mul_cyc, dot_octConjR_mul_cyc]
  have hc2 (a b c : OctR) : dotProduct (octConjR (octMulR a b)) c = dotProduct a (octConjR (octMulR b c)) := by
    rw [dotProduct_comm, dot_octConjR_mul_cyc]
  rw [hc1 _ _ (toAlbert X).2.2.2, hc2 (toAlbert X).2.2.1, hc1 _ _ (toAlbert X).2.1, hc2 (toAlbert X).2.2.2,
    hc1 _ _ (toAlbert X).2.2.1, hc2 (toAlbert X).2.1, dotProduct_comm (toAlbert Y).2.1, dotProduct_comm (toAlbert Y).2.2.1,
    dotProduct_comm (toAlbert Y).2.2.2, dotProduct_comm (toAlbert X).2.1 (toAlbert Z).2.1,
    dotProduct_comm (toAlbert X).2.2.1 (toAlbert Z).2.2.1, dotProduct_comm (toAlbert X).2.2.2 (toAlbert Z).2.2.2]; ring

/-- The 26-dimensional traceless subspace `J₃⁰(𝕆) = {X ∈ J₃(𝕆) | Tr(X) = 0}`. -/
def albertTraceless : Submodule ℝ Vec27R where
  carrier := { X | albertTrace X = 0 }
  zero_mem' := by simp [albertTrace, toAlbert]
  add_mem' {X Y} hX hY := by
    change albertTrace (X + Y) = 0; change albertTrace X = 0 at hX; change albertTrace Y = 0 at hY
    simp only [albertTrace, toAlbert_add, Pi.add_apply] at hX hY ⊢; linarith
  smul_mem' c {X} hX := by
    change albertTrace (c • X) = 0; change albertTrace X = 0 at hX
    simp only [albertTrace, toAlbert_smul, Pi.smul_apply, smul_eq_mul] at hX ⊢
    rw [show c * (toAlbert X).1 0 + c * (toAlbert X).1 1 + c * (toAlbert X).1 2 =
      c * ((toAlbert X).1 0 + (toAlbert X).1 1 + (toAlbert X).1 2) by ring, hX, mul_zero]

/-! ### 2. `CompactF4 = Aut(J₃(𝕆))`, 26D Representation `f4ToO26`, and Canonical Haar Measure -/

lemma orth_mul_t {n : ℕ} (g : Matrix.orthogonalGroup (Fin n) ℝ) : g.1 * g.1ᵀ = 1 := by
  have h := g.2; rwa [Matrix.mem_orthogonalGroup_iff] at h
lemma orth_t_mul {n : ℕ} (g : Matrix.orthogonalGroup (Fin n) ℝ) : g.1ᵀ * g.1 = 1 := by
  have h := g.2; rwa [Matrix.mem_orthogonalGroup_iff'] at h
lemma orth_inv_val {n : ℕ} (g : Matrix.orthogonalGroup (Fin n) ℝ) : (g⁻¹).1 = g.1ᵀ := by
  change star g.1 = g.1ᵀ; rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
lemma orth_dot {n : ℕ} (g : Matrix.orthogonalGroup (Fin n) ℝ) (X Y : Fin n → ℝ) :
    dotProduct (g.1 *ᵥ X) (g.1 *ᵥ Y) = dotProduct X Y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, orth_t_mul g, Matrix.one_mulVec]

/-- The compact exceptional Lie group `CompactF4 = Aut(J₃(𝕆))` as the subgroup of `O(27)` preserving `albertMul`. -/
def CompactF4 : Subgroup (Matrix.orthogonalGroup (Fin 27) ℝ) where
  carrier := { g | ∀ X Y : Vec27R, g.1 *ᵥ albertMul X Y = albertMul (g.1 *ᵥ X) (g.1 *ᵥ Y) }
  one_mem' _ _ := by simp
  mul_mem' {g h} hg hh X Y := by
    change (g.1 * h.1) *ᵥ albertMul X Y = albertMul ((g.1 * h.1) *ᵥ X) ((g.1 * h.1) *ᵥ Y)
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hh X Y, hg]
  inv_mem' {g} hg X Y := by
    rw [orth_inv_val]
    have h1 : g.1 *ᵥ (g.1ᵀ *ᵥ X) = X := by rw [Matrix.mulVec_mulVec, orth_mul_t g, Matrix.one_mulVec]
    have h2 : g.1 *ᵥ (g.1ᵀ *ᵥ Y) = Y := by rw [Matrix.mulVec_mulVec, orth_mul_t g, Matrix.one_mulVec]
    calc g.1ᵀ *ᵥ albertMul X Y = g.1ᵀ *ᵥ albertMul (g.1 *ᵥ (g.1ᵀ *ᵥ X)) (g.1 *ᵥ (g.1ᵀ *ᵥ Y)) := by rw [h1, h2]
      _ = g.1ᵀ *ᵥ (g.1 *ᵥ albertMul (g.1ᵀ *ᵥ X) (g.1ᵀ *ᵥ Y)) := by rw [← hg]
      _ = albertMul (g.1ᵀ *ᵥ X) (g.1ᵀ *ᵥ Y) := by rw [Matrix.mulVec_mulVec, orth_t_mul g, Matrix.one_mulVec]

lemma mem_compactF4_iff (g : Matrix.orthogonalGroup (Fin 27) ℝ) :
    g ∈ CompactF4 ↔ ∀ X Y : Vec27R, g.1 *ᵥ albertMul X Y = albertMul (g.1 *ᵥ X) (g.1 *ᵥ Y) := Iff.rfl

/-- Every automorphism in `CompactF4` fixes `I₃`, preserves `Tr(X)`, and stabilizes `J₃⁰(𝕆)`. -/
theorem compactF4_fix_one (g : CompactF4) : g.1.1 *ᵥ albertOne = albertOne := by
  have h := g.2 albertOne (g.1.1ᵀ *ᵥ albertOne)
  rw [albertMul_one_left, Matrix.mulVec_mulVec, orth_mul_t g.1, Matrix.one_mulVec, albertMul_one_right] at h; exact h.symm
theorem compactF4_preserve_trace (g : CompactF4) (X : Vec27R) : albertTrace (g.1.1 *ᵥ X) = albertTrace X := by
  rw [albertTrace_eq_dot, albertTrace_eq_dot]; conv_lhs => rw [← compactF4_fix_one g]
  exact orth_dot g.1 X albertOne
theorem compactF4_preserve_traceless (g : CompactF4) {X : Vec27R} (hX : X ∈ albertTraceless) :
    g.1.1 *ᵥ X ∈ albertTraceless := by change albertTrace (g.1.1 *ᵥ X) = 0; rw [compactF4_preserve_trace]; exact hX

/-- Block-diagonal `27×27` matrix on `Fin 3 ⊕ Fin 8 ⊕ Fin 8 ⊕ Fin 8`. -/
def blockAlbertMat (D : Matrix (Fin 3) (Fin 3) ℝ) (M₁ M₂ M₃ : Mat8R) : Mat27R :=
  Matrix.reindex albertEquiv albertEquiv (Matrix.fromBlocks D 0 0 (Matrix.fromBlocks M₁ 0 0 (Matrix.fromBlocks M₂ 0 0 M₃)))
lemma blockAlbertMat_one : blockAlbertMat 1 1 1 1 = 1 := by
  simp only [blockAlbertMat, Matrix.fromBlocks_one, Matrix.reindex_apply]; ext i j; simp [Matrix.one_apply]
lemma blockAlbertMat_mul (D D' : Matrix (Fin 3) (Fin 3) ℝ) (M₁ M₂ M₃ M₁' M₂' M₃' : Mat8R) :
    blockAlbertMat D M₁ M₂ M₃ * blockAlbertMat D' M₁' M₂' M₃' = blockAlbertMat (D * D') (M₁ * M₁') (M₂ * M₂') (M₃ * M₃') := by
  simp only [blockAlbertMat, Matrix.reindex_apply, Matrix.submatrix_mul_equiv _ _ _ albertEquiv.symm]; congr 1; simp [Matrix.fromBlocks_multiply]
lemma blockAlbertMat_transpose (D : Matrix (Fin 3) (Fin 3) ℝ) (M₁ M₂ M₃ : Mat8R) :
    (blockAlbertMat D M₁ M₂ M₃)ᵀ = blockAlbertMat Dᵀ M₁ᵀ M₂ᵀ M₃ᵀ := by
  simp only [blockAlbertMat, Matrix.transpose_reindex, Matrix.fromBlocks_transpose, Matrix.transpose_zero]
lemma blockAlbertMat_mem_orth (D : Matrix.orthogonalGroup (Fin 3) ℝ) (M₁ M₂ M₃ : Matrix.orthogonalGroup (Fin 8) ℝ) :
    blockAlbertMat D.1 M₁.1 M₂.1 M₃.1 ∈ Matrix.orthogonalGroup (Fin 27) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, blockAlbertMat_transpose, blockAlbertMat_mul, orth_mul_t D, orth_mul_t M₁, orth_mul_t M₂, orth_mul_t M₃, blockAlbertMat_one]
lemma blockAlbertMat_trace (D : Matrix (Fin 3) (Fin 3) ℝ) (M₁ M₂ M₃ : Mat8R) :
    (blockAlbertMat D M₁ M₂ M₃).trace = D.trace + M₁.trace + M₂.trace + M₃.trace := by
  unfold Matrix.trace Matrix.diag blockAlbertMat
  rw [← Equiv.sum_comp albertEquiv]
  simp only [Fintype.sum_sum_type, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]; ring
lemma toAlbert_blockAlbertMat_mulVec (D : Matrix (Fin 3) (Fin 3) ℝ) (M₁ M₂ M₃ : Mat8R) (X : Vec27R) :
    toAlbert (blockAlbertMat D M₁ M₂ M₃ *ᵥ X) =
      (D *ᵥ (toAlbert X).1, M₁ *ᵥ (toAlbert X).2.1, M₂ *ᵥ (toAlbert X).2.2.1, M₃ *ᵥ (toAlbert X).2.2.2) := by
  have hmv (s : Fin 3 ⊕ (Fin 8 ⊕ (Fin 8 ⊕ Fin 8))) :
      (blockAlbertMat D M₁ M₂ M₃ *ᵥ X) (albertEquiv s) =
        ((Matrix.fromBlocks D 0 0 (Matrix.fromBlocks M₁ 0 0 (Matrix.fromBlocks M₂ 0 0 M₃))) *ᵥ (X ∘ albertEquiv)) s := by
    simp only [blockAlbertMat, Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rw [← Equiv.sum_comp albertEquiv]; simp
  refine Prod.ext (funext fun k => ?_) (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_)))
  · change (blockAlbertMat D M₁ M₂ M₃ *ᵥ X) (albertEquiv (Sum.inl k)) = _
    rw [hmv, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]; simp [Matrix.mulVec, dotProduct, toAlbert]
  · change (blockAlbertMat D M₁ M₂ M₃ *ᵥ X) (albertEquiv (Sum.inr (Sum.inl i))) = _
    rw [hmv, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]; simp [Matrix.mulVec, dotProduct, toAlbert]
  · change (blockAlbertMat D M₁ M₂ M₃ *ᵥ X) (albertEquiv (Sum.inr (Sum.inr (Sum.inl i)))) = _
    rw [hmv, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]; simp [Matrix.mulVec, dotProduct, toAlbert]
  · change (blockAlbertMat D M₁ M₂ M₃ *ᵥ X) (albertEquiv (Sum.inr (Sum.inr (Sum.inr i)))) = _
    rw [hmv, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]; simp [Matrix.mulVec, dotProduct, toAlbert]

/-- Orthonormal change of basis `q27Mat ∈ O(27)` splitting `ℝ²⁷ = ℝ · (I₃/√3) ⊕ J₃⁰(𝕆)` (`1 ⊕ 26`). -/
private def diagBasis3 : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1 / Real.sqrt 3, 1 / Real.sqrt 2, 1 / Real.sqrt 6],
    ![1 / Real.sqrt 3, -(1 / Real.sqrt 2), 1 / Real.sqrt 6],
    ![1 / Real.sqrt 3, 0, -(2 / Real.sqrt 6)]]
private lemma diagBasis3_t_mul : diagBasis3ᵀ * diagBasis3 = 1 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2n : Real.sqrt 2 ≠ 0 := by positivity
  have h3n : Real.sqrt 3 ≠ 0 := by positivity
  have h6n : Real.sqrt 6 ≠ 0 := by positivity
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; simp only [Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> (simp [diagBasis3]; try (field_simp; (try simp only [h2, h3, h6]); ring))
private lemma diagBasis3_mul_t : diagBasis3 * diagBasis3ᵀ = 1 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2n : Real.sqrt 2 ≠ 0 := by positivity
  have h3n : Real.sqrt 3 ≠ 0 := by positivity
  have h6n : Real.sqrt 6 ≠ 0 := by positivity
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; simp only [Matrix.transpose_apply]
  fin_cases i <;> fin_cases j <;> (simp [diagBasis3]; try (field_simp; (try simp only [h2, h3, h6]); ring))
private def q27Mat : Mat27R := blockAlbertMat diagBasis3 1 1 1
private lemma q27Mat_t_mul : q27Matᵀ * q27Mat = 1 := by rw [q27Mat, blockAlbertMat_transpose, blockAlbertMat_mul, diagBasis3_t_mul]; simp [blockAlbertMat_one]
private lemma q27Mat_mul_t : q27Mat * q27Matᵀ = 1 := by rw [q27Mat, blockAlbertMat_transpose, blockAlbertMat_mul, diagBasis3_mul_t]; simp [blockAlbertMat_one]
private lemma q27Mat_col0 : q27Mat *ᵥ Pi.single 0 1 = (1 / Real.sqrt 3) • albertOne := by
  apply albert_ext; rw [q27Mat, toAlbert_blockAlbertMat_mulVec, toAlbert_smul]
  have hne (idx : Fin 27) (h : idx ≠ 0) : (Pi.single (0 : Fin 27) (1 : ℝ) : Vec27R) idx = 0 := by simp [h]
  have hp : toAlbert (Pi.single 0 1 : Vec27R) = (Pi.single 0 1, 0, 0, 0) :=
    Prod.ext (funext fun k => by fin_cases k <;> simp [toAlbert, albertEquiv])
      (Prod.ext (funext fun i => hne _ fun h => by have := congrArg Fin.val h; simp [albertEquiv] at this)
        (Prod.ext (funext fun i => hne _ fun h => by have := congrArg Fin.val h; simp [albertEquiv] at this)
          (funext fun i => hne _ fun h => by have := congrArg Fin.val h; simp [albertEquiv] at this)))
  rw [hp, Matrix.mulVec_zero, albertOne, toAlbert_ofAlbert]
  exact Prod.ext (funext fun k => by fin_cases k <;> simp [diagBasis3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]) (by simp)
private lemma q27Conj_col0 (g : CompactF4) : (q27Matᵀ * g.1.1 * q27Mat) *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, q27Mat_col0, Matrix.mulVec_smul, compactF4_fix_one g,
    ← q27Mat_col0, Matrix.mulVec_mulVec, q27Mat_t_mul, Matrix.one_mulVec]
private lemma q27Conj_row0 (g : CompactF4) (j : Fin 27) : (q27Matᵀ * g.1.1 * q27Mat) 0 j = if j = 0 then 1 else 0 := by
  set A : Mat27R := q27Matᵀ * g.1.1 * q27Mat
  have hinv := q27Conj_col0 g⁻¹
  have hT : q27Matᵀ * (g⁻¹).1.1 * q27Mat = Aᵀ := by
    change q27Matᵀ * (g.1⁻¹).1 * q27Mat = (q27Matᵀ * g.1.1 * q27Mat)ᵀ
    rw [orth_inv_val g.1, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  rw [hT] at hinv
  have hj := congrFun hinv j
  simpa [Matrix.mulVec_single, Matrix.transpose_apply, Pi.single_apply] using hj

/-- Canonical 26-dimensional orthogonal representation `f4ToO26 : CompactF4 →* O(26)` on `J₃⁰(𝕆)`. -/
def f4ToO26 : CompactF4 →* Matrix.orthogonalGroup (Fin 26) ℝ where
  toFun g :=
    ⟨Matrix.of fun i j => (q27Matᵀ * g.1.1 * q27Mat) i.succ j.succ, by
      set A : Mat27R := q27Matᵀ * g.1.1 * q27Mat
      have hA : A * Aᵀ = 1 := by
        simp only [A, Matrix.transpose_mul, Matrix.transpose_transpose]
        calc q27Matᵀ * g.1.1 * q27Mat * (q27Matᵀ * (g.1.1ᵀ * q27Mat))
            = q27Matᵀ * g.1.1 * (q27Mat * q27Matᵀ) * g.1.1ᵀ * q27Mat := by simp only [Matrix.mul_assoc]
          _ = q27Matᵀ * (g.1.1 * g.1.1ᵀ) * q27Mat := by rw [q27Mat_mul_t, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [orth_mul_t g.1, Matrix.mul_one, q27Mat_t_mul]
      rw [Matrix.mem_orthogonalGroup_iff]
      ext i j; have hij := congrFun (congrFun hA i.succ) j.succ
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply, Fin.succ_inj] at hij ⊢
      rw [Fin.sum_univ_succ] at hij
      have h0 : A i.succ 0 = 0 := by simpa [A, Matrix.mulVec_single, Pi.single_apply, Fin.succ_ne_zero] using congrFun (q27Conj_col0 g) i.succ
      rw [h0, zero_mul, zero_add] at hij; exact hij⟩
  map_one' := Subtype.ext <| by ext i j; simp [q27Mat_t_mul, Matrix.one_apply, Fin.succ_inj]
  map_mul' g h := Subtype.ext <| by
    set A : Mat27R := q27Matᵀ * g.1.1 * q27Mat; set B : Mat27R := q27Matᵀ * h.1.1 * q27Mat
    have hAB : q27Matᵀ * (g.1.1 * h.1.1) * q27Mat = A * B := by
      simp only [A, B]; calc q27Matᵀ * (g.1.1 * h.1.1) * q27Mat
          = q27Matᵀ * g.1.1 * (q27Mat * q27Matᵀ) * h.1.1 * q27Mat := by rw [q27Mat_mul_t, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = _ := by simp only [Matrix.mul_assoc]
    ext i j; change (q27Matᵀ * (g.1.1 * h.1.1) * q27Mat) i.succ j.succ = ∑ k : Fin 26, A i.succ k.succ * B k.succ j.succ
    rw [hAB, Matrix.mul_apply, Fin.sum_univ_succ]
    have h0 : A i.succ 0 = 0 := by simpa [A, Matrix.mulVec_single, Pi.single_apply, Fin.succ_ne_zero] using congrFun (q27Conj_col0 g) i.succ
    rw [h0, zero_mul, zero_add]

theorem f4ToO26_injective : Function.Injective f4ToO26 := fun g h hgh => by
  have hQ : q27Matᵀ * g.1.1 * q27Mat = q27Matᵀ * h.1.1 * q27Mat := by
    ext i j; refine Fin.cases (by rw [q27Conj_row0 g j, q27Conj_row0 h j]) (fun i' => ?_) i
    refine Fin.cases ?_ (fun j' => congrFun (congrFun (congrArg Subtype.val hgh) i') j') j
    have hg0 : (q27Matᵀ * g.1.1 * q27Mat) i'.succ 0 = 0 := by simpa [Matrix.mulVec_single, Pi.single_apply, Fin.succ_ne_zero] using congrFun (q27Conj_col0 g) i'.succ
    have hh0 : (q27Matᵀ * h.1.1 * q27Mat) i'.succ 0 = 0 := by simpa [Matrix.mulVec_single, Pi.single_apply, Fin.succ_ne_zero] using congrFun (q27Conj_col0 h) i'.succ
    rw [hg0, hh0]
  have hM : g.1.1 = h.1.1 := by
    calc g.1.1 = q27Mat * (q27Matᵀ * g.1.1 * q27Mat) * q27Matᵀ := by simp only [Matrix.mul_assoc, q27Mat_mul_t, Matrix.mul_one]; rw [← Matrix.mul_assoc, q27Mat_mul_t, Matrix.one_mul]
      _ = q27Mat * (q27Matᵀ * h.1.1 * q27Mat) * q27Matᵀ := by rw [hQ]
      _ = h.1.1 := by simp only [Matrix.mul_assoc, q27Mat_mul_t, Matrix.mul_one]; rw [← Matrix.mul_assoc, q27Mat_mul_t, Matrix.one_mul]
  exact Subtype.ext (Subtype.ext hM)

theorem f4ToO26_trace (g : CompactF4) : (f4ToO26 g).1.trace = g.1.1.trace - 1 := by
  have htr : (q27Matᵀ * g.1.1 * q27Mat).trace = g.1.1.trace := by rw [Matrix.trace_mul_cycle, q27Mat_mul_t, Matrix.one_mul]
  have h00 : (q27Matᵀ * g.1.1 * q27Mat) 0 0 = 1 := by simpa using q27Conj_row0 g 0
  have hsplit : (q27Matᵀ * g.1.1 * q27Mat).trace = 1 + (f4ToO26 g).1.trace := by
    change ∑ i : Fin 27, (q27Matᵀ * g.1.1 * q27Mat) i i = 1 + ∑ i : Fin 26, (q27Matᵀ * g.1.1 * q27Mat) i.succ i.succ
    rw [Fin.sum_univ_succ, h00]
  linarith

private lemma continuous_mulVec_orth27 (v : Vec27R) : Continuous (fun g : Matrix.orthogonalGroup (Fin 27) ℝ => g.1 *ᵥ v) := by
  refine continuous_pi fun i => ?_; simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ => Continuous.mul ((continuous_apply j).comp ((continuous_apply i).comp
    (continuous_subtype_val : Continuous fun g : Matrix.orthogonalGroup (Fin 27) ℝ => (g.1 : Mat27R)))) continuous_const
private lemma continuous_octMulR : Continuous (fun p : OctR × OctR => octMulR p.1 p.2) := by
  have hdot : Continuous (fun p : Vec7R × Vec7R => dotProduct p.1 p.2) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)
  have hcr : Continuous (fun p : Vec7R × Vec7R => octCross p.1 p.2) := continuous_pi fun _ => continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => (continuous_const.mul ((continuous_apply i).comp continuous_fst)).mul ((continuous_apply j).comp continuous_snd)
  have him : Continuous octIm := continuous_pi fun i => continuous_apply i.succ
  refine continuous_pi fun k => Fin.cases ?_ (fun i => ?_) k
  · exact (((continuous_apply 0).comp continuous_fst).mul ((continuous_apply 0).comp continuous_snd)).sub (hdot.comp ((him.comp continuous_fst).prodMk (him.comp continuous_snd)))
  · exact ((((continuous_apply 0).comp continuous_fst).mul ((continuous_apply i.succ).comp continuous_snd)).add
      (((continuous_apply 0).comp continuous_snd).mul ((continuous_apply i.succ).comp continuous_fst))).add
      ((continuous_apply i).comp (hcr.comp ((him.comp continuous_fst).prodMk (him.comp continuous_snd))))
private lemma continuous_albertMul : Continuous (fun p : Vec27R × Vec27R => albertMul p.1 p.2) := by
  have hdot8 : Continuous (fun p : OctR × OctR => dotProduct p.1 p.2) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)
  have hconj : Continuous octConjR := continuous_pi fun k => Fin.cases (continuous_apply 0) (fun i => (continuous_apply i.succ).neg) k
  have hd (k : Fin 3) : Continuous (fun X : Vec27R => (toAlbert X).1 k) := continuous_apply _
  have hu1 : Continuous (fun X : Vec27R => (toAlbert X).2.1) := continuous_pi fun _ => continuous_apply _
  have hu2 : Continuous (fun X : Vec27R => (toAlbert X).2.2.1) := continuous_pi fun _ => continuous_apply _
  have hu3 : Continuous (fun X : Vec27R => (toAlbert X).2.2.2) := continuous_pi fun _ => continuous_apply _
  have hoff (da db : Vec27R → ℝ) (hda : Continuous da) (hdb : Continuous db) (ua ub uc : Vec27R → OctR)
      (hua : Continuous ua) (hub : Continuous ub) (huc : Continuous uc) (i : Fin 8) :
      Continuous (fun p : Vec27R × Vec27R => (((da p.1 + db p.1) / 2) • ua p.2 + ((da p.2 + db p.2) / 2) • ua p.1 +
        albertScale • (octConjR (octMulR (ub p.2) (uc p.1)) + octConjR (octMulR (ub p.1) (uc p.2)))) i) :=
    ((((((hda.comp continuous_fst).add (hdb.comp continuous_fst)).div_const 2).mul ((continuous_apply i).comp (hua.comp continuous_snd))).add
      ((((hda.comp continuous_snd).add (hdb.comp continuous_snd)).div_const 2).mul ((continuous_apply i).comp (hua.comp continuous_fst)))).add
      (continuous_const.mul (((continuous_apply i).comp (hconj.comp (continuous_octMulR.comp ((hub.comp continuous_snd).prodMk (huc.comp continuous_fst))))).add
        ((continuous_apply i).comp (hconj.comp (continuous_octMulR.comp ((hub.comp continuous_fst).prodMk (huc.comp continuous_snd))))))))
  refine continuous_pi fun idx => ?_; simp only [albertMul, ofAlbert]
  cases albertEquiv.symm idx with
  | inl k =>
    fin_cases k
    · exact (((hd 0).comp continuous_fst).mul ((hd 0).comp continuous_snd)).add (((hdot8.comp ((hu2.comp continuous_fst).prodMk (hu2.comp continuous_snd))).add (hdot8.comp ((hu3.comp continuous_fst).prodMk (hu3.comp continuous_snd)))).div_const 2)
    · exact (((hd 1).comp continuous_fst).mul ((hd 1).comp continuous_snd)).add (((hdot8.comp ((hu3.comp continuous_fst).prodMk (hu3.comp continuous_snd))).add (hdot8.comp ((hu1.comp continuous_fst).prodMk (hu1.comp continuous_snd)))).div_const 2)
    · exact (((hd 2).comp continuous_fst).mul ((hd 2).comp continuous_snd)).add (((hdot8.comp ((hu1.comp continuous_fst).prodMk (hu1.comp continuous_snd))).add (hdot8.comp ((hu2.comp continuous_fst).prodMk (hu2.comp continuous_snd)))).div_const 2)
  | inr r => cases r with
    | inl i => exact hoff _ _ (hd 1) (hd 2) _ _ _ hu1 hu2 hu3 i
    | inr r2 => cases r2 with | inl i => exact hoff _ _ (hd 2) (hd 0) _ _ _ hu2 hu3 hu1 i | inr i => exact hoff _ _ (hd 0) (hd 1) _ _ _ hu3 hu1 hu2 i

/-- `CompactF4` is closed in `O(27)`, hence compact Hausdorff second-countable and a topological group. -/
theorem isClosed_compactF4 : IsClosed (CompactF4 : Set (Matrix.orthogonalGroup (Fin 27) ℝ)) := by
  have hEq : (CompactF4 : Set (Matrix.orthogonalGroup (Fin 27) ℝ)) =
      ⋂ (X : Vec27R) (Y : Vec27R), { g | g.1 *ᵥ albertMul X Y = albertMul (g.1 *ᵥ X) (g.1 *ᵥ Y) } := by ext g; simp [mem_compactF4_iff]
  rw [hEq]; exact isClosed_iInter fun X => isClosed_iInter fun Y =>
    isClosed_eq (continuous_mulVec_orth27 _) (continuous_albertMul.comp ((continuous_mulVec_orth27 X).prodMk (continuous_mulVec_orth27 Y)))

instance instCompactSpaceCompactF4 : CompactSpace CompactF4 := isCompact_iff_compactSpace.mp isClosed_compactF4.isCompact
instance instT2SpaceCompactF4 : T2Space CompactF4 := inferInstance
instance instSecondCountableCompactF4 : SecondCountableTopology CompactF4 := by
  have : SecondCountableTopology (Matrix (Fin 27) (Fin 27) ℝ) := (inferInstance : SecondCountableTopology (Fin 27 → Fin 27 → ℝ))
  have : SecondCountableTopology (Matrix.orthogonalGroup (Fin 27) ℝ) := Topology.IsInducing.subtypeVal.secondCountableTopology
  exact Topology.IsInducing.subtypeVal.secondCountableTopology
instance instIsTopologicalGroupOrthogonalGroup27 : IsTopologicalGroup (Matrix.orthogonalGroup (Fin 27) ℝ) where
  continuous_mul := Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).matrix_mul (continuous_subtype_val.comp continuous_snd)) _
  continuous_inv := Continuous.subtype_mk (continuous_star.comp continuous_subtype_val) _
instance instIsTopologicalGroupCompactF4 : IsTopologicalGroup CompactF4 := inferInstance
instance instMeasurableSpaceCompactF4 : MeasurableSpace CompactF4 := borel CompactF4
instance instBorelSpaceCompactF4 : BorelSpace CompactF4 := ⟨rfl⟩
private def f4UnivPositiveCompact : PositiveCompacts CompactF4 := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

/-- The unique canonical normalized bi-invariant Haar probability measure on `CompactF4`. -/
def f4HaarMeasure : Measure CompactF4 := Measure.haarMeasure f4UnivPositiveCompact
instance f4HaarMeasure_isHaarMeasure : Measure.IsHaarMeasure f4HaarMeasure := Measure.isHaarMeasure_haarMeasure _
instance f4HaarMeasure_isProbability : IsProbabilityMeasure f4HaarMeasure := ⟨Measure.haarMeasure_self⟩
theorem f4HaarMeasure_unique (μ : Measure CompactF4) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] :
    μ = f4HaarMeasure := Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ f4HaarMeasure
instance f4HaarMeasure_isMulRightInvariant : Measure.IsMulRightInvariant f4HaarMeasure := by
  refine ⟨fun g => ?_⟩; let μ' : Measure CompactF4 := Measure.map (· * g) f4HaarMeasure
  have : IsProbabilityMeasure μ' := ⟨by simp only [μ', Measure.map_apply (continuous_mul_const g).measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : Measure.IsMulLeftInvariant μ' := ⟨fun h => by
    change Measure.map (h * ·) (Measure.map (· * g) f4HaarMeasure) = Measure.map (· * g) f4HaarMeasure
    rw [Measure.map_map (continuous_const_mul h).measurable (continuous_mul_const g).measurable,
      show (fun x : CompactF4 => h * x) ∘ (fun x => x * g) = (fun x => x * g) ∘ (fun x => h * x) from funext fun x => (mul_assoc h x g).symm,
      ← Measure.map_map (continuous_mul_const g).measurable (continuous_const_mul h).measurable, Measure.IsMulLeftInvariant.map_mul_left_eq_self h]⟩
  have : Measure.IsHaarMeasure μ' := Measure.isHaarMeasure_of_isCompact_nonempty_interior μ' Set.univ isCompact_univ (by simp) (by simp [measure_univ]) (by simp [measure_univ])
  exact f4HaarMeasure_unique μ'

/-! ### 3. Concrete Subgroups: `CompactG2 ↪ CompactF4`, `S₃`, Sign Flips, and Rank-4 Torus `f4Torus` -/

/-- Triality criterion: any triple `(M₁, M₂, M₃) ∈ O(8)³` satisfying `M₃(conj(x*y)) = conj((M₁ x)*(M₂ y))` lies in `CompactF4`. -/
lemma blockAlbert_mem_compactF4 {M₁ M₂ M₃ : Matrix.orthogonalGroup (Fin 8) ℝ}
    (htri : ∀ x y : OctR, M₃.1 *ᵥ octConjR (octMulR x y) = octConjR (octMulR (M₁.1 *ᵥ x) (M₂.1 *ᵥ y))) :
    (⟨blockAlbertMat 1 M₁.1 M₂.1 M₃.1, blockAlbertMat_mem_orth 1 M₁ M₂ M₃⟩ : Matrix.orthogonalGroup (Fin 27) ℝ) ∈ CompactF4 := by
  have hcyc (A B C : Matrix.orthogonalGroup (Fin 8) ℝ)
      (h : ∀ x y : OctR, C.1 *ᵥ octConjR (octMulR x y) = octConjR (octMulR (A.1 *ᵥ x) (B.1 *ᵥ y)))
      (y z : OctR) : A.1 *ᵥ octConjR (octMulR y z) = octConjR (octMulR (B.1 *ᵥ y) (C.1 *ᵥ z)) := by
    have hdot (x : OctR) : dotProduct (A.1 *ᵥ x) (A.1 *ᵥ octConjR (octMulR y z)) =
        dotProduct (A.1 *ᵥ x) (octConjR (octMulR (B.1 *ᵥ y) (C.1 *ᵥ z))) := by
      rw [orth_dot A, dot_octConjR_mul_cyc, dot_octConjR_mul_cyc, ← orth_dot C, h x y,
        dot_octConjR_mul_cyc (C.1 *ᵥ z), dot_octConjR_mul_cyc (A.1 *ᵥ x)]
    funext i; have h1 := hdot (A.1ᵀ *ᵥ Pi.single i 1)
    rw [Matrix.mulVec_mulVec, orth_mul_t A, Matrix.one_mulVec, single_dotProduct, single_dotProduct] at h1; simpa using h1
  have htri1 := hcyc M₁ M₂ M₃ htri; have htri2 := hcyc M₂ M₃ M₁ htri1
  intro X Y; apply albert_ext; simp only [toAlbert_blockAlbertMat_mulVec, Matrix.one_mulVec, albertMul, toAlbert_ofAlbert]
  exact Prod.ext (funext fun k => by fin_cases k <;> simp [orth_dot])
    (Prod.ext (by simp only [Matrix.mulVec_add, Matrix.mulVec_smul, htri1])
      (Prod.ext (by simp only [Matrix.mulVec_add, Matrix.mulVec_smul, htri2]) (by simp only [Matrix.mulVec_add, Matrix.mulVec_smul, htri])))

/-- Diagonal embedding `g2ToF4 : CompactG2 →* CompactF4` acting simultaneously on all three octonion blocks. -/
def g2OctMat (g : CompactG2) : Mat8R :=
  Matrix.of fun i j => Fin.cases (Fin.cases 1 (fun _ => 0) j) (fun a => Fin.cases 0 (fun b => g.1.1 a b) j) i
lemma octRe_g2OctMat (g : CompactG2) (x : OctR) : octRe (g2OctMat g *ᵥ x) = octRe x := by
  simp [octRe, g2OctMat, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
lemma octIm_g2OctMat (g : CompactG2) (x : OctR) : octIm (g2OctMat g *ᵥ x) = g.1.1 *ᵥ octIm x := funext fun a => by
  simp [octIm, g2OctMat, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
private lemma g2OctMat_one : g2OctMat 1 = 1 := by
  ext i j; refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;>
    simp [g2OctMat, Matrix.one_apply, Fin.succ_inj, Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]
private lemma g2OctMat_mul (g h : CompactG2) : g2OctMat (g * h) = g2OctMat g * g2OctMat h := by
  ext i j; refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;>
    simp [g2OctMat, Matrix.mul_apply, Fin.sum_univ_succ]
private lemma g2OctMat_mem_orth (g : CompactG2) : g2OctMat g ∈ Matrix.orthogonalGroup (Fin 8) ℝ := by
  have hT : (g2OctMat g)ᵀ = g2OctMat g⁻¹ := by
    ext i j; refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;> simp [g2OctMat]
  rw [Matrix.mem_orthogonalGroup_iff, hT, ← g2OctMat_mul, mul_inv_cancel, g2OctMat_one]
private lemma g2OctMat_conj_mul (g : CompactG2) (x y : OctR) :
    g2OctMat g *ᵥ octConjR (octMulR x y) = octConjR (octMulR (g2OctMat g *ᵥ x) (g2OctMat g *ᵥ y)) := by
  refine octExt (by simp [octRe_g2OctMat, octConjR, octMulR, octIm_g2OctMat, orth_dot g.1]) ?_
  simp only [octIm_g2OctMat, octConjR, octMulR, octIm_mkOct, octRe_g2OctMat, Matrix.mulVec_neg, Matrix.mulVec_add, Matrix.mulVec_smul]
  rw [g.2]

def g2ToF4 : CompactG2 →* CompactF4 where
  toFun g := ⟨⟨blockAlbertMat 1 (g2OctMat g) (g2OctMat g) (g2OctMat g),
    blockAlbertMat_mem_orth 1 ⟨_, g2OctMat_mem_orth g⟩ ⟨_, g2OctMat_mem_orth g⟩ ⟨_, g2OctMat_mem_orth g⟩⟩,
    blockAlbert_mem_compactF4 (M₁ := ⟨_, g2OctMat_mem_orth g⟩) (M₂ := ⟨_, g2OctMat_mem_orth g⟩) (M₃ := ⟨_, g2OctMat_mem_orth g⟩)
      (g2OctMat_conj_mul g)⟩
  map_one' := Subtype.ext <| Subtype.ext <| by simp [g2OctMat_one, blockAlbertMat_one]
  map_mul' g h := Subtype.ext <| Subtype.ext <| by
    change blockAlbertMat 1 (g2OctMat (g * h)) _ _ = blockAlbertMat 1 (g2OctMat g) _ _ * blockAlbertMat 1 (g2OctMat h) _ _
    rw [blockAlbertMat_mul, one_mul, g2OctMat_mul]

theorem g2ToF4_injective : Function.Injective g2ToF4 := fun g h hgh =>
  Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun b => by
    have h1 := congrArg (fun f : CompactF4 => octIm (toAlbert (f.1.1 *ᵥ albertOff1 (mkOct 0 (basis7 b)))).2.1) hgh
    simpa [g2ToF4, albertOff1, toAlbert_blockAlbertMat_mulVec, octIm_g2OctMat, basis7] using h1

/-- Sign-flip involutions `f4SignFlip s` (`σ₁ : (u₁, -u₂, -u₃)` and `σ₂ : (-u₁, u₂, -u₃)`). -/
def f4SignFlip (s : Fin 3 → ℝ) (hs0 : s 0 ^ 2 = 1) (hs1 : s 1 ^ 2 = 1) (hs2 : s 2 ^ 2 = 1) (hprod : s 0 * s 1 * s 2 = 1) : CompactF4 :=
  let mk (c : ℝ) (hc : c ^ 2 = 1) : Matrix.orthogonalGroup (Fin 8) ℝ :=
    ⟨c • 1, by rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul, show c * c = c ^ 2 by ring, hc, one_smul]⟩
  ⟨⟨blockAlbertMat 1 (mk (s 0) hs0).1 (mk (s 1) hs1).1 (mk (s 2) hs2).1,
    blockAlbertMat_mem_orth 1 (mk (s 0) hs0) (mk (s 1) hs1) (mk (s 2) hs2)⟩,
   blockAlbert_mem_compactF4 fun x y => by
    change (s 2 • (1 : Mat8R)) *ᵥ octConjR (octMulR x y) = octConjR (octMulR ((s 0 • (1 : Mat8R)) *ᵥ x) ((s 1 • (1 : Mat8R)) *ᵥ y))
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.one_mulVec, Matrix.one_mulVec,
      octMulR_smul_left, octMulR_smul_right, octConjR_smul, octConjR_smul, smul_smul]; congr 1; nlinarith [hs2, hprod]⟩

def f4Sigma1 : CompactF4 := f4SignFlip ![1, -1, -1] (by norm_num) (by norm_num) (by simp) (by simp)
def f4Sigma2 : CompactF4 := f4SignFlip ![-1, 1, -1] (by norm_num) (by norm_num) (by simp) (by simp)
theorem f4Sigma1_act (X : Vec27R) :
    toAlbert (f4Sigma1.1.1 *ᵥ X) = ((toAlbert X).1, (toAlbert X).2.1, -(toAlbert X).2.2.1, -(toAlbert X).2.2.2) := by
  simp [f4Sigma1, f4SignFlip, toAlbert_blockAlbertMat_mulVec, Matrix.neg_mulVec]
theorem f4Sigma2_act (X : Vec27R) :
    toAlbert (f4Sigma2.1.1 *ᵥ X) = ((toAlbert X).1, -(toAlbert X).2.1, (toAlbert X).2.2.1, -(toAlbert X).2.2.2) := by
  simp [f4Sigma2, f4SignFlip, toAlbert_blockAlbertMat_mulVec, Matrix.neg_mulVec]


end
end EverythingIsALie.CompactLie.F4Group
