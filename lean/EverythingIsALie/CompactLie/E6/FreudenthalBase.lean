/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.F4.JordanBase

/-!
# Complexified Albert Algebra `J₃(𝕆)_ℂ`, Freudenthal Cubic Form, Compact `E₆`, Haar Measure, and `F₄ ↪ E₆`

Foundational layer for the compact exceptional Lie group `CompactE6`:
1. Complexified octonions `OctC := Fin 8 → ℂ` and 27D complexified Albert algebra `J₃(𝕆)_ℂ ≅ ℂ²⁷`
   with `ℂ`-bilinear Jordan product `albertMulC`, `ℂ`-linear trace `albertTraceC`, and the
   Freudenthal cubic determinant `albertDetC` with its explicit block formula on `(a₀, a₁, a₂; x₁, x₂, x₃)`.
2. `CompactE6` as the closed subgroup of `Matrix.unitaryGroup (Fin 27) ℂ` preserving `albertDetC`,
   its compactness, Hausdorff, second-countable topological group structure, and its unique
   canonical bi-invariant Mathlib Haar probability measure `e6HaarMeasure`.
3. Injective embedding `f4ToE6 : CompactF4 →* CompactE6`, entrywise complex-conjugation involution
   `e6ChargeConj : CompactE6 ≃* CompactE6`, and the exact fixed-point subgroup characterization
   `e6ChargeConj g = g ↔ g ∈ Set.range f4ToE6` via the Freudenthal cross product.
-/

namespace EverythingIsALie.CompactLie.E6Group
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open MeasureTheory TopologicalSpace EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group
open EverythingIsALie.CompactLie.F4Group
noncomputable section

abbrev Vec7C := Fin 7 → ℂ
abbrev OctC := Fin 8 → ℂ
abbrev Mat8C := Matrix (Fin 8) (Fin 8) ℂ
abbrev Vec27C := Fin 27 → ℂ
abbrev Mat27C := Matrix (Fin 27) (Fin 27) ℂ
abbrev AlbertC := (Fin 3 → ℂ) × OctC × OctC × OctC

/-! ### 1. Complexified Octonions `OctC`, Albert Algebra `J₃(𝕆)_ℂ`, and Freudenthal Cubic `albertDetC` -/

def octCrossC (u v : Vec7C) : Vec7C := fun k => ∑ i : Fin 7, ∑ j : Fin 7, (octEps i j k : ℂ) * u i * v j
def octPhiC (u v w : Vec7C) : ℂ := dotProduct (octCrossC u v) w

lemma octCrossC_add_left (u₁ u₂ v : Vec7C) : octCrossC (u₁ + u₂) v = octCrossC u₁ v + octCrossC u₂ v := funext fun _ => by simp only [octCrossC, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
lemma octCrossC_add_right (u v₁ v₂ : Vec7C) : octCrossC u (v₁ + v₂) = octCrossC u v₁ + octCrossC u v₂ := funext fun _ => by simp only [octCrossC, Pi.add_apply, mul_add, Finset.sum_add_distrib]
lemma octCrossC_smul_left (c : ℂ) (u v : Vec7C) : octCrossC (c • u) v = c • octCrossC u v := funext fun _ => by simp only [octCrossC, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
lemma octCrossC_smul_right (c : ℂ) (u v : Vec7C) : octCrossC u (c • v) = c • octCrossC u v := funext fun _ => by simp only [octCrossC, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
lemma octCrossC_skew (u v : Vec7C) : octCrossC u v = -octCrossC v u := by
  funext k; simp only [octCrossC, Pi.neg_apply, ← Finset.sum_neg_distrib]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [octEps_swap12]; push_cast; ring
lemma octPhiC_cycle (u v w : Vec7C) : octPhiC v w u = octPhiC u v w := by
  simp only [octPhiC, dotProduct, octCrossC, Finset.sum_mul]; rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans <| Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by rw [← octEps_cycle k i _, ← octEps_cycle i _ k]; ring
lemma octPhiC_swap23 (u v w : Vec7C) : octPhiC u w v = -octPhiC u v w := by
  rw [← octPhiC_cycle, show octPhiC w v u = -octPhiC v w u by simp only [octPhiC, dotProduct, octCrossC_skew w v, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib], octPhiC_cycle]
lemma octCrossC_ofReal (u v : Vec7R) : octCrossC (fun i => (u i : ℂ)) (fun i => (v i : ℂ)) = fun k => (octCross u v k : ℂ) := funext fun k => by simp [octCrossC, octCross]
lemma octCrossC_star (u v : Vec7C) : octCrossC (fun i => star (u i)) (fun i => star (v i)) = fun k => star (octCrossC u v k) := funext fun k => by simp [octCrossC, mul_assoc]

def octReC (x : OctC) : ℂ := x 0
def octImC (x : OctC) : Vec7C := fun i => x i.succ
def mkOctC (a : ℂ) (u : Vec7C) : OctC := Fin.cons a u
def octOneC : OctC := Pi.single 0 1
def octConjC (x : OctC) : OctC := mkOctC (octReC x) (-octImC x)
def octMulC (x y : OctC) : OctC :=
  mkOctC (octReC x * octReC y - dotProduct (octImC x) (octImC y))
    (octReC x • octImC y + octReC y • octImC x + octCrossC (octImC x) (octImC y))

lemma mkOctC_eta (x : OctC) : mkOctC (octReC x) (octImC x) = x := Fin.cons_self_tail x
@[simp] lemma mkOctC_zero (a : ℂ) (u : Vec7C) : mkOctC a u 0 = a := rfl
@[simp] lemma mkOctC_succ (a : ℂ) (u : Vec7C) (i : Fin 7) : mkOctC a u i.succ = u i := rfl
@[simp] lemma octReC_mkOctC (a : ℂ) (u : Vec7C) : octReC (mkOctC a u) = a := rfl
@[simp] lemma octImC_mkOctC (a : ℂ) (u : Vec7C) : octImC (mkOctC a u) = u := funext fun _ => rfl
lemma octExtC {x y : OctC} (h0 : octReC x = octReC y) (h1 : octImC x = octImC y) : x = y := by rw [← mkOctC_eta x, ← mkOctC_eta y, h0, h1]
lemma dotProduct_octC (x y : OctC) : dotProduct x y = octReC x * octReC y + dotProduct (octImC x) (octImC y) := by
  simpa [dotProduct, octReC, octImC] using Fin.sum_univ_succ fun i : Fin 8 => x i * y i
lemma octConjC_conj (x : OctC) : octConjC (octConjC x) = x := octExtC rfl (by simp [octConjC])
lemma octConjC_add (x y : OctC) : octConjC (x + y) = octConjC x + octConjC y := octExtC rfl (funext fun i => by change -(x i.succ + y i.succ) = -x i.succ + -y i.succ; ring)
lemma octConjC_smul (c : ℂ) (x : OctC) : octConjC (c • x) = c • octConjC x := octExtC rfl (funext fun i => by change -(c * x i.succ) = c * -x i.succ; ring)
lemma octConjC_one : octConjC octOneC = octOneC := octExtC rfl (funext fun i => by simp [octConjC, octImC, octOneC])
lemma octConjC_mul (x y : OctC) : octConjC (octMulC x y) = octMulC (octConjC y) (octConjC x) := by
  refine octExtC (by simp [octConjC, octMulC, dotProduct_comm, mul_comm]) ?_
  have hc : octCrossC (-octImC y) (-octImC x) = -octCrossC (octImC x) (octImC y) := by
    have h1 := octCrossC_smul_left (-1) (octImC y) (-octImC x); have h2 := octCrossC_smul_right (-1) (octImC y) (octImC x)
    simp only [neg_one_smul] at h1 h2; rw [h1, h2, neg_neg, octCrossC_skew]
  simp only [octConjC, octMulC, octImC_mkOctC, octReC_mkOctC, hc]; ext i; simp; ring
lemma octMulC_add_left (x₁ x₂ y : OctC) : octMulC (x₁ + x₂) y = octMulC x₁ y + octMulC x₂ y :=
  octExtC (by simp only [octMulC, octReC, Pi.add_apply, mkOctC_zero, show octImC (x₁ + x₂) = octImC x₁ + octImC x₂ from rfl, add_dotProduct]; ring)
    (funext fun i => by change (x₁ 0 + x₂ 0) * y i.succ + y 0 * (x₁ i.succ + x₂ i.succ) + octCrossC (octImC x₁ + octImC x₂) (octImC y) i =
      (x₁ 0 * y i.succ + y 0 * x₁ i.succ + octCrossC (octImC x₁) (octImC y) i) + (x₂ 0 * y i.succ + y 0 * x₂ i.succ + octCrossC (octImC x₂) (octImC y) i); rw [octCrossC_add_left]; simp only [Pi.add_apply]; ring)
lemma octMulC_add_right (x y₁ y₂ : OctC) : octMulC x (y₁ + y₂) = octMulC x y₁ + octMulC x y₂ :=
  octExtC (by simp only [octMulC, octReC, Pi.add_apply, mkOctC_zero, show octImC (y₁ + y₂) = octImC y₁ + octImC y₂ from rfl, dotProduct_add]; ring)
    (funext fun i => by change x 0 * (y₁ i.succ + y₂ i.succ) + (y₁ 0 + y₂ 0) * x i.succ + octCrossC (octImC x) (octImC y₁ + octImC y₂) i =
      (x 0 * y₁ i.succ + y₁ 0 * x i.succ + octCrossC (octImC x) (octImC y₁) i) + (x 0 * y₂ i.succ + y₂ 0 * x i.succ + octCrossC (octImC x) (octImC y₂) i); rw [octCrossC_add_right]; simp only [Pi.add_apply]; ring)
lemma octMulC_smul_left (c : ℂ) (x y : OctC) : octMulC (c • x) y = c • octMulC x y :=
  octExtC (by simp only [octMulC, octReC, Pi.smul_apply, smul_eq_mul, mkOctC_zero, show octImC (c • x) = c • octImC x from rfl, smul_dotProduct]; ring)
    (funext fun i => by change (c * x 0) * y i.succ + y 0 * (c * x i.succ) + octCrossC (c • octImC x) (octImC y) i =
      c * (x 0 * y i.succ + y 0 * x i.succ + octCrossC (octImC x) (octImC y) i); rw [octCrossC_smul_left]; simp only [Pi.smul_apply, smul_eq_mul]; ring)
lemma octMulC_smul_right (c : ℂ) (x y : OctC) : octMulC x (c • y) = c • octMulC x y :=
  octExtC (by simp only [octMulC, octReC, Pi.smul_apply, smul_eq_mul, mkOctC_zero, show octImC (c • y) = c • octImC y from rfl, dotProduct_smul]; ring)
    (funext fun i => by change x 0 * (c * y i.succ) + (c * y 0) * x i.succ + octCrossC (octImC x) (c • octImC y) i =
      c * (x 0 * y i.succ + y 0 * x i.succ + octCrossC (octImC x) (octImC y) i); rw [octCrossC_smul_right]; simp only [Pi.smul_apply, smul_eq_mul]; ring)
lemma octMulC_one_left (x : OctC) : octMulC octOneC x = x := by
  have h0 : octReC octOneC = 1 := rfl
  have h1 : octImC octOneC = 0 := funext fun i => by simp [octImC, octOneC]
  exact octExtC (by simp [octMulC, h0, h1]) (by simp [octMulC, h0, h1, show octCrossC 0 (octImC x) = 0 by simpa using octCrossC_smul_left 0 0 (octImC x)])
lemma dot_octConjC (x y : OctC) : dotProduct (octConjC x) (octConjC y) = dotProduct x y := by simp [dotProduct_octC, octConjC]
lemma dot_octMulC_left (x y z : OctC) : dotProduct (octMulC x y) z = dotProduct y (octMulC (octConjC x) z) := by
  rw [dotProduct_octC, dotProduct_octC]
  simp only [octMulC, octConjC, octReC_mkOctC, octImC_mkOctC, add_dotProduct, smul_dotProduct, dotProduct_add,
    dotProduct_smul, dotProduct_neg, neg_dotProduct, smul_eq_mul]
  have hphi : dotProduct (octImC y) (octCrossC (-octImC x) (octImC z)) = dotProduct (octCrossC (octImC x) (octImC y)) (octImC z) := by
    rw [show octCrossC (-octImC x) (octImC z) = -octCrossC (octImC x) (octImC z) by simpa using octCrossC_smul_left (-1) (octImC x) (octImC z),
      dotProduct_neg, dotProduct_comm (octImC y)]
    change -octPhiC (octImC x) (octImC z) (octImC y) = octPhiC (octImC x) (octImC y) (octImC z)
    rw [octPhiC_swap23, neg_neg]
  rw [hphi, dotProduct_comm (octImC x) (octImC y), dotProduct_comm (octImC y) (octImC z), dotProduct_comm (octImC x) (octImC z)]; ring
lemma dot_octConjC_mul_cyc (x y z : OctC) :
    dotProduct x (octConjC (octMulC y z)) = dotProduct y (octConjC (octMulC z x)) := by
  rw [octConjC_mul, dotProduct_comm, dot_octMulC_left, octConjC_conj, ← dot_octConjC, octConjC_conj]

lemma octConjC_ofReal (x : OctR) : octConjC (fun i => (x i : ℂ)) = fun i => (octConjR x i : ℂ) :=
  octExtC rfl (funext fun i => by change -(x i.succ : ℂ) = ((mkOct (octRe x) (-octIm x) i.succ : ℝ) : ℂ); simp [mkOct, octIm])
lemma octMulC_ofReal (x y : OctR) : octMulC (fun i => (x i : ℂ)) (fun i => (y i : ℂ)) = fun i => (octMulR x y i : ℂ) :=
  octExtC (by change (x 0 : ℂ) * (y 0 : ℂ) - dotProduct (fun i : Fin 7 => (x i.succ : ℂ)) (fun i : Fin 7 => (y i.succ : ℂ)) = ((x 0 * y 0 - dotProduct (octIm x) (octIm y) : ℝ) : ℂ); simp [octIm, dotProduct])
    (funext fun i => by
      change (x 0 : ℂ) * (y i.succ : ℂ) + (y 0 : ℂ) * (x i.succ : ℂ) + octCrossC (fun j : Fin 7 => (x j.succ : ℂ)) (fun j : Fin 7 => (y j.succ : ℂ)) i =
        ((x 0 * y i.succ + y 0 * x i.succ + octCross (octIm x) (octIm y) i : ℝ) : ℂ)
      rw [show (fun j : Fin 7 => (x j.succ : ℂ)) = fun j => (octIm x j : ℂ) from rfl,
        show (fun j : Fin 7 => (y j.succ : ℂ)) = fun j => (octIm y j : ℂ) from rfl, octCrossC_ofReal]; push_cast; rfl)
lemma octConjC_star (x : OctC) : octConjC (fun i => star (x i)) = fun i => star (octConjC x i) :=
  octExtC rfl (funext fun i => by change -star (x i.succ) = star (-x i.succ); simp)
lemma octMulC_star (x y : OctC) : octMulC (fun i => star (x i)) (fun i => star (y i)) = fun i => star (octMulC x y i) :=
  octExtC (by change star (x 0) * star (y 0) - dotProduct (fun i : Fin 7 => star (x i.succ)) (fun i : Fin 7 => star (y i.succ)) = star (x 0 * y 0 - dotProduct (octImC x) (octImC y)); simp [octImC, dotProduct])
    (funext fun i => by
      change star (x 0) * star (y i.succ) + star (y 0) * star (x i.succ) + octCrossC (fun j : Fin 7 => star (x j.succ)) (fun j : Fin 7 => star (y j.succ)) i =
        star (x 0 * y i.succ + y 0 * x i.succ + octCrossC (octImC x) (octImC y) i)
      rw [show (fun j : Fin 7 => star (x j.succ)) = fun j => star (octImC x j) from rfl,
        show (fun j : Fin 7 => star (y j.succ)) = fun j => star (octImC y j) from rfl, octCrossC_star]; simp [mul_comm])

/-- Complex coordinate equivalence `(Fin 3 → ℂ) × OctC³ ≃ Vec27C` and complexified Albert operations. -/
def toAlbertC (X : Vec27C) : AlbertC :=
  (fun k => X (albertEquiv (Sum.inl k)), fun i => X (albertEquiv (Sum.inr (Sum.inl i))),
   fun i => X (albertEquiv (Sum.inr (Sum.inr (Sum.inl i)))), fun i => X (albertEquiv (Sum.inr (Sum.inr (Sum.inr i)))))
def ofAlbertC (a : AlbertC) : Vec27C := fun idx =>
  match albertEquiv.symm idx with
  | Sum.inl k => a.1 k | Sum.inr (Sum.inl i) => a.2.1 i
  | Sum.inr (Sum.inr (Sum.inl i)) => a.2.2.1 i | Sum.inr (Sum.inr (Sum.inr i)) => a.2.2.2 i
@[simp] lemma toAlbertC_ofAlbertC (a : AlbertC) : toAlbertC (ofAlbertC a) = a := by
  rcases a with ⟨d, u₁, u₂, u₃⟩
  exact Prod.ext (funext fun _ => by simp [toAlbertC, ofAlbertC])
    (Prod.ext (funext fun _ => by simp [toAlbertC, ofAlbertC])
      (Prod.ext (funext fun _ => by simp [toAlbertC, ofAlbertC]) (funext fun _ => by simp [toAlbertC, ofAlbertC])))
@[simp] lemma ofAlbertC_toAlbertC (X : Vec27C) : ofAlbertC (toAlbertC X) = X := by
  funext idx; simp only [ofAlbertC, toAlbertC]
  have e := congrArg X (albertEquiv.apply_symm_apply idx)
  cases h : albertEquiv.symm idx with
  | inl _ => rw [h] at e; exact e
  | inr r => cases r with | inl _ => rw [h] at e; exact e | inr r2 => cases r2 with | inl _ => rw [h] at e; exact e | inr _ => rw [h] at e; exact e
lemma albertC_ext {X Y : Vec27C} (h : toAlbertC X = toAlbertC Y) : X = Y := by
  rw [← ofAlbertC_toAlbertC X, ← ofAlbertC_toAlbertC Y, h]
lemma toAlbertC_add (X Y : Vec27C) :
    toAlbertC (X + Y) = ((toAlbertC X).1 + (toAlbertC Y).1, (toAlbertC X).2.1 + (toAlbertC Y).2.1,
      (toAlbertC X).2.2.1 + (toAlbertC Y).2.2.1, (toAlbertC X).2.2.2 + (toAlbertC Y).2.2.2) := rfl
lemma toAlbertC_smul (c : ℂ) (X : Vec27C) :
    toAlbertC (c • X) = (c • (toAlbertC X).1, c • (toAlbertC X).2.1, c • (toAlbertC X).2.2.1, c • (toAlbertC X).2.2.2) := rfl
lemma dotProduct_eq_albertC (X Y : Vec27C) :
    dotProduct X Y = dotProduct (toAlbertC X).1 (toAlbertC Y).1 + dotProduct (toAlbertC X).2.1 (toAlbertC Y).2.1 +
      dotProduct (toAlbertC X).2.2.1 (toAlbertC Y).2.2.1 + dotProduct (toAlbertC X).2.2.2 (toAlbertC Y).2.2.2 := by
  unfold dotProduct; rw [← Equiv.sum_comp albertEquiv]; simp only [Fintype.sum_sum_type, toAlbertC]; ring

def vecOfReal (X : Vec27R) : Vec27C := fun i => (X i : ℂ)
def vecConj (X : Vec27C) : Vec27C := fun i => star (X i)
def albertTraceC (X : Vec27C) : ℂ := (toAlbertC X).1 0 + (toAlbertC X).1 1 + (toAlbertC X).1 2
def albertOneC : Vec27C := ofAlbertC (![1, 1, 1], 0, 0, 0)
def albertEC (k : Fin 3) : Vec27C := ofAlbertC (Pi.single k 1, 0, 0, 0)
def albertOff1C (u : OctC) : Vec27C := ofAlbertC (0, u, 0, 0)
def albertOff2C (u : OctC) : Vec27C := ofAlbertC (0, 0, u, 0)
def albertOff3C (u : OctC) : Vec27C := ofAlbertC (0, 0, 0, u)

def albertMulC (X Y : Vec27C) : Vec27C :=
  let a := toAlbertC X; let b := toAlbertC Y
  ofAlbertC
    (![a.1 0 * b.1 0 + (dotProduct a.2.2.1 b.2.2.1 + dotProduct a.2.2.2 b.2.2.2) / 2,
       a.1 1 * b.1 1 + (dotProduct a.2.2.2 b.2.2.2 + dotProduct a.2.1 b.2.1) / 2,
       a.1 2 * b.1 2 + (dotProduct a.2.1 b.2.1 + dotProduct a.2.2.1 b.2.2.1) / 2],
     ((a.1 1 + a.1 2) / 2) • b.2.1 + ((b.1 1 + b.1 2) / 2) • a.2.1 + (albertScale : ℂ) • (octConjC (octMulC b.2.2.1 a.2.2.2) + octConjC (octMulC a.2.2.1 b.2.2.2)),
     ((a.1 2 + a.1 0) / 2) • b.2.2.1 + ((b.1 2 + b.1 0) / 2) • a.2.2.1 + (albertScale : ℂ) • (octConjC (octMulC b.2.2.2 a.2.1) + octConjC (octMulC a.2.2.2 b.2.1)),
     ((a.1 0 + a.1 1) / 2) • b.2.2.2 + ((b.1 0 + b.1 1) / 2) • a.2.2.2 + (albertScale : ℂ) • (octConjC (octMulC b.2.1 a.2.2.1) + octConjC (octMulC a.2.1 b.2.2.1)))

theorem albertTraceC_mul_eq_dot (X Y : Vec27C) : albertTraceC (albertMulC X Y) = dotProduct X Y := by
  rw [dotProduct_eq_albertC]; simp [albertTraceC, albertMulC, dotProduct, Fin.sum_univ_three]; ring
theorem albertTraceC_add (X Y : Vec27C) : albertTraceC (X + Y) = albertTraceC X + albertTraceC Y := by simp [albertTraceC, toAlbertC_add]; ring
theorem albertTraceC_smul (c : ℂ) (X : Vec27C) : albertTraceC (c • X) = c * albertTraceC X := by simp [albertTraceC, toAlbertC_smul]; ring
theorem albertTraceC_ofReal (X : Vec27R) : albertTraceC (vecOfReal X) = (albertTrace X : ℂ) := by simp [albertTraceC, albertTrace, toAlbertC, toAlbert, vecOfReal]

theorem albertMulC_comm (X Y : Vec27C) : albertMulC X Y = albertMulC Y X := albertC_ext <| by
  simp only [albertMulC, toAlbertC_ofAlbertC]
  exact Prod.ext (funext fun k => by fin_cases k <;> simp [dotProduct_comm] <;> ring)
    (Prod.ext (by ext i; simp; ring) (Prod.ext (by ext i; simp; ring) (by ext i; simp; ring)))
theorem albertMulC_add_left (X₁ X₂ Y : Vec27C) : albertMulC (X₁ + X₂) Y = albertMulC X₁ Y + albertMulC X₂ Y := albertC_ext <| by
  simp only [albertMulC, toAlbertC_add, toAlbertC_ofAlbertC]
  refine Prod.ext (funext fun k => by fin_cases k <;> simp [add_dotProduct] <;> ring) (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    (ext i; simp only [octMulC_add_left, octMulC_add_right, octConjC_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
theorem albertMulC_add_right (X Y₁ Y₂ : Vec27C) : albertMulC X (Y₁ + Y₂) = albertMulC X Y₁ + albertMulC X Y₂ := by
  rw [albertMulC_comm, albertMulC_add_left, albertMulC_comm Y₁, albertMulC_comm Y₂]
theorem albertMulC_smul_left (c : ℂ) (X Y : Vec27C) : albertMulC (c • X) Y = c • albertMulC X Y := albertC_ext <| by
  simp only [albertMulC, toAlbertC_smul, toAlbertC_ofAlbertC]
  refine Prod.ext (funext fun k => by fin_cases k <;> simp [smul_dotProduct] <;> ring) (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    (ext i; simp only [octMulC_smul_left, octMulC_smul_right, octConjC_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring)
theorem albertMulC_smul_right (c : ℂ) (X Y : Vec27C) : albertMulC X (c • Y) = c • albertMulC X Y := by
  rw [albertMulC_comm, albertMulC_smul_left, albertMulC_comm]
theorem albertMulC_ofReal (X Y : Vec27R) : albertMulC (vecOfReal X) (vecOfReal Y) = vecOfReal (albertMul X Y) := albertC_ext <| by
  have hd (u v : OctR) : dotProduct (fun i : Fin 8 => (u i : ℂ)) (fun i : Fin 8 => (v i : ℂ)) = ((dotProduct u v : ℝ) : ℂ) := by simp [dotProduct]
  have htr : toAlbertC (vecOfReal (albertMul X Y)) =
      (fun k => ((toAlbert (albertMul X Y)).1 k : ℂ), fun i => ((toAlbert (albertMul X Y)).2.1 i : ℂ),
       fun i => ((toAlbert (albertMul X Y)).2.2.1 i : ℂ), fun i => ((toAlbert (albertMul X Y)).2.2.2 i : ℂ)) := rfl
  rw [htr]; simp only [albertMulC, albertMul, toAlbertC_ofAlbertC, toAlbert_ofAlbert]
  refine Prod.ext (funext fun k => by fin_cases k <;> simp [toAlbertC, toAlbert, vecOfReal, hd])
    (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    (ext i; simp only [toAlbertC, toAlbert, vecOfReal, octMulC_ofReal, octConjC_ofReal, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; rfl)

/-- **Freudenthal cubic determinant** on the complexified 27D Albert algebra `J₃(𝕆)_ℂ`. -/
def albertDetC (X : Vec27C) : ℂ :=
  ((1 : ℂ) / 6) * (albertTraceC X ^ 3 - 3 * albertTraceC X * albertTraceC (albertMulC X X) +
    2 * albertTraceC (albertMulC X (albertMulC X X)))

/-- Exact block formula for `albertDetC` in orthonormal `J₃(𝕆)_ℂ` coordinates `(a₀, a₁, a₂; x₁, x₂, x₃)`. -/
theorem albertDetC_eq_blocks (X : Vec27C) :
    let a := (toAlbertC X).1; let x₁ := (toAlbertC X).2.1
    let x₂ := (toAlbertC X).2.2.1; let x₃ := (toAlbertC X).2.2.2
    albertDetC X = a 0 * a 1 * a 2 -
      ((1 : ℂ) / 2) * (a 0 * dotProduct x₁ x₁ + a 1 * dotProduct x₂ x₂ + a 2 * dotProduct x₃ x₃) +
      ((Real.sqrt 2 : ℂ) / 2) * dotProduct x₁ (octConjC (octMulC x₂ x₃)) := by
  dsimp only; unfold albertDetC
  rw [albertTraceC_mul_eq_dot, albertTraceC_mul_eq_dot, dotProduct_eq_albertC, dotProduct_eq_albertC]
  simp only [albertTraceC, albertMulC, toAlbertC_ofAlbertC, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hd (u v : Fin 3 → ℂ) : dotProduct u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by simp [dotProduct, Fin.sum_univ_three]
  rw [hd (toAlbertC X).1 (toAlbertC X).1, hd (toAlbertC X).1 _]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hc2 : dotProduct (toAlbertC X).2.2.1 (octConjC (octMulC (toAlbertC X).2.2.2 (toAlbertC X).2.1)) =
      dotProduct (toAlbertC X).2.1 (octConjC (octMulC (toAlbertC X).2.2.1 (toAlbertC X).2.2.2)) := (dot_octConjC_mul_cyc _ _ _).symm
  have hc3 : dotProduct (toAlbertC X).2.2.2 (octConjC (octMulC (toAlbertC X).2.1 (toAlbertC X).2.2.1)) =
      dotProduct (toAlbertC X).2.1 (octConjC (octMulC (toAlbertC X).2.2.1 (toAlbertC X).2.2.2)) := dot_octConjC_mul_cyc _ _ _
  rw [hc2, hc3, albertScale]; push_cast; ring

theorem albertDetC_smul (c : ℂ) (X : Vec27C) : albertDetC (c • X) = c ^ 3 * albertDetC X := by
  unfold albertDetC
  rw [albertMulC_smul_left, albertMulC_smul_right, albertMulC_smul_left, albertMulC_smul_right, albertMulC_smul_right,
    albertTraceC_smul, albertTraceC_smul, albertTraceC_smul, albertTraceC_smul, albertTraceC_smul, albertTraceC_smul]; ring
theorem albertDetC_one : albertDetC albertOneC = 1 := by rw [albertDetC_eq_blocks]; simp [albertOneC]
theorem albertDetC_conj (X : Vec27C) : albertDetC (vecConj X) = star (albertDetC X) := by
  rw [albertDetC_eq_blocks, albertDetC_eq_blocks]
  have hd (u v : OctC) : dotProduct (fun i => star (u i)) (fun i => star (v i)) = star (dotProduct u v) := by simp [dotProduct]
  have hd0 (k : Fin 3) : (toAlbertC (vecConj X)).1 k = star ((toAlbertC X).1 k) := rfl
  rw [hd0 0, hd0 1, hd0 2, show (toAlbertC (vecConj X)).2.1 = fun i => star ((toAlbertC X).2.1 i) from rfl,
    show (toAlbertC (vecConj X)).2.2.1 = fun i => star ((toAlbertC X).2.2.1 i) from rfl,
    show (toAlbertC (vecConj X)).2.2.2 = fun i => star ((toAlbertC X).2.2.2 i) from rfl, octMulC_star, octConjC_star, hd, hd, hd, hd]; simp

/-! ### 2. Concrete `CompactE6 ⊂ U(27)`, Topology, and Unique Bi-Invariant Haar Measure -/

def blockAlbertMatC (D : Matrix (Fin 3) (Fin 3) ℂ) (M₁ M₂ M₃ : Mat8C) : Mat27C :=
  Matrix.reindex albertEquiv albertEquiv (Matrix.fromBlocks D 0 0 (Matrix.fromBlocks M₁ 0 0 (Matrix.fromBlocks M₂ 0 0 M₃)))
lemma blockAlbertMatC_one : blockAlbertMatC 1 1 1 1 = 1 := by simp only [blockAlbertMatC, Matrix.fromBlocks_one, Matrix.reindex_apply]; ext i j; simp [Matrix.one_apply]
lemma blockAlbertMatC_mul (D D' : Matrix (Fin 3) (Fin 3) ℂ) (M₁ M₂ M₃ M₁' M₂' M₃' : Mat8C) :
    blockAlbertMatC D M₁ M₂ M₃ * blockAlbertMatC D' M₁' M₂' M₃' = blockAlbertMatC (D * D') (M₁ * M₁') (M₂ * M₂') (M₃ * M₃') := by
  simp only [blockAlbertMatC, Matrix.reindex_apply, Matrix.submatrix_mul_equiv _ _ _ albertEquiv.symm]; congr 1; simp [Matrix.fromBlocks_multiply]
lemma blockAlbertMatC_conjTranspose (D : Matrix (Fin 3) (Fin 3) ℂ) (M₁ M₂ M₃ : Mat8C) :
    (blockAlbertMatC D M₁ M₂ M₃)ᴴ = blockAlbertMatC Dᴴ M₁ᴴ M₂ᴴ M₃ᴴ := by
  simp only [blockAlbertMatC, Matrix.conjTranspose_reindex, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero]
lemma blockAlbertMatC_trace (D : Matrix (Fin 3) (Fin 3) ℂ) (M₁ M₂ M₃ : Mat8C) :
    (blockAlbertMatC D M₁ M₂ M₃).trace = D.trace + M₁.trace + M₂.trace + M₃.trace := by
  unfold Matrix.trace Matrix.diag blockAlbertMatC; rw [← Equiv.sum_comp albertEquiv]
  simp only [Fintype.sum_sum_type, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂]; ring
lemma blockAlbertMatC_det (D : Matrix (Fin 3) (Fin 3) ℂ) (M₁ M₂ M₃ : Mat8C) :
    (blockAlbertMatC D M₁ M₂ M₃).det = D.det * M₁.det * M₂.det * M₃.det := by
  simp only [blockAlbertMatC, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]; ring
lemma toAlbertC_blockAlbertMatC_mulVec (D : Matrix (Fin 3) (Fin 3) ℂ) (M₁ M₂ M₃ : Mat8C) (X : Vec27C) :
    toAlbertC (blockAlbertMatC D M₁ M₂ M₃ *ᵥ X) =
      (D *ᵥ (toAlbertC X).1, M₁ *ᵥ (toAlbertC X).2.1, M₂ *ᵥ (toAlbertC X).2.2.1, M₃ *ᵥ (toAlbertC X).2.2.2) := by
  have hmv (s : Fin 3 ⊕ (Fin 8 ⊕ (Fin 8 ⊕ Fin 8))) :
      (blockAlbertMatC D M₁ M₂ M₃ *ᵥ X) (albertEquiv s) =
        ((Matrix.fromBlocks D 0 0 (Matrix.fromBlocks M₁ 0 0 (Matrix.fromBlocks M₂ 0 0 M₃))) *ᵥ (X ∘ albertEquiv)) s := by
    simp only [blockAlbertMatC, Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    rw [← Equiv.sum_comp albertEquiv]; simp
  refine Prod.ext (funext fun k => ?_) (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_)))
  · change (blockAlbertMatC D M₁ M₂ M₃ *ᵥ X) (albertEquiv (Sum.inl k)) = _; rw [hmv, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]; simp [Matrix.mulVec, dotProduct, toAlbertC]
  · change (blockAlbertMatC D M₁ M₂ M₃ *ᵥ X) (albertEquiv (Sum.inr (Sum.inl i))) = _; rw [hmv, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]; simp [Matrix.mulVec, dotProduct, toAlbertC]
  · change (blockAlbertMatC D M₁ M₂ M₃ *ᵥ X) (albertEquiv (Sum.inr (Sum.inr (Sum.inl i)))) = _; rw [hmv, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]; simp [Matrix.mulVec, dotProduct, toAlbertC]
  · change (blockAlbertMatC D M₁ M₂ M₃ *ᵥ X) (albertEquiv (Sum.inr (Sum.inr (Sum.inr i)))) = _; rw [hmv, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]; simp [Matrix.mulVec, dotProduct, toAlbertC]

lemma unit_mul_h (U : Matrix.unitaryGroup (Fin 27) ℂ) : U.1 * U.1ᴴ = 1 := by have h := U.2; rwa [Matrix.mem_unitaryGroup_iff] at h
lemma unit_h_mul (U : Matrix.unitaryGroup (Fin 27) ℂ) : U.1ᴴ * U.1 = 1 := by have h := U.2; rwa [Matrix.mem_unitaryGroup_iff'] at h
lemma unit_inv_val (U : Matrix.unitaryGroup (Fin 27) ℂ) : (U⁻¹).1 = U.1ᴴ := rfl

/-- The compact exceptional Lie group `CompactE6` as the subgroup of `U(27)` preserving the
Freudenthal cubic determinant `albertDetC` on `J₃(𝕆)_ℂ`. -/
def CompactE6 : Subgroup (Matrix.unitaryGroup (Fin 27) ℂ) where
  carrier := { U | ∀ X : Vec27C, albertDetC (U.1 *ᵥ X) = albertDetC X }
  one_mem' _ := by simp
  mul_mem' {U V} hU hV X := by change albertDetC ((U.1 * V.1) *ᵥ X) = albertDetC X; rw [← Matrix.mulVec_mulVec, hU, hV]
  inv_mem' {U} hU X := by
    rw [unit_inv_val]
    have h1 : U.1 *ᵥ (U.1ᴴ *ᵥ X) = X := by rw [Matrix.mulVec_mulVec, unit_mul_h U, Matrix.one_mulVec]
    calc albertDetC (U.1ᴴ *ᵥ X) = albertDetC (U.1 *ᵥ (U.1ᴴ *ᵥ X)) := (hU _).symm
      _ = albertDetC X := by rw [h1]

lemma mem_compactE6_iff (U : Matrix.unitaryGroup (Fin 27) ℂ) :
    U ∈ CompactE6 ↔ ∀ X : Vec27C, albertDetC (U.1 *ᵥ X) = albertDetC X := Iff.rfl

private lemma continuous_mulVec_unit27 (v : Vec27C) : Continuous (fun U : Matrix.unitaryGroup (Fin 27) ℂ => U.1 *ᵥ v) := by
  refine continuous_pi fun i => ?_; simp only [Matrix.mulVec, dotProduct]
  exact continuous_finsetSum _ fun j _ => Continuous.mul ((continuous_apply j).comp ((continuous_apply i).comp
    (continuous_subtype_val : Continuous fun U : Matrix.unitaryGroup (Fin 27) ℂ => (U.1 : Mat27C)))) continuous_const
private lemma continuous_octMulC : Continuous (fun p : OctC × OctC => octMulC p.1 p.2) := by
  have hdot : Continuous (fun p : Vec7C × Vec7C => dotProduct p.1 p.2) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)
  have hcr : Continuous (fun p : Vec7C × Vec7C => octCrossC p.1 p.2) := continuous_pi fun _ => continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => (continuous_const.mul ((continuous_apply i).comp continuous_fst)).mul ((continuous_apply j).comp continuous_snd)
  have him : Continuous octImC := continuous_pi fun i => continuous_apply i.succ
  refine continuous_pi fun k => Fin.cases ?_ (fun i => ?_) k
  · exact (((continuous_apply 0).comp continuous_fst).mul ((continuous_apply 0).comp continuous_snd)).sub (hdot.comp ((him.comp continuous_fst).prodMk (him.comp continuous_snd)))
  · exact ((((continuous_apply 0).comp continuous_fst).mul ((continuous_apply i.succ).comp continuous_snd)).add
      (((continuous_apply 0).comp continuous_snd).mul ((continuous_apply i.succ).comp continuous_fst))).add
      ((continuous_apply i).comp (hcr.comp ((him.comp continuous_fst).prodMk (him.comp continuous_snd))))
private lemma continuous_albertDetC : Continuous albertDetC := by
  have hdot8 : Continuous (fun p : OctC × OctC => dotProduct p.1 p.2) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)
  have hconj : Continuous octConjC := continuous_pi fun k => Fin.cases (continuous_apply 0) (fun i => (continuous_apply i.succ).neg) k
  have hd (k : Fin 3) : Continuous (fun X : Vec27C => (toAlbertC X).1 k) := continuous_apply _
  have hu1 : Continuous (fun X : Vec27C => (toAlbertC X).2.1) := continuous_pi fun _ => continuous_apply _
  have hu2 : Continuous (fun X : Vec27C => (toAlbertC X).2.2.1) := continuous_pi fun _ => continuous_apply _
  have hu3 : Continuous (fun X : Vec27C => (toAlbertC X).2.2.2) := continuous_pi fun _ => continuous_apply _
  have hEq : albertDetC = fun X => (toAlbertC X).1 0 * (toAlbertC X).1 1 * (toAlbertC X).1 2 -
      ((1 : ℂ) / 2) * ((toAlbertC X).1 0 * dotProduct (toAlbertC X).2.1 (toAlbertC X).2.1 +
        (toAlbertC X).1 1 * dotProduct (toAlbertC X).2.2.1 (toAlbertC X).2.2.1 +
        (toAlbertC X).1 2 * dotProduct (toAlbertC X).2.2.2 (toAlbertC X).2.2.2) +
      ((Real.sqrt 2 : ℂ) / 2) * dotProduct (toAlbertC X).2.1 (octConjC (octMulC (toAlbertC X).2.2.1 (toAlbertC X).2.2.2)) :=
    funext albertDetC_eq_blocks
  rw [hEq]
  exact (((((hd 0).mul (hd 1)).mul (hd 2)).sub (continuous_const.mul
    ((((hd 0).mul (hdot8.comp (hu1.prodMk hu1))).add ((hd 1).mul (hdot8.comp (hu2.prodMk hu2)))).add
      ((hd 2).mul (hdot8.comp (hu3.prodMk hu3)))))).add
    (continuous_const.mul (hdot8.comp (hu1.prodMk (hconj.comp (continuous_octMulC.comp (hu2.prodMk hu3)))))))

/-- `CompactE6` is closed in `U(27)`, hence compact Hausdorff second-countable and a topological group. -/
theorem isClosed_compactE6 : IsClosed (CompactE6 : Set (Matrix.unitaryGroup (Fin 27) ℂ)) := by
  have hEq : (CompactE6 : Set (Matrix.unitaryGroup (Fin 27) ℂ)) = ⋂ (X : Vec27C), { U | albertDetC (U.1 *ᵥ X) = albertDetC X } := by
    ext U; simp [mem_compactE6_iff]
  rw [hEq]; exact isClosed_iInter fun X => isClosed_eq (continuous_albertDetC.comp (continuous_mulVec_unit27 X)) continuous_const

instance instCompactSpaceCompactE6 : CompactSpace CompactE6 := isCompact_iff_compactSpace.mp isClosed_compactE6.isCompact
instance instT2SpaceCompactE6 : T2Space CompactE6 := inferInstance
instance instSecondCountableCompactE6 : SecondCountableTopology CompactE6 := by
  have : SecondCountableTopology (Matrix (Fin 27) (Fin 27) ℂ) := (inferInstance : SecondCountableTopology (Fin 27 → Fin 27 → ℂ))
  have : SecondCountableTopology (Matrix.unitaryGroup (Fin 27) ℂ) := Topology.IsInducing.subtypeVal.secondCountableTopology
  exact Topology.IsInducing.subtypeVal.secondCountableTopology
instance instIsTopologicalGroupUnitaryGroup27 : IsTopologicalGroup (Matrix.unitaryGroup (Fin 27) ℂ) where
  continuous_mul := Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).matrix_mul (continuous_subtype_val.comp continuous_snd)) _
  continuous_inv := Continuous.subtype_mk (continuous_star.comp continuous_subtype_val) _
instance instIsTopologicalGroupCompactE6 : IsTopologicalGroup CompactE6 := inferInstance
instance instMeasurableSpaceCompactE6 : MeasurableSpace CompactE6 := borel CompactE6
instance instBorelSpaceCompactE6 : BorelSpace CompactE6 := ⟨rfl⟩
private def e6UnivPositiveCompact : PositiveCompacts CompactE6 := ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

/-- The unique canonical normalized bi-invariant Haar probability measure on `CompactE6`. -/
def e6HaarMeasure : Measure CompactE6 := Measure.haarMeasure e6UnivPositiveCompact
instance e6HaarMeasure_isHaarMeasure : Measure.IsHaarMeasure e6HaarMeasure := Measure.isHaarMeasure_haarMeasure _
instance e6HaarMeasure_isProbability : IsProbabilityMeasure e6HaarMeasure := ⟨Measure.haarMeasure_self⟩
theorem e6HaarMeasure_unique (μ : Measure CompactE6) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] :
    μ = e6HaarMeasure := Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ e6HaarMeasure
instance e6HaarMeasure_isMulRightInvariant : Measure.IsMulRightInvariant e6HaarMeasure := by
  refine ⟨fun g => ?_⟩; let μ' : Measure CompactE6 := Measure.map (· * g) e6HaarMeasure
  have : IsProbabilityMeasure μ' := ⟨by simp only [μ', Measure.map_apply (continuous_mul_const g).measurable MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : Measure.IsMulLeftInvariant μ' := ⟨fun h => by
    change Measure.map (h * ·) (Measure.map (· * g) e6HaarMeasure) = Measure.map (· * g) e6HaarMeasure
    rw [Measure.map_map (continuous_const_mul h).measurable (continuous_mul_const g).measurable,
      show (fun x : CompactE6 => h * x) ∘ (fun x => x * g) = (fun x => x * g) ∘ (fun x => h * x) from funext fun x => (mul_assoc h x g).symm,
      ← Measure.map_map (continuous_mul_const g).measurable (continuous_const_mul h).measurable, Measure.IsMulLeftInvariant.map_mul_left_eq_self h]⟩
  have : Measure.IsHaarMeasure μ' := Measure.isHaarMeasure_of_isCompact_nonempty_interior μ' Set.univ isCompact_univ (by simp) (by simp [measure_univ]) (by simp [measure_univ])
  exact e6HaarMeasure_unique μ'

/-! ### 3. `CompactF4 ↪ CompactE6`, Outer Charge Conjugation `e6ChargeConj`, and Fixed-Point Theorem -/

lemma realMat_mulVec_ofReal (A : Mat27R) (X : Vec27R) : A.map Complex.ofReal *ᵥ vecOfReal X = vecOfReal (A *ᵥ X) :=
  funext fun i => by simp [vecOfReal, Matrix.mulVec, dotProduct]
lemma realMat_mul_ofReal (A B : Mat27R) : (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]
lemma vec27C_decomp (X : Vec27C) : X = vecOfReal (fun i => (X i).re) + Complex.I • vecOfReal (fun i => (X i).im) :=
  funext fun i => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vecOfReal, mul_comm Complex.I]; exact (Complex.re_add_im (X i)).symm

/-- Injective embedding `f4ToE6 : CompactF4 →* CompactE6` via complexification of real `O(27)` matrices. -/
def f4ToE6 : CompactF4 →* CompactE6 where
  toFun g :=
    let U : Matrix.unitaryGroup (Fin 27) ℂ := ⟨g.1.1.map Complex.ofReal, by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
      have hH : (g.1.1.map Complex.ofReal)ᴴ = g.1.1ᵀ.map Complex.ofReal := by ext i j; simp
      rw [hH, ← realMat_mul_ofReal, orth_mul_t g.1]; ext i j; by_cases h : i = j <;> simp [Matrix.one_apply, h]⟩
    have hmul : ∀ X Y : Vec27C, U.1 *ᵥ albertMulC X Y = albertMulC (U.1 *ᵥ X) (U.1 *ᵥ Y) := fun X Y => by
      have hrr (a b : Vec27R) : U.1 *ᵥ albertMulC (vecOfReal a) (vecOfReal b) = albertMulC (U.1 *ᵥ vecOfReal a) (U.1 *ᵥ vecOfReal b) := by
        change g.1.1.map Complex.ofReal *ᵥ _ = _
        rw [albertMulC_ofReal, realMat_mulVec_ofReal, realMat_mulVec_ofReal, realMat_mulVec_ofReal, albertMulC_ofReal, g.2]
      rw [vec27C_decomp X, vec27C_decomp Y]
      simp only [albertMulC_add_left, albertMulC_add_right, albertMulC_smul_left, albertMulC_smul_right,
        Matrix.mulVec_add, Matrix.mulVec_smul, hrr]
    have htr : ∀ X : Vec27C, albertTraceC (U.1 *ᵥ X) = albertTraceC X := fun X => by
      have hr (a : Vec27R) : albertTraceC (U.1 *ᵥ vecOfReal a) = albertTraceC (vecOfReal a) := by
        change albertTraceC (g.1.1.map Complex.ofReal *ᵥ vecOfReal a) = _
        rw [realMat_mulVec_ofReal, albertTraceC_ofReal, albertTraceC_ofReal, compactF4_preserve_trace g]
      rw [vec27C_decomp X]; simp only [Matrix.mulVec_add, Matrix.mulVec_smul, albertTraceC_add, albertTraceC_smul, hr]
    ⟨U, fun X => by unfold albertDetC; rw [← hmul, ← hmul, htr, htr, htr]⟩
  map_one' := Subtype.ext <| Subtype.ext <| by ext i j; by_cases h : i = j <;> simp [h]
  map_mul' g h := Subtype.ext <| Subtype.ext <| realMat_mul_ofReal g.1.1 h.1.1

theorem f4ToE6_injective : Function.Injective f4ToE6 := fun g h hgh =>
  Subtype.ext <| Subtype.ext <| by
    ext i j; exact Complex.ofReal_injective (congrFun (congrFun (congrArg (fun f : CompactE6 => f.1.1) hgh) i) j)

/-- Entrywise complex conjugation automorphism `e6ChargeConj : CompactE6 ≃* CompactE6` (`27 ↔ 27̄`). -/
private def matConj (A : Mat27C) : Mat27C := A.map (starRingEnd ℂ)
private lemma matConj_mulVec (A : Mat27C) (X : Vec27C) : matConj A *ᵥ vecConj X = vecConj (A *ᵥ X) := funext fun i => by simp [matConj, vecConj, Matrix.mulVec, dotProduct]
private lemma matConj_invol (A : Mat27C) : matConj (matConj A) = A := by ext i j; simp [matConj]
private lemma matConj_mul (A B : Mat27C) : matConj (A * B) = matConj A * matConj B := by ext i j; simp [matConj, Matrix.mul_apply]
private lemma matConj_conjTranspose (A : Mat27C) : (matConj A)ᴴ = matConj Aᴴ := by ext i j; simp [matConj]
private lemma matConj_one : matConj 1 = 1 := by ext i j; by_cases h : i = j <;> simp [matConj, Matrix.one_apply, h]
private def e6ConjFun (g : CompactE6) : CompactE6 :=
  ⟨⟨matConj g.1.1, by rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, matConj_conjTranspose, ← matConj_mul, unit_mul_h g.1, matConj_one]⟩,
   fun X => by
     have hX : X = vecConj (vecConj X) := funext fun i => by simp [vecConj]
     conv_lhs => rw [hX]
     change albertDetC (matConj g.1.1 *ᵥ vecConj (vecConj X)) = _
     rw [matConj_mulVec, albertDetC_conj, g.2, ← albertDetC_conj, ← hX]⟩

def e6ChargeConj : CompactE6 ≃* CompactE6 where
  toFun := e6ConjFun; invFun := e6ConjFun
  left_inv g := Subtype.ext <| Subtype.ext <| matConj_invol g.1.1
  right_inv g := Subtype.ext <| Subtype.ext <| matConj_invol g.1.1
  map_mul' g h := Subtype.ext <| Subtype.ext <| matConj_mul g.1.1 h.1.1

theorem e6ChargeConj_involutive (g : CompactE6) : e6ChargeConj (e6ChargeConj g) = g := e6ChargeConj.left_inv g
theorem e6ChargeConj_trace (g : CompactE6) : (e6ChargeConj g).1.1.trace = star g.1.1.trace := by
  change ∑ i : Fin 27, star (g.1.1 i i) = star (∑ i : Fin 27, g.1.1 i i); simp

/-- Real Freudenthal determinant and bilinear cross product `X × Y` on `J₃(𝕆)` for the fixed-point theorem. -/
private def albertDetR (X : Vec27R) : ℝ :=
  (1 / 6) * (albertTrace X ^ 3 - 3 * albertTrace X * albertTrace (albertMul X X) +
    2 * albertTrace (albertMul X (albertMul X X)))
private def albertCrossR (X Y : Vec27R) : Vec27R :=
  albertMul X Y - ((1 / 2) * albertTrace X) • Y - ((1 / 2) * albertTrace Y) • X +
    ((1 / 2) * (albertTrace X * albertTrace Y - dotProduct X Y)) • albertOne

private lemma albertDetC_ofReal (X : Vec27R) : albertDetC (vecOfReal X) = (albertDetR X : ℂ) := by
  unfold albertDetC albertDetR; rw [albertMulC_ofReal, albertMulC_ofReal, albertTraceC_ofReal, albertTraceC_ofReal, albertTraceC_ofReal]; push_cast; rfl
private lemma albertMul_add_left_r (X₁ X₂ Y : Vec27R) : albertMul (X₁ + X₂) Y = albertMul X₁ Y + albertMul X₂ Y :=
  funext fun i => Complex.ofReal_injective <| by
    have h := congrFun (albertMulC_add_left (vecOfReal X₁) (vecOfReal X₂) (vecOfReal Y)) i
    rw [show vecOfReal X₁ + vecOfReal X₂ = vecOfReal (X₁ + X₂) from funext fun _ => by simp [vecOfReal], albertMulC_ofReal, albertMulC_ofReal, albertMulC_ofReal] at h; simpa [vecOfReal] using h
private lemma albertMul_add_right_r (X Y₁ Y₂ : Vec27R) : albertMul X (Y₁ + Y₂) = albertMul X Y₁ + albertMul X Y₂ := by rw [albertMul_comm, albertMul_add_left_r, albertMul_comm Y₁, albertMul_comm Y₂]
private lemma albertMul_smul_left_r (c : ℝ) (X Y : Vec27R) : albertMul (c • X) Y = c • albertMul X Y :=
  funext fun i => Complex.ofReal_injective <| by
    have h := congrFun (albertMulC_smul_left (c : ℂ) (vecOfReal X) (vecOfReal Y)) i
    rw [show (c : ℂ) • vecOfReal X = vecOfReal (c • X) from funext fun _ => by simp [vecOfReal], albertMulC_ofReal, albertMulC_ofReal] at h; simpa [vecOfReal] using h
private lemma albertTrace_add_r (X Y : Vec27R) : albertTrace (X + Y) = albertTrace X + albertTrace Y := by simp [albertTrace, toAlbert_add]; ring
private lemma albertTrace_smul_r (c : ℝ) (X : Vec27R) : albertTrace (c • X) = c * albertTrace X := by simp [albertTrace, toAlbert_smul]; ring

private lemma albertCrossR_polar (X Y Z : Vec27R) :
    dotProduct (albertCrossR X Y) Z =
      (1 / 2) * (albertDetR (X + Y + Z) - albertDetR (X + Y) - albertDetR (Y + Z) - albertDetR (Z + X) +
        albertDetR X + albertDetR Y + albertDetR Z) := by
  have hT (A B C : Vec27R) : albertTrace (albertMul A (albertMul B C)) = dotProduct (albertMul A B) C := by rw [albertTrace_mul_eq_dot, ← albert_trace_assoc]
  have hS (A B C : Vec27R) : dotProduct (albertMul A B) C = dotProduct (albertMul B C) A := by rw [albert_trace_assoc, dotProduct_comm]
  have hE (A B : Vec27R) : albertTrace (albertMul (A + B) (albertMul (A + B) (A + B))) =
      albertTrace (albertMul A (albertMul A A)) + 3 * dotProduct (albertMul A A) B +
      3 * dotProduct (albertMul B B) A + albertTrace (albertMul B (albertMul B B)) := by
    simp only [albertMul_add_left_r, albertMul_add_right_r, albertTrace_add_r]
    rw [hT A A B, hT A B A, hT B A A, hT A B B, hT B A B, hT B B A]
    have h1 : dotProduct (albertMul A B) A = dotProduct (albertMul A A) B := by rw [albertMul_comm A B, hS B A A]
    have h3 : dotProduct (albertMul A B) B = dotProduct (albertMul B B) A := by rw [hS]
    rw [show dotProduct (albertMul B A) A = dotProduct (albertMul A A) B by rw [albertMul_comm, h1],
      show dotProduct (albertMul B A) B = dotProduct (albertMul B B) A by rw [albertMul_comm, h3], h1, h3]; ring
  have hSq (A B : Vec27R) : albertTrace (albertMul (A + B) (A + B)) = dotProduct A A + 2 * dotProduct A B + dotProduct B B := by
    rw [albertTrace_mul_eq_dot, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm B A]; ring
  unfold albertDetR albertCrossR
  rw [hE (X + Y) Z, hE X Y, hE Y Z, hE Z X, hSq (X + Y) Z, hSq X Y, hSq Y Z, hSq Z X,
    albertTrace_mul_eq_dot X X, albertTrace_mul_eq_dot Y Y, albertTrace_mul_eq_dot Z Z]
  simp only [albertTrace_add_r, albertMul_add_left_r, albertMul_add_right_r, add_dotProduct, sub_dotProduct,
    dotProduct_add, smul_dotProduct, smul_eq_mul, albertMul_comm Y X, dotProduct_comm Y X, dotProduct_comm Z X]
  rw [show dotProduct albertOne Z = albertTrace Z by rw [dotProduct_comm, albertTrace_eq_dot]]; ring

private lemma albertCrossR_sum_diag : ∑ i : Fin 27, albertCrossR (Pi.single i 1) (Pi.single i 1) = (-4 : ℝ) • albertOne := by
  have hE (k : Fin 3) : albertCrossR (albertE k) (albertE k) = 0 := by
    have hmul : albertMul (albertE k) (albertE k) = albertE k := albert_ext <| Prod.ext (funext fun j => by fin_cases k <;> fin_cases j <;> simp [albertMul, albertE]) (by simp [albertMul, albertE])
    rw [albertCrossR, hmul, show albertTrace (albertE k) = 1 by fin_cases k <;> simp [albertTrace, albertE],
      show dotProduct (albertE k) (albertE k) = 1 by rw [dotProduct_eq_albert]; fin_cases k <;> simp [albertE, dotProduct, Fin.sum_univ_three]]
    funext idx; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]; ring
  have hoff1 (i : Fin 8) : albertCrossR (albertOff1 (Pi.single i 1)) (albertOff1 (Pi.single i 1)) = (-(1 / 2 : ℝ)) • albertE 0 := albert_ext <| by
    rw [albertCrossR, show albertTrace (albertOff1 (Pi.single i 1)) = 0 by simp [albertTrace, albertOff1], show dotProduct (albertOff1 (Pi.single i 1)) (albertOff1 (Pi.single i 1)) = 1 by rw [dotProduct_eq_albert]; simp [albertOff1, dotProduct_single]]
    simp only [mul_zero, zero_smul, sub_zero, zero_sub, toAlbert_add, toAlbert_smul, albertMul, albertOff1, albertOne, albertE, toAlbert_ofAlbert, dotProduct_single, mul_one, Pi.single_eq_same]; exact Prod.ext (funext fun k => by fin_cases k <;> (simp; try ring)) (by simp)
  have hoff2 (i : Fin 8) : albertCrossR (albertOff2 (Pi.single i 1)) (albertOff2 (Pi.single i 1)) = (-(1 / 2 : ℝ)) • albertE 1 := albert_ext <| by
    rw [albertCrossR, show albertTrace (albertOff2 (Pi.single i 1)) = 0 by simp [albertTrace, albertOff2], show dotProduct (albertOff2 (Pi.single i 1)) (albertOff2 (Pi.single i 1)) = 1 by rw [dotProduct_eq_albert]; simp [albertOff2, dotProduct_single]]
    simp only [mul_zero, zero_smul, sub_zero, zero_sub, toAlbert_add, toAlbert_smul, albertMul, albertOff2, albertOne, albertE, toAlbert_ofAlbert, dotProduct_single, mul_one, Pi.single_eq_same]; exact Prod.ext (funext fun k => by fin_cases k <;> (simp; try ring)) (by simp)
  have hoff3 (i : Fin 8) : albertCrossR (albertOff3 (Pi.single i 1)) (albertOff3 (Pi.single i 1)) = (-(1 / 2 : ℝ)) • albertE 2 := albert_ext <| by
    rw [albertCrossR, show albertTrace (albertOff3 (Pi.single i 1)) = 0 by simp [albertTrace, albertOff3], show dotProduct (albertOff3 (Pi.single i 1)) (albertOff3 (Pi.single i 1)) = 1 by rw [dotProduct_eq_albert]; simp [albertOff3, dotProduct_single]]
    simp only [mul_zero, zero_smul, sub_zero, zero_sub, toAlbert_add, toAlbert_smul, albertMul, albertOff3, albertOne, albertE, toAlbert_ofAlbert, dotProduct_single, mul_one, Pi.single_eq_same]; exact Prod.ext (funext fun k => by fin_cases k <;> (simp; try ring)) (by simp)
  have hsingle (s : Fin 3 ⊕ (Fin 8 ⊕ (Fin 8 ⊕ Fin 8))) :
      (Pi.single (albertEquiv s) (1 : ℝ) : Vec27R) = match s with
        | Sum.inl k => albertE k | Sum.inr (Sum.inl i) => albertOff1 (Pi.single i 1)
        | Sum.inr (Sum.inr (Sum.inl i)) => albertOff2 (Pi.single i 1) | Sum.inr (Sum.inr (Sum.inr i)) => albertOff3 (Pi.single i 1) := by
    rcases s with k | i | i | i <;>
      exact albert_ext (by
        simp only [albertE, albertOff1, albertOff2, albertOff3, toAlbert_ofAlbert]
        exact Prod.ext (funext fun _ => by simp [toAlbert, Pi.single_apply])
          (Prod.ext (funext fun _ => by simp [toAlbert, Pi.single_apply])
            (Prod.ext (funext fun _ => by simp [toAlbert, Pi.single_apply]) (funext fun _ => by simp [toAlbert, Pi.single_apply]))))
  rw [← Equiv.sum_comp albertEquiv]; simp_rw [hsingle]; simp only [Fintype.sum_sum_type, hE, hoff1, hoff2, hoff3,
    Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have h8 (v : Vec27R) : (8 : ℕ) • ((-(1 / 2 : ℝ)) • v) = (-4 : ℝ) • v := funext fun r => by simp [nsmul_eq_mul]; ring
  rw [h8, h8, h8]; apply albert_ext; simp only [toAlbert_add, toAlbert_smul, albertE, albertOne, toAlbert_ofAlbert]
  exact Prod.ext (funext fun k => by fin_cases k <;> simp) (by simp)

/-- **Exact Fixed-Point Subgroup Characterization:** `CompactF4` is the exact fixed-point subgroup
of outer charge conjugation `e6ChargeConj` inside `CompactE6`. -/
theorem e6ChargeConj_fix_iff_mem_range_f4ToE6 (g : CompactE6) :
    e6ChargeConj g = g ↔ g ∈ Set.range f4ToE6 := by
  constructor
  · intro hfix
    have hre : ∀ i j : Fin 27, ((g.1.1 i j).re : ℂ) = g.1.1 i j := fun i j =>
      Complex.conj_eq_iff_re.mp (congrFun (congrFun (congrArg (fun f : CompactE6 => f.1.1) hfix) i) j)
    let R : Mat27R := Matrix.of fun i j => (g.1.1 i j).re
    have hRmap : R.map Complex.ofReal = g.1.1 := by ext i j; exact hre i j
    have hRorth : R ∈ Matrix.orthogonalGroup (Fin 27) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff]; ext i j
      have hu := congrFun (congrFun (unit_mul_h g.1) i) j; rw [← hRmap] at hu
      have hH : (R.map Complex.ofReal)ᴴ = Rᵀ.map Complex.ofReal := by ext a b; simp
      rw [hH, ← realMat_mul_ofReal] at hu
      exact Complex.ofReal_injective (by by_cases h : i = j <;> simp [Matrix.one_apply, h] at hu ⊢ <;> exact hu)
    let Rg : Matrix.orthogonalGroup (Fin 27) ℝ := ⟨R, hRorth⟩
    have hRdet (X : Vec27R) : albertDetR (R *ᵥ X) = albertDetR X := Complex.ofReal_injective <| by
      rw [← albertDetC_ofReal, ← albertDetC_ofReal, ← realMat_mulVec_ofReal, hRmap]; exact g.2 (vecOfReal X)
    have hRcross (X Y : Vec27R) : R *ᵥ albertCrossR X Y = albertCrossR (R *ᵥ X) (R *ᵥ Y) := by
      have hdot (Z : Vec27R) : dotProduct (R *ᵥ albertCrossR X Y) (R *ᵥ Z) = dotProduct (albertCrossR (R *ᵥ X) (R *ᵥ Y)) (R *ᵥ Z) := by
        rw [orth_dot Rg, albertCrossR_polar, albertCrossR_polar, ← Matrix.mulVec_add, ← Matrix.mulVec_add,
          ← Matrix.mulVec_add, ← Matrix.mulVec_add, hRdet, hRdet, hRdet, hRdet, hRdet, hRdet, hRdet]
      funext i; have h1 := hdot (Rᵀ *ᵥ Pi.single i 1)
      rw [Matrix.mulVec_mulVec, orth_mul_t Rg, Matrix.one_mulVec, dotProduct_single, dotProduct_single] at h1; simpa using h1
    have hcomm (X Y : Vec27R) : albertCrossR X Y = albertCrossR Y X := by
      simp only [albertCrossR, albertMul_comm X Y, dotProduct_comm X Y]; funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hbil_l (X₁ X₂ Y : Vec27R) : albertCrossR (X₁ + X₂) Y = albertCrossR X₁ Y + albertCrossR X₂ Y := by
      simp only [albertCrossR, albertMul_add_left_r, albertTrace_add_r, add_dotProduct]; funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hsm_l (c : ℝ) (X Y : Vec27R) : albertCrossR (c • X) Y = c • albertCrossR X Y := by
      simp only [albertCrossR, albertMul_smul_left_r, albertTrace_smul_r, smul_dotProduct]; funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hcross_sum_l : ∀ (s : Finset (Fin 27)) (f : Fin 27 → Vec27R) (Y : Vec27R),
        albertCrossR (∑ j ∈ s, f j) Y = ∑ j ∈ s, albertCrossR (f j) Y := fun s => by
      classical
      induction s using Finset.induction_on with
      | empty => intro _ Y; simpa using hsm_l 0 0 Y
      | insert a t ha ih => intro f Y; rw [Finset.sum_insert ha, hbil_l, ih, Finset.sum_insert ha]
    have hsum_inv : ∑ i : Fin 27, albertCrossR (R *ᵥ Pi.single i 1) (R *ᵥ Pi.single i 1) =
        ∑ j : Fin 27, albertCrossR (Pi.single j 1) (Pi.single j 1) := by
      have hcol (i : Fin 27) : R *ᵥ Pi.single i 1 = ∑ j : Fin 27, R j i • Pi.single j 1 :=
        funext fun r => by simp [Matrix.mulVec_single, Finset.sum_apply, Pi.single_apply]
      have hcross_sum_r (s : Finset (Fin 27)) (X : Vec27R) (f : Fin 27 → Vec27R) : albertCrossR X (∑ j ∈ s, f j) = ∑ j ∈ s, albertCrossR X (f j) := by
        simp_rw [hcomm X]; exact hcross_sum_l s f X
      have hsm_r (c : ℝ) (X Y : Vec27R) : albertCrossR X (c • Y) = c • albertCrossR X Y := by rw [hcomm, hsm_l, hcomm]
      simp_rw [hcol, hcross_sum_l, hcross_sum_r, hsm_l, hsm_r, smul_smul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_; rw [Finset.sum_comm]
      have hinner (k : Fin 27) : ∑ i : Fin 27, (R j i * R k i) • albertCrossR (Pi.single j 1) (Pi.single k 1) =
          (if j = k then (1 : ℝ) else 0) • albertCrossR (Pi.single j 1) (Pi.single k 1) := by
        rw [← Finset.sum_smul]
        simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (· • albertCrossR (Pi.single j 1) (Pi.single k 1)) (congrFun (congrFun (orth_mul_t Rg) j) k)
      simp_rw [hinner]; simp
    have hfix1 : R *ᵥ albertOne = albertOne := by
      have h4 : (-4 : ℝ) • (R *ᵥ albertOne) = (-4 : ℝ) • albertOne := by
        calc (-4 : ℝ) • (R *ᵥ albertOne) = R *ᵥ ((-4 : ℝ) • albertOne) := (Matrix.mulVec_smul R (-4) albertOne).symm
          _ = R *ᵥ ∑ i : Fin 27, albertCrossR (Pi.single i 1) (Pi.single i 1) := by rw [albertCrossR_sum_diag]
          _ = ∑ i : Fin 27, R *ᵥ albertCrossR (Pi.single i 1) (Pi.single i 1) := Matrix.mulVec_sum _ _ _
          _ = ∑ i : Fin 27, albertCrossR (R *ᵥ Pi.single i 1) (R *ᵥ Pi.single i 1) := Finset.sum_congr rfl fun i _ => hRcross _ _
          _ = ∑ j : Fin 27, albertCrossR (Pi.single j 1) (Pi.single j 1) := hsum_inv
          _ = (-4 : ℝ) • albertOne := albertCrossR_sum_diag
      exact funext fun i => by have := congrFun h4 i; simp only [Pi.smul_apply, smul_eq_mul] at this; linarith
    have hRtr (X : Vec27R) : albertTrace (R *ᵥ X) = albertTrace X := by
      rw [albertTrace_eq_dot, albertTrace_eq_dot]; conv_lhs => rw [← hfix1]; exact orth_dot Rg X albertOne
    have hRmul : Rg ∈ CompactF4 := fun X Y => by
      change R *ᵥ albertMul X Y = albertMul (R *ᵥ X) (R *ᵥ Y)
      have hrec (A B : Vec27R) : albertMul A B = albertCrossR A B + ((1 / 2) * albertTrace A) • B +
          ((1 / 2) * albertTrace B) • A - ((1 / 2) * (albertTrace A * albertTrace B - dotProduct A B)) • albertOne := by
        unfold albertCrossR; funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hdR : dotProduct (R *ᵥ X) (R *ᵥ Y) = dotProduct X Y := orth_dot Rg X Y
      rw [hrec X Y, hrec (R *ᵥ X) (R *ᵥ Y)]
      simp only [Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul, hRcross, hRtr, hdR, hfix1]
    exact ⟨⟨Rg, hRmul⟩, Subtype.ext <| Subtype.ext hRmap⟩
  · rintro ⟨f, rfl⟩
    exact Subtype.ext <| Subtype.ext <| by ext i j; simp [e6ChargeConj, e6ConjFun, matConj, f4ToE6]

end
end EverythingIsALie.CompactLie.E6Group
