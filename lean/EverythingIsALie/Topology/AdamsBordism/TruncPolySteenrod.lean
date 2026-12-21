/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Topology.Cobordism.WuAdemCobordismRelations
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Truncated Polynomial Rings, Binomial Steenrod Squares, and Spheres `S^d`

1. **Truncated Polynomial Ring `TruncPoly R n ≅ R[X] / (X^{n+1})`:**
   Explicit coefficient-vector model with `CommRing`, `Algebra`, monomial product law
   `mono i a * mono j b = mono (i + j) (a * b)`, polynomial bridge `toPoly`, and coefficientwise
   linear map functor `TruncPoly.map`.
2. **Concrete Spheres `S^d` (`d ≥ 1`):**
   `sphereManifold d hd : PoincareSteenrodManifold d` over `𝔽₂[u]/(u²)`, proving `w_k(S^d) = 0`
   for all `k ≥ 1`.
3. **Binomial Steenrod Squares `rpSqOp`:**
   Defines `rpSqOp R n r` (`Sq^r(c · X^j) = C(j, r) • c · X^{j+r}`) over any `𝔽₂`-algebra `R`,
   proving `Sq⁰ = id`, the full Cartan formula via Vandermonde's identity, and the three low-degree
   Adem relations (`Sq¹ Sq¹ = 0`, `Sq¹ Sq² = Sq³`, `Sq² Sq² = Sq³ Sq¹`).
-/

namespace EverythingIsALie.Topology.WuAdemCobordism

open Polynomial
open scoped BigOperators

/-! ### Part 1: Truncated Polynomial Ring `TruncPoly R n ≅ R[X] / (X^{n+1})` -/

/-- Truncated polynomials `R[X] / (X^{n+1})` represented by their coefficient vector. -/
@[ext]
structure TruncPoly (R : Type) (n : ℕ) where
  coeff : Fin (n + 1) → R

namespace TruncPoly

def coeffNat {R : Type} [Zero R] {n : ℕ} (f : TruncPoly R n) (k : ℕ) : R :=
  if h : k < n + 1 then f.coeff ⟨k, h⟩ else 0

lemma coeffNat_of_lt {R : Type} [Zero R] {n : ℕ} (f : TruncPoly R n) {k : ℕ} (hk : k < n + 1) :
    f.coeffNat k = f.coeff ⟨k, hk⟩ := dif_pos hk

lemma coeffNat_fin {R : Type} [Zero R] {n : ℕ} (f : TruncPoly R n) (i : Fin (n + 1)) :
    f.coeffNat i.1 = f.coeff i := dif_pos i.2

/-- Monomial `r · X^k` in `TruncPoly R n` (vanishing when `k > n`). -/
def mono {R : Type} [Zero R] {n : ℕ} (k : ℕ) (r : R) : TruncPoly R n :=
  ⟨fun i => if i.1 = k then r else 0⟩

lemma mono_coeff {R : Type} [Zero R] {n : ℕ} (k : ℕ) (r : R) (i : Fin (n + 1)) :
    (mono (n := n) k r).coeff i = if i.1 = k then r else 0 := rfl

/-- Embedding into `Polynomial R` as a polynomial of degree `≤ n`. -/
noncomputable def toPoly {R : Type} [Semiring R] {n : ℕ} (f : TruncPoly R n) : Polynomial R :=
  ∑ i : Fin (n + 1), Polynomial.monomial i.1 (f.coeff i)

lemma toPoly_coeff {R : Type} [Semiring R] {n : ℕ} (f : TruncPoly R n) (k : ℕ) :
    (toPoly f).coeff k = f.coeffNat k := by
  rw [toPoly, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial]
  by_cases hk : k < n + 1
  · rw [coeffNat_of_lt f hk, Finset.sum_eq_single ⟨k, hk⟩]
    · simp
    · intro b _ hb; exact if_neg (fun h => hb (Fin.ext h))
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [coeffNat, dif_neg hk]
    exact Finset.sum_eq_zero fun b _ => if_neg (fun h : b.1 = k => hk (h ▸ b.2))

section RingInst

variable {R : Type} [CommRing R] {n : ℕ}

instance : Zero (TruncPoly R n) := ⟨⟨fun _ => 0⟩⟩
instance : One (TruncPoly R n) := ⟨⟨fun i => if i.1 = 0 then 1 else 0⟩⟩
instance : Add (TruncPoly R n) := ⟨fun f g => ⟨fun i => f.coeff i + g.coeff i⟩⟩
instance : Neg (TruncPoly R n) := ⟨fun f => ⟨fun i => -f.coeff i⟩⟩
instance : Sub (TruncPoly R n) := ⟨fun f g => ⟨fun i => f.coeff i - g.coeff i⟩⟩
instance : Mul (TruncPoly R n) :=
  ⟨fun f g => ⟨fun k => ∑ x ∈ Finset.antidiagonal k.1, f.coeffNat x.1 * g.coeffNat x.2⟩⟩

@[simp] lemma zero_coeff (i : Fin (n + 1)) : (0 : TruncPoly R n).coeff i = 0 := rfl
@[simp] lemma one_coeff (i : Fin (n + 1)) : (1 : TruncPoly R n).coeff i = if i.1 = 0 then 1 else 0 := rfl
@[simp] lemma add_coeff (f g : TruncPoly R n) (i : Fin (n + 1)) : (f + g).coeff i = f.coeff i + g.coeff i := rfl
@[simp] lemma neg_coeff (f : TruncPoly R n) (i : Fin (n + 1)) : (-f).coeff i = -f.coeff i := rfl
@[simp] lemma sub_coeff (f g : TruncPoly R n) (i : Fin (n + 1)) : (f - g).coeff i = f.coeff i - g.coeff i := rfl
lemma mul_coeff (f g : TruncPoly R n) (k : Fin (n + 1)) :
    (f * g).coeff k = ∑ x ∈ Finset.antidiagonal k.1, f.coeffNat x.1 * g.coeffNat x.2 := rfl

lemma toPoly_zero : toPoly (0 : TruncPoly R n) = 0 := by simp [toPoly]
lemma toPoly_one : toPoly (1 : TruncPoly R n) = 1 := by
  ext k; rw [toPoly_coeff, Polynomial.coeff_one]; unfold coeffNat
  by_cases h : k = 0
  · subst h; simp
  · split_ifs <;> simp [h]
lemma toPoly_add (f g : TruncPoly R n) : toPoly (f + g) = toPoly f + toPoly g := by
  ext k; simp only [toPoly_coeff, Polynomial.coeff_add, coeffNat]; split_ifs <;> simp
lemma mul_coeff_eq_toPoly (f g : TruncPoly R n) (k : Fin (n + 1)) :
    (f * g).coeff k = (toPoly f * toPoly g).coeff k.1 := by
  rw [mul_coeff, Polynomial.coeff_mul]
  exact Finset.sum_congr rfl fun x _ => by rw [toPoly_coeff, toPoly_coeff]

instance : CommRing (TruncPoly R n) where
  add_assoc f g h := by ext i; exact add_assoc _ _ _
  zero_add f := by ext i; exact zero_add _
  add_zero f := by ext i; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel f := by ext i; exact neg_add_cancel _
  sub_eq_add_neg f g := by ext i; exact sub_eq_add_neg _ _
  add_comm f g := by ext i; exact add_comm _ _
  left_distrib f g h := by
    ext k; simp only [mul_coeff_eq_toPoly, add_coeff, toPoly_add, mul_add, Polynomial.coeff_add]
  right_distrib f g h := by
    ext k; simp only [mul_coeff_eq_toPoly, add_coeff, toPoly_add, add_mul, Polynomial.coeff_add]
  zero_mul f := by ext k; simp [mul_coeff_eq_toPoly, toPoly_zero]
  mul_zero f := by ext k; simp [mul_coeff_eq_toPoly, toPoly_zero]
  mul_assoc f g h := by
    ext k
    have hL : ((f * g) * h).coeff k = ((toPoly f * toPoly g) * toPoly h).coeff k.1 := by
      rw [mul_coeff, Polynomial.coeff_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx1 : x.1 < n + 1 := lt_of_le_of_lt (Finset.mem_antidiagonal.mp hx ▸ Nat.le_add_right _ _) k.2
      rw [coeffNat_of_lt _ hx1, mul_coeff_eq_toPoly, toPoly_coeff]
    have hR : (f * (g * h)).coeff k = (toPoly f * (toPoly g * toPoly h)).coeff k.1 := by
      rw [mul_coeff, Polynomial.coeff_mul]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hx2 : x.2 < n + 1 := lt_of_le_of_lt (Finset.mem_antidiagonal.mp hx ▸ Nat.le_add_left _ _) k.2
      rw [coeffNat_of_lt _ hx2, mul_coeff_eq_toPoly, toPoly_coeff]
    rw [hL, hR, mul_assoc]
  one_mul f := by ext k; rw [mul_coeff_eq_toPoly, toPoly_one, one_mul, toPoly_coeff, coeffNat_fin]
  mul_one f := by ext k; rw [mul_coeff_eq_toPoly, toPoly_one, mul_one, toPoly_coeff, coeffNat_fin]
  mul_comm f g := by ext k; rw [mul_coeff_eq_toPoly, mul_coeff_eq_toPoly, mul_comm]

lemma mono_mul_mono (i j : ℕ) (a b : R) :
    mono (n := n) i a * mono (n := n) j b = mono (n := n) (i + j) (a * b) := by
  ext k
  rw [mul_coeff, mono_coeff]
  by_cases hk : k.1 = i + j
  · rw [if_pos hk, Finset.sum_eq_single (i, j)]
    · have hi : i < n + 1 := by omega
      have hj : j < n + 1 := by omega
      simp [coeffNat_of_lt _ hi, coeffNat_of_lt _ hj, mono_coeff]
    · intro x hx hne
      have hsum : x.1 + x.2 = k.1 := Finset.mem_antidiagonal.mp hx
      have h1 : x.1 < n + 1 := by omega
      have h2 : x.2 < n + 1 := by omega
      simp only [coeffNat_of_lt _ h1, coeffNat_of_lt _ h2, mono_coeff]
      by_cases hx1 : x.1 = i
      · have hx2 : x.2 ≠ j := fun h => hne (Prod.ext hx1 h)
        simp [hx1, hx2]
      · simp [hx1]
    · intro hmem; exact absurd (Finset.mem_antidiagonal.mpr hk.symm) hmem
  · rw [if_neg hk]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hsum : x.1 + x.2 = k.1 := Finset.mem_antidiagonal.mp hx
    have h1 : x.1 < n + 1 := by omega
    have h2 : x.2 < n + 1 := by omega
    simp only [coeffNat_of_lt _ h1, coeffNat_of_lt _ h2, mono_coeff]
    by_cases hx1 : x.1 = i
    · have hx2 : x.2 ≠ j := by omega
      simp [hx1, hx2]
    · simp [hx1]

instance instAlgebra {S : Type} [CommSemiring S] [Algebra S R] : Algebra S (TruncPoly R n) where
  smul s f := ⟨fun i => s • f.coeff i⟩
  algebraMap :=
    { toFun := fun s => ⟨fun i => if i.1 = 0 then algebraMap S R s else 0⟩
      map_one' := by ext i; simp
      map_mul' := fun a b => by
        ext k
        change (if k.1 = 0 then algebraMap S R (a * b) else 0) =
          (mono (n := n) 0 (algebraMap S R a) * mono (n := n) 0 (algebraMap S R b)).coeff k
        rw [mono_mul_mono, zero_add, mono_coeff, map_mul]
      map_zero' := by ext i; simp
      map_add' := fun a b => by
        ext i
        change (if i.1 = 0 then algebraMap S R (a + b) else 0) =
          (if i.1 = 0 then algebraMap S R a else 0) + (if i.1 = 0 then algebraMap S R b else 0)
        by_cases h : i.1 = 0 <;> simp [h, map_add] }
  commutes' _ _ := mul_comm _ _
  smul_def' s f := by
    ext k
    change s • f.coeff k = ∑ x ∈ Finset.antidiagonal k.1,
      (mono (n := n) 0 (algebraMap S R s)).coeffNat x.1 * f.coeffNat x.2
    rw [Finset.sum_eq_single (0, k.1)]
    · simp [coeffNat_of_lt _ (Nat.zero_lt_succ n), coeffNat_fin, mono_coeff, Algebra.smul_def]
    · intro x hx hne
      have hsum : x.1 + x.2 = k.1 := Finset.mem_antidiagonal.mp hx
      have hx0 : x.1 ≠ 0 := fun h => hne (Prod.ext h (by omega))
      simp [coeffNat_of_lt _ (show x.1 < n + 1 by omega), mono_coeff, hx0]
    · intro hmem; exact absurd (Finset.mem_antidiagonal.mpr (zero_add k.1)) hmem

@[simp] lemma smul_coeff {S : Type} [CommSemiring S] [Algebra S R]
    (s : S) (f : TruncPoly R n) (i : Fin (n + 1)) :
    (s • f).coeff i = s • f.coeff i := rfl

lemma sum_coeff {ι : Type*} (s : Finset ι) (f : ι → TruncPoly R n) (i : Fin (n + 1)) :
    (∑ a ∈ s, f a).coeff i = ∑ a ∈ s, (f a).coeff i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_coeff, ih]

/-- Coefficientwise action of a `ZMod 2`-linear map on `TruncPoly R n`. -/
def map [Algebra (ZMod 2) R] (φ : R →ₗ[ZMod 2] R) :
    TruncPoly R n →ₗ[ZMod 2] TruncPoly R n where
  toFun f := ⟨fun i => φ (f.coeff i)⟩
  map_add' f g := by ext i; exact φ.map_add _ _
  map_smul' c f := by ext i; exact φ.map_smul c _

end RingInst
end TruncPoly

/-! ### Part 2: Concrete Spheres `S^d` (`d ≥ 1`) -/

private lemma trunc1_mul_coeff0 (x y : TruncPoly (ZMod 2) 1) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  rw [TruncPoly.mul_coeff]
  change (∑ p ∈ Finset.antidiagonal 0, x.coeffNat p.1 * y.coeffNat p.2) = _
  simp [TruncPoly.coeffNat]

private lemma trunc1_mul_coeff1 (x y : TruncPoly (ZMod 2) 1) :
    (x * y).coeff 1 = x.coeff 0 * y.coeff 1 + x.coeff 1 * y.coeff 0 := by
  rw [TruncPoly.mul_coeff]
  change (∑ p ∈ Finset.antidiagonal 1, x.coeffNat p.1 * y.coeffNat p.2) = _
  rw [show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
    Finset.sum_pair (by decide : (0, 1) ≠ (1, 0))]
  simp [TruncPoly.coeffNat]

/-- Mod-2 cohomology algebra `H^*(S^d; 𝔽₂) ≅ 𝔽₂[u]/(u²)` (`deg u = d ≥ 1`). -/
def sphereManifold (d : ℕ) (hd : 1 ≤ d) : PoincareSteenrodManifold d where
  A := TruncPoly (ZMod 2) 1
  commRing := inferInstance
  algebra := inferInstance
  homog k :=
    { carrier := {f | (k ≠ 0 → f.coeff 0 = 0) ∧ (k ≠ d → f.coeff 1 = 0)}
      zero_mem' := ⟨fun _ => rfl, fun _ => rfl⟩
      add_mem' := fun {a b} ha hb =>
        ⟨fun h => by simp [ha.1 h, hb.1 h], fun h => by simp [ha.2 h, hb.2 h]⟩
      smul_mem' := fun c {x} hx =>
        ⟨fun h => by simp [hx.1 h], fun h => by simp [hx.2 h]⟩ }
  one_mem_homog := ⟨fun h => absurd rfl h, fun _ => rfl⟩
  mul_mem_homog := fun {i j x y} hx hy => by
    refine ⟨fun hij => ?_, fun hij => ?_⟩
    · rw [trunc1_mul_coeff0]
      by_cases hi : i = 0
      · rw [hy.1 (by omega), mul_zero]
      · rw [hx.1 hi, zero_mul]
    · rw [trunc1_mul_coeff1]
      have ht1 : x.coeff 0 * y.coeff 1 = 0 := by
        by_cases hi : i = 0
        · rw [hy.2 (by omega), mul_zero]
        · rw [hx.1 hi, zero_mul]
      have ht2 : x.coeff 1 * y.coeff 0 = 0 := by
        by_cases hj : j = 0
        · rw [hx.2 (by omega), zero_mul]
        · rw [hy.1 hj, mul_zero]
      rw [ht1, ht2, add_zero]
  homog_eq_zero_of_gt := fun {k x} hk hx => by
    ext i; fin_cases i
    · exact hx.1 (by omega)
    · exact hx.2 (by omega)
  evalTop := ⟨⟨fun f => f.coeff 1, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  evalTop_eq_zero_of_ne := fun {_ _} hk hx => hx.2 hk
  poincare_nondeg := fun {k x} hx hpair => by
    ext i; fin_cases i
    · by_cases hk : k = 0
      · subst hk
        have hu : TruncPoly.mono (n := 1) 1 (1 : ZMod 2) ∈
            {f : TruncPoly (ZMod 2) 1 | (d - 0 ≠ 0 → f.coeff 0 = 0) ∧ (d - 0 ≠ d → f.coeff 1 = 0)} :=
          ⟨fun _ => rfl, fun h => absurd (Nat.sub_zero d) h⟩
        have h : (x * TruncPoly.mono 1 1).coeff 1 = 0 := hpair (TruncPoly.mono 1 1) hu
        rw [trunc1_mul_coeff1] at h
        simpa [TruncPoly.mono_coeff] using h
      · exact hx.1 hk
    · by_cases hk : k = d
      · have h1 : (1 : TruncPoly (ZMod 2) 1) ∈
            {f : TruncPoly (ZMod 2) 1 | (d - k ≠ 0 → f.coeff 0 = 0) ∧ (d - k ≠ d → f.coeff 1 = 0)} :=
          ⟨fun h => absurd (by omega) h, fun _ => rfl⟩
        have h : (x * 1).coeff 1 = 0 := hpair 1 h1
        simpa [mul_one] using h
      · exact hx.2 hk
  Sq := fun r => if r = 0 then LinearMap.id else 0
  sq_mem_homog := fun {i _ _} hx => by
    by_cases hi : i = 0
    · subst hi; simpa using hx
    · simp [hi]
  sq_zero := fun _ => rfl
  sq_self := fun {k x} hx => by
    by_cases hk : k = 0
    · subst hk; simp only [↓reduceIte, LinearMap.id_apply]
      ext i; fin_cases i
      · change x.coeff 0 = (x ^ 2).coeff 0
        rw [sq, trunc1_mul_coeff0]
        have hz : ∀ a : ZMod 2, a = a * a := by decide
        exact hz _
      · change x.coeff 1 = (x ^ 2).coeff 1
        rw [sq, trunc1_mul_coeff1, hx.2 (by omega)]; simp
    · simp only [if_neg hk, LinearMap.zero_apply]
      ext i; fin_cases i
      · change (0 : ZMod 2) = (x ^ 2).coeff 0
        rw [sq, trunc1_mul_coeff0, hx.1 hk]; simp
      · change (0 : ZMod 2) = (x ^ 2).coeff 1
        rw [sq, trunc1_mul_coeff1, hx.1 hk]; simp
  sq_gt := fun {i k _} hki _ => by simp [show i ≠ 0 by omega]
  cartan := fun n _ _ => by
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, LinearMap.zero_apply]; symm
      refine Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i = 0
      · subst hi; simp
      · simp [hi]
  adem_1_1 := fun _ => by simp
  adem_1_2 := fun _ => by simp
  adem_2_2 := fun _ => by simp
  v := fun k => if k = 0 then 1 else 0
  v_zero := rfl
  v_mem_homog := fun k => by
    by_cases hk : k = 0
    · subst hk; exact ⟨fun h => absurd rfl h, fun _ => rfl⟩
    · simp [hk]
  wu_duality := fun {k _} _ _ => by
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk]

theorem sphereManifold_w_pos (d : ℕ) (hd : 1 ≤ d) {k : ℕ} (hk : 1 ≤ k) :
    (sphereManifold d hd).w k = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hi0 : i = 0
  · subst hi0; simp [sphereManifold, show k ≠ 0 by omega]
    rfl
  · simp [sphereManifold, hi0]
    rfl

/-! ### Part 3: Binomial Steenrod Operator `rpSqOp` (Cartan & Low-Degree Adem Relations) -/

private lemma adem_1_1_choose (j : ℕ) : (((j + 1).choose 1 * j.choose 1 : ℕ) : ZMod 2) = 0 := by
  rw [Nat.choose_one_right, Nat.choose_one_right, ZMod.natCast_eq_zero_iff]
  rcases Nat.even_mul_succ_self j with ⟨t, ht⟩
  exact ⟨t, by linarith⟩

private lemma adem_1_2_choose (j : ℕ) :
    (((j + 2).choose 1 * j.choose 2 : ℕ) : ZMod 2) = ((j.choose 3 : ℕ) : ZMod 2) := by
  rcases lt_or_ge j 2 with hj | hj
  · interval_cases j <;> decide
  · have h3 : 3 * j.choose 3 = (j - 2) * j.choose 2 := by
      have h := Nat.choose_succ_right_eq j 2; linarith
    have hcast := congrArg (Nat.cast : ℕ → ZMod 2) h3
    rw [Nat.choose_one_right]
    have h3z : (3 : ZMod 2) = 1 := by decide
    have hsub : ((j - 2 : ℕ) : ZMod 2) = (j : ZMod 2) + 2 := by
      have hc := congrArg (Nat.cast : ℕ → ZMod 2) (show j - 2 + 4 = j + 2 by omega)
      push_cast at hc; rw [show (4 : ZMod 2) = 0 by decide, add_zero] at hc; exact hc
    push_cast at hcast ⊢; rw [h3z, one_mul, hsub] at hcast; exact hcast.symm

private lemma choose_two_mod_two (j : ℕ) :
    ((j.choose 2 : ℕ) : ZMod 2) = if j % 4 = 0 ∨ j % 4 = 1 then 0 else 1 := by
  have hdiv : j = 4 * (j / 4) + j % 4 := (Nat.div_add_mod j 4).symm
  have hmod : j % 4 < 4 := Nat.mod_lt j (by decide)
  generalize j / 4 = q at hdiv; generalize j % 4 = r at hdiv hmod; subst hdiv
  rw [Nat.choose_two_right]
  have h2z : (2 : ZMod 2) = 0 := by decide
  interval_cases r
  · have h : (4 * q + 0) * (4 * q + 0 - 1) / 2 = 2 * (q * (4 * q - 1)) := by
      cases q with
      | zero => rfl
      | succ q =>
        rw [show 4 * (q + 1) + 0 = 4 * q + 4 by omega, show 4 * q + 4 - 1 = 4 * q + 3 by omega,
          show 4 * (q + 1) - 1 = 4 * q + 3 by omega]
        exact Nat.div_eq_of_eq_mul_left (by decide) (by ring)
    rw [h]; push_cast; simp [h2z]
  · have h : (4 * q + 1) * (4 * q + 1 - 1) / 2 = 2 * ((4 * q + 1) * q) := by
      rw [show 4 * q + 1 - 1 = 4 * q by omega]
      exact Nat.div_eq_of_eq_mul_left (by decide) (by ring)
    rw [h]; push_cast; simp [h2z]
  · have h : (4 * q + 2) * (4 * q + 2 - 1) / 2 = 2 * (4 * q * q + 3 * q) + 1 := by
      rw [show 4 * q + 2 - 1 = 4 * q + 1 by omega]
      exact Nat.div_eq_of_eq_mul_left (by decide) (by ring)
    rw [h]; push_cast; simp [h2z]
  · have h : (4 * q + 3) * (4 * q + 3 - 1) / 2 = 2 * (4 * q * q + 5 * q + 1) + 1 := by
      rw [show 4 * q + 3 - 1 = 4 * q + 2 by omega]
      exact Nat.div_eq_of_eq_mul_left (by decide) (by ring)
    rw [h]; push_cast; simp [h2z]

private lemma adem_2_2_choose (j : ℕ) :
    (((j + 2).choose 2 * j.choose 2 : ℕ) : ZMod 2) =
      (((j + 1).choose 3 * j.choose 1 : ℕ) : ZMod 2) := by
  have hL : (((j + 2).choose 2 * j.choose 2 : ℕ) : ZMod 2) = 0 := by
    push_cast; rw [choose_two_mod_two (j + 2), choose_two_mod_two j]
    have hm : j % 4 < 4 := Nat.mod_lt j (by decide)
    rw [show (j + 2) % 4 = (j % 4 + 2) % 4 by omega]
    generalize j % 4 = r at hm; interval_cases r <;> decide
  have hR : (((j + 1).choose 3 * j.choose 1 : ℕ) : ZMod 2) = 0 := by
    rw [Nat.cast_mul, ← adem_1_2_choose (j + 1), Nat.choose_one_right, Nat.choose_one_right,
      Nat.cast_mul]
    rcases Nat.even_or_odd j with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · have h0 : ((t + t : ℕ) : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr ⟨t, by omega⟩
      rw [h0, mul_zero]
    · have h0 : ((2 * t + 1 + 1 + 2 : ℕ) : ZMod 2) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr ⟨t + 2, by omega⟩
      rw [h0, zero_mul, zero_mul]
  rw [hL, hR]

/-- Binomial Steenrod square `Sq^r(c · X^j) = C(j, r) • c · X^{j+r}` on `TruncPoly R n` over any
`𝔽₂`-algebra `R`. -/
def rpSqOp (R : Type) [CommRing R] [Algebra (ZMod 2) R] (n r : ℕ) :
    TruncPoly R n →ₗ[ZMod 2] TruncPoly R n where
  toFun f := ⟨fun k =>
    if h : r ≤ k.1 then ((k.1 - r).choose r : ZMod 2) • f.coeff ⟨k.1 - r, by omega⟩ else 0⟩
  map_add' f g := by ext k; dsimp only [TruncPoly.add_coeff]; split_ifs <;> simp [smul_add]
  map_smul' c f := by
    ext k; dsimp only [TruncPoly.smul_coeff, RingHom.id_apply]
    split_ifs
    · exact smul_comm _ c _
    · exact (smul_zero c).symm

lemma rpSqOp_zero (R : Type) [CommRing R] [Algebra (ZMod 2) R] (n : ℕ) (f : TruncPoly R n) :
    rpSqOp R n 0 f = f := by ext k; simp [rpSqOp]

lemma rpSqOp_coeffNat (R : Type) [CommRing R] [Algebra (ZMod 2) R] (n r : ℕ)
    (f : TruncPoly R n) {k : ℕ} (hk : k < n + 1) :
    (rpSqOp R n r f).coeffNat k =
      if r ≤ k then ((k - r).choose r : ZMod 2) • f.coeffNat (k - r) else 0 := by
  rw [TruncPoly.coeffNat_of_lt _ hk]
  change (if h : r ≤ k then ((k - r).choose r : ZMod 2) • f.coeff ⟨k - r, by omega⟩ else 0) = _
  split_ifs with h
  · rw [TruncPoly.coeffNat_of_lt _ (by omega)]
  · rfl

lemma rpSqOp_comp (R : Type) [CommRing R] [Algebra (ZMod 2) R] (n a b : ℕ)
    (f : TruncPoly R n) (k : Fin (n + 1)) :
    (rpSqOp R n a (rpSqOp R n b f)).coeff k =
      if h : a + b ≤ k.1 then
        (((k.1 - a).choose a * (k.1 - a - b).choose b : ℕ) : ZMod 2) •
          f.coeff ⟨k.1 - a - b, by omega⟩
      else 0 := by
  change (if h1 : a ≤ k.1 then ((k.1 - a).choose a : ZMod 2) •
    (if h2 : b ≤ k.1 - a then ((k.1 - a - b).choose b : ZMod 2) • f.coeff ⟨k.1 - a - b, by omega⟩
     else 0) else 0) = _
  by_cases hab : a + b ≤ k.1
  · rw [dif_pos (by omega), dif_pos (by omega), dif_pos hab, smul_smul, Nat.cast_mul]
  · rw [dif_neg hab]
    by_cases ha : a ≤ k.1
    · rw [dif_pos ha, dif_neg (by omega), smul_zero]
    · rw [dif_neg ha]

lemma rpSqOp_adem_1_1 (R : Type) [CommRing R] [Algebra (ZMod 2) R] (n : ℕ) (f : TruncPoly R n) :
    rpSqOp R n 1 (rpSqOp R n 1 f) = 0 := by
  ext k; rw [rpSqOp_comp, TruncPoly.zero_coeff]
  split_ifs with h
  · have hc : (((k.1 - 1).choose 1 * (k.1 - 1 - 1).choose 1 : ℕ) : ZMod 2) = 0 := by
      rw [show k.1 - 1 - 1 = k.1 - 2 by omega, show k.1 - 1 = (k.1 - 2) + 1 by omega]
      exact adem_1_1_choose (k.1 - 2)
    rw [hc, zero_smul]
  · rfl

lemma rpSqOp_adem_1_2 (R : Type) [CommRing R] [Algebra (ZMod 2) R] (n : ℕ) (f : TruncPoly R n) :
    rpSqOp R n 1 (rpSqOp R n 2 f) = rpSqOp R n 3 f := by
  ext k; rw [rpSqOp_comp]
  change _ = if h : 3 ≤ k.1 then ((k.1 - 3).choose 3 : ZMod 2) • f.coeff ⟨k.1 - 3, by omega⟩ else 0
  split_ifs with h
  · have hc : (((k.1 - 1).choose 1 * (k.1 - 1 - 2).choose 2 : ℕ) : ZMod 2) =
        ((k.1 - 3).choose 3 : ZMod 2) := by
      rw [show k.1 - 1 - 2 = k.1 - 3 by omega, show k.1 - 1 = (k.1 - 3) + 2 by omega]
      exact adem_1_2_choose (k.1 - 3)
    rw [hc]; exact congrArg (_ • f.coeff ·) (Fin.ext (by dsimp only; omega))
  · rfl

lemma rpSqOp_adem_2_2 (R : Type) [CommRing R] [Algebra (ZMod 2) R] (n : ℕ) (f : TruncPoly R n) :
    rpSqOp R n 2 (rpSqOp R n 2 f) = rpSqOp R n 3 (rpSqOp R n 1 f) := by
  ext k; rw [rpSqOp_comp, rpSqOp_comp]
  split_ifs with h
  · have hc : (((k.1 - 2).choose 2 * (k.1 - 2 - 2).choose 2 : ℕ) : ZMod 2) =
        (((k.1 - 3).choose 3 * (k.1 - 3 - 1).choose 1 : ℕ) : ZMod 2) := by
      rw [show k.1 - 2 - 2 = k.1 - 4 by omega, show k.1 - 2 = (k.1 - 4) + 2 by omega,
        show k.1 - 3 - 1 = k.1 - 4 by omega, show k.1 - 3 = (k.1 - 4) + 1 by omega]
      exact adem_2_2_choose (k.1 - 4)
    rw [hc]; exact congrArg (_ • f.coeff ·) (Fin.ext (by dsimp only; omega))
  · rfl

lemma rpSqOp_cartan (R : Type) [CommRing R] [Algebra (ZMod 2) R] (n m : ℕ)
    (f g : TruncPoly R n) :
    rpSqOp R n m (f * g) =
      ∑ i ∈ Finset.range (m + 1), rpSqOp R n i f * rpSqOp R n (m - i) g := by
  ext k
  rw [TruncPoly.sum_coeff]
  change (if h : m ≤ k.1 then ((k.1 - m).choose m : ZMod 2) • (f * g).coeff ⟨k.1 - m, by omega⟩
    else 0) = _
  simp_rw [TruncPoly.mul_coeff]
  by_cases hm : m ≤ k.1
  · rw [dif_pos hm, Finset.smul_sum]
    have hterm : ∀ i ∈ Finset.range (m + 1),
        (∑ y ∈ Finset.antidiagonal k.1,
          (rpSqOp R n i f).coeffNat y.1 * (rpSqOp R n (m - i) g).coeffNat y.2) =
        ∑ x ∈ Finset.antidiagonal (k.1 - m),
          ((x.1.choose i * x.2.choose (m - i) : ℕ) : ZMod 2) •
            (f.coeffNat x.1 * g.coeffNat x.2) := by
      intro i hi
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [← Finset.sum_filter_of_ne (p := fun y : ℕ × ℕ => i ≤ y.1 ∧ m - i ≤ y.2)]
      · refine Finset.sum_nbij'
          (fun y => (y.1 - i, y.2 - (m - i)))
          (fun x => (x.1 + i, x.2 + (m - i)))
          (fun y hy => by simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hy ⊢; omega)
          (fun x hx => by simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hx ⊢; omega)
          (fun y hy => by simp only [Finset.mem_filter] at hy; exact Prod.ext (by omega) (by omega))
          (fun x _ => Prod.ext (by omega) (by omega))
          (fun y hy => by
            simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hy
            rw [rpSqOp_coeffNat R n i f (by omega), rpSqOp_coeffNat R n (m - i) g (by omega),
              if_pos hy.2.1, if_pos hy.2.2, smul_mul_smul_comm, ← Nat.cast_mul])
      · intro y hy hne
        have hsum : y.1 + y.2 = k.1 := Finset.mem_antidiagonal.mp hy
        rw [rpSqOp_coeffNat R n i f (by omega), rpSqOp_coeffNat R n (m - i) g (by omega)] at hne
        by_contra hnot
        by_cases h1 : i ≤ y.1
        · have h2 : ¬ (m - i ≤ y.2) := fun h2 => hnot ⟨h1, h2⟩
          exact hne (by simp [h1, h2])
        · exact hne (by simp [h1])
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [← Finset.sum_smul]
    have hsum : x.1 + x.2 = k.1 - m := Finset.mem_antidiagonal.mp hx
    have hvand : ∑ i ∈ Finset.range (m + 1), x.1.choose i * x.2.choose (m - i) =
        (k.1 - m).choose m := by
      rw [← hsum, Nat.add_choose_eq,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => x.1.choose a * x.2.choose b) m]
    rw [← Nat.cast_sum, hvand]
  · rw [dif_neg hm]; symm
    refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun y hy => ?_
    have hsum : y.1 + y.2 = k.1 := Finset.mem_antidiagonal.mp hy
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [rpSqOp_coeffNat R n i f (by omega), rpSqOp_coeffNat R n (m - i) g (by omega)]
    by_cases hy1 : i ≤ y.1
    · simp [hy1, show ¬ (m - i ≤ y.2) by omega]
    · simp [hy1]

end EverythingIsALie.Topology.WuAdemCobordism
