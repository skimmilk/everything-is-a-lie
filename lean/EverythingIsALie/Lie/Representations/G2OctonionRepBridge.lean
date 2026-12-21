/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.Trace
import EverythingIsALie.Lie.Anomalies.IsKillingChevalleyBridge
import EverythingIsALie.Gauge.StandardModel.CertifiedReductiveEnumerator

/-!
# Concrete Exceptional `G₂(ℂ) = Der(𝕆)` Octonionic Representation-to-Formula Bridge

Constructs the 14-dimensional exceptional Lie algebra `g2Lie : LieSubalgebra ℂ (Matrix (Fin 7) (Fin 7) ℂ)`
as the derivation algebra of the Fano octonionic cross product on `Im(𝕆) ⊗ ℂ ≅ Fin 7 → ℂ`, with its
7-dimensional fundamental representation `g2FundRep` and 14-dimensional adjoint representation `g2AdjRep`.
Proves automatic skew-symmetry (`g2Lie ⊂ so(7)`), `Module.finrank ℂ g2Lie = 14`, the `g2Lie`-equivariant
splitting `so(7) ≅ g2 ⊕ ℂ⁷`, exact quadratic Dynkin trace ratio `4`, off-Cartan cubic anomaly vanishing
for both `7` and `14`, `[LieAlgebra.IsKilling ℂ g2Lie]`, non-vacuity (`Tr(X²) = -4 ≠ 0`), and the
bridge to `WeylDimensionFormula` and `CertifiedReductiveEnumerator`.
-/

namespace EverythingIsALie.Lie.G2OctonionRepBridge
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open LieAlgebra EverythingIsALie.Lie
open EverythingIsALie.Lie.WeylDimension EverythingIsALie.Gauge.CertifiedReductive

attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

abbrev Mat7 := Matrix (Fin 7) (Fin 7) ℂ
abbrev Vec7 := Fin 7 → ℂ
abbrev so7 := LieAlgebra.Orthogonal.so (Fin 7) ℂ

/-! ### 1. Concrete Fano Octonionic Cross Product on `Fin 7 → ℂ` -/

/-- Integer structure tensor of the seven cyclic Fano triples `(m, m + 1, m + 3)` mod `7`. -/
def fanoEpsZ (i j k : Fin 7) : ℤ :=
  match j - i, k - i with | 1, 3 | 2, 6 | 4, 5 => 1 | 3, 1 | 6, 2 | 5, 4 => -1 | _, _ => 0
/-- Complex Fano structure tensor `fanoEps : Fin 7 → Fin 7 → Fin 7 → ℂ` taking values in `{-1, 0, 1}`. -/
def fanoEps (i j k : Fin 7) : ℂ := (fanoEpsZ i j k : ℂ)

private lemma fanoEpsZ_symm :
    (∀ i j k : Fin 7, fanoEpsZ j i k = -fanoEpsZ i j k) ∧
    (∀ i j k : Fin 7, fanoEpsZ j k i = fanoEpsZ i j k) ∧
    (∀ i j k : Fin 7, fanoEpsZ i k j = -fanoEpsZ i j k) ∧
    (∀ a b : Fin 7, ∑ k : Fin 7, ∑ j : Fin 7, fanoEpsZ a j k * fanoEpsZ b k j = if a = b then -6 else 0) := by decide

lemma fanoEps_swap12 (i j k : Fin 7) : fanoEps j i k = -fanoEps i j k := by rw [fanoEps, fanoEpsZ_symm.1, Int.cast_neg]; rfl
lemma fanoEps_cycle (i j k : Fin 7) : fanoEps j k i = fanoEps i j k := by rw [fanoEps, fanoEpsZ_symm.2.1]; rfl
lemma fanoEps_swap23 (i j k : Fin 7) : fanoEps i k j = -fanoEps i j k := by rw [fanoEps, fanoEpsZ_symm.2.2.1, Int.cast_neg]; rfl
lemma fanoEps_shift (a i j k : Fin 7) : fanoEps (i + a) (j + a) (k + a) = fanoEps i j k := by simp only [fanoEps, fanoEpsZ, add_sub_add_right_eq_sub]
lemma fanoEps_contract (a b : Fin 7) : ∑ k : Fin 7, ∑ j : Fin 7, fanoEps a j k * fanoEps b k j = if a = b then (-6 : ℂ) else 0 := by
  have h := congrArg (Int.cast (R := ℂ)) (fanoEpsZ_symm.2.2.2 a b); push_cast at h; split_ifs at h ⊢ <;> simpa [fanoEps] using h

/-- Concrete Fano octonionic cross product and associative 3-form `φ(u, v, w) = ∑_k w_k (u × v)_k`. -/
def octCross (u v : Vec7) : Vec7 := fun k => ∑ i : Fin 7, ∑ j : Fin 7, fanoEps i j k * u i * v j
def octTriple (u v w : Vec7) : ℂ := ∑ k : Fin 7, w k * octCross u v k

lemma octCross_add_left (u₁ u₂ v : Vec7) : octCross (u₁ + u₂) v = octCross u₁ v + octCross u₂ v := by funext k; simp only [octCross, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
lemma octCross_add_right (u v₁ v₂ : Vec7) : octCross u (v₁ + v₂) = octCross u v₁ + octCross u v₂ := by funext k; simp only [octCross, Pi.add_apply, mul_add, Finset.sum_add_distrib]
lemma octCross_smul_left (c : ℂ) (u v : Vec7) : octCross (c • u) v = c • octCross u v := by funext k; simp only [octCross, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
lemma octCross_smul_right (c : ℂ) (u v : Vec7) : octCross u (c • v) = c • octCross u v := by funext k; simp only [octCross, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- Antisymmetry (`v × u = -(u × v)`) and alternating property (`u × u = 0`) of `octCross`. -/
theorem octCross_skew (u v : Vec7) : octCross v u = -octCross u v := by
  funext k; simp only [octCross, Pi.neg_apply, ← Finset.sum_neg_distrib]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [fanoEps_swap12]; ring
theorem octCross_self (u : Vec7) : octCross u u = 0 := by
  funext k; have h := congrFun (octCross_skew u u) k; simp only [Pi.neg_apply] at h; change octCross u u k = 0; linear_combination h / 2

/-- Cyclic invariance and total antisymmetry of the associative 3-form `φ(u, v, w)`. -/
theorem octTriple_cycle (u v w : Vec7) : octTriple v w u = octTriple u v w := by
  simp only [octTriple, octCross, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans <| Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun i _ => by rw [← fanoEps_cycle k i _, ← fanoEps_cycle i _ k]; ring
theorem octTriple_antisymm (u v w : Vec7) : octTriple v u w = -octTriple u v w ∧ octTriple u w v = -octTriple u v w := by
  have h12 : ∀ a b c : Vec7, octTriple b a c = -octTriple a b c := fun a b c => by
    simp only [octTriple, octCross_skew a b, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  exact ⟨h12 u v w, by rw [← octTriple_cycle, h12, octTriple_cycle]⟩

/-- Matrix of left cross-multiplication `L_u(v) = u × v` and basis matrices `ω_a = L_{e_a}`. -/
def octLeftMat (u : Vec7) : Mat7 := Matrix.of fun k j => ∑ i : Fin 7, fanoEps i j k * u i
def fanoOmega (a : Fin 7) : Mat7 := octLeftMat (Pi.single a 1)

lemma octLeftMat_mulVec (u v : Vec7) : (octLeftMat u).mulVec v = octCross u v := by funext k; simp only [Matrix.mulVec, dotProduct, octLeftMat, Matrix.of_apply, octCross, Finset.sum_mul]; rw [Finset.sum_comm]
lemma octLeftMat_add (u v : Vec7) : octLeftMat (u + v) = octLeftMat u + octLeftMat v := by ext k j; simp only [octLeftMat, Matrix.of_apply, Matrix.add_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
lemma octLeftMat_sub (u v : Vec7) : octLeftMat (u - v) = octLeftMat u - octLeftMat v := by ext k j; simp only [octLeftMat, Matrix.of_apply, Matrix.sub_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
lemma octLeftMat_smul (c : ℂ) (u : Vec7) : octLeftMat (c • u) = c • octLeftMat u := by ext k j; simp only [octLeftMat, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
lemma octLeftMat_transpose (u : Vec7) : (octLeftMat u)ᵀ = -octLeftMat u := by ext k j; simp only [Matrix.transpose_apply, Matrix.neg_apply, octLeftMat, Matrix.of_apply, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by rw [fanoEps_swap23]; ring
lemma fanoOmega_apply (a k j : Fin 7) : fanoOmega a k j = fanoEps a j k := by simp only [fanoOmega, octLeftMat, Matrix.of_apply]; rw [Finset.sum_eq_single a (fun _ _ h => by simp [Pi.single_eq_of_ne h]) (fun h => absurd (Finset.mem_univ _) h)]; simp
lemma octLeftMat_eq_sum_fanoOmega (u : Vec7) : octLeftMat u = ∑ a : Fin 7, u a • fanoOmega a := by ext k j; simp only [octLeftMat, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, fanoOmega_apply, smul_eq_mul]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Exact trace pairings `Tr(ω_a ω_b) = -6 δ_{ab}` and `Tr(L_u L_v) = -6 (u · v)`. -/
theorem trace_fanoOmega_mul (a b : Fin 7) : Matrix.trace (fanoOmega a * fanoOmega b) = if a = b then (-6 : ℂ) else 0 := by simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, fanoOmega_apply]; exact fanoEps_contract a b
theorem trace_octLeftMat_mul (u v : Vec7) : Matrix.trace (octLeftMat u * octLeftMat v) = -6 * dotProduct u v := by
  rw [octLeftMat_eq_sum_fanoOmega u, octLeftMat_eq_sum_fanoOmega v]
  simp only [Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, trace_fanoOmega_mul, smul_eq_mul, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_eq_single a (fun _ _ h => by rw [if_neg h]; ring) (fun h => absurd (Finset.mem_univ _) h)]; simp; ring

/-! ### 2. Concrete Exceptional Lie Algebra `g2Lie = Der(𝕆)` Inside `so(7, ℂ)` -/

/-- Derivation predicate for the Fano octonionic cross product on `Fin 7 → ℂ`. -/
def IsOctCrossDeriv (X : Mat7) : Prop :=
  ∀ u v : Vec7, X.mulVec (octCross u v) = octCross (X.mulVec u) v + octCross u (X.mulVec v)

lemma isOctCrossDeriv_iff_comm_octLeftMat (X : Mat7) :
    IsOctCrossDeriv X ↔ ∀ u : Vec7, X * octLeftMat u - octLeftMat u * X = octLeftMat (X.mulVec u) :=
  ⟨fun hX u => Matrix.ext_of_mulVec_single fun j => by
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        octLeftMat_mulVec, octLeftMat_mulVec, octLeftMat_mulVec, hX u (Pi.single j 1), add_sub_cancel_right],
   fun hX u v => by
      have hv := congrArg (fun M : Mat7 => M.mulVec v) (hX u)
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        octLeftMat_mulVec, octLeftMat_mulVec, octLeftMat_mulVec] at hv; exact eq_add_of_sub_eq hv⟩

lemma isOctCrossDeriv_iff_tensor (X : Mat7) :
    IsOctCrossDeriv X ↔
      ∀ i j k : Fin 7, ∑ m : Fin 7, (X k m * fanoEps i j m - X m i * fanoEps m j k - X m j * fanoEps i m k) = 0 := by
  rw [isOctCrossDeriv_iff_comm_octLeftMat]
  have hsingle (i : Fin 7) : (X * fanoOmega i - fanoOmega i * X = octLeftMat (X.mulVec (Pi.single i 1))) ↔
      ∀ j k : Fin 7, ∑ m : Fin 7, (X k m * fanoEps i j m - X m i * fanoEps m j k - X m j * fanoEps i m k) = 0 := by
    have hkj (k j : Fin 7) : (X * fanoOmega i - fanoOmega i * X) k j - octLeftMat (X.mulVec (Pi.single i 1)) k j =
        ∑ m : Fin 7, (X k m * fanoEps i j m - X m i * fanoEps m j k - X m j * fanoEps i m k) := by
      simp only [Matrix.sub_apply, Matrix.mul_apply, fanoOmega_apply, octLeftMat, Matrix.of_apply,
        Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Finset.sum_sub_distrib]
      rw [show ∑ m : Fin 7, fanoEps i m k * X m j = ∑ m : Fin 7, X m j * fanoEps i m k from Finset.sum_congr rfl fun _ _ => mul_comm _ _,
        show ∑ m : Fin 7, fanoEps m j k * X m i = ∑ m : Fin 7, X m i * fanoEps m j k from Finset.sum_congr rfl fun _ _ => mul_comm _ _]; ring
    exact ⟨fun h j k => by rw [← hkj k j, h, sub_self], fun h => by ext k j; exact sub_eq_zero.mp ((hkj k j).trans (h j k))⟩
  refine ⟨fun h i => (hsingle i).mp (h (Pi.single i 1)), fun h u => ?_⟩
  have hlin : octLeftMat (X.mulVec u) = ∑ i : Fin 7, u i • octLeftMat (X.mulVec (Pi.single i 1)) := by
    conv_lhs => rw [show u = ∑ i : Fin 7, u i • Pi.single i (1 : ℂ) by funext a; simp [Pi.single_apply], Matrix.mulVec_sum]
    ext k j; simp only [octLeftMat, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [octLeftMat_eq_sum_fanoOmega u, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib, hlin]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, (hsingle i).mpr (h i)]

/-- Concrete exceptional Lie algebra `𝔤₂(ℂ) = Der(𝕆)` as a `LieSubalgebra ℂ Mat7`. -/
def g2Lie : LieSubalgebra ℂ Mat7 where
  carrier := { X | IsOctCrossDeriv X }
  zero_mem' := fun u v => by funext k; simp [octCross, Matrix.zero_mulVec]
  add_mem' {X Y} hX hY := fun u v => by simp only [Matrix.add_mulVec, hX u v, hY u v, octCross_add_left, octCross_add_right]; abel
  smul_mem' c {X} hX := fun u v => by simp only [Matrix.smul_mulVec, hX u v, octCross_smul_left, octCross_smul_right, smul_add]
  lie_mem' {X Y} hX hY := by
    change IsOctCrossDeriv X at hX; change IsOctCrossDeriv Y at hY; change IsOctCrossDeriv (X * Y - Y * X)
    rw [isOctCrossDeriv_iff_comm_octLeftMat] at hX hY ⊢; intro u
    rw [show (X * Y - Y * X) * octLeftMat u - octLeftMat u * (X * Y - Y * X) =
        (X * (Y * octLeftMat u - octLeftMat u * Y) - (Y * octLeftMat u - octLeftMat u * Y) * X) -
        (Y * (X * octLeftMat u - octLeftMat u * X) - (X * octLeftMat u - octLeftMat u * X) * Y) by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel,
      hY u, hX u, hX (Y.mulVec u), hY (X.mulVec u), ← octLeftMat_sub, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

lemma mem_g2Lie_iff (X : Mat7) : X ∈ g2Lie ↔ IsOctCrossDeriv X := Iff.rfl

/-- Every derivation of the Fano octonionic cross product is automatically skew-symmetric (`𝔤₂ ⊂ 𝔰𝔬(7)`). -/
theorem g2Lie_skew {X : Mat7} (hX : X ∈ g2Lie) : Xᵀ = -X := by
  have hcomm := (isOctCrossDeriv_iff_comm_octLeftMat X).mp hX
  have hdot (u v : Vec7) : dotProduct (X.mulVec u) v + dotProduct u (X.mulVec v) = 0 := by
    have htr : Matrix.trace ((X * octLeftMat u - octLeftMat u * X) * octLeftMat v + octLeftMat u * (X * octLeftMat v - octLeftMat v * X)) = 0 := by
      rw [show (X * octLeftMat u - octLeftMat u * X) * octLeftMat v + octLeftMat u * (X * octLeftMat v - octLeftMat v * X) =
        X * (octLeftMat u * octLeftMat v) - (octLeftMat u * octLeftMat v) * X by simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel,
        Matrix.trace_sub, Matrix.trace_mul_comm X (octLeftMat u * octLeftMat v), sub_self]
    rw [hcomm u, hcomm v, Matrix.trace_add, trace_octLeftMat_mul, trace_octLeftMat_mul] at htr; linear_combination -htr / 6
  ext i j; have hij := hdot (Pi.single i 1) (Pi.single j 1)
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, ite_mul, one_mul, zero_mul] at hij
  simp only [Matrix.transpose_apply, Matrix.neg_apply]; linear_combination hij

private lemma fanoZ_evals :
    (∀ r : Fin 7, fanoEpsZ 2 4 r = if r = 1 then 1 else 0) ∧ (∀ r : Fin 7, fanoEpsZ r 4 3 = if r = 6 then -1 else 0) ∧
    (∀ r : Fin 7, fanoEpsZ 2 r 3 = if r = 5 then -1 else 0) ∧ (∀ r s : Fin 7, fanoEpsZ 0 r s =
      (if r = 1 ∧ s = 3 then 1 else 0) - (if r = 3 ∧ s = 1 then 1 else 0) + (if r = 2 ∧ s = 6 then 1 else 0) -
      (if r = 6 ∧ s = 2 then 1 else 0) + (if r = 4 ∧ s = 5 then 1 else 0) - (if r = 5 ∧ s = 4 then 1 else 0)) := by decide

private lemma fano_triple_sum_zero {X : Mat7} (hX : X ∈ g2Lie) (a : Fin 7) :
    X (a + 1) (a + 3) + X (a + 2) (a + 6) + X (a + 4) (a + 5) = 0 := by
  have ht := (isOctCrossDeriv_iff_tensor X).mp hX (a + 2) (a + 4) (a + 3); rw [← Equiv.sum_comp (Equiv.addLeft a)] at ht
  have hterm (r : Fin 7) : X (a + 3) (a + r) * fanoEps (a + 2) (a + 4) (a + r) -
      X (a + r) (a + 2) * fanoEps (a + r) (a + 4) (a + 3) - X (a + r) (a + 4) * fanoEps (a + 2) (a + r) (a + 3) =
      (if r = 1 then X (a + 3) (a + 1) else 0) + (if r = 6 then X (a + 6) (a + 2) else 0) + (if r = 5 then X (a + 5) (a + 4) else 0) := by
    rw [show fanoEps (a + 2) (a + 4) (a + r) = (fanoEpsZ 2 4 r : ℂ) by simpa [fanoEps, add_comm] using fanoEps_shift a 2 4 r,
      show fanoEps (a + r) (a + 4) (a + 3) = (fanoEpsZ r 4 3 : ℂ) by simpa [fanoEps, add_comm] using fanoEps_shift a r 4 3,
      show fanoEps (a + 2) (a + r) (a + 3) = (fanoEpsZ 2 r 3 : ℂ) by simpa [fanoEps, add_comm] using fanoEps_shift a 2 r 3,
      fanoZ_evals.1, fanoZ_evals.2.1, fanoZ_evals.2.2.1]
    by_cases h1 : r = 1 <;> by_cases h6 : r = 6 <;> by_cases h5 : r = 5 <;> simp [h1, h6, h5]
  simp only [Equiv.coe_addLeft] at ht; simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true] at ht
  have hsk := fun i j : Fin 7 => congrArg (fun M : Mat7 => M i j) (g2Lie_skew hX)
  have h1 := hsk (a + 1) (a + 3); have h2 := hsk (a + 2) (a + 6); have h3 := hsk (a + 4) (a + 5)
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h1 h2 h3; linear_combination -ht + h1 + h2 + h3

lemma trace_mul_fanoOmega_eq (M : Mat7) (hM : Mᵀ = -M) (a : Fin 7) :
    Matrix.trace (M * fanoOmega a) = 2 * (M (a + 1) (a + 3) + M (a + 2) (a + 6) + M (a + 4) (a + 5)) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, fanoOmega_apply]; rw [← Equiv.sum_comp (Equiv.addLeft a)]
  have hinner (r : Fin 7) : ∑ x : Fin 7, M (a + r) x * fanoEps a (a + r) x = ∑ s : Fin 7, M (a + r) (a + s) * (fanoEpsZ 0 r s : ℂ) := by
    rw [← Equiv.sum_comp (Equiv.addLeft a)]; exact Finset.sum_congr rfl fun s _ => by
      simp only [Equiv.coe_addLeft, show fanoEps a (a + r) (a + s) = (fanoEpsZ 0 r s : ℂ) by simpa [fanoEps, add_comm] using fanoEps_shift a 0 r s]
  have hev (r s : Fin 7) : M (a + r) (a + s) * (((if r = 1 ∧ s = 3 then (1 : ℤ) else 0) - (if r = 3 ∧ s = 1 then 1 else 0) +
      (if r = 2 ∧ s = 6 then 1 else 0) - (if r = 6 ∧ s = 2 then 1 else 0) + (if r = 4 ∧ s = 5 then 1 else 0) - (if r = 5 ∧ s = 4 then 1 else 0) : ℤ) : ℂ) =
      (if r = 1 ∧ s = 3 then M (a + 1) (a + 3) else 0) - (if r = 3 ∧ s = 1 then M (a + 3) (a + 1) else 0) +
      (if r = 2 ∧ s = 6 then M (a + 2) (a + 6) else 0) - (if r = 6 ∧ s = 2 then M (a + 6) (a + 2) else 0) +
      (if r = 4 ∧ s = 5 then M (a + 4) (a + 5) else 0) - (if r = 5 ∧ s = 4 then M (a + 5) (a + 4) else 0) := by
    fin_cases r <;> fin_cases s <;> simp
  have hpair (p q : Fin 7) (c : ℂ) : ∑ r : Fin 7, ∑ s : Fin 7, (if r = p ∧ s = q then c else 0) = c := by
    rw [Finset.sum_eq_single p (fun _ _ hr => Finset.sum_eq_zero fun _ _ => by simp [hr]) (fun h => absurd (Finset.mem_univ _) h)]; simp
  simp only [Equiv.coe_addLeft]; simp_rw [hinner, fanoZ_evals.2.2.2, hev]; simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hpair]
  have hsk := fun i j : Fin 7 => congrArg (fun A : Mat7 => A i j) hM
  have h1 := hsk (a + 1) (a + 3); have h2 := hsk (a + 2) (a + 6); have h3 := hsk (a + 4) (a + 5)
  simp only [Matrix.transpose_apply, Matrix.neg_apply] at h1 h2 h3; linear_combination -h1 - h2 - h3

/-- Every element of `g2Lie` is trace-orthogonal to all seven left-multiplication matrices `ω_a`. -/
theorem g2Lie_trace_fanoOmega (X : g2Lie) (a : Fin 7) : Matrix.trace (X.val * fanoOmega a) = 0 := by rw [trace_mul_fanoOmega_eq X.val (g2Lie_skew X.2) a, fano_triple_sum_zero X.2 a, mul_zero]

/-! ### 3. Explicit 14-Element Basis, `finrank_g2Lie = 14`, and `so(7) ≅ g2 ⊕ ℂ⁷` -/

def skewE (p q : Fin 7) : Mat7 := Matrix.single p q 1 - Matrix.single q p 1
def g2GenA (a : Fin 7) : Mat7 := skewE (a + 1) (a + 3) - skewE (a + 4) (a + 5)
def g2GenB (a : Fin 7) : Mat7 := skewE (a + 2) (a + 6) - skewE (a + 4) (a + 5)

private def skewEZ (p q i j : Fin 7) : ℤ := (if i = p ∧ j = q then 1 else 0) - (if i = q ∧ j = p then 1 else 0)
private def g2GenA0Z (i j : Fin 7) : ℤ := skewEZ 1 3 i j - skewEZ 4 5 i j
private def g2GenB0Z (i j : Fin 7) : ℤ := skewEZ 2 6 i j - skewEZ 4 5 i j

private lemma g2Gen0Z_props :
    (∀ i j k : Fin 7, ∑ m : Fin 7, (g2GenA0Z k m * fanoEpsZ i j m - g2GenA0Z m i * fanoEpsZ m j k - g2GenA0Z m j * fanoEpsZ i m k) = 0) ∧
    (∀ i j k : Fin 7, ∑ m : Fin 7, (g2GenB0Z k m * fanoEpsZ i j m - g2GenB0Z m i * fanoEpsZ m j k - g2GenB0Z m j * fanoEpsZ i m k) = 0) ∧
    (∀ r d : Fin 7, g2GenA0Z (-r) (d - r) = (if d = 2 ∧ r = 6 then 1 else 0) - (if d = 5 ∧ r = 4 then 1 else 0) -
      (if d = 1 ∧ r = 3 then 1 else 0) + (if d = 6 ∧ r = 2 then 1 else 0)) ∧
    (∀ r d : Fin 7, g2GenB0Z (-r) (d - r) = (if d = 4 ∧ r = 5 then 1 else 0) - (if d = 3 ∧ r = 1 then 1 else 0) -
      (if d = 1 ∧ r = 3 then 1 else 0) + (if d = 6 ∧ r = 2 then 1 else 0)) ∧
    (∀ x : Fin 7, g2GenA0Z (x + 1) (x + 3) = if x = 0 then 1 else 0) ∧ (∀ x : Fin 7, g2GenB0Z (x + 1) (x + 3) = 0) ∧
    (∀ x : Fin 7, g2GenA0Z (x + 2) (x + 6) = 0) ∧ (∀ x : Fin 7, g2GenB0Z (x + 2) (x + 6) = if x = 0 then 1 else 0) := by decide

private lemma skewE_cast (p q a i j : Fin 7) : skewE (a + p) (a + q) i j = (skewEZ p q (i - a) (j - a) : ℂ) := by
  have heq (x y : Fin 7) : x - a = y ↔ x = a + y := by rw [sub_eq_iff_eq_add, add_comm]
  simp only [skewE, skewEZ, Matrix.sub_apply, Matrix.single, Matrix.of_apply, eq_comm (a := a + p), eq_comm (a := a + q),
    heq, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero]
private lemma g2GenA_cast (a i j : Fin 7) : g2GenA a i j = (g2GenA0Z (i - a) (j - a) : ℂ) := by simp only [g2GenA, g2GenA0Z, Matrix.sub_apply, skewE_cast, Int.cast_sub]
private lemma g2GenB_cast (a i j : Fin 7) : g2GenB a i j = (g2GenB0Z (i - a) (j - a) : ℂ) := by simp only [g2GenB, g2GenB0Z, Matrix.sub_apply, skewE_cast, Int.cast_sub]

private lemma g2Lie_mem_of_Z (f : Fin 7 → Fin 7 → ℤ)
    (hf : ∀ i j k : Fin 7, ∑ m : Fin 7, (f k m * fanoEpsZ i j m - f m i * fanoEpsZ m j k - f m j * fanoEpsZ i m k) = 0)
    (a : Fin 7) : Matrix.of (fun i j => (f (i - a) (j - a) : ℂ)) ∈ g2Lie := by
  rw [mem_g2Lie_iff, isOctCrossDeriv_iff_tensor]; intro i j k
  have hc := congrArg (Int.cast (R := ℂ)) (hf (i - a) (j - a) (k - a)); push_cast at hc
  refine ((Equiv.sum_comp (Equiv.addRight a) _).symm.trans ?_).trans hc
  exact Finset.sum_congr rfl fun m _ => by
    simp only [Equiv.coe_addRight, Matrix.of_apply, add_sub_cancel_right, fanoEps,
      show fanoEpsZ i j (m + a) = fanoEpsZ (i - a) (j - a) m by simp only [fanoEpsZ]; congr 1 <;> abel,
      show fanoEpsZ (m + a) j k = fanoEpsZ m (j - a) (k - a) by simp only [fanoEpsZ]; congr 1 <;> abel,
      show fanoEpsZ i (m + a) k = fanoEpsZ (i - a) m (k - a) by simp only [fanoEpsZ]; congr 1 <;> abel]

lemma g2GenA_mem (a : Fin 7) : g2GenA a ∈ g2Lie := by
  rw [show g2GenA a = Matrix.of (fun i j => (g2GenA0Z (i - a) (j - a) : ℂ)) by ext i j; exact g2GenA_cast a i j]; exact g2Lie_mem_of_Z g2GenA0Z g2Gen0Z_props.1 a
lemma g2GenB_mem (a : Fin 7) : g2GenB a ∈ g2Lie := by
  rw [show g2GenB a = Matrix.of (fun i j => (g2GenB0Z (i - a) (j - a) : ℂ)) by ext i j; exact g2GenB_cast a i j]; exact g2Lie_mem_of_Z g2GenB0Z g2Gen0Z_props.2.1 a

private lemma g2_decomp_entry (M : Mat7) (hsk : Mᵀ = -M)
    (htr : ∀ a : Fin 7, M (a + 1) (a + 3) + M (a + 2) (a + 6) + M (a + 4) (a + 5) = 0) :
    M = ∑ a : Fin 7, (M (a + 1) (a + 3) • g2GenA a + M (a + 2) (a + 6) • g2GenB a) := by
  ext i j
  have hdiag : M i i = 0 := by have h := congrArg (fun A : Mat7 => A i i) hsk; simp only [Matrix.transpose_apply, Matrix.neg_apply] at h; linear_combination h / 2
  have hanti (x y : Fin 7) : M y x = -M x y := by simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrArg (fun A : Mat7 => A x y) hsk
  obtain ⟨d, rfl⟩ : ∃ d : Fin 7, j = i + d := ⟨j - i, by abel⟩
  simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; rw [← Equiv.sum_comp (Equiv.addLeft i)]
  have hterm (r : Fin 7) : M (i + r + 1) (i + r + 3) * g2GenA (i + r) i (i + d) + M (i + r + 2) (i + r + 6) * g2GenB (i + r) i (i + d) =
      M (i + r + 1) (i + r + 3) * (g2GenA0Z (-r) (d - r) : ℂ) + M (i + r + 2) (i + r + 6) * (g2GenB0Z (-r) (d - r) : ℂ) := by
    rw [g2GenA_cast, g2GenB_cast, show i - (i + r) = -r by abel, show i + d - (i + r) = d - r by abel]
  simp only [Equiv.coe_addLeft]; simp_rw [hterm, g2Gen0Z_props.2.2.1, g2Gen0Z_props.2.2.2.1]
  have hd : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 := by fin_cases d <;> simp
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Fin.reduceEq, false_and, true_and, ↓reduceIte, Int.cast_ite, Int.cast_zero, Int.cast_one, Int.cast_neg,
      mul_zero, add_zero, zero_add, sub_zero, zero_sub, mul_neg, mul_ite, mul_one,
      Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, add_assoc]
  · exact hdiag
  · have h := htr (i + 3); simp only [add_assoc, Fin.reduceAdd, add_zero] at h ⊢; linear_combination h
  · simp only [Fin.reduceAdd, add_zero]
  · simp only [Fin.reduceAdd, add_zero]; exact hanti _ _
  · simp only [Fin.reduceAdd, add_zero]
  · simp only [Fin.reduceAdd, add_zero]; exact hanti _ _
  · have h := htr (i + 2); simp only [add_assoc, Fin.reduceAdd, add_zero] at h ⊢; rw [hanti i (i + 6)] at h; linear_combination -h

/-- **Exact characterization of `𝔤₂(ℂ)` inside `𝔰𝔬(7, ℂ)`:** `X ∈ g2Lie ↔ Xᵀ = -X ∧ ∀ a, Tr(X · ω_a) = 0`. -/
theorem mem_g2Lie_iff_skew_and_orth (X : Mat7) :
    X ∈ g2Lie ↔ Xᵀ = -X ∧ ∀ a : Fin 7, Matrix.trace (X * fanoOmega a) = 0 :=
  ⟨fun hX => ⟨g2Lie_skew hX, fun a => g2Lie_trace_fanoOmega ⟨X, hX⟩ a⟩, fun ⟨hsk, horth⟩ => by
    have htr (a : Fin 7) : X (a + 1) (a + 3) + X (a + 2) (a + 6) + X (a + 4) (a + 5) = 0 := by
      have ha := horth a; rw [trace_mul_fanoOmega_eq X hsk a] at ha; linear_combination ha / 2
    rw [g2_decomp_entry X hsk htr]
    exact Submodule.sum_mem g2Lie.toSubmodule fun a _ => g2Lie.add_mem (g2Lie.smul_mem _ (g2GenA_mem a)) (g2Lie.smul_mem _ (g2GenB_mem a))⟩

/-- Explicit linear equivalence `g2Lie ≃ₗ[ℂ] (Fin 7 × Fin 2 → ℂ)` establishing `dim 𝔤₂ = 14`. -/
def g2EquivFin7x2 : g2Lie ≃ₗ[ℂ] (Fin 7 × Fin 2 → ℂ) where
  toFun X p := if p.2 = 0 then X.val (p.1 + 1) (p.1 + 3) else X.val (p.1 + 2) (p.1 + 6)
  invFun c := ⟨∑ a : Fin 7, (c (a, 0) • g2GenA a + c (a, 1) • g2GenB a),
    Submodule.sum_mem g2Lie.toSubmodule fun a _ => g2Lie.add_mem (g2Lie.smul_mem _ (g2GenA_mem a)) (g2Lie.smul_mem _ (g2GenB_mem a))⟩
  map_add' _ _ := by funext ⟨_, b⟩; fin_cases b <;> rfl
  map_smul' _ _ := by funext ⟨_, b⟩; fin_cases b <;> rfl
  left_inv X := Subtype.ext <| (g2_decomp_entry X.val (g2Lie_skew X.2) (fano_triple_sum_zero X.2)).symm
  right_inv c := by
    funext ⟨b, r⟩
    have hsub (a k : Fin 7) : b + k - a = (b - a) + k := by abel
    have hevA1 (a : Fin 7) : g2GenA a (b + 1) (b + 3) = if a = b then 1 else 0 := by rw [g2GenA_cast, hsub, hsub, g2Gen0Z_props.2.2.2.2.1]; by_cases h : a = b <;> [(subst h; simp); simp [h, sub_eq_zero, Ne.symm h]]
    have hevB1 (a : Fin 7) : g2GenB a (b + 1) (b + 3) = 0 := by rw [g2GenB_cast, hsub, hsub, g2Gen0Z_props.2.2.2.2.2.1]; simp
    have hevA2 (a : Fin 7) : g2GenA a (b + 2) (b + 6) = 0 := by rw [g2GenA_cast, hsub, hsub, g2Gen0Z_props.2.2.2.2.2.2.1]; simp
    have hevB2 (a : Fin 7) : g2GenB a (b + 2) (b + 6) = if a = b then 1 else 0 := by rw [g2GenB_cast, hsub, hsub, g2Gen0Z_props.2.2.2.2.2.2.2]; by_cases h : a = b <;> [(subst h; simp); simp [h, sub_eq_zero, Ne.symm h]]
    fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte,
      Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hevA1, hevB1, hevA2, hevB2,
      mul_zero, add_zero, zero_add, mul_ite, mul_one, Finset.sum_ite_eq', Finset.mem_univ]

/-- Exact complex dimensions of `Im(𝕆) ⊗ ℂ` (`7`) and `𝔤₂(ℂ) = Der(𝕆)` (`14`). -/
theorem finrank_g2Fund : Module.finrank ℂ Vec7 = 7 := Module.finrank_fin_fun ℂ
theorem finrank_g2Lie : Module.finrank ℂ g2Lie = 14 := by rw [g2EquivFin7x2.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Exact `𝔤₂`-equivariant direct-sum splitting `so(7, ℂ) ≃ₗ[ℂ] g2Lie × Vec7`. -/
def so7EquivG2ProdVec : so7 ≃ₗ[ℂ] g2Lie × Vec7 where
  toFun M :=
    let v : Vec7 := fun a => -(6 : ℂ)⁻¹ * Matrix.trace (M.val * fanoOmega a)
    (⟨M.val - octLeftMat v, (mem_g2Lie_iff_skew_and_orth _).mpr ⟨by
        rw [Matrix.transpose_sub, (Orthogonal.mem_so (Fin 7) ℂ M.val).mp M.2, octLeftMat_transpose]; abel, fun a => by
        rw [Matrix.sub_mul, Matrix.trace_sub, fanoOmega, trace_octLeftMat_mul, dotProduct_single, mul_one]; simp only [v, fanoOmega]; ring⟩⟩, v)
  invFun p := ⟨p.1.val + octLeftMat p.2, (Orthogonal.mem_so (Fin 7) ℂ _).mpr <| by rw [Matrix.transpose_add, g2Lie_skew p.1.2, octLeftMat_transpose, neg_add]⟩
  map_add' M₁ M₂ := by
    have hv : (fun a => -(6 : ℂ)⁻¹ * Matrix.trace ((M₁ + M₂).val * fanoOmega a)) =
        (fun a => -(6 : ℂ)⁻¹ * Matrix.trace (M₁.val * fanoOmega a)) + (fun a => -(6 : ℂ)⁻¹ * Matrix.trace (M₂.val * fanoOmega a)) :=
      funext fun a => by change -(6 : ℂ)⁻¹ * Matrix.trace ((M₁.val + M₂.val) * fanoOmega a) = _; simp [Matrix.add_mul, Matrix.trace_add, mul_add]
    exact Prod.ext (Subtype.ext <| by change (M₁.val + M₂.val) - octLeftMat _ = (M₁.val - octLeftMat _) + (M₂.val - octLeftMat _); rw [hv, octLeftMat_add]; abel) hv
  map_smul' c M := by
    have hv : (fun a => -(6 : ℂ)⁻¹ * Matrix.trace ((c • M).val * fanoOmega a)) = c • (fun a => -(6 : ℂ)⁻¹ * Matrix.trace (M.val * fanoOmega a)) :=
      funext fun a => by change -(6 : ℂ)⁻¹ * Matrix.trace ((c • M.val) * fanoOmega a) = _; simp [Matrix.trace_smul]; ring
    exact Prod.ext (Subtype.ext <| by change c • M.val - octLeftMat _ = c • (M.val - octLeftMat _); rw [hv, octLeftMat_smul, smul_sub]) hv
  left_inv M := Subtype.ext (sub_add_cancel M.val _)
  right_inv := fun ⟨X, v⟩ => by
    have hv : (fun a => -(6 : ℂ)⁻¹ * Matrix.trace ((X.val + octLeftMat v) * fanoOmega a)) = v := funext fun a => by
      rw [Matrix.add_mul, Matrix.trace_add, g2Lie_trace_fanoOmega X a, zero_add, fanoOmega, trace_octLeftMat_mul, dotProduct_single, mul_one]; ring
    exact Prod.ext (Subtype.ext <| by change X.val + octLeftMat v - octLeftMat _ = X.val; rw [hv, add_sub_cancel_right]) hv

/-! ### 4. Fundamental `7`, Adjoint `14`, and Exact Quadratic Dynkin Trace Ratio `4` -/

private lemma toLin'_mul_end (A B : Mat7) : Matrix.toLin' (A * B) = Matrix.toLin' A * Matrix.toLin' B := Matrix.toLin'_mul A B

/-- The 7-dimensional fundamental representation `g2FundRep`, 14-dimensional adjoint representation
`g2AdjRep`, and Lie-algebra inclusion `g2ToSO7 : 𝔤₂(ℂ) ↪ 𝔰𝔬(7, ℂ)`. -/
def g2FundRep : g2Lie →ₗ⁅ℂ⁆ Module.End ℂ Vec7 where
  toFun X := Matrix.toLin' X.val
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _
  map_lie' {X Y} := by change Matrix.toLin' (X.val * Y.val - Y.val * X.val) = Matrix.toLin' X.val * Matrix.toLin' Y.val - Matrix.toLin' Y.val * Matrix.toLin' X.val; rw [map_sub, toLin'_mul_end, toLin'_mul_end]
def g2AdjRep : g2Lie →ₗ⁅ℂ⁆ Module.End ℂ g2Lie := LieAlgebra.ad ℂ g2Lie
def g2ToSO7 (X : g2Lie) : so7 := ⟨X.val, (Orthogonal.mem_so (Fin 7) ℂ X.val).mpr (g2Lie_skew X.2)⟩

private lemma trace_prodMap {U V : Type*} [AddCommGroup U] [Module ℂ U] [Module.Finite ℂ U]
    [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] (f : Module.End ℂ U) (g : Module.End ℂ V) :
    LinearMap.trace ℂ (U × V) (LinearMap.prodMap f g) = LinearMap.trace ℂ U f + LinearMap.trace ℂ V g := by
  have h1 : LinearMap.trace ℂ (U × V) ((LinearMap.inl ℂ U V ∘ₗ f) ∘ₗ LinearMap.fst ℂ U V) = LinearMap.trace ℂ U (LinearMap.fst ℂ U V ∘ₗ (LinearMap.inl ℂ U V ∘ₗ f)) :=
    LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.trace_comp_comm ℂ (U × V) U) (LinearMap.inl ℂ U V ∘ₗ f)) (LinearMap.fst ℂ U V)
  have h2 : LinearMap.trace ℂ (U × V) ((LinearMap.inr ℂ U V ∘ₗ g) ∘ₗ LinearMap.snd ℂ U V) = LinearMap.trace ℂ V (LinearMap.snd ℂ U V ∘ₗ (LinearMap.inr ℂ U V ∘ₗ g)) :=
    LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.trace_comp_comm ℂ (U × V) V) (LinearMap.inr ℂ U V ∘ₗ g)) (LinearMap.snd ℂ U V)
  rw [show LinearMap.prodMap f g = (LinearMap.inl ℂ U V ∘ₗ f) ∘ₗ LinearMap.fst ℂ U V + (LinearMap.inr ℂ U V ∘ₗ g) ∘ₗ LinearMap.snd ℂ U V from LinearMap.ext fun ⟨_, _⟩ => by simp, map_add, h1, h2]; rfl

private def mat7EquivFun : Mat7 ≃ₗ[ℂ] (Fin 7 × Fin 7 → ℂ) :=
  ⟨⟨⟨fun M p => M p.1 p.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun f i j => f (i, j), fun _ => rfl, fun _ => rfl⟩
private lemma trace_mat7_eq_sum (F : Module.End ℂ Mat7) : LinearMap.trace ℂ Mat7 F = ∑ i : Fin 7, ∑ j : Fin 7, F (Matrix.single i j 1) i j := by
  rw [← LinearMap.trace_conj' F mat7EquivFun, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (Fin 7 × Fin 7)), Matrix.trace, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hs : mat7EquivFun.symm (Pi.single (i, j) (1 : ℂ)) = Matrix.single i j (1 : ℂ) := by
    ext a b; change (Pi.single (M := fun _ => ℂ) (i, j) (1 : ℂ)) (a, b) = Matrix.single i j (1 : ℂ) a b
    by_cases ha : i = a <;> by_cases hb : j = b <;> simp [Matrix.single, ha, hb, eq_comm, Prod.ext_iff]
  change (mat7EquivFun (F (mat7EquivFun.symm (Pi.single (i, j) (1 : ℂ))))) (i, j) = _; rw [hs]; rfl

private def lrMap7 (A B : Mat7) : Module.End ℂ Mat7 := ⟨⟨fun M => A * M * B, fun _ _ => by simp [mul_add, add_mul]⟩, fun _ _ => by simp⟩
private def transMap7 : Module.End ℂ Mat7 := ⟨⟨fun M => Mᵀ, fun _ _ => Matrix.transpose_add _ _⟩, fun _ _ => Matrix.transpose_smul _ _⟩
private def adMat7 (X : Mat7) : Module.End ℂ Mat7 := lrMap7 X 1 - lrMap7 1 X
private lemma lrMap7_mul (A₁ B₁ A₂ B₂ : Mat7) : lrMap7 A₁ B₁ * lrMap7 A₂ B₂ = lrMap7 (A₁ * A₂) (B₂ * B₁) := LinearMap.ext fun _ => by simp [lrMap7, Matrix.mul_assoc]
private lemma lrMap7_single_apply (A B : Mat7) (i j a b : Fin 7) : lrMap7 A B (Matrix.single i j (1 : ℂ)) a b = A a i * B j b := by
  change ((A * Matrix.single i j (1 : ℂ)) * B) a b = A a i * B j b; simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply]
  rw [Finset.sum_eq_single j (fun _ _ h => by rw [Finset.sum_eq_zero fun _ _ => by simp [h.symm], zero_mul]) (fun h => absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single i (fun _ _ h => by simp [h.symm]) (fun h => absurd (Finset.mem_univ _) h)]; simp
private lemma trace_lrMap7 (A B : Mat7) : LinearMap.trace ℂ Mat7 (lrMap7 A B) = Matrix.trace A * Matrix.trace B := by rw [trace_mat7_eq_sum]; simp_rw [lrMap7_single_apply, ← Finset.mul_sum, ← Finset.sum_mul]; rfl
private lemma trace_transMap7_mul_lrMap7 (A B : Mat7) : LinearMap.trace ℂ Mat7 (transMap7 * lrMap7 A B) = Matrix.trace (A * Bᵀ) := by
  rw [trace_mat7_eq_sum]; simp_rw [show ∀ i j : Fin 7, (transMap7 * lrMap7 A B) (Matrix.single i j 1) i j = A j i * Bᵀ i j from fun i j => lrMap7_single_apply A B i j j i]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by simp [Matrix.mul_apply]

private def Sym7 : Submodule ℂ Mat7 where
  carrier := { M | Mᵀ = M }
  add_mem' {A B} hA hB := by change (A + B)ᵀ = A + B; rw [Matrix.transpose_add, hA, hB]
  zero_mem' := Matrix.transpose_zero
  smul_mem' c {A} hA := by change (c • A)ᵀ = c • A; rw [Matrix.transpose_smul, hA]

private def mat7SymSOEquiv : Mat7 ≃ₗ[ℂ] Sym7 × so7 where
  toFun M :=
    (⟨(2 : ℂ)⁻¹ • (M + Mᵀ), by change ((2 : ℂ)⁻¹ • (M + Mᵀ))ᵀ = _; rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]⟩,
     ⟨(2 : ℂ)⁻¹ • (M - Mᵀ), (Orthogonal.mem_so (Fin 7) ℂ _).mpr <| by rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose, ← smul_neg, neg_sub]⟩)
  invFun p := p.1.1 + p.2.val
  map_add' _ _ := Prod.ext (Subtype.ext <| by ext i j; simp [Matrix.transpose_add, smul_add]; ring) (Subtype.ext <| by ext i j; simp [Matrix.transpose_add, smul_add]; ring)
  map_smul' _ _ := Prod.ext (Subtype.ext <| by ext i j; simp [Matrix.transpose_smul, smul_smul, mul_comm]; ring) (Subtype.ext <| by ext i j; simp [Matrix.transpose_smul, smul_smul, mul_comm]; ring)
  left_inv M := by ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
  right_inv := fun ⟨⟨S, hS⟩, ⟨A, hA⟩⟩ => by
    change Sᵀ = S at hS; have hA' : Aᵀ = -A := (Orthogonal.mem_so (Fin 7) ℂ A).mp hA
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_) <;> (ext i j; simp only [Matrix.transpose_add, hS, hA', Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul]; ring)

private lemma so7_ad_quadTrace (X Y : so7) :
    LinearMap.trace ℂ so7 (LieAlgebra.ad ℂ so7 X * LieAlgebra.ad ℂ so7 Y) = 5 * Matrix.trace (X.val * Y.val) := by
  have hX : X.valᵀ = -X.val := (Orthogonal.mem_so (Fin 7) ℂ X.val).mp X.2
  have hY : Y.valᵀ = -Y.val := (Orthogonal.mem_so (Fin 7) ℂ Y.val).mp Y.2
  have htr0 (Z : so7) : Matrix.trace Z.val = 0 := by
    have h : Matrix.trace Z.val = -Matrix.trace Z.val := (Matrix.trace_transpose _).symm.trans (by rw [(Orthogonal.mem_so (Fin 7) ℂ Z.val).mp Z.2, Matrix.trace_neg])
    linear_combination h / 2
  have hpresS (Z : so7) {M : Mat7} (hM : M ∈ Sym7) : adMat7 Z.val M ∈ Sym7 := by
    change (Z.val * M * 1 - 1 * M * Z.val)ᵀ = Z.val * M * 1 - 1 * M * Z.val
    rw [Matrix.mul_one, Matrix.one_mul, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, (Orthogonal.mem_so (Fin 7) ℂ Z.val).mp Z.2, hM]; simp [sub_eq_add_neg, add_comm]
  let F : Module.End ℂ Mat7 := adMat7 X.val * adMat7 Y.val
  let FS : Module.End ℂ Sym7 := LinearMap.restrict F fun _ hM => hpresS X (hpresS Y hM)
  let FA : Module.End ℂ so7 := LieAlgebra.ad ℂ so7 X * LieAlgebra.ad ℂ so7 Y
  have hFA (A : so7) : F A.val = (FA A).val := by
    change X.val * (Y.val * A.val * 1 - 1 * A.val * Y.val) * 1 - 1 * (Y.val * A.val * 1 - 1 * A.val * Y.val) * X.val =
      X.val * (Y.val * A.val - A.val * Y.val) - (Y.val * A.val - A.val * Y.val) * X.val; simp
  have ht1 : LinearMap.trace ℂ Mat7 F = LinearMap.trace ℂ Sym7 FS + LinearMap.trace ℂ so7 FA := by
    rw [← LinearMap.trace_conj' F mat7SymSOEquiv, show mat7SymSOEquiv.conj F = LinearMap.prodMap FS FA from LinearMap.ext fun ⟨s, a⟩ => by
      change mat7SymSOEquiv (F (s.1 + a.val)) = (FS s, FA a); rw [map_add, show F s.1 = (FS s).1 from rfl, hFA a]; exact mat7SymSOEquiv.right_inv (FS s, FA a), trace_prodMap]
  have ht2 : LinearMap.trace ℂ Mat7 (transMap7 * F) = LinearMap.trace ℂ Sym7 FS - LinearMap.trace ℂ so7 FA := by
    rw [← LinearMap.trace_conj' (transMap7 * F) mat7SymSOEquiv, show mat7SymSOEquiv.conj (transMap7 * F) = LinearMap.prodMap FS (-FA) from LinearMap.ext fun ⟨s, a⟩ => by
      change mat7SymSOEquiv ((F (s.1 + a.val))ᵀ) = (FS s, -FA a)
      rw [map_add, show F s.1 = (FS s).1 from rfl, hFA a, Matrix.transpose_add, (FS s).2, (Orthogonal.mem_so (Fin 7) ℂ _).mp (FA a).2]
      exact mat7SymSOEquiv.right_inv (FS s, -FA a), trace_prodMap, map_neg, sub_eq_add_neg]
  have hexp : F = lrMap7 (X.val * Y.val) 1 - lrMap7 X.val Y.val - lrMap7 Y.val X.val + lrMap7 1 (Y.val * X.val) := by
    simp only [F, adMat7, sub_mul, mul_sub, lrMap7_mul, Matrix.mul_one, Matrix.one_mul]; abel
  have hev1 : LinearMap.trace ℂ Mat7 F = 14 * Matrix.trace (X.val * Y.val) := by
    rw [hexp]; simp only [map_add, map_sub, trace_lrMap7, Matrix.trace_one, Fintype.card_fin, htr0 X, htr0 Y, Matrix.trace_mul_comm Y.val X.val]; norm_num; ring
  have hev2 : LinearMap.trace ℂ Mat7 (transMap7 * F) = 4 * Matrix.trace (X.val * Y.val) := by
    rw [hexp, mul_add, mul_sub, mul_sub, map_add, map_sub, map_sub, trace_transMap7_mul_lrMap7, trace_transMap7_mul_lrMap7,
      trace_transMap7_mul_lrMap7, trace_transMap7_mul_lrMap7, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul, Matrix.transpose_mul,
      hX, hY, Matrix.mul_neg, Matrix.mul_neg, neg_mul_neg, Matrix.trace_neg, Matrix.trace_neg, Matrix.trace_mul_comm Y.val X.val]; ring
  linear_combination (-ht1 + ht2 + hev1 - hev2) / 2

private lemma so7EquivG2ProdVec_conj_ad (X : g2Lie) :
    so7EquivG2ProdVec.conj (LieAlgebra.ad ℂ so7 (g2ToSO7 X)) = LinearMap.prodMap (g2AdjRep X) (g2FundRep X) :=
  LinearMap.ext fun ⟨Y, v⟩ => by
    change so7EquivG2ProdVec (LieAlgebra.ad ℂ so7 (g2ToSO7 X) (so7EquivG2ProdVec.symm (Y, v))) = (g2AdjRep X Y, g2FundRep X v)
    rw [show LieAlgebra.ad ℂ so7 (g2ToSO7 X) (so7EquivG2ProdVec.symm (Y, v)) = so7EquivG2ProdVec.symm (g2AdjRep X Y, g2FundRep X v) from Subtype.ext <| by
      change X.val * (Y.val + octLeftMat v) - (Y.val + octLeftMat v) * X.val = (X.val * Y.val - Y.val * X.val) + octLeftMat (X.val.mulVec v)
      rw [← (isOctCrossDeriv_iff_comm_octLeftMat X.val).mp X.2 v, Matrix.mul_add, Matrix.add_mul]; abel, so7EquivG2ProdVec.apply_symm_apply]

/-- Quadratic trace of the 7-dimensional fundamental representation of `𝔤₂(ℂ)`. -/
theorem g2FundRep_quadTrace (X Y : g2Lie) : LinearMap.trace ℂ Vec7 (g2FundRep X * g2FundRep Y) = Matrix.trace (X.val * Y.val) := by change LinearMap.trace ℂ Vec7 (Matrix.toLin' X.val * Matrix.toLin' Y.val) = _; rw [← toLin'_mul_end, Matrix.trace_toLin'_eq]

/-- **Exceptional `G₂` Quadratic Dynkin Trace Identity (`T(14) / T(7) = 4`):** `Tr_{g2}(ad_X ∘ ad_Y) = 4 · Tr_{ℂ⁷}(X Y)`. -/
theorem g2AdjRep_quadTrace (X Y : g2Lie) : LinearMap.trace ℂ g2Lie (g2AdjRep X * g2AdjRep Y) = 4 * Matrix.trace (X.val * Y.val) := by
  have hconj : so7EquivG2ProdVec.conj (LieAlgebra.ad ℂ so7 (g2ToSO7 X) * LieAlgebra.ad ℂ so7 (g2ToSO7 Y)) =
      LinearMap.prodMap (g2AdjRep X * g2AdjRep Y) (g2FundRep X * g2FundRep Y) := by
    rw [show so7EquivG2ProdVec.conj (LieAlgebra.ad ℂ so7 (g2ToSO7 X) * LieAlgebra.ad ℂ so7 (g2ToSO7 Y)) =
      so7EquivG2ProdVec.conj (LieAlgebra.ad ℂ so7 (g2ToSO7 X)) * so7EquivG2ProdVec.conj (LieAlgebra.ad ℂ so7 (g2ToSO7 Y)) from
      LinearMap.ext fun _ => by simp [LinearEquiv.conj_apply], so7EquivG2ProdVec_conj_ad X, so7EquivG2ProdVec_conj_ad Y]
    exact LinearMap.ext fun ⟨_, _⟩ => rfl
  have htr : LinearMap.trace ℂ so7 (LieAlgebra.ad ℂ so7 (g2ToSO7 X) * LieAlgebra.ad ℂ so7 (g2ToSO7 Y)) =
      LinearMap.trace ℂ g2Lie (g2AdjRep X * g2AdjRep Y) + LinearMap.trace ℂ Vec7 (g2FundRep X * g2FundRep Y) := by
    rw [← LinearMap.trace_conj' _ so7EquivG2ProdVec, hconj, trace_prodMap]
  rw [so7_ad_quadTrace (g2ToSO7 X) (g2ToSO7 Y), g2FundRep_quadTrace X Y] at htr; change 5 * Matrix.trace (X.val * Y.val) = _ at htr; linear_combination -htr

theorem g2_adj_trace_eq_four_mul_fund_trace (X Y : g2Lie) : LinearMap.trace ℂ g2Lie (g2AdjRep X * g2AdjRep Y) = 4 * LinearMap.trace ℂ Vec7 (g2FundRep X * g2FundRep Y) := by rw [g2FundRep_quadTrace, g2AdjRep_quadTrace]
theorem g2Lie_killingForm_eq (X Y : g2Lie) : killingForm ℂ g2Lie X Y = 4 * Matrix.trace (X.val * Y.val) := by rw [killingForm_apply_apply]; exact g2AdjRep_quadTrace X Y

/-! ### 5. Off-Cartan Cubic Anomaly Vanishing, `[IsKilling]`, Non-Vacuity & Calculator Bridge -/

/-- **Off-Cartan Cubic Anomaly Vanishing (`7` of `G₂`):** `repSymCubicTraceK ℂ g2FundRep X Y Z = 0`. -/
theorem g2_fund_symCubicTrace_eq_zero (X Y Z : g2Lie) : repSymCubicTraceK ℂ g2FundRep X Y Z = 0 := by
  change LinearMap.trace ℂ Vec7 (Matrix.toLin' X.val * Matrix.toLin' Y.val * Matrix.toLin' Z.val +
      Matrix.toLin' Y.val * Matrix.toLin' X.val * Matrix.toLin' Z.val) = 0
  rw [map_add, ← toLin'_mul_end, ← toLin'_mul_end, ← toLin'_mul_end, ← toLin'_mul_end, Matrix.trace_toLin'_eq, Matrix.trace_toLin'_eq]
  have h : Matrix.trace (X.val * Y.val * Z.val) = -Matrix.trace (Y.val * X.val * Z.val) := by
    calc Matrix.trace (X.val * Y.val * Z.val) = Matrix.trace ((X.val * Y.val * Z.val)ᵀ) := (Matrix.trace_transpose _).symm
      _ = Matrix.trace (Z.valᵀ * (Y.valᵀ * X.valᵀ)) := by rw [Matrix.transpose_mul, Matrix.transpose_mul]
      _ = Matrix.trace ((-Z.val) * ((-Y.val) * (-X.val))) := by rw [g2Lie_skew X.2, g2Lie_skew Y.2, g2Lie_skew Z.2]
      _ = -Matrix.trace (Z.val * (Y.val * X.val)) := by simp
      _ = -Matrix.trace (Y.val * X.val * Z.val) := by rw [Matrix.trace_mul_comm Z.val (Y.val * X.val)]
  rw [h, neg_add_cancel]

/-- Invariant trace bilinear form `(X, Y) ↦ Tr_{ℂ⁷}(X Y)` on `𝔤₂(ℂ)`. -/
def g2TraceBilin : LinearMap.BilinForm ℂ g2Lie :=
  LinearMap.mk₂ ℂ (fun X Y : g2Lie => Matrix.trace (X.val * Y.val))
    (fun _ _ _ => by simp [Matrix.add_mul]) (fun _ _ _ => by simp) (fun _ _ _ => by simp [Matrix.mul_add]) (fun _ _ _ => by simp)

private lemma trace_mul_single7 (A : Mat7) (i j : Fin 7) : Matrix.trace (A * Matrix.single j i (1 : ℂ)) = A i j := by
  simp only [Matrix.trace, Matrix.diag_apply]
  have hterm (k : Fin 7) : (A * Matrix.single j i (1 : ℂ)) k k = if k = i then A i j else 0 := by
    simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply]
    by_cases hki : k = i
    · subst hki; rw [if_pos rfl, Finset.sum_eq_single j (fun _ _ h => by simp [h.symm]) (fun h => absurd (Finset.mem_univ _) h)]; simp
    · rw [if_neg hki]; exact Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hki]
  simp_rw [hterm]; simp

/-- Nondegeneracy of the trace bilinear form (and hence the Killing form) on `𝔤₂(ℂ)`. -/
theorem g2TraceBilin_nondegenerate : g2TraceBilin.Nondegenerate := by
  have hsep (U : g2Lie) (hU : ∀ V : g2Lie, Matrix.trace (U.val * V.val) = 0) : U = 0 := by
    apply Subtype.ext; ext i j
    have hAll (M : Mat7) : Matrix.trace (U.val * M) = 0 := by
      let p := mat7SymSOEquiv M; let q := so7EquivG2ProdVec p.2
      have hsplit1 : M = p.1.1 + p.2.val := (mat7SymSOEquiv.left_inv M).symm
      have hsplit2 : p.2.val = q.1.val + octLeftMat q.2 := congrArg Subtype.val (so7EquivG2ProdVec.left_inv p.2).symm
      have hsym : Matrix.trace (U.val * p.1.1) = 0 := by
        have h : Matrix.trace (U.val * p.1.1) = -Matrix.trace (U.val * p.1.1) := by
          calc Matrix.trace (U.val * p.1.1) = Matrix.trace ((U.val * p.1.1)ᵀ) := (Matrix.trace_transpose _).symm
            _ = Matrix.trace (p.1.1 * (-U.val)) := by rw [Matrix.transpose_mul, p.1.2, g2Lie_skew U.2]
            _ = -Matrix.trace (U.val * p.1.1) := by rw [Matrix.mul_neg, Matrix.trace_neg, Matrix.trace_mul_comm]
        linear_combination h / 2
      have horth : Matrix.trace (U.val * octLeftMat q.2) = 0 := by
        rw [octLeftMat_eq_sum_fanoOmega, Matrix.mul_sum, Matrix.trace_sum]
        exact Finset.sum_eq_zero fun a _ => by rw [Matrix.mul_smul, Matrix.trace_smul, g2Lie_trace_fanoOmega U a, smul_zero]
      rw [hsplit1, hsplit2, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, hsym, hU q.1, horth, zero_add, add_zero]
    simpa [trace_mul_single7] using hAll (Matrix.single j i 1)
  exact ⟨hsep, fun U hU => hsep U fun V => by rw [Matrix.trace_mul_comm]; exact hU V⟩

/-- Concrete `𝔤₂(ℂ) = Der(𝕆)` satisfies Mathlib's `[LieAlgebra.IsKilling ℂ g2Lie]`. -/
instance g2Lie_isKilling : LieAlgebra.IsKilling ℂ g2Lie := by
  constructor; ext A; simp only [LieIdeal.mem_killingCompl, LieSubmodule.mem_top, forall_true_left, LieSubmodule.mem_bot]
  refine ⟨fun hA => g2TraceBilin_nondegenerate.1 A fun B => ?_, fun h0 B => by rw [h0, map_zero]⟩
  have h := hA B; rw [g2Lie_killingForm_eq, Matrix.trace_mul_comm] at h; exact (mul_eq_zero.mp h).resolve_left (by norm_num)

private lemma g2TraceBilin_ad_inv (X U V : g2Lie) : g2TraceBilin (g2AdjRep X U) V + g2TraceBilin U (g2AdjRep X V) = 0 := by
  change Matrix.trace ((X.val * U.val - U.val * X.val) * V.val) + Matrix.trace (U.val * (X.val * V.val - V.val * X.val)) = 0
  rw [← Matrix.trace_add, show (X.val * U.val - U.val * X.val) * V.val + U.val * (X.val * V.val - V.val * X.val) =
    X.val * (U.val * V.val) - (U.val * V.val) * X.val by simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel,
    Matrix.trace_sub, Matrix.trace_mul_comm X.val (U.val * V.val), sub_self]

/-- **Off-Cartan Cubic Anomaly Vanishing (`14` of `G₂`):** `repSymCubicTraceK ℂ g2AdjRep X Y Z = 0`. -/
theorem g2_adj_symCubicTrace_eq_zero (X Y Z : g2Lie) : repSymCubicTraceK ℂ g2AdjRep X Y Z = 0 :=
  (repSymCubicTraceK_eq_zero_of_invariant_bilin g2AdjRep g2TraceBilin g2TraceBilin_nondegenerate g2TraceBilin_ad_inv).1 X Y Z

/-- Explicit non-zero element `g2GenA 0 ∈ g2Lie` witnessing non-vacuity (`Tr(X²) = -4 ≠ 0`, `Tr(ad_X²) = -16`). -/
def g2Witness : g2Lie := ⟨g2GenA 0, g2GenA_mem 0⟩
theorem exists_g2_quadTrace_ne_zero :
    ∃ X : g2Lie, Matrix.trace (X.val * X.val) = -4 ∧ Matrix.trace (X.val * X.val) ≠ 0 ∧
      LinearMap.trace ℂ g2Lie (g2AdjRep X * g2AdjRep X) = -16 := by
  have htr : Matrix.trace (g2Witness.val * g2Witness.val) = -4 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, g2Witness, g2GenA_cast, sub_zero]
    have hc := congrArg (Int.cast (R := ℂ)) (show ∑ i : Fin 7, ∑ j : Fin 7, g2GenA0Z i j * g2GenA0Z j i = -4 by decide)
    push_cast at hc; exact hc
  exact ⟨g2Witness, htr, by rw [htr]; norm_num, by rw [g2AdjRep_quadTrace, htr]; norm_num⟩

abbrev hwG2Fund : HighestWeight := toRatVec 1 [0, -1, 1]
abbrev hwG2Adj : HighestWeight := toRatVec 1 [-1, -1, 2]

/-- **Unified Exceptional `G₂ = Der(𝕆)` Representation-to-Formula Bridge Master Theorem:**
Links `Module.finrank`, `LinearMap.trace`, and `repSymCubicTraceK` of `g2FundRep` (`7`) and `g2AdjRep`
(`14`) to `WeylDimensionFormula` and `CertifiedReductiveEnumerator`, with a non-zero trace witness. -/
theorem g2_octonion_rep_bridge_master (X Y Z : g2Lie) :
    ((Module.finrank ℂ Vec7 : ℚ) = weylDimFromPosRoots posRootsG2 hwG2Fund ∧
     (Module.finrank ℂ Vec7 : ℚ) = repDim .g2 hwG2Fund ∧
     LinearMap.trace ℂ Vec7 (g2FundRep X * g2FundRep Y) = (repDynkinIndex .g2 hwG2Fund : ℂ) * Matrix.trace (X.val * Y.val) ∧
     repSymCubicTraceK ℂ g2FundRep X Y Z = (repCubicAnomaly .g2 hwG2Fund : ℂ)) ∧
    ((Module.finrank ℂ g2Lie : ℚ) = weylDimFromPosRoots posRootsG2 hwG2Adj ∧
     (Module.finrank ℂ g2Lie : ℚ) = repDim .g2 hwG2Adj ∧ (Module.finrank ℂ g2Lie : ℚ) = dimAlgOf .g2 ∧
     LinearMap.trace ℂ g2Lie (g2AdjRep X * g2AdjRep Y) = (repDynkinIndex .g2 hwG2Adj : ℂ) * Matrix.trace (X.val * Y.val) ∧
     LinearMap.trace ℂ g2Lie (g2AdjRep X * g2AdjRep Y) = 4 * LinearMap.trace ℂ Vec7 (g2FundRep X * g2FundRep Y) ∧
     repSymCubicTraceK ℂ g2AdjRep X Y Z = (repCubicAnomaly .g2 hwG2Adj : ℂ)) ∧
    (∃ W : g2Lie, Matrix.trace (W.val * W.val) = -4 ∧ Matrix.trace (W.val * W.val) ≠ 0) := by
  have hd := exceptional_and_so10_dims; have ht := so10_and_g2_dynkin
  have hdimG2 : dimAlgOf .g2 = 14 := by simp [dimAlgOf, posRootsG2, posRootsG2Z]; norm_num
  obtain ⟨W, hW, hWne, _⟩ := exists_g2_quadTrace_ne_zero
  refine ⟨⟨by rw [finrank_g2Fund, weylDim_G2_fund]; norm_num, by rw [finrank_g2Fund, hd.2.2.2.1]; norm_num,
    by rw [g2FundRep_quadTrace, ht.2.2.1]; norm_num, by rw [g2_fund_symCubicTrace_eq_zero]; simp [repCubicAnomaly]⟩,
    ⟨by rw [finrank_g2Lie, weylDim_G2_adj]; norm_num, by rw [finrank_g2Lie, hd.2.2.2.2.1]; norm_num,
     by rw [finrank_g2Lie, hdimG2]; norm_num, by rw [g2AdjRep_quadTrace, ht.2.2.2]; norm_num,
     g2_adj_trace_eq_four_mul_fund_trace X Y, by rw [g2_adj_symCubicTrace_eq_zero]; simp [repCubicAnomaly]⟩,
    ⟨W, hW, hWne⟩⟩

end
end EverythingIsALie.Lie.G2OctonionRepBridge
