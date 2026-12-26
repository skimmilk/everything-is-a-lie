/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodAlgebraCore
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Polynomial Action of the Mod-2 Steenrod Algebra via Bullett–Macdonald

Constructs the canonical `𝒜`-action `sqPolyAction m : SteenrodAlgebra →ₐ[ZMod 2] End(𝔽₂[x₀,…,x_{m-1}])`
sending `Sq⁰ = id`, `Sq¹(xᵢ) = xᵢ²`, `Sqᵏ(xᵢ) = 0` (`k ≥ 2`), and satisfying the Cartan formula.
All Adem relations are verified simultaneously via the Bullett–Macdonald identity in
`PowerSeries (ZMod 2)`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism

open scoped BigOperators

/-- The polynomial ring `𝔽₂[x₀, …, x_{m-1}]`. -/
abbrev PolyMod2 (m : ℕ) := MvPolynomial (Fin m) (ZMod 2)

/-- Total Steenrod square `Sq_t : 𝔽₂[x₀,…,x_{m-1}] →ₐ (𝔽₂[x₀,…,x_{m-1}])[t]` sending
`xᵢ ↦ xᵢ + t xᵢ²`. -/
noncomputable def totalSqPoly (m : ℕ) : PolyMod2 m →ₐ[ZMod 2] Polynomial (PolyMod2 m) :=
  MvPolynomial.aeval fun i =>
    Polynomial.C (MvPolynomial.X i) + Polynomial.X * Polynomial.C (MvPolynomial.X i ^ 2)

/-- The `k`-th Steenrod square operator `Sq^k : 𝔽₂[x₀,…,x_{m-1}] →ₗ 𝔽₂[x₀,…,x_{m-1}]`. -/
noncomputable def sqPolyOp (m k : ℕ) : PolyMod2 m →ₗ[ZMod 2] PolyMod2 m :=
  ((Polynomial.lcoeff (PolyMod2 m) k).restrictScalars (ZMod 2)).comp (totalSqPoly m).toLinearMap

lemma sqPolyOp_apply (m k : ℕ) (f : PolyMod2 m) :
    sqPolyOp m k f = (totalSqPoly m f).coeff k := rfl

theorem sqPolyOp_zero (m : ℕ) (f : PolyMod2 m) : sqPolyOp m 0 f = f := by
  have hcomp : (Polynomial.evalRingHom (0 : PolyMod2 m)).comp (totalSqPoly m).toRingHom =
      RingHom.id (PolyMod2 m) := by
    apply MvPolynomial.ringHom_ext <;> intro <;> simp [totalSqPoly]
  rw [sqPolyOp_apply, Polynomial.coeff_zero_eq_eval_zero]
  exact RingHom.congr_fun hcomp f

theorem sqPolyOp_X (m k : ℕ) (i : Fin m) :
    sqPolyOp m k (MvPolynomial.X i) =
      if k = 0 then MvPolynomial.X i else if k = 1 then MvPolynomial.X i ^ 2 else 0 := by
  simp only [sqPolyOp_apply, totalSqPoly, MvPolynomial.aeval_X, Polynomial.coeff_add,
    Polynomial.coeff_C]
  cases k with
  | zero => simp
  | succ k' =>
    cases k' with
    | zero => simp [-map_pow]
    | succ k'' => simp [-map_pow]

theorem sqPolyOp_one (m k : ℕ) :
    sqPolyOp m k (1 : PolyMod2 m) = if k = 0 then 1 else 0 := by
  simp [sqPolyOp_apply, map_one, Polynomial.coeff_one]

/-- Cartan formula for `sqPolyOp` on `𝔽₂[x₀,…,x_{m-1}]`. -/
theorem sqPolyOp_mul (m k : ℕ) (f g : PolyMod2 m) :
    sqPolyOp m k (f * g) =
      ∑ p ∈ Finset.antidiagonal k, sqPolyOp m p.1 f * sqPolyOp m p.2 g := by
  simp only [sqPolyOp_apply, map_mul, Polynomial.coeff_mul]

lemma sqPolyOp_X_mul (m k : ℕ) (i : Fin m) (g : PolyMod2 m) :
    sqPolyOp m k (MvPolynomial.X i * g) =
      MvPolynomial.X i * sqPolyOp m k g +
        if 1 ≤ k then MvPolynomial.X i ^ 2 * sqPolyOp m (k - 1) g else 0 := by
  rw [sqPolyOp_mul]
  cases k with
  | zero => simp [sqPolyOp_X]
  | succ k' =>
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => sqPolyOp m a (MvPolynomial.X i) * sqPolyOp m b g),
      Finset.sum_range_succ', Finset.sum_range_succ']
    have hrest : ∑ x ∈ Finset.range k',
        sqPolyOp m (x + 1 + 1) (MvPolynomial.X i) * sqPolyOp m (k' + 1 - (x + 1 + 1)) g = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [sqPolyOp_X]; simp
    rw [hrest, zero_add]
    simp only [sqPolyOp_X, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte,
      Nat.sub_zero, Nat.add_sub_cancel, le_add_iff_nonneg_left, zero_le]
    ring

private lemma isHomogeneous_smul {m d : ℕ} (r : ZMod 2) {f : PolyMod2 m}
    (hf : MvPolynomial.IsHomogeneous f d) : MvPolynomial.IsHomogeneous (r • f) d := by
  intro s hs
  rw [MvPolynomial.coeff_smul] at hs
  exact hf fun h0 => hs (by rw [h0, smul_zero])

private lemma isHomogeneous_sum {m d : ℕ} {ι : Type*} (s : Finset ι) (F : ι → PolyMod2 m)
    (h : ∀ i ∈ s, MvPolynomial.IsHomogeneous (F i) d) :
    MvPolynomial.IsHomogeneous (∑ i ∈ s, F i) d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using MvPolynomial.isHomogeneous_zero (Fin m) (ZMod 2) d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma weight_one_single_add {m : ℕ} (i : Fin m) (e : ℕ) (s : Fin m →₀ ℕ) :
    Finsupp.weight 1 (Finsupp.single i e + s) = e + Finsupp.weight 1 s := by
  simp [map_add, Finsupp.weight_apply]

private lemma as_sum_smul_monomial {m : ℕ} (f : PolyMod2 m) :
    f = ∑ s ∈ f.support, MvPolynomial.coeff s f • MvPolynomial.monomial s 1 := by
  conv_lhs => rw [MvPolynomial.as_sum f]
  exact Finset.sum_congr rfl fun s _ => by simp [MvPolynomial.smul_monomial]

lemma sqPolyOp_isHomogeneous_and_vanish (m : ℕ) :
    ∀ (d : ℕ) (f : PolyMod2 m), MvPolynomial.IsHomogeneous f d →
      (∀ k, MvPolynomial.IsHomogeneous (sqPolyOp m k f) (d + k)) ∧
      (∀ k, d < k → sqPolyOp m k f = 0) := by
  intro d f hf
  have hmono : ∀ (s : Fin m →₀ ℕ),
      (∀ k, MvPolynomial.IsHomogeneous (sqPolyOp m k (MvPolynomial.monomial s 1))
        (Finsupp.weight 1 s + k)) ∧
      (∀ k, Finsupp.weight 1 s < k → sqPolyOp m k (MvPolynomial.monomial s 1) = 0) := by
    intro s
    induction s using Finsupp.induction with
    | zero =>
      simp only [map_zero, zero_add, MvPolynomial.monomial_zero', map_one]
      refine ⟨fun k => ?_, fun k hk => by rw [sqPolyOp_one, if_neg (by omega)]⟩
      rw [sqPolyOp_one]; split_ifs with hk
      · subst hk; exact MvPolynomial.isHomogeneous_one _ _
      · exact MvPolynomial.isHomogeneous_zero _ _ _
    | single_add i e s hi he ih =>
      clear hi he
      induction e with
      | zero => simpa using ih
      | succ e' ihe =>
        rw [weight_one_single_add] at ihe ⊢
        have hmul : MvPolynomial.monomial (Finsupp.single i (e' + 1) + s) (1 : ZMod 2) =
            MvPolynomial.X i * MvPolynomial.monomial (Finsupp.single i e' + s) 1 := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, ← add_assoc,
            ← Finsupp.single_add, add_comm 1 e']
        rw [hmul]
        refine ⟨fun k => ?_, fun k hk => ?_⟩
        · rw [sqPolyOp_X_mul]
          refine MvPolynomial.IsHomogeneous.add ?_ ?_
          · have h1 := (MvPolynomial.isHomogeneous_X (ZMod 2) i).mul (ihe.1 k)
            rwa [show 1 + (e' + Finsupp.weight 1 s + k) = e' + 1 + Finsupp.weight 1 s + k by omega] at h1
          · split_ifs with hk
            · have hx2 : MvPolynomial.IsHomogeneous (MvPolynomial.X i ^ 2 : PolyMod2 m) 2 := by
                simpa [pow_two] using (MvPolynomial.isHomogeneous_X (ZMod 2) i).mul
                  (MvPolynomial.isHomogeneous_X (ZMod 2) i)
              have h2 := hx2.mul (ihe.1 (k - 1))
              rwa [show 2 + (e' + Finsupp.weight 1 s + (k - 1)) = e' + 1 + Finsupp.weight 1 s + k by omega] at h2
            · exact MvPolynomial.isHomogeneous_zero _ _ _
        · rw [sqPolyOp_X_mul, ihe.2 k (by omega), mul_zero, zero_add]
          split_ifs with h1
          · rw [ihe.2 (k - 1) (by omega), mul_zero]
          · rfl
  rw [as_sum_smul_monomial f]
  refine ⟨fun k => ?_, fun k hk => ?_⟩
  · rw [map_sum]; refine isHomogeneous_sum _ _ fun s hs => ?_
    rw [map_smul, ← hf (MvPolynomial.mem_support_iff.mp hs)]; exact isHomogeneous_smul _ ((hmono s).1 k)
  · rw [map_sum]; refine Finset.sum_eq_zero fun s hs => ?_
    rw [map_smul, (hmono s).2 k (by rw [hf (MvPolynomial.mem_support_iff.mp hs)]; omega), smul_zero]

/-! ### Bullett–Macdonald Homogenized Polynomial Action -/

private noncomputable def homogSqPoly (m : ℕ) (a : Polynomial (ZMod 2)) :
    PolyMod2 m →ₐ[ZMod 2] MvPolynomial (Fin m) (Polynomial (ZMod 2)) :=
  MvPolynomial.aeval fun i => MvPolynomial.C a * MvPolynomial.X i + MvPolynomial.X i ^ 2

private noncomputable def homogSqPolyExt (m : ℕ) (c : Polynomial (ZMod 2)) :
    MvPolynomial (Fin m) (Polynomial (ZMod 2)) →ₐ[Polynomial (ZMod 2)]
      MvPolynomial (Fin m) (Polynomial (ZMod 2)) :=
  MvPolynomial.aeval fun i => MvPolynomial.C c * MvPolynomial.X i + MvPolynomial.X i ^ 2

private lemma zmod2_two_eq_zero : (2 : ZMod 2) = 0 := by decide

private lemma char2_add_sq {R : Type*} [CommRing R] [Algebra (ZMod 2) R] (x y : R) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h2 : (2 : R) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) R) 2, zmod2_two_eq_zero, map_zero]
  calc (x + y) ^ 2 = x ^ 2 + 2 * (x * y) + y ^ 2 := by ring
    _ = x ^ 2 + 0 * (x * y) + y ^ 2 := by rw [h2]
    _ = x ^ 2 + y ^ 2 := by ring

private lemma homogSqPolyExt_comp_homogSqPoly (m : ℕ) (a c : Polynomial (ZMod 2)) (f : PolyMod2 m) :
    homogSqPolyExt m c (homogSqPoly m a f) =
      MvPolynomial.aeval
        (fun i => MvPolynomial.C (a * c) * MvPolynomial.X i +
          MvPolynomial.C (a + c ^ 2) * MvPolynomial.X i ^ 2 + MvPolynomial.X i ^ 4) f := by
  let lhs : PolyMod2 m →ₐ[ZMod 2] MvPolynomial (Fin m) (Polynomial (ZMod 2)) :=
    ((homogSqPolyExt m c).restrictScalars (ZMod 2)).comp (homogSqPoly m a)
  change lhs f = _
  suffices h : lhs = MvPolynomial.aeval
      (fun i => MvPolynomial.C (a * c) * MvPolynomial.X i +
        MvPolynomial.C (a + c ^ 2) * MvPolynomial.X i ^ 2 + MvPolynomial.X i ^ 4) by rw [h]
  apply MvPolynomial.algHom_ext
  intro i
  simp only [lhs, AlgHom.comp_apply, AlgHom.coe_restrictScalars', homogSqPoly, homogSqPolyExt,
    MvPolynomial.aeval_X, map_add, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
  rw [char2_add_sq]; simp only [mul_pow]; ring

private lemma homogSqPoly_eq_sum_sqPolyOp (m : ℕ) (a : Polynomial (ZMod 2))
    (d : ℕ) (f : PolyMod2 m) (hf : MvPolynomial.IsHomogeneous f d) :
    homogSqPoly m a f =
      ∑ j ∈ Finset.range (d + 1),
        MvPolynomial.C (a ^ (d - j)) * MvPolynomial.map Polynomial.C (sqPolyOp m j f) := by
  have hmono : ∀ (s : Fin m →₀ ℕ),
      homogSqPoly m a (MvPolynomial.monomial s 1) =
        ∑ j ∈ Finset.range (Finsupp.weight 1 s + 1),
          MvPolynomial.C (a ^ (Finsupp.weight 1 s - j)) *
            MvPolynomial.map Polynomial.C (sqPolyOp m j (MvPolynomial.monomial s 1)) := by
    intro s
    induction s using Finsupp.induction with
    | zero => simp [homogSqPoly, sqPolyOp_one]
    | single_add i e s hi he ih =>
      clear hi he
      induction e with
      | zero => simpa using ih
      | succ e' ihe =>
        rw [weight_one_single_add] at ihe ⊢
        set D := e' + Finsupp.weight 1 s
        set g : PolyMod2 m := MvPolynomial.monomial (Finsupp.single i e' + s) 1
        have hmul : MvPolynomial.monomial (Finsupp.single i (e' + 1) + s) (1 : ZMod 2) =
            MvPolynomial.X i * g := by
          rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, ← add_assoc,
            ← Finsupp.single_add, add_comm 1 e']
        have hg_hom : MvPolynomial.IsHomogeneous g D := by
          intro t ht
          rw [MvPolynomial.coeff_monomial] at ht
          split_ifs at ht with hts
          · subst hts; exact weight_one_single_add i e' s
          · exact absurd rfl ht
        have hg_van : sqPolyOp m (D + 1) g = 0 :=
          (sqPolyOp_isHomogeneous_and_vanish m D g hg_hom).2 (D + 1) (by omega)
        rw [hmul, map_mul, ihe]
        simp only [homogSqPoly, MvPolynomial.aeval_X, add_mul, Finset.mul_sum, Finset.sum_add_distrib]
        have hS1 : ∑ j ∈ Finset.range (D + 1),
            MvPolynomial.C a * MvPolynomial.X i *
              (MvPolynomial.C (a ^ (D - j)) * MvPolynomial.map Polynomial.C (sqPolyOp m j g)) =
            ∑ k ∈ Finset.range (D + 2),
              MvPolynomial.C (a ^ (D + 1 - k)) *
                (MvPolynomial.X i * MvPolynomial.map Polynomial.C (sqPolyOp m k g)) := by
          rw [Finset.sum_range_succ (n := D + 1), hg_van, map_zero, mul_zero, mul_zero, add_zero]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_range] at hj
          rw [show D + 1 - j = (D - j) + 1 by omega, pow_succ, map_mul]; ring
        have hS2 : ∑ j ∈ Finset.range (D + 1),
            MvPolynomial.X i ^ 2 *
              (MvPolynomial.C (a ^ (D - j)) * MvPolynomial.map Polynomial.C (sqPolyOp m j g)) =
            ∑ k ∈ Finset.range (D + 2),
              MvPolynomial.C (a ^ (D + 1 - k)) *
                (if 1 ≤ k then
                  MvPolynomial.X i ^ 2 * MvPolynomial.map Polynomial.C (sqPolyOp m (k - 1) g)
                else 0) := by
          rw [Finset.sum_range_succ' (n := D + 1)]
          simp only [show ¬(1 ≤ 0) by omega, ↓reduceIte, mul_zero, add_zero,
            le_add_iff_nonneg_left, zero_le, Nat.succ_sub_succ_eq_sub, Nat.sub_zero]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [hS1, hS2, ← Finset.sum_add_distrib, show e' + 1 + Finsupp.weight 1 s = D + 1 by omega]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [sqPolyOp_X_mul, map_add, map_mul, MvPolynomial.map_X, mul_add]
        congr 1; split_ifs <;> simp [map_mul, map_pow, MvPolynomial.map_X]
  rw [as_sum_smul_monomial f, map_sum]
  simp_rw [map_smul, hmono]
  have hswap : ∀ s ∈ f.support, MvPolynomial.coeff s f •
      ∑ j ∈ Finset.range (Finsupp.weight 1 s + 1), MvPolynomial.C (a ^ (Finsupp.weight 1 s - j)) *
        MvPolynomial.map Polynomial.C (sqPolyOp m j (MvPolynomial.monomial s 1)) =
      ∑ j ∈ Finset.range (d + 1), MvPolynomial.C (a ^ (d - j)) *
        MvPolynomial.map Polynomial.C (MvPolynomial.coeff s f • sqPolyOp m j (MvPolynomial.monomial s 1)) := by
    intro s hs
    rw [hf (MvPolynomial.mem_support_iff.mp hs), Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C]
    have hsmul : ∀ (r : ZMod 2) (P : MvPolynomial (Fin m) (Polynomial (ZMod 2))),
        r • P = MvPolynomial.C (Polynomial.C r) * P := fun r P => by rw [Algebra.smul_def]; rfl
    rw [hsmul]; ring
  rw [Finset.sum_congr rfl hswap, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, ← map_sum]; congr 1; simp only [map_sum, map_smul]

private lemma homogSqPolyExt_map_C (m : ℕ) (c : Polynomial (ZMod 2)) (g : PolyMod2 m) :
    homogSqPolyExt m c (MvPolynomial.map Polynomial.C g) = homogSqPoly m c g := by
  have hcomp : ((homogSqPolyExt m c).restrictScalars (ZMod 2)).comp
      (MvPolynomial.mapAlgHom (Algebra.ofId (ZMod 2) (Polynomial (ZMod 2)))) =
      homogSqPoly m c := by
    apply MvPolynomial.algHom_ext; intro i; simp [homogSqPolyExt, homogSqPoly]
  exact AlgHom.congr_fun hcomp g

/-! ### Negative Binomial Series in `PowerSeries (ZMod 2)` -/

/-- The formal power series `(1 + X)⁻ᵏ = ∑ r, C(k + r - 1, r) X^r` in `PowerSeries (ZMod 2)`. -/
private noncomputable def negBinom (k : ℕ) : PowerSeries (ZMod 2) :=
  match k with
  | 0 => 1
  | k' + 1 => PowerSeries.mk fun r => (Nat.choose (k' + r) r : ZMod 2)

private lemma one_add_X_mul_negBinom (k : ℕ) :
    (1 + PowerSeries.X : PowerSeries (ZMod 2)) * negBinom (k + 1) = negBinom k := by
  ext r
  rw [add_mul, one_mul, map_add]
  cases r with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, add_zero]
    cases k <;> simp [negBinom]
  | succ r' =>
    rw [PowerSeries.coeff_succ_X_mul]
    cases k with
    | zero =>
      simp only [negBinom, PowerSeries.coeff_mk, zero_add, Nat.choose_self, Nat.cast_one,
        PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte]
      decide
    | succ k' =>
      simp only [negBinom, PowerSeries.coeff_mk]
      have hpas : Nat.choose (k' + 1 + (r' + 1)) (r' + 1) =
          Nat.choose (k' + (r' + 1)) r' + Nat.choose (k' + (r' + 1)) (r' + 1) := by
        simpa [add_assoc, add_comm, add_left_comm] using Nat.choose_succ_succ (k' + 1 + r') r'
      rw [hpas, Nat.cast_add, show k' + 1 + r' = k' + (r' + 1) by omega]
      have hself : ∀ x : ZMod 2, x + x = 0 := fun x => by fin_cases x <;> decide
      rw [add_right_comm, hself, zero_add]

private lemma pow_one_add_X_mul_negBinom (k : ℕ) :
    (1 + PowerSeries.X : PowerSeries (ZMod 2)) ^ k * negBinom k = 1 := by
  induction k with
  | zero => simp [negBinom]
  | succ k ih => rw [pow_succ, mul_assoc, one_add_X_mul_negBinom, ih]

private lemma even_choose_two_mul (r : ℕ) (hr : 1 ≤ r) :
    ((Nat.choose (2 * r) r : ℕ) : ZMod 2) = 0 := by
  have h := Nat.add_one_mul_choose_eq (2 * r - 1) (r - 1)
  rw [show 2 * r - 1 + 1 = 2 * r by omega, show r - 1 + 1 = r by omega] at h
  have hdvd : 2 * Nat.choose (2 * r - 1) (r - 1) = Nat.choose (2 * r) r := by
    have : r * (2 * Nat.choose (2 * r - 1) (r - 1)) = r * Nat.choose (2 * r) r := by
      calc r * (2 * Nat.choose (2 * r - 1) (r - 1))
          = (2 * r) * Nat.choose (2 * r - 1) (r - 1) := by ring
        _ = Nat.choose (2 * r) r * r := h
        _ = r * Nat.choose (2 * r) r := mul_comm _ _
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  rw [← hdvd, Nat.cast_mul, Nat.cast_ofNat, zmod2_two_eq_zero, zero_mul]

private lemma coeff_negBinom_succ_self (r : ℕ) :
    PowerSeries.coeff r (negBinom (r + 1)) = if r = 0 then 1 else 0 := by
  cases r with
  | zero => simp [negBinom]
  | succ r' =>
    simp only [negBinom, PowerSeries.coeff_mk, Nat.succ_ne_zero, ↓reduceIte]
    rw [show r' + 1 + (r' + 1) = 2 * (r' + 1) by omega]
    exact even_choose_two_mul (r' + 1) (by omega)

private lemma coeff_X_pow_mul_negBinom_eq (M k : ℕ) :
    PowerSeries.coeff M ((PowerSeries.X : PowerSeries (ZMod 2)) ^ k *
      (1 + PowerSeries.X) ^ k * negBinom (M + 1)) = if k = M then 1 else 0 := by
  by_cases hgt : M < k
  · rw [if_neg (by omega), mul_assoc, PowerSeries.coeff_X_pow_mul']; exact if_neg (by omega)
  · push Not at hgt
    have hpow : (1 + PowerSeries.X : PowerSeries (ZMod 2)) ^ (M - k + 1) *
        ((1 + PowerSeries.X) ^ k * negBinom (M + 1)) = 1 := by
      rw [← mul_assoc, ← pow_add, show M - k + 1 + k = M + 1 by omega, pow_one_add_X_mul_negBinom]
    have hcancel : (1 + PowerSeries.X : PowerSeries (ZMod 2)) ^ k * negBinom (M + 1) =
        negBinom (M - k + 1) := by
      calc (1 + PowerSeries.X : PowerSeries (ZMod 2)) ^ k * negBinom (M + 1)
          = (negBinom (M - k + 1) * (1 + PowerSeries.X) ^ (M - k + 1)) *
              ((1 + PowerSeries.X) ^ k * negBinom (M + 1)) := by
            rw [mul_comm (negBinom _), pow_one_add_X_mul_negBinom, one_mul]
        _ = negBinom (M - k + 1) := by rw [mul_assoc, hpow, mul_one]
    rw [mul_assoc, hcancel, PowerSeries.coeff_X_pow_mul', if_pos hgt, coeff_negBinom_succ_self]
    by_cases heq : k = M
    · subst heq; simp
    · rw [if_neg heq, if_neg (by omega)]

private lemma coeff_one_add_X_pow_mul_negBinom (M a b : ℕ) (hb : M + 1 ≤ b) :
    PowerSeries.coeff M ((PowerSeries.X : PowerSeries (ZMod 2)) ^ a *
      (1 + PowerSeries.X) ^ b * negBinom (M + 1)) =
      if a ≤ M then (Nat.choose (b - (M + 1)) (M - a) : ZMod 2) else 0 := by
  set r := b - (M + 1)
  rw [mul_assoc, show b = r + (M + 1) by omega, pow_add, mul_assoc,
    pow_one_add_X_mul_negBinom, mul_one, PowerSeries.coeff_X_pow_mul']
  split_ifs with ha
  · rw [add_comm (1 : PowerSeries (ZMod 2)) PowerSeries.X, add_pow]
    simp only [one_pow, mul_one, map_sum]
    have hcoeff : ∀ j : ℕ, PowerSeries.coeff (M - a)
        ((PowerSeries.X : PowerSeries (ZMod 2)) ^ j * (Nat.choose r j : PowerSeries (ZMod 2))) =
        if j = M - a then (Nat.choose r j : ZMod 2) else 0 := fun j => by
      rw [mul_comm, ← map_natCast (PowerSeries.C (R := ZMod 2)), PowerSeries.coeff_C_mul,
        PowerSeries.coeff_X_pow]
      by_cases hj : j = M - a
      · rw [if_pos hj.symm, if_pos hj, mul_one]
      · rw [if_neg (Ne.symm hj), if_neg hj, mul_zero]
    simp_rw [hcoeff]; rw [Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · rw [Finset.mem_range] at hmem; rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  · rfl

/-! ### Adem Relations on Polynomials -/

private lemma homogSqPolyExt_coeff_homog (m d n : ℕ) (f : PolyMod2 m)
    (hf : MvPolynomial.IsHomogeneous f d) (μ : Fin m →₀ ℕ) (hμ : Finsupp.weight 1 μ = d + n)
    (a c : Polynomial (ZMod 2)) :
    MvPolynomial.coeff μ (homogSqPolyExt m c (homogSqPoly m a f)) =
      ∑ j ∈ Finset.range (d + 1), if j ≤ n ∧ n - j ≤ d + j then
        a ^ (d - j) * c ^ (d + j - (n - j)) *
          Polynomial.C (MvPolynomial.coeff μ (sqPolyOp m (n - j) (sqPolyOp m j f))) else 0 := by
  rw [homogSqPoly_eq_sum_sqPolyOp m a d f hf, map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj_hom := (sqPolyOp_isHomogeneous_and_vanish m d f hf).1 j
  rw [map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, MvPolynomial.algebraMap_eq,
    homogSqPolyExt_map_C, homogSqPoly_eq_sum_sqPolyOp m c (d + j) _ hj_hom,
    Finset.mul_sum, MvPolynomial.coeff_sum]
  have hvan : ∀ i, d + j + i ≠ d + n →
      MvPolynomial.coeff μ (sqPolyOp m i (sqPolyOp m j f)) = 0 := fun i hi => by
    by_contra hnz
    exact hi (((sqPolyOp_isHomogeneous_and_vanish m (d + j) _ hj_hom).1 i hnz).symm.trans hμ)
  by_cases hjn : j ≤ n ∧ n - j ≤ d + j
  · rw [if_pos hjn, Finset.sum_eq_single (n - j)]
    · simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map]; ring
    · intro i _ hi
      simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, hvan i (by omega), map_zero, mul_zero]
    · intro hnot; rw [Finset.mem_range] at hnot; omega
  · rw [if_neg hjn]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    simp only [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, hvan i (by omega), map_zero, mul_zero]

private lemma sqPolyOp_adem_homogeneous (m p q : ℕ) (hp : 0 < p) (hpq : p < 2 * q)
    (d : ℕ) (f : PolyMod2 m) (hf : MvPolynomial.IsHomogeneous f d) :
    sqPolyOp m p (sqPolyOp m q f) =
      ∑ c ∈ Finset.range (p / 2 + 1),
        (Nat.choose (q - c - 1) (p - 2 * c) : ZMod 2) •
          sqPolyOp m (p + q - c) (sqPolyOp m c f) := by
  by_cases hdq : d < q
  · rw [(sqPolyOp_isHomogeneous_and_vanish m d f hf).2 q hdq, map_zero]
    symm
    refine Finset.sum_eq_zero fun c hc => ?_
    rw [Finset.mem_range] at hc
    have hcf := (sqPolyOp_isHomogeneous_and_vanish m d f hf).1 c
    rw [(sqPolyOp_isHomogeneous_and_vanish m (d + c) _ hcf).2 (p + q - c) (by omega), smul_zero]
  push Not at hdq
  set n := p + q
  set M := d - q
  have hLHS_hom : MvPolynomial.IsHomogeneous (sqPolyOp m p (sqPolyOp m q f)) (d + n) := by
    have h1 := (sqPolyOp_isHomogeneous_and_vanish m (d + q) _
      ((sqPolyOp_isHomogeneous_and_vanish m d f hf).1 q)).1 p
    rwa [show d + q + p = d + n by omega] at h1
  have hRHS_hom : MvPolynomial.IsHomogeneous
      (∑ c ∈ Finset.range (p / 2 + 1),
        (Nat.choose (q - c - 1) (p - 2 * c) : ZMod 2) •
          sqPolyOp m (p + q - c) (sqPolyOp m c f)) (d + n) := by
    refine isHomogeneous_sum _ _ fun c hc => ?_
    rw [Finset.mem_range] at hc
    have h2 := (sqPolyOp_isHomogeneous_and_vanish m (d + c) _
      ((sqPolyOp_isHomogeneous_and_vanish m d f hf).1 c)).1 (p + q - c)
    rw [show d + c + (p + q - c) = d + n by omega] at h2
    exact isHomogeneous_smul _ h2
  ext μ
  by_cases hμ : Finsupp.weight 1 μ = d + n
  · let t : Polynomial (ZMod 2) := Polynomial.X
    have hbm : homogSqPolyExt m 1 (homogSqPoly m (t * (1 + t)) f) =
        homogSqPolyExt m t (homogSqPoly m (1 + t) f) := by
      rw [homogSqPolyExt_comp_homogSqPoly, homogSqPolyExt_comp_homogSqPoly]
      have hfn :
          (fun i : Fin m => MvPolynomial.C (t * (1 + t) * 1) * MvPolynomial.X i +
            MvPolynomial.C (t * (1 + t) + 1 ^ 2) * MvPolynomial.X i ^ 2 + MvPolynomial.X i ^ 4) =
          (fun i : Fin m => MvPolynomial.C ((1 + t) * t) * MvPolynomial.X i +
            MvPolynomial.C (1 + t + t ^ 2) * MvPolynomial.X i ^ 2 + MvPolynomial.X i ^ 4) := by
        funext i
        rw [show t * (1 + t) * 1 = (1 + t) * t by ring,
          show t * (1 + t) + (1 : Polynomial (ZMod 2)) ^ 2 = 1 + t + t ^ 2 by ring]
      rw [hfn]
    have hpoly := congrArg (MvPolynomial.coeff μ) hbm
    rw [homogSqPolyExt_coeff_homog m d n f hf μ hμ (t * (1 + t)) 1,
      homogSqPolyExt_coeff_homog m d n f hf μ hμ (1 + t) t] at hpoly
    let toPS : Polynomial (ZMod 2) →+* PowerSeries (ZMod 2) := Polynomial.coeToPowerSeries.ringHom
    have hps := congrArg (fun P => PowerSeries.coeff M (toPS P * negBinom (M + 1))) hpoly
    simp only [map_sum, Finset.sum_mul] at hps
    have hLHS_term : ∀ j, PowerSeries.coeff M
        (toPS ((t * (1 + t)) ^ (d - j) * 1 ^ (d + j - (n - j)) *
          Polynomial.C (MvPolynomial.coeff μ (sqPolyOp m (n - j) (sqPolyOp m j f)))) *
          negBinom (M + 1)) =
        (if d - j = M then 1 else 0) * MvPolynomial.coeff μ (sqPolyOp m (n - j) (sqPolyOp m j f)) := by
      intro j
      rw [one_pow, mul_one, mul_pow]
      simp only [toPS, map_mul, map_pow, map_add, map_one,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, Polynomial.coe_C, t]
      rw [mul_right_comm, mul_comm _ (PowerSeries.C _), mul_assoc, PowerSeries.coeff_C_mul,
        ← mul_assoc, coeff_X_pow_mul_negBinom_eq M (d - j), mul_comm]
    have hLHS_eval :
        ∑ j ∈ Finset.range (d + 1), PowerSeries.coeff M
          (toPS (if j ≤ n ∧ n - j ≤ d + j then
            (t * (1 + t)) ^ (d - j) * 1 ^ (d + j - (n - j)) *
              Polynomial.C (MvPolynomial.coeff μ (sqPolyOp m (n - j) (sqPolyOp m j f)))
            else 0) * negBinom (M + 1)) =
        MvPolynomial.coeff μ (sqPolyOp m p (sqPolyOp m q f)) := by
      rw [Finset.sum_eq_single q]
      · rw [if_pos (by omega), hLHS_term, if_pos rfl, one_mul, show n - q = p by omega]
      · intro j hj hne; rw [Finset.mem_range] at hj
        split_ifs
        · rw [hLHS_term, if_neg (by omega), zero_mul]
        · simp
      · intro hnot; rw [Finset.mem_range] at hnot; omega
    have hRHS_eval :
        ∑ c ∈ Finset.range (d + 1), PowerSeries.coeff M
          (toPS (if c ≤ n ∧ n - c ≤ d + c then
            (1 + t) ^ (d - c) * t ^ (d + c - (n - c)) *
              Polynomial.C (MvPolynomial.coeff μ (sqPolyOp m (n - c) (sqPolyOp m c f)))
            else 0) * negBinom (M + 1)) =
        ∑ c ∈ Finset.range (p / 2 + 1),
          (Nat.choose (q - c - 1) (p - 2 * c) : ZMod 2) *
            MvPolynomial.coeff μ (sqPolyOp m (p + q - c) (sqPolyOp m c f)) := by
      have hterm : ∀ c ∈ Finset.range (d + 1),
          PowerSeries.coeff M (toPS (if c ≤ n ∧ n - c ≤ d + c then
            (1 + t) ^ (d - c) * t ^ (d + c - (n - c)) *
              Polynomial.C (MvPolynomial.coeff μ (sqPolyOp m (n - c) (sqPolyOp m c f)))
            else 0) * negBinom (M + 1)) =
          if c < p / 2 + 1 then (Nat.choose (q - c - 1) (p - 2 * c) : ZMod 2) *
            MvPolynomial.coeff μ (sqPolyOp m (p + q - c) (sqPolyOp m c f)) else 0 := by
        intro c hc; rw [Finset.mem_range] at hc
        by_cases hc_small : c < p / 2 + 1
        · rw [if_pos hc_small]
          by_cases hcn : c ≤ n ∧ n - c ≤ d + c
          · rw [if_pos hcn]
            simp only [toPS, map_mul, map_pow, map_add, map_one,
              Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, Polynomial.coe_C, t]
            rw [mul_right_comm, mul_comm _ (PowerSeries.C _), mul_assoc, PowerSeries.coeff_C_mul,
              ← mul_assoc, mul_comm ((1 + PowerSeries.X) ^ _),
              coeff_one_add_X_pow_mul_negBinom M (d + c - (n - c)) (d - c) (by omega),
              if_pos (by omega), show d - c - (M + 1) = q - c - 1 by omega,
              show M - (d + c - (n - c)) = p - 2 * c by omega, mul_comm]
          · rw [if_neg hcn, map_zero, zero_mul, map_zero]
            have hcf := (sqPolyOp_isHomogeneous_and_vanish m d f hf).1 c
            rw [(sqPolyOp_isHomogeneous_and_vanish m (d + c) _ hcf).2 (p + q - c) (by omega),
              MvPolynomial.coeff_zero, mul_zero]
        · rw [if_neg hc_small]
          split_ifs
          · simp only [toPS, map_mul, map_pow, map_add, map_one,
              Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, Polynomial.coe_C, t]
            rw [mul_right_comm, mul_comm _ (PowerSeries.C _), mul_assoc, PowerSeries.coeff_C_mul,
              ← mul_assoc, mul_comm ((1 + PowerSeries.X) ^ _), mul_assoc,
              PowerSeries.coeff_X_pow_mul', if_neg (by omega), mul_zero]
          · simp
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter,
        show Finset.filter (fun c => c < p / 2 + 1) (Finset.range (d + 1)) =
          Finset.range (p / 2 + 1) by ext c; simp only [Finset.mem_filter, Finset.mem_range]; omega]
    rw [hLHS_eval, hRHS_eval] at hps
    simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul] using hps
  · have h1 : MvPolynomial.coeff μ (sqPolyOp m p (sqPolyOp m q f)) = 0 :=
      by_contradiction fun hnz => hμ (hLHS_hom hnz)
    have h2 : MvPolynomial.coeff μ (∑ c ∈ Finset.range (p / 2 + 1),
        (Nat.choose (q - c - 1) (p - 2 * c) : ZMod 2) • sqPolyOp m (p + q - c) (sqPolyOp m c f)) = 0 :=
      by_contradiction fun hnz => hμ (hRHS_hom hnz)
    rw [h1, h2]

/-- Adem relations hold for the polynomial operators `sqPolyOp m` on all of `𝔽₂[x₀,…,x_{m-1}]`. -/
theorem sqPolyOp_adem (m p q : ℕ) (hp : 0 < p) (hpq : p < 2 * q) (f : PolyMod2 m) :
    sqPolyOp m p (sqPolyOp m q f) =
      ∑ c ∈ Finset.range (p / 2 + 1),
        (Nat.choose (q - c - 1) (p - 2 * c) : ZMod 2) •
          sqPolyOp m (p + q - c) (sqPolyOp m c f) := by
  conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent f]
  conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent f]
  simp only [map_sum, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ =>
    sqPolyOp_adem_homogeneous m p q hp hpq d _ (MvPolynomial.homogeneousComponent_isHomogeneous d f)

/-- Algebra homomorphism `𝒜 →ₐ[ZMod 2] End_{𝔽₂}(𝔽₂[x₀,…,x_{m-1}])` giving the Cartan-formula
action of `SteenrodAlgebra` on the polynomial ring `MvPolynomial (Fin m) (ZMod 2)`. -/
noncomputable def sqPolyAction (m : ℕ) :
    SteenrodAlgebra →ₐ[ZMod 2] Module.End (ZMod 2) (PolyMod2 m) :=
  steenrodLift (sqPolyOp m)
    (LinearMap.ext (sqPolyOp_zero m))
    (fun a b ha hab => LinearMap.ext fun f => by
      simp only [Module.End.mul_apply, LinearMap.sum_apply, LinearMap.smul_apply]
      exact sqPolyOp_adem m a b ha hab f)

@[simp] theorem sqPolyAction_sqGen (m n : ℕ) : sqPolyAction m (sqGen n) = sqPolyOp m n :=
  steenrodLift_sqGen _ _ _ n

/-- Sanity check: `Sq¹(x₀) = x₀²` and `Sq¹ ≠ 0` in `𝒜`. -/
theorem sanity_sqPolyAction_nontrivial :
    sqPolyAction 1 (sqGen 1) (MvPolynomial.X 0) = MvPolynomial.X 0 ^ 2 ∧
    sqGen 1 ≠ 0 := by
  have h1 : sqPolyAction 1 (sqGen 1) (MvPolynomial.X 0) = MvPolynomial.X 0 ^ 2 := by
    simp [sqPolyOp_X]
  refine ⟨h1, fun h0 => ?_⟩
  rw [h0, map_zero, LinearMap.zero_apply] at h1
  have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.single 0 2)) h1
  have hX2 : (MvPolynomial.X 0 ^ 2 : PolyMod2 1) = MvPolynomial.monomial (Finsupp.single 0 2) 1 := by
    rw [MvPolynomial.X, MvPolynomial.monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [hX2, MvPolynomial.coeff_monomial, if_pos rfl, MvPolynomial.coeff_zero] at hcoeff
  exact zero_ne_one hcoeff

end SymmetryPhysics.Topology.GeometricBordism
