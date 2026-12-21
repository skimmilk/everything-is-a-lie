/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.NumberTheory.Bernoulli
import EverythingIsALie.Topology.Cobordism.HopfFibrationsBase
import EverythingIsALie.Topology.Cobordism.HirzebruchMultiplicativeSequences
import EverythingIsALie.Topology.AdamsBordism.TruncPolySteenrod

/-!
# Hopf Invariant `1`, Steenrod–Adem `n = 2^k` Obstruction, and Low-Dimensional Framed Bordism

Builds on `HopfFibrationsBase` (`S³ → S²`, `S⁷ → S⁴`, `S¹⁵ → S⁸`) to formalize:
1. **Mapping Cone Cohomology (`ℂℙ²`, `ℍℙ²`, `𝕆ℙ²`) and Steenrod–Adem `n = 2^k` Obstruction:**
   - Integral 3-cell mapping-cone ring `HopfConeRingZ h` (`u² = h · v`) with ring isomorphism
     `HopfConeRingZ 1 ≃+* TruncPoly ℤ 2` (`ℤ[u]/(u³)`).
   - Abstract mod-2 Steenrod–Adem 3-cell structure `ThreeCellSteenrodAlgebra n` with concrete
     realizations `projPlaneSteenrod k` (`ℝℙ², ℂℙ², ℍℙ², 𝕆ℙ²`) satisfying `Sq^(2^k) u = u² ≠ 0`,
     explicit Adem decompositions of `Sq³, Sq⁵, Sq⁶, Sq⁷`, and the general obstruction theorem
     `Sq^n u = 0 ∧ u² = 0` for every `n ≥ 1` not a power of `2` (in particular `n ∈ {3, 5, 6, 7}`).
2. **Adams `e`-Invariant, Bernoulli / `Im(J)` Denominators, and Framed Bordism (`Ω₁,₂,₃^{fr}`):**
   - Exact reduced rational values `adamsEFrac k = |bernoulli (2k)| / (4k)` and denominators
     `jOrder k = (24, 240, 504, 480, 264, 65520)` for `k = 1..6` proved from Mathlib's `bernoulli`.
   - Exact von Staudt–Clausen prime-product factorization of `(bernoulli (2k)).den`, divisibility
     `24 ∣ jOrder k` and `jOrder k ∣ 2^(2k+1) * (2^(2k) - 1)`, direct bridge
     `adamsEFrac 1 = -Hirzebruch.AHatPoly1 1 = 1/24`, and integrality kernels for `Ω₁,₂,₃^{fr}`.
3. **Master Packaging and Non-Vacuity Sanity Checks:**
   - `hopf_fibrations_and_framed_bordism_master` and `hopf_fibrations_and_framed_bordism_sanity`.
-/

namespace EverythingIsALie.Topology.HopfFibrationsAndFramedBordism

open scoped BigOperators
open EverythingIsALie.CompactLie.F4Group EverythingIsALie.Topology.Hirzebruch
open EverythingIsALie.Topology.WuAdemCobordism

noncomputable section

/-! ### 1. Mapping Cone Cohomology (`ℂℙ²`, `ℍℙ²`, `𝕆ℙ²`) and Steenrod–Adem `n = 2^k` Obstruction -/

section HopfInvariantAndSteenrod

/-- Integral cohomology ring `H*(C_f; ℤ) = ℤ⟨1, u, v⟩` of a 3-cell mapping cone
`C_f = S^n ∪_f e^{2n}` with Hopf invariant `h : ℤ` (`u² = h · v`). -/
@[ext]
structure HopfConeRingZ (h : ℤ) where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ

namespace HopfConeRingZ

variable {h : ℤ}

instance : Zero (HopfConeRingZ h) := ⟨⟨0, 0, 0⟩⟩
instance : One (HopfConeRingZ h) := ⟨⟨1, 0, 0⟩⟩
instance : Add (HopfConeRingZ h) := ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2⟩⟩
instance : Neg (HopfConeRingZ h) := ⟨fun x => ⟨-x.c0, -x.c1, -x.c2⟩⟩
instance : Sub (HopfConeRingZ h) := ⟨fun x y => ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2⟩⟩
instance : Mul (HopfConeRingZ h) :=
  ⟨fun x y => ⟨x.c0 * y.c0, x.c0 * y.c1 + x.c1 * y.c0,
    x.c0 * y.c2 + x.c2 * y.c0 + h * x.c1 * y.c1⟩⟩

@[simp] lemma zero_c0 : (0 : HopfConeRingZ h).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : HopfConeRingZ h).c1 = 0 := rfl
@[simp] lemma zero_c2 : (0 : HopfConeRingZ h).c2 = 0 := rfl
@[simp] lemma one_c0 : (1 : HopfConeRingZ h).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : HopfConeRingZ h).c1 = 0 := rfl
@[simp] lemma one_c2 : (1 : HopfConeRingZ h).c2 = 0 := rfl
@[simp] lemma add_c0 (x y : HopfConeRingZ h) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] lemma add_c1 (x y : HopfConeRingZ h) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] lemma add_c2 (x y : HopfConeRingZ h) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] lemma neg_c0 (x : HopfConeRingZ h) : (-x).c0 = -x.c0 := rfl
@[simp] lemma neg_c1 (x : HopfConeRingZ h) : (-x).c1 = -x.c1 := rfl
@[simp] lemma neg_c2 (x : HopfConeRingZ h) : (-x).c2 = -x.c2 := rfl
@[simp] lemma mul_c0 (x y : HopfConeRingZ h) : (x * y).c0 = x.c0 * y.c0 := rfl
@[simp] lemma mul_c1 (x y : HopfConeRingZ h) : (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 := rfl
@[simp] lemma mul_c2 (x y : HopfConeRingZ h) :
    (x * y).c2 = x.c0 * y.c2 + x.c2 * y.c0 + h * x.c1 * y.c1 := rfl

instance : CommRing (HopfConeRingZ h) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  add_comm _ _ := by ext <;> simp [add_comm]
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  mul_comm _ _ := by ext <;> simp <;> ring

def genU (h : ℤ) : HopfConeRingZ h := ⟨0, 1, 0⟩
def genV (h : ℤ) : HopfConeRingZ h := ⟨0, 0, 1⟩

private lemma natCast_c (h : ℤ) : ∀ n : ℕ,
    (n : HopfConeRingZ h).c0 = n ∧ (n : HopfConeRingZ h).c1 = 0 ∧ (n : HopfConeRingZ h).c2 = 0
  | 0 => by simp
  | n + 1 => by have ih := natCast_c h n; rw [Nat.cast_succ]; simp [ih]

private lemma intCast_c (h : ℤ) (m : ℤ) :
    (m : HopfConeRingZ h).c0 = m ∧ (m : HopfConeRingZ h).c1 = 0 ∧ (m : HopfConeRingZ h).c2 = 0 := by
  cases m with
  | ofNat n => simpa using natCast_c h n
  | negSucc n =>
    have ih := natCast_c h n
    rw [Int.cast_negSucc, Int.negSucc_eq]; simp [ih]

/-- Exact Hopf-invariant cup-square law: `u² = h · v` and `u³ = 0`. -/
theorem genU_sq (h : ℤ) : (genU h) ^ 2 = h • genV h ∧ (genU h) ^ 3 = 0 := by
  have hc := intCast_c h h
  exact ⟨by ext <;> simp [pow_two, genU, genV, zsmul_eq_mul, hc.1, hc.2.1, hc.2.2],
         by ext <;> simp [pow_succ, genU]⟩

/-- Exact ring isomorphism `HopfConeRingZ 1 ≃+* TruncPoly ℤ 2` (`H*(𝕂ℙ²; ℤ) ≅ ℤ[u]/(u³)`). -/
def oneEquivTruncPoly : HopfConeRingZ 1 ≃+* TruncPoly ℤ 2 where
  toFun x := ⟨![x.c0, x.c1, x.c2]⟩
  invFun f := ⟨f.coeff 0, f.coeff 1, f.coeff 2⟩
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_mul' _ _ := by
    ext i; fin_cases i
    · simp [TruncPoly.mul_coeff, TruncPoly.coeffNat_of_lt]
    · simp [TruncPoly.mul_coeff, Finset.Nat.antidiagonal_succ, TruncPoly.coeffNat_of_lt]
    · simp [TruncPoly.mul_coeff, Finset.Nat.antidiagonal_succ, TruncPoly.coeffNat_of_lt]; ring

/-- In `ℤ[u]/(u³)` (`ℂℙ², ℍℙ², 𝕆ℙ²`), the Hopf invariant is `1`: `u² = 1 · v ≠ 0` and `u³ = 0`. -/
theorem projective_plane_hopf_inv_one :
    let u : TruncPoly ℤ 2 := TruncPoly.mono 1 1
    let v : TruncPoly ℤ 2 := TruncPoly.mono 2 1
    u ^ 2 = (1 : ℤ) • v ∧ u ^ 3 = 0 ∧ u ^ 2 ≠ 0 := by
  refine ⟨by rw [one_smul, pow_two, TruncPoly.mono_mul_mono]; norm_num,
    by rw [pow_succ, pow_two, TruncPoly.mono_mul_mono, TruncPoly.mono_mul_mono]
       ext i; fin_cases i <;> simp [TruncPoly.mono_coeff],
    fun h => by
      have h2 := congrArg (fun f : TruncPoly ℤ 2 => f.coeff 2) h
      rw [pow_two, TruncPoly.mono_mul_mono] at h2; simp [TruncPoly.mono_coeff] at h2⟩

end HopfConeRingZ

/-- Lucas mod-2 identity: `C(2^k - 1, a) ≡ 1 (mod 2)` for `a < 2^k`. -/
theorem choose_pow_two_sub_one_mod_two :
    ∀ (k a : ℕ), a < 2 ^ k → ((Nat.choose (2 ^ k - 1) a : ℕ) : ZMod 2) = 1
  | 0, a, ha => by
    have h0 : a = 0 := by omega
    subst h0; simp
  | k + 1, a, ha => by
    have hlucas := @Choose.choose_modEq_choose_mod_mul_choose_div_nat (2 ^ (k + 1) - 1) a 2 ⟨Nat.prime_two⟩
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
    have hev : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have hEq := (ZMod.natCast_eq_natCast_iff _ _ 2).mpr hlucas
    have ha2 : (1 : ℕ).choose (a % 2) = 1 := by
      have : a % 2 < 2 := Nat.mod_lt a (by omega); interval_cases (a % 2) <;> decide
    rw [hEq, show (2 ^ (k + 1) - 1) % 2 = 1 by omega, show (2 ^ (k + 1) - 1) / 2 = 2 ^ k - 1 by omega,
      ha2, one_mul, choose_pow_two_sub_one_mod_two k (a / 2) (by omega)]

/-- Lucas mod-2 identity: `C(2^k - a - 1, a) ≡ 0 (mod 2)` for `0 < a < 2^k`. -/
theorem choose_pow_two_sub_sub_one_mod_two :
    ∀ (k a : ℕ), 0 < a → a < 2 ^ k → ((Nat.choose (2 ^ k - a - 1) a : ℕ) : ZMod 2) = 0
  | 0, _, _, _ => by omega
  | k + 1, a, ha0, ha => by
    have hlucas := @Choose.choose_modEq_choose_mod_mul_choose_div_nat (2 ^ (k + 1) - a - 1) a 2 ⟨Nat.prime_two⟩
    have hEq := (ZMod.natCast_eq_natCast_iff _ _ 2).mpr hlucas
    have hev : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    by_cases hodd : a % 2 = 1
    · rw [hEq, show (2 ^ (k + 1) - a - 1) % 2 = 0 by omega, hodd]; simp
    · have ih := choose_pow_two_sub_sub_one_mod_two k (a / 2) (by omega) (by omega)
      rw [hEq, show (2 ^ (k + 1) - a - 1) / 2 = 2 ^ k - a / 2 - 1 by omega, Nat.cast_mul, ih, mul_zero]

/-- Abstract mod-2 cohomology algebra `H*(C_f; 𝔽₂)` of a 3-cell mapping cone
`C_f = S^n ∪_f e^{2n}` equipped with Steenrod squares satisfying the Adem relations. -/
structure ThreeCellSteenrodAlgebra (n : ℕ) where
  A : Type
  commRing : CommRing A
  algebra : Algebra (ZMod 2) A
  homog : ℕ → Submodule (ZMod 2) A
  homog_gap : ∀ {k : ℕ} {x : A}, k ≠ 0 → k ≠ n → k ≠ 2 * n → x ∈ homog k → x = 0
  u : A
  hu : u ∈ homog n
  Sq : ℕ → A →ₗ[ZMod 2] A
  sq_zero : ∀ x : A, Sq 0 x = x
  sq_mem_homog : ∀ {i k : ℕ} {x : A}, x ∈ homog k → Sq i x ∈ homog (k + i)
  sq_self : ∀ {k : ℕ} {x : A}, x ∈ homog k → Sq k x = x ^ 2
  adem : ∀ {a b : ℕ}, 0 < a → a < 2 * b → ∀ x : A,
    Sq a (Sq b x) =
      ∑ j ∈ Finset.range (a / 2 + 1),
        ((Nat.choose (b - j - 1) (a - 2 * j) : ℕ) : ZMod 2) • Sq (a + b - j) (Sq j x)

attribute [instance] ThreeCellSteenrodAlgebra.commRing ThreeCellSteenrodAlgebra.algebra

private def projPlaneSqStep : TruncPoly (ZMod 2) 2 →ₗ[ZMod 2] TruncPoly (ZMod 2) 2 where
  toFun f := TruncPoly.mono 2 (f.coeff 1)
  map_add' _ _ := by ext j; fin_cases j <;> simp [TruncPoly.mono_coeff]
  map_smul' _ _ := by ext j; fin_cases j <;> simp [TruncPoly.mono_coeff]

private def projPlaneSq (k i : ℕ) : TruncPoly (ZMod 2) 2 →ₗ[ZMod 2] TruncPoly (ZMod 2) 2 :=
  if i = 0 then LinearMap.id else if i = 2 ^ k then projPlaneSqStep else 0

private lemma mono_zero_f2 : TruncPoly.mono (R := ZMod 2) (n := 2) 2 0 = 0 := by
  ext j; simp [TruncPoly.mono_coeff]

private lemma projPlaneSq_comp_pos (k p q : ℕ) (hp : 0 < p) (hq : 0 < q) (y : TruncPoly (ZMod 2) 2) :
    projPlaneSq k p (projPlaneSq k q y) = 0 := by
  simp only [projPlaneSq, if_neg (by omega : p ≠ 0), if_neg (by omega : q ≠ 0)]
  split_ifs <;> simp [projPlaneSqStep, TruncPoly.mono_coeff, mono_zero_f2]

/-- Concrete Steenrod–Adem realization for `n = 2^k` (`ℝℙ², ℂℙ², ℍℙ², 𝕆ℙ²` at `k = 0,1,2,3`). -/
def projPlaneSteenrod (k : ℕ) : ThreeCellSteenrodAlgebra (2 ^ k) where
  A := TruncPoly (ZMod 2) 2
  commRing := inferInstance
  algebra := inferInstance
  homog m :=
    { carrier := { f | (m ≠ 0 → f.coeff 0 = 0) ∧ (m ≠ 2 ^ k → f.coeff 1 = 0) ∧
        (m ≠ 2 * 2 ^ k → f.coeff 2 = 0) }
      zero_mem' := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
      add_mem' := fun {x y} hx hy => ⟨fun h => by simp [hx.1 h, hy.1 h],
        fun h => by simp [hx.2.1 h, hy.2.1 h], fun h => by simp [hx.2.2 h, hy.2.2 h]⟩
      smul_mem' := fun _ {x} hx => ⟨fun h => by simp [hx.1 h], fun h => by simp [hx.2.1 h],
        fun h => by simp [hx.2.2 h]⟩ }
  homog_gap := fun h0 h1 h2 hx => by ext i; fin_cases i; exact hx.1 h0; exact hx.2.1 h1; exact hx.2.2 h2
  u := TruncPoly.mono 1 1
  hu := ⟨fun _ => rfl, fun h => absurd rfl h, fun _ => rfl⟩
  Sq := projPlaneSq k
  sq_zero := fun _ => by simp [projPlaneSq]
  sq_mem_homog := fun {i m x} hx => by
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
    by_cases hi0 : i = 0
    · subst hi0; simpa [projPlaneSq] using hx
    · by_cases hin : i = 2 ^ k
      · subst hin
        simp only [projPlaneSq, if_neg hi0, ↓reduceIte, projPlaneSqStep, LinearMap.coe_mk, AddHom.coe_mk]
        exact ⟨fun _ => rfl, fun _ => rfl, fun hne => by simp [TruncPoly.mono_coeff, hx.2.1 (by omega)]⟩
      · simp only [projPlaneSq, if_neg hi0, if_neg hin, LinearMap.zero_apply]
        exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  sq_self := fun {m x} hx => by
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
    have hsq2 : ∀ c : ZMod 2, c * c = c := by decide
    by_cases hm0 : m = 0
    · subst hm0
      have hx1 : x.coeff 1 = 0 := hx.2.1 (by omega); have hx2 : x.coeff 2 = 0 := hx.2.2 (by omega)
      ext j; fin_cases j <;> simp [projPlaneSq, pow_two, TruncPoly.mul_coeff,
        Finset.Nat.antidiagonal_succ, TruncPoly.coeffNat_of_lt, hx1, hx2, hsq2]
    · by_cases hmn : m = 2 ^ k
      · subst hmn
        have hx0 : x.coeff 0 = 0 := hx.1 (by omega); have hx2 : x.coeff 2 = 0 := hx.2.2 (by omega)
        ext j; fin_cases j <;> simp [projPlaneSq, projPlaneSqStep, TruncPoly.mono_coeff,
          pow_two, TruncPoly.mul_coeff, Finset.Nat.antidiagonal_succ, TruncPoly.coeffNat_of_lt, hx0, hx2, hsq2]
      · have hx0 : x.coeff 0 = 0 := hx.1 hm0; have hx1 : x.coeff 1 = 0 := hx.2.1 hmn
        ext j; fin_cases j <;> simp [projPlaneSq, if_neg hm0, if_neg hmn, pow_two, TruncPoly.mul_coeff,
          Finset.Nat.antidiagonal_succ, TruncPoly.coeffNat_of_lt, hx0, hx1]
  adem := fun {a b} ha hab x => by
    rw [projPlaneSq_comp_pos k a b ha (by omega)]; symm
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjle : j ≤ a / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hj0 : j = 0
    · subst hj0; simp only [Nat.sub_zero, mul_zero, projPlaneSq, ↓reduceIte, LinearMap.id_apply]
      by_cases habn : a + b = 2 ^ k
      · rw [show b = 2 ^ k - a by omega, choose_pow_two_sub_sub_one_mod_two k a ha (by omega), zero_smul]
      · simp [if_neg habn, show a ≠ 0 by omega]
    · rw [projPlaneSq_comp_pos k (a + b - j) j (by omega) (by omega), smul_zero]

/-- On `projPlaneSteenrod k` (`ℝℙ², ℂℙ², ℍℙ², 𝕆ℙ²`), `Sq^(2^k)(u) = u² ≠ 0`. -/
theorem projPlaneSteenrod_hopf_inv_one (k : ℕ) :
    (projPlaneSteenrod k).Sq (2 ^ k) (projPlaneSteenrod k).u = (projPlaneSteenrod k).u ^ 2 ∧
    (projPlaneSteenrod k).u ^ 2 ≠ 0 := by
  refine ⟨(projPlaneSteenrod k).sq_self (projPlaneSteenrod k).hu, fun h => ?_⟩
  have h' : (TruncPoly.mono (R := ZMod 2) (n := 2) 1 1) ^ 2 = 0 := h
  rw [pow_two, TruncPoly.mono_mul_mono] at h'
  have h2 := congrArg (fun f : TruncPoly (ZMod 2) 2 => f.coeff 2) h'
  simp [TruncPoly.mono_coeff] at h2

/-- Explicit low-degree Steenrod–Adem decompositions (`Sq³, Sq⁵, Sq⁶, Sq⁷`). -/
theorem adem_low_degree_decompositions {n : ℕ} (M : ThreeCellSteenrodAlgebra n) (x : M.A) :
    M.Sq 3 x = M.Sq 1 (M.Sq 2 x) ∧ M.Sq 5 x = M.Sq 1 (M.Sq 4 x) ∧
    M.Sq 6 x = M.Sq 2 (M.Sq 4 x) + M.Sq 5 (M.Sq 1 x) ∧
    M.Sq 7 x = M.Sq 1 (M.Sq 2 (M.Sq 4 x)) := by
  have h12 : M.Sq 1 (M.Sq 2 x) = M.Sq 3 x := by
    have h := M.adem (a := 1) (b := 2) (by omega) (by omega) x
    rw [Finset.sum_range_one] at h; simpa [M.sq_zero] using h
  have h14 : M.Sq 1 (M.Sq 4 x) = M.Sq 5 x := by
    have h := M.adem (a := 1) (b := 4) (by omega) (by omega) x
    rw [Finset.sum_range_one, show ((Nat.choose 3 1 : ℕ) : ZMod 2) = 1 by decide] at h
    simpa [M.sq_zero] using h
  have h24 : M.Sq 2 (M.Sq 4 x) = M.Sq 6 x + M.Sq 5 (M.Sq 1 x) := by
    have h := M.adem (a := 2) (b := 4) (by omega) (by omega) x
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h
    rw [show ((Nat.choose (4 - 0 - 1) (2 - 2 * 0) : ℕ) : ZMod 2) = 1 by decide,
        show ((Nat.choose (4 - 1 - 1) (2 - 2 * 1) : ℕ) : ZMod 2) = 1 by decide] at h
    simpa [M.sq_zero] using h
  have h15 : ∀ y : M.A, M.Sq 1 (M.Sq 5 y) = 0 := fun y => by
    have h := M.adem (a := 1) (b := 5) (by omega) (by omega) y
    rw [Finset.sum_range_one, show ((Nat.choose (5 - 0 - 1) (1 - 2 * 0) : ℕ) : ZMod 2) = 0 by decide] at h
    simpa using h
  have h16 : M.Sq 1 (M.Sq 6 x) = M.Sq 7 x := by
    have h := M.adem (a := 1) (b := 6) (by omega) (by omega) x
    rw [Finset.sum_range_one, show ((Nat.choose (6 - 0 - 1) (1 - 2 * 0) : ℕ) : ZMod 2) = 1 by decide] at h
    simpa [M.sq_zero] using h
  have hchar2 : ∀ y : M.A, y + y = 0 := fun y => by
    have h : y + y = (2 : ZMod 2) • y := by rw [show (2 : ZMod 2) = 1 + 1 by decide, add_smul, one_smul]
    rw [h, show (2 : ZMod 2) = 0 by decide, zero_smul]
  have h6 : M.Sq 6 x = M.Sq 2 (M.Sq 4 x) + M.Sq 5 (M.Sq 1 x) := by rw [h24, add_assoc, hchar2, add_zero]
  exact ⟨h12.symm, h14.symm, h6, by rw [← h16, h6, map_add, h15, add_zero]⟩

/-- **General Steenrod–Adem `n = 2^k` Obstruction:**
For every `n ≥ 1` not a power of `2` and EVERY `M : ThreeCellSteenrodAlgebra n`, `Sq^n u = 0` and `u² = 0`. -/
theorem steenrod_adem_hopf_obstruction {n : ℕ} (hn : 1 ≤ n) (hnot : ¬ ∃ k : ℕ, n = 2 ^ k)
    (M : ThreeCellSteenrodAlgebra n) : M.Sq n M.u = 0 ∧ M.u ^ 2 = 0 := by
  set k : ℕ := Nat.log 2 n
  have hle : 2 ^ k ≤ n := Nat.pow_log_le_self 2 (by omega)
  have hlt : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by omega) n
  have hstrict : 2 ^ k < n := lt_of_le_of_ne hle (fun h => hnot ⟨k, h.symm⟩)
  set b : ℕ := 2 ^ k; set a : ℕ := n - b
  have hev : 2 ^ (k + 1) = 2 * b := by dsimp [b]; ring
  have hSqb : M.Sq b M.u = 0 := M.homog_gap (by omega) (by omega) (by omega) (M.sq_mem_homog M.hu)
  have hadem := M.adem (a := a) (b := b) (by omega) (by omega) M.u
  rw [hSqb, map_zero] at hadem
  have hrest : ∑ j ∈ Finset.range (a / 2 + 1),
      ((Nat.choose (b - j - 1) (a - 2 * j) : ℕ) : ZMod 2) • M.Sq (a + b - j) (M.Sq j M.u) =
      M.Sq n M.u := by
    rw [Finset.sum_eq_single 0]
    · simp only [Nat.sub_zero, mul_zero, M.sq_zero, show a + b = n by omega]
      rw [choose_pow_two_sub_one_mod_two k a (by omega), one_smul]
    · intro j hj hj0
      have hjle : j ≤ a / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [M.homog_gap (by omega) (by omega) (by omega) (M.sq_mem_homog M.hu), map_zero, smul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ _)) h
  have hSqn : M.Sq n M.u = 0 := by rw [← hrest, ← hadem]
  exact ⟨hSqn, by rw [← M.sq_self M.hu, hSqn]⟩

/-- Explicit Hopf-invariant-1 obstruction for `n ∈ {3, 5, 6, 7}`. -/
theorem hopf_inv_one_obstructed_3_5_6_7 :
    ∀ n ∈ ({3, 5, 6, 7} : Finset ℕ), ∀ M : ThreeCellSteenrodAlgebra n,
      M.Sq n M.u = 0 ∧ M.u ^ 2 = 0 := by
  intro n hn M
  refine steenrod_adem_hopf_obstruction ?_ ?_ M
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hn; omega
  · rintro ⟨k, hk⟩
    have hkl : k < 4 := by
      by_contra h
      have hge : 4 ≤ k := Nat.le_of_not_lt h
      have h16 : 16 ≤ 2 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by omega) hge)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hn; omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn
    interval_cases k <;> omega

end HopfInvariantAndSteenrod

/-! ### 2. Adams `e`-Invariant, Bernoulli / `Im(J)` Denominators, and Framed Bordism -/

section AdamsEInvariantAndFramedBordism

/-- Adams `e_ℝ`-invariant rational value `|B_{2k}| / (4k)` for the `Im(J)_{4k-1}` generator. -/
def adamsEFrac (k : ℕ) : ℚ := |bernoulli (2 * k)| / (4 * k : ℚ)

/-- Exact order of `Im(J)_{4k-1} ≅ ℤ / denom(|B_{2k}| / (4k))`. -/
def jOrder (k : ℕ) : ℕ := (adamsEFrac k).den

private lemma bernoulli'_choose_table :
    (Nat.choose 3 2 = 3 ∧ Nat.choose 4 2 = 6 ∧ Nat.choose 5 2 = 10 ∧ Nat.choose 5 4 = 5) ∧
    (Nat.choose 6 2 = 15 ∧ Nat.choose 6 4 = 15 ∧ Nat.choose 7 2 = 21 ∧ Nat.choose 7 4 = 35 ∧
      Nat.choose 7 6 = 7) ∧
    (Nat.choose 8 2 = 28 ∧ Nat.choose 8 4 = 70 ∧ Nat.choose 8 6 = 28 ∧
      Nat.choose 9 2 = 36 ∧ Nat.choose 9 4 = 126 ∧ Nat.choose 9 6 = 84 ∧ Nat.choose 9 8 = 9) ∧
    (Nat.choose 10 2 = 45 ∧ Nat.choose 10 4 = 210 ∧ Nat.choose 10 6 = 210 ∧ Nat.choose 10 8 = 45 ∧
      Nat.choose 11 2 = 55 ∧ Nat.choose 11 4 = 330 ∧ Nat.choose 11 6 = 462 ∧
      Nat.choose 11 8 = 165 ∧ Nat.choose 11 10 = 11) ∧
    (Nat.choose 12 2 = 66 ∧ Nat.choose 12 4 = 495 ∧ Nat.choose 12 6 = 924 ∧
      Nat.choose 12 8 = 495 ∧ Nat.choose 12 10 = 66) := by decide

/-- Exact low-degree Bernoulli numbers proved from Mathlib's `bernoulli'` recursion. -/
theorem bernoulli_low_values :
    bernoulli' 1 = 1 / 2 ∧ bernoulli 2 = 1 / 6 ∧ bernoulli 4 = -1 / 30 ∧
    bernoulli 6 = 1 / 42 ∧ bernoulli 8 = -1 / 30 ∧ bernoulli 10 = 5 / 66 ∧
    bernoulli 12 = -691 / 2730 := by
  rcases bernoulli'_choose_table with ⟨⟨c32, c42, c52, c54⟩, ⟨c62, c64, c72, c74, c76⟩,
    ⟨c82, c84, c86, c92, c94, c96, c98⟩, ⟨c102, c104, c106, c108, c112, c114, c116, c118, c1110⟩,
    ⟨c122, c124, c126, c128, c1210⟩⟩
  have h0 : bernoulli' 0 = 1 := bernoulli'_zero; have h1 : bernoulli' 1 = 1 / 2 := bernoulli'_one
  have h2 : bernoulli' 2 = 1 / 6 := by rw [bernoulli']; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, h0, h1]; norm_num
  have h3 : bernoulli' 3 = 0 := by rw [bernoulli']; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, h0, h1, h2, c32]; norm_num
  have h4 : bernoulli' 4 = -1 / 30 := by rw [bernoulli']; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, h0, h1, h2, h3, c42]; norm_num
  have h5 : bernoulli' 5 = 0 := by rw [bernoulli']; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, h0, h1, h2, h3, h4, c52, c54]; norm_num
  have h6 : bernoulli' 6 = 1 / 42 := by rw [bernoulli']; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, h0, h1, h2, h3, h4, h5, c62, c64]; norm_num
  have h7 : bernoulli' 7 = 0 := by rw [bernoulli']; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, h0, h1, h2, h3, h4, h5, h6, c72, c74, c76]; norm_num
  have h8 : bernoulli' 8 = -1 / 30 := by rw [bernoulli']; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, h0, h1, h2, h3, h4, h5, h6, h7, c82, c84, c86]; norm_num
  have h9 : bernoulli' 9 = 0 := by rw [bernoulli']; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, c92, c94, c96, c98]; norm_num
  have h10 : bernoulli' 10 = 5 / 66 := by rw [bernoulli']; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, c102, c104, c106, c108]; norm_num
  have h11 : bernoulli' 11 = 0 := by rw [bernoulli']; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, c112, c114, c116, c118, c1110]; norm_num
  have h12 : bernoulli' 12 = -691 / 2730 := by rw [bernoulli']; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, c122, c124, c126, c128, c1210]; norm_num
  refine ⟨h1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (rw [bernoulli_eq_bernoulli'_of_ne_one (by decide)]; assumption)

/-- Exact reduced fractions `|B_{2k}| / (4k)` and `Im(J)_{4k-1}` orders `jOrder k` for `k = 1..6`. -/
theorem adams_e_frac_and_jOrder_1_to_6 :
    (adamsEFrac 1 = 1 / 24 ∧ jOrder 1 = 24) ∧ (adamsEFrac 2 = 1 / 240 ∧ jOrder 2 = 240) ∧
    (adamsEFrac 3 = 1 / 504 ∧ jOrder 3 = 504) ∧ (adamsEFrac 4 = 1 / 480 ∧ jOrder 4 = 480) ∧
    (adamsEFrac 5 = 1 / 264 ∧ jOrder 5 = 264) ∧ (adamsEFrac 6 = 691 / 65520 ∧ jOrder 6 = 65520) := by
  rcases bernoulli_low_values with ⟨_, h2, h4, h6, h8, h10, h12⟩
  refine ⟨⟨by simp [adamsEFrac, h2]; norm_num, by simp [jOrder, adamsEFrac, h2]; norm_num⟩,
    ⟨by simp [adamsEFrac, h4]; norm_num, by simp [jOrder, adamsEFrac, h4]; norm_num⟩,
    ⟨by simp [adamsEFrac, h6]; norm_num, by simp [jOrder, adamsEFrac, h6]; norm_num⟩,
    ⟨by simp [adamsEFrac, h8]; norm_num, by simp [jOrder, adamsEFrac, h8]; norm_num⟩,
    ⟨by simp [adamsEFrac, h10]; norm_num, by simp [jOrder, adamsEFrac, h10]; norm_num⟩,
    ⟨by simp [adamsEFrac, h12]; norm_num, by simp [jOrder, adamsEFrac, h12]; norm_num⟩⟩

/-- Von Staudt–Clausen prime-product denominator `∏_{p prime, (p-1) ∣ 2k} p`. -/
def vscDenom (k : ℕ) : ℕ :=
  ((Finset.range (2 * k + 2)).filter fun p => Nat.Prime p ∧ (p - 1) ∣ (2 * k)).prod id

/-- Exact von Staudt–Clausen denominator check, `24 ∣ jOrder k`, and `jOrder k ∣ 2^(2k+1) * (2^(2k) - 1)`
for `k = 1..6` (with equality `24 = 8 * 3` at `k = 1`). -/
theorem vsc_and_adams_divisibility_1_to_6 :
    (∀ k ∈ ({1, 2, 3, 4, 5, 6} : Finset ℕ),
      (bernoulli (2 * k)).den = vscDenom k ∧ 24 ∣ jOrder k ∧
      jOrder k ∣ 2 ^ (2 * k + 1) * (2 ^ (2 * k) - 1)) ∧
    jOrder 1 = 2 ^ (2 * 1 + 1) * (2 ^ (2 * 1) - 1) := by
  rcases bernoulli_low_values with ⟨_, h2, h4, h6, h8, h10, h12⟩
  rcases adams_e_frac_and_jOrder_1_to_6 with ⟨⟨_, j1⟩, ⟨_, j2⟩, ⟨_, j3⟩, ⟨_, j4⟩, ⟨_, j5⟩, ⟨_, j6⟩⟩
  refine ⟨fun k hk => ?_, by rw [j1]; decide⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by rw [show 2 * 1 = 2 by rfl, h2, show (1 / 6 : ℚ).den = 6 by norm_num]; decide,
      by rw [j1], by rw [j1]; decide⟩
  · exact ⟨by rw [show 2 * 2 = 4 by rfl, h4, show (-1 / 30 : ℚ).den = 30 by norm_num]; decide,
      by rw [j2]; decide, by rw [j2]; decide⟩
  · exact ⟨by rw [show 2 * 3 = 6 by rfl, h6, show (1 / 42 : ℚ).den = 42 by norm_num]; decide,
      by rw [j3]; decide, by rw [j3]; decide⟩
  · exact ⟨by rw [show 2 * 4 = 8 by rfl, h8, show (-1 / 30 : ℚ).den = 30 by norm_num]; decide,
      by rw [j4]; decide, by rw [j4]; decide⟩
  · exact ⟨by rw [show 2 * 5 = 10 by rfl, h10, show (5 / 66 : ℚ).den = 66 by norm_num]; decide,
      by rw [j5]; decide, by rw [j5]; decide⟩
  · exact ⟨by rw [show 2 * 6 = 12 by rfl, h12, show (-691 / 2730 : ℚ).den = 2730 by norm_num]; decide,
      by rw [j6]; decide, by rw [j6]; decide⟩

/-- Direct bridge between `e_ℝ(S³_L) = 1/24` and `Hirzebruch.AHatPoly1 1 = -1/24`. -/
theorem adamsEFrac_one_eq_neg_AHatPoly1 :
    adamsEFrac 1 = -Hirzebruch.AHatPoly1 (1 : ℚ) ∧
    adamsEFrac 1 = -PowerSeries.coeff 2 Hirzebruch.Q_Ahat ∧
    24 * adamsEFrac 1 = 1 := by
  have h1 := adams_e_frac_and_jOrder_1_to_6.1.1
  exact ⟨by rw [h1, Hirzebruch.AHatPoly1]; norm_num,
    by rw [h1, Hirzebruch.Q_Ahat_coeffs.2.2.1]; norm_num, by rw [h1]; norm_num⟩

/-- Universal integrality criterion: `n * q ∈ ℤ ↔ q.den ∣ n`. -/
theorem int_mul_rat_is_int_iff_den_dvd (q : ℚ) (n : ℤ) :
    (∃ m : ℤ, (m : ℚ) = (n : ℚ) * q) ↔ (q.den : ℤ) ∣ n := by
  have hmul_den : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
  have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  constructor
  · rintro ⟨m, hm⟩
    have hq : ((m * (q.den : ℤ) : ℤ) : ℚ) = ((n * q.num : ℤ) : ℚ) := by
      push_cast; rw [hm, mul_assoc, hmul_den]
    have hdvd : (q.den : ℤ) ∣ n * q.num := ⟨m, by linarith [Int.cast_injective (α := ℚ) hq]⟩
    exact (Int.isCoprime_iff_nat_coprime.mpr (Nat.coprime_comm.mp q.reduced)).dvd_of_dvd_mul_right hdvd
  · rintro ⟨t, rfl⟩
    refine ⟨t * q.num, ?_⟩
    apply mul_right_cancel₀ hd
    calc ((t * q.num : ℤ) : ℚ) * (q.den : ℚ) = (q.den : ℚ) * (t : ℚ) * (q.num : ℚ) := by push_cast; ring
      _ = (((q.den : ℤ) * t : ℤ) : ℚ) * q * (q.den : ℚ) := by
          push_cast; rw [mul_assoc _ q, hmul_den]

def adamsE1 (n : ℤ) : ℚ := (n : ℚ) * (1 / 2)
def adamsE2 (n : ℤ) : ℚ := (n : ℚ) * (1 / 2)
def adamsE3 (n : ℤ) : ℚ := (n : ℚ) * adamsEFrac 1

/-- Exact integrality kernels for `Ω₁^{fr} ≅ ℤ₂`, `Ω₂^{fr} ≅ ℤ₂`, and `Ω₃^{fr} ≅ ℤ₂₄`. -/
theorem framed_bordism_adams_e_kernels (n : ℤ) :
    ((∃ m : ℤ, (m : ℚ) = adamsE1 n) ↔ (2 : ℤ) ∣ n) ∧
    ((∃ m : ℤ, (m : ℚ) = adamsE2 n) ↔ (2 : ℤ) ∣ n) ∧
    ((∃ m : ℤ, (m : ℚ) = adamsE3 n) ↔ (24 : ℤ) ∣ n) := by
  have h12 : ((1 / 2 : ℚ).den : ℤ) = 2 := by norm_num
  have h24 : ((adamsEFrac 1).den : ℤ) = 24 := by exact_mod_cast adams_e_frac_and_jOrder_1_to_6.1.2
  exact ⟨by simpa [adamsE1, h12] using int_mul_rat_is_int_iff_den_dvd (1 / 2 : ℚ) n,
         by simpa [adamsE2, h12] using int_mul_rat_is_int_iff_den_dvd (1 / 2 : ℚ) n,
         by simpa [adamsE3, h24] using int_mul_rat_is_int_iff_den_dvd (adamsEFrac 1) n⟩

end AdamsEInvariantAndFramedBordism

/-! ### 3. Master Theorem and Explicit Sanity Checks -/

/-- Master theorem packaging the analytic Hopf fibrations (`ℂ, ℍ, 𝕆`), Steenrod–Adem Hopf-invariant-1
realization and obstruction, and Bernoulli / Adams `e`-invariant framed-bordism denominators. -/
theorem hopf_fibrations_and_framed_bordism_master :
    ((∀ z ∈ S3C, hopfC z ∈ S2C) ∧ (∀ p ∈ S2C, ∃ z ∈ S3C, hopfC z = p) ∧
     (∀ x ∈ S3C, ∀ y ∈ S3C, hopfC x = hopfC y ↔ ∃ θ : ℝ, y = rotC θ x)) ∧
    ((∀ q ∈ S7H, hopfH q ∈ S4H) ∧ (∀ p ∈ S4H, ∃ q ∈ S7H, hopfH q = p) ∧
     (∀ x ∈ S7H, ∀ y ∈ S7H, hopfH x = hopfH y ↔
        ∃ u : QuatR, Quaternion.normSq u = 1 ∧ y = (x.1 * u, x.2 * u))) ∧
    ((∀ x ∈ S15O, hopfO x ∈ S8O) ∧ (∀ p ∈ S8O, ∃ x ∈ S15O, hopfO x = p) ∧
     (∀ x : OctR × OctR, (x ∈ S15O ∧ hopfO x = (0, 1)) ↔ (x.1 ∈ S7O ∧ x.2 = 0)) ∧
     (∀ x : OctR × OctR, (x ∈ S15O ∧ hopfO x = (0, -1)) ↔ (x.1 = 0 ∧ x.2 ∈ S7O))) ∧
    ((∀ k : ℕ, (projPlaneSteenrod k).Sq (2 ^ k) (projPlaneSteenrod k).u =
        (projPlaneSteenrod k).u ^ 2 ∧ (projPlaneSteenrod k).u ^ 2 ≠ 0) ∧
     (∀ n ∈ ({3, 5, 6, 7} : Finset ℕ), ∀ M : ThreeCellSteenrodAlgebra n,
        M.Sq n M.u = 0 ∧ M.u ^ 2 = 0)) ∧
    ((jOrder 1 = 24 ∧ jOrder 2 = 240 ∧ jOrder 3 = 504 ∧
      jOrder 4 = 480 ∧ jOrder 5 = 264 ∧ jOrder 6 = 65520) ∧
     (adamsEFrac 1 = -Hirzebruch.AHatPoly1 (1 : ℚ) ∧ 24 * adamsEFrac 1 = 1) ∧
     (∀ n : ℤ, ((∃ m : ℤ, (m : ℚ) = adamsE1 n) ↔ (2 : ℤ) ∣ n) ∧
               ((∃ m : ℤ, (m : ℚ) = adamsE2 n) ↔ (2 : ℤ) ∣ n) ∧
               ((∃ m : ℤ, (m : ℚ) = adamsE3 n) ↔ (24 : ℤ) ∣ n))) :=
  have hJ := adams_e_frac_and_jOrder_1_to_6
  ⟨⟨fun _ hz => hopfC_maps_S3_to_S2 hz, fun _ hp => hopfC_surj_S2 hp, fun _ hx _ hy => hopfC_eq_iff_rotC hx hy⟩,
   ⟨fun _ hq => hopfH_maps_S7_to_S4 hq, fun _ hp => hopfH_surj_S4 hp, fun _ hx _ hy => hopfH_eq_iff_right_mul hx hy⟩,
   ⟨fun _ hx => hopfO_maps_S15_to_S8 hx, fun _ hp => hopfO_surj_S8 hp, hopfO_fiber_north, hopfO_fiber_south⟩,
   ⟨projPlaneSteenrod_hopf_inv_one, hopf_inv_one_obstructed_3_5_6_7⟩,
   ⟨⟨hJ.1.2, hJ.2.1.2, hJ.2.2.1.2, hJ.2.2.2.1.2, hJ.2.2.2.2.1.2, hJ.2.2.2.2.2.2⟩,
    ⟨adamsEFrac_one_eq_neg_AHatPoly1.1, adamsEFrac_one_eq_neg_AHatPoly1.2.2⟩,
    framed_bordism_adams_e_kernels⟩⟩

/-- Unit imaginary quaternion `i ∈ Sp(1)` used as a concrete fiber witness on `S⁷`. -/
def quatI : QuatR := ⟨0, 1, 0, 0⟩

/-- Explicit non-vacuity and separation sanity checks across all three parts. -/
theorem hopf_fibrations_and_framed_bordism_sanity :
    (((1 : ℂ), (0 : ℂ)) ∈ S3C ∧ (Complex.I, (0 : ℂ)) ∈ S3C ∧
     ((1 : ℂ), (0 : ℂ)) ≠ (Complex.I, (0 : ℂ)) ∧
     hopfC (1, 0) = hopfC (Complex.I, 0) ∧ hopfC (1, 0) ≠ hopfC (0, 1)) ∧
    (((1 : QuatR), (0 : QuatR)) ∈ S7H ∧ (quatI, (0 : QuatR)) ∈ S7H ∧
     hopfH (1, 0) = hopfH (quatI, 0) ∧ hopfH (1, 0) ≠ hopfH (0, 1)) ∧
    ((octOne, (0 : OctR)) ∈ S15O ∧ hopfO (octOne, 0) = (0, 1) ∧
     ((0 : OctR), octOne) ∈ S15O ∧ hopfO (0, octOne) = (0, -1)) ∧
    ((¬ ∃ m : ℤ, (m : ℚ) = adamsE1 1) ∧ (∃ m : ℤ, (m : ℚ) = adamsE1 2) ∧
     (¬ ∃ m : ℤ, (m : ℚ) = adamsE3 1) ∧ (¬ ∃ m : ℤ, (m : ℚ) = adamsE3 12) ∧
     (∃ m : ℤ, (m : ℚ) = adamsE3 24)) := by
  have hi_norm : Quaternion.normSq quatI = 1 := by rw [Quaternion.normSq_def']; simp [quatI]
  refine ⟨⟨by simp [S3C, normSqC2], by simp [S3C, normSqC2],
            fun h => by have := congrArg (fun p : ℂ × ℂ => p.1.im) h; norm_num at this,
            by simp [hopfC], fun h => by have := congrArg Prod.snd h; norm_num [hopfC] at this⟩,
          ⟨by simp [S7H, normSqH2], by simp [S7H, normSqH2, hi_norm],
            by simp [hopfH, hi_norm], fun h => by have := congrArg Prod.snd h; norm_num [hopfH] at this⟩,
          ⟨by simp [S15O, normSqO2, octNormSq_one, octNormSq_zero],
            by simp [hopfO, octNormSq_one, octNormSq_zero],
            by simp [S15O, normSqO2, octNormSq_one, octNormSq_zero],
            by simp [hopfO, octNormSq_one, octNormSq_zero]⟩,
          ⟨by rw [(framed_bordism_adams_e_kernels 1).1]; decide,
           by rw [(framed_bordism_adams_e_kernels 2).1],
           by rw [(framed_bordism_adams_e_kernels 1).2.2]; decide,
           by rw [(framed_bordism_adams_e_kernels 12).2.2]; decide,
           by rw [(framed_bordism_adams_e_kernels 24).2.2]⟩⟩

end

end EverythingIsALie.Topology.HopfFibrationsAndFramedBordism
