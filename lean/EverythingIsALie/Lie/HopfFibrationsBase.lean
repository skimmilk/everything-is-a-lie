/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import EverythingIsALie.Lie.CompactF4OctonionTriality

/-!
# Explicit Analytic Hopf Fibrations on Unit Spheres (`S³ → S²`, `S⁷ → S⁴`, `S¹⁵ → S⁸`)

Constructs the three division-algebra Hopf maps over `ℂ`, `ℍ`, and `𝕆` from first principles:
1. **Complex Hopf Fibration `hopfC : ℂ × ℂ → ℂ × ℝ`** (with real-coordinate bridge
   `hopfR4 : (Fin 4 → ℝ) → (Fin 3 → ℝ)`): exact norm law `‖hopfC z‖² = (‖z‖²)²`, `S³ → S²`
   surjectivity, and exact `U(1) ≅ S¹` fiber classification
   `hopfC x = hopfC y ↔ ∃ θ : ℝ, y = rotC θ x`.
2. **Quaternionic Hopf Fibration `hopfH : Quaternion ℝ × Quaternion ℝ → Quaternion ℝ × ℝ`:**
   exact norm law, `S⁷ → S⁴` surjectivity, and exact `Sp(1) ≅ S³` right fiber classification
   `hopfH x = hopfH y ↔ ∃ u, normSq u = 1 ∧ y = (x.1 * u, x.2 * u)`.
3. **Octonionic Hopf Fibration `hopfO : OctR × OctR → OctR × ℝ`** over `CompactF4Group.octMulR`:
   first-principles octonion norm multiplicativity `octNormSq (octMulR x y) = octNormSq x * octNormSq y`,
   exact norm law, `S¹⁵ → S⁸` surjectivity, and exact north/south-pole fibers `S⁷ × {0}` and `{0} × S⁷`.
-/

namespace EverythingIsALie.Lie.HopfFibrationsAndFramedBordism

open scoped BigOperators
open EverythingIsALie.Lie.CompactF4Group

noncomputable section

private lemma hopf_surj_arith {w t : ℝ} (hw : 0 ≤ w) (hp : w + t ^ 2 = 1) (ht : t ≠ -1) :
    let r := Real.sqrt ((1 + t) / 2)
    0 < r ∧ r ^ 2 + (2 * r)⁻¹ ^ 2 * w = 1 ∧ r ^ 2 - (2 * r)⁻¹ ^ 2 * w = t := by
  have hpos : 0 < (1 + t) / 2 := by
    have : -1 < t := lt_of_le_of_ne (by nlinarith) (Ne.symm ht); linarith
  have hr : 0 < Real.sqrt ((1 + t) / 2) := Real.sqrt_pos.mpr hpos
  have hsq : Real.sqrt ((1 + t) / 2) ^ 2 = (1 + t) / 2 := Real.sq_sqrt (le_of_lt hpos)
  have h2r : (2 * Real.sqrt ((1 + t) / 2)) ^ 2 ≠ 0 := by positivity
  refine ⟨hr, ?_, ?_⟩ <;> (rw [inv_pow]; field_simp [h2r]; nlinarith [hsq, hp])

/-! ### 1. Complex Hopf Fibration (`S¹ → S³ → S²`) -/

section ComplexHopf

def normSqC2 (z : ℂ × ℂ) : ℝ := Complex.normSq z.1 + Complex.normSq z.2
def normSqCR (p : ℂ × ℝ) : ℝ := Complex.normSq p.1 + p.2 ^ 2
def S3C : Set (ℂ × ℂ) := { z | normSqC2 z = 1 }
def S2C : Set (ℂ × ℝ) := { p | normSqCR p = 1 }

/-- Complex Hopf map `(z₁, z₂) ↦ (2 z₁ z̄₂, |z₁|² - |z₂|²)`. -/
def hopfC (z : ℂ × ℂ) : ℂ × ℝ :=
  (2 * z.1 * starRingEnd ℂ z.2, Complex.normSq z.1 - Complex.normSq z.2)

/-- Explicit `ℝ⁴ → ℝ³` coordinate form of the complex Hopf map. -/
def hopfR4 (x : Fin 4 → ℝ) : Fin 3 → ℝ :=
  ![2 * (x 0 * x 2 + x 1 * x 3), 2 * (x 1 * x 2 - x 0 * x 3),
    x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2]

theorem hopfR4_eq_hopfC (x : Fin 4 → ℝ) :
    let z : ℂ × ℂ := (⟨x 0, x 1⟩, ⟨x 2, x 3⟩)
    hopfR4 x 0 = (hopfC z).1.re ∧ hopfR4 x 1 = (hopfC z).1.im ∧ hopfR4 x 2 = (hopfC z).2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [hopfR4, hopfC, Complex.normSq_apply] <;> ring

/-- Exact norm-squared law: `‖hopfC z‖² = (‖z‖²)²`. -/
theorem hopfC_normSq (z : ℂ × ℂ) : normSqCR (hopfC z) = (normSqC2 z) ^ 2 := by
  simp only [normSqCR, normSqC2, hopfC, map_mul, Complex.normSq_conj]
  rw [show Complex.normSq (2 : ℂ) = 4 by norm_num [Complex.normSq_ofNat]]; ring

theorem hopfC_maps_S3_to_S2 {z : ℂ × ℂ} (hz : z ∈ S3C) : hopfC z ∈ S2C := by
  change normSqCR (hopfC z) = 1; rw [hopfC_normSq, hz, one_pow]

/-- Surjectivity of `hopfC : S³ → S²`. -/
theorem hopfC_surj_S2 {p : ℂ × ℝ} (hp : p ∈ S2C) : ∃ z ∈ S3C, hopfC z = p := by
  rcases p with ⟨w, t⟩; change Complex.normSq w + t ^ 2 = 1 at hp
  by_cases ht : t = -1
  · subst ht
    have hw : w = 0 := Complex.normSq_eq_zero.mp (by linarith [Complex.normSq_nonneg w])
    exact ⟨(0, 1), by simp [S3C, normSqC2], by simp [hopfC, hw]⟩
  · rcases hopf_surj_arith (Complex.normSq_nonneg w) hp ht with ⟨hr, hsum, hdiff⟩
    set r : ℝ := Real.sqrt ((1 + t) / 2)
    refine ⟨((r : ℂ), ((2 * r)⁻¹ : ℝ) * starRingEnd ℂ w), ?_, ?_⟩
    · change Complex.normSq (r : ℂ) + Complex.normSq (((2 * r)⁻¹ : ℝ) * starRingEnd ℂ w) = 1
      simp only [map_mul, Complex.normSq_ofReal, Complex.normSq_conj, ← sq]; exact hsum
    · apply Prod.ext
      · simp only [hopfC, map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
        have hcoef : (2 : ℂ) * (r : ℂ) * (((2 * r)⁻¹ : ℝ) : ℂ) = 1 := by
          exact_mod_cast (show 2 * r * (2 * r)⁻¹ = (1 : ℝ) by exact mul_inv_cancel₀ (by positivity))
        calc 2 * (r : ℂ) * (((2 * r)⁻¹ : ℝ) * w) = (2 * (r : ℂ) * ((2 * r)⁻¹ : ℝ)) * w := by ring
          _ = w := by rw [hcoef, one_mul]
      · simp only [hopfC, map_mul, Complex.normSq_ofReal, Complex.normSq_conj, ← sq]; exact hdiff

/-- Diagonal `U(1) ≅ S¹` phase action `rotC θ (z₁, z₂) = (e^{iθ} z₁, e^{iθ} z₂)`. -/
def rotC (θ : ℝ) (z : ℂ × ℂ) : ℂ × ℂ :=
  (Complex.exp (θ * Complex.I) * z.1, Complex.exp (θ * Complex.I) * z.2)

private lemma normSq_exp_mul_I (θ : ℝ) : Complex.normSq (Complex.exp (θ * Complex.I)) = 1 := by
  rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]

theorem rotC_mem_S3C (θ : ℝ) {z : ℂ × ℂ} (hz : z ∈ S3C) : rotC θ z ∈ S3C := by
  change Complex.normSq _ + Complex.normSq _ = 1
  simp only [rotC, map_mul, normSq_exp_mul_I, one_mul]; exact hz

theorem hopfC_rotC (θ : ℝ) (z : ℂ × ℂ) : hopfC (rotC θ z) = hopfC z := by
  have hu : Complex.exp (θ * Complex.I) * starRingEnd ℂ (Complex.exp (θ * Complex.I)) = 1 := by
    rw [Complex.mul_conj, normSq_exp_mul_I, Complex.ofReal_one]
  apply Prod.ext
  · simp only [hopfC, rotC, map_mul]
    calc 2 * (Complex.exp (θ * Complex.I) * z.1) *
          (starRingEnd ℂ (Complex.exp (θ * Complex.I)) * starRingEnd ℂ z.2)
        = (Complex.exp (θ * Complex.I) * starRingEnd ℂ (Complex.exp (θ * Complex.I))) *
          (2 * z.1 * starRingEnd ℂ z.2) := by ring
      _ = 2 * z.1 * starRingEnd ℂ z.2 := by rw [hu, one_mul]
  · simp only [hopfC, rotC, map_mul, normSq_exp_mul_I, one_mul]

/-- Exact `S¹`-principal-bundle fiber classification of `hopfC` on `S³`. -/
theorem hopfC_eq_iff_rotC {x y : ℂ × ℂ} (hx : x ∈ S3C) (hy : y ∈ S3C) :
    hopfC x = hopfC y ↔ ∃ θ : ℝ, y = rotC θ x := by
  constructor
  · intro hxy
    have h1 := congrArg Prod.fst hxy; have h2 := congrArg Prod.snd hxy
    have hx' : Complex.normSq x.1 + Complex.normSq x.2 = 1 := hx
    have hy' : Complex.normSq y.1 + Complex.normSq y.2 = 1 := hy
    have hn1 : Complex.normSq y.1 = Complex.normSq x.1 := by dsimp [hopfC] at h2; linarith
    have hn2 : Complex.normSq y.2 = Complex.normSq x.2 := by dsimp [hopfC] at h2; linarith
    have hmul : x.1 * starRingEnd ℂ x.2 = y.1 * starRingEnd ℂ y.2 :=
      mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) (by dsimp [hopfC] at h1; linear_combination h1)
    suffices ∃ u : ℂ, Complex.normSq u = 1 ∧ y = (u * x.1, u * x.2) by
      rcases this with ⟨u, hu, rfl⟩
      have hnorm : ‖u‖ = 1 := by nlinarith [norm_nonneg u, Complex.normSq_eq_norm_sq u ▸ hu]
      have hexp : Complex.exp ((Complex.arg u : ℝ) * Complex.I) = u := by
        simpa [hnorm] using Complex.norm_mul_exp_arg_mul_I u
      exact ⟨Complex.arg u, by simp [rotC, hexp]⟩
    by_cases hx1 : x.1 = 0
    · have hx2 : x.2 ≠ 0 := fun h0 => by rw [hx1, h0, map_zero, add_zero] at hx'; norm_num at hx'
      have hy1 : y.1 = 0 := Complex.normSq_eq_zero.mp (by rw [hn1, hx1, map_zero])
      refine ⟨y.2 / x.2, by rw [map_div₀, hn2, div_self (mt Complex.normSq_eq_zero.mp hx2)],
        Prod.ext (by rw [hy1, hx1, mul_zero]) (by dsimp only; field_simp [hx2])⟩
    · set u : ℂ := y.1 / x.1
      have hu : Complex.normSq u = 1 := by
        rw [map_div₀, hn1, div_self (mt Complex.normSq_eq_zero.mp hx1)]
      have hy1 : y.1 = u * x.1 := by dsimp [u]; field_simp [hx1]
      have hcu : starRingEnd ℂ u * u = 1 := by
        rw [mul_comm, Complex.mul_conj, hu, Complex.ofReal_one]
      have hconj : starRingEnd ℂ x.2 = u * starRingEnd ℂ y.2 :=
        mul_left_cancel₀ hx1 (by rw [hmul, hy1]; ring)
      have hy2 : y.2 = u * x.2 := by
        have h := congrArg (starRingEnd ℂ) (show starRingEnd ℂ y.2 = starRingEnd ℂ u * starRingEnd ℂ x.2 by
          calc starRingEnd ℂ y.2 = (starRingEnd ℂ u * u) * starRingEnd ℂ y.2 := by rw [hcu, one_mul]
            _ = starRingEnd ℂ u * (u * starRingEnd ℂ y.2) := by ring
            _ = starRingEnd ℂ u * starRingEnd ℂ x.2 := by rw [← hconj])
        simpa [map_mul] using h
      exact ⟨u, hu, Prod.ext hy1 hy2⟩
  · rintro ⟨θ, rfl⟩; exact (hopfC_rotC θ x).symm

end ComplexHopf

/-! ### 2. Quaternionic Hopf Fibration (`S³ → S⁷ → S⁴`) -/

section QuaternionicHopf

abbrev QuatR := Quaternion ℝ
def normSqH2 (q : QuatR × QuatR) : ℝ := Quaternion.normSq q.1 + Quaternion.normSq q.2
def normSqHR (p : QuatR × ℝ) : ℝ := Quaternion.normSq p.1 + p.2 ^ 2
def S7H : Set (QuatR × QuatR) := { q | normSqH2 q = 1 }
def S4H : Set (QuatR × ℝ) := { p | normSqHR p = 1 }

/-- Quaternionic Hopf map `(q₁, q₂) ↦ (2 q₁ q̄₂, ‖q₁‖² - ‖q₂‖²)`. -/
def hopfH (q : QuatR × QuatR) : QuatR × ℝ :=
  (2 * q.1 * star q.2, Quaternion.normSq q.1 - Quaternion.normSq q.2)

private lemma quat_mul_star (q : QuatR) : q * star q = (Quaternion.normSq q) • (1 : QuatR) := by
  ext <;> simp [Quaternion.normSq_def', Quaternion.re_one, Quaternion.imI_one,
    Quaternion.imJ_one, Quaternion.imK_one] <;> ring

private lemma quat_star_mul (q : QuatR) : star q * q = (Quaternion.normSq q) • (1 : QuatR) := by
  ext <;> simp [Quaternion.normSq_def', Quaternion.re_one, Quaternion.imI_one,
    Quaternion.imJ_one, Quaternion.imK_one] <;> ring

private lemma quat_normSq_nonneg (q : QuatR) : 0 ≤ Quaternion.normSq q := by
  rw [Quaternion.normSq_def']; positivity

private lemma quat_normSq_smul (c : ℝ) (q : QuatR) :
    Quaternion.normSq (c • q) = c ^ 2 * Quaternion.normSq q := by
  simp [Quaternion.normSq_def']; ring

private lemma quat_two_eq_smul : (2 : QuatR) = (2 : ℝ) • (1 : QuatR) := by
  rw [← one_add_one_eq_two, ← two_smul ℝ (1 : QuatR)]

private lemma quat_normSq_two : Quaternion.normSq (2 : QuatR) = 4 := by
  rw [quat_two_eq_smul, quat_normSq_smul, map_one]; norm_num

/-- Exact norm-squared law: `‖hopfH q‖² = (‖q‖²)²`. -/
theorem hopfH_normSq (q : QuatR × QuatR) : normSqHR (hopfH q) = (normSqH2 q) ^ 2 := by
  simp only [normSqHR, normSqH2, hopfH, map_mul, Quaternion.normSq_star, quat_normSq_two]; ring

theorem hopfH_maps_S7_to_S4 {q : QuatR × QuatR} (hq : q ∈ S7H) : hopfH q ∈ S4H := by
  change normSqHR (hopfH q) = 1; rw [hopfH_normSq, hq, one_pow]

/-- Surjectivity of `hopfH : S⁷ → S⁴`. -/
theorem hopfH_surj_S4 {p : QuatR × ℝ} (hp : p ∈ S4H) : ∃ q ∈ S7H, hopfH q = p := by
  rcases p with ⟨w, t⟩; change Quaternion.normSq w + t ^ 2 = 1 at hp
  by_cases ht : t = -1
  · subst ht
    have hw : w = 0 := Quaternion.normSq_eq_zero.mp (by linarith [quat_normSq_nonneg w])
    exact ⟨(0, 1), by simp [S7H, normSqH2], by simp [hopfH, hw]⟩
  · rcases hopf_surj_arith (quat_normSq_nonneg w) hp ht with ⟨hr, hsum, hdiff⟩
    set r : ℝ := Real.sqrt ((1 + t) / 2)
    refine ⟨(r • (1 : QuatR), (2 * r)⁻¹ • star w), ?_, ?_⟩
    · change Quaternion.normSq (r • (1 : QuatR)) + Quaternion.normSq ((2 * r)⁻¹ • star w) = 1
      rw [quat_normSq_smul, quat_normSq_smul, map_one, Quaternion.normSq_star, mul_one]; exact hsum
    · apply Prod.ext
      · change (2 : QuatR) * (r • (1 : QuatR)) * star ((2 * r)⁻¹ • star w) = w
        have h2r : (2 : ℝ) * r ≠ 0 := by positivity
        rw [quat_two_eq_smul]
        ext <;> simp [Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one] <;>
          field_simp [h2r]
      · change Quaternion.normSq (r • (1 : QuatR)) - Quaternion.normSq ((2 * r)⁻¹ • star w) = t
        rw [quat_normSq_smul, quat_normSq_smul, map_one, Quaternion.normSq_star, mul_one]; exact hdiff

/-- Right `Sp(1) ≅ S³` fiber invariance of `hopfH`. -/
theorem hopfH_right_mul {u : QuatR} (hu : Quaternion.normSq u = 1) (q : QuatR × QuatR) :
    hopfH (q.1 * u, q.2 * u) = hopfH q := by
  have hus : u * star u = 1 := by rw [quat_mul_star, hu, one_smul]
  apply Prod.ext
  · simp only [hopfH, star_mul]
    calc 2 * (q.1 * u) * (star u * star q.2) = 2 * q.1 * (u * star u) * star q.2 := by simp [mul_assoc]
      _ = 2 * q.1 * star q.2 := by rw [hus, mul_one]
  · simp only [hopfH, map_mul, hu, mul_one]

/-- Exact `Sp(1) ≅ S³` right principal-bundle fiber classification of `hopfH` on `S⁷`. -/
theorem hopfH_eq_iff_right_mul {x y : QuatR × QuatR} (hx : x ∈ S7H) (hy : y ∈ S7H) :
    hopfH x = hopfH y ↔ ∃ u : QuatR, Quaternion.normSq u = 1 ∧ y = (x.1 * u, x.2 * u) := by
  constructor
  · intro hxy
    have h1 := congrArg Prod.fst hxy; have h2 := congrArg Prod.snd hxy
    have hx' : Quaternion.normSq x.1 + Quaternion.normSq x.2 = 1 := hx
    have hy' : Quaternion.normSq y.1 + Quaternion.normSq y.2 = 1 := hy
    have hn1 : Quaternion.normSq y.1 = Quaternion.normSq x.1 := by dsimp [hopfH] at h2; linarith
    have hn2 : Quaternion.normSq y.2 = Quaternion.normSq x.2 := by dsimp [hopfH] at h2; linarith
    have h2ne : (2 : QuatR) ≠ 0 := fun h => by
      have := congrArg Quaternion.normSq h; rw [quat_normSq_two, map_zero] at this; norm_num at this
    have hmul : x.1 * star x.2 = y.1 * star y.2 :=
      mul_left_cancel₀ h2ne (by simpa [hopfH, mul_assoc] using h1)
    by_cases hx1 : x.1 = 0
    · have hx2 : x.2 ≠ 0 := fun h0 => by rw [hx1, h0, map_zero, add_zero] at hx'; norm_num at hx'
      have hy1 : y.1 = 0 := Quaternion.normSq_eq_zero.mp (by rw [hn1, hx1, map_zero])
      refine ⟨x.2⁻¹ * y.2,
        by rw [map_mul, map_inv₀, hn2, inv_mul_cancel₀ (mt Quaternion.normSq_eq_zero.mp hx2)],
        Prod.ext (by rw [hy1, hx1, zero_mul])
          (by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hx2, one_mul])⟩
    · set u : QuatR := x.1⁻¹ * y.1
      have hu : Quaternion.normSq u = 1 := by
        rw [map_mul, map_inv₀, hn1, inv_mul_cancel₀ (mt Quaternion.normSq_eq_zero.mp hx1)]
      have hy1 : y.1 = x.1 * u := by dsimp [u]; rw [← mul_assoc, mul_inv_cancel₀ hx1, one_mul]
      have hsu : star u * u = 1 := by rw [quat_star_mul, hu, one_smul]
      have hconj : star x.2 = u * star y.2 :=
        mul_left_cancel₀ hx1 (by rw [hmul, hy1, mul_assoc])
      have hy2 : y.2 = x.2 * u := by
        have h := congrArg star (show star y.2 = star u * star x.2 by
          calc star y.2 = (star u * u) * star y.2 := by rw [hsu, one_mul]
            _ = star u * (u * star y.2) := by rw [mul_assoc]
            _ = star u * star x.2 := by rw [← hconj])
        simpa [star_mul] using h
      exact ⟨u, hu, Prod.ext hy1 hy2⟩
  · rintro ⟨u, hu, rfl⟩; exact (hopfH_right_mul hu x).symm

end QuaternionicHopf

/-! ### 3. Octonionic Hopf Fibration (`S⁷ → S¹⁵ → S⁸`) -/

section OctonionicHopf

def octNormSq (x : OctR) : ℝ := dotProduct x x
def normSqO2 (x : OctR × OctR) : ℝ := octNormSq x.1 + octNormSq x.2
def normSqOR (p : OctR × ℝ) : ℝ := octNormSq p.1 + p.2 ^ 2
def S7O : Set OctR := { a | octNormSq a = 1 }
def S15O : Set (OctR × OctR) := { x | normSqO2 x = 1 }
def S8O : Set (OctR × ℝ) := { p | normSqOR p = 1 }

/-- Octonionic Hopf map `(a, b) ↦ (2 (a · b̄), ‖a‖² - ‖b‖²)`. -/
def hopfO (x : OctR × OctR) : OctR × ℝ :=
  ((2 : ℝ) • octMulR x.1 (octConjR x.2), octNormSq x.1 - octNormSq x.2)

lemma octNormSq_nonneg (x : OctR) : 0 ≤ octNormSq x := by
  unfold octNormSq dotProduct; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma octNormSq_eq_zero_iff (x : OctR) : octNormSq x = 0 ↔ x = 0 := by
  constructor
  · intro h; funext i
    have hge : ∀ j ∈ (Finset.univ : Finset (Fin 8)), 0 ≤ x j * x j := fun _ _ => mul_self_nonneg _
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hge).mp h i (Finset.mem_univ i))
  · rintro rfl; simp [octNormSq]

lemma octNormSq_smul (c : ℝ) (x : OctR) : octNormSq (c • x) = c ^ 2 * octNormSq x := by
  simp [octNormSq, smul_dotProduct, dotProduct_smul]; ring
lemma octNormSq_conj (x : OctR) : octNormSq (octConjR x) = octNormSq x := dot_octConjR x x
lemma octNormSq_one : octNormSq octOne = 1 := by simp [octNormSq, octOne, dotProduct_single]
lemma octNormSq_zero : octNormSq 0 = 0 := by simp [octNormSq]

/-- First-principles octonion norm multiplicativity `‖a · b‖² = ‖a‖² · ‖b‖²` from left alternativity. -/
theorem octNormSq_mul (x y : OctR) : octNormSq (octMulR x y) = octNormSq x * octNormSq y := by
  have halt : octMulR (octConjR x) (octMulR x y) = (octNormSq x) • y := by
    ext i; have hi := congrFun (octMulR_left_alt x x y) i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, octNormSq] at hi ⊢; linarith
  change dotProduct (octMulR x y) (octMulR x y) = dotProduct x x * dotProduct y y
  rw [dot_octMulR_left, halt, dotProduct_smul, smul_eq_mul, octNormSq]

/-- Exact norm-squared law: `‖hopfO x‖² = (‖x‖²)²`. -/
theorem hopfO_normSq (x : OctR × OctR) : normSqOR (hopfO x) = (normSqO2 x) ^ 2 := by
  simp only [normSqOR, normSqO2, hopfO, octNormSq_smul, octNormSq_mul, octNormSq_conj]; ring

theorem hopfO_maps_S15_to_S8 {x : OctR × OctR} (hx : x ∈ S15O) : hopfO x ∈ S8O := by
  change normSqOR (hopfO x) = 1; rw [hopfO_normSq, hx, one_pow]

/-- Surjectivity of `hopfO : S¹⁵ → S⁸`. -/
theorem hopfO_surj_S8 {p : OctR × ℝ} (hp : p ∈ S8O) : ∃ x ∈ S15O, hopfO x = p := by
  rcases p with ⟨w, t⟩; change octNormSq w + t ^ 2 = 1 at hp
  by_cases ht : t = -1
  · subst ht
    have hw : w = 0 := (octNormSq_eq_zero_iff w).mp (by linarith [octNormSq_nonneg w])
    exact ⟨(0, octOne), by simp [S15O, normSqO2, octNormSq_zero, octNormSq_one],
      by simp [hopfO, hw, octNormSq_zero, octNormSq_one]⟩
  · rcases hopf_surj_arith (octNormSq_nonneg w) hp ht with ⟨hr, hsum, hdiff⟩
    set r : ℝ := Real.sqrt ((1 + t) / 2)
    refine ⟨(r • octOne, (2 * r)⁻¹ • octConjR w), ?_, ?_⟩
    · change octNormSq (r • octOne) + octNormSq ((2 * r)⁻¹ • octConjR w) = 1
      rw [octNormSq_smul, octNormSq_smul, octNormSq_one, octNormSq_conj, mul_one]; exact hsum
    · apply Prod.ext
      · simp only [hopfO, octConjR_smul, octConjR_conj, octMulR_smul_left, octMulR_smul_right,
          octMulR_one_left, smul_smul]
        rw [show (2 : ℝ) * ((2 * r)⁻¹ * r) = (2 * r) * (2 * r)⁻¹ by ring,
          mul_inv_cancel₀ (by positivity), one_smul]
      · simp only [hopfO, octNormSq_smul, octNormSq_one, octNormSq_conj, mul_one]; exact hdiff

/-- North-pole fiber `hopfO⁻¹(0, 1) = S⁷ × {0}`. -/
theorem hopfO_fiber_north (x : OctR × OctR) :
    (x ∈ S15O ∧ hopfO x = (0, 1)) ↔ (x.1 ∈ S7O ∧ x.2 = 0) := by
  constructor
  · rintro ⟨hx, hp⟩
    have h2 : octNormSq x.1 - octNormSq x.2 = 1 := congrArg Prod.snd hp
    have h1 : octNormSq x.1 + octNormSq x.2 = 1 := hx
    exact ⟨by change octNormSq x.1 = 1; linarith, (octNormSq_eq_zero_iff x.2).mp (by linarith)⟩
  · rintro ⟨ha, hb⟩
    refine ⟨by change octNormSq x.1 + octNormSq x.2 = 1; rw [hb, octNormSq_zero, add_zero]; exact ha,
      Prod.ext (by simp [hopfO, hb]) (by simp [hopfO, hb, octNormSq_zero]; exact ha)⟩

/-- South-pole fiber `hopfO⁻¹(0, -1) = {0} × S⁷`. -/
theorem hopfO_fiber_south (x : OctR × OctR) :
    (x ∈ S15O ∧ hopfO x = (0, -1)) ↔ (x.1 = 0 ∧ x.2 ∈ S7O) := by
  constructor
  · rintro ⟨hx, hp⟩
    have h2 : octNormSq x.1 - octNormSq x.2 = -1 := congrArg Prod.snd hp
    have h1 : octNormSq x.1 + octNormSq x.2 = 1 := hx
    exact ⟨(octNormSq_eq_zero_iff x.1).mp (by linarith), by change octNormSq x.2 = 1; linarith⟩
  · rintro ⟨ha, hb⟩
    refine ⟨by change octNormSq x.1 + octNormSq x.2 = 1; rw [ha, octNormSq_zero, zero_add]; exact hb,
      Prod.ext (by simp [hopfO, ha]) (by simp [hopfO, ha, octNormSq_zero]; exact hb)⟩

end OctonionicHopf

end

end EverythingIsALie.Lie.HopfFibrationsAndFramedBordism
