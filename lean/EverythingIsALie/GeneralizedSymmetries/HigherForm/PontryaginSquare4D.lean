/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Topology.DiracEta.VanDerBlijSpinCIndex
import EverythingIsALie.LatticeGauge.Dualities.Torus4DCohomologyAndHodge

/-!
# 4D Pontryagin Square `𝒫(B₂)` on Symmetric Integer Intersection Forms

This module formalizes the integer-lift Pontryagin square quadratic form `𝒫(B) = Bᵀ Q B` on
closed oriented 4-manifold intersection forms `(ℤʳ, Q)` (`Qᵀ = Q`), proving:

1. **Quadratic Refinement Laws:** Exact bilinearity `𝒫(B₁ + B₂) = 𝒫(B₁) + 𝒫(B₂) + 2 B₁ᵀ Q B₂`,
   parity `𝒫(-B) = 𝒫(B)`, scaling `𝒫(k • B) = k² 𝒫(B)`, and mod-`2N` quadratic refinement.
2. **Exact Spin Well-Definedness mod `2N`:** For any even symmetric intersection form `Q`
   (`∀ i, Even (Q i i)`), `𝒫(B + N • c) ≡ 𝒫(B) [ZMOD 2N]` for every `N : ℕ` and `B, c ∈ ℤʳ`,
   descending canonically to `pontryaginSquareSpin N Q : (Fin r → ZMod N) → ZMod (2 * N)`.
3. **Sharp Non-Spin Obstruction & `Spinᶜ` Correction:** For arbitrary symmetric `Q`,
   `𝒫(B + N • c) ≡ 𝒫(B) + N² 𝒫(c) [ZMOD 2N]`, which vanishes mod `2N` for all even `N` (matching
   the classical `H²(M; ℤ₂) → H⁴(M; ℤ₄)` Pontryagin square), shifts by `N (wᵀ Q c) mod 2N` for
   odd `N` and any Wu characteristic vector `w`, fails mod `2N` on non-Spin `ℂℙ²` for every odd
   `N`, and is restored to exact mod-`2N` invariance by the `Spinᶜ`-corrected quadratic form
   `𝒫_w(B) = Bᵀ Q B + N (wᵀ Q B)`.
4. **Concrete 4-Manifold Realizations:** `S² × S²` (`H`, rank 2, even), `T⁴` (`H ⊕ H ⊕ H`, rank 6,
   even, bridged directly to the cellular `H²(T⁴; ℤ₂)` Poincaré pairing `h2Pairing`), `ℂℙ²`
   (`⟨1⟩`, rank 1, non-Spin), and `K3` (`(-E₈)⊕² ⊕ H⊕³`, rank 22, even), with explicit unit-flux
   witnesses `𝒫(B) = 2` on `S² × S²`, `T⁴`, `K3` and `𝒫(B) = 1` on `ℂℙ²`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.GKKSAnomaly4D

open Matrix EverythingIsALie.Topology.VanDerBlij EverythingIsALie.LatticeGauge.WegnerDuality4D
open scoped Matrix BigOperators

/-! ### 1. Intersection Pairing, Integer-Lift Pontryagin Square, and Evenness -/

/-- Bilinear intersection pairing `B₁ᵀ Q B₂` on `ℤʳ` for an integer intersection matrix `Q`. -/
def intersectionPairing {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ) (B₁ B₂ : Fin r → ℤ) : ℤ :=
  B₁ ⬝ᵥ (Q *ᵥ B₂)

/-- Integer-lift Pontryagin square quadratic form `𝒫(B) = Bᵀ Q B`. -/
def pontryaginSquareLift {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ) (B : Fin r → ℤ) : ℤ :=
  intersectionPairing Q B B

/-- A symmetric intersection form `Q` is **even** (Spin) when all diagonal entries are even. -/
def IsEvenIntersectionForm {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ) : Prop :=
  ∀ i : Fin r, Even (Q i i)

lemma intersectionPairing_symm {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℤ} (hSymm : Q.IsSymm)
    (B₁ B₂ : Fin r → ℤ) :
    intersectionPairing Q B₁ B₂ = intersectionPairing Q B₂ B₁ := by
  unfold intersectionPairing
  rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hSymm.eq]

lemma intersectionPairing_add_left {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ)
    (B₁ B₂ B₃ : Fin r → ℤ) :
    intersectionPairing Q (B₁ + B₂) B₃ =
      intersectionPairing Q B₁ B₃ + intersectionPairing Q B₂ B₃ := by
  simp [intersectionPairing, add_dotProduct]

lemma intersectionPairing_add_right {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ)
    (B₁ B₂ B₃ : Fin r → ℤ) :
    intersectionPairing Q B₁ (B₂ + B₃) =
      intersectionPairing Q B₁ B₂ + intersectionPairing Q B₁ B₃ := by
  simp [intersectionPairing, Matrix.mulVec_add, dotProduct_add]

lemma intersectionPairing_smul_left {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ)
    (k : ℤ) (B₁ B₂ : Fin r → ℤ) :
    intersectionPairing Q (k • B₁) B₂ = k * intersectionPairing Q B₁ B₂ := by
  unfold intersectionPairing
  rw [smul_dotProduct, smul_eq_mul]

lemma intersectionPairing_smul_right {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ)
    (k : ℤ) (B₁ B₂ : Fin r → ℤ) :
    intersectionPairing Q B₁ (k • B₂) = k * intersectionPairing Q B₁ B₂ := by
  unfold intersectionPairing
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- For symmetric `Q`, diagonal evenness is equivalent to `2 ∣ Bᵀ Q B` for all `B ∈ ℤʳ`. -/
theorem isEvenIntersectionForm_iff_quad_even {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℤ}
    (hSymm : Q.IsSymm) :
    IsEvenIntersectionForm Q ↔ ∀ B : Fin r → ℤ, (2 : ℤ) ∣ pontryaginSquareLift Q B := by
  constructor
  · intro hEven B
    have hmod := quad_mod_two_eq_diag hSymm B
    have hdiag : (2 : ℤ) ∣ B ⬝ᵥ Matrix.diag Q := by
      unfold dotProduct Matrix.diag
      refine Finset.dvd_sum fun i _ => ?_
      obtain ⟨k, hk⟩ := hEven i
      exact ⟨B i * k, by rw [hk]; ring⟩
    change (2 : ℤ) ∣ B ⬝ᵥ (Q *ᵥ B)
    omega
  · intro hQuad i
    have hi := hQuad (Pi.single i 1)
    have hval : pontryaginSquareLift Q (Pi.single i 1) = Q i i := by
      simp [pontryaginSquareLift, intersectionPairing, dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hval] at hi
    obtain ⟨k, hk⟩ := hi
    exact ⟨k, by linarith⟩

/-- For symmetric `Q`, `IsCharacteristic Q w` is equivalent to the Wu congruence
`Q i i ≡ (Q *ᵥ w) i [ZMOD 2]` for every basis index `i`. -/
theorem isCharacteristic_iff_diag_mod_two {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℤ}
    (hSymm : Q.IsSymm) (w : Fin r → ℤ) :
    IsCharacteristic Q w ↔ ∀ i : Fin r, Q i i ≡ (Q *ᵥ w) i [ZMOD 2] := by
  constructor
  · intro hChar i
    have hi := hChar (Pi.single i 1)
    have h1 : Pi.single i (1 : ℤ) ⬝ᵥ (Q *ᵥ Pi.single i 1) = Q i i := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have h2 : Pi.single i (1 : ℤ) ⬝ᵥ (Q *ᵥ w) = (Q *ᵥ w) i := by
      simp [dotProduct, Pi.single_apply]
    rw [h1, h2] at hi
    exact hi
  · intro hWu x
    rw [quad_mod_two_eq_diag hSymm x]
    have hdiff : (2 : ℤ) ∣ (x ⬝ᵥ Matrix.diag Q - x ⬝ᵥ (Q *ᵥ w)) := by
      rw [← dotProduct_sub]
      unfold dotProduct
      refine Finset.dvd_sum fun i _ => ?_
      have hmi : (2 : ℤ) ∣ (Q i i - (Q *ᵥ w) i) := by
        have := hWu i
        exact Int.modEq_iff_dvd.mp this.symm
      obtain ⟨k, hk⟩ := hmi
      exact ⟨x i * k, by simp [Matrix.diag, hk]; ring⟩
    omega

/-! ### 2. Quadratic Refinement and Bilinearity Laws -/

@[simp]
lemma pontryaginSquareLift_zero {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ) :
    pontryaginSquareLift Q 0 = 0 := by
  simp [pontryaginSquareLift, intersectionPairing]

lemma pontryaginSquareLift_neg {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ) (B : Fin r → ℤ) :
    pontryaginSquareLift Q (-B) = pontryaginSquareLift Q B := by
  simp [pontryaginSquareLift, intersectionPairing, Matrix.mulVec_neg]

lemma pontryaginSquareLift_smul {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ)
    (k : ℤ) (B : Fin r → ℤ) :
    pontryaginSquareLift Q (k • B) = k ^ 2 * pontryaginSquareLift Q B := by
  unfold pontryaginSquareLift
  rw [intersectionPairing_smul_left, intersectionPairing_smul_right]; ring

/-- Exact quadratic refinement identity `𝒫(B₁ + B₂) = 𝒫(B₁) + 𝒫(B₂) + 2 B₁ᵀ Q B₂`. -/
theorem pontryaginSquareLift_add {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℤ} (hSymm : Q.IsSymm)
    (B₁ B₂ : Fin r → ℤ) :
    pontryaginSquareLift Q (B₁ + B₂) =
      pontryaginSquareLift Q B₁ + pontryaginSquareLift Q B₂ +
        2 * intersectionPairing Q B₁ B₂ := by
  unfold pontryaginSquareLift
  rw [intersectionPairing_add_left, intersectionPairing_add_right, intersectionPairing_add_right,
    intersectionPairing_symm hSymm B₂ B₁]
  ring

/-- Mod-`2N` quadratic refinement law for the integer-lift Pontryagin square. -/
theorem pontryaginSquareLift_add_mod_2N {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℤ} (hSymm : Q.IsSymm)
    (N : ℤ) (B₁ B₂ : Fin r → ℤ) :
    pontryaginSquareLift Q (B₁ + B₂) ≡
      pontryaginSquareLift Q B₁ + pontryaginSquareLift Q B₂ +
        2 * intersectionPairing Q B₁ B₂ [ZMOD (2 * N)] := by
  rw [pontryaginSquareLift_add hSymm B₁ B₂]

/-- Exact shift formula under `B ↦ B + N • c`. -/
lemma pontryaginSquareLift_shift {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℤ} (hSymm : Q.IsSymm)
    (N : ℤ) (B c : Fin r → ℤ) :
    pontryaginSquareLift Q (B + N • c) =
      pontryaginSquareLift Q B + 2 * N * intersectionPairing Q B c +
        N ^ 2 * pontryaginSquareLift Q c := by
  rw [pontryaginSquareLift_add hSymm, pontryaginSquareLift_smul, intersectionPairing_smul_right]
  ring

/-! ### 3. Exact Spin Well-Definedness mod `2N` and Canonical `ℤ_N → ℤ_{2N}` Descent -/

/-- **Exact Spin Well-Definedness mod `2N`:** For any even symmetric intersection form `Q`,
shifting `B ↦ B + N • c` preserves `𝒫(B)` modulo `2N`. -/
theorem pontryaginSquare_mod_2N_well_defined {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℤ}
    (hSymm : Q.IsSymm) (hEven : IsEvenIntersectionForm Q) (N : ℤ) (B c : Fin r → ℤ) :
    pontryaginSquareLift Q (B + N • c) ≡ pontryaginSquareLift Q B [ZMOD (2 * N)] := by
  rw [Int.modEq_iff_dvd]
  obtain ⟨m, hm⟩ := (isEvenIntersectionForm_iff_quad_even hSymm).mp hEven c
  refine ⟨-(intersectionPairing Q B c + N * m), ?_⟩
  rw [pontryaginSquareLift_shift hSymm N B c, hm]
  ring

/-- On any symmetric intersection form (Spin or non-Spin), `𝒫(B)` is always well-defined mod `N`. -/
theorem pontryaginSquare_mod_N_well_defined {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℤ}
    (hSymm : Q.IsSymm) (N : ℤ) (B c : Fin r → ℤ) :
    pontryaginSquareLift Q (B + N • c) ≡ pontryaginSquareLift Q B [ZMOD N] := by
  rw [Int.modEq_iff_dvd]
  refine ⟨-(2 * intersectionPairing Q B c + N * pontryaginSquareLift Q c), ?_⟩
  rw [pontryaginSquareLift_shift hSymm N B c]
  ring

/-- For even `N`, `𝒫(B)` is well-defined mod `2N` on every symmetric intersection form (even
non-Spin), recovering the classical Pontryagin square `H²(M; ℤ_{2k}) → H⁴(M; ℤ_{4k})`. -/
theorem pontryaginSquare_mod_2N_even_N {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℤ}
    (hSymm : Q.IsSymm) {N : ℤ} (hNeven : Even N) (B c : Fin r → ℤ) :
    pontryaginSquareLift Q (B + N • c) ≡ pontryaginSquareLift Q B [ZMOD (2 * N)] := by
  rw [Int.modEq_iff_dvd]
  obtain ⟨k, hk⟩ := hNeven
  refine ⟨-(intersectionPairing Q B c + k * pontryaginSquareLift Q c), ?_⟩
  rw [pontryaginSquareLift_shift hSymm N B c, hk]
  ring

/-- Canonical `ZMod (2 * N)`-valued Pontryagin square on `H²(M⁴; ℤ_N) ≅ (Fin r → ZMod N)`,
evaluated via canonical integer lifts `ZMod.val`. -/
def pontryaginSquareSpin (N : ℕ) {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ)
    (b : Fin r → ZMod N) : ZMod (2 * N) :=
  (pontryaginSquareLift Q (fun i => ((b i).val : ℤ)) : ZMod (2 * N))

/-- On any even symmetric intersection form, `pontryaginSquareSpin N Q` agrees with
`(pontryaginSquareLift Q B : ZMod (2 * N))` for every integer lift `B` of `b`. -/
theorem pontryaginSquareSpin_of_lift {N r : ℕ} [NeZero N] {Q : Matrix (Fin r) (Fin r) ℤ}
    (hSymm : Q.IsSymm) (hEven : IsEvenIntersectionForm Q) (B : Fin r → ℤ) :
    pontryaginSquareSpin N Q (fun i => (B i : ZMod N)) =
      (pontryaginSquareLift Q B : ZMod (2 * N)) := by
  unfold pontryaginSquareSpin
  have hlift : ∀ i : Fin r, ∃ k : ℤ, ((B i : ZMod N).val : ℤ) = B i + (N : ℤ) * k := by
    intro i
    have hmod : (((B i : ZMod N).val : ℤ) : ZMod N) = (B i : ZMod N) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hdvd : (N : ℤ) ∣ (((B i : ZMod N).val : ℤ) - B i) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hmod, sub_self]
    obtain ⟨k, hk⟩ := hdvd
    exact ⟨k, by linarith⟩
  choose c hc using hlift
  have hvec : (fun i => ((B i : ZMod N).val : ℤ)) = B + (N : ℤ) • c := by
    ext i; simp [hc i]
  rw [hvec]
  have hmod2N : pontryaginSquareLift Q (B + (N : ℤ) • c) ≡
      pontryaginSquareLift Q B [ZMOD ((2 * N : ℕ) : ℤ)] := by
    simpa [Nat.cast_mul] using pontryaginSquare_mod_2N_well_defined hSymm hEven (N : ℤ) B c
  exact (ZMod.intCast_eq_intCast_iff _ _ (2 * N)).mpr hmod2N

/-! ### 4. Sharp Non-Spin Obstruction and `Spinᶜ` Correction -/

/-- General non-Spin shift law mod `2N`:
`𝒫(B + N • c) ≡ 𝒫(B) + N² 𝒫(c) [ZMOD 2N]`. -/
theorem pontryaginSquare_nonSpin_shift {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℤ} (hSymm : Q.IsSymm)
    (N : ℤ) (B c : Fin r → ℤ) :
    pontryaginSquareLift Q (B + N • c) ≡
      pontryaginSquareLift Q B + N ^ 2 * pontryaginSquareLift Q c [ZMOD (2 * N)] := by
  rw [Int.modEq_iff_dvd]
  refine ⟨-(intersectionPairing Q B c), ?_⟩
  rw [pontryaginSquareLift_shift hSymm N B c]
  ring

/-- Non-Spin shift expressed in terms of a Wu characteristic vector `w`:
`𝒫(B + N • c) ≡ 𝒫(B) + N² (wᵀ Q c) [ZMOD 2N]`. -/
theorem pontryaginSquare_nonSpin_shift_wu {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℤ}
    (hSymm : Q.IsSymm) {w : Fin r → ℤ} (hChar : IsCharacteristic Q w)
    (N : ℤ) (B c : Fin r → ℤ) :
    pontryaginSquareLift Q (B + N • c) ≡
      pontryaginSquareLift Q B + N ^ 2 * intersectionPairing Q w c [ZMOD (2 * N)] := by
  rw [Int.modEq_iff_dvd]
  have hcw : (2 : ℤ) ∣ (pontryaginSquareLift Q c - intersectionPairing Q w c) := by
    have h1 := hChar c
    have h2 : intersectionPairing Q w c = c ⬝ᵥ (Q *ᵥ w) := intersectionPairing_symm hSymm w c
    change (2 : ℤ) ∣ (c ⬝ᵥ (Q *ᵥ c) - intersectionPairing Q w c)
    rw [h2]; omega
  obtain ⟨m, hm⟩ := hcw
  refine ⟨-(intersectionPairing Q B c + N * m), ?_⟩
  rw [pontryaginSquareLift_shift hSymm N B c]
  have hsub : pontryaginSquareLift Q c = intersectionPairing Q w c + 2 * m := by linarith
  rw [hsub]; ring

/-- For odd `N`, the non-Spin shift mod `2N` simplifies to `N (wᵀ Q c)`. -/
theorem pontryaginSquare_nonSpin_shift_odd_N {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℤ}
    (hSymm : Q.IsSymm) {w : Fin r → ℤ} (hChar : IsCharacteristic Q w)
    {N : ℤ} (hNodd : Odd N) (B c : Fin r → ℤ) :
    pontryaginSquareLift Q (B + N • c) ≡
      pontryaginSquareLift Q B + N * intersectionPairing Q w c [ZMOD (2 * N)] := by
  have h1 := pontryaginSquare_nonSpin_shift_wu hSymm hChar N B c
  have h2 : N ^ 2 * intersectionPairing Q w c ≡ N * intersectionPairing Q w c [ZMOD (2 * N)] := by
    rw [Int.modEq_iff_dvd]
    obtain ⟨k, hk⟩ := hNodd
    refine ⟨-(k * intersectionPairing Q w c), ?_⟩
    rw [hk]; ring
  exact h1.trans (Int.ModEq.add_left _ h2)

/-- `Spinᶜ`-corrected Pontryagin square `𝒫_w(B) = Bᵀ Q B + N (wᵀ Q B)` for a characteristic
(Wu) vector `w`. -/
def pontryaginSquareSpinC {r : ℕ} (Q : Matrix (Fin r) (Fin r) ℤ) (w : Fin r → ℤ)
    (N : ℤ) (B : Fin r → ℤ) : ℤ :=
  pontryaginSquareLift Q B + N * intersectionPairing Q w B

/-- **Exact `Spinᶜ` Well-Definedness mod `2N`:** For any symmetric `Q`, any Wu characteristic
vector `w`, and any `N : ℤ` (odd or even), `𝒫_w(B + N • c) ≡ 𝒫_w(B) [ZMOD 2N]`. -/
theorem pontryaginSquareSpinC_mod_2N_well_defined {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℤ}
    (hSymm : Q.IsSymm) {w : Fin r → ℤ} (hChar : IsCharacteristic Q w)
    (N : ℤ) (B c : Fin r → ℤ) :
    pontryaginSquareSpinC Q w N (B + N • c) ≡ pontryaginSquareSpinC Q w N B [ZMOD (2 * N)] := by
  rw [Int.modEq_iff_dvd]
  have hsum_even : (2 : ℤ) ∣ (pontryaginSquareLift Q c + intersectionPairing Q w c) := by
    have h1 := hChar c
    have h2 : intersectionPairing Q w c = c ⬝ᵥ (Q *ᵥ w) := intersectionPairing_symm hSymm w c
    change (2 : ℤ) ∣ (c ⬝ᵥ (Q *ᵥ c) + intersectionPairing Q w c)
    rw [h2]; omega
  obtain ⟨m, hm⟩ := hsum_even
  refine ⟨-(intersectionPairing Q B c + N * m), ?_⟩
  unfold pontryaginSquareSpinC
  rw [pontryaginSquareLift_shift hSymm N B c, intersectionPairing_add_right,
    intersectionPairing_smul_right]
  have hsub : pontryaginSquareLift Q c = 2 * m - intersectionPairing Q w c := by linarith
  rw [hsub]; ring

/-! ### 5. Concrete 4-Manifold Intersection Lattices (`S² × S²`, `T⁴`, `ℂℙ²`, `K3`) -/

/-- Unit flux `B = (1, 1)` on `S² × S²` (`H = ![![0, 1], ![1, 0]]`), achieving `𝒫(B) = 2`. -/
def s2xs2UnitFlux : Fin 2 → ℤ := ![1, 1]

theorem s2xs2Form_isEven : IsEvenIntersectionForm s2xs2Form :=
  (isEvenIntersectionForm_iff_quad_even s2xs2Form_isSymm).mpr s2xs2Form_even

theorem s2xs2_pontryagin_unit : pontryaginSquareLift s2xs2Form s2xs2UnitFlux = 2 := by
  decide

/-- Unit flux `B = (1)` on `ℂℙ²` (`Q = ![![1]]`), achieving `𝒫(B) = 1`. -/
def cp2UnitFlux : Fin 1 → ℤ := ![1]

theorem cp2Form_not_isEven : ¬ IsEvenIntersectionForm cp2Form := by
  intro h
  have h0 := h 0
  obtain ⟨k, hk⟩ := h0
  simp [cp2Form] at hk
  omega

theorem cp2_pontryagin_unit : pontryaginSquareLift cp2Form cp2UnitFlux = 1 := by
  decide

/-- Explicit `ℂℙ²` non-Spin obstruction: for every odd `N`, shifting `B = ![1]` by `N • ![1]`
changes `𝒫(B)` by `2N + N²`, which is NOT divisible by `2N` (while `𝒫_w` IS invariant mod `2N`). -/
theorem cp2_nonSpin_obstruction_odd_N {N : ℤ} (hNodd : Odd N) :
    pontryaginSquareLift cp2Form (cp2UnitFlux + N • cp2UnitFlux) = (1 + N) ^ 2 ∧
    ¬ (pontryaginSquareLift cp2Form (cp2UnitFlux + N • cp2UnitFlux) ≡
        pontryaginSquareLift cp2Form cp2UnitFlux [ZMOD (2 * N)]) ∧
    (pontryaginSquareSpinC cp2Form ![1] N (cp2UnitFlux + N • cp2UnitFlux) ≡
        pontryaginSquareSpinC cp2Form ![1] N cp2UnitFlux [ZMOD (2 * N)]) := by
  have hval : pontryaginSquareLift cp2Form (cp2UnitFlux + N • cp2UnitFlux) = (1 + N) ^ 2 := by
    simp [pontryaginSquareLift, intersectionPairing, cp2Form, cp2UnitFlux, dotProduct, Matrix.mulVec]
    ring
  refine ⟨hval, ?_, pontryaginSquareSpinC_mod_2N_well_defined cp2Form_isSymm cp2Form_char N _ _⟩
  intro hmod
  rw [hval, cp2_pontryagin_unit, Int.modEq_iff_dvd] at hmod
  obtain ⟨q, hq⟩ := hmod
  obtain ⟨k, hk⟩ := hNodd
  have hNne : N ≠ 0 := by omega
  have hcancel : N * (N + 2 + 2 * q) = 0 := by linarith
  have hzero : N + 2 + 2 * q = 0 := (mul_eq_zero.mp hcancel).resolve_left hNne
  omega

/-- Hyperbolic `H ⊕ H ⊕ H` intersection form of the 4-torus `T⁴` (rank 6, even, unimodular). -/
def t4Form : Matrix (Fin 6) (Fin 6) ℤ :=
  latticeBlockSum (latticeBlockSum s2xs2Form s2xs2Form) s2xs2Form

theorem t4Form_isSymm : t4Form.IsSymm :=
  latticeBlockSum_isSymm (latticeBlockSum_isSymm s2xs2Form_isSymm s2xs2Form_isSymm) s2xs2Form_isSymm

theorem t4Form_det : t4Form.det = -1 := by
  unfold t4Form
  rw [latticeBlockSum_det, latticeBlockSum_det, s2xs2Form_det]
  norm_num

theorem t4Form_isUnit_det : IsUnit t4Form.det := by
  rw [t4Form_det]; exact isUnit_one.neg

theorem t4Form_even (x : Fin 6 → ℤ) : (2 : ℤ) ∣ x ⬝ᵥ (t4Form *ᵥ x) :=
  latticeBlockSum_even (latticeBlockSum_even s2xs2Form_even s2xs2Form_even) s2xs2Form_even x

theorem t4Form_isEven : IsEvenIntersectionForm t4Form :=
  (isEvenIntersectionForm_iff_quad_even t4Form_isSymm).mpr t4Form_even

theorem t4Form_signature : latticeSignature t4Form = 0 := by
  unfold t4Form
  rw [latticeSignature_blockSum (latticeBlockSum_isSymm s2xs2Form_isSymm s2xs2Form_isSymm)
      s2xs2Form_isSymm,
    latticeSignature_blockSum s2xs2Form_isSymm s2xs2Form_isSymm, s2xs2Form_signature]
  norm_num

/-- Minimal 2-form flux `B = (1, 1, 0, 0, 0, 0)` on `T⁴` (`01`- and `23`-planes), achieving `𝒫(B) = 2`. -/
def t4UnitFlux : Fin 6 → ℤ := ![1, 1, 0, 0, 0, 0]

theorem t4_pontryagin_unit : pontryaginSquareLift t4Form t4UnitFlux = 2 := by
  decide

/-- Explicit ordering of the 6 coordinate 2-planes `Dir 2` of `T⁴` into three hyperbolic pairs:
`({0,1}, {2,3})`, `({0,2}, {1,3})`, `({0,3}, {1,2})`. -/
def dir2OfFin6 : Fin 6 → Dir 2
  | ⟨0, _⟩ => ⟨{0, 1}, by decide⟩
  | ⟨1, _⟩ => ⟨{2, 3}, by decide⟩
  | ⟨2, _⟩ => ⟨{0, 2}, by decide⟩
  | ⟨3, _⟩ => ⟨{1, 3}, by decide⟩
  | ⟨4, _⟩ => ⟨{0, 3}, by decide⟩
  | ⟨5, _⟩ => ⟨{1, 2}, by decide⟩

/-- Inverse map `Dir 2 → Fin 6` matching `dir2OfFin6`. -/
def fin6OfDir2 (I : Dir 2) : Fin 6 :=
  if I.1 = {0, 1} then 0
  else if I.1 = {2, 3} then 1
  else if I.1 = {0, 2} then 2
  else if I.1 = {1, 3} then 3
  else if I.1 = {0, 3} then 4
  else 5

/-- Explicit bijection `Fin 6 ≃ Dir 2` identifying the basis of `t4Form` with the 6 canonical
2-torus cohomology classes `canonH2` of `T⁴`. -/
def dir2Fin6Equiv : Fin 6 ≃ Dir 2 where
  toFun := dir2OfFin6
  invFun := fin6OfDir2
  left_inv := by decide
  right_inv := by
    rintro ⟨I, hI⟩
    apply Subtype.ext
    revert I hI
    decide

/-- **Exact `T⁴` Cellular Cohomology Bridge:** On every periodic 4-torus `T⁴(L₀, L₁, L₂, L₃)`,
the mod-2 reduction of `t4Form = H ⊕ H ⊕ H` equals the cellular Poincaré intersection pairing
`h2Pairing` on the 6 canonical `H²(T⁴; ℤ₂)` basis classes `canonH2`. -/
theorem t4Form_bridge_h2Pairing (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (i j : Fin 6) :
    ((t4Form i j : ℤ) : ZMod 2) =
      h2Pairing L (canonH2 L (dir2Fin6Equiv i)) (canonH2 L (dir2Fin6Equiv j)) := by
  rw [h2Pairing_canonH2]
  revert i j
  decide

/-- Unit flux on `K3 = (-E₈)⊕² ⊕ H⊕³`, supported with `(1, 1)` on the first hyperbolic `H` block
(indices 16 and 17), achieving `𝒫(B) = 2`. -/
def k3UnitFlux : Fin 22 → ℤ := fun i => if i.1 = 16 ∨ i.1 = 17 then 1 else 0

theorem k3Form_isEven : IsEvenIntersectionForm k3Form :=
  (isEvenIntersectionForm_iff_quad_even k3Form_isSymm).mpr k3Form_even

theorem k3_pontryagin_unit : pontryaginSquareLift k3Form k3UnitFlux = 2 := by
  decide

/-! ### 6. Master Summary Theorem -/

/-- **Master Summary Theorem for the 4D Pontryagin Square:** Packages quadratic refinement,
Spin mod-`2N` well-definedness, non-Spin Wu/`Spinᶜ` shift and `ℂℙ²` obstruction, and concrete
`S² × S²`, `T⁴` (bridged to cellular `H²(T⁴; ℤ₂)`), `ℂℙ²`, and `K3` intersection realizations. -/
theorem pontryagin_square_4d_master :
    (∀ {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℤ}, Q.IsSymm → IsEvenIntersectionForm Q →
      ∀ (N : ℤ) (B c : Fin r → ℤ),
        pontryaginSquareLift Q (B + N • c) ≡ pontryaginSquareLift Q B [ZMOD (2 * N)]) ∧
    (∀ {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℤ} {w : Fin r → ℤ},
      Q.IsSymm → IsCharacteristic Q w → ∀ (N : ℤ) (B c : Fin r → ℤ),
        pontryaginSquareSpinC Q w N (B + N • c) ≡
          pontryaginSquareSpinC Q w N B [ZMOD (2 * N)]) ∧
    (∀ {N : ℤ}, Odd N →
      ¬ (pontryaginSquareLift cp2Form (cp2UnitFlux + N • cp2UnitFlux) ≡
          pontryaginSquareLift cp2Form cp2UnitFlux [ZMOD (2 * N)])) ∧
    (IsEvenIntersectionForm s2xs2Form ∧ pontryaginSquareLift s2xs2Form s2xs2UnitFlux = 2) ∧
    (IsEvenIntersectionForm t4Form ∧ pontryaginSquareLift t4Form t4UnitFlux = 2 ∧
      ∀ (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] (i j : Fin 6),
        ((t4Form i j : ℤ) : ZMod 2) =
          h2Pairing L (canonH2 L (dir2Fin6Equiv i)) (canonH2 L (dir2Fin6Equiv j))) ∧
    (¬ IsEvenIntersectionForm cp2Form ∧ pontryaginSquareLift cp2Form cp2UnitFlux = 1) ∧
    (IsEvenIntersectionForm k3Form ∧ pontryaginSquareLift k3Form k3UnitFlux = 2) :=
  ⟨fun hS hE => pontryaginSquare_mod_2N_well_defined hS hE,
   fun hS hC => pontryaginSquareSpinC_mod_2N_well_defined hS hC,
   fun hOdd => (cp2_nonSpin_obstruction_odd_N hOdd).2.1,
   ⟨s2xs2Form_isEven, s2xs2_pontryagin_unit⟩,
   ⟨t4Form_isEven, t4_pontryagin_unit, fun L _ i j => t4Form_bridge_h2Pairing L i j⟩,
   ⟨cp2Form_not_isEven, cp2_pontryagin_unit⟩,
   ⟨k3Form_isEven, k3_pontryagin_unit⟩⟩

end EverythingIsALie.GeneralizedSymmetries.GKKSAnomaly4D
