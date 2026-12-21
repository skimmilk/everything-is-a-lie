/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wigner.Representations

/-!
# Wigner's Classification Stage Two: Algebraic Model of Induced Poincaré Representations

An algebraic model of the induced Poincaré representations on finitely supported momentum states
(`MassShell m →₀ SpinRep n` and `LightConePos →₀ ℂ`) equipped with the **counting inner product**
`⟨ψ, φ⟩ = ∑_p ⟨ψ(p), φ(p)⟩` (distinct from Wigner's analytic Hilbert space `L²(orbit, d³p/2E)`).

1. **Minkowski Inner Product Invariance & Non-Abelian `PoincareCover`:** `sl2Act` preserves
   `minkDot`, and `PoincareCover = SL(2, ℂ) ⋉ ℝ^{1,3}` is non-Abelian.
2. **Massive Mass Shell, Canonical Hermitian Boost Section & `SU(2)` Wigner Rotation Cocycle:**
   Explicit `SL(2, ℂ)` boost `L(p) = (2 m (p₀ + m))^{-1/2} (pauliMat p + m I₂)` sending
   `(m, 0, 0, 0) ↦ p`, and the `SU(2)` Wigner rotation `W(A, p) = L(A p)⁻¹ A L(p)`.
3. **Massive Spin-`j` (`n = 2j`) Induced Action on Finitely Supported Momentum States:**
   Exact `PoincareCover` group homomorphism on `MassShell m → SpinRep n` and on
   `MassShell m →₀ SpinRep n`, preserving the counting Hermitian inner product,
   with momentum eigenstates and global `(-1)^n` boson–fermion parity.
4. **Massless Forward Light Cone, `ISO(2)` Phase Cocycle & Helicity-`(k/2)` Induced Action:**
   Explicit boost section `masslessBoost` sending `(1, 0, 0, 1) ↦ p`, `U(1)` phase cocycle
   `wignerPhase`, and `PoincareCover` representation `wignerMasslessRep k` on `LightConePos →₀ ℂ`
   preserving the counting inner product with global `(-1)^k` parity.
-/

namespace EverythingIsALie.Spacetime.Wigner
open Complex Matrix
open scoped Matrix
noncomputable section

/-! ### Section 1: Minkowski Inner Product Invariance & Non-Abelian `PoincareCover` -/

lemma minkDot_comm (p q : Momentum) : minkDot p q = minkDot q p := by unfold minkDot; ring
lemma minkDot_add_left (p q r : Momentum) : minkDot (p + q) r = minkDot p r + minkDot q r := by
  unfold minkDot; simp only [Pi.add_apply]; ring
lemma minkDot_add_right (p q r : Momentum) : minkDot p (q + r) = minkDot p q + minkDot p r := by
  unfold minkDot; simp only [Pi.add_apply]; ring
lemma minkDot_zero_left (p : Momentum) : minkDot 0 p = 0 := by unfold minkDot; simp

/-- The spinor Lorentz action `SL(2, ℂ)` preserves the Minkowski inner product `minkDot`. -/
theorem sl2Act_preserves_minkDot (A : SL2C) (p q : Momentum) : minkDot (sl2Act A p) (sl2Act A q) = minkDot p q := by
  have hpol (u v : Momentum) : minkNormSq (u + v) = minkNormSq u + 2 * minkDot u v + minkNormSq v := by
    unfold minkNormSq minkDot; simp only [Pi.add_apply]; ring
  have h1 := sl2Act_preserves_minkNormSq A (p + q)
  rw [sl2Act_add, hpol, hpol, sl2Act_preserves_minkNormSq, sl2Act_preserves_minkNormSq] at h1; linarith

theorem minkDot_sl2Act_left (A : SL2C) (a p : Momentum) : minkDot (sl2Act A a) p = minkDot a (sl2Act A⁻¹ p) := by
  have h := sl2Act_preserves_minkDot A⁻¹ (sl2Act A a) p; rw [← sl2Act_mul, inv_mul_cancel, sl2Act_one] at h; exact h.symm

/-- The double-cover Poincaré group `PoincareCover` is non-Abelian. -/
theorem poincareCover_nonAbelian : ∃ g₁ g₂ : PoincareCover, g₁ * g₂ ≠ g₂ * g₁ := by
  let S : SL2C := ⟨!![(0 : ℂ), 1; -1, 0], by rw [Matrix.det_fin_two]; norm_num⟩
  let e₃ : Momentum := ![0, 0, 0, 1]
  refine ⟨poincareRot S, poincareTrans e₃, fun h => ?_⟩
  have ht := congr_arg PoincareCover.trans h
  change (0 : Momentum) + sl2Act S e₃ = e₃ + sl2Act 1 0 at ht; rw [zero_add, sl2Act_zero, add_zero] at ht
  have h00 := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) (congr_arg pauliMat ht)
  rw [pauliMat_sl2Act] at h00
  have heval : (S.1 * pauliMat e₃ * S.1ᴴ) 0 0 = -1 := by simp [S, pauliMat, e₃, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
  have hrhs : pauliMat e₃ 0 0 = 1 := by simp [pauliMat, e₃]
  rw [heval, hrhs] at h00; norm_num at h00

private lemma exp_I_mul_star (r : ℝ) : star (Complex.exp (I * (r : ℂ))) * Complex.exp (I * (r : ℂ)) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj]; simp [← Complex.exp_add]
private lemma exp_poincare_mul (g₁ g₂ : PoincareCover) (p : Momentum) :
    Complex.exp (I * (minkDot (g₁ * g₂).trans p : ℂ)) =
      Complex.exp (I * (minkDot g₁.trans p : ℂ)) * Complex.exp (I * (minkDot g₂.trans (sl2Act g₁.rot⁻¹ p) : ℂ)) := by
  rw [← Complex.exp_add]; congr 1
  change I * (minkDot (g₁.trans + sl2Act g₁.rot g₂.trans) p : ℂ) = _
  rw [minkDot_add_left, minkDot_sl2Act_left]; push_cast; ring
private lemma sl2_neg_one_comm (A : SL2C) : (-1 : SL2C) * A = A * (-1 : SL2C) :=
  Subtype.ext (by change (-1 : Matrix (Fin 2) (Fin 2) ℂ) * A.1 = A.1 * (-1); simp)
private lemma sl2_neg_one_inv : (-1 : SL2C)⁻¹ = -1 :=
  inv_eq_of_mul_eq_one_left (Subtype.ext (by change (-1 : Matrix (Fin 2) (Fin 2) ℂ) * (-1) = 1; simp))

private lemma not_finiteDimensional_finsupp {ι V : Type*} [AddCommGroup V] [Module ℂ V]
    (pt : ℕ → ι) (hpt : Function.Injective pt) {v : V} (hv : v ≠ 0) : ¬ FiniteDimensional ℂ (ι →₀ V) := by
  intro hfin; let e : ℕ → (ι →₀ V) := fun k => Finsupp.single (pt k) v
  have hli : LinearIndependent ℂ e := linearIndependent_iff'.mpr fun s c hc i hi => by
    have hev := congr_arg (fun f : ι →₀ V => f (pt i)) hc
    simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.zero_apply, e] at hev
    rw [Finset.sum_eq_single i (fun j _ hji => by rw [Finsupp.single_eq_of_ne (fun h => hji (hpt h.symm)), smul_zero])
      (fun h => absurd hi h), Finsupp.single_eq_same] at hev
    exact (smul_eq_zero.mp hev).resolve_right hv
  set N : ℕ := Module.finrank ℂ (ι →₀ V) + 1
  have hle := (hli.comp (fun i : Fin N => i.1) Fin.val_injective).fintype_card_le_finrank
  rw [Fintype.card_fin] at hle; omega

private lemma finsupp_inner_map {α β : Type*} [Zero β] (act inv : α → α)
    (hinv_l : ∀ x, inv (act x) = x) (hinv_r : ∀ x, act (inv x) = x)
    (B : β → β → ℂ) (hB0 : ∀ y, B 0 y = 0) (T : (α →₀ β) → (α →₀ β))
    (hT0 : ∀ ψ p, ψ (inv p) = 0 → T ψ p = 0)
    (hTB : ∀ ψ φ p, B (T ψ p) (T φ p) = B (ψ (inv p)) (φ (inv p))) (ψ φ : α →₀ β) :
    ((T ψ).sum fun p c => B c (T φ p)) = ψ.sum fun p c => B c (φ p) := by
  classical
  have hact_inj : Function.Injective act := fun _ _ h => by simpa [hinv_l] using congr_arg inv h
  have hsub : (T ψ).support ⊆ ψ.support.image act := fun p hp =>
    Finset.mem_image.mpr ⟨inv p, Finsupp.mem_support_iff.mpr fun h0 => (Finsupp.mem_support_iff.mp hp) (hT0 ψ p h0), hinv_r p⟩
  rw [Finsupp.sum, Finset.sum_subset hsub (fun p _ hp => by rw [Finsupp.notMem_support_iff.mp hp, hB0]),
    Finset.sum_image (fun _ _ _ _ h => hact_inj h), Finsupp.sum]
  exact Finset.sum_congr rfl fun p _ => by rw [hTB, hinv_l]

/-! ### Section 2: Massive Forward Mass Shell, Canonical Boost Section & Wigner Rotation Cocycle -/

/-- The forward mass shell `H_m⁺ = { p ∈ ℝ^{1,3} | p² = m², p₀ > 0 }` and its `SL(2, ℂ)` action. -/
abbrev MassShell (m : ℝ) := { p : Momentum // minkNormSq p = m ^ 2 ∧ 0 < p 0 }
def sl2ActMassShell {m : ℝ} (A : SL2C) (p : MassShell m) : MassShell m :=
  ⟨sl2Act A p.1, by rw [sl2Act_preserves_minkNormSq, p.2.1],
    sl2Act_preserves_future_causal A (by rw [p.2.1]; positivity) p.2.2⟩
@[simp] theorem sl2ActMassShell_one {m : ℝ} (p : MassShell m) : sl2ActMassShell 1 p = p := Subtype.ext (sl2Act_one p.1)
@[simp] theorem sl2ActMassShell_mul {m : ℝ} (A B : SL2C) (p : MassShell m) :
    sl2ActMassShell (A * B) p = sl2ActMassShell A (sl2ActMassShell B p) := Subtype.ext (sl2Act_mul A B p.1)
@[simp] theorem sl2ActMassShell_neg_one {m : ℝ} (p : MassShell m) : sl2ActMassShell (-1) p = p := Subtype.ext (sl2Act_neg_one p.1)
instance {m : ℝ} : MulAction SL2C (MassShell m) where
  smul := sl2ActMassShell; one_smul := sl2ActMassShell_one; mul_smul := sl2ActMassShell_mul
theorem sl2ActMassShell_bijective {m : ℝ} (A : SL2C) : Function.Bijective (sl2ActMassShell (m := m) A) :=
  ⟨fun _ _ h => by simpa [← sl2ActMassShell_mul] using congr_arg (sl2ActMassShell A⁻¹) h,
   fun p => ⟨sl2ActMassShell A⁻¹ p, by rw [← sl2ActMassShell_mul, mul_inv_cancel, sl2ActMassShell_one]⟩⟩

/-- Canonical rest-frame point `(m, 0, 0, 0)` and spatial parametrization `q ∈ ℝ³ ↦ (√(m² + ‖q‖²), q)`. -/
def restPoint {m : ℝ} (hm : 0 < m) : MassShell m :=
  ⟨massiveRep m, by simp [minkNormSq_eq, massiveRep], by simpa [massiveRep] using hm⟩
def massShellOfSpatial {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) : MassShell m :=
  ⟨![Real.sqrt (m ^ 2 + q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2), q 0, q 1, q 2], by
    rw [minkNormSq_eq]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [Real.sq_sqrt (by positivity)]; ring, Real.sqrt_pos.mpr (by positivity)⟩
theorem massShellOfSpatial_injective {m : ℝ} (hm : 0 < m) : Function.Injective (massShellOfSpatial hm) := fun _ _ h => by
  have hv := congr_arg Subtype.val h; ext i; fin_cases i
  · simpa [massShellOfSpatial] using congr_fun hv 1
  · simpa [massShellOfSpatial] using congr_fun hv 2
  · simpa [massShellOfSpatial] using congr_fun hv 3

private lemma pauliMat_add_m_det {m : ℝ} (p : MassShell m) :
    (pauliMat p.1 + (m : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = ((2 * m * (p.1 0 + m) : ℝ) : ℂ) := by
  have hm : ((p.1 0 ^ 2 - p.1 1 ^ 2 - p.1 2 ^ 2 - p.1 3 ^ 2 : ℝ) : ℂ) = ((m ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast (by rw [← minkNormSq_eq]; exact p.2.1 : p.1 0 ^ 2 - p.1 1 ^ 2 - p.1 2 ^ 2 - p.1 3 ^ 2 = m ^ 2)
  rw [Matrix.det_fin_two]; simp [pauliMat]; push_cast at hm ⊢; linear_combination hm + (p.1 2 : ℂ) ^ 2 * Complex.I_sq

private lemma pauliMat_add_m_sq {m : ℝ} (p : MassShell m) :
    (pauliMat p.1 + (m : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      (pauliMat p.1 + (m : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = ((2 * (p.1 0 + m) : ℝ) : ℂ) • pauliMat p.1 := by
  have hm : ((p.1 0 ^ 2 - p.1 1 ^ 2 - p.1 2 ^ 2 - p.1 3 ^ 2 : ℝ) : ℂ) = ((m ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast (by rw [← minkNormSq_eq]; exact p.2.1 : p.1 0 ^ 2 - p.1 1 ^ 2 - p.1 2 ^ 2 - p.1 3 ^ 2 = m ^ 2)
  push_cast at hm; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, pauliMat]
  · linear_combination -hm - (p.1 2 : ℂ) ^ 2 * Complex.I_sq
  · ring
  · ring
  · linear_combination -hm - (p.1 2 : ℂ) ^ 2 * Complex.I_sq

/-- Canonical positive-definite Hermitian boost `L(p) = (2 m (p₀ + m))^{-1/2} (pauliMat p + m I₂) ∈ SL(2, ℂ)`. -/
def massiveBoost {m : ℝ} (hm : 0 < m) (p : MassShell m) : SL2C :=
  ⟨((Real.sqrt (2 * m * (p.1 0 + m)) : ℂ)⁻¹) • (pauliMat p.1 + (m : ℂ) • 1), by
    have hpos : 0 < 2 * m * (p.1 0 + m) := mul_pos (by positivity) (add_pos p.2.2 hm)
    have hsq : (Real.sqrt (2 * m * (p.1 0 + m)) : ℂ) ^ 2 = ((2 * m * (p.1 0 + m) : ℝ) : ℂ) := by exact_mod_cast Real.sq_sqrt hpos.le
    rw [Matrix.det_smul, Fintype.card_fin, pauliMat_add_m_det, inv_pow, hsq, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hpos.ne')]⟩

theorem massiveBoost_hermitian {m : ℝ} (hm : 0 < m) (p : MassShell m) : (massiveBoost hm p).1ᴴ = (massiveBoost hm p).1 := by
  change (((Real.sqrt (2 * m * (p.1 0 + m)) : ℂ)⁻¹) • (pauliMat p.1 + (m : ℂ) • 1))ᴴ = _
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, pauliMat_isHermitian,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one]; simp [massiveBoost, smul_add]

theorem sl2Act_massiveBoost {m : ℝ} (hm : 0 < m) (p : MassShell m) : sl2Act (massiveBoost hm p) (massiveRep m) = p.1 := by
  apply pauliMat_injective; rw [pauliMat_sl2Act, massiveBoost_hermitian]
  have hrep : pauliMat (massiveRep m) = (m : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, massiveRep]
  rw [hrep, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  change (m : ℂ) • ((((Real.sqrt (2 * m * (p.1 0 + m)) : ℂ)⁻¹) • (pauliMat p.1 + (m : ℂ) • 1)) *
    (((Real.sqrt (2 * m * (p.1 0 + m)) : ℂ)⁻¹) • (pauliMat p.1 + (m : ℂ) • 1))) = pauliMat p.1
  rw [Matrix.smul_mul, Matrix.mul_smul, pauliMat_add_m_sq, smul_smul, smul_smul, smul_smul]
  have hpos : 0 < 2 * m * (p.1 0 + m) := mul_pos (by positivity) (add_pos p.2.2 hm)
  have hsq : (Real.sqrt (2 * m * (p.1 0 + m)) : ℂ) ^ 2 = ((2 * m * (p.1 0 + m) : ℝ) : ℂ) := by exact_mod_cast Real.sq_sqrt hpos.le
  have hs_ne : (Real.sqrt (2 * m * (p.1 0 + m)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
  have hcoeff : (m : ℂ) * (Real.sqrt (2 * m * (p.1 0 + m)) : ℂ)⁻¹ *
      (Real.sqrt (2 * m * (p.1 0 + m)) : ℂ)⁻¹ * ((2 * (p.1 0 + m) : ℝ) : ℂ) = 1 := by
    field_simp [hs_ne]; rw [hsq]; push_cast; ring
  rw [hcoeff, one_smul]

theorem massiveBoost_restPoint {m : ℝ} (hm : 0 < m) : massiveBoost hm (restPoint hm) = 1 := by
  apply Subtype.ext
  change ((Real.sqrt (2 * m * (m + m)) : ℂ)⁻¹) • (pauliMat (massiveRep m) + (m : ℂ) • 1) = 1
  have hsqrt : Real.sqrt (2 * m * (m + m)) = 2 * m := by rw [show 2 * m * (m + m) = (2 * m) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  have hrep : pauliMat (massiveRep m) = (m : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, massiveRep]
  rw [hsqrt, hrep, ← add_smul, smul_smul, show ((m : ℂ) + (m : ℂ)) = ((2 * m : ℝ) : ℂ) by push_cast; ring,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (by linarith)), one_smul]

/-- The massive Wigner rotation cocycle `W(A, p) = L(A p)⁻¹ A L(p) ∈ SL(2, ℂ)`, valued in `SU(2)`. -/
def wignerRot {m : ℝ} (hm : 0 < m) (A : SL2C) (p : MassShell m) : SL2C :=
  (massiveBoost hm (sl2ActMassShell A p))⁻¹ * A * massiveBoost hm p
theorem wignerRot_mem_su2 {m : ℝ} (hm : 0 < m) (A : SL2C) (p : MassShell m) : wignerRot hm A p ∈ SU2Subgroup := by
  rw [← stabilizer_massive_eq_SU2 hm.ne']; unfold wignerRot
  rw [sl2Act_mul, sl2Act_mul, sl2Act_massiveBoost, show sl2Act A p.1 = (sl2ActMassShell A p).1 from rfl,
    ← sl2Act_massiveBoost hm (sl2ActMassShell A p), ← sl2Act_mul, inv_mul_cancel, sl2Act_one]
def wignerRotSU2 {m : ℝ} (hm : 0 < m) (A : SL2C) (p : MassShell m) : SU2 := ⟨wignerRot hm A p, wignerRot_mem_su2 hm A p⟩
theorem wignerRot_one {m : ℝ} (hm : 0 < m) (p : MassShell m) : wignerRot hm 1 p = 1 := by simp [wignerRot]
theorem wignerRot_mul {m : ℝ} (hm : 0 < m) (A B : SL2C) (p : MassShell m) :
    wignerRot hm (A * B) p = wignerRot hm A (sl2ActMassShell B p) * wignerRot hm B p := by
  unfold wignerRot; rw [sl2ActMassShell_mul]; group
theorem wignerRotSU2_one {m : ℝ} (hm : 0 < m) (p : MassShell m) : wignerRotSU2 hm 1 p = 1 := Subtype.ext (wignerRot_one hm p)
theorem wignerRotSU2_mul {m : ℝ} (hm : 0 < m) (A B : SL2C) (p : MassShell m) :
    wignerRotSU2 hm (A * B) p = wignerRotSU2 hm A (sl2ActMassShell B p) * wignerRotSU2 hm B p := Subtype.ext (wignerRot_mul hm A B p)
theorem wignerRot_at_rest_su2 {m : ℝ} (hm : 0 < m) {R : SL2C} (hR : R ∈ SU2Subgroup) : wignerRot hm R (restPoint hm) = R := by
  have hfix : sl2ActMassShell R (restPoint hm) = restPoint hm := Subtype.ext ((stabilizer_massive_eq_SU2 hm.ne' R).mpr hR)
  simp [wignerRot, hfix, massiveBoost_restPoint]
theorem wignerRot_neg_one {m : ℝ} (hm : 0 < m) (p : MassShell m) : wignerRot hm (-1) p = -1 := by
  unfold wignerRot; rw [sl2ActMassShell_neg_one, mul_assoc, sl2_neg_one_comm, ← mul_assoc, inv_mul_cancel, one_mul]
theorem wignerRotSU2_neg_one {m : ℝ} (hm : 0 < m) (p : MassShell m) : wignerRotSU2 hm (-1) p = su2NegOne :=
  Subtype.ext (wignerRot_neg_one hm p)

/-! ### Section 3: Infinite-Dimensional Massive Spin-`j` (`n = 2j`) Induced Representation -/

/-- Spin-`j` (`n = 2j`) wavefunctions on `MassShell m`, and finitely supported momentum states
equipped with the counting inner product. -/
abbrev MassiveWaveFn (m : ℝ) (n : ℕ) := MassShell m → SpinRep n
abbrev MassiveFinsupp (m : ℝ) (n : ℕ) := MassShell m →₀ SpinRep n

/-- Induced massive Poincaré action on spin-`j` wavefunctions. -/
def wignerMassiveOp {m : ℝ} (hm : 0 < m) (n : ℕ) (g : PoincareCover) (ψ : MassiveWaveFn m n) (p : MassShell m) : SpinRep n :=
  Complex.exp (I * (minkDot g.trans p.1 : ℂ)) •
    su2SpinRep n (wignerRotSU2 hm g.rot (sl2ActMassShell g.rot⁻¹ p)) (ψ (sl2ActMassShell g.rot⁻¹ p))

private lemma wignerMassiveOp_one {m : ℝ} (hm : 0 < m) (n : ℕ) (ψ : MassiveWaveFn m n) : wignerMassiveOp hm n 1 ψ = ψ := by
  ext p k; simp [wignerMassiveOp, show (1 : PoincareCover).trans = 0 from rfl,
    show (1 : PoincareCover).rot = 1 from rfl, minkDot_zero_left, wignerRotSU2_one]

private lemma wignerMassiveOp_mul {m : ℝ} (hm : 0 < m) (n : ℕ) (g₁ g₂ : PoincareCover) (ψ : MassiveWaveFn m n) :
    wignerMassiveOp hm n (g₁ * g₂) ψ = wignerMassiveOp hm n g₁ (wignerMassiveOp hm n g₂ ψ) := by
  funext p; set q : MassShell m := sl2ActMassShell g₁.rot⁻¹ p; set r : MassShell m := sl2ActMassShell g₂.rot⁻¹ q
  have hr : sl2ActMassShell (g₁ * g₂).rot⁻¹ p = r := by
    change sl2ActMassShell (g₁.rot * g₂.rot)⁻¹ p = sl2ActMassShell g₂.rot⁻¹ (sl2ActMassShell g₁.rot⁻¹ p)
    rw [_root_.mul_inv_rev, sl2ActMassShell_mul]
  have hq : sl2ActMassShell g₂.rot r = q := by simp only [r, ← sl2ActMassShell_mul, mul_inv_cancel, sl2ActMassShell_one]
  have hrot : wignerRotSU2 hm (g₁ * g₂).rot r = wignerRotSU2 hm g₁.rot q * wignerRotSU2 hm g₂.rot r := by
    change wignerRotSU2 hm (g₁.rot * g₂.rot) r = _; rw [wignerRotSU2_mul, hq]
  unfold wignerMassiveOp; rw [hr, exp_poincare_mul g₁ g₂ p.1, hrot, map_mul, Module.End.mul_apply, map_smul, smul_smul]; rfl

/-- **Massive Spin-`j` Induced Poincaré Representation** on `MassiveWaveFn m n`. -/
def wignerMassiveRep {m : ℝ} (hm : 0 < m) (n : ℕ) : PoincareCover →* (MassiveWaveFn m n →ₗ[ℂ] MassiveWaveFn m n) where
  toFun g := ⟨⟨wignerMassiveOp hm n g, fun _ _ => funext fun _ => by simp [wignerMassiveOp, map_add, smul_add]⟩,
    fun c _ => funext fun _ => by simp [wignerMassiveOp, map_smul, smul_comm c]⟩
  map_one' := LinearMap.ext (wignerMassiveOp_one hm n)
  map_mul' g₁ g₂ := LinearMap.ext (wignerMassiveOp_mul hm n g₁ g₂)

lemma spinInner_zero_left (n : ℕ) (d : SpinRep n) : spinInner n 0 d = 0 := by simp [spinInner]
lemma spinInner_conj (n : ℕ) (c d : SpinRep n) : star (spinInner n c d) = spinInner n d c := by
  simp only [spinInner, star_sum, star_mul', star_star, star_natCast]; exact Finset.sum_congr rfl fun _ _ => by ring
private lemma spinInner_smul_both (n : ℕ) (z : ℂ) (c d : SpinRep n) :
    spinInner n (z • c) (z • d) = (star z * z) * spinInner n c d := by
  simp only [spinInner, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

/-- Pointwise unitarity of `wignerMassiveOp` with respect to `spinInner`. -/
theorem wignerMassiveOp_spinInner {m : ℝ} (hm : 0 < m) (n : ℕ) (g : PoincareCover) (ψ φ : MassiveWaveFn m n) (p : MassShell m) :
    spinInner n (wignerMassiveOp hm n g ψ p) (wignerMassiveOp hm n g φ p) =
      spinInner n (ψ (sl2ActMassShell g.rot⁻¹ p)) (φ (sl2ActMassShell g.rot⁻¹ p)) := by
  unfold wignerMassiveOp; rw [spinInner_smul_both, exp_I_mul_star, one_mul, spinInner_su2_invariant]

/-- Induced massive Poincaré representation on finitely-supported wavefunctions `MassiveFinsupp m n`. -/
def wignerMassiveFinsuppOp {m : ℝ} (hm : 0 < m) (n : ℕ) (g : PoincareCover) (ψ : MassiveFinsupp m n) : MassiveFinsupp m n := by
  classical
  exact Finsupp.onFinset (ψ.support.image (sl2ActMassShell g.rot)) (wignerMassiveOp hm n g ψ)
    (fun p hp => Finset.mem_image.mpr ⟨sl2ActMassShell g.rot⁻¹ p,
      Finsupp.mem_support_iff.mpr fun h0 => hp (by simp [wignerMassiveOp, h0]),
      by rw [← sl2ActMassShell_mul, mul_inv_cancel, sl2ActMassShell_one]⟩)

def wignerMassiveFinsuppRep {m : ℝ} (hm : 0 < m) (n : ℕ) : PoincareCover →* (MassiveFinsupp m n →ₗ[ℂ] MassiveFinsupp m n) where
  toFun g := ⟨⟨wignerMassiveFinsuppOp hm n g,
    fun ψ φ => Finsupp.ext fun p => congr_fun ((wignerMassiveRep hm n g).map_add ψ φ) p⟩,
    fun c ψ => Finsupp.ext fun p => congr_fun ((wignerMassiveRep hm n g).map_smul c ψ) p⟩
  map_one' := LinearMap.ext fun ψ => Finsupp.ext fun p => congr_fun (wignerMassiveOp_one hm n ψ) p
  map_mul' g₁ g₂ := LinearMap.ext fun ψ => Finsupp.ext fun p => congr_fun (wignerMassiveOp_mul hm n g₁ g₂ ψ) p

/-- Counting positive-definite Hermitian inner product `∑_p ⟨ψ(p), φ(p)⟩` on `MassiveFinsupp m n`
and its invariance under `wignerMassiveFinsuppRep`. -/
def massiveFinsuppInner {m : ℝ} (n : ℕ) (ψ φ : MassiveFinsupp m n) : ℂ := ψ.sum fun p c => spinInner n c (φ p)

theorem massiveFinsuppInner_pos {m : ℝ} {n : ℕ} {ψ : MassiveFinsupp m n} (hψ : ψ ≠ 0) : 0 < (massiveFinsuppInner n ψ ψ).re := by
  rw [massiveFinsuppInner, Finsupp.sum, Complex.re_sum]; obtain ⟨p₀, hp₀⟩ := Finsupp.support_nonempty_iff.mpr hψ
  exact Finset.sum_pos' (fun _ hp => (spinInner_pos (Finsupp.mem_support_iff.mp hp)).le) ⟨p₀, hp₀, spinInner_pos (Finsupp.mem_support_iff.mp hp₀)⟩

theorem massiveFinsuppInner_conj {m : ℝ} (n : ℕ) (ψ φ : MassiveFinsupp m n) :
    star (massiveFinsuppInner n ψ φ) = massiveFinsuppInner n φ ψ := by
  classical
  have h1 : massiveFinsuppInner n ψ φ = ∑ p ∈ ψ.support ∪ φ.support, spinInner n (ψ p) (φ p) := by
    rw [massiveFinsuppInner, Finsupp.sum]
    exact Finset.sum_subset Finset.subset_union_left fun p _ hp => by rw [Finsupp.notMem_support_iff.mp hp, spinInner_zero_left]
  have h2 : massiveFinsuppInner n φ ψ = ∑ p ∈ ψ.support ∪ φ.support, spinInner n (φ p) (ψ p) := by
    rw [massiveFinsuppInner, Finsupp.sum]
    exact Finset.sum_subset Finset.subset_union_right fun p _ hp => by rw [Finsupp.notMem_support_iff.mp hp, spinInner_zero_left]
  rw [h1, h2, star_sum]; exact Finset.sum_congr rfl fun p _ => spinInner_conj n (ψ p) (φ p)

theorem wignerMassiveFinsupp_inner {m : ℝ} (hm : 0 < m) (n : ℕ) (g : PoincareCover) (ψ φ : MassiveFinsupp m n) :
    massiveFinsuppInner n (wignerMassiveFinsuppRep hm n g ψ) (wignerMassiveFinsuppRep hm n g φ) = massiveFinsuppInner n ψ φ :=
  finsupp_inner_map (sl2ActMassShell g.rot) (sl2ActMassShell g.rot⁻¹)
    (fun _ => by rw [← sl2ActMassShell_mul, inv_mul_cancel, sl2ActMassShell_one])
    (fun _ => by rw [← sl2ActMassShell_mul, mul_inv_cancel, sl2ActMassShell_one])
    (spinInner n) (spinInner_zero_left n) (wignerMassiveFinsuppRep hm n g)
    (fun ψ p h0 => by change wignerMassiveOp hm n g ψ p = 0; simp [wignerMassiveOp, h0])
    (fun ψ φ p => wignerMassiveOp_spinInner hm n g ψ φ p) ψ φ

/-- Exact translation momentum eigenstates, global `(-1)^n` parity, and infinite-dimensionality. -/
theorem wignerMassiveFinsupp_trans {m : ℝ} (hm : 0 < m) (n : ℕ) (a : Momentum) (p : MassShell m) (v : SpinRep n) :
    wignerMassiveFinsuppRep hm n (poincareTrans a) (Finsupp.single p v) =
      Complex.exp (I * (minkDot a p.1 : ℂ)) • Finsupp.single p v := by
  refine Finsupp.ext fun q => ?_; change wignerMassiveOp hm n (poincareTrans a) (Finsupp.single p v) q = _
  simp only [wignerMassiveOp, poincareTrans, inv_one, sl2ActMassShell_one, wignerRotSU2_one, map_one, Module.End.one_apply, Finsupp.smul_apply]
  by_cases h : p = q
  · subst h; simp
  · rw [Finsupp.single_eq_of_ne (Ne.symm h)]; simp

theorem wignerMassiveRep_neg_one {m : ℝ} (hm : 0 < m) (n : ℕ) :
    wignerMassiveRep hm n (poincareRot (-1)) = ((-1 : ℂ) ^ n) • LinearMap.id := by
  refine LinearMap.ext fun ψ => funext fun p => ?_; change wignerMassiveOp hm n (poincareRot (-1)) ψ p = ((-1 : ℂ) ^ n) • ψ p
  simp only [wignerMassiveOp, poincareRot, minkDot_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    one_smul, sl2_neg_one_inv, sl2ActMassShell_neg_one, wignerRotSU2_neg_one, su2SpinRep_neg_one, LinearMap.smul_apply, LinearMap.id_apply]

theorem wignerMassiveFinsupp_neg_one {m : ℝ} (hm : 0 < m) (n : ℕ) :
    wignerMassiveFinsuppRep hm n (poincareRot (-1)) = ((-1 : ℂ) ^ n) • LinearMap.id :=
  LinearMap.ext fun ψ => Finsupp.ext fun p =>
    congr_fun (congr_arg (fun f => f (ψ : MassiveWaveFn m n)) (wignerMassiveRep_neg_one hm n)) p

theorem not_finiteDimensional_massiveFinsupp {m : ℝ} (hm : 0 < m) (n : ℕ) : ¬ FiniteDimensional ℂ (MassiveFinsupp m n) :=
  not_finiteDimensional_finsupp (fun k : ℕ => massShellOfSpatial hm ![(k : ℝ), 0, 0])
    (fun _ _ h => by have hq := congr_fun (massShellOfSpatial_injective hm h) 0; simpa using hq)
    (v := Pi.single (0 : Fin (n + 1)) (1 : ℂ)) (fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congr_fun h (0 : Fin (n + 1))))

/-! ### Section 4: Massless Forward Light Cone, `ISO(2)` Phase Cocycle & Helicity-`(k/2)` Rep -/

/-- The forward light cone `C₀⁺ = { p ∈ ℝ^{1,3} | p² = 0, p₀ > 0 }` and its `SL(2, ℂ)` action. -/
abbrev LightConePos := { p : Momentum // minkNormSq p = 0 ∧ 0 < p 0 }
def sl2ActLightCone (A : SL2C) (p : LightConePos) : LightConePos :=
  ⟨sl2Act A p.1, by rw [sl2Act_preserves_minkNormSq, p.2.1], sl2Act_preserves_future_causal A (by rw [p.2.1]) p.2.2⟩
@[simp] theorem sl2ActLightCone_one (p : LightConePos) : sl2ActLightCone 1 p = p := Subtype.ext (sl2Act_one p.1)
@[simp] theorem sl2ActLightCone_mul (A B : SL2C) (p : LightConePos) :
    sl2ActLightCone (A * B) p = sl2ActLightCone A (sl2ActLightCone B p) := Subtype.ext (sl2Act_mul A B p.1)
@[simp] theorem sl2ActLightCone_neg_one (p : LightConePos) : sl2ActLightCone (-1) p = p := Subtype.ext (sl2Act_neg_one p.1)
instance : MulAction SL2C LightConePos where
  smul := sl2ActLightCone; one_smul := sl2ActLightCone_one; mul_smul := sl2ActLightCone_mul

/-- Standard massless reference momentum `(1, 0, 0, 1)` and explicit boost section `masslessBoost`. -/
def masslessBase : LightConePos := ⟨masslessRep, by simp [minkNormSq_eq, masslessRep], by simp [masslessRep]⟩
def masslessBoost (p : LightConePos) : SL2C :=
  if h : 0 < p.1 0 + p.1 3 then
    let α : ℝ := Real.sqrt ((p.1 0 + p.1 3) / 2)
    ⟨!![(α : ℂ), 0; ((p.1 1 : ℂ) + (p.1 2 : ℂ) * I) / (2 * (α : ℂ)), (α : ℂ)⁻¹], by
      have hα : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne'
      rw [Matrix.det_fin_two]; simp [mul_inv_cancel₀ hα]⟩
  else
    let β : ℝ := Real.sqrt (p.1 0)
    ⟨!![(0 : ℂ), (β : ℂ)⁻¹; -(β : ℂ), 0], by
      have hβ : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr p.2.2).ne'
      rw [Matrix.det_fin_two]; simp [inv_mul_cancel₀ hβ]⟩

theorem sl2Act_masslessBoost (p : LightConePos) : sl2Act (masslessBoost p) masslessRep = p.1 := by
  apply pauliMat_injective; rw [pauliMat_sl2Act]
  have hrep : pauliMat masslessRep = !![(2 : ℂ), 0; 0, 0] := by ext i j; fin_cases i <;> fin_cases j <;> simp [pauliMat, masslessRep]; norm_num
  rw [hrep]; by_cases ha : 0 < p.1 0 + p.1 3
  · set α : ℝ := Real.sqrt ((p.1 0 + p.1 3) / 2)
    have hM : (masslessBoost p).1 = !![(α : ℂ), 0; ((p.1 1 : ℂ) + (p.1 2 : ℂ) * I) / (2 * (α : ℂ)), (α : ℂ)⁻¹] := by simp [masslessBoost, ha, α]
    rw [hM]; have hα_ne : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne'
    have hα2 : 2 * (α : ℂ) ^ 2 = ((p.1 0 + p.1 3 : ℝ) : ℂ) := by
      exact_mod_cast (by rw [Real.sq_sqrt (by linarith : 0 ≤ (p.1 0 + p.1 3) / 2)]; ring : 2 * α ^ 2 = p.1 0 + p.1 3)
    have hnorm : ((p.1 1 ^ 2 + p.1 2 ^ 2 : ℝ) : ℂ) = ((p.1 0 + p.1 3 : ℝ) : ℂ) * ((p.1 0 - p.1 3 : ℝ) : ℂ) := by
      exact_mod_cast (by have := p.2.1; rw [minkNormSq_eq] at this; linarith : p.1 1 ^ 2 + p.1 2 ^ 2 = (p.1 0 + p.1 3) * (p.1 0 - p.1 3))
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, pauliMat, map_ofNat]
    · calc (α : ℂ) * 2 * (α : ℂ) = 2 * (α : ℂ) ^ 2 := by ring
        _ = (p.1 0 : ℂ) + (p.1 3 : ℂ) := by rw [hα2]; push_cast; ring
    · field_simp [hα_ne]; ring
    · field_simp [hα_ne]
    · have hprod : ((p.1 1 : ℂ) + (p.1 2 : ℂ) * I) * ((p.1 1 : ℂ) + -((p.1 2 : ℂ) * I)) = ((p.1 1 ^ 2 + p.1 2 ^ 2 : ℝ) : ℂ) := by
        push_cast; linear_combination -(p.1 2 : ℂ) ^ 2 * Complex.I_sq
      calc ((p.1 1 : ℂ) + (p.1 2 : ℂ) * I) / (2 * (α : ℂ)) * 2 * (((p.1 1 : ℂ) + -((p.1 2 : ℂ) * I)) / (2 * (α : ℂ)))
          = (((p.1 1 : ℂ) + (p.1 2 : ℂ) * I) * ((p.1 1 : ℂ) + -((p.1 2 : ℂ) * I))) / (2 * (α : ℂ) ^ 2) := by field_simp [hα_ne]
        _ = (p.1 0 : ℂ) - (p.1 3 : ℂ) := by rw [hprod, hnorm, hα2, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr ha.ne')]; push_cast; ring
  · set β : ℝ := Real.sqrt (p.1 0)
    have hM : (masslessBoost p).1 = !![(0 : ℂ), (β : ℂ)⁻¹; -(β : ℂ), 0] := by simp [masslessBoost, ha, β]
    rw [hM]; have h3 : p.1 3 = -p.1 0 := by
      have : p.1 3 ^ 2 ≤ p.1 0 ^ 2 := by have := p.2.1; rw [minkNormSq_eq] at this; nlinarith [sq_nonneg (p.1 1), sq_nonneg (p.1 2)]
      nlinarith [sq_nonneg (p.1 0 + p.1 3), p.2.2]
    have h12 : p.1 1 = 0 ∧ p.1 2 = 0 := by
      have := p.2.1; rw [minkNormSq_eq, h3] at this
      exact ⟨by nlinarith [sq_nonneg (p.1 1), sq_nonneg (p.1 2)], by nlinarith [sq_nonneg (p.1 1), sq_nonneg (p.1 2)]⟩
    have hβ2 : (β : ℂ) ^ 2 = (p.1 0 : ℂ) := by exact_mod_cast Real.sq_sqrt p.2.2.le
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, pauliMat, h3, h12.1, h12.2]
    calc (β : ℂ) * 2 * (β : ℂ) = 2 * (β : ℂ) ^ 2 := by ring
      _ = (p.1 0 : ℂ) + (p.1 0 : ℂ) := by rw [hβ2]; ring

theorem masslessBoost_base : masslessBoost masslessBase = 1 := by
  apply Subtype.ext
  have ha : (0 : ℝ) < masslessBase.1 0 + masslessBase.1 3 := by simp [masslessBase, masslessRep]
  have hM : (masslessBoost masslessBase).1 =
      !![(Real.sqrt ((masslessBase.1 0 + masslessBase.1 3) / 2) : ℂ), 0;
        ((masslessBase.1 1 : ℂ) + (masslessBase.1 2 : ℂ) * I) / (2 * (Real.sqrt ((masslessBase.1 0 + masslessBase.1 3) / 2) : ℂ)),
        (Real.sqrt ((masslessBase.1 0 + masslessBase.1 3) / 2) : ℂ)⁻¹] := by simp [masslessBoost, ha]
  rw [hM]; ext i j; fin_cases i <;> fin_cases j <;> simp [masslessBase, masslessRep]

/-- The massless Wigner cocycle `W(A, p) = L(A p)⁻¹ A L(p) ∈ ISO(2) ⊂ SL(2, ℂ)` and its `U(1)` phase. -/
def masslessWigner (A : SL2C) (p : LightConePos) : SL2C := (masslessBoost (sl2ActLightCone A p))⁻¹ * A * masslessBoost p
theorem sl2Act_masslessWigner (A : SL2C) (p : LightConePos) : sl2Act (masslessWigner A p) masslessRep = masslessRep := by
  unfold masslessWigner
  rw [sl2Act_mul, sl2Act_mul, sl2Act_masslessBoost, show sl2Act A p.1 = (sl2ActLightCone A p).1 from rfl,
    ← sl2Act_masslessBoost (sl2ActLightCone A p), ← sl2Act_mul, inv_mul_cancel, sl2Act_one]
theorem masslessWigner_mem_iso2 (A : SL2C) (p : LightConePos) : masslessWigner A p ∈ Set.range iso2ToSL2C := by
  rw [iso2ToSL2C_range]; exact sl2Act_masslessWigner A p
theorem masslessWigner_one (p : LightConePos) : masslessWigner 1 p = 1 := by simp [masslessWigner]
theorem masslessWigner_mul (A B : SL2C) (p : LightConePos) :
    masslessWigner (A * B) p = masslessWigner A (sl2ActLightCone B p) * masslessWigner B p := by
  unfold masslessWigner; rw [sl2ActLightCone_mul]; group
theorem masslessWigner_neg_one (p : LightConePos) : masslessWigner (-1) p = -1 := by
  unfold masslessWigner; rw [sl2ActLightCone_neg_one, mul_assoc, sl2_neg_one_comm, ← mul_assoc, inv_mul_cancel, one_mul]

def wignerPhase (A : SL2C) (p : LightConePos) : ℂ := (masslessWigner A p).1 0 0
private lemma masslessWigner_entry_10 (A : SL2C) (p : LightConePos) : (masslessWigner A p).1 1 0 = 0 := by
  obtain ⟨g, hg⟩ := masslessWigner_mem_iso2 A p; rw [← hg, iso2ToSL2C_val]; simp
theorem wignerPhase_norm (A : SL2C) (p : LightConePos) : ‖wignerPhase A p‖ = 1 := by
  obtain ⟨g, hg⟩ := masslessWigner_mem_iso2 A p; rw [wignerPhase, ← hg, iso2ToSL2C_val]; simp [Circle.norm_coe]
def wignerPhaseCircle (A : SL2C) (p : LightConePos) : Circle := ⟨wignerPhase A p, mem_sphere_zero_iff_norm.mpr (wignerPhase_norm A p)⟩
def masslessWignerISO2 (A : SL2C) (p : LightConePos) : ISO2 := ⟨wignerPhaseCircle A p, (masslessWigner A p).1 0 1 * wignerPhase A p⟩
theorem iso2ToSL2C_masslessWignerISO2 (A : SL2C) (p : LightConePos) : iso2ToSL2C (masslessWignerISO2 A p) = masslessWigner A p := by
  obtain ⟨g, hg⟩ := masslessWigner_mem_iso2 A p; suffices h : masslessWignerISO2 A p = g by rw [h, hg]
  have h00 : wignerPhase A p = (g.angle : ℂ) := by rw [wignerPhase, ← hg, iso2ToSL2C_val]; simp
  have h01 : (masslessWigner A p).1 0 1 = g.trans * (g.angle : ℂ)⁻¹ := by rw [← hg, iso2ToSL2C_val]; simp
  exact ISO2.ext (Subtype.ext h00) (by
    change (masslessWigner A p).1 0 1 * wignerPhase A p = g.trans
    rw [h01, h00, mul_assoc, inv_mul_cancel₀ (Circle.coe_ne_zero g.angle), mul_one])
theorem wignerPhase_one (p : LightConePos) : wignerPhase 1 p = 1 := by simp [wignerPhase, masslessWigner_one]
theorem wignerPhase_neg_one (p : LightConePos) : wignerPhase (-1) p = -1 := by simp [wignerPhase, masslessWigner_neg_one]
theorem wignerPhase_mul (A B : SL2C) (p : LightConePos) :
    wignerPhase (A * B) p = wignerPhase A (sl2ActLightCone B p) * wignerPhase B p := by
  unfold wignerPhase; rw [masslessWigner_mul]
  change ((masslessWigner A (sl2ActLightCone B p)).1 * (masslessWigner B p).1) 0 0 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two, masslessWigner_entry_10 B p, mul_zero, add_zero]
theorem wignerPhaseCircle_one (p : LightConePos) : wignerPhaseCircle 1 p = 1 := Subtype.ext (wignerPhase_one p)
theorem wignerPhaseCircle_neg_one (p : LightConePos) : wignerPhaseCircle (-1) p = -1 := Subtype.ext (wignerPhase_neg_one p)
theorem wignerPhaseCircle_mul (A B : SL2C) (p : LightConePos) :
    wignerPhaseCircle (A * B) p = wignerPhaseCircle A (sl2ActLightCone B p) * wignerPhaseCircle B p :=
  Subtype.ext (wignerPhase_mul A B p)

/-- Massless helicity wavefunctions on `LightConePos`, and finitely supported momentum states
equipped with the counting inner product. -/
abbrev MasslessWaveFn := LightConePos → ℂ
abbrev MasslessFinsupp := LightConePos →₀ ℂ

def wignerMasslessOp (k : ℤ) (g : PoincareCover) (ψ : MasslessWaveFn) (p : LightConePos) : ℂ :=
  Complex.exp (I * (minkDot g.trans p.1 : ℂ)) *
    ((wignerPhaseCircle g.rot (sl2ActLightCone g.rot⁻¹ p) ^ k : Circle) : ℂ) * ψ (sl2ActLightCone g.rot⁻¹ p)

private lemma wignerMasslessOp_one (k : ℤ) (ψ : MasslessWaveFn) : wignerMasslessOp k 1 ψ = ψ := by
  funext p; simp [wignerMasslessOp, show (1 : PoincareCover).trans = 0 from rfl,
    show (1 : PoincareCover).rot = 1 from rfl, minkDot_zero_left, wignerPhaseCircle_one]

private lemma wignerMasslessOp_mul (k : ℤ) (g₁ g₂ : PoincareCover) (ψ : MasslessWaveFn) :
    wignerMasslessOp k (g₁ * g₂) ψ = wignerMasslessOp k g₁ (wignerMasslessOp k g₂ ψ) := by
  funext p; set q : LightConePos := sl2ActLightCone g₁.rot⁻¹ p; set r : LightConePos := sl2ActLightCone g₂.rot⁻¹ q
  have hr : sl2ActLightCone (g₁ * g₂).rot⁻¹ p = r := by
    change sl2ActLightCone (g₁.rot * g₂.rot)⁻¹ p = sl2ActLightCone g₂.rot⁻¹ (sl2ActLightCone g₁.rot⁻¹ p)
    rw [_root_.mul_inv_rev, sl2ActLightCone_mul]
  have hq : sl2ActLightCone g₂.rot r = q := by simp only [r, ← sl2ActLightCone_mul, mul_inv_cancel, sl2ActLightCone_one]
  have hwig : wignerPhaseCircle (g₁ * g₂).rot r = wignerPhaseCircle g₁.rot q * wignerPhaseCircle g₂.rot r := by
    change wignerPhaseCircle (g₁.rot * g₂.rot) r = _; rw [wignerPhaseCircle_mul, hq]
  unfold wignerMasslessOp; rw [hr, exp_poincare_mul g₁ g₂ p.1, hwig, mul_zpow, Circle.coe_mul]
  dsimp only [q, r, sl2ActLightCone]; ring

def wignerMasslessFinsuppOp (k : ℤ) (g : PoincareCover) (ψ : MasslessFinsupp) : MasslessFinsupp := by
  classical
  exact Finsupp.onFinset (ψ.support.image (sl2ActLightCone g.rot)) (wignerMasslessOp k g ψ)
    (fun p hp => Finset.mem_image.mpr ⟨sl2ActLightCone g.rot⁻¹ p,
      Finsupp.mem_support_iff.mpr fun h0 => hp (by simp [wignerMasslessOp, h0]),
      by rw [← sl2ActLightCone_mul, mul_inv_cancel, sl2ActLightCone_one]⟩)

/-- **Massless Helicity-`(k/2)` Induced Poincaré Representation** on `MasslessFinsupp`. -/
def wignerMasslessRep (k : ℤ) : PoincareCover →* (MasslessFinsupp →ₗ[ℂ] MasslessFinsupp) where
  toFun g := ⟨⟨wignerMasslessFinsuppOp k g,
    fun ψ φ => Finsupp.ext fun p => (by
      change wignerMasslessOp k g (fun x => ψ x + φ x) p = wignerMasslessOp k g ψ p + wignerMasslessOp k g φ p
      unfold wignerMasslessOp; ring)⟩,
    fun c ψ => Finsupp.ext fun p => (by
      change wignerMasslessOp k g (fun x => c * ψ x) p = c * wignerMasslessOp k g ψ p; unfold wignerMasslessOp; ring)⟩
  map_one' := LinearMap.ext fun ψ => Finsupp.ext fun p => congr_fun (wignerMasslessOp_one k ψ) p
  map_mul' g₁ g₂ := LinearMap.ext fun ψ => Finsupp.ext fun p => congr_fun (wignerMasslessOp_mul k g₁ g₂ ψ) p

/-- Counting positive-definite Hermitian inner product `∑_p conj(ψ(p)) · φ(p)` on `MasslessFinsupp`,
its invariance under `wignerMasslessRep`, eigenstates, parity, and infinite-dimensionality. -/
def masslessFinsuppInner (ψ φ : MasslessFinsupp) : ℂ := ψ.sum fun p c => star c * φ p

theorem masslessFinsuppInner_pos {ψ : MasslessFinsupp} (hψ : ψ ≠ 0) : 0 < (masslessFinsuppInner ψ ψ).re := by
  rw [masslessFinsuppInner, Finsupp.sum, Complex.re_sum]; obtain ⟨p₀, hp₀⟩ := Finsupp.support_nonempty_iff.mpr hψ
  have hterm (p : LightConePos) : (star (ψ p) * ψ p).re = ‖ψ p‖ ^ 2 := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  simp_rw [hterm]; exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨p₀, hp₀, sq_pos_of_pos (norm_pos_iff.mpr (Finsupp.mem_support_iff.mp hp₀))⟩

theorem wignerMasslessRep_inner (k : ℤ) (g : PoincareCover) (ψ φ : MasslessFinsupp) :
    masslessFinsuppInner (wignerMasslessRep k g ψ) (wignerMasslessRep k g φ) = masslessFinsuppInner ψ φ :=
  finsupp_inner_map (sl2ActLightCone g.rot) (sl2ActLightCone g.rot⁻¹)
    (fun _ => by rw [← sl2ActLightCone_mul, inv_mul_cancel, sl2ActLightCone_one])
    (fun _ => by rw [← sl2ActLightCone_mul, mul_inv_cancel, sl2ActLightCone_one])
    (fun x y => star x * y) (fun _ => by simp) (wignerMasslessRep k g)
    (fun ψ p h0 => by change wignerMasslessOp k g ψ p = 0; simp [wignerMasslessOp, h0])
    (fun ψ φ p => by
      change star (wignerMasslessOp k g ψ p) * wignerMasslessOp k g φ p = _; unfold wignerMasslessOp
      set u : Circle := wignerPhaseCircle g.rot (sl2ActLightCone g.rot⁻¹ p) ^ k
      have hu : star (u : ℂ) * (u : ℂ) = 1 := by rw [Complex.star_def, Complex.conj_mul', Circle.norm_coe]; simp
      have hexp := exp_I_mul_star (minkDot g.trans p.1)
      calc star (Complex.exp (I * (minkDot g.trans p.1 : ℂ)) * (u : ℂ) * ψ (sl2ActLightCone g.rot⁻¹ p)) *
            (Complex.exp (I * (minkDot g.trans p.1 : ℂ)) * (u : ℂ) * φ (sl2ActLightCone g.rot⁻¹ p))
          = (star (Complex.exp (I * (minkDot g.trans p.1 : ℂ))) * Complex.exp (I * (minkDot g.trans p.1 : ℂ))) *
            (star (u : ℂ) * (u : ℂ)) * (star (ψ (sl2ActLightCone g.rot⁻¹ p)) * φ (sl2ActLightCone g.rot⁻¹ p)) := by simp only [star_mul']; ring
        _ = star (ψ (sl2ActLightCone g.rot⁻¹ p)) * φ (sl2ActLightCone g.rot⁻¹ p) := by rw [hexp, hu, one_mul, one_mul]) ψ φ

theorem wignerMasslessRep_trans (k : ℤ) (a : Momentum) (p : LightConePos) (c : ℂ) :
    wignerMasslessRep k (poincareTrans a) (Finsupp.single p c) = Complex.exp (I * (minkDot a p.1 : ℂ)) • Finsupp.single p c := by
  refine Finsupp.ext fun q => ?_; change wignerMasslessOp k (poincareTrans a) (Finsupp.single p c) q = _
  simp only [wignerMasslessOp, poincareTrans, inv_one, sl2ActLightCone_one, wignerPhaseCircle_one,
    _root_.one_zpow, Circle.coe_one, mul_one, Finsupp.smul_apply, smul_eq_mul]
  by_cases h : p = q
  · subst h; simp
  · rw [Finsupp.single_eq_of_ne (Ne.symm h)]; simp

theorem wignerMasslessRep_neg_one (k : ℤ) : wignerMasslessRep k (poincareRot (-1)) = ((-1 : ℂ) ^ k) • LinearMap.id := by
  refine LinearMap.ext fun ψ => Finsupp.ext fun p => ?_; change wignerMasslessOp k (poincareRot (-1)) ψ p = ((-1 : ℂ) ^ k) * ψ p
  simp only [wignerMasslessOp, poincareRot, minkDot_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
    sl2_neg_one_inv, sl2ActLightCone_neg_one, wignerPhaseCircle_neg_one, Circle.coe_zpow, Circle.coe_neg, Circle.coe_one]

theorem not_finiteDimensional_masslessFinsupp : ¬ FiniteDimensional ℂ MasslessFinsupp :=
  not_finiteDimensional_finsupp
    (fun k : ℕ => ⟨![((k : ℝ) + 1), 0, 0, ((k : ℝ) + 1)], by rw [minkNormSq_eq]; simp, by simp; positivity⟩)
    (fun _ _ h => by have h0 := congr_fun (congr_arg Subtype.val h) 0; simp only [Matrix.cons_val_zero] at h0
                     exact Nat.cast_injective (by linarith : (_ : ℝ) = _)) (v := (1 : ℂ)) one_ne_zero

/-! ### Section 5: Master Summary Theorem & Sanity Checks -/

/-- **Master Theorem for Induced Unitary Poincaré Representations (Massive Spin & Massless Helicity).** -/
theorem wigner_induced_representations_master {m : ℝ} (hm : 0 < m) (n : ℕ) (k : ℤ) :
    (∃ g₁ g₂ : PoincareCover, g₁ * g₂ ≠ g₂ * g₁) ∧
    (∀ p : MassShell m, sl2Act (massiveBoost hm p) (massiveRep m) = p.1) ∧
    (∀ A B p, wignerRotSU2 hm (A * B) p = wignerRotSU2 hm A (sl2ActMassShell B p) * wignerRotSU2 hm B p) ∧
    (∀ g ψ φ, massiveFinsuppInner n (wignerMassiveFinsuppRep hm n g ψ) (wignerMassiveFinsuppRep hm n g φ) = massiveFinsuppInner n ψ φ) ∧
    ¬ FiniteDimensional ℂ (MassiveFinsupp m n) ∧
    wignerMassiveFinsuppRep hm n (poincareRot (-1)) = ((-1 : ℂ) ^ n) • LinearMap.id ∧
    (∀ p : LightConePos, sl2Act (masslessBoost p) masslessRep = p.1) ∧
    (∀ A B p, wignerPhaseCircle (A * B) p = wignerPhaseCircle A (sl2ActLightCone B p) * wignerPhaseCircle B p) ∧
    (∀ g ψ φ, masslessFinsuppInner (wignerMasslessRep k g ψ) (wignerMasslessRep k g φ) = masslessFinsuppInner ψ φ) ∧
    ¬ FiniteDimensional ℂ MasslessFinsupp ∧
    wignerMasslessRep k (poincareRot (-1)) = ((-1 : ℂ) ^ k) • LinearMap.id :=
  ⟨poincareCover_nonAbelian, sl2Act_massiveBoost hm, wignerRotSU2_mul hm, wignerMassiveFinsupp_inner hm n,
   not_finiteDimensional_massiveFinsupp hm n, wignerMassiveFinsupp_neg_one hm n, sl2Act_masslessBoost,
   wignerPhaseCircle_mul, wignerMasslessRep_inner k, not_finiteDimensional_masslessFinsupp, wignerMasslessRep_neg_one k⟩

/-! ### Sanity Checks: Massive Electron (`j = 1/2`), Massless Photon (`h = ±1`), Weyl Neutrino (`h = ±1/2`) -/

example : wignerMassiveFinsuppRep (by norm_num : (0 : ℝ) < 1) 1 (poincareRot (-1)) = (-1 : ℂ) • LinearMap.id ∧
    ¬ FiniteDimensional ℂ (MassiveFinsupp 1 1) :=
  ⟨by simpa using wignerMassiveFinsupp_neg_one (by norm_num : (0 : ℝ) < 1) 1,
   not_finiteDimensional_massiveFinsupp (by norm_num : (0 : ℝ) < 1) 1⟩
example : wignerMasslessRep 2 (poincareRot (-1)) = (1 : ℂ) • LinearMap.id ∧
    wignerMasslessRep 1 (poincareRot (-1)) = (-1 : ℂ) • LinearMap.id :=
  ⟨by simpa using wignerMasslessRep_neg_one 2, by simpa using wignerMasslessRep_neg_one 1⟩

end
end EverythingIsALie.Spacetime.Wigner