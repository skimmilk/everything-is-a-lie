/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Symmetries.HaagLopuszanskiSohniusSUSY
import SymmetryPhysics.Spacetime.Symmetries.ColemanMandulaAlgebra

/-!
# Complexified Lorentz Splitting `so(1, 3)_ℂ ≃ sl(2, ℂ) × sl(2, ℂ)` and HLS Intertwiners

Establishes the Lie-algebraic backbone for the algebraic Haag–Łopuszański–Sohnius (1975)
classification theorem:

1. **Explicit Splitting `lorentzAlgCEquivSL2Prod : LorentzAlgC ≃ₗ⁅ℂ⁆ sl2C × sl2C`:**
   Constructs `sl2C` with its Chevalley basis `(sl2H, sl2E, sl2F)` and proves that
   `L ↦ (weylL L, weylR L)` is an explicit `ℂ`-Lie algebra isomorphism onto `sl2C × sl2C`,
   yielding left/right Cartan and ladder generators `lorentzHL, lorentzEL, lorentzFL` and
   `lorentzHR, lorentzER, lorentzFR` with `lorentzHL` and `lorentzHR` mutually complex-conjugate
   over the real Lorentz form `LorentzAlg`.
2. **Bosonic Weight Spectrum on `𝔤₀ = (LorentzAlgC ⋉ ℂ⁴) × B`:**
   Proves `lorentzHL.1 * lorentzHL.1 = 1`, `lorentzHR.1 * lorentzHR.1 = 1`, the translation
   centralizer lemma `even_centralizer_trans_lorentz_zero`, and the master simultaneous-weight
   exclusion `even_simultaneous_weight_eq_zero` showing that no nonzero element of `SuperEven × B`
   can carry `(H_L, H_R)`-weight `(k, k)` for `k ∉ {0, 1, -1}`.
3. **Lorentz-Equivariant Spinor Intertwiner Uniqueness:**
   Classifies all `LorentzAlgC`-equivariant bilinear maps `(1/2, 0) × (1/2, 0) → ℂ`,
   `(1/2, 0) × (0, 1/2) → ℂ⁴`, `ℂ⁴ × (1/2, 0) → (1/2, 0)`, and `ℂ⁴ × (1/2, 0) → (0, 1/2)`.
-/

namespace SymmetryPhysics.Spacetime.Symmetries

open SymmetryPhysics.Spacetime.Wigner
open Complex Matrix
open scoped Matrix BigOperators
attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

/-! ### Section 1: `sl(2, ℂ)` Chevalley Basis & `LorentzAlgC ≃ₗ⁅ℂ⁆ sl2C × sl2C` -/

/-- Traceless `2 × 2` complex matrices `sl(2, ℂ)`. -/
def sl2C : LieSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := { M | M.trace = 0 }
  zero_mem' := by simp
  add_mem' {A B} hA hB := by change (A + B).trace = 0; rw [Matrix.trace_add, hA, hB, add_zero]
  smul_mem' c {A} hA := by change (c • A).trace = 0; rw [Matrix.trace_smul, hA, smul_zero]
  lie_mem' {A B} _ _ := by
    change (A * B - B * A).trace = 0
    rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

def sl2H : sl2C := ⟨!![1, 0; 0, -1], show (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ).trace = 0 by simp [Matrix.trace_fin_two]⟩
def sl2E : sl2C := ⟨!![0, 1; 0, 0], show (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℂ).trace = 0 by simp [Matrix.trace_fin_two]⟩
def sl2F : sl2C := ⟨!![0, 0; 1, 0], show (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ).trace = 0 by simp [Matrix.trace_fin_two]⟩

lemma sl2_chevalley_brackets :
    ⁅sl2H, sl2E⁆ = (2 : ℂ) • sl2E ∧ ⁅sl2H, sl2F⁆ = (-2 : ℂ) • sl2F ∧ ⁅sl2E, sl2F⁆ = sl2H := by
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩ <;>
    (change _ * _ - _ * _ = _; ext i j; fin_cases i <;> fin_cases j <;>
      (simp [sl2H, sl2E, sl2F]; try norm_num))

private lemma weylL_trace (L : LorentzAlgC) : (weylL L).trace = 0 := by
  rw [weylL_eq_mat]; simp [Matrix.trace_fin_two]; ring

private lemma weylR_trace (L : LorentzAlgC) : (weylR L).trace = 0 := by
  rw [weylR_eq_mat]; simp [Matrix.trace_fin_two]; ring

private lemma lorentzAlgCEquivFin6_symm_val (v : Fin 6 → ℂ) :
    (lorentzAlgCEquivFin6.symm v).1 = mkLorentzMatC v := rfl

private def sl2ProdToLorentzFun (p : sl2C × sl2C) : LorentzAlgC :=
  let a := p.1.1 0 0; let b := p.1.1 0 1; let c := p.1.1 1 0
  let d := p.2.1 0 0; let e := p.2.1 0 1; let f := p.2.1 1 0
  lorentzAlgCEquivFin6.symm
    ![(b + c - e - f) / 2, I * (b - c - e + f) / 2, a - d,
      -I * (a + d), (c + f - b - e) / 2, -I * (b + c + e + f) / 2]

/-- Explicit Lie algebra isomorphism `so(1, 3)_ℂ ≃ₗ⁅ℂ⁆ sl(2, ℂ) × sl(2, ℂ)` via `L ↦ (weylL L, weylR L)`. -/
def lorentzAlgCEquivSL2Prod : LorentzAlgC ≃ₗ⁅ℂ⁆ sl2C × sl2C where
  toFun L := (⟨weylL L, weylL_trace L⟩, ⟨weylR L, weylR_trace L⟩)
  invFun := sl2ProdToLorentzFun
  map_add' X Y := Prod.ext (Subtype.ext (by
    change weylL (X + Y) = weylL X + weylL Y
    rw [weylL_eq_mat, weylL_eq_mat, weylL_eq_mat]
    ext i j; fin_cases i <;> fin_cases j <;> (simp; ring)))
    (Subtype.ext (by
      change weylR (X + Y) = weylR X + weylR Y
      rw [weylR_eq_mat, weylR_eq_mat, weylR_eq_mat]
      ext i j; fin_cases i <;> fin_cases j <;> (simp; ring)))
  map_smul' c X := Prod.ext (Subtype.ext (by
    change weylL (c • X) = c • weylL X
    rw [weylL_eq_mat, weylL_eq_mat]
    ext i j; fin_cases i <;> fin_cases j <;> (simp; ring)))
    (Subtype.ext (by
      change weylR (c • X) = c • weylR X
      rw [weylR_eq_mat, weylR_eq_mat]
      ext i j; fin_cases i <;> fin_cases j <;> (simp; ring)))
  map_lie' {X Y} := Prod.ext (Subtype.ext (weylL_bracket X Y)) (Subtype.ext (weylR_bracket X Y))
  left_inv L := by
    apply lorentzAlgCEquivFin6.injective
    change lorentzAlgCEquivFin6 (sl2ProdToLorentzFun (⟨weylL L, _⟩, ⟨weylR L, _⟩)) = _
    simp only [sl2ProdToLorentzFun, LinearEquiv.apply_symm_apply]
    rw [weylL_eq_mat, weylR_eq_mat]
    ext k; fin_cases k <;>
      (simp [lorentzAlgCEquivFin6]; ring_nf; try (simp only [Complex.I_sq]; ring))
  right_inv p := by
    have hp1 : p.1.1.trace = 0 := p.1.2
    have hp2 : p.2.1.trace = 0 := p.2.2
    have ht1 : p.1.1 1 1 = -p.1.1 0 0 := eq_neg_of_add_eq_zero_right (by simpa [Matrix.trace_fin_two] using hp1)
    have ht2 : p.2.1 1 1 = -p.2.1 0 0 := eq_neg_of_add_eq_zero_right (by simpa [Matrix.trace_fin_two] using hp2)
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change weylL (sl2ProdToLorentzFun p) = p.1.1
      rw [weylL_eq_mat]; simp only [sl2ProdToLorentzFun, lorentzAlgCEquivFin6_symm_val]
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp [mkLorentzMatC, ht1]; ring_nf; try (simp only [Complex.I_sq]; ring))
    · change weylR (sl2ProdToLorentzFun p) = p.2.1
      rw [weylR_eq_mat]; simp only [sl2ProdToLorentzFun, lorentzAlgCEquivFin6_symm_val]
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp [mkLorentzMatC, ht2]; ring_nf; try (simp only [Complex.I_sq]; ring))

/-- Canonical left and right `sl(2, ℂ)` Cartan and ladder generators inside `LorentzAlgC`. -/
def lorentzHL : LorentzAlgC := lorentzAlgCEquivSL2Prod.symm (-sl2H, 0)
def lorentzEL : LorentzAlgC := lorentzAlgCEquivSL2Prod.symm (-sl2F, 0)
def lorentzFL : LorentzAlgC := lorentzAlgCEquivSL2Prod.symm (-sl2E, 0)
def lorentzHR : LorentzAlgC := lorentzAlgCEquivSL2Prod.symm (0, sl2H)
def lorentzER : LorentzAlgC := lorentzAlgCEquivSL2Prod.symm (0, sl2E)
def lorentzFR : LorentzAlgC := lorentzAlgCEquivSL2Prod.symm (0, sl2F)

lemma lorentzHL_mat : lorentzHL.1 = !![0, 0, 0, -1; 0, 0, I, 0; 0, -I, 0, 0; -1, 0, 0, 0] := by
  change (sl2ProdToLorentzFun (-sl2H, 0)).1 = _
  simp only [sl2ProdToLorentzFun, lorentzAlgCEquivFin6_symm_val]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mkLorentzMatC, sl2H]

lemma lorentzHR_mat : lorentzHR.1 = !![0, 0, 0, -1; 0, 0, -I, 0; 0, I, 0, 0; -1, 0, 0, 0] := by
  change (sl2ProdToLorentzFun (0, sl2H)).1 = _
  simp only [sl2ProdToLorentzFun, lorentzAlgCEquivFin6_symm_val]
  ext i j; fin_cases i <;> fin_cases j <;> simp [mkLorentzMatC, sl2H]

lemma lorentzFL_mat :
    lorentzFL.1 = !![0, -1 / 2, -I / 2, 0; -1 / 2, 0, 0, 1 / 2; -I / 2, 0, 0, I / 2; 0, -1 / 2, -I / 2, 0] := by
  change (sl2ProdToLorentzFun (-sl2E, 0)).1 = _
  simp only [sl2ProdToLorentzFun, lorentzAlgCEquivFin6_symm_val]
  ext i j; fin_cases i <;> fin_cases j <;> (simp [mkLorentzMatC, sl2E]; try ring)

lemma lorentzFR_mat :
    lorentzFR.1 = !![0, -1 / 2, I / 2, 0; -1 / 2, 0, 0, 1 / 2; I / 2, 0, 0, -I / 2; 0, -1 / 2, I / 2, 0] := by
  change (sl2ProdToLorentzFun (0, sl2F)).1 = _
  simp only [sl2ProdToLorentzFun, lorentzAlgCEquivFin6_symm_val]
  ext i j; fin_cases i <;> fin_cases j <;> (simp [mkLorentzMatC, sl2F]; try ring)

/-- Real Lorentz embedding `so(1, 3) →ₗ[ℝ] so(1, 3)_ℂ`. -/
def lorentzOfReal (L : LorentzAlg) : LorentzAlgC :=
  ⟨L.1.map Complex.ofReal, by
    have h := congr_arg (Matrix.map · Complex.ofReal) L.2
    ext i j; simpa [etaC, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four] using
      congr_fun (congr_fun h i) j⟩

lemma lorentzHL_eq_real_imag :
    lorentzHL = lorentzOfReal (-lorentzK3) + I • lorentzOfReal (-lorentzR3) := by
  apply Subtype.ext; rw [lorentzHL_mat]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lorentzOfReal, lorentzK3, lorentzR3, lorentzGen, lorentzGenMat, eta, etaDiag]

lemma lorentzHR_eq_real_imag :
    lorentzHR = lorentzOfReal (-lorentzK3) + (-I) • lorentzOfReal (-lorentzR3) := by
  apply Subtype.ext; rw [lorentzHR_mat]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lorentzOfReal, lorentzK3, lorentzR3, lorentzGen, lorentzGenMat, eta, etaDiag]

lemma weylL_lorentz_chevalley :
    -(weylL lorentzHL)ᵀ = sl2H.1 ∧ -(weylL lorentzEL)ᵀ = sl2E.1 ∧ -(weylL lorentzFL)ᵀ = sl2F.1 ∧
    weylL lorentzHR = 0 ∧ weylL lorentzER = 0 ∧ weylL lorentzFR = 0 := by
  have hL (p : sl2C × sl2C) : weylL (lorentzAlgCEquivSL2Prod.symm p) = p.1.1 :=
    congr_arg (fun q : sl2C × sl2C => q.1.1) (lorentzAlgCEquivSL2Prod.apply_symm_apply p)
  refine ⟨?_, ?_, ?_, hL _, hL _, hL _⟩
  · rw [lorentzHL, hL]; ext i j; fin_cases i <;> fin_cases j <;> simp [sl2H]
  · rw [lorentzEL, hL]; ext i j; fin_cases i <;> fin_cases j <;> simp [sl2E, sl2F]
  · rw [lorentzFL, hL]; ext i j; fin_cases i <;> fin_cases j <;> simp [sl2E, sl2F]

lemma weylR_lorentz_chevalley :
    weylR lorentzHL = 0 ∧ weylR lorentzEL = 0 ∧ weylR lorentzFL = 0 ∧
    weylR lorentzHR = sl2H.1 ∧ weylR lorentzER = sl2E.1 ∧ weylR lorentzFR = sl2F.1 := by
  have hR (p : sl2C × sl2C) : weylR (lorentzAlgCEquivSL2Prod.symm p) = p.2.1 :=
    congr_arg (fun q : sl2C × sl2C => q.2.1) (lorentzAlgCEquivSL2Prod.apply_symm_apply p)
  exact ⟨hR _, hR _, hR _, hR _, hR _, hR _⟩

lemma weylR_lorentzOfReal_eq_star_neg_transpose_weylL (L : LorentzAlg) :
    weylR (lorentzOfReal L) = (-(weylL (lorentzOfReal L))ᵀ).map star := by
  rw [weylR_eq_mat, weylL_eq_mat]
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [lorentzOfReal, map_ofNat]; ring)

lemma lorentzHL_sq : lorentzHL.1 * lorentzHL.1 = 1 := by
  rw [lorentzHL_mat]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four]

lemma lorentzHR_sq : lorentzHR.1 * lorentzHR.1 = 1 := by
  rw [lorentzHR_mat]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four]

/-! ### Section 2: Bosonic Even Algebra `SuperEven × B` & Weight Spectrum -/

/-- Even Lie bracket on `SuperEven × B` where internal symmetry `B` commutes with 4D Poincaré. -/
def bracketEven {B : Type*} [LieRing B] [LieAlgebra ℂ B]
    (X Y : SuperEven × B) : SuperEven × B :=
  (bracketBB X.1 Y.1, ⁅X.2, Y.2⁆)

def evenM {B : Type*} [Zero B] (L : LorentzAlgC) : SuperEven × B := ((L, 0), 0)
def evenP {B : Type*} [Zero B] (v : Fin 4 → ℂ) : SuperEven × B := ((0, v), 0)
def evenB {B : Type*} (b : B) : SuperEven × B := ((0, 0), b)

/-- Centralizer of translations inside `SuperEven × B` has zero Lorentz component. -/
theorem even_centralizer_trans_lorentz_zero {B : Type*} [LieRing B] [LieAlgebra ℂ B]
    {X : SuperEven × B} (hP : ∀ v : Fin 4 → ℂ, bracketEven (evenP v) X = 0) :
    X.1.1 = 0 := by
  apply Subtype.ext; ext i j
  have hv := congr_fun (congr_arg (fun Y : SuperEven × B => Y.1.2) (hP (Pi.single j 1))) i
  simpa [bracketEven, evenP, bracketBB, Matrix.mulVec_single] using hv

lemma vec_eq_zero_of_lorentzHL_zero {v : Fin 4 → ℂ} (hv : lorentzHL.1 *ᵥ v = 0) : v = 0 := by
  calc v = (1 : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
    _ = (lorentzHL.1 * lorentzHL.1) *ᵥ v := by rw [lorentzHL_sq]
    _ = lorentzHL.1 *ᵥ (lorentzHL.1 *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hv, Matrix.mulVec_zero]

lemma vec_eq_zero_of_lorentzHR_zero {v : Fin 4 → ℂ} (hv : lorentzHR.1 *ᵥ v = 0) : v = 0 := by
  calc v = (1 : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ v := (Matrix.one_mulVec v).symm
    _ = (lorentzHR.1 * lorentzHR.1) *ᵥ v := by rw [lorentzHR_sq]
    _ = lorentzHR.1 *ᵥ (lorentzHR.1 *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = 0 := by rw [hv, Matrix.mulVec_zero]

/-- **Master Bosonic Weight Exclusion on `SuperEven × B`:**
No nonzero element `X ∈ SuperEven × B` can simultaneously have `(H_L, H_R)`-weight `(k, k)`
for any `k ∉ {0, 1, -1}` (in particular for any integer `k = m + n ≥ 2`). -/
theorem even_simultaneous_weight_eq_zero {B : Type*} [LieRing B] [LieAlgebra ℂ B]
    {X : SuperEven × B} {k : ℂ} (hk0 : k ≠ 0) (hk1 : k ≠ 1) (hkm1 : k ≠ -1)
    (hL : bracketEven (evenM lorentzHL) X = k • X)
    (hR : bracketEven (evenM lorentzHR) X = k • X) :
    X = 0 := by
  have hLor : X.1.1 = 0 := by
    apply lorentzAlgCEquivSL2Prod.injective
    have h1 : ⁅lorentzHL, X.1.1⁆ = k • X.1.1 := congr_arg (fun Y : SuperEven × B => Y.1.1) hL
    have h2 : ⁅lorentzHR, X.1.1⁆ = k • X.1.1 := congr_arg (fun Y : SuperEven × B => Y.1.1) hR
    have he1 := congr_arg lorentzAlgCEquivSL2Prod h1
    have he2 := congr_arg lorentzAlgCEquivSL2Prod h2
    rw [LieEquiv.map_lie, map_smul] at he1 he2
    have hfst : k • (lorentzAlgCEquivSL2Prod X.1.1).1 = 0 := by
      have := congr_arg Prod.fst he2
      have hz : (lorentzAlgCEquivSL2Prod lorentzHR).1 = 0 :=
        Subtype.ext weylL_lorentz_chevalley.2.2.2.1
      simpa [hz] using this.symm
    have hsnd : k • (lorentzAlgCEquivSL2Prod X.1.1).2 = 0 := by
      have := congr_arg Prod.snd he1
      have hz : (lorentzAlgCEquivSL2Prod lorentzHL).2 = 0 :=
        Subtype.ext weylR_lorentz_chevalley.1
      simpa [hz] using this.symm
    rw [map_zero]
    exact Prod.ext ((smul_eq_zero.mp hfst).resolve_left hk0)
      ((smul_eq_zero.mp hsnd).resolve_left hk0)
  have hTrans : X.1.2 = 0 := by
    have ht : lorentzHL.1 *ᵥ X.1.2 = k • X.1.2 := by
      simpa [bracketEven, evenM, bracketBB] using congr_arg (fun Y : SuperEven × B => Y.1.2) hL
    have hsq : (k ^ 2 - 1) • X.1.2 = 0 := by
      have h1 : lorentzHL.1 *ᵥ (lorentzHL.1 *ᵥ X.1.2) = k ^ 2 • X.1.2 := by
        rw [ht, Matrix.mulVec_smul, ht, smul_smul, sq]
      rw [Matrix.mulVec_mulVec, lorentzHL_sq, Matrix.one_mulVec] at h1
      rw [sub_smul, one_smul, ← h1, sub_self]
    have hne : k ^ 2 - 1 ≠ 0 := by
      intro h; have : (k - 1) * (k + 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp this with h1 | h2
      · exact hk1 (sub_eq_zero.mp h1)
      · exact hkm1 (eq_neg_of_add_eq_zero_left h2)
    exact (smul_eq_zero.mp hsq).resolve_left hne
  have hInt : X.2 = 0 := by
    have hb : (0 : B) = k • X.2 := by
      simpa [bracketEven, evenM] using congr_arg Prod.snd hL
    exact (smul_eq_zero.mp hb.symm).resolve_left hk0
  exact Prod.ext (Prod.ext hLor hTrans) hInt

/-! ### Section 3: Lorentz-Equivariant Spinor Intertwiner Uniqueness -/

private abbrev e2 (α : Fin 2) : Fin 2 → ℂ := Pi.single α 1

/-- Every `LorentzAlgC`-invariant bilinear form on `(1/2, 0)` is a scalar multiple of `eps2`. -/
theorem weylL_invariant_bilinear_eq_smul_eps2 {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ω : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] V)
    (hinv : ∀ (L : LorentzAlgC) (u v : Fin 2 → ℂ),
      ω (-(weylL L)ᵀ *ᵥ u) v + ω u (-(weylL L)ᵀ *ᵥ v) = 0) :
    ∀ α β : Fin 2, ω (e2 α) (e2 β) = eps2 α β • ω (e2 0) (e2 1) := by
  have hH := hinv lorentzHL; have hE := hinv lorentzEL
  simp only [weylL_lorentz_chevalley.1, weylL_lorentz_chevalley.2.1] at hH hE
  have hH0 : sl2H.1 *ᵥ e2 0 = e2 0 := by ext i; fin_cases i <;> simp [sl2H, e2]
  have hH1 : sl2H.1 *ᵥ e2 1 = -e2 1 := by ext i; fin_cases i <;> simp [sl2H, e2]
  have hE1 : sl2E.1 *ᵥ e2 1 = e2 0 := by ext i; fin_cases i <;> simp [sl2E, e2]
  have h00 : ω (e2 0) (e2 0) = 0 := by
    have h := hH (e2 0) (e2 0); rw [hH0, ← two_smul ℂ] at h
    exact (smul_eq_zero.mp h).resolve_left two_ne_zero
  have h11 : ω (e2 1) (e2 1) = 0 := by
    have h := hH (e2 1) (e2 1); rw [hH1, map_neg, map_neg, LinearMap.neg_apply, ← neg_add, neg_eq_zero, ← two_smul ℂ] at h
    exact (smul_eq_zero.mp h).resolve_left two_ne_zero
  have h10 : ω (e2 1) (e2 0) = -ω (e2 0) (e2 1) := by
    have h := hE (e2 1) (e2 1); rw [hE1] at h
    exact eq_neg_of_add_eq_zero_right h
  intro α β; fin_cases α <;> fin_cases β <;> simp [eps2, h00, h11, h10]

/-- Every `LorentzAlgC`-invariant bilinear form on `(0, 1/2)` is a scalar multiple of `eps2`. -/
theorem weylR_invariant_bilinear_eq_smul_eps2 {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ω : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] V)
    (hinv : ∀ (L : LorentzAlgC) (u v : Fin 2 → ℂ),
      ω (weylR L *ᵥ u) v + ω u (weylR L *ᵥ v) = 0) :
    ∀ α β : Fin 2, ω (e2 α) (e2 β) = eps2 α β • ω (e2 0) (e2 1) := by
  have hH := hinv lorentzHR; have hE := hinv lorentzER
  simp only [weylR_lorentz_chevalley.2.2.2.1, weylR_lorentz_chevalley.2.2.2.2.1] at hH hE
  have hH0 : sl2H.1 *ᵥ e2 0 = e2 0 := by ext i; fin_cases i <;> simp [sl2H, e2]
  have hH1 : sl2H.1 *ᵥ e2 1 = -e2 1 := by ext i; fin_cases i <;> simp [sl2H, e2]
  have hE1 : sl2E.1 *ᵥ e2 1 = e2 0 := by ext i; fin_cases i <;> simp [sl2E, e2]
  have h00 : ω (e2 0) (e2 0) = 0 := by
    have h := hH (e2 0) (e2 0); rw [hH0, ← two_smul ℂ] at h
    exact (smul_eq_zero.mp h).resolve_left two_ne_zero
  have h11 : ω (e2 1) (e2 1) = 0 := by
    have h := hH (e2 1) (e2 1); rw [hH1, map_neg, map_neg, LinearMap.neg_apply, ← neg_add, neg_eq_zero, ← two_smul ℂ] at h
    exact (smul_eq_zero.mp h).resolve_left two_ne_zero
  have h10 : ω (e2 1) (e2 0) = -ω (e2 0) (e2 1) := by
    have h := hE (e2 1) (e2 1); rw [hE1] at h
    exact eq_neg_of_add_eq_zero_right h
  intro α β; fin_cases α <;> fin_cases β <;> simp [eps2, h00, h11, h10]

/-- Every `LorentzAlgC`-equivariant bilinear map `(1/2, 0) × (0, 1/2) → ℂ⁴` is a unique scalar
multiple of `(q, q̄) ↦ (τ ↦ q ⬝ᵥ (pauliSigmaBar τ *ᵥ q̄))`. -/
theorem lorentz_weyl_bilinear_to_vec_unique
    (Φ : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ))
    (heq : ∀ (L : LorentzAlgC) (q qbar : Fin 2 → ℂ),
      L.1 *ᵥ Φ q qbar = Φ (-(weylL L)ᵀ *ᵥ q) qbar + Φ q (weylR L *ᵥ qbar)) :
    ∃ c : ℂ, ∀ (α β : Fin 2) (τ : Fin 4), Φ (e2 α) (e2 β) τ = c * pauliSigmaBar τ α β := by
  have hHL := heq lorentzHL; have hFL := heq lorentzFL
  have hHR := heq lorentzHR; have hFR := heq lorentzFR
  simp only [weylL_lorentz_chevalley.1, weylL_lorentz_chevalley.2.2.1,
    weylL_lorentz_chevalley.2.2.2.1, weylL_lorentz_chevalley.2.2.2.2.2,
    weylR_lorentz_chevalley.1, weylR_lorentz_chevalley.2.2.1,
    weylR_lorentz_chevalley.2.2.2.1, weylR_lorentz_chevalley.2.2.2.2.2,
    Matrix.transpose_zero, neg_zero, Matrix.zero_mulVec, map_zero, LinearMap.zero_apply,
    add_zero, zero_add] at hHL hFL hHR hFR
  have hH0 : sl2H.1 *ᵥ e2 0 = e2 0 := by ext i; fin_cases i <;> simp [sl2H, e2]
  have hF0 : sl2F.1 *ᵥ e2 0 = e2 1 := by ext i; fin_cases i <;> simp [sl2F, e2]
  have hv00_L : lorentzHL.1 *ᵥ Φ (e2 0) (e2 0) = Φ (e2 0) (e2 0) := by rw [hHL, hH0]
  have hv00_R : lorentzHR.1 *ᵥ Φ (e2 0) (e2 0) = Φ (e2 0) (e2 0) := by rw [hHR, hH0]
  set c : ℂ := Φ (e2 0) (e2 0) 0
  have hv00 : Φ (e2 0) (e2 0) = ![c, 0, 0, -c] := by
    have hL0 := congr_fun hv00_L 0; have hL1 := congr_fun hv00_L 1; have hR1 := congr_fun hv00_R 1
    rw [lorentzHL_mat] at hL0 hL1; rw [lorentzHR_mat] at hR1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] at hL0 hL1 hR1
    have hc3 : Φ (e2 0) (e2 0) 3 = -c := by linear_combination -hL0
    have hc1 : Φ (e2 0) (e2 0) 1 = 0 := by linear_combination -(hL1 + hR1) / 2
    have hc2 : Φ (e2 0) (e2 0) 2 = 0 := by
      have : I * Φ (e2 0) (e2 0) 2 = 0 := by linear_combination (hL1 - hR1) / 2
      exact (mul_eq_zero.mp this).resolve_left Complex.I_ne_zero
    ext τ; fin_cases τ <;> simp [c, hc1, hc2, hc3]
  have hv10 : Φ (e2 1) (e2 0) = lorentzFL.1 *ᵥ Φ (e2 0) (e2 0) := by rw [hFL, hF0]
  have hv01 : Φ (e2 0) (e2 1) = lorentzFR.1 *ᵥ Φ (e2 0) (e2 0) := by rw [hFR, hF0]
  have hv11 : Φ (e2 1) (e2 1) = lorentzFL.1 *ᵥ Φ (e2 0) (e2 1) := by rw [hFL, hF0]
  refine ⟨c, fun α β τ => ?_⟩
  match α, β with
  | 0, 0 => rw [hv00]; fin_cases τ <;> simp [pauliSigmaBar, pauliSigma, etaDiag]
  | 0, 1 => rw [hv01, hv00, lorentzFR_mat]; fin_cases τ <;>
      (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, pauliSigmaBar, pauliSigma, etaDiag]; try ring)
  | 1, 0 => rw [hv10, hv00, lorentzFL_mat]; fin_cases τ <;>
      (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, pauliSigmaBar, pauliSigma, etaDiag]; try ring)
  | 1, 1 => rw [hv11, hv01, hv00, lorentzFL_mat, lorentzFR_mat]; fin_cases τ <;>
      (simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, pauliSigmaBar, pauliSigma, etaDiag];
       try (ring_nf; simp only [Complex.I_sq]; ring))

/-- No nonzero `LorentzAlgC`-equivariant bilinear map `ℂ⁴ × (1/2, 0) → (1/2, 0)` exists. -/
theorem lorentz_vec_weylL_to_weylL_eq_zero
    (Ψ : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ))
    (heq : ∀ (L : LorentzAlgC) (p : Fin 4 → ℂ) (q : Fin 2 → ℂ),
      -(weylL L)ᵀ *ᵥ Ψ p q = Ψ (L.1 *ᵥ p) q + Ψ p (-(weylL L)ᵀ *ᵥ q)) :
    Ψ = 0 := by
  refine LinearMap.ext fun p => LinearMap.ext fun q => ?_
  have hHR (v : Fin 4 → ℂ) : Ψ (lorentzHR.1 *ᵥ v) q = 0 := by
    have h := heq lorentzHR v q
    simp only [weylL_lorentz_chevalley.2.2.2.1, Matrix.transpose_zero, neg_zero, Matrix.zero_mulVec,
      map_zero, add_zero] at h
    exact h.symm
  have hp : p = lorentzHR.1 *ᵥ (lorentzHR.1 *ᵥ p) := by
    rw [Matrix.mulVec_mulVec, lorentzHR_sq, Matrix.one_mulVec]
  rw [hp]; exact hHR (lorentzHR.1 *ᵥ p)

/-- No nonzero `LorentzAlgC`-equivariant bilinear map `ℂ⁴ × (0, 1/2) → (0, 1/2)` exists. -/
theorem lorentz_vec_weylR_to_weylR_eq_zero
    (Ψ : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ))
    (heq : ∀ (L : LorentzAlgC) (p : Fin 4 → ℂ) (qbar : Fin 2 → ℂ),
      weylR L *ᵥ Ψ p qbar = Ψ (L.1 *ᵥ p) qbar + Ψ p (weylR L *ᵥ qbar)) :
    Ψ = 0 := by
  refine LinearMap.ext fun p => LinearMap.ext fun qbar => ?_
  have hHL (v : Fin 4 → ℂ) : Ψ (lorentzHL.1 *ᵥ v) qbar = 0 := by
    have h := heq lorentzHL v qbar
    simp only [weylR_lorentz_chevalley.1, Matrix.zero_mulVec, map_zero, add_zero] at h
    exact h.symm
  have hp : p = lorentzHL.1 *ᵥ (lorentzHL.1 *ᵥ p) := by
    rw [Matrix.mulVec_mulVec, lorentzHL_sq, Matrix.one_mulVec]
  rw [hp]; exact hHL (lorentzHL.1 *ᵥ p)

/-- Every `LorentzAlgC`-equivariant bilinear map `ℂ⁴ × (1/2, 0) → (0, 1/2)` is a unique scalar
multiple of `(p, q) ↦ ∑ μ, p μ • (pauliSigmaBar μ *ᵥ ![-q 1, q 0])`. -/
theorem lorentz_vec_weylL_to_weylR_unique
    (Ψ : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ))
    (heq : ∀ (L : LorentzAlgC) (p : Fin 4 → ℂ) (q : Fin 2 → ℂ),
      weylR L *ᵥ Ψ p q = Ψ (L.1 *ᵥ p) q + Ψ p (-(weylL L)ᵀ *ᵥ q)) :
    ∃ c : ℂ, ∀ (μ : Fin 4) (α : Fin 2),
      Ψ (Pi.single μ 1) (e2 α) = c • (pauliSigmaBar μ *ᵥ ![-(e2 α 1), e2 α 0]) := by
  have hHL := heq lorentzHL; have hFL := heq lorentzFL
  have hHR := heq lorentzHR; have hFR := heq lorentzFR
  simp only [weylL_lorentz_chevalley.1, weylL_lorentz_chevalley.2.2.1,
    weylL_lorentz_chevalley.2.2.2.1, weylL_lorentz_chevalley.2.2.2.2.2,
    weylR_lorentz_chevalley.1, weylR_lorentz_chevalley.2.2.1,
    weylR_lorentz_chevalley.2.2.2.1, weylR_lorentz_chevalley.2.2.2.2.2,
    Matrix.transpose_zero, neg_zero, Matrix.zero_mulVec, map_zero, add_zero] at hHL hFL hHR hFR
  let wPP : Fin 4 → ℂ := ![1, 0, 0, -1]
  let wMM : Fin 4 → ℂ := ![1, 0, 0, 1]
  let wPM : Fin 4 → ℂ := ![0, 1, -I, 0]
  let wMP : Fin 4 → ℂ := ![0, 1, I, 0]
  have hL_wPP : lorentzHL.1 *ᵥ wPP = wPP := by
    rw [lorentzHL_mat]; ext i; fin_cases i <;> simp [wPP, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hL_wMM : lorentzHL.1 *ᵥ wMM = -wMM := by
    rw [lorentzHL_mat]; ext i; fin_cases i <;> simp [wMM, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hL_wPM : lorentzHL.1 *ᵥ wPM = wPM := by
    rw [lorentzHL_mat]; ext i; fin_cases i <;> simp [wPM, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hL_wMP : lorentzHL.1 *ᵥ wMP = -wMP := by
    rw [lorentzHL_mat]; ext i; fin_cases i <;> simp [wMP, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hR_wPP : lorentzHR.1 *ᵥ wPP = wPP := by
    rw [lorentzHR_mat]; ext i; fin_cases i <;> simp [wPP, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hR_wMM : lorentzHR.1 *ᵥ wMM = -wMM := by
    rw [lorentzHR_mat]; ext i; fin_cases i <;> simp [wMM, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hR_wPM : lorentzHR.1 *ᵥ wPM = -wPM := by
    rw [lorentzHR_mat]; ext i; fin_cases i <;> simp [wPM, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hR_wMP : lorentzHR.1 *ᵥ wMP = wMP := by
    rw [lorentzHR_mat]; ext i; fin_cases i <;> simp [wMP, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have hFL_wPP : lorentzFL.1 *ᵥ wPP = -wMP := by
    rw [lorentzFL_mat]; ext i; fin_cases i <;> (simp [wPP, wMP, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try ring)
  have hFR_wPP : lorentzFR.1 *ᵥ wPP = -wPM := by
    rw [lorentzFR_mat]; ext i; fin_cases i <;> (simp [wPP, wPM, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try ring)
  have hFR_wMP : lorentzFR.1 *ᵥ wMP = -wMM := by
    rw [lorentzFR_mat]; ext i; fin_cases i <;>
      (simp [wMP, wMM, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try (ring_nf; simp only [Complex.I_sq]; ring))
  have hH0 : sl2H.1 *ᵥ e2 0 = e2 0 := by ext i; fin_cases i <;> simp [sl2H, e2]
  have hH1 : sl2H.1 *ᵥ e2 1 = -e2 1 := by ext i; fin_cases i <;> simp [sl2H, e2]
  have hF0 : sl2F.1 *ᵥ e2 0 = e2 1 := by ext i; fin_cases i <;> simp [sl2F, e2]
  have hzero_PP0 : Ψ wPP (e2 0) = 0 := by
    have h := hHL wPP (e2 0); rw [hL_wPP, hH0, ← two_smul ℂ] at h
    exact (smul_eq_zero.mp h.symm).resolve_left two_ne_zero
  have hzero_PM0 : Ψ wPM (e2 0) = 0 := by
    have h := hHL wPM (e2 0); rw [hL_wPM, hH0, ← two_smul ℂ] at h
    exact (smul_eq_zero.mp h.symm).resolve_left two_ne_zero
  have hzero_MM1 : Ψ wMM (e2 1) = 0 := by
    have h := (hHL wMM (e2 1)).symm
    rw [hL_wMM, hH1, map_neg, map_neg, LinearMap.neg_apply, ← neg_add, neg_eq_zero, ← two_smul ℂ] at h
    exact (smul_eq_zero.mp h).resolve_left two_ne_zero
  have hzero_MP1 : Ψ wMP (e2 1) = 0 := by
    have h := (hHL wMP (e2 1)).symm
    rw [hL_wMP, hH1, map_neg, map_neg, LinearMap.neg_apply, ← neg_add, neg_eq_zero, ← two_smul ℂ] at h
    exact (smul_eq_zero.mp h).resolve_left two_ne_zero
  have hR_PP1 : sl2H.1 *ᵥ Ψ wPP (e2 1) = Ψ wPP (e2 1) := by rw [hHR, hR_wPP]
  set d : ℂ := Ψ wPP (e2 1) 0
  have hPP1 : Ψ wPP (e2 1) = ![d, 0] := by
    have h1 := congr_fun hR_PP1 1
    simp [sl2H, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
    have hd1 : Ψ wPP (e2 1) 1 = 0 := by linear_combination -h1 / 2
    ext i; fin_cases i <;> simp [d, hd1]
  have hMP0 : Ψ wMP (e2 0) = ![d, 0] := by
    have h := hFL wPP (e2 0); rw [hFL_wPP, hF0, map_neg, LinearMap.neg_apply, hPP1] at h
    exact (eq_of_sub_eq_zero (by rw [sub_eq_add_neg, add_comm]; exact h.symm)).symm
  have hPM1 : Ψ wPM (e2 1) = ![0, -d] := by
    have h := hFR wPP (e2 1); rw [hFR_wPP, map_neg, LinearMap.neg_apply, hPP1] at h
    have h1 : Ψ wPM (e2 1) = -(sl2F.1 *ᵥ ![d, 0]) := (neg_eq_iff_eq_neg.mp h.symm)
    rw [h1]; ext i; fin_cases i <;> simp [sl2F]
  have hMM0 : Ψ wMM (e2 0) = ![0, -d] := by
    have h := hFR wMP (e2 0); rw [hFR_wMP, map_neg, LinearMap.neg_apply, hMP0] at h
    have h1 : Ψ wMM (e2 0) = -(sl2F.1 *ᵥ ![d, 0]) := (neg_eq_iff_eq_neg.mp h.symm)
    rw [h1]; ext i; fin_cases i <;> simp [sl2F]
  have hE0 : (Pi.single (0 : Fin 4) (1 : ℂ)) = (1 / 2 : ℂ) • (wPP + wMM) := by
    ext i; fin_cases i <;> (simp [wPP, wMM]; try norm_num)
  have hE1 : (Pi.single (1 : Fin 4) (1 : ℂ)) = (1 / 2 : ℂ) • (wPM + wMP) := by
    ext i; fin_cases i <;> (simp [wPM, wMP]; try norm_num)
  have hE2 : (Pi.single (2 : Fin 4) (1 : ℂ)) = (I / 2 : ℂ) • (wPM - wMP) := by
    ext i; fin_cases i <;> (simp [wPM, wMP]; try (ring_nf; simp only [Complex.I_sq]; ring))
  have hE3 : (Pi.single (3 : Fin 4) (1 : ℂ)) = (1 / 2 : ℂ) • (wMM - wPP) := by
    ext i; fin_cases i <;> (simp [wPP, wMM]; try norm_num)
  refine ⟨-(d / 2), fun μ α => ?_⟩
  match μ, α with
  | 0, 0 => rw [hE0, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, hzero_PP0, hMM0]
            ext i; fin_cases i <;> (simp [e2, pauliSigmaBar, pauliSigma, etaDiag]; try ring)
  | 0, 1 => rw [hE0, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, hPP1, hzero_MM1]
            ext i; fin_cases i <;> (simp [e2, pauliSigmaBar, pauliSigma, etaDiag]; try ring)
  | 1, 0 => rw [hE1, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, hzero_PM0, hMP0]
            ext i; fin_cases i <;> (simp [e2, pauliSigmaBar, pauliSigma, etaDiag]; try ring)
  | 1, 1 => rw [hE1, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, hPM1, hzero_MP1]
            ext i; fin_cases i <;> (simp [e2, pauliSigmaBar, pauliSigma, etaDiag]; try ring)
  | 2, 0 => rw [hE2, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, hzero_PM0, hMP0]
            ext i; fin_cases i <;> (simp [e2, pauliSigmaBar, pauliSigma, etaDiag]; try ring)
  | 2, 1 => rw [hE2, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, hPM1, hzero_MP1]
            ext i; fin_cases i <;> (simp [e2, pauliSigmaBar, pauliSigma, etaDiag]; try ring)
  | 3, 0 => rw [hE3, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, hMM0, hzero_PP0]
            ext i; fin_cases i <;> (simp [e2, pauliSigmaBar, pauliSigma, etaDiag]; try ring)
  | 3, 1 => rw [hE3, map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply, hzero_MM1, hPP1]
            ext i; fin_cases i <;> (simp [e2, pauliSigmaBar, pauliSigma, etaDiag]; try ring)

end
end SymmetryPhysics.Spacetime.Symmetries
