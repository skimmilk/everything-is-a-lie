/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E6.WeylAndGUT

/-!
# Concrete Compact `E₆` Lie Algebra `e₆^{comp} ⊂ u(27)`: Definition and `su(3)³ ⊕ (3, 3, 3)` Inclusion

Foundational layer for the 78-dimensional compact exceptional Lie algebra `E6LieAlg ⊂ Mat27C`:
1. `TriC` Hermitian form `triHerm`, `triEndMat` algebra and skew-Hermiticity criterion, directional
   cubic derivative `triCubicDeriv`, and symmetric trilinear polarization `triPolar`.
2. `E6LieAlg : Submodule ℝ Mat27C` of skew-Hermitian `27 × 27` matrices annihilating `albertDetC`
   infinitesimally, closed under the commutator `[X, Y] = X * Y - Y * X` and `CompactE6`
   conjugation `g X g⁻¹`, with Ad-invariant Euclidean inner product `e6Inner X Y = -(1/6) Re Tr(X Y)`.
3. Explicit `78 = 24 + 54` trinification parameterization `e6ParamMat (X₁, X₂, X₃, T)` combining
   `su(3)³` and the `(3, 3, 3) ⊕ (3̄, 3̄, 3̄)` cofactor derivations, proved to lie in `E6LieAlg`.
-/

namespace EverythingIsALie.CompactLie.E6Group
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group
open EverythingIsALie.CompactLie.E6 EverythingIsALie.CompactLie.E6GUT
noncomputable section

/-! ### 1. `TriC` Hermitian Form, Cubic Derivative, and Polarization -/

/-- Hermitian inner product on `TriC = M₃(ℂ)³`. -/
def triHerm (M N : TriC) : ℂ :=
  (M.1ᴴ * N.1).trace + (M.2.1ᴴ * N.2.1).trace + (M.2.2ᴴ * N.2.2).trace

lemma triHerm_conj_symm (M N : TriC) : star (triHerm M N) = triHerm N M := by
  have h (A B : Mat3C) : star (Aᴴ * B).trace = (Bᴴ * A).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [triHerm, star_add, h]
lemma dot_vecConj_eq_triHerm (X Y : Vec27C) :
    dotProduct (vecConj X) Y = triHerm (albertToTri X) (albertToTri Y) := by
  have hsq (Z : Vec27C) : dotProduct (vecConj Z) Z = triHerm (albertToTri Z) (albertToTri Z) := albertToTri_herm_sq Z
  have hvc_add (A B : Vec27C) : vecConj (A + B) = vecConj A + vecConj B := funext fun i => by simp [vecConj]
  have hvc_smul (c : ℂ) (A : Vec27C) : vecConj (c • A) = star c • vecConj A := funext fun i => by simp [vecConj]
  have htr_add (A₁ A₂ B₁ B₂ : Mat3C) : ((A₁ + A₂)ᴴ * (B₁ + B₂)).trace =
      (A₁ᴴ * B₁).trace + (A₁ᴴ * B₂).trace + (A₂ᴴ * B₁).trace + (A₂ᴴ * B₂).trace := by
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]; ring
  have htr_smulL (c : ℂ) (A B : Mat3C) : ((c • A)ᴴ * B).trace = star c * (Aᴴ * B).trace := by rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul]; rfl
  have htr_smulR (c : ℂ) (A B : Mat3C) : (Aᴴ * (c • B)).trace = c * (Aᴴ * B).trace := by rw [Matrix.mul_smul, Matrix.trace_smul]; rfl
  have h1 := hsq (X + Y); have h2 := hsq (X + Complex.I • Y); have h3 := hsq X; have h4 := hsq Y
  rw [albertToTri_add] at h1; rw [albertToTri_add, albertToTri_smul] at h2
  simp only [hvc_add, hvc_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    smul_eq_mul, Complex.star_def, Complex.conj_I, triHerm, Prod.fst_add, Prod.snd_add,
    Prod.smul_fst, Prod.smul_snd, htr_add, htr_smulL, htr_smulR] at h1 h2 h3 h4 ⊢
  have ha : dotProduct (vecConj X) Y + dotProduct (vecConj Y) X = triHerm (albertToTri X) (albertToTri Y) + triHerm (albertToTri Y) (albertToTri X) := by
    simp only [triHerm]; linear_combination h1 - h3 - h4
  have hb : Complex.I * (dotProduct (vecConj X) Y - dotProduct (vecConj Y) X) =
      Complex.I * (triHerm (albertToTri X) (albertToTri Y) - triHerm (albertToTri Y) (albertToTri X)) := by
    simp only [triHerm]
    linear_combination h2 - h3 - h4 + (dotProduct (vecConj Y) Y - ((albertToTri Y).1ᴴ * (albertToTri Y).1).trace -
        ((albertToTri Y).2.1ᴴ * (albertToTri Y).2.1).trace - ((albertToTri Y).2.2ᴴ * (albertToTri Y).2.2).trace) * Complex.I_sq
  have hb' := mul_left_cancel₀ Complex.I_ne_zero hb
  simp only [triHerm] at ha hb'; linear_combination (1 / 2 : ℂ) * ha + (1 / 2 : ℂ) * hb'

lemma triEndMat_comp {f g : TriC → TriC}
    (hfA : ∀ M N, f (M + N) = f M + f N) (hfS : ∀ (c : ℂ) M, f (c • M) = c • f M)
    (hgA : ∀ M N, g (M + N) = g M + g N) (hgS : ∀ (c : ℂ) M, g (c • M) = c • g M) :
    triEndMat (f ∘ g) = triEndMat f * triEndMat g :=
  Matrix.ext_of_mulVec_single fun j => by
    rw [← Matrix.mulVec_mulVec,
      triEndMat_mulVec (f ∘ g) (fun M N => by simp [hfA, hgA]) (fun c M => by simp [hfS, hgS]),
      triEndMat_mulVec g hgA hgS, triEndMat_mulVec f hfA hfS, albertToTri_triToAlbert]; rfl

lemma triEndMat_skewHerm_iff {f : TriC → TriC}
    (hadd : ∀ M N, f (M + N) = f M + f N) (hsmul : ∀ (c : ℂ) M, f (c • M) = c • f M) :
    (triEndMat f)ᴴ = -triEndMat f ↔ ∀ M N : TriC, triHerm (f M) N + triHerm M (f N) = 0 := by
  have hmat (X Y : Vec27C) : dotProduct (vecConj (triEndMat f *ᵥ X)) Y =
      dotProduct (vecConj X) ((triEndMat f)ᴴ *ᵥ Y) := by
    simp only [dotProduct, vecConj, Matrix.mulVec, Matrix.conjTranspose_apply, star_sum, star_mul',
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hfeq (X : Vec27C) : f (albertToTri X) = albertToTri (triEndMat f *ᵥ X) := by
    rw [triEndMat_mulVec f hadd hsmul, albertToTri_triToAlbert]
  constructor
  · intro hsk M N
    have h := hmat (triToAlbert M) (triToAlbert N)
    rw [hsk, Matrix.neg_mulVec, dotProduct_neg, dot_vecConj_eq_triHerm, dot_vecConj_eq_triHerm,
      ← hfeq, ← hfeq, albertToTri_triToAlbert, albertToTri_triToAlbert] at h
    linear_combination h
  · intro htr; ext i j
    have h1 := htr (albertToTri (Pi.single i 1)) (albertToTri (Pi.single j 1))
    rw [hfeq, hfeq, ← dot_vecConj_eq_triHerm, ← dot_vecConj_eq_triHerm, hmat] at h1
    have hL (A : Mat27C) : dotProduct (vecConj (Pi.single i (1 : ℂ))) (A *ᵥ Pi.single j 1) = A i j := by
      simp [dotProduct, vecConj, Pi.single_apply]
    rw [hL, hL] at h1; exact eq_neg_of_add_eq_zero_left h1

/-- Freudenthal cubic form in `TriC = M₃(ℂ)³` coordinates: `det A + det B + det C - Tr(A B C)`. -/
def triCubic (M : TriC) : ℂ := M.1.det + M.2.1.det + M.2.2.det - (M.1 * M.2.1 * M.2.2).trace

/-- Directional derivative `d/dt|_{t=0} triCubic (M + t δM)`. -/
def triCubicDeriv (M δM : TriC) : ℂ :=
  ((M.1.adjugate - M.2.1 * M.2.2) * δM.1).trace +
  ((M.2.1.adjugate - M.2.2 * M.1) * δM.2.1).trace +
  ((M.2.2.adjugate - M.1 * M.2.1) * δM.2.2).trace

/-- Symmetric trilinear polarization of `triCubic`. -/
def triPolar (M₁ M₂ M₃ : TriC) : ℂ :=
  triCubic (M₁ + M₂ + M₃) - triCubic (M₁ + M₂) - triCubic (M₂ + M₃) - triCubic (M₃ + M₁) +
    triCubic M₁ + triCubic M₂ + triCubic M₃

lemma triCubic_albertToTri (X : Vec27C) : triCubic (albertToTri X) = albertDetC X := (albertDetC_eq_triCubic X).symm
lemma triCubicDeriv_add_right (M δ₁ δ₂ : TriC) : triCubicDeriv M (δ₁ + δ₂) = triCubicDeriv M δ₁ + triCubicDeriv M δ₂ := by
  simp only [triCubicDeriv, Prod.fst_add, Prod.snd_add, mul_add, Matrix.trace_add]; ring
lemma triCubicDeriv_smul_right (c : ℂ) (M δM : TriC) : triCubicDeriv M (c • δM) = c * triCubicDeriv M δM := by
  simp only [triCubicDeriv, Prod.smul_fst, Prod.smul_snd, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring

lemma det3_add_smul (A B : Mat3C) (s t : ℂ) :
    (s • A + t • B).det =
      s ^ 3 * A.det + s ^ 2 * t * (A.adjugate * B).trace +
      s * t ^ 2 * (B.adjugate * A).trace + t ^ 3 * B.det := by
  simp only [Matrix.det_fin_three, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.adjugate_fin_three, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

lemma triCubic_add_smul (M δM : TriC) (s t : ℂ) :
    triCubic (s • M + t • δM) =
      s ^ 3 * triCubic M + s ^ 2 * t * triCubicDeriv M δM +
      s * t ^ 2 * triCubicDeriv δM M + t ^ 3 * triCubic δM := by
  have htr : ((s • M.1 + t • δM.1) * (s • M.2.1 + t • δM.2.1) * (s • M.2.2 + t • δM.2.2)).trace =
      s ^ 3 * (M.1 * M.2.1 * M.2.2).trace +
      s ^ 2 * t * ((M.2.1 * M.2.2 * δM.1).trace + (M.2.2 * M.1 * δM.2.1).trace + (M.1 * M.2.1 * δM.2.2).trace) +
      s * t ^ 2 * ((δM.2.1 * δM.2.2 * M.1).trace + (δM.2.2 * δM.1 * M.2.1).trace + (δM.1 * δM.2.1 * M.2.2).trace) +
      t ^ 3 * (δM.1 * δM.2.1 * δM.2.2).trace := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    have c1 : (δM.1 * M.2.1 * M.2.2).trace = (M.2.1 * M.2.2 * δM.1).trace := by
      rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
    have c2 : (M.1 * δM.2.1 * M.2.2).trace = (M.2.2 * M.1 * δM.2.1).trace := Matrix.trace_mul_cycle _ _ _
    have c3 : (M.1 * δM.2.1 * δM.2.2).trace = (δM.2.1 * δM.2.2 * M.1).trace := by
      rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
    have c4 : (δM.1 * M.2.1 * δM.2.2).trace = (δM.2.2 * δM.1 * M.2.1).trace := Matrix.trace_mul_cycle _ _ _
    rw [c1, c2, c3, c4]; ring
  simp only [triCubic, triCubicDeriv, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    det3_add_smul, htr, sub_mul, Matrix.trace_sub]; ring

lemma triPolar_symm12 (M₁ M₂ M₃ : TriC) : triPolar M₂ M₁ M₃ = triPolar M₁ M₂ M₃ := by
  simp only [triPolar, add_comm M₂ M₁, add_comm M₃ M₂, add_comm M₁ M₃]; ring

lemma triPolar_symm23 (M₁ M₂ M₃ : TriC) : triPolar M₁ M₃ M₂ = triPolar M₁ M₂ M₃ := by
  simp only [triPolar, add_assoc, add_comm M₃ M₂, add_comm M₂ M₁, add_comm M₃ M₁]; ring

lemma triPolar_diag2 (M δM : TriC) : triPolar M M δM = 2 * triCubicDeriv M δM := by
  unfold triPolar
  have h1 : M + M + δM = (2 : ℂ) • M + (1 : ℂ) • δM := by simp [two_smul]
  have h2 : M + M = (2 : ℂ) • M + (0 : ℂ) • δM := by simp [two_smul]
  have h3 : M + δM = (1 : ℂ) • M + (1 : ℂ) • δM := by simp
  rw [h1, h2, add_comm δM M, h3, triCubic_add_smul, triCubic_add_smul, triCubic_add_smul]; ring

lemma triPolar_add_left (X Y M₂ M₃ : TriC) :
    triPolar (X + Y) M₂ M₃ = triPolar X M₂ M₃ + triPolar Y M₂ M₃ := by
  have hdet (A₁ A₂ B C : Mat3C) :
      ((A₁ + A₂) + B + C).det - ((A₁ + A₂) + B).det - (B + C).det - (C + (A₁ + A₂)).det +
        (A₁ + A₂).det + B.det + C.det =
      ((A₁ + B + C).det - (A₁ + B).det - (B + C).det - (C + A₁).det + A₁.det + B.det + C.det) +
      ((A₂ + B + C).det - (A₂ + B).det - (B + C).det - (C + A₂).det + A₂.det + B.det + C.det) := by
    simp only [Matrix.det_fin_three, Matrix.add_apply]; ring
  have htr :
      (((X + Y + M₂ + M₃).1 * (X + Y + M₂ + M₃).2.1 * (X + Y + M₂ + M₃).2.2).trace -
        ((X + Y + M₂).1 * (X + Y + M₂).2.1 * (X + Y + M₂).2.2).trace -
        ((M₂ + M₃).1 * (M₂ + M₃).2.1 * (M₂ + M₃).2.2).trace -
        ((M₃ + (X + Y)).1 * (M₃ + (X + Y)).2.1 * (M₃ + (X + Y)).2.2).trace +
        ((X + Y).1 * (X + Y).2.1 * (X + Y).2.2).trace + (M₂.1 * M₂.2.1 * M₂.2.2).trace + (M₃.1 * M₃.2.1 * M₃.2.2).trace) =
      (((X + M₂ + M₃).1 * (X + M₂ + M₃).2.1 * (X + M₂ + M₃).2.2).trace -
        ((X + M₂).1 * (X + M₂).2.1 * (X + M₂).2.2).trace -
        ((M₂ + M₃).1 * (M₂ + M₃).2.1 * (M₂ + M₃).2.2).trace -
        ((M₃ + X).1 * (M₃ + X).2.1 * (M₃ + X).2.2).trace +
        (X.1 * X.2.1 * X.2.2).trace + (M₂.1 * M₂.2.1 * M₂.2.2).trace + (M₃.1 * M₃.2.1 * M₃.2.2).trace) +
      (((Y + M₂ + M₃).1 * (Y + M₂ + M₃).2.1 * (Y + M₂ + M₃).2.2).trace -
        ((Y + M₂).1 * (Y + M₂).2.1 * (Y + M₂).2.2).trace -
        ((M₂ + M₃).1 * (M₂ + M₃).2.1 * (M₂ + M₃).2.2).trace -
        ((M₃ + Y).1 * (M₃ + Y).2.1 * (M₃ + Y).2.2).trace +
        (Y.1 * Y.2.1 * Y.2.2).trace + (M₂.1 * M₂.2.1 * M₂.2.2).trace + (M₃.1 * M₃.2.1 * M₃.2.2).trace) := by
    simp only [Prod.fst_add, Prod.snd_add, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]; ring
  simp only [triPolar, triCubic, Prod.fst_add, Prod.snd_add]
  linear_combination hdet X.1 Y.1 M₂.1 M₃.1 + hdet X.2.1 Y.2.1 M₂.2.1 M₃.2.1 + hdet X.2.2 Y.2.2 M₂.2.2 M₃.2.2 - htr

lemma triPolar_add_mid (M₁ X Y M₃ : TriC) : triPolar M₁ (X + Y) M₃ = triPolar M₁ X M₃ + triPolar M₁ Y M₃ := by
  rw [← triPolar_symm12 M₁ (X + Y), triPolar_add_left, triPolar_symm12 M₁ X, triPolar_symm12 M₁ Y]

lemma triPolar_add_right (M₁ M₂ X Y : TriC) : triPolar M₁ M₂ (X + Y) = triPolar M₁ M₂ X + triPolar M₁ M₂ Y := by
  rw [← triPolar_symm23 M₁ M₂ (X + Y), triPolar_add_mid, triPolar_symm23 M₁ M₂ X, triPolar_symm23 M₁ M₂ Y]

lemma triCubicDeriv_eq_zero_iff_polar {f : TriC → TriC} (hadd : ∀ M N, f (M + N) = f M + f N) :
    (∀ M, triCubicDeriv M (f M) = 0) ↔
      (∀ M₁ M₂ M₃, triPolar (f M₁) M₂ M₃ + triPolar M₁ (f M₂) M₃ + triPolar M₁ M₂ (f M₃) = 0) := by
  constructor
  · intro h M₁ M₂ M₃
    have hg (M : TriC) : triPolar M M (f M) = 0 := by rw [triPolar_diag2, h M, mul_zero]
    have hsum : triPolar (M₁ + M₂ + M₃) (M₁ + M₂ + M₃) (f (M₁ + M₂ + M₃)) -
        triPolar (M₁ + M₂) (M₁ + M₂) (f (M₁ + M₂)) - triPolar (M₂ + M₃) (M₂ + M₃) (f (M₂ + M₃)) -
        triPolar (M₃ + M₁) (M₃ + M₁) (f (M₃ + M₁)) +
        triPolar M₁ M₁ (f M₁) + triPolar M₂ M₂ (f M₂) + triPolar M₃ M₃ (f M₃) = 0 := by simp [hg]
    simp only [hadd, triPolar_add_left, triPolar_add_mid, triPolar_add_right] at hsum
    have s1 : triPolar M₂ M₁ (f M₃) = triPolar M₁ M₂ (f M₃) := triPolar_symm12 _ _ _
    have s2 : triPolar M₃ M₁ (f M₂) = triPolar M₁ (f M₂) M₃ := by rw [triPolar_symm12, triPolar_symm23]
    have s3 : triPolar M₁ M₃ (f M₂) = triPolar M₁ (f M₂) M₃ := triPolar_symm23 _ _ _
    have s4 : triPolar M₃ M₂ (f M₁) = triPolar (f M₁) M₂ M₃ := by rw [triPolar_symm12, triPolar_symm23, triPolar_symm12]
    have s5 : triPolar M₂ M₃ (f M₁) = triPolar (f M₁) M₂ M₃ := by rw [triPolar_symm23, triPolar_symm12]
    linear_combination (1 / 2 : ℂ) * (hsum - s1 - s2 - s3 - s4 - s5)
  · intro h M; have hM := h M M M
    have h1 : triPolar (f M) M M = triPolar M M (f M) := by rw [triPolar_symm12, triPolar_symm23]
    have h2 : triPolar M (f M) M = triPolar M M (f M) := triPolar_symm23 _ _ _
    rw [h1, h2, triPolar_diag2] at hM; linear_combination (1 / 6 : ℂ) * hM

/-! ### 2. Concrete Lie Algebra `E6LieAlg ⊂ u(27)`, Commutator, `CompactE6`-Ad, and Inner Product -/

/-- The compact Lie algebra `e₆^{comp} ⊂ u(27)` of skew-Hermitian `27 × 27` matrices annihilating
the Freudenthal cubic form `albertDetC` infinitesimally. -/
def E6LieAlg : Submodule ℝ Mat27C where
  carrier := { X | Xᴴ = -X ∧ ∀ v : Vec27C, triCubicDeriv (albertToTri v) (albertToTri (X *ᵥ v)) = 0 }
  zero_mem' := ⟨by simp, fun v => by
    have h0 : albertToTri 0 = (0 : ℂ) • albertToTri 0 := by rw [← albertToTri_smul, zero_smul]
    rw [Matrix.zero_mulVec, h0, triCubicDeriv_smul_right, zero_mul]⟩
  add_mem' {X Y} hX hY := ⟨by rw [Matrix.conjTranspose_add, hX.1, hY.1, neg_add], fun v => by
    rw [Matrix.add_mulVec, albertToTri_add, triCubicDeriv_add_right, hX.2 v, hY.2 v, add_zero]⟩
  smul_mem' r {X} hX := ⟨by
    change ((r : ℂ) • X)ᴴ = -((r : ℂ) • X); rw [Matrix.conjTranspose_smul, hX.1]; simp,
    fun v => by
      change triCubicDeriv (albertToTri v) (albertToTri (((r : ℂ) • X) *ᵥ v)) = 0
      rw [Matrix.smul_mulVec, albertToTri_smul, triCubicDeriv_smul_right, hX.2 v, mul_zero]⟩

/-- Conjugate a `Mat27C` into an endomorphism of `TriC`. -/
def matToTriOp (X : Mat27C) (M : TriC) : TriC := albertToTri (X *ᵥ triToAlbert M)
lemma matToTriOp_add (X : Mat27C) (M N : TriC) : matToTriOp X (M + N) = matToTriOp X M + matToTriOp X N := by
  simp only [matToTriOp, triToAlbert_add, Matrix.mulVec_add, albertToTri_add]
lemma matToTriOp_smul (X : Mat27C) (c : ℂ) (M : TriC) : matToTriOp X (c • M) = c • matToTriOp X M := by
  simp only [matToTriOp, triToAlbert_smul, Matrix.mulVec_smul, albertToTri_smul]
lemma matToTriOp_mul (X Y : Mat27C) (M : TriC) : matToTriOp (X * Y) M = matToTriOp X (matToTriOp Y M) := by
  simp only [matToTriOp, triToAlbert_albertToTri, Matrix.mulVec_mulVec]
lemma matToTriOp_sub (X Y : Mat27C) (M : TriC) : matToTriOp (X - Y) M = matToTriOp X M - matToTriOp Y M :=
  eq_sub_of_add_eq (by simp only [matToTriOp, ← albertToTri_add, ← Matrix.add_mulVec, sub_add_cancel])

lemma mem_E6LieAlg_iff_tri (X : Mat27C) :
    X ∈ E6LieAlg ↔ Xᴴ = -X ∧ ∀ M : TriC, triCubicDeriv M (matToTriOp X M) = 0 := by
  refine and_congr_right fun _ => ⟨fun h M => ?_, fun h v => ?_⟩
  · simpa [matToTriOp, albertToTri_triToAlbert] using h (triToAlbert M)
  · simpa [matToTriOp, triToAlbert_albertToTri] using h (albertToTri v)

/-- `E6LieAlg` is closed under the matrix commutator `[X, Y] = X * Y - Y * X`. -/
theorem e6LieAlg_bracket_mem {X Y : Mat27C} (hX : X ∈ E6LieAlg) (hY : Y ∈ E6LieAlg) :
    X * Y - Y * X ∈ E6LieAlg := by
  rw [mem_E6LieAlg_iff_tri] at hX hY ⊢
  refine ⟨by rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hX.1, hY.1]; simp, ?_⟩
  have hpX := (triCubicDeriv_eq_zero_iff_polar (matToTriOp_add X)).mp hX.2
  have hpY := (triCubicDeriv_eq_zero_iff_polar (matToTriOp_add Y)).mp hY.2
  refine (triCubicDeriv_eq_zero_iff_polar (matToTriOp_add (X * Y - Y * X))).mpr fun M₁ M₂ M₃ => ?_
  have hsub (A B C D : TriC) : triPolar (A - B) C D = triPolar A C D - triPolar B C D := by
    have := triPolar_add_left (A - B) B C D; rw [sub_add_cancel] at this; exact eq_sub_of_add_eq this.symm
  have h1 : triPolar (matToTriOp (X * Y - Y * X) M₁) M₂ M₃ =
      triPolar (matToTriOp X (matToTriOp Y M₁)) M₂ M₃ - triPolar (matToTriOp Y (matToTriOp X M₁)) M₂ M₃ := by
    rw [matToTriOp_sub, matToTriOp_mul, matToTriOp_mul, hsub]
  have h2 : triPolar M₁ (matToTriOp (X * Y - Y * X) M₂) M₃ =
      triPolar M₁ (matToTriOp X (matToTriOp Y M₂)) M₃ - triPolar M₁ (matToTriOp Y (matToTriOp X M₂)) M₃ := by
    rw [← triPolar_symm12 M₁ (matToTriOp (X * Y - Y * X) M₂), ← triPolar_symm12 M₁ (matToTriOp X (matToTriOp Y M₂)),
      ← triPolar_symm12 M₁ (matToTriOp Y (matToTriOp X M₂)), matToTriOp_sub, matToTriOp_mul, matToTriOp_mul, hsub]
  have h3 : triPolar M₁ M₂ (matToTriOp (X * Y - Y * X) M₃) =
      triPolar M₁ M₂ (matToTriOp X (matToTriOp Y M₃)) - triPolar M₁ M₂ (matToTriOp Y (matToTriOp X M₃)) := by
    rw [← triPolar_symm23 M₁ M₂ (matToTriOp (X * Y - Y * X) M₃), ← triPolar_symm12 M₁,
      ← triPolar_symm23 M₁ M₂ (matToTriOp X (matToTriOp Y M₃)), ← triPolar_symm12 M₁,
      ← triPolar_symm23 M₁ M₂ (matToTriOp Y (matToTriOp X M₃)), ← triPolar_symm12 M₁,
      matToTriOp_sub, matToTriOp_mul, matToTriOp_mul, hsub]
  rw [h1, h2, h3]
  linear_combination hpX (matToTriOp Y M₁) M₂ M₃ + hpX M₁ (matToTriOp Y M₂) M₃ + hpX M₁ M₂ (matToTriOp Y M₃)
    - hpY (matToTriOp X M₁) M₂ M₃ - hpY M₁ (matToTriOp X M₂) M₃ - hpY M₁ M₂ (matToTriOp X M₃)

/-- `E6LieAlg` is invariant under `CompactE6` adjoint conjugation `g X g⁻¹`. -/
theorem e6LieAlg_conj_mem (g : CompactE6) {X : Mat27C} (hX : X ∈ E6LieAlg) :
    g.1.1 * X * g.1.1ᴴ ∈ E6LieAlg := by
  rw [mem_E6LieAlg_iff_tri] at hX ⊢
  refine ⟨by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hX.1]; simp [Matrix.mul_assoc], ?_⟩
  have hg_cub (M : TriC) : triCubic (matToTriOp g.1.1 M) = triCubic M := by
    rw [matToTriOp, triCubic_albertToTri, g.2, ← triCubic_albertToTri, albertToTri_triToAlbert]
  have hg_pol (M₁ M₂ M₃ : TriC) : triPolar (matToTriOp g.1.1 M₁) (matToTriOp g.1.1 M₂) (matToTriOp g.1.1 M₃) =
      triPolar M₁ M₂ M₃ := by simp only [triPolar, ← matToTriOp_add, hg_cub]
  intro M
  have h1 : triPolar M M (matToTriOp (g.1.1 * X * g.1.1ᴴ) M) =
      triPolar (matToTriOp g.1.1ᴴ M) (matToTriOp g.1.1ᴴ M) (matToTriOp X (matToTriOp g.1.1ᴴ M)) := by
    rw [← hg_pol (matToTriOp g.1.1ᴴ M) (matToTriOp g.1.1ᴴ M) (matToTriOp X (matToTriOp g.1.1ᴴ M)),
      ← matToTriOp_mul g.1.1 g.1.1ᴴ, ← matToTriOp_mul g.1.1 X, ← matToTriOp_mul (g.1.1 * X) g.1.1ᴴ,
      unit_mul_h g.1, show matToTriOp 1 M = M by simp [matToTriOp, albertToTri_triToAlbert]]
  rw [triPolar_diag2, triPolar_diag2, hX.2] at h1
  linear_combination (1 / 2 : ℂ) * h1

/-- Lie bracket `[X, Y] = X Y - Y X`, `CompactE6` adjoint action, and Euclidean inner product. -/
def e6Bracket (X Y : E6LieAlg) : E6LieAlg := ⟨X.1 * Y.1 - Y.1 * X.1, e6LieAlg_bracket_mem X.2 Y.2⟩
def e6Ad (g : CompactE6) (X : E6LieAlg) : E6LieAlg := ⟨g.1.1 * X.1 * g.1.1ᴴ, e6LieAlg_conj_mem g X.2⟩
def e6Inner (X Y : Mat27C) : ℝ := -((1 : ℝ) / 6) * (X * Y).trace.re

lemma e6Inner_comm (X Y : Mat27C) : e6Inner X Y = e6Inner Y X := by
  rw [e6Inner, e6Inner, Matrix.trace_mul_comm]

lemma e6Inner_conj (g : CompactE6) (X Y : Mat27C) :
    e6Inner (g.1.1 * X * g.1.1ᴴ) (g.1.1 * Y * g.1.1ᴴ) = e6Inner X Y := by
  simp only [e6Inner]
  have hmul : (g.1.1 * X * g.1.1ᴴ) * (g.1.1 * Y * g.1.1ᴴ) = g.1.1 * (X * Y) * g.1.1ᴴ := by
    calc (g.1.1 * X * g.1.1ᴴ) * (g.1.1 * Y * g.1.1ᴴ)
        = g.1.1 * X * (g.1.1ᴴ * g.1.1) * Y * g.1.1ᴴ := by simp only [Matrix.mul_assoc]
      _ = g.1.1 * (X * Y) * g.1.1ᴴ := by rw [unit_h_mul g.1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hmul, Matrix.trace_mul_cycle, unit_h_mul g.1, Matrix.one_mul]

lemma e6Inner_bracket_skew (X Y Z : Mat27C) :
    e6Inner (X * Y - Y * X) Z = -e6Inner Y (X * Z - Z * X) := by
  simp only [e6Inner, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  have h1 : (X * Y * Z).trace = (Y * (Z * X)).trace := by
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle, Matrix.mul_assoc]
  have h2 : (Y * X * Z).trace = (Y * (X * Z)).trace := by rw [Matrix.mul_assoc]
  rw [h1, h2]; ring

/-! ### 3. Explicit `78 = 24 + 54` Trinification Parameterization (`su(3)³ ⊕ (3, 3, 3)`) -/

/-- Real 8-dimensional Lie algebra `su(3)` of traceless skew-Hermitian `3 × 3` matrices. -/
def su3Submodule : Submodule ℝ Mat3C where
  carrier := { X | Xᴴ = -X ∧ X.trace = 0 }
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' {X Y} hX hY := ⟨by rw [Matrix.conjTranspose_add, hX.1, hY.1, neg_add], by rw [Matrix.trace_add, hX.2, hY.2, add_zero]⟩
  smul_mem' r {X} hX := ⟨by change ((r : ℂ) • X)ᴴ = -((r : ℂ) • X); rw [Matrix.conjTranspose_smul, hX.1]; simp,
    by change ((r : ℂ) • X).trace = 0; rw [Matrix.trace_smul, hX.2, smul_zero]⟩

/-- Integer and complex Levi-Civita symbol `ε_{i j k}` on `Fin 3`. -/
def triEpsZ (i j k : Fin 3) : ℤ :=
  match i.1, j.1, k.1 with
  | 0, 1, 2 | 1, 2, 0 | 2, 0, 1 => 1
  | 0, 2, 1 | 2, 1, 0 | 1, 0, 2 => -1
  | _, _, _ => 0
def triEps (i j k : Fin 3) : ℂ := (triEpsZ i j k : ℂ)

lemma triEpsZ_cycle (i j k : Fin 3) : triEpsZ j k i = triEpsZ i j k := by fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
lemma triEpsZ_swap12 (i j k : Fin 3) : triEpsZ j i k = -triEpsZ i j k := by fin_cases i <;> fin_cases j <;> fin_cases k <;> rfl
lemma triEps_star (i j k : Fin 3) : star (triEps i j k) = triEps i j k := by simp [triEps]
lemma triEps_cycle (i j k : Fin 3) : triEps j k i = triEps i j k := by rw [triEps, triEps, triEpsZ_cycle]
lemma triEps_swap12 (i j k : Fin 3) : triEps j i k = -triEps i j k := by rw [triEps, triEps, triEpsZ_swap12, Int.cast_neg]
lemma triEps_contract (a b c d : Fin 3) :
    ∑ k : Fin 3, triEps k a b * triEps k c d =
      (if a = c ∧ b = d then (1 : ℂ) else 0) - (if a = d ∧ b = c then 1 else 0) := by
  have hz : ∑ k : Fin 3, triEpsZ k a b * triEpsZ k c d =
      (if a = c ∧ b = d then (1 : ℤ) else 0) - (if a = d ∧ b = c then 1 else 0) := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> decide
  simpa [triEps] using congrArg (Int.cast : ℤ → ℂ) hz

abbrev TriTensor := Fin 3 → Fin 3 → Fin 3 → ℂ

def su3TriMap (X₁ X₂ X₃ : Mat3C) (M : TriC) : TriC :=
  (X₁ * M.1 - M.1 * X₂, X₂ * M.2.1 - M.2.1 * X₃, X₃ * M.2.2 - M.2.2 * X₁)

def triTensorL (T : TriTensor) (M : TriC) : TriC :=
  (Matrix.of fun i j => ∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3, triEps j a b * T i a k * M.2.1 b k,
   Matrix.of fun i j => ∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3, triEps j a b * T k i a * M.2.2 b k,
   Matrix.of fun i j => ∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3, triEps j a b * T a k i * M.1 b k)

def triTensorH (T : TriTensor) (M : TriC) : TriC :=
  (Matrix.of fun i j => ∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3, triEps b a i * star (T a j k) * M.2.2 k b,
   Matrix.of fun i j => ∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3, triEps b a i * star (T k a j) * M.1 k b,
   Matrix.of fun i j => ∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3, triEps b a i * star (T j k a) * M.2.1 k b)

def triTensorMap (T : TriTensor) (M : TriC) : TriC := triTensorL T M - triTensorH T M
def e6ParamTri (X₁ X₂ X₃ : Mat3C) (T : TriTensor) (M : TriC) : TriC := su3TriMap X₁ X₂ X₃ M + triTensorMap T M
def e6ParamMat (X₁ X₂ X₃ : Mat3C) (T : TriTensor) : Mat27C := triEndMat (e6ParamTri X₁ X₂ X₃ T)

lemma e6ParamTri_add (X₁ X₂ X₃ : Mat3C) (T : TriTensor) (M N : TriC) :
    e6ParamTri X₁ X₂ X₃ T (M + N) = e6ParamTri X₁ X₂ X₃ T M + e6ParamTri X₁ X₂ X₃ T N := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    (ext i j; simp only [e6ParamTri, su3TriMap, triTensorMap, triTensorL, triTensorH, Prod.fst_add,
      Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply,
      Matrix.add_mul, mul_add, Finset.sum_add_distrib]; ring)

lemma e6ParamTri_smul (X₁ X₂ X₃ : Mat3C) (T : TriTensor) (c : ℂ) (M : TriC) :
    e6ParamTri X₁ X₂ X₃ T (c • M) = c • e6ParamTri X₁ X₂ X₃ T M := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    (ext i j; simp only [e6ParamTri, su3TriMap, triTensorMap, triTensorL, triTensorH, Prod.fst_add,
      Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.mul_smul, Matrix.smul_mul,
      smul_eq_mul, mul_add, mul_sub, Finset.mul_sum]; congr 1; congr 1 <;>
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)

lemma triHerm_tensor_adj (A B : Mat3C) (fT : TriTensor) :
    ((Matrix.of fun i j => ∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3, triEps j a b * fT i a k * A b k)ᴴ * B).trace =
    (Aᴴ * Matrix.of fun i j => ∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3, triEps b a i * star (fT k a j) * B k b).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, star_sum, star_mul', triEps_star, Finset.sum_mul, Finset.mul_sum]
  calc ∑ j : Fin 3, ∑ i : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3,
          triEps j a b * star (fT i a k) * star (A b k) * B i j
      = ∑ j : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3, ∑ i : Fin 3,
          triEps j a b * star (fT i a k) * star (A b k) * B i j :=
        Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3, ∑ i : Fin 3,
          triEps j a b * star (fT i a k) * star (A b k) * B i j := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ k : Fin 3, ∑ b : Fin 3, ∑ a : Fin 3, ∑ j : Fin 3, ∑ i : Fin 3,
          triEps j a b * star (fT i a k) * star (A b k) * B i j := by
        rw [Finset.sum_comm]; conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
    _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private lemma adjugate_triTensorL_eq (A B : Mat3C) (T : TriTensor) :
    (A.adjugate * Matrix.of fun i j => ∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3, triEps j a b * T i a k * B b k).trace =
    (A * B * Matrix.of fun i j => ∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3, triEps j a b * T a k i * A b k).trace := by
  have hadj (j i : Fin 3) : A.adjugate j i =
      ((1 : ℂ) / 2) * ∑ p₁ : Fin 3, ∑ q₁ : Fin 3, ∑ p₂ : Fin 3, ∑ q₂ : Fin 3,
        triEps i p₁ q₁ * triEps j p₂ q₂ * A p₁ p₂ * A q₁ q₂ := by
    fin_cases j <;> fin_cases i <;>
      (simp only [Matrix.adjugate_fin_three, Matrix.of_apply, Fin.sum_univ_three, triEps, triEpsZ]; norm_num; ring)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
  have hstep (i a b k : Fin 3) :
      ∑ j : Fin 3, (((1 : ℂ) / 2) * ∑ p₁ : Fin 3, ∑ q₁ : Fin 3, ∑ p₂ : Fin 3, ∑ q₂ : Fin 3,
        triEps i p₁ q₁ * triEps j p₂ q₂ * A p₁ p₂ * A q₁ q₂) * (triEps j a b * T i a k * B b k) =
      ∑ p₁ : Fin 3, ∑ q₁ : Fin 3, triEps i p₁ q₁ * A p₁ a * A q₁ b * T i a k * B b k := by
    have hpull : ∑ j : Fin 3, (((1 : ℂ) / 2) * ∑ p₁ : Fin 3, ∑ q₁ : Fin 3, ∑ p₂ : Fin 3, ∑ q₂ : Fin 3,
          triEps i p₁ q₁ * triEps j p₂ q₂ * A p₁ p₂ * A q₁ q₂) * (triEps j a b * T i a k * B b k) =
        ((1 : ℂ) / 2) * ∑ p₁ : Fin 3, ∑ q₁ : Fin 3, ∑ p₂ : Fin 3, ∑ q₂ : Fin 3,
          (∑ j : Fin 3, triEps j p₂ q₂ * triEps j a b) * (triEps i p₁ q₁ * A p₁ p₂ * A q₁ q₂ * T i a k * B b k) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hpull]; simp_rw [triEps_contract]
    have hterm (p₁ q₁ : Fin 3) :
        ∑ p₂ : Fin 3, ∑ q₂ : Fin 3,
          ((if p₂ = a ∧ q₂ = b then (1 : ℂ) else 0) - (if p₂ = b ∧ q₂ = a then 1 else 0)) *
            (triEps i p₁ q₁ * A p₁ p₂ * A q₁ q₂ * T i a k * B b k) =
        triEps i p₁ q₁ * A p₁ a * A q₁ b * T i a k * B b k -
          triEps i p₁ q₁ * A p₁ b * A q₁ a * T i a k * B b k := by
      simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul]
      have h1 : ∑ p₂ : Fin 3, ∑ q₂ : Fin 3, (if p₂ = a ∧ q₂ = b then triEps i p₁ q₁ * A p₁ p₂ * A q₁ q₂ * T i a k * B b k else 0) =
          triEps i p₁ q₁ * A p₁ a * A q₁ b * T i a k * B b k := by
        rw [Finset.sum_eq_single a (fun _ _ h => Finset.sum_eq_zero fun _ _ => by simp [h]) (fun h => (h (Finset.mem_univ _)).elim),
          Finset.sum_eq_single b (fun _ _ h => by simp [h]) (fun h => (h (Finset.mem_univ _)).elim)]; simp
      have h2 : ∑ p₂ : Fin 3, ∑ q₂ : Fin 3, (if p₂ = b ∧ q₂ = a then triEps i p₁ q₁ * A p₁ p₂ * A q₁ q₂ * T i a k * B b k else 0) =
          triEps i p₁ q₁ * A p₁ b * A q₁ a * T i a k * B b k := by
        rw [Finset.sum_eq_single b (fun _ _ h => Finset.sum_eq_zero fun _ _ => by simp [h]) (fun h => (h (Finset.mem_univ _)).elim),
          Finset.sum_eq_single a (fun _ _ h => by simp [h]) (fun h => (h (Finset.mem_univ _)).elim)]; simp
      rw [h1, h2]
    simp_rw [hterm, Finset.sum_sub_distrib]
    have hsw : ∑ p₁ : Fin 3, ∑ q₁ : Fin 3, triEps i p₁ q₁ * A p₁ b * A q₁ a * T i a k * B b k =
        -(∑ p₁ : Fin 3, ∑ q₁ : Fin 3, triEps i p₁ q₁ * A p₁ a * A q₁ b * T i a k * B b k) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p₁ _ => ?_; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q₁ _ => ?_
      rw [show triEps i q₁ p₁ = -triEps i p₁ q₁ by rw [← triEps_cycle i q₁ p₁, triEps_swap12, triEps_cycle]]; ring
    rw [hsw]; ring
  have hL : ∑ j : Fin 3, ∑ i : Fin 3, A.adjugate j i *
        (∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3, triEps j a b * T i a k * B b k) =
      ∑ i : Fin 3, ∑ p₁ : Fin 3, ∑ q₁ : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3,
        triEps i p₁ q₁ * A p₁ a * A q₁ b * T i a k * B b k := by
    simp_rw [hadj]
    calc _ = ∑ i : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3, ∑ j : Fin 3,
            (((1 : ℂ) / 2) * ∑ p₁ : Fin 3, ∑ q₁ : Fin 3, ∑ p₂ : Fin 3, ∑ q₂ : Fin 3,
              triEps i p₁ q₁ * triEps j p₂ q₂ * A p₁ p₂ * A q₁ q₂) * (triEps j a b * T i a k * B b k) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
          simp only [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ i : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3, ∑ p₁ : Fin 3, ∑ q₁ : Fin 3,
            triEps i p₁ q₁ * A p₁ a * A q₁ b * T i a k * B b k :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => hstep i a b k
      _ = ∑ i : Fin 3, ∑ p₁ : Fin 3, ∑ q₁ : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3,
            triEps i p₁ q₁ * A p₁ a * A q₁ b * T i a k * B b k := by
          refine Finset.sum_congr rfl fun _ _ => ?_
          calc ∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3, ∑ p₁ : Fin 3, ∑ q₁ : Fin 3,
                  triEps _ p₁ q₁ * A p₁ a * A q₁ b * T _ a k * B b k
              = ∑ a : Fin 3, ∑ b : Fin 3, ∑ p₁ : Fin 3, ∑ q₁ : Fin 3, ∑ k : Fin 3,
                  triEps _ p₁ q₁ * A p₁ a * A q₁ b * T _ a k * B b k :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
                  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ a : Fin 3, ∑ p₁ : Fin 3, ∑ q₁ : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3,
                  triEps _ p₁ q₁ * A p₁ a * A q₁ b * T _ a k * B b k :=
                Finset.sum_congr rfl fun _ _ => by
                  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = _ := by
                rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hL]; symm
  calc ∑ q₁ : Fin 3, ∑ k : Fin 3, (∑ b : Fin 3, A q₁ b * B b k) *
          (∑ i : Fin 3, ∑ p₁ : Fin 3, ∑ a : Fin 3, triEps q₁ i p₁ * T i a k * A p₁ a)
      = ∑ q₁ : Fin 3, ∑ k : Fin 3, ∑ i : Fin 3, ∑ p₁ : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3,
          triEps q₁ i p₁ * A p₁ a * A q₁ b * T i a k * B b k := by
        simp only [Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ q₁ : Fin 3, ∑ i : Fin 3, ∑ p₁ : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3,
          triEps q₁ i p₁ * A p₁ a * A q₁ b * T i a k * B b k :=
        Finset.sum_congr rfl fun _ _ => by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => by
              rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i : Fin 3, ∑ p₁ : Fin 3, ∑ q₁ : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3,
          triEps q₁ i p₁ * A p₁ a * A q₁ b * T i a k * B b k := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p₁ _ =>
        Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [triEps_cycle q₁ i p₁]

private lemma adjugate_triTensorH_eq (A C : Mat3C) (T : TriTensor) :
    (A.adjugate * Matrix.of fun i j => ∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3, triEps b a i * star (T a j k) * C k b).trace =
    (C * A * Matrix.of fun i j => ∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3, triEps b a i * star (T k a j) * A k b).trace := by
  let S : TriTensor := fun i j k => star (T j i k)
  let M₁ : Mat3C := Matrix.of fun i j => ∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3, triEps b a i * star (T a j k) * C k b
  let M₂ : Mat3C := Matrix.of fun i j => ∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3, triEps b a i * star (T k a j) * A k b
  have h := adjugate_triTensorL_eq Aᵀ Cᵀ S
  have h1 : (Matrix.of fun i j => ∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3, triEps j a b * S i a k * Cᵀ b k) = -M₁ᵀ := by
    ext i j; simp only [M₁, Matrix.neg_apply, Matrix.transpose_apply, Matrix.of_apply, S, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => ?_
    rw [show triEps j a b = -triEps b a j by rw [← triEps_cycle b a j, triEps_swap12, ← triEps_cycle]]; ring
  have h2 : (Matrix.of fun i j => ∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3, triEps j a b * S a k i * Aᵀ b k) = -M₂ᵀ := by
    ext i j; simp only [M₂, Matrix.neg_apply, Matrix.transpose_apply, Matrix.of_apply, S, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => ?_
    rw [show triEps j a b = -triEps b a j by rw [← triEps_cycle b a j, triEps_swap12, ← triEps_cycle]]; ring
  rw [h1, h2, ← Matrix.adjugate_transpose, Matrix.mul_neg, Matrix.trace_neg, ← Matrix.transpose_mul,
    Matrix.trace_transpose, Matrix.trace_mul_comm M₁ A.adjugate, ← Matrix.transpose_mul C A,
    Matrix.mul_neg, Matrix.trace_neg, ← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.trace_mul_comm M₂] at h
  exact neg_injective h

/-- Every `e6ParamMat X₁ X₂ X₃ T` with `X₁, X₂, X₃ ∈ su(3)` lies in `E6LieAlg`. -/
theorem e6ParamMat_mem_E6LieAlg {X₁ X₂ X₃ : Mat3C}
    (h1 : X₁ ∈ su3Submodule) (h2 : X₂ ∈ su3Submodule) (h3 : X₃ ∈ su3Submodule) (T : TriTensor) :
    e6ParamMat X₁ X₂ X₃ T ∈ E6LieAlg := by
  rw [mem_E6LieAlg_iff_tri]
  have hsk : (e6ParamMat X₁ X₂ X₃ T)ᴴ = -e6ParamMat X₁ X₂ X₃ T := by
    rw [e6ParamMat, triEndMat_skewHerm_iff (e6ParamTri_add X₁ X₂ X₃ T) (e6ParamTri_smul X₁ X₂ X₃ T)]
    intro M N
    have hsu (P Q : Mat3C) (hP : Pᴴ = -P) (hQ : Qᴴ = -Q) (A B : Mat3C) :
        ((P * A - A * Q)ᴴ * B).trace + (Aᴴ * (P * B - B * Q)).trace = 0 := by
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hP, hQ, Matrix.neg_mul,
        Matrix.mul_neg, sub_neg_eq_add, Matrix.mul_sub, Matrix.add_mul,
        Matrix.trace_add, Matrix.trace_sub, Matrix.trace_neg]
      have hQ1 : (Q * Aᴴ * B).trace = (Aᴴ * (B * Q)).trace := by
        rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle, Matrix.mul_assoc]
      rw [Matrix.mul_assoc Aᴴ P B, hQ1]; ring
    have hLH (U V : TriC) : triHerm (triTensorL T U) V = triHerm U (triTensorH T V) := by
      simp only [triHerm, triTensorL, triTensorH]
      rw [triHerm_tensor_adj U.2.1 V.1 T, triHerm_tensor_adj U.2.2 V.2.1 (fun i a k => T k i a),
        triHerm_tensor_adj U.1 V.2.2 (fun i a k => T a k i)]; ring
    have hHL (U V : TriC) : triHerm (triTensorH T U) V = triHerm U (triTensorL T V) := by
      rw [← triHerm_conj_symm V, ← hLH V U, triHerm_conj_symm]
    have hTsk : triHerm (triTensorMap T M) N + triHerm M (triTensorMap T N) = 0 := by
      simp only [triTensorMap, triHerm, Prod.fst_sub, Prod.snd_sub, Matrix.conjTranspose_sub,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub]
      have h1 := hLH M N; have h2 := hHL M N; simp only [triHerm] at h1 h2; linear_combination h1 - h2
    simp only [e6ParamTri, su3TriMap, triHerm, Prod.fst_add, Prod.snd_add, Matrix.conjTranspose_add,
      Matrix.add_mul, Matrix.mul_add, Matrix.trace_add] at hTsk ⊢
    linear_combination hsu X₁ X₂ h1.1 h2.1 M.1 N.1 + hsu X₂ X₃ h2.1 h3.1 M.2.1 N.2.1 +
      hsu X₃ X₁ h3.1 h1.1 M.2.2 N.2.2 + hTsk
  refine ⟨hsk, fun M => ?_⟩
  have hop : matToTriOp (e6ParamMat X₁ X₂ X₃ T) M = e6ParamTri X₁ X₂ X₃ T M := by
    rw [matToTriOp, e6ParamMat, triEndMat_mulVec _ (e6ParamTri_add X₁ X₂ X₃ T) (e6ParamTri_smul X₁ X₂ X₃ T),
      albertToTri_triToAlbert, albertToTri_triToAlbert]
  rw [hop, e6ParamTri, triCubicDeriv_add_right]
  have hsu0 : triCubicDeriv M (su3TriMap X₁ X₂ X₃ M) = 0 := by
    have hadj (A P Q : Mat3C) (hP : P.trace = 0) (hQ : Q.trace = 0) :
        (A.adjugate * (P * A - A * Q)).trace = 0 := by
      rw [Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc, Matrix.trace_mul_cycle,
        Matrix.mul_adjugate, ← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.one_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_smul, hP, hQ]; simp
    simp only [triCubicDeriv, su3TriMap, Matrix.sub_mul, Matrix.trace_sub,
      hadj M.1 X₁ X₂ h1.2 h2.2, hadj M.2.1 X₂ X₃ h2.2 h3.2, hadj M.2.2 X₃ X₁ h3.2 h1.2, zero_sub]
    simp only [Matrix.mul_sub, Matrix.trace_sub]
    have t1 : (M.2.1 * M.2.2 * (X₁ * M.1)).trace = (M.1 * M.2.1 * (M.2.2 * X₁)).trace := by
      rw [← Matrix.mul_assoc (M.2.1 * M.2.2), Matrix.trace_mul_comm _ M.1, Matrix.mul_assoc, Matrix.mul_assoc]
    have t2 : (M.2.2 * M.1 * (X₂ * M.2.1)).trace = (M.2.1 * M.2.2 * (M.1 * X₂)).trace := by
      rw [← Matrix.mul_assoc (M.2.2 * M.1), Matrix.trace_mul_comm _ M.2.1, Matrix.mul_assoc, Matrix.mul_assoc]
    have t3 : (M.1 * M.2.1 * (X₃ * M.2.2)).trace = (M.2.2 * M.1 * (M.2.1 * X₃)).trace := by
      rw [← Matrix.mul_assoc (M.1 * M.2.1), Matrix.trace_mul_comm _ M.2.2, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [t1, t2, t3]; ring
  have hL0 : triCubicDeriv M (triTensorL T M) = 0 := by
    simp only [triCubicDeriv, Matrix.sub_mul, Matrix.trace_sub]
    have e1 := adjugate_triTensorL_eq M.1 M.2.1 T
    have e2 := adjugate_triTensorL_eq M.2.1 M.2.2 (fun i j k => T k i j)
    have e3 := adjugate_triTensorL_eq M.2.2 M.1 (fun i j k => T j k i)
    dsimp only [triTensorL]; linear_combination e1 + e2 + e3
  have hH0 : triCubicDeriv M (triTensorH T M) = 0 := by
    simp only [triCubicDeriv, Matrix.sub_mul, Matrix.trace_sub]
    have e1 := adjugate_triTensorH_eq M.1 M.2.2 T
    have e2 := adjugate_triTensorH_eq M.2.1 M.1 (fun i j k => T k i j)
    have e3 := adjugate_triTensorH_eq M.2.2 M.2.1 (fun i j k => T j k i)
    dsimp only [triTensorH]; linear_combination e1 + e2 + e3
  have hsub0 : triCubicDeriv M (triTensorMap T M) = 0 := by
    have h := triCubicDeriv_add_right M (triTensorMap T M) (triTensorH T M)
    rw [triTensorMap, sub_add_cancel, hL0, hH0, add_zero] at h; exact h.symm
  rw [hsu0, hsub0, add_zero]

end
end EverythingIsALie.CompactLie.E6Group
