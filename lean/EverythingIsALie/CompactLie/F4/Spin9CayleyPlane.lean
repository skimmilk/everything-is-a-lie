/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.F4.JordanGroup

/-!
# Cayley Projective Plane `𝕆ℙ²` and `Spin(9) = Stab_{F₄}(E₀) ⊂ F₄` (`26 = 1 ⊕ 9 ⊕ 16`)

Builds on `CompactF4JordanBase` and `CompactF4JordanGroup` to establish:
1. The **octonionic (Cayley) projective plane** `CayleyPlane = {P ∈ J₃(𝕆) | P ∘ P = P, Tr(P) = 1}`,
   the `CompactF4` action on `CayleyPlane`, transitivity of `s3ToF4` on `{E₀, E₁, E₂}`, non-vacuity
   and sanity witnesses, and the stabilizer `f4StabE0 = {g ∈ CompactF4 | g · E₀ = E₀}` (`Spin(9)`).
2. The exact orthogonal **Peirce decomposition** of `J₃⁰(𝕆) ≅ ℝ²⁶` under `f4StabE0` into
   `1 ⊕ 9 ⊕ 16` (`ℝ · (2 E₀ - E₁ - E₂) ⊕ J₂⁰(𝕆) ⊕ (𝕆_y ⊕ 𝕆_z)`), concrete homomorphisms
   `j2ToO9 : f4StabE0 →* O(9)` and `spin16ToO16 : f4StabE0 →* O(16)`, exact branching trace
   identities on `f4TorusSO8`, and the proof via the octonion right nucleus that
   `ker(j2ToO9) = {1, f4Sigma1}` has exact order `2` (`Spin(9) → SO(9)` double cover).
-/

namespace EverythingIsALie.CompactLie.F4Weyl
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group EverythingIsALie.CompactLie.F4Group
noncomputable section

@[simp] lemma toAlbert_zero : toAlbert (0 : Vec27R) = (0, 0, 0, 0) := rfl

/-! ### 1. Cayley Projective Plane `𝕆ℙ²` and `Spin(9)` Stabilizer `f4StabE0` -/

/-- The octonionic (Cayley) projective plane `𝕆ℙ² = {P ∈ J₃(𝕆) | P ∘ P = P, Tr(P) = 1}`. -/
def CayleyPlane : Set Vec27R := { P | albertMul P P = P ∧ albertTrace P = 1 }

theorem compactF4_maps_cayleyPlane (g : CompactF4) {P : Vec27R} (hP : P ∈ CayleyPlane) :
    g.1.1 *ᵥ P ∈ CayleyPlane :=
  ⟨by rw [← g.2 P P, hP.1], by rw [compactF4_preserve_trace, hP.2]⟩

theorem albertE_mem_cayleyPlane (k : Fin 3) : albertE k ∈ CayleyPlane :=
  ⟨albert_ext <| Prod.ext
      (funext fun j => by fin_cases k <;> fin_cases j <;> simp [albertMul, albertE])
      (Prod.ext (by fin_cases k <;> simp [albertMul, albertE])
        (Prod.ext (by fin_cases k <;> simp [albertMul, albertE]) (by fin_cases k <;> simp [albertMul, albertE]))),
   by fin_cases k <;> simp [albertTrace, albertE]⟩

theorem s3ToF4_transitive_albertE (j k : Fin 3) :
    ∃ π : Equiv.Perm (Fin 3), (s3ToF4 π).1.1 *ᵥ albertE j = albertE k :=
  ⟨Equiv.swap j k, by rw [s3ToF4_albertE, Equiv.swap_apply_left]⟩

/-- Sanity checks on `CayleyPlane`: `I₃ ∉ 𝕆ℙ²`, while off-diagonal rank-1 idempotents lie in `𝕆ℙ²`. -/
def cayleyPlaneOffDiag : Vec27R := ofAlbert (![1 / 2, 1 / 2, 0], 0, 0, (1 / Real.sqrt 2) • octOne)

theorem cayleyPlane_sanity : albertOne ∉ CayleyPlane ∧ cayleyPlaneOffDiag ∈ CayleyPlane := by
  refine ⟨fun h => by have ht := h.2; simp [albertTrace, albertOne] at ht, ?_⟩
  have hdot : dotProduct ((1 / Real.sqrt 2) • octOne) ((1 / Real.sqrt 2) • octOne) = 1 / 2 := by
    rw [smul_dotProduct, dotProduct_smul, show dotProduct octOne octOne = 1 by simp [octOne, dotProduct_single],
      smul_eq_mul, smul_eq_mul, mul_one, one_div_mul_one_div, ← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨albert_ext <| ?_, by simp [albertTrace, cayleyPlaneOffDiag]; norm_num⟩
  simp only [albertMul, cayleyPlaneOffDiag, toAlbert_ofAlbert, dotProduct_zero, hdot,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine Prod.ext (funext fun k => by fin_cases k <;> simp <;> norm_num) (Prod.ext (by simp) (Prod.ext (by simp) ?_))
  ext i; simp; ring

/-- The `Spin(9)` subgroup inside `CompactF4` stabilizing the primitive idempotent `E₀`. -/
def f4StabE0 : Subgroup CompactF4 where
  carrier := { g | g.1.1 *ᵥ albertE 0 = albertE 0 }
  one_mem' := by simp
  mul_mem' {g h} hg hh := by
    change (g.1.1 * h.1.1) *ᵥ albertE 0 = albertE 0; rw [← Matrix.mulVec_mulVec, hh, hg]
  inv_mem' {g} hg := by
    change (g.1⁻¹).1 *ᵥ albertE 0 = albertE 0; rw [orth_inv_val g.1]
    conv_lhs => rw [← hg]; rw [Matrix.mulVec_mulVec, orth_t_mul g.1, Matrix.one_mulVec]

/-- Rank-4 maximal torus of `CompactF4` parameterized by `SO(8)` / `Spin(8)` half-angles `ψ`. -/
def f4TorusSO8 (ψ : Fin 4 → ℝ) : CompactF4 := f4Torus (f4SO8ToTorus ψ)

private lemma blockAlbert_fix_E0 (M₁ M₂ M₃ : Mat8R) : blockAlbertMat 1 M₁ M₂ M₃ *ᵥ albertE 0 = albertE 0 := albert_ext <| by
  rw [toAlbert_blockAlbertMat_mulVec, albertE, toAlbert_ofAlbert, Matrix.one_mulVec, Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]
lemma blockAlbert_mem_stabE0 {M₁ M₂ M₃ : Matrix.orthogonalGroup (Fin 8) ℝ}
    (htri : ∀ x y : OctR, M₃.1 *ᵥ octConjR (octMulR x y) = octConjR (octMulR (M₁.1 *ᵥ x) (M₂.1 *ᵥ y))) :
    (⟨⟨blockAlbertMat 1 M₁.1 M₂.1 M₃.1, blockAlbertMat_mem_orth 1 M₁ M₂ M₃⟩,
      blockAlbert_mem_compactF4 htri⟩ : CompactF4) ∈ f4StabE0 := blockAlbert_fix_E0 M₁.1 M₂.1 M₃.1
theorem f4Torus_mem_stabE0 (θ : Fin 4 → ℝ) : f4Torus θ ∈ f4StabE0 := blockAlbert_fix_E0 _ _ _
theorem f4TorusSO8_mem_stabE0 (ψ : Fin 4 → ℝ) : f4TorusSO8 ψ ∈ f4StabE0 := f4Torus_mem_stabE0 _
theorem f4Sigma1_mem_stabE0 : f4Sigma1 ∈ f4StabE0 := albert_ext <| by simp [f4Sigma1_act, albertE]
theorem g2ToF4_mem_stabE0 (g : CompactG2) : g2ToF4 g ∈ f4StabE0 := blockAlbert_fix_E0 _ _ _
theorem s3ToF4_swap12_mem_stabE0 : s3ToF4 (Equiv.swap 1 2) ∈ f4StabE0 := by
  change (s3ToF4 (Equiv.swap 1 2)).1.1 *ᵥ albertE 0 = albertE 0
  rw [s3ToF4_albertE, show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide]
def f4Sigma1Stab : f4StabE0 := ⟨f4Sigma1, f4Sigma1_mem_stabE0⟩

/-! ### 2. Peirce Decomposition `26 = 1 ⊕ 9 ⊕ 16`, `j2ToO9`, and `spin16ToO16` -/

lemma albertMul_albertE0 (X : Vec27R) :
    toAlbert (albertMul (albertE 0) X) =
      (![(toAlbert X).1 0, 0, 0], 0, (1 / 2 : ℝ) • (toAlbert X).2.2.1, (1 / 2 : ℝ) • (toAlbert X).2.2.2) := by
  simp only [albertMul, albertE, toAlbert_ofAlbert, zero_dotProduct, add_zero, zero_div,
    octMulR_zero_left, octMulR_zero_right, octConjR_zero, smul_zero]
  exact Prod.ext (funext fun k => by fin_cases k <;> simp) (Prod.ext (by simp) (Prod.ext (by simp) (by simp)))

/-- The three orthogonal subspaces of `J₃⁰(𝕆)` preserved by `f4StabE0`: `1 ⊕ 9 ⊕ 16`. -/
def peirceLine1 : Vec27R := ofAlbert (![2, -1, -1], 0, 0, 0)
def j2TracelessSubspace : Set Vec27R :=
  { X | (toAlbert X).1 0 = 0 ∧ (toAlbert X).1 1 + (toAlbert X).1 2 = 0 ∧ (toAlbert X).2.2.1 = 0 ∧ (toAlbert X).2.2.2 = 0 }
def spin16Subspace : Set Vec27R := { X | (toAlbert X).1 = 0 ∧ (toAlbert X).2.1 = 0 }

theorem f4StabE0_fix_peirceLine1 (g : f4StabE0) : g.1.1.1 *ᵥ peirceLine1 = peirceLine1 := by
  have heq : peirceLine1 = (3 : ℝ) • albertE 0 - albertOne := albert_ext <| by
    simp only [peirceLine1, albertE, albertOne, sub_eq_add_neg, toAlbert_add, toAlbert_neg, toAlbert_smul, toAlbert_ofAlbert]
    exact Prod.ext (funext fun k => by fin_cases k <;> (simp; try norm_num)) (by simp)
  rw [heq, Matrix.mulVec_sub, Matrix.mulVec_smul, g.2, compactF4_fix_one g.1]

theorem f4StabE0_maps_j2Traceless (g : f4StabE0) {X : Vec27R} (hX : X ∈ j2TracelessSubspace) :
    g.1.1.1 *ᵥ X ∈ j2TracelessSubspace := by
  have hmul : albertMul (albertE 0) (g.1.1.1 *ᵥ X) = 0 := by
    have h0 : albertMul (albertE 0) X = 0 := albert_ext <| by
      rw [albertMul_albertE0, toAlbert_zero]; rcases hX with ⟨h0, _, h2, h3⟩
      exact Prod.ext (funext fun k => by fin_cases k <;> simp [h0]) (Prod.ext rfl (Prod.ext (by simp [h2]) (by simp [h3])))
    rw [← g.2, ← g.1.2, h0, Matrix.mulVec_zero]
  have htr : albertTrace (g.1.1.1 *ᵥ X) = 0 := by rw [compactF4_preserve_trace]; simp [albertTrace, hX.1, hX.2.1]
  have ha := congrArg toAlbert hmul; rw [albertMul_albertE0, toAlbert_zero] at ha
  have hd0 : (toAlbert (g.1.1.1 *ᵥ X)).1 0 = 0 := by simpa using congrFun (congrArg Prod.fst ha) 0
  have hu2 : (toAlbert (g.1.1.1 *ᵥ X)).2.2.1 = 0 := funext fun i => by
    have h := congrFun (congrArg (fun a : AlbertR => a.2.2.1) ha) i; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h ⊢; linarith
  have hu3 : (toAlbert (g.1.1.1 *ᵥ X)).2.2.2 = 0 := funext fun i => by
    have h := congrFun (congrArg (fun a : AlbertR => a.2.2.2) ha) i; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h ⊢; linarith
  exact ⟨hd0, by simp [albertTrace, hd0] at htr; linarith, hu2, hu3⟩

theorem f4StabE0_maps_spin16 (g : f4StabE0) {X : Vec27R} (hX : X ∈ spin16Subspace) :
    g.1.1.1 *ᵥ X ∈ spin16Subspace := by
  have hmul : albertMul (albertE 0) (g.1.1.1 *ᵥ X) = (1 / 2 : ℝ) • (g.1.1.1 *ᵥ X) := by
    have hhalf : albertMul (albertE 0) X = (1 / 2 : ℝ) • X := albert_ext <| by
      rw [albertMul_albertE0, toAlbert_smul]; rcases hX with ⟨hd, hu1⟩
      exact Prod.ext (funext fun k => by fin_cases k <;> simp [hd]) (Prod.ext (by simp [hu1]) (Prod.ext rfl rfl))
    rw [← g.2, ← g.1.2, hhalf, Matrix.mulVec_smul]
  have ha := congrArg toAlbert hmul; rw [albertMul_albertE0, toAlbert_smul] at ha
  refine ⟨funext fun k => ?_, funext fun i => ?_⟩
  · have h := congrFun (congrArg Prod.fst ha) k
    fin_cases k <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h ⊢; linarith)
  · have h := congrFun (congrArg (fun a : AlbertR => a.2.1) ha) i; simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at h ⊢; linarith

/-- Orthonormal change of basis `qStabMat ∈ O(27)` splitting `ℝ²⁷ = ℝ·I₃ ⊕ 1 ⊕ 9 ⊕ 16`. -/
private def diagBasisE0 : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1 / Real.sqrt 3, 2 / Real.sqrt 6, 0], ![1 / Real.sqrt 3, -(1 / Real.sqrt 6), 1 / Real.sqrt 2], ![1 / Real.sqrt 3, -(1 / Real.sqrt 6), -(1 / Real.sqrt 2)]]
private lemma diagBasisE0_orth : diagBasisE0ᵀ * diagBasisE0 = 1 ∧ diagBasisE0 * diagBasisE0ᵀ = 1 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2n : Real.sqrt 2 ≠ 0 := by positivity
  have h3n : Real.sqrt 3 ≠ 0 := by positivity
  have h6n : Real.sqrt 6 ≠ 0 := by positivity
  constructor <;> (ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; simp only [Matrix.transpose_apply]; fin_cases i <;> fin_cases j <;> (simp [diagBasisE0]; try (field_simp; (try simp only [h2, h3, h6]); ring)))
private def qStabMat : Mat27R := blockAlbertMat diagBasisE0 1 1 1
private lemma qStabMat_t_mul : qStabMatᵀ * qStabMat = 1 := by rw [qStabMat, blockAlbertMat_transpose, blockAlbertMat_mul, diagBasisE0_orth.1]; simp [blockAlbertMat_one]
private lemma qStabMat_mul_t : qStabMat * qStabMatᵀ = 1 := by rw [qStabMat, blockAlbertMat_transpose, blockAlbertMat_mul, diagBasisE0_orth.2]; simp [blockAlbertMat_one]
private def qStabConj (g : f4StabE0) : Mat27R := qStabMatᵀ * g.1.1.1 * qStabMat

private lemma toAlbert_single_fin3 (k : Fin 3) :
    toAlbert (Pi.single (albertEquiv (Sum.inl k)) (1 : ℝ)) = (Pi.single k 1, 0, 0, 0) :=
  Prod.ext (funext fun _ => by simp [toAlbert, Pi.single_apply])
    (Prod.ext (funext fun _ => by simp [toAlbert, Pi.single_apply])
      (Prod.ext (funext fun _ => by simp [toAlbert, Pi.single_apply]) (funext fun _ => by simp [toAlbert, Pi.single_apply])))
private lemma qStabMat_col0 : qStabMat *ᵥ Pi.single 0 1 = (1 / Real.sqrt 3) • albertOne := by
  apply albert_ext; rw [qStabMat, toAlbert_blockAlbertMat_mulVec, toAlbert_smul,
    show (0 : Fin 27) = albertEquiv (Sum.inl 0) from rfl, toAlbert_single_fin3, Matrix.mulVec_zero, albertOne, toAlbert_ofAlbert]
  exact Prod.ext (funext fun k => by fin_cases k <;> simp [diagBasisE0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]) (by simp)
private lemma qStabMat_col1 : qStabMat *ᵥ Pi.single 1 1 = (1 / Real.sqrt 6) • peirceLine1 := by
  apply albert_ext; rw [qStabMat, toAlbert_blockAlbertMat_mulVec, toAlbert_smul,
    show (1 : Fin 27) = albertEquiv (Sum.inl 1) from rfl, toAlbert_single_fin3, Matrix.mulVec_zero, peirceLine1, toAlbert_ofAlbert]
  exact Prod.ext (funext fun k => by fin_cases k <;> (simp [diagBasisE0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; try ring)) (by simp)
private lemma qStabMat_col2 : qStabMat *ᵥ Pi.single 2 1 = (1 / Real.sqrt 2) • ofAlbert (![0, 1, -1], 0, 0, 0) := by
  apply albert_ext; rw [qStabMat, toAlbert_blockAlbertMat_mulVec, toAlbert_smul,
    show (2 : Fin 27) = albertEquiv (Sum.inl 2) from rfl, toAlbert_single_fin3, Matrix.mulVec_zero, toAlbert_ofAlbert]
  exact Prod.ext (funext fun k => by fin_cases k <;> (simp [diagBasisE0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; try ring)) (by simp)
private lemma qStabMat_col_ge3 (j : Fin 27) (hj : 3 ≤ j.1) : qStabMat *ᵥ Pi.single j 1 = Pi.single j 1 := by
  apply albert_ext; rw [qStabMat, toAlbert_blockAlbertMat_mulVec, Matrix.one_mulVec, Matrix.one_mulVec, Matrix.one_mulVec]
  have hd : (toAlbert (Pi.single j (1 : ℝ))).1 = 0 := funext fun k => by
    simp only [toAlbert, Pi.single_apply, Pi.zero_apply]; exact if_neg fun h => by have := congrArg Fin.val h; simp [albertEquiv] at this; omega
  rw [hd, Matrix.mulVec_zero]; exact Prod.ext hd.symm rfl
private lemma qStabMat_col_j2 (j : Fin 27) (hj1 : 2 ≤ j.1) (hj2 : j.1 < 11) : qStabMat *ᵥ Pi.single j 1 ∈ j2TracelessSubspace := by
  by_cases h2 : j = 2
  · subst h2; rw [qStabMat_col2]; exact ⟨by simp [toAlbert_smul], by simp [toAlbert_smul], by simp [toAlbert_smul], by simp [toAlbert_smul]⟩
  · rw [qStabMat_col_ge3 j (by have : j.1 ≠ 2 := fun h => h2 (Fin.ext h); omega)]
    have hne (idx : Fin 27) (h : idx.1 ≠ j.1) : (Pi.single j (1 : ℝ) : Vec27R) idx = 0 := Pi.single_eq_of_ne (fun he => h (congrArg Fin.val he)) _
    exact ⟨hne _ (by simp [albertEquiv]; omega), by rw [show (toAlbert (Pi.single j 1)).1 1 = 0 from hne _ (by simp [albertEquiv]; omega), show (toAlbert (Pi.single j 1)).1 2 = 0 from hne _ (by simp [albertEquiv]; omega), add_zero],
      funext fun i => hne _ (by simp [albertEquiv]; omega), funext fun i => hne _ (by simp [albertEquiv]; omega)⟩
private lemma qStabMat_col_spin16 (j : Fin 27) (hj : 11 ≤ j.1) : qStabMat *ᵥ Pi.single j 1 ∈ spin16Subspace := by
  rw [qStabMat_col_ge3 j (by omega)]
  have hne (idx : Fin 27) (h : idx.1 ≠ j.1) : (Pi.single j (1 : ℝ) : Vec27R) idx = 0 := Pi.single_eq_of_ne (fun he => h (congrArg Fin.val he)) _
  exact ⟨funext fun k => hne _ (by simp [albertEquiv]; omega), funext fun i => hne _ (by simp [albertEquiv]; omega)⟩

private lemma qStabConj_orth (g : f4StabE0) : qStabConj g * (qStabConj g)ᵀ = 1 := by
  simp only [qStabConj, Matrix.transpose_mul, Matrix.transpose_transpose]
  calc qStabMatᵀ * g.1.1.1 * qStabMat * (qStabMatᵀ * (g.1.1.1ᵀ * qStabMat))
      = qStabMatᵀ * g.1.1.1 * (qStabMat * qStabMatᵀ) * g.1.1.1ᵀ * qStabMat := by simp only [Matrix.mul_assoc]
    _ = qStabMatᵀ * (g.1.1.1 * g.1.1.1ᵀ) * qStabMat := by rw [qStabMat_mul_t, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [orth_mul_t g.1.1, Matrix.mul_one, qStabMat_t_mul]
private lemma qStabConj_mul (g h : f4StabE0) : qStabConj (g * h) = qStabConj g * qStabConj h := by
  change qStabMatᵀ * (g.1.1.1 * h.1.1.1) * qStabMat = _; simp only [qStabConj]
  calc qStabMatᵀ * (g.1.1.1 * h.1.1.1) * qStabMat
      = qStabMatᵀ * g.1.1.1 * (qStabMat * qStabMatᵀ) * h.1.1.1 * qStabMat := by rw [qStabMat_mul_t, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]
private lemma qStabConj_entry (g : f4StabE0) (i j : Fin 27) :
    qStabConj g i j = dotProduct (qStabMat *ᵥ Pi.single i 1) (g.1.1.1 *ᵥ (qStabMat *ᵥ Pi.single j 1)) := by
  have h1 : qStabConj g i j = dotProduct (Pi.single i 1) (qStabConj g *ᵥ Pi.single j 1) := by simp [single_dotProduct]
  rw [h1, qStabConj, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
private lemma qStabConj_col0 (g : f4StabE0) : qStabConj g *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  rw [qStabConj, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, qStabMat_col0, Matrix.mulVec_smul, compactF4_fix_one g.1,
    ← qStabMat_col0, Matrix.mulVec_mulVec, qStabMat_t_mul, Matrix.one_mulVec]
private lemma qStabConj_col1 (g : f4StabE0) : qStabConj g *ᵥ Pi.single 1 1 = Pi.single 1 1 := by
  rw [qStabConj, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, qStabMat_col1, Matrix.mulVec_smul, f4StabE0_fix_peirceLine1 g,
    ← qStabMat_col1, Matrix.mulVec_mulVec, qStabMat_t_mul, Matrix.one_mulVec]
private lemma qStabConj_zero_j2_out (g : f4StabE0) {i j : Fin 27}
    (hj1 : 2 ≤ j.1) (hj2 : j.1 < 11) (hi : i.1 < 2 ∨ 11 ≤ i.1) : qStabConj g i j = 0 := by
  have hmem := f4StabE0_maps_j2Traceless g (qStabMat_col_j2 j hj1 hj2); rw [qStabConj_entry]
  rcases hi with hi | hi
  · interval_cases h : i.1
    · have hi0 : i = 0 := Fin.ext h; subst hi0; rw [qStabMat_col0, smul_dotProduct, dotProduct_comm, ← albertTrace_eq_dot]
      simp only [albertTrace, hmem.1, zero_add, hmem.2.1, smul_zero]
    · have hi1 : i = 1 := Fin.ext h; subst hi1; rw [qStabMat_col1, smul_dotProduct, dotProduct_eq_albert]
      simp only [peirceLine1, toAlbert_ofAlbert, zero_dotProduct, add_zero, smul_eq_mul]
      simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hmem.1]
      have hsum : 2 * 0 + -1 * (toAlbert (g.1.1.1 *ᵥ qStabMat *ᵥ Pi.single j 1)).1 1 +
          -1 * (toAlbert (g.1.1.1 *ᵥ qStabMat *ᵥ Pi.single j 1)).1 2 = 0 := by linarith [hmem.2.1]
      rw [hsum, mul_zero]
  · have hsp := qStabMat_col_spin16 i hi; rw [dotProduct_eq_albert]
    simp only [hsp.1, hsp.2, hmem.2.2.1, hmem.2.2.2, zero_dotProduct, dotProduct_zero, add_zero]
private lemma qStabConj_zero_spin16_out (g : f4StabE0) {i j : Fin 27}
    (hj : 11 ≤ j.1) (hi : i.1 < 11) : qStabConj g i j = 0 := by
  have hmem := f4StabE0_maps_spin16 g (qStabMat_col_spin16 j hj); rw [qStabConj_entry]
  by_cases hi2 : i.1 < 2
  · interval_cases h : i.1
    · have hi0 : i = 0 := Fin.ext h; subst hi0; rw [qStabMat_col0, smul_dotProduct, dotProduct_comm, ← albertTrace_eq_dot]
      simp only [albertTrace, hmem.1, Pi.zero_apply, add_zero, smul_zero]
    · have hi1 : i = 1 := Fin.ext h; subst hi1; rw [qStabMat_col1, smul_dotProduct, dotProduct_eq_albert]
      simp only [peirceLine1, toAlbert_ofAlbert, hmem.1, dotProduct_zero, zero_dotProduct, add_zero, smul_zero]
  · have hj2 := qStabMat_col_j2 i (by omega) hi; rw [dotProduct_eq_albert]
    simp only [hj2.2.2.1, hj2.2.2.2, hmem.1, hmem.2, zero_dotProduct, dotProduct_zero, add_zero]
private lemma qStabConj_zero_col01 (g : f4StabE0) {i j : Fin 27} (hi : 2 ≤ i.1) (hj : j.1 < 2) : qStabConj g i j = 0 := by
  interval_cases h : j.1
  · have hj0 : j = 0 := Fin.ext h; subst hj0; simpa [Matrix.mulVec_single_one, Pi.single_apply, show i ≠ 0 from fun h => by omega] using congrFun (qStabConj_col0 g) i
  · have hj1 : j = 1 := Fin.ext h; subst hj1; simpa [Matrix.mulVec_single_one, Pi.single_apply, show i ≠ 1 from fun h => by omega] using congrFun (qStabConj_col1 g) i

private def j2Idx (i : Fin 9) : Fin 27 := ⟨2 + i.1, by omega⟩
private def spin16Idx (i : Fin 16) : Fin 27 := ⟨11 + i.1, by omega⟩
private lemma j2Idx_inj : Function.Injective j2Idx := fun _ _ h => Fin.ext (by have := congrArg Fin.val h; simp [j2Idx] at this; omega)
private lemma spin16Idx_inj : Function.Injective spin16Idx := fun _ _ h => Fin.ext (by have := congrArg Fin.val h; simp [spin16Idx] at this; omega)

private lemma sum_j2_restrict (g : f4StabE0) (i : Fin 9) (f : Fin 27 → ℝ) :
    ∑ k : Fin 27, qStabConj g (j2Idx i) k * f k = ∑ k : Fin 9, qStabConj g (j2Idx i) (j2Idx k) * f (j2Idx k) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.image j2Idx Finset.univ))]
  · exact Finset.sum_image fun _ _ _ _ h => j2Idx_inj h
  · intro k _ hk
    have hout : k.1 < 2 ∨ 11 ≤ k.1 := by
      by_contra h; push Not at h
      exact hk (Finset.mem_image.mpr ⟨⟨k.1 - 2, by omega⟩, Finset.mem_univ _, Fin.ext (by simp [j2Idx]; omega)⟩)
    rcases hout with hlt | hge
    · rw [qStabConj_zero_col01 g (by simp [j2Idx]) hlt, zero_mul]
    · rw [qStabConj_zero_spin16_out g hge (by simp [j2Idx]; omega), zero_mul]

private lemma sum_spin16_restrict (g : f4StabE0) (i : Fin 16) (f : Fin 27 → ℝ) :
    ∑ k : Fin 27, qStabConj g (spin16Idx i) k * f k = ∑ k : Fin 16, qStabConj g (spin16Idx i) (spin16Idx k) * f (spin16Idx k) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.image spin16Idx Finset.univ))]
  · exact Finset.sum_image fun _ _ _ _ h => spin16Idx_inj h
  · intro k _ hk
    have hlt : k.1 < 11 := by
      by_contra h; push Not at h
      exact hk (Finset.mem_image.mpr ⟨⟨k.1 - 11, by omega⟩, Finset.mem_univ _, Fin.ext (by simp [spin16Idx]; omega)⟩)
    by_cases h2 : k.1 < 2
    · rw [qStabConj_zero_col01 g (by simp [spin16Idx]; omega) h2, zero_mul]
    · rw [qStabConj_zero_j2_out g (by omega) hlt (Or.inr (by simp [spin16Idx])), zero_mul]

/-- The `9`-dimensional vector representation `j2ToO9 : f4StabE0 →* O(9)` on `J₂⁰(𝕆)`. -/
def j2ToO9 : f4StabE0 →* Matrix.orthogonalGroup (Fin 9) ℝ where
  toFun g :=
    ⟨Matrix.of fun i j => qStabConj g (j2Idx i) (j2Idx j), by
      rw [Matrix.mem_orthogonalGroup_iff]; ext i j
      have hij := congrFun (congrFun (qStabConj_orth g) (j2Idx i)) (j2Idx j)
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply] at hij ⊢
      rw [sum_j2_restrict g i] at hij; simpa [j2Idx_inj.eq_iff] using hij⟩
  map_one' := Subtype.ext <| by ext i j; simp [qStabConj, qStabMat_t_mul, Matrix.one_apply, j2Idx_inj.eq_iff]
  map_mul' g h := Subtype.ext <| by
    ext i j; change qStabConj (g * h) (j2Idx i) (j2Idx j) = _; rw [qStabConj_mul, Matrix.mul_apply, sum_j2_restrict g i]; rfl

/-- The `16`-dimensional Majorana spinor representation `spin16ToO16 : f4StabE0 →* O(16)` on `𝕆_y ⊕ 𝕆_z`. -/
def spin16ToO16 : f4StabE0 →* Matrix.orthogonalGroup (Fin 16) ℝ where
  toFun g :=
    ⟨Matrix.of fun i j => qStabConj g (spin16Idx i) (spin16Idx j), by
      rw [Matrix.mem_orthogonalGroup_iff]; ext i j
      have hij := congrFun (congrFun (qStabConj_orth g) (spin16Idx i)) (spin16Idx j)
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply] at hij ⊢
      rw [sum_spin16_restrict g i] at hij; simpa [spin16Idx_inj.eq_iff] using hij⟩
  map_one' := Subtype.ext <| by ext i j; simp [qStabConj, qStabMat_t_mul, Matrix.one_apply, spin16Idx_inj.eq_iff]
  map_mul' g h := Subtype.ext <| by
    ext i j; change qStabConj (g * h) (spin16Idx i) (spin16Idx j) = _; rw [qStabConj_mul, Matrix.mul_apply, sum_spin16_restrict g i]; rfl

/-- Exact trace branching identity `26 = 1 + 9 + 16` for every element of `f4StabE0` (`Spin(9)`). -/
theorem f4StabE0_trace_branching (g : f4StabE0) :
    (f4ToO26 g.1).1.trace = 1 + (j2ToO9 g).1.trace + (spin16ToO16 g).1.trace := by
  have htr : (qStabConj g).trace = g.1.1.1.trace := by rw [qStabConj, Matrix.trace_mul_cycle, qStabMat_mul_t, Matrix.one_mul]
  have h00 : qStabConj g 0 0 = 1 := by simpa [Matrix.mulVec_single_one] using congrFun (qStabConj_col0 g) 0
  have h11 : qStabConj g 1 1 = 1 := by simpa [Matrix.mulVec_single_one] using congrFun (qStabConj_col1 g) 1
  let e27 : Fin 2 ⊕ (Fin 9 ⊕ Fin 16) ≃ Fin 27 :=
    { toFun := fun | Sum.inl k => ⟨k.1, by omega⟩ | Sum.inr (Sum.inl i) => j2Idx i | Sum.inr (Sum.inr i) => spin16Idx i
      invFun := fun idx =>
        if h0 : idx.1 < 2 then Sum.inl ⟨idx.1, h0⟩
        else if h1 : idx.1 < 11 then Sum.inr (Sum.inl ⟨idx.1 - 2, by omega⟩)
        else Sum.inr (Sum.inr ⟨idx.1 - 11, by omega⟩)
      left_inv := fun x => by
        rcases x with k | i | i
        · simp [k.2]
        · dsimp only; rw [dif_neg (by simp [j2Idx]; omega), dif_pos (by simp [j2Idx]; omega)]; congr 2; ext; simp [j2Idx]
        · dsimp only; rw [dif_neg (by simp [spin16Idx]; omega), dif_neg (by simp [spin16Idx])]; simp [spin16Idx]
      right_inv := fun idx => by dsimp only; split_ifs <;> (ext; simp [j2Idx, spin16Idx]; try omega) }
  have hsplit : (qStabConj g).trace = 2 + (j2ToO9 g).1.trace + (spin16ToO16 g).1.trace := by
    change ∑ idx : Fin 27, qStabConj g idx idx = 2 + (∑ i : Fin 9, qStabConj g (j2Idx i) (j2Idx i)) + ∑ i : Fin 16, qStabConj g (spin16Idx i) (spin16Idx i)
    rw [← Equiv.sum_comp e27]; simp only [Fintype.sum_sum_type, Fin.sum_univ_two, e27, Equiv.coe_fn_mk]
    change (qStabConj g 0 0 + qStabConj g 1 1) + _ = _; rw [h00, h11]; norm_num; ring
  rw [f4ToO26_trace, ← htr, hsplit]; ring

/-- Exact `9`-dim vector and `16`-dim spinor traces of `f4TorusSO8 ψ` (`26 = 1 + 9 + 16`). -/
theorem j2ToO9_f4TorusSO8_trace (ψ : Fin 4 → ℝ) :
    (j2ToO9 ⟨f4TorusSO8 ψ, f4TorusSO8_mem_stabE0 ψ⟩).1.trace = 1 + 2 * ∑ i : Fin 4, Real.cos (ψ i) := by
  have ha1 : f4Ang1 (f4SO8ToTorus ψ) = ψ := funext fun i => by fin_cases i <;> (simp [f4Ang1, f4SO8ToTorus]; try ring)
  have hq : qStabConj ⟨f4TorusSO8 ψ, f4TorusSO8_mem_stabE0 ψ⟩ =
      blockAlbertMat 1 (rot8Mat ψ) (rot8Mat (f4Ang2 (f4SO8ToTorus ψ))) (rot8Mat (f4Ang3 (f4SO8ToTorus ψ))) := by
    change qStabMatᵀ * blockAlbertMat 1 (rot8Mat (f4Ang1 (f4SO8ToTorus ψ))) _ _ * qStabMat = _
    rw [ha1, qStabMat, blockAlbertMat_transpose, blockAlbertMat_mul, blockAlbertMat_mul, mul_one, diagBasisE0_orth.1]; simp
  change ∑ i : Fin 9, qStabConj ⟨f4TorusSO8 ψ, f4TorusSO8_mem_stabE0 ψ⟩ (j2Idx i) (j2Idx i) = _
  rw [hq, Fin.sum_univ_succ]
  have h0 : blockAlbertMat 1 (rot8Mat ψ) (rot8Mat (f4Ang2 (f4SO8ToTorus ψ))) (rot8Mat (f4Ang3 (f4SO8ToTorus ψ))) (j2Idx 0) (j2Idx 0) = 1 := by
    rw [show j2Idx 0 = albertEquiv (Sum.inl 2) from rfl, blockAlbertMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]; simp
  have hs (k : Fin 8) :
      blockAlbertMat 1 (rot8Mat ψ) (rot8Mat (f4Ang2 (f4SO8ToTorus ψ))) (rot8Mat (f4Ang3 (f4SO8ToTorus ψ))) (j2Idx k.succ) (j2Idx k.succ) = rot8Mat ψ k k := by
    rw [show j2Idx k.succ = albertEquiv (Sum.inr (Sum.inl k)) from Fin.ext (by simp [j2Idx, albertEquiv]; omega),
      blockAlbertMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]; simp
  simp_rw [h0, hs]; simp [rot8Mat, ofC4, toC4, Fin.sum_univ_succ, Complex.exp_ofReal_mul_I_re]; ring

theorem spin16ToO16_f4TorusSO8_trace (ψ : Fin 4 → ℝ) :
    (spin16ToO16 ⟨f4TorusSO8 ψ, f4TorusSO8_mem_stabE0 ψ⟩).1.trace =
      ∑ ε : Fin 4 → Bool, Real.cos ((∑ i : Fin 4, (if ε i then (1 : ℝ) else -1) * ψ i) / 2) := by
  have hb := f4StabE0_trace_branching ⟨f4TorusSO8 ψ, f4TorusSO8_mem_stabE0 ψ⟩
  rw [j2ToO9_f4TorusSO8_trace] at hb
  have ht := f4Torus_trace26_so8_angles ψ; change (f4ToO26 (f4TorusSO8 ψ)).1.trace = _ at ht; linarith

theorem f4TorusSO8_trace_branching (ψ : Fin 4 → ℝ) :
    (f4ToO26 (f4TorusSO8 ψ)).1.trace =
      1 + (1 + 2 * ∑ i : Fin 4, Real.cos (ψ i)) +
        ∑ ε : Fin 4 → Bool, Real.cos ((∑ i : Fin 4, (if ε i then (1 : ℝ) else -1) * ψ i) / 2) := by
  rw [f4StabE0_trace_branching ⟨f4TorusSO8 ψ, f4TorusSO8_mem_stabE0 ψ⟩, j2ToO9_f4TorusSO8_trace, spin16ToO16_f4TorusSO8_trace]

/-! ### 3. Complex Octonion Multiplication, Right Nucleus, and Exact Order-2 Kernel `{1, f4Sigma1}` -/

lemma toC4_octConjR_mul_eq (x y : OctR) :
    let w := toC4 x; let z := toC4 y
    toC4 (octConjR (octMulR x y)) =
      ![star (w 0) * star (z 0) - star (w 1) * z 1 - star (w 2) * z 2 - star (w 3) * z 3,
        -(w 0 * z 1) - w 1 * star (z 0) - star (w 2) * star (z 3) + star (w 3) * star (z 2),
        -(w 0 * z 2) - w 2 * star (z 0) - star (w 3) * star (z 1) + star (w 1) * star (z 3),
        -(w 0 * z 3) - w 3 * star (z 0) - star (w 1) * star (z 2) + star (w 2) * star (z 1)] := by
  have hrc := toRC3_octCross (octIm x) (octIm y)
  have h0 : octCross (octIm x) (octIm y) 0 = (x 2 * y 3 - x 3 * y 2) + (x 4 * y 5 - x 5 * y 4) + (x 6 * y 7 - x 7 * y 6) := by
    have h := congrArg Prod.fst hrc
    change octCross (octIm x) (octIm y) 0 = (herm3 ![⟨x 2, x 3⟩, ⟨x 4, x 5⟩, ⟨x 6, x 7⟩] ![⟨y 2, y 3⟩, ⟨y 4, y 5⟩, ⟨y 6, y 7⟩]).im at h
    simp only [herm3, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Complex.add_im, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im] at h; linarith
  have hc (k : Fin 3) : (toRC3 (octCross (octIm x) (octIm y))).2 k =
      Complex.I * ((x 1 : ℂ) * (![⟨y 2, y 3⟩, ⟨y 4, y 5⟩, ⟨y 6, y 7⟩] : Vec3C) k -
        (y 1 : ℂ) * (![⟨x 2, x 3⟩, ⟨x 4, x 5⟩, ⟨x 6, x 7⟩] : Vec3C) k) +
      star (crossC ![⟨x 2, x 3⟩, ⟨x 4, x 5⟩, ⟨x 6, x 7⟩] ![⟨y 2, y 3⟩, ⟨y 4, y 5⟩, ⟨y 6, y 7⟩] k) := congrFun (congrArg Prod.snd hrc) k
  have h1r : octCross (octIm x) (octIm y) 1 = (x 3 * y 1 - x 1 * y 3) + (x 4 * y 6 - x 6 * y 4) + (x 7 * y 5 - x 5 * y 7) := by have h := congrArg Complex.re (hc 0); change octCross (octIm x) (octIm y) 1 = _ at h; simp [crossC] at h; linarith
  have h1i : octCross (octIm x) (octIm y) 2 = (x 1 * y 2 - x 2 * y 1) + (x 7 * y 4 - x 4 * y 7) + (x 6 * y 5 - x 5 * y 6) := by have h := congrArg Complex.im (hc 0); change octCross (octIm x) (octIm y) 2 = _ at h; simp [crossC] at h; linarith
  have h2r : octCross (octIm x) (octIm y) 3 = (x 5 * y 1 - x 1 * y 5) + (x 6 * y 2 - x 2 * y 6) + (x 3 * y 7 - x 7 * y 3) := by have h := congrArg Complex.re (hc 1); change octCross (octIm x) (octIm y) 3 = _ at h; simp [crossC] at h; linarith
  have h2i : octCross (octIm x) (octIm y) 4 = (x 1 * y 4 - x 4 * y 1) + (x 2 * y 7 - x 7 * y 2) + (x 3 * y 6 - x 6 * y 3) := by have h := congrArg Complex.im (hc 1); change octCross (octIm x) (octIm y) 4 = _ at h; simp [crossC] at h; linarith
  have h3r : octCross (octIm x) (octIm y) 5 = (x 7 * y 1 - x 1 * y 7) + (x 2 * y 4 - x 4 * y 2) + (x 5 * y 3 - x 3 * y 5) := by have h := congrArg Complex.re (hc 2); change octCross (octIm x) (octIm y) 5 = _ at h; simp [crossC] at h; linarith
  have h3i : octCross (octIm x) (octIm y) 6 = (x 1 * y 6 - x 6 * y 1) + (x 5 * y 2 - x 2 * y 5) + (x 4 * y 3 - x 3 * y 4) := by have h := congrArg Complex.im (hc 2); change octCross (octIm x) (octIm y) 6 = _ at h; simp [crossC] at h; linarith
  funext k; fin_cases k
  · apply Complex.ext <;> simp [toC4, octConjR, octMulR, mkOct, octRe, octIm, dotProduct, Fin.sum_univ_succ, h0] <;> ring
  · apply Complex.ext <;> ((first | (change -(x 0 * y 2 + y 0 * x 2 + octCross (octIm x) (octIm y) 1) = _; rw [h1r]) | (change -(x 0 * y 3 + y 0 * x 3 + octCross (octIm x) (octIm y) 2) = _; rw [h1i])); simp [toC4]; ring)
  · apply Complex.ext <;> ((first | (change -(x 0 * y 4 + y 0 * x 4 + octCross (octIm x) (octIm y) 3) = _; rw [h2r]) | (change -(x 0 * y 5 + y 0 * x 5 + octCross (octIm x) (octIm y) 4) = _; rw [h2i])); simp [toC4]; ring)
  · apply Complex.ext <;> ((first | (change -(x 0 * y 6 + y 0 * x 6 + octCross (octIm x) (octIm y) 5) = _; rw [h3r]) | (change -(x 0 * y 7 + y 0 * x 7 + octCross (octIm x) (octIm y) 6) = _; rw [h3i])); simp [toC4]; ring)

lemma toC4_octConjR (x : OctR) :
    toC4 (octConjR x) = ![star (toC4 x 0), -(toC4 x 1), -(toC4 x 2), -(toC4 x 3)] := funext fun k => by
  fin_cases k <;> exact Complex.ext rfl rfl
lemma toC4_ofC4 (w : Fin 4 → ℂ) : toC4 (ofC4 w) = w := funext fun k => by fin_cases k <;> exact Complex.ext rfl rfl
lemma toC4_octMulR (x y : OctR) :
    let w := toC4 x; let z := toC4 y
    toC4 (octMulR x y) =
      ![w 0 * z 0 - w 1 * star (z 1) - w 2 * star (z 2) - w 3 * star (z 3),
        w 0 * z 1 + w 1 * star (z 0) + star (w 2) * star (z 3) - star (w 3) * star (z 2),
        w 0 * z 2 + w 2 * star (z 0) + star (w 3) * star (z 1) - star (w 1) * star (z 3),
        w 0 * z 3 + w 3 * star (z 0) + star (w 1) * star (z 2) - star (w 2) * star (z 1)] := by
  have h : toC4 (octMulR x y) = toC4 (octConjR (octConjR (octMulR x y))) := by rw [octConjR_conj]
  rw [h, toC4_octConjR, toC4_octConjR_mul_eq]; funext k; fin_cases k <;> simp [star_sub, star_mul'] <;> ring

/-- The right nucleus of the real octonions `𝕆` is `ℝ · 1`. -/
theorem octMulR_right_nucleus {c : OctR} (h : ∀ x y : OctR, octMulR (octMulR x y) c = octMulR x (octMulR y c)) :
    c = (c 0) • octOne := by
  have hc (x y : OctR) : toC4 (octMulR (octMulR x y) c) = toC4 (octMulR x (octMulR y c)) := congrArg toC4 (h x y)
  have h01 := hc (ofC4 ![Complex.I, 0, 0, 0]) (ofC4 ![0, 1, 0, 0])
  have h02 := hc (ofC4 ![Complex.I, 0, 0, 0]) (ofC4 ![0, 0, 1, 0])
  have h12 := hc (ofC4 ![0, 1, 0, 0]) (ofC4 ![0, 0, 1, 0])
  simp only [toC4_octMulR, toC4_ofC4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    zero_mul, mul_zero, star_zero, star_one, Complex.star_def, Complex.conj_I,
    sub_zero, zero_sub, zero_add, add_zero, one_mul, mul_one] at h01 h02 h12
  have hc2 : toC4 c 2 = 0 := by have h3 := congrFun h01 3; simp only [Matrix.cons_val] at h3; have hr := congrArg Complex.re h3; have hi := congrArg Complex.im h3; simp at hr hi; exact Complex.ext (by simp; linarith) (by simp; linarith)
  have hc3 : toC4 c 3 = 0 := by have h2 := congrFun h01 2; simp only [Matrix.cons_val] at h2; have hr := congrArg Complex.re h2; have hi := congrArg Complex.im h2; simp at hr hi; exact Complex.ext (by simp; linarith) (by simp; linarith)
  have hc1 : toC4 c 1 = 0 := by have h3 := congrFun h02 3; simp only [Matrix.cons_val] at h3; have hr := congrArg Complex.re h3; have hi := congrArg Complex.im h3; simp at hr hi; exact Complex.ext (by simp; linarith) (by simp; linarith)
  have hc0i : (toC4 c 0).im = 0 := by have h3 := congrFun h12 3; simp only [Matrix.cons_val] at h3; have hi := congrArg Complex.im h3; simp at hi; linarith
  apply toC4_injective; funext k; fin_cases k
  · exact Complex.ext (by simp [toC4, octOne]) (by simpa [toC4, octOne] using hc0i)
  · exact hc1.trans (Complex.ext (by simp [toC4, octOne]) (by simp [toC4, octOne]))
  · exact hc2.trans (Complex.ext (by simp [toC4, octOne]) (by simp [toC4, octOne]))
  · exact hc3.trans (Complex.ext (by simp [toC4, octOne]) (by simp [toC4, octOne]))

private lemma octMulR_one_right (x : OctR) : octMulR x octOne = x := by
  have h1c : octConjR octOne = octOne := octExt rfl (by simp only [octConjR, octIm_mkOct]; funext i; simp [octIm, octOne])
  rw [← octConjR_conj (octMulR x octOne), octConjR_mul, h1c, octMulR_one_left, octConjR_conj]

/-- **Exact Order-2 Kernel (`Spin(9) → SO(9)`):** `ker(j2ToO9) = {1, f4Sigma1}` and `f4Sigma1` acts as `-1` on `16`. -/
private lemma qStabConj_f4Sigma1 : qStabConj f4Sigma1Stab = blockAlbertMat 1 1 (-1) (-1) := by
  change qStabMatᵀ * blockAlbertMat 1 ((1 : ℝ) • 1) ((-1 : ℝ) • 1) ((-1 : ℝ) • 1) * qStabMat = _
  rw [qStabMat, blockAlbertMat_transpose, blockAlbertMat_mul, blockAlbertMat_mul, mul_one, diagBasisE0_orth.1]; simp

private lemma j2Idx_succ_eq (k : Fin 8) : j2Idx k.succ = albertEquiv (Sum.inr (Sum.inl k)) := Fin.ext (by simp [j2Idx, albertEquiv]; omega)
private lemma spin16Idx_lt8 {i : Fin 16} (hi : i.1 < 8) : spin16Idx i = albertEquiv (Sum.inr (Sum.inr (Sum.inl ⟨i.1, hi⟩))) := Fin.ext (by simp [spin16Idx, albertEquiv])
private lemma spin16Idx_ge8 {i : Fin 16} (hi : ¬i.1 < 8) : spin16Idx i = albertEquiv (Sum.inr (Sum.inr (Sum.inr ⟨i.1 - 8, by omega⟩))) := Fin.ext (by simp [spin16Idx, albertEquiv]; omega)

theorem j2ToO9_f4Sigma1 : j2ToO9 f4Sigma1Stab = 1 := Subtype.ext <| by
  ext i j; change qStabConj f4Sigma1Stab (j2Idx i) (j2Idx j) = (1 : Matrix (Fin 9) (Fin 9) ℝ) i j
  rw [qStabConj_f4Sigma1]
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
  · rw [show j2Idx 0 = albertEquiv (Sum.inl 2) from rfl, blockAlbertMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]; simp
  · rw [show j2Idx 0 = albertEquiv (Sum.inl 2) from rfl, j2Idx_succ_eq, blockAlbertMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]; simp [Ne.symm (Fin.succ_ne_zero _)]
  · rw [j2Idx_succ_eq, show j2Idx 0 = albertEquiv (Sum.inl 2) from rfl, blockAlbertMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]; simp
  · rw [j2Idx_succ_eq, j2Idx_succ_eq, blockAlbertMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]; simp [Matrix.one_apply, Fin.succ_inj]

theorem spin16ToO16_f4Sigma1 : (spin16ToO16 f4Sigma1Stab).1 = -1 := by
  ext i j; change qStabConj f4Sigma1Stab (spin16Idx i) (spin16Idx j) = (-1 : Matrix (Fin 16) (Fin 16) ℝ) i j
  rw [qStabConj_f4Sigma1]
  by_cases hi : i.1 < 8 <;> by_cases hj : j.1 < 8
  · rw [spin16Idx_lt8 hi, spin16Idx_lt8 hj, blockAlbertMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]; simp [Matrix.one_apply, Fin.ext_iff]
  · rw [spin16Idx_lt8 hi, spin16Idx_ge8 hj, blockAlbertMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]; simp [show i ≠ j from fun h => by omega]
  · rw [spin16Idx_ge8 hi, spin16Idx_lt8 hj, blockAlbertMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]; simp [show i ≠ j from fun h => by omega]
  · rw [spin16Idx_ge8 hi, spin16Idx_ge8 hj, blockAlbertMat, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    simp [Matrix.one_apply, Fin.ext_iff]; by_cases h : i.1 = j.1 <;> simp [h, show i.1 - 8 = j.1 - 8 ↔ i.1 = j.1 by omega]

theorem f4Sigma1Stab_ne_one : f4Sigma1Stab ≠ 1 := fun h => by
  have h16 := congrArg (fun x : f4StabE0 => (spin16ToO16 x).1 0 0) h
  rw [spin16ToO16_f4Sigma1, map_one] at h16; simp at h16; norm_num at h16

theorem j2ToO9_ker_eq : (j2ToO9.ker : Set f4StabE0) = {1, f4Sigma1Stab} := by
  ext g; simp only [SetLike.mem_coe, MonoidHom.mem_ker, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hg => ?_, fun h => by rcases h with rfl | rfl; exact map_one j2ToO9; exact j2ToO9_f4Sigma1⟩
  have hqcol (j : Fin 9) : qStabConj g *ᵥ Pi.single (j2Idx j) 1 = Pi.single (j2Idx j) 1 := by
    funext i; rw [Matrix.mulVec_single_one, Pi.single_apply]; change qStabConj g i (j2Idx j) = _
    by_cases hi : 2 ≤ i.1 ∧ i.1 < 11
    · let i' : Fin 9 := ⟨i.1 - 2, by omega⟩
      rw [show i = j2Idx i' from Fin.ext (by simp [j2Idx, i']; omega)]
      simpa [j2ToO9, Matrix.one_apply, j2Idx_inj.eq_iff] using congrFun (congrFun (congrArg Subtype.val hg) i') j
    · rw [qStabConj_zero_j2_out g (by simp [j2Idx]) (by simp [j2Idx]; omega) (by omega)]
      exact (if_neg fun h => by have := congrArg Fin.val h; simp [j2Idx] at this; omega).symm
  have hfix_qcol (j : Fin 9) : g.1.1.1 *ᵥ (qStabMat *ᵥ Pi.single (j2Idx j) 1) = qStabMat *ᵥ Pi.single (j2Idx j) 1 := by
    have h := congrArg (fun v => qStabMat *ᵥ v) (hqcol j)
    rw [qStabConj, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, qStabMat_mul_t, Matrix.one_mul, ← Matrix.mulVec_mulVec] at h; exact h
  have hfixE0 : g.1.1.1 *ᵥ albertE 0 = albertE 0 := g.2
  have hfixE12 : g.1.1.1 *ᵥ ofAlbert (![0, 1, -1], 0, 0, 0) = ofAlbert (![0, 1, -1], 0, 0, 0) := by
    have h := hfix_qcol 0; change g.1.1.1 *ᵥ (qStabMat *ᵥ Pi.single 2 1) = qStabMat *ᵥ Pi.single 2 1 at h
    rw [qStabMat_col2, Matrix.mulVec_smul] at h; exact smul_right_injective Vec27R (by positivity : (1 / Real.sqrt 2 : ℝ) ≠ 0) h
  have hfixE1 : g.1.1.1 *ᵥ albertE 1 = albertE 1 := by
    have he : albertE 1 = (1 / 2 : ℝ) • (albertOne - albertE 0 + ofAlbert (![0, 1, -1], 0, 0, 0)) := albert_ext <| by
      simp only [albertE, albertOne, sub_eq_add_neg, toAlbert_smul, toAlbert_add, toAlbert_neg, toAlbert_ofAlbert]
      exact Prod.ext (funext fun k => by dsimp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; fin_cases k <;> (simp; try norm_num)) (by simp)
    rw [he, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_sub, compactF4_fix_one g.1, hfixE0, hfixE12]
  have hfixE2 : g.1.1.1 *ᵥ albertE 2 = albertE 2 := by
    have he : albertE 2 = albertOne - albertE 0 - albertE 1 := albert_ext <| by
      simp only [albertE, albertOne, sub_eq_add_neg, toAlbert_add, toAlbert_neg, toAlbert_ofAlbert]
      exact Prod.ext (funext fun k => by dsimp only [Pi.add_apply, Pi.neg_apply]; fin_cases k <;> (simp; try norm_num)) (by simp)
    rw [he, Matrix.mulVec_sub, Matrix.mulVec_sub, compactF4_fix_one g.1, hfixE0, hfixE1]
  have hfixOff1 (u : OctR) : g.1.1.1 *ᵥ albertOff1 u = albertOff1 u := by
    have hbasis (k : Fin 8) : g.1.1.1 *ᵥ albertOff1 (Pi.single k 1) = albertOff1 (Pi.single k 1) := by
      have h := hfix_qcol k.succ
      have heq : qStabMat *ᵥ Pi.single (j2Idx k.succ) 1 = albertOff1 (Pi.single k 1) := by
        rw [qStabMat_col_ge3 (j2Idx k.succ) (by simp [j2Idx]; omega)]
        exact albert_ext <| by
          rw [show j2Idx k.succ = albertEquiv (Sum.inr (Sum.inl k)) from Fin.ext (by simp [j2Idx, albertEquiv]; omega), albertOff1, toAlbert_ofAlbert]
          exact Prod.ext (funext fun _ => by simp [toAlbert, Pi.single_apply])
            (Prod.ext (funext fun _ => by simp [toAlbert, Pi.single_apply])
              (Prod.ext (funext fun _ => by simp [toAlbert, Pi.single_apply]) (funext fun _ => by simp [toAlbert, Pi.single_apply])))
      rwa [heq] at h
    have hu : albertOff1 u = ∑ k : Fin 8, u k • albertOff1 (Pi.single k 1) := albert_ext <| by
      have hsum : ∀ (s : Finset (Fin 8)) (f : Fin 8 → Vec27R),
          toAlbert (∑ k ∈ s, f k) = (∑ k ∈ s, (toAlbert (f k)).1, ∑ k ∈ s, (toAlbert (f k)).2.1,
            ∑ k ∈ s, (toAlbert (f k)).2.2.1, ∑ k ∈ s, (toAlbert (f k)).2.2.2) := fun s => by
        induction s using Finset.induction_on with
        | empty => intro _; rfl
        | insert a s ha ih => intro f; rw [Finset.sum_insert ha, toAlbert_add, ih, Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
      rw [hsum]; simp only [toAlbert_smul, albertOff1, toAlbert_ofAlbert, smul_zero, Finset.sum_const_zero]
      exact Prod.ext rfl (Prod.ext (funext fun j => by simp [Finset.sum_apply, Pi.single_apply]) rfl)
    rw [hu, Matrix.mulVec_sum]; exact Finset.sum_congr rfl fun k _ => by rw [Matrix.mulVec_smul, hbasis k]
  let M₂ (y : OctR) : OctR := (toAlbert (g.1.1.1 *ᵥ albertOff2 y)).2.2.1
  let M₃ (z : OctR) : OctR := (toAlbert (g.1.1.1 *ᵥ albertOff3 z)).2.2.2
  have hM₂ (y : OctR) : g.1.1.1 *ᵥ albertOff2 y = albertOff2 (M₂ y) := by
    have hsp := f4StabE0_maps_spin16 g (X := albertOff2 y) ⟨by simp [albertOff2], by simp [albertOff2]⟩
    have hm : albertMul (albertE 1) (g.1.1.1 *ᵥ albertOff2 y) = 0 := by
      rw [← hfixE1, ← g.1.2]
      have h0 : albertMul (albertE 1) (albertOff2 y) = 0 := albert_ext <| by
        rw [toAlbert_zero]; simp only [albertMul, albertE, albertOff2, toAlbert_ofAlbert, dotProduct_zero, zero_dotProduct,
          add_zero, zero_div, octMulR_zero_left, octMulR_zero_right, octConjR_zero, smul_zero]
        exact Prod.ext (funext fun k => by fin_cases k <;> simp) (by simp)
      rw [h0, Matrix.mulVec_zero]
    have hu3 : (toAlbert (g.1.1.1 *ᵥ albertOff2 y)).2.2.2 = 0 := funext fun i => by
      have h := congrFun (congrArg (fun X => (toAlbert X).2.2.2) hm) i
      simp only [albertMul, albertE, toAlbert_ofAlbert, toAlbert_zero, hsp.1, hsp.2, octMulR_zero_left, octMulR_zero_right,
        octConjR_zero, smul_zero, add_zero, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        show (0 : Fin 3) ≠ 1 by decide, ↓reduceIte] at h ⊢; linarith
    refine albert_ext ?_; conv_rhs => rw [albertOff2, toAlbert_ofAlbert]
    exact Prod.ext hsp.1 (Prod.ext hsp.2 (Prod.ext rfl hu3))
  have hM₃ (z : OctR) : g.1.1.1 *ᵥ albertOff3 z = albertOff3 (M₃ z) := by
    have hsp := f4StabE0_maps_spin16 g (X := albertOff3 z) ⟨by simp [albertOff3], by simp [albertOff3]⟩
    have hm : albertMul (albertE 2) (g.1.1.1 *ᵥ albertOff3 z) = 0 := by
      rw [← hfixE2, ← g.1.2]
      have h0 : albertMul (albertE 2) (albertOff3 z) = 0 := albert_ext <| by
        rw [toAlbert_zero]; simp only [albertMul, albertE, albertOff3, toAlbert_ofAlbert, dotProduct_zero, zero_dotProduct,
          add_zero, zero_div, octMulR_zero_left, octMulR_zero_right, octConjR_zero, smul_zero]
        exact Prod.ext (funext fun k => by fin_cases k <;> simp) (by simp)
      rw [h0, Matrix.mulVec_zero]
    have hu2 : (toAlbert (g.1.1.1 *ᵥ albertOff3 z)).2.2.1 = 0 := funext fun i => by
      have h := congrFun (congrArg (fun X => (toAlbert X).2.2.1) hm) i
      simp only [albertMul, albertE, toAlbert_ofAlbert, toAlbert_zero, hsp.1, hsp.2, octMulR_zero_left, octMulR_zero_right,
        octConjR_zero, smul_zero, add_zero, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        show (0 : Fin 3) ≠ 2 by decide, ↓reduceIte] at h ⊢; linarith
    refine albert_ext ?_; conv_rhs => rw [albertOff3, toAlbert_ofAlbert]
    exact Prod.ext hsp.1 (Prod.ext hsp.2 (Prod.ext hu2 rfl))
  have htri (x y : OctR) : M₃ (octConjR (octMulR x y)) = octConjR (octMulR x (M₂ y)) := by
    have hprod (a b : OctR) : albertMul (albertOff1 a) (albertOff2 b) = albertScale • albertOff3 (octConjR (octMulR a b)) := albert_ext <| by
      simp only [albertMul, albertOff1, albertOff2, albertOff3, toAlbert_smul, toAlbert_ofAlbert]
      exact Prod.ext (funext fun k => by fin_cases k <;> simp) (Prod.ext (by simp) (Prod.ext (by simp) (by simp)))
    have h := g.1.2 (albertOff1 x) (albertOff2 y)
    rw [hprod, Matrix.mulVec_smul, hM₃, hfixOff1, hM₂, hprod] at h
    have h3 := congrArg (fun X => (toAlbert X).2.2.2) h; simp only [toAlbert_smul, albertOff3, toAlbert_ofAlbert] at h3
    exact smul_right_injective OctR (by unfold albertScale; positivity) h3
  set c : OctR := M₂ octOne
  have hM₃_eq (y : OctR) : M₃ (octConjR y) = octConjR (M₂ y) := by simpa [octMulR_one_left] using htri octOne y
  have hM₂_eq (x : OctR) : M₂ x = octMulR x c := by
    have h1 := htri x octOne; rw [octMulR_one_right, hM₃_eq] at h1; simpa [octConjR_conj] using congrArg octConjR h1
  have hassoc (x y : OctR) : octMulR (octMulR x y) c = octMulR x (octMulR y c) := by
    have h1 := htri x y; rw [hM₃_eq, hM₂_eq, hM₂_eq] at h1; simpa [octConjR_conj] using congrArg octConjR h1
  have hc_real : c = (c 0) • octOne := octMulR_right_nucleus hassoc
  have hc_sq : c 0 ^ 2 = 1 := by
    have hd := orth_dot g.1.1 (albertOff2 octOne) (albertOff2 octOne)
    rw [hM₂, dotProduct_eq_albert, dotProduct_eq_albert] at hd
    simp only [albertOff2, toAlbert_ofAlbert, dotProduct_zero, zero_add, add_zero] at hd
    change dotProduct c c = dotProduct octOne octOne at hd
    rw [hc_real, smul_dotProduct, dotProduct_smul, show dotProduct octOne octOne = 1 by simp [octOne, dotProduct_single]] at hd
    simpa [sq] using hd
  have hc_pm : c 0 = 1 ∨ c 0 = -1 := by
    rcases mul_eq_zero.mp (by linarith [hc_sq] : (c 0 - 1) * (c 0 + 1) = 0) with h | h <;> [exact Or.inl (by linarith); exact Or.inr (by linarith)]
  have hM₂_smul (y : OctR) : M₂ y = (c 0) • y := by
    rw [hM₂_eq]; conv_lhs => rw [hc_real]; rw [octMulR_smul_right, octMulR_one_right]
  have hM₃_smul (z : OctR) : M₃ z = (c 0) • z := by
    have h := hM₃_eq (octConjR z); rw [octConjR_conj, hM₂_smul, octConjR_smul, octConjR_conj] at h; exact h
  have hact_all (X : Vec27R) : toAlbert (g.1.1.1 *ᵥ X) = ((toAlbert X).1, (toAlbert X).2.1, (c 0) • (toAlbert X).2.2.1, (c 0) • (toAlbert X).2.2.2) := by
    have hdecomp : X = (toAlbert X).1 0 • albertE 0 + (toAlbert X).1 1 • albertE 1 + (toAlbert X).1 2 • albertE 2 +
        albertOff1 (toAlbert X).2.1 + albertOff2 (toAlbert X).2.2.1 + albertOff3 (toAlbert X).2.2.2 := albert_ext <| by
      simp only [toAlbert_add, toAlbert_smul, albertE, albertOff1, albertOff2, albertOff3, toAlbert_ofAlbert]
      exact Prod.ext (funext fun k => by fin_cases k <;> simp) (Prod.ext (by simp) (Prod.ext (by simp) (by simp)))
    conv_lhs => rw [hdecomp]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hfixE0, hfixE1, hfixE2, hfixOff1, hM₂, hM₃, hM₂_smul, hM₃_smul]
    simp only [toAlbert_add, toAlbert_smul, albertE, albertOff1, albertOff2, albertOff3, toAlbert_ofAlbert]
    exact Prod.ext (funext fun k => by fin_cases k <;> simp) (Prod.ext (by simp) (Prod.ext (by simp) (by simp)))
  rcases hc_pm with hc1 | hcm1
  · left; refine Subtype.ext <| Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => albert_ext ?_
    change toAlbert (g.1.1.1 *ᵥ Pi.single j 1) = toAlbert ((1 : Mat27R) *ᵥ Pi.single j 1)
    rw [hact_all, hc1, one_smul, one_smul, Matrix.one_mulVec]
  · right; refine Subtype.ext <| Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => albert_ext ?_
    rw [hact_all, hcm1, neg_one_smul, neg_one_smul, show f4Sigma1Stab.1.1.1 = f4Sigma1.1.1 from rfl, f4Sigma1_act]

theorem j2ToO9_ker_card : Nat.card j2ToO9.ker = 2 := by
  have hcard : Nat.card j2ToO9.ker = Nat.card ({1, f4Sigma1Stab} : Set f4StabE0) := by
    change Nat.card (j2ToO9.ker : Set f4StabE0) = _; rw [j2ToO9_ker_eq]
  rw [hcard, Nat.card_coe_set_eq, Set.ncard_pair f4Sigma1Stab_ne_one.symm]

end
end EverythingIsALie.CompactLie.F4Weyl
