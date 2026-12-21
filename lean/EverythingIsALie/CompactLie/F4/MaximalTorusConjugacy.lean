/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.General.MatrixLieExpSurj
import EverythingIsALie.CompactLie.F4.CartanConjugacy
import EverythingIsALie.CompactLie.F4.Spin9Conjugacy

/-!
# Unconditional Exponential Surjectivity and Maximal-Torus Conjugacy for Compact `F₄`

Applies the general connected compact matrix Lie group exponential surjectivity theorem
(`compact_orth_subgroup_exp_surjective`) to `CompactF4 = Aut(J₃(𝕆)) ⊂ O(27)` to prove:
1. `f4ExpMat_eq_exp`: exact agreement of `f4ExpMat D t` with `NormedSpace.exp (t • D.1)`.
2. `f4LieAlg_of_exp_mem`: every skew-symmetric `27 × 27` matrix whose one-parameter group
   `t ↦ exp (t • X)` lies in `CompactF4` is a derivation of `J₃(𝕆)` (`X ∈ F4LieAlg`).
3. **`f4Exp_surjective`**: every `g : CompactF4` satisfies `∃ X : F4LieAlg, f4Exp X 1 = g`.
4. **`compactF4_maximal_torus_conjugacy`** and **`compactF4_maximal_torus_conjugacy_dominant`**:
   every `g : CompactF4` is `CompactF4`-conjugate to `f4TorusSO8 ψ` (with `ψ` in the closed
   dominant `F₄` Weyl chamber).
5. **`compactF4_conj_invariant_eq_iff_torus`**: conjugation-invariant functions on `CompactF4`
   are uniquely determined by their restriction to `f4TorusSO8`.
6. Concrete non-trivial sanity checks (`f4RealGivens12 (π / 4)`, `f4WeylSwap12`, and
   `s3ToF4 (Equiv.swap 0 1) ∉ f4StabE0`) and `compact_f4_exp_and_torus_conjugacy_master`.
-/

namespace EverythingIsALie.CompactLie.F4Group
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group EverythingIsALie.CompactLie.F4Weyl
noncomputable section

/-! ### 1. Matrix Exponential Bridge and Lie Algebra Maximality for `CompactF4` -/

private def frobMat27ToCLM : FrobMat (Fin 27) →+* (Vec27R →L[ℝ] Vec27R) where
  toFun M := mat27CLM M.toMat
  map_one' := ContinuousLinearMap.ext fun v => Matrix.one_mulVec v
  map_mul' A B := ContinuousLinearMap.ext fun v => (Matrix.mulVec_mulVec v A.toMat B.toMat).symm
  map_zero' := ContinuousLinearMap.ext fun v => Matrix.zero_mulVec v
  map_add' A B := ContinuousLinearMap.ext fun v => Matrix.add_mulVec A.toMat B.toMat v

private lemma continuous_frobMat27ToCLM : Continuous frobMat27ToCLM := by
  let L : FrobMat (Fin 27) →ₗ[ℝ] (Vec27R →L[ℝ] Vec27R) :=
    { toFun := frobMat27ToCLM
      map_add' := frobMat27ToCLM.map_add'
      map_smul' := fun c A => ContinuousLinearMap.ext fun v => Matrix.smul_mulVec c A.toMat v }
  exact L.continuous_of_finiteDimensional

/-- Exact identification of `f4ExpMat D t` with the matrix exponential `NormedSpace.exp (t • D.1)`. -/
theorem f4ExpMat_eq_exp (D : F4LieAlg) (t : ℝ) :
    f4ExpMat D t = NormedSpace.exp (t • D.1) := by
  have hclm : mat27CLM (NormedSpace.exp (t • D.1)) = f4ExpCLM D t := by
    have hmap := NormedSpace.map_exp frobMat27ToCLM continuous_frobMat27ToCLM (FrobMat.of (t • D.1))
    change mat27CLM (NormedSpace.exp (FrobMat.of (t • D.1))).toMat =
      NormedSpace.exp (mat27CLM (t • D.1)) at hmap
    rw [FrobMat.toMat_exp] at hmap
    have hsm : mat27CLM (t • D.1) = t • mat27CLM D.1 :=
      ContinuousLinearMap.ext fun v => Matrix.smul_mulVec t D.1 v
    rwa [hsm] at hmap
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [f4ExpMat_mulVec, ← hclm]; rfl

private lemma hasDerivAt_exp_smul_mulVec_zero (X : Mat27R) (v : Vec27R) (i : Fin 27) :
    HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • X) *ᵥ v) i) ((X *ᵥ v) i) 0 := by
  simp only [Matrix.mulVec, dotProduct]
  refine HasDerivAt.fun_sum (u := Finset.univ) fun j _ => ?_
  have hd := (hasDerivAt_exp_smul_entry X i j 0).mul_const (v j)
  simpa [zero_smul, NormedSpace.exp_zero, Matrix.mul_one] using hd

private lemma albertMul_basis_expand (a b : Vec27R) :
    albertMul a b = ∑ i : Fin 27, ∑ j : Fin 27,
      (a i * b j) • albertMul (Pi.single i 1) (Pi.single j 1) := by
  have hx : a = ∑ i : Fin 27, a i • Pi.single i (1 : ℝ) := funext fun k => by
    simp [Finset.sum_apply, Pi.single_apply]
  have hy : b = ∑ j : Fin 27, b j • Pi.single j (1 : ℝ) := funext fun k => by
    simp [Finset.sum_apply, Pi.single_apply]
  have hsumL : ∀ (s : Finset (Fin 27)) (f : Fin 27 → Vec27R) (z : Vec27R),
      albertMul (∑ i ∈ s, f i) z = ∑ i ∈ s, albertMul (f i) z := fun s f z =>
    Finset.induction_on s (by simpa using albertMul_smul_left 0 0 z) fun c t hc ih => by
      rw [Finset.sum_insert hc, albertMul_add_left, ih, Finset.sum_insert hc]
  have hsumR : ∀ (s : Finset (Fin 27)) (z : Vec27R) (f : Fin 27 → Vec27R),
      albertMul z (∑ j ∈ s, f j) = ∑ j ∈ s, albertMul z (f j) := fun s z f =>
    Finset.induction_on s (by simpa using albertMul_smul_right 0 z 0) fun c t hc ih => by
      rw [Finset.sum_insert hc, albertMul_add_right, ih, Finset.sum_insert hc]
  conv_lhs => rw [hx, hsumL]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [albertMul_smul_left]; conv_lhs => rw [hy, hsumR]
  rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [albertMul_smul_right, smul_smul]

/-- **Maximality of `F4LieAlg = Der(J₃(𝕆))`:** any skew-symmetric `27 × 27` matrix whose
one-parameter exponential subgroup lies in `CompactF4` belongs to `F4LieAlg`. -/
theorem f4LieAlg_of_exp_mem (X : Mat27R) (_hX : Xᵀ = -X)
    (hexp : ∀ t : ℝ, ∃ g ∈ CompactF4, g.1 = NormedSpace.exp (t • X)) :
    X ∈ F4LieAlg := fun a b => by
  have heq (t : ℝ) : NormedSpace.exp (t • X) *ᵥ albertMul a b =
      albertMul (NormedSpace.exp (t • X) *ᵥ a) (NormedSpace.exp (t • X) *ᵥ b) := by
    obtain ⟨g, hgF4, hgEq⟩ := hexp t
    rw [← hgEq]; exact hgF4 a b
  funext k
  have hdL : HasDerivAt (fun t : ℝ => (NormedSpace.exp (t • X) *ᵥ albertMul a b) k)
      ((X *ᵥ albertMul a b) k) 0 := hasDerivAt_exp_smul_mulVec_zero X (albertMul a b) k
  have hdR : HasDerivAt
      (fun t : ℝ => albertMul (NormedSpace.exp (t • X) *ᵥ a) (NormedSpace.exp (t • X) *ᵥ b) k)
      ((albertMul (X *ᵥ a) b + albertMul a (X *ᵥ b)) k) 0 := by
    have hfun : (fun t : ℝ => albertMul (NormedSpace.exp (t • X) *ᵥ a) (NormedSpace.exp (t • X) *ᵥ b) k) =
        fun t => ∑ i : Fin 27, ∑ j : Fin 27,
          ((NormedSpace.exp (t • X) *ᵥ a) i * (NormedSpace.exp (t • X) *ᵥ b) j) *
            albertMul (Pi.single i 1) (Pi.single j 1) k := funext fun t => by
      rw [albertMul_basis_expand]; simp [Finset.sum_apply]
    rw [hfun]
    have hd := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
        ((hasDerivAt_exp_smul_mulVec_zero X a i).mul
          (hasDerivAt_exp_smul_mulVec_zero X b j)).mul_const
          (albertMul (Pi.single i 1) (Pi.single j 1) k)
    refine hd.congr_deriv ?_
    simp only [zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
    rw [Pi.add_apply, albertMul_basis_expand (X *ᵥ a) b, albertMul_basis_expand a (X *ᵥ b)]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [show (fun t : ℝ => (NormedSpace.exp (t • X) *ᵥ albertMul a b) k) =
      fun t => albertMul (NormedSpace.exp (t • X) *ᵥ a) (NormedSpace.exp (t • X) *ᵥ b) k from
    funext fun t => congrFun (heq t) k] at hdL
  exact hdL.unique hdR

/-! ### 2. Unconditional Exponential Surjectivity & Full-Group Maximal-Torus Conjugacy for `F₄` -/

/-- **Unconditional Surjectivity of `f4Exp : F4LieAlg → CompactF4`:** every element `g ∈ CompactF4`
lies in the image of the Lie exponential map `X ↦ f4Exp X 1`. -/
theorem f4Exp_surjective (g : CompactF4) : ∃ X : F4LieAlg, f4Exp X 1 = g := by
  have hconn : PreconnectedSpace CompactF4 := compactF4_isPathConnected.connectedSpace.toPreconnectedSpace
  have hskew : ∀ X ∈ F4LieAlg, Xᵀ = -X := fun X hX => f4LieAlg_skew ⟨X, hX⟩
  have hexp : ∀ X ∈ F4LieAlg, ∀ t : ℝ, ∃ h ∈ CompactF4, h.1 = NormedSpace.exp (t • X) :=
    fun X hX t => ⟨(f4Exp ⟨X, hX⟩ t).1, (f4Exp ⟨X, hX⟩ t).2, f4ExpMat_eq_exp ⟨X, hX⟩ t⟩
  obtain ⟨X, hX, hgEq⟩ := compact_orth_subgroup_exp_surjective CompactF4 isClosed_compactF4 hconn
    F4LieAlg hskew hexp f4LieAlg_of_exp_mem g
  refine ⟨⟨X, hX⟩, Subtype.ext <| Subtype.ext ?_⟩
  change f4ExpMat ⟨X, hX⟩ 1 = g.1.1
  rw [f4ExpMat_eq_exp, one_smul, hgEq]

/-- **Full-Group Maximal-Torus Conjugacy for Compact `F₄`:** every element `g ∈ CompactF4` is
conjugate in `CompactF4` to a torus element `f4TorusSO8 ψ`. -/
theorem compactF4_maximal_torus_conjugacy (g : CompactF4) :
    ∃ (h : CompactF4) (ψ : Fin 4 → ℝ), h * g * h⁻¹ = f4TorusSO8 ψ := by
  obtain ⟨X, rfl⟩ := f4Exp_surjective g
  exact f4_exp_exists_conj_torus X 1

/-- **Dominant-Chamber Maximal-Torus Conjugacy for Compact `F₄`:** every `g ∈ CompactF4` is
conjugate to `f4TorusSO8 ψ` with `ψ` in the closed dominant `F₄` Weyl chamber. -/
theorem compactF4_maximal_torus_conjugacy_dominant (g : CompactF4) :
    ∃ (h : CompactF4) (ψ : Fin 4 → ℝ), IsDominantF4Cartan ψ ∧ h * g * h⁻¹ = f4TorusSO8 ψ := by
  obtain ⟨X, rfl⟩ := f4Exp_surjective g
  obtain ⟨h, ψ, hdom, hAd⟩ := f4_exists_conj_dominant_cartan X
  exact ⟨h, ψ, hdom, by rw [f4Exp_conj, hAd, f4Exp_ofCartan_one]⟩

/-- **Class-Function Determination on `T⁴ ⊂ F₄`:** two conjugation-invariant functions on
`CompactF4` are equal everywhere if and only if they agree on `f4TorusSO8`. -/
theorem compactF4_conj_invariant_eq_iff_torus {α : Type*} (f₁ f₂ : CompactF4 → α)
    (h₁ : ∀ h g : CompactF4, f₁ (h * g * h⁻¹) = f₁ g)
    (h₂ : ∀ h g : CompactF4, f₂ (h * g * h⁻¹) = f₂ g) :
    (∀ g : CompactF4, f₁ g = f₂ g) ↔ (∀ ψ : Fin 4 → ℝ, f₁ (f4TorusSO8 ψ) = f₂ (f4TorusSO8 ψ)) := by
  constructor
  · intro hall ψ; exact hall (f4TorusSO8 ψ)
  · intro hT g
    obtain ⟨h, ψ, hconj⟩ := compactF4_maximal_torus_conjugacy g
    rw [← h₁ h g, ← h₂ h g, hconj, hT ψ]

/-! ### 3. Concrete Non-Trivial Sanity Checks and Master Summary Theorem -/

/-- Concrete `S₃ ⊂ F₄` swap of Jordan coordinates `1 ↔ 2` (fixes `albertE 0`, lies outside `T⁴`). -/
def f4WeylSwap12 : CompactF4 := s3ToF4 (Equiv.swap 1 2)

/-- Concrete `S₃ ⊂ F₄` swap of Jordan coordinates `0 ↔ 1` (moves `albertE 0`, lies outside `Spin(9)`). -/
def f4WeylSwap01 : CompactF4 := s3ToF4 (Equiv.swap 0 1)

theorem f4WeylSwap12_not_in_torus : ∀ ψ : Fin 4 → ℝ, f4WeylSwap12 ≠ f4TorusSO8 ψ := by
  intro ψ h
  have he := congrArg (fun g : CompactF4 => (toAlbert (g.1.1 *ᵥ albertE 1)).1 2) h
  rw [f4WeylSwap12, s3ToF4_albertE, show Equiv.swap (1 : Fin 3) 2 1 = 2 by decide] at he
  have hT : (f4TorusSO8 ψ).1.1 *ᵥ albertE 1 = albertE 1 := albert_ext <| by
    change toAlbert (blockAlbertMat 1 _ _ _ *ᵥ albertE 1) = _
    rw [toAlbert_blockAlbertMat_mulVec, albertE, toAlbert_ofAlbert, Matrix.one_mulVec,
      Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]
  rw [hT] at he
  simp [albertE] at he

theorem f4WeylSwap01_not_in_stabE0 : f4WeylSwap01 ∉ f4StabE0 := by
  intro h
  have he : f4WeylSwap01.1.1 *ᵥ albertE 0 = albertE 0 := h
  rw [f4WeylSwap01, s3ToF4_albertE, show Equiv.swap (0 : Fin 3) 1 0 = 1 by decide] at he
  have h0 := congrArg (fun X : Vec27R => (toAlbert X).1 0) he
  simp [albertE] at h0

theorem f4WeylSwap01_not_in_torus : ∀ ψ : Fin 4 → ℝ, f4WeylSwap01 ≠ f4TorusSO8 ψ := fun ψ h =>
  f4WeylSwap01_not_in_stabE0 (h ▸ f4TorusSO8_mem_stabE0 ψ)

/-- Sanity check: `f4RealGivens12 (π / 4)`, `f4WeylSwap12`, and `f4WeylSwap01 ∉ Spin(9)` all lie
strictly outside `f4TorusSO8`, yet are realized by `f4Exp` and conjugate into `f4TorusSO8`. -/
theorem compactF4_concrete_sanity :
    ((∀ ψ : Fin 4 → ℝ, (f4RealGivens12 (Real.pi / 4)).1 ≠ f4TorusSO8 ψ) ∧
      (∃ X : F4LieAlg, f4Exp X 1 = (f4RealGivens12 (Real.pi / 4)).1) ∧
      (∃ (h : CompactF4) (ψ : Fin 4 → ℝ), h * (f4RealGivens12 (Real.pi / 4)).1 * h⁻¹ = f4TorusSO8 ψ)) ∧
    ((∀ ψ : Fin 4 → ℝ, f4WeylSwap12 ≠ f4TorusSO8 ψ) ∧
      (∃ X : F4LieAlg, f4Exp X 1 = f4WeylSwap12) ∧
      (∃ (h : CompactF4) (ψ : Fin 4 → ℝ), h * f4WeylSwap12 * h⁻¹ = f4TorusSO8 ψ)) ∧
    (f4WeylSwap01 ∉ f4StabE0 ∧
      (∃ X : F4LieAlg, f4Exp X 1 = f4WeylSwap01) ∧
      (∃ (h : CompactF4) (ψ : Fin 4 → ℝ), h * f4WeylSwap01 * h⁻¹ = f4TorusSO8 ψ)) :=
  ⟨⟨givens12_conj_torus_sanity.1, f4Exp_surjective _, compactF4_maximal_torus_conjugacy _⟩,
   ⟨f4WeylSwap12_not_in_torus, f4Exp_surjective _, compactF4_maximal_torus_conjugacy _⟩,
   ⟨f4WeylSwap01_not_in_stabE0, f4Exp_surjective _, compactF4_maximal_torus_conjugacy _⟩⟩

/-- **Master Summary Theorem:** unconditional exponential surjectivity, full-group and
dominant-chamber maximal-torus conjugacy, class-function determination on `T⁴`, and non-trivial
off-torus / off-`Spin(9)` witnesses for `CompactF4`. -/
theorem compact_f4_exp_and_torus_conjugacy_master :
    (∀ g : CompactF4, ∃ X : F4LieAlg, f4Exp X 1 = g) ∧
    (∀ g : CompactF4, ∃ (h : CompactF4) (ψ : Fin 4 → ℝ), h * g * h⁻¹ = f4TorusSO8 ψ) ∧
    (∀ g : CompactF4, ∃ (h : CompactF4) (ψ : Fin 4 → ℝ),
      IsDominantF4Cartan ψ ∧ h * g * h⁻¹ = f4TorusSO8 ψ) ∧
    (∀ (f₁ f₂ : CompactF4 → ℝ),
      (∀ h g : CompactF4, f₁ (h * g * h⁻¹) = f₁ g) →
      (∀ h g : CompactF4, f₂ (h * g * h⁻¹) = f₂ g) →
      ((∀ g : CompactF4, f₁ g = f₂ g) ↔ (∀ ψ : Fin 4 → ℝ, f₁ (f4TorusSO8 ψ) = f₂ (f4TorusSO8 ψ)))) ∧
    ((∀ ψ : Fin 4 → ℝ, (f4RealGivens12 (Real.pi / 4)).1 ≠ f4TorusSO8 ψ) ∧
      (∀ ψ : Fin 4 → ℝ, f4WeylSwap12 ≠ f4TorusSO8 ψ) ∧
      f4WeylSwap01 ∉ f4StabE0) :=
  ⟨f4Exp_surjective, compactF4_maximal_torus_conjugacy, compactF4_maximal_torus_conjugacy_dominant,
   fun f₁ f₂ h₁ h₂ => compactF4_conj_invariant_eq_iff_torus f₁ f₂ h₁ h₂,
   ⟨givens12_conj_torus_sanity.1, f4WeylSwap12_not_in_torus, f4WeylSwap01_not_in_stabE0⟩⟩

end
end EverythingIsALie.CompactLie.F4Group
