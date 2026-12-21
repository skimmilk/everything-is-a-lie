/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.F4.ComplexRootSystem

/-!
# Uniform Kronecker Tensor Carrier for Compact `F₄` Representations

For every dominant weight label `lam : Fin 4 → ℕ`, constructs the finite-dimensional Hermitian
Kronecker tensor carrier
`F4TensorSpace lam = (ℂ⁵²)^{⊗ lam 0} ⊗ (ℂ²⁷)^{⊗ (3 * lam 1)} ⊗ (ℂ²⁷)^{⊗ (2 * lam 2)} ⊗ (ℂ²⁷)^{⊗ lam 3}`
with simultaneous:
- unitary `CompactF4` group action `f4TensorAct lam : CompactF4 →* Matrix.unitaryGroup (F4TensorIdx lam) ℂ`
  and `f4TensorGroupAct lam : CompactF4 →* Module.End ℂ (F4TensorSpace lam)`;
- `*-`preserving `F4C` Lie-module action `LieModule ℂ F4C (F4TensorSpace lam)`;
- exact diagonalization of `f4CartanH v` and `f4TorusSO8 ψ` with weights `f4TensorWt lam`;
- exact exponential compatibility `f4TensorGroupAct lam (f4Exp D t) = exp (t • dρ(D))` and
  `f4Exp_preserves_lieSubmodule`: every `F4C`-submodule is invariant under `f4Exp D t`.
-/

namespace EverythingIsALie.CompactLie.F4Haar
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open LieAlgebra LieModule EverythingIsALie.Lie EverythingIsALie.CompactLie.F4Group
open EverythingIsALie.CompactLie.F4Weyl
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

/-! ### 1. Factor Indexing, Kronecker Matrices, and Unitary `CompactF4` Action -/

/-- Factor positions for `(ℂ⁵²)^{⊗ lam 0} ⊗ (ℂ²⁷)^{⊗ 3 lam 1} ⊗ (ℂ²⁷)^{⊗ 2 lam 2} ⊗ (ℂ²⁷)^{⊗ lam 3}`. -/
abbrev F4FactorTag (lam : Fin 4 → ℕ) : Type :=
  Fin (lam 0) ⊕ (Fin (lam 1) × Fin 3) ⊕ (Fin (lam 2) × Fin 2) ⊕ Fin (lam 3)

/-- Index set of each tensor factor (`Fin 52` for adjoint factors, `Fin 27` for Albert factors). -/
def F4FactorIdx (lam : Fin 4 → ℕ) : F4FactorTag lam → Type
  | Sum.inl _ => Fin 52
  | Sum.inr _ => Fin 27

instance instFintypeF4FactorIdx (lam : Fin 4 → ℕ) (r : F4FactorTag lam) : Fintype (F4FactorIdx lam r) := by
  cases r <;> exact inferInstanceAs (Fintype (Fin _))

instance instDecidableEqF4FactorIdx (lam : Fin 4 → ℕ) (r : F4FactorTag lam) : DecidableEq (F4FactorIdx lam r) := by
  cases r <;> exact inferInstanceAs (DecidableEq (Fin _))

/-- Basis index type and Hermitian tensor carrier `F4TensorSpace lam`. -/
abbrev F4TensorIdx (lam : Fin 4 → ℕ) : Type := ∀ r : F4FactorTag lam, F4FactorIdx lam r
abbrev F4TensorSpace (lam : Fin 4 → ℕ) : Type := EuclideanSpace ℂ (F4TensorIdx lam)

def f4FactorGroupMat (lam : Fin 4 → ℕ) (g : CompactF4) :
    ∀ r : F4FactorTag lam, Matrix (F4FactorIdx lam r) (F4FactorIdx lam r) ℂ
  | Sum.inl _ => f4StdMat52 g
  | Sum.inr _ => f4StdMat27 g

def f4FactorLieMat (lam : Fin 4 → ℕ) (Z : F4C) :
    ∀ r : F4FactorTag lam, Matrix (F4FactorIdx lam r) (F4FactorIdx lam r) ℂ
  | Sum.inl _ => f4StdLie52 Z
  | Sum.inr _ => f4StdLie27 Z

def f4FactorWt (lam : Fin 4 → ℕ) : ∀ r : F4FactorTag lam, F4FactorIdx lam r → (Fin 4 → ℝ)
  | Sum.inl _ => f4Wt52
  | Sum.inr _ => f4Wt27

/-- Kronecker group matrix, Kronecker Lie matrix, and weight function on `F4TensorIdx lam`. -/
def f4TensorGroupMat (lam : Fin 4 → ℕ) (g : CompactF4) :
    Matrix (F4TensorIdx lam) (F4TensorIdx lam) ℂ :=
  Matrix.of fun α β => ∏ r : F4FactorTag lam, f4FactorGroupMat lam g r (α r) (β r)

def f4TensorLieMat (lam : Fin 4 → ℕ) (Z : F4C) :
    Matrix (F4TensorIdx lam) (F4TensorIdx lam) ℂ :=
  Matrix.of fun α β => ∑ r : F4FactorTag lam,
    f4FactorLieMat lam Z r (α r) (β r) *
      ∏ s ∈ Finset.univ.erase r, if α s = β s then (1 : ℂ) else 0

def f4TensorWt (lam : Fin 4 → ℕ) (α : F4TensorIdx lam) : Fin 4 → ℝ :=
  ∑ r : F4FactorTag lam, f4FactorWt lam r (α r)

private lemma f4FactorGroupMat_one (lam : Fin 4 → ℕ) (r : F4FactorTag lam) : f4FactorGroupMat lam 1 r = 1 := by
  cases r with | inl _ => exact f4StdMat52_one | inr _ => exact f4StdMat27_one
private lemma f4FactorGroupMat_mul (lam : Fin 4 → ℕ) (g h : CompactF4) (r : F4FactorTag lam) :
    f4FactorGroupMat lam (g * h) r = f4FactorGroupMat lam g r * f4FactorGroupMat lam h r := by
  cases r with | inl _ => exact f4StdMat52_mul g h | inr _ => exact f4StdMat27_mul g h
private lemma f4FactorGroupMat_conjTranspose_mul (lam : Fin 4 → ℕ) (g : CompactF4) (r : F4FactorTag lam) :
    (f4FactorGroupMat lam g r)ᴴ * f4FactorGroupMat lam g r = 1 := by
  cases r with | inl _ => exact f4StdMat52_conjTranspose_mul g | inr _ => exact f4StdMat27_conjTranspose_mul g

lemma f4TensorGroupMat_one (lam : Fin 4 → ℕ) : f4TensorGroupMat lam 1 = 1 := by
  ext α β; simp only [f4TensorGroupMat, Matrix.of_apply, f4FactorGroupMat_one, Matrix.one_apply]
  by_cases h : α = β
  · subst h; simp
  · obtain ⟨r, hr⟩ : ∃ r, α r ≠ β r := by by_contra! hall; exact h (funext hall)
    rw [if_neg h]; exact Finset.prod_eq_zero (Finset.mem_univ r) (if_neg hr)

lemma f4TensorGroupMat_mul (lam : Fin 4 → ℕ) (g h : CompactF4) :
    f4TensorGroupMat lam (g * h) = f4TensorGroupMat lam g * f4TensorGroupMat lam h := by
  ext α β; simp only [f4TensorGroupMat, Matrix.mul_apply, Matrix.of_apply, f4FactorGroupMat_mul]
  rw [show (∏ r : F4FactorTag lam, ∑ k : F4FactorIdx lam r, f4FactorGroupMat lam g r (α r) k * f4FactorGroupMat lam h r k (β r)) =
      ∑ γ : F4TensorIdx lam, ∏ r : F4FactorTag lam, f4FactorGroupMat lam g r (α r) (γ r) * f4FactorGroupMat lam h r (γ r) (β r) from
    Fintype.prod_sum (fun r k => f4FactorGroupMat lam g r (α r) k * f4FactorGroupMat lam h r k (β r))]
  exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib

lemma f4TensorGroupMat_conjTranspose_mul (lam : Fin 4 → ℕ) (g : CompactF4) :
    (f4TensorGroupMat lam g)ᴴ * f4TensorGroupMat lam g = 1 := by
  ext α β; rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm (γ : F4TensorIdx lam) : (f4TensorGroupMat lam g)ᴴ α γ * f4TensorGroupMat lam g γ β =
      ∏ r : F4FactorTag lam, (f4FactorGroupMat lam g r)ᴴ (α r) (γ r) * f4FactorGroupMat lam g r (γ r) (β r) := by
    simp only [Matrix.conjTranspose_apply, f4TensorGroupMat, Matrix.of_apply, star_prod, Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun r k => (f4FactorGroupMat lam g r)ᴴ (α r) k * f4FactorGroupMat lam g r k (β r))]
  have h1 (r : F4FactorTag lam) : ∑ k : F4FactorIdx lam r, (f4FactorGroupMat lam g r)ᴴ (α r) k * f4FactorGroupMat lam g r k (β r) =
      if α r = β r then (1 : ℂ) else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun (f4FactorGroupMat_conjTranspose_mul lam g r) (α r)) (β r)
  simp_rw [h1]; by_cases h : α = β
  · subst h; simp
  · obtain ⟨r, hr⟩ : ∃ r, α r ≠ β r := by by_contra! hall; exact h (funext hall)
    rw [if_neg h]; exact Finset.prod_eq_zero (Finset.mem_univ r) (if_neg hr)

/-- Unitary matrix representation `CompactF4 →* U(F4TensorIdx lam)` and endomorphism action on `F4TensorSpace lam`. -/
def f4TensorAct (lam : Fin 4 → ℕ) : CompactF4 →* Matrix.unitaryGroup (F4TensorIdx lam) ℂ where
  toFun g := ⟨f4TensorGroupMat lam g, Matrix.mem_unitaryGroup_iff'.mpr (f4TensorGroupMat_conjTranspose_mul lam g)⟩
  map_one' := Subtype.ext (f4TensorGroupMat_one lam)
  map_mul' g h := Subtype.ext (f4TensorGroupMat_mul lam g h)

def f4TensorGroupAct (lam : Fin 4 → ℕ) : CompactF4 →* Module.End ℂ (F4TensorSpace lam) where
  toFun g := Matrix.toEuclideanLin (f4TensorGroupMat lam g)
  map_one' := LinearMap.ext fun v => WithLp.ofLp_injective _ (by change f4TensorGroupMat lam 1 *ᵥ v.ofLp = v.ofLp; rw [f4TensorGroupMat_one, Matrix.one_mulVec])
  map_mul' g h := LinearMap.ext fun v => WithLp.ofLp_injective _ (by
    change f4TensorGroupMat lam (g * h) *ᵥ v.ofLp = f4TensorGroupMat lam g *ᵥ (f4TensorGroupMat lam h *ᵥ v.ofLp)
    rw [f4TensorGroupMat_mul, Matrix.mulVec_mulVec])

/-! ### 2. `*-`Preserving `F4C` Lie-Module Structure on `F4TensorSpace lam` -/

private lemma f4FactorLieMat_add (lam : Fin 4 → ℕ) (Z W : F4C) (r : F4FactorTag lam) :
    f4FactorLieMat lam (Z + W) r = f4FactorLieMat lam Z r + f4FactorLieMat lam W r := by
  cases r with
  | inl _ => exact f4StdLie52_add Z W
  | inr _ => simp only [f4FactorLieMat, f4StdLie27]; change f4WittU27ᴴ * (Z.1 + W.1) * f4WittU27 = _; rw [Matrix.mul_add, Matrix.add_mul]; rfl
private lemma f4FactorLieMat_smul (lam : Fin 4 → ℕ) (c : ℂ) (Z : F4C) (r : F4FactorTag lam) :
    f4FactorLieMat lam (c • Z) r = c • f4FactorLieMat lam Z r := by
  cases r with
  | inl _ => exact f4StdLie52_smul c Z
  | inr _ => simp only [f4FactorLieMat, f4StdLie27]; change f4WittU27ᴴ * (c • Z.1) * f4WittU27 = _; rw [Matrix.mul_smul, Matrix.smul_mul]; rfl
private lemma f4FactorLieMat_conjTranspose (lam : Fin 4 → ℕ) (Z : F4C) (r : F4FactorTag lam) :
    (f4FactorLieMat lam Z r)ᴴ = f4FactorLieMat lam (f4ConjTranspose Z) r := by
  cases r with | inl _ => exact f4StdLie52_conjTranspose Z | inr _ => exact f4StdLie27_conjTranspose Z
private lemma f4FactorLieMat_bracket (lam : Fin 4 → ℕ) (Z W : F4C) (r : F4FactorTag lam) :
    f4FactorLieMat lam ⁅Z, W⁆ r = f4FactorLieMat lam Z r * f4FactorLieMat lam W r - f4FactorLieMat lam W r * f4FactorLieMat lam Z r := by
  cases r with | inl _ => exact f4StdLie52_bracket Z W | inr _ => exact f4StdLie27_bracket Z W

lemma f4TensorLieMat_add (lam : Fin 4 → ℕ) (Z W : F4C) :
    f4TensorLieMat lam (Z + W) = f4TensorLieMat lam Z + f4TensorLieMat lam W := by
  ext α β; simp only [f4TensorLieMat, Matrix.add_apply, Matrix.of_apply, f4FactorLieMat_add, add_mul, Finset.sum_add_distrib]

lemma f4TensorLieMat_smul (lam : Fin 4 → ℕ) (c : ℂ) (Z : F4C) :
    f4TensorLieMat lam (c • Z) = c • f4TensorLieMat lam Z := by
  ext α β; simp only [f4TensorLieMat, Matrix.smul_apply, Matrix.of_apply, f4FactorLieMat_smul, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma f4TensorLieMat_conjTranspose (lam : Fin 4 → ℕ) (Z : F4C) :
    (f4TensorLieMat lam Z)ᴴ = f4TensorLieMat lam (f4ConjTranspose Z) := by
  ext α β; simp only [Matrix.conjTranspose_apply, f4TensorLieMat, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h1 : star (f4FactorLieMat lam Z r (β r) (α r)) = f4FactorLieMat lam (f4ConjTranspose Z) r (α r) (β r) := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (f4FactorLieMat_conjTranspose lam Z r) (α r)) (β r)
  have h2 : star (∏ s ∈ Finset.univ.erase r, if β s = α s then (1 : ℂ) else 0) =
      ∏ s ∈ Finset.univ.erase r, if α s = β s then (1 : ℂ) else 0 := by
    rw [star_prod]; exact Finset.prod_congr rfl fun s _ => by by_cases h : α s = β s <;> simp [h, Ne.symm]
  rw [star_mul', h1, h2]

lemma f4TensorLieMat_bracket (lam : Fin 4 → ℕ) (Z W : F4C) :
    f4TensorLieMat lam ⁅Z, W⁆ = f4TensorLieMat lam Z * f4TensorLieMat lam W - f4TensorLieMat lam W * f4TensorLieMat lam Z := by
  classical
  let term (X : F4C) (r : F4FactorTag lam) : Matrix (F4TensorIdx lam) (F4TensorIdx lam) ℂ :=
    fun α β => f4FactorLieMat lam X r (α r) (β r) * ∏ s ∈ Finset.univ.erase r, if α s = β s then (1 : ℂ) else 0
  have hmul (X Y : F4C) (r q : F4FactorTag lam) :
      term X r * term Y q = if r = q then Matrix.of fun α β => (f4FactorLieMat lam X r * f4FactorLieMat lam Y r) (α r) (β r) * ∏ s ∈ Finset.univ.erase r, if α s = β s then (1 : ℂ) else 0
        else Matrix.of fun α β => f4FactorLieMat lam X r (α r) (β r) * f4FactorLieMat lam Y q (α q) (β q) * ∏ s ∈ (Finset.univ.erase r).erase q, if α s = β s then (1 : ℂ) else 0 := by
    ext α β; by_cases hrq : r = q
    · subst hrq; rw [if_pos rfl, Matrix.mul_apply, Matrix.of_apply]
      have hupd (γ : F4TensorIdx lam) : term X r α γ * term Y r γ β =
          if ∀ s ≠ r, γ s = α s then f4FactorLieMat lam X r (α r) (γ r) * f4FactorLieMat lam Y r (γ r) (β r) * ∏ s ∈ Finset.univ.erase r, if α s = β s then (1 : ℂ) else 0 else 0 := by
        dsimp only [term]; by_cases hall : ∀ s ≠ r, γ s = α s
        · rw [if_pos hall, Finset.prod_eq_one fun s hs => if_pos (hall s (Finset.mem_erase.mp hs).1).symm, Finset.prod_congr rfl fun s hs => by rw [hall s (Finset.mem_erase.mp hs).1]]; ring
        · rw [if_neg hall]; push Not at hall; obtain ⟨s, hsr, hsne⟩ := hall; rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hsr, Finset.mem_univ s⟩) (if_neg (Ne.symm hsne))]; ring
      have hsf : (∑ γ : F4TensorIdx lam, if ∀ s ≠ r, γ s = α s then
          f4FactorLieMat lam X r (α r) (γ r) * f4FactorLieMat lam Y r (γ r) (β r) * ∏ s ∈ Finset.univ.erase r, if α s = β s then (1 : ℂ) else 0 else 0) =
          ∑ γ ∈ Finset.univ.filter (fun γ : F4TensorIdx lam => ∀ s ≠ r, γ s = α s),
          f4FactorLieMat lam X r (α r) (γ r) * f4FactorLieMat lam Y r (γ r) (β r) * ∏ s ∈ Finset.univ.erase r, if α s = β s then (1 : ℂ) else 0 :=
        (Finset.sum_filter _ _).symm
      rw [Finset.sum_congr rfl fun γ _ => hupd γ, hsf, ← Finset.sum_mul]; congr 1; rw [Matrix.mul_apply]
      exact Finset.sum_bij (fun γ _ => γ r) (fun _ _ => Finset.mem_univ _)
        (fun γ₁ h₁ γ₂ h₂ heq => funext fun s => by by_cases hsr : s = r; { subst hsr; exact heq }; { rw [(Finset.mem_filter.mp h₁).2 s hsr, (Finset.mem_filter.mp h₂).2 s hsr] })
        (fun S _ => ⟨Function.update α r S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s hsr => Function.update_of_ne hsr _ _⟩, Function.update_self r S α⟩) (fun _ _ => rfl)
    · rw [if_neg hrq, Matrix.mul_apply, Matrix.of_apply]
      let γ₀ : F4TensorIdx lam := Function.update α r (β r)
      rw [Finset.sum_eq_single γ₀]
      · dsimp only [term, γ₀]; rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hrq, Finset.mem_univ q⟩),
          ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hrq, Finset.mem_univ r⟩),
          Function.update_self, Function.update_of_ne (Ne.symm hrq), if_pos rfl, if_pos rfl,
          Finset.prod_eq_one fun s hs => if_pos (Function.update_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1 _ _).symm,
          Finset.prod_congr rfl fun s hs => by rw [Function.update_of_ne (Finset.mem_erase.mp hs).1], Finset.erase_right_comm]; ring
      · intro γ _ hne; dsimp only [term]; obtain ⟨s, hs⟩ : ∃ s, γ s ≠ γ₀ s := by by_contra! hall; exact hne (funext hall)
        by_cases hsr : s = r
        · subst hsr; dsimp only [γ₀] at hs; rw [Function.update_self] at hs; rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hrq, Finset.mem_univ s⟩) (if_neg hs)]; ring
        · dsimp only [γ₀] at hs; rw [Function.update_of_ne hsr] at hs; rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hsr, Finset.mem_univ s⟩) (if_neg (Ne.symm hs))]; ring
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hsum (X : F4C) : f4TensorLieMat lam X = ∑ r : F4FactorTag lam, term X r := by ext α β; rw [Matrix.sum_apply]; rfl
  rw [hsum ⁅Z, W⁆, hsum Z, hsum W, Finset.sum_mul, Finset.sum_mul]; simp_rw [Finset.mul_sum]; conv_rhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r _ => ?_; rw [← Finset.sum_sub_distrib, Finset.sum_eq_single r]
  · rw [hmul Z W r r, hmul W Z r r, if_pos rfl, if_pos rfl]; ext α β
    change term ⁅Z, W⁆ r α β = _ - _; simp only [term, f4FactorLieMat_bracket, Matrix.sub_apply, Matrix.of_apply, sub_mul]
  · intro q _ hqr; rw [hmul Z W r q, hmul W Z q r, if_neg (Ne.symm hqr), if_neg hqr]; ext α β; change _ - _ = (0 : ℂ); simp only [Matrix.of_apply]; rw [Finset.erase_right_comm]; ring
  · intro h; exact (h (Finset.mem_univ _)).elim

instance instLieRingModuleF4CTensor (lam : Fin 4 → ℕ) : LieRingModule F4C (F4TensorSpace lam) where
  bracket Z v := Matrix.toEuclideanLin (f4TensorLieMat lam Z) v
  add_lie Z W v := by change Matrix.toEuclideanLin (f4TensorLieMat lam (Z + W)) v = _; rw [f4TensorLieMat_add, map_add, LinearMap.add_apply]
  lie_add Z u v := map_add _ u v
  leibniz_lie Z W v := WithLp.ofLp_injective _ <| funext fun α => by
    change (f4TensorLieMat lam Z *ᵥ (f4TensorLieMat lam W *ᵥ v.ofLp)) α =
      (f4TensorLieMat lam ⁅Z, W⁆ *ᵥ v.ofLp) α + (f4TensorLieMat lam W *ᵥ (f4TensorLieMat lam Z *ᵥ v.ofLp)) α
    rw [f4TensorLieMat_bracket, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, sub_add_cancel]

instance instLieModuleF4CTensor (lam : Fin 4 → ℕ) : LieModule ℂ F4C (F4TensorSpace lam) where
  smul_lie c Z v := by change Matrix.toEuclideanLin (f4TensorLieMat lam (c • Z)) v = _; rw [f4TensorLieMat_smul, map_smul, LinearMap.smul_apply]; rfl
  lie_smul c Z v := map_smul _ c v

/-! ### 3. Diagonalization on `f4CartanH` and `f4TorusSO8` -/

theorem f4TensorLieMat_cartanH (lam : Fin 4 → ℕ) (v : Fin 4 → ℂ) :
    f4TensorLieMat lam (f4CartanH v) = Matrix.diagonal fun α : F4TensorIdx lam => dotProduct (fun k => (f4TensorWt lam α k : ℂ)) v := by
  have hfac (r : F4FactorTag lam) : f4FactorLieMat lam (f4CartanH v) r = Matrix.diagonal fun k => dotProduct (fun j => (f4FactorWt lam r k j : ℂ)) v := by
    cases r with | inl _ => exact f4StdLie52_cartanH v | inr _ => exact f4StdLie27_cartanH v
  ext α β; simp only [f4TensorLieMat, Matrix.of_apply, hfac, Matrix.diagonal_apply]
  by_cases h : α = β
  · subst h; simp only [↓reduceIte, Finset.prod_const_one, mul_one, f4TensorWt, dotProduct, Finset.sum_apply, Complex.ofReal_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  · rw [if_neg h]; refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hr : α r = β r
    · obtain ⟨s, hs⟩ : ∃ s, α s ≠ β s := by by_contra! hall; exact h (funext hall)
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun heq => hs (by subst heq; exact hr), Finset.mem_univ s⟩) (if_neg hs), mul_zero]
    · rw [if_neg hr, zero_mul]

theorem f4TensorGroupMat_torusSO8 (lam : Fin 4 → ℕ) (ψ : Fin 4 → ℝ) :
    f4TensorGroupMat lam (f4TorusSO8 ψ) = Matrix.diagonal fun α : F4TensorIdx lam => Complex.exp (((dotProduct (f4TensorWt lam α) ψ : ℝ) : ℂ) * Complex.I) := by
  have hfac (r : F4FactorTag lam) : f4FactorGroupMat lam (f4TorusSO8 ψ) r =
      Matrix.diagonal fun k => Complex.exp (((dotProduct (f4FactorWt lam r k) ψ : ℝ) : ℂ) * Complex.I) := by
    cases r with | inl _ => exact f4StdMat52_torusSO8 ψ | inr _ => exact f4StdMat27_torusSO8 ψ
  ext α β; simp only [f4TensorGroupMat, Matrix.of_apply, hfac, Matrix.diagonal_apply]
  by_cases h : α = β
  · subst h; simp only [↓reduceIte, ← Complex.exp_sum, f4TensorWt, sum_dotProduct, Complex.ofReal_sum, Finset.sum_mul]
  · obtain ⟨r, hr⟩ : ∃ r, α r ≠ β r := by by_contra! hall; exact h (funext hall)
    rw [if_neg h]; exact Finset.prod_eq_zero (Finset.mem_univ r) (if_neg hr)

/-! ### 4. Exponential Compatibility and `f4Exp`-Invariance of Every `F4C`-Submodule -/

lemma hasDerivAt_f4StdMat27_exp (D : F4LieAlg) (i j : Fin 27) :
    HasDerivAt (fun t : ℝ => f4StdMat27 (f4Exp D t) i j) (f4StdLie27 (f4OfReal D) i j) 0 := by
  have hd (k l : Fin 27) : HasDerivAt (fun t : ℝ => (f4Exp D t).1.1 k l) (D.1 k l) 0 := by
    have heq : (fun t : ℝ => (f4Exp D t).1.1 k l) = fun t => NormedSpace.exp (t • mat27CLM D.1) (Pi.single l 1) k := rfl
    rw [heq]
    refine (hasDerivAt_pi.mp ((ContinuousLinearMap.apply ℝ Vec27R (Pi.single l 1)).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_smul_const' (mat27CLM D.1) 0)) k).congr_deriv ?_
    simp [mat27CLM]
  have hval (t : ℝ) : f4StdMat27 (f4Exp D t) i j = ∑ l : Fin 27, ∑ k : Fin 27, f4WittU27ᴴ i k * ((f4Exp D t).1.1 k l : ℂ) * f4WittU27 l j := by
    simp only [f4StdMat27, Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul]
  have hLval : f4StdLie27 (f4OfReal D) i j = ∑ l : Fin 27, ∑ k : Fin 27, f4WittU27ᴴ i k * (D.1 k l : ℂ) * f4WittU27 l j := by
    simp only [f4StdLie27, f4OfReal, Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul]
  simp_rw [hval, hLval]
  exact HasDerivAt.fun_sum fun l _ => HasDerivAt.fun_sum fun k _ =>
    ((by simpa using (hd k l).ofReal_comp : HasDerivAt (fun t : ℝ => ((f4Exp D t).1.1 k l : ℂ)) (D.1 k l : ℂ) 0).const_mul (f4WittU27ᴴ i k)).mul_const (f4WittU27 l j)

lemma hasDerivAt_f4StdMat52_exp (D : F4LieAlg) (i j : Fin 52) :
    HasDerivAt (fun t : ℝ => f4StdMat52 (f4Exp D t) i j) (f4StdLie52 (f4OfReal D) i j) 0 := by
  let A : Vec52R →L[ℝ] Vec52R := adCLMOf f4Bracket52 f4Bracket52_add_right f4Bracket52_smul_right (f4ToVec52 D)
  have hd (k l : Fin 52) : HasDerivAt (fun t : ℝ => (f4AdO52 (f4Exp D t)).1 k l) (f4AdMat D k l) 0 := by
    have heq : (fun t : ℝ => (f4AdO52 (f4Exp D t)).1 k l) = fun t => NormedSpace.exp (t • A) (Pi.single l 1) k :=
      funext fun t => by
        have h := f4AdO52_f4Exp_eq (f4ToVec52 D) t (Pi.single l 1)
        rw [LinearEquiv.symm_apply_apply] at h; rw [← h, Matrix.mulVec_single_one]; rfl
    rw [heq]
    refine (hasDerivAt_pi.mp ((ContinuousLinearMap.apply ℝ Vec52R (Pi.single l 1)).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_exp_smul_const' A 0)) k).congr_deriv ?_
    change (A (NormedSpace.exp ((0 : ℝ) • A) (Pi.single l 1))) k = _
    rw [zero_smul, NormedSpace.exp_zero, one_apply_eq_self, show A (Pi.single l 1) = f4AdMat D *ᵥ Pi.single l 1 from (f4AdMat_mulVec D _).symm, Matrix.mulVec_single_one]; rfl
  have hval (t : ℝ) : f4StdMat52 (f4Exp D t) i j = ∑ l : Fin 52, ∑ k : Fin 52, f4WittU52ᴴ i k * ((f4AdO52 (f4Exp D t)).1 k l : ℂ) * f4WittU52 l j := by
    simp only [f4StdMat52, Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul]
  have hLval : f4StdLie52 (f4OfReal D) i j = ∑ l : Fin 52, ∑ k : Fin 52, f4WittU52ᴴ i k * (f4AdMat D k l : ℂ) * f4WittU52 l j := by
    have hm : f4AdMatC (f4OfReal D) = (f4AdMat D).map Complex.ofReal := by
      rw [f4AdMatC, f4Re_ofReal, f4Im_ofReal, show f4AdMat 0 = 0 by simpa using f4AdMat_smul 0 0,
        show (0 : Mat52R).map Complex.ofReal = 0 from Matrix.ext fun _ _ => by simp, smul_zero, add_zero]
    rw [f4StdLie52, hm]; simp only [Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul]
  simp_rw [hval, hLval]
  exact HasDerivAt.fun_sum fun l _ => HasDerivAt.fun_sum fun k _ =>
    ((by simpa using (hd k l).ofReal_comp : HasDerivAt (fun t : ℝ => ((f4AdO52 (f4Exp D t)).1 k l : ℂ)) (f4AdMat D k l : ℂ) 0).const_mul (f4WittU52ᴴ i k)).mul_const (f4WittU52 l j)

lemma hasDerivAt_f4TensorGroupMat_exp (lam : Fin 4 → ℕ) (D : F4LieAlg) (α β : F4TensorIdx lam) :
    HasDerivAt (fun t : ℝ => f4TensorGroupMat lam (f4Exp D t) α β) (f4TensorLieMat lam (f4OfReal D) α β) 0 := by
  have hf (r : F4FactorTag lam) : HasDerivAt (fun t : ℝ => f4FactorGroupMat lam (f4Exp D t) r (α r) (β r)) (f4FactorLieMat lam (f4OfReal D) r (α r) (β r)) 0 := by
    cases r with | inl _ => exact hasDerivAt_f4StdMat52_exp D _ _ | inr _ => exact hasDerivAt_f4StdMat27_exp D _ _
  have h1 (s : F4FactorTag lam) : f4FactorGroupMat lam (f4Exp D 0) s (α s) (β s) = if α s = β s then 1 else 0 := by
    rw [f4Exp_zero, f4FactorGroupMat_one, Matrix.one_apply]
  refine (HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (F4FactorTag lam))) fun r _ => hf r).congr_deriv ?_
  unfold f4TensorLieMat; refine Finset.sum_congr rfl fun r _ => ?_; rw [smul_eq_mul, mul_comm]; congr 1
  exact Finset.prod_congr rfl fun s _ => h1 s

private lemma hasDerivAt_matrix_toEuclideanCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    {γ : ℝ → Matrix ι ι ℂ} {M : Matrix ι ι ℂ} (hd : ∀ α β, HasDerivAt (fun t : ℝ => γ t α β) (M α β) 0) :
    HasDerivAt (fun t : ℝ => LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (γ t)))
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)) 0 := by
  let toCLM : (ι → ι → ℂ) →ₗ[ℂ] (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
    { toFun := fun A => LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Matrix.of A))
      map_add' := fun A₁ A₂ => ContinuousLinearMap.ext fun w => by change Matrix.toEuclideanLin (Matrix.of A₁ + Matrix.of A₂) w = _; rw [map_add]; rfl
      map_smul' := fun c A => ContinuousLinearMap.ext fun w => by change Matrix.toEuclideanLin (c • Matrix.of A) w = _; rw [map_smul]; rfl }
  exact (LinearMap.toContinuousLinearMap toCLM).restrictScalars ℝ |>.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_pi.mpr fun α => hasDerivAt_pi.mpr fun β => hd α β)

/-- **Exponential Compatibility:** `f4TensorGroupAct lam (f4Exp D t) = exp (t • dρ(D))`. -/
theorem f4TensorGroupAct_f4Exp_eq_exp (lam : Fin 4 → ℕ) (D : F4LieAlg) (t : ℝ) :
    LinearMap.toContinuousLinearMap (f4TensorGroupAct lam (f4Exp D t)) =
      NormedSpace.exp (t • LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (f4TensorLieMat lam (f4OfReal D)))) := by
  let P : ℝ → (F4TensorSpace lam →L[ℂ] F4TensorSpace lam) := fun u => LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (f4TensorGroupMat lam (f4Exp D u)))
  let A : F4TensorSpace lam →L[ℂ] F4TensorSpace lam := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (f4TensorLieMat lam (f4OfReal D)))
  have hP0 : P 0 = 1 := ContinuousLinearMap.ext fun w => by change f4TensorGroupAct lam (f4Exp D 0) w = w; rw [f4Exp_zero, map_one]; rfl
  have hPadd (s u : ℝ) : P (s + u) = P s * P u := ContinuousLinearMap.ext fun w => by
    change f4TensorGroupAct lam (f4Exp D (s + u)) w = f4TensorGroupAct lam (f4Exp D s) (f4TensorGroupAct lam (f4Exp D u) w)
    rw [f4Exp_add, map_mul]; rfl
  have hPderiv0 : HasDerivAt P A 0 := hasDerivAt_matrix_toEuclideanCLM (hasDerivAt_f4TensorGroupMat_exp lam D)
  have hPneg (s : ℝ) : HasDerivAt (fun u : ℝ => P (-u)) (-(P (-s) * A)) s := by
    have hneg0 : HasDerivAt (fun h : ℝ => P (-h)) (-A) 0 := ((show HasDerivAt P A (-(0 : ℝ)) by rw [neg_zero]; exact hPderiv0).scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).congr_deriv (neg_one_smul ℝ A)
    have h0' : HasDerivAt (fun h => P (-s) * P (-h)) (P (-s) * (-A)) ((fun x : ℝ => x - s) s) := by dsimp only; rw [sub_self]; exact hneg0.const_mul (P (-s))
    have hshift : HasDerivAt (fun u : ℝ => P (-s) * P (-(u - s))) (P (-s) * (-A)) s := (h0'.scomp (h := fun x : ℝ => x - s) s ((hasDerivAt_id' s).sub_const s)).congr_deriv (one_smul ℝ _)
    rw [show (fun u : ℝ => P (-s) * P (-(u - s))) = fun u => P (-u) from funext fun u => by rw [← hPadd, show -s + -(u - s) = -u by ring]] at hshift
    exact hshift.congr_deriv (ContinuousLinearMap.ext fun w => by simp)
  let F : ℝ → (F4TensorSpace lam →L[ℂ] F4TensorSpace lam) := fun u => P (-u) * NormedSpace.exp (u • A)
  have hFd (s : ℝ) : HasDerivAt F 0 s := ((hPneg s).mul (hasDerivAt_exp_smul_const' A s)).congr_deriv (ContinuousLinearMap.ext fun w => by simp)
  have h1 : P t * F t = P t * 1 := by
    rw [is_const_of_deriv_eq_zero (fun s => (hFd s).differentiableAt) (fun s => (hFd s).deriv) t 0]
    dsimp only [F]; rw [neg_zero, hP0, zero_smul ℝ A, NormedSpace.exp_zero, one_mul]
  simp only [F, ← mul_assoc, ← hPadd, add_neg_cancel, hP0, one_mul, mul_one] at h1
  exact h1.symm

/-- **`f4Exp`-Invariance of Every `F4C`-Submodule:** for every `D : F4LieAlg`, `t : ℝ`, and `F4C`-submodule `V`,
`f4TensorGroupAct lam (f4Exp D t)` preserves `V`. -/
theorem f4Exp_preserves_lieSubmodule {lam : Fin 4 → ℕ} (V : LieSubmodule ℂ F4C (F4TensorSpace lam))
    (D : F4LieAlg) (t : ℝ) {v : F4TensorSpace lam} (hv : v ∈ V) :
    f4TensorGroupAct lam (f4Exp D t) v ∈ V := by
  let A : F4TensorSpace lam →L[ℂ] F4TensorSpace lam := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (f4TensorLieMat lam (f4OfReal D)))
  have hPeq := f4TensorGroupAct_f4Exp_eq_exp lam D t
  have hpow : ∀ n : ℕ, ((t • A) ^ n) v ∈ V := fun n => by
    induction n with
    | zero => simpa using hv
    | succ n ih =>
      rw [pow_succ']; change (t • A) (((t • A) ^ n) v) ∈ V; rw [smul_apply]
      exact (show (t : ℝ) • A _ = (t : ℂ) • A _ from rfl) ▸ V.smul_mem (t : ℂ) (V.lie_mem (x := f4OfReal D) ih)
  exact V.toSubmodule.closed_of_finiteDimensional.mem_of_tendsto
    (hPeq ▸ ((ContinuousLinearMap.apply ℂ (F4TensorSpace lam) v).continuous.tendsto _).comp (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A))) <|
    Filter.Eventually.of_forall fun s => by
      dsimp only [Function.comp_def, ContinuousLinearMap.apply_apply]
      rw [show (∑ n ∈ s, (n.factorial : ℝ)⁻¹ • (t • A) ^ n) v = ∑ n ∈ s, (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ) • ((t • A) ^ n) v by
        simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply]; rfl]
      exact Submodule.sum_mem V.toSubmodule fun n _ => V.smul_mem _ (hpow n)

end
end EverythingIsALie.CompactLie.F4Haar
