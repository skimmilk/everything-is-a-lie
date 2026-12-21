/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E6.ComplexWeylBridge

/-!
# Uniform Kronecker Tensor Carrier for Compact `E₆` Representations

For every dominant weight label `lam : Fin 6 → ℕ`, constructs the finite-dimensional Hermitian
Kronecker tensor carrier
`E6TensorSpace lam = (ℂ⁷⁸)^{⊗ lam 1} ⊗ (ℂ²⁷)^{⊗ (lam 0 + 2 lam 2 + 3 lam 3)} ⊗ (ℂ²⁷̄)^{⊗ (2 lam 4 + lam 5)}`
with simultaneous:
- unitary `CompactE6` group action `e6TensorAct lam : CompactE6 →* Matrix.unitaryGroup (E6TensorIdx lam) ℂ`
  and `e6TensorGroupAct lam : CompactE6 →* Module.End ℂ (E6TensorSpace lam)`;
- `*-`preserving `E6C` Lie-module action `LieModule ℂ E6C (E6TensorSpace lam)`;
- exact diagonalization of `e6CartanH v` and `e6TorusAngle θ` with weights `e6TensorWt lam`;
- exact exponential compatibility `e6TensorGroupAct lam (e6Exp X t) = exp (t • dρ(X))` and
  `e6Exp_preserves_lieSubmodule`: every `E6C`-submodule is invariant under `e6Exp X t`.
-/

namespace EverythingIsALie.CompactLie.E6Haar
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open LieAlgebra LieModule EverythingIsALie.Lie EverythingIsALie.CompactLie.E6Group
open EverythingIsALie.CompactLie.E6 EverythingIsALie.CompactLie.E6GUT
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

/-! ### 1. Factor Indexing, Kronecker Matrices, and Unitary `CompactE6` Action -/

/-- Factor positions grouped into `78` (`lam 1`), `27` (`lam 0, 2 lam 2, 3 lam 3`), and `27̄` (`2 lam 4, lam 5`). -/
abbrev E6FactorTag (lam : Fin 6 → ℕ) : Type :=
  Fin (lam 1) ⊕ (Fin (lam 0) ⊕ (Fin (lam 2) × Fin 2) ⊕ (Fin (lam 3) × Fin 3)) ⊕ ((Fin (lam 4) × Fin 2) ⊕ Fin (lam 5))

instance instDecidableEqE6FactorTag (lam : Fin 6 → ℕ) : DecidableEq (E6FactorTag lam) := by
  letI : DecidableEq (Fin (lam 2) × Fin 2) := inferInstance
  letI : DecidableEq (Fin (lam 3) × Fin 3) := inferInstance
  letI : DecidableEq (Fin (lam 4) × Fin 2) := inferInstance
  letI : DecidableEq ((Fin (lam 2) × Fin 2) ⊕ (Fin (lam 3) × Fin 3)) := inferInstance
  letI : DecidableEq (Fin (lam 0) ⊕ (Fin (lam 2) × Fin 2) ⊕ (Fin (lam 3) × Fin 3)) := inferInstance
  letI : DecidableEq ((Fin (lam 4) × Fin 2) ⊕ Fin (lam 5)) := inferInstance
  exact inferInstance

instance instFintypeE6FactorTag (lam : Fin 6 → ℕ) : Fintype (E6FactorTag lam) := by
  letI : Fintype (Fin (lam 2) × Fin 2) := inferInstance
  letI : Fintype (Fin (lam 3) × Fin 3) := inferInstance
  letI : Fintype (Fin (lam 4) × Fin 2) := inferInstance
  letI : Fintype ((Fin (lam 2) × Fin 2) ⊕ (Fin (lam 3) × Fin 3)) := inferInstance
  letI : Fintype (Fin (lam 0) ⊕ (Fin (lam 2) × Fin 2) ⊕ (Fin (lam 3) × Fin 3)) := inferInstance
  letI : Fintype ((Fin (lam 4) × Fin 2) ⊕ Fin (lam 5)) := inferInstance
  exact inferInstance

/-- Index set of each tensor factor (`Fin 78` for adjoint factors, `Fin 27` for `27` and `27̄` factors). -/
def E6FactorIdx (lam : Fin 6 → ℕ) : E6FactorTag lam → Type
  | Sum.inl _ => Fin 78
  | Sum.inr (Sum.inl _) => Fin 27
  | Sum.inr (Sum.inr _) => Fin 27

instance instFintypeE6FactorIdx (lam : Fin 6 → ℕ) (r : E6FactorTag lam) : Fintype (E6FactorIdx lam r) := by
  rcases r with _ | _ | _ <;> exact inferInstanceAs (Fintype (Fin _))

instance instDecidableEqE6FactorIdx (lam : Fin 6 → ℕ) (r : E6FactorTag lam) : DecidableEq (E6FactorIdx lam r) := by
  rcases r with _ | _ | _ <;> exact inferInstanceAs (DecidableEq (Fin _))

/-- Basis index type and Hermitian tensor carrier `E6TensorSpace lam`. -/
abbrev E6TensorIdx (lam : Fin 6 → ℕ) : Type := ∀ r : E6FactorTag lam, E6FactorIdx lam r
abbrev E6TensorSpace (lam : Fin 6 → ℕ) : Type := EuclideanSpace ℂ (E6TensorIdx lam)

def e6FactorGroupMat (lam : Fin 6 → ℕ) (g : CompactE6) :
    ∀ r : E6FactorTag lam, Matrix (E6FactorIdx lam r) (E6FactorIdx lam r) ℂ
  | Sum.inl _ => e6StdMat78 g
  | Sum.inr (Sum.inl _) => e6StdMat27 g
  | Sum.inr (Sum.inr _) => e6DualMat27 g

def e6FactorLieMat (lam : Fin 6 → ℕ) (Z : E6C) :
    ∀ r : E6FactorTag lam, Matrix (E6FactorIdx lam r) (E6FactorIdx lam r) ℂ
  | Sum.inl _ => e6StdLie78 Z
  | Sum.inr (Sum.inl _) => e6StdLie27 Z
  | Sum.inr (Sum.inr _) => e6DualLie27 Z

def e6FactorWt (lam : Fin 6 → ℕ) : ∀ r : E6FactorTag lam, E6FactorIdx lam r → (Fin 6 → ℝ)
  | Sum.inl _ => e6Wt78
  | Sum.inr (Sum.inl _) => e6Wt27
  | Sum.inr (Sum.inr _) => fun k => -e6Wt27 k

/-- Kronecker group matrix, Kronecker Lie matrix, and weight function on `E6TensorIdx lam`. -/
def e6TensorGroupMat (lam : Fin 6 → ℕ) (g : CompactE6) :
    Matrix (E6TensorIdx lam) (E6TensorIdx lam) ℂ :=
  Matrix.of fun α β => ∏ r : E6FactorTag lam, e6FactorGroupMat lam g r (α r) (β r)

def e6TensorLieMat (lam : Fin 6 → ℕ) (Z : E6C) :
    Matrix (E6TensorIdx lam) (E6TensorIdx lam) ℂ :=
  Matrix.of fun α β => ∑ r : E6FactorTag lam,
    e6FactorLieMat lam Z r (α r) (β r) *
      ∏ s ∈ Finset.univ.erase r, if α s = β s then (1 : ℂ) else 0

def e6TensorWt (lam : Fin 6 → ℕ) (α : E6TensorIdx lam) : Fin 6 → ℝ :=
  ∑ r : E6FactorTag lam, e6FactorWt lam r (α r)

private lemma e6FactorGroupMat_one (lam : Fin 6 → ℕ) (r : E6FactorTag lam) : e6FactorGroupMat lam 1 r = 1 := by
  rcases r with _ | _ | _
  · exact e6StdMat78_one
  · exact e6StdMat27_one
  · exact e6DualMat27_one
private lemma e6FactorGroupMat_mul (lam : Fin 6 → ℕ) (g h : CompactE6) (r : E6FactorTag lam) :
    e6FactorGroupMat lam (g * h) r = e6FactorGroupMat lam g r * e6FactorGroupMat lam h r := by
  rcases r with _ | _ | _
  · exact e6StdMat78_mul g h
  · exact e6StdMat27_mul g h
  · exact e6DualMat27_mul g h
private lemma e6FactorGroupMat_conjTranspose_mul (lam : Fin 6 → ℕ) (g : CompactE6) (r : E6FactorTag lam) :
    (e6FactorGroupMat lam g r)ᴴ * e6FactorGroupMat lam g r = 1 := by
  rcases r with _ | _ | _
  · exact e6StdMat78_conjTranspose_mul g
  · exact e6StdMat27_conjTranspose_mul g
  · exact e6DualMat27_conjTranspose_mul g

lemma e6TensorGroupMat_one (lam : Fin 6 → ℕ) : e6TensorGroupMat lam 1 = 1 := by
  ext α β; simp only [e6TensorGroupMat, Matrix.of_apply, e6FactorGroupMat_one, Matrix.one_apply]
  by_cases h : α = β
  · subst h; simp
  · obtain ⟨r, hr⟩ : ∃ r, α r ≠ β r := by by_contra! hall; exact h (funext hall)
    rw [if_neg h]; exact Finset.prod_eq_zero (Finset.mem_univ r) (if_neg hr)

lemma e6TensorGroupMat_mul (lam : Fin 6 → ℕ) (g h : CompactE6) :
    e6TensorGroupMat lam (g * h) = e6TensorGroupMat lam g * e6TensorGroupMat lam h := by
  ext α β; simp only [e6TensorGroupMat, Matrix.mul_apply, Matrix.of_apply, e6FactorGroupMat_mul]
  rw [show (∏ r : E6FactorTag lam, ∑ k : E6FactorIdx lam r, e6FactorGroupMat lam g r (α r) k * e6FactorGroupMat lam h r k (β r)) =
      ∑ γ : E6TensorIdx lam, ∏ r : E6FactorTag lam, e6FactorGroupMat lam g r (α r) (γ r) * e6FactorGroupMat lam h r (γ r) (β r) from
    Fintype.prod_sum (fun r k => e6FactorGroupMat lam g r (α r) k * e6FactorGroupMat lam h r k (β r))]
  exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib

lemma e6TensorGroupMat_conjTranspose_mul (lam : Fin 6 → ℕ) (g : CompactE6) :
    (e6TensorGroupMat lam g)ᴴ * e6TensorGroupMat lam g = 1 := by
  ext α β; rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm (γ : E6TensorIdx lam) : (e6TensorGroupMat lam g)ᴴ α γ * e6TensorGroupMat lam g γ β =
      ∏ r : E6FactorTag lam, (e6FactorGroupMat lam g r)ᴴ (α r) (γ r) * e6FactorGroupMat lam g r (γ r) (β r) := by
    simp only [Matrix.conjTranspose_apply, e6TensorGroupMat, Matrix.of_apply, star_prod, Finset.prod_mul_distrib]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun r k => (e6FactorGroupMat lam g r)ᴴ (α r) k * e6FactorGroupMat lam g r k (β r))]
  have h1 (r : E6FactorTag lam) : ∑ k : E6FactorIdx lam r, (e6FactorGroupMat lam g r)ᴴ (α r) k * e6FactorGroupMat lam g r k (β r) =
      if α r = β r then (1 : ℂ) else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun (e6FactorGroupMat_conjTranspose_mul lam g r) (α r)) (β r)
  simp_rw [h1]; by_cases h : α = β
  · subst h; simp
  · obtain ⟨r, hr⟩ : ∃ r, α r ≠ β r := by by_contra! hall; exact h (funext hall)
    rw [if_neg h]; exact Finset.prod_eq_zero (Finset.mem_univ r) (if_neg hr)

/-- Unitary matrix representation `CompactE6 →* U(E6TensorIdx lam)` and endomorphism action on `E6TensorSpace lam`. -/
def e6TensorAct (lam : Fin 6 → ℕ) : CompactE6 →* Matrix.unitaryGroup (E6TensorIdx lam) ℂ where
  toFun g := ⟨e6TensorGroupMat lam g, Matrix.mem_unitaryGroup_iff'.mpr (e6TensorGroupMat_conjTranspose_mul lam g)⟩
  map_one' := Subtype.ext (e6TensorGroupMat_one lam)
  map_mul' g h := Subtype.ext (e6TensorGroupMat_mul lam g h)

def e6TensorGroupAct (lam : Fin 6 → ℕ) : CompactE6 →* Module.End ℂ (E6TensorSpace lam) where
  toFun g := Matrix.toEuclideanLin (e6TensorGroupMat lam g)
  map_one' := LinearMap.ext fun v => WithLp.ofLp_injective _ (by change e6TensorGroupMat lam 1 *ᵥ v.ofLp = v.ofLp; rw [e6TensorGroupMat_one, Matrix.one_mulVec])
  map_mul' g h := LinearMap.ext fun v => WithLp.ofLp_injective _ (by
    change e6TensorGroupMat lam (g * h) *ᵥ v.ofLp = e6TensorGroupMat lam g *ᵥ (e6TensorGroupMat lam h *ᵥ v.ofLp)
    rw [e6TensorGroupMat_mul, Matrix.mulVec_mulVec])

/-! ### 2. `*-`Preserving `E6C` Lie-Module Structure on `E6TensorSpace lam` -/

private lemma e6FactorLieMat_add (lam : Fin 6 → ℕ) (Z W : E6C) (r : E6FactorTag lam) :
    e6FactorLieMat lam (Z + W) r = e6FactorLieMat lam Z r + e6FactorLieMat lam W r := by
  rcases r with _ | _ | _
  · exact e6StdLie78_add Z W
  · exact e6StdLie27_add Z W
  · exact e6DualLie27_add Z W
private lemma e6FactorLieMat_smul (lam : Fin 6 → ℕ) (c : ℂ) (Z : E6C) (r : E6FactorTag lam) :
    e6FactorLieMat lam (c • Z) r = c • e6FactorLieMat lam Z r := by
  rcases r with _ | _ | _
  · exact e6StdLie78_smul c Z
  · exact e6StdLie27_smul c Z
  · exact e6DualLie27_smul c Z
private lemma e6FactorLieMat_conjTranspose (lam : Fin 6 → ℕ) (Z : E6C) (r : E6FactorTag lam) :
    (e6FactorLieMat lam Z r)ᴴ = e6FactorLieMat lam (e6ConjTranspose Z) r := by
  rcases r with _ | _ | _
  · exact e6StdLie78_conjTranspose Z
  · exact e6StdLie27_conjTranspose Z
  · exact e6DualLie27_conjTranspose Z
private lemma e6FactorLieMat_bracket (lam : Fin 6 → ℕ) (Z W : E6C) (r : E6FactorTag lam) :
    e6FactorLieMat lam ⁅Z, W⁆ r = e6FactorLieMat lam Z r * e6FactorLieMat lam W r - e6FactorLieMat lam W r * e6FactorLieMat lam Z r := by
  rcases r with _ | _ | _
  · exact e6StdLie78_bracket Z W
  · exact e6StdLie27_bracket Z W
  · exact e6DualLie27_bracket Z W

lemma e6TensorLieMat_add (lam : Fin 6 → ℕ) (Z W : E6C) :
    e6TensorLieMat lam (Z + W) = e6TensorLieMat lam Z + e6TensorLieMat lam W := by
  ext α β; simp only [e6TensorLieMat, Matrix.add_apply, Matrix.of_apply, e6FactorLieMat_add, add_mul, Finset.sum_add_distrib]

lemma e6TensorLieMat_smul (lam : Fin 6 → ℕ) (c : ℂ) (Z : E6C) :
    e6TensorLieMat lam (c • Z) = c • e6TensorLieMat lam Z := by
  ext α β; simp only [e6TensorLieMat, Matrix.smul_apply, Matrix.of_apply, e6FactorLieMat_smul, smul_eq_mul, mul_assoc, Finset.mul_sum]

lemma e6TensorLieMat_conjTranspose (lam : Fin 6 → ℕ) (Z : E6C) :
    (e6TensorLieMat lam Z)ᴴ = e6TensorLieMat lam (e6ConjTranspose Z) := by
  ext α β; simp only [Matrix.conjTranspose_apply, e6TensorLieMat, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h1 : star (e6FactorLieMat lam Z r (β r) (α r)) = e6FactorLieMat lam (e6ConjTranspose Z) r (α r) (β r) := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (e6FactorLieMat_conjTranspose lam Z r) (α r)) (β r)
  have h2 : star (∏ s ∈ Finset.univ.erase r, if β s = α s then (1 : ℂ) else 0) =
      ∏ s ∈ Finset.univ.erase r, if α s = β s then (1 : ℂ) else 0 := by
    rw [star_prod]; exact Finset.prod_congr rfl fun s _ => by by_cases h : α s = β s <;> simp [h, Ne.symm]
  rw [star_mul', h1, h2]

lemma e6TensorLieMat_bracket (lam : Fin 6 → ℕ) (Z W : E6C) :
    e6TensorLieMat lam ⁅Z, W⁆ = e6TensorLieMat lam Z * e6TensorLieMat lam W - e6TensorLieMat lam W * e6TensorLieMat lam Z := by
  classical
  let term (X : E6C) (r : E6FactorTag lam) : Matrix (E6TensorIdx lam) (E6TensorIdx lam) ℂ :=
    fun α β => e6FactorLieMat lam X r (α r) (β r) * ∏ s ∈ Finset.univ.erase r, if α s = β s then (1 : ℂ) else 0
  have hmul (X Y : E6C) (r q : E6FactorTag lam) :
      term X r * term Y q = if r = q then Matrix.of fun α β => (e6FactorLieMat lam X r * e6FactorLieMat lam Y r) (α r) (β r) * ∏ s ∈ Finset.univ.erase r, if α s = β s then (1 : ℂ) else 0
        else Matrix.of fun α β => e6FactorLieMat lam X r (α r) (β r) * e6FactorLieMat lam Y q (α q) (β q) * ∏ s ∈ (Finset.univ.erase r).erase q, if α s = β s then (1 : ℂ) else 0 := by
    ext α β; by_cases hrq : r = q
    · subst hrq; rw [if_pos rfl, Matrix.mul_apply, Matrix.of_apply]
      have hupd (γ : E6TensorIdx lam) : term X r α γ * term Y r γ β =
          if ∀ s ≠ r, γ s = α s then e6FactorLieMat lam X r (α r) (γ r) * e6FactorLieMat lam Y r (γ r) (β r) * ∏ s ∈ Finset.univ.erase r, if α s = β s then (1 : ℂ) else 0 else 0 := by
        dsimp only [term]; by_cases hall : ∀ s ≠ r, γ s = α s
        · rw [if_pos hall, Finset.prod_eq_one fun s hs => if_pos (hall s (Finset.mem_erase.mp hs).1).symm, Finset.prod_congr rfl fun s hs => by rw [hall s (Finset.mem_erase.mp hs).1]]; ring
        · rw [if_neg hall]; push Not at hall; obtain ⟨s, hsr, hsne⟩ := hall; rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hsr, Finset.mem_univ s⟩) (if_neg (Ne.symm hsne))]; ring
      have hsf : (∑ γ : E6TensorIdx lam, if ∀ s ≠ r, γ s = α s then
          e6FactorLieMat lam X r (α r) (γ r) * e6FactorLieMat lam Y r (γ r) (β r) * ∏ s ∈ Finset.univ.erase r, if α s = β s then (1 : ℂ) else 0 else 0) =
          ∑ γ ∈ Finset.univ.filter (fun γ : E6TensorIdx lam => ∀ s ≠ r, γ s = α s),
          e6FactorLieMat lam X r (α r) (γ r) * e6FactorLieMat lam Y r (γ r) (β r) * ∏ s ∈ Finset.univ.erase r, if α s = β s then (1 : ℂ) else 0 :=
        (Finset.sum_filter _ _).symm
      rw [Finset.sum_congr rfl fun γ _ => hupd γ, hsf, ← Finset.sum_mul]; congr 1; rw [Matrix.mul_apply]
      exact Finset.sum_bij (fun γ _ => γ r) (fun _ _ => Finset.mem_univ _)
        (fun γ₁ h₁ γ₂ h₂ heq => funext fun s => by by_cases hsr : s = r; { subst hsr; exact heq }; { rw [(Finset.mem_filter.mp h₁).2 s hsr, (Finset.mem_filter.mp h₂).2 s hsr] })
        (fun S _ => ⟨Function.update α r S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s hsr => Function.update_of_ne hsr _ _⟩, Function.update_self r S α⟩) (fun _ _ => rfl)
    · rw [if_neg hrq, Matrix.mul_apply, Matrix.of_apply]
      let γ₀ : E6TensorIdx lam := Function.update α r (β r)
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
  have hsum (X : E6C) : e6TensorLieMat lam X = ∑ r : E6FactorTag lam, term X r := by ext α β; rw [Matrix.sum_apply]; rfl
  rw [hsum ⁅Z, W⁆, hsum Z, hsum W, Finset.sum_mul, Finset.sum_mul]; simp_rw [Finset.mul_sum]; conv_rhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r _ => ?_; rw [← Finset.sum_sub_distrib, Finset.sum_eq_single r]
  · rw [hmul Z W r r, hmul W Z r r, if_pos rfl, if_pos rfl]; ext α β
    change term ⁅Z, W⁆ r α β = _ - _; simp only [term, e6FactorLieMat_bracket, Matrix.sub_apply, Matrix.of_apply, sub_mul]
  · intro q _ hqr; rw [hmul Z W r q, hmul W Z q r, if_neg (Ne.symm hqr), if_neg hqr]; ext α β; change _ - _ = (0 : ℂ); simp only [Matrix.of_apply]; rw [Finset.erase_right_comm]; ring
  · intro h; exact (h (Finset.mem_univ _)).elim

instance instLieRingModuleE6CTensor (lam : Fin 6 → ℕ) : LieRingModule E6C (E6TensorSpace lam) where
  bracket Z v := Matrix.toEuclideanLin (e6TensorLieMat lam Z) v
  add_lie Z W v := by change Matrix.toEuclideanLin (e6TensorLieMat lam (Z + W)) v = _; rw [e6TensorLieMat_add, map_add, LinearMap.add_apply]
  lie_add Z u v := map_add _ u v
  leibniz_lie Z W v := WithLp.ofLp_injective _ <| funext fun α => by
    change (e6TensorLieMat lam Z *ᵥ (e6TensorLieMat lam W *ᵥ v.ofLp)) α =
      (e6TensorLieMat lam ⁅Z, W⁆ *ᵥ v.ofLp) α + (e6TensorLieMat lam W *ᵥ (e6TensorLieMat lam Z *ᵥ v.ofLp)) α
    rw [e6TensorLieMat_bracket, Matrix.sub_mulVec, Pi.sub_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, sub_add_cancel]

instance instLieModuleE6CTensor (lam : Fin 6 → ℕ) : LieModule ℂ E6C (E6TensorSpace lam) where
  smul_lie c Z v := by change Matrix.toEuclideanLin (e6TensorLieMat lam (c • Z)) v = _; rw [e6TensorLieMat_smul, map_smul, LinearMap.smul_apply]; rfl
  lie_smul c Z v := map_smul _ c v

/-! ### 3. Diagonalization on `e6CartanH` and `e6TorusAngle` -/

theorem e6TensorLieMat_cartanH (lam : Fin 6 → ℕ) (v : Fin 6 → ℂ) :
    e6TensorLieMat lam (e6CartanH v) = Matrix.diagonal fun α : E6TensorIdx lam => dotProduct (fun k => (e6TensorWt lam α k : ℂ)) v := by
  have hfac (r : E6FactorTag lam) : e6FactorLieMat lam (e6CartanH v) r = Matrix.diagonal fun k => dotProduct (fun j => (e6FactorWt lam r k j : ℂ)) v := by
    rcases r with _ | _ | _
    · exact e6StdLie78_cartanH v
    · exact e6StdLie27_cartanH v
    · change e6DualLie27 (e6CartanH v) = Matrix.diagonal fun k => (fun j => ((-e6Wt27 k j : ℝ) : ℂ)) ⬝ᵥ v
      simpa [e6Wt27, e6LatVec] using e6DualLie27_cartanH v
  ext α β; simp only [e6TensorLieMat, Matrix.of_apply, hfac, Matrix.diagonal_apply]
  by_cases h : α = β
  · subst h; simp only [↓reduceIte, Finset.prod_const_one, mul_one, e6TensorWt, dotProduct, Finset.sum_apply, Complex.ofReal_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  · rw [if_neg h]; refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hr : α r = β r
    · obtain ⟨s, hs⟩ : ∃ s, α s ≠ β s := by by_contra! hall; exact h (funext hall)
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨fun heq => hs (by subst heq; exact hr), Finset.mem_univ s⟩) (if_neg hs), mul_zero]
    · rw [if_neg hr, zero_mul]

theorem e6TensorGroupMat_torusAngle (lam : Fin 6 → ℕ) (θ : Fin 6 → ℝ) :
    e6TensorGroupMat lam (e6TorusAngle θ) = Matrix.diagonal fun α : E6TensorIdx lam =>
      Complex.exp (((dotProduct (e6TensorWt lam α) (e6AngleToCartan θ) : ℝ) : ℂ) * Complex.I) := by
  have hfac (r : E6FactorTag lam) : e6FactorGroupMat lam (e6TorusAngle θ) r =
      Matrix.diagonal fun k => Complex.exp (((dotProduct (e6FactorWt lam r k) (e6AngleToCartan θ) : ℝ) : ℂ) * Complex.I) := by
    rcases r with _ | _ | _
    · exact e6StdMat78_torusAngle θ
    · exact e6StdMat27_torusAngle θ
    · exact e6DualMat27_torusAngle θ
  ext α β; simp only [e6TensorGroupMat, Matrix.of_apply, hfac, Matrix.diagonal_apply]
  by_cases h : α = β
  · subst h; simp only [↓reduceIte, ← Complex.exp_sum, e6TensorWt, sum_dotProduct, Complex.ofReal_sum, Finset.sum_mul]
  · obtain ⟨r, hr⟩ : ∃ r, α r ≠ β r := by by_contra! hall; exact h (funext hall)
    rw [if_neg h]; exact Finset.prod_eq_zero (Finset.mem_univ r) (if_neg hr)

/-! ### 4. Exponential Compatibility and `e6Exp`-Invariance of Every `E6C`-Submodule -/

lemma hasDerivAt_e6StdMat27_exp (X : E6LieAlg) (i j : Fin 27) :
    HasDerivAt (fun t : ℝ => e6StdMat27 (e6Exp X t) i j) (e6StdLie27 (e6OfReal X) i j) 0 := by
  have hval (t : ℝ) : e6StdMat27 (e6Exp X t) i j = ∑ l : Fin 27, ∑ k : Fin 27, e6TriU27ᴴ i k * (e6Exp X t).1.1 k l * e6TriU27 l j := by
    simp only [e6StdMat27, Matrix.mul_apply, Finset.sum_mul]
  have hLval : e6StdLie27 (e6OfReal X) i j = ∑ l : Fin 27, ∑ k : Fin 27, e6TriU27ᴴ i k * X.1 k l * e6TriU27 l j := by
    simp only [e6StdLie27, e6OfReal_val, Matrix.mul_apply, Finset.sum_mul]
  simp_rw [hval, hLval]
  exact HasDerivAt.fun_sum fun l _ => HasDerivAt.fun_sum fun k _ =>
    ((hasDerivAt_e6Exp_entry X k l).const_mul (e6TriU27ᴴ i k)).mul_const (e6TriU27 l j)

lemma hasDerivAt_e6DualMat27_exp (X : E6LieAlg) (i j : Fin 27) :
    HasDerivAt (fun t : ℝ => e6DualMat27 (e6Exp X t) i j) (e6DualLie27 (e6OfReal X) i j) 0 := by
  rw [e6DualLie27_ofReal]
  exact Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_e6StdMat27_exp X i j)

lemma hasDerivAt_e6StdMat78_exp_zero (X : E6LieAlg) (i j : Fin 78) :
    HasDerivAt (fun t : ℝ => e6StdMat78 (e6Exp X t) i j) (e6StdLie78 (e6OfReal X) i j) 0 := by
  simpa only [e6Exp_zero, e6StdMat78_one, Matrix.mul_one] using hasDerivAt_e6StdMat78_exp X i j 0

lemma hasDerivAt_e6TensorGroupMat_exp (lam : Fin 6 → ℕ) (X : E6LieAlg) (α β : E6TensorIdx lam) :
    HasDerivAt (fun t : ℝ => e6TensorGroupMat lam (e6Exp X t) α β) (e6TensorLieMat lam (e6OfReal X) α β) 0 := by
  have hf (r : E6FactorTag lam) : HasDerivAt (fun t : ℝ => e6FactorGroupMat lam (e6Exp X t) r (α r) (β r))
      (e6FactorLieMat lam (e6OfReal X) r (α r) (β r)) 0 := by
    rcases r with _ | _ | _
    · exact hasDerivAt_e6StdMat78_exp_zero X _ _
    · exact hasDerivAt_e6StdMat27_exp X _ _
    · exact hasDerivAt_e6DualMat27_exp X _ _
  have h1 (s : E6FactorTag lam) : e6FactorGroupMat lam (e6Exp X 0) s (α s) (β s) = if α s = β s then 1 else 0 := by
    rw [e6Exp_zero, e6FactorGroupMat_one, Matrix.one_apply]
  refine (HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (E6FactorTag lam))) fun r _ => hf r).congr_deriv ?_
  unfold e6TensorLieMat; refine Finset.sum_congr rfl fun r _ => ?_; rw [smul_eq_mul, mul_comm]; congr 1
  exact Finset.prod_congr rfl fun s _ => h1 s

private lemma hasDerivAt_matrix_toEuclideanCLM_e6 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {γ : ℝ → Matrix ι ι ℂ} {M : Matrix ι ι ℂ} (hd : ∀ α β, HasDerivAt (fun t : ℝ => γ t α β) (M α β) 0) :
    HasDerivAt (fun t : ℝ => LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (γ t)))
      (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)) 0 := by
  let toCLM : (ι → ι → ℂ) →ₗ[ℂ] (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
    { toFun := fun A => LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (Matrix.of A))
      map_add' := fun A₁ A₂ => ContinuousLinearMap.ext fun w => by change Matrix.toEuclideanLin (Matrix.of A₁ + Matrix.of A₂) w = _; rw [map_add]; rfl
      map_smul' := fun c A => ContinuousLinearMap.ext fun w => by change Matrix.toEuclideanLin (c • Matrix.of A) w = _; rw [map_smul]; rfl }
  exact (LinearMap.toContinuousLinearMap toCLM).restrictScalars ℝ |>.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_pi.mpr fun α => hasDerivAt_pi.mpr fun β => hd α β)

/-- **Exponential Compatibility:** `e6TensorGroupAct lam (e6Exp X t) = exp (t • dρ(X))`. -/
theorem e6TensorGroupAct_e6Exp_eq_exp (lam : Fin 6 → ℕ) (X : E6LieAlg) (t : ℝ) :
    LinearMap.toContinuousLinearMap (e6TensorGroupAct lam (e6Exp X t)) =
      NormedSpace.exp (t • LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (e6TensorLieMat lam (e6OfReal X)))) := by
  let P : ℝ → (E6TensorSpace lam →L[ℂ] E6TensorSpace lam) := fun u => LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (e6TensorGroupMat lam (e6Exp X u)))
  let A : E6TensorSpace lam →L[ℂ] E6TensorSpace lam := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (e6TensorLieMat lam (e6OfReal X)))
  have hP0 : P 0 = 1 := ContinuousLinearMap.ext fun w => by change e6TensorGroupAct lam (e6Exp X 0) w = w; rw [e6Exp_zero, map_one]; rfl
  have hPadd (s u : ℝ) : P (s + u) = P s * P u := ContinuousLinearMap.ext fun w => by
    change e6TensorGroupAct lam (e6Exp X (s + u)) w = e6TensorGroupAct lam (e6Exp X s) (e6TensorGroupAct lam (e6Exp X u) w)
    rw [e6Exp_add, map_mul]; rfl
  have hPderiv0 : HasDerivAt P A 0 := hasDerivAt_matrix_toEuclideanCLM_e6 (hasDerivAt_e6TensorGroupMat_exp lam X)
  have hPneg (s : ℝ) : HasDerivAt (fun u : ℝ => P (-u)) (-(P (-s) * A)) s := by
    have hneg0 : HasDerivAt (fun h : ℝ => P (-h)) (-A) 0 := ((show HasDerivAt P A (-(0 : ℝ)) by rw [neg_zero]; exact hPderiv0).scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).congr_deriv (neg_one_smul ℝ A)
    have h0' : HasDerivAt (fun h => P (-s) * P (-h)) (P (-s) * (-A)) ((fun x : ℝ => x - s) s) := by dsimp only; rw [sub_self]; exact hneg0.const_mul (P (-s))
    have hshift : HasDerivAt (fun u : ℝ => P (-s) * P (-(u - s))) (P (-s) * (-A)) s := (h0'.scomp (h := fun x : ℝ => x - s) s ((hasDerivAt_id' s).sub_const s)).congr_deriv (one_smul ℝ _)
    rw [show (fun u : ℝ => P (-s) * P (-(u - s))) = fun u => P (-u) from funext fun u => by rw [← hPadd, show -s + -(u - s) = -u by ring]] at hshift
    exact hshift.congr_deriv (ContinuousLinearMap.ext fun w => by simp)
  let F : ℝ → (E6TensorSpace lam →L[ℂ] E6TensorSpace lam) := fun u => P (-u) * NormedSpace.exp (u • A)
  have hFd (s : ℝ) : HasDerivAt F 0 s := ((hPneg s).mul (hasDerivAt_exp_smul_const' A s)).congr_deriv (ContinuousLinearMap.ext fun w => by simp)
  have h1 : P t * F t = P t * 1 := by
    rw [is_const_of_deriv_eq_zero (fun s => (hFd s).differentiableAt) (fun s => (hFd s).deriv) t 0]
    dsimp only [F]; rw [neg_zero, hP0, zero_smul ℝ A, NormedSpace.exp_zero, one_mul]
  simp only [F, ← mul_assoc, ← hPadd, add_neg_cancel, hP0, one_mul, mul_one] at h1
  exact h1.symm

/-- **`e6Exp`-Invariance of Every `E6C`-Submodule:** for every `X : E6LieAlg`, `t : ℝ`, and `E6C`-submodule `V`,
`e6TensorGroupAct lam (e6Exp X t)` preserves `V`. -/
theorem e6Exp_preserves_lieSubmodule {lam : Fin 6 → ℕ} (V : LieSubmodule ℂ E6C (E6TensorSpace lam))
    (X : E6LieAlg) (t : ℝ) {v : E6TensorSpace lam} (hv : v ∈ V) :
    e6TensorGroupAct lam (e6Exp X t) v ∈ V := by
  let A : E6TensorSpace lam →L[ℂ] E6TensorSpace lam := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (e6TensorLieMat lam (e6OfReal X)))
  have hPeq := e6TensorGroupAct_e6Exp_eq_exp lam X t
  have hpow : ∀ n : ℕ, ((t • A) ^ n) v ∈ V := fun n => by
    induction n with
    | zero => simpa using hv
    | succ n ih =>
      rw [pow_succ']; change (t • A) (((t • A) ^ n) v) ∈ V; rw [smul_apply]
      exact (show (t : ℝ) • A _ = (t : ℂ) • A _ from rfl) ▸ V.smul_mem (t : ℂ) (V.lie_mem (x := e6OfReal X) ih)
  exact V.toSubmodule.closed_of_finiteDimensional.mem_of_tendsto
    (hPeq ▸ ((ContinuousLinearMap.apply ℂ (E6TensorSpace lam) v).continuous.tendsto _).comp (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • A))) <|
    Filter.Eventually.of_forall fun s => by
      dsimp only [Function.comp_def, ContinuousLinearMap.apply_apply]
      rw [show (∑ n ∈ s, (n.factorial : ℝ)⁻¹ • (t • A) ^ n) v = ∑ n ∈ s, (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ) • ((t • A) ^ n) v by
        simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply]; rfl]
      exact Submodule.sum_mem V.toSubmodule fun n _ => V.smul_mem _ (hpow n)

end
end EverythingIsALie.CompactLie.E6Haar
