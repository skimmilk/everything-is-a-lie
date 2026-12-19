/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix

/-!
# Hunt's Variational Commutation Theorem for Compact Euclidean Lie Algebras

Proves the general variational lemma of Hunt (1956) in arbitrary finite dimension `d : ℕ`:
for any bilinear skew-symmetric Lie bracket `B` on `ℝ^d` satisfying Euclidean ad-skew-symmetry
`⟨B x y, z⟩ = -⟨y, B x z⟩`, any compact subgroup `K ⊆ O(d)`, and any `K`-invariant subalgebra
predicate `P` whose one-parameter subgroups `exp(t • ad_B z)` lie in `K`, every pair `X, T₀`
satisfying `P` admits a global maximizer `g ∈ K` of `h ↦ ⟨h *ᵥ X, T₀⟩` with `B (g *ᵥ X) T₀ = 0`.
Specializing `P := fun _ => True` yields Hunt's variational theorem on the full algebra.
-/

namespace EverythingIsALie.Lie

open scoped Matrix BigOperators
noncomputable section

/-- Adjoint linear map `ad_B x : ℝ^d →ₗ[ℝ] ℝ^d` attached to a bracket `B` linear in its second slot. -/
def adLMOf {d : ℕ} (B : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (hadd : ∀ x y₁ y₂, B x (y₁ + y₂) = B x y₁ + B x y₂)
    (hsmul : ∀ (c : ℝ) x y, B x (c • y) = c • B x y)
    (x : Fin d → ℝ) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun y := B x y
  map_add' := hadd x
  map_smul' c y := hsmul c x y

/-- Continuous adjoint operator `ad_B x : ℝ^d →L[ℝ] ℝ^d`. -/
def adCLMOf {d : ℕ} (B : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (hadd : ∀ x y₁ y₂, B x (y₁ + y₂) = B x y₁ + B x y₂)
    (hsmul : ∀ (c : ℝ) x y, B x (c • y) = c • B x y)
    (x : Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) :=
  (adLMOf B hadd hsmul x).toContinuousLinearMap

@[simp] lemma adCLMOf_apply {d : ℕ} (B : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (hadd : ∀ x y₁ y₂, B x (y₁ + y₂) = B x y₁ + B x y₂)
    (hsmul : ∀ (c : ℝ) x y, B x (c • y) = c • B x y) (x y : Fin d → ℝ) :
    adCLMOf B hadd hsmul x y = B x y := rfl

lemma hasDerivAt_exp_adCLMOf_apply_zero {d : ℕ}
    (B : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (hadd : ∀ x y₁ y₂, B x (y₁ + y₂) = B x y₁ + B x y₂)
    (hsmul : ∀ (c : ℝ) x y, B x (c • y) = c • B x y)
    (z u : Fin d → ℝ) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp (t • adCLMOf B hadd hsmul z) u) (B z u) 0 := by
  have h1 := hasDerivAt_exp_smul_const' (adCLMOf B hadd hsmul z) (0 : ℝ)
  have h2 := (ContinuousLinearMap.apply ℝ (Fin d → ℝ) u).hasFDerivAt.comp_hasDerivAt 0 h1
  simpa [Function.comp_def, zero_smul, NormedSpace.exp_zero, mul_one, adCLMOf_apply] using h2

lemma hasDerivAt_dotProduct_exp_adCLMOf_zero {d : ℕ}
    (B : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (hadd : ∀ x y₁ y₂, B x (y₁ + y₂) = B x y₁ + B x y₂)
    (hsmul : ∀ (c : ℝ) x y, B x (c • y) = c • B x y)
    (z u v : Fin d → ℝ) :
    HasDerivAt (fun t : ℝ => dotProduct (NormedSpace.exp (t • adCLMOf B hadd hsmul z) u) v)
      (dotProduct (B z u) v) 0 := by
  have hcoord (i : Fin d) :
      HasDerivAt (fun t : ℝ => NormedSpace.exp (t • adCLMOf B hadd hsmul z) u i * v i)
        (B z u i * v i) 0 :=
    ((ContinuousLinearMap.proj (R := ℝ) i).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_exp_adCLMOf_apply_zero B hadd hsmul z u)).mul_const (v i)
  simpa [dotProduct] using HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hcoord i

lemma continuous_dotProduct_orth_mulVec {d : ℕ} (X T₀ : Fin d → ℝ) :
    Continuous (fun h : Matrix.orthogonalGroup (Fin d) ℝ => dotProduct (h.1 *ᵥ X) T₀) := by
  simp only [dotProduct, Matrix.mulVec]
  refine continuous_finsetSum _ fun i _ => Continuous.mul ?_ continuous_const
  refine continuous_finsetSum _ fun j _ => Continuous.mul ?_ continuous_const
  exact (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

private lemma dotProduct_self_eq_zero_iff {d : ℕ} (v : Fin d → ℝ) :
    dotProduct v v = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (v j)).mp h i
      (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hsq
  · intro h; simp [h]

/-- **Hunt's First-Order Necessary Condition on a Subalgebra:** if `g ∈ K` maximizes
`h ↦ ⟨h *ᵥ X, T₀⟩` over a subgroup `K ⊆ O(d)` containing `exp(t • ad_B z)` for all `z` in a
`K`-invariant subalgebra `P` containing `X` and `T₀`, then `B (g *ᵥ X) T₀ = 0`. -/
theorem hunt_variational_of_maximizer_subalgebra {d : ℕ}
    (B : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (hadd : ∀ x y₁ y₂, B x (y₁ + y₂) = B x y₁ + B x y₂)
    (hsmul : ∀ (c : ℝ) x y, B x (c • y) = c • B x y)
    (hskew : ∀ x y, B x y = -B y x)
    (had_skew : ∀ x y z, dotProduct (B x y) z = -dotProduct y (B x z))
    (K : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ))
    (P : (Fin d → ℝ) → Prop)
    (hP_bracket : ∀ x y, P x → P y → P (B x y))
    (hK_pres : ∀ h ∈ K, ∀ x, P x → P (h.1 *ᵥ x))
    (hexp : ∀ z : Fin d → ℝ, P z → ∀ t : ℝ, ∃ h ∈ K,
      ∀ v : Fin d → ℝ, h.1 *ᵥ v = NormedSpace.exp (t • adCLMOf B hadd hsmul z) v)
    {X T₀ : Fin d → ℝ} (hPX : P X) (hPT : P T₀)
    {g : Matrix.orthogonalGroup (Fin d) ℝ} (hg : g ∈ K)
    (hmax : ∀ h ∈ K, dotProduct (h.1 *ᵥ X) T₀ ≤ dotProduct (g.1 *ᵥ X) T₀) :
    B (g.1 *ᵥ X) T₀ = 0 := by
  let Y : Fin d → ℝ := g.1 *ᵥ X
  let z : Fin d → ℝ := B Y T₀
  have hPY : P Y := hK_pres g hg X hPX
  have hPz : P z := hP_bracket Y T₀ hPY hPT
  let f : ℝ → ℝ := fun t => dotProduct (NormedSpace.exp (t • adCLMOf B hadd hsmul z) Y) T₀
  have hf_le (t : ℝ) : f t ≤ f 0 := by
    obtain ⟨h, hhK, hh_act⟩ := hexp z hPz t
    have hmul : h * g ∈ K := K.mul_mem hhK hg
    have hact : (h * g).1 *ᵥ X = NormedSpace.exp (t • adCLMOf B hadd hsmul z) Y := by
      change (h.1 * g.1) *ᵥ X = _
      rw [← Matrix.mulVec_mulVec]
      exact hh_act Y
    have h0 : f 0 = dotProduct Y T₀ := by simp [f, zero_smul, NormedSpace.exp_zero]
    rw [h0]; dsimp only [f]; rw [← hact]
    exact hmax (h * g) hmul
  have hloc : IsLocalMax f 0 := Filter.Eventually.of_forall hf_le
  have hderiv : HasDerivAt f (dotProduct (B z Y) T₀) 0 :=
    hasDerivAt_dotProduct_exp_adCLMOf_zero B hadd hsmul z Y T₀
  have hzero : dotProduct (B z Y) T₀ = 0 := hloc.hasDerivAt_eq_zero hderiv
  have hzz : dotProduct z z = 0 := by
    have h1 : dotProduct (B z Y) T₀ = dotProduct z (B Y T₀) := by
      rw [hskew z Y, neg_dotProduct, had_skew Y z T₀, neg_neg]
    rwa [h1] at hzero
  exact (dotProduct_self_eq_zero_iff z).mp hzz

/-- **Hunt's Variational Commutation Theorem on a Subalgebra:** for any compact subgroup
`K ⊆ O(d)` containing `exp(t • ad_B z)` for all `z` in a `K`-invariant subalgebra `P`, every
`X, T₀` with `P X` and `P T₀` admits a global maximizer `g ∈ K` of `h ↦ ⟨h *ᵥ X, T₀⟩` satisfying
`B (g *ᵥ X) T₀ = 0`. -/
theorem hunt_variational_subalgebra {d : ℕ}
    (B : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (hadd : ∀ x y₁ y₂, B x (y₁ + y₂) = B x y₁ + B x y₂)
    (hsmul : ∀ (c : ℝ) x y, B x (c • y) = c • B x y)
    (hskew : ∀ x y, B x y = -B y x)
    (had_skew : ∀ x y z, dotProduct (B x y) z = -dotProduct y (B x z))
    (K : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ))
    (hK_compact : IsCompact (K : Set (Matrix.orthogonalGroup (Fin d) ℝ)))
    (P : (Fin d → ℝ) → Prop)
    (hP_bracket : ∀ x y, P x → P y → P (B x y))
    (hK_pres : ∀ h ∈ K, ∀ x, P x → P (h.1 *ᵥ x))
    (hexp : ∀ z : Fin d → ℝ, P z → ∀ t : ℝ, ∃ h ∈ K,
      ∀ v : Fin d → ℝ, h.1 *ᵥ v = NormedSpace.exp (t • adCLMOf B hadd hsmul z) v)
    (X T₀ : Fin d → ℝ) (hPX : P X) (hPT : P T₀) :
    ∃ g ∈ K, (∀ h ∈ K, dotProduct (h.1 *ᵥ X) T₀ ≤ dotProduct (g.1 *ᵥ X) T₀) ∧
      B (g.1 *ᵥ X) T₀ = 0 := by
  have hne : (K : Set (Matrix.orthogonalGroup (Fin d) ℝ)).Nonempty := ⟨1, K.one_mem⟩
  obtain ⟨g, hgK, hgmax⟩ :=
    hK_compact.exists_isMaxOn hne (continuous_dotProduct_orth_mulVec X T₀).continuousOn
  have hmax : ∀ h ∈ K, dotProduct (h.1 *ᵥ X) T₀ ≤ dotProduct (g.1 *ᵥ X) T₀ := fun h hh => hgmax hh
  exact ⟨g, hgK, hmax, hunt_variational_of_maximizer_subalgebra B hadd hsmul hskew had_skew K P
    hP_bracket hK_pres hexp hPX hPT hgK hmax⟩

/-- **General Hunt Variational Theorem for Compact Euclidean Lie Algebras:**
for any finite dimension `d`, any bilinear skew-symmetric Lie bracket `B` satisfying
ad-skew-symmetry `⟨B x y, z⟩ = -⟨y, B x z⟩`, and any compact subgroup `G ⊆ O(d)` containing
`exp(t • ad_B z)` for all `z ∈ ℝ^d` and `t ∈ ℝ`, every `X, T₀ ∈ ℝ^d` admits `g ∈ G` maximizing
`h ↦ ⟨h *ᵥ X, T₀⟩` over `G` with `B (g *ᵥ X) T₀ = 0`. -/
theorem hunt_variational_commuting {d : ℕ}
    (B : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ))
    (hadd : ∀ x y₁ y₂, B x (y₁ + y₂) = B x y₁ + B x y₂)
    (hsmul : ∀ (c : ℝ) x y, B x (c • y) = c • B x y)
    (hskew : ∀ x y, B x y = -B y x)
    (had_skew : ∀ x y z, dotProduct (B x y) z = -dotProduct y (B x z))
    (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ))
    (hG_compact : IsCompact (G : Set (Matrix.orthogonalGroup (Fin d) ℝ)))
    (hexp : ∀ z : Fin d → ℝ, ∀ t : ℝ, ∃ h ∈ G,
      ∀ v : Fin d → ℝ, h.1 *ᵥ v = NormedSpace.exp (t • adCLMOf B hadd hsmul z) v)
    (X T₀ : Fin d → ℝ) :
    ∃ g ∈ G, (∀ h ∈ G, dotProduct (h.1 *ᵥ X) T₀ ≤ dotProduct (g.1 *ᵥ X) T₀) ∧
      B (g.1 *ᵥ X) T₀ = 0 :=
  hunt_variational_subalgebra B hadd hsmul hskew had_skew G hG_compact (fun _ => True)
    (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun z _ t => hexp z t) X T₀ trivial trivial

/-- Non-vacuity check: `hunt_variational_commuting` applies directly to the trivial compact
abelian Lie algebra on `ℝ²` with `G = ⊥ ⊆ O(2)`. -/
example (X T₀ : Fin 2 → ℝ) :
    ∃ g ∈ (⊥ : Subgroup (Matrix.orthogonalGroup (Fin 2) ℝ)),
      (∀ h ∈ (⊥ : Subgroup (Matrix.orthogonalGroup (Fin 2) ℝ)),
        dotProduct (h.1 *ᵥ X) T₀ ≤ dotProduct (g.1 *ᵥ X) T₀) ∧
      (0 : Fin 2 → ℝ) = 0 :=
  hunt_variational_commuting (fun _ _ => (0 : Fin 2 → ℝ))
    (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ _ => by simp) (fun _ _ _ => by simp)
    (⊥ : Subgroup (Matrix.orthogonalGroup (Fin 2) ℝ))
    (by simp [Subgroup.coe_bot])
    (fun z t => ⟨1, Subgroup.one_mem _, fun v => by
      have had : adCLMOf (fun _ _ => (0 : Fin 2 → ℝ)) (fun _ _ _ => by simp)
          (fun _ _ _ => by simp) z = 0 := ContinuousLinearMap.ext fun _ => rfl
      simp [had, NormedSpace.exp_zero]⟩)
    X T₀

end
end EverythingIsALie.Lie
