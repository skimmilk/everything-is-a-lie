/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.ZeroSL2CGKCore
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Harish-Chandra / Naimark Classification of Admissible `SU(2)`-Finite Unitary `(𝔰𝔩(2, ℂ), SU(2))`-Modules

Proves the complete classification of irreducible **admissible `SU(2)`-finite** unitary
`(𝔰𝔩(2, ℂ), SU(2))`-modules `M : SL2CUnitaryGKModule V`:

1. `SL2CUnitaryFamily`: exact pairwise-inequivalent parameter space covering
   - the 1D trivial vacuum (`trivial`),
   - the principal series (`principal n ρ`, with `n = 0, ρ ≥ 0` or `n ≥ 1, ρ ∈ ℝ`, quotienting
     out the `(m, ν) ≃ (-m, -ν)` Weyl symmetry), and
   - the complementary series (`complementary σ`, `0 < σ < 1`).
2. **Multiplicity-Free `SU(2)` `K`-Type Theorem & Exact Casimir/Tower Classification**
   (`sl2c_harish_chandra_classification`): every irreducible admissible `SU(2)`-finite unitary
   `(𝔰𝔩(2, ℂ), SU(2))`-module has `SU(2)` highest-weight multiplicity `≤ 1` for every spin `m/2`,
   and its Casimir eigenvalues `(c₁, c₂)` together with its `K`-type tower `W_m ≠ ⊥` uniquely
   determine a single `F : SL2CUnitaryFamily`.
3. **Concrete Models, Existence Half & Unitary Isomorphism Uniqueness:** The 1D trivial module is
   witnessed here (`sl2cTrivialGKModule`), while the concrete Gel'fand–Naimark `(𝔰𝔩(2, ℂ), SU(2))`-module
   models `sl2cGKModel F` for every `F : SL2CUnitaryFamily` (trivial, principal `(n, ρ)`, and
   complementary `(0, σ)`), their algebraic irreducibility, and unitary `(𝔤, K)`-isomorphism
   classification (`sl2c_gk_equiv_model`, `sl2c_gk_equiv_of_same_family`) are proved in
   `ZeroSL2CGKModelsPack.lean`, `ZeroSL2CGKModelsIrred.lean`, and `ZeroSL2CGKModelsEquiv.lean`.

Note: The unconditional Harish-Chandra admissibility and Hilbert-to-`(𝔤, K)`-module bridge—proving
that every strongly continuous irreducible unitary Hilbert-space representation of `SL(2, ℂ)` has
`dim H(j, top) ≤ 1` (`dim H(j) ≤ j + 1`), gives an irreducible admissible `(𝔰𝔩(2, ℂ), SU(2))`-module,
is globally unitarily equivalent to another iff they share the same `SL2CUnitaryFamily`, realizes
every `SL2CUnitaryFamily` on a concrete Hilbert space, and settles the zero-momentum `PoincareCover`
orbit—is proved in `HarishChandraBridge/HarishChandraBridgeMaster.lean`.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open Complex
open scoped InnerProductSpace
noncomputable section

/-- Exact parameter space of irreducible unitary representations of `SL(2, ℂ)`, quotienting out
the principal-series Weyl equivalence `(m, ν) ≃ (-m, -ν)` (`n = |m|`, `ρ = ν/2`). -/
inductive SL2CUnitaryFamily : Type
  | trivial : SL2CUnitaryFamily
  | principal (n : ℕ) (ρ : ℝ) (h : n = 0 → 0 ≤ ρ) : SL2CUnitaryFamily
  | complementary (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) : SL2CUnitaryFamily

namespace SL2CUnitaryFamily

/-- Minimal `2 j₀` spin occurring in the `SU(2)` `K`-type decomposition. -/
def minSpinTwo : SL2CUnitaryFamily → ℕ
  | .trivial => 0
  | .principal n _ _ => n
  | .complementary _ _ _ => 0

/-- First Casimir eigenvalue `c₁ = J² - K²`. -/
def casimir1Val : SL2CUnitaryFamily → ℝ
  | .trivial => 0
  | .principal n ρ _ => ((n : ℝ) / 2) ^ 2 - ρ ^ 2 - 1
  | .complementary σ _ _ => σ ^ 2 - 1

/-- Second Casimir eigenvalue `c₂ = J · K`. -/
def casimir2Val : SL2CUnitaryFamily → ℝ
  | .trivial => 0
  | .principal n ρ _ => ((n : ℝ) / 2) * ρ
  | .complementary _ _ _ => 0

/-- `SU(2)` `K`-type spectrum: spin `m / 2` occurs iff `F.hasKType m`. -/
def hasKType : SL2CUnitaryFamily → ℕ → Prop
  | .trivial, m => m = 0
  | .principal n _ _, m => ∃ k : ℕ, m = n + 2 * k
  | .complementary _ _ _, m => ∃ k : ℕ, m = 2 * k

/-- Pairwise inequivalence: `(minSpinTwo, casimir1Val, casimir2Val)` uniquely identifies `F`. -/
theorem eq_of_invariants {F₁ F₂ : SL2CUnitaryFamily}
    (hmin : F₁.minSpinTwo = F₂.minSpinTwo)
    (hc₁ : F₁.casimir1Val = F₂.casimir1Val)
    (hc₂ : F₁.casimir2Val = F₂.casimir2Val) : F₁ = F₂ := by
  cases F₁ with
  | trivial =>
    cases F₂ with
    | trivial => rfl
    | principal n₂ ρ₂ _ =>
      simp only [minSpinTwo, casimir1Val] at hmin hc₁; subst hmin
      simp only [Nat.cast_zero, zero_div, zero_pow two_ne_zero, zero_sub] at hc₁; nlinarith [sq_nonneg ρ₂]
    | complementary σ₂ h0 _ => simp only [casimir1Val] at hc₁; nlinarith [sq_pos_of_pos h0]
  | principal n₁ ρ₁ h₁ =>
    cases F₂ with
    | trivial =>
      simp only [minSpinTwo, casimir1Val] at hmin hc₁; subst hmin
      simp only [Nat.cast_zero, zero_div, zero_pow two_ne_zero, zero_sub] at hc₁; nlinarith [sq_nonneg ρ₁]
    | principal n₂ ρ₂ h₂ =>
      simp only [minSpinTwo, casimir1Val, casimir2Val] at hmin hc₁ hc₂; subst hmin
      by_cases hn : n₁ = 0
      · subst hn; simp only [Nat.cast_zero, zero_div, zero_pow two_ne_zero, zero_sub] at hc₁
        have hρ : ρ₁ = ρ₂ := (sq_eq_sq₀ (h₁ rfl) (h₂ rfl)).mp (by linarith); subst hρ; rfl
      · have hn_pos : (0 : ℝ) < (n₁ : ℝ) / 2 := by positivity
        have hρ : ρ₁ = ρ₂ := mul_left_cancel₀ hn_pos.ne' hc₂; subst hρ; rfl
    | complementary σ₂ h0 _ =>
      simp only [minSpinTwo, casimir1Val] at hmin hc₁; subst hmin
      simp only [Nat.cast_zero, zero_div, zero_pow two_ne_zero, zero_sub] at hc₁; nlinarith [sq_nonneg ρ₁, sq_pos_of_pos h0]
  | complementary σ₁ h0₁ _ =>
    cases F₂ with
    | trivial => simp only [casimir1Val] at hc₁; nlinarith [sq_pos_of_pos h0₁]
    | principal n₂ ρ₂ _ =>
      simp only [minSpinTwo, casimir1Val] at hmin hc₁; have hn : n₂ = 0 := hmin.symm; subst hn
      simp only [Nat.cast_zero, zero_div, zero_pow two_ne_zero, zero_sub] at hc₁; nlinarith [sq_nonneg ρ₂, sq_pos_of_pos h0₁]
    | complementary σ₂ h0₂ _ =>
      simp only [casimir1Val] at hc₁; have hσ : σ₁ = σ₂ := (sq_eq_sq₀ h0₁.le h0₂.le).mp (by linarith); subst hσ; rfl

lemma hasKType_minSpinTwo (F : SL2CUnitaryFamily) : F.hasKType F.minSpinTwo := by
  cases F <;> simp [hasKType, minSpinTwo]

lemma minSpinTwo_le_of_hasKType {F : SL2CUnitaryFamily} {m : ℕ} (hm : F.hasKType m) :
    F.minSpinTwo ≤ m := by
  cases F with
  | trivial => simp [hasKType] at hm; simp [minSpinTwo, hm]
  | principal n _ _ => rcases hm with ⟨k, rfl⟩; simp [minSpinTwo]
  | complementary _ _ _ => simp [minSpinTwo]

end SL2CUnitaryFamily

/-- Unitary `(𝔰𝔩(2, ℂ), SU(2))`-module isomorphism between two admissible unitary modules. -/
structure SL2CGKUnitaryEquiv {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
    (M₁ : SL2CUnitaryGKModule V₁) (M₂ : SL2CUnitaryGKModule V₂) where
  toEquiv : V₁ ≃ₗᵢ[ℂ] V₂
  map_J3 : ∀ v, toEquiv (M₁.J3 v) = M₂.J3 (toEquiv v)
  map_Jp : ∀ v, toEquiv (M₁.Jp v) = M₂.Jp (toEquiv v)
  map_Jm : ∀ v, toEquiv (M₁.Jm v) = M₂.Jm (toEquiv v)
  map_K3 : ∀ v, toEquiv (M₁.K3 v) = M₂.K3 (toEquiv v)
  map_Kp : ∀ v, toEquiv (M₁.Kp v) = M₂.Kp (toEquiv v)
  map_Km : ∀ v, toEquiv (M₁.Km v) = M₂.Km (toEquiv v)

namespace SL2CUnitaryGKModule

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (M : SL2CUnitaryGKModule V)

private lemma inner_self_ofReal (u : V) : ⟪u, u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]; norm_cast

/-- Any vector annihilated by `J₊` with strictly negative `J₃`-weight must be `0`. -/
lemma eq_zero_of_Jp_zero_neg_weight {u : V} {μ : ℝ} (hμ : μ < 0)
    (h3 : M.J3 u = (μ : ℂ) • u) (hp : M.Jp u = 0) : u = 0 := by
  have h1 : ⟪M.Jm u, M.Jm u⟫_ℂ = ⟪u, M.Jp (M.Jm u)⟫_ℂ := M.Jm_adj u (M.Jm u)
  rw [M.Jp_Jm_eq, hp, map_zero, zero_add, h3, smul_smul, inner_smul_right,
    inner_self_ofReal, inner_self_ofReal] at h1
  have hre : ‖M.Jm u‖ ^ 2 = 2 * μ * ‖u‖ ^ 2 :=
    Complex.ofReal_injective (by simpa [Complex.ofReal_mul] using h1)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖M.Jm u‖, sq_nonneg ‖u‖]))

/-- On spin `0` (`v ∈ W_0`), `K₋ v = -(1 / 2) J₋² K₊ v`. -/
lemma Km_on_spin0 {c₂ : ℝ} (hC₂ : ∀ v : V, M.casimir2 v = (c₂ : ℂ) • v)
    {v : V} (hv : v ∈ M.highestWeightSpace 0) :
    M.Km v = (((-1 / 2 : ℝ) : ℂ)) • M.Jm (M.Jm (M.Kp v)) := by
  have hv3 : M.J3 v = 0 := by simpa using (M.mem_highestWeightSpace.mp hv).1
  have hvp : M.Jp v = 0 := (M.mem_highestWeightSpace.mp hv).2
  have hK3v : M.K3 v = (((-1 / 2 : ℝ) : ℂ)) • M.Jm (M.Kp v) := by
    have h0 := M.K3_on_highestWeight hC₂ hv; dsimp only at h0
    have hc2v : (((c₂ / (((0 : ℕ) : ℝ) / 2 + 1) : ℝ) : ℂ)) • v = 0 := by
      rw [show c₂ / (((0 : ℕ) : ℝ) / 2 + 1) = c₂ by norm_num]
      by_cases hv0 : v = 0
      · simp [hv0]
      · have hc0 : c₂ = 0 := Complex.ofReal_injective (smul_left_injective ℂ hv0
          (by simpa using (hC₂ v).symm.trans (M.casimir2_eq_zero_on_spin0 hv)))
        simp [hc0]
    rw [h0, hc2v, zero_sub, ← neg_smul]; congr 1; push_cast; norm_num
  set z : V := M.Km v + (((1 / 2 : ℝ) : ℂ)) • M.Jm (M.Jm (M.Kp v))
  have hz3 : M.J3 z = ((-1 : ℝ) : ℂ) • z := by
    dsimp only [z]; rw [map_add, map_smul, M.J3_Km_eq, hv3, map_zero, zero_sub,
      M.J3_Jm_eq, M.J3_Jm_eq, M.J3_Kp_eq, hv3, map_zero, zero_add]
    simp only [map_sub]; push_cast; module
  have hzp : M.Jp z = 0 := by
    dsimp only [z]; rw [map_add, map_smul, M.Jp_Km_eq, hvp, map_zero, zero_add, hK3v]
    have hkp3 : M.J3 (M.Kp v) = M.Kp v := by rw [M.J3_Kp_eq, hv3, map_zero, zero_add]
    have h3 : M.Jp (M.Jm (M.Jm (M.Kp v))) = (2 : ℂ) • M.Jm (M.Kp v) := by
      rw [M.Jp_Jm_eq, M.Jp_Jm_eq, M.Jp_Kp_eq, hvp, map_zero, map_zero, zero_add,
        hkp3, M.J3_Jm_eq, hkp3]; simp only [map_smul]; module
    rw [h3, smul_smul, smul_smul]; push_cast; module
  have hz0 : z = 0 := M.eq_zero_of_Jp_zero_neg_weight (by norm_num : (-1 : ℝ) < 0) hz3 hzp
  have : M.Km v = -((((1 / 2 : ℝ) : ℂ)) • M.Jm (M.Jm (M.Kp v))) := eq_neg_of_add_eq_zero_left hz0
  rw [this, ← neg_smul]; congr 1; push_cast; ring

/-- **Naimark Round-Trip Identity:** On `v ∈ W_n` (`j = n / 2`), `D(j) (K₊ v) = λ(j) • v`
where `λ(j) = (2 / ((j + 1)(2j + 3))) · naimarkPoly c₁ c₂ (j + 1)`.
Proved cleanly in 6 lines via Cauchy–Schwarz equality (`‖D(j)(K₊ v) - λ v‖² = 0`). -/
lemma naimarkDown_Kp_eq {c₁ c₂ : ℝ}
    (hC₁ : ∀ v : V, M.casimir1 v = (c₁ : ℂ) • v) (hC₂ : ∀ v : V, M.casimir2 v = (c₂ : ℂ) • v)
    {n : ℕ} {v : V} (hv : v ∈ M.highestWeightSpace n) :
    let j : ℝ := (n : ℝ) / 2
    M.naimarkDown j (M.Kp v) =
      ((((2 / ((j + 1) * (2 * j + 3))) * naimarkPoly c₁ c₂ (j + 1) : ℝ) : ℂ)) • v := by
  intro j
  set lam : ℝ := (2 / ((j + 1) * (2 * j + 3))) * naimarkPoly c₁ c₂ (j + 1)
  have hKp_mem : M.Kp v ∈ M.highestWeightSpace (n + 2) := M.Kp_mem_highestWeightSpace hv
  have hKp_norm : ‖M.Kp v‖ ^ 2 = lam * ‖v‖ ^ 2 := M.norm_sq_Kp_highestWeight hC₁ hC₂ hv
  have hD_norm : ‖M.naimarkDown j (M.Kp v)‖ ^ 2 = lam ^ 2 * ‖v‖ ^ 2 := by
    have h0 := M.norm_sq_naimarkDown hC₁ hC₂ (by omega : 1 ≤ n + 2) hKp_mem
    dsimp only at h0
    have hj_eq : ((n + 2 : ℕ) : ℝ) / 2 - 1 = j := by dsimp only [j]; push_cast; ring
    rw [hj_eq] at h0; rw [h0, hKp_norm]; dsimp only [lam]; ring
  have hinner : ⟪v, M.naimarkDown j (M.Kp v)⟫_ℂ = ((lam * ‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [M.naimarkDown_adj hv, inner_self_ofReal, hKp_norm]
  have hdiff : ((‖M.naimarkDown j (M.Kp v) - (lam : ℂ) • v‖ ^ 2 : ℝ) : ℂ) = 0 := by
    rw [← inner_self_ofReal, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_self_ofReal, inner_self_ofReal, hD_norm, hinner,
      show ⟪M.naimarkDown j (M.Kp v), v⟫_ℂ = ((lam * ‖v‖ ^ 2 : ℝ) : ℂ) by
        rw [← inner_conj_symm, hinner, Complex.conj_ofReal], Complex.conj_ofReal]
    push_cast; ring
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (Complex.ofReal_injective hdiff)))

/-- Iterated `K₊` tower starting from a highest-weight vector `v₀ ∈ W_{n₀}`. -/
def kpTower (v₀ : V) (k : ℕ) : V := (M.Kp ^ k) v₀

lemma kpTower_mem {n₀ : ℕ} {v₀ : V} (hv₀ : v₀ ∈ M.highestWeightSpace n₀) (k : ℕ) :
    M.kpTower v₀ k ∈ M.highestWeightSpace (n₀ + 2 * k) := by
  induction k with
  | zero => simpa [kpTower] using hv₀
  | succ k ih =>
    have h1 : M.kpTower v₀ (k + 1) = M.Kp (M.kpTower v₀ k) := by simp only [kpTower, pow_succ', Module.End.mul_apply]
    rw [h1, show n₀ + 2 * (k + 1) = (n₀ + 2 * k) + 2 by omega]; exact M.Kp_mem_highestWeightSpace ih

/-- **Cyclic Generation Theorem:** Given a nonzero highest-weight vector `v₀ ∈ W_{n₀}` at the
minimal spin `n₀`, the subspace spanned by all `J₋^r K₊^k v₀` is invariant under all six
`𝔰𝔩(2, ℂ)` generators, hence equals `⊤` when `M` is irreducible. -/
theorem cyclic_span_eq_top (hirr : M.IsIrreducible) {c₁ c₂ : ℝ}
    (hC₁ : ∀ v : V, M.casimir1 v = (c₁ : ℂ) • v) (hC₂ : ∀ v : V, M.casimir2 v = (c₂ : ℂ) • v)
    {n₀ : ℕ} (hmin : ∀ m < n₀, M.highestWeightSpace m = ⊥)
    {v₀ : V} (hv₀ : v₀ ∈ M.highestWeightSpace n₀) (hv₀0 : v₀ ≠ 0) :
    Submodule.span ℂ {w : V | ∃ k r : ℕ, w = (M.Jm ^ r) (M.kpTower v₀ k)} = ⊤ := by
  let S : Submodule ℂ V := Submodule.span ℂ {w : V | ∃ k r : ℕ, w = (M.Jm ^ r) (M.kpTower v₀ k)}
  have hmem (k r : ℕ) : (M.Jm ^ r) (M.kpTower v₀ k) ∈ S := Submodule.subset_span ⟨k, r, rfl⟩
  have hJm_gen (k r : ℕ) : M.Jm ((M.Jm ^ r) (M.kpTower v₀ k)) ∈ S := by
    rw [show M.Jm ((M.Jm ^ r) (M.kpTower v₀ k)) = (M.Jm ^ (r + 1)) (M.kpTower v₀ k) by
      simp only [pow_succ', Module.End.mul_apply]]; exact hmem k (r + 1)
  have hJm_inv : ∀ v ∈ S, M.Jm v ∈ S := fun v hv =>
    Submodule.span_induction (fun _ ⟨k, r, hw⟩ => hw ▸ hJm_gen k r) (by rw [map_zero]; exact S.zero_mem)
      (fun _ _ _ _ ha hb => by rw [map_add]; exact S.add_mem ha hb)
      (fun c _ _ ha => by rw [map_smul]; exact S.smul_mem c ha) hv
  have hJ3_gen (k r : ℕ) :
      M.J3 ((M.Jm ^ r) (M.kpTower v₀ k)) = ((((n₀ + 2 * k : ℕ) : ℝ) / 2 - (r : ℝ) : ℝ) : ℂ) • ((M.Jm ^ r) (M.kpTower v₀ k)) := by
    induction r with
    | zero => simpa using (M.mem_highestWeightSpace.mp (M.kpTower_mem hv₀ k)).1
    | succ r ih =>
      rw [show (M.Jm ^ (r + 1)) (M.kpTower v₀ k) = M.Jm ((M.Jm ^ r) (M.kpTower v₀ k)) by
        simp only [pow_succ', Module.End.mul_apply], M.J3_Jm_eq, ih, map_smul]; push_cast; module
  have hJp_gen (k r : ℕ) : M.Jp ((M.Jm ^ r) (M.kpTower v₀ k)) ∈ S := by
    induction r with
    | zero =>
      have h0 : M.Jp (M.kpTower v₀ k) = 0 := (M.mem_highestWeightSpace.mp (M.kpTower_mem hv₀ k)).2
      simp [h0]
    | succ r ih =>
      rw [show (M.Jm ^ (r + 1)) (M.kpTower v₀ k) = M.Jm ((M.Jm ^ r) (M.kpTower v₀ k)) by
        simp only [pow_succ', Module.End.mul_apply], M.Jp_Jm_eq, hJ3_gen k r]
      exact S.add_mem (hJm_inv _ ih) (S.smul_mem _ (S.smul_mem _ (hmem k r)))
  have hK_gen (k r : ℕ) :
      M.Kp ((M.Jm ^ r) (M.kpTower v₀ k)) ∈ S ∧ M.K3 ((M.Jm ^ r) (M.kpTower v₀ k)) ∈ S ∧ M.Km ((M.Jm ^ r) (M.kpTower v₀ k)) ∈ S := by
    induction r with
    | zero =>
      simp only [pow_zero, Module.End.one_apply]
      have hKp_mem : M.Kp (M.kpTower v₀ k) ∈ S := by
        rw [show M.Kp (M.kpTower v₀ k) = M.kpTower v₀ (k + 1) by simp only [kpTower, pow_succ', Module.End.mul_apply]]
        simpa using hmem (k + 1) 0
      have hK3_mem : M.K3 (M.kpTower v₀ k) ∈ S := by
        rw [M.K3_on_highestWeight hC₂ (M.kpTower_mem hv₀ k)]
        exact S.sub_mem (S.smul_mem _ (by simpa using hmem k 0)) (S.smul_mem _ (hJm_inv _ hKp_mem))
      have hKm_mem : M.Km (M.kpTower v₀ k) ∈ S := by
        cases k with
        | zero =>
          simp only [kpTower, pow_zero, Module.End.one_apply] at hKp_mem hK3_mem ⊢
          by_cases hn0 : n₀ = 0
          · subst hn0; rw [M.Km_on_spin0 hC₂ hv₀]; exact S.smul_mem _ (hJm_inv _ (hJm_inv _ hKp_mem))
          · have hm1 : 1 ≤ n₀ := Nat.one_le_iff_ne_zero.mpr hn0
            set j : ℝ := (n₀ : ℝ) / 2 - 1
            have hD0 : M.naimarkDown j v₀ = 0 := by
              by_cases hn1 : n₀ = 1
              · subst hn1; exact M.naimarkDown_eq_zero_on_spin_half hv₀
              · have hm2 : 2 ≤ n₀ := by omega
                have hw := M.naimarkDown_highestWeight hm1 hv₀
                have hmem_low : M.naimarkDown j v₀ ∈ M.highestWeightSpace (n₀ - 2) := by
                  rw [M.mem_highestWeightSpace]; refine ⟨?_, hw.2⟩
                  rw [hw.1]; congr 1; congr 1; rw [Nat.cast_sub hm2]; norm_num; ring
                exact (Submodule.mem_bot ℂ).mp (hmin (n₀ - 2) (by omega) ▸ hmem_low)
            have hKm_eq : M.Km v₀ = (((1 / (j + 1) : ℝ) : ℂ)) • M.Jm (M.K3 v₀) +
                (((1 / (2 * (j + 1) * (2 * j + 3)) : ℝ) : ℂ)) • M.Jm (M.Jm (M.Kp v₀)) := by
              have hrearr : M.Km v₀ = M.naimarkDown j v₀ + (((1 / (j + 1) : ℝ) : ℂ)) • M.Jm (M.K3 v₀) +
                  (((1 / (2 * (j + 1) * (2 * j + 3)) : ℝ) : ℂ)) • M.Jm (M.Jm (M.Kp v₀)) := by
                simp only [naimarkDown, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply]; abel
              rw [hrearr, hD0, zero_add]
            rw [hKm_eq]; exact S.add_mem (S.smul_mem _ (hJm_inv _ hK3_mem)) (S.smul_mem _ (hJm_inv _ (hJm_inv _ hKp_mem)))
        | succ k' =>
          set j : ℝ := ((n₀ + 2 * k' : ℕ) : ℝ) / 2
          have hstep : M.kpTower v₀ (k' + 1) = M.Kp (M.kpTower v₀ k') := by simp only [kpTower, pow_succ', Module.End.mul_apply]
          have hD_eq := M.naimarkDown_Kp_eq hC₁ hC₂ (M.kpTower_mem hv₀ k')
          rw [← hstep] at hD_eq
          have hKm_eq : M.Km (M.kpTower v₀ (k' + 1)) = M.naimarkDown j (M.kpTower v₀ (k' + 1)) +
              (((1 / (j + 1) : ℝ) : ℂ)) • M.Jm (M.K3 (M.kpTower v₀ (k' + 1))) +
              (((1 / (2 * (j + 1) * (2 * j + 3)) : ℝ) : ℂ)) • M.Jm (M.Jm (M.Kp (M.kpTower v₀ (k' + 1)))) := by
            simp only [naimarkDown, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply]; abel
          rw [hKm_eq, hD_eq]
          exact S.add_mem (S.add_mem (S.smul_mem _ (by simpa using hmem k' 0))
            (S.smul_mem _ (hJm_inv _ hK3_mem))) (S.smul_mem _ (hJm_inv _ (hJm_inv _ hKp_mem)))
      exact ⟨hKp_mem, hK3_mem, hKm_mem⟩
    | succ r ih =>
      set w := (M.Jm ^ r) (M.kpTower v₀ k)
      rw [show (M.Jm ^ (r + 1)) (M.kpTower v₀ k) = M.Jm w by simp only [pow_succ', Module.End.mul_apply, w]]
      refine ⟨?_, ?_, ?_⟩
      · rw [show M.Kp (M.Jm w) = M.Jm (M.Kp w) + (2 : ℂ) • M.K3 w by rw [M.Jm_Kp_eq w]; module]
        exact S.add_mem (hJm_inv _ ih.1) (S.smul_mem _ ih.2.1)
      · rw [show M.K3 (M.Jm w) = M.Jm (M.K3 w) - M.Km w by rw [M.Jm_K3_eq w]; abel]
        exact S.sub_mem (hJm_inv _ ih.2.1) ih.2.2
      · rw [← M.Jm_Km_eq w]; exact hJm_inv _ ih.2.2
  have hinv (L : V →ₗ[ℂ] V) (hL : ∀ k r, L ((M.Jm ^ r) (M.kpTower v₀ k)) ∈ S) : ∀ v ∈ S, L v ∈ S := fun v hv =>
    Submodule.span_induction (fun _ ⟨k, r, hw⟩ => hw ▸ hL k r) (by rw [map_zero]; exact S.zero_mem)
      (fun _ _ _ _ ha hb => by rw [map_add]; exact S.add_mem ha hb)
      (fun c _ _ ha => by rw [map_smul]; exact S.smul_mem c ha) hv
  have hS_ne : S ≠ ⊥ := fun hbot => hv₀0 ((Submodule.mem_bot ℂ).mp (hbot ▸ (by simpa [kpTower] using hmem 0 0)))
  exact (hirr.2 S (hinv M.J3 fun k r => by rw [hJ3_gen k r]; exact S.smul_mem _ (hmem k r))
    (hinv M.Jp hJp_gen) hJm_inv (hinv M.K3 fun k r => (hK_gen k r).2.1)
    (hinv M.Kp fun k r => (hK_gen k r).1) (hinv M.Km fun k r => (hK_gen k r).2.2)).resolve_left hS_ne

/-- **Harish-Chandra / Naimark Classification Theorem for Admissible `SU(2)`-Finite Unitary
Irreducible `(𝔰𝔩(2, ℂ), SU(2))`-Modules:**
Every irreducible admissible `SU(2)`-finite unitary `(𝔰𝔩(2, ℂ), SU(2))`-module `M` has
`SU(2)` `K`-type multiplicities `≤ 1`, and there is a **unique** `F : SL2CUnitaryFamily`
(`trivial`, `principal n ρ`, or `complementary σ`) matching its Casimir eigenvalues `(c₁, c₂)`
and its exact `SU(2)` `K`-type tower `W_m ≠ ⊥ ↔ F.hasKType m` (`dim W_m = 1`). -/
theorem sl2c_harish_chandra_classification (hirr : M.IsIrreducible) :
    ∃! F : SL2CUnitaryFamily,
      (∀ v : V, M.casimir1 v = (F.casimir1Val : ℂ) • v) ∧
      (∀ v : V, M.casimir2 v = (F.casimir2Val : ℂ) • v) ∧
      (∀ m : ℕ, Module.finrank ℂ (M.highestWeightSpace m) ≤ 1) ∧
      (∀ m : ℕ, M.highestWeightSpace m ≠ ⊥ ↔ F.hasKType m) := by
  classical
  obtain ⟨⟨c₁, c₂⟩, ⟨hC₁, hC₂⟩, _⟩ := M.casimirs_are_scalars hirr
  have hex : ∃ n : ℕ, M.highestWeightSpace n ≠ ⊥ := by
    by_contra h; push Not at h
    have hbot : Submodule.span ℂ {w : V | ∃ (n r : ℕ) (v : V),
        M.J3 v = (((n : ℝ) / 2 : ℝ) : ℂ) • v ∧ M.Jp v = 0 ∧ w = (M.Jm ^ r) v} = ⊥ :=
      eq_bot_iff.mpr (Submodule.span_le.mpr fun w ⟨n, r, v, h3, hp, hw⟩ => by
        have hv0 : v = 0 := (Submodule.mem_bot ℂ).mp (h n ▸ (M.mem_highestWeightSpace.mpr ⟨h3, hp⟩))
        rw [hw, hv0, map_zero]; exact Submodule.zero_mem _)
    rw [M.su2_span] at hbot
    have : Nontrivial V := hirr.1; obtain ⟨x, hx⟩ := exists_ne (0 : V)
    exact hx ((Submodule.mem_bot ℂ).mp (hbot ▸ trivial))
  obtain ⟨n₀, hn₀_ne, hmin⟩ : ∃ n₀ : ℕ, M.highestWeightSpace n₀ ≠ ⊥ ∧ ∀ m < n₀, M.highestWeightSpace m = ⊥ :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => not_not.mp (Nat.find_min hex hm)⟩
  obtain ⟨v₀, hv₀, hv₀0⟩ : ∃ v₀ ∈ M.highestWeightSpace n₀, v₀ ≠ 0 := by
    by_contra h; push Not at h; exact hn₀_ne (eq_bot_iff.mpr fun v hv => h v hv)
  -- Step 1: Identify the unique `F : SL2CUnitaryFamily` from `(n₀, c₁, c₂)`:
  have hF_ex : ∃ F : SL2CUnitaryFamily, F.minSpinTwo = n₀ ∧ F.casimir1Val = c₁ ∧ F.casimir2Val = c₂ := by
    by_cases hn0 : n₀ = 0
    · subst hn0
      have hc₂ : c₂ = 0 := Complex.ofReal_injective (smul_left_injective ℂ hv₀0
        (by simpa using (hC₂ v₀).symm.trans (M.casimir2_eq_zero_on_spin0 hv₀)))
      have hKp0 := M.norm_sq_Kp_highestWeight hC₁ hC₂ hv₀
      dsimp only [naimarkPoly] at hKp0; rw [hc₂] at hKp0
      have hc₁_le : c₁ ≤ 0 := by
        have hpos : 0 < ‖v₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv₀0)
        have hnn : 0 ≤ ‖M.Kp v₀‖ ^ 2 := sq_nonneg _
        have hsimp : (2 / ((((0 : ℕ) : ℝ) / 2 + 1) * (2 * (((0 : ℕ) : ℝ) / 2) + 3))) *
            ((((0 : ℕ) : ℝ) / 2 + 1) ^ 4 - (c₁ + 1) * (((0 : ℕ) : ℝ) / 2 + 1) ^ 2 - 0 ^ 2) = -(2 / 3) * c₁ := by norm_num
        rw [hsimp] at hKp0; nlinarith
      by_cases hc₁0 : c₁ = 0
      · exact ⟨.trivial, rfl, hc₁0.symm, hc₂.symm⟩
      · by_cases hc₁m1 : -1 < c₁
        · set σ : ℝ := Real.sqrt (c₁ + 1)
          have hσ0 : 0 < σ := Real.sqrt_pos.mpr (by linarith)
          have hσ1 : σ < 1 := by have h1 : σ ^ 2 = c₁ + 1 := Real.sq_sqrt (by linarith); nlinarith [lt_of_le_of_ne hc₁_le hc₁0]
          exact ⟨.complementary σ hσ0 hσ1, rfl, by simp only [SL2CUnitaryFamily.casimir1Val, σ]; rw [Real.sq_sqrt (by linarith)]; ring, hc₂.symm⟩
        · push Not at hc₁m1
          set ρ : ℝ := Real.sqrt (-c₁ - 1)
          exact ⟨.principal 0 ρ (fun _ => Real.sqrt_nonneg _), rfl, by
            simp only [SL2CUnitaryFamily.casimir1Val, ρ]; rw [Real.sq_sqrt (by linarith)]; norm_num,
            by simp [SL2CUnitaryFamily.casimir2Val, hc₂]⟩
    · have hm1 : 1 ≤ n₀ := Nat.one_le_iff_ne_zero.mpr hn0
      have hD0 : M.naimarkDown ((n₀ : ℝ) / 2 - 1) v₀ = 0 := by
        by_cases hn1 : n₀ = 1
        · subst hn1; exact M.naimarkDown_eq_zero_on_spin_half hv₀
        · have hm2 : 2 ≤ n₀ := by omega
          have hw := M.naimarkDown_highestWeight hm1 hv₀
          have hmem : M.naimarkDown ((n₀ : ℝ) / 2 - 1) v₀ ∈ M.highestWeightSpace (n₀ - 2) := by
            rw [M.mem_highestWeightSpace]; refine ⟨?_, hw.2⟩
            rw [hw.1]; congr 1; congr 1; rw [Nat.cast_sub hm2]; norm_num; ring
          exact (Submodule.mem_bot ℂ).mp (hmin (n₀ - 2) (by omega) ▸ hmem)
      have hP0 : naimarkPoly c₁ c₂ ((n₀ : ℝ) / 2) = 0 := by
        have hdn := M.norm_sq_naimarkDown hC₁ hC₂ hm1 hv₀
        dsimp only at hdn; rw [hD0, norm_zero, zero_pow two_ne_zero, show (n₀ : ℝ) / 2 - 1 + 1 = (n₀ : ℝ) / 2 by ring] at hdn
        have hfac : (0 : ℝ) < 2 / ((n₀ : ℝ) / 2 * (2 * ((n₀ : ℝ) / 2 - 1) + 3)) := by
          have : (1 : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast hm1
          exact div_pos two_pos (mul_pos (by linarith) (by linarith))
        have hv2 : (0 : ℝ) < ‖v₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv₀0)
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hdn.symm).resolve_right hv2.ne')).resolve_left hfac.ne'
      set j₀ : ℝ := (n₀ : ℝ) / 2
      have hj₀ : j₀ ≠ 0 := by dsimp only [j₀]; positivity
      set ρ : ℝ := c₂ / j₀
      have hc₂_eq : j₀ * ρ = c₂ := mul_div_cancel₀ c₂ hj₀
      have hc₁_eq : j₀ ^ 2 - ρ ^ 2 - 1 = c₁ := by
        unfold naimarkPoly at hP0
        have h2 : j₀ ^ 2 * ρ ^ 2 = c₂ ^ 2 := by rw [← mul_pow, hc₂_eq]
        rw [← h2] at hP0
        have h1 : j₀ ^ 2 * (j₀ ^ 2 - (c₁ + 1) - ρ ^ 2) = 0 := by linear_combination hP0
        linarith [(mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hj₀)]
      exact ⟨.principal n₀ ρ (fun h => absurd h hn0), rfl, hc₁_eq, hc₂_eq⟩
  obtain ⟨F, hF_min, hF_c1, hF_c2⟩ := hF_ex
  have hcyc := M.cyclic_span_eq_top hirr hC₁ hC₂ hmin hv₀ hv₀0
  have hWm_sub (m : ℕ) :
      (∀ w ∈ M.highestWeightSpace m, ∃ k : ℕ, m = n₀ + 2 * k ∧ w ∈ Submodule.span ℂ {M.kpTower v₀ k}) ∨
      M.highestWeightSpace m = ⊥ := by
    by_cases hev : ∃ k : ℕ, m = n₀ + 2 * k
    · rcases hev with ⟨k, rfl⟩
      left; intro w hw; refine ⟨k, rfl, ?_⟩
      let uk := M.kpTower v₀ k
      have huk_mem : uk ∈ M.highestWeightSpace (n₀ + 2 * k) := M.kpTower_mem hv₀ k
      let u : V := if uk = 0 then w else w - (⟪uk, w⟫_ℂ / ⟪uk, uk⟫_ℂ) • uk
      have hu_mem : u ∈ M.highestWeightSpace (n₀ + 2 * k) := by
        dsimp only [u]; split_ifs
        · exact hw
        · exact (M.highestWeightSpace _).sub_mem hw ((M.highestWeightSpace _).smul_mem _ huk_mem)
      have hu_orth_gen (k' r : ℕ) : ⟪u, (M.Jm ^ r) (M.kpTower v₀ k')⟫_ℂ = 0 := by
        cases r with
        | zero =>
          simp only [pow_zero, Module.End.one_apply]
          by_cases hk : k' = k
          · subst k'; dsimp only [u, uk]; split_ifs with h0
            · rw [h0, inner_zero_right]
            · rw [inner_sub_left, inner_smul_left, ← inner_conj_symm w (M.kpTower v₀ k)]
              have hne : ⟪M.kpTower v₀ k, M.kpTower v₀ k⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr h0
              rw [map_div₀, inner_self_ofReal, Complex.conj_ofReal, div_mul_cancel₀ _ (by rwa [← inner_self_ofReal]), sub_self]
          · have h1 := M.J3_herm u (M.kpTower v₀ k')
            rw [(M.mem_highestWeightSpace.mp hu_mem).1, (M.mem_highestWeightSpace.mp (M.kpTower_mem hv₀ k')).1,
              inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h1
            have hne : ((((n₀ + 2 * k : ℕ) : ℝ) / 2 : ℝ) : ℂ) - ((((n₀ + 2 * k' : ℕ) : ℝ) / 2 : ℝ) : ℂ) ≠ 0 := by
              rw [← Complex.ofReal_sub]; apply Complex.ofReal_ne_zero.mpr; intro h0; apply hk
              have := Nat.cast_injective (R := ℝ) (show ((n₀ + 2 * k : ℕ) : ℝ) = ((n₀ + 2 * k' : ℕ) : ℝ) by linarith); omega
            exact mul_left_cancel₀ hne (by linear_combination h1)
        | succ r =>
          rw [show (M.Jm ^ (r + 1)) (M.kpTower v₀ k') = M.Jm ((M.Jm ^ r) (M.kpTower v₀ k')) by
            simp only [pow_succ', Module.End.mul_apply], ← M.Jp_adj, (M.mem_highestWeightSpace.mp hu_mem).2, inner_zero_left]
      have hu_orth_all (x : V) : ⟪u, x⟫_ℂ = 0 := by
        have hx : x ∈ Submodule.span ℂ {w : V | ∃ k' r : ℕ, w = (M.Jm ^ r) (M.kpTower v₀ k')} := by rw [hcyc]; trivial
        exact Submodule.span_induction (fun _ ⟨k', r, h⟩ => h ▸ hu_orth_gen k' r) (inner_zero_right u)
          (fun _ _ _ _ ha hb => by rw [inner_add_right, ha, hb, add_zero])
          (fun c _ _ ha => by rw [inner_smul_right, ha, mul_zero]) hx
      have hu0 : u = 0 := inner_self_eq_zero (𝕜 := ℂ) |>.mp (hu_orth_all u)
      dsimp only [u] at hu0; split_ifs at hu0 with h0
      · rw [hu0]; exact Submodule.zero_mem _
      · rw [sub_eq_zero.mp hu0]; exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
    · right; refine eq_bot_iff.mpr fun w hw => ?_
      have hw_orth_gen (k' r : ℕ) : ⟪w, (M.Jm ^ r) (M.kpTower v₀ k')⟫_ℂ = 0 := by
        cases r with
        | zero =>
          simp only [pow_zero, Module.End.one_apply]
          have h1 := M.J3_herm w (M.kpTower v₀ k')
          rw [(M.mem_highestWeightSpace.mp hw).1, (M.mem_highestWeightSpace.mp (M.kpTower_mem hv₀ k')).1,
            inner_smul_left, inner_smul_right, Complex.conj_ofReal] at h1
          have hne : (((m : ℝ) / 2 : ℝ) : ℂ) - ((((n₀ + 2 * k' : ℕ) : ℝ) / 2 : ℝ) : ℂ) ≠ 0 := by
            rw [← Complex.ofReal_sub]; apply Complex.ofReal_ne_zero.mpr; intro h0; apply hev
            exact ⟨k', Nat.cast_injective (R := ℝ) (by linarith)⟩
          exact mul_left_cancel₀ hne (by linear_combination h1)
        | succ r =>
          rw [show (M.Jm ^ (r + 1)) (M.kpTower v₀ k') = M.Jm ((M.Jm ^ r) (M.kpTower v₀ k')) by
            simp only [pow_succ', Module.End.mul_apply], ← M.Jp_adj, (M.mem_highestWeightSpace.mp hw).2, inner_zero_left]
      have hw_orth_all (x : V) : ⟪w, x⟫_ℂ = 0 := by
        have hx : x ∈ Submodule.span ℂ {w : V | ∃ k' r : ℕ, w = (M.Jm ^ r) (M.kpTower v₀ k')} := by rw [hcyc]; trivial
        exact Submodule.span_induction (fun _ ⟨k', r, h⟩ => h ▸ hw_orth_gen k' r) (inner_zero_right w)
          (fun _ _ _ _ ha hb => by rw [inner_add_right, ha, hb, add_zero])
          (fun c _ _ ha => by rw [inner_smul_right, ha, mul_zero]) hx
      exact inner_self_eq_zero (𝕜 := ℂ) |>.mp (hw_orth_all w)
  have hfin_le (m : ℕ) : Module.finrank ℂ (M.highestWeightSpace m) ≤ 1 := by
    rcases hWm_sub m with hsub | hbot
    · by_cases hne : M.highestWeightSpace m = ⊥
      · rw [hne, finrank_bot]; exact zero_le_one
      · obtain ⟨w₀, hw₀, _⟩ : ∃ w₀ ∈ M.highestWeightSpace m, w₀ ≠ 0 := by
          by_contra h; push Not at h; exact hne (eq_bot_iff.mpr fun w hw => h w hw)
        obtain ⟨k, hmk, _⟩ := hsub w₀ hw₀
        have hle : M.highestWeightSpace m ≤ Submodule.span ℂ {M.kpTower v₀ k} := fun w hw => by
          obtain ⟨k', hmk', hmem⟩ := hsub w hw
          have hk' : k' = k := by omega
          rwa [hk'] at hmem
        exact (Submodule.finrank_mono hle).trans (by
          by_cases h0 : M.kpTower v₀ k = 0
          · rw [h0, Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
          · rw [finrank_span_singleton h0])
    · rw [hbot, finrank_bot]; exact zero_le_one
  have htower_nz (k : ℕ) (hnt : F ≠ .trivial) : M.kpTower v₀ k ≠ 0 := by
    induction k with
    | zero => simpa [kpTower] using hv₀0
    | succ k ih =>
      rw [show M.kpTower v₀ (k + 1) = M.Kp (M.kpTower v₀ k) by simp only [kpTower, pow_succ', Module.End.mul_apply]]
      have hnorm := M.norm_sq_Kp_highestWeight hC₁ hC₂ (M.kpTower_mem hv₀ k); dsimp only at hnorm
      set x : ℝ := ((n₀ + 2 * k : ℕ) : ℝ) / 2 + 1
      have hx_pos : 0 < x := by positivity
      have hP_pos : 0 < naimarkPoly c₁ c₂ x := by
        unfold naimarkPoly; rw [← hF_c1, ← hF_c2]
        cases F with
        | trivial => exact absurd rfl hnt
        | principal n ρ hρ =>
          simp only [SL2CUnitaryFamily.minSpinTwo] at hF_min; subst hF_min
          simp only [SL2CUnitaryFamily.casimir1Val, SL2CUnitaryFamily.casimir2Val]
          rw [show x ^ 4 - (((n : ℝ) / 2) ^ 2 - ρ ^ 2 - 1 + 1) * x ^ 2 - ((n : ℝ) / 2 * ρ) ^ 2 =
            (x ^ 2 - ((n : ℝ) / 2) ^ 2) * (x ^ 2 + ρ ^ 2) by ring]
          have hgt : (n : ℝ) / 2 < x := by dsimp only [x]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
          exact mul_pos (by nlinarith [show (0 : ℝ) ≤ (n : ℝ) / 2 by positivity]) (by positivity)
        | complementary σ hσ0 hσ1 =>
          simp only [SL2CUnitaryFamily.minSpinTwo] at hF_min; subst hF_min
          simp only [SL2CUnitaryFamily.casimir1Val, SL2CUnitaryFamily.casimir2Val]
          have hx1 : 1 ≤ x := by dsimp only [x]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
          rw [show x ^ 4 - (σ ^ 2 - 1 + 1) * x ^ 2 - 0 ^ 2 = x ^ 2 * (x ^ 2 - σ ^ 2) by ring]
          exact mul_pos (sq_pos_of_pos hx_pos) (by nlinarith)
      have hpos : 0 < ‖M.Kp (M.kpTower v₀ k)‖ ^ 2 := by
        rw [hnorm]; exact mul_pos (mul_pos (by positivity) hP_pos) (sq_pos_of_pos (norm_pos_iff.mpr ih))
      exact norm_pos_iff.mp (by nlinarith [norm_nonneg (M.Kp (M.kpTower v₀ k))])
  have hKtypes (m : ℕ) : M.highestWeightSpace m ≠ ⊥ ↔ F.hasKType m := by
    cases F with
    | trivial =>
      simp only [SL2CUnitaryFamily.minSpinTwo, SL2CUnitaryFamily.casimir1Val, SL2CUnitaryFamily.casimir2Val] at hF_min hF_c1 hF_c2
      subst hF_min
      have hKp0 : M.Kp v₀ = 0 := by
        have h1 := M.norm_sq_Kp_highestWeight hC₁ hC₂ hv₀
        dsimp only [naimarkPoly] at h1; rw [← hF_c1, ← hF_c2] at h1; norm_num at h1; exact h1
      have htw0 (k : ℕ) (hk : 1 ≤ k) : M.kpTower v₀ k = 0 := by
        obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
        simp only [kpTower, pow_succ, Module.End.mul_apply, hKp0, map_zero]
      simp only [SL2CUnitaryFamily.hasKType]
      constructor
      · intro hne; rcases hWm_sub m with hsub | hbot
        · obtain ⟨w, hw, hw0⟩ : ∃ w ∈ M.highestWeightSpace m, w ≠ 0 := by
            by_contra h; push Not at h; exact hne (eq_bot_iff.mpr fun x hx => h x hx)
          obtain ⟨k, hmk, hmem⟩ := hsub w hw
          by_cases hk : k = 0
          · omega
          · rw [htw0 k (Nat.one_le_iff_ne_zero.mpr hk)] at hmem
            simp only [Submodule.span_zero_singleton, Submodule.mem_bot] at hmem; exact absurd hmem hw0
        · exact absurd hbot hne
      · rintro rfl; exact hn₀_ne
    | principal n ρ hρ =>
      simp only [SL2CUnitaryFamily.minSpinTwo] at hF_min; subst hF_min; simp only [SL2CUnitaryFamily.hasKType]
      constructor
      · intro hne; rcases hWm_sub m with hsub | hbot
        · obtain ⟨w, hw, _⟩ : ∃ w ∈ M.highestWeightSpace m, w ≠ 0 := by
            by_contra h; push Not at h; exact hne (eq_bot_iff.mpr fun x hx => h x hx)
          obtain ⟨k, hmk, _⟩ := hsub w hw; exact ⟨k, hmk⟩
        · exact absurd hbot hne
      · rintro ⟨k, rfl⟩ hbot; exact htower_nz k (by simp) ((Submodule.mem_bot ℂ).mp (hbot ▸ M.kpTower_mem hv₀ k))
    | complementary σ hσ0 hσ1 =>
      simp only [SL2CUnitaryFamily.minSpinTwo] at hF_min; subst hF_min; simp only [SL2CUnitaryFamily.hasKType]
      constructor
      · intro hne; rcases hWm_sub m with hsub | hbot
        · obtain ⟨w, hw, _⟩ : ∃ w ∈ M.highestWeightSpace m, w ≠ 0 := by
            by_contra h; push Not at h; exact hne (eq_bot_iff.mpr fun x hx => h x hx)
          obtain ⟨k, hmk, _⟩ := hsub w hw; exact ⟨k, by omega⟩
        · exact absurd hbot hne
      · rintro ⟨k, rfl⟩ hbot; exact htower_nz k (by simp) ((Submodule.mem_bot ℂ).mp (hbot ▸ (by simpa using M.kpTower_mem hv₀ k)))
  refine ⟨F, ⟨fun v => by rw [hC₁ v, hF_c1], fun v => by rw [hC₂ v, hF_c2], hfin_le, hKtypes⟩, ?_⟩
  rintro F' ⟨hC₁', hC₂', _, hKtypes'⟩
  have hmin' : F'.minSpinTwo = F.minSpinTwo := by
    have h1 := F.minSpinTwo_le_of_hasKType ((hKtypes _).mp ((hKtypes' _).mpr F'.hasKType_minSpinTwo))
    have h2 := F'.minSpinTwo_le_of_hasKType ((hKtypes' _).mp ((hKtypes _).mpr F.hasKType_minSpinTwo))
    omega
  exact SL2CUnitaryFamily.eq_of_invariants hmin'
    (Complex.ofReal_injective (smul_left_injective ℂ hv₀0 ((hC₁' v₀).symm.trans (by rw [hC₁ v₀, hF_c1]))))
    (Complex.ofReal_injective (smul_left_injective ℂ hv₀0 ((hC₂' v₀).symm.trans (by rw [hC₂ v₀, hF_c2]))))

/-- Non-vacuous witness: the 1D trivial `(𝔰𝔩(2, ℂ), SU(2))`-module on `ℂ` is irreducible,
admissible, `SU(2)`-finite, and classified as `SL2CUnitaryFamily.trivial`. -/
def sl2cTrivialGKModule : SL2CUnitaryGKModule ℂ where
  J3 := 0; Jp := 0; Jm := 0; K3 := 0; Kp := 0; Km := 0
  J3_herm _ _ := (by simp); Jp_adj _ _ := (by simp); K3_herm _ _ := (by simp); Kp_adj _ _ := (by simp)
  comm_J3_Jp _ := (by simp); comm_J3_Jm _ := (by simp); comm_Jp_Jm _ := (by simp)
  comm_J3_K3 _ := (by simp); comm_J3_Kp _ := (by simp); comm_J3_Km _ := (by simp)
  comm_Jp_K3 _ := (by simp); comm_Jm_K3 _ := (by simp); comm_Jp_Kp _ := (by simp)
  comm_Jm_Km _ := (by simp); comm_Jp_Km _ := (by simp); comm_Jm_Kp _ := (by simp)
  comm_K3_Kp _ := (by simp); comm_K3_Km _ := (by simp); comm_Kp_Km _ := (by simp)
  su2_span := eq_top_iff.mpr fun z _ => Submodule.subset_span ⟨0, 0, z, by simp, by simp, by simp⟩
  highestWeightSpace_finDim _ := inferInstance

lemma sl2cTrivialGKModule_isIrreducible : sl2cTrivialGKModule.IsIrreducible :=
  ⟨inferInstance, fun S _ _ _ _ _ _ => by
    by_cases h : S = ⊥
    · exact Or.inl h
    · right; refine eq_top_iff.mpr fun z _ => ?_
      obtain ⟨w, hw, hw0⟩ : ∃ w ∈ S, w ≠ 0 := by
        by_contra hc; push Not at hc; exact h (eq_bot_iff.mpr fun x hx => hc x hx)
      have : z = (z / w) • w := by simp [div_mul_cancel₀ _ hw0]
      rw [this]; exact S.smul_mem _ hw⟩

end SL2CUnitaryGKModule

end
end SymmetryPhysics.Spacetime.Wigner
