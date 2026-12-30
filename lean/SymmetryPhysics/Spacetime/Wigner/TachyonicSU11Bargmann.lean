/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.TachyonicSU11GKCore

/-!
# Canonical Bargmann Models for Unitary Irreducible `(𝔰𝔲(1, 1), U(1))`-Modules

Constructs explicit unitary `(𝔰𝔲(1, 1), U(1))`-module models `bargmannModel F` on `ℓ²`-inner-product
weight spaces for ALL six mutually exclusive Bargmann families (`trivial`, `discretePos n`,
`discreteNeg n`, `principalEven s`, `principalOdd s`, `complementary σ`), proving exact Casimir
eigenvalues `bargmannModel_casimir` and transition amplitudes.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open Complex
open scoped InnerProductSpace Classical
noncomputable section

/-! ### Section 2: Unitary `(𝔤, K)`-Equivalence & Canonical Bargmann Models -/

/-- Unitary isomorphism intertwining two `(𝔰𝔲(1, 1), U(1))`-modules. -/
structure SU11GKUnitaryEquiv {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
    (M₁ : SU11UnitaryGKModule V₁) (M₂ : SU11UnitaryGKModule V₂) where
  toEquiv : V₁ ≃ₗᵢ[ℂ] V₂
  map_H : ∀ v, toEquiv (M₁.H v) = M₂.H (toEquiv v)
  map_Ep : ∀ v, toEquiv (M₁.Ep v) = M₂.Ep (toEquiv v)
  map_Em : ∀ v, toEquiv (M₁.Em v) = M₂.Em (toEquiv v)

/-- Complete exhaustive list of mutually exclusive Bargmann unitary irreducible families of `SU(1, 1)`. -/
inductive BargmannFamily : Type
  | trivial
  | discretePos (n : ℕ) (hn : 1 ≤ n)
  | discreteNeg (n : ℕ) (hn : 1 ≤ n)
  | principalEven (s : ℝ) (hs : 0 ≤ s)
  | principalOdd (s : ℝ) (hs : 0 < s)
  | complementary (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1 / 2)

/-- Exact Casimir eigenvalue `q` of each Bargmann family. -/
def bargmannCasimir : BargmannFamily → ℝ
  | .trivial => 0
  | .discretePos n _ => ((n : ℝ) / 2) * ((n : ℝ) / 2 - 1)
  | .discreteNeg n _ => ((n : ℝ) / 2) * ((n : ℝ) / 2 - 1)
  | .principalEven s _ => -(1 / 4) - s ^ 2
  | .principalOdd s _ => -(1 / 4) - s ^ 2
  | .complementary σ _ _ => σ ^ 2 - 1 / 4

/-- Exact set of doubled `U(1)`-weights `k = 2m ∈ ℤ` occurring in each Bargmann family. -/
def bargmannWeights : BargmannFamily → Set ℤ
  | .trivial => {0}
  | .discretePos n _ => {k : ℤ | ∃ r : ℕ, k = (n : ℤ) + 2 * (r : ℤ)}
  | .discreteNeg n _ => {k : ℤ | ∃ r : ℕ, k = -(n : ℤ) - 2 * (r : ℤ)}
  | .principalEven _ _ => {k : ℤ | Even k}
  | .principalOdd _ _ => {k : ℤ | Odd k}
  | .complementary _ _ _ => {k : ℤ | Even k}

lemma bargmann_pos_transition (F : BargmannFamily) {k : ℤ} (hk : k ∈ bargmannWeights F) :
    0 ≤ ((k : ℝ) / 2) * ((k : ℝ) / 2 + 1) - bargmannCasimir F ∧
    (((k : ℝ) / 2) * ((k : ℝ) / 2 + 1) - bargmannCasimir F > 0 ↔ k + 2 ∈ bargmannWeights F) := by
  cases F with
  | trivial =>
    have hk0 : k = 0 := hk; subst hk0
    simp only [bargmannCasimir, bargmannWeights, Int.cast_zero, zero_div, zero_mul, sub_zero, Set.mem_singleton_iff, zero_add]
    exact ⟨le_rfl, ⟨fun h => absurd h (lt_irrefl 0), fun h => by norm_num at h⟩⟩
  | discretePos n hn =>
    obtain ⟨r, rfl⟩ := hk
    have hval : (((n : ℤ) + 2 * (r : ℤ) : ℤ) : ℝ) / 2 * ((((n : ℤ) + 2 * (r : ℤ) : ℤ) : ℝ) / 2 + 1) -
        ((n : ℝ) / 2) * ((n : ℝ) / 2 - 1) = ((r : ℝ) + 1) * ((n : ℝ) + (r : ℝ)) := by push_cast; ring
    have hpos : 0 < ((r : ℝ) + 1) * ((n : ℝ) + (r : ℝ)) := by
      have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      positivity
    rw [bargmannCasimir, hval]
    exact ⟨hpos.le, ⟨fun _ => ⟨r + 1, by push_cast; ring⟩, fun _ => hpos⟩⟩
  | discreteNeg n hn =>
    obtain ⟨r, rfl⟩ := hk
    have hval : ((-(n : ℤ) - 2 * (r : ℤ) : ℤ) : ℝ) / 2 * (((-(n : ℤ) - 2 * (r : ℤ) : ℤ) : ℝ) / 2 + 1) -
        ((n : ℝ) / 2) * ((n : ℝ) / 2 - 1) = (r : ℝ) * ((n : ℝ) + (r : ℝ) - 1) := by push_cast; ring
    have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [bargmannCasimir, hval]
    refine ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) r], ⟨fun h => ?_, fun ⟨r', hr'⟩ => ?_⟩⟩
    · have hr0 : r ≠ 0 := fun h0 => by subst h0; simp at h
      exact ⟨r - 1, by omega⟩
    · have hr0 : 0 < r := by omega
      have hr'1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
      nlinarith
  | principalEven s hs =>
    have hval : ((k : ℝ) / 2) * ((k : ℝ) / 2 + 1) - (-(1 / 4) - s ^ 2) = ((k : ℝ) / 2 + 1 / 2) ^ 2 + s ^ 2 := by ring
    have hpos : 0 < ((k : ℝ) / 2 + 1 / 2) ^ 2 + s ^ 2 := by
      obtain ⟨t, rfl⟩ := hk
      have hne : ((t + t : ℤ) : ℝ) / 2 + 1 / 2 ≠ 0 := by
        intro h0; have : (2 * t + 1 : ℤ) = 0 := by exact_mod_cast (by push_cast at h0 ⊢; linarith : ((2 * t + 1 : ℤ) : ℝ) = 0)
        omega
      positivity
    rw [bargmannCasimir, hval]; exact ⟨hpos.le, ⟨fun _ => hk.add even_two, fun _ => hpos⟩⟩
  | principalOdd s hs =>
    have hval : ((k : ℝ) / 2) * ((k : ℝ) / 2 + 1) - (-(1 / 4) - s ^ 2) = ((k : ℝ) / 2 + 1 / 2) ^ 2 + s ^ 2 := by ring
    have hpos : 0 < ((k : ℝ) / 2 + 1 / 2) ^ 2 + s ^ 2 := by positivity
    rw [bargmannCasimir, hval]; exact ⟨hpos.le, ⟨fun _ => hk.add_even even_two, fun _ => hpos⟩⟩
  | complementary σ hσ0 hσ1 =>
    have hval : ((k : ℝ) / 2) * ((k : ℝ) / 2 + 1) - (σ ^ 2 - 1 / 4) = ((k : ℝ) / 2 + 1 / 2) ^ 2 - σ ^ 2 := by ring
    obtain ⟨t, ht⟩ := hk
    have habs : (1 / 2 : ℝ) ≤ |(t : ℝ) + 1 / 2| := by
      rcases le_or_gt (0 : ℤ) t with h0 | h0
      · have : (0 : ℝ) ≤ (t : ℝ) := by exact_mod_cast h0
        rw [abs_of_nonneg (by linarith)]; linarith
      · have : (t : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h0
        rw [abs_of_nonpos (by linarith)]; linarith
    have hpos : 0 < ((k : ℝ) / 2 + 1 / 2) ^ 2 - σ ^ 2 := by
      rw [show (k : ℝ) / 2 = (t : ℝ) by rw [ht]; push_cast; ring]
      have hsq : (1 / 4 : ℝ) ≤ ((t : ℝ) + 1 / 2) ^ 2 := by nlinarith [sq_abs ((t : ℝ) + 1 / 2)]
      nlinarith
    rw [bargmannCasimir, hval]; exact ⟨hpos.le, ⟨fun _ => by rw [ht]; exact ⟨t + 1, by ring⟩, fun _ => hpos⟩⟩

lemma bargmann_neg_transition (F : BargmannFamily) {k : ℤ} (hk : k ∈ bargmannWeights F) :
    0 ≤ ((k : ℝ) / 2) * ((k : ℝ) / 2 - 1) - bargmannCasimir F ∧
    (((k : ℝ) / 2) * ((k : ℝ) / 2 - 1) - bargmannCasimir F > 0 ↔ k - 2 ∈ bargmannWeights F) := by
  by_cases hmem : k - 2 ∈ bargmannWeights F
  · have hstep := bargmann_pos_transition F hmem
    have heq : ((k : ℝ) / 2) * ((k : ℝ) / 2 - 1) = (((k - 2 : ℤ) : ℝ) / 2) * ((((k - 2 : ℤ) : ℝ) / 2) + 1) := by push_cast; ring
    rw [heq]; refine ⟨hstep.1, ⟨fun _ => hmem, fun _ => hstep.2.mpr (by simpa using hk)⟩⟩
  · cases F with
    | trivial =>
      have hk0 : k = 0 := hk; subst hk0
      simp only [bargmannCasimir, Int.cast_zero, zero_div, zero_mul, sub_zero]
      exact ⟨le_rfl, ⟨fun h => absurd h (lt_irrefl 0), fun h => absurd h hmem⟩⟩
    | discretePos n hn =>
      obtain ⟨r, rfl⟩ := hk
      have hr0 : r = 0 := by by_contra hr; apply hmem; exact ⟨r - 1, by omega⟩
      subst hr0
      have h0 : ((((n : ℤ) + 2 * (0 : ℕ) : ℤ) : ℝ) / 2) * ((((n : ℤ) + 2 * (0 : ℕ) : ℤ) : ℝ) / 2 - 1) -
          bargmannCasimir (.discretePos n hn) = 0 := by simp [bargmannCasimir]
      rw [h0]; exact ⟨le_rfl, ⟨fun h => absurd h (lt_irrefl 0), fun h => absurd h hmem⟩⟩
    | discreteNeg n hn => obtain ⟨r, rfl⟩ := hk; exfalso; exact hmem ⟨r + 1, by push_cast; ring⟩
    | principalEven _ _ => exfalso; exact hmem (hk.sub even_two)
    | principalOdd _ _ => exfalso; exact hmem (hk.sub_even even_two)
    | complementary _ _ _ => exfalso; exact hmem (hk.sub even_two)

/-- Algebraic weight-space carrier for a Bargmann family `F`, inheriting the `ℓ²(ℤ)` inner product. -/
abbrev BargmannAmbient := lp (fun _ : ℤ => ℂ) 2
def bargmannBasisVec (k : ℤ) : BargmannAmbient := lp.single 2 k (1 : ℂ)

def BargmannCarrier (F : BargmannFamily) : Type :=
  Submodule.span ℂ (Set.range fun k : bargmannWeights F => bargmannBasisVec k.1)

instance (F : BargmannFamily) : NormedAddCommGroup (BargmannCarrier F) :=
  inferInstanceAs (NormedAddCommGroup (Submodule.span ℂ _))
instance (F : BargmannFamily) : InnerProductSpace ℂ (BargmannCarrier F) :=
  inferInstanceAs (InnerProductSpace ℂ (Submodule.span ℂ _))

/-- Orthonormal basis vector of doubled weight `k` in `BargmannCarrier F`. -/
def bargmannBasis (F : BargmannFamily) (k : ℤ) (hk : k ∈ bargmannWeights F) : BargmannCarrier F :=
  ⟨bargmannBasisVec k, Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩⟩

lemma bargmannBasis_inner (F : BargmannFamily) {k₁ k₂ : ℤ}
    (h₁ : k₁ ∈ bargmannWeights F) (h₂ : k₂ ∈ bargmannWeights F) :
    ⟪bargmannBasis F k₁ h₁, bargmannBasis F k₂ h₂⟫_ℂ = if k₁ = k₂ then 1 else 0 := by
  change ⟪lp.single (E := fun _ : ℤ => ℂ) 2 k₁ (1 : ℂ), lp.single 2 k₂ (1 : ℂ)⟫_ℂ = _
  rw [lp.inner_single_left]
  by_cases h : k₁ = k₂
  · subst h; simp [lp.single_apply]
  · simp [h, lp.single_apply]

def bargmannAmpPos (F : BargmannFamily) (k : ℤ) : ℝ :=
  Real.sqrt (((k : ℝ) / 2) * ((k : ℝ) / 2 + 1) - bargmannCasimir F)
def bargmannAmpNeg (F : BargmannFamily) (k : ℤ) : ℝ :=
  Real.sqrt (((k : ℝ) / 2) * ((k : ℝ) / 2 - 1) - bargmannCasimir F)
lemma bargmannAmpPos_eq_neg (F : BargmannFamily) (k : ℤ) :
    bargmannAmpPos F k = bargmannAmpNeg F (k + 2) := by unfold bargmannAmpPos bargmannAmpNeg; congr 2; push_cast; ring

lemma bargmannBasis_congr (F : BargmannFamily) {k₁ k₂ : ℤ} (h : k₁ = k₂)
    (h₁ : k₁ ∈ bargmannWeights F) (h₂ : k₂ ∈ bargmannWeights F) :
    bargmannBasis F k₁ h₁ = bargmannBasis F k₂ h₂ := by subst h; rfl

def bargmannCoord (F : BargmannFamily) (v : BargmannCarrier F) (k : ℤ) : ℂ := (v.1 : ℤ → ℂ) k

@[simp] private lemma bargmannCoord_zero (F : BargmannFamily) (j : ℤ) : bargmannCoord F 0 j = 0 := rfl
@[simp] private lemma bargmannCoord_smul (F : BargmannFamily) (c : ℂ) (v : BargmannCarrier F) (j : ℤ) :
    bargmannCoord F (c • v) j = c * bargmannCoord F v j := rfl
@[simp] private lemma bargmannCoord_basis (F : BargmannFamily) {k : ℤ} (hk : k ∈ bargmannWeights F) (j : ℤ) :
    bargmannCoord F (bargmannBasis F k hk) j = if j = k then 1 else 0 := by
  change (lp.single (E := fun _ : ℤ => ℂ) 2 k (1 : ℂ) : ℤ → ℂ) j = _
  rw [lp.single_apply]; by_cases h : j = k <;> simp [h]

private lemma bargmannCoord_sum {ι : Type*} (F : BargmannFamily) (s : Finset ι) (f : ι → BargmannCarrier F) (j : ℤ) :
    bargmannCoord F (∑ i ∈ s, f i) j = ∑ i ∈ s, bargmannCoord F (f i) j := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact congr_arg (bargmannCoord F (f a) j + ·) ih

lemma bargmann_finite_supp (F : BargmannFamily) (v : BargmannCarrier F) :
    Set.Finite {k : ℤ | bargmannCoord F v k ≠ 0} ∧ ∀ k, bargmannCoord F v k ≠ 0 → k ∈ bargmannWeights F := by
  have hv : v.1 ∈ Submodule.span ℂ (Set.range fun k : bargmannWeights F => bargmannBasisVec k.1) := v.2
  have hmain : ∀ x ∈ Submodule.span ℂ (Set.range fun k : bargmannWeights F => bargmannBasisVec k.1),
      Set.Finite {k : ℤ | (x : ℤ → ℂ) k ≠ 0} ∧ ∀ k, (x : ℤ → ℂ) k ≠ 0 → k ∈ bargmannWeights F := fun x hx =>
    Submodule.span_induction
      (fun _ hmem => by
        rcases hmem with ⟨⟨k₀, hk₀⟩, rfl⟩
        have hsub : {k : ℤ | (bargmannBasisVec k₀ : ℤ → ℂ) k ≠ 0} ⊆ {k₀} := fun k hk => by
          by_contra hne; apply hk; simp [bargmannBasisVec, lp.single_apply, Ne.symm hne]
        exact ⟨(Set.finite_singleton k₀).subset hsub, fun k hk => by rw [Set.mem_singleton_iff.mp (hsub hk)]; exact hk₀⟩)
      ⟨by simp, fun _ h => absurd rfl h⟩
      (fun x y _ _ ⟨hxF, hxW⟩ ⟨hyF, hyW⟩ => by
        have hsub : {k : ℤ | ((x + y : BargmannAmbient) : ℤ → ℂ) k ≠ 0} ⊆
            {k : ℤ | (x : ℤ → ℂ) k ≠ 0} ∪ {k : ℤ | (y : ℤ → ℂ) k ≠ 0} := fun k hk => by
          by_contra h
          have h1 : (x : ℤ → ℂ) k = 0 := by by_contra hne; exact h (Or.inl hne)
          have h2 : (y : ℤ → ℂ) k = 0 := by by_contra hne; exact h (Or.inr hne)
          apply hk; simp [h1, h2]
        exact ⟨(hxF.union hyF).subset hsub, fun k hk => (hsub hk).elim (hxW k) (hyW k)⟩)
      (fun c x _ ⟨hxF, hxW⟩ => by
        have hsub : {k : ℤ | ((c • x : BargmannAmbient) : ℤ → ℂ) k ≠ 0} ⊆ {k : ℤ | (x : ℤ → ℂ) k ≠ 0} := fun k hk => by
          intro h0; apply hk; simp [h0]
        exact ⟨hxF.subset hsub, fun k hk => hxW k (hsub hk)⟩)
      hx
  exact hmain v.1 hv

lemma bargmann_repr (F : BargmannFamily) (v : BargmannCarrier F) (s : Finset ℤ)
    (hs : {k : ℤ | bargmannCoord F v k ≠ 0} ⊆ (s : Set ℤ)) :
    v = ∑ k ∈ s, if hk : k ∈ bargmannWeights F then bargmannCoord F v k • bargmannBasis F k hk else 0 := by
  apply Subtype.ext; apply lp.ext; funext j; change bargmannCoord F v j = bargmannCoord F _ j
  rw [bargmannCoord_sum]
  by_cases hj : bargmannCoord F v j = 0
  · rw [hj]; symm; refine Finset.sum_eq_zero fun k _ => ?_
    split_ifs with hk
    · rw [bargmannCoord_smul, bargmannCoord_basis]; split_ifs with hjk
      · subst hjk; simp [hj]
      · simp
    · simp
  · have hjs : j ∈ s := hs hj; have hjw := (bargmann_finite_supp F v).2 j hj
    rw [Finset.sum_eq_single j (fun k _ hkj => by
      split_ifs with hk
      · rw [bargmannCoord_smul, bargmannCoord_basis, if_neg (Ne.symm hkj), mul_zero]
      · simp) (fun h => absurd hjs h)]
    simp [hjw]

/-- Linear equality helper on `BargmannCarrier F`: check on every basis vector `bargmannBasis F k hk`. -/
lemma bargmann_linear_eq {E : Type*} [AddCommGroup E] [Module ℂ E] (F : BargmannFamily)
    (L₁ L₂ : BargmannCarrier F →ₗ[ℂ] E)
    (h : ∀ (k : ℤ) (hk : k ∈ bargmannWeights F), L₁ (bargmannBasis F k hk) = L₂ (bargmannBasis F k hk))
    (v : BargmannCarrier F) : L₁ v = L₂ v := by
  let s := (bargmann_finite_supp F v).1.toFinset
  have hsv : {k | bargmannCoord F v k ≠ 0} ⊆ (s : Set ℤ) := fun k hk => Finset.mem_coe.mpr ((bargmann_finite_supp F v).1.mem_toFinset.mpr hk)
  rw [bargmann_repr F v s hsv, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with hk
  · rw [map_smul, map_smul, h k hk]
  · simp

/-- Sesquilinear equality helper on `BargmannCarrier F`: check on all basis pairs. -/
lemma bargmann_inner_eq (F : BargmannFamily) (A B : BargmannCarrier F →ₗ[ℂ] BargmannCarrier F) (c : ℂ)
    (h : ∀ (k₁ : ℤ) (h₁ : k₁ ∈ bargmannWeights F) (k₂ : ℤ) (h₂ : k₂ ∈ bargmannWeights F),
      ⟪bargmannBasis F k₁ h₁, A (bargmannBasis F k₂ h₂)⟫_ℂ = c * ⟪B (bargmannBasis F k₁ h₁), bargmannBasis F k₂ h₂⟫_ℂ)
    (u v : BargmannCarrier F) : ⟪u, A v⟫_ℂ = c * ⟪B u, v⟫_ℂ := by
  let s := (bargmann_finite_supp F u).1.toFinset ∪ (bargmann_finite_supp F v).1.toFinset
  have hsu : {k | bargmannCoord F u k ≠ 0} ⊆ (s : Set ℤ) := fun k hk => Finset.mem_coe.mpr (Finset.mem_union_left _ ((bargmann_finite_supp F u).1.mem_toFinset.mpr hk))
  have hsv : {k | bargmannCoord F v k ≠ 0} ⊆ (s : Set ℤ) := fun k hk => Finset.mem_coe.mpr (Finset.mem_union_right _ ((bargmann_finite_supp F v).1.mem_toFinset.mpr hk))
  rw [bargmann_repr F u s hsu, bargmann_repr F v s hsv]
  simp only [map_sum, sum_inner, inner_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
  split_ifs with h₁ h₂
  · simp only [map_smul, inner_smul_left, inner_smul_right, h k₂ h₁ k₁ h₂]; ring
  all_goals simp

/-- Canonical shift operator on `BargmannCarrier F`. -/
def bargmannShiftOp (F : BargmannFamily) (δ : ℤ) (c : ℤ → ℂ) :
    BargmannCarrier F →ₗ[ℂ] BargmannCarrier F :=
  let eval (v : BargmannCarrier F) : BargmannCarrier F :=
    ∑ k ∈ (bargmann_finite_supp F v).1.toFinset,
      if hk : k + δ ∈ bargmannWeights F then (c k * bargmannCoord F v k) • bargmannBasis F (k + δ) hk else 0
  have heval_sum (v : BargmannCarrier F) (s : Finset ℤ) (hs : {k : ℤ | bargmannCoord F v k ≠ 0} ⊆ (s : Set ℤ)) :
      eval v = ∑ k ∈ s, if hk : k + δ ∈ bargmannWeights F then (c k * bargmannCoord F v k) • bargmannBasis F (k + δ) hk else 0 := by
    refine Finset.sum_subset (fun k hk => hs ((bargmann_finite_supp F v).1.mem_toFinset.mp hk)) fun k _ hk => ?_
    have h0 : bargmannCoord F v k = 0 := by simpa using hk
    simp [h0]
  { toFun := eval
    map_add' := fun u v => by
      let s := (bargmann_finite_supp F u).1.toFinset ∪ (bargmann_finite_supp F v).1.toFinset
      have hsu : {k | bargmannCoord F u k ≠ 0} ⊆ (s : Set ℤ) := fun k hk => Finset.mem_coe.mpr (Finset.mem_union_left _ ((bargmann_finite_supp F u).1.mem_toFinset.mpr hk))
      have hsv : {k | bargmannCoord F v k ≠ 0} ⊆ (s : Set ℤ) := fun k hk => Finset.mem_coe.mpr (Finset.mem_union_right _ ((bargmann_finite_supp F v).1.mem_toFinset.mpr hk))
      have hsuv : {k | bargmannCoord F (u + v) k ≠ 0} ⊆ (s : Set ℤ) := fun k hk => by
        by_contra h; apply hk; have h1 : bargmannCoord F u k = 0 := by by_contra hc'; exact h (hsu hc')
        have h2 : bargmannCoord F v k = 0 := by by_contra hc'; exact h (hsv hc')
        change (u.1 : ℤ → ℂ) k + (v.1 : ℤ → ℂ) k = 0; rw [show (u.1 : ℤ → ℂ) k = 0 from h1, show (v.1 : ℤ → ℂ) k = 0 from h2, add_zero]
      rw [heval_sum (u + v) s hsuv, heval_sum u s hsu, heval_sum v s hsv, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hk
      · rw [← add_smul, ← mul_add]; rfl
      · simp
    map_smul' := fun a v => by
      let s := (bargmann_finite_supp F v).1.toFinset
      have hsv : {k | bargmannCoord F v k ≠ 0} ⊆ (s : Set ℤ) := fun k hk => Finset.mem_coe.mpr ((bargmann_finite_supp F v).1.mem_toFinset.mpr hk)
      have hsav : {k | bargmannCoord F (a • v) k ≠ 0} ⊆ (s : Set ℤ) := fun k hk => hsv (fun h0 => hk (by
        change a * (v.1 : ℤ → ℂ) k = 0; rw [show (v.1 : ℤ → ℂ) k = 0 from h0, mul_zero]))
      rw [heval_sum (a • v) s hsav, heval_sum v s hsv, RingHom.id_apply, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs with hk
      · rw [smul_smul]; congr 1; change c k * (a * (v.1 : ℤ → ℂ) k) = a * (c k * (v.1 : ℤ → ℂ) k); ring
      · simp }

lemma bargmannShiftOp_basis (F : BargmannFamily) (δ : ℤ) (c : ℤ → ℂ)
    {k : ℤ} (hk : k ∈ bargmannWeights F) :
    bargmannShiftOp F δ c (bargmannBasis F k hk) =
      if hkd : k + δ ∈ bargmannWeights F then c k • bargmannBasis F (k + δ) hkd else 0 := by
  have hsupp : {j : ℤ | bargmannCoord F (bargmannBasis F k hk) j ≠ 0} = {k} := by
    ext j; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, bargmannCoord_basis]
    by_cases h : j = k <;> simp [h]
  change ∑ j ∈ (bargmann_finite_supp F (bargmannBasis F k hk)).1.toFinset, _ = _
  have hfin : (bargmann_finite_supp F (bargmannBasis F k hk)).1.toFinset = {k} := by
    ext j; rw [Set.Finite.mem_toFinset, hsupp, Finset.mem_singleton]; rfl
  rw [hfin, Finset.sum_singleton, bargmannCoord_basis, if_pos rfl, mul_one]

private lemma bargmann_H_coord_eq (F : BargmannFamily) (v : BargmannCarrier F) (j : ℤ) :
    bargmannCoord F (bargmannShiftOp F 0 (fun l => (((l : ℝ) / 2 : ℝ) : ℂ)) v) j =
      (((j : ℝ) / 2 : ℝ) : ℂ) * bargmannCoord F v j := by
  let L₁ : BargmannCarrier F →ₗ[ℂ] ℂ :=
    { toFun := fun w => bargmannCoord F (bargmannShiftOp F 0 (fun l => (((l : ℝ) / 2 : ℝ) : ℂ)) w) j
      map_add' := fun _ _ => by rw [map_add]; rfl
      map_smul' := fun _ _ => by rw [map_smul]; rfl }
  let L₂ : BargmannCarrier F →ₗ[ℂ] ℂ :=
    { toFun := fun w => (((j : ℝ) / 2 : ℝ) : ℂ) * bargmannCoord F w j
      map_add' := fun u w => by change _ * (bargmannCoord F u j + bargmannCoord F w j) = _; ring
      map_smul' := fun a w => by simp [bargmannCoord_smul]; ring }
  exact bargmann_linear_eq F L₁ L₂ (fun k hk => by
    change bargmannCoord F (bargmannShiftOp F 0 (fun l => (((l : ℝ) / 2 : ℝ) : ℂ)) (bargmannBasis F k hk)) j = _
    rw [bargmannShiftOp_basis, dif_pos (by simpa using hk), bargmannCoord_smul, bargmannCoord_basis, add_zero]
    by_cases hkj : j = k
    · subst hkj; simp [L₂]
    · simp [L₂, hkj]) v

/-- Canonical unitary `(𝔰𝔲(1, 1), U(1))`-module model `bargmannModel F` for EVERY Bargmann family. -/
def bargmannModel (F : BargmannFamily) : SU11UnitaryGKModule (BargmannCarrier F) where
  H := bargmannShiftOp F 0 (fun k => (((k : ℝ) / 2 : ℝ) : ℂ))
  Ep := bargmannShiftOp F 2 (fun k => (bargmannAmpPos F k : ℂ))
  Em := bargmannShiftOp F (-2) (fun k => -(bargmannAmpNeg F k : ℂ))
  H_herm := fun u v => by
    simpa using bargmann_inner_eq F (bargmannShiftOp F 0 (fun k => (((k : ℝ) / 2 : ℝ) : ℂ)))
      (bargmannShiftOp F 0 (fun k => (((k : ℝ) / 2 : ℝ) : ℂ))) 1 (fun k₁ h₁ k₂ h₂ => by
        rw [bargmannShiftOp_basis, bargmannShiftOp_basis, dif_pos (by simpa using h₂), dif_pos (by simpa using h₁),
          bargmannBasis_congr F (add_zero k₂) _ h₂, bargmannBasis_congr F (add_zero k₁) _ h₁,
          inner_smul_right, inner_smul_left, bargmannBasis_inner, one_mul, Complex.conj_ofReal]
        by_cases h : k₁ = k₂
        · subst h; simp
        · simp [h]) u v
  Ep_adj := fun u v => by
    simpa using bargmann_inner_eq F (bargmannShiftOp F 2 (fun k => (bargmannAmpPos F k : ℂ)))
      (bargmannShiftOp F (-2) (fun k => -(bargmannAmpNeg F k : ℂ))) (-1) (fun k₁ h₁ k₂ h₂ => by
        rw [bargmannShiftOp_basis, bargmannShiftOp_basis]
        by_cases h2p : k₂ + 2 ∈ bargmannWeights F <;> by_cases h1m : k₁ + (-2) ∈ bargmannWeights F
        · rw [dif_pos h2p, dif_pos h1m, inner_smul_right, inner_smul_left, bargmannBasis_inner, bargmannBasis_inner]
          by_cases h : k₁ = k₂ + 2
          · subst h; have h' : k₂ + 2 + -2 = k₂ := by ring
            simp [h', bargmannAmpPos_eq_neg]
          · have h' : k₁ + -2 ≠ k₂ := fun heq => h (by omega)
            simp [h, h']
        · rw [dif_pos h2p, dif_neg h1m, inner_smul_right, bargmannBasis_inner]
          have h : k₁ ≠ k₂ + 2 := fun heq => h1m (by subst heq; simpa using h₂)
          simp [h]
        · rw [dif_neg h2p, dif_pos h1m, inner_smul_left, bargmannBasis_inner]
          have h' : k₁ + -2 ≠ k₂ := fun heq => h2p (by rw [← heq]; simpa using h₁)
          simp [h']
        · rw [dif_neg h2p, dif_neg h1m]; simp) u v
  comm_H_Ep := bargmann_linear_eq F
    ((bargmannShiftOp F 0 (fun k => (((k : ℝ) / 2 : ℝ) : ℂ))).comp (bargmannShiftOp F 2 (fun k => (bargmannAmpPos F k : ℂ))) -
      (bargmannShiftOp F 2 (fun k => (bargmannAmpPos F k : ℂ))).comp (bargmannShiftOp F 0 (fun k => (((k : ℝ) / 2 : ℝ) : ℂ))))
    (bargmannShiftOp F 2 (fun k => (bargmannAmpPos F k : ℂ))) fun k hk => by
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, bargmannShiftOp_basis, add_zero, hk, ↓reduceDIte, map_smul]
      by_cases hkp : k + 2 ∈ bargmannWeights F
      · rw [dif_pos hkp, map_smul, bargmannShiftOp_basis, dif_pos (by simpa using hkp),
          bargmannBasis_congr F (add_zero (k + 2)) _ hkp, smul_smul, smul_smul, ← sub_smul]
        congr 1; push_cast; ring
      · rw [dif_neg hkp, map_zero, smul_zero, sub_zero]
  comm_H_Em := bargmann_linear_eq F
    ((bargmannShiftOp F 0 (fun k => (((k : ℝ) / 2 : ℝ) : ℂ))).comp (bargmannShiftOp F (-2) (fun k => -(bargmannAmpNeg F k : ℂ))) -
      (bargmannShiftOp F (-2) (fun k => -(bargmannAmpNeg F k : ℂ))).comp (bargmannShiftOp F 0 (fun k => (((k : ℝ) / 2 : ℝ) : ℂ))))
    (-(bargmannShiftOp F (-2) (fun k => -(bargmannAmpNeg F k : ℂ)))) fun k hk => by
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, bargmannShiftOp_basis, add_zero, hk, ↓reduceDIte, map_smul]
      by_cases hkm : k + (-2) ∈ bargmannWeights F
      · rw [dif_pos hkm, map_smul, bargmannShiftOp_basis, dif_pos (by simpa using hkm),
          bargmannBasis_congr F (add_zero (k + -2)) _ hkm, smul_smul, smul_smul, ← sub_smul, ← neg_smul]
        congr 1; push_cast; ring
      · rw [dif_neg hkm, map_zero, smul_zero, sub_zero, neg_zero]
  comm_Ep_Em := bargmann_linear_eq F
    ((bargmannShiftOp F 2 (fun k => (bargmannAmpPos F k : ℂ))).comp (bargmannShiftOp F (-2) (fun k => -(bargmannAmpNeg F k : ℂ))) -
      (bargmannShiftOp F (-2) (fun k => -(bargmannAmpNeg F k : ℂ))).comp (bargmannShiftOp F 2 (fun k => (bargmannAmpPos F k : ℂ))))
    ((2 : ℂ) • bargmannShiftOp F 0 (fun k => (((k : ℝ) / 2 : ℝ) : ℂ))) fun k hk => by
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply, bargmannShiftOp_basis, add_zero, hk, ↓reduceDIte]
      have hpos := bargmann_pos_transition F hk; have hneg := bargmann_neg_transition F hk
      have h1 : bargmannShiftOp F 2 (fun j => (bargmannAmpPos F j : ℂ))
          (if hkm : k + -2 ∈ bargmannWeights F then (-(bargmannAmpNeg F k : ℂ)) • bargmannBasis F (k + -2) hkm else 0) =
          (-(((k : ℝ) / 2) * ((k : ℝ) / 2 - 1) - bargmannCasimir F : ℝ) : ℂ) • bargmannBasis F k hk := by
        by_cases hkm : k + -2 ∈ bargmannWeights F
        · have hkmp : k + -2 + 2 = k := by ring
          rw [dif_pos hkm, map_smul, bargmannShiftOp_basis, dif_pos (by rwa [hkmp]), smul_smul,
            show bargmannAmpPos F (k + -2) = bargmannAmpNeg F k by rw [bargmannAmpPos_eq_neg, hkmp],
            bargmannBasis_congr F hkmp _ hk, neg_mul, ← Complex.ofReal_mul, bargmannAmpNeg, Real.mul_self_sqrt hneg.1]
        · rw [dif_neg hkm, map_zero]
          rw [show ((k : ℝ) / 2) * ((k : ℝ) / 2 - 1) - bargmannCasimir F = 0 from
            le_antisymm (not_lt.mp fun hp => hkm (by simpa [sub_eq_add_neg] using hneg.2.mp hp)) hneg.1]; simp
      have h2 : bargmannShiftOp F (-2) (fun j => -(bargmannAmpNeg F j : ℂ))
          (if hkp : k + 2 ∈ bargmannWeights F then (bargmannAmpPos F k : ℂ) • bargmannBasis F (k + 2) hkp else 0) =
          (-(((k : ℝ) / 2) * ((k : ℝ) / 2 + 1) - bargmannCasimir F : ℝ) : ℂ) • bargmannBasis F k hk := by
        by_cases hkp : k + 2 ∈ bargmannWeights F
        · have hkpm : k + 2 + -2 = k := by ring
          rw [dif_pos hkp, map_smul, bargmannShiftOp_basis, dif_pos (by rwa [hkpm]), smul_smul,
            show bargmannAmpNeg F (k + 2) = bargmannAmpPos F k from (bargmannAmpPos_eq_neg F k).symm,
            bargmannBasis_congr F hkpm _ hk, mul_neg, ← Complex.ofReal_mul, bargmannAmpPos, Real.mul_self_sqrt hpos.1]
        · rw [dif_neg hkp, map_zero]
          rw [show ((k : ℝ) / 2) * ((k : ℝ) / 2 + 1) - bargmannCasimir F = 0 from
            le_antisymm (not_lt.mp fun hp => hkp (hpos.2.mp hp)) hpos.1]; simp
      rw [h1, h2, smul_smul, ← sub_smul]; congr 1; push_cast; ring
  weight_span := eq_top_iff.mpr fun v _ => by
    let s := (bargmann_finite_supp F v).1.toFinset
    have hsv : {k | bargmannCoord F v k ≠ 0} ⊆ (s : Set ℤ) := fun k hk => Finset.mem_coe.mpr ((bargmann_finite_supp F v).1.mem_toFinset.mpr hk)
    rw [bargmann_repr F v s hsv]; refine Submodule.sum_mem _ fun k _ => ?_
    split_ifs with hk
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, ?_⟩); simp [bargmannShiftOp_basis, hk]
    · exact Submodule.zero_mem _
  weight_finDim := fun k => by
    have hzero (v : BargmannCarrier F)
        (hv : v ∈ LinearMap.ker (bargmannShiftOp F 0 (fun j => (((j : ℝ) / 2 : ℝ) : ℂ)) - ((((k : ℝ) / 2 : ℝ) : ℂ) • LinearMap.id)))
        (j : ℤ) (hj : j ≠ k) : bargmannCoord F v j = 0 := by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero] at hv
      by_contra hnz; have h1 := congr_arg (fun w => bargmannCoord F w j) hv; rw [bargmann_H_coord_eq] at h1
      have hjk : (((j : ℝ) / 2 : ℝ) : ℂ) = (((k : ℝ) / 2 : ℝ) : ℂ) := mul_right_cancel₀ hnz h1
      exact hj (by exact_mod_cast (by linarith [Complex.ofReal_injective hjk] : (j : ℝ) = (k : ℝ)))
    by_cases hk : k ∈ bargmannWeights F
    · have hle : LinearMap.ker (bargmannShiftOp F 0 (fun j => (((j : ℝ) / 2 : ℝ) : ℂ)) - ((((k : ℝ) / 2 : ℝ) : ℂ) • LinearMap.id)) ≤
          Submodule.span ℂ ({bargmannBasis F k hk} : Set (BargmannCarrier F)) := fun v hv => by
        have hrep := bargmann_repr F v {k} (fun j hj => by by_contra hjk; exact hj (hzero v hv j (by simpa using hjk)))
        rw [Finset.sum_singleton, dif_pos hk] at hrep; rw [hrep]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
      exact Submodule.finiteDimensional_of_le hle
    · have hbot : LinearMap.ker (bargmannShiftOp F 0 (fun j => (((j : ℝ) / 2 : ℝ) : ℂ)) - ((((k : ℝ) / 2 : ℝ) : ℂ) • LinearMap.id)) = ⊥ :=
        eq_bot_iff.mpr fun v hv => Subtype.ext <| lp.ext <| funext fun j => by
          by_cases hjk : j = k
          · subst hjk; by_contra hnz; exact hk ((bargmann_finite_supp F v).2 j hnz)
          · exact hzero v hv j hjk
      rw [hbot]; infer_instance

/-- Exact Casimir eigenvalue of `bargmannModel F` is `bargmannCasimir F`. -/
theorem bargmannModel_casimir (F : BargmannFamily) (v : BargmannCarrier F) :
    (bargmannModel F).casimir v = (bargmannCasimir F : ℂ) • v :=
  bargmann_linear_eq F (bargmannModel F).casimir ((bargmannCasimir F : ℂ) • LinearMap.id) (fun k hk => by
    simp only [LinearMap.smul_apply, LinearMap.id_apply, (bargmannModel F).casimir_eq_pos]
    have hH : (bargmannModel F).H (bargmannBasis F k hk) = (((k : ℝ) / 2 : ℝ) : ℂ) • bargmannBasis F k hk := by
      simp [bargmannModel, bargmannShiftOp_basis, hk]
    have hpos := bargmann_pos_transition F hk
    have hEmEp : (bargmannModel F).Em ((bargmannModel F).Ep (bargmannBasis F k hk)) =
        ((bargmannCasimir F - ((k : ℝ) / 2) * ((k : ℝ) / 2 + 1) : ℝ) : ℂ) • bargmannBasis F k hk := by
      change bargmannShiftOp F (-2) _ (bargmannShiftOp F 2 _ (bargmannBasis F k hk)) = _
      rw [bargmannShiftOp_basis]
      by_cases hkp : k + 2 ∈ bargmannWeights F
      · have hkpm : k + 2 + -2 = k := by ring
        rw [dif_pos hkp, map_smul, bargmannShiftOp_basis, dif_pos (by rwa [hkpm]), smul_smul,
          show bargmannAmpNeg F (k + 2) = bargmannAmpPos F k from (bargmannAmpPos_eq_neg F k).symm,
          show bargmannBasis F (k + 2 + -2) (by rwa [hkpm]) = bargmannBasis F k hk from Subtype.ext (by simp [bargmannBasis, hkpm]),
          mul_neg, ← Complex.ofReal_mul, bargmannAmpPos, Real.mul_self_sqrt hpos.1]
        congr 1; push_cast; ring
      · rw [dif_neg hkp, map_zero]
        have heq0 : ((k : ℝ) / 2) * ((k : ℝ) / 2 + 1) - bargmannCasimir F = 0 :=
          le_antisymm (not_lt.mp fun hp => hkp (hpos.2.mp hp)) hpos.1
        rw [show bargmannCasimir F - ((k : ℝ) / 2) * ((k : ℝ) / 2 + 1) = 0 by linarith]; simp
    rw [hH, map_smul, hH, hEmEp, smul_smul, ← add_smul, ← add_smul]; congr 1; push_cast; ring) v

end
end SymmetryPhysics.Spacetime.Wigner
