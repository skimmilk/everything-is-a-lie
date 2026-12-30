/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterIBP

/-!
# Smooth-Polynomial Observables, Support Localization, and Decoupled Factorization

Provides the support-localized function class for the rooted Brydges–Battle–Federbush (BBF)
tree-graph expansion on `Ω₀ = unionUnitSquares M Λ₀`:

1. **`iterCoordDeriv` and `IsSmoothPoly`:** `C^∞` functions on `ι → ℝ` whose iterated coordinate
   derivatives of every order have polynomial growth (`HasPolyBound`), closed under constants,
   evaluations, sums, products, powers, `coordDeriv`, and exponentials of upper-bounded
   `IsSmoothPoly` functions (in particular `exp (-lam * sqActionHD M m Λ Δ φ)`).
2. **`DependsOnlyOn`:** square-level support localization, vanishing of `coordDeriv` outside the
   support, and support preservation under `coordDeriv`.
3. **`gaussianMeasureOfCov_decoupled_mul`:** exact expectation factorization on the fixed ambient
   space `↥Ω₀ → ℝ` when a PSD covariance decouples `U` from `Uᶜ`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Iterated Coordinate Derivatives and `IsSmoothPoly` -/

/-- Iterated coordinate partial derivative along a list of coordinates (applied left-to-right). -/
def iterCoordDeriv {ι : Type*} [DecidableEq ι] : List ι → ((ι → ℝ) → ℝ) → ((ι → ℝ) → ℝ)
  | [], F => F
  | x :: xs, F => iterCoordDeriv xs (coordDeriv x F)

/-- `C^∞` functions on `ι → ℝ` whose iterated coordinate derivatives of every order have
polynomial growth (`HasPolyBound`). -/
def IsSmoothPoly {ι : Type*} [Fintype ι] [DecidableEq ι] (F : (ι → ℝ) → ℝ) : Prop :=
  ∀ xs : List ι, ContDiff ℝ (⊤ : ℕ∞) (iterCoordDeriv xs F) ∧ HasPolyBound (iterCoordDeriv xs F)

theorem IsSmoothPoly.contDiff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : IsSmoothPoly F) (n : ℕ∞) : ContDiff ℝ n F :=
  (hF []).1.of_le (WithTop.coe_le_coe.mpr le_top)

theorem IsSmoothPoly.hasPolyBound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : IsSmoothPoly F) : HasPolyBound F :=
  (hF []).2

theorem IsSmoothPoly.deriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : IsSmoothPoly F) (i : ι) : IsSmoothPoly (coordDeriv i F) :=
  fun xs => hF (i :: xs)

theorem isSmoothPoly_of_derivs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hC : ContDiff ℝ (⊤ : ℕ∞) F) (hB : HasPolyBound F)
    (hD : ∀ i : ι, IsSmoothPoly (coordDeriv i F)) : IsSmoothPoly F
  | [] => ⟨hC, hB⟩
  | x :: xs => hD x xs

theorem isSmoothPoly_const {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℝ) :
    IsSmoothPoly (fun _ : ι → ℝ => c) := by
  intro xs; induction xs generalizing c with
  | nil => exact ⟨contDiff_const, hasPolyBound_const c⟩
  | cons x xs ih =>
    change ContDiff ℝ (⊤ : ℕ∞) (iterCoordDeriv xs (coordDeriv x fun _ => c)) ∧
      HasPolyBound (iterCoordDeriv xs (coordDeriv x fun _ => c))
    rw [show coordDeriv x (fun _ : ι → ℝ => c) = fun _ => 0 from funext fun φ => coordDeriv_const x c φ]
    exact ih 0

theorem isSmoothPoly_eval {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    IsSmoothPoly (fun φ : ι → ℝ => φ i) := by
  refine isSmoothPoly_of_derivs (contDiff_apply ℝ ℝ i) (hasPolyBound_eval i) fun j => ?_
  rw [show coordDeriv j (fun φ : ι → ℝ => φ i) = fun _ => if i = j then 1 else 0 from
    funext fun φ => coordDeriv_eval j i φ]
  exact isSmoothPoly_const _

theorem IsSmoothPoly.add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F G : (ι → ℝ) → ℝ} (hF : IsSmoothPoly F) (hG : IsSmoothPoly G) :
    IsSmoothPoly (fun φ => F φ + G φ) := by
  intro xs; induction xs generalizing F G with
  | nil => exact ⟨(hF []).1.add (hG []).1, (hF []).2.add (hG []).2⟩
  | cons x xs ih =>
    change ContDiff ℝ (⊤ : ℕ∞) (iterCoordDeriv xs (coordDeriv x fun φ => F φ + G φ)) ∧
      HasPolyBound (iterCoordDeriv xs (coordDeriv x fun φ => F φ + G φ))
    rw [show coordDeriv x (fun φ => F φ + G φ) = fun φ => coordDeriv x F φ + coordDeriv x G φ from
      funext fun φ => coordDeriv_add ((hF []).1.differentiable (by decide) φ)
        ((hG []).1.differentiable (by decide) φ) x]
    exact ih (hF.deriv x) (hG.deriv x)

theorem IsSmoothPoly.const_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : IsSmoothPoly F) (c : ℝ) :
    IsSmoothPoly (fun φ => c * F φ) := by
  intro xs; induction xs generalizing F with
  | nil => exact ⟨contDiff_const.mul (hF []).1, (hF []).2.const_mul c⟩
  | cons x xs ih =>
    change ContDiff ℝ (⊤ : ℕ∞) (iterCoordDeriv xs (coordDeriv x fun φ => c * F φ)) ∧
      HasPolyBound (iterCoordDeriv xs (coordDeriv x fun φ => c * F φ))
    rw [show coordDeriv x (fun φ => c * F φ) = fun φ => c * coordDeriv x F φ from
      funext fun φ => coordDeriv_const_mul ((hF []).1.differentiable (by decide) φ) c x]
    exact ih (hF.deriv x)

private lemma isSmoothPoly_mul_aux {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ (n : ℕ) (xs : List ι), xs.length = n →
      ∀ {F G : (ι → ℝ) → ℝ}, IsSmoothPoly F → IsSmoothPoly G →
        ContDiff ℝ (⊤ : ℕ∞) (iterCoordDeriv xs fun φ => F φ * G φ) ∧
        HasPolyBound (iterCoordDeriv xs fun φ => F φ * G φ)
  | 0, xs, hlen, F, G, hF, hG => by
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil; exact ⟨(hF []).1.mul (hG []).1, (hF []).2.mul (hG []).2⟩
  | n + 1, [], hlen, _, _, _, _ => by simp at hlen
  | n + 1, x :: xs, hlen, F, G, hF, hG => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    change ContDiff ℝ (⊤ : ℕ∞) (iterCoordDeriv xs (coordDeriv x fun φ => F φ * G φ)) ∧
      HasPolyBound (iterCoordDeriv xs (coordDeriv x fun φ => F φ * G φ))
    rw [show coordDeriv x (fun φ => F φ * G φ) = fun φ => coordDeriv x F φ * G φ + F φ * coordDeriv x G φ from
      funext fun φ => coordDeriv_mul ((hF []).1.differentiable (by decide) φ)
        ((hG []).1.differentiable (by decide) φ) x]
    have hadd : ∀ (k : ℕ) (ys : List ι), ys.length = k →
        ∀ {A B : (ι → ℝ) → ℝ},
          (∀ zs : List ι, zs.length ≤ k → ContDiff ℝ (⊤ : ℕ∞) (iterCoordDeriv zs A) ∧ HasPolyBound (iterCoordDeriv zs A)) →
          (∀ zs : List ι, zs.length ≤ k → ContDiff ℝ (⊤ : ℕ∞) (iterCoordDeriv zs B) ∧ HasPolyBound (iterCoordDeriv zs B)) →
          ContDiff ℝ (⊤ : ℕ∞) (iterCoordDeriv ys fun φ => A φ + B φ) ∧
          HasPolyBound (iterCoordDeriv ys fun φ => A φ + B φ) := by
      intro k; induction k with
      | zero =>
        intro ys hly A B hA hB
        have hnil : ys = [] := List.eq_nil_of_length_eq_zero hly
        subst hnil; exact ⟨(hA [] le_rfl).1.add (hB [] le_rfl).1, (hA [] le_rfl).2.add (hB [] le_rfl).2⟩
      | succ k ihk =>
        intro ys hly A B hA hB
        cases ys with
        | nil => simp at hly
        | cons y ys' =>
          simp only [List.length_cons, Nat.succ.injEq] at hly
          change ContDiff ℝ (⊤ : ℕ∞) (iterCoordDeriv ys' (coordDeriv y fun φ => A φ + B φ)) ∧
            HasPolyBound (iterCoordDeriv ys' (coordDeriv y fun φ => A φ + B φ))
          rw [show coordDeriv y (fun φ => A φ + B φ) = fun φ => coordDeriv y A φ + coordDeriv y B φ from
            funext fun φ => coordDeriv_add ((hA [] (Nat.zero_le _)).1.differentiable (by decide) φ)
              ((hB [] (Nat.zero_le _)).1.differentiable (by decide) φ) y]
          exact ihk ys' hly (fun zs hzs => hA (y :: zs) (by simpa using Nat.succ_le_succ hzs))
            (fun zs hzs => hB (y :: zs) (by simpa using Nat.succ_le_succ hzs))
    exact hadd n xs hlen
      (fun zs hzs => isSmoothPoly_mul_aux zs.length zs rfl (hF.deriv x) hG)
      (fun zs hzs => isSmoothPoly_mul_aux zs.length zs rfl hF (hG.deriv x))

theorem IsSmoothPoly.mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F G : (ι → ℝ) → ℝ} (hF : IsSmoothPoly F) (hG : IsSmoothPoly G) :
    IsSmoothPoly (fun φ => F φ * G φ) :=
  fun xs => isSmoothPoly_mul_aux xs.length xs rfl hF hG

theorem IsSmoothPoly.pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : IsSmoothPoly F) (n : ℕ) : IsSmoothPoly (fun φ => F φ ^ n) := by
  induction n with
  | zero => simpa using isSmoothPoly_const (1 : ℝ)
  | succ n ih => simpa only [pow_succ] using ih.mul hF

theorem IsSmoothPoly.finsetSum {ι α : Type*} [Fintype ι] [DecidableEq ι] (s : Finset α)
    {F : α → (ι → ℝ) → ℝ} (hF : ∀ a ∈ s, IsSmoothPoly (F a)) :
    IsSmoothPoly (fun φ => ∑ a ∈ s, F a φ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSmoothPoly_const (0 : ℝ)
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))

theorem IsSmoothPoly.finsetProd {ι α : Type*} [Fintype ι] [DecidableEq ι] (s : Finset α)
    {F : α → (ι → ℝ) → ℝ} (hF : ∀ a ∈ s, IsSmoothPoly (F a)) :
    IsSmoothPoly (fun φ => ∏ a ∈ s, F a φ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSmoothPoly_const (1 : ℝ)
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).mul (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))

/-- Exponential of an upper-bounded `IsSmoothPoly` function is `IsSmoothPoly`. -/
theorem IsSmoothPoly.exp_of_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : (ι → ℝ) → ℝ} (hg : IsSmoothPoly g) {B : ℝ} (hB : ∀ φ : ι → ℝ, g φ ≤ B) :
    IsSmoothPoly (fun φ => Real.exp (g φ)) := by
  have hmain : ∀ (n : ℕ) (xs : List ι), xs.length = n → ∀ (P : (ι → ℝ) → ℝ), IsSmoothPoly P →
      ContDiff ℝ (⊤ : ℕ∞) (iterCoordDeriv xs fun φ => P φ * Real.exp (g φ)) ∧
      HasPolyBound (iterCoordDeriv xs fun φ => P φ * Real.exp (g φ)) := by
    intro n; induction n with
    | zero =>
      intro xs hlen P hP
      have hnil : xs = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      refine ⟨(hP []).1.mul (Real.contDiff_exp.comp (hg []).1), (hP []).2.mul ?_⟩
      refine hasPolyBound_of_bounded (Real.exp_pos B).le fun φ => ?_
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (hB φ)
    | succ n ih =>
      intro xs hlen P hP
      cases xs with
      | nil => simp at hlen
      | cons x ys =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        change ContDiff ℝ (⊤ : ℕ∞) (iterCoordDeriv ys (coordDeriv x fun φ => P φ * Real.exp (g φ))) ∧
          HasPolyBound (iterCoordDeriv ys (coordDeriv x fun φ => P φ * Real.exp (g φ)))
        have hd : coordDeriv x (fun φ => P φ * Real.exp (g φ)) =
            fun φ => (coordDeriv x P φ + P φ * coordDeriv x g φ) * Real.exp (g φ) := funext fun φ => by
          have hPdiff : DifferentiableAt ℝ P φ := (hP []).1.differentiable (by decide) φ
          have hgdiff : DifferentiableAt ℝ g φ := (hg []).1.differentiable (by decide) φ
          have hexpdiff : DifferentiableAt ℝ (fun ψ => Real.exp (g ψ)) φ :=
            (Real.contDiff_exp.comp (hg []).1).differentiable (by decide) φ
          rw [coordDeriv_mul hPdiff hexpdiff x, coordDeriv_exp hgdiff x]; ring
        rw [hd]
        exact ih ys hlen _ ((hP.deriv x).add (hP.mul (hg.deriv x)))
  intro xs
  have h := hmain xs.length xs rfl (fun _ => 1) (isSmoothPoly_const 1)
  simpa only [one_mul] using h

theorem isSmoothPoly_sqActionHD (M : ℕ) (m : ℝ) (Λ : Finset (ℤ × ℤ)) (Δ : ℤ × ℤ) :
    IsSmoothPoly (sqActionHD M m Λ Δ) := by
  unfold sqActionHD
  refine (IsSmoothPoly.finsetSum Finset.univ fun x _ => ?_).const_mul _
  by_cases h : sqOf M x.1 = Δ
  · simp only [h, ↓reduceIte]
    have hexp : (fun φ : ↥(unionUnitSquares M Λ) → ℝ =>
        wickPoly 4 (freeLatticeGreen (M : ℝ)⁻¹ m 0) (φ x)) =
      fun φ => φ x ^ 4 + (-6 * freeLatticeGreen (M : ℝ)⁻¹ m 0) * φ x ^ 2 +
        3 * (freeLatticeGreen (M : ℝ)⁻¹ m 0) ^ 2 := funext fun φ => by rw [wickPoly_four]; ring
    rw [hexp]
    exact (((isSmoothPoly_eval x).pow 4).add (((isSmoothPoly_eval x).pow 2).const_mul _)).add
      (isSmoothPoly_const _)
  · simp only [h, ↓reduceIte]; exact isSmoothPoly_const 0

theorem neg_sqActionHD_le (M : ℕ) (m : ℝ) (Λ : Finset (ℤ × ℤ)) (Δ : ℤ × ℤ)
    (φ : ↥(unionUnitSquares M Λ) → ℝ) :
    -sqActionHD M m Λ Δ φ ≤
      ((M : ℝ)⁻¹) ^ 2 * (Fintype.card ↥(unionUnitSquares M Λ) : ℝ) *
        (6 * (freeLatticeGreen (M : ℝ)⁻¹ m 0) ^ 2) := by
  unfold sqActionHD
  set c := freeLatticeGreen (M : ℝ)⁻¹ m 0
  have hterm : ∀ x : ↥(unionUnitSquares M Λ),
      -(if sqOf M x.1 = Δ then wickPoly 4 c (φ x) else 0) ≤ 6 * c ^ 2 := fun x => by
    by_cases h : sqOf M x.1 = Δ
    · simp only [h, ↓reduceIte, wickPoly_four]; nlinarith [sq_nonneg (φ x ^ 2 - 3 * c)]
    · simp only [h, ↓reduceIte, neg_zero]; positivity
  have hsum : -(∑ x : ↥(unionUnitSquares M Λ), if sqOf M x.1 = Δ then wickPoly 4 c (φ x) else 0) ≤
      (Fintype.card ↥(unionUnitSquares M Λ) : ℝ) * (6 * c ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    calc ∑ x : ↥(unionUnitSquares M Λ), -(if sqOf M x.1 = Δ then wickPoly 4 c (φ x) else 0)
        ≤ ∑ _x : ↥(unionUnitSquares M Λ), (6 * c ^ 2) := Finset.sum_le_sum fun x _ => hterm x
      _ = (Fintype.card ↥(unionUnitSquares M Λ) : ℝ) * (6 * c ^ 2) := by simp
  calc -(((M : ℝ)⁻¹) ^ 2 * ∑ x : ↥(unionUnitSquares M Λ), if sqOf M x.1 = Δ then wickPoly 4 c (φ x) else 0)
      = ((M : ℝ)⁻¹) ^ 2 * -(∑ x : ↥(unionUnitSquares M Λ), if sqOf M x.1 = Δ then wickPoly 4 c (φ x) else 0) := by ring
    _ ≤ ((M : ℝ)⁻¹) ^ 2 * ((Fintype.card ↥(unionUnitSquares M Λ) : ℝ) * (6 * c ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = ((M : ℝ)⁻¹) ^ 2 * (Fintype.card ↥(unionUnitSquares M Λ) : ℝ) * (6 * c ^ 2) := by ring

theorem isSmoothPoly_exp_neg_sqActionHD (M : ℕ) (m : ℝ) (Λ : Finset (ℤ × ℤ))
    {lam : ℝ} (hlam : 0 ≤ lam) (Δ : ℤ × ℤ) :
    IsSmoothPoly (fun φ => Real.exp (-lam * sqActionHD M m Λ Δ φ)) := by
  have hg : IsSmoothPoly (fun φ => -lam * sqActionHD M m Λ Δ φ) :=
    (isSmoothPoly_sqActionHD M m Λ Δ).const_mul (-lam)
  refine hg.exp_of_le (B := lam * (((M : ℝ)⁻¹) ^ 2 * (Fintype.card ↥(unionUnitSquares M Λ) : ℝ) *
      (6 * (freeLatticeGreen (M : ℝ)⁻¹ m 0) ^ 2))) fun φ => ?_
  calc -lam * sqActionHD M m Λ Δ φ = lam * (-sqActionHD M m Λ Δ φ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (neg_sqActionHD_le M m Λ Δ φ) hlam

/-! ### 2. Support Localization (`DependsOnlyOn`) and Decoupled Factorization -/

/-- `DependsOnlyOn M Λ U F` means `F φ` depends only on coordinates `φ x` with `sqOf M x ∈ U`. -/
def DependsOnlyOn (M : ℕ) (Λ : Finset (ℤ × ℤ)) (U : Finset (ℤ × ℤ))
    (F : (↥(unionUnitSquares M Λ) → ℝ) → ℝ) : Prop :=
  ∀ φ ψ : ↥(unionUnitSquares M Λ) → ℝ, (∀ x, sqOf M x.1 ∈ U → φ x = ψ x) → F φ = F ψ

theorem dependsOnlyOn_const (M : ℕ) (Λ U : Finset (ℤ × ℤ)) (c : ℝ) :
    DependsOnlyOn M Λ U (fun _ => c) := fun _ _ _ => rfl

theorem dependsOnlyOn_mono {M : ℕ} {Λ U₁ U₂ : Finset (ℤ × ℤ)} (h : U₁ ⊆ U₂)
    {F : (↥(unionUnitSquares M Λ) → ℝ) → ℝ} (hF : DependsOnlyOn M Λ U₁ F) :
    DependsOnlyOn M Λ U₂ F := fun φ ψ hEq => hF φ ψ fun x hx => hEq x (h hx)

theorem DependsOnlyOn.mul {M : ℕ} {Λ U : Finset (ℤ × ℤ)}
    {F G : (↥(unionUnitSquares M Λ) → ℝ) → ℝ}
    (hF : DependsOnlyOn M Λ U F) (hG : DependsOnlyOn M Λ U G) :
    DependsOnlyOn M Λ U (fun φ => F φ * G φ) := fun φ ψ hEq => by
  dsimp only; rw [hF φ ψ hEq, hG φ ψ hEq]

theorem DependsOnlyOn.finsetProd {α : Type*} {M : ℕ} {Λ U : Finset (ℤ × ℤ)} (s : Finset α)
    {F : α → (↥(unionUnitSquares M Λ) → ℝ) → ℝ} (hF : ∀ a ∈ s, DependsOnlyOn M Λ U (F a)) :
    DependsOnlyOn M Λ U (fun φ => ∏ a ∈ s, F a φ) := fun φ ψ hEq =>
  Finset.prod_congr rfl fun a ha => hF a ha φ ψ hEq

theorem dependsOnlyOn_sqActionHD (M : ℕ) (m : ℝ) (Λ : Finset (ℤ × ℤ)) (Δ : ℤ × ℤ) :
    DependsOnlyOn M Λ {Δ} (sqActionHD M m Λ Δ) := fun φ ψ hEq => by
  unfold sqActionHD; congr 1; refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : sqOf M x.1 = Δ
  · simp only [h, ↓reduceIte, hEq x (by simp [h])]
  · simp only [h, ↓reduceIte]

theorem dependsOnlyOn_exp_neg_sqActionHD (M : ℕ) (m : ℝ) (Λ : Finset (ℤ × ℤ)) (lam : ℝ) (Δ : ℤ × ℤ) :
    DependsOnlyOn M Λ {Δ} (fun φ => Real.exp (-lam * sqActionHD M m Λ Δ φ)) := fun φ ψ hEq => by
  dsimp only; rw [dependsOnlyOn_sqActionHD M m Λ Δ φ ψ hEq]

theorem coordDeriv_eq_zero_of_not_mem_support {M : ℕ} {Λ U : Finset (ℤ × ℤ)}
    {F : (↥(unionUnitSquares M Λ) → ℝ) → ℝ} (hF : Differentiable ℝ F)
    (hU : DependsOnlyOn M Λ U F) {x : ↥(unionUnitSquares M Λ)} (hx : sqOf M x.1 ∉ U)
    (φ : ↥(unionUnitSquares M Λ) → ℝ) : coordDeriv x F φ = 0 := by
  have hd := hasDerivAt_update hF φ x (φ x)
  rw [Function.update_eq_self] at hd
  have hconst : (fun s : ℝ => F (Function.update φ x s)) = fun _ => F φ := funext fun s =>
    hU _ _ fun y hy => by
      have hne : y ≠ x := fun h => hx (h ▸ hy)
      simp [Function.update, hne]
  rw [hconst] at hd
  exact hd.unique (hasDerivAt_const (φ x) (F φ))

theorem DependsOnlyOn.deriv {M : ℕ} {Λ U : Finset (ℤ × ℤ)}
    {F : (↥(unionUnitSquares M Λ) → ℝ) → ℝ} (hF : Differentiable ℝ F)
    (hU : DependsOnlyOn M Λ U F) (x : ↥(unionUnitSquares M Λ)) :
    DependsOnlyOn M Λ U (coordDeriv x F) := fun φ ψ hEq => by
  have h1 := hasDerivAt_update hF φ x (φ x)
  have h2 := hasDerivAt_update hF ψ x (ψ x)
  rw [Function.update_eq_self] at h1 h2
  by_cases hx : sqOf M x.1 ∈ U
  · have hfn : (fun s : ℝ => F (Function.update φ x s)) = fun s => F (Function.update ψ x s) :=
      funext fun s => hU _ _ fun y hy => by
        by_cases hyx : y = x
        · subst hyx; simp
        · simp [Function.update, hyx, hEq y hy]
    rw [hfn, hEq x hx] at h1
    exact h1.unique h2
  · rw [coordDeriv_eq_zero_of_not_mem_support hF hU hx φ,
      coordDeriv_eq_zero_of_not_mem_support hF hU hx ψ]

/-- If `C` decouples `{x // sqOf M x ∈ U}` from its complement, agrees with `C₁` on `U × U`,
and agrees with `C₂` on `Uᶜ × Uᶜ`, then `∫ F * G ∂μ_C = (∫ F ∂μ_{C₁}) * (∫ G ∂μ_{C₂})` for any
`F` supported on `U` and `G` supported on `Uᶜ`. -/
theorem gaussianMeasureOfCov_decoupled_mul {M : ℕ} {Λ U : Finset (ℤ × ℤ)}
    {C C₁ C₂ : Matrix ↥(unionUnitSquares M Λ) ↥(unionUnitSquares M Λ) ℝ}
    (hC : C.PosSemidef) (hC₁ : C₁.PosSemidef) (hC₂ : C₂.PosSemidef)
    (hblock : ∀ x y : ↥(unionUnitSquares M Λ), sqOf M x.1 ∈ U → sqOf M y.1 ∉ U → C x y = 0)
    (hEq1 : ∀ x y : ↥(unionUnitSquares M Λ), sqOf M x.1 ∈ U → sqOf M y.1 ∈ U → C x y = C₁ x y)
    (hEq2 : ∀ x y : ↥(unionUnitSquares M Λ), sqOf M x.1 ∉ U → sqOf M y.1 ∉ U → C x y = C₂ x y)
    {F G : (↥(unionUnitSquares M Λ) → ℝ) → ℝ}
    (hFc : Continuous F) (hGc : Continuous G)
    (hFU : DependsOnlyOn M Λ U F) (hGU : ∀ φ ψ, (∀ x, sqOf M x.1 ∉ U → φ x = ψ x) → G φ = G ψ) :
    ∫ φ, F φ * G φ ∂gaussianMeasureOfCov C hC =
      (∫ φ, F φ ∂gaussianMeasureOfCov C₁ hC₁) * (∫ φ, G φ ∂gaussianMeasureOfCov C₂ hC₂) := by
  let Ω := unionUnitSquares M Λ
  let p : ↥Ω → Prop := fun x => sqOf M x.1 ∈ U
  let ext1 : ({x : ↥Ω // p x} → ℝ) → (↥Ω → ℝ) := fun φ₁ x => if hx : p x then φ₁ ⟨x, hx⟩ else 0
  let ext2 : ({y : ↥Ω // ¬ p y} → ℝ) → (↥Ω → ℝ) := fun φ₂ y => if hy : p y then 0 else φ₂ ⟨y, hy⟩
  have hext1_c : Continuous ext1 := continuous_pi fun x => by
    dsimp only [ext1]; split_ifs with hx
    · exact continuous_apply (⟨x, hx⟩ : {x : ↥Ω // p x})
    · exact continuous_const
  have hext2_c : Continuous ext2 := continuous_pi fun y => by
    dsimp only [ext2]; split_ifs with hy
    · exact continuous_const
    · exact continuous_apply (⟨y, hy⟩ : {y : ↥Ω // ¬ p y})
  have hF_eq : ∀ φ : ↥Ω → ℝ, F φ = F (ext1 fun x => φ x.1) := fun φ =>
    hFU φ _ fun x hx => by simp [ext1, p, hx]
  have hG_eq : ∀ φ : ↥Ω → ℝ, G φ = G (ext2 fun y => φ y.1) := fun φ =>
    hGU φ _ fun y hy => by simp [ext2, p, hy]
  let val1 : {x : ↥Ω // p x} → ↥Ω := Subtype.val
  let val2 : {y : ↥Ω // ¬ p y} → ↥Ω := Subtype.val
  have hsub1 : C.submatrix val1 val1 = C₁.submatrix val1 val1 := by
    ext x y; exact hEq1 x.1 y.1 x.2 y.2
  have hsub2 : C.submatrix val2 val2 = C₂.submatrix val2 val2 := by
    ext x y; exact hEq2 x.1 y.1 x.2 y.2
  calc ∫ φ, F φ * G φ ∂gaussianMeasureOfCov C hC
      = ∫ φ, F (ext1 fun x => φ x.1) * G (ext2 fun y => φ y.1) ∂gaussianMeasureOfCov C hC :=
        integral_congr_ae (Eventually.of_forall fun φ => by dsimp only; rw [hF_eq, hG_eq])
    _ = (∫ φ₁, F (ext1 φ₁) ∂gaussianMeasureOfCov (C.submatrix val1 val1) (hC.submatrix val1)) *
        (∫ φ₂, G (ext2 φ₂) ∂gaussianMeasureOfCov (C.submatrix val2 val2) (hC.submatrix val2)) :=
        gaussianMeasureOfCov_block_integral_mul C hC p hblock (F ∘ ext1) (G ∘ ext2)
          (hFc.comp hext1_c).aestronglyMeasurable (hGc.comp hext2_c).aestronglyMeasurable
    _ = (∫ φ₁, F (ext1 φ₁) ∂gaussianMeasureOfCov (C₁.submatrix val1 val1) (hC₁.submatrix val1)) *
        (∫ φ₂, G (ext2 φ₂) ∂gaussianMeasureOfCov (C₂.submatrix val2 val2) (hC₂.submatrix val2)) := by
        rw [gaussianMeasureOfCov_congr (hC.submatrix val1) (hC₁.submatrix val1) hsub1,
          gaussianMeasureOfCov_congr (hC.submatrix val2) (hC₂.submatrix val2) hsub2]
    _ = (∫ φ, F φ ∂gaussianMeasureOfCov C₁ hC₁) * (∫ φ, G φ ∂gaussianMeasureOfCov C₂ hC₂) := by
        rw [← gaussianMeasureOfCov_submatrix C₁ hC₁ val1,
          ← gaussianMeasureOfCov_submatrix C₂ hC₂ val2,
          integral_map (φ := fun (φ : ↥Ω → ℝ) (k : {x : ↥Ω // p x}) => φ (val1 k))
            (f := fun φ₁ => F (ext1 φ₁))
            (measurable_pi_lambda _ fun x => measurable_pi_apply (val1 x)).aemeasurable
            (hFc.comp hext1_c).aestronglyMeasurable,
          integral_map (φ := fun (φ : ↥Ω → ℝ) (k : {y : ↥Ω // ¬ p y}) => φ (val2 k))
            (f := fun φ₂ => G (ext2 φ₂))
            (measurable_pi_lambda _ fun y => measurable_pi_apply (val2 y)).aemeasurable
            (hGc.comp hext2_c).aestronglyMeasurable]
        congr 1
        · exact integral_congr_ae (Eventually.of_forall fun φ => (hF_eq φ).symm)
        · exact integral_congr_ae (Eventually.of_forall fun φ => (hG_eq φ).symm)

end

end SymmetryPhysics.QFT2D.Phi42D
