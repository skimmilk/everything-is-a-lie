/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1Deconfinement.GinibreBase

/-!
# Ginibre (1970) Second Correlation Inequality (`G₂`) for Compact Abelian `U(1)`

Completes the Ginibre correlation inequality framework on any finite-dimensional compact abelian
torus `U1Torus ι := ι → U1` with product Haar probability measure `μU1Torus ι`:

1. **Ginibre Duplication-Positivity Cone (`IsGinibreWeight`):** continuous nonnegative weights `W`
   whose doubled kernel `W(u + v) W(u - v)` admits a uniformly controlled nonnegative factorized
   expansion `∑' n, c n * Φ n u * Φ n v`, closed under finite products (`isGinibreWeight_mul`,
   `isGinibreWeight_finset_prod`).
2. **Exact Jacobi Theta Duplication Identity** (`villainWeight_add_mul_sub`,
   `villainWeightU1_add_mul_sub`):
   `V_β(u + v) V_β(u - v) = V_{2β}(u) V_{2β}(v) + V_{2β}(u - π) V_{2β}(v - π)`,
   placing every compact `U(1)` Villain factor `V_β(L θ)` (`β > 0`) in `IsGinibreWeight`
   (`isGinibreWeight_villainWeightU1_comp`), alongside ferromagnetic cosine factors
   `exp(h cos(L θ))` (`h ≥ 0`, `isGinibreWeight_exp_cos_comp`).
3. **Ginibre Second Inequality (`G₂`)** (`ginibre_G2_cos`, `ginibre_G2_posCos`):
   `(∫ F W) * (∫ G W) ≤ (∫ W) * (∫ F G W)` for every `IsGinibreWeight W` and all
   `F, G ∈ IsPosCos` (including all `u1TorusCos k`, `u1TorusCos l`).
4. **Counterexample to `IsPosCos` Alone for `G₂`** (`posCos_not_sufficient_for_G2`):
   `W(φ) = 1 + (2 / 5) cos(φ) + (2 / 5) cos(3 φ) > 0` belongs to `IsPosCos` yet strictly
   violates `G₂` for `(cos φ, cos 3φ)`.
-/

namespace SymmetryPhysics.LatticeGauge.U1Deconfinement

open scoped Real ENNReal BigOperators
open MeasureTheory SymmetryPhysics.LatticeGauge.U1D4Strong SymmetryPhysics.LatticeGauge.U1D4Villain

noncomputable section

/-! ### 1. Ginibre Duplication Positivity (`IsGinibreWeight`) & Physical Instances -/

section GinibreWeights

/-- Ginibre (1970) duplication-positivity condition for a continuous nonnegative weight `W` on `U1Torus ι`:
`W(u + v) W(u - v)` admits a uniformly controlled nonnegative expansion `∑' n, c n * Φ n u * Φ n v`. -/
def IsGinibreWeight {ι : Type*} [Fintype ι] (W : U1Torus ι → ℝ) : Prop :=
  Continuous W ∧ (∀ θ, 0 ≤ W θ) ∧
  ∃ (c : ℕ → ℝ) (Φ : ℕ → U1Torus ι → ℝ) (M : ℕ → ℝ),
    (∀ n, 0 ≤ c n) ∧ (∀ n, Continuous (Φ n)) ∧ (∀ n, 0 ≤ M n) ∧
    (∀ n θ, |Φ n θ| ≤ M n) ∧ Summable (fun n => c n * (M n) ^ 2) ∧
    ∀ u v : U1Torus ι, W (u + v) * W (u - v) = ∑' n : ℕ, c n * Φ n u * Φ n v

lemma isGinibreWeight_const {ι : Type*} [Fintype ι] {r : ℝ} (hr : 0 ≤ r) :
    IsGinibreWeight (fun _ : U1Torus ι => r) := by
  refine ⟨continuous_const, fun _ => hr, fun n => if n = 0 then r ^ 2 else 0,
    fun _ _ => 1, fun _ => 1, fun n => by dsimp only; split_ifs <;> positivity,
    fun _ => continuous_const, fun _ => zero_le_one, fun _ _ => by simp,
    summable_of_ne_finset_zero (s := {0}) fun n hn => by dsimp only; simp [show n ≠ 0 by simpa using hn],
    fun u v => ?_⟩
  rw [tsum_eq_single 0 (fun n hn => by simp [hn])]; simp [sq]

lemma isGinibreWeight_mul {ι : Type*} [Fintype ι] {W₁ W₂ : U1Torus ι → ℝ}
    (h1 : IsGinibreWeight W₁) (h2 : IsGinibreWeight W₂) :
    IsGinibreWeight (fun θ => W₁ θ * W₂ θ) := by
  rcases h1 with ⟨hc1, hnn1, c₁, Φ₁, M₁, hc1nn, hΦ1, hM1nn, hB1, hSum1, hEq1⟩
  rcases h2 with ⟨hc2, hnn2, c₂, Φ₂, M₂, hc2nn, hΦ2, hM2nn, hB2, hSum2, hEq2⟩
  let e := Nat.pairEquiv
  let c : ℕ → ℝ := fun n => c₁ (e.symm n).1 * c₂ (e.symm n).2
  let Φ : ℕ → U1Torus ι → ℝ := fun n u => Φ₁ (e.symm n).1 u * Φ₂ (e.symm n).2 u
  let M : ℕ → ℝ := fun n => M₁ (e.symm n).1 * M₂ (e.symm n).2
  have hProdSum : Summable (fun p : ℕ × ℕ => (c₁ p.1 * (M₁ p.1) ^ 2) * (c₂ p.2 * (M₂ p.2) ^ 2)) :=
    summable_prod_nonneg hSum1 hSum2
      (fun i => mul_nonneg (hc1nn i) (sq_nonneg _)) (fun j => mul_nonneg (hc2nn j) (sq_nonneg _))
  have hSum : Summable (fun n : ℕ => c n * (M n) ^ 2) :=
    (hProdSum.comp_injective e.symm.injective).congr fun n => by dsimp only [Function.comp_apply, c, M]; ring
  refine ⟨hc1.mul hc2, fun θ => mul_nonneg (hnn1 θ) (hnn2 θ), c, Φ, M,
    fun n => mul_nonneg (hc1nn _) (hc2nn _), fun n => (hΦ1 _).mul (hΦ2 _),
    fun n => mul_nonneg (hM1nn _) (hM2nn _),
    fun n θ => by dsimp only [Φ, M]; rw [abs_mul]; exact mul_le_mul (hB1 _ _) (hB2 _ _) (abs_nonneg _) (hM1nn _),
    hSum, fun u v => ?_⟩
  have hS1 : Summable (fun i => c₁ i * Φ₁ i u * Φ₁ i v) :=
    Summable.of_norm_bounded hSum1 fun i => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hc1nn i)]
      have h := mul_le_mul (hB1 i u) (hB1 i v) (abs_nonneg _) (hM1nn i)
      nlinarith [hc1nn i]
  have hS2 : Summable (fun j => c₂ j * Φ₂ j u * Φ₂ j v) :=
    Summable.of_norm_bounded hSum2 fun j => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hc2nn j)]
      have h := mul_le_mul (hB2 j u) (hB2 j v) (abs_nonneg _) (hM2nn j)
      nlinarith [hc2nn j]
  have hS12 : Summable (fun p : ℕ × ℕ => (c₁ p.1 * Φ₁ p.1 u * Φ₁ p.1 v) * (c₂ p.2 * Φ₂ p.2 u * Φ₂ p.2 v)) :=
    Summable.of_norm_bounded hProdSum fun p => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (hc1nn p.1), abs_of_nonneg (hc2nn p.2)]
      have h1' : |Φ₁ p.1 u| * |Φ₁ p.1 v| ≤ (M₁ p.1) ^ 2 := by
        nlinarith [hB1 p.1 u, hB1 p.1 v, abs_nonneg (Φ₁ p.1 u), abs_nonneg (Φ₁ p.1 v), hM1nn p.1]
      have h2' : |Φ₂ p.2 u| * |Φ₂ p.2 v| ≤ (M₂ p.2) ^ 2 := by
        nlinarith [hB2 p.2 u, hB2 p.2 v, abs_nonneg (Φ₂ p.2 u), abs_nonneg (Φ₂ p.2 v), hM2nn p.2]
      have ha : c₁ p.1 * |Φ₁ p.1 u| * |Φ₁ p.1 v| ≤ c₁ p.1 * (M₁ p.1) ^ 2 := by nlinarith [hc1nn p.1]
      have hb : c₂ p.2 * |Φ₂ p.2 u| * |Φ₂ p.2 v| ≤ c₂ p.2 * (M₂ p.2) ^ 2 := by nlinarith [hc2nn p.2]
      exact mul_le_mul ha hb (mul_nonneg (mul_nonneg (hc2nn _) (abs_nonneg _)) (abs_nonneg _))
        (mul_nonneg (hc1nn _) (sq_nonneg _))
  calc (W₁ (u + v) * W₂ (u + v)) * (W₁ (u - v) * W₂ (u - v))
      = (W₁ (u + v) * W₁ (u - v)) * (W₂ (u + v) * W₂ (u - v)) := by ring
    _ = ∑' p : ℕ × ℕ, (c₁ p.1 * Φ₁ p.1 u * Φ₁ p.1 v) * (c₂ p.2 * Φ₂ p.2 u * Φ₂ p.2 v) := by
        rw [hEq1 u v, hEq2 u v, hS1.tsum_mul_tsum hS2 hS12]
    _ = ∑' n : ℕ, c n * Φ n u * Φ n v := by
        rw [← e.symm.tsum_eq]; exact tsum_congr fun n => by dsimp only [c, Φ]; ring

lemma isGinibreWeight_finset_prod {ι κ : Type*} [Fintype ι] [DecidableEq κ] (s : Finset κ)
    (W : κ → U1Torus ι → ℝ) (hW : ∀ j ∈ s, IsGinibreWeight (W j)) :
    IsGinibreWeight (fun θ => ∏ j ∈ s, W j θ) := by
  induction s using Finset.induction_on with
  | empty => simpa using isGinibreWeight_const (ι := ι) zero_le_one
  | @insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact isGinibreWeight_mul (hW a (Finset.mem_insert_self a s))
      (ih fun j hj => hW j (Finset.mem_insert_of_mem hj))

private lemma tsum_sum_real {α β : Type*} {f : α ⊕ β → ℝ}
    (hf1 : Summable (f ∘ Sum.inl)) (hf2 : Summable (f ∘ Sum.inr)) :
    (∑' x : α ⊕ β, f x) = (∑' a : α, f (Sum.inl a)) + (∑' b : β, f (Sum.inr b)) := by
  classical
  have h1 : HasSum (fun x : α ⊕ β => match x with | Sum.inl a => f (Sum.inl a) | Sum.inr _ => 0)
      (∑' a : α, f (Sum.inl a)) := by
    refine (hasSum_subtype_iff_of_support_subset (s := Set.range Sum.inl)
      (f := fun x : α ⊕ β => match x with | Sum.inl a => f (Sum.inl a) | Sum.inr _ => 0)
      (fun x hx => by cases x with | inl a => exact ⟨a, rfl⟩ | inr b => exact absurd rfl hx)).mp ?_
    let e : α ≃ Set.range (Sum.inl : α → α ⊕ β) := Equiv.ofInjective Sum.inl Sum.inl_injective
    exact e.hasSum_iff.mp (by convert hf1.hasSum using 1; exact funext fun _ => rfl; rfl)
  have h2 : HasSum (fun x : α ⊕ β => match x with | Sum.inl _ => 0 | Sum.inr b => f (Sum.inr b))
      (∑' b : β, f (Sum.inr b)) := by
    refine (hasSum_subtype_iff_of_support_subset (s := Set.range Sum.inr)
      (f := fun x : α ⊕ β => match x with | Sum.inl _ => 0 | Sum.inr b => f (Sum.inr b))
      (fun x hx => by cases x with | inl a => exact absurd rfl hx | inr b => exact ⟨b, rfl⟩)).mp ?_
    let e : β ≃ Set.range (Sum.inr : β → α ⊕ β) := Equiv.ofInjective Sum.inr Sum.inr_injective
    exact e.hasSum_iff.mp (by convert hf2.hasSum using 1; exact funext fun _ => rfl; rfl)
  have hAdd := h1.add h2
  have hEq : (fun x : α ⊕ β => (match x with | Sum.inl a => f (Sum.inl a) | Sum.inr _ => 0) +
      (match x with | Sum.inl _ => 0 | Sum.inr b => f (Sum.inr b))) = f := funext fun x => by
    cases x <;> simp
  rw [hEq] at hAdd
  exact hAdd.tsum_eq

/-- **Exact Jacobi Theta Duplication Identity** for the Villain weight on `ℝ`:
`V_β(u + v) V_β(u - v) = V_{2β}(u) V_{2β}(v) + V_{2β}(u - π) V_{2β}(v - π)`. -/
theorem villainWeight_add_mul_sub {β : ℝ} (hβ : 0 < β) (u v : ℝ) :
    villainWeight β (u + v) * villainWeight β (u - v) =
      villainWeight (2 * β) u * villainWeight (2 * β) v +
      villainWeight (2 * β) (u - Real.pi) * villainWeight (2 * β) (v - Real.pi) := by
  have hS1 := summable_villainWeight hβ (u + v)
  have hS2 := summable_villainWeight hβ (u - v)
  have hSProd := summable_prod_nonneg hS1 hS2 (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have hS2u := summable_villainWeight (by positivity : 0 < 2 * β) u
  have hS2v := summable_villainWeight (by positivity : 0 < 2 * β) v
  have hS2up := summable_villainWeight (by positivity : 0 < 2 * β) (u - Real.pi)
  have hS2vp := summable_villainWeight (by positivity : 0 < 2 * β) (v - Real.pi)
  have hP0 := summable_prod_nonneg hS2u hS2v (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  have hP1 := summable_prod_nonneg hS2up hS2vp (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
  let eqv : (ℤ × ℤ) ⊕ (ℤ × ℤ) ≃ ℤ × ℤ :=
    { toFun := fun x => match x with
        | Sum.inl (r, s) => (r + s, r - s)
        | Sum.inr (r, s) => (r + s + 1, r - s)
      invFun := fun p =>
        if (p.1 + p.2) % 2 = 0 then Sum.inl ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
        else Sum.inr ((p.1 + p.2 - 1) / 2, (p.1 - p.2 - 1) / 2)
      left_inv := fun x => by
        cases x with
        | inl rs => rcases rs with ⟨r, s⟩; dsimp only; rw [if_pos (by omega)]; congr 1; ext <;> omega
        | inr rs => rcases rs with ⟨r, s⟩; dsimp only; rw [if_neg (by omega)]; congr 1; ext <;> omega
      right_inv := fun ⟨n₁, n₂⟩ => by
        dsimp only; split_ifs with h <;> (dsimp only; ext <;> omega) }
  rw [villainWeight, villainWeight, hS1.tsum_mul_tsum hS2 hSProd,
    ← eqv.tsum_eq (fun p : ℤ × ℤ => Real.exp (-(β / 2) * (u + v - 2 * Real.pi * (p.1 : ℝ)) ^ 2) *
      Real.exp (-(β / 2) * (u - v - 2 * Real.pi * (p.2 : ℝ)) ^ 2))]
  have hCompSum := hSProd.comp_injective eqv.injective
  rw [tsum_sum_real (f := fun c : (ℤ × ℤ) ⊕ (ℤ × ℤ) =>
      Real.exp (-(β / 2) * (u + v - 2 * Real.pi * ((eqv c).1 : ℝ)) ^ 2) *
      Real.exp (-(β / 2) * (u - v - 2 * Real.pi * ((eqv c).2 : ℝ)) ^ 2))
    (hCompSum.comp_injective Sum.inl_injective) (hCompSum.comp_injective Sum.inr_injective)]
  rw [villainWeight, villainWeight, villainWeight, villainWeight,
    hS2u.tsum_mul_tsum hS2v hP0, hS2up.tsum_mul_tsum hS2vp hP1]
  congr 1
  · refine tsum_congr fun ⟨r, s⟩ => ?_
    dsimp only [eqv, Equiv.coe_fn_mk]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  · refine tsum_congr fun ⟨r, s⟩ => ?_
    dsimp only [eqv, Equiv.coe_fn_mk]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring

/-- Exact Jacobi theta duplication identity descended to `U1`. -/
theorem villainWeightU1_add_mul_sub {β : ℝ} (hβ : 0 < β) (u v : U1) :
    villainWeightU1 β (u + v) * villainWeightU1 β (u - v) =
      villainWeightU1 (2 * β) u * villainWeightU1 (2 * β) v +
      villainWeightU1 (2 * β) (u - (Real.pi : U1)) * villainWeightU1 (2 * β) (v - (Real.pi : U1)) := by
  induction u using QuotientAddGroup.induction_on with | H a =>
  induction v using QuotientAddGroup.induction_on with | H b =>
  change villainWeightU1 β ((a + b : ℝ) : U1) * villainWeightU1 β ((a - b : ℝ) : U1) =
    villainWeightU1 (2 * β) (a : U1) * villainWeightU1 (2 * β) (b : U1) +
    villainWeightU1 (2 * β) ((a - Real.pi : ℝ) : U1) * villainWeightU1 (2 * β) ((b - Real.pi : ℝ) : U1)
  simp_rw [villainWeightU1_coe]
  exact villainWeight_add_mul_sub hβ a b

lemma continuous_villainWeightU1 {β : ℝ} (hβ : 0 < β) : Continuous (villainWeightU1 β) := by
  have hC : Continuous (fun u : U1 => (villainWeightU1 β u : ℂ)) := by
    have hEq : (fun u : U1 => (villainWeightU1 β u : ℂ)) = fun u =>
        (Real.sqrt (1 / (2 * Real.pi * β)) : ℂ) *
          ∑' m : ℤ, (Real.exp (-((m : ℝ) ^ 2 / (2 * β))) : ℂ) * u1Char m u :=
      funext fun u => villainWeightU1_poisson_expansion hβ u
    rw [hEq]
    refine continuous_const.mul (continuous_tsum (fun m => continuous_const.mul (continuous_u1Char m))
      (summable_exp_neg_sq_div hβ) fun m u => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_u1Char, mul_one]
  exact Complex.continuous_re.comp hC

/-- Every Villain factor `θ ↦ V_β(L θ)` (`β > 0`, `L` continuous additive homomorphism) satisfies
the Ginibre duplication-positivity condition. -/
theorem isGinibreWeight_villainWeightU1_comp {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β)
    (L : U1Torus ι →+ U1) (hL : Continuous L) :
    IsGinibreWeight (fun θ => villainWeightU1 β (L θ)) := by
  have hCont2 : Continuous (villainWeightU1 (2 * β)) := continuous_villainWeightU1 (by positivity)
  obtain ⟨M₀, hM₀⟩ := isCompact_univ.exists_bound_of_continuousOn hCont2.continuousOn
  have hM₀nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 (Set.mem_univ _))
  refine ⟨(continuous_villainWeightU1 hβ).comp hL, fun θ => (villainWeightU1_pos hβ _).le,
    fun n => if n < 2 then 1 else 0,
    fun n θ => if n = 0 then villainWeightU1 (2 * β) (L θ) else villainWeightU1 (2 * β) (L θ - (Real.pi : U1)),
    fun _ => M₀,
    fun n => by dsimp only; split_ifs <;> norm_num,
    fun n => by dsimp only; split_ifs; exact hCont2.comp hL; exact hCont2.comp (hL.sub continuous_const),
    fun _ => hM₀nn,
    fun n θ => by dsimp only; split_ifs <;> simpa [Real.norm_eq_abs] using hM₀ _ (Set.mem_univ _),
    summable_of_ne_finset_zero (s := Finset.range 2) fun n hn => by
      dsimp only; have : ¬ n < 2 := by simpa using hn
      simp [this],
    fun u v => ?_⟩
  dsimp only
  rw [map_add, map_sub, villainWeightU1_add_mul_sub hβ (L u) (L v)]
  rw [tsum_eq_sum (s := Finset.range 2) fun n hn => by
    have : ¬ n < 2 := by simpa using hn
    simp [this]]
  simp [Finset.sum_range_succ]

/-- Every ferromagnetic cosine Boltzmann factor `θ ↦ exp(h cos(L θ))` (`h ≥ 0`) satisfies
the Ginibre duplication-positivity condition. -/
theorem isGinibreWeight_exp_cos_comp {ι : Type*} [Fintype ι] {h : ℝ} (hh : 0 ≤ h)
    (L : U1Torus ι →+ U1) (hL : Continuous L) :
    IsGinibreWeight (fun θ => Real.exp (h * u1Cos (L θ))) := by
  have hSumExp : Summable (fun n : ℕ => (2 * h) ^ n / (n.factorial : ℝ) * (1 : ℝ) ^ 2) := by
    simp only [one_pow, mul_one]; exact Real.summable_pow_div_factorial (2 * h)
  refine ⟨Real.continuous_exp.comp (continuous_const.mul (continuous_u1Cos.comp hL)),
    fun _ => (Real.exp_pos _).le,
    fun n => (2 * h) ^ n / (n.factorial : ℝ),
    fun n θ => (u1Cos (L θ)) ^ n,
    fun _ => 1,
    fun n => by positivity,
    fun n => (continuous_u1Cos.comp hL).pow n,
    fun _ => zero_le_one,
    fun n θ => by dsimp only; rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_u1Cos_le_one _),
    hSumExp, fun u v => ?_⟩
  dsimp only
  rw [map_add, map_sub, ← Real.exp_add]
  have hCosAdd : u1Cos (L u + L v) + u1Cos (L u - L v) = 2 * u1Cos (L u) * u1Cos (L v) := by
    induction L u using QuotientAddGroup.induction_on with | H a =>
    induction L v using QuotientAddGroup.induction_on with | H b =>
    change u1Cos ((a + b : ℝ) : U1) + u1Cos ((a - b : ℝ) : U1) = 2 * u1Cos (a : U1) * u1Cos (b : U1)
    simp_rw [u1Cos_coe]; rw [Real.cos_add, Real.cos_sub]; ring
  rw [show h * u1Cos (L u + L v) + h * u1Cos (L u - L v) = (2 * h) * (u1Cos (L u) * u1Cos (L v)) by
    linear_combination h * hCosAdd, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  refine tsum_congr fun n => ?_; rw [mul_pow, mul_pow]; ring

end GinibreWeights

/-! ### 2. Ginibre Second Inequality (`G₂`) for Cosines and `IsPosCos` Observables -/

section GinibreG2

/-- **Ginibre Second Inequality (`G₂`) for Cosines:** for every `IsGinibreWeight W` on `U1Torus ι`
and all integer frequencies `k, l : ι → ℤ`,
`(∫ cos(k · θ) W) * (∫ cos(l · θ) W) ≤ (∫ W) * (∫ cos(k · θ) cos(l · θ) W)`. -/
theorem ginibre_G2_cos {ι : Type*} [Fintype ι] {W : U1Torus ι → ℝ} (hW : IsGinibreWeight W)
    (k l : ι → ℤ) :
    (∫ θ : U1Torus ι, u1TorusCos k θ * W θ ∂(μU1Torus ι)) *
      (∫ θ : U1Torus ι, u1TorusCos l θ * W θ ∂(μU1Torus ι)) ≤
    (∫ θ : U1Torus ι, W θ ∂(μU1Torus ι)) *
      (∫ θ : U1Torus ι, u1TorusCos k θ * u1TorusCos l θ * W θ ∂(μU1Torus ι)) := by
  rcases hW with ⟨hContW, _, c, Φ, M, hcnn, hContΦ, hMnn, hBoundΦ, hSumM, hDup⟩
  let F : U1Torus ι → U1Torus ι → ℝ := fun θ θ' =>
    (u1TorusCos k θ - u1TorusCos k θ') * (u1TorusCos l θ - u1TorusCos l θ') * (W θ * W θ')
  have hContF : Continuous (Function.uncurry F) :=
    ((((continuous_u1TorusCos k).comp continuous_fst).sub ((continuous_u1TorusCos k).comp continuous_snd)).mul
      (((continuous_u1TorusCos l).comp continuous_fst).sub ((continuous_u1TorusCos l).comp continuous_snd))).mul
      ((hContW.comp continuous_fst).mul (hContW.comp continuous_snd))
  have hI : ∀ g : U1Torus ι → ℝ, Continuous g → Integrable g (μU1Torus ι) := fun g hg =>
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hExpand : ∫ θ : U1Torus ι, (∫ θ' : U1Torus ι, F θ θ' ∂(μU1Torus ι)) ∂(μU1Torus ι) =
      2 * ((∫ θ, W θ ∂(μU1Torus ι)) * (∫ θ, u1TorusCos k θ * u1TorusCos l θ * W θ ∂(μU1Torus ι)) -
        (∫ θ, u1TorusCos k θ * W θ ∂(μU1Torus ι)) * (∫ θ, u1TorusCos l θ * W θ ∂(μU1Torus ι))) := by
    have hPt : ∀ θ θ' : U1Torus ι, F θ θ' =
        (u1TorusCos k θ * u1TorusCos l θ * W θ) * W θ' - (u1TorusCos k θ * W θ) * (u1TorusCos l θ' * W θ') -
        (u1TorusCos l θ * W θ) * (u1TorusCos k θ' * W θ') + W θ * (u1TorusCos k θ' * u1TorusCos l θ' * W θ') :=
      fun θ θ' => by dsimp only [F]; ring
    simp_rw [hPt]
    have hIn : ∀ θ : U1Torus ι, ∫ θ' : U1Torus ι,
        ((u1TorusCos k θ * u1TorusCos l θ * W θ) * W θ' - (u1TorusCos k θ * W θ) * (u1TorusCos l θ' * W θ') -
          (u1TorusCos l θ * W θ) * (u1TorusCos k θ' * W θ') + W θ * (u1TorusCos k θ' * u1TorusCos l θ' * W θ')) ∂(μU1Torus ι) =
        (u1TorusCos k θ * u1TorusCos l θ * W θ) * (∫ θ', W θ' ∂(μU1Torus ι)) -
        (u1TorusCos k θ * W θ) * (∫ θ', u1TorusCos l θ' * W θ' ∂(μU1Torus ι)) -
        (u1TorusCos l θ * W θ) * (∫ θ', u1TorusCos k θ' * W θ' ∂(μU1Torus ι)) +
        W θ * (∫ θ', u1TorusCos k θ' * u1TorusCos l θ' * W θ' ∂(μU1Torus ι)) := fun θ => by
      have i1 : Integrable (fun θ' => (u1TorusCos k θ * u1TorusCos l θ * W θ) * W θ') (μU1Torus ι) :=
        hI _ (continuous_const.mul hContW)
      have i2 : Integrable (fun θ' => (u1TorusCos k θ * W θ) * (u1TorusCos l θ' * W θ')) (μU1Torus ι) :=
        hI _ (continuous_const.mul ((continuous_u1TorusCos l).mul hContW))
      have i3 : Integrable (fun θ' => (u1TorusCos l θ * W θ) * (u1TorusCos k θ' * W θ')) (μU1Torus ι) :=
        hI _ (continuous_const.mul ((continuous_u1TorusCos k).mul hContW))
      have i4 : Integrable (fun θ' => W θ * (u1TorusCos k θ' * u1TorusCos l θ' * W θ')) (μU1Torus ι) :=
        hI _ (continuous_const.mul (((continuous_u1TorusCos k).mul (continuous_u1TorusCos l)).mul hContW))
      have i12 : Integrable (fun θ' => (u1TorusCos k θ * u1TorusCos l θ * W θ) * W θ' -
          (u1TorusCos k θ * W θ) * (u1TorusCos l θ' * W θ')) (μU1Torus ι) := i1.sub i2
      have i123 : Integrable (fun θ' => (u1TorusCos k θ * u1TorusCos l θ * W θ) * W θ' -
          (u1TorusCos k θ * W θ) * (u1TorusCos l θ' * W θ') -
          (u1TorusCos l θ * W θ) * (u1TorusCos k θ' * W θ')) (μU1Torus ι) := i12.sub i3
      rw [integral_add i123 i4, integral_sub i12 i3, integral_sub i1 i2,
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    simp_rw [hIn]
    have j1 : Integrable (fun θ => (u1TorusCos k θ * u1TorusCos l θ * W θ) * (∫ θ', W θ' ∂(μU1Torus ι))) (μU1Torus ι) :=
      hI _ ((((continuous_u1TorusCos k).mul (continuous_u1TorusCos l)).mul hContW).mul continuous_const)
    have j2 : Integrable (fun θ => (u1TorusCos k θ * W θ) * (∫ θ', u1TorusCos l θ' * W θ' ∂(μU1Torus ι))) (μU1Torus ι) :=
      hI _ (((continuous_u1TorusCos k).mul hContW).mul continuous_const)
    have j3 : Integrable (fun θ => (u1TorusCos l θ * W θ) * (∫ θ', u1TorusCos k θ' * W θ' ∂(μU1Torus ι))) (μU1Torus ι) :=
      hI _ (((continuous_u1TorusCos l).mul hContW).mul continuous_const)
    have j4 : Integrable (fun θ => W θ * (∫ θ', u1TorusCos k θ' * u1TorusCos l θ' * W θ' ∂(μU1Torus ι))) (μU1Torus ι) :=
      hI _ (hContW.mul continuous_const)
    have j12 : Integrable (fun θ => (u1TorusCos k θ * u1TorusCos l θ * W θ) * (∫ θ', W θ' ∂(μU1Torus ι)) -
        (u1TorusCos k θ * W θ) * (∫ θ', u1TorusCos l θ' * W θ' ∂(μU1Torus ι))) (μU1Torus ι) := j1.sub j2
    have j123 : Integrable (fun θ => (u1TorusCos k θ * u1TorusCos l θ * W θ) * (∫ θ', W θ' ∂(μU1Torus ι)) -
        (u1TorusCos k θ * W θ) * (∫ θ', u1TorusCos l θ' * W θ' ∂(μU1Torus ι)) -
        (u1TorusCos l θ * W θ) * (∫ θ', u1TorusCos k θ' * W θ' ∂(μU1Torus ι))) (μU1Torus ι) := j12.sub j3
    rw [integral_add j123 j4, integral_sub j12 j3, integral_sub j1 j2,
      integral_mul_const, integral_mul_const, integral_mul_const, integral_mul_const]; ring
  suffices hNN : 0 ≤ ∫ θ : U1Torus ι, (∫ θ' : U1Torus ι, F θ θ' ∂(μU1Torus ι)) ∂(μU1Torus ι) by linarith
  rw [← integral_u1Torus_add_sub F hContF]
  let h : U1Torus ι → ℝ := fun u => 2 * u1TorusSin k u * u1TorusSin l u
  have hContH : Continuous h := (continuous_const.mul (continuous_u1TorusSin k)).mul (continuous_u1TorusSin l)
  have hBoundH : ∀ u, |h u| ≤ 2 := fun u => by
    dsimp only [h]; rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have h1 := abs_u1TorusSin_le_one k u; have h2 := abs_u1TorusSin_le_one l u
    nlinarith [abs_nonneg (u1TorusSin k u), abs_nonneg (u1TorusSin l u)]
  have hRewrite : ∀ u v : U1Torus ι, F (u + v) (u - v) = ∑' n : ℕ, c n * (h u * Φ n u) * (h v * Φ n v) := fun u v => by
    dsimp only [F]
    rw [u1TorusCos_add_sub_sub, u1TorusCos_add_sub_sub, hDup u v, ← tsum_mul_left]
    exact tsum_congr fun n => by dsimp only [h]; ring
  have hProdInt : ∫ u : U1Torus ι, (∫ v : U1Torus ι, F (u + v) (u - v) ∂(μU1Torus ι)) ∂(μU1Torus ι) =
      ∫ p : U1Torus ι × U1Torus ι, F (p.1 + p.2) (p.1 - p.2) ∂((μU1Torus ι).prod (μU1Torus ι)) :=
    (integral_prod (fun p : U1Torus ι × U1Torus ι => F (p.1 + p.2) (p.1 - p.2))
      ((hContF.comp ((continuous_fst.add continuous_snd).prodMk (continuous_fst.sub continuous_snd))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).symm
  rw [hProdInt]
  simp_rw [hRewrite]
  have hMeas : ∀ n : ℕ, AEStronglyMeasurable
      (fun p : U1Torus ι × U1Torus ι => c n * (h p.1 * Φ n p.1) * (h p.2 * Φ n p.2)) ((μU1Torus ι).prod (μU1Torus ι)) :=
    fun n => ((continuous_const.mul ((hContH.comp continuous_fst).mul ((hContΦ n).comp continuous_fst))).mul
      ((hContH.comp continuous_snd).mul ((hContΦ n).comp continuous_snd))).aestronglyMeasurable
  have hBoundTop : (∑' n : ℕ, ∫⁻ p : U1Torus ι × U1Torus ι,
      ‖c n * (h p.1 * Φ n p.1) * (h p.2 * Φ n p.2)‖ₑ ∂((μU1Torus ι).prod (μU1Torus ι))) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (∑' n : ℕ, 4 * (c n * (M n) ^ 2))) ENNReal.ofReal_ne_top ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by norm_num) (mul_nonneg (hcnn n) (sq_nonneg _))) (hSumM.mul_left 4)]
    refine ENNReal.tsum_le_tsum fun n => ?_
    calc ∫⁻ p, ‖c n * (h p.1 * Φ n p.1) * (h p.2 * Φ n p.2)‖ₑ ∂((μU1Torus ι).prod (μU1Torus ι))
        ≤ ∫⁻ _p, ENNReal.ofReal (4 * (c n * (M n) ^ 2)) ∂((μU1Torus ι).prod (μU1Torus ι)) :=
          lintegral_mono fun p => by
            rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hcnn n),
              abs_mul (h p.1), abs_mul (h p.2)]
            refine ENNReal.ofReal_le_ofReal ?_
            have ha : |h p.1| * |Φ n p.1| ≤ 2 * M n := mul_le_mul (hBoundH p.1) (hBoundΦ n p.1) (abs_nonneg _) (by norm_num)
            have hb : |h p.2| * |Φ n p.2| ≤ 2 * M n := mul_le_mul (hBoundH p.2) (hBoundΦ n p.2) (abs_nonneg _) (by norm_num)
            have hab : (|h p.1| * |Φ n p.1|) * (|h p.2| * |Φ n p.2|) ≤ (2 * M n) * (2 * M n) :=
              mul_le_mul ha hb (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg (by norm_num) (hMnn n))
            calc c n * (|h p.1| * |Φ n p.1|) * (|h p.2| * |Φ n p.2|)
                = c n * ((|h p.1| * |Φ n p.1|) * (|h p.2| * |Φ n p.2|)) := by ring
              _ ≤ c n * ((2 * M n) * (2 * M n)) := mul_le_mul_of_nonneg_left hab (hcnn n)
              _ = 4 * (c n * (M n) ^ 2) := by ring
      _ = ENNReal.ofReal (4 * (c n * (M n) ^ 2)) := by simp
  rw [integral_tsum hMeas hBoundTop]
  refine tsum_nonneg fun n => ?_
  have hFactor : ∫ p : U1Torus ι × U1Torus ι, c n * (h p.1 * Φ n p.1) * (h p.2 * Φ n p.2) ∂((μU1Torus ι).prod (μU1Torus ι)) =
      c n * (∫ u : U1Torus ι, h u * Φ n u ∂(μU1Torus ι)) ^ 2 := by
    have hEq : (fun p : U1Torus ι × U1Torus ι => c n * (h p.1 * Φ n p.1) * (h p.2 * Φ n p.2)) =
        fun p => c n * ((h p.1 * Φ n p.1) * (h p.2 * Φ n p.2)) := funext fun p => by ring
    rw [hEq, integral_const_mul, integral_prod_mul (fun u => h u * Φ n u) (fun v => h v * Φ n v), sq]
  rw [hFactor]; exact mul_nonneg (hcnn n) (sq_nonneg _)

/-- Helper: integrate an explicit nonnegative cosine series against any continuous `H` on `U1Torus ι`. -/
private lemma integral_posCos_series_mul {ι : Type*} [Fintype ι] {F H : U1Torus ι → ℝ}
    {a : (ι → ℤ) → ℝ} (ha0 : ∀ k, 0 ≤ a k) (hSumA : Summable a)
    (hEqF : ∀ θ, F θ = ∑' k, a k * u1TorusCos k θ) (hH : Continuous H) :
    Summable (fun k => a k * ∫ θ, u1TorusCos k θ * H θ ∂(μU1Torus ι)) ∧
    (∫ θ, F θ * H θ ∂(μU1Torus ι)) = ∑' k, a k * ∫ θ, u1TorusCos k θ * H θ ∂(μU1Torus ι) := by
  obtain ⟨MH, hMH⟩ := isCompact_univ.exists_bound_of_continuousOn hH.continuousOn
  have hMHnn : 0 ≤ MH := (norm_nonneg _).trans (hMH 0 (Set.mem_univ _))
  have hSumInt : Summable (fun k => a k * ∫ θ, u1TorusCos k θ * H θ ∂(μU1Torus ι)) :=
    Summable.of_norm_bounded (hSumA.mul_right MH) fun k => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ha0 k)]
      refine mul_le_mul_of_nonneg_left ?_ (ha0 k)
      calc |∫ θ, u1TorusCos k θ * H θ ∂(μU1Torus ι)|
          = ‖∫ θ, u1TorusCos k θ * H θ ∂(μU1Torus ι)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ θ, ‖u1TorusCos k θ * H θ‖ ∂(μU1Torus ι) := norm_integral_le_integral_norm _
        _ ≤ ∫ _θ, MH ∂(μU1Torus ι) := integral_mono (((continuous_u1TorusCos k).mul hH).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).norm (integrable_const MH) fun θ => by
              rw [Real.norm_eq_abs, abs_mul]
              exact (mul_le_of_le_one_left (abs_nonneg _) (abs_u1TorusCos_le_one _ _)).trans
                (by simpa [Real.norm_eq_abs] using hMH θ (Set.mem_univ _))
        _ = MH := by simp
  refine ⟨hSumInt, ?_⟩
  have hPt : ∀ θ, F θ * H θ = ∑' k, a k * (u1TorusCos k θ * H θ) := fun θ => by
    rw [hEqF θ, ← tsum_mul_right]; exact tsum_congr fun k => by ring
  simp_rw [hPt]
  rw [integral_tsum (f := fun k θ => a k * (u1TorusCos k θ * H θ))
    (fun k => (continuous_const.mul ((continuous_u1TorusCos k).mul hH)).aestronglyMeasurable)
    (ne_top_of_le_ne_top (b := ENNReal.ofReal (∑' k, a k * MH)) ENNReal.ofReal_ne_top (by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun k => mul_nonneg (ha0 k) hMHnn) (hSumA.mul_right MH)]
      refine ENNReal.tsum_le_tsum fun k => ?_
      calc ∫⁻ θ, ‖a k * (u1TorusCos k θ * H θ)‖ₑ ∂(μU1Torus ι)
          ≤ ∫⁻ _θ, ENNReal.ofReal (a k * MH) ∂(μU1Torus ι) := lintegral_mono fun θ => by
            rw [← ofReal_norm, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (ha0 k)]
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (ha0 k))
            exact (mul_le_of_le_one_left (abs_nonneg _) (abs_u1TorusCos_le_one _ _)).trans
              (by simpa [Real.norm_eq_abs] using hMH θ (Set.mem_univ _))
        _ = ENNReal.ofReal (a k * MH) := by simp))]
  exact tsum_congr fun k => integral_const_mul _ _

/-- **Ginibre Second Inequality (`G₂`) for `IsPosCos` Observables:** for `IsGinibreWeight W` and
`IsPosCos F`, `IsPosCos G`, `(∫ F W) * (∫ G W) ≤ (∫ W) * (∫ F G W)`. -/
theorem ginibre_G2_posCos {ι : Type*} [Fintype ι] {W F G : U1Torus ι → ℝ}
    (hW : IsGinibreWeight W) (hF : IsPosCos F) (hG : IsPosCos G) :
    (∫ θ : U1Torus ι, F θ * W θ ∂(μU1Torus ι)) * (∫ θ : U1Torus ι, G θ * W θ ∂(μU1Torus ι)) ≤
      (∫ θ : U1Torus ι, W θ ∂(μU1Torus ι)) * (∫ θ : U1Torus ι, F θ * G θ * W θ ∂(μU1Torus ι)) := by
  have hContW := hW.1
  have hContG := hG.continuous
  have hCosG : ∀ k : ι → ℤ,
      (∫ θ, u1TorusCos k θ * W θ ∂(μU1Torus ι)) * (∫ θ, G θ * W θ ∂(μU1Torus ι)) ≤
      (∫ θ, W θ ∂(μU1Torus ι)) * (∫ θ, u1TorusCos k θ * G θ * W θ ∂(μU1Torus ι)) := fun k => by
    rcases hG with ⟨b, hb0, hSumB, hEqG⟩
    obtain ⟨hSB1, hIntG⟩ := integral_posCos_series_mul hb0 hSumB hEqG hContW
    obtain ⟨hSB2, hIntkG⟩ := integral_posCos_series_mul (H := fun θ => u1TorusCos k θ * W θ)
      hb0 hSumB hEqG ((continuous_u1TorusCos k).mul hContW)
    have hComm : (∫ θ, u1TorusCos k θ * G θ * W θ ∂(μU1Torus ι)) =
        ∫ θ, G θ * (u1TorusCos k θ * W θ) ∂(μU1Torus ι) :=
      integral_congr_ae (Filter.Eventually.of_forall fun θ => by ring)
    rw [hComm, hIntG, hIntkG, ← tsum_mul_left, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun l => ?_) (hSB1.mul_left _) (hSB2.mul_left _)
    have hSwap : ∫ θ, u1TorusCos l θ * (u1TorusCos k θ * W θ) ∂(μU1Torus ι) =
        ∫ θ, u1TorusCos k θ * u1TorusCos l θ * W θ ∂(μU1Torus ι) :=
      integral_congr_ae (Filter.Eventually.of_forall fun θ => by ring)
    rw [hSwap]; have hkl := ginibre_G2_cos hW k l; nlinarith [hb0 l]
  rcases hF with ⟨a, ha0, hSumA, hEqF⟩
  obtain ⟨hSA1, hIntF⟩ := integral_posCos_series_mul ha0 hSumA hEqF hContW
  obtain ⟨hSA2, hIntFG⟩ := integral_posCos_series_mul (H := fun θ => G θ * W θ)
    ha0 hSumA hEqF (hContG.mul hContW)
  have hAssoc : (∫ θ, F θ * G θ * W θ ∂(μU1Torus ι)) = ∫ θ, F θ * (G θ * W θ) ∂(μU1Torus ι) :=
    integral_congr_ae (Filter.Eventually.of_forall fun θ => by ring)
  rw [hAssoc, hIntF, hIntFG, ← tsum_mul_right, ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun k => ?_) (hSA1.mul_right _) (hSA2.mul_left _)
  have hAssocK : ∫ θ, u1TorusCos k θ * (G θ * W θ) ∂(μU1Torus ι) =
      ∫ θ, u1TorusCos k θ * G θ * W θ ∂(μU1Torus ι) :=
    integral_congr_ae (Filter.Eventually.of_forall fun θ => by ring)
  rw [hAssocK]; have hk := hCosG k; nlinarith [ha0 k]

end GinibreG2

/-! ### 3. Counterexample: Nonnegative Cosine Fourier Coefficients Alone Do Not Imply `G₂` -/

/-- **Counterexample:** On `S¹ = U1Torus Unit`, `W(φ) = 1 + (2/5) cos φ + (2/5) cos 3φ` is
strictly positive everywhere and belongs to `IsPosCos`, yet strictly violates `G₂` for
`(cos φ, cos 3φ)`: `(∫ W)(∫ cos φ cos 3φ W) = 0 < 1 / 25 = (∫ cos φ W)(∫ cos 3φ W)`. -/
theorem posCos_not_sufficient_for_G2 :
    let W : U1Torus Unit → ℝ := fun θ =>
      1 + (2 / 5 : ℝ) * u1TorusCos (fun _ => 1) θ + (2 / 5 : ℝ) * u1TorusCos (fun _ => 3) θ
    (∀ θ, 0 < W θ) ∧ IsPosCos W ∧
      (∫ θ, W θ ∂(μU1Torus Unit)) *
        (∫ θ, u1TorusCos (fun _ => 1) θ * u1TorusCos (fun _ => 3) θ * W θ ∂(μU1Torus Unit)) <
      (∫ θ, u1TorusCos (fun _ => 1) θ * W θ ∂(μU1Torus Unit)) *
        (∫ θ, u1TorusCos (fun _ => 3) θ * W θ ∂(μU1Torus Unit)) := by
  intro W
  have hPos : ∀ θ : U1Torus Unit, 0 < W θ := fun θ => by
    obtain ⟨φ, hφ⟩ := QuotientAddGroup.mk_surjective (θ ())
    have hc1 : u1TorusCos (fun _ => 1) θ = Real.cos φ := by
      unfold u1TorusCos u1TorusChar
      rw [Fintype.prod_unique, ← hφ, u1Char_coe, Int.cast_one, mul_one, mul_comm, Complex.exp_ofReal_mul_I_re]
    have hc3 : u1TorusCos (fun _ => 3) θ = 4 * (Real.cos φ) ^ 3 - 3 * Real.cos φ := by
      unfold u1TorusCos u1TorusChar
      rw [Fintype.prod_unique, ← hφ, u1Char_coe,
        show Complex.I * ((3 : ℤ) : ℂ) * (φ : ℂ) = (((3 * φ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_ofReal_mul_I_re, Real.cos_three_mul]
    dsimp only [W]; rw [hc1, hc3]
    set x := Real.cos φ
    have hx : -1 ≤ x ∧ x ≤ 1 := ⟨Real.neg_one_le_cos φ, Real.cos_le_one φ⟩
    nlinarith [sq_nonneg (x - 1), sq_nonneg x,
      mul_nonneg (show 0 ≤ x + 1 by linarith) (show 0 ≤ (x - 1) ^ 2 + x ^ 2 by positivity)]
  have hPC : IsPosCos W :=
    isPosCos_add (isPosCos_add (isPosCos_const zero_le_one) (isPosCos_smul (by norm_num) (isPosCos_u1TorusCos _)))
      (isPosCos_smul (by norm_num) (isPosCos_u1TorusCos _))
  have hIntC : ∀ n : ℤ, ∫ θ : U1Torus Unit, u1TorusCos (fun _ => n) θ ∂(μU1Torus Unit) = if n = 0 then 1 else 0 := fun n => by
    rw [integral_u1TorusCos]; by_cases hn : n = 0
    · subst hn; simp; rfl
    · rw [if_neg hn, if_neg (fun h => hn (congrFun h ()))]
  have hI : ∀ g : U1Torus Unit → ℝ, Continuous g → Integrable g (μU1Torus Unit) := fun g hg =>
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hIntProd : ∀ a b : ℤ, ∫ θ : U1Torus Unit, u1TorusCos (fun _ => a) θ * u1TorusCos (fun _ => b) θ ∂(μU1Torus Unit) =
      (1 / 2 : ℝ) * (if a + b = 0 then 1 else 0) + (1 / 2 : ℝ) * (if a - b = 0 then 1 else 0) := fun a b => by
    simp_rw [u1TorusCos_mul]
    have i1 : Integrable (fun θ : U1Torus Unit => (1 / 2 : ℝ) * u1TorusCos ((fun _ => a) + (fun _ => b)) θ) (μU1Torus Unit) :=
      hI _ (continuous_const.mul (continuous_u1TorusCos _))
    have i2 : Integrable (fun θ : U1Torus Unit => (1 / 2 : ℝ) * u1TorusCos ((fun _ => a) - (fun _ => b)) θ) (μU1Torus Unit) :=
      hI _ (continuous_const.mul (continuous_u1TorusCos _))
    rw [integral_add i1 i2, integral_const_mul, integral_const_mul,
      show (fun _ : Unit => a) + (fun _ : Unit => b) = fun _ => a + b from rfl,
      show (fun _ : Unit => a) - (fun _ : Unit => b) = fun _ => a - b from rfl, hIntC, hIntC]
  have hIntLinear : ∀ a : ℤ, ∫ θ : U1Torus Unit, u1TorusCos (fun _ => a) θ * W θ ∂(μU1Torus Unit) =
      (if a = 0 then 1 else 0) +
      (2 / 5 : ℝ) * ((1 / 2 : ℝ) * (if a + 1 = 0 then 1 else 0) + (1 / 2 : ℝ) * (if a - 1 = 0 then 1 else 0)) +
      (2 / 5 : ℝ) * ((1 / 2 : ℝ) * (if a + 3 = 0 then 1 else 0) + (1 / 2 : ℝ) * (if a - 3 = 0 then 1 else 0)) := fun a => by
    have hEq : ∀ θ, u1TorusCos (fun _ => a) θ * W θ = u1TorusCos (fun _ => a) θ +
        (2 / 5 : ℝ) * (u1TorusCos (fun _ => a) θ * u1TorusCos (fun _ => 1) θ) +
        (2 / 5 : ℝ) * (u1TorusCos (fun _ => a) θ * u1TorusCos (fun _ => 3) θ) := fun θ => by dsimp only [W]; ring
    simp_rw [hEq]
    have i1 : Integrable (fun θ : U1Torus Unit => u1TorusCos (fun _ => a) θ) (μU1Torus Unit) :=
      hI _ (continuous_u1TorusCos _)
    have i2 : Integrable (fun θ : U1Torus Unit => (2 / 5 : ℝ) * (u1TorusCos (fun _ => a) θ * u1TorusCos (fun _ => 1) θ)) (μU1Torus Unit) :=
      hI _ (continuous_const.mul ((continuous_u1TorusCos _).mul (continuous_u1TorusCos _)))
    have i3 : Integrable (fun θ : U1Torus Unit => (2 / 5 : ℝ) * (u1TorusCos (fun _ => a) θ * u1TorusCos (fun _ => 3) θ)) (μU1Torus Unit) :=
      hI _ (continuous_const.mul ((continuous_u1TorusCos _).mul (continuous_u1TorusCos _)))
    have i12 : Integrable (fun θ : U1Torus Unit => u1TorusCos (fun _ => a) θ +
        (2 / 5 : ℝ) * (u1TorusCos (fun _ => a) θ * u1TorusCos (fun _ => 1) θ)) (μU1Torus Unit) := i1.add i2
    rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
      hIntC a, hIntProd a 1, hIntProd a 3]
  have hIntW : ∫ θ : U1Torus Unit, W θ ∂(μU1Torus Unit) = 1 := by
    have h := hIntLinear 0
    simp only [show (fun _ : Unit => (0 : ℤ)) = 0 from rfl, u1TorusCos_zero, one_mul] at h
    rw [h]; norm_num
  have hInt1 : ∫ θ : U1Torus Unit, u1TorusCos (fun _ => 1) θ * W θ ∂(μU1Torus Unit) = 1 / 5 := by
    rw [hIntLinear 1]; norm_num
  have hInt3 : ∫ θ : U1Torus Unit, u1TorusCos (fun _ => 3) θ * W θ ∂(μU1Torus Unit) = 1 / 5 := by
    rw [hIntLinear 3]; norm_num
  have hInt13 : ∫ θ : U1Torus Unit, u1TorusCos (fun _ => 1) θ * u1TorusCos (fun _ => 3) θ * W θ ∂(μU1Torus Unit) = 0 := by
    have hEq : ∀ θ, u1TorusCos (fun _ => 1) θ * u1TorusCos (fun _ => 3) θ * W θ =
        (1 / 2 : ℝ) * (u1TorusCos (fun _ => 4) θ * W θ) +
        (1 / 2 : ℝ) * (u1TorusCos (fun _ => -2) θ * W θ) := fun θ => by
      have hm := u1TorusCos_mul (fun _ : Unit => (1 : ℤ)) (fun _ : Unit => (3 : ℤ)) θ
      change u1TorusCos (fun _ => 1) θ * u1TorusCos (fun _ => 3) θ =
        (1 / 2 : ℝ) * u1TorusCos (fun _ => 4) θ + (1 / 2 : ℝ) * u1TorusCos (fun _ => -2) θ at hm
      linear_combination W θ * hm
    simp_rw [hEq]
    have i1 : Integrable (fun θ : U1Torus Unit => (1 / 2 : ℝ) * (u1TorusCos (fun _ => 4) θ * W θ)) (μU1Torus Unit) :=
      hI _ (continuous_const.mul ((continuous_u1TorusCos _).mul hPC.continuous))
    have i2 : Integrable (fun θ : U1Torus Unit => (1 / 2 : ℝ) * (u1TorusCos (fun _ => -2) θ * W θ)) (μU1Torus Unit) :=
      hI _ (continuous_const.mul ((continuous_u1TorusCos _).mul hPC.continuous))
    rw [integral_add i1 i2, integral_const_mul, integral_const_mul, hIntLinear 4, hIntLinear (-2)]
    norm_num
  exact ⟨hPos, hPC, by rw [hIntW, hInt13, hInt1, hInt3]; norm_num⟩

end
end SymmetryPhysics.LatticeGauge.U1Deconfinement
