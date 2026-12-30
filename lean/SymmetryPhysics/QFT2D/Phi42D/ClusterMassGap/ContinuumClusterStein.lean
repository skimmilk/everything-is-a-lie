/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterConditioning
import SymmetryPhysics.QFT2D.Phi42D.GFFAndTorus.GaussianIBP

/-!
# Coordinate Derivatives, Polynomial Growth, and Multivariate Gaussian Stein's Lemma

Provides the differential calculus and Gaussian integration-by-parts foundation for finite-dimensional
centered Gaussian measures `gaussianMeasureOfCov C hC`:

1. **Coordinate partial derivatives (`coordDeriv`):** `coordDeriv i F φ := fderiv ℝ F φ (Pi.single i 1)`,
   with product, exponential, sum, update, linear-map, and affine-map chain rules.
2. **Polynomial growth (`HasPolyBound`):** closed under algebraic operations, linear/affine maps,
   and bounded multipliers; every continuous polynomially bounded function is integrable under every
   `gaussianMeasureOfCov C hC`.
3. **Multivariate Gaussian Stein's lemma (`gaussianMeasureOfCov_stein_ibp`):** for EVERY PSD
   matrix `C` on `ι` (including degenerate matrices),
   `∫ φ, φ i * F φ ∂μ_C = ∑ j, C i j * ∫ φ, coordDeriv j F φ ∂μ_C`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Coordinate Partial Derivatives and Calculus Rules -/

/-- Coordinate partial derivative `∂_i F(φ) = DF(φ)(e_i)`. -/
def coordDeriv {ι : Type*} [DecidableEq ι] (i : ι) (F : (ι → ℝ) → ℝ) (φ : ι → ℝ) : ℝ :=
  fderiv ℝ F φ (Pi.single i (1 : ℝ))

theorem contDiff_coordDeriv {ι : Type*} [Fintype ι] [DecidableEq ι] {n : WithTop ℕ∞}
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ (n + 1) F) (i : ι) :
    ContDiff ℝ n (coordDeriv i F) :=
  (hF.fderiv_right (by simp)).clm_apply contDiff_const

theorem coordDeriv_const {ι : Type*} [DecidableEq ι] (i : ι) (c : ℝ) (φ : ι → ℝ) :
    coordDeriv i (fun _ => c) φ = 0 := by
  simp [coordDeriv]

theorem coordDeriv_eval {ι : Type*} [Fintype ι] [DecidableEq ι] (i j : ι) (φ : ι → ℝ) :
    coordDeriv i (fun ψ : ι → ℝ => ψ j) φ = if j = i then 1 else 0 := by
  unfold coordDeriv
  rw [show (fun ψ : ι → ℝ => ψ j) = (ContinuousLinearMap.proj (R := ℝ) j : (ι → ℝ) →L[ℝ] ℝ) from rfl,
    ContinuousLinearMap.fderiv]
  simp [Pi.single_apply]

theorem coordDeriv_add {ι : Type*} [Fintype ι] [DecidableEq ι] {F G : (ι → ℝ) → ℝ} {φ : ι → ℝ}
    (hF : DifferentiableAt ℝ F φ) (hG : DifferentiableAt ℝ G φ) (i : ι) :
    coordDeriv i (fun ψ => F ψ + G ψ) φ = coordDeriv i F φ + coordDeriv i G φ := by
  unfold coordDeriv; rw [fderiv_fun_add hF hG]; rfl

theorem coordDeriv_const_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {F : (ι → ℝ) → ℝ} {φ : ι → ℝ}
    (hF : DifferentiableAt ℝ F φ) (c : ℝ) (i : ι) :
    coordDeriv i (fun ψ => c * F ψ) φ = c * coordDeriv i F φ := by
  unfold coordDeriv; rw [fderiv_const_mul hF]; rfl

theorem coordDeriv_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {F G : (ι → ℝ) → ℝ} {φ : ι → ℝ}
    (hF : DifferentiableAt ℝ F φ) (hG : DifferentiableAt ℝ G φ) (i : ι) :
    coordDeriv i (fun ψ => F ψ * G ψ) φ = coordDeriv i F φ * G φ + F φ * coordDeriv i G φ := by
  unfold coordDeriv; rw [fderiv_fun_mul hF hG]; simp [smul_eq_mul, mul_comm, add_comm]

theorem coordDeriv_exp {ι : Type*} [Fintype ι] [DecidableEq ι] {g : (ι → ℝ) → ℝ} {φ : ι → ℝ}
    (hg : DifferentiableAt ℝ g φ) (i : ι) :
    coordDeriv i (fun ψ => Real.exp (g ψ)) φ = coordDeriv i g φ * Real.exp (g φ) := by
  unfold coordDeriv
  have h := ((Real.hasDerivAt_exp (g φ)).hasFDerivAt).comp φ hg.hasFDerivAt
  change fderiv ℝ (Real.exp ∘ g) φ (Pi.single i 1) = _
  rw [h.fderiv]; simp [smul_eq_mul, mul_comm]

theorem coordDeriv_finsetSum {ι α : Type*} [Fintype ι] [DecidableEq ι] (s : Finset α)
    (F : α → (ι → ℝ) → ℝ) {φ : ι → ℝ} (hF : ∀ a ∈ s, DifferentiableAt ℝ (F a) φ) (i : ι) :
    coordDeriv i (fun ψ => ∑ a ∈ s, F a ψ) φ = ∑ a ∈ s, coordDeriv i (F a) φ := by
  unfold coordDeriv; rw [fderiv_fun_sum hF]; simp

theorem fderiv_apply_eq_sum_coordDeriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} {φ : ι → ℝ} (v : ι → ℝ) :
    fderiv ℝ F φ v = ∑ i : ι, v i * coordDeriv i F φ := by
  have hv : v = ∑ i : ι, v i • (Pi.single i (1 : ℝ) : ι → ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]; rfl

theorem hasDerivAt_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : Differentiable ℝ F) (φ : ι → ℝ) (i : ι) (t : ℝ) :
    HasDerivAt (fun s : ℝ => F (Function.update φ i s)) (coordDeriv i F (Function.update φ i t)) t := by
  have hupd : (fun s : ℝ => Function.update φ i s) =
      fun s : ℝ => Function.update φ i 0 + s • (Pi.single i (1 : ℝ) : ι → ℝ) := funext fun s => by
    ext j; by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update, hj]
  have hd : HasDerivAt (fun s : ℝ => Function.update φ i s) (Pi.single i (1 : ℝ) : ι → ℝ) t := by
    rw [hupd]
    have h1 := (hasDerivAt_const t (Function.update φ i 0)).fun_add
      ((hasDerivAt_id t).smul_const (Pi.single i (1 : ℝ) : ι → ℝ))
    rw [zero_add, one_smul] at h1
    exact h1
  exact (hF (Function.update φ i t)).hasFDerivAt.comp_hasDerivAt t hd

theorem coordDeriv_comp_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : Differentiable ℝ F) (R : Matrix ι ι ℝ) (k : ι) (z : ι → ℝ) :
    coordDeriv k (fun w : ι → ℝ => F (R *ᵥ w)) z = ∑ i : ι, R i k * coordDeriv i F (R *ᵥ z) := by
  let L : (ι → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin R)
  have hc := (hF (R *ᵥ z)).hasFDerivAt.comp z (L.hasFDerivAt)
  unfold coordDeriv
  change fderiv ℝ (F ∘ R.mulVec) z (Pi.single k 1) = _
  rw [hc.fderiv]; simp only [ContinuousLinearMap.comp_apply]
  rw [fderiv_apply_eq_sum_coordDeriv]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hLk : (L (Pi.single k (1 : ℝ))) i = R i k := by simp [L, Matrix.mulVec_single]
  rw [hLk]; rfl

theorem coordDeriv_comp_smul_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : Differentiable ℝ F) (c : ℝ) (y : ι → ℝ) (j : ι) (x : ι → ℝ) :
    coordDeriv j (fun w : ι → ℝ => F (c • w + y)) x = c * coordDeriv j F (c • x + y) := by
  have hd : HasFDerivAt (fun w : ι → ℝ => c • w + y) (c • ContinuousLinearMap.id ℝ (ι → ℝ)) x := by
    have h1 := ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul c).fun_add (hasFDerivAt_const (𝕜 := ℝ) y x)
    rw [add_zero] at h1
    exact h1
  have hc := (hF (c • x + y)).hasFDerivAt.comp x hd
  unfold coordDeriv
  change fderiv ℝ (F ∘ fun w : ι → ℝ => c • w + y) x (Pi.single j 1) = _
  rw [hc.fderiv]; simp only [ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]

/-! ### 2. Polynomial Growth (`HasPolyBound`) and Gaussian Integrability -/

/-- `L¹`-type polynomial weight `1 + ∑ |φ_i|` on `ι → ℝ`. -/
def polyWeight {ι : Type*} [Fintype ι] (φ : ι → ℝ) : ℝ := 1 + ∑ i : ι, |φ i|

theorem one_le_polyWeight {ι : Type*} [Fintype ι] (φ : ι → ℝ) : 1 ≤ polyWeight φ := by
  unfold polyWeight; linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (φ i)]

theorem polyWeight_pos {ι : Type*} [Fintype ι] (φ : ι → ℝ) : 0 < polyWeight φ :=
  lt_of_lt_of_le zero_lt_one (one_le_polyWeight φ)

theorem continuous_polyWeight {ι : Type*} [Fintype ι] : Continuous (polyWeight (ι := ι)) := by
  unfold polyWeight; fun_prop

theorem polyWeight_linComb_le {ι : Type*} [Fintype ι] {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (x y : ι → ℝ) :
    polyWeight (a • x + b • y) ≤ polyWeight x + polyWeight y := by
  unfold polyWeight
  have hsum : ∑ i : ι, |(a • x + b • y) i| ≤ ∑ i : ι, |x i| + ∑ i : ι, |y i| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc |a * x i + b * y i| ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg hb0]
      _ ≤ |x i| + |y i| := add_le_add (mul_le_of_le_one_left (abs_nonneg _) ha1)
          (mul_le_of_le_one_left (abs_nonneg _) hb1)
  linarith

/-- Polynomial growth bound `|F φ| ≤ C * (1 + ∑ |φ_i|)^d`. -/
def HasPolyBound {ι : Type*} [Fintype ι] (F : (ι → ℝ) → ℝ) : Prop :=
  ∃ C ≥ 0, ∃ d : ℕ, ∀ φ : ι → ℝ, |F φ| ≤ C * (polyWeight φ) ^ d

theorem hasPolyBound_const {ι : Type*} [Fintype ι] (c : ℝ) : HasPolyBound (fun _ : ι → ℝ => c) :=
  ⟨|c|, abs_nonneg c, 0, fun _ => by simp⟩

theorem hasPolyBound_eval {ι : Type*} [Fintype ι] (i : ι) : HasPolyBound (fun φ : ι → ℝ => φ i) :=
  ⟨1, zero_le_one, 1, fun φ => by
    simp only [one_mul, pow_one, polyWeight]
    have hle : |φ i| ≤ ∑ j : ι, |φ j| :=
      Finset.single_le_sum (fun j _ => abs_nonneg (φ j)) (Finset.mem_univ i)
    linarith⟩

theorem hasPolyBound_of_bounded {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ φ : ι → ℝ, |F φ| ≤ M) : HasPolyBound F :=
  ⟨M, hM, 0, fun φ => by simpa using hbd φ⟩

theorem HasPolyBound.add {ι : Type*} [Fintype ι] {F G : (ι → ℝ) → ℝ}
    (hF : HasPolyBound F) (hG : HasPolyBound G) : HasPolyBound (fun φ => F φ + G φ) := by
  rcases hF with ⟨C₁, hC₁, d₁, h₁⟩; rcases hG with ⟨C₂, hC₂, d₂, h₂⟩
  refine ⟨C₁ + C₂, by linarith, max d₁ d₂, fun φ => ?_⟩
  have hw := one_le_polyWeight φ
  calc |F φ + G φ| ≤ |F φ| + |G φ| := abs_add_le _ _
    _ ≤ C₁ * polyWeight φ ^ d₁ + C₂ * polyWeight φ ^ d₂ := add_le_add (h₁ φ) (h₂ φ)
    _ ≤ C₁ * polyWeight φ ^ max d₁ d₂ + C₂ * polyWeight φ ^ max d₁ d₂ :=
        add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw (le_max_left _ _)) hC₁)
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hw (le_max_right _ _)) hC₂)
    _ = (C₁ + C₂) * polyWeight φ ^ max d₁ d₂ := by ring

theorem HasPolyBound.mul {ι : Type*} [Fintype ι] {F G : (ι → ℝ) → ℝ}
    (hF : HasPolyBound F) (hG : HasPolyBound G) : HasPolyBound (fun φ => F φ * G φ) := by
  rcases hF with ⟨C₁, hC₁, d₁, h₁⟩; rcases hG with ⟨C₂, hC₂, d₂, h₂⟩
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, d₁ + d₂, fun φ => ?_⟩
  rw [abs_mul, pow_add]
  calc |F φ| * |G φ| ≤ (C₁ * polyWeight φ ^ d₁) * (C₂ * polyWeight φ ^ d₂) :=
        mul_le_mul (h₁ φ) (h₂ φ) (abs_nonneg _) (mul_nonneg hC₁ (pow_nonneg (polyWeight_pos φ).le _))
    _ = C₁ * C₂ * (polyWeight φ ^ d₁ * polyWeight φ ^ d₂) := by ring

theorem HasPolyBound.const_mul {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ℝ}
    (hF : HasPolyBound F) (c : ℝ) : HasPolyBound (fun φ => c * F φ) :=
  (hasPolyBound_const c).mul hF

theorem HasPolyBound.finsetSum {ι α : Type*} [Fintype ι] (s : Finset α)
    {F : α → (ι → ℝ) → ℝ} (hF : ∀ a ∈ s, HasPolyBound (F a)) :
    HasPolyBound (fun φ => ∑ a ∈ s, F a φ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasPolyBound_const (0 : ℝ)
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))

theorem HasPolyBound.finsetProd {ι α : Type*} [Fintype ι] (s : Finset α)
    {F : α → (ι → ℝ) → ℝ} (hF : ∀ a ∈ s, HasPolyBound (F a)) :
    HasPolyBound (fun φ => ∏ a ∈ s, F a φ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasPolyBound_const (1 : ℝ)
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).mul (ih fun b hb => hF b (Finset.mem_insert_of_mem hb))

theorem HasPolyBound.comp_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : HasPolyBound F) (R : Matrix ι ι ℝ) :
    HasPolyBound (fun z : ι → ℝ => F (R *ᵥ z)) := by
  rcases hF with ⟨C, hC, d, hbd⟩
  let B : ℝ := 1 + ∑ i : ι, ∑ j : ι, |R i j|
  have hB : 1 ≤ B := by
    dsimp only [B]; linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => abs_nonneg (R i j)]
  refine ⟨C * B ^ d, by positivity, d, fun z => ?_⟩
  have hpw : polyWeight (R *ᵥ z) ≤ B * polyWeight z := by
    unfold polyWeight
    have hsum : ∑ i : ι, |(R *ᵥ z) i| ≤ (∑ i : ι, ∑ j : ι, |R i j|) * ∑ j : ι, |z j| := by
      calc ∑ i : ι, |(R *ᵥ z) i| ≤ ∑ i : ι, ∑ j : ι, |R i j| * |z j| :=
            Finset.sum_le_sum fun i _ => by
              simpa only [Matrix.mulVec, dotProduct, abs_mul] using
                Finset.abs_sum_le_sum_abs (fun j : ι => R i j * z j) Finset.univ
        _ ≤ ∑ i : ι, (∑ j : ι, |R i j|) * ∑ j : ι, |z j| :=
            Finset.sum_le_sum fun i _ => by
              rw [Finset.sum_mul]
              exact Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun k _ => abs_nonneg (z k)) (Finset.mem_univ j))
                  (abs_nonneg _)
        _ = (∑ i : ι, ∑ j : ι, |R i j|) * ∑ j : ι, |z j| := (Finset.sum_mul _ _ _).symm
    have hsz : 0 ≤ ∑ j : ι, |z j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    have hR : 0 ≤ ∑ i : ι, ∑ j : ι, |R i j| :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
    dsimp only [B]; nlinarith
  calc |F (R *ᵥ z)| ≤ C * polyWeight (R *ᵥ z) ^ d := hbd (R *ᵥ z)
    _ ≤ C * (B * polyWeight z) ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (polyWeight_pos _).le hpw d) hC
    _ = C * B ^ d * polyWeight z ^ d := by rw [mul_pow]; ring

theorem HasPolyBound.comp_smul_add {ι : Type*} [Fintype ι]
    {F : (ι → ℝ) → ℝ} (hF : HasPolyBound F) (c : ℝ) (y : ι → ℝ) :
    HasPolyBound (fun x : ι → ℝ => F (c • x + y)) := by
  rcases hF with ⟨C, hC, d, hbd⟩
  let K : ℝ := max (|c|) (polyWeight y)
  have hK : 1 ≤ K := le_trans (one_le_polyWeight y) (le_max_right _ _)
  refine ⟨C * K ^ d, by positivity, d, fun x => ?_⟩
  have hpw : polyWeight (c • x + y) ≤ K * polyWeight x := by
    unfold polyWeight
    have hsum : ∑ i : ι, |(c • x + y) i| ≤ |c| * (∑ i : ι, |x i|) + ∑ i : ι, |y i| := by
      calc ∑ i : ι, |(c • x + y) i| ≤ ∑ i : ι, (|c| * |x i| + |y i|) :=
            Finset.sum_le_sum fun i _ => by
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              exact (abs_add_le (c * x i) (y i)).trans_eq (by rw [abs_mul])
        _ = |c| * (∑ i : ι, |x i|) + ∑ i : ι, |y i| := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hsx : 0 ≤ ∑ i : ι, |x i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    have h1 : |c| ≤ K := le_max_left (|c|) (polyWeight y)
    have h2 : 1 + ∑ i : ι, |y i| ≤ K := le_max_right (|c|) (polyWeight y)
    nlinarith
  calc |F (c • x + y)| ≤ C * polyWeight (c • x + y) ^ d := hbd _
    _ ≤ C * (K * polyWeight x) ^ d :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (polyWeight_pos _).le hpw d) hC
    _ = C * K ^ d * polyWeight x ^ d := by rw [mul_pow]; ring

/-- Elementary sum-power inequality for all `d : ℕ` (including `d = 0` and `s = ∅`). -/
private lemma finset_sum_pow_le {α : Type*} (s : Finset α) (f : α → ℝ) (hf : ∀ a ∈ s, 0 ≤ f a) (d : ℕ) :
    (∑ a ∈ s, f a) ^ d ≤ 1 + (s.card : ℝ) ^ d * ∑ a ∈ s, f a ^ d := by
  by_cases hs : s.Nonempty
  · obtain ⟨m, hm, hmax⟩ := s.exists_max_image f hs
    have hsum_le : ∑ a ∈ s, f a ≤ (s.card : ℝ) * f m := by
      calc ∑ a ∈ s, f a ≤ ∑ _a ∈ s, f m := Finset.sum_le_sum hmax
        _ = (s.card : ℝ) * f m := by simp
    have hpow_le : f m ^ d ≤ ∑ a ∈ s, f a ^ d :=
      Finset.single_le_sum (fun a ha => pow_nonneg (hf a ha) d) hm
    have h1 : (∑ a ∈ s, f a) ^ d ≤ (s.card : ℝ) ^ d * ∑ a ∈ s, f a ^ d :=
      calc (∑ a ∈ s, f a) ^ d ≤ ((s.card : ℝ) * f m) ^ d := pow_le_pow_left₀ (Finset.sum_nonneg hf) hsum_le d
        _ = (s.card : ℝ) ^ d * f m ^ d := mul_pow _ _ _
        _ ≤ (s.card : ℝ) ^ d * ∑ a ∈ s, f a ^ d := mul_le_mul_of_nonneg_left hpow_le (by positivity)
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]; simp only [Finset.sum_empty, Finset.card_empty,
      Nat.cast_zero, mul_zero, add_zero]
    cases d <;> simp

theorem integrable_polyWeight_pow_gaussianMeasureOfCov {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) (hC : C.PosSemidef) (d : ℕ) :
    Integrable (fun φ : ι → ℝ => (polyWeight φ) ^ d) (gaussianMeasureOfCov C hC) := by
  have hcoord : ∀ i : ι, Integrable (fun φ : ι → ℝ => |φ i| ^ d) (gaussianMeasureOfCov C hC) := fun i => by
    have hlaw := gaussianMeasureOfCov_eval_law C hC i
    have hint1 : Integrable (fun x : ℝ => |x| ^ d) (gaussianReal 0 (C i i).toNNReal) := by
      have hi := integrable_pow_gaussianReal_all (C i i).toNNReal d
      exact hi.norm.congr (Eventually.of_forall fun x => by simp [Real.norm_eq_abs])
    exact (integrable_map_measure (continuous_abs.pow d).aestronglyMeasurable
      (measurable_pi_apply i).aemeasurable).mp (hlaw.symm ▸ hint1)
  have hdom : Integrable (fun φ : ι → ℝ => (2 : ℝ) ^ d * (2 + (Fintype.card ι : ℝ) ^ d * ∑ i : ι, |φ i| ^ d))
      (gaussianMeasureOfCov C hC) :=
    ((integrable_const (2 : ℝ)).add ((integrable_finsetSum Finset.univ fun i _ => hcoord i).const_mul _)).const_mul _
  refine hdom.mono' (continuous_polyWeight.pow d).aestronglyMeasurable (Eventually.of_forall fun φ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (polyWeight_pos φ).le d)]
  have h1 : (polyWeight φ) ^ d ≤ (2 : ℝ) ^ d * (1 + (∑ i : ι, |φ i|) ^ d) := by
    have hs : 0 ≤ ∑ i : ι, |φ i| := Finset.sum_nonneg fun i _ => abs_nonneg _
    have hle1 : (1 : ℝ) + ∑ i : ι, |φ i| ≤ 2 * max 1 (∑ i : ι, |φ i|) := by
      have hml := le_max_left (1 : ℝ) (∑ i : ι, |φ i|)
      have hmr := le_max_right (1 : ℝ) (∑ i : ι, |φ i|)
      linarith
    have h2 : (1 + ∑ i : ι, |φ i|) ^ d ≤ (2 * max 1 (∑ i : ι, |φ i|)) ^ d :=
      pow_le_pow_left₀ (by linarith) hle1 d
    rw [mul_pow] at h2
    have hmax : (max (1 : ℝ) (∑ i : ι, |φ i|)) ^ d ≤ 1 + (∑ i : ι, |φ i|) ^ d := by
      rcases le_total (1 : ℝ) (∑ i : ι, |φ i|) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h, one_pow]; linarith [pow_nonneg hs d]
    exact h2.trans (mul_le_mul_of_nonneg_left hmax (by positivity))
  have h2 := finset_sum_pow_le Finset.univ (fun i : ι => |φ i|) (fun i _ => abs_nonneg _) d
  simp only [Finset.card_univ] at h2
  exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

theorem HasPolyBound.integrable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hcont : Continuous F) (hF : HasPolyBound F)
    (C : Matrix ι ι ℝ) (hC : C.PosSemidef) :
    Integrable F (gaussianMeasureOfCov C hC) := by
  rcases hF with ⟨K, hK, d, hbd⟩
  exact ((integrable_polyWeight_pow_gaussianMeasureOfCov C hC d).const_mul K).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun φ => by simpa [Real.norm_eq_abs] using hbd φ)

/-! ### 3. Multivariate Gaussian Stein's Lemma -/

theorem stdGaussianPi_eq_gaussianMeasureOfCov_one (ι : Type*) [Fintype ι] [DecidableEq ι] :
    stdGaussianPi ι = gaussianMeasureOfCov (1 : Matrix ι ι ℝ) Matrix.PosSemidef.one := by
  refine measure_pi_ext_of_exp_I fun a => ?_
  rw [gaussianMeasureOfCov_integral_exp_I]
  have hprod : (fun z : ι → ℝ => Complex.exp (((∑ i : ι, a i * z i : ℝ) : ℂ) * Complex.I)) =
      fun z => ∏ i : ι, Complex.exp (((a i * z i : ℝ) : ℂ) * Complex.I) := funext fun z => by
    rw [← Complex.exp_sum]; congr 1; push_cast; rw [Finset.sum_mul]
  rw [stdGaussianPi, hprod, integral_fintype_prod_eq_prod (E := fun _ : ι => ℝ)
    (f := fun i x => Complex.exp (((a i * x : ℝ) : ℂ) * Complex.I))]
  have h1i : ∀ i : ι, ∫ x, Complex.exp (((a i * x : ℝ) : ℂ) * Complex.I) ∂gaussianReal 0 1 =
      Complex.exp (-((a i) ^ 2 : ℂ) / 2) := fun i => by
    have hcf := charFun_gaussianReal (μ := (0 : ℝ)) (v := 1) (a i)
    rw [charFun_apply_real] at hcf; simpa [mul_comm, neg_div] using hcf
  simp_rw [h1i, ← Complex.exp_sum]; congr 1
  rw [← Finset.sum_div, Finset.sum_neg_distrib, Matrix.one_mulVec]
  simp only [dotProduct, sq, Complex.ofReal_sum, Complex.ofReal_mul]

/-- Standard Gaussian product Stein's lemma on `stdGaussianPi ι`. -/
theorem stdGaussianPi_stein_ibp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 1 F) (hFb : HasPolyBound F)
    (k : ι) (hF'b : HasPolyBound (coordDeriv k F)) :
    ∫ z, z k * F z ∂stdGaussianPi ι = ∫ z, coordDeriv k F z ∂stdGaussianPi ι := by
  have hstd_eq := stdGaussianPi_eq_gaussianMeasureOfCov_one ι
  let split : (ι → ℝ) → ℝ × ({j // j ≠ k} → ℝ) := fun z => (z k, fun j => z j.1)
  let patch : ℝ × ({j // j ≠ k} → ℝ) → (ι → ℝ) := fun p i =>
    if hi : i = k then p.1 else p.2 ⟨i, hi⟩
  have hsplit_m : Measurable split :=
    (measurable_pi_apply k).prodMk (measurable_pi_lambda _ fun j => measurable_pi_apply j.1)
  have hpatch_m : Measurable patch := measurable_pi_lambda _ fun i => by
    dsimp only [patch]; split_ifs with hi
    · exact measurable_fst
    · exact (measurable_pi_apply (⟨i, hi⟩ : {j // j ≠ k})).comp measurable_snd
  have hpatch_split : ∀ z, patch (split z) = z := fun z => funext fun i => by
    dsimp only [patch, split]; split_ifs with hi
    · subst hi; rfl
    · rfl
  have hpatch_upd : ∀ (x : ℝ) (y : {j // j ≠ k} → ℝ),
      patch (x, y) = Function.update (patch (0, y)) k x := fun x y => funext fun i => by
    dsimp only [patch]; split_ifs with hi
    · subst hi; simp
    · simp [Function.update, hi]
  let μrest : Measure ({j // j ≠ k} → ℝ) := Measure.pi fun _ : {j // j ≠ k} => gaussianReal 0 1
  have : IsProbabilityMeasure μrest := Measure.pi.instIsProbabilityMeasure _
  have hmap_split : (stdGaussianPi ι).map split = (gaussianReal 0 1).prod μrest := by
    let e : (ι → ℝ) ≃ᵐ (ℝ × ({j // j ≠ k} → ℝ)) :=
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (fun j => j = k)).trans
        ((MeasurableEquiv.piUnique (fun _ : {j // j = k} => ℝ)).prodCongr (MeasurableEquiv.refl _))
    have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : ι => gaussianReal 0 1) (fun j => j = k)
    have hmp2 : MeasurePreserving (MeasurableEquiv.piUnique (fun _ : {j // j = k} => ℝ))
        (Measure.pi fun _ : {j // j = k} => gaussianReal 0 1) (gaussianReal 0 1) :=
      measurePreserving_piUnique (fun _ : {j // j = k} => gaussianReal 0 1)
    have hpi_eq : (@Measure.pi {j // j = k} (fun _ => ℝ) (Subtype.fintype (fun j => j = k))
          (fun _ => Real.measurableSpace) (fun _ => gaussianReal 0 1)) =
        (@Measure.pi {j // j = k} (fun _ => ℝ) (Fintype.subtypeEq k)
          (fun _ => Real.measurableSpace) (fun _ => gaussianReal 0 1)) := by
      congr 1; exact Subsingleton.elim _ _
    have hcomb := (hmp2.prod (MeasurePreserving.id μrest)).comp (by rwa [hpi_eq] at hmp)
    have heq_f : (fun z : ι → ℝ => e z) = split := funext fun z => by
      ext
      · change z (⟨k, rfl⟩ : {j // j = k}).1 = z k; rfl
      · rfl
    rw [← heq_f]; exact hcomb.map_eq
  have hI1 : Integrable (fun z => z k * F z) (stdGaussianPi ι) := by
    rw [hstd_eq]
    exact ((hasPolyBound_eval k).mul hFb).integrable ((continuous_apply k).mul hF.continuous) _ _
  have hI2 : Integrable (coordDeriv k F) (stdGaussianPi ι) := by
    rw [hstd_eq]
    exact hF'b.integrable (contDiff_coordDeriv (n := 0) hF k).continuous _ _
  have hI1p : Integrable (fun p : ℝ × ({j // j ≠ k} → ℝ) => p.1 * F (patch p)) ((gaussianReal 0 1).prod μrest) := by
    rw [← hmap_split, integrable_map_measure (g := fun p : ℝ × ({j // j ≠ k} → ℝ) => p.1 * F (patch p))
      (measurable_fst.mul (hF.continuous.measurable.comp hpatch_m)).aestronglyMeasurable
      hsplit_m.aemeasurable]
    exact hI1.congr (Eventually.of_forall fun z => by simp [split, hpatch_split])
  have hI2p : Integrable (fun p : ℝ × ({j // j ≠ k} → ℝ) => coordDeriv k F (patch p)) ((gaussianReal 0 1).prod μrest) := by
    rw [← hmap_split, integrable_map_measure (g := fun p : ℝ × ({j // j ≠ k} → ℝ) => coordDeriv k F (patch p))
      ((contDiff_coordDeriv (n := 0) hF k).continuous.measurable.comp hpatch_m).aestronglyMeasurable
      hsplit_m.aemeasurable]
    exact hI2.congr (Eventually.of_forall fun z => by simp [split, hpatch_split])
  have hLHS : ∫ z, z k * F z ∂stdGaussianPi ι =
      ∫ y, (∫ x, x * F (patch (x, y)) ∂gaussianReal 0 1) ∂μrest := by
    calc ∫ z, z k * F z ∂stdGaussianPi ι
        = ∫ z, (fun p : ℝ × ({j // j ≠ k} → ℝ) => p.1 * F (patch p)) (split z) ∂stdGaussianPi ι :=
            integral_congr_ae (Eventually.of_forall fun z => by simp [split, hpatch_split])
      _ = ∫ p, p.1 * F (patch p) ∂((stdGaussianPi ι).map split) :=
            (integral_map (f := fun p : ℝ × ({j // j ≠ k} → ℝ) => p.1 * F (patch p)) hsplit_m.aemeasurable
              (measurable_fst.mul (hF.continuous.measurable.comp hpatch_m)).aestronglyMeasurable).symm
      _ = ∫ y, (∫ x, x * F (patch (x, y)) ∂gaussianReal 0 1) ∂μrest := by
            rw [hmap_split]; exact integral_prod_symm _ hI1p
  have hRHS : ∫ z, coordDeriv k F z ∂stdGaussianPi ι =
      ∫ y, (∫ x, coordDeriv k F (patch (x, y)) ∂gaussianReal 0 1) ∂μrest := by
    calc ∫ z, coordDeriv k F z ∂stdGaussianPi ι
        = ∫ z, (fun p : ℝ × ({j // j ≠ k} → ℝ) => coordDeriv k F (patch p)) (split z) ∂stdGaussianPi ι :=
            integral_congr_ae (Eventually.of_forall fun z => by simp [split, hpatch_split])
      _ = ∫ p, coordDeriv k F (patch p) ∂((stdGaussianPi ι).map split) :=
            (integral_map (f := fun p : ℝ × ({j // j ≠ k} → ℝ) => coordDeriv k F (patch p)) hsplit_m.aemeasurable
              ((contDiff_coordDeriv (n := 0) hF k).continuous.measurable.comp hpatch_m).aestronglyMeasurable).symm
      _ = ∫ y, (∫ x, coordDeriv k F (patch (x, y)) ∂gaussianReal 0 1) ∂μrest := by
            rw [hmap_split]; exact integral_prod_symm _ hI2p
  rw [hLHS, hRHS]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  let z₀ := patch (0, y)
  rcases hFb with ⟨C₁, hC₁, d₁, hbd₁⟩
  rcases hF'b with ⟨C₂, hC₂, d₂, hbd₂⟩
  let w₀ : ℝ := polyWeight z₀
  let K : ℝ := max C₁ C₂ * w₀ ^ max d₁ d₂
  have hK : 0 ≤ K := mul_nonneg (le_trans hC₁ (le_max_left _ _)) (pow_nonneg (polyWeight_pos z₀).le _)
  have hpw_upd : ∀ x : ℝ, polyWeight (Function.update z₀ k x) ≤ w₀ * (1 + |x|) := fun x => by
    unfold polyWeight
    have hsum : ∑ i : ι, |Function.update z₀ k x i| ≤ |x| + ∑ i : ι, |z₀ i| := by
      have h1 : ∀ i : ι, |Function.update z₀ k x i| ≤ (if i = k then |x| else 0) + |z₀ i| := fun i => by
        by_cases hi : i = k
        · subst hi; simp [z₀, patch]
        · simp [Function.update, hi]
      calc ∑ i : ι, |Function.update z₀ k x i| ≤ ∑ i : ι, ((if i = k then |x| else 0) + |z₀ i|) :=
            Finset.sum_le_sum fun i _ => h1 i
        _ = |x| + ∑ i : ι, |z₀ i| := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq']; simp
    dsimp only [w₀, polyWeight]
    nlinarith [abs_nonneg x, Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (z₀ i)]
  have hupd_cont : Continuous (fun x : ℝ => Function.update z₀ k x) :=
    continuous_pi fun i => by
      by_cases hi : i = k
      · subst hi; simp only [Function.update_self]; exact continuous_id
      · simp only [Function.update_of_ne hi]; exact continuous_const
  have h1d := gaussianReal_stein_ibp (v := 1) one_ne_zero
    (H := fun x => F (Function.update z₀ k x)) (H' := fun x => coordDeriv k F (Function.update z₀ k x))
    (hasDerivAt_update (hF.differentiable (by decide)) z₀ k)
    ((contDiff_coordDeriv (n := 0) hF k).continuous.comp hupd_cont)
    hK (d := max d₁ d₂)
    (fun x => (hbd₁ _).trans (by
      have h1 : C₁ * polyWeight (Function.update z₀ k x) ^ d₁ ≤
          max C₁ C₂ * (w₀ * (1 + |x|)) ^ max d₁ d₂ :=
        mul_le_mul (le_max_left _ _) ((pow_le_pow_right₀ (one_le_polyWeight _) (le_max_left _ _)).trans
          (pow_le_pow_left₀ (polyWeight_pos _).le (hpw_upd x) _)) (pow_nonneg (polyWeight_pos _).le _)
          (le_trans hC₁ (le_max_left _ _))
      rwa [mul_pow, ← mul_assoc] at h1))
    (fun x => (hbd₂ _).trans (by
      have h1 : C₂ * polyWeight (Function.update z₀ k x) ^ d₂ ≤
          max C₁ C₂ * (w₀ * (1 + |x|)) ^ max d₁ d₂ :=
        mul_le_mul (le_max_right _ _) ((pow_le_pow_right₀ (one_le_polyWeight _) (le_max_right _ _)).trans
          (pow_le_pow_left₀ (polyWeight_pos _).le (hpw_upd x) _)) (pow_nonneg (polyWeight_pos _).le _)
          (le_trans hC₂ (le_max_right _ _))
      rwa [mul_pow, ← mul_assoc] at h1))
  simpa only [z₀, ← hpatch_upd, NNReal.coe_one, one_mul] using h1d

/-- **Multivariate Gaussian Stein's Lemma (`gaussianMeasureOfCov_stein_ibp`):**
for EVERY PSD matrix `C` on `ι` (even degenerate!), `i : ι`, and `F ∈ C¹` with polynomially bounded
`F` and `coordDeriv j F`:
`∫ φ, φ i * F φ ∂μ_C = ∑ j : ι, C i j * ∫ φ, coordDeriv j F φ ∂μ_C`. -/
theorem gaussianMeasureOfCov_stein_ibp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) (hC : C.PosSemidef) {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 1 F)
    (hFb : HasPolyBound F) (hF'b : ∀ j : ι, HasPolyBound (coordDeriv j F)) (i : ι) :
    ∫ φ, φ i * F φ ∂gaussianMeasureOfCov C hC =
      ∑ j : ι, C i j * ∫ φ, coordDeriv j F φ ∂gaussianMeasureOfCov C hC := by
  let R := covSqrt C hC
  have hRm : Measurable (fun z : ι → ℝ => R *ᵥ z) := by fun_prop
  have hRc : ContDiff ℝ 1 (fun z : ι → ℝ => R *ᵥ z) :=
    (LinearMap.toContinuousLinearMap (Matrix.mulVecLin R)).contDiff
  have hG : ContDiff ℝ 1 (fun z : ι → ℝ => F (R *ᵥ z)) := hF.comp hRc
  have hGb : HasPolyBound (fun z : ι → ℝ => F (R *ᵥ z)) := hFb.comp_mulVec R
  have hG'b : ∀ k : ι, HasPolyBound (coordDeriv k (fun z : ι → ℝ => F (R *ᵥ z))) := fun k => by
    rw [show coordDeriv k (fun z : ι → ℝ => F (R *ᵥ z)) = fun z => ∑ j : ι, R j k * coordDeriv j F (R *ᵥ z) from
      funext fun z => coordDeriv_comp_mulVec (hF.differentiable (by decide)) R k z]
    exact HasPolyBound.finsetSum Finset.univ fun j _ => ((hF'b j).comp_mulVec R).const_mul (R j k)
  have hstd_eq := stdGaussianPi_eq_gaussianMeasureOfCov_one ι
  have hInt_zk : ∀ k : ι, Integrable (fun z : ι → ℝ => R i k * (z k * F (R *ᵥ z))) (stdGaussianPi ι) := fun k => by
    rw [hstd_eq]
    exact (((hasPolyBound_eval k).mul hGb).const_mul (R i k)).integrable
      (continuous_const.mul ((continuous_apply k).mul hG.continuous)) _ _
  have hInt_j : ∀ j : ι, Integrable (fun z : ι → ℝ => coordDeriv j F (R *ᵥ z)) (stdGaussianPi ι) := fun j => by
    rw [hstd_eq]
    exact ((hF'b j).comp_mulVec R).integrable
      ((contDiff_coordDeriv (n := 0) hF j).continuous.comp (by fun_prop)) _ _
  rw [gaussianMeasureOfCov,
    integral_map (f := fun φ : ι → ℝ => φ i * F φ) hRm.aemeasurable
      ((continuous_apply i).mul hF.continuous).aestronglyMeasurable]
  have hexp : (fun z : ι → ℝ => (R *ᵥ z) i * F (R *ᵥ z)) =
      fun z => ∑ k : ι, R i k * (z k * F (R *ᵥ z)) := funext fun z => by
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
  rw [hexp, integral_finsetSum Finset.univ fun k _ => hInt_zk k]
  have hstep : ∀ k : ι, ∫ z, R i k * (z k * F (R *ᵥ z)) ∂stdGaussianPi ι =
      ∑ j : ι, R i k * R j k * ∫ z, coordDeriv j F (R *ᵥ z) ∂stdGaussianPi ι := fun k => by
    rw [integral_const_mul, stdGaussianPi_stein_ibp hG hGb k (hG'b k)]
    simp_rw [coordDeriv_comp_mulVec (hF.differentiable (by decide)) R k]
    rw [integral_finsetSum Finset.univ fun j _ => (hInt_j j).const_mul (R j k), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_; rw [integral_const_mul]; ring
  simp_rw [hstep]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul]
  change (∑ k : ι, R i k * R j k) * ∫ z, coordDeriv j F (R *ᵥ z) ∂stdGaussianPi ι =
    C i j * ∫ φ, coordDeriv j F φ ∂gaussianMeasureOfCov C hC
  have hmap_j : ∫ φ, coordDeriv j F φ ∂gaussianMeasureOfCov C hC =
      ∫ z, coordDeriv j F (R *ᵥ z) ∂stdGaussianPi ι := by
    unfold gaussianMeasureOfCov
    exact integral_map hRm.aemeasurable (contDiff_coordDeriv (n := 0) hF j).continuous.aestronglyMeasurable
  rw [hmap_j]
  congr 1
  have hRRT := congrFun (congrFun (covSqrt_mul_transpose C hC) i) j
  simpa [R, Matrix.mul_apply, Matrix.transpose_apply] using hRRT

end

end SymmetryPhysics.QFT2D.Phi42D
