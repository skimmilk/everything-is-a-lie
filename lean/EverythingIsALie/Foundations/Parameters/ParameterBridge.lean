/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Parameters.Parameter
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Companion Bridge for Output-Side Parameter Dimension

General primitives extending `EverythingIsALie.Foundations.Parameter`:
1. Physical-domain parameter counts (`paramsOn`, `predictionsOn`) and `DifferentiableOn`
   factorization / regular-zero bounds (`paramsOn_le_of_factorOn`, `paramsOn_le_of_regular_zeros`).
2. `Matrix.rank` ↔ `paramsOn` bridge (`matrix_rank_le_paramsOn`) and nonzero `k × k` minor
   surjectivity (`clm_range_eq_top_of_right_submatrix_det_ne_zero`,
   `fderiv_range_eq_top_of_partial_det_ne_zero`).
3. Exact IFT sandwich on one fixed outcome set `S`
   (`paramDim_eq_sub_of_regular_zeros_and_proj_nhds`,
   `paramDim_and_volume_of_regular_zeros_and_proj_nhds`).
4. Product upper bound (`paramDim_prod_le`) for multi-sector contrasts.
5. Finite-precision Occam volume-fraction scaling `O((ε / Δ)^{n - r})` on coordinate cubes
   (`volume_closedBall_obs`, `cube_covered_by_subcubes`, `volume_thickening_lipschitz_cube_le`,
   `occam_box_fraction_le_pow_codim`, `finite_menu_occam_box_fraction_le`, and `gut b`).
6. Typed tested-vs-future prediction split on `Obs (m + k)` (`testedProj`, `futureProj`,
   `testedParamsOn`, `testedPredictionsOn`, `futurePredictionsOn`, and exact decomposition).
-/

open MeasureTheory Set Filter Topology
open scoped Matrix

namespace EverythingIsALie.Foundations.Parameters
variable {n : ℕ}

/-! ## 1. Physical-domain parameter dimension (`paramsOn`, `predictionsOn`) -/

/-- Parameter dimension of a theory `f` restricted to its physical domain `D`. -/
noncomputable def paramsOn {α : Type*} (f : α → Obs n) (D : Set α) : ℕ :=
  paramDim (f '' D)

/-- Number of predictions of a theory `f` restricted to its physical domain `D`. -/
noncomputable def predictionsOn {α : Type*} (f : α → Obs n) (D : Set α) : ℕ :=
  n - paramsOn f D

/-- Partial-domain factorization bound (handles rational maps with poles outside `s`). -/
theorem paramsOn_le_of_factorOn {α : Type*} {r : ℕ} {D : Set α} {s : Set (Fin r → ℝ)}
    (g : (Fin r → ℝ) → Obs n) (hg : DifferentiableOn ℝ g s)
    (h : α → (Fin r → ℝ)) (hD : Set.MapsTo h D s) :
    paramsOn (g ∘ h) D ≤ r := by
  refine paramDim_le_of_sweptBy ⟨Unit, inferInstance, fun _ => s, fun _ => g, fun _ => hg, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact mem_iUnion.2 ⟨(), h x, hD hx, rfl⟩

theorem predictionsOn_ge_of_factorOn {α : Type*} {r : ℕ} {D : Set α} {s : Set (Fin r → ℝ)}
    (g : (Fin r → ℝ) → Obs n) (hg : DifferentiableOn ℝ g s)
    (h : α → (Fin r → ℝ)) (hD : Set.MapsTo h D s) :
    n - r ≤ predictionsOn (g ∘ h) D := by
  have := paramsOn_le_of_factorOn g hg h hD
  unfold predictionsOn; omega

theorem volume_image_eq_zero_of_predictionsOn_pos {α : Type*} {f : α → Obs n} {D : Set α}
    (h : 0 < predictionsOn f D) : MeasureTheory.volume (f '' D) = 0 :=
  volume_eq_zero_of_paramDim_lt (by unfold predictionsOn paramsOn at h; omega)

theorem paramsOn_le_of_regular_zeros {α : Type*} {k : ℕ} {f : α → Obs n} {D : Set α}
    {F : Obs n → (Fin k → ℝ)} (hF : ContDiff ℝ 1 F)
    (hD0 : ∀ x ∈ D, F (f x) = 0)
    (hreg : ∀ x ∈ D, (fderiv ℝ F (f x)).range = ⊤) :
    paramsOn f D ≤ n - k :=
  paramDim_le_of_regular_zeros (f '' D) hF
    (by rintro _ ⟨x, hx, rfl⟩; exact hD0 x hx)
    (by rintro _ ⟨x, hx, rfl⟩; exact hreg x hx)

theorem predictionsOn_ge_of_regular_zeros {α : Type*} {k : ℕ} (hk : k ≤ n)
    {f : α → Obs n} {D : Set α} {F : Obs n → (Fin k → ℝ)} (hF : ContDiff ℝ 1 F)
    (hD0 : ∀ x ∈ D, F (f x) = 0)
    (hreg : ∀ x ∈ D, (fderiv ℝ F (f x)).range = ⊤) :
    k ≤ predictionsOn f D := by
  have := paramsOn_le_of_regular_zeros hF hD0 hreg
  unfold predictionsOn; omega

/-! ## 2. `Matrix.rank` bridge and nonzero-minor surjectivity -/

theorem matrix_rank_eq_finrank_range_mulVecLin {m p : ℕ} (J : Matrix (Fin m) (Fin p) ℝ) :
    Matrix.rank J = Module.finrank ℝ (LinearMap.range (Matrix.mulVecLin J)) := rfl

theorem matrix_rank_le_paramsOn {p : ℕ} {f : (Fin p → ℝ) → Obs n}
    {J : Matrix (Fin n) (Fin p) ℝ} {x : Fin p → ℝ} {D : Set (Fin p → ℝ)}
    (hf : HasStrictFDerivAt f (LinearMap.toContinuousLinearMap (Matrix.mulVecLin J)) x)
    (hD : D ∈ 𝓝 x) :
    Matrix.rank J ≤ paramsOn f D := by
  have h := finrank_range_le_paramDim hf hD
  have heq : LinearMap.range ((LinearMap.toContinuousLinearMap (Matrix.mulVecLin J) :
      (Fin p → ℝ) →L[ℝ] Obs n) : (Fin p → ℝ) →ₗ[ℝ] Obs n) = LinearMap.range (Matrix.mulVecLin J) :=
    rfl
  rw [heq] at h
  exact h

theorem predictionsOn_le_sub_matrix_rank {p : ℕ} {f : (Fin p → ℝ) → Obs n}
    {J : Matrix (Fin n) (Fin p) ℝ} {x : Fin p → ℝ} {D : Set (Fin p → ℝ)}
    (hf : HasStrictFDerivAt f (LinearMap.toContinuousLinearMap (Matrix.mulVecLin J)) x)
    (hD : D ∈ 𝓝 x) :
    predictionsOn f D ≤ n - Matrix.rank J := by
  have := matrix_rank_le_paramsOn hf hD
  unfold predictionsOn; omega

/-- A continuous linear map `L : Obs n →L[ℝ] (Fin k → ℝ)` is surjective whenever some `k × k`
column submatrix `i, j ↦ L (e_{cols j}) i` has nonzero determinant. -/
theorem clm_range_eq_top_of_right_submatrix_det_ne_zero {k : ℕ}
    (L : Obs n →L[ℝ] (Fin k → ℝ)) (cols : Fin k → Fin n)
    (hdet : (Matrix.of fun i j : Fin k => L (Pi.single (cols j) 1) i).det ≠ 0) :
    LinearMap.range (L : Obs n →ₗ[ℝ] (Fin k → ℝ)) = ⊤ := by
  rw [LinearMap.range_eq_top]
  intro w
  set A : Matrix (Fin k) (Fin k) ℝ := Matrix.of fun i j => L (Pi.single (cols j) 1) i
  set u : Fin k → ℝ := A⁻¹ *ᵥ w
  refine ⟨∑ j : Fin k, u j • Pi.single (cols j) (1 : ℝ), ?_⟩
  have hAu : A *ᵥ u = w := by
    simp only [u, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  funext i
  have hL : (L (∑ j : Fin k, u j • Pi.single (cols j) (1 : ℝ))) i = (A *ᵥ u) i := by
    simp [map_sum, map_smul, A, Matrix.mulVec, dotProduct, mul_comm]
  simpa [hAu] using hL

theorem fderiv_range_eq_top_of_partial_det_ne_zero {k : ℕ}
    {F : Obs n → (Fin k → ℝ)} {L : Obs n →L[ℝ] (Fin k → ℝ)} {y : Obs n}
    (hF : HasFDerivAt F L y) (cols : Fin k → Fin n)
    (hdet : (Matrix.of fun i j : Fin k => L (Pi.single (cols j) 1) i).det ≠ 0) :
    (fderiv ℝ F y).range = ⊤ := by
  rw [hF.fderiv]
  exact clm_range_eq_top_of_right_submatrix_det_ne_zero L cols hdet

/-! ## 3. Exact IFT sandwich on one fixed set `S` -/

/-- Exact `paramDim S = n - k` on a single fixed set `S` satisfying `k` regular equations and
surjecting differentiably onto a neighbourhood in `Obs (n - k)`. -/
theorem paramDim_eq_sub_of_regular_zeros_and_proj_nhds {k : ℕ}
    (S : Set (Obs n)) (hk : k ≤ n) {F : Obs n → (Fin k → ℝ)}
    (hF : ContDiff ℝ 1 F) (hS0 : ∀ y ∈ S, F y = 0)
    (hreg : ∀ y ∈ S, (fderiv ℝ F y).range = ⊤)
    (π : Obs n → Obs (n - k)) (hπ : Differentiable ℝ π)
    {w : Obs (n - k)} (hnhds : π '' S ∈ 𝓝 w) :
    paramDim S = n - k := by
  have _ := hk
  refine le_antisymm (paramDim_le_of_regular_zeros S hF hS0 hreg) ?_
  calc n - k = paramDim (π '' S) := (paramDim_eq_of_mem_nhds hnhds).symm
    _ ≤ paramDim S := paramDim_image_le S hπ

theorem paramDim_and_volume_of_regular_zeros_and_proj_nhds {k : ℕ}
    (S : Set (Obs n)) (hk0 : 0 < k) (hk : k ≤ n) {F : Obs n → (Fin k → ℝ)}
    (hF : ContDiff ℝ 1 F) (hS0 : ∀ y ∈ S, F y = 0)
    (hreg : ∀ y ∈ S, (fderiv ℝ F y).range = ⊤)
    (π : Obs n → Obs (n - k)) (hπ : Differentiable ℝ π)
    {w : Obs (n - k)} (hnhds : π '' S ∈ 𝓝 w) :
    paramDim S = n - k ∧ n - paramDim S = k ∧ MeasureTheory.volume S = 0 := by
  have hdim : paramDim S = n - k :=
    paramDim_eq_sub_of_regular_zeros_and_proj_nhds S hk hF hS0 hreg π hπ hnhds
  exact ⟨hdim, by omega, volume_eq_zero_of_paramDim_lt (by omega)⟩

/-! ## 4. Product upper bound (`paramDim_prod_le`) -/

private noncomputable def splitObsCLM (a b : ℕ) : Obs (a + b) →L[ℝ] Obs a × Obs b :=
  (ContinuousLinearMap.pi fun i : Fin a => ContinuousLinearMap.proj (Fin.castAdd b i)).prod
    (ContinuousLinearMap.pi fun j : Fin b => ContinuousLinearMap.proj (Fin.natAdd a j))

private noncomputable def joinObsCLM (a b : ℕ) : Obs a × Obs b →L[ℝ] Obs (a + b) :=
  ContinuousLinearMap.pi fun k : Fin (a + b) =>
    if h : k.1 < a then
      (ContinuousLinearMap.proj (⟨k.1, h⟩ : Fin a)).comp
        (ContinuousLinearMap.fst ℝ (Obs a) (Obs b))
    else
      (ContinuousLinearMap.proj (⟨k.1 - a, by omega⟩ : Fin b)).comp
        (ContinuousLinearMap.snd ℝ (Obs a) (Obs b))

private theorem splitObsCLM_joinObsCLM (a b : ℕ) (p : Obs a × Obs b) :
    splitObsCLM a b (joinObsCLM a b p) = p := by
  ext i <;> simp [splitObsCLM, joinObsCLM]

private theorem joinObsCLM_splitObsCLM (a b : ℕ) (y : Obs (a + b)) :
    joinObsCLM a b (splitObsCLM a b y) = y := by
  funext k
  by_cases h : k.1 < a
  · simp [joinObsCLM, splitObsCLM, h]
  · simp [joinObsCLM, splitObsCLM, h]
    congr 1; exact Fin.ext (by dsimp; omega)

/-- Cartesian product of outcome sets has parameter dimension at most the sum. -/
theorem paramDim_prod_le {n₁ n₂ : ℕ} (S₁ : Set (Obs n₁)) (S₂ : Set (Obs n₂)) :
    paramDim {y : Obs (n₁ + n₂) |
      (fun i : Fin n₁ => y (Fin.castAdd n₂ i), fun j : Fin n₂ => y (Fin.natAdd n₁ j)) ∈
        S₁ ×ˢ S₂} ≤ paramDim S₁ + paramDim S₂ := by
  obtain ⟨ι₁, hι₁, s₁, g₁, hg₁, hcov₁⟩ := paramDim_spec S₁
  obtain ⟨ι₂, hι₂, s₂, g₂, hg₂, hcov₂⟩ := paramDim_spec S₂
  let r₁ := paramDim S₁
  let r₂ := paramDim S₂
  refine paramDim_le_of_sweptBy ⟨ι₁ × ι₂, inferInstance,
    fun ij => splitObsCLM r₁ r₂ ⁻¹' (s₁ ij.1 ×ˢ s₂ ij.2),
    fun ij z => joinObsCLM n₁ n₂
      (g₁ ij.1 (splitObsCLM r₁ r₂ z).1, g₂ ij.2 (splitObsCLM r₁ r₂ z).2),
    fun ij => ?_, ?_⟩
  · refine (joinObsCLM n₁ n₂).differentiable.comp_differentiableOn ?_
    have h1 : DifferentiableOn ℝ (fun z => g₁ ij.1 (splitObsCLM r₁ r₂ z).1)
        (splitObsCLM r₁ r₂ ⁻¹' (s₁ ij.1 ×ˢ s₂ ij.2)) :=
      (hg₁ ij.1).comp ((ContinuousLinearMap.fst ℝ _ _).comp (splitObsCLM r₁ r₂)).differentiableOn
        (fun _ hz => hz.1)
    have h2 : DifferentiableOn ℝ (fun z => g₂ ij.2 (splitObsCLM r₁ r₂ z).2)
        (splitObsCLM r₁ r₂ ⁻¹' (s₁ ij.1 ×ˢ s₂ ij.2)) :=
      (hg₂ ij.2).comp ((ContinuousLinearMap.snd ℝ _ _).comp (splitObsCLM r₁ r₂)).differentiableOn
        (fun _ hz => hz.2)
    exact h1.prodMk h2
  · intro y hy
    obtain ⟨i₁, x₁, hx₁, hy₁⟩ := mem_iUnion.1 (hcov₁ hy.1)
    obtain ⟨i₂, x₂, hx₂, hy₂⟩ := mem_iUnion.1 (hcov₂ hy.2)
    refine mem_iUnion.2 ⟨(i₁, i₂), joinObsCLM r₁ r₂ (x₁, x₂), ?_, ?_⟩
    · show splitObsCLM r₁ r₂ (joinObsCLM r₁ r₂ (x₁, x₂)) ∈ s₁ i₁ ×ˢ s₂ i₂
      rw [splitObsCLM_joinObsCLM]
      exact ⟨hx₁, hx₂⟩
    · dsimp only
      rw [splitObsCLM_joinObsCLM, hy₁, hy₂]
      exact joinObsCLM_splitObsCLM n₁ n₂ y

/-! ## 5. Exact coordinate-cube volume and Lipschitz `ε`-thickening scaling `O(ε^{n - r})` -/

/-- Under the `Pi` sup-norm on `Obs n = Fin n → ℝ`, closed balls are exact coordinate cubes. -/
theorem closedBall_obs_eq_pi_Icc {n : ℕ} (y : Obs n) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    Metric.closedBall y ρ = Set.univ.pi (fun i => Set.Icc (y i - ρ) (y i + ρ)) := by
  ext z
  simp only [Metric.mem_closedBall, dist_pi_le_iff hρ, Set.mem_pi, Set.mem_univ,
    forall_const, Set.mem_Icc, Real.dist_eq, abs_sub_le_iff]
  exact forall_congr' fun _ =>
    ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩

/-- Exact Lebesgue volume of a closed sup-norm ball of radius `ρ ≥ 0` in `Obs n`. -/
theorem volume_closedBall_obs {n : ℕ} (y : Obs n) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    volume (Metric.closedBall y ρ) = ENNReal.ofReal ((2 * ρ) ^ n) := by
  rw [closedBall_obs_eq_pi_Icc y ρ hρ]
  change (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) _ = _
  rw [Measure.pi_pi]
  simp only [Real.volume_Icc, show ∀ i : Fin n, y i + ρ - (y i - ρ) = 2 * ρ by intro i; ring,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by positivity)]

/-- Center of cell `k` in an `M`-per-axis uniform subdivision of `Metric.closedBall x₀ R`. -/
noncomputable def gridCenter {r : ℕ} (x₀ : Fin r → ℝ) (R : ℝ) (M : ℕ)
    (k : Fin r → Fin M) : Fin r → ℝ :=
  fun i => x₀ i - R + (2 * (k i : ℝ) + 1) * (R / M)

theorem gridCenter_mem_closedBall {r : ℕ} (x₀ : Fin r → ℝ) {R : ℝ} (hR : 0 < R)
    {M : ℕ} (hM : 0 < M) (k : Fin r → Fin M) :
    gridCenter x₀ R M k ∈ Metric.closedBall x₀ R := by
  rw [closedBall_obs_eq_pi_Icc x₀ R hR.le]; intro i _
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hklt : ((k i : ℕ) : ℝ) + 1 ≤ M := by exact_mod_cast (show (k i : ℕ) + 1 ≤ M from (k i).isLt)
  have h1 : 0 ≤ (2 * ((k i : ℕ) : ℝ) + 1) * (R / M) := by positivity
  have h2 : (2 * ((k i : ℕ) : ℝ) + 1) * (R / M) ≤ 2 * R := by
    rw [mul_div_assoc', div_le_iff₀ hMpos]; nlinarith
  exact ⟨by dsimp [gridCenter]; linarith, by dsimp [gridCenter]; linarith⟩

/-- Uniform `M`-per-axis covering of `closedBall x₀ R ⊆ ℝʳ` by `M ^ r` sub-cubes of radius `R / M`. -/
theorem cube_covered_by_subcubes {r : ℕ} (x₀ : Fin r → ℝ) {R : ℝ} (hR : 0 < R)
    {M : ℕ} (hM : 0 < M) :
    Metric.closedBall x₀ R ⊆
      ⋃ k : Fin r → Fin M, Metric.closedBall (gridCenter x₀ R M k) (R / M) := by
  intro x hx; rw [closedBall_obs_eq_pi_Icc x₀ R hR.le] at hx
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hhpos : 0 < 2 * R / M := by positivity
  let t : Fin r → ℝ := fun i => (x i - (x₀ i - R)) / (2 * R / M)
  let k : Fin r → Fin M := fun i => ⟨min (M - 1) ⌊t i⌋₊, by omega⟩
  refine mem_iUnion.2 ⟨k, ?_⟩
  rw [closedBall_obs_eq_pi_Icc _ _ (by positivity)]; intro i _
  have hxi := hx i (mem_univ i)
  have ht0 : 0 ≤ t i := div_nonneg (by linarith [hxi.1]) hhpos.le
  have htM : t i ≤ M := (div_le_iff₀ hhpos).mpr <| by
    have : (M : ℝ) * (2 * R / M) = 2 * R := by field_simp
    linarith [hxi.1, hxi.2]
  have hlow : ((k i : ℕ) : ℝ) * (2 * R / M) ≤ x i - (x₀ i - R) :=
    (le_div_iff₀ hhpos).mp (le_trans (Nat.cast_le.mpr (min_le_right _ _)) (Nat.floor_le ht0))
  have hhigh : x i - (x₀ i - R) ≤ (((k i : ℕ) : ℝ) + 1) * (2 * R / M) := by
    refine (div_le_iff₀ hhpos).mp ?_
    by_cases hfl : ⌊t i⌋₊ ≤ M - 1
    · rw [show (k i : ℕ) = ⌊t i⌋₊ from min_eq_right hfl]; exact (Nat.lt_floor_add_one (t i)).le
    · have hcast : ((k i : ℕ) : ℝ) + 1 = M := by
        rw [show (k i : ℕ) = M - 1 from min_eq_left (by omega), Nat.cast_sub hM]; simp
      change t i ≤ _; linarith
  have h1 : gridCenter x₀ R M k i - R / M = x₀ i - R + ((k i : ℕ) : ℝ) * (2 * R / M) := by
    dsimp [gridCenter]; ring
  have h2 : gridCenter x₀ R M k i + R / M = x₀ i - R + (((k i : ℕ) : ℝ) + 1) * (2 * R / M) := by
    dsimp [gridCenter]; ring
  exact ⟨by linarith, by linarith⟩

/-- **Finite-precision thickening volume scaling `O(ε^{n - r})`** on a `K`-Lipschitz cube image. -/
theorem volume_thickening_lipschitz_cube_le {r : ℕ} (hrn : r ≤ n)
    (x₀ : Fin r → ℝ) {R : ℝ} (hR : 0 < R) {K : NNReal} {g : (Fin r → ℝ) → Obs n}
    (hg : LipschitzOnWith K g (Metric.closedBall x₀ R))
    {ε : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    volume (Metric.thickening ε (g '' Metric.closedBall x₀ R)) ≤
      ENNReal.ofReal (4 ^ n * ((K : ℝ) + 2) ^ r * R ^ r * ε ^ (n - r)) := by
  let M : ℕ := Nat.ceil ((K : ℝ) * R / ε) + 1
  have hM : 0 < M := Nat.succ_pos _
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  set c := gridCenter x₀ R M
  have hKR_le : (K : ℝ) * (R / M) ≤ ε := by
    have h3 : (K : ℝ) * R ≤ (M : ℝ) * ε :=
      (div_le_iff₀ hε).mp ((Nat.le_ceil _).trans (by dsimp [M]; push_cast; linarith))
    rw [mul_div_assoc', div_le_iff₀ hMpos]; linarith
  have hcov : Metric.thickening ε (g '' Metric.closedBall x₀ R) ⊆
      ⋃ k : Fin r → Fin M, Metric.closedBall (g (c k)) (2 * ε) := by
    intro y hy
    obtain ⟨_, ⟨x, hx, rfl⟩, hyx⟩ := Metric.mem_thickening_iff.mp hy
    obtain ⟨k, hxk⟩ := mem_iUnion.1 (cube_covered_by_subcubes x₀ hR hM hx)
    refine mem_iUnion.2 ⟨k, ?_⟩
    rw [Metric.mem_closedBall] at hxk ⊢
    have hlip := hg.dist_le_mul x hx (c k) (gridCenter_mem_closedBall x₀ hR hM k)
    have hgk := hlip.trans ((mul_le_mul_of_nonneg_left hxk K.coe_nonneg).trans hKR_le)
    linarith [dist_triangle y (g x) (g (c k))]
  have hvol_union : volume (Metric.thickening ε (g '' Metric.closedBall x₀ R)) ≤
      ENNReal.ofReal ((M : ℝ) ^ r * (4 * ε) ^ n) := by
    calc volume (Metric.thickening ε (g '' Metric.closedBall x₀ R))
        ≤ ∑' k : Fin r → Fin M, volume (Metric.closedBall (g (c k)) (2 * ε)) :=
            (measure_mono hcov).trans (measure_iUnion_le _)
      _ = ∑ k : Fin r → Fin M, ENNReal.ofReal ((4 * ε) ^ n) := by
            rw [tsum_fintype]
            exact Finset.sum_congr rfl fun k _ => by
              rw [volume_closedBall_obs _ _ (by positivity), show 2 * (2 * ε) = 4 * ε by ring]
      _ = ENNReal.ofReal ((M : ℝ) ^ r * (4 * ε) ^ n) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              nsmul_eq_mul]
            rw [← ENNReal.ofReal_natCast (M ^ r), ← ENNReal.ofReal_mul (by positivity)]
            push_cast; rfl
  refine hvol_union.trans (ENNReal.ofReal_le_ofReal ?_)
  have hMeps : (M : ℝ) * ε ≤ ((K : ℝ) + 2) * R := by
    have hMle : (M : ℝ) ≤ (K : ℝ) * R / ε + 2 := by
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (K : ℝ) * R / ε by positivity)
      dsimp [M]; push_cast; linarith
    have h1 := mul_le_mul_of_nonneg_right hMle hε.le
    have h2 : ((K : ℝ) * R / ε + 2) * ε = (K : ℝ) * R + 2 * ε := by field_simp
    linarith
  have hpow_eps : ε ^ n = ε ^ r * ε ^ (n - r) := by rw [← pow_add, Nat.add_sub_of_le hrn]
  have hpow_M := pow_le_pow_left₀ (by positivity) hMeps r
  calc (M : ℝ) ^ r * (4 * ε) ^ n
      = 4 ^ n * ((M : ℝ) * ε) ^ r * ε ^ (n - r) := by rw [mul_pow, hpow_eps, mul_pow]; ring
    _ ≤ 4 ^ n * (((K : ℝ) + 2) * R) ^ r * ε ^ (n - r) := by gcongr
    _ = 4 ^ n * ((K : ℝ) + 2) ^ r * R ^ r * ε ^ (n - r) := by rw [mul_pow]; ring

/-- Closed-thickening corollary (at radius `ε / 2`), recovering the same `O(ε^{n - r})` bound. -/
theorem volume_cthickening_lipschitz_cube_le {r : ℕ} (hrn : r ≤ n)
    (x₀ : Fin r → ℝ) {R : ℝ} (hR : 0 < R) {K : NNReal} {g : (Fin r → ℝ) → Obs n}
    (hg : LipschitzOnWith K g (Metric.closedBall x₀ R)) {ε : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    volume (Metric.cthickening (ε / 2) (g '' Metric.closedBall x₀ R)) ≤
      ENNReal.ofReal (4 ^ n * ((K : ℝ) + 2) ^ r * R ^ r * ε ^ (n - r)) :=
  (measure_mono (Metric.cthickening_subset_thickening (δ₁ := ⟨ε / 2, by positivity⟩)
      (by show ε / 2 < ε; linarith) _)).trans
    (volume_thickening_lipschitz_cube_le hrn x₀ hR hg hε hεR)

/-- Sending `ε → 0` in `volume_thickening_lipschitz_cube_le` recovers measure zero for `r < n`. -/
theorem volume_lipschitz_cube_eq_zero_of_lt {r : ℕ} (hrn : r < n)
    (x₀ : Fin r → ℝ) {R : ℝ} (hR : 0 < R) {K : NNReal} {g : (Fin r → ℝ) → Obs n}
    (hg : LipschitzOnWith K g (Metric.closedBall x₀ R)) :
    volume (g '' Metric.closedBall x₀ R) = 0 := by
  refine nonpos_iff_eq_zero.mp (ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_)
  rw [zero_add]
  set C₀ : ℝ := 4 ^ n * ((K : ℝ) + 2) ^ r * R ^ r
  have hC₀ : 0 ≤ C₀ := by positivity
  have hδpos : (0 : ℝ) < δ := NNReal.coe_pos.mpr hδ
  set ε : ℝ := min (min R 1) ((δ : ℝ) / (C₀ + 1))
  have hε : 0 < ε := lt_min (lt_min hR zero_lt_one) (by positivity)
  have hεpow : ε ^ (n - r) ≤ ε :=
    (pow_le_pow_of_le_one hε.le ((min_le_left _ _).trans (min_le_right _ _)) (by omega)).trans_eq
      (pow_one ε)
  have hbound : C₀ * ε ^ (n - r) ≤ (δ : ℝ) :=
    (mul_le_mul_of_nonneg_left (hεpow.trans (min_le_right _ _)) hC₀).trans
      (by rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith)
  exact ((measure_mono (Metric.self_subset_thickening hε _)).trans
    (volume_thickening_lipschitz_cube_le hrn.le x₀ hR hg hε
      ((min_le_left _ _).trans (min_le_left _ _)))).trans
    ((ENNReal.ofReal_le_ofReal hbound).trans_eq ENNReal.ofReal_coe_nnreal)

/-! ## 6. Finite-precision Occam prior-box fraction `O((ε / Δ)^{n - r})` & finite menus -/

/-- **Occam prior-box volume fraction `O((ε / Δ)^{n - r})`:** inside `closedBall y₀ Δ`, an
`r`-parameter `K`-Lipschitz family fills at most `2^n ((K + 2) R / Δ)^r (ε / Δ)^{n - r}` of `B`. -/
theorem occam_box_fraction_le_pow_codim {r : ℕ} (hrn : r ≤ n)
    (y₀ : Obs n) {Δ : ℝ} (hΔ : 0 < Δ)
    (x₀ : Fin r → ℝ) {R : ℝ} (hR : 0 < R) {K : NNReal} {g : (Fin r → ℝ) → Obs n}
    (hg : LipschitzOnWith K g (Metric.closedBall x₀ R)) {ε : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    volume (Metric.closedBall y₀ Δ ∩ Metric.thickening ε (g '' Metric.closedBall x₀ R)) /
        volume (Metric.closedBall y₀ Δ) ≤
      ENNReal.ofReal (2 ^ n * (((K : ℝ) + 2) * R / Δ) ^ r * (ε / Δ) ^ (n - r)) := by
  have hnum := (measure_mono (inter_subset_right (s := Metric.closedBall y₀ Δ))).trans
    (volume_thickening_lipschitz_cube_le hrn x₀ hR hg hε hεR)
  rw [volume_closedBall_obs y₀ Δ hΔ.le]
  refine (ENNReal.div_le_div_right hnum _).trans_eq ?_
  rw [← ENNReal.ofReal_div_of_pos (by positivity)]; congr 1
  have hΔpow : Δ ^ n = Δ ^ r * Δ ^ (n - r) := by rw [← pow_add, Nat.add_sub_of_le hrn]
  have h4pow : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
  rw [mul_pow, hΔpow, h4pow, div_pow, div_pow, mul_pow]; field_simp

/-- **Finite-menu Occam fraction:** a menu of `N` `K`-Lipschitz models scales the filled
prior-box fraction by at most `N`, eroding surprise only once `N = O((Δ / ε)^{n - r})`. -/
theorem finite_menu_occam_box_fraction_le {r N : ℕ} (hrn : r ≤ n)
    (y₀ : Obs n) {Δ : ℝ} (hΔ : 0 < Δ) (x₀ : Fin r → ℝ) {R : ℝ} (hR : 0 < R) {K : NNReal}
    (g : Fin N → (Fin r → ℝ) → Obs n)
    (hg : ∀ j, LipschitzOnWith K (g j) (Metric.closedBall x₀ R))
    {ε : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    volume (Metric.closedBall y₀ Δ ∩
        ⋃ j : Fin N, Metric.thickening ε (g j '' Metric.closedBall x₀ R)) /
        volume (Metric.closedBall y₀ Δ) ≤
      ENNReal.ofReal ((N : ℝ) * 2 ^ n * (((K : ℝ) + 2) * R / Δ) ^ r * (ε / Δ) ^ (n - r)) := by
  set B := Metric.closedBall y₀ Δ
  set T : Fin N → Set (Obs n) := fun j => Metric.thickening ε (g j '' Metric.closedBall x₀ R)
  have hsplit : volume (B ∩ ⋃ j : Fin N, T j) ≤ ∑ j : Fin N, volume (B ∩ T j) := by
    rw [Set.inter_iUnion]; exact (measure_iUnion_le _).trans_eq (tsum_fintype _)
  set frac : ℝ := 2 ^ n * (((K : ℝ) + 2) * R / Δ) ^ r * (ε / Δ) ^ (n - r)
  calc volume (B ∩ ⋃ j : Fin N, T j) / volume B
      ≤ ∑ j : Fin N, volume (B ∩ T j) / volume B :=
          (ENNReal.div_le_div_right hsplit _).trans_eq (by simp only [div_eq_mul_inv, Finset.sum_mul])
    _ ≤ ∑ _j : Fin N, ENNReal.ofReal frac :=
          Finset.sum_le_sum fun j _ =>
            occam_box_fraction_le_pow_codim hrn y₀ hΔ x₀ hR (hg j) hε hεR
    _ = ENNReal.ofReal ((N : ℝ) * 2 ^ n * (((K : ℝ) + 2) * R / Δ) ^ r * (ε / Δ) ^ (n - r)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (Nat.cast_nonneg N)]
          congr 1; dsimp [frac]; ring

/-! ## 7. Worked instantiation: 1-loop single-scale gauge unification (`n = 3, r = 2 ⇒ O(ε / Δ)`) -/

/-- Explicit sup-norm Lipschitz constant `1 + max(|b₀|, |b₁|, |b₂|)` for 1-loop running `gut b`. -/
noncomputable def gutLipschitzConst (b : Fin 3 → ℝ) : NNReal :=
  ⟨1 + max |b 0| (max |b 1| |b 2|), by positivity⟩

theorem gut_lipschitzWith (b : Fin 3 → ℝ) : LipschitzWith (gutLipschitzConst b) (gut b) := by
  rw [lipschitzWith_iff_dist_le_mul]; intro x y
  rw [dist_pi_le_iff (by positivity)]; intro i
  have hbi : |b i| ≤ max |b 0| (max |b 1| |b 2|) := by fin_cases i <;> simp
  have h0 : |x 0 - y 0| ≤ dist x y := by simpa [Real.dist_eq] using dist_le_pi_dist x y 0
  have h1 : |x 1 - y 1| ≤ dist x y := by simpa [Real.dist_eq] using dist_le_pi_dist x y 1
  calc dist (gut b x i) (gut b y i)
      = |(x 0 - y 0) + b i * (x 1 - y 1)| := by
          rw [Real.dist_eq, show gut b x i - gut b y i = (x 0 - y 0) + b i * (x 1 - y 1) by
            dsimp [gut]; ring]
    _ ≤ |x 0 - y 0| + |b i| * |x 1 - y 1| := by
          simpa [abs_mul] using abs_add_le (x 0 - y 0) (b i * (x 1 - y 1))
    _ ≤ dist x y + |b i| * dist x y := by gcongr
    _ = (1 + |b i|) * dist x y := by ring
    _ ≤ (1 + max |b 0| (max |b 1| |b 2|)) * dist x y := by gcongr

/-- **Worked codimension-1 Occam bound for 1-loop gauge unification (`gut b`):** `n = 3, r = 2`
yields linear `O(ε / Δ)` filled fraction inside any prior coupling box `closedBall y₀ Δ`. -/
theorem gut_occam_box_fraction_linear (b : Fin 3 → ℝ)
    (y₀ : Obs 3) {Δ : ℝ} (hΔ : 0 < Δ) (x₀ : Fin 2 → ℝ) {R : ℝ} (hR : 0 < R)
    {ε : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    volume (Metric.closedBall y₀ Δ ∩ Metric.thickening ε (gut b '' Metric.closedBall x₀ R)) /
        volume (Metric.closedBall y₀ Δ) ≤
      ENNReal.ofReal (8 * (((gutLipschitzConst b : ℝ) + 2) * R / Δ) ^ 2 * (ε / Δ)) := by
  have h := occam_box_fraction_le_pow_codim (n := 3) (r := 2) (by decide)
    y₀ hΔ x₀ hR (gut_lipschitzWith b).lipschitzOnWith hε hεR
  simpa [show (2 : ℝ) ^ 3 = 8 by norm_num] using h

/-! ## 8. Typed tested-vs-future prediction split on `Obs (m + k)` -/

/-- Projection of `Obs (m + k)` onto its first `m` measured (tested) observables. -/
def testedProj (m k : ℕ) : Obs (m + k) → Obs m := fun x i => x (Fin.castAdd k i)

/-- Projection of `Obs (m + k)` onto its last `k` unmeasured (future) observables. -/
def futureProj (m k : ℕ) : Obs (m + k) → Obs k := fun x j => x (Fin.natAdd m j)

theorem testedProj_differentiable (m k : ℕ) : Differentiable ℝ (testedProj m k) := by
  have h : testedProj m k = (ContinuousLinearMap.fst ℝ (Obs m) (Obs k)).comp (splitObsCLM m k) := by
    funext x i; simp [testedProj, splitObsCLM]
  exact h ▸ ((ContinuousLinearMap.fst ℝ (Obs m) (Obs k)).comp (splitObsCLM m k)).differentiable

theorem futureProj_differentiable (m k : ℕ) : Differentiable ℝ (futureProj m k) := by
  have h : futureProj m k = (ContinuousLinearMap.snd ℝ (Obs m) (Obs k)).comp (splitObsCLM m k) := by
    funext x j; simp [futureProj, splitObsCLM]
  exact h ▸ ((ContinuousLinearMap.snd ℝ (Obs m) (Obs k)).comp (splitObsCLM m k)).differentiable

/-- Output-side parameter dimension visible in the first `m` tested observables. -/
noncomputable def testedParamsOn {α : Type*} (m k : ℕ) (f : α → Obs (m + k)) (D : Set α) : ℕ :=
  paramsOn (testedProj m k ∘ f) D

/-- Number of predictions already tested among the first `m` measured observables. -/
noncomputable def testedPredictionsOn {α : Type*} (m k : ℕ) (f : α → Obs (m + k)) (D : Set α) : ℕ :=
  predictionsOn (testedProj m k ∘ f) D

/-- Number of additional (future) predictions carried by the last `k` unmeasured observables. -/
noncomputable def futurePredictionsOn {α : Type*} (m k : ℕ) (f : α → Obs (m + k)) (D : Set α) : ℕ :=
  predictionsOn f D - testedPredictionsOn m k f D

/-- Adding `k` unmeasured observables increases parameter dimension by at most `k`. -/
theorem paramsOn_le_testedParamsOn_add {α : Type*} (m k : ℕ) (f : α → Obs (m + k)) (D : Set α) :
    paramsOn f D ≤ testedParamsOn m k f D + k := by
  have hprod := paramDim_prod_le ((testedProj m k ∘ f) '' D) (Set.univ : Set (Obs k))
  have hmono : paramsOn f D ≤ paramDim {y : Obs (m + k) |
      (fun i : Fin m => y (Fin.castAdd k i), fun j : Fin k => y (Fin.natAdd m j)) ∈
        ((testedProj m k ∘ f) '' D) ×ˢ (Set.univ : Set (Obs k))} :=
    paramDim_mono (by rintro _ ⟨x, hx, rfl⟩; exact ⟨⟨x, hx, rfl⟩, Set.mem_univ _⟩)
  exact hmono.trans (hprod.trans (Nat.add_le_add_left (paramDim_le _) _))

/-- Projecting onto the tested observables cannot increase parameter dimension. -/
theorem testedParamsOn_le_paramsOn {α : Type*} (m k : ℕ) (f : α → Obs (m + k)) (D : Set α) :
    testedParamsOn m k f D ≤ paramsOn f D := by
  unfold testedParamsOn paramsOn; rw [Set.image_comp]
  exact paramDim_image_le (f '' D) (testedProj_differentiable m k)

/-- Tested predictions never exceed total predictions. -/
theorem testedPredictionsOn_le_predictionsOn {α : Type*} (m k : ℕ)
    (f : α → Obs (m + k)) (D : Set α) :
    testedPredictionsOn m k f D ≤ predictionsOn f D := by
  have h := paramsOn_le_testedParamsOn_add m k f D
  unfold testedPredictionsOn predictionsOn testedParamsOn at *; omega

/-- Exact unconditional decomposition of total predictions into tested and future parts. -/
theorem predictionsOn_eq_tested_add_future {α : Type*} (m k : ℕ)
    (f : α → Obs (m + k)) (D : Set α) :
    predictionsOn f D = testedPredictionsOn m k f D + futurePredictionsOn m k f D := by
  have h := testedPredictionsOn_le_predictionsOn m k f D
  unfold futurePredictionsOn; omega

/-- The `k` unmeasured observables contribute at most `k` future predictions. -/
theorem futurePredictionsOn_le_future_dim {α : Type*} (m k : ℕ)
    (f : α → Obs (m + k)) (D : Set α) :
    futurePredictionsOn m k f D ≤ k := by
  have hle := testedParamsOn_le_paramsOn m k f D
  have hm : testedParamsOn m k f D ≤ m := paramDim_le _
  unfold futurePredictionsOn testedPredictionsOn predictionsOn testedParamsOn at *; omega

/-- Any positive number of tested predictions forces the tested outcome set to be Lebesgue-null. -/
theorem volume_tested_eq_zero_of_testedPredictionsOn_pos {α : Type*} {m k : ℕ}
    {f : α → Obs (m + k)} {D : Set α} (h : 0 < testedPredictionsOn m k f D) :
    MeasureTheory.volume ((testedProj m k ∘ f) '' D) = 0 :=
  volume_image_eq_zero_of_predictionsOn_pos h

/-- Exact tested and future prediction counts from known total and tested parameter dimensions. -/
theorem futurePredictionsOn_eq_of_exact {α : Type*} {m k r r_t : ℕ}
    {f : α → Obs (m + k)} {D : Set α}
    (hf : paramsOn f D = r) (ht : testedParamsOn m k f D = r_t) :
    testedPredictionsOn m k f D = m - r_t ∧ futurePredictionsOn m k f D = k - (r - r_t) := by
  have hle1 := testedParamsOn_le_paramsOn m k f D
  have hle2 := paramsOn_le_testedParamsOn_add m k f D
  have hm : testedParamsOn m k f D ≤ m := paramDim_le _
  have hmk : paramsOn f D ≤ m + k := paramDim_le _
  unfold futurePredictionsOn testedPredictionsOn predictionsOn testedParamsOn at *; omega

/-- Non-vacuous 2-parameter model with 3 tested observables `(a, b, a + b)` and 1 future `a * b`. -/
def splitExample (x : Fin 2 → ℝ) : Obs (3 + 1) := ![x 0, x 1, x 0 + x 1, x 0 * x 1]

theorem splitExample_tested_future :
    testedParamsOn 3 1 splitExample univ = 2 ∧
      testedPredictionsOn 3 1 splitExample univ = 1 ∧
      futurePredictionsOn 3 1 splitExample univ = 1 ∧
      predictionsOn splitExample univ = 2 ∧
      MeasureTheory.volume ((testedProj 3 1 ∘ splitExample) '' univ) = 0 := by
  have hdiff : Differentiable ℝ splitExample := by
    rw [differentiable_pi]; intro i; fin_cases i
    · exact differentiable_apply 0
    · exact differentiable_apply 1
    · exact (differentiable_apply 0).add (differentiable_apply 1)
    · exact (differentiable_apply 0).mul (differentiable_apply 1)
  have hup : paramsOn splitExample univ ≤ 2 :=
    paramsOn_le_of_factorOn splitExample hdiff.differentiableOn id (mapsTo_univ _ _)
  have hproj : testedProj 2 1 '' ((testedProj 3 1 ∘ splitExample) '' univ) = univ := by
    refine eq_univ_of_forall fun x => ⟨testedProj 3 1 (splitExample x), ⟨x, mem_univ x, rfl⟩, ?_⟩
    funext i; fin_cases i <;> rfl
  have hlow : 2 ≤ testedParamsOn 3 1 splitExample univ :=
    calc 2 = paramDim (testedProj 2 1 '' ((testedProj 3 1 ∘ splitExample) '' univ)) := by
          rw [hproj, paramDim_univ]
      _ ≤ testedParamsOn 3 1 splitExample univ :=
          paramDim_image_le _ (testedProj_differentiable 2 1)
  have hle := testedParamsOn_le_paramsOn 3 1 splitExample univ
  have hf : paramsOn splitExample univ = 2 := by omega
  have ht : testedParamsOn 3 1 splitExample univ = 2 := by omega
  have ⟨htp, hfp⟩ := futurePredictionsOn_eq_of_exact hf ht
  have htot : predictionsOn splitExample univ = 2 := by
    rw [predictionsOn_eq_tested_add_future 3 1 splitExample univ, htp, hfp]
  exact ⟨ht, htp, hfp, htot, volume_tested_eq_zero_of_testedPredictionsOn_pos (by omega)⟩

end EverythingIsALie.Foundations.Parameters