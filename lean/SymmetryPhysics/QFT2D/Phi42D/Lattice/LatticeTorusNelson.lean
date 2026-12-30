/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.Lattice.LatticeTorusNelsonFerro
import SymmetryPhysics.QFT2D.Phi42D.Lattice.LatticeTorusNelsonQuarter

/-!
# Uniform-in-`δ` Lattice Half-Dirichlet Moment Bounds on `Q_N` and Arbitrary Subsets `Ω ⊆ Q_N`

Top-level umbrella module for the uniform-in-`δ` lattice Nelson estimate, Gaussian conditioning,
ferromagnetic GKS volume monotonicity, and uniform Half-Dirichlet Schwinger moment bounds on the
discrete torus `T²_{L,δ}`:

1. **General Deficit-Bounded Moment Estimate (`latHDSchwinger_bound_of_deficit`):** combines
   the uniform-in-`δ` Half-Dirichlet exponential integrability (`latHD_nelson_uniform`), two-sided
   partition-function bounds (`latHD_partition_bounds`), Cauchy–Schwarz, and Dirichlet variance
   domination (`latDirCov_quadForm_le_l2`) to bound `|S_{δ,Ω}^{HD}(f₁, …, f_n)|` uniformly in `N`
   for any domain `Ω` with `L²` boundary deficit `≤ B`.
2. **Uniform-in-`δ` Moment Bounds for Arbitrary Subsets `Ω ⊆ Q_N` (`latHDSchwinger_uniform_subset`):**
   combines `latHDSchwinger_monotone_volume` (`GKSMonotonicity`), `latQuarterTorus_deficit_L2_le`,
   and `latHDSchwinger_bound_of_deficit` to prove
   `0 ≤ S_{δ,Ω}^{HD}(f) ≤ latHDSchwingerBound n lam L m (2 * latQuarterDeficitBound L m + 2 * L² * B_c²) F`
   for EVERY even `N ≥ 4`, EVERY subset `Ω ⊆ latQuarterTorus N`, `|Δc| ≤ B_c`, and EVERY family of
   nonnegative test functions `f_k ≥ 0` supported in `Ω` with `δ² ∑_x f_k(x)² ≤ F²`.
3. **Concrete Non-Vacuous Sanity Checks (`latQuarterTorus_four_mem`, `latHD_sanity_check_witness`):**
   explicit `L = 1, m = 1, λ = 1, N = 4, Δc = 0` witnesses confirming non-vacuity.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

private lemma integral_gaussianReal_pow_two_mul_le (v : ℝ≥0) (n : ℕ) :
    ∫ x, x ^ (2 * n) ∂gaussianReal 0 v ≤ ((2 * n).factorial : ℝ) * (v : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    by_cases hv : v = 0
    · subst hv; simp [gaussianReal_zero_var]
    · have hrec := integral_gaussianReal_pow_succ hv (2 * k + 1)
      have hpow : 2 * (k + 1) = (2 * k + 1) + 1 := by ring
      rw [hpow, hrec, show 2 * k + 1 - 1 = 2 * k by omega]
      calc ((2 * k + 1 : ℕ) : ℝ) * (v : ℝ) * ∫ x, x ^ (2 * k) ∂gaussianReal 0 v
          ≤ ((2 * k + 1 : ℕ) : ℝ) * (v : ℝ) * (((2 * k).factorial : ℝ) * (v : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (((2 * k + 1 : ℕ) : ℝ) * ((2 * k).factorial : ℝ) * (v : ℝ) ^ (k + 1)) * 1 := by
            rw [pow_succ]; ring
        _ ≤ (((2 * k + 1 : ℕ) : ℝ) * ((2 * k).factorial : ℝ) * (v : ℝ) ^ (k + 1)) * ((2 * k + 2 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left (by push_cast; linarith) (by positivity)
        _ = (((2 * k + 1 + 1).factorial : ℕ) : ℝ) * (v : ℝ) ^ (k + 1) := by
            rw [show 2 * k + 1 + 1 = (2 * k + 1) + 1 by rfl, Nat.factorial_succ, Nat.factorial_succ]
            push_cast; ring

private lemma abs_integral_mul_le_sqrt_mul_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {X W : α → ℝ} (hXm : AEStronglyMeasurable X μ) (hWm : AEStronglyMeasurable W μ)
    (hX2 : Integrable (fun x => (X x) ^ 2) μ) (hW2 : Integrable (fun x => (W x) ^ 2) μ) :
    |∫ x, X x * W x ∂μ| ≤ Real.sqrt (∫ x, (X x) ^ 2 ∂μ) * Real.sqrt (∫ x, (W x) ^ 2 ∂μ) := by
  have hXW : Integrable (fun x => X x * W x) μ :=
    ((hX2.add hW2).const_mul (1 / 2 : ℝ)).mono' (hXm.mul hWm) (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_mul]; simp only [Pi.add_apply]
      nlinarith [sq_nonneg (|X x| - |W x|), sq_abs (X x), sq_abs (W x)])
  set A : ℝ := ∫ x, (X x) ^ 2 ∂μ
  set B : ℝ := ∫ x, X x * W x ∂μ
  set C : ℝ := ∫ x, (W x) ^ 2 ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun _ => sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := fun t => by
    have hnn : 0 ≤ ∫ x, (t * X x - W x) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hi12 : Integrable (fun x => t ^ 2 * (X x) ^ 2 + (-2 * t) * (X x * W x)) μ :=
      (hX2.const_mul _).add (hXW.const_mul _)
    have hexp : (fun x => (t * X x - W x) ^ 2) = fun x => t ^ 2 * (X x) ^ 2 + (-2 * t) * (X x * W x) + (W x) ^ 2 :=
      funext fun x => by ring
    rw [hexp, integral_add hi12 hW2, integral_add (hX2.const_mul _) (hXW.const_mul _),
      integral_const_mul, integral_const_mul] at hnn
    linarith
  have hB2 : B ^ 2 ≤ A * C := by
    by_cases hA0 : A = 0
    · have hB0 : B = 0 := by
        by_contra hne
        have := hquad ((C + 1) / (2 * B))
        rw [hA0, mul_zero, zero_sub] at this
        have hmul : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hne]
        linarith
      rw [hB0, hA0]; norm_num
    · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have h1 := hquad (B / A)
      have h2 : (B / A) ^ 2 * A - 2 * (B / A) * B + C = C - B ^ 2 / A := by field_simp [hApos.ne']; ring
      rw [h2] at h1
      have : B ^ 2 / A ≤ C := by linarith
      exact (div_le_iff₀ hApos).mp this |> fun h => by linarith
  calc |B| = Real.sqrt (B ^ 2) := (Real.sqrt_sq_eq_abs B).symm
    _ ≤ Real.sqrt (A * C) := Real.sqrt_le_sqrt hB2
    _ = Real.sqrt A * Real.sqrt C := Real.sqrt_mul hA C

/-- Explicit `N`-independent uniform bound on `|S_{δ,Ω}^{HD}(f₁, …, f_n)|`. -/
def latHDSchwingerBound (n : ℕ) (lam L m B F : ℝ) : ℝ :=
  Real.exp (3 * lam * B) *
    Real.sqrt ((n : ℝ) * ((2 * n).factorial : ℝ) * (F ^ 2 / m ^ 2) ^ n + 1) *
    Real.sqrt (latNelsonBound L m B (2 * lam))

/-- **Uniform-in-`δ` Moment Bound for Any Domain `Ω` with `L²` Boundary Deficit `≤ B`:**
if `δ² ∑_{i ∈ Ω} (C_T(i, i) - C_Ω(i, i) + Δc)² ≤ B` and `δ² ∑_{i ∈ Ω} f_k(i)² ≤ F²` for all `k`,
then `|S_{δ,Ω}^{HD}(f₁, …, f_n)| ≤ latHDSchwingerBound n lam L m B F`. -/
theorem latHDSchwinger_bound_of_deficit {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {B lam F : ℝ} (hB : 0 ≤ B) (hlam : 0 < lam) (_hF : 0 ≤ F)
    {N : ℕ} (hN : 1 ≤ N) (Δc : ℝ) (Ω : Finset (Fin N × Fin N))
    (hdef : (latSpacing L N) ^ 2 * ∑ i : ↥Ω,
      (latFullVar L m N - latDirCovMat L m N hN Ω i i + Δc) ^ 2 ≤ B)
    {n : ℕ} {f : Fin n → (Fin N × Fin N) → ℝ}
    (hf_L2 : ∀ k : Fin n, (latSpacing L N) ^ 2 * ∑ i : ↥Ω, (f k i.1) ^ 2 ≤ F ^ 2) :
    |latHDSchwinger L hL m hm N hN lam Δc Ω f| ≤ latHDSchwingerBound n lam L m B F := by
  let μD := latDirGFFMeasure L hL m hm N hN Ω
  let X : (↥Ω → ℝ) → ℝ := fun φ => ∏ k : Fin n, ((latSpacing L N) ^ 2 * ∑ i : ↥Ω, f k i.1 * φ i)
  let W : (↥Ω → ℝ) → ℝ := fun φ => Real.exp (-lam * latDirWickActionHD L m N Δc Ω φ)
  have hW_cont : Continuous W :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_latDirWickActionHD L m N Δc Ω))
  have hX_cont : Continuous X := by unfold X; fun_prop
  have hZ_lb : Real.exp (-3 * lam * B) ≤ latHDPartition L hL m hm N hN lam Δc Ω :=
    (latHD_partition_bounds hL hm hB hlam.le hN Δc Ω hdef).1
  have hZ_pos : 0 < latHDPartition L hL m hm N hN lam Δc Ω := lt_of_lt_of_le (Real.exp_pos _) hZ_lb
  have hW2 := latHD_nelson_uniform hL hm hB (by positivity : 0 ≤ 2 * lam) hN Δc Ω hdef
  have hW2_eq : (fun φ => (W φ) ^ 2) = fun φ => Real.exp (-(2 * lam) * latDirWickActionHD L m N Δc Ω φ) :=
    funext fun φ => by dsimp only [W]; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hW2_int : Integrable (fun φ => (W φ) ^ 2) μD := hW2_eq ▸ hW2.1
  have hX_sq_le : ∀ φ : ↥Ω → ℝ, (X φ) ^ 2 ≤
      (∑ k : Fin n, ((latSpacing L N) ^ 2 * ∑ i : ↥Ω, f k i.1 * φ i) ^ (2 * n)) + 1 := fun φ => by
    by_cases hn : n = 0
    · subst hn; simp [X]
    · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      let Y : Fin n → ℝ := fun k => (latSpacing L N) ^ 2 * ∑ i : ↥Ω, f k i.1 * φ i
      obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image Finset.univ (fun k => |Y k|) Finset.univ_nonempty
      have h1 : (X φ) ^ 2 ≤ |Y k₀| ^ (2 * n) := by
        dsimp only [X]; rw [← Finset.prod_pow, show |Y k₀| ^ (2 * n) = ∏ _k : Fin n, |Y k₀| ^ 2 by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]]
        exact Finset.prod_le_prod (fun _ _ => sq_nonneg _) fun k _ => by
          rw [← sq_abs (Y k)]; exact pow_le_pow_left₀ (abs_nonneg _) (hk₀ k (Finset.mem_univ k)) 2
      have h2 : |Y k₀| ^ (2 * n) = (Y k₀) ^ (2 * n) := by rw [pow_mul, sq_abs, ← pow_mul]
      have h3 : (Y k₀) ^ (2 * n) ≤ ∑ k : Fin n, (Y k) ^ (2 * n) :=
        Finset.single_le_sum (f := fun k => (Y k) ^ (2 * n)) (fun k _ => by rw [pow_mul]; positivity) (Finset.mem_univ k₀)
      linarith
  have hY_mom : ∀ k : Fin n,
      Integrable (fun φ => ((latSpacing L N) ^ 2 * ∑ i : ↥Ω, f k i.1 * φ i) ^ (2 * n)) μD ∧
      ∫ φ, ((latSpacing L N) ^ 2 * ∑ i : ↥Ω, f k i.1 * φ i) ^ (2 * n) ∂μD ≤
        ((2 * n).factorial : ℝ) * (F ^ 2 / m ^ 2) ^ n := fun k => by
    let a : ↥Ω → ℝ := fun i => (latSpacing L N) ^ 2 * f k i.1
    have hlin : ∀ φ : ↥Ω → ℝ, (latSpacing L N) ^ 2 * ∑ i : ↥Ω, f k i.1 * φ i = ∑ i : ↥Ω, a i * φ i := fun φ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hlaw : μD.map (fun φ : ↥Ω → ℝ => ∑ i : ↥Ω, a i * φ i) =
        gaussianReal 0 (a ⬝ᵥ (latDirCovMat L m N hN Ω *ᵥ a)).toNNReal := latDir_linear_law_eq hL hm hN Ω a
    have hvar_nn : 0 ≤ a ⬝ᵥ (latDirCovMat L m N hN Ω *ᵥ a) := by
      simpa [star_trivial] using (latDirCov_posSemidef hL hm hN Ω).dotProduct_mulVec_nonneg a
    have hvar_le : a ⬝ᵥ (latDirCovMat L m N hN Ω *ᵥ a) ≤ F ^ 2 / m ^ 2 := by
      have hq := latDirCov_quadForm_le_l2 hL hm hN Ω a
      have ha_sq : ∑ i : ↥Ω, (a i) ^ 2 = (latSpacing L N) ^ 4 * ∑ i : ↥Ω, (f k i.1) ^ 2 := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; dsimp only [a]; ring
      have hdm : ((latSpacing L N) ^ 2 * m ^ 2)⁻¹ * ∑ i : ↥Ω, (a i) ^ 2 =
          ((latSpacing L N) ^ 2 * ∑ i : ↥Ω, (f k i.1) ^ 2) / m ^ 2 := by
        rw [ha_sq]; have hδ : latSpacing L N ≠ 0 := (latSpacing_pos hL hN).ne'
        field_simp [hδ, hm.ne']
      rw [hdm] at hq
      exact hq.trans (div_le_div_of_nonneg_right (hf_L2 k) (sq_nonneg m))
    have hm_lin : Measurable (fun φ : ↥Ω → ℝ => ∑ i : ↥Ω, a i * φ i) := by fun_prop
    simp_rw [hlin]
    refine ⟨(integrable_map_measure (continuous_pow (2 * n)).aestronglyMeasurable hm_lin.aemeasurable).mp
      (hlaw.symm ▸ integrable_pow_gaussianReal_all _ (2 * n)), ?_⟩
    rw [← integral_map hm_lin.aemeasurable (continuous_pow (2 * n)).aestronglyMeasurable, hlaw]
    refine (integral_gaussianReal_pow_two_mul_le _ n).trans ?_
    rw [Real.coe_toNNReal _ hvar_nn]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hvar_nn hvar_le n) (Nat.cast_nonneg _)
  have hX_sq_int : Integrable (fun φ => (X φ) ^ 2) μD :=
    ((integrable_finsetSum Finset.univ fun k _ => (hY_mom k).1).add (integrable_const 1)).mono'
      (hX_cont.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun φ => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hX_sq_le φ)
  have hX_sq_bound : ∫ φ, (X φ) ^ 2 ∂μD ≤ (n : ℝ) * ((2 * n).factorial : ℝ) * (F ^ 2 / m ^ 2) ^ n + 1 := by
    calc ∫ φ, (X φ) ^ 2 ∂μD
        ≤ ∫ φ, ((∑ k : Fin n, ((latSpacing L N) ^ 2 * ∑ i : ↥Ω, f k i.1 * φ i) ^ (2 * n)) + 1) ∂μD :=
          integral_mono hX_sq_int ((integrable_finsetSum Finset.univ fun k _ => (hY_mom k).1).add (integrable_const 1)) hX_sq_le
      _ = (∑ k : Fin n, ∫ φ, ((latSpacing L N) ^ 2 * ∑ i : ↥Ω, f k i.1 * φ i) ^ (2 * n) ∂μD) + 1 := by
          rw [integral_add (integrable_finsetSum Finset.univ fun k _ => (hY_mom k).1) (integrable_const 1),
            integral_finsetSum Finset.univ fun k _ => (hY_mom k).1, integral_const, probReal_univ, smul_eq_mul, mul_one]
      _ ≤ (∑ _k : Fin n, ((2 * n).factorial : ℝ) * (F ^ 2 / m ^ 2) ^ n) + 1 :=
          add_le_add (Finset.sum_le_sum fun k _ => (hY_mom k).2) le_rfl
      _ = (n : ℝ) * ((2 * n).factorial : ℝ) * (F ^ 2 / m ^ 2) ^ n + 1 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hcs := abs_integral_mul_le_sqrt_mul_sqrt hX_cont.aestronglyMeasurable hW_cont.aestronglyMeasurable hX_sq_int hW2_int
  have hS_eq : latHDSchwinger L hL m hm N hN lam Δc Ω f =
      (latHDPartition L hL m hm N hN lam Δc Ω)⁻¹ * ∫ φ, X φ * W φ ∂μD := by
    unfold latHDSchwinger latHDMeasure
    rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hZ_pos.le), smul_eq_mul]
    congr 1
    rw [integral_withDensity_eq_integral_toReal_smul (f := fun φ => ENNReal.ofReal (W φ))
      (ENNReal.measurable_ofReal.comp hW_cont.measurable) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
    dsimp only [X, W]; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]
  rw [hS_eq, abs_mul, abs_of_pos (inv_pos.mpr hZ_pos)]
  have hZ_inv : (latHDPartition L hL m hm N hN lam Δc Ω)⁻¹ ≤ Real.exp (3 * lam * B) := by
    rw [inv_le_comm₀ hZ_pos (Real.exp_pos _), ← Real.exp_neg]; simpa [neg_mul] using hZ_lb
  have hW_sqrt : Real.sqrt (∫ φ, (W φ) ^ 2 ∂μD) ≤ Real.sqrt (latNelsonBound L m B (2 * lam)) := by
    rw [hW2_eq]; exact Real.sqrt_le_sqrt hW2.2
  unfold latHDSchwingerBound
  calc (latHDPartition L hL m hm N hN lam Δc Ω)⁻¹ * |∫ φ, X φ * W φ ∂μD|
      ≤ Real.exp (3 * lam * B) * (Real.sqrt (∫ φ, (X φ) ^ 2 ∂μD) * Real.sqrt (∫ φ, (W φ) ^ 2 ∂μD)) :=
        mul_le_mul hZ_inv hcs (abs_nonneg _) (Real.exp_pos _).le
    _ ≤ Real.exp (3 * lam * B) * (Real.sqrt ((n : ℝ) * ((2 * n).factorial : ℝ) * (F ^ 2 / m ^ 2) ^ n + 1) *
          Real.sqrt (latNelsonBound L m B (2 * lam))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (Real.sqrt_le_sqrt hX_sq_bound) hW_sqrt (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (Real.exp_pos _).le
    _ = _ := by ring

/-- **Uniform-in-`δ` Half-Dirichlet Moment Bounds for Arbitrary Subsets `Ω ⊆ Q_N`:**
for EVERY even `N ≥ 4`, EVERY subset `Ω ⊆ latQuarterTorus N`, `|Δc| ≤ B_c`, and EVERY family of
nonnegative test functions `f_k ≥ 0` supported in `Ω` with `δ² ∑_x f_k(x)² ≤ F²`,
`0 ≤ S_{δ,Ω}^{HD}(f) ≤ latHDSchwingerBound n lam L m (2 * latQuarterDeficitBound L m + 2 * L² * B_c²) F`
— completely uniform in the lattice spacing `δ = L / N` and in the domain `Ω ⊆ Q_N`. -/
theorem latHDSchwinger_uniform_subset {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {lam B_c Δc F : ℝ} (hlam : 0 < lam) (_hBc : 0 ≤ B_c) (hΔ : |Δc| ≤ B_c) (hF : 0 ≤ F)
    {N : ℕ} (hN4 : 4 ≤ N) (hNeven : N % 2 = 0)
    {Ω : Finset (Fin N × Fin N)} (hsub : Ω ⊆ latQuarterTorus N)
    {n : ℕ} {f : Fin n → (Fin N × Fin N) → ℝ}
    (hf_nn : ∀ k x, 0 ≤ f k x) (hf_supp : ∀ k, ∀ x ∉ Ω, f k x = 0)
    (hf_L2 : ∀ k : Fin n, (latSpacing L N) ^ 2 * ∑ x : Fin N × Fin N, (f k x) ^ 2 ≤ F ^ 2) :
    let hN : 1 ≤ N := by omega
    0 ≤ latHDSchwinger L hL m hm N hN lam Δc Ω f ∧
      latHDSchwinger L hL m hm N hN lam Δc Ω f ≤
        latHDSchwingerBound n lam L m (2 * latQuarterDeficitBound L m + 2 * L ^ 2 * B_c ^ 2) F := by
  intro hN
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hmono := latHDSchwinger_monotone_volume hL hm hN2 hlam Δc hsub hf_nn hf_supp
  have hdef : (latSpacing L N) ^ 2 * ∑ i : ↥(latQuarterTorus N),
      (latFullVar L m N - latDirCovMat L m N hN (latQuarterTorus N) i i + Δc) ^ 2 ≤
        2 * latQuarterDeficitBound L m + 2 * L ^ 2 * B_c ^ 2 := by
    have hpt : ∀ i : ↥(latQuarterTorus N),
        (latFullVar L m N - latDirCovMat L m N hN (latQuarterTorus N) i i + Δc) ^ 2 ≤
          2 * (latFullVar L m N - latDirCovMat L m N hN (latQuarterTorus N) i i) ^ 2 + 2 * B_c ^ 2 := fun i => by
      have hΔsq : Δc ^ 2 ≤ B_c ^ 2 := by rw [← sq_abs Δc]; exact pow_le_pow_left₀ (abs_nonneg _) hΔ 2
      nlinarith [sq_nonneg (latFullVar L m N - latDirCovMat L m N hN (latQuarterTorus N) i i - Δc)]
    have hcard : ((latQuarterTorus N).card : ℝ) ≤ (N : ℝ) ^ 2 := by
      have hc := Finset.card_le_univ (latQuarterTorus N)
      rw [Fintype.card_prod, Fintype.card_fin] at hc; exact_mod_cast (by simpa [sq] using hc : (latQuarterTorus N).card ≤ N ^ 2)
    have hvol : (latSpacing L N) ^ 2 * ((latQuarterTorus N).card : ℝ) ≤ L ^ 2 :=
      (mul_le_mul_of_nonneg_left hcard (sq_nonneg _)).trans_eq (by unfold latSpacing; field_simp [hNpos.ne'])
    calc (latSpacing L N) ^ 2 * ∑ i : ↥(latQuarterTorus N),
            (latFullVar L m N - latDirCovMat L m N hN (latQuarterTorus N) i i + Δc) ^ 2
        ≤ (latSpacing L N) ^ 2 * ∑ i : ↥(latQuarterTorus N),
            (2 * (latFullVar L m N - latDirCovMat L m N hN (latQuarterTorus N) i i) ^ 2 + 2 * B_c ^ 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hpt i) (sq_nonneg _)
      _ = 2 * ((latSpacing L N) ^ 2 * ∑ i : ↥(latQuarterTorus N),
            (latFullVar L m N - latDirCovMat L m N hN (latQuarterTorus N) i i) ^ 2) +
          2 * ((latSpacing L N) ^ 2 * ((latQuarterTorus N).card : ℝ)) * B_c ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]; ring
      _ ≤ 2 * latQuarterDeficitBound L m + 2 * L ^ 2 * B_c ^ 2 := by
          nlinarith [latQuarterTorus_deficit_L2_le hL hm hN4 hNeven, sq_nonneg B_c]
  have hf_Q : ∀ k : Fin n, (latSpacing L N) ^ 2 * ∑ i : ↥(latQuarterTorus N), (f k i.1) ^ 2 ≤ F ^ 2 := fun k => by
    refine (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)).trans (hf_L2 k)
    rw [Finset.sum_coe_sort (latQuarterTorus N) (fun x => (f k x) ^ 2)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have hQ_bd := latHDSchwinger_bound_of_deficit hL hm
    (add_nonneg (mul_nonneg (by norm_num) (latQuarterDeficitBound_nonneg hL hm)) (by positivity))
    hlam hF hN Δc (latQuarterTorus N) hdef hf_Q
  exact ⟨hmono.1, hmono.2.trans ((le_abs_self _).trans hQ_bd)⟩

/-! ### Concrete Non-Vacuous Sanity Checks -/

theorem latQuarterTorus_four_mem : ((⟨1, by omega⟩, ⟨1, by omega⟩) : Fin 4 × Fin 4) ∈ latQuarterTorus 4 := by
  simp [latQuarterTorus]

/-- Concrete witness at `L = 1, m = 1, λ = 1, N = 4, Δc = 0` verifying non-vacuity of the
uniform Half-Dirichlet partition-function, GKS volume-monotonicity, and Schwinger bounds. -/
theorem latHD_sanity_check_witness :
    let Q := latQuarterTorus 4
    let f : Fin 2 → (Fin 4 × Fin 4) → ℝ := fun _ x => if x ∈ Q then 1 else 0
    Q.Nonempty ∧
    0 < latHDPartition 1 zero_lt_one 1 zero_lt_one 4 (by omega) 1 0 Q ∧
    0 ≤ latHDSchwinger 1 zero_lt_one 1 zero_lt_one 4 (by omega) 1 0 Q f ∧
    latHDSchwinger 1 zero_lt_one 1 zero_lt_one 4 (by omega) 1 0 Q f ≤
      latHDSchwingerBound 2 1 1 1 (2 * latQuarterDeficitBound 1 1 + 2 * 1 ^ 2 * 0 ^ 2) 1 := by
  intro Q f
  have hne : Q.Nonempty := ⟨(⟨1, by omega⟩, ⟨1, by omega⟩), latQuarterTorus_four_mem⟩
  have hZ := latHD_partition_bounds (L := 1) zero_lt_one (m := 1) zero_lt_one
    (B := latQuarterDeficitBound 1 1) (latQuarterDeficitBound_nonneg zero_lt_one zero_lt_one)
    zero_le_one (N := 4) (by omega) 0 Q
    (by simpa using latQuarterTorus_deficit_L2_le (L := 1) zero_lt_one (m := 1) zero_lt_one (N := 4) (by omega) rfl)
  have hf_L2 : ∀ k : Fin 2, (latSpacing 1 4) ^ 2 * ∑ x : Fin 4 × Fin 4, (f k x) ^ 2 ≤ 1 ^ 2 := fun k => by
    have hs : ∑ x : Fin 4 × Fin 4, (f k x) ^ 2 ≤ (4 : ℝ) ^ 2 :=
      (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun x _ => by dsimp only [f]; split_ifs <;> norm_num).trans_eq
        (by simp [Fintype.card_prod, Fintype.card_fin]; norm_num)
    exact (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans_eq (by unfold latSpacing; norm_num)
  have hS := latHDSchwinger_uniform_subset (L := 1) zero_lt_one (m := 1) zero_lt_one
    (lam := 1) zero_lt_one (B_c := 0) le_rfl (by simp : |(0 : ℝ)| ≤ 0) zero_le_one
    (N := 4) (by omega) rfl Finset.Subset.rfl (fun _ x => by dsimp only [f]; split_ifs <;> norm_num)
    (fun _ x hx => by dsimp only [f]; exact if_neg hx) hf_L2
  exact ⟨hne, lt_of_lt_of_le (Real.exp_pos _) hZ.1, hS.1, hS.2⟩

end

end SymmetryPhysics.QFT2D.Phi42D
