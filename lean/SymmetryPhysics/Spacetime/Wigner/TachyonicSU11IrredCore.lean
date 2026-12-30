/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.TachyonicSU11Bergman
import SymmetryPhysics.Spacetime.Wigner.TachyonicSU11ComplementaryRep

/-!
# Unified `U(1)` Rotation Projection & Irreducibility Criteria for `SU(1, 1)`

Provides the general `U(1)` rotation Fourier-projection machinery for closed invariant subspaces
of strongly continuous unitary `SU(1, 1)` representations:
1. Rotation-average closure (`su11_rot_avg_mem`), eigenvector projection (`su11_rot_eigen_mem`,
   `su11_rot_eigen_mem_or_orth`), cyclic-mode irreducibility (`su11_irred_of_cyclic_mode`), and
   ladder-step irreducibility (`su11_irred_of_ladder_step`).
2. Explicit `su11Rot` diagonal action on Fourier modes (`su11PrincipalRep_rot`) and the negative
   binomial power series (`hasSum_inv_one_sub_pow`).
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open Matrix MeasureTheory
open Complex hiding eta
open scoped Matrix InnerProductSpace ENNReal Topology Real Classical
noncomputable section

/-! ### Section 1: Unified `U(1)` Rotation Projection & Irreducibility Criteria -/

lemma continuous_su11Rot : Continuous su11Rot := by
  refine continuous_induced_rng.mpr (continuous_induced_rng.mpr ?_)
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j
  · exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_id.div_const 2)).mul continuous_const)
  · exact continuous_const
  · exact continuous_const
  · exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_id.div_const 2).neg).mul continuous_const)

lemma su11Rot_inv (θ : ℝ) : (su11Rot θ)⁻¹ = su11Rot (-θ) := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext; apply Subtype.ext; ext i j
  change ((su11Rot θ).1.1 * (su11Rot (-θ)).1.1) i j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
  fin_cases i <;> fin_cases j <;>
    simp [su11Rot, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add]
  · rw [show ((θ : ℂ) / 2 * I + -(θ : ℂ) / 2 * I) = 0 by ring, Complex.exp_zero]
  · rw [show (-((θ : ℂ) / 2 * I) + -(-(θ : ℂ) / 2 * I)) = 0 by ring, Complex.exp_zero]

lemma su11Boost_inv (t : ℝ) : (su11Boost t)⁻¹ = su11Boost (-t) := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext; apply Subtype.ext; ext i j
  change ((su11Boost t).1.1 * (su11Boost (-t)).1.1) i j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
  have hcs : ((Real.cosh t : ℝ) : ℂ) * ((Real.cosh t : ℝ) : ℂ) -
      ((Real.sinh t : ℝ) : ℂ) * ((Real.sinh t : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← sq, ← sq,
      Real.cosh_sq_sub_sinh_sq, Complex.ofReal_one]
  fin_cases i <;> fin_cases j <;>
    simp [su11Boost, Matrix.mul_apply, Fin.sum_univ_two, Real.cosh_neg, Real.sinh_neg,
      -Complex.ofReal_cosh, -Complex.ofReal_sinh]
  · linear_combination hcs
  · ring
  · ring
  · linear_combination hcs

lemma integral_exp_int_two_pi (n : ℤ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (I * (((n : ℝ) * θ : ℝ) : ℂ)) =
      if n = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [if_neg hn]
    have hne : I * (n : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hn)
    have hderiv (θ : ℝ) : HasDerivAt (fun t : ℝ => (I * (n : ℂ))⁻¹ * Complex.exp (I * (((n : ℝ) * t : ℝ) : ℂ)))
        (Complex.exp (I * (((n : ℝ) * θ : ℝ) : ℂ))) θ := by
      have h1 : HasDerivAt (fun t : ℝ => I * (((n : ℝ) * t : ℝ) : ℂ)) (I * (n : ℂ)) θ := by
        have hlin : HasDerivAt (fun t : ℝ => ((n : ℝ) * t : ℂ)) (n : ℂ) θ := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := θ)).const_mul (n : ℂ))
        simpa only [Complex.ofReal_mul, Complex.ofReal_intCast] using hlin.const_mul I
      have h2 := (h1.cexp).const_mul (I * (n : ℂ))⁻¹
      rwa [mul_left_comm, inv_mul_cancel₀ hne, mul_one] at h2
    have hcont : Continuous fun θ : ℝ => Complex.exp (I * (((n : ℝ) * θ : ℝ) : ℂ)) :=
      Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv θ) (hcont.intervalIntegrable 0 (2 * Real.pi))]
    have h2pi : Complex.exp (I * (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) = 1 := by
      rw [show I * (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi * I) by push_cast; ring,
        Complex.exp_int_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow]
    rw [h2pi, mul_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]

/-- Any closed `ρ`-invariant subspace `K` is closed under `U(1)` rotation Fourier averages. -/
lemma su11_rot_avg_mem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : SU11 →* (H →ₗᵢ[ℂ] H)) (hρ_cont : ∀ v : H, Continuous fun A : SU11 => ρ A v)
    {K : Submodule ℂ H} (hK_cl : IsClosed (K : Set H))
    (hK_inv : ∀ A : SU11, ∀ v ∈ K, ρ A v ∈ K) {φ : H} (hφ : φ ∈ K) (ω : ℝ) :
    (((2 * Real.pi : ℝ) : ℂ)⁻¹) •
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-(I * ((ω * θ : ℝ) : ℂ))) • ρ (su11Rot θ) φ ∈ K := by
  have : CompleteSpace K := hK_cl.completeSpace_coe
  rw [← K.orthogonal_orthogonal]
  intro u hu
  rw [inner_smul_right]
  have hcont : Continuous fun θ : ℝ => Complex.exp (-(I * ((ω * θ : ℝ) : ℂ))) • ρ (su11Rot θ) φ :=
    (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id))).neg).smul ((hρ_cont φ).comp continuous_su11Rot)
  have hcomm := (innerSL ℂ u).intervalIntegral_comp_comm (hcont.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
  change (((2 * Real.pi : ℝ) : ℂ)⁻¹) * (innerSL ℂ u) (∫ θ in (0 : ℝ)..(2 * Real.pi), _) = 0
  rw [← hcomm]
  have hzero : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (innerSL ℂ u) (Complex.exp (-(I * ((ω * θ : ℝ) : ℂ))) • ρ (su11Rot θ) φ) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun θ _ => ?_, intervalIntegral.integral_zero]
    change ⟪u, Complex.exp (-(I * ((ω * θ : ℝ) : ℂ))) • ρ (su11Rot θ) φ⟫_ℂ = 0
    rw [inner_smul_right, inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp hu _ (hK_inv (su11Rot θ) φ hφ)), mul_zero]
  rw [hzero, mul_zero]

/-- **Unified `U(1)` Rotation Eigenvector Projection:**
if `e : ι → H` is a dense-span orthogonal family of `su11Rot` eigenvectors with distinct integer-shifted
weights `w k + shift`, then any closed `ρ`-invariant subspace `K` containing a vector `φ` with
`⟪e m, φ⟫ ≠ 0` must contain `e m`. -/
lemma su11_rot_eigen_mem {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : SU11 →* (H →ₗᵢ[ℂ] H)) (hρ_cont : ∀ v : H, Continuous fun A : SU11 => ρ A v)
    (e : ι → H) (w : ι → ℤ) (shift : ℝ)
    (hw_inj : Function.Injective w)
    (he_ne : ∀ i, e i ≠ 0)
    (he_orth : ∀ i j, i ≠ j → ⟪e i, e j⟫_ℂ = 0)
    (he_dense : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤)
    (he_rot : ∀ i (θ : ℝ), ρ (su11Rot θ) (e i) =
      Complex.exp (I * ((((w i : ℝ) + shift) * θ : ℝ) : ℂ)) • e i)
    {K : Submodule ℂ H} (hK_cl : IsClosed (K : Set H))
    (hK_inv : ∀ A : SU11, ∀ v ∈ K, ρ A v ∈ K)
    {φ : H} (hφ : φ ∈ K) {m : ι} (hm : ⟪e m, φ⟫_ℂ ≠ 0) :
    e m ∈ K := by
  let v : H := (((2 * Real.pi : ℝ) : ℂ)⁻¹) •
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-(I * ((((w m : ℝ) + shift) * θ : ℝ) : ℂ))) • ρ (su11Rot θ) φ
  have hv_mem : v ∈ K := su11_rot_avg_mem ρ hρ_cont hK_cl hK_inv hφ ((w m : ℝ) + shift)
  have hinner_v (k : ι) : ⟪e k, v⟫_ℂ = if k = m then ⟪e m, φ⟫_ℂ else 0 := by
    have hcont : Continuous fun θ : ℝ =>
        Complex.exp (-(I * ((((w m : ℝ) + shift) * θ : ℝ) : ℂ))) • ρ (su11Rot θ) φ :=
      (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id))).neg).smul ((hρ_cont φ).comp continuous_su11Rot)
    have hcomm := (innerSL ℂ (e k)).intervalIntegral_comp_comm (hcont.intervalIntegrable (μ := volume) 0 (2 * Real.pi))
    dsimp only [v]
    rw [inner_smul_right]
    change (((2 * Real.pi : ℝ) : ℂ)⁻¹) * (innerSL ℂ (e k)) (∫ θ in (0 : ℝ)..(2 * Real.pi), _) = _
    rw [← hcomm]
    have hpt (θ : ℝ) :
        (innerSL ℂ (e k)) (Complex.exp (-(I * ((((w m : ℝ) + shift) * θ : ℝ) : ℂ))) • ρ (su11Rot θ) φ) =
          Complex.exp (I * ((((w k - w m : ℤ) : ℝ) * θ : ℝ) : ℂ)) * ⟪e k, φ⟫_ℂ := by
      change ⟪e k, Complex.exp (-(I * ((((w m : ℝ) + shift) * θ : ℝ) : ℂ))) • ρ (su11Rot θ) φ⟫_ℂ = _
      rw [inner_smul_right]
      have hunit : ⟪e k, ρ (su11Rot θ) φ⟫_ℂ = ⟪ρ (su11Rot (-θ)) (e k), φ⟫_ℂ := by
        have h1 := (ρ (su11Rot θ)).inner_map_map (ρ (su11Rot (-θ)) (e k)) φ
        have hcancel : ρ (su11Rot θ) (ρ (su11Rot (-θ)) (e k)) = e k := by
          change (ρ (su11Rot θ) * ρ (su11Rot (-θ))) (e k) = e k
          rw [← map_mul, ← su11Rot_inv, mul_inv_cancel, map_one]; rfl
        rw [hcancel] at h1; exact h1
      rw [hunit, he_rot k (-θ), inner_smul_left, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    simp_rw [hpt, intervalIntegral.integral_mul_const, integral_exp_int_two_pi]
    have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
    by_cases hkm : k = m
    · subst hkm; simp only [sub_self, ↓reduceIte, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]
    · have hne : w k - w m ≠ 0 := sub_ne_zero.mpr (fun h => hkm (hw_inj h))
      simp [hkm, hne]
  let c : ℂ := ⟪e m, φ⟫_ℂ / ((‖e m‖ ^ 2 : ℝ) : ℂ)
  have hc_ne : c ≠ 0 := div_ne_zero hm (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr (he_ne m))))
  have hv_eq : v = c • e m := by
    apply sub_eq_zero.mp
    have horth : v - c • e m ∈ (Submodule.span ℂ (Set.range e)).topologicalClosureᗮ := by
      rw [Submodule.mem_orthogonal]
      have hle : (Submodule.span ℂ (Set.range e)).topologicalClosure ≤
          LinearMap.ker (innerSL ℂ (v - c • e m)).toLinearMap := by
        refine Submodule.topologicalClosure_minimal _ ?_
          (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
        rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
        change ⟪v - c • e m, e k⟫_ℂ = 0
        rw [← inner_conj_symm, inner_sub_right, hinner_v k, inner_smul_right]
        by_cases hkm : k = m
        · subst hkm
          have hnorm : ⟪e k, e k⟫_ℂ = ((‖e k‖ ^ 2 : ℝ) : ℂ) := by
            rw [inner_self_eq_norm_sq_to_K]; simp
          rw [if_pos rfl, hnorm, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr (he_ne k)))),
            sub_self, map_zero]
        · rw [if_neg hkm, he_orth k m hkm, mul_zero, sub_self, map_zero]
      intro u hu; exact inner_eq_zero_symm.mp (hle hu)
    rw [he_dense] at horth
    exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp horth _ trivial)
  rw [show e m = c⁻¹ • v by rw [hv_eq, smul_smul, inv_mul_cancel₀ hc_ne, one_smul]]
  exact K.smul_mem _ hv_mem

/-- Every `U(1)` weight eigenvector lies in either `K` or `Kᗮ`. -/
lemma su11_rot_eigen_mem_or_orth {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : SU11 →* (H →ₗᵢ[ℂ] H)) (hρ_cont : ∀ v : H, Continuous fun A : SU11 => ρ A v)
    (e : ι → H) (w : ι → ℤ) (shift : ℝ)
    (hw_inj : Function.Injective w) (he_ne : ∀ i, e i ≠ 0) (he_orth : ∀ i j, i ≠ j → ⟪e i, e j⟫_ℂ = 0)
    (he_dense : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤)
    (he_rot : ∀ i (θ : ℝ), ρ (su11Rot θ) (e i) = Complex.exp (I * ((((w i : ℝ) + shift) * θ : ℝ) : ℂ)) • e i)
    {K : Submodule ℂ H} (hK_cl : IsClosed (K : Set H))
    (hK_inv : ∀ A : SU11, ∀ v ∈ K, ρ A v ∈ K) (m : ι) :
    e m ∈ K ∨ e m ∈ Kᗮ := by
  have : CompleteSpace K := hK_cl.completeSpace_coe
  have hK_orth_inv : ∀ A : SU11, ∀ u ∈ Kᗮ, ρ A u ∈ Kᗮ := fun A u hu => by
    rw [Submodule.mem_orthogonal]; intro x hx
    have h1 := (ρ A).inner_map_map (ρ A⁻¹ x) u
    have hcancel : ρ A (ρ A⁻¹ x) = x := by
      change (ρ A * ρ A⁻¹) x = x; rw [← map_mul, mul_inv_cancel, map_one]; rfl
    rw [hcancel] at h1; rw [h1]
    exact (Submodule.mem_orthogonal _ _).mp hu _ (hK_inv A⁻¹ x hx)
  let pK : H := K.starProjection (e m)
  let pO : H := e m - pK
  have hsum : ⟪e m, pK⟫_ℂ + ⟪e m, pO⟫_ℂ ≠ 0 := by
    rw [← inner_add_right, add_sub_cancel]
    exact inner_self_ne_zero.mpr (he_ne m)
  by_cases h1 : ⟪e m, pK⟫_ℂ ≠ 0
  · exact Or.inl (su11_rot_eigen_mem ρ hρ_cont e w shift hw_inj he_ne he_orth he_dense he_rot hK_cl hK_inv
      (K.starProjection_apply_mem (e m)) h1)
  · push Not at h1
    have h2 : ⟪e m, pO⟫_ℂ ≠ 0 := by rwa [h1, zero_add] at hsum
    exact Or.inr (su11_rot_eigen_mem ρ hρ_cont e w shift hw_inj he_ne he_orth he_dense he_rot
      K.isClosed_orthogonal hK_orth_inv (K.sub_starProjection_mem_orthogonal (e m)) h2)

/-- **Master Cyclic-Mode Irreducibility Criterion for `SU(1, 1)`:**
if a single `U(1)` eigenvector `e m₀` is mapped by some `A ∈ SU(1, 1)` to a vector having nonzero
inner product with every `e k`, then `ρ` is topologically irreducible. -/
theorem su11_irred_of_cyclic_mode {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : SU11 →* (H →ₗᵢ[ℂ] H)) (hρ_cont : ∀ v : H, Continuous fun A : SU11 => ρ A v)
    (e : ι → H) (w : ι → ℤ) (shift : ℝ)
    (hw_inj : Function.Injective w) (he_ne : ∀ i, e i ≠ 0) (he_orth : ∀ i j, i ≠ j → ⟪e i, e j⟫_ℂ = 0)
    (he_dense : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤)
    (he_rot : ∀ i (θ : ℝ), ρ (su11Rot θ) (e i) = Complex.exp (I * ((((w i : ℝ) + shift) * θ : ℝ) : ℂ)) • e i)
    (m₀ : ι) (A : SU11) (hcyc : ∀ k : ι, ⟪e k, ρ A (e m₀)⟫_ℂ ≠ 0) :
    IsUnitaryIrreducible ρ := by
  refine ⟨⟨⟨e m₀, 0, he_ne m₀⟩⟩, fun K hK_cl hK_inv => ?_⟩
  by_cases hbot : K = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨φ, hφK, hφ0⟩ : ∃ φ ∈ K, φ ≠ 0 := by
      by_contra hc; push Not at hc; exact hbot (eq_bot_iff.mpr fun x hx => hc x hx)
    obtain ⟨m, hm⟩ : ∃ m : ι, ⟪e m, φ⟫_ℂ ≠ 0 := by
      by_contra hall; push Not at hall
      have horth : φ ∈ (Submodule.span ℂ (Set.range e)).topologicalClosureᗮ := by
        rw [Submodule.mem_orthogonal]
        have hle : (Submodule.span ℂ (Set.range e)).topologicalClosure ≤
            LinearMap.ker (innerSL ℂ φ).toLinearMap := by
          refine Submodule.topologicalClosure_minimal _ ?_
            (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
          rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
          change ⟪φ, e k⟫_ℂ = 0; rw [← inner_conj_symm, hall k, map_zero]
        intro u hu; exact inner_eq_zero_symm.mp (hle hu)
      rw [he_dense] at horth
      exact hφ0 (inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp horth _ trivial))
    have hemK : e m ∈ K := su11_rot_eigen_mem ρ hρ_cont e w shift hw_inj he_ne he_orth he_dense he_rot hK_cl hK_inv hφK hm
    have hem0K : e m₀ ∈ K := by
      rcases su11_rot_eigen_mem_or_orth ρ hρ_cont e w shift hw_inj he_ne he_orth he_dense he_rot hK_cl hK_inv m₀ with h | horth
      · exact h
      · exfalso
        have hAorth : ρ A (e m₀) ∈ Kᗮ := by
          rw [Submodule.mem_orthogonal]; intro x hx
          have h1 := (ρ A).inner_map_map (ρ A⁻¹ x) (e m₀)
          have hcancel : ρ A (ρ A⁻¹ x) = x := by
            change (ρ A * ρ A⁻¹) x = x; rw [← map_mul, mul_inv_cancel, map_one]; rfl
          rw [hcancel] at h1; rw [h1]
          exact (Submodule.mem_orthogonal _ _).mp horth _ (hK_inv A⁻¹ x hx)
        exact hcyc m ((Submodule.mem_orthogonal _ _).mp hAorth _ hemK)
    have hallK : ∀ k : ι, e k ∈ K := fun k =>
      su11_rot_eigen_mem ρ hρ_cont e w shift hw_inj he_ne he_orth he_dense he_rot hK_cl hK_inv
        (hK_inv A (e m₀) hem0K) (hcyc k)
    have hsub : Submodule.span ℂ (Set.range e) ≤ K := by
      rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact hallK k
    exact eq_top_iff.mpr (he_dense ▸ Submodule.topologicalClosure_minimal _ hsub hK_cl)

/-- **Ladder-Step Irreducibility Criterion for `ℤ`-Indexed `U(1)` Eigenbases:**
if every `e k` has nonzero boost derivative to `e (k + 1)` and `e (k - 1)` at `t = 0`,
then `ρ` is topologically irreducible. -/
theorem su11_irred_of_ladder_step {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ρ : SU11 →* (H →ₗᵢ[ℂ] H)) (hρ_cont : ∀ v : H, Continuous fun A : SU11 => ρ A v)
    (e : ℤ → H) (w : ℤ → ℤ) (shift : ℝ)
    (hw_inj : Function.Injective w) (he_ne : ∀ i, e i ≠ 0) (he_orth : ∀ i j, i ≠ j → ⟪e i, e j⟫_ℂ = 0)
    (he_dense : (Submodule.span ℂ (Set.range e)).topologicalClosure = ⊤)
    (he_rot : ∀ i (θ : ℝ), ρ (su11Rot θ) (e i) = Complex.exp (I * ((((w i : ℝ) + shift) * θ : ℝ) : ℂ)) • e i)
    (hstep_up : ∀ k : ℤ, ∃ c : ℂ, c ≠ 0 ∧ HasDerivAt (fun t : ℝ => ⟪e (k + 1), ρ (su11Boost t) (e k)⟫_ℂ) c 0)
    (hstep_dn : ∀ k : ℤ, ∃ c : ℂ, c ≠ 0 ∧ HasDerivAt (fun t : ℝ => ⟪e (k - 1), ρ (su11Boost t) (e k)⟫_ℂ) c 0) :
    IsUnitaryIrreducible ρ := by
  refine ⟨⟨⟨e 0, 0, he_ne 0⟩⟩, fun K hK_cl hK_inv => ?_⟩
  by_cases hbot : K = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨φ, hφK, hφ0⟩ : ∃ φ ∈ K, φ ≠ 0 := by
      by_contra hc; push Not at hc; exact hbot (eq_bot_iff.mpr fun x hx => hc x hx)
    obtain ⟨m, hm⟩ : ∃ m : ℤ, ⟪e m, φ⟫_ℂ ≠ 0 := by
      by_contra hall; push Not at hall
      have horth : φ ∈ (Submodule.span ℂ (Set.range e)).topologicalClosureᗮ := by
        rw [Submodule.mem_orthogonal]
        have hle : (Submodule.span ℂ (Set.range e)).topologicalClosure ≤
            LinearMap.ker (innerSL ℂ φ).toLinearMap := by
          refine Submodule.topologicalClosure_minimal _ ?_
            (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
          rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩
          change ⟪φ, e k⟫_ℂ = 0; rw [← inner_conj_symm, hall k, map_zero]
        intro u hu; exact inner_eq_zero_symm.mp (hle hu)
      rw [he_dense] at horth
      exact hφ0 (inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp horth _ trivial))
    have hemK : e m ∈ K := su11_rot_eigen_mem ρ hρ_cont e w shift hw_inj he_ne he_orth he_dense he_rot hK_cl hK_inv hφK hm
    have hup (k : ℤ) (hk : e k ∈ K) : e (k + 1) ∈ K := by
      rcases su11_rot_eigen_mem_or_orth ρ hρ_cont e w shift hw_inj he_ne he_orth he_dense he_rot hK_cl hK_inv (k + 1) with h | horth
      · exact h
      · exfalso; obtain ⟨c, hc0, hd⟩ := hstep_up k
        have hzero : (fun t : ℝ => ⟪e (k + 1), ρ (su11Boost t) (e k)⟫_ℂ) = fun _ => 0 :=
          funext fun t => inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp horth _ (hK_inv (su11Boost t) (e k) hk))
        rw [hzero] at hd
        exact hc0 (hd.unique (hasDerivAt_const 0 (0 : ℂ)))
    have hdn (k : ℤ) (hk : e k ∈ K) : e (k - 1) ∈ K := by
      rcases su11_rot_eigen_mem_or_orth ρ hρ_cont e w shift hw_inj he_ne he_orth he_dense he_rot hK_cl hK_inv (k - 1) with h | horth
      · exact h
      · exfalso; obtain ⟨c, hc0, hd⟩ := hstep_dn k
        have hzero : (fun t : ℝ => ⟪e (k - 1), ρ (su11Boost t) (e k)⟫_ℂ) = fun _ => 0 :=
          funext fun t => inner_eq_zero_symm.mp ((Submodule.mem_orthogonal _ _).mp horth _ (hK_inv (su11Boost t) (e k) hk))
        rw [hzero] at hd
        exact hc0 (hd.unique (hasDerivAt_const 0 (0 : ℂ)))
    have hallK (k : ℤ) : e k ∈ K := by
      have hnat_up (n : ℕ) : e (m + n) ∈ K := by
        induction n with
        | zero => simpa using hemK
        | succ n ih => rw [Nat.cast_succ, ← add_assoc]; exact hup _ ih
      have hnat_dn (n : ℕ) : e (m - n) ∈ K := by
        induction n with
        | zero => simpa using hemK
        | succ n ih => rw [Nat.cast_succ, ← sub_sub]; exact hdn _ ih
      by_cases hkm : m ≤ k
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr hkm)
        have : k = m + n := by omega
        rw [this]; exact hnat_up n
      · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr (le_of_not_ge hkm))
        have : k = m - n := by omega
        rw [this]; exact hnat_dn n
    have hsub : Submodule.span ℂ (Set.range e) ≤ K := by
      rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; exact hallK k
    exact eq_top_iff.mpr (he_dense ▸ Submodule.topologicalClosure_minimal _ hsub hK_cl)

/-! ### Section 2: Rotation Action & Negative Binomial Series Helpers -/

lemma su11Denom_rot_inv (θ : ℝ) (z : ℂ) :
    su11Denom (su11Rot θ)⁻¹ z = Complex.exp (((θ / 2 : ℝ) : ℂ) * I) := by
  rw [su11Rot_inv]; simp only [su11Denom, mobiusDenom, su11Rot, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, zero_add]
  congr 1; push_cast; ring

lemma su11Act_rot_inv (θ : ℝ) (z : ℂ) :
    su11Act (su11Rot θ)⁻¹ z = Complex.exp (-((θ : ℂ) * I)) * z := by
  rw [su11Rot_inv]
  simp only [su11Act, mobiusAct, mobiusDenom, su11Rot, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, zero_mul, zero_add, add_zero]
  rw [div_eq_mul_inv, ← Complex.exp_neg, mul_right_comm, ← Complex.exp_add]
  congr 2; push_cast; ring

lemma su11CircleMap_rot_inv (θ : ℝ) (x : SU11Circle) :
    su11CircleMap (su11Rot θ)⁻¹ x = x - (θ : SU11Circle) := by
  apply circleToℂ_injective
  rw [circleToℂ_su11CircleMap, su11Act_rot_inv]
  induction x using QuotientAddGroup.induction_on with | H a =>
  change Complex.exp (-((θ : ℂ) * I)) * circleParam a = circleParam (a - θ)
  simp only [circleParam, ← Complex.exp_add]; congr 1; push_cast; ring

/-- `su11Rot θ` acts diagonally on every Fourier mode `e_k` in `su11PrincipalRep s ε`. -/
lemma su11PrincipalRep_rot (s : ℝ) (ε : Bool) (k : ℤ) (θ : ℝ) :
    su11PrincipalRep s ε (su11Rot θ) (su11FourierVec k) =
      Complex.exp (I * ((((-k : ℤ) : ℝ) + (if ε then -(1 / 2 : ℝ) else 0)) * θ : ℝ)) • su11FourierVec k := by
  apply Lp.ext
  let c : ℂ := Complex.exp (I * ((((-k : ℤ) : ℝ) + (if ε then -(1 / 2 : ℝ) else 0)) * θ : ℝ))
  filter_upwards [su11PrincipalRep_coeFn s ε (su11Rot θ) (su11FourierVec k),
    (qmp_su11CircleMap (su11Rot θ)⁻¹).ae_eq_comp (coeFn_fourierLp (T := 2 * Real.pi) (p := 2) (n := k)),
    Lp.coeFn_smul c (su11FourierVec k),
    coeFn_fourierLp (T := 2 * Real.pi) (p := 2) (n := k)] with x hact hf hsm hf0
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at hf hsm
  rw [hact, hf, hsm, hf0, su11Denom_rot_inv, fourier_eq_circleToℂ_zpow, fourier_eq_circleToℂ_zpow,
    circleToℂ_su11CircleMap, su11Act_rot_inv, mul_zpow, ← Complex.exp_int_mul]
  have hnorm : ‖Complex.exp (((θ / 2 : ℝ) : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I (θ / 2)
  have hps : su11PSChar s ε (Complex.exp (((θ / 2 : ℝ) : ℂ) * I)) =
      if ε then Complex.exp (-(I * (((1 / 2 : ℝ) * θ : ℝ) : ℂ))) else 1 := by
    simp only [su11PSChar, Complex.exp_ne_zero, ↓reduceIte, hnorm, inv_one, Complex.ofReal_one,
      Real.log_one, mul_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul, div_one]
    cases ε
    · simp
    · simp only [↓reduceIte, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
      congr 1; push_cast; ring
  rw [hps]; dsimp only [c]
  cases ε <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul, add_zero, ← mul_assoc, ← Complex.exp_add] <;>
    (congr 2; push_cast; ring)

private lemma telescope_choose_sum {R : Type*} [CommRing R] (k : ℕ) (hk : 1 ≤ k) (z : R) (N : ℕ) :
    (1 - z) * ∑ m ∈ Finset.range (N + 1), (Nat.choose (m + k) m : R) * z ^ m =
      (∑ m ∈ Finset.range (N + 1), (Nat.choose (m + k - 1) m : R) * z ^ m) -
        (Nat.choose (N + k) N : R) * z ^ (N + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ (fun m => (Nat.choose (m + k) m : R) * z ^ m) (n + 1), mul_add, ih,
      Finset.sum_range_succ (fun m => (Nat.choose (m + k - 1) m : R) * z ^ m) (n + 1)]
    have hpas : (Nat.choose (n + 1 + k) (n + 1) : R) =
        (Nat.choose (n + k) n : R) + (Nat.choose (n + 1 + k - 1) (n + 1) : R) := by
      have h1 : n + 1 + k = (n + k) + 1 := by omega
      have h2 : n + 1 + k - 1 = n + k := by omega
      rw [h2, h1, Nat.choose_succ_succ, Nat.cast_add]
    rw [hpas, pow_succ]; ring

private lemma summable_choose_mul_pow (n : ℕ) (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun m : ℕ => (Nat.choose (m + n - 1) m : ℝ) * r ^ m := by
  have hbound : ∀ k : ℕ, 1 ≤ k → ∀ N : ℕ,
      ∑ m ∈ Finset.range N, (Nat.choose (m + k - 1) m : ℝ) * r ^ m ≤ ((1 - r) ^ k)⁻¹ := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro N
      have h1 := ((summable_geometric_of_lt_one hr0 hr1).sum_le_tsum (Finset.range N)
        (fun _ _ => pow_nonneg hr0 _)).trans_eq (tsum_geometric_of_lt_one hr0 hr1)
      simpa [one_div] using h1
    | succ k hk ih =>
      intro N
      cases N with
      | zero => simp; exact pow_nonneg (sub_pos.mpr hr1).le _
      | succ M =>
        have htel := telescope_choose_sum k hk r M
        have hpos : 0 < 1 - r := sub_pos.mpr hr1
        have hle1 : (1 - r) * ∑ m ∈ Finset.range (M + 1), (Nat.choose (m + k) m : ℝ) * r ^ m ≤
            ∑ m ∈ Finset.range (M + 1), (Nat.choose (m + k - 1) m : ℝ) * r ^ m := by
          rw [htel]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.choose (M + k) M)) (pow_nonneg hr0 (M + 1))]
        have hle2 := hle1.trans (ih (M + 1))
        have heq : ∀ m, m + (k + 1) - 1 = m + k := fun m => by omega
        simp_rw [heq]
        rw [pow_succ', mul_inv]
        exact (le_inv_mul_iff₀ hpos).mpr hle2
  exact summable_of_sum_range_le (fun _ => by positivity) (hbound n hn)

/-- Exact negative binomial power series `(1 - w)^{-n} = ∑_{m=0}^∞ C(m + n - 1, m) w^m` for `‖w‖ < 1`, `n ≥ 1`. -/
lemma hasSum_inv_one_sub_pow (n : ℕ) (hn : 1 ≤ n) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun m : ℕ => ((Nat.choose (m + n - 1) m : ℝ) : ℂ) * w ^ m) (((1 - w) ^ n)⁻¹) := by
  have h1w : (1 - w : ℂ) ≠ 0 := by
    intro h0; have : w = 1 := by linear_combination -h0
    rw [this, norm_one] at hw; exact lt_irrefl _ hw
  induction n, hn using Nat.le_induction with
  | base => simpa using hasSum_geometric_of_norm_lt_one hw
  | succ k hk ih =>
    have hsum_norm : Summable fun m : ℕ => ‖((Nat.choose (m + (k + 1) - 1) m : ℝ) : ℂ) * w ^ m‖ :=
      (summable_choose_mul_pow (k + 1) (by omega) (norm_nonneg w) hw).congr fun m => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Nat.cast_nonneg _), norm_pow]
    have hsum : Summable fun m : ℕ => ((Nat.choose (m + (k + 1) - 1) m : ℝ) : ℂ) * w ^ m :=
      Summable.of_norm hsum_norm
    have htend_lhs := (hsum.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)).const_mul (1 - w)
    have htend_rhs_1 := ih.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
    have htend_tail : Filter.Tendsto (fun N : ℕ => ((Nat.choose (N + k) N : ℝ) : ℂ) * w ^ (N + 1)) Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto (fun m : ℕ => ((Nat.choose (m + (k + 1) - 1) m : ℝ) : ℂ) * w ^ m) Filter.atTop (nhds 0) :=
        hsum.tendsto_atTop_zero
      simpa [pow_succ, mul_assoc] using h0.mul_const w
    have htend_rhs := htend_rhs_1.sub htend_tail
    rw [sub_zero] at htend_rhs
    have heq_fn : (fun N : ℕ => (1 - w) * ∑ m ∈ Finset.range (N + 1), ((Nat.choose (m + (k + 1) - 1) m : ℝ) : ℂ) * w ^ m) =
        fun N : ℕ => (∑ m ∈ Finset.range (N + 1), ((Nat.choose (m + k - 1) m : ℝ) : ℂ) * w ^ m) -
          ((Nat.choose (N + k) N : ℝ) : ℂ) * w ^ (N + 1) := funext fun N => by
      have h1 : ∀ m, m + (k + 1) - 1 = m + k := fun m => by omega
      simp_rw [h1]
      simpa using telescope_choose_sum k hk w N
    have hlim_eq : (1 - w) * (∑' m : ℕ, ((Nat.choose (m + (k + 1) - 1) m : ℝ) : ℂ) * w ^ m) = ((1 - w) ^ k)⁻¹ :=
      tendsto_nhds_unique (heq_fn ▸ htend_lhs) htend_rhs
    have htsum : ∑' m : ℕ, ((Nat.choose (m + (k + 1) - 1) m : ℝ) : ℂ) * w ^ m = ((1 - w) ^ (k + 1))⁻¹ := by
      apply mul_left_cancel₀ h1w
      rw [hlim_eq, pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ h1w, one_mul]
    rw [← htsum]; exact hsum.hasSum


end
end SymmetryPhysics.Spacetime.Wigner
