/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.GeneralizedSymmetries.HigherForm.FractionalInstanton.NonTorusFractionalInstantons.SphereWindingTransitions

/-!
# Genuine Topological Non-Lifting Obstructions for `PSU(N)` and `SO(M)` Bundles

This module proves directly from the smooth transition functions on `ℝ² \ {0}` the exact
necessary-and-sufficient topological obstructions to lifting principal `PSU(N)` bundles to
`SU(N)` and principal `SO(M)` bundles to `Spin(M)`:

1. **`PSU(N) → SU(N)` Non-Lifting Obstruction (`puSphereTransition_lifts_to_SU_iff`, `N ≥ 2`):**
   `puSphereTransition N m` lifts to a continuous `SU(N)` transition on `ℝ² \ {0}` inducing the
   same adjoint action **if and only if `N ∣ m`**.
2. **`SO(M) → Spin(M)` Non-Lifting Obstruction (`soSphereTransition_lifts_to_Spin_iff`, `M ≥ 3`):**
   `soSphereTransition hM m` lifts to a continuous `CompactSpin M` transition on `ℝ² \ {0}`
   (continuous under every linear coordinate functional `Cl M →ₗ[ℝ] ℝ`) **if and only if `2 ∣ m`**.
3. **Explicit Slit-Plane Local Lifts & Center Cocycle Jumps:**
   Explicit local lifts on the right and left slit planes `ℝ² \ ℝ_{≤0}` and `ℝ² \ ℝ_{≥0}` agree
   on `{y > 0}` and differ on `{y < 0}` by the exact nontrivial center elements
   `exp(2π i m / N) • I_N ∈ Z(SU(N))` and `(spinNegOne M)^m ∈ Z(Spin(M))`.
-/

open _root_.Topology

namespace SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.NonTorusFractionalInstantons

open Matrix Complex Real Filter Set SymmetryPhysics.CompactLie.Spin CliffordAlgebra
open SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton
open scoped Matrix BigOperators Real

noncomputable section

/-! ### 1. `PSU(N) → SU(N)` Non-Lifting Obstruction (`↔ N ∣ m`) -/

private lemma scalar_of_comm_all {N : ℕ} (hN : 1 ≤ N) {A : Matrix (Fin N) (Fin N) ℂ}
    (hcomm : ∀ X : Matrix (Fin N) (Fin N) ℂ, A * X = X * A) :
    ∃ c : ℂ, A = c • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  let i0 : Fin N := ⟨0, by omega⟩
  refine ⟨A i0 i0, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst hij
    have hc := congrFun (congrFun (hcomm (Matrix.single i i0 (1 : ℂ))) i) i0
    simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      ite_mul, one_mul, zero_mul, true_and, and_true] at hc
    rw [Finset.sum_ite_eq, Finset.sum_ite_eq, if_pos (Finset.mem_univ i),
      if_pos (Finset.mem_univ i0)] at hc
    simp [hc]
  · have hc := congrFun (congrFun (hcomm (Matrix.single j j (1 : ℂ))) i) j
    simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply, mul_ite, mul_one, mul_zero,
      ite_mul, one_mul, zero_mul, and_true] at hc
    have hR : (∑ k : Fin N, if j = i ∧ j = k then A k j else 0) = 0 :=
      Finset.sum_eq_zero fun _ _ => by simp [Ne.symm hij]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ j), hR] at hc
    simp [hc, Matrix.one_apply_ne hij]

private lemma constant_of_continuous_roots_of_unity {N : ℕ} (hN : 1 ≤ N)
    {f : ℝ → ℂ} (hf : Continuous f) (hpow : ∀ t : ℝ, f t ^ N = 1) :
    ∀ t : ℝ, f t = f 0 := by
  let S : Set ℂ := {w : ℂ | w ^ N = 1}
  have hpoly_ne : (Polynomial.X ^ N - 1 : Polynomial ℂ) ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Polynomial ℂ => p.coeff N) h0
    have hc1 : (1 : Polynomial ℂ).coeff N = 0 := by
      rw [Polynomial.coeff_one, if_neg (by omega)]
    simp [Polynomial.coeff_sub, Polynomial.coeff_X_pow, hc1] at hc
  have hS_fin : S.Finite := by
    have hsub : S ⊆ ((Polynomial.X ^ N - 1 : Polynomial ℂ).roots.toFinset : Set ℂ) := by
      intro w hw
      rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpoly_ne]
      simp [Polynomial.IsRoot, sub_eq_zero.mpr hw]
    exact (Finset.finite_toSet _).subset hsub
  have hcl_eq : IsClosed {t : ℝ | f t = f 0} :=
    isClosed_eq hf continuous_const
  have hcl_ne : IsClosed {t : ℝ | f t ≠ f 0} := by
    have heq : {t : ℝ | f t ≠ f 0} = f ⁻¹' (S \ {f 0}) := by
      ext t; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun h => ⟨hpow t, h⟩, fun h => h.2⟩
    rw [heq]
    exact (hS_fin.sdiff).isClosed.preimage hf
  have hopen_eq : IsOpen {t : ℝ | f t = f 0} := by
    have heq : {t : ℝ | f t = f 0} = {t : ℝ | f t ≠ f 0}ᶜ := by ext t; simp
    rw [heq]; exact hcl_ne.isOpen_compl
  have hclopen : IsClopen {t : ℝ | f t = f 0} := ⟨hcl_eq, hopen_eq⟩
  rcases isClopen_iff.mp hclopen with h0 | huniv
  · exfalso; exact Set.eq_empty_iff_forall_notMem.mp h0 0 rfl
  · intro t; have ht : t ∈ {s : ℝ | f s = f 0} := by rw [huniv]; exact Set.mem_univ t
    exact ht

/-- **Genuine `PSU(N) → SU(N)` Non-Lifting Obstruction on `ℝ² \ {0}` (Exact `↔`):**
For every `N ≥ 2` and `m ∈ ℤ`, the smooth `PU(N)` transition `puSphereTransition N m` lifts to a
continuous `SU(N)` transition function on `ℝ² \ {0}` inducing the same adjoint action **if and
only if `N ∣ m`**. -/
theorem puSphereTransition_lifts_to_SU_iff {N : ℕ} (hN : 2 ≤ N) (m : ℤ) :
    (∃ g : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ,
      ContinuousOn g {z | z ≠ 0} ∧
      (∀ z, z ≠ 0 → g z ∈ Matrix.specialUnitaryGroup (Fin N) ℂ) ∧
      (∀ z, z ≠ 0 → ∀ X : Matrix (Fin N) (Fin N) ℂ,
        g z * X * (g z)ᴴ =
          puSphereTransition N m z.1 z.2 * X * (puSphereTransition N m z.1 z.2)ᴴ)) ↔
    (N : ℤ) ∣ m := by
  constructor
  · rintro ⟨g, hg_cont, hg_su, hg_ad⟩
    have hscalar : ∀ z : ℝ × ℝ, z ≠ 0 →
        ∃ c : ℂ, g z = c • puSphereTransition N m z.1 z.2 := by
      intro z hz
      let u := puSphereTransition N m z.1 z.2
      have hu_unit : u * uᴴ = 1 := (puSphereTransition_mem_unitary N m hz).2
      have hu_unit' : uᴴ * u = 1 := (puSphereTransition_mem_unitary N m hz).1
      have hg_unit : (g z)ᴴ * g z = 1 := (hg_su z hz).1.1
      have hcomm : ∀ X : Matrix (Fin N) (Fin N) ℂ, (uᴴ * g z) * X = X * (uᴴ * g z) := by
        intro X
        have h1 := hg_ad z hz X
        have h2 := congrArg (fun M => uᴴ * M * g z) h1
        rw [Matrix.mul_assoc, Matrix.mul_assoc, hg_unit, Matrix.mul_one] at h2
        have hR : uᴴ * (u * X * uᴴ) * g z = X * (uᴴ * g z) := by
          calc uᴴ * (u * X * uᴴ) * g z
              = (uᴴ * u) * X * (uᴴ * g z) := by simp only [Matrix.mul_assoc]
            _ = X * (uᴴ * g z) := by rw [hu_unit', Matrix.one_mul]
        rw [hR] at h2
        simpa only [Matrix.mul_assoc] using h2
      obtain ⟨c, hc⟩ := scalar_of_comm_all (by omega : 1 ≤ N) hcomm
      refine ⟨c, ?_⟩
      calc g z = (u * uᴴ) * g z := by rw [hu_unit, Matrix.one_mul]
        _ = u * (uᴴ * g z) := Matrix.mul_assoc _ _ _
        _ = u * (c • 1) := by rw [hc]
        _ = c • u := by rw [Matrix.mul_smul, Matrix.mul_one]
    let i0 : Fin N := ⟨0, by omega⟩
    let lam : ℝ × ℝ → ℂ := fun z => g z i0 i0
    have hlam_eq : ∀ z, z ≠ 0 → g z = lam z • puSphereTransition N m z.1 z.2 := by
      intro z hz
      obtain ⟨c, hc⟩ := hscalar z hz
      have h0 : lam z = c := by
        dsimp [lam]; rw [hc, Matrix.smul_apply, smul_eq_mul]
        unfold puSphereTransition
        rw [Matrix.diagonal_apply_eq, if_neg (by dsimp [i0]; omega), mul_one]
      rwa [h0]
    have hlam_pow : ∀ z, z ≠ 0 → lam z ^ N = unitCirclePow m z.1 z.2 := by
      intro z hz
      have hdet1 : (g z).det = 1 := (hg_su z hz).2
      rw [hlam_eq z hz, Matrix.det_smul, Fintype.card_fin,
        puSphereTransition_det (by omega) m z.1 z.2] at hdet1
      have hmul := congrArg (· * unitCirclePow m z.1 z.2) hdet1
      rw [one_mul, mul_assoc, ← unitCirclePow_add (-m) m hz, neg_add_cancel,
        unitCirclePow_zero, mul_one] at hmul
      exact hmul
    let γ : ℝ → ℝ × ℝ := fun t => (Real.cos t, Real.sin t)
    have hγ_ne : ∀ t : ℝ, γ t ≠ 0 := fun t h => by
      have hc : Real.cos t = 0 := congrArg Prod.fst h
      have hs : Real.sin t = 0 := congrArg Prod.snd h
      have := Real.cos_sq_add_sin_sq t; rw [hc, hs] at this; norm_num at this
    have hγ_cont : Continuous γ := Real.continuous_cos.prodMk Real.continuous_sin
    have hlam_contOn : ContinuousOn lam {z | z ≠ 0} :=
      continuousOn_pi.mp (continuousOn_pi.mp hg_cont i0) i0
    have hlam_cont : Continuous (fun t : ℝ => lam (γ t)) :=
      hlam_contOn.comp_continuous hγ_cont hγ_ne
    let f : ℝ → ℂ := fun t => lam (γ t) * Complex.exp (-((m : ℂ) * (t : ℂ) * I) / (N : ℂ))
    have hf_cont : Continuous f :=
      hlam_cont.mul (Complex.continuous_exp.comp
        (((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).neg.div_const _))
    have hf_pow : ∀ t : ℝ, f t ^ N = 1 := fun t => by
      dsimp only [f]
      rw [mul_pow, hlam_pow (γ t) (hγ_ne t), unitCirclePow_cos_sin, ← Complex.exp_nat_mul]
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [← Complex.exp_add]
      have hzero : (m : ℂ) * (t : ℂ) * I + (N : ℂ) * (-((m : ℂ) * (t : ℂ) * I) / (N : ℂ)) = 0 := by
        field_simp [hN0]; ring
      rw [hzero, Complex.exp_zero]
    have hconst := constant_of_continuous_roots_of_unity (by omega : 1 ≤ N) hf_cont hf_pow (2 * π)
    have hγ2pi : γ (2 * π) = γ 0 := by simp [γ, Real.cos_two_pi, Real.sin_two_pi]
    have hlam0_ne : lam (γ 0) ≠ 0 := by
      intro h0
      have hp := hlam_pow (γ 0) (hγ_ne 0)
      rw [h0, zero_pow (by omega : N ≠ 0)] at hp
      exact unitCirclePow_ne_zero m (hγ_ne 0) hp.symm
    dsimp only [f] at hconst
    rw [hγ2pi, Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, zero_div, Complex.exp_zero,
      mul_one] at hconst
    have hexp1 : Complex.exp (-((m : ℂ) * ((2 * π : ℝ) : ℂ) * I) / (N : ℂ)) = 1 :=
      mul_left_cancel₀ hlam0_ne (by rw [mul_one]; exact hconst)
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp1
    have h2piI : (2 : ℂ) * (π : ℂ) * I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero)) Complex.I_ne_zero
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrat : (-(m : ℂ)) = (N : ℂ) * (k : ℂ) := by
      apply mul_right_cancel₀ h2piI
      have h1 := congrArg (· * (N : ℂ)) hk
      have hL : -((m : ℂ) * ((2 * π : ℝ) : ℂ) * I) / (N : ℂ) * (N : ℂ) =
          -(m : ℂ) * (2 * (π : ℂ) * I) := by push_cast; field_simp [hN0]
      rw [hL] at h1
      calc -(m : ℂ) * (2 * (π : ℂ) * I) = (k : ℂ) * (2 * (π : ℂ) * I) * (N : ℂ) := h1
        _ = (N : ℂ) * (k : ℂ) * (2 * (π : ℂ) * I) := by ring
    have hint : -m = (N : ℤ) * k := by exact_mod_cast hrat
    exact ⟨-k, by linarith⟩
  · rintro ⟨k, hk⟩
    let g : ℝ × ℝ → Matrix (Fin N) (Fin N) ℂ :=
      fun z => unitCirclePow k z.1 z.2 • puSphereTransition N m z.1 z.2
    refine ⟨g, (continuousOn_unitCirclePow k).smul ?_, ?_, ?_⟩
    · refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
      unfold puSphereTransition
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq]
        split_ifs
        · exact continuousOn_unitCirclePow (-m)
        · exact continuousOn_const
      · simp only [Matrix.diagonal_apply_ne _ hij]; exact continuousOn_const
    · intro z hz
      rw [Matrix.mem_specialUnitaryGroup_iff]
      refine ⟨?_, ?_⟩
      · rw [Matrix.mem_unitaryGroup_iff]
        change g z * (g z)ᴴ = 1
        dsimp only [g]
        rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
          star_unitCirclePow k hz, ← unitCirclePow_add k (-k) hz, add_neg_cancel,
          unitCirclePow_zero, one_smul, puSphereTransition_conjTranspose N m hz,
          puSphereTransition_mul_inv N m hz]
      · dsimp only [g]
        rw [Matrix.det_smul, Fintype.card_fin, puSphereTransition_det (by omega) m z.1 z.2,
          show unitCirclePow k z.1 z.2 ^ N = unitCirclePow m z.1 z.2 by
            unfold unitCirclePow; rw [← zpow_natCast, ← _root_.zpow_mul, hk, mul_comm],
          ← unitCirclePow_add m (-m) hz, add_neg_cancel, unitCirclePow_zero]
    · intro z hz X
      dsimp only [g]
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        star_unitCirclePow k hz, ← unitCirclePow_add k (-k) hz, add_neg_cancel,
        unitCirclePow_zero, one_smul]

/-! ### 2. `SO(M) → Spin(M)` Non-Lifting Obstruction (`↔ 2 ∣ m`) -/

private lemma exterior_algebraMap_injective (M : ℕ) :
    Function.Injective (algebraMap ℝ (ExteriorAlgebra ℝ (Fin M → ℝ))) := fun a b h => by
  have h1 : (equivExterior (negSqQ M)).symm (algebraMap ℝ (ExteriorAlgebra ℝ (Fin M → ℝ)) a) =
      (equivExterior (negSqQ M)).symm (algebraMap ℝ (ExteriorAlgebra ℝ (Fin M → ℝ)) b) :=
    congrArg _ h
  have hL : (equivExterior (negSqQ M)).symm (algebraMap ℝ (ExteriorAlgebra ℝ (Fin M → ℝ)) a) =
      algebraMap ℝ (Cl M) a := by
    apply (equivExterior (negSqQ M)).injective
    simp [equivExterior, changeForm_algebraMap]
  have hR : (equivExterior (negSqQ M)).symm (algebraMap ℝ (ExteriorAlgebra ℝ (Fin M → ℝ)) b) =
      algebraMap ℝ (Cl M) b := by
    apply (equivExterior (negSqQ M)).injective
    simp [equivExterior, changeForm_algebraMap]
  rw [hL, hR] at h1
  exact algebraMap_cl_injective M h1

/-- Degree-0 real scalar projection `Cl M →ₗ[ℝ] ℝ` via the Clifford–exterior isomorphism. -/
def clScalarPart (M : ℕ) : Cl M →ₗ[ℝ] ℝ :=
  let 𝒜 : ℕ → Submodule ℝ (ExteriorAlgebra ℝ (Fin M → ℝ)) := fun k => ⋀[ℝ]^k (Fin M → ℝ)
  let e0 : 𝒜 0 →ₗ[ℝ] ℝ :=
    { toFun := fun v =>
        Classical.choose (Submodule.mem_one.mp (by simpa [𝒜, pow_zero] using v.2))
      map_add' := fun u v => by
        have hu := Classical.choose_spec (Submodule.mem_one.mp (by simpa [𝒜, pow_zero] using u.2))
        have hv := Classical.choose_spec (Submodule.mem_one.mp (by simpa [𝒜, pow_zero] using v.2))
        have huv := Classical.choose_spec
          (Submodule.mem_one.mp (by simpa [𝒜, pow_zero] using (u + v).2))
        apply exterior_algebraMap_injective M
        rw [map_add, hu, hv, huv]
      map_smul' := fun r u => by
        have hu := Classical.choose_spec (Submodule.mem_one.mp (by simpa [𝒜, pow_zero] using u.2))
        have hru := Classical.choose_spec
          (Submodule.mem_one.mp (by simpa [𝒜, pow_zero] using (r • u).2))
        apply exterior_algebraMap_injective M
        rw [RingHom.id_apply, smul_eq_mul, map_mul, hu, hru, ← Algebra.smul_def] }
  e0.comp ((DirectSum.component ℝ ℕ (fun k => 𝒜 k) 0).comp
    ((DirectSum.decomposeLinearEquiv 𝒜).toLinearMap.comp (equivExterior (negSqQ M)).toLinearMap))

lemma clScalarPart_algebraMap (M : ℕ) (c : ℝ) :
    clScalarPart M (algebraMap ℝ (Cl M) c) = c := by
  let 𝒜 : ℕ → Submodule ℝ (ExteriorAlgebra ℝ (Fin M → ℝ)) := fun k => ⋀[ℝ]^k (Fin M → ℝ)
  apply exterior_algebraMap_injective M
  have h1 : equivExterior (negSqQ M) (algebraMap ℝ (Cl M) c) =
      algebraMap ℝ (ExteriorAlgebra ℝ (Fin M → ℝ)) c := by
    simp [equivExterior, changeForm_algebraMap]
  have hmem : algebraMap ℝ (ExteriorAlgebra ℝ (Fin M → ℝ)) c ∈ 𝒜 0 := by
    simp only [𝒜, pow_zero]; exact Submodule.mem_one.mpr ⟨c, rfl⟩
  have hdec : DirectSum.decomposeLinearEquiv 𝒜 (algebraMap ℝ (ExteriorAlgebra ℝ (Fin M → ℝ)) c) =
      DirectSum.of (fun k => 𝒜 k) 0 ⟨algebraMap ℝ (ExteriorAlgebra ℝ (Fin M → ℝ)) c, hmem⟩ :=
    DirectSum.decompose_coe 𝒜 ⟨algebraMap ℝ (ExteriorAlgebra ℝ (Fin M → ℝ)) c, hmem⟩
  have hcomp : ((DirectSum.component ℝ ℕ (fun k => 𝒜 k) 0)
      (DirectSum.decomposeLinearEquiv 𝒜 (equivExterior (negSqQ M) (algebraMap ℝ (Cl M) c)))).1 =
      algebraMap ℝ (ExteriorAlgebra ℝ (Fin M → ℝ)) c := by
    rw [h1, hdec]
    change ((DirectSum.of (fun k => 𝒜 k) 0
      ⟨algebraMap ℝ (ExteriorAlgebra ℝ (Fin M → ℝ)) c, hmem⟩) 0).1 = _
    rw [DirectSum.of_eq_same]
  unfold clScalarPart
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← hcomp]
  exact Classical.choose_spec (Submodule.mem_one.mp (by
    simpa [𝒜, pow_zero] using ((DirectSum.component ℝ ℕ (fun k => 𝒜 k) 0)
      ((DirectSum.decomposeLinearEquiv 𝒜)
        ((equivExterior (negSqQ M)) ((algebraMap ℝ (Cl M)) c)))).2))

lemma clScalarPart_one (M : ℕ) : clScalarPart M 1 = 1 := by
  simpa using clScalarPart_algebraMap M 1

lemma clScalarPart_neg_one (M : ℕ) : clScalarPart M (-1) = -1 := by
  simpa using clScalarPart_algebraMap M (-1)

private lemma spinBlockRot_fin1 {M : ℕ} (hM : 2 * 1 ≤ M) (θ : Fin 1 → ℝ) :
    spinBlockRot hM θ = spinBlockGivens hM 0 (θ 0) := by
  unfold spinBlockRot
  rw [show List.finRange 1 = [0] by decide]
  simp

/-- **Genuine `SO(M) → Spin(M)` Non-Lifting Obstruction on `ℝ² \ {0}` (Exact `↔`):**
For every `M ≥ 3` and `m ∈ ℤ`, the smooth `SO(M)` transition `soSphereTransition hM m` lifts to a
continuous `CompactSpin M` transition function on `ℝ² \ {0}` (continuous under every linear
coordinate functional `φ : Cl M →ₗ[ℝ] ℝ`) **if and only if `2 ∣ m`**. -/
theorem soSphereTransition_lifts_to_Spin_iff {M : ℕ} (hM : 3 ≤ M) (m : ℤ) :
    (∃ s : ℝ × ℝ → CompactSpin M,
      (∀ φ : Cl M →ₗ[ℝ] ℝ, ContinuousOn (fun z => φ (s z).1.val) {z | z ≠ 0}) ∧
      (∀ z, z ≠ 0 →
        (spinCoverHom M (s z)).1.1 = soSphereTransition (by omega : 2 * 1 ≤ M) m z.1 z.2)) ↔
    (2 : ℤ) ∣ m := by
  have h2M : 2 * 1 ≤ M := by omega
  constructor
  · rintro ⟨s, hs_cont, hs_cov⟩
    let γ : ℝ → ℝ × ℝ := fun t => (Real.cos t, Real.sin t)
    have hγ_ne : ∀ t : ℝ, γ t ≠ 0 := fun t h => by
      have hc : Real.cos t = 0 := congrArg Prod.fst h
      have hs : Real.sin t = 0 := congrArg Prod.snd h
      have := Real.cos_sq_add_sin_sq t; rw [hc, hs] at this; norm_num at this
    have hγ_cont : Continuous γ := Real.continuous_cos.prodMk Real.continuous_sin
    let path : ℝ → CompactSpin M := fun t => spinBlockRot h2M (fun _ => (m : ℝ) * t)
    let q : ℝ → CompactSpin M := fun t => (s (γ t))⁻¹ * path t
    have hq_ker : ∀ t : ℝ, q t = 1 ∨ q t = spinNegOne M (by omega) := fun t => by
      rw [← ker_spinCoverHom (by omega : 2 ≤ M)]
      have hcov_eq : spinCoverHom M (path t) = spinCoverHom M (s (γ t)) := by
        apply Subtype.ext; apply Subtype.ext
        rw [spinCoverHom_spinBlockRot h2M _, hs_cov (γ t) (hγ_ne t), soSphereTransition_cos_sin]
      dsimp only [q]; rw [map_mul, map_inv, hcov_eq, inv_mul_cancel]
    let B : Cl M := clι M (basisVec ⟨0, by omega⟩) * clι M (basisVec ⟨1, by omega⟩)
    let φ₁ : Cl M →ₗ[ℝ] ℝ := (clScalarPart M).comp (CliffordAlgebra.reverse (Q := negSqQ M))
    let φ₂ : Cl M →ₗ[ℝ] ℝ :=
      (clScalarPart M).comp ((LinearMap.mulRight ℝ B).comp (CliffordAlgebra.reverse (Q := negSqQ M)))
    let f : ℝ → ℝ := fun t => clScalarPart M (q t).1.val
    have hf_eq : ∀ t : ℝ,
        f t = Real.cos ((m : ℝ) * t / 2) * φ₁ (s (γ t)).1.val +
              Real.sin ((m : ℝ) * t / 2) * φ₂ (s (γ t)).1.val := fun t => by
      have hqval : (q t).1.val = (s (γ t)).1.inv * (path t).1.val := rfl
      have hrev : (s (γ t)).1.inv = CliffordAlgebra.reverse (s (γ t)).1.val :=
        (spin_reverse (s (γ t))).symm
      have hpval : (path t).1.val =
          Real.cos ((m : ℝ) * t / 2) • (1 : Cl M) + Real.sin ((m : ℝ) * t / 2) • B := by
        dsimp only [path]; rw [spinBlockRot_fin1, spinBlockGivens_val]; rfl
      dsimp only [f]
      rw [hqval, hrev, hpval, mul_add, mul_smul_comm, mul_smul_comm, mul_one,
        map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rfl
    have hf_cont : Continuous f := by
      have heq : f = fun t => Real.cos ((m : ℝ) * t / 2) * φ₁ (s (γ t)).1.val +
          Real.sin ((m : ℝ) * t / 2) * φ₂ (s (γ t)).1.val := funext hf_eq
      rw [heq]
      exact ((Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const 2)).mul
        ((hs_cont φ₁).comp_continuous hγ_cont hγ_ne)).add
        ((Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const 2)).mul
          ((hs_cont φ₂).comp_continuous hγ_cont hγ_ne))
    have hf_pm : ∀ t : ℝ, f t = 1 ∨ f t = -1 := fun t => by
      rcases hq_ker t with h1 | hneg
      · left; dsimp only [f]; rw [h1]; exact clScalarPart_one M
      · right; dsimp only [f]; rw [hneg]; exact clScalarPart_neg_one M
    have hf_const : ∀ t : ℝ, f t = f 0 := fun t => by
      have hC : Continuous (fun s : ℝ => (f s : ℂ)) := Complex.continuous_ofReal.comp hf_cont
      have hpow : ∀ s : ℝ, ((f s : ℂ)) ^ 2 = 1 := fun s => by
        rcases hf_pm s with h1 | h1 <;> rw [h1] <;> norm_num
      exact Complex.ofReal_injective
        (constant_of_continuous_roots_of_unity (N := 2) (by omega) hC hpow t)
    have h2pi := hf_const (2 * π)
    have hq0 : q 0 = (s (1, 0))⁻¹ := by
      dsimp only [q, γ, path]
      rw [Real.cos_zero, Real.sin_zero, spinBlockRot_fin1]
      simp [spinBlockGivens_zero]
    have hq2pi : q (2 * π) = (s (1, 0))⁻¹ * (spinNegOne M (by omega)) ^ m := by
      dsimp only [q, γ, path]
      rw [Real.cos_two_pi, Real.sin_two_pi]
      congr 1
      have hfn : (fun _ : Fin 1 => (m : ℝ) * (2 * π)) = fun _ => 2 * π * (m : ℝ) := by
        funext _; ring
      rw [hfn, spinBlockRot_two_pi_int h2M (by omega) (fun _ => m)]; simp
    have hne0 : f 0 ≠ 0 := by rcases hf_pm 0 with h1 | h1 <;> rw [h1] <;> norm_num
    rcases Int.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k, by linarith⟩
    · exfalso
      have hpow_neg : (spinNegOne M (by omega)) ^ m = spinNegOne M (by omega) := by
        have hsq : (spinNegOne M (by omega)) ^ (2 : ℤ) = 1 := by
          rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, sq]; exact spinNegOne_sq (by omega)
        rw [hk, _root_.zpow_add, _root_.zpow_mul, hsq, _root_.one_zpow, one_mul, _root_.zpow_one]
      have hf2pi : f (2 * π) = -f 0 := by
        dsimp only [f]
        rw [hq2pi, hpow_neg, hq0]
        change clScalarPart M ((s (1, 0))⁻¹.1.val * (-1 : Cl M)) = -clScalarPart M (s (1, 0))⁻¹.1.val
        rw [mul_neg, mul_one, map_neg]
      have hcontra : f 0 = -f 0 := h2pi.symm.trans hf2pi
      exact hne0 (by linarith)
  · rintro ⟨k, hk⟩
    let B : Cl M := clι M (basisVec ⟨0, by omega⟩) * clι M (basisVec ⟨1, by omega⟩)
    let c : ℝ × ℝ → ℝ := fun z => (unitCirclePow k z.1 z.2).re
    let sn : ℝ × ℝ → ℝ := fun z => (unitCirclePow k z.1 z.2).im
    have hnorm : ∀ z : ℝ × ℝ, z ≠ 0 → c z ^ 2 + sn z ^ 2 = 1 := fun z hz => by
      have hn := congrArg (· ^ 2) (unitCirclePow_norm k hz)
      rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, one_pow] at hn
    let s : ℝ × ℝ → CompactSpin M := fun z =>
      if hz : z ≠ 0 then spinBlockGivens h2M 0 (2 * Complex.arg (unitCirclePow k z.1 z.2)) else 1
    have hs_val : ∀ z : ℝ × ℝ, z ≠ 0 → (s z).1.val = c z • (1 : Cl M) + sn z • B := fun z hz => by
      dsimp only [s]; rw [dif_pos hz, spinBlockGivens_val]
      have harg : 2 * Complex.arg (unitCirclePow k z.1 z.2) / 2 =
          Complex.arg (unitCirclePow k z.1 z.2) := by ring
      rw [harg, Complex.cos_arg (unitCirclePow_ne_zero k hz),
        Complex.sin_arg (unitCirclePow k z.1 z.2), unitCirclePow_norm k hz, div_one, div_one]; rfl
    refine ⟨s, fun φ => ?_, fun z hz => ?_⟩
    · have heq : Set.EqOn (fun z : ℝ × ℝ => φ (s z).1.val)
          (fun z => c z * φ 1 + sn z * φ B) {z | z ≠ 0} := fun z hz => by
        dsimp only; rw [hs_val z hz, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      refine ContinuousOn.congr ?_ heq
      exact ((Complex.continuous_re.comp_continuousOn (continuousOn_unitCirclePow k)).mul
        continuousOn_const).add
        ((Complex.continuous_im.comp_continuousOn (continuousOn_unitCirclePow k)).mul
          continuousOn_const)
    · dsimp only [s]; rw [dif_pos hz]
      have hcov : (spinCoverHom M (spinBlockGivens h2M 0
          (2 * Complex.arg (unitCirclePow k z.1 z.2)))).1.1 =
          soBlockRot h2M (fun _ => 2 * Complex.arg (unitCirclePow k z.1 z.2)) := by
        rw [← spinBlockRot_fin1 h2M (fun _ => 2 * Complex.arg (unitCirclePow k z.1 z.2))]
        exact spinCoverHom_spinBlockRot h2M _
      rw [hcov]
      unfold soBlockRot soSphereTransition
      congr 1; funext _
      have hcos : Real.cos (Complex.arg (unitCirclePow k z.1 z.2)) = c z := by
        rw [Complex.cos_arg (unitCirclePow_ne_zero k hz), unitCirclePow_norm k hz, div_one]
      have hsin : Real.sin (Complex.arg (unitCirclePow k z.1 z.2)) = sn z := by
        rw [Complex.sin_arg (unitCirclePow k z.1 z.2), unitCirclePow_norm k hz, div_one]
      have hsq_u : unitCirclePow m z.1 z.2 = unitCirclePow k z.1 z.2 * unitCirclePow k z.1 z.2 := by
        rw [show m = k + k by omega, unitCirclePow_add k k hz]
      have hre2 : (unitCirclePow m z.1 z.2).re = c z ^ 2 - sn z ^ 2 := by
        rw [hsq_u, Complex.mul_re]; dsimp [c, sn]; ring
      have him2 : (unitCirclePow m z.1 z.2).im = 2 * sn z * c z := by
        rw [hsq_u, Complex.mul_im]; dsimp [c, sn]; ring
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [so2Rot, so2RotPow, Real.cos_two_mul, Real.sin_two_mul, hcos, hsin, hre2, him2] <;>
        nlinarith [hnorm z hz]

/-! ### 3. Explicit Slit-Plane Local Lifts and Center Cocycle Jumps -/

/-- Explicit local `SU(N)` lift of `puSphereTransition N m` on the right slit plane `ℝ² \ ℝ_{≤0}`. -/
def puSlitLiftRight (N : ℕ) (m : ℤ) (x y : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Complex.exp (((m : ℂ) * (Complex.arg ((x : ℂ) + (y : ℂ) * I) : ℂ) * I) / (N : ℂ)) •
    puSphereTransition N m x y

/-- Explicit local `SU(N)` lift of `puSphereTransition N m` on the left slit plane `ℝ² \ ℝ_{≥0}`. -/
def puSlitLiftLeft (N : ℕ) (m : ℤ) (x y : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Complex.exp (((m : ℂ) * ((π + Complex.arg (-((x : ℂ) + (y : ℂ) * I)) : ℝ) : ℂ) * I) / (N : ℂ)) •
    puSphereTransition N m x y

/-- **Explicit `Z(SU(N))` Center Jump Between Slit-Plane Local Lifts:**
On `{y > 0}` the two local `SU(N)` lifts agree identically; on `{y < 0}` they differ by the
exact center element `exp(2π i m / N) • I_N ∈ Z(SU(N))`. -/
theorem puSlitLifts_center_jump {N : ℕ} (hN : 1 ≤ N) (m : ℤ) (x y : ℝ) :
    (0 < y → puSlitLiftLeft N m x y = puSlitLiftRight N m x y) ∧
    (y < 0 → puSlitLiftLeft N m x y =
      Complex.exp (2 * π * I * (m : ℂ) / (N : ℂ)) • puSlitLiftRight N m x y) := by
  let z : ℂ := (x : ℂ) + (y : ℂ) * I
  constructor
  · intro hy
    have hz_im : 0 < z.im := by simp [z, hy]
    have harg : Complex.arg (-z) = Complex.arg z - π :=
      Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz_im
    unfold puSlitLiftLeft puSlitLiftRight
    congr 1; congr 1
    change ((m : ℂ) * ((π + Complex.arg (-z) : ℝ) : ℂ) * I) / (N : ℂ) =
      ((m : ℂ) * (Complex.arg z : ℂ) * I) / (N : ℂ)
    rw [harg]; push_cast; ring
  · intro hy
    have hz_im : z.im < 0 := by simp [z, hy]
    have harg : Complex.arg (-z) = Complex.arg z + π :=
      Complex.arg_neg_eq_arg_add_pi_of_im_neg hz_im
    unfold puSlitLiftLeft puSlitLiftRight
    rw [smul_smul, ← Complex.exp_add]
    congr 1; congr 1
    change ((m : ℂ) * ((π + Complex.arg (-z) : ℝ) : ℂ) * I) / (N : ℂ) =
      2 * (π : ℂ) * I * (m : ℂ) / (N : ℂ) + ((m : ℂ) * (Complex.arg z : ℂ) * I) / (N : ℂ)
    rw [harg]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hN0]; ring

/-- Explicit local `CompactSpin M` lifts on the right and left slit planes agree on `{y > 0}` and
differ by `(spinNegOne M)^m ∈ Z(Spin(M))` on `{y < 0}`. -/
theorem spinSlitLifts_center_jump {M : ℕ} (hM : 3 ≤ M) (m : ℤ) (x y : ℝ) :
    let h2M : 2 * 1 ≤ M := by omega
    let z : ℂ := (x : ℂ) + (y : ℂ) * I
    let liftR : CompactSpin M := spinBlockRot h2M (fun _ => (m : ℝ) * Complex.arg z)
    let liftL : CompactSpin M := spinBlockRot h2M (fun _ => (m : ℝ) * (π + Complex.arg (-z)))
    (0 < y → liftL = liftR) ∧
    (y < 0 → liftL = (spinNegOne M (by omega)) ^ m * liftR) := by
  intro h2M z liftR liftL
  constructor
  · intro hy
    have hz_im : 0 < z.im := by simp [z, hy]
    have harg : Complex.arg (-z) = Complex.arg z - π :=
      Complex.arg_neg_eq_arg_sub_pi_of_im_pos hz_im
    dsimp only [liftL, liftR]
    congr 1; funext _; rw [harg]; ring
  · intro hy
    have hz_im : z.im < 0 := by simp [z, hy]
    have harg : Complex.arg (-z) = Complex.arg z + π :=
      Complex.arg_neg_eq_arg_add_pi_of_im_neg hz_im
    dsimp only [liftL, liftR]
    have hadd : (fun _ : Fin 1 => (m : ℝ) * (π + Complex.arg (-z))) =
        (fun _ => 2 * π * (m : ℝ)) + (fun _ => (m : ℝ) * Complex.arg z) := by
      funext _; simp only [Pi.add_apply]; rw [harg]; ring
    rw [hadd, spinBlockRot_add, spinBlockRot_two_pi_int h2M (by omega) (fun _ => m)]; simp

end

end SymmetryPhysics.GeneralizedSymmetries.FractionalInstanton.NonTorusFractionalInstantons
