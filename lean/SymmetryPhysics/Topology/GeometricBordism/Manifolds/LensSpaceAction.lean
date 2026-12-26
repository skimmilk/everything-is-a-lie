/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.SmoothRealProj
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Weighted Free `ZMod m`-Actions on Odd-Dimensional Smooth Spheres

Constructs the isometric `ℝ`-linear identification
`EuclideanSpace ℝ (Fin (2 * d - 1 + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin d)` and the weighted
`ZMod m`-action `lensAction d m w k` on `SmoothSphere (2 * d - 1)` rotating each complex
coordinate `z_i` by `exp(2πi k w_i / m)`:
1. Block-diagonal planar rotations `rotVec` and `rotCLM` preserving Euclidean norms.
2. Exact agreement with complex phase multiplication under `complexCoordEquiv`.
3. Group action laws (`lensAction_zero`, `lensAction_add`), isometry (`isometry_lensAction`),
   `C^∞` smoothness (`contMDiff_lensAction`), freeness for `1 ≤ d`, `1 ≤ m`, and coprime weights
   (`lensAction_free`), and identification of `m = 2`, `w = 1` with the antipodal map
   (`lensAction_two_one`).

For the degenerate indices `d = 0` or `m = 0`, `lensAction` acts trivially as the identity.
-/

noncomputable section

open Metric Set Function Topology
open scoped Manifold ContDiff

namespace SymmetryPhysics.Topology.GeometricBordism.Generators

/-- Even real coordinate index `2i` corresponding to `Re(z_i)`. -/
def evenIdx {d : ℕ} (hd : 1 ≤ d) (i : Fin d) : Fin (2 * d - 1 + 1) :=
  ⟨2 * i.val, by omega⟩

/-- Odd real coordinate index `2i + 1` corresponding to `Im(z_i)`. -/
def oddIdx {d : ℕ} (hd : 1 ≤ d) (i : Fin d) : Fin (2 * d - 1 + 1) :=
  ⟨2 * i.val + 1, by omega⟩

/-- Equivalence `Fin d × Fin 2 ≃ Fin (2 * d - 1 + 1)` pairing `(i, 0) ↦ 2i`, `(i, 1) ↦ 2i + 1`. -/
def pairIdxEquiv {d : ℕ} (hd : 1 ≤ d) : Fin d × Fin 2 ≃ Fin (2 * d - 1 + 1) where
  toFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  invFun j := (⟨j.val / 2, by omega⟩, ⟨j.val % 2, Nat.mod_lt _ (by omega)⟩)
  left_inv p := by
    rcases p with ⟨⟨i, hi⟩, ⟨b, hb⟩⟩
    ext <;> dsimp <;> omega
  right_inv j := by
    ext; dsimp; omega

/-- Isometric `ℝ`-linear equivalence `ℝ^{2d} ≃ₗᵢ[ℝ] ℂ^d` pairing `(x_{2i}, x_{2i+1}) ↔ z_i`. -/
def complexCoordEquiv {d : ℕ} (hd : 1 ≤ d) :
    EuclideanSpace ℝ (Fin (2 * d - 1 + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin d) where
  toFun v := WithLp.toLp 2 fun i : Fin d => Complex.mk (v (evenIdx hd i)) (v (oddIdx hd i))
  invFun z := WithLp.toLp 2 fun j : Fin (2 * d - 1 + 1) =>
    let i : Fin d := ⟨j.val / 2, by omega⟩
    if j.val % 2 = 0 then (z i).re else (z i).im
  map_add' u v := by
    apply PiLp.ext; intro i
    exact Complex.ext rfl rfl
  map_smul' r v := by
    apply PiLp.ext; intro i
    apply Complex.ext <;> simp
  left_inv v := by
    apply PiLp.ext; intro j
    change (if j.val % 2 = 0 then v (evenIdx hd ⟨j.val / 2, _⟩)
      else v (oddIdx hd ⟨j.val / 2, _⟩)) = v j
    split_ifs with h
    · exact congrArg (fun k => v k) (Fin.ext (by simp [evenIdx]; omega))
    · exact congrArg (fun k => v k) (Fin.ext (by simp [oddIdx]; omega))
  right_inv z := by
    apply PiLp.ext; intro i
    apply Complex.ext
    · change (if (2 * i.val) % 2 = 0 then (z ⟨(2 * i.val) / 2, _⟩).re else _) = (z i).re
      have h0 : (2 * i.val) % 2 = 0 := by omega
      rw [if_pos h0]
      exact congrArg (fun k => (z k).re) (Fin.ext (by dsimp; omega))
    · change (if (2 * i.val + 1) % 2 = 0 then _ else (z ⟨(2 * i.val + 1) / 2, _⟩).im) =
        (z i).im
      have h1 : (2 * i.val + 1) % 2 ≠ 0 := by omega
      rw [if_neg h1]
      exact congrArg (fun k => (z k).im) (Fin.ext (by dsimp; omega))
  norm_map' v := by
    have hsq : ‖WithLp.toLp 2 (fun i : Fin d =>
        Complex.mk (v (evenIdx hd i)) (v (oddIdx hd i)))‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      rw [← Equiv.sum_comp (pairIdxEquiv hd), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_two, Complex.sq_norm]
      simp [Complex.normSq_apply, sq, Real.norm_eq_abs, pairIdxEquiv, evenIdx, oddIdx]
    change ‖WithLp.toLp 2 (fun i : Fin d =>
      Complex.mk (v (evenIdx hd i)) (v (oddIdx hd i)))‖ = ‖v‖
    nlinarith [norm_nonneg v, norm_nonneg (WithLp.toLp 2 (fun i : Fin d =>
      Complex.mk (v (evenIdx hd i)) (v (oddIdx hd i))))]

@[simp]
theorem complexCoordEquiv_apply {d : ℕ} (hd : 1 ≤ d)
    (v : EuclideanSpace ℝ (Fin (2 * d - 1 + 1))) (i : Fin d) :
    complexCoordEquiv hd v i = Complex.mk (v (evenIdx hd i)) (v (oddIdx hd i)) :=
  rfl

/-- Block-diagonal planar rotation on `ℝ^{2d}` rotating each pair `(x_{2i}, x_{2i+1})` by `θ i`.
Acts as the identity when `d = 0`. -/
def rotVec (d : ℕ) (θ : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin (2 * d - 1 + 1))) :
    EuclideanSpace ℝ (Fin (2 * d - 1 + 1)) :=
  WithLp.toLp 2 fun j : Fin (2 * d - 1 + 1) =>
    if h : 1 ≤ d then
      let i : Fin d := ⟨j.val / 2, by omega⟩
      if j.val % 2 = 0 then
        Real.cos (θ i) * v (evenIdx h i) - Real.sin (θ i) * v (oddIdx h i)
      else
        Real.sin (θ i) * v (evenIdx h i) + Real.cos (θ i) * v (oddIdx h i)
    else v j

theorem rotVec_even {d : ℕ} (hd : 1 ≤ d) (θ : Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin (2 * d - 1 + 1))) (i : Fin d) :
    rotVec d θ v (evenIdx hd i) =
      Real.cos (θ i) * v (evenIdx hd i) - Real.sin (θ i) * v (oddIdx hd i) := by
  unfold rotVec
  simp only [dif_pos hd]
  have hmod : (evenIdx hd i).val % 2 = 0 := by simp [evenIdx]
  rw [if_pos hmod]
  have hi : (⟨(evenIdx hd i).val / 2, by omega⟩ : Fin d) = i := by ext; simp [evenIdx]
  rw [hi]

theorem rotVec_odd {d : ℕ} (hd : 1 ≤ d) (θ : Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin (2 * d - 1 + 1))) (i : Fin d) :
    rotVec d θ v (oddIdx hd i) =
      Real.sin (θ i) * v (evenIdx hd i) + Real.cos (θ i) * v (oddIdx hd i) := by
  unfold rotVec
  simp only [dif_pos hd]
  have hmod : (oddIdx hd i).val % 2 ≠ 0 := by simp [oddIdx]
  rw [if_neg hmod]
  have hi : (⟨(oddIdx hd i).val / 2, by omega⟩ : Fin d) = i := by ext; simp [oddIdx]; omega
  rw [hi]

theorem rotVec_zero_dim (θ : Fin 0 → ℝ) (v : EuclideanSpace ℝ (Fin (2 * 0 - 1 + 1))) :
    rotVec 0 θ v = v := by
  apply PiLp.ext; intro j
  unfold rotVec
  simp

theorem rotVec_zero (d : ℕ) (v : EuclideanSpace ℝ (Fin (2 * d - 1 + 1))) :
    rotVec d 0 v = v := by
  by_cases hd : 1 ≤ d
  · apply PiLp.ext; intro j
    obtain ⟨⟨i, b⟩, rfl⟩ := (pairIdxEquiv hd).surjective j
    fin_cases b
    · simpa [pairIdxEquiv, evenIdx] using rotVec_even hd 0 v i
    · simpa [pairIdxEquiv, oddIdx] using rotVec_odd hd 0 v i
  · have hd0 : d = 0 := by omega
    subst hd0; exact rotVec_zero_dim 0 v

theorem rotVec_add (d : ℕ) (θ₁ θ₂ : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin (2 * d - 1 + 1))) :
    rotVec d (θ₁ + θ₂) v = rotVec d θ₁ (rotVec d θ₂ v) := by
  by_cases hd : 1 ≤ d
  · apply PiLp.ext; intro j
    obtain ⟨⟨i, b⟩, rfl⟩ := (pairIdxEquiv hd).surjective j
    fin_cases b
    · change rotVec d (θ₁ + θ₂) v (evenIdx hd i) = rotVec d θ₁ (rotVec d θ₂ v) (evenIdx hd i)
      rw [rotVec_even, rotVec_even, rotVec_even, rotVec_odd]
      simp only [Pi.add_apply, Real.cos_add, Real.sin_add]; ring
    · change rotVec d (θ₁ + θ₂) v (oddIdx hd i) = rotVec d θ₁ (rotVec d θ₂ v) (oddIdx hd i)
      rw [rotVec_odd, rotVec_odd, rotVec_even, rotVec_odd]
      simp only [Pi.add_apply, Real.cos_add, Real.sin_add]; ring
  · have hd0 : d = 0 := by omega
    subst hd0; simp [rotVec_zero_dim]

theorem rotVec_congr_mod_two_pi {d : ℕ} {θ₁ θ₂ : Fin d → ℝ}
    (hθ : ∀ i, ∃ n : ℤ, θ₁ i = θ₂ i + n * (2 * Real.pi))
    (v : EuclideanSpace ℝ (Fin (2 * d - 1 + 1))) :
    rotVec d θ₁ v = rotVec d θ₂ v := by
  by_cases hd : 1 ≤ d
  · apply PiLp.ext; intro j
    obtain ⟨⟨i, b⟩, rfl⟩ := (pairIdxEquiv hd).surjective j
    obtain ⟨n, hn⟩ := hθ i
    fin_cases b
    · change rotVec d θ₁ v (evenIdx hd i) = rotVec d θ₂ v (evenIdx hd i)
      rw [rotVec_even, rotVec_even, hn, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    · change rotVec d θ₁ v (oddIdx hd i) = rotVec d θ₂ v (oddIdx hd i)
      rw [rotVec_odd, rotVec_odd, hn, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  · have hd0 : d = 0 := by omega
    subst hd0; simp [rotVec_zero_dim]

theorem norm_rotVec (d : ℕ) (θ : Fin d → ℝ) (v : EuclideanSpace ℝ (Fin (2 * d - 1 + 1))) :
    ‖rotVec d θ v‖ = ‖v‖ := by
  by_cases hd : 1 ≤ d
  · have hsq : ‖rotVec d θ v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      rw [← Equiv.sum_comp (pairIdxEquiv hd), ← Equiv.sum_comp (pairIdxEquiv hd),
        Fintype.sum_prod_type, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      change (rotVec d θ v (evenIdx hd i)) ^ 2 + (rotVec d θ v (oddIdx hd i)) ^ 2 =
        (v (evenIdx hd i)) ^ 2 + (v (oddIdx hd i)) ^ 2
      rw [rotVec_even, rotVec_odd]
      have hcs : Real.cos (θ i) ^ 2 + Real.sin (θ i) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ i)
      nlinarith
    nlinarith [norm_nonneg (rotVec d θ v), norm_nonneg v]
  · have hd0 : d = 0 := by omega
    subst hd0; rw [rotVec_zero_dim]

/-- `rotVec d θ` packaged as a continuous linear map on `ℝ^{2d}`. -/
def rotCLM (d : ℕ) (θ : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin (2 * d - 1 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * d - 1 + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := rotVec d θ
      map_add' := fun u v => by
        apply PiLp.ext; intro j
        unfold rotVec
        simp only [PiLp.add_apply]
        split_ifs <;> ring
      map_smul' := fun r v => by
        apply PiLp.ext; intro j
        unfold rotVec
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }

/-- Rotation angle `2π k w_i / m` for `k ∈ ZMod m` and weight `w i`. -/
def lensAngle (m : ℕ) {d : ℕ} (w : Fin d → ℤ) (k : ZMod m) (i : Fin d) : ℝ :=
  2 * Real.pi * ((k.val : ℝ) * (w i : ℝ)) / (m : ℝ)

/-- Ambient linear action of `k ∈ ZMod m` on `ℝ^{2d}`. -/
def lensActionVec (d m : ℕ) (w : Fin d → ℤ) (k : ZMod m) :
    EuclideanSpace ℝ (Fin (2 * d - 1 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (2 * d - 1 + 1)) :=
  rotCLM d (lensAngle m w k)

/-- Under `complexCoordEquiv`, `lensActionVec` multiplies the `i`-th complex coordinate by
`exp(2πi k w_i / m)`. -/
theorem complexCoordEquiv_lensActionVec {d : ℕ} (hd : 1 ≤ d) (m : ℕ) (w : Fin d → ℤ)
    (k : ZMod m) (v : EuclideanSpace ℝ (Fin (2 * d - 1 + 1))) (i : Fin d) :
    complexCoordEquiv hd (lensActionVec d m w k v) i =
      Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℝ) * (w i : ℝ)) / (m : ℝ)) *
        complexCoordEquiv hd v i := by
  have hexp :
      (2 * Real.pi * Complex.I * ((k.val : ℝ) * (w i : ℝ)) / (m : ℝ)) =
        (lensAngle m w k i : ℂ) * Complex.I := by
    simp only [lensAngle]; push_cast; ring
  rw [hexp, Complex.exp_mul_I]
  apply Complex.ext
  · simp only [complexCoordEquiv_apply, lensActionVec, rotCLM, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, rotVec_even hd, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.I_re, Complex.I_im, Complex.cos_ofReal_im, Complex.sin_ofReal_im]
    ring
  · simp only [complexCoordEquiv_apply, lensActionVec, rotCLM, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, rotVec_odd hd, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.I_re, Complex.I_im, Complex.cos_ofReal_im, Complex.sin_ofReal_im]
    ring

/-- The isometric `ZMod m`-action on `SmoothSphere (2 * d - 1)`. -/
def lensAction (d m : ℕ) (w : Fin d → ℤ) (k : ZMod m) (x : SmoothSphere (2 * d - 1)) :
    SmoothSphere (2 * d - 1) :=
  ⟨lensActionVec d m w k x.1, by
    rw [Metric.mem_sphere, dist_zero_right]
    change ‖rotVec d (lensAngle m w k) x.1‖ = 1
    rw [norm_rotVec]
    exact norm_eq_of_mem_sphere x⟩

theorem lensAction_norm (d m : ℕ) (w : Fin d → ℤ) (k : ZMod m)
    (x : SmoothSphere (2 * d - 1)) :
    ‖(lensAction d m w k x).1‖ = ‖x.1‖ :=
  norm_rotVec d (lensAngle m w k) x.1

theorem isometry_lensAction (d m : ℕ) (w : Fin d → ℤ) (k : ZMod m) :
    Isometry (lensAction d m w k) := by
  intro x y
  change edist (lensActionVec d m w k x.1) (lensActionVec d m w k y.1) = edist x.1 y.1
  rw [edist_dist, edist_dist, dist_eq_norm, dist_eq_norm, ← map_sub]
  change ENNReal.ofReal ‖rotVec d (lensAngle m w k) (x.1 - y.1)‖ = ENNReal.ofReal ‖x.1 - y.1‖
  rw [norm_rotVec]

theorem lensAction_zero (d m : ℕ) (w : Fin d → ℤ) (x : SmoothSphere (2 * d - 1)) :
    lensAction d m w 0 x = x := by
  apply Subtype.ext
  have h0 : lensAngle m w 0 = 0 := by ext i; simp [lensAngle]
  change rotVec d (lensAngle m w 0) x.1 = x.1
  rw [h0, rotVec_zero]

theorem lensAction_add (d m : ℕ) (w : Fin d → ℤ) (k₁ k₂ : ZMod m)
    (x : SmoothSphere (2 * d - 1)) :
    lensAction d m w (k₁ + k₂) x = lensAction d m w k₁ (lensAction d m w k₂ x) := by
  apply Subtype.ext
  change rotVec d (lensAngle m w (k₁ + k₂)) x.1 =
    rotVec d (lensAngle m w k₁) (rotVec d (lensAngle m w k₂) x.1)
  rw [← rotVec_add]
  by_cases hm : m = 0
  · subst hm
    have hzero : ∀ k : ZMod 0, lensAngle 0 w k = 0 := fun k => by ext i; simp [lensAngle]
    simp [hzero]
  · have : NeZero m := ⟨hm⟩
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    refine (rotVec_congr_mod_two_pi (fun i => ?_) x.1).symm
    refine ⟨((k₁.val + k₂.val) / m : ℕ) * w i, ?_⟩
    have hdiv : k₁.val + k₂.val = (k₁ + k₂).val + m * ((k₁.val + k₂.val) / m) := by
      rw [ZMod.val_add, add_comm ((k₁.val + k₂.val) % m), Nat.div_add_mod]
    have hdivR : (k₁.val : ℝ) + (k₂.val : ℝ) =
        ((k₁ + k₂).val : ℝ) + (m : ℝ) * (((k₁.val + k₂.val) / m : ℕ) : ℝ) := by
      exact_mod_cast hdiv
    simp only [Pi.add_apply, lensAngle, Int.cast_mul, Int.cast_natCast]
    field_simp [hmR]
    linear_combination (w i : ℝ) * hdivR

theorem lensAction_zero_deg {d m : ℕ} (h : d = 0 ∨ m = 0) (w : Fin d → ℤ) (k : ZMod m)
    (x : SmoothSphere (2 * d - 1)) :
    lensAction d m w k x = x := by
  apply Subtype.ext
  rcases h with rfl | rfl
  · exact rotVec_zero_dim _ x.1
  · have h0 : lensAngle 0 w k = 0 := by ext i; simp [lensAngle]
    change rotVec d (lensAngle 0 w k) x.1 = x.1
    rw [h0, rotVec_zero]

/-- Each `ZMod m`-action element is a `C^∞` smooth self-map of `SmoothSphere (2 * d - 1)`. -/
theorem contMDiff_lensAction (d m : ℕ) (w : Fin d → ℤ) (k : ZMod m) :
    ContMDiff (𝓡 (2 * d - 1)) (𝓡 (2 * d - 1)) ∞ (lensAction d m w k) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 * d - 1 + 1))) = 2 * d - 1 + 1) :=
    Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ))
  have hcomp : ContMDiff (𝓡 (2 * d - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * d - 1 + 1))) ∞
      (fun x : SmoothSphere (2 * d - 1) => lensActionVec d m w k x.1) :=
    (lensActionVec d m w k).contDiff.contMDiff.comp (contMDiff_coe_sphere (m := ∞))
  exact hcomp.codRestrict_sphere (n := 2 * d - 1) (fun x => (lensAction d m w k x).2)

/-- For `1 ≤ d`, `1 ≤ m`, and coprime weights `w`, the `ZMod m`-action on `S^{2d-1}` is free. -/
theorem lensAction_free {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) {w : Fin d → ℤ}
    (hw : ∀ i, Nat.Coprime m (w i).natAbs) (k : ZMod m) (x : SmoothSphere (2 * d - 1))
    (hfix : lensAction d m w k x = x) : k = 0 := by
  have : NeZero m := ⟨by omega⟩
  have hx_ne : x.1 ≠ 0 := ne_zero_of_mem_unit_sphere x
  obtain ⟨j, hj⟩ : ∃ j : Fin (2 * d - 1 + 1), x.1 j ≠ 0 := by
    by_contra hall; push Not at hall; exact hx_ne (PiLp.ext hall)
  let i : Fin d := ⟨j.val / 2, by omega⟩
  set a := x.1 (evenIdx hd i)
  set b := x.1 (oddIdx hd i)
  have hab : a ^ 2 + b ^ 2 ≠ 0 := by
    intro h0
    have ha : a = 0 := by nlinarith
    have hb : b = 0 := by nlinarith
    rcases Nat.mod_two_eq_zero_or_one j.val with he | ho
    · have hj_eq : j = evenIdx hd i := by ext; simp [evenIdx, i]; omega
      exact hj (hj_eq ▸ ha)
    · have hj_eq : j = oddIdx hd i := by ext; simp [oddIdx, i]; omega
      exact hj (hj_eq ▸ hb)
  have heven : Real.cos (lensAngle m w k i) * a - Real.sin (lensAngle m w k i) * b = a := by
    have h := congrArg (fun z : SmoothSphere (2 * d - 1) => z.1 (evenIdx hd i)) hfix
    simpa [lensAction, lensActionVec, rotCLM, rotVec_even hd, a, b] using h
  have hodd : Real.sin (lensAngle m w k i) * a + Real.cos (lensAngle m w k i) * b = b := by
    have h := congrArg (fun z : SmoothSphere (2 * d - 1) => z.1 (oddIdx hd i)) hfix
    simpa [lensAction, lensActionVec, rotCLM, rotVec_odd hd, a, b] using h
  have hcos : Real.cos (lensAngle m w k i) = 1 := by
    have hmul : (Real.cos (lensAngle m w k i) - 1) * (a ^ 2 + b ^ 2) = 0 := by
      have h1 : Real.cos (lensAngle m w k i) * (a ^ 2 + b ^ 2) = a ^ 2 + b ^ 2 := by
        calc Real.cos (lensAngle m w k i) * (a ^ 2 + b ^ 2)
            = a * (Real.cos (lensAngle m w k i) * a - Real.sin (lensAngle m w k i) * b) +
              b * (Real.sin (lensAngle m w k i) * a + Real.cos (lensAngle m w k i) * b) := by ring
          _ = a * a + b * b := by rw [heven, hodd]
          _ = a ^ 2 + b ^ 2 := by ring
      linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hab)
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff (lensAngle m w k i)).mp hcos
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hintR : ((k.val : ℤ) * w i : ℝ) = ((n * (m : ℤ) : ℤ) : ℝ) := by
    have h1 : 2 * Real.pi * ((k.val : ℝ) * (w i : ℝ)) = n * (2 * Real.pi) * (m : ℝ) := by
      have := (div_eq_iff hmR).mp hn.symm
      simpa [lensAngle] using this
    have h2 : (2 * Real.pi) * ((k.val : ℝ) * (w i : ℝ)) = (2 * Real.pi) * ((n : ℝ) * (m : ℝ)) := by
      linarith
    have h3 := mul_left_cancel₀ hpi h2
    push_cast; linarith
  have hint : (k.val : ℤ) * w i = n * (m : ℤ) := by exact_mod_cast hintR
  have hdvd : m ∣ k.val * (w i).natAbs := by
    have hnat : k.val * (w i).natAbs = n.natAbs * m := by
      have h := congrArg Int.natAbs hint
      rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h
      exact h
    exact ⟨n.natAbs, by linarith⟩
  have hmk : m ∣ k.val := (hw i).dvd_of_dvd_mul_right hdvd
  have hk0 : k.val = 0 := Nat.eq_zero_of_dvd_of_lt hmk (ZMod.val_lt k)
  exact (ZMod.val_eq_zero k).mp hk0

/-- For `m = 2` and all weights `1`, the generator `1 ∈ ZMod 2` acts as the antipodal map `-x`. -/
theorem lensAction_two_one {d : ℕ} (hd : 1 ≤ d) (x : SmoothSphere (2 * d - 1)) :
    lensAction d 2 (fun _ => 1) 1 x = -x := by
  apply Subtype.ext
  apply PiLp.ext; intro j
  obtain ⟨⟨i, b⟩, rfl⟩ := (pairIdxEquiv hd).surjective j
  have hθ : lensAngle 2 (fun _ : Fin d => (1 : ℤ)) (1 : ZMod 2) i = Real.pi := by
    simp only [lensAngle]
    have hvalN : (1 : ZMod 2).val = 1 := rfl
    have hval : ((1 : ZMod 2).val : ℝ) = 1 := by rw [hvalN]; norm_num
    rw [hval]; push_cast; ring
  fin_cases b
  · change rotVec d (lensAngle 2 (fun _ => 1) 1) x.1 (evenIdx hd i) = -x.1 (evenIdx hd i)
    rw [rotVec_even hd, hθ, Real.cos_pi, Real.sin_pi]; ring
  · change rotVec d (lensAngle 2 (fun _ => 1) 1) x.1 (oddIdx hd i) = -x.1 (oddIdx hd i)
    rw [rotVec_odd hd, hθ, Real.cos_pi, Real.sin_pi]; ring

end SymmetryPhysics.Topology.GeometricBordism.Generators
