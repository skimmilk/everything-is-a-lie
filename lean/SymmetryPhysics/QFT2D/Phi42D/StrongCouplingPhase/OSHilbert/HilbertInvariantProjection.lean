/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Topology

/-!
# Invariant Vector Extraction for Contraction Semigroups on Real Hilbert Spaces

Extracts a non-trivial invariant vector in the odd parity sector for any composition-closed
contraction family `F : ι → (H →L[ℝ] H)` on a real Hilbert space `H` via the unique minimal-norm
element `u*` of the closed convex hull `closure (convexHull ℝ {F i v | i : ι})`:

1. `exists_min_norm_fixed_of_contraction_family`: produces `u*` fixed by every `F i`, lying in
   the `Π = -1` eigenspace, satisfying `c ≤ ⟪w, u*⟫_ℝ` (hence `u* ≠ 0` when `0 < c`), and
   obeying the variational bound `‖u*‖² ≤ ⟪u*, v⟫_ℝ`.
2. `exists_min_norm_fixed_sanity_fin2`: concrete finite-dimensional sanity check on `ℝ²`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real InnerProductSpace
open Set

noncomputable section

section ContractionFixedPoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Minimal-Norm Invariant Vector Theorem for Contraction Families:**
Let `F : ι → (H →L[ℝ] H)` be a family of contractions on a real Hilbert space `H` containing the
identity and closed under composition, commuting with `Π : H →L[ℝ] H`. If `Π v = -v` and
`∀ i, c ≤ ⟪w, F i v⟫_ℝ`, then the unique minimal-norm element `u*` of the closed convex hull of
`{F i v | i : ι}` satisfies:
1. `∀ i, F i u* = u*`;
2. `Π u* = -u*`;
3. `c ≤ ⟪w, u*⟫_ℝ`;
4. `‖u*‖ ^ 2 ≤ ⟪u*, v⟫_ℝ`. -/
theorem exists_min_norm_fixed_of_contraction_family {ι : Type*}
    (F : ι → (H →L[ℝ] H))
    (hnorm : ∀ i u, ‖F i u‖ ≤ ‖u‖)
    (hid : ∃ i₀ : ι, F i₀ = ContinuousLinearMap.id ℝ H)
    (hcomp : ∀ i j : ι, ∃ k : ι, (F i).comp (F j) = F k)
    (J : H →L[ℝ] H)
    (hcomm : ∀ i u, J (F i u) = F i (J u))
    {v w : H} {c : ℝ}
    (hodd : J v = -v)
    (hlro : ∀ i : ι, c ≤ ⟪w, F i v⟫_ℝ) :
    ∃ u : H, (∀ i : ι, F i u = u) ∧ J u = -u ∧ c ≤ ⟪w, u⟫_ℝ ∧ ‖u‖ ^ 2 ≤ ⟪u, v⟫_ℝ := by
  let S : Set H := Set.range (fun i : ι => F i v)
  let K : Set H := closure (convexHull ℝ S)
  have hS_sub_K : S ⊆ K := (subset_convexHull ℝ S).trans subset_closure
  have hv_mem : v ∈ K := by
    obtain ⟨i₀, hi₀⟩ := hid
    refine hS_sub_K ⟨i₀, ?_⟩
    dsimp only; rw [hi₀]; rfl
  have hK_ne : K.Nonempty := ⟨v, hv_mem⟩
  have hK_closed : IsClosed K := isClosed_closure
  have hK_comp : IsComplete K := hK_closed.isComplete
  have hK_conv : Convex ℝ K := (convex_convexHull ℝ S).closure
  obtain ⟨u, huK, hu_min⟩ := exists_norm_eq_iInf_of_complete_convex hK_ne hK_comp hK_conv (0 : H)
  have hu_le : ∀ x ∈ K, ‖u‖ ≤ ‖x‖ := fun x hx => by
    have hle : (⨅ y : K, ‖(0 : H) - y‖) ≤ ‖(0 : H) - x‖ :=
      ciInf_le (f := fun y : K => ‖(0 : H) - y‖) ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩ ⟨x, hx⟩
    rw [← hu_min] at hle
    simpa only [zero_sub, norm_neg] using hle
  -- Every `F i` maps `K` into `K`.
  have hF_maps : ∀ i : ι, ∀ x ∈ K, F i x ∈ K := fun i x hx => by
    have hpre_closed : IsClosed (F i ⁻¹' K) := hK_closed.preimage (F i).continuous
    have hpre_conv : Convex ℝ (F i ⁻¹' K) := hK_conv.linear_preimage (F i).toLinearMap
    have hS_pre : S ⊆ F i ⁻¹' K := by
      rintro _ ⟨j, rfl⟩
      obtain ⟨k, hk⟩ := hcomp i j
      change F i (F j v) ∈ K
      rw [← ContinuousLinearMap.comp_apply, hk]
      exact hS_sub_K ⟨k, rfl⟩
    exact closure_minimal (convexHull_min hS_pre hpre_conv) hpre_closed hx
  -- Contraction + strict convexity (parallelogram law) forces `F i u = u`.
  have hfix : ∀ i : ι, F i u = u := fun i => by
    have hFu_mem : F i u ∈ K := hF_maps i u huK
    let m : H := (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • F i u
    have hm_mem : m ∈ K := hK_conv huK hFu_mem (by norm_num) (by norm_num) (by norm_num)
    have hm_ge : ‖u‖ ≤ ‖m‖ := hu_le m hm_mem
    have hsum_eq : u + F i u = (2 : ℝ) • m := by
      dsimp only [m]; rw [smul_add, smul_smul, smul_smul]; norm_num
    have hsum_norm : ‖u + F i u‖ = 2 * ‖m‖ := by
      rw [hsum_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hpar : ‖u + F i u‖ ^ 2 + ‖u - F i u‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖F i u‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real]; ring
    have hFu_sq : ‖F i u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hnorm i u) 2
    have hm_sq : ‖u‖ ^ 2 ≤ ‖m‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hm_ge 2
    have hdiff0 : ‖u - F i u‖ ^ 2 = 0 := by
      rw [hsum_norm] at hpar
      nlinarith [sq_nonneg ‖u - F i u‖]
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff0))).symm
  -- Closedness & convexity of the odd parity eigenspace `{x | J x = -x}`.
  have hu_odd : J u = -u := by
    let Eodd : Set H := {x : H | J x = -x}
    have hE_closed : IsClosed Eodd := isClosed_eq J.continuous continuous_neg
    have hE_conv : Convex ℝ Eodd := fun x hx y hy a b _ _ _ => by
      change J (a • x + b • y) = -(a • x + b • y)
      rw [map_add, map_smul, map_smul, hx, hy, smul_neg, smul_neg, neg_add]
    have hS_odd : S ⊆ Eodd := by
      rintro _ ⟨i, rfl⟩
      change J (F i v) = -(F i v)
      rw [hcomm i v, hodd, map_neg]
    exact closure_minimal (convexHull_min hS_odd hE_conv) hE_closed huK
  -- Closedness & convexity of the half-space `{x | c ≤ ⟪w, x⟫_ℝ}`.
  have hu_lro : c ≤ ⟪w, u⟫_ℝ := by
    let Hc : Set H := {x : H | c ≤ ⟪w, x⟫_ℝ}
    have hH_closed : IsClosed Hc := isClosed_le continuous_const (continuous_const.inner continuous_id)
    have hH_conv : Convex ℝ Hc := fun x hx y hy a b ha hb hab => by
      change c ≤ ⟪w, a • x + b • y⟫_ℝ
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      have hx' : c ≤ ⟪w, x⟫_ℝ := hx
      have hy' : c ≤ ⟪w, y⟫_ℝ := hy
      calc c = a * c + b * c := by rw [← add_mul, hab, one_mul]
        _ ≤ a * ⟪w, x⟫_ℝ + b * ⟪w, y⟫_ℝ :=
            add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
    have hS_H : S ⊆ Hc := by
      rintro _ ⟨i, rfl⟩
      exact hlro i
    exact closure_minimal (convexHull_min hS_H hH_conv) hH_closed huK
  -- Variational inequality `‖u‖² ≤ ⟪u, v⟫_ℝ` from projecting `0` onto `K`.
  have hu_var : ‖u‖ ^ 2 ≤ ⟪u, v⟫_ℝ := by
    have hle0 := (norm_eq_iInf_iff_real_inner_le_zero hK_conv huK).mp hu_min v hv_mem
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at hle0
    linarith
  exact ⟨u, hfix, hu_odd, hu_lro, hu_var⟩

end ContractionFixedPoint

/-! ### Non-Vacuous Sanity Check on `ℝ²` -/

/-- **Sanity Check (`ℝ²`):** for `F n (x, y) = (x / 2^n, y)` and `Π (x, y) = (x, -y)` with
`v = (1, 1)` and `w = (0, 1)`, `exists_min_norm_fixed_of_contraction_family` extracts a nonzero
odd fixed vector `u` (`Π u = -u`, `F n u = u`, `1 ≤ ⟪w, u⟫_ℝ`). -/
theorem exists_min_norm_fixed_sanity_fin2 :
    let F : ℕ → (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) := fun n =>
      LinearMap.toContinuousLinearMap
        { toFun := fun v => WithLp.toLp 2 ![(1 / 2 : ℝ) ^ n * v 0, v 1]
          map_add' := fun a b => by ext i; fin_cases i <;> simp [mul_add]
          map_smul' := fun r a => by ext i; fin_cases i <;> simp [mul_left_comm] }
    let J : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v => WithLp.toLp 2 ![v 0, -v 1]
          map_add' := fun a b => by ext i; fin_cases i <;> (simp; try ring)
          map_smul' := fun r a => by ext i; fin_cases i <;> simp [mul_neg] }
    let v : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    ∃ u : EuclideanSpace ℝ (Fin 2), (∀ n, F n u = u) ∧ J u = -u ∧ 1 ≤ ⟪v, u⟫_ℝ ∧ u ≠ 0 := by
  intro F J v
  have hnorm : ∀ n u, ‖F n u‖ ≤ ‖u‖ := fun n u => by
    have hsq : ‖F n u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two,
        F, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hpow : ((1 / 2 : ℝ) ^ n) ^ 2 ≤ 1 := by
        have h1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have h0 : 0 ≤ (1 / 2 : ℝ) ^ n := by positivity
        nlinarith
      nlinarith [sq_nonneg (u 0)]
    nlinarith [norm_nonneg (F n u), norm_nonneg u]
  have hid : ∃ n₀ : ℕ, F n₀ = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
    ⟨0, by ext u i; fin_cases i <;> simp [F]⟩
  have hcomp : ∀ n₁ n₂ : ℕ, ∃ n₃ : ℕ, (F n₁).comp (F n₂) = F n₃ := fun n₁ n₂ =>
    ⟨n₁ + n₂, by ext u i; fin_cases i <;> (simp [F, pow_add]; try ring)⟩
  have hcomm : ∀ n u, J (F n u) = F n (J u) := fun n u => by
    ext i; fin_cases i <;> simp [F, J]
  have hodd : J v = -v := by ext i; fin_cases i <;> simp [J, v]
  have hlro : ∀ n : ℕ, (1 : ℝ) ≤ ⟪v, F n v⟫_ℝ := fun n => by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two, F, v]
  obtain ⟨u, hfix, hu_odd, hu_lro, _⟩ :=
    exists_min_norm_fixed_of_contraction_family F hnorm hid hcomp J hcomm hodd hlro
  refine ⟨u, hfix, hu_odd, hu_lro, fun h0 => ?_⟩
  rw [h0, inner_zero_right] at hu_lro; linarith

end

end SymmetryPhysics.QFT2D.Phi42D
