/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization.EllipticThetaAnalytic

/-!
# Twisted Torus Szegő Kernel & Ordered-Pair Product Combinatorics

Defines the massless Dirac propagator (Szegő kernel) on any rectangular torus `T²(L₁, L₂)`
(`ρ = L₂ / L₁ > 0`) with general `U(1)` boundary twist `α = (α₁, α₂)` and establishes:

1. **Twisted Szegő Kernel (`cauchyThetaKernel`, `twistedSzegoDimless`, `twistedSzegoPhys`):**
   exact `U(1)` boundary twists `K_α(z + 1) = e^{2π i α₁} K_α(z)` and
   `K_α(z + iρ) = e^{-2π i α₂} K_α(z)`, plus `S_α^{phys}(z) = (η(iρ)² / L₁) K_α(z)`.
2. **Ordered-Pair Product Splitting (`prod_lt_succ`, `prod_lt_remove`):**
   exact combinatorial identities factoring `∏_{i < j} F(i, j)` for `Fin (n + 1)` at index `0` or
   at an arbitrary index `k : Fin (n + 1)` via `k.succAbove`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization

open scoped Real BigOperators
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral

noncomputable section

/-! ### 1. Twisted Torus Szegő Kernel & Exact `U(1)` Boundary Twists -/

/-- Basic elliptic Cauchy–theta kernel `C_u(z) = ϑ₁(z + u | iρ) / (ϑ₁(u | iρ) ϑ₁(z | iρ))`. -/
def cauchyThetaKernel (ρ : ℝ) (u z : ℂ) : ℂ :=
  jacobiTheta1Rect ρ (z + u) / (jacobiTheta1Rect ρ u * jacobiTheta1Rect ρ z)

/-- Dimensionless `U(1)`-twisted Szegő kernel on the rectangular torus of aspect ratio `ρ = L₂ / L₁`:
`K_α(z) = e^{2π i α₁ z} η(iρ) ϑ₁(z + α₂ + iρ α₁ | iρ) / (ϑ₁(α₂ + iρ α₁ | iρ) ϑ₁(z | iρ))`. -/
def twistedSzegoDimless (ρ : ℝ) (α : ℝ × ℝ) (z : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (α.1 : ℂ) * z) * (dedekindEtaRect ρ : ℂ) *
    cauchyThetaKernel ρ ((α.2 : ℂ) + Complex.I * (ρ : ℂ) * (α.1 : ℂ)) z

/-- Physical massless Dirac propagator (Szegő kernel) on `T²(L₁, L₂)` with `U(1)` boundary twist
`α = (α₁, α₂)` normalized by `S_α^{phys}(z) ~ 1 / (2π L₁ z)` as `z → 0`:
`S_α^{phys}(z) = (1 / (2π L₁)) e^{2π i α₁ z} ϑ₁'(0 | iρ) C_u(z)`. -/
def twistedSzegoPhys (L₁ L₂ : ℝ) (α : ℝ × ℝ) (z : ℂ) : ℂ :=
  (1 / (2 * (Real.pi : ℂ) * (L₁ : ℂ))) *
    Complex.exp (2 * Real.pi * Complex.I * (α.1 : ℂ) * z) *
    deriv (jacobiTheta1Rect (L₂ / L₁)) 0 *
    cauchyThetaKernel (L₂ / L₁) ((α.2 : ℂ) + Complex.I * ((L₂ / L₁ : ℝ) : ℂ) * (α.1 : ℂ)) z

theorem twistedSzegoPhys_eq_mul_dimless {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (α : ℝ × ℝ) (z : ℂ) :
    twistedSzegoPhys L₁ L₂ α z =
      ((dedekindEtaRect (L₂ / L₁) ^ 2 / L₁ : ℝ) : ℂ) * twistedSzegoDimless (L₂ / L₁) α z := by
  unfold twistedSzegoPhys twistedSzegoDimless
  rw [deriv_jacobiTheta1Rect_zero (div_pos hL₂ hL₁)]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hL1 : (L₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL₁.ne'
  push_cast; field_simp [hpi, hL1]

lemma cauchyThetaKernel_add_one {ρ : ℝ} (hρ : 0 < ρ) (u z : ℂ) :
    cauchyThetaKernel ρ u (z + 1) = cauchyThetaKernel ρ u z := by
  unfold cauchyThetaKernel
  rw [show z + 1 + u = (z + u) + 1 by ring, jacobiTheta1Rect_add_one hρ, jacobiTheta1Rect_add_one hρ]
  ring

lemma cauchyThetaKernel_add_I_mul {ρ : ℝ} (hρ : 0 < ρ) (u z : ℂ) :
    cauchyThetaKernel ρ u (z + Complex.I * (ρ : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * u) * cauchyThetaKernel ρ u z := by
  unfold cauchyThetaKernel
  rw [show z + Complex.I * (ρ : ℂ) + u = (z + u) + Complex.I * (ρ : ℂ) by ring,
    jacobiTheta1Rect_add_I_mul hρ, jacobiTheta1Rect_add_I_mul hρ]
  have hexp : Complex.exp ((Real.pi : ℂ) * (ρ : ℂ) - 2 * Real.pi * Complex.I * (z + u)) =
      Complex.exp (-2 * Real.pi * Complex.I * u) *
        Complex.exp ((Real.pi : ℂ) * (ρ : ℂ) - 2 * Real.pi * Complex.I * z) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hexp]; field_simp [Complex.exp_ne_zero _]

/-- Exact `U(1)` boundary twist along the first cycle `z ↦ z + 1`:
`K_α(z + 1) = e^{2π i α₁} K_α(z)`. -/
theorem twistedSzegoDimless_add_one {ρ : ℝ} (hρ : 0 < ρ) (α : ℝ × ℝ) (z : ℂ) :
    twistedSzegoDimless ρ α (z + 1) =
      Complex.exp (2 * Real.pi * Complex.I * (α.1 : ℂ)) * twistedSzegoDimless ρ α z := by
  unfold twistedSzegoDimless
  rw [cauchyThetaKernel_add_one hρ, mul_add, mul_one, Complex.exp_add]; ring

/-- Exact `U(1)` boundary twist along the second cycle `z ↦ z + iρ`:
`K_α(z + iρ) = e^{-2π i α₂} K_α(z)`. -/
theorem twistedSzegoDimless_add_I_mul {ρ : ℝ} (hρ : 0 < ρ) (α : ℝ × ℝ) (z : ℂ) :
    twistedSzegoDimless ρ α (z + Complex.I * (ρ : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * (α.2 : ℂ)) * twistedSzegoDimless ρ α z := by
  unfold twistedSzegoDimless
  rw [cauchyThetaKernel_add_I_mul hρ, mul_add, Complex.exp_add]
  have hcomb : Complex.exp (2 * Real.pi * Complex.I * (α.1 : ℂ) * (Complex.I * (ρ : ℂ))) *
      Complex.exp (-2 * Real.pi * Complex.I * ((α.2 : ℂ) + Complex.I * (ρ : ℂ) * (α.1 : ℂ))) =
      Complex.exp (-2 * Real.pi * Complex.I * (α.2 : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; ring
  calc Complex.exp (2 * Real.pi * Complex.I * (α.1 : ℂ) * z) *
        Complex.exp (2 * Real.pi * Complex.I * (α.1 : ℂ) * (Complex.I * (ρ : ℂ))) *
        (dedekindEtaRect ρ : ℂ) *
        (Complex.exp (-2 * Real.pi * Complex.I * ((α.2 : ℂ) + Complex.I * (ρ : ℂ) * (α.1 : ℂ))) *
          cauchyThetaKernel ρ ((α.2 : ℂ) + Complex.I * (ρ : ℂ) * (α.1 : ℂ)) z)
      = (Complex.exp (2 * Real.pi * Complex.I * (α.1 : ℂ) * (Complex.I * (ρ : ℂ))) *
          Complex.exp (-2 * Real.pi * Complex.I * ((α.2 : ℂ) + Complex.I * (ρ : ℂ) * (α.1 : ℂ)))) *
        (Complex.exp (2 * Real.pi * Complex.I * (α.1 : ℂ) * z) * (dedekindEtaRect ρ : ℂ) *
          cauchyThetaKernel ρ ((α.2 : ℂ) + Complex.I * (ρ : ℂ) * (α.1 : ℂ)) z) := by ring
    _ = _ := by rw [hcomb]

theorem cauchyThetaKernel_add_lattice {ρ : ℝ} (hρ : 0 < ρ) (u z : ℂ) (n m : ℤ) :
    cauchyThetaKernel ρ u (z + (n : ℂ) + Complex.I * (ρ : ℂ) * (m : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * u * (m : ℂ)) * cauchyThetaKernel ρ u z := by
  have h1 : ∀ (k : ℤ) (w : ℂ), cauchyThetaKernel ρ u (w + (k : ℂ)) = cauchyThetaKernel ρ u w := fun k => by
    induction k using Int.induction_on with
    | zero => intro w; simp
    | succ r ih => intro w; push_cast at ih ⊢; rw [← add_assoc, cauchyThetaKernel_add_one hρ, ih]
    | pred r ih =>
      intro w; push_cast at ih ⊢
      have := cauchyThetaKernel_add_one hρ u (w + (-(r : ℂ) - 1))
      rw [show w + (-(r : ℂ) - 1) + 1 = w + -(r : ℂ) by ring] at this; rw [← this, ih]
  have h2 : ∀ (k : ℤ) (w : ℂ), cauchyThetaKernel ρ u (w + Complex.I * (ρ : ℂ) * (k : ℂ)) =
      Complex.exp (-2 * Real.pi * Complex.I * u * (k : ℂ)) * cauchyThetaKernel ρ u w := fun k => by
    induction k using Int.induction_on with
    | zero => intro w; simp
    | succ r ih =>
      intro w; push_cast at ih ⊢
      rw [show w + Complex.I * (ρ : ℂ) * ((r : ℂ) + 1) = (w + Complex.I * (ρ : ℂ) * (r : ℂ)) + Complex.I * (ρ : ℂ) by ring,
        cauchyThetaKernel_add_I_mul hρ, ih, ← mul_assoc, ← Complex.exp_add]; congr 2; ring
    | pred r ih =>
      intro w; push_cast at ih ⊢
      have hstep := cauchyThetaKernel_add_I_mul hρ u (w + Complex.I * (ρ : ℂ) * (-(r : ℂ) - 1))
      rw [show w + Complex.I * (ρ : ℂ) * (-(r : ℂ) - 1) + Complex.I * (ρ : ℂ) =
        w + Complex.I * (ρ : ℂ) * -(r : ℂ) by ring] at hstep
      have hinv := congrArg (Complex.exp (2 * Real.pi * Complex.I * u) * ·) hstep
      rw [← mul_assoc, ← Complex.exp_add,
        show 2 * Real.pi * Complex.I * u + -2 * Real.pi * Complex.I * u = 0 by ring,
        Complex.exp_zero, one_mul] at hinv
      rw [← hinv, ih, ← mul_assoc, ← Complex.exp_add]; congr 2; ring
  rw [h2 m (z + (n : ℂ)), h1 n z]

/-! ### 2. Combinatorial Product Splitting Helpers -/

theorem prod_lt_succ {n : ℕ} (F : Fin (n + 1) → Fin (n + 1) → ℂ) :
    (∏ i : Fin (n + 1), ∏ j ∈ Finset.univ.filter (fun j => i < j), F i j) =
      (∏ j : Fin n, F 0 j.succ) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j), F i.succ j.succ) := by
  rw [Fin.prod_univ_succ]; congr 1
  · refine Finset.prod_bij (fun j _ => j.pred (by intro h; simp [h] at *)) ?_ ?_ ?_ ?_
    · intro j _; exact Finset.mem_univ _
    · intro j₁ hj₁ j₂ hj₂ h
      have h1 : j₁ ≠ 0 := ne_of_gt (Finset.mem_filter.mp hj₁).2
      have h2 : j₂ ≠ 0 := ne_of_gt (Finset.mem_filter.mp hj₂).2
      have := congrArg Fin.succ h; simpa [Fin.succ_pred _ h1, Fin.succ_pred _ h2] using this
    · intro j _
      exact ⟨j.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_pos j⟩, by simp⟩
    · intro j hj
      have h1 : j ≠ 0 := ne_of_gt (Finset.mem_filter.mp hj).2
      simp [Fin.succ_pred _ h1]
  · refine Finset.prod_congr rfl fun i _ => ?_
    refine Finset.prod_bij (fun j hj => j.pred (ne_of_gt ((Fin.zero_le _).trans_lt (Finset.mem_filter.mp hj).2)))
      ?_ ?_ ?_ ?_
    · intro j hj
      have hlt : i.succ < j := (Finset.mem_filter.mp hj).2
      have hne : j ≠ 0 := ne_of_gt ((Fin.zero_le _).trans_lt hlt)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rwa [← Fin.succ_lt_succ_iff, Fin.succ_pred _ hne]
    · intro j₁ hj₁ j₂ hj₂ h
      have h1 : j₁ ≠ 0 := ne_of_gt ((Fin.zero_le _).trans_lt (Finset.mem_filter.mp hj₁).2)
      have h2 : j₂ ≠ 0 := ne_of_gt ((Fin.zero_le _).trans_lt (Finset.mem_filter.mp hj₂).2)
      have := congrArg Fin.succ h; simpa [Fin.succ_pred _ h1, Fin.succ_pred _ h2] using this
    · intro j hj
      exact ⟨j.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_lt_succ_iff.mpr (Finset.mem_filter.mp hj).2⟩, by simp⟩
    · intro j hj
      have h1 : j ≠ 0 := ne_of_gt ((Fin.zero_le _).trans_lt (Finset.mem_filter.mp hj).2)
      simp [Fin.succ_pred _ h1]

theorem prod_lt_remove {n : ℕ} (k : Fin (n + 1)) (F : Fin (n + 1) → Fin (n + 1) → ℂ) :
    (∏ i : Fin (n + 1), ∏ j ∈ Finset.univ.filter (fun j => i < j), F i j) =
      (∏ a ∈ Finset.univ.filter (fun a => a < k), F a k) *
        (∏ b ∈ Finset.univ.filter (fun b => k < b), F k b) *
        (∏ i : Fin n, ∏ j ∈ Finset.univ.filter (fun j => i < j), F (k.succAbove i) (k.succAbove j)) := by
  let S : Finset (Fin (n + 1) × Fin (n + 1)) := Finset.univ.filter (fun p => p.1 < p.2)
  have hL : (∏ i : Fin (n + 1), ∏ j ∈ Finset.univ.filter (fun j => i < j), F i j) =
      ∏ p ∈ S, F p.1 p.2 := by
    rw [Finset.prod_sigma']
    refine Finset.prod_bij (fun x _ => (x.1, x.2)) ?_ ?_ ?_ ?_
    · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2⟩
    · intro x₁ _ x₂ _ h; cases x₁; cases x₂; simpa using h
    · intro p hp; exact ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩, rfl⟩
    · intro _ _; rfl
  let S1 := S.filter (fun p => p.2 = k)
  let S2 := S.filter (fun p => p.1 = k)
  let S3 := S.filter (fun p => p.1 ≠ k ∧ p.2 ≠ k)
  have hpart : S = S1 ∪ S2 ∪ S3 := by
    ext ⟨a, b⟩; simp only [S, S1, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hab
      by_cases hb : b = k
      · left; left; exact ⟨hab, hb⟩
      · by_cases ha : a = k
        · left; right; exact ⟨hab, ha⟩
        · right; exact ⟨hab, ha, hb⟩
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun p h1 h2 => by
    have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).2
    rw [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2] at hlt; exact lt_irrefl k hlt
  have hd123 : Disjoint (S1 ∪ S2) S3 := Finset.disjoint_left.mpr fun p h12 h3 => by
    rcases Finset.mem_union.mp h12 with h1 | h2
    · exact (Finset.mem_filter.mp h3).2.2 (Finset.mem_filter.mp h1).2
    · exact (Finset.mem_filter.mp h3).2.1 (Finset.mem_filter.mp h2).2
  rw [hL, hpart, Finset.prod_union hd123, Finset.prod_union hd12]
  congr 1; congr 1
  · refine Finset.prod_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro p hp; have h := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2 ▸ (Finset.mem_filter.mp h.1).2⟩
    · intro p₁ h1 p₂ h2 heq
      exact Prod.ext heq ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
    · intro a ha
      exact ⟨(a, k), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩, rfl⟩, rfl⟩
    · intro p hp; rw [(Finset.mem_filter.mp hp).2]
  · refine Finset.prod_bij (fun p _ => p.2) ?_ ?_ ?_ ?_
    · intro p hp; have h := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2 ▸ (Finset.mem_filter.mp h.1).2⟩
    · intro p₁ h1 p₂ h2 heq
      exact Prod.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) heq
    · intro b hb
      exact ⟨(k, b), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩, rfl⟩, rfl⟩
    · intro p hp; rw [(Finset.mem_filter.mp hp).2]
  · symm; rw [Finset.prod_sigma']
    refine Finset.prod_bij (fun x _ => (k.succAbove x.1, k.succAbove x.2)) ?_ ?_ ?_ ?_
    · intro x hx
      have hlt : x.1 < x.2 := (Finset.mem_filter.mp (Finset.mem_sigma.mp hx).2).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succAbove_lt_succAbove_iff.mpr hlt⟩,
        Fin.succAbove_ne k x.1, Fin.succAbove_ne k x.2⟩
    · intro x₁ _ x₂ _ h
      have h1 := Fin.succAbove_right_injective (Prod.mk.inj h).1
      have h2 := Fin.succAbove_right_injective (Prod.mk.inj h).2
      cases x₁; cases x₂; simp at h1 h2; subst h1; subst h2; rfl
    · intro p hp
      have h1 := Finset.mem_filter.mp hp
      obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq h1.2.1
      obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq h1.2.2
      have hlt : i < j := Fin.succAbove_lt_succAbove_iff.mp (by rw [hi, hj]; exact (Finset.mem_filter.mp h1.1).2)
      exact ⟨⟨i, j⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩,
        Prod.ext hi hj⟩
    · intro _ _; rfl

theorem sum_sq_diff_lt_eq {n : ℕ} (a : Fin n → ℝ) :
    2 * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), (a i - a j) ^ 2) =
      ∑ i : Fin n, ∑ j : Fin n, (a i - a j) ^ 2 := by
  have hsplit : ∀ i : Fin n,
      (∑ j : Fin n, (a i - a j) ^ 2) =
        (∑ j ∈ Finset.univ.filter (fun j => i < j), (a i - a j) ^ 2) +
          (∑ j ∈ Finset.univ.filter (fun j => j < i), (a i - a j) ^ 2) := fun i => by
    have hdisj : Disjoint (Finset.univ.filter (fun j => i < j)) (Finset.univ.filter (fun j => j < i)) :=
      Finset.disjoint_left.mpr fun j h1 h2 => lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [← Finset.sum_union hdisj]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hnot => ?_
    have heq : j = i := by
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact (hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩))).elim
      · rfl
      · exact (hnot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩))).elim
    rw [heq, sub_self, zero_pow two_ne_zero]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => j < i), (a i - a j) ^ 2) =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), (a i - a j) ^ 2 := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro p hp; exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2⟩⟩
    · intro p₁ _ p₂ _ h; cases p₁; cases p₂; simp at h; rcases h with ⟨rfl, rfl⟩; rfl
    · intro q hq; exact ⟨⟨q.2, q.1⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_sigma.mp hq).2).2⟩⟩, rfl⟩
    · intro p _; dsimp; ring
  rw [hswap]; ring

theorem sum_sq_neutral_dipole {n : ℕ} (a b : Fin n → ℝ) :
    (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), ((a i - a j) ^ 2 + (b i - b j) ^ 2)) -
      (∑ i : Fin n, ∑ j : Fin n, (a i - b j) ^ 2) = -(∑ k : Fin n, (a k - b k)) ^ 2 := by
  have hexpand : ∀ (u v : Fin n → ℝ),
      (∑ i : Fin n, ∑ j : Fin n, (u i - v j) ^ 2) =
        (n : ℝ) * (∑ i : Fin n, u i ^ 2) + (n : ℝ) * (∑ j : Fin n, v j ^ 2) -
          2 * (∑ i : Fin n, u i) * (∑ j : Fin n, v j) := fun u v => by
    have h1 : ∀ i : Fin n, (∑ j : Fin n, (u i - v j) ^ 2) =
        (n : ℝ) * u i ^ 2 - 2 * u i * (∑ j : Fin n, v j) + (∑ j : Fin n, v j ^ 2) := fun i => by
      have hterm : ∀ j : Fin n, (u i - v j) ^ 2 = u i ^ 2 - 2 * u i * v j + v j ^ 2 := fun j => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h2u : (∑ x : Fin n, 2 * u x) = 2 * ∑ x : Fin n, u x := (Finset.mul_sum ..).symm
    rw [h2u]; ring
  have ha := sum_sq_diff_lt_eq a
  have hb := sum_sq_diff_lt_eq b
  rw [hexpand a a] at ha
  rw [hexpand b b] at hb
  have hab := hexpand a b
  have hsum_add : (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), ((a i - a j) ^ 2 + (b i - b j) ^ 2)) =
      (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), (a i - a j) ^ 2) +
        (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j), (b i - b j) ^ 2) := by
    simp_rw [Finset.sum_add_distrib]
  rw [hsum_add, hab, Finset.sum_sub_distrib]
  linarith [sq (∑ k : Fin n, a k - ∑ k : Fin n, b k)]

theorem card_lt_pairs (n : ℕ) :
    2 * (∑ i : Fin n, (Finset.univ.filter (fun j : Fin n => i < j)).card) = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    have h0 : (Finset.univ.filter (fun j : Fin (m + 1) => (0 : Fin (m + 1)) < j)).card = m := by
      have hsub : Finset.univ.filter (fun j : Fin (m + 1) => (0 : Fin (m + 1)) < j) =
          Finset.univ.erase 0 := by ext j; simp [Fin.pos_iff_ne_zero]
      rw [hsub, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
    have hs : ∀ i : Fin m,
        (Finset.univ.filter (fun j : Fin (m + 1) => i.succ < j)).card =
          (Finset.univ.filter (fun j : Fin m => i < j)).card := fun i => by
      refine Finset.card_bij (fun j hj => j.pred (ne_of_gt ((Fin.zero_le _).trans_lt (Finset.mem_filter.mp hj).2)))
        ?_ ?_ ?_
      · intro j hj
        have hlt := (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rwa [← Fin.succ_lt_succ_iff, Fin.succ_pred _ (ne_of_gt ((Fin.zero_le _).trans_lt hlt))]
      · intro j₁ h1 j₂ h2 heq
        have h1' := ne_of_gt ((Fin.zero_le _).trans_lt (Finset.mem_filter.mp h1).2)
        have h2' := ne_of_gt ((Fin.zero_le _).trans_lt (Finset.mem_filter.mp h2).2)
        have := congrArg Fin.succ heq; simpa [Fin.succ_pred _ h1', Fin.succ_pred _ h2'] using this
      · intro j hj
        exact ⟨j.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_lt_succ_iff.mpr (Finset.mem_filter.mp hj).2⟩, by simp⟩
    simp_rw [h0, hs]
    cases m with
    | zero => simp
    | succ k =>
      have : (k + 1) * (k + 1 - 1) = (k + 1) * k := rfl
      rw [this] at ih
      have : (k + 1 + 1) * (k + 1 + 1 - 1) = (k + 1 + 1) * (k + 1) := rfl
      rw [this]; linarith

end

end SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization
