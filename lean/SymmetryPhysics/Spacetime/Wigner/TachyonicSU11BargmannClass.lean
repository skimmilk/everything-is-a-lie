/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.TachyonicSU11BargmannIrred

/-!
# Bargmann's Classification Theorem for Admissible Unitary Irreducible `(𝔰𝔲(1, 1), U(1))`-Modules

On any irreducible **admissible** `U(1)`-finite unitary `(𝔰𝔲(1, 1), U(1))`-module `M` (finite
`U(1)` weight multiplicities and `U(1)`-finite span), normalizes the `Ep`/`Em` ladder from a unit
weight vector to obtain an orthonormal weight basis `{e_k | k ∈ S}` spanning `V`, proving:
1. every weight space has dimension `≤ 1`, and
2. `M` is unitarily `(𝔤, K)`-isomorphic to `bargmannModel F` for a globally unique
   `F : BargmannFamily` (`trivial`, `D_k⁺` including the limit of discrete series `D_{1/2}⁺`,
   `D_k⁻` including `D_{1/2}⁻`, `P_s^0`, `P_s^1`, or `C_σ`).

Note: The unconditional Harish-Chandra admissibility and Hilbert-to-`(𝔤, K)`-module bridge—proving
that every strongly continuous irreducible unitary Hilbert-space representation of `SU(1, 1)` has
`dim H(k) ≤ 1`, gives an irreducible admissible `(𝔰𝔲(1, 1), U(1))`-module, is globally unitarily
equivalent to another iff they share the same `BargmannFamily`, and realizes every `BargmannFamily`
on a concrete Hilbert space—is proved in `HarishChandraBridge/HarishChandraBridgeMaster.lean`.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open Complex
open scoped InnerProductSpace Classical
noncomputable section

/-- Normalized upward ladder vector `upVec M k₀ v₀ q r` at weight `k₀ + 2r`. -/
private noncomputable def upVec {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (M : SU11UnitaryGKModule V) (k₀ : ℤ) (v₀ : V) (q : ℝ) : ℕ → V
  | 0 => v₀
  | r + 1 =>
    let amp := Real.sqrt ((((k₀ + 2 * (r : ℤ) : ℤ) : ℝ) / 2) * ((((k₀ + 2 * (r : ℤ) : ℤ) : ℝ) / 2) + 1) - q)
    if amp = 0 then 0 else ((amp : ℂ)⁻¹) • M.Ep (upVec M k₀ v₀ q r)

/-- Normalized downward ladder vector `downVec M k₀ v₀ q r` at weight `k₀ - 2r`. -/
private noncomputable def downVec {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (M : SU11UnitaryGKModule V) (k₀ : ℤ) (v₀ : V) (q : ℝ) : ℕ → V
  | 0 => v₀
  | r + 1 =>
    let amp := Real.sqrt ((((k₀ - 2 * (r : ℤ) : ℤ) : ℝ) / 2) * ((((k₀ - 2 * (r : ℤ) : ℤ) : ℝ) / 2) - 1) - q)
    if amp = 0 then 0 else (-(amp : ℂ)⁻¹) • M.Em (downVec M k₀ v₀ q r)

private lemma upVec_zero_mono {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (M : SU11UnitaryGKModule V) (k₀ : ℤ) (v₀ : V) (q : ℝ) {r₁ r₂ : ℕ}
    (h12 : r₁ ≤ r₂) (h0 : upVec M k₀ v₀ q r₁ = 0) : upVec M k₀ v₀ q r₂ = 0 := by
  induction h12 with
  | refl => exact h0
  | step _ ih => simp only [upVec, ih, map_zero, smul_zero, ite_self]

private lemma downVec_zero_mono {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (M : SU11UnitaryGKModule V) (k₀ : ℤ) (v₀ : V) (q : ℝ) {r₁ r₂ : ℕ}
    (h12 : r₁ ≤ r₂) (h0 : downVec M k₀ v₀ q r₁ = 0) : downVec M k₀ v₀ q r₂ = 0 := by
  induction h12 with
  | refl => exact h0
  | step _ ih => simp only [downVec, ih, map_zero, smul_zero, ite_self]

/-- **Bargmann's Complete Classification Theorem:** Every irreducible **admissible** `U(1)`-finite
unitary `(𝔰𝔲(1, 1), U(1))`-module `M` on a complex inner product space `V` has weight
multiplicities `≤ 1` and is unitarily `(𝔤, K)`-isomorphic to `bargmannModel F` for a globally
unique `F : BargmannFamily` (`trivial`, `D_k⁺` including the limit of discrete series `D_{1/2}⁺`,
`D_k⁻` including `D_{1/2}⁻`, `P_s^0`, `P_s^1`, or `C_σ`). -/
theorem su11_bargmann_classification {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (M : SU11UnitaryGKModule V) (hirr : M.IsIrreducible) :
    (∀ k : ℤ, Module.finrank ℂ (M.weightSpace k) ≤ 1) ∧
    ∃! F : BargmannFamily, Nonempty (SU11GKUnitaryEquiv M (bargmannModel F)) := by
  obtain ⟨q, hQ, _⟩ := M.casimir_is_scalar hirr
  have hnt : Nontrivial V := hirr.1
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : V)
  obtain ⟨k₀, v₁, _, hv₁W, hv₁0⟩ := exists_weight_vec_of_H_inv M (S := ⊤) (fun _ _ => trivial) trivial hx₀
  let v₀ : V := ((‖v₁‖ : ℂ)⁻¹) • v₁
  have hv₀W : v₀ ∈ M.weightSpace k₀ := Submodule.smul_mem _ _ hv₁W
  have hv₀_norm : ‖v₀‖ = 1 := by
    simp only [v₀, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg v₁)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₁0)
  let S : Set ℤ := {k : ℤ | ∃ v ∈ M.weightSpace k, v ≠ 0}
  have hpos_ge {k : ℤ} (hk : k ∈ S) : 0 ≤ ((k : ℝ) / 2) * ((k : ℝ) / 2 + 1) - q := by
    obtain ⟨v, hv, hv0⟩ := hk
    have h1 := M.norm_sq_Ep_weight hQ hv
    have hnn : 0 ≤ (((k : ℝ) / 2) * ((k : ℝ) / 2 + 1) - q) * ‖v‖ ^ 2 := h1 ▸ sq_nonneg _
    exact nonneg_of_mul_nonneg_left hnn (sq_pos_of_pos (norm_pos_iff.mpr hv0))
  have hneg_ge {k : ℤ} (hk : k ∈ S) : 0 ≤ ((k : ℝ) / 2) * ((k : ℝ) / 2 - 1) - q := by
    obtain ⟨v, hv, hv0⟩ := hk
    have h1 := M.norm_sq_Em_weight hQ hv
    have hnn : 0 ≤ (((k : ℝ) / 2) * ((k : ℝ) / 2 - 1) - q) * ‖v‖ ^ 2 := h1 ▸ sq_nonneg _
    exact nonneg_of_mul_nonneg_left hnn (sq_pos_of_pos (norm_pos_iff.mpr hv0))
  let e : ℤ → V := fun k =>
    if Even (k - k₀) then
      if k₀ ≤ k then upVec M k₀ v₀ q ((k - k₀) / 2).toNat
      else downVec M k₀ v₀ q ((k₀ - k) / 2).toNat
    else 0
  have hup_mem : ∀ r : ℕ, upVec M k₀ v₀ q r ∈ M.weightSpace (k₀ + 2 * (r : ℤ)) := fun r => by
    induction r with
    | zero => simpa [upVec] using hv₀W
    | succ r ih =>
      simp only [upVec]; split_ifs
      · exact Submodule.zero_mem _
      · rw [show k₀ + 2 * ((r + 1 : ℕ) : ℤ) = k₀ + 2 * (r : ℤ) + 2 by push_cast; ring]
        exact Submodule.smul_mem _ _ (M.Ep_mem_weightSpace ih)
  have hdown_mem : ∀ r : ℕ, downVec M k₀ v₀ q r ∈ M.weightSpace (k₀ - 2 * (r : ℤ)) := fun r => by
    induction r with
    | zero => simpa [downVec] using hv₀W
    | succ r ih =>
      simp only [downVec]; split_ifs
      · exact Submodule.zero_mem _
      · rw [show k₀ - 2 * ((r + 1 : ℕ) : ℤ) = k₀ - 2 * (r : ℤ) - 2 by push_cast; ring]
        exact Submodule.smul_mem _ _ (M.Em_mem_weightSpace ih)
  have hup_Ep (r : ℕ) : M.Ep (upVec M k₀ v₀ q r) =
      (Real.sqrt ((((k₀ + 2 * (r : ℤ) : ℤ) : ℝ) / 2) * ((((k₀ + 2 * (r : ℤ) : ℤ) : ℝ) / 2) + 1) - q) : ℂ) •
        upVec M k₀ v₀ q (r + 1) := by
    set amp := Real.sqrt ((((k₀ + 2 * (r : ℤ) : ℤ) : ℝ) / 2) * ((((k₀ + 2 * (r : ℤ) : ℤ) : ℝ) / 2) + 1) - q)
    simp only [upVec]
    by_cases h0 : amp = 0
    · rw [if_pos h0, h0]; simp only [Complex.ofReal_zero, zero_smul]
      by_cases huv : upVec M k₀ v₀ q r = 0
      · rw [huv, map_zero]
      · have hpos := hpos_ge ⟨upVec M k₀ v₀ q r, hup_mem r, huv⟩
        have hsq : ((((k₀ + 2 * (r : ℤ) : ℤ) : ℝ) / 2) * ((((k₀ + 2 * (r : ℤ) : ℤ) : ℝ) / 2) + 1) - q) = 0 := by
          have := congr_arg (· ^ 2) h0; rwa [Real.sq_sqrt hpos, zero_pow two_ne_zero] at this
        have hnorm := M.norm_sq_Ep_weight hQ (hup_mem r)
        rw [hsq, zero_mul] at hnorm; exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    · rw [if_neg h0, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h0), one_smul]
  have hdown_Em (r : ℕ) : M.Em (downVec M k₀ v₀ q r) =
      (-(Real.sqrt ((((k₀ - 2 * (r : ℤ) : ℤ) : ℝ) / 2) * ((((k₀ - 2 * (r : ℤ) : ℤ) : ℝ) / 2) - 1) - q) : ℂ)) •
        downVec M k₀ v₀ q (r + 1) := by
    set amp := Real.sqrt ((((k₀ - 2 * (r : ℤ) : ℤ) : ℝ) / 2) * ((((k₀ - 2 * (r : ℤ) : ℤ) : ℝ) / 2) - 1) - q)
    simp only [downVec]
    by_cases h0 : amp = 0
    · rw [if_pos h0, h0]; simp only [Complex.ofReal_zero, neg_zero, zero_smul]
      by_cases huv : downVec M k₀ v₀ q r = 0
      · rw [huv, map_zero]
      · have hneg := hneg_ge ⟨downVec M k₀ v₀ q r, hdown_mem r, huv⟩
        have hsq : ((((k₀ - 2 * (r : ℤ) : ℤ) : ℝ) / 2) * ((((k₀ - 2 * (r : ℤ) : ℤ) : ℝ) / 2) - 1) - q) = 0 := by
          have := congr_arg (· ^ 2) h0; rwa [Real.sq_sqrt hneg, zero_pow two_ne_zero] at this
        have hnorm := M.norm_sq_Em_weight hQ (hdown_mem r)
        rw [hsq, zero_mul] at hnorm; exact norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    · rw [if_neg h0, smul_smul, neg_mul_neg, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h0), one_smul]
  have hup_Em (r : ℕ) : M.Em (upVec M k₀ v₀ q (r + 1)) =
      (-(Real.sqrt ((((k₀ + 2 * (r : ℤ) : ℤ) : ℝ) / 2) * ((((k₀ + 2 * (r : ℤ) : ℤ) : ℝ) / 2) + 1) - q) : ℂ)) •
        upVec M k₀ v₀ q r := by
    set amp := Real.sqrt ((((k₀ + 2 * (r : ℤ) : ℤ) : ℝ) / 2) * ((((k₀ + 2 * (r : ℤ) : ℤ) : ℝ) / 2) + 1) - q)
    simp only [upVec]
    by_cases h0 : amp = 0
    · rw [if_pos h0, h0, map_zero]; simp
    · rw [if_neg h0, map_smul, M.Em_Ep_weight hQ (hup_mem r), smul_smul]
      have hpos : 0 ≤ (((k₀ + 2 * (r : ℤ) : ℤ) : ℝ) / 2) * ((((k₀ + 2 * (r : ℤ) : ℤ) : ℝ) / 2) + 1) - q := by
        by_contra hlt; push Not at hlt; exact h0 (Real.sqrt_eq_zero_of_nonpos hlt.le)
      have hsq : (amp : ℂ) * (amp : ℂ) = ((((k₀ + 2 * (r : ℤ) : ℤ) : ℝ) / 2) * ((((k₀ + 2 * (r : ℤ) : ℤ) : ℝ) / 2) + 1) - q : ℝ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hpos]
      congr 1; have hne : (amp : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
      apply mul_left_cancel₀ hne; rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul, mul_neg, hsq]; push_cast; ring
  have hdown_Ep (r : ℕ) : M.Ep (downVec M k₀ v₀ q (r + 1)) =
      (Real.sqrt ((((k₀ - 2 * (r : ℤ) : ℤ) : ℝ) / 2) * ((((k₀ - 2 * (r : ℤ) : ℤ) : ℝ) / 2) - 1) - q) : ℂ) •
        downVec M k₀ v₀ q r := by
    set amp := Real.sqrt ((((k₀ - 2 * (r : ℤ) : ℤ) : ℝ) / 2) * ((((k₀ - 2 * (r : ℤ) : ℤ) : ℝ) / 2) - 1) - q)
    simp only [downVec]
    by_cases h0 : amp = 0
    · rw [if_pos h0, h0, map_zero]; simp
    · rw [if_neg h0, map_smul, M.Ep_Em_weight hQ (hdown_mem r), smul_smul]
      have hneg : 0 ≤ (((k₀ - 2 * (r : ℤ) : ℤ) : ℝ) / 2) * ((((k₀ - 2 * (r : ℤ) : ℤ) : ℝ) / 2) - 1) - q := by
        by_contra hlt; push Not at hlt; exact h0 (Real.sqrt_eq_zero_of_nonpos hlt.le)
      have hsq : (amp : ℂ) * (amp : ℂ) = ((((k₀ - 2 * (r : ℤ) : ℤ) : ℝ) / 2) * ((((k₀ - 2 * (r : ℤ) : ℤ) : ℝ) / 2) - 1) - q : ℝ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hneg]
      congr 1; have hne : (amp : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h0
      apply mul_left_cancel₀ hne
      calc (amp : ℂ) * (-((amp : ℂ)⁻¹) * ((q - (((k₀ - 2 * (r : ℤ) : ℤ) : ℝ) / 2) * ((((k₀ - 2 * (r : ℤ) : ℤ) : ℝ) / 2) - 1) : ℝ) : ℂ))
          = -((amp : ℂ) * (amp : ℂ)⁻¹) * ((q - (((k₀ - 2 * (r : ℤ) : ℤ) : ℝ) / 2) * ((((k₀ - 2 * (r : ℤ) : ℤ) : ℝ) / 2) - 1) : ℝ) : ℂ) := by ring
        _ = ((((k₀ - 2 * (r : ℤ) : ℤ) : ℝ) / 2) * ((((k₀ - 2 * (r : ℤ) : ℤ) : ℝ) / 2) - 1) - q : ℝ) := by
            rw [mul_inv_cancel₀ hne]; push_cast; ring
        _ = (amp : ℂ) * (amp : ℂ) := hsq.symm
  let U : Submodule ℂ V := Submodule.span ℂ (Set.range (upVec M k₀ v₀ q) ∪ Set.range (downVec M k₀ v₀ q))
  have hU_top : U = ⊤ := (hirr.2 U
    (fun v hv => Submodule.span_induction
      (fun _ hmem => by
        rcases hmem with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · rw [M.mem_weightSpace.mp (hup_mem r)]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨r, rfl⟩))
        · rw [M.mem_weightSpace.mp (hdown_mem r)]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨r, rfl⟩)))
      (by simp) (fun _ _ _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun _ _ _ hx => by rw [map_smul]; exact Submodule.smul_mem _ _ hx) hv)
    (fun v hv => Submodule.span_induction
      (fun _ hmem => by
        rcases hmem with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · rw [hup_Ep r]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨r + 1, rfl⟩))
        · cases r with
          | zero => change M.Ep (upVec M k₀ v₀ q 0) ∈ U; rw [hup_Ep 0]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨1, rfl⟩))
          | succ r => rw [hdown_Ep r]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨r, rfl⟩)))
      (by simp) (fun _ _ _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun _ _ _ hx => by rw [map_smul]; exact Submodule.smul_mem _ _ hx) hv)
    (fun v hv => Submodule.span_induction
      (fun _ hmem => by
        rcases hmem with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · cases r with
          | zero => change M.Em (downVec M k₀ v₀ q 0) ∈ U; rw [hdown_Em 0]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨1, rfl⟩))
          | succ r => rw [hup_Em r]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨r, rfl⟩))
        · rw [hdown_Em r]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨r + 1, rfl⟩)))
      (by simp) (fun _ _ _ _ hx hy => by rw [map_add]; exact Submodule.add_mem _ hx hy)
      (fun _ _ _ hx => by rw [map_smul]; exact Submodule.smul_mem _ _ hx) hv)).resolve_left fun hbot => by
        have h0 : v₀ = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ Submodule.subset_span (Or.inl ⟨0, rfl⟩))
        rw [h0, norm_zero] at hv₀_norm; exact zero_ne_one hv₀_norm
  have he_mem (k : ℤ) : e k ∈ M.weightSpace k := by
    simp only [e]; split_ifs with hev hle
    · obtain ⟨t, ht⟩ := hev; have h1 := hup_mem ((k - k₀) / 2).toNat
      rwa [show k₀ + 2 * (((k - k₀) / 2).toNat : ℤ) = k by omega] at h1
    · obtain ⟨t, ht⟩ := hev; have h1 := hdown_mem ((k₀ - k) / 2).toNat
      rwa [show k₀ - 2 * (((k₀ - k) / 2).toNat : ℤ) = k by omega] at h1
    · exact Submodule.zero_mem _
  have hU_eq_e : Submodule.span ℂ (Set.range e) = ⊤ := eq_top_iff.mpr (hU_top ▸ Submodule.span_le.mpr (by
    rintro _ (⟨r, rfl⟩ | ⟨r, rfl⟩)
    · exact Submodule.subset_span ⟨k₀ + 2 * (r : ℤ), by
        simp only [e, add_sub_cancel_left]
        rw [if_pos ⟨r, by ring⟩, if_pos (by omega), show ((2 * (r : ℤ)) / 2).toNat = r by omega]⟩
    · rcases r with _ | r
      · exact Submodule.subset_span ⟨k₀, by simp [e, upVec, downVec]⟩
      · exact Submodule.subset_span ⟨k₀ - 2 * ((r + 1 : ℕ) : ℤ), by
          simp only [e]
          rw [if_pos ⟨-(r + 1 : ℤ), by push_cast; ring⟩, if_neg (by omega),
            show ((k₀ - (k₀ - 2 * ((r + 1 : ℕ) : ℤ))) / 2).toNat = r + 1 by omega]⟩))
  have hweight_le (k : ℤ) : M.weightSpace k ≤ Submodule.span ℂ ({e k} : Set V) := fun w hw => by
    have hw_span : w ∈ Submodule.span ℂ (Set.range e) := by rw [hU_eq_e]; trivial
    have hfin : ∃ s : Finset ℤ, ∃ c : ℤ → ℂ, w = ∑ j ∈ s, c j • e j :=
      Submodule.span_induction (p := fun x _ => ∃ (s : Finset ℤ) (c : ℤ → ℂ), x = ∑ j ∈ s, c j • e j)
        (by rintro _ ⟨j, rfl⟩; exact ⟨{j}, fun l => if l = j then 1 else 0, by simp⟩)
        ⟨∅, fun _ => 0, by simp⟩
        (by rintro x y _ _ ⟨sx, cx, rfl⟩ ⟨sy, cy, rfl⟩
            refine ⟨sx ∪ sy, fun j => (if j ∈ sx then cx j else 0) + (if j ∈ sy then cy j else 0), ?_⟩
            simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]; congr 1
            · rw [Finset.sum_ite_mem, Finset.union_inter_cancel_left]
            · rw [Finset.sum_ite_mem, Finset.union_inter_cancel_right])
        (by rintro a x _ ⟨s, c, rfl⟩; exact ⟨s, fun j => a * c j, by rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [mul_smul]⟩)
        hw_span
    obtain ⟨s, c, hwc⟩ := hfin
    let c₀ : ℂ := if k ∈ s then c k else 0
    have hdiff : w - c₀ • e k = 0 := by
      refine inner_self_eq_zero (𝕜 := ℂ) |>.mp ?_
      have hmem_k : w - c₀ • e k ∈ M.weightSpace k := Submodule.sub_mem _ hw (Submodule.smul_mem _ _ (he_mem k))
      have hsum_eq : w - c₀ • e k = ∑ j ∈ s.erase k, c j • e j := by
        by_cases hks : k ∈ s
        · simp only [c₀, hks, ↓reduceIte]; rw [hwc, ← Finset.add_sum_erase s _ hks]; abel
        · simp only [c₀, hks, ↓reduceIte, zero_smul, sub_zero, Finset.erase_eq_of_notMem hks, hwc]
      conv_lhs => arg 2; rw [hsum_eq]
      rw [sum_inner]; refine Finset.sum_eq_zero fun j hj => ?_
      rw [inner_smul_left, M.weightSpace_orth (Finset.ne_of_mem_erase hj) (he_mem j) hmem_k, mul_zero]
    rw [sub_eq_zero.mp hdiff]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have hmult : ∀ k : ℤ, Module.finrank ℂ (M.weightSpace k) ≤ 1 := fun k => by
    have := M.weight_finDim k
    calc Module.finrank ℂ (M.weightSpace k)
        ≤ Module.finrank ℂ (Submodule.span ℂ ({e k} : Set V)) := Submodule.finrank_mono (hweight_le k)
      _ ≤ 1 := by
          by_cases h0 : e k = 0
          · rw [h0, Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
          · rw [finrank_span_singleton h0]
  refine ⟨hmult, ?_⟩
  have hup_norm : ∀ r : ℕ, ‖upVec M k₀ v₀ q r‖ = 1 ∨ upVec M k₀ v₀ q r = 0 := fun r => by
    induction r with
    | zero => left; exact hv₀_norm
    | succ r ih =>
      simp only [upVec]; split_ifs with h0
      · exact Or.inr rfl
      · rcases ih with h1 | hzero
        · left
          have hns := M.norm_sq_Ep_weight hQ (hup_mem r); rw [h1, one_pow, mul_one] at hns
          have hne_pos : 0 < Real.sqrt ((((k₀ + 2 * (r : ℤ) : ℤ) : ℝ) / 2) * ((((k₀ + 2 * (r : ℤ) : ℤ) : ℝ) / 2) + 1) - q) :=
            lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
          have hnorm_ep : ‖M.Ep (upVec M k₀ v₀ q r)‖ =
              Real.sqrt ((((k₀ + 2 * (r : ℤ) : ℤ) : ℝ) / 2) * ((((k₀ + 2 * (r : ℤ) : ℤ) : ℝ) / 2) + 1) - q) := by
            rw [← Real.sqrt_sq (norm_nonneg _), hns]
          rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hne_pos.le, hnorm_ep, inv_mul_cancel₀ h0]
        · right; rw [hzero, map_zero, smul_zero]
  have hdown_norm : ∀ r : ℕ, ‖downVec M k₀ v₀ q r‖ = 1 ∨ downVec M k₀ v₀ q r = 0 := fun r => by
    induction r with
    | zero => left; exact hv₀_norm
    | succ r ih =>
      simp only [downVec]; split_ifs with h0
      · exact Or.inr rfl
      · rcases ih with h1 | hzero
        · left
          have hns := M.norm_sq_Em_weight hQ (hdown_mem r); rw [h1, one_pow, mul_one] at hns
          have hne_pos : 0 < Real.sqrt ((((k₀ - 2 * (r : ℤ) : ℤ) : ℝ) / 2) * ((((k₀ - 2 * (r : ℤ) : ℤ) : ℝ) / 2) - 1) - q) :=
            lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
          have hnorm_em : ‖M.Em (downVec M k₀ v₀ q r)‖ =
              Real.sqrt ((((k₀ - 2 * (r : ℤ) : ℤ) : ℝ) / 2) * ((((k₀ - 2 * (r : ℤ) : ℤ) : ℝ) / 2) - 1) - q) := by
            rw [← Real.sqrt_sq (norm_nonneg _), hns]
          rw [norm_smul, norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg hne_pos.le, hnorm_em, inv_mul_cancel₀ h0]
        · right; rw [hzero, map_zero, smul_zero]
  have he_norm (k : ℤ) : ‖e k‖ = 1 ∨ e k = 0 := by
    simp only [e]; split_ifs; exact hup_norm _; exact hdown_norm _; exact Or.inr rfl
  have hS_iff (k : ℤ) : k ∈ S ↔ e k ≠ 0 := by
    refine ⟨fun ⟨w, hw, hw0⟩ he0 => hw0 ?_, fun he0 => ⟨e k, he_mem k, he0⟩⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hweight_le k hw); rw [he0, smul_zero] at hc; exact hc.symm
  have hEp_step (k : ℤ) : M.Ep (e k) = (Real.sqrt (((k : ℝ) / 2) * ((k : ℝ) / 2 + 1) - q) : ℂ) • e (k + 2) := by
    by_cases hev : Even (k - k₀)
    · have hev2 : Even (k + 2 - k₀) := by rw [show k + 2 - k₀ = (k - k₀) + 2 by ring]; exact hev.add even_two
      rcases le_or_gt k₀ k with hle | hlt
      · simp only [e, hev, hev2, hle, show k₀ ≤ k + 2 by omega, ↓reduceIte]
        have hidx : ((k + 2 - k₀) / 2).toNat = ((k - k₀) / 2).toNat + 1 := by omega
        have hk_eq : k₀ + 2 * (((k - k₀) / 2).toNat : ℤ) = k := by obtain ⟨t, ht⟩ := hev; omega
        rw [hidx, hup_Ep, hk_eq]
      · simp only [e, hev, hev2, not_le.mpr hlt, ↓reduceIte]
        obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by obtain ⟨t, ht⟩ := hev; omega : ((k₀ - k) / 2).toNat ≠ 0)
        rw [hr, hdown_Ep]
        have hk_eq : k₀ - 2 * (r : ℤ) = k + 2 := by obtain ⟨t, ht⟩ := hev; omega
        rw [show ((((k₀ - 2 * (r : ℤ) : ℤ) : ℝ) / 2) * ((((k₀ - 2 * (r : ℤ) : ℤ) : ℝ) / 2) - 1) - q) =
          ((k : ℝ) / 2) * ((k : ℝ) / 2 + 1) - q by rw [hk_eq]; push_cast; ring]
        congr 1; by_cases hle2 : k₀ ≤ k + 2
        · have hr0 : r = 0 := by omega
          subst hr0; rw [if_pos hle2, show ((k + 2 - k₀) / 2).toNat = 0 by omega]; rfl
        · rw [if_neg hle2]; congr 1; omega
    · have hev2 : ¬ Even (k + 2 - k₀) := fun h => hev (by
        have := h.sub even_two; rwa [show k + 2 - k₀ - 2 = k - k₀ by ring] at this)
      simp [e, hev, hev2]
  have hEm_step (k : ℤ) : M.Em (e k) = (-(Real.sqrt (((k : ℝ) / 2) * ((k : ℝ) / 2 - 1) - q) : ℂ)) • e (k - 2) := by
    by_cases hev : Even (k - k₀)
    · have hev2 : Even (k - 2 - k₀) := by rw [show k - 2 - k₀ = (k - k₀) - 2 by ring]; exact hev.sub even_two
      rcases lt_or_ge k₀ k with hlt | hle
      · simp only [e, hev, hev2, hlt.le, ↓reduceIte]
        obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by obtain ⟨t, ht⟩ := hev; omega : ((k - k₀) / 2).toNat ≠ 0)
        rw [hr, hup_Em]
        have hk_eq : k₀ + 2 * (r : ℤ) = k - 2 := by obtain ⟨t, ht⟩ := hev; omega
        rw [show ((((k₀ + 2 * (r : ℤ) : ℤ) : ℝ) / 2) * ((((k₀ + 2 * (r : ℤ) : ℤ) : ℝ) / 2) + 1) - q) =
          ((k : ℝ) / 2) * ((k : ℝ) / 2 - 1) - q by rw [hk_eq]; push_cast; ring]
        congr 1; rw [if_pos (by obtain ⟨t, ht⟩ := hev; omega)]; congr 1; omega
      · simp only [e, hev, hev2, show ¬ (k₀ ≤ k - 2) by omega, ↓reduceIte]
        have hidx : ((k₀ - (k - 2)) / 2).toNat = ((k₀ - k) / 2).toNat + 1 := by omega
        have hk_eq : k₀ - 2 * (((k₀ - k) / 2).toNat : ℤ) = k := by obtain ⟨t, ht⟩ := hev; omega
        by_cases heq0 : k = k₀
        · subst heq0; simp only [le_refl, ↓reduceIte, sub_self, Int.zero_ediv]
          rw [show ((k - (k - 2)) / 2).toNat = 1 by omega]; simpa [upVec, downVec] using hdown_Em 0
        · rw [if_neg (by omega), hidx, hdown_Em, hk_eq]
    · have hev2 : ¬ Even (k - 2 - k₀) := fun h => hev (by
        have := h.add even_two; rwa [show k - 2 - k₀ + 2 = k - k₀ by ring] at this)
      simp [e, hev, hev2]
  have hS_up (k : ℤ) (hk : k ∈ S) : k + 2 ∈ S ↔ ((k : ℝ) / 2) * ((k : ℝ) / 2 + 1) - q > 0 := by
    rw [hS_iff k] at hk; rw [hS_iff (k + 2)]
    have h1 := M.norm_sq_Ep_weight hQ (he_mem k)
    rw [(he_norm k).resolve_right hk, one_pow, mul_one, hEp_step k] at h1
    constructor
    · intro h2; have hpos := hpos_ge ((hS_iff k).mpr hk)
      by_contra hle; push Not at hle
      have heq0 : ((k : ℝ) / 2) * ((k : ℝ) / 2 + 1) - q = 0 := le_antisymm hle hpos
      have hEm_val : ((((k + 2 : ℤ) : ℝ) / 2) * ((((k + 2 : ℤ) : ℝ) / 2) - 1) - q) = 0 := by push_cast; linarith
      by_cases hev : Even (k - k₀)
      · rcases le_or_gt k₀ k with hlek | hltk
        · apply h2; simp only [e, show Even (k + 2 - k₀) by rw [show k + 2 - k₀ = k - k₀ + 2 by ring]; exact hev.add even_two,
            show k₀ ≤ k + 2 by omega, ↓reduceIte, show ((k + 2 - k₀) / 2).toNat = ((k - k₀) / 2).toNat + 1 by omega, upVec]
          rw [show k₀ + 2 * (((k - k₀) / 2).toNat : ℤ) = k by obtain ⟨t, ht⟩ := hev; omega, heq0, Real.sqrt_zero, if_pos rfl]
        · apply hk; simp only [e, hev, not_le.mpr hltk, ↓reduceIte]
          obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (by obtain ⟨t, ht⟩ := hev; omega : ((k₀ - k) / 2).toNat ≠ 0)
          rw [hr, downVec, show k₀ - 2 * (r : ℤ) = k + 2 by obtain ⟨t, ht⟩ := hev; omega, hEm_val, Real.sqrt_zero, if_pos rfl]
      · exact hk (by simp [e, hev])
    · intro hgt h0; rw [h0, smul_zero, norm_zero, zero_pow two_ne_zero] at h1; linarith
  have hS_down (k : ℤ) (hk : k ∈ S) : k - 2 ∈ S ↔ ((k : ℝ) / 2) * ((k : ℝ) / 2 - 1) - q > 0 := by
    by_cases hm : k - 2 ∈ S
    · have h1 := (hS_up (k - 2) hm).mp (by simpa using hk); exact ⟨fun _ => by push_cast at h1; linarith, fun _ => hm⟩
    · refine ⟨fun h => absurd h hm, fun hgt => ?_⟩
      exfalso; apply hm; rw [hS_iff]
      have h1 := M.norm_sq_Em_weight hQ (he_mem k)
      rw [(he_norm k).resolve_right ((hS_iff k).mp hk), one_pow, mul_one, hEm_step k] at h1
      intro h0; rw [h0, smul_zero, norm_zero, zero_pow two_ne_zero] at h1; linarith
  have hk₀S : k₀ ∈ S := (hS_iff k₀).mpr (by
    simp [e, upVec, show v₀ ≠ 0 from fun h0 => by rw [h0, norm_zero] at hv₀_norm; exact zero_ne_one hv₀_norm])
  have hpar (k : ℤ) (hk : k ∈ S) : Even (k - k₀) := by by_contra hodd; exact (hS_iff k).mp hk (by simp [e, hodd])
  have hinterval (k₁ k₂ k₃ : ℤ) (h₁ : k₁ ∈ S) (h₃ : k₃ ∈ S) (h12 : k₁ ≤ k₂) (h23 : k₂ ≤ k₃)
      (hev12 : Even (k₂ - k₁)) : k₂ ∈ S := by
    have hev2 : Even (k₂ - k₀) := by
      have := hev12.add (hpar k₁ h₁); rwa [show k₂ - k₁ + (k₁ - k₀) = k₂ - k₀ by ring] at this
    rw [hS_iff]; intro he2
    rcases le_or_gt k₀ k₂ with hle | hlt
    · have h0u : upVec M k₀ v₀ q ((k₂ - k₀) / 2).toNat = 0 := by simpa [e, hev2, hle] using he2
      have h3 : k₀ ≤ k₃ := le_trans hle h23
      exact (hS_iff k₃).mp h₃ (by
        simp only [e, hpar k₃ h₃, h3, ↓reduceIte]
        exact upVec_zero_mono M k₀ v₀ q (by omega) h0u)
    · have h0d : downVec M k₀ v₀ q ((k₀ - k₂) / 2).toNat = 0 := by simpa [e, hev2, not_le.mpr hlt] using he2
      have h1 : ¬ (k₀ ≤ k₁) := by omega
      exact (hS_iff k₁).mp h₁ (by
        simp only [e, hpar k₁ h₁, h1, ↓reduceIte]
        exact downVec_zero_mono M k₀ v₀ q (by omega) h0d)
  obtain ⟨F, hSF, hqF⟩ := classify_bargmann_spectrum hk₀S hpar hinterval (fun _ hk => hpos_ge hk)
    (fun _ hk => hneg_ge hk) hS_up hS_down
  let toV (u : BargmannCarrier F) : V :=
    ∑ k ∈ (bargmann_finite_supp F u).1.toFinset, bargmannCoord F u k • e k
  have htoV_sum (u : BargmannCarrier F) (s : Finset ℤ)
      (hs : {k | bargmannCoord F u k ≠ 0} ⊆ (s : Set ℤ)) :
      toV u = ∑ k ∈ s, bargmannCoord F u k • e k :=
    Finset.sum_subset (fun k hk => hs ((bargmann_finite_supp F u).1.mem_toFinset.mp hk)) fun k _ hk => by
      have h0 : bargmannCoord F u k = 0 := by simpa using hk
      simp [h0]
  have htoV_inner (u v : BargmannCarrier F) : ⟪toV u, toV v⟫_ℂ = ⟪u, v⟫_ℂ := by
    let s := (bargmann_finite_supp F u).1.toFinset ∪ (bargmann_finite_supp F v).1.toFinset
    have hsu : {k | bargmannCoord F u k ≠ 0} ⊆ (s : Set ℤ) := fun k hk =>
      Finset.mem_coe.mpr (Finset.mem_union_left _ ((bargmann_finite_supp F u).1.mem_toFinset.mpr hk))
    have hsv : {k | bargmannCoord F v k ≠ 0} ⊆ (s : Set ℤ) := fun k hk =>
      Finset.mem_coe.mpr (Finset.mem_union_right _ ((bargmann_finite_supp F v).1.mem_toFinset.mpr hk))
    rw [htoV_sum u s hsu, htoV_sum v s hsv]
    conv_rhs => rw [bargmann_repr F u s hsu, bargmann_repr F v s hsv]
    simp only [sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun k₁ _ => Finset.sum_congr rfl fun k₂ _ => ?_
    by_cases h12 : k₂ = k₁
    · subst h12
      by_cases hk : k₂ ∈ bargmannWeights F
      · rw [dif_pos hk, dif_pos hk, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          bargmannBasis_inner, if_pos rfl, inner_self_eq_norm_sq_to_K,
          (he_norm k₂).resolve_right ((hS_iff k₂).mp (hSF ▸ hk))]; simp
      · have h0u : bargmannCoord F u k₂ = 0 := by by_contra hnz; exact hk ((bargmann_finite_supp F u).2 k₂ hnz)
        simp [hk, h0u]
    · rw [inner_smul_left, inner_smul_right, M.weightSpace_orth h12 (he_mem k₂) (he_mem k₁), mul_zero, mul_zero]
      split_ifs with h₁ h₂
      · rw [inner_smul_left, inner_smul_right, bargmannBasis_inner, if_neg h12, mul_zero, mul_zero]
      all_goals simp
  let Φ_lin : BargmannCarrier F →ₗ[ℂ] V :=
    { toFun := toV
      map_add' := fun u v => by
        let s := (bargmann_finite_supp F u).1.toFinset ∪ (bargmann_finite_supp F v).1.toFinset
        have hsu : {k | bargmannCoord F u k ≠ 0} ⊆ (s : Set ℤ) := fun k hk =>
          Finset.mem_coe.mpr (Finset.mem_union_left _ ((bargmann_finite_supp F u).1.mem_toFinset.mpr hk))
        have hsv : {k | bargmannCoord F v k ≠ 0} ⊆ (s : Set ℤ) := fun k hk =>
          Finset.mem_coe.mpr (Finset.mem_union_right _ ((bargmann_finite_supp F v).1.mem_toFinset.mpr hk))
        have hsuv : {k | bargmannCoord F (u + v) k ≠ 0} ⊆ (s : Set ℤ) := fun k hk => by
          by_contra h; apply hk; have h1 : bargmannCoord F u k = 0 := by by_contra hc; exact h (hsu hc)
          have h2 : bargmannCoord F v k = 0 := by by_contra hc; exact h (hsv hc)
          change (u.1 : ℤ → ℂ) k + (v.1 : ℤ → ℂ) k = 0; rw [show (u.1 : ℤ → ℂ) k = 0 from h1, show (v.1 : ℤ → ℂ) k = 0 from h2, add_zero]
        rw [htoV_sum (u + v) s hsuv, htoV_sum u s hsu, htoV_sum v s hsv, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by rw [← add_smul]; rfl
      map_smul' := fun c u => by
        let s := (bargmann_finite_supp F u).1.toFinset
        have hsu : {k | bargmannCoord F u k ≠ 0} ⊆ (s : Set ℤ) := fun k hk =>
          Finset.mem_coe.mpr ((bargmann_finite_supp F u).1.mem_toFinset.mpr hk)
        have hscu : {k | bargmannCoord F (c • u) k ≠ 0} ⊆ (s : Set ℤ) := fun k hk => hsu (fun h0 => hk (by
          change c * (u.1 : ℤ → ℂ) k = 0; rw [show (u.1 : ℤ → ℂ) k = 0 from h0, mul_zero]))
        rw [htoV_sum (c • u) s hscu, htoV_sum u s hsu, RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun k _ => by rw [smul_smul]; rfl }
  have hΦ_basis (k : ℤ) (hk : k ∈ bargmannWeights F) : Φ_lin (bargmannBasis F k hk) = e k := by
    change toV (bargmannBasis F k hk) = e k
    rw [htoV_sum (bargmannBasis F k hk) {k} (fun j hj => by
      by_contra hne; apply hj; simp [bargmannCoord, bargmannBasis, bargmannBasisVec, lp.single_apply, Ne.symm (by simpa using hne)])]
    simp [bargmannCoord, bargmannBasis, bargmannBasisVec, lp.single_apply]
  have hΦ_norm (u : BargmannCarrier F) : ‖Φ_lin u‖ = ‖u‖ := by
    have h1 : ⟪Φ_lin u, Φ_lin u⟫_ℂ = ⟪u, u⟫_ℂ := htoV_inner u u
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    have hsq : ‖Φ_lin u‖ ^ 2 = ‖u‖ ^ 2 := by exact_mod_cast h1
    nlinarith [norm_nonneg (Φ_lin u), norm_nonneg u]
  have hΦ_surj : Function.Surjective Φ_lin := fun w => by
    have hw_span : w ∈ Submodule.span ℂ (Set.range e) := by rw [hU_eq_e]; trivial
    refine Submodule.span_induction (p := fun x _ => ∃ u : BargmannCarrier F, Φ_lin u = x) ?_ ⟨0, map_zero _⟩
      (fun _ _ _ _ ⟨u₁, h₁⟩ ⟨u₂, h₂⟩ => ⟨u₁ + u₂, by rw [map_add, h₁, h₂]⟩)
      (fun c _ _ ⟨u, hu⟩ => ⟨c • u, by rw [map_smul, hu]⟩) hw_span
    rintro _ ⟨k, rfl⟩
    by_cases hk : k ∈ bargmannWeights F
    · exact ⟨bargmannBasis F k hk, hΦ_basis k hk⟩
    · exact ⟨0, by rw [map_zero]; exact (not_not.mp fun hne => hk (hSF ▸ (hS_iff k).mpr hne)).symm⟩
  let Φ : BargmannCarrier F ≃ₗᵢ[ℂ] V :=
    { toLinearEquiv := LinearEquiv.ofBijective Φ_lin ⟨fun u₁ u₂ h => sub_eq_zero.mp (norm_eq_zero.mp (by rw [← hΦ_norm, map_sub, h, sub_self, norm_zero])), hΦ_surj⟩
      norm_map' := hΦ_norm }
  have hΦ_H : ∀ u, Φ ((bargmannModel F).H u) = M.H (Φ u) := bargmann_linear_eq F
    (Φ.toLinearMap.comp (bargmannModel F).H) (M.H.comp Φ.toLinearMap) fun k hk => by
      change Φ_lin ((bargmannModel F).H (bargmannBasis F k hk)) = M.H (Φ_lin (bargmannBasis F k hk))
      rw [hΦ_basis k hk, M.mem_weightSpace.mp (he_mem k)]
      change Φ_lin (bargmannShiftOp F 0 (fun j => (((j : ℝ) / 2 : ℝ) : ℂ)) (bargmannBasis F k hk)) = _
      rw [bargmannShiftOp_basis, dif_pos (by simpa using hk), bargmannBasis_congr F (add_zero k) _ hk, map_smul, hΦ_basis k hk]
  have hΦ_Ep : ∀ u, Φ ((bargmannModel F).Ep u) = M.Ep (Φ u) := bargmann_linear_eq F
    (Φ.toLinearMap.comp (bargmannModel F).Ep) (M.Ep.comp Φ.toLinearMap) fun k hk => by
      change Φ_lin (bargmannShiftOp F 2 (fun j => (bargmannAmpPos F j : ℂ)) (bargmannBasis F k hk)) = M.Ep (Φ_lin (bargmannBasis F k hk))
      rw [hΦ_basis k hk, hEp_step k, bargmannShiftOp_basis, hqF]
      by_cases hkp : k + 2 ∈ bargmannWeights F
      · rw [dif_pos hkp, map_smul, hΦ_basis (k + 2) hkp]; rfl
      · rw [dif_neg hkp, map_zero, show e (k + 2) = 0 from not_not.mp fun hne => hkp (hSF ▸ (hS_iff (k + 2)).mpr hne), smul_zero]
  have hΦ_Em : ∀ u, Φ ((bargmannModel F).Em u) = M.Em (Φ u) := bargmann_linear_eq F
    (Φ.toLinearMap.comp (bargmannModel F).Em) (M.Em.comp Φ.toLinearMap) fun k hk => by
      change Φ_lin (bargmannShiftOp F (-2) (fun j => -(bargmannAmpNeg F j : ℂ)) (bargmannBasis F k hk)) = M.Em (Φ_lin (bargmannBasis F k hk))
      rw [hΦ_basis k hk, hEm_step k, bargmannShiftOp_basis, hqF]
      by_cases hkm : k + (-2) ∈ bargmannWeights F
      · rw [dif_pos hkm, map_smul, hΦ_basis (k + -2) hkm]; rfl
      · rw [dif_neg hkm, map_zero, show e (k - 2) = 0 from not_not.mp fun hne => hkm (by simpa [sub_eq_add_neg] using hSF ▸ (hS_iff (k - 2)).mpr hne), smul_zero]
  let equiv : SU11GKUnitaryEquiv M (bargmannModel F) :=
    { toEquiv := Φ.symm
      map_H := fun v => Φ.injective (by rw [Φ.apply_symm_apply, hΦ_H, Φ.apply_symm_apply])
      map_Ep := fun v => Φ.injective (by rw [Φ.apply_symm_apply, hΦ_Ep, Φ.apply_symm_apply])
      map_Em := fun v => Φ.injective (by rw [Φ.apply_symm_apply, hΦ_Em, Φ.apply_symm_apply]) }
  refine ⟨F, ⟨equiv⟩, fun F' ⟨e'⟩ => (bargmannModel_equiv_iff F' F).mp ⟨{
    toEquiv := e'.toEquiv.symm.trans equiv.toEquiv
    map_H := fun v => by
      change equiv.toEquiv (e'.toEquiv.symm ((bargmannModel F').H v)) = (bargmannModel F).H (equiv.toEquiv (e'.toEquiv.symm v))
      rw [← equiv.map_H]; congr 1; exact e'.toEquiv.injective (by rw [e'.toEquiv.apply_symm_apply, e'.map_H, e'.toEquiv.apply_symm_apply])
    map_Ep := fun v => by
      change equiv.toEquiv (e'.toEquiv.symm ((bargmannModel F').Ep v)) = (bargmannModel F).Ep (equiv.toEquiv (e'.toEquiv.symm v))
      rw [← equiv.map_Ep]; congr 1; exact e'.toEquiv.injective (by rw [e'.toEquiv.apply_symm_apply, e'.map_Ep, e'.toEquiv.apply_symm_apply])
    map_Em := fun v => by
      change equiv.toEquiv (e'.toEquiv.symm ((bargmannModel F').Em v)) = (bargmannModel F).Em (equiv.toEquiv (e'.toEquiv.symm v))
      rw [← equiv.map_Em]; congr 1; exact e'.toEquiv.injective (by rw [e'.toEquiv.apply_symm_apply, e'.map_Em, e'.toEquiv.apply_symm_apply]) }⟩⟩

end
end SymmetryPhysics.Spacetime.Wigner
