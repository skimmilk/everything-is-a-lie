/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.Classical.SpKHaarWeylIntegration

/-!
# All-Rank Haar-Measure Weyl Integration and Schur Orthogonality for `CompactPSp k = Sp(k) / {±1}`

Pushes forward `CompactSpKHaarWeylIntegration` along the surjective compact Lie group quotient
`spKToPSp k : CompactSp k →* CompactPSp k` (`CompactSp k ⧸ spKCenter k`, where `spKCenter k = {1, -1}`)
to establish:
1. Exact center identification `spKCenter_eq_center : spKCenter k = Subgroup.center (CompactSp k)`.
2. Bi-invariant pushforward Haar probability measure `pspKHaarMeasure k` and uniqueness.
3. All-rank (`k ≥ 1`) Haar-measure Weyl integration `compact_pspK_haar_weyl_integration`.
4. Exact center parity law `spKClassChar_neg_mul`, descended even-weight characters `pspKClassChar`,
   and all-rank Schur character orthogonality `compact_pspK_haar_schur_orthogonality`.
5. Concrete bridges (`spKClassChar_fund`, `spKClassChar_adj`, `pspKAdjChar`), all-rank and
   `k = 1, 2, 3` sanity checks, and the unified master theorem `compact_spK_haar_weyl_integration_master`.
-/

namespace EverythingIsALie.CompactLie
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.Lie
open scoped Matrix BigOperators ENNReal Topology
open MeasureTheory Set
noncomputable section

/-! ### 1. Center `{±1}`, Quotient `CompactPSp k`, and Pushforward Haar Measure -/

private lemma spK_neg_one_mul {k : ℕ} (U : CompactSp k) : (-1 : CompactSp k) * U = -U :=
  Subtype.ext <| Subtype.ext <| by change (-(1 : Matrix (SpIdx k) (SpIdx k) ℂ)) * U.1.1 = -U.1.1; simp

private lemma spK_mul_neg_one {k : ℕ} (U : CompactSp k) : U * (-1 : CompactSp k) = -U :=
  Subtype.ext <| Subtype.ext <| by change U.1.1 * (-(1 : Matrix (SpIdx k) (SpIdx k) ℂ)) = -U.1.1; simp

private lemma spK_neg_one_sq (k : ℕ) : (-1 : CompactSp k) * (-1 : CompactSp k) = 1 :=
  Subtype.ext <| Subtype.ext <| by change (-(1 : Matrix (SpIdx k) (SpIdx k) ℂ)) * (-(1 : Matrix (SpIdx k) (SpIdx k) ℂ)) = 1; simp

private lemma spK_neg_one_inv (k : ℕ) : (-1 : CompactSp k)⁻¹ = -1 := by
  rw [inv_eq_iff_mul_eq_one, spK_neg_one_sq]

private lemma spK_conj_neg {k : ℕ} (V U : CompactSp k) : V * (-U) * V⁻¹ = -(V * U * V⁻¹) :=
  Subtype.ext <| Subtype.ext <| by change V.1.1 * (-U.1.1) * V⁻¹.1.1 = -(V.1.1 * U.1.1 * V⁻¹.1.1); simp

/-- The central subgroup `spKCenter k = {1, -1}` of `CompactSp k`. -/
def spKCenter (k : ℕ) : Subgroup (CompactSp k) where
  carrier := {U : CompactSp k | U = 1 ∨ U = -1}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact Or.inl (one_mul 1)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inl (spK_neg_one_sq k)
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (spK_neg_one_inv k)

instance spKCenter_normal (k : ℕ) : (spKCenter k).Normal := ⟨fun n hn g => by
  rcases hn with rfl | rfl
  · exact Or.inl (by group)
  · exact Or.inr (by rw [spK_conj_neg, mul_one, mul_inv_cancel])⟩

lemma spKCenter_isClosed (k : ℕ) : IsClosed (spKCenter k : Set (CompactSp k)) := by
  have h : (spKCenter k : Set (CompactSp k)) = {1} ∪ {-1} := by ext U; rfl
  rw [h]; exact isClosed_singleton.union isClosed_singleton

/-- Exact center identification `spKCenter k = Subgroup.center (CompactSp k)` for all `k ≥ 1`. -/
theorem spKCenter_eq_center {k : ℕ} (hk : 1 ≤ k) : spKCenter k = Subgroup.center (CompactSp k) := by
  ext U; constructor
  · rintro (rfl | rfl)
    · rw [Subgroup.mem_center_iff]; intro g; simp
    · rw [Subgroup.mem_center_iff]; intro g; rw [spK_mul_neg_one, spK_neg_one_mul]
  · intro hU; rw [Subgroup.mem_center_iff] at hU
    have hI_ne_one : Complex.I ≠ 1 := fun h => by have := congrArg Complex.im h; simp at this
    have hmI_ne_one : -Complex.I ≠ 1 := fun h => by have := congrArg Complex.im h; simp at this
    have hdiag_torus (i : Fin k) :
        spTorusDiag k (Pi.single i (Real.pi / 2)) (Sum.inl i) = Complex.I ∧
        spTorusDiag k (Pi.single i (Real.pi / 2)) (Sum.inr i) = -Complex.I ∧
        (∀ j : Fin k, j ≠ i → spTorusDiag k (Pi.single i (Real.pi / 2)) (Sum.inl j) = 1 ∧
          spTorusDiag k (Pi.single i (Real.pi / 2)) (Sum.inr j) = 1) := by
      let θ : Fin k → ℝ := Pi.single i (Real.pi / 2)
      refine ⟨by
          change eSp 1 (θ i) = Complex.I
          simp [θ, eSp, Complex.exp_pi_div_two_mul_I],
        by
          change eSp (-1) (θ i) = -Complex.I
          have hθi : θ i = Real.pi / 2 := by simp [θ]
          rw [hθi]; unfold eSp
          rw [show ((-1 : ℤ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) * Complex.I = -((Real.pi / 2 : ℂ) * Complex.I) by push_cast; ring,
            Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I],
        fun j hj => ⟨by change eSp 1 (θ j) = 1; simp [θ, eSp, Pi.single_eq_of_ne hj],
          by change eSp (-1) (θ j) = 1; simp [θ, eSp, Pi.single_eq_of_ne hj]⟩⟩
    have hoff (a b : SpIdx k) (hab : a ≠ b) : U.1.1 a b = 0 := by
      let idx : Fin k := Sum.elim id id a
      have hcomm := congrFun (congrFun (congrArg (fun X : CompactSp k => X.1.1) (hU (spTorus k (Pi.single idx (Real.pi / 2))))) a) b
      change (Matrix.diagonal (spTorusDiag k (Pi.single idx (Real.pi / 2))) * U.1.1) a b =
        (U.1.1 * Matrix.diagonal (spTorusDiag k (Pi.single idx (Real.pi / 2)))) a b at hcomm
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at hcomm
      have hd_ne : spTorusDiag k (Pi.single idx (Real.pi / 2)) a ≠ spTorusDiag k (Pi.single idx (Real.pi / 2)) b := by
        obtain ⟨hI, hmI, hrest⟩ := hdiag_torus idx
        rcases a with i | i <;> rcases b with j | j <;> simp only [idx, Sum.elim_inl, Sum.elim_inr, id_eq] at hI hmI hrest ⊢
        · rw [hI, (hrest j fun h => hab (congrArg Sum.inl h.symm)).1]; exact hI_ne_one
        · by_cases hij : j = i
          · subst hij; rw [hI, hmI]; intro h; exact Complex.I_ne_zero (by linear_combination h / 2)
          · rw [hI, (hrest j hij).2]; exact hI_ne_one
        · by_cases hij : j = i
          · subst hij; rw [hmI, hI]; intro h; exact Complex.I_ne_zero (by linear_combination -h / 2)
          · rw [hmI, (hrest j hij).1]; exact hmI_ne_one
        · rw [hmI, (hrest j fun h => hab (congrArg Sum.inr h.symm)).2]; exact hmI_ne_one
      exact (mul_eq_zero.mp (by linear_combination hcomm : (spTorusDiag k (Pi.single idx (Real.pi / 2)) a - spTorusDiag k (Pi.single idx (Real.pi / 2)) b) * U.1.1 a b = 0)).resolve_left (sub_ne_zero.mpr hd_ne)
    have hflip (i : Fin k) : U.1.1 (Sum.inl i) (Sum.inl i) = U.1.1 (Sum.inr i) (Sum.inr i) := by
      have hc := congrFun (congrFun (congrArg (fun X : CompactSp k => X.1.1) (hU (spKWeylFlip k i))) (Sum.inl i)) (Sum.inr i)
      change ((spKWeylFlip k i).1.1 * U.1.1) (Sum.inl i) (Sum.inr i) = (U.1.1 * (spKWeylFlip k i).1.1) (Sum.inl i) (Sum.inr i) at hc
      rw [Matrix.mul_apply, Matrix.mul_apply,
        Finset.sum_eq_single (Sum.inr i) (fun x _ hx => by rw [hoff x (Sum.inr i) hx, mul_zero]) (fun h => absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single (Sum.inl i) (fun x _ hx => by rw [hoff (Sum.inl i) x hx.symm, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)] at hc
      have hval : (spKWeylFlip k i).1.1 (Sum.inl i) (Sum.inr i) = -1 := by simp [spKWeylFlip, spKWeylFlips]
      rw [hval] at hc; linear_combination hc
    let i0 : Fin k := ⟨0, hk⟩
    have hperm (i : Fin k) : U.1.1 (Sum.inl i) (Sum.inl i) = U.1.1 (Sum.inl i0) (Sum.inl i0) := by
      have hc := congrFun (congrFun (congrArg (fun X : CompactSp k => X.1.1) (hU (spKWeylPerm k (Equiv.swap i0 i)))) (Sum.inl i0)) (Sum.inl i)
      change ((spKWeylPerm k (Equiv.swap i0 i)).1.1 * U.1.1) (Sum.inl i0) (Sum.inl i) =
        (U.1.1 * (spKWeylPerm k (Equiv.swap i0 i)).1.1) (Sum.inl i0) (Sum.inl i) at hc
      rw [Matrix.mul_apply, Matrix.mul_apply,
        Finset.sum_eq_single (Sum.inl i) (fun x _ hx => by rw [hoff x (Sum.inl i) hx, mul_zero]) (fun h => absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single (Sum.inl i0) (fun x _ hx => by rw [hoff (Sum.inl i0) x hx.symm, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)] at hc
      have hval : (spKWeylPerm k (Equiv.swap i0 i)).1.1 (Sum.inl i0) (Sum.inl i) = 1 := by
        simp [spKWeylPerm, Matrix.one_apply]
      rw [hval, one_mul, mul_one] at hc; exact hc
    let c : ℂ := U.1.1 (Sum.inl i0) (Sum.inl i0)
    have hscalar : U.1.1 = c • (1 : Matrix (SpIdx k) (SpIdx k) ℂ) := by
      ext a b; by_cases hab : a = b
      · subst hab; rcases a with i | i
        · simp [c, hperm i]
        · simp [c, ← hflip i, hperm i]
      · simp [hoff a b hab, hab]
    have hsq : c * c = 1 := by
      have hs := congrFun (congrFun U.2 (Sum.inr i0)) (Sum.inl i0)
      rw [hscalar, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul] at hs
      simpa [Matrix.J, Matrix.one_apply] using hs
    rcases mul_self_eq_one_iff.mp hsq with hc1 | hcm1
    · exact Or.inl (Subtype.ext <| Subtype.ext <| by rw [hscalar, hc1, one_smul]; rfl)
    · exact Or.inr (Subtype.ext <| Subtype.ext <| by rw [hscalar, hcm1, neg_one_smul]; rfl)

/-- All-rank compact projective symplectic group `PSp(k) = Sp(k) / {±1}`. -/
abbrev CompactPSp (k : ℕ) := CompactSp k ⧸ spKCenter k

instance instT2SpaceCompactPSp (k : ℕ) : T2Space (CompactPSp k) := by
  have : T3Space (CompactPSp k) := @QuotientGroup.instT3Space (CompactSp k) _ _ _ (spKCenter k) _ (spKCenter_isClosed k)
  infer_instance
instance instMeasurableSpaceCompactPSp (k : ℕ) : MeasurableSpace (CompactPSp k) := borel (CompactPSp k)
instance instBorelSpaceCompactPSp (k : ℕ) : BorelSpace (CompactPSp k) := ⟨rfl⟩

/-- Surjective quotient Lie group homomorphism `Sp(k) → PSp(k)` and its pushforward Haar measure. -/
def spKToPSp (k : ℕ) : CompactSp k →* CompactPSp k := QuotientGroup.mk' (spKCenter k)
lemma continuous_spKToPSp (k : ℕ) : Continuous (spKToPSp k) := QuotientGroup.continuous_mk
lemma spKToPSp_surjective (k : ℕ) : Function.Surjective (spKToPSp k) := QuotientGroup.mk'_surjective _

/-- Normalized bi-invariant Haar probability measure on `CompactPSp k`. -/
def pspKHaarMeasure (k : ℕ) : Measure (CompactPSp k) := Measure.map (spKToPSp k) (spKHaarMeasure k)

private lemma pspKHaarMeasure_props (k : ℕ) :
    IsProbabilityMeasure (pspKHaarMeasure k) ∧ Measure.IsMulLeftInvariant (pspKHaarMeasure k) ∧
    Measure.IsMulRightInvariant (pspKHaarMeasure k) ∧ Measure.IsHaarMeasure (pspKHaarMeasure k) := by
  have hφ := continuous_spKToPSp k; have hsurj := spKToPSp_surjective k
  have hprob : IsProbabilityMeasure (pspKHaarMeasure k) :=
    ⟨by rw [pspKHaarMeasure, Measure.map_apply hφ.measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hL : Measure.IsMulLeftInvariant (pspKHaarMeasure k) := ⟨fun q => by
    obtain ⟨g, rfl⟩ := hsurj q
    rw [pspKHaarMeasure, Measure.map_map (continuous_const_mul (spKToPSp k g)).measurable hφ.measurable,
      show (fun x => spKToPSp k g * x) ∘ (spKToPSp k : CompactSp k → CompactPSp k) = (spKToPSp k : CompactSp k → CompactPSp k) ∘ (fun x => g * x) from
        funext fun x => (map_mul (spKToPSp k) g x).symm,
      ← Measure.map_map hφ.measurable (continuous_const_mul g).measurable, Measure.IsMulLeftInvariant.map_mul_left_eq_self]⟩
  have hR : Measure.IsMulRightInvariant (pspKHaarMeasure k) := ⟨fun q => by
    obtain ⟨g, rfl⟩ := hsurj q
    rw [pspKHaarMeasure, Measure.map_map (continuous_mul_const (spKToPSp k g)).measurable hφ.measurable,
      show (fun x => x * spKToPSp k g) ∘ (spKToPSp k : CompactSp k → CompactPSp k) = (spKToPSp k : CompactSp k → CompactPSp k) ∘ (fun x => x * g) from
        funext fun x => (map_mul (spKToPSp k) x g).symm,
      ← Measure.map_map hφ.measurable (continuous_mul_const g).measurable, Measure.IsMulRightInvariant.map_mul_right_eq_self]⟩
  exact ⟨hprob, hL, hR, Measure.isHaarMeasure_of_isCompact_nonempty_interior (pspKHaarMeasure k) univ isCompact_univ
    (by simp [univ_nonempty]) (by simp [measure_univ]) (by simp [measure_univ])⟩

instance pspKHaarMeasure_isProbability (k : ℕ) : IsProbabilityMeasure (pspKHaarMeasure k) := (pspKHaarMeasure_props k).1
instance pspKHaarMeasure_isMulLeftInvariant (k : ℕ) : Measure.IsMulLeftInvariant (pspKHaarMeasure k) := (pspKHaarMeasure_props k).2.1
instance pspKHaarMeasure_isMulRightInvariant (k : ℕ) : Measure.IsMulRightInvariant (pspKHaarMeasure k) := (pspKHaarMeasure_props k).2.2.1
instance pspKHaarMeasure_isHaarMeasure (k : ℕ) : Measure.IsHaarMeasure (pspKHaarMeasure k) := (pspKHaarMeasure_props k).2.2.2

/-- Uniqueness of the normalized Haar probability measure on `CompactPSp k`. -/
theorem pspKHaarMeasure_unique (k : ℕ) (μ : Measure (CompactPSp k)) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] :
    μ = pspKHaarMeasure k := Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ (pspKHaarMeasure k)

/-! ### 2. `CompactPSp k` Weyl Integration, Center Parity, and Schur Orthogonality -/

/-- **All-Rank (`k ≥ 1`) Mathlib Haar-Measure Weyl Integration Formula for `CompactPSp k = Sp(k) / {±1}`.** -/
theorem compact_pspK_haar_weyl_integration {k : ℕ} (hk : 1 ≤ k)
    (f : CompactPSp k → ℂ) (hcont : Continuous f)
    (hclass : ∀ g q : CompactPSp k, f (g * q * g⁻¹) = f q) :
    ∫ q : CompactPSp k, f q ∂(pspKHaarMeasure k) = spKWeylHaar k (fun θ => f (spKToPSp k (spTorus k θ))) := by
  rw [pspKHaarMeasure, integral_map (continuous_spKToPSp k).measurable.aemeasurable hcont.aestronglyMeasurable]
  exact compact_spK_haar_weyl_integration hk (fun U => f (spKToPSp k U)) (hcont.comp (continuous_spKToPSp k))
    (fun V U => by simp only [map_mul, map_inv, hclass])

/-- Exact `ℤ₂` center sign law for all-rank `Sp(k)` class characters:
`spKClassChar k lam (-U) = (-1)^(∑ i, lam i) * spKClassChar k lam U`. -/
theorem spKClassChar_neg_mul (k : ℕ) (lam : Fin k → ℕ) (U : CompactSp k) :
    spKClassChar k lam (-U) = (-1 : ℂ) ^ (∑ i : Fin k, lam i) * spKClassChar k lam U := by
  have htorus_neg (θ : Fin k → ℝ) : -(spTorus k θ) = spTorus k (fun i => θ i + Real.pi) :=
    Subtype.ext <| Subtype.ext <| by
      change -(Matrix.diagonal (spTorusDiag k θ)) = Matrix.diagonal (spTorusDiag k (fun i => θ i + Real.pi))
      ext a b; by_cases hab : a = b
      · subst hab; simp only [Matrix.neg_apply, Matrix.diagonal_apply_eq]
        rcases a with i | i
        · change -eSp 1 (θ i) = eSp 1 (θ i + Real.pi)
          unfold eSp; rw [show ((1 : ℤ) : ℂ) * ((θ i + Real.pi : ℝ) : ℂ) * Complex.I =
            ((1 : ℤ) : ℂ) * (θ i : ℂ) * Complex.I + (Real.pi : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_add, Complex.exp_pi_mul_I]; ring
        · change -eSp (-1) (θ i) = eSp (-1) (θ i + Real.pi)
          unfold eSp; rw [show ((-1 : ℤ) : ℂ) * ((θ i + Real.pi : ℝ) : ℂ) * Complex.I =
            ((-1 : ℤ) : ℂ) * (θ i : ℂ) * Complex.I - (Real.pi : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_sub, Complex.exp_pi_mul_I]; ring
      · simp [Matrix.diagonal_apply_ne _ hab]
  have htorus (θ : Fin k → ℝ) :
      spKClassChar k lam (-(spTorus k θ)) = (-1 : ℂ) ^ (∑ i : Fin k, lam i) * spKClassChar k lam (spTorus k θ) := by
    rw [htorus_neg]
    have hshift : Continuous (fun φ : Fin k → ℝ => (fun i => φ i + Real.pi)) :=
      continuous_pi fun i => (continuous_apply i).add continuous_const
    have hG : Continuous (fun φ : Fin k → ℝ =>
        spKClassChar k lam (spTorus k (fun i => φ i + Real.pi)) -
          (-1 : ℂ) ^ (∑ i : Fin k, lam i) * spKClassChar k lam (spTorus k φ)) :=
      ((continuous_spKClassChar k lam).comp ((continuous_spKTorus k).comp hshift)).sub
        (continuous_const.mul ((continuous_spKClassChar k lam).comp (continuous_spKTorus k)))
    refine sub_eq_zero.mp (spK_eq_zero_of_weylDenom_mul_eq_zero k hG (fun φ => ?_) θ)
    have hpi := spChar_shift_pi_of_weylAlt k (fun i => lam i + (k - i.1)) (fun i => by omega)
      (fun ψ => spKClassChar k lam (spTorus k ψ)) (spKWeylDenom_mul_spKClassChar k lam) φ
    have hsub_eq : (∑ i : Fin k, (lam i + (k - i.1) - (k - i.1))) = ∑ i : Fin k, lam i :=
      Finset.sum_congr rfl fun i _ => Nat.add_sub_cancel _ _
    rw [hsub_eq] at hpi
    rw [mul_sub, hpi, ← mul_assoc, mul_comm (spWeylDenom k φ), mul_assoc, spKWeylDenom_mul_spKClassChar k lam φ, sub_self]
  obtain ⟨V, θ, hV⟩ := spK_exists_conj_torus k U
  rw [← spKClassChar_conj k lam V (-U), ← spKClassChar_conj k lam V U, spK_conj_neg, hV]
  exact htorus θ

/-- Descended continuous class character on `CompactPSp k` for every weight `lam` with `Even (∑ i, lam i)`. -/
def pspKClassChar (k : ℕ) (lam : Fin k → ℕ) (heven : Even (∑ i : Fin k, lam i)) (q : CompactPSp k) : ℂ :=
  Quotient.liftOn' q (spKClassChar k lam) fun U V hrel => by
    have hmem : U⁻¹ * V ∈ spKCenter k := (QuotientGroup.leftRel_apply).mp hrel
    rcases hmem with h1 | hneg
    · have hUV : V = U := by rw [← mul_one U, ← h1, mul_inv_cancel_left]
      rw [hUV]
    · have hUV : V = -U := by rw [← spK_mul_neg_one U, ← hneg, mul_inv_cancel_left]
      rw [hUV, spKClassChar_neg_mul, Even.neg_one_pow heven, one_mul]

lemma pspKClassChar_mk (k : ℕ) (lam : Fin k → ℕ) (heven : Even (∑ i : Fin k, lam i)) (U : CompactSp k) :
    pspKClassChar k lam heven (spKToPSp k U) = spKClassChar k lam U := rfl

lemma continuous_pspKClassChar (k : ℕ) (lam : Fin k → ℕ) (heven : Even (∑ i : Fin k, lam i)) :
    Continuous (pspKClassChar k lam heven) :=
  ((continuous_spKToPSp k).isClosedMap.isQuotientMap (continuous_spKToPSp k) (spKToPSp_surjective k)).continuous_iff.mpr
    (continuous_spKClassChar k lam)

theorem pspKClassChar_conj (k : ℕ) (lam : Fin k → ℕ) (heven : Even (∑ i : Fin k, lam i)) (g q : CompactPSp k) :
    pspKClassChar k lam heven (g * q * g⁻¹) = pspKClassChar k lam heven q := by
  obtain ⟨V, rfl⟩ := spKToPSp_surjective k g; obtain ⟨U, rfl⟩ := spKToPSp_surjective k q
  rw [← map_inv, ← map_mul, ← map_mul, pspKClassChar_mk, pspKClassChar_mk, spKClassChar_conj]

/-- **All-Rank (`k ≥ 1`) Haar-Measure Schur Character Orthogonality on `CompactPSp k`:**
every pair of dominant even-weight characters is orthonormal under `pspKHaarMeasure k`. -/
theorem compact_pspK_haar_schur_orthogonality {k : ℕ} (hk : 1 ≤ k)
    (lam₁ lam₂ : Fin k → ℕ) (hlam₁ : Antitone lam₁) (hlam₂ : Antitone lam₂)
    (heven₁ : Even (∑ i : Fin k, lam₁ i)) (heven₂ : Even (∑ i : Fin k, lam₂ i)) :
    ∫ q : CompactPSp k, pspKClassChar k lam₁ heven₁ q * star (pspKClassChar k lam₂ heven₂ q) ∂(pspKHaarMeasure k) =
      if lam₁ = lam₂ then (1 : ℂ) else 0 := by
  rw [pspKHaarMeasure, integral_map (f := fun q => pspKClassChar k lam₁ heven₁ q * star (pspKClassChar k lam₂ heven₂ q))
    (continuous_spKToPSp k).measurable.aemeasurable
    ((continuous_pspKClassChar k lam₁ heven₁).mul (continuous_star.comp (continuous_pspKClassChar k lam₂ heven₂))).aestronglyMeasurable]
  exact compact_spK_haar_schur_orthogonality hk lam₁ lam₂ hlam₁ hlam₂

/-! ### 3. Concrete Bridges, All-Rank & `k = 1, 2, 3` Sanity Checks, and Master Theorem -/

/-- Dominant fundamental weight `ω₁ = (1, 0, …, 0)` and adjoint weight `2ω₁ = (2, 0, …, 0)` of `Sp(k)`. -/
def spKFundLam (k : ℕ) : Fin k → ℕ := fun i => if i.1 = 0 then 1 else 0
def spKAdjLam (k : ℕ) : Fin k → ℕ := fun i => if i.1 = 0 then 2 else 0

lemma spKFundLam_antitone (k : ℕ) : Antitone (spKFundLam k) := fun i j hij => by
  unfold spKFundLam; split_ifs <;> omega
lemma spKAdjLam_antitone (k : ℕ) : Antitone (spKAdjLam k) := fun i j hij => by
  unfold spKAdjLam; split_ifs <;> omega
lemma spKFundLam_ne_zero {k : ℕ} (hk : 1 ≤ k) : spKFundLam k ≠ 0 := fun h => by
  have := congrFun h ⟨0, hk⟩; simp [spKFundLam] at this
lemma spKAdjLam_ne_zero {k : ℕ} (hk : 1 ≤ k) : spKAdjLam k ≠ 0 := fun h => by
  have := congrFun h ⟨0, hk⟩; simp [spKAdjLam] at this
lemma spKAdjLam_even {k : ℕ} (hk : 1 ≤ k) : Even (∑ i : Fin k, spKAdjLam k i) := by
  rw [Finset.sum_eq_single (⟨0, hk⟩ : Fin k) (fun i _ hi => by simp [spKAdjLam, show i.1 ≠ 0 from fun h => hi (Fin.ext h)])
    (fun h => absurd (Finset.mem_univ _) h)]
  exact ⟨1, by simp [spKAdjLam]⟩

private lemma continuous_compactSpK_mat (k : ℕ) : Continuous (fun U : CompactSp k => U.1.1) :=
  (continuous_subtype_val : Continuous fun U : Matrix.unitaryGroup (Fin k ⊕ Fin k) ℂ => U.1).comp
    (continuous_subtype_val : Continuous fun U : CompactSp k => U.1)

private lemma continuous_compactSpK_entry (k : ℕ) (a b : SpIdx k) : Continuous (fun U : CompactSp k => U.1.1 a b) :=
  (continuous_apply b).comp ((continuous_apply a).comp (continuous_compactSpK_mat k))

private lemma continuous_compactSpK_trace (k : ℕ) : Continuous (fun U : CompactSp k => U.1.1.trace) :=
  continuous_finsetSum _ fun a _ => continuous_compactSpK_entry k a a

private lemma continuous_compactSpK_sq_trace (k : ℕ) : Continuous (fun U : CompactSp k => (U.1.1 * U.1.1).trace) := by
  have heq : (fun U : CompactSp k => (U.1.1 * U.1.1).trace) = fun U => ∑ a : SpIdx k, ∑ b : SpIdx k, U.1.1 a b * U.1.1 b a :=
    funext fun U => by simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [heq]; exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    (continuous_compactSpK_entry k a b).mul (continuous_compactSpK_entry k b a)

/-- Exact identification `spKClassChar k (spKFundLam k) U = U.1.1.trace` for every `k ≥ 1`. -/
theorem spKClassChar_fund {k : ℕ} (hk : 1 ≤ k) (U : CompactSp k) :
    spKClassChar k (spKFundLam k) U = U.1.1.trace := by
  have htorus (θ : Fin k → ℝ) : spKClassChar k (spKFundLam k) (spTorus k θ) = (spTorus k θ).1.1.trace := by
    have hG : Continuous (fun φ : Fin k → ℝ => spKClassChar k (spKFundLam k) (spTorus k φ) - (spTorus k φ).1.1.trace) :=
      ((continuous_spKClassChar k _).comp (continuous_spKTorus k)).sub ((continuous_compactSpK_trace k).comp (continuous_spKTorus k))
    refine sub_eq_zero.mp (spK_eq_zero_of_weylDenom_mul_eq_zero k hG (fun φ => ?_) θ)
    have hbr := (sp_concrete_weylAlt_bridges k hk φ).2.1
    rw [groupChar, char_spFundGroupRep] at hbr
    rw [mul_sub, spKWeylDenom_mul_spKClassChar, hbr, show (fun i : Fin k => spKFundLam k i + (k - i.1)) = spFundWeight k from
      funext fun i => by unfold spKFundLam spFundWeight; split_ifs <;> omega, sub_self]
  obtain ⟨V, θ, hV⟩ := spK_exists_conj_torus k U
  have htr : (V * U * V⁻¹).1.1.trace = U.1.1.trace := by
    change (V.1.1 * U.1.1 * V⁻¹.1.1).trace = U.1.1.trace
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, show V⁻¹.1.1 * V.1.1 = 1 from V.1.2.1, Matrix.one_mul]
  rw [← spKClassChar_conj k _ V U, ← htr, hV]; exact htorus θ

/-- Exact identification `spKClassChar k (spKAdjLam k) U = groupChar (spAdjGroupRep k) U` for every `k ≥ 1`. -/
theorem spKClassChar_adj {k : ℕ} (hk : 1 ≤ k) (U : CompactSp k) :
    spKClassChar k (spKAdjLam k) U = groupChar (spAdjGroupRep k) U := by
  have hcont_adj : Continuous (fun W : CompactSp k => groupChar (spAdjGroupRep k) W) := by
    have heq : (fun W : CompactSp k => groupChar (spAdjGroupRep k) W) = fun W => ((W.1.1.trace) ^ 2 + (W.1.1 * W.1.1).trace) / 2 :=
      funext fun W => char_spAdjGroupRep k W
    rw [heq]; exact (((continuous_compactSpK_trace k).pow 2).add (continuous_compactSpK_sq_trace k)).div_const 2
  have htorus (θ : Fin k → ℝ) : spKClassChar k (spKAdjLam k) (spTorus k θ) = groupChar (spAdjGroupRep k) (spTorus k θ) := by
    have hG : Continuous (fun φ : Fin k → ℝ => spKClassChar k (spKAdjLam k) (spTorus k φ) - groupChar (spAdjGroupRep k) (spTorus k φ)) :=
      ((continuous_spKClassChar k _).comp (continuous_spKTorus k)).sub (hcont_adj.comp (continuous_spKTorus k))
    refine sub_eq_zero.mp (spK_eq_zero_of_weylDenom_mul_eq_zero k hG (fun φ => ?_) θ)
    rw [mul_sub, spKWeylDenom_mul_spKClassChar, (sp_concrete_weylAlt_bridges k hk φ).2.2,
      show (fun i : Fin k => spKAdjLam k i + (k - i.1)) = spAdjWeight k from
        funext fun i => by unfold spKAdjLam spAdjWeight; split_ifs <;> omega, sub_self]
  obtain ⟨V, θ, hV⟩ := spK_exists_conj_torus k U
  rw [← spKClassChar_conj k _ V U, ← groupChar_conj (spAdjGroupRep k) V U, hV]; exact htorus θ

/-- Descended adjoint character on `CompactPSp k` (`k ≥ 1`). -/
def pspKAdjChar (k : ℕ) (hk : 1 ≤ k) : CompactPSp k → ℂ := pspKClassChar k (spKAdjLam k) (spKAdjLam_even hk)

/-- All-rank (`k ≥ 1`) concrete Haar sanity bundle for both `CompactSp k` and `CompactPSp k`:
`∫ 1 = 1`, `∫ Tr(U) = 0`, `∫ |Tr(U)|² = 1`, `∫ χ_adj = 0`, `∫ |χ_adj|² = 1`. -/
theorem compact_spK_pspK_haar_sanity {k : ℕ} (hk : 1 ≤ k) :
    (∫ _ : CompactSp k, (1 : ℂ) ∂(spKHaarMeasure k) = 1) ∧
    (∫ U : CompactSp k, U.1.1.trace ∂(spKHaarMeasure k) = 0) ∧
    (∫ U : CompactSp k, ((‖U.1.1.trace‖ ^ 2 : ℝ) : ℂ) ∂(spKHaarMeasure k) = 1) ∧
    (∫ U : CompactSp k, groupChar (spAdjGroupRep k) U ∂(spKHaarMeasure k) = 0) ∧
    (∫ U : CompactSp k, ((‖groupChar (spAdjGroupRep k) U‖ ^ 2 : ℝ) : ℂ) ∂(spKHaarMeasure k) = 1) ∧
    (∫ _ : CompactPSp k, (1 : ℂ) ∂(pspKHaarMeasure k) = 1) ∧
    (∫ q : CompactPSp k, pspKAdjChar k hk q ∂(pspKHaarMeasure k) = 0) ∧
    (∫ q : CompactPSp k, ((‖pspKAdjChar k hk q‖ ^ 2 : ℝ) : ℂ) ∂(pspKHaarMeasure k) = 1) := by
  have hns (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hpsp_adj_0 : ∫ q : CompactPSp k, pspKAdjChar k hk q ∂(pspKHaarMeasure k) = 0 := by
    rw [pspKAdjChar, pspKHaarMeasure, integral_map (continuous_spKToPSp k).measurable.aemeasurable
      (continuous_pspKClassChar k _ _).aestronglyMeasurable]
    simp_rw [pspKClassChar_mk]
    simpa [spKAdjLam_ne_zero hk] using spK_haar_integral_classChar hk (spKAdjLam k) (spKAdjLam_antitone k)
  refine ⟨by rw [integral_const, probReal_univ, one_smul],
    by simp_rw [← spKClassChar_fund hk]; rw [spK_haar_integral_classChar hk _ (spKFundLam_antitone k), if_neg (spKFundLam_ne_zero hk)],
    by simp_rw [hns, ← spKClassChar_fund hk]; simpa using compact_spK_haar_schur_orthogonality hk _ _ (spKFundLam_antitone k) (spKFundLam_antitone k),
    by simp_rw [← spKClassChar_adj hk]; rw [spK_haar_integral_classChar hk _ (spKAdjLam_antitone k), if_neg (spKAdjLam_ne_zero hk)],
    by simp_rw [hns, ← spKClassChar_adj hk]; simpa using compact_spK_haar_schur_orthogonality hk _ _ (spKAdjLam_antitone k) (spKAdjLam_antitone k),
    by rw [integral_const, probReal_univ, one_smul],
    hpsp_adj_0,
    by simp_rw [hns, pspKAdjChar]; simpa using compact_pspK_haar_schur_orthogonality hk _ _ (spKAdjLam_antitone k) (spKAdjLam_antitone k) (spKAdjLam_even hk) (spKAdjLam_even hk)⟩

/-- Concrete `k = 1, 2, 3` sanity checks (`Sp(1)=SU(2)`, `Sp(2)=Spin(5)`, `Sp(3)` and
`PSp(1)=SO(3)`, `PSp(2)=SO(5)`, `PSp(3)`). -/
theorem compact_spK_pspK_haar_sanity_1_2_3 :
    ((∫ _ : CompactSp 1, (1 : ℂ) ∂(spKHaarMeasure 1) = 1) ∧
     (∫ U : CompactSp 1, U.1.1.trace ∂(spKHaarMeasure 1) = 0) ∧
     (∫ U : CompactSp 1, ((‖U.1.1.trace‖ ^ 2 : ℝ) : ℂ) ∂(spKHaarMeasure 1) = 1) ∧
     (∫ U : CompactSp 1, groupChar (spAdjGroupRep 1) U ∂(spKHaarMeasure 1) = 0) ∧
     (∫ U : CompactSp 1, ((‖groupChar (spAdjGroupRep 1) U‖ ^ 2 : ℝ) : ℂ) ∂(spKHaarMeasure 1) = 1) ∧
     (∫ _ : CompactPSp 1, (1 : ℂ) ∂(pspKHaarMeasure 1) = 1) ∧
     (∫ q : CompactPSp 1, pspKAdjChar 1 (by omega) q ∂(pspKHaarMeasure 1) = 0) ∧
     (∫ q : CompactPSp 1, ((‖pspKAdjChar 1 (by omega) q‖ ^ 2 : ℝ) : ℂ) ∂(pspKHaarMeasure 1) = 1)) ∧
    ((∫ _ : CompactSp 2, (1 : ℂ) ∂(spKHaarMeasure 2) = 1) ∧
     (∫ U : CompactSp 2, U.1.1.trace ∂(spKHaarMeasure 2) = 0) ∧
     (∫ U : CompactSp 2, ((‖U.1.1.trace‖ ^ 2 : ℝ) : ℂ) ∂(spKHaarMeasure 2) = 1) ∧
     (∫ U : CompactSp 2, groupChar (spAdjGroupRep 2) U ∂(spKHaarMeasure 2) = 0) ∧
     (∫ U : CompactSp 2, ((‖groupChar (spAdjGroupRep 2) U‖ ^ 2 : ℝ) : ℂ) ∂(spKHaarMeasure 2) = 1) ∧
     (∫ _ : CompactPSp 2, (1 : ℂ) ∂(pspKHaarMeasure 2) = 1) ∧
     (∫ q : CompactPSp 2, pspKAdjChar 2 (by omega) q ∂(pspKHaarMeasure 2) = 0) ∧
     (∫ q : CompactPSp 2, ((‖pspKAdjChar 2 (by omega) q‖ ^ 2 : ℝ) : ℂ) ∂(pspKHaarMeasure 2) = 1)) ∧
    ((∫ _ : CompactSp 3, (1 : ℂ) ∂(spKHaarMeasure 3) = 1) ∧
     (∫ U : CompactSp 3, U.1.1.trace ∂(spKHaarMeasure 3) = 0) ∧
     (∫ U : CompactSp 3, ((‖U.1.1.trace‖ ^ 2 : ℝ) : ℂ) ∂(spKHaarMeasure 3) = 1) ∧
     (∫ U : CompactSp 3, groupChar (spAdjGroupRep 3) U ∂(spKHaarMeasure 3) = 0) ∧
     (∫ U : CompactSp 3, ((‖groupChar (spAdjGroupRep 3) U‖ ^ 2 : ℝ) : ℂ) ∂(spKHaarMeasure 3) = 1) ∧
     (∫ _ : CompactPSp 3, (1 : ℂ) ∂(pspKHaarMeasure 3) = 1) ∧
     (∫ q : CompactPSp 3, pspKAdjChar 3 (by omega) q ∂(pspKHaarMeasure 3) = 0) ∧
     (∫ q : CompactPSp 3, ((‖pspKAdjChar 3 (by omega) q‖ ^ 2 : ℝ) : ℂ) ∂(pspKHaarMeasure 3) = 1)) :=
  ⟨compact_spK_pspK_haar_sanity (by omega), compact_spK_pspK_haar_sanity (by omega),
   compact_spK_pspK_haar_sanity (by omega)⟩

/-- **All-Rank Master Theorem for Compact `Sp(k)` and `PSp(k) = Sp(k) / {±1}` (`k ≥ 1`)**
bundling Haar measure uniqueness, exact global character match, complex and real Haar-measure
Weyl integration formulas, and Schur character orthonormality on both `CompactSp k` and `CompactPSp k`. -/
theorem compact_spK_haar_weyl_integration_master {k : ℕ} (hk : 1 ≤ k) :
    (∀ μ : Measure (CompactSp k), [Measure.IsHaarMeasure μ] → [IsProbabilityMeasure μ] → μ = spKHaarMeasure k) ∧
    (∀ (lam : Fin k → ℕ) (hlam : Antitone lam) (U : CompactSp k),
      spKClassChar k lam U = LinearMap.trace ℂ (spKGroupIrrepSpace k lam) (spKGroupIrrep k hk lam hlam U)) ∧
    (∀ (f : CompactSp k → ℂ), Continuous f → (∀ V U : CompactSp k, f (V * U * V⁻¹) = f U) →
      ∫ U : CompactSp k, f U ∂(spKHaarMeasure k) = spKWeylHaar k (fun θ => f (spTorus k θ))) ∧
    (∀ (f : CompactSp k → ℝ), Continuous f → (∀ V U : CompactSp k, f (V * U * V⁻¹) = f U) →
      ∫ U : CompactSp k, f U ∂(spKHaarMeasure k) = spKWeylHaarReal k (fun θ => f (spTorus k θ))) ∧
    (∀ (lam₁ lam₂ : Fin k → ℕ), Antitone lam₁ → Antitone lam₂ →
      ∫ U : CompactSp k, spKClassChar k lam₁ U * star (spKClassChar k lam₂ U) ∂(spKHaarMeasure k) =
        if lam₁ = lam₂ then (1 : ℂ) else 0) ∧
    (∀ (lam₁ lam₂ : Fin k → ℕ) (hlam₁ : Antitone lam₁) (hlam₂ : Antitone lam₂),
      ∫ U : CompactSp k,
        LinearMap.trace ℂ (spKGroupIrrepSpace k lam₁) (spKGroupIrrep k hk lam₁ hlam₁ U) *
        star (LinearMap.trace ℂ (spKGroupIrrepSpace k lam₂) (spKGroupIrrep k hk lam₂ hlam₂ U)) ∂(spKHaarMeasure k) =
        if lam₁ = lam₂ then (1 : ℂ) else 0) ∧
    (spKCenter k = Subgroup.center (CompactSp k)) ∧
    (∀ μ : Measure (CompactPSp k), [Measure.IsHaarMeasure μ] → [IsProbabilityMeasure μ] → μ = pspKHaarMeasure k) ∧
    (∀ (f : CompactPSp k → ℂ), Continuous f → (∀ g q : CompactPSp k, f (g * q * g⁻¹) = f q) →
      ∫ q : CompactPSp k, f q ∂(pspKHaarMeasure k) = spKWeylHaar k (fun θ => f (spKToPSp k (spTorus k θ)))) ∧
    (∀ (lam₁ lam₂ : Fin k → ℕ), Antitone lam₁ → Antitone lam₂ →
      ∀ (heven₁ : Even (∑ i : Fin k, lam₁ i)) (heven₂ : Even (∑ i : Fin k, lam₂ i)),
        ∫ q : CompactPSp k, pspKClassChar k lam₁ heven₁ q * star (pspKClassChar k lam₂ heven₂ q) ∂(pspKHaarMeasure k) =
          if lam₁ = lam₂ then (1 : ℂ) else 0) :=
  ⟨fun μ _ _ => spKHaarMeasure_unique k μ, spKClassChar_eq_groupIrrep_trace hk,
   compact_spK_haar_weyl_integration hk, compact_spK_haar_weyl_integration_real hk,
   compact_spK_haar_schur_orthogonality hk, compact_spK_haar_irrep_char_orthogonality hk,
   spKCenter_eq_center hk, fun μ _ _ => pspKHaarMeasure_unique k μ,
   compact_pspK_haar_weyl_integration hk, compact_pspK_haar_schur_orthogonality hk⟩

end
end EverythingIsALie.CompactLie