/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.Classical.SOEvenHaarWeylIntegration

/-!
# All-Rank Haar-Measure Weyl Integration and Schur Orthogonality for `CompactPSOEven k = SO(2k) / {±1}`

Pushes forward `CompactSOEvenHaarWeylIntegration` along the surjective compact Lie group quotient
`soEvenToPSO k : CompactSO (2 * k) →* CompactPSOEven k` (`CompactSO (2 * k) ⧸ soEvenCenter k`,
where `soEvenCenter k = {1, -1}`) to establish:
1. Exact center identification `soEvenCenter_eq_center : soEvenCenter k = Subgroup.center (CompactSO (2 * k))` (`k ≥ 2`).
2. Bi-invariant pushforward Haar probability measure `psoEvenHaarMeasure k` and uniqueness.
3. All-rank (`k ≥ 2`) Haar-measure Weyl integration `compact_psoEven_haar_weyl_integration` (and `_real`).
4. Exact `ℤ₂` center sign law `soEvenClassChar_neg_mul`, descended even-weight characters
   `psoEvenClassChar`, and all-rank Schur character orthogonality `compact_psoEven_haar_schur_orthogonality`.
5. Concrete `k = 2` (`SO(4)`, `PSO(4)`), `k = 3` (`SO(6)`, `PSO(6)`), and `k = 4` (`SO(8)`,
   `PSO(8)`) sanity checks (including chiral pair orthogonality and the `SO(4)` adjoint split
   `so(4) ≅ so(3) ⊕ so(3)`), and the unified master theorem `compact_soEven_haar_weyl_integration_master`.
-/

namespace EverythingIsALie.CompactLie
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.Lie
open scoped Matrix BigOperators ENNReal Topology
open MeasureTheory Set
noncomputable section

/-! ### 1. Negation, Center `{±1}`, Quotient `CompactPSOEven k`, and Pushforward Haar Measure -/

/-- Matrix negation on `CompactSO (2 * k)` (`det(-O) = (-1)^{2k} det(O) = 1`). -/
instance instNegCompactSOEven (k : ℕ) : Neg (CompactSO (2 * k)) where
  neg O := ⟨⟨-O.1.1, by
      have hO := O.1.2; rw [Matrix.mem_orthogonalGroup_iff] at hO ⊢
      rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]; exact hO⟩, by
    change (-O.1.1).det = 1
    rw [Matrix.det_neg, Fintype.card_fin, O.2, pow_mul]; norm_num⟩

private lemma soEven_neg_one_mul {k : ℕ} (O : CompactSO (2 * k)) : (-1 : CompactSO (2 * k)) * O = -O :=
  Subtype.ext <| Subtype.ext <| by change (-(1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)) * O.1.1 = -O.1.1; simp

private lemma soEven_mul_neg_one {k : ℕ} (O : CompactSO (2 * k)) : O * (-1 : CompactSO (2 * k)) = -O :=
  Subtype.ext <| Subtype.ext <| by change O.1.1 * (-(1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)) = -O.1.1; simp

private lemma soEven_neg_one_sq (k : ℕ) : (-1 : CompactSO (2 * k)) * (-1 : CompactSO (2 * k)) = 1 :=
  Subtype.ext <| Subtype.ext <| by
    change (-(1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)) * (-(1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ)) = 1; simp

private lemma soEven_neg_one_inv (k : ℕ) : (-1 : CompactSO (2 * k))⁻¹ = -1 := by
  rw [inv_eq_iff_mul_eq_one, soEven_neg_one_sq]

private lemma soEven_conj_neg {k : ℕ} (h O : CompactSO (2 * k)) : h * (-O) * h⁻¹ = -(h * O * h⁻¹) :=
  Subtype.ext <| Subtype.ext <| by change h.1.1 * (-O.1.1) * h⁻¹.1.1 = -(h.1.1 * O.1.1 * h⁻¹.1.1); simp

/-- The central subgroup `soEvenCenter k = {1, -1}` of `CompactSO (2 * k)`. -/
def soEvenCenter (k : ℕ) : Subgroup (CompactSO (2 * k)) where
  carrier := {O : CompactSO (2 * k) | O = 1 ∨ O = -1}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl | rfl) (rfl | rfl)
    · exact Or.inl (one_mul 1)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inl (soEven_neg_one_sq k)
  inv_mem' := by
    rintro a (rfl | rfl)
    · exact Or.inl inv_one
    · exact Or.inr (soEven_neg_one_inv k)

instance soEvenCenter_normal (k : ℕ) : (soEvenCenter k).Normal := ⟨fun n hn g => by
  rcases hn with rfl | rfl
  · exact Or.inl (by group)
  · exact Or.inr (by rw [soEven_conj_neg, mul_one, mul_inv_cancel])⟩

lemma soEvenCenter_isClosed (k : ℕ) : IsClosed (soEvenCenter k : Set (CompactSO (2 * k))) := by
  have h : (soEvenCenter k : Set (CompactSO (2 * k))) = {1} ∪ {-1} := by ext O; rfl
  rw [h]; exact isClosed_singleton.union isClosed_singleton

/-- Exact center identification `soEvenCenter k = Subgroup.center (CompactSO (2 * k))` for all `k ≥ 2`. -/
theorem soEvenCenter_eq_center {k : ℕ} (hk : 2 ≤ k) : soEvenCenter k = Subgroup.center (CompactSO (2 * k)) := by
  ext O; constructor
  · rintro (rfl | rfl)
    · rw [Subgroup.mem_center_iff]; intro g; simp
    · rw [Subgroup.mem_center_iff]; intro g; rw [soEven_mul_neg_one, soEven_neg_one_mul]
  · intro hO; rw [Subgroup.mem_center_iff] at hO
    have hoff (a b : Fin (2 * k)) (hab : a ≠ b) : O.1.1 a b = 0 := by
      have hex : ∃ c : Fin (2 * k), c ≠ a ∧ c ≠ b := by
        have hlt : ({a, b} : Finset (Fin (2 * k))).card < (Finset.univ : Finset (Fin (2 * k))).card := by
          have hle : ({a, b} : Finset (Fin (2 * k))).card ≤ 2 := Finset.card_le_two
          rw [Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
        exact ⟨c, hc.1, hc.2⟩
      obtain ⟨c, hca, hcb⟩ := hex
      let d : Fin (2 * k) → ℝ := fun x => if x = a ∨ x = c then -1 else 1
      let D : CompactSO (2 * k) := ⟨⟨Matrix.diagonal d, by
          rw [Matrix.mem_orthogonalGroup_iff, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
          rw [show (fun x => d x * d x) = fun _ => 1 from funext fun x => by dsimp [d]; split_ifs <;> norm_num,
            Matrix.diagonal_one]⟩, by
        rw [Matrix.det_diagonal, ← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ a),
          ← Finset.mul_prod_erase (Finset.univ.erase a) d (Finset.mem_erase.mpr ⟨hca, Finset.mem_univ c⟩)]
        have hrest : ∏ x ∈ (Finset.univ.erase a).erase c, d x = 1 :=
          Finset.prod_eq_one fun x hx => by
            have hxc : x ≠ c := (Finset.mem_erase.mp hx).1
            have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
            simp [d, hxa, hxc]
        rw [hrest]; simp [d]⟩
      have hcomm := congrFun (congrFun (congrArg (fun X : CompactSO (2 * k) => X.1.1) (hO D)) a) b
      change (Matrix.diagonal d * O.1.1) a b = (O.1.1 * Matrix.diagonal d) a b at hcomm
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal] at hcomm
      have hda : d a = -1 := by simp [d]
      have hdb : d b = 1 := by simp [d, hab.symm, hcb.symm]
      rw [hda, hdb] at hcomm; linarith
    have hdiag (a b : Fin (2 * k)) : O.1.1 a a = O.1.1 b b := by
      by_cases hab : a = b
      · subst hab; rfl
      · let rot := soEvenRot a b hab (Real.pi / 2)
        have hcomm := congrFun (congrFun (congrArg (fun X : CompactSO (2 * k) => X.1.1) (hO rot)) a) b
        change (rot.1.1 * O.1.1) a b = (O.1.1 * rot.1.1) a b at hcomm
        rw [Matrix.mul_apply, Matrix.mul_apply,
          Finset.sum_eq_single b (fun x _ hx => by rw [hoff x b hx, mul_zero]) (fun h => absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single a (fun x _ hx => by rw [hoff a x hx.symm, zero_mul]) (fun h => absurd (Finset.mem_univ _) h)] at hcomm
        have hrab : rot.1.1 a b = -1 := by simp [rot, soEvenRot, Ne.symm hab, Real.sin_pi_div_two]
        rw [hrab] at hcomm; linarith
    let i0 : Fin (2 * k) := ⟨0, by omega⟩
    let c : ℝ := O.1.1 i0 i0
    have hscalar : O.1.1 = c • (1 : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ) := by
      ext a b; by_cases hab : a = b
      · subst hab; simp [c, hdiag a i0]
      · simp [hoff a b hab, hab]
    have hsq : c * c = 1 := by
      have hO2 := O.1.2; rw [Matrix.mem_orthogonalGroup_iff] at hO2
      have ho := congrFun (congrFun hO2 i0) i0
      rw [hscalar, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, smul_smul] at ho
      simpa [Matrix.one_apply] using ho
    rcases mul_self_eq_one_iff.mp hsq with hc1 | hcm1
    · exact Or.inl (Subtype.ext <| Subtype.ext <| by rw [hscalar, hc1, one_smul]; rfl)
    · exact Or.inr (Subtype.ext <| Subtype.ext <| by rw [hscalar, hcm1, neg_one_smul]; rfl)

/-- All-rank compact projective special orthogonal group `PSO(2k) = SO(2k) / {±1}`. -/
abbrev CompactPSOEven (k : ℕ) := CompactSO (2 * k) ⧸ soEvenCenter k

instance instT2SpaceCompactPSOEven (k : ℕ) : T2Space (CompactPSOEven k) := by
  have : T3Space (CompactPSOEven k) :=
    @QuotientGroup.instT3Space (CompactSO (2 * k)) _ _ _ (soEvenCenter k) _ (soEvenCenter_isClosed k)
  infer_instance
instance instMeasurableSpaceCompactPSOEven (k : ℕ) : MeasurableSpace (CompactPSOEven k) := borel (CompactPSOEven k)
instance instBorelSpaceCompactPSOEven (k : ℕ) : BorelSpace (CompactPSOEven k) := ⟨rfl⟩

/-- Surjective quotient Lie group homomorphism `SO(2k) → PSO(2k)` and its pushforward Haar measure. -/
def soEvenToPSO (k : ℕ) : CompactSO (2 * k) →* CompactPSOEven k := QuotientGroup.mk' (soEvenCenter k)
lemma continuous_soEvenToPSO (k : ℕ) : Continuous (soEvenToPSO k) := QuotientGroup.continuous_mk
lemma soEvenToPSO_surjective (k : ℕ) : Function.Surjective (soEvenToPSO k) := QuotientGroup.mk'_surjective _

/-- Normalized bi-invariant Haar probability measure on `CompactPSOEven k`. -/
def psoEvenHaarMeasure (k : ℕ) : Measure (CompactPSOEven k) := Measure.map (soEvenToPSO k) (soEvenHaarMeasure k)

private lemma psoEvenHaarMeasure_props (k : ℕ) :
    IsProbabilityMeasure (psoEvenHaarMeasure k) ∧ Measure.IsMulLeftInvariant (psoEvenHaarMeasure k) ∧
    Measure.IsMulRightInvariant (psoEvenHaarMeasure k) ∧ Measure.IsHaarMeasure (psoEvenHaarMeasure k) := by
  have hφ := continuous_soEvenToPSO k; have hsurj := soEvenToPSO_surjective k
  have hprob : IsProbabilityMeasure (psoEvenHaarMeasure k) :=
    ⟨by rw [psoEvenHaarMeasure, Measure.map_apply hφ.measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hL : Measure.IsMulLeftInvariant (psoEvenHaarMeasure k) := ⟨fun q => by
    obtain ⟨g, rfl⟩ := hsurj q
    rw [psoEvenHaarMeasure, Measure.map_map (continuous_const_mul (soEvenToPSO k g)).measurable hφ.measurable,
      show (fun x => soEvenToPSO k g * x) ∘ (soEvenToPSO k : CompactSO (2 * k) → CompactPSOEven k) =
          (soEvenToPSO k : CompactSO (2 * k) → CompactPSOEven k) ∘ (fun x => g * x) from
        funext fun x => (map_mul (soEvenToPSO k) g x).symm,
      ← Measure.map_map hφ.measurable (continuous_const_mul g).measurable, Measure.IsMulLeftInvariant.map_mul_left_eq_self]⟩
  have hR : Measure.IsMulRightInvariant (psoEvenHaarMeasure k) := ⟨fun q => by
    obtain ⟨g, rfl⟩ := hsurj q
    rw [psoEvenHaarMeasure, Measure.map_map (continuous_mul_const (soEvenToPSO k g)).measurable hφ.measurable,
      show (fun x => x * soEvenToPSO k g) ∘ (soEvenToPSO k : CompactSO (2 * k) → CompactPSOEven k) =
          (soEvenToPSO k : CompactSO (2 * k) → CompactPSOEven k) ∘ (fun x => x * g) from
        funext fun x => (map_mul (soEvenToPSO k) x g).symm,
      ← Measure.map_map hφ.measurable (continuous_mul_const g).measurable, Measure.IsMulRightInvariant.map_mul_right_eq_self]⟩
  exact ⟨hprob, hL, hR, Measure.isHaarMeasure_of_isCompact_nonempty_interior (psoEvenHaarMeasure k) univ isCompact_univ
    (by simp [univ_nonempty]) (by simp [measure_univ]) (by simp [measure_univ])⟩

instance psoEvenHaarMeasure_isProbability (k : ℕ) : IsProbabilityMeasure (psoEvenHaarMeasure k) := (psoEvenHaarMeasure_props k).1
instance psoEvenHaarMeasure_isMulLeftInvariant (k : ℕ) : Measure.IsMulLeftInvariant (psoEvenHaarMeasure k) := (psoEvenHaarMeasure_props k).2.1
instance psoEvenHaarMeasure_isMulRightInvariant (k : ℕ) : Measure.IsMulRightInvariant (psoEvenHaarMeasure k) := (psoEvenHaarMeasure_props k).2.2.1
instance psoEvenHaarMeasure_isHaarMeasure (k : ℕ) : Measure.IsHaarMeasure (psoEvenHaarMeasure k) := (psoEvenHaarMeasure_props k).2.2.2

/-- Uniqueness of the normalized Haar probability measure on `CompactPSOEven k`. -/
theorem psoEvenHaarMeasure_unique (k : ℕ) (μ : Measure (CompactPSOEven k))
    [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ] : μ = psoEvenHaarMeasure k :=
  Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ (psoEvenHaarMeasure k)

/-! ### 2. `CompactPSOEven k` Weyl Integration, Center Parity, and Schur Orthogonality -/

/-- **All-Rank (`k ≥ 2`) Mathlib Haar-Measure Weyl Integration Formula for `CompactPSOEven k = SO(2k) / {±1}`.** -/
theorem compact_psoEven_haar_weyl_integration {k : ℕ} (hk : 2 ≤ k)
    (f : CompactPSOEven k → ℂ) (hcont : Continuous f)
    (hclass : ∀ g q : CompactPSOEven k, f (g * q * g⁻¹) = f q) :
    ∫ q : CompactPSOEven k, f q ∂(psoEvenHaarMeasure k) =
      soEvenWeylHaar k (fun θ => f (soEvenToPSO k (soEvenTorus k θ))) := by
  rw [psoEvenHaarMeasure, integral_map (continuous_soEvenToPSO k).measurable.aemeasurable hcont.aestronglyMeasurable]
  exact compact_soEven_haar_weyl_integration hk (fun O => f (soEvenToPSO k O)) (hcont.comp (continuous_soEvenToPSO k))
    (fun O h => by simp only [map_mul, map_inv, hclass])

/-- Real-valued all-rank (`k ≥ 2`) Haar-measure Weyl integration formula for `CompactPSOEven k`. -/
theorem compact_psoEven_haar_weyl_integration_real {k : ℕ} (hk : 2 ≤ k)
    (f : CompactPSOEven k → ℝ) (hcont : Continuous f)
    (hclass : ∀ g q : CompactPSOEven k, f (g * q * g⁻¹) = f q) :
    ∫ q : CompactPSOEven k, f q ∂(psoEvenHaarMeasure k) =
      soEvenWeylHaarReal k (fun θ => f (soEvenToPSO k (soEvenTorus k θ))) := by
  rw [psoEvenHaarMeasure, integral_map (continuous_soEvenToPSO k).measurable.aemeasurable hcont.aestronglyMeasurable]
  exact compact_soEven_haar_weyl_integration_real hk (fun O => f (soEvenToPSO k O)) (hcont.comp (continuous_soEvenToPSO k))
    (fun O h => by simp only [map_mul, map_inv, hclass])

private lemma neg_one_zpow_add (a b : ℤ) : (-1 : ℂ) ^ (a + b) = (-1 : ℂ) ^ a * (-1 : ℂ) ^ b :=
  zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0) a b
private lemma neg_one_zpow_neg (a : ℤ) : (-1 : ℂ) ^ (-a) = (-1 : ℂ) ^ a := by rw [zpow_neg, ← inv_zpow]; norm_num
private lemma neg_one_zpow_sq (a : ℤ) : (-1 : ℂ) ^ a * (-1 : ℂ) ^ a = 1 := by rw [← mul_zpow]; norm_num
private lemma neg_one_zpow_even {n : ℤ} (h : Even n) : (-1 : ℂ) ^ n = 1 := by
  rcases h with ⟨r, rfl⟩; rw [neg_one_zpow_add, neg_one_zpow_sq]
private lemma prod_neg_one_zpow {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℤ) :
    ∏ i ∈ s, (-1 : ℂ) ^ (f i) = (-1 : ℂ) ^ (∑ i ∈ s, f i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, neg_one_zpow_add]

private lemma soEvenAlt_shift_pi (k : ℕ) (v : Fin k → ℤ) (θ : Fin k → ℝ) :
    soEvenAlt k v (fun i => θ i + Real.pi) = (-1 : ℂ) ^ (∑ i : Fin k, v i) * soEvenAlt k v θ := by
  unfold soEvenAlt; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun w _ => ?_
  have hprod : (∏ i : Fin k, Complex.exp ((signedFreq k w.1 v i : ℂ) * ((θ i + Real.pi : ℝ) : ℂ) * Complex.I)) =
      (-1 : ℂ) ^ (∑ i : Fin k, v i) * ∏ i : Fin k, Complex.exp ((signedFreq k w.1 v i : ℂ) * (θ i : ℂ) * Complex.I) := by
    have hstep (i : Fin k) : Complex.exp ((signedFreq k w.1 v i : ℂ) * ((θ i + Real.pi : ℝ) : ℂ) * Complex.I) =
        (-1 : ℂ) ^ (v (w.1.1 i)) * Complex.exp ((signedFreq k w.1 v i : ℂ) * (θ i : ℂ) * Complex.I) := by
      rw [show (signedFreq k w.1 v i : ℂ) * ((θ i + Real.pi : ℝ) : ℂ) * Complex.I =
          (signedFreq k w.1 v i : ℂ) * ((Real.pi : ℂ) * Complex.I) +
            (signedFreq k w.1 v i : ℂ) * (θ i : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul, Complex.exp_pi_mul_I]
      congr 1; unfold signedFreq; cases hb : w.1.2 i
      · simp
      · simp only [↓reduceIte, neg_one_zpow_neg]
    simp_rw [hstep, Finset.prod_mul_distrib, Equiv.prod_comp w.1.1 (fun j => (-1 : ℂ) ^ (v j)), prod_neg_one_zpow]
  rw [hprod]; ring

private lemma soEvenTorus_neg (k : ℕ) (θ : Fin k → ℝ) : -(soEvenTorus k θ) = soEvenTorus k (fun i => θ i + Real.pi) :=
  Subtype.ext <| Subtype.ext <| by
    change -(soEvenTorus k θ).1.1 = (soEvenTorus k (fun i => θ i + Real.pi)).1.1
    ext a b; simp only [Matrix.neg_apply, soEvenTorus_apply]
    by_cases hdiv : a.1 / 2 = b.1 / 2
    · rw [if_pos hdiv, if_pos hdiv]
      have ha2 : a.1 % 2 = 0 ∨ a.1 % 2 = 1 := by omega
      have hb2 : b.1 % 2 = 0 ∨ b.1 % 2 = 1 := by omega
      rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;>
        simp [ha2, hb2, rot2SO, Real.cos_add_pi, Real.sin_add_pi]
    · simp [hdiv]

/-- Exact `ℤ₂` center sign law for all-rank dominant `SO(2k)` class characters:
`soEvenClassChar k lam (-O) = (-1)^(∑ i, lam i) * soEvenClassChar k lam O`. -/
theorem soEvenClassChar_neg_mul {k : ℕ} (lam : Fin k → ℤ) (hlam : SOEvenDomWeight k lam) (O : CompactSO (2 * k)) :
    soEvenClassChar k lam (-O) = (-1 : ℂ) ^ (∑ i : Fin k, lam i) * soEvenClassChar k lam O := by
  have htorus (θ : Fin k → ℝ) :
      soEvenClassChar k lam (-(soEvenTorus k θ)) =
        (-1 : ℂ) ^ (∑ i : Fin k, lam i) * soEvenClassChar k lam (soEvenTorus k θ) := by
    rw [soEvenTorus_neg]
    have hshift : Continuous (fun φ : Fin k → ℝ => (fun i => φ i + Real.pi)) :=
      continuous_pi fun i => (continuous_apply i).add continuous_const
    have hG : Continuous (fun φ : Fin k → ℝ =>
        soEvenClassChar k lam (soEvenTorus k (fun i => φ i + Real.pi)) -
          (-1 : ℂ) ^ (∑ i : Fin k, lam i) * soEvenClassChar k lam (soEvenTorus k φ)) :=
      ((continuous_soEvenClassChar k lam).comp ((continuous_soEvenTorus k).comp hshift)).sub
        (continuous_const.mul ((continuous_soEvenClassChar k lam).comp (continuous_soEvenTorus k)))
    refine sub_eq_zero.mp (soEven_eq_zero_of_weylDenom_mul_eq_zero k hG (fun φ => ?_) θ)
    have h1 := soEvenWeylDenom_mul_soEvenClassChar k lam hlam (fun i => φ i + Real.pi)
    rw [soEvenWeylDenom, soEvenAlt_shift_pi, soEvenAlt_shift_pi, Finset.sum_add_distrib, neg_one_zpow_add] at h1
    have hmul := congrArg (fun z : ℂ => (-1 : ℂ) ^ (∑ i : Fin k, soEvenRhoWeight k i) * z) h1
    rw [← mul_assoc, ← mul_assoc, neg_one_zpow_sq, one_mul] at hmul
    have hmul' : soEvenWeylDenom k φ * soEvenClassChar k lam (soEvenTorus k (fun i => φ i + Real.pi)) =
        (-1 : ℂ) ^ (∑ i : Fin k, lam i) * soEvenAlt k (fun i => lam i + soEvenRhoWeight k i) φ := by
      have hsq := neg_one_zpow_sq (∑ i : Fin k, soEvenRhoWeight k i)
      rw [soEvenWeylDenom]
      linear_combination hmul + ((-1 : ℂ) ^ (∑ i : Fin k, lam i) * soEvenAlt k (fun i => lam i + soEvenRhoWeight k i) φ) * hsq
    rw [mul_sub, hmul', ← mul_assoc, mul_comm (soEvenWeylDenom k φ), mul_assoc,
      soEvenWeylDenom_mul_soEvenClassChar k lam hlam φ, sub_self]
  obtain ⟨h, θ, hh⟩ := soEven_exists_conj_torus k O
  rw [← soEvenClassChar_conj k lam h (-O), ← soEvenClassChar_conj k lam h O, soEven_conj_neg, hh]
  exact htorus θ

/-- Descended continuous class character on `CompactPSOEven k` for every dominant `lam` with `Even (∑ i, lam i)`. -/
def psoEvenClassChar (k : ℕ) (lam : Fin k → ℤ) (hlam : SOEvenDomWeight k lam)
    (heven : Even (∑ i : Fin k, lam i)) (q : CompactPSOEven k) : ℂ :=
  Quotient.liftOn' q (soEvenClassChar k lam) fun O₁ O₂ hrel => by
    have hmem : O₁⁻¹ * O₂ ∈ soEvenCenter k := (QuotientGroup.leftRel_apply).mp hrel
    rcases hmem with h1 | hneg
    · have hEq : O₂ = O₁ := by rw [← mul_one O₁, ← h1, mul_inv_cancel_left]
      rw [hEq]
    · have hEq : O₂ = -O₁ := by rw [← soEven_mul_neg_one O₁, ← hneg, mul_inv_cancel_left]
      rw [hEq, soEvenClassChar_neg_mul lam hlam O₁, neg_one_zpow_even heven, one_mul]

lemma psoEvenClassChar_mk (k : ℕ) (lam : Fin k → ℤ) (hlam : SOEvenDomWeight k lam)
    (heven : Even (∑ i : Fin k, lam i)) (O : CompactSO (2 * k)) :
    psoEvenClassChar k lam hlam heven (soEvenToPSO k O) = soEvenClassChar k lam O := rfl

lemma continuous_psoEvenClassChar (k : ℕ) (lam : Fin k → ℤ) (hlam : SOEvenDomWeight k lam)
    (heven : Even (∑ i : Fin k, lam i)) : Continuous (psoEvenClassChar k lam hlam heven) :=
  ((continuous_soEvenToPSO k).isClosedMap.isQuotientMap (continuous_soEvenToPSO k)
    (soEvenToPSO_surjective k)).continuous_iff.mpr (continuous_soEvenClassChar k lam)

theorem psoEvenClassChar_conj (k : ℕ) (lam : Fin k → ℤ) (hlam : SOEvenDomWeight k lam)
    (heven : Even (∑ i : Fin k, lam i)) (g q : CompactPSOEven k) :
    psoEvenClassChar k lam hlam heven (g * q * g⁻¹) = psoEvenClassChar k lam hlam heven q := by
  obtain ⟨h, rfl⟩ := soEvenToPSO_surjective k g; obtain ⟨O, rfl⟩ := soEvenToPSO_surjective k q
  rw [← map_inv, ← map_mul, ← map_mul, psoEvenClassChar_mk, psoEvenClassChar_mk, soEvenClassChar_conj]

/-- **All-Rank (`k ≥ 2`) Haar-Measure Schur Character Orthogonality on `CompactPSOEven k`:**
every pair of dominant even-weight characters is orthonormal under `psoEvenHaarMeasure k`. -/
theorem compact_psoEven_haar_schur_orthogonality {k : ℕ} (hk : 2 ≤ k)
    {lam₁ lam₂ : Fin k → ℤ} (h₁ : SOEvenDomWeight k lam₁) (h₂ : SOEvenDomWeight k lam₂)
    (heven₁ : Even (∑ i : Fin k, lam₁ i)) (heven₂ : Even (∑ i : Fin k, lam₂ i)) :
    ∫ q : CompactPSOEven k, psoEvenClassChar k lam₁ h₁ heven₁ q *
        star (psoEvenClassChar k lam₂ h₂ heven₂ q) ∂(psoEvenHaarMeasure k) =
      if lam₁ = lam₂ then (1 : ℂ) else 0 := by
  rw [psoEvenHaarMeasure, integral_map (f := fun q => psoEvenClassChar k lam₁ h₁ heven₁ q *
      star (psoEvenClassChar k lam₂ h₂ heven₂ q))
    (continuous_soEvenToPSO k).measurable.aemeasurable
    ((continuous_psoEvenClassChar k lam₁ h₁ heven₁).mul
      (continuous_star.comp (continuous_psoEvenClassChar k lam₂ h₂ heven₂))).aestronglyMeasurable]
  exact compact_soEven_haar_schur_orthogonality hk h₁ h₂

/-! ### 3. Descended Adjoint Character, `k = 2, 3, 4` Sanity Checks, and Master Theorem -/

/-- Descended adjoint character on `CompactPSOEven k` for every `k ≥ 2` (`Tr(Ad_{-O}) = Tr(Ad_O)`). -/
def psoEvenAdjChar (k : ℕ) (q : CompactPSOEven k) : ℂ :=
  Quotient.liftOn' q (fun O => ((LinearMap.trace ℝ (soAdjSpace (2 * k)) (soAdjGroupRep (2 * k) O) : ℝ) : ℂ)) fun O₁ O₂ hrel => by
    have hmem : O₁⁻¹ * O₂ ∈ soEvenCenter k := (QuotientGroup.leftRel_apply).mp hrel
    rcases hmem with h1 | hneg
    · have hEq : O₂ = O₁ := by rw [← mul_one O₁, ← h1, mul_inv_cancel_left]
      rw [hEq]
    · have hEq : O₂ = -O₁ := by rw [← soEven_mul_neg_one O₁, ← hneg, mul_inv_cancel_left]
      rw [hEq, char_soAdjGroupRep, char_soAdjGroupRep]
      change _ = ((((-O₁.1.1).trace ^ 2 - ((-O₁.1.1) * (-O₁.1.1)).trace) / 2 : ℝ) : ℂ)
      simp [Matrix.trace_neg]

lemma psoEvenAdjChar_mk (k : ℕ) (O : CompactSO (2 * k)) :
    psoEvenAdjChar k (soEvenToPSO k O) = ((LinearMap.trace ℝ (soAdjSpace (2 * k)) (soAdjGroupRep (2 * k) O) : ℝ) : ℂ) := rfl

private lemma continuous_soEvenAdjChar (k : ℕ) :
    Continuous (fun O : CompactSO (2 * k) => ((LinearMap.trace ℝ (soAdjSpace (2 * k)) (soAdjGroupRep (2 * k) O) : ℝ) : ℂ)) := by
  have heq : (fun O : CompactSO (2 * k) => ((LinearMap.trace ℝ (soAdjSpace (2 * k)) (soAdjGroupRep (2 * k) O) : ℝ) : ℂ)) =
      fun O => soEvenElemSymmNat k O 2 := funext fun O => (soEvenElemSymmNat_two_eq_adj O).symm
  rw [heq]; exact continuous_soEvenElemSymmNat k 2

lemma continuous_psoEvenAdjChar (k : ℕ) : Continuous (psoEvenAdjChar k) :=
  ((continuous_soEvenToPSO k).isClosedMap.isQuotientMap (continuous_soEvenToPSO k)
    (soEvenToPSO_surjective k)).continuous_iff.mpr (continuous_soEvenAdjChar k)

/-- All-rank (`k ≥ 2`) concrete Haar sanity bundle for both `CompactSO (2 * k)` and `CompactPSOEven k`:
`∫ 1 = 1`, `∫ Tr(O) = 0`, `∫ (Tr O)² = 1`, `∫ χ_adj = 0`, `∫ |χ_adj|² = if k = 2 then 2 else 1`,
and chiral pair orthogonality `∫ χ_{⋀^k_+} star(χ_{⋀^k_-}) = 0`. -/
theorem compact_soEven_psoEven_haar_sanity {k : ℕ} (hk : 2 ≤ k) :
    (∫ _ : CompactSO (2 * k), (1 : ℂ) ∂(soEvenHaarMeasure k) = 1) ∧
    (∫ O : CompactSO (2 * k), (O.1.1.trace : ℂ) ∂(soEvenHaarMeasure k) = 0) ∧
    (∫ O : CompactSO (2 * k), (O.1.1.trace : ℂ) ^ 2 ∂(soEvenHaarMeasure k) = 1) ∧
    (∫ O : CompactSO (2 * k), ((LinearMap.trace ℝ (soAdjSpace (2 * k)) (soAdjGroupRep (2 * k) O) : ℝ) : ℂ) ∂(soEvenHaarMeasure k) = 0) ∧
    (∫ O : CompactSO (2 * k), ((‖((LinearMap.trace ℝ (soAdjSpace (2 * k)) (soAdjGroupRep (2 * k) O) : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ) ∂(soEvenHaarMeasure k) =
      if k = 2 then (2 : ℂ) else 1) ∧
    (∫ O : CompactSO (2 * k), soEvenClassChar k (soEvenChiralPosLam k) O *
      star (soEvenClassChar k (soEvenChiralNegLam k) O) ∂(soEvenHaarMeasure k) = 0) ∧
    (∫ _ : CompactPSOEven k, (1 : ℂ) ∂(psoEvenHaarMeasure k) = 1) ∧
    (∫ q : CompactPSOEven k, psoEvenAdjChar k q ∂(psoEvenHaarMeasure k) = 0) ∧
    (∫ q : CompactPSOEven k, ((‖psoEvenAdjChar k q‖ ^ 2 : ℝ) : ℂ) ∂(psoEvenHaarMeasure k) =
      if k = 2 then (2 : ℂ) else 1) := by
  have hns (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hvec_ne : soEvenVecLam k ≠ 0 := fun h => by have := congrFun h ⟨0, by omega⟩; simp [soEvenVecLam] at this
  have hch_pos_ne : soEvenChiralPosLam k ≠ 0 := fun h => by have := congrFun h ⟨0, by omega⟩; simp [soEvenChiralPosLam] at this
  have hch_neg_ne : soEvenChiralNegLam k ≠ 0 := fun h => by
    have h0 := congrFun h ⟨0, by omega⟩
    change (if (0 : ℕ) = k - 1 then (-1 : ℤ) else 1) = 0 at h0
    rw [if_neg (by omega)] at h0; norm_num at h0
  have hadj0 : ∫ O : CompactSO (2 * k), ((LinearMap.trace ℝ (soAdjSpace (2 * k)) (soAdjGroupRep (2 * k) O) : ℝ) : ℂ) ∂(soEvenHaarMeasure k) = 0 := by
    by_cases hk2 : k = 2
    · subst hk2
      change ∫ O : CompactSO 4, ((LinearMap.trace ℝ (soAdjSpace 4) (soAdjGroupRep 4 O) : ℝ) : ℂ) ∂(soEvenHaarMeasure 2) = 0
      simp_rw [← soEven4_adj_split]
      rw [integral_add (f := soEvenClassChar 2 (soEvenChiralPosLam 2)) (g := soEvenClassChar 2 (soEvenChiralNegLam 2))
          ((continuous_soEvenClassChar 2 _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          ((continuous_soEvenClassChar 2 _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
        soEven_haar_integral_classChar (by omega) (soEvenChiralPosLam_dom 2), if_neg hch_pos_ne,
        soEven_haar_integral_classChar (by omega) (soEvenChiralNegLam_dom 2), if_neg hch_neg_ne, add_zero]
    · have hk3 : 3 ≤ k := by omega
      have hadj_ne : soEvenAdjLam k ≠ 0 := fun h => by have := congrFun h ⟨0, by omega⟩; simp [soEvenAdjLam] at this
      simp_rw [← soEvenClassChar_adj hk3]
      rw [soEven_haar_integral_classChar hk (soEvenAdjLam_dom k), if_neg hadj_ne]
  have hadj2 : ∫ O : CompactSO (2 * k), ((‖((LinearMap.trace ℝ (soAdjSpace (2 * k)) (soAdjGroupRep (2 * k) O) : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ) ∂(soEvenHaarMeasure k) =
      if k = 2 then (2 : ℂ) else 1 := by
    by_cases hk2 : k = 2
    · subst hk2; rw [if_pos rfl]
      let f₁ := soEvenClassChar 2 (soEvenChiralPosLam 2); let f₂ := soEvenClassChar 2 (soEvenChiralNegLam 2)
      have hexp (O : CompactSO 4) : ((‖((LinearMap.trace ℝ (soAdjSpace 4) (soAdjGroupRep 4 O) : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ) =
          (f₁ O * star (f₁ O) + f₁ O * star (f₂ O)) + (f₂ O * star (f₁ O) + f₂ O * star (f₂ O)) := by
        rw [hns, ← soEven4_adj_split O, star_add]; ring
      have hc1 : Continuous f₁ := continuous_soEvenClassChar 2 _; have hc2 : Continuous f₂ := continuous_soEvenClassChar 2 _
      have hi (a b : CompactSO 4 → ℂ) (ha : Continuous a) (hb : Continuous b) :
          Integrable (fun O => a O * star (b O)) (soEvenHaarMeasure 2) :=
        (ha.mul (continuous_star.comp hb)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      simp_rw [hexp]
      rw [integral_add (f := fun O => f₁ O * star (f₁ O) + f₁ O * star (f₂ O))
          (g := fun O => f₂ O * star (f₁ O) + f₂ O * star (f₂ O))
          ((hi _ _ hc1 hc1).add (hi _ _ hc1 hc2)) ((hi _ _ hc2 hc1).add (hi _ _ hc2 hc2)),
        integral_add (f := fun O => f₁ O * star (f₁ O)) (g := fun O => f₁ O * star (f₂ O)) (hi _ _ hc1 hc1) (hi _ _ hc1 hc2),
        integral_add (f := fun O => f₂ O * star (f₁ O)) (g := fun O => f₂ O * star (f₂ O)) (hi _ _ hc2 hc1) (hi _ _ hc2 hc2),
        compact_soEven_haar_schur_orthogonality (k := 2) (by omega) (soEvenChiralPosLam_dom 2) (soEvenChiralPosLam_dom 2),
        compact_soEven_haar_schur_orthogonality (k := 2) (by omega) (soEvenChiralPosLam_dom 2) (soEvenChiralNegLam_dom 2),
        compact_soEven_haar_schur_orthogonality (k := 2) (by omega) (soEvenChiralNegLam_dom 2) (soEvenChiralPosLam_dom 2),
        compact_soEven_haar_schur_orthogonality (k := 2) (by omega) (soEvenChiralNegLam_dom 2) (soEvenChiralNegLam_dom 2),
        if_pos rfl, if_neg (soEvenChiralPosLam_ne_neg (by omega)), if_neg (soEvenChiralPosLam_ne_neg (by omega)).symm, if_pos rfl]
      norm_num
    · have hk3 : 3 ≤ k := by omega
      rw [if_neg hk2]; simp_rw [hns, ← soEvenClassChar_adj hk3]
      simpa using compact_soEven_haar_schur_orthogonality hk (soEvenAdjLam_dom k) (soEvenAdjLam_dom k)
  refine ⟨by rw [integral_const, probReal_univ, one_smul],
    by simp_rw [← soEvenClassChar_vec hk]; rw [soEven_haar_integral_classChar hk (soEvenVecLam_dom k), if_neg hvec_ne],
    by have hsq (O : CompactSO (2 * k)) : (O.1.1.trace : ℂ) ^ 2 = soEvenClassChar k (soEvenVecLam k) O * star (soEvenClassChar k (soEvenVecLam k) O) := by
         rw [soEvenClassChar_vec hk O, Complex.star_def, Complex.conj_ofReal, sq]
       simp_rw [hsq]; simpa using compact_soEven_haar_schur_orthogonality hk (soEvenVecLam_dom k) (soEvenVecLam_dom k),
    hadj0, hadj2,
    by rw [compact_soEven_haar_schur_orthogonality hk (soEvenChiralPosLam_dom k) (soEvenChiralNegLam_dom k),
        if_neg (soEvenChiralPosLam_ne_neg (by omega))],
    by rw [integral_const, probReal_univ, one_smul],
    by rw [psoEvenHaarMeasure, integral_map (continuous_soEvenToPSO k).measurable.aemeasurable (continuous_psoEvenAdjChar k).aestronglyMeasurable]
       exact hadj0,
    by rw [psoEvenHaarMeasure, integral_map (f := fun q => ((‖psoEvenAdjChar k q‖ ^ 2 : ℝ) : ℂ))
         (continuous_soEvenToPSO k).measurable.aemeasurable
         (Complex.continuous_ofReal.comp ((continuous_norm.comp (continuous_psoEvenAdjChar k)).pow 2)).aestronglyMeasurable]
       exact hadj2⟩

/-- Concrete `k = 2` (`SO(4)`, `PSO(4)`), `k = 3` (`SO(6)`, `PSO(6)`), and `k = 4` (`SO(8)`, `PSO(8)`)
Haar sanity bundle, including `SO(2k)` and descended `PSO(4)`/`PSO(8)` chiral pair orthogonality. -/
theorem compact_soEven_psoEven_haar_sanity_2_3_4 :
    ((∫ _ : CompactSO 4, (1 : ℂ) ∂(soEvenHaarMeasure 2) = 1) ∧
     (∫ O : CompactSO 4, (O.1.1.trace : ℂ) ∂(soEvenHaarMeasure 2) = 0) ∧
     (∫ O : CompactSO 4, (O.1.1.trace : ℂ) ^ 2 ∂(soEvenHaarMeasure 2) = 1) ∧
     (∫ O : CompactSO 4, ((LinearMap.trace ℝ (soAdjSpace 4) (soAdjGroupRep 4 O) : ℝ) : ℂ) ∂(soEvenHaarMeasure 2) = 0) ∧
     (∫ O : CompactSO 4, ((‖((LinearMap.trace ℝ (soAdjSpace 4) (soAdjGroupRep 4 O) : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ) ∂(soEvenHaarMeasure 2) = 2) ∧
     (∫ O : CompactSO 4, soEvenClassChar 2 (soEvenChiralPosLam 2) O * star (soEvenClassChar 2 (soEvenChiralNegLam 2) O) ∂(soEvenHaarMeasure 2) = 0) ∧
     (∫ _ : CompactPSOEven 2, (1 : ℂ) ∂(psoEvenHaarMeasure 2) = 1) ∧
     (∫ q : CompactPSOEven 2, psoEvenAdjChar 2 q ∂(psoEvenHaarMeasure 2) = 0) ∧
     (∫ q : CompactPSOEven 2, ((‖psoEvenAdjChar 2 q‖ ^ 2 : ℝ) : ℂ) ∂(psoEvenHaarMeasure 2) = 2) ∧
     (∫ q : CompactPSOEven 2, psoEvenClassChar 2 (soEvenChiralPosLam 2) (soEvenChiralPosLam_dom 2) (soEvenChiralPosLam_even ⟨1, rfl⟩) q *
       star (psoEvenClassChar 2 (soEvenChiralNegLam 2) (soEvenChiralNegLam_dom 2) (soEvenChiralNegLam_even (by omega) ⟨1, rfl⟩) q) ∂(psoEvenHaarMeasure 2) = 0)) ∧
    ((∫ _ : CompactSO 6, (1 : ℂ) ∂(soEvenHaarMeasure 3) = 1) ∧
     (∫ O : CompactSO 6, (O.1.1.trace : ℂ) ∂(soEvenHaarMeasure 3) = 0) ∧
     (∫ O : CompactSO 6, (O.1.1.trace : ℂ) ^ 2 ∂(soEvenHaarMeasure 3) = 1) ∧
     (∫ O : CompactSO 6, ((LinearMap.trace ℝ (soAdjSpace 6) (soAdjGroupRep 6 O) : ℝ) : ℂ) ∂(soEvenHaarMeasure 3) = 0) ∧
     (∫ O : CompactSO 6, ((‖((LinearMap.trace ℝ (soAdjSpace 6) (soAdjGroupRep 6 O) : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ) ∂(soEvenHaarMeasure 3) = 1) ∧
     (∫ O : CompactSO 6, soEvenClassChar 3 (soEvenChiralPosLam 3) O * star (soEvenClassChar 3 (soEvenChiralNegLam 3) O) ∂(soEvenHaarMeasure 3) = 0) ∧
     (∫ _ : CompactPSOEven 3, (1 : ℂ) ∂(psoEvenHaarMeasure 3) = 1) ∧
     (∫ q : CompactPSOEven 3, psoEvenAdjChar 3 q ∂(psoEvenHaarMeasure 3) = 0) ∧
     (∫ q : CompactPSOEven 3, ((‖psoEvenAdjChar 3 q‖ ^ 2 : ℝ) : ℂ) ∂(psoEvenHaarMeasure 3) = 1)) ∧
    ((∫ _ : CompactSO 8, (1 : ℂ) ∂(soEvenHaarMeasure 4) = 1) ∧
     (∫ O : CompactSO 8, (O.1.1.trace : ℂ) ∂(soEvenHaarMeasure 4) = 0) ∧
     (∫ O : CompactSO 8, (O.1.1.trace : ℂ) ^ 2 ∂(soEvenHaarMeasure 4) = 1) ∧
     (∫ O : CompactSO 8, ((LinearMap.trace ℝ (soAdjSpace 8) (soAdjGroupRep 8 O) : ℝ) : ℂ) ∂(soEvenHaarMeasure 4) = 0) ∧
     (∫ O : CompactSO 8, ((‖((LinearMap.trace ℝ (soAdjSpace 8) (soAdjGroupRep 8 O) : ℝ) : ℂ)‖ ^ 2 : ℝ) : ℂ) ∂(soEvenHaarMeasure 4) = 1) ∧
     (∫ O : CompactSO 8, soEvenClassChar 4 (soEvenChiralPosLam 4) O * star (soEvenClassChar 4 (soEvenChiralNegLam 4) O) ∂(soEvenHaarMeasure 4) = 0) ∧
     (∫ _ : CompactPSOEven 4, (1 : ℂ) ∂(psoEvenHaarMeasure 4) = 1) ∧
     (∫ q : CompactPSOEven 4, psoEvenAdjChar 4 q ∂(psoEvenHaarMeasure 4) = 0) ∧
     (∫ q : CompactPSOEven 4, ((‖psoEvenAdjChar 4 q‖ ^ 2 : ℝ) : ℂ) ∂(psoEvenHaarMeasure 4) = 1) ∧
     (∫ q : CompactPSOEven 4, psoEvenClassChar 4 (soEvenChiralPosLam 4) (soEvenChiralPosLam_dom 4) (soEvenChiralPosLam_even ⟨2, rfl⟩) q *
       star (psoEvenClassChar 4 (soEvenChiralNegLam 4) (soEvenChiralNegLam_dom 4) (soEvenChiralNegLam_even (by omega) ⟨2, rfl⟩) q) ∂(psoEvenHaarMeasure 4) = 0)) := by
  have h2 := compact_soEven_psoEven_haar_sanity (k := 2) (by omega)
  have h3 := compact_soEven_psoEven_haar_sanity (k := 3) (by omega)
  have h4 := compact_soEven_psoEven_haar_sanity (k := 4) (by omega)
  simp only [↓reduceIte, show (3 : ℕ) ≠ 2 by decide, show (4 : ℕ) ≠ 2 by decide] at h2 h3 h4
  refine ⟨⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.1, h2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2, ?_⟩,
    h3, ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2.1, h4.2.2.2.2.2.1, h4.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.1, h4.2.2.2.2.2.2.2.2, ?_⟩⟩
  · rw [compact_psoEven_haar_schur_orthogonality (k := 2) (by omega) (soEvenChiralPosLam_dom 2) (soEvenChiralNegLam_dom 2),
      if_neg (soEvenChiralPosLam_ne_neg (by omega))]
  · rw [compact_psoEven_haar_schur_orthogonality (k := 4) (by omega) (soEvenChiralPosLam_dom 4) (soEvenChiralNegLam_dom 4),
      if_neg (soEvenChiralPosLam_ne_neg (by omega))]

/-- **All-Rank Master Theorem for Compact `SO(2k)` and `PSO(2k) = SO(2k) / {±1}` (`D_k`, `k ≥ 2`)**
bundling Haar measure uniqueness, exact global character match, complex and real Haar-measure
Weyl integration formulas, and Schur character orthonormality on both `CompactSO (2 * k)` and
`CompactPSOEven k`. -/
theorem compact_soEven_haar_weyl_integration_master {k : ℕ} (hk : 2 ≤ k) :
    (∀ μ : Measure (CompactSO (2 * k)), [Measure.IsHaarMeasure μ] → [IsProbabilityMeasure μ] → μ = soEvenHaarMeasure k) ∧
    (∀ (lam : Fin k → ℤ), SOEvenDomWeight k lam → ∀ O : CompactSO (2 * k),
      soEvenClassChar k lam O = LinearMap.trace ℂ (soEvenGroupIrrepSpace k lam) (soEvenGroupIrrep k lam O)) ∧
    (∀ (f : CompactSO (2 * k) → ℂ), Continuous f → (∀ g h : CompactSO (2 * k), f (h * g * h⁻¹) = f g) →
      ∫ O : CompactSO (2 * k), f O ∂(soEvenHaarMeasure k) = soEvenWeylHaar k (fun θ => f (soEvenTorus k θ))) ∧
    (∀ (f : CompactSO (2 * k) → ℝ), Continuous f → (∀ g h : CompactSO (2 * k), f (h * g * h⁻¹) = f g) →
      ∫ O : CompactSO (2 * k), f O ∂(soEvenHaarMeasure k) = soEvenWeylHaarReal k (fun θ => f (soEvenTorus k θ))) ∧
    (∀ (lam₁ lam₂ : Fin k → ℤ), SOEvenDomWeight k lam₁ → SOEvenDomWeight k lam₂ →
      ∫ O : CompactSO (2 * k), soEvenClassChar k lam₁ O * star (soEvenClassChar k lam₂ O) ∂(soEvenHaarMeasure k) =
        if lam₁ = lam₂ then (1 : ℂ) else 0) ∧
    (∀ (lam₁ lam₂ : Fin k → ℤ), SOEvenDomWeight k lam₁ → SOEvenDomWeight k lam₂ →
      ∫ O : CompactSO (2 * k),
        LinearMap.trace ℂ (soEvenGroupIrrepSpace k lam₁) (soEvenGroupIrrep k lam₁ O) *
          star (LinearMap.trace ℂ (soEvenGroupIrrepSpace k lam₂) (soEvenGroupIrrep k lam₂ O)) ∂(soEvenHaarMeasure k) =
        if lam₁ = lam₂ then (1 : ℂ) else 0) ∧
    (soEvenCenter k = Subgroup.center (CompactSO (2 * k))) ∧
    (∀ μ : Measure (CompactPSOEven k), [Measure.IsHaarMeasure μ] → [IsProbabilityMeasure μ] → μ = psoEvenHaarMeasure k) ∧
    (∀ (f : CompactPSOEven k → ℂ), Continuous f → (∀ g q : CompactPSOEven k, f (g * q * g⁻¹) = f q) →
      ∫ q : CompactPSOEven k, f q ∂(psoEvenHaarMeasure k) = soEvenWeylHaar k (fun θ => f (soEvenToPSO k (soEvenTorus k θ)))) ∧
    (∀ (lam₁ lam₂ : Fin k → ℤ) (h₁ : SOEvenDomWeight k lam₁) (h₂ : SOEvenDomWeight k lam₂)
      (heven₁ : Even (∑ i : Fin k, lam₁ i)) (heven₂ : Even (∑ i : Fin k, lam₂ i)),
        ∫ q : CompactPSOEven k, psoEvenClassChar k lam₁ h₁ heven₁ q *
            star (psoEvenClassChar k lam₂ h₂ heven₂ q) ∂(psoEvenHaarMeasure k) =
          if lam₁ = lam₂ then (1 : ℂ) else 0) :=
  ⟨fun μ _ _ => soEvenHaarMeasure_unique k μ, fun _ hlam O => soEvenClassChar_eq_groupIrrep_trace hk hlam O,
   compact_soEven_haar_weyl_integration hk, compact_soEven_haar_weyl_integration_real hk,
   fun _ _ h₁ h₂ => compact_soEven_haar_schur_orthogonality hk h₁ h₂,
   fun _ _ h₁ h₂ => compact_soEven_haar_irrep_char_orthogonality hk h₁ h₂,
   soEvenCenter_eq_center hk, fun μ _ _ => psoEvenHaarMeasure_unique k μ,
   compact_psoEven_haar_weyl_integration hk, fun _ _ h₁ h₂ e₁ e₂ => compact_psoEven_haar_schur_orthogonality hk h₁ h₂ e₁ e₂⟩

end
end EverythingIsALie.CompactLie