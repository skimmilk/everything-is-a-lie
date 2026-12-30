/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.Lattice.GKSMonotonicity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Volume-Uniform Moment Bounds and Symmetry Covariance for 2D Lattice Ferromagnetic `φ⁴`

Establishes the volume-uniform moment bounds and lattice-automorphism covariance required for
full-sequence, shape-independent infinite-volume convergence of 2D nearest-neighbor ferromagnetic
`φ⁴` measures on `ℤ × ℤ`:

1. **Nearest-Neighbor Ferromagnetic Coupling (`nnCoupling`) and Lattice Symmetries (`latticeTrans`,
   `latticeRot90`, `latticeReflect1`):** nonnegativity, zero diagonal, symmetry, degree bound
   `∑_{j ∈ Λ} (J_{ij} + J_{ji}) ≤ 8 β`, and invariance under all `ℤ²` translations and `D₄`
   rotations/reflections.
2. **Lattice Schwinger–Dyson Integration by Parts (`phi4Lattice_sd_identity`):** derives the exact
   finite-volume Dyson–Schwinger identity
   `4 λ ⟨x_i^{2q+4}⟩_Λ + 2 a ⟨x_i^{2q+2}⟩_Λ = (2q+1) ⟨x_i^{2q}⟩_Λ + ∑_j (J_{ij}+J_{ji}) ⟨x_i^{2q+1} x_j⟩_Λ`
   for every finite subset `Λ : Finset (ℤ × ℤ)` and every `i ∈ Λ`, `q : ℕ`.
3. **Proved Volume-Uniform Moment Upper Bound (`phi4Lattice_volumeMoment_uniform_bound`):**
   for EVERY `a : ℝ`, `lam > 0`, `β ≥ 0`, and finitely supported multi-index `α : (ℤ × ℤ) → ℕ`,
   proves `∃ M, ∀ Λ ⊇ A, volumeMoment (fun _ => phi4SiteMeasure a lam) (nnCoupling β) Λ α ≤ M`
   by induction on `q` via the lattice Schwinger–Dyson identity.
4. **Finite-Volume Automorphism Covariance (`volumeMoment_map_equiv`):** for any lattice bijection
   `g : L ≃ L` preserving `J`, `volumeMoment (fun _ => ν₀) J (Λ.map g) (α ∘ g⁻¹) = volumeMoment (fun _ => ν₀) J Λ α`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Set

noncomputable section

/-! ### 1. Nearest-Neighbor Coupling, Symmetries, and Monomial Helpers -/

/-- Nearest-neighbor ferromagnetic coupling on `ℤ × ℤ` of strength `β`. -/
def nnCoupling (β : ℝ) (x y : ℤ × ℤ) : ℝ := if |x.1 - y.1| + |x.2 - y.2| = 1 then β else 0
theorem nnCoupling_nonneg {β : ℝ} (hβ : 0 ≤ β) (x y : ℤ × ℤ) : 0 ≤ nnCoupling β x y := by
  unfold nnCoupling; split_ifs <;> [exact hβ; exact le_rfl]
theorem nnCoupling_self (β : ℝ) (x : ℤ × ℤ) : nnCoupling β x x = 0 := by simp [nnCoupling]
theorem nnCoupling_symm (β : ℝ) (x y : ℤ × ℤ) : nnCoupling β x y = nnCoupling β y x := by
  unfold nnCoupling; rw [abs_sub_comm x.1 y.1, abs_sub_comm x.2 y.2]

/-- `ℤ²` translation bijection `x ↦ x + v`. -/
def latticeTrans (v : ℤ × ℤ) : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
  ⟨fun x => (x.1 + v.1, x.2 + v.2), fun x => (x.1 - v.1, x.2 - v.2),
   fun _ => Prod.ext (by dsimp; omega) (by dsimp; omega), fun _ => Prod.ext (by dsimp; omega) (by dsimp; omega)⟩
/-- `D₄` 90° counterclockwise lattice rotation `(x, y) ↦ (-y, x)`. -/
def latticeRot90 : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
  ⟨fun x => (-x.2, x.1), fun x => (x.2, -x.1),
   fun _ => Prod.ext (by simp) (by simp), fun _ => Prod.ext (by simp) (by simp)⟩
/-- `D₄` coordinate reflection `(x, y) ↦ (-x, y)`. -/
def latticeReflect1 : (ℤ × ℤ) ≃ (ℤ × ℤ) :=
  ⟨fun x => (-x.1, x.2), fun x => (-x.1, x.2),
   fun _ => Prod.ext (by dsimp; omega) rfl, fun _ => Prod.ext (by dsimp; omega) rfl⟩

private lemma monomial_single_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) (k : ℕ) (x : ι → ℝ) : monomial (Pi.single i k) x = (x i) ^ k := by
  unfold monomial
  rw [Finset.prod_eq_single i (fun j _ hji => by simp [Pi.single_eq_of_ne hji])
    (fun hi => absurd (Finset.mem_univ i) hi)]; simp

private lemma monomial_single_add_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i j : ι) (k : ℕ) (x : ι → ℝ) :
    monomial (Pi.single i k + Pi.single j 1) x = x j * (x i) ^ k := by
  rw [monomial_add, monomial_single_pow, monomial_single_one, mul_comm]

private lemma integrable_monomial_ferroMeasure {ι : Type*} [Fintype ι]
    {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)] {J : ι → ι → ℝ}
    (hν : FerroIntegrable ν J) (α : ι → ℕ) :
    Integrable (monomial α) (ferroMeasure ν J) := by
  have hne0 : ENNReal.ofReal (ferroPartition ν J)⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr (ferroPartition_pos hν))).ne'
  have hwm : Measurable (fun x : ι → ℝ => ENNReal.ofReal (ferroWeight J x)) :=
    ENNReal.measurable_ofReal.comp (measurable_ferroWeight J)
  rw [ferroMeasure, integrable_smul_measure hne0 ENNReal.ofReal_ne_top,
    integrable_withDensity_iff hwm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact (integrable_monomial_mul_ferroWeight hν α).congr (Eventually.of_forall fun x => by
    dsimp only; rw [ENNReal.toReal_ofReal (ferroWeight_pos J x).le])

private lemma nnCoupling_row_sum_le {β : ℝ} (hβ : 0 ≤ β) (Λ : Finset (ℤ × ℤ)) (i : ↥Λ) :
    ∑ j : ↥Λ, (nnCoupling β i.1 j.1 + nnCoupling β j.1 i.1) ≤ 8 * β := by
  let nbrs : Finset (ℤ × ℤ) :=
    {(i.1.1 + 1, i.1.2), (i.1.1 - 1, i.1.2), (i.1.1, i.1.2 + 1), (i.1.1, i.1.2 - 1)}
  have hsub : ∀ x : ℤ × ℤ, |i.1.1 - x.1| + |i.1.2 - x.2| = 1 → x ∈ nbrs := fun x hx => by
    have h4 : x = (i.1.1 + 1, i.1.2) ∨ x = (i.1.1 - 1, i.1.2) ∨
        x = (i.1.1, i.1.2 + 1) ∨ x = (i.1.1, i.1.2 - 1) := by
      rcases abs_cases (i.1.1 - x.1) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      rcases abs_cases (i.1.2 - x.2) with ⟨_, _⟩ | ⟨_, _⟩ <;>
      (by_cases h : i.1.1 = x.1
       · by_cases h' : i.1.2 - x.2 = 1
         · exact Or.inr (Or.inr (Or.inr (Prod.ext (by omega) (by omega))))
         · exact Or.inr (Or.inr (Or.inl (Prod.ext (by omega) (by omega))))
       · by_cases h' : i.1.1 - x.1 = 1
         · exact Or.inr (Or.inl (Prod.ext (by omega) (by omega)))
         · exact Or.inl (Prod.ext (by omega) (by omega)))
    rcases h4 with rfl | rfl | rfl | rfl <;> simp [nbrs]
  have hsum : ∑ j : ↥Λ, (nnCoupling β i.1 j.1 + nnCoupling β j.1 i.1) =
      ∑ x ∈ Λ, (2 * nnCoupling β i.1 x) := by
    rw [← Finset.sum_coe_sort Λ (fun x => 2 * nnCoupling β i.1 x)]
    exact Finset.sum_congr rfl fun j _ => by rw [nnCoupling_symm]; ring
  rw [hsum]
  calc ∑ x ∈ Λ, 2 * nnCoupling β i.1 x
      ≤ ∑ x ∈ Λ ∪ nbrs, 2 * nnCoupling β i.1 x :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ =>
          mul_nonneg (by norm_num) (nnCoupling_nonneg hβ _ _)
    _ = ∑ x ∈ nbrs, 2 * nnCoupling β i.1 x :=
        (Finset.sum_subset Finset.subset_union_right fun x _ hx => by
          unfold nnCoupling; rw [if_neg fun h => hx (hsub x h), mul_zero]).symm
    _ ≤ ∑ _x ∈ nbrs, (2 * β) := Finset.sum_le_sum fun x _ => by unfold nnCoupling; split_ifs <;> linarith
    _ = (nbrs.card : ℝ) * (2 * β) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 4 * (2 * β) := by
        have hcard : nbrs.card ≤ 4 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
              ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by linarith)
    _ = 8 * β := by ring

/-! ### 2. 1D and Multi-Site Lattice Schwinger–Dyson Integration by Parts -/

private lemma integrable_pow_exp_phi4Density (a : ℝ) {lam : ℝ} (hlam : 0 < lam) (h : ℝ) (k : ℕ) :
    Integrable (fun t : ℝ => t ^ k * Real.exp (h * t) * phi4SiteDensity a lam t) volume := by
  obtain ⟨C, hC, hk⟩ := abs_pow_le_const_mul_exp_sq zero_lt_one k
  refine ((integrable_exp_quartic_add_sq hlam (3 / 2 - a)).const_mul (C * Real.exp (h ^ 2 / 2))).mono'
    (by unfold phi4SiteDensity; fun_prop : Continuous _).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _),
    abs_of_pos (phi4SiteDensity_pos a lam t)]
  have hht : h * t ≤ h ^ 2 / 2 + t ^ 2 / 2 := by nlinarith [sq_nonneg (h - t)]
  calc |t| ^ k * Real.exp (h * t) * phi4SiteDensity a lam t
      ≤ (C * Real.exp (1 * t ^ 2)) * Real.exp (h ^ 2 / 2 + t ^ 2 / 2) * phi4SiteDensity a lam t :=
        mul_le_mul_of_nonneg_right (mul_le_mul (hk t) (Real.exp_le_exp.mpr hht)
          (Real.exp_pos _).le (mul_nonneg hC (Real.exp_pos _).le)) (phi4SiteDensity_pos a lam t).le
    _ = C * Real.exp (h ^ 2 / 2) * Real.exp (-lam * t ^ 4 + (3 / 2 - a) * t ^ 2) := by
        unfold phi4SiteDensity; rw [Real.exp_add (h ^ 2 / 2)]
        have hre : C * Real.exp (1 * t ^ 2) * (Real.exp (h ^ 2 / 2) * Real.exp (t ^ 2 / 2)) *
            Real.exp (-lam * t ^ 4 - a * t ^ 2) =
            C * Real.exp (h ^ 2 / 2) * (Real.exp (1 * t ^ 2) * Real.exp (t ^ 2 / 2) *
              Real.exp (-lam * t ^ 4 - a * t ^ 2)) := by ring
        rw [hre, ← Real.exp_add, ← Real.exp_add]; congr 2; ring

private lemma phi4_1d_ibp (a : ℝ) {lam : ℝ} (hlam : 0 < lam) (h : ℝ) (q : ℕ) :
    ∫ t : ℝ, ((2 * q + 1 : ℝ) * t ^ (2 * q) + h * t ^ (2 * q + 1) -
      2 * a * t ^ (2 * q + 2) - 4 * lam * t ^ (2 * q + 4)) * Real.exp (h * t)
      ∂(phi4SiteMeasure a lam) = 0 := by
  rw [integral_phi4SiteMeasure_eq a hlam]
  suffices h0 : ∫ t : ℝ, phi4SiteDensity a lam t * (((2 * q + 1 : ℝ) * t ^ (2 * q) +
      h * t ^ (2 * q + 1) - 2 * a * t ^ (2 * q + 2) - 4 * lam * t ^ (2 * q + 4)) * Real.exp (h * t)) = 0 by
    rw [h0, mul_zero]
  let F : ℝ → ℝ := fun t => t ^ (2 * q + 1) * Real.exp (h * t) * phi4SiteDensity a lam t
  let F' : ℝ → ℝ := fun t => phi4SiteDensity a lam t * (((2 * q + 1 : ℝ) * t ^ (2 * q) +
      h * t ^ (2 * q + 1) - 2 * a * t ^ (2 * q + 2) - 4 * lam * t ^ (2 * q + 4)) * Real.exp (h * t))
  have hderiv : ∀ t : ℝ, HasDerivAt F (F' t) t := fun t => by
    have hF_eq : F = fun s => s ^ (2 * q + 1) * Real.exp (h * s - lam * s ^ 4 - a * s ^ 2) :=
      funext fun s => by dsimp only [F, phi4SiteDensity]; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [hF_eq]
    have hp : HasDerivAt (fun s : ℝ => s ^ (2 * q + 1)) (((2 * q + 1 : ℕ) : ℝ) * t ^ (2 * q)) t := by
      simpa using hasDerivAt_pow (2 * q + 1) t
    have he_in : HasDerivAt (fun s : ℝ => h * s - lam * s ^ 4 - a * s ^ 2) (h - 4 * lam * t ^ 3 - 2 * a * t) t :=
      (((by simpa using (hasDerivAt_id t).const_mul h : HasDerivAt (fun s : ℝ => h * s) h t).sub
        (by simpa [mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_pow 4 t).const_mul lam :
          HasDerivAt (fun s : ℝ => lam * s ^ 4) (4 * lam * t ^ 3) t)).sub
        (by simpa [mul_comm, mul_left_comm, mul_assoc] using (hasDerivAt_pow 2 t).const_mul a :
          HasDerivAt (fun s : ℝ => a * s ^ 2) (2 * a * t) t))
    refine (hp.mul he_in.exp).congr_deriv ?_
    dsimp only [F', phi4SiteDensity]
    rw [show Real.exp (h * t - lam * t ^ 4 - a * t ^ 2) =
      Real.exp (h * t) * Real.exp (-lam * t ^ 4 - a * t ^ 2) by rw [← Real.exp_add]; congr 1; ring]
    push_cast; ring
  have hF'_int : Integrable F' volume :=
    (((((integrable_pow_exp_phi4Density a hlam h (2 * q)).const_mul (2 * q + 1 : ℝ)).add
      ((integrable_pow_exp_phi4Density a hlam h (2 * q + 1)).const_mul h)).sub
      ((integrable_pow_exp_phi4Density a hlam h (2 * q + 2)).const_mul (2 * a))).sub
      ((integrable_pow_exp_phi4Density a hlam h (2 * q + 4)).const_mul (4 * lam))).congr
      (Eventually.of_forall fun t => by dsimp only [F', Pi.add_apply, Pi.sub_apply]; ring)
  exact integral_eq_zero_of_hasDerivAt_of_integrable hderiv hF'_int
    (integrable_pow_exp_phi4Density a hlam h (2 * q + 1))

private lemma phi4Lattice_sd_identity (a : ℝ) {lam : ℝ} (hlam : 0 < lam) {β : ℝ}
    (Λ : Finset (ℤ × ℤ)) (i : ↥Λ) (q : ℕ) :
    let ν := fun _ : ℤ × ℤ => phi4SiteMeasure a lam
    4 * lam * volumeMoment ν (nnCoupling β) Λ (Pi.single i.1 (2 * q + 4)) +
      2 * a * volumeMoment ν (nnCoupling β) Λ (Pi.single i.1 (2 * q + 2)) =
      (2 * q + 1 : ℝ) * volumeMoment ν (nnCoupling β) Λ (Pi.single i.1 (2 * q)) +
        ∑ j : ↥Λ, (nnCoupling β i.1 j.1 + nnCoupling β j.1 i.1) *
          volumeMoment ν (nnCoupling β) Λ (Pi.single i.1 (2 * q + 1) + Pi.single j.1 1) := by
  classical
  intro ν
  have : IsProbabilityMeasure (phi4SiteMeasure a lam) := isProbabilityMeasure_phi4SiteMeasure a hlam
  let JΛ : ↥Λ → ↥Λ → ℝ := fun u v => nnCoupling β u.1 v.1
  have hν_int : FerroIntegrable (fun _ : ↥Λ => phi4SiteMeasure a lam) JΛ :=
    ferroIntegrable_phi4 (fun _ => a) (fun _ => lam) (fun _ => hlam) JΛ
  let G : (↥Λ → ℝ) → ℝ := fun x =>
    ((2 * q + 1 : ℝ) * (x i) ^ (2 * q) + (∑ j : ↥Λ, (JΛ i j + JΛ j i) * x j) * (x i) ^ (2 * q + 1) -
      2 * a * (x i) ^ (2 * q + 2) - 4 * lam * (x i) ^ (2 * q + 4)) * ferroWeight JΛ x
  have hi_m : ∀ k : ℕ, Integrable (fun x : ↥Λ → ℝ => (x i) ^ k * ferroWeight JΛ x)
      (Measure.pi fun _ : ↥Λ => phi4SiteMeasure a lam) := fun k =>
    (integrable_monomial_mul_ferroWeight hν_int (Pi.single i k)).congr
      (Eventually.of_forall fun x => by dsimp only; rw [monomial_single_pow])
  have hi_j : ∀ j : ↥Λ, Integrable (fun x : ↥Λ → ℝ => x j * (x i) ^ (2 * q + 1) * ferroWeight JΛ x)
      (Measure.pi fun _ : ↥Λ => phi4SiteMeasure a lam) := fun j =>
    (integrable_monomial_mul_ferroWeight hν_int (Pi.single i (2 * q + 1) + Pi.single j 1)).congr
      (Eventually.of_forall fun x => by dsimp only; rw [monomial_single_add_one])
  have hG0 : ∫ x : ↥Λ → ℝ, G x ∂(Measure.pi fun _ : ↥Λ => phi4SiteMeasure a lam) = 0 := by
    let p : ↥Λ → Prop := fun u => u = i
    let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ↥Λ => ℝ) p
    have hmp1 := measurePreserving_piEquivPiSubtypeProd (fun _ : ↥Λ => phi4SiteMeasure a lam) p
    let eOne : Subtype p ≃ Unit := ⟨fun _ => (), fun _ => ⟨i, rfl⟩, fun u => Subtype.ext u.2.symm, fun () => rfl⟩
    let eR : (Subtype p → ℝ) ≃ᵐ ℝ :=
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eOne).trans (MeasurableEquiv.funUnique Unit ℝ)
    have hmpR : MeasurePreserving eR (Measure.pi fun _ : Subtype p => phi4SiteMeasure a lam)
        (phi4SiteMeasure a lam) := by
      have h1 := measurePreserving_piCongrLeft (fun _ : Unit => phi4SiteMeasure a lam) eOne
      have hmp_u : MeasurePreserving (MeasurableEquiv.funUnique Unit ℝ)
          (Measure.pi fun _ : Unit => phi4SiteMeasure a lam) (phi4SiteMeasure a lam) := by
        refine ⟨(MeasurableEquiv.funUnique Unit ℝ).measurable, ?_⟩
        ext s hs
        rw [Measure.map_apply (MeasurableEquiv.funUnique Unit ℝ).measurable hs]
        have hpre : (MeasurableEquiv.funUnique Unit ℝ) ⁻¹' s = Set.univ.pi (fun _ : Unit => s) := by
          ext f; simp only [mem_preimage, MeasurableEquiv.funUnique_apply, mem_univ_pi]
          exact ⟨fun h _ => h, fun h => h ()⟩
        rw [hpre, Measure.pi_pi]; simp
      exact hmp_u.comp h1
    let eFull := eSplit.trans (eR.prodCongr (MeasurableEquiv.refl _))
    have hmpFull : MeasurePreserving eFull (Measure.pi fun _ : ↥Λ => phi4SiteMeasure a lam)
        ((phi4SiteMeasure a lam).prod (Measure.pi fun _ : {u : ↥Λ // ¬p u} => phi4SiteMeasure a lam)) := by
      have hmp1' : MeasurePreserving eSplit (Measure.pi fun _ : ↥Λ => phi4SiteMeasure a lam)
          ((Measure.pi fun _ : Subtype p => phi4SiteMeasure a lam).prod
            (Measure.pi fun _ : {u : ↥Λ // ¬p u} => phi4SiteMeasure a lam)) := by
        convert hmp1 using 2; congr!
      exact (hmpR.prod (MeasurePreserving.id _)).comp hmp1'
    rw [← hmpFull.symm.integral_comp']
    have hG_int : Integrable (fun z => G (eFull.symm z))
        ((phi4SiteMeasure a lam).prod (Measure.pi fun _ : {u : ↥Λ // ¬p u} => phi4SiteMeasure a lam)) := by
      change Integrable (G ∘ eFull.symm) _
      refine (hmpFull.symm.integrable_comp_emb eFull.symm.measurableEmbedding).mpr ?_
      have hsum_int : Integrable (fun x : ↥Λ → ℝ =>
          (∑ j : ↥Λ, (JΛ i j + JΛ j i) * x j) * (x i) ^ (2 * q + 1) * ferroWeight JΛ x)
          (Measure.pi fun _ : ↥Λ => phi4SiteMeasure a lam) :=
        (integrable_finsetSum Finset.univ fun j _ => (hi_j j).const_mul (JΛ i j + JΛ j i)).congr
          (Eventually.of_forall fun x => by
            dsimp only [Finset.sum_apply]; rw [Finset.sum_mul, Finset.sum_mul]
            exact Finset.sum_congr rfl fun j _ => by ring)
      exact (((((hi_m (2 * q)).const_mul (2 * q + 1 : ℝ)).add hsum_int).sub
        ((hi_m (2 * q + 2)).const_mul (2 * a))).sub ((hi_m (2 * q + 4)).const_mul (4 * lam))).congr
        (Eventually.of_forall fun x => by dsimp only [G, Pi.add_apply, Pi.sub_apply]; ring)
    rw [integral_prod_symm _ hG_int]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    let h_y : ℝ := ∑ j : {u : ↥Λ // ¬p u}, (JΛ i j.1 + JΛ j.1 i) * y j
    let E_y : ℝ := ∑ u : {u : ↥Λ // ¬p u}, ∑ v : {u : ↥Λ // ¬p u}, JΛ u.1 v.1 * y u * y v
    have hsplit_pt : ∀ t : ℝ, G (eFull.symm (t, y)) =
        Real.exp E_y * (((2 * q + 1 : ℝ) * t ^ (2 * q) + h_y * t ^ (2 * q + 1) -
          2 * a * t ^ (2 * q + 2) - 4 * lam * t ^ (2 * q + 4)) * Real.exp (h_y * t)) := fun t => by
      let x := eFull.symm (t, y)
      have hxi : x i = t := by
        change (eSplit.symm (eR.symm t, y)) i = t
        simp [eSplit, eR, eOne, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply,
          MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, p]
      have hxne : ∀ u : ↥Λ, (hu : ¬p u) → x u = y ⟨u, hu⟩ := fun u hu => by
        change (eSplit.symm (eR.symm t, y)) u = y ⟨u, hu⟩
        simp [eSplit, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply, hu]
      have hfilt : ∀ (f : ↥Λ → ℝ), ∑ u ∈ Finset.univ.filter (fun u => ¬p u), f u =
          ∑ u : {u : ↥Λ // ¬p u}, f u.1 := fun f =>
        Finset.sum_subtype (Finset.univ.filter fun u => ¬p u) (fun _ => by simp) f
      have hH : ∑ j : ↥Λ, (JΛ i j + JΛ j i) * x j = h_y := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p]
        have h1 : ∑ j ∈ Finset.univ.filter p, (JΛ i j + JΛ j i) * x j = 0 :=
          Finset.sum_eq_zero fun j hj => by
            have hji : j = i := (Finset.mem_filter.mp hj).2; subst hji; simp [JΛ, nnCoupling_self]
        rw [h1, zero_add, hfilt]
        exact Finset.sum_congr rfl fun j _ => by rw [hxne j.1 j.2]
      have hE : pairEnergy JΛ x = h_y * t + E_y := by
        unfold pairEnergy
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p]
        have hrow : ∑ u ∈ Finset.univ.filter p, ∑ v : ↥Λ, JΛ u v * x u * x v =
            ∑ v : {u : ↥Λ // ¬p u}, JΛ i v.1 * t * y v := by
          rw [Finset.filter_eq' Finset.univ i, if_pos (Finset.mem_univ i), Finset.sum_singleton, hxi,
            ← Finset.sum_filter_add_sum_filter_not Finset.univ p]
          have h0 : ∑ v ∈ Finset.univ.filter p, JΛ i v * t * x v = 0 :=
            Finset.sum_eq_zero fun v hv => by
              have hvi : v = i := (Finset.mem_filter.mp hv).2; subst hvi; simp [JΛ, nnCoupling_self]
          rw [h0, zero_add, hfilt]
          exact Finset.sum_congr rfl fun v _ => by rw [hxne v.1 v.2]
        have hrest : ∑ u ∈ Finset.univ.filter (fun u => ¬p u), ∑ v : ↥Λ, JΛ u v * x u * x v =
            (∑ u : {u : ↥Λ // ¬p u}, JΛ u.1 i * y u * t) + E_y := by
          rw [hfilt]; dsimp only [E_y]; rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ p]
          congr 1
          · rw [Finset.filter_eq' Finset.univ i, if_pos (Finset.mem_univ i), Finset.sum_singleton, hxi, hxne u.1 u.2]
          · rw [hfilt]; exact Finset.sum_congr rfl fun v _ => by rw [hxne u.1 u.2, hxne v.1 v.2]
        rw [hrow, hrest]; dsimp only [h_y]; rw [Finset.sum_mul, ← add_assoc, ← Finset.sum_add_distrib]
        congr 1; exact Finset.sum_congr rfl fun v _ => by ring
      change ((2 * q + 1 : ℝ) * (x i) ^ (2 * q) + (∑ j : ↥Λ, (JΛ i j + JΛ j i) * x j) * (x i) ^ (2 * q + 1) -
        2 * a * (x i) ^ (2 * q + 2) - 4 * lam * (x i) ^ (2 * q + 4)) * Real.exp (pairEnergy JΛ x) = _
      rw [hxi, hH, hE, Real.exp_add]; ring
    simp_rw [hsplit_pt, integral_const_mul, phi4_1d_ibp a hlam h_y q, mul_zero]; rfl
  have hmom_pow : ∀ k : ℕ, volumeMoment ν (nnCoupling β) Λ (Pi.single i.1 k) =
      (ferroPartition (fun _ : ↥Λ => phi4SiteMeasure a lam) JΛ)⁻¹ *
        ∫ x : ↥Λ → ℝ, (x i) ^ k * ferroWeight JΛ x ∂(Measure.pi fun _ : ↥Λ => phi4SiteMeasure a lam) := fun k => by
    rw [volumeMoment, ferroMoment, integral_ferroMeasure_eq hν_int]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have harg : (fun u : ↥Λ => (Pi.single i.1 k : (ℤ × ℤ) → ℕ) u.1) = Pi.single i k :=
      funext fun u => by simp [Pi.single_apply]
    dsimp only; rw [harg, monomial_single_pow]
  have hmom_pair : ∀ j : ↥Λ, volumeMoment ν (nnCoupling β) Λ (Pi.single i.1 (2 * q + 1) + Pi.single j.1 1) =
      (ferroPartition (fun _ : ↥Λ => phi4SiteMeasure a lam) JΛ)⁻¹ *
        ∫ x : ↥Λ → ℝ, x j * (x i) ^ (2 * q + 1) * ferroWeight JΛ x ∂(Measure.pi fun _ : ↥Λ => phi4SiteMeasure a lam) := fun j => by
    rw [volumeMoment, ferroMoment, integral_ferroMeasure_eq hν_int]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have harg : (fun u : ↥Λ => ((Pi.single i.1 (2 * q + 1) + Pi.single j.1 1 : (ℤ × ℤ) → ℕ) u.1)) =
        Pi.single i (2 * q + 1) + Pi.single j 1 :=
      funext fun u => by simp [Pi.add_apply, Pi.single_apply]
    dsimp only; rw [harg, monomial_single_add_one]
  have hG_expand : ∫ x : ↥Λ → ℝ, G x ∂(Measure.pi fun _ : ↥Λ => phi4SiteMeasure a lam) =
      (2 * q + 1 : ℝ) * (∫ x, (x i) ^ (2 * q) * ferroWeight JΛ x ∂(Measure.pi fun _ : ↥Λ => phi4SiteMeasure a lam)) +
      (∑ j : ↥Λ, (JΛ i j + JΛ j i) * ∫ x, x j * (x i) ^ (2 * q + 1) * ferroWeight JΛ x ∂(Measure.pi fun _ : ↥Λ => phi4SiteMeasure a lam)) -
      2 * a * (∫ x, (x i) ^ (2 * q + 2) * ferroWeight JΛ x ∂(Measure.pi fun _ : ↥Λ => phi4SiteMeasure a lam)) -
      4 * lam * (∫ x, (x i) ^ (2 * q + 4) * ferroWeight JΛ x ∂(Measure.pi fun _ : ↥Λ => phi4SiteMeasure a lam)) := by
    have hsi := integrable_finsetSum Finset.univ fun j _ => (hi_j j).const_mul (JΛ i j + JΛ j i)
    have ha1 : Integrable (fun x : ↥Λ → ℝ => (2 * q + 1 : ℝ) * ((x i) ^ (2 * q) * ferroWeight JΛ x) +
        ∑ j : ↥Λ, (JΛ i j + JΛ j i) * (x j * (x i) ^ (2 * q + 1) * ferroWeight JΛ x))
        (Measure.pi fun _ : ↥Λ => phi4SiteMeasure a lam) := ((hi_m (2 * q)).const_mul _).add hsi
    have ha2 : Integrable (fun x : ↥Λ → ℝ => ((2 * q + 1 : ℝ) * ((x i) ^ (2 * q) * ferroWeight JΛ x) +
        ∑ j : ↥Λ, (JΛ i j + JΛ j i) * (x j * (x i) ^ (2 * q + 1) * ferroWeight JΛ x)) -
        2 * a * ((x i) ^ (2 * q + 2) * ferroWeight JΛ x))
        (Measure.pi fun _ : ↥Λ => phi4SiteMeasure a lam) := ha1.sub ((hi_m (2 * q + 2)).const_mul _)
    have hrew : G = fun x => (((2 * q + 1 : ℝ) * ((x i) ^ (2 * q) * ferroWeight JΛ x) +
        ∑ j : ↥Λ, (JΛ i j + JΛ j i) * (x j * (x i) ^ (2 * q + 1) * ferroWeight JΛ x)) -
        2 * a * ((x i) ^ (2 * q + 2) * ferroWeight JΛ x)) - 4 * lam * ((x i) ^ (2 * q + 4) * ferroWeight JΛ x) :=
      funext fun x => by
        dsimp only [G]; rw [sub_mul, sub_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
        have : ∑ j : ↥Λ, (JΛ i j + JΛ j i) * x j * (x i) ^ (2 * q + 1) * ferroWeight JΛ x =
            ∑ j : ↥Λ, (JΛ i j + JΛ j i) * (x j * (x i) ^ (2 * q + 1) * ferroWeight JΛ x) :=
          Finset.sum_congr rfl fun j _ => by ring
        rw [this]; ring
    rw [hrew]; dsimp only
    rw [integral_sub ha2 ((hi_m (2 * q + 4)).const_mul _), integral_sub ha1 ((hi_m (2 * q + 2)).const_mul _),
      integral_add ((hi_m (2 * q)).const_mul _) hsi, integral_finsetSum Finset.univ fun j _ => (hi_j j).const_mul _]
    simp_rw [integral_const_mul]
  have hdiv := congrArg ((ferroPartition (fun _ : ↥Λ => phi4SiteMeasure a lam) JΛ)⁻¹ * ·) hG0
  rw [mul_zero, hG_expand, mul_sub, mul_sub, mul_add, Finset.mul_sum] at hdiv
  rw [hmom_pow (2 * q + 4), hmom_pow (2 * q + 2), hmom_pow (2 * q)]
  simp_rw [hmom_pair, JΛ]
  rw [Finset.sum_congr rfl fun j _ => (by ring :
    (ferroPartition (fun _ : ↥Λ => phi4SiteMeasure a lam) JΛ)⁻¹ * ((nnCoupling β i.1 j.1 + nnCoupling β j.1 i.1) *
      ∫ x, x j * (x i) ^ (2 * q + 1) * ferroWeight JΛ x ∂(Measure.pi fun _ : ↥Λ => phi4SiteMeasure a lam)) =
    (nnCoupling β i.1 j.1 + nnCoupling β j.1 i.1) * ((ferroPartition (fun _ : ↥Λ => phi4SiteMeasure a lam) JΛ)⁻¹ *
      ∫ x, x j * (x i) ^ (2 * q + 1) * ferroWeight JΛ x ∂(Measure.pi fun _ : ↥Λ => phi4SiteMeasure a lam)))] at hdiv
  linarith

/-! ### 3. Proved Volume-Uniform Moment Upper Bound (`phi4Lattice_volumeMoment_uniform_bound`) -/

/-- **Proved Volume-Uniform Moment Upper Bound for 2D Lattice Ferromagnetic `φ⁴`:**
for EVERY `a : ℝ`, `lam > 0`, `β ≥ 0`, and finitely supported `α : (ℤ × ℤ) → ℕ`, there exists a
volume-independent constant `M` bounding `volumeMoment (fun _ => phi4SiteMeasure a lam) (nnCoupling β) Λ α`
uniformly over all finite `Λ ⊇ A`. -/
theorem phi4Lattice_volumeMoment_uniform_bound (a : ℝ) {lam : ℝ} (hlam : 0 < lam)
    {β : ℝ} (hβ : 0 ≤ β) {A : Finset (ℤ × ℤ)} {α : (ℤ × ℤ) → ℕ} (hα : ∀ x ∉ A, α x = 0) :
    ∃ M : ℝ, ∀ Λ : Finset (ℤ × ℤ), A ⊆ Λ →
      volumeMoment (fun _ => phi4SiteMeasure a lam) (nnCoupling β) Λ α ≤ M := by
  classical
  have : IsProbabilityMeasure (phi4SiteMeasure a lam) := isProbabilityMeasure_phi4SiteMeasure a hlam
  let ν : (ℤ × ℤ) → Measure ℝ := fun _ => phi4SiteMeasure a lam
  have hmom_single : ∀ (Λ : Finset (ℤ × ℤ)) (u : ↥Λ) (k : ℕ),
      volumeMoment ν (nnCoupling β) Λ (Pi.single u.1 k) =
        ∫ x : ↥Λ → ℝ, (x u) ^ k ∂(ferroMeasure (fun _ : ↥Λ => phi4SiteMeasure a lam) (fun v w : ↥Λ => nnCoupling β v.1 w.1)) :=
    fun Λ u k => by
      unfold volumeMoment ferroMoment; congr 1; funext x
      have harg : (fun v : ↥Λ => (Pi.single u.1 k : (ℤ × ℤ) → ℕ) v.1) = Pi.single u k :=
        funext fun v => by simp [Pi.single_apply]
      rw [harg, monomial_single_pow]
  have heven : ∀ p : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ (Λ : Finset (ℤ × ℤ)) (i : ↥Λ),
      volumeMoment ν (nnCoupling β) Λ (Pi.single i.1 (2 * p)) ≤ B := by
    intro p; induction p with
    | zero =>
      refine ⟨1, zero_le_one, fun Λ i => ?_⟩
      have hν_int := ferroIntegrable_phi4 (fun _ : ↥Λ => a) (fun _ => lam) (fun _ => hlam) (fun u v => nnCoupling β u.1 v.1)
      have := isProbabilityMeasure_ferroMeasure hν_int
      rw [hmom_single]; simp [probReal_univ]
    | succ q ih =>
      obtain ⟨Bq, hBq_nn, hBq⟩ := ih
      let C : ℝ := 2 * |a| + 16 * β
      have hC : 0 ≤ C := by positivity
      let R : ℝ := Real.sqrt ((C + 2 * lam) / (2 * lam))
      have hR2 : R ^ 2 = (C + 2 * lam) / (2 * lam) := Real.sq_sqrt (by positivity)
      have h4R2 : 4 * lam * R ^ 2 = 2 * C + 4 * lam := by rw [hR2]; field_simp [hlam.ne']; ring
      refine ⟨((2 * q + 1 : ℝ) * Bq + 4 * lam * R ^ (2 * q + 4)) / (4 * lam), by positivity, fun Λ i => ?_⟩
      obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image (Finset.univ : Finset ↥Λ)
        (fun u : ↥Λ => volumeMoment ν (nnCoupling β) Λ (Pi.single u.1 (2 * q + 2))) ⟨i, Finset.mem_univ i⟩
      let S : ℝ := volumeMoment ν (nnCoupling β) Λ (Pi.single i₀.1 (2 * q + 2))
      let JΛ : ↥Λ → ↥Λ → ℝ := fun u v => nnCoupling β u.1 v.1
      let μΛ := ferroMeasure (fun _ : ↥Λ => phi4SiteMeasure a lam) JΛ
      have hν_int : FerroIntegrable (fun _ : ↥Λ => phi4SiteMeasure a lam) JΛ :=
        ferroIntegrable_phi4 (fun _ => a) (fun _ => lam) (fun _ => hlam) JΛ
      have : IsProbabilityMeasure μΛ := isProbabilityMeasure_ferroMeasure hν_int
      have hS_nn : 0 ≤ S := gks1_nonneg (fun _ => phi4SiteMeasure_even a hlam) (fun _ _ => nnCoupling_nonneg hβ _ _) hν_int _
      have hint_u : ∀ (u : ↥Λ) (k : ℕ), Integrable (fun x : ↥Λ → ℝ => (x u) ^ k) μΛ := fun u k =>
        (integrable_monomial_ferroMeasure hν_int (Pi.single u k)).congr
          (Eventually.of_forall fun x => by rw [monomial_single_pow])
      have hR2_S : R ^ 2 * S ≤ volumeMoment ν (nnCoupling β) Λ (Pi.single i₀.1 (2 * q + 4)) + R ^ (2 * q + 4) := by
        have hpt : ∀ x : ↥Λ → ℝ, R ^ 2 * (x i₀) ^ (2 * q + 2) ≤ (x i₀) ^ (2 * q + 4) + R ^ (2 * q + 4) := fun x => by
          by_cases hx : (x i₀) ^ 2 ≤ R ^ 2
          · have h1 : (x i₀) ^ (2 * q + 2) ≤ R ^ (2 * q + 2) := by
              rw [show 2 * q + 2 = 2 * (q + 1) by omega, pow_mul, pow_mul]
              exact pow_le_pow_left₀ (sq_nonneg _) hx (q + 1)
            have h3 : R ^ 2 * R ^ (2 * q + 2) = R ^ (2 * q + 4) := by rw [← pow_add]; congr 1; omega
            have h4 : 0 ≤ (x i₀) ^ (2 * q + 4) := by rw [show 2 * q + 4 = 2 * (q + 2) by omega, pow_mul]; positivity
            nlinarith [sq_nonneg R]
          · push Not at hx
            have h1 : R ^ 2 * (x i₀) ^ (2 * q + 2) ≤ (x i₀) ^ 2 * (x i₀) ^ (2 * q + 2) :=
              mul_le_mul_of_nonneg_right hx.le (by rw [show 2 * q + 2 = 2 * (q + 1) by omega, pow_mul]; positivity)
            have h2 : (x i₀) ^ 2 * (x i₀) ^ (2 * q + 2) = (x i₀) ^ (2 * q + 4) := by rw [← pow_add]; congr 1; omega
            have h3 : 0 ≤ R ^ (2 * q + 4) := by rw [show 2 * q + 4 = 2 * (q + 2) by omega, pow_mul]; positivity
            linarith
        dsimp only [S]; rw [hmom_single Λ i₀ (2 * q + 2), hmom_single Λ i₀ (2 * q + 4), ← integral_const_mul]
        have hin := integral_mono ((hint_u i₀ (2 * q + 2)).const_mul (R ^ 2))
          ((hint_u i₀ (2 * q + 4)).add (integrable_const (R ^ (2 * q + 4)))) hpt
        have hadd := integral_add (hint_u i₀ (2 * q + 4)) (integrable_const (R ^ (2 * q + 4)))
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hadd
        exact hin.trans_eq hadd
      have hpair_le : ∀ j : ↥Λ, volumeMoment ν (nnCoupling β) Λ (Pi.single i₀.1 (2 * q + 1) + Pi.single j.1 1) ≤ 2 * S := fun j => by
        have hpt : ∀ x : ↥Λ → ℝ, x j * (x i₀) ^ (2 * q + 1) ≤ (x i₀) ^ (2 * q + 2) + (x j) ^ (2 * q + 2) := fun x => by
          have habs : x j * (x i₀) ^ (2 * q + 1) ≤ |x j| * |x i₀| ^ (2 * q + 1) := by
            rw [← abs_pow, ← abs_mul]; exact le_abs_self _
          have hev : ∀ u : ℝ, |u| ^ (2 * q + 2) = u ^ (2 * q + 2) := fun u => by
            rw [show 2 * q + 2 = 2 * (q + 1) by omega, pow_mul, pow_mul, sq_abs]
          rcases le_total |x j| |x i₀| with h | h
          · have h1 : |x j| * |x i₀| ^ (2 * q + 1) ≤ (x i₀) ^ (2 * q + 2) := by
              rw [← hev, show 2 * q + 2 = (2 * q + 1) + 1 by omega, pow_succ' |x i₀| (2 * q + 1)]
              exact mul_le_mul_of_nonneg_right h (pow_nonneg (abs_nonneg _) _)
            have h2 : 0 ≤ (x j) ^ (2 * q + 2) := by rw [show 2 * q + 2 = 2 * (q + 1) by omega, pow_mul]; positivity
            linarith
          · have h1 : |x j| * |x i₀| ^ (2 * q + 1) ≤ (x j) ^ (2 * q + 2) := by
              rw [← hev, show 2 * q + 2 = (2 * q + 1) + 1 by omega, pow_succ' |x j| (2 * q + 1)]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h _) (abs_nonneg _)
            have h2 : 0 ≤ (x i₀) ^ (2 * q + 2) := by rw [show 2 * q + 2 = 2 * (q + 1) by omega, pow_mul]; positivity
            linarith
        have hL : volumeMoment ν (nnCoupling β) Λ (Pi.single i₀.1 (2 * q + 1) + Pi.single j.1 1) =
            ∫ x : ↥Λ → ℝ, x j * (x i₀) ^ (2 * q + 1) ∂μΛ := by
          unfold volumeMoment ferroMoment; congr 1; funext x
          have harg : (fun u : ↥Λ => ((Pi.single i₀.1 (2 * q + 1) + Pi.single j.1 1 : (ℤ × ℤ) → ℕ) u.1)) =
              Pi.single i₀ (2 * q + 1) + Pi.single j 1 :=
            funext fun u => by simp [Pi.add_apply, Pi.single_apply]
          rw [harg, monomial_single_add_one]
        have hint_p : Integrable (fun x : ↥Λ → ℝ => x j * (x i₀) ^ (2 * q + 1)) μΛ :=
          (integrable_monomial_ferroMeasure hν_int (Pi.single i₀ (2 * q + 1) + Pi.single j 1)).congr
            (Eventually.of_forall fun x => by rw [monomial_single_add_one])
        rw [hL]
        have hin := integral_mono hint_p ((hint_u i₀ (2 * q + 2)).add (hint_u j (2 * q + 2))) hpt
        have hadd := integral_add (hint_u i₀ (2 * q + 2)) (hint_u j (2 * q + 2))
        rw [← hmom_single Λ i₀ (2 * q + 2), ← hmom_single Λ j (2 * q + 2)] at hadd
        linarith [hin.trans_eq hadd, hi₀ j (Finset.mem_univ j)]
      have hsum_le : ∑ j : ↥Λ, (nnCoupling β i₀.1 j.1 + nnCoupling β j.1 i₀.1) *
          volumeMoment ν (nnCoupling β) Λ (Pi.single i₀.1 (2 * q + 1) + Pi.single j.1 1) ≤ 16 * β * S := by
        calc _ ≤ (∑ j : ↥Λ, (nnCoupling β i₀.1 j.1 + nnCoupling β j.1 i₀.1)) * (2 * S) := by
              rw [Finset.sum_mul]; exact Finset.sum_le_sum fun j _ =>
                mul_le_mul_of_nonneg_left (hpair_le j) (add_nonneg (nnCoupling_nonneg hβ _ _) (nnCoupling_nonneg hβ _ _))
          _ ≤ (8 * β) * (2 * S) := mul_le_mul_of_nonneg_right (nnCoupling_row_sum_le hβ Λ i₀) (by linarith)
          _ = 16 * β * S := by ring
      have hsd := phi4Lattice_sd_identity a hlam (β := β) Λ i₀ q
      have h4_le : 4 * lam * volumeMoment ν (nnCoupling β) Λ (Pi.single i₀.1 (2 * q + 4)) ≤
          (2 * q + 1 : ℝ) * Bq + C * S := by
        have hq0 := mul_le_mul_of_nonneg_left (hBq Λ i₀) (by positivity : (0 : ℝ) ≤ 2 * q + 1)
        have ha_le : -(2 * a * S) ≤ 2 * |a| * S := by nlinarith [neg_le_abs a]
        dsimp only [S, C] at hsd hsum_le ha_le ⊢; linarith
      have hcomb : (2 * C + 4 * lam) * S ≤ (2 * q + 1 : ℝ) * Bq + C * S + 4 * lam * R ^ (2 * q + 4) := by
        calc (2 * C + 4 * lam) * S = 4 * lam * (R ^ 2 * S) := by rw [← mul_assoc, h4R2]
          _ ≤ 4 * lam * (volumeMoment ν (nnCoupling β) Λ (Pi.single i₀.1 (2 * q + 4)) + R ^ (2 * q + 4)) :=
              mul_le_mul_of_nonneg_left hR2_S (by positivity)
          _ ≤ (2 * q + 1 : ℝ) * Bq + C * S + 4 * lam * R ^ (2 * q + 4) := by linarith
      refine (hi₀ i (Finset.mem_univ i)).trans ?_
      rw [le_div_iff₀ (by positivity : 0 < 4 * lam)]
      nlinarith [mul_nonneg hC hS_nn]
  let N : ℕ := ∑ u ∈ A, α u
  obtain ⟨BN, _, hBN⟩ := heven N
  refine ⟨1 + (A.card : ℝ) * (1 + BN), fun Λ hAΛ => ?_⟩
  let JΛ : ↥Λ → ↥Λ → ℝ := fun u v => nnCoupling β u.1 v.1
  let μΛ := ferroMeasure (fun _ : ↥Λ => phi4SiteMeasure a lam) JΛ
  have hν_int : FerroIntegrable (fun _ : ↥Λ => phi4SiteMeasure a lam) JΛ :=
    ferroIntegrable_phi4 (fun _ => a) (fun _ => lam) (fun _ => hlam) JΛ
  have : IsProbabilityMeasure μΛ := isProbabilityMeasure_ferroMeasure hν_int
  have hpt : ∀ x : ↥Λ → ℝ, monomial (fun u : ↥Λ => α u.1) x ≤
      1 + ∑ u ∈ A.attach, (1 + (x ⟨u.1, hAΛ u.2⟩) ^ (2 * N)) := fun x => by
    by_cases hAne : A.Nonempty
    · obtain ⟨u₀, _, hmax⟩ := Finset.exists_max_image A.attach (fun u => |x ⟨u.1, hAΛ u.2⟩|)
        (Finset.attach_nonempty_iff.mpr hAne)
      have hprod_eq : monomial (fun u : ↥Λ => α u.1) x = ∏ u ∈ A.attach, (x ⟨u.1, hAΛ u.2⟩) ^ (α u.1) := by
        unfold monomial
        let g : (ℤ × ℤ) → ℝ := fun z => if hz : z ∈ Λ then (x ⟨z, hz⟩) ^ (α z) else 1
        calc ∏ u : ↥Λ, (x u) ^ (α u.1) = ∏ z ∈ Λ, g z := by
              rw [← Finset.prod_coe_sort Λ g]; exact Finset.prod_congr rfl fun u _ => by simp [g, u.2]
          _ = ∏ z ∈ A, g z := (Finset.prod_subset hAΛ fun z _ hz => by simp [g, hα z hz]).symm
          _ = ∏ u ∈ A.attach, (x ⟨u.1, hAΛ u.2⟩) ^ (α u.1) := by
              rw [← Finset.prod_attach A g]; exact Finset.prod_congr rfl fun u _ => by simp [g, hAΛ u.2]
      rw [hprod_eq]
      have habs_le : ∏ u ∈ A.attach, (x ⟨u.1, hAΛ u.2⟩) ^ (α u.1) ≤ |x ⟨u₀.1, hAΛ u₀.2⟩| ^ N := by
        calc _ ≤ |∏ u ∈ A.attach, (x ⟨u.1, hAΛ u.2⟩) ^ (α u.1)| := le_abs_self _
          _ = ∏ u ∈ A.attach, |x ⟨u.1, hAΛ u.2⟩| ^ (α u.1) := by
              rw [Finset.abs_prod]; exact Finset.prod_congr rfl fun _ _ => abs_pow _ _
          _ ≤ ∏ u ∈ A.attach, |x ⟨u₀.1, hAΛ u₀.2⟩| ^ (α u.1) :=
              Finset.prod_le_prod (fun _ _ => pow_nonneg (abs_nonneg _) _) fun u _ =>
                pow_le_pow_left₀ (abs_nonneg _) (hmax u (Finset.mem_attach _ _)) _
          _ = |x ⟨u₀.1, hAΛ u₀.2⟩| ^ N := by
              rw [Finset.prod_pow_eq_pow_sum]; congr 1; exact Finset.sum_attach A (fun z => α z)
      have hpow_le : |x ⟨u₀.1, hAΛ u₀.2⟩| ^ N ≤ 1 + (x ⟨u₀.1, hAΛ u₀.2⟩) ^ (2 * N) := by
        have hev : (x ⟨u₀.1, hAΛ u₀.2⟩) ^ (2 * N) = (|x ⟨u₀.1, hAΛ u₀.2⟩| ^ N) ^ 2 := by
          rw [pow_mul, ← sq_abs (x ⟨u₀.1, hAΛ u₀.2⟩), ← pow_mul, mul_comm, pow_mul]
        rw [hev]; nlinarith [sq_nonneg (|x ⟨u₀.1, hAΛ u₀.2⟩| ^ N - 1)]
      have hsingle : 1 + (x ⟨u₀.1, hAΛ u₀.2⟩) ^ (2 * N) ≤
          ∑ u ∈ A.attach, (1 + (x ⟨u.1, hAΛ u.2⟩) ^ (2 * N)) :=
        Finset.single_le_sum (f := fun u : ↥A => 1 + (x ⟨u.1, hAΛ u.2⟩) ^ (2 * N))
          (fun _ _ => by rw [pow_mul]; positivity) (Finset.mem_attach _ u₀)
      linarith
    · have hA0 : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hAne
      have h1 : monomial (fun u : ↥Λ => α u.1) x = 1 := by
        unfold monomial; exact Finset.prod_eq_one fun u _ => by dsimp only; rw [hα u.1 (by simp [hA0]), pow_zero]
      rw [h1]
      have hsum_nn : 0 ≤ ∑ u ∈ A.attach, (1 + (x ⟨u.1, hAΛ u.2⟩) ^ (2 * N)) :=
        Finset.sum_nonneg fun _ _ => by rw [pow_mul]; positivity
      linarith
  have hint_u : ∀ u : {z // z ∈ A}, Integrable (fun x : ↥Λ → ℝ => 1 + (x ⟨u.1, hAΛ u.2⟩) ^ (2 * N)) μΛ := fun u =>
    (integrable_const _).add ((integrable_monomial_ferroMeasure hν_int (Pi.single ⟨u.1, hAΛ u.2⟩ (2 * N))).congr
      (Eventually.of_forall fun x => by rw [monomial_single_pow]))
  rw [volumeMoment, ferroMoment]
  calc ∫ x, monomial (fun u : ↥Λ => α u.1) x ∂μΛ
      ≤ ∫ x, (1 + ∑ u ∈ A.attach, (1 + (x ⟨u.1, hAΛ u.2⟩) ^ (2 * N))) ∂μΛ :=
        integral_mono (integrable_monomial_ferroMeasure hν_int _)
          ((integrable_const _).add (integrable_finsetSum _ fun u _ => hint_u u)) hpt
    _ = 1 + ∑ u ∈ A.attach, (1 + volumeMoment ν (nnCoupling β) Λ (Pi.single u.1 (2 * N))) := by
        rw [integral_add (integrable_const _) (integrable_finsetSum _ fun u _ => hint_u u),
          integral_const, probReal_univ, smul_eq_mul, mul_one, integral_finsetSum _ fun u _ => hint_u u]
        congr 1; refine Finset.sum_congr rfl fun u _ => ?_
        rw [integral_add (integrable_const _) ((integrable_monomial_ferroMeasure hν_int
            (Pi.single ⟨u.1, hAΛ u.2⟩ (2 * N))).congr (Eventually.of_forall fun x => by rw [monomial_single_pow])),
          integral_const, probReal_univ, smul_eq_mul, mul_one, ← hmom_single Λ ⟨u.1, hAΛ u.2⟩ (2 * N)]
    _ ≤ 1 + ∑ _u ∈ A.attach, (1 + BN) := add_le_add le_rfl (Finset.sum_le_sum fun u _ =>
        add_le_add le_rfl (hBN Λ ⟨u.1, hAΛ u.2⟩))
    _ = 1 + (A.card : ℝ) * (1 + BN) := by rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]

/-! ### 4. Lattice-Bijection Covariance of `volumeMoment` -/

/-- Lattice-bijection covariance of `volumeMoment` for uniform site measures and `g`-invariant couplings. -/
theorem volumeMoment_map_equiv {L : Type*} [DecidableEq L]
    (ν₀ : Measure ℝ) [IsProbabilityMeasure ν₀] {J : L → L → ℝ}
    (g : L ≃ L) (hJ : ∀ x y, J (g x) (g y) = J x y)
    (Λ : Finset L) (α : L → ℕ)
    (hν_int : FerroIntegrable (fun _ : ↥Λ => ν₀) (fun i j : ↥Λ => J i.1 j.1)) :
    volumeMoment (fun _ => ν₀) J (Λ.map g.toEmbedding) (α ∘ g.symm) =
      volumeMoment (fun _ => ν₀) J Λ α := by
  let e : ↥Λ ≃ ↥(Λ.map g.toEmbedding) :=
    ⟨fun i => ⟨g i.1, Finset.mem_map_of_mem g.toEmbedding i.2⟩,
     fun j => ⟨g.symm j.1, by rcases Finset.mem_map.mp j.2 with ⟨x, hx, hxj⟩; simpa [← hxj] using hx⟩,
     fun i => Subtype.ext (g.symm_apply_apply i.1), fun j => Subtype.ext (g.apply_symm_apply j.1)⟩
  have hmp := measurePreserving_piCongrLeft (fun _ : ↥(Λ.map g.toEmbedding) => ν₀) e
  have hJeq : ∀ i j : ↥Λ, J (e i).1 (e j).1 = J i.1 j.1 := fun i j => hJ i.1 j.1
  have hν_int' : FerroIntegrable (fun _ : ↥(Λ.map g.toEmbedding) => ν₀)
      (fun i j : ↥(Λ.map g.toEmbedding) => J i.1 j.1) := fun j => by
    obtain ⟨c, hc, hint⟩ := hν_int (e.symm j)
    refine ⟨c, ?_, hint⟩
    have hrow : couplingRowSum (fun u v : ↥(Λ.map g.toEmbedding) => J u.1 v.1) j =
        couplingRowSum (fun u v : ↥Λ => J u.1 v.1) (e.symm j) := by
      unfold couplingRowSum; congr 1; rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only; rw [← hJeq (e.symm j) u, ← hJeq u (e.symm j), e.apply_symm_apply]
    rwa [hrow]
  have hE : ∀ x : ↥Λ → ℝ, pairEnergy (fun u v : ↥(Λ.map g.toEmbedding) => J u.1 v.1)
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e x) = pairEnergy (fun u v : ↥Λ => J u.1 v.1) x := fun x => by
    unfold pairEnergy; rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Equiv.sum_comp e]; exact Finset.sum_congr rfl fun j _ => by simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, hJeq]
  have hM : ∀ x : ↥Λ → ℝ, monomial (fun u : ↥(Λ.map g.toEmbedding) => (α ∘ g.symm) u.1)
      (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e x) = monomial (fun u : ↥Λ => α u.1) x := fun x => by
    unfold monomial; rw [← Equiv.prod_comp e]; exact Finset.prod_congr rfl fun i _ => by
      simp [e, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
  rw [volumeMoment, ferroMoment, integral_ferroMeasure_eq hν_int',
    volumeMoment, ferroMoment, integral_ferroMeasure_eq hν_int]
  have hZ : ferroPartition (fun _ : ↥(Λ.map g.toEmbedding) => ν₀) (fun u v => J u.1 v.1) =
      ferroPartition (fun _ : ↥Λ => ν₀) (fun u v => J u.1 v.1) := by
    unfold ferroPartition ferroWeight; rw [← hmp.integral_comp' (f := MeasurableEquiv.piCongrLeft (fun _ => ℝ) e)]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp [hE x])
  have hN : ferroUnnormExpect (fun _ : ↥(Λ.map g.toEmbedding) => ν₀) (fun u v => J u.1 v.1)
      (monomial (fun u => (α ∘ g.symm) u.1)) =
      ferroUnnormExpect (fun _ : ↥Λ => ν₀) (fun u v => J u.1 v.1) (monomial (fun u => α u.1)) := by
    unfold ferroUnnormExpect ferroWeight; rw [← hmp.integral_comp' (f := MeasurableEquiv.piCongrLeft (fun _ => ℝ) e)]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      change monomial (fun u : ↥(Λ.map g.toEmbedding) => (α ∘ g.symm) u.1) (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e x) *
        Real.exp (pairEnergy (fun u v : ↥(Λ.map g.toEmbedding) => J u.1 v.1) (MeasurableEquiv.piCongrLeft (fun _ => ℝ) e x)) = _
      rw [hM x, hE x])
  change (ferroPartition _ _)⁻¹ * ferroUnnormExpect _ _ _ = (ferroPartition _ _)⁻¹ * ferroUnnormExpect _ _ _
  rw [hZ, hN]

end

end SymmetryPhysics.QFT2D.Phi42D
