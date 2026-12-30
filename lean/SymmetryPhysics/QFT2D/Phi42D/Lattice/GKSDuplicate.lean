/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.Lattice.GKSBase

/-!
# Ginibre Duplicate Variables and `(u, v)`-Monomial Exponential Positivity

Establishes the duplicate-variable product-measure factorization and exponential positivity needed
for the Griffiths–Kelly–Sherman second inequality (GKS-II):
1. Duplicate coordinates `u_i = (x_i + y_i) / 2` and `v_i = (x_i - y_i) / 2` splitting
   `pairEnergy J x + pairEnergy J y = 2 * (pairEnergy J u + pairEnergy J v)`.
2. Product-measure factorization `integral_prod_fintype_prod` on `(Measure.pi ν).prod (Measure.pi ν)`.
3. Parity and swap positivity `even_measure_integral_uv_nonneg` and `integral_uv_monomial_nonneg`.
4. Domination and Taylor expansion giving `integral_uv_monomial_mul_doubleWeight_nonneg`:
   `0 ≤ ∫ p, monomial γ (uvSum p) * monomial δ (uvDiff p) * exp (doubleEnergy J p)`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Ginibre Duplicate Variables `(u, v)` -/

/-- Sum variable `u_i = (x_i + y_i) / 2` on duplicate configurations `(x, y)`. -/
def uvSum {ι : Type*} (p : (ι → ℝ) × (ι → ℝ)) (i : ι) : ℝ := (p.1 i + p.2 i) / 2

/-- Difference variable `v_i = (x_i - y_i) / 2` on duplicate configurations `(x, y)`. -/
def uvDiff {ι : Type*} (p : (ι → ℝ) × (ι → ℝ)) (i : ι) : ℝ := (p.1 i - p.2 i) / 2

/-- Doubled ferromagnetic pair energy `E_J(x) + E_J(y)`. -/
def doubleEnergy {ι : Type*} [Fintype ι] (J : ι → ι → ℝ) (p : (ι → ℝ) × (ι → ℝ)) : ℝ :=
  pairEnergy J p.1 + pairEnergy J p.2

theorem continuous_uvSum {ι : Type*} : Continuous (uvSum (ι := ι)) :=
  continuous_pi fun i =>
    (((continuous_apply i).comp continuous_fst).add ((continuous_apply i).comp continuous_snd)).div_const 2

theorem continuous_uvDiff {ι : Type*} : Continuous (uvDiff (ι := ι)) :=
  continuous_pi fun i =>
    (((continuous_apply i).comp continuous_fst).sub ((continuous_apply i).comp continuous_snd)).div_const 2

theorem continuous_doubleEnergy {ι : Type*} [Fintype ι] (J : ι → ι → ℝ) :
    Continuous (doubleEnergy J) :=
  ((continuous_pairEnergy J).comp continuous_fst).add ((continuous_pairEnergy J).comp continuous_snd)

theorem doubleEnergy_eq_uv {ι : Type*} [Fintype ι] (J : ι → ι → ℝ) (p : (ι → ℝ) × (ι → ℝ)) :
    doubleEnergy J p = 2 * (pairEnergy J (uvSum p) + pairEnergy J (uvDiff p)) := by
  unfold doubleEnergy pairEnergy uvSum uvDiff
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem abs_doubleEnergy_le {ι : Type*} [Fintype ι] (J : ι → ι → ℝ) (p : (ι → ℝ) × (ι → ℝ)) :
    |doubleEnergy J p| ≤ ∑ i : ι, couplingRowSum J i * ((p.1 i) ^ 2 + (p.2 i) ^ 2) := by
  calc |doubleEnergy J p|
      ≤ |pairEnergy J p.1| + |pairEnergy J p.2| := abs_add_le _ _
    _ ≤ (∑ i : ι, couplingRowSum J i * (p.1 i) ^ 2) +
        (∑ i : ι, couplingRowSum J i * (p.2 i) ^ 2) :=
        add_le_add (abs_pairEnergy_le J p.1) (abs_pairEnergy_le J p.2)
    _ = ∑ i : ι, couplingRowSum J i * ((p.1 i) ^ 2 + (p.2 i) ^ 2) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring

theorem exp_doubleEnergy_eq {ι : Type*} [Fintype ι] (J : ι → ι → ℝ) (p : (ι → ℝ) × (ι → ℝ)) :
    Real.exp (doubleEnergy J p) = ferroWeight J p.1 * ferroWeight J p.2 :=
  Real.exp_add _ _

/-! ### 2. Duplicate Product-Measure Factorization and Double-Variable Moment Positivity -/

private def swapMidEquiv {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] :
    (α × β) × (γ × δ) ≃ᵐ (α × γ) × (β × δ) :=
  MeasurableEquiv.prodAssoc.trans <|
    ((MeasurableEquiv.refl α).prodCongr MeasurableEquiv.prodAssoc.symm).trans <|
      ((MeasurableEquiv.refl α).prodCongr
        (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl δ))).trans <|
        ((MeasurableEquiv.refl α).prodCongr MeasurableEquiv.prodAssoc).trans
          MeasurableEquiv.prodAssoc.symm

private lemma measurePreserving_swapMidEquiv {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μa : Measure α) (μb : Measure β) (μc : Measure γ) (μd : Measure δ)
    [SigmaFinite μa] [SigmaFinite μb] [SigmaFinite μc] [SigmaFinite μd] :
    MeasurePreserving (swapMidEquiv (α := α) (β := β) (γ := γ) (δ := δ))
      ((μa.prod μb).prod (μc.prod μd)) ((μa.prod μc).prod (μb.prod μd)) :=
  ((measurePreserving_prodAssoc μa μc (μb.prod μd)).symm).comp <|
    ((MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μc μb μd)).comp <|
      ((MeasurePreserving.id μa).prod
        ((Measure.measurePreserving_swap (μ := μb) (ν := μc)).prod (MeasurePreserving.id μd))).comp <|
        ((MeasurePreserving.id μa).prod (measurePreserving_prodAssoc μb μc μd).symm).comp
          (measurePreserving_prodAssoc μa μb (μc.prod μd))

private lemma integral_prod_fin_prod : ∀ {n : ℕ} (ν : Fin n → Measure ℝ) [∀ i, SigmaFinite (ν i)]
    (f : Fin n → ℝ × ℝ → ℝ),
    ∫ p : (Fin n → ℝ) × (Fin n → ℝ), ∏ i : Fin n, f i (p.1 i, p.2 i)
        ∂((Measure.pi ν).prod (Measure.pi ν)) =
      ∏ i : Fin n, ∫ q : ℝ × ℝ, f i q ∂((ν i).prod (ν i))
  | 0, ν, _, f => by
      simp only [Finset.univ_eq_empty, Finset.prod_empty, integral_const, smul_eq_mul, mul_one,
        measureReal_def]
      rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.pi_empty_univ, mul_one, ENNReal.toReal_one]
  | n + 1, ν, _, f => by
      let ν' : Fin n → Measure ℝ := fun i => ν i.succ
      let e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
      have hmp : MeasurePreserving (e.prodCongr e)
          (((ν 0).prod (Measure.pi ν')).prod ((ν 0).prod (Measure.pi ν')))
          ((Measure.pi ν).prod (Measure.pi ν)) :=
        ((measurePreserving_piFinSuccAbove ν 0).symm).prod ((measurePreserving_piFinSuccAbove ν 0).symm)
      have h1 : ∫ p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ), ∏ i, f i (p.1 i, p.2 i)
          ∂((Measure.pi ν).prod (Measure.pi ν)) =
          ∫ q : (ℝ × (Fin n → ℝ)) × (ℝ × (Fin n → ℝ)),
            f 0 (q.1.1, q.2.1) * ∏ i : Fin n, f i.succ (q.1.2 i, q.2.2 i)
            ∂(((ν 0).prod (Measure.pi ν')).prod ((ν 0).prod (Measure.pi ν'))) := by
        rw [← hmp.integral_comp']
        refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        change ∏ i : Fin (n + 1), f i (e q.1 i, e q.2 i) = _
        simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.prod_univ_succ,
          Fin.insertNthEquiv, Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.cons_zero, Fin.cons_succ,
          cast_eq]
      have hsw := measurePreserving_swapMidEquiv (ν 0) (Measure.pi ν') (ν 0) (Measure.pi ν')
      have h2 : ∫ q : (ℝ × (Fin n → ℝ)) × (ℝ × (Fin n → ℝ)),
          f 0 (q.1.1, q.2.1) * ∏ i : Fin n, f i.succ (q.1.2 i, q.2.2 i)
          ∂(((ν 0).prod (Measure.pi ν')).prod ((ν 0).prod (Measure.pi ν'))) =
          ∫ r : (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)),
            f 0 r.1 * ∏ i : Fin n, f i.succ (r.2.1 i, r.2.2 i)
            ∂(((ν 0).prod (ν 0)).prod ((Measure.pi ν').prod (Measure.pi ν'))) := by
        rw [← hsw.integral_comp']; rfl
      rw [h1, h2, integral_prod_mul (f := fun r : ℝ × ℝ => f 0 r)
        (g := fun s : (Fin n → ℝ) × (Fin n → ℝ) => ∏ i : Fin n, f i.succ (s.1 i, s.2 i)),
        integral_prod_fin_prod ν' (fun i => f i.succ), Fin.prod_univ_succ]

theorem integral_prod_fintype_prod {ι : Type*} [Fintype ι]
    (ν : ι → Measure ℝ) [∀ i, SigmaFinite (ν i)] (f : ι → ℝ × ℝ → ℝ) :
    ∫ p : (ι → ℝ) × (ι → ℝ), ∏ i : ι, f i (p.1 i, p.2 i) ∂((Measure.pi ν).prod (Measure.pi ν)) =
      ∏ i : ι, ∫ q : ℝ × ℝ, f i q ∂((ν i).prod (ν i)) := by
  let e := (Fintype.equivFin ι).symm
  let ec : (Fin (Fintype.card ι) → ℝ) ≃ᵐ (ι → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e
  have hmp : MeasurePreserving (ec.prodCongr ec)
      ((Measure.pi fun k => ν (e k)).prod (Measure.pi fun k => ν (e k)))
      ((Measure.pi ν).prod (Measure.pi ν)) :=
    (measurePreserving_piCongrLeft ν e).prod (measurePreserving_piCongrLeft ν e)
  rw [← hmp.integral_comp']
  have hrew : (fun p : (Fin (Fintype.card ι) → ℝ) × (Fin (Fintype.card ι) → ℝ) =>
      ∏ i : ι, f i (((ec.prodCongr ec) p).1 i, ((ec.prodCongr ec) p).2 i)) =
      fun p => ∏ k : Fin (Fintype.card ι), f (e k) (p.1 k, p.2 k) := by
    ext p
    rw [← e.prod_comp]
    refine Finset.prod_congr rfl fun k _ => ?_
    change f (e k) (ec p.1 (e k), ec p.2 (e k)) = _
    simp [ec, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
  rw [hrew, integral_prod_fin_prod (fun k => ν (e k)) (fun k => f (e k))]
  exact e.prod_comp (fun i => ∫ q : ℝ × ℝ, f i q ∂((ν i).prod (ν i)))

theorem even_measure_integral_uv_nonneg {μ : Measure ℝ} [SigmaFinite μ]
    (heven : μ.map Neg.neg = μ) (a b : ℕ) :
    0 ≤ ∫ q : ℝ × ℝ, ((q.1 + q.2) / 2) ^ a * ((q.1 - q.2) / 2) ^ b ∂(μ.prod μ) := by
  rcases Nat.even_or_odd b with hb_even | hb_odd
  · rcases Nat.even_or_odd a with ha_even | ha_odd
    · exact integral_nonneg fun q => mul_nonneg (ha_even.pow_nonneg _) (hb_even.pow_nonneg _)
    · let eneg : ℝ × ℝ ≃ᵐ ℝ × ℝ := (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.neg ℝ)
      have hmp : MeasurePreserving eneg (μ.prod μ) (μ.prod μ) :=
        (⟨measurable_neg, heven⟩ : MeasurePreserving Neg.neg μ μ).prod ⟨measurable_neg, heven⟩
      have heq := hmp.integral_comp'
        (g := fun q : ℝ × ℝ => ((q.1 + q.2) / 2) ^ a * ((q.1 - q.2) / 2) ^ b)
      have hflip : (fun q : ℝ × ℝ => (((eneg q).1 + (eneg q).2) / 2) ^ a * (((eneg q).1 - (eneg q).2) / 2) ^ b) =
          fun q => -(((q.1 + q.2) / 2) ^ a * ((q.1 - q.2) / 2) ^ b) := by
        ext q
        change ((-q.1 + -q.2) / 2) ^ a * ((-q.1 - -q.2) / 2) ^ b = _
        rw [show (-q.1 + -q.2) / 2 = -((q.1 + q.2) / 2) by ring,
          show (-q.1 - -q.2) / 2 = -((q.1 - q.2) / 2) by ring, ha_odd.neg_pow, hb_even.neg_pow]; ring
      rw [hflip, integral_neg] at heq; linarith
  · have hmp : MeasurePreserving (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)) (μ.prod μ) (μ.prod μ) :=
      Measure.measurePreserving_swap
    have heq := hmp.integral_comp'
      (g := fun q : ℝ × ℝ => ((q.1 + q.2) / 2) ^ a * ((q.1 - q.2) / 2) ^ b)
    have hflip : (fun q : ℝ × ℝ => (((MeasurableEquiv.prodComm q).1 + (MeasurableEquiv.prodComm q).2) / 2) ^ a *
        (((MeasurableEquiv.prodComm q).1 - (MeasurableEquiv.prodComm q).2) / 2) ^ b) =
        fun q => -(((q.1 + q.2) / 2) ^ a * ((q.1 - q.2) / 2) ^ b) := by
      ext q
      change ((q.2 + q.1) / 2) ^ a * ((q.2 - q.1) / 2) ^ b = _
      rw [show (q.2 + q.1) / 2 = (q.1 + q.2) / 2 by ring,
        show (q.2 - q.1) / 2 = -((q.1 - q.2) / 2) by ring, hb_odd.neg_pow]; ring
    rw [hflip, integral_neg] at heq; linarith

theorem integral_uv_monomial_nonneg {ι : Type*} [Fintype ι]
    {ν : ι → Measure ℝ} [∀ i, SigmaFinite (ν i)]
    (hν_even : ∀ i, (ν i).map Neg.neg = ν i) (γ δ : ι → ℕ) :
    0 ≤ ∫ p : (ι → ℝ) × (ι → ℝ), monomial γ (uvSum p) * monomial δ (uvDiff p)
      ∂((Measure.pi ν).prod (Measure.pi ν)) := by
  have hprod : (fun p : (ι → ℝ) × (ι → ℝ) => monomial γ (uvSum p) * monomial δ (uvDiff p)) =
      fun p => ∏ i : ι, (((p.1 i + p.2 i) / 2) ^ (γ i) * ((p.1 i - p.2 i) / 2) ^ (δ i)) := by
    ext p; unfold monomial uvSum uvDiff; rw [← Finset.prod_mul_distrib]
  rw [hprod, integral_prod_fintype_prod ν (fun i q => ((q.1 + q.2) / 2) ^ (γ i) * ((q.1 - q.2) / 2) ^ (δ i))]
  exact Finset.prod_nonneg fun i _ => even_measure_integral_uv_nonneg (hν_even i) (γ i) (δ i)

/-! ### 3. Domination, Taylor Expansion, and `(u, v)`-Monomial Exponential Positivity -/

private lemma uv_site_bound {ε : ℝ} (hε : 0 < ε) (a b : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ,
      |((x + y) / 2) ^ a * ((x - y) / 2) ^ b| ≤ C * Real.exp (ε * x ^ 2) * Real.exp (ε * y ^ 2) := by
  obtain ⟨C₀, hC₀, hbd⟩ := abs_pow_le_const_mul_exp_sq hε (a + b)
  refine ⟨2 * C₀, by positivity, fun x y => ?_⟩
  have hm : 0 ≤ max |x| |y| := le_trans (abs_nonneg x) (le_max_left _ _)
  have hu : |(x + y) / 2| ≤ max |x| |y| := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_add_le x y, le_max_left |x| |y|, le_max_right |x| |y|]
  have hv : |(x - y) / 2| ≤ max |x| |y| := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [abs_sub x y, le_max_left |x| |y|, le_max_right |x| |y|]
  have hpow : (max |x| |y|) ^ (a + b) ≤ |x| ^ (a + b) + |y| ^ (a + b) := by
    rcases le_total |x| |y| with h | h
    · rw [max_eq_right h]; linarith [pow_nonneg (abs_nonneg x) (a + b)]
    · rw [max_eq_left h]; linarith [pow_nonneg (abs_nonneg y) (a + b)]
  have hex : 1 ≤ Real.exp (ε * x ^ 2) := Real.one_le_exp (mul_nonneg hε.le (sq_nonneg x))
  have hey : 1 ≤ Real.exp (ε * y ^ 2) := Real.one_le_exp (mul_nonneg hε.le (sq_nonneg y))
  rw [abs_mul, abs_pow, abs_pow]
  calc |(x + y) / 2| ^ a * |(x - y) / 2| ^ b
      ≤ (max |x| |y|) ^ a * (max |x| |y|) ^ b :=
        mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hu a) (pow_le_pow_left₀ (abs_nonneg _) hv b)
          (pow_nonneg (abs_nonneg _) b) (pow_nonneg hm a)
    _ = (max |x| |y|) ^ (a + b) := (pow_add _ a b).symm
    _ ≤ |x| ^ (a + b) + |y| ^ (a + b) := hpow
    _ ≤ C₀ * Real.exp (ε * x ^ 2) + C₀ * Real.exp (ε * y ^ 2) := add_le_add (hbd x) (hbd y)
    _ ≤ C₀ * Real.exp (ε * x ^ 2) * Real.exp (ε * y ^ 2) +
        C₀ * Real.exp (ε * x ^ 2) * Real.exp (ε * y ^ 2) :=
        add_le_add (le_mul_of_one_le_right (mul_nonneg hC₀ (Real.exp_pos _).le) hey)
          (by have h := le_mul_of_one_le_left (mul_nonneg hC₀ (Real.exp_pos (ε * y ^ 2)).le) hex; linarith)
    _ = 2 * C₀ * Real.exp (ε * x ^ 2) * Real.exp (ε * y ^ 2) := by ring

theorem integrable_uv_monomial_mul_exp_rowSum {ι : Type*} [Fintype ι]
    {ν : ι → Measure ℝ} [∀ i, SigmaFinite (ν i)] {J : ι → ι → ℝ}
    (hν : FerroIntegrable ν J) (γ δ : ι → ℕ) :
    Integrable (fun p : (ι → ℝ) × (ι → ℝ) =>
        |monomial γ (uvSum p) * monomial δ (uvDiff p)| *
          Real.exp (∑ i : ι, couplingRowSum J i * ((p.1 i) ^ 2 + (p.2 i) ^ 2)))
      ((Measure.pi ν).prod (Measure.pi ν)) := by
  have hsite : ∀ i : ι, ∃ (c C : ℝ), 0 ≤ C ∧
      Integrable (fun t : ℝ => Real.exp (c * t ^ 2)) (ν i) ∧
      ∀ x y : ℝ, |((x + y) / 2) ^ (γ i) * ((x - y) / 2) ^ (δ i)| *
        Real.exp (couplingRowSum J i * (x ^ 2 + y ^ 2)) ≤
        C * Real.exp (c * x ^ 2) * Real.exp (c * y ^ 2) := fun i => by
    obtain ⟨c, hc, hint⟩ := hν i
    obtain ⟨C, hC, hbd⟩ := uv_site_bound (sub_pos.mpr hc) (γ i) (δ i)
    refine ⟨c, C, hC, hint, fun x y => ?_⟩
    have hx : Real.exp ((c - couplingRowSum J i) * x ^ 2) * Real.exp (couplingRowSum J i * x ^ 2) =
        Real.exp (c * x ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    have hy : Real.exp ((c - couplingRowSum J i) * y ^ 2) * Real.exp (couplingRowSum J i * y ^ 2) =
        Real.exp (c * y ^ 2) := by rw [← Real.exp_add]; congr 1; ring
    have he : Real.exp (couplingRowSum J i * (x ^ 2 + y ^ 2)) =
        Real.exp (couplingRowSum J i * x ^ 2) * Real.exp (couplingRowSum J i * y ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc |((x + y) / 2) ^ (γ i) * ((x - y) / 2) ^ (δ i)| *
          Real.exp (couplingRowSum J i * (x ^ 2 + y ^ 2))
        ≤ (C * Real.exp ((c - couplingRowSum J i) * x ^ 2) *
            Real.exp ((c - couplingRowSum J i) * y ^ 2)) *
          (Real.exp (couplingRowSum J i * x ^ 2) * Real.exp (couplingRowSum J i * y ^ 2)) := by
          rw [← he]; exact mul_le_mul_of_nonneg_right (hbd x y) (Real.exp_pos _).le
      _ = C * Real.exp (c * x ^ 2) * Real.exp (c * y ^ 2) := by
          rw [← hx, ← hy]; ring
  choose c C _ hint hbd using hsite
  have h1 : Integrable (fun x : ι → ℝ => ∏ i : ι, Real.exp (c i * (x i) ^ 2)) (Measure.pi ν) :=
    Integrable.fintype_prod hint
  refine ((h1.mul_prod h1).const_mul (∏ i : ι, C i)).mono' ?_ (Eventually.of_forall fun p => ?_)
  · exact ((((continuous_monomial γ).comp continuous_uvSum).mul
      ((continuous_monomial δ).comp continuous_uvDiff)).abs.mul
      (Real.continuous_exp.comp (continuous_finsetSum Finset.univ fun i _ =>
        continuous_const.mul ((((continuous_apply i).comp continuous_fst).pow 2).add
          (((continuous_apply i).comp continuous_snd).pow 2))))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)]
    have hfac : |monomial γ (uvSum p) * monomial δ (uvDiff p)| *
        Real.exp (∑ i : ι, couplingRowSum J i * ((p.1 i) ^ 2 + (p.2 i) ^ 2)) =
        ∏ i : ι, (|((p.1 i + p.2 i) / 2) ^ (γ i) * ((p.1 i - p.2 i) / 2) ^ (δ i)| *
          Real.exp (couplingRowSum J i * ((p.1 i) ^ 2 + (p.2 i) ^ 2))) := by
      unfold monomial uvSum uvDiff
      rw [← Finset.prod_mul_distrib, Finset.abs_prod, Real.exp_sum, ← Finset.prod_mul_distrib]
    rw [hfac]
    calc ∏ i : ι, (|((p.1 i + p.2 i) / 2) ^ (γ i) * ((p.1 i - p.2 i) / 2) ^ (δ i)| *
            Real.exp (couplingRowSum J i * ((p.1 i) ^ 2 + (p.2 i) ^ 2)))
        ≤ ∏ i : ι, (C i * Real.exp (c i * (p.1 i) ^ 2) * Real.exp (c i * (p.2 i) ^ 2)) :=
          Finset.prod_le_prod (fun i _ => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
            (fun i _ => hbd i (p.1 i) (p.2 i))
      _ = (∏ i : ι, C i) * ((∏ i : ι, Real.exp (c i * (p.1 i) ^ 2)) *
            (∏ i : ι, Real.exp (c i * (p.2 i) ^ 2))) := by
          simp_rw [Finset.prod_mul_distrib]; ring

theorem integrable_uv_monomial_mul_doubleEnergy_pow {ι : Type*} [Fintype ι]
    {ν : ι → Measure ℝ} [∀ i, SigmaFinite (ν i)] {J : ι → ι → ℝ}
    (hν : FerroIntegrable ν J) (γ δ : ι → ℕ) (n : ℕ) :
    Integrable (fun p : (ι → ℝ) × (ι → ℝ) =>
        monomial γ (uvSum p) * monomial δ (uvDiff p) * (doubleEnergy J p) ^ n)
      ((Measure.pi ν).prod (Measure.pi ν)) := by
  refine ((integrable_uv_monomial_mul_exp_rowSum hν γ δ).const_mul (n.factorial : ℝ)).mono'
    ((((continuous_monomial γ).comp continuous_uvSum).mul
      ((continuous_monomial δ).comp continuous_uvDiff)).mul
      ((continuous_doubleEnergy J).pow n)).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  have hpow : |doubleEnergy J p| ^ n ≤ (n.factorial : ℝ) * Real.exp |doubleEnergy J p| := by
    have hle := Finset.single_le_sum (f := fun i => |doubleEnergy J p| ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity : (0 : ℝ) < n.factorial)).mp
      (hle.trans (Real.sum_le_exp_of_nonneg (abs_nonneg _) (n + 1)))
  calc |monomial γ (uvSum p) * monomial δ (uvDiff p)| * |doubleEnergy J p| ^ n
      ≤ |monomial γ (uvSum p) * monomial δ (uvDiff p)| *
          ((n.factorial : ℝ) * Real.exp |doubleEnergy J p|) :=
        mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
    _ ≤ |monomial γ (uvSum p) * monomial δ (uvDiff p)| *
          ((n.factorial : ℝ) * Real.exp (∑ i : ι, couplingRowSum J i * ((p.1 i) ^ 2 + (p.2 i) ^ 2))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (abs_doubleEnergy_le J p)) (by positivity))
          (abs_nonneg _)
    _ = (n.factorial : ℝ) * (|monomial γ (uvSum p) * monomial δ (uvDiff p)| *
          Real.exp (∑ i : ι, couplingRowSum J i * ((p.1 i) ^ 2 + (p.2 i) ^ 2))) := by ring

theorem integrable_uv_monomial_mul_doubleWeight {ι : Type*} [Fintype ι]
    {ν : ι → Measure ℝ} [∀ i, SigmaFinite (ν i)] {J : ι → ι → ℝ}
    (hν : FerroIntegrable ν J) (γ δ : ι → ℕ) :
    Integrable (fun p : (ι → ℝ) × (ι → ℝ) =>
        monomial γ (uvSum p) * monomial δ (uvDiff p) * Real.exp (doubleEnergy J p))
      ((Measure.pi ν).prod (Measure.pi ν)) := by
  refine (integrable_uv_monomial_mul_exp_rowSum hν γ δ).mono'
    ((((continuous_monomial γ).comp continuous_uvSum).mul
      ((continuous_monomial δ).comp continuous_uvDiff)).mul
      (Real.continuous_exp.comp (continuous_doubleEnergy J))).aestronglyMeasurable
    (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ((le_abs_self _).trans (abs_doubleEnergy_le J p))) (abs_nonneg _)

theorem integral_uv_monomial_mul_doubleEnergy_pow_nonneg {ι : Type*} [Fintype ι]
    {ν : ι → Measure ℝ} [∀ i, SigmaFinite (ν i)]
    (hν_even : ∀ i, (ν i).map Neg.neg = ν i)
    {J : ι → ι → ℝ} (hJ : ∀ i j, 0 ≤ J i j) (hν_int : FerroIntegrable ν J) :
    ∀ (n : ℕ) (γ δ : ι → ℕ),
      0 ≤ ∫ p : (ι → ℝ) × (ι → ℝ),
        monomial γ (uvSum p) * monomial δ (uvDiff p) * (doubleEnergy J p) ^ n
        ∂((Measure.pi ν).prod (Measure.pi ν)) := by
  classical
  intro n; induction n with
  | zero => intro γ δ; simpa only [pow_zero, mul_one] using integral_uv_monomial_nonneg hν_even γ δ
  | succ n ih =>
      intro γ δ
      have hexp : (fun p : (ι → ℝ) × (ι → ℝ) =>
            monomial γ (uvSum p) * monomial δ (uvDiff p) * (doubleEnergy J p) ^ (n + 1)) =
          fun p => ∑ i : ι, ∑ j : ι,
            (2 * J i j) *
              (monomial (γ + Pi.single i 1 + Pi.single j 1) (uvSum p) *
                  monomial δ (uvDiff p) * (doubleEnergy J p) ^ n +
               monomial γ (uvSum p) *
                  monomial (δ + Pi.single i 1 + Pi.single j 1) (uvDiff p) * (doubleEnergy J p) ^ n) := by
        ext p
        rw [pow_succ', ← mul_assoc, doubleEnergy_eq_uv]
        unfold pairEnergy
        rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← monomial_mul_coord_mul_coord γ i j (uvSum p),
          ← monomial_mul_coord_mul_coord δ i j (uvDiff p)]; ring
      have hint_ij : ∀ i j : ι, Integrable (fun p : (ι → ℝ) × (ι → ℝ) =>
          (2 * J i j) *
            (monomial (γ + Pi.single i 1 + Pi.single j 1) (uvSum p) *
                monomial δ (uvDiff p) * (doubleEnergy J p) ^ n +
             monomial γ (uvSum p) *
                monomial (δ + Pi.single i 1 + Pi.single j 1) (uvDiff p) * (doubleEnergy J p) ^ n))
          ((Measure.pi ν).prod (Measure.pi ν)) := fun i j =>
        ((integrable_uv_monomial_mul_doubleEnergy_pow hν_int _ δ n).add
          (integrable_uv_monomial_mul_doubleEnergy_pow hν_int γ _ n)).const_mul _
      rw [hexp, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_ij i j]
      refine Finset.sum_nonneg fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => hint_ij i j]
      refine Finset.sum_nonneg fun j _ => ?_
      rw [integral_const_mul, integral_add
        (integrable_uv_monomial_mul_doubleEnergy_pow hν_int _ δ n)
        (integrable_uv_monomial_mul_doubleEnergy_pow hν_int γ _ n)]
      exact mul_nonneg (mul_nonneg (by norm_num) (hJ i j)) (add_nonneg (ih _ δ) (ih γ _))

theorem integral_uv_monomial_mul_doubleWeight_nonneg {ι : Type*} [Fintype ι]
    {ν : ι → Measure ℝ} [∀ i, SigmaFinite (ν i)]
    (hν_even : ∀ i, (ν i).map Neg.neg = ν i)
    {J : ι → ι → ℝ} (hJ : ∀ i j, 0 ≤ J i j) (hν_int : FerroIntegrable ν J)
    (γ δ : ι → ℕ) :
    0 ≤ ∫ p : (ι → ℝ) × (ι → ℝ),
      monomial γ (uvSum p) * monomial δ (uvDiff p) * Real.exp (doubleEnergy J p)
      ∂((Measure.pi ν).prod (Measure.pi ν)) := by
  let F : ℕ → (ι → ℝ) × (ι → ℝ) → ℝ := fun N p =>
    monomial γ (uvSum p) * monomial δ (uvDiff p) *
      ∑ n ∈ Finset.range N, (doubleEnergy J p) ^ n / (n.factorial : ℝ)
  have hF_lim : Tendsto (fun N => ∫ p, F N p ∂((Measure.pi ν).prod (Measure.pi ν))) atTop
      (nhds (∫ p, monomial γ (uvSum p) * monomial δ (uvDiff p) * Real.exp (doubleEnergy J p)
        ∂((Measure.pi ν).prod (Measure.pi ν)))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun p => |monomial γ (uvSum p) * monomial δ (uvDiff p)| *
        Real.exp (∑ i : ι, couplingRowSum J i * ((p.1 i) ^ 2 + (p.2 i) ^ 2)))
      (fun N => ((((continuous_monomial γ).comp continuous_uvSum).mul
        ((continuous_monomial δ).comp continuous_uvDiff)).mul
        (continuous_finsetSum _ fun n _ => ((continuous_doubleEnergy J).pow n).div_const _)).aestronglyMeasurable)
      (integrable_uv_monomial_mul_exp_rowSum hν_int γ δ)
      (fun N => Eventually.of_forall fun p => ?_)
      (Eventually.of_forall fun p => (tendsto_sum_range_div_factorial_exp (doubleEnergy J p)).const_mul _)
    dsimp only [F]; rw [Real.norm_eq_abs, abs_mul]
    have hsum_le : |∑ n ∈ Finset.range N, (doubleEnergy J p) ^ n / (n.factorial : ℝ)| ≤
        Real.exp (∑ i : ι, couplingRowSum J i * ((p.1 i) ^ 2 + (p.2 i) ^ 2)) := by
      calc |∑ n ∈ Finset.range N, (doubleEnergy J p) ^ n / (n.factorial : ℝ)|
          ≤ ∑ n ∈ Finset.range N, |(doubleEnergy J p) ^ n / (n.factorial : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ n ∈ Finset.range N, |doubleEnergy J p| ^ n / (n.factorial : ℝ) :=
            Finset.sum_congr rfl fun n _ => by
              rw [abs_div, abs_pow, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial)]
        _ ≤ Real.exp |doubleEnergy J p| := Real.sum_le_exp_of_nonneg (abs_nonneg _) N
        _ ≤ Real.exp (∑ i : ι, couplingRowSum J i * ((p.1 i) ^ 2 + (p.2 i) ^ 2)) :=
            Real.exp_le_exp.mpr (abs_doubleEnergy_le J p)
    exact mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
  have hF_nn : ∀ N : ℕ, 0 ≤ ∫ p, F N p ∂((Measure.pi ν).prod (Measure.pi ν)) := fun N => by
    have hrew : (fun p => F N p) = fun p =>
        ∑ n ∈ Finset.range N,
          ((n.factorial : ℝ)⁻¹ * (monomial γ (uvSum p) * monomial δ (uvDiff p) * (doubleEnergy J p) ^ n)) := by
      ext p; dsimp only [F]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring
    rw [hrew, integral_finsetSum _ fun n _ =>
      (integrable_uv_monomial_mul_doubleEnergy_pow hν_int γ δ n).const_mul _]
    refine Finset.sum_nonneg fun n _ => ?_
    rw [integral_const_mul]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (integral_uv_monomial_mul_doubleEnergy_pow_nonneg hν_even hJ hν_int n γ δ)
  exact ge_of_tendsto hF_lim (Eventually.of_forall hF_nn)

end

end SymmetryPhysics.QFT2D.Phi42D
