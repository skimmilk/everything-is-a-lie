/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.PeierlsCounting
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# 2D Periodic Lattice Massive Cosine-Perturbed Scalar Field Theory

Defines the 2D lattice bosonized massive Schwinger / massive sine-Gordon scalar field theory on
the periodic torus `Lat2D N = Fin N × Fin N` with Euclidean action
`S(κ, m_γ, μ, β, θ; φ) = (κ / 2) ∑_{⟨x, y⟩} (φ_x - φ_y)² + ∑_x ((1 / 2) m_γ² φ_x² - μ cos(β φ_x - θ))`,
for any `κ ≥ 0`, `m_γ > 0`, `μ ∈ ℝ`, `β ∈ ℝ` (explicitly including `β = 2√π`), and `θ ∈ ℝ`:

1. **Gibbs probability measure (`latCosineMeasure`):** proves integrability and strict positivity
   of the Boltzmann weight, constructing the exact finite-volume probability measure on `Lat2D N → ℝ`.
2. **Exact symmetries:** `2π`-periodicity in `θ`, CP equivariance `φ ↦ -φ` sending `θ ↦ -θ`
   (hence exact CP invariance at `θ = 0` and `θ = π`), torus translation invariance, coordinate
   reflection invariance, and coordinate swap invariance.
3. **Finite-box boundary-condition Gibbs measure (`latBoxBCMeasure`):** defines the finite-volume
   Gibbs specification on any finite subset `V ⊆ ℤ²` with arbitrary boundary configuration
   `η : ℤ² → ℝ`, used in `LatticeBoxBC.lean`, `LatticeGibbsExistence.lean`, and
   `LatticeBCIndependence.lean` to prove existence, uniqueness, and boundary-condition independence
   of the infinite-volume `ℤ²` DLR Gibbs state in the uniformly convex regime `|μ| β² < m_γ²`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-- Periodic 2D square lattice of side `N`. -/
abbrev Lat2D (N : ℕ) := Fin N × Fin N

/-- Scalar field configuration on the periodic 2D lattice `Lat2D N`. -/
abbrev LatField (N : ℕ) := Lat2D N → ℝ

/-- Single-site potential `U(φ) = (1 / 2) m_γ² φ² - μ cos(β φ - θ)`.
At `θ = π`, `U(φ) = (1 / 2) m_γ² φ² + μ cos(β φ)` is an even double well for `μ β² > m_γ²`. -/
def cosineSitePot (m_γ μ β θ φ : ℝ) : ℝ :=
  (1 / 2) * m_γ ^ 2 * φ ^ 2 - μ * Real.cos (β * φ - θ)

lemma cosineSitePot_pi (m_γ μ β φ : ℝ) :
    cosineSitePot m_γ μ β Real.pi φ = (1 / 2) * m_γ ^ 2 * φ ^ 2 + μ * Real.cos (β * φ) := by
  unfold cosineSitePot; rw [Real.cos_sub_pi]; ring

lemma cosineSitePot_neg (m_γ μ β θ φ : ℝ) :
    cosineSitePot m_γ μ β θ (-φ) = cosineSitePot m_γ μ β (-θ) φ := by
  unfold cosineSitePot
  rw [show β * (-φ) - θ = -(β * φ - (-θ)) by ring, Real.cos_neg, neg_sq]

lemma cosineSitePot_add_two_pi (m_γ μ β θ φ : ℝ) :
    cosineSitePot m_γ μ β (θ + 2 * Real.pi) φ = cosineSitePot m_γ μ β θ φ := by
  unfold cosineSitePot
  rw [show β * φ - (θ + 2 * Real.pi) = (β * φ - θ) - 2 * Real.pi by ring, Real.cos_sub_two_pi]

/-- Periodic nearest-neighbor kinetic action on `Lat2D N`. -/
def latKinAction {N : ℕ} (κ : ℝ) (φ : LatField N) : ℝ :=
  (κ / 2) * ∑ x : Lat2D N,
    ((φ (finSuccMod x.1, x.2) - φ x) ^ 2 + (φ (x.1, finSuccMod x.2) - φ x) ^ 2)

lemma latKinAction_nonneg {N : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (φ : LatField N) :
    0 ≤ latKinAction κ φ :=
  mul_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))

/-- Total periodic 2D lattice Euclidean action `S(κ, m_γ, μ, β, θ; φ)`. -/
def latCosineAction {N : ℕ} (κ m_γ μ β θ : ℝ) (φ : LatField N) : ℝ :=
  latKinAction κ φ + ∑ x : Lat2D N, cosineSitePot m_γ μ β θ (φ x)

/-- Unnormalized Boltzmann weight `exp(-S(φ))` on `LatField N`. -/
def latCosineWeight {N : ℕ} (κ m_γ μ β θ : ℝ) (φ : LatField N) : ℝ :=
  Real.exp (-latCosineAction κ m_γ μ β θ φ)

lemma continuous_latCosineAction {N : ℕ} (κ m_γ μ β θ : ℝ) :
    Continuous (latCosineAction (N := N) κ m_γ μ β θ) := by
  unfold latCosineAction latKinAction cosineSitePot; fun_prop

lemma continuous_latCosineWeight {N : ℕ} (κ m_γ μ β θ : ℝ) :
    Continuous (latCosineWeight (N := N) κ m_γ μ β θ) :=
  Real.continuous_exp.comp (continuous_latCosineAction κ m_γ μ β θ).neg

lemma latCosineWeight_pos {N : ℕ} (κ m_γ μ β θ : ℝ) (φ : LatField N) :
    0 < latCosineWeight κ m_γ μ β θ φ :=
  Real.exp_pos _

/-- Generic product-integral identity over `ι → ℝ` for any `Fintype ι`. -/
lemma integrable_fintype_prod_real {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ)
    (hf : ∀ i, Integrable (f i) volume) :
    Integrable (fun φ : ι → ℝ => ∏ i : ι, f i (φ i)) (volume : Measure (ι → ℝ)) := by
  classical
  have hvol : (volume : Measure (ι → ℝ)) = Measure.pi (fun _ : ι => (volume : Measure ℝ)) := rfl
  rw [hvol]
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e)
      (Measure.pi fun _ : Fin (Fintype.card ι) => (volume : Measure ℝ))
      (Measure.pi fun _ : ι => (volume : Measure ℝ)) :=
    MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) e
  have haux : ∀ {n : ℕ} (g : Fin n → ℝ → ℝ), (∀ i, Integrable (g i) volume) →
      Integrable (fun u : Fin n → ℝ => ∏ i : Fin n, g i (u i))
        (Measure.pi fun _ : Fin n => (volume : Measure ℝ)) := by
    intro n; induction n with
    | zero => intro _ _; exact integrable_const (1 : ℝ)
    | succ m ih =>
      intro g hg
      have hsucc := (MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) => (volume : Measure ℝ)) 0).symm
      have hprod : Integrable (fun q : ℝ × (Fin m → ℝ) => g 0 q.1 * ∏ i : Fin m, g i.succ (q.2 i))
          ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin m => (volume : Measure ℝ))) :=
        (hg 0).mul_prod (ih (fun i => g i.succ) (fun i => hg i.succ))
      have hcomp : (fun u : Fin (m + 1) → ℝ => ∏ i : Fin (m + 1), g i (u i)) ∘
          (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0).symm =
          fun q => g 0 q.1 * ∏ i : Fin m, g i.succ (q.2 i) := funext fun q => by
        simp [Function.comp_apply, Fin.prod_univ_succ, MeasurableEquiv.piFinSuccAbove]
      exact (hsucc.integrable_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm.measurableEmbedding).mp
        (by rw [hcomp]; exact hprod)
  have hfin := haux (fun i => f (e i)) (fun i => hf (e i))
  have hcomp : (fun φ : ι → ℝ => ∏ i : ι, f i (φ i)) ∘
      (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e) =
      fun u : Fin (Fintype.card ι) → ℝ => ∏ i : Fin (Fintype.card ι), f (e i) (u i) := funext fun u => by
    simp only [Function.comp_apply]
    rw [← Fintype.prod_equiv e (fun i => f (e i) (u i)) (fun j => f j ((MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e u) j))]
    intro i; simp [MeasurableEquiv.piCongrLeft]
  exact (hmp.integrable_comp_emb (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e).measurableEmbedding).mp
    (by rw [hcomp]; exact hfin)

/-- Product-integral formula over `ι → ℝ` for any `Fintype ι`. -/
lemma integral_fintype_prod_real {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) :
    ∫ φ : ι → ℝ, (∏ i : ι, f i (φ i)) = ∏ i : ι, ∫ t : ℝ, f i t := by
  classical
  have hvol : (volume : Measure (ι → ℝ)) = Measure.pi (fun _ : ι => (volume : Measure ℝ)) := rfl
  rw [hvol]
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e)
      (Measure.pi fun _ : Fin (Fintype.card ι) => (volume : Measure ℝ))
      (Measure.pi fun _ : ι => (volume : Measure ℝ)) :=
    MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) e
  have haux : ∀ {n : ℕ} (g : Fin n → ℝ → ℝ),
      ∫ u : Fin n → ℝ, (∏ i : Fin n, g i (u i)) ∂(Measure.pi fun _ : Fin n => (volume : Measure ℝ)) =
        ∏ i : Fin n, ∫ t : ℝ, g i t := by
    intro n; induction n with
    | zero => intro _; simp [Measure.real_def]
    | succ m ih =>
      intro g
      have hsucc := (MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (m + 1) => (volume : Measure ℝ)) 0).symm
      rw [← hsucc.integral_comp' (g := fun u => ∏ i, g i (u i))]
      have hcon : (fun q : ℝ × (Fin m → ℝ) =>
          ∏ i : Fin (m + 1), g i ((MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) 0).symm q i)) =
          fun q => g 0 q.1 * ∏ i : Fin m, g i.succ (q.2 i) := funext fun q => by
        simp [Fin.prod_univ_succ, MeasurableEquiv.piFinSuccAbove]
      rw [hcon, integral_prod_mul (μ := (volume : Measure ℝ))
          (ν := Measure.pi fun _ : Fin m => (volume : Measure ℝ))
          (f := g 0) (g := fun x : Fin m → ℝ => ∏ i : Fin m, g i.succ (x i)),
        ih (fun i => g i.succ), Fin.prod_univ_succ]
  rw [← hmp.integral_comp' (g := fun φ => ∏ i : ι, f i (φ i))]
  have hcon : (fun u : Fin (Fintype.card ι) → ℝ =>
      ∏ i : ι, f i ((MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e u) i)) =
      fun u => ∏ i : Fin (Fintype.card ι), f (e i) (u i) := funext fun u =>
    (Fintype.prod_equiv e (fun i => f (e i) (u i)) _ fun i => by simp [MeasurableEquiv.piCongrLeft]).symm
  rw [hcon, haux (fun i => f (e i)), Fintype.prod_equiv e (fun i => ∫ t, f (e i) t) (fun j => ∫ t, f j t) (fun _ => rfl)]

lemma integrable_exp_neg_sq_mul_abs_pow {a : ℝ} (ha : 0 < a) (k : ℕ) :
    Integrable (fun t : ℝ => |t| ^ k * Real.exp (-a * t ^ 2)) volume := by
  have hhalf : 0 < a / 2 := half_pos ha
  have hdom : Integrable (fun t : ℝ => ((k.factorial : ℝ) / (a / 2) ^ k + 1) * Real.exp (-(a / 2) * t ^ 2)) volume :=
    (integrable_exp_neg_mul_sq hhalf).const_mul _
  refine hdom.mono' ((continuous_abs.pow k).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (abs_nonneg t) k) (Real.exp_pos _).le)]
  have hpow_le : |t| ^ k ≤ ((k.factorial : ℝ) / (a / 2) ^ k + 1) * Real.exp ((a / 2) * t ^ 2) := by
    by_cases ht1 : |t| ≤ 1
    · have h1 : |t| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg t) ht1
      have he1 : 1 ≤ Real.exp ((a / 2) * t ^ 2) := Real.one_le_exp (by positivity)
      have hc1 : (1 : ℝ) ≤ (k.factorial : ℝ) / (a / 2) ^ k + 1 := by
        linarith [show (0 : ℝ) ≤ (k.factorial : ℝ) / (a / 2) ^ k by positivity]
      nlinarith
    · push Not at ht1
      have ht2 : |t| ≤ t ^ 2 := by nlinarith [sq_abs t]
      have hterm := Real.pow_div_factorial_le_exp ((a / 2) * t ^ 2) (by positivity) k
      have h1 : |t| ^ k ≤ (t ^ 2) ^ k := pow_le_pow_left₀ (abs_nonneg t) ht2 k
      have h2 : (a / 2) ^ k * (t ^ 2) ^ k / (k.factorial : ℝ) ≤ Real.exp ((a / 2) * t ^ 2) := by
        simpa [mul_pow] using hterm
      have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have ha_pos : (0 : ℝ) < (a / 2) ^ k := pow_pos hhalf k
      have h3 : (t ^ 2) ^ k ≤ ((k.factorial : ℝ) / (a / 2) ^ k) * Real.exp ((a / 2) * t ^ 2) := by
        rw [div_le_iff₀ hfac_pos] at h2
        rw [div_mul_eq_mul_div, le_div_iff₀ ha_pos]; linarith
      nlinarith [Real.exp_pos ((a / 2) * t ^ 2)]
  calc |t| ^ k * Real.exp (-a * t ^ 2)
      ≤ (((k.factorial : ℝ) / (a / 2) ^ k + 1) * Real.exp ((a / 2) * t ^ 2)) * Real.exp (-a * t ^ 2) :=
        mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
    _ = ((k.factorial : ℝ) / (a / 2) ^ k + 1) * Real.exp (-(a / 2) * t ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

/-- Integrability of the periodic lattice Boltzmann weight `exp(-S(φ))` for all `κ ≥ 0, m_γ > 0`. -/
theorem integrable_latCosineWeight {N : ℕ} {κ m_γ : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m_γ) (μ β θ : ℝ) :
    Integrable (latCosineWeight (N := N) κ m_γ μ β θ) (volume : Measure (LatField N)) := by
  have hdom := integrable_fintype_prod_real (ι := Lat2D N)
    (fun _ t => Real.exp |μ| * Real.exp (-(m_γ ^ 2 / 2) * t ^ 2))
    (fun _ => (integrable_exp_neg_mul_sq (by positivity : 0 < m_γ ^ 2 / 2)).const_mul _)
  refine hdom.mono' (continuous_latCosineWeight κ m_γ μ β θ).aestronglyMeasurable
    (Eventually.of_forall fun φ => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (latCosineWeight_pos κ m_γ μ β θ φ)]
  have hprod : ∏ x : Lat2D N, Real.exp |μ| * Real.exp (-(m_γ ^ 2 / 2) * (φ x) ^ 2) =
      Real.exp (∑ x : Lat2D N, (|μ| + -(m_γ ^ 2 / 2) * (φ x) ^ 2)) := by
    rw [Real.exp_sum]; exact Finset.prod_congr rfl fun x _ => (Real.exp_add _ _).symm
  rw [hprod]; unfold latCosineWeight latCosineAction
  refine Real.exp_le_exp.mpr ?_
  have hkin := latKinAction_nonneg hκ φ
  have hsite : -∑ x : Lat2D N, cosineSitePot m_γ μ β θ (φ x) ≤
      ∑ x : Lat2D N, (|μ| + -(m_γ ^ 2 / 2) * (φ x) ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    unfold cosineSitePot
    have hcos : μ * Real.cos (β * φ x - θ) ≤ |μ| :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg μ) (Real.abs_cos_le_one _))
    linarith
  linarith

/-- Partition function `Z_N(κ, m_γ, μ, β, θ) = ∫ exp(-S(φ)) dφ`. -/
def latCosineZ (N : ℕ) (κ m_γ μ β θ : ℝ) : ℝ :=
  ∫ φ : LatField N, latCosineWeight κ m_γ μ β θ φ

/-- Strict positivity of the finite-volume partition function `Z_N > 0`. -/
theorem latCosineZ_pos (N : ℕ) {κ m_γ : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m_γ) (μ β θ : ℝ) :
    0 < latCosineZ N κ m_γ μ β θ := by
  unfold latCosineZ
  let box : Set (LatField N) := Set.univ.pi fun _ : Lat2D N => Set.Icc (-1 : ℝ) 1
  have hbox_meas : MeasurableSet box := MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hbox_vol : (volume : Measure (LatField N)) box = (2 : ℝ≥0∞) ^ Fintype.card (Lat2D N) := by
    have hvol : (volume : Measure (LatField N)) = Measure.pi (fun _ : Lat2D N => (volume : Measure ℝ)) := rfl
    rw [hvol, Measure.pi_pi]
    simp [Real.volume_Icc, show (1 : ℝ) - (-1) = 2 by norm_num]
  set c_low : ℝ := Real.exp (-((4 * κ + m_γ ^ 2 / 2 + |μ|) * (Fintype.card (Lat2D N) : ℝ)))
  have hclow_pos : 0 < c_low := Real.exp_pos _
  have hlow : ∀ φ ∈ box, c_low ≤ latCosineWeight κ m_γ μ β θ φ := fun φ hφ => by
    have hφ_bd : ∀ x : Lat2D N, |φ x| ≤ 1 := fun x => abs_le.mpr (hφ x (Set.mem_univ x))
    unfold latCosineWeight latCosineAction latKinAction cosineSitePot
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have hkin : (κ / 2) * ∑ x : Lat2D N,
        ((φ (finSuccMod x.1, x.2) - φ x) ^ 2 + (φ (x.1, finSuccMod x.2) - φ x) ^ 2) ≤
        4 * κ * (Fintype.card (Lat2D N) : ℝ) := by
      have hterm : ∀ x : Lat2D N, (φ (finSuccMod x.1, x.2) - φ x) ^ 2 + (φ (x.1, finSuccMod x.2) - φ x) ^ 2 ≤ 8 := fun x => by
        have h1 : |φ (finSuccMod x.1, x.2) - φ x| ≤ 2 := (abs_sub _ _).trans (by linarith [hφ_bd (finSuccMod x.1, x.2), hφ_bd x])
        have h2 : |φ (x.1, finSuccMod x.2) - φ x| ≤ 2 := (abs_sub _ _).trans (by linarith [hφ_bd (x.1, finSuccMod x.2), hφ_bd x])
        nlinarith [sq_abs (φ (finSuccMod x.1, x.2) - φ x), sq_abs (φ (x.1, finSuccMod x.2) - φ x),
          abs_nonneg (φ (finSuccMod x.1, x.2) - φ x), abs_nonneg (φ (x.1, finSuccMod x.2) - φ x)]
      calc (κ / 2) * ∑ x : Lat2D N, ((φ (finSuccMod x.1, x.2) - φ x) ^ 2 + (φ (x.1, finSuccMod x.2) - φ x) ^ 2)
          ≤ (κ / 2) * ∑ _x : Lat2D N, (8 : ℝ) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hterm x) (by linarith)
        _ = 4 * κ * (Fintype.card (Lat2D N) : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    have hpot : ∑ x : Lat2D N, ((1 / 2) * m_γ ^ 2 * (φ x) ^ 2 - μ * Real.cos (β * φ x - θ)) ≤
        (m_γ ^ 2 / 2 + |μ|) * (Fintype.card (Lat2D N) : ℝ) := by
      calc ∑ x : Lat2D N, ((1 / 2) * m_γ ^ 2 * (φ x) ^ 2 - μ * Real.cos (β * φ x - θ))
          ≤ ∑ _x : Lat2D N, (m_γ ^ 2 / 2 + |μ|) := Finset.sum_le_sum fun x _ => by
            have hsq : (φ x) ^ 2 ≤ 1 := by nlinarith [sq_abs (φ x), hφ_bd x, abs_nonneg (φ x)]
            have hcos : -(μ * Real.cos (β * φ x - θ)) ≤ |μ| :=
              (neg_le_abs _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg μ) (Real.abs_cos_le_one _))
            nlinarith [sq_nonneg m_γ]
        _ = (m_γ ^ 2 / 2 + |μ|) * (Fintype.card (Lat2D N) : ℝ) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    linarith
  have hint := integrable_latCosineWeight (N := N) hκ hm μ β θ
  have hfin : (volume : Measure (LatField N)) box ≠ ⊤ := by rw [hbox_vol]; exact ENNReal.pow_ne_top (by norm_num)
  have hset_le : ∫ φ in box, c_low ≤ ∫ φ in box, latCosineWeight κ m_γ μ β θ φ :=
    setIntegral_mono_on (integrableOn_const hfin) hint.integrableOn hbox_meas hlow
  have hfull := setIntegral_le_integral (s := box) hint (Eventually.of_forall fun φ => (latCosineWeight_pos κ m_γ μ β θ φ).le)
  rw [setIntegral_const, smul_eq_mul, Measure.real_def, hbox_vol, ENNReal.toReal_pow] at hset_le
  simp only [ENNReal.toReal_ofNat] at hset_le
  exact lt_of_lt_of_le (mul_pos (pow_pos zero_lt_two _) hclow_pos) (hset_le.trans hfull)

/-- Periodic 2D lattice massive cosine-perturbed Gibbs probability measure on `LatField N`. -/
def latCosineMeasure (N : ℕ) (κ m_γ μ β θ : ℝ) : Measure (LatField N) :=
  (volume : Measure (LatField N)).withDensity
    (fun φ => ENNReal.ofReal (latCosineWeight κ m_γ μ β θ φ / latCosineZ N κ m_γ μ β θ))

lemma isProbabilityMeasure_latCosineMeasure (N : ℕ) {κ m_γ : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m_γ)
    (μ β θ : ℝ) : IsProbabilityMeasure (latCosineMeasure N κ m_γ μ β θ) := by
  refine ⟨?_⟩; unfold latCosineMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hZ := latCosineZ_pos N hκ hm μ β θ
  have hint := (integrable_latCosineWeight (N := N) hκ hm μ β θ).div_const (latCosineZ N κ m_γ μ β θ)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun φ => div_nonneg (latCosineWeight_pos κ m_γ μ β θ φ).le hZ.le),
    integral_div]
  change ENNReal.ofReal (latCosineZ N κ m_γ μ β θ / latCosineZ N κ m_γ μ β θ) = 1
  rw [div_self hZ.ne', ENNReal.ofReal_one]

/-- Integrability of any site power `|φ x|^k` under `latCosineMeasure`. -/
theorem integrable_abs_pow_latCosineMeasure {N : ℕ} {κ m_γ : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m_γ)
    (μ β θ : ℝ) (x : Lat2D N) (k : ℕ) :
    Integrable (fun φ : LatField N => |φ x| ^ k) (latCosineMeasure N κ m_γ μ β θ) := by
  have hZ := latCosineZ_pos N hκ hm μ β θ
  unfold latCosineMeasure
  have hdens_nn : ∀ φ : LatField N, 0 ≤ latCosineWeight κ m_γ μ β θ φ / latCosineZ N κ m_γ μ β θ := fun φ =>
    div_nonneg (latCosineWeight_pos κ m_γ μ β θ φ).le hZ.le
  rw [show (fun φ => ENNReal.ofReal (latCosineWeight κ m_γ μ β θ φ / latCosineZ N κ m_γ μ β θ)) =
      fun φ => ((Real.toNNReal (latCosineWeight κ m_γ μ β θ φ / latCosineZ N κ m_γ μ β θ) : ℝ≥0) : ℝ≥0∞) from rfl,
    integrable_withDensity_iff_integrable_smul₀
      ((continuous_latCosineWeight κ m_γ μ β θ).div_const _).measurable.real_toNNReal.aemeasurable]
  have hprod_int := integrable_fintype_prod_real (ι := Lat2D N)
    (fun y t => if y = x then Real.exp |μ| * (|t| ^ k * Real.exp (-(m_γ ^ 2 / 2) * t ^ 2))
                else Real.exp |μ| * Real.exp (-(m_γ ^ 2 / 2) * t ^ 2))
    (fun y => by
      by_cases hy : y = x
      · simp only [hy, ↓reduceIte]
        exact (integrable_exp_neg_sq_mul_abs_pow (by positivity : 0 < m_γ ^ 2 / 2) k).const_mul _
      · simp only [hy, ↓reduceIte]
        exact (integrable_exp_neg_mul_sq (by positivity : 0 < m_γ ^ 2 / 2)).const_mul _)
  refine (hprod_int.div_const (latCosineZ N κ m_γ μ β θ)).mono'
    ((((continuous_latCosineWeight κ m_γ μ β θ).div_const (latCosineZ N κ m_γ μ β θ)).measurable.real_toNNReal.coe_nnreal_real.mul
      ((continuous_abs.comp (continuous_apply x)).pow k).measurable).aestronglyMeasurable.congr
      (Eventually.of_forall fun φ => by simp [NNReal.smul_def]))
    (Eventually.of_forall fun φ => ?_)
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (hdens_nn φ), smul_eq_mul, Real.norm_eq_abs, div_mul_eq_mul_div]
  rw [abs_of_nonneg (div_nonneg (mul_nonneg (latCosineWeight_pos _ _ _ _ _ _).le (pow_nonneg (abs_nonneg _) _)) hZ.le)]
  refine div_le_div_of_nonneg_right ?_ hZ.le
  have hsplit : ∏ y : Lat2D N, (if y = x then Real.exp |μ| * (|φ y| ^ k * Real.exp (-(m_γ ^ 2 / 2) * (φ y) ^ 2))
        else Real.exp |μ| * Real.exp (-(m_γ ^ 2 / 2) * (φ y) ^ 2)) =
      |φ x| ^ k * ∏ y : Lat2D N, (Real.exp |μ| * Real.exp (-(m_γ ^ 2 / 2) * (φ y) ^ 2)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x),
      ← Finset.mul_prod_erase Finset.univ (fun y => Real.exp |μ| * Real.exp (-(m_γ ^ 2 / 2) * (φ y) ^ 2)) (Finset.mem_univ x)]
    simp only [↓reduceIte]
    have hrest : ∏ y ∈ Finset.univ.erase x, (if y = x then Real.exp |μ| * (|φ y| ^ k * Real.exp (-(m_γ ^ 2 / 2) * (φ y) ^ 2))
        else Real.exp |μ| * Real.exp (-(m_γ ^ 2 / 2) * (φ y) ^ 2)) =
        ∏ y ∈ Finset.univ.erase x, (Real.exp |μ| * Real.exp (-(m_γ ^ 2 / 2) * (φ y) ^ 2)) :=
      Finset.prod_congr rfl fun y hy => by rw [if_neg (Finset.mem_erase.mp hy).1]
    rw [hrest]; ring
  rw [hsplit, mul_comm (latCosineWeight _ _ _ _ _ _)]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (abs_nonneg _) _)
  have hprod_eq : ∏ y : Lat2D N, (Real.exp |μ| * Real.exp (-(m_γ ^ 2 / 2) * (φ y) ^ 2)) =
      Real.exp (∑ y : Lat2D N, (|μ| + -(m_γ ^ 2 / 2) * (φ y) ^ 2)) := by
    rw [Real.exp_sum]; exact Finset.prod_congr rfl fun y _ => (Real.exp_add _ _).symm
  rw [hprod_eq]; unfold latCosineWeight latCosineAction
  refine Real.exp_le_exp.mpr ?_
  have hkin := latKinAction_nonneg hκ φ
  have hsite : -∑ y : Lat2D N, cosineSitePot m_γ μ β θ (φ y) ≤
      ∑ y : Lat2D N, (|μ| + -(m_γ ^ 2 / 2) * (φ y) ^ 2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun y _ => ?_
    unfold cosineSitePot
    have hcos : μ * Real.cos (β * φ y - θ) ≤ |μ| :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg μ) (Real.abs_cos_le_one _))
    linarith
  linarith

/-! ### Exact Symmetries of `latCosineMeasure` -/

lemma measurePreserving_neg_latVol (N : ℕ) :
    MeasurePreserving (fun φ : LatField N => -φ) (volume : Measure (LatField N)) (volume : Measure (LatField N)) := by
  have hm : Measurable (fun φ : LatField N => -φ) := measurable_pi_lambda _ fun x => (measurable_pi_apply x).neg
  refine ⟨hm, ?_⟩
  have hvol : (volume : Measure (LatField N)) = Measure.pi (fun _ : Lat2D N => (volume : Measure ℝ)) := rfl
  rw [hvol]
  symm; refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun φ : LatField N => -φ) ⁻¹' Set.univ.pi s = Set.univ.pi fun x => Neg.neg ⁻¹' (s x) := by
    ext φ; simp
  rw [hpre, Measure.pi_pi]
  exact Finset.prod_congr rfl fun x _ => (Measure.measurePreserving_neg volume).measure_preimage (hs x).nullMeasurableSet

/-- Exact CP equivariance: field negation `φ ↦ -φ` maps `latCosineMeasure ... θ` to `latCosineMeasure ... (-θ)`. -/
theorem latCosineMeasure_map_neg (N : ℕ) (κ m_γ μ β θ : ℝ) :
    (latCosineMeasure N κ m_γ μ β θ).map (fun φ : LatField N => -φ) =
      latCosineMeasure N κ m_γ μ β (-θ) := by
  have hmp := measurePreserving_neg_latVol N
  have hact : ∀ φ : LatField N, latCosineAction κ m_γ μ β θ (-φ) = latCosineAction κ m_γ μ β (-θ) φ := fun φ => by
    unfold latCosineAction latKinAction
    congr 1
    · congr 1; exact Finset.sum_congr rfl fun x _ => by simp only [Pi.neg_apply]; ring
    · exact Finset.sum_congr rfl fun x _ => cosineSitePot_neg m_γ μ β θ (φ x)
  have hwt : ∀ φ : LatField N, latCosineWeight κ m_γ μ β θ (-φ) = latCosineWeight κ m_γ μ β (-θ) φ := fun φ => by
    unfold latCosineWeight; rw [hact φ]
  have hZ : latCosineZ N κ m_γ μ β θ = latCosineZ N κ m_γ μ β (-θ) := by
    unfold latCosineZ
    rw [← hmp.integral_comp' (f := MeasurableEquiv.neg (LatField N)) (g := latCosineWeight κ m_γ μ β θ)]
    exact integral_congr_ae (Eventually.of_forall fun φ => by simpa [MeasurableEquiv.neg] using hwt φ)
  ext s hs
  rw [Measure.map_apply hmp.measurable hs]
  unfold latCosineMeasure
  rw [withDensity_apply _ (hmp.measurable hs), withDensity_apply _ hs, hZ,
    ← lintegral_indicator (hmp.measurable hs), ← lintegral_indicator hs]
  let f : LatField N → ℝ≥0∞ := fun φ =>
    ENNReal.ofReal (latCosineWeight κ m_γ μ β θ φ / latCosineZ N κ m_γ μ β (-θ))
  have hind : ((fun φ : LatField N => -φ) ⁻¹' s).indicator f =
      fun φ => s.indicator (fun y => f (-y)) (-φ) := funext fun φ => by
    by_cases hφ : -φ ∈ s
    · rw [Set.indicator_of_mem hφ, Set.indicator_of_mem (show φ ∈ (fun φ : LatField N => -φ) ⁻¹' s from hφ), neg_neg]
    · rw [Set.indicator_of_notMem hφ, Set.indicator_of_notMem (show φ ∉ (fun φ : LatField N => -φ) ⁻¹' s from hφ)]
  change ∫⁻ φ, ((fun φ : LatField N => -φ) ⁻¹' s).indicator f φ = _
  rw [hind, hmp.lintegral_comp_emb (MeasurableEquiv.neg (LatField N)).measurableEmbedding
    (s.indicator fun y => f (-y))]
  refine lintegral_congr fun φ => ?_
  by_cases hφ : φ ∈ s
  · simp [Set.indicator_of_mem hφ, f, hwt φ]
  · simp [Set.indicator_of_notMem hφ]

/-- Exact `2π`-periodicity of `latCosineMeasure` in `θ`. -/
theorem latCosineMeasure_add_two_pi (N : ℕ) (κ m_γ μ β θ : ℝ) :
    latCosineMeasure N κ m_γ μ β (θ + 2 * Real.pi) = latCosineMeasure N κ m_γ μ β θ := by
  have hact : latCosineAction (N := N) κ m_γ μ β (θ + 2 * Real.pi) = latCosineAction κ m_γ μ β θ :=
    funext fun φ => by
      unfold latCosineAction; congr 1
      exact Finset.sum_congr rfl fun x _ => cosineSitePot_add_two_pi m_γ μ β θ (φ x)
  unfold latCosineMeasure latCosineZ latCosineWeight
  rw [hact]

/-- Exact CP invariance of `latCosineMeasure` at `θ = π` and `θ = 0`. -/
theorem latCosineMeasure_cp_pi (N : ℕ) (κ m_γ μ β : ℝ) :
    (latCosineMeasure N κ m_γ μ β Real.pi).map (fun φ : LatField N => -φ) =
      latCosineMeasure N κ m_γ μ β Real.pi := by
  rw [latCosineMeasure_map_neg, ← latCosineMeasure_add_two_pi N κ m_γ μ β (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring]

theorem latCosineMeasure_cp_zero (N : ℕ) (κ m_γ μ β : ℝ) :
    (latCosineMeasure N κ m_γ μ β 0).map (fun φ : LatField N => -φ) =
      latCosineMeasure N κ m_γ μ β 0 := by
  simpa using latCosineMeasure_map_neg N κ m_γ μ β 0

/-- Exact vanishing of the one-point function `∫ φ x = 0` under the symmetric periodic measure
at `θ = π` (and `θ = 0`) for all `κ ≥ 0, m_γ > 0, μ, β ∈ ℝ`. -/
theorem integral_site_eq_zero_at_pi {N : ℕ} (κ m_γ μ β : ℝ) (x : Lat2D N) :
    ∫ φ : LatField N, φ x ∂latCosineMeasure N κ m_γ μ β Real.pi = 0 := by
  have hmp : MeasurePreserving (fun φ : LatField N => -φ)
      (latCosineMeasure N κ m_γ μ β Real.pi) (latCosineMeasure N κ m_γ μ β Real.pi) :=
    ⟨measurable_pi_lambda _ fun y => (measurable_pi_apply y).neg, latCosineMeasure_cp_pi N κ m_γ μ β⟩
  have h1 : ∫ φ : LatField N, φ x ∂latCosineMeasure N κ m_γ μ β Real.pi =
      ∫ φ : LatField N, (-φ) x ∂latCosineMeasure N κ m_γ μ β Real.pi :=
    (hmp.integral_comp' (f := MeasurableEquiv.neg (LatField N)) (g := fun φ : LatField N => φ x)).symm
  have h2 : ∫ φ : LatField N, (-φ) x ∂latCosineMeasure N κ m_γ μ β Real.pi =
      -(∫ φ : LatField N, φ x ∂latCosineMeasure N κ m_γ μ β Real.pi) := by
    simp only [Pi.neg_apply, integral_neg]
  linarith

/-- Torus coordinate shift bijection on `Lat2D N`. -/
def latShiftSite {N : ℕ} (a x : Lat2D N) : Lat2D N :=
  (⟨(x.1.1 + a.1.1) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 x.1)⟩,
   ⟨(x.2.1 + a.2.1) % N, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by subst h; exact Fin.elim0 x.2)⟩)

/-- Coordinate permutation invariance of `latCosineMeasure` for any lattice automorphism preserving
nearest-neighbor bonds (covers torus translations, reflections, and coordinate swap). -/
theorem latCosineMeasure_map_equiv {N : ℕ} (e : Lat2D N ≃ Lat2D N) (κ m_γ μ β θ : ℝ)
    (hkin : ∀ φ : LatField N, latKinAction κ (fun x => φ (e x)) = latKinAction κ φ) :
    (latCosineMeasure N κ m_γ μ β θ).map (fun φ : LatField N => fun x => φ (e x)) =
      latCosineMeasure N κ m_γ μ β θ := by
  let E : LatField N ≃ᵐ LatField N := (MeasurableEquiv.piCongrLeft (fun _ : Lat2D N => ℝ) e).symm
  have hE_eq : (fun φ : LatField N => fun x => φ (e x)) = E := rfl
  have hmp : MeasurePreserving E (volume : Measure (LatField N)) (volume : Measure (LatField N)) :=
    (MeasureTheory.volume_measurePreserving_piCongrLeft (fun _ : Lat2D N => ℝ) e).symm
  have hact : ∀ φ : LatField N, latCosineAction κ m_γ μ β θ (E φ) = latCosineAction κ m_γ μ β θ φ := fun φ => by
    unfold latCosineAction
    have hk : latKinAction κ (E φ) = latKinAction κ φ := hkin φ
    rw [hk]; congr 1
    exact Fintype.sum_equiv e (fun x => cosineSitePot m_γ μ β θ (φ (e x)))
      (fun y => cosineSitePot m_γ μ β θ (φ y)) (fun _ => rfl)
  have hwt : ∀ φ : LatField N, latCosineWeight κ m_γ μ β θ (E φ) = latCosineWeight κ m_γ μ β θ φ := fun φ => by
    unfold latCosineWeight; rw [hact φ]
  rw [hE_eq]
  ext s hs
  rw [Measure.map_apply hmp.measurable hs]
  unfold latCosineMeasure
  rw [withDensity_apply _ (hmp.measurable hs), withDensity_apply _ hs,
    ← lintegral_indicator (hmp.measurable hs), ← lintegral_indicator hs]
  let f : LatField N → ℝ≥0∞ := fun φ =>
    ENNReal.ofReal (latCosineWeight κ m_γ μ β θ φ / latCosineZ N κ m_γ μ β θ)
  have hind : (E ⁻¹' s).indicator f = fun φ => s.indicator (fun y => f (E.symm y)) (E φ) := funext fun φ => by
    by_cases hφ : E φ ∈ s
    · simp [Set.indicator_of_mem hφ, Set.indicator_of_mem (show φ ∈ E ⁻¹' s from hφ)]
    · simp [Set.indicator_of_notMem hφ, Set.indicator_of_notMem (show φ ∉ E ⁻¹' s from hφ)]
  change ∫⁻ φ, (E ⁻¹' s).indicator f φ = _
  rw [hind, hmp.lintegral_comp_emb E.measurableEmbedding (s.indicator fun y => f (E.symm y))]
  refine lintegral_congr fun φ => ?_
  by_cases hφ : φ ∈ s
  · simp only [Set.indicator_of_mem hφ, f]
    have hwt_sym : latCosineWeight κ m_γ μ β θ (E.symm φ) = latCosineWeight κ m_γ μ β θ φ := by
      have := hwt (E.symm φ); simpa using this.symm
    rw [hwt_sym]
  · simp [Set.indicator_of_notMem hφ]

/-! ### Finite-Box Boundary-Condition Gibbs Specification on `V ⊆ ℤ²` -/

/-- Nearest-neighbor list of `x ∈ ℤ²` (4 neighbors). -/
def z2Nbrs (x : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(x.1 + 1, x.2), (x.1 - 1, x.2), (x.1, x.2 + 1), (x.1, x.2 - 1)}

/-- Finite-box Euclidean action on `V ⊆ ℤ²` with boundary configuration `η : ℤ² → ℝ`. -/
def latBoxBCAction (V : Finset (ℤ × ℤ)) (κ m_γ μ β θ : ℝ) (η : ℤ × ℤ → ℝ) (φ : V → ℝ) : ℝ :=
  let extφ : ℤ × ℤ → ℝ := fun z => if hz : z ∈ V then φ ⟨z, hz⟩ else η z
  (κ / 4) * (∑ x ∈ V, ∑ y ∈ z2Nbrs x, if y ∈ V then (extφ x - extφ y) ^ 2 else 2 * (extφ x - η y) ^ 2) +
    ∑ x : V, cosineSitePot m_γ μ β θ (φ x)

/-- Finite-box boundary-condition Gibbs probability measure on `V → ℝ`. -/
def latBoxBCWeight (V : Finset (ℤ × ℤ)) (κ m_γ μ β θ : ℝ) (η : ℤ × ℤ → ℝ) (φ : V → ℝ) : ℝ :=
  Real.exp (-latBoxBCAction V κ m_γ μ β θ η φ)

def latBoxBCZ (V : Finset (ℤ × ℤ)) (κ m_γ μ β θ : ℝ) (η : ℤ × ℤ → ℝ) : ℝ :=
  ∫ φ : V → ℝ, latBoxBCWeight V κ m_γ μ β θ η φ

def latBoxBCMeasure (V : Finset (ℤ × ℤ)) (κ m_γ μ β θ : ℝ) (η : ℤ × ℤ → ℝ) : Measure (V → ℝ) :=
  (volume : Measure (V → ℝ)).withDensity
    (fun φ => ENNReal.ofReal (latBoxBCWeight V κ m_γ μ β θ η φ / latBoxBCZ V κ m_γ μ β θ η))

end

end SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D
