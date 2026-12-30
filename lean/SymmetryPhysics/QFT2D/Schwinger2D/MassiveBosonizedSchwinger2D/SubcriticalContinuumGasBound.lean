/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D.HadamardSubadditive
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D.TorusHeatConvolution
import SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization.TwistAveragedTorusBosonization

/-!
# Subcritical (`0 ≤ β² < 4π`) Continuum Neutral Coulomb-Gas Moment Bound on `T²`

Combines the exact all-`n` pointwise Fay–Szegő identity (`twistWeighted_det_twistedSzegoDimless_sq`)
at two fixed boundary twists `α_A = (1/2, 1/2)` and `α_B = (1/2, 0)` with the complex Hadamard
inequality and `γ = β² / (4π) < 1` subadditivity (`HadamardSubadditive.lean`) to prove the
all-order continuum neutral Coulomb-gas moment bound on `(T²)^n × (T²)^n`:

1. **Two-twist positive lower bound (`exists_twoTwist_detFlat_pos_lower`, `exists_detFlat_upper`):**
   `detFlat 1 1 (0, 0) (twistA + s) + detFlat 1 1 (0, 0) (twistB + s) ≥ c₀ > 0` and
   `detFlat 1 1 (0, 0) s ≤ M_det` globally on `ℝ²`.
2. **All-`n` continuum neutral-gas moment bound (`torusPowUnit`,
   `exists_torusCoulombGas_rpow_bound`):** for every `n : ℕ` and `β² < 4π` (`γ = β² / (4π)`),
   `∫_{(T²)^n × (T²)^n} (Z_gas^{T²}(x, y))^γ dx dy ≤ K₀(β) · (C_gas(β))^n · n^n`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D
open SymmetryPhysics.QFT2D.Schwinger2D
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral
open SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization

noncomputable section

/-! ### 1. Two-Twist Positive Lower Bound and Global Upper Bound on `detFlat` -/

/-- First fixed torus boundary twist `α_A = (1/2, 1/2)` (antiperiodic). -/
def twistA : ℝ × ℝ := (1 / 2, 1 / 2)

/-- Second fixed torus boundary twist `α_B = (1/2, 0)`. -/
def twistB : ℝ × ℝ := (1 / 2, 0)

private lemma detFlat_shift_int (s : ℝ × ℝ) (m n : ℤ) :
    detFlat 1 1 (0, 0) (s.1 + (m : ℝ), s.2 + (n : ℝ)) = detFlat 1 1 (0, 0) s := by
  have h1 : ∀ (k : ℤ) (a b : ℝ), detFlat 1 1 (0, 0) (a + (k : ℝ), b) = detFlat 1 1 (0, 0) (a, b) := fun k a b => by
    induction k using Int.induction_on with
    | zero => simp
    | succ r ih =>
      have hs : detFlat 1 1 (0, 0) (a + (((r : ℤ) + 1 : ℤ) : ℝ), b) =
          detFlat 1 1 (0, 0) ((a + ((r : ℤ) : ℝ)) + 1, b) :=
        congrArg (detFlat 1 1 (0, 0)) (Prod.ext (by push_cast; ring) rfl)
      rw [hs, (detFlat_periodic zero_lt_one zero_lt_one (0, 0) (a + ((r : ℤ) : ℝ), b)).1, ih]
    | pred r ih =>
      have hb := (detFlat_periodic zero_lt_one zero_lt_one (0, 0) (a + (((-r - 1 : ℤ) : ℝ)), b)).1
      rw [show a + (((-r - 1 : ℤ) : ℝ)) + 1 = a + ((-r : ℤ) : ℝ) by push_cast; ring, ih] at hb
      exact hb.symm
  have h2 : ∀ (k : ℤ) (a b : ℝ), detFlat 1 1 (0, 0) (a, b + (k : ℝ)) = detFlat 1 1 (0, 0) (a, b) := fun k a b => by
    induction k using Int.induction_on with
    | zero => simp
    | succ r ih =>
      have hs : detFlat 1 1 (0, 0) (a, b + (((r : ℤ) + 1 : ℤ) : ℝ)) =
          detFlat 1 1 (0, 0) (a, (b + ((r : ℤ) : ℝ)) + 1) :=
        congrArg (detFlat 1 1 (0, 0)) (Prod.ext rfl (by push_cast; ring))
      rw [hs, (detFlat_periodic zero_lt_one zero_lt_one (0, 0) (a, b + ((r : ℤ) : ℝ))).2, ih]
    | pred r ih =>
      have hb := (detFlat_periodic zero_lt_one zero_lt_one (0, 0) (a, b + (((-r - 1 : ℤ) : ℝ)))).2
      rw [show b + (((-r - 1 : ℤ) : ℝ)) + 1 = b + ((-r : ℤ) : ℝ) by push_cast; ring, ih] at hb
      exact hb.symm
  exact (h1 m s.1 (s.2 + (n : ℝ))).trans (h2 n s.1 s.2)

private lemma fract_pair_mem_unitSquare (s : ℝ × ℝ) :
    (Int.fract s.1, Int.fract s.2) ∈ unitSquare :=
  ⟨⟨Int.fract_nonneg s.1, (Int.fract_lt_one s.1).le⟩,
   ⟨Int.fract_nonneg s.2, (Int.fract_lt_one s.2).le⟩⟩

lemma notInComplexLattice_twistA :
    NotInComplexLattice (1 / 1) ((twistA.2 : ℂ) + Complex.I * ((1 / 1 : ℝ) : ℂ) * (twistA.1 : ℂ)) := by
  intro n m h
  have hre := congrArg Complex.re h
  simp only [twistA, div_one, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
    Complex.I_im, Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im, zero_mul, mul_zero,
    sub_zero, add_zero] at hre
  have h2z : (1 : ℤ) = 2 * n := by exact_mod_cast (show (1 : ℝ) = 2 * (n : ℝ) by linarith)
  omega

lemma notInComplexLattice_twistB :
    NotInComplexLattice (1 / 1) ((twistB.2 : ℂ) + Complex.I * ((1 / 1 : ℝ) : ℂ) * (twistB.1 : ℂ)) := by
  intro n m h
  have him := congrArg Complex.im h
  simp only [twistB, div_one, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
    Complex.I_im, Complex.ofReal_re, Complex.intCast_re, Complex.intCast_im, mul_zero, one_mul,
    zero_add] at him
  have h2z : (1 : ℤ) = 2 * m := by exact_mod_cast (show (1 : ℝ) = 2 * (m : ℝ) by linarith)
  omega

lemma detFlat_twistA_pos : 0 < detFlat 1 1 (0, 0) twistA := by
  refine lt_of_le_of_ne (detFlat_nonneg _ _ _ _) (fun h0 => ?_)
  rcases (detFlat_eq_zero_iff zero_lt_one zero_lt_one (0, 0) twistA).mp h0.symm with ⟨⟨m, hm⟩, _⟩
  simp only [twistA, zero_add] at hm
  have : (1 : ℤ) = 2 * m := by exact_mod_cast (show (1 : ℝ) = 2 * (m : ℝ) by linarith)
  omega

lemma detFlat_twistB_pos : 0 < detFlat 1 1 (0, 0) twistB := by
  refine lt_of_le_of_ne (detFlat_nonneg _ _ _ _) (fun h0 => ?_)
  rcases (detFlat_eq_zero_iff zero_lt_one zero_lt_one (0, 0) twistB).mp h0.symm with ⟨⟨m, hm⟩, _⟩
  simp only [twistB, zero_add] at hm
  have : (1 : ℤ) = 2 * m := by exact_mod_cast (show (1 : ℝ) = 2 * (m : ℝ) by linarith)
  omega

/-- Positive uniform lower bound for the two-twist sum
`detFlat 1 1 (0, 0) (twistA + s) + detFlat 1 1 (0, 0) (twistB + s)` on all of `ℝ²`. -/
theorem exists_twoTwist_detFlat_pos_lower :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ s : ℝ × ℝ,
      c₀ ≤ detFlat 1 1 (0, 0) (twistA.1 + s.1, twistA.2 + s.2) +
           detFlat 1 1 (0, 0) (twistB.1 + s.1, twistB.2 + s.2) := by
  let F : ℝ × ℝ → ℝ := fun s =>
    detFlat 1 1 (0, 0) (twistA.1 + s.1, twistA.2 + s.2) +
    detFlat 1 1 (0, 0) (twistB.1 + s.1, twistB.2 + s.2)
  have hcont : Continuous F :=
    ((continuous_detFlat zero_lt_one zero_lt_one (0, 0)).comp (by fun_prop)).add
      ((continuous_detFlat zero_lt_one zero_lt_one (0, 0)).comp (by fun_prop))
  have hne : (unitSquare : Set (ℝ × ℝ)).Nonempty := ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨s₀, _, hs₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn hne hcont.continuousOn
  have hpos : 0 < F s₀ := by
    refine lt_of_le_of_ne (add_nonneg (detFlat_nonneg _ _ _ _) (detFlat_nonneg _ _ _ _)) (fun h0 => ?_)
    have hA0 : detFlat 1 1 (0, 0) (twistA.1 + s₀.1, twistA.2 + s₀.2) = 0 :=
      le_antisymm (by linarith [detFlat_nonneg 1 1 (0, 0) (twistB.1 + s₀.1, twistB.2 + s₀.2)]) (detFlat_nonneg _ _ _ _)
    have hB0 : detFlat 1 1 (0, 0) (twistB.1 + s₀.1, twistB.2 + s₀.2) = 0 :=
      le_antisymm (by linarith [detFlat_nonneg 1 1 (0, 0) (twistA.1 + s₀.1, twistA.2 + s₀.2)]) (detFlat_nonneg _ _ _ _)
    rcases (detFlat_eq_zero_iff zero_lt_one zero_lt_one (0, 0) _).mp hA0 with ⟨_, ⟨n₁, hn₁⟩⟩
    rcases (detFlat_eq_zero_iff zero_lt_one zero_lt_one (0, 0) _).mp hB0 with ⟨_, ⟨n₂, hn₂⟩⟩
    simp only [twistA, twistB, zero_add] at hn₁ hn₂
    have : (1 : ℤ) = 2 * (n₁ - n₂) := by
      exact_mod_cast (show (1 : ℝ) = 2 * ((n₁ - n₂ : ℤ) : ℝ) by push_cast; linarith)
    omega
  refine ⟨F s₀, hpos, fun s => ?_⟩
  let s' : ℝ × ℝ := (Int.fract s.1, Int.fract s.2)
  have hper : F s = F s' := by
    dsimp only [F, s']
    have h1 := detFlat_shift_int (twistA.1 + Int.fract s.1, twistA.2 + Int.fract s.2) ⌊s.1⌋ ⌊s.2⌋
    have h2 := detFlat_shift_int (twistB.1 + Int.fract s.1, twistB.2 + Int.fract s.2) ⌊s.1⌋ ⌊s.2⌋
    have hf1 : Int.fract s.1 + (⌊s.1⌋ : ℝ) = s.1 := Int.fract_add_floor s.1
    have hf2 : Int.fract s.2 + (⌊s.2⌋ : ℝ) = s.2 := Int.fract_add_floor s.2
    have he1 : (twistA.1 + Int.fract s.1 + (⌊s.1⌋ : ℝ), twistA.2 + Int.fract s.2 + (⌊s.2⌋ : ℝ)) =
        (twistA.1 + s.1, twistA.2 + s.2) := Prod.ext (by linarith) (by linarith)
    have he2 : (twistB.1 + Int.fract s.1 + (⌊s.1⌋ : ℝ), twistB.2 + Int.fract s.2 + (⌊s.2⌋ : ℝ)) =
        (twistB.1 + s.1, twistB.2 + s.2) := Prod.ext (by linarith) (by linarith)
    rw [he1] at h1; rw [he2] at h2; rw [h1, h2]
  change F s₀ ≤ F s
  rw [hper]; exact hs₀ (fract_pair_mem_unitSquare s)

/-- Global upper bound on `detFlat 1 1 (0, 0)` on `ℝ²`. -/
theorem exists_detFlat_upper :
    ∃ M : ℝ, 0 < M ∧ ∀ s : ℝ × ℝ, detFlat 1 1 (0, 0) s ≤ M := by
  have hne : (unitSquare : Set (ℝ × ℝ)).Nonempty := ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩
  obtain ⟨s₀, _, hs₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn hne
    (continuous_detFlat zero_lt_one zero_lt_one (0, 0)).continuousOn
  refine ⟨detFlat 1 1 (0, 0) s₀ + 1, by linarith [detFlat_nonneg 1 1 (0, 0) s₀], fun s => ?_⟩
  let s' : ℝ × ℝ := (Int.fract s.1, Int.fract s.2)
  have hper : detFlat 1 1 (0, 0) s = detFlat 1 1 (0, 0) s' := by
    have h := detFlat_shift_int s' ⌊s.1⌋ ⌊s.2⌋
    have he : (s'.1 + (⌊s.1⌋ : ℝ), s'.2 + (⌊s.2⌋ : ℝ)) = s :=
      Prod.ext (Int.fract_add_floor s.1) (Int.fract_add_floor s.2)
    rwa [he] at h
  have hmax : detFlat 1 1 (0, 0) s' ≤ detFlat 1 1 (0, 0) s₀ := hs₀ (fract_pair_mem_unitSquare s)
  rw [hper]; linarith

/-- Pointwise `detFlat`-normalized Fay–Bosonization identity on the unit square torus `T²`. -/
lemma detFlat_mul_det_twistedSzego_sq {n : ℕ} (x y : Fin n → ℝ × ℝ)
    (hxx : ∀ i j : Fin n, i ≠ j → NotInTorusLattice 1 1 (x i - x j))
    (hyy : ∀ i j : Fin n, i ≠ j → NotInTorusLattice 1 1 (y i - y j))
    (hxy : ∀ i j : Fin n, NotInTorusLattice 1 1 (x i - y j))
    {α : ℝ × ℝ}
    (hα : NotInComplexLattice (1 / 1) ((α.2 : ℂ) + Complex.I * ((1 / 1 : ℝ) : ℂ) * (α.1 : ℂ))) :
    let δ₁ := ∑ k : Fin n, ((x k).2 - (y k).2)
    let δ₂ := ∑ k : Fin n, ((x k).1 - (y k).1)
    detFlat 1 1 (0, 0) α *
        ‖(Matrix.of fun i j : Fin n => twistedSzegoDimless 1 α (torusComplexCoord 1 (x i) - torusComplexCoord 1 (y j))).det‖ ^ 2 =
      detFlat 1 1 (0, 0) (α.1 + δ₁, α.2 + δ₂) * torusCoulombGasWeight 1 1 x y := by
  intro δ₁ δ₂
  have htw := twistWeighted_det_twistedSzegoDimless_sq zero_lt_one zero_lt_one x y hxx hyy hxy hα
  dsimp only at htw; simp only [div_one, mul_one, Complex.ofReal_one] at htw
  have hη : 0 < dedekindEtaRect 1 ^ 2 := sq_pos_of_pos (dedekindEtaRect_pos zero_lt_one)
  have hdet_eq : ∀ a : ℝ × ℝ,
      Real.exp (-2 * Real.pi * a.1 ^ 2) * ‖jacobiTheta1Rect 1 ((a.2 : ℂ) + Complex.I * (a.1 : ℂ))‖ ^ 2 =
        dedekindEtaRect 1 ^ 2 * detFlat 1 1 (0, 0) a := fun a => by
    unfold detFlat
    simp only [div_one, zero_add, Complex.ofReal_one, mul_one, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (dedekindEtaRect_pos zero_lt_one).le, div_pow]
    field_simp [(dedekindEtaRect_pos zero_lt_one).ne']
  have hsum_z : ((α.2 : ℂ) + Complex.I * (α.1 : ℂ)) +
      ∑ k : Fin n, (torusComplexCoord 1 (x k) - torusComplexCoord 1 (y k)) =
      (((α.2 + δ₂ : ℝ) : ℂ) + Complex.I * ((α.1 + δ₁ : ℝ) : ℂ)) := by
    have hsplit : ∑ k : Fin n, (torusComplexCoord 1 (x k) - torusComplexCoord 1 (y k)) =
        (δ₂ : ℂ) + Complex.I * (δ₁ : ℂ) := by
      dsimp only [torusComplexCoord, δ₁, δ₂]
      simp only [div_one, Complex.ofReal_sum, Complex.ofReal_sub, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit]; push_cast; ring
  have hL := hdet_eq α
  have hR : Real.exp (-2 * Real.pi * (α.1 + δ₁) ^ 2) *
        ‖jacobiTheta1Rect 1 (((α.2 : ℂ) + Complex.I * (α.1 : ℂ)) +
          ∑ k : Fin n, (torusComplexCoord 1 (x k) - torusComplexCoord 1 (y k)))‖ ^ 2 =
      dedekindEtaRect 1 ^ 2 * detFlat 1 1 (0, 0) (α.1 + δ₁, α.2 + δ₂) := by
    rw [hsum_z]; exact hdet_eq (α.1 + δ₁, α.2 + δ₂)
  rw [hL, hR, mul_assoc, mul_assoc] at htw
  exact mul_left_cancel₀ hη.ne' htw

/-! ### 2. Single-Site Subcritical Exponential Integrability on `T²` -/

/-- Single-site subcritical exponential integral `I₁(β) = ∫_{T²} exp(β² G₀^{T²}(x)) dx`. -/
def singleSiteExpGreenInt (β : ℝ) : ℝ :=
  ∫ x in unitSquare, Real.exp (β ^ 2 * torusMasslessGreen 1 1 x)

lemma integrableOn_exp_beta_sq_torusMasslessGreen_one {β : ℝ} (hβ : β ^ 2 < 4 * Real.pi) :
    IntegrableOn (fun x : ℝ × ℝ => Real.exp (β ^ 2 * torusMasslessGreen 1 1 x)) unitSquare volume ∧
    ∀ y : ℝ × ℝ,
      IntegrableOn (fun x : ℝ × ℝ => Real.exp (β ^ 2 * torusMasslessGreen 1 1 (x - y))) unitSquare volume ∧
      ∫ x in unitSquare, Real.exp (β ^ 2 * torusMasslessGreen 1 1 (x - y)) = singleSiteExpGreenInt β := by
  have h2 := integrableOn_exp_beta_sq_torusMasslessGreen hβ
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h2
  have hmeas_y : ∀ᵐ y : ℝ × ℝ ∂(volume.restrict unitSquare),
      Integrable (fun x : ℝ × ℝ => Real.exp (β ^ 2 * torusMasslessGreen 1 1 (x - y)))
        (volume.restrict unitSquare) := (integrable_prod_iff' h2.aestronglyMeasurable).mp h2 |>.1
  have : NeZero (volume.restrict unitSquare : Measure (ℝ × ℝ)) :=
    ⟨fun h => by have := congrArg (fun μ : Measure (ℝ × ℝ) => μ Set.univ) h; simp at this⟩
  obtain ⟨y₀, hy₀⟩ := hmeas_y.exists
  have hper1 : ∀ p : ℝ × ℝ, Real.exp (β ^ 2 * torusMasslessGreen 1 1 (p.1 + 1, p.2)) =
      Real.exp (β ^ 2 * torusMasslessGreen 1 1 p) := fun p => by
    rw [(torusMasslessGreen_periodic zero_lt_one zero_lt_one p).1]
  have hper2 : ∀ p : ℝ × ℝ, Real.exp (β ^ 2 * torusMasslessGreen 1 1 (p.1, p.2 + 1)) =
      Real.exp (β ^ 2 * torusMasslessGreen 1 1 p) := fun p => by
    rw [(torusMasslessGreen_periodic zero_lt_one zero_lt_one p).2]
  have h0 : IntegrableOn (fun x : ℝ × ℝ => Real.exp (β ^ 2 * torusMasslessGreen 1 1 x)) unitSquare volume := by
    have hshift := integral_unitSquare_periodic_shift (f := fun x => Real.exp (β ^ 2 * torusMasslessGreen 1 1 (x - y₀)))
      (fun p => by
        have hstep : ((p.1 + 1, p.2) - y₀ : ℝ × ℝ) = ((p - y₀).1 + 1, (p - y₀).2) := by ext <;> simp; ring
        rw [hstep]; exact hper1 (p - y₀))
      (fun p => by
        have hstep : ((p.1, p.2 + 1) - y₀ : ℝ × ℝ) = ((p - y₀).1, (p - y₀).2 + 1) := by ext <;> simp; ring
        rw [hstep]; exact hper2 (p - y₀))
      hy₀ (-y₀)
    exact hshift.1.congr (Eventually.of_forall fun x => by simp)
  exact ⟨h0, fun y => integral_unitSquare_periodic_shift hper1 hper2 h0 y⟩

lemma singleSiteExpGreenInt_nonneg (β : ℝ) : 0 ≤ singleSiteExpGreenInt β :=
  setIntegral_nonneg measurableSet_unitSquare fun _ _ => (Real.exp_pos _).le

/-! ### 3. All-`n` Continuum Neutral Coulomb-Gas Moment Bound on `(T²)^n × (T²)^n` -/

/-- Product probability measure on `(Fin n → ℝ × ℝ)` given by `n` copies of `volume.restrict unitSquare`. -/
def torusPowUnit (n : ℕ) : Measure (Fin n → ℝ × ℝ) :=
  Measure.pi (fun _ : Fin n => volume.restrict unitSquare)

instance instIsProbabilityMeasure_unitSquare : IsProbabilityMeasure (volume.restrict unitSquare) :=
  ⟨by rw [Measure.restrict_apply_univ, volume_unitSquare]⟩

instance instIsProbabilityMeasure_torusPowUnit (n : ℕ) : IsProbabilityMeasure (torusPowUnit n) :=
  Measure.pi.instIsProbabilityMeasure _

private lemma measurePreserving_eval_pair_torusPowUnit {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    MeasurePreserving (fun x : Fin n → ℝ × ℝ => (x i, x j)) (torusPowUnit n)
      (volume.restrict (unitSquare ×ˢ unitSquare)) := by
  have hm : Measurable (fun x : Fin n → ℝ × ℝ => (x i, x j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  refine ⟨hm, ?_⟩
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply hm (hs.prod ht)]
  have hpre : (fun x : Fin n → ℝ × ℝ => (x i, x j)) ⁻¹' (s ×ˢ t) =
      Set.univ.pi (fun k : Fin n => if k = i then s else if k = j then t else Set.univ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi]
    constructor
    · rintro ⟨hsi, htj⟩ k; split_ifs with h1 h2
      · subst h1; exact hsi
      · subst h2; exact htj
      · trivial
    · intro h
      refine ⟨by simpa using h i, ?_⟩
      have hj := h j
      simp only [if_neg hij.symm, ↓reduceIte] at hj
      exact hj
  rw [hpre, torusPowUnit, Measure.pi_pi]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), if_pos rfl,
    ← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩),
    if_neg hij.symm, if_pos rfl]
  have hrest : (∏ k ∈ (Finset.univ.erase i).erase j,
      (volume.restrict unitSquare) (if k = i then s else if k = j then t else Set.univ)) = 1 := by
    refine Finset.prod_eq_one fun k hk => ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    rw [if_neg hki, if_neg hkj, Measure.restrict_apply_univ, volume_unitSquare]
  rw [hrest, mul_one]

lemma ae_pair_notInTorusLattice_torusPowUnit (n : ℕ) :
    ∀ᵐ p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) ∂((torusPowUnit n).prod (torusPowUnit n)),
      (∀ i j : Fin n, i ≠ j → NotInTorusLattice 1 1 (p.1 i - p.1 j)) ∧
      (∀ i j : Fin n, i ≠ j → NotInTorusLattice 1 1 (p.2 i - p.2 j)) ∧
      (∀ i j : Fin n, NotInTorusLattice 1 1 (p.1 i - p.2 j)) := by
  have h1 : ∀ i j : Fin n, i ≠ j →
      ∀ᵐ p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) ∂((torusPowUnit n).prod (torusPowUnit n)),
        NotInTorusLattice 1 1 (p.1 i - p.1 j) := fun i j hij =>
    ((measurePreserving_eval_pair_torusPowUnit hij).comp MeasureTheory.measurePreserving_fst).quasiMeasurePreserving.ae
      ae_notInTorusLattice_unitSquare
  have h2 : ∀ i j : Fin n, i ≠ j →
      ∀ᵐ p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) ∂((torusPowUnit n).prod (torusPowUnit n)),
        NotInTorusLattice 1 1 (p.2 i - p.2 j) := fun i j hij =>
    ((measurePreserving_eval_pair_torusPowUnit hij).comp MeasureTheory.measurePreserving_snd).quasiMeasurePreserving.ae
      ae_notInTorusLattice_unitSquare
  have h3 : ∀ i j : Fin n,
      ∀ᵐ p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) ∂((torusPowUnit n).prod (torusPowUnit n)),
        NotInTorusLattice 1 1 (p.1 i - p.2 j) := fun i j => by
    have hmp : MeasurePreserving (fun p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) => (p.1 i, p.2 j))
        ((torusPowUnit n).prod (torusPowUnit n)) (volume.restrict (unitSquare ×ˢ unitSquare)) := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      exact (MeasureTheory.measurePreserving_eval (fun _ : Fin n => volume.restrict unitSquare) i).prod
        (MeasureTheory.measurePreserving_eval (fun _ : Fin n => volume.restrict unitSquare) j)
    exact hmp.quasiMeasurePreserving.ae ae_notInTorusLattice_unitSquare
  have h1' : ∀ᵐ p ∂((torusPowUnit n).prod (torusPowUnit n)),
      ∀ i j : Fin n, i ≠ j → NotInTorusLattice 1 1 (p.1 i - p.1 j) := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro hij; exact h1 i j hij
  have h2' : ∀ᵐ p ∂((torusPowUnit n).prod (torusPowUnit n)),
      ∀ i j : Fin n, i ≠ j → NotInTorusLattice 1 1 (p.2 i - p.2 j) := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j; rw [ae_all_iff]; intro hij; exact h2 i j hij
  have h3' : ∀ᵐ p ∂((torusPowUnit n).prod (torusPowUnit n)),
      ∀ i j : Fin n, NotInTorusLattice 1 1 (p.1 i - p.2 j) := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j; exact h3 i j
  filter_upwards [h1', h2', h3'] with p hp1 hp2 hp3 using ⟨hp1, hp2, hp3⟩

private lemma single_pair_szego_rpow_le {α : ℝ × ℝ}
    (hα : NotInComplexLattice (1 / 1) ((α.2 : ℂ) + Complex.I * ((1 / 1 : ℝ) : ℂ) * (α.1 : ℂ)))
    (hα_pos : 0 < detFlat 1 1 (0, 0) α)
    {M_det : ℝ} (hM : ∀ s : ℝ × ℝ, detFlat 1 1 (0, 0) s ≤ M_det)
    {β : ℝ} {x y : ℝ × ℝ} (hxy : NotInTorusLattice 1 1 (x - y)) :
    let γ := β ^ 2 / (4 * Real.pi)
    (‖twistedSzegoDimless 1 α (torusComplexCoord 1 x - torusComplexCoord 1 y)‖ ^ 2) ^ γ ≤
      (M_det / detFlat 1 1 (0, 0) α) ^ γ * Real.exp (β ^ 2 * torusMasslessGreen 1 1 (x - y)) := by
  intro γ
  have hγ_nn : 0 ≤ γ := div_nonneg (sq_nonneg β) (by positivity)
  have h1 := detFlat_mul_det_twistedSzego_sq (n := 1) ![x] ![y]
    (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    (fun i j => by fin_cases i; fin_cases j; simpa using hxy) hα
  dsimp only at h1
  have hdet1 : (Matrix.of fun i j : Fin 1 =>
      twistedSzegoDimless 1 α (torusComplexCoord 1 (![x] i) - torusComplexCoord 1 (![y] j))).det =
      twistedSzegoDimless 1 α (torusComplexCoord 1 x - torusComplexCoord 1 y) := by simp
  have hgas1 : torusCoulombGasWeight 1 1 ![x] ![y] = Real.exp (4 * Real.pi * torusMasslessGreen 1 1 (x - y)) := by
    unfold torusCoulombGasWeight torusNeutralCoulombEnergy
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.cons_val_zero]
    have hfilt : (Finset.filter (fun j : Fin 1 => (0 : Fin 1) < j) {0}) = ∅ := by decide
    rw [hfilt, Finset.sum_empty, zero_sub]
    congr 1; ring
  rw [hdet1, hgas1] at h1
  have hle : ‖twistedSzegoDimless 1 α (torusComplexCoord 1 x - torusComplexCoord 1 y)‖ ^ 2 ≤
      (M_det / detFlat 1 1 (0, 0) α) * Real.exp (4 * Real.pi * torusMasslessGreen 1 1 (x - y)) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hα_pos, mul_comm _ (detFlat 1 1 (0, 0) α), h1]
    exact mul_le_mul_of_nonneg_right (hM _) (Real.exp_pos _).le
  have hM_nn : 0 ≤ M_det := (detFlat_nonneg 1 1 (0, 0) (0, 0)).trans (hM (0, 0))
  have hrpow := Real.rpow_le_rpow (sq_nonneg _) hle hγ_nn
  rw [Real.mul_rpow (div_nonneg hM_nn hα_pos.le) (Real.exp_pos _).le, ← Real.exp_mul] at hrpow
  have hexp_eq : 4 * Real.pi * torusMasslessGreen 1 1 (x - y) * γ = β ^ 2 * torusMasslessGreen 1 1 (x - y) := by
    dsimp [γ]; field_simp [Real.pi_ne_zero]
  rwa [hexp_eq] at hrpow

private lemma lintegral_pi_prod_unitSquare :
    ∀ {n : ℕ} (f : Fin n → ℝ × ℝ → ℝ≥0∞), (∀ i, Measurable (f i)) →
      ∫⁻ x : Fin n → ℝ × ℝ, (∏ i : Fin n, f i (x i)) ∂torusPowUnit n =
        ∏ i : Fin n, ∫⁻ u : ℝ × ℝ, f i u ∂(volume.restrict unitSquare)
  | 0, f, _ => by simp [torusPowUnit]
  | n + 1, f, hf => by
    have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => volume.restrict unitSquare) 0).symm
    have heq : ∫⁻ x : Fin (n + 1) → ℝ × ℝ, (∏ i : Fin (n + 1), f i (x i)) ∂torusPowUnit (n + 1) =
        ∫⁻ p : (ℝ × ℝ) × (Fin n → ℝ × ℝ),
          f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i) ∂((volume.restrict unitSquare).prod (torusPowUnit n)) := by
      dsimp only [torusPowUnit]
      rw [← hmp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _) (fun x : Fin (n + 1) → ℝ × ℝ => ∏ i : Fin (n + 1), f i (x i))]
      refine lintegral_congr fun p => ?_
      simp [Fin.prod_univ_succ, MeasurableEquiv.piFinSuccAbove]
    rw [heq, MeasureTheory.lintegral_prod_mul (f := f 0) (g := fun x : Fin n → ℝ × ℝ => ∏ i : Fin n, f i.succ (x i))
      (hf 0).aemeasurable
      (Finset.measurable_prod Finset.univ fun i _ => (hf i.succ).comp (measurable_pi_apply i)).aemeasurable,
      lintegral_pi_prod_unitSquare (fun i => f i.succ) (fun i => hf i.succ), Fin.prod_univ_succ]

private lemma integrable_pi_prod_unitSquare {n : ℕ} (g : Fin n → ℝ × ℝ → ℝ)
    (hg_meas : ∀ i, Measurable (g i)) (hg_int : ∀ i, Integrable (g i) (volume.restrict unitSquare)) :
    Integrable (fun x : Fin n → ℝ × ℝ => ∏ i : Fin n, g i (x i)) (torusPowUnit n) := by
  refine ⟨(Finset.measurable_prod Finset.univ fun i _ => (hg_meas i).comp (measurable_pi_apply i)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have heq : (fun x : Fin n → ℝ × ℝ => ‖∏ i : Fin n, g i (x i)‖ₑ) =
      fun x => ∏ i : Fin n, ‖g i (x i)‖ₑ := funext fun x => by
    rw [enorm_eq_nnnorm, nnnorm_prod, ENNReal.ofNNReal_finsetProd]
    exact Finset.prod_congr rfl fun i _ => (enorm_eq_nnnorm _).symm
  rw [heq, lintegral_pi_prod_unitSquare (fun i u => ‖g i u‖ₑ) (fun i => (hg_meas i).enorm)]
  exact ENNReal.prod_lt_top fun i _ => (hg_int i).2

/-- **All-`n` Continuum Neutral Coulomb-Gas Moment Bound on `(T²)^n × (T²)^n`:**
for every `β : ℝ` with `β² < 4π`, there exist constants `K₀ > 0` and `C_gas ≥ 0` (independent of
`n`) such that for EVERY `n : ℕ`, `(torusCoulombGasWeight 1 1 x y)^(β² / (4π))` is integrable on
`(T²)^n × (T²)^n` with integral `≤ K₀ * C_gas ^ n * n ^ n`. -/
theorem exists_torusCoulombGas_rpow_bound {β : ℝ} (hβ : β ^ 2 < 4 * Real.pi) :
    ∃ K₀ C_gas : ℝ, 0 < K₀ ∧ 0 ≤ C_gas ∧ ∀ n : ℕ,
      let γ := β ^ 2 / (4 * Real.pi)
      Integrable (fun p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
          (torusCoulombGasWeight 1 1 p.1 p.2) ^ γ)
        ((torusPowUnit n).prod (torusPowUnit n)) ∧
      ∫ p, (torusCoulombGasWeight 1 1 p.1 p.2) ^ γ
        ∂((torusPowUnit n).prod (torusPowUnit n)) ≤ K₀ * C_gas ^ n * (n : ℝ) ^ n := by
  set γ : ℝ := β ^ 2 / (4 * Real.pi)
  have hγ0 : 0 ≤ γ := div_nonneg (sq_nonneg β) (by positivity)
  have hγ1 : γ ≤ 1 := (div_le_one (by positivity)).mpr hβ.le
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := exists_twoTwist_detFlat_pos_lower
  obtain ⟨M_det, hM_pos, hM⟩ := exists_detFlat_upper
  set wA := detFlat 1 1 (0, 0) twistA
  set wB := detFlat 1 1 (0, 0) twistB
  have hwA_pos : 0 < wA := detFlat_twistA_pos
  have hwB_pos : 0 < wB := detFlat_twistB_pos
  set D₀ : ℝ := max (M_det / wA) (M_det / wB)
  have hD₀_pos : 0 < D₀ := lt_of_lt_of_le (div_pos hM_pos hwA_pos) (le_max_left _ _)
  set K₀ : ℝ := c₀ ^ (-γ) * (wA ^ γ + wB ^ γ)
  have hK₀_pos : 0 < K₀ := mul_pos (Real.rpow_pos_of_pos hc₀_pos _)
    (add_pos (Real.rpow_pos_of_pos hwA_pos _) (Real.rpow_pos_of_pos hwB_pos _))
  set C_gas : ℝ := D₀ ^ γ * singleSiteExpGreenInt β
  have hC_nn : 0 ≤ C_gas := mul_nonneg (Real.rpow_nonneg hD₀_pos.le _) (singleSiteExpGreenInt_nonneg β)
  refine ⟨K₀, C_gas, hK₀_pos, hC_nn, fun n => ?_⟩
  dsimp only
  let μn := torusPowUnit n
  let dom : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) → ℝ := fun p =>
    K₀ * (D₀ ^ γ) ^ n * ∏ i : Fin n, ∑ j : Fin n, Real.exp (β ^ 2 * torusMasslessGreen 1 1 (p.1 i - p.2 j))
  have hdom_meas : Measurable dom := by
    refine measurable_const.mul (Finset.measurable_prod Finset.univ fun i _ =>
      Finset.measurable_sum Finset.univ fun j _ => ?_)
    exact Real.continuous_exp.measurable.comp (measurable_const.mul
      (measurable_torusMasslessGreen_one.comp
        (((measurable_pi_apply i).comp measurable_fst).sub ((measurable_pi_apply j).comp measurable_snd))))
  have hsingle := integrableOn_exp_beta_sq_torusMasslessGreen_one hβ
  have hdom_slice : ∀ y : Fin n → ℝ × ℝ,
      Integrable (fun x : Fin n → ℝ × ℝ => dom (x, y)) μn ∧
      ∫ x, dom (x, y) ∂μn = K₀ * C_gas ^ n * (n : ℝ) ^ n := fun y => by
    let g : Fin n → ℝ × ℝ → ℝ := fun _ u => ∑ j : Fin n, Real.exp (β ^ 2 * torusMasslessGreen 1 1 (u - y j))
    have hg_meas : ∀ i, Measurable (g i) := fun _ =>
      Finset.measurable_sum Finset.univ fun j _ =>
        Real.continuous_exp.measurable.comp (measurable_const.mul
          (measurable_torusMasslessGreen_one.comp (measurable_id.sub measurable_const)))
    have hg_int : ∀ i : Fin n, Integrable (g i) (volume.restrict unitSquare) := fun _ =>
      integrable_finsetSum Finset.univ fun j _ => (hsingle.2 (y j)).1
    have hg_val : ∀ i : Fin n, ∫ u in unitSquare, g i u = (n : ℝ) * singleSiteExpGreenInt β := fun _ => by
      dsimp [g]; rw [integral_finsetSum Finset.univ fun j _ => (hsingle.2 (y j)).1]
      simp_rw [(hsingle.2 (y _)).2]; simp [Finset.sum_const, nsmul_eq_mul]
    have hprod_int : Integrable (fun x : Fin n → ℝ × ℝ => ∏ i : Fin n, g i (x i)) μn :=
      integrable_pi_prod_unitSquare g hg_meas hg_int
    have hprod_val : ∫ x, (∏ i : Fin n, g i (x i)) ∂μn = (singleSiteExpGreenInt β) ^ n * (n : ℝ) ^ n := by
      dsimp only [μn, torusPowUnit]
      rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin n => volume.restrict unitSquare) (f := g)]
      simp_rw [hg_val]; rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, mul_comm]
    refine ⟨hprod_int.const_mul (K₀ * (D₀ ^ γ) ^ n), ?_⟩
    change ∫ x, (K₀ * (D₀ ^ γ) ^ n) * (∏ i : Fin n, g i (x i)) ∂μn = _
    rw [integral_const_mul, hprod_val]; dsimp [C_gas]; rw [mul_pow]; ring
  have hdom_int : Integrable dom (μn.prod μn) := by
    rw [integrable_prod_iff' hdom_meas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun y => (hdom_slice y).1, ?_⟩
    refine (integrable_const (K₀ * C_gas ^ n * (n : ℝ) ^ n)).congr (Eventually.of_forall fun y => ?_)
    have hnn : ∀ x, 0 ≤ dom (x, y) := fun x =>
      mul_nonneg (mul_nonneg hK₀_pos.le (pow_nonneg (Real.rpow_nonneg hD₀_pos.le _) _))
        (Finset.prod_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
    simp_rw [Real.norm_of_nonneg (hnn _)]; exact ((hdom_slice y).2).symm
  have hdom_eval : ∫ p, dom p ∂(μn.prod μn) = K₀ * C_gas ^ n * (n : ℝ) ^ n := by
    rw [integral_prod_symm _ hdom_int]
    simp_rw [(hdom_slice _).2, integral_const, probReal_univ, one_smul]
  have hgas_meas : Measurable (fun p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
      (torusCoulombGasWeight 1 1 p.1 p.2) ^ γ) := by
    refine (Real.continuous_exp.measurable.comp (measurable_const.mul ?_)).pow_const γ
    unfold torusNeutralCoulombEnergy
    refine (Finset.measurable_sum Finset.univ fun i _ =>
      Finset.measurable_sum _ fun j _ =>
        (measurable_torusMasslessGreen_one.comp
          (((measurable_pi_apply i).comp measurable_fst).sub ((measurable_pi_apply j).comp measurable_fst))).add
        (measurable_torusMasslessGreen_one.comp
          (((measurable_pi_apply i).comp measurable_snd).sub ((measurable_pi_apply j).comp measurable_snd)))).sub
      (Finset.measurable_sum Finset.univ fun i _ =>
        Finset.measurable_sum Finset.univ fun j _ =>
          measurable_torusMasslessGreen_one.comp
            (((measurable_pi_apply i).comp measurable_fst).sub ((measurable_pi_apply j).comp measurable_snd)))
  have hae_le : ∀ᵐ p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) ∂(μn.prod μn),
      (torusCoulombGasWeight 1 1 p.1 p.2) ^ γ ≤ dom p := by
    filter_upwards [ae_pair_notInTorusLattice_torusPowUnit n] with p ⟨hxx, hyy, hxy⟩
    set δ₁ := ∑ k : Fin n, ((p.1 k).2 - (p.2 k).2)
    set δ₂ := ∑ k : Fin n, ((p.1 k).1 - (p.2 k).1)
    let MA : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun i j => twistedSzegoDimless 1 twistA (torusComplexCoord 1 (p.1 i) - torusComplexCoord 1 (p.2 j))
    let MB : Matrix (Fin n) (Fin n) ℂ :=
      Matrix.of fun i j => twistedSzegoDimless 1 twistB (torusComplexCoord 1 (p.1 i) - torusComplexCoord 1 (p.2 j))
    have hA := detFlat_mul_det_twistedSzego_sq p.1 p.2 hxx hyy hxy notInComplexLattice_twistA
    have hB := detFlat_mul_det_twistedSzego_sq p.1 p.2 hxx hyy hxy notInComplexLattice_twistB
    have hlow : c₀ * torusCoulombGasWeight 1 1 p.1 p.2 ≤ wA * ‖MA.det‖ ^ 2 + wB * ‖MB.det‖ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right (hc₀ (δ₁, δ₂)) (torusCoulombGasWeight_pos 1 1 p.1 p.2).le
      rw [add_mul] at hmul; linarith [hA, hB]
    have hdiv : torusCoulombGasWeight 1 1 p.1 p.2 ≤ c₀⁻¹ * (wA * ‖MA.det‖ ^ 2 + wB * ‖MB.det‖ ^ 2) := by
      rw [← div_eq_inv_mul, le_div_iff₀ hc₀_pos, mul_comm]; exact hlow
    have hstep1 : (torusCoulombGasWeight 1 1 p.1 p.2) ^ γ ≤
        c₀ ^ (-γ) * (wA ^ γ * (‖MA.det‖ ^ 2) ^ γ + wB ^ γ * (‖MB.det‖ ^ 2) ^ γ) := by
      have hp := Real.rpow_le_rpow (torusCoulombGasWeight_pos 1 1 p.1 p.2).le hdiv hγ0
      rw [Real.mul_rpow (inv_nonneg.mpr hc₀_pos.le) (by positivity),
        Real.inv_rpow hc₀_pos.le, ← Real.rpow_neg hc₀_pos.le] at hp
      refine hp.trans (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hc₀_pos.le _))
      have hsub := rpow_add_le_add_rpow (mul_nonneg hwA_pos.le (sq_nonneg ‖MA.det‖))
        (mul_nonneg hwB_pos.le (sq_nonneg ‖MB.det‖)) hγ0 hγ1
      rwa [Real.mul_rpow hwA_pos.le (sq_nonneg ‖MA.det‖), Real.mul_rpow hwB_pos.le (sq_nonneg ‖MB.det‖)] at hsub
    have hdet_bd : ∀ (α : ℝ × ℝ)
        (hα : NotInComplexLattice (1 / 1) ((α.2 : ℂ) + Complex.I * ((1 / 1 : ℝ) : ℂ) * (α.1 : ℂ)))
        (hα_pos : 0 < detFlat 1 1 (0, 0) α) (hD_ge : M_det / detFlat 1 1 (0, 0) α ≤ D₀),
        (‖(Matrix.of fun i j : Fin n =>
          twistedSzegoDimless 1 α (torusComplexCoord 1 (p.1 i) - torusComplexCoord 1 (p.2 j))).det‖ ^ 2) ^ γ ≤
          (D₀ ^ γ) ^ n * ∏ i : Fin n, ∑ j : Fin n, Real.exp (β ^ 2 * torusMasslessGreen 1 1 (p.1 i - p.2 j)) :=
      fun α hα hα_pos hD_ge => by
        refine (norm_det_sq_rpow_le _ hγ0 hγ1).trans ?_
        have hrow : ∀ i : Fin n,
            (∑ j : Fin n, (‖twistedSzegoDimless 1 α (torusComplexCoord 1 (p.1 i) - torusComplexCoord 1 (p.2 j))‖ ^ 2) ^ γ) ≤
              D₀ ^ γ * ∑ j : Fin n, Real.exp (β ^ 2 * torusMasslessGreen 1 1 (p.1 i - p.2 j)) := fun i => by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
          exact (single_pair_szego_rpow_le hα hα_pos hM (hxy i j)).trans
            (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (div_nonneg hM_pos.le hα_pos.le) hD_ge hγ0) (Real.exp_pos _).le)
        calc ∏ i : Fin n, ∑ j : Fin n,
                (‖twistedSzegoDimless 1 α (torusComplexCoord 1 (p.1 i) - torusComplexCoord 1 (p.2 j))‖ ^ 2) ^ γ
            ≤ ∏ i : Fin n, (D₀ ^ γ * ∑ j : Fin n, Real.exp (β ^ 2 * torusMasslessGreen 1 1 (p.1 i - p.2 j))) :=
              Finset.prod_le_prod (fun _ _ => Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (sq_nonneg _) _) fun i _ => hrow i
          _ = (D₀ ^ γ) ^ n * ∏ i : Fin n, ∑ j : Fin n, Real.exp (β ^ 2 * torusMasslessGreen 1 1 (p.1 i - p.2 j)) := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hMA_bd := hdet_bd twistA notInComplexLattice_twistA hwA_pos (le_max_left _ _)
    have hMB_bd := hdet_bd twistB notInComplexLattice_twistB hwB_pos (le_max_right _ _)
    refine hstep1.trans ?_
    calc c₀ ^ (-γ) * (wA ^ γ * (‖MA.det‖ ^ 2) ^ γ + wB ^ γ * (‖MB.det‖ ^ 2) ^ γ)
        ≤ c₀ ^ (-γ) * (wA ^ γ * ((D₀ ^ γ) ^ n * ∏ i : Fin n, ∑ j : Fin n,
              Real.exp (β ^ 2 * torusMasslessGreen 1 1 (p.1 i - p.2 j))) +
            wB ^ γ * ((D₀ ^ γ) ^ n * ∏ i : Fin n, ∑ j : Fin n,
              Real.exp (β ^ 2 * torusMasslessGreen 1 1 (p.1 i - p.2 j)))) := by gcongr
      _ = dom p := by dsimp [dom, K₀]; ring
  have hint_gas : Integrable (fun p : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) =>
      (torusCoulombGasWeight 1 1 p.1 p.2) ^ γ) (μn.prod μn) :=
    hdom_int.mono' hgas_meas.aestronglyMeasurable (hae_le.mono fun p hp => by
      rwa [Real.norm_of_nonneg (Real.rpow_nonneg (torusCoulombGasWeight_pos 1 1 p.1 p.2).le _)])
  exact ⟨hint_gas, (integral_mono_ae hint_gas hdom_int hae_le).trans_eq hdom_eval⟩

end

end SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D
