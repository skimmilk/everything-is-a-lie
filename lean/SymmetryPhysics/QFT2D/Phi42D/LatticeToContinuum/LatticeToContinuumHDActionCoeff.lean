/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.LatticeToContinuum.LatticeToContinuumHDActionVar

/-!
# Mode-Polynomial Coefficient Convergence for Projected Half-Dirichlet Actions

Provides the `L⁸` mode-sum integrability helper `integrable_latDir_one_add_sum_abs_pow_eight` and
convergence of the six scalar coefficient families comparing `latHDActionProjVar` with
`L² * dirHDActionCutoff (L * m) K`:

1. `tendsto_latSum_cont_unit`, `tendsto_latSum_wickShift_unit`, `dirVar_eq_double_sum`.
2. `tendsto_latCoeff_c2p`, `tendsto_latCoeff_c0p2`, `tendsto_latCoeff_c0pw`.
3. `integrable_sq_latDirWickActionHD`, `integrable_sq_latHDActionProjVar`, and
   `integrable_sq_dirHDActionCutoff_modeProj`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

theorem dirVar_eq_double_sum (m : ℝ) (K : ℕ) (u : ℝ × ℝ) :
    dirVar m K u = ∑ k ∈ posBox2D K, ∑ l ∈ posBox2D K,
      4 * (if k = l then (gffEig (2 * m) k)⁻¹ else 0) *
        (sin2D (k.1.toNat, k.2.toNat) u * sin2D (l.1.toNat, l.2.toNat) u) := by
  unfold dirVar dirCov
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.sum_eq_single k (fun l _ hlk => by rw [if_neg (Ne.symm hlk)]; ring)
    (fun h => absurd hk h), if_pos rfl]; ring

theorem tendsto_latSum_cont_unit {θ : ℝ} {a : ℝ × ℝ} {L : ℝ} (hL : 0 < L)
    {F : ℝ × ℝ → ℝ} (hF : Continuous F)
    {δ : ℕ → ℝ} (hδp : ∀ r, 0 < δ r) (hδ0 : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun r => (δ r) ^ 2 * ∑ z ∈ latticeSites (δ r) (dirSquare θ a L),
        F (dirSquareToUnit θ a L (latticeScale (δ r) z)))
      atTop (nhds (L ^ 2 * ∫ u in unitSquare, F u)) := by
  have hcont : Continuous (fun x => F (dirSquareToUnit θ a L x)) :=
    hF.comp (continuous_dirSquareToUnit θ a L)
  have h := tendsto_latSum_continuous θ (dirSquareCorner θ a L) hL hcont hδp hδ0
  rw [← dirSquare_eq_rotSquare θ a L] at h
  have hlim : ∫ x in dirSquare θ a L, F (dirSquareToUnit θ a L x) = L ^ 2 * ∫ u in unitSquare, F u := by
    rw [integral_dirSquare_eq_unitSquare θ a hL]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun u => by
      dsimp only; rw [dirSquareToUnit_unitToDirSquare θ a hL.ne'])
  rwa [hlim] at h

theorem tendsto_latSum_wickShift_unit {m : ℝ} (hm : 0 < m) (θ : ℝ) (a : ℝ × ℝ) {L : ℝ} (hL : 0 < L)
    {F : ℝ × ℝ → ℝ} (hF : Continuous F)
    {δ : ℕ → ℝ} (hδp : ∀ r, 0 < δ r) (hδ0 : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun r => (δ r) ^ 2 * ∑ z ∈ latticeSites (δ r) (dirSquare θ a L),
        latticeWickShift (δ r) m (latticeSites (δ r) (dirSquare θ a L)) z *
          F (dirSquareToUnit θ a L (latticeScale (δ r) z)))
      atTop (nhds (L ^ 2 * ∫ u in unitSquare, dirWickShiftUnit (L * m) u * F u)) := by
  have hcont : Continuous (fun x => F (dirSquareToUnit θ a L x)) :=
    hF.comp (continuous_dirSquareToUnit θ a L)
  have h := tendsto_latSum_wickShift_mul hm θ a hL hcont hδp hδ0
  have hlim : L ^ 2 * ∫ u in unitSquare, dirWickShiftUnit (L * m) u * F (dirSquareToUnit θ a L (unitToDirSquare θ a L u)) =
      L ^ 2 * ∫ u in unitSquare, dirWickShiftUnit (L * m) u * F u := by
    congr 1; exact integral_congr_ae (Eventually.of_forall fun u => by
      dsimp only; rw [dirSquareToUnit_unitToDirSquare θ a hL.ne'])
  rwa [hlim] at h

theorem integrable_latDir_one_add_sum_abs_pow_eight {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {N : ℕ} (hN : 1 ≤ N) (Ω : Finset (Fin N × Fin N)) {ι : Type*} [Fintype ι] (u : ι → ↥Ω → ℝ) :
    Integrable (fun φ : ↥Ω → ℝ => (1 + ∑ k : ι, |∑ j : ↥Ω, u k j * φ j|) ^ 8)
      (latDirGFFMeasure L hL m hm N hN Ω) := by
  let μD := latDirGFFMeasure L hL m hm N hN Ω
  have hlin : ∀ k : ι, Integrable (fun φ : ↥Ω → ℝ => |∑ j : ↥Ω, u k j * φ j| ^ 8) μD := fun k => by
    have h := (latDir_linear_pow_two_mul_le hL hm hN Ω (u k) 4).1
    exact h.congr (Eventually.of_forall fun φ => by
      dsimp only; rw [show (8 : ℕ) = 2 * 4 by rfl, pow_mul, pow_mul, sq_abs])
  set M : ℝ := ((Fintype.card ι : ℝ) + 1) ^ 8
  have hdom : Integrable (fun φ : ↥Ω → ℝ => M * (1 + ∑ k : ι, |∑ j : ↥Ω, u k j * φ j| ^ 8)) μD :=
    ((integrable_const 1).add (integrable_finsetSum _ fun k _ => hlin k)).const_mul M
  have hcont : Continuous (fun φ : ↥Ω → ℝ => (1 + ∑ k : ι, |∑ j : ↥Ω, u k j * φ j|) ^ 8) :=
    (continuous_const.add (continuous_finsetSum _ fun k _ =>
      (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)).abs)).pow 8
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun φ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  let f : Option ι → ℝ := fun o => match o with | none => 1 | some k => |∑ j : ↥Ω, u k j * φ j|
  have hsum_eq : ∑ o : Option ι, f o = 1 + ∑ k : ι, |∑ j : ↥Ω, u k j * φ j| := by simp [f]
  have hsum8_eq : ∑ o : Option ι, (f o) ^ 8 = 1 + ∑ k : ι, |∑ j : ↥Ω, u k j * φ j| ^ 8 := by simp [f]
  rw [← hsum_eq, ← hsum8_eq]
  obtain ⟨o₀, _, hmo⟩ := Finset.exists_max_image (Finset.univ : Finset (Option ι)) f Finset.univ_nonempty
  have hle : ∑ o : Option ι, f o ≤ ((Fintype.card ι : ℝ) + 1) * f o₀ := by
    calc ∑ o : Option ι, f o ≤ ∑ _o : Option ι, f o₀ := Finset.sum_le_sum fun o _ => hmo o (Finset.mem_univ o)
      _ = (Fintype.card (Option ι) : ℝ) * f o₀ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ = ((Fintype.card ι : ℝ) + 1) * f o₀ := by rw [Fintype.card_option]; push_cast; ring
  have hpow : (∑ o : Option ι, f o) ^ 8 ≤ M * (f o₀) ^ 8 := by
    dsimp only [M]; rw [← mul_pow]
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun o _ => by cases o <;> simp [f]) hle 8
  exact hpow.trans (mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun o => (f o) ^ 8)
    (fun _ _ => by positivity) (Finset.mem_univ o₀)) (by dsimp only [M]; positivity))

theorem tendsto_latCoeff_c2p {m : ℝ} (hm : 0 < m) (θ : ℝ) (a : ℝ × ℝ) {L : ℝ} (hL : 0 < L)
    (K : ℕ) {F : ℝ × ℝ → ℝ} (hF : Continuous F)
    {δ : ℕ → ℝ} (hδp : ∀ r, 0 < δ r) (hδ0 : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun r => (δ r) ^ 2 * ∑ z ∈ latticeSites (δ r) (dirSquare θ a L),
        latProjCov (δ r) m θ a L K z z * F (dirSquareToUnit θ a L (latticeScale (δ r) z)))
      atTop (nhds (L ^ 2 * ∫ u in unitSquare, dirVar (L * m) K u * F u)) := by
  let P := posBox2D K
  have hrew_r : ∀ r, (δ r) ^ 2 * ∑ z ∈ latticeSites (δ r) (dirSquare θ a L),
      latProjCov (δ r) m θ a L K z z * F (dirSquareToUnit θ a L (latticeScale (δ r) z)) =
      ∑ k ∈ P, ∑ l ∈ P, (4 * latModeCov (δ r) m θ a L k l) *
        ((δ r) ^ 2 * ∑ z ∈ latticeSites (δ r) (dirSquare θ a L),
          (sin2D (k.1.toNat, k.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) z)) *
            sin2D (l.1.toNat, l.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) z))) *
          F (dirSquareToUnit θ a L (latticeScale (δ r) z))) := fun r => by
    unfold latProjCov
    have h1 : ∀ z : ℤ × ℤ, (∑ k ∈ posBox2D K, ∑ l ∈ posBox2D K, 4 * latModeCov (δ r) m θ a L k l *
          (sin2D (k.1.toNat, k.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) z)) *
            sin2D (l.1.toNat, l.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) z)))) *
          F (dirSquareToUnit θ a L (latticeScale (δ r) z)) =
        ∑ k ∈ P, ∑ l ∈ P, (4 * latModeCov (δ r) m θ a L k l) *
          ((sin2D (k.1.toNat, k.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) z)) *
            sin2D (l.1.toNat, l.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) z))) *
            F (dirSquareToUnit θ a L (latticeScale (δ r) z))) := fun z => by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  have hrew_c : L ^ 2 * ∫ u in unitSquare, dirVar (L * m) K u * F u =
      ∑ k ∈ P, ∑ l ∈ P, (4 * (if k = l then (gffEig (2 * (L * m)) k)⁻¹ else 0)) *
        (L ^ 2 * ∫ u in unitSquare,
          (sin2D (k.1.toNat, k.2.toNat) u * sin2D (l.1.toNat, l.2.toNat) u) * F u) := by
    have h1 : ∀ u : ℝ × ℝ, dirVar (L * m) K u * F u =
        ∑ k ∈ P, ∑ l ∈ P, (4 * (if k = l then (gffEig (2 * (L * m)) k)⁻¹ else 0)) *
          ((sin2D (k.1.toNat, k.2.toNat) u * sin2D (l.1.toNat, l.2.toNat) u) * F u) := fun u => by
      rw [dirVar_eq_double_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by ring
    simp_rw [h1]
    have hi : ∀ k ∈ P, ∀ l ∈ P, IntegrableOn (fun u =>
        (4 * (if k = l then (gffEig (2 * (L * m)) k)⁻¹ else 0)) *
          ((sin2D (k.1.toNat, k.2.toNat) u * sin2D (l.1.toNat, l.2.toNat) u) * F u)) unitSquare volume :=
      fun _ _ _ _ => (continuous_const.mul (((continuous_sin2D _).mul (continuous_sin2D _)).mul hF)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    rw [integral_finsetSum P fun k hk => integrable_finsetSum P fun l hl => hi k hk l hl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [integral_finsetSum P fun l hl => hi k hk l hl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_const_mul]; ring
  simp_rw [hrew_r, hrew_c]
  refine tendsto_finsetSum P fun k hk => tendsto_finsetSum P fun l hl => ?_
  exact ((tendsto_latModeCov hm θ a hL hk hl hδp hδ0).const_mul 4).mul
    (tendsto_latSum_cont_unit hL (((continuous_sin2D _).mul (continuous_sin2D _)).mul hF) hδp hδ0)

theorem tendsto_latCoeff_c0p2 {m : ℝ} (hm : 0 < m) (θ : ℝ) (a : ℝ × ℝ) {L : ℝ} (hL : 0 < L)
    (K : ℕ) {δ : ℕ → ℝ} (hδp : ∀ r, 0 < δ r) (hδ0 : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun r => (δ r) ^ 2 * ∑ z ∈ latticeSites (δ r) (dirSquare θ a L),
        (latProjCov (δ r) m θ a L K z z) ^ 2)
      atTop (nhds (L ^ 2 * ∫ u in unitSquare, (dirVar (L * m) K u) ^ 2)) := by
  let P := posBox2D K
  let PP := P ×ˢ P
  have hrew_r : ∀ r, (δ r) ^ 2 * ∑ z ∈ latticeSites (δ r) (dirSquare θ a L),
      (latProjCov (δ r) m θ a L K z z) ^ 2 =
      ∑ q₁ ∈ PP, ∑ q₂ ∈ PP,
        (4 * latModeCov (δ r) m θ a L q₁.1 q₁.2) * (4 * latModeCov (δ r) m θ a L q₂.1 q₂.2) *
        ((δ r) ^ 2 * ∑ z ∈ latticeSites (δ r) (dirSquare θ a L),
          (sin2D (q₁.1.1.toNat, q₁.1.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) z)) *
            sin2D (q₁.2.1.toNat, q₁.2.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) z))) *
          (sin2D (q₂.1.1.toNat, q₂.1.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) z)) *
            sin2D (q₂.2.1.toNat, q₂.2.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) z)))) := fun r => by
    have hsq : ∀ z : ℤ × ℤ, (latProjCov (δ r) m θ a L K z z) ^ 2 = ∑ q₁ ∈ PP, ∑ q₂ ∈ PP,
        (4 * latModeCov (δ r) m θ a L q₁.1 q₁.2) * (4 * latModeCov (δ r) m θ a L q₂.1 q₂.2) *
        ((sin2D (q₁.1.1.toNat, q₁.1.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) z)) *
          sin2D (q₁.2.1.toNat, q₁.2.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) z))) *
         (sin2D (q₂.1.1.toNat, q₂.1.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) z)) *
          sin2D (q₂.2.1.toNat, q₂.2.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) z)))) := fun z => by
      unfold latProjCov; rw [← Finset.sum_product', sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [hsq]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hrew_c : L ^ 2 * ∫ u in unitSquare, (dirVar (L * m) K u) ^ 2 =
      ∑ q₁ ∈ PP, ∑ q₂ ∈ PP,
        (4 * (if q₁.1 = q₁.2 then (gffEig (2 * (L * m)) q₁.1)⁻¹ else 0)) *
        (4 * (if q₂.1 = q₂.2 then (gffEig (2 * (L * m)) q₂.1)⁻¹ else 0)) *
        (L ^ 2 * ∫ u in unitSquare,
          (sin2D (q₁.1.1.toNat, q₁.1.2.toNat) u * sin2D (q₁.2.1.toNat, q₁.2.2.toNat) u) *
          (sin2D (q₂.1.1.toNat, q₂.1.2.toNat) u * sin2D (q₂.2.1.toNat, q₂.2.2.toNat) u)) := by
    have hsq : ∀ u : ℝ × ℝ, (dirVar (L * m) K u) ^ 2 = ∑ q₁ ∈ PP, ∑ q₂ ∈ PP,
        (4 * (if q₁.1 = q₁.2 then (gffEig (2 * (L * m)) q₁.1)⁻¹ else 0)) *
        (4 * (if q₂.1 = q₂.2 then (gffEig (2 * (L * m)) q₂.1)⁻¹ else 0)) *
        ((sin2D (q₁.1.1.toNat, q₁.1.2.toNat) u * sin2D (q₁.2.1.toNat, q₁.2.2.toNat) u) *
         (sin2D (q₂.1.1.toNat, q₂.1.2.toNat) u * sin2D (q₂.2.1.toNat, q₂.2.2.toNat) u)) := fun u => by
      rw [dirVar_eq_double_sum, ← Finset.sum_product', sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [hsq]
    have hi : ∀ q₁ ∈ PP, ∀ q₂ ∈ PP, IntegrableOn (fun u =>
        (4 * (if q₁.1 = q₁.2 then (gffEig (2 * (L * m)) q₁.1)⁻¹ else 0)) *
        (4 * (if q₂.1 = q₂.2 then (gffEig (2 * (L * m)) q₂.1)⁻¹ else 0)) *
        ((sin2D (q₁.1.1.toNat, q₁.1.2.toNat) u * sin2D (q₁.2.1.toNat, q₁.2.2.toNat) u) *
         (sin2D (q₂.1.1.toNat, q₂.1.2.toNat) u * sin2D (q₂.2.1.toNat, q₂.2.2.toNat) u))) unitSquare volume :=
      fun _ _ _ _ => (continuous_const.mul (((continuous_sin2D _).mul (continuous_sin2D _)).mul
        ((continuous_sin2D _).mul (continuous_sin2D _)))).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    rw [integral_finsetSum PP fun q₁ hq₁ => integrable_finsetSum PP fun q₂ hq₂ => hi q₁ hq₁ q₂ hq₂, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₁ hq₁ => ?_
    rw [integral_finsetSum PP fun q₂ hq₂ => hi q₁ hq₁ q₂ hq₂, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q₂ _ => ?_; rw [integral_const_mul]; ring
  simp_rw [hrew_r, hrew_c]
  refine tendsto_finsetSum PP fun q₁ hq₁ => tendsto_finsetSum PP fun q₂ hq₂ => ?_
  have h1 := Finset.mem_product.mp hq₁; have h2 := Finset.mem_product.mp hq₂
  exact (((tendsto_latModeCov hm θ a hL h1.1 h1.2 hδp hδ0).const_mul 4).mul
    ((tendsto_latModeCov hm θ a hL h2.1 h2.2 hδp hδ0).const_mul 4)).mul
    (tendsto_latSum_cont_unit hL (((continuous_sin2D _).mul (continuous_sin2D _)).mul
      ((continuous_sin2D _).mul (continuous_sin2D _))) hδp hδ0)

theorem tendsto_latCoeff_c0pw {m : ℝ} (hm : 0 < m) (θ : ℝ) (a : ℝ × ℝ) {L : ℝ} (hL : 0 < L)
    (K : ℕ) {δ : ℕ → ℝ} (hδp : ∀ r, 0 < δ r) (hδ0 : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun r => (δ r) ^ 2 * ∑ z ∈ latticeSites (δ r) (dirSquare θ a L),
        latProjCov (δ r) m θ a L K z z *
          latticeWickShift (δ r) m (latticeSites (δ r) (dirSquare θ a L)) z)
      atTop (nhds (L ^ 2 * ∫ u in unitSquare, dirVar (L * m) K u * dirWickShiftUnit (L * m) u)) := by
  have hLm : 0 < L * m := mul_pos hL hm
  let P := posBox2D K
  have hrew_r : ∀ r, (δ r) ^ 2 * ∑ z ∈ latticeSites (δ r) (dirSquare θ a L),
      latProjCov (δ r) m θ a L K z z *
        latticeWickShift (δ r) m (latticeSites (δ r) (dirSquare θ a L)) z =
      ∑ k ∈ P, ∑ l ∈ P, (4 * latModeCov (δ r) m θ a L k l) *
        ((δ r) ^ 2 * ∑ z ∈ latticeSites (δ r) (dirSquare θ a L),
          latticeWickShift (δ r) m (latticeSites (δ r) (dirSquare θ a L)) z *
          (sin2D (k.1.toNat, k.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) z)) *
            sin2D (l.1.toNat, l.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) z)))) := fun r => by
    unfold latProjCov
    have h1 : ∀ z : ℤ × ℤ, (∑ k ∈ posBox2D K, ∑ l ∈ posBox2D K, 4 * latModeCov (δ r) m θ a L k l *
          (sin2D (k.1.toNat, k.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) z)) *
            sin2D (l.1.toNat, l.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) z)))) *
          latticeWickShift (δ r) m (latticeSites (δ r) (dirSquare θ a L)) z =
        ∑ k ∈ P, ∑ l ∈ P, (4 * latModeCov (δ r) m θ a L k l) *
          (latticeWickShift (δ r) m (latticeSites (δ r) (dirSquare θ a L)) z *
            (sin2D (k.1.toNat, k.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) z)) *
              sin2D (l.1.toNat, l.2.toNat) (dirSquareToUnit θ a L (latticeScale (δ r) z)))) := fun z => by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hrew_c : L ^ 2 * ∫ u in unitSquare, dirVar (L * m) K u * dirWickShiftUnit (L * m) u =
      ∑ k ∈ P, ∑ l ∈ P, (4 * (if k = l then (gffEig (2 * (L * m)) k)⁻¹ else 0)) *
        (L ^ 2 * ∫ u in unitSquare, dirWickShiftUnit (L * m) u *
          (sin2D (k.1.toNat, k.2.toNat) u * sin2D (l.1.toNat, l.2.toNat) u)) := by
    have hδ1 := (dirWickShiftUnit_integrableOn_sq hLm).2.1
    have hIntW : ∀ {F : ℝ × ℝ → ℝ}, Continuous F →
        IntegrableOn (fun u => dirWickShiftUnit (L * m) u * F u) unitSquare volume := fun {F} hF => by
      obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF.continuousOn
      refine (hδ1.norm.const_mul B).mono' ((dirWickShiftUnit_integrableOn_sq hLm).1.mul hF.measurable).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_unitSquare] with u hu
      rw [Real.norm_eq_abs, abs_mul, mul_comm B]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hB u hu) (abs_nonneg _)
    have h1 : ∀ u : ℝ × ℝ, dirVar (L * m) K u * dirWickShiftUnit (L * m) u =
        ∑ k ∈ P, ∑ l ∈ P, (4 * (if k = l then (gffEig (2 * (L * m)) k)⁻¹ else 0)) *
          (dirWickShiftUnit (L * m) u * (sin2D (k.1.toNat, k.2.toNat) u * sin2D (l.1.toNat, l.2.toNat) u)) := fun u => by
      rw [dirVar_eq_double_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by ring
    simp_rw [h1]
    have hi : ∀ k ∈ P, ∀ l ∈ P, IntegrableOn (fun u =>
        (4 * (if k = l then (gffEig (2 * (L * m)) k)⁻¹ else 0)) *
          (dirWickShiftUnit (L * m) u * (sin2D (k.1.toNat, k.2.toNat) u * sin2D (l.1.toNat, l.2.toNat) u)))
        unitSquare volume :=
      fun _ _ _ _ => (hIntW ((continuous_sin2D _).mul (continuous_sin2D _))).const_mul _
    rw [integral_finsetSum P fun k hk => integrable_finsetSum P fun l hl => hi k hk l hl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [integral_finsetSum P fun l hl => hi k hk l hl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_; rw [integral_const_mul]; ring
  simp_rw [hrew_r, hrew_c]
  refine tendsto_finsetSum P fun k hk => tendsto_finsetSum P fun l hl => ?_
  exact ((tendsto_latModeCov hm θ a hL hk hl hδp hδ0).const_mul 4).mul
    (tendsto_latSum_wickShift_unit hm θ a hL ((continuous_sin2D _).mul (continuous_sin2D _)) hδp hδ0)

theorem integrable_sq_latDirWickActionHD {L_T m : ℝ} (hLT : 0 < L_T) (hm : 0 < m)
    {N : ℕ} (hN1 : 1 ≤ N) (Δc : ℝ) (Ωq : Finset (Fin N × Fin N)) :
    Integrable (fun φ : ↥Ωq → ℝ => (latDirWickActionHD L_T m N Δc Ωq φ) ^ 2)
      (latDirGFFMeasure L_T hLT m hm N hN1 Ωq) := by
  let δ := latSpacing L_T N
  let evec : ↥Ωq → ↥Ωq → ℝ := fun i => Pi.single i (1 : ℝ)
  have hdom := integrable_latDir_one_add_sum_abs_pow_eight hLT hm hN1 Ωq evec
  set c0 : ℝ := latFullVar L_T m N + Δc
  set C1 : ℝ := δ ^ 2 * ((Fintype.card ↥Ωq : ℝ) * (1 + 6 * |c0| + 3 * c0 ^ 2))
  refine (hdom.const_mul (C1 ^ 2)).mono'
    ((continuous_latDirWickActionHD L_T m N Δc Ωq).pow 2).aestronglyMeasurable (Eventually.of_forall fun φ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  set S := 1 + ∑ i : ↥Ωq, |∑ j : ↥Ωq, evec i j * φ j|
  have hS1 : 1 ≤ S := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hV1_abs : |latDirWickActionHD L_T m N Δc Ωq φ| ≤ C1 * S ^ 4 := by
    unfold latDirWickActionHD; rw [abs_mul, abs_of_nonneg (sq_nonneg δ)]
    have hterm : ∀ i : ↥Ωq, |wickPoly 4 c0 (φ i)| ≤ (1 + 6 * |c0| + 3 * c0 ^ 2) * S ^ 4 := fun i => by
      have hdot : ∑ j : ↥Ωq, evec i j * φ j = φ i := by simp [evec, Pi.single_apply]
      have hle : |φ i| ≤ S := by
        rw [← hdot]
        exact (Finset.single_le_sum (f := fun l : ↥Ωq => |∑ j : ↥Ωq, evec l j * φ j|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
      rw [wickPoly_four]
      have htri1 := abs_add_le ((φ i) ^ 4 - 6 * c0 * (φ i) ^ 2) (3 * c0 ^ 2)
      have htri2 := abs_sub ((φ i) ^ 4) (6 * c0 * (φ i) ^ 2)
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * c0 ^ 2)] at htri1
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (φ i) ^ 4), abs_mul, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), abs_of_nonneg (sq_nonneg (φ i))] at htri2
      have hp4 : (φ i) ^ 4 ≤ S ^ 4 := by
        rw [show (φ i) ^ 4 = |φ i| ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
        exact pow_le_pow_left₀ (abs_nonneg _) hle 4
      have hp2 : (φ i) ^ 2 ≤ S ^ 4 := by
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hle 2).trans (pow_le_pow_right₀ hS1 (by norm_num))
      have hp0 : (1 : ℝ) ≤ S ^ 4 := one_le_pow₀ hS1
      nlinarith [abs_nonneg c0, sq_nonneg c0]
    calc δ ^ 2 * |∑ i : ↥Ωq, wickPoly 4 c0 (φ i)|
        ≤ δ ^ 2 * ∑ i : ↥Ωq, |wickPoly 4 c0 (φ i)| := mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg δ)
      _ ≤ δ ^ 2 * ∑ _i : ↥Ωq, ((1 + 6 * |c0| + 3 * c0 ^ 2) * S ^ 4) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm i) (sq_nonneg δ)
      _ = C1 * S ^ 4 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; dsimp only [C1]; ring
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) hV1_abs 2).trans_eq (by dsimp only [S]; ring)

theorem integrable_sq_latHDActionProjVar {L_T m θ L : ℝ} (hLT : 0 < L_T) (hm : 0 < m)
    (a : ℝ × ℝ) {N : ℕ} (hN1 : 1 ≤ N) (K : ℕ) (Ωq : Finset (Fin N × Fin N)) :
    Integrable (fun φ : ↥Ωq → ℝ => (latHDActionProjVar L_T m N θ a L K Ωq φ) ^ 2)
      (latDirGFFMeasure L_T hLT m hm N hN1 Ωq) := by
  let δ := latSpacing L_T N
  have hdom := integrable_latDir_one_add_sum_abs_pow_eight hLT hm hN1 Ωq
    (fun i : ↥Ωq => latProjFieldVec L_T N θ a L K Ωq i)
  have hc2 : Continuous (latHDActionProjVar L_T m N θ a L K Ωq) := by
    unfold latHDActionProjVar
    exact continuous_const.mul (continuous_finsetSum _ fun _ _ =>
      (((continuous_wickPoly 4 _).comp (continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_apply _))).sub
        (continuous_const.mul ((continuous_wickPoly 2 _).comp (continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_apply _))))).add
        continuous_const)
  let p : ↥Ωq → ℝ := fun i => latProjCov δ m θ a L K (finToInt2D i.1) (finToInt2D i.1)
  let w : ↥Ωq → ℝ := fun i => latticeWickShift δ m (latticeSites δ (dirSquare θ a L)) (finToInt2D i.1)
  set C2 : ℝ := δ ^ 2 * ∑ i : ↥Ωq, (1 + 6 * |p i| + 3 * (p i) ^ 2 + 6 * |w i| * (1 + |p i|) + 3 * (w i) ^ 2)
  refine (hdom.const_mul (C2 ^ 2)).mono' (hc2.pow 2).aestronglyMeasurable (Eventually.of_forall fun φ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  set S := 1 + ∑ l : ↥Ωq, |∑ j : ↥Ωq, latProjFieldVec L_T N θ a L K Ωq l j * φ j|
  have hS1 : 1 ≤ S := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hV2_abs : |latHDActionProjVar L_T m N θ a L K Ωq φ| ≤ C2 * S ^ 4 := by
    unfold latHDActionProjVar; rw [abs_mul, abs_of_nonneg (sq_nonneg δ)]
    have hterm : ∀ i : ↥Ωq,
        |wickPoly 4 (p i) (∑ j : ↥Ωq, latProjFieldVec L_T N θ a L K Ωq i j * φ j) -
          6 * w i * wickPoly 2 (p i) (∑ j : ↥Ωq, latProjFieldVec L_T N θ a L K Ωq i j * φ j) +
          3 * (w i) ^ 2| ≤
        (1 + 6 * |p i| + 3 * (p i) ^ 2 + 6 * |w i| * (1 + |p i|) + 3 * (w i) ^ 2) * S ^ 4 := fun i => by
      set t := ∑ j : ↥Ωq, latProjFieldVec L_T N θ a L K Ωq i j * φ j
      have hle : |t| ≤ S := (Finset.single_le_sum (f := fun l : ↥Ωq => |∑ j : ↥Ωq, latProjFieldVec L_T N θ a L K Ωq l j * φ j|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
      have hp4 : t ^ 4 ≤ S ^ 4 := by
        rw [show t ^ 4 = |t| ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
        exact pow_le_pow_left₀ (abs_nonneg _) hle 4
      have hp2 : t ^ 2 ≤ S ^ 4 := by
        rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hle 2).trans (pow_le_pow_right₀ hS1 (by norm_num))
      have hp0 : (1 : ℝ) ≤ S ^ 4 := one_le_pow₀ hS1
      have hw4 : |wickPoly 4 (p i) t| ≤ (1 + 6 * |p i| + 3 * (p i) ^ 2) * S ^ 4 := by
        rw [wickPoly_four]
        have h1 := abs_add_le (t ^ 4 - 6 * p i * t ^ 2) (3 * (p i) ^ 2)
        have h2 := abs_sub (t ^ 4) (6 * p i * t ^ 2)
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * (p i) ^ 2)] at h1
        rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 4), abs_mul, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), abs_of_nonneg (sq_nonneg t)] at h2
        nlinarith [abs_nonneg (p i), sq_nonneg (p i)]
      have hw2 : |wickPoly 2 (p i) t| ≤ (1 + |p i|) * S ^ 4 := by
        rw [wickPoly_two]
        have h1 := abs_sub (t ^ 2) (p i); rw [abs_of_nonneg (sq_nonneg t)] at h1
        nlinarith [abs_nonneg (p i)]
      have htri1 := abs_add_le (wickPoly 4 (p i) t - 6 * w i * wickPoly 2 (p i) t) (3 * (w i) ^ 2)
      have htri2 := abs_sub (wickPoly 4 (p i) t) (6 * w i * wickPoly 2 (p i) t)
      rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 3 * (w i) ^ 2)] at htri1
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)] at htri2
      nlinarith [abs_nonneg (w i), sq_nonneg (w i), hw4, hw2, hp0]
    calc δ ^ 2 * |∑ i : ↥Ωq, (wickPoly 4 (p i) (∑ j, latProjFieldVec L_T N θ a L K Ωq i j * φ j) -
            6 * w i * wickPoly 2 (p i) (∑ j, latProjFieldVec L_T N θ a L K Ωq i j * φ j) + 3 * (w i) ^ 2)|
        ≤ δ ^ 2 * ∑ i : ↥Ωq, |wickPoly 4 (p i) (∑ j, latProjFieldVec L_T N θ a L K Ωq i j * φ j) -
            6 * w i * wickPoly 2 (p i) (∑ j, latProjFieldVec L_T N θ a L K Ωq i j * φ j) + 3 * (w i) ^ 2| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg δ)
      _ ≤ δ ^ 2 * ∑ i : ↥Ωq, ((1 + 6 * |p i| + 3 * (p i) ^ 2 + 6 * |w i| * (1 + |p i|) + 3 * (w i) ^ 2) * S ^ 4) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hterm i) (sq_nonneg δ)
      _ = C2 * S ^ 4 := by rw [← Finset.sum_mul]; dsimp only [C2]; ring
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) hV2_abs 2).trans_eq (by dsimp only [S]; ring)

theorem integrable_sq_dirHDActionCutoff_modeProj {L_T m θ L : ℝ} (hLT : 0 < L_T) (hm : 0 < m)
    (a : ℝ × ℝ) (hL : 0 < L) {N : ℕ} (hN1 : 1 ≤ N) (K : ℕ) (Ωq : Finset (Fin N × Fin N)) :
    Integrable (fun φ : ↥Ωq → ℝ =>
      (L ^ 2 * dirHDActionCutoff (L * m) K (extendPosBox K (latModeProj L_T N θ a L K Ωq φ))) ^ 2)
      (latDirGFFMeasure L_T hLT m hm N hN1 Ωq) := by
  have hLm : 0 < L * m := mul_pos hL hm
  have hdom := integrable_latDir_one_add_sum_abs_pow_eight hLT hm hN1 Ωq
    (fun k j => latModeMat L_T N θ a L K Ωq k j)
  have hc3 : Continuous (fun φ : ↥Ωq → ℝ =>
      L ^ 2 * dirHDActionCutoff (L * m) K (extendPosBox K (latModeProj L_T N θ a L K Ωq φ))) :=
    continuous_const.mul ((continuous_dirHDActionCutoff_extendPosBox hLm K).comp
      (continuous_pi fun _ => continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_apply _)))
  obtain ⟨C4, _, hC4⟩ := (continuous_and_polyGrowth_dirWick_extendPosBox (L * m) K 4
    (integrableOn_const (C := (1 : ℝ)) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top))).2
  obtain ⟨C2, hC2_nn, hC2⟩ := (continuous_and_polyGrowth_dirWick_extendPosBox (L * m) K 2
    (dirWickShiftUnit_integrableOn_sq hLm).2.1).2
  set C3 : ℝ := L ^ 2 * (C4 + 6 * C2 + 3 * |∫ u in unitSquare, (dirWickShiftUnit (L * m) u) ^ 2|)
  refine (hdom.const_mul (C3 ^ 2)).mono' (hc3.pow 2).aestronglyMeasurable (Eventually.of_forall fun φ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  set η := latModeProj L_T N θ a L K Ωq φ
  set S := 1 + ∑ k : ↥(posBox2D K), |η k|
  have hS1 : 1 ≤ S := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hV3_abs : |L ^ 2 * dirHDActionCutoff (L * m) K (extendPosBox K η)| ≤ C3 * S ^ 4 := by
    dsimp only [dirHDActionCutoff]; rw [abs_mul, abs_of_nonneg (sq_nonneg L)]
    have ht1 : |dirWick (L * m) K 4 (fun _ => 1) (extendPosBox K η)| ≤ C4 * S ^ 4 := hC4 η
    have ht2 : |dirWick (L * m) K 2 (dirWickShiftUnit (L * m)) (extendPosBox K η)| ≤ C2 * S ^ 4 :=
      (hC2 η).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS1 (by norm_num)) hC2_nn)
    have htri1 := abs_add_le (dirWick (L * m) K 4 (fun _ => 1) (extendPosBox K η) -
      6 * dirWick (L * m) K 2 (dirWickShiftUnit (L * m)) (extendPosBox K η))
      (3 * ∫ u in unitSquare, (dirWickShiftUnit (L * m) u) ^ 2)
    have htri2 := abs_sub (dirWick (L * m) K 4 (fun _ => 1) (extendPosBox K η))
      (6 * dirWick (L * m) K 2 (dirWickShiftUnit (L * m)) (extendPosBox K η))
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)] at htri2
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)] at htri1
    have hp0 : (1 : ℝ) ≤ S ^ 4 := one_le_pow₀ hS1
    have hmid : |dirWick (L * m) K 4 (fun _ => 1) (extendPosBox K η) -
          6 * dirWick (L * m) K 2 (dirWickShiftUnit (L * m)) (extendPosBox K η) +
          3 * ∫ u in unitSquare, (dirWickShiftUnit (L * m) u) ^ 2| ≤
        (C4 + 6 * C2 + 3 * |∫ u in unitSquare, (dirWickShiftUnit (L * m) u) ^ 2|) * S ^ 4 := by
      nlinarith [ht1, ht2, htri1, htri2, hp0, abs_nonneg (∫ u in unitSquare, (dirWickShiftUnit (L * m) u) ^ 2)]
    exact (mul_le_mul_of_nonneg_left hmid (sq_nonneg L)).trans_eq (by dsimp only [C3]; ring)
  rw [← sq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) hV3_abs 2).trans_eq
    (by dsimp only [S, η, latModeProj, Matrix.mulVec, dotProduct]; ring)

end

end SymmetryPhysics.QFT2D.Phi42D
