/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaBordismSweep
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Horizontal Translation `θ`-Bordisms

Uses the planar-sweep engine from `ThetaBordismSweep` with the closed-form curve
`a(u) = d * stepFun u`, `b(u) = L * u`, `β(u) = -arctan(d * stepFun'(u) / L)` to build:
1. `axisTranslateBordism`: a collared `θ`-bordism from `s` to `s.shift (d • e_j)` along any
   coordinate axis `j : Fin (n + k)`.
2. `ThetaBordism.translateTo`: a collared `θ`-bordism from `s` to `s.shift v` for an arbitrary
   translation vector `v ∈ ℝ^{n+k}`.
-/

noncomputable section

open Set Function Filter Topology Matrix
open scoped Manifold ContDiff RealInnerProductSpace Classical
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
open SymmetryPhysics.Topology.GeometricBordism.Tangential

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

section AxisTranslate

/-- Smooth step function `ψ(u) = smoothTransition (2u - 1/2)`: constant `0` on `(-∞, 1/4]`
and constant `1` on `[3/4, ∞)`. -/
private def stepFun (u : ℝ) : ℝ := Real.smoothTransition (2 * u - 1 / 2)

private lemma contDiff_stepFun : ContDiff ℝ ∞ stepFun :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private lemma stepFun_eq_zero {u : ℝ} (hu : u ≤ 1 / 4) : stepFun u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma stepFun_eq_one {u : ℝ} (hu : 3 / 4 ≤ u) : stepFun u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private lemma deriv_stepFun_eq_zero_of_lt {u : ℝ} (hu : u < 1 / 4) : deriv stepFun u = 0 := by
  have hev : stepFun =ᶠ[𝓝 u] fun _ => (0 : ℝ) :=
    Filter.Eventually.mono (isOpen_Iio.mem_nhds hu) fun t ht => stepFun_eq_zero (le_of_lt ht)
  rw [hev.deriv_eq, deriv_const]

private lemma deriv_stepFun_eq_zero_of_gt {u : ℝ} (hu : 3 / 4 < u) : deriv stepFun u = 0 := by
  have hev : stepFun =ᶠ[𝓝 u] fun _ => (1 : ℝ) :=
    Filter.Eventually.mono (isOpen_Ioi.mem_nhds hu) fun t ht => stepFun_eq_one (le_of_lt ht)
  rw [hev.deriv_eq, deriv_const]

private lemma abs_sin_le_abs (t : ℝ) : |Real.sin t| ≤ |t| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := Real.sin) (C := 1)
    (fun x _ => Real.differentiable_sin x) (fun x _ => by
      rw [Real.norm_eq_abs, (Real.hasDerivAt_sin x).deriv]; exact Real.abs_cos_le_one x)
    convex_univ (mem_univ 0) (mem_univ t)
  simpa [Real.norm_eq_abs] using h

/-- Helper building a scaled collar `M × (c, d) ≃ₘ^∞ O` inside `ProdOpen M I` via `r ↦ r / L`. -/
private def scaledCollarDiffeo {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    {I : TopologicalSpace.Opens ℝ} {O : TopologicalSpace.Opens (ProdOpen M I)}
    {c d L : ℝ} (hL : 0 < L)
    (h1 : ∀ r ∈ Set.Ioo c d, r / L ∈ I)
    (h2 : ∀ (x : M) (r : Set.Ioo c d), (⟨(x, ⟨r.1 / L, h1 r.1 r.2⟩)⟩ : ProdOpen M I) ∈ O)
    (h3 : ∀ q : O, L * q.1.1.2.1 ∈ Set.Ioo c d) :
    Diffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1))
      (M × (⟨Set.Ioo c d, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)) O ∞ where
  toEquiv :=
    { toFun := fun ⟨x, r⟩ => ⟨⟨(x, ⟨r.1 / L, h1 r.1 r.2⟩)⟩, h2 x r⟩
      invFun := fun q => (q.1.1.1, ⟨L * q.1.1.2.1, h3 q⟩)
      left_inv := fun ⟨x, r⟩ => Prod.ext rfl (Subtype.ext (by dsimp; field_simp [hL.ne']))
      right_inv := fun q => Subtype.ext (by
        rcases q with ⟨⟨⟨x, u⟩⟩, hq⟩
        exact congrArg ProdOpen.mk (Prod.ext rfl (Subtype.ext (by dsimp; field_simp [hL.ne'])))) }
  contMDiff_toFun := contMDiff_opens_mk (U := O) <|
    (ProdOpen.diffeo (M := M) (I := I)).contMDiff.comp <| contMDiff_fst.prodMk <|
      contMDiff_opens_mk (U := I)
        (((contMDiff_subtype_val (I := 𝓘(ℝ, ℝ)) (n := ∞) (U := ⟨Set.Ioo c d, isOpen_Ioo⟩)).comp
          contMDiff_snd).div_const L)
  contMDiff_invFun :=
    let hback := (ProdOpen.diffeo (M := M) (I := I)).symm.contMDiff.comp
      (contMDiff_subtype_val (I := 𝓡 (n + 1)) (n := ∞) (U := O))
    (contMDiff_fst.comp hback).prodMk <|
      contMDiff_opens_mk (U := ⟨Set.Ioo c d, isOpen_Ioo⟩) <|
        contMDiff_const.mul ((contMDiff_subtype_val (I := 𝓘(ℝ, ℝ)) (n := ∞) (U := I)).comp
          (contMDiff_snd.comp hback))

/-- Existence of a collared `θ`-bordism translating `s` by `d • e_j` along axis `j` while keeping
every other coordinate `i ≠ j` within the image of `s.e`. -/
theorem exists_axisTranslateBordism_coord_ne {n k N : ℕ} {hN : n + k ≤ N} {hN1 : n + k + 1 ≤ N}
    {θ : TangentialStructure k N} [SOEquivariantStructure θ]
    {X : Type*} [TopologicalSpace X]
    (j : Fin (n + k)) (d : ℝ) (s : ThetaSingularManifold n k N hN θ X) :
    ∃ B : ThetaBordism hN1 s (s.shift (d • EuclideanSpace.single j (1 : ℝ))),
      ∀ i : Fin (n + k), i ≠ j → ∀ z : B.U, ∃ x : s.M, (B.E z) i.castSucc = (s.e x) i := by
  have hds_cd : ContDiff ℝ ∞ (deriv stepFun) := (contDiff_infty_iff_deriv.mp contDiff_stepFun).2
  have hM_bdd : ∃ Mx ≥ 0, ∀ x : s.M, |(s.e x) j| ≤ Mx := by
    by_cases hne : Nonempty s.M
    · obtain ⟨x₁⟩ := hne
      obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMaxOn ⟨x₁, mem_univ x₁⟩
        (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp s.e_smooth.continuous).abs.continuousOn)
      exact ⟨max |(s.e x₀) j| 0, le_max_right _ _, fun x => (hx₀ (mem_univ x)).trans (le_max_left _ _)⟩
    · exact ⟨0, le_refl 0, fun x => (hne ⟨x⟩).elim⟩
  have hM1_bdd : ∃ M1 ≥ 0, ∀ u : ℝ, |deriv stepFun u| ≤ M1 := by
    obtain ⟨u₀, _, hu₀⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1).exists_isMaxOn
      ⟨0, left_mem_Icc.mpr zero_le_one⟩ hds_cd.continuous.abs.continuousOn
    refine ⟨max |deriv stepFun u₀| 0, le_max_right _ _, fun u => ?_⟩
    by_cases h1 : u < 1 / 4
    · rw [deriv_stepFun_eq_zero_of_lt h1, abs_zero]; exact le_max_right _ _
    · by_cases h2 : 3 / 4 < u
      · rw [deriv_stepFun_eq_zero_of_gt h2, abs_zero]; exact le_max_right _ _
      · exact (hu₀ ⟨by linarith, by linarith⟩).trans (le_max_left _ _)
  have hM2_bdd : ∃ M2 ≥ 0, ∀ u : ℝ, |deriv (deriv stepFun) u| ≤ M2 := by
    have hcd2 : Continuous (fun u => |deriv (deriv stepFun) u|) :=
      ((contDiff_infty_iff_deriv.mp hds_cd).2).continuous.abs
    obtain ⟨u₀, _, hu₀⟩ := isCompact_Icc (a := (0 : ℝ)) (b := 1).exists_isMaxOn
      ⟨0, left_mem_Icc.mpr zero_le_one⟩ hcd2.continuousOn
    refine ⟨max |deriv (deriv stepFun) u₀| 0, le_max_right _ _, fun u => ?_⟩
    by_cases h1 : u < 1 / 4
    · have hev : deriv stepFun =ᶠ[𝓝 u] fun _ => (0 : ℝ) :=
        Filter.Eventually.mono (isOpen_Iio.mem_nhds h1) fun t ht => deriv_stepFun_eq_zero_of_lt ht
      rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_max_right _ _
    · by_cases h2 : 3 / 4 < u
      · have hev : deriv stepFun =ᶠ[𝓝 u] fun _ => (0 : ℝ) :=
          Filter.Eventually.mono (isOpen_Ioi.mem_nhds h2) fun t ht => deriv_stepFun_eq_zero_of_gt ht
        rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_max_right _ _
      · exact (hu₀ ⟨by linarith, by linarith⟩).trans (le_max_left _ _)
  let Mx := Classical.choose hM_bdd; have hMx := Classical.choose_spec hM_bdd
  let M1 := Classical.choose hM1_bdd; have hM1 := Classical.choose_spec hM1_bdd
  let M2 := Classical.choose hM2_bdd; have hM2 := Classical.choose_spec hM2_bdd
  let L : ℝ := max 1 (|d| * M1 + 8 * Mx * |d| * M1 + 2 * (|d| * M1) ^ 2 + 2 * Mx * |d| * M2 + 4)
  have hL_ge1 : 1 ≤ L := le_max_left _ _
  have hL_pos : 0 < L := by linarith
  have hL_big : |d| * M1 + 8 * Mx * |d| * M1 + 2 * (|d| * M1) ^ 2 + 2 * Mx * |d| * M2 + 4 ≤ L := le_max_right _ _
  have hMx0 : 0 ≤ Mx := hMx.1; have hM10 : 0 ≤ M1 := hM1.1; have hM20 : 0 ≤ M2 := hM2.1
  let a : ℝ → ℝ := fun u => d * stepFun u
  let b : ℝ → ℝ := fun u => L * u
  let V : ℝ → ℝ := fun u => Real.sqrt (L ^ 2 + (d * deriv stepFun u) ^ 2)
  let β : ℝ → ℝ := fun u => -Real.arctan (d * deriv stepFun u / L)
  have ha_cd : ContDiff ℝ ∞ a := contDiff_const.mul contDiff_stepFun
  have hb_cd : ContDiff ℝ ∞ b := contDiff_const.mul contDiff_id
  have hβ_cd : ContDiff ℝ ∞ β := (Real.contDiff_arctan.comp ((contDiff_const.mul hds_cd).div_const L)).neg
  have hV_pos : ∀ u, 0 < V u := fun u => Real.sqrt_pos.mpr (by positivity)
  have hV_ge : ∀ u, L ≤ V u := fun u => by
    rw [← Real.sqrt_sq (le_of_lt hL_pos)]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (d * deriv stepFun u)])
  have hcosβ : ∀ u, Real.cos (β u) = L / V u := fun u => by
    dsimp only [β, V]; rw [Real.cos_neg, Real.cos_arctan]
    have h1 : 1 + (d * deriv stepFun u / L) ^ 2 = (L ^ 2 + (d * deriv stepFun u) ^ 2) / L ^ 2 := by
      field_simp [hL_pos.ne']
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hL_pos), one_div_div]
  have hsinβ : ∀ u, Real.sin (β u) = -(d * deriv stepFun u) / V u := fun u => by
    dsimp only [β, V]; rw [Real.sin_neg, Real.sin_arctan]
    have h1 : 1 + (d * deriv stepFun u / L) ^ 2 = (L ^ 2 + (d * deriv stepFun u) ^ 2) / L ^ 2 := by
      field_simp [hL_pos.ne']
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq (le_of_lt hL_pos)]
    field_simp [hL_pos.ne', (hV_pos u).ne']
  have ha_deriv : ∀ u, HasDerivAt a (-V u * Real.sin (β u)) u := fun u => by
    have h1 : HasDerivAt a (d * deriv stepFun u) u :=
      (contDiff_stepFun.differentiable (by simp) u).hasDerivAt.const_mul d
    convert h1 using 1; rw [hsinβ u]; field_simp [(hV_pos u).ne']
  have hb_deriv : ∀ u, HasDerivAt b (V u * Real.cos (β u)) u := fun u => by
    have h1 : HasDerivAt b L u := by simpa using (hasDerivAt_id u).const_mul L
    convert h1 using 1; rw [hcosβ u]; field_simp [(hV_pos u).ne']
  have hdβ_bound : ∀ u, |deriv β u| ≤ |d| * M2 / L := fun u => by
    have h1 : HasDerivAt (fun t => d * deriv stepFun t / L) (d * deriv (deriv stepFun) u / L) u :=
      ((hds_cd.differentiable (by simp) u).hasDerivAt.const_mul d).div_const L
    have h2 : HasDerivAt β (-(1 / (1 + (d * deriv stepFun u / L) ^ 2) * (d * deriv (deriv stepFun) u / L))) u :=
      ((Real.hasDerivAt_arctan _).comp u h1).neg
    rw [h2.deriv, abs_neg, abs_mul, one_div, abs_inv]
    have hden : (1 : ℝ) ≤ |1 + (d * deriv stepFun u / L) ^ 2| := by
      rw [abs_of_pos (by positivity)]; linarith [sq_nonneg (d * deriv stepFun u / L)]
    have hinv : |1 + (d * deriv stepFun u / L) ^ 2|⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hden
    calc |1 + (d * deriv stepFun u / L) ^ 2|⁻¹ * |d * deriv (deriv stepFun) u / L|
        ≤ 1 * (|d| * M2 / L) := mul_le_mul hinv (by
          rw [abs_div, abs_mul, abs_of_pos hL_pos]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hM2.2 u) (abs_nonneg d)) (le_of_lt hL_pos))
          (abs_nonneg _) zero_le_one
      _ = |d| * M2 / L := one_mul _
  have hlam : ∀ (x : s.M) (u : ℝ), 0 < (s.e x) j * deriv β u + V u := fun x u => by
    have h1 : |(s.e x) j * deriv β u| ≤ Mx * (|d| * M2 / L) := by
      rw [abs_mul]; exact mul_le_mul (hMx.2 x) (hdβ_bound u) (abs_nonneg _) hMx0
    have h2 : Mx * (|d| * M2 / L) < L := by
      rw [mul_div_assoc', div_lt_iff₀ hL_pos]
      have hsq : L ≤ L * L := by nlinarith
      nlinarith [mul_nonneg (abs_nonneg d) hM10, mul_nonneg hMx0 (mul_nonneg (abs_nonneg d) hM10),
        sq_nonneg (|d| * M1)]
    linarith [(abs_le.mp h1).1, hV_ge u]
  let I : TopologicalSpace.Opens ℝ := ⟨Set.Ioo (-1 / 8) (9 / 8), isOpen_Ioo⟩
  let E : ProdOpen s.M I → EuclideanSpace ℝ (Fin (n + k + 1)) :=
    planarSweepPsi j a b β ∘ straightProdEmb s.e I
  have hsw := planarSweep_smooth_imm_gauss s.e_smooth s.e_imm hN1 I j
    ha_cd hb_cd hβ_cd ha_deriv hb_deriv (fun x u => (hlam x u.1).ne')
  have hE_cd : ContMDiff (𝓡 (n + 1)) (𝓡 (n + k + 1)) ∞ E := hsw.1
  have hE_imm : ∀ p, Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E p) := by
    obtain ⟨h, _⟩ := hsw.2; exact h
  have hE_gauss : ∀ p : ProdOpen s.M I,
      bordismNormalGaussMap n E hE_imm hN1 p =
        planarRot (N := N) ⟨j.1, lt_of_lt_of_le (Nat.lt_succ_of_lt j.2) hN1⟩
          ⟨n + k, hN1⟩ (fun h => Nat.ne_of_lt j.2 (congrArg Fin.val h)) (β p.1.2.1) •
          normalGaussMap n s.e s.e_imm (Nat.le_of_succ_le hN1) p.1.1 := by
    obtain ⟨_, hg⟩ := hsw.2; exact hg
  have hsin_bound : ∀ u, |Real.sin (β u)| ≤ |d| * M1 / L := fun u => by
    rw [hsinβ u, abs_div, abs_neg, abs_mul, abs_of_pos (hV_pos u)]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hM1.2 u) (abs_nonneg d)) hL_pos (hV_ge u)
  have hcos_lower : ∀ u, 1 / 2 ≤ Real.cos (β u) := fun u => by
    rw [hcosβ u, div_le_div_iff₀ zero_lt_two (hV_pos u), one_mul]
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ L * 2)]
    apply Real.sqrt_le_sqrt
    have hdm : |d * deriv stepFun u| ≤ L := by
      rw [abs_mul]; linarith [mul_le_mul_of_nonneg_left (hM1.2 u) (abs_nonneg d),
        mul_nonneg hMx0 (mul_nonneg (abs_nonneg d) hM10), sq_nonneg (|d| * M1),
        mul_nonneg hMx0 (mul_nonneg (abs_nonneg d) hM20)]
    have hsq : (d * deriv stepFun u) ^ 2 ≤ L ^ 2 := by nlinarith [abs_le.mp hdm]
    nlinarith
  have hE_cast : ∀ (q : ProdOpen s.M I),
      E q (Fin.castSucc j) = (s.e q.1.1) j * Real.cos (β q.1.2.1) + a q.1.2.1 := fun q => by
    simp [E, planarSweepPsi, straightProdEmb, snocVec]
  have hE_last : ∀ (q : ProdOpen s.M I),
      E q (Fin.last (n + k)) = (s.e q.1.1) j * Real.sin (β q.1.2.1) + b q.1.2.1 := fun q => by
    have hne_j : Fin.last (n + k) ≠ Fin.castSucc j := (Fin.castSucc_lt_last j).ne'
    simp [E, planarSweepPsi, straightProdEmb, snocVec, hne_j]
  have hE_inj : Injective E := fun p₁ p₂ hEq => by
    have hu_eq : p₁.1.2.1 = p₂.1.2.1 := by
      by_contra hne
      have hlt_imp : ∀ (q₁ q₂ : ProdOpen s.M I), q₁.1.2.1 < q₂.1.2.1 → E q₁ ≠ E q₂ := fun q₁ q₂ hlt hEeq => by
        let u₁ := q₁.1.2.1; let u₂ := q₂.1.2.1; let r₁ := (s.e q₁.1.1) j
        have hdot0 : (E q₂ (Fin.castSucc j) - E q₁ (Fin.castSucc j)) * (-Real.sin (β u₂)) +
            (E q₂ (Fin.last (n + k)) - E q₁ (Fin.last (n + k))) * Real.cos (β u₂) = 0 := by rw [hEeq]; ring
        have hident : (E q₂ (Fin.castSucc j) - E q₁ (Fin.castSucc j)) * (-Real.sin (β u₂)) +
            (E q₂ (Fin.last (n + k)) - E q₁ (Fin.last (n + k))) * Real.cos (β u₂) =
            (a u₂ - a u₁) * (-Real.sin (β u₂)) + (b u₂ - b u₁) * Real.cos (β u₂) +
            r₁ * Real.sin (β u₂ - β u₁) := by
          rw [hE_cast q₂, hE_cast q₁, hE_last q₂, hE_last q₁, Real.sin_sub]; ring
        have hpos_u : 0 < u₂ - u₁ := sub_pos.mpr hlt
        have ha_lip : |a u₂ - a u₁| ≤ |d| * M1 * (u₂ - u₁) := by
          have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := a) (C := |d| * M1)
            (fun t _ => ha_cd.differentiable (by simp) t) (fun t _ => by
              rw [Real.norm_eq_abs, ((contDiff_stepFun.differentiable (by simp) t).hasDerivAt.const_mul d).deriv, abs_mul]
              exact mul_le_mul_of_nonneg_left (hM1.2 t) (abs_nonneg d))
            convex_univ (mem_univ u₁) (mem_univ u₂)
          simpa [Real.norm_eq_abs, abs_of_pos hpos_u] using h
        have hβ_lip : |β u₂ - β u₁| ≤ (|d| * M2 / L) * (u₂ - u₁) := by
          have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := β) (C := |d| * M2 / L)
            (fun t _ => hβ_cd.differentiable (by simp) t) (fun t _ => by rw [Real.norm_eq_abs]; exact hdβ_bound t)
            convex_univ (mem_univ u₁) (mem_univ u₂)
          simpa [Real.norm_eq_abs, abs_of_pos hpos_u] using h
        have ht1 : |(a u₂ - a u₁) * (-Real.sin (β u₂))| ≤ ((|d| * M1) ^ 2 / L) * (u₂ - u₁) := by
          rw [abs_mul, abs_neg]
          calc |a u₂ - a u₁| * |Real.sin (β u₂)|
              ≤ (|d| * M1 * (u₂ - u₁)) * (|d| * M1 / L) :=
                mul_le_mul ha_lip (hsin_bound u₂) (abs_nonneg _) (by positivity)
            _ = ((|d| * M1) ^ 2 / L) * (u₂ - u₁) := by ring
        have ht2 : (L / 2) * (u₂ - u₁) ≤ (b u₂ - b u₁) * Real.cos (β u₂) := by
          have hbu : b u₂ - b u₁ = L * (u₂ - u₁) := by dsimp [b]; ring
          rw [hbu]
          calc L / 2 * (u₂ - u₁) = L * (u₂ - u₁) * (1 / 2) := by ring
            _ ≤ L * (u₂ - u₁) * Real.cos (β u₂) :=
              mul_le_mul_of_nonneg_left (hcos_lower u₂) (mul_nonneg (le_of_lt hL_pos) (le_of_lt (sub_pos.mpr hlt)))
        have ht3 : |r₁ * Real.sin (β u₂ - β u₁)| ≤ (Mx * |d| * M2 / L) * (u₂ - u₁) := by
          rw [abs_mul]
          calc |r₁| * |Real.sin (β u₂ - β u₁)|
              ≤ Mx * |β u₂ - β u₁| := mul_le_mul (hMx.2 q₁.1.1) (abs_sin_le_abs _) (abs_nonneg _) hMx0
            _ ≤ Mx * ((|d| * M2 / L) * (u₂ - u₁)) := mul_le_mul_of_nonneg_left hβ_lip hMx0
            _ = (Mx * |d| * M2 / L) * (u₂ - u₁) := by ring
        have hpos_coeff : (|d| * M1) ^ 2 / L + Mx * |d| * M2 / L < L / 2 := by
          rw [← add_div, div_lt_div_iff₀ hL_pos zero_lt_two]
          have hsq : L ≤ L * L := by nlinarith
          linarith [mul_nonneg (abs_nonneg d) hM10, mul_nonneg hMx0 (mul_nonneg (abs_nonneg d) hM10)]
        have hmul := mul_lt_mul_of_pos_right hpos_coeff (sub_pos.mpr hlt)
        have h1' := (abs_le.mp ht1).1; have h3' := (abs_le.mp ht3).1
        linarith
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hlt_imp p₁ p₂ hlt hEq
      · exact hlt_imp p₂ p₁ hgt hEq.symm
    have hx_eq : p₁.1.1 = p₂.1.1 := by
      apply s.e_inj; ext i
      by_cases hij : i = j
      · subst hij
        have h1 : E p₁ (Fin.castSucc i) = E p₂ (Fin.castSucc i) := congrArg (fun v => v (Fin.castSucc i)) hEq
        rw [hE_cast p₁, hE_cast p₂, hu_eq] at h1
        have hc : (s.e p₁.1.1 i - s.e p₂.1.1 i) * Real.cos (β p₂.1.2.1) = 0 := by linarith
        have hcos_pos : 0 < Real.cos (β p₂.1.2.1) := by linarith [hcos_lower p₂.1.2.1]
        have h0 : s.e p₁.1.1 i - s.e p₂.1.1 i = 0 := (mul_eq_zero.mp hc).resolve_right hcos_pos.ne'
        linarith
      · have h1 : E p₁ (Fin.castSucc i) = E p₂ (Fin.castSucc i) := congrArg (fun v => v (Fin.castSucc i)) hEq
        have hne1 : Fin.castSucc i ≠ Fin.castSucc j := fun h => hij (Fin.castSucc_injective _ h)
        have hne2 : Fin.castSucc i ≠ Fin.last (n + k) := (Fin.castSucc_lt_last i).ne
        simpa [E, planarSweepPsi, straightProdEmb, snocVec, hne1, hne2] using h1
    cases p₁; cases p₂; exact congrArg ProdOpen.mk (Prod.ext hx_eq (Subtype.ext hu_eq))
  have hdev_lt : ∀ (x : s.M) (u : ℝ), |(s.e x) j * Real.sin (β u)| < L / 8 := fun x u => by
    rw [abs_mul]
    calc |(s.e x) j| * |Real.sin (β u)|
        ≤ Mx * (|d| * M1 / L) := mul_le_mul (hMx.2 x) (hsin_bound u) (abs_nonneg _) hMx0
      _ < L / 8 := by
        rw [mul_div_assoc', div_lt_div_iff₀ hL_pos (by norm_num : (0 : ℝ) < 8)]
        have hsq : L ≤ L * L := by nlinarith
        nlinarith [mul_nonneg (abs_nonneg d) hM10, sq_nonneg (|d| * M1),
          mul_nonneg hMx0 (mul_nonneg (abs_nonneg d) hM20)]
  have hE_left : ∀ (x : s.M) (u : I), u.1 < 1 / 4 → E ⟨(x, u)⟩ = snocVec (n + k) (s.e x, L * u.1) := fun x u hu => by
    have hβ0 : β u.1 = 0 := by dsimp [β]; rw [deriv_stepFun_eq_zero_of_lt hu]; simp
    have ha0 : a u.1 = 0 := by dsimp [a]; rw [stepFun_eq_zero (le_of_lt hu)]; ring
    ext i; refine Fin.lastCases ?_ (fun r => ?_) i
    · have hne : Fin.last (n + k) ≠ Fin.castSucc j := (Fin.castSucc_lt_last j).ne'
      simp [E, planarSweepPsi, straightProdEmb, snocVec, hne, hβ0, b]
    · by_cases hr : r = j
      · subst hr; simp [E, planarSweepPsi, straightProdEmb, snocVec, hβ0, ha0]
      · have hne1 : Fin.castSucc r ≠ Fin.castSucc j := fun h => hr (Fin.castSucc_injective _ h)
        have hne2 : Fin.castSucc r ≠ Fin.last (n + k) := (Fin.castSucc_lt_last r).ne
        simp [E, planarSweepPsi, straightProdEmb, snocVec, hne1, hne2]
  have hE_right : ∀ (x : s.M) (u : I), 3 / 4 < u.1 →
      E ⟨(x, u)⟩ = snocVec (n + k) (s.e x + d • EuclideanSpace.single j (1 : ℝ), L * u.1) := fun x u hu => by
    have hβ0 : β u.1 = 0 := by dsimp [β]; rw [deriv_stepFun_eq_zero_of_gt hu]; simp
    have ha1 : a u.1 = d := by dsimp [a]; rw [stepFun_eq_one (le_of_lt hu)]; ring
    ext i; refine Fin.lastCases ?_ (fun r => ?_) i
    · have hne : Fin.last (n + k) ≠ Fin.castSucc j := (Fin.castSucc_lt_last j).ne'
      simp [E, planarSweepPsi, straightProdEmb, snocVec, hne, hβ0, b]
    · by_cases hr : r = j
      · subst hr; simp [E, planarSweepPsi, straightProdEmb, snocVec, hβ0, ha1, PiLp.single_apply]
      · have hne1 : Fin.castSucc r ≠ Fin.castSucc j := fun h => hr (Fin.castSucc_injective _ h)
        have hne2 : Fin.castSucc r ≠ Fin.last (n + k) := (Fin.castSucc_lt_last r).ne
        simp [E, planarSweepPsi, straightProdEmb, snocVec, hne1, hne2, PiLp.single_apply, hr]
  have htau_lt : ∀ p : ProdOpen s.M I, E p (Fin.last (n + k)) < L / 8 ↔ p.1.2.1 < 1 / 8 := fun p => by
    constructor
    · intro hlt; by_contra hge; have hge' : 1 / 8 ≤ p.1.2.1 := not_lt.mp hge
      by_cases h1 : p.1.2.1 < 1 / 4
      · have hτ : E p (Fin.last (n + k)) = L * p.1.2.1 := by
          have := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k + 1)) => v (Fin.last (n + k))) (hE_left p.1.1 p.1.2 h1)
          simpa [snocVec] using this
        have := mul_le_mul_of_nonneg_left hge' (le_of_lt hL_pos); linarith
      · have hτ : E p (Fin.last (n + k)) = (s.e p.1.1) j * Real.sin (β p.1.2.1) + L * p.1.2.1 := hE_last p
        have hdev := (abs_lt.mp (hdev_lt p.1.1 p.1.2.1)).1
        have := mul_le_mul_of_nonneg_left (not_lt.mp h1) (le_of_lt hL_pos); linarith
    · intro hu
      have hτ : E p (Fin.last (n + k)) = L * p.1.2.1 := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k + 1)) => v (Fin.last (n + k))) (hE_left p.1.1 p.1.2 (by linarith))
        simpa [snocVec] using this
      have := mul_lt_mul_of_pos_left hu hL_pos; linarith
  have htau_gt : ∀ p : ProdOpen s.M I, L - L / 8 < E p (Fin.last (n + k)) ↔ 7 / 8 < p.1.2.1 := fun p => by
    constructor
    · intro hgt; by_contra hle; have hle' : p.1.2.1 ≤ 7 / 8 := not_lt.mp hle
      by_cases h1 : 3 / 4 < p.1.2.1
      · have hτ : E p (Fin.last (n + k)) = L * p.1.2.1 := by
          have := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k + 1)) => v (Fin.last (n + k))) (hE_right p.1.1 p.1.2 h1)
          simpa [snocVec] using this
        have := mul_le_mul_of_nonneg_left hle' (le_of_lt hL_pos); linarith
      · have hτ : E p (Fin.last (n + k)) = (s.e p.1.1) j * Real.sin (β p.1.2.1) + L * p.1.2.1 := hE_last p
        have hdev := (abs_lt.mp (hdev_lt p.1.1 p.1.2.1)).2
        have := mul_le_mul_of_nonneg_left (not_lt.mp h1) (le_of_lt hL_pos); linarith
    · intro hu
      have hτ : E p (Fin.last (n + k)) = L * p.1.2.1 := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k + 1)) => v (Fin.last (n + k))) (hE_right p.1.1 p.1.2 (by linarith))
        simpa [snocVec] using this
      have := mul_lt_mul_of_pos_left hu hL_pos; linarith
  have htau_slab : ∀ p : ProdOpen s.M I, (0 ≤ E p (Fin.last (n + k)) ∧ E p (Fin.last (n + k)) ≤ L) ↔
      (0 ≤ p.1.2.1 ∧ p.1.2.1 ≤ 1) := fun p => by
    constructor
    · rintro ⟨h0, h1⟩; refine ⟨?_, ?_⟩
      · by_contra hlt; have hlt' : p.1.2.1 < 0 := lt_of_not_ge hlt
        have hτ : E p (Fin.last (n + k)) = L * p.1.2.1 := by
          have := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k + 1)) => v (Fin.last (n + k))) (hE_left p.1.1 p.1.2 (by linarith))
          simpa [snocVec] using this
        have := mul_neg_of_pos_of_neg hL_pos hlt'; linarith
      · by_contra hgt; have hgt' : 1 < p.1.2.1 := lt_of_not_ge hgt
        have hτ : E p (Fin.last (n + k)) = L * p.1.2.1 := by
          have := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k + 1)) => v (Fin.last (n + k))) (hE_right p.1.1 p.1.2 (by linarith))
          simpa [snocVec] using this
        have := mul_lt_mul_of_pos_left hgt' hL_pos; linarith
    · rintro ⟨h0, h1⟩
      by_cases ha1 : p.1.2.1 < 1 / 4
      · have hτ : E p (Fin.last (n + k)) = L * p.1.2.1 := by
          have := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k + 1)) => v (Fin.last (n + k))) (hE_left p.1.1 p.1.2 ha1)
          simpa [snocVec] using this
        exact ⟨by rw [hτ]; exact mul_nonneg (le_of_lt hL_pos) h0,
          by rw [hτ]; have := mul_le_mul_of_nonneg_left h1 (le_of_lt hL_pos); linarith⟩
      · by_cases ha2 : 3 / 4 < p.1.2.1
        · have hτ : E p (Fin.last (n + k)) = L * p.1.2.1 := by
            have := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k + 1)) => v (Fin.last (n + k))) (hE_right p.1.1 p.1.2 ha2)
            simpa [snocVec] using this
          exact ⟨by rw [hτ]; exact mul_nonneg (le_of_lt hL_pos) h0,
            by rw [hτ]; have := mul_le_mul_of_nonneg_left h1 (le_of_lt hL_pos); linarith⟩
        · have hτ : E p (Fin.last (n + k)) = (s.e p.1.1) j * Real.sin (β p.1.2.1) + L * p.1.2.1 := hE_last p
          have hdev := abs_lt.mp (hdev_lt p.1.1 p.1.2.1)
          have hlo := mul_le_mul_of_nonneg_left (not_lt.mp ha1) (le_of_lt hL_pos)
          have hhi := mul_le_mul_of_nonneg_left (not_lt.mp ha2) (le_of_lt hL_pos)
          exact ⟨by linarith, by linarith⟩
  let jN : Fin N := ⟨j.1, lt_of_lt_of_le (Nat.lt_succ_of_lt j.2) hN1⟩
  let lastN : Fin N := ⟨n + k, hN1⟩
  have hneN : jN ≠ lastN := fun h => Nat.ne_of_lt j.2 (congrArg Fin.val h)
  let liftMap : C(ProdOpen s.M I, θ.B) :=
    ⟨fun p => SOEquivariantStructure.act (planarRot (N := N) jN lastN hneN (β p.1.2.1)) (s.lift.lift p.1.1),
      (SOEquivariantStructure.continuous_act (θ := θ)).comp <|
        ((continuous_planarRot jN lastN hneN).comp (hβ_cd.continuous.comp
          (continuous_subtype_val.comp (continuous_snd.comp ProdOpen.toProdHomeo.continuous)))).prodMk
        (s.lift.lift.continuous.comp (continuous_fst.comp ProdOpen.toProdHomeo.continuous))⟩
  let Oleft : TopologicalSpace.Opens (ProdOpen s.M I) :=
    ⟨{p | E p (Fin.last (n + k)) < L / 8},
      isOpen_lt ((EuclideanSpace.proj (Fin.last (n + k))).continuous.comp hE_cd.continuous) continuous_const⟩
  let Oright : TopologicalSpace.Opens (ProdOpen s.M I) :=
    ⟨{p | L - L / 8 < E p (Fin.last (n + k))},
      isOpen_lt continuous_const ((EuclideanSpace.proj (Fin.last (n + k))).continuous.comp hE_cd.continuous)⟩
  let leftC := scaledCollarDiffeo (n := n) (O := Oleft) (c := -(L / 8)) (d := L / 8) hL_pos
    (fun r hr => ⟨by rw [lt_div_iff₀ hL_pos]; linarith [hr.1], by rw [div_lt_iff₀ hL_pos]; linarith [hr.2]⟩)
    (fun x r => (htau_lt _).mpr (by rw [div_lt_iff₀ hL_pos]; linarith [r.2.2]))
    (fun q => ⟨by have := mul_lt_mul_of_pos_left q.1.1.2.2.1 hL_pos; linarith,
      by have := mul_lt_mul_of_pos_left ((htau_lt q.1).mp q.2) hL_pos; linarith⟩)
  let rightC := scaledCollarDiffeo (n := n) (O := Oright) (c := L - L / 8) (d := L + L / 8) hL_pos
    (fun r hr => ⟨by rw [lt_div_iff₀ hL_pos]; linarith [hr.1], by rw [div_lt_iff₀ hL_pos]; linarith [hr.2]⟩)
    (fun x r => (htau_gt _).mpr (by rw [lt_div_iff₀ hL_pos]; linarith [r.2.1]))
    (fun q => ⟨by have := mul_lt_mul_of_pos_left ((htau_gt q.1).mp q.2) hL_pos; linarith,
      by have := mul_lt_mul_of_pos_left q.1.1.2.2.2 hL_pos; linarith⟩)
  have hcoord : ∀ i : Fin (n + k), i ≠ j → ∀ p : ProdOpen s.M I, (E p) i.castSucc = (s.e p.1.1) i := by
    intro i hne p
    have hne1 : i.castSucc ≠ j.castSucc := fun h => hne (Fin.castSucc_injective _ h)
    have hne2 : i.castSucc ≠ Fin.last (n + k) := (Fin.castSucc_lt_last i).ne
    simp [E, planarSweepPsi, straightProdEmb, hne1, hne2]
  exact
    ⟨{
      L := L, L_pos := hL_pos, δ := L / 8, δ_pos := by linarith, δ_lt := by linarith
      U := ProdOpen s.M I, E := E, E_smooth := hE_cd, E_imm := hE_imm, E_inj := hE_inj
      tau_bounds := fun p => by
        by_cases h1 : p.1.2.1 < 1 / 4
        · have hτ : E p (Fin.last (n + k)) = L * p.1.2.1 := by
            have := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k + 1)) => v (Fin.last (n + k))) (hE_left p.1.1 p.1.2 h1)
            simpa [snocVec] using this
          have hlo := mul_lt_mul_of_pos_left p.1.2.2.1 hL_pos
          have hhi := mul_lt_mul_of_pos_left h1 hL_pos
          exact ⟨by linarith, by linarith⟩
        · by_cases h2 : 3 / 4 < p.1.2.1
          · have hτ : E p (Fin.last (n + k)) = L * p.1.2.1 := by
              have := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k + 1)) => v (Fin.last (n + k))) (hE_right p.1.1 p.1.2 h2)
              simpa [snocVec] using this
            have hlo := mul_lt_mul_of_pos_left h2 hL_pos
            have hhi := mul_lt_mul_of_pos_left p.1.2.2.2 hL_pos
            exact ⟨by linarith, by linarith⟩
          · have hτ : E p (Fin.last (n + k)) = (s.e p.1.1) j * Real.sin (β p.1.2.1) + L * p.1.2.1 := hE_last p
            have hdev := abs_lt.mp (hdev_lt p.1.1 p.1.2.1)
            have hlo := mul_le_mul_of_nonneg_left (not_lt.mp h1) (le_of_lt hL_pos)
            have hhi := mul_le_mul_of_nonneg_left (not_lt.mp h2) (le_of_lt hL_pos)
            exact ⟨by linarith, by linarith⟩
      slab_compact := by
        have hEq : {p : ProdOpen s.M I | 0 ≤ E p (Fin.last (n + k)) ∧ E p (Fin.last (n + k)) ≤ L} =
            ProdOpen.toProdHomeo.symm '' ((Set.univ : Set s.M) ×ˢ {u : I | 0 ≤ u.1 ∧ u.1 ≤ 1}) := by
          ext p; simp only [mem_ofPred_eq, htau_slab, mem_image, mem_prod, mem_univ, true_and]
          exact ⟨fun h => ⟨p.1, h, rfl⟩, fun ⟨q, hq, hqp⟩ => hqp ▸ hq⟩
        rw [hEq]
        refine IsCompact.image (isCompact_univ.prod ?_) ProdOpen.toProdHomeo.symm.continuous
        rw [Topology.IsInducing.subtypeVal.isCompact_iff]
        have hI : (Subtype.val : I → ℝ) '' {u : I | 0 ≤ u.1 ∧ u.1 ≤ 1} = Set.Icc 0 1 := by
          ext t; exact ⟨fun ⟨_, h, ht⟩ => ht ▸ h, fun h => ⟨⟨t, ⟨by linarith [h.1], by linarith [h.2]⟩⟩, h, rfl⟩⟩
        exact hI.symm ▸ isCompact_Icc
      F := ⟨fun p => s.f p.1.1, s.f.continuous.comp (continuous_fst.comp ProdOpen.toProdHomeo.continuous)⟩
      leftCollar := leftC, rightCollar := rightC
      leftCollar_E := fun x r => by
        have hlt : r.1 / L < 1 / 4 := by rw [div_lt_iff₀ hL_pos]; linarith [r.2.2]
        have hmem : r.1 / L ∈ I := ⟨by rw [lt_div_iff₀ hL_pos]; linarith [r.2.1], by rw [div_lt_iff₀ hL_pos]; linarith [r.2.2]⟩
        change E ⟨(x, ⟨r.1 / L, hmem⟩)⟩ = _
        simpa [mul_div_cancel₀ _ hL_pos.ne'] using hE_left x ⟨r.1 / L, hmem⟩ hlt
      rightCollar_E := fun x r => by
        have hgt : 3 / 4 < r.1 / L := by rw [lt_div_iff₀ hL_pos]; linarith [r.2.1]
        have hmem : r.1 / L ∈ I := ⟨by rw [lt_div_iff₀ hL_pos]; linarith [r.2.1], by rw [div_lt_iff₀ hL_pos]; linarith [r.2.2]⟩
        change E ⟨(x, ⟨r.1 / L, hmem⟩)⟩ = _
        simpa [mul_div_cancel₀ _ hL_pos.ne', ThetaSingularManifold.shift] using hE_right x ⟨r.1 / L, hmem⟩ hgt
      leftCollar_F := fun _ _ => rfl, rightCollar_F := fun _ _ => rfl
      lift := ⟨liftMap, fun p => by
        change θ.map (SOEquivariantStructure.act _ (s.lift.lift p.1.1)) = _
        rw [SOEquivariantStructure.map_act, s.lift.map_lift]
        exact (hE_gauss p).symm⟩
      leftCollar_lift := fun x r => by
        have hlt : r.1 / L < 1 / 4 := by rw [div_lt_iff₀ hL_pos]; linarith [r.2.2]
        have hβ0 : β (r.1 / L) = 0 := by dsimp [β]; rw [deriv_stepFun_eq_zero_of_lt hlt]; simp
        change SOEquivariantStructure.act (planarRot (N := N) jN lastN hneN (β (r.1 / L))) (s.lift.lift x) = s.lift.lift x
        rw [hβ0, planarRot_zero, SOEquivariantStructure.one_act]
      rightCollar_lift := fun x r => by
        have hgt : 3 / 4 < r.1 / L := by rw [lt_div_iff₀ hL_pos]; linarith [r.2.1]
        have hβ0 : β (r.1 / L) = 0 := by dsimp [β]; rw [deriv_stepFun_eq_zero_of_gt hgt]; simp
        change SOEquivariantStructure.act (planarRot (N := N) jN lastN hneN (β (r.1 / L))) (s.lift.lift x) = s.lift.lift x
        rw [hβ0, planarRot_zero, SOEquivariantStructure.one_act] },
    fun i hne p => ⟨p.1.1, hcoord i hne p⟩⟩

/-- Collared `θ`-bordism translating `s` by `d • e_j` along coordinate axis `j : Fin (n + k)`. -/
def axisTranslateBordism {n k N : ℕ} {hN : n + k ≤ N} {hN1 : n + k + 1 ≤ N}
    {θ : TangentialStructure k N} [SOEquivariantStructure θ]
    {X : Type*} [TopologicalSpace X]
    (j : Fin (n + k)) (d : ℝ) (s : ThetaSingularManifold n k N hN θ X) :
    ThetaBordism hN1 s (s.shift (d • EuclideanSpace.single j (1 : ℝ))) :=
  (exists_axisTranslateBordism_coord_ne (hN1 := hN1) j d s).choose

/-- Coordinates `i ≠ j` stay within the image of `s.e` throughout `axisTranslateBordism j d s`. -/
lemma axisTranslateBordism_E_coord_ne {n k N : ℕ} {hN : n + k ≤ N} {hN1 : n + k + 1 ≤ N}
    {θ : TangentialStructure k N} [SOEquivariantStructure θ]
    {X : Type*} [TopologicalSpace X]
    (j : Fin (n + k)) (d : ℝ) (s : ThetaSingularManifold n k N hN θ X)
    {i : Fin (n + k)} (hne : i ≠ j) (z : (axisTranslateBordism (hN1 := hN1) j d s).U) :
    ∃ x : s.M, ((axisTranslateBordism (hN1 := hN1) j d s).E z) i.castSucc = (s.e x) i :=
  (exists_axisTranslateBordism_coord_ne (hN1 := hN1) j d s).choose_spec i hne z

/-- Collared `θ`-bordism translating `s` by an arbitrary vector `v ∈ ℝ^{n+k}`, built by chaining
`axisTranslateBordism` across all coordinates `j : Fin (n + k)`. -/
def ThetaBordism.translateTo {n k N : ℕ} {hN : n + k ≤ N} {hN1 : n + k + 1 ≤ N}
    {θ : TangentialStructure k N} [SOEquivariantStructure θ]
    {X : Type*} [TopologicalSpace X]
    (v : EuclideanSpace ℝ (Fin (n + k))) (s : ThetaSingularManifold n k N hN θ X) :
    ThetaBordism hN1 s (s.shift v) := by
  let partialVec : ℕ → EuclideanSpace ℝ (Fin (n + k)) := fun m =>
    WithLp.toLp 2 fun i : Fin (n + k) => if i.1 < m then v i else 0
  have hstep : ∀ m : ℕ, m ≤ n + k → ThetaBordism hN1 s (s.shift (partialVec m)) := by
    intro m; induction m with
    | zero =>
      intro _
      have h0 : partialVec 0 = 0 := by ext i; simp [partialVec]
      exact ThetaBordism.ofDiffeomorph hN1 (Diffeomorph.refl _ _ _)
        (fun x => by change s.e x + partialVec 0 = s.e x; rw [h0, add_zero])
        (fun _ => rfl) (fun _ => rfl)
    | succ m ih =>
      intro hm
      have hprev := ih (Nat.le_of_succ_le hm)
      let j : Fin (n + k) := ⟨m, hm⟩
      have hadd := axisTranslateBordism (hN1 := hN1) j (v j) (s.shift (partialVec m))
      have hrew : ThetaBordism hN1 ((s.shift (partialVec m)).shift (v j • EuclideanSpace.single j (1 : ℝ)))
          (s.shift (partialVec (m + 1))) :=
        ThetaBordism.ofDiffeomorph hN1 (Diffeomorph.refl _ _ _)
          (fun x => by
            change s.e x + partialVec (m + 1) = s.e x + partialVec m + v j • EuclideanSpace.single j (1 : ℝ)
            rw [add_assoc]; congr 1; ext i
            simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
              partialVec]
            by_cases h1 : i.1 < m
            · have hne : i ≠ j := fun h => by rw [h] at h1; exact lt_irrefl m h1
              simp [h1, hne, Nat.lt_succ_of_lt h1]
            · by_cases h2 : i.1 = m
              · have he : i = j := Fin.ext h2
                simp [he, j]
              · have hne : i ≠ j := fun h => h2 (congrArg Fin.val h)
                have hlt : ¬ i.1 < m + 1 := by omega
                simp [h1, hne, hlt])
          (fun _ => rfl) (fun _ => rfl)
      exact (hprev.trans hadd).trans hrew
  have hfull : partialVec (n + k) = v := by ext i; simp [partialVec, i.2]
  exact (hstep (n + k) (le_refl _)).trans
    (ThetaBordism.ofDiffeomorph hN1 (Diffeomorph.refl _ _ _)
      (fun x => by change s.e x + v = s.e x + partialVec (n + k); rw [hfull])
      (fun _ => rfl) (fun _ => rfl))

end AxisTranslate

end SymmetryPhysics.Topology.GeometricBordism.Theta
