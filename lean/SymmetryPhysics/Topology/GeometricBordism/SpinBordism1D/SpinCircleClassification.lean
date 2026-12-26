/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.SmoothDoubleCoverLift
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.SpinStructureOne
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Classification of Spin Structures on `S¹` and Orientation Adjustment

Classifies all `SpinStructure1 (SmoothSphere 1)` into either `lieSpinCircle` or
`boundingSpinCircle` using path lifting on `[0, 2π]` (`spinStructure1_sphere1_cases`), proves
`isOrientReversing_reflS1`, `isOrientPreserving_or_reversing`,
`exists_orientPreserving_diffeo_sphere1`, and `lieSpinCircle_pullback_reflS1`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff Real
open SymmetryPhysics.Topology.GeometricBordism.Generators

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. Angle Parametrization and Classification of `SpinStructure1 (SmoothSphere 1)` -/

/-- Standard angle parametrization `θ ↦ (cos θ, sin θ)` of `SmoothSphere 1`. -/
def spinCircleParam (θ : ℝ) : SmoothSphere 1 :=
  ⟨WithLp.toLp 2 ![Real.cos θ, Real.sin θ], by
    rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq]⟩

lemma continuous_spinCircleParam : Continuous spinCircleParam :=
  Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i <;> [exact Real.continuous_cos; exact Real.continuous_sin])) _

lemma spinCircleParam_zero : spinCircleParam 0 = smoothSphereBasepoint 1 := by
  apply Subtype.ext; ext i; fin_cases i <;> simp [spinCircleParam, smoothSphereBasepoint]

lemma spinCircleParam_add_two_pi (θ : ℝ) : spinCircleParam (θ + 2 * π) = spinCircleParam θ := by
  apply Subtype.ext; ext i; fin_cases i <;> simp [spinCircleParam, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma spinCircleParam_add_pi (θ : ℝ) : spinCircleParam (θ + π) = -(spinCircleParam θ) := by
  apply Subtype.ext; ext i; fin_cases i <;> simp [spinCircleParam, Real.cos_add_pi, Real.sin_add_pi]

lemma sqS1_spinCircleParam (θ : ℝ) : sqS1 (spinCircleParam θ) = spinCircleParam (2 * θ) := by
  apply Subtype.ext; ext i; fin_cases i
  · simp [sqS1, spinCircleParam, Real.cos_two_mul']
  · simp [sqS1, spinCircleParam, Real.sin_two_mul]; ring

lemma spinCircleParam_surj_Icc (z : SmoothSphere 1) :
    ∃ θ ∈ Icc (0 : ℝ) (2 * π), spinCircleParam θ = z := by
  let w : ℂ := ⟨z.1 0, z.1 1⟩
  have hnorm : ‖w‖ = 1 := by
    have hsq := sphere1_sq_sum z
    have hns : Complex.normSq w = 1 := by
      rw [Complex.normSq_apply]; change z.1 0 * z.1 0 + z.1 1 * z.1 1 = 1
      linarith [sq (z.1 0), sq (z.1 1)]
    rw [Complex.norm_def, hns, Real.sqrt_one]
  have hw0 : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm
  have hcos : Real.cos w.arg = z.1 0 := by simpa [w, hnorm] using Complex.cos_arg hw0
  have hsin : Real.sin w.arg = z.1 1 := by simpa [w, hnorm] using Complex.sin_arg w
  by_cases hpos : 0 ≤ w.arg
  · refine ⟨w.arg, ⟨hpos, (Complex.arg_le_pi w).trans (by linarith [Real.pi_pos])⟩, ?_⟩
    apply Subtype.ext; ext i; fin_cases i <;> simp [spinCircleParam, hcos, hsin]
  · refine ⟨w.arg + 2 * π, ⟨by linarith [Complex.neg_pi_lt_arg w], by linarith⟩, ?_⟩
    apply Subtype.ext; ext i; fin_cases i <;>
      simp [spinCircleParam, Real.cos_add_two_pi, Real.sin_add_two_pi, hcos, hsin]

lemma spinCircleParam_eq_iff_Icc {θ₁ θ₂ : ℝ} (h₁ : θ₁ ∈ Icc (0 : ℝ) (2 * π))
    (h₂ : θ₂ ∈ Icc (0 : ℝ) (2 * π)) (heq : spinCircleParam θ₁ = spinCircleParam θ₂) :
    θ₁ = θ₂ ∨ (θ₁ = 0 ∧ θ₂ = 2 * π) ∨ (θ₁ = 2 * π ∧ θ₂ = 0) := by
  have hcos : Real.cos θ₁ = Real.cos θ₂ := congrArg (fun u : SmoothSphere 1 ↦ u.1 0) heq
  have hsin : Real.sin θ₁ = Real.sin θ₂ := congrArg (fun u : SmoothSphere 1 ↦ u.1 1) heq
  have hexp : Complex.exp (θ₁ * Complex.I) = Complex.exp (θ₂ * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    have hc : Complex.cos θ₁ = Complex.cos θ₂ := by exact_mod_cast hcos
    have hs : Complex.sin θ₁ = Complex.sin θ₂ := by exact_mod_cast hsin
    rw [hc, hs]
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hre : θ₁ = θ₂ + k * (2 * π) := by
    have h1 := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.mul_re,
      Complex.re_ofNat, mul_one, mul_zero, add_zero, zero_mul, zero_add, sub_zero] at h1
    linarith
  have hpi : 0 < π := Real.pi_pos
  have hk_lt : (k : ℝ) < 2 := by nlinarith [h₁.2, h₂.1]
  have hk_gt : (-2 : ℝ) < k := by nlinarith [h₁.1, h₂.2]
  have hk_le : k ≤ 1 := Int.lt_add_one_iff.mp (by exact_mod_cast hk_lt)
  have hk_ge : -1 ≤ k := Int.lt_iff_add_one_le.mp (by exact_mod_cast hk_gt)
  interval_cases k
  · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hre
    exact Or.inr (Or.inl ⟨by nlinarith [h₁.1, h₂.2], by nlinarith [h₁.1, h₂.2]⟩)
  · simp only [Int.cast_zero, zero_mul, add_zero] at hre
    exact Or.inl hre
  · simp only [Int.cast_one, one_mul] at hre
    exact Or.inr (Or.inr ⟨by nlinarith [h₁.2, h₂.1], by nlinarith [h₁.2, h₂.1]⟩)

/-- A continuous map `g : [0, 2π] → Y` with `g 0 = g (2π)` descends to a continuous map
`SmoothSphere 1 → Y`. -/
private lemma spinCircleParam_descend {Y : Type*} [TopologicalSpace Y]
    (g : Icc (0 : ℝ) (2 * π) → Y) (hg : Continuous g)
    (hend : g ⟨0, left_mem_Icc.mpr (by positivity)⟩ = g ⟨2 * π, right_mem_Icc.mpr (by positivity)⟩) :
    ∃ f : SmoothSphere 1 → Y, Continuous f ∧ ∀ t : Icc (0 : ℝ) (2 * π), f (spinCircleParam t.1) = g t := by
  let f : SmoothSphere 1 → Y := fun z ↦
    let h := spinCircleParam_surj_Icc z
    g ⟨h.choose, h.choose_spec.1⟩
  have hf_eq : ∀ t : Icc (0 : ℝ) (2 * π), f (spinCircleParam t.1) = g t := fun t ↦ by
    dsimp only [f]
    have h := (spinCircleParam_surj_Icc (spinCircleParam t.1)).choose_spec
    rcases spinCircleParam_eq_iff_Icc h.1 t.2 h.2 with heq | ⟨h0, h2⟩ | ⟨h2, h0⟩
    · congr 1; exact Subtype.ext heq
    · rw [show (⟨_, h.1⟩ : Icc (0 : ℝ) (2 * π)) = ⟨0, left_mem_Icc.mpr (by positivity)⟩ from Subtype.ext h0,
        show t = ⟨2 * π, right_mem_Icc.mpr (by positivity)⟩ from Subtype.ext h2]; exact hend
    · rw [show (⟨_, h.1⟩ : Icc (0 : ℝ) (2 * π)) = ⟨2 * π, right_mem_Icc.mpr (by positivity)⟩ from Subtype.ext h2,
        show t = ⟨0, left_mem_Icc.mpr (by positivity)⟩ from Subtype.ext h0]; exact hend.symm
  refine ⟨f, ?_, hf_eq⟩
  rw [continuous_iff_isClosed]; intro F hF
  have hcomp : Continuous (fun t : Icc (0 : ℝ) (2 * π) ↦ f (spinCircleParam t.1)) :=
    hg.congr fun t ↦ (hf_eq t).symm
  have hcl : IsClosed ((fun t : Icc (0 : ℝ) (2 * π) ↦ f (spinCircleParam t.1)) ⁻¹' F) := hF.preimage hcomp
  have himg : (fun t : Icc (0 : ℝ) (2 * π) ↦ spinCircleParam t.1) ''
      ((fun t : Icc (0 : ℝ) (2 * π) ↦ f (spinCircleParam t.1)) ⁻¹' F) = f ⁻¹' F := by
    ext z; constructor
    · rintro ⟨t, ht, rfl⟩; exact ht
    · intro hz; obtain ⟨θ, hθ, rfl⟩ := spinCircleParam_surj_Icc z; exact ⟨⟨θ, hθ⟩, hz, rfl⟩
  rw [← himg]
  exact (hcl.isCompact.image (continuous_spinCircleParam.comp continuous_subtype_val)).isClosed

/-- Every spin structure on `SmoothSphere 1` is isomorphic either to the trivial Lie-framed spin
structure `lieSpinCircle` or to the connected bounding spin structure `boundingSpinCircle`. -/
theorem spinStructure1_sphere1_cases (P : SpinStructure1 (SmoothSphere 1)) :
    Nonempty (SpinStructure1Iso P lieSpinCircle) ∨
      Nonempty (SpinStructure1Iso P boundingSpinCircle) := by
  have h2pi : (0 : ℝ) ≤ 2 * π := by positivity
  obtain ⟨p₀, hp₀⟩ := P.proj_surjective (spinCircleParam 0)
  obtain ⟨Γ, hΓ_cont, hΓ_0, hΓ_proj⟩ := P.exists_path_lift continuous_spinCircleParam h2pi hp₀
  have hproj_end : P.proj (Γ ⟨2 * π, right_mem_Icc.mpr h2pi⟩) = P.proj p₀ := by
    rw [hΓ_proj]; change spinCircleParam (2 * π) = P.proj p₀
    rw [show (2 * π : ℝ) = 0 + 2 * π by ring, spinCircleParam_add_two_pi, hp₀]
  rcases P.fiber_two p₀ (Γ ⟨2 * π, right_mem_Icc.mpr h2pi⟩) hproj_end.symm with hend | hend
  · -- Case 1: trivial monodromy → global section → isomorphic to `lieSpinCircle`.
    obtain ⟨σ, hσ_cont, hσ_eq⟩ := spinCircleParam_descend Γ hΓ_cont (hΓ_0.trans hend.symm)
    have hσ_proj : ∀ z : SmoothSphere 1, P.proj (σ z) = z := fun z ↦ by
      obtain ⟨θ, hθ, rfl⟩ := spinCircleParam_surj_Icc z
      rw [hσ_eq ⟨θ, hθ⟩, hΓ_proj]
    exact Or.inl ⟨SmoothDoubleCover.isoSymm (P.isoTrivialOfSection σ hσ_cont hσ_proj)⟩
  · -- Case 2: nontrivial monodromy → isomorphic to `boundingSpinCircle`.
    have hpi0 : (0 : ℝ) ≤ π := Real.pi_nonneg
    have hpi2 : π ≤ 2 * π := by linarith [Real.pi_pos]
    let g₁ : Icc (0 : ℝ) π → P.Total := fun t ↦ Γ ⟨2 * t.1, by linarith [t.2.1], by linarith [t.2.2]⟩
    let g₂ : Icc π (2 * π) → P.Total := fun t ↦
      P.deck (Γ ⟨2 * t.1 - 2 * π, by linarith [t.2.1], by linarith [t.2.2]⟩)
    have hg₁ : Continuous g₁ := hΓ_cont.comp (Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) _)
    have hg₂ : Continuous g₂ := P.continuous_deck.comp
      (hΓ_cont.comp (Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).sub continuous_const) _))
    have hglue_eq : g₁ ⟨π, hpi0, le_rfl⟩ = g₂ ⟨π, le_rfl, hpi2⟩ := by
      have h1 : g₁ ⟨π, hpi0, le_rfl⟩ = Γ ⟨2 * π, right_mem_Icc.mpr h2pi⟩ := congrArg Γ (Subtype.ext rfl)
      have h2 : g₂ ⟨π, le_rfl, hpi2⟩ = P.deck (Γ ⟨0, left_mem_Icc.mpr h2pi⟩) :=
        congrArg P.deck (congrArg Γ (Subtype.ext (by ring)))
      rw [h1, h2, hΓ_0]; exact hend
    let g : Icc (0 : ℝ) (2 * π) → P.Total := fun t ↦
      if h : t.1 ≤ π then g₁ ⟨t.1, t.2.1, h⟩ else g₂ ⟨t.1, le_of_not_ge h, t.2.2⟩
    have hg_cont : Continuous g := SmoothDoubleCover.continuous_glue_Icc hpi0 hpi2 hg₁ hg₂ hglue_eq
    have hg_end : g ⟨0, left_mem_Icc.mpr h2pi⟩ = g ⟨2 * π, right_mem_Icc.mpr h2pi⟩ := by
      have h0eq : g ⟨0, left_mem_Icc.mpr h2pi⟩ = Γ ⟨0, left_mem_Icc.mpr h2pi⟩ := by
        simp only [g, dif_pos hpi0, g₁]; exact congrArg Γ (Subtype.ext (by ring))
      have h2gt : ¬ (2 * π ≤ π) := by linarith [Real.pi_pos]
      have h2eq : g ⟨2 * π, right_mem_Icc.mpr h2pi⟩ = P.deck (Γ ⟨2 * π, right_mem_Icc.mpr h2pi⟩) := by
        simp only [g, dif_neg h2gt, g₂]; exact congrArg P.deck (congrArg Γ (Subtype.ext (by ring)))
      rw [h0eq, h2eq, hΓ_0, hend, P.deck_deck]
    obtain ⟨φ, hφ_cont, hφ_eq⟩ := spinCircleParam_descend g hg_cont hg_end
    have hφ_proj : ∀ z : SmoothSphere 1, P.proj (φ z) = boundingSpinCircle.proj z := fun z ↦ by
      obtain ⟨θ, hθ, rfl⟩ := spinCircleParam_surj_Icc z
      rw [hφ_eq ⟨θ, hθ⟩]; change P.proj (g ⟨θ, hθ⟩) = sqS1 (spinCircleParam θ)
      rw [sqS1_spinCircleParam]
      by_cases hle : θ ≤ π
      · simp only [g, dif_pos hle, g₁]; exact hΓ_proj _
      · simp only [g, dif_neg hle, g₂, P.proj_deck]
        rw [hΓ_proj]; change spinCircleParam (2 * θ - 2 * π) = spinCircleParam (2 * θ)
        rw [← spinCircleParam_add_two_pi (2 * θ - 2 * π)]; congr 1; ring
    have hφ_deck : ∀ z : SmoothSphere 1, φ (boundingSpinCircle.deck z) = P.deck (φ z) := fun z ↦ by
      obtain ⟨θ, hθ, rfl⟩ := spinCircleParam_surj_Icc z
      change φ (-(spinCircleParam θ)) = P.deck (φ (spinCircleParam θ))
      rw [← spinCircleParam_add_pi]
      by_cases hle : θ ≤ π
      · have h2 : θ + π ∈ Icc (0 : ℝ) (2 * π) := ⟨by linarith [hθ.1], by linarith⟩
        rw [hφ_eq ⟨θ + π, h2⟩, hφ_eq ⟨θ, hθ⟩]
        by_cases hθ0 : θ = 0
        · subst hθ0
          have h0eq : g ⟨0, hθ⟩ = Γ ⟨0, left_mem_Icc.mpr h2pi⟩ := by
            simp only [g, dif_pos hpi0, g₁]; exact congrArg Γ (Subtype.ext (by ring))
          have hpieq : g ⟨0 + π, h2⟩ = Γ ⟨2 * π, right_mem_Icc.mpr h2pi⟩ := by
            simp only [g, dif_pos (by linarith : (0 + π : ℝ) ≤ π), g₁]
            exact congrArg Γ (Subtype.ext (by ring))
          rw [h0eq, hpieq, hΓ_0, hend]
        · have hgt : ¬ (θ + π ≤ π) := by linarith [lt_of_le_of_ne hθ.1 (Ne.symm hθ0)]
          simp only [g, dif_pos hle, dif_neg hgt, g₁, g₂]
          exact congrArg P.deck (congrArg Γ (Subtype.ext (by ring)))
      · have h2 : θ - π ∈ Icc (0 : ℝ) (2 * π) := ⟨by linarith, by linarith [hθ.2]⟩
        have heq_p : spinCircleParam (θ + π) = spinCircleParam (θ - π) := by
          rw [show θ + π = (θ - π) + 2 * π by ring, spinCircleParam_add_two_pi]
        rw [heq_p, hφ_eq ⟨θ - π, h2⟩, hφ_eq ⟨θ, hθ⟩]
        have hle2 : θ - π ≤ π := by linarith [hθ.2]
        simp only [g, dif_pos hle2, dif_neg hle, g₁, g₂, P.deck_deck]
        exact congrArg Γ (Subtype.ext (by ring))
    exact Or.inr ⟨SmoothDoubleCover.isoSymm
      (SmoothDoubleCover.isoOfContinuousMap (P₁ := boundingSpinCircle) (P₂ := P) φ hφ_cont hφ_proj hφ_deck)⟩

/-! ### 2. Orientation Adjustment on `SmoothSphere 1` via `reflS1` -/

private lemma s1Stereo_inv_formula (t : ℝ) (ht : t ≠ 0) :
    (-(2 * t / (1 + t ^ 2))) / (1 + -((1 - t ^ 2) / (1 + t ^ 2))) = -(1 / t) := by
  have h1 : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
  have h2 : (1 : ℝ) + -((1 - t ^ 2) / (1 + t ^ 2)) = 2 * t ^ 2 / (1 + t ^ 2) := by
    field_simp [h1]; ring
  rw [h2]; field_simp [h1, ht]

/-- `reflS1 : (x, y) ↦ (x, -y)` is orientation-reversing on `orientedSmoothSphere1`. -/
lemma isOrientReversing_reflS1 :
    orientedSmoothSphere1.IsOrientReversing (Y := orientedSmoothSphere1) reflS1 := by
  intro e₁ he₁ e₂ he₂ y _ hy2
  have hneg : ∀ (u : SmoothSphere 1), s1StereoChart0 (reflS1 u) = -(s1StereoChart0 u) := fun u ↦ by
    ext i; rw [Subsingleton.elim i 0]
    change (-(u.1 1)) / (1 + u.1 0) = -(u.1 1 / (1 + u.1 0)); exact neg_div _ _
  have hneg1 : ∀ (u : SmoothSphere 1), s1StereoChart1 (reflS1 u) = -(s1StereoChart1 u) := fun u ↦ by
    ext i; rw [Subsingleton.elim i 0]
    change (-(-(u.1 1))) / (1 + -(u.1 0)) = -((-(u.1 1)) / (1 + -(u.1 0))); exact neg_div _ _
  have htran : ∀ z : EuclideanSpace ℝ (Fin 1), z ≠ 0 →
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 / w 0))
        ((-(1 / (z 0) ^ 2)) • ContinuousLinearMap.id ℝ _) z := fun z hz ↦ by
    have hz0 : z 0 ≠ 0 := fun h ↦ hz (by ext i; rw [Subsingleton.elim i 0]; exact h)
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) / t) (-(1 / (z 0) ^ 2)) (z 0) := by
      simpa [one_div] using hasDerivAt_inv hz0
    have h2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ (1 : ℝ) / w 0)
        ((-(1 / (z 0) ^ 2)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))) z :=
      h1.comp_hasFDerivAt z (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
    have h3 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ) / w 0))
        ((EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun _ : Fin 1 ↦
            (-(1 / (z 0) ^ 2)) • (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)))) z :=
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp z
        (hasFDerivAt_pi.mpr fun _ ↦ h2)
    convert h3 using 1; ext w i; rw [Subsingleton.elim i 0]; simp
  rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl
  · have hEq : s1StereoChart0 ∘ reflS1 ∘ s1StereoChart0.symm = fun w ↦ -w := by
      ext w i; rw [Subsingleton.elim i 0]
      simp only [comp_apply, hneg, s1StereoChart0.right_inv (mem_univ w)]
    have hfn : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ -w) (-(ContinuousLinearMap.id ℝ _)) y :=
      (hasFDerivAt_id y).neg
    rw [hEq]; unfold deriv1; rw [hfn.fderiv]; simp
  · have hy0 : y ≠ 0 := fun h ↦ by
      subst h
      have hsrc : (reflS1 (s1StereoChart0.symm 0)).1 0 = 1 := by
        change (1 - (0 : ℝ) ^ 2) / (1 + (0 : ℝ) ^ 2) = 1; norm_num
      exact hy2 hsrc
    have hev : (s1StereoChart1 ∘ reflS1 ∘ s1StereoChart0.symm) =ᶠ[𝓝 y]
        (fun w : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 / w 0)) := by
      filter_upwards [isOpen_ne.mem_nhds hy0] with w hw
      have hw0 : w 0 ≠ 0 := fun h ↦ hw (by ext i; rw [Subsingleton.elim i 0]; exact h)
      rw [comp_apply, comp_apply, hneg1]
      ext i; rw [Subsingleton.elim i 0]
      change -((-(2 * w 0 / (1 + (w 0) ^ 2))) / (1 + -((1 - (w 0) ^ 2) / (1 + (w 0) ^ 2)))) = 1 / w 0
      rw [s1Stereo_inv_formula (w 0) hw0, neg_neg]
    unfold deriv1; rw [hev.fderiv_eq, (htran y hy0).fderiv]
    have hy0' : y 0 ≠ 0 := fun h ↦ hy0 (by ext i; rw [Subsingleton.elim i 0]; exact h)
    simp only [smul_apply, ContinuousLinearMap.id_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.single_apply, ite_true, mul_one]
    exact neg_lt_zero.mpr (div_pos one_pos (sq_pos_of_ne_zero hy0'))
  · have hy0 : y ≠ 0 := fun h ↦ by
      subst h
      have hsrc : (reflS1 (s1StereoChart1.symm 0)).1 0 = -1 := by
        change -((1 - (0 : ℝ) ^ 2) / (1 + (0 : ℝ) ^ 2)) = -1; norm_num
      exact hy2 hsrc
    have hev : (s1StereoChart0 ∘ reflS1 ∘ s1StereoChart1.symm) =ᶠ[𝓝 y]
        (fun w : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ 1 / w 0)) := by
      filter_upwards [isOpen_ne.mem_nhds hy0] with w hw
      have hw0 : w 0 ≠ 0 := fun h ↦ hw (by ext i; rw [Subsingleton.elim i 0]; exact h)
      rw [comp_apply, comp_apply, hneg]
      ext i; rw [Subsingleton.elim i 0]
      change -((-(2 * w 0 / (1 + (w 0) ^ 2))) / (1 + -((1 - (w 0) ^ 2) / (1 + (w 0) ^ 2)))) = 1 / w 0
      rw [s1Stereo_inv_formula (w 0) hw0, neg_neg]
    unfold deriv1; rw [hev.fderiv_eq, (htran y hy0).fderiv]
    have hy0' : y 0 ≠ 0 := fun h ↦ hy0 (by ext i; rw [Subsingleton.elim i 0]; exact h)
    simp only [smul_apply, ContinuousLinearMap.id_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.single_apply, ite_true, mul_one]
    exact neg_lt_zero.mpr (div_pos one_pos (sq_pos_of_ne_zero hy0'))
  · have hEq : s1StereoChart1 ∘ reflS1 ∘ s1StereoChart1.symm = fun w ↦ -w := by
      ext w i; rw [Subsingleton.elim i 0]
      simp only [comp_apply, hneg1, s1StereoChart1.right_inv (mem_univ w)]
    have hfn : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ -w) (-(ContinuousLinearMap.id ℝ _)) y :=
      (hasFDerivAt_id y).neg
    rw [hEq]; unfold deriv1; rw [hfn.fderiv]; simp

/-- Chain rule for `deriv1` on `EuclideanSpace ℝ (Fin 1)`. -/
lemma deriv1_comp {f g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)}
    {y : EuclideanSpace ℝ (Fin 1)} (hf : DifferentiableAt ℝ f (g y)) (hg : DifferentiableAt ℝ g y) :
    deriv1 (f ∘ g) y = deriv1 f (g y) * deriv1 g y := by
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hlin : ∀ (L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) (v : EuclideanSpace ℝ (Fin 1)),
      L v = (v 0) • L e0 := fun L v ↦ by
    have hv : v = (v 0) • e0 := by ext i; rw [Subsingleton.elim i 0]; simp [e0]
    conv_lhs => rw [hv]; rw [map_smul]
  unfold deriv1; rw [(hf.hasFDerivAt.comp y hg.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply, hlin]
  simp only [PiLp.smul_apply, smul_eq_mul, mul_comm, e0]

/-- On a connected oriented 1-manifold `X`, any diffeomorphism `φ : X.M ≃ₘ^∞ Y.M` is either
orientation-preserving or orientation-reversing. -/
lemma isOrientPreserving_or_reversing {X Y : OrientedSmoothManifold1} [ConnectedSpace X.M]
    (φ : Diffeomorph (𝓡 1) (𝓡 1) X.M Y.M ∞) :
    X.IsOrientPreserving φ ∨ X.IsOrientReversing φ := by
  let posSet : Set X.M := {x | ∃ e₁ ∈ X.orientAtlas, ∃ e₂ ∈ Y.orientAtlas,
    x ∈ e₁.source ∧ φ x ∈ e₂.source ∧ 0 < deriv1 (e₂ ∘ φ ∘ e₁.symm) (e₁ x)}
  let negSet : Set X.M := {x | ∃ e₁ ∈ X.orientAtlas, ∃ e₂ ∈ Y.orientAtlas,
    x ∈ e₁.source ∧ φ x ∈ e₂.source ∧ deriv1 (e₂ ∘ φ ∘ e₁.symm) (e₁ x) < 0}
  have hcd_loc : ∀ e₁ ∈ X.orientAtlas, ∀ e₂ ∈ Y.orientAtlas,
      ContDiffOn ℝ ∞ (e₂ ∘ φ ∘ e₁.symm) (e₁.target ∩ e₁.symm ⁻¹' (φ ⁻¹' e₂.source)) := fun e₁ he₁ e₂ he₂ ↦
    contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas (Y.orientAtlas_subset he₂)).comp
      (φ.contMDiff.comp_contMDiffOn ((contMDiffOn_symm_of_mem_maximalAtlas (X.orientAtlas_subset he₁)).mono
        inter_subset_left)) (fun _ h ↦ h.2))
  have hopen_chart : ∀ e₁ ∈ X.orientAtlas, ∀ e₂ ∈ Y.orientAtlas,
      IsOpen (e₁.target ∩ e₁.symm ⁻¹' (φ ⁻¹' e₂.source)) := fun e₁ _ e₂ _ ↦
    (φ.continuous.comp_continuousOn e₁.continuousOn_invFun).isOpen_inter_preimage e₁.open_target e₂.open_source
  have hne_zero : ∀ e₁ ∈ X.orientAtlas, ∀ e₂ ∈ Y.orientAtlas,
      ∀ y ∈ e₁.target ∩ e₁.symm ⁻¹' (φ ⁻¹' e₂.source), deriv1 (e₂ ∘ φ ∘ e₁.symm) y ≠ 0 := by
    intro e₁ he₁ e₂ he₂ y hy
    have hf : DifferentiableAt ℝ (e₂ ∘ φ ∘ e₁.symm) y :=
      ((hcd_loc e₁ he₁ e₂ he₂).contDiffAt ((hopen_chart e₁ he₁ e₂ he₂).mem_nhds hy)).differentiableAt (by simp)
    have hinv_cd : ContDiffOn ℝ ∞ (e₁ ∘ φ.symm ∘ e₂.symm) (e₂.target ∩ e₂.symm ⁻¹' (φ.symm ⁻¹' e₁.source)) :=
      contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas (X.orientAtlas_subset he₁)).comp
        (φ.symm.contMDiff.comp_contMDiffOn ((contMDiffOn_symm_of_mem_maximalAtlas (Y.orientAtlas_subset he₂)).mono
          inter_subset_left)) (fun _ h ↦ h.2))
    have hinv_open : IsOpen (e₂.target ∩ e₂.symm ⁻¹' (φ.symm ⁻¹' e₁.source)) :=
      (φ.symm.continuous.comp_continuousOn e₂.continuousOn_invFun).isOpen_inter_preimage e₂.open_target e₁.open_source
    have hmem2 : e₂ (φ (e₁.symm y)) ∈ e₂.target ∩ e₂.symm ⁻¹' (φ.symm ⁻¹' e₁.source) :=
      ⟨e₂.map_source hy.2, by change φ.symm (e₂.symm (e₂ (φ (e₁.symm y)))) ∈ e₁.source
                              rw [e₂.left_inv hy.2, φ.symm_apply_apply]; exact e₁.map_target hy.1⟩
    have hg : DifferentiableAt ℝ (e₁ ∘ φ.symm ∘ e₂.symm) (e₂ (φ (e₁.symm y))) :=
      (hinv_cd.contDiffAt (hinv_open.mem_nhds hmem2)).differentiableAt (by simp)
    have hev : (e₁ ∘ φ.symm ∘ e₂.symm) ∘ (e₂ ∘ φ ∘ e₁.symm) =ᶠ[𝓝 y] id := by
      filter_upwards [(hopen_chart e₁ he₁ e₂ he₂).mem_nhds hy] with z hz
      simp only [comp_apply, id_eq, e₂.left_inv hz.2, φ.symm_apply_apply, e₁.right_inv hz.1]
    have h1 : deriv1 ((e₁ ∘ φ.symm ∘ e₂.symm) ∘ (e₂ ∘ φ ∘ e₁.symm)) y = 1 := by
      unfold deriv1; rw [hev.fderiv_eq, fderiv_id]; simp
    rw [deriv1_comp hg hf] at h1
    exact right_ne_zero_of_mul_eq_one h1
  have hsign_indep : ∀ {x : X.M} {e₁ e₁' : OpenPartialHomeomorph X.M _} {e₂ e₂' : OpenPartialHomeomorph Y.M _},
      e₁ ∈ X.orientAtlas → e₁' ∈ X.orientAtlas → e₂ ∈ Y.orientAtlas → e₂' ∈ Y.orientAtlas →
      x ∈ e₁.source → x ∈ e₁'.source → φ x ∈ e₂.source → φ x ∈ e₂'.source →
      (0 < deriv1 (e₂ ∘ φ ∘ e₁.symm) (e₁ x) ↔ 0 < deriv1 (e₂' ∘ φ ∘ e₁'.symm) (e₁' x)) := by
    intro x e₁ e₁' e₂ e₂' he₁ he₁' he₂ he₂' hx1 hx1' hfx2 hfx2'
    have hpos1 : 0 < deriv1 (e₁'.symm.trans e₁) (e₁' x) :=
      X.orientAtlas_pos e₁' he₁' e₁ he₁ (e₁' x) ⟨e₁'.map_source hx1', by simp [e₁'.left_inv hx1', hx1]⟩
    have hpos2 : 0 < deriv1 (e₂.symm.trans e₂') (e₂ (φ x)) :=
      Y.orientAtlas_pos e₂ he₂ e₂' he₂' (e₂ (φ x)) ⟨e₂.map_source hfx2, by simp [e₂.left_inv hfx2, hfx2']⟩
    have hd1 : DifferentiableAt ℝ (e₁'.symm.trans e₁) (e₁' x) :=
      ((contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas (X.orientAtlas_subset he₁)).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas (X.orientAtlas_subset he₁')).mono inter_subset_left) (fun _ h ↦ h.2))).contDiffAt
        ((e₁'.symm.trans e₁).open_source.mem_nhds ⟨e₁'.map_source hx1', by simp [e₁'.left_inv hx1', hx1]⟩)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (e₂.symm.trans e₂') (e₂ (φ x)) :=
      ((contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas (Y.orientAtlas_subset he₂')).comp
        ((contMDiffOn_symm_of_mem_maximalAtlas (Y.orientAtlas_subset he₂)).mono inter_subset_left) (fun _ h ↦ h.2))).contDiffAt
        ((e₂.symm.trans e₂').open_source.mem_nhds ⟨e₂.map_source hfx2, by simp [e₂.left_inv hfx2, hfx2']⟩)).differentiableAt (by simp)
    have hdf : DifferentiableAt ℝ (e₂ ∘ φ ∘ e₁.symm) (e₁ x) :=
      ((hcd_loc e₁ he₁ e₂ he₂).contDiffAt ((hopen_chart e₁ he₁ e₂ he₂).mem_nhds
        ⟨e₁.map_source hx1, by simp [e₁.left_inv hx1, hfx2]⟩)).differentiableAt (by simp)
    have hev : (e₂' ∘ φ ∘ e₁'.symm) =ᶠ[𝓝 (e₁' x)] (e₂.symm.trans e₂') ∘ ((e₂ ∘ φ ∘ e₁.symm) ∘ (e₁'.symm.trans e₁)) := by
      let W := (e₁'.symm.trans e₁).source ∩ (e₁'.target ∩ e₁'.symm ⁻¹' (φ ⁻¹' (e₂.source ∩ e₂'.source)))
      have hWo : IsOpen W := (e₁'.symm.trans e₁).open_source.inter
        ((φ.continuous.comp_continuousOn e₁'.continuousOn_invFun).isOpen_inter_preimage e₁'.open_target
          (e₂.open_source.inter e₂'.open_source))
      filter_upwards [hWo.mem_nhds ⟨⟨e₁'.map_source hx1', by simp [e₁'.left_inv hx1', hx1]⟩,
        e₁'.map_source hx1', by simp [e₁'.left_inv hx1', hfx2, hfx2']⟩] with z hz
      simp only [comp_apply, OpenPartialHomeomorph.trans_apply]
      rw [e₁.left_inv (show e₁'.symm z ∈ e₁.source from hz.1.2),
        e₂.left_inv (show φ (e₁'.symm z) ∈ e₂.source from hz.2.2.1)]
    have hmul : deriv1 (e₂' ∘ φ ∘ e₁'.symm) (e₁' x) =
        deriv1 (e₂.symm.trans e₂') (e₂ (φ x)) * (deriv1 (e₂ ∘ φ ∘ e₁.symm) (e₁ x) * deriv1 (e₁'.symm.trans e₁) (e₁' x)) := by
      have hval1 : (e₁'.symm.trans e₁) (e₁' x) = e₁ x := by simp [e₁'.left_inv hx1']
      have hval2 : ((e₂ ∘ φ ∘ e₁.symm) ∘ (e₁'.symm.trans e₁)) (e₁' x) = e₂ (φ x) := by
        rw [comp_apply, hval1, comp_apply, comp_apply, e₁.left_inv hx1]
      have hfd : deriv1 (e₂' ∘ φ ∘ e₁'.symm) (e₁' x) =
          deriv1 ((e₂.symm.trans e₂') ∘ ((e₂ ∘ φ ∘ e₁.symm) ∘ (e₁'.symm.trans e₁))) (e₁' x) := by
        unfold deriv1; rw [hev.fderiv_eq]
      rw [hfd, deriv1_comp (hval2.symm ▸ hd2) ((hval1.symm ▸ hdf).comp (e₁' x) hd1),
        deriv1_comp (hval1.symm ▸ hdf) hd1, hval1, hval2]
    rw [hmul]; constructor <;> intro h
    · exact mul_pos hpos2 (mul_pos h hpos1)
    · nlinarith [mul_pos hpos2 hpos1]
  have hopen_set : ∀ (S : Set X.M) (P_sign : ℝ → Prop), IsOpen {r : ℝ | P_sign r} →
      (∀ x, x ∈ S ↔ ∃ e₁ ∈ X.orientAtlas, ∃ e₂ ∈ Y.orientAtlas,
        x ∈ e₁.source ∧ φ x ∈ e₂.source ∧ P_sign (deriv1 (e₂ ∘ φ ∘ e₁.symm) (e₁ x))) → IsOpen S := by
    intro S P_sign hPo hS
    rw [isOpen_iff_forall_mem_open]; intro x hx
    obtain ⟨e₁, he₁, e₂, he₂, hx1, hfx2, hsign⟩ := (hS x).mp hx
    have hcont_d : ContinuousOn (fun z ↦ deriv1 (e₂ ∘ φ ∘ e₁.symm) z)
        (e₁.target ∩ e₁.symm ⁻¹' (φ ⁻¹' e₂.source)) := by
      have hfd := ((hcd_loc e₁ he₁ e₂ he₂).fderiv_of_isOpen (m := ∞) (hopen_chart e₁ he₁ e₂ he₂) (by simp)).continuousOn
      exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp_continuousOn
        (hfd.clm_apply continuousOn_const)
    let U := e₁.source ∩ φ ⁻¹' e₂.source ∩ e₁ ⁻¹' {z | P_sign (deriv1 (e₂ ∘ φ ∘ e₁.symm) z)}
    have hUo : IsOpen U := by
      have h1 : IsOpen ((e₁.target ∩ e₁.symm ⁻¹' (φ ⁻¹' e₂.source)) ∩
          (fun z ↦ deriv1 (e₂ ∘ φ ∘ e₁.symm) z) ⁻¹' {r | P_sign r}) :=
        hcont_d.isOpen_inter_preimage (hopen_chart e₁ he₁ e₂ he₂) hPo
      have h2 := e₁.continuousOn_toFun.isOpen_inter_preimage e₁.open_source h1
      have hUeq : U = e₁.source ∩ e₁ ⁻¹' ((e₁.target ∩ e₁.symm ⁻¹' (φ ⁻¹' e₂.source)) ∩
          (fun z ↦ deriv1 (e₂ ∘ φ ∘ e₁.symm) z) ⁻¹' {r | P_sign r}) := by
        ext w; simp only [U, mem_inter_iff, mem_preimage, mem_ofPred_eq]
        exact ⟨fun ⟨⟨hw1, hfw2⟩, hpw⟩ ↦ ⟨hw1, ⟨e₁.map_source hw1, by simp [e₁.left_inv hw1, hfw2]⟩, hpw⟩,
          fun ⟨hw1, ⟨_, hfw2⟩, hpw⟩ ↦ ⟨⟨hw1, by simpa [e₁.left_inv hw1] using hfw2⟩, hpw⟩⟩
      rw [hUeq]; exact h2
    exact ⟨U, fun w hw ↦ (hS w).mpr ⟨e₁, he₁, e₂, he₂, hw.1.1, hw.1.2, hw.2⟩, hUo, ⟨⟨hx1, hfx2⟩, hsign⟩⟩
  have hpos_open : IsOpen posSet := hopen_set posSet (fun r ↦ 0 < r) (isOpen_lt continuous_const continuous_id) (fun _ ↦ Iff.rfl)
  have hneg_open : IsOpen negSet := hopen_set negSet (fun r ↦ r < 0) (isOpen_lt continuous_id continuous_const) (fun _ ↦ Iff.rfl)
  have hcompl : posSetᶜ = negSet := by
    ext x; simp only [mem_compl_iff, mem_ofPred_eq, posSet, negSet]
    obtain ⟨e₁, he₁, hx1⟩ := X.orientAtlas_cover x
    obtain ⟨e₂, he₂, hfx2⟩ := Y.orientAtlas_cover (φ x)
    have hne := hne_zero e₁ he₁ e₂ he₂ (e₁ x) ⟨e₁.map_source hx1, by simp [e₁.left_inv hx1, hfx2]⟩
    constructor
    · intro hnp
      refine ⟨e₁, he₁, e₂, he₂, hx1, hfx2, lt_of_le_of_ne (not_lt.mp fun h ↦ hnp ⟨e₁, he₁, e₂, he₂, hx1, hfx2, h⟩) hne⟩
    · rintro ⟨e₁', he₁', e₂', he₂', hx1', hfx2', hlt⟩ ⟨e₁'', he₁'', e₂'', he₂'', hx1'', hfx2'', hgt⟩
      have := (hsign_indep he₁' he₁'' he₂' he₂'' hx1' hx1'' hfx2' hfx2'').mpr hgt
      linarith
  have hclopen : IsClopen posSet := ⟨isOpen_compl_iff.mp (hcompl.symm ▸ hneg_open), hpos_open⟩
  rcases isClopen_iff.mp hclopen with hemp | huniv
  · right; intro e₁ he₁ e₂ he₂ y hy1 hy2
    have hx : e₁.symm y ∈ negSet := by rw [← hcompl, hemp, compl_empty]; exact mem_univ _
    obtain ⟨e₁', he₁', e₂', he₂', hx1', hfx2', hlt⟩ := hx
    have hnp : ¬ (0 < deriv1 (e₂ ∘ φ ∘ e₁.symm) y) := fun hgt ↦ by
      have hgt' := (hsign_indep he₁ he₁' he₂ he₂' (e₁.map_target hy1) hx1' hy2 hfx2').mp (by simpa [e₁.right_inv hy1] using hgt)
      linarith
    exact lt_of_le_of_ne (not_lt.mp hnp) (hne_zero e₁ he₁ e₂ he₂ y ⟨hy1, hy2⟩)
  · left; intro e₁ he₁ e₂ he₂ y hy1 hy2
    have hx : e₁.symm y ∈ posSet := huniv.symm ▸ mem_univ _
    obtain ⟨e₁', he₁', e₂', he₂', hx1', hfx2', hgt⟩ := hx
    simpa [e₁.right_inv hy1] using (hsign_indep he₁' he₁ he₂' he₂ hx1' (e₁.map_target hy1) hfx2' hy2).mp hgt

/-- Any diffeomorphism from a connected oriented 1-manifold `X` to `SmoothSphere 1` can be adjusted
by `reflS1` to be orientation-preserving. -/
lemma exists_orientPreserving_diffeo_sphere1 (X : OrientedSmoothManifold1) [ConnectedSpace X.M]
    (φ : Diffeomorph (𝓡 1) (𝓡 1) X.M (SmoothSphere 1) ∞) :
    ∃ ψ : Diffeomorph (𝓡 1) (𝓡 1) X.M (SmoothSphere 1) ∞,
      X.IsOrientPreserving (Y := orientedSmoothSphere1) ψ := by
  rcases isOrientPreserving_or_reversing (Y := orientedSmoothSphere1) φ with hpos | hneg
  · exact ⟨φ, hpos⟩
  · refine ⟨φ.trans reflS1, fun e₁ he₁ e₂ he₂ y hy1 hy2 ↦ ?_⟩
    obtain ⟨e₃, he₃, hfx3⟩ := orientedSmoothSphere1.orientAtlas_cover (φ (e₁.symm y))
    have hlt1 := hneg e₁ he₁ e₃ he₃ y hy1 hfx3
    have hlt2 := isOrientReversing_reflS1 e₃ he₃ e₂ he₂ (e₃ (φ (e₁.symm y)))
      (e₃.map_source hfx3) (by simpa [e₃.left_inv hfx3] using hy2)
    have hcd1 : ContDiffOn ℝ ∞ (e₃ ∘ φ ∘ e₁.symm) (e₁.target ∩ e₁.symm ⁻¹' (φ ⁻¹' e₃.source)) :=
      contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas (orientedSmoothSphere1.orientAtlas_subset he₃)).comp
        (φ.contMDiff.comp_contMDiffOn ((contMDiffOn_symm_of_mem_maximalAtlas (X.orientAtlas_subset he₁)).mono
          inter_subset_left)) (fun _ h ↦ h.2))
    have hcd2 : ContDiffOn ℝ ∞ (e₂ ∘ reflS1 ∘ e₃.symm) (e₃.target ∩ e₃.symm ⁻¹' (reflS1 ⁻¹' e₂.source)) :=
      contMDiffOn_iff_contDiffOn.mp ((contMDiffOn_of_mem_maximalAtlas (orientedSmoothSphere1.orientAtlas_subset he₂)).comp
        (reflS1.contMDiff.comp_contMDiffOn ((contMDiffOn_symm_of_mem_maximalAtlas
          (orientedSmoothSphere1.orientAtlas_subset he₃)).mono inter_subset_left)) (fun _ h ↦ h.2))
    have hd1 : DifferentiableAt ℝ (e₃ ∘ φ ∘ e₁.symm) y :=
      (hcd1.contDiffAt (((φ.continuous.comp_continuousOn e₁.continuousOn_invFun).isOpen_inter_preimage
        e₁.open_target e₃.open_source).mem_nhds ⟨hy1, hfx3⟩)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (e₂ ∘ reflS1 ∘ e₃.symm) (e₃ (φ (e₁.symm y))) :=
      (hcd2.contDiffAt (((reflS1.continuous.comp_continuousOn e₃.continuousOn_invFun).isOpen_inter_preimage
        e₃.open_target e₂.open_source).mem_nhds ⟨e₃.map_source hfx3, by simpa [e₃.left_inv hfx3] using hy2⟩)).differentiableAt (by simp)
    have hev : (e₂ ∘ (φ.trans reflS1) ∘ e₁.symm) =ᶠ[𝓝 y] (e₂ ∘ reflS1 ∘ e₃.symm) ∘ (e₃ ∘ φ ∘ e₁.symm) := by
      filter_upwards [((φ.continuous.comp_continuousOn e₁.continuousOn_invFun).isOpen_inter_preimage
        e₁.open_target e₃.open_source).mem_nhds ⟨hy1, hfx3⟩] with z hz
      change e₂ (reflS1 (φ (e₁.symm z))) = e₂ (reflS1 (e₃.symm (e₃ (φ (e₁.symm z)))))
      rw [e₃.left_inv (show φ (e₁.symm z) ∈ e₃.source from hz.2)]
    have hmul : deriv1 (e₂ ∘ (φ.trans reflS1) ∘ e₁.symm) y =
        deriv1 (e₂ ∘ reflS1 ∘ e₃.symm) (e₃ (φ (e₁.symm y))) * deriv1 (e₃ ∘ φ ∘ e₁.symm) y := by
      have hfd : deriv1 (e₂ ∘ (φ.trans reflS1) ∘ e₁.symm) y =
          deriv1 ((e₂ ∘ reflS1 ∘ e₃.symm) ∘ (e₃ ∘ φ ∘ e₁.symm)) y := by
        unfold deriv1; rw [hev.fderiv_eq]
      rw [hfd, deriv1_comp hd2 hd1]; rfl
    rw [hmul]; exact mul_pos_of_neg_of_neg hlt2 hlt1

/-- Pulling back `lieSpinCircle` along `reflS1` yields a spin structure isomorphic to `lieSpinCircle`. -/
lemma lieSpinCircle_pullback_reflS1 :
    Nonempty (SpinStructure1Iso (lieSpinCircle.pullback reflS1.contMDiff) lieSpinCircle) := by
  let ψ : lieSpinCircle.Total → (lieSpinCircle.pullback reflS1.contMDiff).Total :=
    Sum.elim (fun z ↦ ⟨(z, Sum.inl (reflS1 z)), rfl⟩) (fun z ↦ ⟨(z, Sum.inr (reflS1 z)), rfl⟩)
  have hcont : Continuous ψ :=
    Continuous.sumElim
      (Continuous.subtype_mk (continuous_id.prodMk (continuous_inl.comp reflS1.continuous)) _)
      (Continuous.subtype_mk (continuous_id.prodMk (continuous_inr.comp reflS1.continuous)) _)
  exact ⟨SmoothDoubleCover.isoSymm (SmoothDoubleCover.isoOfContinuousMap
    (P₁ := lieSpinCircle) (P₂ := lieSpinCircle.pullback reflS1.contMDiff) ψ hcont
    (fun x ↦ by rcases x with z | z <;> rfl)
    (fun x ↦ by rcases x with z | z <;> rfl))⟩

end SymmetryPhysics.Topology.GeometricBordism
