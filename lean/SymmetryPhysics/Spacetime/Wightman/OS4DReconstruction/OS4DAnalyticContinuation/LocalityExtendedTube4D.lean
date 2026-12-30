/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.EuclidSwapBall4D

/-!
# Analytic Continuation of Adjacent-Point Swap Symmetry to Spacelike Configurations

Propagates the adjacent-point swap symmetry of `osWightmanExt4D` from the open Euclidean ball
around `localityBaseDiff k` (`EuclidSwapBall4D`) along an explicit straight-line path inside
`ExtendedTube (n + 1) ∩ (adjSwapDiffC k)⁻¹ ExtendedTube (n + 1)` to every configuration
`z = ofRealConfig ξ + I • ofRealConfig (etaZeroAt k ε)` with `minkowskiQuad (ξ k) < 0` and
`ε > 0`:

1. `holo_eqOn_ball_of_euclidBall` & `holo_eq_along_path`: multivariable identity theorem from an
   open Euclidean slice to a complex ball and propagation along any continuous path in an open set.
2. `mem_extendedTube_of_zAxis_and_im_cone`: small complex `(0, 3)` boost membership in
   `ExtendedTube (n + 1)` and `(adjSwapDiffC k)⁻¹ ExtendedTube (n + 1)`.
3. `osWightmanExt4D_adjSwap_eq`: for every `ξ` with `minkowskiQuad (ξ k) < 0` and every `ε > 0`,
   `z := ofRealConfig ξ + I • ofRealConfig (etaZeroAt k ε)` and `adjSwapDiffC k z` both lie in
   `ExtendedTube (n + 1)` and satisfy `osWightmanExt4D E (n + 1) z = osWightmanExt4D E (n + 1) (adjSwapDiffC k z)`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
open SymmetryPhysics.QFT2D.Phi42D
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped Matrix BigOperators Classical

noncomputable section

/-! ### Multivariable Identity Theorem on Open Balls and Continuous Paths -/

/-- `ℂ`-linear isometric equivalence flattening `Fin (m * 4) → ℂ` to `Fin m → (Fin 4 → ℂ)`. -/
private def flatConfigCLE (m : ℕ) : (Fin (m * 4) → ℂ) ≃L[ℂ] (Fin m → (Fin 4 → ℂ)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u j μ => u (finProdFinEquiv (j, μ))
      invFun := fun z i => z (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun u => funext fun i => by dsimp only; rw [Prod.mk.eta, Equiv.apply_symm_apply]
      right_inv := fun z => funext fun j => funext fun μ => by simp }

private lemma norm_flatConfigCLE (m : ℕ) (u : Fin (m * 4) → ℂ) :
    ‖flatConfigCLE m u‖ = ‖u‖ := by
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun j =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun μ => norm_le_pi_norm u (finProdFinEquiv (j, μ))
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    have h1 := (norm_le_pi_norm (flatConfigCLE m u (finProdFinEquiv.symm i).1)
      (finProdFinEquiv.symm i).2).trans (norm_le_pi_norm (flatConfigCLE m u) (finProdFinEquiv.symm i).1)
    change ‖u (finProdFinEquiv ((finProdFinEquiv.symm i).1, (finProdFinEquiv.symm i).2))‖ ≤ _ at h1
    rwa [Prod.mk.eta, Equiv.apply_symm_apply] at h1

/-- Diagonal `ℂ`-linear isometry multiplying coordinate `0` by `I` (`ofReal ↦ euclidWick`). -/
private def wickDiagCLE (m : ℕ) : (Fin (m * 4) → ℂ) ≃L[ℂ] (Fin m → (Fin 4 → ℂ)) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u j μ => if μ = 0 then I * u (finProdFinEquiv (j, 0)) else u (finProdFinEquiv (j, μ))
      invFun := fun z i =>
        if (finProdFinEquiv.symm i).2 = 0 then -I * z (finProdFinEquiv.symm i).1 0
        else z (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
      map_add' := fun u v => by
        ext j μ; by_cases h : μ = 0 <;> simp [h, mul_add]
      map_smul' := fun c u => by
        ext j μ; by_cases h : μ = 0
        · simp [h]; ring
        · simp [h]
      left_inv := fun u => by
        ext i; dsimp only
        by_cases h : (finProdFinEquiv.symm i).2 = 0
        · rw [if_pos h, if_pos rfl, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
          congr 1
          have hp : ((finProdFinEquiv.symm i).1, (0 : Fin 4)) = finProdFinEquiv.symm i :=
            Prod.ext rfl h.symm
          rw [hp, Equiv.apply_symm_apply]
        · rw [if_neg h, if_neg h, Prod.mk.eta, Equiv.apply_symm_apply]
      right_inv := fun z => by
        ext j μ; dsimp only
        by_cases h : μ = 0
        · subst h; rw [if_pos rfl]
          have hs : finProdFinEquiv.symm (finProdFinEquiv (j, (0 : Fin 4))) = (j, 0) :=
            Equiv.symm_apply_apply _ _
          simp only [hs, ↓reduceIte, ← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
        · rw [if_neg h]
          have hs : finProdFinEquiv.symm (finProdFinEquiv (j, μ)) = (j, μ) := Equiv.symm_apply_apply _ _
          simp only [hs, if_neg h] }

private lemma norm_wickDiagCLE (m : ℕ) (u : Fin (m * 4) → ℂ) :
    ‖wickDiagCLE m u‖ = ‖u‖ := by
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun j =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun μ => ?_
    change ‖if μ = 0 then I * u (finProdFinEquiv (j, 0)) else u (finProdFinEquiv (j, μ))‖ ≤ ‖u‖
    split_ifs with h
    · subst h; rw [norm_mul, Complex.norm_I, one_mul]; exact norm_le_pi_norm u (finProdFinEquiv (j, 0))
    · exact norm_le_pi_norm u (finProdFinEquiv (j, μ))
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_
    let p := finProdFinEquiv.symm i
    have h1 := (norm_le_pi_norm (wickDiagCLE m u p.1) p.2).trans (norm_le_pi_norm (wickDiagCLE m u) p.1)
    change ‖if p.2 = 0 then I * u (finProdFinEquiv (p.1, 0)) else u (finProdFinEquiv (p.1, p.2))‖ ≤ _ at h1
    split_ifs at h1 with h
    · have hp : (p.1, (0 : Fin 4)) = p := Prod.ext rfl h.symm
      rw [hp, show finProdFinEquiv p = i from Equiv.apply_symm_apply _ i,
        norm_mul, Complex.norm_I, one_mul] at h1
      exact h1
    · rwa [Prod.mk.eta, show finProdFinEquiv p = i from Equiv.apply_symm_apply _ i] at h1

private lemma wickDiagCLE_ofReal (m : ℕ) (ξ : Fin m → Momentum) :
    wickDiagCLE m (fun i => (ξ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 : ℂ)) =
      euclidWickOfDiff m ξ := by
  ext j μ
  change (if μ = 0 then I * (ξ (finProdFinEquiv.symm (finProdFinEquiv (j, 0))).1
      (finProdFinEquiv.symm (finProdFinEquiv (j, 0))).2 : ℂ)
    else (ξ (finProdFinEquiv.symm (finProdFinEquiv (j, μ))).1
      (finProdFinEquiv.symm (finProdFinEquiv (j, μ))).2 : ℂ)) = euclidWickOfDiff m ξ j μ
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  fin_cases μ <;> simp [euclidWickOfDiff]

/-- Lift equality on an open Euclidean slice `euclidWickOfDiff '' B(ξ₀, r₀)` to a complex ball. -/
lemma holo_eqOn_ball_of_euclidBall {m : ℕ} {Ω : Set (Fin m → (Fin 4 → ℂ))}
    (hΩ : IsOpen Ω) {F G : (Fin m → (Fin 4 → ℂ)) → ℂ}
    (hF : DifferentiableOn ℂ F Ω) (hG : DifferentiableOn ℂ G Ω)
    {ξ₀ : Fin m → Momentum} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hmem : euclidWickOfDiff m ξ₀ ∈ Ω)
    (heq : ∀ ξ ∈ Metric.ball ξ₀ r₀, F (euclidWickOfDiff m ξ) = G (euclidWickOfDiff m ξ)) :
    F =ᶠ[𝓝 (euclidWickOfDiff m ξ₀)] G := by
  obtain ⟨rΩ, hrΩ, hball_Ω⟩ := Metric.isOpen_iff.mp hΩ (euclidWickOfDiff m ξ₀) hmem
  let r : ℝ := min rΩ r₀
  have hr : 0 < r := lt_min hrΩ hr₀
  let u₀ : Fin (m * 4) → ℝ := fun i => ξ₀ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2
  let u₀C : Fin (m * 4) → ℂ := fun i => (u₀ i : ℂ)
  let B : Set (Fin (m * 4) → ℂ) := Metric.ball u₀C r
  have hB_maps : Set.MapsTo (wickDiagCLE m) B Ω := fun u hu => by
    apply hball_Ω
    rw [Metric.mem_ball, dist_eq_norm, ← wickDiagCLE_ofReal, ← map_sub, norm_wickDiagCLE]
    have hu' : ‖u - u₀C‖ < r := by simpa [B, Metric.mem_ball, dist_eq_norm] using hu
    exact hu'.trans_le (min_le_left _ _)
  have hEqB : Set.EqOn (F ∘ wickDiagCLE m) (G ∘ wickDiagCLE m) B :=
    multivar_eqOn_of_realBox Metric.isOpen_ball (convex_ball u₀C r)
      (hF.comp (wickDiagCLE m).differentiable.differentiableOn hB_maps)
      (hG.comp (wickDiagCLE m).differentiable.differentiableOn hB_maps)
      (x₀ := u₀) (δ := r / 2) (half_pos hr)
      (fun u hu => by
        rw [Metric.mem_ball, dist_eq_norm]
        exact (pi_norm_lt_iff hr).mpr fun i => (hu i).trans (half_lt_self hr))
      (fun σ hσ => by
        let ξ : Fin m → Momentum := fun j μ => σ (finProdFinEquiv (j, μ))
        have hξ_ball : ξ ∈ Metric.ball ξ₀ r₀ := by
          rw [Metric.mem_ball, dist_eq_norm]
          refine (pi_norm_lt_iff hr₀).mpr fun j => (pi_norm_lt_iff hr₀).mpr fun μ => ?_
          have h1 : |σ (finProdFinEquiv (j, μ)) - u₀ (finProdFinEquiv (j, μ))| < r / 2 :=
            hσ (finProdFinEquiv (j, μ))
          have hu0 : u₀ (finProdFinEquiv (j, μ)) = ξ₀ j μ := by dsimp only [u₀]; rw [Equiv.symm_apply_apply]
          rw [hu0] at h1
          change ‖ξ j μ - ξ₀ j μ‖ < r₀
          rw [Real.norm_eq_abs]
          exact h1.trans ((half_lt_self hr).trans_le (min_le_right _ _))
        have hrew : (fun i : Fin (m * 4) => (σ i : ℂ)) =
            fun i => (ξ (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2 : ℂ) := by
          ext i; dsimp only [ξ]; rw [Prod.mk.eta, Equiv.apply_symm_apply]
        change F (wickDiagCLE m (fun i => (σ i : ℂ))) = G (wickDiagCLE m (fun i => (σ i : ℂ)))
        rw [hrew, wickDiagCLE_ofReal]
        exact heq ξ hξ_ball)
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds (euclidWickOfDiff m ξ₀) hr) fun z hz => ?_
  have hu : (wickDiagCLE m).symm z ∈ B := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hnorm : ‖(wickDiagCLE m).symm z - u₀C‖ = ‖z - euclidWickOfDiff m ξ₀‖ := by
      rw [← norm_wickDiagCLE m, map_sub, ContinuousLinearEquiv.apply_symm_apply, wickDiagCLE_ofReal]
    rw [hnorm, ← dist_eq_norm]; exact Metric.mem_ball.mp hz
  have h := hEqB hu
  simpa using h

/-- Propagate germ equality of two holomorphic functions along any continuous path inside an open set. -/
lemma holo_eq_along_path {m : ℕ} {Ω : Set (Fin m → (Fin 4 → ℂ))}
    (hΩ : IsOpen Ω) {F G : (Fin m → (Fin 4 → ℂ)) → ℂ}
    (hF : DifferentiableOn ℂ F Ω) (hG : DifferentiableOn ℂ G Ω)
    {γ : ℝ → (Fin m → (Fin 4 → ℂ))}
    (hγ_cont : ContinuousOn γ (Set.Icc (0 : ℝ) 1))
    (hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Ω)
    (h0 : F =ᶠ[𝓝 (γ 0)] G) :
    F (γ 1) = G (γ 1) := by
  let V : Set (Fin m → (Fin 4 → ℂ)) := {z | z ∈ Ω ∧ F =ᶠ[𝓝 z] G}
  let W : Set (Fin m → (Fin 4 → ℂ)) := {z | z ∈ Ω ∧ ¬ F =ᶠ[𝓝 z] G}
  have hV_open : IsOpen V := by
    rw [Metric.isOpen_iff]
    intro z ⟨hzΩ, hzeq⟩
    obtain ⟨r₁, hr₁, hsub1⟩ := Metric.isOpen_iff.mp hΩ z hzΩ
    obtain ⟨r₂, hr₂, hsub2⟩ := Metric.eventually_nhds_iff.mp hzeq
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun w hw =>
      ⟨hsub1 (Metric.mem_ball.mpr ((Metric.mem_ball.mp hw).trans_le (min_le_left _ _))), ?_⟩⟩
    exact Filter.eventually_of_mem
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr ((Metric.mem_ball.mp hw).trans_le (min_le_right _ _))))
      fun y hy => hsub2 (Metric.mem_ball.mp hy)
  have hW_open : IsOpen W := by
    rw [Metric.isOpen_iff]
    intro z ⟨hzΩ, hzne⟩
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hΩ z hzΩ
    refine ⟨r, hr, fun w hw => ⟨hsub hw, fun hweq => hzne ?_⟩⟩
    obtain ⟨δ, hδ, hball_eq⟩ := Metric.eventually_nhds_iff.mp hweq
    let δ' : ℝ := min δ (r - dist w z)
    have hδ'_pos : 0 < δ' := lt_min hδ (sub_pos.mpr (Metric.mem_ball.mp hw))
    let B : Set (Fin (m * 4) → ℂ) := {u | w + flatConfigCLE m u ∈ Metric.ball z r}
    have hB_open : IsOpen B :=
      Metric.isOpen_ball.preimage (continuous_const.add (flatConfigCLE m).continuous)
    have hB_conv : Convex ℝ B := fun u₁ hu₁ u₂ hu₂ a b ha hb hab => by
      change w + flatConfigCLE m (a • u₁ + b • u₂) ∈ Metric.ball z r
      have hsmul (c : ℝ) (u : Fin (m * 4) → ℂ) : flatConfigCLE m (c • u) = c • flatConfigCLE m u := by
        ext j μ; rfl
      have heq : w + flatConfigCLE m (a • u₁ + b • u₂) =
          a • (w + flatConfigCLE m u₁) + b • (w + flatConfigCLE m u₂) := by
        rw [map_add, hsmul, hsmul, smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
      rw [heq]; exact (convex_ball z r) hu₁ hu₂ ha hb hab
    have hmaps : Set.MapsTo (fun u => w + flatConfigCLE m u) B Ω := fun u hu => hsub hu
    have hEqB : Set.EqOn (F ∘ fun u => w + flatConfigCLE m u) (G ∘ fun u => w + flatConfigCLE m u) B :=
      multivar_eqOn_of_realBox hB_open hB_conv
        (hF.comp (differentiable_const w |>.add (flatConfigCLE m).differentiable).differentiableOn hmaps)
        (hG.comp (differentiable_const w |>.add (flatConfigCLE m).differentiable).differentiableOn hmaps)
        (x₀ := 0) (δ := δ' / 2) (half_pos hδ'_pos)
        (fun u hu => by
          change dist (w + flatConfigCLE m u) z < r
          have hnu : ‖flatConfigCLE m u‖ < δ' := by
            rw [norm_flatConfigCLE]; exact (pi_norm_lt_iff hδ'_pos).mpr fun i => by
              have h1 := hu i; simpa using h1.trans (half_lt_self hδ'_pos)
          have htri : dist (w + flatConfigCLE m u) z ≤ dist (w + flatConfigCLE m u) w + dist w z :=
            dist_triangle _ _ _
          have hd1 : dist (w + flatConfigCLE m u) w = ‖flatConfigCLE m u‖ := by simp [dist_eq_norm]
          linarith [hnu.trans_le (min_le_right δ (r - dist w z))])
        (fun σ hσ => by
          change F (w + flatConfigCLE m (fun i => (σ i : ℂ))) = G (w + flatConfigCLE m (fun i => (σ i : ℂ)))
          apply hball_eq
          rw [dist_eq_norm, add_sub_cancel_left, norm_flatConfigCLE]
          exact (pi_norm_lt_iff hδ).mpr fun i => by
            have h1 : |σ i| < δ' / 2 := by simpa using hσ i
            simpa [Complex.norm_real, Real.norm_eq_abs] using
              h1.trans ((half_lt_self hδ'_pos).trans_le (min_le_left _ _)))
    refine Filter.eventually_of_mem (Metric.ball_mem_nhds z hr) fun y hy => ?_
    have hu : (flatConfigCLE m).symm (y - w) ∈ B := by
      change w + flatConfigCLE m ((flatConfigCLE m).symm (y - w)) ∈ Metric.ball z r
      rwa [ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel]
    have h := hEqB hu
    simpa [ContinuousLinearEquiv.apply_symm_apply, add_sub_cancel] using h
  have himg_conn : IsPreconnected (γ '' Set.Icc (0 : ℝ) 1) := isPreconnected_Icc.image _ hγ_cont
  have hsub_union : γ '' Set.Icc (0 : ℝ) 1 ⊆ V ∪ W := by
    rintro _ ⟨t, ht, rfl⟩
    by_cases h : F =ᶠ[𝓝 (γ t)] G
    · exact Or.inl ⟨hγ_mem t ht, h⟩
    · exact Or.inr ⟨hγ_mem t ht, h⟩
  have hdisj : Disjoint V W := Set.disjoint_left.mpr fun _ ⟨_, h1⟩ ⟨_, h2⟩ => h2 h1
  have hnonempty : (γ '' Set.Icc (0 : ℝ) 1 ∩ V).Nonempty :=
    ⟨γ 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, hγ_mem 0 ⟨le_rfl, zero_le_one⟩, h0⟩
  have hsubV : γ '' Set.Icc (0 : ℝ) 1 ⊆ V :=
    himg_conn.subset_left_of_subset_union hV_open hW_open hdisj hsub_union hnonempty
  have h1V : γ 1 ∈ V := hsubV ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  exact h1V.2.self_of_nhds

/-! ### Small Complex `(0, 3)` Boost Membership and Spacelike Swap Symmetry -/

/-- Imaginary-shift vector vanishing in slot `k` and equal to `(ε, 0, 0, 0)` in all other slots. -/
def etaZeroAt {n : ℕ} (k : Fin (n + 1)) (ε : ℝ) : Fin (n + 1) → Momentum :=
  fun j => if j = k then 0 else ![ε, 0, 0, 0]

private lemma mem_extendedTube_of_zAxis_and_im_cone {n : ℕ} (k : Fin (n + 1))
    {z : Fin (n + 1) → (Fin 4 → ℂ)} {L : ℝ} (hL : 0 < L)
    (hk : z k = ofRealVec ![0, 0, 0, L])
    (hother : ∀ j : Fin (n + 1), j ≠ k → imVec (z j) ∈ Spacetime.WightmanTube.ForwardCone) :
    z ∈ Spacetime.WightmanTube.ExtendedTube (n + 1) ∧
    adjSwapDiffC k z ∈ Spacetime.WightmanTube.ExtendedTube (n + 1) := by
  have him_cont (w : Fin 4 → ℂ) :
      Continuous fun θ : ℝ => imVec (sl2cPairActConfig (complexBoost03Pair θ) (fun _ : Fin 1 => w) 0) := by
    refine continuous_pi fun μ => ?_
    have hact (θ : ℝ) : imVec (sl2cPairActConfig (complexBoost03Pair θ) (fun _ : Fin 1 => w) 0) μ =
        (![((Real.cos θ : ℝ) : ℂ) * w 0 + I * ((Real.sin θ : ℝ) : ℂ) * w 3, w 1, w 2,
          I * ((Real.sin θ : ℝ) : ℂ) * w 0 + ((Real.cos θ : ℝ) : ℂ) * w 3] μ).im := by
      rw [complexBoost03Pair_act_apply]; rfl
    simp_rw [hact]
    fin_cases μ <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop
  have h0_eq (w : Fin 4 → ℂ) :
      imVec (sl2cPairActConfig (complexBoost03Pair 0) (fun _ : Fin 1 => w) 0) = imVec w := by
    ext μ; rw [complexBoost03Pair_act_apply]; fin_cases μ <;> simp [imVec]
  have hex_θ : ∃ θ : ℝ, 0 < θ ∧ θ < Real.pi / 2 ∧
      (∀ j : Fin (n + 1), j ≠ k →
        imVec (sl2cPairActConfig (complexBoost03Pair θ) z j) ∈ Spacetime.WightmanTube.ForwardCone) ∧
      (∀ j : Fin (n + 1), j ≠ k →
        imVec (sl2cPairActConfig (complexBoost03Pair (-θ)) (adjSwapDiffC k z) j) ∈ Spacetime.WightmanTube.ForwardCone) := by
    let U : Set ℝ :=
      (⋂ j : Fin (n + 1), if j = k then Set.univ else
        (fun θ => imVec (sl2cPairActConfig (complexBoost03Pair θ) (fun _ : Fin 1 => z j) 0)) ⁻¹'
          Spacetime.WightmanTube.ForwardCone) ∩
      (⋂ j : Fin (n + 1), if j = k then Set.univ else
        (fun θ => imVec (sl2cPairActConfig (complexBoost03Pair (-θ)) (fun _ : Fin 1 => adjSwapDiffC k z j) 0)) ⁻¹'
          Spacetime.WightmanTube.ForwardCone)
    have hU_open : IsOpen U := by
      refine (isOpen_iInter_of_finite fun j => ?_).inter (isOpen_iInter_of_finite fun j => ?_)
      · split_ifs; exact isOpen_univ; exact isOpen_forwardCone.preimage (him_cont (z j))
      · split_ifs; exact isOpen_univ
        exact isOpen_forwardCone.preimage ((him_cont (adjSwapDiffC k z j)).comp continuous_neg)
    have h0U : (0 : ℝ) ∈ U := by
      refine ⟨Set.mem_iInter.mpr fun j => ?_, Set.mem_iInter.mpr fun j => ?_⟩
      · by_cases hjk : j = k
        · rw [if_pos hjk]; trivial
        · rw [if_neg hjk]
          show imVec (sl2cPairActConfig (complexBoost03Pair 0) (fun _ : Fin 1 => z j) 0) ∈
            Spacetime.WightmanTube.ForwardCone
          rw [h0_eq]; exact hother j hjk
      · by_cases hjk : j = k
        · rw [if_pos hjk]; trivial
        · rw [if_neg hjk]
          show imVec (sl2cPairActConfig (complexBoost03Pair (-0)) (fun _ : Fin 1 => adjSwapDiffC k z j) 0) ∈
            Spacetime.WightmanTube.ForwardCone
          rw [neg_zero, h0_eq]
          have him_swap : imVec (adjSwapDiffC k z j) = imVec (z j) := by
            ext μ; unfold adjSwapDiffC; rw [if_neg hjk]
            split_ifs
            · simp [imVec, hk, ofRealVec]
            · rfl
          rw [him_swap]; exact hother j hjk
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU_open 0 h0U
    let θ : ℝ := min (r / 2) (Real.pi / 4)
    have hθ_pos : 0 < θ := lt_min (half_pos hr) (by positivity)
    have hθ_U : θ ∈ U := hsub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hθ_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hr))
    refine ⟨θ, hθ_pos, (min_le_right _ _).trans_lt (by linarith [Real.pi_pos]), fun j hjk => ?_, fun j hjk => ?_⟩
    · have h1 := Set.mem_iInter.mp hθ_U.1 j; rw [if_neg hjk] at h1
      have heq : sl2cPairActConfig (complexBoost03Pair θ) z j =
          sl2cPairActConfig (complexBoost03Pair θ) (fun _ : Fin 1 => z j) 0 := by
        rw [complexBoost03Pair_act_apply, complexBoost03Pair_act_apply]
      rwa [heq]
    · have h2 := Set.mem_iInter.mp hθ_U.2 j; rw [if_neg hjk] at h2
      have heq : sl2cPairActConfig (complexBoost03Pair (-θ)) (adjSwapDiffC k z) j =
          sl2cPairActConfig (complexBoost03Pair (-θ)) (fun _ : Fin 1 => adjSwapDiffC k z j) 0 := by
        rw [complexBoost03Pair_act_apply, complexBoost03Pair_act_apply]
      rwa [heq]
  obtain ⟨θ, hθ_pos, hθ_lt, h1_other, h2_other⟩ := hex_θ
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos (hθ_lt.trans (by linarith [Real.pi_pos]))
  constructor
  · refine ⟨complexBoost03SL2C (θ : ℂ), complexBoost03SL2C (θ : ℂ), fun j => ?_⟩
    have hact : complexLorentzActConfig (sl2cPairToComplexLorentz (complexBoost03SL2C (θ : ℂ),
        complexBoost03SL2C (θ : ℂ))) z j = sl2cPairActConfig (complexBoost03Pair θ) z j := by
      unfold sl2cPairActConfig complexBoost03Pair; rw [sl2cTransInv_complexBoost03]
    rw [hact]
    by_cases hjk : j = k
    · subst hjk
      have him : imVec (sl2cPairActConfig (complexBoost03Pair θ) z j) = ![L * Real.sin θ, 0, 0, 0] := by
        rw [complexBoost03Pair_act_apply, hk]
        ext μ; fin_cases μ
        · simp [imVec, ofRealVec, -Complex.ofReal_sin]; ring
        · simp [imVec, ofRealVec]
        · simp [imVec, ofRealVec]
        · simp [imVec, ofRealVec]
      rw [him]; exact timeVec_mem_forwardCone (mul_pos hL hsin_pos)
    · exact h1_other j hjk
  · refine ⟨complexBoost03SL2C ((-θ : ℝ) : ℂ), complexBoost03SL2C ((-θ : ℝ) : ℂ), fun j => ?_⟩
    have hact : complexLorentzActConfig (sl2cPairToComplexLorentz (complexBoost03SL2C ((-θ : ℝ) : ℂ),
        complexBoost03SL2C ((-θ : ℝ) : ℂ))) (adjSwapDiffC k z) j =
        sl2cPairActConfig (complexBoost03Pair (-θ)) (adjSwapDiffC k z) j := by
      unfold sl2cPairActConfig complexBoost03Pair; rw [sl2cTransInv_complexBoost03]
    rw [hact]
    by_cases hjk : j = k
    · subst hjk
      have hzk : adjSwapDiffC j z j = ofRealVec ![0, 0, 0, -L] := by
        unfold adjSwapDiffC; rw [if_pos rfl, hk]; ext μ; fin_cases μ <;> simp [ofRealVec]
      have him : imVec (sl2cPairActConfig (complexBoost03Pair (-θ)) (adjSwapDiffC j z) j) =
          ![L * Real.sin θ, 0, 0, 0] := by
        rw [complexBoost03Pair_act_apply, hzk]
        ext μ; fin_cases μ
        · simp [imVec, ofRealVec, Real.sin_neg, -Complex.ofReal_sin]; ring
        · simp [imVec, ofRealVec]
        · simp [imVec, ofRealVec]
        · simp [imVec, ofRealVec]
      rw [him]; exact timeVec_mem_forwardCone (mul_pos hL hsin_pos)
    · exact h2_other j hjk

/-- **Extended-Tube Spacelike Swap Symmetry (`osWightmanExt4D_adjSwap_eq`):**
For every `k : Fin (n + 1)`, every `ξ : Fin (n + 1) → Momentum` with `minkowskiQuad (ξ k) < 0`,
and every `ε > 0`, `z := ofRealConfig ξ + I • ofRealConfig (etaZeroAt k ε)` and `adjSwapDiffC k z`
both lie in `ExtendedTube (n + 1)` and satisfy
`osWightmanExt4D E (n + 1) z = osWightmanExt4D E (n + 1) (adjSwapDiffC k z)`. -/
theorem osWightmanExt4D_adjSwap_eq (E : OS1975SchwingerSystem4D) {n : ℕ} (k : Fin (n + 1))
    {ξ : Fin (n + 1) → Momentum} (hξ : minkowskiQuad (ξ k) < 0) {ε : ℝ} (hε : 0 < ε) :
    let z := ofRealConfig ξ + I • ofRealConfig (etaZeroAt k ε)
    z ∈ Spacetime.WightmanTube.ExtendedTube (n + 1) ∧
    adjSwapDiffC k z ∈ Spacetime.WightmanTube.ExtendedTube (n + 1) ∧
    osWightmanExt4D E (n + 1) z = osWightmanExt4D E (n + 1) (adjSwapDiffC k z) := by
  intro z
  have hmn : minkNormSq (ξ k) < 0 := by rwa [minkNormSq_eq]
  obtain ⟨C, hC⟩ := sl2Act_tachyonic_transitive hmn
  let A : SL2C := C⁻¹
  let L : ℝ := Real.sqrt (-minkNormSq (ξ k))
  have hL : 0 < L := Real.sqrt_pos.mpr (neg_pos.mpr hmn)
  have hAξk : sl2Act A (ξ k) = ![0, 0, 0, L] := by
    dsimp only [A, L]
    conv_lhs => rw [← hC]
    rw [← sl2Act_mul, inv_mul_cancel, sl2Act_one]; rfl
  let zA : Fin (n + 1) → (Fin 4 → ℂ) := sl2cPairActConfig (realSL2CEmbed A) z
  have hzA_eq : zA = ofRealConfig (fun j => sl2Act A (ξ j)) +
      I • ofRealConfig (fun j => sl2Act A (etaZeroAt k ε j)) := by
    dsimp only [zA, z]
    rw [sl2cPairActConfig_real]
    ext j μ
    change ((ofRealLorentz (sl2cToLorentz A)).val *ᵥ (ofRealVec (ξ j) + I • ofRealVec (etaZeroAt k ε j))) μ = _
    rw [Matrix.mulVec_add, Matrix.mulVec_smul]
    have hreal (v : Momentum) : (ofRealLorentz (sl2cToLorentz A)).val *ᵥ ofRealVec v = ofRealVec (sl2Act A v) := by
      have := congrFun (complexLorentzActConfig_ofReal_sl2Act A (fun _ : Fin 1 => v)) 0
      simpa [complexLorentzActConfig, ofRealConfig, sl2cPairToComplexLorentz_real] using this
    rw [hreal (ξ j), hreal (etaZeroAt k ε j)]; rfl
  have hzA_k : zA k = ofRealVec ![0, 0, 0, L] := by
    rw [hzA_eq]; ext μ
    have h0 : etaZeroAt k ε k = 0 := if_pos rfl
    have hA0 : sl2Act A 0 = 0 := by simpa using sl2Act_smul A (0 : ℝ) 0
    simp [hAξk, h0, hA0, ofRealConfig, ofRealVec]
  have hzA_other : ∀ j : Fin (n + 1), j ≠ k → imVec (zA j) ∈ Spacetime.WightmanTube.ForwardCone := fun j hjk => by
    have him : imVec (zA j) = sl2Act A ![ε, 0, 0, 0] := by
      rw [hzA_eq]; ext μ
      have hne : etaZeroAt k ε j = ![ε, 0, 0, 0] := if_neg hjk
      simp [imVec, ofRealConfig, ofRealVec, hne]
    rw [him]
    have hft1 : I • ofRealConfig (fun _ : Fin 1 => (![ε, 0, 0, 0] : Momentum)) ∈
        Spacetime.WightmanTube.ForwardTube 1 := fun i => by
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      have him0 : imVec ((I • ofRealConfig (fun _ : Fin 1 => (![ε, 0, 0, 0] : Momentum))) 0) = ![ε, 0, 0, 0] := by
        ext μ; simp [imVec, ofRealConfig, ofRealVec]
      rw [him0]; exact timeVec_mem_forwardCone hε
    have hftA := forwardTube_real_sl2c_invariant_n A hft1 0
    have himA : imVec (sl2cPairActConfig (realSL2CEmbed A) (I • ofRealConfig (fun _ : Fin 1 => (![ε, 0, 0, 0] : Momentum))) 0) =
        sl2Act A ![ε, 0, 0, 0] := by
      rw [sl2cPairActConfig_real]
      have hreal : (ofRealLorentz (sl2cToLorentz A)).val *ᵥ (I • ofRealVec (![ε, 0, 0, 0] : Momentum)) =
          I • ofRealVec (sl2Act A ![ε, 0, 0, 0]) := by
        rw [Matrix.mulVec_smul]
        congr 1
        have := congrFun (complexLorentzActConfig_ofReal_sl2Act A (fun _ : Fin 1 => (![ε, 0, 0, 0] : Momentum))) 0
        simpa [complexLorentzActConfig, ofRealConfig, sl2cPairToComplexLorentz_real] using this
      change imVec ((ofRealLorentz (sl2cToLorentz A)).val *ᵥ (I • ofRealVec (![ε, 0, 0, 0] : Momentum))) = _
      rw [hreal]; ext μ; simp [imVec, ofRealVec]
    rwa [himA] at hftA
  have ⟨hzA_mem1, hzA_mem2⟩ := mem_extendedTube_of_zAxis_and_im_cone k hL hzA_k hzA_other
  have hreal_pull (w : Fin (n + 1) → (Fin 4 → ℂ))
      (hw : sl2cPairActConfig (realSL2CEmbed A) w ∈ Spacetime.WightmanTube.ExtendedTube (n + 1)) :
      w ∈ Spacetime.WightmanTube.ExtendedTube (n + 1) := by
    rw [sl2cPairActConfig_real, ← sl2cPairToComplexLorentz_real] at hw
    have h := extendedTube_sl2cPair_invariant A⁻¹ (sl2cConj A⁻¹) hw
    rw [← complexLorentzActConfig_mul, ← map_mul] at h
    have hmul : (A⁻¹, sl2cConj A⁻¹) * (A, sl2cConj A) = (1 : SL2C × SL2C) := by ext <;> simp
    rw [hmul, map_one, complexLorentzActConfig_one] at h
    exact h
  have hz_mem1 : z ∈ Spacetime.WightmanTube.ExtendedTube (n + 1) := hreal_pull z hzA_mem1
  have hz_mem2 : adjSwapDiffC k z ∈ Spacetime.WightmanTube.ExtendedTube (n + 1) :=
    hreal_pull (adjSwapDiffC k z) (by rwa [← adjSwapDiffC_comm_sl2cPairActConfig])
  refine ⟨hz_mem1, hz_mem2, ?_⟩
  let Ω : Set (Fin (n + 1) → (Fin 4 → ℂ)) :=
    Spacetime.WightmanTube.ExtendedTube (n + 1) ∩
      (adjSwapDiffC k) ⁻¹' Spacetime.WightmanTube.ExtendedTube (n + 1)
  have hΩ_open : IsOpen Ω :=
    (isOpen_extendedTube (n + 1)).inter ((isOpen_extendedTube (n + 1)).preimage (adjSwapDiffC_differentiable k).continuous)
  have hF_diff : DifferentiableOn ℂ (osWightmanExt4D E (n + 1)) Ω :=
    (osWightmanExt4D_differentiableOn E (n + 1)).mono Set.inter_subset_left
  have hG_diff : DifferentiableOn ℂ (fun w => osWightmanExt4D E (n + 1) (adjSwapDiffC k w)) Ω :=
    (osWightmanExt4D_differentiableOn E (n + 1)).comp (adjSwapDiffC_differentiable k).differentiableOn
      Set.inter_subset_right
  obtain ⟨r₀, hr₀_pos, hball⟩ := osWightmanExt4D_eq_on_euclidBall E k
  let z₀ : Fin (n + 1) → (Fin 4 → ℂ) := euclidWickOfDiff (n + 1) (localityBaseDiff k)
  have hz₀_Ω : z₀ ∈ Ω :=
    ⟨(hball (localityBaseDiff k) (Metric.mem_ball_self hr₀_pos)).1,
     (hball (localityBaseDiff k) (Metric.mem_ball_self hr₀_pos)).2.1⟩
  have hg0 : osWightmanExt4D E (n + 1) =ᶠ[𝓝 z₀] (fun w => osWightmanExt4D E (n + 1) (adjSwapDiffC k w)) :=
    holo_eqOn_ball_of_euclidBall hΩ_open hF_diff hG_diff hr₀_pos hz₀_Ω fun η hη => (hball η hη).2.2
  let γ : ℝ → (Fin (n + 1) → (Fin 4 → ℂ)) := fun t => (1 - t) • z₀ + t • zA
  have hγ_cont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) :=
    (((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)).continuousOn
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Ω := fun t ⟨ht0, ht1⟩ => by
    have hLt : 0 < (1 - t) * 1 + t * L := by
      by_cases ht : t = 0
      · subst ht; simp
      · have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht); nlinarith
    have hγk : γ t k = ofRealVec ![0, 0, 0, (1 - t) * 1 + t * L] := by
      have hz₀k : z₀ k = ofRealVec ![0, 0, 0, 1] := by
        ext μ; fin_cases μ <;> simp [z₀, euclidWickOfDiff, localityBaseDiff, ofRealVec]
      change (1 - t) • z₀ k + t • zA k = _
      rw [hz₀k, hzA_k]
      ext μ; fin_cases μ <;> simp [ofRealVec, Complex.real_smul]
    have hγother : ∀ j : Fin (n + 1), j ≠ k → imVec (γ t j) ∈ Spacetime.WightmanTube.ForwardCone := fun j hjk => by
      have hz₀j : imVec (z₀ j) = ![10, 0, 0, 0] := by
        ext μ; fin_cases μ <;> simp [z₀, euclidWickOfDiff, localityBaseDiff, hjk, imVec]
      have him : imVec (γ t j) = (1 - t) • imVec (z₀ j) + t • imVec (zA j) := by
        ext μ; simp [γ, imVec, Complex.real_smul]
      rw [him]
      exact convex_forwardCone (by rw [hz₀j]; exact timeVec_mem_forwardCone (by norm_num))
        (hzA_other j hjk) (by linarith) ht0 (by ring)
    exact mem_extendedTube_of_zAxis_and_im_cone k hLt hγk hγother
  have hγ0 : γ 0 = z₀ := by simp [γ]
  have hγ1 : γ 1 = zA := by simp [γ]
  have hzA_eq_ext : osWightmanExt4D E (n + 1) zA = osWightmanExt4D E (n + 1) (adjSwapDiffC k zA) := by
    have h := holo_eq_along_path hΩ_open hF_diff hG_diff hγ_cont hγ_mem (by rwa [hγ0])
    rwa [hγ1] at h
  rw [← osWightmanExt4D_sl2cPair_inv E (n + 1) (realSL2CEmbed A) hz_mem1,
    ← osWightmanExt4D_sl2cPair_inv E (n + 1) (realSL2CEmbed A) hz_mem2,
    ← adjSwapDiffC_comm_sl2cPairActConfig]
  exact hzA_eq_ext

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
