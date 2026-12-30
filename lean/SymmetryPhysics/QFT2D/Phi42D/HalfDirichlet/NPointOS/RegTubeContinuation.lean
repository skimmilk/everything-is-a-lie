/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.PolydiscGeometry
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.RegStateTaylor

/-!
# Global Analytic Continuation of Regularized OS States and Uniform-Order Laplace Data

Proves connectedness continuation on `RealSlice d R` and overlap agreement across all `R > 0`
for `regStateTaylorAt`, and constructs:

1. `regStateTube hm hlam d ε hε`: globally holomorphic `DirHDOSHilbertC`-valued continuation of
   `regStateVec` on `RightPolytube (LCIdx d)` matching `regStateVec` at every `(τ, y) ∈ (0, ∞)^d × ℝ^d`,
   with joint polynomial boundary growth whose exponents are independent of `ε ∈ (0, 1]`.
2. `regTube hm hlam k ε hε`: globally holomorphic regularized `(k + 1)`-point tube on
   `ForwardTube2D k`, matching `phi4R2HDSchwinger (k + 1)` on shifted `gevreyScaledBump` tuples
   for ALL `(τ, y) ∈ (0, ∞)^k × ℝ^k`.
3. `regTubeLaplaceData hm hlam k hε hε1 : DirHDTemperedNPointData k` and its continuous
   orthant-supported inverse Laplace density `regTubeInvLaplace`, with uniform derivative order
   and polynomial weight independent of `ε ∈ (0, 1]`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology Classical
open MeasureTheory Filter Complex

noncomputable section

section GlobalRegStateTube

variable {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)

/-- Connectedness continuation on `RealSlice d R`: `regStateTaylorAt` centered at `(R, 0)` agrees
with `regStateVec` at EVERY point of `RealSlice d R`. -/
theorem regStateTaylorAt_const_eq_on_realSlice (d : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {R : ℝ} (hR : 0 < R) :
    ∀ p ∈ RealSlice d R,
      ∃ hτ : ∀ j, 0 < p.1 j,
        regStateTaylorAt hm hlam d ε hε (fun _ => R) (fun _ => hR) 0
            (tubeToLC (fun j => ((p.1 j : ℂ), (p.2 j : ℂ)))) =
          regStateVec hm hlam d ε hε 0 0 p.1 hτ p.2 := by
  let G_R := regStateTaylorAt hm hlam d ε hε (fun _ => R) (fun _ => hR) 0
  obtain ⟨_, _, _, _, htd⟩ := regStateTaylorAt_differentiableOn_and_bound hm hlam d
  have hGR_diff : DifferentiableOn ℂ G_R (Polydisc d R) := by
    have h1 := (htd hε hε1 (fun _ => R) (fun _ => hR) 0).1
    convert h1 using 1
    ext w; simp [Polydisc, tubeToLC_const_zero]
  let A : Set ((Fin d → ℝ) × (Fin d → ℝ)) :=
    {p | p ∈ RealSlice d R ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ q : (Fin d → ℝ) × (Fin d → ℝ), (∀ j, |q.1 j - p.1 j| < δ ∧ |q.2 j - p.2 j| < δ) →
        q ∈ RealSlice d R ∧ ∃ hτ : ∀ j, 0 < q.1 j,
          G_R (tubeToLC (fun j => ((q.1 j : ℂ), (q.2 j : ℂ)))) = regStateVec hm hlam d ε hε 0 0 q.1 hτ q.2}
  have hA_nonempty : (RealSlice d R ∩ A).Nonempty := by
    let p₀ : (Fin d → ℝ) × (Fin d → ℝ) := (fun _ => R, fun _ => 0)
    have hp₀_mem : p₀ ∈ RealSlice d R := fun j => by
      change (R - R) ^ 2 + (0 : ℝ) ^ 2 < R ^ 2; simp [sq_pos_of_pos hR]
    obtain ⟨δ₁, hδ₁, hbox₁⟩ := regStateTaylorAt_eq_realBox hm hlam d hε hε1 (fun _ => R) (fun _ => hR) 0
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.mp (realSlice_isOpen d R) p₀ hp₀_mem
    refine ⟨p₀, hp₀_mem, hp₀_mem, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun q hq => ⟨?_, ?_⟩⟩
    · apply hball₂
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      constructor <;> rw [dist_pi_lt_iff hδ₂] <;> intro j
      · exact (hq j).1.trans_le (min_le_right _ _)
      · exact (hq j).2.trans_le (min_le_right _ _)
    · exact hbox₁ q.1 q.2 fun j => ⟨(hq j).1.trans_le (min_le_left _ _), (hq j).2.trans_le (min_le_left _ _)⟩
  have hA_open : IsOpen A := by
    rw [Metric.isOpen_iff]
    intro p hp
    rcases hp with ⟨_, δ, hδ, hbox⟩
    refine ⟨δ / 2, half_pos hδ, fun q hq => ?_⟩
    have hq_dist (j : Fin d) : |q.1 j - p.1 j| < δ / 2 ∧ |q.2 j - p.2 j| < δ / 2 := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hq
      exact ⟨by simpa [Real.dist_eq] using (dist_pi_lt_iff (half_pos hδ)).mp hq.1 j,
             by simpa [Real.dist_eq] using (dist_pi_lt_iff (half_pos hδ)).mp hq.2 j⟩
    have hq_mem : q ∈ RealSlice d R := (hbox q fun j =>
      ⟨(hq_dist j).1.trans (half_lt_self hδ), (hq_dist j).2.trans (half_lt_self hδ)⟩).1
    refine ⟨hq_mem, δ / 2, half_pos hδ, fun q' hq' => hbox q' fun j => ⟨?_, ?_⟩⟩
    · calc |q'.1 j - p.1 j| = |(q'.1 j - q.1 j) + (q.1 j - p.1 j)| := by ring_nf
        _ ≤ |q'.1 j - q.1 j| + |q.1 j - p.1 j| := abs_add_le _ _
        _ < δ / 2 + δ / 2 := add_lt_add (hq' j).1 (hq_dist j).1
        _ = δ := add_halves δ
    · calc |q'.2 j - p.2 j| = |(q'.2 j - q.2 j) + (q.2 j - p.2 j)| := by ring_nf
        _ ≤ |q'.2 j - q.2 j| + |q.2 j - p.2 j| := abs_add_le _ _
        _ < δ / 2 + δ / 2 := add_lt_add (hq' j).2 (hq_dist j).2
        _ = δ := add_halves δ
  have hA_closed_in : RealSlice d R ∩ closure A ⊆ A := by
    rintro p₁ ⟨hp₁_S, hp₁_cl⟩
    have hτ₁ : ∀ j, 0 < p₁.1 j := realSlice_pos_fst hR hp₁_S
    let G₁ := regStateTaylorAt hm hlam d ε hε p₁.1 hτ₁ p₁.2
    let w₁ := tubeToLC (fun j => ((p₁.1 j : ℂ), (p₁.2 j : ℂ)))
    let U₁ : Set (LCIdx d → ℂ) := {w | ∀ ι : LCIdx d, ‖w ι - w₁ ι‖ < p₁.1 ι.1 / 2}
    have hG₁_diff : DifferentiableOn ℂ G₁ U₁ := (htd hε hε1 p₁.1 hτ₁ p₁.2).1
    have hU₁_open : IsOpen U₁ := by
      have heq : U₁ = ⋂ ι : LCIdx d, {w : LCIdx d → ℂ | ‖w ι - w₁ ι‖ < p₁.1 ι.1 / 2} := by ext w; simp [U₁]
      rw [heq]; exact isOpen_iInter_of_finite fun ι =>
        isOpen_lt (((continuous_apply ι).sub continuous_const).norm) continuous_const
    have hU₁_conv : Convex ℝ U₁ := by
      have heq : U₁ = ⋂ ι : LCIdx d, {w : LCIdx d → ℂ | ‖w ι - w₁ ι‖ < p₁.1 ι.1 / 2} := by ext w; simp [U₁]
      rw [heq]
      refine convex_iInter fun ι x hx y hy a b ha hb hab => ?_
      change ‖(a • x + b • y) ι - w₁ ι‖ < p₁.1 ι.1 / 2
      have hsplit : (a • x + b • y) ι - w₁ ι = a • (x ι - w₁ ι) + b • (y ι - w₁ ι) := by
        simp only [Pi.add_apply, Pi.smul_apply, Complex.real_smul]
        have habC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
        linear_combination (w₁ ι) * habC
      rw [hsplit]
      calc ‖a • (x ι - w₁ ι) + b • (y ι - w₁ ι)‖
          ≤ a * ‖x ι - w₁ ι‖ + b * ‖y ι - w₁ ι‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ < p₁.1 ι.1 / 2 := by
            rcases eq_or_lt_of_le ha with rfl | ha'
            · have hb1 : b = 1 := by linarith
              subst hb1; simpa using hy
            · rcases eq_or_lt_of_le hb with rfl | hb'
              · have ha1 : a = 1 := by linarith
                subst ha1; simpa using hx
              · calc a * ‖x ι - w₁ ι‖ + b * ‖y ι - w₁ ι‖
                    < a * (p₁.1 ι.1 / 2) + b * (p₁.1 ι.1 / 2) :=
                      add_lt_add (mul_lt_mul_of_pos_left hx ha') (mul_lt_mul_of_pos_left hy hb')
                  _ = p₁.1 ι.1 / 2 := by rw [← add_mul, hab, one_mul]
    let U : Set (LCIdx d → ℂ) := Polydisc d R ∩ U₁
    have hU_open : IsOpen U := (polydisc_isOpen d R).inter hU₁_open
    have hU_conv : Convex ℝ U := (polydisc_convex d R).inter hU₁_conv
    obtain ⟨δ₁, hδ₁, hbox₁⟩ := regStateTaylorAt_eq_realBox hm hlam d hε hε1 p₁.1 hτ₁ p₁.2
    have hcont_lc : Continuous (fun q : (Fin d → ℝ) × (Fin d → ℝ) =>
        tubeToLC (fun j => ((q.1 j : ℂ), (q.2 j : ℂ)))) :=
      continuous_pi fun ⟨j, b⟩ => by
        cases b <;> simp only [tubeToLC, Bool.false_eq_true, ↓reduceIte] <;> fun_prop
    have hw₁_U : w₁ ∈ U := ⟨(tubeToLC_mem_polydisc_iff hR p₁.1 p₁.2).mpr hp₁_S,
      fun ι => by simp [half_pos (hτ₁ ι.1)]⟩
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.isOpen_iff.mp
      ((realSlice_isOpen d R).inter (hU_open.preimage hcont_lc)) p₁ ⟨hp₁_S, hw₁_U⟩
    let δ₀ : ℝ := min δ₁ δ₂
    have hδ₀ : 0 < δ₀ := lt_min hδ₁ hδ₂
    obtain ⟨p₂, hp₂_ball, hp₂_A⟩ := mem_closure_iff_nhds.mp hp₁_cl (Metric.ball p₁ δ₀) (Metric.ball_mem_nhds p₁ hδ₀)
    rcases hp₂_A with ⟨_, δ₂A, hδ₂A, hbox₂⟩
    obtain ⟨δ₃, hδ₃, hsub_ball⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball p₂ hp₂_ball
    let δ' : ℝ := min δ₂A δ₃
    have hδ' : 0 < δ' := lt_min hδ₂A hδ₃
    have hp₂_in_U : tubeToLC (fun j => ((p₂.1 j : ℂ), (p₂.2 j : ℂ))) ∈ U :=
      (hball₂ (Metric.ball_subset_ball (min_le_right _ _) hp₂_ball)).2
    have hU_eq : Set.EqOn G_R G₁ U :=
      lc_eqOn_of_realBox hU_open hU_conv
        (hGR_diff.mono Set.inter_subset_left) (hG₁_diff.mono Set.inter_subset_right)
        hδ' hp₂_in_U fun τ y hxy => by
          have h1 := (hbox₂ (τ, y) fun j => ⟨(hxy j).1.trans_le (min_le_left _ _),
            (hxy j).2.trans_le (min_le_left _ _)⟩).2
          have hmem_b1 : (τ, y) ∈ Metric.ball p₁ δ₀ := by
            apply hsub_ball
            rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
            constructor <;> rw [dist_pi_lt_iff hδ₃] <;> intro j
            · exact (hxy j).1.trans_le (min_le_right _ _)
            · exact (hxy j).2.trans_le (min_le_right _ _)
          have hmem_b1' : ∀ j : Fin d, |τ j - p₁.1 j| < δ₁ ∧ |y j - p₁.2 j| < δ₁ := fun j => by
            rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hmem_b1
            have ha1 : |τ j - p₁.1 j| < δ₀ := by
              simpa [Real.dist_eq] using (dist_pi_lt_iff hδ₀).mp hmem_b1.1 j
            have hb1 : |y j - p₁.2 j| < δ₀ := by
              simpa [Real.dist_eq] using (dist_pi_lt_iff hδ₀).mp hmem_b1.2 j
            exact ⟨ha1.trans_le (min_le_left _ _), hb1.trans_le (min_le_left _ _)⟩
          have h2 := hbox₁ τ y hmem_b1'
          rcases h1 with ⟨_, ha⟩; rcases h2 with ⟨_, hb⟩
          exact ha.trans hb.symm
    refine ⟨hp₁_S, δ₀, hδ₀, fun q hq => ?_⟩
    have hq_b2 : q ∈ Metric.ball p₁ δ₂ := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      constructor <;> rw [dist_pi_lt_iff hδ₂] <;> intro j
      · exact (hq j).1.trans_le (min_le_right _ _)
      · exact (hq j).2.trans_le (min_le_right _ _)
    refine ⟨(hball₂ hq_b2).1, ?_⟩
    obtain ⟨hτq, hq1⟩ := hbox₁ q.1 q.2 fun j =>
      ⟨(hq j).1.trans_le (min_le_left _ _), (hq j).2.trans_le (min_le_left _ _)⟩
    exact ⟨hτq, (hU_eq (hball₂ hq_b2).2).trans hq1⟩
  have hconn : IsPreconnected (RealSlice d R) := (realSlice_convex d R).isPreconnected
  have hsub_all : RealSlice d R ⊆ A := by
    by_contra hnot
    rw [Set.not_subset] at hnot
    rcases hnot with ⟨p_out, hp_out_S, hp_out_nA⟩
    have hopen_compl : IsOpen (closure A)ᶜ := isClosed_closure.isOpen_compl
    have hcover : RealSlice d R ⊆ A ∪ (closure A)ᶜ := fun p hp => by
      by_cases h : p ∈ closure A
      · exact Or.inl (hA_closed_in ⟨hp, h⟩)
      · exact Or.inr h
    have hnonempty_compl : (RealSlice d R ∩ (closure A)ᶜ).Nonempty :=
      ⟨p_out, hp_out_S, fun hcl => hp_out_nA (hA_closed_in ⟨hp_out_S, hcl⟩)⟩
    obtain ⟨p_int, _, hpA, hpC⟩ := hconn A (closure A)ᶜ hA_open hopen_compl hcover hA_nonempty hnonempty_compl
    exact hpC (subset_closure hpA)
  intro p hp
  rcases hsub_all hp with ⟨_, δ, hδ, hbox⟩
  exact (hbox p fun j => by simp [hδ]).2

/-- Overlap agreement of `regStateTaylorAt` across nested polydiscs `Polydisc d Rₐ ⊆ Polydisc d R_b`. -/
theorem regStateTaylorAt_const_agree (d : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {Rₐ R_b : ℝ} (hRa : 0 < Rₐ) (hle : Rₐ ≤ R_b) :
    Set.EqOn
      (regStateTaylorAt hm hlam d ε hε (fun _ => Rₐ) (fun _ => hRa) 0)
      (regStateTaylorAt hm hlam d ε hε (fun _ => R_b) (fun _ => lt_of_lt_of_le hRa hle) 0)
      (Polydisc d Rₐ) := by
  have hRb : 0 < R_b := lt_of_lt_of_le hRa hle
  obtain ⟨_, _, _, _, htd⟩ := regStateTaylorAt_differentiableOn_and_bound hm hlam d
  have hdiffA : DifferentiableOn ℂ
      (regStateTaylorAt hm hlam d ε hε (fun _ => Rₐ) (fun _ => hRa) 0) (Polydisc d Rₐ) := by
    convert (htd hε hε1 (fun _ => Rₐ) (fun _ => hRa) 0).1 using 1
    ext w; simp [Polydisc, tubeToLC_const_zero]
  have hdiffB : DifferentiableOn ℂ
      (regStateTaylorAt hm hlam d ε hε (fun _ => R_b) (fun _ => hRb) 0) (Polydisc d Rₐ) := by
    refine DifferentiableOn.mono ?_ (polydisc_mono hRa hle)
    convert (htd hε hε1 (fun _ => R_b) (fun _ => hRb) 0).1 using 1
    ext w; simp [Polydisc, tubeToLC_const_zero]
  have hmem0 : tubeToLC (fun _ : Fin d => ((Rₐ : ℂ), (0 : ℂ))) ∈ Polydisc d Rₐ := by
    rw [tubeToLC_const_zero]; intro ι; simp [half_pos hRa]
  refine lc_eqOn_of_realBox (polydisc_isOpen d Rₐ) (polydisc_convex d Rₐ) hdiffA hdiffB
    (half_pos hRa) hmem0 fun τ y hxy => ?_
  have hmemA : (τ, y) ∈ RealSlice d Rₐ := fun j => by
    have h1 := (hxy j).1; have h2 := (hxy j).2
    have hsq1 : (τ j - Rₐ) ^ 2 < (Rₐ / 2) ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos (half_pos hRa)])
    have hsq2 : (y j) ^ 2 < (Rₐ / 2) ^ 2 := by
      have : |y j| < Rₐ / 2 := by simpa using h2
      exact sq_lt_sq.mpr (by rwa [abs_of_pos (half_pos hRa)])
    nlinarith
  have hmemB : (τ, y) ∈ RealSlice d R_b :=
    (tubeToLC_mem_polydisc_iff hRb τ y).mp
      (polydisc_mono hRa hle ((tubeToLC_mem_polydisc_iff hRa τ y).mpr hmemA))
  obtain ⟨_, ha⟩ := regStateTaylorAt_const_eq_on_realSlice hm hlam d hε hε1 hRa (τ, y) hmemA
  obtain ⟨_, hb⟩ := regStateTaylorAt_const_eq_on_realSlice hm hlam d hε hε1 hRb (τ, y) hmemB
  exact ha.trans hb.symm

/-- Globally analytically continued regularized OS state on `RightPolytube (LCIdx d)`. -/
def regStateTube (d : ℕ) (ε : ℝ) (hε : 0 < ε) (w : LCIdx d → ℂ) :
    DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam) :=
  if hw : w ∈ RightPolytube (LCIdx d) then
    regStateTaylorAt hm hlam d ε hε (fun _ => polydiscRadius w)
      (fun _ => lt_of_lt_of_le zero_lt_two (polydiscRadius_ge_two hw)) 0 w
  else 0

lemma regStateTube_eq_taylorAt_const (d : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {R : ℝ} (hR : 0 < R) {w : LCIdx d → ℂ} (hw : w ∈ Polydisc d R) :
    regStateTube hm hlam d ε hε w =
      regStateTaylorAt hm hlam d ε hε (fun _ => R) (fun _ => hR) 0 w := by
  have hw_tube : w ∈ RightPolytube (LCIdx d) := polydisc_subset_rightPolytube hR hw
  rw [regStateTube, dif_pos hw_tube]
  let R_max : ℝ := max R (polydiscRadius w)
  have hRw_pos : 0 < polydiscRadius w := lt_of_lt_of_le zero_lt_two (polydiscRadius_ge_two hw_tube)
  have h1 := regStateTaylorAt_const_agree hm hlam d hε hε1 hRw_pos (le_max_right R (polydiscRadius w)) (mem_polydisc_polydiscRadius hw_tube)
  have h2 := regStateTaylorAt_const_agree hm hlam d hε hε1 hR (le_max_left R (polydiscRadius w)) hw
  exact h1.trans h2.symm

/-- **Global Joint `ℂ`-Fréchet Holomorphy of `regStateTube` on `RightPolytube (LCIdx d)`.** -/
theorem regStateTube_differentiableOn (d : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    DifferentiableOn ℂ (regStateTube hm hlam d ε hε) (RightPolytube (LCIdx d)) := by
  obtain ⟨_, _, _, _, htd⟩ := regStateTaylorAt_differentiableOn_and_bound hm hlam d
  intro w hw
  set R := polydiscRadius w
  have hR : 0 < R := lt_of_lt_of_le zero_lt_two (polydiscRadius_ge_two hw)
  have hmem : w ∈ Polydisc d R := mem_polydisc_polydiscRadius hw
  have hdiff : DifferentiableOn ℂ (regStateTaylorAt hm hlam d ε hε (fun _ => R) (fun _ => hR) 0) (Polydisc d R) := by
    convert (htd hε hε1 (fun _ => R) (fun _ => hR) 0).1 using 1
    ext z; simp [Polydisc, tubeToLC_const_zero]
  have hdat : DifferentiableAt ℂ (regStateTaylorAt hm hlam d ε hε (fun _ => R) (fun _ => hR) 0) w :=
    hdiff.differentiableAt ((polydisc_isOpen d R).mem_nhds hmem)
  have hev : regStateTube hm hlam d ε hε =ᶠ[𝓝 w]
      regStateTaylorAt hm hlam d ε hε (fun _ => R) (fun _ => hR) 0 := by
    filter_upwards [(polydisc_isOpen d R).mem_nhds hmem] with z hz
    exact regStateTube_eq_taylorAt_const hm hlam d hε hε1 hR hz
  exact (hdat.congr_of_eventuallyEq hev).differentiableWithinAt

/-- **Exact Global Euclidean Match of `regStateTube`:** agrees with `regStateVec` at EVERY
`(τ, y) ∈ (0, ∞)^d × ℝ^d`. -/
theorem regStateTube_euclid (d : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (τ : Fin d → ℝ) (hτ : ∀ j, 0 < τ j) (y : Fin d → ℝ) :
    regStateTube hm hlam d ε hε (tubeToLC (fun j => ((τ j : ℂ), (y j : ℂ)))) =
      regStateVec hm hlam d ε hε 0 0 τ hτ y := by
  let w := tubeToLC (fun j => ((τ j : ℂ), (y j : ℂ)))
  have hw : w ∈ RightPolytube (LCIdx d) := by
    intro ⟨j, b⟩; cases b <;> simp [w, tubeToLC, hτ j]
  set R := polydiscRadius w
  have hR : 0 < R := lt_of_lt_of_le zero_lt_two (polydiscRadius_ge_two hw)
  have hmem : (τ, y) ∈ RealSlice d R := (tubeToLC_mem_polydisc_iff hR τ y).mp (mem_polydisc_polydiscRadius hw)
  rw [regStateTube_eq_taylorAt_const hm hlam d hε hε1 hR (mem_polydisc_polydiscRadius hw)]
  obtain ⟨_, heq⟩ := regStateTaylorAt_const_eq_on_realSlice hm hlam d hε hε1 hR (τ, y) hmem
  exact heq

/-- **Uniform-Exponent Joint Polynomial Boundary Bound of `regStateTube`:**
for every `d : ℕ`, there exist `C_d ≥ 1` and `N_d, P_d, Q_d : ℕ` (INDEPENDENT of `ε`) such that
for ALL `ε ∈ (0, 1]` and `ζ ∈ ForwardTube2D d`,
`‖regStateTube d ε (tubeToLC ζ)‖ ≤ (C_d * ε⁻¹ ^ N_d) * ∏ j, (1 + ‖ζ j‖) ^ P_d * (1 + margin(ζ j)⁻¹) ^ Q_d`. -/
theorem regStateTube_poly_bound (d : ℕ) :
    ∃ (C_d : ℝ) (N_d P_d Q_d : ℕ), 1 ≤ C_d ∧
      ∀ {ε : ℝ} (hε : 0 < ε) (_hε1 : ε ≤ 1) {ζ : Fin d → ℂ × ℂ}, ζ ∈ ForwardTube2D d →
        ‖regStateTube hm hlam d ε hε (tubeToLC ζ)‖ ≤
          (C_d * ε⁻¹ ^ N_d) *
            ∏ j : Fin d, (1 + ‖ζ j‖) ^ P_d * (1 + ((ζ j).1.re - |(ζ j).2.im|)⁻¹) ^ Q_d := by
  obtain ⟨C₀, N_d, D_d, hC₀, htd⟩ := regStateTaylorAt_differentiableOn_and_bound hm hlam d
  let K : ℕ := d * d + 2 * d * (D_d + 1)
  let P_d : ℕ := 4 * K
  let Q_d : ℕ := 2 * K + 2 * (D_d + 1)
  let A_const : ℝ := (2 : ℝ) ^ (d * d) * (2 * (2 * (d : ℝ) + 1)) ^ K *
    ((2 : ℝ) ^ (D_d * (D_d + 1) / 2)) ^ (2 * d) * ((2 : ℝ) ^ Q_d) ^ d
  refine ⟨C₀ * max 1 A_const, N_d, P_d, Q_d, one_le_mul_of_one_le_of_one_le hC₀ (le_max_left _ _), ?_⟩
  intro ε hε hε1 ζ hζ
  let w := tubeToLC ζ
  have hw : w ∈ RightPolytube (LCIdx d) := tubeToLC_mem_rightPolytube hζ
  set R := polydiscRadius w
  have hR2 : 2 ≤ R := polydiscRadius_ge_two hw
  have hR : 0 < R := lt_of_lt_of_le zero_lt_two hR2
  rw [regStateTube, dif_pos hw]
  have hw_in : ∀ ι : LCIdx d, ‖w ι - tubeToLC (fun _ : Fin d => ((R : ℂ), (0 : ℂ))) ι‖ < R / 2 := fun ι => by
    rw [tubeToLC_const_zero]; exact mem_polydisc_polydiscRadius hw ι
  have hbd0 := ((htd hε hε1 (fun _ => R) (fun _ => hR) 0).2 w hw_in).2
  have h1R : (∏ _j : Fin d, (1 + R) ^ d) ≤ (2 : ℝ) ^ (d * d) * R ^ (d * d) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  have hprod_inv : ∏ ι : LCIdx d, ((2 : ℝ) ^ (D_d * (D_d + 1) / 2) *
        (1 - ‖w ι - tubeToLC (fun _ : Fin d => ((R : ℂ), (0 : ℂ))) ι‖ / (R / 2))⁻¹ ^ (D_d + 1)) ≤
      ((2 : ℝ) ^ (D_d * (D_d + 1) / 2)) ^ (2 * d) * R ^ (2 * d * (D_d + 1)) *
        ∏ ι : LCIdx d, (1 + (w ι).re⁻¹) ^ (D_d + 1) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, mul_comm d 2, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hstep : ∏ ι : LCIdx d,
        (1 - ‖w ι - ((R / 2 : ℝ) : ℂ)‖ / (R / 2))⁻¹ ^ (D_d + 1) ≤
        ∏ ι : LCIdx d, (R * (1 + (w ι).re⁻¹)) ^ (D_d + 1) := by
      refine Finset.prod_le_prod (fun ι _ => by
        have hlt : ‖w ι - ((R / 2 : ℝ) : ℂ)‖ / (R / 2) < 1 :=
          (div_lt_one (half_pos hR)).mpr (mem_polydisc_polydiscRadius hw ι)
        exact pow_nonneg (inv_nonneg.mpr (by linarith)) _) fun ι _ => ?_
      refine pow_le_pow_left₀ (by
        have hlt : ‖w ι - ((R / 2 : ℝ) : ℂ)‖ / (R / 2) < 1 :=
          (div_lt_one (half_pos hR)).mpr (mem_polydisc_polydiscRadius hw ι)
        exact inv_nonneg.mpr (by linarith)) ?_ _
      refine (one_sub_ratio_inv_le_polydiscRadius hw ι).trans ?_
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left (by linarith) hR.le
    simpa only [tubeToLC_const_zero, mul_pow, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      ← pow_mul, mul_comm d 2, mul_comm (D_d + 1) (2 * d)] using hstep
  have hRK : R ^ K ≤ (2 * (2 * (d : ℝ) + 1)) ^ K *
      ∏ ι : LCIdx d, ((1 + ‖w ι‖) ^ (2 * K) * (1 + (w ι).re⁻¹) ^ K) := by
    have h1 := pow_le_pow_left₀ hR.le (polydiscRadius_le_prod hw) K
    rw [mul_pow, ← Finset.prod_pow] at h1
    refine h1.trans_eq ?_
    congr 1; refine Finset.prod_congr rfl fun ι _ => by rw [mul_pow, ← pow_mul]
  have hlc_to_tube : (∏ ι : LCIdx d, ((1 + ‖w ι‖) ^ (2 * K) * (1 + (w ι).re⁻¹) ^ (K + (D_d + 1)))) ≤
      ((2 : ℝ) ^ Q_d) ^ d * ∏ j : Fin d, (1 + ‖ζ j‖) ^ P_d * (1 + ((ζ j).1.re - |(ζ j).2.im|)⁻¹) ^ Q_d := by
    rw [Fintype.prod_prod_type, show ((2 : ℝ) ^ Q_d) ^ d = ∏ _j : Fin d, (2 : ℝ) ^ Q_d by simp,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun j _ => Finset.prod_nonneg fun b _ => by
      have := hw (j, b); positivity) fun j _ => ?_
    have hnorm (b : Bool) : ‖w (j, b)‖ ≤ ‖ζ j‖ := by
      have h1 : ‖(ζ j).1‖ ≤ ‖ζ j‖ := norm_fst_le (ζ j)
      have h2 : ‖(ζ j).2‖ ≤ ‖ζ j‖ := norm_snd_le (ζ j)
      cases b
      · simp only [w, tubeToLC, Bool.false_eq_true, ↓reduceIte, norm_div, Complex.norm_ofNat]
        calc ‖(ζ j).1 - I * (ζ j).2‖ / 2 ≤ (‖(ζ j).1‖ + ‖I * (ζ j).2‖) / 2 :=
              div_le_div_of_nonneg_right (norm_sub_le _ _) zero_le_two
          _ = (‖(ζ j).1‖ + ‖(ζ j).2‖) / 2 := by simp
          _ ≤ ‖ζ j‖ := by linarith
      · simp only [w, tubeToLC, ↓reduceIte, norm_div, Complex.norm_ofNat]
        calc ‖(ζ j).1 + I * (ζ j).2‖ / 2 ≤ (‖(ζ j).1‖ + ‖I * (ζ j).2‖) / 2 :=
              div_le_div_of_nonneg_right (norm_add_le _ _) zero_le_two
          _ = (‖(ζ j).1‖ + ‖(ζ j).2‖) / 2 := by simp
          _ ≤ ‖ζ j‖ := by linarith
    have hm_pos : 0 < (ζ j).1.re - |(ζ j).2.im| := sub_pos.mpr (by exact hζ j)
    have hre_ge (b : Bool) : 1 + (w (j, b)).re⁻¹ ≤ 2 * (1 + ((ζ j).1.re - |(ζ j).2.im|)⁻¹) := by
      have hre_low : ((ζ j).1.re - |(ζ j).2.im|) / 2 ≤ (w (j, b)).re := by
        cases b
        · simp only [w, tubeToLC, Bool.false_eq_true, ↓reduceIte, Complex.div_ofNat_re,
            Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, sub_neg_eq_add]
          linarith [neg_abs_le (ζ j).2.im]
        · simp only [w, tubeToLC, ↓reduceIte, Complex.div_ofNat_re,
            Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
          linarith [le_abs_self (ζ j).2.im]
      have hinv : (w (j, b)).re⁻¹ ≤ 2 * ((ζ j).1.re - |(ζ j).2.im|)⁻¹ := by
        calc (w (j, b)).re⁻¹ ≤ (((ζ j).1.re - |(ζ j).2.im|) / 2)⁻¹ := inv_anti₀ (half_pos hm_pos) hre_low
          _ = 2 * ((ζ j).1.re - |(ζ j).2.im|)⁻¹ := by rw [inv_div, div_eq_mul_inv]
      linarith
    simp only [Fintype.prod_bool]
    have hfac (b : Bool) : (1 + ‖w (j, b)‖) ^ (2 * K) * (1 + (w (j, b)).re⁻¹) ^ (K + (D_d + 1)) ≤
        (1 + ‖ζ j‖) ^ (2 * K) * (2 * (1 + ((ζ j).1.re - |(ζ j).2.im|)⁻¹)) ^ (K + (D_d + 1)) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith [hnorm b]) _)
        (pow_le_pow_left₀ (by have := hw (j, b); positivity) (hre_ge b) _)
        (by have := hw (j, b); positivity) (by positivity)
    refine (mul_le_mul (hfac true) (hfac false) (by have := hw (j, false); positivity) (by positivity)).trans_eq ?_
    simp only [mul_pow, P_d, Q_d]; ring
  have hpeq : (∏ ι : LCIdx d, ((1 + ‖w ι‖) ^ (2 * K) * (1 + (w ι).re⁻¹) ^ K)) *
        ∏ ι : LCIdx d, (1 + (w ι).re⁻¹) ^ (D_d + 1) =
      ∏ ι : LCIdx d, ((1 + ‖w ι‖) ^ (2 * K) * (1 + (w ι).re⁻¹) ^ (K + (D_d + 1))) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun ι _ => by rw [mul_assoc, ← pow_add]
  calc ‖regStateTaylorAt hm hlam d ε hε (fun _ => R) (fun _ => hR) 0 w‖
      ≤ (C₀ * ε⁻¹ ^ N_d * ∏ _j : Fin d, (1 + R) ^ d) *
          ∏ ι : LCIdx d, ((2 : ℝ) ^ (D_d * (D_d + 1) / 2) *
            (1 - ‖w ι - tubeToLC (fun _ : Fin d => ((R : ℂ), (0 : ℂ))) ι‖ / (R / 2))⁻¹ ^ (D_d + 1)) := hbd0
    _ ≤ (C₀ * ε⁻¹ ^ N_d * ((2 : ℝ) ^ (d * d) * R ^ (d * d))) *
          (((2 : ℝ) ^ (D_d * (D_d + 1) / 2)) ^ (2 * d) * R ^ (2 * d * (D_d + 1)) *
            ∏ ι : LCIdx d, (1 + (w ι).re⁻¹) ^ (D_d + 1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1R (by positivity)) hprod_inv
          (Finset.prod_nonneg fun ι _ => by
            have hlt : ‖w ι - ((R / 2 : ℝ) : ℂ)‖ / (R / 2) < 1 :=
              (div_lt_one (half_pos hR)).mpr (mem_polydisc_polydiscRadius hw ι)
            have : 0 ≤ (1 - ‖w ι - tubeToLC (fun _ : Fin d => ((R : ℂ), (0 : ℂ))) ι‖ / (R / 2))⁻¹ := by
              rw [tubeToLC_const_zero]; exact inv_nonneg.mpr (sub_nonneg.mpr hlt.le)
            positivity)
          (by positivity)
    _ = (C₀ * ε⁻¹ ^ N_d * (2 : ℝ) ^ (d * d) * ((2 : ℝ) ^ (D_d * (D_d + 1) / 2)) ^ (2 * d)) *
          (R ^ K * ∏ ι : LCIdx d, (1 + (w ι).re⁻¹) ^ (D_d + 1)) := by
        simp only [K, pow_add]; ring
    _ ≤ (C₀ * ε⁻¹ ^ N_d * (2 : ℝ) ^ (d * d) * ((2 : ℝ) ^ (D_d * (D_d + 1) / 2)) ^ (2 * d)) *
          (((2 * (2 * (d : ℝ) + 1)) ^ K *
            ∏ ι : LCIdx d, ((1 + ‖w ι‖) ^ (2 * K) * (1 + (w ι).re⁻¹) ^ K)) *
            ∏ ι : LCIdx d, (1 + (w ι).re⁻¹) ^ (D_d + 1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRK
          (Finset.prod_nonneg fun ι _ => by have := hw ι; positivity)) (by positivity)
    _ = (C₀ * ε⁻¹ ^ N_d * (2 : ℝ) ^ (d * d) * (2 * (2 * (d : ℝ) + 1)) ^ K *
          ((2 : ℝ) ^ (D_d * (D_d + 1) / 2)) ^ (2 * d)) *
          ∏ ι : LCIdx d, ((1 + ‖w ι‖) ^ (2 * K) * (1 + (w ι).re⁻¹) ^ (K + (D_d + 1))) := by
        rw [← hpeq]; ring
    _ ≤ (C₀ * ε⁻¹ ^ N_d * (2 : ℝ) ^ (d * d) * (2 * (2 * (d : ℝ) + 1)) ^ K *
          ((2 : ℝ) ^ (D_d * (D_d + 1) / 2)) ^ (2 * d)) *
          (((2 : ℝ) ^ Q_d) ^ d * ∏ j : Fin d, (1 + ‖ζ j‖) ^ P_d * (1 + ((ζ j).1.re - |(ζ j).2.im|)⁻¹) ^ Q_d) :=
        mul_le_mul_of_nonneg_left hlc_to_tube (by positivity)
    _ = (C₀ * A_const * ε⁻¹ ^ N_d) *
          ∏ j : Fin d, (1 + ‖ζ j‖) ^ P_d * (1 + ((ζ j).1.re - |(ζ j).2.im|)⁻¹) ^ Q_d := by
        dsimp only [A_const]; ring
    _ ≤ (C₀ * max 1 A_const * ε⁻¹ ^ N_d) *
          ∏ j : Fin d, (1 + ‖ζ j‖) ^ P_d * (1 + ((ζ j).1.re - |(ζ j).2.im|)⁻¹) ^ Q_d := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)) (by positivity))
          (Finset.prod_nonneg fun j _ => by have : 0 < (ζ j).1.re - |(ζ j).2.im| := sub_pos.mpr (by exact hζ j); positivity)

/-! ### Regularized `k`-Variable Tube `regTube`, Schwinger Match, and Uniform-Order Laplace Data -/

/-- Globally holomorphic regularized `(k + 1)`-point tube on `ForwardTube2D k`. -/
def regTube (k : ℕ) (ε : ℝ) (hε : 0 < ε) (ζ : Fin k → ℂ × ℂ) : ℂ :=
  ⟪dirHDOSVacuumC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam),
    regStateTube hm hlam k ε hε (tubeToLC ζ)⟫_ℂ

theorem regTube_differentiableOn (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    DifferentiableOn ℂ (regTube hm hlam k ε hε) (ForwardTube2D k) := fun ζ hζ => by
  let L : DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam) →L[ℂ] ℂ :=
    innerSL ℂ (dirHDOSVacuumC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam))
  have h1 : DifferentiableAt ℂ (regStateTube hm hlam k ε hε) (tubeToLC ζ) :=
    (regStateTube_differentiableOn hm hlam k hε hε1).differentiableAt
      (isOpen_rightPolytube.mem_nhds (tubeToLC_mem_rightPolytube hζ))
  have h2 : DifferentiableAt ℂ (fun η => regStateTube hm hlam k ε hε (tubeToLC η)) ζ :=
    h1.comp ζ (differentiable_tubeToLC k ζ)
  exact (L.differentiableAt.comp ζ h2).differentiableWithinAt

theorem regTube_poly_bound (k : ℕ) :
    ∃ (C_k : ℝ) (N_k P_k Q_k : ℕ), 1 ≤ C_k ∧
      ∀ {ε : ℝ} (hε : 0 < ε) (_hε1 : ε ≤ 1) {ζ : Fin k → ℂ × ℂ}, ζ ∈ ForwardTube2D k →
        ‖regTube hm hlam k ε hε ζ‖ ≤
          (C_k * ε⁻¹ ^ N_k) *
            ∏ j : Fin k, (1 + ‖ζ j‖) ^ P_k * (1 + ((ζ j).1.re - |(ζ j).2.im|)⁻¹) ^ Q_k := by
  obtain ⟨C_k, N_k, P_k, Q_k, hCk, hbd⟩ := regStateTube_poly_bound hm hlam k
  refine ⟨C_k, N_k, P_k, Q_k, hCk, fun {ε} hε hε1 {ζ} hζ => ?_⟩
  calc ‖regTube hm hlam k ε hε ζ‖
      ≤ ‖dirHDOSVacuumC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam)‖ *
          ‖regStateTube hm hlam k ε hε (tubeToLC ζ)‖ := norm_inner_le_norm _ _
    _ = ‖regStateTube hm hlam k ε hε (tubeToLC ζ)‖ := by rw [dirHDOSVacuumC_norm, one_mul]
    _ ≤ _ := hbd hε hε1 hζ

lemma regStateBase_zero (ε : ℝ) (hε : 0 < ε) :
    ∀ d : ℕ, regStateBase ε hε d 0 0 =
      Finsupp.single (List.ofFn fun i : Fin (d + 1) =>
        (gevreyPosBump ε hε).translateTime ((i.1 : ℝ) * ε) (by positivity)) 1
  | 0 => by
    simp only [regStateBase]
    congr 1; refine List.ext_getElem (by simp) fun i hi1 _ => ?_
    have hi0 : i = 0 := by simpa using hi1
    subst hi0; simp [PosTestFnR2.translateTime, TestFnR2.translate_zero]
  | d + 1 => by
    simp only [regStateBase, Pi.zero_apply, CPosPolyR2.derivLCIter, Function.iterate_zero, id_eq]
    rw [show (fun _ : Fin d => (0 : ℕ)) = (0 : Fin d → ℕ) from rfl, regStateBase_zero ε hε d]
    have hpre : prefixList ε hε 1 = [gevreyPosBump ε hε] := by
      refine List.ext_getElem (by simp [prefixList]) fun i hi1 _ => ?_
      have hi0 : i = 0 := by simpa [prefixList] using hi1
      subst hi0; simp [prefixList, PosTestFnR2.translateTime, TestFnR2.translate_zero]
    simp only [prependPrefix, hpre, List.singleton_append, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    congr 1; refine List.ext_getElem (by simp) fun i hi1 _ => ?_
    rcases i with _ | i
    · simp [PosTestFnR2.translateTime, TestFnR2.translate_zero]
    · simp only [List.getElem_cons_succ, List.getElem_map, List.getElem_ofFn, Nat.cast_one, one_mul]
      ext x
      simp only [PosTestFnR2.translateTime, TestFnR2.translate_toFun, Nat.cast_add, Nat.cast_one]
      congr 1; ext <;> ring

/-- **Exact Global Euclidean Schwinger Match of `regTube`:** for ALL `ε ∈ (0, 1]`, `τ > 0`, `y ∈ ℝ`,
`regTube hm hlam k ε hε (τ, y)` equals `phi4R2HDSchwinger (k + 1)` on shifted `gevreyScaledBump ε hε`
tuples separated by `(τ j + ε, y j)`. -/
theorem regTube_euclid (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (τ : Fin k → ℝ) (hτ : ∀ j, 0 < τ j) (y : Fin k → ℝ) :
    regTube hm hlam k ε hε (fun j => ((τ j : ℂ), (y j : ℂ))) =
      (phi4R2HDSchwinger m hm lam hlam (k + 1) (fun i : Fin (k + 1) =>
        (gevreyScaledBump ε hε).fn.translate
          ((i.1 : ℝ) * ε + ∑ j : Fin k, (if j.1 < i.1 then τ j else 0),
            ∑ j : Fin k, (if j.1 < i.1 then y j else 0))) : ℂ) := by
  unfold regTube
  rw [regStateTube_euclid hm hlam k hε hε1 τ hτ y, regStateVec, regStatePoly_eq_cumShift, regStateBase_zero]
  have hvac : dirHDOSVacuumC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam) =
      dirHDOSMkCLin hm hlam (Finsupp.single [] 1) := by
    rw [dirHDOSMkCLin_single, one_smul]; rfl
  rw [hvac, cumShift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, dirHDOSMkCLin_inner,
    Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  simp only [map_one, one_mul, List.map_nil, List.nil_append]
  congr 1
  have hlist : dirHDInfListSchwinger m hm lam hlam
      ((cumShiftList τ (fun j => (hτ j).le) y (List.ofFn fun i : Fin (k + 1) =>
        (gevreyPosBump ε hε).translateTime ((i.1 : ℝ) * ε) (by positivity))).map PosTestFnR2.fn) =
      phi4R2HDSchwinger m hm lam hlam (k + 1) (fun i : Fin (k + 1) =>
        ((gevreyScaledBump ε hε).fn.translate
          ((i.1 : ℝ) * ε + ∑ j : Fin k, (if j.1 < i.1 then τ j else 0),
            ∑ j : Fin k, (if j.1 < i.1 then y j else 0))).translate (ε / 2, 0)) := by
    unfold dirHDInfListSchwinger
    have hlen : ((cumShiftList τ (fun j => (hτ j).le) y (List.ofFn fun i : Fin (k + 1) =>
        (gevreyPosBump ε hε).translateTime ((i.1 : ℝ) * ε) (by positivity))).map PosTestFnR2.fn).length = k + 1 := by
      simp [cumShiftList]
    have hcongr : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (f : Fin n₁ → TestFnR2) (g : Fin n₂ → TestFnR2),
        (∀ i : Fin n₁, f i = g (i.cast h)) →
        phi4R2HDSchwinger m hm lam hlam n₁ f = phi4R2HDSchwinger m hm lam hlam n₂ g := by
      intro n₁ n₂ h f g hfg; subst h; congr 1; funext i; exact hfg i
    exact hcongr hlen _ _ fun i => by
      ext x
      have hge : ((cumShiftList τ (fun j => (hτ j).le) y (List.ofFn fun i : Fin (k + 1) =>
          (gevreyPosBump ε hε).translateTime ((i.1 : ℝ) * ε) (by positivity))).map PosTestFnR2.fn).get i =
        ((cumShiftList τ (fun j => (hτ j).le) y (List.ofFn fun i : Fin (k + 1) =>
          (gevreyPosBump ε hε).translateTime ((i.1 : ℝ) * ε) (by positivity)))[i.1]'(by simpa using i.2)).fn := by
        simp [List.get_eq_getElem]
      rw [hge]
      simp only [cumShiftList, List.getElem_ofFn, List.get_eq_getElem, PosTestFnR2.translateTime,
        PosTestFnR2.translateSpace, gevreyPosBump, TestFnR2.translate_toFun]
      congr 1; ext <;> (dsimp only [Fin.cast]; ring)
  rw [hlist]
  exact phi4R2HDSchwinger_translate hm hlam (ε / 2, 0) (k + 1) _

/-- Uniform polynomial-bound constants for `regTube hm hlam k` (independent of `ε`). -/
def regTubeBoundC (k : ℕ) : ℝ :=
  (regTube_poly_bound hm hlam k).choose

def regTubeBoundN (k : ℕ) : ℕ :=
  (regTube_poly_bound hm hlam k).choose_spec.choose

def regTubeBoundP (k : ℕ) : ℕ :=
  (regTube_poly_bound hm hlam k).choose_spec.choose_spec.choose

def regTubeBoundQ (k : ℕ) : ℕ :=
  (regTube_poly_bound hm hlam k).choose_spec.choose_spec.choose_spec.choose

lemma regTubeBoundC_ge_one (k : ℕ) : 1 ≤ regTubeBoundC hm hlam k :=
  (regTube_poly_bound hm hlam k).choose_spec.choose_spec.choose_spec.choose_spec.1

lemma regTube_norm_le (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {ζ : Fin k → ℂ × ℂ} (hζ : ζ ∈ ForwardTube2D k) :
    ‖regTube hm hlam k ε hε ζ‖ ≤
      (regTubeBoundC hm hlam k * ε⁻¹ ^ regTubeBoundN hm hlam k) *
        ∏ j : Fin k, (1 + ‖ζ j‖) ^ regTubeBoundP hm hlam k *
          (1 + ((ζ j).1.re - |(ζ j).2.im|)⁻¹) ^ regTubeBoundQ hm hlam k :=
  (regTube_poly_bound hm hlam k).choose_spec.choose_spec.choose_spec.choose_spec.2 hε hε1 hζ

/-- Uniform-order Vladimirov–Laplace tempered representation of `regTube hm hlam k ε hε`. -/
def regTubeLaplaceData (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : DirHDTemperedNPointData k :=
  polytubeLaplaceData
    (mul_nonneg (le_trans zero_le_one (regTubeBoundC_ge_one hm hlam k)) (pow_nonneg (inv_nonneg.mpr hε.le) _))
    (regTube_differentiableOn hm hlam k hε hε1)
    (fun _ hζ => regTube_norm_le hm hlam k hε hε1 hζ)

theorem regTubeLaplaceData_derivOrder (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    (regTubeLaplaceData hm hlam k hε hε1).derivOrder = regTubeBoundP hm hlam k + 2 := rfl

theorem regTubeLaplaceData_tube_eq (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {ζ : Fin k → ℂ × ℂ} (hζ : ζ ∈ ForwardTube2D k) :
    dirHDTemperedTube (regTubeLaplaceData hm hlam k hε hε1) ζ = regTube hm hlam k ε hε ζ :=
  polytubeLaplaceData_tube_eq _ (regTube_differentiableOn hm hlam k hε hε1)
    (fun _ hζ' => regTube_norm_le hm hlam k hε hε1 hζ') hζ

/-- Continuous, orthant-supported inverse Laplace density of `regTube / tubeDerivPoly d_k`. -/
def regTubeInvLaplace (k : ℕ) {ε : ℝ} (hε : 0 < ε) (u : LCIdx k → ℝ) : ℂ :=
  polytubeInvLaplace (fun z : LCIdx k → ℂ =>
    regTube hm hlam k ε hε (lcToTube z) / tubeDerivPoly (regTubeBoundP hm hlam k + 2) (lcToTube z)) u

end GlobalRegStateTube

end

end SymmetryPhysics.QFT2D.Phi42D
