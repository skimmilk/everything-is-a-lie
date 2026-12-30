/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D.LatticeSiteMLRP

/-!
# Infinite-Volume `ℤ²` DLR Gibbs State Uniqueness and Unbroken CP Symmetry

Proves uniqueness of the infinite-volume `ℤ²` DLR Gibbs state and unbroken CP symmetry (`⟨φ_x⟩ = 0`
at `θ ∈ {0, π}`) in the uniformly convex regime `|μ| β² < m_γ²` for every `κ ≥ 0`, `m_γ > 0`, and
`β ∈ ℝ` (explicitly including the Schwinger bosonization point `β = 2√π`):

1. **One-site Lipschitz propagation (`isFinLipZ2_z2HeatBathOp`):** updating site `z` clears `L z`
   and transfers `(κ / α) L z` to each of its four `ℤ²` neighbors, where `α = 4 κ + m_γ² - |μ| β²`.
2. **Bipartite Dobrushin sweep & DLR uniqueness (`z2_unique_dlr_gibbs_state`):** sweeping even then
   odd sites contracts the total Lipschitz seminorm by `r = 4 κ / α < 1`, forcing any two tempered
   infinite-volume `ℤ²` DLR Gibbs states to agree on every finitely-supported Lipschitz observable.
3. **Unbroken CP symmetry (`z2_dlr_gibbs_cp_unbroken`):** at `θ ∈ {0, π}`, spin-flip `φ ↦ -φ`
   preserves the DLR equation, so uniqueness implies `∫ φ x ∂ν = 0` for every site `x ∈ ℤ²`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-- Single-site DLR heat-bath operator on `ℤ² → ℝ`. -/
def z2HeatBathOp (κ m_γ μ β θ : ℝ) (z : ℤ × ℤ) (f : (ℤ × ℤ → ℝ) → ℝ) (φ : ℤ × ℤ → ℝ) : ℝ :=
  siteTiltExpect κ m_γ μ β θ (fun t => f (Function.update φ z t))
    (κ * (φ (z.1 + 1, z.2) + φ (z.1 - 1, z.2) + φ (z.1, z.2 + 1) + φ (z.1, z.2 - 1)))

/-- A function `f : (ℤ × ℤ → ℝ) → ℝ` has finitely supported coordinate Lipschitz constants
`L : ℤ × ℤ → ℝ` supported in `S : Finset (ℤ × ℤ)`. -/
def IsFinLipZ2 (S : Finset (ℤ × ℤ)) (L : ℤ × ℤ → ℝ) (f : (ℤ × ℤ → ℝ) → ℝ) : Prop :=
  (∀ w, 0 ≤ L w) ∧ (∀ w, w ∉ S → L w = 0) ∧
    ∀ φ ψ : ℤ × ℤ → ℝ, |f φ - f ψ| ≤ ∑ w ∈ S, L w * |φ w - ψ w|

/-- A tempered infinite-volume DLR Gibbs state on `ℤ²` for the massive cosine-perturbed model. -/
structure IsZ2CosineDLR (κ m_γ μ β θ : ℝ) (ν : Measure (ℤ × ℤ → ℝ)) : Prop where
  isProb : IsProbabilityMeasure ν
  tempered : ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℤ × ℤ,
    Integrable (fun φ : ℤ × ℤ → ℝ => |φ z|) ν ∧ ∫ φ : ℤ × ℤ → ℝ, |φ z| ∂ν ≤ M
  dlr : ∀ (z : ℤ × ℤ) (S : Finset (ℤ × ℤ)) (L : ℤ × ℤ → ℝ) (f : (ℤ × ℤ → ℝ) → ℝ),
    IsFinLipZ2 S L f →
    ∫ φ, z2HeatBathOp κ m_γ μ β θ z f φ ∂ν = ∫ φ, f φ ∂ν

/-- Every finitely-supported Lipschitz observable on `ℤ² → ℝ` is measurable. -/
lemma measurable_of_isFinLipZ2 {S : Finset (ℤ × ℤ)} {L : ℤ × ℤ → ℝ} {f : (ℤ × ℤ → ℝ) → ℝ}
    (hf : IsFinLipZ2 S L f) : Measurable f := by
  let proj : (ℤ × ℤ → ℝ) → (S → ℝ) := fun φ w => φ w.1
  let g : (S → ℝ) → ℝ := fun u => f (fun w => if h : w ∈ S then u ⟨w, h⟩ else 0)
  have heq : f = g ∘ proj := funext fun φ => by
    have hdiff : |f φ - g (proj φ)| ≤ 0 := by
      refine (hf.2.2 φ (fun w => if h : w ∈ S then φ w else 0)).trans_eq ?_
      exact Finset.sum_eq_zero fun w hw => by simp [hw]
    change f φ = g (proj φ); linarith [abs_nonpos_iff.mp hdiff]
  have hg_cont : Continuous g := by
    rw [Metric.continuous_iff]
    intro u ε hε
    let K : ℝ := ∑ w ∈ S, L w
    have hK_nn : 0 ≤ K := Finset.sum_nonneg fun w _ => hf.1 w
    refine ⟨ε / (K + 1), by positivity, fun v huv => ?_⟩
    rw [Real.dist_eq]
    have h1 := hf.2.2 (fun w => if h : w ∈ S then v ⟨w, h⟩ else 0)
      (fun w => if h : w ∈ S then u ⟨w, h⟩ else 0)
    have h2 : ∑ w ∈ S, L w * |(if h : w ∈ S then v ⟨w, h⟩ else 0) -
        (if h : w ∈ S then u ⟨w, h⟩ else 0)| ≤ K * dist v u := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun w hw => ?_
      simp only [dif_pos hw]
      refine mul_le_mul_of_nonneg_left ?_ (hf.1 w)
      exact (dist_le_pi_dist v u ⟨w, hw⟩)
    calc |g v - g u| ≤ K * dist v u := h1.trans h2
      _ ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left huv.le hK_nn
      _ < (K + 1) * (ε / (K + 1)) := by nlinarith [show 0 < ε / (K + 1) by positivity]
      _ = ε := mul_div_cancel₀ ε (by linarith)
  rw [heq]
  exact hg_cont.measurable.comp (measurable_pi_lambda _ fun w => measurable_pi_apply w.1)

/-- One-site Lipschitz propagation under `z2HeatBathOp`. -/
lemma isFinLipZ2_z2HeatBathOp {κ m_γ μ β θ : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m_γ)
    (hsub : |μ| * β ^ 2 < m_γ ^ 2) (z : ℤ × ℤ) {S : Finset (ℤ × ℤ)} {L : ℤ × ℤ → ℝ}
    {f : (ℤ × ℤ → ℝ) → ℝ} (hf : IsFinLipZ2 S L f) :
    let α : ℝ := 4 * κ + m_γ ^ 2 - |μ| * β ^ 2
    let L' : ℤ × ℤ → ℝ := fun w =>
      if w = z then 0 else L w + (if w ∈ z2Nbrs z then (κ / α) * L z else 0)
    IsFinLipZ2 (S ∪ z2Nbrs z) L' (z2HeatBathOp κ m_γ μ β θ z f) := by
  intro α L'
  have hα : 0 < α := by dsimp [α]; linarith
  have hL_nn := hf.1
  have hL_supp := hf.2.1
  have hL_lip := hf.2.2
  have hz_not_nbr : z ∉ z2Nbrs z := by
    unfold z2Nbrs; simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (h | h | h | h) <;> have h1 := congrArg Prod.fst h <;> have h2 := congrArg Prod.snd h <;> (dsimp at h1 h2; omega)
  refine ⟨fun w => by have := hL_nn w; have := hL_nn z; dsimp [L']; split_ifs <;> positivity, fun w hw => by
    dsimp [L']; split_ifs with hwz hwn
    · rfl
    · exact absurd (Finset.mem_union_right S hwn) hw
    · rw [hL_supp w fun hs => hw (Finset.mem_union_left _ hs), add_zero], fun φ ψ => ?_⟩
  let hφ := κ * (φ (z.1 + 1, z.2) + φ (z.1 - 1, z.2) + φ (z.1, z.2 + 1) + φ (z.1, z.2 - 1))
  let hψ := κ * (ψ (z.1 + 1, z.2) + ψ (z.1 - 1, z.2) + ψ (z.1, z.2 + 1) + ψ (z.1, z.2 - 1))
  have hdiff_f : ∀ t : ℝ, |f (Function.update φ z t) - f (Function.update ψ z t)| ≤
      ∑ w ∈ S.erase z, L w * |φ w - ψ w| := fun t => by
    have h1 := hL_lip (Function.update φ z t) (Function.update ψ z t)
    refine h1.trans_eq ?_
    by_cases hzS : z ∈ S
    · rw [← Finset.add_sum_erase S _ hzS]; simp only [Function.update_self, sub_self, abs_zero, mul_zero, zero_add]
      exact Finset.sum_congr rfl fun w hw => by
        rw [Function.update_of_ne (Finset.mem_erase.mp hw).1, Function.update_of_ne (Finset.mem_erase.mp hw).1]
    · rw [Finset.erase_eq_of_notMem hzS]
      exact Finset.sum_congr rfl fun w hw => by
        have hwz : w ≠ z := fun h => hzS (h ▸ hw)
        rw [Function.update_of_ne hwz, Function.update_of_ne hwz]
  have hpart1 : |siteTiltExpect κ m_γ μ β θ (fun t => f (Function.update φ z t)) hφ -
      siteTiltExpect κ m_γ μ β θ (fun t => f (Function.update ψ z t)) hφ| ≤
      ∑ w ∈ S.erase z, L w * |φ w - ψ w| := by
    let p := siteTiltDensity κ m_γ μ β θ hφ
    have hglip : ∀ u : ℤ × ℤ → ℝ, Integrable (fun t => f (Function.update u z t) * p t) volume := fun u => by
      have hdom := (((integrable_abs_pow_siteTiltWeight hκ hm μ β θ hφ 1).const_mul (L z)).add
        ((integrable_siteTiltWeight hκ hm μ β θ hφ).const_mul |f (Function.update u z 0)|)).div_const (siteTiltZ κ m_γ μ β θ hφ)
      have hcont_f : Continuous (fun t => f (Function.update u z t)) :=
        (LipschitzWith.of_dist_le_mul (K := ⟨L z, hL_nn z⟩) fun x y => by
          have h1 := hL_lip (Function.update u z x) (Function.update u z y)
          have hsum : ∑ w ∈ S, L w * |Function.update u z x w - Function.update u z y w| ≤ L z * |x - y| := by
            by_cases hzS : z ∈ S
            · rw [← Finset.add_sum_erase S _ hzS]
              have h0 : ∑ w ∈ S.erase z, L w * |Function.update u z x w - Function.update u z y w| = 0 :=
                Finset.sum_eq_zero fun w hw => by
                  rw [Function.update_of_ne (Finset.mem_erase.mp hw).1,
                    Function.update_of_ne (Finset.mem_erase.mp hw).1, sub_self, abs_zero, mul_zero]
              rw [h0, add_zero, Function.update_self, Function.update_self]
            · rw [Finset.sum_eq_zero fun w hw => by
                have hwz : w ≠ z := fun h => hzS (h ▸ hw)
                rw [Function.update_of_ne hwz, Function.update_of_ne hwz, sub_self, abs_zero, mul_zero]]
              exact mul_nonneg (hL_nn z) (abs_nonneg _)
          rw [Real.dist_eq, Real.dist_eq]; exact h1.trans hsum).continuous
      have hcont_p : Continuous p := by unfold p siteTiltDensity siteTiltWeight siteQuadCosW cosineSitePot; fun_prop
      refine hdom.mono' (hcont_f.mul hcont_p).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
      have hZ := siteTiltZ_pos hκ hm μ β θ hφ
      have hub : |f (Function.update u z t)| ≤ L z * |t| + |f (Function.update u z 0)| := by
        have h1 := hL_lip (Function.update u z t) (Function.update u z 0)
        have hsum : ∑ w ∈ S, L w * |Function.update u z t w - Function.update u z 0 w| ≤ L z * |t| := by
          by_cases hzS : z ∈ S
          · rw [← Finset.add_sum_erase S _ hzS]
            have h0 : ∑ w ∈ S.erase z, L w * |Function.update u z t w - Function.update u z 0 w| = 0 :=
              Finset.sum_eq_zero fun w hw => by
                rw [Function.update_of_ne (Finset.mem_erase.mp hw).1,
                  Function.update_of_ne (Finset.mem_erase.mp hw).1, sub_self, abs_zero, mul_zero]
            rw [h0, add_zero, Function.update_self, Function.update_self, sub_zero]
          · rw [Finset.sum_eq_zero fun w hw => by
              have hwz : w ≠ z := fun h => hzS (h ▸ hw)
              rw [Function.update_of_ne hwz, Function.update_of_ne hwz, sub_self, abs_zero, mul_zero]]
            exact mul_nonneg (hL_nn z) (abs_nonneg _)
        have := abs_sub_abs_le_abs_sub (f (Function.update u z t)) (f (Function.update u z 0))
        linarith
      unfold p siteTiltDensity siteTiltWeight
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos (Real.exp_pos _) hZ)]
      have hmul := mul_le_mul_of_nonneg_right hub (div_pos (Real.exp_pos (-siteQuadCosW κ m_γ μ β θ t + hφ * t)) hZ).le
      refine hmul.trans_eq ?_
      simp only [Pi.add_apply, pow_one]; ring
    unfold siteTiltExpect
    rw [← integral_sub (hglip φ) (hglip ψ)]
    have htri : |∫ t, (f (Function.update φ z t) * p t - f (Function.update ψ z t) * p t)| ≤
        ∫ t, (∑ w ∈ S.erase z, L w * |φ w - ψ w|) * p t := by
      have h1 : |∫ t, (f (Function.update φ z t) * p t - f (Function.update ψ z t) * p t)| ≤
          ∫ t, |f (Function.update φ z t) * p t - f (Function.update ψ z t) * p t| :=
        norm_integral_le_integral_norm (fun t => f (Function.update φ z t) * p t - f (Function.update ψ z t) * p t)
      refine h1.trans (integral_mono ((hglip φ).sub (hglip ψ)).abs
        (((integrable_siteTiltWeight hκ hm μ β θ hφ).div_const _).const_mul _) fun t => ?_)
      have hp_nn : 0 ≤ p t := div_nonneg (Real.exp_pos _).le (siteTiltZ_pos hκ hm μ β θ hφ).le
      rw [← sub_mul, abs_mul, abs_of_nonneg hp_nn]
      exact mul_le_mul_of_nonneg_right (hdiff_f t) hp_nn
    rw [integral_const_mul, integral_siteTiltDensity hκ hm μ β θ hφ, mul_one] at htri
    exact htri
  have hpart2 : |siteTiltExpect κ m_γ μ β θ (fun t => f (Function.update ψ z t)) hφ -
      siteTiltExpect κ m_γ μ β θ (fun t => f (Function.update ψ z t)) hψ| ≤
      ∑ w ∈ z2Nbrs z, (κ / α) * L z * |φ w - ψ w| := by
    have hg_lip : ∀ x y : ℝ, |f (Function.update ψ z x) - f (Function.update ψ z y)| ≤ L z * |x - y| := fun x y => by
      have h1 := hL_lip (Function.update ψ z x) (Function.update ψ z y)
      refine h1.trans ?_
      by_cases hzS : z ∈ S
      · rw [← Finset.add_sum_erase S _ hzS]
        have h0 : ∑ w ∈ S.erase z, L w * |Function.update ψ z x w - Function.update ψ z y w| = 0 :=
          Finset.sum_eq_zero fun w hw => by
            rw [Function.update_of_ne (Finset.mem_erase.mp hw).1,
              Function.update_of_ne (Finset.mem_erase.mp hw).1, sub_self, abs_zero, mul_zero]
        rw [h0, add_zero, Function.update_self, Function.update_self]
      · rw [Finset.sum_eq_zero fun w hw => by
          have hwz : w ≠ z := fun h => hzS (h ▸ hw)
          rw [Function.update_of_ne hwz, Function.update_of_ne hwz, sub_self, abs_zero, mul_zero]]
        exact mul_nonneg (hL_nn z) (abs_nonneg _)
    have hlip := siteTiltExpect_lipschitz (θ := θ) hκ hm hsub (hL_nn z) hg_lip hψ hφ
    have hh_diff : |hφ - hψ| ≤ κ * ∑ w ∈ z2Nbrs z, |φ w - ψ w| := by
      have hnbr4 : ∑ w ∈ z2Nbrs z, |φ w - ψ w| =
          |φ (z.1 + 1, z.2) - ψ (z.1 + 1, z.2)| + |φ (z.1 - 1, z.2) - ψ (z.1 - 1, z.2)| +
          |φ (z.1, z.2 + 1) - ψ (z.1, z.2 + 1)| + |φ (z.1, z.2 - 1) - ψ (z.1, z.2 - 1)| := by
        unfold z2Nbrs
        rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega),
          Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega),
          Finset.sum_insert (by simp only [Finset.mem_singleton, Prod.mk.injEq]; omega), Finset.sum_singleton]; ring
      rw [hnbr4]; dsimp only [hφ, hψ]
      rw [← mul_sub, abs_mul, abs_of_nonneg hκ]
      refine mul_le_mul_of_nonneg_left ?_ hκ
      have hrew : (φ (z.1 + 1, z.2) + φ (z.1 - 1, z.2) + φ (z.1, z.2 + 1) + φ (z.1, z.2 - 1)) -
          (ψ (z.1 + 1, z.2) + ψ (z.1 - 1, z.2) + ψ (z.1, z.2 + 1) + ψ (z.1, z.2 - 1)) =
          ((φ (z.1 + 1, z.2) - ψ (z.1 + 1, z.2)) + (φ (z.1 - 1, z.2) - ψ (z.1 - 1, z.2))) +
          ((φ (z.1, z.2 + 1) - ψ (z.1, z.2 + 1)) + (φ (z.1, z.2 - 1) - ψ (z.1, z.2 - 1))) := by ring
      rw [hrew]
      linarith [abs_add_le ((φ (z.1 + 1, z.2) - ψ (z.1 + 1, z.2)) + (φ (z.1 - 1, z.2) - ψ (z.1 - 1, z.2)))
        ((φ (z.1, z.2 + 1) - ψ (z.1, z.2 + 1)) + (φ (z.1, z.2 - 1) - ψ (z.1, z.2 - 1))),
        abs_add_le (φ (z.1 + 1, z.2) - ψ (z.1 + 1, z.2)) (φ (z.1 - 1, z.2) - ψ (z.1 - 1, z.2)),
        abs_add_le (φ (z.1, z.2 + 1) - ψ (z.1, z.2 + 1)) (φ (z.1, z.2 - 1) - ψ (z.1, z.2 - 1))]
    calc |siteTiltExpect κ m_γ μ β θ (fun t => f (Function.update ψ z t)) hφ -
            siteTiltExpect κ m_γ μ β θ (fun t => f (Function.update ψ z t)) hψ|
        ≤ (L z / α) * |hφ - hψ| := hlip
      _ ≤ (L z / α) * (κ * ∑ w ∈ z2Nbrs z, |φ w - ψ w|) := mul_le_mul_of_nonneg_left hh_diff (div_nonneg (hL_nn z) hα.le)
      _ = ∑ w ∈ z2Nbrs z, (κ / α) * L z * |φ w - ψ w| := by rw [← mul_assoc, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  have hsum_eq : (∑ w ∈ S.erase z, L w * |φ w - ψ w|) + (∑ w ∈ z2Nbrs z, (κ / α) * L z * |φ w - ψ w|) =
      ∑ w ∈ S ∪ z2Nbrs z, L' w * |φ w - ψ w| := by
    have h1 : ∑ w ∈ S ∪ z2Nbrs z, L' w * |φ w - ψ w| =
        (∑ w ∈ S ∪ z2Nbrs z, (if w = z then 0 else L w * |φ w - ψ w|)) +
        (∑ w ∈ S ∪ z2Nbrs z, (if w ∈ z2Nbrs z then (κ / α) * L z * |φ w - ψ w| else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      dsimp only [L']
      by_cases hwz : w = z
      · subst hwz; simp [hz_not_nbr]
      · by_cases hwn : w ∈ z2Nbrs z <;> simp [hwz, hwn, add_mul]
    rw [h1]; congr 1
    · have hif : ∑ w ∈ S ∪ z2Nbrs z, (if w = z then 0 else L w * |φ w - ψ w|) =
          ∑ w ∈ S ∪ z2Nbrs z, (if w ≠ z then L w * |φ w - ψ w| else 0) :=
        Finset.sum_congr rfl fun w _ => by by_cases hw : w = z <;> simp [hw]
      rw [hif, ← Finset.sum_filter]
      have hsub1 : S.erase z ⊆ (S ∪ z2Nbrs z).filter (fun w => w ≠ z) := fun w hw =>
        Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_erase.mp hw).2, (Finset.mem_erase.mp hw).1⟩
      refine Finset.sum_subset hsub1 fun w hw hnot => ?_
      have hwS : w ∉ S := fun hs => hnot (Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hw).2, hs⟩)
      rw [hL_supp w hwS, zero_mul]
    · rw [← Finset.sum_filter, show (S ∪ z2Nbrs z).filter (fun w => w ∈ z2Nbrs z) = z2Nbrs z by
        ext w; simp only [Finset.mem_filter, Finset.mem_union]; tauto]
  have htri := abs_sub_le
    (siteTiltExpect κ m_γ μ β θ (fun t => f (Function.update φ z t)) hφ)
    (siteTiltExpect κ m_γ μ β θ (fun t => f (Function.update ψ z t)) hφ)
    (siteTiltExpect κ m_γ μ β θ (fun t => f (Function.update ψ z t)) hψ)
  change |siteTiltExpect κ m_γ μ β θ (fun t => f (Function.update φ z t)) hφ -
      siteTiltExpect κ m_γ μ β θ (fun t => f (Function.update ψ z t)) hψ| ≤ _
  linarith

private lemma z2Nbrs_card (z : ℤ × ℤ) : (z2Nbrs z).card = 4 := by
  rcases z with ⟨x, y⟩; unfold z2Nbrs
  rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega),
    Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega),
    Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton, Prod.mk.injEq]; omega),
    Finset.card_singleton]

/-- **Uniqueness of the Infinite-Volume `ℤ²` DLR Gibbs State (`|μ| β² < m_γ²`):**
any two tempered infinite-volume DLR Gibbs states on `ℤ²` agree identically on every
finitely-supported Lipschitz observable `f` (applies to every `κ ≥ 0, m_γ > 0, β ∈ ℝ`, explicitly
including the Schwinger bosonization point `β = 2√π`). -/
theorem z2_unique_dlr_gibbs_state {κ m_γ μ β θ : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m_γ)
    (hsub : |μ| * β ^ 2 < m_γ ^ 2) {ν₁ ν₂ : Measure (ℤ × ℤ → ℝ)}
    (hν₁ : IsZ2CosineDLR κ m_γ μ β θ ν₁) (hν₂ : IsZ2CosineDLR κ m_γ μ β θ ν₂)
    {S₀ : Finset (ℤ × ℤ)} {L₀ : ℤ × ℤ → ℝ} {f : (ℤ × ℤ → ℝ) → ℝ} (hf : IsFinLipZ2 S₀ L₀ f) :
    ∫ φ, f φ ∂ν₁ = ∫ φ, f φ ∂ν₂ := by
  set α : ℝ := 4 * κ + m_γ ^ 2 - |μ| * β ^ 2
  set r : ℝ := 4 * κ / α
  have hα : 0 < α := by dsimp [α]; linarith
  have hr_nn : 0 ≤ r := div_nonneg (by linarith) hα.le
  have hr_lt1 : r < 1 := (div_lt_one hα).mpr (by dsimp [α]; linarith)
  have _ := hν₁.isProb; have _ := hν₂.isProb
  obtain ⟨M₁, hM₁_nn, hM₁⟩ := hν₁.tempered
  obtain ⟨M₂, hM₂_nn, hM₂⟩ := hν₂.tempered
  -- Sweep over any finite subset `A` of a single parity class
  have hparity_sweep : ∀ (par : ℤ) (A : Finset (ℤ × ℤ))
      (S : Finset (ℤ × ℤ)) (L : ℤ × ℤ → ℝ) (g : (ℤ × ℤ → ℝ) → ℝ),
      IsFinLipZ2 S L g → (∀ z ∈ A, (z.1 + z.2) % 2 = par) →
      ∃ S' L' g', IsFinLipZ2 S' L' g' ∧
        (∫ φ, g' φ ∂ν₁ = ∫ φ, g φ ∂ν₁) ∧ (∫ φ, g' φ ∂ν₂ = ∫ φ, g φ ∂ν₂) ∧
        (∀ z ∈ A, L' z = 0) ∧
        (∀ z, z ∉ A → (z.1 + z.2) % 2 = par → L' z = L z) ∧
        (∑ w ∈ S', L' w = (∑ w ∈ S, L w) - (1 - r) * (∑ z ∈ A, L z)) := by
    intro par A
    induction A using Finset.induction_on with
    | empty =>
      intro S L g hg _; exact ⟨S, L, g, hg, rfl, rfl, fun _ h => absurd h (Finset.notMem_empty _),
        fun _ _ _ => rfl, by simp⟩
    | @insert a A ha ih =>
      intro S L g hg hpar
      have ha_par : (a.1 + a.2) % 2 = par := hpar a (Finset.mem_insert_self a A)
      have hA_par : ∀ z ∈ A, (z.1 + z.2) % 2 = par := fun z hz => hpar z (Finset.mem_insert_of_mem hz)
      obtain ⟨S₁, L₁, g₁, hg₁, h1ν₁, h1ν₂, hA0, hA_eq, hsum₁⟩ := ih S L g hg hA_par
      let L₂ : ℤ × ℤ → ℝ := fun w => if w = a then 0 else L₁ w + (if w ∈ z2Nbrs a then (κ / α) * L₁ a else 0)
      have hg₂ : IsFinLipZ2 (S₁ ∪ z2Nbrs a) L₂ (z2HeatBathOp κ m_γ μ β θ a g₁) :=
        isFinLipZ2_z2HeatBathOp hκ hm hsub a hg₁
      have ha_not_nbr : a ∉ z2Nbrs a := by
        unfold z2Nbrs; simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h | h) <;> have h1 := congrArg Prod.fst h <;> have h2 := congrArg Prod.snd h <;> (dsimp at h1 h2; omega)
      have hnbr_opp : ∀ w ∈ z2Nbrs a, (w.1 + w.2) % 2 ≠ par := fun w hw => by
        unfold z2Nbrs at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> (dsimp at ha_par ⊢; omega)
      have hLa_eq : L₁ a = L a := hA_eq a ha ha_par
      refine ⟨S₁ ∪ z2Nbrs a, L₂, z2HeatBathOp κ m_γ μ β θ a g₁, hg₂,
        (hν₁.dlr a S₁ L₁ g₁ hg₁).trans h1ν₁, (hν₂.dlr a S₁ L₁ g₁ hg₁).trans h1ν₂, ?_, ?_, ?_⟩
      · intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hzA
        · simp [L₂]
        · have hza : z ≠ a := fun h => ha (h ▸ hzA)
          have hzn : z ∉ z2Nbrs a := fun h => hnbr_opp z h (hA_par z hzA)
          simp [L₂, hza, hzn, hA0 z hzA]
      · intro z hz hzpar
        have hza : z ≠ a := fun h => hz (h ▸ Finset.mem_insert_self a A)
        have hzA : z ∉ A := fun h => hz (Finset.mem_insert_of_mem h)
        have hzn : z ∉ z2Nbrs a := fun h => hnbr_opp z h hzpar
        simp [L₂, hza, hzn, hA_eq z hzA hzpar]
      · have hsplit : ∑ w ∈ S₁ ∪ z2Nbrs a, L₂ w =
            (∑ w ∈ S₁ ∪ z2Nbrs a, if w = a then 0 else L₁ w) +
            (∑ w ∈ S₁ ∪ z2Nbrs a, if w ∈ z2Nbrs a then (κ / α) * L₁ a else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w _ => ?_
          dsimp only [L₂]
          by_cases hwa : w = a
          · subst hwa; simp [ha_not_nbr]
          · by_cases hwn : w ∈ z2Nbrs a <;> simp [hwa, hwn]
        have hpartA : ∑ w ∈ S₁ ∪ z2Nbrs a, (if w = a then 0 else L₁ w) = (∑ w ∈ S₁, L₁ w) - L₁ a := by
          have hif : ∑ w ∈ S₁ ∪ z2Nbrs a, (if w = a then 0 else L₁ w) =
              ∑ w ∈ S₁ ∪ z2Nbrs a, (if w ≠ a then L₁ w else 0) :=
            Finset.sum_congr rfl fun w _ => by by_cases hw : w = a <;> simp [hw]
          rw [hif, ← Finset.sum_filter]
          have hsub1 : S₁.erase a ⊆ (S₁ ∪ z2Nbrs a).filter (fun w => w ≠ a) := fun w hw =>
            Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_erase.mp hw).2, (Finset.mem_erase.mp hw).1⟩
          have heq1 : ∑ w ∈ (S₁ ∪ z2Nbrs a).filter (fun w => w ≠ a), L₁ w = ∑ w ∈ S₁.erase a, L₁ w := by
            symm; refine Finset.sum_subset hsub1 fun w hw hnot => ?_
            exact hg₁.2.1 w fun hs => hnot (Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hw).2, hs⟩)
          rw [heq1]
          by_cases haS : a ∈ S₁
          · linarith [Finset.add_sum_erase S₁ L₁ haS]
          · rw [Finset.erase_eq_of_notMem haS, hg₁.2.1 a haS, sub_zero]
        have hpartB : ∑ w ∈ S₁ ∪ z2Nbrs a, (if w ∈ z2Nbrs a then (κ / α) * L₁ a else 0) = r * L₁ a := by
          rw [← Finset.sum_filter,
            show (S₁ ∪ z2Nbrs a).filter (fun w => w ∈ z2Nbrs a) = z2Nbrs a by
              ext w; simp only [Finset.mem_filter, Finset.mem_union]; tauto,
            Finset.sum_const, z2Nbrs_card, nsmul_eq_mul]
          dsimp only [r]; ring
        rw [hsplit, hpartA, hpartB, hsum₁, hLa_eq, Finset.sum_insert ha]; ring
  -- One full even + odd sweep contracts `∑ L` by factor `r < 1`
  have hfull_sweep : ∀ (S : Finset (ℤ × ℤ)) (L : ℤ × ℤ → ℝ) (g : (ℤ × ℤ → ℝ) → ℝ),
      IsFinLipZ2 S L g →
      ∃ S' L' g', IsFinLipZ2 S' L' g' ∧
        (∫ φ, g' φ ∂ν₁ = ∫ φ, g φ ∂ν₁) ∧ (∫ φ, g' φ ∂ν₂ = ∫ φ, g φ ∂ν₂) ∧
        ∑ w ∈ S', L' w ≤ r * ∑ w ∈ S, L w := by
    intro S L g hg
    let E := S.filter fun z => (z.1 + z.2) % 2 = 0
    obtain ⟨S₁, L₁, g₁, hg₁, h1ν₁, h1ν₂, hE0, hE_eq, hsum₁⟩ :=
      hparity_sweep 0 E S L g hg fun z hz => (Finset.mem_filter.mp hz).2
    have hsum₁_le : ∑ w ∈ S₁, L₁ w ≤ ∑ w ∈ S, L w := by
      have hnn : 0 ≤ (1 - r) * ∑ z ∈ E, L z := mul_nonneg (by linarith) (Finset.sum_nonneg fun z _ => hg.1 z)
      linarith
    have heven_zero : ∀ w : ℤ × ℤ, (w.1 + w.2) % 2 = 0 → L₁ w = 0 := fun w hw => by
      by_cases hwS : w ∈ S
      · exact hE0 w (Finset.mem_filter.mpr ⟨hwS, hw⟩)
      · rw [hE_eq w (fun h => hwS (Finset.mem_filter.mp h).1) hw, hg.2.1 w hwS]
    let O := S₁.filter fun z => (z.1 + z.2) % 2 = 1
    obtain ⟨S₂, L₂, g₂, hg₂, h2ν₁, h2ν₂, _, _, hsum₂⟩ :=
      hparity_sweep 1 O S₁ L₁ g₁ hg₁ fun z hz => (Finset.mem_filter.mp hz).2
    have hO_eq : ∑ z ∈ O, L₁ z = ∑ w ∈ S₁, L₁ w := by
      refine Finset.sum_subset (Finset.filter_subset _ S₁) fun w hw hnot => ?_
      have hmod : (w.1 + w.2) % 2 = 0 := by
        have h1 : (w.1 + w.2) % 2 ≠ 1 := fun h => hnot (Finset.mem_filter.mpr ⟨hw, h⟩)
        omega
      exact heven_zero w hmod
    refine ⟨S₂, L₂, g₂, hg₂, h2ν₁.trans h1ν₁, h2ν₂.trans h1ν₂, ?_⟩
    rw [hsum₂, hO_eq]
    have hrew : (∑ w ∈ S₁, L₁ w) - (1 - r) * ∑ w ∈ S₁, L₁ w = r * ∑ w ∈ S₁, L₁ w := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hsum₁_le hr_nn
  -- Iterate `k` times
  have hiter : ∀ k : ℕ, ∃ S L g, IsFinLipZ2 S L g ∧
      (∫ φ, g φ ∂ν₁ = ∫ φ, f φ ∂ν₁) ∧ (∫ φ, g φ ∂ν₂ = ∫ φ, f φ ∂ν₂) ∧
      ∑ w ∈ S, L w ≤ r ^ k * ∑ w ∈ S₀, L₀ w := by
    intro k; induction k with
    | zero => exact ⟨S₀, L₀, f, hf, rfl, rfl, by simp⟩
    | succ k ih =>
      obtain ⟨S, L, g, hg, h1, h2, hsum⟩ := ih
      obtain ⟨S', L', g', hg', h1', h2', hsum'⟩ := hfull_sweep S L g hg
      refine ⟨S', L', g', hg', h1'.trans h1, h2'.trans h2, ?_⟩
      calc ∑ w ∈ S', L' w ≤ r * ∑ w ∈ S, L w := hsum'
        _ ≤ r * (r ^ k * ∑ w ∈ S₀, L₀ w) := mul_le_mul_of_nonneg_left hsum hr_nn
        _ = r ^ (k + 1) * ∑ w ∈ S₀, L₀ w := by rw [pow_succ']; ring
  -- Bound `|∫ g ∂ν - g 0| ≤ (∑ L) * M` for any tempered measure `ν`
  have hdiff_zero : ∀ {ν : Measure (ℤ × ℤ → ℝ)} [IsProbabilityMeasure ν] {M : ℝ}
      (hM : ∀ z, Integrable (fun φ : ℤ × ℤ → ℝ => |φ z|) ν ∧ ∫ φ, |φ z| ∂ν ≤ M)
      {S : Finset (ℤ × ℤ)} {L : ℤ × ℤ → ℝ} {g : (ℤ × ℤ → ℝ) → ℝ} (hg : IsFinLipZ2 S L g),
      |(∫ φ, g φ ∂ν) - g 0| ≤ (∑ w ∈ S, L w) * M := by
    intro ν _ M hM S L g hg
    have hdom_int : Integrable (fun φ : ℤ × ℤ → ℝ => ∑ w ∈ S, L w * |φ w|) ν :=
      integrable_finsetSum S fun w _ => (hM w).1.const_mul (L w)
    have hgsub_int : Integrable (fun φ : ℤ × ℤ → ℝ => g φ - g 0) ν := by
      refine hdom_int.mono' ((measurable_of_isFinLipZ2 hg).sub measurable_const).aestronglyMeasurable
        (Eventually.of_forall fun φ => ?_)
      rw [Real.norm_eq_abs]; simpa using hg.2.2 φ 0
    have hg_int : Integrable g ν :=
      (hgsub_int.add (integrable_const (g 0))).congr (Eventually.of_forall fun φ => by dsimp; ring)
    have hsub_eq : (∫ φ, g φ ∂ν) - g 0 = ∫ φ, (g φ - g 0) ∂ν := by
      rw [integral_sub hg_int (integrable_const (g 0)), integral_const, smul_eq_mul,
        Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]
    rw [hsub_eq]
    calc |∫ φ, (g φ - g 0) ∂ν|
        ≤ ∫ φ, |g φ - g 0| ∂ν := norm_integral_le_integral_norm (fun φ => g φ - g 0)
      _ ≤ ∫ φ, (∑ w ∈ S, L w * |φ w|) ∂ν := integral_mono hgsub_int.abs hdom_int fun φ => by simpa using hg.2.2 φ 0
      _ = ∑ w ∈ S, L w * ∫ φ, |φ w| ∂ν := by
          rw [integral_finsetSum S fun w _ => (hM w).1.const_mul (L w)]
          exact Finset.sum_congr rfl fun w _ => integral_const_mul _ _
      _ ≤ ∑ w ∈ S, L w * M := Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hM w).2 (hg.1 w)
      _ = (∑ w ∈ S, L w) * M := (Finset.sum_mul S L M).symm
  -- Conclude `|∫ f ∂ν₁ - ∫ f ∂ν₂| ≤ r^k * (∑ L₀) * (M₁ + M₂) → 0`
  have hle_k : ∀ k : ℕ, |∫ φ, f φ ∂ν₁ - ∫ φ, f φ ∂ν₂| ≤
      r ^ k * ((∑ w ∈ S₀, L₀ w) * (M₁ + M₂)) := fun k => by
    obtain ⟨S, L, g, hg, h1, h2, hsum⟩ := hiter k
    rw [← h1, ← h2]
    have htri : |(∫ φ, g φ ∂ν₁) - (∫ φ, g φ ∂ν₂)| ≤
        |(∫ φ, g φ ∂ν₁) - g 0| + |(∫ φ, g φ ∂ν₂) - g 0| := by
      have := abs_sub_le (∫ φ, g φ ∂ν₁) (g 0) (∫ φ, g φ ∂ν₂)
      rw [abs_sub_comm (g 0)] at this; exact this
    have hb1 := hdiff_zero hM₁ hg
    have hb2 := hdiff_zero hM₂ hg
    calc |(∫ φ, g φ ∂ν₁) - (∫ φ, g φ ∂ν₂)|
        ≤ (∑ w ∈ S, L w) * (M₁ + M₂) := by linarith
      _ ≤ (r ^ k * ∑ w ∈ S₀, L₀ w) * (M₁ + M₂) := mul_le_mul_of_nonneg_right hsum (by linarith)
      _ = r ^ k * ((∑ w ∈ S₀, L₀ w) * (M₁ + M₂)) := by ring
  have hlim : Tendsto (fun k : ℕ => r ^ k * ((∑ w ∈ S₀, L₀ w) * (M₁ + M₂))) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt1).mul_const ((∑ w ∈ S₀, L₀ w) * (M₁ + M₂))
  have hle0 : |∫ φ, f φ ∂ν₁ - ∫ φ, f φ ∂ν₂| ≤ 0 :=
    ge_of_tendsto hlim (Eventually.of_forall hle_k)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

/-- **Unbroken CP Symmetry (`⟨φ_x⟩ = 0` at `θ ∈ {0, π}`, `|μ| β² < m_γ²`):**
every tempered infinite-volume `ℤ²` DLR Gibbs state at `θ = 0` or `θ = π` has vanishing one-point
function `∫ φ x ∂ν = 0` at every site `x ∈ ℤ²`. -/
theorem z2_dlr_gibbs_cp_unbroken {κ m_γ μ β θ : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m_γ)
    (hsub : |μ| * β ^ 2 < m_γ ^ 2) (hθ : θ = 0 ∨ θ = Real.pi)
    {ν : Measure (ℤ × ℤ → ℝ)} (hν : IsZ2CosineDLR κ m_γ μ β θ ν) (x : ℤ × ℤ) :
    ∫ φ, φ x ∂ν = 0 := by
  have _ := hν.isProb
  let flip : (ℤ × ℤ → ℝ) → (ℤ × ℤ → ℝ) := fun φ => -φ
  have hflip_meas : Measurable flip := measurable_pi_lambda _ fun z => (measurable_pi_apply z).neg
  have hW_even : ∀ t : ℝ, siteQuadCosW κ m_γ μ β θ (-t) = siteQuadCosW κ m_γ μ β θ t := fun t => by
    unfold siteQuadCosW cosineSitePot
    rcases hθ with rfl | rfl
    · simp [Real.cos_neg]
    · simp [Real.cos_sub_pi, Real.cos_neg]
  have hZ_even : ∀ h : ℝ, siteTiltZ κ m_γ μ β θ (-h) = siteTiltZ κ m_γ μ β θ h := fun h => by
    unfold siteTiltZ siteTiltWeight
    conv_lhs => rw [← integral_neg_eq_self]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only; rw [hW_even t]; ring_nf
  have hmap_dlr : IsZ2CosineDLR κ m_γ μ β θ (ν.map flip) := by
    refine ⟨Measure.isProbabilityMeasure_map hflip_meas.aemeasurable, ?_, ?_⟩
    · obtain ⟨M, hM_nn, hM⟩ := hν.tempered
      refine ⟨M, hM_nn, fun z => ?_⟩
      have hmeas_abs : AEStronglyMeasurable (fun φ : ℤ × ℤ → ℝ => |φ z|) (ν.map flip) :=
        (continuous_abs.measurable.comp (measurable_pi_apply z)).aestronglyMeasurable
      refine ⟨(integrable_map_measure hmeas_abs hflip_meas.aemeasurable).mpr
        ((hM z).1.congr (Eventually.of_forall fun φ => by simp [flip, abs_neg])), ?_⟩
      rw [integral_map hflip_meas.aemeasurable hmeas_abs]
      simpa [flip, Pi.neg_apply, abs_neg] using (hM z).2
    · intro z S L f hf
      let f_flip : (ℤ × ℤ → ℝ) → ℝ := fun φ => f (-φ)
      have hf_flip : IsFinLipZ2 S L f_flip := ⟨hf.1, hf.2.1, fun φ ψ =>
        (hf.2.2 (-φ) (-ψ)).trans_eq (Finset.sum_congr rfl fun w _ => by
          simp only [Pi.neg_apply, neg_sub_neg, abs_sub_comm])⟩
      have hhb_flip : ∀ φ, z2HeatBathOp κ m_γ μ β θ z f (flip φ) =
          z2HeatBathOp κ m_γ μ β θ z f_flip φ := fun φ => by
        unfold z2HeatBathOp siteTiltExpect siteTiltDensity siteTiltWeight
        have hh : κ * (flip φ (z.1 + 1, z.2) + flip φ (z.1 - 1, z.2) + flip φ (z.1, z.2 + 1) + flip φ (z.1, z.2 - 1)) =
            -(κ * (φ (z.1 + 1, z.2) + φ (z.1 - 1, z.2) + φ (z.1, z.2 + 1) + φ (z.1, z.2 - 1))) := by
          simp only [flip, Pi.neg_apply]; ring
        rw [hh, hZ_even]
        conv_lhs => rw [← integral_neg_eq_self]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        have hupd : Function.update (flip φ) z (-t) = -(Function.update φ z t) := by
          funext w; by_cases hw : w = z <;> simp [flip, hw]
        dsimp only [f_flip]; rw [hupd, hW_even t, neg_mul_neg]
      have hhb_meas : Measurable (z2HeatBathOp κ m_γ μ β θ z f) :=
        measurable_of_isFinLipZ2 (isFinLipZ2_z2HeatBathOp hκ hm hsub z hf)
      rw [integral_map hflip_meas.aemeasurable hhb_meas.aestronglyMeasurable,
        integral_map hflip_meas.aemeasurable (measurable_of_isFinLipZ2 hf).aestronglyMeasurable]
      simp_rw [hhb_flip]
      exact hν.dlr z S L f_flip hf_flip
  have hf_x : IsFinLipZ2 {x} (fun w => if w = x then 1 else 0) (fun φ : ℤ × ℤ → ℝ => φ x) :=
    ⟨fun w => by dsimp only; split_ifs <;> norm_num,
     fun w hw => by dsimp only; rw [if_neg (by simpa using hw)],
     fun φ ψ => by simp⟩
  have heq := z2_unique_dlr_gibbs_state hκ hm hsub hν hmap_dlr hf_x
  rw [integral_map hflip_meas.aemeasurable (measurable_pi_apply x).aestronglyMeasurable] at heq
  have hneg : ∫ φ : ℤ × ℤ → ℝ, flip φ x ∂ν = -(∫ φ : ℤ × ℤ → ℝ, φ x ∂ν) := by
    simp only [flip, Pi.neg_apply, integral_neg]
  linarith

end

end SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D
