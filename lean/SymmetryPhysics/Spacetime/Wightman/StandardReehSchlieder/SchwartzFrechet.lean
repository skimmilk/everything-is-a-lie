/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.PureWightmanSNAGTempering4D
import Mathlib.Analysis.LocallyConvex.Barrelled
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Fréchet Completeness, Barrelledness, Multilinear Joint Continuity, and Translation Tempering on `TestFn4D`

Establishes the functional-analytic properties of the 4D Schwartz space `TestFn4D = 𝓢(Momentum, ℂ)`
needed to derive `n`-point Wightman temperedness directly from single-variable domain continuity:

1. **Fréchet Space Structure (`completeSpace_testFn4D`, `baireSpace_testFn4D`,
   `barrelledSpace_testFn4D`):** Proves sequential completeness of `TestFn4D`, yielding complete
   pseudometrizability, the Baire category property, and barrelledness (`BarrelledSpace ℂ TestFn4D`).
2. **Banach–Steinhaus Joint Continuity for `n`-Linear Maps
   (`joint_seminorm_bound_of_separately_continuous`):** Every separately continuous `n`-linear map
   `M : MultilinearMap ℂ (fun _ : Fin n => TestFn4D) H` into a normed space `H` is bounded by
   `C * ∏ k, (s.sup p) (f k)` and hence jointly continuous.
3. **Translation Continuity and Polynomial Seminorm Growth (`seminorm_poincareTrans_le`,
   `continuous_poincareTrans_testFn`, `continuous_conjTestFn`):** Proves explicit polynomial
   seminorm growth and local Lipschitz continuity in every seminorm for
   `a ↦ poincareTestAct (poincareTrans a) f`, together with continuity of `conjTestFn`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.Wightman
open Filter Topology Metric
open scoped Uniformity

noncomputable section

/-! ### Section 1: Fréchet Completeness, Baire Property, and Barrelledness of `TestFn4D` -/

private lemma schwartz_cauchySeq_seminorm {u : ℕ → TestFn4D} (hu : CauchySeq u) (k n : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ N, SchwartzMap.seminorm ℂ k n (u p - u q) < ε := by
  have hmem : {f : TestFn4D | SchwartzMap.seminorm ℂ k n f < ε} ∈ 𝓝 (0 : TestFn4D) :=
    (isOpen_lt ((schwartz_withSeminorms ℂ Momentum ℂ).continuous_seminorm (k, n)) continuous_const).mem_nhds
      (by simpa only [Set.mem_ofPred_eq, map_zero] using hε)
  have hu' : ∀ V ∈ 𝓤 TestFn4D, ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ N, (u p, u q) ∈ V :=
    cauchySeq_iff.mp hu
  have hV : {pq : TestFn4D × TestFn4D | pq.2 - pq.1 ∈ {f : TestFn4D | SchwartzMap.seminorm ℂ k n f < ε}} ∈
      𝓤 TestFn4D := by
    rw [uniformity_eq_comap_nhds_zero]
    exact Filter.preimage_mem_comap hmem
  obtain ⟨N, hN⟩ := hu' _ hV
  exact ⟨N, fun p hp q hq => by
    have h := hN q hq p hp
    simpa only [Set.mem_ofPred_eq] using h⟩

private lemma iteratedFDeriv_sub_schwartz (f g : TestFn4D) (n : ℕ) (x : Momentum) :
    iteratedFDeriv ℝ n (⇑(f - g)) x = iteratedFDeriv ℝ n (⇑f) x - iteratedFDeriv ℝ n (⇑g) x :=
  iteratedFDeriv_sub_apply (f.smooth n).contDiffAt (g.smooth n).contDiffAt

private lemma norm_iteratedFDeriv_sub_le_seminorm (f g : TestFn4D) (k n : ℕ) (x : Momentum) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (⇑f) x - iteratedFDeriv ℝ n (⇑g) x‖ ≤
      SchwartzMap.seminorm ℂ k n (f - g) := by
  rw [← iteratedFDeriv_sub_schwartz f g n x]
  exact SchwartzMap.le_seminorm ℂ k n (f - g) x

/-- `TestFn4D = 𝓢(Momentum, ℂ)` is a complete uniform space (a Fréchet space). -/
theorem completeSpace_testFn4D : CompleteSpace TestFn4D := by
  have hcg : (𝓤 TestFn4D).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  refine UniformSpace.complete_of_cauchySeq_tendsto fun u hu => ?_
  have huc : ∀ n : ℕ,
      ∃ g : Momentum → ContinuousMultilinearMap ℝ (fun _ : Fin n => Momentum) ℂ,
        TendstoUniformly (fun p => iteratedFDeriv ℝ n (⇑(u p))) g atTop := fun n => by
    have hcs : UniformCauchySeqOn (fun p => iteratedFDeriv ℝ n (⇑(u p))) atTop Set.univ := by
      rw [Metric.uniformCauchySeqOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := schwartz_cauchySeq_seminorm hu 0 n hε
      refine ⟨N, fun p hp q hq x _ => ?_⟩
      rw [dist_eq_norm]
      have h1 := norm_iteratedFDeriv_sub_le_seminorm (u p) (u q) 0 n x
      simpa only [pow_zero, one_mul] using h1.trans_lt (hN p hp q hq)
    have hpt : ∀ x : Momentum, ∃ y, Tendsto (fun p => iteratedFDeriv ℝ n (⇑(u p)) x) atTop (𝓝 y) :=
      fun x => cauchySeq_tendsto_of_complete (hcs.cauchySeq (Set.mem_univ x))
    choose g hg using hpt
    refine ⟨g, ?_⟩
    rw [← tendstoUniformlyOn_univ]
    exact hcs.tendstoUniformlyOn_of_tendsto fun x _ => hg x
  choose g hg using huc
  let f₀ : Momentum → ℂ := fun x => g 0 x Fin.elim0
  have hderiv_step : ∀ n : ℕ, ∀ x : Momentum,
      HasFDerivAt (g n)
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => Momentum) ℂ (g (n + 1) x)) x := by
    intro n x
    let e := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => Momentum) ℂ
    have htu : TendstoUniformly (fun p y => e (iteratedFDeriv ℝ (n + 1) (⇑(u p)) y))
        (fun y => e (g (n + 1) y)) atTop :=
      e.isometry.uniformContinuous.comp_tendstoUniformly (hg (n + 1))
    refine hasFDerivAt_of_tendstoUniformly htu (fun p y => ?_) (fun y => (hg n).tendsto_at y) x
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ n (⇑(u p))) y :=
      ((u p).smooth (n + 1)).differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self n) y
    have heq : fderiv ℝ (iteratedFDeriv ℝ n (⇑(u p))) y = e (iteratedFDeriv ℝ (n + 1) (⇑(u p)) y) := by
      have h := congr_fun (iteratedFDeriv_succ_eq_comp_left (𝕜 := ℝ) (f := (u p : Momentum → ℂ)) (n := n)) y
      dsimp only [Function.comp_apply] at h
      rw [h]
      exact (e.apply_symm_apply _).symm
    rw [← heq]
    exact hdiff.hasFDerivAt
  have hiter_eq : ∀ n : ℕ, iteratedFDeriv ℝ n f₀ = g n := by
    intro n
    induction n with
    | zero =>
      ext x v
      simp [f₀, iteratedFDeriv_zero_apply, Subsingleton.elim v Fin.elim0]
    | succ n ih =>
      ext x v
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih, (hderiv_step n x).fderiv]
      simp
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) f₀ := by
    refine contDiff_of_differentiable_iteratedFDeriv fun n _ => ?_
    rw [hiter_eq n]
    exact fun x => (hderiv_step n x).differentiableAt
  have htail : ∀ (k n : ℕ) {ε : ℝ}, 0 < ε →
      ∃ N : ℕ, ∀ p ≥ N, ∀ x : Momentum,
        ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (⇑(u p)) x - iteratedFDeriv ℝ n f₀ x‖ ≤ ε := by
    intro k n ε hε
    obtain ⟨N, hN⟩ := schwartz_cauchySeq_seminorm hu k n hε
    refine ⟨N, fun p hp x => ?_⟩
    have htend : Tendsto (fun q => ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (⇑(u p)) x - iteratedFDeriv ℝ n (⇑(u q)) x‖)
        atTop (𝓝 (‖x‖ ^ k * ‖iteratedFDeriv ℝ n (⇑(u p)) x - iteratedFDeriv ℝ n f₀ x‖)) := by
      rw [hiter_eq n]
      exact (continuous_const.mul (continuous_const.sub continuous_id).norm).continuousAt.tendsto.comp
        ((hg n).tendsto_at x)
    exact le_of_tendsto htend (Filter.eventually_atTop.mpr ⟨N, fun q hq =>
      (norm_iteratedFDeriv_sub_le_seminorm (u p) (u q) k n x).trans (hN p hp q hq).le⟩)
  let f : TestFn4D :=
    { toFun := f₀
      smooth' := hsmooth
      decay' := fun k n => by
        obtain ⟨N, hN⟩ := htail k n zero_lt_one
        refine ⟨SchwartzMap.seminorm ℂ k n (u N) + 1, fun x => ?_⟩
        have htri : ‖iteratedFDeriv ℝ n f₀ x‖ ≤
            ‖iteratedFDeriv ℝ n (⇑(u N)) x‖ + ‖iteratedFDeriv ℝ n (⇑(u N)) x - iteratedFDeriv ℝ n f₀ x‖ := by
          have := norm_sub_le (iteratedFDeriv ℝ n (⇑(u N)) x)
            (iteratedFDeriv ℝ n (⇑(u N)) x - iteratedFDeriv ℝ n f₀ x)
          simpa using this
        calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ n f₀ x‖
            ≤ ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (⇑(u N)) x‖ +
              ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (⇑(u N)) x - iteratedFDeriv ℝ n f₀ x‖ := by
              rw [← mul_add]; exact mul_le_mul_of_nonneg_left htri (pow_nonneg (norm_nonneg x) k)
          _ ≤ SchwartzMap.seminorm ℂ k n (u N) + 1 :=
              add_le_add (SchwartzMap.le_seminorm ℂ k n (u N) x) (hN N le_rfl x) }
  refine ⟨f, ?_⟩
  rw [(schwartz_withSeminorms ℂ Momentum ℂ).tendsto_nhds_atTop u f]
  intro kn ε hε
  obtain ⟨N, hN⟩ := htail kn.1 kn.2 (half_pos hε)
  refine ⟨N, fun p hp => ?_⟩
  have hle : SchwartzMap.seminorm ℂ kn.1 kn.2 (u p - f) ≤ ε / 2 :=
    SchwartzMap.seminorm_le_bound ℂ kn.1 kn.2 (u p - f) (half_pos hε).le fun x => by
      rw [iteratedFDeriv_sub_schwartz (u p) f kn.2 x]
      exact hN p hp x
  exact hle.trans_lt (half_lt_self hε)

/-- `TestFn4D` is a Baire space (complete pseudometrizable TVS). -/
theorem baireSpace_testFn4D : BaireSpace TestFn4D := by
  have : CompleteSpace TestFn4D := completeSpace_testFn4D
  have : (𝓤 TestFn4D).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  have : TopologicalSpace.IsCompletelyPseudoMetrizableSpace TestFn4D :=
    TopologicalSpace.IsCompletelyPseudoMetrizableSpace.of_completeSpace_pseudometrizable
  exact BaireSpace.of_completelyPseudoMetrizable

/-- `TestFn4D` is a barrelled space over `ℂ`. -/
theorem barrelledSpace_testFn4D : BarrelledSpace ℂ TestFn4D := by
  have : BaireSpace TestFn4D := baireSpace_testFn4D
  exact BaireSpace.instBarrelledSpace

/-! ### Section 2: Joint Continuity and Seminorm Bounds for Separately Continuous Multilinear Maps -/

private lemma continuous_schwartz_finset_sup (s : Finset (ℕ × ℕ)) :
    Continuous (⇑(s.sup (schwartzSeminormFamily ℂ Momentum ℂ))) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty]
    change Continuous fun _ : TestFn4D => (0 : ℝ)
    exact continuous_const
  | insert a s _ ih =>
    rw [Finset.sup_insert]
    have hfun : (⇑(schwartzSeminormFamily ℂ Momentum ℂ a ⊔ s.sup (schwartzSeminormFamily ℂ Momentum ℂ))) =
        fun f => max (schwartzSeminormFamily ℂ Momentum ℂ a f)
          (s.sup (schwartzSeminormFamily ℂ Momentum ℂ) f) :=
      funext fun f => Seminorm.sup_apply _ _ f
    rw [hfun]
    exact ((schwartz_withSeminorms ℂ Momentum ℂ).continuous_seminorm a).max ih

private lemma fin_sum_sub_telescope {V : Type*} [AddCommGroup V] :
    ∀ {n : ℕ} (v : Fin (n + 1) → V),
      ∑ j : Fin n, (v j.succ - v j.castSucc) = v (Fin.last n) - v 0
  | 0, v => by simp
  | n + 1, v => by
    rw [Fin.sum_univ_castSucc]
    simp_rw [← Fin.castSucc_succ]
    rw [fin_sum_sub_telescope (fun j : Fin (n + 1) => v j.castSucc)]
    simp only [Fin.castSucc_zero, Fin.succ_last]
    abel

private lemma update_cons_succ {α : Type*} {n : ℕ} (x : α) (y : Fin n → α) (j : Fin n) (a : α) :
    Function.update (Fin.cons x y : Fin (n + 1) → α) j.succ a = Fin.cons x (Function.update y j a) := by
  funext k
  refine Fin.cases ?_ (fun i => ?_) k
  · simp [Function.update_of_ne (Fin.succ_ne_zero j).symm]
  · by_cases hi : i = j
    · subst hi; simp
    · simp [Function.update_of_ne hi, Function.update_of_ne ((Fin.succ_injective n).ne hi)]

private lemma multilinear_seminorm_bound_of_continuousAt_zero {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {n : ℕ} (M : MultilinearMap ℂ (fun _ : Fin n => TestFn4D) H)
    (h0 : ContinuousAt M 0) :
    ∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
      ∀ f : Fin n → TestFn4D,
        ‖M f‖ ≤ C * ∏ k : Fin n, (s.sup (schwartzSeminormFamily ℂ Momentum ℂ)) (f k) := by
  cases n with
  | zero =>
    exact ⟨∅, ‖M Fin.elim0‖, norm_nonneg _, fun f => by rw [Subsingleton.elim f Fin.elim0]; simp⟩
  | succ m =>
    have hM0 : M 0 = 0 := M.map_coord_zero (0 : Fin (m + 1)) rfl
    have hnhds : M ⁻¹' Metric.ball 0 1 ∈ 𝓝 (0 : Fin (m + 1) → TestFn4D) :=
      h0.preimage_mem_nhds (by rw [hM0]; exact Metric.ball_mem_nhds 0 zero_lt_one)
    rw [nhds_pi, Filter.mem_pi'] at hnhds
    obtain ⟨I, U, hU_nhds, hU_sub⟩ := hnhds
    have hball : ∀ k : Fin (m + 1), ∃ (sk : Finset (ℕ × ℕ)) (rk : ℝ), 0 < rk ∧
        (sk.sup (schwartzSeminormFamily ℂ Momentum ℂ)).ball 0 rk ⊆ U k := fun k => by
      have h := ((schwartz_withSeminorms ℂ Momentum ℂ).hasBasis_zero_ball.mem_iff).mp (hU_nhds k)
      rcases h with ⟨⟨sk, rk⟩, hrk, hsub⟩
      exact ⟨sk, rk, hrk, hsub⟩
    choose sk rk hrk hsub using hball
    let s : Finset (ℕ × ℕ) := Finset.univ.biUnion sk
    let r : ℝ := Finset.univ.inf' ⟨0, Finset.mem_univ 0⟩ rk
    have hr : 0 < r := (Finset.lt_inf'_iff _).mpr fun k _ => hrk k
    let q : Seminorm ℂ TestFn4D := s.sup (schwartzSeminormFamily ℂ Momentum ℂ)
    have hunit : ∀ f : Fin (m + 1) → TestFn4D, (∀ k, q (f k) < r) → ‖M f‖ < 1 := fun f hf => by
      have hmem : f ∈ (I : Set (Fin (m + 1))).pi U := fun k _ => hsub k <| by
        rw [Seminorm.mem_ball_zero]
        have hle : (sk k).sup (schwartzSeminormFamily ℂ Momentum ℂ) ≤ q :=
          Finset.sup_mono (Finset.subset_biUnion_of_mem sk (Finset.mem_univ k))
        exact (hle (f k)).trans_lt ((hf k).trans_le (Finset.inf'_le rk (Finset.mem_univ k)))
      simpa [Metric.mem_ball, dist_zero_right] using hU_sub hmem
    refine ⟨s, (2 / r) ^ (m + 1), by positivity, fun f => ?_⟩
    have hδ : ∀ δ : ℝ, 0 < δ → ‖M f‖ ≤ (2 / r) ^ (m + 1) * ∏ k : Fin (m + 1), (q (f k) + δ) := by
      intro δ hδ
      let c : Fin (m + 1) → ℝ := fun k => (r / 2) / (q (f k) + δ)
      have hc_pos (k : Fin (m + 1)) : 0 < c k := by
        have hq : 0 ≤ q (f k) := apply_nonneg q (f k)
        dsimp only [c]; positivity
      let g : Fin (m + 1) → TestFn4D := fun k => ((c k : ℝ) : ℂ) • f k
      have hg_lt (k : Fin (m + 1)) : q (g k) < r := by
        dsimp only [g]
        rw [map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg (hc_pos k).le]
        have hq : 0 ≤ q (f k) := apply_nonneg q (f k)
        have h1 : c k * q (f k) ≤ r / 2 := by
          dsimp only [c]
          rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          nlinarith
        linarith
      have hMg : ‖M g‖ < 1 := hunit g hg_lt
      have hscale : M g = (∏ k : Fin (m + 1), ((c k : ℝ) : ℂ)) • M f := M.map_smul_univ _ f
      rw [hscale, norm_smul, norm_prod] at hMg
      have hprod_norm : (∏ k : Fin (m + 1), ‖((c k : ℝ) : ℂ)‖) =
          (r / 2) ^ (m + 1) / ∏ k : Fin (m + 1), (q (f k) + δ) := by
        simp_rw [Complex.norm_real, Real.norm_of_nonneg (hc_pos _).le, c, Finset.prod_div_distrib,
          Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow]
      rw [hprod_norm] at hMg
      have hden_pos : 0 < ∏ k : Fin (m + 1), (q (f k) + δ) :=
        Finset.prod_pos fun k _ => by linarith [apply_nonneg q (f k)]
      have hnum_pos : 0 < (r / 2) ^ (m + 1) := by positivity
      have hle1 : (r / 2) ^ (m + 1) * ‖M f‖ ≤ ∏ k : Fin (m + 1), (q (f k) + δ) := by
        have hlt := hMg.le
        rw [div_mul_eq_mul_div, div_le_one hden_pos] at hlt
        exact hlt
      calc ‖M f‖ = ((r / 2) ^ (m + 1))⁻¹ * ((r / 2) ^ (m + 1) * ‖M f‖) := by
              rw [inv_mul_cancel_left₀ hnum_pos.ne']
        _ ≤ ((r / 2) ^ (m + 1))⁻¹ * ∏ k : Fin (m + 1), (q (f k) + δ) :=
              mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr hnum_pos.le)
        _ = (2 / r) ^ (m + 1) * ∏ k : Fin (m + 1), (q (f k) + δ) := by
              rw [← inv_pow, inv_div]
    have htend : Tendsto (fun t : ℝ => (2 / r) ^ (m + 1) * ∏ k : Fin (m + 1), (q (f k) + t))
        (𝓝[>] (0 : ℝ)) (𝓝 ((2 / r) ^ (m + 1) * ∏ k : Fin (m + 1), q (f k))) := by
      have hc : Continuous fun t : ℝ => (2 / r) ^ (m + 1) * ∏ k : Fin (m + 1), (q (f k) + t) :=
        continuous_const.mul (continuous_finsetProd _ fun k _ => continuous_const.add continuous_id)
      simpa only [add_zero] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin fun δ (hδ' : 0 < δ) => hδ δ hδ')

private lemma continuous_of_multilinear_seminorm_bound {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {n : ℕ} (M : MultilinearMap ℂ (fun _ : Fin n => TestFn4D) H)
    {s : Finset (ℕ × ℕ)} {C : ℝ}
    (hbd : ∀ f : Fin n → TestFn4D,
      ‖M f‖ ≤ C * ∏ k : Fin n, (s.sup (schwartzSeminormFamily ℂ Momentum ℂ)) (f k)) :
    Continuous M := by
  let q : Seminorm ℂ TestFn4D := s.sup (schwartzSeminormFamily ℂ Momentum ℂ)
  have hq_cont : Continuous q := continuous_schwartz_finset_sup s
  rw [continuous_iff_continuousAt]
  intro f₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  let step : Fin (n + 1) → (Fin n → TestFn4D) → (Fin n → TestFn4D) := fun j f k =>
    if k.val < j.val then f k else f₀ k
  have htele : ∀ f : Fin n → TestFn4D,
      M f - M f₀ = ∑ j : Fin n, M (Function.update (step j.castSucc f) j (f j - f₀ j)) := fun f => by
    have hdiff : ∀ j : Fin n,
        M (step j.succ f) - M (step j.castSucc f) =
          M (Function.update (step j.castSucc f) j (f j - f₀ j)) := fun j => by
      have h1 : step j.succ f = Function.update (step j.castSucc f) j (f j) := by
        funext k; dsimp only [step]
        by_cases hk : k = j
        · subst hk; simp
        · simp only [Function.update_of_ne hk, Fin.val_succ, Fin.val_castSucc]
          have hlt : k.val < j.val + 1 ↔ k.val < j.val := by
            have hne : k.val ≠ j.val := fun h => hk (Fin.ext h)
            omega
          simp [hlt]
      have h2 : step j.castSucc f = Function.update (step j.castSucc f) j (f₀ j) := by
        funext k; dsimp only [step]
        by_cases hk : k = j
        · subst hk; simp
        · simp [Function.update_of_ne hk]
      calc M (step j.succ f) - M (step j.castSucc f)
          = M (Function.update (step j.castSucc f) j (f j)) -
            M (Function.update (step j.castSucc f) j (f₀ j)) := by
              congr 1
              · rw [h1]
              · rw [← h2]
        _ = M (Function.update (step j.castSucc f) j (f j - f₀ j)) := (M.map_update_sub _ _ _ _).symm
    have hsum : ∑ j : Fin n, (M (step j.succ f) - M (step j.castSucc f)) =
        M (step (Fin.last n) f) - M (step 0 f) := fin_sum_sub_telescope (fun j => M (step j f))
    have hlast : step (Fin.last n) f = f := funext fun k => by simp [step, k.isLt]
    have hzero : step 0 f = f₀ := funext fun k => by simp [step]
    calc M f - M f₀ = M (step (Fin.last n) f) - M (step 0 f) := by rw [hlast, hzero]
      _ = ∑ j : Fin n, (M (step j.succ f) - M (step j.castSucc f)) := hsum.symm
      _ = ∑ j : Fin n, M (Function.update (step j.castSucc f) j (f j - f₀ j)) :=
          Finset.sum_congr rfl fun j _ => hdiff j
  let B : (Fin n → TestFn4D) → ℝ := fun f =>
    ∑ j : Fin n, C * ∏ k : Fin n, q (Function.update (step j.castSucc f) j (f j - f₀ j) k)
  have hB_cont : Continuous B := by
    refine continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_finsetProd _ fun k _ => ?_)
    by_cases hkj : k = j
    · subst hkj
      simp only [Function.update_self]
      exact hq_cont.comp ((continuous_apply k).sub continuous_const)
    · simp only [Function.update_of_ne hkj, step]
      split_ifs
      · exact hq_cont.comp (continuous_apply k)
      · exact continuous_const
  have hB0 : B f₀ = 0 := by
    dsimp only [B]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h0 : q (Function.update (step j.castSucc f₀) j (f₀ j - f₀ j) j) = 0 := by
      simp [map_zero]
    rw [Finset.prod_eq_zero (Finset.mem_univ j) h0, mul_zero]
  filter_upwards [(isOpen_lt hB_cont continuous_const).mem_nhds (show B f₀ < ε by rw [hB0]; exact hε)] with f hf
  rw [dist_eq_norm, htele f]
  exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hbd _)).trans_lt hf

/-- **Banach–Steinhaus Joint Continuity for `n`-Linear Maps on `(TestFn4D)^n`:**
Every separately continuous `n`-linear map `M : MultilinearMap ℂ (fun _ : Fin n => TestFn4D) H`
into a normed space `H` satisfies an explicit multilinear Schwartz seminorm bound and is jointly
continuous on `Fin n → TestFn4D`. -/
theorem joint_seminorm_bound_of_separately_continuous {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] :
    ∀ {n : ℕ} (M : MultilinearMap ℂ (fun _ : Fin n => TestFn4D) H),
      (∀ (k : Fin n) (f : Fin n → TestFn4D), Continuous fun g : TestFn4D => M (Function.update f k g)) →
      (∃ (s : Finset (ℕ × ℕ)) (C : ℝ), 0 ≤ C ∧
        ∀ f : Fin n → TestFn4D,
          ‖M f‖ ≤ C * ∏ k : Fin n, (s.sup (schwartzSeminormFamily ℂ Momentum ℂ)) (f k)) ∧
      Continuous M
  | 0, M, _ =>
    ⟨⟨∅, ‖M Fin.elim0‖, norm_nonneg _, fun f => by rw [Subsingleton.elim f Fin.elim0]; simp⟩,
     continuous_of_discreteTopology⟩
  | n + 1, M, hsep => by
    have : BarrelledSpace ℂ TestFn4D := barrelledSpace_testFn4D
    have hcont0 : ContinuousAt M 0 := by
      refine tendsto_of_seq_tendsto fun u hu => ?_
      have hM0 : M 0 = 0 := M.map_coord_zero 0 rfl
      rw [hM0, tendsto_zero_iff_norm_tendsto_zero]
      have hx_tend : Tendsto (fun m => u m 0) atTop (𝓝 0) :=
        (continuous_apply (0 : Fin (n + 1))).continuousAt.tendsto.comp hu
      have hy_tend : Tendsto (fun m => fun k : Fin n => u m k.succ) atTop (𝓝 0) :=
        tendsto_pi_nhds.mpr fun k => (continuous_apply k.succ).continuousAt.tendsto.comp hu
      let T : ℕ → (TestFn4D →L[ℂ] H) := fun m =>
        { toFun := fun x => M (Fin.cons x (fun k : Fin n => u m k.succ))
          map_add' := fun x₁ x₂ => by
            have h := M.map_update_add (Fin.cons 0 (fun k => u m k.succ)) 0 x₁ x₂
            simpa only [Fin.update_cons_zero] using h
          map_smul' := fun c x => by
            have h := M.map_update_smul (Fin.cons 0 (fun k => u m k.succ)) 0 c x
            simpa only [Fin.update_cons_zero, RingHom.id_apply] using h
          cont := by
            have h := hsep 0 (Fin.cons 0 (fun k => u m k.succ))
            simpa only [Fin.update_cons_zero] using h }
      have hpt_bdd : ∀ (k : Fin 1) (x : TestFn4D), BddAbove (Set.range fun m => normSeminorm ℂ H (T m x)) := by
        intro _ x
        let Mx : MultilinearMap ℂ (fun _ : Fin n => TestFn4D) H :=
          { toFun := fun y => M (Fin.cons x y)
            map_update_add' := fun {hdec} y j a b => by
              cases Subsingleton.elim hdec (instDecidableEqFin n)
              have h := M.map_update_add (Fin.cons x y) j.succ a b
              simpa only [update_cons_succ] using h
            map_update_smul' := fun {hdec} y j c a => by
              cases Subsingleton.elim hdec (instDecidableEqFin n)
              have h := M.map_update_smul (Fin.cons x y) j.succ c a
              simpa only [update_cons_succ] using h }
        have hMx_sep : ∀ (j : Fin n) (y : Fin n → TestFn4D),
            Continuous fun g : TestFn4D => Mx (Function.update y j g) := fun j y => by
          have h := hsep j.succ (Fin.cons x y)
          simpa only [Mx, MultilinearMap.coe_mk, update_cons_succ] using h
        have hMx_cont : Continuous Mx := (joint_seminorm_bound_of_separately_continuous Mx hMx_sep).2
        have hconv : Tendsto (fun m => ‖T m x‖) atTop (𝓝 ‖Mx 0‖) :=
          (continuous_norm.comp hMx_cont).continuousAt.tendsto.comp hy_tend
        exact hconv.bddAbove_range
      have hequi := (norm_withSeminorms ℂ H).banach_steinhaus (𝓕 := T) hpt_bdd
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hU : ∃ U ∈ 𝓝 (0 : TestFn4D), ∀ m : ℕ, ∀ x ∈ U, ‖T m x‖ < ε := by
        have h1 := Metric.equicontinuousAt_iff_right.mp (hequi.equicontinuous 0) ε hε
        rcases Filter.eventually_iff_exists_mem.mp h1 with ⟨U, hU_mem, hU_bd⟩
        refine ⟨U, hU_mem, fun m x hx => ?_⟩
        have hT0 : T m 0 = 0 := map_zero (T m)
        simpa [dist_eq_norm, hT0] using hU_bd x hx m
      obtain ⟨U, hU_mem, hU_bd⟩ := hU
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hx_tend.eventually hU_mem)
      refine ⟨N, fun m hm => ?_⟩
      have hu_eq : Fin.cons (u m 0) (fun k : Fin n => u m k.succ) = u m := Fin.cons_self_tail (u m)
      have hnorm_lt : ‖M (u m)‖ < ε := by
        rw [← hu_eq]
        exact hU_bd m (u m 0) (hN m hm)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
      exact hnorm_lt
    obtain ⟨s, C, hC, hbd⟩ := multilinear_seminorm_bound_of_continuousAt_zero M hcont0
    exact ⟨⟨s, C, hC, hbd⟩, continuous_of_multilinear_seminorm_bound M hbd⟩

/-! ### Section 3: Translation Continuity, Polynomial Growth, and Complex Conjugation on `TestFn4D` -/

private lemma iteratedFDeriv_poincareTrans (a : Momentum) (f : TestFn4D) (m : ℕ) (x : Momentum) :
    iteratedFDeriv ℝ m (⇑(poincareTestAct (poincareTrans a) f)) x =
      iteratedFDeriv ℝ m (⇑f) (x - a) := by
  have heq : (⇑(poincareTestAct (poincareTrans a) f) : Momentum → ℂ) = fun y => f (y + (-a)) := by
    ext y; simp [poincareTestAct_apply, poincareTrans, sl2Act_one, sub_eq_add_neg]
  rw [heq, iteratedFDeriv_comp_add_right (f := ⇑f) m (-a) x, ← sub_eq_add_neg]

private lemma norm_add_pow_le_two_pow (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (k : ℕ) :
    (u + v) ^ k ≤ (2 : ℝ) ^ k * (u ^ k + v ^ k) := by
  have hmax : u + v ≤ 2 * max u v := by linarith [le_max_left u v, le_max_right u v]
  have hp := (pow_le_pow_left₀ (by linarith) hmax k).trans_eq (mul_pow 2 (max u v) k)
  rcases le_total u v with h | h
  · rw [max_eq_right h] at hp
    exact hp.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (pow_nonneg hu k)) (by positivity))
  · rw [max_eq_left h] at hp
    exact hp.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (pow_nonneg hv k)) (by positivity))

/-- Polynomial Schwartz seminorm growth of spacetime translation `poincareTestAct (poincareTrans a)`. -/
theorem seminorm_poincareTrans_le (k m : ℕ) (a : Momentum) (f : TestFn4D) :
    SchwartzMap.seminorm ℂ k m (poincareTestAct (poincareTrans a) f) ≤
      (2 : ℝ) ^ k * (SchwartzMap.seminorm ℂ k m f + ‖a‖ ^ k * SchwartzMap.seminorm ℂ 0 m f) := by
  refine SchwartzMap.seminorm_le_bound ℂ k m _ (by positivity) fun x => ?_
  rw [iteratedFDeriv_poincareTrans]
  have hx : ‖x‖ ^ k ≤ (2 : ℝ) ^ k * (‖x - a‖ ^ k + ‖a‖ ^ k) := by
    have htri : ‖x‖ ≤ ‖x - a‖ + ‖a‖ := by simpa [sub_add_cancel] using norm_add_le (x - a) a
    exact (pow_le_pow_left₀ (norm_nonneg x) htri k).trans
      (norm_add_pow_le_two_pow ‖x - a‖ ‖a‖ (norm_nonneg _) (norm_nonneg _) k)
  calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (⇑f) (x - a)‖
      ≤ ((2 : ℝ) ^ k * (‖x - a‖ ^ k + ‖a‖ ^ k)) * ‖iteratedFDeriv ℝ m (⇑f) (x - a)‖ :=
        mul_le_mul_of_nonneg_right hx (norm_nonneg _)
    _ = (2 : ℝ) ^ k * (‖x - a‖ ^ k * ‖iteratedFDeriv ℝ m (⇑f) (x - a)‖ +
          ‖a‖ ^ k * (‖x - a‖ ^ 0 * ‖iteratedFDeriv ℝ m (⇑f) (x - a)‖)) := by simp; ring
    _ ≤ (2 : ℝ) ^ k * (SchwartzMap.seminorm ℂ k m f + ‖a‖ ^ k * SchwartzMap.seminorm ℂ 0 m f) :=
        mul_le_mul_of_nonneg_left (add_le_add (SchwartzMap.le_seminorm ℂ k m f (x - a))
          (mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℂ 0 m f (x - a)) (pow_nonneg (norm_nonneg a) k)))
          (by positivity)

/-- Continuity of spacetime translation `a ↦ poincareTestAct (poincareTrans a) f` into `TestFn4D`. -/
theorem continuous_poincareTrans_testFn (f : TestFn4D) :
    Continuous fun a : Momentum => poincareTestAct (poincareTrans a) f := by
  rw [continuous_iff_continuousAt]
  intro a₀
  rw [ContinuousAt, (schwartz_withSeminorms ℂ Momentum ℂ).tendsto_nhds
    (fun a : Momentum => poincareTestAct (poincareTrans a) f) (poincareTestAct (poincareTrans a₀) f)]
  intro ⟨k, m⟩ ε hε
  let B : ℝ := (2 : ℝ) ^ k * (SchwartzMap.seminorm ℂ k (m + 1) f +
    (‖a₀‖ + 1) ^ k * SchwartzMap.seminorm ℂ 0 (m + 1) f)
  have hB_nn : 0 ≤ B := by positivity
  let δ : ℝ := min 1 (ε / (B + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds a₀ hδ) fun a ha => ?_
  have hda : ‖a - a₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using ha
  have hda1 : ‖a - a₀‖ ≤ 1 := hda.le.trans (min_le_left _ _)
  have hsem : SchwartzMap.seminorm ℂ k m
      (poincareTestAct (poincareTrans a) f - poincareTestAct (poincareTrans a₀) f) ≤ B * ‖a - a₀‖ := by
    refine SchwartzMap.seminorm_le_bound ℂ k m _ (mul_nonneg hB_nn (norm_nonneg _)) fun x => ?_
    rw [iteratedFDeriv_sub_schwartz, iteratedFDeriv_poincareTrans, iteratedFDeriv_poincareTrans]
    by_cases hxk : ‖x‖ ^ k = 0
    · rw [hxk, zero_mul]; exact mul_nonneg hB_nn (norm_nonneg _)
    · have hxk_pos : 0 < ‖x‖ ^ k := lt_of_le_of_ne (pow_nonneg (norm_nonneg x) k) (Ne.symm hxk)
      have hdiff : ∀ y ∈ segment ℝ (x - a₀) (x - a), DifferentiableAt ℝ (iteratedFDeriv ℝ m (⇑f)) y :=
        fun y _ => (f.smooth (m + 1)).differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self m) y
      have hbound : ∀ y ∈ segment ℝ (x - a₀) (x - a), ‖fderiv ℝ (iteratedFDeriv ℝ m (⇑f)) y‖ ≤ B / ‖x‖ ^ k := by
        intro y hy
        rw [le_div_iff₀ hxk_pos, mul_comm, norm_fderiv_iteratedFDeriv]
        rcases hy with ⟨s, t, hs, ht, hst, rfl⟩
        set y₀ : Momentum := s • (x - a₀) + t • (x - a)
        have hx_eq : x = y₀ + (a₀ + t • (a - a₀)) := by
          dsimp only [y₀]
          have h1 : s • (x - a₀) + t • (x - a) = (s + t) • x - (s + t) • a₀ - t • (a - a₀) := by
            simp only [smul_sub, add_smul]; abel
          rw [h1, hst, one_smul, one_smul]; abel
        have hnx : ‖x‖ ≤ ‖y₀‖ + (‖a₀‖ + 1) := by
          have ht1 : t ≤ 1 := by linarith
          have h2 : ‖a₀ + t • (a - a₀)‖ ≤ ‖a₀‖ + 1 := by
            calc ‖a₀ + t • (a - a₀)‖ ≤ ‖a₀‖ + ‖t • (a - a₀)‖ := norm_add_le _ _
              _ = ‖a₀‖ + t * ‖a - a₀‖ := by rw [norm_smul, Real.norm_of_nonneg ht]
              _ ≤ ‖a₀‖ + 1 := by nlinarith [norm_nonneg (a - a₀)]
          calc ‖x‖ = ‖y₀ + (a₀ + t • (a - a₀))‖ := by rw [hx_eq]
            _ ≤ ‖y₀‖ + ‖a₀ + t • (a - a₀)‖ := norm_add_le _ _
            _ ≤ ‖y₀‖ + (‖a₀‖ + 1) := by linarith
        have hpow : ‖x‖ ^ k ≤ (2 : ℝ) ^ k * (‖y₀‖ ^ k + (‖a₀‖ + 1) ^ k) :=
          (pow_le_pow_left₀ (norm_nonneg x) hnx k).trans
            (norm_add_pow_le_two_pow ‖y₀‖ (‖a₀‖ + 1) (norm_nonneg _) (by positivity) k)
        calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ (m + 1) (⇑f) y₀‖
            ≤ ((2 : ℝ) ^ k * (‖y₀‖ ^ k + (‖a₀‖ + 1) ^ k)) * ‖iteratedFDeriv ℝ (m + 1) (⇑f) y₀‖ :=
              mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
          _ = (2 : ℝ) ^ k * (‖y₀‖ ^ k * ‖iteratedFDeriv ℝ (m + 1) (⇑f) y₀‖ +
                (‖a₀‖ + 1) ^ k * (‖y₀‖ ^ 0 * ‖iteratedFDeriv ℝ (m + 1) (⇑f) y₀‖)) := by simp; ring
          _ ≤ B := mul_le_mul_of_nonneg_left
              (add_le_add (SchwartzMap.le_seminorm ℂ k (m + 1) f y₀)
                (mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℂ 0 (m + 1) f y₀) (by positivity)))
              (by positivity)
      have hmvt := (convex_segment (x - a₀) (x - a)).norm_image_sub_le_of_norm_fderiv_le hdiff hbound
        (left_mem_segment ℝ (x - a₀) (x - a)) (right_mem_segment ℝ (x - a₀) (x - a))
      have hnorm_rhs : ‖(x - a) - (x - a₀)‖ = ‖a - a₀‖ := by
        rw [show (x - a) - (x - a₀) = -(a - a₀) by abel, norm_neg]
      rw [hnorm_rhs] at hmvt
      calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (⇑f) (x - a) - iteratedFDeriv ℝ m (⇑f) (x - a₀)‖
          ≤ ‖x‖ ^ k * (B / ‖x‖ ^ k * ‖a - a₀‖) := mul_le_mul_of_nonneg_left hmvt hxk_pos.le
        _ = B * ‖a - a₀‖ := by field_simp [hxk_pos.ne']
  calc SchwartzMap.seminorm ℂ k m
        (poincareTestAct (poincareTrans a) f - poincareTestAct (poincareTrans a₀) f)
      ≤ B * ‖a - a₀‖ := hsem
    _ ≤ (B + 1) * ‖a - a₀‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (B + 1) * (ε / (B + 1)) :=
        mul_lt_mul_of_pos_left (hda.trans_le (min_le_right _ _)) (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- Complex conjugation `conjTestFn : TestFn4D → TestFn4D` is continuous in the Schwartz topology. -/
theorem continuous_conjTestFn : Continuous conjTestFn := by
  have hsem (k n : ℕ) (f : TestFn4D) :
      SchwartzMap.seminorm ℂ k n (conjTestFn f) ≤ SchwartzMap.seminorm ℂ k n f := by
    refine SchwartzMap.seminorm_le_bound ℂ k n _ (apply_nonneg _ _) fun x => ?_
    have heq : (⇑(conjTestFn f) : Momentum → ℂ) = Complex.conjCLE.toContinuousLinearMap ∘ ⇑f := by
      ext y; simp [conjTestFn_apply]
    rw [heq, Complex.conjCLE.toContinuousLinearMap.iteratedFDeriv_comp_left (f.smooth n).contDiffAt le_rfl]
    have hnorm : ‖Complex.conjCLE.toContinuousLinearMap.compContinuousMultilinearMap
        (iteratedFDeriv ℝ n (⇑f) x)‖ ≤ ‖iteratedFDeriv ℝ n (⇑f) x‖ := by
      refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun v => ?_
      change ‖starRingEnd ℂ (iteratedFDeriv ℝ n (⇑f) x v)‖ ≤ _
      rw [Complex.norm_conj]
      exact (iteratedFDeriv ℝ n (⇑f) x).le_opNorm v
    exact (mul_le_mul_of_nonneg_left hnorm (pow_nonneg (norm_nonneg x) k)).trans
      (SchwartzMap.le_seminorm ℂ k n f x)
  rw [continuous_iff_continuousAt]
  intro f₀
  rw [ContinuousAt, (schwartz_withSeminorms ℂ Momentum ℂ).tendsto_nhds conjTestFn (conjTestFn f₀)]
  intro ⟨k, n⟩ ε hε
  have hmem : {f : TestFn4D | SchwartzMap.seminorm ℂ k n (f - f₀) < ε} ∈ 𝓝 f₀ :=
    (isOpen_lt (((schwartz_withSeminorms ℂ Momentum ℂ).continuous_seminorm (k, n)).comp
      (continuous_id.sub continuous_const)) continuous_const).mem_nhds
      (by simpa [sub_self, map_zero] using hε)
  refine Filter.eventually_of_mem hmem fun f hf => ?_
  have hsub : conjTestFn f - conjTestFn f₀ = conjTestFn (f - f₀) := by
    ext x; simp [conjTestFn_apply]
  rw [hsub]
  exact (hsem k n (f - f₀)).trans_lt hf

end
end SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
