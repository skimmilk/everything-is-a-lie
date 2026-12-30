/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.LatticeToContinuum.LatticeToContinuumHDConv
import SymmetryPhysics.QFT2D.Phi42D.LatticeToContinuum.LatticeToContinuumHDTorusConv
import SymmetryPhysics.QFT2D.Phi42D.LatticeToContinuum.LatticeToContinuumHDVar

/-!
# Volume-Uniform Continuum Half-Dirichlet Upper Bound (`dirHDSchwingerSet_bdd_above_nonneg`)

Establishes the volume-uniform upper bound across all rotated open squares `IsDirSquare Ω` for
the continuum Half-Dirichlet `φ⁴₂` Schwinger functions `dirHDSchwingerSet m hm lam hlam Ω n f`
with nonnegative test functions `f_i ≥ 0`:

1. **Quarter-Torus Translation Invariance (`torusSchwinger_translate_quarter`):** proves that
   translating test functions supported in `[-R, R]²` by `(2^k / 4, 2^k / 4)` preserves
   `torusSchwinger k hm hlam n f` whenever `4 * R + 2 ≤ 2 ^ k`.
2. **Interacting Uniform Bound (`dirHDSchwingerSet_bdd_above_nonneg_pos`):** for `lam > 0`,
   combines lattice Half-Dirichlet convergence (`tendsto_latHDSchwinger_rotSquare`), lattice GKS
   volume and Wick-shift monotonicity (`latHDSchwinger_mono_volume_and_test`,
   `latHDSchwinger_mono_shift`, `freeLatticeGreen_zero_le_latFullVar`), lattice periodic torus
   convergence (`tendsto_latTorusSchwinger_torusSchwinger`), and the volume-uniform periodic torus
   bound (`torusSchwinger_abs_le`).
3. **Free-Field Uniform Bound (`dirHDSchwingerSet_bdd_above_nonneg_zero`):** for `lam = 0`,
   bounds `dirHDSchwingerSet` uniformly across all `IsDirSquare Ω` via `latDirCov_quadForm_le_l2`,
   `latDir_prod_linear_pow_four_le`, and `tendsto_unitSquare_riemann`.
4. **Master Uniform Bound (`dirHDSchwingerSet_bdd_above_nonneg`):** combines both cases for all
   `m > 0`, `lam ≥ 0`, and nonnegative `f : Fin n → TestFnR2`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-! ### 1. Quarter-Torus Translation Invariance of `torusSchwinger` -/

private lemma torusEmbed_translate_quarter_ae {k R : ℕ} (hk : 4 * R + 2 ≤ 2 ^ k)
    (f : TestFnR2) (hf : f.SupportedIn R) :
    let L_T : ℝ := ((2 ^ k : ℕ) : ℝ)
    ∀ᵐ y : ℝ × ℝ ∂(volume.restrict unitSquare),
      torusEmbed (2 ^ k) (f.euclidAct 0 (L_T / 4, L_T / 4)).toFun
          (fractPt (y.1 + 1 / 4, y.2 + 1 / 4)) =
        torusEmbed (2 ^ k) f.toFun y := by
  intro L_T
  have hLT_ge : 4 * (R : ℝ) + 2 ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hk
  have hR_lt : (R : ℝ) < L_T / 4 := by dsimp only [L_T]; linarith
  have hz1 : volume {y : ℝ × ℝ | y.1 = 1} = 0 := by
    rw [show {y : ℝ × ℝ | y.1 = 1} = {(1 : ℝ)} ×ˢ (Set.univ : Set ℝ) by ext ⟨a, b⟩; simp,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hz2 : volume {y : ℝ × ℝ | y.2 = 1} = 0 := by
    rw [show {y : ℝ × ℝ | y.2 = 1} = (Set.univ : Set ℝ) ×ˢ {(1 : ℝ)} by ext ⟨a, b⟩; simp,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  have h1d : ∀ t : ℝ, 0 ≤ t → t < 1 →
      let u := Int.fract (t + 1 / 4)
      let x := (if u ≤ 1 / 2 then L_T * u else L_T * (u - 1)) - L_T / 4
      let w := if t ≤ 1 / 2 then L_T * t else L_T * (t - 1)
      x = w ∨ ((x < -(R : ℝ) ∨ (R : ℝ) ≤ x) ∧ (w < -(R : ℝ) ∨ (R : ℝ) ≤ w)) := fun t ht0 ht1 => by
    intro u x w
    by_cases h1 : t < 1 / 4
    · left
      have hu : u = t + 1 / 4 := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      dsimp only [x, w]; rw [hu, if_pos (by linarith), if_pos (by linarith)]; ring
    · push Not at h1
      by_cases h2 : t ≤ 1 / 2
      · right
        have hu : u = t + 1 / 4 := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
        have hw : w = L_T * t := if_pos h2
        have hw_ge : (R : ℝ) ≤ w := by rw [hw]; nlinarith
        refine ⟨?_, Or.inr hw_ge⟩
        dsimp only [x]; rw [hu]
        by_cases h12 : t + 1 / 4 ≤ 1 / 2
        · rw [if_pos h12]; right; nlinarith
        · rw [if_neg h12]; left; nlinarith
      · push Not at h2
        by_cases h3 : t < 3 / 4
        · right
          have hu : u = t + 1 / 4 := Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
          have hw : w = L_T * (t - 1) := if_neg (not_le.mpr h2)
          have hw_lt : w < -(R : ℝ) := by rw [hw]; nlinarith
          refine ⟨?_, Or.inl hw_lt⟩
          dsimp only [x]; rw [hu, if_neg (by linarith)]; left; nlinarith
        · push Not at h3
          left
          have hu : u = t - 3 / 4 := by
            dsimp only [u]
            rw [show t + 1 / 4 = (t - 3 / 4) + ((1 : ℤ) : ℝ) by push_cast; ring,
              Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
          dsimp only [x, w]; rw [hu, if_pos (by linarith), if_neg (not_le.mpr h2)]; ring
  filter_upwards [ae_restrict_mem measurableSet_unitSquare,
    ae_restrict_of_ae (by rw [ae_iff]; simpa using hz1 : ∀ᵐ y : ℝ × ℝ, y.1 ≠ 1),
    ae_restrict_of_ae (by rw [ae_iff]; simpa using hz2 : ∀ᵐ y : ℝ × ℝ, y.2 ≠ 1)] with y hy hne1 hne2
  have hy1 : y.1 < 1 := lt_of_le_of_ne hy.1.2 hne1
  have hy2 : y.2 < 1 := lt_of_le_of_ne hy.2.2 hne2
  unfold torusEmbed fractPt
  simp only [TestFnR2.euclidAct_toFun, neg_zero, rot2D_zero]
  rcases h1d y.1 hy.1.1 hy1 with he1 | ⟨hx1, hw1⟩
  · rcases h1d y.2 hy.2.1 hy2 with he2 | ⟨hx2, hw2⟩
    · exact congrArg f.toFun (Prod.ext he1 he2)
    · rw [hf _ (Or.inr (Or.inr hx2)), hf _ (Or.inr (Or.inr hw2))]
  · rw [hf _ (hx1.elim Or.inl (fun h => Or.inr (Or.inl h))),
        hf _ (hw1.elim Or.inl (fun h => Or.inr (Or.inl h)))]

theorem torusSchwinger_translate_quarter {k R : ℕ} (hk : 4 * R + 2 ≤ 2 ^ k)
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    {n : ℕ} (f : Fin n → TestFnR2) (hf : ∀ j, (f j).SupportedIn R) :
    let L_T : ℝ := ((2 ^ k : ℕ) : ℝ)
    torusSchwinger k hm hlam n (fun j => (f j).euclidAct 0 (L_T / 4, L_T / 4)) =
      torusSchwinger k hm hlam n f := by
  intro L_T
  have hL : 0 < 2 ^ k := pow_pos (by norm_num) k
  have hLm : 0 < torusMass (2 ^ k) m := torusMass_pos (pow2_ge_one k) hm
  have hlamL : 0 ≤ torusCoupling (2 ^ k) lam := torusCoupling_nonneg (2 ^ k) hlam.le
  let cL : ℝ := L_T ^ 2
  have hcL : 0 ≤ cL := sq_nonneg L_T
  let shift : ℝ × ℝ → ℝ × ℝ := fun y => fractPt (y.1 + 1 / 4, y.2 + 1 / 4)
  have hshift_m : Measurable shift :=
    measurable_fractPt.comp ((measurable_fst.add measurable_const).prodMk (measurable_snd.add measurable_const))
  have hphi_eq : ∀ j : Fin n,
      (fun ω => phiTorusFn k hm ((f j).euclidAct 0 (L_T / 4, L_T / 4)) (gffTranslate (-1 / 4, -1 / 4) ω)) =ᵐ[gffMeasure (torusMass (2 ^ k) m) hLm]
        phiTorusFn k hm (f j) := fun j => by
    let fj' := (f j).euclidAct 0 (L_T / 4, L_T / 4)
    have htr := wickSmearedLimit_comp_mp hLm (by omega : 1 ≤ 1) (gffTranslateEquiv (-1 / 4, -1 / 4))
      (measurePreserving_gffTranslate (torusMass (2 ^ k) m) hLm (-1 / 4, -1 / 4))
      ((measurable_torusEmbed (2 ^ k) fj'.measurable).const_mul cL)
      (((measurable_torusEmbed (2 ^ k) fj'.measurable).comp hshift_m).const_mul cL)
      (mul_nonneg hcL fj'.supNorm_nonneg) (mul_nonneg hcL fj'.supNorm_nonneg)
      (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ fj'.abs_le_supNorm y) hcL)
      (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ fj'.abs_le_supNorm _) hcL)
      (fun N ω => by
        have ht := wickSmeared_translate (torusMass (2 ^ k) m) N 1 (-1 / 4, -1 / 4)
          ((measurable_torusEmbed (2 ^ k) fj'.measurable).const_mul cL) (mul_nonneg hcL fj'.supNorm_nonneg)
          (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ fj'.abs_le_supNorm y) hcL) ω
        have hfn : (fun x : ℝ × ℝ => cL * torusEmbed (2 ^ k) fj'.toFun (fractPt (x.1 - -1 / 4, x.2 - -1 / 4))) =
            fun y => cL * ((torusEmbed (2 ^ k) fj'.toFun ∘ shift) y) := funext fun x => by
          dsimp only [Function.comp_apply, shift]; congr 2; congr 1; ext <;> ring
        exact ht.trans (by rw [hfn]))
    have hae_test : wickSmearedLimit (torusMass (2 ^ k) m) hLm (by omega : 1 ≤ 1)
          (((measurable_torusEmbed (2 ^ k) fj'.measurable).comp hshift_m).const_mul cL)
          (mul_nonneg hcL fj'.supNorm_nonneg)
          (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ fj'.abs_le_supNorm _) hcL) =
        wickSmearedLimit (torusMass (2 ^ k) m) hLm (by omega : 1 ≤ 1)
          ((measurable_torusEmbed (2 ^ k) (f j).measurable).const_mul cL)
          (mul_nonneg hcL (f j).supNorm_nonneg)
          (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (f j).abs_le_supNorm y) hcL) :=
      wickSmearedLimit_ae_eq_of_ae_test hLm (by omega : 1 ≤ 1) _ _ _ _ _ _
        ((torusEmbed_translate_quarter_ae hk (f j) (hf j)).mono fun y hy => by
          dsimp only [Function.comp_apply, shift, fj']; rw [hy])
    filter_upwards [(measurePreserving_gffTranslate _ hLm (-1 / 4, -1 / 4)).quasiMeasurePreserving.ae
        (phiSmeared_ae_eq (torusMass (2 ^ k) m) hLm ((measurable_torusEmbed (2 ^ k) fj'.measurable).const_mul cL)
          (mul_nonneg hcL fj'.supNorm_nonneg)
          (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ fj'.abs_le_supNorm y) hcL)),
      htr,
      phiSmeared_ae_eq (torusMass (2 ^ k) m) hLm ((measurable_torusEmbed (2 ^ k) (f j).measurable).const_mul cL)
        (mul_nonneg hcL (f j).supNorm_nonneg)
        (fun y _ => by rw [abs_mul, abs_of_nonneg hcL]; exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le _ (f j).abs_le_supNorm y) hcL)]
      with ω h1 h2 h3
    change (wickSmearedLimit _ hLm _ _ _ _ : GFFSample → ℝ) (gffTranslate (-1 / 4, -1 / 4) ω) = _ at h2
    unfold phiTorusFn phiTorus
    rw [h1, h2, hae_test, ← h3]
  unfold torusSchwinger torusMeasure
  have hmp_int := (measurePreserving_gffTranslate_phi4 (torusMass (2 ^ k) m) hLm hlamL (-1 / 4, -1 / 4)).integral_comp
    (gffTranslateEquiv (-1 / 4, -1 / 4)).measurableEmbedding
    (fun ω => ∏ j : Fin n, phiTorusFn k hm ((f j).euclidAct 0 (L_T / 4, L_T / 4)) ω)
  rw [← hmp_int]
  refine integral_congr_ae (ae_phi4_of_ae_gff hLm hlamL ?_)
  filter_upwards [ae_all_iff.mpr hphi_eq] with ω hω
  exact Finset.prod_congr rfl fun j _ => hω j

/-! ### 2. Enclosing Torus Scale Selection -/

private lemma exists_enclosing_pow2 {R : ℕ} {Ω : Set (ℝ × ℝ)} (hΩ : IsDirSquare Ω) :
    ∃ k : ℕ, 4 * R + 2 ≤ 2 ^ k ∧
      euclidIsom 0 (((2 ^ k : ℕ) : ℝ) / 4, ((2 ^ k : ℕ) : ℝ) / 4) '' Ω ⊆
        Set.Ioo (0 : ℝ) (((2 ^ k : ℕ) : ℝ) / 2) ×ˢ Set.Ioo (0 : ℝ) (((2 ^ k : ℕ) : ℝ) / 2) := by
  obtain ⟨θ, a, L, _, rfl⟩ := hΩ
  obtain ⟨r, hr⟩ := (isBounded_dirSquare θ a L).subset_closedBall (0 : ℝ × ℝ)
  obtain ⟨k, hk⟩ := exists_nat_gt (max ((4 * R + 2 : ℕ) : ℝ) (4 * (max r 0 + 1)))
  have h2k_gt : (k : ℝ) < ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
  have h2k_ge : 4 * R + 2 ≤ 2 ^ k := by
    have h1 : ((4 * R + 2 : ℕ) : ℝ) < ((2 ^ k : ℕ) : ℝ) :=
      lt_trans (lt_of_le_of_lt (le_max_left _ _) hk) h2k_gt
    exact_mod_cast h1.le
  have h4r_lt : 4 * (max r 0 + 1) < ((2 ^ k : ℕ) : ℝ) :=
    lt_trans (lt_of_le_of_lt (le_max_right _ _) hk) h2k_gt
  refine ⟨k, h2k_ge, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hxb := Metric.mem_closedBall.mp (hr hx)
  rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hxb
  have hx1 : |x.1| ≤ max r 0 := ((le_max_left _ _).trans hxb).trans (le_max_left _ _)
  have hx2 : |x.2| ≤ max r 0 := ((le_max_right _ _).trans hxb).trans (le_max_left _ _)
  have hb1 := abs_le.mp hx1; have hb2 := abs_le.mp hx2
  simp only [euclidIsom, rot2D_zero, Set.mem_prod, Set.mem_Ioo]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-! ### 3. Volume-Uniform Upper Bound (`lam > 0` and `lam = 0`) -/

theorem dirHDSchwingerSet_bdd_above_nonneg_pos {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam)
    {n : ℕ} (f : Fin n → TestFnR2) (hf_nn : ∀ j x, 0 ≤ (f j).toFun x) :
    ∃ M : ℝ, ∀ Ω : Set (ℝ × ℝ), IsDirSquare Ω → dirHDSchwingerSet m hm lam hlam.le Ω n f ≤ M := by
  let R : ℕ := 1 + ∑ j : Fin n, (f j).suppRadius
  have hR1 : 1 ≤ R := Nat.le_add_right 1 _
  have hf_supp : ∀ j : Fin n, (f j).SupportedIn R := fun j x hx => by
    have hle : ((f j).suppRadius : ℝ) ≤ (R : ℝ) := by
      exact_mod_cast le_trans (Finset.single_le_sum (f := fun l : Fin n => (f l).suppRadius)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) (Nat.le_add_left _ 1)
    apply (f j).supportedIn_suppRadius x
    rcases hx with h1 | h2 | h3 | h4
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (by linarith)))
  refine ⟨if n = 0 then 1 else phiMomentConst m lam R n * ∑ j : Fin n, (f j).supNorm ^ n, fun Ω hΩ => ?_⟩
  obtain ⟨k, hk, hΩ'_sub⟩ := exists_enclosing_pow2 (R := R) hΩ
  have hk2 : 2 * R + 2 ≤ 2 ^ k := by omega
  set L_T : ℝ := ((2 ^ k : ℕ) : ℝ)
  have hLT : 0 < L_T := by positivity
  let t : ℝ × ℝ := (L_T / 4, L_T / 4)
  let f' : Fin n → TestFnR2 := fun j => (f j).euclidAct 0 t
  have hf'_nn : ∀ j x, 0 ≤ (f' j).toFun x := fun j x => hf_nn j _
  have hf'_sub : ∀ j x, x ∉ Set.Ioo (0 : ℝ) (L_T / 2) ×ˢ Set.Ioo (0 : ℝ) (L_T / 2) → (f' j).toFun x = 0 := fun j x hx => by
    have hR_lt : (R : ℝ) < L_T / 4 := by
      have h1 : 4 * (R : ℝ) + 2 ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hk
      dsimp only [L_T]; linarith
    simp only [f', TestFnR2.euclidAct_toFun, neg_zero, rot2D_zero, t]
    apply hf_supp j
    by_contra hnot; push Not at hnot
    exact hx ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  obtain ⟨θ, a, L, hL, rfl⟩ := hΩ
  have hΩ'_eq : euclidIsom 0 t '' dirSquare θ a L = dirSquare (0 + θ) (euclidIsom 0 t a) L :=
    euclidIsom_image_dirSquare 0 θ t a L
  rw [hΩ'_eq] at hΩ'_sub
  let N : ℕ → ℕ := fun r => 2 * (r + 2)
  have hN4 : ∀ r, 4 ≤ N r := fun r => by dsimp only [N]; omega
  have hN1 : ∀ r, 1 ≤ N r := fun r => by dsimp only [N]; omega
  have hNeven : ∀ r, N r % 2 = 0 := fun r => by dsimp only [N]; omega
  have hNtop : Tendsto N atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun r hr => by dsimp only [N]; omega⟩
  have hδ0 : Tendsto (fun r => latSpacing L_T (N r)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hNtop)
  have hlim_HD := tendsto_latHDSchwinger_rotSquare hLT hm (euclidIsom 0 t a) hL hlam.le hΩ'_sub hN4 hNeven hδ0 n f'
  have hlim_T := tendsto_latTorusSchwinger_torusSchwinger k hm hlam hN1 hNtop n f' hf'_sub
  have hstep : ∀ r : ℕ,
      let δ := latSpacing L_T (N r)
      let Ωq := latQuarterSites L_T (N r) (dirSquare (0 + θ) (euclidIsom 0 t a) L)
      let Δc := freeLatticeGreen δ m 0 - latFullVar L_T m (N r)
      latHDSchwinger L_T hLT m hm (N r) (hN1 r) lam Δc Ωq (fun j x => (f' j).toFun (latticeScale δ (finToInt2D x))) ≤
        latHDSchwinger L_T hLT m hm (N r) (hN1 r) lam 0 Finset.univ
          (fun j x => (f' j).toFun (latticeScale δ (finToInt2D x))) := fun r => by
    dsimp only
    have hN2 : 2 ≤ N r := by dsimp only [N]; omega
    let δ := latSpacing L_T (N r)
    let Ωq := latQuarterSites L_T (N r) (dirSquare (0 + θ) (euclidIsom 0 t a) L)
    let Δc := freeLatticeGreen δ m 0 - latFullVar L_T m (N r)
    let g₂ : Fin n → (Fin (N r) × Fin (N r)) → ℝ := fun j x => (f' j).toFun (latticeScale δ (finToInt2D x))
    let g₁ : Fin n → (Fin (N r) × Fin (N r)) → ℝ := fun j x => if x ∈ Ωq then g₂ j x else 0
    have hΔc_le : Δc ≤ 0 := sub_nonpos.mpr (freeLatticeGreen_zero_le_latFullVar hLT hm (hN1 r))
    have heq_g1 : latHDSchwinger L_T hLT m hm (N r) (hN1 r) lam Δc Ωq g₂ =
        latHDSchwinger L_T hLT m hm (N r) (hN1 r) lam Δc Ωq g₁ := by
      unfold latHDSchwinger
      refine integral_congr_ae (Eventually.of_forall fun φ => Finset.prod_congr rfl fun j _ => ?_)
      congr 1; exact Finset.sum_congr rfl fun i _ => by simp [g₁, i.2]
    have h1 := latHDSchwinger_mono_volume_and_test hLT hm hN2 hlam Δc
      (Finset.subset_univ Ωq) (f₁ := g₁) (f₂ := g₂)
      (fun j x => by by_cases h : x ∈ Ωq <;> simp [g₁, g₂, h, hf'_nn])
      (fun j x => by by_cases h : x ∈ Ωq <;> simp [g₁, g₂, h, hf'_nn])
      (fun j x hx => by simp [g₁, hx])
      (fun _ _ hx => absurd (Finset.mem_univ _) hx)
    have h2 := latHDSchwinger_mono_shift hLT hm hN2 hlam hΔc_le Finset.univ (f := g₂)
      (fun j x => hf'_nn j _) (fun _ _ hx => absurd (Finset.mem_univ _) hx)
    exact heq_g1.le.trans (h1.trans h2)
  have hle_torus : dirHDSchwinger m hm lam hlam.le (0 + θ) (euclidIsom 0 t a) L hL n f' ≤
      torusSchwinger k hm hlam n f' :=
    le_of_tendsto_of_tendsto hlim_HD hlim_T (Eventually.of_forall hstep)
  have hcov : dirHDSchwingerSet m hm lam hlam.le (dirSquare θ a L) n f =
      dirHDSchwinger m hm lam hlam.le (0 + θ) (euclidIsom 0 t a) L hL n f' := by
    rw [dirHDSchwingerSet_dirSquare, dirHDSchwinger_euclidAct]
  rw [hcov]
  calc dirHDSchwinger m hm lam hlam.le (0 + θ) (euclidIsom 0 t a) L hL n f'
      ≤ torusSchwinger k hm hlam n f' := hle_torus
    _ = torusSchwinger k hm hlam n f := torusSchwinger_translate_quarter hk hm hlam f hf_supp
    _ ≤ |torusSchwinger k hm hlam n f| := le_abs_self _
    _ ≤ if n = 0 then 1 else phiMomentConst m lam R n * ∑ j : Fin n, (f j).supNorm ^ n :=
        torusSchwinger_abs_le hR1 hk2 hm hlam f hf_supp

theorem dirHDSchwingerSet_bdd_above_nonneg_zero {m : ℝ} (hm : 0 < m)
    {n : ℕ} (f : Fin n → TestFnR2) :
    ∃ M : ℝ, ∀ Ω : Set (ℝ × ℝ), IsDirSquare Ω → dirHDSchwingerSet m hm 0 le_rfl Ω n f ≤ M := by
  let R : ℕ := 1 + ∑ j : Fin n, (f j).suppRadius
  have hf_supp : ∀ j : Fin n, (f j).SupportedIn R := fun j x hx => by
    have hle : ((f j).suppRadius : ℝ) ≤ (R : ℝ) := by
      exact_mod_cast le_trans (Finset.single_le_sum (f := fun l : Fin n => (f l).suppRadius)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) (Nat.le_add_left _ 1)
    apply (f j).supportedIn_suppRadius x
    rcases hx with h1 | h2 | h3 | h4
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (by linarith)))
  let M_f : ℝ := (∑ j : Fin n, (f j).supNorm) + 1
  have hMf0 : 0 ≤ M_f := by
    dsimp only [M_f]; linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => (f j).supNorm_nonneg]
  set V_unif : ℝ := (((2 * (R : ℝ)) ^ 2 * M_f ^ 2) + 1) / m ^ 2
  refine ⟨(n : ℝ) * ((4 * n).factorial : ℝ) * V_unif ^ (2 * n) + 2, fun Ω hΩ => ?_⟩
  obtain ⟨k, hk, hΩ'_sub⟩ := exists_enclosing_pow2 (R := R) hΩ
  set L_T : ℝ := ((2 ^ k : ℕ) : ℝ)
  have hLT : 0 < L_T := by positivity
  let t : ℝ × ℝ := (L_T / 4, L_T / 4)
  let f' : Fin n → TestFnR2 := fun j => (f j).euclidAct 0 t
  obtain ⟨θ, a, L, hL, rfl⟩ := hΩ
  have hΩ'_eq : euclidIsom 0 t '' dirSquare θ a L = dirSquare (0 + θ) (euclidIsom 0 t a) L :=
    euclidIsom_image_dirSquare 0 θ t a L
  rw [hΩ'_eq] at hΩ'_sub
  let N : ℕ → ℕ := fun r => 2 * (r + 2)
  have hN4 : ∀ r, 4 ≤ N r := fun r => by dsimp only [N]; omega
  have hN1 : ∀ r, 1 ≤ N r := fun r => by dsimp only [N]; omega
  have hNeven : ∀ r, N r % 2 = 0 := fun r => by dsimp only [N]; omega
  have hNtop : Tendsto N atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun r hr => by dsimp only [N]; omega⟩
  have hδ0 : Tendsto (fun r => latSpacing L_T (N r)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hNtop)
  have hlim := tendsto_latHDSchwinger_rotSquare hLT hm (euclidIsom 0 t a) hL le_rfl hΩ'_sub hN4 hNeven hδ0 n f'
  -- Bound the continuum L² norm of `G j y = (f' j)(L_T y)` on `unitSquare` by `(2 R)^2 M_f^2 / L_T^2`:
  let G : Fin n → ℝ × ℝ → ℝ := fun j y => (f' j).toFun (L_T * y.1, L_T * y.2)
  have hG_int_le : ∀ j : Fin n, L_T ^ 2 * ∫ y in unitSquare, (G j y) ^ 2 ≤ (2 * (R : ℝ)) ^ 2 * M_f ^ 2 := fun j => by
    let box : Set (ℝ × ℝ) := Set.Icc (1 / 4 - (R : ℝ) / L_T) (1 / 4 + (R : ℝ) / L_T) ×ˢ
      Set.Icc (1 / 4 - (R : ℝ) / L_T) (1 / 4 + (R : ℝ) / L_T)
    have hbox_meas : MeasurableSet box := measurableSet_Icc.prod measurableSet_Icc
    have hG_bd : ∀ y, |G j y| ≤ M_f := fun y =>
      ((f j).abs_le_supNorm _).trans (by
        have := Finset.single_le_sum (f := fun l : Fin n => (f l).supNorm) (fun _ _ => TestFnR2.supNorm_nonneg _) (Finset.mem_univ j)
        dsimp only [M_f]; linarith)
    have hG_zero : ∀ y, y ∉ box → G j y = 0 := fun y hy => by
      dsimp only [G, f', t]
      simp only [TestFnR2.euclidAct_toFun, neg_zero, rot2D_zero]
      apply hf_supp j; by_contra hnot; push Not at hnot
      apply hy
      have h1a : 1 / 4 - (R : ℝ) / L_T ≤ y.1 := by
        rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hLT]; linarith [hnot.1]
      have h1b : y.1 ≤ 1 / 4 + (R : ℝ) / L_T := by
        rw [← sub_le_iff_le_add', le_div_iff₀ hLT]; linarith [hnot.2.1]
      have h2a : 1 / 4 - (R : ℝ) / L_T ≤ y.2 := by
        rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hLT]; linarith [hnot.2.2.1]
      have h2b : y.2 ≤ 1 / 4 + (R : ℝ) / L_T := by
        rw [← sub_le_iff_le_add', le_div_iff₀ hLT]; linarith [hnot.2.2.2]
      exact ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
    have hG_cont : Continuous fun y => (G j y) ^ 2 :=
      ((f' j).continuous.comp ((continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd))).pow 2
    have hvol : volume box = ENNReal.ofReal ((2 * (R : ℝ) / L_T) ^ 2) := by
      dsimp only [box]
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
      have hsub : (1 / 4 + (R : ℝ) / L_T) - (1 / 4 - (R : ℝ) / L_T) = 2 * (R : ℝ) / L_T := by ring
      rw [hsub, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (R : ℝ) / L_T), ← sq]
    have hle_box : ∫ y in unitSquare, (G j y) ^ 2 ≤ ∫ y in box, M_f ^ 2 := by
      calc ∫ y in unitSquare, (G j y) ^ 2
          ≤ ∫ y in unitSquare, box.indicator (fun _ => M_f ^ 2) y := by
            refine setIntegral_mono_on (hG_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
              ((integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).indicator hbox_meas)
              measurableSet_unitSquare fun y _ => ?_
            by_cases hy : y ∈ box
            · rw [Set.indicator_of_mem hy, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hG_bd y) 2
            · rw [Set.indicator_of_notMem hy, hG_zero y hy, zero_pow (by norm_num)]
        _ = ∫ y in unitSquare ∩ box, M_f ^ 2 := by rw [setIntegral_indicator hbox_meas, Set.inter_comm]
        _ ≤ ∫ y in box, M_f ^ 2 := setIntegral_mono_set
            (integrableOn_const (by rw [hvol]; exact ENNReal.ofReal_ne_top))
            (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall Set.inter_subset_right)
    have hbox_val : ∫ _y in box, M_f ^ 2 = (2 * (R : ℝ) / L_T) ^ 2 * M_f ^ 2 := by
      rw [setIntegral_const, Measure.real_def, hvol, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
    rw [hbox_val] at hle_box
    exact (mul_le_mul_of_nonneg_left hle_box (sq_nonneg L_T)).trans_eq (by field_simp [hLT.ne'])
  have hev_L2 : ∀ᶠ r in atTop, ∀ j : Fin n,
      (latSpacing L_T (N r)) ^ 2 * ∑ x : Fin (N r) × Fin (N r),
        ((f' j).toFun (latticeScale (latSpacing L_T (N r)) (finToInt2D x))) ^ 2 ≤
        (2 * (R : ℝ)) ^ 2 * M_f ^ 2 + 1 := by
    refine Filter.eventually_all.mpr fun j => ?_
    have hG2_cont : Continuous fun y : ℝ × ℝ => (G j y) ^ 2 :=
      ((f' j).continuous.comp ((continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd))).pow 2
    have hriem := ((tendsto_unitSquare_riemann hG2_cont).comp hNtop).const_mul (L_T ^ 2)
    filter_upwards [hriem.eventually (gt_mem_nhds (lt_add_one (L_T ^ 2 * ∫ y in unitSquare, (G j y) ^ 2)))] with r hr
    have hNpos : (0 : ℝ) < (N r : ℝ) := Nat.cast_pos.mpr (hN1 r)
    have heq : (latSpacing L_T (N r)) ^ 2 * ∑ x : Fin (N r) × Fin (N r),
        ((f' j).toFun (latticeScale (latSpacing L_T (N r)) (finToInt2D x))) ^ 2 =
        L_T ^ 2 * (((N r : ℝ) ^ 2)⁻¹ * ∑ x : Fin (N r) × Fin (N r),
          (G j ((x.1.1 : ℝ) / (N r : ℝ), (x.2.1 : ℝ) / (N r : ℝ))) ^ 2) := by
      rw [← mul_assoc]; congr 1
      · unfold latSpacing; field_simp [hNpos.ne']
      · refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [G, latticeScale, latSpacing, finToInt2D]; congr 2; ext <;> simp <;> ring
    rw [heq]; exact hr.le.trans (add_le_add (hG_int_le j) le_rfl)
  have hcov : dirHDSchwingerSet m hm 0 le_rfl (dirSquare θ a L) n f =
      dirHDSchwinger m hm 0 le_rfl (0 + θ) (euclidIsom 0 t a) L hL n f' := by
    rw [dirHDSchwingerSet_dirSquare, dirHDSchwinger_euclidAct]
  rw [hcov]
  refine le_of_tendsto hlim ?_
  filter_upwards [hev_L2] with r hr
  dsimp only
  let δ := latSpacing L_T (N r)
  let Ωq := latQuarterSites L_T (N r) (dirSquare (0 + θ) (euclidIsom 0 t a) L)
  let Δc := freeLatticeGreen δ m 0 - latFullVar L_T m (N r)
  let μD := latDirGFFMeasure L_T hLT m hm (N r) (hN1 r) Ωq
  let u : Fin n → ↥Ωq → ℝ := fun j i => δ ^ 2 * (f' j).toFun (latticeScale δ (finToInt2D i.1))
  have hZ1 : latHDPartition L_T hLT m hm (N r) (hN1 r) 0 Δc Ωq = 1 := by
    unfold latHDPartition; simp
  have hmeas_eq : latHDMeasure L_T hLT m hm (N r) (hN1 r) 0 Δc Ωq = μD := by
    unfold latHDMeasure; rw [hZ1]; simp [μD]
  have hu_le : ∀ j : Fin n, u j ⬝ᵥ (latDirCovMat L_T m (N r) (hN1 r) Ωq *ᵥ u j) ≤ V_unif := fun j => by
    have hq := latDirCov_quadForm_le_l2 hLT hm (hN1 r) Ωq (u j)
    have hsum_le : ∑ i : ↥Ωq, (u j i) ^ 2 ≤ δ ^ 4 * ∑ x : Fin (N r) × Fin (N r),
        ((f' j).toFun (latticeScale δ (finToInt2D x))) ^ 2 := by
      have h1 : ∑ i : ↥Ωq, (u j i) ^ 2 = δ ^ 4 * ∑ x ∈ Ωq, ((f' j).toFun (latticeScale δ (finToInt2D x))) ^ 2 := by
        rw [Finset.mul_sum, Finset.univ_eq_attach]
        exact (Finset.sum_attach Ωq fun x => δ ^ 4 * ((f' j).toFun (latticeScale δ (finToInt2D x))) ^ 2).symm.trans
          (Finset.sum_congr rfl fun _ _ => by dsimp only [u]; ring) |>.symm
      rw [h1]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Ωq) fun _ _ _ => sq_nonneg _) (by positivity)
    have hδpos : 0 < δ := latSpacing_pos hLT (hN1 r)
    refine hq.trans ((mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans ?_)
    have hrew : (δ ^ 2 * m ^ 2)⁻¹ * (δ ^ 4 * ∑ x : Fin (N r) × Fin (N r),
        ((f' j).toFun (latticeScale δ (finToInt2D x))) ^ 2) =
        (δ ^ 2 * ∑ x : Fin (N r) × Fin (N r), ((f' j).toFun (latticeScale δ (finToInt2D x))) ^ 2) / m ^ 2 := by
      field_simp [hδpos.ne', hm.ne']
    rw [hrew]
    exact div_le_div_of_nonneg_right (hr j) (sq_nonneg m)
  have hpow4 := latDir_prod_linear_pow_four_le hLT hm (hN1 r) Ωq u hu_le
  have hlin_eq : ∀ φ : ↥Ωq → ℝ,
      (∏ j : Fin n, δ ^ 2 * ∑ i : ↥Ωq, (f' j).toFun (latticeScale δ (finToInt2D i.1)) * φ i) =
        ∏ j : Fin n, ∑ i : ↥Ωq, u j i * φ i := fun φ =>
    Finset.prod_congr rfl fun j _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by dsimp only [u]; ring
  unfold latHDSchwinger
  rw [hmeas_eq]
  rw [integral_congr_ae (Eventually.of_forall hlin_eq)]
  have hpt : ∀ φ : ↥Ωq → ℝ, (∏ j : Fin n, ∑ i : ↥Ωq, u j i * φ i) ≤
      (∏ j : Fin n, ∑ i : ↥Ωq, u j i * φ i) ^ 4 + 1 := fun φ => by
    set t := ∏ j : Fin n, ∑ i : ↥Ωq, u j i * φ i
    rcases le_or_gt t 1 with ht | ht
    · linarith [show 0 ≤ t ^ 4 by positivity]
    · have h1 : t ≤ t ^ 4 := by nlinarith [sq_nonneg (t - 1), sq_nonneg t]
      linarith
  have hint_lhs : Integrable (fun φ : ↥Ωq → ℝ => ∏ j : Fin n, ∑ i : ↥Ωq, u j i * φ i) μD :=
    (hpow4.1.add (integrable_const 1)).mono' (by fun_prop : Continuous _).aestronglyMeasurable
      (Eventually.of_forall fun φ => by
        rw [Real.norm_eq_abs]
        set t := ∏ j : Fin n, ∑ i : ↥Ωq, u j i * φ i
        change |t| ≤ t ^ 4 + 1
        rcases le_or_gt |t| 1 with ht | ht
        · linarith [show 0 ≤ t ^ 4 by positivity]
        · have h1 : |t| ≤ |t| ^ 4 := by nlinarith [sq_nonneg (|t| - 1), sq_nonneg |t|]
          have h4 : |t| ^ 4 = t ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
          linarith)
  calc ∫ φ, (∏ j : Fin n, ∑ i : ↥Ωq, u j i * φ i) ∂μD
      ≤ ∫ φ, ((∏ j : Fin n, ∑ i : ↥Ωq, u j i * φ i) ^ 4 + 1) ∂μD :=
        integral_mono hint_lhs (hpow4.1.add (integrable_const 1)) hpt
    _ = (∫ φ, (∏ j : Fin n, ∑ i : ↥Ωq, u j i * φ i) ^ 4 ∂μD) + 1 := by
        rw [integral_add hpow4.1 (integrable_const 1), integral_const, probReal_univ, smul_eq_mul, mul_one]
    _ ≤ (n : ℝ) * ((4 * n).factorial : ℝ) * V_unif ^ (2 * n) + 2 := by linarith [hpow4.2]

/-- **Unconditional Volume-Uniform Upper Bound on Continuum Half-Dirichlet `φ⁴₂` Schwinger Functions:**
for every `m > 0`, `lam ≥ 0`, and nonnegative `f : Fin n → TestFnR2`, there exists `M : ℝ` such that
`dirHDSchwingerSet m hm lam hlam Ω n f ≤ M` for EVERY rotated open square `IsDirSquare Ω`. -/
theorem dirHDSchwingerSet_bdd_above_nonneg {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    {n : ℕ} (f : Fin n → TestFnR2) (hf_nn : ∀ j x, 0 ≤ (f j).toFun x) :
    ∃ M : ℝ, ∀ Ω : Set (ℝ × ℝ), IsDirSquare Ω → dirHDSchwingerSet m hm lam hlam Ω n f ≤ M := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · exact dirHDSchwingerSet_bdd_above_nonneg_zero hm f
  · exact dirHDSchwingerSet_bdd_above_nonneg_pos hm hpos f hf_nn

end

end SymmetryPhysics.QFT2D.Phi42D
