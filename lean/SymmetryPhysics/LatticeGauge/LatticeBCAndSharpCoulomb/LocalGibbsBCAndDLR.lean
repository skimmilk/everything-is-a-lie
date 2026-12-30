/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb.LocalGibbsFreeLimit

/-!
# Universal Small-`β` Uniform Fixed-BC Decay, Periodic 4-Torus Convergence & DLR Uniqueness

Builds on `LocalGibbsFreeLimit.lean` to prove simultaneously for EVERY bounded continuous local
link observable `F : LocalLinkObsG G` (gauge-invariant or non-gauge-invariant) on ANY compact
second-countable Borel probability space `(G, μ₀)` with small-`β` plaquette perturbation
`φ : G × G × G × G → ℝ` (`|φ| ≤ ε`, `84 * 2^20 * e^3 * ε ≤ 1`):

1. `localBoxExpectBC_diff_free_le` & `tendsto_localBoxExpectBC_arbitrary_exhaustion`:
   uniform exponential decay of `|⟨F⟩_{Λ, U_bdry} - ⟨F⟩_{Λ, free}|` over ALL boundary subsets
   `E_bdry ⊆ boxBoundaryLinks L` and ALL boundary configurations `U_bdry`, plus convergence along
   ANY box exhaustion and ANY boundary sequence to `localInfExpect μ₀ φ g₀ F`.
2. `localTorusExpect_diff_free_le` & `tendsto_localTorusExpect`:
   exponential comparison between periodic `T⁴(L)` and free-BC boxes, plus convergence along ANY
   sequence `L k → ∞` to `localInfExpect μ₀ φ g₀ F`.
3. `dlr_unique_gibbs_state_of_localPlaq` & `dlr_gibbs_measures_agree_on_localObs`:
   Dobrushin–Lanford–Ruelle (DLR) uniqueness proving there is at most one infinite-volume DLR
   Gibbs state (every probability measure satisfying the finite-box DLR equations agrees with
   `localInfExpect` on all bounded continuous local link observables), with finite-box kernel
   integrability discharged directly from continuity on the compact configuration space.
-/

open scoped Real ENNReal BigOperators Topology
open Filter

namespace SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb

open MeasureTheory SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo (SiteZ4 LinkZ4 embedSite4D)
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.SUND4Gap
open SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap
open SymmetryPhysics.LatticeGauge.SU2D4Bulk (IsBoxExhaustion)

noncomputable section

variable {G : Type*} [TopologicalSpace G] [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ₀ : Measure G) [IsProbabilityMeasure μ₀]
  (φ : G × G × G × G → ℝ) (g₀ : G)

/-- **Uniform Fixed-BC Exponential Difference Bound:**
For EVERY `E_bdry ⊆ boxBoundaryLinks L`, EVERY boundary configuration `U_bdry`, EVERY exterior
configuration `ω_ext`, and EVERY `F : LocalLinkObsG G` with `BoxLinkMargin lo L F.supp d`:
`|localBoxExpectBC lo L E_bdry U_bdry ω_ext F - localBoxExpectFree lo L F| ≤
  F.bound * bcDiffPrefactor F.supp.card * exp (-d)`. -/
theorem localBoxExpectBC_diff_free_le (hφ : Continuous φ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hφB : ∀ x, |φ x| ≤ ε)
    (hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * ε) ≤ 1)
    {lo : SiteZ4} {L : Fin 4 → ℕ} {E_bdry : Finset (Link4D L)} (hEsub : E_bdry ⊆ boxBoundaryLinks L)
    (U_bdry : LinkCfg G L) (ω_ext : LinkZ4 → G) (F : LocalLinkObsG G) {d : ℕ}
    (hM : BoxLinkMargin lo L F.supp d) :
    |localBoxExpectBC μ₀ φ lo L E_bdry U_bdry ω_ext F - localBoxExpectFree μ₀ φ g₀ lo L F| ≤
      F.bound * bcDiffPrefactor F.supp.card * Real.exp (-(d : ℝ)) := by
  obtain ⟨hInt, hDisj, hBcard, hCoord⟩ := coverPlaqs4D_margin_of_boxLinkMargin hM
  set B : Finset (Link4D L) := Finset.univ.filter fun e => shiftedEmbedLink4D lo e ∈ F.supp
  let P : Finset (Plaq4D' L) := coverPlaqs4D B hInt
  have hPcard : P.card ≤ F.supp.card := (card_coverPlaqs4D_le B hInt).trans_eq hBcard
  have hFpin : ∀ U : LinkCfg G L,
      F.fn (extendBoxG lo (pinLinks (ℒ := boxPlaqLattice L) E_bdry U_bdry U) ω_ext) =
      F.fn (extendBoxG lo U (fun _ => g₀)) := fun U =>
    F.dep _ _ fun x hx => by
      obtain ⟨e, rfl⟩ := liftLinkOfMargin hM hx
      have heB : e ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
      have hNotE : e ∉ E_bdry := fun heE => Finset.disjoint_left.mp hDisj heB (hEsub heE)
      have h1 : extendBoxG lo (pinLinks (ℒ := boxPlaqLattice L) E_bdry U_bdry U) ω_ext (shiftedEmbedLink4D lo e) =
          pinLinks (ℒ := boxPlaqLattice L) E_bdry U_bdry U e := extendBoxG_apply_emb lo _ ω_ext e
      rw [h1, extendBoxG_apply_emb]; unfold pinLinks
      change (if e ∈ E_bdry then U_bdry e else U e) = U e; rw [if_neg hNotE]
  have hBCeq : localBoxExpectBC μ₀ φ lo L E_bdry U_bdry ω_ext F =
      glExpect (boxPlaqLattice L) μ₀ (pinPerturb (ℒ := boxPlaqLattice L) E_bdry U_bdry (boxPlaqPerturbOf φ))
        (fun U => F.fn (extendBoxG lo U (fun _ => g₀))) :=
    congrArg (glExpect (boxPlaqLattice L) μ₀ _) (funext hFpin)
  rw [hBCeq]; unfold localBoxExpectFree
  have hMargin : ∀ p ∈ P, ∀ ρ : Fin 4, d ≤ (p.2.2.1 ρ).val ∧ (p.2.2.1 ρ).val + d + 1 ≤ L ρ := fun p hp ρ => by
    rcases Finset.mem_image.mp hp with ⟨⟨e, he⟩, _, rfl⟩
    rw [coverPlaq4D_base]; dsimp only; have := hCoord e he ρ; omega
  have hfDep : ∀ U V : LinkCfg G L, (∀ e ∈ (boxPlaqLattice L).plaqSetEdges P, U e = V e) →
      F.fn (extendBoxG lo U (fun _ => g₀)) = F.fn (extendBoxG lo V (fun _ => g₀)) := fun U V hUV =>
    F.dep _ _ fun x hx => by
      obtain ⟨e, rfl⟩ := liftLinkOfMargin hM hx
      rw [extendBoxG_apply_emb, extendBoxG_apply_emb]
      exact hUV e (subset_plaqSetEdges_coverPlaqs4D B hInt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩))
  have hBase := glExpect_pinLinks_box_diff_le μ₀ (continuous_boxPlaqPerturbOf hφ) (boxPlaqPerturbOf_dep φ)
    hε0 (fun _ _ => hφB _) hSmall hEsub U_bdry hMargin
    (F.cont.comp (continuous_extendBoxG lo _)) F.bound_nonneg (fun _ => F.abs_le_bound _) hfDep
  exact hBase.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (bcDiffPrefactor_mono hPcard) F.bound_nonneg) (Real.exp_nonneg _))

/-- **Boundary-Condition Independence Along Any Exhaustion & Any Boundary Sequence:**
For EVERY `IsBoxExhaustion lo L`, EVERY sequence of boundary subsets `E_bdry k ⊆ boxBoundaryLinks (L k)`,
and EVERY sequence of prescribed boundary configurations `U_bdry k` (covering free, cold/`+1`, and
arbitrary fixed BCs), `localBoxExpectBC` converges to `localInfExpect μ₀ φ g₀ F`. -/
theorem tendsto_localBoxExpectBC_arbitrary_exhaustion (hφ : Continuous φ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hφB : ∀ x, |φ x| ≤ ε)
    (hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * ε) ≤ 1)
    {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ} (hExh : IsBoxExhaustion lo L)
    (E_bdry : ∀ k, Finset (Link4D (L k))) (hEsub : ∀ k, E_bdry k ⊆ boxBoundaryLinks (L k))
    (U_bdry : ∀ k, LinkCfg G (L k)) (ω_ext : ℕ → LinkZ4 → G) (F : LocalLinkObsG G) :
    Tendsto (fun k : ℕ => localBoxExpectBC μ₀ φ (lo k) (L k) (E_bdry k) (U_bdry k) (ω_ext k) F)
      atTop (𝓝 (localInfExpect μ₀ φ g₀ F)) := by
  have hFree := tendsto_localBoxExpectFree_arbitrary_exhaustion μ₀ φ g₀ hφ hε0 hφB hSmall hExh F
  rw [Metric.tendsto_atTop] at hFree ⊢
  intro δ hδ
  have hZ : Tendsto (fun d : ℕ => F.bound * bcDiffPrefactor F.supp.card * Real.exp (-(d : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun d : ℕ => -(d : ℝ)) atTop atBot := tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul (F.bound * bcDiffPrefactor F.supp.card)
  obtain ⟨d, hd⟩ := Filter.eventually_atTop.mp (hZ.eventually (gt_mem_nhds (half_pos hδ)))
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (eventually_boxLinkMargin hExh F.supp d)
  obtain ⟨K₂, hK₂⟩ := hFree (δ / 2) (half_pos hδ)
  refine ⟨max K₁ K₂, fun k hk => ?_⟩
  have h1 := (localBoxExpectBC_diff_free_le μ₀ φ g₀ hφ hε0 hφB hSmall (hEsub k) (U_bdry k) (ω_ext k) F
    (hK₁ k (le_trans (le_max_left _ _) hk))).trans_lt (hd d le_rfl)
  have h2 := hK₂ k (le_trans (le_max_right _ _) hk)
  rw [Real.dist_eq] at h2 ⊢
  calc _ ≤ |localBoxExpectBC μ₀ φ (lo k) (L k) (E_bdry k) (U_bdry k) (ω_ext k) F -
            localBoxExpectFree μ₀ φ g₀ (lo k) (L k) F| +
          |localBoxExpectFree μ₀ φ g₀ (lo k) (L k) F - localInfExpect μ₀ φ g₀ F| := abs_sub_le _ _ _
    _ < δ / 2 + δ / 2 := add_lt_add h1 h2
    _ = δ := add_halves δ

/-- Centered lower corner `-(L / 2)` for embedding `Λ_{L - 2}` inside `T⁴(L)`. -/
def torusCenterLo (L : ℕ) : SiteZ4 := fun _ => -((L / 2 : ℕ) : ℤ)

/-- **Periodic 4-Torus `T⁴(L)` vs Free Box Exponential Comparison:**
Whenever `F.supp` has margin `≥ d` inside `[torusCenterLo L, torusCenterLo L + torusInnerBoxL L]`,
`|localTorusExpect L F - localBoxExpectFree (torusCenterLo L) (torusInnerBoxL L) F| ≤
  F.bound * bcDiffPrefactor F.supp.card * exp (-d)`. -/
theorem localTorusExpect_diff_free_le (hφ : Continuous φ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hφB : ∀ x, |φ x| ≤ ε)
    (hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * ε) ≤ 1)
    {L : ℕ} [NeZero L] (hL : 4 ≤ L) (F : LocalLinkObsG G) {d : ℕ}
    (hM : BoxLinkMargin (torusCenterLo L) (torusInnerBoxL L) F.supp d) :
    |localTorusExpect μ₀ φ L F - localBoxExpectFree μ₀ φ g₀ (torusCenterLo L) (torusInnerBoxL L) F| ≤
      F.bound * bcDiffPrefactor F.supp.card * Real.exp (-(d : ℝ)) := by
  let a : TorusSite4D L := fun _ => ((L / 2 : ℕ) : ZMod L)
  have hShift : localTorusExpect μ₀ φ L F =
      glExpect (torusPlaqLattice L) μ₀ (torusPlaqPerturbOf φ)
        (fun U => F.fn (extendBoxG (torusCenterLo L) (U ∘ embBoxLinkTorus L hL) (fun _ => g₀))) := by
    have hT := (glExpect_torus_translate (L := L) μ₀ a (torusPlaqPerturbOf_shift φ a)
      (fun U => F.fn (pullbackTorusG L U))).symm
    have hFn : (fun U : TorusLink4D L → G => F.fn (pullbackTorusG L (U ∘ torusShiftLinkEquiv L a))) =
        fun U => F.fn (extendBoxG (torusCenterLo L) (U ∘ embBoxLinkTorus L hL) (fun _ => g₀)) :=
      funext fun U => F.dep _ _ fun x hx => by
        obtain ⟨e, rfl⟩ := liftLinkOfMargin hM hx
        rw [extendBoxG_apply_emb]
        dsimp only [pullbackTorusG, Function.comp_apply]
        congr 1
        apply Prod.ext; (rfl)
        funext ρ
        change ((((e.2.1 ρ).val : ℤ) + -((L / 2 : ℕ) : ℤ) : ℤ) : ZMod L) + ((L / 2 : ℕ) : ZMod L) =
          ((e.2.1 ρ).val : ZMod L)
        rw [Int.cast_add, Int.cast_neg, Int.cast_natCast, Int.cast_natCast]; ring
    exact hT.trans (congrArg (glExpect (torusPlaqLattice L) μ₀ (torusPlaqPerturbOf φ)) hFn)
  rw [hShift]
  obtain ⟨hInt, _, hBcard, hCoord⟩ := coverPlaqs4D_margin_of_boxLinkMargin hM
  set B : Finset (Link4D (torusInnerBoxL L)) := Finset.univ.filter fun e => shiftedEmbedLink4D (torusCenterLo L) e ∈ F.supp
  let P : Finset (Plaq4D' (torusInnerBoxL L)) := coverPlaqs4D B hInt
  have hPcard : P.card ≤ F.supp.card := (card_coverPlaqs4D_le B hInt).trans_eq hBcard
  have hMargin : ∀ p ∈ P, ∀ ρ : Fin 4, d ≤ (p.2.2.1 ρ).val ∧ (p.2.2.1 ρ).val + d + 2 ≤ L := fun p hp ρ => by
    rcases Finset.mem_image.mp hp with ⟨⟨e, he⟩, _, rfl⟩
    rw [coverPlaq4D_base]; dsimp only
    have hC := hCoord e he ρ; dsimp only [torusInnerBoxL] at hC; omega
  have hfDep : ∀ U V : LinkCfg G (torusInnerBoxL L),
      (∀ e ∈ (boxPlaqLattice (torusInnerBoxL L)).plaqSetEdges P, U e = V e) →
      F.fn (extendBoxG (torusCenterLo L) U (fun _ => g₀)) = F.fn (extendBoxG (torusCenterLo L) V (fun _ => g₀)) := fun U V hUV =>
    F.dep _ _ fun x hx => by
      obtain ⟨e, rfl⟩ := liftLinkOfMargin hM hx
      rw [extendBoxG_apply_emb, extendBoxG_apply_emb]
      exact hUV e (subset_plaqSetEdges_coverPlaqs4D B hInt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩))
  have hBase := glExpect_torus_diff_box_le μ₀ hL (continuous_torusPlaqPerturbOf hφ) (torusPlaqPerturbOf_dep φ)
    (torusPlaqPerturbOf_embBox φ hL) hε0 (fun _ _ => hφB _) hSmall hMargin
    (F.cont.comp (continuous_extendBoxG (torusCenterLo L) _)) F.bound_nonneg (fun _ => F.abs_le_bound _) hfDep
  exact hBase.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (bcDiffPrefactor_mono hPcard) F.bound_nonneg) (Real.exp_nonneg _))

/-- **Periodic 4-Torus `T⁴(L_k)` Convergence to the Exact Same Infinite-Volume Limit:**
For EVERY sequence `L : ℕ → ℕ` with `L k → ∞` (and `[NeZero (L k)]`), `localTorusExpect (L k) F →
localInfExpect F`. -/
theorem tendsto_localTorusExpect (hφ : Continuous φ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hφB : ∀ x, |φ x| ≤ ε)
    (hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * ε) ≤ 1)
    {L : ℕ → ℕ} [∀ k, NeZero (L k)] (hL : Tendsto L atTop atTop) (F : LocalLinkObsG G) :
    Tendsto (fun k : ℕ => localTorusExpect μ₀ φ (L k) F) atTop (𝓝 (localInfExpect μ₀ φ g₀ F)) := by
  have hExh : IsBoxExhaustion (fun k => torusCenterLo (L k)) (fun k => torusInnerBoxL (L k)) :=
    ⟨fun ρ => tendsto_atBot.mpr fun b => by
        obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hL.eventually_ge_atTop (2 * (-b).toNat + 2))
        exact Filter.eventually_atTop.mpr ⟨K, fun k hk => by have := hK k hk; dsimp only [torusCenterLo]; omega⟩,
     fun ρ => tendsto_atTop.mpr fun b => by
        obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hL.eventually_ge_atTop (2 * b.toNat + 6))
        exact Filter.eventually_atTop.mpr ⟨K, fun k hk => by have := hK k hk; dsimp only [torusCenterLo, torusInnerBoxL]; omega⟩⟩
  have hFree := tendsto_localBoxExpectFree_arbitrary_exhaustion μ₀ φ g₀ hφ hε0 hφB hSmall hExh F
  rw [Metric.tendsto_atTop] at hFree ⊢
  intro δ hδ
  have hZ : Tendsto (fun d : ℕ => F.bound * bcDiffPrefactor F.supp.card * Real.exp (-(d : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun d : ℕ => -(d : ℝ)) atTop atBot := tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul (F.bound * bcDiffPrefactor F.supp.card)
  obtain ⟨d, hd⟩ := Filter.eventually_atTop.mp (hZ.eventually (gt_mem_nhds (half_pos hδ)))
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp (eventually_boxLinkMargin hExh F.supp d)
  obtain ⟨K₂, hK₂⟩ := hFree (δ / 2) (half_pos hδ)
  obtain ⟨K₃, hK₃⟩ := Filter.eventually_atTop.mp (hL.eventually_ge_atTop 4)
  refine ⟨max (max K₁ K₂) K₃, fun k hk => ?_⟩
  have h1 := (localTorusExpect_diff_free_le μ₀ φ g₀ hφ hε0 hφB hSmall
    (hK₃ k (le_trans (le_max_right _ _) hk)) F
    (hK₁ k (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk))).trans_lt (hd d le_rfl)
  have h2 := hK₂ k (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk)
  rw [Real.dist_eq] at h2 ⊢
  calc _ ≤ |localTorusExpect μ₀ φ (L k) F - localBoxExpectFree μ₀ φ g₀ (torusCenterLo (L k)) (torusInnerBoxL (L k)) F| +
          |localBoxExpectFree μ₀ φ g₀ (torusCenterLo (L k)) (torusInnerBoxL (L k)) F - localInfExpect μ₀ φ g₀ F| :=
        abs_sub_le _ _ _
    _ < δ / 2 + δ / 2 := add_lt_add h1 h2
    _ = δ := add_halves δ

/-- Continuity of `localGibbsKernel` in the exterior configuration `ω : LinkZ4 → G` on the compact
product configuration space whenever `|φ| ≤ ε` with `84 * 2^20 * e^3 * ε ≤ 1`. -/
theorem continuous_localGibbsKernel (hφ : Continuous φ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hφB : ∀ x, |φ x| ≤ ε)
    (hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * ε) ≤ 1)
    (lo : SiteZ4) (L : Fin 4 → ℕ) (F : LocalLinkObsG G) :
    Continuous (localGibbsKernel μ₀ φ lo L F) := by
  let pinMap : (LinkZ4 → G) × LinkCfg G L → LinkCfg G L :=
    fun p => pinLinks (ℒ := boxPlaqLattice L) (boxBoundaryLinks L) (restrictBoxG lo L p.1) p.2
  have hPinCont : Continuous pinMap := continuous_pi fun e => by
    change Continuous fun p : (LinkZ4 → G) × LinkCfg G L =>
      if e ∈ boxBoundaryLinks L then p.1 (shiftedEmbedLink4D lo e) else p.2 e
    by_cases he : e ∈ boxBoundaryLinks L
    · simp only [if_pos he]; exact (continuous_apply (shiftedEmbedLink4D lo e)).comp continuous_fst
    · simp only [if_neg he]; exact (continuous_apply e).comp continuous_snd
  let extMap : (LinkZ4 → G) × LinkCfg G L → (LinkZ4 → G) :=
    fun p => extendBoxG lo (pinMap p) p.1
  have hExtCont : Continuous extMap := continuous_pi fun x => by
    classical
    change Continuous fun p : (LinkZ4 → G) × LinkCfg G L =>
      if h : ∃ e : Link4D L, shiftedEmbedLink4D lo e = x then pinMap p (Classical.choose h) else p.1 x
    by_cases h : ∃ e : Link4D L, shiftedEmbedLink4D lo e = x
    · simp only [dif_pos h]; exact (continuous_apply (Classical.choose h)).comp hPinCont
    · simp only [dif_neg h]; exact (continuous_apply x).comp continuous_fst
  let W : (LinkZ4 → G) × LinkCfg G L → ℝ :=
    fun p => glWeight (boxPlaqLattice L)
      (pinPerturb (ℒ := boxPlaqLattice L) (boxBoundaryLinks L) (restrictBoxG lo L p.1) (boxPlaqPerturbOf φ)) p.2
  have hWCont : Continuous W :=
    continuous_finsetProd _ fun q _ => continuous_const.add
      ((continuous_boxPlaqPerturbOf hφ q).comp hPinCont)
  let H : (LinkZ4 → G) × LinkCfg G L → ℝ := fun p => F.fn (extMap p) * W p
  have hHCont : Continuous H := (F.cont.comp hExtCont).mul hWCont
  have hContInt : ∀ {K : (LinkZ4 → G) × GLCfg (boxPlaqLattice L) G → ℝ}, Continuous K →
      Continuous (fun ω : LinkZ4 → G => ∫ U : GLCfg (boxPlaqLattice L) G, K (ω, U) ∂(μGLCfg (boxPlaqLattice L) μ₀)) := fun {K} hK => by
    obtain ⟨C, hC⟩ := (isCompact_range hK.norm).bddAbove
    refine MeasureTheory.continuous_of_dominated (bound := fun _ => C)
      (fun ω => (hK.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (fun ω => Filter.Eventually.of_forall fun U => hC ⟨(ω, U), rfl⟩)
      (integrable_const C)
      (Filter.Eventually.of_forall fun U => hK.comp (continuous_id.prodMk continuous_const))
  have hεlt1 : ε < 1 := by
    have h1 : (1 : ℝ) ≤ Real.exp 3 := Real.one_le_exp (by norm_num)
    nlinarith
  have hDenPos : ∀ ω : LinkZ4 → G, 0 < ∫ U : GLCfg (boxPlaqLattice L) G, W (ω, U) ∂(μGLCfg (boxPlaqLattice L) μ₀) := fun ω => by
    have hWge : ∀ U : GLCfg (boxPlaqLattice L) G, (1 - ε) ^ Fintype.card (Plaq4D' L) ≤ W (ω, U) := fun U => by
      change (1 - ε) ^ Fintype.card (Plaq4D' L) ≤ ∏ q : Plaq4D' L, (1 + boxPlaqPerturbOf φ q (pinMap (ω, U)))
      rw [← Finset.card_univ, ← Finset.prod_const]
      refine Finset.prod_le_prod (fun _ _ => by linarith) fun q _ => ?_
      have hb := hφB (pinMap (ω, U) (SU2D4Coupled.plaqEdge1 q), pinMap (ω, U) (SU2D4Coupled.plaqEdge2 q),
        pinMap (ω, U) (SU2D4Coupled.plaqEdge3 q), pinMap (ω, U) (SU2D4Coupled.plaqEdge4 q))
      unfold boxPlaqPerturbOf; linarith [(abs_le.mp hb).1]
    have hIntW : Integrable (fun U : GLCfg (boxPlaqLattice L) G => W (ω, U)) (μGLCfg (boxPlaqLattice L) μ₀) :=
      integrable_of_continuous_glCfg (boxPlaqLattice L) μ₀ (hWCont.comp (continuous_const.prodMk continuous_id))
    have hIntC : Integrable (fun _ : GLCfg (boxPlaqLattice L) G => (1 - ε) ^ Fintype.card (Plaq4D' L))
        (μGLCfg (boxPlaqLattice L) μ₀) := integrable_const _
    have hLe := MeasureTheory.integral_mono hIntC hIntW hWge
    rw [integral_const, probReal_univ, one_smul] at hLe
    exact lt_of_lt_of_le (pow_pos (by linarith) _) hLe
  exact (hContInt hHCont).div (hContInt hWCont) fun ω => (hDenPos ω).ne'

/-- Automatic integrability of `localGibbsKernel` against EVERY probability measure `ν` on
`LinkZ4 → G`, discharged directly from continuity on the compact space `LinkZ4 → G`. -/
lemma integrable_localGibbsKernel (hφ : Continuous φ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hφB : ∀ x, |φ x| ≤ ε)
    (hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * ε) ≤ 1)
    (lo : SiteZ4) (L : Fin 4 → ℕ) (F : LocalLinkObsG G)
    (ν : Measure (LinkZ4 → G)) [IsProbabilityMeasure ν] :
    Integrable (localGibbsKernel μ₀ φ lo L F) ν :=
  (continuous_localGibbsKernel μ₀ φ hφ hε0 hφB hSmall lo L F).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- **DLR Uniqueness (At Most One Infinite-Volume DLR Gibbs State) in the Small-`β` Window:**
For ANY probability measure `ν` on `LinkZ4 → G` (`[IsProbabilityMeasure ν]`) satisfying the
finite-box Dobrushin–Lanford–Ruelle (DLR) equation
`∫ ω, F.fn ω ∂ν = ∫ ω, localGibbsKernel μ₀ φ (lo k) (L k) F ω ∂ν` along a box exhaustion
`IsBoxExhaustion lo L`, `∫ ω, F.fn ω ∂ν = localInfExpect μ₀ φ g₀ F`.
Integrability of the finite-box kernel is discharged automatically from compactness. -/
theorem dlr_unique_gibbs_state_of_localPlaq (hφ : Continuous φ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hφB : ∀ x, |φ x| ≤ ε)
    (hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * ε) ≤ 1)
    {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ} (hExh : IsBoxExhaustion lo L)
    (ν : Measure (LinkZ4 → G)) [IsProbabilityMeasure ν]
    (F : LocalLinkObsG G)
    (hDLR : ∀ k, ∫ ω, F.fn ω ∂ν = ∫ ω, localGibbsKernel μ₀ φ (lo k) (L k) F ω ∂ν) :
    ∫ ω, F.fn ω ∂ν = localInfExpect μ₀ φ g₀ F := by
  have hInt : ∀ k, Integrable (localGibbsKernel μ₀ φ (lo k) (L k) F) ν := fun k =>
    integrable_localGibbsKernel μ₀ φ hφ hε0 hφB hSmall (lo k) (L k) F ν
  have hFree := tendsto_localBoxExpectFree_arbitrary_exhaustion μ₀ φ g₀ hφ hε0 hφB hSmall hExh F
  have hPick : ∀ n : ℕ, ∃ k : ℕ, n ≤ k ∧ BoxLinkMargin (lo k) (L k) F.supp n := fun n => by
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (eventually_boxLinkMargin hExh F.supp n)
    exact ⟨max n K, le_max_left _ _, hK (max n K) (le_max_right _ _)⟩
  choose seq hGe hMarg using hPick
  have hSeqTop : Tendsto seq atTop atTop := tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => hn.trans (hGe n)⟩
  exact dlr_integral_eq_of_uniform_bc_limit ν
    (K := fun n => localGibbsKernel μ₀ φ (lo (seq n)) (L (seq n)) F)
    (a := fun n => localBoxExpectFree μ₀ φ g₀ (lo (seq n)) (L (seq n)) F)
    (d := id) (C := F.bound * bcDiffPrefactor F.supp.card)
    (fun n => hInt (seq n)) (fun n => hDLR (seq n))
    (fun n ω => localBoxExpectBC_diff_free_le μ₀ φ g₀ hφ hε0 hφB hSmall Finset.Subset.rfl
      (restrictBoxG (lo (seq n)) (L (seq n)) ω) ω F (hMarg n))
    tendsto_id (hFree.comp hSeqTop)

/-- Any two probability measures satisfying the finite-box DLR equations agree on EVERY
bounded continuous local link observable `F : LocalLinkObsG G` (at most one DLR Gibbs state). -/
theorem dlr_gibbs_measures_agree_on_localObs (hφ : Continuous φ)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hφB : ∀ x, |φ x| ≤ ε)
    (hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * ε) ≤ 1)
    {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ} (hExh : IsBoxExhaustion lo L)
    (ν₁ ν₂ : Measure (LinkZ4 → G)) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
    (F : LocalLinkObsG G)
    (hDLR₁ : ∀ k, ∫ ω, F.fn ω ∂ν₁ = ∫ ω, localGibbsKernel μ₀ φ (lo k) (L k) F ω ∂ν₁)
    (hDLR₂ : ∀ k, ∫ ω, F.fn ω ∂ν₂ = ∫ ω, localGibbsKernel μ₀ φ (lo k) (L k) F ω ∂ν₂) :
    ∫ ω, F.fn ω ∂ν₁ = ∫ ω, F.fn ω ∂ν₂ := by
  obtain ⟨g₀⟩ : Nonempty G := by
    by_contra h; rw [not_nonempty_iff] at h
    have h1 : μ₀ Set.univ = 1 := measure_univ; rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1; exact zero_ne_one h1
  exact (dlr_unique_gibbs_state_of_localPlaq μ₀ φ g₀ hφ hε0 hφB hSmall hExh ν₁ F hDLR₁).trans
    (dlr_unique_gibbs_state_of_localPlaq μ₀ φ g₀ hφ hε0 hφB hSmall hExh ν₂ F hDLR₂).symm

end
end SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb
