/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.LargeBetaSUNEdgeJump

/-!
# 3D Peierls Contour Sum for Large-`β_t` Continuous `SU(N)` Deconfinement

Sums the single-contour chessboard bound `sunPer_contourLabelEvent_prob_le`
(`LargeBetaSUNEdgeJump.lean`) over 3D plaquette-connected contours (`Box3Contours.lean`) to prove
volume-uniform single-site off-central suppression (`sunPer_badSite_prob_le`) and two-site
sector-disagreement suppression (`sunPer_diffSector_prob_le`) in the anisotropic high-temperature
regime `β_s ≥ 0`, `β_t ≥ sunBetaDeconf Nτ N βs`, `M ≥ 2 * N + 2` (all spatial plaquettes retained).
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D

open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUND4Coupled
open SymmetryPhysics.LatticeGauge.SUNTemporal
open SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
open MeasureTheory
open scoped BigOperators Matrix Real

noncomputable section

/-! ### 3. Headline Peierls Bounds: Single-Site Bad Probability & Two-Site Disagreement -/

/-- **Uniform Single-Site Off-Central Bound:**
for all `N ≥ 2`, `N_τ ≥ 1`, `M ≥ 2 * N + 2`, `β_s ≥ 0`, `β_t ≥ sunBetaDeconf Nτ N βs`, and
`x ∈ (ZMod (2 * M))³`, `ℙ(W_x ∈ badRegion) ≤ 1 / (16 * N)`. -/
theorem sunPer_badSite_prob_le {Nτ M N : ℕ} [NeZero Nτ] [NeZero M] [NeZero N]
    (hN : 2 ≤ N) (hM : 2 * N + 2 ≤ M) {βt βs : ℝ} (hβs : 0 ≤ βs) (hβt : sunBetaDeconf Nτ N βs ≤ βt)
    (x : TorusSite (2 * M)) :
    sunPerExpectR Nτ (2 * M) N βt βs
        ({ U : SUNTorusConfig Nτ (2 * M) N | sunTorusPolyakovHol U x ∈ badRegion N (sectorRadius2 N) }.indicator 1) ≤
      1 / (16 * (N : ℝ)) :=
  (sunPer_badSite_prob_le_pBad βt βs x).trans (p_bad_le_inv_16N_of_ge_sunBetaDeconf hN hM hβs hβt)

/-- Event that `W_x` and `W_y` lie in two distinct `sectorRadius2` center balls. -/
def diffSectorEvent {Nτ M N : ℕ} [NeZero N] (x y : TorusSite (2 * M)) :
    Set (SUNTorusConfig Nτ (2 * M) N) :=
  { U | ∃ j k : ZMod N, j ≠ k ∧
    sunTorusPolyakovHol U x ∈ sectorBall N (sectorRadius2 N) j ∧
    sunTorusPolyakovHol U y ∈ sectorBall N (sectorRadius2 N) k }

lemma measurableSet_diffSectorEvent {Nτ M N : ℕ} [NeZero Nτ] [NeZero M] [NeZero N]
    (x y : TorusSite (2 * M)) :
    MeasurableSet (diffSectorEvent (Nτ := Nτ) (M := M) (N := N) x y) := by
  have hEq : diffSectorEvent (Nτ := Nτ) (M := M) (N := N) x y =
      ⋃ j : ZMod N, ⋃ k ∈ Finset.univ.filter (fun k : ZMod N => j ≠ k),
        ((fun U => sunTorusPolyakovHol U x) ⁻¹' sectorBall N (sectorRadius2 N) j) ∩
        ((fun U => sunTorusPolyakovHol U y) ⁻¹' sectorBall N (sectorRadius2 N) k) := by
    ext U
    simp only [diffSectorEvent, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_preimage, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, k, hne, hx, hy⟩ => ⟨j, k, hne, hx, hy⟩,
      fun ⟨j, k, hne, hx, hy⟩ => ⟨j, k, hne, hx, hy⟩⟩
  rw [hEq]
  refine MeasurableSet.iUnion fun j => Finset.measurableSet_biUnion _ fun k _ => ?_
  exact ((isOpen_sectorBall N (sectorRadius2 N) j).measurableSet.preimage
    (continuous_sunTorusPolyakovHol x).measurable).inter
    ((isOpen_sectorBall N (sectorRadius2 N) k).measurableSet.preimage
    (continuous_sunTorusPolyakovHol y).measurable)

private lemma box3Comp_mem_frontierClusters' {M : ℕ} {S : Finset (Box3Edge M)}
    {e₀ r : Box3Edge M} (hr : r ∈ box3Comp S e₀) :
    box3Comp S e₀ ∈ frontierClusters box3EdgeNbrs Finset.univ {r} (box3Comp S e₀).card := by
  set Γ := box3Comp S e₀
  refine mem_frontierClusters_iff.mpr ⟨Finset.subset_univ _, rfl, fun q hq => ?_⟩
  refine ⟨r, hr, Finset.mem_singleton_self r, ?_⟩
  have h1 := (mem_box3Comp_iff.mp hr).2
  have h2 := (mem_box3Comp_iff.mp hq).2
  have hPath : Relation.ReflTransGen (adjIn box3EdgeNbrs S) r q :=
    (reflTransGen_box3_symm h1).trans h2
  have hLift : ∀ {b}, Relation.ReflTransGen (adjIn box3EdgeNbrs S) r b →
      Relation.ReflTransGen (adjIn box3EdgeNbrs Γ) r b := by
    intro b hp; induction hp with
    | refl => exact .refl
    | @tail a c hpa hac ih =>
      have haΓ : a ∈ Γ := mem_box3Comp_iff.mpr ⟨hac.1, h1.trans hpa⟩
      have hcΓ : c ∈ Γ := mem_box3Comp_iff.mpr ⟨hac.2.1, (h1.trans hpa).tail hac⟩
      exact ih.tail ⟨haΓ, hcΓ, hac.2.2⟩
  exact hLift hPath

/-- **Uniform Two-Site Sector-Disagreement Peierls Bound:**
for all `N ≥ 2`, `N_τ ≥ 1`, `M ≥ 2 * N + 2`, `β_s ≥ 0`, `β_t ≥ sunBetaDeconf Nτ N βs`, and
`x, y ∈ (ZMod (2 * M))³`, `ℙ(diffSectorEvent x y) ≤ 1 / (16 * N)`. -/
theorem sunPer_diffSector_prob_le {Nτ M N : ℕ} [NeZero Nτ] [NeZero M] [NeZero N]
    (hN : 2 ≤ N) (hM : 2 * N + 2 ≤ M) {βt βs : ℝ} (hβs : 0 ≤ βs) (hβt : sunBetaDeconf Nτ N βs ≤ βt)
    (x y : TorusSite (2 * M)) :
    sunPerExpectR Nτ (2 * M) N βt βs ((diffSectorEvent (Nτ := Nτ) (M := M) (N := N) x y).indicator 1) ≤
      1 / (16 * (N : ℝ)) := by
  classical
  set Emax : ℕ := Fintype.card (Box3Edge (2 * M))
  set bx : Box3Site (2 * M) := torusToBox3 x
  set by_ : Box3Site (2 * M) := torusToBox3 y
  have hCover : ∀ U ∈ diffSectorEvent (Nτ := Nτ) (M := M) (N := N) x y,
      ∃ m ∈ Finset.Icc 1 Emax,
      ∃ r ∈ nearBox3Edges bx by_ m,
      ∃ Γ ∈ frontierClusters box3EdgeNbrs Finset.univ {r} m,
      ∃ ℓ : { e // e ∈ Γ } → Bool ⊕ ZMod Nτ,
        U ∈ contourLabelEvent (Nτ := Nτ) (M := M) (N := N) Γ ℓ := by
    rintro U ⟨jx, jy, hneXY, hxJ, hyJ⟩
    let σ : Box3Site (2 * M) → ZMod N := fun s =>
      if h : ∃ k : ZMod N, sunTorusPolyakovHol U (box3ToTorus s) ∈ sectorBall N (sectorRadius2 N) k
      then Classical.choose h else 0
    have hDisj2 : ∀ {j k : ZMod N}, j ≠ k → Disjoint (sectorBall N (sectorRadius2 N) j)
        (sectorBall N (sectorRadius2 N) k) := fun {j k} hjk =>
      sectorBall_disjoint hN (by unfold sectorRadius2; linarith [centerDist_pos hN]) hjk
    have hSpinOf : ∀ (s : Box3Site (2 * M)) (k : ZMod N),
        sunTorusPolyakovHol U (box3ToTorus s) ∈ sectorBall N (sectorRadius2 N) k → σ s = k := fun s k hk => by
      have hEx : ∃ j : ZMod N, sunTorusPolyakovHol U (box3ToTorus s) ∈ sectorBall N (sectorRadius2 N) j := ⟨k, hk⟩
      simp only [σ, dif_pos hEx]
      by_contra hne
      exact Set.disjoint_left.mp (hDisj2 hne) (Classical.choose_spec hEx) hk
    have hSpinNe : σ bx ≠ σ by_ := by
      rw [hSpinOf bx jx (by simpa [bx, box3ToTorus_torusToBox3] using hxJ),
        hSpinOf by_ jy (by simpa [by_, box3ToTorus_torusToBox3] using hyJ)]
      exact hneXY
    rcases exists_separating_comp σ hSpinNe with ⟨e₀, he₀, hSep⟩
    set Γ := box3Comp (box3GradSupp σ) e₀
    set cΓ : Box3Edge (2 * M) → ZMod N := fun e => if e ∈ Γ then box3Grad σ e else 0
    have hCoc : IsBox3Cocycle cΓ := isBox3Cocycle_restrict_comp σ he₀
    have he₀Γ : e₀ ∈ Γ := mem_box3Comp_iff.mpr ⟨he₀, .refl⟩
    have hm1 : 1 ≤ Γ.card := Finset.card_pos.mpr ⟨e₀, he₀Γ⟩
    have hmMax : Γ.card ≤ Emax := Finset.card_le_univ Γ
    have hSuppInt : box3GradSupp (box3Integrate cΓ) = Γ := by
      ext e
      simp only [box3GradSupp, Finset.mem_filter, Finset.mem_univ, true_and,
        box3Grad_box3Integrate hCoc, cΓ]
      constructor
      · intro hnz; by_contra hnot; exact hnz (if_neg hnot)
      · intro heΓ; rw [if_pos heΓ]
        exact (Finset.mem_filter.mp (mem_box3Comp_iff.mp heΓ).1).2
    rcases exists_edge_near_of_spin_ne (box3Integrate cΓ) hSep with ⟨r, hrSupp, hrDist⟩
    rw [hSuppInt] at hrSupp hrDist
    have hrNear : r ∈ nearBox3Edges bx by_ Γ.card := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrDist⟩
    have hFC : Γ ∈ frontierClusters box3EdgeNbrs Finset.univ {r} Γ.card :=
      box3Comp_mem_frontierClusters' hrSupp
    have hEdgeLabel : ∀ e : { e // e ∈ Γ }, ∃ ℓ : Bool ⊕ ZMod Nτ, U ∈ edgeBadEvent e.1 ℓ := fun ⟨e, he⟩ => by
      have hGradNe : box3Grad σ e ≠ 0 := (Finset.mem_filter.mp (mem_box3Comp_iff.mp he).1).2
      have hSpinEdge : σ e.src ≠ σ e.dst := (sub_ne_zero.mp hGradNe).symm
      by_cases hSrcBad : sunTorusPolyakovHol U (box3ToTorus e.src) ∈ badRegion N (sectorRadius2 N)
      · exact ⟨Sum.inl false, hSrcBad⟩
      · by_cases hDstBad : sunTorusPolyakovHol U (box3ToTorus e.dst) ∈ badRegion N (sectorRadius2 N)
        · exact ⟨Sum.inl true, hDstBad⟩
        · simp only [badRegion, Set.mem_ofPred_eq, not_forall, not_le] at hSrcBad hDstBad
          rcases hSrcBad with ⟨j₁, hj₁⟩
          rcases hDstBad with ⟨j₂, hj₂⟩
          have hne12 : j₁ ≠ j₂ := by
            rw [← hSpinOf e.src j₁ hj₁, ← hSpinOf e.dst j₂ hj₂]; exact hSpinEdge
          have hj₂' : sunTorusPolyakovHol U (stepTorus (box3ToTorus e.src) e.1.2) ∈
              sectorBall N (sectorRadius2 N) j₂ := by rwa [← box3ToTorus_dst_eq_stepTorus]
          rcases exists_tempPlaq_bad_of_sector_jump hN U (box3ToTorus e.src) e.1.2 hne12 hj₁ hj₂' with ⟨t, ht⟩
          exact ⟨Sum.inr t, ht⟩
    choose ℓ hℓ using hEdgeLabel
    exact ⟨Γ.card, Finset.mem_Icc.mpr ⟨hm1, hmMax⟩, r, hrNear, Γ, hFC, ℓ, Set.mem_iInter.mpr hℓ⟩
  -- Pointwise indicator union bound + integrate
  have hPt : ∀ U : SUNTorusConfig Nτ (2 * M) N,
      (diffSectorEvent (Nτ := Nτ) (M := M) (N := N) x y).indicator
          (1 : SUNTorusConfig Nτ (2 * M) N → ℝ) U ≤
      ∑ m ∈ Finset.Icc 1 Emax,
      ∑ r ∈ nearBox3Edges bx by_ m,
      ∑ Γ ∈ frontierClusters box3EdgeNbrs Finset.univ {r} m,
      ∑ ℓ : { e // e ∈ Γ } → Bool ⊕ ZMod Nτ,
        (contourLabelEvent (Nτ := Nτ) (M := M) (N := N) Γ ℓ).indicator
          (1 : SUNTorusConfig Nτ (2 * M) N → ℝ) U := fun U => by
    by_cases hU : U ∈ diffSectorEvent (Nτ := Nτ) (M := M) (N := N) x y
    · rw [Set.indicator_of_mem hU, Pi.one_apply]
      rcases hCover U hU with ⟨m, hm, r, hr, Γ, hΓ, ℓ, hℓ⟩
      have hTerm : (1 : ℝ) = (contourLabelEvent Γ ℓ).indicator (1 : SUNTorusConfig Nτ (2 * M) N → ℝ) U := by
        rw [Set.indicator_of_mem hℓ, Pi.one_apply]
      rw [hTerm]
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Set.indicator_nonneg (fun _ _ => zero_le_one) U) hm)
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) U) hr)
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ =>
        Set.indicator_nonneg (fun _ _ => zero_le_one) U) hΓ)
      exact Finset.single_le_sum (fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) U) (Finset.mem_univ ℓ)
    · rw [Set.indicator_of_notMem hU]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
          Set.indicator_nonneg (fun _ _ => zero_le_one) U
  have hIntInd : ∀ E : Set (SUNTorusConfig Nτ (2 * M) N), MeasurableSet E →
      Integrable (fun U => sunTorusAnisoWeight N βt βs U * E.indicator 1 U) (μSUNTorus Nτ (2 * M) N) := fun E hEm => by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      (continuous_sunTorusAnisoWeight (Nτ := Nτ) (L := 2 * M) N βt βs).continuousOn
    refine Integrable.mono' (integrable_const (max C 0))
      ((continuous_sunTorusAnisoWeight (Nτ := Nτ) (L := 2 * M) N βt βs).aestronglyMeasurable.mul
        (aestronglyMeasurable_const.indicator hEm))
      (Filter.Eventually.of_forall fun U => ?_)
    rw [norm_mul]
    have hI : ‖E.indicator (1 : SUNTorusConfig Nτ (2 * M) N → ℝ) U‖ ≤ 1 := by
      by_cases h : U ∈ E <;> simp [h]
    exact (mul_le_of_le_one_right (norm_nonneg _) hI).trans ((hC U (Set.mem_univ _)).trans (le_max_left _ _))
  have hExpUnion : sunPerExpectR Nτ (2 * M) N βt βs ((diffSectorEvent x y).indicator 1) ≤
      ∑ m ∈ Finset.Icc 1 Emax,
      ∑ r ∈ nearBox3Edges bx by_ m,
      ∑ Γ ∈ frontierClusters box3EdgeNbrs Finset.univ {r} m,
      ∑ ℓ : { e // e ∈ Γ } → Bool ⊕ ZMod Nτ,
        sunPerExpectR Nτ (2 * M) N βt βs ((contourLabelEvent Γ ℓ).indicator 1) := by
    unfold sunPerExpectR
    have hZpos := sunPerZ_pos Nτ (2 * M) N βt βs
    simp_rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ hZpos.le
    have hIntRHS : Integrable (fun U => sunTorusAnisoWeight N βt βs U *
        ∑ m ∈ Finset.Icc 1 Emax, ∑ r ∈ nearBox3Edges bx by_ m,
          ∑ Γ ∈ frontierClusters box3EdgeNbrs Finset.univ {r} m,
          ∑ ℓ : { e // e ∈ Γ } → Bool ⊕ ZMod Nτ, (contourLabelEvent Γ ℓ).indicator 1 U) (μSUNTorus Nτ (2 * M) N) := by
      simp_rw [Finset.mul_sum]
      exact integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
        integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
          hIntInd _ (measurableSet_contourLabelEvent _ _)
    refine (integral_mono (hIntInd _ (measurableSet_diffSectorEvent x y)) hIntRHS
      fun U => mul_le_mul_of_nonneg_left (hPt U) (sunTorusAnisoWeight_pos N βt βs U).le).trans_eq ?_
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
      integrable_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
        hIntInd _ (measurableSet_contourLabelEvent _ _)]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
      integrable_finsetSum _ fun _ _ => hIntInd _ (measurableSet_contourLabelEvent _ _)]
    refine Finset.sum_congr rfl fun _ _ => ?_
    rw [integral_finsetSum _ fun _ _ => integrable_finsetSum _ fun _ _ =>
      hIntInd _ (measurableSet_contourLabelEvent _ _)]
    refine Finset.sum_congr rfl fun _ _ => ?_
    exact integral_finsetSum _ fun _ _ => hIntInd _ (measurableSet_contourLabelEvent _ _)
  -- Evaluate the geometric Peierls sum
  set q : ℝ := 110592 * ((2 + Nτ : ℕ) : ℝ) * sunPeierlsTarget Nτ N
  have hqVal : q = 1 / (384 * (N : ℝ)) := by
    dsimp only [q]; unfold sunPeierlsTarget
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have h2pos : (0 : ℝ) < ((2 + Nτ : ℕ) : ℝ) := by positivity
    field_simp [hNpos.ne', h2pos.ne']; norm_num
  have hq0 : 0 ≤ q := by rw [hqVal]; positivity
  have hqHalf : q ≤ 1 / 2 := by
    rw [hqVal]; have hNge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hTermLe : ∀ m ∈ Finset.Icc 1 Emax,
      (∑ r ∈ nearBox3Edges bx by_ m,
        ∑ Γ ∈ frontierClusters box3EdgeNbrs Finset.univ {r} m,
        ∑ ℓ : { e // e ∈ Γ } → Bool ⊕ ZMod Nτ,
          sunPerExpectR Nτ (2 * M) N βt βs ((contourLabelEvent Γ ℓ).indicator 1)) ≤
      12 * q ^ m := fun m hm => by
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hNear : ((nearBox3Edges bx by_ m).card : ℝ) ≤ 6 * (27 : ℝ) ^ m := by
      exact_mod_cast card_nearBox3Edges_le bx by_ hm1
    have hFC : ∀ r : Box3Edge (2 * M),
        ((frontierClusters box3EdgeNbrs Finset.univ {r} m).card : ℝ) ≤ 2 * (4096 : ℝ) ^ m := fun r => by
      have h1 := card_frontierClusters_le (nbrs := box3EdgeNbrs) (D := 12)
        (fun e => card_box3EdgeNbrs_le_12 e) (Finset.univ : Finset (Box3Edge (2 * M))) m {r}
      have h2 : (2 ^ 12 : ℕ) = 4096 := by norm_num
      rw [Finset.card_singleton, pow_one, h2] at h1
      exact_mod_cast h1
    calc ∑ r ∈ nearBox3Edges bx by_ m,
            ∑ Γ ∈ frontierClusters box3EdgeNbrs Finset.univ {r} m,
            ∑ ℓ : { e // e ∈ Γ } → Bool ⊕ ZMod Nτ,
              sunPerExpectR Nτ (2 * M) N βt βs ((contourLabelEvent Γ ℓ).indicator 1)
        ≤ ∑ r ∈ nearBox3Edges bx by_ m,
            ∑ Γ ∈ frontierClusters box3EdgeNbrs Finset.univ {r} m,
            ∑ _ℓ : { e // e ∈ Γ } → Bool ⊕ ZMod Nτ, (sunPeierlsTarget Nτ N) ^ m := by
          refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun Γ hΓ => Finset.sum_le_sum fun ℓ _ => ?_
          have hCardΓ : Γ.card = m := (mem_frontierClusters_iff.mp hΓ).2.1
          rw [← hCardΓ]
          exact sunPer_contourLabelEvent_prob_le hN hM hβs hβt Γ ℓ
      _ = ∑ r ∈ nearBox3Edges bx by_ m,
            ∑ Γ ∈ frontierClusters box3EdgeNbrs Finset.univ {r} m,
              (((2 + Nτ : ℕ) : ℝ) * sunPeierlsTarget Nτ N) ^ m := by
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun Γ hΓ => ?_
          have hCardΓ : Γ.card = m := (mem_frontierClusters_iff.mp hΓ).2.1
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_sum,
            Fintype.card_bool, ZMod.card, Fintype.card_coe, hCardΓ, nsmul_eq_mul, mul_pow]
          push_cast; rfl
      _ ≤ ∑ _r ∈ nearBox3Edges bx by_ m,
            (2 * (4096 : ℝ) ^ m) * (((2 + Nτ : ℕ) : ℝ) * sunPeierlsTarget Nτ N) ^ m := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hFC r) (pow_nonneg (by have := sunPeierlsTarget_pos (Nτ := Nτ) hN; positivity) _)
      _ = ((nearBox3Edges bx by_ m).card : ℝ) *
            ((2 * (4096 : ℝ) ^ m) * (((2 + Nτ : ℕ) : ℝ) * sunPeierlsTarget Nτ N) ^ m) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (6 * (27 : ℝ) ^ m) * ((2 * (4096 : ℝ) ^ m) * (((2 + Nτ : ℕ) : ℝ) * sunPeierlsTarget Nτ N) ^ m) :=
          mul_le_mul_of_nonneg_right hNear (by have := sunPeierlsTarget_pos (Nτ := Nτ) hN; positivity)
      _ = 12 * q ^ m := by
          dsimp only [q]; rw [mul_pow, mul_pow, mul_pow]
          have h11 : (110592 : ℝ) ^ m = (27 : ℝ) ^ m * (4096 : ℝ) ^ m := by rw [← mul_pow]; norm_num
          rw [h11]; ring
  have hGeom : ∑ m ∈ Finset.Icc 1 Emax, q ^ m ≤ 2 * q := by
    have hSub : Finset.Icc 1 Emax ⊆ (Finset.range (Emax + 1)).erase 0 := fun m hm => by
      rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩
      exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
    have hLe1 : ∑ m ∈ Finset.Icc 1 Emax, q ^ m ≤ ∑ m ∈ (Finset.range (Emax + 1)).erase 0, q ^ m :=
      Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => pow_nonneg hq0 _
    have hSumEq : (∑ m ∈ (Finset.range (Emax + 1)).erase 0, q ^ m) + 1 = ∑ m ∈ Finset.range (Emax + 1), q ^ m := by
      have h0 : 0 ∈ Finset.range (Emax + 1) := Finset.mem_range.mpr (Nat.succ_pos _)
      have hAdd := Finset.add_sum_erase (Finset.range (Emax + 1)) (fun m => q ^ m) h0
      simp only [pow_zero] at hAdd; linarith
    have hRange : ∑ m ∈ Finset.range (Emax + 1), q ^ m ≤ 1 / (1 - q) := by
      rw [geom_sum_eq (by linarith)]
      have h1 : 0 < 1 - q := by linarith
      have hq_ne : q - 1 ≠ 0 := by linarith
      rw [show (q ^ (Emax + 1) - 1) / (q - 1) = (1 - q ^ (Emax + 1)) / (1 - q) by
        field_simp [h1.ne', hq_ne]; ring]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hq0 (Emax + 1)]) h1.le
    have hFrac : 1 / (1 - q) - 1 ≤ 2 * q := by
      have h1 : 0 < 1 - q := by linarith
      rw [sub_le_iff_le_add, div_le_iff₀ h1]; nlinarith
    linarith
  calc sunPerExpectR Nτ (2 * M) N βt βs ((diffSectorEvent x y).indicator 1)
      ≤ ∑ m ∈ Finset.Icc 1 Emax, 12 * q ^ m := hExpUnion.trans (Finset.sum_le_sum hTermLe)
    _ = 12 * ∑ m ∈ Finset.Icc 1 Emax, q ^ m := by rw [← Finset.mul_sum]
    _ ≤ 12 * (2 * q) := mul_le_mul_of_nonneg_left hGeom (by norm_num)
    _ = 1 / (16 * (N : ℝ)) := by
        rw [hqVal]; have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
        field_simp [hNpos.ne']; norm_num

end

end SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D
