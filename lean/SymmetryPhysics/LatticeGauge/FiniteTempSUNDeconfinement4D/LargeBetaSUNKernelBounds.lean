/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.LargeBetaSUNRingBound

/-!
# Large-`β_t` Off-Central Even-Sublattice Bound (`p_bad_even_le`)

Establishes the volume-uniform per-tile decay bound for the even-sublattice off-central holonomy
event on `S¹_{N_τ} × (ZMod (2 * M))³` for all `N ≥ 2`, `N_τ ≥ 1`, `M ≥ 2 * N + 2`, `β_t ≥ 1`,
and `β_s ≥ 0` (retaining all spatial plaquettes):
`(𝔼[1_{badEvenSiteEvent}])^{1/M³} ≤ exp(48 N_τ β_s) * sunBadSiteBaseConst Nτ N * β_t^{-(N - 1)}`.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D

open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUNTemporal
open SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
open MeasureTheory
open scoped BigOperators Matrix Real

noncomputable section

private def torusSiteRingEquiv (M : ℕ) :
    (ZMod (2 * M) × ZMod (2 * M)) × ZMod (2 * M) ≃ TorusSite (2 * M) where
  toFun p a := match a with
    | 0 => p.2
    | 1 => p.1.1
    | 2 => p.1.2
  invFun x := ((x 1, x 2), x 0)
  left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
  right_inv x := funext fun a => by fin_cases a <;> rfl

private def siteRingFiberEquiv (M N : ℕ) :
    (TorusSite (2 * M) → CompactSU N) ≃ᵐ
      ((ZMod (2 * M) × ZMod (2 * M)) → (ZMod (2 * M) → CompactSU N)) where
  toFun W y j := W (torusSiteRingEquiv M (y, j))
  invFun V x := V (x 1, x 2) (x 0)
  left_inv W := funext fun x => congrArg W ((torusSiteRingEquiv M).right_inv x)
  right_inv _ := funext fun ⟨_, _⟩ => funext fun _ => rfl
  measurable_toFun := measurable_pi_lambda _ fun _y => measurable_pi_lambda _ fun _j =>
    measurable_pi_apply _
  measurable_invFun := measurable_pi_lambda _ fun x =>
    (measurable_pi_apply (x 0)).comp (measurable_pi_apply (x 1, x 2))

private lemma mp_siteRingFiberEquiv_symm (M N : ℕ) [NeZero M] :
    MeasurePreserving (siteRingFiberEquiv M N).symm
      (Measure.pi fun _ : ZMod (2 * M) × ZMod (2 * M) =>
        Measure.pi fun _ : ZMod (2 * M) => suNHaarMeasure N)
      (μSite (2 * M) N) := by
  refine ⟨(siteRingFiberEquiv M N).symm.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (siteRingFiberEquiv M N).symm.measurable (MeasurableSet.univ_pi hs)]
  let sR : ZMod (2 * M) × ZMod (2 * M) → Set (ZMod (2 * M) → CompactSU N) :=
    fun y => Set.univ.pi fun j => s (torusSiteRingEquiv M (y, j))
  have hPre : (siteRingFiberEquiv M N).symm ⁻¹' (Set.univ.pi s) = Set.univ.pi sR := by
    ext V
    simp only [Set.mem_preimage, Set.mem_univ_pi, siteRingFiberEquiv, sR,
      MeasurableEquiv.symm_mk, MeasurableEquiv.coe_mk]
    exact ⟨fun h y j => by simpa [torusSiteRingEquiv] using h (torusSiteRingEquiv M (y, j)),
      fun h x => by
        have hx := h (x 1, x 2) (x 0)
        have hEq : torusSiteRingEquiv M ((x 1, x 2), x 0) = x := (torusSiteRingEquiv M).right_inv x
        rwa [hEq] at hx⟩
  rw [hPre, Measure.pi_pi]
  simp_rw [sR, Measure.pi_pi]
  rw [← Fintype.prod_prod_type']
  exact Fintype.prod_equiv (torusSiteRingEquiv M) _ _ fun _ => rfl

/-- Even-sublattice bad-holonomy event on `S¹_{N_τ} × (ZMod (2 * M))³`. -/
def badEvenSiteEvent (Nτ M N : ℕ) [NeZero N] : Set (SUNTorusConfig Nτ (2 * M) N) :=
  { U | ∀ x : TorusSite (2 * M), (∀ a : Fin 3, (x a).val % 2 = 0) →
    sunTorusPolyakovHol U x ∈ badRegion N (sectorRadius2 N) }

/-- Explicit positive constant for `p_bad_even_le` (independent of torus size `M`). -/
def sunBadSiteBaseConst (Nτ N : ℕ) : ℝ :=
  (bondDiagBadConst Nτ N) ^ 2 * (max (suNLinkIntegralConst N) 1) ^ (22 * Nτ) *
    ((sunDenomLowerConst Nτ N) ^ 8)⁻¹

lemma sunBadSiteBaseConst_pos {Nτ N : ℕ} [NeZero Nτ] (hN : 2 ≤ N) :
    0 < sunBadSiteBaseConst Nτ N := by
  have h1 := bondDiagBadConst_pos (Nτ := Nτ) hN
  have h2 := sunDenomLowerConst_pos (Nτ := Nτ) hN
  unfold sunBadSiteBaseConst; positivity

/-- **Headline Chessboard Input A (`p_bad_even_le`):**
for all `N ≥ 2`, `N_τ ≥ 1`, `M ≥ 2 * N + 2`, `β_t ≥ 1`, and `β_s ≥ 0` (with all spatial
plaquettes kept),
`(𝔼_{per, 2M}[1_{badEvenSiteEvent}])^{1 / M³} ≤ exp(48 N_τ β_s) * sunBadSiteBaseConst Nτ N * β_t^{-(N - 1)}`. -/
theorem p_bad_even_le {Nτ M N : ℕ} [NeZero Nτ] [NeZero M] [NeZero N]
    (hN : 2 ≤ N) (hM : 2 * N + 2 ≤ M) {βt βs : ℝ} (hβt : 1 ≤ βt) (hβs : 0 ≤ βs) :
    (sunPerExpectR Nτ (2 * M) N βt βs ((badEvenSiteEvent Nτ M N).indicator 1)) ^ (1 / ((M ^ 3 : ℕ) : ℝ)) ≤
      Real.exp (48 * (Nτ : ℝ) * βs) * sunBadSiteBaseConst Nτ N * βt ^ (-((N - 1 : ℕ) : ℝ)) := by
  have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hNτ : 0 < Nτ := Nat.pos_of_ne_zero (NeZero.ne Nτ)
  have hβpos : 0 < βt := by linarith
  have h2M_card : (2 * M) ^ 3 = 8 * M ^ 3 := by ring
  let Ev : Finset (TorusSite (2 * M)) := Finset.univ.filter fun x => ∀ a : Fin 3, (x a).val % 2 = 0
  have hEvCard : Ev.card = M ^ 3 := by
    let φ : (Fin 3 → Fin M) → TorusSite (2 * M) := fun u a => ((2 * (u a).1 : ℕ) : ZMod (2 * M))
    have hImg : Finset.univ.image φ = Ev := by
      ext x; simp only [Ev, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨u, rfl⟩ a
        have hlt : 2 * (u a).1 < 2 * M := by have := (u a).isLt; omega
        dsimp only [φ]; rw [ZMod.val_natCast_of_lt hlt]; omega
      · intro hEven
        refine ⟨fun a => ⟨(x a).val / 2, by have := ZMod.val_lt (x a); omega⟩, funext fun a => ?_⟩
        have hev := hEven a
        dsimp only [φ]
        rw [show 2 * ((x a).val / 2) = (x a).val by omega, ZMod.natCast_zmod_val]
    have hInj : Function.Injective φ := fun u v huv => funext fun a => by
      have ha := congrArg ZMod.val (congrFun huv a)
      have hu : 2 * (u a).1 < 2 * M := by have := (u a).isLt; omega
      have hv : 2 * (v a).1 < 2 * M := by have := (v a).isLt; omega
      dsimp only [φ] at ha
      rw [ZMod.val_natCast_of_lt hu, ZMod.val_natCast_of_lt hv] at ha
      exact Fin.ext (by omega)
    rw [← hImg, Finset.card_image_of_injective _ hInj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hNotEvCard : (Finset.univ.filter fun x : TorusSite (2 * M) =>
      ¬ (∀ a : Fin 3, (x a).val % 2 = 0)).card = 7 * M ^ 3 := by
    have hSum : (Finset.univ.filter fun x : TorusSite (2 * M) =>
          ∀ a : Fin 3, (x a).val % 2 = 0).card +
        (Finset.univ.filter fun x : TorusSite (2 * M) =>
          ¬ (∀ a : Fin 3, (x a).val % 2 = 0)).card =
        (Finset.univ : Finset (TorusSite (2 * M))).card := by
      simpa [Finset.sum_const, smul_eq_mul, mul_one] using
        Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (TorusSite (2 * M))))
          (p := fun x => ∀ a : Fin 3, (x a).val % 2 = 0) (f := fun _ => (1 : ℕ))
    have hTot : (Finset.univ : Finset (TorusSite (2 * M))).card = 8 * M ^ 3 := by
      simp [TorusSite, ZMod.card]; ring
    dsimp only [Ev] at hEvCard; omega
  let S_W : Set (TorusSite (2 * M) → CompactSU N) :=
    { W | ∀ x ∈ Ev, W x ∈ badRegion N (sectorRadius2 N) }
  have hMeasBad : MeasurableSet (badRegion N (sectorRadius2 N)) := by
    have hEq : badRegion N (sectorRadius2 N) =
        ⋂ k : ZMod N, { g : CompactSU N | sectorRadius2 N ≤ hsDist N g (suNCenterElem N k) } := by
      ext g; simp [badRegion]
    rw [hEq]
    exact MeasurableSet.iInter fun k =>
      (isClosed_le continuous_const (continuous_hsDist_right N _)).measurableSet
  have hMeasSW : MeasurableSet S_W := by
    have hEq : S_W = ⋂ x ∈ Ev, (fun W : TorusSite (2 * M) → CompactSU N => W x) ⁻¹'
        badRegion N (sectorRadius2 N) := by
      ext W; simp [S_W]
    rw [hEq]; exact Finset.measurableSet_biInter _ fun x _ => hMeasBad.preimage (measurable_pi_apply x)
  have hMeasE : MeasurableSet (badEvenSiteEvent Nτ M N) := by
    have hEq : badEvenSiteEvent Nτ M N =
        (fun U : SUNTorusConfig Nτ (2 * M) N => fun x => sunTorusPolyakovHol U x) ⁻¹' S_W := by
      ext U; simp [badEvenSiteEvent, S_W, Ev]
    rw [hEq]
    exact hMeasSW.preimage (measurable_pi_lambda _ fun x => (continuous_sunTorusPolyakovHol x).measurable)
  have hBetaS := sunPerExpectR_betaS_le (Nτ := Nτ) (L := 2 * M) (N := N) βt hβs
    (f := (badEvenSiteEvent Nτ M N).indicator 1)
    (fun U => Set.indicator_nonneg (fun _ _ => zero_le_one) U)
    ((integrable_const (1 : ℝ)).indicator hMeasE)
  have hNumEq : (∫ U : SUNTorusConfig Nτ (2 * M) N,
        sunTorusAnisoWeight N βt 0 U * (badEvenSiteEvent Nτ M N).indicator 1 U ∂(μSUNTorus Nτ (2 * M) N)) =
      ∫ W : TorusSite (2 * M) → CompactSU N,
        (∏ x : TorusSite (2 * M), ∏ i : Fin 3, bondKernel Nτ N βt (W x) (W (stepTorus x i))) *
          S_W.indicator 1 W ∂(μSite (2 * M) N) := by
    have hIndEq : ∀ U : SUNTorusConfig Nτ (2 * M) N,
          (badEvenSiteEvent Nτ M N).indicator (1 : SUNTorusConfig Nτ (2 * M) N → ℝ) U =
        S_W.indicator (1 : (TorusSite (2 * M) → CompactSU N) → ℝ)
          (fun x => sunTorusPolyakovHol U x) := fun U => by
      by_cases hU : U ∈ badEvenSiteEvent Nτ M N
      · have hW : (fun x => sunTorusPolyakovHol U x) ∈ S_W := fun x hx =>
          hU x (Finset.mem_filter.mp hx).2
        simp [hU, hW]
      · have hW : (fun x => sunTorusPolyakovHol U x) ∉ S_W := fun hW => hU fun x hx =>
          hW x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
        simp [hU, hW]
    simp_rw [hIndEq]
    exact integral_sunTorusAnisoWeight_betaS0 βt
      (aestronglyMeasurable_const.indicator hMeasSW)
      ⟨1, fun W => by by_cases h : W ∈ S_W <;> simp [h]⟩
  let B_bad : ℝ := (bondDiagBadConst Nτ N) ^ 2 *
    βt ^ (-((((Nτ - 1) * (N * N - 1) : ℕ) : ℝ)) - 2 * ((N - 1 : ℕ) : ℝ)) * Real.exp (2 * (Nτ : ℝ) * βt)
  let B_gen : ℝ := ((max (suNLinkIntegralConst N) 1) ^ (Nτ - 1)) ^ 2 *
    βt ^ (-((((Nτ - 1) * (N * N - 1) : ℕ) : ℝ))) * Real.exp (2 * (Nτ : ℝ) * βt)
  have hPtAxis12 : ∀ W : TorusSite (2 * M) → CompactSU N,
      (∏ x : TorusSite (2 * M), ∏ i : Fin 3, bondKernel Nτ N βt (W x) (W (stepTorus x i))) *
          S_W.indicator 1 W ≤
        (B_bad ^ (M ^ 3) * B_gen ^ (7 * M ^ 3)) *
          ∏ x : TorusSite (2 * M), bondKernel Nτ N βt (W x) (W (stepTorus x 0)) := fun W => by
    by_cases hW : W ∈ S_W
    · rw [Set.indicator_of_mem hW, Pi.one_apply, mul_one]
      have hSplit3 : (∏ x : TorusSite (2 * M), ∏ i : Fin 3, bondKernel Nτ N βt (W x) (W (stepTorus x i))) =
          (∏ x : TorusSite (2 * M), bondKernel Nτ N βt (W x) (W (stepTorus x 0))) *
          (∏ x : TorusSite (2 * M), bondKernel Nτ N βt (W x) (W (stepTorus x 1))) *
          (∏ x : TorusSite (2 * M), bondKernel Nτ N βt (W x) (W (stepTorus x 2))) := by
        simp_rw [Fin.prod_univ_three, Finset.prod_mul_distrib]
      have hAxisCS : ∀ i : Fin 3,
          (∏ x : TorusSite (2 * M), bondKernel Nτ N βt (W x) (W (stepTorus x i))) ≤
            ∏ x : TorusSite (2 * M), bondKernel Nτ N βt (W x) (W x) := fun i => by
        have hSq : (∏ x : TorusSite (2 * M), bondKernel Nτ N βt (W x) (W (stepTorus x i))) ^ 2 ≤
            (∏ x : TorusSite (2 * M), bondKernel Nτ N βt (W x) (W x)) ^ 2 := by
          rw [← Finset.prod_pow, sq,
            show (∏ x : TorusSite (2 * M), bondKernel Nτ N βt (W x) (W x)) *
                (∏ x : TorusSite (2 * M), bondKernel Nτ N βt (W x) (W x)) =
                (∏ x : TorusSite (2 * M), bondKernel Nτ N βt (W x) (W x)) *
                (∏ x : TorusSite (2 * M), bondKernel Nτ N βt (W (stepTorus x i)) (W (stepTorus x i))) by
              refine congrArg _ ?_
              let eStep : TorusSite (2 * M) ≃ TorusSite (2 * M) :=
                { toFun := fun x => stepTorus x i
                  invFun := fun x => unstepTorus x i
                  left_inv := fun x => unstepTorus_stepTorus x i
                  right_inv := fun x => stepTorus_unstepTorus x i }
              exact (Fintype.prod_equiv eStep _ _ fun _ => rfl).symm,
            ← Finset.prod_mul_distrib]
          exact Finset.prod_le_prod (fun _ _ => sq_nonneg _) fun x _ =>
            bondKernel_cauchy_schwarz hβpos.le _ _
        have hL0 : 0 ≤ ∏ x : TorusSite (2 * M), bondKernel Nτ N βt (W x) (W (stepTorus x i)) :=
          Finset.prod_nonneg fun _ _ => (bondKernel_pos Nτ N βt _ _).le
        have hR0 : 0 ≤ ∏ x : TorusSite (2 * M), bondKernel Nτ N βt (W x) (W x) :=
          Finset.prod_nonneg fun _ _ => (bondKernel_pos Nτ N βt _ _).le
        nlinarith
      have h12 : (∏ x : TorusSite (2 * M), bondKernel Nτ N βt (W x) (W (stepTorus x 1))) *
          (∏ x : TorusSite (2 * M), bondKernel Nτ N βt (W x) (W (stepTorus x 2))) ≤
          ∏ x : TorusSite (2 * M), (bondKernel Nτ N βt (W x) (W x)) ^ 2 := by
        rw [Finset.prod_pow, sq]
        exact mul_le_mul (hAxisCS 1) (hAxisCS 2)
          (Finset.prod_nonneg fun _ _ => (bondKernel_pos Nτ N βt _ _).le)
          (Finset.prod_nonneg fun _ _ => (bondKernel_pos Nτ N βt _ _).le)
      have hDiagLe : (∏ x : TorusSite (2 * M), (bondKernel Nτ N βt (W x) (W x)) ^ 2) ≤
          B_bad ^ (M ^ 3) * B_gen ^ (7 * M ^ 3) := by
        rw [← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (TorusSite (2 * M)))
          (fun x => ∀ a : Fin 3, (x a).val % 2 = 0)]
        refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ => sq_nonneg _)
          (by dsimp only [B_bad]; have := bondDiagBadConst_pos (Nτ := Nτ) hN; positivity)
        · calc _ ≤ ∏ _x ∈ Ev, B_bad := Finset.prod_le_prod (fun _ _ => sq_nonneg _) fun x hx => by
                have hb := bondKernel_diag_bad_le (Nτ := Nτ) hN hβpos (hW x hx)
                have hsq := pow_le_pow_left₀ (bondKernel_pos Nτ N βt _ _).le hb 2
                refine hsq.trans_eq ?_
                dsimp only [B_bad]
                rw [mul_pow, mul_pow, ← Real.rpow_natCast (βt ^ _), ← Real.rpow_mul hβpos.le,
                  ← Real.exp_nat_mul]
                refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl (congrArg (βt ^ ·) ?_))
                  (congrArg Real.exp ?_)
                · push_cast; ring
                · push_cast; ring
            _ = B_bad ^ (M ^ 3) := by rw [Finset.prod_const, hEvCard]
        · calc _ ≤ ∏ _x ∈ Finset.univ.filter (fun x : TorusSite (2 * M) =>
                ¬ (∀ a : Fin 3, (x a).val % 2 = 0)), B_gen :=
                Finset.prod_le_prod (fun _ _ => sq_nonneg _) fun x _ => by
                  have hg := bondKernel_le_general (Nτ := Nτ) hN hβpos (W x) (W x)
                  have hsq := pow_le_pow_left₀ (bondKernel_pos Nτ N βt _ _).le hg 2
                  refine hsq.trans ?_
                  dsimp only [B_gen]
                  rw [mul_pow, mul_pow, ← Real.rpow_natCast (βt ^ _), ← Real.rpow_mul hβpos.le,
                    ← Real.exp_nat_mul]
                  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                    (pow_le_pow_left₀ (by have := suNLinkIntegralConst_pos hN; positivity)
                      (pow_le_pow_left₀ (suNLinkIntegralConst_pos hN).le
                        (le_max_left (suNLinkIntegralConst N) (1 : ℝ)) _) 2)
                    (Real.rpow_pos_of_pos hβpos _).le) (Real.exp_pos _).le).trans_eq ?_
                  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) rfl (congrArg (βt ^ ·) ?_))
                    (congrArg Real.exp ?_)
                  · push_cast; ring
                  · push_cast; ring
            _ = B_gen ^ (7 * M ^ 3) := by rw [Finset.prod_const, hNotEvCard]
      rw [hSplit3, mul_assoc, mul_comm]
      exact mul_le_mul_of_nonneg_right (h12.trans hDiagLe)
        (Finset.prod_nonneg fun _ _ => (bondKernel_pos Nτ N βt _ _).le)
    · rw [Set.indicator_of_notMem hW, mul_zero]
      dsimp only [B_bad, B_gen]
      have h1 := bondDiagBadConst_pos (Nτ := Nτ) hN
      exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => (bondKernel_pos Nτ N βt _ _).le)
  have hRingsInt : (∫ W : TorusSite (2 * M) → CompactSU N,
        ∏ x : TorusSite (2 * M), bondKernel Nτ N βt (W x) (W (stepTorus x 0)) ∂(μSite (2 * M) N)) =
      (∫ v : ZMod (2 * M) → CompactSU N,
        ∏ j : ZMod (2 * M), bondKernel Nτ N βt (v j) (v (j + 1))
        ∂(Measure.pi fun _ : ZMod (2 * M) => suNHaarMeasure N)) ^ (4 * M ^ 2) := by
    rw [← (mp_siteRingFiberEquiv_symm M N).integral_comp'
      (g := fun W => ∏ x : TorusSite (2 * M), bondKernel Nτ N βt (W x) (W (stepTorus x 0)))]
    have hProdFact : ∀ V : (ZMod (2 * M) × ZMod (2 * M)) → (ZMod (2 * M) → CompactSU N),
        (∏ x : TorusSite (2 * M), bondKernel Nτ N βt ((siteRingFiberEquiv M N).symm V x)
          ((siteRingFiberEquiv M N).symm V (stepTorus x 0))) =
        ∏ y : ZMod (2 * M) × ZMod (2 * M), ∏ j : ZMod (2 * M),
          bondKernel Nτ N βt (V y j) (V y (j + 1)) := fun V => by
      rw [← Fintype.prod_equiv (torusSiteRingEquiv M)
        (fun p => bondKernel Nτ N βt ((siteRingFiberEquiv M N).symm V (torusSiteRingEquiv M p))
          ((siteRingFiberEquiv M N).symm V (stepTorus (torusSiteRingEquiv M p) 0)))
        (fun x => bondKernel Nτ N βt ((siteRingFiberEquiv M N).symm V x)
          ((siteRingFiberEquiv M N).symm V (stepTorus x 0))) (fun _ => rfl),
        Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun ⟨y₁, y₂⟩ _ => Finset.prod_congr rfl fun j _ => ?_
      have h1 : (siteRingFiberEquiv M N).symm V (torusSiteRingEquiv M ((y₁, y₂), j)) = V (y₁, y₂) j := rfl
      have h2 : (siteRingFiberEquiv M N).symm V (stepTorus (torusSiteRingEquiv M ((y₁, y₂), j)) 0) =
          V (y₁, y₂) (j + 1) := by
        simp [siteRingFiberEquiv, stepTorus, torusSiteRingEquiv]
      rw [h1, h2]
    simp_rw [hProdFact]
    rw [MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun (_ : ZMod (2 * M) × ZMod (2 * M)) (v : ZMod (2 * M) → CompactSU N) =>
        ∏ j : ZMod (2 * M), bondKernel Nτ N βt (v j) (v (j + 1)))]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_prod, ZMod.card]
    congr 1; ring
  have hInt0 : Integrable (fun W : TorusSite (2 * M) → CompactSU N =>
      ∏ x : TorusSite (2 * M), bondKernel Nτ N βt (W x) (W (stepTorus x 0))) (μSite (2 * M) N) := by
    refine Integrable.mono' (integrable_const ((Real.exp (|βt|) ^ Nτ) ^ ((2 * M) ^ 3)))
      (continuous_finsetProd _ fun x _ => continuous_bondKernel_comp βt
        (continuous_apply x) (continuous_apply (stepTorus x 0))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun W => ?_)
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => (bondKernel_pos Nτ N βt _ _).le)]
    calc _ ≤ ∏ _x : TorusSite (2 * M), Real.exp (|βt|) ^ Nτ :=
          Finset.prod_le_prod (fun _ _ => (bondKernel_pos Nτ N βt _ _).le) fun _ _ =>
            bondKernel_le_exp_abs βt _ _
      _ = (Real.exp (|βt|) ^ Nτ) ^ ((2 * M) ^ 3) := by simp [TorusSite, ZMod.card]
  have hIntAll : Integrable (fun W : TorusSite (2 * M) → CompactSU N =>
      (∏ x : TorusSite (2 * M), ∏ i : Fin 3, bondKernel Nτ N βt (W x) (W (stepTorus x i))) *
        S_W.indicator 1 W) (μSite (2 * M) N) := by
    have hC : Continuous (fun W : TorusSite (2 * M) → CompactSU N =>
        ∏ x : TorusSite (2 * M), ∏ i : Fin 3, bondKernel Nτ N βt (W x) (W (stepTorus x i))) :=
      continuous_finsetProd _ fun x _ => continuous_finsetProd _ fun i _ =>
        continuous_bondKernel_comp βt (continuous_apply x) (continuous_apply (stepTorus x i))
    refine Integrable.mono' (integrable_const (((Real.exp (|βt|) ^ Nτ) ^ 3) ^ ((2 * M) ^ 3)))
      (hC.aestronglyMeasurable.mul (aestronglyMeasurable_const.indicator hMeasSW))
      (Filter.Eventually.of_forall fun W => ?_)
    have hnn : 0 ≤ (∏ x : TorusSite (2 * M), ∏ i : Fin 3,
          bondKernel Nτ N βt (W x) (W (stepTorus x i))) * S_W.indicator 1 W :=
      mul_nonneg (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
        (bondKernel_pos Nτ N βt _ _).le) (Set.indicator_nonneg (fun _ _ => zero_le_one) W)
    rw [Real.norm_of_nonneg hnn]
    have hInd1 : S_W.indicator (1 : (TorusSite (2 * M) → CompactSU N) → ℝ) W ≤ 1 := by
      by_cases h : W ∈ S_W <;> simp [h]
    refine (mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ =>
      (bondKernel_pos Nτ N βt _ _).le) hInd1).trans ?_
    calc _ ≤ ∏ _x : TorusSite (2 * M), (Real.exp (|βt|) ^ Nτ) ^ 3 :=
          Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => (bondKernel_pos Nτ N βt _ _).le)
            fun _ _ => (Finset.prod_le_prod (fun _ _ => (bondKernel_pos Nτ N βt _ _).le) fun _ _ =>
              bondKernel_le_exp_abs βt _ _).trans_eq (by simp)
      _ = ((Real.exp (|βt|) ^ Nτ) ^ 3) ^ ((2 * M) ^ 3) := by simp [TorusSite, ZMod.card]
  have hNumLe : (∫ U : SUNTorusConfig Nτ (2 * M) N,
        sunTorusAnisoWeight N βt 0 U * (badEvenSiteEvent Nτ M N).indicator 1 U ∂(μSUNTorus Nτ (2 * M) N)) ≤
      (B_bad ^ (M ^ 3) * B_gen ^ (7 * M ^ 3)) *
        ((max (suNLinkIntegralConst N) 1) ^ (2 * M * Nτ) *
          βt ^ (-((((2 * M * Nτ - 1) * (N * N - 1) : ℕ) : ℝ) / 2)) *
          Real.exp ((2 * M : ℕ) * (Nτ : ℝ) * βt)) ^ (4 * M ^ 2) := by
    rw [hNumEq]
    refine (integral_mono hIntAll (hInt0.const_mul _) hPtAxis12).trans ?_
    rw [integral_const_mul, hRingsInt]
    refine mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (integral_nonneg fun _ => Finset.prod_nonneg fun _ _ => (bondKernel_pos Nτ N βt _ _).le)
        (integral_ring_bondKernel_le hN hβpos) _) ?_
    dsimp only [B_bad, B_gen]; have := bondDiagBadConst_pos (Nτ := Nτ) hN; positivity
  have hDenGe := sunPerZ_betaS0_ge (Nτ := Nτ) (L := 2 * M) hN hβt
  rw [h2M_card] at hDenGe
  have hExpect0Le : sunPerExpectR Nτ (2 * M) N βt 0 ((badEvenSiteEvent Nτ M N).indicator 1) ≤
      (sunBadSiteBaseConst Nτ N * βt ^ (-((N - 1 : ℕ) : ℝ))) ^ (M ^ 3) := by
    unfold sunPerExpectR
    have hDenPos : 0 < (sunDenomLowerConst Nτ N *
        βt ^ (-((((3 * Nτ - 2) * (N * N - 1) : ℕ) : ℝ) / 2)) *
        Real.exp (3 * (Nτ : ℝ) * βt)) ^ (8 * M ^ 3) := by
      have := sunDenomLowerConst_pos (Nτ := Nτ) hN; positivity
    refine (div_le_div₀ (by dsimp only [B_bad, B_gen]; have := bondDiagBadConst_pos (Nτ := Nτ) hN; positivity)
      hNumLe hDenPos hDenGe).trans ?_
    dsimp only [B_bad, B_gen]
    simp only [mul_pow, ← pow_mul, ← Real.exp_nat_mul]
    have hRPow : ∀ (a : ℝ) (k : ℕ), (βt ^ a) ^ k = βt ^ (a * (k : ℝ)) := fun a k => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hβpos.le]
    simp_rw [hRPow]
    have hExpCancel :
        Real.exp ((M ^ 3 : ℕ) * (2 * (Nτ : ℝ) * βt)) *
          Real.exp ((7 * M ^ 3 : ℕ) * (2 * (Nτ : ℝ) * βt)) *
          Real.exp ((4 * M ^ 2 : ℕ) * ((2 * M : ℕ) * (Nτ : ℝ) * βt)) =
        Real.exp ((8 * M ^ 3 : ℕ) * (3 * (Nτ : ℝ) * βt)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
    have hBetaRatio :
        βt ^ ((-((((Nτ - 1) * (N * N - 1) : ℕ) : ℝ)) - 2 * ((N - 1 : ℕ) : ℝ)) * (M ^ 3 : ℕ)) *
          βt ^ (-((((Nτ - 1) * (N * N - 1) : ℕ) : ℝ)) * (7 * M ^ 3 : ℕ)) *
          βt ^ (-((((2 * M * Nτ - 1) * (N * N - 1) : ℕ) : ℝ) / 2) * (4 * M ^ 2 : ℕ)) /
          βt ^ (-((((3 * Nτ - 2) * (N * N - 1) : ℕ) : ℝ) / 2) * (8 * M ^ 3 : ℕ)) ≤
        βt ^ (-((N - 1 : ℕ) : ℝ) * (M ^ 3 : ℕ)) := by
      rw [← Real.rpow_add hβpos, ← Real.rpow_add hβpos, ← Real.rpow_sub hβpos]
      refine Real.rpow_le_rpow_of_exponent_le hβt ?_
      have hN1 : ((N * N - 1 : ℕ) : ℝ) = ((N - 1 : ℕ) : ℝ) * ((N : ℝ) + 1) := by
        have hEq : N * N - 1 = (N - 1) * (N + 1) := by
          have : (N - 1) * (N + 1) + 1 = N * N := by
            cases N with | zero => omega | succ k => simp; ring
          omega
        rw [hEq]; push_cast; ring
      have hSub1 : ((3 * Nτ - 2 : ℕ) : ℝ) = 3 * ((Nτ - 1 : ℕ) : ℝ) + 1 := by
        have : 3 * Nτ - 2 = 3 * (Nτ - 1) + 1 := by omega
        exact_mod_cast this
      have hSub2 : ((2 * M * Nτ - 1 : ℕ) : ℝ) =
          2 * (M : ℝ) * ((Nτ - 1 : ℕ) : ℝ) + 2 * (M : ℝ) - 1 := by
        have h1 : 2 * M * Nτ - 1 + 1 = 2 * M * (Nτ - 1) + 2 * M := by
          have : 2 * M * (Nτ - 1) + 2 * M = 2 * M * Nτ := by
            cases Nτ with | zero => omega | succ k => simp; ring
          omega
        have h2 : ((2 * M * Nτ - 1 : ℕ) : ℝ) + 1 =
            2 * (M : ℝ) * ((Nτ - 1 : ℕ) : ℝ) + 2 * (M : ℝ) := by
          exact_mod_cast h1
        linarith
      have hCancel :
          (-((((Nτ - 1) * (N * N - 1) : ℕ) : ℝ)) - 2 * ((N - 1 : ℕ) : ℝ)) * (M ^ 3 : ℕ) +
            -((((Nτ - 1) * (N * N - 1) : ℕ) : ℝ)) * (7 * M ^ 3 : ℕ) +
            -((((2 * M * Nτ - 1) * (N * N - 1) : ℕ) : ℝ) / 2) * (4 * M ^ 2 : ℕ) -
            -((((3 * Nτ - 2) * (N * N - 1) : ℕ) : ℝ) / 2) * (8 * M ^ 3 : ℕ) =
          -(2 * (M : ℝ) ^ 2 * ((N - 1 : ℕ) : ℝ) * ((M : ℝ) - ((N : ℝ) + 1))) := by
        push_cast; rw [hSub1, hSub2, hN1]; ring
      rw [hCancel]
      have hMge : (M : ℝ) / 2 ≤ (M : ℝ) - ((N : ℝ) + 1) := by
        have : (2 * N + 2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
        linarith
      have hProd := mul_le_mul_of_nonneg_left hMge
        (by positivity : (0 : ℝ) ≤ 2 * (M : ℝ) ^ 2 * ((N - 1 : ℕ) : ℝ))
      push_cast; linarith
    have hConstLe :
        ((bondDiagBadConst Nτ N) ^ (2 * M ^ 3) *
          (max (suNLinkIntegralConst N) 1) ^ ((Nτ - 1) * 2 * (7 * M ^ 3)) *
          (max (suNLinkIntegralConst N) 1) ^ (2 * M * Nτ * (4 * M ^ 2))) /
          (sunDenomLowerConst Nτ N) ^ (8 * M ^ 3) ≤
        (sunBadSiteBaseConst Nτ N) ^ (M ^ 3) := by
      rw [mul_assoc, ← pow_add]
      have hExpC : (Nτ - 1) * 2 * (7 * M ^ 3) + 2 * M * Nτ * (4 * M ^ 2) ≤ 22 * Nτ * M ^ 3 := by
        have h1 : (Nτ - 1) * 2 * (7 * M ^ 3) ≤ 14 * Nτ * M ^ 3 := by
          have : Nτ - 1 ≤ Nτ := Nat.sub_le _ _
          nlinarith
        have h2 : 2 * M * Nτ * (4 * M ^ 2) = 8 * Nτ * M ^ 3 := by ring
        linarith
      have hPowC : (max (suNLinkIntegralConst N) 1) ^
            ((Nτ - 1) * 2 * (7 * M ^ 3) + 2 * M * Nτ * (4 * M ^ 2)) ≤
          (max (suNLinkIntegralConst N) 1) ^ (22 * Nτ * M ^ 3) :=
        pow_le_pow_right₀ (le_max_right _ _) hExpC
      have hDpos : 0 < (sunDenomLowerConst Nτ N) ^ (8 * M ^ 3) :=
        pow_pos (sunDenomLowerConst_pos hN) _
      refine (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hPowC (by have := bondDiagBadConst_pos (Nτ := Nτ) hN; positivity))
        hDpos.le).trans_eq ?_
      unfold sunBadSiteBaseConst
      rw [mul_pow, mul_pow, inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, div_eq_mul_inv]
    have hExpPos : 0 < Real.exp ((8 * M ^ 3 : ℕ) * (3 * (Nτ : ℝ) * βt)) := Real.exp_pos _
    have hRearr :
        ((bondDiagBadConst Nτ N) ^ (2 * M ^ 3) *
            βt ^ ((-((((Nτ - 1) * (N * N - 1) : ℕ) : ℝ)) - 2 * ((N - 1 : ℕ) : ℝ)) * (M ^ 3 : ℕ)) *
            Real.exp ((M ^ 3 : ℕ) * (2 * (Nτ : ℝ) * βt)) *
          ((max (suNLinkIntegralConst N) 1) ^ ((Nτ - 1) * 2 * (7 * M ^ 3)) *
            βt ^ (-((((Nτ - 1) * (N * N - 1) : ℕ) : ℝ)) * (7 * M ^ 3 : ℕ)) *
            Real.exp ((7 * M ^ 3 : ℕ) * (2 * (Nτ : ℝ) * βt))) *
          ((max (suNLinkIntegralConst N) 1) ^ (2 * M * Nτ * (4 * M ^ 2)) *
            βt ^ (-((((2 * M * Nτ - 1) * (N * N - 1) : ℕ) : ℝ) / 2) * (4 * M ^ 2 : ℕ)) *
            Real.exp ((4 * M ^ 2 : ℕ) * ((2 * M : ℕ) * (Nτ : ℝ) * βt)))) /
          ((sunDenomLowerConst Nτ N) ^ (8 * M ^ 3) *
            βt ^ (-((((3 * Nτ - 2) * (N * N - 1) : ℕ) : ℝ) / 2) * (8 * M ^ 3 : ℕ)) *
            Real.exp ((8 * M ^ 3 : ℕ) * (3 * (Nτ : ℝ) * βt))) =
        (((bondDiagBadConst Nτ N) ^ (2 * M ^ 3) *
            (max (suNLinkIntegralConst N) 1) ^ ((Nτ - 1) * 2 * (7 * M ^ 3)) *
            (max (suNLinkIntegralConst N) 1) ^ (2 * M * Nτ * (4 * M ^ 2))) /
          (sunDenomLowerConst Nτ N) ^ (8 * M ^ 3)) *
        (βt ^ ((-((((Nτ - 1) * (N * N - 1) : ℕ) : ℝ)) - 2 * ((N - 1 : ℕ) : ℝ)) * (M ^ 3 : ℕ)) *
            βt ^ (-((((Nτ - 1) * (N * N - 1) : ℕ) : ℝ)) * (7 * M ^ 3 : ℕ)) *
            βt ^ (-((((2 * M * Nτ - 1) * (N * N - 1) : ℕ) : ℝ) / 2) * (4 * M ^ 2 : ℕ)) /
          βt ^ (-((((3 * Nτ - 2) * (N * N - 1) : ℕ) : ℝ) / 2) * (8 * M ^ 3 : ℕ))) := by
      have h1 : Real.exp ((M ^ 3 : ℕ) * (2 * (Nτ : ℝ) * βt)) *
          Real.exp ((7 * M ^ 3 : ℕ) * (2 * (Nτ : ℝ) * βt)) *
          Real.exp ((4 * M ^ 2 : ℕ) * ((2 * M : ℕ) * (Nτ : ℝ) * βt)) /
          Real.exp ((8 * M ^ 3 : ℕ) * (3 * (Nτ : ℝ) * βt)) = 1 := by
        rw [hExpCancel, div_self hExpPos.ne']
      calc _ = (((bondDiagBadConst Nτ N) ^ (2 * M ^ 3) *
              (max (suNLinkIntegralConst N) 1) ^ ((Nτ - 1) * 2 * (7 * M ^ 3)) *
              (max (suNLinkIntegralConst N) 1) ^ (2 * M * Nτ * (4 * M ^ 2))) /
            (sunDenomLowerConst Nτ N) ^ (8 * M ^ 3)) *
          (βt ^ ((-((((Nτ - 1) * (N * N - 1) : ℕ) : ℝ)) - 2 * ((N - 1 : ℕ) : ℝ)) * (M ^ 3 : ℕ)) *
              βt ^ (-((((Nτ - 1) * (N * N - 1) : ℕ) : ℝ)) * (7 * M ^ 3 : ℕ)) *
              βt ^ (-((((2 * M * Nτ - 1) * (N * N - 1) : ℕ) : ℝ) / 2) * (4 * M ^ 2 : ℕ)) /
            βt ^ (-((((3 * Nτ - 2) * (N * N - 1) : ℕ) : ℝ) / 2) * (8 * M ^ 3 : ℕ))) *
          (Real.exp ((M ^ 3 : ℕ) * (2 * (Nτ : ℝ) * βt)) *
            Real.exp ((7 * M ^ 3 : ℕ) * (2 * (Nτ : ℝ) * βt)) *
            Real.exp ((4 * M ^ 2 : ℕ) * ((2 * M : ℕ) * (Nτ : ℝ) * βt)) /
            Real.exp ((8 * M ^ 3 : ℕ) * (3 * (Nτ : ℝ) * βt))) := by ring
        _ = _ := by rw [h1, mul_one]
    rw [hRearr]
    exact mul_le_mul hConstLe hBetaRatio (by positivity)
      (by have := sunBadSiteBaseConst_pos (Nτ := Nτ) hN; positivity)
  have hComb : sunPerExpectR Nτ (2 * M) N βt βs ((badEvenSiteEvent Nτ M N).indicator 1) ≤
      (Real.exp (48 * (Nτ : ℝ) * βs) * sunBadSiteBaseConst Nτ N * βt ^ (-((N - 1 : ℕ) : ℝ))) ^ (M ^ 3) := by
    refine hBetaS.trans ((mul_le_mul_of_nonneg_left hExpect0Le (Real.exp_pos _).le).trans_eq ?_)
    have hExpPow : Real.exp (6 * (Nτ : ℝ) * (((2 * M) ^ 3 : ℕ) : ℝ) * βs) =
        (Real.exp (48 * (Nτ : ℝ) * βs)) ^ (M ^ 3) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [hExpPow, ← mul_pow]; congr 1; ring
  have hM3pos : (0 : ℝ) < ((M ^ 3 : ℕ) : ℝ) := by positivity
  have hE0 : 0 ≤ sunPerExpectR Nτ (2 * M) N βt βs ((badEvenSiteEvent Nτ M N).indicator 1) :=
    div_nonneg (integral_nonneg fun U => mul_nonneg (sunTorusAnisoWeight_pos N βt βs U).le
      (Set.indicator_nonneg (fun _ _ => zero_le_one) U)) (sunPerZ_pos Nτ (2 * M) N βt βs).le
  calc (sunPerExpectR Nτ (2 * M) N βt βs ((badEvenSiteEvent Nτ M N).indicator 1)) ^
          (1 / ((M ^ 3 : ℕ) : ℝ))
      ≤ ((Real.exp (48 * (Nτ : ℝ) * βs) * sunBadSiteBaseConst Nτ N *
          βt ^ (-((N - 1 : ℕ) : ℝ))) ^ (M ^ 3)) ^ (1 / ((M ^ 3 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow hE0 hComb (by positivity)
    _ = Real.exp (48 * (Nτ : ℝ) * βs) * sunBadSiteBaseConst Nτ N * βt ^ (-((N - 1 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by have := sunBadSiteBaseConst_pos (Nτ := Nτ) hN; positivity),
          mul_one_div_cancel hM3pos.ne', Real.rpow_one]

end

end SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D
