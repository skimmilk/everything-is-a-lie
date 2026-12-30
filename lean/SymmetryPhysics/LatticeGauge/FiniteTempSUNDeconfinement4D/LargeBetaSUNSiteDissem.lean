/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.LargeBetaSUNKernelBounds

/-!
# 3D Tile Dissemination for Off-Central Polyakov Holonomies

Combines `sunTorus_chessboard_3d_indicator` (`Chessboard3D.lean`) with 8-class parity pigeonholing
and exact 3D spatial translation invariance (`sunPerExpectR_shift3`) to convert `p_bad_even_le`
into arbitrary-subset off-central probability bounds:

1. `sunPer_badEvenSubset_prob_le`: any even-sublattice subset `B` has probability `≤ p_bad ^ |B|`.
2. `sunPer_badSite_prob_le_pBad`: single-site off-central probability `≤ p_bad`.
3. `sunPer_badSiteSet_prob_le`: any site set `S` has joint off-central probability `≤ p_bad ^ (|S| / 8)`.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D

open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUNTemporal
open SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
open MeasureTheory
open scoped BigOperators Matrix Real

noncomputable section

/-! ### 1. 3D Torus Translation & Parity Helpers -/

/-- 3D spatial torus shift `x ↦ x + v`. -/
def shiftTorusConfig3 {Nτ L N : ℕ} (v : TorusSite L) :
    SUNTorusConfig Nτ L N ≃ᵐ SUNTorusConfig Nτ L N :=
  ((shiftTorusConfig 0 (v 0)).trans (shiftTorusConfig 1 (v 1))).trans (shiftTorusConfig 2 (v 2))

lemma shiftTorusConfig3_time {Nτ L N : ℕ} (v : TorusSite L) (U : SUNTorusConfig Nτ L N)
    (t : ZMod Nτ) (x : TorusSite L) :
    shiftTorusConfig3 v U (.time t x) = U (.time t (x + v)) := by
  have hSite : shiftSite1 0 (v 0) (shiftSite1 1 (v 1) (shiftSite1 2 (v 2) x)) = x + v := by
    funext a; fin_cases a <;> simp [shiftSite1]
  change U (.time t (shiftSite1 0 (v 0) (shiftSite1 1 (v 1) (shiftSite1 2 (v 2) x)))) = _
  rw [hSite]

lemma shiftTorusConfig3_polyakovHol {Nτ L N : ℕ} (v : TorusSite L) (U : SUNTorusConfig Nτ L N)
    (x : TorusSite L) :
    sunTorusPolyakovHol (shiftTorusConfig3 v U) x = sunTorusPolyakovHol U (x + v) := by
  unfold sunTorusPolyakovHol
  exact SUND4Coupled.prodPath_congr fun k => shiftTorusConfig3_time v U (k.1 : ZMod Nτ) x

lemma shiftTorusConfig3_tempPlaqHol {Nτ L N : ℕ} (v : TorusSite L) (U : SUNTorusConfig Nτ L N)
    (t : ZMod Nτ) (x : TorusSite L) (i : Fin 3) :
    sunTorusPlaqHol (shiftTorusConfig3 v U) (.temp t x i) =
      sunTorusPlaqHol U (.temp t (x + v) i) := by
  have hSite : shiftSite1 0 (v 0) (shiftSite1 1 (v 1) (shiftSite1 2 (v 2) x)) = x + v := by
    funext a; fin_cases a <;> simp [shiftSite1]
  unfold shiftTorusConfig3
  rw [MeasurableEquiv.trans_apply, MeasurableEquiv.trans_apply,
    sunTorusPlaqHol_shift, sunTorusPlaqHol_shift, sunTorusPlaqHol_shift]
  simp only [shiftPlaq1, Equiv.coe_fn_mk, hSite]

lemma sunPerExpectR_shift3 {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] (v : TorusSite L)
    (βt βs : ℝ) (F : SUNTorusConfig Nτ L N → ℝ) :
    sunPerExpectR Nτ L N βt βs (fun U => F (shiftTorusConfig3 v U)) = sunPerExpectR Nτ L N βt βs F := by
  unfold shiftTorusConfig3
  simp_rw [MeasurableEquiv.trans_apply]
  rw [sunPerExpectR_shift (a := 0) (F := fun U => F (shiftTorusConfig 2 (v 2) (shiftTorusConfig 1 (v 1) U))),
    sunPerExpectR_shift (a := 1) (F := fun U => F (shiftTorusConfig 2 (v 2) U)),
    sunPerExpectR_shift (a := 2)]

lemma zmod_add_one_val_mod_two {M : ℕ} [NeZero M] (u : ZMod (2 * M)) :
    (u + 1).val % 2 = (u.val + 1) % 2 := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hlt := ZMod.val_lt u
  have h1 : (1 : ZMod (2 * M)).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  rw [ZMod.val_add, h1]
  exact Nat.mod_mod_of_dvd (u.val + 1) ⟨M, rfl⟩

lemma zmod_sub_one_val_odd_of_even {M : ℕ} [NeZero M] {u : ZMod (2 * M)} (hu : u.val % 2 = 0) :
    (u - 1).val % 2 = 1 := by
  have h := zmod_add_one_val_mod_two (u - 1)
  rw [sub_add_cancel, hu] at h
  omega

lemma sunPerExpectR_indicator_le_one {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] (βt βs : ℝ)
    (E : Set (SUNTorusConfig Nτ L N)) (hEm : MeasurableSet E) :
    sunPerExpectR Nτ L N βt βs (E.indicator 1) ≤ 1 := by
  unfold sunPerExpectR
  have hZpos := sunPerZ_pos Nτ L N βt βs
  rw [div_le_one hZpos]
  have hIntW : Integrable (sunTorusAnisoWeight N βt βs) (μSUNTorus Nτ L N) :=
    (continuous_sunTorusAnisoWeight (Nτ := Nτ) (L := L) N βt βs).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hIntL : Integrable (fun U => sunTorusAnisoWeight N βt βs U * E.indicator 1 U) (μSUNTorus Nτ L N) := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      (continuous_sunTorusAnisoWeight (Nτ := Nτ) (L := L) N βt βs).continuousOn
    refine Integrable.mono' (integrable_const (max C 0))
      ((continuous_sunTorusAnisoWeight (Nτ := Nτ) (L := L) N βt βs).aestronglyMeasurable.mul
        (aestronglyMeasurable_const.indicator hEm))
      (Filter.Eventually.of_forall fun U => ?_)
    rw [norm_mul]
    have h1 : ‖E.indicator (1 : SUNTorusConfig Nτ L N → ℝ) U‖ ≤ 1 := by by_cases h : U ∈ E <;> simp [h]
    exact (mul_le_of_le_one_right (norm_nonneg _) h1).trans ((hC U (Set.mem_univ _)).trans (le_max_left _ _))
  refine integral_mono hIntL hIntW fun U => ?_
  by_cases hU : U ∈ E
  · simp [hU]
  · simp [hU, (sunTorusAnisoWeight_pos N βt βs U).le]

lemma sunPerExpectR_indicator_mono {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] (βt βs : ℝ)
    {E₁ E₂ : Set (SUNTorusConfig Nτ L N)} (h1 : MeasurableSet E₁) (h2 : MeasurableSet E₂)
    (hSub : E₁ ⊆ E₂) :
    sunPerExpectR Nτ L N βt βs (E₁.indicator 1) ≤ sunPerExpectR Nτ L N βt βs (E₂.indicator 1) := by
  unfold sunPerExpectR
  refine div_le_div_of_nonneg_right ?_ (sunPerZ_pos Nτ L N βt βs).le
  have hInt : ∀ E : Set (SUNTorusConfig Nτ L N), MeasurableSet E →
      Integrable (fun U => sunTorusAnisoWeight N βt βs U * E.indicator 1 U) (μSUNTorus Nτ L N) := fun E hEm => by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      (continuous_sunTorusAnisoWeight (Nτ := Nτ) (L := L) N βt βs).continuousOn
    refine Integrable.mono' (integrable_const (max C 0))
      ((continuous_sunTorusAnisoWeight (Nτ := Nτ) (L := L) N βt βs).aestronglyMeasurable.mul
        (aestronglyMeasurable_const.indicator hEm))
      (Filter.Eventually.of_forall fun U => ?_)
    rw [norm_mul]
    have hI : ‖E.indicator (1 : SUNTorusConfig Nτ L N → ℝ) U‖ ≤ 1 := by by_cases h : U ∈ E <;> simp [h]
    exact (mul_le_of_le_one_right (norm_nonneg _) hI).trans ((hC U (Set.mem_univ _)).trans (le_max_left _ _))
  refine integral_mono (hInt E₁ h1) (hInt E₂ h2) fun U =>
    mul_le_mul_of_nonneg_left ?_ (sunTorusAnisoWeight_pos N βt βs U).le
  by_cases hU : U ∈ E₁
  · simp [hU, hSub hU]
  · simp only [Set.indicator_of_notMem hU]; exact Set.indicator_nonneg (fun _ _ => zero_le_one) U

lemma measurableSet_badRegion (N : ℕ) [NeZero N] (r : ℝ) :
    MeasurableSet (badRegion N r) := by
  have hEq : badRegion N r =
      ⋂ k : ZMod N, { g : CompactSU N | r ≤ hsDist N g (suNCenterElem N k) } := by
    ext g; simp [badRegion]
  rw [hEq]
  exact MeasurableSet.iInter fun k =>
    (isClosed_le continuous_const (continuous_hsDist_right N _)).measurableSet

/-! ### 2. Tile Dissemination for Off-Central Polyakov Holonomies -/

/-- Even corner of tile `c ∈ (ZMod (2 * M))³` reached by `tileMap3 c` from site `0`. -/
def evenCorner {M : ℕ} (c : TorusSite (2 * M)) : TorusSite (2 * M) :=
  fun a => if (c a).val % 2 = 0 then c a else c a + 1

lemma evenCorner_val_mod_two {M : ℕ} [NeZero M] (c : TorusSite (2 * M)) (a : Fin 3) :
    ((evenCorner c) a).val % 2 = 0 := by
  dsimp only [evenCorner]; split_ifs with h
  · exact h
  · rw [zmod_add_one_val_mod_two]; omega

lemma torusStripMap_time_apply {Nτ M N : ℕ} [NeZero M] (a : Fin 3) (r : ℕ)
    (U : SUNTorusConfig Nτ (2 * M) N) (t : ZMod Nτ) (x : TorusSite (2 * M)) :
    torusStripMap a r U (.time t x) =
      U (.time t (Function.update x a (if r % 2 = 0 then x a + (r : ZMod (2 * M))
        else -(x a) + ((r + 1 : ℕ) : ZMod (2 * M))))) := by
  by_cases hr : r % 2 = 0
  · rw [torusStripMap_even a hr]; simp [hr, shiftTorusConfig, shiftLink1, shiftSite1]
  · rw [torusStripMap_odd a hr]
    simp only [hr, ↓reduceIte, siteReflectConfig_apply, shiftTorusConfig, shiftLink1,
      MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, shiftSite1, reflectSite1, Function.update_self,
      Function.update_idem]

lemma sunTorusPolyakovHol_tileMap3_zero {Nτ M N : ℕ} [NeZero M] (c : TorusSite (2 * M))
    (U : SUNTorusConfig Nτ (2 * M) N) :
    sunTorusPolyakovHol (tileMap3 c U) 0 = sunTorusPolyakovHol U (evenCorner c) := by
  unfold sunTorusPolyakovHol
  refine SUND4Coupled.prodPath_congr fun k => ?_
  unfold tileMap3
  rw [MeasurableEquiv.trans_apply, MeasurableEquiv.trans_apply,
    torusStripMap_time_apply, torusStripMap_time_apply, torusStripMap_time_apply]
  congr 1; congr 1
  funext a
  have hc : ∀ j : Fin 3, ((c j).val : ZMod (2 * M)) = c j := fun j => ZMod.natCast_zmod_val (c j)
  fin_cases a <;> simp [evenCorner, hc]

lemma card_preimage_evenCorner {M : ℕ} [NeZero M] (B : Finset (TorusSite (2 * M)))
    (hB : ∀ z ∈ B, ∀ a : Fin 3, (z a).val % 2 = 0) :
    (Finset.univ.filter fun c : TorusSite (2 * M) => evenCorner c ∈ B).card = 8 * B.card := by
  let S := { c : TorusSite (2 * M) // evenCorner c ∈ B }
  let e : ({ z : TorusSite (2 * M) // z ∈ B } × (Fin 3 → Bool)) ≃ S :=
    { toFun := fun ⟨⟨z, hz⟩, b⟩ =>
        ⟨fun a => if b a then z a else z a - 1, by
          have hEq : evenCorner (fun a => if b a then z a else z a - 1) = z := funext fun a => by
            dsimp only [evenCorner]
            by_cases hb : b a = true
            · simp [hb, hB z hz a]
            · simp [hb, zmod_sub_one_val_odd_of_even (hB z hz a)]
          rwa [hEq]⟩
      invFun := fun ⟨c, hc⟩ => (⟨evenCorner c, hc⟩, fun a => decide ((c a).val % 2 = 0))
      left_inv := fun ⟨⟨z, hz⟩, b⟩ => by
        refine Prod.ext (Subtype.ext (funext fun a => ?_)) (funext fun a => ?_)
        · dsimp only [evenCorner]
          by_cases hb : b a = true
          · simp [hb, hB z hz a]
          · simp [hb, zmod_sub_one_val_odd_of_even (hB z hz a)]
        · by_cases hb : b a = true
          · simp [hb, hB z hz a]
          · have hbF : b a = false := Bool.eq_false_iff.mpr hb
            simp [hbF, zmod_sub_one_val_odd_of_even (hB z hz a)]
      right_inv := fun ⟨c, _⟩ => Subtype.ext (funext fun a => by
        dsimp only [evenCorner]; by_cases h : (c a).val % 2 = 0 <;> simp [h]) }
  rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  ring

/-- **Arbitrary Even-Sublattice Off-Central Bound:**
for any `B ⊆ Ev`, `𝔼[1_{∀ z ∈ B, W_z ∈ badRegion}] ≤ p_bad ^ |B|`. -/
theorem sunPer_badEvenSubset_prob_le {Nτ M N : ℕ} [NeZero Nτ] [NeZero M] [NeZero N]
    (βt βs : ℝ) (B : Finset (TorusSite (2 * M))) (hB : ∀ z ∈ B, ∀ a : Fin 3, (z a).val % 2 = 0) :
    sunPerExpectR Nτ (2 * M) N βt βs
        ({ U : SUNTorusConfig Nτ (2 * M) N | ∀ z ∈ B, sunTorusPolyakovHol U z ∈ badRegion N (sectorRadius2 N) }.indicator 1) ≤
      ((sunPerExpectR Nτ (2 * M) N βt βs ((badEvenSiteEvent Nτ M N).indicator 1)) ^ (1 / ((M ^ 3 : ℕ) : ℝ))) ^ B.card := by
  have hM : 1 ≤ M := Nat.pos_of_ne_zero (NeZero.ne M)
  let E0 : Set (SUNTorusConfig Nτ (2 * M) N) :=
    { U | sunTorusPolyakovHol U 0 ∈ badRegion N (sectorRadius2 N) }
  have hMeasBad : MeasurableSet (badRegion N (sectorRadius2 N)) :=
    measurableSet_badRegion N (sectorRadius2 N)
  have hEm : MeasurableSet E0 := hMeasBad.preimage (continuous_sunTorusPolyakovHol 0).measurable
  have hEsup : ∀ U V : SUNTorusConfig Nτ (2 * M) N,
      (∀ e, linkInUnitCube e → U e = V e) → (U ∈ E0 ↔ V ∈ E0) := fun U V hUV => by
    have hEq : sunTorusPolyakovHol U 0 = sunTorusPolyakovHol V 0 := by
      unfold sunTorusPolyakovHol
      exact SUND4Coupled.prodPath_congr fun k =>
        hUV (.time (k.1 : ZMod Nτ) 0) fun a => Or.inl (by simp)
    simp [E0, hEq]
  let C : Finset (TorusSite (2 * M)) := Finset.univ.filter fun c => evenCorner c ∈ B
  have hCcard : C.card = 8 * B.card := card_preimage_evenCorner B hB
  have hCB := sunTorus_chessboard_3d_indicator (Nτ := Nτ) (M := M) (N := N) hM βt βs E0 hEm hEsup C
  let EB : Set (SUNTorusConfig Nτ (2 * M) N) :=
    { U | ∀ z ∈ B, sunTorusPolyakovHol U z ∈ badRegion N (sectorRadius2 N) }
  have hLHS : (fun U : SUNTorusConfig Nτ (2 * M) N => ∏ c ∈ C, E0.indicator (fun _ => (1 : ℝ)) (tileMap3 c U)) =
      EB.indicator 1 := by
    funext U
    by_cases hU : U ∈ EB
    · rw [Set.indicator_of_mem hU, Pi.one_apply]
      refine Finset.prod_eq_one fun c hc => ?_
      have hMem : tileMap3 c U ∈ E0 := by
        show sunTorusPolyakovHol (tileMap3 c U) 0 ∈ badRegion N (sectorRadius2 N)
        rw [sunTorusPolyakovHol_tileMap3_zero]
        exact hU (evenCorner c) (Finset.mem_filter.mp hc).2
      rw [Set.indicator_of_mem hMem]
    · rw [Set.indicator_of_notMem hU]
      have hNotAll : ¬ ∀ z ∈ B, sunTorusPolyakovHol U z ∈ badRegion N (sectorRadius2 N) := hU
      push Not at hNotAll; rcases hNotAll with ⟨z, hzB, hzBad⟩
      have hzC : z ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hEq : evenCorner z = z := funext fun a => by simp [evenCorner, hB z hzB a]
        rwa [hEq]⟩
      refine Finset.prod_eq_zero hzC ?_
      have hNot : tileMap3 z U ∉ E0 := by
        show sunTorusPolyakovHol (tileMap3 z U) 0 ∉ badRegion N (sectorRadius2 N)
        rw [sunTorusPolyakovHol_tileMap3_zero, show evenCorner z = z from funext fun a => by simp [evenCorner, hB z hzB a]]
        exact hzBad
      rw [Set.indicator_of_notMem hNot]
  have hRHS : (fun U : SUNTorusConfig Nτ (2 * M) N =>
        ∏ c : TorusSite (2 * M), E0.indicator (fun _ => (1 : ℝ)) (tileMap3 c U)) =
      (badEvenSiteEvent Nτ M N).indicator 1 := by
    funext U
    by_cases hU : U ∈ badEvenSiteEvent Nτ M N
    · rw [Set.indicator_of_mem hU, Pi.one_apply]
      refine Finset.prod_eq_one fun c _ => ?_
      have hMem : tileMap3 c U ∈ E0 := by
        show sunTorusPolyakovHol (tileMap3 c U) 0 ∈ badRegion N (sectorRadius2 N)
        rw [sunTorusPolyakovHol_tileMap3_zero]
        exact hU (evenCorner c) (evenCorner_val_mod_two c)
      rw [Set.indicator_of_mem hMem]
    · rw [Set.indicator_of_notMem hU]
      have hNotAll : ¬ ∀ z : TorusSite (2 * M), (∀ a : Fin 3, (z a).val % 2 = 0) →
          sunTorusPolyakovHol U z ∈ badRegion N (sectorRadius2 N) := hU
      push Not at hNotAll
      rcases hNotAll with ⟨z, hzEv, hzBad⟩
      refine Finset.prod_eq_zero (Finset.mem_univ z) ?_
      have hNot : tileMap3 z U ∉ E0 := by
        show sunTorusPolyakovHol (tileMap3 z U) 0 ∉ badRegion N (sectorRadius2 N)
        rw [sunTorusPolyakovHol_tileMap3_zero, show evenCorner z = z from funext fun a => by simp [evenCorner, hzEv a]]
        exact hzBad
      rw [Set.indicator_of_notMem hNot]
  rw [hLHS, hRHS, hCcard] at hCB
  have hL0 : 0 ≤ sunPerExpectR Nτ (2 * M) N βt βs
      ({ U : SUNTorusConfig Nτ (2 * M) N | ∀ z ∈ B, sunTorusPolyakovHol U z ∈ badRegion N (sectorRadius2 N) }.indicator 1) :=
    div_nonneg (integral_nonneg fun U => mul_nonneg (sunTorusAnisoWeight_pos N βt βs U).le
      (Set.indicator_nonneg (fun _ _ => zero_le_one) U)) (sunPerZ_pos Nτ (2 * M) N βt βs).le
  have hR0 : 0 ≤ sunPerExpectR Nτ (2 * M) N βt βs ((badEvenSiteEvent Nτ M N).indicator 1) :=
    div_nonneg (integral_nonneg fun U => mul_nonneg (sunTorusAnisoWeight_pos N βt βs U).le
      (Set.indicator_nonneg (fun _ _ => zero_le_one) U)) (sunPerZ_pos Nτ (2 * M) N βt βs).le
  have hVpos : (0 : ℝ) < (((2 * M) ^ 3 : ℕ) : ℝ) := by positivity
  have hRoot := Real.rpow_le_rpow (pow_nonneg hL0 _) hCB (by positivity : (0 : ℝ) ≤ 1 / (((2 * M) ^ 3 : ℕ) : ℝ))
  rw [← Real.rpow_natCast, ← Real.rpow_mul hL0, mul_one_div_cancel hVpos.ne', Real.rpow_one] at hRoot
  refine hRoot.trans_eq ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul hR0, ← Real.rpow_natCast, ← Real.rpow_mul hR0]
  congr 1; push_cast; ring

/-- **Single-Site Off-Central Bound:** `ℙ(W_x ∈ badRegion) ≤ p_bad` for every `x ∈ (ZMod (2 * M))³`. -/
theorem sunPer_badSite_prob_le_pBad {Nτ M N : ℕ} [NeZero Nτ] [NeZero M] [NeZero N]
    (βt βs : ℝ) (x : TorusSite (2 * M)) :
    sunPerExpectR Nτ (2 * M) N βt βs
        ({ U : SUNTorusConfig Nτ (2 * M) N | sunTorusPolyakovHol U x ∈ badRegion N (sectorRadius2 N) }.indicator 1) ≤
      (sunPerExpectR Nτ (2 * M) N βt βs ((badEvenSiteEvent Nτ M N).indicator 1)) ^ (1 / ((M ^ 3 : ℕ) : ℝ)) := by
  have hShift := sunPerExpectR_shift3 (Nτ := Nτ) (L := 2 * M) (N := N) x βt βs
    ({ U : SUNTorusConfig Nτ (2 * M) N | sunTorusPolyakovHol U 0 ∈ badRegion N (sectorRadius2 N) }.indicator 1)
  have hEq : (fun U : SUNTorusConfig Nτ (2 * M) N =>
        ({ U : SUNTorusConfig Nτ (2 * M) N | sunTorusPolyakovHol U 0 ∈ badRegion N (sectorRadius2 N) }.indicator
          (1 : SUNTorusConfig Nτ (2 * M) N → ℝ)) (shiftTorusConfig3 x U)) =
      ({ U : SUNTorusConfig Nτ (2 * M) N | sunTorusPolyakovHol U x ∈ badRegion N (sectorRadius2 N) }.indicator 1) := by
    funext U
    by_cases hU : sunTorusPolyakovHol U x ∈ badRegion N (sectorRadius2 N) <;>
      simp [Set.indicator, shiftTorusConfig3_polyakovHol, hU]
  rw [hEq] at hShift
  rw [hShift]
  have h0 := sunPer_badEvenSubset_prob_le (Nτ := Nτ) (M := M) (N := N) βt βs {0} (fun z hz a => by
    rw [Finset.mem_singleton.mp hz]; simp)
  simpa using h0

/-- **Arbitrary-Subset Off-Central Bound (with 8-Class Parity Pigeonhole):**
for every finite site set `S`, `ℙ(∀ x ∈ S, W_x ∈ badRegion) ≤ p_bad ^ (|S| / 8)`. -/
theorem sunPer_badSiteSet_prob_le {Nτ M N : ℕ} [NeZero Nτ] [NeZero M] [NeZero N]
    (βt βs : ℝ) (S : Finset (TorusSite (2 * M))) :
    sunPerExpectR Nτ (2 * M) N βt βs
        ({ U : SUNTorusConfig Nτ (2 * M) N | ∀ x ∈ S, sunTorusPolyakovHol U x ∈ badRegion N (sectorRadius2 N) }.indicator 1) ≤
      ((sunPerExpectR Nτ (2 * M) N βt βs ((badEvenSiteEvent Nτ M N).indicator 1)) ^ (1 / ((M ^ 3 : ℕ) : ℝ))) ^
        ((S.card : ℝ) / 8) := by
  let par : TorusSite (2 * M) → (Fin 3 → Bool) := fun x a => decide ((x a).val % 2 = 0)
  have hSum : ∑ p : Fin 3 → Bool, (S.filter fun x => par x = p).card = S.card := by
    rw [← Finset.card_biUnion (by intro p₁ _ p₂ _ hne; exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2))]
    congr 1; ext x; simp
  have hEx : ∃ p₀ : Fin 3 → Bool, S.card ≤ 8 * (S.filter fun x => par x = p₀).card := by
    by_contra hAll; push Not at hAll
    have hLt : ∑ p : Fin 3 → Bool, 8 * (S.filter fun x => par x = p).card <
        ∑ _p : Fin 3 → Bool, S.card :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun p _ => hAll p
    rw [← Finset.mul_sum, hSum, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin] at hLt
    norm_num at hLt
  rcases hEx with ⟨p₀, hp₀⟩
  let S0 : Finset (TorusSite (2 * M)) := S.filter fun x => par x = p₀
  let v : TorusSite (2 * M) := fun a => if p₀ a then 0 else 1
  let B : Finset (TorusSite (2 * M)) := S0.image fun x => x + v
  have hBcard : B.card = S0.card := Finset.card_image_of_injective _ fun x y h => add_right_cancel h
  have hBeven : ∀ z ∈ B, ∀ a : Fin 3, (z a).val % 2 = 0 := fun z hz a => by
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    have hxP : decide ((x a).val % 2 = 0) = p₀ a := congrFun (Finset.mem_filter.mp hx).2 a
    dsimp only [v]
    by_cases hp : p₀ a = true
    · rw [Pi.add_apply, if_pos hp, add_zero]
      rw [hp] at hxP; exact of_decide_eq_true hxP
    · rw [Pi.add_apply, if_neg hp, zmod_add_one_val_mod_two]
      have hpF : p₀ a = false := Bool.eq_false_iff.mpr hp
      rw [hpF] at hxP
      have hne : (x a).val % 2 ≠ 0 := by simpa using hxP
      omega
  have hMeasBad : MeasurableSet (badRegion N (sectorRadius2 N)) :=
    measurableSet_badRegion N (sectorRadius2 N)
  have hMeasSet : ∀ T : Finset (TorusSite (2 * M)),
      MeasurableSet { U : SUNTorusConfig Nτ (2 * M) N | ∀ x ∈ T, sunTorusPolyakovHol U x ∈ badRegion N (sectorRadius2 N) } := fun T => by
    have hEq : { U : SUNTorusConfig Nτ (2 * M) N | ∀ x ∈ T, sunTorusPolyakovHol U x ∈ badRegion N (sectorRadius2 N) } =
        ⋂ x ∈ T, (fun U => sunTorusPolyakovHol U x) ⁻¹' badRegion N (sectorRadius2 N) := by ext U; simp
    rw [hEq]; exact Finset.measurableSet_biInter _ fun x _ => hMeasBad.preimage (continuous_sunTorusPolyakovHol x).measurable
  have hMono : sunPerExpectR Nτ (2 * M) N βt βs
        ({ U : SUNTorusConfig Nτ (2 * M) N | ∀ x ∈ S, sunTorusPolyakovHol U x ∈ badRegion N (sectorRadius2 N) }.indicator 1) ≤
      sunPerExpectR Nτ (2 * M) N βt βs
        ({ U : SUNTorusConfig Nτ (2 * M) N | ∀ x ∈ S0, sunTorusPolyakovHol U x ∈ badRegion N (sectorRadius2 N) }.indicator 1) :=
    sunPerExpectR_indicator_mono βt βs (hMeasSet S) (hMeasSet S0) fun U hU x hx => hU x (Finset.mem_filter.mp hx).1
  have hShiftEq : sunPerExpectR Nτ (2 * M) N βt βs
        ({ U : SUNTorusConfig Nτ (2 * M) N | ∀ x ∈ S0, sunTorusPolyakovHol U x ∈ badRegion N (sectorRadius2 N) }.indicator 1) =
      sunPerExpectR Nτ (2 * M) N βt βs
        ({ U : SUNTorusConfig Nτ (2 * M) N | ∀ z ∈ B, sunTorusPolyakovHol U z ∈ badRegion N (sectorRadius2 N) }.indicator 1) := by
    rw [← sunPerExpectR_shift3 v βt βs]
    refine congrArg (sunPerExpectR Nτ (2 * M) N βt βs) (funext fun U => ?_)
    let ES0 : Set (SUNTorusConfig Nτ (2 * M) N) :=
      { U | ∀ x ∈ S0, sunTorusPolyakovHol U x ∈ badRegion N (sectorRadius2 N) }
    let EB : Set (SUNTorusConfig Nτ (2 * M) N) :=
      { U | ∀ z ∈ B, sunTorusPolyakovHol U z ∈ badRegion N (sectorRadius2 N) }
    have hIff : shiftTorusConfig3 v U ∈ ES0 ↔ U ∈ EB := by
      show (∀ x ∈ S0, sunTorusPolyakovHol (shiftTorusConfig3 v U) x ∈ badRegion N (sectorRadius2 N)) ↔
        (∀ z ∈ B, sunTorusPolyakovHol U z ∈ badRegion N (sectorRadius2 N))
      simp only [shiftTorusConfig3_polyakovHol, B, Finset.mem_image]
      exact ⟨fun h _ ⟨x, hx, hzx⟩ => hzx ▸ h x hx, fun h x hx => h (x + v) ⟨x, hx, rfl⟩⟩
    change ES0.indicator (1 : SUNTorusConfig Nτ (2 * M) N → ℝ) (shiftTorusConfig3 v U) =
      EB.indicator (1 : SUNTorusConfig Nτ (2 * M) N → ℝ) U
    by_cases hU : U ∈ EB
    · rw [Set.indicator_of_mem hU, Set.indicator_of_mem (hIff.mpr hU)]; rfl
    · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem (fun h => hU (hIff.mp h))]
  have hCB := sunPer_badEvenSubset_prob_le (Nτ := Nτ) (M := M) (N := N) βt βs B hBeven
  have hMeasEv : MeasurableSet (badEvenSiteEvent Nτ M N) := by
    have hEq : badEvenSiteEvent Nτ M N =
        ⋂ x ∈ Finset.univ.filter (fun x : TorusSite (2 * M) => ∀ a : Fin 3, (x a).val % 2 = 0),
          (fun U => sunTorusPolyakovHol U x) ⁻¹' badRegion N (sectorRadius2 N) := by
      ext U; simp [badEvenSiteEvent]
    rw [hEq]; exact Finset.measurableSet_biInter _ fun x _ => hMeasBad.preimage (continuous_sunTorusPolyakovHol x).measurable
  have hP0 : 0 ≤ sunPerExpectR Nτ (2 * M) N βt βs ((badEvenSiteEvent Nτ M N).indicator 1) :=
    div_nonneg (integral_nonneg fun U => mul_nonneg (sunTorusAnisoWeight_pos N βt βs U).le
      (Set.indicator_nonneg (fun _ _ => zero_le_one) U)) (sunPerZ_pos Nτ (2 * M) N βt βs).le
  have hP1 : sunPerExpectR Nτ (2 * M) N βt βs ((badEvenSiteEvent Nτ M N).indicator 1) ≤ 1 :=
    sunPerExpectR_indicator_le_one βt βs _ hMeasEv
  set p := (sunPerExpectR Nτ (2 * M) N βt βs ((badEvenSiteEvent Nτ M N).indicator 1)) ^ (1 / ((M ^ 3 : ℕ) : ℝ))
  have hp0 : 0 ≤ p := Real.rpow_nonneg hP0 _
  have hp1 : p ≤ 1 := Real.rpow_le_one hP0 hP1 (by positivity)
  refine (hMono.trans (hShiftEq.le.trans hCB)).trans ?_
  rw [hBcard, ← Real.rpow_natCast]
  have hExpLe : (S.card : ℝ) / 8 ≤ (S0.card : ℝ) := by
    have : (S.card : ℝ) ≤ 8 * (S0.card : ℝ) := by exact_mod_cast hp₀
    linarith
  exact Real.rpow_le_rpow_of_exponent_ge' hp0 hp1 (by positivity) hExpLe

end

end SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D
