/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.FiniteTempSUNTorus

/-!
# Spatial Translations, Site-Plane Reflections, and Half-Torus Decomposition

Provides the symmetry infrastructure on the even periodic 3-torus `S¹_{N_τ} × (ZMod (2 * M))³`
needed for site-plane Osterwalder–Schrader reflection positivity (`SiteReflectionPositivity.lean`)
and the 3D chessboard inequality (`Chessboard3D.lean`):
1. Spatial torus translations (`shiftSite1`, `shiftLink1`, `shiftPlaq1`, `shiftTorusConfig`),
   Haar-measure preservation (`mp_shiftTorusConfig`), and expectation invariance
   (`sunPerExpectR_shift`).
2. Axis-`a` site-plane reflections (`reflectSite1`, `siteReflectLink`, `siteReflectPlaq`,
   `siteReflectConfig`), Haar-measure preservation (`mp_siteReflectConfig`), and exact Boltzmann
   weight invariance (`sunTorusAnisoWeight_siteReflect`).
3. Half-torus link and plaquette predicates (`linkInClosedPosHalf`, `linkOnReflectPlane`,
   `linkInOpenPosHalf`, `plaqOnReflectPlane`, `plaqInOpenPosHalf`) and exact three-way Boltzmann
   weight factorization with zero crossing plaquettes (`sunTorusAnisoWeight_siteReflect_split`).
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D

open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUNTemporal
open SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
open MeasureTheory
open scoped BigOperators Real

noncomputable section

private lemma group_refl_plaq1 {G : Type*} [Group G] (u v1 u2 v0 : G) :
    u2 * v1⁻¹ * u⁻¹ * v0 = v0⁻¹ * (u * v1 * u2⁻¹ * v0⁻¹)⁻¹ * (v0⁻¹)⁻¹ := by group

private lemma group_refl_plaq2 {G : Type*} [Group G] (a b c d : G) :
    a⁻¹ * b * c * d⁻¹ = a⁻¹ * (a * d * c⁻¹ * b⁻¹)⁻¹ * (a⁻¹)⁻¹ := by group

private lemma stepTorus_comm {L : ℕ} (x : TorusSite L) (i j : Fin 3) :
    stepTorus (stepTorus x i) j = stepTorus (stepTorus x j) i := by
  funext k; unfold stepTorus
  by_cases hki : k = i <;> by_cases hkj : k = j
  · subst hki; subst hkj; simp
  · subst hki; simp [hkj]
  · subst hkj; simp [hki]
  · simp [hki, hkj]

/-! ### 1. Spatial Torus Translations -/

/-- Translate a torus site by `k` along axis `a`. -/
def shiftSite1 {L : ℕ} (a : Fin 3) (k : ZMod L) (x : TorusSite L) : TorusSite L :=
  Function.update x a (x a + k)

lemma shiftSite1_add {L : ℕ} (a : Fin 3) (k₁ k₂ : ZMod L) (x : TorusSite L) :
    shiftSite1 a k₁ (shiftSite1 a k₂ x) = shiftSite1 a (k₁ + k₂) x := by
  funext j; unfold shiftSite1
  by_cases h : j = a
  · subst h; simp; ring
  · simp [h]

lemma shiftSite1_zero {L : ℕ} (a : Fin 3) (x : TorusSite L) : shiftSite1 a 0 x = x := by
  funext j; unfold shiftSite1; by_cases h : j = a <;> simp [h]

lemma shiftSite1_stepTorus {L : ℕ} (a : Fin 3) (k : ZMod L) (x : TorusSite L) (i : Fin 3) :
    shiftSite1 a k (stepTorus x i) = stepTorus (shiftSite1 a k x) i := by
  funext j; unfold shiftSite1 stepTorus
  by_cases hja : j = a <;> by_cases hji : j = i
  · subst hja; subst hji; simp [add_assoc, add_comm]
  · subst hja; simp [hji]
  · subst hji; simp [hja]
  · simp [hja, hji]

/-- Translate a torus link by `k` along axis `a`. -/
def shiftLink1 {Nτ L : ℕ} (a : Fin 3) (k : ZMod L) : TorusLink Nτ L ≃ TorusLink Nτ L where
  toFun
    | .time t x => .time t (shiftSite1 a k x)
    | .space t x i => .space t (shiftSite1 a k x) i
  invFun
    | .time t x => .time t (shiftSite1 a (-k) x)
    | .space t x i => .space t (shiftSite1 a (-k) x) i
  left_inv e := by cases e <;> simp [shiftSite1_add, shiftSite1_zero]
  right_inv e := by cases e <;> simp [shiftSite1_add, shiftSite1_zero]

/-- Translate a torus plaquette by `k` along axis `a`. -/
def shiftPlaq1 {Nτ L : ℕ} (a : Fin 3) (k : ZMod L) : TorusPlaq Nτ L ≃ TorusPlaq Nτ L where
  toFun
    | .temp t x i => .temp t (shiftSite1 a k x) i
    | .space t x pl => .space t (shiftSite1 a k x) pl
  invFun
    | .temp t x i => .temp t (shiftSite1 a (-k) x) i
    | .space t x pl => .space t (shiftSite1 a (-k) x) pl
  left_inv p := by cases p <;> simp [shiftSite1_add, shiftSite1_zero]
  right_inv p := by cases p <;> simp [shiftSite1_add, shiftSite1_zero]

/-- Spatial translation `MeasurableEquiv` along axis `a` on `SUNTorusConfig`. -/
def shiftTorusConfig {Nτ L N : ℕ} (a : Fin 3) (k : ZMod L) :
    SUNTorusConfig Nτ L N ≃ᵐ SUNTorusConfig Nτ L N where
  toFun U e := U (shiftLink1 a k e)
  invFun U e := U (shiftLink1 a (-k) e)
  left_inv U := funext fun e => by cases e <;> simp [shiftLink1, shiftSite1_add, shiftSite1_zero]
  right_inv U := funext fun e => by cases e <;> simp [shiftLink1, shiftSite1_add, shiftSite1_zero]
  measurable_toFun := measurable_pi_lambda _ fun e => measurable_pi_apply (shiftLink1 a k e)
  measurable_invFun := measurable_pi_lambda _ fun e => measurable_pi_apply (shiftLink1 a (-k) e)

lemma shiftTorusConfig_add {Nτ L N : ℕ} (a : Fin 3) (k₁ k₂ : ZMod L) (U : SUNTorusConfig Nτ L N) :
    shiftTorusConfig a k₁ (shiftTorusConfig a k₂ U) = shiftTorusConfig a (k₁ + k₂) U := by
  funext e; cases e <;> simp [shiftTorusConfig, shiftLink1, shiftSite1_add, add_comm]

lemma shiftTorusConfig_zero {Nτ L N : ℕ} (a : Fin 3) (U : SUNTorusConfig Nτ L N) :
    shiftTorusConfig a 0 U = U := by
  funext e; cases e <;> simp [shiftTorusConfig, shiftLink1, shiftSite1_zero]

lemma mp_shiftTorusConfig {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] (a : Fin 3) (k : ZMod L) :
    MeasurePreserving (shiftTorusConfig (Nτ := Nτ) (L := L) (N := N) a k)
      (μSUNTorus Nτ L N) (μSUNTorus Nτ L N) := by
  refine ⟨(shiftTorusConfig a k).measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (shiftTorusConfig a k).measurable (MeasurableSet.univ_pi hs),
    show shiftTorusConfig a k ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun e => s ((shiftLink1 a k).symm e)) from by
      ext U; simp only [Set.mem_preimage, Set.mem_univ_pi, shiftTorusConfig]
      exact ⟨fun h e => by simpa using h ((shiftLink1 a k).symm e),
        fun h e => by simpa using h (shiftLink1 a k e)⟩]
  dsimp only [μSUNTorus]; rw [Measure.pi_pi]
  exact Equiv.prod_comp (shiftLink1 a k).symm (fun e => suNHaarMeasure N (s e))

lemma sunTorusPlaqHol_shift {Nτ L N : ℕ} (a : Fin 3) (k : ZMod L)
    (U : SUNTorusConfig Nτ L N) (p : TorusPlaq Nτ L) :
    sunTorusPlaqHol (shiftTorusConfig a k U) p = sunTorusPlaqHol U (shiftPlaq1 a k p) := by
  cases p with
  | temp t x i =>
    change U (.time t (shiftSite1 a k x)) * U (.space (t + 1) (shiftSite1 a k x) i) *
      (U (.time t (shiftSite1 a k (stepTorus x i))))⁻¹ * (U (.space t (shiftSite1 a k x) i))⁻¹ = _
    rw [shiftSite1_stepTorus]; rfl
  | space t x pl =>
    change U (.space t (shiftSite1 a k x) pl.dir1) *
      U (.space t (shiftSite1 a k (stepTorus x pl.dir1)) pl.dir2) *
      (U (.space t (shiftSite1 a k (stepTorus x pl.dir2)) pl.dir1))⁻¹ *
      (U (.space t (shiftSite1 a k x) pl.dir2))⁻¹ = _
    rw [shiftSite1_stepTorus, shiftSite1_stepTorus]; rfl

lemma sunTorusAnisoWeight_shift {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] (a : Fin 3) (k : ZMod L)
    (βt βs : ℝ) (U : SUNTorusConfig Nτ L N) :
    sunTorusAnisoWeight N βt βs (shiftTorusConfig a k U) = sunTorusAnisoWeight N βt βs U := by
  unfold sunTorusAnisoWeight
  simp_rw [sunTorusPlaqHol_shift]
  have hbeta : ∀ p : TorusPlaq Nτ L, torusPlaqBeta βt βs p = torusPlaqBeta βt βs (shiftPlaq1 a k p) :=
    fun p => by cases p <;> rfl
  refine (Finset.prod_congr rfl fun p _ => by rw [hbeta p]).trans ?_
  exact Equiv.prod_comp (shiftPlaq1 a k) fun p => linkWeight N (torusPlaqBeta βt βs p) (sunTorusPlaqHol U p)

lemma sunPerExpectR_shift {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] (a : Fin 3) (k : ZMod L)
    (βt βs : ℝ) (F : SUNTorusConfig Nτ L N → ℝ) :
    sunPerExpectR Nτ L N βt βs (fun U => F (shiftTorusConfig a k U)) = sunPerExpectR Nτ L N βt βs F := by
  unfold sunPerExpectR; congr 1
  rw [← (mp_shiftTorusConfig (Nτ := Nτ) (L := L) (N := N) a k).integral_comp'
    (g := fun U => sunTorusAnisoWeight N βt βs U * F U)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => by dsimp only; rw [sunTorusAnisoWeight_shift])

/-! ### 2. Axis-`a` Site-Plane Reflection on `S¹_{N_τ} × (ZMod L)³` -/

/-- Reflect a torus site across `{x_a = 0}` and `{x_a = M}`: `x_a ↦ -x_a`. -/
def reflectSite1 {L : ℕ} (a : Fin 3) (x : TorusSite L) : TorusSite L :=
  Function.update x a (-(x a))

lemma reflectSite1_invol {L : ℕ} (a : Fin 3) (x : TorusSite L) :
    reflectSite1 a (reflectSite1 a x) = x := by
  funext j; unfold reflectSite1; by_cases h : j = a <;> simp [h]

lemma reflectSite1_step_ne {L : ℕ} (a : Fin 3) {i : Fin 3} (hia : i ≠ a) (x : TorusSite L) :
    reflectSite1 a (stepTorus x i) = stepTorus (reflectSite1 a x) i := by
  funext j; unfold reflectSite1 stepTorus
  by_cases hja : j = a <;> by_cases hji : j = i
  · subst hja; exact (hia hji.symm).elim
  · subst hja; simp [hji]
  · subst hji; simp [hja]
  · simp [hja, hji]

lemma reflectSite1_step_self_invol {L : ℕ} (a : Fin 3) (x : TorusSite L) :
    stepTorus (reflectSite1 a (stepTorus x a)) a = reflectSite1 a x := by
  funext j; unfold reflectSite1 stepTorus
  by_cases hja : j = a
  · subst hja; simp
  · simp [hja]

lemma reflectSite1_step_self_invol2 {L : ℕ} (a : Fin 3) (x : TorusSite L) :
    reflectSite1 a (stepTorus (reflectSite1 a (stepTorus x a)) a) = x := by
  rw [reflectSite1_step_self_invol, reflectSite1_invol]

lemma shiftSite1_reflectSite1 {L : ℕ} (a : Fin 3) (k : ZMod L) (x : TorusSite L) :
    shiftSite1 a k (reflectSite1 a x) = reflectSite1 a (shiftSite1 a (-k) x) := by
  funext j; unfold shiftSite1 reflectSite1
  by_cases h : j = a
  · subst h; simp; ring
  · simp [h]

/-- Site-plane reflection bijection on `TorusLink Nτ L`. -/
def siteReflectLink {Nτ L : ℕ} (a : Fin 3) : TorusLink Nτ L ≃ TorusLink Nτ L where
  toFun
    | .time t x => .time t (reflectSite1 a x)
    | .space t x i => if i = a then .space t (reflectSite1 a (stepTorus x a)) a
        else .space t (reflectSite1 a x) i
  invFun
    | .time t x => .time t (reflectSite1 a x)
    | .space t x i => if i = a then .space t (reflectSite1 a (stepTorus x a)) a
        else .space t (reflectSite1 a x) i
  left_inv e := by
    cases e with
    | time t x => simp [reflectSite1_invol]
    | space t x i =>
      by_cases h : i = a
      · subst h; simp [reflectSite1_step_self_invol2]
      · simp [h, reflectSite1_invol]
  right_inv e := by
    cases e with
    | time t x => simp [reflectSite1_invol]
    | space t x i =>
      by_cases h : i = a
      · subst h; simp [reflectSite1_step_self_invol2]
      · simp [h, reflectSite1_invol]

/-- Site-plane reflection bijection on `TorusPlaq Nτ L`. -/
def siteReflectPlaq {Nτ L : ℕ} (a : Fin 3) : TorusPlaq Nτ L ≃ TorusPlaq Nτ L where
  toFun
    | .temp t x i => if i = a then .temp t (reflectSite1 a (stepTorus x a)) a
        else .temp t (reflectSite1 a x) i
    | .space t x pl => if pl.dir1 = a ∨ pl.dir2 = a
        then .space t (reflectSite1 a (stepTorus x a)) pl
        else .space t (reflectSite1 a x) pl
  invFun
    | .temp t x i => if i = a then .temp t (reflectSite1 a (stepTorus x a)) a
        else .temp t (reflectSite1 a x) i
    | .space t x pl => if pl.dir1 = a ∨ pl.dir2 = a
        then .space t (reflectSite1 a (stepTorus x a)) pl
        else .space t (reflectSite1 a x) pl
  left_inv p := by
    cases p with
    | temp t x i =>
      by_cases h : i = a
      · subst h; simp [reflectSite1_step_self_invol2]
      · simp [h, reflectSite1_invol]
    | space t x pl =>
      by_cases h : pl.dir1 = a ∨ pl.dir2 = a
      · simp [h, reflectSite1_step_self_invol2]
      · simp [h, reflectSite1_invol]
  right_inv p := by
    cases p with
    | temp t x i =>
      by_cases h : i = a
      · subst h; simp [reflectSite1_step_self_invol2]
      · simp [h, reflectSite1_invol]
    | space t x pl =>
      by_cases h : pl.dir1 = a ∨ pl.dir2 = a
      · simp [h, reflectSite1_step_self_invol2]
      · simp [h, reflectSite1_invol]

private def siteReflectFun {Nτ L N : ℕ} (a : Fin 3) (U : SUNTorusConfig Nτ L N) :
    SUNTorusConfig Nτ L N := fun e =>
  match e with
  | .time t x => U (.time t (reflectSite1 a x))
  | .space t x i => if i = a then (U (.space t (reflectSite1 a (stepTorus x a)) a))⁻¹
      else U (.space t (reflectSite1 a x) i)

private lemma measurable_siteReflectFun {Nτ L N : ℕ} (a : Fin 3) :
    Measurable (siteReflectFun (Nτ := Nτ) (L := L) (N := N) a) := by
  refine measurable_pi_lambda _ fun e => ?_
  cases e with
  | time t x => exact measurable_pi_apply (TorusLink.time t (reflectSite1 a x))
  | space t x i =>
    by_cases h : i = a
    · simp only [siteReflectFun, h, ↓reduceIte]
      exact continuous_inv.measurable.comp (measurable_pi_apply (TorusLink.space t (reflectSite1 a (stepTorus x a)) a))
    · simp only [siteReflectFun, h, ↓reduceIte]
      exact measurable_pi_apply (TorusLink.space t (reflectSite1 a x) i)

/-- Axis-`a` site-plane reflection `MeasurableEquiv` on `SUNTorusConfig Nτ L N`:
inverts direction-`a` spatial links while mapping all other links covariantly. -/
def siteReflectConfig {Nτ L N : ℕ} (a : Fin 3) :
    SUNTorusConfig Nτ L N ≃ᵐ SUNTorusConfig Nτ L N where
  toFun := siteReflectFun a
  invFun := siteReflectFun a
  left_inv U := funext fun e => by
    cases e with
    | time t x => simp [siteReflectFun, reflectSite1_invol]
    | space t x i =>
      by_cases h : i = a
      · subst h; simp [siteReflectFun, reflectSite1_step_self_invol2]
      · simp [siteReflectFun, h, reflectSite1_invol]
  right_inv U := funext fun e => by
    cases e with
    | time t x => simp [siteReflectFun, reflectSite1_invol]
    | space t x i =>
      by_cases h : i = a
      · subst h; simp [siteReflectFun, reflectSite1_step_self_invol2]
      · simp [siteReflectFun, h, reflectSite1_invol]
  measurable_toFun := measurable_siteReflectFun a
  measurable_invFun := measurable_siteReflectFun a

lemma siteReflectConfig_apply {Nτ L N : ℕ} (a : Fin 3) (U : SUNTorusConfig Nτ L N) (e : TorusLink Nτ L) :
    siteReflectConfig a U e = match e with
      | .time t x => U (.time t (reflectSite1 a x))
      | .space t x i => if i = a then (U (.space t (reflectSite1 a (stepTorus x a)) a))⁻¹
          else U (.space t (reflectSite1 a x) i) := rfl

lemma siteReflectConfig_invol {Nτ L N : ℕ} (a : Fin 3) (U : SUNTorusConfig Nτ L N) :
    siteReflectConfig a (siteReflectConfig a U) = U :=
  (siteReflectConfig a).left_inv U

lemma shiftTorusConfig_siteReflect {Nτ L N : ℕ} (a : Fin 3) (k : ZMod L) (U : SUNTorusConfig Nτ L N) :
    shiftTorusConfig a k (siteReflectConfig a U) = siteReflectConfig a (shiftTorusConfig a (-k) U) := by
  funext e; cases e with
  | time t x =>
    simp [shiftTorusConfig, shiftLink1, siteReflectConfig_apply, shiftSite1_reflectSite1]
  | space t x i =>
    by_cases h : i = a
    · subst h
      simp only [shiftTorusConfig, shiftLink1, siteReflectConfig_apply, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
        ↓reduceIte, shiftSite1_stepTorus, shiftSite1_reflectSite1, neg_neg]
    · simp [shiftTorusConfig, shiftLink1, siteReflectConfig_apply, h, shiftSite1_reflectSite1]

lemma mp_siteReflectConfig {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] (a : Fin 3) :
    MeasurePreserving (siteReflectConfig (Nτ := Nτ) (L := L) (N := N) a)
      (μSUNTorus Nτ L N) (μSUNTorus Nτ L N) := by
  refine ⟨(siteReflectConfig a).measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (siteReflectConfig a).measurable (MeasurableSet.univ_pi hs)]
  let s' : TorusLink Nτ L → Set (CompactSU N) := fun e =>
    match e with
    | .time _ _ => s (siteReflectLink a e)
    | .space _ _ i => if i = a then Inv.inv ⁻¹' s (siteReflectLink a e) else s (siteReflectLink a e)
  have hpre : siteReflectConfig a ⁻¹' (Set.univ.pi s) = Set.univ.pi s' := by
    ext U; simp only [Set.mem_preimage, Set.mem_univ_pi, s']
    constructor
    · intro h e
      have h1 := h (siteReflectLink a e)
      cases e with
      | time t x => simpa [siteReflectConfig_apply, siteReflectLink, reflectSite1_invol] using h1
      | space t x i =>
        by_cases hi : i = a
        · subst hi; simpa [siteReflectConfig_apply, siteReflectLink, reflectSite1_step_self_invol2] using h1
        · simpa [siteReflectConfig_apply, siteReflectLink, hi, reflectSite1_invol] using h1
    · intro h e
      have h1 := h (siteReflectLink a e)
      cases e with
      | time t x => simpa [siteReflectConfig_apply, siteReflectLink, reflectSite1_invol] using h1
      | space t x i =>
        by_cases hi : i = a
        · subst hi; simpa [siteReflectConfig_apply, siteReflectLink, reflectSite1_step_self_invol2] using h1
        · simpa [siteReflectConfig_apply, siteReflectLink, hi, reflectSite1_invol] using h1
  rw [hpre]; dsimp only [μSUNTorus]; rw [Measure.pi_pi]
  have hEq : ∀ e, suNHaarMeasure N (s' e) = suNHaarMeasure N (s (siteReflectLink a e)) := fun e => by
    cases e with
    | time _ _ => rfl
    | space _ _ i =>
      by_cases hi : i = a
      · simp only [s', hi, ↓reduceIte]
        exact (measurePreserving_inv_suN N).measure_preimage (hs _).nullMeasurableSet
      · simp [s', hi]
  simp_rw [hEq]
  exact Equiv.prod_comp (siteReflectLink a) fun e => suNHaarMeasure N (s e)

lemma linkWeight_siteReflectPlaq {Nτ L N : ℕ} (a : Fin 3) (βt βs : ℝ)
    (U : SUNTorusConfig Nτ L N) (p : TorusPlaq Nτ L) :
    linkWeight N (torusPlaqBeta βt βs p) (sunTorusPlaqHol (siteReflectConfig a U) p) =
      linkWeight N (torusPlaqBeta βt βs (siteReflectPlaq a p)) (sunTorusPlaqHol U (siteReflectPlaq a p)) := by
  cases p with
  | temp t x i =>
    by_cases hi : i = a
    · subst hi
      simp only [sunTorusPlaqHol, siteReflectConfig_apply, siteReflectPlaq, torusPlaqBeta,
        Equiv.coe_fn_mk, ↓reduceIte, inv_inv]
      set y := reflectSite1 i (stepTorus x i)
      have hy : stepTorus y i = reflectSite1 i x := reflectSite1_step_self_invol i x
      rw [← hy, group_refl_plaq1 (U (.time t y)) (U (.space (t + 1) y i))
        (U (.time t (stepTorus y i))) (U (.space t y i)), linkWeight_conj, linkWeight_inv]
    · simp only [sunTorusPlaqHol, siteReflectConfig_apply, siteReflectPlaq, torusPlaqBeta,
        Equiv.coe_fn_mk, hi, ↓reduceIte, reflectSite1_step_ne a hi]
  | space t x pl =>
    by_cases h1 : pl.dir1 = a
    · have h2 : pl.dir2 ≠ a := by cases pl <;> simp [SpatialPlane.dir1, SpatialPlane.dir2] at h1 ⊢ <;> omega
      simp only [sunTorusPlaqHol, siteReflectConfig_apply, siteReflectPlaq, torusPlaqBeta,
        Equiv.coe_fn_mk, h1, h2, true_or, ↓reduceIte, inv_inv]
      set y := reflectSite1 a (stepTorus x a)
      have hy : stepTorus y a = reflectSite1 a x := reflectSite1_step_self_invol a x
      have hy2 : reflectSite1 a (stepTorus (stepTorus x pl.dir2) a) = stepTorus y pl.dir2 := by
        rw [stepTorus_comm x pl.dir2 a, reflectSite1_step_ne a h2]
      rw [← hy, hy2, group_refl_plaq2 (U (.space t y a)) (U (.space t y pl.dir2))
        (U (.space t (stepTorus y pl.dir2) a)) (U (.space t (stepTorus y a) pl.dir2)),
        linkWeight_conj, linkWeight_inv]
    · by_cases h2 : pl.dir2 = a
      · simp only [sunTorusPlaqHol, siteReflectConfig_apply, siteReflectPlaq, torusPlaqBeta,
          Equiv.coe_fn_mk, h1, h2, or_true, ↓reduceIte, inv_inv]
        set y := reflectSite1 a (stepTorus x a)
        have hy : stepTorus y a = reflectSite1 a x := reflectSite1_step_self_invol a x
        have hy1 : reflectSite1 a (stepTorus (stepTorus x pl.dir1) a) = stepTorus y pl.dir1 := by
          rw [stepTorus_comm x pl.dir1 a, reflectSite1_step_ne a h1]
        rw [← hy, hy1, group_refl_plaq1 (U (.space t y pl.dir1)) (U (.space t (stepTorus y pl.dir1) a))
          (U (.space t (stepTorus y a) pl.dir1)) (U (.space t y a)), linkWeight_conj, linkWeight_inv]
      · simp only [sunTorusPlaqHol, siteReflectConfig_apply, siteReflectPlaq, torusPlaqBeta,
          Equiv.coe_fn_mk, h1, h2, or_self, ↓reduceIte,
          reflectSite1_step_ne a h1, reflectSite1_step_ne a h2]

lemma sunTorusAnisoWeight_siteReflect {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] (a : Fin 3)
    (βt βs : ℝ) (U : SUNTorusConfig Nτ L N) :
    sunTorusAnisoWeight N βt βs (siteReflectConfig a U) = sunTorusAnisoWeight N βt βs U := by
  unfold sunTorusAnisoWeight
  simp_rw [linkWeight_siteReflectPlaq a βt βs U]
  exact Equiv.prod_comp (siteReflectPlaq a) fun p => linkWeight N (torusPlaqBeta βt βs p) (sunTorusPlaqHol U p)

/-! ### 3. Half-Torus Link & Plaquette Decomposition on `S¹_{N_τ} × (ZMod (2 * M))³` -/

/-- Closed positive half-torus predicate on links of `S¹_{N_τ} × (ZMod (2 * M))³` (`0 ≤ x_a ≤ M`). -/
def linkInClosedPosHalf {Nτ M : ℕ} (a : Fin 3) : TorusLink Nτ (2 * M) → Prop
  | .time _ x => (x a).val ≤ M
  | .space _ x i => if i = a then (x a).val < M else (x a).val ≤ M

/-- Boundary-plane predicate on links lying wholly inside `{x_a = 0} ∪ {x_a = M}`. -/
def linkOnReflectPlane {Nτ M : ℕ} (a : Fin 3) : TorusLink Nτ (2 * M) → Prop
  | .time _ x => (x a).val = 0 ∨ (x a).val = M
  | .space _ x i => i ≠ a ∧ ((x a).val = 0 ∨ (x a).val = M)

/-- Strict positive-half predicate on links inside `H_+ \ ∂H_+`. -/
def linkInOpenPosHalf {Nτ M : ℕ} (a : Fin 3) (e : TorusLink Nτ (2 * M)) : Prop :=
  linkInClosedPosHalf a e ∧ ¬ linkOnReflectPlane a e

/-- Plaquettes lying wholly inside the reflection hyperplanes `{x_a = 0} ∪ {x_a = M}`. -/
def plaqOnReflectPlane {Nτ M : ℕ} (a : Fin 3) : TorusPlaq Nτ (2 * M) → Prop
  | .temp _ x i => i ≠ a ∧ ((x a).val = 0 ∨ (x a).val = M)
  | .space _ x pl => pl.dir1 ≠ a ∧ pl.dir2 ≠ a ∧ ((x a).val = 0 ∨ (x a).val = M)

/-- Plaquettes lying in the open positive half-torus (not contained in `{x_a = 0} ∪ {x_a = M}`). -/
def plaqInOpenPosHalf {Nτ M : ℕ} (a : Fin 3) : TorusPlaq Nτ (2 * M) → Prop
  | .temp _ x i => if i = a then (x a).val < M else 0 < (x a).val ∧ (x a).val < M
  | .space _ x pl => if pl.dir1 = a ∨ pl.dir2 = a then (x a).val < M else 0 < (x a).val ∧ (x a).val < M

lemma zmod_neg_val_2M {M : ℕ} (hM : 1 ≤ M) (u : ZMod (2 * M)) :
    ((-u).val = 0 ∧ u.val = 0) ∨ ((-u).val = M ∧ u.val = M) ∨
      (0 < u.val ∧ u.val < M ∧ M < (-u).val ∧ (-u).val < 2 * M) ∨
      (M < u.val ∧ u.val < 2 * M ∧ 0 < (-u).val ∧ (-u).val < M) := by
  have : NeZero (2 * M) := ⟨by omega⟩
  have hlt := ZMod.val_lt u; have hlt' := ZMod.val_lt (-u)
  by_cases hu0 : u = 0
  · subst hu0; left; simp
  · have hpos : 0 < u.val := Nat.pos_of_ne_zero fun h => hu0 (by rw [← ZMod.natCast_zmod_val u, h, Nat.cast_zero])
    have hneg : (-u).val = 2 * M - u.val := by
      have hadd : ((-u).val + u.val) % (2 * M) = 0 := by rw [← ZMod.val_add, neg_add_cancel, ZMod.val_zero]
      rcases Nat.dvd_of_mod_eq_zero hadd with ⟨k, hk⟩
      have hpos' : 0 < (-u).val := Nat.pos_of_ne_zero fun h =>
        hu0 (neg_eq_zero.mp (by rw [← ZMod.natCast_zmod_val (-u), h, Nat.cast_zero]))
      have hk1 : k = 1 := by nlinarith
      subst hk1; omega
    by_cases huM : u.val = M
    · right; left; omega
    · by_cases hltM : u.val < M
      · right; right; left; omega
      · right; right; right; omega

lemma zmod_neg_add_one_val_2M {M : ℕ} (hM : 1 ≤ M) (u : ZMod (2 * M)) :
    (u.val < M ↔ M ≤ (-(u + 1)).val) := by
  have : NeZero (2 * M) := ⟨by omega⟩
  have hlt := ZMod.val_lt u
  have h1 : (1 : ZMod (2 * M)).val = 1 := by rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  have hadd : (u + 1).val = if u.val + 1 < 2 * M then u.val + 1 else 0 := by
    rw [ZMod.val_add, h1]; split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · have : u.val + 1 = 2 * M := by omega
      rw [this, Nat.mod_self]
  rcases zmod_neg_val_2M hM (u + 1) with ⟨hA, hB⟩ | ⟨hA, hB⟩ | ⟨hA, hB, hC, hD⟩ | ⟨hA, hB, hC, hD⟩ <;>
    (rw [hadd] at *; split_ifs at * <;> omega)

lemma siteReflectLink_fixed_on_plane {Nτ M : ℕ} (hM : 1 ≤ M) (a : Fin 3)
    {e : TorusLink Nτ (2 * M)} (he : linkOnReflectPlane a e) :
    siteReflectLink a e = e := by
  have hneg : ∀ u : ZMod (2 * M), u.val = 0 ∨ u.val = M → -u = u := fun u hu => by
    have : NeZero (2 * M) := ⟨by omega⟩
    rcases zmod_neg_val_2M hM u with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, h2, _, _⟩ | ⟨h1, _, _, _⟩
    · exact ZMod.val_injective (2 * M) (by omega)
    · exact ZMod.val_injective (2 * M) (by omega)
    · omega
    · omega
  cases e with
  | time t x =>
    simp only [siteReflectLink, Equiv.coe_fn_mk, TorusLink.time.injEq, true_and]
    funext j; unfold reflectSite1; by_cases hj : j = a
    · subst hj; simp [hneg _ he]
    · simp [hj]
  | space t x i =>
    rcases he with ⟨hia, hx⟩
    simp only [siteReflectLink, Equiv.coe_fn_mk, hia, ↓reduceIte, TorusLink.space.injEq, true_and, and_true]
    funext j; unfold reflectSite1; by_cases hj : j = a
    · subst hj; simp [hneg _ hx]
    · simp [hj]

lemma siteReflectLink_swaps_halves {Nτ M : ℕ} (hM : 1 ≤ M) (a : Fin 3)
    (e : TorusLink Nτ (2 * M)) :
    ¬ linkOnReflectPlane a e →
      (linkInOpenPosHalf a e ↔ ¬ linkInClosedPosHalf a (siteReflectLink a e)) := by
  intro hNotB
  cases e with
  | time t x =>
    simp only [linkInOpenPosHalf, linkInClosedPosHalf, linkOnReflectPlane, siteReflectLink,
      Equiv.coe_fn_mk, reflectSite1, Function.update_self] at hNotB ⊢
    rcases zmod_neg_val_2M hM (x a) with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, h2, h3, _⟩ | ⟨h1, _, h3, h4⟩ <;> omega
  | space t x i =>
    by_cases hi : i = a
    · subst hi
      simp only [linkInOpenPosHalf, linkInClosedPosHalf, linkOnReflectPlane, siteReflectLink,
        Equiv.coe_fn_mk, ne_eq, not_true_eq_false, false_and, not_false_eq_true, and_true,
        ↓reduceIte, reflectSite1, stepTorus, Function.update_self]
      have := zmod_neg_add_one_val_2M hM (x i)
      omega
    · simp only [linkInOpenPosHalf, linkInClosedPosHalf, linkOnReflectPlane, siteReflectLink,
        Equiv.coe_fn_mk, hi, ↓reduceIte, ne_eq, not_false_eq_true, true_and, reflectSite1,
        Function.update_self] at hNotB ⊢
      rcases zmod_neg_val_2M hM (x a) with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, h2, h3, _⟩ | ⟨h1, _, h3, h4⟩ <;> omega

end

end SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D
