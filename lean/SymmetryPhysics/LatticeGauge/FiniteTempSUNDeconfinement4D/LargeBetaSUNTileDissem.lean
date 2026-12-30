/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.LargeBetaSUNSiteDissem
import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.LargeBetaSUNPlaqBound

/-!
# 3D Tile Dissemination for Temporal Plaquettes

Combines `sunTorus_chessboard_3d_indicator` (`Chessboard3D.lean`), 4-class transverse parity
pigeonholing, and `p_plaq_transEven_le` (`LargeBetaSUNPlaqBound.lean`) to prove
`sunPer_badPlaqSet_prob_le`: any site set `Q` at fixed `(t₀, i₀)` has joint temporal-plaquette
excitation probability `≤ p_plaq ^ |Q|`.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D

open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUNTemporal
open SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
open MeasureTheory
open scoped BigOperators Matrix Real

noncomputable section

/-! ### 3. Tile Dissemination for Temporal Plaquettes -/

/-- Transverse-even corner of tile `c ∈ (ZMod (2 * M))³` reached by `tileMap3 c` from `.temp t₀ 0 i₀`. -/
def transEvenCorner {M : ℕ} (i₀ : Fin 3) (c : TorusSite (2 * M)) : TorusSite (2 * M) :=
  fun a => if a = i₀ then c a else if (c a).val % 2 = 0 then c a else c a + 1

lemma transEvenCorner_mem {M : ℕ} [NeZero M] (i₀ : Fin 3) (c : TorusSite (2 * M)) :
    transEvenCorner i₀ c ∈ transEvenSet M i₀ := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha => ?_⟩
  simp only [transEvenCorner, ha, ↓reduceIte]
  split_ifs with h
  · exact h
  · rw [zmod_add_one_val_mod_two]; omega

private lemma group_refl_temp_plaq {G : Type*} [Group G] (u v1 u2 v0 : G) :
    u2 * v1⁻¹ * u⁻¹ * v0 = v0⁻¹ * (u * v1 * u2⁻¹ * v0⁻¹)⁻¹ * (v0⁻¹)⁻¹ := by group

lemma hsDist_sunTorusPlaqHol_siteReflect {Nτ L N : ℕ} (a : Fin 3)
    (U : SUNTorusConfig Nτ L N) (t : ZMod Nτ) (x : TorusSite L) (i₀ : Fin 3) :
    hsDist N (sunTorusPlaqHol (siteReflectConfig a U) (.temp t x i₀)) 1 =
      hsDist N (sunTorusPlaqHol U (.temp t (if i₀ = a then reflectSite1 a (stepTorus x a)
        else reflectSite1 a x) i₀)) 1 := by
  by_cases hi : i₀ = a
  · subst hi
    simp only [sunTorusPlaqHol, siteReflectConfig_apply, ↓reduceIte, inv_inv]
    set y := reflectSite1 i₀ (stepTorus x i₀)
    have hy : stepTorus y i₀ = reflectSite1 i₀ x := reflectSite1_step_self_invol i₀ x
    rw [← hy, group_refl_temp_plaq (U (.time t y)) (U (.space (t + 1) y i₀))
      (U (.time t (stepTorus y i₀))) (U (.space t y i₀))]
    have h1 : hsDist N ((U (.space t y i₀))⁻¹ *
        (U (.time t y) * U (.space (t + 1) y i₀) * (U (.time t (stepTorus y i₀)))⁻¹ *
          (U (.space t y i₀))⁻¹)⁻¹ * ((U (.space t y i₀))⁻¹)⁻¹)
        ((U (.space t y i₀))⁻¹ * 1 * ((U (.space t y i₀))⁻¹)⁻¹) =
      hsDist N (U (.time t y) * U (.space (t + 1) y i₀) * (U (.time t (stepTorus y i₀)))⁻¹ *
          (U (.space t y i₀))⁻¹)⁻¹ 1 := hsDist_conj N _ _ _
    rw [show (U (.space t y i₀))⁻¹ * (1 : CompactSU N) * ((U (.space t y i₀))⁻¹)⁻¹ = 1 by simp] at h1
    rw [h1, hsDist_inv_one]
  · simp only [sunTorusPlaqHol, siteReflectConfig_apply, hi, ↓reduceIte, reflectSite1_step_ne a hi]

lemma hsDist_sunTorusPlaqHol_torusStripMap {Nτ M N : ℕ} [NeZero M] (a : Fin 3) (r : ℕ)
    (U : SUNTorusConfig Nτ (2 * M) N) (t : ZMod Nτ) (x : TorusSite (2 * M)) (i₀ : Fin 3) :
    hsDist N (sunTorusPlaqHol (torusStripMap a r U) (.temp t x i₀)) 1 =
      hsDist N (sunTorusPlaqHol U (.temp t (Function.update x a
        (if r % 2 = 0 then x a + (r : ZMod (2 * M))
         else if i₀ = a then (r : ZMod (2 * M)) - x a
         else -(x a) + ((r + 1 : ℕ) : ZMod (2 * M)))) i₀)) 1 := by
  by_cases hr : r % 2 = 0
  · rw [torusStripMap_even a hr, sunTorusPlaqHol_shift]
    simp [hr, shiftPlaq1, shiftSite1]
  · rw [torusStripMap_odd a hr, hsDist_sunTorusPlaqHol_siteReflect, sunTorusPlaqHol_shift]
    simp only [hr, ↓reduceIte, shiftPlaq1, Equiv.coe_fn_mk]
    congr 2; congr 1; funext j
    by_cases hi : i₀ = a
    · simp only [hi, ↓reduceIte, shiftSite1, reflectSite1, stepTorus]
      by_cases hj : j = a
      · subst hj; simp; ring
      · simp [hj]
    · simp only [hi, ↓reduceIte, shiftSite1, reflectSite1]
      by_cases hj : j = a
      · subst hj; simp
      · simp [hj]

lemma hsDist_sunTorusPlaqHol_tileMap3_zero {Nτ M N : ℕ} [NeZero M] (c : TorusSite (2 * M))
    (U : SUNTorusConfig Nτ (2 * M) N) (t₀ : ZMod Nτ) (i₀ : Fin 3) :
    hsDist N (sunTorusPlaqHol (tileMap3 c U) (.temp t₀ 0 i₀)) 1 =
      hsDist N (sunTorusPlaqHol U (.temp t₀ (transEvenCorner i₀ c) i₀)) 1 := by
  unfold tileMap3
  rw [MeasurableEquiv.trans_apply, MeasurableEquiv.trans_apply,
    hsDist_sunTorusPlaqHol_torusStripMap, hsDist_sunTorusPlaqHol_torusStripMap,
    hsDist_sunTorusPlaqHol_torusStripMap]
  congr 2; congr 1
  funext a
  have hc : ∀ j : Fin 3, ((c j).val : ZMod (2 * M)) = c j := fun j => ZMod.natCast_zmod_val (c j)
  fin_cases i₀ <;> fin_cases a <;> simp [transEvenCorner, hc]

lemma card_preimage_transEvenCorner {M : ℕ} [NeZero M] (i₀ : Fin 3)
    (Q : Finset (TorusSite (2 * M))) (hQ : Q ⊆ transEvenSet M i₀) :
    (Finset.univ.filter fun c : TorusSite (2 * M) => transEvenCorner i₀ c ∈ Q).card = 4 * Q.card := by
  let S := { c : TorusSite (2 * M) // transEvenCorner i₀ c ∈ Q }
  let Ax := { a : Fin 3 // a ≠ i₀ }
  have hEven : ∀ z ∈ Q, ∀ a : Fin 3, a ≠ i₀ → (z a).val % 2 = 0 := fun z hz =>
    (Finset.mem_filter.mp (hQ hz)).2
  let e : ({ z : TorusSite (2 * M) // z ∈ Q } × (Ax → Bool)) ≃ S :=
    { toFun := fun ⟨⟨z, hz⟩, b⟩ =>
        ⟨fun a => if h : a = i₀ then z a else if b ⟨a, h⟩ then z a else z a - 1, by
          have hEq : transEvenCorner i₀ (fun a => if h : a = i₀ then z a else if b ⟨a, h⟩ then z a else z a - 1) = z :=
            funext fun a => by
              dsimp only [transEvenCorner]
              by_cases h : a = i₀
              · simp [h]
              · simp only [h, ↓reduceDIte, ↓reduceIte]
                cases hb : b ⟨a, h⟩
                · simp [zmod_sub_one_val_odd_of_even (hEven z hz a h)]
                · simp [hEven z hz a h]
          rwa [hEq]⟩
      invFun := fun ⟨c, hc⟩ => (⟨transEvenCorner i₀ c, hc⟩, fun ⟨a, _⟩ => decide ((c a).val % 2 = 0))
      left_inv := fun ⟨⟨z, hz⟩, b⟩ => by
        refine Prod.ext (Subtype.ext (funext fun a => ?_)) (funext fun ⟨a, ha⟩ => ?_)
        · dsimp only [transEvenCorner]
          by_cases h : a = i₀
          · simp [h]
          · simp only [h, ↓reduceDIte, ↓reduceIte]
            cases hb : b ⟨a, h⟩
            · simp [zmod_sub_one_val_odd_of_even (hEven z hz a h)]
            · simp [hEven z hz a h]
        · simp only [ha, ↓reduceDIte]
          cases hb : b ⟨a, ha⟩
          · simp [zmod_sub_one_val_odd_of_even (hEven z hz a ha)]
          · simp [hEven z hz a ha]
      right_inv := fun ⟨c, _⟩ => Subtype.ext (funext fun a => by
        dsimp only [transEvenCorner]
        by_cases h : a = i₀
        · simp [h]
        · by_cases hp : (c a).val % 2 = 0 <;> simp [h, hp]) }
  rw [← Fintype.card_subtype, ← Fintype.card_congr e, Fintype.card_prod, Fintype.card_coe,
    Fintype.card_fun, Fintype.card_bool]
  have hAx : Fintype.card Ax = 2 := by
    have hF : ∀ d : Fin 3, (Finset.univ.filter (fun a : Fin 3 => a ≠ d)).card = 2 := by
      intro d; fin_cases d <;> decide
    simpa [Ax, Fintype.card_subtype] using hF i₀
  rw [hAx]; ring

/-- **Arbitrary-Subset Temporal-Plaquette Excitation Bound:**
for every finite set `Q ⊆ (ZMod (2 * M))³`, fixed `(t₀, i₀)`, and `δ ∈ ℝ`,
`ℙ(∀ x ∈ Q, δ ≤ hsDist N U_{.temp t₀ x i₀} 1) ≤ (ℙ(allTempPlaqTransEvenEvent)^{1 / (8 M³)}) ^ |Q|`. -/
theorem sunPer_badPlaqSet_prob_le {Nτ M N : ℕ} [NeZero Nτ] [NeZero M]
    (βt βs δ : ℝ) (t₀ : ZMod Nτ) (i₀ : Fin 3) (Q : Finset (TorusSite (2 * M))) :
    sunPerExpectR Nτ (2 * M) N βt βs
        ({ U : SUNTorusConfig Nτ (2 * M) N | ∀ x ∈ Q, δ ≤ hsDist N (sunTorusPlaqHol U (.temp t₀ x i₀)) 1 }.indicator 1) ≤
      ((sunPerExpectR Nτ (2 * M) N βt βs ((allTempPlaqTransEvenEvent Nτ M N t₀ i₀ δ).indicator 1)) ^
        (1 / (((2 * M) ^ 3 : ℕ) : ℝ))) ^ Q.card := by
  have hM : 1 ≤ M := Nat.pos_of_ne_zero (NeZero.ne M)
  let Ax := { a : Fin 3 // a ≠ i₀ }
  have hAxCard : Fintype.card (Ax → Bool) = 4 := by
    rw [Fintype.card_fun, Fintype.card_bool]
    have hF : ∀ d : Fin 3, (Finset.univ.filter (fun a : Fin 3 => a ≠ d)).card = 2 := by
      intro d; fin_cases d <;> decide
    have hAx : Fintype.card Ax = 2 := by simpa [Ax, Fintype.card_subtype] using hF i₀
    rw [hAx]; norm_num
  let par : TorusSite (2 * M) → (Ax → Bool) := fun x a => decide ((x a.1).val % 2 = 0)
  have hSum : ∑ p : Ax → Bool, (Q.filter fun x => par x = p).card = Q.card := by
    rw [← Finset.card_biUnion (by intro p₁ _ p₂ _ hne; exact Finset.disjoint_filter.mpr fun _ _ h1 h2 => hne (h1.symm.trans h2))]
    congr 1; ext x; simp
  have hEx : ∃ p₀ : Ax → Bool, Q.card ≤ 4 * (Q.filter fun x => par x = p₀).card := by
    by_contra hAll; push Not at hAll
    have hLt : ∑ p : Ax → Bool, 4 * (Q.filter fun x => par x = p).card < ∑ _p : Ax → Bool, Q.card :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun p _ => hAll p
    rw [← Finset.mul_sum, hSum, Finset.sum_const, Finset.card_univ, hAxCard, smul_eq_mul] at hLt
    omega
  rcases hEx with ⟨p₀, hp₀⟩
  let Q0 : Finset (TorusSite (2 * M)) := Q.filter fun x => par x = p₀
  let v : TorusSite (2 * M) := fun a => if h : a = i₀ then 0 else if p₀ ⟨a, h⟩ then 0 else 1
  let Q' : Finset (TorusSite (2 * M)) := Q0.image fun x => x + v
  have hQ'card : Q'.card = Q0.card := Finset.card_image_of_injective _ fun x y h => add_right_cancel h
  have hQ'sub : Q' ⊆ transEvenSet M i₀ := fun z hz => by
    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a ha => ?_⟩
    have hxP : decide ((x a).val % 2 = 0) = p₀ ⟨a, ha⟩ := congrFun (Finset.mem_filter.mp hx).2 ⟨a, ha⟩
    dsimp only [v]; simp only [Pi.add_apply, ha, ↓reduceDIte]
    cases hp : p₀ ⟨a, ha⟩
    · simp only [Bool.false_eq_true, ↓reduceIte, zmod_add_one_val_mod_two]
      rw [hp] at hxP; have hne : (x a).val % 2 ≠ 0 := by simpa using hxP
      omega
    · simp only [↓reduceIte, add_zero]
      rw [hp] at hxP; exact of_decide_eq_true hxP
  have hMeasPlaq : ∀ x : TorusSite (2 * M),
      MeasurableSet { U : SUNTorusConfig Nτ (2 * M) N | δ ≤ hsDist N (sunTorusPlaqHol U (.temp t₀ x i₀)) 1 } := fun x =>
    (isClosed_le continuous_const ((continuous_hsDist_right N 1).comp (continuous_sunTorusPlaqHol _))).measurableSet
  have hMeasSet : ∀ T : Finset (TorusSite (2 * M)),
      MeasurableSet { U : SUNTorusConfig Nτ (2 * M) N | ∀ x ∈ T, δ ≤ hsDist N (sunTorusPlaqHol U (.temp t₀ x i₀)) 1 } := fun T => by
    have hEq : { U : SUNTorusConfig Nτ (2 * M) N | ∀ x ∈ T, δ ≤ hsDist N (sunTorusPlaqHol U (.temp t₀ x i₀)) 1 } =
        ⋂ x ∈ T, { U | δ ≤ hsDist N (sunTorusPlaqHol U (.temp t₀ x i₀)) 1 } := by ext U; simp
    rw [hEq]; exact Finset.measurableSet_biInter _ fun x _ => hMeasPlaq x
  have hMono : sunPerExpectR Nτ (2 * M) N βt βs
        ({ U : SUNTorusConfig Nτ (2 * M) N | ∀ x ∈ Q, δ ≤ hsDist N (sunTorusPlaqHol U (.temp t₀ x i₀)) 1 }.indicator 1) ≤
      sunPerExpectR Nτ (2 * M) N βt βs
        ({ U : SUNTorusConfig Nτ (2 * M) N | ∀ x ∈ Q0, δ ≤ hsDist N (sunTorusPlaqHol U (.temp t₀ x i₀)) 1 }.indicator 1) :=
    sunPerExpectR_indicator_mono βt βs (hMeasSet Q) (hMeasSet Q0) fun U hU x hx => hU x (Finset.mem_filter.mp hx).1
  have hShiftEq : sunPerExpectR Nτ (2 * M) N βt βs
        ({ U : SUNTorusConfig Nτ (2 * M) N | ∀ x ∈ Q0, δ ≤ hsDist N (sunTorusPlaqHol U (.temp t₀ x i₀)) 1 }.indicator 1) =
      sunPerExpectR Nτ (2 * M) N βt βs
        ({ U : SUNTorusConfig Nτ (2 * M) N | ∀ z ∈ Q', δ ≤ hsDist N (sunTorusPlaqHol U (.temp t₀ z i₀)) 1 }.indicator 1) := by
    rw [← sunPerExpectR_shift3 v βt βs]
    refine congrArg (sunPerExpectR Nτ (2 * M) N βt βs) (funext fun U => ?_)
    let EQ0 : Set (SUNTorusConfig Nτ (2 * M) N) :=
      { U | ∀ x ∈ Q0, δ ≤ hsDist N (sunTorusPlaqHol U (.temp t₀ x i₀)) 1 }
    let EQ' : Set (SUNTorusConfig Nτ (2 * M) N) :=
      { U | ∀ z ∈ Q', δ ≤ hsDist N (sunTorusPlaqHol U (.temp t₀ z i₀)) 1 }
    have hIff : shiftTorusConfig3 v U ∈ EQ0 ↔ U ∈ EQ' := by
      show (∀ x ∈ Q0, δ ≤ hsDist N (sunTorusPlaqHol (shiftTorusConfig3 v U) (.temp t₀ x i₀)) 1) ↔
        (∀ z ∈ Q', δ ≤ hsDist N (sunTorusPlaqHol U (.temp t₀ z i₀)) 1)
      simp only [shiftTorusConfig3_tempPlaqHol, Q', Finset.mem_image]
      exact ⟨fun h _ ⟨x, hx, hzx⟩ => hzx ▸ h x hx, fun h x hx => h (x + v) ⟨x, hx, rfl⟩⟩
    change EQ0.indicator (1 : SUNTorusConfig Nτ (2 * M) N → ℝ) (shiftTorusConfig3 v U) =
      EQ'.indicator (1 : SUNTorusConfig Nτ (2 * M) N → ℝ) U
    by_cases hU : U ∈ EQ'
    · rw [Set.indicator_of_mem hU, Set.indicator_of_mem (hIff.mpr hU)]; rfl
    · rw [Set.indicator_of_notMem hU, Set.indicator_of_notMem (fun h => hU (hIff.mp h))]
  -- Apply 3D chessboard to `E0 = { U | δ ≤ hsDist N U_{.temp t₀ 0 i₀} 1 }` on `C = transEvenCorner⁻¹(Q')`
  let E0 : Set (SUNTorusConfig Nτ (2 * M) N) :=
    { U | δ ≤ hsDist N (sunTorusPlaqHol U (.temp t₀ 0 i₀)) 1 }
  have hEsup : ∀ U V : SUNTorusConfig Nτ (2 * M) N,
      (∀ e, linkInUnitCube e → U e = V e) → (U ∈ E0 ↔ V ∈ E0) := fun U V hUV => by
    have h1 : U (.time t₀ 0) = V (.time t₀ 0) :=
      hUV (.time t₀ 0) fun a => Or.inl (by simp)
    have h2 : U (.space (t₀ + 1) 0 i₀) = V (.space (t₀ + 1) 0 i₀) :=
      hUV (.space (t₀ + 1) 0 i₀) fun a => by dsimp only [linkInUnitStrip]; split_ifs <;> simp
    have h3 : U (.time t₀ (stepTorus 0 i₀)) = V (.time t₀ (stepTorus 0 i₀)) :=
      hUV (.time t₀ (stepTorus 0 i₀)) fun a => by
        dsimp only [linkInUnitStrip, stepTorus]
        by_cases ha : a = i₀
        · subst ha; right; simp [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * M)]
        · left; simp [ha]
    have h4 : U (.space t₀ 0 i₀) = V (.space t₀ 0 i₀) :=
      hUV (.space t₀ 0 i₀) fun a => by dsimp only [linkInUnitStrip]; split_ifs <;> simp
    have hEq : sunTorusPlaqHol U (.temp t₀ 0 i₀) = sunTorusPlaqHol V (.temp t₀ 0 i₀) := by
      simp [sunTorusPlaqHol, h1, h2, h3, h4]
    simp [E0, hEq]
  let C : Finset (TorusSite (2 * M)) := Finset.univ.filter fun c => transEvenCorner i₀ c ∈ Q'
  have hCcard : C.card = 4 * Q'.card := card_preimage_transEvenCorner i₀ Q' hQ'sub
  have hCB := sunTorus_chessboard_3d_indicator (Nτ := Nτ) (M := M) (N := N) hM βt βs E0 (hMeasPlaq 0) hEsup C
  let EQ'set : Set (SUNTorusConfig Nτ (2 * M) N) :=
    { U | ∀ z ∈ Q', δ ≤ hsDist N (sunTorusPlaqHol U (.temp t₀ z i₀)) 1 }
  have hLHS : (fun U : SUNTorusConfig Nτ (2 * M) N => ∏ c ∈ C, E0.indicator (fun _ => (1 : ℝ)) (tileMap3 c U)) =
      EQ'set.indicator 1 := by
    funext U
    by_cases hU : U ∈ EQ'set
    · rw [Set.indicator_of_mem hU, Pi.one_apply]
      refine Finset.prod_eq_one fun c hc => ?_
      have hMem : tileMap3 c U ∈ E0 := by
        show δ ≤ hsDist N (sunTorusPlaqHol (tileMap3 c U) (.temp t₀ 0 i₀)) 1
        rw [hsDist_sunTorusPlaqHol_tileMap3_zero]
        exact hU (transEvenCorner i₀ c) (Finset.mem_filter.mp hc).2
      rw [Set.indicator_of_mem hMem]
    · rw [Set.indicator_of_notMem hU]
      have hNotAll : ¬ ∀ z ∈ Q', δ ≤ hsDist N (sunTorusPlaqHol U (.temp t₀ z i₀)) 1 := hU
      push Not at hNotAll; rcases hNotAll with ⟨z, hzQ', hzLt⟩
      have hzFixed : transEvenCorner i₀ z = z := funext fun a => by
        dsimp only [transEvenCorner]; by_cases ha : a = i₀
        · simp [ha]
        · simp [ha, (Finset.mem_filter.mp (hQ'sub hzQ')).2 a ha]
      have hzC : z ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hzFixed]⟩
      refine Finset.prod_eq_zero hzC ?_
      have hNot : tileMap3 z U ∉ E0 := by
        show ¬ (δ ≤ hsDist N (sunTorusPlaqHol (tileMap3 z U) (.temp t₀ 0 i₀)) 1)
        rw [hsDist_sunTorusPlaqHol_tileMap3_zero, hzFixed]
        exact not_le.mpr hzLt
      rw [Set.indicator_of_notMem hNot]
  have hRHS : (fun U : SUNTorusConfig Nτ (2 * M) N =>
        ∏ c : TorusSite (2 * M), E0.indicator (fun _ => (1 : ℝ)) (tileMap3 c U)) =
      (allTempPlaqTransEvenEvent Nτ M N t₀ i₀ δ).indicator 1 := by
    funext U
    by_cases hU : U ∈ allTempPlaqTransEvenEvent Nτ M N t₀ i₀ δ
    · rw [Set.indicator_of_mem hU, Pi.one_apply]
      refine Finset.prod_eq_one fun c _ => ?_
      have hMem : tileMap3 c U ∈ E0 := by
        show δ ≤ hsDist N (sunTorusPlaqHol (tileMap3 c U) (.temp t₀ 0 i₀)) 1
        rw [hsDist_sunTorusPlaqHol_tileMap3_zero]
        exact hU (transEvenCorner i₀ c) (transEvenCorner_mem i₀ c)
      rw [Set.indicator_of_mem hMem]
    · rw [Set.indicator_of_notMem hU]
      have hNotAll : ¬ ∀ z ∈ transEvenSet M i₀, δ ≤ hsDist N (sunTorusPlaqHol U (.temp t₀ z i₀)) 1 := hU
      push Not at hNotAll
      rcases hNotAll with ⟨z, hzTE, hzLt⟩
      have hzFixed : transEvenCorner i₀ z = z := funext fun a => by
        dsimp only [transEvenCorner]; by_cases ha : a = i₀
        · simp [ha]
        · simp [ha, (Finset.mem_filter.mp hzTE).2 a ha]
      refine Finset.prod_eq_zero (Finset.mem_univ z) ?_
      have hNot : tileMap3 z U ∉ E0 := by
        show ¬ (δ ≤ hsDist N (sunTorusPlaqHol (tileMap3 z U) (.temp t₀ 0 i₀)) 1)
        rw [hsDist_sunTorusPlaqHol_tileMap3_zero, hzFixed]; exact not_le.mpr hzLt
      rw [Set.indicator_of_notMem hNot]
  rw [hLHS, hRHS, hCcard, hQ'card] at hCB
  have hL0 : 0 ≤ sunPerExpectR Nτ (2 * M) N βt βs
      ({ U : SUNTorusConfig Nτ (2 * M) N | ∀ z ∈ Q', δ ≤ hsDist N (sunTorusPlaqHol U (.temp t₀ z i₀)) 1 }.indicator 1) :=
    div_nonneg (integral_nonneg fun U => mul_nonneg (sunTorusAnisoWeight_pos N βt βs U).le
      (Set.indicator_nonneg (fun _ _ => zero_le_one) U)) (sunPerZ_pos Nτ (2 * M) N βt βs).le
  have hR0 : 0 ≤ sunPerExpectR Nτ (2 * M) N βt βs ((allTempPlaqTransEvenEvent Nτ M N t₀ i₀ δ).indicator 1) :=
    div_nonneg (integral_nonneg fun U => mul_nonneg (sunTorusAnisoWeight_pos N βt βs U).le
      (Set.indicator_nonneg (fun _ _ => zero_le_one) U)) (sunPerZ_pos Nτ (2 * M) N βt βs).le
  have hR1 : sunPerExpectR Nτ (2 * M) N βt βs ((allTempPlaqTransEvenEvent Nτ M N t₀ i₀ δ).indicator 1) ≤ 1 :=
    sunPerExpectR_indicator_le_one βt βs _ (hMeasSet (transEvenSet M i₀))
  have hVpos : (0 : ℝ) < (((2 * M) ^ 3 : ℕ) : ℝ) := by positivity
  have hRoot := Real.rpow_le_rpow (pow_nonneg hL0 _) hCB (by positivity : (0 : ℝ) ≤ 1 / (((2 * M) ^ 3 : ℕ) : ℝ))
  rw [← Real.rpow_natCast, ← Real.rpow_mul hL0, mul_one_div_cancel hVpos.ne', Real.rpow_one] at hRoot
  set p := (sunPerExpectR Nτ (2 * M) N βt βs ((allTempPlaqTransEvenEvent Nτ M N t₀ i₀ δ).indicator 1)) ^
    (1 / (((2 * M) ^ 3 : ℕ) : ℝ))
  have hp0 : 0 ≤ p := Real.rpow_nonneg hR0 _
  have hp1 : p ≤ 1 := Real.rpow_le_one hR0 hR1 (by positivity)
  have hRpowEq : (sunPerExpectR Nτ (2 * M) N βt βs
        ((allTempPlaqTransEvenEvent Nτ M N t₀ i₀ δ).indicator 1) ^ (4 * Q0.card)) ^
        (1 / (((2 * M) ^ 3 : ℕ) : ℝ)) = p ^ (4 * Q0.card) := by
    dsimp only [p]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR0, ← Real.rpow_natCast, ← Real.rpow_mul hR0]
    congr 1; ring
  rw [hRpowEq] at hRoot
  exact (hMono.trans (hShiftEq.le.trans hRoot)).trans (pow_le_pow_of_le_one hp0 hp1 hp₀)

end

end SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D
