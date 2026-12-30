/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.LargeBetaSUNBondBounds

/-!
# Three-Way Configuration Splitting and Spatial Gauge-Shift Equivalences on `S¹_{N_τ} × (ZMod L)³`

Provides the measure-preserving `MeasurableEquiv` infrastructure used by
`LargeBetaSUNFactorize.lean` to integrate out spatial links and intermediate temporal slices at
`β_s = 0`:
1. `μSite`: normalized product Haar probability measure on `TorusSite L → CompactSU N`.
2. `conjShiftMEquivSU`, `shiftSpaceMEquiv`: measure-preserving left-right gauge shift on spatial links.
3. `torusLinkSplit3Equiv`, `torusConfigSplit3MEquiv`, `mp_torusConfigSplit3_symm`: three-way split
   of `SUNTorusConfig Nτ L N` into `(Ui, Ul, Us)` preserving product Haar measure.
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

/-- Normalized product Haar probability measure on `TorusSite L → CompactSU N`. -/
def μSite (L N : ℕ) [NeZero L] : Measure (TorusSite L → CompactSU N) :=
  Measure.pi fun _ => suNHaarMeasure N

instance instIsProbμSite (L N : ℕ) [NeZero L] : IsProbabilityMeasure (μSite L N) := by
  unfold μSite; infer_instance

lemma prodPath_snoc' {N : ℕ} : ∀ (m : ℕ) (f : ℕ → CompactSU N),
    prodPath (fun k : Fin (m + 1) => f k.1) = prodPath (fun k : Fin m => f k.1) * f m
  | 0, f => by simp [prodPath_one, prodPath_zero]
  | m + 1, f => by
      rw [prodPath_succ, prodPath_succ (fun k : Fin (m + 1) => f k.1), mul_assoc]
      exact congrArg (f 0 * ·) (prodPath_snoc' m (fun k => f (k + 1)))

private lemma group_left_right_inv {G : Type*} [Group G] (a b u : G) :
    a * (a⁻¹ * u * b) * b⁻¹ = u := by group

/-- Left-right multiplication `MeasurableEquiv` `u ↦ a⁻¹ * u * b` on `CompactSU N`. -/
def conjShiftMEquivSU {N : ℕ} (a b : CompactSU N) : CompactSU N ≃ᵐ CompactSU N where
  toFun u := a⁻¹ * u * b
  invFun u := a * u * b⁻¹
  left_inv u := group_left_right_inv a b u
  right_inv u := by simpa [inv_inv] using group_left_right_inv a⁻¹ b⁻¹ u
  measurable_toFun := ((continuous_suN_mul_const N b).comp (continuous_suN_const_mul N a⁻¹)).measurable
  measurable_invFun := ((continuous_suN_mul_const N b⁻¹).comp (continuous_suN_const_mul N a)).measurable

lemma mp_conjShiftMEquivSU {N : ℕ} (a b : CompactSU N) :
    MeasurePreserving (conjShiftMEquivSU a b) (suNHaarMeasure N) (suNHaarMeasure N) :=
  measurePreserving_left_right_mul_suN N a⁻¹ b

/-- Three-way splitting of `TorusLink Nτ L` into initial temporal links (`t < N_τ - 1`),
final temporal links (`t = N_τ - 1`), and spatial links `((x, i), k)`. -/
def torusLinkSplit3Equiv (Nτ L : ℕ) [NeZero Nτ] :
    TorusLink Nτ L ≃ ((TorusSite L × Fin (Nτ - 1)) ⊕ TorusSite L) ⊕ ((TorusSite L × Fin 3) × Fin Nτ) where
  toFun
    | .time t x =>
      if h : t.val < Nτ - 1 then Sum.inl (Sum.inl (x, ⟨t.val, h⟩))
      else Sum.inl (Sum.inr x)
    | .space t x i => Sum.inr ((x, i), ⟨t.val, ZMod.val_lt t⟩)
  invFun
    | Sum.inl (Sum.inl (x, k)) => .time (k.1 : ZMod Nτ) x
    | Sum.inl (Sum.inr x) => .time ((Nτ - 1 : ℕ) : ZMod Nτ) x
    | Sum.inr ((x, i), k) => .space (k.1 : ZMod Nτ) x i
  left_inv e := by
    have hNτ : 0 < Nτ := Nat.pos_of_ne_zero (NeZero.ne Nτ)
    cases e with
    | time t x =>
      have hlt := ZMod.val_lt t
      dsimp only; split_ifs with h
      · simp
      · have hEq : t.val = Nτ - 1 := by omega
        change TorusLink.time ((Nτ - 1 : ℕ) : ZMod Nτ) x = TorusLink.time t x
        rw [← hEq, ZMod.natCast_zmod_val]
    | space t x i => simp
  right_inv s := by
    have hNτ : 0 < Nτ := Nat.pos_of_ne_zero (NeZero.ne Nτ)
    rcases s with (⟨x, k⟩ | x) | ⟨⟨x, i⟩, k⟩
    · have hk : k.1 < Nτ := by omega
      simp [ZMod.val_natCast_of_lt hk, k.isLt]
    · have hlt : Nτ - 1 < Nτ := by omega
      simp [ZMod.val_natCast_of_lt hlt]
    · simp [ZMod.val_natCast_of_lt k.isLt]

/-- Three-way `MeasurableEquiv` splitting `SUNTorusConfig Nτ L N` into `(Ui, Ul, Us)`. -/
def torusConfigSplit3MEquiv (Nτ L N : ℕ) [NeZero Nτ] :
    SUNTorusConfig Nτ L N ≃ᵐ
      ((TorusSite L × Fin (Nτ - 1) → CompactSU N) × (TorusSite L → CompactSU N)) ×
      ((TorusSite L × Fin 3) → Fin Nτ → CompactSU N) where
  toFun U :=
    ((fun xk => U (.time (xk.2.1 : ZMod Nτ) xk.1),
      fun x => U (.time ((Nτ - 1 : ℕ) : ZMod Nτ) x)),
     fun xi k => U (.space (k.1 : ZMod Nτ) xi.1 xi.2))
  invFun p e := match e with
    | .time t x => if h : t.val < Nτ - 1 then p.1.1 (x, ⟨t.val, h⟩) else p.1.2 x
    | .space t x i => p.2 (x, i) ⟨t.val, ZMod.val_lt t⟩
  left_inv U := funext fun e => by
    have hNτ : 0 < Nτ := Nat.pos_of_ne_zero (NeZero.ne Nτ)
    cases e with
    | time t x =>
      have hlt := ZMod.val_lt t
      dsimp only; split_ifs with h
      · simp
      · have hEq : t.val = Nτ - 1 := by omega
        congr 1; congr 1
        rw [← hEq, ZMod.natCast_zmod_val]
    | space t x i => simp
  right_inv p := by
    have hNτ : 0 < Nτ := Nat.pos_of_ne_zero (NeZero.ne Nτ)
    refine Prod.ext (Prod.ext (funext fun xk => ?_) (funext fun x => ?_))
      (funext fun xi => funext fun k => ?_)
    · have hk : xk.2.1 < Nτ := by omega
      dsimp only; simp [ZMod.val_natCast_of_lt hk, xk.2.isLt]
    · have hlt : Nτ - 1 < Nτ := by omega
      dsimp only; simp [ZMod.val_natCast_of_lt hlt]
    · dsimp only; simp [ZMod.val_natCast_of_lt k.isLt]
  measurable_toFun :=
    ((measurable_pi_lambda _ fun _ => measurable_pi_apply _).prodMk
      (measurable_pi_lambda _ fun _ => measurable_pi_apply _)).prodMk
    (measurable_pi_lambda _ fun _ => measurable_pi_lambda _ fun _ => measurable_pi_apply _)
  measurable_invFun := measurable_pi_lambda _ fun e => by
    cases e with
    | time t x =>
      change Measurable fun p : ((TorusSite L × Fin (Nτ - 1) → CompactSU N) × (TorusSite L → CompactSU N)) ×
          ((TorusSite L × Fin 3) → Fin Nτ → CompactSU N) =>
        if h : t.val < Nτ - 1 then p.1.1 (x, ⟨t.val, h⟩) else p.1.2 x
      by_cases h : t.val < Nτ - 1
      · simp only [dif_pos h]; exact ((measurable_pi_apply _).comp measurable_fst).comp measurable_fst
      · simp only [dif_neg h]; exact ((measurable_pi_apply _).comp measurable_snd).comp measurable_fst
    | space t x i =>
      exact (measurable_pi_apply (⟨t.val, ZMod.val_lt t⟩ : Fin Nτ)).comp
        ((measurable_pi_apply (x, i)).comp measurable_snd)

lemma mp_torusConfigSplit3_symm (Nτ L N : ℕ) [NeZero Nτ] [NeZero L] :
    MeasurePreserving (torusConfigSplit3MEquiv Nτ L N).symm
      (((Measure.pi fun _ : TorusSite L × Fin (Nτ - 1) => suNHaarMeasure N).prod (μSite L N)).prod
        (Measure.pi fun _ : TorusSite L × Fin 3 => μFinSU Nτ N))
      (μSUNTorus Nτ L N) := by
  have hNτ : 0 < Nτ := Nat.pos_of_ne_zero (NeZero.ne Nτ)
  let μI : Measure (TorusSite L × Fin (Nτ - 1) → CompactSU N) := Measure.pi fun _ => suNHaarMeasure N
  let μS : Measure ((TorusSite L × Fin 3) → Fin Nτ → CompactSU N) := Measure.pi fun _ => μFinSU Nτ N
  refine ⟨(torusConfigSplit3MEquiv Nτ L N).symm.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (torusConfigSplit3MEquiv Nτ L N).symm.measurable (MeasurableSet.univ_pi hs)]
  let sI : TorusSite L × Fin (Nτ - 1) → Set (CompactSU N) := fun xk => s (.time (xk.2.1 : ZMod Nτ) xk.1)
  let sL : TorusSite L → Set (CompactSU N) := fun x => s (.time ((Nτ - 1 : ℕ) : ZMod Nτ) x)
  let sS : TorusSite L × Fin 3 → Set (Fin Nτ → CompactSU N) :=
    fun xi => Set.univ.pi fun k => s (.space (k.1 : ZMod Nτ) xi.1 xi.2)
  have hPre : (torusConfigSplit3MEquiv Nτ L N).symm ⁻¹' (Set.univ.pi s) =
      ((Set.univ.pi sI) ×ˢ (Set.univ.pi sL)) ×ˢ (Set.univ.pi sS) := by
    ext ⟨⟨Ui, Ul⟩, Us⟩
    simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, sI, sL, sS]
    constructor
    · intro h
      refine ⟨⟨fun xk => ?_, fun x => ?_⟩, fun xi k => ?_⟩
      · have hk : xk.2.1 < Nτ := by omega
        have := h (.time (xk.2.1 : ZMod Nτ) xk.1)
        simpa [torusConfigSplit3MEquiv, ZMod.val_natCast_of_lt hk, xk.2.isLt] using this
      · have hlt : Nτ - 1 < Nτ := by omega
        have := h (.time ((Nτ - 1 : ℕ) : ZMod Nτ) x)
        simpa [torusConfigSplit3MEquiv, ZMod.val_natCast_of_lt hlt] using this
      · have := h (.space (k.1 : ZMod Nτ) xi.1 xi.2)
        simpa [torusConfigSplit3MEquiv, ZMod.val_natCast_of_lt k.isLt] using this
    · rintro ⟨⟨h1, h2⟩, h3⟩ e; cases e with
      | time t x =>
        change (if h : t.val < Nτ - 1 then Ui (x, ⟨t.val, h⟩) else Ul x) ∈ s (.time t x)
        split_ifs with h
        · have := h1 (x, ⟨t.val, h⟩); simpa using this
        · have hlt := ZMod.val_lt t
          have hEq : t.val = Nτ - 1 := by omega
          have := h2 x; rwa [← hEq, ZMod.natCast_zmod_val] at this
      | space t x i =>
        have := h3 (x, i) ⟨t.val, ZMod.val_lt t⟩
        simpa [torusConfigSplit3MEquiv] using this
  rw [hPre, Measure.prod_prod, Measure.prod_prod]
  dsimp only [μI, μSite, μS, μFinSU]
  rw [Measure.pi_pi, Measure.pi_pi, Measure.pi_pi]
  simp_rw [sS, Measure.pi_pi]
  rw [← Fintype.prod_equiv (torusLinkSplit3Equiv Nτ L).symm
    (fun a => suNHaarMeasure N (s ((torusLinkSplit3Equiv Nτ L).symm a)))
    (fun e => suNHaarMeasure N (s e)) (fun _ => rfl)]
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]
  congr 1
  exact (Fintype.prod_prod_type
    (fun a : (TorusSite L × Fin 3) × Fin Nτ =>
      suNHaarMeasure N (s (.space (a.2.1 : ZMod Nτ) a.1.1 a.1.2)))).symm

/-- Top-level gauge-shift `MeasurableEquiv` on spatial links `(TorusSite L × Fin 3) → Fin Nτ → CompactSU N`. -/
def shiftSpaceMEquiv {Nτ L N : ℕ} (g : TorusSite L → Fin Nτ → CompactSU N) :
    ((TorusSite L × Fin 3) → Fin Nτ → CompactSU N) ≃ᵐ
      ((TorusSite L × Fin 3) → Fin Nτ → CompactSU N) where
  toFun V xi k := conjShiftMEquivSU (g xi.1 k) (g (stepTorus xi.1 xi.2) k) (V xi k)
  invFun V xi k := (conjShiftMEquivSU (g xi.1 k) (g (stepTorus xi.1 xi.2) k)).symm (V xi k)
  left_inv _ := funext fun _ => funext fun _ => (conjShiftMEquivSU _ _).left_inv _
  right_inv _ := funext fun _ => funext fun _ => (conjShiftMEquivSU _ _).right_inv _
  measurable_toFun := measurable_pi_lambda _ fun xi => measurable_pi_lambda _ fun k =>
    (conjShiftMEquivSU _ _).measurable.comp ((measurable_pi_apply k).comp (measurable_pi_apply xi))
  measurable_invFun := measurable_pi_lambda _ fun xi => measurable_pi_lambda _ fun k =>
    (conjShiftMEquivSU _ _).symm.measurable.comp ((measurable_pi_apply k).comp (measurable_pi_apply xi))

lemma mp_shiftSpaceMEquiv {Nτ L N : ℕ} [NeZero Nτ] [NeZero L]
    (g : TorusSite L → Fin Nτ → CompactSU N) :
    MeasurePreserving (shiftSpaceMEquiv g)
      (Measure.pi fun _ : TorusSite L × Fin 3 => μFinSU Nτ N)
      (Measure.pi fun _ : TorusSite L × Fin 3 => μFinSU Nτ N) := by
  refine ⟨(shiftSpaceMEquiv g).measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (shiftSpaceMEquiv g).measurable (MeasurableSet.univ_pi hs)]
  let φxi : TorusSite L × Fin 3 → (Fin Nτ → CompactSU N) ≃ᵐ (Fin Nτ → CompactSU N) := fun xi =>
    piCoordEquivSU fun k => conjShiftMEquivSU (g xi.1 k) (g (stepTorus xi.1 xi.2) k)
  have hPre : shiftSpaceMEquiv g ⁻¹' (Set.univ.pi s) = Set.univ.pi (fun xi => φxi xi ⁻¹' s xi) := by
    ext V; simp [shiftSpaceMEquiv, φxi, piCoordEquivSU, Set.mem_pi]
  rw [hPre, Measure.pi_pi]
  exact Finset.prod_congr rfl fun xi _ =>
    (mp_piCoordEquivSU _ fun k => mp_conjShiftMEquivSU _ _).measure_preimage (hs xi).nullMeasurableSet

end

end SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D
