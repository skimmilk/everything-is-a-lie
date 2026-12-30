/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.SUNGeometryAndCenter
import SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D.FiniteTempModel

/-!
# 4D Finite-Temperature Continuous `SU(N)` Wilson Models: Free and Cold (`ω_k`) Box BCs

Defines the continuous `CompactSU N` (`N ≥ 2`) 4D finite-temperature anisotropic Wilson lattice
gauge theory on `S¹_{N_τ} × B_L` (`N_τ ≥ 1`, `B_L = [-L, L]³`) with product Haar probability
measure under free spatial BC (`sunFreeZ`, `sunFreeExpect`) and symmetry-breaking cold spatial BC
in center sector `k : ZMod N` (`sunColdZ`, `sunColdExpect`), and proves:
1. Local 4D `SU(N)` gauge invariance of plaquette Boltzmann weights and Polyakov loops.
2. Exact `ℤ_N` center symmetry and **exact finite-box vanishing** (`sunFreeExpect_polyakovLoop_eq_zero`)
   for all `N ≥ 2, N_τ ≥ 1, β_t, β_s ∈ ℝ, L`.
3. Exact cold-BC center covariance (`sunColdExpect_polyakovLoop_sector`) and charge-conjugation
   reality (`sunFreeExpect_polyakovTwoPt_im_eq_zero`, `sunColdExpect_polyakovLoop_zero_im_eq_zero`).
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

/-! ### 1. Generic Product-Haar Coordinate-Equivalence Helpers -/

/-- Coordinatewise `MeasurableEquiv` on a finite product of `CompactSU N` spaces. -/
def piCoordEquivSU {N : ℕ} {α : Type*} (φ : α → CompactSU N ≃ᵐ CompactSU N) :
    (α → CompactSU N) ≃ᵐ (α → CompactSU N) where
  toFun U a := φ a (U a)
  invFun U a := (φ a).symm (U a)
  left_inv U := funext fun a => (φ a).left_inv (U a)
  right_inv U := funext fun a => (φ a).right_inv (U a)
  measurable_toFun := measurable_pi_lambda _ fun a => (φ a).measurable.comp (measurable_pi_apply a)
  measurable_invFun := measurable_pi_lambda _ fun a => (φ a).symm.measurable.comp (measurable_pi_apply a)

lemma mp_piCoordEquivSU {N : ℕ} {α : Type*} [Fintype α]
    (φ : α → CompactSU N ≃ᵐ CompactSU N)
    (hφ : ∀ a, MeasurePreserving (φ a) (suNHaarMeasure N) (suNHaarMeasure N)) :
    MeasurePreserving (piCoordEquivSU φ)
      (Measure.pi fun _ : α => suNHaarMeasure N) (Measure.pi fun _ : α => suNHaarMeasure N) := by
  refine ⟨(piCoordEquivSU φ).measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (piCoordEquivSU φ).measurable (MeasurableSet.univ_pi hs),
    show piCoordEquivSU φ ⁻¹' (Set.univ.pi s) = Set.univ.pi (fun a => φ a ⁻¹' s a) from by
      ext U; simp [piCoordEquivSU, Set.mem_pi], Measure.pi_pi]
  exact Finset.prod_congr rfl fun a _ => (hφ a).measure_preimage (hs a).nullMeasurableSet

/-- Left-multiplication `MeasurableEquiv` on `CompactSU N`. -/
def mulLeftMEquivSU {N : ℕ} (c : CompactSU N) : CompactSU N ≃ᵐ CompactSU N where
  toFun u := c * u
  invFun u := c⁻¹ * u
  left_inv u := by simp
  right_inv u := by simp
  measurable_toFun := (continuous_const_mul c).measurable
  measurable_invFun := (continuous_const_mul c⁻¹).measurable

/-- Entrywise charge-conjugation `MeasurableEquiv` on `CompactSU N`. -/
def conjMEquivSU (N : ℕ) : CompactSU N ≃ᵐ CompactSU N where
  toFun := suNConj N
  invFun := suNConj N
  left_inv := suNConj_invol N
  right_inv := suNConj_invol N
  measurable_toFun := (continuous_suNConj N).measurable
  measurable_invFun := (continuous_suNConj N).measurable

lemma integrable_pi_suN {N : ℕ} {α E : Type*} [Fintype α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (α → CompactSU N) → E} (hf : Continuous f) :
    Integrable f (Measure.pi fun _ : α => suNHaarMeasure N) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma center_cancel_plaq {N : ℕ} {c : CompactSU N} (hc : ∀ x, c * x = x * c)
    (a b d e : CompactSU N) : c * a * b * (c * d)⁻¹ * e⁻¹ = a * b * d⁻¹ * e⁻¹ := by
  have h1 : (c * a) * b = a * b * c := by rw [mul_assoc, hc (a * b)]
  rw [h1, mul_inv_rev, mul_assoc (a * b) c, ← mul_assoc c d⁻¹, hc d⁻¹, mul_assoc (a * b),
    mul_assoc d⁻¹ c c⁻¹, mul_inv_cancel, mul_one, ← mul_assoc]

/-! ### 2. Ambient `S¹_{N_τ} × ℤ³` Holonomies, Wilson Weight, and Polyakov Loops -/

/-- Coupling selector for `FTPlaq Nτ`. -/
def ftPlaqBeta {Nτ : ℕ} (βt βs : ℝ) : FTPlaq Nτ → ℝ
  | .temp _ _ _ => βt
  | .space _ _ _ => βs

/-- Ordered `CompactSU N` plaquette holonomy on `S¹_{N_τ} × ℤ³`. -/
def sunPlaqHol {Nτ N : ℕ} (U : FTLink Nτ → CompactSU N) : FTPlaq Nτ → CompactSU N
  | .temp t x i =>
      U (.time t x) * U (.space (t + 1) x i) * (U (.time t (step3 x i)))⁻¹ * (U (.space t x i))⁻¹
  | .space t x pl =>
      U (.space t x pl.dir1) * U (.space t (step3 x pl.dir1) pl.dir2) *
        (U (.space t (step3 x pl.dir2) pl.dir1))⁻¹ * (U (.space t x pl.dir2))⁻¹

/-- Ordered Polyakov-loop holonomy `∏_{k=0}^{N_τ - 1} U_{(k, x), 0}` on `S¹_{N_τ} × ℤ³`. -/
def sunPolyakovHol {Nτ N : ℕ} (U : FTLink Nτ → CompactSU N) (x : SpatialSite) : CompactSU N :=
  prodPath (fun k : Fin Nτ => U (.time (k.1 : ZMod Nτ) x))

/-- Normalized fundamental Polyakov loop `P(x) = (1/N) Tr(W_x)` on `S¹_{N_τ} × ℤ³`. -/
def sunPolyakovLoop {Nτ : ℕ} (N : ℕ) (U : FTLink Nτ → CompactSU N) (x : SpatialSite) : ℂ :=
  ((1 : ℂ) / (N : ℂ)) * (sunPolyakovHol U x).1.trace

lemma norm_sunPolyakovLoop_le_one {Nτ N : ℕ} (hN : 1 ≤ N)
    (U : FTLink Nτ → CompactSU N) (x : SpatialSite) : ‖sunPolyakovLoop N U x‖ ≤ 1 := by
  unfold sunPolyakovLoop; rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have htr : ‖(sunPolyakovHol U x).1.trace‖ ≤ (N : ℝ) := by
    rw [Matrix.trace]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => norm_suN_entry_le_one N _ i i).trans_eq (by simp))
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  exact (mul_le_mul_of_nonneg_left htr (by positivity)).trans_eq (one_div_mul_cancel hNpos.ne')

/-- Global `ℤ_N` center shift on `S¹_{N_τ} × ℤ³` multiplying `t = 0` temporal links by `ω^k I_N`. -/
def sunCenterShiftGlobal {Nτ N : ℕ} [NeZero Nτ] [NeZero N] (k : ZMod N)
    (U : FTLink Nτ → CompactSU N) : FTLink Nτ → CompactSU N
  | .time t x => (if t = 0 then suNCenterElem N k else 1) * U (.time t x)
  | .space t x i => U (.space t x i)

lemma sunPlaqHol_centerShiftGlobal {Nτ N : ℕ} [NeZero Nτ] [NeZero N] (k : ZMod N)
    (U : FTLink Nτ → CompactSU N) (p : FTPlaq Nτ) :
    sunPlaqHol (sunCenterShiftGlobal k U) p = sunPlaqHol U p := by
  cases p with
  | space t x pl => rfl
  | temp t x i =>
    simp only [sunPlaqHol, sunCenterShiftGlobal]; split_ifs
    · exact center_cancel_plaq (suNCenterElem_mem_center N k) _ _ _ _
    · simp

lemma sunPolyakovHol_centerShiftGlobal {Nτ N : ℕ} [NeZero Nτ] [NeZero N] (k : ZMod N)
    (U : FTLink Nτ → CompactSU N) (x : SpatialSite) :
    sunPolyakovHol (sunCenterShiftGlobal k U) x = suNCenterElem N k * sunPolyakovHol U x := by
  have hNτ : 0 < Nτ := Nat.pos_of_ne_zero (NeZero.ne Nτ)
  let i0 : Fin Nτ := ⟨0, hNτ⟩
  have hEq : (fun j : Fin Nτ => sunCenterShiftGlobal k U (.time (j.1 : ZMod Nτ) x)) =
      fun j : Fin Nτ => if j = i0 then suNCenterElem N k * U (.time (j.1 : ZMod Nτ) x)
        else U (.time (j.1 : ZMod Nτ) x) := funext fun j => by
    simp only [sunCenterShiftGlobal]
    by_cases hj : j = i0
    · subst hj; simp [i0]
    · have hne : (j.1 : ZMod Nτ) ≠ 0 := fun h0 => by
        have hv := congrArg ZMod.val h0; rw [ZMod.val_natCast_of_lt j.isLt, ZMod.val_zero] at hv
        exact hj (Fin.ext hv)
      simp [hj, hne]
  unfold sunPolyakovHol; rw [hEq]
  exact prodPath_center_flip (suNCenterElem_mem_center N k) i0 _

lemma sunPolyakovLoop_centerShiftGlobal {Nτ N : ℕ} [NeZero Nτ] [NeZero N] (k : ZMod N)
    (U : FTLink Nτ → CompactSU N) (x : SpatialSite) :
    sunPolyakovLoop N (sunCenterShiftGlobal k U) x = znChar N k * sunPolyakovLoop N U x := by
  unfold sunPolyakovLoop; rw [sunPolyakovHol_centerShiftGlobal, suNCenterElem_trace_mul]; ring

lemma prodPath_suNConj {N : ℕ} : ∀ {n : ℕ} (f : Fin n → CompactSU N),
    prodPath (fun i => suNConj N (f i)) = suNConj N (prodPath f)
  | 0, _ => (suNConj_one N).symm
  | _ + 1, f => by
      rw [prodPath_succ, prodPath_succ f, suNConj_mul, prodPath_suNConj]

lemma sunPlaqHol_suNConj {Nτ N : ℕ} (U : FTLink Nτ → CompactSU N) (p : FTPlaq Nτ) :
    sunPlaqHol (fun e => suNConj N (U e)) p = suNConj N (sunPlaqHol U p) := by
  cases p <;> simp [sunPlaqHol, suNConj_mul, suNConj_inv]

lemma sunPolyakovLoop_suNConj {Nτ N : ℕ} (U : FTLink Nτ → CompactSU N) (x : SpatialSite) :
    sunPolyakovLoop N (fun e => suNConj N (U e)) x = starRingEnd ℂ (sunPolyakovLoop N U x) := by
  unfold sunPolyakovLoop sunPolyakovHol
  rw [prodPath_suNConj, suNConj_trace]; simp

/-- Local 4D `SU(N)` gauge transformation on `S¹_{N_τ} × ℤ³`. -/
def sunGaugeAct {Nτ N : ℕ} (g : ZMod Nτ → SpatialSite → CompactSU N)
    (U : FTLink Nτ → CompactSU N) : FTLink Nτ → CompactSU N
  | .time t x => g t x * U (.time t x) * (g (t + 1) x)⁻¹
  | .space t x i => g t x * U (.space t x i) * (g t (step3 x i))⁻¹

lemma sunPlaqHol_gaugeAct {Nτ N : ℕ} (g : ZMod Nτ → SpatialSite → CompactSU N)
    (U : FTLink Nτ → CompactSU N) (p : FTPlaq Nτ) :
    sunPlaqHol (sunGaugeAct g U) p =
      match p with
      | .temp t x _ => g t x * sunPlaqHol U p * (g t x)⁻¹
      | .space t x _ => g t x * sunPlaqHol U p * (g t x)⁻¹ := by
  cases p with
  | temp t x i => simp only [sunPlaqHol, sunGaugeAct]; group
  | space t x pl => simp only [sunPlaqHol, sunGaugeAct]; rw [step3_comm x pl.dir1 pl.dir2]; group

lemma sunPolyakovLoop_gaugeAct {Nτ N : ℕ} (g : ZMod Nτ → SpatialSite → CompactSU N)
    (U : FTLink Nτ → CompactSU N) (x : SpatialSite) :
    sunPolyakovLoop N (sunGaugeAct g U) x = sunPolyakovLoop N U x := by
  have hHol : sunPolyakovHol (sunGaugeAct g U) x = g 0 x * sunPolyakovHol U x * (g 0 x)⁻¹ := by
    unfold sunPolyakovHol
    let gs : Fin (Nτ + 1) → CompactSU N := fun k => g (k.1 : ZMod Nτ) x
    have hStep : ∀ k : Fin Nτ, sunGaugeAct g U (.time (k.1 : ZMod Nτ) x) =
        gs k.castSucc * U (.time (k.1 : ZMod Nτ) x) * (gs k.succ)⁻¹ := fun k => by
      simp only [sunGaugeAct, gs, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    rw [prodPath_congr hStep, prodPath_gauge_telescope gs]; simp [gs]
  unfold sunPolyakovLoop; rw [hHol]
  change ((1 : ℂ) / (N : ℂ)) * ((g 0 x).1 * (sunPolyakovHol U x).1 * (g 0 x)⁻¹.1).trace = _
  rw [Matrix.trace_mul_cycle, show (g 0 x)⁻¹.1 * (g 0 x).1 = 1 from (g 0 x).2.1.1, Matrix.one_mul]

/-- Anisotropic 4D `SU(N)` Wilson Boltzmann weight on a finite plaquette set `P`. -/
def sunAnisoWeight {Nτ : ℕ} (N : ℕ) (P : Finset (FTPlaq Nτ)) (βt βs : ℝ)
    (U : FTLink Nτ → CompactSU N) : ℝ :=
  ∏ p ∈ P, linkWeight N (ftPlaqBeta βt βs p) (sunPlaqHol U p)

lemma sunAnisoWeight_pos {Nτ : ℕ} (N : ℕ) (P : Finset (FTPlaq Nτ)) (βt βs : ℝ)
    (U : FTLink Nτ → CompactSU N) : 0 < sunAnisoWeight N P βt βs U :=
  Finset.prod_pos fun _ _ => linkWeight_pos _ _ _

lemma sunAnisoWeight_gaugeAct {Nτ : ℕ} (N : ℕ) (P : Finset (FTPlaq Nτ)) (βt βs : ℝ)
    (g : ZMod Nτ → SpatialSite → CompactSU N) (U : FTLink Nτ → CompactSU N) :
    sunAnisoWeight N P βt βs (sunGaugeAct g U) = sunAnisoWeight N P βt βs U :=
  Finset.prod_congr rfl fun p _ => by rw [sunPlaqHol_gaugeAct]; cases p <;> simp [linkWeight_conj]

/-! ### 3. Free-BC and Cold-BC Models on `S¹_{N_τ} × B_L` -/

abbrev SUNFreeConfig (Nτ L N : ℕ) [NeZero Nτ] :=
  { e : FTLink Nτ // e ∈ freeBoxLinks Nτ L } → CompactSU N
abbrev SUNColdConfig (Nτ L N : ℕ) [NeZero Nτ] :=
  { e : FTLink Nτ // e ∈ coldFreeLinks Nτ L } → CompactSU N

def μSUNFree (Nτ L N : ℕ) [NeZero Nτ] : Measure (SUNFreeConfig Nτ L N) :=
  Measure.pi fun _ => suNHaarMeasure N
def μSUNCold (Nτ L N : ℕ) [NeZero Nτ] : Measure (SUNColdConfig Nτ L N) :=
  Measure.pi fun _ => suNHaarMeasure N

instance instIsProbμSUNFree (Nτ L N : ℕ) [NeZero Nτ] : IsProbabilityMeasure (μSUNFree Nτ L N) := by
  unfold μSUNFree; infer_instance
instance instIsProbμSUNCold (Nτ L N : ℕ) [NeZero Nτ] : IsProbabilityMeasure (μSUNCold Nτ L N) := by
  unfold μSUNCold; infer_instance

/-- Extend a free-BC configuration by `1` outside `freeBoxLinks Nτ L`. -/
def extendSUNFree {Nτ L N : ℕ} [NeZero Nτ] (U : SUNFreeConfig Nτ L N) : FTLink Nτ → CompactSU N :=
  fun e => if h : e ∈ freeBoxLinks Nτ L then U ⟨e, h⟩ else 1

/-- Extend a cold-BC configuration by sector-`k` boundary links outside `coldFreeLinks Nτ L`. -/
def extendSUNCold {Nτ L N : ℕ} [NeZero Nτ] [NeZero N] (k : ZMod N) (U : SUNColdConfig Nτ L N) :
    FTLink Nτ → CompactSU N :=
  fun e =>
    if h : e ∈ coldFreeLinks Nτ L then U ⟨e, h⟩
    else match e with
      | .time t _ => if t = 0 then suNCenterElem N k else 1
      | .space _ _ _ => 1

lemma continuous_extendSUNFree_apply {Nτ L N : ℕ} [NeZero Nτ] (e : FTLink Nτ) :
    Continuous (fun U : SUNFreeConfig Nτ L N => extendSUNFree U e) := by
  unfold extendSUNFree; by_cases h : e ∈ freeBoxLinks Nτ L
  · simp only [dif_pos h]; exact continuous_apply (⟨e, h⟩ : { l : FTLink Nτ // l ∈ freeBoxLinks Nτ L })
  · simp only [dif_neg h]; exact continuous_const

lemma continuous_extendSUNCold_apply {Nτ L N : ℕ} [NeZero Nτ] [NeZero N] (k : ZMod N) (e : FTLink Nτ) :
    Continuous (fun U : SUNColdConfig Nτ L N => extendSUNCold k U e) := by
  unfold extendSUNCold; by_cases h : e ∈ coldFreeLinks Nτ L
  · simp only [dif_pos h]; exact continuous_apply (⟨e, h⟩ : { l : FTLink Nτ // l ∈ coldFreeLinks Nτ L })
  · simp only [dif_neg h]; exact continuous_const

lemma continuous_sunPlaqHol_of {Nτ N : ℕ} {X : Type*} [TopologicalSpace X]
    (U : X → FTLink Nτ → CompactSU N) (hU : ∀ e, Continuous (fun x => U x e)) (p : FTPlaq Nτ) :
    Continuous (fun x => sunPlaqHol (U x) p) := by
  cases p <;> exact (((hU _).mul (hU _)).mul (hU _).inv).mul (hU _).inv

lemma continuous_sunAnisoWeight_of {Nτ N : ℕ} {X : Type*} [TopologicalSpace X]
    (P : Finset (FTPlaq Nτ)) (βt βs : ℝ)
    (U : X → FTLink Nτ → CompactSU N) (hU : ∀ e, Continuous (fun x => U x e)) :
    Continuous (fun x => sunAnisoWeight N P βt βs (U x)) :=
  continuous_finsetProd P fun p _ => (continuous_linkWeight N _).comp (continuous_sunPlaqHol_of U hU p)

lemma continuous_sunPolyakovLoop_of {Nτ N : ℕ} {X : Type*} [TopologicalSpace X]
    (U : X → FTLink Nτ → CompactSU N) (hU : ∀ e, Continuous (fun x => U x e)) (x : SpatialSite) :
    Continuous (fun z => sunPolyakovLoop N (U z) x) :=
  continuous_const.mul ((continuous_suN_trace N).comp (continuous_prodPath fun _ => hU _))

/-- Free-BC partition function and complex expectation on `S¹_{N_τ} × B_L`. -/
def sunFreeZ (Nτ L N : ℕ) [NeZero Nτ] (βt βs : ℝ) : ℝ :=
  ∫ U, sunAnisoWeight N (boxPlaqs Nτ L) βt βs (extendSUNFree U) ∂(μSUNFree Nτ L N)

def sunFreeExpect (Nτ L N : ℕ) [NeZero Nτ] (βt βs : ℝ) (F : (FTLink Nτ → CompactSU N) → ℂ) : ℂ :=
  (∫ U, (sunAnisoWeight N (boxPlaqs Nτ L) βt βs (extendSUNFree U) : ℂ) * F (extendSUNFree U)
    ∂(μSUNFree Nτ L N)) / (sunFreeZ Nτ L N βt βs : ℂ)

/-- Cold-BC partition function and complex expectation in sector `k : ZMod N` on `S¹_{N_τ} × B_L`. -/
def sunColdZ (Nτ L N : ℕ) [NeZero Nτ] [NeZero N] (βt βs : ℝ) (k : ZMod N) : ℝ :=
  ∫ U, sunAnisoWeight N (boxPlaqs Nτ L) βt βs (extendSUNCold k U) ∂(μSUNCold Nτ L N)

def sunColdExpect (Nτ L N : ℕ) [NeZero Nτ] [NeZero N] (βt βs : ℝ) (k : ZMod N)
    (F : (FTLink Nτ → CompactSU N) → ℂ) : ℂ :=
  (∫ U, (sunAnisoWeight N (boxPlaqs Nτ L) βt βs (extendSUNCold k U) : ℂ) * F (extendSUNCold k U)
    ∂(μSUNCold Nτ L N)) / (sunColdZ Nτ L N βt βs k : ℂ)

private lemma sunAnisoWeight_lower {Nτ : ℕ} (N : ℕ) (P : Finset (FTPlaq Nτ)) (βt βs : ℝ)
    (U : FTLink Nτ → CompactSU N) :
    Real.exp (-max |βt| |βs|) ^ P.card ≤ sunAnisoWeight N P βt βs U := by
  rw [sunAnisoWeight, ← Finset.prod_const]
  refine Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun p _ => ?_
  refine le_trans (Real.exp_le_exp.mpr ?_) (linkWeight_abs_bounds N (ftPlaqBeta βt βs p) (sunPlaqHol U p)).1
  cases p with
  | temp _ _ _ => simp [ftPlaqBeta]
  | space _ _ _ => simp [ftPlaqBeta]

theorem sunFreeZ_pos (Nτ L N : ℕ) [NeZero Nτ] (βt βs : ℝ) : 0 < sunFreeZ Nτ L N βt βs := by
  have hconst : Real.exp (-max |βt| |βs|) ^ (boxPlaqs Nτ L).card =
      ∫ _U : SUNFreeConfig Nτ L N, Real.exp (-max |βt| |βs|) ^ (boxPlaqs Nτ L).card ∂(μSUNFree Nτ L N) := by
    rw [integral_const, probReal_univ, one_smul]
  have hle : Real.exp (-max |βt| |βs|) ^ (boxPlaqs Nτ L).card ≤ sunFreeZ Nτ L N βt βs :=
    hconst ▸ integral_mono (integrable_const _)
      (integrable_pi_suN (continuous_sunAnisoWeight_of _ _ _ _ continuous_extendSUNFree_apply))
      fun U => sunAnisoWeight_lower N _ βt βs _
  exact lt_of_lt_of_le (pow_pos (Real.exp_pos _) _) hle

theorem sunColdZ_pos (Nτ L N : ℕ) [NeZero Nτ] [NeZero N] (βt βs : ℝ) (k : ZMod N) :
    0 < sunColdZ Nτ L N βt βs k := by
  have hconst : Real.exp (-max |βt| |βs|) ^ (boxPlaqs Nτ L).card =
      ∫ _U : SUNColdConfig Nτ L N, Real.exp (-max |βt| |βs|) ^ (boxPlaqs Nτ L).card ∂(μSUNCold Nτ L N) := by
    rw [integral_const, probReal_univ, one_smul]
  have hle : Real.exp (-max |βt| |βs|) ^ (boxPlaqs Nτ L).card ≤ sunColdZ Nτ L N βt βs k :=
    hconst ▸ integral_mono (integrable_const _)
      (integrable_pi_suN (continuous_sunAnisoWeight_of _ _ _ _ (continuous_extendSUNCold_apply k)))
      fun U => sunAnisoWeight_lower N _ βt βs _
  exact lt_of_lt_of_le (pow_pos (Real.exp_pos _) _) hle

/-- Free-BC center shift `MeasurableEquiv` on `SUNFreeConfig`. -/
def sunFreeCenterShiftME {Nτ L N : ℕ} [NeZero Nτ] [NeZero N] (k : ZMod N) :
    SUNFreeConfig Nτ L N ≃ᵐ SUNFreeConfig Nτ L N :=
  piCoordEquivSU fun e => match e.1 with
    | FTLink.time t _ => mulLeftMEquivSU (if t = 0 then suNCenterElem N k else 1)
    | FTLink.space _ _ _ => MeasurableEquiv.refl _

private lemma mp_sunFreeCenterShiftME {Nτ L N : ℕ} [NeZero Nτ] [NeZero N] (k : ZMod N) :
    MeasurePreserving (sunFreeCenterShiftME (Nτ := Nτ) (L := L) k) (μSUNFree Nτ L N) (μSUNFree Nτ L N) :=
  mp_piCoordEquivSU _ fun e => by
    cases e.1 with
    | time t x => exact measurePreserving_mul_left (suNHaarMeasure N) _
    | space t x i => exact MeasurePreserving.id _

private lemma extendSUNFree_centerShift {Nτ L N : ℕ} [NeZero Nτ] [NeZero N] (k : ZMod N)
    (U : SUNFreeConfig Nτ L N) {e : FTLink Nτ} (he : e ∈ freeBoxLinks Nτ L) :
    extendSUNFree (sunFreeCenterShiftME k U) e = sunCenterShiftGlobal k (extendSUNFree U) e := by
  cases e <;> simp [extendSUNFree, sunFreeCenterShiftME, piCoordEquivSU, mulLeftMEquivSU,
    sunCenterShiftGlobal, he]

private lemma sunPlaqHol_extendSUNFree_centerShift {Nτ L N : ℕ} [NeZero Nτ] [NeZero N] (k : ZMod N)
    (U : SUNFreeConfig Nτ L N) {p : FTPlaq Nτ} (hp : p ∈ boxPlaqs Nτ L) :
    sunPlaqHol (extendSUNFree (sunFreeCenterShiftME k U)) p = sunPlaqHol (extendSUNFree U) p := by
  cases p with
  | temp t x i =>
    rcases mem_boxPlaqs_temp.mp hp with ⟨hx, hxi⟩
    simp only [sunPlaqHol]
    rw [extendSUNFree_centerShift k U (mem_freeBoxLinks_time.mpr hx),
      extendSUNFree_centerShift k U (mem_freeBoxLinks_space.mpr ⟨hx, hxi⟩),
      extendSUNFree_centerShift k U (mem_freeBoxLinks_time.mpr hxi),
      extendSUNFree_centerShift k U (mem_freeBoxLinks_space.mpr ⟨hx, hxi⟩)]
    exact sunPlaqHol_centerShiftGlobal k (extendSUNFree U) (.temp t x i)
  | space t x pl =>
    rcases mem_boxPlaqs_space.mp hp with ⟨h1, h2, h3, h4⟩
    simp only [sunPlaqHol]
    rw [extendSUNFree_centerShift k U (mem_freeBoxLinks_space.mpr ⟨h1, h2⟩),
      extendSUNFree_centerShift k U (mem_freeBoxLinks_space.mpr ⟨h2, h4⟩),
      extendSUNFree_centerShift k U (mem_freeBoxLinks_space.mpr ⟨h3, step3_comm x pl.dir1 pl.dir2 ▸ h4⟩),
      extendSUNFree_centerShift k U (mem_freeBoxLinks_space.mpr ⟨h1, h3⟩)]
    exact sunPlaqHol_centerShiftGlobal k (extendSUNFree U) (.space t x pl)

/-- **Exact Finite-Box Vanishing (`freeExpect`):** for every `N_τ ≥ 1`, `N ≥ 2`, box radius `L`,
site `x ∈ B_L`, and all couplings `β_t, β_s ∈ ℝ`, `⟨P(x)⟩_{free, L} = 0`. -/
theorem sunFreeExpect_polyakovLoop_eq_zero {Nτ L N : ℕ} [NeZero Nτ] [NeZero N] (hN : 2 ≤ N)
    (βt βs : ℝ) {x : SpatialSite} (hx : x ∈ spatialBox L) :
    sunFreeExpect Nτ L N βt βs (fun U => sunPolyakovLoop N U x) = 0 := by
  let f : SUNFreeConfig Nτ L N → ℂ := fun U =>
    (sunAnisoWeight N (boxPlaqs Nτ L) βt βs (extendSUNFree U) : ℂ) * sunPolyakovLoop N (extendSUNFree U) x
  have hCov : znChar N 1 * (∫ U, f U ∂(μSUNFree Nτ L N)) = ∫ U, f U ∂(μSUNFree Nτ L N) := by
    rw [← integral_const_mul]
    calc ∫ U, znChar N 1 * f U ∂(μSUNFree Nτ L N)
        = ∫ U, f (sunFreeCenterShiftME 1 U) ∂(μSUNFree Nτ L N) :=
          integral_congr_ae (Filter.Eventually.of_forall fun U => by
            have hW : sunAnisoWeight N (boxPlaqs Nτ L) βt βs (extendSUNFree (sunFreeCenterShiftME 1 U)) =
                sunAnisoWeight N (boxPlaqs Nτ L) βt βs (extendSUNFree U) :=
              Finset.prod_congr rfl fun p hp => by rw [sunPlaqHol_extendSUNFree_centerShift 1 U hp]
            have hHol : sunPolyakovHol (extendSUNFree (sunFreeCenterShiftME 1 U)) x =
                sunPolyakovHol (sunCenterShiftGlobal 1 (extendSUNFree U)) x :=
              prodPath_congr fun k => extendSUNFree_centerShift 1 U (mem_freeBoxLinks_time.mpr hx)
            have hP : sunPolyakovLoop N (extendSUNFree (sunFreeCenterShiftME 1 U)) x =
                znChar N 1 * sunPolyakovLoop N (extendSUNFree U) x := by
              rw [sunPolyakovLoop, hHol, ← sunPolyakovLoop, sunPolyakovLoop_centerShiftGlobal]
            dsimp only [f]; rw [hW, hP]; ring)
      _ = ∫ U, f U ∂(μSUNFree Nτ L N) := (mp_sunFreeCenterShiftME 1).integral_comp' (g := f)
  have hNum : ∫ U, f U ∂(μSUNFree Nτ L N) = 0 :=
    mul_left_cancel₀ (sub_ne_zero.mpr (znChar_one_ne_one hN)) (by linear_combination hCov)
  simp [sunFreeExpect, f, hNum]

/-- Cold-BC center shift `MeasurableEquiv` on `SUNColdConfig`. -/
def sunColdCenterShiftME {Nτ L N : ℕ} [NeZero Nτ] [NeZero N] (k : ZMod N) :
    SUNColdConfig Nτ L N ≃ᵐ SUNColdConfig Nτ L N :=
  piCoordEquivSU fun e => match e.1 with
    | FTLink.time t _ => mulLeftMEquivSU (if t = 0 then suNCenterElem N k else 1)
    | FTLink.space _ _ _ => MeasurableEquiv.refl _

private lemma mp_sunColdCenterShiftME {Nτ L N : ℕ} [NeZero Nτ] [NeZero N] (k : ZMod N) :
    MeasurePreserving (sunColdCenterShiftME (Nτ := Nτ) (L := L) k) (μSUNCold Nτ L N) (μSUNCold Nτ L N) :=
  mp_piCoordEquivSU _ fun e => by
    cases e.1 with
    | time t x => exact measurePreserving_mul_left (suNHaarMeasure N) _
    | space t x i => exact MeasurePreserving.id _

private lemma extendSUNCold_centerShift {Nτ L N : ℕ} [NeZero Nτ] [NeZero N] (k : ZMod N)
    (U : SUNColdConfig Nτ L N) :
    extendSUNCold k (sunColdCenterShiftME k U) = sunCenterShiftGlobal k (extendSUNCold 0 U) := by
  funext e; cases e with
  | time t x =>
    by_cases h : FTLink.time t x ∈ coldFreeLinks Nτ L
    · simp [extendSUNCold, sunColdCenterShiftME, piCoordEquivSU, mulLeftMEquivSU, sunCenterShiftGlobal, h]
    · by_cases ht : t = 0
      · subst ht; simp [extendSUNCold, sunCenterShiftGlobal, h, suNCenterElem_zero]
      · simp [extendSUNCold, sunCenterShiftGlobal, h, ht]
  | space t x i =>
    by_cases h : FTLink.space t x i ∈ coldFreeLinks Nτ L <;>
      simp [extendSUNCold, sunColdCenterShiftME, piCoordEquivSU, sunCenterShiftGlobal, h]

lemma sunColdZ_eq_zero (Nτ L N : ℕ) [NeZero Nτ] [NeZero N] (βt βs : ℝ) (k : ZMod N) :
    sunColdZ Nτ L N βt βs k = sunColdZ Nτ L N βt βs 0 := by
  unfold sunColdZ
  rw [← (mp_sunColdCenterShiftME k).integral_comp'
    (g := fun U => sunAnisoWeight N (boxPlaqs Nτ L) βt βs (extendSUNCold k U))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => Finset.prod_congr rfl fun p _ => ?_)
  rw [extendSUNCold_centerShift, sunPlaqHol_centerShiftGlobal]

/-- **Exact Center Covariance of Cold-BC Polyakov Expectation:**
`⟨P(x)⟩_{B_L, ω_k} = ω^k ⟨P(x)⟩_{B_L, ω_0}`. -/
theorem sunColdExpect_polyakovLoop_sector {Nτ L N : ℕ} [NeZero Nτ] [NeZero N]
    (βt βs : ℝ) (k : ZMod N) (x : SpatialSite) :
    sunColdExpect Nτ L N βt βs k (fun U => sunPolyakovLoop N U x) =
      znChar N k * sunColdExpect Nτ L N βt βs 0 (fun U => sunPolyakovLoop N U x) := by
  unfold sunColdExpect
  rw [sunColdZ_eq_zero, ← mul_div_assoc, ← integral_const_mul]
  congr 1
  rw [← (mp_sunColdCenterShiftME k).integral_comp'
    (g := fun U => (sunAnisoWeight N (boxPlaqs Nτ L) βt βs (extendSUNCold k U) : ℂ) *
      sunPolyakovLoop N (extendSUNCold k U) x)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  rw [extendSUNCold_centerShift, sunPolyakovLoop_centerShiftGlobal]
  have hW : sunAnisoWeight N (boxPlaqs Nτ L) βt βs (sunCenterShiftGlobal k (extendSUNCold 0 U)) =
      sunAnisoWeight N (boxPlaqs Nτ L) βt βs (extendSUNCold 0 U) :=
    Finset.prod_congr rfl fun p _ => by rw [sunPlaqHol_centerShiftGlobal]
  rw [hW]; ring

/-- Charge conjugation proves `Im ⟨P(x) P(y)†⟩_{free, L} = 0`. -/
theorem sunFreeExpect_polyakovTwoPt_im_eq_zero {Nτ L N : ℕ} [NeZero Nτ]
    (βt βs : ℝ) (x y : SpatialSite) :
    (sunFreeExpect Nτ L N βt βs (fun U =>
      sunPolyakovLoop N U x * starRingEnd ℂ (sunPolyakovLoop N U y))).im = 0 := by
  unfold sunFreeExpect; rw [Complex.div_ofReal_im]
  let f : SUNFreeConfig Nτ L N → ℂ := fun U =>
    (sunAnisoWeight N (boxPlaqs Nτ L) βt βs (extendSUNFree U) : ℂ) *
      (sunPolyakovLoop N (extendSUNFree U) x * starRingEnd ℂ (sunPolyakovLoop N (extendSUNFree U) y))
  have hConj : starRingEnd ℂ (∫ U, f U ∂(μSUNFree Nτ L N)) = ∫ U, f U ∂(μSUNFree Nτ L N) := by
    rw [← integral_conj]
    have hmp : MeasurePreserving (piCoordEquivSU fun _ : { e : FTLink Nτ // e ∈ freeBoxLinks Nτ L } => conjMEquivSU N)
        (μSUNFree Nτ L N) (μSUNFree Nτ L N) :=
      mp_piCoordEquivSU _ fun _ => measurePreserving_suNConj N
    rw [← hmp.integral_comp' (g := fun U => starRingEnd ℂ (f U))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    have hExt : extendSUNFree (piCoordEquivSU (fun _ => conjMEquivSU N) U) =
        fun e => suNConj N (extendSUNFree U e) := funext fun e => by
      by_cases h : e ∈ freeBoxLinks Nτ L
      · simp [extendSUNFree, piCoordEquivSU, conjMEquivSU, h]
      · simp [extendSUNFree, h, suNConj_one]
    have hW : sunAnisoWeight N (boxPlaqs Nτ L) βt βs (fun e => suNConj N (extendSUNFree U e)) =
        sunAnisoWeight N (boxPlaqs Nτ L) βt βs (extendSUNFree U) :=
      Finset.prod_congr rfl fun p _ => by rw [sunPlaqHol_suNConj, linkWeight, linkWeight, suNReTr_suNConj]
    simp only [f, map_mul, Complex.conj_ofReal, hExt, hW, sunPolyakovLoop_suNConj, Complex.conj_conj]
  have hIm := congrArg Complex.im hConj; simp at hIm
  have h0 : (∫ U, f U ∂(μSUNFree Nτ L N)).im = 0 := by linarith
  simp [f] at h0; simp [h0]

end

end SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D
