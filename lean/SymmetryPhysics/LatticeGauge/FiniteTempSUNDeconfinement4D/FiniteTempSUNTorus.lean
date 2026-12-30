/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.FiniteTempSUNModel

/-!
# Periodic 3-Torus 4D Finite-Temperature Continuous `SU(N)` Wilson Model (`S¹_{N_τ} × (ZMod L)³`)

Defines the periodic-BC continuous `CompactSU N` (`N ≥ 2`) anisotropic Wilson lattice gauge theory
on `S¹_{N_τ} × (ZMod L)³` (`N_τ ≥ 1, L ≥ 1`) with product Haar probability measure (`μSUNTorus`,
`sunPerZ`, `sunPerExpect`, `sunPerExpectR`), and proves:
1. **Exact Temporal-Ladder Hilbert–Schmidt Continuity (`hsDist_polyakovHol_stepTorus_le`):**
   `hsDist N (W_x) (V_{(0,x),i} W_{x+e_i} V_{(0,x),i}⁻¹) ≤ ∑ t : ZMod Nτ, hsDist N (U_{p(t,x,i)}) 1`.
2. **Exact Finite-Torus Vanishing (`sunPerExpect_polyakovLoop_eq_zero`):**
   `⟨P(x)⟩_{per, L} = 0` for all `N ≥ 2, N_τ ≥ 1, L ≥ 1, β_t, β_s ∈ ℝ`, and exact reality of
   `⟨P(x) P(y)†⟩_{per, L}` via charge conjugation.
3. **Explicit Flat Non-Central Configuration (`flatNoncentralConfig`):** achieves `U_p = 1` on
   every plaquette (exact global maximum of the Wilson action for all `β_t, β_s ≥ 0`) while having
   `W_x ∈ badRegion N (sectorRadius1 N)` and `P(x) = 0` at every site.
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

/-! ### 1. Periodic Torus Configurations, Holonomies, and Continuity Bound -/

/-- Coupling selector for `TorusPlaq Nτ L`. -/
def torusPlaqBeta {Nτ L : ℕ} (βt βs : ℝ) : TorusPlaq Nτ L → ℝ
  | .temp _ _ _ => βt
  | .space _ _ _ => βs

abbrev SUNTorusConfig (Nτ L N : ℕ) := TorusLink Nτ L → CompactSU N

def μSUNTorus (Nτ L N : ℕ) [NeZero Nτ] [NeZero L] : Measure (SUNTorusConfig Nτ L N) :=
  Measure.pi fun _ => suNHaarMeasure N

instance instIsProbμSUNTorus (Nτ L N : ℕ) [NeZero Nτ] [NeZero L] :
    IsProbabilityMeasure (μSUNTorus Nτ L N) := by unfold μSUNTorus; infer_instance

/-- Ordered `CompactSU N` plaquette holonomy on `S¹_{N_τ} × (ZMod L)³`. -/
def sunTorusPlaqHol {Nτ L N : ℕ} (U : SUNTorusConfig Nτ L N) : TorusPlaq Nτ L → CompactSU N
  | .temp t x i =>
      U (.time t x) * U (.space (t + 1) x i) * (U (.time t (stepTorus x i)))⁻¹ * (U (.space t x i))⁻¹
  | .space t x pl =>
      U (.space t x pl.dir1) * U (.space t (stepTorus x pl.dir1) pl.dir2) *
        (U (.space t (stepTorus x pl.dir2) pl.dir1))⁻¹ * (U (.space t x pl.dir2))⁻¹

/-- Ordered Polyakov holonomy `W_x = ∏_{k=0}^{N_τ - 1} U_{(k, x), 0}` on `S¹_{N_τ} × (ZMod L)³`. -/
def sunTorusPolyakovHol {Nτ L N : ℕ} (U : SUNTorusConfig Nτ L N) (x : TorusSite L) : CompactSU N :=
  prodPath (fun k : Fin Nτ => U (.time (k.1 : ZMod Nτ) x))

/-- Normalized fundamental Polyakov loop `P(x) = (1/N) Tr(W_x)` on `S¹_{N_τ} × (ZMod L)³`. -/
def sunTorusPolyakovLoop {Nτ L : ℕ} (N : ℕ) (U : SUNTorusConfig Nτ L N) (x : TorusSite L) : ℂ :=
  ((1 : ℂ) / (N : ℂ)) * (sunTorusPolyakovHol U x).1.trace

lemma norm_sunTorusPolyakovLoop_le_one {Nτ L N : ℕ} (hN : 1 ≤ N)
    (U : SUNTorusConfig Nτ L N) (x : TorusSite L) : ‖sunTorusPolyakovLoop N U x‖ ≤ 1 := by
  unfold sunTorusPolyakovLoop; rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have htr : ‖(sunTorusPolyakovHol U x).1.trace‖ ≤ (N : ℝ) := by
    rw [Matrix.trace]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => norm_suN_entry_le_one N _ i i).trans_eq (by simp))
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  exact (mul_le_mul_of_nonneg_left htr (by positivity)).trans_eq (one_div_mul_cancel hNpos.ne')

lemma continuous_sunTorusPlaqHol {Nτ L N : ℕ} (p : TorusPlaq Nτ L) :
    Continuous (fun U : SUNTorusConfig Nτ L N => sunTorusPlaqHol U p) := by
  cases p with
  | temp t x i =>
    exact (((continuous_apply (TorusLink.time t x)).mul
      (continuous_apply (TorusLink.space (t + 1) x i))).mul
      (continuous_apply (TorusLink.time t (stepTorus x i))).inv).mul
      (continuous_apply (TorusLink.space t x i)).inv
  | space t x pl =>
    exact (((continuous_apply (TorusLink.space t x pl.dir1)).mul
      (continuous_apply (TorusLink.space t (stepTorus x pl.dir1) pl.dir2))).mul
      (continuous_apply (TorusLink.space t (stepTorus x pl.dir2) pl.dir1)).inv).mul
      (continuous_apply (TorusLink.space t x pl.dir2)).inv

lemma continuous_sunTorusPolyakovHol {Nτ L N : ℕ} (x : TorusSite L) :
    Continuous (fun U : SUNTorusConfig Nτ L N => sunTorusPolyakovHol U x) :=
  continuous_prodPath fun _ => continuous_apply _

lemma continuous_sunTorusPolyakovLoop {Nτ L : ℕ} (N : ℕ) (x : TorusSite L) :
    Continuous (fun U : SUNTorusConfig Nτ L N => sunTorusPolyakovLoop N U x) :=
  continuous_const.mul ((continuous_suN_trace N).comp (continuous_sunTorusPolyakovHol x))

private lemma prodPath_snoc {N : ℕ} : ∀ (m : ℕ) (f : ℕ → CompactSU N),
    prodPath (fun k : Fin (m + 1) => f k.1) = prodPath (fun k : Fin m => f k.1) * f m
  | 0, f => by simp [prodPath_one, prodPath_zero]
  | m + 1, f => by
      rw [prodPath_succ, prodPath_succ (fun k : Fin (m + 1) => f k.1), mul_assoc]
      exact congrArg (f 0 * ·) (prodPath_snoc m (fun k => f (k + 1)))

private lemma group_ladder_step {G : Type*} [Group G] (Wx Wy u v_m v_m1 v_0 w : G) :
    Wx * u * v_m1 * (Wy * w)⁻¹ * v_0⁻¹ =
      (Wx * (u * v_m1 * w⁻¹ * v_m⁻¹) * Wx⁻¹) * (Wx * v_m * Wy⁻¹ * v_0⁻¹) := by
  group

private lemma group_comm_cancel {G : Type*} [Group G] (A B C : G) :
    A * C * B⁻¹ * C⁻¹ * (C * B * C⁻¹) = A := by
  group

/-- **Exact Temporal-Ladder Continuity Bound on `S¹_{N_τ} × (ZMod L)³`:**
for every configuration `U`, site `x`, and spatial direction `i`,
`hsDist N (W_x) (V_{(0,x), i} W_{x+e_i} V_{(0,x), i}⁻¹) ≤ ∑ t : ZMod Nτ, hsDist N (U_{p(t,x,i)}) 1`. -/
theorem hsDist_polyakovHol_stepTorus_le {Nτ L N : ℕ} [NeZero Nτ]
    (U : SUNTorusConfig Nτ L N) (x : TorusSite L) (i : Fin 3) :
    hsDist N (sunTorusPolyakovHol U x)
      (U (.space 0 x i) * sunTorusPolyakovHol U (stepTorus x i) * (U (.space 0 x i))⁻¹) ≤
      ∑ t : ZMod Nτ, hsDist N (sunTorusPlaqHol U (.temp t x i)) 1 := by
  have hind : ∀ (m : ℕ),
      let Wx := prodPath (fun k : Fin m => U (.time (k.1 : ZMod Nτ) x))
      let Wy := prodPath (fun k : Fin m => U (.time (k.1 : ZMod Nτ) (stepTorus x i)))
      hsDist N (Wx * U (.space (m : ZMod Nτ) x i) * Wy⁻¹ * (U (.space 0 x i))⁻¹) 1 ≤
        ∑ k : Fin m, hsDist N (sunTorusPlaqHol U (.temp (k.1 : ZMod Nτ) x i)) 1 := by
    intro m; induction m with
    | zero => simp [prodPath_zero, hsDist_self]
    | succ m ih =>
      dsimp only at ih ⊢
      set Wx := prodPath (fun k : Fin m => U (.time (k.1 : ZMod Nτ) x))
      set Wy := prodPath (fun k : Fin m => U (.time (k.1 : ZMod Nτ) (stepTorus x i)))
      rw [prodPath_snoc m (fun k => U (.time (k : ZMod Nτ) x)),
        prodPath_snoc m (fun k => U (.time (k : ZMod Nτ) (stepTorus x i)))]
      change hsDist N (Wx * U (.time (m : ZMod Nτ) x) * U (.space ((m + 1 : ℕ) : ZMod Nτ) x i) *
          (Wy * U (.time (m : ZMod Nτ) (stepTorus x i)))⁻¹ * (U (.space 0 x i))⁻¹) 1 ≤ _
      have hdecomp : Wx * U (.time (m : ZMod Nτ) x) * U (.space ((m + 1 : ℕ) : ZMod Nτ) x i) *
          (Wy * U (.time (m : ZMod Nτ) (stepTorus x i)))⁻¹ * (U (.space 0 x i))⁻¹ =
          (Wx * sunTorusPlaqHol U (.temp (m : ZMod Nτ) x i) * Wx⁻¹) *
            (Wx * U (.space (m : ZMod Nτ) x i) * Wy⁻¹ * (U (.space 0 x i))⁻¹) := by
        simp only [sunTorusPlaqHol, Nat.cast_add, Nat.cast_one]
        exact group_ladder_step Wx Wy _ _ _ _ _
      rw [hdecomp, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      have htri := hsDist_mul_one_le N (Wx * sunTorusPlaqHol U (.temp (m : ZMod Nτ) x i) * Wx⁻¹)
        (Wx * U (.space (m : ZMod Nτ) x i) * Wy⁻¹ * (U (.space 0 x i))⁻¹)
      have hconj : hsDist N (Wx * sunTorusPlaqHol U (.temp (m : ZMod Nτ) x i) * Wx⁻¹) 1 =
          hsDist N (sunTorusPlaqHol U (.temp (m : ZMod Nτ) x i)) 1 := by
        unfold hsDist; rw [hsDistSq_one, hsDistSq_one, suNReTr_conj]
      linarith
  have hNτ := hind Nτ
  simp only [ZMod.natCast_self] at hNτ
  have hLHS : hsDist N (sunTorusPolyakovHol U x * U (.space 0 x i) * (sunTorusPolyakovHol U (stepTorus x i))⁻¹ *
      (U (.space 0 x i))⁻¹) 1 =
      hsDist N (sunTorusPolyakovHol U x)
        (U (.space 0 x i) * sunTorusPolyakovHol U (stepTorus x i) * (U (.space 0 x i))⁻¹) := by
    have hmul := hsDist_mul_right N (U (.space 0 x i) * sunTorusPolyakovHol U (stepTorus x i) * (U (.space 0 x i))⁻¹)
      (sunTorusPolyakovHol U x * U (.space 0 x i) * (sunTorusPolyakovHol U (stepTorus x i))⁻¹ * (U (.space 0 x i))⁻¹) 1
    rw [one_mul, group_comm_cancel] at hmul
    exact hmul.symm
  rw [← hLHS]; refine hNτ.trans_eq ?_
  exact Finset.sum_bij (fun (k : Fin Nτ) _ => (k.1 : ZMod Nτ)) (fun _ _ => Finset.mem_univ _)
    (fun a _ b _ h => Fin.ext (by
      have hv := congrArg ZMod.val h
      rwa [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] at hv))
    (fun t _ => ⟨⟨t.val, ZMod.val_lt t⟩, Finset.mem_univ _, ZMod.natCast_zmod_val t⟩) (fun _ _ => rfl)

/-! ### 2. Periodic Boltzmann Weight, Partition Function, Center Symmetry, and Charge Conjugation -/

/-- Anisotropic 4D `SU(N)` Wilson Boltzmann weight on `S¹_{N_τ} × (ZMod L)³`. -/
def sunTorusAnisoWeight {Nτ L : ℕ} [NeZero Nτ] [NeZero L] (N : ℕ) (βt βs : ℝ)
    (U : SUNTorusConfig Nτ L N) : ℝ :=
  ∏ p : TorusPlaq Nτ L, linkWeight N (torusPlaqBeta βt βs p) (sunTorusPlaqHol U p)

lemma sunTorusAnisoWeight_pos {Nτ L : ℕ} [NeZero Nτ] [NeZero L] (N : ℕ) (βt βs : ℝ)
    (U : SUNTorusConfig Nτ L N) : 0 < sunTorusAnisoWeight N βt βs U :=
  Finset.prod_pos fun _ _ => linkWeight_pos _ _ _

lemma continuous_sunTorusAnisoWeight {Nτ L : ℕ} [NeZero Nτ] [NeZero L] (N : ℕ) (βt βs : ℝ) :
    Continuous (sunTorusAnisoWeight (Nτ := Nτ) (L := L) N βt βs) :=
  continuous_finsetProd _ fun p _ => (continuous_linkWeight N _).comp (continuous_sunTorusPlaqHol p)

def sunPerZ (Nτ L N : ℕ) [NeZero Nτ] [NeZero L] (βt βs : ℝ) : ℝ :=
  ∫ U, sunTorusAnisoWeight N βt βs U ∂(μSUNTorus Nτ L N)

def sunPerExpect (Nτ L N : ℕ) [NeZero Nτ] [NeZero L] (βt βs : ℝ)
    (F : SUNTorusConfig Nτ L N → ℂ) : ℂ :=
  (∫ U, (sunTorusAnisoWeight N βt βs U : ℂ) * F U ∂(μSUNTorus Nτ L N)) / (sunPerZ Nτ L N βt βs : ℂ)

def sunPerExpectR (Nτ L N : ℕ) [NeZero Nτ] [NeZero L] (βt βs : ℝ)
    (F : SUNTorusConfig Nτ L N → ℝ) : ℝ :=
  (∫ U, sunTorusAnisoWeight N βt βs U * F U ∂(μSUNTorus Nτ L N)) / sunPerZ Nτ L N βt βs

theorem sunPerZ_pos (Nτ L N : ℕ) [NeZero Nτ] [NeZero L] (βt βs : ℝ) : 0 < sunPerZ Nτ L N βt βs := by
  have hlb : ∀ U : SUNTorusConfig Nτ L N,
      Real.exp (-max |βt| |βs|) ^ Fintype.card (TorusPlaq Nτ L) ≤ sunTorusAnisoWeight N βt βs U := fun U => by
    rw [sunTorusAnisoWeight, ← Finset.card_univ, ← Finset.prod_const]
    refine Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun p _ => ?_
    refine le_trans (Real.exp_le_exp.mpr ?_) (linkWeight_abs_bounds N (torusPlaqBeta βt βs p) (sunTorusPlaqHol U p)).1
    cases p with
    | temp _ _ _ => simp [torusPlaqBeta]
    | space _ _ _ => simp [torusPlaqBeta]
  have hconst : Real.exp (-max |βt| |βs|) ^ Fintype.card (TorusPlaq Nτ L) =
      ∫ _U : SUNTorusConfig Nτ L N, Real.exp (-max |βt| |βs|) ^ Fintype.card (TorusPlaq Nτ L)
        ∂(μSUNTorus Nτ L N) := by rw [integral_const, probReal_univ, one_smul]
  have hle : Real.exp (-max |βt| |βs|) ^ Fintype.card (TorusPlaq Nτ L) ≤ sunPerZ Nτ L N βt βs :=
    hconst ▸ integral_mono (integrable_const _) (integrable_pi_suN (continuous_sunTorusAnisoWeight N βt βs)) hlb
  exact lt_of_lt_of_le (pow_pos (Real.exp_pos _) _) hle

/-- Global `ℤ_N` center shift `MeasurableEquiv` on `S¹_{N_τ} × (ZMod L)³`. -/
def sunTorusCenterShiftME {Nτ L N : ℕ} [NeZero Nτ] [NeZero N] (k : ZMod N) :
    SUNTorusConfig Nτ L N ≃ᵐ SUNTorusConfig Nτ L N :=
  piCoordEquivSU fun e => match e with
    | TorusLink.time t _ => mulLeftMEquivSU (if t = 0 then suNCenterElem N k else 1)
    | TorusLink.space _ _ _ => MeasurableEquiv.refl _

lemma mp_sunTorusCenterShiftME {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] [NeZero N] (k : ZMod N) :
    MeasurePreserving (sunTorusCenterShiftME (Nτ := Nτ) (L := L) k) (μSUNTorus Nτ L N) (μSUNTorus Nτ L N) :=
  mp_piCoordEquivSU _ fun e => by
    cases e with
    | time t x => exact measurePreserving_mul_left (suNHaarMeasure N) _
    | space t x i => exact MeasurePreserving.id _

lemma sunTorusPlaqHol_centerShift {Nτ L N : ℕ} [NeZero Nτ] [NeZero N] (k : ZMod N)
    (U : SUNTorusConfig Nτ L N) (p : TorusPlaq Nτ L) :
    sunTorusPlaqHol (sunTorusCenterShiftME k U) p = sunTorusPlaqHol U p := by
  cases p with
  | space t x pl => rfl
  | temp t x i =>
    simp only [sunTorusPlaqHol, sunTorusCenterShiftME, piCoordEquivSU, mulLeftMEquivSU,
      MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, MeasurableEquiv.refl_apply]
    split_ifs
    · exact center_cancel_plaq (suNCenterElem_mem_center N k) _ _ _ _
    · simp

lemma sunTorusAnisoWeight_centerShift {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] [NeZero N] (k : ZMod N)
    (βt βs : ℝ) (U : SUNTorusConfig Nτ L N) :
    sunTorusAnisoWeight N βt βs (sunTorusCenterShiftME k U) = sunTorusAnisoWeight N βt βs U :=
  Finset.prod_congr rfl fun p _ => by rw [sunTorusPlaqHol_centerShift]

lemma sunTorusPolyakovHol_centerShift {Nτ L N : ℕ} [NeZero Nτ] [NeZero N] (k : ZMod N)
    (U : SUNTorusConfig Nτ L N) (x : TorusSite L) :
    sunTorusPolyakovHol (sunTorusCenterShiftME k U) x = suNCenterElem N k * sunTorusPolyakovHol U x := by
  have hNτ : 0 < Nτ := Nat.pos_of_ne_zero (NeZero.ne Nτ)
  let i0 : Fin Nτ := ⟨0, hNτ⟩
  have hEq : (fun j : Fin Nτ => sunTorusCenterShiftME k U (.time (j.1 : ZMod Nτ) x)) =
      fun j : Fin Nτ => if j = i0 then suNCenterElem N k * U (.time (j.1 : ZMod Nτ) x)
        else U (.time (j.1 : ZMod Nτ) x) := funext fun j => by
    simp only [sunTorusCenterShiftME, piCoordEquivSU, mulLeftMEquivSU, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk]
    by_cases hj : j = i0
    · subst hj; simp [i0]
    · have hne : (j.1 : ZMod Nτ) ≠ 0 := fun h0 => by
        have hv := congrArg ZMod.val h0; rw [ZMod.val_natCast_of_lt j.isLt, ZMod.val_zero] at hv
        exact hj (Fin.ext hv)
      simp [hj, hne]
  unfold sunTorusPolyakovHol; rw [hEq]
  exact prodPath_center_flip (suNCenterElem_mem_center N k) i0 _

lemma sunTorusPolyakovLoop_centerShift {Nτ L N : ℕ} [NeZero Nτ] [NeZero N] (k : ZMod N)
    (U : SUNTorusConfig Nτ L N) (x : TorusSite L) :
    sunTorusPolyakovLoop N (sunTorusCenterShiftME k U) x = znChar N k * sunTorusPolyakovLoop N U x := by
  unfold sunTorusPolyakovLoop; rw [sunTorusPolyakovHol_centerShift, suNCenterElem_trace_mul]; ring

/-- **Exact Finite-Torus Vanishing (`perExpect`):** for every `N_τ ≥ 1`, `N ≥ 2`, `L ≥ 1`,
site `x ∈ (ZMod L)³`, and all couplings `β_t, β_s ∈ ℝ`, `⟨P(x)⟩_{per, L} = 0`. -/
theorem sunPerExpect_polyakovLoop_eq_zero {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] [NeZero N] (hN : 2 ≤ N)
    (βt βs : ℝ) (x : TorusSite L) :
    sunPerExpect Nτ L N βt βs (fun U => sunTorusPolyakovLoop N U x) = 0 := by
  let f : SUNTorusConfig Nτ L N → ℂ := fun U =>
    (sunTorusAnisoWeight N βt βs U : ℂ) * sunTorusPolyakovLoop N U x
  have hCov : znChar N 1 * (∫ U, f U ∂(μSUNTorus Nτ L N)) = ∫ U, f U ∂(μSUNTorus Nτ L N) := by
    rw [← integral_const_mul]
    calc ∫ U, znChar N 1 * f U ∂(μSUNTorus Nτ L N)
        = ∫ U, f (sunTorusCenterShiftME 1 U) ∂(μSUNTorus Nτ L N) :=
          integral_congr_ae (Filter.Eventually.of_forall fun U => by
            dsimp only [f]; rw [sunTorusAnisoWeight_centerShift, sunTorusPolyakovLoop_centerShift]; ring)
      _ = ∫ U, f U ∂(μSUNTorus Nτ L N) := (mp_sunTorusCenterShiftME 1).integral_comp' (g := f)
  have hNum : ∫ U, f U ∂(μSUNTorus Nτ L N) = 0 :=
    mul_left_cancel₀ (sub_ne_zero.mpr (znChar_one_ne_one hN)) (by linear_combination hCov)
  simp [sunPerExpect, f, hNum]

/-- Charge conjugation proves `Im ⟨P(x) P(y)†⟩_{per, L} = 0`. -/
theorem sunPerExpect_polyakovTwoPt_im_eq_zero {Nτ L N : ℕ} [NeZero Nτ] [NeZero L]
    (βt βs : ℝ) (x y : TorusSite L) :
    (sunPerExpect Nτ L N βt βs (fun U =>
      sunTorusPolyakovLoop N U x * starRingEnd ℂ (sunTorusPolyakovLoop N U y))).im = 0 := by
  unfold sunPerExpect; rw [Complex.div_ofReal_im]
  let f : SUNTorusConfig Nτ L N → ℂ := fun U =>
    (sunTorusAnisoWeight N βt βs U : ℂ) *
      (sunTorusPolyakovLoop N U x * starRingEnd ℂ (sunTorusPolyakovLoop N U y))
  have hConj : starRingEnd ℂ (∫ U, f U ∂(μSUNTorus Nτ L N)) = ∫ U, f U ∂(μSUNTorus Nτ L N) := by
    rw [← integral_conj]
    have hmp : MeasurePreserving (piCoordEquivSU fun _ : TorusLink Nτ L => conjMEquivSU N)
        (μSUNTorus Nτ L N) (μSUNTorus Nτ L N) :=
      mp_piCoordEquivSU _ fun _ => measurePreserving_suNConj N
    rw [← hmp.integral_comp' (g := fun U => starRingEnd ℂ (f U))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    have hPlaq : ∀ p : TorusPlaq Nτ L,
        sunTorusPlaqHol (piCoordEquivSU (fun _ => conjMEquivSU N) U) p = suNConj N (sunTorusPlaqHol U p) := fun p => by
      cases p <;> simp [sunTorusPlaqHol, piCoordEquivSU, conjMEquivSU, suNConj_mul, suNConj_inv]
    have hW : sunTorusAnisoWeight N βt βs (piCoordEquivSU (fun _ => conjMEquivSU N) U) =
        sunTorusAnisoWeight N βt βs U :=
      Finset.prod_congr rfl fun p _ => by rw [hPlaq, linkWeight, linkWeight, suNReTr_suNConj]
    have hLoop : ∀ z, sunTorusPolyakovLoop N (piCoordEquivSU (fun _ => conjMEquivSU N) U) z =
        starRingEnd ℂ (sunTorusPolyakovLoop N U z) := fun z => by
      unfold sunTorusPolyakovLoop sunTorusPolyakovHol
      change ((1 : ℂ) / (N : ℂ)) * (prodPath (fun k : Fin Nτ => suNConj N (U (.time (k.1 : ZMod Nτ) z)))).1.trace = _
      rw [prodPath_suNConj, suNConj_trace]; simp
    simp only [f, map_mul, Complex.conj_ofReal, hW, hLoop, Complex.conj_conj]
  have hIm := congrArg Complex.im hConj; simp at hIm
  have h0 : (∫ U, f U ∂(μSUNTorus Nτ L N)).im = 0 := by linarith
  simp [f] at h0; simp [h0]

/-! ### 3. Explicit Global Flat Non-Central Torus Configuration (`U_flat`) -/

/-- Global flat non-central configuration on `S¹_{N_τ} × (ZMod L)³`: `U_{(0,x), 0} = W₀`
(`suNFlatNoncentral N hN`), all other temporal links `1`, and all spatial links `1`. -/
def flatNoncentralConfig (Nτ L N : ℕ) (hN : 2 ≤ N) : SUNTorusConfig Nτ L N
  | .time t _ => if t = 0 then suNFlatNoncentral N hN else 1
  | .space _ _ _ => 1

private lemma prodPath_const_one {N : ℕ} : ∀ m : ℕ, prodPath (fun _ : Fin m => (1 : CompactSU N)) = 1
  | 0 => rfl
  | m + 1 => by rw [prodPath_succ, one_mul]; exact prodPath_const_one m

/-- **Flat-Vacuum Theorem (`U_flat`):** for every `N ≥ 2`, `N_τ ≥ 1`, `L ≥ 1`, and `β_t, β_s ≥ 0`:
1. every plaquette holonomy of `flatNoncentralConfig` equals `1` (exact global maximum of the
   Wilson action, including at isotropic `β_t = β_s = β`);
2. every site's Polyakov holonomy equals `suNFlatNoncentral N hN ∈ badRegion N (sectorRadius1 N)`;
3. every site's normalized Polyakov loop vanishes identically (`P(x) = 0`). -/
theorem flatNoncentralConfig_all_plaq_one_and_polyakov_zero
    (Nτ L N : ℕ) [NeZero Nτ] [NeZero L] [NeZero N] (hN : 2 ≤ N)
    {βt βs : ℝ} (hβt : 0 ≤ βt) (hβs : 0 ≤ βs) :
    (∀ p : TorusPlaq Nτ L, sunTorusPlaqHol (flatNoncentralConfig Nτ L N hN) p = 1) ∧
    (∀ U : SUNTorusConfig Nτ L N,
      sunTorusAnisoWeight N βt βs U ≤ sunTorusAnisoWeight N βt βs (flatNoncentralConfig Nτ L N hN)) ∧
    (∀ x : TorusSite L, sunTorusPolyakovHol (flatNoncentralConfig Nτ L N hN) x ∈ badRegion N (sectorRadius1 N)) ∧
    (∀ x : TorusSite L, sunTorusPolyakovLoop N (flatNoncentralConfig Nτ L N hN) x = 0) := by
  have hPlaq : ∀ p : TorusPlaq Nτ L, sunTorusPlaqHol (flatNoncentralConfig Nτ L N hN) p = 1 := fun p => by
    cases p <;> simp [sunTorusPlaqHol, flatNoncentralConfig]
  have hHol : ∀ x : TorusSite L,
      sunTorusPolyakovHol (flatNoncentralConfig Nτ L N hN) x = suNFlatNoncentral N hN := fun x => by
    have hNτ : 0 < Nτ := Nat.pos_of_ne_zero (NeZero.ne Nτ)
    cases hNτEq : Nτ with
    | zero => omega
    | succ m =>
      unfold sunTorusPolyakovHol
      rw [prodPath_succ]
      have h0 : flatNoncentralConfig (m + 1) L N hN (.time ((0 : Fin (m + 1)).1 : ZMod (m + 1)) x) =
          suNFlatNoncentral N hN := by simp [flatNoncentralConfig]
      have htail : (fun i : Fin m => flatNoncentralConfig (m + 1) L N hN (.time (i.succ.1 : ZMod (m + 1)) x)) =
          fun _ : Fin m => (1 : CompactSU N) := funext fun i => by
        have hne : (i.succ.1 : ZMod (m + 1)) ≠ 0 := fun h0' => by
          have hv := congrArg ZMod.val h0'
          rw [ZMod.val_natCast_of_lt i.succ.isLt, ZMod.val_zero] at hv
          exact Nat.succ_ne_zero i.1 hv
        unfold flatNoncentralConfig; exact if_neg hne
      rw [h0, htail, prodPath_const_one m, mul_one]
  refine ⟨hPlaq, fun U => Finset.prod_le_prod (fun _ _ => (linkWeight_pos _ _ _).le) fun p _ => ?_,
    fun x => by rw [hHol x]; exact suNFlatNoncentral_mem_badRegion hN,
    fun x => by unfold sunTorusPolyakovLoop; rw [hHol x, suNFlatNoncentral_trace hN, mul_zero]⟩
  rw [hPlaq p]
  have h1 : linkWeight N (torusPlaqBeta βt βs p) 1 = Real.exp (torusPlaqBeta βt βs p) := by
    unfold linkWeight
    have hre1 : suNReTr N (1 : CompactSU N) = (N : ℝ) := by rw [suNReTr_eq_sum_diag]; simp
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hre1]; congr 1; field_simp [hN0]
  rw [h1]; cases p with
  | temp _ _ _ => exact (linkWeight_bounds N hβt _).2
  | space _ _ _ => exact (linkWeight_bounds N hβs _).2

end

end SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D
