/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.SUN.TemporalTransfer

/-!
# 2D Open-Grid `SU(N)` Lattice Gauge Theory, Gauge Invariance, and Axial-Gauge Reduction

Constructs 2D `SU(N)` Wilson lattice gauge theory on an arbitrary finite open grid
`Fin (Lx + 1) × Fin (Ly + 1)` with Haar link measure and Wilson plaquette weight
`linkWeight N β U_p = exp((β / N) Re Tr U_p)` (matching `LatticeSUNTemporalKernel`), and proves:

1. Exact local 2D `SU(N)` gauge invariance of the Wilson Boltzmann weight and arbitrary
   rectangular `R × T` Wilson loops anchored at `(x₀, y₀)` (`x₀ + R ≤ Lx`, `y₀ + T ≤ Ly`).
2. Exact axial-gauge reduction and measure-preserving transformation to column-curried independent
   plaquette variables `U : Fin Lx → Fin Ly → CompactSU N` (`integral_grid2D_eq_plaqColHaar`).
3. Exact 2D `SU(N)` open-grid partition function `grid2DPartition N Lx Ly β = (linkPartition N β) ^ (Lx * Ly)`.
-/

namespace EverythingIsALie.YangMills2D.GrossWittenWadia
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open scoped BigOperators Matrix Real ENNReal
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SUND4 EverythingIsALie.LatticeGauge.SUNTemporal
open MeasureTheory

noncomputable section

/-! ### 1. 2D Open-Grid `SU(N)` Lattice Gauge Theory and Local Gauge Invariance -/

abbrev Site2D (Lx Ly : ℕ) := Fin (Lx + 1) × Fin (Ly + 1)
abbrev HLink (Lx Ly : ℕ) := Fin Lx × Fin (Ly + 1)
abbrev VLink (Lx Ly : ℕ) := Fin (Lx + 1) × Fin Ly
abbrev Plaq2D (Lx Ly : ℕ) := Fin Lx × Fin Ly
abbrev Grid2DConfig (N Lx Ly : ℕ) := (HLink Lx Ly → CompactSU N) × (VLink Lx Ly → CompactSU N)

/-- Product Haar probability measure on 2D open-grid `SU(N)` link configurations. -/
def grid2DHaar (N Lx Ly : ℕ) : Measure (Grid2DConfig N Lx Ly) :=
  (Measure.pi fun _ : HLink Lx Ly => suNHaarMeasure N).prod (Measure.pi fun _ : VLink Lx Ly => suNHaarMeasure N)

/-- Product Haar probability measure on column-curried independent plaquettes `Fin Lx → Fin Ly → SU(N)`. -/
def plaqColHaar (N Lx Ly : ℕ) : Measure (Fin Lx → Fin Ly → CompactSU N) :=
  Measure.pi fun _ : Fin Lx => Measure.pi fun _ : Fin Ly => suNHaarMeasure N

instance instIsProbabilityMeasure_grid2DHaar (N Lx Ly : ℕ) : IsProbabilityMeasure (grid2DHaar N Lx Ly) := by
  unfold grid2DHaar; infer_instance
instance instIsProbabilityMeasure_plaqColHaar (N Lx Ly : ℕ) : IsProbabilityMeasure (plaqColHaar N Lx Ly) := by
  unfold plaqColHaar; infer_instance

/-- Counterclockwise plaquette holonomy around the elementary square `p = (x, y)`. -/
def plaqHolonomy {N Lx Ly : ℕ} (C : Grid2DConfig N Lx Ly) (p : Plaq2D Lx Ly) : CompactSU N :=
  C.1 (p.1, p.2.castSucc) * C.2 (p.1.succ, p.2) * (C.1 (p.1, p.2.succ))⁻¹ * (C.2 (p.1.castSucc, p.2))⁻¹

/-- Local 2D `SU(N)` vertex gauge transformation `g : Site2D Lx Ly → CompactSU N`. -/
def gaugeAct2D {N Lx Ly : ℕ} (g : Site2D Lx Ly → CompactSU N) (C : Grid2DConfig N Lx Ly) : Grid2DConfig N Lx Ly :=
  (fun e => g (e.1.castSucc, e.2) * C.1 e * (g (e.1.succ, e.2))⁻¹,
   fun e => g (e.1, e.2.castSucc) * C.2 e * (g (e.1, e.2.succ))⁻¹)

def GaugeInvariant2D {N Lx Ly : ℕ} {E : Type*} (F : Grid2DConfig N Lx Ly → E) : Prop :=
  ∀ g C, F (gaugeAct2D g C) = F C

theorem plaqHolonomy_gaugeAct2D {N Lx Ly : ℕ} (g : Site2D Lx Ly → CompactSU N)
    (C : Grid2DConfig N Lx Ly) (p : Plaq2D Lx Ly) :
    plaqHolonomy (gaugeAct2D g C) p =
      g (p.1.castSucc, p.2.castSucc) * plaqHolonomy C p * (g (p.1.castSucc, p.2.castSucc))⁻¹ := by
  simp only [plaqHolonomy, gaugeAct2D, mul_inv_rev, inv_inv]; group

/-- 2D Wilson Boltzmann weight `∏_p exp((β / N) Re Tr U_p)` (matching `LatticeSUNTemporalKernel`). -/
def grid2DWeight (N Lx Ly : ℕ) (β : ℝ) (C : Grid2DConfig N Lx Ly) : ℝ :=
  ∏ x : Fin Lx, ∏ y : Fin Ly, linkWeight N β (plaqHolonomy C (x, y))

lemma continuous_plaqHolonomy (N Lx Ly : ℕ) (p : Plaq2D Lx Ly) :
    Continuous (fun C : Grid2DConfig N Lx Ly => plaqHolonomy C p) := by
  unfold plaqHolonomy
  exact ((((continuous_apply (p.1, p.2.castSucc)).comp continuous_fst).mul
    ((continuous_apply (p.1.succ, p.2)).comp continuous_snd)).mul
    (((continuous_apply (p.1, p.2.succ)).comp continuous_fst).inv)).mul
    (((continuous_apply (p.1.castSucc, p.2)).comp continuous_snd).inv)

lemma continuous_grid2DWeight (N Lx Ly : ℕ) (β : ℝ) : Continuous (grid2DWeight N Lx Ly β) :=
  continuous_finsetProd _ fun x _ => continuous_finsetProd _ fun y _ =>
    (continuous_linkWeight N β).comp (continuous_plaqHolonomy N Lx Ly (x, y))

theorem grid2DWeight_gaugeInvariant (N Lx Ly : ℕ) (β : ℝ) : GaugeInvariant2D (grid2DWeight N Lx Ly β) :=
  fun g C => Finset.prod_congr rfl fun x _ => Finset.prod_congr rfl fun y _ => by
    rw [plaqHolonomy_gaugeAct2D, linkWeight_conj]

/-- 2D `SU(N)` Wilson partition function on the open `Lx × Ly` plaquette grid. -/
def grid2DPartition (N Lx Ly : ℕ) (β : ℝ) : ℝ := ∫ C, grid2DWeight N Lx Ly β C ∂(grid2DHaar N Lx Ly)

/-- Ordered products of `k` consecutive horizontal or vertical links. -/
def hSeg {N Lx Ly : ℕ} (H : HLink Lx Ly → CompactSU N) (y : Fin (Ly + 1)) (x₀ : ℕ) :
    (k : ℕ) → x₀ + k ≤ Lx → CompactSU N
  | 0, _ => 1
  | k + 1, hk => hSeg H y x₀ k (by omega) * H (⟨x₀ + k, by omega⟩, y)

def vSeg {N Lx Ly : ℕ} (V : VLink Lx Ly → CompactSU N) (x : Fin (Lx + 1)) (y₀ : ℕ) :
    (k : ℕ) → y₀ + k ≤ Ly → CompactSU N
  | 0, _ => 1
  | k + 1, hk => vSeg V x y₀ k (by omega) * V (x, ⟨y₀ + k, by omega⟩)

private lemma hSeg_gaugeAct {N Lx Ly : ℕ} (g : Site2D Lx Ly → CompactSU N)
    (H : HLink Lx Ly → CompactSU N) (y : Fin (Ly + 1)) (x₀ : ℕ) :
    ∀ (k : ℕ) (hk : x₀ + k ≤ Lx),
      hSeg (fun e => g (e.1.castSucc, e.2) * H e * (g (e.1.succ, e.2))⁻¹) y x₀ k hk =
        g (⟨x₀, by omega⟩, y) * hSeg H y x₀ k hk * (g (⟨x₀ + k, by omega⟩, y))⁻¹
  | 0, _ => by simp [hSeg]
  | k + 1, hk => by
    simp only [hSeg, hSeg_gaugeAct g H y x₀ k (by omega)]
    have h1 : (⟨x₀ + k, by omega⟩ : Fin Lx).castSucc = (⟨x₀ + k, by omega⟩ : Fin (Lx + 1)) := rfl
    have h2 : (⟨x₀ + k, by omega⟩ : Fin Lx).succ = (⟨x₀ + (k + 1), by omega⟩ : Fin (Lx + 1)) := Fin.ext (by dsimp; omega)
    rw [h1, h2]; group

private lemma vSeg_gaugeAct {N Lx Ly : ℕ} (g : Site2D Lx Ly → CompactSU N)
    (V : VLink Lx Ly → CompactSU N) (x : Fin (Lx + 1)) (y₀ : ℕ) :
    ∀ (k : ℕ) (hk : y₀ + k ≤ Ly),
      vSeg (fun e => g (e.1, e.2.castSucc) * V e * (g (e.1, e.2.succ))⁻¹) x y₀ k hk =
        g (x, ⟨y₀, by omega⟩) * vSeg V x y₀ k hk * (g (x, ⟨y₀ + k, by omega⟩))⁻¹
  | 0, _ => by simp [vSeg]
  | k + 1, hk => by
    simp only [vSeg, vSeg_gaugeAct g V x y₀ k (by omega)]
    have h1 : (⟨y₀ + k, by omega⟩ : Fin Ly).castSucc = (⟨y₀ + k, by omega⟩ : Fin (Ly + 1)) := rfl
    have h2 : (⟨y₀ + k, by omega⟩ : Fin Ly).succ = (⟨y₀ + (k + 1), by omega⟩ : Fin (Ly + 1)) := Fin.ext (by dsimp; omega)
    rw [h1, h2]; group

lemma vSeg_one {N Lx Ly : ℕ} (x : Fin (Lx + 1)) (y₀ : ℕ) :
    ∀ (k : ℕ) (hk : y₀ + k ≤ Ly), vSeg (fun _ : VLink Lx Ly => (1 : CompactSU N)) x y₀ k hk = 1
  | 0, _ => rfl
  | k + 1, hk => by rw [vSeg, vSeg_one x y₀ k (by omega), mul_one]

lemma continuous_hSeg (N Lx Ly : ℕ) (y : Fin (Ly + 1)) (x₀ : ℕ) :
    ∀ (k : ℕ) (hk : x₀ + k ≤ Lx), Continuous (fun H : HLink Lx Ly → CompactSU N => hSeg H y x₀ k hk)
  | 0, _ => continuous_const
  | k + 1, hk => (continuous_hSeg N Lx Ly y x₀ k (by omega)).mul (continuous_apply _)

lemma continuous_vSeg (N Lx Ly : ℕ) (x : Fin (Lx + 1)) (y₀ : ℕ) :
    ∀ (k : ℕ) (hk : y₀ + k ≤ Ly), Continuous (fun V : VLink Lx Ly → CompactSU N => vSeg V x y₀ k hk)
  | 0, _ => continuous_const
  | k + 1, hk => (continuous_vSeg N Lx Ly x y₀ k (by omega)).mul (continuous_apply _)

/-- Holonomy and normalized trace around the `R × T` rectangular Wilson loop anchored at `(x₀, y₀)`. -/
def rectLoopHolonomy {N Lx Ly : ℕ} (C : Grid2DConfig N Lx Ly) (x₀ y₀ R T : ℕ)
    (hx : x₀ + R ≤ Lx) (hy : y₀ + T ≤ Ly) : CompactSU N :=
  hSeg C.1 ⟨y₀, by omega⟩ x₀ R hx * vSeg C.2 ⟨x₀ + R, by omega⟩ y₀ T hy *
    (hSeg C.1 ⟨y₀ + T, by omega⟩ x₀ R hx)⁻¹ * (vSeg C.2 ⟨x₀, by omega⟩ y₀ T hy)⁻¹

def rectWilsonLoop (N Lx Ly x₀ y₀ R T : ℕ) (hx : x₀ + R ≤ Lx) (hy : y₀ + T ≤ Ly)
    (C : Grid2DConfig N Lx Ly) : ℂ :=
  (1 / (N : ℂ)) * (rectLoopHolonomy C x₀ y₀ R T hx hy).1.trace

def rectWilsonLoopExpectation (N Lx Ly x₀ y₀ R T : ℕ) (hx : x₀ + R ≤ Lx) (hy : y₀ + T ≤ Ly) (β : ℝ) : ℂ :=
  (∫ C, (grid2DWeight N Lx Ly β C : ℂ) * rectWilsonLoop N Lx Ly x₀ y₀ R T hx hy C
      ∂(grid2DHaar N Lx Ly)) / (grid2DPartition N Lx Ly β : ℂ)

theorem rectLoopHolonomy_gaugeAct2D {N Lx Ly : ℕ} (g : Site2D Lx Ly → CompactSU N)
    (C : Grid2DConfig N Lx Ly) (x₀ y₀ R T : ℕ) (hx : x₀ + R ≤ Lx) (hy : y₀ + T ≤ Ly) :
    rectLoopHolonomy (gaugeAct2D g C) x₀ y₀ R T hx hy =
      g (⟨x₀, by omega⟩, ⟨y₀, by omega⟩) * rectLoopHolonomy C x₀ y₀ R T hx hy *
        (g (⟨x₀, by omega⟩, ⟨y₀, by omega⟩))⁻¹ := by
  simp only [rectLoopHolonomy, gaugeAct2D, hSeg_gaugeAct, vSeg_gaugeAct, mul_inv_rev, inv_inv]; group

theorem rectWilsonLoop_gaugeInvariant (N Lx Ly x₀ y₀ R T : ℕ) (hx : x₀ + R ≤ Lx) (hy : y₀ + T ≤ Ly) :
    GaugeInvariant2D (rectWilsonLoop N Lx Ly x₀ y₀ R T hx hy) := fun g C => by
  unfold rectWilsonLoop; rw [rectLoopHolonomy_gaugeAct2D]; congr 1
  change ((g _).1 * (rectLoopHolonomy C x₀ y₀ R T hx hy).1 * (g _)⁻¹.1).trace = _
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, show (g _)⁻¹.1 * (g _).1 = 1 from (g _).2.1.1, Matrix.one_mul]

lemma continuous_rectWilsonLoop (N Lx Ly x₀ y₀ R T : ℕ) (hx : x₀ + R ≤ Lx) (hy : y₀ + T ≤ Ly) :
    Continuous (rectWilsonLoop N Lx Ly x₀ y₀ R T hx hy) := by
  have hloop : Continuous (fun C : Grid2DConfig N Lx Ly => rectLoopHolonomy C x₀ y₀ R T hx hy) :=
    ((((continuous_hSeg N Lx Ly _ x₀ R hx).comp continuous_fst).mul
      ((continuous_vSeg N Lx Ly _ y₀ T hy).comp continuous_snd)).mul
      (((continuous_hSeg N Lx Ly _ x₀ R hx).comp continuous_fst).inv)).mul
      (((continuous_vSeg N Lx Ly _ y₀ T hy).comp continuous_snd).inv)
  exact continuous_const.mul (continuous_finsetSum _ fun i _ => (continuous_suN_entry N i i).comp hloop)

/-! ### 2. Exact Axial-Gauge Reduction and Plaquette-Variable Measure Equivalence -/

private lemma measurePreserving_curry_fin (N : ℕ) :
    ∀ (Lx Ly : ℕ), MeasurePreserving (MeasurableEquiv.curry (Fin Lx) (Fin Ly) (CompactSU N))
      (Measure.pi fun _ : Fin Lx × Fin Ly => suNHaarMeasure N) (plaqColHaar N Lx Ly)
  | 0, Ly => by
    refine ⟨(MeasurableEquiv.curry _ _ _).measurable, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply (MeasurableEquiv.curry _ _ _).measurable hs]
    let d : Fin 0 → Fin Ly → CompactSU N := Fin.elim0
    by_cases h0 : d ∈ s
    · have hs1 : s = Set.univ := Set.eq_univ_iff_forall.mpr fun x => (show x = d from funext fun i => i.elim0) ▸ h0
      simp [hs1, plaqColHaar]
    · have hs0 : s = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx => h0 ((show x = d from funext fun i => i.elim0) ▸ hx)
      simp [hs0]
  | Lx + 1, Ly => by
    let e_idx : (Fin (Lx + 1) × Fin Ly) ≃ Fin Ly ⊕ (Fin Lx × Fin Ly) :=
      { toFun := fun p => Fin.cases (Sum.inl p.2) (fun x => Sum.inr (x, p.2)) p.1
        invFun := Sum.elim (fun y => (0, y)) (fun p => (p.1.succ, p.2))
        left_inv := fun ⟨x, _⟩ => Fin.cases rfl (fun _ => rfl) x
        right_inv := fun s => by cases s <;> rfl }
    let e1 : (Fin (Lx + 1) × Fin Ly → CompactSU N) ≃ᵐ
        (Fin Ly → CompactSU N) × (Fin Lx × Fin Ly → CompactSU N) :=
      (MeasurableEquiv.piCongrLeft (fun _ => CompactSU N) e_idx).trans
        (MeasurableEquiv.sumPiEquivProdPi (fun _ => CompactSU N))
    let e2 := (MeasurableEquiv.refl (Fin Ly → CompactSU N)).prodCongr
      (MeasurableEquiv.curry (Fin Lx) (Fin Ly) (CompactSU N))
    let e3 := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (Lx + 1) => Fin Ly → CompactSU N) 0).symm
    have hcomp : (MeasurableEquiv.curry (Fin (Lx + 1)) (Fin Ly) (CompactSU N) : _ → _) = e3 ∘ e2 ∘ e1 := by
      funext U x y
      refine Fin.cases ?_ (fun i => ?_) x
      · change U (0, y) = Fin.insertNth (α := fun _ => Fin Ly → CompactSU N) 0 (fun j => U (0, j)) (fun i j => U (i.succ, j)) 0 y
        rw [Fin.insertNth_apply_same]
      · change U (i.succ, y) = Fin.insertNth (α := fun _ => Fin Ly → CompactSU N) 0 (fun j => U (0, j)) (fun i j => U (i.succ, j)) ((0 : Fin (Lx + 1)).succAbove i) y
        rw [Fin.insertNth_apply_succAbove]
    have hmp1 : MeasurePreserving e1 (Measure.pi fun _ : Fin (Lx + 1) × Fin Ly => suNHaarMeasure N)
        ((Measure.pi fun _ : Fin Ly => suNHaarMeasure N).prod (Measure.pi fun _ : Fin Lx × Fin Ly => suNHaarMeasure N)) :=
      (MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ : Fin Ly ⊕ Fin Lx × Fin Ly => suNHaarMeasure N)).comp
        (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin Ly ⊕ Fin Lx × Fin Ly => suNHaarMeasure N) e_idx)
    have hmp2 : MeasurePreserving e2 _ ((Measure.pi fun _ : Fin Ly => suNHaarMeasure N).prod (plaqColHaar N Lx Ly)) :=
      (MeasurePreserving.id _).prod (measurePreserving_curry_fin N Lx Ly)
    have hmp3 : MeasurePreserving e3 _ (plaqColHaar N (Lx + 1) Ly) :=
      (MeasureTheory.measurePreserving_piFinSuccAbove
        (fun _ : Fin (Lx + 1) => Measure.pi fun _ : Fin Ly => suNHaarMeasure N) 0).symm
    have htot : MeasurePreserving (e3 ∘ e2 ∘ e1)
        (Measure.pi fun _ : Fin (Lx + 1) × Fin Ly => suNHaarMeasure N) (plaqColHaar N (Lx + 1) Ly) :=
      hmp3.comp (hmp2.comp hmp1)
    rwa [← hcomp] at htot

private def splitH0 (N Lx Ly : ℕ) :
    (HLink Lx Ly → CompactSU N) ≃ᵐ (Fin Lx → CompactSU N) × (Fin Lx → Fin Ly → CompactSU N) :=
  ((MeasurableEquiv.curry (Fin Lx) (Fin (Ly + 1)) (CompactSU N)).trans
    (MeasurableEquiv.piCongrRight fun _ : Fin Lx =>
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (Ly + 1) => CompactSU N) 0)).trans
    (MeasurableEquiv.arrowProdEquivProdArrow (CompactSU N) (Fin Ly → CompactSU N) (Fin Lx))

def axialFromCol {N Lx Ly : ℕ} (Hcol : Fin Lx → Fin Ly → CompactSU N) : Grid2DConfig N Lx Ly :=
  (fun ⟨x, y⟩ => Fin.cases 1 (Hcol x) y, fun _ => 1)

private lemma measurePreserving_splitH0 (N Lx Ly : ℕ) :
    MeasurePreserving (splitH0 N Lx Ly) (Measure.pi fun _ : HLink Lx Ly => suNHaarMeasure N)
      ((Measure.pi fun _ : Fin Lx => suNHaarMeasure N).prod (plaqColHaar N Lx Ly)) :=
  (MeasureTheory.measurePreserving_arrowProdEquivProdArrow (CompactSU N) (Fin Ly → CompactSU N) (Fin Lx)
    (fun _ => suNHaarMeasure N) (fun _ => Measure.pi fun _ : Fin Ly => suNHaarMeasure N)).comp
    ((measurePreserving_pi _ _ fun _ =>
      MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (Ly + 1) => suNHaarMeasure N) 0).comp
      (measurePreserving_curry_fin N Lx (Ly + 1)))

private lemma measurePreserving_prod_mul_right {G α : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    [MeasurableSpace α] (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulRightInvariant μ]
    (ν : Measure α) [SFinite ν] {f : α → G} (hf : Measurable f) :
    MeasurePreserving (fun p : G × α => (p.1 * f p.2, p.2)) (μ.prod ν) (μ.prod ν) := by
  have hm : Measurable (fun p : G × α => (p.1 * f p.2, p.2)) := (measurable_fst.mul (hf.comp measurable_snd)).prodMk measurable_snd
  refine ⟨hm, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply hm hs, Measure.prod_apply_symm (hm hs), Measure.prod_apply_symm hs]
  refine lintegral_congr fun b => ?_
  exact (measurePreserving_mul_right μ (f b)).measure_preimage ((measurable_id.prodMk measurable_const) hs).nullMeasurableSet

/-- Cumulative product `u 0 * ... * u (k - 1)` and single-column plaquette-to-axial-link map. -/
def colPref {N Ly : ℕ} (u : Fin Ly → CompactSU N) : (k : ℕ) → k ≤ Ly → CompactSU N
  | 0, _ => 1
  | k + 1, hk => colPref u k (by omega) * u ⟨k, by omega⟩

def colPlaqToH {N Ly : ℕ} (u : Fin Ly → CompactSU N) (j : Fin Ly) : CompactSU N :=
  (colPref u (j.1 + 1) (by omega))⁻¹

private lemma colPlaqToH_mp (N : ℕ) : ∀ Ly : ℕ,
    MeasurePreserving (colPlaqToH (N := N) (Ly := Ly))
      (Measure.pi fun _ : Fin Ly => suNHaarMeasure N) (Measure.pi fun _ : Fin Ly => suNHaarMeasure N)
  | 0 => by
    rw [show (colPlaqToH (N := N) (Ly := 0)) = id from funext fun _ => funext fun j => j.elim0]; exact MeasurePreserving.id _
  | Ly + 1 => by
    let tailVal (w : Fin Ly → CompactSU N) : CompactSU N := if h0 : Ly = 0 then 1 else w ⟨Ly - 1, by omega⟩
    have ht_m : Measurable tailVal := by dsimp [tailVal]; split_ifs <;> [exact measurable_const; exact measurable_pi_apply _]
    let e_sp := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (Ly + 1) => CompactSU N) (Fin.last Ly)
    have hmp_sp := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (Ly + 1) => suNHaarMeasure N) (Fin.last Ly)
    let step : CompactSU N × (Fin Ly → CompactSU N) → CompactSU N × (Fin Ly → CompactSU N) :=
      fun p => (p.1⁻¹ * tailVal (colPlaqToH p.2), colPlaqToH p.2)
    have hmp_step : MeasurePreserving step _ _ :=
      (measurePreserving_prod_mul_right (suNHaarMeasure N) _ ht_m).comp ((measurePreserving_inv_suN N).prod (colPlaqToH_mp N Ly))
    have hpref_init : ∀ (u : Fin (Ly + 1) → CompactSU N) (k : ℕ) (hk : k ≤ Ly),
        colPref (fun j : Fin Ly => u j.castSucc) k hk = colPref u k (by omega) := by
      intro u k; induction k with
      | zero => intro _; rfl
      | succ k ih => intro hk; rw [colPref, colPref, ih (by omega)]; rfl
    have hcomp : (colPlaqToH (N := N) (Ly := Ly + 1)) = e_sp.symm ∘ step ∘ e_sp := by
      funext u i
      simp only [Function.comp_apply, e_sp, step, MeasurableEquiv.piFinSuccAbove_apply,
        MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply]
      have hrem : ((Fin.insertNthEquiv (fun _ : Fin (Ly + 1) => CompactSU N) (Fin.last Ly)).symm u).2 =
          fun j : Fin Ly => u j.castSucc := funext fun j => by
        change u ((Fin.last Ly).succAbove j) = u j.castSucc; rw [Fin.succAbove_last]
      have hval : ((Fin.insertNthEquiv (fun _ : Fin (Ly + 1) => CompactSU N) (Fin.last Ly)).symm u).1 =
          u (Fin.last Ly) := rfl
      rw [hrem, hval]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.insertNth_apply_same]; simp only [colPlaqToH, Fin.val_last, tailVal]
        rw [colPref, mul_inv_rev]; congr 1
        by_cases h0 : Ly = 0
        · subst h0; simp [colPref]
        · simp only [h0, ↓reduceDIte]
          have h1 : Ly - 1 + 1 = Ly := by omega
          have heq : colPref (fun j : Fin Ly => u j.castSucc) (Ly - 1 + 1) (by omega) = colPref u Ly (by omega) := by
            generalize_proofs hp1; revert hp1; rw [h1]; intro hp1; exact hpref_init u Ly hp1
          rw [heq]
      · have hcast : j.castSucc = (Fin.last Ly).succAbove j := by simp [Fin.succAbove_last]
        rw [hcast, Fin.insertNth_apply_succAbove, ← hcast]
        exact congrArg Inv.inv (hpref_init u (j.1 + 1) (by omega)).symm
    rw [hcomp]; exact hmp_sp.symm.comp (hmp_step.comp hmp_sp)

/-- Axial-gauge configuration reconstructed from column-curried independent plaquettes `U`. -/
def axialFromPlaq {N Lx Ly : ℕ} (U : Fin Lx → Fin Ly → CompactSU N) : Grid2DConfig N Lx Ly :=
  axialFromCol (fun x => colPlaqToH (U x))

lemma axialFromPlaq_H_eq {N Lx Ly : ℕ} (U : Fin Lx → Fin Ly → CompactSU N) (x : Fin Lx) (y : Fin (Ly + 1)) :
    (axialFromPlaq U).1 (x, y) = (colPref (U x) y.1 (by omega))⁻¹ := by
  refine Fin.cases ?_ (fun j => ?_) y
  · simp [axialFromPlaq, axialFromCol, colPref]
  · simp [axialFromPlaq, axialFromCol, colPlaqToH]

/-- Every plaquette holonomy of `axialFromPlaq U` equals `U x y` identically. -/
theorem plaqHolonomy_axialFromPlaq {N Lx Ly : ℕ} (U : Fin Lx → Fin Ly → CompactSU N) (x : Fin Lx) (y : Fin Ly) :
    plaqHolonomy (axialFromPlaq U) (x, y) = U x y := by
  have hV : ∀ e, (axialFromPlaq U).2 e = 1 := fun _ => rfl
  simp only [plaqHolonomy, hV, inv_one, mul_one, axialFromPlaq_H_eq, Fin.val_castSucc, Fin.val_succ]
  rw [colPref, mul_inv_rev]; group

private lemma integral_plaqCol_lr_mul {N Lx Ly : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (a b : Fin Lx → Fin Ly → CompactSU N) {G : (Fin Lx → Fin Ly → CompactSU N) → E} (hG : Continuous G) :
    ∫ Hcol, G (fun x j => a x j * Hcol x j * b x j) ∂(plaqColHaar N Lx Ly) =
      ∫ Hcol, G Hcol ∂(plaqColHaar N Lx Ly) := by
  have hmp : MeasurePreserving (fun (Hcol : Fin Lx → Fin Ly → CompactSU N) x j => a x j * Hcol x j * b x j)
      (plaqColHaar N Lx Ly) (plaqColHaar N Lx Ly) :=
    measurePreserving_pi _ _ fun x => measurePreserving_pi _ _ fun j =>
      measurePreserving_left_right_mul_suN N (a x j) (b x j)
  conv_rhs => rw [← hmp.map_eq]
  rw [integral_map hmp.measurable.aemeasurable hG.aestronglyMeasurable]

private lemma integral_axial_fixed_H0_V {N Lx Ly : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : Grid2DConfig N Lx Ly → E} (hF_cont : Continuous F) (hF_gauge : GaugeInvariant2D F)
    (H₀ : Fin Lx → CompactSU N) (V : VLink Lx Ly → CompactSU N) :
    ∫ Hcol, F (fun ⟨x, y⟩ => Fin.cases (H₀ x) (Hcol x) y, V) ∂(plaqColHaar N Lx Ly) =
      ∫ Hcol, F (axialFromCol Hcol) ∂(plaqColHaar N Lx Ly) := by
  let g : Site2D Lx Ly → CompactSU N := fun s =>
    hSeg (fun e : HLink Lx Ly => H₀ e.1) 0 0 s.1.1 (by omega) * vSeg V s.1 0 s.2.1 (by omega)
  have hrew : ∀ (Hcol : Fin Lx → Fin Ly → CompactSU N), F (fun ⟨x, y⟩ => Fin.cases (H₀ x) (Hcol x) y, V) =
      F (axialFromCol (fun x j => g (x.castSucc, j.succ) * Hcol x j * (g (x.succ, j.succ))⁻¹)) := fun Hcol => by
    rw [← hF_gauge g]; congr 1; apply Prod.ext
    · funext ⟨x, y⟩; simp only [gaugeAct2D]; refine Fin.cases ?_ (fun _ => rfl) y
      simp only [Fin.cases_zero, axialFromCol, g, Fin.val_zero, vSeg, mul_one]
      have hs : hSeg (fun e : HLink Lx Ly => H₀ e.1) 0 0 x.succ.1 (by omega) =
          hSeg (fun e : HLink Lx Ly => H₀ e.1) 0 0 x.castSucc.1 (by omega) * H₀ x := by
        change hSeg (fun e : HLink Lx Ly => H₀ e.1) 0 0 (x.1 + 1) _ = _; simp [hSeg]
      rw [hs]; group
    · funext ⟨x, y⟩; simp only [gaugeAct2D, axialFromCol, g]
      have hs : vSeg V x 0 y.succ.1 (by omega) = vSeg V x 0 y.castSucc.1 (by omega) * V (x, y) := by
        change vSeg V x 0 (y.1 + 1) _ = _; simp [vSeg]
      rw [hs]; group
  simp_rw [hrew]
  have hcont_ax : Continuous (fun Hcol : Fin Lx → Fin Ly → CompactSU N => F (axialFromCol Hcol)) :=
    hF_cont.comp (Continuous.prodMk (continuous_pi fun ⟨x, y⟩ =>
      Fin.cases continuous_const (fun j => (continuous_apply j).comp (continuous_apply x)) y) continuous_const)
  exact integral_plaqCol_lr_mul (fun x j => g (x.castSucc, j.succ)) (fun x j => (g (x.succ, j.succ))⁻¹) hcont_ax

/-- Exact axial-gauge + plaquette-variable integral identity for any continuous gauge-invariant `F`. -/
theorem integral_grid2D_eq_plaqColHaar {N Lx Ly : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : Grid2DConfig N Lx Ly → E} (hF_cont : Continuous F) (hF_gauge : GaugeInvariant2D F) :
    ∫ C, F C ∂(grid2DHaar N Lx Ly) = ∫ U, F (axialFromPlaq U) ∂(plaqColHaar N Lx Ly) := by
  let μH₀ : Measure (Fin Lx → CompactSU N) := Measure.pi fun _ => suNHaarMeasure N
  let μV : Measure (VLink Lx Ly → CompactSU N) := Measure.pi fun _ => suNHaarMeasure N
  let e_tot := (splitH0 N Lx Ly).prodCongr (MeasurableEquiv.refl (VLink Lx Ly → CompactSU N))
  have hmp_tot : MeasurePreserving e_tot (grid2DHaar N Lx Ly) ((μH₀.prod (plaqColHaar N Lx Ly)).prod μV) :=
    (measurePreserving_splitH0 N Lx Ly).prod (MeasurePreserving.id μV)
  rw [← hmp_tot.symm.integral_comp']
  have hsplit_symm : ∀ H₀ Hcol (x : Fin Lx) (y : Fin (Ly + 1)),
      ((splitH0 N Lx Ly).symm (H₀, Hcol)) (x, y) = Fin.cases (H₀ x) (Hcol x) y := fun H₀ Hcol x y => by
    refine Fin.cases ?_ (fun j => ?_) y
    · change (Fin.insertNth (α := fun _ => CompactSU N) 0 (H₀ x) (Hcol x)) 0 = H₀ x
      rw [Fin.insertNth_apply_same]
    · change (Fin.insertNth (α := fun _ => CompactSU N) 0 (H₀ x) (Hcol x)) ((0 : Fin (Ly + 1)).succAbove j) = Hcol x j
      rw [Fin.insertNth_apply_succAbove]
  have hsplit_eq : ∀ p : (Fin Lx → CompactSU N) × (Fin Lx → Fin Ly → CompactSU N),
      (splitH0 N Lx Ly).symm p = fun ⟨x, y⟩ => Fin.cases (p.1 x) (p.2 x) y := fun ⟨H₀, Hcol⟩ =>
    funext fun ⟨x, y⟩ => hsplit_symm H₀ Hcol x y
  have hcont_sp : Continuous (fun p : ((Fin Lx → CompactSU N) × (Fin Lx → Fin Ly → CompactSU N)) ×
      (VLink Lx Ly → CompactSU N) => F (fun ⟨x, y⟩ => Fin.cases (p.1.1 x) (p.1.2 x) y, p.2)) :=
    hF_cont.comp (Continuous.prodMk (continuous_pi fun ⟨x, y⟩ =>
      Fin.cases ((continuous_apply x).comp (continuous_fst.comp continuous_fst))
        (fun j => (continuous_apply j).comp ((continuous_apply x).comp (continuous_snd.comp continuous_fst))) y) continuous_snd)
  change ∫ p, F ((splitH0 N Lx Ly).symm p.1, p.2) ∂((μH₀.prod (plaqColHaar N Lx Ly)).prod μV) = _
  simp_rw [hsplit_eq]
  rw [integral_prod_symm _ (hcont_sp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  have hinner_V : ∀ V, ∫ p, F (fun ⟨x, y⟩ => Fin.cases (p.1 x) (p.2 x) y, V) ∂(μH₀.prod (plaqColHaar N Lx Ly)) =
      ∫ Hcol, F (axialFromCol Hcol) ∂(plaqColHaar N Lx Ly) := fun V => by
    have hint_V : Integrable (fun p : (Fin Lx → CompactSU N) × (Fin Lx → Fin Ly → CompactSU N) =>
        F (fun ⟨x, y⟩ => Fin.cases (p.1 x) (p.2 x) y, V)) (μH₀.prod (plaqColHaar N Lx Ly)) :=
      (hcont_sp.comp (continuous_id.prodMk continuous_const)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_prod _ hint_V]
    simp_rw [integral_axial_fixed_H0_V hF_cont hF_gauge _ V, integral_const, probReal_univ, one_smul]
  simp_rw [hinner_V, integral_const, probReal_univ, one_smul]
  have hmp_p : MeasurePreserving (fun (U : Fin Lx → Fin Ly → CompactSU N) (x : Fin Lx) => colPlaqToH (U x))
      (plaqColHaar N Lx Ly) (plaqColHaar N Lx Ly) := measurePreserving_pi _ _ fun _ => colPlaqToH_mp N Ly
  have hcont_ax : Continuous (fun Hcol : Fin Lx → Fin Ly → CompactSU N => F (axialFromCol Hcol)) :=
    hF_cont.comp (Continuous.prodMk (continuous_pi fun ⟨x, y⟩ =>
      Fin.cases continuous_const (fun j => (continuous_apply j).comp (continuous_apply x)) y) continuous_const)
  conv_lhs => rw [← hmp_p.map_eq]
  rw [integral_map hmp_p.measurable.aemeasurable hcont_ax.aestronglyMeasurable]; rfl

/-- **Exact 2D `SU(N)` Open-Grid Partition Function:** `Z_{2D, SU(N)}(Lx, Ly; β) = Z₁(N, β)^{Lx * Ly}`. -/
theorem grid2DPartition_eq (N Lx Ly : ℕ) (β : ℝ) : grid2DPartition N Lx Ly β = (linkPartition N β) ^ (Lx * Ly) := by
  rw [grid2DPartition, integral_grid2D_eq_plaqColHaar (continuous_grid2DWeight N Lx Ly β) (grid2DWeight_gaugeInvariant N Lx Ly β)]
  simp_rw [grid2DWeight, plaqHolonomy_axialFromPlaq]
  unfold plaqColHaar
  rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin Lx => Measure.pi fun _ : Fin Ly => suNHaarMeasure N)
    (fun _ col => ∏ y : Fin Ly, linkWeight N β (col y))]
  simp_rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin Ly => suNHaarMeasure N) (fun _ W => linkWeight N β W)]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, linkPartition, ← pow_mul, mul_comm]

end
end EverythingIsALie.YangMills2D.GrossWittenWadia
