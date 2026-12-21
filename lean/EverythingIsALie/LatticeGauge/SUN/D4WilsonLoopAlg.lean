/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.SUN.D4LocalLinkObs
import EverythingIsALie.LatticeGauge.SUN.D4PlaqAlgOS

/-!
# Arbitrary Closed Lattice Wilson Loops & Gauge-Invariant Local `∗`-Subalgebra `GaugeInvLocalObs`

Constructs arbitrary oriented lattice paths and closed loops `ClosedLoopZ4` on `ℤ⁴` (including
non-planar 3D and 4D loops of arbitrary length and orientation) and the gauge-invariant local
`∗`-subalgebra `GaugeInvLocalObs N : StarSubalgebra ℂ (LocalLinkObs N)` in 4D pure `SU(N)`
Yang–Mills lattice gauge theory for all `N : ℕ`:

1. **Ambient Local 4D `SU(N)` Gauge Action & `GaugeInvLocalObs N`:** Defines `gaugeActZ4` and
   `GaugeInvLocalObs N` (closed under `+`, `*`, `•`, `star`, `1`, and preserved by `ℤ⁴`
   translations `shiftLocalLinkObs` and reflections `reflectConfigObs` / `osReflectObs`).
2. **Arbitrary Oriented Paths, Closed Loops & Wilson-Loop Observables:** Defines `StepZ4`,
   `pathEndZ4`, `pathHolonomy`, `pathLinksZ4`, `ClosedLoopZ4`, and the normalized Wilson loop
   `wilsonLoopObs N γ : LocalLinkObs N` (`(1 / N) Tr(holonomy γ U)`), proving exact local
   4D `SU(N)` gauge invariance (`wilsonLoopObs_gauge_invariant`), uniform unit boundedness
   (`norm_wilsonLoopObs_le_one`), and translation equivariance.
3. **Plaquette, Rectangular Loop, Polynomial Embeddings & Non-Planar 3D/4D Examples:** Embeds
   single plaquettes (`plaqClosedLoop`, `plaqLocalObs`), rectangular `R × T` Wilson loops
   (`rectClosedLoop`, agreeing identically with `wilsonLoopSUNZ4`), ALL `PlaqPolyObs`
   (`plaqPolyToLocalObs`), and concrete non-planar 3D 6-link (`bentLoop6Z4`) and 4D 8-link
   (`loop4D8Z4`) closed loops into `GaugeInvLocalObs N`.
-/

namespace EverythingIsALie.LatticeGauge.SUND4OSBulk
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SUND4 EverythingIsALie.LatticeGauge.SUNTemporal
open EverythingIsALie.LatticeGauge.Z2D4 Filter Topology MeasureTheory
open EverythingIsALie.LatticeGauge.SUND4Coupled EverythingIsALie.LatticeGauge.SUND4Bulk
open EverythingIsALie.LatticeGauge.SU2D4Bulk (shiftSiteZ4 plaqSetEdgesZ4 site03Z4 rectLink0Z4 rectLink3Z4)
open EverythingIsALie.LatticeGauge.Z2D4Thermo (SiteZ4 LinkZ4 PlaqZ4 stepZ4 plaqEdgesZ4)
noncomputable section

/-! ### 1. Ambient Local 4D `SU(N)` Gauge Action & `GaugeInvLocalObs N` -/

/-- Ambient local 4D `SU(N)` gauge transformation `(g · U)(μ, v) = g(v) U(μ, v) g(v + e_μ)⁻¹`. -/
def gaugeActZ4 {N : ℕ} (g : SiteZ4 → CompactSU N) (U : LinkZ4 → CompactSU N) : LinkZ4 → CompactSU N :=
  fun e => g e.2 * U e * (g (stepZ4 e.2 e.1))⁻¹

/-- Local 4D `SU(N)` gauge invariance of a local observable `F : LocalLinkObs N`. -/
def IsGaugeInvariantObs {N : ℕ} (F : LocalLinkObs N) : Prop :=
  ∀ (g : SiteZ4 → CompactSU N) (U : LinkZ4 → CompactSU N), F.1 (gaugeActZ4 g U) = F.1 U

/-- Commutative unital `ℂ`-`∗`-subalgebra of all locally 4D `SU(N)` gauge-invariant local observables. -/
def GaugeInvLocalObs (N : ℕ) : StarSubalgebra ℂ (LocalLinkObs N) where
  carrier := { F | IsGaugeInvariantObs F }
  mul_mem' hF hG g U := congrArg₂ (· * ·) (hF g U) (hG g U)
  one_mem' _ _ := rfl
  add_mem' hF hG g U := congrArg₂ (· + ·) (hF g U) (hG g U)
  zero_mem' _ _ := rfl
  algebraMap_mem' _ _ _ := rfl
  star_mem' hF g U := congrArg (starRingEnd ℂ) (hF g U)

@[simp] lemma mem_gaugeInvLocalObs_iff {N : ℕ} {F : LocalLinkObs N} :
    F ∈ GaugeInvLocalObs N ↔ IsGaugeInvariantObs F := Iff.rfl

private lemma stepZ4_shiftSiteZ4 (w v : SiteZ4) (μ : Fin 4) :
    stepZ4 (shiftSiteZ4 w v) μ = shiftSiteZ4 w (stepZ4 v μ) :=
  funext fun ρ => by by_cases h : ρ = μ <;> simp [stepZ4, shiftSiteZ4, h]; ring

lemma shiftLocalLinkObs_gauge_invariant {N : ℕ} (w : SiteZ4) {F : LocalLinkObs N}
    (hF : IsGaugeInvariantObs F) : IsGaugeInvariantObs (shiftLocalLinkObs w F) := fun g U => by
  have hEq : (fun e : LinkZ4 => gaugeActZ4 g U (shiftLinkZ4 w e)) =
      gaugeActZ4 (fun v => g (shiftSiteZ4 w v)) (fun e => U (shiftLinkZ4 w e)) := funext fun e => by
    simp only [gaugeActZ4, shiftLinkZ4, stepZ4_shiftSiteZ4]
  simp only [shiftLocalLinkObs_apply, hEq]; exact hF _ _

private lemma timeReflectConfig_gaugeActZ4 {N : ℕ} (g : SiteZ4 → CompactSU N) (U : LinkZ4 → CompactSU N) :
    timeReflectConfig (gaugeActZ4 g U) = gaugeActZ4 (fun v => g (timeReflectSite v)) (timeReflectConfig U) := by
  funext ⟨μ, v⟩; by_cases h3 : μ = 3
  · subst h3
    simp only [timeReflectConfig, ↓reduceIte, timeReflectLink, gaugeActZ4]
    have hs1 : stepZ4 (Function.update v 3 (-v 3 - 1)) 3 = timeReflectSite v :=
      funext fun ρ => by by_cases hρ : ρ = 3 <;> simp [stepZ4, timeReflectSite, hρ]
    have hs2 : timeReflectSite (stepZ4 v 3) = Function.update v 3 (-v 3 - 1) :=
      funext fun ρ => by by_cases hρ : ρ = 3 <;> simp [stepZ4, timeReflectSite, hρ]; ring
    rw [hs1, hs2]; group
  · simp only [timeReflectConfig, h3, ↓reduceIte, timeReflectLink, gaugeActZ4]
    have hs : stepZ4 (timeReflectSite v) μ = timeReflectSite (stepZ4 v μ) :=
      funext fun ρ => by
        by_cases hρ3 : ρ = 3
        · subst hρ3; simp [stepZ4, timeReflectSite, Ne.symm h3]
        · by_cases hρμ : ρ = μ
          · subst hρμ; simp [stepZ4, timeReflectSite, h3]
          · simp [stepZ4, timeReflectSite, hρ3, hρμ]
    rw [hs]

lemma reflectConfigObs_gauge_invariant {N : ℕ} {F : LocalLinkObs N}
    (hF : IsGaugeInvariantObs F) : IsGaugeInvariantObs (reflectConfigObs F) := fun g U => by
  simp only [reflectConfigObs_apply, timeReflectConfig_gaugeActZ4]; exact hF _ _

lemma osReflectObs_gauge_invariant {N : ℕ} {F : LocalLinkObs N}
    (hF : IsGaugeInvariantObs F) : IsGaugeInvariantObs (osReflectObs F) := fun g U =>
  congrArg (starRingEnd ℂ) (reflectConfigObs_gauge_invariant hF g U)

/-! ### 2. Arbitrary Oriented Lattice Paths, Closed Loops & Wilson Loops on `ℤ⁴` -/

/-- An oriented lattice step on `ℤ⁴`: axis `μ : Fin 4` and sign (`true` = `+e_μ`, `false` = `-e_μ`). -/
abbrev StepZ4 : Type := Fin 4 × Bool

/-- Backward lattice step `v - e_μ` on `ℤ⁴`. -/
def stepBackZ4 (v : SiteZ4) (μ : Fin 4) : SiteZ4 := Function.update v μ (v μ - 1)

lemma stepZ4_stepBackZ4 (v : SiteZ4) (μ : Fin 4) : stepZ4 (stepBackZ4 v μ) μ = v :=
  funext fun ρ => by by_cases h : ρ = μ <;> simp [stepZ4, stepBackZ4, h]

lemma stepBackZ4_stepZ4 (v : SiteZ4) (μ : Fin 4) : stepBackZ4 (stepZ4 v μ) μ = v :=
  funext fun ρ => by by_cases h : ρ = μ <;> simp [stepZ4, stepBackZ4, h]

/-- Site reached from `v` by taking oriented step `s`. -/
def applyStepZ4 (v : SiteZ4) (s : StepZ4) : SiteZ4 :=
  if s.2 then stepZ4 v s.1 else stepBackZ4 v s.1

/-- Underlying unoriented lattice link traversed by step `s` starting at `v`. -/
def stepLinkZ4 (v : SiteZ4) (s : StepZ4) : LinkZ4 :=
  if s.2 then (s.1, v) else (s.1, stepBackZ4 v s.1)

/-- Parallel transporter along oriented step `s` starting at `v`. -/
def stepTransport {N : ℕ} (U : LinkZ4 → CompactSU N) (v : SiteZ4) (s : StepZ4) : CompactSU N :=
  if s.2 then U (s.1, v) else (U (s.1, stepBackZ4 v s.1))⁻¹

lemma stepTransport_gaugeActZ4 {N : ℕ} (g : SiteZ4 → CompactSU N) (U : LinkZ4 → CompactSU N)
    (v : SiteZ4) (s : StepZ4) :
    stepTransport (gaugeActZ4 g U) v s = g v * stepTransport U v s * (g (applyStepZ4 v s))⁻¹ := by
  rcases s with ⟨μ, b⟩; cases b
  · simp only [stepTransport, applyStepZ4, Bool.false_eq_true, ↓reduceIte, gaugeActZ4, stepZ4_stepBackZ4]; group
  · simp only [stepTransport, applyStepZ4, ↓reduceIte, gaugeActZ4]

/-- Endpoint, ordered holonomy, and finite link set of an arbitrary oriented lattice path on `ℤ⁴`. -/
def pathEndZ4 (v : SiteZ4) : List StepZ4 → SiteZ4
  | [] => v
  | s :: rest => pathEndZ4 (applyStepZ4 v s) rest

def pathHolonomy {N : ℕ} (U : LinkZ4 → CompactSU N) (v : SiteZ4) : List StepZ4 → CompactSU N
  | [] => 1
  | s :: rest => stepTransport U v s * pathHolonomy U (applyStepZ4 v s) rest

def pathLinksZ4 (v : SiteZ4) : List StepZ4 → Finset LinkZ4
  | [] => ∅
  | s :: rest => by classical exact insert (stepLinkZ4 v s) (pathLinksZ4 (applyStepZ4 v s) rest)

lemma pathEndZ4_append (v : SiteZ4) (s₁ s₂ : List StepZ4) :
    pathEndZ4 v (s₁ ++ s₂) = pathEndZ4 (pathEndZ4 v s₁) s₂ := by
  induction s₁ generalizing v with
  | nil => rfl
  | cons s rest ih => exact ih (applyStepZ4 v s)

lemma pathHolonomy_append {N : ℕ} (U : LinkZ4 → CompactSU N) (v : SiteZ4) (s₁ s₂ : List StepZ4) :
    pathHolonomy U v (s₁ ++ s₂) = pathHolonomy U v s₁ * pathHolonomy U (pathEndZ4 v s₁) s₂ := by
  induction s₁ generalizing v with
  | nil => simp [pathHolonomy, pathEndZ4]
  | cons s rest ih => simp only [List.cons_append, pathHolonomy, pathEndZ4, ih, mul_assoc]

/-- Exact gauge-transformation telescoping law for arbitrary oriented lattice paths on `ℤ⁴`. -/
theorem pathHolonomy_gaugeActZ4 {N : ℕ} (g : SiteZ4 → CompactSU N) (U : LinkZ4 → CompactSU N)
    (v : SiteZ4) (steps : List StepZ4) :
    pathHolonomy (gaugeActZ4 g U) v steps = g v * pathHolonomy U v steps * (g (pathEndZ4 v steps))⁻¹ := by
  induction steps generalizing v with
  | nil => simp [pathHolonomy, pathEndZ4]
  | cons s rest ih =>
    simp only [pathHolonomy, pathEndZ4, stepTransport_gaugeActZ4, ih]; group

lemma pathHolonomy_eq_of_eq_on_links {N : ℕ} (v : SiteZ4) (steps : List StepZ4)
    {U V : LinkZ4 → CompactSU N} (h : ∀ e ∈ pathLinksZ4 v steps, U e = V e) :
    pathHolonomy U v steps = pathHolonomy V v steps := by
  induction steps generalizing v with
  | nil => rfl
  | cons s rest ih =>
    have hs : stepTransport U v s = stepTransport V v s := by
      have hm : stepLinkZ4 v s ∈ pathLinksZ4 v (s :: rest) := by
        classical simp [pathLinksZ4]
      have heq := h _ hm
      rcases s with ⟨μ, b⟩; cases b
      · simp only [stepLinkZ4, Bool.false_eq_true, ↓reduceIte] at heq
        simp only [stepTransport, Bool.false_eq_true, ↓reduceIte, heq]
      · simp only [stepLinkZ4, ↓reduceIte] at heq
        simp only [stepTransport, ↓reduceIte, heq]
    have hr := ih (applyStepZ4 v s) fun e he => h e (by classical simp [pathLinksZ4, he])
    simp only [pathHolonomy, hs, hr]

private lemma continuous_pathHolonomy_extend {N : ℕ} {E : Finset LinkZ4} (v : SiteZ4) (steps : List StepZ4)
    (hSub : pathLinksZ4 v steps ⊆ E) :
    Continuous (fun u : { e : LinkZ4 // e ∈ E } → CompactSU N => pathHolonomy (extendByOneSUN u) v steps) := by
  induction steps generalizing v with
  | nil => exact continuous_const
  | cons s rest ih =>
    have hm : stepLinkZ4 v s ∈ E := hSub (by classical simp [pathLinksZ4])
    have hRest : pathLinksZ4 (applyStepZ4 v s) rest ⊆ E :=
      fun e he => hSub (by classical simp [pathLinksZ4, he])
    have hStep : Continuous (fun u : { e : LinkZ4 // e ∈ E } → CompactSU N => stepTransport (extendByOneSUN u) v s) := by
      rcases s with ⟨μ, b⟩; cases b
      · simp only [stepLinkZ4, Bool.false_eq_true, ↓reduceIte] at hm
        have hEq : (fun u : { e : LinkZ4 // e ∈ E } → CompactSU N => stepTransport (extendByOneSUN u) v (μ, false)) =
            fun u => (u ⟨(μ, stepBackZ4 v μ), hm⟩)⁻¹ := funext fun u => by
          simp only [stepTransport, Bool.false_eq_true, ↓reduceIte, extendByOneSUN, dif_pos hm]
        rw [hEq]; exact (continuous_apply _).inv
      · simp only [stepLinkZ4, ↓reduceIte] at hm
        have hEq : (fun u : { e : LinkZ4 // e ∈ E } → CompactSU N => stepTransport (extendByOneSUN u) v (μ, true)) =
            fun u => u ⟨(μ, v), hm⟩ := funext fun u => by
          simp only [stepTransport, ↓reduceIte, extendByOneSUN, dif_pos hm]
        rw [hEq]; exact continuous_apply _
    exact hStep.mul (ih (applyStepZ4 v s) hRest)

/-- An arbitrary closed oriented lattice loop on `ℤ⁴` (arbitrary shape, length, and dimensionality). -/
structure ClosedLoopZ4 where
  base : SiteZ4
  steps : List StepZ4
  closed : pathEndZ4 base steps = base

/-- Finite set of unoriented lattice links traversed by a closed loop `γ`. -/
def ClosedLoopZ4.links (γ : ClosedLoopZ4) : Finset LinkZ4 := pathLinksZ4 γ.base γ.steps

/-- Normalized `SU(N)` Wilson-loop observable `(1 / N) Tr(holonomy γ U)` as a `LocalLinkObs N`. -/
def wilsonLoopObs (N : ℕ) (γ : ClosedLoopZ4) : LocalLinkObs N :=
  LocalLinkObs.mkOfSupp γ.links
    (fun U => ((1 : ℂ) / (N : ℂ)) * (pathHolonomy U γ.base γ.steps).1.trace)
    (fun _ _ h => congrArg (fun W : CompactSU N => ((1 : ℂ) / (N : ℂ)) * W.1.trace)
      (pathHolonomy_eq_of_eq_on_links γ.base γ.steps h))
    (continuous_const.mul ((continuous_suN_trace N).comp (continuous_pathHolonomy_extend γ.base γ.steps subset_rfl)))

@[simp] lemma wilsonLoopObs_apply (N : ℕ) (γ : ClosedLoopZ4) (U : LinkZ4 → CompactSU N) :
    (wilsonLoopObs N γ).1 U = ((1 : ℂ) / (N : ℂ)) * (pathHolonomy U γ.base γ.steps).1.trace := rfl

lemma wilsonLoopObs_supportedOn (N : ℕ) (γ : ClosedLoopZ4) : (wilsonLoopObs N γ).SupportedOn γ.links :=
  fun _ _ h => congrArg (fun W : CompactSU N => ((1 : ℂ) / (N : ℂ)) * W.1.trace)
    (pathHolonomy_eq_of_eq_on_links γ.base γ.steps h)

/-- Uniform unit bound `‖(wilsonLoopObs N γ).1 U‖ ≤ 1` for EVERY arbitrary closed loop `γ`. -/
theorem norm_wilsonLoopObs_le_one (N : ℕ) (γ : ClosedLoopZ4) (U : LinkZ4 → CompactSU N) :
    ‖(wilsonLoopObs N γ).1 U‖ ≤ 1 := by
  rw [wilsonLoopObs_apply, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have htr : ‖(pathHolonomy U γ.base γ.steps).1.trace‖ ≤ (N : ℝ) := by
    rw [Matrix.trace]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => norm_suN_entry_le_one N _ i i).trans_eq (by simp))
  by_cases hN : N = 0; (simp [hN])
  exact (mul_le_mul_of_nonneg_left htr (by positivity)).trans_eq
    (one_div_mul_cancel (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)).ne')

private lemma suN_trace_conj_alg {N : ℕ} (h W : CompactSU N) : (h * W * h⁻¹).1.trace = W.1.trace := by
  change (h.1 * W.1 * h⁻¹.1).trace = W.1.trace
  rw [Matrix.trace_mul_cycle, show h⁻¹.1 * h.1 = 1 from h.2.1.1, Matrix.one_mul]

/-- **Exact Local 4D `SU(N)` Gauge Invariance** of EVERY arbitrary closed Wilson loop `γ : ClosedLoopZ4`. -/
theorem wilsonLoopObs_gauge_invariant (N : ℕ) (γ : ClosedLoopZ4) :
    IsGaugeInvariantObs (wilsonLoopObs N γ) := fun g U => by
  simp only [wilsonLoopObs_apply, pathHolonomy_gaugeActZ4, γ.closed, suN_trace_conj_alg]

/-- Every closed Wilson loop belongs to the gauge-invariant `∗`-subalgebra `GaugeInvLocalObs N`. -/
def wilsonLoopGaugeInvObs (N : ℕ) (γ : ClosedLoopZ4) : GaugeInvLocalObs N :=
  ⟨wilsonLoopObs N γ, wilsonLoopObs_gauge_invariant N γ⟩

private lemma applyStepZ4_shift (w v : SiteZ4) (s : StepZ4) :
    applyStepZ4 (shiftSiteZ4 w v) s = shiftSiteZ4 w (applyStepZ4 v s) := by
  rcases s with ⟨μ, b⟩; cases b
  · exact funext fun ρ => by by_cases h : ρ = μ <;> simp [applyStepZ4, stepBackZ4, shiftSiteZ4, h]; ring
  · exact stepZ4_shiftSiteZ4 w v μ

private lemma pathEndZ4_shift (w v : SiteZ4) (steps : List StepZ4) :
    pathEndZ4 (shiftSiteZ4 w v) steps = shiftSiteZ4 w (pathEndZ4 v steps) := by
  induction steps generalizing v with
  | nil => rfl
  | cons s rest ih => simp only [pathEndZ4, applyStepZ4_shift, ih]

/-- Translate a closed loop `γ : ClosedLoopZ4` by `w : SiteZ4`. -/
def shiftClosedLoopZ4 (w : SiteZ4) (γ : ClosedLoopZ4) : ClosedLoopZ4 where
  base := shiftSiteZ4 w γ.base
  steps := γ.steps
  closed := by rw [pathEndZ4_shift, γ.closed]

theorem shiftLocalLinkObs_wilsonLoopObs (N : ℕ) (w : SiteZ4) (γ : ClosedLoopZ4) :
    shiftLocalLinkObs w (wilsonLoopObs N γ) = wilsonLoopObs N (shiftClosedLoopZ4 w γ) := by
  have hHol : ∀ (v : SiteZ4) (steps : List StepZ4) (U : LinkZ4 → CompactSU N),
      pathHolonomy (fun e => U (shiftLinkZ4 w e)) v steps = pathHolonomy U (shiftSiteZ4 w v) steps := by
    intro v steps; induction steps generalizing v with
    | nil => intro _; rfl
    | cons s rest ih =>
      intro U; simp only [pathHolonomy, applyStepZ4_shift, ih]
      congr 1; rcases s with ⟨μ, b⟩; cases b
      · simp only [stepTransport, Bool.false_eq_true, ↓reduceIte, shiftLinkZ4]
        congr 2; exact Prod.ext rfl (funext fun ρ => by by_cases h : ρ = μ <;> simp [stepBackZ4, shiftSiteZ4, h]; ring)
      · rfl
  apply Subtype.ext; funext U
  simp only [shiftLocalLinkObs_apply, wilsonLoopObs_apply, shiftClosedLoopZ4, hHol]

/-! ### 3. Special Cases: Plaquettes, Rectangular Loops, `PlaqPolyObs` & Non-Planar 3D/4D Loops -/

/-- Elementary plaquette `p : PlaqZ4` realized as a 4-step `ClosedLoopZ4`. -/
def plaqClosedLoop (p : PlaqZ4) : ClosedLoopZ4 where
  base := p.2
  steps := [(p.1.1.1, true), (p.1.1.2, true), (p.1.1.1, false), (p.1.1.2, false)]
  closed := by
    have hne : p.1.1.1 ≠ p.1.1.2 := ne_of_lt p.1.2
    funext ρ; by_cases h1 : ρ = p.1.1.1
    · subst h1; simp [pathEndZ4, applyStepZ4, stepZ4, stepBackZ4, hne]
    · by_cases h2 : ρ = p.1.1.2
      · subst h2; simp [pathEndZ4, applyStepZ4, stepZ4, stepBackZ4, h1]
      · simp [pathEndZ4, applyStepZ4, stepZ4, stepBackZ4, h1, h2]

theorem pathHolonomy_plaqClosedLoop {N : ℕ} (U : LinkZ4 → CompactSU N) (p : PlaqZ4) :
    pathHolonomy U (plaqClosedLoop p).base (plaqClosedLoop p).steps = plaqHolSUNZ4 U p := by
  have hne : p.1.1.1 ≠ p.1.1.2 := ne_of_lt p.1.2
  have hs3 : stepBackZ4 (stepZ4 (stepZ4 p.2 p.1.1.1) p.1.1.2) p.1.1.1 = stepZ4 p.2 p.1.1.2 :=
    funext fun ρ => by
      by_cases h1 : ρ = p.1.1.1
      · subst h1; simp [stepZ4, stepBackZ4, hne]
      · by_cases h2 : ρ = p.1.1.2
        · subst h2; simp [stepZ4, stepBackZ4, h1]
        · simp [stepZ4, stepBackZ4, h1, h2]
  have hs4 : stepBackZ4 (stepZ4 p.2 p.1.1.2) p.1.1.2 = p.2 := stepBackZ4_stepZ4 p.2 p.1.1.2
  simp only [plaqClosedLoop, pathHolonomy, stepTransport, applyStepZ4, Bool.false_eq_true, ↓reduceIte,
    hs3, hs4, mul_one, plaqHolSUNZ4, mul_assoc]

/-- Real plaquette observable `(plaqObsZ4 N p U : ℂ)` inside `LocalLinkObs N` and `GaugeInvLocalObs N`. -/
def plaqLocalObs (N : ℕ) (p : PlaqZ4) : LocalLinkObs N :=
  ((1 / 2 : ℂ) • (wilsonLoopObs N (plaqClosedLoop p) + star (wilsonLoopObs N (plaqClosedLoop p))))

theorem plaqLocalObs_apply (N : ℕ) (p : PlaqZ4) (U : LinkZ4 → CompactSU N) :
    (plaqLocalObs N p).1 U = (plaqObsZ4 N p U : ℂ) := by
  change (1 / 2 : ℂ) * ((wilsonLoopObs N (plaqClosedLoop p)).1 U +
    starRingEnd ℂ ((wilsonLoopObs N (plaqClosedLoop p)).1 U)) = (plaqObsZ4 N p U : ℂ)
  rw [wilsonLoopObs_apply, pathHolonomy_plaqClosedLoop]
  unfold plaqObsZ4 suNReTr
  have hRe : ∀ z : ℂ, z + starRingEnd ℂ z = (2 * z.re : ℂ) := fun z => by
    apply Complex.ext <;> simp; ring
  rw [map_mul, map_div₀, map_one, Complex.conj_natCast, ← mul_add, hRe]
  push_cast; ring

lemma plaqLocalObs_supportedOn (N : ℕ) (p : PlaqZ4) : (plaqLocalObs N p).SupportedOn (plaqEdgesZ4 p) :=
  fun _ _ h => by simp only [plaqLocalObs_apply, plaqObsZ4_eq_of_eq_on_edges N p h]

theorem plaqLocalObs_mem_gaugeInv (N : ℕ) (p : PlaqZ4) : plaqLocalObs N p ∈ GaugeInvLocalObs N :=
  (GaugeInvLocalObs N).smul_mem (add_mem (wilsonLoopObs_gauge_invariant N (plaqClosedLoop p))
    ((GaugeInvLocalObs N).star_mem' (wilsonLoopObs_gauge_invariant N (plaqClosedLoop p)))) _

/-- Rectangular `R × T` loop in the `(0, 3)` plane realized as a `ClosedLoopZ4`. -/
private lemma pathEndZ4_replicate_true (v : SiteZ4) (μ : Fin 4) (n : ℕ) :
    pathEndZ4 v (List.replicate n (μ, true)) = Function.update v μ (v μ + (n : ℤ)) := by
  induction n generalizing v with
  | zero => simp [pathEndZ4]
  | succ n ih =>
    simp only [List.replicate_succ, pathEndZ4, applyStepZ4, ↓reduceIte, ih]
    funext ρ; by_cases h : ρ = μ
    · subst h; simp [stepZ4]; omega
    · simp [stepZ4, h]

private lemma pathEndZ4_replicate_false (v : SiteZ4) (μ : Fin 4) (n : ℕ) :
    pathEndZ4 v (List.replicate n (μ, false)) = Function.update v μ (v μ - (n : ℤ)) := by
  induction n generalizing v with
  | zero => simp [pathEndZ4]
  | succ n ih =>
    simp only [List.replicate_succ, pathEndZ4, applyStepZ4, Bool.false_eq_true, ↓reduceIte, ih]
    funext ρ; by_cases h : ρ = μ
    · subst h; simp [stepBackZ4]; omega
    · simp [stepBackZ4, h]

def rectClosedLoop (v₀ : SiteZ4) (R T : ℕ) : ClosedLoopZ4 where
  base := v₀
  steps := List.replicate R (0, true) ++ List.replicate T (3, true) ++
    List.replicate R (0, false) ++ List.replicate T (3, false)
  closed := by
    simp only [pathEndZ4_append, pathEndZ4_replicate_true, pathEndZ4_replicate_false]
    funext ρ; fin_cases ρ <;> simp

private lemma prodPath_succ_left {N n : ℕ} (f : Fin (n + 1) → CompactSU N) :
    prodPath f = f 0 * prodPath (fun i : Fin n => f i.succ) := by
  unfold prodPath
  have hFold : ∀ (l : List (Fin n)) (a : CompactSU N),
      l.foldl (fun acc i => acc * f i.succ) a = a * l.foldl (fun acc i => acc * f i.succ) 1 := by
    intro l; induction l with
    | nil => intro a; simp
    | cons x xs ih => intro a; simp only [List.foldl_cons, one_mul]; rw [ih (a * f x.succ), ih (f x.succ), mul_assoc]
  rw [List.finRange_succ, List.foldl_cons, one_mul, List.foldl_map]; exact hFold _ _

private lemma prodPath_succ_right {N n : ℕ} (f : Fin (n + 1) → CompactSU N) :
    prodPath f = prodPath (fun i : Fin n => f i.castSucc) * f (Fin.last n) := by
  unfold prodPath; rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]

private lemma pathHolonomy_replicate_true {N : ℕ} (U : LinkZ4 → CompactSU N) (v : SiteZ4) (μ : Fin 4) (n : ℕ) :
    pathHolonomy U v (List.replicate n (μ, true)) =
      prodPath (fun i : Fin n => U (μ, Function.update v μ (v μ + (i.1 : ℤ)))) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ, pathHolonomy, stepTransport, applyStepZ4, ↓reduceIte, ih, prodPath_succ_left]
    congr 1
    · congr 1; exact Prod.ext rfl (funext fun ρ => by by_cases h : ρ = μ <;> simp [h])
    · exact prodPath_congr fun i => congrArg U (Prod.ext rfl (funext fun ρ => by
        by_cases h : ρ = μ
        · subst h; simp [stepZ4]; omega
        · simp [stepZ4, h]))

private lemma pathHolonomy_replicate_false {N : ℕ} (U : LinkZ4 → CompactSU N) (v : SiteZ4) (μ : Fin 4) (n : ℕ) :
    pathHolonomy U (Function.update v μ (v μ + (n : ℤ))) (List.replicate n (μ, false)) =
      (prodPath (fun i : Fin n => U (μ, Function.update v μ (v μ + (i.1 : ℤ)))))⁻¹ := by
  induction n with
  | zero => simp [pathHolonomy, prodPath]
  | succ n ih =>
    have hBack : stepBackZ4 (Function.update v μ (v μ + ((n + 1 : ℕ) : ℤ))) μ =
        Function.update v μ (v μ + (n : ℤ)) :=
      funext fun ρ => by by_cases h : ρ = μ <;> simp [stepBackZ4, h]; omega
    simp only [List.replicate_succ, pathHolonomy, stepTransport, applyStepZ4, Bool.false_eq_true,
      ↓reduceIte, hBack, ih, prodPath_succ_right, mul_inv_rev]; rfl

/-- Exact agreement of `wilsonLoopObs` on `rectClosedLoop v₀ R T` with `wilsonLoopSUNZ4 N v₀ R T`. -/
theorem wilsonLoopObs_rectClosedLoop (N : ℕ) (v₀ : SiteZ4) (R T : ℕ) (U : LinkZ4 → CompactSU N) :
    (wilsonLoopObs N (rectClosedLoop v₀ R T)).1 U = wilsonLoopSUNZ4 N v₀ R T U := by
  have h1 : ∀ x : Fin R, (0, Function.update v₀ 0 (v₀ 0 + (x.1 : ℤ))) = rectLink0Z4 v₀ x.1 (v₀ 3) := fun x =>
    Prod.ext rfl (funext fun ρ => by fin_cases ρ <;> simp [rectLink0Z4, site03Z4])
  have h2 : ∀ t : Fin T, (3, Function.update (Function.update v₀ 0 (v₀ 0 + (R : ℤ))) 3
      (Function.update v₀ 0 (v₀ 0 + (R : ℤ)) 3 + (t.1 : ℤ))) = rectLink3Z4 v₀ (v₀ 0 + (R : ℤ)) t.1 := fun t =>
    Prod.ext rfl (funext fun ρ => by fin_cases ρ <;> simp [rectLink3Z4, site03Z4])
  have h3base : Function.update (Function.update v₀ 0 (v₀ 0 + (R : ℤ))) 3 (v₀ 3 + (T : ℤ)) =
      Function.update (Function.update v₀ 3 (v₀ 3 + (T : ℤ))) 0
        (Function.update v₀ 3 (v₀ 3 + (T : ℤ)) 0 + (R : ℤ)) :=
    funext fun ρ => by fin_cases ρ <;> simp
  have h3 : ∀ x : Fin R, (0, Function.update (Function.update v₀ 3 (v₀ 3 + (T : ℤ))) 0
      (Function.update v₀ 3 (v₀ 3 + (T : ℤ)) 0 + (x.1 : ℤ))) = rectLink0Z4 v₀ x.1 (v₀ 3 + (T : ℤ)) := fun x =>
    Prod.ext rfl (funext fun ρ => by fin_cases ρ <;> simp [rectLink0Z4, site03Z4])
  have h4base : Function.update (Function.update (Function.update v₀ 0 (v₀ 0 + (R : ℤ))) 3 (v₀ 3 + (T : ℤ))) 0
      (v₀ 0 + (R : ℤ) - (R : ℤ)) = Function.update v₀ 3 (v₀ 3 + (T : ℤ)) :=
    funext fun ρ => by fin_cases ρ <;> simp
  have h4 : ∀ t : Fin T, (3, Function.update v₀ 3 (v₀ 3 + (t.1 : ℤ))) = rectLink3Z4 v₀ (v₀ 0) t.1 := fun t =>
    Prod.ext rfl (funext fun ρ => by fin_cases ρ <;> simp [rectLink3Z4, site03Z4])
  simp only [wilsonLoopObs_apply, wilsonLoopSUNZ4, rectClosedLoop, rectLoopHolSUNZ4,
    pathHolonomy_append, pathEndZ4_append, pathEndZ4_replicate_true, pathEndZ4_replicate_false,
    Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0), Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3),
    Function.update_self]
  rw [h4base, h3base, pathHolonomy_replicate_true, pathHolonomy_replicate_true,
    pathHolonomy_replicate_false, pathHolonomy_replicate_false]
  simp_rw [h1, h2, h3, h4]

/-- Exact embedding of ALL multi-plaquette monomials `plaqMonom N M` and the entire plaquette
polynomial algebra `PlaqPolyObs` into `GaugeInvLocalObs N`. -/
def plaqMonomLocalObs (N : ℕ) (M : Multiset PlaqZ4) : LocalLinkObs N :=
  (M.map (plaqLocalObs N)).prod

theorem plaqMonomLocalObs_apply (N : ℕ) (M : Multiset PlaqZ4) (U : LinkZ4 → CompactSU N) :
    (plaqMonomLocalObs N M).1 U = (plaqMonom N M U : ℂ) := by
  induction M using Multiset.induction_on with
  | empty => simp [plaqMonomLocalObs, plaqMonom]
  | cons p M ih =>
    unfold plaqMonomLocalObs at ih ⊢
    simp only [Multiset.map_cons, Multiset.prod_cons, plaqMonom_cons, Complex.ofReal_mul]
    change (plaqLocalObs N p).1 U * (M.map (plaqLocalObs N)).prod.1 U = _
    rw [plaqLocalObs_apply, ih]

theorem plaqMonomLocalObs_mem_gaugeInv (N : ℕ) (M : Multiset PlaqZ4) :
    plaqMonomLocalObs N M ∈ GaugeInvLocalObs N := by
  induction M using Multiset.induction_on with
  | empty => exact one_mem _
  | cons p M ih =>
    unfold plaqMonomLocalObs at ih ⊢
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact mul_mem (plaqLocalObs_mem_gaugeInv N p) ih

/-- `ℂ`-linear embedding of the entire positive-time plaquette polynomial algebra `PlaqPolyObs`
into `LocalLinkObs N` (landing inside `GaugeInvLocalObs N`). -/
def plaqPolyToLocalObs (N : ℕ) : PlaqPolyObs →ₗ[ℂ] LocalLinkObs N :=
  Finsupp.linearCombination ℂ (fun M : Multiset PosTimePlaqZ4 => plaqMonomLocalObs N (toAmbMonom M))

theorem plaqPolyToLocalObs_mem_gaugeInv (N : ℕ) (f : PlaqPolyObs) :
    plaqPolyToLocalObs N f ∈ GaugeInvLocalObs N := by
  change (f.sum fun M c => c • plaqMonomLocalObs N (toAmbMonom M)) ∈ GaugeInvLocalObs N
  exact sum_mem fun M _ => Subalgebra.smul_mem _ (plaqMonomLocalObs_mem_gaugeInv N _) _

/-! ### 4. Concrete Non-Planar 3D/4D Closed Wilson Loops -/

/-- Non-planar 6-link L-shaped bent closed loop spanning three orthogonal axes `0, 1, 3` in `{t ≥ 0}`:
`(0,0,0,0) → (1,0,0,0) → (1,0,0,1) → (1,1,0,1) → (1,1,0,0) → (0,1,0,0) → (0,0,0,0)`. -/
def bentLoop6Z4 : ClosedLoopZ4 where
  base := 0
  steps := [(0, true), (3, true), (1, true), (3, false), (0, false), (1, false)]
  closed := by funext ρ; fin_cases ρ <;> rfl

/-- Non-planar 8-link genuinely 4D closed loop spanning all four spacetime axes `0, 1, 2, 3` in `{t ≥ 0}`:
steps `+0, +1, +2, +3, -0, -1, -2, -3` from the origin. -/
def loop4D8Z4 : ClosedLoopZ4 where
  base := 0
  steps := [(0, true), (1, true), (2, true), (3, true), (0, false), (1, false), (2, false), (3, false)]
  closed := by funext ρ; fin_cases ρ <;> rfl

theorem bentLoop6Z4_props (N : ℕ) :
    bentLoop6Z4.steps.length = 6 ∧
    (∀ e ∈ bentLoop6Z4.links, (0 : ℤ) ≤ e.2 3) ∧
    wilsonLoopObs N bentLoop6Z4 ∈ GaugeInvLocalObs N ∧
    (∀ U, ‖(wilsonLoopObs N bentLoop6Z4).1 U‖ ≤ 1) := by
  refine ⟨rfl, fun e he => ?_, wilsonLoopObs_gauge_invariant N bentLoop6Z4, norm_wilsonLoopObs_le_one N bentLoop6Z4⟩
  classical
  simp only [ClosedLoopZ4.links, bentLoop6Z4, pathLinksZ4, Finset.mem_insert, Finset.notMem_empty, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem loop4D8Z4_props (N : ℕ) :
    loop4D8Z4.steps.length = 8 ∧
    (∀ e ∈ loop4D8Z4.links, (0 : ℤ) ≤ e.2 3) ∧
    wilsonLoopObs N loop4D8Z4 ∈ GaugeInvLocalObs N ∧
    (∀ U, ‖(wilsonLoopObs N loop4D8Z4).1 U‖ ≤ 1) := by
  refine ⟨rfl, fun e he => ?_, wilsonLoopObs_gauge_invariant N loop4D8Z4, norm_wilsonLoopObs_le_one N loop4D8Z4⟩
  classical
  simp only [ClosedLoopZ4.links, loop4D8Z4, pathLinksZ4, Finset.mem_insert, Finset.notMem_empty, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end
end EverythingIsALie.LatticeGauge.SUND4OSBulk
