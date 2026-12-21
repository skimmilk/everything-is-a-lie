/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.SUN.D4BulkLocalLimit
import EverythingIsALie.LatticeGauge.SUN.D4BulkPositivity

/-!
# Coupled 4D `SU(N)` Bulk Plaquette Correlators: Convergence, Connected Decay & Variance Positivity

Proves infinite-volume bulk convergence, exact translation and hypercubic invariance, infinite-volume
exponential connected correlation decay, and strict infinite-volume variance positivity for 1-point
and 2-point plaquette observables in coupled 4D pure `SU(N)` Yang–Mills lattice gauge theory for all
`N ≥ 2` (including pure `SU(3)` Yang–Mills, the QCD gauge group):

1. **Ambient Plaquette Observable & Correlators:** Locally gauge-invariant `plaqObsZ4 N p U = Re Tr(U_p) / N`
   (`|plaqObsZ4| ≤ 1`), finite-volume `plaqExpectBulkSUN`, `twoPlaqExpectBulkSUN`, `connPlaqCorrBulkSUN`,
   exact finite-volume `ℤ⁴` translation invariance, hypercubic axis-permutation invariance on centered
   cubes `[-n, n]⁴`, and exact ambient polymer-ratio representations.
2. **Exhaustion-Independent Bulk Limits & Connected Decay:** Throughout `SUND4Gap.InGapWindow β`
   (`0 < β` and `84 · 2²⁰ · e³ · (e^{2β} - 1) ≤ 1`, numerically `0 < β ≤ 2.8 × 10⁻¹⁰`, strictly
   containing `SUND4Bulk.InBulkWindow β` where `2⁴⁵ · e⁵ · (e^{2β} - 1) < 1`), arbitrary-exhaustion
   limits converge to `plaqExpectInfSUN N β` (independent of exhaustion and plaquette `p`),
   `twoPlaqExpectInfSUN`, and `connPlaqCorrInfSUN`, with exact bulk `ℤ⁴` translation invariance and
   `N`-uniform exponential decay `|connPlaqCorrInfSUN N p₁ p₂ β| ≤ C · exp(-m · d)` in both `plaqDistZ4`
   and `timeDistZ4` (`m = suNMassGapLowerBound β = 1`, `C = suNGapPrefactor β = 27 · 2⁴⁹ · e⁹ ≈ 1.2 × 10²⁰`).
3. **Strict Infinite-Volume Variance Positivity:** Throughout the explicit nonempty window
   `InVarPosWindow N β` (`0 < β` and `16 · N² · 2⁴⁵ · e⁵ · (e^{2β} - 1) ≤ 1`),
   `1 / (4 · N²) ≤ connPlaqCorrInfSUN N p p β` and `0 < connPlaqCorrInfSUN N p p β` for all `N ≥ 2`.
-/

namespace EverythingIsALie.LatticeGauge.SUND4OSBulk
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SUND4 EverythingIsALie.LatticeGauge.SUNTemporal
open EverythingIsALie.LatticeGauge.PolymerCluster EverythingIsALie.LatticeGauge.Z2D4 Filter Topology MeasureTheory
open EverythingIsALie.LatticeGauge.SUND4Coupled EverythingIsALie.LatticeGauge.SUND4Bulk
open EverythingIsALie.LatticeGauge.SU2D4Bulk
  (BoxZ4 centeredBox shiftSiteZ4 embedSiteZ4 embedPlaqZ4 embedPlaqZ4_snd boxPlaqsZ4 mem_boxPlaqsZ4_iff
   boxPolymersSU2 plaqSetEdgesZ4 plaqTouchingPolymersSU2 incompatSU2Z4_refl incompatSU2Z4_symm aSU2 bSU2
   bdryClustersZ4 mem_bdryClustersZ4_iff forbiddenPolymersZ4 mem_forbiddenPolymersZ4_iff
   forbiddenPolymersZ4_subset IsBoxExhaustion)
open EverythingIsALie.LatticeGauge.Z2D4Thermo (SiteZ4 LinkZ4 DirPair4 PlaqZ4 stepZ4 plaqEdgesZ4 card_plaqEdgesZ4)
noncomputable section

/-! ### 1. Ambient Plaquette Observable, Metrics & Finite-Volume Correlators -/

/-- Locally gauge-invariant real-valued ambient plaquette observable `Re Tr(U_p) / N`. -/
def plaqObsZ4 (N : ℕ) (p : PlaqZ4) (U : LinkZ4 → CompactSU N) : ℝ := suNReTr N (plaqHolSUNZ4 U p) / (N : ℝ)
theorem abs_plaqObsZ4_le_one (N : ℕ) (p : PlaqZ4) (U : LinkZ4 → CompactSU N) : |plaqObsZ4 N p U| ≤ 1 := by
  unfold plaqObsZ4; by_cases hN : N = 0; (simp [hN])
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
  rw [abs_div, abs_of_pos hNpos, div_le_one hNpos]; exact abs_suNReTr_le N (plaqHolSUNZ4 U p)
lemma plaqObsZ4_eq_of_eq_on_edges (N : ℕ) (p : PlaqZ4) {U V : LinkZ4 → CompactSU N}
    (h : ∀ e ∈ plaqEdgesZ4 p, U e = V e) : plaqObsZ4 N p U = plaqObsZ4 N p V := by
  unfold plaqObsZ4; rw [plaqHolSUNZ4_eq_of_eq_on_edges h]
lemma plaqObsZ4_extendBoxSUN {N : ℕ} {L : Fin 4 → ℕ} (lo : SiteZ4) (U : Config4D N L) (p : Z2D4.Plaq4D L) :
    plaqObsZ4 N (embedPlaqZ4 lo p) (extendBoxSUN lo U) = SUND4Gap.plaqObs4D N p U := by
  unfold plaqObsZ4 SUND4Gap.plaqObs4D; rw [plaqHolSUNZ4_extendBoxSUN]
theorem plaqObsZ4_gauge_invariant {N : ℕ} {L : Fin 4 → ℕ} {lo : SiteZ4} {p : PlaqZ4}
    (hp : p ∈ boxPlaqsZ4 lo L) (g : GaugeTransform4D N L) (U : Config4D N L) :
    plaqObsZ4 N p (extendBoxSUN lo (gaugeAct4D N g U)) = plaqObsZ4 N p (extendBoxSUN lo U) := by
  rcases Finset.mem_map.mp hp with ⟨p4, _, rfl⟩
  rw [plaqObsZ4_extendBoxSUN, plaqObsZ4_extendBoxSUN, SUND4Gap.plaqObs4D_gauge_invariant]

lemma isLocalPlaqObs_single (N : ℕ) (p : PlaqZ4) : IsLocalPlaqObs N {p} (plaqObsZ4 N p) where
  abs_le_one := abs_plaqObsZ4_le_one N p
  dep _ _ h := plaqObsZ4_eq_of_eq_on_edges N p fun e he => h e (by simpa [plaqSetEdgesZ4] using he)
  cont_ext _ hE := ((suNReTr_continuous N).comp (continuous_plaqHolSUNZ4_extend
    ((by simp [plaqSetEdgesZ4] : plaqEdgesZ4 p ⊆ plaqSetEdgesZ4 {p}).trans hE))).div_const _
  cont_box lo _ := ((suNReTr_continuous N).comp (continuous_plaqHolSUNZ4_extendBoxSUN lo p)).div_const _

lemma isLocalPlaqObs_pair (N : ℕ) (p₁ p₂ : PlaqZ4) :
    IsLocalPlaqObs N {p₁, p₂} (fun U => plaqObsZ4 N p₁ U * plaqObsZ4 N p₂ U) where
  abs_le_one U := by
    rw [abs_mul]; exact (mul_le_mul (abs_plaqObsZ4_le_one N p₁ U) (abs_plaqObsZ4_le_one N p₂ U) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  dep _ _ h := congrArg₂ (· * ·)
    (plaqObsZ4_eq_of_eq_on_edges N p₁ fun e he => h e (Finset.mem_biUnion.mpr ⟨p₁, by simp, he⟩))
    (plaqObsZ4_eq_of_eq_on_edges N p₂ fun e he => h e (Finset.mem_biUnion.mpr ⟨p₂, by simp, he⟩))
  cont_ext _ hE :=
    (((suNReTr_continuous N).comp (continuous_plaqHolSUNZ4_extend ((Finset.subset_biUnion_of_mem plaqEdgesZ4 (by simp)).trans hE))).div_const _).mul
    (((suNReTr_continuous N).comp (continuous_plaqHolSUNZ4_extend ((Finset.subset_biUnion_of_mem plaqEdgesZ4 (by simp)).trans hE))).div_const _)
  cont_box lo _ :=
    (((suNReTr_continuous N).comp (continuous_plaqHolSUNZ4_extendBoxSUN lo p₁)).div_const _).mul
    (((suNReTr_continuous N).comp (continuous_plaqHolSUNZ4_extendBoxSUN lo p₂)).div_const _)

/-- Ambient 4D `ℓ∞` plaquette distance, Euclidean time separation, and `ℤ⁴` translations. -/
def plaqDistZ4 (p₁ p₂ : PlaqZ4) : ℕ := (Finset.univ : Finset (Fin 4)).sup fun ρ => (p₁.2 ρ - p₂.2 ρ).natAbs
def timeDistZ4 (p₁ p₂ : PlaqZ4) : ℕ := (p₁.2 3 - p₂.2 3).natAbs
lemma timeDistZ4_le_plaqDistZ4 (p₁ p₂ : PlaqZ4) : timeDistZ4 p₁ p₂ ≤ plaqDistZ4 p₁ p₂ :=
  Finset.le_sup (f := fun ρ : Fin 4 => (p₁.2 ρ - p₂.2 ρ).natAbs) (Finset.mem_univ (3 : Fin 4))
lemma plaqDistZ4_embedPlaqZ4 {L : Fin 4 → ℕ} (lo : SiteZ4) (q₁ q₂ : Z2D4.Plaq4D L) :
    plaqDistZ4 (embedPlaqZ4 lo q₁) (embedPlaqZ4 lo q₂) = SUND4Gap.plaqDist4D q₁ q₂ := by
  unfold plaqDistZ4 SUND4Gap.plaqDist4D SUND4Gap.natDist
  refine Finset.sup_congr rfl fun ρ _ => ?_; simp only [embedPlaqZ4_snd, embedSiteZ4]; omega
def shiftPlaqZ4 (w : SiteZ4) (p : PlaqZ4) : PlaqZ4 := (p.1, shiftSiteZ4 w p.2)
def shiftBoxZ4 (w : SiteZ4) (B : BoxZ4) : BoxZ4 := ⟨shiftSiteZ4 w B.lo, B.L⟩

/-- Finite-volume 1-point, 2-point, and connected plaquette expectations on `B : BoxZ4`. -/
def plaqExpectBulkSUN (N : ℕ) (B : BoxZ4) (p : PlaqZ4) (β : ℝ) : ℝ := obsExpectBulkSUN N B {p} (plaqObsZ4 N p) β
def twoPlaqExpectBulkSUN (N : ℕ) (B : BoxZ4) (p₁ p₂ : PlaqZ4) (β : ℝ) : ℝ :=
  obsExpectBulkSUN N B {p₁, p₂} (fun U => plaqObsZ4 N p₁ U * plaqObsZ4 N p₂ U) β
def connPlaqCorrBulkSUN (N : ℕ) (B : BoxZ4) (p₁ p₂ : PlaqZ4) (β : ℝ) : ℝ :=
  twoPlaqExpectBulkSUN N B p₁ p₂ β - plaqExpectBulkSUN N B p₁ β * plaqExpectBulkSUN N B p₂ β

/-- Exact ambient boundary-cluster / polymer-ratio representations for 1-point and 2-point expectations. -/
theorem plaqExpectBulkSUN_eq_polymer_sum (N : ℕ) {B : BoxZ4} {p : PlaqZ4} (hp : p ∈ boxPlaqsZ4 B.lo B.L) (β : ℝ) :
    ((plaqExpectBulkSUN N B p β : ℝ) : ℂ) =
      ∑ C₀ ∈ bdryClustersZ4 (boxPlaqsZ4 B.lo B.L) (plaqEdgesZ4 p),
        (obsClusterIntSUNZ4 N (plaqEdgesZ4 p) (plaqObsZ4 N p) β C₀ : ℂ) * polyRatioZ4 N B (plaqEdgesZ4 p) C₀ β := by
  simpa [plaqExpectBulkSUN, plaqSetEdgesZ4] using obsExpectBulkSUN_eq_polymer_sum (B := B) (isLocalPlaqObs_single N p) (Finset.singleton_subset_iff.mpr hp) β
theorem twoPlaqExpectBulkSUN_eq_polymer_sum (N : ℕ) {B : BoxZ4} {p₁ p₂ : PlaqZ4}
    (hp₁ : p₁ ∈ boxPlaqsZ4 B.lo B.L) (hp₂ : p₂ ∈ boxPlaqsZ4 B.lo B.L) (β : ℝ) :
    ((twoPlaqExpectBulkSUN N B p₁ p₂ β : ℝ) : ℂ) =
      ∑ C₀ ∈ bdryClustersZ4 (boxPlaqsZ4 B.lo B.L) (plaqSetEdgesZ4 {p₁, p₂}),
        (obsClusterIntSUNZ4 N (plaqSetEdgesZ4 {p₁, p₂}) (fun U => plaqObsZ4 N p₁ U * plaqObsZ4 N p₂ U) β C₀ : ℂ) *
          polyRatioZ4 N B (plaqSetEdgesZ4 {p₁, p₂}) C₀ β :=
  obsExpectBulkSUN_eq_polymer_sum (B := B) (isLocalPlaqObs_pair N p₁ p₂)
    (Finset.insert_subset_iff.mpr ⟨hp₁, Finset.singleton_subset_iff.mpr hp₂⟩) β

/-! ### 2. Exact Finite-Volume Translation Invariance, Hypercubic Symmetry & `SUND4Gap` Bridge -/
private lemma shiftPlaqZ4_mem_box_iff (w : SiteZ4) (B : BoxZ4) (p : PlaqZ4) :
    shiftPlaqZ4 w p ∈ boxPlaqsZ4 (shiftBoxZ4 w B).lo (shiftBoxZ4 w B).L ↔ p ∈ boxPlaqsZ4 B.lo B.L := by
  simp only [mem_boxPlaqsZ4_iff, shiftPlaqZ4, shiftBoxZ4, shiftSiteZ4]; constructor <;>
    (rintro ⟨h1, h2, h3, h4⟩; refine ⟨fun ρ => ?_, fun ρ => ?_, ?_, ?_⟩ <;> [have := h1 ρ; have := h2 ρ; skip; skip] <;> omega)
private lemma plaqObsZ4_shift {N : ℕ} {L : Fin 4 → ℕ} (lo w : SiteZ4) (U : Config4D N L) (p : PlaqZ4) :
    plaqObsZ4 N (shiftPlaqZ4 w p) (extendBoxSUN (shiftSiteZ4 w lo) U) = plaqObsZ4 N p (extendBoxSUN lo U) := by
  have hstep : ∀ (v : SiteZ4) (α : Fin 4), stepZ4 (shiftSiteZ4 w v) α = shiftSiteZ4 w (stepZ4 v α) := fun v α =>
    funext fun ρ => by by_cases h : ρ = α <;> simp [stepZ4, shiftSiteZ4, h]; ring
  unfold plaqObsZ4 plaqHolSUNZ4 shiftPlaqZ4; dsimp only
  rw [hstep, hstep, extendBoxSUN_shift lo w U (p.1.1.1, p.2), extendBoxSUN_shift lo w U (p.1.1.2, stepZ4 p.2 p.1.1.1),
    extendBoxSUN_shift lo w U (p.1.1.1, stepZ4 p.2 p.1.1.2), extendBoxSUN_shift lo w U (p.1.1.2, p.2)]
private lemma obsExpectBulkSUN_of_subset {N : ℕ} {B : BoxZ4} {P : Finset PlaqZ4} {F : (LinkZ4 → CompactSU N) → ℝ}
    (hP : P ⊆ boxPlaqsZ4 B.lo B.L) (β : ℝ) :
    obsExpectBulkSUN N B P F β = (∫ U, F (extendBoxSUN B.lo U) * boltzmann4D N β U ∂(μConfig4D N B.L)) / SUND4Coupled.partitionFn4D N B.L β := by
  unfold obsExpectBulkSUN; rw [if_pos hP]
private lemma obsExpectBulkSUN_of_not_subset {N : ℕ} {B : BoxZ4} {P : Finset PlaqZ4} {F : (LinkZ4 → CompactSU N) → ℝ}
    (hP : ¬ P ⊆ boxPlaqsZ4 B.lo B.L) (β : ℝ) : obsExpectBulkSUN N B P F β = 0 := by
  unfold obsExpectBulkSUN; rw [if_neg hP]
private lemma obsExpectBulkSUN_shift {N : ℕ} (B : BoxZ4) (w : SiteZ4) {P P' : Finset PlaqZ4}
    {F F' : (LinkZ4 → CompactSU N) → ℝ}
    (hSub : P' ⊆ boxPlaqsZ4 (shiftBoxZ4 w B).lo (shiftBoxZ4 w B).L ↔ P ⊆ boxPlaqsZ4 B.lo B.L)
    (hF : ∀ U : Config4D N B.L, F' (extendBoxSUN (shiftSiteZ4 w B.lo) U) = F (extendBoxSUN B.lo U)) (β : ℝ) :
    obsExpectBulkSUN N (shiftBoxZ4 w B) P' F' β = obsExpectBulkSUN N B P F β := by
  by_cases hP : P ⊆ boxPlaqsZ4 B.lo B.L
  · rw [obsExpectBulkSUN_of_subset (hSub.mpr hP), obsExpectBulkSUN_of_subset hP]; dsimp only [shiftBoxZ4]; simp_rw [hF]; rfl
  · rw [obsExpectBulkSUN_of_not_subset (fun h => hP (hSub.mp h)), obsExpectBulkSUN_of_not_subset hP]
theorem plaqExpectBulkSUN_translate (N : ℕ) (B : BoxZ4) (w : SiteZ4) (p : PlaqZ4) (β : ℝ) :
    plaqExpectBulkSUN N (shiftBoxZ4 w B) (shiftPlaqZ4 w p) β = plaqExpectBulkSUN N B p β :=
  obsExpectBulkSUN_shift B w (by simp only [Finset.singleton_subset_iff, shiftPlaqZ4_mem_box_iff]) (fun U => plaqObsZ4_shift B.lo w U p) β
theorem twoPlaqExpectBulkSUN_translate (N : ℕ) (B : BoxZ4) (w : SiteZ4) (p₁ p₂ : PlaqZ4) (β : ℝ) :
    twoPlaqExpectBulkSUN N (shiftBoxZ4 w B) (shiftPlaqZ4 w p₁) (shiftPlaqZ4 w p₂) β = twoPlaqExpectBulkSUN N B p₁ p₂ β :=
  obsExpectBulkSUN_shift B w (by simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, shiftPlaqZ4_mem_box_iff])
    (fun U => by rw [plaqObsZ4_shift, plaqObsZ4_shift]) β
theorem connPlaqCorrBulkSUN_translate (N : ℕ) (B : BoxZ4) (w : SiteZ4) (p₁ p₂ : PlaqZ4) (β : ℝ) :
    connPlaqCorrBulkSUN N (shiftBoxZ4 w B) (shiftPlaqZ4 w p₁) (shiftPlaqZ4 w p₂) β = connPlaqCorrBulkSUN N B p₁ p₂ β := by
  unfold connPlaqCorrBulkSUN; rw [twoPlaqExpectBulkSUN_translate, plaqExpectBulkSUN_translate, plaqExpectBulkSUN_translate]

private def refPlaq01 : PlaqZ4 := (⟨(0, 1), by decide⟩, 0)

private lemma exists_perm_fin4_pair (d : DirPair4) : ∃ σ : Equiv.Perm (Fin 4), σ 0 = d.1.1 ∧ σ 1 = d.1.2 := by
  rcases d with ⟨⟨μ, ν⟩, hlt⟩; fin_cases μ <;> fin_cases ν <;> simp at hlt <;> dsimp only
  · exact ⟨Equiv.refl _, rfl, rfl⟩
  · exact ⟨Equiv.swap 1 2, by decide, by decide⟩
  · exact ⟨Equiv.swap 1 3, by decide, by decide⟩
  · exact ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 1), by decide, by decide⟩
  · exact ⟨(Equiv.swap 1 3).trans (Equiv.swap 0 1), by decide, by decide⟩
  · exact ⟨(Equiv.swap 0 2).trans (Equiv.swap 1 3), by decide, by decide⟩

private lemma link4D_ext {L : Fin 4 → ℕ} {e₁ e₂ : Link4D L} (h1 : e₁.1 = e₂.1) (h2 : e₁.2.1 = e₂.2.1) : e₁ = e₂ := by
  rcases e₁ with ⟨a, ⟨v, _⟩⟩; rcases e₂ with ⟨b, ⟨w, _⟩⟩; dsimp at h1 h2; subst h1; subst h2; rfl
private def permSiteCube {n : ℕ} (σ : Equiv.Perm (Fin 4)) (v : Site4D (centeredBox n).L) : Site4D (centeredBox n).L := fun ρ => v (σ.symm ρ)
private lemma permSiteCube_val {n : ℕ} (σ : Equiv.Perm (Fin 4)) (v : Site4D (centeredBox n).L) (α : Fin 4) :
    (permSiteCube σ v (σ α)).1 = (v α).1 := congrArg (fun ρ => (v ρ).1) (σ.symm_apply_apply α)
private lemma permSiteCube_symm_left {n : ℕ} (σ : Equiv.Perm (Fin 4)) (v : Site4D (centeredBox n).L) :
    permSiteCube σ.symm (permSiteCube σ v) = v := funext fun ρ => Fin.ext (by
  change (v (σ.symm (σ ρ))).1 = (v ρ).1; exact congrArg (fun r => (v r).1) (σ.symm_apply_apply ρ))
private def permLinkCube {n : ℕ} (σ : Equiv.Perm (Fin 4)) : Link4D (centeredBox n).L ≃ Link4D (centeredBox n).L where
  toFun e := ⟨σ e.1, ⟨permSiteCube σ e.2.1, by rw [permSiteCube_val]; exact e.2.2⟩⟩
  invFun e := ⟨σ.symm e.1, ⟨permSiteCube σ.symm e.2.1, by
    change (permSiteCube σ.symm e.2.1 (σ.symm e.1)).1 < 2 * n; rw [permSiteCube_val σ.symm e.2.1 e.1]; exact e.2.2⟩⟩
  left_inv := fun ⟨α, ⟨v, _⟩⟩ => link4D_ext (σ.symm_apply_apply α) (permSiteCube_symm_left σ v)
  right_inv := fun ⟨α, ⟨v, _⟩⟩ => link4D_ext (σ.apply_symm_apply α) (permSiteCube_symm_left σ.symm v)
private def permPlaqCube {n : ℕ} (σ : Equiv.Perm (Fin 4)) (p : Z2D4.Plaq4D (centeredBox n).L) : Z2D4.Plaq4D (centeredBox n).L :=
  if h : σ p.1 < σ p.2.1 then
    ⟨σ p.1, σ p.2.1, ⟨permSiteCube σ p.2.2.1, h, by rw [permSiteCube_val]; exact p.2.2.2.2.1, by rw [permSiteCube_val]; exact p.2.2.2.2.2⟩⟩
  else
    ⟨σ p.2.1, σ p.1, ⟨permSiteCube σ p.2.2.1, lt_of_le_of_ne (not_lt.mp h) (σ.injective.ne (ne_of_lt p.2.2.2.1)).symm,
      by rw [permSiteCube_val]; exact p.2.2.2.2.2, by rw [permSiteCube_val]; exact p.2.2.2.2.1⟩⟩
private lemma permPlaqCube_symm_left {n : ℕ} (σ : Equiv.Perm (Fin 4)) (p : Z2D4.Plaq4D (centeredBox n).L) :
    permPlaqCube σ.symm (permPlaqCube σ p) = p := by
  rcases p with ⟨α, β, ⟨v, hlt, hα, hβ⟩⟩; unfold permPlaqCube; dsimp only
  have hv := permSiteCube_symm_left σ v
  have hExt : ∀ {a1 b1 a2 b2 : Fin 4} {v1 v2 : Site4D (centeredBox n).L} {p1 p2},
      a1 = a2 → b1 = b2 → v1 = v2 → (⟨a1, b1, ⟨v1, p1⟩⟩ : Z2D4.Plaq4D (centeredBox n).L) = ⟨a2, b2, ⟨v2, p2⟩⟩ := by
    rintro _ _ _ _ _ _ _ _ rfl rfl rfl; rfl
  by_cases h1 : σ α < σ β
  · rw [dif_pos h1]; dsimp only; rw [dif_pos (by simpa only [Equiv.symm_apply_apply] using hlt)]
    exact hExt (σ.symm_apply_apply α) (σ.symm_apply_apply β) hv
  · rw [dif_neg h1]; dsimp only; rw [dif_neg (by simpa only [Equiv.symm_apply_apply] using not_lt_of_gt hlt)]
    exact hExt (σ.symm_apply_apply α) (σ.symm_apply_apply β) hv
private def permPlaqCubeEquiv {n : ℕ} (σ : Equiv.Perm (Fin 4)) : Z2D4.Plaq4D (centeredBox n).L ≃ Z2D4.Plaq4D (centeredBox n).L :=
  ⟨permPlaqCube σ, permPlaqCube σ.symm, permPlaqCube_symm_left σ, permPlaqCube_symm_left σ.symm⟩
private lemma permSiteCube_step {n : ℕ} (σ : Equiv.Perm (Fin 4)) (v : Site4D (centeredBox n).L) (α : Fin 4)
    (h : (v α).1 < (centeredBox n).L α) :
    permSiteCube σ (stepSite v α h) = stepSite (permSiteCube σ v) (σ α) (by rw [permSiteCube_val]; exact h) := by
  funext ρ; apply Fin.ext; by_cases hρ : ρ = σ α
  · subst hρ; rw [permSiteCube_val σ (stepSite v α h) α, stepSite, stepSite, Function.update_self, Function.update_self]; dsimp; rw [permSiteCube_val]
  · have hne : σ.symm ρ ≠ α := fun heq => hρ (by rw [← heq, σ.apply_symm_apply])
    simp only [permSiteCube, stepSite, Function.update_of_ne hne, Function.update_of_ne hρ]
private lemma suNReTr_plaq_permCube {N n : ℕ} (σ : Equiv.Perm (Fin 4)) (U : Config4D N (centeredBox n).L)
    (p : Z2D4.Plaq4D (centeredBox n).L) :
    suNReTr N (plaqHol4D N (fun e => U (permLinkCube σ e)) p) = suNReTr N (plaqHol4D N U (permPlaqCube σ p)) := by
  rcases p with ⟨α, β, ⟨v, hlt, hα, hβ⟩⟩; unfold permPlaqCube; dsimp only
  have hα' : (permSiteCube σ v (σ α)).1 < (centeredBox n).L (σ α) := by rw [permSiteCube_val]; exact hα
  have hβ' : (permSiteCube σ v (σ β)).1 < (centeredBox n).L (σ β) := by rw [permSiteCube_val]; exact hβ
  have hE1 : permLinkCube σ (SU2D4Coupled.plaqEdge1 ⟨α, β, ⟨v, hlt, hα, hβ⟩⟩) = ⟨σ α, ⟨permSiteCube σ v, hα'⟩⟩ := rfl
  have hE2 : permLinkCube σ (SU2D4Coupled.plaqEdge2 ⟨α, β, ⟨v, hlt, hα, hβ⟩⟩) =
      ⟨σ β, ⟨stepSite (permSiteCube σ v) (σ α) hα', by simpa [stepSite, (σ.injective.ne (ne_of_lt hlt)).symm] using hβ'⟩⟩ :=
    Sigma.ext rfl (heq_of_eq (Subtype.ext (permSiteCube_step σ v α hα)))
  have hE3 : permLinkCube σ (SU2D4Coupled.plaqEdge3 ⟨α, β, ⟨v, hlt, hα, hβ⟩⟩) =
      ⟨σ α, ⟨stepSite (permSiteCube σ v) (σ β) hβ', by simpa [stepSite, σ.injective.ne (ne_of_lt hlt)] using hα'⟩⟩ :=
    Sigma.ext rfl (heq_of_eq (Subtype.ext (permSiteCube_step σ v β hβ)))
  have hE4 : permLinkCube σ (SU2D4Coupled.plaqEdge4 ⟨α, β, ⟨v, hlt, hα, hβ⟩⟩) = ⟨σ β, ⟨permSiteCube σ v, hβ'⟩⟩ := rfl
  split_ifs with h
  · dsimp only [plaqHol4D]; rw [hE1, hE2, hE3, hE4]
    have hR1 : SU2D4Coupled.plaqEdge1 ⟨σ α, σ β, ⟨permSiteCube σ v, h, hα', hβ'⟩⟩ = ⟨σ α, ⟨permSiteCube σ v, hα'⟩⟩ := rfl
    have hR2 : SU2D4Coupled.plaqEdge2 ⟨σ α, σ β, ⟨permSiteCube σ v, h, hα', hβ'⟩⟩ =
        ⟨σ β, ⟨stepSite (permSiteCube σ v) (σ α) hα', by simpa [stepSite, (σ.injective.ne (ne_of_lt hlt)).symm] using hβ'⟩⟩ := rfl
    have hR3 : SU2D4Coupled.plaqEdge3 ⟨σ α, σ β, ⟨permSiteCube σ v, h, hα', hβ'⟩⟩ =
        ⟨σ α, ⟨stepSite (permSiteCube σ v) (σ β) hβ', by simpa [stepSite, σ.injective.ne (ne_of_lt hlt)] using hα'⟩⟩ := rfl
    have hR4 : SU2D4Coupled.plaqEdge4 ⟨σ α, σ β, ⟨permSiteCube σ v, h, hα', hβ'⟩⟩ = ⟨σ β, ⟨permSiteCube σ v, hβ'⟩⟩ := rfl
    rw [hR1, hR2, hR3, hR4]
  · dsimp only [plaqHol4D]; rw [hE1, hE2, hE3, hE4]
    have hgt : σ β < σ α := lt_of_le_of_ne (not_lt.mp h) (σ.injective.ne (ne_of_lt hlt)).symm
    have hR1 : SU2D4Coupled.plaqEdge1 ⟨σ β, σ α, ⟨permSiteCube σ v, hgt, hβ', hα'⟩⟩ = ⟨σ β, ⟨permSiteCube σ v, hβ'⟩⟩ := rfl
    have hR2 : SU2D4Coupled.plaqEdge2 ⟨σ β, σ α, ⟨permSiteCube σ v, hgt, hβ', hα'⟩⟩ =
        ⟨σ α, ⟨stepSite (permSiteCube σ v) (σ β) hβ', by simpa [stepSite, σ.injective.ne (ne_of_lt hlt)] using hα'⟩⟩ := rfl
    have hR3 : SU2D4Coupled.plaqEdge3 ⟨σ β, σ α, ⟨permSiteCube σ v, hgt, hβ', hα'⟩⟩ =
        ⟨σ β, ⟨stepSite (permSiteCube σ v) (σ α) hα', by simpa [stepSite, (σ.injective.ne (ne_of_lt hlt)).symm] using hβ'⟩⟩ := rfl
    have hR4 : SU2D4Coupled.plaqEdge4 ⟨σ β, σ α, ⟨permSiteCube σ v, hgt, hβ', hα'⟩⟩ = ⟨σ α, ⟨permSiteCube σ v, hα'⟩⟩ := rfl
    rw [hR1, hR2, hR3, hR4, show ∀ a b c d : CompactSU N, d * c * b⁻¹ * a⁻¹ = (a * b * c⁻¹ * d⁻¹)⁻¹ by intros; group, suNReTr_inv]

private def permConfigCubeEquiv {N n : ℕ} (σ : Equiv.Perm (Fin 4)) : Config4D N (centeredBox n).L ≃ᵐ Config4D N (centeredBox n).L where
  toFun U e := U (permLinkCube σ e); invFun U e := U ((permLinkCube σ).symm e)
  left_inv U := funext fun e => by simp
  right_inv U := funext fun e => by simp
  measurable_toFun := measurable_pi_lambda _ fun e => measurable_pi_apply (permLinkCube σ e)
  measurable_invFun := measurable_pi_lambda _ fun e => measurable_pi_apply ((permLinkCube σ).symm e)
private lemma measurePreserving_permConfigCube {N n : ℕ} (σ : Equiv.Perm (Fin 4)) :
    MeasurePreserving (permConfigCubeEquiv (N := N) (n := n) σ) (μConfig4D N (centeredBox n).L) (μConfig4D N (centeredBox n).L) := by
  refine ⟨(permConfigCubeEquiv σ).measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (permConfigCubeEquiv σ).measurable (MeasurableSet.univ_pi hs)]
  have hpre : permConfigCubeEquiv (N := N) (n := n) σ ⁻¹' (Set.univ.pi s) = Set.univ.pi (fun e => s ((permLinkCube σ).symm e)) := by
    ext U; simp only [permConfigCubeEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Set.mem_preimage, Set.mem_univ_pi]
    exact ⟨fun h e => by simpa using h ((permLinkCube σ).symm e), fun h e => by simpa using h (permLinkCube σ e)⟩
  rw [hpre, μConfig4D, Measure.pi_pi]; exact Equiv.prod_comp (permLinkCube σ).symm (fun e => suNHaarMeasure N (s e))
/-- **Exact Hypercubic Axis-Permutation Invariance on Centered Cubes:** for every `n : ℕ` and
every orientation `d : DirPair4`, `plaqExpectBulkSUN N (centeredBox n) (d, 0) β` equals the
reference `(0, 1)`-plaquette expectation at the origin. -/
theorem plaqExpectBulkSUN_centeredBox_dir_eq (N n : ℕ) (d : DirPair4) (β : ℝ) :
    plaqExpectBulkSUN N (centeredBox n) (d, 0) β = plaqExpectBulkSUN N (centeredBox n) refPlaq01 β := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold plaqExpectBulkSUN
    rw [obsExpectBulkSUN_of_not_subset (by simp [Finset.singleton_subset_iff, mem_boxPlaqsZ4_iff, centeredBox]),
      obsExpectBulkSUN_of_not_subset (by simp [Finset.singleton_subset_iff, mem_boxPlaqsZ4_iff, centeredBox, refPlaq01])]
  · obtain ⟨σ, hσ0, hσ1⟩ := exists_perm_fin4_pair d
    let v0 : Site4D (centeredBox n).L := fun _ => ⟨n, by simp [centeredBox]; omega⟩
    let p0 : Z2D4.Plaq4D (centeredBox n).L := ⟨0, 1, ⟨v0, by decide, by simp [v0, centeredBox]; omega, by simp [v0, centeredBox]; omega⟩⟩
    have hv0 : embedSiteZ4 (centeredBox n).lo v0 = 0 := funext fun ρ => by simp [embedSiteZ4, centeredBox, v0]
    have hRef : embedPlaqZ4 (centeredBox n).lo p0 = refPlaq01 := Prod.ext rfl hv0
    have hD : embedPlaqZ4 (centeredBox n).lo (permPlaqCube σ p0) = (d, 0) := by
      have hlt : σ 0 < σ 1 := by rw [hσ0, hσ1]; exact d.2
      unfold permPlaqCube; dsimp only [p0]; rw [dif_pos hlt]
      refine Prod.ext (Subtype.ext (Prod.ext hσ0 hσ1)) (funext fun ρ => ?_)
      change -(n : ℤ) + ((v0 (σ.symm ρ)).1 : ℤ) = 0; simp [v0]
    unfold plaqExpectBulkSUN
    rw [obsExpectBulkSUN_of_subset (Finset.singleton_subset_iff.mpr (hD ▸ Finset.mem_map_of_mem _ (Finset.mem_univ _))),
      obsExpectBulkSUN_of_subset (Finset.singleton_subset_iff.mpr (hRef ▸ Finset.mem_map_of_mem _ (Finset.mem_univ p0)))]
    refine congrArg (· / SUND4Coupled.partitionFn4D N (centeredBox n).L β) ?_; symm
    rw [← (measurePreserving_permConfigCube (N := N) (n := n) σ).integral_comp'
      (g := fun U => plaqObsZ4 N refPlaq01 (extendBoxSUN (centeredBox n).lo U) * boltzmann4D N β U)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_); dsimp only
    have hObs : plaqObsZ4 N refPlaq01 (extendBoxSUN (centeredBox n).lo (permConfigCubeEquiv σ U)) =
        plaqObsZ4 N (d, 0) (extendBoxSUN (centeredBox n).lo U) := by
      rw [← hRef, ← hD, plaqObsZ4_extendBoxSUN, plaqObsZ4_extendBoxSUN, SUND4Gap.plaqObs4D, SUND4Gap.plaqObs4D]
      exact congrArg (· / (N : ℝ)) (suNReTr_plaq_permCube σ U p0)
    have hBoltz : boltzmann4D N β (permConfigCubeEquiv σ U) = boltzmann4D N β U := by
      unfold boltzmann4D linkWeight; simp_rw [show ∀ q, suNReTr N (plaqHol4D N (permConfigCubeEquiv σ U) q) = suNReTr N (plaqHol4D N U (permPlaqCube σ q)) from suNReTr_plaq_permCube σ U]
      exact Equiv.prod_comp (permPlaqCubeEquiv σ) (fun p => Real.exp ((β / (N : ℝ)) * suNReTr N (plaqHol4D N U p)))
    rw [hObs, hBoltz]
lemma connPlaqCorrBulkSUN_embedPlaqZ4 (N : ℕ) (B : BoxZ4) (q₁ q₂ : Z2D4.Plaq4D B.L) (β : ℝ) :
    connPlaqCorrBulkSUN N B (embedPlaqZ4 B.lo q₁) (embedPlaqZ4 B.lo q₂) β = SUND4Gap.connPlaqCorr4D N B.L q₁ q₂ β := by
  have h1 : embedPlaqZ4 B.lo q₁ ∈ boxPlaqsZ4 B.lo B.L := Finset.mem_map_of_mem _ (Finset.mem_univ q₁)
  have h2 : embedPlaqZ4 B.lo q₂ ∈ boxPlaqsZ4 B.lo B.L := Finset.mem_map_of_mem _ (Finset.mem_univ q₂)
  unfold connPlaqCorrBulkSUN twoPlaqExpectBulkSUN plaqExpectBulkSUN SUND4Gap.connPlaqCorr4D SUND4Gap.twoPlaqExpect4D SUND4Gap.plaqExpect4D
  rw [obsExpectBulkSUN_of_subset (Finset.insert_subset_iff.mpr ⟨h1, Finset.singleton_subset_iff.mpr h2⟩),
    obsExpectBulkSUN_of_subset (Finset.singleton_subset_iff.mpr h1), obsExpectBulkSUN_of_subset (Finset.singleton_subset_iff.mpr h2)]
  simp_rw [plaqObsZ4_extendBoxSUN]

/-! ### 3. Exhaustion-Independent Bulk Limits, Translation Invariance & Exponential Decay -/
def plaqExpectInfSUN (N : ℕ) (β : ℝ) : ℝ := obsExpectInfSUN N {refPlaq01} (plaqObsZ4 N refPlaq01) β
def twoPlaqExpectInfSUN (N : ℕ) (p₁ p₂ : PlaqZ4) (β : ℝ) : ℝ :=
  obsExpectInfSUN N {p₁, p₂} (fun U => plaqObsZ4 N p₁ U * plaqObsZ4 N p₂ U) β
def connPlaqCorrInfSUN (N : ℕ) (p₁ p₂ : PlaqZ4) (β : ℝ) : ℝ :=
  twoPlaqExpectInfSUN N p₁ p₂ β - plaqExpectInfSUN N β * plaqExpectInfSUN N β
private lemma isBoxExhaustion_shift (w : SiteZ4) :
    IsBoxExhaustion (fun n => shiftSiteZ4 w (centeredBox n).lo) (fun n => (centeredBox n).L) := by
  refine ⟨fun μ => ?_, fun μ => ?_⟩
  · rw [tendsto_atBot]; intro b; rw [Filter.eventually_atTop]; refine ⟨(w μ - b).toNat, fun n hn => ?_⟩; simp only [shiftSiteZ4, centeredBox]; omega
  · rw [tendsto_atTop]; intro b; rw [Filter.eventually_atTop]; refine ⟨(b - w μ).toNat, fun n hn => ?_⟩; simp only [shiftSiteZ4, centeredBox]; omega
lemma centeredBox_isBoxExhaustion : IsBoxExhaustion (fun n => (centeredBox n).lo) (fun n => (centeredBox n).L) := by
  have h := isBoxExhaustion_shift 0
  have hEq : (fun n => shiftSiteZ4 0 (centeredBox n).lo) = fun n => (centeredBox n).lo := funext fun n => funext fun ρ => by simp [shiftSiteZ4]
  rwa [hEq] at h
/-- **Exhaustion- and Plaquette-Independent Infinite-Volume 1-Point Limit.** -/
theorem tendsto_plaqExpectBulkSUN_arbitrary_exhaustion (N : ℕ) {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ}
    (hExh : IsBoxExhaustion lo L) (p : PlaqZ4) {β : ℝ} (hW : SUND4Gap.InGapWindow β) :
    Tendsto (fun k : ℕ => plaqExpectBulkSUN N ⟨lo k, L k⟩ p β) atTop (nhds (plaqExpectInfSUN N β)) := by
  have hLimP := tendsto_obsExpectBulkSUN_arbitrary_exhaustion hExh (isLocalPlaqObs_single N p) hW.1.le hW.2
  suffices hEq : obsExpectInfSUN N {p} (plaqObsZ4 N p) β = plaqExpectInfSUN N β by rw [← hEq]; exact hLimP
  have h1 : obsExpectInfSUN N {p} (plaqObsZ4 N p) β = obsExpectInfSUN N {(p.1, 0)} (plaqObsZ4 N (p.1, 0)) β := by
    have hSh := tendsto_obsExpectBulkSUN_arbitrary_exhaustion (isBoxExhaustion_shift p.2) (isLocalPlaqObs_single N p) hW.1.le hW.2
    have hFun : (fun n : ℕ => obsExpectBulkSUN N ⟨shiftSiteZ4 p.2 (centeredBox n).lo, (centeredBox n).L⟩ {p} (plaqObsZ4 N p) β) =
        fun n : ℕ => obsExpectBulkSUN N (centeredBox n) {(p.1, 0)} (plaqObsZ4 N (p.1, 0)) β := funext fun n => by
      have hp : shiftPlaqZ4 p.2 (p.1, 0) = p := Prod.ext rfl (funext fun ρ => by change (0 : ℤ) + p.2 ρ = p.2 ρ; ring)
      have hT := plaqExpectBulkSUN_translate N (centeredBox n) p.2 (p.1, 0) β; rw [hp] at hT; exact hT
    rw [hFun] at hSh; exact tendsto_nhds_unique hSh (tendsto_obsExpectBulkSUN_centeredBox (isLocalPlaqObs_single N (p.1, 0)) hW.1.le hW.2)
  have h2 : obsExpectInfSUN N {(p.1, 0)} (plaqObsZ4 N (p.1, 0)) β = plaqExpectInfSUN N β := by
    have hC := tendsto_obsExpectBulkSUN_centeredBox (isLocalPlaqObs_single N (p.1, 0)) hW.1.le hW.2
    have hFun : (fun n : ℕ => obsExpectBulkSUN N (centeredBox n) {(p.1, 0)} (plaqObsZ4 N (p.1, 0)) β) =
        fun n : ℕ => obsExpectBulkSUN N (centeredBox n) {refPlaq01} (plaqObsZ4 N refPlaq01) β := funext fun n => plaqExpectBulkSUN_centeredBox_dir_eq N n p.1 β
    rw [hFun] at hC; exact tendsto_nhds_unique hC (tendsto_obsExpectBulkSUN_centeredBox (isLocalPlaqObs_single N refPlaq01) hW.1.le hW.2)
  exact h1.trans h2
/-- **Exhaustion-Independent Infinite-Volume 2-Point & Connected Correlator Limits.** -/
theorem tendsto_twoPlaqExpectBulkSUN_arbitrary_exhaustion (N : ℕ) {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ}
    (hExh : IsBoxExhaustion lo L) (p₁ p₂ : PlaqZ4) {β : ℝ} (hW : SUND4Gap.InGapWindow β) :
    Tendsto (fun k : ℕ => twoPlaqExpectBulkSUN N ⟨lo k, L k⟩ p₁ p₂ β) atTop (nhds (twoPlaqExpectInfSUN N p₁ p₂ β)) :=
  tendsto_obsExpectBulkSUN_arbitrary_exhaustion hExh (isLocalPlaqObs_pair N p₁ p₂) hW.1.le hW.2
theorem tendsto_connPlaqCorrBulkSUN_arbitrary_exhaustion (N : ℕ) {lo : ℕ → SiteZ4} {L : ℕ → Fin 4 → ℕ}
    (hExh : IsBoxExhaustion lo L) (p₁ p₂ : PlaqZ4) {β : ℝ} (hW : SUND4Gap.InGapWindow β) :
    Tendsto (fun k : ℕ => connPlaqCorrBulkSUN N ⟨lo k, L k⟩ p₁ p₂ β) atTop (nhds (connPlaqCorrInfSUN N p₁ p₂ β)) :=
  (tendsto_twoPlaqExpectBulkSUN_arbitrary_exhaustion N hExh p₁ p₂ hW).sub
    ((tendsto_plaqExpectBulkSUN_arbitrary_exhaustion N hExh p₁ hW).mul (tendsto_plaqExpectBulkSUN_arbitrary_exhaustion N hExh p₂ hW))
theorem twoPlaqExpectInfSUN_symm (N : ℕ) (p₁ p₂ : PlaqZ4) {β : ℝ} (hW : SUND4Gap.InGapWindow β) :
    twoPlaqExpectInfSUN N p₁ p₂ β = twoPlaqExpectInfSUN N p₂ p₁ β := by
  have h1 := tendsto_twoPlaqExpectBulkSUN_arbitrary_exhaustion N centeredBox_isBoxExhaustion p₁ p₂ hW
  have h2 := tendsto_twoPlaqExpectBulkSUN_arbitrary_exhaustion N centeredBox_isBoxExhaustion p₂ p₁ hW
  have hEq : (fun n => twoPlaqExpectBulkSUN N (centeredBox n) p₁ p₂ β) = fun n => twoPlaqExpectBulkSUN N (centeredBox n) p₂ p₁ β :=
    funext fun n => by classical unfold twoPlaqExpectBulkSUN obsExpectBulkSUN; rw [Finset.pair_comm]; simp_rw [mul_comm (plaqObsZ4 N p₁ _)]
  rw [hEq] at h1; exact tendsto_nhds_unique h1 h2
theorem connPlaqCorrInfSUN_symm (N : ℕ) (p₁ p₂ : PlaqZ4) {β : ℝ} (hW : SUND4Gap.InGapWindow β) :
    connPlaqCorrInfSUN N p₁ p₂ β = connPlaqCorrInfSUN N p₂ p₁ β := by
  unfold connPlaqCorrInfSUN; rw [twoPlaqExpectInfSUN_symm N p₁ p₂ hW]
/-- **Exact Bulk `ℤ⁴` Translation Invariance** of infinite-volume 2-point and connected correlators. -/
theorem twoPlaqExpectInfSUN_translate (N : ℕ) (w : SiteZ4) (p₁ p₂ : PlaqZ4) {β : ℝ} (hW : SUND4Gap.InGapWindow β) :
    twoPlaqExpectInfSUN N (shiftPlaqZ4 w p₁) (shiftPlaqZ4 w p₂) β = twoPlaqExpectInfSUN N p₁ p₂ β := by
  have hSh := tendsto_twoPlaqExpectBulkSUN_arbitrary_exhaustion N (isBoxExhaustion_shift w) (shiftPlaqZ4 w p₁) (shiftPlaqZ4 w p₂) hW
  have hFun : (fun n => twoPlaqExpectBulkSUN N ⟨shiftSiteZ4 w (centeredBox n).lo, (centeredBox n).L⟩ (shiftPlaqZ4 w p₁) (shiftPlaqZ4 w p₂) β) =
      fun n => twoPlaqExpectBulkSUN N (centeredBox n) p₁ p₂ β := funext fun n => twoPlaqExpectBulkSUN_translate N (centeredBox n) w p₁ p₂ β
  rw [hFun] at hSh; exact tendsto_nhds_unique hSh (tendsto_twoPlaqExpectBulkSUN_arbitrary_exhaustion N centeredBox_isBoxExhaustion p₁ p₂ hW)
theorem connPlaqCorrInfSUN_translate (N : ℕ) (w : SiteZ4) (p₁ p₂ : PlaqZ4) {β : ℝ} (hW : SUND4Gap.InGapWindow β) :
    connPlaqCorrInfSUN N (shiftPlaqZ4 w p₁) (shiftPlaqZ4 w p₂) β = connPlaqCorrInfSUN N p₁ p₂ β := by
  unfold connPlaqCorrInfSUN; rw [twoPlaqExpectInfSUN_translate N w p₁ p₂ hW]
/-- **Infinite-Volume Exponential Connected Correlation Decay** in 4D `ℓ∞` distance `plaqDistZ4`
(`suNMassGapLowerBound β = 1`, `suNGapPrefactor β = 27 · 2⁴⁹ · e⁹ ≈ 1.2 × 10²⁰`, uniform in `N`). -/
theorem connPlaqCorrInfSUN_exp_decay (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (p₁ p₂ : PlaqZ4) :
    |connPlaqCorrInfSUN N p₁ p₂ β| ≤
      SUND4Gap.suNGapPrefactor β * Real.exp (-SUND4Gap.suNMassGapLowerBound β * (plaqDistZ4 p₁ p₂ : ℝ)) := by
  obtain ⟨K, hK⟩ := centeredBox_plaqSetHasMargin {p₁, p₂} 0
  refine le_of_tendsto (tendsto_connPlaqCorrBulkSUN_arbitrary_exhaustion N centeredBox_isBoxExhaustion p₁ p₂ hW).abs
    (Filter.eventually_atTop.mpr ⟨K, fun n hn => ?_⟩)
  have hSub := plaqSet_subset_boxPlaqs_of_margin (hK n hn)
  rcases Finset.mem_map.mp (hSub (by simp : p₁ ∈ ({p₁, p₂} : Finset PlaqZ4))) with ⟨q₁, _, hq₁⟩
  rcases Finset.mem_map.mp (hSub (by simp : p₂ ∈ ({p₁, p₂} : Finset PlaqZ4))) with ⟨q₂, _, hq₂⟩
  rw [← hq₁, ← hq₂, connPlaqCorrBulkSUN_embedPlaqZ4, plaqDistZ4_embedPlaqZ4]
  exact SUND4Gap.connPlaqCorr4D_uniform_exp_decay N hW (centeredBox n).L q₁ q₂
/-- **Infinite-Volume Euclidean-Time Exponential Decay** in `timeDistZ4 p₁ p₂`. -/
theorem connPlaqCorrInfSUN_time_exp_decay (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (p₁ p₂ : PlaqZ4) :
    |connPlaqCorrInfSUN N p₁ p₂ β| ≤
      SUND4Gap.suNGapPrefactor β * Real.exp (-SUND4Gap.suNMassGapLowerBound β * (timeDistZ4 p₁ p₂ : ℝ)) :=
  (connPlaqCorrInfSUN_exp_decay N hW p₁ p₂).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
    have hle : (timeDistZ4 p₁ p₂ : ℝ) ≤ (plaqDistZ4 p₁ p₂ : ℝ) := by exact_mod_cast timeDistZ4_le_plaqDistZ4 p₁ p₂
    have hm := SUND4Gap.suNMassGapLowerBound_pos β; nlinarith)) (SUND4Gap.suNGapPrefactor_pos β).le)

/-! ### 4. Strict Infinite-Volume Variance Positivity for All `N ≥ 2` -/
/-- Explicit per-`N` strong-coupling window guaranteeing strict infinite-volume variance positivity
`1 / (4 N²) ≤ connPlaqCorrInfSUN N p p β`: `0 < β` and `16 · N² · 2⁴⁵ · e⁵ · (e^{2β} - 1) ≤ 1`. -/
def InVarPosWindow (N : ℕ) (β : ℝ) : Prop := 0 < β ∧ 16 * (N : ℝ) ^ 2 * suNBulkDecayBase β ≤ 1
lemma inBulkWindow_of_varPosWindow {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hV : InVarPosWindow N β) : InBulkWindow β := by
  have he2β : 0 < Real.exp (2 * β) - 1 := by linarith [Real.one_lt_exp_iff.mpr (by linarith [hV.1] : (0 : ℝ) < 2 * β)]
  have hpos : 0 < suNBulkDecayBase β := mul_pos (by positivity) he2β
  have h2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN2 : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  exact ⟨hV.1, by nlinarith [hV.2]⟩
lemma inGapWindow_of_varPosWindow {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hV : InVarPosWindow N β) : SUND4Gap.InGapWindow β :=
  ⟨hV.1, kp_small3_of_bulkWindow (inBulkWindow_of_varPosWindow hN hV)⟩

theorem varPosWindow_nonempty {N : ℕ} (hN : 2 ≤ N) :
    ∃ β₀ : ℝ, InVarPosWindow N β₀ ∧ SUND4Gap.InGapWindow β₀ ∧ InBulkWindow β₀ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let c : ℝ := 16 * (N : ℝ) ^ 2 * (2 : ℝ) ^ 45 * Real.exp 5
  have hc : 0 < c := by positivity
  let β₀ : ℝ := Real.log (1 + (2 * c)⁻¹) / 2
  have hβ0 : 0 < β₀ := div_pos (Real.log_pos (by linarith [inv_pos.mpr (by linarith : 0 < 2 * c)])) (by norm_num)
  have hexp : Real.exp (2 * β₀) - 1 = (2 * c)⁻¹ := by
    rw [show 2 * β₀ = Real.log (1 + (2 * c)⁻¹) by ring, Real.exp_log (by positivity)]; ring
  have hq : 16 * (N : ℝ) ^ 2 * suNBulkDecayBase β₀ = 1 / 2 := by
    unfold suNBulkDecayBase; rw [hexp]; change 16 * (N : ℝ) ^ 2 * ((2 : ℝ) ^ 45 * Real.exp 5 * (2 * c)⁻¹) = 1 / 2
    have hmul : 16 * (N : ℝ) ^ 2 * ((2 : ℝ) ^ 45 * Real.exp 5 * (2 * c)⁻¹) = c * (2 * c)⁻¹ := by dsimp [c]; ring
    rw [hmul]; field_simp [hc.ne']
  have hV : InVarPosWindow N β₀ := ⟨hβ0, by rw [hq]; norm_num⟩
  exact ⟨β₀, hV, inGapWindow_of_varPosWindow hN hV, inBulkWindow_of_varPosWindow hN hV⟩

private lemma integral_plaqHolSUNZ4_single (N : ℕ) (p : PlaqZ4) (g : CompactSU N → ℝ) (hg : Continuous g) :
    ∫ u : { e : LinkZ4 // e ∈ plaqEdgesZ4 p } → CompactSU N, g (plaqHolSUNZ4 (extendByOneSUN u) p)
      ∂(Measure.pi fun _ => suNHaarMeasure N) = ∫ W, g W ∂(suNHaarMeasure N) := by
  classical
  let e₀ : { e : LinkZ4 // e ∈ plaqEdgesZ4 p } := ⟨(p.1.1.1, p.2), by simp [plaqEdgesZ4]⟩
  let q0 : { e : LinkZ4 // e ∈ plaqEdgesZ4 p } → Prop := fun x => x = e₀
  have hne2 : (p.1.1.2, stepZ4 p.2 p.1.1.1) ≠ e₀.1 := fun h => ne_of_lt p.1.2 (congrArg Prod.fst h).symm
  have hne3 : (p.1.1.1, stepZ4 p.2 p.1.1.2) ≠ e₀.1 := fun h => by
    have := congrFun (congrArg Prod.snd h) p.1.1.2; simp [e₀, stepZ4] at this
  have hne4 : (p.1.1.2, p.2) ≠ e₀.1 := fun h => ne_of_lt p.1.2 (congrArg Prod.fst h).symm
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : { e : LinkZ4 // e ∈ plaqEdgesZ4 p } => CompactSU N) q0
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : { e : LinkZ4 // e ∈ plaqEdgesZ4 p } => suNHaarMeasure N) q0
  let μ1 : Measure (Subtype q0 → CompactSU N) := @Measure.pi (Subtype q0) _ (Subtype.fintype q0) _ (fun _ => suNHaarMeasure N)
  let μ2 : Measure ({ i // ¬ q0 i } → CompactSU N) := @Measure.pi { i // ¬ q0 i } _ (Subtype.fintype fun i => ¬ q0 i) _ (fun _ => suNHaarMeasure N)
  let e10 : Subtype q0 := ⟨e₀, rfl⟩
  let e2 : { i // ¬ q0 i } := ⟨⟨(p.1.1.2, stepZ4 p.2 p.1.1.1), by simp [plaqEdgesZ4]⟩, fun h => hne2 (congrArg Subtype.val h)⟩
  let e3 : { i // ¬ q0 i } := ⟨⟨(p.1.1.1, stepZ4 p.2 p.1.1.2), by simp [plaqEdgesZ4]⟩, fun h => hne3 (congrArg Subtype.val h)⟩
  let e4 : { i // ¬ q0 i } := ⟨⟨(p.1.1.2, p.2), by simp [plaqEdgesZ4]⟩, fun h => hne4 (congrArg Subtype.val h)⟩
  have hHol : ∀ z : (Subtype q0 → CompactSU N) × ({ i // ¬ q0 i } → CompactSU N),
      plaqHolSUNZ4 (extendByOneSUN (eSplit.symm z)) p = z.1 e10 * (z.2 e2 * (z.2 e3)⁻¹ * (z.2 e4)⁻¹) := fun z => by
    unfold plaqHolSUNZ4 extendByOneSUN
    rw [dif_pos e₀.2, dif_pos e2.1.2, dif_pos e3.1.2, dif_pos e4.1.2]
    change (eSplit.symm z) e₀ * (eSplit.symm z) e2.1 * ((eSplit.symm z) e3.1)⁻¹ * ((eSplit.symm z) e4.1)⁻¹ = _
    simp only [eSplit, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, e10, q0, dite_true, e2.2, e3.2, e4.2, dite_false, Subtype.coe_eta]; group
  have hInt : Integrable (fun z : (Subtype q0 → CompactSU N) × ({ i // ¬ q0 i } → CompactSU N) =>
      g (z.1 e10 * (z.2 e2 * (z.2 e3)⁻¹ * (z.2 e4)⁻¹))) (μ1.prod μ2) :=
    (hg.comp (((continuous_apply e10).comp continuous_fst).mul
      ((((continuous_apply e2).comp continuous_snd).mul ((continuous_apply e3).comp continuous_snd).inv).mul
        ((continuous_apply e4).comp continuous_snd).inv))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hSingle : ∀ c : CompactSU N, ∫ y : Subtype q0 → CompactSU N, g (y e10 * c) ∂μ1 = ∫ W, g W ∂(suNHaarMeasure N) := fun c => by
    let e1 : CompactSU N ≃ᵐ (Subtype q0 → CompactSU N) :=
      { toFun := fun W _ => W, invFun := fun y => y e10,
        left_inv := fun _ => rfl, right_inv := fun y => funext fun ⟨x, hx⟩ => by cases hx; rfl,
        measurable_toFun := measurable_pi_lambda _ fun _ => measurable_id, measurable_invFun := measurable_pi_apply e10 }
    have hmp1 : MeasurePreserving e1 (suNHaarMeasure N) μ1 := by
      refine ⟨e1.measurable, (@Measure.pi_eq (Subtype q0) _ (Subtype.fintype q0) _ _ _ _ fun s hs => ?_).symm⟩
      rw [Measure.map_apply e1.measurable (MeasurableSet.univ_pi hs),
        show e1 ⁻¹' (Set.univ.pi s) = s e10 from Set.ext fun W =>
          ⟨fun h => h e10 trivial, fun h ⟨x, hx⟩ _ => by cases hx; exact h⟩]
      symm; exact Finset.prod_eq_single e10 (fun ⟨x, hx⟩ _ hne => absurd (Subtype.ext hx) hne)
        (fun h => absurd (@Finset.mem_univ _ (Subtype.fintype q0) e10) h)
    rw [← hmp1.integral_comp' (g := fun y : Subtype q0 → CompactSU N => g (y e10 * c))]
    exact integral_mul_right_eq_self (μ := suNHaarMeasure N) g c
  rw [← hmp.symm.integral_comp' (g := fun u => g (plaqHolSUNZ4 (extendByOneSUN u) p))]
  change ∫ z, g (plaqHolSUNZ4 (extendByOneSUN (eSplit.symm z)) p) ∂(μ1.prod μ2) = _
  rw [integral_congr_ae (Filter.Eventually.of_forall fun z => congrArg g (hHol z))]
  exact (integral_prod_symm _ hInt).trans (by simp_rw [hSingle]; simp [μ2])

private lemma integral_suNReTr_eq_zero {N : ℕ} (hN : 2 ≤ N) : ∫ W : CompactSU N, suNReTr N W ∂(suNHaarMeasure N) = 0 := by
  have hint : ∀ i : Fin N, Integrable (fun W : CompactSU N => (W.1 i i).re) (suNHaarMeasure N) := fun i =>
    (Complex.continuous_re.comp (continuous_suN_entry N i i)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp_rw [suNReTr_eq_sum_diag]; rw [integral_finsetSum _ fun i _ => hint i]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hre := Complex.reCLM.integral_comp_comm ((continuous_suN_entry N i i).integrable_of_hasCompactSupport (μ := suNHaarMeasure N) (HasCompactSupport.of_compactSpace _))
  change ∫ W : CompactSU N, (W.1 i i).re ∂(suNHaarMeasure N) = (∫ W : CompactSU N, W.1 i i ∂(suNHaarMeasure N)).re at hre
  rw [hre, integral_fund_entry_zero hN i i, Complex.zero_re]
private lemma obsClusterIntSUNZ4_empty_eq {N : ℕ} (p : PlaqZ4) (F : (LinkZ4 → CompactSU N) → ℝ) (β : ℝ) :
    obsClusterIntSUNZ4 N (plaqEdgesZ4 p) F β ∅ =
      ∫ u : { e : LinkZ4 // e ∈ plaqEdgesZ4 p } → CompactSU N, F (extendByOneSUN u) ∂(Measure.pi fun _ => suNHaarMeasure N) := by
  have hE : plaqEdgesZ4 p ∪ plaqSetEdgesZ4 ∅ = plaqEdgesZ4 p := by simp [plaqSetEdgesZ4]
  unfold obsClusterIntSUNZ4; simp_rw [Finset.prod_empty, mul_one]; rw [hE]
private lemma re_polyRatioZ4_empty_ge {N : ℕ} (B : BoxZ4) (p : PlaqZ4) {β : ℝ} (hW : InBulkWindow β) :
    3 / 4 ≤ (polyRatioZ4 N B (plaqEdgesZ4 p) ∅ β).re := by
  have hSmall3 := kp_small3_of_bulkWindow hW
  set U := boxPlaqsZ4 B.lo B.L; set B_e := plaqEdgesZ4 p; set Λ := boxPolymersSU2 B.lo B.L
  have hFsub : forbiddenPolymersZ4 Λ B_e ∅ ⊆ plaqTouchingPolymersSU2 Λ p := fun γ hγ => by
    rcases mem_forbiddenPolymersZ4_iff.mp hγ with ⟨hIn, q, hqγ, ⟨e, heB, heq⟩ | ⟨r, hr, _⟩⟩
    · exact Finset.mem_filter.mpr ⟨hIn, q, hqγ, ⟨e, heB, heq⟩⟩
    · exact absurd hr (Finset.notMem_empty _)
  have hSumF : ∑ γ ∈ forbiddenPolymersZ4 Λ B_e ∅, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ) ≤ 1 / 8 := by
    have h1 := ((Finset.sum_le_sum_of_subset_of_nonneg hFsub fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)).trans
      (Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by unfold bSU2; linarith [Nat.cast_nonneg (α := ℝ) γ.plaqs.card])) (norm_nonneg _))).trans
      (sum_plaqTouchingPolymersSUN_le N U p hW.1.le hSmall3)
    have he2β : 0 < Real.exp (2 * β) - 1 := by linarith [Real.one_lt_exp_iff.mpr (by linarith [hW.1] : (0 : ℝ) < 2 * β)]
    have h8 : 8 * (84 * ((2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1))) ≤ suNBulkDecayBase β := by
      unfold suNBulkDecayBase; rw [show (5 : ℝ) = 2 + 3 by norm_num, Real.exp_add]
      have h672 : (672 : ℝ) ≤ (2 : ℝ) ^ 25 * Real.exp 2 := by nlinarith [Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2), show (672 : ℝ) ≤ (2 : ℝ) ^ 25 by norm_num]
      nlinarith [mul_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 20 * Real.exp 3) he2β]
    linarith [hW.2]
  have hDiff : ‖polyRatioZ4 N B B_e ∅ β - 1‖ ≤ 1 / 4 := by
    have h1 : ‖polyRatioZ4 N B B_e ∅ β - 1‖ ≤ Real.exp (∑ γ ∈ forbiddenPolymersZ4 Λ B_e ∅, ‖polymerActivitySUNZ4C N β γ‖ * Real.exp (aSU2 γ)) - 1 :=
      polymerZ_sdiff_ratio_sub_one_le incompatSU2Z4_refl incompatSU2Z4_symm
        (koteckyPreissDecayCond_suN_z4 N U hW.1.le hSmall3).toKoteckyPreissCond (forbiddenPolymersZ4_subset Λ B_e ∅)
    have hExp : Real.exp (1 / 8 : ℝ) ≤ 5 / 4 := by
      have : (7 / 8 : ℝ) ≤ Real.exp (-(1 / 8 : ℝ)) := by linarith [Real.add_one_le_exp (-(1 / 8 : ℝ))]
      have hp : Real.exp (1 / 8 : ℝ) * Real.exp (-(1 / 8 : ℝ)) = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (1 / 8 : ℝ)]
    linarith [h1.trans (sub_le_sub_right (Real.exp_le_exp.mpr hSumF) 1)]
  have := (Complex.abs_re_le_norm (polyRatioZ4 N B B_e ∅ β - 1)).trans hDiff
  simp only [Complex.sub_re, Complex.one_re] at this; linarith [(abs_le.mp this).1]
private lemma finset_sum_zero_add_pos {α : Type*} [DecidableEq α] (S : Finset (Finset α)) (hEmp : ∅ ∈ S) (f : Finset α → ℂ) :
    ∑ C ∈ S, f C = f ∅ + ∑ C ∈ S.filter (fun C => 1 ≤ C.card), f C := by
  rw [← Finset.sum_filter_add_sum_filter_not S (fun C => C.card = 0)]
  have h0 : ∑ C ∈ S.filter (fun C => C.card = 0), f C = f ∅ :=
    Finset.sum_eq_single ∅ (fun C hC hne => absurd (Finset.card_eq_zero.mp (Finset.mem_filter.mp hC).2) hne)
      (fun h => absurd (Finset.mem_filter.mpr ⟨hEmp, Finset.card_empty⟩) h)
  have h1 : S.filter (fun C => ¬ C.card = 0) = S.filter (fun C => 1 ≤ C.card) := by
    ext C; simp only [Finset.mem_filter]; exact and_congr_right fun _ => by omega
  rw [h0, h1]
private lemma obsExpectBulkSUN_single_split {N : ℕ} {B : BoxZ4} {p : PlaqZ4} (hp : p ∈ boxPlaqsZ4 B.lo B.L)
    {F : (LinkZ4 → CompactSU N) → ℝ} (hF : IsLocalPlaqObs N {p} F) {β : ℝ} (hW : InBulkWindow β) :
    ((obsExpectBulkSUN N B {p} F β : ℝ) : ℂ) =
      (obsClusterIntSUNZ4 N (plaqEdgesZ4 p) F β ∅ : ℂ) * polyRatioZ4 N B (plaqEdgesZ4 p) ∅ β +
        ∑ C₀ ∈ (bdryClustersZ4 (boxPlaqsZ4 B.lo B.L) (plaqEdgesZ4 p)).filter (fun S => 1 ≤ S.card),
          (obsClusterIntSUNZ4 N (plaqEdgesZ4 p) F β C₀ : ℂ) * polyRatioZ4 N B (plaqEdgesZ4 p) C₀ β ∧
    ‖∑ C₀ ∈ (bdryClustersZ4 (boxPlaqsZ4 B.lo B.L) (plaqEdgesZ4 p)).filter (fun S => 1 ≤ S.card),
      (obsClusterIntSUNZ4 N (plaqEdgesZ4 p) F β C₀ : ℂ) * polyRatioZ4 N B (plaqEdgesZ4 p) C₀ β‖ ≤ suNBulkDecayBase β := by
  have hPE : plaqSetEdgesZ4 ({p} : Finset PlaqZ4) = plaqEdgesZ4 p := by simp [plaqSetEdgesZ4]
  have hTailEq : 2 * ((2 : ℝ) ^ (6 * (plaqEdgesZ4 p).card) * Real.exp ((plaqEdgesZ4 p).card : ℝ)) *
      ((2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1)) ^ 1 = suNBulkDecayBase β := by
    rw [card_plaqEdgesZ4, pow_one]; unfold suNBulkDecayBase; rw [show (5 : ℝ) = (4 : ℕ) + 1 by norm_num, Real.exp_add]; ring
  have hEmpMem : (∅ : Finset PlaqZ4) ∈ bdryClustersZ4 (boxPlaqsZ4 B.lo B.L) (plaqEdgesZ4 p) :=
    mem_bdryClustersZ4_iff.mpr ⟨Finset.empty_subset _, fun _ h => absurd h (Finset.notMem_empty _)⟩
  refine ⟨?_, ?_⟩
  · have hE := obsExpectBulkSUN_eq_polymer_sum (B := B) hF (Finset.singleton_subset_iff.mpr hp) β
    rw [hPE] at hE; rw [hE]; exact finset_sum_zero_add_pos (bdryClustersZ4 (boxPlaqsZ4 B.lo B.L) (plaqEdgesZ4 p)) hEmpMem _
  · have hT := (norm_sum_le _ _).trans (bdryClustersZ4_obs_tail_sum_le B hF 1 hW.1.le (kp_small3_of_bulkWindow hW))
    rw [hPE, hTailEq] at hT; exact hT
/-- Uniform finite-volume lower bound `1 / (4 N²) ≤ connPlaqCorrBulkSUN N B p p β` on every box
`B` containing `p` in `InVarPosWindow N β` (`N ≥ 2`). -/
theorem connPlaqCorrBulkSUN_diag_ge {N : ℕ} (hN : 2 ≤ N) {B : BoxZ4} {p : PlaqZ4} (hp : p ∈ boxPlaqsZ4 B.lo B.L)
    {β : ℝ} (hV : InVarPosWindow N β) : 1 / (4 * (N : ℝ) ^ 2) ≤ connPlaqCorrBulkSUN N B p p β := by
  have hW := inBulkWindow_of_varPosWindow hN hV; have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set B_e := plaqEdgesZ4 p
  obtain ⟨hS1, hT1⟩ := obsExpectBulkSUN_single_split hp (isLocalPlaqObs_single N p) hW
  have hInt1_0 : obsClusterIntSUNZ4 N B_e (plaqObsZ4 N p) β ∅ = 0 := by
    rw [obsClusterIntSUNZ4_empty_eq]
    have hI := integral_plaqHolSUNZ4_single N p (fun W => suNReTr N W / (N : ℝ)) ((suNReTr_continuous N).div_const _)
    change ∫ u : { e : LinkZ4 // e ∈ plaqEdgesZ4 p } → CompactSU N, suNReTr N (plaqHolSUNZ4 (extendByOneSUN u) p) / (N : ℝ) ∂_ = 0
    rw [hI, integral_div, integral_suNReTr_eq_zero hN, zero_div]
  have hAbs1 : |plaqExpectBulkSUN N B p β| ≤ suNBulkDecayBase β := by
    rw [hInt1_0, Complex.ofReal_zero, zero_mul, zero_add] at hS1
    rw [← Real.norm_eq_abs, ← Complex.norm_real]; change ‖((obsExpectBulkSUN N B {p} (plaqObsZ4 N p) β : ℝ) : ℂ)‖ ≤ _
    rw [hS1]; exact hT1
  obtain ⟨hS2, hT2⟩ := obsExpectBulkSUN_single_split hp (by simpa only [Finset.pair_eq_singleton] using isLocalPlaqObs_pair N p p) hW
  have hInt2_ge : 1 / (2 * (N : ℝ) ^ 2) ≤ obsClusterIntSUNZ4 N B_e (fun U => plaqObsZ4 N p U * plaqObsZ4 N p U) β ∅ := by
    rw [obsClusterIntSUNZ4_empty_eq]
    have hI := integral_plaqHolSUNZ4_single N p (fun W => (suNReTr N W / (N : ℝ)) * (suNReTr N W / (N : ℝ)))
      (((suNReTr_continuous N).div_const _).mul ((suNReTr_continuous N).div_const _))
    change _ ≤ ∫ u : { e : LinkZ4 // e ∈ plaqEdgesZ4 p } → CompactSU N,
      (suNReTr N (plaqHolSUNZ4 (extendByOneSUN u) p) / (N : ℝ)) * (suNReTr N (plaqHolSUNZ4 (extendByOneSUN u) p) / (N : ℝ)) ∂_
    rw [hI]; simp_rw [← sq, div_pow, integral_div]
    calc 1 / (2 * (N : ℝ) ^ 2) = (1 / 2) / (N : ℝ) ^ 2 := by ring
      _ ≤ (∫ W : CompactSU N, (suNReTr N W) ^ 2 ∂(suNHaarMeasure N)) / (N : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (integral_suNReTr_sq_ge_half hN) (sq_nonneg _)
  have hTwoGe : 3 / (8 * (N : ℝ) ^ 2) - suNBulkDecayBase β ≤ twoPlaqExpectBulkSUN N B p p β := by
    have hRe := congrArg Complex.re (show ((twoPlaqExpectBulkSUN N B p p β : ℝ) : ℂ) = _ by
      simpa only [twoPlaqExpectBulkSUN, Finset.pair_eq_singleton] using hS2)
    simp only [Complex.ofReal_re, Complex.add_re, Complex.re_ofReal_mul] at hRe
    have hTailRe := (abs_le.mp ((Complex.abs_re_le_norm _).trans hT2)).1
    have hLead : 3 / (8 * (N : ℝ) ^ 2) ≤ obsClusterIntSUNZ4 N B_e (fun U => plaqObsZ4 N p U * plaqObsZ4 N p U) β ∅ * (polyRatioZ4 N B B_e ∅ β).re :=
      (by ring : 3 / (8 * (N : ℝ) ^ 2) = (1 / (2 * (N : ℝ) ^ 2)) * (3 / 4)).trans_le
        (mul_le_mul hInt2_ge (re_polyRatioZ4_empty_ge B p hW) (by norm_num) (le_trans (by positivity) hInt2_ge))
    linarith
  have hBaseLe : suNBulkDecayBase β ≤ 1 / (16 * (N : ℝ) ^ 2) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (N : ℝ) ^ 2)]; linarith [hV.2]
  have hSq1 : plaqExpectBulkSUN N B p β * plaqExpectBulkSUN N B p β ≤ suNBulkDecayBase β := by
    have h0 : 0 ≤ suNBulkDecayBase β := mul_nonneg (by positivity) (by linarith [Real.one_le_exp (by linarith [hV.1] : (0 : ℝ) ≤ 2 * β)])
    have hsq : (plaqExpectBulkSUN N B p β) ^ 2 ≤ (suNBulkDecayBase β) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hAbs1 2
    rw [← sq]; nlinarith [hW.2]
  unfold connPlaqCorrBulkSUN
  have hArith : 1 / (4 * (N : ℝ) ^ 2) = 3 / (8 * (N : ℝ) ^ 2) - 1 / (16 * (N : ℝ) ^ 2) - 1 / (16 * (N : ℝ) ^ 2) := by ring
  linarith
/-- **Strict Infinite-Volume Variance Positivity:** for every `N ≥ 2`, every plaquette `p : PlaqZ4`,
and every `β` in `InVarPosWindow N β`, `1 / (4 N²) ≤ connPlaqCorrInfSUN N p p β` and
`0 < connPlaqCorrInfSUN N p p β`. -/
theorem connPlaqCorrInfSUN_diag_pos {N : ℕ} (hN : 2 ≤ N) (p : PlaqZ4) {β : ℝ} (hV : InVarPosWindow N β) :
    1 / (4 * (N : ℝ) ^ 2) ≤ connPlaqCorrInfSUN N p p β ∧ 0 < connPlaqCorrInfSUN N p p β := by
  have hW := inGapWindow_of_varPosWindow hN hV; obtain ⟨K, hK⟩ := centeredBox_plaqSetHasMargin {p} 0
  have hLo : 1 / (4 * (N : ℝ) ^ 2) ≤ connPlaqCorrInfSUN N p p β :=
    ge_of_tendsto (tendsto_connPlaqCorrBulkSUN_arbitrary_exhaustion N centeredBox_isBoxExhaustion p p hW)
      (Filter.eventually_atTop.mpr ⟨K, fun n hn =>
        connPlaqCorrBulkSUN_diag_ge hN (Finset.singleton_subset_iff.mp (plaqSet_subset_boxPlaqs_of_margin (hK n hn))) hV⟩)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  exact ⟨hLo, lt_of_lt_of_le (by positivity) hLo⟩

end
end EverythingIsALie.LatticeGauge.SUND4OSBulk
