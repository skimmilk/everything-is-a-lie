/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.SUN.D4SiteReflection
import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# Infinite-Volume Osterwalder–Schrader Reflection Positivity & Single-Plaquette OS Sector for 4D `SU(N)`

Establishes infinite-volume Osterwalder–Schrader (OS) reflection positivity and constructs
`BulkOSHilbert`, the closed span of single-plaquette fields with the vacuum removed, for coupled
4D pure `SU(N)` Yang–Mills lattice gauge theory for all `N ≥ 2` (including pure `SU(3)` Yang–Mills,
the QCD gauge group):

1. **Infinite-Volume OS Reflection Positivity:** Passing `n → ∞` in `os_reflection_positivity_cube`
   along `centeredBox_isBoxExhaustion` throughout the `N`-independent strong-coupling window
   `SUND4Gap.InGapWindow β` (`0 < β` and `84 · 2²⁰ · e³ · (e^{2β} - 1) ≤ 1`, numerically
   `0 < β ≤ 2.8 × 10⁻¹⁰`) yields exact infinite-volume OS reflection positivity for both uncentered
   2-point plaquette expectations and connected plaquette correlators:
   - `os_reflection_positivity_twoPlaq_bulk_inf`
   - `os_reflection_positivity_conn_bulk_inf`
2. **Complete Complex Bulk OS Hilbert Space & Non-Triviality:** Defines the Hermitian positive-
   semidefinite sesquilinear form `osInnerInf` on the free complex space `PosTimePlaqObsZ4`,
   quotients by its radical `osNullInf` to obtain `BulkOSPreHilbert` (native Mathlib
   `InnerProductSpace ℂ`), and completes it to `BulkOSHilbert` (`CompleteSpace` +
   `InnerProductSpace ℂ`). Proves strict positive-definiteness (`bulkOSHilbert_inner_self_pos`) and
   strict non-triviality (`bulkOSHilbert_nontrivial`: `∃ v ≠ 0` with `1 / (4 N²) ≤ ‖v‖²`) throughout
   the explicit nonempty window `InVarPosWindow N β` (`0 < β` and `16 · N² · 2⁴⁵ · e⁵ · (e^{2β} - 1) ≤ 1`)
   for all `N ≥ 2`.
3. **Pure `SU(3)` Yang–Mills Benchmark & Master Theorem:** `su3_ym_os_bulk_benchmark` (pure `SU(3)`
   Yang–Mills, the QCD gauge group) and `coupled_4d_suN_os_bulk_master`, reporting the `N`-uniform
   connected exponential decay constants `suNMassGapLowerBound β = 1` and
   `suNGapPrefactor β = 27 · 2⁴⁹ · e⁹ ≈ 1.2 × 10²⁰`.
-/

namespace EverythingIsALie.LatticeGauge.SUND4OSBulk
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators InnerProductSpace
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SUND4 EverythingIsALie.LatticeGauge.Z2D4
open EverythingIsALie.LatticeGauge.SUND4Bulk Filter Topology
open EverythingIsALie.LatticeGauge.SU2D4Bulk (BoxZ4 centeredBox IsBoxExhaustion)
open EverythingIsALie.LatticeGauge.Z2D4Thermo (SiteZ4 PlaqZ4)
noncomputable section

/-! ### 1. Infinite-Volume Osterwalder–Schrader Reflection Positivity -/

theorem twoPlaqExpectInfSUN_os_symm (N : ℕ) (p q : PlaqZ4) {β : ℝ} (hW : SUND4Gap.InGapWindow β) :
    twoPlaqExpectInfSUN N (timeReflectPlaq p) q β = twoPlaqExpectInfSUN N (timeReflectPlaq q) p β := by
  obtain ⟨K, hK⟩ := centeredBox_plaqSetHasMargin {p, q} 0
  have h1 := tendsto_twoPlaqExpectBulkSUN_arbitrary_exhaustion N centeredBox_isBoxExhaustion (timeReflectPlaq p) q hW
  have h2 := tendsto_twoPlaqExpectBulkSUN_arbitrary_exhaustion N centeredBox_isBoxExhaustion (timeReflectPlaq q) p hW
  refine tendsto_nhds_unique (h1.congr' (Filter.eventually_atTop.mpr ⟨K, fun n hn => ?_⟩)) h2
  have hSub := plaqSet_subset_boxPlaqs_of_margin (hK n hn)
  exact twoPlaqExpectBulkSUN_reflect_symm N n (hSub (by simp)) (hSub (by simp)) β

theorem connPlaqCorrInfSUN_os_symm (N : ℕ) (p q : PlaqZ4) {β : ℝ} (hW : SUND4Gap.InGapWindow β) :
    connPlaqCorrInfSUN N (timeReflectPlaq p) q β = connPlaqCorrInfSUN N (timeReflectPlaq q) p β := by
  unfold connPlaqCorrInfSUN; rw [twoPlaqExpectInfSUN_os_symm N p q hW]

/-- **Infinite-Volume OS Reflection Positivity (Uncentered 2-Point Plaquette Correlator):**
for every `N : ℕ`, every `β` in `SUND4Gap.InGapWindow β`, and every finite linear combination of
positive-time plaquettes `p i : PosTimePlaqZ4`. -/
theorem os_reflection_positivity_twoPlaq_bulk_inf (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    {ι : Type*} (s : Finset ι) (p : ι → PosTimePlaqZ4) (c : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * twoPlaqExpectInfSUN N (timeReflectPlaq (p i).1) (p j).1 β := by
  obtain ⟨K, hK⟩ := centeredBox_plaqSetHasMargin (s.image fun i => (p i).1) 0
  have hLim : Tendsto (fun n : ℕ => ∑ i ∈ s, ∑ j ∈ s, c i * c j * twoPlaqExpectBulkSUN N (centeredBox n) (timeReflectPlaq (p i).1) (p j).1 β)
      atTop (nhds (∑ i ∈ s, ∑ j ∈ s, c i * c j * twoPlaqExpectInfSUN N (timeReflectPlaq (p i).1) (p j).1 β)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (tendsto_twoPlaqExpectBulkSUN_arbitrary_exhaustion N centeredBox_isBoxExhaustion (timeReflectPlaq (p i).1) (p j).1 hW).const_mul _
  exact ge_of_tendsto hLim (Filter.eventually_atTop.mpr ⟨K, fun n hn =>
    (os_reflection_positivity_cube (N := N) (n := n) s p c β fun i hi =>
      plaqSet_subset_boxPlaqs_of_margin (hK n hn) (Finset.mem_image_of_mem _ hi)).1⟩)

/-- **Infinite-Volume OS Reflection Positivity (Connected Plaquette Correlator):**
for every `N : ℕ`, every `β` in `SUND4Gap.InGapWindow β`, and every finite linear combination of
positive-time plaquettes `p i : PosTimePlaqZ4`. -/
theorem os_reflection_positivity_conn_bulk_inf (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    {ι : Type*} (s : Finset ι) (p : ι → PosTimePlaqZ4) (c : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * connPlaqCorrInfSUN N (timeReflectPlaq (p i).1) (p j).1 β := by
  obtain ⟨K, hK⟩ := centeredBox_plaqSetHasMargin (s.image fun i => (p i).1) 0
  have hLim : Tendsto (fun n : ℕ => ∑ i ∈ s, ∑ j ∈ s, c i * c j * connPlaqCorrBulkSUN N (centeredBox n) (timeReflectPlaq (p i).1) (p j).1 β)
      atTop (nhds (∑ i ∈ s, ∑ j ∈ s, c i * c j * connPlaqCorrInfSUN N (timeReflectPlaq (p i).1) (p j).1 β)) :=
    tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (tendsto_connPlaqCorrBulkSUN_arbitrary_exhaustion N centeredBox_isBoxExhaustion (timeReflectPlaq (p i).1) (p j).1 hW).const_mul _
  exact ge_of_tendsto hLim (Filter.eventually_atTop.mpr ⟨K, fun n hn =>
    (os_reflection_positivity_cube (N := N) (n := n) s p c β fun i hi =>
      plaqSet_subset_boxPlaqs_of_margin (hK n hn) (Finset.mem_image_of_mem _ hi)).2⟩)

/-! ### 2. Infinite-Volume Complex OS Hilbert Space Reconstruction (`BulkOSPreHilbert`, `BulkOSHilbert`) -/

/-- Free complex vector space of finitely supported positive-time plaquette observables on `ℤ⁴`. -/
abbrev PosTimePlaqObsZ4 : Type := PosTimePlaqZ4 →₀ ℂ

/-- Infinite-volume connected OS sesquilinear pairing on `PosTimePlaqObsZ4`
(Mathlib convention: conjugate-linear in the first argument, linear in the second). -/
def osInnerInf (N : ℕ) (β : ℝ) (f g : PosTimePlaqObsZ4) : ℂ :=
  f.sum fun p a => g.sum fun q b => starRingEnd ℂ a * b * (connPlaqCorrInfSUN N (timeReflectPlaq p.1) q.1 β : ℂ)

lemma osInnerInf_eq_sum (N : ℕ) (β : ℝ) (f g : PosTimePlaqObsZ4) (s : Finset PosTimePlaqZ4)
    (hf : f.support ⊆ s) (hg : g.support ⊆ s) :
    osInnerInf N β f g = ∑ p ∈ s, ∑ q ∈ s, starRingEnd ℂ (f p) * g q * (connPlaqCorrInfSUN N (timeReflectPlaq p.1) q.1 β : ℂ) := by
  unfold osInnerInf
  rw [Finsupp.sum_of_support_subset f hf _ (fun p _ => by simp)]
  refine Finset.sum_congr rfl fun p _ => Finsupp.sum_of_support_subset g hg _ (fun q _ => by simp)

lemma osInnerInf_single (N : ℕ) (β : ℝ) (p q : PosTimePlaqZ4) (a b : ℂ) :
    osInnerInf N β (Finsupp.single p a) (Finsupp.single q b) =
      starRingEnd ℂ a * b * (connPlaqCorrInfSUN N (timeReflectPlaq p.1) q.1 β : ℂ) := by
  unfold osInnerInf; simp [Finsupp.sum_single_index]

lemma osInnerInf_add_left (N : ℕ) (β : ℝ) (f₁ f₂ g : PosTimePlaqObsZ4) :
    osInnerInf N β (f₁ + f₂) g = osInnerInf N β f₁ g + osInnerInf N β f₂ g := by
  let s := f₁.support ∪ f₂.support ∪ g.support
  rw [osInnerInf_eq_sum N β (f₁ + f₂) g s (Finsupp.support_add.trans Finset.subset_union_left) Finset.subset_union_right,
    osInnerInf_eq_sum N β f₁ g s (Finset.subset_union_left.trans Finset.subset_union_left) Finset.subset_union_right,
    osInnerInf_eq_sum N β f₂ g s (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => by rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun q _ => by simp [add_mul]

lemma osInnerInf_smul_left (N : ℕ) (β : ℝ) (c : ℂ) (f g : PosTimePlaqObsZ4) :
    osInnerInf N β (c • f) g = starRingEnd ℂ c * osInnerInf N β f g := by
  let s := f.support ∪ g.support
  rw [osInnerInf_eq_sum N β (c • f) g s (Finsupp.support_smul.trans Finset.subset_union_left) Finset.subset_union_right,
    osInnerInf_eq_sum N β f g s Finset.subset_union_left Finset.subset_union_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by simp only [Finsupp.smul_apply, smul_eq_mul, map_mul]; ring

lemma osInnerInf_conj_symm (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (f g : PosTimePlaqObsZ4) :
    starRingEnd ℂ (osInnerInf N β g f) = osInnerInf N β f g := by
  let s := f.support ∪ g.support
  rw [osInnerInf_eq_sum N β g f s Finset.subset_union_right Finset.subset_union_left,
    osInnerInf_eq_sum N β f g s Finset.subset_union_left Finset.subset_union_right, map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => by
    rw [map_sum]; refine Finset.sum_congr rfl fun q _ => ?_
    simp only [map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [connPlaqCorrInfSUN_os_symm N q.1 p.1 hW]; ring

lemma osInnerInf_add_right (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (f g₁ g₂ : PosTimePlaqObsZ4) :
    osInnerInf N β f (g₁ + g₂) = osInnerInf N β f g₁ + osInnerInf N β f g₂ := by
  rw [← osInnerInf_conj_symm N hW f (g₁ + g₂), osInnerInf_add_left, map_add,
    osInnerInf_conj_symm N hW f g₁, osInnerInf_conj_symm N hW f g₂]

lemma osInnerInf_smul_right (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (c : ℂ) (f g : PosTimePlaqObsZ4) :
    osInnerInf N β f (c • g) = c * osInnerInf N β f g := by
  rw [← osInnerInf_conj_symm N hW f (c • g), osInnerInf_smul_left, map_mul,
    show starRingEnd ℂ (starRingEnd ℂ c) = c from Complex.conj_conj c, osInnerInf_conj_symm N hW f g]

lemma osInnerInf_self_im (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (f : PosTimePlaqObsZ4) :
    (osInnerInf N β f f).im = 0 := by
  have h := congrArg Complex.im (osInnerInf_conj_symm N hW f f); simp only [Complex.conj_im] at h; linarith

theorem osInnerInf_self_re_nonneg (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (f : PosTimePlaqObsZ4) :
    0 ≤ (osInnerInf N β f f).re := by
  rw [osInnerInf_eq_sum N β f f f.support subset_rfl subset_rfl, Complex.re_sum]
  have hRe : ∑ p ∈ f.support, (∑ q ∈ f.support, starRingEnd ℂ (f p) * f q * (connPlaqCorrInfSUN N (timeReflectPlaq p.1) q.1 β : ℂ)).re =
      (∑ p ∈ f.support, ∑ q ∈ f.support, (f p).re * (f q).re * connPlaqCorrInfSUN N (timeReflectPlaq p.1) q.1 β) +
      (∑ p ∈ f.support, ∑ q ∈ f.support, (f p).im * (f q).im * connPlaqCorrInfSUN N (timeReflectPlaq p.1) q.1 β) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.re_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im]; ring
  rw [hRe]
  exact add_nonneg (os_reflection_positivity_conn_bulk_inf N hW f.support id fun p => (f p).re)
    (os_reflection_positivity_conn_bulk_inf N hW f.support id fun p => (f p).im)

theorem osInnerInf_self_eq_zero_iff_forall (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (f : PosTimePlaqObsZ4) :
    osInnerInf N β f f = 0 ↔ ∀ g : PosTimePlaqObsZ4, osInnerInf N β f g = 0 := by
  refine ⟨fun hf g => ?_, fun h => h f⟩; by_contra hne
  set z := osInnerInf N β f g
  have hz : 0 < z.re ^ 2 + z.im ^ 2 := by
    have : z.re ≠ 0 ∨ z.im ≠ 0 := by by_contra h; push Not at h; exact hne (Complex.ext h.1 h.2)
    rcases this with h | h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg z.re, sq_nonneg z.im]
  let t : ℝ := ((osInnerInf N β g g).re + 1) / (2 * (z.re ^ 2 + z.im ^ 2))
  have hNonneg := osInnerInf_self_re_nonneg N hW (((-t : ℝ) : ℂ) • z • f + g)
  have hExp : osInnerInf N β (((-t : ℝ) : ℂ) • z • f + g) (((-t : ℝ) : ℂ) • z • f + g) =
      (-2 * (t : ℂ)) * (starRingEnd ℂ z * z) + osInnerInf N β g g := by
    rw [osInnerInf_add_left, osInnerInf_add_right N hW, osInnerInf_add_right N hW,
      osInnerInf_smul_left, osInnerInf_smul_left, osInnerInf_smul_right N hW, osInnerInf_smul_right N hW, hf,
      osInnerInf_smul_left, osInnerInf_smul_left, osInnerInf_smul_right N hW, osInnerInf_smul_right N hW,
      ← osInnerInf_conj_symm N hW g f, Complex.conj_ofReal, Complex.ofReal_neg,
      show osInnerInf N β f g = z from rfl]; ring
  rw [hExp] at hNonneg
  have hRe : ((-2 * (t : ℂ)) * (starRingEnd ℂ z * z) + osInnerInf N β g g).re =
      -2 * t * (z.re ^ 2 + z.im ^ 2) + (osInnerInf N β g g).re := by
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]; ring
  rw [hRe] at hNonneg
  have hCancel : 2 * t * (z.re ^ 2 + z.im ^ 2) = (osInnerInf N β g g).re + 1 := by dsimp [t]; field_simp [hz.ne']
  linarith

/-- Radical / null subspace `{f | osInnerInf N β f f = 0}` as a complex `Submodule ℂ PosTimePlaqObsZ4`. -/
def osNullInf (N : ℕ) (β : ℝ) (hW : SUND4Gap.InGapWindow β) : Submodule ℂ PosTimePlaqObsZ4 where
  carrier := { f | osInnerInf N β f f = 0 }
  zero_mem' := by unfold osInnerInf; simp
  add_mem' := fun {f g} hf hg => by
    change osInnerInf N β (f + g) (f + g) = 0
    have hfg : osInnerInf N β f g = 0 := (osInnerInf_self_eq_zero_iff_forall N hW f).mp hf g
    have hgf : osInnerInf N β g f = 0 := by rw [← osInnerInf_conj_symm N hW g f, hfg, map_zero]
    rw [osInnerInf_add_left, osInnerInf_add_right N hW, osInnerInf_add_right N hW, hf, hg, hfg, hgf]; ring
  smul_mem' := fun c {f} hf => by
    change osInnerInf N β (c • f) (c • f) = 0
    rw [osInnerInf_smul_left, osInnerInf_smul_right N hW, hf, mul_zero, mul_zero]

@[simp] lemma mem_osNullInf_iff (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (f : PosTimePlaqObsZ4) :
    f ∈ osNullInf N β hW ↔ osInnerInf N β f f = 0 := Iff.rfl
theorem mem_osNullInf_iff_forall (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (f : PosTimePlaqObsZ4) :
    f ∈ osNullInf N β hW ↔ ∀ g : PosTimePlaqObsZ4, osInnerInf N β f g = 0 :=
  osInnerInf_self_eq_zero_iff_forall N hW f

/-- **Infinite-Volume Bulk OS Pre-Hilbert Space (`BulkOSPreHilbert`):**
complex quotient `PosTimePlaqObsZ4 ⧸ osNullInf N β hW` with native Mathlib `InnerProductSpace ℂ`. -/
def BulkOSPreHilbert (N : ℕ) (β : ℝ) (hW : SUND4Gap.InGapWindow β) : Type :=
  PosTimePlaqObsZ4 ⧸ osNullInf N β hW
instance instAddCommGroupBulkOSPreHilbert (N : ℕ) (β : ℝ) (hW : SUND4Gap.InGapWindow β) :
    AddCommGroup (BulkOSPreHilbert N β hW) := inferInstanceAs (AddCommGroup (PosTimePlaqObsZ4 ⧸ osNullInf N β hW))
instance instModuleBulkOSPreHilbert (N : ℕ) (β : ℝ) (hW : SUND4Gap.InGapWindow β) :
    Module ℂ (BulkOSPreHilbert N β hW) := inferInstanceAs (Module ℂ (PosTimePlaqObsZ4 ⧸ osNullInf N β hW))

def osPreEmbedInf (N : ℕ) (β : ℝ) (hW : SUND4Gap.InGapWindow β) : PosTimePlaqObsZ4 →ₗ[ℂ] BulkOSPreHilbert N β hW :=
  (osNullInf N β hW).mkQ

private def bulkOSPreInner (N : ℕ) (β : ℝ) (hW : SUND4Gap.InGapWindow β) :
    BulkOSPreHilbert N β hW → BulkOSPreHilbert N β hW → ℂ :=
  @Quotient.lift₂ PosTimePlaqObsZ4 PosTimePlaqObsZ4 ℂ
    (Submodule.quotientRel (osNullInf N β hW)) (Submodule.quotientRel (osNullInf N β hW)) (osInnerInf N β) (by
      intro f₁ g₁ f₂ g₂ hf hg
      have hf' := (mem_osNullInf_iff_forall N hW (f₁ - f₂)).mp ((Submodule.quotientRel_def _).mp hf) g₁
      have hg' := (mem_osNullInf_iff_forall N hW (g₁ - g₂)).mp ((Submodule.quotientRel_def _).mp hg) f₂
      have hSubL : ∀ a b c, osInnerInf N β (a - b) c = osInnerInf N β a c - osInnerInf N β b c := fun a b c => by
        rw [sub_eq_add_neg, osInnerInf_add_left, show -b = (-1 : ℂ) • b by simp, osInnerInf_smul_left]; simp [sub_eq_add_neg]
      rw [hSubL] at hf' hg'
      have hg'' : osInnerInf N β f₂ g₁ = osInnerInf N β f₂ g₂ := by
        have h := congrArg (starRingEnd ℂ) (sub_eq_zero.mp hg')
        rwa [osInnerInf_conj_symm N hW f₂ g₁, osInnerInf_conj_symm N hW f₂ g₂] at h
      exact (sub_eq_zero.mp hf').trans hg'')

instance instInnerProductSpaceCoreBulkOSPreHilbert (N : ℕ) (β : ℝ) (hW : SUND4Gap.InGapWindow β) :
    InnerProductSpace.Core ℂ (BulkOSPreHilbert N β hW) where
  inner := bulkOSPreInner N β hW
  conj_inner_symm u v := by
    rcases Submodule.Quotient.mk_surjective _ u with ⟨f, rfl⟩; rcases Submodule.Quotient.mk_surjective _ v with ⟨g, rfl⟩
    exact osInnerInf_conj_symm N hW f g
  re_inner_nonneg u := by
    rcases Submodule.Quotient.mk_surjective _ u with ⟨f, rfl⟩; exact osInnerInf_self_re_nonneg N hW f
  definite u hu := by
    rcases Submodule.Quotient.mk_surjective _ u with ⟨f, rfl⟩; exact (Submodule.Quotient.mk_eq_zero (osNullInf N β hW)).mpr hu
  add_left u v w := by
    rcases Submodule.Quotient.mk_surjective _ u with ⟨f, rfl⟩; rcases Submodule.Quotient.mk_surjective _ v with ⟨g, rfl⟩
    rcases Submodule.Quotient.mk_surjective _ w with ⟨h, rfl⟩
    change bulkOSPreInner N β hW (osPreEmbedInf N β hW (f + g)) (osPreEmbedInf N β hW h) = _
    exact osInnerInf_add_left N β f g h
  smul_left u v r := by
    rcases Submodule.Quotient.mk_surjective _ u with ⟨f, rfl⟩; rcases Submodule.Quotient.mk_surjective _ v with ⟨g, rfl⟩
    change bulkOSPreInner N β hW (osPreEmbedInf N β hW (r • f)) (osPreEmbedInf N β hW g) = _
    exact osInnerInf_smul_left N β r f g

instance instNormedAddCommGroupBulkOSPreHilbert (N : ℕ) (β : ℝ) (hW : SUND4Gap.InGapWindow β) :
    NormedAddCommGroup (BulkOSPreHilbert N β hW) := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
instance instInnerProductSpaceBulkOSPreHilbert (N : ℕ) (β : ℝ) (hW : SUND4Gap.InGapWindow β) :
    InnerProductSpace ℂ (BulkOSPreHilbert N β hW) := InnerProductSpace.ofCore _

/-- **Complete Infinite-Volume Complex OS Hilbert Space (`BulkOSHilbert`):**
metric completion of `BulkOSPreHilbert N β hW`, carrying native Mathlib `InnerProductSpace ℂ` and
`CompleteSpace` instances. -/
abbrev BulkOSHilbert (N : ℕ) (β : ℝ) (hW : SUND4Gap.InGapWindow β) : Type :=
  UniformSpace.Completion (BulkOSPreHilbert N β hW)

def osEmbedInf (N : ℕ) (β : ℝ) (hW : SUND4Gap.InGapWindow β) : PosTimePlaqObsZ4 →ₗ[ℂ] BulkOSHilbert N β hW :=
  (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := BulkOSPreHilbert N β hW)).toLinearMap.comp (osPreEmbedInf N β hW)

@[simp] theorem osEmbedInf_inner (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (f g : PosTimePlaqObsZ4) :
    ⟪osEmbedInf N β hW f, osEmbedInf N β hW g⟫_ℂ = osInnerInf N β f g := by
  change ⟪UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (osPreEmbedInf N β hW f),
    UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (osPreEmbedInf N β hW g)⟫_ℂ = osInnerInf N β f g
  rw [LinearIsometry.inner_map_map]; rfl

theorem osEmbedInf_norm_sq (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β) (f : PosTimePlaqObsZ4) :
    ‖osEmbedInf N β hW f‖ ^ 2 = (osInnerInf N β f f).re := by
  have h : (⟪osEmbedInf N β hW f, osEmbedInf N β hW f⟫_ℂ).re = ‖osEmbedInf N β hW f‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; simp [sq]
  rw [← h, osEmbedInf_inner]

/-- **Strict Positive-Definiteness on `BulkOSHilbert`:** every nonzero vector has strictly positive
squared norm `0 < (⟪v, v⟫_ℂ).re`. -/
theorem bulkOSHilbert_inner_self_pos (N : ℕ) {β : ℝ} (hW : SUND4Gap.InGapWindow β)
    {v : BulkOSHilbert N β hW} (hv : v ≠ 0) : 0 < (⟪v, v⟫_ℂ).re := by
  have h : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; simp [sq]
  rw [h]; exact sq_pos_of_pos (norm_pos_iff.mpr hv)

/-- **Non-Triviality of the Complete Infinite-Volume OS Hilbert Space:** for every `N ≥ 2` and every
`β` in `InVarPosWindow N β`, the `t = 0` spatial plaquette observable embeds as a nonzero vector
`v : BulkOSHilbert N β hW` with `1 / (4 N²) ≤ ‖v‖²`. -/
theorem bulkOSHilbert_nontrivial {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hV : InVarPosWindow N β) :
    ∃ v : BulkOSHilbert N β (inGapWindow_of_varPosWindow hN hV),
      v ≠ 0 ∧ 1 / (4 * (N : ℝ) ^ 2) ≤ ‖v‖ ^ 2 := by
  let hW := inGapWindow_of_varPosWindow hN hV
  let v := osEmbedInf N β hW (Finsupp.single refPosPlaq01 1)
  have hNorm : ‖v‖ ^ 2 = connPlaqCorrInfSUN N refPosPlaq01.1 refPosPlaq01.1 β := by
    rw [osEmbedInf_norm_sq, osInnerInf_single, timeReflectPlaq_refPosPlaq01]; simp
  obtain ⟨hLo, hPos⟩ := connPlaqCorrInfSUN_diag_pos hN refPosPlaq01.1 hV
  refine ⟨v, fun h0 => by rw [h0, norm_zero, zero_pow two_ne_zero] at hNorm; linarith, hNorm ▸ hLo⟩

/-! ### 3. Pure `SU(3)` Yang–Mills Benchmark & All-`N` Master Theorem -/

/-- **Pure `SU(3)` Yang–Mills (the QCD Gauge Group) Infinite-Volume Bulk & OS Benchmark:**
witnesses an explicit coupling `β₀ > 0` where pure `SU(3)` Yang–Mills enjoys arbitrary-exhaustion
bulk convergence of 1-point, 2-point, and connected plaquette correlators, exact bulk `ℤ⁴`
translation invariance, exponential connected decay (`m = 1`, `C = 27 · 2⁴⁹ · e⁹ ≈ 1.2 × 10²⁰`),
strict variance positivity `1 / 36 ≤ connPlaqCorrInfSUN 3 p p β₀`, exact infinite-volume OS
reflection positivity, and a nontrivial complete complex OS Hilbert space `BulkOSHilbert 3 β₀ hW`. -/
theorem su3_ym_os_bulk_benchmark :
    ∃ (β₀ : ℝ) (hW : SUND4Gap.InGapWindow β₀),
      InVarPosWindow 3 β₀ ∧
      (∀ (lo : ℕ → SiteZ4) (L : ℕ → Fin 4 → ℕ), IsBoxExhaustion lo L → ∀ p₁ p₂,
        Tendsto (fun k => plaqExpectBulkSUN 3 ⟨lo k, L k⟩ p₁ β₀) atTop (nhds (plaqExpectInfSUN 3 β₀)) ∧
        Tendsto (fun k => twoPlaqExpectBulkSUN 3 ⟨lo k, L k⟩ p₁ p₂ β₀) atTop (nhds (twoPlaqExpectInfSUN 3 p₁ p₂ β₀)) ∧
        Tendsto (fun k => connPlaqCorrBulkSUN 3 ⟨lo k, L k⟩ p₁ p₂ β₀) atTop (nhds (connPlaqCorrInfSUN 3 p₁ p₂ β₀))) ∧
      (∀ p₁ p₂, |connPlaqCorrInfSUN 3 p₁ p₂ β₀| ≤
        SUND4Gap.suNGapPrefactor β₀ * Real.exp (-SUND4Gap.suNMassGapLowerBound β₀ * (plaqDistZ4 p₁ p₂ : ℝ))) ∧
      (∀ p, (1 : ℝ) / 36 ≤ connPlaqCorrInfSUN 3 p p β₀) ∧
      (∀ (s : Finset ℕ) (p : ℕ → PosTimePlaqZ4) (c : ℕ → ℝ),
        0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * twoPlaqExpectInfSUN 3 (timeReflectPlaq (p i).1) (p j).1 β₀ ∧
        0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * connPlaqCorrInfSUN 3 (timeReflectPlaq (p i).1) (p j).1 β₀) ∧
      (∃ v : BulkOSHilbert 3 β₀ hW, v ≠ 0 ∧ (1 : ℝ) / 36 ≤ ‖v‖ ^ 2) := by
  obtain ⟨β₀, hV, hW, _⟩ := varPosWindow_nonempty (N := 3) (by omega)
  refine ⟨β₀, hW, hV, fun lo L hExh p₁ p₂ =>
      ⟨tendsto_plaqExpectBulkSUN_arbitrary_exhaustion 3 hExh p₁ hW,
       tendsto_twoPlaqExpectBulkSUN_arbitrary_exhaustion 3 hExh p₁ p₂ hW,
       tendsto_connPlaqCorrBulkSUN_arbitrary_exhaustion 3 hExh p₁ p₂ hW⟩,
    fun p₁ p₂ => connPlaqCorrInfSUN_exp_decay 3 hW p₁ p₂,
    fun p => by simpa [show (4 : ℝ) * (3 : ℝ) ^ 2 = 36 by norm_num] using (connPlaqCorrInfSUN_diag_pos (N := 3) (by omega) p hV).1,
    fun s p c => ⟨os_reflection_positivity_twoPlaq_bulk_inf 3 hW s p c, os_reflection_positivity_conn_bulk_inf 3 hW s p c⟩,
    by obtain ⟨v, hv, hle⟩ := bulkOSHilbert_nontrivial (N := 3) (by omega) hV
       exact ⟨v, hv, by simpa [show (4 : ℝ) * (3 : ℝ) ^ 2 = 36 by norm_num] using hle⟩⟩

/-- **Master Theorem: Infinite-Volume Bulk Convergence, Connected Decay, Variance Positivity &
Complete Complex OS Reconstruction for Coupled 4D Pure `SU(N)` Yang–Mills (`∀ N ≥ 2`).** -/
theorem coupled_4d_suN_os_bulk_master {N : ℕ} (hN : 2 ≤ N) :
    ∃ (β₀ : ℝ) (hW : SUND4Gap.InGapWindow β₀),
      InVarPosWindow N β₀ ∧ InBulkWindow β₀ ∧
      (∀ (lo : ℕ → SiteZ4) (L : ℕ → Fin 4 → ℕ), IsBoxExhaustion lo L → ∀ p₁ p₂,
        Tendsto (fun k => plaqExpectBulkSUN N ⟨lo k, L k⟩ p₁ β₀) atTop (nhds (plaqExpectInfSUN N β₀)) ∧
        Tendsto (fun k => twoPlaqExpectBulkSUN N ⟨lo k, L k⟩ p₁ p₂ β₀) atTop (nhds (twoPlaqExpectInfSUN N p₁ p₂ β₀)) ∧
        Tendsto (fun k => connPlaqCorrBulkSUN N ⟨lo k, L k⟩ p₁ p₂ β₀) atTop (nhds (connPlaqCorrInfSUN N p₁ p₂ β₀))) ∧
      (∀ w p₁ p₂, twoPlaqExpectInfSUN N (shiftPlaqZ4 w p₁) (shiftPlaqZ4 w p₂) β₀ = twoPlaqExpectInfSUN N p₁ p₂ β₀ ∧
        connPlaqCorrInfSUN N (shiftPlaqZ4 w p₁) (shiftPlaqZ4 w p₂) β₀ = connPlaqCorrInfSUN N p₁ p₂ β₀) ∧
      (∀ p₁ p₂, |connPlaqCorrInfSUN N p₁ p₂ β₀| ≤
        SUND4Gap.suNGapPrefactor β₀ * Real.exp (-SUND4Gap.suNMassGapLowerBound β₀ * (plaqDistZ4 p₁ p₂ : ℝ)) ∧
        |connPlaqCorrInfSUN N p₁ p₂ β₀| ≤
        SUND4Gap.suNGapPrefactor β₀ * Real.exp (-SUND4Gap.suNMassGapLowerBound β₀ * (timeDistZ4 p₁ p₂ : ℝ))) ∧
      (∀ p, 1 / (4 * (N : ℝ) ^ 2) ≤ connPlaqCorrInfSUN N p p β₀ ∧ 0 < connPlaqCorrInfSUN N p p β₀) ∧
      (∀ (s : Finset ℕ) (p : ℕ → PosTimePlaqZ4) (c : ℕ → ℝ),
        0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * twoPlaqExpectInfSUN N (timeReflectPlaq (p i).1) (p j).1 β₀ ∧
        0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * connPlaqCorrInfSUN N (timeReflectPlaq (p i).1) (p j).1 β₀) ∧
      (∀ v : BulkOSHilbert N β₀ hW, v ≠ 0 → 0 < (⟪v, v⟫_ℂ).re) ∧
      (∃ v : BulkOSHilbert N β₀ hW, v ≠ 0 ∧ 1 / (4 * (N : ℝ) ^ 2) ≤ ‖v‖ ^ 2) := by
  obtain ⟨β₀, hV, hW, hB⟩ := varPosWindow_nonempty hN
  refine ⟨β₀, hW, hV, hB, fun lo L hExh p₁ p₂ =>
      ⟨tendsto_plaqExpectBulkSUN_arbitrary_exhaustion N hExh p₁ hW,
       tendsto_twoPlaqExpectBulkSUN_arbitrary_exhaustion N hExh p₁ p₂ hW,
       tendsto_connPlaqCorrBulkSUN_arbitrary_exhaustion N hExh p₁ p₂ hW⟩,
    fun w p₁ p₂ => ⟨twoPlaqExpectInfSUN_translate N w p₁ p₂ hW, connPlaqCorrInfSUN_translate N w p₁ p₂ hW⟩,
    fun p₁ p₂ => ⟨connPlaqCorrInfSUN_exp_decay N hW p₁ p₂, connPlaqCorrInfSUN_time_exp_decay N hW p₁ p₂⟩,
    fun p => connPlaqCorrInfSUN_diag_pos hN p hV,
    fun s p c => ⟨os_reflection_positivity_twoPlaq_bulk_inf N hW s p c, os_reflection_positivity_conn_bulk_inf N hW s p c⟩,
    fun _ hv => bulkOSHilbert_inner_self_pos N hW hv,
    bulkOSHilbert_nontrivial hN hV⟩

end
end EverythingIsALie.LatticeGauge.SUND4OSBulk
