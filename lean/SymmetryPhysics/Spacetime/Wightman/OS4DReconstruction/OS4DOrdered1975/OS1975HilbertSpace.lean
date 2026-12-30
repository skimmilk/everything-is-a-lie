/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975.OS1975TubeBridge
import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# Unconditional 4D OS 1975 Hilbert Space and 3D Spatial Translation Unitaries

For EVERY exact 1975 Osterwalder–Schrader system `E : OS1975SchwingerSystem4D` (defined only on
`𝒮₀(ℝ^{4n})` with strictly time-ordered reflection positivity `0 < t₁ < … < t_k`), constructs:

1. **Joint Continuity of `prodSchwartz` (`continuous_prodSchwartz`):** Proves that
   `prodSchwartz : (Fin n → TestFn4D) → SchwartzConfig n` is jointly continuous using
   `seminorm_prodSchwartz_le_sum`.
2. **Ordered-Time OS Sesquilinear Form (`osInner1975 E`):** Defined on
   `OrderedBorchersAlg := OrderedOSWord →₀ ℂ`; proves conjugate symmetry and Cauchy–Schwarz
   purely from strictly time-ordered reflection positivity `(E2)`.
3. **OS 1975 Hilbert Space & Unit Vacuum (`OSHilbert1975 E`, `osEmbed1975 E`, `osVac1975 E`):**
   Quotients `OrderedBorchersAlg` by `osNullSpace1975 E` and completes to the complex Hilbert space
   `OSHilbert1975 E` with unit vacuum `osVac1975 E` and dense range `denseRange_osEmbed1975 E`.
4. **Commuting 3D Spatial Translation Unitaries (`osSpaceU1975 E`):** Strongly continuous unitary
   representation `a ↦ osSpaceU1975 E a : OSHilbert1975 E →ₗᵢ[ℂ] OSHilbert1975 E` of `(ℝ³, +)`
   fixing `osVac1975 E`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace BigOperators

noncomputable section

/-! ### Section 1: Ordered Positive-Time Borchers Algebra and OS 1975 Sesquilinear Form -/

/-- Formal finite `ℂ`-linear combinations of strictly time-ordered positive-time Borchers words. -/
abbrev OrderedBorchersAlg := OrderedOSWord →₀ ℂ

/-- Single basis ordered word in `OrderedBorchersAlg`. -/
def osWordSingle1975 (w : OrderedOSWord) : OrderedBorchersAlg := Finsupp.single w 1

/-- OS 1975 sesquilinear form `⟪x, y⟫_OS` (conjugate-linear in `x`, linear in `y`). -/
def osInner1975 (E : OS1975SchwingerSystem4D) (x y : OrderedBorchersAlg) : ℂ :=
  x.sum fun u cu => y.sum fun v cv => star cu * cv * evalOrderedPair E.S u v

section OS1975GNS

variable (E : OS1975SchwingerSystem4D)

lemma osInner1975_single_single (u v : OrderedOSWord) (cu cv : ℂ) :
    osInner1975 E (Finsupp.single u cu) (Finsupp.single v cv) =
      star cu * cv * evalOrderedPair E.S u v := by
  unfold osInner1975
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

lemma osInner1975_wordSingle (u v : OrderedOSWord) :
    osInner1975 E (osWordSingle1975 u) (osWordSingle1975 v) = evalOrderedPair E.S u v := by
  simp [osWordSingle1975, osInner1975_single_single]

lemma osInner1975_zero_left (y : OrderedBorchersAlg) : osInner1975 E 0 y = 0 := by simp [osInner1975]
lemma osInner1975_zero_right (x : OrderedBorchersAlg) : osInner1975 E x 0 = 0 := by simp [osInner1975]

lemma osInner1975_add_left (x₁ x₂ y : OrderedBorchersAlg) :
    osInner1975 E (x₁ + x₂) y = osInner1975 E x₁ y + osInner1975 E x₂ y := by
  unfold osInner1975
  rw [Finsupp.sum_add_index' (fun _ => by simp) fun w c₁ c₂ => by
    rw [← Finsupp.sum_add]; exact Finsupp.sum_congr fun _ _ => by simp [star_add]; ring]

lemma osInner1975_add_right (x y₁ y₂ : OrderedBorchersAlg) :
    osInner1975 E x (y₁ + y₂) = osInner1975 E x y₁ + osInner1975 E x y₂ := by
  unfold osInner1975
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun _ _ => ?_
  rw [Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by ring]

lemma osInner1975_smul_left (c : ℂ) (x y : OrderedBorchersAlg) :
    osInner1975 E (c • x) y = star c * osInner1975 E x y := by
  unfold osInner1975
  rw [Finsupp.sum_smul_index' (fun _ => by simp [Finsupp.sum]), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun _ _ => ?_
  rw [Finsupp.mul_sum]
  exact Finsupp.sum_congr fun _ _ => by simp [smul_eq_mul, star_mul']; ring

lemma osInner1975_smul_right (c : ℂ) (x y : OrderedBorchersAlg) :
    osInner1975 E x (c • y) = c * osInner1975 E x y := by
  unfold osInner1975
  rw [Finsupp.mul_sum]
  refine Finsupp.sum_congr fun _ _ => ?_
  rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.mul_sum]
  exact Finsupp.sum_congr fun _ _ => by ring

lemma osInner1975_sub_left (x₁ x₂ y : OrderedBorchersAlg) :
    osInner1975 E (x₁ - x₂) y = osInner1975 E x₁ y - osInner1975 E x₂ y := by
  rw [sub_eq_add_neg, osInner1975_add_left, ← neg_one_smul ℂ x₂, osInner1975_smul_left]; simp; ring

lemma osInner1975_sub_right (x y₁ y₂ : OrderedBorchersAlg) :
    osInner1975 E x (y₁ - y₂) = osInner1975 E x y₁ - osInner1975 E x y₂ := by
  rw [sub_eq_add_neg, osInner1975_add_right, ← neg_one_smul ℂ y₂, osInner1975_smul_right]; simp; ring

lemma osInner1975_self_im_re (x : OrderedBorchersAlg) :
    (osInner1975 E x x).im = 0 ∧ 0 ≤ (osInner1975 E x x).re := by
  classical
  let s : Finset OrderedOSWord := x.support
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let w : Fin s.card → OrderedOSWord := fun i => (e i).1
  let c : Fin s.card → ℂ := fun i => x (w i)
  have hsum : osInner1975 E x x = ∑ i : Fin s.card, ∑ j : Fin s.card,
      star (c i) * c j * evalOrderedPair E.S (w i) (w j) := by
    change ∑ u ∈ s, ∑ v ∈ s, star (x u) * x v * evalOrderedPair E.S u v = _
    rw [← Finset.sum_coe_sort s, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_coe_sort s, ← Equiv.sum_comp e]
  rw [hsum]
  exact E.reflection_positive s.card w c

lemma osInner1975_self_eq_re (x : OrderedBorchersAlg) :
    osInner1975 E x x = ((osInner1975 E x x).re : ℂ) :=
  Complex.ext rfl (osInner1975_self_im_re E x).1

/-- Conjugate symmetry of `osInner1975 E` from strictly time-ordered reflection positivity `(E2)`. -/
lemma osInner1975_conj_symm (x y : OrderedBorchersAlg) :
    star (osInner1975 E x y) = osInner1975 E y x := by
  have h1 := (osInner1975_self_im_re E (x + y)).1
  have h2 := (osInner1975_self_im_re E (x + I • y)).1
  have hx := (osInner1975_self_im_re E x).1
  have hy := (osInner1975_self_im_re E y).1
  rw [osInner1975_add_left, osInner1975_add_right, osInner1975_add_right] at h1
  rw [osInner1975_add_left, osInner1975_add_right, osInner1975_add_right, osInner1975_smul_left,
    osInner1975_smul_left, osInner1975_smul_right, osInner1975_smul_right, Complex.star_def,
    Complex.conj_I] at h2
  have hII : (-I) * (I * osInner1975 E y y) = osInner1975 E y y := by
    linear_combination -osInner1975 E y y * Complex.I_sq
  rw [hII] at h2
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.neg_re,
    Complex.neg_im, zero_mul, one_mul, zero_add, add_zero, neg_zero, hx, hy] at h1 h2
  have hre : (osInner1975 E x y).re = (osInner1975 E y x).re := by linarith
  have him : -(osInner1975 E x y).im = (osInner1975 E y x).im := by linarith
  exact Complex.ext (by simp [hre]) (by simp [him])

/-- Cauchy–Schwarz inequality for `osInner1975 E`. -/
lemma osInner1975_cauchy_schwarz (x y : OrderedBorchersAlg) :
    ‖osInner1975 E x y‖ ^ 2 ≤ (osInner1975 E x x).re * (osInner1975 E y y).re := by
  set z : ℂ := osInner1975 E x y
  set a : ℝ := (osInner1975 E x x).re
  set b : ℝ := (osInner1975 E y y).re
  have ha : 0 ≤ a := (osInner1975_self_im_re E x).2
  have hb : 0 ≤ b := (osInner1975_self_im_re E y).2
  have hquad (t : ℝ) : 0 ≤ b * t ^ 2 - 2 * ‖z‖ ^ 2 * t + a * ‖z‖ ^ 2 := by
    have hnn := (osInner1975_self_im_re E (z • x - (t : ℂ) • y)).2
    have hexp : osInner1975 E (z • x - (t : ℂ) • y) (z • x - (t : ℂ) • y) =
        ((b * t ^ 2 - 2 * ‖z‖ ^ 2 * t + a * ‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [osInner1975_sub_left, osInner1975_sub_right, osInner1975_sub_right,
        osInner1975_smul_left, osInner1975_smul_left, osInner1975_smul_left, osInner1975_smul_left,
        osInner1975_smul_right, osInner1975_smul_right, osInner1975_smul_right, osInner1975_smul_right]
      have hyx : osInner1975 E y x = star z := (osInner1975_conj_symm E x y).symm
      rw [hyx, osInner1975_self_eq_re E x, osInner1975_self_eq_re E y]
      have hzz : (starRingEnd ℂ) z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [Complex.star_def, Complex.conj_ofReal]
      push_cast at hzz ⊢
      linear_combination (a : ℂ) * hzz - 2 * (t : ℂ) * hzz
    rw [hexp, Complex.ofReal_re] at hnn; exact hnn
  by_cases hz : ‖z‖ = 0
  · rw [hz, zero_pow two_ne_zero]; exact mul_nonneg ha hb
  · have hz_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg z) (Ne.symm hz))
    by_cases hb0 : b = 0
    · have hlin : ∀ t : ℝ, 0 ≤ -2 * ‖z‖ ^ 2 * t + a * ‖z‖ ^ 2 := fun t => by simpa [hb0] using hquad t
      have := hlin (a + 1); nlinarith
    · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
      have hmin := hquad (‖z‖ ^ 2 / b)
      have hsimpl : b * (‖z‖ ^ 2 / b) ^ 2 - 2 * ‖z‖ ^ 2 * (‖z‖ ^ 2 / b) + a * ‖z‖ ^ 2 =
          ‖z‖ ^ 2 * (a * b - ‖z‖ ^ 2) / b := by field_simp [hb_pos.ne']; ring
      rw [hsimpl] at hmin
      have hnum : 0 ≤ ‖z‖ ^ 2 * (a * b - ‖z‖ ^ 2) :=
        (div_nonneg_iff.mp hmin).elim (fun h => h.1) (fun h => by linarith [h.2])
      nlinarith

/-! ### Section 2: OS 1975 GNS Quotient and Hilbert Space Completion -/

/-- OS 1975 GNS null space `N_E = { x | ∀ y, osInner1975 E y x = 0 }`. -/
def osNullSpace1975 : Submodule ℂ OrderedBorchersAlg where
  carrier := { x | ∀ y : OrderedBorchersAlg, osInner1975 E y x = 0 }
  zero_mem' := fun y => osInner1975_zero_right E y
  add_mem' := fun hx hy z => by rw [osInner1975_add_right, hx z, hy z, add_zero]
  smul_mem' := fun c _ hx z => by rw [osInner1975_smul_right, hx z, mul_zero]

lemma mem_osNullSpace1975_iff (x : OrderedBorchersAlg) :
    x ∈ osNullSpace1975 E ↔ osInner1975 E x x = 0 := by
  refine ⟨fun h => h x, fun h y => ?_⟩
  have hcs := osInner1975_cauchy_schwarz E y x
  rw [h, Complex.zero_re, mul_zero] at hcs
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (osInner1975 E y x)])

/-- Pre-Hilbert OS 1975 quotient `OrderedBorchersAlg ⧸ osNullSpace1975 E`. -/
def OSGNSQuot1975 := OrderedBorchersAlg ⧸ osNullSpace1975 E

instance instAddCommGroupOSGNSQuot1975 : AddCommGroup (OSGNSQuot1975 E) :=
  inferInstanceAs (AddCommGroup (OrderedBorchersAlg ⧸ osNullSpace1975 E))

instance instModuleOSGNSQuot1975 : Module ℂ (OSGNSQuot1975 E) :=
  inferInstanceAs (Module ℂ (OrderedBorchersAlg ⧸ osNullSpace1975 E))

def osQuotMk1975 : OrderedBorchersAlg →ₗ[ℂ] OSGNSQuot1975 E := (osNullSpace1975 E).mkQ

lemma osQuotMk1975_surjective : Function.Surjective (osQuotMk1975 E) := Submodule.mkQ_surjective _
lemma osQuotMk1975_eq_zero_iff (x : OrderedBorchersAlg) :
    osQuotMk1975 E x = 0 ↔ x ∈ osNullSpace1975 E :=
  Submodule.Quotient.mk_eq_zero _

def osQuotInner1975 : OSGNSQuot1975 E → OSGNSQuot1975 E → ℂ :=
  Quotient.lift₂ (osInner1975 E) fun x₁ y₁ x₂ y₂ hx hy => by
    have hx' : x₁ - x₂ ∈ osNullSpace1975 E := (Submodule.quotientRel_def _).mp hx
    have hy' : y₁ - y₂ ∈ osNullSpace1975 E := (Submodule.quotientRel_def _).mp hy
    have h1 : osInner1975 E x₁ y₁ - osInner1975 E x₁ y₂ = 0 := by rw [← osInner1975_sub_right]; exact hy' x₁
    have h2 : osInner1975 E x₁ y₂ - osInner1975 E x₂ y₂ = 0 := by
      rw [← osInner1975_sub_left, ← star_eq_zero, osInner1975_conj_symm]; exact hx' y₂
    linear_combination h1 + h2

@[instance_reducible]
def osQuotCore1975 : InnerProductSpace.Core ℂ (OSGNSQuot1975 E) where
  inner := osQuotInner1975 E
  conj_inner_symm x y := by
    obtain ⟨x, rfl⟩ := osQuotMk1975_surjective E x; obtain ⟨y, rfl⟩ := osQuotMk1975_surjective E y
    exact osInner1975_conj_symm E y x
  re_inner_nonneg x := by
    obtain ⟨x, rfl⟩ := osQuotMk1975_surjective E x; exact (osInner1975_self_im_re E x).2
  definite x hx := by
    obtain ⟨x, rfl⟩ := osQuotMk1975_surjective E x
    exact (osQuotMk1975_eq_zero_iff E x).mpr ((mem_osNullSpace1975_iff E x).mpr hx)
  add_left x y z := by
    obtain ⟨x, rfl⟩ := osQuotMk1975_surjective E x; obtain ⟨y, rfl⟩ := osQuotMk1975_surjective E y
    obtain ⟨z, rfl⟩ := osQuotMk1975_surjective E z; exact osInner1975_add_left E x y z
  smul_left x y c := by
    obtain ⟨x, rfl⟩ := osQuotMk1975_surjective E x; obtain ⟨y, rfl⟩ := osQuotMk1975_surjective E y
    exact osInner1975_smul_left E c x y

instance instNormedAddCommGroupOSGNSQuot1975 : NormedAddCommGroup (OSGNSQuot1975 E) :=
  (osQuotCore1975 E).toNormedAddCommGroup

instance instInnerProductSpaceOSGNSQuot1975 : InnerProductSpace ℂ (OSGNSQuot1975 E) :=
  InnerProductSpace.ofCore (osQuotCore1975 E).toCore

/-- **OS 1975 Hilbert Space:** Completion of the strictly time-ordered Borchers pre-Hilbert quotient. -/
abbrev OSHilbert1975 := UniformSpace.Completion (OSGNSQuot1975 E)

def osToHilbert1975 : OSGNSQuot1975 E →ₗᵢ[ℂ] OSHilbert1975 E where
  toLinearMap := (UniformSpace.Completion.toComplL (𝕜 := ℂ) (E := OSGNSQuot1975 E)).toLinearMap
  norm_map' x := UniformSpace.Completion.norm_coe x

/-- Canonical linear embedding of `OrderedBorchersAlg` into `OSHilbert1975 E` (with dense range). -/
def osEmbed1975 : OrderedBorchersAlg →ₗ[ℂ] OSHilbert1975 E :=
  (osToHilbert1975 E).toLinearMap.comp (osQuotMk1975 E)

/-- OS 1975 vacuum vector `Ω_OS = [1] ∈ OSHilbert1975 E`. -/
def osVac1975 : OSHilbert1975 E := osEmbed1975 E (osWordSingle1975 orderedNil)

lemma osEmbed1975_inner (x y : OrderedBorchersAlg) :
    ⟪osEmbed1975 E x, osEmbed1975 E y⟫_ℂ = osInner1975 E x y :=
  (osToHilbert1975 E).inner_map_map (osQuotMk1975 E x) (osQuotMk1975 E y)

lemma osEmbed1975_norm_sq (x : OrderedBorchersAlg) :
    ‖osEmbed1975 E x‖ ^ 2 = (osInner1975 E x x).re := by
  have h := congr_arg Complex.re (osEmbed1975_inner E x x)
  rwa [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] at h

lemma osVac1975_norm : ‖osVac1975 E‖ = 1 := by
  have hsq : ‖osVac1975 E‖ ^ 2 = 1 := by
    rw [osVac1975, osEmbed1975_norm_sq, osInner1975_wordSingle, E.evalOrderedPair_nil]; simp
  nlinarith [norm_nonneg (osVac1975 E)]

lemma denseRange_osEmbed1975 : DenseRange (osEmbed1975 E) := by
  have h1 : Set.range (osEmbed1975 E) = Set.range ((↑) : OSGNSQuot1975 E → OSHilbert1975 E) := by
    ext ψ; simp only [Set.mem_range, osEmbed1975, LinearMap.comp_apply]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨osQuotMk1975 E x, rfl⟩
    · rintro ⟨q, rfl⟩; obtain ⟨x, rfl⟩ := osQuotMk1975_surjective E q; exact ⟨x, rfl⟩
  change Dense (Set.range (osEmbed1975 E)); rw [h1]; exact UniformSpace.Completion.denseRange_coe

/-! ### Section 3: Commuting 3D Spatial Translation Unitaries `osSpaceU1975 E` -/

/-- Spatial translation action on `OrderedBorchersAlg`. -/
def osSpaceAlgAct1975 (a : Fin 3 → ℝ) : OrderedBorchersAlg →ₗ[ℂ] OrderedBorchersAlg :=
  Finsupp.lmapDomain ℂ ℂ (orderedShiftSpace a)

lemma osSpaceAlgAct1975_single (a : Fin 3 → ℝ) (w : OrderedOSWord) (c : ℂ) :
    osSpaceAlgAct1975 a (Finsupp.single w c) = Finsupp.single (orderedShiftSpace a w) c :=
  Finsupp.mapDomain_single

lemma osInner1975_osSpaceAlgAct (a : Fin 3 → ℝ) (x y : OrderedBorchersAlg) :
    osInner1975 E (osSpaceAlgAct1975 a x) (osSpaceAlgAct1975 a y) = osInner1975 E x y := by
  induction x using Finsupp.induction_linear with
  | zero => simp [osInner1975_zero_left]
  | add x₁ x₂ ih₁ ih₂ => simp only [map_add, osInner1975_add_left, ih₁, ih₂]
  | single u cu =>
    induction y using Finsupp.induction_linear with
    | zero => simp [osInner1975_zero_right]
    | add y₁ y₂ ih₁ ih₂ => simp only [map_add, osInner1975_add_right, ih₁, ih₂]
    | single v cv =>
      simp only [osSpaceAlgAct1975_single, osInner1975_single_single]
      congr 1
      have hlist : osWordReflect (orderedShiftSpace a u).1 ++ (orderedShiftSpace a v).1.map Subtype.val =
          (osWordReflect u.1 ++ v.1.map Subtype.val).map (euclidTransTestFn (euclidSpaceVec a)) := by
        simp only [orderedShiftSpace, osWordReflect, List.map_append, List.map_reverse, List.map_map]
        congr 1; congr 1
        refine List.map_congr_left fun f _ => ?_
        change thetaTestFn (euclidTransTestFn (euclidSpaceVec a) f.1) =
          euclidTransTestFn (euclidSpaceVec a) (thetaTestFn f.1)
        rw [thetaTestFn_euclidTrans, timeReflect4D_euclidSpaceVec]
      have hmem' : prodSchwartz (fun k : Fin ((osWordReflect u.1 ++ v.1.map Subtype.val).map
            (euclidTransTestFn (euclidSpaceVec a))).length =>
          ((osWordReflect u.1 ++ v.1.map Subtype.val).map (euclidTransTestFn (euclidSpaceVec a)))[k.1]) ∈
          ZeroAtCoincidences _ :=
        prodSchwartz_mem_zeroAtCoincidences_of_len_eq (congr_arg List.length hlist)
          (orderedReflectAppend_mem_zeroAtCoincidences (orderedShiftSpace a u) (orderedShiftSpace a v))
          (fun i => by
            have hget := congr_arg (fun l : List TestFn4D => l[i.1]?) hlist
            have hlt2 : i.1 < ((osWordReflect u.1 ++ v.1.map Subtype.val).map
                (euclidTransTestFn (euclidSpaceVec a))).length := congr_arg List.length hlist ▸ i.2
            simp only [List.getElem?_eq_getElem i.2, List.getElem?_eq_getElem hlt2, Option.some.injEq] at hget
            exact hget)
      have heq : evalOrderedPair E.S (orderedShiftSpace a u) (orderedShiftSpace a v) =
          evalS0List E.S ((osWordReflect u.1 ++ v.1.map Subtype.val).map (euclidTransTestFn (euclidSpaceVec a))) hmem' := by
        unfold evalOrderedPair evalS0List
        refine evalS0List_eq_of_len_eq E.S (congr_arg List.length hlist) _ _ _ hmem' fun i => ?_
        have hget := congr_arg (fun l : List TestFn4D => l[i.1]?) hlist
        have hlt2 : i.1 < ((osWordReflect u.1 ++ v.1.map Subtype.val).map
            (euclidTransTestFn (euclidSpaceVec a))).length := congr_arg List.length hlist ▸ i.2
        simp only [List.getElem?_eq_getElem i.2, List.getElem?_eq_getElem hlt2, Option.some.injEq] at hget
        exact hget
      rw [heq, E.evalS0List_trans (euclidSpaceVec a) _ (orderedReflectAppend_mem_zeroAtCoincidences u v) hmem']
      rfl

private def osSpaceUQuot1975 (a : Fin 3 → ℝ) : OSGNSQuot1975 E →ₗᵢ[ℂ] OSGNSQuot1975 E :=
  let hker : osNullSpace1975 E ≤ LinearMap.ker ((osQuotMk1975 E).comp (osSpaceAlgAct1975 a)) := fun x hx => by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, osQuotMk1975_eq_zero_iff, mem_osNullSpace1975_iff,
      osInner1975_osSpaceAlgAct, ← mem_osNullSpace1975_iff]; exact hx
  let U₀LM : OSGNSQuot1975 E →ₗ[ℂ] OSGNSQuot1975 E :=
    Submodule.liftQ (osNullSpace1975 E) ((osQuotMk1975 E).comp (osSpaceAlgAct1975 a)) hker
  { toLinearMap := U₀LM
    norm_map' := fun q => by
      obtain ⟨x, rfl⟩ := osQuotMk1975_surjective E q
      have hsq : ‖U₀LM (osQuotMk1975 E x)‖ ^ 2 = ‖osQuotMk1975 E x‖ ^ 2 := by
        have h1 : ⟪U₀LM (osQuotMk1975 E x), U₀LM (osQuotMk1975 E x)⟫_ℂ = ⟪osQuotMk1975 E x, osQuotMk1975 E x⟫_ℂ :=
          osInner1975_osSpaceAlgAct E a x x
        have hre := congr_arg (RCLike.re (K := ℂ)) h1
        simpa only [inner_self_eq_norm_sq] using hre
      nlinarith [norm_nonneg (U₀LM (osQuotMk1975 E x)), norm_nonneg (osQuotMk1975 E x)] }

/-- 3D spatial translation unitary `osSpaceU1975 E a : OSHilbert1975 E →ₗᵢ[ℂ] OSHilbert1975 E`. -/
def osSpaceU1975 (a : Fin 3 → ℝ) : OSHilbert1975 E →ₗᵢ[ℂ] OSHilbert1975 E :=
  let U₀ := osSpaceUQuot1975 E a
  let extU : OSHilbert1975 E → OSHilbert1975 E := UniformSpace.Completion.map U₀
  have hcont : Continuous extU := UniformSpace.Completion.continuous_map
  have hcoe (q : OSGNSQuot1975 E) : extU (q : OSHilbert1975 E) = (U₀ q : OSHilbert1975 E) :=
    UniformSpace.Completion.map_coe U₀.isometry.uniformContinuous q
  { toFun := extU
    map_add' := fun u v => UniformSpace.Completion.induction_on₂ u v
      (isClosed_eq (hcont.comp continuous_add) ((hcont.comp continuous_fst).add (hcont.comp continuous_snd)))
      fun x y => by
        change extU ((x : OSHilbert1975 E) + (y : OSHilbert1975 E)) = extU x + extU y
        rw [← UniformSpace.Completion.coe_add, hcoe, hcoe, hcoe, map_add, UniformSpace.Completion.coe_add]
    map_smul' := fun c u => UniformSpace.Completion.induction_on u
      (isClosed_eq (hcont.comp (continuous_const_smul c)) ((continuous_const_smul c).comp hcont))
      fun x => by
        change extU (c • (x : OSHilbert1975 E)) = c • extU x
        rw [← UniformSpace.Completion.coe_smul, hcoe, hcoe, map_smul, UniformSpace.Completion.coe_smul]
    norm_map' := fun u => UniformSpace.Completion.induction_on u
      (isClosed_eq (continuous_norm.comp hcont) continuous_norm) fun x => by
        change ‖extU x‖ = ‖(x : OSHilbert1975 E)‖
        rw [hcoe, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe, U₀.norm_map] }

lemma osSpaceU1975_embed (a : Fin 3 → ℝ) (x : OrderedBorchersAlg) :
    osSpaceU1975 E a (osEmbed1975 E x) = osEmbed1975 E (osSpaceAlgAct1975 a x) :=
  UniformSpace.Completion.map_coe (osSpaceUQuot1975 E a).isometry.uniformContinuous (osQuotMk1975 E x)

lemma orderedShiftSpace_zero (w : OrderedOSWord) : orderedShiftSpace 0 w = w :=
  Subtype.ext ((List.map_congr_left fun f _ => posShiftSpace_zero f).trans (List.map_id w.1))

lemma orderedShiftSpace_add (a b : Fin 3 → ℝ) (w : OrderedOSWord) :
    orderedShiftSpace a (orderedShiftSpace b w) = orderedShiftSpace (a + b) w :=
  Subtype.ext (by
    change (w.1.map (posShiftSpace b)).map (posShiftSpace a) = w.1.map (posShiftSpace (a + b))
    rw [List.map_map]; exact List.map_congr_left fun f _ => posShiftSpace_add a b f)

lemma osSpaceU1975_zero (ψ : OSHilbert1975 E) : osSpaceU1975 E 0 ψ = ψ := by
  refine (denseRange_osEmbed1975 E).induction_on ψ
    (isClosed_eq (osSpaceU1975 E 0).continuous continuous_id) fun x => ?_
  rw [osSpaceU1975_embed]
  refine congr_arg (osEmbed1975 E) ?_
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | single w c => rw [osSpaceAlgAct1975_single, orderedShiftSpace_zero]

lemma osSpaceU1975_add (a b : Fin 3 → ℝ) (ψ : OSHilbert1975 E) :
    osSpaceU1975 E (a + b) ψ = osSpaceU1975 E a (osSpaceU1975 E b ψ) := by
  refine (denseRange_osEmbed1975 E).induction_on ψ
    (isClosed_eq (osSpaceU1975 E (a + b)).continuous
      ((osSpaceU1975 E a).continuous.comp (osSpaceU1975 E b).continuous)) fun x => ?_
  rw [osSpaceU1975_embed, osSpaceU1975_embed, osSpaceU1975_embed]
  refine congr_arg (osEmbed1975 E) ?_
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | single w c =>
    rw [osSpaceAlgAct1975_single, osSpaceAlgAct1975_single, osSpaceAlgAct1975_single,
      orderedShiftSpace_add]

lemma osSpaceU1975_vac (a : Fin 3 → ℝ) : osSpaceU1975 E a (osVac1975 E) = osVac1975 E := by
  rw [osVac1975, osSpaceU1975_embed, osWordSingle1975, osSpaceAlgAct1975_single]
  have hnil : orderedShiftSpace a orderedNil = orderedNil := Subtype.ext (by simp [orderedShiftSpace, orderedNil])
  rw [hnil]

/-- Strong continuity of 3D spatial translations `a ↦ osSpaceU1975 E a ψ` on `OSHilbert1975 E`. -/
theorem osSpaceU1975_continuous (ψ : OSHilbert1975 E) :
    Continuous fun a : Fin 3 → ℝ => osSpaceU1975 E a ψ := by
  have hword_inner (w : OrderedOSWord) :
      Tendsto (fun a : Fin 3 → ℝ => ⟪osEmbed1975 E (osWordSingle1975 w),
          osSpaceU1975 E a (osEmbed1975 E (osWordSingle1975 w))⟫_ℂ)
        (𝓝 0) (𝓝 ⟪osEmbed1975 E (osWordSingle1975 w), osEmbed1975 E (osWordSingle1975 w)⟫_ℂ) := by
    let n : ℕ := w.1.length
    let f (a : Fin 3 → ℝ) : Fin (n + n) → TestFn4D :=
      Fin.append (fun i => thetaTestFn (w.1[n - 1 - i.1]'(by omega)).1)
        (fun j => euclidTransTestFn (euclidSpaceVec a) (w.1[j.1]).1)
    have hlen (a : Fin 3 → ℝ) :
        (osWordReflect w.1 ++ (orderedShiftSpace a w).1.map Subtype.val).length = n + n := by
      simp only [orderedShiftSpace, List.length_append, List.length_map, osWordReflect,
        List.length_reverse, n]
    have hslot (a : Fin 3 → ℝ)
        (i : Fin (osWordReflect w.1 ++ (orderedShiftSpace a w).1.map Subtype.val).length) :
        (osWordReflect w.1 ++ (orderedShiftSpace a w).1.map Subtype.val)[i.1] = f a (i.cast (hlen a)) := by
      by_cases hi : i.1 < n
      · have hlu : i.1 < (osWordReflect w.1).length := by simp [osWordReflect]; exact hi
        rw [List.getElem_append_left hlu, show i.cast (hlen a) = Fin.castAdd n ⟨i.1, hi⟩ from Fin.ext rfl]
        dsimp only [f]; rw [Fin.append_left]; simp [osWordReflect, n]
      · have hge : (osWordReflect w.1).length ≤ i.1 := by simp [osWordReflect]; omega
        have hi_lt : i.1 < n + n := (hlen a) ▸ i.2
        rw [List.getElem_append_right hge,
          show i.cast (hlen a) = Fin.natAdd n ⟨i.1 - n, by omega⟩ from Fin.ext (by simp; omega)]
        dsimp only [f]; rw [Fin.append_right]
        have hlen_ref : (osWordReflect w.1).length = n := by simp [osWordReflect, n]
        simp only [List.getElem_map, orderedShiftSpace, hlen_ref, posShiftSpace]
    have hmem (a : Fin 3 → ℝ) : prodSchwartz (f a) ∈ ZeroAtCoincidences (n + n) :=
      prodSchwartz_mem_zeroAtCoincidences_of_len_eq (hlen a)
        (orderedReflectAppend_mem_zeroAtCoincidences w (orderedShiftSpace a w)) (hslot a)
    have heq (a : Fin 3 → ℝ) :
        ⟪osEmbed1975 E (osWordSingle1975 w), osSpaceU1975 E a (osEmbed1975 E (osWordSingle1975 w))⟫_ℂ =
          E.S (n + n) ⟨prodSchwartz (f a), hmem a⟩ := by
      rw [osSpaceU1975_embed, osWordSingle1975, osSpaceAlgAct1975_single, osEmbed1975_inner,
        osInner1975_single_single, star_one, one_mul, one_mul]
      unfold evalOrderedPair
      exact evalS0List_eq_of_len_eq E.S (hlen a) _ (f a) _ (hmem a) (hslot a)
    have hval0 : ⟪osEmbed1975 E (osWordSingle1975 w), osEmbed1975 E (osWordSingle1975 w)⟫_ℂ =
        E.S (n + n) ⟨prodSchwartz (f 0), hmem 0⟩ := by
      rw [← heq 0, osSpaceU1975_zero]
    rw [hval0]; simp_rw [heq]
    have hvec_cont : Continuous euclidSpaceVec := continuous_pi fun μ => by
      fin_cases μ
      · exact continuous_const
      · exact continuous_apply 0
      · exact continuous_apply 1
      · exact continuous_apply 2
    have hf_cont : Continuous f := continuous_pi fun k =>
      Fin.addCases (fun i => by simpa only [f, Fin.append_left] using continuous_const)
        (fun j => by
          simp only [f, Fin.append_right, euclidTransTestFn]
          exact (continuous_poincareTrans_testFn (w.1[j.1]).1).comp hvec_cont) k
    have hsub_cont : Continuous (fun a : Fin 3 → ℝ => (⟨prodSchwartz (f a), hmem a⟩ : S0Config (n + n))) :=
      (continuous_prodSchwartz.comp hf_cont).subtype_mk hmem
    exact ((E.S (n + n)).continuous.comp hsub_cont).tendsto 0
  have hword_tend (w : OrderedOSWord) :
      Tendsto (fun a : Fin 3 → ℝ => osSpaceU1975 E a (osEmbed1975 E (osWordSingle1975 w)))
        (𝓝 0) (𝓝 (osEmbed1975 E (osWordSingle1975 w))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq (a : Fin 3 → ℝ) :
        ‖osSpaceU1975 E a (osEmbed1975 E (osWordSingle1975 w)) - osEmbed1975 E (osWordSingle1975 w)‖ ^ 2 =
          2 * (‖osEmbed1975 E (osWordSingle1975 w)‖ ^ 2 -
            (⟪osEmbed1975 E (osWordSingle1975 w),
              osSpaceU1975 E a (osEmbed1975 E (osWordSingle1975 w))⟫_ℂ).re) := by
      have h := norm_sub_sq (𝕜 := ℂ) (osSpaceU1975 E a (osEmbed1975 E (osWordSingle1975 w)))
        (osEmbed1975 E (osWordSingle1975 w))
      rw [(osSpaceU1975 E a).norm_map, RCLike.re_eq_complex_re, ← inner_conj_symm, Complex.conj_re] at h
      linarith
    have hre : Tendsto (fun a : Fin 3 → ℝ =>
        2 * (‖osEmbed1975 E (osWordSingle1975 w)‖ ^ 2 -
          (⟪osEmbed1975 E (osWordSingle1975 w),
            osSpaceU1975 E a (osEmbed1975 E (osWordSingle1975 w))⟫_ℂ).re))
        (𝓝 0) (𝓝 0) := by
      have h1 := (Complex.continuous_re.tendsto _).comp (hword_inner w)
      have hself : (⟪osEmbed1975 E (osWordSingle1975 w), osEmbed1975 E (osWordSingle1975 w)⟫_ℂ).re =
          ‖osEmbed1975 E (osWordSingle1975 w)‖ ^ 2 := by
        rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
      rw [hself] at h1
      have h2 := ((tendsto_const_nhds (x := ‖osEmbed1975 E (osWordSingle1975 w)‖ ^ 2)).sub h1).const_mul (2 : ℝ)
      rw [sub_self, mul_zero] at h2
      exact h2
    rw [Metric.tendsto_nhds] at hre ⊢
    intro ε hε
    filter_upwards [hre (ε ^ 2) (sq_pos_of_pos hε)] with a ha
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    rw [Real.dist_eq, sub_zero, ← hsq a, abs_of_nonneg (sq_nonneg _)] at ha
    nlinarith [norm_nonneg (osSpaceU1975 E a (osEmbed1975 E (osWordSingle1975 w)) -
      osEmbed1975 E (osWordSingle1975 w))]
  have halg_tend (x : OrderedBorchersAlg) :
      Tendsto (fun a : Fin 3 → ℝ => osSpaceU1975 E a (osEmbed1975 E x)) (𝓝 0) (𝓝 (osEmbed1975 E x)) := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ ih₁ ih₂ => simpa only [map_add] using ih₁.add ih₂
    | single w c =>
      rw [show Finsupp.single w c = c • osWordSingle1975 w by simp [osWordSingle1975]]
      simpa only [map_smul] using (hword_tend w).const_smul c
  have hpsi_at0 : Tendsto (fun a : Fin 3 → ℝ => osSpaceU1975 E a ψ) (𝓝 0) (𝓝 ψ) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨_, hdist, ⟨x, rfl⟩⟩ := Metric.dense_iff.mp (denseRange_osEmbed1975 E) ψ (ε / 3) (by positivity)
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hdist
    filter_upwards [Metric.tendsto_nhds.mp (halg_tend x) (ε / 3) (by positivity)] with a ha
    rw [dist_eq_norm] at ha ⊢
    have h1 := norm_sub_le_norm_sub_add_norm_sub (osSpaceU1975 E a ψ) (osSpaceU1975 E a (osEmbed1975 E x)) ψ
    have h2 := norm_sub_le_norm_sub_add_norm_sub (osSpaceU1975 E a (osEmbed1975 E x)) (osEmbed1975 E x) ψ
    rw [← map_sub, (osSpaceU1975 E a).norm_map] at h1
    rw [norm_sub_rev (osEmbed1975 E x) ψ] at h2
    linarith
  rw [continuous_iff_continuousAt]; intro a₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hshift (a : Fin 3 → ℝ) : ‖osSpaceU1975 E a ψ - osSpaceU1975 E a₀ ψ‖ = ‖osSpaceU1975 E (a - a₀) ψ - ψ‖ := by
    have hm : osSpaceU1975 E a ψ = osSpaceU1975 E a₀ (osSpaceU1975 E (a - a₀) ψ) := by
      rw [← osSpaceU1975_add, add_sub_cancel]
    rw [hm, ← map_sub, (osSpaceU1975 E a₀).norm_map]
  simp_rw [hshift]
  exact (tendsto_iff_norm_sub_tendsto_zero.mp hpsi_at0).comp
    (by simpa only [sub_self] using (continuous_sub_right a₀).tendsto a₀)

end OS1975GNS

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
