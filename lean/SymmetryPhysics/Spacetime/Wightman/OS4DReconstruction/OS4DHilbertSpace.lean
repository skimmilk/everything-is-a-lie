/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAxioms
import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# Unconditional 4D Osterwalder–Schrader Hilbert Space and 3D Spatial Translation Unitaries

For EVERY 4D Osterwalder–Schrader Schwinger system `E : OSSchwingerSystem4D`, constructs directly
from `(E0)`, `(E1)`, and `(E2)`:

1. **OS Sesquilinear Form (`osInner E`):** Proves conjugate symmetry (via complex polarization) and
   Cauchy–Schwarz directly from reflection positivity `(E2)`.
2. **OS Hilbert Space & Unit Vacuum (`OSHilbert E`, `osEmbed E`, `osVac E`):** Quotients the
   positive-time Borchers algebra `OSBorchersAlg` by `osNullSpace E` and completes to the complex
   Hilbert space `OSHilbert E` with unit vacuum `osVac E` and dense range `denseRange_osEmbed E`.
3. **Commuting 3D Spatial Translation Unitaries (`osSpaceU E`):** Constructs the strongly
   continuous unitary representation `a ↦ osSpaceU E a : OSHilbert E →ₗᵢ[ℂ] OSHilbert E` of
   `(ℝ³, +)` fixing `osVac E`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
open MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace

noncomputable section

/-! ### Section 1: Positive-Time Borchers Algebra and OS Sesquilinear Form -/

/-- Formal finite `ℂ`-linear combinations of positive-time Euclidean Borchers words. -/
abbrev OSBorchersAlg := OSWord →₀ ℂ

/-- Single basis word in `OSBorchersAlg`. -/
def osWordSingle (w : OSWord) : OSBorchersAlg := Finsupp.single w 1

/-- OS sesquilinear form `⟪x, y⟫_OS` (conjugate-linear in `x`, linear in `y`). -/
def osInner (E : OSSchwingerSystem4D) (x y : OSBorchersAlg) : ℂ :=
  x.sum fun u cu => y.sum fun v cv =>
    star cu * cv * evalSchwingerList E.S (osWordReflect u ++ v.map Subtype.val)

section OSGNS

variable (E : OSSchwingerSystem4D)

lemma osInner_single_single (u v : OSWord) (cu cv : ℂ) :
    osInner E (Finsupp.single u cu) (Finsupp.single v cv) =
      star cu * cv * evalSchwingerList E.S (osWordReflect u ++ v.map Subtype.val) := by
  unfold osInner
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]

lemma osInner_wordSingle (u v : OSWord) :
    osInner E (osWordSingle u) (osWordSingle v) =
      evalSchwingerList E.S (osWordReflect u ++ v.map Subtype.val) := by
  simp [osWordSingle, osInner_single_single]

lemma osInner_zero_left (y : OSBorchersAlg) : osInner E 0 y = 0 := by simp [osInner]
lemma osInner_zero_right (x : OSBorchersAlg) : osInner E x 0 = 0 := by simp [osInner]

lemma osInner_add_left (x₁ x₂ y : OSBorchersAlg) :
    osInner E (x₁ + x₂) y = osInner E x₁ y + osInner E x₂ y := by
  unfold osInner
  rw [Finsupp.sum_add_index' (fun _ => by simp) fun w c₁ c₂ => by
    rw [← Finsupp.sum_add]; exact Finsupp.sum_congr fun _ _ => by simp [star_add]; ring]

lemma osInner_add_right (x y₁ y₂ : OSBorchersAlg) :
    osInner E x (y₁ + y₂) = osInner E x y₁ + osInner E x y₂ := by
  unfold osInner
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun _ _ => ?_
  rw [Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by ring]

lemma osInner_smul_left (c : ℂ) (x y : OSBorchersAlg) :
    osInner E (c • x) y = star c * osInner E x y := by
  unfold osInner
  rw [Finsupp.sum_smul_index' (fun _ => by simp [Finsupp.sum]), Finsupp.mul_sum]
  refine Finsupp.sum_congr fun _ _ => ?_
  rw [Finsupp.mul_sum]
  exact Finsupp.sum_congr fun _ _ => by simp [smul_eq_mul, star_mul']; ring

lemma osInner_smul_right (c : ℂ) (x y : OSBorchersAlg) :
    osInner E x (c • y) = c * osInner E x y := by
  unfold osInner
  rw [Finsupp.mul_sum]
  refine Finsupp.sum_congr fun _ _ => ?_
  rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.mul_sum]
  exact Finsupp.sum_congr fun _ _ => by ring

lemma osInner_sub_left (x₁ x₂ y : OSBorchersAlg) :
    osInner E (x₁ - x₂) y = osInner E x₁ y - osInner E x₂ y := by
  rw [sub_eq_add_neg, osInner_add_left, ← neg_one_smul ℂ x₂, osInner_smul_left]; simp; ring

lemma osInner_sub_right (x y₁ y₂ : OSBorchersAlg) :
    osInner E x (y₁ - y₂) = osInner E x y₁ - osInner E x y₂ := by
  rw [sub_eq_add_neg, osInner_add_right, ← neg_one_smul ℂ y₂, osInner_smul_right]; simp; ring

lemma osInner_self_im_re (x : OSBorchersAlg) :
    (osInner E x x).im = 0 ∧ 0 ≤ (osInner E x x).re := by
  classical
  let s : Finset OSWord := x.support
  let e : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let w : Fin s.card → OSWord := fun i => (e i).1
  let c : Fin s.card → ℂ := fun i => x (w i)
  have hsum : osInner E x x = ∑ i : Fin s.card, ∑ j : Fin s.card,
      star (c i) * c j * evalSchwingerList E.S (osWordReflect (w i) ++ (w j).map Subtype.val) := by
    change ∑ u ∈ s, ∑ v ∈ s,
        star (x u) * x v * evalSchwingerList E.S (osWordReflect u ++ v.map Subtype.val) = _
    rw [← Finset.sum_coe_sort s, ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_coe_sort s, ← Equiv.sum_comp e]
  rw [hsum]
  exact E.reflection_positive s.card w c

lemma osInner_self_eq_re (x : OSBorchersAlg) : osInner E x x = ((osInner E x x).re : ℂ) :=
  Complex.ext rfl (osInner_self_im_re E x).1

/-- Conjugate symmetry of `osInner E` derived purely from reflection positivity `(E2)` via
complex polarization. -/
lemma osInner_conj_symm (x y : OSBorchersAlg) : star (osInner E x y) = osInner E y x := by
  have h1 := (osInner_self_im_re E (x + y)).1
  have h2 := (osInner_self_im_re E (x + I • y)).1
  have hx := (osInner_self_im_re E x).1
  have hy := (osInner_self_im_re E y).1
  rw [osInner_add_left, osInner_add_right, osInner_add_right] at h1
  rw [osInner_add_left, osInner_add_right, osInner_add_right, osInner_smul_left, osInner_smul_left,
    osInner_smul_right, osInner_smul_right, Complex.star_def, Complex.conj_I] at h2
  have hII : (-I) * (I * osInner E y y) = osInner E y y := by linear_combination -osInner E y y * Complex.I_sq
  rw [hII] at h2
  simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.neg_re,
    Complex.neg_im, zero_mul, one_mul, zero_add, add_zero, neg_zero, hx, hy] at h1 h2
  have hre : (osInner E x y).re = (osInner E y x).re := by linarith
  have him : -(osInner E x y).im = (osInner E y x).im := by linarith
  exact Complex.ext (by simp [hre]) (by simp [him])

/-- Cauchy–Schwarz inequality for `osInner E`. -/
lemma osInner_cauchy_schwarz (x y : OSBorchersAlg) :
    ‖osInner E x y‖ ^ 2 ≤ (osInner E x x).re * (osInner E y y).re := by
  set z : ℂ := osInner E x y
  set a : ℝ := (osInner E x x).re
  set b : ℝ := (osInner E y y).re
  have ha : 0 ≤ a := (osInner_self_im_re E x).2
  have hb : 0 ≤ b := (osInner_self_im_re E y).2
  have hquad (t : ℝ) : 0 ≤ b * t ^ 2 - 2 * ‖z‖ ^ 2 * t + a * ‖z‖ ^ 2 := by
    have hnn := (osInner_self_im_re E (z • x - (t : ℂ) • y)).2
    have hexp : osInner E (z • x - (t : ℂ) • y) (z • x - (t : ℂ) • y) =
        ((b * t ^ 2 - 2 * ‖z‖ ^ 2 * t + a * ‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [osInner_sub_left, osInner_sub_right, osInner_sub_right,
        osInner_smul_left, osInner_smul_left, osInner_smul_left, osInner_smul_left,
        osInner_smul_right, osInner_smul_right, osInner_smul_right, osInner_smul_right]
      have hyx : osInner E y x = star z := (osInner_conj_symm E x y).symm
      rw [hyx, osInner_self_eq_re E x, osInner_self_eq_re E y]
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

/-! ### Section 2: OS GNS Quotient and Hilbert Space Completion -/

/-- OS GNS null space `N_E = { x | ∀ y, osInner E y x = 0 }`. -/
def osNullSpace : Submodule ℂ OSBorchersAlg where
  carrier := { x | ∀ y : OSBorchersAlg, osInner E y x = 0 }
  zero_mem' := fun y => osInner_zero_right E y
  add_mem' := fun hx hy z => by rw [osInner_add_right, hx z, hy z, add_zero]
  smul_mem' := fun c _ hx z => by rw [osInner_smul_right, hx z, mul_zero]

lemma mem_osNullSpace_iff (x : OSBorchersAlg) : x ∈ osNullSpace E ↔ osInner E x x = 0 := by
  refine ⟨fun h => h x, fun h y => ?_⟩
  have hcs := osInner_cauchy_schwarz E y x
  rw [h, Complex.zero_re, mul_zero] at hcs
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (osInner E y x)])

/-- Pre-Hilbert OS quotient `OSBorchersAlg ⧸ osNullSpace E`. -/
def OSGNSQuot := OSBorchersAlg ⧸ osNullSpace E

instance instAddCommGroupOSGNSQuot : AddCommGroup (OSGNSQuot E) :=
  inferInstanceAs (AddCommGroup (OSBorchersAlg ⧸ osNullSpace E))

instance instModuleOSGNSQuot : Module ℂ (OSGNSQuot E) :=
  inferInstanceAs (Module ℂ (OSBorchersAlg ⧸ osNullSpace E))

def osQuotMk : OSBorchersAlg →ₗ[ℂ] OSGNSQuot E := (osNullSpace E).mkQ

lemma osQuotMk_surjective : Function.Surjective (osQuotMk E) := Submodule.mkQ_surjective _
lemma osQuotMk_eq_zero_iff (x : OSBorchersAlg) : osQuotMk E x = 0 ↔ x ∈ osNullSpace E :=
  Submodule.Quotient.mk_eq_zero _

def osQuotInner : OSGNSQuot E → OSGNSQuot E → ℂ :=
  Quotient.lift₂ (osInner E) fun x₁ y₁ x₂ y₂ hx hy => by
    have hx' : x₁ - x₂ ∈ osNullSpace E := (Submodule.quotientRel_def _).mp hx
    have hy' : y₁ - y₂ ∈ osNullSpace E := (Submodule.quotientRel_def _).mp hy
    have h1 : osInner E x₁ y₁ - osInner E x₁ y₂ = 0 := by rw [← osInner_sub_right]; exact hy' x₁
    have h2 : osInner E x₁ y₂ - osInner E x₂ y₂ = 0 := by
      rw [← osInner_sub_left, ← star_eq_zero, osInner_conj_symm]; exact hx' y₂
    linear_combination h1 + h2

@[instance_reducible]
def osQuotCore : InnerProductSpace.Core ℂ (OSGNSQuot E) where
  inner := osQuotInner E
  conj_inner_symm x y := by
    obtain ⟨x, rfl⟩ := osQuotMk_surjective E x; obtain ⟨y, rfl⟩ := osQuotMk_surjective E y
    exact osInner_conj_symm E y x
  re_inner_nonneg x := by
    obtain ⟨x, rfl⟩ := osQuotMk_surjective E x; exact (osInner_self_im_re E x).2
  definite x hx := by
    obtain ⟨x, rfl⟩ := osQuotMk_surjective E x
    exact (osQuotMk_eq_zero_iff E x).mpr ((mem_osNullSpace_iff E x).mpr hx)
  add_left x y z := by
    obtain ⟨x, rfl⟩ := osQuotMk_surjective E x; obtain ⟨y, rfl⟩ := osQuotMk_surjective E y
    obtain ⟨z, rfl⟩ := osQuotMk_surjective E z; exact osInner_add_left E x y z
  smul_left x y c := by
    obtain ⟨x, rfl⟩ := osQuotMk_surjective E x; obtain ⟨y, rfl⟩ := osQuotMk_surjective E y
    exact osInner_smul_left E c x y

instance instNormedAddCommGroupOSGNSQuot : NormedAddCommGroup (OSGNSQuot E) :=
  (osQuotCore E).toNormedAddCommGroup

instance instInnerProductSpaceOSGNSQuot : InnerProductSpace ℂ (OSGNSQuot E) :=
  InnerProductSpace.ofCore (osQuotCore E).toCore

/-- **OS Hilbert Space:** Completion of the positive-time Borchers pre-Hilbert quotient. -/
abbrev OSHilbert := UniformSpace.Completion (OSGNSQuot E)

def osToHilbert : OSGNSQuot E →ₗᵢ[ℂ] OSHilbert E where
  toLinearMap := (UniformSpace.Completion.toComplL (𝕜 := ℂ) (E := OSGNSQuot E)).toLinearMap
  norm_map' x := UniformSpace.Completion.norm_coe x

/-- Canonical linear embedding of `OSBorchersAlg` into `OSHilbert E` (with dense range). -/
def osEmbed : OSBorchersAlg →ₗ[ℂ] OSHilbert E :=
  (osToHilbert E).toLinearMap.comp (osQuotMk E)

/-- OS vacuum vector `Ω_OS = [1] ∈ OSHilbert E`. -/
def osVac : OSHilbert E := osEmbed E (osWordSingle [])

lemma osEmbed_inner (x y : OSBorchersAlg) : ⟪osEmbed E x, osEmbed E y⟫_ℂ = osInner E x y :=
  (osToHilbert E).inner_map_map (osQuotMk E x) (osQuotMk E y)

lemma osEmbed_norm_sq (x : OSBorchersAlg) : ‖osEmbed E x‖ ^ 2 = (osInner E x x).re := by
  have h := congr_arg Complex.re (osEmbed_inner E x x)
  rwa [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] at h

lemma osVac_norm : ‖osVac E‖ = 1 := by
  have hsq : ‖osVac E‖ ^ 2 = 1 := by
    rw [osVac, osEmbed_norm_sq, osInner_wordSingle]
    change (evalSchwingerList E.S []).re = 1
    rw [E.evalSchwingerList_nil]; simp
  nlinarith [norm_nonneg (osVac E)]

lemma denseRange_osEmbed : DenseRange (osEmbed E) := by
  have h1 : Set.range (osEmbed E) = Set.range ((↑) : OSGNSQuot E → OSHilbert E) := by
    ext ψ; simp only [Set.mem_range, osEmbed, LinearMap.comp_apply]
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨osQuotMk E x, rfl⟩
    · rintro ⟨q, rfl⟩; obtain ⟨x, rfl⟩ := osQuotMk_surjective E q; exact ⟨x, rfl⟩
  change Dense (Set.range (osEmbed E)); rw [h1]; exact UniformSpace.Completion.denseRange_coe

/-! ### Section 3: Commuting 3D Spatial Translation Unitaries `osSpaceU E` -/

/-- Spatial translation action on `OSBorchersAlg`. -/
def osSpaceAlgAct (a : Fin 3 → ℝ) : OSBorchersAlg →ₗ[ℂ] OSBorchersAlg :=
  Finsupp.lmapDomain ℂ ℂ (fun w : OSWord => w.map (posShiftSpace a))

lemma osSpaceAlgAct_single (a : Fin 3 → ℝ) (w : OSWord) (c : ℂ) :
    osSpaceAlgAct a (Finsupp.single w c) = Finsupp.single (w.map (posShiftSpace a)) c :=
  Finsupp.mapDomain_single

lemma osInner_osSpaceAlgAct (a : Fin 3 → ℝ) (x y : OSBorchersAlg) :
    osInner E (osSpaceAlgAct a x) (osSpaceAlgAct a y) = osInner E x y := by
  induction x using Finsupp.induction_linear with
  | zero => simp [osInner_zero_left]
  | add x₁ x₂ ih₁ ih₂ => simp only [map_add, osInner_add_left, ih₁, ih₂]
  | single u cu =>
    induction y using Finsupp.induction_linear with
    | zero => simp [osInner_zero_right]
    | add y₁ y₂ ih₁ ih₂ => simp only [map_add, osInner_add_right, ih₁, ih₂]
    | single v cv =>
      simp only [osSpaceAlgAct_single, osInner_single_single]
      congr 1
      have hlist : osWordReflect (u.map (posShiftSpace a)) ++ (v.map (posShiftSpace a)).map Subtype.val =
          (osWordReflect u ++ v.map Subtype.val).map (euclidTransTestFn (euclidSpaceVec a)) := by
        simp only [osWordReflect, List.map_append, List.map_reverse, List.map_map]
        congr 1
        congr 1
        refine List.map_congr_left fun f _ => ?_
        change thetaTestFn (euclidTransTestFn (euclidSpaceVec a) f.1) =
          euclidTransTestFn (euclidSpaceVec a) (thetaTestFn f.1)
        rw [thetaTestFn_euclidTrans, timeReflect4D_euclidSpaceVec]
      rw [hlist, E.evalSchwingerList_trans]

private def osSpaceUQuot (a : Fin 3 → ℝ) : OSGNSQuot E →ₗᵢ[ℂ] OSGNSQuot E :=
  let hker : osNullSpace E ≤ LinearMap.ker ((osQuotMk E).comp (osSpaceAlgAct a)) := fun x hx => by
    rw [LinearMap.mem_ker, LinearMap.comp_apply, osQuotMk_eq_zero_iff, mem_osNullSpace_iff,
      osInner_osSpaceAlgAct, ← mem_osNullSpace_iff]; exact hx
  let U₀LM : OSGNSQuot E →ₗ[ℂ] OSGNSQuot E :=
    Submodule.liftQ (osNullSpace E) ((osQuotMk E).comp (osSpaceAlgAct a)) hker
  { toLinearMap := U₀LM
    norm_map' := fun q => by
      obtain ⟨x, rfl⟩ := osQuotMk_surjective E q
      have hsq : ‖U₀LM (osQuotMk E x)‖ ^ 2 = ‖osQuotMk E x‖ ^ 2 := by
        have h1 : ⟪U₀LM (osQuotMk E x), U₀LM (osQuotMk E x)⟫_ℂ = ⟪osQuotMk E x, osQuotMk E x⟫_ℂ :=
          osInner_osSpaceAlgAct E a x x
        have hre := congr_arg (RCLike.re (K := ℂ)) h1
        simpa only [inner_self_eq_norm_sq] using hre
      nlinarith [norm_nonneg (U₀LM (osQuotMk E x)), norm_nonneg (osQuotMk E x)] }

/-- 3D spatial translation unitary `osSpaceU E a : OSHilbert E →ₗᵢ[ℂ] OSHilbert E`. -/
def osSpaceU (a : Fin 3 → ℝ) : OSHilbert E →ₗᵢ[ℂ] OSHilbert E :=
  let U₀ := osSpaceUQuot E a
  let extU : OSHilbert E → OSHilbert E := UniformSpace.Completion.map U₀
  have hcont : Continuous extU := UniformSpace.Completion.continuous_map
  have hcoe (q : OSGNSQuot E) : extU (q : OSHilbert E) = (U₀ q : OSHilbert E) :=
    UniformSpace.Completion.map_coe U₀.isometry.uniformContinuous q
  { toFun := extU
    map_add' := fun u v => UniformSpace.Completion.induction_on₂ u v
      (isClosed_eq (hcont.comp continuous_add) ((hcont.comp continuous_fst).add (hcont.comp continuous_snd)))
      fun x y => by
        change extU ((x : OSHilbert E) + (y : OSHilbert E)) = extU x + extU y
        rw [← UniformSpace.Completion.coe_add, hcoe, hcoe, hcoe, map_add, UniformSpace.Completion.coe_add]
    map_smul' := fun c u => UniformSpace.Completion.induction_on u
      (isClosed_eq (hcont.comp (continuous_const_smul c)) ((continuous_const_smul c).comp hcont))
      fun x => by
        change extU (c • (x : OSHilbert E)) = c • extU x
        rw [← UniformSpace.Completion.coe_smul, hcoe, hcoe, map_smul, UniformSpace.Completion.coe_smul]
    norm_map' := fun u => UniformSpace.Completion.induction_on u
      (isClosed_eq (continuous_norm.comp hcont) continuous_norm) fun x => by
        change ‖extU x‖ = ‖(x : OSHilbert E)‖
        rw [hcoe, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe, U₀.norm_map] }

lemma osSpaceU_embed (a : Fin 3 → ℝ) (x : OSBorchersAlg) :
    osSpaceU E a (osEmbed E x) = osEmbed E (osSpaceAlgAct a x) :=
  UniformSpace.Completion.map_coe (osSpaceUQuot E a).isometry.uniformContinuous (osQuotMk E x)

lemma osSpaceU_zero (ψ : OSHilbert E) : osSpaceU E 0 ψ = ψ := by
  refine (denseRange_osEmbed E).induction_on ψ (isClosed_eq (osSpaceU E 0).continuous continuous_id) fun x => ?_
  rw [osSpaceU_embed]; congr 1
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | single w c =>
    rw [osSpaceAlgAct_single]
    congr 1
    exact (List.map_congr_left fun f _ => posShiftSpace_zero f).trans (List.map_id w)

lemma osSpaceU_add (a b : Fin 3 → ℝ) (ψ : OSHilbert E) :
    osSpaceU E (a + b) ψ = osSpaceU E a (osSpaceU E b ψ) := by
  refine (denseRange_osEmbed E).induction_on ψ
    (isClosed_eq (osSpaceU E (a + b)).continuous ((osSpaceU E a).continuous.comp (osSpaceU E b).continuous)) fun x => ?_
  rw [osSpaceU_embed, osSpaceU_embed, osSpaceU_embed]; congr 1
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | single w c =>
    rw [osSpaceAlgAct_single, osSpaceAlgAct_single, osSpaceAlgAct_single]
    congr 1; rw [List.map_map]; exact List.map_congr_left fun f _ => (posShiftSpace_add a b f).symm

lemma osSpaceU_vac (a : Fin 3 → ℝ) : osSpaceU E a (osVac E) = osVac E := by
  rw [osVac, osSpaceU_embed]; simp [osWordSingle, osSpaceAlgAct_single]

/-- Strong continuity of 3D spatial translations `a ↦ osSpaceU E a ψ` on `OSHilbert E`. -/
theorem osSpaceU_continuous (ψ : OSHilbert E) : Continuous fun a : Fin 3 → ℝ => osSpaceU E a ψ := by
  have hword_inner (w : OSWord) :
      Tendsto (fun a : Fin 3 → ℝ => ⟪osEmbed E (osWordSingle w), osSpaceU E a (osEmbed E (osWordSingle w))⟫_ℂ)
        (𝓝 0) (𝓝 ⟪osEmbed E (osWordSingle w), osEmbed E (osWordSingle w)⟫_ℂ) := by
    let n : ℕ := w.length
    let f (a : Fin 3 → ℝ) : Fin (n + n) → TestFn4D :=
      Fin.append (fun i => thetaTestFn (w[n - 1 - i.1]'(by omega)).1)
        (fun j => euclidTransTestFn (euclidSpaceVec a) (w[j.1]).1)
    have heq (a : Fin 3 → ℝ) :
        ⟪osEmbed E (osWordSingle w), osSpaceU E a (osEmbed E (osWordSingle w))⟫_ℂ =
          E.S (n + n) (prodSchwartz (f a)) := by
      rw [osSpaceU_embed, osWordSingle, osSpaceAlgAct_single, osEmbed_inner, osInner_single_single,
        star_one, one_mul, one_mul]
      unfold evalSchwingerList
      have hlen : (osWordReflect w ++ (w.map (posShiftSpace a)).map Subtype.val).length = n + n := by
        simp only [List.length_append, List.length_map, osWordReflect, List.length_reverse, n]
      refine evalSchwingerList_eq_of_len_eq E.S hlen _ (f a) fun i => ?_
      by_cases hi : i.1 < n
      · have hlu : i.1 < (osWordReflect w).length := by simp [osWordReflect]; exact hi
        rw [List.getElem_append_left hlu, show i.cast hlen = Fin.castAdd n ⟨i.1, hi⟩ from Fin.ext rfl]
        dsimp only [f]; rw [Fin.append_left]; simp [osWordReflect, n]
      · have hge : (osWordReflect w).length ≤ i.1 := by simp [osWordReflect]; omega
        rw [List.getElem_append_right hge,
          show i.cast hlen = Fin.natAdd n ⟨i.1 - n, by omega⟩ from Fin.ext (by simp; omega)]
        dsimp only [f]; rw [Fin.append_right]
        have hlen_ref : (osWordReflect w).length = n := by simp [osWordReflect, n]
        simp only [List.getElem_map, hlen_ref, posShiftSpace]
    have hval0 : ⟪osEmbed E (osWordSingle w), osEmbed E (osWordSingle w)⟫_ℂ = E.S (n + n) (prodSchwartz (f 0)) := by
      rw [← heq 0, osSpaceU_zero]
    rw [hval0]; simp_rw [heq]
    have hvec_cont : Continuous euclidSpaceVec := continuous_pi fun μ => by
      fin_cases μ
      · exact continuous_const
      · exact continuous_apply 0
      · exact continuous_apply 1
      · exact continuous_apply 2
    refine ((continuous_temperedDist_prodSchwartz (E.S (n + n))).comp (continuous_pi fun k => ?_)).tendsto 0
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simpa only [f, Fin.append_left] using continuous_const
    · simp only [f, Fin.append_right, euclidTransTestFn]
      exact (continuous_poincareTrans_testFn (w[j.1]).1).comp hvec_cont
  have hword_tend (w : OSWord) :
      Tendsto (fun a : Fin 3 → ℝ => osSpaceU E a (osEmbed E (osWordSingle w)))
        (𝓝 0) (𝓝 (osEmbed E (osWordSingle w))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq (a : Fin 3 → ℝ) :
        ‖osSpaceU E a (osEmbed E (osWordSingle w)) - osEmbed E (osWordSingle w)‖ ^ 2 =
          2 * (‖osEmbed E (osWordSingle w)‖ ^ 2 -
            (⟪osEmbed E (osWordSingle w), osSpaceU E a (osEmbed E (osWordSingle w))⟫_ℂ).re) := by
      have h := norm_sub_sq (𝕜 := ℂ) (osSpaceU E a (osEmbed E (osWordSingle w))) (osEmbed E (osWordSingle w))
      rw [(osSpaceU E a).norm_map, RCLike.re_eq_complex_re, ← inner_conj_symm, Complex.conj_re] at h
      linarith
    have hre : Tendsto (fun a : Fin 3 → ℝ =>
        2 * (‖osEmbed E (osWordSingle w)‖ ^ 2 -
          (⟪osEmbed E (osWordSingle w), osSpaceU E a (osEmbed E (osWordSingle w))⟫_ℂ).re))
        (𝓝 0) (𝓝 0) := by
      have h1 := (Complex.continuous_re.tendsto _).comp (hword_inner w)
      have hself : (⟪osEmbed E (osWordSingle w), osEmbed E (osWordSingle w)⟫_ℂ).re =
          ‖osEmbed E (osWordSingle w)‖ ^ 2 := by
        rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
      rw [hself] at h1
      have h2 := ((tendsto_const_nhds (x := ‖osEmbed E (osWordSingle w)‖ ^ 2)).sub h1).const_mul (2 : ℝ)
      rw [sub_self, mul_zero] at h2
      exact h2
    rw [Metric.tendsto_nhds] at hre ⊢
    intro ε hε
    filter_upwards [hre (ε ^ 2) (sq_pos_of_pos hε)] with a ha
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    rw [Real.dist_eq, sub_zero, ← hsq a, abs_of_nonneg (sq_nonneg _)] at ha
    nlinarith [norm_nonneg (osSpaceU E a (osEmbed E (osWordSingle w)) - osEmbed E (osWordSingle w))]
  have halg_tend (x : OSBorchersAlg) :
      Tendsto (fun a : Fin 3 → ℝ => osSpaceU E a (osEmbed E x)) (𝓝 0) (𝓝 (osEmbed E x)) := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ ih₁ ih₂ => simpa only [map_add] using ih₁.add ih₂
    | single w c =>
      rw [show Finsupp.single w c = c • osWordSingle w by simp [osWordSingle]]
      simpa only [map_smul] using (hword_tend w).const_smul c
  have hpsi_at0 : Tendsto (fun a : Fin 3 → ℝ => osSpaceU E a ψ) (𝓝 0) (𝓝 ψ) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨_, hdist, ⟨x, rfl⟩⟩ := Metric.dense_iff.mp (denseRange_osEmbed E) ψ (ε / 3) (by positivity)
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hdist
    filter_upwards [Metric.tendsto_nhds.mp (halg_tend x) (ε / 3) (by positivity)] with a ha
    rw [dist_eq_norm] at ha ⊢
    have h1 := norm_sub_le_norm_sub_add_norm_sub (osSpaceU E a ψ) (osSpaceU E a (osEmbed E x)) ψ
    have h2 := norm_sub_le_norm_sub_add_norm_sub (osSpaceU E a (osEmbed E x)) (osEmbed E x) ψ
    rw [← map_sub, (osSpaceU E a).norm_map] at h1
    rw [norm_sub_rev (osEmbed E x) ψ] at h2
    linarith
  rw [continuous_iff_continuousAt]; intro a₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hshift (a : Fin 3 → ℝ) : ‖osSpaceU E a ψ - osSpaceU E a₀ ψ‖ = ‖osSpaceU E (a - a₀) ψ - ψ‖ := by
    have hm : osSpaceU E a ψ = osSpaceU E a₀ (osSpaceU E (a - a₀) ψ) := by
      rw [← osSpaceU_add, add_sub_cancel]
    rw [hm, ← map_sub, (osSpaceU E a₀).norm_map]
  simp_rw [hshift]
  exact (tendsto_iff_norm_sub_tendsto_zero.mp hpsi_at0).comp
    (by simpa only [sub_self] using (continuous_sub_right a₀).tendsto a₀)

end OSGNS

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
