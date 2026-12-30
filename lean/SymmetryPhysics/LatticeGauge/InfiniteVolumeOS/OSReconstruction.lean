/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Complex Osterwalder–Schrader Hilbert Space & Self-Adjoint Contractive Transfer Semigroup

Constructs the complete complex Osterwalder–Schrader (OS) Hilbert space, unit vacuum vector,
self-adjoint contractive transfer semigroup `T_t = T_1^t` (`‖T_t‖ ≤ 1`, `T_t^* = T_t`,
`T_t Ω = Ω`, `T_{2k} ≥ 0`), and `dim ≥ 2` non-triviality criterion from a real symmetric
reflection-positive kernel `K : ι → ι → ℝ` on a basis `ι` of positive-time local observables
equipped with an additive Euclidean time shift `shift : ℕ → ι → ι`:

1. **OS Sesquilinear Form & Complete Hilbert Space (`osInner`, `OSPreHilbertC`, `OSHilbertC`):**
   Quotients `ι →₀ ℂ` by the OS radical `osNull D` and takes the metric completion
   `UniformSpace.Completion (OSPreHilbertC D)` with native Mathlib `InnerProductSpace ℂ` and
   `CompleteSpace` instances.
2. **Contraction via Iterated OS Cauchy–Schwarz (`osEmbed_timeShift_norm_le`):**
   Combines `‖T_k f‖^{2^j} ≤ ‖f‖^{2^j - 1} ‖T_{k · 2^j} f‖` with the uniform bound
   `‖T_t f‖^2 ≤ (∑ |f a|)^2` and lets `j → ∞` to obtain `‖T_k f‖ ≤ ‖f‖` unconditionally without
   requiring a mass gap.
3. **Self-Adjoint Contractive Transfer Semigroup (`osTransferOp`):**
   Extends `timeShift` to `OSHilbertC D →L[ℂ] OSHilbertC D`, proving `T_0 = 1`,
   `T_{s + t} = T_s ∘L T_t`, `T_t = T_1 ^ t`, `IsSelfAdjoint (T_t)`, `‖T_t‖ ≤ 1`, `T_t Ω = Ω`,
   and even-step positivity `0 ≤ ⟪v, T_{2k} v⟫_ℂ`.
4. **Non-Triviality (`osHilbertC_dim_ge_two`):**
   Any basis element `a : ι` with `K a a = 1` and `|K zero a| < 1` yields a nonzero vector
   orthogonal to `Ω`, establishing `LinearIndependent ℂ ![Ω, v]` and `2 ≤ Module.rank ℂ`.
-/

namespace SymmetryPhysics.LatticeGauge.InfiniteVolumeOS

open scoped Real BigOperators InnerProductSpace

noncomputable section

/-- Real symmetric reflection-positive Osterwalder–Schrader kernel data on a positive-time basis
`ι` with identity element `zero` and discrete Euclidean time shift `shift`. -/
structure OSKernelData (ι : Type*) where
  K : ι → ι → ℝ
  zero : ι
  shift : ℕ → ι → ι
  symm : ∀ a b, K a b = K b a
  abs_le_one : ∀ a b, |K a b| ≤ 1
  zero_zero : K zero zero = 1
  shift_zero : ∀ a, shift 0 a = a
  shift_add : ∀ s t a, shift (s + t) a = shift s (shift t a)
  shift_zero_elem : ∀ t, shift t zero = zero
  shift_symm : ∀ t a b, K (shift t a) b = K a (shift t b)
  os_pos : ∀ f : ι →₀ ℝ, 0 ≤ f.sum fun a x => f.sum fun b y => x * y * K a b

section OSConstruction

variable {ι : Type*} (D : OSKernelData ι)

/-- Complex OS sesquilinear pairing on `ι →₀ ℂ` (conjugate-linear in the first argument,
linear in the second argument, matching Mathlib's `InnerProductSpace ℂ` convention). -/
def osInner (f g : ι →₀ ℂ) : ℂ :=
  f.sum fun a x => g.sum fun b y => starRingEnd ℂ x * y * (D.K a b : ℂ)

lemma osInner_eq_sum (f g : ι →₀ ℂ) (s : Finset ι) (hf : f.support ⊆ s) (hg : g.support ⊆ s) :
    osInner D f g = ∑ a ∈ s, ∑ b ∈ s, starRingEnd ℂ (f a) * g b * (D.K a b : ℂ) := by
  unfold osInner
  rw [Finsupp.sum_of_support_subset f hf _ (fun _ _ => by simp)]
  refine Finset.sum_congr rfl fun a _ => Finsupp.sum_of_support_subset g hg _ (fun _ _ => by simp)

@[simp] lemma osInner_single (a b : ι) (x y : ℂ) :
    osInner D (Finsupp.single a x) (Finsupp.single b y) =
      starRingEnd ℂ x * y * (D.K a b : ℂ) := by
  unfold osInner; simp [Finsupp.sum_single_index]

lemma osInner_add_left (f₁ f₂ g : ι →₀ ℂ) :
    osInner D (f₁ + f₂) g = osInner D f₁ g + osInner D f₂ g := by
  classical
  let s := f₁.support ∪ f₂.support ∪ g.support
  rw [osInner_eq_sum D (f₁ + f₂) g s (Finsupp.support_add.trans Finset.subset_union_left) Finset.subset_union_right,
    osInner_eq_sum D f₁ g s (Finset.subset_union_left.trans Finset.subset_union_left) Finset.subset_union_right,
    osInner_eq_sum D f₂ g s (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun b _ => by simp [add_mul]

lemma osInner_smul_left (c : ℂ) (f g : ι →₀ ℂ) :
    osInner D (c • f) g = starRingEnd ℂ c * osInner D f g := by
  classical
  let s := f.support ∪ g.support
  rw [osInner_eq_sum D (c • f) g s (Finsupp.support_smul.trans Finset.subset_union_left) Finset.subset_union_right,
    osInner_eq_sum D f g s Finset.subset_union_left Finset.subset_union_right, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by simp only [Finsupp.smul_apply, smul_eq_mul, map_mul]; ring

lemma osInner_conj_symm (f g : ι →₀ ℂ) :
    starRingEnd ℂ (osInner D g f) = osInner D f g := by
  classical
  let s := f.support ∪ g.support
  rw [osInner_eq_sum D g f s Finset.subset_union_right Finset.subset_union_left,
    osInner_eq_sum D f g s Finset.subset_union_left Finset.subset_union_right, map_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => by
    rw [map_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    simp only [map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [D.symm b a]; ring

lemma osInner_add_right (f g₁ g₂ : ι →₀ ℂ) :
    osInner D f (g₁ + g₂) = osInner D f g₁ + osInner D f g₂ := by
  rw [← osInner_conj_symm D f (g₁ + g₂), osInner_add_left, map_add,
    osInner_conj_symm D f g₁, osInner_conj_symm D f g₂]

lemma osInner_smul_right (c : ℂ) (f g : ι →₀ ℂ) :
    osInner D f (c • g) = c * osInner D f g := by
  rw [← osInner_conj_symm D f (c • g), osInner_smul_left, map_mul,
    show starRingEnd ℂ (starRingEnd ℂ c) = c from Complex.conj_conj c, osInner_conj_symm D f g]

lemma osInner_self_im (f : ι →₀ ℂ) : (osInner D f f).im = 0 := by
  have h := congrArg Complex.im (osInner_conj_symm D f f)
  simp only [Complex.conj_im] at h; linarith

theorem osInner_self_re_nonneg (f : ι →₀ ℂ) : 0 ≤ (osInner D f f).re := by
  classical
  let fRe : ι →₀ ℝ := f.mapRange Complex.re rfl
  let fIm : ι →₀ ℝ := f.mapRange Complex.im rfl
  have hRePos := D.os_pos fRe
  have hImPos := D.os_pos fIm
  have hReEq : (fRe.sum fun a x => fRe.sum fun b y => x * y * D.K a b) =
      ∑ a ∈ f.support, ∑ b ∈ f.support, (f a).re * (f b).re * D.K a b := by
    rw [Finsupp.sum_of_support_subset fRe (Finsupp.support_mapRange) _ (fun _ _ => by simp)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finsupp.sum_of_support_subset fRe (Finsupp.support_mapRange) _ (fun _ _ => by simp)]
    exact Finset.sum_congr rfl fun b _ => by simp [fRe]
  have hImEq : (fIm.sum fun a x => fIm.sum fun b y => x * y * D.K a b) =
      ∑ a ∈ f.support, ∑ b ∈ f.support, (f a).im * (f b).im * D.K a b := by
    rw [Finsupp.sum_of_support_subset fIm (Finsupp.support_mapRange) _ (fun _ _ => by simp)]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finsupp.sum_of_support_subset fIm (Finsupp.support_mapRange) _ (fun _ _ => by simp)]
    exact Finset.sum_congr rfl fun b _ => by simp [fIm]
  rw [osInner_eq_sum D f f f.support subset_rfl subset_rfl, Complex.re_sum]
  have hSplit : (∑ a ∈ f.support, (∑ b ∈ f.support, starRingEnd ℂ (f a) * f b * (D.K a b : ℂ)).re) =
      (∑ a ∈ f.support, ∑ b ∈ f.support, (f a).re * (f b).re * D.K a b) +
      (∑ a ∈ f.support, ∑ b ∈ f.support, (f a).im * (f b).im * D.K a b) := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.re_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b _ => ?_
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_im]; ring
  rw [hSplit, ← hReEq, ← hImEq]
  exact add_nonneg hRePos hImPos

theorem osInner_self_eq_zero_iff_forall (f : ι →₀ ℂ) :
    osInner D f f = 0 ↔ ∀ g : ι →₀ ℂ, osInner D f g = 0 := by
  refine ⟨fun hf g => ?_, fun h => h f⟩; by_contra hne
  set z := osInner D f g
  have hz : 0 < z.re ^ 2 + z.im ^ 2 := by
    have : z.re ≠ 0 ∨ z.im ≠ 0 := by by_contra h; push Not at h; exact hne (Complex.ext h.1 h.2)
    rcases this with h | h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg z.re, sq_nonneg z.im]
  let t : ℝ := ((osInner D g g).re + 1) / (2 * (z.re ^ 2 + z.im ^ 2))
  have hNonneg := osInner_self_re_nonneg D (((-t : ℝ) : ℂ) • z • f + g)
  have hExp : osInner D (((-t : ℝ) : ℂ) • z • f + g) (((-t : ℝ) : ℂ) • z • f + g) =
      (-2 * (t : ℂ)) * (starRingEnd ℂ z * z) + osInner D g g := by
    rw [osInner_add_left, osInner_add_right, osInner_add_right,
      osInner_smul_left, osInner_smul_left, osInner_smul_right, osInner_smul_right, hf,
      osInner_smul_left, osInner_smul_left, osInner_smul_right, osInner_smul_right,
      ← osInner_conj_symm D g f, Complex.conj_ofReal, Complex.ofReal_neg,
      show osInner D f g = z from rfl]; ring
  rw [hExp] at hNonneg
  have hRe : ((-2 * (t : ℂ)) * (starRingEnd ℂ z * z) + osInner D g g).re =
      -2 * t * (z.re ^ 2 + z.im ^ 2) + (osInner D g g).re := by
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat,
      Complex.im_ofNat]; ring
  rw [hRe] at hNonneg
  have hCancel : 2 * t * (z.re ^ 2 + z.im ^ 2) = (osInner D g g).re + 1 := by
    dsimp [t]; field_simp [hz.ne']
  linarith

/-- Radical / null subspace `{f | osInner D f f = 0}` as a complex submodule of `ι →₀ ℂ`. -/
def osNull : Submodule ℂ (ι →₀ ℂ) where
  carrier := { f | osInner D f f = 0 }
  zero_mem' := by unfold osInner; simp
  add_mem' := fun {f g} hf hg => by
    change osInner D (f + g) (f + g) = 0
    have hfg : osInner D f g = 0 := (osInner_self_eq_zero_iff_forall D f).mp hf g
    have hgf : osInner D g f = 0 := by rw [← osInner_conj_symm D g f, hfg, map_zero]
    rw [osInner_add_left, osInner_add_right, osInner_add_right, hf, hg, hfg, hgf]; ring
  smul_mem' := fun c {f} hf => by
    change osInner D (c • f) (c • f) = 0
    rw [osInner_smul_left, osInner_smul_right, hf, mul_zero, mul_zero]

@[simp] lemma mem_osNull_iff (f : ι →₀ ℂ) : f ∈ osNull D ↔ osInner D f f = 0 := Iff.rfl

theorem mem_osNull_iff_forall (f : ι →₀ ℂ) :
    f ∈ osNull D ↔ ∀ g : ι →₀ ℂ, osInner D f g = 0 :=
  osInner_self_eq_zero_iff_forall D f

/-- Complex OS pre-Hilbert quotient `(ι →₀ ℂ) ⧸ osNull D`. -/
def OSPreHilbertC : Type _ := (ι →₀ ℂ) ⧸ osNull D
instance instAddCommGroupOSPreHilbertC : AddCommGroup (OSPreHilbertC D) :=
  inferInstanceAs (AddCommGroup ((ι →₀ ℂ) ⧸ osNull D))
instance instModuleOSPreHilbertC : Module ℂ (OSPreHilbertC D) :=
  inferInstanceAs (Module ℂ ((ι →₀ ℂ) ⧸ osNull D))
/-- Quotient map `(ι →₀ ℂ) →ₗ[ℂ] OSPreHilbertC D`. -/
def osPreEmbed : (ι →₀ ℂ) →ₗ[ℂ] OSPreHilbertC D := (osNull D).mkQ

private def osPreInner : OSPreHilbertC D → OSPreHilbertC D → ℂ :=
  @Quotient.lift₂ (ι →₀ ℂ) (ι →₀ ℂ) ℂ
    (Submodule.quotientRel (osNull D)) (Submodule.quotientRel (osNull D)) (osInner D) (by
      intro f₁ g₁ f₂ g₂ hf hg
      have hf' := (mem_osNull_iff_forall D (f₁ - f₂)).mp ((Submodule.quotientRel_def _).mp hf) g₁
      have hg' := (mem_osNull_iff_forall D (g₁ - g₂)).mp ((Submodule.quotientRel_def _).mp hg) f₂
      have hSubL : ∀ a b c, osInner D (a - b) c = osInner D a c - osInner D b c := fun a b c => by
        rw [sub_eq_add_neg, osInner_add_left, show -b = (-1 : ℂ) • b by simp, osInner_smul_left]
        simp [sub_eq_add_neg]
      rw [hSubL] at hf' hg'
      have hg'' : osInner D f₂ g₁ = osInner D f₂ g₂ := by
        have h := congrArg (starRingEnd ℂ) (sub_eq_zero.mp hg')
        rwa [osInner_conj_symm D f₂ g₁, osInner_conj_symm D f₂ g₂] at h
      exact (sub_eq_zero.mp hf').trans hg'')

instance instInnerProductSpaceCoreOSPreHilbertC : InnerProductSpace.Core ℂ (OSPreHilbertC D) where
  inner := osPreInner D
  conj_inner_symm u v := by
    rcases Submodule.Quotient.mk_surjective _ u with ⟨f, rfl⟩
    rcases Submodule.Quotient.mk_surjective _ v with ⟨g, rfl⟩
    exact osInner_conj_symm D f g
  re_inner_nonneg u := by
    rcases Submodule.Quotient.mk_surjective _ u with ⟨f, rfl⟩
    exact osInner_self_re_nonneg D f
  definite u hu := by
    rcases Submodule.Quotient.mk_surjective _ u with ⟨f, rfl⟩
    exact (Submodule.Quotient.mk_eq_zero (osNull D)).mpr hu
  add_left u v w := by
    rcases Submodule.Quotient.mk_surjective _ u with ⟨f, rfl⟩
    rcases Submodule.Quotient.mk_surjective _ v with ⟨g, rfl⟩
    rcases Submodule.Quotient.mk_surjective _ w with ⟨h, rfl⟩
    exact osInner_add_left D f g h
  smul_left u v r := by
    rcases Submodule.Quotient.mk_surjective _ u with ⟨f, rfl⟩
    rcases Submodule.Quotient.mk_surjective _ v with ⟨g, rfl⟩
    exact osInner_smul_left D r f g

instance instNormedAddCommGroupOSPreHilbertC : NormedAddCommGroup (OSPreHilbertC D) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
instance instInnerProductSpaceOSPreHilbertC : InnerProductSpace ℂ (OSPreHilbertC D) :=
  InnerProductSpace.ofCore _
/-- Complete complex OS Hilbert space `UniformSpace.Completion (OSPreHilbertC D)`. -/
abbrev OSHilbertC : Type _ := UniformSpace.Completion (OSPreHilbertC D)
/-- Canonical linear embedding `(ι →₀ ℂ) →ₗ[ℂ] OSHilbertC D`. -/
def osEmbed : (ι →₀ ℂ) →ₗ[ℂ] OSHilbertC D :=
  (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := OSPreHilbertC D)).toLinearMap.comp (osPreEmbed D)

@[simp] theorem osEmbed_inner (f g : ι →₀ ℂ) :
    ⟪osEmbed D f, osEmbed D g⟫_ℂ = osInner D f g := by
  change ⟪UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (osPreEmbed D f),
    UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (osPreEmbed D g)⟫_ℂ = osInner D f g
  rw [LinearIsometry.inner_map_map]; rfl

theorem osEmbed_norm_sq (f : ι →₀ ℂ) :
    ‖osEmbed D f‖ ^ 2 = (osInner D f f).re := by
  have h : (⟪osEmbed D f, osEmbed D f⟫_ℂ).re = ‖osEmbed D f‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; simp [sq]
  rw [← h, osEmbed_inner]

/-- Vacuum vector `Ω = [1]` in `OSHilbertC D`. -/
def osVacuum : OSHilbertC D := osEmbed D (Finsupp.single D.zero 1)

theorem osVacuum_norm : ‖osVacuum D‖ = 1 := by
  have hSq : ‖osVacuum D‖ ^ 2 = 1 := by
    rw [osVacuum, osEmbed_norm_sq, osInner_single, D.zero_zero]; simp
  nlinarith [norm_nonneg (osVacuum D)]

theorem osVacuum_ne_zero : osVacuum D ≠ 0 := fun h0 => by
  have h := osVacuum_norm D; rw [h0, norm_zero] at h; norm_num at h

/-! ### 2. Time-Shift Contraction via Iterated OS Cauchy–Schwarz & Transfer Semigroup -/

/-- Linear lift of `D.shift k` to `ι →₀ ℂ`. -/
def osTimeShiftLin (k : ℕ) : (ι →₀ ℂ) →ₗ[ℂ] (ι →₀ ℂ) :=
  Finsupp.lmapDomain ℂ ℂ (D.shift k)

@[simp] lemma osTimeShiftLin_single (k : ℕ) (a : ι) (x : ℂ) :
    osTimeShiftLin D k (Finsupp.single a x) = Finsupp.single (D.shift k a) x :=
  Finsupp.mapDomain_single

lemma osTimeShiftLin_zero (f : ι →₀ ℂ) : osTimeShiftLin D 0 f = f := by
  have h : osTimeShiftLin D 0 = LinearMap.id := by ext a; simp [osTimeShiftLin, D.shift_zero]
  rw [h, LinearMap.id_apply]

lemma osTimeShiftLin_add (k₁ k₂ : ℕ) (f : ι →₀ ℂ) :
    osTimeShiftLin D (k₁ + k₂) f = osTimeShiftLin D k₁ (osTimeShiftLin D k₂ f) := by
  have h : osTimeShiftLin D (k₁ + k₂) = (osTimeShiftLin D k₁).comp (osTimeShiftLin D k₂) := by
    ext a; simp [osTimeShiftLin, D.shift_add]
  rw [h, LinearMap.comp_apply]

theorem osInner_timeShift_symm (k : ℕ) (f g : ι →₀ ℂ) :
    osInner D (osTimeShiftLin D k f) g = osInner D f (osTimeShiftLin D k g) := by
  unfold osInner
  change (Finsupp.mapDomain (D.shift k) f).sum _ =
    f.sum fun a x => (Finsupp.mapDomain (D.shift k) g).sum _
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [add_mul, Finsupp.sum_add])]
  refine Finsupp.sum_congr fun a _ => ?_
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [mul_add, add_mul])]
  refine Finsupp.sum_congr fun b _ => ?_
  rw [D.shift_symm k a b]

private lemma osEmbed_timeShift_sq_le (m : ℕ) (f : ι →₀ ℂ) :
    ‖osEmbed D (osTimeShiftLin D m f)‖ ^ 2 ≤
      ‖osEmbed D f‖ * ‖osEmbed D (osTimeShiftLin D (2 * m) f)‖ := by
  have hSym : osInner D (osTimeShiftLin D m f) (osTimeShiftLin D m f) =
      osInner D f (osTimeShiftLin D (2 * m) f) := by
    rw [osInner_timeShift_symm D m f (osTimeShiftLin D m f), ← osTimeShiftLin_add, two_mul]
  rw [osEmbed_norm_sq, hSym]
  exact (Complex.re_le_norm _).trans (by rw [← osEmbed_inner D]; exact norm_inner_le_norm _ _)

private lemma osEmbed_timeShift_pow_le (k j : ℕ) (f : ι →₀ ℂ) :
    ‖osEmbed D (osTimeShiftLin D k f)‖ ^ (2 ^ j) ≤
      ‖osEmbed D f‖ ^ (2 ^ j - 1) * ‖osEmbed D (osTimeShiftLin D (k * 2 ^ j) f)‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hpow : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
    have hExp : 2 * (2 ^ j - 1) + 1 = 2 ^ (j + 1) - 1 := by omega
    have hSq := pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) ih 2
    have hStep := osEmbed_timeShift_sq_le D (k * 2 ^ j) f
    have hK : 2 * (k * 2 ^ j) = k * 2 ^ (j + 1) := by ring
    rw [hK] at hStep
    calc ‖osEmbed D (osTimeShiftLin D k f)‖ ^ (2 ^ (j + 1))
        = (‖osEmbed D (osTimeShiftLin D k f)‖ ^ (2 ^ j)) ^ 2 := by rw [← pow_mul, pow_succ]
      _ ≤ (‖osEmbed D f‖ ^ (2 ^ j - 1) * ‖osEmbed D (osTimeShiftLin D (k * 2 ^ j) f)‖) ^ 2 := hSq
      _ = ‖osEmbed D f‖ ^ (2 * (2 ^ j - 1)) * ‖osEmbed D (osTimeShiftLin D (k * 2 ^ j) f)‖ ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm (2 ^ j - 1) 2]
      _ ≤ ‖osEmbed D f‖ ^ (2 * (2 ^ j - 1)) *
            (‖osEmbed D f‖ * ‖osEmbed D (osTimeShiftLin D (k * 2 ^ (j + 1)) f)‖) :=
          mul_le_mul_of_nonneg_left hStep (pow_nonneg (norm_nonneg _) _)
      _ = ‖osEmbed D f‖ ^ (2 ^ (j + 1) - 1) * ‖osEmbed D (osTimeShiftLin D (k * 2 ^ (j + 1)) f)‖ := by
          rw [← mul_assoc, ← pow_succ, hExp]

private lemma osEmbed_timeShift_unif_bound (t : ℕ) (f : ι →₀ ℂ) :
    ‖osEmbed D (osTimeShiftLin D t f)‖ ≤ ∑ a ∈ f.support, ‖f a‖ := by
  set C : ℝ := ∑ a ∈ f.support, ‖f a‖
  have hCnn : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  suffices hSq : ‖osEmbed D (osTimeShiftLin D t f)‖ ^ 2 ≤ C ^ 2 by
    nlinarith [norm_nonneg (osEmbed D (osTimeShiftLin D t f))]
  have hSym : osInner D (osTimeShiftLin D t f) (osTimeShiftLin D t f) =
      osInner D f (osTimeShiftLin D (2 * t) f) := by
    rw [osInner_timeShift_symm D t f (osTimeShiftLin D t f), ← osTimeShiftLin_add, two_mul]
  rw [osEmbed_norm_sq, hSym]
  have hSum : osInner D f (osTimeShiftLin D (2 * t) f) =
      ∑ a ∈ f.support, ∑ b ∈ f.support,
        starRingEnd ℂ (f a) * f b * (D.K a (D.shift (2 * t) b) : ℂ) := by
    unfold osInner
    change f.sum (fun a x => (Finsupp.mapDomain (D.shift (2 * t)) f).sum _) = _
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [mul_add, add_mul]),
      Finsupp.sum]
  refine (Complex.re_le_norm _).trans ?_
  rw [hSum]
  calc ‖∑ a ∈ f.support, ∑ b ∈ f.support,
        starRingEnd ℂ (f a) * f b * (D.K a (D.shift (2 * t) b) : ℂ)‖
      ≤ ∑ a ∈ f.support, ∑ b ∈ f.support, ‖f a‖ * ‖f b‖ * |D.K a (D.shift (2 * t) b)| := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_))
        rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ ∑ a ∈ f.support, ∑ b ∈ f.support, ‖f a‖ * ‖f b‖ * 1 :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
          mul_le_mul_of_nonneg_left (D.abs_le_one _ _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = C ^ 2 := by
        simp_rw [mul_one, ← Finset.mul_sum, ← Finset.sum_mul]; dsimp only [C]; ring

/-- **Exact OS Contraction via Iterated Cauchy–Schwarz:** `‖T_k f‖ ≤ ‖f‖` for every `k : ℕ`
and `f : ι →₀ ℂ`. -/
theorem osEmbed_timeShift_norm_le (k : ℕ) (f : ι →₀ ℂ) :
    ‖osEmbed D (osTimeShiftLin D k f)‖ ≤ ‖osEmbed D f‖ := by
  set a0 := ‖osEmbed D f‖
  set ak := ‖osEmbed D (osTimeShiftLin D k f)‖
  have ha0 : 0 ≤ a0 := norm_nonneg _
  by_cases h0 : a0 = 0
  · have hSq := osEmbed_timeShift_sq_le D k f
    have hle : ak ^ 2 ≤ 0 := by simpa [a0, ak, h0] using hSq
    have hak0 : ak = 0 := by nlinarith [sq_nonneg ak]
    simp [hak0, h0]
  have ha0Pos : 0 < a0 := lt_of_le_of_ne ha0 (Ne.symm h0)
  by_contra hlt; push Not at hlt
  have hakPos : 0 < ak := lt_trans ha0Pos hlt
  let C : ℝ := (∑ a ∈ f.support, ‖f a‖) + 1
  have hCPos : 0 < C := by
    have : 0 ≤ ∑ a ∈ f.support, ‖f a‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  set ε : ℝ := Real.log ak - Real.log a0
  have hεPos : 0 < ε := sub_pos.mpr (Real.log_lt_log ha0Pos hlt)
  obtain ⟨j, hj⟩ := exists_nat_gt ((Real.log C - Real.log a0) / ε)
  have hAt : ‖osEmbed D (osTimeShiftLin D (k * 2 ^ j) f)‖ ≤ C :=
    (osEmbed_timeShift_unif_bound D (k * 2 ^ j) f).trans (by dsimp [C]; linarith)
  have hIter := (osEmbed_timeShift_pow_le D k j f).trans (mul_le_mul_of_nonneg_left hAt (pow_nonneg ha0 _))
  have hLogIter := Real.log_le_log (pow_pos hakPos _) hIter
  rw [Real.log_pow, Real.log_mul (pow_pos ha0Pos _).ne' hCPos.ne', Real.log_pow] at hLogIter
  have hCastSub : ((2 ^ j - 1 : ℕ) : ℝ) = (2 : ℝ) ^ j - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow j 2 (by omega))]; norm_num
  have hPow2Cast : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by norm_cast
  rw [hPow2Cast, hCastSub] at hLogIter
  have hBound : (2 : ℝ) ^ j * ε ≤ Real.log C - Real.log a0 := by dsimp [ε]; linarith
  have hJlt : (j : ℝ) < (2 : ℝ) ^ j := by exact_mod_cast Nat.lt_two_pow_self (n := j)
  have hContra : Real.log C - Real.log a0 < (2 : ℝ) ^ j * ε := by
    have h1 := (div_lt_iff₀ hεPos).mp (hj.trans hJlt)
    linarith
  linarith

lemma osTimeShiftLin_mem_osNull (k : ℕ) {f : ι →₀ ℂ} (hf : f ∈ osNull D) :
    osTimeShiftLin D k f ∈ osNull D := by
  change osInner D (osTimeShiftLin D k f) (osTimeShiftLin D k f) = 0
  have hNorm0 : ‖osEmbed D f‖ = 0 := by
    have hSq : ‖osEmbed D f‖ ^ 2 = 0 := by rw [osEmbed_norm_sq, hf]; simp
    exact sq_eq_zero_iff.mp hSq
  have hShiftNorm0 : ‖osEmbed D (osTimeShiftLin D k f)‖ = 0 :=
    le_antisymm ((osEmbed_timeShift_norm_le D k f).trans (by rw [hNorm0])) (norm_nonneg _)
  have hRe0 : (osInner D (osTimeShiftLin D k f) (osTimeShiftLin D k f)).re = 0 := by
    rw [← osEmbed_norm_sq D, hShiftNorm0]; simp
  exact Complex.ext hRe0 (osInner_self_im D _)

private def preOSTransferLin (k : ℕ) : OSPreHilbertC D →ₗ[ℂ] OSPreHilbertC D :=
  (osNull D).liftQ ((osPreEmbed D).comp (osTimeShiftLin D k)) fun _ hf =>
    LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero (osNull D)).mpr
      (osTimeShiftLin_mem_osNull D k hf))

private lemma preOSTransferLin_norm_le (k : ℕ) (u : OSPreHilbertC D) :
    ‖preOSTransferLin D k u‖ ≤ 1 * ‖u‖ := by
  rcases Submodule.Quotient.mk_surjective _ u with ⟨f, rfl⟩
  have hEq : ∀ g : ι →₀ ℂ, ‖osPreEmbed D g‖ = ‖osEmbed D g‖ := fun g =>
    ((UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := OSPreHilbertC D)).norm_map _).symm
  change ‖preOSTransferLin D k (osPreEmbed D f)‖ ≤ 1 * ‖osPreEmbed D f‖
  rw [one_mul]
  change ‖osPreEmbed D (osTimeShiftLin D k f)‖ ≤ ‖osPreEmbed D f‖
  rw [hEq, hEq]
  exact osEmbed_timeShift_norm_le D k f

private def preOSTransferOp (k : ℕ) : OSPreHilbertC D →L[ℂ] OSPreHilbertC D :=
  (preOSTransferLin D k).mkContinuous 1 (preOSTransferLin_norm_le D k)

/-- **Self-Adjoint Contractive OS Transfer Semigroup:** `T_t : OSHilbertC D →L[ℂ] OSHilbertC D`. -/
def osTransferOp (k : ℕ) : OSHilbertC D →L[ℂ] OSHilbertC D :=
  ((UniformSpace.Completion.toComplL (𝕜 := ℂ)).comp (preOSTransferOp D k)).extend
    (UniformSpace.Completion.toComplL (𝕜 := ℂ))

@[simp] lemma osTransferOp_coe (k : ℕ) (u : OSPreHilbertC D) :
    osTransferOp D k (u : OSHilbertC D) = (preOSTransferOp D k u : OSHilbertC D) := by
  unfold osTransferOp
  exact ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _) u

@[simp] theorem osTransferOp_osEmbed (k : ℕ) (f : ι →₀ ℂ) :
    osTransferOp D k (osEmbed D f) = osEmbed D (osTimeShiftLin D k f) :=
  osTransferOp_coe D k (osPreEmbed D f)

theorem osTransferOp_zero : osTransferOp D 0 = 1 := by
  ext u
  refine UniformSpace.Completion.induction_on u
    (isClosed_eq (osTransferOp D 0).continuous continuous_id) fun x => ?_
  rcases Submodule.Quotient.mk_surjective _ x with ⟨f, rfl⟩
  change osTransferOp D 0 (osEmbed D f) = osEmbed D f
  rw [osTransferOp_osEmbed, osTimeShiftLin_zero]

theorem osTransferOp_add (k₁ k₂ : ℕ) :
    osTransferOp D (k₁ + k₂) = (osTransferOp D k₁).comp (osTransferOp D k₂) := by
  ext u
  refine UniformSpace.Completion.induction_on u
    (isClosed_eq (osTransferOp D (k₁ + k₂)).continuous
      ((osTransferOp D k₁).comp (osTransferOp D k₂)).continuous) fun x => ?_
  rcases Submodule.Quotient.mk_surjective _ x with ⟨f, rfl⟩
  change osTransferOp D (k₁ + k₂) (osEmbed D f) =
    osTransferOp D k₁ (osTransferOp D k₂ (osEmbed D f))
  rw [osTransferOp_osEmbed, osTransferOp_osEmbed, osTransferOp_osEmbed, osTimeShiftLin_add]

theorem osTransferOp_eq_pow (k : ℕ) : osTransferOp D k = (osTransferOp D 1) ^ k := by
  induction k with
  | zero => simp [osTransferOp_zero]
  | succ k ih =>
    rw [pow_succ', ContinuousLinearMap.mul_def, ← ih, ← osTransferOp_add, add_comm]

theorem osTransferOp_inner_left (k : ℕ) (u v : OSHilbertC D) :
    ⟪osTransferOp D k u, v⟫_ℂ = ⟪u, osTransferOp D k v⟫_ℂ := by
  refine UniformSpace.Completion.induction_on₂ u v
    (isClosed_eq (((osTransferOp D k).continuous.comp continuous_fst).inner continuous_snd)
      (continuous_fst.inner ((osTransferOp D k).continuous.comp continuous_snd))) fun x y => ?_
  rcases Submodule.Quotient.mk_surjective _ x with ⟨f, rfl⟩
  rcases Submodule.Quotient.mk_surjective _ y with ⟨g, rfl⟩
  change ⟪osTransferOp D k (osEmbed D f), osEmbed D g⟫_ℂ =
    ⟪osEmbed D f, osTransferOp D k (osEmbed D g)⟫_ℂ
  rw [osTransferOp_osEmbed, osTransferOp_osEmbed, osEmbed_inner, osEmbed_inner]
  exact osInner_timeShift_symm D k f g

theorem osTransferOp_isSelfAdjoint (k : ℕ) : IsSelfAdjoint (osTransferOp D k) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (osTransferOp_inner_left D k)

theorem osTransferOp_adjoint (k : ℕ) :
    ContinuousLinearMap.adjoint (osTransferOp D k) = osTransferOp D k :=
  ContinuousLinearMap.isSelfAdjoint_iff'.mp (osTransferOp_isSelfAdjoint D k)

theorem osTransferOp_norm_apply_le (k : ℕ) (u : OSHilbertC D) :
    ‖osTransferOp D k u‖ ≤ ‖u‖ := by
  refine UniformSpace.Completion.induction_on u
    (isClosed_le (osTransferOp D k).continuous.norm continuous_norm) fun x => ?_
  rw [osTransferOp_coe, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
  exact (LinearMap.mkContinuous_apply (preOSTransferLin D k) 1 (preOSTransferLin_norm_le D k) x).symm ▸
    by simpa [one_mul] using preOSTransferLin_norm_le D k x

theorem osTransferOp_norm_le_one (k : ℕ) : ‖osTransferOp D k‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
    rw [one_mul]; exact osTransferOp_norm_apply_le D k u

theorem osTransferOp_vacuum (k : ℕ) : osTransferOp D k (osVacuum D) = osVacuum D := by
  rw [osVacuum, osTransferOp_osEmbed, osTimeShiftLin_single, D.shift_zero_elem]

theorem osTransferOp_even_pos (k : ℕ) (u : OSHilbertC D) :
    0 ≤ (⟪u, osTransferOp D (2 * k) u⟫_ℂ).re ∧ (⟪u, osTransferOp D (2 * k) u⟫_ℂ).im = 0 := by
  have hEq : ⟪u, osTransferOp D (2 * k) u⟫_ℂ = ⟪osTransferOp D k u, osTransferOp D k u⟫_ℂ := by
    rw [two_mul, osTransferOp_add, ContinuousLinearMap.comp_apply, osTransferOp_inner_left]
  rw [hEq, inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re,
    Complex.ofReal_im, and_true]
  exact sq_nonneg _

/-! ### 3. Non-Triviality (`dim ≥ 2`) Criterion -/

/-- Centered orthogonal fluctuation vector `[W_a - K(0, a) · 1]` for a basis element `a : ι`. -/
def osFluctuation (a : ι) : OSHilbertC D :=
  osEmbed D (Finsupp.single a 1 - (D.K D.zero a : ℂ) • Finsupp.single D.zero 1)

theorem osVacuum_inner_fluctuation (a : ι) :
    ⟪osVacuum D, osFluctuation D a⟫_ℂ = 0 := by
  rw [osVacuum, osFluctuation, map_sub, map_smul, inner_sub_right, inner_smul_right,
    osEmbed_inner, osEmbed_inner, osInner_single, osInner_single, D.zero_zero]
  simp

theorem osFluctuation_norm_sq (a : ι) (haa : D.K a a = 1) :
    ‖osFluctuation D a‖ ^ 2 = 1 - (D.K D.zero a) ^ 2 := by
  set x := osEmbed D (Finsupp.single a 1)
  set y := osEmbed D (Finsupp.single D.zero 1)
  have hEq : osFluctuation D a = x - (D.K D.zero a : ℂ) • y := by
    rw [osFluctuation, map_sub, map_smul]
  rw [hEq]
  have hInner : ⟪x - (D.K D.zero a : ℂ) • y, x - (D.K D.zero a : ℂ) • y⟫_ℂ =
      ((1 - (D.K D.zero a) ^ 2 : ℝ) : ℂ) := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, osEmbed_inner, osEmbed_inner, osEmbed_inner, osEmbed_inner,
      osInner_single, osInner_single, osInner_single, osInner_single, haa, D.zero_zero, D.symm a D.zero]
    simp only [map_one, one_mul, mul_one, Complex.conj_ofReal, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_pow]; ring
  have hRe : (⟪x - (D.K D.zero a : ℂ) • y, x - (D.K D.zero a : ℂ) • y⟫_ℂ).re =
      ‖x - (D.K D.zero a : ℂ) • y‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]; simp [sq]
  rw [← hRe, hInner, Complex.ofReal_re]

/-- **Non-Triviality (`dim ≥ 2`) Criterion:** If some basis element `a : ι` has `K a a = 1`
and `|K zero a| < 1`, then `Ω` and `osFluctuation D a` are orthogonal, nonzero, and linearly
independent over `ℂ` (in particular `2 ≤ Module.rank ℂ (OSHilbertC D)`). -/
theorem osHilbertC_dim_ge_two (a : ι) (haa : D.K a a = 1) (hLt : |D.K D.zero a| < 1) :
    let v := osFluctuation D a
    ⟪osVacuum D, v⟫_ℂ = 0 ∧ 0 < ‖v‖ ^ 2 ∧ v ≠ 0 ∧
      LinearIndependent ℂ ![osVacuum D, v] ∧ (2 : Cardinal) ≤ Module.rank ℂ (OSHilbertC D) := by
  intro v
  have hOrth : ⟪osVacuum D, v⟫_ℂ = 0 := osVacuum_inner_fluctuation D a
  have hNormSq : ‖v‖ ^ 2 = 1 - (D.K D.zero a) ^ 2 := osFluctuation_norm_sq D a haa
  have hSqLt : (D.K D.zero a) ^ 2 < 1 := by
    have h1 : |D.K D.zero a| < |(1 : ℝ)| := by simpa using hLt
    simpa using sq_lt_sq.mpr h1
  have hPos : 0 < ‖v‖ ^ 2 := by linarith
  have hvNe : v ≠ 0 := fun h0 => by rw [h0, norm_zero, zero_pow two_ne_zero] at hPos; linarith
  have hLI : LinearIndependent ℂ ![osVacuum D, v] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hSum : g 0 • osVacuum D + g 1 • v = 0 := by
      simpa [Fin.sum_univ_two] using hg
    have h0 : g 0 = 0 := by
      have hInn := congrArg (fun w => ⟪osVacuum D, w⟫_ℂ) hSum
      simp only [inner_add_right, inner_smul_right, hOrth, mul_zero, add_zero, inner_zero_right] at hInn
      have hvv : ⟪osVacuum D, osVacuum D⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr (osVacuum_ne_zero D)
      exact mul_eq_zero.mp hInn |>.resolve_right hvv
    have h1 : g 1 = 0 := by
      rw [h0, zero_smul, zero_add] at hSum
      have hInn := congrArg (fun w => ⟪v, w⟫_ℂ) hSum
      simp only [inner_smul_right, inner_zero_right] at hInn
      exact mul_eq_zero.mp hInn |>.resolve_right (inner_self_ne_zero.mpr hvNe)
    fin_cases i <;> assumption
  have hRank : (2 : Cardinal) ≤ Module.rank ℂ (OSHilbertC D) := by
    have h := hLI.cardinal_lift_le_rank
    simpa using h
  exact ⟨hOrth, hPos, hvNe, hLI, hRank⟩

end OSConstruction

end
end SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
