/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.InfiniteVolumeOS.OSReconstruction
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Single-Step Transfer Positivity (`T₁ ≥ 0`), Link-Midpoint Contraction & Euclidean Energy Functional

Derives single-step and all-time positive semidefiniteness (`T_t ≥ 0` for all `t : ℕ`) on a
site-plane OS Hilbert space `OSHilbertC D₀` from a link-midpoint OS kernel `D₁` connected by a
one-step shift map `step : ι₀ → ι₁` satisfying `D₁.K (step a) (step b) = D₀.K a (D₀.shift 1 b)`:

1. **Positive Semidefiniteness (`osTransferOp_one_pos`, `osTransferOp_all_pos`):**
   Proves `0 ≤ (⟪v, T_t v⟫_ℂ).re` and `(⟪v, T_t v⟫_ℂ).im = 0` for EVERY `t : ℕ` and EVERY
   `v : OSHilbertC D₀` (never claiming strict positivity).
2. **Canonical Contraction `ι : OSHilbertC D₀ →L[ℂ] OSHilbertC D₁` (`osLinkMidContraction`):**
   Satisfies `‖ι‖ ≤ 1`, `⟪ι u, ι v⟫_ℂ = ⟪u, T_1 v⟫_ℂ`, `‖ι v‖ ^ 2 = (⟪v, T_1 v⟫_ℂ).re`,
   `ι Ω₀ = Ω₁`, `ι ∘ T_t^{(0)} = T_t^{(1)} ∘ ι`, `LinearMap.ker ι = LinearMap.ker T_1`, and
   `adjoint ι ∘L ι = T_1`.
3. **Surviving-State Non-Triviality (`osTransfer_surviving_dim_ge_two`):**
   Any `v ⊥ Ω₀` with `0 < (⟪v, T_1 v⟫_ℂ).re` survives one step of Euclidean time evolution
   (`T_1 v ≠ 0`, `ι v ≠ 0`), giving `2 ≤ Module.rank ℂ (LinearMap.range T_1)`,
   `2 ≤ Module.rank ℂ (LinearMap.ker T_1)ᗮ`, and `2 ≤ Module.rank ℂ (OSHilbertC D₁)`.
4. **Euclidean Energy Functional & Non-Kernel Hamiltonian Domain (`osStepEnergy`,
   `osHamiltonianDomain`):**
   Defines `E(v) = -Real.log ((⟪v, T_1 v⟫_ℂ).re / ‖v‖^2) ≥ 0` exclusively on states not
   annihilated by `T_1` (`T_1 v ≠ 0`, equivalently `0 < (⟪v, T_1 v⟫_ℂ).re`), which contains all
   nonzero vectors of `(LinearMap.ker T_1)ᗮ`; proves `E(Ω) = 0`, the exact one-step decay
   identity `(⟪v, T_1 v⟫_ℂ).re = exp(-E(v)) ‖v‖^2`, and exponential decay `T_t v = exp(-t E(v)) v`
   on non-kernel eigenstates. The generator `H = -log T_1` is undefined on `ker T_1` and may be
   unbounded on `(ker T_1)ᗮ`.
-/

namespace SymmetryPhysics.LatticeGauge.LatticeTimeEvolution

open scoped Real BigOperators InnerProductSpace
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS

noncomputable section

/-- Algebraic intertwining data connecting a site-plane OS kernel `D₀` (at `t = 0`) to a
link-midpoint OS kernel `D₁` (at `t = 1/2`) via the one-step time shift `step : ι₀ → ι₁`. -/
structure OSLinkMidBridge {ι₀ ι₁ : Type*} (D₀ : OSKernelData ι₀) (D₁ : OSKernelData ι₁) where
  step : ι₀ → ι₁
  step_zero : step D₀.zero = D₁.zero
  step_shift : ∀ (k : ℕ) (a : ι₀), step (D₀.shift k a) = D₁.shift k (step a)
  kernel_eq : ∀ (a b : ι₀), D₁.K (step a) (step b) = D₀.K a (D₀.shift 1 b)

section BridgeConstruction

variable {ι₀ ι₁ : Type*} {D₀ : OSKernelData ι₀} {D₁ : OSKernelData ι₁}
variable (B : OSLinkMidBridge D₀ D₁)

/-- Linear lift of `B.step` to `Finsupp`. -/
def osStepLin : (ι₀ →₀ ℂ) →ₗ[ℂ] (ι₁ →₀ ℂ) :=
  Finsupp.lmapDomain ℂ ℂ B.step

@[simp] lemma osStepLin_single (a : ι₀) (x : ℂ) :
    osStepLin B (Finsupp.single a x) = Finsupp.single (B.step a) x :=
  Finsupp.mapDomain_single

lemma osStepLin_timeShift (k : ℕ) (f : ι₀ →₀ ℂ) :
    osStepLin B (osTimeShiftLin D₀ k f) = osTimeShiftLin D₁ k (osStepLin B f) := by
  have h : (osStepLin B).comp (osTimeShiftLin D₀ k) =
      (osTimeShiftLin D₁ k).comp (osStepLin B) := by
    ext a; simp [osStepLin, osTimeShiftLin, B.step_shift]
  exact congrFun (congrArg DFunLike.coe h) f

/-- Exact pre-Hilbert inner-product identity `⟨step f, step g⟩_{1/2} = ⟨f, T_1 g⟩_{t=0}`. -/
lemma osInner_step_eq (f g : ι₀ →₀ ℂ) :
    osInner D₁ (osStepLin B f) (osStepLin B g) =
      osInner D₀ f (osTimeShiftLin D₀ 1 g) := by
  unfold osInner
  change (Finsupp.mapDomain B.step f).sum (fun a x => (Finsupp.mapDomain B.step g).sum _) =
    f.sum (fun a x => (Finsupp.mapDomain (D₀.shift 1) g).sum _)
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp)
    (fun _ _ _ => by simp [add_mul, Finsupp.sum_add])]
  refine Finsupp.sum_congr fun a _ => ?_
  rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [mul_add, add_mul]),
    Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [mul_add, add_mul])]
  refine Finsupp.sum_congr fun b _ => ?_
  rw [B.kernel_eq a b]

lemma osEmbed_step_norm_sq (f : ι₀ →₀ ℂ) :
    ‖osEmbed D₁ (osStepLin B f)‖ ^ 2 =
      (⟪osEmbed D₀ f, osTransferOp D₀ 1 (osEmbed D₀ f)⟫_ℂ).re := by
  rw [osEmbed_norm_sq, osInner_step_eq, osTransferOp_osEmbed, osEmbed_inner]

lemma osEmbed_step_norm_le (f : ι₀ →₀ ℂ) :
    ‖osEmbed D₁ (osStepLin B f)‖ ≤ ‖osEmbed D₀ f‖ := by
  have hSq : ‖osEmbed D₁ (osStepLin B f)‖ ^ 2 ≤ ‖osEmbed D₀ f‖ ^ 2 := by
    rw [osEmbed_step_norm_sq B f]
    calc (⟪osEmbed D₀ f, osTransferOp D₀ 1 (osEmbed D₀ f)⟫_ℂ).re
        ≤ ‖⟪osEmbed D₀ f, osTransferOp D₀ 1 (osEmbed D₀ f)⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖osEmbed D₀ f‖ * ‖osTransferOp D₀ 1 (osEmbed D₀ f)‖ := norm_inner_le_norm _ _
      _ ≤ ‖osEmbed D₀ f‖ * ‖osEmbed D₀ f‖ :=
          mul_le_mul_of_nonneg_left (osTransferOp_norm_apply_le D₀ 1 _) (norm_nonneg _)
      _ = ‖osEmbed D₀ f‖ ^ 2 := (sq _).symm
  nlinarith [norm_nonneg (osEmbed D₁ (osStepLin B f)), norm_nonneg (osEmbed D₀ f)]

private lemma osStepLin_mem_osNull {f : ι₀ →₀ ℂ} (hf : f ∈ osNull D₀) :
    osStepLin B f ∈ osNull D₁ := by
  change osInner D₁ (osStepLin B f) (osStepLin B f) = 0
  have hNorm0 : ‖osEmbed D₀ f‖ = 0 := by
    have hSq : ‖osEmbed D₀ f‖ ^ 2 = 0 := by rw [osEmbed_norm_sq, hf]; simp
    exact sq_eq_zero_iff.mp hSq
  have hStep0 : ‖osEmbed D₁ (osStepLin B f)‖ = 0 :=
    le_antisymm ((osEmbed_step_norm_le B f).trans (by rw [hNorm0])) (norm_nonneg _)
  have hRe0 : (osInner D₁ (osStepLin B f) (osStepLin B f)).re = 0 := by
    rw [← osEmbed_norm_sq D₁, hStep0]; simp
  exact Complex.ext hRe0 (osInner_self_im D₁ _)

private def preLinkMidContractionLin : OSPreHilbertC D₀ →ₗ[ℂ] OSPreHilbertC D₁ :=
  (osNull D₀).liftQ ((osPreEmbed D₁).comp (osStepLin B)) fun _ hf =>
    LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero (osNull D₁)).mpr
      (osStepLin_mem_osNull B hf))

private lemma preLinkMidContractionLin_norm_le (u : OSPreHilbertC D₀) :
    ‖preLinkMidContractionLin B u‖ ≤ 1 * ‖u‖ := by
  rcases Submodule.Quotient.mk_surjective _ u with ⟨f, rfl⟩
  have hEq0 : ‖osPreEmbed D₀ f‖ = ‖osEmbed D₀ f‖ :=
    ((UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := OSPreHilbertC D₀)).norm_map _).symm
  have hEq1 : ‖osPreEmbed D₁ (osStepLin B f)‖ = ‖osEmbed D₁ (osStepLin B f)‖ :=
    ((UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := OSPreHilbertC D₁)).norm_map _).symm
  change ‖osPreEmbed D₁ (osStepLin B f)‖ ≤ 1 * ‖osPreEmbed D₀ f‖
  rw [one_mul, hEq0, hEq1]
  exact osEmbed_step_norm_le B f

private def preLinkMidContractionOp : OSPreHilbertC D₀ →L[ℂ] OSPreHilbertC D₁ :=
  (preLinkMidContractionLin B).mkContinuous 1 (preLinkMidContractionLin_norm_le B)

/-- **Canonical Contraction `ι : OSHilbertC D₀ →L[ℂ] OSHilbertC D₁`** from the site-plane (`t = 0`)
OS Hilbert space to the link-midpoint (`t = 1/2`) OS Hilbert space, satisfying
`⟪ι u, ι v⟫_{1/2} = ⟪u, T_1 v⟫_{t=0}`, `‖ι v‖^2 = (⟪v, T_1 v⟫_{t=0}).re`, and
`ker ι = ker T_1`. -/
def osLinkMidContraction : OSHilbertC D₀ →L[ℂ] OSHilbertC D₁ :=
  ((UniformSpace.Completion.toComplL (𝕜 := ℂ)).comp (preLinkMidContractionOp B)).extend
    (UniformSpace.Completion.toComplL (𝕜 := ℂ))

@[simp] lemma osLinkMidContraction_coe (u : OSPreHilbertC D₀) :
    osLinkMidContraction B (u : OSHilbertC D₀) =
      (preLinkMidContractionOp B u : OSHilbertC D₁) := by
  unfold osLinkMidContraction
  exact ContinuousLinearMap.extend_eq _ UniformSpace.Completion.denseRange_coe
    (UniformSpace.Completion.isUniformInducing_coe _) u

@[simp] theorem osLinkMidContraction_osEmbed (f : ι₀ →₀ ℂ) :
    osLinkMidContraction B (osEmbed D₀ f) = osEmbed D₁ (osStepLin B f) :=
  osLinkMidContraction_coe B (osPreEmbed D₀ f)

/-- Exact inner-product identity `⟪ι u, ι v⟫_{1/2} = ⟪u, T_1 v⟫_{t=0}` on the completed spaces. -/
theorem osLinkMidContraction_inner (u v : OSHilbertC D₀) :
    ⟪osLinkMidContraction B u, osLinkMidContraction B v⟫_ℂ =
      ⟪u, osTransferOp D₀ 1 v⟫_ℂ := by
  refine UniformSpace.Completion.induction_on₂ u v
    (isClosed_eq
      (((osLinkMidContraction B).continuous.comp continuous_fst).inner
        ((osLinkMidContraction B).continuous.comp continuous_snd))
      (continuous_fst.inner ((osTransferOp D₀ 1).continuous.comp continuous_snd))) fun x y => ?_
  rcases Submodule.Quotient.mk_surjective _ x with ⟨f, rfl⟩
  rcases Submodule.Quotient.mk_surjective _ y with ⟨g, rfl⟩
  change ⟪osLinkMidContraction B (osEmbed D₀ f), osLinkMidContraction B (osEmbed D₀ g)⟫_ℂ =
    ⟪osEmbed D₀ f, osTransferOp D₀ 1 (osEmbed D₀ g)⟫_ℂ
  rw [osLinkMidContraction_osEmbed, osLinkMidContraction_osEmbed, osTransferOp_osEmbed,
    osEmbed_inner, osEmbed_inner]
  exact osInner_step_eq B f g

/-- Exact norm-squared identity `‖ι v‖^2 = (⟪v, T_1 v⟫_{t=0}).re`. -/
theorem osLinkMidContraction_norm_sq (v : OSHilbertC D₀) :
    ‖osLinkMidContraction B v‖ ^ 2 = (⟪v, osTransferOp D₀ 1 v⟫_ℂ).re := by
  rw [← osLinkMidContraction_inner B v v, inner_self_eq_norm_sq_to_K]
  simp [sq]

theorem osLinkMidContraction_norm_apply_le (v : OSHilbertC D₀) :
    ‖osLinkMidContraction B v‖ ≤ ‖v‖ := by
  refine UniformSpace.Completion.induction_on v
    (isClosed_le (osLinkMidContraction B).continuous.norm continuous_norm) fun x => ?_
  rw [osLinkMidContraction_coe, UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
  exact (LinearMap.mkContinuous_apply (preLinkMidContractionLin B) 1
    (preLinkMidContractionLin_norm_le B) x).symm ▸
    by simpa [one_mul] using preLinkMidContractionLin_norm_le B x

theorem osLinkMidContraction_norm_le_one : ‖osLinkMidContraction B‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    rw [one_mul]; exact osLinkMidContraction_norm_apply_le B v

theorem osLinkMidContraction_vacuum :
    osLinkMidContraction B (osVacuum D₀) = osVacuum D₁ := by
  rw [osVacuum, osVacuum, osLinkMidContraction_osEmbed, osStepLin_single, B.step_zero]

theorem osLinkMidContraction_intertwine (t : ℕ) :
    (osLinkMidContraction B).comp (osTransferOp D₀ t) =
      (osTransferOp D₁ t).comp (osLinkMidContraction B) := by
  ext v
  refine UniformSpace.Completion.induction_on v
    (isClosed_eq ((osLinkMidContraction B).comp (osTransferOp D₀ t)).continuous
      ((osTransferOp D₁ t).comp (osLinkMidContraction B)).continuous) fun x => ?_
  rcases Submodule.Quotient.mk_surjective _ x with ⟨f, rfl⟩
  change osLinkMidContraction B (osTransferOp D₀ t (osEmbed D₀ f)) =
    osTransferOp D₁ t (osLinkMidContraction B (osEmbed D₀ f))
  rw [osTransferOp_osEmbed, osLinkMidContraction_osEmbed, osLinkMidContraction_osEmbed,
    osTransferOp_osEmbed, osStepLin_timeShift]

/-- **Single-Step Transfer Positivity (`T_1 ≥ 0`, Positive Semidefinite):**
For EVERY `v : OSHilbertC D₀`, `0 ≤ (⟪v, T_1 v⟫_ℂ).re` and `(⟪v, T_1 v⟫_ℂ).im = 0`. -/
theorem osTransferOp_one_pos (B : OSLinkMidBridge D₀ D₁) (v : OSHilbertC D₀) :
    0 ≤ (⟪v, osTransferOp D₀ 1 v⟫_ℂ).re ∧ (⟪v, osTransferOp D₀ 1 v⟫_ℂ).im = 0 := by
  rw [← osLinkMidContraction_inner B v v, inner_self_eq_norm_sq_to_K]
  simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re,
    Complex.ofReal_im, and_true]
  exact sq_nonneg _

/-- **All-Time Transfer Positivity (`T_t ≥ 0` for EVERY `t : ℕ`):**
For EVERY `t : ℕ` (both even and odd) and EVERY `v : OSHilbertC D₀`,
`0 ≤ (⟪v, T_t v⟫_ℂ).re` and `(⟪v, T_t v⟫_ℂ).im = 0`. -/
theorem osTransferOp_all_pos (B : OSLinkMidBridge D₀ D₁) (t : ℕ) (v : OSHilbertC D₀) :
    0 ≤ (⟪v, osTransferOp D₀ t v⟫_ℂ).re ∧ (⟪v, osTransferOp D₀ t v⟫_ℂ).im = 0 := by
  rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul]; exact osTransferOp_even_pos D₀ k v
  · have hEq : ⟪v, osTransferOp D₀ (2 * k + 1) v⟫_ℂ =
        ⟪osTransferOp D₀ k v, osTransferOp D₀ 1 (osTransferOp D₀ k v)⟫_ℂ := by
      rw [show 2 * k + 1 = k + (1 + k) by omega, osTransferOp_add, osTransferOp_add,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, osTransferOp_inner_left]
    rw [hEq]; exact osTransferOp_one_pos B (osTransferOp D₀ k v)

/-- Exact operator factorization `ι^* ∘ ι = T_1`. -/
theorem osLinkMidContraction_adjoint_comp :
    (ContinuousLinearMap.adjoint (osLinkMidContraction B)).comp (osLinkMidContraction B) =
      osTransferOp D₀ 1 := by
  ext v
  refine ext_inner_left ℂ fun u => ?_
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  exact osLinkMidContraction_inner B u v

/-- Exact kernel characterization `ι v = 0 ↔ T_1 v = 0`. -/
theorem osLinkMidContraction_ker_iff (v : OSHilbertC D₀) :
    osLinkMidContraction B v = 0 ↔ osTransferOp D₀ 1 v = 0 := by
  constructor
  · intro h0
    refine ext_inner_left ℂ fun u => ?_
    rw [← osLinkMidContraction_inner B u v, h0, inner_zero_right, inner_zero_right]
  · intro h0
    have hSq : ‖osLinkMidContraction B v‖ ^ 2 = 0 := by
      rw [osLinkMidContraction_norm_sq B v, h0, inner_zero_right]; simp
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hSq)

theorem osLinkMidContraction_ker_eq :
    LinearMap.ker (osLinkMidContraction B).toLinearMap =
      LinearMap.ker (osTransferOp D₀ 1).toLinearMap := by
  ext v; exact osLinkMidContraction_ker_iff B v

/-- Non-kernel characterization: `T_1 v ≠ 0 ↔ 0 < (⟪v, T_1 v⟫_ℂ).re`. -/
theorem osTransferOp_one_ne_zero_iff (B : OSLinkMidBridge D₀ D₁) (v : OSHilbertC D₀) :
    osTransferOp D₀ 1 v ≠ 0 ↔ 0 < (⟪v, osTransferOp D₀ 1 v⟫_ℂ).re := by
  rw [← osLinkMidContraction_norm_sq B v, ne_eq, ← osLinkMidContraction_ker_iff B v]
  constructor
  · intro hne; exact pow_pos (norm_pos_iff.mpr hne) 2
  · intro hpos h0; rw [h0, norm_zero, zero_pow two_ne_zero] at hpos; linarith

/-! ### 2. Surviving-State Non-Triviality Criterion (`dim ran T_1 ≥ 2`, `dim ℋ_{1/2} ≥ 2`) -/

private lemma two_orth_rank_ge_two {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {u w : E} (hu : u ≠ 0) (hw : w ≠ 0) (hOrth : ⟪u, w⟫_ℂ = 0) :
    LinearIndependent ℂ ![u, w] ∧ (2 : Cardinal) ≤ Module.rank ℂ E := by
  have hLI : LinearIndependent ℂ ![u, w] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hSum : g 0 • u + g 1 • w = 0 := by simpa [Fin.sum_univ_two] using hg
    have h0 : g 0 = 0 := by
      have hInn := congrArg (fun z => ⟪u, z⟫_ℂ) hSum
      simp only [inner_add_right, inner_smul_right, hOrth, mul_zero, add_zero,
        inner_zero_right] at hInn
      exact (mul_eq_zero.mp hInn).resolve_right (inner_self_ne_zero.mpr hu)
    have h1 : g 1 = 0 := by
      rw [h0, zero_smul, zero_add] at hSum
      have hInn := congrArg (fun z => ⟪w, z⟫_ℂ) hSum
      simp only [inner_smul_right, inner_zero_right] at hInn
      exact (mul_eq_zero.mp hInn).resolve_right (inner_self_ne_zero.mpr hw)
    fin_cases i <;> assumption
  have hRank : (2 : Cardinal) ≤ Module.rank ℂ E := by
    simpa using hLI.cardinal_lift_le_rank
  exact ⟨hLI, hRank⟩

/-- **Surviving-State Non-Triviality Theorem:**
If `v : OSHilbertC D₀` is orthogonal to the vacuum `Ω₀` and satisfies `0 < (⟪v, T_1 v⟫_ℂ).re`,
then `v` survives one step of time evolution (`T_1 v ≠ 0`, `ι v ≠ 0`), and:
- `Ω₀` and `T_1 v` are orthogonal and linearly independent inside both `LinearMap.range T_1` and
  `(LinearMap.ker T_1)ᗮ`, giving `2 ≤ Module.rank ℂ (LinearMap.range T_1)` and
  `2 ≤ Module.rank ℂ (LinearMap.ker T_1)ᗮ`;
- `Ω₁` and `ι v` are orthogonal and linearly independent in `OSHilbertC D₁`, giving
  `2 ≤ Module.rank ℂ (OSHilbertC D₁)`. -/
theorem osTransfer_surviving_dim_ge_two {v : OSHilbertC D₀}
    (hOrth : ⟪osVacuum D₀, v⟫_ℂ = 0)
    (hPos : 0 < (⟪v, osTransferOp D₀ 1 v⟫_ℂ).re) :
    let T₁ := osTransferOp D₀ 1
    let ι := osLinkMidContraction B
    T₁ v ≠ 0 ∧ 0 < ‖T₁ v‖ ∧ ⟪osVacuum D₀, T₁ v⟫_ℂ = 0 ∧
      LinearIndependent ℂ ![osVacuum D₀, T₁ v] ∧
      (2 : Cardinal) ≤ Module.rank ℂ (LinearMap.range T₁.toLinearMap) ∧
      (2 : Cardinal) ≤ Module.rank ℂ (LinearMap.ker T₁.toLinearMap)ᗮ ∧
      ι v ≠ 0 ∧ ⟪osVacuum D₁, ι v⟫_ℂ = 0 ∧
      LinearIndependent ℂ ![osVacuum D₁, ι v] ∧
      (2 : Cardinal) ≤ Module.rank ℂ (OSHilbertC D₁) := by
  intro T₁ ι
  have hT1Ne : T₁ v ≠ 0 := (osTransferOp_one_ne_zero_iff B v).mpr hPos
  have hNormPos : 0 < ‖T₁ v‖ := norm_pos_iff.mpr hT1Ne
  have hOrthT1 : ⟪osVacuum D₀, T₁ v⟫_ℂ = 0 := by
    rw [← osTransferOp_inner_left D₀ 1, osTransferOp_vacuum D₀ 1, hOrth]
  have hLIT1 := two_orth_rank_ge_two (osVacuum_ne_zero D₀) hT1Ne hOrthT1
  have hVacMemRange : osVacuum D₀ ∈ LinearMap.range T₁.toLinearMap :=
    ⟨osVacuum D₀, osTransferOp_vacuum D₀ 1⟩
  have hTvMemRange : T₁ v ∈ LinearMap.range T₁.toLinearMap := ⟨v, rfl⟩
  let uR : LinearMap.range T₁.toLinearMap := ⟨osVacuum D₀, hVacMemRange⟩
  let wR : LinearMap.range T₁.toLinearMap := ⟨T₁ v, hTvMemRange⟩
  have hRankRange : (2 : Cardinal) ≤ Module.rank ℂ (LinearMap.range T₁.toLinearMap) := by
    have huR : uR ≠ 0 := fun h => osVacuum_ne_zero D₀ (congrArg Subtype.val h)
    have hwR : wR ≠ 0 := fun h => hT1Ne (congrArg Subtype.val h)
    have hOR : ⟪uR, wR⟫_ℂ = 0 := hOrthT1
    exact (two_orth_rank_ge_two huR hwR hOR).2
  have hRangeSubKerOrth : ∀ y ∈ LinearMap.range T₁.toLinearMap,
      y ∈ (LinearMap.ker T₁.toLinearMap)ᗮ := by
    rintro _ ⟨x, rfl⟩
    rw [Submodule.mem_orthogonal]
    intro z hz
    have hTz : T₁ z = 0 := LinearMap.mem_ker.mp hz
    change ⟪z, T₁ x⟫_ℂ = 0
    rw [← osTransferOp_inner_left D₀ 1, hTz, inner_zero_left]
  let uK : (LinearMap.ker T₁.toLinearMap)ᗮ := ⟨osVacuum D₀, hRangeSubKerOrth _ hVacMemRange⟩
  let wK : (LinearMap.ker T₁.toLinearMap)ᗮ := ⟨T₁ v, hRangeSubKerOrth _ hTvMemRange⟩
  have hRankKerOrth : (2 : Cardinal) ≤ Module.rank ℂ (LinearMap.ker T₁.toLinearMap)ᗮ := by
    have huK : uK ≠ 0 := fun h => osVacuum_ne_zero D₀ (congrArg Subtype.val h)
    have hwK : wK ≠ 0 := fun h => hT1Ne (congrArg Subtype.val h)
    have hOK : ⟪uK, wK⟫_ℂ = 0 := hOrthT1
    exact (two_orth_rank_ge_two huK hwK hOK).2
  have hIotaNe : ι v ≠ 0 := mt (osLinkMidContraction_ker_iff B v).mp hT1Ne
  have hOrthIota : ⟪osVacuum D₁, ι v⟫_ℂ = 0 := by
    rw [← osLinkMidContraction_vacuum B, osLinkMidContraction_inner B, hOrthT1]
  have hLIIota := two_orth_rank_ge_two (osVacuum_ne_zero D₁) hIotaNe hOrthIota
  exact ⟨hT1Ne, hNormPos, hOrthT1, hLIT1.1, hRankRange, hRankKerOrth,
    hIotaNe, hOrthIota, hLIIota.1, hLIIota.2⟩

/-! ### 3. Euclidean One-Step Energy Functional & Non-Kernel Hamiltonian Domain -/

/-- Non-kernel Hamiltonian domain `{ v | T_1 v ≠ 0 }` on which `-log T_1` is finite (states
annihilated by `T_1` correspond to infinite Euclidean energy and are excluded). -/
def osHamiltonianDomain : Set (OSHilbertC D₀) := { v | osTransferOp D₀ 1 v ≠ 0 }

/-- Euclidean one-step energy / decay functional `E(v) = -log((⟪v, T_1 v⟫_ℂ).re / ‖v‖^2)`,
meaningful on non-kernel states `v ∈ osHamiltonianDomain` (`T_1 v ≠ 0`). -/
def osStepEnergy (v : OSHilbertC D₀) : ℝ :=
  -Real.log ((⟪v, osTransferOp D₀ 1 v⟫_ℂ).re / ‖v‖ ^ 2)

/-- For every non-kernel state `v` (`T_1 v ≠ 0`), `(⟪v, T_1 v⟫_ℂ).re / ‖v‖^2 ∈ (0, 1]`,
`0 ≤ osStepEnergy B v`, and `(⟪v, T_1 v⟫_ℂ).re = exp(-E(v)) ‖v‖^2`. -/
theorem osStepEnergy_properties (B : OSLinkMidBridge D₀ D₁) {v : OSHilbertC D₀}
    (hv : v ∈ osHamiltonianDomain (D₀ := D₀)) :
    0 < (⟪v, osTransferOp D₀ 1 v⟫_ℂ).re / ‖v‖ ^ 2 ∧
    (⟪v, osTransferOp D₀ 1 v⟫_ℂ).re / ‖v‖ ^ 2 ≤ 1 ∧
    0 ≤ osStepEnergy (D₀ := D₀) v ∧
    (⟪v, osTransferOp D₀ 1 v⟫_ℂ).re = Real.exp (-osStepEnergy (D₀ := D₀) v) * ‖v‖ ^ 2 := by
  have hvNe : v ≠ 0 := fun h0 => hv (by simp [h0])
  have hPos : 0 < (⟪v, osTransferOp D₀ 1 v⟫_ℂ).re := (osTransferOp_one_ne_zero_iff B v).mp hv
  have hNormSqPos : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hvNe) 2
  have hLe : (⟪v, osTransferOp D₀ 1 v⟫_ℂ).re ≤ ‖v‖ ^ 2 := by
    calc (⟪v, osTransferOp D₀ 1 v⟫_ℂ).re
        ≤ ‖⟪v, osTransferOp D₀ 1 v⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖v‖ * ‖osTransferOp D₀ 1 v‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_left (osTransferOp_norm_apply_le D₀ 1 v) (norm_nonneg _)
      _ = ‖v‖ ^ 2 := (sq _).symm
  have hRatPos : 0 < (⟪v, osTransferOp D₀ 1 v⟫_ℂ).re / ‖v‖ ^ 2 := div_pos hPos hNormSqPos
  have hRatLe : (⟪v, osTransferOp D₀ 1 v⟫_ℂ).re / ‖v‖ ^ 2 ≤ 1 := (div_le_one hNormSqPos).mpr hLe
  have hEnergyNN : 0 ≤ osStepEnergy (D₀ := D₀) v := by
    unfold osStepEnergy; linarith [Real.log_nonpos hRatPos.le hRatLe]
  have hDecay : (⟪v, osTransferOp D₀ 1 v⟫_ℂ).re =
      Real.exp (-osStepEnergy (D₀ := D₀) v) * ‖v‖ ^ 2 := by
    unfold osStepEnergy
    rw [neg_neg, Real.exp_log hRatPos, div_mul_cancel₀ _ hNormSqPos.ne']
  exact ⟨hRatPos, hRatLe, hEnergyNN, hDecay⟩

/-- Vacuum lies in the non-kernel Hamiltonian domain with zero Euclidean energy `E(Ω) = 0`. -/
theorem osStepEnergy_vacuum :
    osVacuum D₀ ∈ osHamiltonianDomain (D₀ := D₀) ∧ osStepEnergy (D₀ := D₀) (osVacuum D₀) = 0 := by
  have hMem : osVacuum D₀ ∈ osHamiltonianDomain (D₀ := D₀) := by
    change osTransferOp D₀ 1 (osVacuum D₀) ≠ 0
    rw [osTransferOp_vacuum]; exact osVacuum_ne_zero D₀
  have hE : osStepEnergy (D₀ := D₀) (osVacuum D₀) = 0 := by
    unfold osStepEnergy
    rw [osTransferOp_vacuum, inner_self_eq_norm_sq_to_K, osVacuum_norm]
    simp
  exact ⟨hMem, hE⟩

/-- On the orthogonal complement `(LinearMap.ker T_1)ᗮ`, `T_1` is strictly positive on every
nonzero vector (so every nonzero vector of `(ker T_1)ᗮ` lies in `osHamiltonianDomain`). -/
theorem osTransfer_strict_pos_on_ker_orth (B : OSLinkMidBridge D₀ D₁) {v : OSHilbertC D₀}
    (hvMem : v ∈ (LinearMap.ker (osTransferOp D₀ 1).toLinearMap)ᗮ) (hvNe : v ≠ 0) :
    v ∈ osHamiltonianDomain (D₀ := D₀) ∧ 0 < (⟪v, osTransferOp D₀ 1 v⟫_ℂ).re := by
  have hT1Ne : osTransferOp D₀ 1 v ≠ 0 := fun h0 => by
    have hInKer : v ∈ LinearMap.ker (osTransferOp D₀ 1).toLinearMap := LinearMap.mem_ker.mpr h0
    have hOrthSelf : ⟪v, v⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp hvMem v hInKer
    exact hvNe (inner_self_eq_zero.mp hOrthSelf)
  exact ⟨hT1Ne, (osTransferOp_one_ne_zero_iff B v).mp hT1Ne⟩

/-- Spectral / semigroup relation on eigenstates: any eigenstate `T_1 v = c • v` (`v ≠ 0`) has real
eigenvalue `c ∈ [0, 1]`; if `v ∈ osHamiltonianDomain` (`T_1 v ≠ 0`), then `c.re ∈ (0, 1]`,
`E(v) = -log c.re ≥ 0`, and `T_t v = exp(-t E(v)) • v` for every `t : ℕ`. -/
theorem osTransfer_eigenstate_decay (B : OSLinkMidBridge D₀ D₁) {v : OSHilbertC D₀} {c : ℂ}
    (hvNe : v ≠ 0) (hEig : osTransferOp D₀ 1 v = c • v) :
    (0 ≤ c.re ∧ c.re ≤ 1 ∧ c.im = 0) ∧
    (v ∈ osHamiltonianDomain (D₀ := D₀) →
      0 < c.re ∧ osStepEnergy (D₀ := D₀) v = -Real.log c.re ∧
      0 ≤ osStepEnergy (D₀ := D₀) v ∧
      ∀ t : ℕ, osTransferOp D₀ t v =
        (Real.exp (-(t : ℝ) * osStepEnergy (D₀ := D₀) v) : ℂ) • v) := by
  have hNormSqPos : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hvNe) 2
  have hInn : ⟪v, osTransferOp D₀ 1 v⟫_ℂ = c * ((‖v‖ ^ 2 : ℝ) : ℂ) := by
    rw [hEig, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
  have hPos := osTransferOp_one_pos B v
  rw [hInn] at hPos
  have hReEq : (c * ((‖v‖ ^ 2 : ℝ) : ℂ)).re = c.re * ‖v‖ ^ 2 := by
    rw [mul_comm, Complex.re_ofReal_mul]; ring
  have hImEq : (c * ((‖v‖ ^ 2 : ℝ) : ℂ)).im = c.im * ‖v‖ ^ 2 := by
    rw [mul_comm, Complex.im_ofReal_mul]; ring
  have hcNN : 0 ≤ c.re := by nlinarith [hPos.1, hReEq]
  have hcIm : c.im = 0 := by nlinarith [hPos.2, hImEq]
  have hcLe : c.re ≤ 1 := by
    have hNorm := osTransferOp_norm_apply_le D₀ 1 v
    rw [hEig, norm_smul] at hNorm
    have hcNorm : ‖c‖ = c.re := by
      have hcEq : c = (c.re : ℂ) := Complex.ext rfl hcIm
      conv_lhs => rw [hcEq]
      rw [Complex.norm_real, Real.norm_of_nonneg hcNN]
    rw [hcNorm] at hNorm
    have hvPos : 0 < ‖v‖ := norm_pos_iff.mpr hvNe
    nlinarith
  refine ⟨⟨hcNN, hcLe, hcIm⟩, fun hvDom => ?_⟩
  have hProp := osStepEnergy_properties B hvDom
  have hRat : (⟪v, osTransferOp D₀ 1 v⟫_ℂ).re / ‖v‖ ^ 2 = c.re := by
    rw [hInn, hReEq, mul_div_cancel_right₀ _ hNormSqPos.ne']
  have hcPos : 0 < c.re := hRat ▸ hProp.1
  have hE : osStepEnergy (D₀ := D₀) v = -Real.log c.re := by
    unfold osStepEnergy; rw [hRat]
  refine ⟨hcPos, hE, hProp.2.2.1, fun t => ?_⟩
  induction t with
  | zero => simp [osTransferOp_zero]
  | succ t ih =>
    rw [add_comm, osTransferOp_add, ContinuousLinearMap.comp_apply, ih, map_smul, hEig, smul_smul]
    congr 1
    have hcEq : c = (c.re : ℂ) := Complex.ext rfl hcIm
    conv_lhs => rw [hcEq]
    rw [← Complex.ofReal_mul, hE]
    congr 1
    rw [show -(((1 + t : ℕ) : ℝ)) * -Real.log c.re = Real.log c.re + -((t : ℝ)) * -Real.log c.re by
      push_cast; ring, Real.exp_add, Real.exp_log hcPos]
    ring

end BridgeConstruction

end
end SymmetryPhysics.LatticeGauge.LatticeTimeEvolution
