/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.SU2.D4ReflectionPositivity
import EverythingIsALie.LatticeGauge.AbelianAndCluster.MathlibOSInnerProduct
import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# Finite-Volume 4D `SU(2)` Lattice Osterwalder–Schrader Hilbert Space Reconstruction

Constructs the finite-volume Osterwalder–Schrader (OS) Hilbert space and correlation inequalities
for 4D `SU(2)` Wilson lattice gauge theory directly from `su2_4d_os_reflection_positivity` and the
Mathlib-native `OSPreHilbert` / `UniformSpace.Completion` pipeline:

1. **Positive-Time Continuous Observables (`PosTimeObs`):** Real subalgebra of continuous
   observables `SU2Config4D (symL4 Lx Ly Lz T) → ℝ` depending only on positive-time links
   `isPosLink4D` (`t ≥ T + 1`), proved equivalent to `SupportedInPosHalf4D` and containing `1` as
   well as every positive-time spatial or temporal plaquette trace `plaqTraceObs`.
2. **Positive-Semidefinite OS Bilinear Form (`osBilin4D`):** Bilinearity, symmetry, positivity
   for every `β ≥ 0`, vacuum normalization `osBilin4D β 1 1 = 1`, Cauchy–Schwarz, and triangle
   inequalities.
3. **OS Pre-Hilbert & Complete Hilbert Space (`OSPreHilbert4D`, `OSHilbert4D`):** Quotient by the
   null space `osNullSpace4D β hβ` (characterized both as `{F | osBilin4D β F F = 0}` and as the
   radical `{F | ∀ G, osBilin4D β F G = 0}`), native Mathlib `InnerProductSpace ℝ` and
   `CompleteSpace` completion, linear embedding `osEmbed4D`, and unit vacuum `osVacuum4D`.
4. **Positive-Time Plaquette Correlator & Variance Positivity:** Gauge-invariant spatial plaquette
   observable `posPlaqTrace4D` at `t = T + 1`, reflection positivity of its two-point correlator,
   orthogonal vacuum decomposition, and the spectral-positivity lower bound
   `(osExpectSU2_4D β (fun _ => 1) F.val) ^ 2 ≤ osExpectSU2_4D β F.val F.val`.

**Scope boundary:** Strictly finite-volume 4D lattice OS reconstruction on `symL4 Lx Ly Lz T`.
The 4D thermodynamic limit, continuum limit `β → ∞`, infinite-volume OS reconstruction, and
4D Yang–Mills mass gap remain open.
-/

namespace EverythingIsALie.LatticeGauge.SU2D4
open EverythingIsALie.CompactLie

open EverythingIsALie.LatticeGauge EverythingIsALie.Lie MeasureTheory
open scoped BigOperators Real InnerProductSpace

noncomputable section

section OSHilbert4D

variable {Lx Ly Lz T : ℕ}

/-! ### 1. Positive-Time Continuous Observable Subalgebra `PosTimeObs` -/

private lemma isCrossLink4D_not_isPosLink4D {e : SU2Link4D (symL4 Lx Ly Lz T)}
    (hc : isCrossLink4D e) : ¬ isPosLink4D e := by rcases hc with ⟨_, ht⟩; omega

/-- Every 4D configuration is reconstructed from its crossing, positive-time, and reflected
negative-time restrictions via `mergeConfig4D`. -/
theorem mergeConfig4D_reconstruct (U : SU2Config4D (symL4 Lx Ly Lz T)) :
    mergeConfig4D (fun e => U e.1) (fun e => U e.1) (fun e => reflectConfig4D U e.1) = U := by
  funext e
  unfold mergeConfig4D
  by_cases hc : isCrossLink4D e
  · rw [dif_pos hc]
  · rw [dif_neg hc]
    by_cases hp : isPosLink4D e
    · rw [dif_pos hp]
    · rw [dif_neg hp]; simp only [reflectConfig4D, reflectLink4D_invol]; simp; split_ifs <;> simp

/-- Equivalence between `SupportedInPosHalf4D` and depending solely on `isPosLink4D` links. -/
theorem supportedInPosHalf4D_iff_posLink_eq (F : SU2Config4D (symL4 Lx Ly Lz T) → ℝ) :
    SupportedInPosHalf4D F ↔
      ∀ U V : SU2Config4D (symL4 Lx Ly Lz T), (∀ e, isPosLink4D e → U e = V e) → F U = F V := by
  constructor
  · intro hF U V hUV
    have hP : (fun e : PosLink4D Lx Ly Lz T => U e.1) = (fun e : PosLink4D Lx Ly Lz T => V e.1) :=
      funext fun e => hUV e.1 e.2
    rw [← mergeConfig4D_reconstruct U, ← mergeConfig4D_reconstruct V, hP]
    exact hF _ _ _ _ _
  · intro hF uC₁ uC₂ uP uM₁ uM₂
    apply hF
    intro e hp
    unfold mergeConfig4D
    rw [dif_neg (fun hc => isCrossLink4D_not_isPosLink4D hc hp), dif_pos hp,
      dif_neg (fun hc => isCrossLink4D_not_isPosLink4D hc hp), dif_pos hp]

/-- Real subalgebra of continuous 4D `SU(2)` observables supported strictly on positive-time links
`t ≥ T + 1`. -/
def posTimeObsSubalgebra (Lx Ly Lz T : ℕ) :
    Subalgebra ℝ (SU2Config4D (symL4 Lx Ly Lz T) → ℝ) where
  carrier := {F | Continuous F ∧
    ∀ U V : SU2Config4D (symL4 Lx Ly Lz T), (∀ e, isPosLink4D e → U e = V e) → F U = F V}
  mul_mem' := fun ⟨hcF, hsF⟩ ⟨hcG, hsG⟩ =>
    ⟨hcF.mul hcG, fun U V hUV => by simp [Pi.mul_apply, hsF U V hUV, hsG U V hUV]⟩
  one_mem' := ⟨continuous_const, fun _ _ _ => rfl⟩
  add_mem' := fun ⟨hcF, hsF⟩ ⟨hcG, hsG⟩ =>
    ⟨hcF.add hcG, fun U V hUV => by simp [Pi.add_apply, hsF U V hUV, hsG U V hUV]⟩
  zero_mem' := ⟨continuous_const, fun _ _ _ => rfl⟩
  algebraMap_mem' := fun c => ⟨continuous_const, fun _ _ _ => rfl⟩

/-- The real vector space (and algebra) of continuous positive-time observables on
`symL4 Lx Ly Lz T`. -/
abbrev PosTimeObs (Lx Ly Lz T : ℕ) : Type := posTimeObsSubalgebra Lx Ly Lz T

namespace PosTimeObs

theorem continuous (F : PosTimeObs Lx Ly Lz T) : Continuous F.val := F.property.1
theorem supported_pos (F : PosTimeObs Lx Ly Lz T) :
    ∀ U V : SU2Config4D (symL4 Lx Ly Lz T), (∀ e, isPosLink4D e → U e = V e) → F.val U = F.val V :=
  F.property.2
theorem supportedInPosHalf4D (F : PosTimeObs Lx Ly Lz T) : SupportedInPosHalf4D F.val :=
  (supportedInPosHalf4D_iff_posLink_eq F.val).mpr F.supported_pos
@[simp] theorem val_one : ((1 : PosTimeObs Lx Ly Lz T).val) = fun _ => (1 : ℝ) := rfl

end PosTimeObs

/-- Any plaquette with base time `t ≥ T + 1` depends solely on positive-time links. -/
theorem plaqSU2M_4D_eq_of_posLink_eq {U V : SU2Config4D (symL4 Lx Ly Lz T)}
    (hUV : ∀ e, isPosLink4D e → U e = V e) {p : Plaq4D (symL4 Lx Ly Lz T)} (hp : isPosPlaq4D p) :
    plaqSU2M_4D U p = plaqSU2M_4D V p := by
  rcases p with ⟨⟨⟨μ, ν⟩, hμν⟩, ⟨v, hμ, hν⟩⟩
  dsimp only at hμ hν
  have hμ3 : μ ≠ 3 := fun h => by subst h; exact absurd hμν (not_lt.mpr (Fin.le_last ν))
  have ht : T + 1 ≤ (v 3).1 := hp
  have hp2 : isPosLink4D (mkLink4D (step4D v μ hμ) ν
      (by rw [step4D_apply_ne _ _ (ne_of_gt hμν)]; exact hν)) := by
    show T + 1 ≤ (step4D v μ hμ 3).1
    rw [step4D_apply_ne _ _ hμ3.symm]; exact ht
  have hp3 : isPosLink4D (mkLink4D (step4D v ν hν) μ
      (by rw [step4D_apply_ne _ _ (ne_of_lt hμν)]; exact hμ)) := by
    show T + 1 ≤ (step4D v ν hν 3).1
    by_cases hν3 : ν = 3
    · subst hν3; simp [step4D_apply_self]; omega
    · rw [step4D_apply_ne _ _ (Ne.symm hν3)]; exact ht
  dsimp only [plaqSU2M_4D]
  rw [hUV _ ht, hUV _ hp2, hUV _ hp3, hUV _ ht]

/-- Every positive-time spatial or temporal plaquette trace (`t ≥ T + 1`) belongs to
`PosTimeObs Lx Ly Lz T`. -/
def plaqTraceObs (p : Plaq4D (symL4 Lx Ly Lz T)) (hp : isPosPlaq4D p) : PosTimeObs Lx Ly Lz T :=
  ⟨fun U => su2TraceM (plaqSU2M_4D U p),
   su2TraceM_continuous.comp (plaqSU2M_4D_continuous p),
   fun _ _ hUV => congrArg su2TraceM (plaqSU2M_4D_eq_of_posLink_eq hUV hp)⟩

theorem plaqTraceObs_gauge_invariant (p : Plaq4D (symL4 Lx Ly Lz T)) (hp : isPosPlaq4D p)
    (g : Site4D (symL4 Lx Ly Lz T) → CompactSU 2) (U : SU2Config4D (symL4 Lx Ly Lz T)) :
    (plaqTraceObs p hp).val (su2GaugeActM4D g U) = (plaqTraceObs p hp).val U := by
  simp only [plaqTraceObs, plaqSU2M_4D_gauge_covariant, su2TraceM_conj]

/-! ### 2. Positive-Semidefinite OS Bilinear Form & Cauchy–Schwarz -/

/-- The 4D `SU(2)` Osterwalder–Schrader bilinear pairing on `PosTimeObs Lx Ly Lz T`. -/
def osBilin4D (β : ℝ) (F G : PosTimeObs Lx Ly Lz T) : ℝ :=
  osExpectSU2_4D β F.val G.val

private lemma osIntegrand_continuous (β : ℝ) (F G : PosTimeObs Lx Ly Lz T) :
    Continuous (fun U : SU2Config4D (symL4 Lx Ly Lz T) =>
      wilsonBoltzmannSU2M_4D β U * F.val (reflectConfig4D U) * G.val U) :=
  ((wilsonBoltzmannSU2M_4D_continuous β).mul (F.continuous.comp reflectConfig4D_continuous)).mul
    G.continuous

theorem osBilin4D_add_left (β : ℝ) (F G H : PosTimeObs Lx Ly Lz T) :
    osBilin4D β (F + G) H = osBilin4D β F H + osBilin4D β G H := by
  unfold osBilin4D osExpectSU2_4D
  rw [← add_div, ← integral_add (integrable_of_continuous_compact (osIntegrand_continuous β F H))
    (integrable_of_continuous_compact (osIntegrand_continuous β G H))]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  change wilsonBoltzmannSU2M_4D β U * (F.val (reflectConfig4D U) + G.val (reflectConfig4D U)) *
      H.val U = _
  ring

theorem osBilin4D_smul_left (β : ℝ) (c : ℝ) (F G : PosTimeObs Lx Ly Lz T) :
    osBilin4D β (c • F) G = c * osBilin4D β F G := by
  unfold osBilin4D osExpectSU2_4D
  rw [← mul_div_assoc, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  change wilsonBoltzmannSU2M_4D β U * (c * F.val (reflectConfig4D U)) * G.val U = _
  ring

theorem osBilin4D_symm (β : ℝ) (F G : PosTimeObs Lx Ly Lz T) :
    osBilin4D β F G = osBilin4D β G F :=
  osExpectSU2_4D_symm β F.continuous G.continuous

theorem osBilin4D_add_right (β : ℝ) (F G H : PosTimeObs Lx Ly Lz T) :
    osBilin4D β F (G + H) = osBilin4D β F G + osBilin4D β F H := by
  rw [osBilin4D_symm, osBilin4D_add_left, osBilin4D_symm, osBilin4D_symm β H F]

theorem osBilin4D_smul_right (β : ℝ) (c : ℝ) (F G : PosTimeObs Lx Ly Lz T) :
    osBilin4D β F (c • G) = c * osBilin4D β F G := by
  rw [osBilin4D_symm, osBilin4D_smul_left, osBilin4D_symm]

theorem osBilin4D_sub_left (β : ℝ) (F G H : PosTimeObs Lx Ly Lz T) :
    osBilin4D β (F - G) H = osBilin4D β F H - osBilin4D β G H := by
  rw [sub_eq_add_neg, osBilin4D_add_left, show -G = (-1 : ℝ) • G by simp, osBilin4D_smul_left]; ring

theorem osBilin4D_sub_right (β : ℝ) (F G H : PosTimeObs Lx Ly Lz T) :
    osBilin4D β F (G - H) = osBilin4D β F G - osBilin4D β F H := by
  rw [osBilin4D_symm, osBilin4D_sub_left, osBilin4D_symm, osBilin4D_symm β H F]

/-- Positive semidefiniteness of `osBilin4D` for all `β ≥ 0`, directly from
`su2_4d_os_reflection_positivity`. -/
theorem osBilin4D_self_nonneg {β : ℝ} (hβ : 0 ≤ β) (F : PosTimeObs Lx Ly Lz T) :
    0 ≤ osBilin4D β F F :=
  su2_4d_os_reflection_positivity hβ F.continuous F.supportedInPosHalf4D

/-- Vacuum normalization `osBilin4D β 1 1 = 1`. -/
theorem osBilin4D_one_one (β : ℝ) :
    osBilin4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T) β 1 1 = 1 :=
  osExpectSU2_4D_const_one β

/-- Packaging `osBilin4D` as an `OSBilinearForm (PosTimeObs Lx Ly Lz T)` for Mathlib OS
reconstruction. -/
def osBilinForm4D (β : ℝ) (hβ : 0 ≤ β) : OSBilinearForm (PosTimeObs Lx Ly Lz T) where
  toFun := osBilin4D β
  add_left := osBilin4D_add_left β
  smul_left := osBilin4D_smul_left β
  symm := osBilin4D_symm β
  pos_semidef := osBilin4D_self_nonneg hβ

/-- Associated Mathlib `LinearMap.BilinForm ℝ (PosTimeObs Lx Ly Lz T)`. -/
abbrev osMathlibBilin4D (β : ℝ) (hβ : 0 ≤ β) :
    LinearMap.BilinForm ℝ (PosTimeObs Lx Ly Lz T) :=
  (osBilinForm4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T) β hβ).toMathlibBilinForm

/-- **Exact OS Cauchy–Schwarz Inequality:** `(osBilin4D β F G)^2 ≤ osBilin4D β F F * osBilin4D β G G`
for every `β ≥ 0`. -/
theorem osBilin4D_cauchy_schwarz {β : ℝ} (hβ : 0 ≤ β) (F G : PosTimeObs Lx Ly Lz T) :
    (osBilin4D β F G) ^ 2 ≤ osBilin4D β F F * osBilin4D β G G :=
  bilinForm_cauchy_schwarz (osMathlibBilin4D β hβ)
    (osBilinForm4D β hβ).toMathlibBilinForm_isSymm
    (osBilinForm4D β hβ).toMathlibBilinForm_pos F G

/-- Magnitude form of OS Cauchy–Schwarz:
`|osBilin4D β F G| ≤ √(osBilin4D β F F) * √(osBilin4D β G G)`. -/
theorem osBilin4D_abs_le {β : ℝ} (hβ : 0 ≤ β) (F G : PosTimeObs Lx Ly Lz T) :
    |osBilin4D β F G| ≤ Real.sqrt (osBilin4D β F F) * Real.sqrt (osBilin4D β G G) := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (osBilin4D_self_nonneg hβ F)]
  exact Real.sqrt_le_sqrt (osBilin4D_cauchy_schwarz hβ F G)

/-! ### 3. Finite-Volume 4D `SU(2)` OS Pre-Hilbert & Complete Hilbert Space -/

/-- The OS null subspace `{F : PosTimeObs Lx Ly Lz T | osBilin4D β F F = 0}` as a Mathlib
`Submodule ℝ (PosTimeObs Lx Ly Lz T)`. -/
def osNullSpace4D (β : ℝ) (hβ : 0 ≤ β) : Submodule ℝ (PosTimeObs Lx Ly Lz T) :=
  osBilinNull (osMathlibBilin4D β hβ)
    (osBilinForm4D β hβ).toMathlibBilinForm_isSymm
    (osBilinForm4D β hβ).toMathlibBilinForm_pos

@[simp]
theorem mem_osNullSpace4D_iff {β : ℝ} (hβ : 0 ≤ β) (F : PosTimeObs Lx Ly Lz T) :
    F ∈ osNullSpace4D β hβ ↔ osBilin4D β F F = 0 := Iff.rfl

/-- Radical characterization: `F ∈ osNullSpace4D β hβ ↔ ∀ G, osBilin4D β F G = 0`. -/
theorem mem_osNullSpace4D_iff_forall {β : ℝ} (hβ : 0 ≤ β) (F : PosTimeObs Lx Ly Lz T) :
    F ∈ osNullSpace4D β hβ ↔ ∀ G : PosTimeObs Lx Ly Lz T, osBilin4D β F G = 0 :=
  mem_osBilinNull_iff_forall (osMathlibBilin4D β hβ)
    (osBilinForm4D β hβ).toMathlibBilinForm_isSymm
    (osBilinForm4D β hβ).toMathlibBilinForm_pos F

theorem osNullSpace4D_eq_ker {β : ℝ} (hβ : 0 ≤ β) :
    osNullSpace4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T) β hβ =
      LinearMap.ker (osMathlibBilin4D β hβ) :=
  osBilinNull_eq_ker (osMathlibBilin4D β hβ)
    (osBilinForm4D β hβ).toMathlibBilinForm_isSymm
    (osBilinForm4D β hβ).toMathlibBilinForm_pos

/-- The OS pre-Hilbert quotient `PosTimeObs Lx Ly Lz T ⧸ osNullSpace4D β hβ`, inheriting native
Mathlib `NormedAddCommGroup` and `InnerProductSpace ℝ` instances from `OSPreHilbert`. -/
abbrev OSPreHilbert4D (Lx Ly Lz T : ℕ) (β : ℝ) (hβ : 0 ≤ β) : Type :=
  OSPreHilbert (osMathlibBilin4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T) β hβ)
    (osBilinForm4D β hβ).toMathlibBilinForm_isSymm
    (osBilinForm4D β hβ).toMathlibBilinForm_pos

/-- Canonical quotient map `PosTimeObs Lx Ly Lz T →ₗ[ℝ] OSPreHilbert4D Lx Ly Lz T β hβ`. -/
def osPreEmbed4D (β : ℝ) (hβ : 0 ≤ β) :
    PosTimeObs Lx Ly Lz T →ₗ[ℝ] OSPreHilbert4D Lx Ly Lz T β hβ :=
  osPreHilbertMk (osMathlibBilin4D β hβ)
    (osBilinForm4D β hβ).toMathlibBilinForm_isSymm
    (osBilinForm4D β hβ).toMathlibBilinForm_pos

/-- **Exact OS Triangle Inequality:**
`√(osBilin4D β (F + G) (F + G)) ≤ √(osBilin4D β F F) + √(osBilin4D β G G)`. -/
theorem osBilin4D_triangle {β : ℝ} (hβ : 0 ≤ β) (F G : PosTimeObs Lx Ly Lz T) :
    Real.sqrt (osBilin4D β (F + G) (F + G)) ≤
      Real.sqrt (osBilin4D β F F) + Real.sqrt (osBilin4D β G G) := by
  have h := norm_add_le (osPreEmbed4D β hβ F) (osPreEmbed4D β hβ G)
  rw [← map_add] at h
  dsimp only [osPreEmbed4D] at h
  rw [osPreHilbert_norm_mk, osPreHilbert_norm_mk, osPreHilbert_norm_mk] at h
  exact h

/-- **Complete Finite-Volume 4D `SU(2)` OS Hilbert Space (`OSHilbert4D`):**
Metric completion of `OSPreHilbert4D`, carrying native Mathlib `InnerProductSpace ℝ` and
`CompleteSpace` instances. -/
abbrev OSHilbert4D (Lx Ly Lz T : ℕ) (β : ℝ) (hβ : 0 ≤ β) : Type :=
  UniformSpace.Completion (OSPreHilbert4D Lx Ly Lz T β hβ)

/-- Canonical linear embedding `PosTimeObs Lx Ly Lz T →ₗ[ℝ] OSHilbert4D Lx Ly Lz T β hβ`. -/
def osEmbed4D (β : ℝ) (hβ : 0 ≤ β) :
    PosTimeObs Lx Ly Lz T →ₗ[ℝ] OSHilbert4D Lx Ly Lz T β hβ :=
  (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (E := OSPreHilbert4D Lx Ly Lz T β hβ)).toLinearMap.comp
    (osPreEmbed4D β hβ)

/-- **OS Reconstruction Inner-Product Identity:**
`⟪osEmbed4D β hβ F, osEmbed4D β hβ G⟫_ℝ = osExpectSU2_4D β F.val G.val`. -/
@[simp]
theorem osInner_eq_osExpect {β : ℝ} (hβ : 0 ≤ β) (F G : PosTimeObs Lx Ly Lz T) :
    ⟪osEmbed4D β hβ F, osEmbed4D β hβ G⟫_ℝ = osExpectSU2_4D β F.val G.val := by
  change ⟪UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (osPreEmbed4D β hβ F),
    UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (osPreEmbed4D β hβ G)⟫_ℝ = osBilin4D β F G
  rw [LinearIsometry.inner_map_map]
  rfl

theorem osNorm_sq_eq_osExpect {β : ℝ} (hβ : 0 ≤ β) (F : PosTimeObs Lx Ly Lz T) :
    ‖osEmbed4D β hβ F‖ ^ 2 = osExpectSU2_4D β F.val F.val := by
  rw [← real_inner_self_eq_norm_sq, osInner_eq_osExpect]

theorem osEmbed4D_eq_zero_iff {β : ℝ} (hβ : 0 ≤ β) (F : PosTimeObs Lx Ly Lz T) :
    osEmbed4D β hβ F = 0 ↔ F ∈ osNullSpace4D β hβ := by
  constructor
  · intro h0
    rw [mem_osNullSpace4D_iff]
    have h := osNorm_sq_eq_osExpect hβ F
    rw [h0, norm_zero, zero_pow two_ne_zero] at h
    exact h.symm
  · intro hnull
    have h0 : ‖osEmbed4D β hβ F‖ ^ 2 = 0 := by
      rw [osNorm_sq_eq_osExpect]; exact hnull
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)

/-- The reconstructed finite-volume OS vacuum vector `[1] ∈ OSHilbert4D Lx Ly Lz T β hβ`. -/
def osVacuum4D (β : ℝ) (hβ : 0 ≤ β) : OSHilbert4D Lx Ly Lz T β hβ :=
  osEmbed4D β hβ 1

/-- The OS vacuum vector has unit norm `‖osVacuum4D‖ = 1`. -/
theorem osVacuum4D_norm {β : ℝ} (hβ : 0 ≤ β) :
    ‖osVacuum4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T) β hβ‖ = 1 := by
  have hsq : ‖osVacuum4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T) β hβ‖ ^ 2 = 1 := by
    rw [osVacuum4D, osNorm_sq_eq_osExpect, PosTimeObs.val_one, osExpectSU2_4D_const_one]
  nlinarith [norm_nonneg (osVacuum4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T) β hβ)]

/-- The OS vacuum vector is nonzero, proving `OSHilbert4D` is genuinely nontrivial. -/
theorem osVacuum4D_ne_zero {β : ℝ} (hβ : 0 ≤ β) :
    osVacuum4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T) β hβ ≠ 0 := by
  intro h0
  have hn := osVacuum4D_norm (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T) hβ
  rw [h0, norm_zero] at hn
  norm_num at hn

instance instNontrivial_OSHilbert4D {β : ℝ} (hβ : 0 ≤ β) :
    Nontrivial (OSHilbert4D Lx Ly Lz T β hβ) :=
  ⟨⟨osVacuum4D β hβ, 0, osVacuum4D_ne_zero hβ⟩⟩

/-! ### 4. Positive-Time Plaquette Observables & Connected/Variance Positivity -/

/-- Concrete spatial `(0, 1)`-plaquette located strictly in the positive-time half-lattice at
`t = T + 1` (requiring `0 < Lx` and `0 < Ly`). -/
def posSpatialPlaq4D (hLx : 0 < Lx) (hLy : 0 < Ly) : Plaq4D (symL4 Lx Ly Lz T) :=
  let v : Site4D (symL4 Lx Ly Lz T) := fun μ =>
    match μ with
    | 0 => ⟨0, Nat.zero_lt_succ _⟩
    | 1 => ⟨0, Nat.zero_lt_succ _⟩
    | 2 => ⟨0, Nat.zero_lt_succ _⟩
    | 3 => ⟨T + 1, by show T + 1 < 2 * T + 2; omega⟩
  ⟨⟨(0, 1), by decide⟩, ⟨v, hLx, hLy⟩⟩

theorem isPosPlaq4D_posSpatialPlaq4D (hLx : 0 < Lx) (hLy : 0 < Ly) :
    isPosPlaq4D (posSpatialPlaq4D (Lz := Lz) (T := T) hLx hLy) := le_rfl

/-- Positive-time spatial plaquette trace observable as an element of `PosTimeObs Lx Ly Lz T`. -/
def posPlaqTraceObs4D (hLx : 0 < Lx) (hLy : 0 < Ly) : PosTimeObs Lx Ly Lz T :=
  plaqTraceObs (posSpatialPlaq4D hLx hLy) (isPosPlaq4D_posSpatialPlaq4D hLx hLy)

/-- Underlying gauge-invariant function `posPlaqTrace4D` for the spatial plaquette at `t = T + 1`. -/
def posPlaqTrace4D (hLx : 0 < Lx) (hLy : 0 < Ly) : SU2Config4D (symL4 Lx Ly Lz T) → ℝ :=
  (posPlaqTraceObs4D (Lz := Lz) (T := T) hLx hLy).val

theorem posPlaqTrace4D_gauge_invariant (hLx : 0 < Lx) (hLy : 0 < Ly)
    (g : Site4D (symL4 Lx Ly Lz T) → CompactSU 2) (U : SU2Config4D (symL4 Lx Ly Lz T)) :
    posPlaqTrace4D (Lz := Lz) (T := T) hLx hLy (su2GaugeActM4D g U) =
      posPlaqTrace4D (Lz := Lz) (T := T) hLx hLy U :=
  plaqTraceObs_gauge_invariant _ _ g U

/-- **Reflection Positivity of the Two-Point Plaquette Correlator** across the reflection plane
for all `β ≥ 0`. -/
theorem posPlaqTrace4D_os_nonneg {β : ℝ} (hβ : 0 ≤ β) (hLx : 0 < Lx) (hLy : 0 < Ly) :
    0 ≤ osExpectSU2_4D β (posPlaqTrace4D (Lz := Lz) (T := T) hLx hLy)
      (posPlaqTrace4D (Lz := Lz) (T := T) hLx hLy) :=
  osBilin4D_self_nonneg hβ (posPlaqTraceObs4D hLx hLy)

/-- Vacuum-subtracted observable `F - ⟨1, F⟩_OS • 1` in `PosTimeObs Lx Ly Lz T`. -/
def osConnectedObs4D (β : ℝ) (F : PosTimeObs Lx Ly Lz T) : PosTimeObs Lx Ly Lz T :=
  F - osBilin4D β 1 F • 1

theorem osBilin4D_connected_eq (β : ℝ) (F : PosTimeObs Lx Ly Lz T) :
    osBilin4D β (osConnectedObs4D β F) (osConnectedObs4D β F) =
      osBilin4D β F F - (osBilin4D β 1 F) ^ 2 := by
  unfold osConnectedObs4D
  rw [osBilin4D_sub_left, osBilin4D_sub_right, osBilin4D_sub_right,
    osBilin4D_smul_left, osBilin4D_smul_right, osBilin4D_smul_right, osBilin4D_smul_left,
    osBilin4D_one_one, osBilin4D_symm β F 1]
  ring

/-- **Connected / Variance Positivity:** `0 ≤ osBilin4D β (F - c • 1) (F - c • 1)` with
`c = osBilin4D β 1 F`. -/
theorem osBilin4D_connected_nonneg {β : ℝ} (hβ : 0 ≤ β) (F : PosTimeObs Lx Ly Lz T) :
    0 ≤ osBilin4D β (osConnectedObs4D β F) (osConnectedObs4D β F) :=
  osBilin4D_self_nonneg hβ (osConnectedObs4D β F)

theorem osExpectSU2_4D_connected_nonneg {β : ℝ} (hβ : 0 ≤ β) (F : PosTimeObs Lx Ly Lz T) :
    0 ≤ osExpectSU2_4D β (F - osExpectSU2_4D β (fun _ => 1) F.val • 1).val
      (F - osExpectSU2_4D β (fun _ => 1) F.val • 1).val :=
  osBilin4D_connected_nonneg hβ F

/-- **Spectral-Positivity Lower Bound on Two-Point Correlators:**
`(osExpectSU2_4D β (fun _ => 1) F.val) ^ 2 ≤ osExpectSU2_4D β F.val F.val`. -/
theorem osExpectSU2_4D_one_sq_le {β : ℝ} (hβ : 0 ≤ β) (F : PosTimeObs Lx Ly Lz T) :
    (osExpectSU2_4D β (fun _ => 1) F.val) ^ 2 ≤ osExpectSU2_4D β F.val F.val := by
  have h := osBilin4D_connected_nonneg hβ F
  rw [osBilin4D_connected_eq] at h
  change 0 ≤ osExpectSU2_4D β F.val F.val - (osExpectSU2_4D β (fun _ => 1) F.val) ^ 2 at h
  linarith

/-- Vacuum-orthogonal excitation state `osEmbed4D β hβ (F - ⟨1, F⟩_OS • 1)` in `OSHilbert4D`. -/
def osConnectedState4D (β : ℝ) (hβ : 0 ≤ β) (F : PosTimeObs Lx Ly Lz T) :
    OSHilbert4D Lx Ly Lz T β hβ :=
  osEmbed4D β hβ (osConnectedObs4D β F)

theorem osConnectedState4D_orth_vacuum {β : ℝ} (hβ : 0 ≤ β) (F : PosTimeObs Lx Ly Lz T) :
    ⟪osVacuum4D β hβ, osConnectedState4D β hβ F⟫_ℝ = 0 := by
  rw [osVacuum4D, osConnectedState4D, osInner_eq_osExpect]
  change osBilin4D β 1 (F - osBilin4D β 1 F • 1) = 0
  rw [osBilin4D_sub_right, osBilin4D_smul_right, osBilin4D_one_one]
  ring

theorem osConnectedState4D_norm_sq {β : ℝ} (hβ : 0 ≤ β) (F : PosTimeObs Lx Ly Lz T) :
    ‖osConnectedState4D β hβ F‖ ^ 2 = osBilin4D β F F - (osBilin4D β 1 F) ^ 2 := by
  rw [osConnectedState4D, osNorm_sq_eq_osExpect]
  exact osBilin4D_connected_eq β F

theorem osEmbed4D_pythagoras {β : ℝ} (hβ : 0 ≤ β) (F : PosTimeObs Lx Ly Lz T) :
    ‖osEmbed4D β hβ F‖ ^ 2 =
      ⟪osVacuum4D β hβ, osEmbed4D β hβ F⟫_ℝ ^ 2 + ‖osConnectedState4D β hβ F‖ ^ 2 := by
  rw [osNorm_sq_eq_osExpect, osVacuum4D, osInner_eq_osExpect, osConnectedState4D_norm_sq]
  change osBilin4D β F F = (osBilin4D β 1 F) ^ 2 + (osBilin4D β F F - (osBilin4D β 1 F) ^ 2)
  ring

theorem posPlaqTrace4D_one_sq_le {β : ℝ} (hβ : 0 ≤ β) (hLx : 0 < Lx) (hLy : 0 < Ly) :
    (osExpectSU2_4D β (fun _ => 1) (posPlaqTrace4D (Lz := Lz) (T := T) hLx hLy)) ^ 2 ≤
      osExpectSU2_4D β (posPlaqTrace4D (Lz := Lz) (T := T) hLx hLy)
        (posPlaqTrace4D (Lz := Lz) (T := T) hLx hLy) :=
  osExpectSU2_4D_one_sq_le hβ (posPlaqTraceObs4D hLx hLy)

/-! ### 5. Master Theorem & Concrete Finite-Volume Sanity Check -/

/-- **Master Theorem: Finite-Volume 4D `SU(2)` Osterwalder–Schrader Hilbert Space Reconstruction.**
Packages completeness, unit-norm vacuum nontriviality, exact inner-product reconstruction,
Cauchy–Schwarz, triangle inequality, null-space radical characterization, spectral-positivity
variance bound, and positive-time spatial plaquette reflection positivity for every finite 4D
lattice with `Lx, Ly ≥ 1` and coupling `β ≥ 0`. -/
theorem lattice_su2_d4_os_hilbert_space_master {β : ℝ} (hβ : 0 ≤ β)
    (hLx : 0 < Lx) (hLy : 0 < Ly) :
    CompleteSpace (OSHilbert4D Lx Ly Lz T β hβ) ∧
    ‖osVacuum4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T) β hβ‖ = 1 ∧
    osVacuum4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T) β hβ ≠ 0 ∧
    (∀ F G : PosTimeObs Lx Ly Lz T,
      ⟪osEmbed4D β hβ F, osEmbed4D β hβ G⟫_ℝ = osExpectSU2_4D β F.val G.val) ∧
    (∀ F G : PosTimeObs Lx Ly Lz T,
      (osBilin4D β F G) ^ 2 ≤ osBilin4D β F F * osBilin4D β G G) ∧
    (∀ F G : PosTimeObs Lx Ly Lz T,
      Real.sqrt (osBilin4D β (F + G) (F + G)) ≤
        Real.sqrt (osBilin4D β F F) + Real.sqrt (osBilin4D β G G)) ∧
    (∀ F : PosTimeObs Lx Ly Lz T,
      F ∈ osNullSpace4D β hβ ↔ ∀ G : PosTimeObs Lx Ly Lz T, osBilin4D β F G = 0) ∧
    (∀ F : PosTimeObs Lx Ly Lz T,
      (osExpectSU2_4D β (fun _ => 1) F.val) ^ 2 ≤ osExpectSU2_4D β F.val F.val) ∧
    0 ≤ osExpectSU2_4D β (posPlaqTrace4D (Lz := Lz) (T := T) hLx hLy)
      (posPlaqTrace4D (Lz := Lz) (T := T) hLx hLy) :=
  ⟨inferInstance, osVacuum4D_norm hβ, osVacuum4D_ne_zero hβ, osInner_eq_osExpect hβ,
   osBilin4D_cauchy_schwarz hβ, osBilin4D_triangle hβ, mem_osNullSpace4D_iff_forall hβ,
   osExpectSU2_4D_one_sq_le hβ, posPlaqTrace4D_os_nonneg hβ hLx hLy⟩

/-- Concrete finite-volume sanity check at `Lx = Ly = Lz = 1, T = 0, β = 1`. -/
example :
    let hβ : (0 : ℝ) ≤ 1 := by norm_num
    let h1 : 0 < (1 : ℕ) := Nat.zero_lt_one
    CompleteSpace (OSHilbert4D 1 1 1 0 1 hβ) ∧
    ‖osVacuum4D (Lx := 1) (Ly := 1) (Lz := 1) (T := 0) 1 hβ‖ = 1 ∧
    osVacuum4D (Lx := 1) (Ly := 1) (Lz := 1) (T := 0) 1 hβ ≠ 0 ∧
    (osExpectSU2_4D (Lx := 1) (Ly := 1) (Lz := 1) (T := 0) 1 (fun _ => 1)
      (posPlaqTrace4D (Lx := 1) (Ly := 1) (Lz := 1) (T := 0) h1 h1)) ^ 2 ≤
      osExpectSU2_4D (Lx := 1) (Ly := 1) (Lz := 1) (T := 0) 1
        (posPlaqTrace4D (Lx := 1) (Ly := 1) (Lz := 1) (T := 0) h1 h1)
        (posPlaqTrace4D (Lx := 1) (Ly := 1) (Lz := 1) (T := 0) h1 h1) := by
  intro hβ h1
  exact ⟨inferInstance, osVacuum4D_norm hβ, osVacuum4D_ne_zero hβ,
    posPlaqTrace4D_one_sq_le hβ h1 h1⟩

end OSHilbert4D
end
end EverythingIsALie.LatticeGauge.SU2D4
