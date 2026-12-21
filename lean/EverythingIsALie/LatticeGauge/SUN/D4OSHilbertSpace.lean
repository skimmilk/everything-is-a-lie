/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.SUN.D4ReflectionPositivity
import EverythingIsALie.LatticeGauge.AbelianAndCluster.MathlibOSInnerProduct
import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# Finite-Volume All-Rank 4D `SU(N)` Lattice Osterwalder–Schrader Hilbert Space Reconstruction

Constructs the finite-volume Osterwalder–Schrader (OS) Hilbert space and correlation inequalities
for 4D `SU(N)` Wilson lattice gauge theory for **every `CompactSU N`** (`N : ℕ`, in particular
`N ≥ 2` and `SU(3)` QCD), directly from `suN_4d_os_reflection_positivity` and the Mathlib-native
`OSPreHilbert` / `UniformSpace.Completion` pipeline:

1. **Positive-Time Continuous Observables (`PosTimeObsSUN`):** Real subalgebra of continuous
   observables `SUNConfig4D N (symL4 Lx Ly Lz T) → ℝ` depending only on positive-time links
   `isPosLink4D` (`t ≥ T + 1`), proved equivalent to `SupportedInPosHalfSUN4D` and containing `1`
   as well as every positive-time spatial or temporal plaquette trace `plaqTraceObsSUN`.
2. **Positive-Semidefinite OS Bilinear Form (`osBilinSUN4D`):** Bilinearity, symmetry, positivity
   for every `N : ℕ` and `β ≥ 0`, vacuum normalization `osBilinSUN4D N β 1 1 = 1`, Cauchy–Schwarz,
   and triangle inequalities.
3. **OS Pre-Hilbert & Complete Hilbert Space (`OSPreHilbertSUN4D`, `OSHilbertSUN4D`):** Quotient
   by the null space `osNullSpaceSUN4D N β hβ` (characterized both as
   `{F | osBilinSUN4D N β F F = 0}` and as the radical `{F | ∀ G, osBilinSUN4D N β F G = 0}`),
   native Mathlib `InnerProductSpace ℝ` and `CompleteSpace` completion, linear embedding
   `osEmbedSUN4D`, and unit vacuum `osVacuumSUN4D`.
4. **Positive-Time Plaquette Correlator, Variance Positivity & `SU(3)` QCD Check:**
   Gauge-invariant spatial plaquette observable `posPlaqTraceSUN4D` at `t = T + 1`, reflection
   positivity of its two-point correlator, orthogonal vacuum decomposition, spectral-positivity
   lower bound `(osExpectSUN_4D N β (fun _ => 1) F.val) ^ 2 ≤ osExpectSUN_4D N β F.val F.val`,
   master theorem `lattice_suN_d4_os_hilbert_space_master`, and explicit `SU(3)` QCD
   specialization `lattice_su3_d4_os_hilbert_space_sanity`.

**Scope boundary:** Strictly finite-volume 4D lattice OS reconstruction on `symL4 Lx Ly Lz T`.
The 4D thermodynamic limit, continuum limit `β → ∞`, infinite-volume OS reconstruction, and
4D Yang–Mills mass gap remain open.
-/

namespace EverythingIsALie.LatticeGauge.SUND4
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open EverythingIsALie.LatticeGauge EverythingIsALie.LatticeGauge.SU2D4 EverythingIsALie.Lie MeasureTheory
open scoped BigOperators Real InnerProductSpace

noncomputable section

section OSHilbertSUN4D

variable {N Lx Ly Lz T : ℕ}

/-! ### 1. Positive-Time Continuous Observable Subalgebra `PosTimeObsSUN` -/

private lemma isCrossLink4D_not_isPosLink4D_suN {e : SU2Link4D (symL4 Lx Ly Lz T)}
    (hc : isCrossLink4D e) : ¬ isPosLink4D e := by rcases hc with ⟨_, ht⟩; omega

/-- Every 4D `SU(N)` configuration is reconstructed from its crossing, positive-time, and
reflected negative-time restrictions via `mergeConfigSUN4D`. -/
theorem mergeConfigSUN4D_reconstruct (U : SUNConfig4D N (symL4 Lx Ly Lz T)) :
    mergeConfigSUN4D (fun e => U e.1) (fun e => U e.1) (fun e => reflectConfigSUN4D U e.1) = U := by
  funext e
  unfold mergeConfigSUN4D
  by_cases hc : isCrossLink4D e
  · rw [dif_pos hc]
  · rw [dif_neg hc]
    by_cases hp : isPosLink4D e
    · rw [dif_pos hp]
    · rw [dif_neg hp]
      exact congrFun (reflectConfigSUN4D_invol U) e

/-- Equivalence between `SupportedInPosHalfSUN4D` and depending solely on `isPosLink4D` links. -/
theorem supportedInPosHalfSUN4D_iff_posLink_eq (F : SUNConfig4D N (symL4 Lx Ly Lz T) → ℝ) :
    SupportedInPosHalfSUN4D F ↔
      ∀ U V : SUNConfig4D N (symL4 Lx Ly Lz T), (∀ e, isPosLink4D e → U e = V e) → F U = F V := by
  constructor
  · intro hF U V hUV
    have hP : (fun e : PosLink4D Lx Ly Lz T => U e.1) = (fun e : PosLink4D Lx Ly Lz T => V e.1) :=
      funext fun e => hUV e.1 e.2
    rw [← mergeConfigSUN4D_reconstruct U, ← mergeConfigSUN4D_reconstruct V, hP]
    exact hF _ _ _ _ _
  · intro hF uC₁ uC₂ uP uM₁ uM₂
    apply hF
    intro e hp
    unfold mergeConfigSUN4D
    rw [dif_neg (fun hc => isCrossLink4D_not_isPosLink4D_suN hc hp), dif_pos hp,
      dif_neg (fun hc => isCrossLink4D_not_isPosLink4D_suN hc hp), dif_pos hp]

/-- Real subalgebra of continuous 4D `SU(N)` observables supported strictly on positive-time links
`t ≥ T + 1`. -/
def posTimeObsSubalgebraSUN (N Lx Ly Lz T : ℕ) :
    Subalgebra ℝ (SUNConfig4D N (symL4 Lx Ly Lz T) → ℝ) where
  carrier := {F | Continuous F ∧
    ∀ U V : SUNConfig4D N (symL4 Lx Ly Lz T), (∀ e, isPosLink4D e → U e = V e) → F U = F V}
  mul_mem' := fun ⟨hcF, hsF⟩ ⟨hcG, hsG⟩ =>
    ⟨hcF.mul hcG, fun U V hUV => by simp [Pi.mul_apply, hsF U V hUV, hsG U V hUV]⟩
  one_mem' := ⟨continuous_const, fun _ _ _ => rfl⟩
  add_mem' := fun ⟨hcF, hsF⟩ ⟨hcG, hsG⟩ =>
    ⟨hcF.add hcG, fun U V hUV => by simp [Pi.add_apply, hsF U V hUV, hsG U V hUV]⟩
  zero_mem' := ⟨continuous_const, fun _ _ _ => rfl⟩
  algebraMap_mem' := fun c => ⟨continuous_const, fun _ _ _ => rfl⟩

/-- The real vector space (and algebra) of continuous positive-time `SU(N)` observables on
`symL4 Lx Ly Lz T`. -/
abbrev PosTimeObsSUN (N Lx Ly Lz T : ℕ) : Type := posTimeObsSubalgebraSUN N Lx Ly Lz T

namespace PosTimeObsSUN

theorem continuous (F : PosTimeObsSUN N Lx Ly Lz T) : Continuous F.val := F.property.1

theorem supported_pos (F : PosTimeObsSUN N Lx Ly Lz T) :
    ∀ U V : SUNConfig4D N (symL4 Lx Ly Lz T),
      (∀ e, isPosLink4D e → U e = V e) → F.val U = F.val V :=
  F.property.2

theorem supportedInPosHalfSUN4D (F : PosTimeObsSUN N Lx Ly Lz T) :
    SupportedInPosHalfSUN4D F.val :=
  (supportedInPosHalfSUN4D_iff_posLink_eq F.val).mpr F.supported_pos

@[simp]
theorem val_one : ((1 : PosTimeObsSUN N Lx Ly Lz T).val) = fun _ => (1 : ℝ) := rfl

end PosTimeObsSUN

/-- Any `SU(N)` plaquette with base time `t ≥ T + 1` depends solely on positive-time links. -/
theorem plaqSUN_4D_eq_of_posLink_eq {U V : SUNConfig4D N (symL4 Lx Ly Lz T)}
    (hUV : ∀ e, isPosLink4D e → U e = V e) {p : Plaq4D (symL4 Lx Ly Lz T)} (hp : isPosPlaq4D p) :
    plaqSUN_4D U p = plaqSUN_4D V p := by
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
  dsimp only [plaqSUN_4D]
  rw [hUV _ ht, hUV _ hp2, hUV _ hp3, hUV _ ht]

/-- Every positive-time spatial or temporal `SU(N)` plaquette trace (`t ≥ T + 1`) belongs to
`PosTimeObsSUN N Lx Ly Lz T`. -/
def plaqTraceObsSUN (N : ℕ) (p : Plaq4D (symL4 Lx Ly Lz T)) (hp : isPosPlaq4D p) :
    PosTimeObsSUN N Lx Ly Lz T :=
  ⟨fun U => suNReTr N (plaqSUN_4D U p),
   (suNReTr_continuous N).comp (plaqSUN_4D_continuous p),
   fun _ _ hUV => congrArg (suNReTr N) (plaqSUN_4D_eq_of_posLink_eq hUV hp)⟩

theorem plaqTraceObsSUN_gauge_invariant (N : ℕ) (p : Plaq4D (symL4 Lx Ly Lz T))
    (hp : isPosPlaq4D p) (g : Site4D (symL4 Lx Ly Lz T) → CompactSU N)
    (U : SUNConfig4D N (symL4 Lx Ly Lz T)) :
    (plaqTraceObsSUN N p hp).val (suNGaugeAct4D g U) = (plaqTraceObsSUN N p hp).val U := by
  simp only [plaqTraceObsSUN, plaqSUN_4D_gauge_covariant, suNReTr_conj]

/-! ### 2. Positive-Semidefinite OS Bilinear Form & Cauchy–Schwarz -/

/-- The 4D `SU(N)` Osterwalder–Schrader bilinear pairing on `PosTimeObsSUN N Lx Ly Lz T`. -/
def osBilinSUN4D (N : ℕ) (β : ℝ) (F G : PosTimeObsSUN N Lx Ly Lz T) : ℝ :=
  osExpectSUN_4D N β F.val G.val

private lemma osIntegrandSUN_continuous (N : ℕ) (β : ℝ) (F G : PosTimeObsSUN N Lx Ly Lz T) :
    Continuous (fun U : SUNConfig4D N (symL4 Lx Ly Lz T) =>
      wilsonBoltzmannSUN_4D N β U * F.val (reflectConfigSUN4D U) * G.val U) :=
  ((wilsonBoltzmannSUN_4D_continuous N β).mul
    (F.continuous.comp reflectConfigSUN4D_continuous)).mul G.continuous

theorem osBilinSUN4D_add_left (N : ℕ) (β : ℝ) (F G H : PosTimeObsSUN N Lx Ly Lz T) :
    osBilinSUN4D N β (F + G) H = osBilinSUN4D N β F H + osBilinSUN4D N β G H := by
  unfold osBilinSUN4D osExpectSUN_4D
  rw [← add_div, ← integral_add
    (integrable_of_continuous_compact (osIntegrandSUN_continuous N β F H))
    (integrable_of_continuous_compact (osIntegrandSUN_continuous N β G H))]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  change wilsonBoltzmannSUN_4D N β U *
      (F.val (reflectConfigSUN4D U) + G.val (reflectConfigSUN4D U)) * H.val U = _
  ring

theorem osBilinSUN4D_smul_left (N : ℕ) (β : ℝ) (c : ℝ) (F G : PosTimeObsSUN N Lx Ly Lz T) :
    osBilinSUN4D N β (c • F) G = c * osBilinSUN4D N β F G := by
  unfold osBilinSUN4D osExpectSUN_4D
  rw [← mul_div_assoc, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  change wilsonBoltzmannSUN_4D N β U * (c * F.val (reflectConfigSUN4D U)) * G.val U = _
  ring

theorem osBilinSUN4D_symm (N : ℕ) (β : ℝ) (F G : PosTimeObsSUN N Lx Ly Lz T) :
    osBilinSUN4D N β F G = osBilinSUN4D N β G F :=
  osExpectSUN_4D_symm N β F.continuous G.continuous

theorem osBilinSUN4D_add_right (N : ℕ) (β : ℝ) (F G H : PosTimeObsSUN N Lx Ly Lz T) :
    osBilinSUN4D N β F (G + H) = osBilinSUN4D N β F G + osBilinSUN4D N β F H := by
  rw [osBilinSUN4D_symm, osBilinSUN4D_add_left, osBilinSUN4D_symm, osBilinSUN4D_symm N β H F]

theorem osBilinSUN4D_smul_right (N : ℕ) (β : ℝ) (c : ℝ) (F G : PosTimeObsSUN N Lx Ly Lz T) :
    osBilinSUN4D N β F (c • G) = c * osBilinSUN4D N β F G := by
  rw [osBilinSUN4D_symm, osBilinSUN4D_smul_left, osBilinSUN4D_symm]

theorem osBilinSUN4D_sub_left (N : ℕ) (β : ℝ) (F G H : PosTimeObsSUN N Lx Ly Lz T) :
    osBilinSUN4D N β (F - G) H = osBilinSUN4D N β F H - osBilinSUN4D N β G H := by
  rw [sub_eq_add_neg, osBilinSUN4D_add_left, show -G = (-1 : ℝ) • G by simp,
    osBilinSUN4D_smul_left]
  ring

theorem osBilinSUN4D_sub_right (N : ℕ) (β : ℝ) (F G H : PosTimeObsSUN N Lx Ly Lz T) :
    osBilinSUN4D N β F (G - H) = osBilinSUN4D N β F G - osBilinSUN4D N β F H := by
  rw [osBilinSUN4D_symm, osBilinSUN4D_sub_left, osBilinSUN4D_symm, osBilinSUN4D_symm N β H F]

/-- Positive semidefiniteness of `osBilinSUN4D` for every `N : ℕ` and `β ≥ 0`, directly from
`suN_4d_os_reflection_positivity`. -/
theorem osBilinSUN4D_self_nonneg (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (F : PosTimeObsSUN N Lx Ly Lz T) :
    0 ≤ osBilinSUN4D N β F F :=
  suN_4d_os_reflection_positivity N hβ F.continuous F.supportedInPosHalfSUN4D

/-- Vacuum normalization `osBilinSUN4D N β 1 1 = 1`. -/
theorem osBilinSUN4D_one_one (N : ℕ) (β : ℝ) :
    osBilinSUN4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T) N β 1 1 = 1 :=
  osExpectSUN_4D_const_one N β

/-- Packaging `osBilinSUN4D` as an `OSBilinearForm (PosTimeObsSUN N Lx Ly Lz T)` for Mathlib OS
reconstruction. -/
def osBilinFormSUN4D (N : ℕ) (β : ℝ) (hβ : 0 ≤ β) :
    OSBilinearForm (PosTimeObsSUN N Lx Ly Lz T) where
  toFun := osBilinSUN4D N β
  add_left := osBilinSUN4D_add_left N β
  smul_left := osBilinSUN4D_smul_left N β
  symm := osBilinSUN4D_symm N β
  pos_semidef := osBilinSUN4D_self_nonneg N hβ

/-- Associated Mathlib `LinearMap.BilinForm ℝ (PosTimeObsSUN N Lx Ly Lz T)`. -/
abbrev osMathlibBilinSUN4D (N : ℕ) (β : ℝ) (hβ : 0 ≤ β) :
    LinearMap.BilinForm ℝ (PosTimeObsSUN N Lx Ly Lz T) :=
  (osBilinFormSUN4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T) N β hβ).toMathlibBilinForm

/-- **Exact All-`N` OS Cauchy–Schwarz Inequality:**
`(osBilinSUN4D N β F G)^2 ≤ osBilinSUN4D N β F F * osBilinSUN4D N β G G` for every `N : ℕ`
and `β ≥ 0`. -/
theorem osBilinSUN4D_cauchy_schwarz (N : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (F G : PosTimeObsSUN N Lx Ly Lz T) :
    (osBilinSUN4D N β F G) ^ 2 ≤ osBilinSUN4D N β F F * osBilinSUN4D N β G G :=
  bilinForm_cauchy_schwarz (osMathlibBilinSUN4D N β hβ)
    (osBilinFormSUN4D N β hβ).toMathlibBilinForm_isSymm
    (osBilinFormSUN4D N β hβ).toMathlibBilinForm_pos F G

/-- Magnitude form of all-`N` OS Cauchy–Schwarz:
`|osBilinSUN4D N β F G| ≤ √(osBilinSUN4D N β F F) * √(osBilinSUN4D N β G G)`. -/
theorem osBilinSUN4D_abs_le (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (F G : PosTimeObsSUN N Lx Ly Lz T) :
    |osBilinSUN4D N β F G| ≤
      Real.sqrt (osBilinSUN4D N β F F) * Real.sqrt (osBilinSUN4D N β G G) := by
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (osBilinSUN4D_self_nonneg N hβ F)]
  exact Real.sqrt_le_sqrt (osBilinSUN4D_cauchy_schwarz N hβ F G)

/-! ### 3. Finite-Volume All-`N` 4D `SU(N)` OS Pre-Hilbert & Complete Hilbert Space -/

/-- The OS null subspace `{F : PosTimeObsSUN N Lx Ly Lz T | osBilinSUN4D N β F F = 0}` as a
Mathlib `Submodule ℝ (PosTimeObsSUN N Lx Ly Lz T)`. -/
def osNullSpaceSUN4D (N : ℕ) (β : ℝ) (hβ : 0 ≤ β) :
    Submodule ℝ (PosTimeObsSUN N Lx Ly Lz T) :=
  osBilinNull (osMathlibBilinSUN4D N β hβ)
    (osBilinFormSUN4D N β hβ).toMathlibBilinForm_isSymm
    (osBilinFormSUN4D N β hβ).toMathlibBilinForm_pos

@[simp]
theorem mem_osNullSpaceSUN4D_iff (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (F : PosTimeObsSUN N Lx Ly Lz T) :
    F ∈ osNullSpaceSUN4D N β hβ ↔ osBilinSUN4D N β F F = 0 := Iff.rfl

/-- Radical characterization: `F ∈ osNullSpaceSUN4D N β hβ ↔ ∀ G, osBilinSUN4D N β F G = 0`. -/
theorem mem_osNullSpaceSUN4D_iff_forall (N : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (F : PosTimeObsSUN N Lx Ly Lz T) :
    F ∈ osNullSpaceSUN4D N β hβ ↔ ∀ G : PosTimeObsSUN N Lx Ly Lz T, osBilinSUN4D N β F G = 0 :=
  mem_osBilinNull_iff_forall (osMathlibBilinSUN4D N β hβ)
    (osBilinFormSUN4D N β hβ).toMathlibBilinForm_isSymm
    (osBilinFormSUN4D N β hβ).toMathlibBilinForm_pos F

theorem osNullSpaceSUN4D_eq_ker (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    osNullSpaceSUN4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T) N β hβ =
      LinearMap.ker (osMathlibBilinSUN4D N β hβ) :=
  osBilinNull_eq_ker (osMathlibBilinSUN4D N β hβ)
    (osBilinFormSUN4D N β hβ).toMathlibBilinForm_isSymm
    (osBilinFormSUN4D N β hβ).toMathlibBilinForm_pos

/-- The OS pre-Hilbert quotient `PosTimeObsSUN N Lx Ly Lz T ⧸ osNullSpaceSUN4D N β hβ`, inheriting
native Mathlib `NormedAddCommGroup` and `InnerProductSpace ℝ` instances from `OSPreHilbert`. -/
abbrev OSPreHilbertSUN4D (N Lx Ly Lz T : ℕ) (β : ℝ) (hβ : 0 ≤ β) : Type :=
  OSPreHilbert (osMathlibBilinSUN4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T) N β hβ)
    (osBilinFormSUN4D N β hβ).toMathlibBilinForm_isSymm
    (osBilinFormSUN4D N β hβ).toMathlibBilinForm_pos

/-- Canonical quotient map `PosTimeObsSUN N Lx Ly Lz T →ₗ[ℝ] OSPreHilbertSUN4D N Lx Ly Lz T β hβ`. -/
def osPreEmbedSUN4D (N : ℕ) (β : ℝ) (hβ : 0 ≤ β) :
    PosTimeObsSUN N Lx Ly Lz T →ₗ[ℝ] OSPreHilbertSUN4D N Lx Ly Lz T β hβ :=
  osPreHilbertMk (osMathlibBilinSUN4D N β hβ)
    (osBilinFormSUN4D N β hβ).toMathlibBilinForm_isSymm
    (osBilinFormSUN4D N β hβ).toMathlibBilinForm_pos

/-- **Exact All-`N` OS Triangle Inequality:**
`√(osBilinSUN4D N β (F + G) (F + G)) ≤ √(osBilinSUN4D N β F F) + √(osBilinSUN4D N β G G)`. -/
theorem osBilinSUN4D_triangle (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (F G : PosTimeObsSUN N Lx Ly Lz T) :
    Real.sqrt (osBilinSUN4D N β (F + G) (F + G)) ≤
      Real.sqrt (osBilinSUN4D N β F F) + Real.sqrt (osBilinSUN4D N β G G) := by
  have h := norm_add_le (osPreEmbedSUN4D N β hβ F) (osPreEmbedSUN4D N β hβ G)
  rw [← map_add] at h
  dsimp only [osPreEmbedSUN4D] at h
  rw [osPreHilbert_norm_mk, osPreHilbert_norm_mk, osPreHilbert_norm_mk] at h
  exact h

/-- **Complete Finite-Volume All-`N` 4D `SU(N)` OS Hilbert Space (`OSHilbertSUN4D`):**
Metric completion of `OSPreHilbertSUN4D`, carrying native Mathlib `InnerProductSpace ℝ` and
`CompleteSpace` instances. -/
abbrev OSHilbertSUN4D (N Lx Ly Lz T : ℕ) (β : ℝ) (hβ : 0 ≤ β) : Type :=
  UniformSpace.Completion (OSPreHilbertSUN4D N Lx Ly Lz T β hβ)

/-- Canonical linear embedding
`PosTimeObsSUN N Lx Ly Lz T →ₗ[ℝ] OSHilbertSUN4D N Lx Ly Lz T β hβ`. -/
def osEmbedSUN4D (N : ℕ) (β : ℝ) (hβ : 0 ≤ β) :
    PosTimeObsSUN N Lx Ly Lz T →ₗ[ℝ] OSHilbertSUN4D N Lx Ly Lz T β hβ :=
  (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ)
    (E := OSPreHilbertSUN4D N Lx Ly Lz T β hβ)).toLinearMap.comp (osPreEmbedSUN4D N β hβ)

/-- **OS Reconstruction Inner-Product Identity:**
`⟪osEmbedSUN4D N β hβ F, osEmbedSUN4D N β hβ G⟫_ℝ = osBilinSUN4D N β F G`. -/
@[simp]
theorem osEmbedSUN4D_inner (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (F G : PosTimeObsSUN N Lx Ly Lz T) :
    ⟪osEmbedSUN4D N β hβ F, osEmbedSUN4D N β hβ G⟫_ℝ = osBilinSUN4D N β F G := by
  change ⟪UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (osPreEmbedSUN4D N β hβ F),
    UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (osPreEmbedSUN4D N β hβ G)⟫_ℝ = osBilinSUN4D N β F G
  rw [LinearIsometry.inner_map_map]
  rfl

theorem osEmbedSUN4D_norm_sq (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (F : PosTimeObsSUN N Lx Ly Lz T) :
    ‖osEmbedSUN4D N β hβ F‖ ^ 2 = osBilinSUN4D N β F F := by
  rw [← real_inner_self_eq_norm_sq, osEmbedSUN4D_inner]

theorem osEmbedSUN4D_eq_zero_iff (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (F : PosTimeObsSUN N Lx Ly Lz T) :
    osEmbedSUN4D N β hβ F = 0 ↔ F ∈ osNullSpaceSUN4D N β hβ := by
  constructor
  · intro h0
    rw [mem_osNullSpaceSUN4D_iff]
    have h := osEmbedSUN4D_norm_sq N hβ F
    rw [h0, norm_zero, zero_pow two_ne_zero] at h
    exact h.symm
  · intro hnull
    have h0 : ‖osEmbedSUN4D N β hβ F‖ ^ 2 = 0 := by
      rw [osEmbedSUN4D_norm_sq]; exact hnull
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0)

/-- The reconstructed finite-volume OS vacuum vector `[1] ∈ OSHilbertSUN4D N Lx Ly Lz T β hβ`. -/
def osVacuumSUN4D (N : ℕ) (β : ℝ) (hβ : 0 ≤ β) : OSHilbertSUN4D N Lx Ly Lz T β hβ :=
  osEmbedSUN4D N β hβ 1

/-- The OS vacuum vector has unit norm `‖osVacuumSUN4D‖ = 1`. -/
theorem osVacuumSUN4D_norm (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    ‖osVacuumSUN4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T) N β hβ‖ = 1 := by
  have hsq : ‖osVacuumSUN4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T) N β hβ‖ ^ 2 = 1 := by
    rw [osVacuumSUN4D, osEmbedSUN4D_norm_sq, osBilinSUN4D_one_one]
  nlinarith [norm_nonneg (osVacuumSUN4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T) N β hβ)]

/-- The OS vacuum vector is nonzero, proving `OSHilbertSUN4D` is genuinely nontrivial. -/
theorem osVacuumSUN4D_ne_zero (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    osVacuumSUN4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T) N β hβ ≠ 0 := by
  intro h0
  have hn := osVacuumSUN4D_norm (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T) N hβ
  rw [h0, norm_zero] at hn
  norm_num at hn

instance instNontrivial_OSHilbertSUN4D (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    Nontrivial (OSHilbertSUN4D N Lx Ly Lz T β hβ) :=
  ⟨⟨osVacuumSUN4D N β hβ, 0, osVacuumSUN4D_ne_zero N hβ⟩⟩

/-! ### 4. Positive-Time Plaquette Correlator & Variance Positivity -/

/-- Concrete spatial `(0, 1)`-plaquette located strictly in the positive-time half-lattice at
`t = T + 1` (requiring `0 < Lx` and `0 < Ly`). -/
def posSpatialPlaqSUN4D (hLx : 0 < Lx) (hLy : 0 < Ly) : Plaq4D (symL4 Lx Ly Lz T) :=
  let v : Site4D (symL4 Lx Ly Lz T) := fun μ =>
    match μ with
    | 0 => ⟨0, Nat.zero_lt_succ _⟩
    | 1 => ⟨0, Nat.zero_lt_succ _⟩
    | 2 => ⟨0, Nat.zero_lt_succ _⟩
    | 3 => ⟨T + 1, by show T + 1 < 2 * T + 2; omega⟩
  ⟨⟨(0, 1), by decide⟩, ⟨v, hLx, hLy⟩⟩

theorem isPosPlaq4D_posSpatialPlaqSUN4D (hLx : 0 < Lx) (hLy : 0 < Ly) :
    isPosPlaq4D (posSpatialPlaqSUN4D (Lz := Lz) (T := T) hLx hLy) := le_rfl

/-- Positive-time spatial `SU(N)` plaquette trace observable as an element of
`PosTimeObsSUN N Lx Ly Lz T`. -/
def posPlaqTraceObsSUN4D (N : ℕ) (hLx : 0 < Lx) (hLy : 0 < Ly) : PosTimeObsSUN N Lx Ly Lz T :=
  plaqTraceObsSUN N (posSpatialPlaqSUN4D hLx hLy) (isPosPlaq4D_posSpatialPlaqSUN4D hLx hLy)

/-- Underlying gauge-invariant function `posPlaqTraceSUN4D` for the spatial `SU(N)` plaquette at
`t = T + 1`. -/
def posPlaqTraceSUN4D (N : ℕ) (hLx : 0 < Lx) (hLy : 0 < Ly) :
    SUNConfig4D N (symL4 Lx Ly Lz T) → ℝ :=
  (posPlaqTraceObsSUN4D (Lz := Lz) (T := T) N hLx hLy).val

theorem posPlaqTraceSUN4D_gauge_invariant (N : ℕ) (hLx : 0 < Lx) (hLy : 0 < Ly)
    (g : Site4D (symL4 Lx Ly Lz T) → CompactSU N) (U : SUNConfig4D N (symL4 Lx Ly Lz T)) :
    posPlaqTraceSUN4D (Lz := Lz) (T := T) N hLx hLy (suNGaugeAct4D g U) =
      posPlaqTraceSUN4D (Lz := Lz) (T := T) N hLx hLy U :=
  plaqTraceObsSUN_gauge_invariant N _ _ g U

/-- **Reflection Positivity of the Two-Point `SU(N)` Plaquette Correlator** across the reflection
plane for every `N : ℕ` and `β ≥ 0`. -/
theorem posPlaqTraceSUN4D_os_nonneg (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (hLx : 0 < Lx) (hLy : 0 < Ly) :
    0 ≤ osExpectSUN_4D N β (posPlaqTraceSUN4D (Lz := Lz) (T := T) N hLx hLy)
      (posPlaqTraceSUN4D (Lz := Lz) (T := T) N hLx hLy) :=
  osBilinSUN4D_self_nonneg N hβ (posPlaqTraceObsSUN4D N hLx hLy)

/-- Vacuum-subtracted observable `F - ⟨1, F⟩_OS • 1` in `PosTimeObsSUN N Lx Ly Lz T`. -/
def osConnectedObsSUN4D (N : ℕ) (β : ℝ) (F : PosTimeObsSUN N Lx Ly Lz T) :
    PosTimeObsSUN N Lx Ly Lz T :=
  F - osBilinSUN4D N β 1 F • 1

theorem osBilinSUN4D_connected_eq (N : ℕ) (β : ℝ) (F : PosTimeObsSUN N Lx Ly Lz T) :
    osBilinSUN4D N β (osConnectedObsSUN4D N β F) (osConnectedObsSUN4D N β F) =
      osBilinSUN4D N β F F - (osBilinSUN4D N β 1 F) ^ 2 := by
  unfold osConnectedObsSUN4D
  rw [osBilinSUN4D_sub_left, osBilinSUN4D_sub_right, osBilinSUN4D_sub_right,
    osBilinSUN4D_smul_left, osBilinSUN4D_smul_right, osBilinSUN4D_smul_right,
    osBilinSUN4D_smul_left, osBilinSUN4D_one_one, osBilinSUN4D_symm N β F 1]
  ring

/-- **Connected / Variance Positivity:** `0 ≤ osBilinSUN4D N β (F - c • 1) (F - c • 1)` with
`c = osBilinSUN4D N β 1 F`. -/
theorem osBilinSUN4D_connected_nonneg (N : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (F : PosTimeObsSUN N Lx Ly Lz T) :
    0 ≤ osBilinSUN4D N β (osConnectedObsSUN4D N β F) (osConnectedObsSUN4D N β F) :=
  osBilinSUN4D_self_nonneg N hβ (osConnectedObsSUN4D N β F)

theorem osExpectSUN_4D_connected_nonneg (N : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (F : PosTimeObsSUN N Lx Ly Lz T) :
    0 ≤ osExpectSUN_4D N β (F - osExpectSUN_4D N β (fun _ => 1) F.val • 1).val
      (F - osExpectSUN_4D N β (fun _ => 1) F.val • 1).val :=
  osBilinSUN4D_connected_nonneg N hβ F

/-- **Spectral-Positivity Lower Bound on Two-Point Correlators:**
`(osExpectSUN_4D N β (fun _ => 1) F.val) ^ 2 ≤ osExpectSUN_4D N β F.val F.val`. -/
theorem osExpectSUN_4D_one_sq_le (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (F : PosTimeObsSUN N Lx Ly Lz T) :
    (osExpectSUN_4D N β (fun _ => 1) F.val) ^ 2 ≤ osExpectSUN_4D N β F.val F.val := by
  have h := osBilinSUN4D_connected_nonneg N hβ F
  rw [osBilinSUN4D_connected_eq] at h
  change 0 ≤ osExpectSUN_4D N β F.val F.val - (osExpectSUN_4D N β (fun _ => 1) F.val) ^ 2 at h
  linarith

/-- Vacuum-orthogonal excitation state `osEmbedSUN4D N β hβ (F - ⟨1, F⟩_OS • 1)` in
`OSHilbertSUN4D`. -/
def osConnectedStateSUN4D (N : ℕ) (β : ℝ) (hβ : 0 ≤ β) (F : PosTimeObsSUN N Lx Ly Lz T) :
    OSHilbertSUN4D N Lx Ly Lz T β hβ :=
  osEmbedSUN4D N β hβ (osConnectedObsSUN4D N β F)

theorem osConnectedStateSUN4D_orth_vacuum (N : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (F : PosTimeObsSUN N Lx Ly Lz T) :
    ⟪osVacuumSUN4D N β hβ, osConnectedStateSUN4D N β hβ F⟫_ℝ = 0 := by
  rw [osVacuumSUN4D, osConnectedStateSUN4D, osEmbedSUN4D_inner]
  change osBilinSUN4D N β 1 (F - osBilinSUN4D N β 1 F • 1) = 0
  rw [osBilinSUN4D_sub_right, osBilinSUN4D_smul_right, osBilinSUN4D_one_one]
  ring

theorem osConnectedStateSUN4D_norm_sq (N : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (F : PosTimeObsSUN N Lx Ly Lz T) :
    ‖osConnectedStateSUN4D N β hβ F‖ ^ 2 = osBilinSUN4D N β F F - (osBilinSUN4D N β 1 F) ^ 2 := by
  rw [osConnectedStateSUN4D, osEmbedSUN4D_norm_sq]
  exact osBilinSUN4D_connected_eq N β F

/-- Orthogonal vacuum decomposition (Pythagorean identity) in `OSHilbertSUN4D`. -/
theorem osEmbedSUN4D_pythagoras (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (F : PosTimeObsSUN N Lx Ly Lz T) :
    ‖osEmbedSUN4D N β hβ F‖ ^ 2 =
      ⟪osVacuumSUN4D N β hβ, osEmbedSUN4D N β hβ F⟫_ℝ ^ 2 + ‖osConnectedStateSUN4D N β hβ F‖ ^ 2 := by
  rw [osEmbedSUN4D_norm_sq, osVacuumSUN4D, osEmbedSUN4D_inner, osConnectedStateSUN4D_norm_sq]
  ring

theorem posPlaqTraceSUN4D_one_sq_le (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) (hLx : 0 < Lx) (hLy : 0 < Ly) :
    (osExpectSUN_4D N β (fun _ => 1) (posPlaqTraceSUN4D (Lz := Lz) (T := T) N hLx hLy)) ^ 2 ≤
      osExpectSUN_4D N β (posPlaqTraceSUN4D (Lz := Lz) (T := T) N hLx hLy)
        (posPlaqTraceSUN4D (Lz := Lz) (T := T) N hLx hLy) :=
  osExpectSUN_4D_one_sq_le N hβ (posPlaqTraceObsSUN4D N hLx hLy)

/-! ### 5. All-`N` Master Theorem & `SU(3)` QCD Sanity Check -/

/-- **Master Theorem: Finite-Volume All-Rank 4D `SU(N)` Osterwalder–Schrader Hilbert Space
Reconstruction.** Packages completeness, unit-norm vacuum nontriviality, exact inner-product
reconstruction, Cauchy–Schwarz, triangle inequality, null-space radical characterization,
spectral-positivity variance bound, orthogonal vacuum decomposition, and positive-time spatial
plaquette reflection positivity for every `N : ℕ`, finite 4D lattice with `Lx, Ly ≥ 1`, and
coupling `β ≥ 0`. -/
theorem lattice_suN_d4_os_hilbert_space_master (N : ℕ) {β : ℝ} (hβ : 0 ≤ β)
    (hLx : 0 < Lx) (hLy : 0 < Ly) :
    CompleteSpace (OSHilbertSUN4D N Lx Ly Lz T β hβ) ∧
    ‖osVacuumSUN4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T) N β hβ‖ = 1 ∧
    osVacuumSUN4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T) N β hβ ≠ 0 ∧
    (∀ F G : PosTimeObsSUN N Lx Ly Lz T,
      ⟪osEmbedSUN4D N β hβ F, osEmbedSUN4D N β hβ G⟫_ℝ = osExpectSUN_4D N β F.val G.val) ∧
    (∀ F G : PosTimeObsSUN N Lx Ly Lz T,
      (osBilinSUN4D N β F G) ^ 2 ≤ osBilinSUN4D N β F F * osBilinSUN4D N β G G) ∧
    (∀ F G : PosTimeObsSUN N Lx Ly Lz T,
      Real.sqrt (osBilinSUN4D N β (F + G) (F + G)) ≤
        Real.sqrt (osBilinSUN4D N β F F) + Real.sqrt (osBilinSUN4D N β G G)) ∧
    (∀ F : PosTimeObsSUN N Lx Ly Lz T,
      F ∈ osNullSpaceSUN4D N β hβ ↔ ∀ G : PosTimeObsSUN N Lx Ly Lz T, osBilinSUN4D N β F G = 0) ∧
    (∀ F : PosTimeObsSUN N Lx Ly Lz T,
      (osExpectSUN_4D N β (fun _ => 1) F.val) ^ 2 ≤ osExpectSUN_4D N β F.val F.val) ∧
    (∀ F : PosTimeObsSUN N Lx Ly Lz T,
      ‖osEmbedSUN4D N β hβ F‖ ^ 2 =
        ⟪osVacuumSUN4D N β hβ, osEmbedSUN4D N β hβ F⟫_ℝ ^ 2 +
          ‖osConnectedStateSUN4D N β hβ F‖ ^ 2) ∧
    0 ≤ osExpectSUN_4D N β (posPlaqTraceSUN4D (Lz := Lz) (T := T) N hLx hLy)
      (posPlaqTraceSUN4D (Lz := Lz) (T := T) N hLx hLy) :=
  ⟨inferInstance, osVacuumSUN4D_norm N hβ, osVacuumSUN4D_ne_zero N hβ, osEmbedSUN4D_inner N hβ,
   osBilinSUN4D_cauchy_schwarz N hβ, osBilinSUN4D_triangle N hβ,
   mem_osNullSpaceSUN4D_iff_forall N hβ, osExpectSUN_4D_one_sq_le N hβ,
   osEmbedSUN4D_pythagoras N hβ, posPlaqTraceSUN4D_os_nonneg N hβ hLx hLy⟩

/-- **Explicit `SU(3)` QCD Finite-Volume Sanity Check** (`N = 3`, `Lx = Ly = Lz = 1`, `T = 0`,
`β = 6`): verifies completeness, unit-norm nontrivial vacuum, exact OS inner-product
reconstruction, gauge invariance of the positive-time spatial plaquette observable, and its
spectral-positivity variance lower bound. -/
theorem lattice_su3_d4_os_hilbert_space_sanity :
    let hβ : (0 : ℝ) ≤ 6 := by norm_num
    let h1 : 0 < (1 : ℕ) := Nat.zero_lt_one
    CompleteSpace (OSHilbertSUN4D 3 1 1 1 0 6 hβ) ∧
    ‖osVacuumSUN4D (Lx := 1) (Ly := 1) (Lz := 1) (T := 0) 3 6 hβ‖ = 1 ∧
    osVacuumSUN4D (Lx := 1) (Ly := 1) (Lz := 1) (T := 0) 3 6 hβ ≠ 0 ∧
    (∀ F G : PosTimeObsSUN 3 1 1 1 0,
      ⟪osEmbedSUN4D 3 6 hβ F, osEmbedSUN4D 3 6 hβ G⟫_ℝ = osExpectSUN_4D 3 6 F.val G.val) ∧
    (∀ (g : Site4D (symL4 1 1 1 0) → CompactSU 3) (U : SUNConfig4D 3 (symL4 1 1 1 0)),
      posPlaqTraceSUN4D (Lx := 1) (Ly := 1) (Lz := 1) (T := 0) 3 h1 h1 (suNGaugeAct4D g U) =
        posPlaqTraceSUN4D (Lx := 1) (Ly := 1) (Lz := 1) (T := 0) 3 h1 h1 U) ∧
    (osExpectSUN_4D (Lx := 1) (Ly := 1) (Lz := 1) (T := 0) 3 6 (fun _ => 1)
      (posPlaqTraceSUN4D (Lx := 1) (Ly := 1) (Lz := 1) (T := 0) 3 h1 h1)) ^ 2 ≤
      osExpectSUN_4D (Lx := 1) (Ly := 1) (Lz := 1) (T := 0) 3 6
        (posPlaqTraceSUN4D (Lx := 1) (Ly := 1) (Lz := 1) (T := 0) 3 h1 h1)
        (posPlaqTraceSUN4D (Lx := 1) (Ly := 1) (Lz := 1) (T := 0) 3 h1 h1) := by
  intro hβ h1
  exact ⟨inferInstance, osVacuumSUN4D_norm 3 hβ, osVacuumSUN4D_ne_zero 3 hβ,
    osEmbedSUN4D_inner 3 hβ, posPlaqTraceSUN4D_gauge_invariant 3 h1 h1,
    posPlaqTraceSUN4D_one_sq_le 3 hβ h1 h1⟩

end OSHilbertSUN4D
end
end EverythingIsALie.LatticeGauge.SUND4
