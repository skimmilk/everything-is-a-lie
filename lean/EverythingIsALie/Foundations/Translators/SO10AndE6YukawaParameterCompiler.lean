/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Foundations.Translators.GUTTrilinearYukawaInvariants

/-!
# Arbitrary-`N_g` `SO(10)` and `E₆` GUT Yukawa Flavor-Orbit & Output-Side Parameter Compiler

Connects `GUTTrilinearYukawaInvariants` (`so10Yukawa10_symm`, `so10Form3Bilin_antisymm`,
`so10Form5Bilin_symm`, `e6Trilinear_symm`) to exact arbitrary-`N_g` flavor-orbit parameter counts,
smooth `U(N_g)`-invariant Jacobian rank bounds, and output-side `Foundations.Parameters.paramsOn` ceilings for
renormalizable `SO(10)` and `E₆` Yukawa sectors:
- Generation subspaces `SymGenMat N_g` (`dim_ℝ = N_g (N_g + 1)`) and `AntisymGenMat N_g`
  (`dim_ℝ = N_g (N_g - 1)`), with gauge-bilinear parity projection theorems.
- Unified `U(N_g)` congruence action `Uᵀ Y U` and linearized `u(N_g)` action `δ_X Y = Xᵀ Y + Y X`,
  exact orbit-stabilizer theorem, trivial generic stabilizer (`0`), Cayley-curve Jacobian rank
  ceiling, and Takagi linear-slice `Foundations.Parameters.paramsOn` bounds.
- Exact arbitrary-`N_g` counts (`N_g`, `N_g²`, `N_g² + 2 N_g`, `2 N_g² + N_g`; `3, 9, 15, 21` at
  `N_g = 3`) for `10_H` / `E₆ 27_H`, `10_H + 120_H`, `10_H + 126̄_H` / `2×E₆ 27_H`, and
  `10_H + 120_H + 126̄_H`, plus the odd-`N_g` `120_H`-only massless-generation theorem.
-/

open MeasureTheory Set Filter Topology
open scoped Matrix Matrix.Norms.Elementwise
open EverythingIsALie.Foundations.GUTTrilinearYukawaInvariants
open EverythingIsALie.Lie EverythingIsALie.Lie.E6TrinificationRepBridge

namespace EverythingIsALie.Foundations.Translators
open EverythingIsALie.Foundations.Parameters
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
noncomputable section

/-! ## 1. Symmetric & Antisymmetric Complex Generation-Space Subspaces -/

/-- Complex symmetric `N_g × N_g` generation coupling matrices (`Yᵀ = Y`). -/
abbrev SymGenMat (N_g : ℕ) := SymComplexMat N_g

/-- Complex antisymmetric `N_g × N_g` generation coupling matrices (`Yᵀ = -Y`). -/
def AntisymGenMat (N_g : ℕ) : Submodule ℝ (Matrix (Fin N_g) (Fin N_g) ℂ) where
  carrier := {Y | Yᵀ = -Y}
  add_mem' ha hb := by show (_ + _)ᵀ = _; rw [Matrix.transpose_add, ha, hb, neg_add]
  zero_mem' := by show (0 : Matrix (Fin N_g) (Fin N_g) ℂ)ᵀ = -0; simp
  smul_mem' c _ ha := by show (c • _)ᵀ = _; rw [Matrix.transpose_smul, ha, smul_neg]

/-- Symmetric and antisymmetric projections of an arbitrary `N_g × N_g` complex matrix. -/
def symGenProj {N_g : ℕ} (Y : Matrix (Fin N_g) (Fin N_g) ℂ) : SymGenMat N_g :=
  ⟨(1 / 2 : ℂ) • (Y + Yᵀ), by show ((1 / 2 : ℂ) • (Y + Yᵀ))ᵀ = _; rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]⟩
def antisymGenProj {N_g : ℕ} (Y : Matrix (Fin N_g) (Fin N_g) ℂ) : AntisymGenMat N_g :=
  ⟨(1 / 2 : ℂ) • (Y - Yᵀ), by show ((1 / 2 : ℂ) • (Y - Yᵀ))ᵀ = _; rw [Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_transpose, ← smul_neg, neg_sub]⟩

/-- Direct-sum decomposition `M_{N_g}(ℂ) ≃ₗ[ℝ] SymGenMat N_g × AntisymGenMat N_g`. -/
def symAntisymEquiv (N_g : ℕ) : Matrix (Fin N_g) (Fin N_g) ℂ ≃ₗ[ℝ] SymGenMat N_g × AntisymGenMat N_g where
  toFun Y := (symGenProj Y, antisymGenProj Y)
  invFun p := p.1.1 + p.2.1
  map_add' _ _ := Prod.ext (Subtype.ext (by ext i j; simp [symGenProj, Matrix.transpose_add]; ring))
    (Subtype.ext (by ext i j; simp [antisymGenProj, Matrix.transpose_add]; ring))
  map_smul' _ _ := Prod.ext (Subtype.ext (by ext i j; simp [symGenProj, Matrix.transpose_smul, Complex.real_smul]; ring))
    (Subtype.ext (by ext i j; simp [antisymGenProj, Matrix.transpose_smul, Complex.real_smul]; ring))
  left_inv _ := by ext i j; simp [symGenProj, antisymGenProj]; ring
  right_inv := fun ⟨S, A⟩ => Prod.ext
    (Subtype.ext (by have hS : S.1ᵀ = S.1 := S.2; have hA : A.1ᵀ = -A.1 := A.2; ext i j; simp only [symGenProj, Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_add, hS, hA, Matrix.neg_apply, smul_eq_mul]; ring))
    (Subtype.ext (by have hS : S.1ᵀ = S.1 := S.2; have hA : A.1ᵀ = -A.1 := A.2; ext i j; simp only [antisymGenProj, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.transpose_add, hS, hA, Matrix.neg_apply, smul_eq_mul]; ring))

private lemma finrank_R_C_gut : Module.finrank ℝ ℂ = 2 := by
  rw [Complex.equivRealProdCLM.toLinearEquiv.finrank_eq]; simp [Module.finrank_prod]
private lemma finrank_R_mat_gut (n : ℕ) : Module.finrank ℝ (Matrix (Fin n) (Fin n) ℂ) = 2 * n * n := by
  change Module.finrank ℝ (Fin n → Fin n → ℂ) = _
  simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, finrank_R_C_gut]; ring

/-- Exact real dimensions of symmetric (`N_g (N_g + 1)`) and antisymmetric (`N_g (N_g - 1)`) complex generation matrices. -/
theorem finrank_symGenMat (N_g : ℕ) : Module.finrank ℝ (SymGenMat N_g) = N_g * (N_g + 1) := finrank_symComplexMat N_g
theorem finrank_antisymGenMat (N_g : ℕ) : Module.finrank ℝ (AntisymGenMat N_g) = N_g * (N_g - 1) := by
  have h := (symAntisymEquiv N_g).finrank_eq; rw [finrank_R_mat_gut, Module.finrank_prod, finrank_symGenMat] at h
  cases N_g with | zero => simp at h; omega | succ k => rw [Nat.add_sub_cancel]; nlinarith

/-! ### Gauge-Bilinear Symmetry Projection Bridge to `GUTTrilinearYukawaInvariants` -/

/-- Generation-summed Yukawa contraction `∑_{i, j} Y_{ij} B(ψ_i, ψ_j)`. -/
def genYukawaSum {N_g : ℕ} {V : Type*} (Y : Matrix (Fin N_g) (Fin N_g) ℂ) (B : V → V → ℂ) (ψ : Fin N_g → V) : ℂ :=
  ∑ i : Fin N_g, ∑ j : Fin N_g, Y i j * B (ψ i) (ψ j)

private lemma genYukawaSum_transpose_of_symm {N_g : ℕ} {V : Type*} (Y : Matrix (Fin N_g) (Fin N_g) ℂ)
    {B : V → V → ℂ} (hB : ∀ u v, B v u = B u v) (ψ : Fin N_g → V) : genYukawaSum Yᵀ B ψ = genYukawaSum Y B ψ := by
  unfold genYukawaSum; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [Matrix.transpose_apply, hB]
private lemma genYukawaSum_transpose_of_antisymm {N_g : ℕ} {V : Type*} (Y : Matrix (Fin N_g) (Fin N_g) ℂ)
    {B : V → V → ℂ} (hB : ∀ u v, B v u = -B u v) (ψ : Fin N_g → V) : genYukawaSum Yᵀ B ψ = -genYukawaSum Y B ψ := by
  unfold genYukawaSum; rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by rw [Matrix.transpose_apply, hB, mul_neg]

/-- Symmetric gauge bilinears annihilate `AntisymGenMat` and project arbitrary `Y` onto `SymGenMat`. -/
theorem genYukawaSum_symm_proj {N_g : ℕ} {V : Type*} {B : V → V → ℂ} (hB : ∀ u v, B v u = B u v) (ψ : Fin N_g → V) :
    (∀ Y : AntisymGenMat N_g, genYukawaSum Y.1 B ψ = 0) ∧
    (∀ Y : Matrix (Fin N_g) (Fin N_g) ℂ, genYukawaSum Y B ψ = genYukawaSum (symGenProj Y).1 B ψ) := by
  refine ⟨fun Y => ?_, fun Y => ?_⟩
  · have hT := genYukawaSum_transpose_of_symm Y.1 hB ψ
    have hneg : genYukawaSum (-Y.1) B ψ = -genYukawaSum Y.1 B ψ := by simp [genYukawaSum, Finset.sum_neg_distrib]
    rw [Y.2, hneg] at hT; linear_combination -hT / 2
  · have hT := genYukawaSum_transpose_of_symm Y hB ψ
    have hsum : genYukawaSum (symGenProj Y).1 B ψ = (1 / 2 : ℂ) * (genYukawaSum Y B ψ + genYukawaSum Yᵀ B ψ) := by
      simp only [genYukawaSum, symGenProj, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum, hT]; ring

/-- Antisymmetric gauge bilinears annihilate `SymGenMat` and project arbitrary `Y` onto `AntisymGenMat`. -/
theorem genYukawaSum_antisymm_proj {N_g : ℕ} {V : Type*} {B : V → V → ℂ} (hB : ∀ u v, B v u = -B u v) (ψ : Fin N_g → V) :
    (∀ Y : SymGenMat N_g, genYukawaSum Y.1 B ψ = 0) ∧
    (∀ Y : Matrix (Fin N_g) (Fin N_g) ℂ, genYukawaSum Y B ψ = genYukawaSum (antisymGenProj Y).1 B ψ) := by
  refine ⟨fun Y => ?_, fun Y => ?_⟩
  · have hT := genYukawaSum_transpose_of_antisymm Y.1 hB ψ; rw [Y.2] at hT; linear_combination hT / 2
  · have hT := genYukawaSum_transpose_of_antisymm Y hB ψ
    have hsub : genYukawaSum (antisymGenProj Y).1 B ψ = (1 / 2 : ℂ) * (genYukawaSum Y B ψ - genYukawaSum Yᵀ B ψ) := by
      simp only [genYukawaSum, antisymGenProj, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hsub, hT]; ring

/-- Explicit `SO(10)` (`10_H`, `120_H`, `126̄_H`) and `E₆` (`27_H`) generation-parity selection theorems
derived directly from `GUTTrilinearYukawaInvariants`. -/
theorem gut_gauge_invariants_force_generation_parity (N_g : ℕ) :
    (∀ (φ : Fin 10 → ℚ) (ψ : Fin N_g → PosChiral5 → ℚ),
      (∀ Y : AntisymGenMat N_g, genYukawaSum Y.1 (fun u v => (so10Yukawa10 u v φ : ℂ)) ψ = 0) ∧
      (∀ Y, genYukawaSum Y (fun u v => (so10Yukawa10 u v φ : ℂ)) ψ = genYukawaSum (symGenProj Y).1 (fun u v => (so10Yukawa10 u v φ : ℂ)) ψ)) ∧
    (∀ {μ ν ρ : Fin 10} (_ : μ ≠ ν) (_ : μ ≠ ρ) (_ : ν ≠ ρ) (ψ : Fin N_g → PosChiral5 → ℚ),
      (∀ Y : SymGenMat N_g, genYukawaSum Y.1 (fun u v => (so10Form3Bilin μ ν ρ u v : ℂ)) ψ = 0) ∧
      (∀ Y, genYukawaSum Y (fun u v => (so10Form3Bilin μ ν ρ u v : ℂ)) ψ = genYukawaSum (antisymGenProj Y).1 (fun u v => (so10Form3Bilin μ ν ρ u v : ℂ)) ψ)) ∧
    (∀ {a b c d e : Fin 10} (_ : List.Pairwise (· ≠ ·) [a, b, c, d, e]) (ψ : Fin N_g → PosChiral5 → ℚ),
      (∀ Y : AntisymGenMat N_g, genYukawaSum Y.1 (fun u v => (so10Form5Bilin a b c d e u v : ℂ)) ψ = 0) ∧
      (∀ Y, genYukawaSum Y (fun u v => (so10Form5Bilin a b c d e u v : ℂ)) ψ = genYukawaSum (symGenProj Y).1 (fun u v => (so10Form5Bilin a b c d e u v : ℂ)) ψ)) ∧
    (∀ (φ : V27) (ψ : Fin N_g → V27),
      (∀ Y : AntisymGenMat N_g, genYukawaSum Y.1 (fun u v => e6Trilinear u v φ) ψ = 0) ∧
      (∀ Y, genYukawaSum Y (fun u v => e6Trilinear u v φ) ψ = genYukawaSum (symGenProj Y).1 (fun u v => e6Trilinear u v φ) ψ)) :=
  ⟨fun φ ψ => genYukawaSum_symm_proj (fun u v => by exact_mod_cast (so10Yukawa10_symm u v φ).symm) ψ,
   fun h12 h13 h23 ψ => genYukawaSum_antisymm_proj (fun u v => by exact_mod_cast so10Form3Bilin_antisymm h12 h13 h23 u v) ψ,
   fun hdist ψ => genYukawaSum_symm_proj (fun u v => by exact_mod_cast so10Form5Bilin_symm hdist u v) ψ,
   fun φ ψ => genYukawaSum_symm_proj (fun u v => (e6Trilinear_symm u v φ).1) ψ⟩

/-! ## 2. `U(N_g)` Congruence Action, Linearized `u(N_g)` Action, and Orbit-Stabilizer Compiler -/

/-- `U(N_g)` congruence action `Y ↦ Uᵀ Y U` and linearized `u(N_g)` action `δ_X Y = Xᵀ Y + Y X`. -/
def symGenGroupAct {N_g : ℕ} (U : Matrix.unitaryGroup (Fin N_g) ℂ) (Y : SymGenMat N_g) : SymGenMat N_g :=
  ⟨U.1ᵀ * Y.1 * U.1, by show (U.1ᵀ * Y.1 * U.1)ᵀ = _; rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Y.2, Matrix.mul_assoc]⟩
def antisymGenGroupAct {N_g : ℕ} (U : Matrix.unitaryGroup (Fin N_g) ℂ) (Y : AntisymGenMat N_g) : AntisymGenMat N_g :=
  ⟨U.1ᵀ * Y.1 * U.1, by show (U.1ᵀ * Y.1 * U.1)ᵀ = _; rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Y.2, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]⟩
def symGenTangentAct {N_g : ℕ} (Y : SymGenMat N_g) : SkewHermitian N_g →ₗ[ℝ] SymGenMat N_g where
  toFun X := ⟨X.1ᵀ * Y.1 + Y.1 * X.1, by show (X.1ᵀ * Y.1 + Y.1 * X.1)ᵀ = _; rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Y.2, add_comm]⟩
  map_add' _ _ := Subtype.ext (by show (_ + _)ᵀ * Y.1 + Y.1 * (_ + _) = _ + _; simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  map_smul' c X := Subtype.ext (by show (c • X.1)ᵀ * Y.1 + Y.1 * (c • X.1) = c • (X.1ᵀ * Y.1 + Y.1 * X.1); simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_add])
def antisymGenTangentAct {N_g : ℕ} (Y : AntisymGenMat N_g) : SkewHermitian N_g →ₗ[ℝ] AntisymGenMat N_g where
  toFun X := ⟨X.1ᵀ * Y.1 + Y.1 * X.1, by show (X.1ᵀ * Y.1 + Y.1 * X.1)ᵀ = _; rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Y.2, Matrix.mul_neg, Matrix.neg_mul, neg_add, add_comm]⟩
  map_add' _ _ := Subtype.ext (by show (_ + _)ᵀ * Y.1 + Y.1 * (_ + _) = _ + _; simp only [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  map_smul' c X := Subtype.ext (by show (c • X.1)ᵀ * Y.1 + Y.1 * (c • X.1) = c • (X.1ᵀ * Y.1 + Y.1 * X.1); simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_add])

/-- Parity tag and multi-channel coupling space for a single-multiplet GUT Yukawa sector. -/
inductive GUTChannelParity where | sym | antisym deriving DecidableEq, Repr
abbrev GUTChannelSpace (N_g : ℕ) : GUTChannelParity → Type | .sym => SymGenMat N_g | .antisym => AntisymGenMat N_g
instance instNormedAddCommGroupGUTChannel (N_g : ℕ) (p : GUTChannelParity) : NormedAddCommGroup (GUTChannelSpace N_g p) :=
  match p with | .sym => inferInstanceAs (NormedAddCommGroup (SymGenMat N_g)) | .antisym => inferInstanceAs (NormedAddCommGroup (AntisymGenMat N_g))
instance instNormedSpaceGUTChannel (N_g : ℕ) (p : GUTChannelParity) : NormedSpace ℝ (GUTChannelSpace N_g p) :=
  match p with | .sym => inferInstanceAs (NormedSpace ℝ (SymGenMat N_g)) | .antisym => inferInstanceAs (NormedSpace ℝ (AntisymGenMat N_g))
instance instFiniteDimensionalGUTChannel (N_g : ℕ) (p : GUTChannelParity) : FiniteDimensional ℝ (GUTChannelSpace N_g p) :=
  match p with | .sym => inferInstanceAs (FiniteDimensional ℝ (SymGenMat N_g)) | .antisym => inferInstanceAs (FiniteDimensional ℝ (AntisymGenMat N_g))

def gutChannelRealDim (N_g : ℕ) : GUTChannelParity → ℕ | .sym => N_g * (N_g + 1) | .antisym => N_g * (N_g - 1)
theorem finrank_gutChannelSpace (N_g : ℕ) (p : GUTChannelParity) : Module.finrank ℝ (GUTChannelSpace N_g p) = gutChannelRealDim N_g p := by
  cases p with | sym => exact finrank_symGenMat N_g | antisym => exact finrank_antisymGenMat N_g
abbrev GUTYukawaSpace (N_g : ℕ) {m : ℕ} (channels : Fin m → GUTChannelParity) := ∀ a : Fin m, GUTChannelSpace N_g (channels a)
theorem finrank_gutYukawaSpace (N_g : ℕ) {m : ℕ} (channels : Fin m → GUTChannelParity) :
    Module.finrank ℝ (GUTYukawaSpace N_g channels) = ∑ a : Fin m, gutChannelRealDim N_g (channels a) := by
  rw [Module.finrank_pi_fintype]; exact Finset.sum_congr rfl fun a _ => finrank_gutChannelSpace N_g (channels a)

def gutChannelGroupAct {N_g : ℕ} (U : Matrix.unitaryGroup (Fin N_g) ℂ) : (p : GUTChannelParity) → GUTChannelSpace N_g p → GUTChannelSpace N_g p
  | .sym, Y => symGenGroupAct U Y | .antisym, Y => antisymGenGroupAct U Y
def gutGroupAct {N_g m : ℕ} {channels : Fin m → GUTChannelParity} (U : Matrix.unitaryGroup (Fin N_g) ℂ) (Y : GUTYukawaSpace N_g channels) :
    GUTYukawaSpace N_g channels := fun a => gutChannelGroupAct U (channels a) (Y a)
def gutChannelTangentAct {N_g : ℕ} : (p : GUTChannelParity) → GUTChannelSpace N_g p → (SkewHermitian N_g →ₗ[ℝ] GUTChannelSpace N_g p)
  | .sym, Y => symGenTangentAct Y | .antisym, Y => antisymGenTangentAct Y
def gutTangentAct {N_g m : ℕ} {channels : Fin m → GUTChannelParity} (Y : GUTYukawaSpace N_g channels) :
    SkewHermitian N_g →ₗ[ℝ] GUTYukawaSpace N_g channels := LinearMap.pi fun a => gutChannelTangentAct (channels a) (Y a)
def gutOrbitDim {N_g m : ℕ} {channels : Fin m → GUTChannelParity} (Y : GUTYukawaSpace N_g channels) : ℕ := Module.finrank ℝ (LinearMap.range (gutTangentAct Y))
def gutStabilizerDim {N_g m : ℕ} {channels : Fin m → GUTChannelParity} (Y : GUTYukawaSpace N_g channels) : ℕ := Module.finrank ℝ (LinearMap.ker (gutTangentAct Y))
def gutPhysicalParams {N_g m : ℕ} {channels : Fin m → GUTChannelParity} (Y : GUTYukawaSpace N_g channels) : ℕ := Module.finrank ℝ (GUTYukawaSpace N_g channels) - gutOrbitDim Y

/-- **Exact Single-Multiplet GUT Orbit-Stabilizer Theorem.** -/
theorem gut_orbit_stabilizer {N_g m : ℕ} {channels : Fin m → GUTChannelParity} (Y : GUTYukawaSpace N_g channels) :
    gutOrbitDim Y = N_g ^ 2 - gutStabilizerDim Y ∧
    gutPhysicalParams Y + N_g ^ 2 = (∑ a : Fin m, gutChannelRealDim N_g (channels a)) + gutStabilizerDim Y ∧
    (N_g ^ 2 ≤ ∑ a : Fin m, gutChannelRealDim N_g (channels a) →
      gutPhysicalParams Y = (∑ a : Fin m, gutChannelRealDim N_g (channels a)) - N_g ^ 2 + gutStabilizerDim Y) := by
  have hRN : gutOrbitDim Y + gutStabilizerDim Y = N_g ^ 2 := by
    simpa only [gutOrbitDim, gutStabilizerDim, finrank_skewHermitian] using LinearMap.finrank_range_add_finrank_ker (gutTangentAct Y)
  have hRaw := finrank_gutYukawaSpace N_g channels
  have hOrbLe : gutOrbitDim Y ≤ ∑ a : Fin m, gutChannelRealDim N_g (channels a) := by rw [← hRaw]; exact Submodule.finrank_le _
  have hPhys : gutPhysicalParams Y = (∑ a : Fin m, gutChannelRealDim N_g (channels a)) - gutOrbitDim Y := by rw [gutPhysicalParams, hRaw]
  exact ⟨by omega, by omega, fun hle => by omega⟩

/-- Generic positive diagonal symmetric witness `diag(1, 2, …, N_g)`. -/
def diagPosSym (N_g : ℕ) : SymGenMat N_g := ⟨Matrix.diagonal fun i : Fin N_g => ((i.1 + 1 : ℝ) : ℂ), Matrix.diagonal_transpose _⟩

/-- **Generic Diagonal Stabilizer Theorem:** at `Y₀ = diag(1, 2, …, N_g)`, `Xᵀ Y₀ + Y₀ X = 0` in `u(N_g)` forces `X = 0`. -/
theorem symGenTangentAct_diagPos_ker_bot (N_g : ℕ) : LinearMap.ker (symGenTangentAct (diagPosSym N_g)) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro X hker; rw [LinearMap.mem_ker] at hker
  have hM : X.1ᵀ * Matrix.diagonal (fun i : Fin N_g => ((i.1 + 1 : ℝ) : ℂ)) +
      Matrix.diagonal (fun i : Fin N_g => ((i.1 + 1 : ℝ) : ℂ)) * X.1 = 0 := congrArg Subtype.val hker
  apply Subtype.ext; change X.1 = 0; ext a b; simp only [Matrix.zero_apply]
  have hab := congrFun (congrFun hM a) b
  simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply, Matrix.zero_apply] at hab
  have hskew : X.1 b a = -star (X.1 a b) := by have hba : star (X.1 a b) = -X.1 b a := congrFun (congrFun X.2 b) a; rw [hba, neg_neg]
  by_cases hEq : a = b
  · subst hEq; exact mul_left_cancel₀ (by exact_mod_cast (by positivity : (0 : ℝ) < 2 * ((a.1 : ℝ) + 1)).ne' : (2 * ((a.1 + 1 : ℝ) : ℂ)) ≠ 0) (by linear_combination hab)
  · rw [hskew] at hab
    have hNorm := congrArg norm (show ((a.1 + 1 : ℝ) : ℂ) * X.1 a b = ((b.1 + 1 : ℝ) : ℂ) * star (X.1 a b) by linear_combination hab)
    have haN : ‖((a.1 + 1 : ℝ) : ℂ)‖ = (a.1 : ℝ) + 1 := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hbN : ‖((b.1 + 1 : ℝ) : ℂ)‖ = (b.1 : ℝ) + 1 := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    simp only [norm_mul, haN, hbN, Complex.star_def, Complex.norm_conj] at hNorm
    have hne : (a.1 : ℝ) + 1 ≠ (b.1 : ℝ) + 1 := fun h => hEq (Fin.ext (by exact_mod_cast (by linarith : (a.1 : ℝ) = (b.1 : ℝ))))
    exact norm_eq_zero.mp (by by_contra hnz; exact hne (mul_right_cancel₀ hnz hNorm))

/-- Whenever channel `0` is symmetric with value `diagPosSym N_g`, the full GUT stabilizer is trivial (`0`). -/
theorem gutStabilizerDim_zero_of_symLead {N_g m : ℕ} {rest : Fin m → GUTChannelParity}
    (Y : GUTYukawaSpace N_g (Fin.cons .sym rest)) (hval : Y 0 = diagPosSym N_g) : gutStabilizerDim Y = 0 := by
  unfold gutStabilizerDim; rw [Submodule.finrank_eq_zero, Submodule.eq_bot_iff]
  intro X hker; rw [LinearMap.mem_ker] at hker
  have hmem : X ∈ LinearMap.ker (symGenTangentAct (diagPosSym N_g)) := by
    have h0 := congrFun hker 0; change symGenTangentAct (Y 0) X = 0 at h0; rwa [hval] at h0
  rwa [symGenTangentAct_diagPos_ker_bot] at hmem

/-! ## 3. Cayley Curve, Smooth `U(N_g)`-Invariant Jacobian Rank & Output-Side `paramsOn` Bounds -/

private def cayleyA {n : ℕ} (X : SkewHermitian n) (t : ℝ) : Matrix (Fin n) (Fin n) ℂ := 1 - ((t / 2 : ℝ) : ℂ) • X.1
private def cayleyB {n : ℕ} (X : SkewHermitian n) (t : ℝ) : Matrix (Fin n) (Fin n) ℂ := 1 + ((t / 2 : ℝ) : ℂ) • X.1
private lemma cayleyA_conjT {n : ℕ} (X : SkewHermitian n) (t : ℝ) : (cayleyA X t)ᴴ = cayleyB X t := by
  have hX : X.1ᴴ = -X.1 := X.2
  simp only [cayleyA, cayleyB, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hX, smul_neg, sub_neg_eq_add]
private lemma cayleyB_conjT {n : ℕ} (X : SkewHermitian n) (t : ℝ) : (cayleyB X t)ᴴ = cayleyA X t := by
  simpa [Matrix.conjTranspose_conjTranspose] using (congrArg Matrix.conjTranspose (cayleyA_conjT X t)).symm
private lemma cayleyA_comm_B {n : ℕ} (X : SkewHermitian n) (t : ℝ) : cayleyA X t * cayleyB X t = cayleyB X t * cayleyA X t := by
  simp only [cayleyA, cayleyB, sub_mul, mul_add, add_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul]; abel
private lemma cayleyA_det_ne_zero {n : ℕ} (X : SkewHermitian n) (t : ℝ) : (cayleyA X t).det ≠ 0 := by
  intro hdet; obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hsplit : dotProduct (star v) v - ((t / 2 : ℝ) : ℂ) * dotProduct (star v) (X.1.mulVec v) = 0 := by
    simpa [cayleyA, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] using
      (by rw [hv_zero, dotProduct_zero] : dotProduct (star v) ((cayleyA X t).mulVec v) = 0)
  have hskew_dot : star (dotProduct (star v) (X.1.mulVec v)) = -dotProduct (star v) (X.1.mulVec v) := by
    have h1 : star (dotProduct (star v) (X.1.mulVec v)) = dotProduct (star v) (X.1ᴴ.mulVec v) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, star_sum, star_mul', Pi.star_apply, star_star, Finset.mul_sum]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [h1, show X.1ᴴ = -X.1 from X.2, Matrix.neg_mulVec, dotProduct_neg]
  have hreX : (dotProduct (star v) (X.1.mulVec v)).re = 0 := by
    have h := congrArg Complex.re hskew_dot; simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at h; linarith
  have hre0 : (dotProduct (star v) v).re = 0 := by
    have h := congrArg Complex.re hsplit
    simpa only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hreX, mul_zero, zero_mul, sub_zero, Complex.zero_re] using h
  refine hv_ne (funext fun i => ?_)
  have hsum : (∑ j : Fin n, ((v j).re ^ 2 + (v j).im ^ 2)) = 0 := by simpa [dotProduct, Complex.star_def, sq] using hre0
  have hterm : (v i).re ^ 2 + (v i).im ^ 2 = 0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by positivity).mp hsum i (Finset.mem_univ i)
  apply Complex.ext <;> simp only [Pi.zero_apply, Complex.zero_re, Complex.zero_im] <;> nlinarith [sq_nonneg (v i).re, sq_nonneg (v i).im]

private def cayleyMat {n : ℕ} (X : SkewHermitian n) (t : ℝ) : Matrix (Fin n) (Fin n) ℂ := (cayleyA X t)⁻¹ * cayleyB X t
private def cayleyUnitary {n : ℕ} (X : SkewHermitian n) (t : ℝ) : Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨cayleyMat X t, by
    rw [Matrix.mem_unitaryGroup_iff]
    have hAdet : IsUnit (cayleyA X t).det := isUnit_iff_ne_zero.mpr (cayleyA_det_ne_zero X t)
    have hBdet : IsUnit (cayleyB X t).det := by rw [← cayleyA_conjT, Matrix.det_conjTranspose]; exact hAdet.map (starRingEnd ℂ)
    calc (cayleyA X t)⁻¹ * cayleyB X t * ((cayleyA X t)⁻¹ * cayleyB X t)ᴴ
        = (cayleyA X t)⁻¹ * (cayleyB X t * cayleyA X t) * (cayleyB X t)⁻¹ := by
            rw [Matrix.conjTranspose_mul, cayleyB_conjT, Matrix.conjTranspose_nonsing_inv, cayleyA_conjT]; simp only [Matrix.mul_assoc]
      _ = ((cayleyA X t)⁻¹ * cayleyA X t) * (cayleyB X t * (cayleyB X t)⁻¹) := by rw [← cayleyA_comm_B]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul _ hAdet, Matrix.mul_nonsing_inv _ hBdet, Matrix.mul_one]⟩

private lemma hasDerivAt_pi_iff {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {f : ℝ → ∀ i, E i} {f' : ∀ i, E i} {t₀ : ℝ} : HasDerivAt f f' t₀ ↔ ∀ i, HasDerivAt (fun t => f t i) (f' i) t₀ := by
  simp only [hasDerivAt_iff_tendsto_slope, tendsto_pi_nhds]; rfl
private lemma hasDerivAt_mat_iff {n : ℕ} {f : ℝ → Matrix (Fin n) (Fin n) ℂ} {f' : Matrix (Fin n) (Fin n) ℂ} {t₀ : ℝ} :
    HasDerivAt f f' t₀ ↔ ∀ i j, HasDerivAt (fun t => f t i j) (f' i j) t₀ := by
  have h1 : HasDerivAt f f' t₀ ↔ Tendsto (slope f t₀) (𝓝[≠] t₀) (𝓝 f') := hasDerivAt_iff_tendsto_slope
  have h2 : ∀ i j, HasDerivAt (fun t => f t i j) (f' i j) t₀ ↔ Tendsto (fun t => slope f t₀ t i j) (𝓝[≠] t₀) (𝓝 (f' i j)) :=
    fun _ _ => hasDerivAt_iff_tendsto_slope
  exact h1.trans <| (tendsto_pi_nhds (f := slope f t₀) (g := f')).trans <|
    forall_congr' fun i => tendsto_pi_nhds.trans (forall_congr' fun j => (h2 i j).symm)
private lemma hasDerivAt_subtype_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Submodule ℝ E} {f : ℝ → S} {f' : S} {t₀ : ℝ} :
    HasDerivAt f f' t₀ ↔ HasDerivAt (fun t => (f t).1) f'.1 t₀ := by
  simp only [hasDerivAt_iff_tendsto_slope, tendsto_subtype_rng]; rfl

private lemma hasDerivAt_cayleyA {n : ℕ} (X : SkewHermitian n) : HasDerivAt (cayleyA X) ((-(1 / 2 : ℝ)) • X.1) 0 :=
  hasDerivAt_mat_iff.mpr fun i j => by simpa [cayleyA, Complex.real_smul] using ((((hasDerivAt_id (0 : ℝ)).div_const 2).ofReal_comp).mul_const (X.1 i j)).const_sub ((1 : Matrix (Fin n) (Fin n) ℂ) i j)
private lemma hasDerivAt_cayleyB {n : ℕ} (X : SkewHermitian n) : HasDerivAt (cayleyB X) ((1 / 2 : ℝ) • X.1) 0 :=
  hasDerivAt_mat_iff.mpr fun i j => by simpa [cayleyB, Complex.real_smul] using ((((hasDerivAt_id (0 : ℝ)).div_const 2).ofReal_comp).mul_const (X.1 i j)).const_add ((1 : Matrix (Fin n) (Fin n) ℂ) i j)
private lemma differentiableAt_det_of_entries {n : ℕ} (M : ℝ → Matrix (Fin n) (Fin n) ℂ)
    (hM : ∀ i j, DifferentiableAt ℝ (fun t => M t i j) 0) : DifferentiableAt ℝ (fun t => (M t).det) 0 := by
  rw [show (fun t => (M t).det) = fun t => ∑ σ : Equiv.Perm (Fin n), Equiv.Perm.sign σ • ∏ i : Fin n, M t (σ i) i from funext fun t => Matrix.det_apply (M t)]
  exact DifferentiableAt.fun_sum fun σ _ => DifferentiableAt.const_smul (DifferentiableAt.fun_finsetProd fun i _ => hM (σ i) i) _

private lemma hasDerivAt_cayleyMat {n : ℕ} (X : SkewHermitian n) : HasDerivAt (cayleyMat X) X.1 0 := by
  have hAdiff : ∀ i j, DifferentiableAt ℝ (fun t => cayleyA X t i j) 0 := fun i j => (hasDerivAt_mat_iff.mp (hasDerivAt_cayleyA X) i j).differentiableAt
  have hBdiff : ∀ i j, DifferentiableAt ℝ (fun t => cayleyB X t i j) 0 := fun i j => (hasDerivAt_mat_iff.mp (hasDerivAt_cayleyB X) i j).differentiableAt
  have hdetDiff : DifferentiableAt ℝ (fun t => (cayleyA X t).det⁻¹) 0 := (differentiableAt_det_of_entries (cayleyA X) hAdiff).inv (by simp [cayleyA])
  have hadjDiff : ∀ i j, DifferentiableAt ℝ (fun t => (cayleyA X t).adjugate i j) 0 := fun i j => by
    rw [show (fun t => (cayleyA X t).adjugate i j) = fun t => (Matrix.updateRow (cayleyA X t) j (Pi.single i (1 : ℂ))).det from funext fun t => Matrix.adjugate_apply (cayleyA X t) i j]
    exact differentiableAt_det_of_entries _ fun r c => by by_cases hr : r = j <;> [ (subst hr; simp only [Matrix.updateRow_self]; exact differentiableAt_const _); (simp only [Matrix.updateRow_ne hr]; exact hAdiff r c) ]
  have hinvDiff : ∀ i j, DifferentiableAt ℝ (fun t => (cayleyA X t)⁻¹ i j) 0 := fun i j => by
    rw [show (fun t => (cayleyA X t)⁻¹ i j) = fun t => (cayleyA X t).det⁻¹ * (cayleyA X t).adjugate i j from funext fun t => by simp [Matrix.inv_def, Ring.inverse_eq_inv']]
    exact hdetDiff.mul (hadjDiff i j)
  have hUentry : ∀ i j, DifferentiableAt ℝ (fun t => cayleyMat X t i j) 0 := fun i j => by
    rw [show (fun t => cayleyMat X t i j) = fun t => ∑ k : Fin n, (cayleyA X t)⁻¹ i k * cayleyB X t k j from funext fun t => Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun k _ => (hinvDiff i k).mul (hBdiff k j)
  let U' : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j => deriv (fun t => cayleyMat X t i j) 0
  have hU : HasDerivAt (cayleyMat X) U' 0 := hasDerivAt_mat_iff.mpr fun i j => (hUentry i j).hasDerivAt
  have hA0 : cayleyA X 0 = 1 := by simp [cayleyA]
  have hU0 : cayleyMat X 0 = 1 := by simp [cayleyMat, cayleyA, cayleyB]
  have hprod : ∀ t, cayleyA X t * cayleyMat X t = cayleyB X t := fun t => by
    rw [cayleyMat, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (cayleyA_det_ne_zero X t)), Matrix.one_mul]
  have hUeq : U' = X.1 := by
    ext i j
    have hL : HasDerivAt (fun t => (cayleyA X t * cayleyMat X t) i j) (((-(1 / 2 : ℝ)) • X.1 * cayleyMat X 0 + cayleyA X 0 * U') i j) 0 := by
      rw [show (fun t => (cayleyA X t * cayleyMat X t) i j) = fun t => ∑ k : Fin n, cayleyA X t i k * cayleyMat X t k j from funext fun t => Matrix.mul_apply]
      refine (HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hasDerivAt_mat_iff.mp (hasDerivAt_cayleyA X) i k).mul (hasDerivAt_mat_iff.mp hU k j)).congr_deriv ?_
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, Complex.real_smul, Finset.sum_add_distrib]
    have hR : HasDerivAt (fun t => (cayleyA X t * cayleyMat X t) i j) (((1 / 2 : ℝ) • X.1) i j) 0 := by
      simpa only [hprod] using hasDerivAt_mat_iff.mp (hasDerivAt_cayleyB X) i j
    have heq := hL.unique hR; rw [hA0, hU0, Matrix.mul_one, Matrix.one_mul] at heq
    simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul] at heq; push_cast at heq; linear_combination heq
  rwa [hUeq] at hU

private lemma hasDerivAt_congruence_cayley {n : ℕ} (X : SkewHermitian n) (Y : Matrix (Fin n) (Fin n) ℂ) :
    HasDerivAt (fun t => (cayleyMat X t)ᵀ * Y * cayleyMat X t) (X.1ᵀ * Y + Y * X.1) 0 := by
  have hU := hasDerivAt_cayleyMat X; have hU0 : cayleyMat X 0 = 1 := by simp [cayleyMat, cayleyA, cayleyB]
  refine hasDerivAt_mat_iff.mpr fun i j => ?_
  rw [show (fun t => ((cayleyMat X t)ᵀ * Y * cayleyMat X t) i j) = fun t => ∑ k : Fin n, ∑ l : Fin n, cayleyMat X t k i * Y k l * cayleyMat X t l j from
    funext fun t => by simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => HasDerivAt.fun_sum (u := Finset.univ) fun l _ =>
    ((hasDerivAt_mat_iff.mp hU k i).mul_const (Y k l)).mul (hasDerivAt_mat_iff.mp hU l j)
  refine hsum.congr_deriv ?_
  simp only [hU0, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_eq_single j (fun l _ hl => by simp [hl]) (by simp)]; simp
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ => by rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]; simp

private lemma gutChannelGroupAct_one {N_g : ℕ} : ∀ (p : GUTChannelParity) (z : GUTChannelSpace N_g p), gutChannelGroupAct 1 p z = z
  | .sym, _ => Subtype.ext (by simp [gutChannelGroupAct, symGenGroupAct])
  | .antisym, _ => Subtype.ext (by simp [gutChannelGroupAct, antisymGenGroupAct])
private lemma hasDerivAt_gutChannelGroupAct {N_g : ℕ} (X : SkewHermitian N_g) :
    ∀ (p : GUTChannelParity) (z : GUTChannelSpace N_g p),
      HasDerivAt (fun t => gutChannelGroupAct (cayleyUnitary X t) p z) (gutChannelTangentAct p z X) 0
  | .sym, z => hasDerivAt_subtype_iff.mpr (hasDerivAt_congruence_cayley X z.1)
  | .antisym, z => hasDerivAt_subtype_iff.mpr (hasDerivAt_congruence_cayley X z.1)

/-- `U(N_g)`-invariance of an observable map and domain, plus smooth Jacobian rank ceiling. -/
def IsGUTFlavorInvariant {N_g m obsDim : ℕ} {channels : Fin m → GUTChannelParity} (Φ : GUTYukawaSpace N_g channels → Obs obsDim) : Prop := ∀ U Y, Φ (gutGroupAct U Y) = Φ Y
def IsGUTFlavorInvariantSet {N_g m : ℕ} {channels : Fin m → GUTChannelParity} (Ω : Set (GUTYukawaSpace N_g channels)) : Prop := ∀ U Y, Y ∈ Ω → gutGroupAct U Y ∈ Ω
theorem gut_invariant_fderiv_rank_le {N_g m obsDim : ℕ} {channels : Fin m → GUTChannelParity}
    {Φ : GUTYukawaSpace N_g channels → Obs obsDim} (hInv : IsGUTFlavorInvariant Φ)
    {Y : GUTYukawaSpace N_g channels} {L : GUTYukawaSpace N_g channels →L[ℝ] Obs obsDim} (hFDeriv : HasFDerivAt Φ L Y) :
    LinearMap.range (gutTangentAct Y) ≤ LinearMap.ker L.toLinearMap ∧ Module.finrank ℝ (LinearMap.range L.toLinearMap) ≤ gutPhysicalParams Y := by
  have hker : LinearMap.range (gutTangentAct Y) ≤ LinearMap.ker L.toLinearMap := by
    rintro _ ⟨X, rfl⟩; rw [LinearMap.mem_ker]
    have hcurve : HasDerivAt (fun t => gutGroupAct (cayleyUnitary X t) Y) (gutTangentAct Y X) 0 :=
      hasDerivAt_pi_iff.mpr fun a => hasDerivAt_gutChannelGroupAct X (channels a) (Y a)
    have h0 : gutGroupAct (cayleyUnitary X 0) Y = Y := by
      rw [show cayleyUnitary X 0 = 1 from Subtype.ext (by simp [cayleyUnitary, cayleyMat, cayleyA, cayleyB])]
      exact funext fun a => gutChannelGroupAct_one (channels a) (Y a)
    have hconst : HasDerivAt (fun t => Φ (gutGroupAct (cayleyUnitary X t) Y)) 0 0 := by
      rw [show (fun t => Φ (gutGroupAct (cayleyUnitary X t) Y)) = fun _ => Φ Y from funext fun t => hInv _ _]; exact hasDerivAt_const 0 (Φ Y)
    exact ((h0 ▸ hFDeriv).comp_hasDerivAt 0 hcurve).unique hconst
  have hRN := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
  have hmono : gutOrbitDim Y ≤ Module.finrank ℝ (LinearMap.ker L.toLinearMap) := Submodule.finrank_mono hker
  exact ⟨hker, by unfold gutPhysicalParams; omega⟩
/-- General smooth linear-slice output-side `Foundations.Parameters.paramsOn` bound for `U(N_g)`-invariant GUT maps. -/
theorem gut_linear_slice_paramsOn_le {N_g m d obsDim : ℕ} {channels : Fin m → GUTChannelParity}
    {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (hDim : Module.finrank ℝ E = d)
    (L : E →ₗ[ℝ] GUTYukawaSpace N_g channels) {Φ : GUTYukawaSpace N_g channels → Obs obsDim} (hInv : IsGUTFlavorInvariant Φ)
    {Ω D : Set (GUTYukawaSpace N_g channels)} (hΩInv : IsGUTFlavorInvariantSet Ω) (hDiff : DifferentiableOn ℝ Φ Ω) (hDΩ : D ⊆ Ω)
    (hOrbitCover : ∀ Y ∈ D, ∃ e : E, ∃ U : Matrix.unitaryGroup (Fin N_g) ℂ, gutGroupAct U Y = L e) :
    paramsOn Φ D ≤ d ∧ obsDim - d ≤ predictionsOn Φ D ∧ (d < obsDim → volume (Φ '' D) = 0) := by
  let eDim : (Fin d → ℝ) ≃ₗ[ℝ] E := LinearEquiv.ofFinrankEq _ _ (by rw [Module.finrank_fin_fun, hDim])
  let gCLM : (Fin d → ℝ) →L[ℝ] GUTYukawaSpace N_g channels := LinearMap.toContinuousLinearMap (L.comp eDim.toLinearMap)
  have hPar : paramsOn Φ D ≤ d := by
    refine paramDim_le_of_sweptBy ⟨Unit, inferInstance, fun _ => gCLM ⁻¹' Ω, fun _ => Φ ∘ gCLM,
      fun _ => hDiff.comp gCLM.differentiableOn (fun _ h => h), ?_⟩
    rintro _ ⟨Y, hYD, rfl⟩; obtain ⟨e, U, hU⟩ := hOrbitCover Y hYD
    have hg : gCLM (eDim.symm e) = gutGroupAct U Y := by simpa [gCLM] using hU.symm
    exact mem_iUnion.2 ⟨(), eDim.symm e, by show gCLM (eDim.symm e) ∈ Ω; rw [hg]; exact hΩInv U Y (hDΩ hYD), by simp only [Function.comp_apply, hg, hInv U Y]⟩
  exact ⟨hPar, by unfold predictionsOn; omega, fun hlt => volume_eq_zero_of_paramDim_lt (lt_of_le_of_lt hPar hlt)⟩
/-- Canonical Takagi chart and leading-symmetric Takagi linear slice (`paramsOn` bound). -/
def SymTakagiChart (N_g : ℕ) : Set (SymGenMat N_g) :=
  {Y | ∃ (U : Matrix.unitaryGroup (Fin N_g) ℂ) (d : Fin N_g → ℝ), symGenGroupAct U Y = ⟨Matrix.diagonal fun i => (d i : ℂ), Matrix.diagonal_transpose _⟩}
theorem diagPosSym_mem_takagiChart (N_g : ℕ) : diagPosSym N_g ∈ SymTakagiChart N_g :=
  ⟨1, fun i => (i.1 : ℝ) + 1, Subtype.ext (by simp [symGenGroupAct, diagPosSym])⟩
def gutSymLeadSlice (N_g : ℕ) {m : ℕ} (rest : Fin m → GUTChannelParity) :
    ((Fin N_g → ℝ) × GUTYukawaSpace N_g rest) →ₗ[ℝ] GUTYukawaSpace N_g (Fin.cons .sym rest) where
  toFun p := Fin.cons ⟨Matrix.diagonal fun i => (p.1 i : ℂ), Matrix.diagonal_transpose _⟩ p.2
  map_add' p q := funext fun a => Fin.cases (Subtype.ext (by
    change Matrix.diagonal (fun i => ((p.1 i + q.1 i : ℝ) : ℂ)) = Matrix.diagonal (fun i => (p.1 i : ℂ)) + Matrix.diagonal (fun i => (q.1 i : ℂ))
    ext i j; by_cases h : i = j <;> simp [h])) (fun _ => rfl) a
  map_smul' r p := funext fun a => Fin.cases (Subtype.ext (by
    change Matrix.diagonal (fun i => ((r * p.1 i : ℝ) : ℂ)) = r • Matrix.diagonal (fun i => (p.1 i : ℂ))
    ext i j; by_cases h : i = j <;> simp [h, Complex.real_smul])) (fun _ => rfl) a
theorem gut_symLead_paramsOn_le {N_g m obsDim : ℕ} (rest : Fin m → GUTChannelParity)
    {Φ : GUTYukawaSpace N_g (Fin.cons .sym rest) → Obs obsDim} (hInv : IsGUTFlavorInvariant Φ)
    {Ω D : Set (GUTYukawaSpace N_g (Fin.cons .sym rest))} (hΩInv : IsGUTFlavorInvariantSet Ω) (hDiff : DifferentiableOn ℝ Φ Ω)
    (hD : ∀ Y ∈ D, Y 0 ∈ SymTakagiChart N_g) (hDΩ : D ⊆ Ω) :
    paramsOn Φ D ≤ N_g + ∑ b : Fin m, gutChannelRealDim N_g (rest b) ∧
    obsDim - (N_g + ∑ b : Fin m, gutChannelRealDim N_g (rest b)) ≤ predictionsOn Φ D ∧
    (N_g + ∑ b : Fin m, gutChannelRealDim N_g (rest b) < obsDim → volume (Φ '' D) = 0) :=
  gut_linear_slice_paramsOn_le (by rw [Module.finrank_prod, Module.finrank_fin_fun, finrank_gutYukawaSpace])
    (gutSymLeadSlice N_g rest) hInv hΩInv hDiff hDΩ fun Y hYD => by
      obtain ⟨U, d, hd⟩ := hD Y hYD; exact ⟨(d, fun b => gutChannelGroupAct U (rest b) (Y b.succ)), U, funext fun a => Fin.cases hd (fun _ => rfl) a⟩

/-! ## 4. Renormalizable `SO(10)` & `E₆` GUT Yukawa Sector Compilations -/

/-- Models 1–3b: `10_H` / `E₆ 27_H`, `10_H + 126̄_H` / `2×E₆ 27_H`, `10_H + 120_H`, and `10_H + 120_H + 126̄_H`. -/
def gut1SymChannels : Fin 1 → GUTChannelParity := Fin.cons .sym Fin.elim0
def gut1SymGenericPoint (N_g : ℕ) : GUTYukawaSpace N_g gut1SymChannels := Fin.cons (diagPosSym N_g) (fun i => Fin.elim0 i)
def gut2SymChannels : Fin 2 → GUTChannelParity := Fin.cons .sym ![.sym]
def gut2SymGenericPoint (N_g : ℕ) : GUTYukawaSpace N_g gut2SymChannels := Fin.cons (diagPosSym N_g) (fun _ => 0)
def so10_10_120_Channels : Fin 2 → GUTChannelParity := Fin.cons .sym ![.antisym]
def so10_10_120_GenericPoint (N_g : ℕ) : GUTYukawaSpace N_g so10_10_120_Channels := Fin.cons (diagPosSym N_g) (fun _ => 0)
def so10FullChannels : Fin 3 → GUTChannelParity := Fin.cons .sym ![.antisym, .sym]
def so10FullGenericPoint (N_g : ℕ) : GUTYukawaSpace N_g so10FullChannels :=
  Fin.cons (diagPosSym N_g) (fun a => match a with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 0)

private lemma gutSymLead_count {N_g m raw phys : ℕ} {rest : Fin m → GUTChannelParity}
    (Y : GUTYukawaSpace N_g (Fin.cons .sym rest)) (hval : Y 0 = diagPosSym N_g)
    (hRaw : Module.finrank ℝ (GUTYukawaSpace N_g (Fin.cons .sym rest)) = raw) (hEq : raw = phys + N_g ^ 2) :
    Module.finrank ℝ (GUTYukawaSpace N_g (Fin.cons .sym rest)) = raw ∧ gutOrbitDim Y = N_g ^ 2 ∧
    gutStabilizerDim Y = 0 ∧ gutPhysicalParams Y = phys := by
  have hStab := gutStabilizerDim_zero_of_symLead Y hval
  have hOrb := gut_orbit_stabilizer Y; rw [← finrank_gutYukawaSpace, hRaw, hStab] at hOrb
  exact ⟨hRaw, by omega, hStab, by omega⟩

/-- **Model 1 (`SO(10)` `10_H` / `E₆` `27_H`):** trivial stabilizer (`0`), exact physical count `N_g`. -/
theorem so10_single10H_stabilizer_dim (N_g : ℕ) : gutStabilizerDim (gut1SymGenericPoint N_g) = 0 :=
  gutStabilizerDim_zero_of_symLead (gut1SymGenericPoint N_g) rfl
theorem so10_10H_physical_count (N_g : ℕ) :
    Module.finrank ℝ (GUTYukawaSpace N_g gut1SymChannels) = N_g * (N_g + 1) ∧ gutOrbitDim (gut1SymGenericPoint N_g) = N_g ^ 2 ∧
    gutStabilizerDim (gut1SymGenericPoint N_g) = 0 ∧ gutPhysicalParams (gut1SymGenericPoint N_g) = N_g :=
  gutSymLead_count _ rfl (by rw [finrank_gutYukawaSpace]; simp [gutChannelRealDim]) (by ring)
/-- **Model 2 (`SO(10)` `10_H + 126̄_H` / Two-Higgs `E₆` `27_H + 27_H'`):** exact count `N_g² + 2 N_g` (`15` at `N_g = 3`). -/
theorem so10_10H_126H_physical_count (N_g : ℕ) :
    Module.finrank ℝ (GUTYukawaSpace N_g gut2SymChannels) = 2 * N_g * (N_g + 1) ∧ gutOrbitDim (gut2SymGenericPoint N_g) = N_g ^ 2 ∧
    gutStabilizerDim (gut2SymGenericPoint N_g) = 0 ∧ gutPhysicalParams (gut2SymGenericPoint N_g) = N_g ^ 2 + 2 * N_g :=
  gutSymLead_count _ rfl (by rw [finrank_gutYukawaSpace]; simp [Fin.sum_univ_two, gutChannelRealDim]; ring) (by ring)
/-- **Model 3a (`SO(10)` `10_H + 120_H`):** exact count `N_g²` (`9` at `N_g = 3`). -/
theorem so10_10H_120H_physical_count (N_g : ℕ) :
    Module.finrank ℝ (GUTYukawaSpace N_g so10_10_120_Channels) = 2 * N_g ^ 2 ∧ gutOrbitDim (so10_10_120_GenericPoint N_g) = N_g ^ 2 ∧
    gutStabilizerDim (so10_10_120_GenericPoint N_g) = 0 ∧ gutPhysicalParams (so10_10_120_GenericPoint N_g) = N_g ^ 2 :=
  gutSymLead_count _ rfl (by rw [finrank_gutYukawaSpace]; simp [Fin.sum_univ_two, gutChannelRealDim]; cases N_g with | zero => simp | succ k => simp only [Nat.add_sub_cancel]; ring) (by ring)
/-- **Model 3b (Full Renormalizable `SO(10)` `10_H + 120_H + 126̄_H`):** exact count `2 N_g² + N_g` (`21` at `N_g = 3`, `+6` from `120_H`). -/
theorem so10_full_10H_120H_126H_physical_count (N_g : ℕ) :
    Module.finrank ℝ (GUTYukawaSpace N_g so10FullChannels) = 3 * N_g ^ 2 + N_g ∧ gutOrbitDim (so10FullGenericPoint N_g) = N_g ^ 2 ∧
    gutStabilizerDim (so10FullGenericPoint N_g) = 0 ∧ gutPhysicalParams (so10FullGenericPoint N_g) = 2 * N_g ^ 2 + N_g ∧
    gutPhysicalParams (so10FullGenericPoint N_g) - gutPhysicalParams (gut2SymGenericPoint N_g) = N_g * (N_g - 1) := by
  have h := gutSymLead_count (raw := 3 * N_g ^ 2 + N_g) (phys := 2 * N_g ^ 2 + N_g) (so10FullGenericPoint N_g) rfl
    (by rw [finrank_gutYukawaSpace]; simp [Fin.sum_univ_three, gutChannelRealDim]; cases N_g with | zero => simp | succ k => simp only [Nat.add_sub_cancel]; ring) (by ring)
  have h4 : gutPhysicalParams (so10FullGenericPoint N_g) = 2 * N_g ^ 2 + N_g := h.2.2.2
  have h2 := (so10_10H_126H_physical_count N_g).2.2.2
  have hdiff : 2 * N_g ^ 2 + N_g - (N_g ^ 2 + 2 * N_g) = N_g * (N_g - 1) := by
    cases N_g with | zero => simp | succ k => rw [Nat.add_sub_cancel]; exact Nat.sub_eq_of_eq_add (by ring)
  exact ⟨h.1, h.2.1, h.2.2.1, h4, by rw [h4, h2, hdiff]⟩

/-- Output-side `Foundations.Parameters.paramsOn` ceilings for all four renormalizable `SO(10)` / `E₆` Yukawa sectors. -/
theorem so10_10H_paramsOn_le {N_g obsDim : ℕ} {Φ : GUTYukawaSpace N_g gut1SymChannels → Obs obsDim} (hInv : IsGUTFlavorInvariant Φ)
    {Ω D : Set (GUTYukawaSpace N_g gut1SymChannels)} (hΩInv : IsGUTFlavorInvariantSet Ω) (hDiff : DifferentiableOn ℝ Φ Ω)
    (hD : ∀ Y ∈ D, Y 0 ∈ SymTakagiChart N_g) (hDΩ : D ⊆ Ω) :
    paramsOn Φ D ≤ N_g ∧ obsDim - N_g ≤ predictionsOn Φ D ∧ (N_g < obsDim → volume (Φ '' D) = 0) := by
  simpa [gut1SymChannels] using gut_symLead_paramsOn_le Fin.elim0 hInv hΩInv hDiff hD hDΩ
theorem so10_10H_126H_paramsOn_le {N_g obsDim : ℕ} {Φ : GUTYukawaSpace N_g gut2SymChannels → Obs obsDim} (hInv : IsGUTFlavorInvariant Φ)
    {Ω D : Set (GUTYukawaSpace N_g gut2SymChannels)} (hΩInv : IsGUTFlavorInvariantSet Ω) (hDiff : DifferentiableOn ℝ Φ Ω)
    (hD : ∀ Y ∈ D, Y 0 ∈ SymTakagiChart N_g) (hDΩ : D ⊆ Ω) :
    paramsOn Φ D ≤ N_g ^ 2 + 2 * N_g ∧ obsDim - (N_g ^ 2 + 2 * N_g) ≤ predictionsOn Φ D ∧ (N_g ^ 2 + 2 * N_g < obsDim → volume (Φ '' D) = 0) := by
  have h := gut_symLead_paramsOn_le ![.sym] hInv hΩInv hDiff hD hDΩ
  rw [show N_g + ∑ b : Fin 1, gutChannelRealDim N_g (![GUTChannelParity.sym] b) = N_g ^ 2 + 2 * N_g by simp [gutChannelRealDim]; ring] at h; exact h
theorem so10_10H_120H_paramsOn_le {N_g obsDim : ℕ} {Φ : GUTYukawaSpace N_g so10_10_120_Channels → Obs obsDim} (hInv : IsGUTFlavorInvariant Φ)
    {Ω D : Set (GUTYukawaSpace N_g so10_10_120_Channels)} (hΩInv : IsGUTFlavorInvariantSet Ω) (hDiff : DifferentiableOn ℝ Φ Ω)
    (hD : ∀ Y ∈ D, Y 0 ∈ SymTakagiChart N_g) (hDΩ : D ⊆ Ω) :
    paramsOn Φ D ≤ N_g ^ 2 ∧ obsDim - N_g ^ 2 ≤ predictionsOn Φ D ∧ (N_g ^ 2 < obsDim → volume (Φ '' D) = 0) := by
  have h := gut_symLead_paramsOn_le ![.antisym] hInv hΩInv hDiff hD hDΩ
  rw [show N_g + ∑ b : Fin 1, gutChannelRealDim N_g (![GUTChannelParity.antisym] b) = N_g ^ 2 by simp [gutChannelRealDim]; cases N_g with | zero => simp | succ k => simp only [Nat.add_sub_cancel]; ring] at h; exact h
theorem so10_full_paramsOn_le {N_g obsDim : ℕ} {Φ : GUTYukawaSpace N_g so10FullChannels → Obs obsDim} (hInv : IsGUTFlavorInvariant Φ)
    {Ω D : Set (GUTYukawaSpace N_g so10FullChannels)} (hΩInv : IsGUTFlavorInvariantSet Ω) (hDiff : DifferentiableOn ℝ Φ Ω)
    (hD : ∀ Y ∈ D, Y 0 ∈ SymTakagiChart N_g) (hDΩ : D ⊆ Ω) :
    paramsOn Φ D ≤ 2 * N_g ^ 2 + N_g ∧ obsDim - (2 * N_g ^ 2 + N_g) ≤ predictionsOn Φ D ∧ (2 * N_g ^ 2 + N_g < obsDim → volume (Φ '' D) = 0) := by
  have h := gut_symLead_paramsOn_le ![.antisym, .sym] hInv hΩInv hDiff hD hDΩ
  rw [show N_g + ∑ b : Fin 2, gutChannelRealDim N_g (![GUTChannelParity.antisym, .sym] b) = 2 * N_g ^ 2 + N_g by simp [Fin.sum_univ_two, gutChannelRealDim]; cases N_g with | zero => simp | succ k => simp only [Nat.add_sub_cancel]; ring] at h; exact h

/-! ## 5. Model 4: `SO(10)` `120_H`-Only Antisymmetric Yukawa Massless-Generation No-Go -/

/-- **Odd-Generation Antisymmetric Singularity & Massless-Generation Theorems (`120_H`-only `SO(10)`).** -/
theorem antisym_det_zero_odd {N_g : ℕ} (hOdd : Odd N_g) (Y : AntisymGenMat N_g) : Y.1.det = 0 := by
  have h1 : Y.1.det = (-1 : ℂ) ^ N_g * Y.1.det := by
    calc Y.1.det = Y.1ᵀ.det := (Matrix.det_transpose Y.1).symm
      _ = (-Y.1).det := by rw [Y.2]
      _ = (-1 : ℂ) ^ N_g * Y.1.det := by simp [Matrix.det_neg]
  rw [hOdd.neg_one_pow] at h1; linear_combination h1 / 2
theorem antisym_massless_gen_odd {N_g : ℕ} (hOdd : Odd N_g) (Y : AntisymGenMat N_g) : ∃ v : Fin N_g → ℂ, v ≠ 0 ∧ Y.1.mulVec v = 0 :=
  Matrix.exists_mulVec_eq_zero_iff.mpr (antisym_det_zero_odd hOdd Y)
theorem so10_120H_only_massless_gen_3 (Y : AntisymGenMat 3) : Y.1.det = 0 ∧ ∃ v : Fin 3 → ℂ, v ≠ 0 ∧ Y.1.mulVec v = 0 :=
  ⟨antisym_det_zero_odd ⟨1, rfl⟩ Y, antisym_massless_gen_odd ⟨1, rfl⟩ Y⟩
/-- Even-generation counterexample showing the `Odd N_g` hypothesis is necessary (`N_g = 2`, `det = 1`). -/
theorem antisym_nonsingular_even_2 : ∃ Y : AntisymGenMat 2, Y.1.det = 1 :=
  ⟨⟨!![0, (1 : ℂ); -1, 0], by ext i j; fin_cases i <;> fin_cases j <;> simp⟩, by simp [Matrix.det_fin_two]⟩

/-! ## 6. Master Theorem & Concrete `N_g = 1, 2, 3` Sanity Checks -/

/-- **Master Arbitrary-`N_g` `SO(10)` & `E₆` GUT Yukawa Parameter Compiler Theorem.** -/
theorem so10_e6_yukawa_parameter_compiler_master :
    (∀ N_g, Module.finrank ℝ (SymGenMat N_g) = N_g * (N_g + 1) ∧ Module.finrank ℝ (AntisymGenMat N_g) = N_g * (N_g - 1) ∧
      gutStabilizerDim (gut1SymGenericPoint N_g) = 0 ∧ gutPhysicalParams (gut1SymGenericPoint N_g) = N_g ∧
      gutStabilizerDim (so10_10_120_GenericPoint N_g) = 0 ∧ gutPhysicalParams (so10_10_120_GenericPoint N_g) = N_g ^ 2 ∧
      gutStabilizerDim (gut2SymGenericPoint N_g) = 0 ∧ gutPhysicalParams (gut2SymGenericPoint N_g) = N_g ^ 2 + 2 * N_g ∧
      gutStabilizerDim (so10FullGenericPoint N_g) = 0 ∧ gutPhysicalParams (so10FullGenericPoint N_g) = 2 * N_g ^ 2 + N_g ∧
      gutPhysicalParams (so10FullGenericPoint N_g) - gutPhysicalParams (gut2SymGenericPoint N_g) = N_g * (N_g - 1)) ∧
    (gutPhysicalParams (gut1SymGenericPoint 3) = 3 ∧ gutPhysicalParams (so10_10_120_GenericPoint 3) = 9 ∧
      gutPhysicalParams (gut2SymGenericPoint 3) = 15 ∧ gutPhysicalParams (so10FullGenericPoint 3) = 21 ∧
      gutPhysicalParams (so10FullGenericPoint 3) - gutPhysicalParams (gut2SymGenericPoint 3) = 6 ∧
      18 - gutPhysicalParams (gut2SymGenericPoint 3) = 3) ∧
    (∀ (N_g : ℕ), Odd N_g → ∀ Y : AntisymGenMat N_g, Y.1.det = 0 ∧ ∃ v : Fin N_g → ℂ, v ≠ 0 ∧ Y.1.mulVec v = 0) ∧
    (∃ Y : AntisymGenMat 2, Y.1.det = 1) ∧
    ((∀ ψ χ φ, so10Yukawa10 ψ χ φ = so10Yukawa10 χ ψ φ) ∧
      (∀ {μ ν ρ : Fin 10}, μ ≠ ν → μ ≠ ρ → ν ≠ ρ → ∀ ψ χ, so10Form3Bilin μ ν ρ χ ψ = -so10Form3Bilin μ ν ρ ψ χ) ∧
      (∀ {a b c d e : Fin 10}, List.Pairwise (· ≠ ·) [a, b, c, d, e] → ∀ ψ χ, so10Form5Bilin a b c d e χ ψ = so10Form5Bilin a b c d e ψ χ) ∧
      (∀ u v w : V27, e6Trilinear v u w = e6Trilinear u v w)) ∧
    (∀ N_g obsDim (Φ : GUTYukawaSpace N_g gut2SymChannels → Obs obsDim) (Ω D : Set (GUTYukawaSpace N_g gut2SymChannels)),
      IsGUTFlavorInvariant Φ → IsGUTFlavorInvariantSet Ω → DifferentiableOn ℝ Φ Ω → (∀ Y ∈ D, Y 0 ∈ SymTakagiChart N_g) → D ⊆ Ω →
      paramsOn Φ D ≤ N_g ^ 2 + 2 * N_g ∧ obsDim - (N_g ^ 2 + 2 * N_g) ≤ predictionsOn Φ D) := by
  have h3_1 := (so10_10H_physical_count 3).2.2.2; have h3_2 := (so10_10H_120H_physical_count 3).2.2.2
  have h3_3 := (so10_10H_126H_physical_count 3).2.2.2; have h3_4 := (so10_full_10H_120H_126H_physical_count 3).2.2.2.1
  refine ⟨fun N_g => ?_, ⟨h3_1, h3_2, h3_3, h3_4, by omega, by omega⟩,
    fun _ hOdd Y => ⟨antisym_det_zero_odd hOdd Y, antisym_massless_gen_odd hOdd Y⟩, antisym_nonsingular_even_2,
    ⟨so10Yukawa10_symm, fun h12 h13 h23 => so10Form3Bilin_antisymm h12 h13 h23,
      fun hdist => so10Form5Bilin_symm hdist, fun u v w => (e6Trilinear_symm u v w).1⟩,
    fun _ _ _ _ _ hInv hΩ hDiff hD hDΩ => let h := so10_10H_126H_paramsOn_le hInv hΩ hDiff hD hDΩ; ⟨h.1, h.2.1⟩⟩
  have h1 := so10_10H_physical_count N_g; have h2 := so10_10H_120H_physical_count N_g
  have h3 := so10_10H_126H_physical_count N_g; have h4 := so10_full_10H_120H_126H_physical_count N_g
  exact ⟨finrank_symGenMat N_g, finrank_antisymGenMat N_g, h1.2.2.1, h1.2.2.2, h2.2.2.1, h2.2.2.2,
    h3.2.2.1, h3.2.2.2, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2⟩

/-- Concrete sanity check for `N_g = 1, 2, 3`. -/
example :
    (gutPhysicalParams (gut1SymGenericPoint 1) = 1 ∧ gutPhysicalParams (so10_10_120_GenericPoint 1) = 1 ∧
      gutPhysicalParams (gut2SymGenericPoint 1) = 3 ∧ gutPhysicalParams (so10FullGenericPoint 1) = 3) ∧
    (gutPhysicalParams (gut1SymGenericPoint 2) = 2 ∧ gutPhysicalParams (so10_10_120_GenericPoint 2) = 4 ∧
      gutPhysicalParams (gut2SymGenericPoint 2) = 8 ∧ gutPhysicalParams (so10FullGenericPoint 2) = 10) ∧
    (gutPhysicalParams (gut1SymGenericPoint 3) = 3 ∧ gutPhysicalParams (so10_10_120_GenericPoint 3) = 9 ∧
      gutPhysicalParams (gut2SymGenericPoint 3) = 15 ∧ gutPhysicalParams (so10FullGenericPoint 3) = 21) ∧
    (diagPosSym 3 ∈ SymTakagiChart 3 ∧ (∀ Y : AntisymGenMat 3, Y.1.det = 0) ∧ ∃ Y : AntisymGenMat 2, Y.1.det = 1) :=
  ⟨⟨(so10_10H_physical_count 1).2.2.2, (so10_10H_120H_physical_count 1).2.2.2, (so10_10H_126H_physical_count 1).2.2.2, (so10_full_10H_120H_126H_physical_count 1).2.2.2.1⟩,
   ⟨(so10_10H_physical_count 2).2.2.2, (so10_10H_120H_physical_count 2).2.2.2, (so10_10H_126H_physical_count 2).2.2.2, (so10_full_10H_120H_126H_physical_count 2).2.2.2.1⟩,
   ⟨(so10_10H_physical_count 3).2.2.2, (so10_10H_120H_physical_count 3).2.2.2, (so10_10H_126H_physical_count 3).2.2.2, (so10_full_10H_120H_126H_physical_count 3).2.2.2.1⟩,
   ⟨diagPosSym_mem_takagiChart 3, fun Y => (so10_120H_only_massless_gen_3 Y).1, antisym_nonsingular_even_2⟩⟩

end
end EverythingIsALie.Foundations.Translators