/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import EverythingIsALie.Gauge.Solitons.ThooftTensorsAndBogomolny

/-!
# 3D SU(2) Yang-Mills-Higgs Kinematics, Bogomolny Bound, Bianchi Identity, and EOM

First-principles formalization of the static three-dimensional `SU(2)` Yang-Mills-Higgs
system in the Bogomolny-Prasad-Sommerfield (BPS) limit (`λ = 0`, unit gauge coupling `e = 1`)
on Euclidean space `Fin 3 → ℝ`:

1. 3D Levi-Civita (`eps3`) identities, coordinate partial derivatives `partialDeriv3`,
   and Schwarz symmetry of mixed partials for `C²` fields.
2. Non-Abelian gauge kinematics (`D_i Φ^a = ∂_i Φ^a - ε_{abc} A_i^b Φ^c`,
   `F_{ij}^a = ∂_i A_j^a - ∂_j A_i^a - ε_{abc} A_i^b A_j^c`,
   `B_i^a = (1/2) ε_{ijk} F_{jk}^a`), static YMH energy density, magnetic charge density,
   and static YMH Euler-Lagrange equations.
3. Pointwise and 3D Lebesgue-integral Bogomolny bounds `E ≥ |Q_M|`, exact saturation iff
   `B_i^a = ± D_i Φ^a`, and a strict non-BPS field sanity check.
4. Non-Abelian Bianchi identity `∑_i D_i B_i^a = 0`, covariant commutator identity
   `[D_i, D_j] Ψ^a = -∑_{b,c} ε_{abc} F_{ij}^b Ψ^c`, and proof that any `C²` solution
   of the first-order Bogomolny equation `B_i^a = ± D_i Φ^a` satisfies both second-order
   static Yang-Mills-Higgs Euler-Lagrange equations.
-/

noncomputable section

namespace EverythingIsALie.Gauge.BPSMonopole3D

open scoped BigOperators Topology
open MeasureTheory Real Filter
open EverythingIsALie.Gauge.BPSTInstanton4D (eps3 eps3Int)

/-! ## Section 1: 3D Levi-Civita Identities and Coordinate Calculus -/

lemma eps3_diag1 (a c : Fin 3) : eps3 a a c = 0 := by
  have h : ∀ a c : Fin 3, eps3Int a a c = 0 := by decide
  unfold eps3; rw [h a c, Int.cast_zero]

lemma eps3_diag2 (a b : Fin 3) : eps3 a b a = 0 := by
  have h : ∀ a b : Fin 3, eps3Int a b a = 0 := by decide
  unfold eps3; rw [h a b, Int.cast_zero]

lemma eps3_diag3 (a b : Fin 3) : eps3 a b b = 0 := by
  have h : ∀ a b : Fin 3, eps3Int a b b = 0 := by decide
  unfold eps3; rw [h a b, Int.cast_zero]

lemma eps3_012 : eps3 0 1 2 = 1 := by
  have h : eps3Int 0 1 2 = 1 := by decide
  unfold eps3; rw [h, Int.cast_one]

lemma eps3_120 : eps3 1 2 0 = 1 := by
  have h : eps3Int 1 2 0 = 1 := by decide
  unfold eps3; rw [h, Int.cast_one]

lemma eps3_201 : eps3 2 0 1 = 1 := by
  have h : eps3Int 2 0 1 = 1 := by decide
  unfold eps3; rw [h, Int.cast_one]

lemma eps3_021 : eps3 0 2 1 = -1 := by
  have h : eps3Int 0 2 1 = -1 := by decide
  unfold eps3; rw [h]; norm_num

lemma eps3_210 : eps3 2 1 0 = -1 := by
  have h : eps3Int 2 1 0 = -1 := by decide
  unfold eps3; rw [h]; norm_num

lemma eps3_102 : eps3 1 0 2 = -1 := by
  have h : eps3Int 1 0 2 = -1 := by decide
  unfold eps3; rw [h]; norm_num

attribute [local simp] eps3_diag1 eps3_diag2 eps3_diag3
  eps3_012 eps3_120 eps3_201 eps3_021 eps3_210 eps3_102

lemma fin3_eq_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  fin_cases a <;> simp

/-- Coordinate partial derivative `∂_i f(x)` along the `i`-th axis of `ℝ³`. -/
def partialDeriv3 (i : Fin 3) (f : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  deriv (fun t => f (Function.update x i t)) (x i)

lemma hasDerivAt_update3 (x : Fin 3 → ℝ) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => Function.update x i t) (Pi.single i (1 : ℝ)) (x i) := by
  have heq : (fun t : ℝ => Function.update x i t) =
      fun t : ℝ => x + (t - x i) • (Pi.single i (1 : ℝ) : Fin 3 → ℝ) := by
    funext t j; by_cases h : j = i <;> simp [Function.update, h]
  rw [heq]
  have h1 : HasDerivAt (fun t : ℝ => (t - x i) • (Pi.single i (1 : ℝ) : Fin 3 → ℝ))
      ((1 : ℝ) • (Pi.single i (1 : ℝ) : Fin 3 → ℝ)) (x i) :=
    ((hasDerivAt_id' (x i)).sub_const (x i)).smul_const (Pi.single i (1 : ℝ) : Fin 3 → ℝ)
  simpa using h1.const_add x

lemma partialDeriv3_of_hasFDerivAt {f : (Fin 3 → ℝ) → ℝ}
    {f' : (Fin 3 → ℝ) →L[ℝ] ℝ} {x : Fin 3 → ℝ} (hf : HasFDerivAt f f' x) (i : Fin 3) :
    partialDeriv3 i f x = f' (Pi.single i (1 : ℝ)) := by
  have hf' : HasFDerivAt f f' (Function.update x i (x i)) := by
    simpa [Function.update_eq_self] using hf
  exact (hf'.comp_hasDerivAt (x i) (hasDerivAt_update3 x i)).deriv

lemma partialDeriv3_eq_fderiv {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    partialDeriv3 i f x = fderiv ℝ f x (Pi.single i (1 : ℝ)) :=
  partialDeriv3_of_hasFDerivAt hf.hasFDerivAt i

lemma partialDeriv3_congr_of_eventuallyEq {f g : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (h : f =ᶠ[𝓝 x] g) (i : Fin 3) :
    partialDeriv3 i f x = partialDeriv3 i g x := by
  have hcont : ContinuousAt (fun t : ℝ => Function.update x i t) (x i) :=
    (hasDerivAt_update3 x i).continuousAt
  have hline : (fun t : ℝ => f (Function.update x i t)) =ᶠ[𝓝 (x i)]
      (fun t : ℝ => g (Function.update x i t)) := by
    have hmem : (fun t : ℝ => Function.update x i t) (x i) = x := Function.update_eq_self i x
    exact hcont.eventually (hmem.symm ▸ h)
  exact hline.deriv_eq

lemma partialDeriv3_sub {f g : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    partialDeriv3 i (fun y => f y - g y) x = partialDeriv3 i f x - partialDeriv3 i g x := by
  rw [partialDeriv3_of_hasFDerivAt (hf.hasFDerivAt.fun_sub hg.hasFDerivAt) i,
    partialDeriv3_eq_fderiv hf i, partialDeriv3_eq_fderiv hg i]; rfl

lemma partialDeriv3_const_mul {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (c : ℝ) (hf : DifferentiableAt ℝ f x) (i : Fin 3) :
    partialDeriv3 i (fun y => c * f y) x = c * partialDeriv3 i f x := by
  rw [partialDeriv3_of_hasFDerivAt (hf.hasFDerivAt.const_mul c) i,
    partialDeriv3_eq_fderiv hf i]; simp

lemma partialDeriv3_mul {f g : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 3) :
    partialDeriv3 i (fun y => f y * g y) x =
      partialDeriv3 i f x * g x + f x * partialDeriv3 i g x := by
  rw [partialDeriv3_of_hasFDerivAt (hf.hasFDerivAt.fun_mul hg.hasFDerivAt) i,
    partialDeriv3_eq_fderiv hf i, partialDeriv3_eq_fderiv hg i]
  change (f x • fderiv ℝ g x) (Pi.single i 1) + (g x • fderiv ℝ f x) (Pi.single i 1) = _
  simp only [smul_apply, smul_eq_mul]; ring

lemma partialDeriv3_sum {ι : Type*} (s : Finset ι) {f : ι → (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hf : ∀ k ∈ s, DifferentiableAt ℝ (f k) x) (i : Fin 3) :
    partialDeriv3 i (fun y => ∑ k ∈ s, f k y) x = ∑ k ∈ s, partialDeriv3 i (f k) x := by
  have hF : HasFDerivAt (fun y => ∑ k ∈ s, f k y) (∑ k ∈ s, fderiv ℝ (f k) x) x :=
    HasFDerivAt.fun_sum (fun k hk => (hf k hk).hasFDerivAt)
  rw [partialDeriv3_of_hasFDerivAt hF i, FunLike.coe_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun k hk => (partialDeriv3_eq_fderiv (hf k hk) i).symm

lemma partialDeriv3_differentiableAt_of_contDiffAt {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (j : Fin 3) :
    DifferentiableAt ℝ (partialDeriv3 j f) x := by
  have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y := hf.eventually (by simp)
  have heq : partialDeriv3 j f =ᶠ[𝓝 x] fun y => fderiv ℝ f y (Pi.single j (1 : ℝ)) := by
    filter_upwards [hev] with y hy
    exact partialDeriv3_eq_fderiv (hy.differentiableAt (by norm_num)) j
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hclm : DifferentiableAt ℝ (fun y => fderiv ℝ f y (Pi.single j (1 : ℝ))) x := by
    simpa [Function.comp_def] using
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).hasFDerivAt.comp x
        hfd.hasFDerivAt).differentiableAt
  exact hclm.congr_of_eventuallyEq heq

lemma partialDeriv3_comm_of_contDiffAt {f : (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (i j : Fin 3) :
    partialDeriv3 i (partialDeriv3 j f) x = partialDeriv3 j (partialDeriv3 i f) x := by
  have hstep : ∀ a b : Fin 3,
      partialDeriv3 a (partialDeriv3 b f) x =
        fderiv ℝ (fderiv ℝ f) x (Pi.single a (1 : ℝ)) (Pi.single b (1 : ℝ)) := by
    intro a b
    have hev : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f y := hf.eventually (by simp)
    have heq : partialDeriv3 b f =ᶠ[𝓝 x] fun y => fderiv ℝ f y (Pi.single b (1 : ℝ)) := by
      filter_upwards [hev] with y hy
      exact partialDeriv3_eq_fderiv (hy.differentiableAt (by norm_num)) b
    rw [partialDeriv3_congr_of_eventuallyEq heq a]
    have hfd : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ (Pi.single b (1 : ℝ))).hasFDerivAt.comp x hfd
    exact partialDeriv3_of_hasFDerivAt hcomp a
  rw [hstep i j, hstep j i]
  exact (hf.isSymmSndFDerivAt (by simp)).eq (Pi.single i 1) (Pi.single j 1)

/-! ## Section 2: 3D SU(2) Yang-Mills-Higgs Kinematics -/

/-- Gauge covariant derivative `(D_i Ψ)^a = ∂_i Ψ^a - ∑_{b,c} ε_{abc} A_i^b Ψ^c`
for an adjoint `su(2)` field `Ψ` (unit coupling `e = 1`). -/
def covDeriv (A : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ)
    (i : Fin 3) (Ψ : Fin 3 → (Fin 3 → ℝ) → ℝ) (a : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  partialDeriv3 i (Ψ a) x - ∑ b : Fin 3, ∑ c : Fin 3, eps3 a b c * A i b x * Ψ c x

/-- Non-Abelian `SU(2)` field strength tensor
`F_{ij}^a = ∂_i A_j^a - ∂_j A_i^a - ∑_{b,c} ε_{abc} A_i^b A_j^c`. -/
def fieldStrength (A : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ)
    (i j a : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  partialDeriv3 i (A j a) x - partialDeriv3 j (A i a) x -
    ∑ b : Fin 3, ∑ c : Fin 3, eps3 a b c * A i b x * A j c x

/-- Non-Abelian magnetic field `B_i^a = (1/2) ∑_{j,k} ε_{ijk} F_{jk}^a`. -/
def magField (A : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ)
    (i a : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k * fieldStrength A j k a x

/-- Static Yang-Mills-Higgs energy density in the BPS limit (`λ = 0`):
`ε(x) = (1/2) ∑_{i,a} ((B_i^a(x))² + ((D_i Φ)^a(x))²)`. -/
def ymhEnergyDensity (A : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ)
    (Φ : Fin 3 → (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ a : Fin 3, ((magField A i a x) ^ 2 + (covDeriv A i Φ a x) ^ 2)

/-- Topological magnetic charge density `q_M(x) = ∑_{i,a} B_i^a(x) (D_i Φ)^a(x)`. -/
def magChargeDensity (A : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ)
    (Φ : Fin 3 → (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ a : Fin 3, magField A i a x * covDeriv A i Φ a x

/-- Static Yang-Mills-Higgs covariant Gauss/Ampère equation residual:
`∑_j (D_j F_{ji})^a + ∑_{b,c} ε_{abc} Φ^b (D_i Φ)^c`. -/
def ymhGaussLaw (A : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ)
    (Φ : Fin 3 → (Fin 3 → ℝ) → ℝ) (i a : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  (∑ j : Fin 3, covDeriv A j (fun c y => fieldStrength A j i c y) a x) +
    ∑ b : Fin 3, ∑ c : Fin 3, eps3 a b c * Φ b x * covDeriv A i Φ c x

/-- Static Yang-Mills-Higgs covariant Higgs Laplace equation residual:
`∑_i (D_i (D_i Φ))^a`. -/
def ymhHiggsLaw (A : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ)
    (Φ : Fin 3 → (Fin 3 → ℝ) → ℝ) (a : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, covDeriv A i (covDeriv A i Φ) a x

lemma fieldStrength_skew (A : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ)
    (i j a : Fin 3) (x : Fin 3 → ℝ) :
    fieldStrength A j i a x = -fieldStrength A i j a x := by
  unfold fieldStrength
  rcases fin3_eq_cases a with rfl | rfl | rfl <;> simp [Fin.sum_univ_three] <;> ring

lemma fieldStrength_eq_sum_eps3_magField (A : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ)
    (j k a : Fin 3) (x : Fin 3 → ℝ) :
    fieldStrength A j k a x = ∑ i : Fin 3, eps3 i j k * magField A i a x := by
  unfold magField
  have hsk := fun m n => fieldStrength_skew A m n a x
  rcases fin3_eq_cases j with rfl | rfl | rfl <;> rcases fin3_eq_cases k with rfl | rfl | rfl <;>
    simp [Fin.sum_univ_three] <;>
    linarith [hsk 0 0, hsk 1 1, hsk 2 2, hsk 0 1, hsk 0 2, hsk 1 2]

/-! ## Section 3: Pointwise and 3D Integral Bogomolny Bounds -/

private lemma double_sum_sq_nonneg (G : Fin 3 → Fin 3 → ℝ) :
    0 ≤ ∑ i : Fin 3, ∑ a : Fin 3, (G i a) ^ 2 :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma bogomolny_monopole_sq_identity (B DΦ : Fin 3 → Fin 3 → ℝ) {s : ℝ} (hs : s ^ 2 = 1) :
    (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ a : Fin 3, ((B i a) ^ 2 + (DΦ i a) ^ 2) -
        s * ∑ i : Fin 3, ∑ a : Fin 3, B i a * DΦ i a =
      (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ a : Fin 3, (B i a - s * DΦ i a) ^ 2 := by
  have hexp : ∀ i a : Fin 3,
      (1 / 2 : ℝ) * ((B i a) ^ 2 + (DΦ i a) ^ 2) - s * (B i a * DΦ i a) =
        (1 / 2 : ℝ) * (B i a - s * DΦ i a) ^ 2 := fun i a => by
    calc (1 / 2 : ℝ) * ((B i a) ^ 2 + (DΦ i a) ^ 2) - s * (B i a * DΦ i a)
        = (1 / 2 : ℝ) * ((B i a) ^ 2 - 2 * s * B i a * DΦ i a + 1 * (DΦ i a) ^ 2) := by ring
      _ = (1 / 2 : ℝ) * ((B i a) ^ 2 - 2 * s * B i a * DΦ i a + s ^ 2 * (DΦ i a) ^ 2) := by
          rw [hs]
      _ = (1 / 2 : ℝ) * (B i a - s * DΦ i a) ^ 2 := by ring
  calc (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ a : Fin 3, ((B i a) ^ 2 + (DΦ i a) ^ 2) -
          s * ∑ i : Fin 3, ∑ a : Fin 3, B i a * DΦ i a
      = ∑ i : Fin 3, ∑ a : Fin 3,
          ((1 / 2 : ℝ) * ((B i a) ^ 2 + (DΦ i a) ^ 2) - s * (B i a * DΦ i a)) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    _ = ∑ i : Fin 3, ∑ a : Fin 3, (1 / 2 : ℝ) * (B i a - s * DΦ i a) ^ 2 :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => hexp i a
    _ = (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ a : Fin 3, (B i a - s * DΦ i a) ^ 2 := by
        simp only [← Finset.mul_sum]

/-- Pointwise Bogomolny bound for 3D `SU(2)` Yang-Mills-Higgs fields:
`(1/2) ∑_{i,a} (B_{ia}² + DΦ_{ia}²) - |∑_{i,a} B_{ia} DΦ_{ia}| ≥ 0`, with exact equality
iff `B_{ia} = DΦ_{ia}` for all `i, a` or `B_{ia} = -DΦ_{ia}` for all `i, a`. -/
theorem bogomolny_monopole_pointwise (B DΦ : Fin 3 → Fin 3 → ℝ) :
    0 ≤ (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ a : Fin 3, ((B i a) ^ 2 + (DΦ i a) ^ 2) -
          |∑ i : Fin 3, ∑ a : Fin 3, B i a * DΦ i a| ∧
    ((1 / 2 : ℝ) * ∑ i : Fin 3, ∑ a : Fin 3, ((B i a) ^ 2 + (DΦ i a) ^ 2) =
          |∑ i : Fin 3, ∑ a : Fin 3, B i a * DΦ i a| ↔
      (∀ i a, B i a = DΦ i a) ∨ (∀ i a, B i a = -DΦ i a)) := by
  have hzero : ∀ s : ℝ,
      (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ a : Fin 3, (B i a - s * DΦ i a) ^ 2 = 0 ↔
        ∀ i a, B i a = s * DΦ i a := by
    intro s; constructor
    · intro h i a
      have hsum : ∑ i : Fin 3, ∑ a : Fin 3, (B i a - s * DΦ i a) ^ 2 = 0 := by linarith
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        Finset.sum_nonneg fun a _ => sq_nonneg _).mp hsum i (Finset.mem_univ i)
      have ha := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => sq_nonneg _).mp hi a (Finset.mem_univ a)
      linarith [sq_eq_zero_iff.mp ha]
    · intro h
      have hz : ∀ i a, (B i a - s * DΦ i a) ^ 2 = 0 := fun i a => by
        rw [h i a, sub_self, zero_pow two_ne_zero]
      simp [hz]
  have hpos : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ a : Fin 3, ((B i a) ^ 2 + (DΦ i a) ^ 2) -
      ∑ i : Fin 3, ∑ a : Fin 3, B i a * DΦ i a := by
    have h := bogomolny_monopole_sq_identity B DΦ (s := 1) (by norm_num)
    rw [one_mul] at h; rw [h]
    exact mul_nonneg (by norm_num) (double_sum_sq_nonneg _)
  have hneg : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ a : Fin 3, ((B i a) ^ 2 + (DΦ i a) ^ 2) +
      ∑ i : Fin 3, ∑ a : Fin 3, B i a * DΦ i a := by
    have h := bogomolny_monopole_sq_identity B DΦ (s := -1) (by norm_num)
    have h' : (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ a : Fin 3, ((B i a) ^ 2 + (DΦ i a) ^ 2) +
        ∑ i : Fin 3, ∑ a : Fin 3, B i a * DΦ i a =
        (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ a : Fin 3, (B i a - (-1) * DΦ i a) ^ 2 := by linarith
    rw [h']; exact mul_nonneg (by norm_num) (double_sum_sq_nonneg _)
  refine ⟨?_, ?_⟩
  · rcases le_or_gt 0 (∑ i : Fin 3, ∑ a : Fin 3, B i a * DΦ i a) with hQ | hQ
    · rw [abs_of_nonneg hQ]; exact hpos
    · rw [abs_of_neg hQ]; linarith
  · constructor
    · intro heq
      rcases le_or_gt 0 (∑ i : Fin 3, ∑ a : Fin 3, B i a * DΦ i a) with hQ | hQ
      · left; rw [abs_of_nonneg hQ] at heq
        have h0 := bogomolny_monopole_sq_identity B DΦ (s := 1) (by norm_num)
        intro i a; simpa using (hzero 1).mp (by linarith) i a
      · right; rw [abs_of_neg hQ] at heq
        have h0 := bogomolny_monopole_sq_identity B DΦ (s := -1) (by norm_num)
        intro i a; simpa using (hzero (-1)).mp (by linarith) i a
    · rintro (hb | hb)
      · have hQ : 0 ≤ ∑ i : Fin 3, ∑ a : Fin 3, B i a * DΦ i a := by
          simp_rw [hb, ← sq]; exact double_sum_sq_nonneg DΦ
        rw [abs_of_nonneg hQ]
        have h0 := bogomolny_monopole_sq_identity B DΦ (s := 1) (by norm_num)
        have h1 := (hzero 1).mpr (fun i a => by rw [one_mul, hb i a])
        linarith
      · have hQ : ∑ i : Fin 3, ∑ a : Fin 3, B i a * DΦ i a ≤ 0 := by
          have hsq : ∑ i : Fin 3, ∑ a : Fin 3, B i a * DΦ i a =
              -(∑ i : Fin 3, ∑ a : Fin 3, (DΦ i a) ^ 2) := by
            simp_rw [hb, neg_mul, Finset.sum_neg_distrib, ← sq]
          rw [hsq]; exact neg_nonpos.mpr (double_sum_sq_nonneg DΦ)
        rw [abs_of_nonpos hQ]
        have h0 := bogomolny_monopole_sq_identity B DΦ (s := -1) (by norm_num)
        have h1 := (hzero (-1)).mpr (fun i a => by rw [hb i a]; ring)
        linarith

/-- 3D Lebesgue-integral Bogomolny bound `|Q_M| ≤ E` for any integrable 3D `SU(2)`
Yang-Mills-Higgs field configuration `(A, Φ)`. -/
theorem bogomolny_monopole_integral
    (A : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ) (Φ : Fin 3 → (Fin 3 → ℝ) → ℝ)
    (hE : Integrable (ymhEnergyDensity A Φ))
    (hQ : Integrable (magChargeDensity A Φ)) :
    |∫ x : Fin 3 → ℝ, magChargeDensity A Φ x| ≤ ∫ x : Fin 3 → ℝ, ymhEnergyDensity A Φ x := by
  have hle1 : ∫ x : Fin 3 → ℝ, magChargeDensity A Φ x ≤
      ∫ x : Fin 3 → ℝ, ymhEnergyDensity A Φ x := by
    refine integral_mono hQ hE fun x => ?_
    have hpt := (bogomolny_monopole_pointwise (fun i a => magField A i a x)
      (fun i a => covDeriv A i Φ a x)).1
    have habs := le_abs_self (magChargeDensity A Φ x)
    unfold ymhEnergyDensity magChargeDensity at *; linarith
  have hle2 : -(∫ x : Fin 3 → ℝ, magChargeDensity A Φ x) ≤
      ∫ x : Fin 3 → ℝ, ymhEnergyDensity A Φ x := by
    rw [← integral_neg]
    refine integral_mono hQ.neg hE fun x => ?_
    have hpt := (bogomolny_monopole_pointwise (fun i a => magField A i a x)
      (fun i a => covDeriv A i Φ a x)).1
    have habs := neg_le_abs (magChargeDensity A Φ x)
    unfold ymhEnergyDensity magChargeDensity at *; linarith
  exact abs_le.mpr ⟨by linarith, hle1⟩

/-- Sanity check: an explicit non-BPS configuration with nonzero orthogonal magnetic field
(`B_2^0 = 1`) and Higgs gradient (`D_0 Φ^0 = 1`) strictly exceeds the Bogomolny bound
(`ε = 1 > 0 = |q_M|`). -/
theorem bogomolny_monopole_strict_nonbps_sanity (x : Fin 3 → ℝ) :
    let A : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ :=
      fun i a y => if i = 1 ∧ a = 0 then y 0 else 0
    let Φ : Fin 3 → (Fin 3 → ℝ) → ℝ :=
      fun a y => if a = 0 then y 0 else 0
    |magChargeDensity A Φ x| < ymhEnergyDensity A Φ x := by
  intro A Φ
  have hp0 : ∀ i : Fin 3, partialDeriv3 i (fun y : Fin 3 → ℝ => y 0) x =
      if i = 0 then 1 else 0 := fun i => by
    have hclm := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (0 : Fin 3)).hasFDerivAt
      (x := x)
    change partialDeriv3 i (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0) x = _
    rw [partialDeriv3_of_hasFDerivAt hclm i]
    simp [Pi.single_apply, eq_comm]
  have hpconst : ∀ i : Fin 3, partialDeriv3 i (fun _ : Fin 3 → ℝ => (0 : ℝ)) x = 0 := fun i => by
    rw [partialDeriv3_of_hasFDerivAt (hasFDerivAt_const (0 : ℝ) x) i]; simp
  have hDΦ : ∀ i a : Fin 3, covDeriv A i Φ a x = if i = 0 ∧ a = 0 then 1 else 0 := by
    intro i a; unfold covDeriv
    rcases fin3_eq_cases i with rfl | rfl | rfl <;> rcases fin3_eq_cases a with rfl | rfl | rfl <;>
      simp [A, Φ, hp0, hpconst]
  have hF : ∀ j k a : Fin 3, fieldStrength A j k a x =
      if a = 0 then (if j = 0 ∧ k = 1 then 1 else if j = 1 ∧ k = 0 then -1 else 0) else 0 := by
    intro j k a; unfold fieldStrength
    rcases fin3_eq_cases j with rfl | rfl | rfl <;>
      rcases fin3_eq_cases k with rfl | rfl | rfl <;>
      rcases fin3_eq_cases a with rfl | rfl | rfl <;>
      simp [A, hp0, hpconst]
  have hB : ∀ i a : Fin 3, magField A i a x = if i = 2 ∧ a = 0 then 1 else 0 := by
    intro i a; unfold magField; simp_rw [hF]
    rcases fin3_eq_cases i with rfl | rfl | rfl <;> rcases fin3_eq_cases a with rfl | rfl | rfl <;>
      (simp [Fin.sum_univ_three]; try norm_num)
  have hQ : magChargeDensity A Φ x = 0 := by
    unfold magChargeDensity; simp_rw [hB, hDΦ]; simp [Fin.sum_univ_three]
  have hE : ymhEnergyDensity A Φ x = 1 := by
    unfold ymhEnergyDensity; simp_rw [hB, hDΦ]; simp [Fin.sum_univ_three]; norm_num
  rw [hQ, hE, abs_zero]; norm_num

/-! ## Section 4: Bianchi Identity, Covariant Commutator, and Bogomolny ⇒ YMH EOM -/

private lemma partialDeriv3_covDeriv_comm {A : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ}
    {Ψ : Fin 3 → (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hA : ∀ k c, DifferentiableAt ℝ (A k c) x)
    (hΨ : ∀ c, DifferentiableAt ℝ (Ψ c) x) (i j a : Fin 3) :
    partialDeriv3 i (fun y => ∑ b : Fin 3, ∑ c : Fin 3, eps3 a b c * A j b y * Ψ c y) x =
      ∑ b : Fin 3, ∑ c : Fin 3, eps3 a b c *
        (partialDeriv3 i (A j b) x * Ψ c x + A j b x * partialDeriv3 i (Ψ c) x) := by
  have hterm : ∀ b c : Fin 3,
      DifferentiableAt ℝ (fun y => eps3 a b c * A j b y * Ψ c y) x := fun b c =>
    ((hA j b).const_mul (eps3 a b c)).mul (hΨ c)
  rw [partialDeriv3_sum _ (fun b _ => DifferentiableAt.fun_sum fun c _ => hterm b c) i]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [partialDeriv3_sum _ (fun c _ => hterm b c) i]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h1 : (fun y => eps3 a b c * A j b y * Ψ c y) =
      fun y => eps3 a b c * (A j b y * Ψ c y) := funext fun y => by ring
  rw [h1, partialDeriv3_const_mul _ ((hA j b).fun_mul (hΨ c)) i,
    partialDeriv3_mul (hA j b) (hΨ c) i]

/-- Non-Abelian covariant derivative commutator identity:
`([D_i, D_j] Ψ)^a = -∑_{b,c} ε_{abc} F_{ij}^b Ψ^c` for any `C²` adjoint field `Ψ`
and differentiable gauge potential `A`. -/
theorem covDeriv_commutator {A : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ}
    {Ψ : Fin 3 → (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hA : ∀ k c, DifferentiableAt ℝ (A k c) x)
    (hΨ : ∀ c, ContDiffAt ℝ 2 (Ψ c) x) (i j a : Fin 3) :
    covDeriv A i (covDeriv A j Ψ) a x - covDeriv A j (covDeriv A i Ψ) a x =
      -∑ b : Fin 3, ∑ c : Fin 3, eps3 a b c * fieldStrength A i j b x * Ψ c x := by
  have hΨd : ∀ c, DifferentiableAt ℝ (Ψ c) x := fun c => (hΨ c).differentiableAt (by norm_num)
  have hD : ∀ p q : Fin 3,
      covDeriv A p (covDeriv A q Ψ) a x =
        partialDeriv3 p (partialDeriv3 q (Ψ a)) x -
        ∑ b : Fin 3, ∑ c : Fin 3, eps3 a b c *
          (partialDeriv3 p (A q b) x * Ψ c x + A q b x * partialDeriv3 p (Ψ c) x) -
        ∑ d : Fin 3, ∑ e : Fin 3, eps3 a d e * A p d x *
          (partialDeriv3 q (Ψ e) x -
            ∑ b : Fin 3, ∑ c : Fin 3, eps3 e b c * A q b x * Ψ c x) := by
    intro p q; unfold covDeriv
    have hdiff_c : DifferentiableAt ℝ
        (fun y => ∑ b : Fin 3, ∑ c : Fin 3, eps3 a b c * A q b y * Ψ c y) x :=
      DifferentiableAt.fun_sum fun b _ => DifferentiableAt.fun_sum fun c _ =>
        ((hA q b).const_mul _).mul (hΨd c)
    rw [partialDeriv3_sub (partialDeriv3_differentiableAt_of_contDiffAt (hΨ a) q) hdiff_c p,
      partialDeriv3_covDeriv_comm hA hΨd p q a]
  rw [hD i j, hD j i, partialDeriv3_comm_of_contDiffAt (hΨ a) i j]
  unfold fieldStrength
  rcases fin3_eq_cases a with rfl | rfl | rfl <;> simp [Fin.sum_univ_three] <;> ring

/-- Non-Abelian Bianchi identity in 3D: `∑_i (D_i B_i)^a = 0` identically for any `C²`
`SU(2)` gauge potential `A`. -/
theorem bianchi_identity_3d {A : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ}
    (hA : ∀ i a, ContDiffAt ℝ 2 (A i a) x) (a : Fin 3) :
    ∑ i : Fin 3, covDeriv A i (fun c y => magField A i c y) a x = 0 := by
  have hAd : ∀ k c, DifferentiableAt ℝ (A k c) x := fun k c => (hA k c).differentiableAt (by norm_num)
  have hFd : ∀ j k c, DifferentiableAt ℝ (fieldStrength A j k c) x := fun j k c =>
    ((partialDeriv3_differentiableAt_of_contDiffAt (hA k c) j).sub
      (partialDeriv3_differentiableAt_of_contDiffAt (hA j c) k)).sub
      (DifferentiableAt.fun_sum fun b _ => DifferentiableAt.fun_sum fun d _ =>
        ((hAd j b).const_mul _).mul (hAd k d))
  have hDF : ∀ i j k : Fin 3,
      partialDeriv3 i (fieldStrength A j k a) x =
        partialDeriv3 i (partialDeriv3 j (A k a)) x -
        partialDeriv3 i (partialDeriv3 k (A j a)) x -
        ∑ b : Fin 3, ∑ c : Fin 3, eps3 a b c *
          (partialDeriv3 i (A j b) x * A k c x + A j b x * partialDeriv3 i (A k c) x) := by
    intro i j k; unfold fieldStrength
    rw [partialDeriv3_sub ((partialDeriv3_differentiableAt_of_contDiffAt (hA k a) j).fun_sub
        (partialDeriv3_differentiableAt_of_contDiffAt (hA j a) k))
        (DifferentiableAt.fun_sum fun b _ => DifferentiableAt.fun_sum fun c _ =>
          ((hAd j b).const_mul _).fun_mul (hAd k c)) i,
      partialDeriv3_sub (partialDeriv3_differentiableAt_of_contDiffAt (hA k a) j)
        (partialDeriv3_differentiableAt_of_contDiffAt (hA j a) k) i,
      partialDeriv3_covDeriv_comm hAd (hAd k) i j a]
  have hDmag : ∀ i : Fin 3,
      covDeriv A i (fun c y => magField A i c y) a x =
        (1 / 2 : ℝ) * (∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k * partialDeriv3 i (fieldStrength A j k a) x) -
        ∑ b : Fin 3, ∑ c : Fin 3, eps3 a b c * A i b x *
          ((1 / 2 : ℝ) * ∑ j : Fin 3, ∑ k : Fin 3, eps3 i j k * fieldStrength A j k c x) := by
    intro i; unfold covDeriv magField
    rw [partialDeriv3_const_mul _
      (DifferentiableAt.fun_sum fun j _ => DifferentiableAt.fun_sum fun k _ =>
        (hFd j k a).const_mul _) i,
      partialDeriv3_sum _ (fun j _ => DifferentiableAt.fun_sum fun k _ =>
        (hFd j k a).const_mul _) i]
    congr 2; refine Finset.sum_congr rfl fun j _ => ?_
    rw [partialDeriv3_sum _ (fun k _ => (hFd j k a).const_mul _) i]
    exact Finset.sum_congr rfl fun k _ => partialDeriv3_const_mul _ (hFd j k a) i
  simp_rw [hDmag, hDF]
  unfold fieldStrength
  have h10 : ∀ k c, partialDeriv3 1 (partialDeriv3 0 (A k c)) x =
      partialDeriv3 0 (partialDeriv3 1 (A k c)) x :=
    fun k c => partialDeriv3_comm_of_contDiffAt (hA k c) 1 0
  have h20 : ∀ k c, partialDeriv3 2 (partialDeriv3 0 (A k c)) x =
      partialDeriv3 0 (partialDeriv3 2 (A k c)) x :=
    fun k c => partialDeriv3_comm_of_contDiffAt (hA k c) 2 0
  have h21 : ∀ k c, partialDeriv3 2 (partialDeriv3 1 (A k c)) x =
      partialDeriv3 1 (partialDeriv3 2 (A k c)) x :=
    fun k c => partialDeriv3_comm_of_contDiffAt (hA k c) 2 1
  rcases fin3_eq_cases a with rfl | rfl | rfl <;>
    simp [Fin.sum_univ_three, h10, h20, h21] <;> ring

/-- Any `C²` configuration `(A, Φ)` satisfying the first-order Bogomolny equation
`B_i^a = s * (D_i Φ)^a` (`s² = 1`) on a neighborhood of `x` satisfies both second-order
static Yang-Mills-Higgs Euler-Lagrange equations at `x`. -/
theorem bogomolny_implies_ymh_eom {A : Fin 3 → Fin 3 → (Fin 3 → ℝ) → ℝ}
    {Φ : Fin 3 → (Fin 3 → ℝ) → ℝ} {x : Fin 3 → ℝ} {s : ℝ}
    (hs : s ^ 2 = 1)
    (hA : ∀ i a, ContDiffAt ℝ 2 (A i a) x)
    (hΦ : ∀ a, ContDiffAt ℝ 2 (Φ a) x)
    (hbog : ∀ᶠ y in 𝓝 x, ∀ i a, magField A i a y = s * covDeriv A i Φ a y) :
    (∀ i a, ymhGaussLaw A Φ i a x = 0) ∧ (∀ a, ymhHiggsLaw A Φ a x = 0) := by
  have hAd : ∀ k c, DifferentiableAt ℝ (A k c) x := fun k c => (hA k c).differentiableAt (by norm_num)
  have hΦd : ∀ c, DifferentiableAt ℝ (Φ c) x := fun c => (hΦ c).differentiableAt (by norm_num)
  have hDΦd : ∀ k c, DifferentiableAt ℝ (covDeriv A k Φ c) x := fun k c =>
    (partialDeriv3_differentiableAt_of_contDiffAt (hΦ c) k).sub
      (DifferentiableAt.fun_sum fun b _ => DifferentiableAt.fun_sum fun d _ =>
        ((hAd k b).const_mul _).mul (hΦd d))
  have hFd : ∀ j k c, DifferentiableAt ℝ (fieldStrength A j k c) x := fun j k c =>
    ((partialDeriv3_differentiableAt_of_contDiffAt (hA k c) j).sub
      (partialDeriv3_differentiableAt_of_contDiffAt (hA j c) k)).sub
      (DifferentiableAt.fun_sum fun b _ => DifferentiableAt.fun_sum fun d _ =>
        ((hAd j b).const_mul _).mul (hAd k d))
  have hmagd : ∀ i c, DifferentiableAt ℝ (magField A i c) x := fun i c =>
    (DifferentiableAt.fun_sum fun j _ => DifferentiableAt.fun_sum fun k _ =>
      (hFd j k c).const_mul _).const_mul _
  have hbog_x : ∀ i a, magField A i a x = s * covDeriv A i Φ a x := hbog.self_of_nhds
  constructor
  · intro i a
    have hF_eq : ∀ j c,
        (fun y => fieldStrength A j i c y) =ᶠ[𝓝 x]
          fun y => s * ∑ k : Fin 3, eps3 k j i * covDeriv A k Φ c y := by
      intro j c; filter_upwards [hbog] with y hy
      rw [fieldStrength_eq_sum_eps3_magField A j i c y, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [hy k c]; ring
    have hcovF : ∀ j : Fin 3,
        covDeriv A j (fun c y => fieldStrength A j i c y) a x =
          s * ∑ k : Fin 3, eps3 k j i * covDeriv A j (covDeriv A k Φ) a x := by
      intro j
      change partialDeriv3 j (fun y => fieldStrength A j i a y) x -
          ∑ b : Fin 3, ∑ c : Fin 3, eps3 a b c * A j b x * fieldStrength A j i c x =
        s * ∑ k : Fin 3, eps3 k j i *
          (partialDeriv3 j (covDeriv A k Φ a) x -
            ∑ b : Fin 3, ∑ c : Fin 3, eps3 a b c * A j b x * covDeriv A k Φ c x)
      rw [partialDeriv3_congr_of_eventuallyEq (hF_eq j a) j,
        partialDeriv3_const_mul s (DifferentiableAt.fun_sum fun k _ => (hDΦd k a).const_mul _) j,
        partialDeriv3_sum _ (fun k _ => (hDΦd k a).const_mul _) j]
      simp_rw [fun k => partialDeriv3_const_mul (eps3 k j i) (hDΦd k a) j,
        fun c => (hF_eq j c).self_of_nhds]
      rcases fin3_eq_cases a with rfl | rfl | rfl <;>
        rcases fin3_eq_cases i with rfl | rfl | rfl <;>
        rcases fin3_eq_cases j with rfl | rfl | rfl <;>
        simp [Fin.sum_univ_three] <;> ring
    unfold ymhGaussLaw
    simp_rw [hcovF]
    have hcomm := fun j k => covDeriv_commutator hAd hΦ j k a
    have hF_from_B : ∀ b : Fin 3,
        (fieldStrength A 1 2 b x = s * covDeriv A 0 Φ b x) ∧
        (fieldStrength A 2 0 b x = s * covDeriv A 1 Φ b x) ∧
        (fieldStrength A 0 1 b x = s * covDeriv A 2 Φ b x) := by
      intro b
      have h0 := hbog_x 0 b; have h1 := hbog_x 1 b; have h2 := hbog_x 2 b
      unfold magField at h0 h1 h2
      simp [Fin.sum_univ_three] at h0 h1 h2
      refine ⟨?_, ?_, ?_⟩
      · linarith [fieldStrength_skew A 1 2 b x]
      · linarith [fieldStrength_skew A 0 2 b x]
      · linarith [fieldStrength_skew A 0 1 b x]
    rcases sq_eq_one_iff.mp hs with rfl | rfl <;>
      rcases fin3_eq_cases i with rfl | rfl | rfl <;>
      rcases fin3_eq_cases a with rfl | rfl | rfl <;>
      (simp [Fin.sum_univ_three] at hcomm ⊢
       have h01 := hcomm 0 1; have h02 := hcomm 2 0; have h12 := hcomm 1 2
       simp only [(hF_from_B 0).1, (hF_from_B 0).2.1, (hF_from_B 0).2.2,
         (hF_from_B 1).1, (hF_from_B 1).2.1, (hF_from_B 1).2.2,
         (hF_from_B 2).1, (hF_from_B 2).2.1, (hF_from_B 2).2.2] at h01 h02 h12
       linarith)
  · intro a
    unfold ymhHiggsLaw
    have hD_eq : ∀ i c, covDeriv A i Φ c =ᶠ[𝓝 x] fun y => s * magField A i c y := by
      intro i c; filter_upwards [hbog] with y hy
      calc covDeriv A i Φ c y = s ^ 2 * covDeriv A i Φ c y := by rw [hs, one_mul]
        _ = s * (s * covDeriv A i Φ c y) := by ring
        _ = s * magField A i c y := by rw [hy i c]
    have hstep : ∀ i : Fin 3,
        covDeriv A i (covDeriv A i Φ) a x =
          s * covDeriv A i (fun c y => magField A i c y) a x := by
      intro i
      change partialDeriv3 i (covDeriv A i Φ a) x -
          ∑ b : Fin 3, ∑ c : Fin 3, eps3 a b c * A i b x * covDeriv A i Φ c x =
        s * (partialDeriv3 i (magField A i a) x -
          ∑ b : Fin 3, ∑ c : Fin 3, eps3 a b c * A i b x * magField A i c x)
      rw [partialDeriv3_congr_of_eventuallyEq (hD_eq i a) i,
        partialDeriv3_const_mul s (hmagd i a) i]
      simp_rw [fun c => (hD_eq i c).self_of_nhds]
      rcases fin3_eq_cases a with rfl | rfl | rfl <;> simp [Fin.sum_univ_three] <;> ring
    simp_rw [hstep, ← Finset.mul_sum, bianchi_identity_3d hA a, mul_zero]

end EverythingIsALie.Gauge.BPSMonopole3D
