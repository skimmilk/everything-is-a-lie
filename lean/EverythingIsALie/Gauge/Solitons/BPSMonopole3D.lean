/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import EverythingIsALie.Gauge.Solitons.BPSMonopoleBogomolny
import EverythingIsALie.Gauge.Solitons.BPSMonopoleRadial

/-!
# Exact 3D SU(2) Prasad-Sommerfield BPS Magnetic Monopole and Anti-Monopole

First-principles analytic formalization of the 3D `SU(2)` Prasad-Sommerfield BPS magnetic
monopole and anti-monopole on Euclidean space `Fin 3 → ℝ` for every Higgs VEV `v > 0`:

1. 3D hedgehog Prasad-Sommerfield BPS monopole `(bpsA v, bpsPhi v)` and anti-monopole
   `(bpsA v, bpsAntiPhi v)`: exact Fréchet derivatives (`HasFDerivAt`), closed-form
   covariant derivative `D_i Φ^a` and non-Abelian magnetic field `B_i^a`, exact Bogomolny
   equations `B_i^a = ± D_i Φ^a`, and exact second-order static Yang-Mills-Higgs EOM
   for all `v > 0` and all `x ≠ 0`.
2. Exact radial energy density on `ℝ³ \ {0}`, integrability on `ℝ³`, and exact 3D Lebesgue
   integrals `E = 4 π v` and `Q_M = ± 4 π v`, saturating the 3D integral Bogomolny bound
   for every Higgs VEV `v > 0`.
-/

noncomputable section

namespace EverythingIsALie.Gauge.BPSMonopole3D

open scoped BigOperators Topology
open MeasureTheory Real Filter Set
open EverythingIsALie.Gauge.BPSTInstanton4D (eps3)

attribute [local simp] eps3_diag1 eps3_diag2 eps3_diag3
  eps3_012 eps3_120 eps3_201 eps3_021 eps3_210 eps3_102

/-! ## Section 1: 3D Hedgehog BPS Monopole, Fréchet Derivatives, Bogomolny, and YMH EOM -/

/-- Squared Euclidean radius `r²(x) = ∑_{i : Fin 3} x_i²`. -/
def r3sq (x : Fin 3 → ℝ) : ℝ := ∑ i : Fin 3, (x i) ^ 2

/-- Euclidean radius `r(x) = √(r²(x))`. -/
def r3 (x : Fin 3 → ℝ) : ℝ := Real.sqrt (r3sq x)

lemma r3sq_nonneg (x : Fin 3 → ℝ) : 0 ≤ r3sq x := Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma r3sq_pos_of_ne_zero {x : Fin 3 → ℝ} (hx : x ≠ 0) : 0 < r3sq x := by
  by_contra h
  push Not at h
  have h0 : r3sq x = 0 := le_antisymm h (r3sq_nonneg x)
  apply hx; funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (x j)).mp h0 i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp hi

lemma r3_pos_of_ne_zero {x : Fin 3 → ℝ} (hx : x ≠ 0) : 0 < r3 x :=
  Real.sqrt_pos.mpr (r3sq_pos_of_ne_zero hx)

lemma r3_sq (x : Fin 3 → ℝ) : (r3 x) ^ 2 = r3sq x := Real.sq_sqrt (r3sq_nonneg x)

/-- Prasad-Sommerfield BPS monopole adjoint Higgs field `Φ^a(x) = (H_v(r) / r²) x^a`. -/
def bpsPhi (v : ℝ) (a : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  (psH v (r3 x) / r3sq x) * x a

/-- Prasad-Sommerfield BPS anti-monopole adjoint Higgs field `Φ̄^a(x) = -Φ^a(x)`. -/
def bpsAntiPhi (v : ℝ) (a : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  -bpsPhi v a x

/-- Prasad-Sommerfield BPS monopole gauge potential
`A_i^a(x) = (∑_j ε_{aji} x_j) (1 - K_v(r)) / r²`. -/
def bpsA (v : ℝ) (i a : Fin 3) (x : Fin 3 → ℝ) : ℝ :=
  (∑ j : Fin 3, eps3 a j i * x j) * (1 - psK v (r3 x)) / r3sq x

/-- Squared Higgs norm `‖Φ(x)‖² = (H_v(r) / r)²` for every `x ≠ 0`. -/
theorem bpsPhi_norm_sq (v : ℝ) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    ∑ a : Fin 3, (bpsPhi v a x) ^ 2 = (psH v (r3 x) / r3 x) ^ 2 := by
  have hr : r3 x ≠ 0 := (r3_pos_of_ne_zero hx).ne'
  have hsq : r3sq x = (r3 x) ^ 2 := (r3_sq x).symm
  unfold bpsPhi
  have hfac : ∑ a : Fin 3, ((psH v (r3 x) / r3sq x) * x a) ^ 2 =
      (psH v (r3 x) / r3sq x) ^ 2 * r3sq x := by
    unfold r3sq; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [hfac, hsq]; field_simp [hr]

private abbrev coordProj3 (i : Fin 3) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) i

private lemma hasFDerivAt_r3sq (x : Fin 3 → ℝ) :
    HasFDerivAt r3sq (∑ l : Fin 3, (2 * x l) • coordProj3 l) x := by
  have hterm : ∀ l : Fin 3,
      HasFDerivAt (fun y : Fin 3 → ℝ => (y l) ^ 2) ((2 * x l) • coordProj3 l) x := fun l => by
    simpa [pow_one, two_mul, add_smul] using (coordProj3 l).hasFDerivAt.pow 2
  exact HasFDerivAt.fun_sum (u := Finset.univ) (fun l _ => hterm l)

private lemma hasFDerivAt_r3 {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    HasFDerivAt r3 ((1 / (2 * r3 x)) • ∑ l : Fin 3, (2 * x l) • coordProj3 l) x := by
  have hsq := Real.hasDerivAt_sqrt (r3sq_pos_of_ne_zero hx).ne'
  unfold r3
  simpa [one_div, Function.comp_def] using hsq.comp_hasFDerivAt x (hasFDerivAt_r3sq x)

private lemma hasFDerivAt_radial_comp {f : ℝ → ℝ} {f' : ℝ} {x : Fin 3 → ℝ} (hx : x ≠ 0)
    (hf : HasDerivAt f f' (r3 x)) :
    HasFDerivAt (fun y => f (r3 y))
      ((f' / (2 * r3 x)) • ∑ l : Fin 3, (2 * x l) • coordProj3 l) x := by
  simpa [smul_smul, div_eq_mul_inv, mul_comm, Function.comp_def] using
    hf.comp_hasFDerivAt x (hasFDerivAt_r3 hx)

private lemma partialDeriv3_radial_comp {f : ℝ → ℝ} {f' : ℝ} {x : Fin 3 → ℝ} (hx : x ≠ 0)
    (hf : HasDerivAt f f' (r3 x)) (i : Fin 3) :
    partialDeriv3 i (fun y => f (r3 y)) x = (f' / r3 x) * x i := by
  have hr : r3 x ≠ 0 := (r3_pos_of_ne_zero hx).ne'
  rw [partialDeriv3_of_hasFDerivAt (hasFDerivAt_radial_comp hx hf) i]
  simp [coordProj3, Pi.single_apply]
  field_simp [hr]

private lemma hasDerivAt_psH_div_sq {v r : ℝ} (hv : 0 < v) (hr : 0 < r) :
    HasDerivAt (fun t => psH v t / t ^ 2) ((1 - (psK v r) ^ 2 - psH v r) / r ^ 3) r := by
  have h := (hasDerivAt_psH hv hr).fun_div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr.ne')
  refine h.congr_deriv ?_
  field_simp [hr.ne']; ring

private lemma hasDerivAt_one_sub_psK_div_sq {v r : ℝ} (hv : 0 < v) (hr : 0 < r) :
    HasDerivAt (fun t => (1 - psK v t) / t ^ 2)
      ((psK v r * psH v r - 2 * (1 - psK v r)) / r ^ 3) r := by
  have h := ((hasDerivAt_psK hv hr).const_sub 1).fun_div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr.ne')
  refine h.congr_deriv ?_
  field_simp [hr.ne']; ring

/-- Exact closed-form partial derivative `∂_i Φ^a(x)` of the BPS monopole Higgs field. -/
theorem partialDeriv3_bpsPhi {v : ℝ} (hv : 0 < v) (i a : Fin 3) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    partialDeriv3 i (bpsPhi v a) x =
      (psH v (r3 x) / (r3 x) ^ 2) * (if i = a then 1 else 0) +
        ((1 - (psK v (r3 x)) ^ 2 - psH v (r3 x)) / (r3 x) ^ 4) * (x i * x a) := by
  have hr : 0 < r3 x := r3_pos_of_ne_zero hx
  have hfun : bpsPhi v a = fun y => (psH v (r3 y) / (r3 y) ^ 2) * coordProj3 a y := by
    funext y; simp [bpsPhi, r3_sq, coordProj3]
  rw [hfun]
  have hrad := hasFDerivAt_radial_comp hx (hasDerivAt_psH_div_sq hv hr)
  rw [partialDeriv3_mul hrad.differentiableAt (coordProj3 a).differentiableAt i,
    partialDeriv3_radial_comp hx (hasDerivAt_psH_div_sq hv hr) i]
  have hxa : partialDeriv3 i (coordProj3 a) x = if i = a then 1 else 0 := by
    rw [partialDeriv3_of_hasFDerivAt (coordProj3 a).hasFDerivAt i]
    simp [coordProj3, Pi.single_apply, eq_comm]
  rw [hxa]; simp only [coordProj3, ContinuousLinearMap.proj_apply]; field_simp [hr.ne']; ring

/-- Exact closed-form partial derivative `∂_i A_j^a(x)` of the BPS monopole gauge potential. -/
theorem partialDeriv3_bpsA {v : ℝ} (hv : 0 < v) (i j a : Fin 3) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    partialDeriv3 i (bpsA v j a) x =
      eps3 a i j * ((1 - psK v (r3 x)) / (r3 x) ^ 2) +
        (∑ m : Fin 3, eps3 a m j * x m) *
          ((psK v (r3 x) * psH v (r3 x) - 2 * (1 - psK v (r3 x))) / (r3 x) ^ 4) * x i := by
  have hr : 0 < r3 x := r3_pos_of_ne_zero hx
  have hfun : bpsA v j a =
      fun y => (∑ m : Fin 3, eps3 a m j * y m) * (fun t => (1 - psK v t) / t ^ 2) (r3 y) := by
    funext y; simp [bpsA, r3_sq, mul_div_assoc]
  rw [hfun]
  have hlinF : HasFDerivAt (fun y : Fin 3 → ℝ => ∑ m : Fin 3, eps3 a m j * y m)
      (∑ m : Fin 3, eps3 a m j • coordProj3 m) x :=
    HasFDerivAt.fun_sum fun m _ => (coordProj3 m).hasFDerivAt.const_mul _
  have hrad := hasFDerivAt_radial_comp hx (hasDerivAt_one_sub_psK_div_sq hv hr)
  rw [partialDeriv3_mul hlinF.differentiableAt hrad.differentiableAt i,
    partialDeriv3_of_hasFDerivAt hlinF i,
    partialDeriv3_radial_comp hx (hasDerivAt_one_sub_psK_div_sq hv hr) i]
  simp [coordProj3, Pi.single_apply]
  field_simp [hr.ne']

/-- Exact closed-form covariant derivative `(D_i Φ)^a(x)` of the BPS monopole for `x ≠ 0`. -/
theorem bps_monopole_covDeriv_eq {v : ℝ} (hv : 0 < v) (i a : Fin 3) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    covDeriv (bpsA v) i (bpsPhi v) a x =
      (psH v (r3 x) * psK v (r3 x) / (r3 x) ^ 2) * (if i = a then 1 else 0) +
        ((1 - (psK v (r3 x)) ^ 2 - psH v (r3 x) * psK v (r3 x)) / (r3 x) ^ 4) * (x i * x a) := by
  have hr : r3 x ≠ 0 := (r3_pos_of_ne_zero hx).ne'
  have hrsq : (r3 x) ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [r3_sq]; simp [r3sq, Fin.sum_univ_three]
  unfold covDeriv
  rw [partialDeriv3_bpsPhi hv i a hx]
  unfold bpsA bpsPhi
  rw [← r3_sq x]
  rcases fin3_eq_cases i with rfl | rfl | rfl <;> rcases fin3_eq_cases a with rfl | rfl | rfl <;>
    (simp [Fin.sum_univ_three]; field_simp [hr]; (try rw [hrsq]); ring)

/-- Exact closed-form non-Abelian magnetic field `B_i^a(x)` of the BPS monopole for `x ≠ 0`. -/
theorem bps_monopole_magField_eq {v : ℝ} (hv : 0 < v) (i a : Fin 3) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    magField (bpsA v) i a x =
      (psH v (r3 x) * psK v (r3 x) / (r3 x) ^ 2) * (if i = a then 1 else 0) +
        ((1 - (psK v (r3 x)) ^ 2 - psH v (r3 x) * psK v (r3 x)) / (r3 x) ^ 4) * (x i * x a) := by
  have hr : r3 x ≠ 0 := (r3_pos_of_ne_zero hx).ne'
  have hrsq : (r3 x) ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [r3_sq]; simp [r3sq, Fin.sum_univ_three]
  unfold magField fieldStrength
  simp_rw [partialDeriv3_bpsA hv _ _ _ hx]
  unfold bpsA
  rw [← r3_sq x]
  rcases fin3_eq_cases i with rfl | rfl | rfl <;> rcases fin3_eq_cases a with rfl | rfl | rfl <;>
    (simp [Fin.sum_univ_three]; field_simp [hr]; (try rw [hrsq]); ring)

/-- Exact first-order Bogomolny equation `B_i^a(x) = +(D_i Φ)^a(x)` for the Prasad-Sommerfield
BPS monopole at every `x ≠ 0` and every Higgs VEV `v > 0`. -/
theorem bps_monopole_bogomolny_eq {v : ℝ} (hv : 0 < v) (i a : Fin 3) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    magField (bpsA v) i a x = covDeriv (bpsA v) i (bpsPhi v) a x := by
  rw [bps_monopole_magField_eq hv i a hx, bps_monopole_covDeriv_eq hv i a hx]

private lemma covDeriv_bpsAntiPhi {v : ℝ} (hv : 0 < v) (i a : Fin 3) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    covDeriv (bpsA v) i (bpsAntiPhi v) a x = -covDeriv (bpsA v) i (bpsPhi v) a x := by
  have hrad : DifferentiableAt ℝ (fun y => psH v (r3 y) / r3sq y) x := by
    have hfun : (fun y => psH v (r3 y) / r3sq y) = fun y => (fun t => psH v t / t ^ 2) (r3 y) := by
      funext y; simp [r3_sq]
    rw [hfun]
    exact (hasFDerivAt_radial_comp hx (hasDerivAt_psH_div_sq hv (r3_pos_of_ne_zero hx))).differentiableAt
  have hΦd : DifferentiableAt ℝ (bpsPhi v a) x := hrad.fun_mul (coordProj3 a).differentiableAt
  unfold covDeriv bpsAntiPhi
  have hneg : (fun y => -bpsPhi v a y) = fun y => (-1 : ℝ) * bpsPhi v a y := funext fun y => by ring
  rw [hneg, partialDeriv3_const_mul (-1) hΦd i]
  simp only [mul_neg, Finset.sum_neg_distrib]; ring

/-- Exact first-order anti-Bogomolny equation `B_i^a(x) = -(D_i Φ̄)^a(x)` for the
Prasad-Sommerfield BPS anti-monopole at every `x ≠ 0` and every Higgs VEV `v > 0`. -/
theorem bps_antiMonopole_bogomolny_eq {v : ℝ} (hv : 0 < v) (i a : Fin 3)
    {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    magField (bpsA v) i a x = -covDeriv (bpsA v) i (bpsAntiPhi v) a x := by
  rw [covDeriv_bpsAntiPhi hv i a hx, neg_neg, bps_monopole_bogomolny_eq hv i a hx]

private lemma contDiffAt_r3 {x : Fin 3 → ℝ} (hx : x ≠ 0) : ContDiffAt ℝ 2 r3 x := by
  have hsq : ContDiffAt ℝ 2 r3sq x := by
    unfold r3sq
    exact ContDiffAt.sum fun i _ => ((coordProj3 i).contDiff.contDiffAt).pow 2
  exact hsq.sqrt (r3sq_pos_of_ne_zero hx).ne'

private lemma contDiffAt_bpsA {v : ℝ} (hv : 0 < v) (i a : Fin 3) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (bpsA v i a) x := by
  have hr : 0 < r3 x := r3_pos_of_ne_zero hx
  have hsh : Real.sinh (v * r3 x) ≠ 0 := (sinh_pos_of_pos (mul_pos hv hr)).ne'
  have hsqne : r3sq x ≠ 0 := (r3sq_pos_of_ne_zero hx).ne'
  have hr_cd : ContDiffAt ℝ 2 r3 x := contDiffAt_r3 hx
  have hsq_cd : ContDiffAt ℝ 2 r3sq x := by
    unfold r3sq; exact ContDiffAt.sum fun j _ => ((coordProj3 j).contDiff.contDiffAt).pow 2
  have hlin : ContDiffAt ℝ 2 (fun y : Fin 3 → ℝ => ∑ j : Fin 3, eps3 a j i * y j) x :=
    ContDiffAt.sum fun j _ => contDiffAt_const.mul (coordProj3 j).contDiff.contDiffAt
  have hvr : ContDiffAt ℝ 2 (fun y => v * r3 y) x := contDiffAt_const.mul hr_cd
  have hK : ContDiffAt ℝ 2 (fun y => (v * r3 y) / Real.sinh (v * r3 y)) x :=
    hvr.div (Real.contDiff_sinh.contDiffAt.comp x hvr) hsh
  have hsmooth : ContDiffAt ℝ 2
      (fun y => (∑ j : Fin 3, eps3 a j i * y j) * (1 - (v * r3 y) / Real.sinh (v * r3 y)) / r3sq y) x :=
    (hlin.mul (contDiffAt_const.sub hK)).div hsq_cd hsqne
  refine hsmooth.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hx] with y hy
  simp [bpsA, psK_of_ne_zero v (r3_pos_of_ne_zero hy).ne']

private lemma contDiffAt_bpsPhi {v : ℝ} (hv : 0 < v) (a : Fin 3) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 (bpsPhi v a) x := by
  have hr : 0 < r3 x := r3_pos_of_ne_zero hx
  have hsh : Real.sinh (v * r3 x) ≠ 0 := (sinh_pos_of_pos (mul_pos hv hr)).ne'
  have hsqne : r3sq x ≠ 0 := (r3sq_pos_of_ne_zero hx).ne'
  have hr_cd : ContDiffAt ℝ 2 r3 x := contDiffAt_r3 hx
  have hsq_cd : ContDiffAt ℝ 2 r3sq x := by
    unfold r3sq; exact ContDiffAt.sum fun j _ => ((coordProj3 j).contDiff.contDiffAt).pow 2
  have hvr : ContDiffAt ℝ 2 (fun y => v * r3 y) x := contDiffAt_const.mul hr_cd
  have hH : ContDiffAt ℝ 2
      (fun y => (v * r3 y) * Real.cosh (v * r3 y) / Real.sinh (v * r3 y) - 1) x :=
    ((hvr.mul (Real.contDiff_cosh.contDiffAt.comp x hvr)).div
      (Real.contDiff_sinh.contDiffAt.comp x hvr) hsh).sub contDiffAt_const
  have hsmooth : ContDiffAt ℝ 2
      (fun y => (((v * r3 y) * Real.cosh (v * r3 y) / Real.sinh (v * r3 y) - 1) / r3sq y) * y a) x :=
    (hH.div hsq_cd hsqne).mul (coordProj3 a).contDiff.contDiffAt
  refine hsmooth.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hx] with y hy
  simp [bpsPhi, psH_of_ne_zero v (r3_pos_of_ne_zero hy).ne']

/-- Exact second-order static Yang-Mills-Higgs Euler-Lagrange equations for the
Prasad-Sommerfield BPS monopole at every `x ≠ 0` and every `v > 0`. -/
theorem bps_monopole_ymh_eom {v : ℝ} (hv : 0 < v) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    (∀ i a, ymhGaussLaw (bpsA v) (bpsPhi v) i a x = 0) ∧
    (∀ a, ymhHiggsLaw (bpsA v) (bpsPhi v) a x = 0) :=
  bogomolny_implies_ymh_eom (s := 1) (by norm_num)
    (fun i a => contDiffAt_bpsA hv i a hx) (fun a => contDiffAt_bpsPhi hv a hx)
    (by filter_upwards [eventually_ne_nhds hx] with y hy i a
        rw [one_mul]; exact bps_monopole_bogomolny_eq hv i a hy)

/-- Exact second-order static Yang-Mills-Higgs Euler-Lagrange equations for the
Prasad-Sommerfield BPS anti-monopole at every `x ≠ 0` and every `v > 0`. -/
theorem bps_antiMonopole_ymh_eom {v : ℝ} (hv : 0 < v) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    (∀ i a, ymhGaussLaw (bpsA v) (bpsAntiPhi v) i a x = 0) ∧
    (∀ a, ymhHiggsLaw (bpsA v) (bpsAntiPhi v) a x = 0) :=
  bogomolny_implies_ymh_eom (s := -1) (by norm_num)
    (fun i a => contDiffAt_bpsA hv i a hx) (fun a => (contDiffAt_bpsPhi hv a hx).neg)
    (by filter_upwards [eventually_ne_nhds hx] with y hy i a
        rw [neg_one_mul]; exact bps_antiMonopole_bogomolny_eq hv i a hy)

/-! ## Section 2: Exact 3D Radial Energy Density and Lebesgue Integration (`E = 4πv`, `Q_M = ±4πv`) -/

/-- Pointwise radial energy density identity for the BPS monopole at every `x ≠ 0`. -/
theorem bps_monopole_energyDensity_eq {v : ℝ} (hv : 0 < v) {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    ymhEnergyDensity (bpsA v) (bpsPhi v) x = radialEnergy v (r3 x) := by
  have hr : r3 x ≠ 0 := (r3_pos_of_ne_zero hx).ne'
  have hrsq : (r3 x) ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [r3_sq]; simp [r3sq, Fin.sum_univ_three]
  have hr4 : (r3 x) ^ 4 = (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hrsq]
  unfold ymhEnergyDensity radialEnergy
  simp_rw [bps_monopole_magField_eq hv _ _ hx, bps_monopole_covDeriv_eq hv _ _ hx]
  simp [Fin.sum_univ_three]
  field_simp [hr]
  rw [hr4, hrsq]; ring

private lemma radial_integrable_and_integral_R3 {f : ℝ → ℝ}
    (hf : IntegrableOn (fun r : ℝ => r ^ 2 * f r) (Ioi 0)) :
    Integrable (fun x : Fin 3 → ℝ => f (r3 x)) ∧
    ∫ x : Fin 3 → ℝ, f (r3 x) = 4 * Real.pi * ∫ r in Ioi (0 : ℝ), r ^ 2 * f r := by
  have hnorm : ∀ y : EuclideanSpace ℝ (Fin 3), ‖y‖ = r3 (WithLp.ofLp y) := fun y => by
    rw [EuclideanSpace.norm_eq]
    simp [r3, r3sq, Real.norm_eq_abs, sq_abs]
  have hf_euc : Integrable (fun y : EuclideanSpace ℝ (Fin 3) => f ‖y‖) := by
    rw [integrable_fun_norm_addHaar (μ := volume)]
    simpa [finrank_euclideanSpace, Fintype.card_fin] using hf
  have hmp : MeasurePreserving (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
      |>.symm |> fun _ => (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))) :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).symm
  have hcomp : (fun x : Fin 3 → ℝ => f (r3 x)) =
      fun x => f ‖MeasurableEquiv.toLp 2 (Fin 3 → ℝ) x‖ := by
    funext x; simp [hnorm]
  have hint : Integrable (fun x : Fin 3 → ℝ => f (r3 x)) := by
    rw [hcomp]
    exact hmp.integrable_comp_of_integrable hf_euc
  have hball : (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (Metric.ball 0 1) =
      4 * Real.pi / 3 := by
    rw [Measure.real, EuclideanSpace.volume_ball_fin_three 0 1]
    simp only [ENNReal.ofReal_one, one_pow, one_mul]
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
    ring
  have hint_eq : ∫ x : Fin 3 → ℝ, f (r3 x) = 4 * Real.pi * ∫ r in Ioi (0 : ℝ), r ^ 2 * f r := by
    rw [hcomp, hmp.integral_comp' (g := fun y : EuclideanSpace ℝ (Fin 3) => f ‖y‖),
      integral_fun_norm_addHaar (μ := volume) f]
    simp only [finrank_euclideanSpace, Fintype.card_fin, hball, nsmul_eq_mul, smul_eq_mul]
    ring
  exact ⟨hint, hint_eq⟩

private lemma ae_ne_zero_R3 : ∀ᵐ x : Fin 3 → ℝ, x ≠ 0 := by
  rw [ae_iff]
  exact measure_mono_null (fun x hx => by simpa using hx) (measure_singleton (0 : Fin 3 → ℝ))

/-- Integrability of the BPS monopole static YMH energy density on `ℝ³`. -/
theorem bps_monopole_energy_integrable {v : ℝ} (hv : 0 < v) :
    Integrable (ymhEnergyDensity (bpsA v) (bpsPhi v)) := by
  have hrad := (radial_integrable_and_integral_R3
    (integrableOn_and_integral_r2_radialEnergy hv).1).1
  refine hrad.congr ?_
  filter_upwards [ae_ne_zero_R3] with x hx
  exact (bps_monopole_energyDensity_eq hv hx).symm

/-- Integrability of the BPS monopole magnetic charge density on `ℝ³`. -/
theorem bps_monopole_magCharge_integrable {v : ℝ} (hv : 0 < v) :
    Integrable (magChargeDensity (bpsA v) (bpsPhi v)) := by
  refine (bps_monopole_energy_integrable hv).congr ?_
  filter_upwards [ae_ne_zero_R3] with x hx
  unfold ymhEnergyDensity magChargeDensity
  simp_rw [bps_monopole_bogomolny_eq hv _ _ hx, ← sq]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring

/-- Exact total energy (mass) of the 3D `SU(2)` Prasad-Sommerfield BPS monopole:
`E = 4 π v` for every Higgs VEV `v > 0`. -/
theorem bps_monopole_energy_eq {v : ℝ} (hv : 0 < v) :
    ∫ x : Fin 3 → ℝ, ymhEnergyDensity (bpsA v) (bpsPhi v) x = 4 * Real.pi * v := by
  have hae : ymhEnergyDensity (bpsA v) (bpsPhi v) =ᵐ[volume] fun x => radialEnergy v (r3 x) := by
    filter_upwards [ae_ne_zero_R3] with x hx
    exact bps_monopole_energyDensity_eq hv hx
  have hrad := integrableOn_and_integral_r2_radialEnergy hv
  rw [integral_congr_ae hae, (radial_integrable_and_integral_R3 hrad.1).2, hrad.2]

/-- Exact topological magnetic charge of the 3D `SU(2)` Prasad-Sommerfield BPS monopole:
`Q_M = +4 π v` for every Higgs VEV `v > 0`. -/
theorem bps_monopole_magCharge_eq {v : ℝ} (hv : 0 < v) :
    ∫ x : Fin 3 → ℝ, magChargeDensity (bpsA v) (bpsPhi v) x = 4 * Real.pi * v := by
  have hae : magChargeDensity (bpsA v) (bpsPhi v) =ᵐ[volume]
      ymhEnergyDensity (bpsA v) (bpsPhi v) := by
    filter_upwards [ae_ne_zero_R3] with x hx
    unfold ymhEnergyDensity magChargeDensity
    simp_rw [bps_monopole_bogomolny_eq hv _ _ hx, ← sq]
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
  rw [integral_congr_ae hae, bps_monopole_energy_eq hv]

/-- Exact energy `E = 4 π v` and topological magnetic charge `Q_M = -4 π v` of the
3D `SU(2)` Prasad-Sommerfield BPS anti-monopole for every Higgs VEV `v > 0`. -/
theorem bps_antiMonopole_energy_and_charge {v : ℝ} (hv : 0 < v) :
    Integrable (ymhEnergyDensity (bpsA v) (bpsAntiPhi v)) ∧
    Integrable (magChargeDensity (bpsA v) (bpsAntiPhi v)) ∧
    ∫ x : Fin 3 → ℝ, ymhEnergyDensity (bpsA v) (bpsAntiPhi v) x = 4 * Real.pi * v ∧
    ∫ x : Fin 3 → ℝ, magChargeDensity (bpsA v) (bpsAntiPhi v) x = -(4 * Real.pi * v) := by
  have haeE : ymhEnergyDensity (bpsA v) (bpsAntiPhi v) =ᵐ[volume]
      ymhEnergyDensity (bpsA v) (bpsPhi v) := by
    filter_upwards [ae_ne_zero_R3] with x hx
    unfold ymhEnergyDensity; congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by
      rw [covDeriv_bpsAntiPhi hv i a hx, neg_sq]
  have haeQ : magChargeDensity (bpsA v) (bpsAntiPhi v) =ᵐ[volume]
      fun x => -magChargeDensity (bpsA v) (bpsPhi v) x := by
    filter_upwards [ae_ne_zero_R3] with x hx
    unfold magChargeDensity
    simp_rw [covDeriv_bpsAntiPhi hv _ _ hx, mul_neg, Finset.sum_neg_distrib]
  refine ⟨(bps_monopole_energy_integrable hv).congr haeE.symm,
    (bps_monopole_magCharge_integrable hv).neg.congr haeQ.symm, ?_, ?_⟩
  · rw [integral_congr_ae haeE, bps_monopole_energy_eq hv]
  · rw [integral_congr_ae haeQ, integral_neg, bps_monopole_magCharge_eq hv]

/-- Master summary theorem for the 3D `SU(2)` Prasad-Sommerfield BPS magnetic monopole
and anti-monopole for every Higgs VEV `v > 0`: Bogomolny radial ODEs, exact first-order
Bogomolny equations `B_i^a = ± D_i Φ^a`, exact second-order static Yang-Mills-Higgs EOM,
exact topological mass `E = 4 π v`, exact magnetic charges `Q_M = ± 4 π v`, and exact
saturation of the 3D integral Bogomolny bound. -/
theorem bps_monopole_3d_master {v : ℝ} (hv : 0 < v) :
    (∀ r > 0, r * deriv (psK v) r = -psK v r * psH v r ∧
      r * deriv (psH v) r = psH v r + 1 - (psK v r) ^ 2) ∧
    (∀ x ≠ 0, ∀ i a, magField (bpsA v) i a x = covDeriv (bpsA v) i (bpsPhi v) a x) ∧
    (∀ x ≠ 0, ∀ i a, magField (bpsA v) i a x = -covDeriv (bpsA v) i (bpsAntiPhi v) a x) ∧
    (∀ x ≠ 0, (∀ i a, ymhGaussLaw (bpsA v) (bpsPhi v) i a x = 0) ∧
      (∀ a, ymhHiggsLaw (bpsA v) (bpsPhi v) a x = 0)) ∧
    (∀ x ≠ 0, (∀ i a, ymhGaussLaw (bpsA v) (bpsAntiPhi v) i a x = 0) ∧
      (∀ a, ymhHiggsLaw (bpsA v) (bpsAntiPhi v) a x = 0)) ∧
    (∫ x : Fin 3 → ℝ, ymhEnergyDensity (bpsA v) (bpsPhi v) x = 4 * Real.pi * v) ∧
    (∫ x : Fin 3 → ℝ, magChargeDensity (bpsA v) (bpsPhi v) x = 4 * Real.pi * v) ∧
    (∫ x : Fin 3 → ℝ, ymhEnergyDensity (bpsA v) (bpsAntiPhi v) x = 4 * Real.pi * v) ∧
    (∫ x : Fin 3 → ℝ, magChargeDensity (bpsA v) (bpsAntiPhi v) x = -(4 * Real.pi * v)) ∧
    (∫ x : Fin 3 → ℝ, ymhEnergyDensity (bpsA v) (bpsPhi v) x =
      |∫ x : Fin 3 → ℝ, magChargeDensity (bpsA v) (bpsPhi v) x|) ∧
    (∫ x : Fin 3 → ℝ, ymhEnergyDensity (bpsA v) (bpsAntiPhi v) x =
      |∫ x : Fin 3 → ℝ, magChargeDensity (bpsA v) (bpsAntiPhi v) x|) := by
  have hanti := bps_antiMonopole_energy_and_charge hv
  have hpos : 0 ≤ 4 * Real.pi * v := by positivity
  refine ⟨fun r hr => ⟨psK_bogomolny_ode hv hr, psH_bogomolny_ode hv hr⟩,
    fun x hx i a => bps_monopole_bogomolny_eq hv i a hx,
    fun x hx i a => bps_antiMonopole_bogomolny_eq hv i a hx,
    fun x hx => bps_monopole_ymh_eom hv hx,
    fun x hx => bps_antiMonopole_ymh_eom hv hx,
    bps_monopole_energy_eq hv, bps_monopole_magCharge_eq hv,
    hanti.2.2.1, hanti.2.2.2, ?_, ?_⟩
  · rw [bps_monopole_energy_eq hv, bps_monopole_magCharge_eq hv, abs_of_nonneg hpos]
  · rw [hanti.2.2.1, hanti.2.2.2, abs_neg, abs_of_nonneg hpos]

end EverythingIsALie.Gauge.BPSMonopole3D
