/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.LatticeQCD.StaticLightMeson

/-!
# Static-Light Hopping Walks, Bulk Truncations & Slab-to-Bulk Approximation

Constructs the ambient `ℤ⁴` hopping-walk expansion for static-light heavy-meson and two-meson
broken-string observables in 4D `SU(N)` Wilson-fermion Lattice QCD:

1. **Temporal Lines & Hopping Walks (`tempLineZ4`, `slWalkEnd`, `slWalkSpin`, `slWalkHol`):**
   Defines finite-support local observables `staticLightTruncObs`, `twoMesonTruncObs`, and the
   infinite-volume two-meson correlator `qcdTwoMesonStaticLightBulk` with uniform convergence
   bounds (`tendsto_qcdTwoMesonTrunc_bulk`).
2. **Exact Slab-to-Bulk Comparison (`fullCrossTempLine_eq_tempLineZ4`,
   `norm_staticLightSlab_sub_trunc_le`):**
   Proves that on any symmetric slab `symL4` with sufficient boundary margin, the exact finite-box
   static-light correlator `staticLightSlab` agrees with `staticLightTrunc` up to the uniform
   Neumann tail `(N : ℝ) ^ 2 * ((8 * |κ|) ^ M / (1 - 8 * |κ|))`.
-/

namespace EverythingIsALie.LatticeGauge.WilsonFermions4D
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open EverythingIsALie.LatticeGauge EverythingIsALie.LatticeGauge.SU2D4 EverythingIsALie.LatticeGauge.SUND4
open EverythingIsALie.LatticeGauge.SUNTemporal EverythingIsALie.LatticeGauge.SUND4Coupled
open EverythingIsALie.LatticeGauge.SUND4Bulk EverythingIsALie.LatticeGauge.SUND4OSBulk
open EverythingIsALie.LatticeGauge.Z2D4Thermo
open EverythingIsALie.LatticeGauge.SU2D4Bulk (BoxZ4 centeredBox shiftSiteZ4 embedSiteZ4 embedLinkZ4 embedLinkZ4_eq)
open EverythingIsALie.Lie Filter Topology MeasureTheory
open scoped BigOperators Matrix Real

noncomputable section

/-! ### 1. Ambient `ℤ⁴` Temporal Wilson Lines & Static-Light Hopping Walks -/

section StaticLightWalks

/-- Shift a `ℤ⁴` site by `k` steps along Euclidean time (`μ = 3`). -/
def siteStep3 (x : SiteZ4) (k : ℕ) : SiteZ4 := fun ρ => if ρ = 3 then x 3 + (k : ℤ) else x ρ

/-- Ambient `ℤ⁴` temporal Wilson line from `x` to `siteStep3 x len`. -/
def tempLineZ4 {N : ℕ} (U : LinkZ4 → CompactSU N) (x : SiteZ4) : ℕ → CompactSU N
  | 0 => 1
  | k + 1 => tempLineZ4 U x k * U (3, siteStep3 x k)

/-- Link support of `tempLineZ4`. -/
def tempLineLinks (x : SiteZ4) : ℕ → Finset LinkZ4
  | 0 => ∅
  | k + 1 => insert (3, siteStep3 x k) (tempLineLinks x k)

lemma siteStep3_add (x : SiteZ4) (a b : ℕ) : siteStep3 (siteStep3 x a) b = siteStep3 x (a + b) := by
  funext ρ; by_cases h : ρ = 3 <;> simp [siteStep3, h, add_assoc]

lemma tempLineZ4_add {N : ℕ} (U : LinkZ4 → CompactSU N) (x : SiteZ4) (a b : ℕ) :
    tempLineZ4 U x a * tempLineZ4 U (siteStep3 x a) b = tempLineZ4 U x (a + b) := by
  induction b with | zero => simp [tempLineZ4] | succ k ih => rw [show a + (k + 1) = (a + k) + 1 by omega]; simp only [tempLineZ4, siteStep3_add, ← mul_assoc, ih]

lemma tempLineZ4_dep {N : ℕ} {U V : LinkZ4 → CompactSU N} {x : SiteZ4} {len : ℕ}
    (hUV : ∀ e ∈ tempLineLinks x len, U e = V e) : tempLineZ4 U x len = tempLineZ4 V x len := by
  induction len with | zero => rfl | succ k ih => simp only [tempLineZ4]; rw [ih fun e he => hUV e (Finset.mem_insert_of_mem he), hUV _ (Finset.mem_insert_self _ _)]

lemma tempLineZ4_cont {N : ℕ} (E : Finset LinkZ4) (x : SiteZ4) :
    ∀ len, tempLineLinks x len ⊆ E → Continuous (fun u : {e : LinkZ4 // e ∈ E} → CompactSU N => tempLineZ4 (extendByOneSUN u) x len)
  | 0, _ => continuous_const
  | k + 1, hSub => by
    have hmem : (3, siteStep3 x k) ∈ E := hSub (Finset.mem_insert_self _ _)
    refine (tempLineZ4_cont (N := N) E x k (fun e he => hSub (Finset.mem_insert_of_mem he))).mul ?_
    rw [show (fun u : {e : LinkZ4 // e ∈ E} → CompactSU N => extendByOneSUN u (3, siteStep3 x k)) = fun u => u ⟨(3, siteStep3 x k), hmem⟩ from funext fun u => by simp [extendByOneSUN, hmem]]
    exact continuous_apply _

/-- Single directed hopping step on `ℤ⁴` (`false = +e_μ`, `true = -e_μ`), its link, spin matrix, and gauge factor. -/
def slWalkStep (z : SiteZ4) (d : Fin 4 × Bool) : SiteZ4 := fun ρ => if ρ = d.1 then (if d.2 then z ρ - 1 else z ρ + 1) else z ρ
def slStepLink (z : SiteZ4) (d : Fin 4 × Bool) : LinkZ4 := (d.1, if d.2 then slWalkStep z d else z)
def slStepSpin (d : Fin 4 × Bool) : Matrix (Fin 4) (Fin 4) ℂ := if d.2 then 1 + γE d.1 else 1 - γE d.1

def slStepGauge {N : ℕ} (U : LinkZ4 → CompactSU N) (z : SiteZ4) (d : Fin 4 × Bool) : CompactSU N :=
  if d.2 then (U (slStepLink z d))⁻¹ else U (slStepLink z d)

/-- Endpoint, spin product, gauge holonomy, and link support of an `m`-step walk on `ℤ⁴`. -/
def slWalkEnd (z : SiteZ4) : ∀ {m : ℕ}, (Fin m → Fin 4 × Bool) → SiteZ4
  | 0, _ => z
  | _ + 1, s => slWalkEnd (slWalkStep z (s 0)) (Fin.tail s)

def slWalkSpin : ∀ {m : ℕ}, (Fin m → Fin 4 × Bool) → Matrix (Fin 4) (Fin 4) ℂ
  | 0, _ => 1
  | _ + 1, s => slStepSpin (s 0) * slWalkSpin (Fin.tail s)

def slWalkHol {N : ℕ} (U : LinkZ4 → CompactSU N) (z : SiteZ4) : ∀ {m : ℕ}, (Fin m → Fin 4 × Bool) → CompactSU N
  | 0, _ => 1
  | _ + 1, s => slStepGauge U z (s 0) * slWalkHol U (slWalkStep z (s 0)) (Fin.tail s)

def slWalkLinks (z : SiteZ4) : ∀ {m : ℕ}, (Fin m → Fin 4 × Bool) → Finset LinkZ4
  | 0, _ => ∅
  | _ + 1, s => insert (slStepLink z (s 0)) (slWalkLinks (slWalkStep z (s 0)) (Fin.tail s))

lemma slWalkHol_dep {N : ℕ} {U V : LinkZ4 → CompactSU N} :
    ∀ {m : ℕ} (z : SiteZ4) (s : Fin m → Fin 4 × Bool),
      (∀ e ∈ slWalkLinks z s, U e = V e) → slWalkHol U z s = slWalkHol V z s
  | 0, _, _, _ => rfl
  | _ + 1, z, s, hUV => by
    simp only [slWalkHol, slStepGauge]
    rw [hUV _ (Finset.mem_insert_self _ _), slWalkHol_dep (slWalkStep z (s 0)) (Fin.tail s) fun e he => hUV e (Finset.mem_insert_of_mem he)]

lemma slWalkHol_cont {N : ℕ} (E : Finset LinkZ4) :
    ∀ {m : ℕ} (z : SiteZ4) (s : Fin m → Fin 4 × Bool), slWalkLinks z s ⊆ E →
      Continuous (fun u : {e : LinkZ4 // e ∈ E} → CompactSU N => slWalkHol (extendByOneSUN u) z s)
  | 0, _, _, _ => continuous_const
  | _ + 1, z, s, hSub => by
    have hmem : slStepLink z (s 0) ∈ E := hSub (Finset.mem_insert_self _ _)
    have h1 : Continuous (fun u : {e : LinkZ4 // e ∈ E} → CompactSU N => slStepGauge (extendByOneSUN u) z (s 0)) := by
      have heq : (fun u : {e : LinkZ4 // e ∈ E} → CompactSU N => extendByOneSUN u (slStepLink z (s 0))) = fun u => u ⟨slStepLink z (s 0), hmem⟩ :=
        funext fun u => by simp [extendByOneSUN, hmem]
      unfold slStepGauge; split_ifs
      · exact (heq ▸ continuous_apply _).inv
      · exact heq ▸ continuous_apply _
    exact h1.mul (slWalkHol_cont E (slWalkStep z (s 0)) (Fin.tail s) fun e he => hSub (Finset.mem_insert_of_mem he))

private lemma shift_siteStep3 (w x : SiteZ4) (k : ℕ) :
    shiftSiteZ4 w (siteStep3 x k) = siteStep3 (shiftSiteZ4 w x) k := by
  funext ρ; by_cases h : ρ = 3 <;> simp [shiftSiteZ4, siteStep3, h]; ring

private lemma shift_slWalkStep (w z : SiteZ4) (d : Fin 4 × Bool) :
    shiftSiteZ4 w (slWalkStep z d) = slWalkStep (shiftSiteZ4 w z) d := by
  funext ρ; rcases d with ⟨μ, b⟩; by_cases h : ρ = μ <;> cases b <;> simp [shiftSiteZ4, slWalkStep, h] <;> ring

private lemma shift_slWalkEnd (w : SiteZ4) : ∀ {m : ℕ} (z : SiteZ4) (s : Fin m → Fin 4 × Bool),
    shiftSiteZ4 w (slWalkEnd z s) = slWalkEnd (shiftSiteZ4 w z) s
  | 0, _, _ => rfl
  | _ + 1, z, s => by simp only [slWalkEnd, ← shift_slWalkStep, shift_slWalkEnd]

private lemma shift_tempLineZ4 {N : ℕ} (U : LinkZ4 → CompactSU N) (w x : SiteZ4) (len : ℕ) :
    tempLineZ4 (fun e => U (shiftLinkZ4 w e)) x len = tempLineZ4 U (shiftSiteZ4 w x) len := by
  induction len with
  | zero => rfl
  | succ k ih => rw [tempLineZ4, tempLineZ4, ih, shiftLinkZ4, shift_siteStep3]

private lemma shift_slWalkHol {N : ℕ} (U : LinkZ4 → CompactSU N) (w : SiteZ4) :
    ∀ {m : ℕ} (z : SiteZ4) (s : Fin m → Fin 4 × Bool),
      slWalkHol (fun e => U (shiftLinkZ4 w e)) z s = slWalkHol U (shiftSiteZ4 w z) s
  | 0, _, _ => rfl
  | _ + 1, z, s => by
    rw [slWalkHol, slWalkHol, shift_slWalkHol, shift_slWalkStep]; congr 1
    rcases s 0 with ⟨μ, b⟩; cases b <;> simp [slStepGauge, slStepLink, shiftLinkZ4, shift_slWalkStep]

/-- `m`-th hopping term, `M`-th truncation, and link support of the static-light correlator on `ℤ⁴`. -/
def staticLightStepTerm (N : ℕ) (κ : ℝ) (x : SiteZ4) (len m : ℕ) (U : LinkZ4 → CompactSU N) : ℂ :=
  ((κ : ℂ) ^ m) * ∑ s : Fin m → Fin 4 × Bool,
    if slWalkEnd (siteStep3 x len) s = x then
      slWalkSpin s 0 0 * (tempLineZ4 U x len * slWalkHol U (siteStep3 x len) s).1.trace
    else 0

def staticLightTrunc (N : ℕ) (κ : ℝ) (x : SiteZ4) (len M : ℕ) (U : LinkZ4 → CompactSU N) : ℂ :=
  ∑ m ∈ Finset.range M, staticLightStepTerm N κ x len m U

def staticLightSupp (x : SiteZ4) (len M : ℕ) : Finset LinkZ4 :=
  tempLineLinks x len ∪ (Finset.range M).biUnion fun m => Finset.univ.biUnion fun s : Fin m → Fin 4 × Bool => slWalkLinks (siteStep3 x len) s

/-- `M`-th hopping truncation of the static-light correlator as a native `LocalLinkObs N`. -/
def staticLightTruncObs (N : ℕ) (κ : ℝ) (x : SiteZ4) (len M : ℕ) : LocalLinkObs N :=
  LocalLinkObs.mkOfSupp (staticLightSupp x len M) (staticLightTrunc N κ x len M)
    (fun U V hUV => by
      refine Finset.sum_congr rfl fun m hm => congrArg (((κ : ℂ) ^ m) * ·) (Finset.sum_congr rfl fun s _ => ?_)
      split_ifs
      · rw [tempLineZ4_dep fun e he => hUV e (Finset.mem_union_left _ he),
          slWalkHol_dep _ _ fun e he => hUV e (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, he⟩⟩))]
      · rfl)
    (continuous_finsetSum _ fun m hm => continuous_const.mul (continuous_finsetSum _ fun s _ => by
      split_ifs
      · exact continuous_const.mul ((continuous_suN_trace N).comp ((tempLineZ4_cont _ x len Finset.subset_union_left).mul
          (slWalkHol_cont _ _ s fun e he => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ _, he⟩⟩))))
      · exact continuous_const))

/-- Spatial anchor site `(R, 0, 0, t₀)` and `M`-th truncated gauge-invariant two-meson observable. -/
def mesonAnchor (R : ℕ) (t₀ : ℤ) : SiteZ4 := fun ρ => if ρ = 0 then (R : ℤ) else if ρ = 3 then t₀ else 0

def twoMesonTruncObs (N : ℕ) (κ : ℝ) (R : ℕ) (t₀ : ℤ) (len M : ℕ) : LocalLinkObs N :=
  star (staticLightTruncObs N κ (mesonAnchor 0 t₀) len M) * staticLightTruncObs N κ (mesonAnchor R t₀) len M

/-- Infinite-volume dynamical-quark two-meson broken-string correlator at spatial separation `R`
and odd Euclidean time `T = 2 * n + 1`. -/
def qcdTwoMesonStaticLightBulk (N NfPairs : ℕ) (β κ : ℝ) (R n : ℕ) : ℂ :=
  limUnder atTop fun M : ℕ => qcdBulkExpect N (2 * NfPairs) β κ (twoMesonTruncObs N κ R 0 (2 * n + 1) M)

private lemma norm_slStepSpin_row_sum (d : Fin 4 × Bool) (α : Fin 4) : ∑ β : Fin 4, ‖slStepSpin d α β‖ ≤ 2 := by
  rcases d with ⟨μ, b⟩
  fin_cases μ <;> cases b <;> fin_cases α <;> simp [slStepSpin, γE, Fin.sum_univ_four] <;> norm_num

private lemma norm_slWalkSpin_row_sum : ∀ {m : ℕ} (s : Fin m → Fin 4 × Bool) (α : Fin 4), ∑ β : Fin 4, ‖slWalkSpin s α β‖ ≤ (2 : ℝ) ^ m
  | 0, _, α => by simp only [slWalkSpin, pow_zero]; rw [Finset.sum_eq_single α] <;> simp [Matrix.one_apply, eq_comm]
  | m + 1, s, α => by
    simp only [slWalkSpin, Matrix.mul_apply]
    calc ∑ β : Fin 4, ‖∑ γ : Fin 4, slStepSpin (s 0) α γ * slWalkSpin (Fin.tail s) γ β‖
        ≤ ∑ β : Fin 4, ∑ γ : Fin 4, ‖slStepSpin (s 0) α γ‖ * ‖slWalkSpin (Fin.tail s) γ β‖ :=
          Finset.sum_le_sum fun β _ => (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _)
      _ = ∑ γ : Fin 4, ‖slStepSpin (s 0) α γ‖ * ∑ β : Fin 4, ‖slWalkSpin (Fin.tail s) γ β‖ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ γ : Fin 4, ‖slStepSpin (s 0) α γ‖ * (2 : ℝ) ^ m := Finset.sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left (norm_slWalkSpin_row_sum (Fin.tail s) γ) (norm_nonneg _)
      _ ≤ 2 * (2 : ℝ) ^ m := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (norm_slStepSpin_row_sum (s 0) α) (by positivity)
      _ = (2 : ℝ) ^ (m + 1) := by ring

private lemma norm_suN_trace_le (N : ℕ) (g : CompactSU N) : ‖g.1.trace‖ ≤ (N : ℝ) := by
  rw [Matrix.trace]
  calc ‖∑ a : Fin N, g.1 a a‖ ≤ ∑ a : Fin N, ‖g.1 a a‖ := norm_sum_le _ _
    _ ≤ ∑ _a : Fin N, (1 : ℝ) := Finset.sum_le_sum fun a _ => norm_suN_entry_le_one N g a a
    _ = (N : ℝ) := by simp

lemma norm_staticLightStepTerm_le (N : ℕ) (κ : ℝ) (x : SiteZ4) (len m : ℕ) (U : LinkZ4 → CompactSU N) :
    ‖staticLightStepTerm N κ x len m U‖ ≤ (N : ℝ) * (16 * |κ|) ^ m := by
  unfold staticLightStepTerm; rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hsum : ‖∑ s : Fin m → Fin 4 × Bool, if slWalkEnd (siteStep3 x len) s = x then slWalkSpin s 0 0 * (tempLineZ4 U x len * slWalkHol U (siteStep3 x len) s).1.trace else 0‖ ≤ (8 : ℝ) ^ m * ((2 : ℝ) ^ m * (N : ℝ)) := by
    calc _ ≤ ∑ s : Fin m → Fin 4 × Bool, ‖if slWalkEnd (siteStep3 x len) s = x then slWalkSpin s 0 0 * (tempLineZ4 U x len * slWalkHol U (siteStep3 x len) s).1.trace else 0‖ := norm_sum_le _ _
      _ ≤ ∑ _s : Fin m → Fin 4 × Bool, ((2 : ℝ) ^ m * (N : ℝ)) := Finset.sum_le_sum fun s _ => by
          split_ifs
          · rw [norm_mul]; exact mul_le_mul ((Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ 0)).trans (norm_slWalkSpin_row_sum s 0)) (norm_suN_trace_le N _) (norm_nonneg _) (by positivity)
          · rw [norm_zero]; positivity
      _ = (8 : ℝ) ^ m * ((2 : ℝ) ^ m * (N : ℝ)) := by simp [Fintype.card_pi, show Fintype.card (Fin 4 × Bool) = 8 by decide]
  calc |κ| ^ m * ‖∑ s : Fin m → Fin 4 × Bool, _‖ ≤ |κ| ^ m * ((8 : ℝ) ^ m * ((2 : ℝ) ^ m * (N : ℝ))) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (N : ℝ) * (16 * |κ|) ^ m := by rw [show (16 * |κ|) ^ m = (8 : ℝ) ^ m * (2 : ℝ) ^ m * |κ| ^ m by rw [← mul_pow, ← mul_pow]; congr 1; ring]; ring

private lemma geom_tail_range_le {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) :
    (∑ m ∈ Finset.Ico M₁ M₂, q ^ m) ≤ 2 * q ^ M₁ := by
  have h1 : ∑ m ∈ Finset.Ico M₁ M₂, q ^ m = q ^ M₁ * ∑ k ∈ Finset.range (M₂ - M₁), q ^ k := by
    rw [Finset.mul_sum]; refine (Finset.sum_bij (fun k _ => M₁ + k) (fun k hk => Finset.mem_Ico.mpr ⟨by omega, by simp at hk; omega⟩)
      (fun _ _ _ _ h => by omega) (fun m hm => ⟨m - M₁, by simp at hm ⊢; omega, by simp at hm; omega⟩) (fun k _ => by rw [pow_add])).symm
  rw [h1]; have h2 : ∑ k ∈ Finset.range (M₂ - M₁), q ^ k ≤ 2 := by
    rw [geom_sum_eq (by linarith : q ≠ 1)]; rw [div_le_iff_of_neg (by linarith : q - 1 < 0)]; nlinarith [pow_nonneg hq0 (M₂ - M₁)]
  nlinarith [pow_nonneg hq0 M₁]

lemma norm_staticLightTrunc_le (N : ℕ) {κ : ℝ} (hκ : |κ| ≤ 1 / 32) (x : SiteZ4) (len M : ℕ) (U : LinkZ4 → CompactSU N) :
    ‖staticLightTrunc N κ x len M U‖ ≤ 2 * (N : ℝ) := by
  have hq : 16 * |κ| ≤ 1 / 2 := by linarith
  calc ‖staticLightTrunc N κ x len M U‖ ≤ ∑ m ∈ Finset.range M, (N : ℝ) * (16 * |κ|) ^ m := (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => norm_staticLightStepTerm_le N κ x len m U)
    _ = (N : ℝ) * ∑ m ∈ Finset.Ico 0 M, (16 * |κ|) ^ m := by rw [← Finset.mul_sum, Nat.Ico_zero_eq_range]
    _ ≤ (N : ℝ) * (2 * (16 * |κ|) ^ 0) := mul_le_mul_of_nonneg_left (geom_tail_range_le (by positivity) hq (Nat.zero_le M)) (Nat.cast_nonneg N)
    _ = 2 * (N : ℝ) := by simp; ring

lemma norm_staticLightTrunc_sub_le (N : ℕ) {κ : ℝ} (hκ : |κ| ≤ 1 / 32) (x : SiteZ4) (len : ℕ) {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (U : LinkZ4 → CompactSU N) :
    ‖staticLightTrunc N κ x len M₂ U - staticLightTrunc N κ x len M₁ U‖ ≤ 2 * (N : ℝ) * (16 * |κ|) ^ M₁ := by
  have hq : 16 * |κ| ≤ 1 / 2 := by linarith
  rw [staticLightTrunc, staticLightTrunc, ← Finset.sum_Ico_eq_sub _ hM]
  calc ‖∑ m ∈ Finset.Ico M₁ M₂, staticLightStepTerm N κ x len m U‖ ≤ ∑ m ∈ Finset.Ico M₁ M₂, (N : ℝ) * (16 * |κ|) ^ m :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => norm_staticLightStepTerm_le N κ x len m U)
    _ = (N : ℝ) * ∑ m ∈ Finset.Ico M₁ M₂, (16 * |κ|) ^ m := (Finset.mul_sum _ _ _).symm
    _ ≤ (N : ℝ) * (2 * (16 * |κ|) ^ M₁) := mul_le_mul_of_nonneg_left (geom_tail_range_le (by positivity) hq hM) (Nat.cast_nonneg N)
    _ = 2 * (N : ℝ) * (16 * |κ|) ^ M₁ := by ring

lemma norm_twoMesonTruncObs_sub_le (N : ℕ) {κ : ℝ} (hκ : |κ| ≤ 1 / 32) (R : ℕ) (t₀ : ℤ) (len : ℕ) {M₁ M₂ : ℕ} (hM : M₁ ≤ M₂) (U : LinkZ4 → CompactSU N) :
    ‖(twoMesonTruncObs N κ R t₀ len M₂ - twoMesonTruncObs N κ R t₀ len M₁).1 U‖ ≤ 8 * (N : ℝ) ^ 2 * (16 * |κ|) ^ M₁ := by
  let a₁ := staticLightTrunc N κ (mesonAnchor 0 t₀) len M₁ U; let a₂ := staticLightTrunc N κ (mesonAnchor 0 t₀) len M₂ U
  let b₁ := staticLightTrunc N κ (mesonAnchor R t₀) len M₁ U; let b₂ := staticLightTrunc N κ (mesonAnchor R t₀) len M₂ U
  change ‖star a₂ * b₂ - star a₁ * b₁‖ ≤ _
  rw [show star a₂ * b₂ - star a₁ * b₁ = star (a₂ - a₁) * b₂ + star a₁ * (b₂ - b₁) by rw [star_sub]; ring]
  have h1 := norm_staticLightTrunc_sub_le N hκ (mesonAnchor 0 t₀) len hM U; have h2 := norm_staticLightTrunc_sub_le N hκ (mesonAnchor R t₀) len hM U
  have hb2 := norm_staticLightTrunc_le N hκ (mesonAnchor R t₀) len M₂ U; have ha1 := norm_staticLightTrunc_le N hκ (mesonAnchor 0 t₀) len M₁ U
  calc ‖star (a₂ - a₁) * b₂ + star a₁ * (b₂ - b₁)‖ ≤ ‖a₂ - a₁‖ * ‖b₂‖ + ‖a₁‖ * ‖b₂ - b₁‖ := by
        simpa only [norm_mul, norm_star] using norm_add_le (star (a₂ - a₁) * b₂) (star a₁ * (b₂ - b₁))
    _ ≤ (2 * (N : ℝ) * (16 * |κ|) ^ M₁) * (2 * (N : ℝ)) + (2 * (N : ℝ)) * (2 * (N : ℝ) * (16 * |κ|) ^ M₁) :=
        add_le_add (mul_le_mul h1 hb2 (norm_nonneg _) (by positivity)) (mul_le_mul ha1 h2 (norm_nonneg _) (by positivity))
    _ = 8 * (N : ℝ) ^ 2 * (16 * |κ|) ^ M₁ := by ring

private lemma qcdBulkExpect_sub (N Nf : ℕ) {β κ : ℝ} (hW : InCoupledQCDWindow N Nf β κ) (F G : LocalLinkObs N) :
    qcdBulkExpect N Nf β κ (F - G) = qcdBulkExpect N Nf β κ F - qcdBulkExpect N Nf β κ G := by
  have hF := tendsto_qcdExpectBox_arbitrary_exhaustion N Nf centeredBox_isBoxExhaustion F hW
  have hG := tendsto_qcdExpectBox_arbitrary_exhaustion N Nf centeredBox_isBoxExhaustion G hW
  have hFG := tendsto_qcdExpectBox_arbitrary_exhaustion N Nf centeredBox_isBoxExhaustion (F - G) hW
  have hEq : ∀ n : ℕ, qcdExpectBox N Nf (centeredBox n) β κ (F - G) = qcdExpectBox N Nf (centeredBox n) β κ F - qcdExpectBox N Nf (centeredBox n) β κ G := fun n => by
    unfold qcdExpectBox; rw [← sub_div]; congr 1
    let w : Config4D N (centeredBox n).L → ℂ := fun U => ((boltzmann4D N β U * (wilsonDirac U κ).det.re ^ Nf : ℝ) : ℂ)
    have hwt : Continuous w := Complex.continuous_ofReal.comp ((continuous_finsetProd _ fun p _ => (continuous_linkWeight N β).comp (continuous_plaqHol4D N p)).mul ((Complex.continuous_re.comp (continuous_wilsonDirac_det κ)).pow _))
    let f : Config4D N (centeredBox n).L → ℂ := fun U => F.1 (extendBoxSUN (centeredBox n).lo U) * w U
    let g : Config4D N (centeredBox n).L → ℂ := fun U => G.1 (extendBoxSUN (centeredBox n).lo U) * w U
    have hf : Integrable f (μConfig4D N (centeredBox n).L) := integrable_of_continuous_config4D ((F.cont_box _ _).mul hwt)
    have hg : Integrable g (μConfig4D N (centeredBox n).L) := integrable_of_continuous_config4D ((G.cont_box _ _).mul hwt)
    change ∫ U, (F.1 (extendBoxSUN (centeredBox n).lo U) - G.1 (extendBoxSUN (centeredBox n).lo U)) * w U ∂(μConfig4D N (centeredBox n).L) =
      (∫ U, f U ∂(μConfig4D N (centeredBox n).L)) - ∫ U, g U ∂(μConfig4D N (centeredBox n).L)
    rw [← integral_sub hf hg]
    exact integral_congr_ae (Filter.Eventually.of_forall fun U => by dsimp only [f, g]; ring)
  simp_rw [hEq] at hFG; exact tendsto_nhds_unique hFG (hF.sub hG)

private lemma shift_twoMesonTruncObs (N : ℕ) (κ : ℝ) (R : ℕ) (t₀ : ℤ) (len M : ℕ) :
    shiftLocalLinkObs (fun ρ => if ρ = 3 then t₀ else 0) (twoMesonTruncObs N κ R 0 len M) = twoMesonTruncObs N κ R t₀ len M := by
  apply Subtype.ext; funext U
  have hsh : ∀ r : ℕ, (shiftLocalLinkObs (fun ρ => if ρ = 3 then t₀ else 0) (staticLightTruncObs N κ (mesonAnchor r 0) len M)).1 U =
      (staticLightTruncObs N κ (mesonAnchor r t₀) len M).1 U := fun r => by
    have hanc : shiftSiteZ4 (fun ρ => if ρ = 3 then t₀ else 0) (mesonAnchor r 0) = mesonAnchor r t₀ := by
      funext ρ; fin_cases ρ <;> simp [shiftSiteZ4, mesonAnchor]
    change staticLightTrunc N κ (mesonAnchor r 0) len M (fun e => U (shiftLinkZ4 _ e)) = staticLightTrunc N κ (mesonAnchor r t₀) len M U
    refine Finset.sum_congr rfl fun m _ => congrArg (((κ : ℂ) ^ m) * ·) (Finset.sum_congr rfl fun s _ => ?_)
    have hiff : slWalkEnd (siteStep3 (mesonAnchor r 0) len) s = mesonAnchor r 0 ↔ slWalkEnd (siteStep3 (mesonAnchor r t₀) len) s = mesonAnchor r t₀ := by
      rw [← hanc, ← shift_siteStep3, ← shift_slWalkEnd]; exact ⟨fun h => congrArg _ h, fun h => by funext ρ; have := congrFun h ρ; simp only [shiftSiteZ4] at this; omega⟩
    rw [if_congr hiff rfl rfl]; split_ifs
    · rw [shift_tempLineZ4, shift_slWalkHol, shift_siteStep3, hanc]
    · rfl
  exact congrArg₂ (· * ·) (congrArg star (hsh 0)) (hsh R)

theorem tendsto_qcdTwoMesonTrunc_bulk (N NfPairs : ℕ) {β κ : ℝ} (hW : InCoupledQCDWindow N (2 * NfPairs) β κ) (R : ℕ) (t₀ : ℤ) (n : ℕ) :
    Tendsto (fun M : ℕ => qcdBulkExpect N (2 * NfPairs) β κ (twoMesonTruncObs N κ R t₀ (2 * n + 1) M)) atTop
      (nhds (qcdTwoMesonStaticLightBulk N NfPairs β κ R n)) ∧
    ∀ M : ℕ, ‖qcdTwoMesonStaticLightBulk N NfPairs β κ R n - qcdBulkExpect N (2 * NfPairs) β κ (twoMesonTruncObs N κ R t₀ (2 * n + 1) M)‖ ≤
      8 * (N : ℝ) ^ 2 * (16 * |κ|) ^ M := by
  have htr : ∀ M, qcdBulkExpect N (2 * NfPairs) β κ (twoMesonTruncObs N κ R t₀ (2 * n + 1) M) =
      qcdBulkExpect N (2 * NfPairs) β κ (twoMesonTruncObs N κ R 0 (2 * n + 1) M) := fun M => by
    rw [← shift_twoMesonTruncObs, qcdBulkExpect_translate N (2 * NfPairs) _ _ hW]
  simp_rw [htr]
  have hdiff : ∀ {M₁ M₂ : ℕ}, M₁ ≤ M₂ → ‖qcdBulkExpect N (2 * NfPairs) β κ (twoMesonTruncObs N κ R 0 (2 * n + 1) M₂) -
      qcdBulkExpect N (2 * NfPairs) β κ (twoMesonTruncObs N κ R 0 (2 * n + 1) M₁)‖ ≤ 8 * (N : ℝ) ^ 2 * (16 * |κ|) ^ M₁ := fun {M₁ M₂} hM => by
    rw [← qcdBulkExpect_sub N (2 * NfPairs) hW]
    exact norm_qcdBulkExpect_le_of_le N NfPairs hW _ (norm_twoMesonTruncObs_sub_le N hW.2.2.1 R 0 (2 * n + 1) hM)
  have hq_lt : 16 * |κ| < 1 := by linarith [hW.2.2.1]
  have hCauchy : CauchySeq fun M : ℕ => qcdBulkExpect N (2 * NfPairs) β κ (twoMesonTruncObs N κ R 0 (2 * n + 1) M) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    have hpow : Tendsto (fun M : ℕ => 8 * (N : ℝ) ^ 2 * (16 * |κ|) ^ M) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq_lt).const_mul (8 * (N : ℝ) ^ 2)
    rcases (Metric.tendsto_atTop.mp hpow ε hε) with ⟨M₀, hM₀⟩
    refine ⟨M₀, fun m hm k hk => ?_⟩; rw [dist_eq_norm]
    rcases le_total m k with hmk | hkm
    · rw [norm_sub_rev]; exact (hdiff hmk).trans_lt (by have := hM₀ m hm; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this; exact this)
    · exact (hdiff hkm).trans_lt (by have := hM₀ k hk; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this; exact this)
  obtain ⟨Lval, hLval⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hEq : qcdTwoMesonStaticLightBulk N NfPairs β κ R n = Lval := hLval.limUnder_eq
  rw [hEq]; refine ⟨hLval, fun M => le_of_tendsto (hLval.sub_const _).norm ?_⟩
  exact Filter.eventually_atTop.mpr ⟨M, fun k hk => hdiff hk⟩

end StaticLightWalks

/-! ### 2. Exact Slab-to-Bulk Comparison & Leading-Order Hopping Evaluation -/

section SlabApproxAndLeading

lemma prodPath_succ_right {N : ℕ} {t : ℕ} (f : Fin (t + 1) → CompactSU N) :
    prodPath f = prodPath (fun k : Fin t => f k.castSucc) * f (Fin.last t) := by
  unfold prodPath; rw [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]

private lemma extendBoxSUN_mkLink4D' {N : ℕ} {L : Fin 4 → ℕ} (lo : SiteZ4) (U : Config4D N L)
    (v : Site4D L) (μ : Fin 4) (hv : (v μ).1 < L μ) :
    extendBoxSUN lo U (μ, embedSiteZ4 lo v) = U (mkLink4D v μ hv) := by
  have heq : embedLinkZ4 lo (mkLink4D v μ hv) = (μ, embedSiteZ4 lo v) := embedLinkZ4_eq lo (mkLink4D v μ hv)
  rw [← heq, extendBoxSUN_embedLinkZ4]

private lemma wilsonHopping_pow_eq_walk_sum {N : ℕ} {L : Fin 4 → ℕ} (lo : SiteZ4) (U : Config4D N L) :
    ∀ (m : ℕ) (y x : Site4D L), (∀ ρ : Fin 4, m ≤ (y ρ).1 ∧ (y ρ).1 + m ≤ L ρ) →
      ∀ (α β : Fin 4) (a b : Fin N), (wilsonHopping U ^ m) (y, α, a) (x, β, b) =
        ∑ s : Fin m → Fin 4 × Bool, if slWalkEnd (embedSiteZ4 lo y) s = embedSiteZ4 lo x then
          slWalkSpin s α β * (slWalkHol (extendBoxSUN lo U) (embedSiteZ4 lo y) s).1 a b else 0
  | 0, y, x, _, α, β, a, b => by
    have hxy : embedSiteZ4 lo y = embedSiteZ4 lo x ↔ y = x := ⟨fun h => funext fun ρ => Fin.ext (by have := congrFun h ρ; simp only [embedSiteZ4] at this; omega), fun h => h ▸ rfl⟩
    have h0 : ∀ s : Fin 0 → Fin 4 × Bool, slWalkEnd (embedSiteZ4 lo y) s = embedSiteZ4 lo y := fun _ => rfl
    rw [Fintype.sum_unique, h0, if_congr hxy rfl rfl]
    by_cases hyx : y = x
    · subst hyx
      rw [if_pos rfl]
      simp only [pow_zero, Matrix.one_apply, Prod.mk.injEq, true_and, slWalkSpin, slWalkHol, OneMemClass.coe_one]
      by_cases hα : α = β <;> by_cases ha : a = b <;> simp [hα, ha]
    · rw [if_neg hyx]; simp [pow_zero, hyx]
  | m + 1, y, x, hy, α, β, a, b => by
    rw [pow_succ', Matrix.mul_apply, Fintype.sum_prod_type]
    have hstep_site : ∀ d : Fin 4 × Bool, ∃ z : Site4D L, embedSiteZ4 lo z = slWalkStep (embedSiteZ4 lo y) d ∧ ∀ ρ, m ≤ (z ρ).1 ∧ (z ρ).1 + m ≤ L ρ := fun ⟨μ, dir⟩ => by
      have hμ := hy μ
      refine ⟨Function.update y μ ⟨if dir then (y μ).1 - 1 else (y μ).1 + 1, by cases dir <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega⟩, ?_, ?_⟩
      · funext ρ; by_cases h : ρ = μ
        · subst h; simp only [embedSiteZ4, slWalkStep, Function.update_self, ↓reduceIte]; cases dir <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
        · simp only [embedSiteZ4, slWalkStep, Function.update_of_ne h, h, ↓reduceIte]
      · intro ρ; by_cases h : ρ = μ
        · subst h; simp only [Function.update_self]; cases dir <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
        · simp only [Function.update_of_ne h]; have := hy ρ; omega
    have hH : ∀ z γ c, wilsonHopping U (y, α, a) (z, γ, c) = ∑ d : Fin 4 × Bool,
        if embedSiteZ4 lo z = slWalkStep (embedSiteZ4 lo y) d then slStepSpin d α γ * (slStepGauge (extendBoxSUN lo U) (embedSiteZ4 lo y) d).1 a c else 0 := fun z γ c => by
      simp only [wilsonHopping, Matrix.sum_apply, Fintype.sum_prod_type, Fintype.sum_bool]
      refine Finset.sum_congr rfl fun μ _ => ?_; simp only [wilsonHoppingDir]
      have hlt : (y μ).1 < L μ := by have := hy μ; omega
      have hpos : 0 < (y μ).1 := by have := hy μ; omega
      have hfwd : (if h : (y μ).1 < L μ then if z = step4D y μ h then ((1 - γE μ) α γ * (U (mkLink4D y μ h)).1 a c) else 0 else 0) =
          if embedSiteZ4 lo z = slWalkStep (embedSiteZ4 lo y) (μ, false) then slStepSpin (μ, false) α γ * (slStepGauge (extendBoxSUN lo U) (embedSiteZ4 lo y) (μ, false)).1 a c else 0 := by
        rw [dif_pos hlt]
        have hiff : z = step4D y μ hlt ↔ embedSiteZ4 lo z = slWalkStep (embedSiteZ4 lo y) (μ, false) := by
          constructor
          · intro hz; subst hz; funext ρ; by_cases h : ρ = μ
            · subst h; simp only [embedSiteZ4, slWalkStep, ↓reduceIte, Bool.false_eq_true, step4D_apply_self, Fin.val_mk]; omega
            · simp only [embedSiteZ4, slWalkStep, h, ↓reduceIte, step4D_apply_ne _ _ h]
          · intro hz; funext ρ; apply Fin.ext; have hρ := congrFun hz ρ; by_cases h : ρ = μ
            · subst h; simp only [embedSiteZ4, slWalkStep, ↓reduceIte, Bool.false_eq_true] at hρ; rw [step4D_apply_self]; dsimp only; omega
            · simp only [embedSiteZ4, slWalkStep, h, ↓reduceIte] at hρ; rw [step4D_apply_ne _ _ h]; omega
        rw [if_congr hiff rfl rfl]; split_ifs
        · simp only [slStepSpin, slStepGauge, slStepLink, Bool.false_eq_true, ↓reduceIte]; rw [extendBoxSUN_mkLink4D']
        · rfl
      have hbwd : (if h : (z μ).1 < L μ then if y = step4D z μ h then ((1 + γE μ) α γ * (star (U (mkLink4D z μ h)).1) a c) else 0 else 0) =
          if embedSiteZ4 lo z = slWalkStep (embedSiteZ4 lo y) (μ, true) then slStepSpin (μ, true) α γ * (slStepGauge (extendBoxSUN lo U) (embedSiteZ4 lo y) (μ, true)).1 a c else 0 := by
        by_cases hz : embedSiteZ4 lo z = slWalkStep (embedSiteZ4 lo y) (μ, true)
        · have hzlt : (z μ).1 < L μ := by have hμ := congrFun hz μ; simp only [embedSiteZ4, slWalkStep, ↓reduceIte] at hμ; omega
          have hyz : y = step4D z μ hzlt := by
            funext ρ; apply Fin.ext; have hρ := congrFun hz ρ; by_cases h : ρ = μ
            · subst h; simp only [embedSiteZ4, slWalkStep, ↓reduceIte] at hρ; rw [step4D_apply_self]; dsimp only; omega
            · simp only [embedSiteZ4, slWalkStep, h, ↓reduceIte] at hρ; rw [step4D_apply_ne _ _ h]; omega
          rw [dif_pos hzlt, if_pos hyz, if_pos hz]
          simp only [slStepSpin, slStepGauge, slStepLink, ↓reduceIte, ← hz]; rw [extendBoxSUN_mkLink4D']; rfl
        · rw [if_neg hz]; split_ifs with h1 h2
          · exfalso; apply hz; funext ρ; have hρ := congrArg Fin.val (congrFun h2 ρ); by_cases h : ρ = μ
            · subst h; rw [step4D_apply_self] at hρ; dsimp only at hρ; simp only [embedSiteZ4, slWalkStep, ↓reduceIte]; omega
            · rw [step4D_apply_ne _ _ h] at hρ; simp only [embedSiteZ4, slWalkStep, h, ↓reduceIte]; omega
          · rfl
          · rfl
      rw [hfwd, hbwd, add_comm]
    simp_rw [Fintype.sum_prod_type, hH, Finset.sum_mul]
    let F : (Fin 4 × Bool) → Site4D L → Fin 4 → Fin N → ℂ := fun d z γ c =>
      (if embedSiteZ4 lo z = slWalkStep (embedSiteZ4 lo y) d then slStepSpin d α γ * (slStepGauge (extendBoxSUN lo U) (embedSiteZ4 lo y) d).1 a c else 0) * (wilsonHopping U ^ m) (z, γ, c) (x, β, b)
    have hsw1 : (∑ z : Site4D L, ∑ γ : Fin 4, ∑ c : Fin N, ∑ d : Fin 4 × Bool, F d z γ c) =
        ∑ d : Fin 4 × Bool, ∑ z : Site4D L, ∑ γ : Fin 4, ∑ c : Fin N, F d z γ c := by
      calc (∑ z, ∑ γ, ∑ c, ∑ d, F d z γ c) = ∑ z, ∑ γ, ∑ d, ∑ c, F d z γ c := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ z, ∑ d, ∑ γ, ∑ c, F d z γ c := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ d, ∑ z, ∑ γ, ∑ c, F d z γ c := Finset.sum_comm
    rw [show (∑ z : Site4D L, ∑ γ : Fin 4, ∑ c : Fin N, ∑ d : Fin 4 × Bool, (if embedSiteZ4 lo z = slWalkStep (embedSiteZ4 lo y) d then slStepSpin d α γ * (slStepGauge (extendBoxSUN lo U) (embedSiteZ4 lo y) d).1 a c else 0) * (wilsonHopping U ^ m) (z, γ, c) (x, β, b)) =
        ∑ d : Fin 4 × Bool, ∑ z : Site4D L, ∑ γ : Fin 4, ∑ c : Fin N, F d z γ c from hsw1]
    dsimp only [F]
    have hsplit : (∑ s : Fin (m + 1) → Fin 4 × Bool, if slWalkEnd (embedSiteZ4 lo y) s = embedSiteZ4 lo x then slWalkSpin s α β * (slWalkHol (extendBoxSUN lo U) (embedSiteZ4 lo y) s).1 a b else 0) =
        ∑ d : Fin 4 × Bool, ∑ t : Fin m → Fin 4 × Bool, if slWalkEnd (slWalkStep (embedSiteZ4 lo y) d) t = embedSiteZ4 lo x then (slStepSpin d * slWalkSpin t) α β * (slStepGauge (extendBoxSUN lo U) (embedSiteZ4 lo y) d * slWalkHol (extendBoxSUN lo U) (slWalkStep (embedSiteZ4 lo y) d) t).1 a b else 0 := by
      let eqv : (Fin 4 × Bool) × (Fin m → Fin 4 × Bool) ≃ (Fin (m + 1) → Fin 4 × Bool) :=
        ⟨fun p => Fin.cons p.1 p.2, fun s => (s 0, Fin.tail s), fun ⟨d, t⟩ => Prod.ext rfl (funext fun _ => rfl), fun s => funext fun i => Fin.cases rfl (fun _ => rfl) i⟩
      rw [← Equiv.sum_comp eqv, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun t _ => ?_
      simp [eqv, slWalkEnd, slWalkSpin, slWalkHol]
    rw [hsplit]; refine Finset.sum_congr rfl fun d _ => ?_
    obtain ⟨z₀, hz₀, hz₀_in⟩ := hstep_site d
    have hun : ∀ z : Site4D L, embedSiteZ4 lo z = slWalkStep (embedSiteZ4 lo y) d ↔ z = z₀ := fun z => by
      rw [← hz₀]; exact ⟨fun h => funext fun ρ => Fin.ext (by have := congrFun h ρ; simp only [embedSiteZ4] at this; omega), fun h => h ▸ rfl⟩
    rw [Finset.sum_eq_single z₀ (fun z _ hne => by simp [(hun z).not.mpr hne]) (fun hm => absurd (Finset.mem_univ _) hm)]
    simp_rw [if_pos hz₀, wilsonHopping_pow_eq_walk_sum lo U m z₀ x hz₀_in, hz₀, Finset.mul_sum]
    let G : (Fin m → Fin 4 × Bool) → Fin 4 → Fin N → ℂ := fun t γ c =>
      slStepSpin d α γ * (slStepGauge (extendBoxSUN lo U) (embedSiteZ4 lo y) d).1 a c *
        if slWalkEnd (slWalkStep (embedSiteZ4 lo y) d) t = embedSiteZ4 lo x then slWalkSpin t γ β * (slWalkHol (extendBoxSUN lo U) (slWalkStep (embedSiteZ4 lo y) d) t).1 c b else 0
    have hsw2 : (∑ γ : Fin 4, ∑ c : Fin N, ∑ t : Fin m → Fin 4 × Bool, G t γ c) =
        ∑ t : Fin m → Fin 4 × Bool, ∑ γ : Fin 4, ∑ c : Fin N, G t γ c :=
      (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm
    change (∑ γ : Fin 4, ∑ c : Fin N, ∑ t : Fin m → Fin 4 × Bool, G t γ c) = _
    rw [hsw2]; dsimp only [G]
    refine Finset.sum_congr rfl fun t _ => ?_; split_ifs
    · simp only [Matrix.mul_apply, Submonoid.coe_mul, Finset.sum_mul, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun c _ => by ring
    · simp

lemma fullCrossTempLine_eq_tempLineZ4 {N Lx Ly Lz T : ℕ} (lo : SiteZ4) (U : Config4D N (symL4 Lx Ly Lz T))
    (e : CrossLink4D Lx Ly Lz T) (t₁ t₂ : ℕ) (h₁ : t₁ ≤ T) (h₂ : t₂ ≤ T) :
    fullCrossTempLine U e t₁ t₂ h₁ h₂ = tempLineZ4 (extendBoxSUN lo U) (embedSiteZ4 lo (reflectSite4D (posSiteAbove e t₁ h₁).1)) (t₁ + t₂ + 1) := by
  have hsite_pos : ∀ k : ℕ, (hk : k ≤ T) → embedSiteZ4 lo (posSiteAbove e k hk).1 = siteStep3 (embedSiteZ4 lo (linkSrc4D e.1)) (k + 1) := fun k hk => by
    funext ρ; by_cases h3 : ρ = 3
    · subst h3; have he3 : (linkSrc4D e.1 3).1 = T := e.2.2; simp [embedSiteZ4, siteStep3, posSiteAbove, he3]; omega
    · have : (linkDst4D e.1 ρ).1 = (linkSrc4D e.1 ρ).1 := by rcases e with ⟨⟨μ, ⟨v, hv⟩⟩, hμ, _⟩; dsimp only at hμ; subst hμ; simp [linkDst4D, linkSrc4D, step4D, h3]
      simp [embedSiteZ4, siteStep3, posSiteAbove, h3, this]
  have hsite_neg : ∀ k : ℕ, (hk : k ≤ T) → siteStep3 (embedSiteZ4 lo (reflectSite4D (posSiteAbove e k hk).1)) k = embedSiteZ4 lo (linkSrc4D e.1) := fun k hk => by
    funext ρ; by_cases h3 : ρ = 3
    · subst h3; have he3 : (linkSrc4D e.1 3).1 = T := e.2.2
      have href : (reflectSite4D (posSiteAbove e k hk).1 3).1 = T - k := by show 2 * T + 1 - (T + 1 + k) = T - k; omega
      simp only [embedSiteZ4, siteStep3, ↓reduceIte, he3, href]; omega
    · have href : (reflectSite4D (posSiteAbove e k hk).1 ρ).1 = (linkSrc4D e.1 ρ).1 := by rcases e with ⟨⟨μ, ⟨v, hv⟩⟩, hμ, _⟩; dsimp only at hμ; subst hμ; simp [reflectSite4D, posSiteAbove, linkDst4D, linkSrc4D, step4D, h3]
      simp only [embedSiteZ4, siteStep3, h3, ↓reduceIte, href]
  have hpos : ∀ (t : ℕ) (ht : t ≤ T), posTempLine U e t ht = tempLineZ4 (extendBoxSUN lo U) (siteStep3 (embedSiteZ4 lo (linkSrc4D e.1)) 1) t := by
    intro t; induction t with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk; unfold posTempLine; rw [prodPath_succ_right]; change posTempLine U e k (by omega) * U (mkLink4D (posSiteAbove e k (by omega)).1 3 (posSiteAbove_lt_symL4 e (by omega))) = _
      rw [ih (by omega), tempLineZ4, siteStep3_add, add_comm 1 k, ← hsite_pos k (by omega), extendBoxSUN_mkLink4D']
  have hneg : ∀ (t : ℕ) (ht : t ≤ T), (posTempLine (reflectConfigSUN4D U) e t ht)⁻¹ = tempLineZ4 (extendBoxSUN lo U) (embedSiteZ4 lo (reflectSite4D (posSiteAbove e t ht).1)) t := by
    intro t; induction t with
    | zero => intro _; simp [posTempLine, prodPath, tempLineZ4]
    | succ k ih =>
      intro hk; unfold posTempLine; rw [prodPath_succ_right, mul_inv_rev]; change (reflectConfigSUN4D U (mkLink4D (posSiteAbove e k (by omega)).1 3 (posSiteAbove_lt_symL4 e (by omega))))⁻¹ * (posTempLine (reflectConfigSUN4D U) e k (by omega))⁻¹ = _
      rw [ih (by omega)]
      have hlink : (reflectConfigSUN4D U (mkLink4D (posSiteAbove e k (by omega)).1 3 (posSiteAbove_lt_symL4 e (by omega))))⁻¹ =
          extendBoxSUN lo U (3, embedSiteZ4 lo (reflectSite4D (posSiteAbove e (k + 1) hk).1)) := by
        have href_lt : (reflectSite4D (posSiteAbove e (k + 1) hk).1 3).1 < symL4 Lx Ly Lz T 3 := by show 2 * T + 1 - (T + 1 + (k + 1)) < 2 * T + 1; omega
        have hte_eq : reflectTimeEdge4D (posSiteAbove e k (by omega)).1 (posSiteAbove_lt_symL4 e (by omega)) = reflectSite4D (posSiteAbove e (k + 1) hk).1 := by
          funext ρ; apply Fin.ext; by_cases h3 : ρ = 3
          · subst h3; show 2 * T - (T + 1 + k) = 2 * T + 1 - (T + 1 + (k + 1)); omega
          · simp [reflectTimeEdge4D, reflectSite4D, posSiteAbove, h3]
        have href_inv : (reflectConfigSUN4D U (mkLink4D (posSiteAbove e k (by omega)).1 3 (posSiteAbove_lt_symL4 e (by omega))))⁻¹ =
            U (mkLink4D (reflectTimeEdge4D (posSiteAbove e k (by omega)).1 (posSiteAbove_lt_symL4 e (by omega))) 3 (by show 2 * T - (T + 1 + k) < 2 * T + 1; omega)) := by
          change (U (mkLink4D (reflectTimeEdge4D _ _) 3 _))⁻¹⁻¹ = _; exact inv_inv _
        rw [href_inv, show mkLink4D (reflectTimeEdge4D (posSiteAbove e k (by omega)).1 (posSiteAbove_lt_symL4 e (by omega))) 3 (by show 2 * T - (T + 1 + k) < 2 * T + 1; omega) =
          mkLink4D (reflectSite4D (posSiteAbove e (k + 1) hk).1) 3 href_lt from Sigma.ext rfl (heq_of_eq (Subtype.ext hte_eq)), extendBoxSUN_mkLink4D']
      have hstep1 : siteStep3 (embedSiteZ4 lo (reflectSite4D (posSiteAbove e (k + 1) hk).1)) 1 = embedSiteZ4 lo (reflectSite4D (posSiteAbove e k (by omega)).1) := by
        funext ρ; by_cases h3 : ρ = 3
        · subst h3; simp only [embedSiteZ4, siteStep3, ↓reduceIte]
          have h1 : (reflectSite4D (posSiteAbove e (k + 1) hk).1 3).1 = 2 * T + 1 - (T + 1 + (k + 1)) := rfl
          have h2 : (reflectSite4D (posSiteAbove e k (by omega)).1 3).1 = 2 * T + 1 - (T + 1 + k) := rfl
          rw [h1, h2]; omega
        · simp [embedSiteZ4, siteStep3, reflectSite4D, posSiteAbove, h3]
      have htl1 : tempLineZ4 (extendBoxSUN lo U) (embedSiteZ4 lo (reflectSite4D (posSiteAbove e (k + 1) hk).1)) 1 =
          extendBoxSUN lo U (3, embedSiteZ4 lo (reflectSite4D (posSiteAbove e (k + 1) hk).1)) := by
        simp only [tempLineZ4, one_mul]; congr 1
        exact Prod.ext rfl (funext fun ρ => by by_cases h : ρ = 3 <;> simp [siteStep3, h])
      rw [hlink, ← hstep1, ← htl1, tempLineZ4_add, add_comm 1 k]
  unfold fullCrossTempLine; rw [hneg t₁ h₁, hpos t₂ h₂]
  have he_ext : U e.1 = extendBoxSUN lo U (3, embedSiteZ4 lo (linkSrc4D e.1)) := by
    rcases e with ⟨⟨μ, ⟨v, hv⟩⟩, hμ, _⟩; dsimp only at hμ; subst hμ; exact (extendBoxSUN_mkLink4D' lo U v 3 hv).symm
  rw [he_ext, ← hsite_neg t₁ h₁]
  have h1 : tempLineZ4 (extendBoxSUN lo U) (embedSiteZ4 lo (reflectSite4D (posSiteAbove e t₁ h₁).1)) t₁ *
      extendBoxSUN lo U (3, siteStep3 (embedSiteZ4 lo (reflectSite4D (posSiteAbove e t₁ h₁).1)) t₁) =
      tempLineZ4 (extendBoxSUN lo U) (embedSiteZ4 lo (reflectSite4D (posSiteAbove e t₁ h₁).1)) (t₁ + 1) := rfl
  rw [h1, siteStep3_add, tempLineZ4_add, show t₁ + 1 + t₂ = t₁ + t₂ + 1 by omega]

lemma norm_matrix_entry_le_matOp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (i j : ι) : ‖A i j‖ ≤ ‖matOp A‖ := by
  let v : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun k : ι => if k = j then (1 : ℂ) else 0)
  have hv_norm : ‖v‖ ≤ 1 := by
    have hsq : ‖v‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single j (fun k _ hk => by simp [v, hk]) (fun hm => absurd (Finset.mem_univ j) hm)]; simp [v]
    nlinarith [norm_nonneg v]
  have hv_app : (matOp A v).ofLp i = A i j := by
    change ∑ k : ι, A i k * (if k = j then (1 : ℂ) else 0) = A i j
    rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (fun hm => absurd (Finset.mem_univ j) hm)]; simp
  calc ‖A i j‖ = ‖(matOp A v).ofLp i‖ := by rw [hv_app]
    _ ≤ ‖matOp A v‖ := PiLp.norm_apply_le _ i
    _ ≤ ‖matOp A‖ * ‖v‖ := (matOp A).le_opNorm v
    _ ≤ ‖matOp A‖ := by nlinarith [norm_nonneg (matOp A)]

private lemma norm_neumann_tail_entry_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (c : ℂ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hnorm : ‖c • matOp A‖ ≤ r) (hsum : HasSum (fun n : ℕ => (c • matOp A) ^ n) (matOp B))
    (i j : ι) (M : ℕ) :
    ‖B i j - ∑ m ∈ Finset.range M, c ^ m * (A ^ m) i j‖ ≤ r ^ M / (1 - r) := by
  have hpow_op : ∀ m : ℕ, (c • matOp A) ^ m = matOp ((c ^ m) • (A ^ m)) := fun m => by
    induction m with
    | zero => simp [matOp_one]
    | succ k ih => rw [pow_succ, ih, ← matOp_smul, ← matOp_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ, pow_succ]
  let P : Matrix ι ι ℂ := ∑ m ∈ Finset.range M, (c ^ m) • (A ^ m)
  have hmatP : matOp P = ∑ m ∈ Finset.range M, (c • matOp A) ^ m := by
    simp only [P, hpow_op]; clear hpow_op
    induction (Finset.range M) using Finset.cons_induction with
    | empty => ext v k; simp [matOp_apply]
    | cons m s hm ih => rw [Finset.sum_cons, Finset.sum_cons, matOp_add, ih]
  have hdiff_mat : matOp (B - P) = matOp B - ∑ m ∈ Finset.range M, (c • matOp A) ^ m := by
    rw [← hmatP, sub_eq_add_neg, sub_eq_add_neg, matOp_add]; congr 1; ext v k; simp [matOp_apply, Matrix.neg_mulVec]
  have hdiff_sum : HasSum (fun k : ℕ => (c • matOp A) ^ (k + M)) (matOp B - ∑ m ∈ Finset.range M, (c • matOp A) ^ m) :=
    (hasSum_nat_add_iff' M).mpr hsum
  have hterm_le : ∀ k : ℕ, ‖(c • matOp A) ^ (k + M)‖ ≤ r ^ (k + M) := fun k => by
    by_cases h0 : k + M = 0
    · rw [h0, pow_zero, pow_zero]; exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp
    · exact (norm_pow_le' (c • matOp A) (Nat.pos_of_ne_zero h0)).trans (pow_le_pow_left₀ (norm_nonneg _) hnorm _)
  have hgeom : HasSum (fun k : ℕ => r ^ (k + M)) (r ^ M / (1 - r)) := by
    simp_rw [pow_add, div_eq_mul_inv]; rw [mul_comm]; exact (hasSum_geometric_of_lt_one hr0 hr1).mul_right (r ^ M)
  have hsm : Summable fun k : ℕ => ‖(c • matOp A) ^ (k + M)‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hgeom.summable
  have hop_le : ‖matOp (B - P)‖ ≤ r ^ M / (1 - r) := by
    rw [hdiff_mat, ← hdiff_sum.tsum_eq, ← hgeom.tsum_eq]
    exact (norm_tsum_le_tsum_norm hsm).trans (Summable.tsum_le_tsum hterm_le hsm hgeom.summable)
  have hentry : (B - P) i j = B i j - ∑ m ∈ Finset.range M, c ^ m * (A ^ m) i j := by simp [P, Matrix.sum_apply]
  rw [← hentry]; exact (norm_matrix_entry_le_matOp (B - P) i j).trans hop_le

private lemma norm_wilsonDirac_inv_sub_trunc_le {N : ℕ} {L : Fin 4 → ℕ} (U : Config4D N L)
    {κ : ℝ} (hκ : |κ| < 1 / 8) (y x : Site4D L) (a b : Fin N) (M : ℕ) :
    ‖(wilsonDirac U κ)⁻¹ (y, 0, b) (x, 0, a) - ∑ m ∈ Finset.range M, (κ : ℂ) ^ m * (wilsonHopping U ^ m) (y, 0, b) (x, 0, a)‖ ≤
      (8 * |κ|) ^ M / (1 - 8 * |κ|) :=
  norm_neumann_tail_entry_le (wilsonHopping U) (wilsonDirac U κ)⁻¹ (κ : ℂ) (by positivity) (by linarith)
    (kappa_wilsonHopping_opNorm_le U κ) (wilsonDirac_inv_hasSum U hκ) (y, 0, b) (x, 0, a) M

theorem norm_staticLightSlab_sub_trunc_le {N Lx Ly Lz T : ℕ} (lo : SiteZ4) (U : Config4D N (symL4 Lx Ly Lz T))
    {κ : ℝ} (hκ : |κ| < 1 / 8) (e : CrossLink4D Lx Ly Lz T) (t₁ t₂ M : ℕ) (h₁ : t₁ ≤ T) (h₂ : t₂ ≤ T)
    (hmar : ∀ ρ : Fin 4, M ≤ ((posSiteAbove e t₂ h₂).1 ρ).1 ∧ ((posSiteAbove e t₂ h₂).1 ρ).1 + M ≤ symL4 Lx Ly Lz T ρ) :
    ‖staticLightSlab U κ e t₁ t₂ h₁ h₂ - staticLightTrunc N κ (embedSiteZ4 lo (reflectSite4D (posSiteAbove e t₁ h₁).1)) (t₁ + t₂ + 1) M (extendBoxSUN lo U)‖ ≤
      (N : ℝ) ^ 2 * ((8 * |κ|) ^ M / (1 - 8 * |κ|)) := by
  let y := (posSiteAbove e t₂ h₂).1; let x := reflectSite4D (posSiteAbove e t₁ h₁).1
  have hy_eq : embedSiteZ4 lo y = siteStep3 (embedSiteZ4 lo x) (t₁ + t₂ + 1) := by
    funext ρ; by_cases h3 : ρ = 3
    · subst h3; simp only [embedSiteZ4, siteStep3, ↓reduceIte]
      have hy3 : (y 3).1 = T + 1 + t₂ := rfl; have hx3 : (x 3).1 = 2 * T + 1 - (T + 1 + t₁) := rfl
      rw [hy3, hx3]; omega
    · simp [y, x, embedSiteZ4, siteStep3, reflectSite4D, posSiteAbove, h3]
  have htrunc_eq : staticLightTrunc N κ (embedSiteZ4 lo x) (t₁ + t₂ + 1) M (extendBoxSUN lo U) =
      ∑ a : Fin N, ∑ b : Fin N, (fullCrossTempLine U e t₁ t₂ h₁ h₂).1 a b * ∑ m ∈ Finset.range M, (κ : ℂ) ^ m * (wilsonHopping U ^ m) (y, 0, b) (x, 0, a) := by
    rw [fullCrossTempLine_eq_tempLineZ4 lo U e t₁ t₂ h₁ h₂]; unfold staticLightTrunc staticLightStepTerm
    have hR : (∑ a : Fin N, ∑ b : Fin N, (tempLineZ4 (extendBoxSUN lo U) (embedSiteZ4 lo x) (t₁ + t₂ + 1)).1 a b *
        ∑ m ∈ Finset.range M, (κ : ℂ) ^ m * (wilsonHopping U ^ m) (y, 0, b) (x, 0, a)) =
        ∑ m ∈ Finset.range M, ∑ a : Fin N, ∑ b : Fin N, (tempLineZ4 (extendBoxSUN lo U) (embedSiteZ4 lo x) (t₁ + t₂ + 1)).1 a b *
          ((κ : ℂ) ^ m * (wilsonHopping U ^ m) (y, 0, b) (x, 0, a)) := by
      simp_rw [Finset.mul_sum]
      trans ∑ a : Fin N, ∑ m ∈ Finset.range M, ∑ b : Fin N, (tempLineZ4 (extendBoxSUN lo U) (embedSiteZ4 lo x) (t₁ + t₂ + 1)).1 a b * ((κ : ℂ) ^ m * (wilsonHopping U ^ m) (y, 0, b) (x, 0, a))
      · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      exact Finset.sum_comm
    rw [hR]; refine Finset.sum_congr rfl fun m hm => ?_
    have hmM : m < M := Finset.mem_range.mp hm
    have hmar' : ∀ ρ : Fin 4, m ≤ (y ρ).1 ∧ (y ρ).1 + m ≤ symL4 Lx Ly Lz T ρ := fun ρ => by
      have h1 := (hmar ρ).1; have h2 := (hmar ρ).2
      exact ⟨by change m ≤ ((posSiteAbove e t₂ h₂).1 ρ).1; omega, by change ((posSiteAbove e t₂ h₂).1 ρ).1 + m ≤ _; omega⟩
    simp_rw [wilsonHopping_pow_eq_walk_sum lo U m y x hmar' 0 0, hy_eq]
    simp_rw [Finset.mul_sum]
    have hsw : ∀ (f : Fin N → Fin N → (Fin m → Fin 4 × Bool) → ℂ), (∑ a, ∑ b, ∑ s, f a b s) = ∑ s, ∑ a, ∑ b, f a b s := fun f => by
      trans ∑ a, ∑ s, ∑ b, f a b s; · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      exact Finset.sum_comm
    rw [hsw]; refine Finset.sum_congr rfl fun s _ => ?_; split_ifs
    · simp only [Matrix.trace, Matrix.diag_apply, Submonoid.coe_mul, Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    · simp
  rw [htrunc_eq]; unfold staticLightSlab; simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  calc ‖∑ a : Fin N, ∑ b : Fin N, (fullCrossTempLine U e t₁ t₂ h₁ h₂).1 a b * ((wilsonDirac U κ)⁻¹ (y, 0, b) (x, 0, a) - ∑ m ∈ Finset.range M, (κ : ℂ) ^ m * (wilsonHopping U ^ m) (y, 0, b) (x, 0, a))‖
      ≤ ∑ a : Fin N, ∑ b : Fin N, ‖(fullCrossTempLine U e t₁ t₂ h₁ h₂).1 a b‖ * ‖(wilsonDirac U κ)⁻¹ (y, 0, b) (x, 0, a) - ∑ m ∈ Finset.range M, (κ : ℂ) ^ m * (wilsonHopping U ^ m) (y, 0, b) (x, 0, a)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _))
    _ ≤ ∑ _a : Fin N, ∑ _b : Fin N, (1 : ℝ) * ((8 * |κ|) ^ M / (1 - 8 * |κ|)) :=
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => mul_le_mul (norm_suN_entry_le_one N _ a b) (norm_wilsonDirac_inv_sub_trunc_le U hκ y x a b M) (norm_nonneg _) zero_le_one
    _ = (N : ℝ) ^ 2 * ((8 * |κ|) ^ M / (1 - 8 * |κ|)) := by simp [sq]; ring

end SlabApproxAndLeading

end
end EverythingIsALie.LatticeGauge.WilsonFermions4D
