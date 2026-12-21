/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Continuum.SUNAxialGauge

/-!
# Exact All-`N` 2D `SU(N)` Wilson-Loop Area Law

Builds on the exact axial-gauge and plaquette-variable reduction in `YangMills2DSUNAxialGauge`
together with fundamental matrix-entry diagonalization (`linkTransfer_fund_entry` and
`fundEigenvalue_bounds` from `LatticeSUNTemporalTransfer`) to prove the exact all-`N` (`N ≥ 2`),
all-`β > 0` 2D `SU(N)` rectangular Wilson-loop area law on any finite open grid `Lx × Ly`:

`rectWilsonLoopExpectation N Lx Ly x₀ y₀ R T hx hy β = (fundEigenvalue N β) ^ (R * T)`
`= exp(-suNStringTension N β * (R * T))`

with strictly positive string tension `suNStringTension N β = -log(fundEigenvalue N β) > 0` and
universal lower bound `suNStringTension N β ≥ -log(1 - exp(-2 β))`.
-/

namespace EverythingIsALie.YangMills2D.GrossWittenWadia
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open scoped BigOperators Matrix Real ENNReal
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SUND4 EverythingIsALie.LatticeGauge.SUNTemporal
open MeasureTheory

noncomputable section

private lemma integral_ofReal_c' {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → ℝ) :
    ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) := integral_ofReal

private lemma suN_one_val (N : ℕ) : (1 : CompactSU N).1 = (1 : Matrix (Fin N) (Fin N) ℂ) := rfl
private lemma suN_mul_val {N : ℕ} (A B : CompactSU N) : (A * B).1 = A.1 * B.1 := rfl

private lemma integral_pi_factor_coord {α : Type*} [MeasurableSpace α] [Nonempty α]
    (ν : Measure α) [IsProbabilityMeasure ν] {n : ℕ} (p : Fin (n + 1)) (k f : α → ℂ)
    (hk : ∫ a, k a ∂ν = 1) (g : (Fin (n + 1) → α) → ℂ) (hg : ∀ u a, g (Function.update u p a) = g u) :
    ∫ u, ((∏ y ∈ Finset.univ.erase p, k (u y)) * f (u p)) * g u ∂(Measure.pi fun _ : Fin (n + 1) => ν) =
      (∫ a, f a ∂ν) * ∫ u, (∏ y : Fin (n + 1), k (u y)) * g u ∂(Measure.pi fun _ : Fin (n + 1) => ν) := by
  let e_p := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) p
  have hmp_p := MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => ν) p
  let a₀ : α := Classical.arbitrary α
  let g₂ (w : Fin n → α) : ℂ := (∏ r : Fin n, k (w r)) * g (e_p.symm (a₀, w))
  have hprod (u : Fin (n + 1) → α) : ∏ y ∈ Finset.univ.erase p, k (u y) = ∏ r : Fin n, k ((e_p u).2 r) :=
    (Finset.prod_bij (fun r _ => p.succAbove r)
      (fun r _ => Finset.mem_erase.mpr ⟨Fin.succAbove_ne p r, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => Fin.succAbove_right_injective h)
      (fun y hy => let ⟨r, hr⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hy).1; ⟨r, Finset.mem_univ _, hr⟩)
      (fun _ _ => rfl)).symm
  have hg_eq (u : Fin (n + 1) → α) : g u = g (e_p.symm (a₀, (e_p u).2)) := by
    have hu : u = Function.update (e_p.symm (a₀, (e_p u).2)) p (u p) := by
      funext y; by_cases hy : y = p
      · subst hy; simp
      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hy
        simp only [Function.update_of_ne hy, e_p, MeasurableEquiv.piFinSuccAbove_apply,
          MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
          Fin.insertNth_apply_succAbove]
        rfl
    conv_lhs => rw [hu]; exact hg _ _
  have hlhs : ∀ u, ((∏ y ∈ Finset.univ.erase p, k (u y)) * f (u p)) * g u = f (e_p u).1 * g₂ (e_p u).2 := fun u => by
    dsimp only [g₂]; rw [hprod u, hg_eq u]; change _ = f (u p) * _; ring
  have hrhs : ∀ u, (∏ y : Fin (n + 1), k (u y)) * g u = k (e_p u).1 * g₂ (e_p u).2 := fun u => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p), mul_assoc]; dsimp only [g₂]; rw [hprod u, hg_eq u]; rfl
  simp_rw [hlhs, hrhs]
  rw [hmp_p.integral_comp' (g := fun z => f z.1 * g₂ z.2), integral_prod_mul,
    hmp_p.integral_comp' (g := fun z => k z.1 * g₂ z.2), integral_prod_mul, hk, one_mul]

private def colBlock {N Ly : ℕ} (u : Fin Ly → CompactSU N) (y₀ : ℕ) : (T : ℕ) → y₀ + T ≤ Ly → CompactSU N
  | 0, _ => 1
  | T + 1, hT => colBlock u y₀ T (by omega) * u ⟨y₀ + T, by omega⟩

private lemma colPref_add {N Ly : ℕ} (u : Fin Ly → CompactSU N) (y₀ : ℕ) :
    ∀ (T : ℕ) (hT : y₀ + T ≤ Ly), colPref u (y₀ + T) hT = colPref u y₀ (by omega) * colBlock u y₀ T hT
  | 0, _ => by simp [colBlock]
  | T + 1, hT => by
    have h1 : y₀ + (T + 1) = (y₀ + T) + 1 := by omega
    have hstep : colPref u (y₀ + (T + 1)) hT = colPref u (y₀ + T) (by omega) * u ⟨y₀ + T, by omega⟩ := by
      generalize_proofs hp1; revert hT; rw [h1]; intro hT; rfl
    rw [hstep, colBlock, colPref_add u y₀ T (by omega), mul_assoc]

private lemma colBlock_update_of_ge {N Ly : ℕ} (u : Fin Ly → CompactSU N) (p : Fin Ly) (a : CompactSU N) (y₀ : ℕ) :
    ∀ (T : ℕ) (hT : y₀ + T ≤ Ly), y₀ + T ≤ p.1 → colBlock (Function.update u p a) y₀ T hT = colBlock u y₀ T hT
  | 0, _, _ => rfl
  | T + 1, hT, hle => by
    rw [colBlock, colBlock, colBlock_update_of_ge u p a y₀ T (by omega) (by omega),
      Function.update_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]

private lemma continuous_colBlock (N Ly y₀ : ℕ) :
    ∀ (T : ℕ) (hT : y₀ + T ≤ Ly), Continuous (fun u : Fin Ly → CompactSU N => colBlock u y₀ T hT)
  | 0, _ => continuous_const
  | T + 1, hT => (continuous_colBlock N Ly y₀ T (by omega)).mul (continuous_apply _)

private lemma integral_colBlock_entry {N : ℕ} (hN : 2 ≤ N) {Ly : ℕ} (β : ℝ) (y₀ : ℕ) :
    ∀ (T : ℕ) (hT : y₀ + T ≤ Ly) (i j : Fin N),
      ∫ u : Fin Ly → CompactSU N, (∏ y : Fin Ly, (linkKernel N β 1 (u y) : ℂ)) * (colBlock u y₀ T hT).1 i j
          ∂(Measure.pi fun _ : Fin Ly => suNHaarMeasure N) =
        (fundEigenvalue N β : ℂ) ^ T * (1 : Matrix (Fin N) (Fin N) ℂ) i j := by
  intro T; induction T with
  | zero =>
    intro _ i j
    simp only [colBlock, pow_zero, one_mul, suN_one_val, integral_mul_const]
    rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin Ly => suNHaarMeasure N) (fun _ W => (linkKernel N β 1 W : ℂ))]
    have h1 : ∫ x : CompactSU N, (linkKernel N β 1 x : ℂ) ∂(suNHaarMeasure N) = 1 := by
      rw [integral_ofReal_c', linkKernel_integral, Complex.ofReal_one]
    simp [h1]
  | succ T ih =>
    intro hT i j
    cases Ly with | zero => omega | succ Ly' =>
      let p : Fin (Ly' + 1) := ⟨y₀ + T, by omega⟩
      have hsplit : ∀ u : Fin (Ly' + 1) → CompactSU N,
          (∏ y : Fin (Ly' + 1), (linkKernel N β 1 (u y) : ℂ)) * (colBlock u y₀ (T + 1) hT).1 i j =
            ∑ k : Fin N, ((∏ y ∈ Finset.univ.erase p, (linkKernel N β 1 (u y) : ℂ)) *
              ((linkKernel N β 1 (u p) : ℂ) * (u p).1 k j)) * (colBlock u y₀ T (by omega)).1 i k := fun u => by
        rw [colBlock, ← Finset.mul_prod_erase _ _ (Finset.mem_univ p), suN_mul_val, Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [hsplit]
      have hcont_k (k : Fin N) : Continuous (fun u : Fin (Ly' + 1) → CompactSU N =>
          ((∏ y ∈ Finset.univ.erase p, (linkKernel N β 1 (u y) : ℂ)) *
            ((linkKernel N β 1 (u p) : ℂ) * (u p).1 k j)) * (colBlock u y₀ T (by omega)).1 i k) :=
        ((continuous_finsetProd _ fun y _ => Complex.continuous_ofReal.comp
          ((continuous_linkKernel_right N β 1).comp (continuous_apply y))).mul
          ((Complex.continuous_ofReal.comp ((continuous_linkKernel_right N β 1).comp (continuous_apply p))).mul
            ((continuous_suN_entry N k j).comp (continuous_apply p)))).mul
          ((continuous_suN_entry N i k).comp (continuous_colBlock N (Ly' + 1) y₀ T (by omega)))
      rw [integral_finsetSum _ fun k _ => (hcont_k k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
      have hk1 : ∫ a : CompactSU N, (linkKernel N β 1 a : ℂ) ∂(suNHaarMeasure N) = 1 := by
        rw [integral_ofReal_c', linkKernel_integral, Complex.ofReal_one]
      have hterm (k : Fin N) :
          ∫ u : Fin (Ly' + 1) → CompactSU N,
            ((∏ y ∈ Finset.univ.erase p, (linkKernel N β 1 (u y) : ℂ)) *
              ((linkKernel N β 1 (u p) : ℂ) * (u p).1 k j)) * (colBlock u y₀ T (by omega)).1 i k
              ∂(Measure.pi fun _ : Fin (Ly' + 1) => suNHaarMeasure N) =
            ((fundEigenvalue N β : ℂ) * (1 : Matrix (Fin N) (Fin N) ℂ) k j) *
              ((fundEigenvalue N β : ℂ) ^ T * (1 : Matrix (Fin N) (Fin N) ℂ) i k) := by
        rw [integral_pi_factor_coord (suNHaarMeasure N) p (fun a => (linkKernel N β 1 a : ℂ))
          (fun a => (linkKernel N β 1 a : ℂ) * a.1 k j) hk1 (fun u => (colBlock u y₀ T (by omega)).1 i k)
          (fun u a => by rw [colBlock_update_of_ge u p a y₀ T (by omega) (le_refl _)]),
          linkTransfer_fund_entry hN β 1 k j, ih (by omega) i k, suN_one_val]
      simp_rw [hterm, pow_succ']
      by_cases hij : i = j
      · subst hij; rw [Finset.sum_eq_single i (fun k _ hki => by simp [Matrix.one_apply, hki])
          (fun hm => absurd (Finset.mem_univ _) hm)]; simp
      · rw [Finset.sum_eq_zero fun k _ => by
          by_cases hki : i = k
          · subst hki; simp [hij]
          · simp [hki]]
        simp [hij]

private lemma hSeg_congr_lt {N Lx Ly : ℕ} (H₁ H₂ : HLink Lx Ly → CompactSU N) (y : Fin (Ly + 1)) (x₀ : ℕ) :
    ∀ (R : ℕ) (hx : x₀ + R ≤ Lx), (∀ i : Fin Lx, i.1 < x₀ + R → H₁ (i, y) = H₂ (i, y)) →
      hSeg H₁ y x₀ R hx = hSeg H₂ y x₀ R hx := by
  intro R; induction R with
  | zero => intro _ _; rfl
  | succ R ih =>
    intro hx h
    rw [hSeg, hSeg, ih (by omega) (fun i hi => h i (by omega)), h ⟨x₀ + R, by omega⟩ (by dsimp; omega)]

private lemma hSeg_axial_update_of_ge {N Lx Ly : ℕ} (U : Fin Lx → Fin Ly → CompactSU N)
    (q : Fin Lx) (col : Fin Ly → CompactSU N) (y : Fin (Ly + 1)) (x₀ R : ℕ) (hx : x₀ + R ≤ Lx)
    (hle : x₀ + R ≤ q.1) :
    hSeg (axialFromPlaq (Function.update U q col)).1 y x₀ R hx = hSeg (axialFromPlaq U).1 y x₀ R hx :=
  hSeg_congr_lt _ _ y x₀ R hx fun i hi => by
    rw [axialFromPlaq_H_eq, axialFromPlaq_H_eq,
      Function.update_of_ne (fun h => by have := congrArg Fin.val h; omega)]

private lemma continuous_axialFromPlaq (N Lx Ly : ℕ) :
    Continuous (fun U : Fin Lx → Fin Ly → CompactSU N => axialFromPlaq U) := by
  refine Continuous.prodMk (continuous_pi fun ⟨x, y⟩ => ?_) continuous_const
  change Continuous (fun U : Fin Lx → Fin Ly → CompactSU N => (axialFromPlaq U).1 (x, y))
  simp_rw [axialFromPlaq_H_eq]
  have hcp : ∀ (k : ℕ) (hk : k ≤ Ly), Continuous (fun u : Fin Ly → CompactSU N => colPref u k hk) := by
    intro k; induction k with
    | zero => intro _; exact continuous_const
    | succ k ihk => intro hk; exact (ihk (by omega)).mul (continuous_apply _)
  exact ((hcp y.1 (by omega)).comp (continuous_apply x)).inv

private lemma continuous_colKernel (N Ly : ℕ) (β : ℝ) :
    Continuous (fun col : Fin Ly → CompactSU N => ∏ y : Fin Ly, (linkKernel N β 1 (col y) : ℂ)) :=
  continuous_finsetProd _ fun y _ =>
    Complex.continuous_ofReal.comp ((continuous_linkKernel_right N β 1).comp (continuous_apply y))

private lemma integral_rect_holonomy_entry {N : ℕ} (hN : 2 ≤ N) {Lx Ly : ℕ} (β : ℝ)
    (x₀ y₀ T : ℕ) (hy : y₀ + T ≤ Ly) :
    ∀ (R : ℕ) (hx : x₀ + R ≤ Lx) (i j : Fin N),
      ∫ U : Fin Lx → Fin Ly → CompactSU N,
        (∏ x : Fin Lx, ∏ y : Fin Ly, (linkKernel N β 1 (U x y) : ℂ)) *
          (rectLoopHolonomy (axialFromPlaq U) x₀ y₀ R T hx hy).1 i j ∂(plaqColHaar N Lx Ly) =
        (fundEigenvalue N β : ℂ) ^ (R * T) * (1 : Matrix (Fin N) (Fin N) ℂ) i j := by
  intro R; induction R with
  | zero =>
    intro hx i j
    simp only [rectLoopHolonomy, axialFromPlaq, axialFromCol, hSeg, vSeg_one, one_mul, inv_one,
      Nat.zero_mul, pow_zero, suN_one_val, integral_mul_const]
    unfold plaqColHaar
    rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin Lx => Measure.pi fun _ : Fin Ly => suNHaarMeasure N)
      (fun _ col => ∏ y : Fin Ly, (linkKernel N β 1 (col y) : ℂ))]
    simp_rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin Ly => suNHaarMeasure N) (fun _ W => (linkKernel N β 1 W : ℂ))]
    have h1 : ∫ W : CompactSU N, (linkKernel N β 1 W : ℂ) ∂(suNHaarMeasure N) = 1 := by
      rw [integral_ofReal_c', linkKernel_integral, Complex.ofReal_one]
    simp [h1]
  | succ R ih =>
    intro hx i j
    cases Lx with | zero => omega | succ Lx' =>
      let q : Fin (Lx' + 1) := ⟨x₀ + R, by omega⟩
      let Lmat (U : Fin (Lx' + 1) → Fin Ly → CompactSU N) : CompactSU N :=
        hSeg (axialFromPlaq U).1 ⟨y₀, by omega⟩ x₀ R (by omega)
      let Rmat (U : Fin (Lx' + 1) → Fin Ly → CompactSU N) : CompactSU N :=
        (hSeg (axialFromPlaq U).1 ⟨y₀ + T, by omega⟩ x₀ R (by omega))⁻¹
      have hstep : ∀ U, rectLoopHolonomy (axialFromPlaq U) x₀ y₀ (R + 1) T hx hy =
          Lmat U * colBlock (U q) y₀ T hy * Rmat U := fun U => by
        have hV : (axialFromPlaq U).2 = fun _ => 1 := rfl
        have hqeq : (⟨x₀ + R, by omega⟩ : Fin (Lx' + 1)) = q := rfl
        simp only [rectLoopHolonomy, hV, vSeg_one, mul_one, inv_one, hSeg, mul_inv_rev,
          axialFromPlaq_H_eq, inv_inv, hqeq, Lmat, Rmat]; rw [colPref_add (U q) y₀ T hy]; group
      have hsplit : ∀ U, (∏ x : Fin (Lx' + 1), ∏ y : Fin Ly, (linkKernel N β 1 (U x y) : ℂ)) *
            (rectLoopHolonomy (axialFromPlaq U) x₀ y₀ (R + 1) T hx hy).1 i j =
          ∑ a : Fin N, ∑ b : Fin N,
            ((∏ x ∈ Finset.univ.erase q, ∏ y : Fin Ly, (linkKernel N β 1 (U x y) : ℂ)) *
              ((∏ y : Fin Ly, (linkKernel N β 1 (U q y) : ℂ)) * (colBlock (U q) y₀ T hy).1 a b)) *
            ((Lmat U).1 i a * (Rmat U).1 b j) := fun U => by
        rw [hstep U, ← Finset.mul_prod_erase _ _ (Finset.mem_univ q), suN_mul_val, suN_mul_val]
        simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [hsplit]
      have hcont_L : Continuous Lmat :=
        ((continuous_hSeg N (Lx' + 1) Ly _ x₀ R (by omega)).comp continuous_fst).comp (continuous_axialFromPlaq N (Lx' + 1) Ly)
      have hcont_R : Continuous Rmat :=
        (((continuous_hSeg N (Lx' + 1) Ly _ x₀ R (by omega)).comp continuous_fst).comp (continuous_axialFromPlaq N (Lx' + 1) Ly)).inv
      have hcont_ab (a b : Fin N) : Continuous (fun U : Fin (Lx' + 1) → Fin Ly → CompactSU N =>
          ((∏ x ∈ Finset.univ.erase q, ∏ y : Fin Ly, (linkKernel N β 1 (U x y) : ℂ)) *
            ((∏ y : Fin Ly, (linkKernel N β 1 (U q y) : ℂ)) * (colBlock (U q) y₀ T hy).1 a b)) *
          ((Lmat U).1 i a * (Rmat U).1 b j)) :=
        ((continuous_finsetProd _ fun x _ => (continuous_colKernel N Ly β).comp (continuous_apply x)).mul
          (((continuous_colKernel N Ly β).comp (continuous_apply q)).mul
            ((continuous_suN_entry N a b).comp ((continuous_colBlock N Ly y₀ T hy).comp (continuous_apply q))))).mul
          (((continuous_suN_entry N i a).comp hcont_L).mul ((continuous_suN_entry N b j).comp hcont_R))
      rw [integral_finsetSum _ fun a _ =>
        (continuous_finsetSum _ fun b _ => hcont_ab a b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
      have hkcol : ∫ col : Fin Ly → CompactSU N, ∏ y : Fin Ly, (linkKernel N β 1 (col y) : ℂ)
          ∂(Measure.pi fun _ : Fin Ly => suNHaarMeasure N) = 1 := by
        rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin Ly => suNHaarMeasure N) (fun _ W => (linkKernel N β 1 W : ℂ))]
        have h1 : ∫ W : CompactSU N, (linkKernel N β 1 W : ℂ) ∂(suNHaarMeasure N) = 1 := by
          rw [integral_ofReal_c', linkKernel_integral, Complex.ofReal_one]
        simp [h1]
      have hsum_a (a : Fin N) :
          ∫ U, (∑ b : Fin N, ((∏ x ∈ Finset.univ.erase q, ∏ y : Fin Ly, (linkKernel N β 1 (U x y) : ℂ)) *
              ((∏ y : Fin Ly, (linkKernel N β 1 (U q y) : ℂ)) * (colBlock (U q) y₀ T hy).1 a b)) *
            ((Lmat U).1 i a * (Rmat U).1 b j)) ∂(plaqColHaar N (Lx' + 1) Ly) =
          (fundEigenvalue N β : ℂ) ^ T *
            ∫ U, (∏ x : Fin (Lx' + 1), ∏ y : Fin Ly, (linkKernel N β 1 (U x y) : ℂ)) *
              ((Lmat U).1 i a * (Rmat U).1 a j) ∂(plaqColHaar N (Lx' + 1) Ly) := by
        rw [integral_finsetSum _ fun b _ => (hcont_ab a b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
        simp_rw [show ∀ b : Fin N, ∫ U, ((∏ x ∈ Finset.univ.erase q, ∏ y : Fin Ly, (linkKernel N β 1 (U x y) : ℂ)) *
              ((∏ y : Fin Ly, (linkKernel N β 1 (U q y) : ℂ)) * (colBlock (U q) y₀ T hy).1 a b)) *
            ((Lmat U).1 i a * (Rmat U).1 b j) ∂(plaqColHaar N (Lx' + 1) Ly) =
          ((fundEigenvalue N β : ℂ) ^ T * (1 : Matrix (Fin N) (Fin N) ℂ) a b) *
            ∫ U, (∏ x : Fin (Lx' + 1), ∏ y : Fin Ly, (linkKernel N β 1 (U x y) : ℂ)) *
              ((Lmat U).1 i a * (Rmat U).1 b j) ∂(plaqColHaar N (Lx' + 1) Ly) from fun b => by
          unfold plaqColHaar
          rw [integral_pi_factor_coord (Measure.pi fun _ : Fin Ly => suNHaarMeasure N) q
            (fun col => ∏ y : Fin Ly, (linkKernel N β 1 (col y) : ℂ))
            (fun col => (∏ y : Fin Ly, (linkKernel N β 1 (col y) : ℂ)) * (colBlock col y₀ T hy).1 a b) hkcol
            (fun U => (Lmat U).1 i a * (Rmat U).1 b j)
            (fun U col => by simp only [Lmat, Rmat, hSeg_axial_update_of_ge U q col _ x₀ R (by omega) (le_refl _)]),
            integral_colBlock_entry hN β y₀ T hy a b]]
        rw [Finset.sum_eq_single a (fun b _ hba => by simp [Ne.symm hba])
          (fun hm => absurd (Finset.mem_univ _) hm)]; simp
      simp_rw [hsum_a, ← Finset.mul_sum]
      have hcomb : ∑ a : Fin N, ∫ U, (∏ x : Fin (Lx' + 1), ∏ y : Fin Ly, (linkKernel N β 1 (U x y) : ℂ)) *
            ((Lmat U).1 i a * (Rmat U).1 a j) ∂(plaqColHaar N (Lx' + 1) Ly) =
          ∫ U, (∏ x : Fin (Lx' + 1), ∏ y : Fin Ly, (linkKernel N β 1 (U x y) : ℂ)) *
            (rectLoopHolonomy (axialFromPlaq U) x₀ y₀ R T (by omega) hy).1 i j ∂(plaqColHaar N (Lx' + 1) Ly) := by
        have hint_a (a : Fin N) : Integrable (fun U : Fin (Lx' + 1) → Fin Ly → CompactSU N =>
            (∏ x : Fin (Lx' + 1), ∏ y : Fin Ly, (linkKernel N β 1 (U x y) : ℂ)) *
              ((Lmat U).1 i a * (Rmat U).1 a j)) (plaqColHaar N (Lx' + 1) Ly) :=
          ((continuous_finsetProd _ fun x _ => (continuous_colKernel N Ly β).comp (continuous_apply x)).mul
            (((continuous_suN_entry N i a).comp hcont_L).mul ((continuous_suN_entry N a j).comp hcont_R))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [← integral_finsetSum _ fun a _ => hint_a a]
        refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
        have hV : (axialFromPlaq U).2 = fun _ => 1 := rfl
        have hloop : rectLoopHolonomy (axialFromPlaq U) x₀ y₀ R T (by omega) hy = Lmat U * Rmat U := by
          simp only [rectLoopHolonomy, hV, vSeg_one, mul_one, inv_one, Lmat, Rmat]
        dsimp only; rw [← Finset.mul_sum, hloop, suN_mul_val, Matrix.mul_apply]
      rw [hcomb, ih (by omega) i j, ← mul_assoc, ← pow_add, show T + R * T = (R + 1) * T by ring]

/-- Exact 2D `SU(N)` string tension `σ_N(β) = -log(fundEigenvalue N β)`. -/
def suNStringTension (N : ℕ) (β : ℝ) : ℝ := -Real.log (fundEigenvalue N β)

/-- **Exact All-`N` (`N ≥ 2`), All-`β > 0` 2D `SU(N)` Wilson-Loop Area Law:**
for every finite open grid `Lx × Ly` and every `R × T` rectangle anchored at `(x₀, y₀)` inside it,
`⟨W_{R × T}⟩_{2D, SU(N)}(β) = (fundEigenvalue N β) ^ (R * T) = exp(-σ_N(β) * (R * T))`
with strictly positive string tension `σ_N(β) ≥ -log(1 - exp(-2 β)) > 0`. -/
theorem yangMills2D_suN_area_law {N Lx Ly x₀ y₀ R T : ℕ} (hN : 2 ≤ N)
    (hx : x₀ + R ≤ Lx) (hy : y₀ + T ≤ Ly) {β : ℝ} (hβ : 0 < β) :
    rectWilsonLoopExpectation N Lx Ly x₀ y₀ R T hx hy β = ((fundEigenvalue N β : ℝ) : ℂ) ^ (R * T) ∧
    (fundEigenvalue N β) ^ (R * T) = Real.exp (-suNStringTension N β * ((R * T : ℕ) : ℝ)) ∧
    0 < suNStringTension N β ∧
    -Real.log (1 - Real.exp (-2 * β)) ≤ suNStringTension N β := by
  have hW_eq : rectWilsonLoopExpectation N Lx Ly x₀ y₀ R T hx hy β = ((fundEigenvalue N β : ℝ) : ℂ) ^ (R * T) := by
    unfold rectWilsonLoopExpectation; rw [grid2DPartition_eq]
    have hnum := integral_grid2D_eq_plaqColHaar
      (F := fun C : Grid2DConfig N Lx Ly => (grid2DWeight N Lx Ly β C : ℂ) * rectWilsonLoop N Lx Ly x₀ y₀ R T hx hy C)
      ((Complex.continuous_ofReal.comp (continuous_grid2DWeight N Lx Ly β)).mul (continuous_rectWilsonLoop N Lx Ly x₀ y₀ R T hx hy))
      (fun g C => by dsimp only; rw [grid2DWeight_gaugeInvariant N Lx Ly β g C, rectWilsonLoop_gaugeInvariant])
    rw [hnum, ← integral_div]
    have hdiv : ∀ U : Fin Lx → Fin Ly → CompactSU N,
        ((grid2DWeight N Lx Ly β (axialFromPlaq U) : ℂ) * rectWilsonLoop N Lx Ly x₀ y₀ R T hx hy (axialFromPlaq U)) /
          (((linkPartition N β) ^ (Lx * Ly) : ℝ) : ℂ) =
        (1 / (N : ℂ)) * ∑ i : Fin N, (∏ x : Fin Lx, ∏ y : Fin Ly, (linkKernel N β 1 (U x y) : ℂ)) *
          (rectLoopHolonomy (axialFromPlaq U) x₀ y₀ R T hx hy).1 i i := fun U => by
      have hker : (grid2DWeight N Lx Ly β (axialFromPlaq U) : ℂ) / (((linkPartition N β) ^ (Lx * Ly) : ℝ) : ℂ) =
          ∏ x : Fin Lx, ∏ y : Fin Ly, (linkKernel N β 1 (U x y) : ℂ) := by
        simp_rw [grid2DWeight, plaqHolonomy_axialFromPlaq, Complex.ofReal_prod, Complex.ofReal_pow, pow_mul]
        have hLx : ((linkPartition N β : ℂ) ^ Ly) ^ Lx = ∏ _x : Fin Lx, (linkPartition N β : ℂ) ^ Ly := by simp [Finset.prod_const]
        have hLy : (linkPartition N β : ℂ) ^ Ly = ∏ _y : Fin Ly, (linkPartition N β : ℂ) := by simp [Finset.prod_const]
        rw [show ((linkPartition N β : ℂ) ^ Lx) ^ Ly = ((linkPartition N β : ℂ) ^ Ly) ^ Lx by rw [← pow_mul, ← pow_mul, mul_comm],
          hLx, ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun x _ => ?_; rw [hLy, ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun y _ => ?_; rw [← Complex.ofReal_div, linkKernel, one_mul, linkWeight_inv]
      rw [mul_div_right_comm, hker, rectWilsonLoop, Matrix.trace, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Matrix.diag_apply]; ring
    simp_rw [hdiv, integral_const_mul]
    have hcont_loop : Continuous (fun U : Fin Lx → Fin Ly → CompactSU N => rectLoopHolonomy (axialFromPlaq U) x₀ y₀ R T hx hy) :=
      ((((continuous_hSeg N Lx Ly _ x₀ R hx).comp continuous_fst).mul ((continuous_vSeg N Lx Ly _ y₀ T hy).comp continuous_snd)).mul
        (((continuous_hSeg N Lx Ly _ x₀ R hx).comp continuous_fst).inv)).mul
        (((continuous_vSeg N Lx Ly _ y₀ T hy).comp continuous_snd).inv) |>.comp (continuous_axialFromPlaq N Lx Ly)
    have hint_i (i : Fin N) : Integrable (fun U : Fin Lx → Fin Ly → CompactSU N =>
        (∏ x : Fin Lx, ∏ y : Fin Ly, (linkKernel N β 1 (U x y) : ℂ)) *
          (rectLoopHolonomy (axialFromPlaq U) x₀ y₀ R T hx hy).1 i i) (plaqColHaar N Lx Ly) :=
      ((continuous_finsetProd _ fun x _ => (continuous_colKernel N Ly β).comp (continuous_apply x)).mul
        ((continuous_suN_entry N i i).comp hcont_loop)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum _ fun i _ => hint_i i]
    simp_rw [integral_rect_holonomy_entry hN β x₀ y₀ T hy R hx, Matrix.one_apply_eq, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      one_div_mul_cancel ((Nat.cast_ne_zero (R := ℂ)).mpr (by omega : N ≠ 0)), one_mul]
  obtain ⟨hf_pos, hf_le, h1m_lt⟩ := fundEigenvalue_bounds hN hβ
  refine ⟨hW_eq, ?_, ?_, ?_⟩
  · rw [suNStringTension, neg_neg, mul_comm (Real.log _), Real.exp_nat_mul, Real.exp_log hf_pos]
  · rw [suNStringTension, neg_pos]; exact Real.log_neg hf_pos (lt_of_le_of_lt hf_le h1m_lt)
  · rw [suNStringTension]; exact neg_le_neg (Real.log_le_log hf_pos hf_le)

end
end EverythingIsALie.YangMills2D.GrossWittenWadia
