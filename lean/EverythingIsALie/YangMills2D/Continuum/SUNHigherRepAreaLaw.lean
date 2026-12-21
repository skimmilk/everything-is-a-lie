/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Continuum.SUNHigherRepLimit

/-!
# Exact All-`N` (`N ≥ 2`), All-Representation 2D `SU(N)` Rectangular Wilson-Loop Area Law

Extends the axial-gauge plaquette decomposition of `YangMills2DSUNAxialGauge` to arbitrary
dominant irreducible representations `lam : SUNDomPart N` using basis matrix entries and
compact `SU(N)` Schur's lemma (`suNGroupIrrep_schur`), proving:

`rectWilsonLoopRepExpectation hN Lx Ly x₀ y₀ R T hx hy lam β = (suNPlaqCharRatio N hN lam β) ^ (R * T)`

for every `N ≥ 2`, every `lam : SUNDomPart N`, every open grid `Lx × Ly`, every rectangle
`R × T` anchored at `(x₀, y₀)`, and every coupling `β : ℝ`.
-/

namespace EverythingIsALie.YangMills2D.SUN
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open scoped BigOperators Matrix Real ENNReal
open MeasureTheory
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SUND4 EverythingIsALie.LatticeGauge.SUNTemporal
open EverythingIsALie.YangMills2D.GrossWittenWadia

noncomputable section

/-- Normalized Wilson loop observable `(1 / d_lam) χ_lam(U_rect)` for an arbitrary dominant
representation `lam : SUNDomPart N` around an `R × T` rectangle anchored at `(x₀, y₀)`. -/
def rectWilsonLoopRep {N : ℕ} (hN : 2 ≤ N) (Lx Ly x₀ y₀ R T : ℕ)
    (hx : x₀ + R ≤ Lx) (hy : y₀ + T ≤ Ly) (lam : SUNDomPart N) (C : Grid2DConfig N Lx Ly) : ℂ :=
  (1 / (suNWeylDimReal N lam.val : ℂ)) *
    (suNYM2DSystem N hN).char lam (rectLoopHolonomy C x₀ y₀ R T hx hy)

/-- Exact 2D `SU(N)` Wilson expectation value of a higher-representation `R × T` rectangular loop. -/
def rectWilsonLoopRepExpectation {N : ℕ} (hN : 2 ≤ N) (Lx Ly x₀ y₀ R T : ℕ)
    (hx : x₀ + R ≤ Lx) (hy : y₀ + T ≤ Ly) (lam : SUNDomPart N) (β : ℝ) : ℂ :=
  (∫ C, (grid2DWeight N Lx Ly β C : ℂ) *
      rectWilsonLoopRep hN Lx Ly x₀ y₀ R T hx hy lam C ∂(grid2DHaar N Lx Ly)) /
    (grid2DPartition N Lx Ly β : ℂ)

lemma rectWilsonLoopRep_gaugeInvariant {N : ℕ} (hN : 2 ≤ N) (Lx Ly x₀ y₀ R T : ℕ)
    (hx : x₀ + R ≤ Lx) (hy : y₀ + T ≤ Ly) (lam : SUNDomPart N) :
    GaugeInvariant2D (rectWilsonLoopRep hN Lx Ly x₀ y₀ R T hx hy lam) := fun g C => by
  unfold rectWilsonLoopRep
  rw [rectLoopHolonomy_gaugeAct2D, (suNYM2DSystem N hN).char_conj]

private lemma continuous_rectLoopHolonomy (N Lx Ly x₀ y₀ R T : ℕ) (hx : x₀ + R ≤ Lx) (hy : y₀ + T ≤ Ly) :
    Continuous (fun C : Grid2DConfig N Lx Ly => rectLoopHolonomy C x₀ y₀ R T hx hy) :=
  ((((continuous_hSeg N Lx Ly _ x₀ R hx).comp continuous_fst).mul
    ((continuous_vSeg N Lx Ly _ y₀ T hy).comp continuous_snd)).mul
    (((continuous_hSeg N Lx Ly _ x₀ R hx).comp continuous_fst).inv)).mul
    (((continuous_vSeg N Lx Ly _ y₀ T hy).comp continuous_snd).inv)

lemma continuous_rectWilsonLoopRep {N : ℕ} (hN : 2 ≤ N) (Lx Ly x₀ y₀ R T : ℕ)
    (hx : x₀ + R ≤ Lx) (hy : y₀ + T ≤ Ly) (lam : SUNDomPart N) :
    Continuous (rectWilsonLoopRep hN Lx Ly x₀ y₀ R T hx hy lam) :=
  continuous_const.mul (((suNYM2DSystem N hN).char_cont lam).comp
    (continuous_rectLoopHolonomy N Lx Ly x₀ y₀ R T hx hy))

private lemma integral_ofReal_c {α : Type*} [MeasurableSpace α] {μ : Measure α} (f : α → ℝ) :
    ∫ x, (f x : ℂ) ∂μ = ((∫ x, f x ∂μ : ℝ) : ℂ) := integral_ofReal

private lemma integral_linkKernel_c (N : ℕ) (β : ℝ) :
    ∫ W : CompactSU N, (linkKernel N β 1 W : ℂ) ∂(suNHaarMeasure N) = 1 := by
  rw [integral_ofReal_c, linkKernel_integral, Complex.ofReal_one]

private lemma integral_pi_factor_coord' {α : Type*} [MeasurableSpace α] [Nonempty α]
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
          MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply, Fin.insertNth_apply_succAbove]
        rfl
    conv_lhs => rw [hu]; exact hg _ _
  have hlhs : ∀ u, ((∏ y ∈ Finset.univ.erase p, k (u y)) * f (u p)) * g u = f (e_p u).1 * g₂ (e_p u).2 := fun u => by
    dsimp only [g₂]; rw [hprod u, hg_eq u]; change _ = f (u p) * _; ring
  have hrhs : ∀ u, (∏ y : Fin (n + 1), k (u y)) * g u = k (e_p u).1 * g₂ (e_p u).2 := fun u => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ p), mul_assoc]; dsimp only [g₂]; rw [hprod u, hg_eq u]; rfl
  simp_rw [hlhs, hrhs]
  rw [hmp_p.integral_comp' (g := fun z => f z.1 * g₂ z.2), integral_prod_mul,
    hmp_p.integral_comp' (g := fun z => k z.1 * g₂ z.2), integral_prod_mul, hk, one_mul]

private def colBlock' {N Ly : ℕ} (u : Fin Ly → CompactSU N) (y₀ : ℕ) : (T : ℕ) → y₀ + T ≤ Ly → CompactSU N
  | 0, _ => 1
  | T + 1, hT => colBlock' u y₀ T (by omega) * u ⟨y₀ + T, by omega⟩

private lemma colPref_add' {N Ly : ℕ} (u : Fin Ly → CompactSU N) (y₀ : ℕ) :
    ∀ (T : ℕ) (hT : y₀ + T ≤ Ly), colPref u (y₀ + T) hT = colPref u y₀ (by omega) * colBlock' u y₀ T hT
  | 0, _ => by simp [colBlock']
  | T + 1, hT => by
    have h1 : y₀ + (T + 1) = (y₀ + T) + 1 := by omega
    have hstep : colPref u (y₀ + (T + 1)) hT = colPref u (y₀ + T) (by omega) * u ⟨y₀ + T, by omega⟩ := by
      generalize_proofs hp1; revert hT; rw [h1]; intro hT; rfl
    rw [hstep, colBlock', colPref_add' u y₀ T (by omega), mul_assoc]

private lemma colBlock'_update_of_ge {N Ly : ℕ} (u : Fin Ly → CompactSU N) (p : Fin Ly) (a : CompactSU N) (y₀ : ℕ) :
    ∀ (T : ℕ) (hT : y₀ + T ≤ Ly), y₀ + T ≤ p.1 → colBlock' (Function.update u p a) y₀ T hT = colBlock' u y₀ T hT
  | 0, _, _ => rfl
  | T + 1, hT, hle => by
    rw [colBlock', colBlock', colBlock'_update_of_ge u p a y₀ T (by omega) (by omega),
      Function.update_of_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)]

private lemma continuous_colBlock' (N Ly y₀ : ℕ) :
    ∀ (T : ℕ) (hT : y₀ + T ≤ Ly), Continuous (fun u : Fin Ly → CompactSU N => colBlock' u y₀ T hT)
  | 0, _ => continuous_const
  | T + 1, hT => (continuous_colBlock' N Ly y₀ T (by omega)).mul (continuous_apply _)

private lemma hSeg_congr_lt' {N Lx Ly : ℕ} (H₁ H₂ : HLink Lx Ly → CompactSU N) (y : Fin (Ly + 1)) (x₀ : ℕ) :
    ∀ (R : ℕ) (hx : x₀ + R ≤ Lx), (∀ i : Fin Lx, i.1 < x₀ + R → H₁ (i, y) = H₂ (i, y)) →
      hSeg H₁ y x₀ R hx = hSeg H₂ y x₀ R hx
  | 0, _, _ => rfl
  | R + 1, hx, h => by
    rw [hSeg, hSeg, hSeg_congr_lt' H₁ H₂ y x₀ R (by omega) (fun i hi => h i (by omega)),
      h ⟨x₀ + R, by omega⟩ (by dsimp; omega)]

private lemma hSeg_axial_update_of_ge' {N Lx Ly : ℕ} (U : Fin Lx → Fin Ly → CompactSU N)
    (q : Fin Lx) (col : Fin Ly → CompactSU N) (y : Fin (Ly + 1)) (x₀ R : ℕ) (hx : x₀ + R ≤ Lx)
    (hle : x₀ + R ≤ q.1) :
    hSeg (axialFromPlaq (Function.update U q col)).1 y x₀ R hx = hSeg (axialFromPlaq U).1 y x₀ R hx :=
  hSeg_congr_lt' _ _ y x₀ R hx fun i hi => by
    rw [axialFromPlaq_H_eq, axialFromPlaq_H_eq,
      Function.update_of_ne (fun h => by have := congrArg Fin.val h; omega)]

private lemma continuous_axialFromPlaq' (N Lx Ly : ℕ) :
    Continuous (fun U : Fin Lx → Fin Ly → CompactSU N => axialFromPlaq U) := by
  refine Continuous.prodMk (continuous_pi fun ⟨x, y⟩ => ?_) continuous_const
  change Continuous (fun U : Fin Lx → Fin Ly → CompactSU N => (axialFromPlaq U).1 (x, y))
  simp_rw [axialFromPlaq_H_eq]
  have hcp : ∀ (k : ℕ) (hk : k ≤ Ly), Continuous (fun u : Fin Ly → CompactSU N => colPref u k hk) := by
    intro k; induction k with
    | zero => intro _; exact continuous_const
    | succ k ihk => intro hk; exact (ihk (by omega)).mul (continuous_apply _)
  exact ((hcp y.1 (by omega)).comp (continuous_apply x)).inv

private lemma continuous_colKernel' (N Ly : ℕ) (β : ℝ) :
    Continuous (fun col : Fin Ly → CompactSU N => ∏ y : Fin Ly, (linkKernel N β 1 (col y) : ℂ)) :=
  continuous_finsetProd _ fun y _ =>
    Complex.continuous_ofReal.comp ((continuous_linkKernel_right N β 1).comp (continuous_apply y))

private lemma integral_colBlock_repMat {N d Ly : ℕ} (β : ℝ) (r : ℂ)
    (M : CompactSU N → Matrix (Fin d) (Fin d) ℂ)
    (hM_one : M 1 = 1) (hM_mul : ∀ A B, M (A * B) = M A * M B)
    (hM_cont : ∀ i j, Continuous fun W => M W i j)
    (hM_int : ∀ i j, ∫ W : CompactSU N, (linkKernel N β 1 W : ℂ) * M W i j ∂(suNHaarMeasure N) =
      r * (1 : Matrix (Fin d) (Fin d) ℂ) i j) (y₀ : ℕ) :
    ∀ (T : ℕ) (hT : y₀ + T ≤ Ly) (i j : Fin d),
      ∫ u : Fin Ly → CompactSU N, (∏ y : Fin Ly, (linkKernel N β 1 (u y) : ℂ)) * M (colBlock' u y₀ T hT) i j
          ∂(Measure.pi fun _ : Fin Ly => suNHaarMeasure N) =
        r ^ T * (1 : Matrix (Fin d) (Fin d) ℂ) i j := by
  intro T; induction T with
  | zero =>
    intro _ i j
    simp only [colBlock', pow_zero, one_mul, hM_one, integral_mul_const]
    rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin Ly => suNHaarMeasure N)
      (fun _ W => (linkKernel N β 1 W : ℂ))]
    simp [integral_linkKernel_c N β]
  | succ T ih =>
    intro hT i j
    cases Ly with | zero => omega | succ Ly' =>
      let p : Fin (Ly' + 1) := ⟨y₀ + T, by omega⟩
      have hsplit (u : Fin (Ly' + 1) → CompactSU N) :
          (∏ y : Fin (Ly' + 1), (linkKernel N β 1 (u y) : ℂ)) * M (colBlock' u y₀ (T + 1) hT) i j =
            ∑ k : Fin d, ((∏ y ∈ Finset.univ.erase p, (linkKernel N β 1 (u y) : ℂ)) *
              ((linkKernel N β 1 (u p) : ℂ) * M (u p) k j)) * M (colBlock' u y₀ T (by omega)) i k := by
        rw [colBlock', ← Finset.mul_prod_erase _ _ (Finset.mem_univ p), hM_mul, Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [hsplit]
      have hcont_k (k : Fin d) : Continuous (fun u : Fin (Ly' + 1) → CompactSU N =>
          ((∏ y ∈ Finset.univ.erase p, (linkKernel N β 1 (u y) : ℂ)) *
            ((linkKernel N β 1 (u p) : ℂ) * M (u p) k j)) * M (colBlock' u y₀ T (by omega)) i k) :=
        ((continuous_finsetProd _ fun y _ => Complex.continuous_ofReal.comp
          ((continuous_linkKernel_right N β 1).comp (continuous_apply y))).mul
          ((Complex.continuous_ofReal.comp ((continuous_linkKernel_right N β 1).comp (continuous_apply p))).mul
            ((hM_cont k j).comp (continuous_apply p)))).mul
          ((hM_cont i k).comp (continuous_colBlock' N (Ly' + 1) y₀ T (by omega)))
      rw [integral_finsetSum _ fun k _ => (hcont_k k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
      have hterm (k : Fin d) :
          ∫ u : Fin (Ly' + 1) → CompactSU N,
            ((∏ y ∈ Finset.univ.erase p, (linkKernel N β 1 (u y) : ℂ)) *
              ((linkKernel N β 1 (u p) : ℂ) * M (u p) k j)) * M (colBlock' u y₀ T (by omega)) i k
              ∂(Measure.pi fun _ : Fin (Ly' + 1) => suNHaarMeasure N) =
            (r * (1 : Matrix (Fin d) (Fin d) ℂ) k j) * (r ^ T * (1 : Matrix (Fin d) (Fin d) ℂ) i k) := by
        rw [integral_pi_factor_coord' (suNHaarMeasure N) p (fun a => (linkKernel N β 1 a : ℂ))
          (fun a => (linkKernel N β 1 a : ℂ) * M a k j) (integral_linkKernel_c N β)
          (fun u => M (colBlock' u y₀ T (by omega)) i k)
          (fun u a => by rw [colBlock'_update_of_ge u p a y₀ T (by omega) (le_refl _)]),
          hM_int k j, ih (by omega) i k]
      simp_rw [hterm, pow_succ']
      by_cases hij : i = j
      · subst hij; rw [Finset.sum_eq_single i (fun k _ hki => by simp [Matrix.one_apply, hki])
          (fun hm => absurd (Finset.mem_univ _) hm)]; simp
      · rw [Finset.sum_eq_zero fun k _ => by
          by_cases hki : i = k
          · subst hki; simp [hij]
          · simp [hki]]
        simp [hij]

private lemma integral_rect_repMat {N d Lx Ly : ℕ} (β : ℝ) (r : ℂ)
    (M : CompactSU N → Matrix (Fin d) (Fin d) ℂ)
    (hM_one : M 1 = 1) (hM_mul : ∀ A B, M (A * B) = M A * M B)
    (hM_cont : ∀ i j, Continuous fun W => M W i j)
    (hM_int : ∀ i j, ∫ W : CompactSU N, (linkKernel N β 1 W : ℂ) * M W i j ∂(suNHaarMeasure N) =
      r * (1 : Matrix (Fin d) (Fin d) ℂ) i j)
    (x₀ y₀ T : ℕ) (hy : y₀ + T ≤ Ly) :
    ∀ (R : ℕ) (hx : x₀ + R ≤ Lx) (i j : Fin d),
      ∫ U : Fin Lx → Fin Ly → CompactSU N,
        (∏ x : Fin Lx, ∏ y : Fin Ly, (linkKernel N β 1 (U x y) : ℂ)) *
          M (rectLoopHolonomy (axialFromPlaq U) x₀ y₀ R T hx hy) i j ∂(plaqColHaar N Lx Ly) =
        r ^ (R * T) * (1 : Matrix (Fin d) (Fin d) ℂ) i j := by
  intro R; induction R with
  | zero =>
    intro hx i j
    simp only [rectLoopHolonomy, axialFromPlaq, axialFromCol, hSeg, vSeg_one, one_mul, inv_one,
      Nat.zero_mul, pow_zero, hM_one, integral_mul_const]
    unfold plaqColHaar
    rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin Lx => Measure.pi fun _ : Fin Ly => suNHaarMeasure N)
      (fun _ col => ∏ y : Fin Ly, (linkKernel N β 1 (col y) : ℂ))]
    simp_rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin Ly => suNHaarMeasure N)
      (fun _ W => (linkKernel N β 1 W : ℂ))]
    simp [integral_linkKernel_c N β]
  | succ R ih =>
    intro hx i j
    cases Lx with | zero => omega | succ Lx' =>
      let q : Fin (Lx' + 1) := ⟨x₀ + R, by omega⟩
      let Lmat (U : Fin (Lx' + 1) → Fin Ly → CompactSU N) : CompactSU N :=
        hSeg (axialFromPlaq U).1 ⟨y₀, by omega⟩ x₀ R (by omega)
      let Rmat (U : Fin (Lx' + 1) → Fin Ly → CompactSU N) : CompactSU N :=
        (hSeg (axialFromPlaq U).1 ⟨y₀ + T, by omega⟩ x₀ R (by omega))⁻¹
      have hstep (U : Fin (Lx' + 1) → Fin Ly → CompactSU N) :
          rectLoopHolonomy (axialFromPlaq U) x₀ y₀ (R + 1) T hx hy =
            Lmat U * colBlock' (U q) y₀ T hy * Rmat U := by
        have hV : (axialFromPlaq U).2 = fun _ => 1 := rfl
        have hqeq : (⟨x₀ + R, by omega⟩ : Fin (Lx' + 1)) = q := rfl
        simp only [rectLoopHolonomy, hV, vSeg_one, mul_one, inv_one, hSeg, mul_inv_rev,
          axialFromPlaq_H_eq, inv_inv, hqeq, Lmat, Rmat]
        rw [colPref_add' (U q) y₀ T hy]; group
      have hsplit (U : Fin (Lx' + 1) → Fin Ly → CompactSU N) :
          (∏ x : Fin (Lx' + 1), ∏ y : Fin Ly, (linkKernel N β 1 (U x y) : ℂ)) *
            M (rectLoopHolonomy (axialFromPlaq U) x₀ y₀ (R + 1) T hx hy) i j =
          ∑ a : Fin d, ∑ b : Fin d,
            ((∏ x ∈ Finset.univ.erase q, ∏ y : Fin Ly, (linkKernel N β 1 (U x y) : ℂ)) *
              ((∏ y : Fin Ly, (linkKernel N β 1 (U q y) : ℂ)) * M (colBlock' (U q) y₀ T hy) a b)) *
            (M (Lmat U) i a * M (Rmat U) b j) := by
        rw [hstep U, ← Finset.mul_prod_erase _ _ (Finset.mem_univ q), hM_mul, hM_mul]
        simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [hsplit]
      have hcont_L : Continuous Lmat :=
        ((continuous_hSeg N (Lx' + 1) Ly _ x₀ R (by omega)).comp continuous_fst).comp
          (continuous_axialFromPlaq' N (Lx' + 1) Ly)
      have hcont_R : Continuous Rmat :=
        (((continuous_hSeg N (Lx' + 1) Ly _ x₀ R (by omega)).comp continuous_fst).comp
          (continuous_axialFromPlaq' N (Lx' + 1) Ly)).inv
      have hcont_ab (a b : Fin d) : Continuous (fun U : Fin (Lx' + 1) → Fin Ly → CompactSU N =>
          ((∏ x ∈ Finset.univ.erase q, ∏ y : Fin Ly, (linkKernel N β 1 (U x y) : ℂ)) *
            ((∏ y : Fin Ly, (linkKernel N β 1 (U q y) : ℂ)) * M (colBlock' (U q) y₀ T hy) a b)) *
          (M (Lmat U) i a * M (Rmat U) b j)) :=
        ((continuous_finsetProd _ fun x _ => (continuous_colKernel' N Ly β).comp (continuous_apply x)).mul
          (((continuous_colKernel' N Ly β).comp (continuous_apply q)).mul
            ((hM_cont a b).comp ((continuous_colBlock' N Ly y₀ T hy).comp (continuous_apply q))))).mul
          (((hM_cont i a).comp hcont_L).mul ((hM_cont b j).comp hcont_R))
      rw [integral_finsetSum _ fun a _ =>
        (continuous_finsetSum _ fun b _ => hcont_ab a b).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)]
      have hkcol : ∫ col : Fin Ly → CompactSU N, ∏ y : Fin Ly, (linkKernel N β 1 (col y) : ℂ)
          ∂(Measure.pi fun _ : Fin Ly => suNHaarMeasure N) = 1 := by
        rw [integral_fintype_prod_eq_prod (μ := fun _ : Fin Ly => suNHaarMeasure N)
          (fun _ W => (linkKernel N β 1 W : ℂ))]
        simp [integral_linkKernel_c N β]
      have hsum_a (a : Fin d) :
          ∫ U, (∑ b : Fin d, ((∏ x ∈ Finset.univ.erase q, ∏ y : Fin Ly, (linkKernel N β 1 (U x y) : ℂ)) *
              ((∏ y : Fin Ly, (linkKernel N β 1 (U q y) : ℂ)) * M (colBlock' (U q) y₀ T hy) a b)) *
            (M (Lmat U) i a * M (Rmat U) b j)) ∂(plaqColHaar N (Lx' + 1) Ly) =
          r ^ T * ∫ U, (∏ x : Fin (Lx' + 1), ∏ y : Fin Ly, (linkKernel N β 1 (U x y) : ℂ)) *
              (M (Lmat U) i a * M (Rmat U) a j) ∂(plaqColHaar N (Lx' + 1) Ly) := by
        rw [integral_finsetSum _ fun b _ => (hcont_ab a b).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
        simp_rw [show ∀ b : Fin d, ∫ U, ((∏ x ∈ Finset.univ.erase q, ∏ y : Fin Ly, (linkKernel N β 1 (U x y) : ℂ)) *
              ((∏ y : Fin Ly, (linkKernel N β 1 (U q y) : ℂ)) * M (colBlock' (U q) y₀ T hy) a b)) *
            (M (Lmat U) i a * M (Rmat U) b j) ∂(plaqColHaar N (Lx' + 1) Ly) =
          (r ^ T * (1 : Matrix (Fin d) (Fin d) ℂ) a b) *
            ∫ U, (∏ x : Fin (Lx' + 1), ∏ y : Fin Ly, (linkKernel N β 1 (U x y) : ℂ)) *
              (M (Lmat U) i a * M (Rmat U) b j) ∂(plaqColHaar N (Lx' + 1) Ly) from fun b => by
          unfold plaqColHaar
          rw [integral_pi_factor_coord' (Measure.pi fun _ : Fin Ly => suNHaarMeasure N) q
            (fun col => ∏ y : Fin Ly, (linkKernel N β 1 (col y) : ℂ))
            (fun col => (∏ y : Fin Ly, (linkKernel N β 1 (col y) : ℂ)) * M (colBlock' col y₀ T hy) a b) hkcol
            (fun U => M (Lmat U) i a * M (Rmat U) b j)
            (fun U col => by simp only [Lmat, Rmat, hSeg_axial_update_of_ge' U q col _ x₀ R (by omega) (le_refl _)]),
            integral_colBlock_repMat β r M hM_one hM_mul hM_cont hM_int y₀ T hy a b]]
        rw [Finset.sum_eq_single a (fun b _ hba => by simp [Ne.symm hba])
          (fun hm => absurd (Finset.mem_univ _) hm)]; simp
      simp_rw [hsum_a, ← Finset.mul_sum]
      have hcomb : ∑ a : Fin d, ∫ U, (∏ x : Fin (Lx' + 1), ∏ y : Fin Ly, (linkKernel N β 1 (U x y) : ℂ)) *
            (M (Lmat U) i a * M (Rmat U) a j) ∂(plaqColHaar N (Lx' + 1) Ly) =
          ∫ U, (∏ x : Fin (Lx' + 1), ∏ y : Fin Ly, (linkKernel N β 1 (U x y) : ℂ)) *
            M (rectLoopHolonomy (axialFromPlaq U) x₀ y₀ R T (by omega) hy) i j ∂(plaqColHaar N (Lx' + 1) Ly) := by
        have hint_a (a : Fin d) : Integrable (fun U : Fin (Lx' + 1) → Fin Ly → CompactSU N =>
            (∏ x : Fin (Lx' + 1), ∏ y : Fin Ly, (linkKernel N β 1 (U x y) : ℂ)) *
              (M (Lmat U) i a * M (Rmat U) a j)) (plaqColHaar N (Lx' + 1) Ly) :=
          ((continuous_finsetProd _ fun x _ => (continuous_colKernel' N Ly β).comp (continuous_apply x)).mul
            (((hM_cont i a).comp hcont_L).mul ((hM_cont a j).comp hcont_R))).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)
        rw [← integral_finsetSum _ fun a _ => hint_a a]
        refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
        have hV : (axialFromPlaq U).2 = fun _ => 1 := rfl
        have hloop : rectLoopHolonomy (axialFromPlaq U) x₀ y₀ R T (by omega) hy = Lmat U * Rmat U := by
          simp only [rectLoopHolonomy, hV, vSeg_one, mul_one, inv_one, Lmat, Rmat]
        dsimp only; rw [← Finset.mul_sum, hloop, hM_mul, Matrix.mul_apply]
      rw [hcomb, ih (by omega) i j, ← mul_assoc, ← pow_add, show T + R * T = (R + 1) * T by ring]

private lemma irrep_basis_mat_props {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N) (β : ℝ) :
    let d := Module.finrank ℂ (SUNIrrepSpace N lam.val)
    let b := Module.finBasis ℂ (SUNIrrepSpace N lam.val)
    let M : CompactSU N → Matrix (Fin d) (Fin d) ℂ :=
      fun W => LinearMap.toMatrix b b (suNGroupIrrep N hN lam.val (lam.dom hN) W)
    M 1 = 1 ∧ (∀ A B, M (A * B) = M A * M B) ∧ (∀ i j, Continuous fun W => M W i j) ∧
    (∀ W, (M W).trace = (suNYM2DSystem N hN).char lam W) ∧
    (∀ i j, ∫ W : CompactSU N, (linkKernel N β 1 W : ℂ) * M W i j ∂(suNHaarMeasure N) =
      suNPlaqCharRatio N hN lam β * (1 : Matrix (Fin d) (Fin d) ℂ) i j) := by
  intro d b M
  have hM1 : M 1 = 1 := by
    simp only [M, map_one]; ext i j
    simp [LinearMap.toMatrix_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm]
  have hMmul : ∀ A B, M (A * B) = M A * M B := fun A B => by
    simp only [M, map_mul, LinearMap.toMatrix_mul]
  have hMcont : ∀ i j, Continuous fun W : CompactSU N => M W i j := fun i j => by
    let ev : (SUNIrrepSpace N lam.val →L[ℂ] SUNIrrepSpace N lam.val) →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun f => b.repr (f (b j)) i
          map_add' := fun f g => by simp
          map_smul' := fun c f => by simp }
    exact (ev.continuous.comp (continuous_suNGroupIrrep_clm N hN lam.val (lam.dom hN))).congr fun W => by
      change b.repr ((suNGroupIrrep N hN lam.val (lam.dom hN) W) (b j)) i = M W i j
      exact (LinearMap.toMatrix_apply b b _ i j).symm
  have hMtr : ∀ W, (M W).trace = (suNYM2DSystem N hN).char lam W := fun W => by
    rw [← LinearMap.trace_eq_matrix_trace ℂ b]; rfl
  have hMint : ∀ i j, ∫ W : CompactSU N, (linkKernel N β 1 W : ℂ) * M W i j ∂(suNHaarMeasure N) =
      suNPlaqCharRatio N hN lam β * (1 : Matrix (Fin d) (Fin d) ℂ) i j := by
    let Pmat : Matrix (Fin d) (Fin d) ℂ :=
      Matrix.of fun i j => ∫ W : CompactSU N, (linkKernel N β 1 W : ℂ) * M W i j ∂(suNHaarMeasure N)
    have hP_comm_mat (h : CompactSU N) : M h * Pmat = Pmat * M h := by
      ext i j
      simp only [Matrix.mul_apply, Pmat, Matrix.of_apply]
      have hint (a c : Fin d) : Integrable (fun W : CompactSU N => (linkKernel N β 1 W : ℂ) * M W a c) (suNHaarMeasure N) :=
        ((Complex.continuous_ofReal.comp (continuous_linkKernel_right N β 1)).mul
          (hMcont a c)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      simp_rw [← integral_const_mul, ← integral_mul_const]
      rw [← integral_finsetSum _ fun k _ => (hint k j).const_mul _,
        ← integral_finsetSum _ fun k _ => (hint i k).mul_const _]
      have hl : (fun W : CompactSU N => ∑ k : Fin d, M h i k * ((linkKernel N β 1 W : ℂ) * M W k j)) =
          fun W => (linkKernel N β 1 W : ℂ) * M (h * W) i j := funext fun W => by
        rw [hMmul, Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      have hr : (fun W : CompactSU N => ∑ k : Fin d, (linkKernel N β 1 W : ℂ) * M W i k * M h k j) =
          fun W => (linkKernel N β 1 W : ℂ) * M (W * h) i j := funext fun W => by
        rw [hMmul, Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      rw [hl, hr, ← integral_mul_left_eq_self (μ := suNHaarMeasure N)
        (fun W : CompactSU N => (linkKernel N β 1 W : ℂ) * M (h * W) i j) h⁻¹]
      simp_rw [mul_inv_cancel_left]
      rw [← integral_mul_right_eq_self (μ := suNHaarMeasure N)
        (fun W : CompactSU N => (linkKernel N β 1 (h⁻¹ * W) : ℂ) * M W i j) h]
      refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
      have hk : linkKernel N β 1 (h⁻¹ * (W * h)) = linkKernel N β 1 W := by
        unfold linkKernel
        rw [show (1 : CompactSU N) * (h⁻¹ * (W * h))⁻¹ = h⁻¹ * (1 * W⁻¹) * (h⁻¹)⁻¹ by group, linkWeight_conj]
      dsimp only; rw [hk]
    let Plin : Module.End ℂ (SUNIrrepSpace N lam.val) := Matrix.toLin b b Pmat
    have hP_comm : ∀ h : CompactSU N, Plin.comp (suNGroupIrrep N hN lam.val (lam.dom hN) h) =
        (suNGroupIrrep N hN lam.val (lam.dom hN) h).comp Plin := fun h => by
      apply (LinearMap.toMatrix b b).injective
      change LinearMap.toMatrix b b (Plin * suNGroupIrrep N hN lam.val (lam.dom hN) h) =
        LinearMap.toMatrix b b (suNGroupIrrep N hN lam.val (lam.dom hN) h * Plin)
      rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, LinearMap.toMatrix_toLin]
      exact (hP_comm_mat h).symm
    obtain ⟨c, hc⟩ := suNGroupIrrep_schur hN lam.val (lam.dom hN) Plin hP_comm
    have hPmat_eq : Pmat = c • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      have h1 := congrArg (LinearMap.toMatrix b b) hc
      rwa [LinearMap.toMatrix_toLin, map_smul, LinearMap.toMatrix_id] at h1
    have hdim_pos : 0 < d := Module.finrank_pos_iff.mpr
      ⟨⟨suNIrrepHWVec N lam.val, 0, (suNIrrepHWVec_isHighestWeightVector hN (lam.dom hN)).ne_zero⟩⟩
    have htr_lhs : Pmat.trace = c * (d : ℂ) := by
      rw [hPmat_eq, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
    have htr_rhs : Pmat.trace =
        ∫ W : CompactSU N, (linkKernel N β 1 W : ℂ) * suNSchurClassFn N hN lam.val W ∂(suNHaarMeasure N) := by
      have hint (i : Fin d) : Integrable (fun W : CompactSU N => (linkKernel N β 1 W : ℂ) * M W i i) (suNHaarMeasure N) :=
        ((Complex.continuous_ofReal.comp (continuous_linkKernel_right N β 1)).mul
          (hMcont i i)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      change ∑ i : Fin d, ∫ W, (linkKernel N β 1 W : ℂ) * M W i i ∂(suNHaarMeasure N) = _
      rw [← integral_finsetSum _ fun i _ => hint i]
      refine integral_congr_ae (Filter.Eventually.of_forall fun W => ?_)
      dsimp only; rw [← Finset.mul_sum, suNSchurClassFn_eq_irrep_char hN lam.val (lam.dom hN) W]
      exact congrArg ((linkKernel N β 1 W : ℂ) * ·) (hMtr W)
    have hc_eq : c = suNPlaqCharRatio N hN lam β := by
      rw [suNPlaqCharRatio_eq_irrepEigenvalue, irrepEigenvalue, ← htr_rhs, htr_lhs,
        mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hdim_pos.ne')]
    intro i j
    have hij := congrFun (congrFun hPmat_eq i) j
    simpa only [Pmat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hc_eq] using hij
  exact ⟨hM1, hMmul, hMcont, hMtr, hMint⟩

/-- **Exact All-`N`, All-Representation 2D `SU(N)` Rectangular Wilson-Loop Area Law:**
for every `N ≥ 2`, every dominant representation `lam : SUNDomPart N`, every open grid `Lx × Ly`,
every rectangle `R × T` inside it, and every coupling `β : ℝ`,
`⟨W^{(lam)}_{R × T}⟩(β) = (suNPlaqCharRatio N hN lam β) ^ (R * T)`. -/
theorem rectWilsonLoopRepExpectation_eq_pow {N Lx Ly x₀ y₀ R T : ℕ} (hN : 2 ≤ N)
    (hx : x₀ + R ≤ Lx) (hy : y₀ + T ≤ Ly) (lam : SUNDomPart N) (β : ℝ) :
    rectWilsonLoopRepExpectation hN Lx Ly x₀ y₀ R T hx hy lam β =
      (suNPlaqCharRatio N hN lam β) ^ (R * T) := by
  unfold rectWilsonLoopRepExpectation; rw [grid2DPartition_eq]
  have hnum := integral_grid2D_eq_plaqColHaar
    (F := fun C : Grid2DConfig N Lx Ly =>
      (grid2DWeight N Lx Ly β C : ℂ) * rectWilsonLoopRep hN Lx Ly x₀ y₀ R T hx hy lam C)
    ((Complex.continuous_ofReal.comp (continuous_grid2DWeight N Lx Ly β)).mul
      (continuous_rectWilsonLoopRep hN Lx Ly x₀ y₀ R T hx hy lam))
    (fun g C => by dsimp only; rw [grid2DWeight_gaugeInvariant N Lx Ly β g C, rectWilsonLoopRep_gaugeInvariant])
  rw [hnum, ← integral_div]
  let d := Module.finrank ℂ (SUNIrrepSpace N lam.val)
  let b := Module.finBasis ℂ (SUNIrrepSpace N lam.val)
  let M : CompactSU N → Matrix (Fin d) (Fin d) ℂ :=
    fun W => LinearMap.toMatrix b b (suNGroupIrrep N hN lam.val (lam.dom hN) W)
  obtain ⟨hM1, hMmul, hMcont, hMtr, hMint⟩ := irrep_basis_mat_props hN lam β
  have hdiv : ∀ U : Fin Lx → Fin Ly → CompactSU N,
      ((grid2DWeight N Lx Ly β (axialFromPlaq U) : ℂ) *
          rectWilsonLoopRep hN Lx Ly x₀ y₀ R T hx hy lam (axialFromPlaq U)) /
        (((linkPartition N β) ^ (Lx * Ly) : ℝ) : ℂ) =
      (1 / (suNWeylDimReal N lam.val : ℂ)) *
        ∑ i : Fin d, (∏ x : Fin Lx, ∏ y : Fin Ly, (linkKernel N β 1 (U x y) : ℂ)) *
          M (rectLoopHolonomy (axialFromPlaq U) x₀ y₀ R T hx hy) i i := fun U => by
    have hker : (grid2DWeight N Lx Ly β (axialFromPlaq U) : ℂ) / (((linkPartition N β) ^ (Lx * Ly) : ℝ) : ℂ) =
        ∏ x : Fin Lx, ∏ y : Fin Ly, (linkKernel N β 1 (U x y) : ℂ) := by
      simp_rw [grid2DWeight, plaqHolonomy_axialFromPlaq, Complex.ofReal_prod, Complex.ofReal_pow, pow_mul]
      have hLx : ((linkPartition N β : ℂ) ^ Ly) ^ Lx = ∏ _x : Fin Lx, (linkPartition N β : ℂ) ^ Ly := by
        simp [Finset.prod_const]
      have hLy : (linkPartition N β : ℂ) ^ Ly = ∏ _y : Fin Ly, (linkPartition N β : ℂ) := by
        simp [Finset.prod_const]
      rw [show ((linkPartition N β : ℂ) ^ Lx) ^ Ly = ((linkPartition N β : ℂ) ^ Ly) ^ Lx by
        rw [← pow_mul, ← pow_mul, mul_comm], hLx, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun x _ => ?_; rw [hLy, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun y _ => ?_; rw [← Complex.ofReal_div, linkKernel, one_mul, linkWeight_inv]
    rw [mul_div_right_comm, hker, rectWilsonLoopRep, ← hMtr, Matrix.trace, Finset.mul_sum,
      Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [Matrix.diag_apply]; ring
  simp_rw [hdiv, integral_const_mul]
  have hcont_loop : Continuous (fun U : Fin Lx → Fin Ly → CompactSU N =>
      rectLoopHolonomy (axialFromPlaq U) x₀ y₀ R T hx hy) :=
    (continuous_rectLoopHolonomy N Lx Ly x₀ y₀ R T hx hy).comp (continuous_axialFromPlaq' N Lx Ly)
  have hint_i (i : Fin d) : Integrable (fun U : Fin Lx → Fin Ly → CompactSU N =>
      (∏ x : Fin Lx, ∏ y : Fin Ly, (linkKernel N β 1 (U x y) : ℂ)) *
        M (rectLoopHolonomy (axialFromPlaq U) x₀ y₀ R T hx hy) i i) (plaqColHaar N Lx Ly) :=
    ((continuous_finsetProd _ fun x _ => (continuous_colKernel' N Ly β).comp (continuous_apply x)).mul
      ((hMcont i i).comp hcont_loop)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ fun i _ => hint_i i]
  simp_rw [integral_rect_repMat β (suNPlaqCharRatio N hN lam β) M hM1 hMmul hMcont hMint x₀ y₀ T hy R hx,
    Matrix.one_apply_eq, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd_eq : (d : ℂ) = (suNWeylDimReal N lam.val : ℂ) := by
    rw [← Complex.ofReal_natCast, finrank_suNIrrepSpace_eq_suNWeylDimReal hN lam.val (lam.dom hN)]
  have hd_ne : (suNWeylDimReal N lam.val : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (suNWeylDimReal_pos lam.antitone).ne'
  rw [hd_eq]; field_simp [hd_ne]

end
end EverythingIsALie.YangMills2D.SUN
