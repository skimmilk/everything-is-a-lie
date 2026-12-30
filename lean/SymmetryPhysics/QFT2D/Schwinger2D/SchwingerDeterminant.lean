/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.SchwingerLoopLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# 2D Schwinger Model (`QED₂`): 2nd-Order Dirac Trace Limit, Fujikawa Anomaly Formula, & Pauli–Villars Limit

Establishes three complementary computations of the Schwinger mass coefficient `m_γ² = e² / π`
for Hodge-decomposed `U(1)` gauge fields `A = d χ + * d φ` on the 2-torus `T² = [0, 1]²`:

1. **Exact `K → ∞` Limit of the 2nd-Order (Quadratic / 1-Loop) Finite-Mode Dirac Trace:**
   Derived directly from the finite-mode Dirac matrix `diracModeMat` (`T_K(A) = D_K(0)⁻¹ V_K(A)`
   on `box2D K = [-K, K]²`): proves that subtracting the local counterterm `-(e² / (4π)) ∫ |A|²`
   from the 2nd-order trace `-(1/2) Tr(T_K(A)²)` yields the exact `K → ∞` limit
   `-(e² / (2π)) ∑_m |q_m|² |φ̂_m|²`, independent of pure gauge `χ`. (Higher orders `n ≥ 3` of
   `log det(D_K(A))` are not derived from `diracModeMat` here.)
2. **Integrated Fujikawa Chiral-Homotopy Anomaly Formula (`fujikawaLogDet`, `t → 0⁺`):**
   Defines `fujikawaLogDet` directly by integrating the leading `O(t)` chiral-anomaly density from
   `Anomaly.lean` along `A_s = d χ + s (* d φ)` (`s ∈ [0, 1]`) — noting that for a constant field
   the exact heat-kernel diagonal also carries the factor `t e F / sinh(t e F)` — and proves via
   Dominated Convergence on `T²` that `exp(fujikawaLogDet)` converges as `t → 0⁺` to
   `exp(-(e² / (2π)) ∫_{T²} |∇φ|² dx) ≤ 1`.
3. **Gauge-Invariant Pauli–Villars Regulator Limit (`M → ∞`):**
   Proves `0 ≤ Π(k², M) ≤ e² / (6π M²)` and `k² (Π(k², 0) - Π(k², M)) → m_γ²` as `M → ∞`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D

open scoped Real BigOperators Matrix ComplexConjugate
open MeasureTheory Filter Topology
open SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-! ### 1. Exact `K → ∞` Counterterm-Renormalized 2nd-Order Dirac Trace for Hodge Potentials -/

/-- Fourier-space Hodge gauge potential `Â_μ(m) = 2π i m_μ χ̂(m) + 2π i ∑_ν ε_{μν} m_ν φ̂(m)`. -/
def hodgeFourierGauge (χhat φhat : (ℤ × ℤ) → ℂ) : Fin 2 → (ℤ × ℤ) → ℂ
  | 0, m => Complex.I * (2 * Real.pi * (m.1 : ℝ) : ℂ) * χhat m +
      Complex.I * (2 * Real.pi * (m.2 : ℝ) : ℂ) * φhat m
  | 1, m => Complex.I * (2 * Real.pi * (m.2 : ℝ) : ℂ) * χhat m -
      Complex.I * (2 * Real.pi * (m.1 : ℝ) : ℂ) * φhat m

/-- Finite-mode gauge perturbation `V_K(A) = D_K(A) - D_K(0)` on `box2D K × Fin 2`. -/
def gaugePertMat (K : ℕ) (e : ℝ) (Ahat : Fin 2 → (ℤ × ℤ) → ℂ) :
    Matrix (box2D K × Fin 2) (box2D K × Fin 2) ℂ :=
  diracModeMat (box2D K) antiperiodicTwist e Ahat -
    diracModeMat (box2D K) antiperiodicTwist e (fun _ _ => 0)

/-- Counterterm-renormalized finite-mode 1-loop log-determinant
`-(1/2) Tr((D_K(0)⁻¹ V_K(A))²) - (e² / (4π)) ∑_{m ∈ F} (|Â₀(m)|² + |Â₁(m)|²)`. -/
def renormalizedOneLoopLogDet (K : ℕ) (e : ℝ) (F : Finset (ℤ × ℤ))
    (Ahat : Fin 2 → (ℤ × ℤ) → ℂ) : ℂ :=
  -(1 / 2 : ℂ) * Matrix.trace ((freeDiracPropMat (box2D K) antiperiodicTwist * gaugePertMat K e Ahat) ^ 2) -
    (((e ^ 2 / (4 * Real.pi)) * ∑ m ∈ F, (‖Ahat 0 m‖ ^ 2 + ‖Ahat 1 m‖ ^ 2) : ℝ) : ℂ)

/-- **Exact `K → ∞` Limit of the 2nd-Order (Quadratic / 1-Loop) Finite-Mode Dirac Trace:**
for any real finite-mode Hodge gauge potential `A = d χ + * d φ` supported on `F ⊆ ℤ² \ {(0,0)}`,
the counterterm-renormalized 2nd-order trace `-(1/2) Tr((D_K(0)⁻¹ V_K(A))²) - (e²/(4π)) ∫ |A|²`
converges as `K → ∞` to `-(e² / (2π)) ∑_{m ∈ F} |q_m|² |φ̂_m|²` (`= -(e² / (2π)) ∫_{T²} |∇φ|² dx`),
manifestly independent of the pure-gauge potential `χ` and generating `m_γ² = e² / π`. -/
theorem tendsto_renormalizedOneLoopLogDet_hodge (e : ℝ) (F : Finset (ℤ × ℤ))
    (hF0 : (0, 0) ∉ F)
    (χhat φhat : (ℤ × ℤ) → ℂ)
    (hχ_supp : ∀ m ∉ F, χhat m = 0) (hφ_supp : ∀ m ∉ F, φhat m = 0)
    (hχ_real : ∀ m, conj (χhat m) = χhat (-m)) (hφ_real : ∀ m, conj (φhat m) = φhat (-m)) :
    Tendsto (fun K : ℕ => renormalizedOneLoopLogDet K e F (hodgeFourierGauge χhat φhat)) atTop
      (nhds (((-(e ^ 2 / (2 * Real.pi)) * ∑ m ∈ F, ‖qC m‖ ^ 2 * ‖φhat m‖ ^ 2 : ℝ) : ℂ))) := by
  let Ahat := hodgeFourierGauge χhat φhat
  have hAplus : ∀ m, Ahat 0 m + Complex.I * Ahat 1 m = qC m * (Complex.I * χhat m + φhat m) := fun m => by
    simp only [Ahat, hodgeFourierGauge, qC]
    ring_nf; rw [Complex.I_sq]; ring
  have hA_supp : ∀ μ m, m ∉ F → Ahat μ m = 0 := fun μ m hm => by
    fin_cases μ <;> simp [Ahat, hodgeFourierGauge, hχ_supp m hm, hφ_supp m hm]
  have hA_real : ∀ μ m, conj (Ahat μ m) = Ahat μ (-m) := fun μ m => by
    fin_cases μ <;>
      simp only [Ahat, hodgeFourierGauge, map_add, map_sub, map_mul, map_ofNat, Complex.conj_I,
        Complex.conj_ofReal, hχ_real, hφ_real, Prod.fst_neg, Prod.snd_neg, Int.cast_neg,
        Complex.ofReal_neg] <;> ring
  have hT_entry : ∀ (K : ℕ) (k l : box2D K) (α β : Fin 2),
      (freeDiracPropMat (box2D K) antiperiodicTwist * gaugePertMat K e Ahat) (k, α) (l, β) =
        if α = 0 ∧ β = 0 then -(e : ℂ) * (Ahat 0 (k.1 - l.1) + Complex.I * Ahat 1 (k.1 - l.1)) / pC k.1
        else if α = 1 ∧ β = 1 then
          -(e : ℂ) * (Ahat 0 (k.1 - l.1) - Complex.I * Ahat 1 (k.1 - l.1)) / conj (pC k.1)
        else 0 := by
    intro K k l α β
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hzero : ∀ m : box2D K, m ≠ k →
        ∑ γ : Fin 2, freeDiracPropMat (box2D K) antiperiodicTwist (k, α) (m, γ) *
          gaugePertMat K e Ahat (m, γ) (l, β) = 0 := fun m hm =>
      Finset.sum_eq_zero fun γ _ => by simp [freeDiracPropMat, hm.symm]
    rw [Finset.sum_eq_single k (fun m _ hm => hzero m hm) (fun h => (h (Finset.mem_univ k)).elim)]
    have hns : ((normSq2D (diracMomentum antiperiodicTwist k.1) : ℝ) : ℂ) =
        pC k.1 * conj (pC k.1) := by
      simp only [pC, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, normSq2D]
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    have hp_ne : pC k.1 ≠ 0 := pC_ne_zero k.1
    have hpc_ne : conj (pC k.1) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hp_ne
    have hp_conj : conj (pC k.1) =
        (diracMomentum antiperiodicTwist k.1 0 : ℂ) -
          Complex.I * (diracMomentum antiperiodicTwist k.1 1 : ℂ) := by
      simp [pC, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    fin_cases α <;> fin_cases β
    · simp only [freeDiracPropMat, gaugePertMat, Matrix.sub_apply, diracModeMat, Matrix.of_apply,
        Fin.sum_univ_two, γ2E]
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add, mul_one, sub_zero,
        sub_self, ↓reduceIte, and_self]
      rw [hns, show (diracMomentum antiperiodicTwist k.1 0 : ℂ) +
          (diracMomentum antiperiodicTwist k.1 1 : ℂ) * -Complex.I = conj (pC k.1) by rw [hp_conj]; ring]
      field_simp [hp_ne, hpc_ne]; ring_nf; rw [hI3, Complex.I_sq]; ring
    · simp [freeDiracPropMat, gaugePertMat, diracModeMat, Fin.sum_univ_two, γ2E]
    · simp [freeDiracPropMat, gaugePertMat, diracModeMat, Fin.sum_univ_two, γ2E]
    · simp only [freeDiracPropMat, gaugePertMat, Matrix.sub_apply, diracModeMat, Matrix.of_apply,
        Fin.sum_univ_two, γ2E]
      simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, mul_one, sub_zero,
        sub_self, one_ne_zero, and_self, ↓reduceIte]
      rw [hns, show (diracMomentum antiperiodicTwist k.1 0 : ℂ) +
          (diracMomentum antiperiodicTwist k.1 1 : ℂ) * Complex.I = pC k.1 by simp [pC]; ring]
      field_simp [hp_ne, hpc_ne]; ring_nf; rw [hI3, Complex.I_sq]; ring
  have htr : ∀ K : ℕ,
      -(1 / 2 : ℂ) * Matrix.trace ((freeDiracPropMat (box2D K) antiperiodicTwist * gaugePertMat K e Ahat) ^ 2) =
        -(e : ℂ) ^ 2 * ∑ m ∈ F,
          (((Ahat 0 m + Complex.I * Ahat 1 m) * (Ahat 0 (-m) + Complex.I * Ahat 1 (-m)) *
            ∑ k ∈ (box2D K).filter (fun k => k - m ∈ box2D K), (pC k * pC (k - m))⁻¹).re : ℂ) := by
    intro K
    let T := freeDiracPropMat (box2D K) antiperiodicTwist * gaugePertMat K e Ahat
    have hsq : Matrix.trace (T ^ 2) =
        ∑ k ∈ box2D K, ∑ l ∈ box2D K,
          (e : ℂ) ^ 2 *
            (((Ahat 0 (k - l) + Complex.I * Ahat 1 (k - l)) *
              (Ahat 0 (l - k) + Complex.I * Ahat 1 (l - k)) / (pC k * pC l)) +
             ((Ahat 0 (k - l) - Complex.I * Ahat 1 (k - l)) *
              (Ahat 0 (l - k) - Complex.I * Ahat 1 (l - k)) / (conj (pC k) * conj (pC l)))) := by
      rw [sq, Matrix.trace]
      simp_rw [Matrix.diag_apply, Matrix.mul_apply]
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      have hsub_t : ∀ (k : box2D K),
          (∑ x : box2D K, (T (k, 0) (x, 0) * T (x, 0) (k, 0) + T (k, 0) (x, 1) * T (x, 1) (k, 0))) +
          (∑ x : box2D K, (T (k, 1) (x, 0) * T (x, 0) (k, 1) + T (k, 1) (x, 1) * T (x, 1) (k, 1))) =
          ∑ l : box2D K, (e : ℂ) ^ 2 *
            (((Ahat 0 (k.1 - l.1) + Complex.I * Ahat 1 (k.1 - l.1)) *
              (Ahat 0 (l.1 - k.1) + Complex.I * Ahat 1 (l.1 - k.1)) / (pC k.1 * pC l.1)) +
             ((Ahat 0 (k.1 - l.1) - Complex.I * Ahat 1 (k.1 - l.1)) *
              (Ahat 0 (l.1 - k.1) - Complex.I * Ahat 1 (l.1 - k.1)) / (conj (pC k.1) * conj (pC l.1)))) := by
        intro k
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => ?_
        dsimp only [T]
        rw [hT_entry K k l 0 0, hT_entry K l k 0 0, hT_entry K k l 0 1, hT_entry K l k 1 0,
          hT_entry K k l 1 0, hT_entry K l k 0 1, hT_entry K k l 1 1, hT_entry K l k 1 1]
        simp only [Fin.isValue, and_self, ↓reduceIte, zero_ne_one, one_ne_zero, and_false,
          false_and, mul_zero, add_zero, zero_add]
        ring
      simp_rw [hsub_t]
      rw [← Finset.sum_attach (box2D K)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_attach (box2D K)]; rfl
    rw [hsq]
    have hconj_pair : ∀ k l : ℤ × ℤ,
        ((Ahat 0 (k - l) + Complex.I * Ahat 1 (k - l)) *
          (Ahat 0 (l - k) + Complex.I * Ahat 1 (l - k)) / (pC k * pC l)) +
        ((Ahat 0 (k - l) - Complex.I * Ahat 1 (k - l)) *
          (Ahat 0 (l - k) - Complex.I * Ahat 1 (l - k)) / (conj (pC k) * conj (pC l))) =
        2 * (((Ahat 0 (k - l) + Complex.I * Ahat 1 (k - l)) *
          (Ahat 0 (l - k) + Complex.I * Ahat 1 (l - k)) / (pC k * pC l)).re : ℂ) := fun k l => by
      have hc : conj ((Ahat 0 (k - l) + Complex.I * Ahat 1 (k - l)) *
          (Ahat 0 (l - k) + Complex.I * Ahat 1 (l - k)) / (pC k * pC l)) =
          (Ahat 0 (k - l) - Complex.I * Ahat 1 (k - l)) *
          (Ahat 0 (l - k) - Complex.I * Ahat 1 (l - k)) / (conj (pC k) * conj (pC l)) := by
        simp only [map_div₀, map_mul, map_add, Complex.conj_I, hA_real, neg_sub]; ring
      rw [← hc, Complex.add_conj]; push_cast; rfl
    simp_rw [hconj_pair]
    have hpull : -(1 / 2 : ℂ) * ∑ k ∈ box2D K, ∑ l ∈ box2D K,
        (e : ℂ) ^ 2 * (2 * (((Ahat 0 (k - l) + Complex.I * Ahat 1 (k - l)) *
          (Ahat 0 (l - k) + Complex.I * Ahat 1 (l - k)) / (pC k * pC l)).re : ℂ)) =
        -(e : ℂ) ^ 2 * ∑ k ∈ box2D K, ∑ l ∈ box2D K,
          (((Ahat 0 (k - l) + Complex.I * Ahat 1 (k - l)) *
            (Ahat 0 (l - k) + Complex.I * Ahat 1 (l - k)) / (pC k * pC l)).re : ℂ) := by
      simp_rw [← mul_assoc, ← Finset.mul_sum]; ring
    rw [hpull]; congr 1
    have hre_sum : ∀ m : ℤ × ℤ,
        (((Ahat 0 m + Complex.I * Ahat 1 m) * (Ahat 0 (-m) + Complex.I * Ahat 1 (-m)) *
          ∑ k ∈ (box2D K).filter (fun k => k - m ∈ box2D K), (pC k * pC (k - m))⁻¹).re : ℂ) =
        ∑ k ∈ (box2D K).filter (fun k => k - m ∈ box2D K),
          (((Ahat 0 m + Complex.I * Ahat 1 m) * (Ahat 0 (-m) + Complex.I * Ahat 1 (-m)) /
            (pC k * pC (k - m))).re : ℂ) := fun m => by
      rw [Finset.mul_sum, Complex.re_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ => by rw [div_eq_mul_inv]
    simp_rw [hre_sum]
    have hinner_eq : ∀ k ∈ box2D K,
        ∑ l ∈ box2D K, (((Ahat 0 (k - l) + Complex.I * Ahat 1 (k - l)) *
          (Ahat 0 (l - k) + Complex.I * Ahat 1 (l - k)) / (pC k * pC l)).re : ℂ) =
        ∑ m ∈ F.filter (fun m => k - m ∈ box2D K),
          (((Ahat 0 m + Complex.I * Ahat 1 m) * (Ahat 0 (-m) + Complex.I * Ahat 1 (-m)) /
            (pC k * pC (k - m))).re : ℂ) := fun k _ => by
      rw [← Finset.sum_filter_of_ne (p := fun l => k - l ∈ F) fun l _ hne => by
        by_contra hnot
        exact hne (by simp [hA_supp 0 _ hnot, hA_supp 1 _ hnot])]
      refine Finset.sum_nbij' (fun l => k - l) (fun m => k - m)
        (fun l hl => by
          simp only [Finset.mem_filter] at hl ⊢; exact ⟨hl.2, by simpa [sub_sub_cancel] using hl.1⟩)
        (fun m hm => by
          simp only [Finset.mem_filter] at hm ⊢; exact ⟨hm.2, by simpa [sub_sub_cancel] using hm.1⟩)
        (fun l _ => sub_sub_cancel k l) (fun m _ => sub_sub_cancel k m)
        (fun l _ => by rw [neg_sub, sub_sub_cancel])
    calc ∑ k ∈ box2D K, ∑ l ∈ box2D K, _
        = ∑ k ∈ box2D K, ∑ m ∈ F, if k - m ∈ box2D K then
            (((Ahat 0 m + Complex.I * Ahat 1 m) * (Ahat 0 (-m) + Complex.I * Ahat 1 (-m)) /
              (pC k * pC (k - m))).re : ℂ) else 0 := by
          refine Finset.sum_congr rfl fun k hk => by rw [hinner_eq k hk, Finset.sum_filter]
      _ = ∑ m ∈ F, ∑ k ∈ box2D K, if k - m ∈ box2D K then
            (((Ahat 0 m + Complex.I * Ahat 1 m) * (Ahat 0 (-m) + Complex.I * Ahat 1 (-m)) /
              (pC k * pC (k - m))).re : ℂ) else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun m _ => (Finset.sum_filter _ _).symm
  change Tendsto (fun K : ℕ => renormalizedOneLoopLogDet K e F Ahat) atTop _
  unfold renormalizedOneLoopLogDet
  simp_rw [htr]
  have hlim_loop : Tendsto (fun K : ℕ =>
      -(e : ℂ) ^ 2 * ∑ m ∈ F,
        (((Ahat 0 m + Complex.I * Ahat 1 m) * (Ahat 0 (-m) + Complex.I * Ahat 1 (-m)) *
          ∑ k ∈ (box2D K).filter (fun k => k - m ∈ box2D K), (pC k * pC (k - m))⁻¹).re : ℂ))
      atTop
      (nhds (-(e : ℂ) ^ 2 * ∑ m ∈ F,
        (((Ahat 0 m + Complex.I * Ahat 1 m) * (Ahat 0 (-m) + Complex.I * Ahat 1 (-m)) *
          (-(conj (qC m) / (4 * Real.pi * qC m)))).re : ℂ))) := by
    refine (tendsto_finsetSum F fun m hm => ?_).const_mul (-(e : ℂ) ^ 2)
    have hm0 : m ≠ (0, 0) := fun h => hF0 (h ▸ hm)
    have h1 := (tendsto_box2D_chiral_loop_sum hm0).const_mul
      ((Ahat 0 m + Complex.I * Ahat 1 m) * (Ahat 0 (-m) + Complex.I * Ahat 1 (-m)))
    exact (Complex.continuous_ofReal.tendsto _).comp ((Complex.continuous_re.tendsto _).comp h1)
  have hlim_sub := hlim_loop.sub (tendsto_const_nhds (x :=
    (((e ^ 2 / (4 * Real.pi)) * ∑ m ∈ F, (‖Ahat 0 m‖ ^ 2 + ‖Ahat 1 m‖ ^ 2) : ℝ) : ℂ)))
  have hterm_re : ∀ m ∈ F,
      (((Ahat 0 m + Complex.I * Ahat 1 m) * (Ahat 0 (-m) + Complex.I * Ahat 1 (-m)) *
        (-(conj (qC m) / (4 * Real.pi * qC m)))).re : ℝ) =
      (‖qC m‖ ^ 2 / (4 * Real.pi)) * (‖φhat m‖ ^ 2 - ‖χhat m‖ ^ 2) := fun m hm => by
    have hm0 : m ≠ (0, 0) := fun h => hF0 (h ▸ hm)
    have hq_ne : qC m ≠ 0 := qC_ne_zero hm0
    have hq_neg : qC (-m) = -qC m := by
      unfold qC; simp only [Prod.fst_neg, Prod.snd_neg, Int.cast_neg]; push_cast; ring
    rw [hAplus m, hAplus (-m), hq_neg, ← hχ_real m, ← hφ_real m]
    have hprod_q : qC m * (-qC m) * -(conj (qC m) / (4 * Real.pi * qC m)) =
        ((‖qC m‖ ^ 2 / (4 * Real.pi) : ℝ) : ℂ) := by
      have hqc : qC m * conj (qC m) = ((‖qC m‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [show qC m * (-qC m) * -(conj (qC m) / (4 * Real.pi * qC m)) =
          (qC m * conj (qC m)) / (4 * Real.pi : ℂ) by field_simp [hq_ne], hqc]
      push_cast; rfl
    have hcomb : (qC m * (Complex.I * χhat m + φhat m)) *
        (-qC m * (Complex.I * conj (χhat m) + conj (φhat m))) *
        -(conj (qC m) / (4 * Real.pi * qC m)) =
        ((‖qC m‖ ^ 2 / (4 * Real.pi) : ℝ) : ℂ) *
          ((Complex.I * χhat m + φhat m) * (Complex.I * conj (χhat m) + conj (φhat m))) := by
      linear_combination ((Complex.I * χhat m + φhat m) * (Complex.I * conj (χhat m) + conj (φhat m))) * hprod_q
    rw [hcomb, Complex.re_ofReal_mul]
    congr 1
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.mul_re, Complex.add_re, Complex.add_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    ring
  have hct_mode : ∀ m : ℤ × ℤ,
      ‖Ahat 0 m‖ ^ 2 + ‖Ahat 1 m‖ ^ 2 = ‖qC m‖ ^ 2 * (‖χhat m‖ ^ 2 + ‖φhat m‖ ^ 2) := fun m => by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Ahat, hodgeFourierGauge, qC, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hlim_eq :
      -(e : ℂ) ^ 2 * ∑ m ∈ F,
        (((Ahat 0 m + Complex.I * Ahat 1 m) * (Ahat 0 (-m) + Complex.I * Ahat 1 (-m)) *
          (-(conj (qC m) / (4 * Real.pi * qC m)))).re : ℂ) -
        (((e ^ 2 / (4 * Real.pi)) * ∑ m ∈ F, (‖Ahat 0 m‖ ^ 2 + ‖Ahat 1 m‖ ^ 2) : ℝ) : ℂ) =
      (((-(e ^ 2 / (2 * Real.pi)) * ∑ m ∈ F, ‖qC m‖ ^ 2 * ‖φhat m‖ ^ 2 : ℝ) : ℂ)) := by
    simp_rw [hct_mode]
    rw [Finset.sum_congr rfl fun m hm => by rw [hterm_re m hm]]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]; ring
  rwa [hlim_eq] at hlim_sub

/-! ### 2. Non-Perturbative Fujikawa Heat-Kernel Determinant (`t → 0⁺`) & Pauli–Villars Limit -/

/-- Heat-kernel regulated Fujikawa chiral-homotopy log-determinant at proper time `t > 0`
along `A_s = d χ + s (* d φ)` (`F_{01}(A_s) = -s Δφ`, manifestly independent of `χ`). -/
def fujikawaLogDet (t e : ℝ) (φ lapφ : ℝ × ℝ → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1,
    (-2 * e) * ∫ x in unitSquare, φ x * (Matrix.trace (γ52E * heatKernelDiag2D t e (-s * lapφ x))).re

private lemma abs_sinh_div_le_cosh {u M : ℝ} (hu : |u| ≤ M) (hne : u ≠ 0) :
    |Real.sinh u / u| ≤ Real.cosh M := by
  have hd_cosh : ∀ x : ℝ, HasDerivAt Real.cosh (Real.sinh x) x := fun x =>
    ((((Real.hasDerivAt_exp x).add ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).div_const 2).congr_deriv
      (by rw [Real.sinh_eq]; ring)).congr_of_eventuallyEq (Eventually.of_forall Real.cosh_eq)
  have hd_sinh : ∀ x : ℝ, HasDerivAt Real.sinh (Real.cosh x) x := fun x =>
    ((((Real.hasDerivAt_exp x).sub ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x))).div_const 2).congr_deriv
      (by rw [Real.cosh_eq]; ring)).congr_of_eventuallyEq (Eventually.of_forall Real.sinh_eq)
  have hsinh_pos : ∀ {x : ℝ}, 0 < x → 0 < Real.sinh x := fun {x} hx => by
    rw [Real.sinh_eq]
    have hlt : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hcosh_mono : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → Real.cosh a ≤ Real.cosh b := fun ha hab =>
    monotoneOn_of_deriv_nonneg (convex_Ici 0) Real.continuous_cosh.continuousOn
      (fun x _ => (hd_cosh x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hd_cosh x).deriv]
        have hx0 : 0 ≤ x := interior_subset hx
        rcases eq_or_lt_of_le hx0 with rfl | hpos
        · simp
        · exact (hsinh_pos hpos).le)
      (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr (ha.trans hab)) hab
  have hbound : ∀ x : ℝ, 0 < x → x ≤ M → Real.sinh x / x ≤ Real.cosh M := fun x hx hle => by
    obtain ⟨c, ⟨hc0, hcx⟩, hmc⟩ := exists_hasDerivAt_eq_slope Real.sinh Real.cosh hx
      (fun y _ => Real.continuous_sinh.continuousAt.continuousWithinAt)
      (fun y _ => hd_sinh y)
    simp only [Real.sinh_zero, sub_zero] at hmc
    rw [← hmc]; exact hcosh_mono hc0.le (hcx.le.trans hle)
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hpos' : 0 < -u := neg_pos.mpr hneg
    rw [show Real.sinh u / u = Real.sinh (-u) / (-u) by rw [Real.sinh_neg]; ring,
      abs_of_pos (div_pos (hsinh_pos hpos') hpos')]
    exact hbound (-u) hpos' (by rwa [abs_of_neg hneg] at hu)
  · rw [abs_of_pos (div_pos (hsinh_pos hpos) hpos)]
    exact hbound u hpos (by rwa [abs_of_pos hpos] at hu)

/-- **Small-Proper-Time Limit (`t → 0⁺`) of the Fujikawa Chiral-Homotopy Functional:**
along `A_s = d χ + s (* d φ)` (`s ∈ [0, 1]`), for continuous periodic `φ, Δφ` on `T² = [0, 1]²`
with Green's identity `-∫_{T²} φ Δφ = I_grad`, the proper-time regulated functional
`exp (fujikawaLogDet t e φ lapφ)` converges as `t → 0⁺` to `exp(-(e² / (2π)) I_grad)`,
independent of `χ` and satisfying the diamagnetic bound `≤ 1`. -/
theorem tendsto_fujikawaDet_ratio (e I_grad : ℝ) {φ lapφ : ℝ × ℝ → ℝ}
    (hφ : Continuous φ) (hlap : Continuous lapφ)
    (hgreen : -(∫ x in unitSquare, φ x * lapφ x) = I_grad) :
    Tendsto (fun t : ℝ => Real.exp (fujikawaLogDet t e φ lapφ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (-(e ^ 2 / (2 * Real.pi)) * I_grad))) ∧
    (0 ≤ I_grad → Real.exp (-(e ^ 2 / (2 * Real.pi)) * I_grad) ≤ 1) ∧
    (e ^ 2 / (2 * Real.pi)) * I_grad = (1 / 2) * schwingerMass e ^ 2 * I_grad := by
  have hmass : (e ^ 2 / (2 * Real.pi)) * I_grad = (1 / 2) * schwingerMass e ^ 2 * I_grad := by
    rw [schwingerMass_sq]; ring
  have hdiamag : 0 ≤ I_grad → Real.exp (-(e ^ 2 / (2 * Real.pi)) * I_grad) ≤ 1 := fun hI =>
    Real.exp_le_one_iff.mpr (by nlinarith [div_nonneg (sq_nonneg e) (by positivity : (0 : ℝ) < 2 * Real.pi).le])
  refine ⟨?_, hdiamag, hmass⟩
  suffices hlog : Tendsto (fun t : ℝ => fujikawaLogDet t e φ lapφ)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(e ^ 2 / (2 * Real.pi)) * I_grad)) by
    exact (Real.continuous_exp.tendsto _).comp hlog
  obtain ⟨Mφ, hMφ⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).exists_bound_of_continuousOn hφ.continuousOn
  obtain ⟨Ml, hMl⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).exists_bound_of_continuousOn hlap.continuousOn
  let Bφ := max Mφ 0
  let Bl := max Ml 0
  let Cdom : ℝ := |e| * Bl * Real.cosh (|e| * Bl) / (2 * Real.pi)
  have htr_re : ∀ t s : ℝ, ∀ x : ℝ × ℝ,
      (Matrix.trace (γ52E * heatKernelDiag2D t e (-s * lapφ x))).re =
        Real.sinh (t * e * (-s * lapφ x)) / (2 * Real.pi * t) := fun t s x => by
    rw [trace_γ52E_heatKernelDiag2D, Complex.ofReal_re]
  have hpt_bd : ∀ (t s : ℝ) (x : ℝ × ℝ), 0 < t → t ≤ 1 → s ∈ Set.Icc (0 : ℝ) 1 → x ∈ unitSquare →
      |Real.sinh (t * e * (-s * lapφ x)) / (2 * Real.pi * t)| ≤ Cdom := fun t s x ht ht1 hs hx => by
    have hlap_le : |lapφ x| ≤ Bl :=
      (by simpa [Real.norm_eq_abs] using hMl x hx : |lapφ x| ≤ Ml).trans (le_max_left _ _)
    by_cases hu : t * e * (-s * lapφ x) = 0
    · rw [hu, Real.sinh_zero, zero_div, abs_zero]; dsimp only [Cdom]; positivity
    · have hBl_nn : 0 ≤ Bl := le_max_right _ _
      have hfac : Real.sinh (t * e * (-s * lapφ x)) / (2 * Real.pi * t) =
          (e * (-s * lapφ x) / (2 * Real.pi)) *
            (Real.sinh (t * e * (-s * lapφ x)) / (t * e * (-s * lapφ x))) := by
        have h1 : e * s * lapφ x ≠ 0 := fun h =>
          hu (by rw [show t * e * (-s * lapφ x) = -t * (e * s * lapφ x) by ring, h, mul_zero])
        field_simp [ht.ne', h1, Real.pi_ne_zero]
        rw [mul_div_cancel_left₀ _ h1]
      rw [hfac, abs_mul]
      have hu_le : |t * e * (-s * lapφ x)| ≤ |e| * Bl := by
        rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos ht, abs_of_nonneg hs.1]
        calc t * |e| * (s * |lapφ x|)
            ≤ 1 * |e| * (1 * Bl) :=
              mul_le_mul (mul_le_mul_of_nonneg_right ht1 (abs_nonneg e))
                (mul_le_mul hs.2 hlap_le (abs_nonneg _) zero_le_one)
                (mul_nonneg hs.1 (abs_nonneg _)) (mul_nonneg zero_le_one (abs_nonneg e))
          _ = |e| * Bl := by ring
      have h1 : |e * (-s * lapφ x) / (2 * Real.pi)| ≤ |e| * Bl / (2 * Real.pi) := by
        rw [abs_div, abs_mul, abs_mul, abs_neg, abs_of_nonneg hs.1,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by nlinarith [hs.2, abs_nonneg (lapφ x)]) (abs_nonneg e))
          (by positivity)
      calc |e * (-s * lapφ x) / (2 * Real.pi)| *
            |Real.sinh (t * e * (-s * lapφ x)) / (t * e * (-s * lapφ x))|
          ≤ (|e| * Bl / (2 * Real.pi)) * Real.cosh (|e| * Bl) :=
            mul_le_mul h1 (abs_sinh_div_le_cosh hu_le hu) (abs_nonneg _)
              (div_nonneg (mul_nonneg (abs_nonneg e) hBl_nn) (by positivity))
        _ = Cdom := by dsimp only [Cdom]; ring
  have hinner_lim : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      Tendsto (fun t : ℝ => (-2 * e) * ∫ x in unitSquare, φ x *
        (Matrix.trace (γ52E * heatKernelDiag2D t e (-s * lapφ x))).re)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds ((-2 * e) * ∫ x in unitSquare, φ x * (e * (-s * lapφ x) / (2 * Real.pi)))) := by
    intro s hs
    simp_rw [htr_re]
    refine Tendsto.const_mul (-2 * e) ?_
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun _ => Bφ * Cdom)
      (Eventually.of_forall fun t => (by fun_prop : Continuous fun x =>
        φ x * (Real.sinh (t * e * (-s * lapφ x)) / (2 * Real.pi * t))).aestronglyMeasurable)
      ?_ (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)) ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      filter_upwards [ae_restrict_mem measurableSet_unitSquare] with x hx
      rw [Real.norm_eq_abs, abs_mul]
      have hφ_le : |φ x| ≤ Bφ :=
        (by simpa [Real.norm_eq_abs] using hMφ x hx : |φ x| ≤ Mφ).trans (le_max_left _ _)
      exact mul_le_mul hφ_le (hpt_bd t s x ht.1 ht.2.le hs hx) (abs_nonneg _) (le_max_right _ _)
    · filter_upwards [ae_restrict_mem measurableSet_unitSquare] with x _
      exact ((tendsto_fujikawa_chiral_anomaly_2D e (-s * lapφ x)).mono_left
        (nhdsWithin_mono 0 fun t (ht : 0 < t) => ht.ne')).const_mul (φ x)
  have houter : Tendsto (fun t : ℝ => fujikawaLogDet t e φ lapφ)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ s in (0 : ℝ)..1, (-2 * e) * ∫ x in unitSquare, φ x * (e * (-s * lapφ x) / (2 * Real.pi)))) := by
    unfold fujikawaLogDet
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ => |-2 * e| * (Bφ * Cdom))
      (Eventually.of_forall fun t => ?_) ?_
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top.ne)) ?_
    · simp_rw [htr_re]
      have hmeas_joint : StronglyMeasurable fun p : ℝ × (ℝ × ℝ) =>
          φ p.2 * (Real.sinh (t * e * (-p.1 * lapφ p.2)) / (2 * Real.pi * t)) :=
        (by fun_prop : Continuous _).stronglyMeasurable
      exact (hmeas_joint.integral_prod_right.aestronglyMeasurable).const_mul (-2 * e)
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have hle : ‖∫ x in unitSquare, φ x * (Matrix.trace (γ52E * heatKernelDiag2D t e (-s * lapφ x))).re‖ ≤
          (Bφ * Cdom) * (volume unitSquare).toReal := by
        refine MeasureTheory.norm_setIntegral_le_of_norm_le_const (by rw [volume_unitSquare]; exact ENNReal.one_lt_top) ?_
        intro x hx
        rw [htr_re, Real.norm_eq_abs, abs_mul]
        have hφ_le : |φ x| ≤ Bφ :=
          (by simpa [Real.norm_eq_abs] using hMφ x hx : |φ x| ≤ Mφ).trans (le_max_left _ _)
        exact mul_le_mul hφ_le (hpt_bd t s x ht.1 ht.2.le ⟨hs.1.le, hs.2⟩ hx) (abs_nonneg _) (le_max_right _ _)
      simpa [Real.norm_eq_abs, volume_unitSquare] using hle
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact hinner_lim s ⟨hs.1.le, hs.2⟩
  have hval : ∀ s : ℝ, (-2 * e) * ∫ x in unitSquare, φ x * (e * (-s * lapφ x) / (2 * Real.pi)) =
      (-(e ^ 2 / Real.pi) * I_grad) * s := fun s => by
    have hrew : (fun x : ℝ × ℝ => φ x * (e * (-s * lapφ x) / (2 * Real.pi))) =
        fun x => (-(e * s / (2 * Real.pi))) * (φ x * lapφ x) := funext fun x => by ring
    rw [hrew, integral_const_mul, show ∫ x in unitSquare, φ x * lapφ x = -I_grad by linarith]
    field_simp [Real.pi_ne_zero]
  have hlim_eq : (∫ s in (0 : ℝ)..1, (-2 * e) * ∫ x in unitSquare, φ x * (e * (-s * lapφ x) / (2 * Real.pi))) =
      -(e ^ 2 / (2 * Real.pi)) * I_grad := by
    simp_rw [hval]
    rw [intervalIntegral.integral_const_mul, integral_id]
    norm_num; ring
  rwa [hlim_eq] at houter

/-! ### 3. Gauge-Invariant Pauli–Villars Regulator Limit (`M → ∞`) -/

/-- Gauge-invariant Pauli–Villars regulated 2D vacuum polarization `Π_PV(k²; M) = Π(k², 0) - Π(k², M)`. -/
def pauliVillarsVacuumPol (e ksq M : ℝ) : ℝ :=
  vacuumPolScalar e ksq 0 - vacuumPolScalar e ksq M

/-- Uniform heavy-regulator bound `0 ≤ Π(k², M) ≤ e² / (6π M²)` for `k² ≥ 0, M > 0`,
and exact Pauli–Villars limit `k² Π_PV(k²; M) → m_γ² = e² / π` as `M → ∞`. -/
theorem tendsto_pauliVillars_schwingerMass (e : ℝ) {ksq : ℝ} (hk : 0 < ksq) :
    (∀ M > 0, 0 ≤ vacuumPolScalar e ksq M ∧ vacuumPolScalar e ksq M ≤ e ^ 2 / (6 * Real.pi * M ^ 2)) ∧
    Tendsto (fun M : ℝ => ksq * pauliVillarsVacuumPol e ksq M) atTop (nhds (schwingerMass e ^ 2)) := by
  have hbd : ∀ M > 0, 0 ≤ vacuumPolScalar e ksq M ∧
      vacuumPolScalar e ksq M ≤ e ^ 2 / (6 * Real.pi * M ^ 2) := fun M hM => by
    constructor
    · unfold vacuumPolScalar
      refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg zero_le_one fun x hx => ?_)
      have hxx : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (by linarith [hx.2])
      exact div_nonneg hxx (by nlinarith [sq_nonneg M])
    · rw [← vacuumPolScalar_zero_mom e hM.ne']
      unfold vacuumPolScalar
      refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on zero_le_one ?_ ?_ fun x hx => ?_)
        (by positivity)
      · exact (ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => by
          have : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (by linarith [hx.2])
          nlinarith [sq_pos_of_pos hM]).intervalIntegrable_of_Icc zero_le_one
      · exact (ContinuousOn.div (by fun_prop) (by fun_prop) fun x _ => by
          nlinarith [sq_pos_of_pos hM]).intervalIntegrable_of_Icc zero_le_one
      · have hxx : 0 ≤ x * (1 - x) := mul_nonneg hx.1 (by linarith [hx.2])
        exact div_le_div_of_nonneg_left hxx (by nlinarith [sq_pos_of_pos hM]) (by nlinarith)
  refine ⟨hbd, ?_⟩
  have hM0 : Tendsto (fun M : ℝ => vacuumPolScalar e ksq M) atTop (nhds 0) := by
    have hhi : Tendsto (fun M : ℝ => e ^ 2 / (6 * Real.pi * M ^ 2)) atTop (nhds 0) := by
      have hsq : Tendsto (fun M : ℝ => 6 * Real.pi * M ^ 2) atTop atTop :=
        (tendsto_pow_atTop two_ne_zero).const_mul_atTop (by positivity)
      exact tendsto_const_nhds.div_atTop hsq
    refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun M hM => (hbd M (by linarith)).1⟩)
      (eventually_atTop.mpr ⟨1, fun M hM => (hbd M (by linarith)).2⟩) hhi
  have hPV : Tendsto (fun M : ℝ => pauliVillarsVacuumPol e ksq M) atTop
      (nhds (e ^ 2 / (Real.pi * ksq))) := by
    unfold pauliVillarsVacuumPol
    rw [vacuumPolScalar_massless e hk.ne']
    simpa using tendsto_const_nhds.sub hM0
  have hmul := hPV.const_mul ksq
  rwa [show ksq * (e ^ 2 / (Real.pi * ksq)) = schwingerMass e ^ 2 by
    rw [schwingerMass_sq]; field_simp [hk.ne', Real.pi_ne_zero]] at hmul

/-- Concrete non-vacuity sanity check: `e = 1`, gradient energy `(2π)²` verifies strict
diamagnetic factor `< 1` and exact match with `(1/2) m_γ² I_grad`. -/
theorem schwinger_determinant_nonvacuity_check :
    Real.exp (-(1 ^ 2 / (2 * Real.pi)) * (2 * Real.pi) ^ 2) < 1 ∧
    (1 ^ 2 / (2 * Real.pi)) * (2 * Real.pi) ^ 2 = (1 / 2) * schwingerMass 1 ^ 2 * (2 * Real.pi) ^ 2 := by
  refine ⟨Real.exp_lt_one_iff.mpr ?_, ?_⟩
  · have hpos : 0 < (1 ^ 2 / (2 * Real.pi)) * (2 * Real.pi) ^ 2 := by positivity
    linarith
  · rw [schwingerMass_sq]; ring

end

end SymmetryPhysics.QFT2D.Schwinger2D
