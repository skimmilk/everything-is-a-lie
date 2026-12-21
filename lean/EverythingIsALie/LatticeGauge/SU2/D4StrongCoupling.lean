/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.SU2.D4ReflectionPositivity

/-!
# 4D Finite-Volume `SU(2)` Haar–Weyl Bridge, Exact `1 × 1` Plaquette Bounds & Decoupled `R × T` Area Law

Builds on `LatticeSU2D4ReflectionPositivity` to establish finite-volume `SU(2)` strong-coupling
character-expansion and Wilson-loop bounds directly on the `CompactSU 2` Haar measure:
1. **Haar–Weyl bridge** (`su2Haar_eq_weylHaar`, `su2Haar_exp_eq_plaqZ`, `su2Haar_trace_exp_eq_plaqW`)
   and exact entrywise Cayley–Hamilton matrix integral (`su2Haar_entry_exp_eq_plaqW`).
2. **Exact 4D `1 × 1` single-plaquette evaluation & bounds** (`su2_4d_single_plaq_exact_and_bounds`)
   on `su2ConfigMeasure4D ![1, 1, 0, 0]`: exact ratio `W_p(β) / Z_p(β)`, vanishes at `β = 0`,
   strictly positive for `β > 0`, `< 1` for all `β`, and `≤ (β / 4) * exp β` for `β ≥ 0`.
3. **Exact finite-volume decoupled `R × T` non-Abelian `SU(2)` Wilson-loop area law**
   (`su2_decoupled_prod_haar_exact`, `su2_decoupled_rect_wilson_area_law`) with positive string
   tension `su2StringTension2D β ≥ log (4 / β) - β`.
4. **Master theorem** (`lattice_su2_d4_reflection_positivity_master`) combining finite-volume 4D
   `SU(2)` Haar measure positivity, temporal-gauge factorization, crossing-kernel positive
   definiteness, OS reflection positivity, `1 × 1` plaquette bounds, and decoupled `R × T` area law.

**Scope boundary:** All results hold strictly on finite lattices (with the area law on decoupled
independent plaquette products). The 4D thermodynamic limit, uniform-in-volume 4D `SU(2)` area law,
continuum scaling `β → ∞`, and 4D Yang–Mills mass gap remain open.
-/

namespace EverythingIsALie.LatticeGauge.SU2D4
open EverythingIsALie.CompactLie
open EverythingIsALie.LatticeGauge EverythingIsALie.Lie MeasureTheory
open scoped BigOperators Matrix Real
noncomputable section

/-! ### 1. Haar–Weyl Bridge & Entrywise Cayley–Hamilton Boltzmann Integral -/

/-- Entrywise Cayley–Hamilton identity on `CompactSU 2`: `(U + U⁻¹)_{ij} = δ_{ij} Re Tr(U)`. -/
theorem su2_entry_add_inv (U : CompactSU 2) (i j : Fin 2) :
    U.1 i j + (U⁻¹).1 i j = if i = j then ((su2TraceM U : ℝ) : ℂ) else 0 := by
  rw [su2TraceM_eq_two_re]; change U.1 i j + (star U.1) i j = _; rw [← e4ToMat2_mat2ToE4_su2 U]
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [e4ToMat2, mat2ToE4, Matrix.star_apply] <;> ring

private lemma integral_complex_ofReal_su2 {f : CompactSU 2 → ℝ} (hf : Continuous f) :
    (∫ U, ((f U : ℝ) : ℂ) ∂su2HaarMeasure) = ((∫ U, f U ∂su2HaarMeasure : ℝ) : ℂ) :=
  Complex.ofRealCLM.integral_comp_comm (integrable_of_continuous_compact hf)

theorem su2Haar_eq_weylHaar {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∫ U, φ (su2TraceM U / 2) ∂su2HaarMeasure = su2WeylHaar (fun θ => φ (Real.cos θ)) := by
  have htr : ∀ θ : ℝ, su2TraceM (su2Torus θ) / 2 = Real.cos θ := fun θ => by
    rw [su2TraceM_eq_two_re]; simp [su2Torus, Complex.exp_ofReal_mul_I_re]
  have hC := su2_haar_weyl_integration_zero_pi su2HaarMeasure (fun U => ((φ (su2TraceM U / 2) : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp (hφ.comp (su2TraceM_continuous.div_const 2))) (fun g h => by simp [su2TraceM_conj])
  simp_rw [htr, ← Complex.ofReal_mul] at hC
  rw [integral_complex_ofReal_su2 (f := fun U => φ (su2TraceM U / 2)) (hφ.comp (su2TraceM_continuous.div_const 2)),
    intervalIntegral.integral_ofReal, ← Complex.ofReal_mul] at hC
  exact Complex.ofReal_injective hC

theorem su2Haar_exp_eq_plaqZ (β : ℝ) :
    ∫ U, Real.exp ((β / 2) * su2TraceM U) ∂su2HaarMeasure = su2PlaqZ β := by
  simpa [su2PlaqZ, show ∀ x : ℝ, β * (x / 2) = (β / 2) * x from fun _ => by ring] using
    su2Haar_eq_weylHaar (φ := fun t => Real.exp (β * t)) (by fun_prop)

theorem su2Haar_trace_exp_eq_plaqW (β : ℝ) :
    ∫ U, (su2TraceM U / 2) * Real.exp ((β / 2) * su2TraceM U) ∂su2HaarMeasure = su2PlaqW β := by
  simpa [su2PlaqW, show ∀ x : ℝ, β * (x / 2) = (β / 2) * x from fun _ => by ring] using
    su2Haar_eq_weylHaar (φ := fun t => t * Real.exp (β * t)) (by fun_prop)

/-- **Exact Non-Abelian `SU(2)` Matrix-Entry Boltzmann Integral** via Cayley–Hamilton:
`∫_{SU(2)} exp((β / 2) Re Tr U) · U_{ij} dU = δ_{ij} W_p(β)`. -/
theorem su2Haar_entry_exp_eq_plaqW (β : ℝ) (i j : Fin 2) :
    ∫ U, ((Real.exp ((β / 2) * su2TraceM U) : ℝ) : ℂ) * U.1 i j ∂su2HaarMeasure =
      if i = j then ((su2PlaqW β : ℝ) : ℂ) else 0 := by
  let F : CompactSU 2 → ℂ := fun U => ((Real.exp ((β / 2) * su2TraceM U) : ℝ) : ℂ) * U.1 i j
  have hFc : Continuous F :=
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul su2TraceM_continuous))).mul (continuous_su2_entry i j)
  have h2 : (2 : ℂ) * ∫ U, F U ∂su2HaarMeasure = (2 : ℂ) * (if i = j then ((su2PlaqW β : ℝ) : ℂ) else 0) := by
    calc (2 : ℂ) * ∫ U, F U ∂su2HaarMeasure
        = (∫ U, F U ∂su2HaarMeasure) + ∫ U, F U⁻¹ ∂su2HaarMeasure := by rw [mp_integral_comp measurePreserving_inv_su2 hFc]; ring
      _ = ∫ U, (F U + F U⁻¹) ∂su2HaarMeasure := (integral_add (integrable_of_continuous_compact hFc) (integrable_of_continuous_compact (hFc.comp continuous_inv))).symm
      _ = ∫ U, (if i = j then ((su2TraceM U * Real.exp ((β / 2) * su2TraceM U) : ℝ) : ℂ) else 0) ∂su2HaarMeasure :=
          integral_congr_ae (Filter.Eventually.of_forall fun U => by
            simp only [F, su2TraceM_inv, ← mul_add, su2_entry_add_inv]; split_ifs <;> [rw [← Complex.ofReal_mul, mul_comm]; simp])
      _ = _ := by
          split_ifs
          · rw [integral_complex_ofReal_su2 (f := fun U => su2TraceM U * Real.exp ((β / 2) * su2TraceM U))
                (su2TraceM_continuous.mul (Real.continuous_exp.comp (continuous_const.mul su2TraceM_continuous))),
              ← su2Haar_trace_exp_eq_plaqW β, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← integral_const_mul]
            congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun U => by ring)
          · simp
  exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) h2

/-! ### 2. Exact 4D `1 × 1` Single-Plaquette Evaluation & Non-Perturbative Bounds -/

def unitPlaqL4 : Fin 4 → ℕ := ![1, 1, 0, 0]
def unitPlaq0 : Plaq4D unitPlaqL4 := ⟨⟨(0, 1), by decide⟩, ⟨fun _ => 0, by decide, by decide⟩⟩
def plaqExpect4D (L : Fin 4 → ℕ) (p : Plaq4D L) (β : ℝ) : ℝ :=
  (∫ U, (su2TraceM (plaqSU2M_4D U p) / 2) * wilsonBoltzmannSU2M_4D β U ∂(su2ConfigMeasure4D L)) / partitionFn4D L β

private lemma unitPlaq4D_eq_zero (p : Plaq4D unitPlaqL4) : p = unitPlaq0 := by
  rcases p with ⟨⟨⟨μ, ν⟩, hμν⟩, ⟨v, hμ, hν⟩⟩; dsimp only at hμν hμ hν
  fin_cases μ <;> fin_cases ν <;> try exact absurd hμν (by decide)
  all_goals try (simp [unitPlaqL4] at hμ hν)
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun σ => ?_)))
  fin_cases σ
  · exact hμ
  · exact hν
  · exact Fin.ext (Nat.lt_one_iff.mp (by simpa [unitPlaqL4] using (v 2).2))
  · exact Fin.ext (Nat.lt_one_iff.mp (by simpa [unitPlaqL4] using (v 3).2))

theorem su2_4d_single_plaq_pushforward {f : CompactSU 2 → ℝ} (hf : Continuous f) :
    ∫ U, f (plaqSU2M_4D U unitPlaq0) ∂(su2ConfigMeasure4D unitPlaqL4) = ∫ V, f V ∂su2HaarMeasure := by
  let e0 : SU2Link4D unitPlaqL4 := mkLink4D (fun _ => 0) 0 (by decide)
  let splitL : CompactSU 2 × ({e : SU2Link4D unitPlaqL4 // e ≠ e0} → CompactSU 2) → SU2Config4D unitPlaqL4 :=
    fun p e => if h : e = e0 then p.1 else p.2 ⟨e, h⟩
  have hcont : Continuous splitL := continuous_pi fun e => by unfold splitL; split_ifs; exact continuous_fst; exact (continuous_apply _).comp continuous_snd
  have hmp : MeasurePreserving splitL (su2HaarMeasure.prod (Measure.pi fun _ : {e : SU2Link4D unitPlaqL4 // e ≠ e0} => su2HaarMeasure)) (su2ConfigMeasure4D unitPlaqL4) := by
    refine ⟨hcont.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [Measure.map_apply hcont.measurable (MeasurableSet.univ_pi hs),
      show splitL ⁻¹' (Set.univ.pi s) = s e0 ×ˢ Set.univ.pi (fun e : {e : SU2Link4D unitPlaqL4 // e ≠ e0} => s e.1) from by
        ext ⟨u0, uR⟩; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod, splitL]
        refine ⟨fun h => ⟨by simpa using h e0, fun e => by simpa [e.2] using h e.1⟩, fun ⟨h0, hR⟩ e => ?_⟩
        by_cases he : e = e0
        · subst he; simpa using h0
        · simpa [he] using hR ⟨e, he⟩,
      Measure.prod_prod, Measure.pi_pi, ← Finset.mul_prod_erase (Finset.univ : Finset (SU2Link4D unitPlaqL4)) (fun e => su2HaarMeasure (s e)) (Finset.mem_univ e0)]
    congr 1; exact (Finset.prod_subtype (Finset.univ.erase e0) (p := fun e => e ≠ e0) (fun _ => by simp) (fun e => su2HaarMeasure (s e))).symm
  have hfc : Continuous (fun U : SU2Config4D unitPlaqL4 => f (plaqSU2M_4D U unitPlaq0)) := hf.comp (plaqSU2M_4D_continuous unitPlaq0)
  rw [← mp_integral_comp hmp hfc, integral_prod_symm (fun p => f (plaqSU2M_4D (splitL p) unitPlaq0)) (integrable_of_continuous_compact (hfc.comp hcont))]
  have hinner : ∀ uR : {e : SU2Link4D unitPlaqL4 // e ≠ e0} → CompactSU 2, (∫ u0, f (plaqSU2M_4D (splitL (u0, uR)) unitPlaq0) ∂su2HaarMeasure) = ∫ V, f V ∂su2HaarMeasure := fun uR => by
    let e2 : SU2Link4D unitPlaqL4 := mkLink4D (step4D (fun _ => 0) 0 (by decide)) 1 (by decide)
    let e3 : SU2Link4D unitPlaqL4 := mkLink4D (step4D (fun _ => 0) 1 (by decide)) 0 (by decide)
    let e4 : SU2Link4D unitPlaqL4 := mkLink4D (fun _ => 0) 1 (by decide)
    have h2 : e2 ≠ e0 := by decide
    have h3 : e3 ≠ e0 := by decide
    have h4 : e4 ≠ e0 := by decide
    set rest : CompactSU 2 := uR ⟨e2, h2⟩ * (uR ⟨e3, h3⟩)⁻¹ * (uR ⟨e4, h4⟩)⁻¹
    simp_rw [show ∀ u0 : CompactSU 2, plaqSU2M_4D (splitL (u0, uR)) unitPlaq0 = u0 * rest from fun u0 => by
      change splitL (u0, uR) e0 * splitL (u0, uR) e2 * (splitL (u0, uR) e3)⁻¹ * (splitL (u0, uR) e4)⁻¹ = u0 * rest; simp only [splitL, ↓reduceDIte, h2, h3, h4, rest]; group]
    exact mp_integral_comp (measurePreserving_mul_right su2HaarMeasure rest) hf
  simp_rw [hinner]; simp

/-- **Exact 4D `1 × 1` Single-Plaquette Evaluation & Non-Perturbative Bounds** on `su2ConfigMeasure4D ![1, 1, 0, 0]`. -/
theorem su2_4d_single_plaq_exact_and_bounds (β : ℝ) :
    partitionFn4D unitPlaqL4 β = su2PlaqZ β ∧ plaqExpect4D unitPlaqL4 unitPlaq0 β = su2PlaqW β / su2PlaqZ β ∧
    plaqExpect4D unitPlaqL4 unitPlaq0 0 = 0 ∧ plaqExpect4D unitPlaqL4 unitPlaq0 β < 1 ∧
    (0 < β → 0 < plaqExpect4D unitPlaqL4 unitPlaq0 β) ∧
    (0 ≤ β → 0 ≤ plaqExpect4D unitPlaqL4 unitPlaq0 β ∧ plaqExpect4D unitPlaqL4 unitPlaq0 β ≤ (β / 4) * Real.exp β) := by
  have hW : ∀ b U, wilsonBoltzmannSU2M_4D (L := unitPlaqL4) b U = Real.exp ((b / 2) * su2TraceM (plaqSU2M_4D U unitPlaq0)) := fun b U => by
    simp only [wilsonBoltzmannSU2M_4D, wilsonActionSU2M_4D]
    rw [Finset.sum_eq_single unitPlaq0 (fun p _ hp => absurd (unitPlaq4D_eq_zero p) hp) (fun h => absurd (Finset.mem_univ _) h)]
  have hZ : ∀ b, partitionFn4D unitPlaqL4 b = su2PlaqZ b := fun b => by
    unfold partitionFn4D; simp_rw [hW b]
    rw [su2_4d_single_plaq_pushforward (f := fun V => Real.exp ((b / 2) * su2TraceM V)) (Real.continuous_exp.comp (continuous_const.mul su2TraceM_continuous)), su2Haar_exp_eq_plaqZ]
  have hP : ∀ b, plaqExpect4D unitPlaqL4 unitPlaq0 b = su2PlaqW b / su2PlaqZ b := fun b => by
    unfold plaqExpect4D; simp_rw [hW b]
    rw [hZ b, su2_4d_single_plaq_pushforward (f := fun V => (su2TraceM V / 2) * Real.exp ((b / 2) * su2TraceM V))
      ((su2TraceM_continuous.div_const 2).mul (Real.continuous_exp.comp (continuous_const.mul su2TraceM_continuous))), su2Haar_trace_exp_eq_plaqW]
  refine ⟨hZ β, hP β, by rw [hP 0, su2PlaqW_zero, zero_div], by rw [hP β]; exact (div_lt_one (su2PlaqZ_pos β)).mpr (su2PlaqW_lt_su2PlaqZ β),
    fun hβ => by rw [hP β]; exact div_pos (su2PlaqW_pos_of_pos β hβ) (su2PlaqZ_pos β), fun hβ => ?_⟩
  rw [hP β]; rcases eq_or_lt_of_le hβ with rfl | hpos
  · simp [su2PlaqW_zero]
  · exact ⟨(div_pos (su2PlaqW_pos_of_pos β hpos) (su2PlaqZ_pos β)).le,
      (div_le_div_of_nonneg_left (su2PlaqW_pos_of_pos β hpos).le zero_lt_one (su2PlaqZ_ge_one β)).trans (by simpa using su2PlaqW_le_quarter_beta_exp β hβ)⟩

/-! ### 3. Exact Finite-Volume Decoupled `R × T` Non-Abelian `SU(2)` Wilson-Loop Area Law -/

def su2ProdBoltzmann (n : ℕ) (β : ℝ) (V : Fin n → CompactSU 2) : ℝ := ∏ i : Fin n, Real.exp ((β / 2) * su2TraceM (V i))
def su2ProdHolonomy (n : ℕ) (V : Fin n → CompactSU 2) : CompactSU 2 := ((List.finRange n).map V).prod
private lemma su2ProdBoltzmann_continuous (n : ℕ) (β : ℝ) : Continuous (su2ProdBoltzmann n β) :=
  continuous_finsetProd _ fun i _ => Real.continuous_exp.comp (continuous_const.mul (su2TraceM_continuous.comp (continuous_apply i)))
private lemma su2ProdHolonomy_continuous (n : ℕ) : Continuous (su2ProdHolonomy n) := by
  induction n with
  | zero => exact show Continuous (fun _ : Fin 0 → CompactSU 2 => (1 : CompactSU 2)) from continuous_const
  | succ n ih =>
    rw [show su2ProdHolonomy (n + 1) = fun V => V 0 * su2ProdHolonomy n (fun i => V i.succ) from funext fun V => by simp [su2ProdHolonomy, List.finRange_succ, List.map_map, Function.comp_def]]
    exact (continuous_apply 0).mul (ih.comp (continuous_pi fun i => continuous_apply i.succ))

/-- **Exact Non-Abelian Product-Haar Partition Function & Entrywise Wilson-Loop Integral.** -/
theorem su2_decoupled_prod_haar_exact (n : ℕ) (β : ℝ) :
    (∫ V, su2ProdBoltzmann n β V ∂(Measure.pi fun _ : Fin n => su2HaarMeasure)) = (su2PlaqZ β) ^ n ∧
    ∀ i j : Fin 2, (∫ V, ((su2ProdBoltzmann n β V : ℝ) : ℂ) * (su2ProdHolonomy n V).1 i j ∂(Measure.pi fun _ : Fin n => su2HaarMeasure)) =
      if i = j then (((su2PlaqW β) ^ n : ℝ) : ℂ) else 0 := by
  induction n with
  | zero => exact ⟨by simp [su2ProdBoltzmann], fun i j => by simp [su2ProdBoltzmann, su2ProdHolonomy, Matrix.one_apply]⟩
  | succ n ih =>
    let μn := Measure.pi fun _ : Fin n => su2HaarMeasure
    have hmp := (MeasureTheory.measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => su2HaarMeasure) 0).symm
    have hB : ∀ p : CompactSU 2 × (Fin n → CompactSU 2), su2ProdBoltzmann (n + 1) β (Fin.cons p.1 p.2) = Real.exp ((β / 2) * su2TraceM p.1) * su2ProdBoltzmann n β p.2 := fun p => by simp [su2ProdBoltzmann, Fin.prod_univ_succ]
    have hH : ∀ p : CompactSU 2 × (Fin n → CompactSU 2), su2ProdHolonomy (n + 1) (Fin.cons p.1 p.2) = p.1 * su2ProdHolonomy n p.2 := fun p => by simp [su2ProdHolonomy, List.finRange_succ, List.map_map, Function.comp_def]
    have hsymm : ∀ p : CompactSU 2 × (Fin n → CompactSU 2), (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => CompactSU 2) 0).symm p = Fin.cons p.1 p.2 := fun p => by simp [MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
    refine ⟨?_, fun i j => ?_⟩
    · rw [← mp_integral_comp hmp (su2ProdBoltzmann_continuous (n + 1) β)]; simp_rw [hsymm, hB]
      rw [integral_prod_mul (μ := su2HaarMeasure) (ν := μn) (fun u => Real.exp ((β / 2) * su2TraceM u)) (su2ProdBoltzmann n β), su2Haar_exp_eq_plaqZ, ih.1, pow_succ']
    · have hc : Continuous (fun V : Fin (n + 1) → CompactSU 2 => ((su2ProdBoltzmann (n + 1) β V : ℝ) : ℂ) * (su2ProdHolonomy (n + 1) V).1 i j) :=
        (Complex.continuous_ofReal.comp (su2ProdBoltzmann_continuous (n + 1) β)).mul ((continuous_su2_entry i j).comp (su2ProdHolonomy_continuous (n + 1)))
      rw [← mp_integral_comp hmp hc, show (fun p : CompactSU 2 × (Fin n → CompactSU 2) =>
          ((su2ProdBoltzmann (n + 1) β ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => CompactSU 2) 0).symm p) : ℝ) : ℂ) *
            (su2ProdHolonomy (n + 1) ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => CompactSU 2) 0).symm p)).1 i j) =
          fun p => ∑ k : Fin 2, (((Real.exp ((β / 2) * su2TraceM p.1) : ℝ) : ℂ) * p.1.1 i k) * (((su2ProdBoltzmann n β p.2 : ℝ) : ℂ) * (su2ProdHolonomy n p.2).1 k j) from funext fun p => by
            rw [hsymm, hB, hH, Complex.ofReal_mul]; change (_ * _) * (p.1.1 * (su2ProdHolonomy n p.2).1) i j = _; rw [Matrix.mul_apply, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring, integral_finsetSum]
      · have hprod : ∀ k : Fin 2, (∫ p : CompactSU 2 × (Fin n → CompactSU 2), (((Real.exp ((β / 2) * su2TraceM p.1) : ℝ) : ℂ) * p.1.1 i k) * (((su2ProdBoltzmann n β p.2 : ℝ) : ℂ) * (su2ProdHolonomy n p.2).1 k j) ∂(su2HaarMeasure.prod μn)) =
            (if i = k then ((su2PlaqW β : ℝ) : ℂ) else 0) * (if k = j then (((su2PlaqW β) ^ n : ℝ) : ℂ) else 0) := fun k => by
          rw [integral_prod_mul (μ := su2HaarMeasure) (ν := μn) (fun u => ((Real.exp ((β / 2) * su2TraceM u) : ℝ) : ℂ) * u.1 i k) (fun vs => ((su2ProdBoltzmann n β vs : ℝ) : ℂ) * (su2ProdHolonomy n vs).1 k j), su2Haar_entry_exp_eq_plaqW, ih.2]
        rw [Finset.sum_congr rfl fun k _ => hprod k, Finset.sum_eq_single i (fun k _ hk => by simp [hk.symm]) (fun h => absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte]; split_ifs <;> [rw [← Complex.ofReal_mul, ← pow_succ']; simp]
      · intro k _; exact integrable_of_continuous_compact <|
          ((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul (su2TraceM_continuous.comp continuous_fst)))).mul ((continuous_su2_entry i k).comp continuous_fst)).mul
          ((Complex.continuous_ofReal.comp ((su2ProdBoltzmann_continuous n β).comp continuous_snd)).mul ((continuous_su2_entry k j).comp ((su2ProdHolonomy_continuous n).comp continuous_snd)))

/-- **Exact Finite-Volume Decoupled `R × T` Non-Abelian `SU(2)` Wilson-Loop Area Law & Strong-Coupling Bound.** -/
theorem su2_decoupled_rect_wilson_area_law {β : ℝ} (hβ : 0 < β) (R T : ℕ) :
    let μ := Measure.pi (fun _ : Fin (R * T) => su2HaarMeasure)
    ((∫ V, (su2TraceM (su2ProdHolonomy (R * T) V) / 2) * su2ProdBoltzmann (R * T) β V ∂μ) /
      (∫ V, su2ProdBoltzmann (R * T) β V ∂μ)) = Real.exp (-su2StringTension2D β * (R * T : ℝ)) ∧
    0 < su2StringTension2D β ∧ Real.log (4 / β) - β ≤ su2StringTension2D β := by
  dsimp only; set μ := Measure.pi (fun _ : Fin (R * T) => su2HaarMeasure)
  have hnum : ∫ V, (su2TraceM (su2ProdHolonomy (R * T) V) / 2) * su2ProdBoltzmann (R * T) β V ∂μ = (su2PlaqW β) ^ (R * T) := by
    simp_rw [show ∀ V : Fin (R * T) → CompactSU 2, (su2TraceM (su2ProdHolonomy (R * T) V) / 2) * su2ProdBoltzmann (R * T) β V = Complex.reCLM (((su2ProdBoltzmann (R * T) β V : ℝ) : ℂ) * (su2ProdHolonomy (R * T) V).1 0 0) from fun V => by
      change _ = (((su2ProdBoltzmann (R * T) β V : ℝ) : ℂ) * (su2ProdHolonomy (R * T) V).1 0 0).re; rw [su2TraceM_eq_two_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring]
    have hc : Continuous (fun V : Fin (R * T) → CompactSU 2 => ((su2ProdBoltzmann (R * T) β V : ℝ) : ℂ) * (su2ProdHolonomy (R * T) V).1 0 0) :=
      (Complex.continuous_ofReal.comp (su2ProdBoltzmann_continuous (R * T) β)).mul ((continuous_su2_entry 0 0).comp (su2ProdHolonomy_continuous (R * T)))
    rw [Complex.reCLM.integral_comp_comm (integrable_of_continuous_compact hc), (su2_decoupled_prod_haar_exact (R * T) β).2 0 0]
    simp only [↓reduceIte, Complex.reCLM_apply, Complex.ofReal_re]
  have harea := su2_2d_wilson_area_law_and_string_tension hβ
  rw [hnum, (su2_decoupled_prod_haar_exact (R * T) β).1, ← div_pow]; exact ⟨harea.2.2.1 R T, harea.2.1, harea.2.2.2⟩

/-! ### 4. Master Theorem & Sanity Checks -/

/-- **Master Theorem for Finite-Volume 4D `SU(2)` Lattice Reflection Positivity & Strong-Coupling Bounds.** -/
theorem lattice_su2_d4_reflection_positivity_master :
    (∀ (L : Fin 4 → ℕ) (β : ℝ), IsProbabilityMeasure (su2ConfigMeasure4D L) ∧ 0 < partitionFn4D L β) ∧
    (∀ (Lx Ly Lz T : ℕ) (β : ℝ) (uP uM : PosConfig4D Lx Ly Lz T),
      wilsonBoltzmannSU2M_4D β (mergeConfig4D (fun _ => 1) uP uM) = posWeight4D β uP * posWeight4D β uM *
        ∏ p : CrossPlaq4D Lx Ly Lz T, Real.exp ((β / 2) * su2TraceM (uP (crossPlaqTopLink p) * (uM (crossPlaqTopLink p))⁻¹))) ∧
    (∀ (k : ℕ) (β : ℝ), 0 ≤ β → ∀ (c : Fin k → ℝ) (V : Fin k → CompactSU 2),
      0 ≤ ∑ a : Fin k, ∑ b : Fin k, c a * c b * Real.exp ((β / 2) * su2TraceM (V a * (V b)⁻¹))) ∧
    (∀ (Lx Ly Lz T : ℕ) (β : ℝ), 0 ≤ β → ∀ (F : SU2Config4D (symL4 Lx Ly Lz T) → ℝ),
      Continuous F → SupportedInPosHalf4D F → 0 ≤ osExpectSU2_4D β F F) ∧
    (∀ (Lx Ly Lz T : ℕ) (β : ℝ), osExpectSU2_4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T) β (fun _ => 1) (fun _ => 1) = 1) ∧
    (∀ β : ℝ, plaqExpect4D unitPlaqL4 unitPlaq0 β = su2PlaqW β / su2PlaqZ β ∧ plaqExpect4D unitPlaqL4 unitPlaq0 β < 1) ∧
    (plaqExpect4D unitPlaqL4 unitPlaq0 0 = 0) ∧
    (∀ β : ℝ, 0 < β → ∀ R T : ℕ,
      let μ := Measure.pi (fun _ : Fin (R * T) => su2HaarMeasure)
      ((∫ V, (su2TraceM (su2ProdHolonomy (R * T) V) / 2) * su2ProdBoltzmann (R * T) β V ∂μ) /
        (∫ V, su2ProdBoltzmann (R * T) β V ∂μ)) = Real.exp (-su2StringTension2D β * (R * T : ℝ)) ∧
      0 < su2StringTension2D β ∧ Real.log (4 / β) - β ≤ su2StringTension2D β) :=
  ⟨fun L β => ⟨inferInstance, partitionFn4D_pos L β⟩,
   fun _ _ _ _ β uP uM => wilsonBoltzmannSU2M_4D_temporal_gauge_factorization β uP uM,
   fun _ _ hβ c V => su2_crossing_kernel_pos_def_sum hβ c V,
   fun _ _ _ _ _ hβ _ hFc hFs => su2_4d_os_reflection_positivity hβ hFc hFs,
   fun _ _ _ _ β => osExpectSU2_4D_const_one β,
   fun β => ⟨(su2_4d_single_plaq_exact_and_bounds β).2.1, (su2_4d_single_plaq_exact_and_bounds β).2.2.2.1⟩,
   (su2_4d_single_plaq_exact_and_bounds 0).2.2.1,
   fun _ hβ R T => su2_decoupled_rect_wilson_area_law hβ R T⟩

end
end EverythingIsALie.LatticeGauge.SU2D4
