/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.AbelianAndCluster.U1D4StrongBase

/-!
# Coupled 4D Compact `U(1)` Lattice Gauge Theory: Polymer Expansion and Volume-Uniform Area Law

Establishes the strong-coupling polymer cluster expansion and volume-uniform Wilson-loop area law
for coupled 4D compact `U(1)` Wilson lattice gauge theory on arbitrary finite open boxes `L : Fin 4 → ℕ`:
1. Product Haar Fubini factorization (`integral_mul_of_disjoint_linkDeps_rclike`), exact polymer
   expansion `(partitionFn4D L β : ℂ) = (I_0(β) : ℂ)^|P| · polymerZ ...`, and volume-uniform
   Kotecký–Preiss convergence (`koteckyPreissCond_u1_4d`, `koteckyPreissDecayCond_u1_4d`).
2. General boundary-cluster / polymer-ratio decomposition (`obsExpect4DC_eq_sum_bdryClusters`) and
   KP deletion-ratio bound (`forbidden_ratio_le_exp`).
3. Charge-`q` (`q ≠ 0`) rectangular `R × T` Wilson loop `W_{q, R×T}` with exact 4D local `U(1)`
   gauge invariance, half-hyperplane `U(1)` shift by `π / q` forcing minimal surface area `R * T ≤ |C₀|`,
   and **volume-uniform strict area law** `‖⟨W_{q, R×T}⟩_Λ(β)‖ ≤ exp(-σ(β) * R * T)` (`σ(β) > 0`)
   for EVERY `q ≠ 0`, `R, T ≥ 1`, and 4D box `L`, plus single-plaquette non-vacuity check `I_q(β)/I_0(β)`.
-/

namespace EverythingIsALie.LatticeGauge.U1D4Strong

open scoped Real ENNReal BigOperators
open MeasureTheory EverythingIsALie.YangMills2D.U1Wilson
open EverythingIsALie.LatticeGauge.PolymerCluster EverythingIsALie.LatticeGauge.Z2D4
open SU2D4Coupled (PolymerBox4D incompat4D incompat4D_refl incompat4D_symm site03 rectLink0 rectLink3
  rectLoopEdges4D card_rectLoopEdges4D_le bdryClusters4D forbiddenPolymers4D validExt4D
  frontierClusters4D singlePlaqBox singlePlaq0 plaqEdge1 plaqEdge2 plaqEdge3 plaqEdge4
  plaqSetEdges plaqSharesEdge4D_refl plaqSharesEdge4D_symm components4D components4D_mem_valid
  biUnion_components4D components4D_biUnion mem_PolymerBox4D mem_bdryClusters4D_iff
  mem_forbiddenPolymers4D_iff mem_frontierClusters4D_iff card_frontierClusters4D_le
  geom_sum_range_le' sum_biUnion_le_of_nonneg)

noncomputable section

abbrev Plaq4D' (L : Fin 4 → ℕ) := Z2D4.Plaq4D L

/-! ### 1. Product Haar Factorization, Exact Polymer Expansion, and Kotecký–Preiss Convergence -/

section PolymerExpansion
variable {L : Fin 4 → ℕ}

theorem integral_mul_of_disjoint_linkDeps_rclike {𝕜 : Type*} [RCLike 𝕜] (E : Finset (Link4D L)) {f g : Config4D L → 𝕜}
    (hfE : ∀ U V : Config4D L, (∀ e ∈ E, U e = V e) → f U = f V) (hgE : ∀ U V : Config4D L, (∀ e ∉ E, U e = V e) → g U = g V) :
    ∫ U, f U * g U ∂(μConfig4D L) = (∫ U, f U ∂(μConfig4D L)) * (∫ U, g U ∂(μConfig4D L)) := by
  let p : Link4D L → Prop := fun l => l ∈ E; let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D L => U1) p
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Link4D L => u1HaarMeasure) p
  let f₁ : (Subtype p → U1) → 𝕜 := fun u => f (e.symm (u, fun _ => 0)); let g₂ : ({i : Link4D L // ¬ p i} → U1) → 𝕜 := fun v => g (e.symm (fun _ => 0, v))
  have hf_eq : ∀ U : Config4D L, f U = f₁ (e U).1 := fun U => hfE U _ fun l hl => by have h := congrFun (e.symm_apply_apply U) l; simp only [e, MeasurableEquiv.piEquivPiSubtypeProd_apply, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_pos (show p l from hl)] at h ⊢
  have hg_eq : ∀ U : Config4D L, g U = g₂ (e U).2 := fun U => hgE U _ fun l hl => by have h := congrFun (e.symm_apply_apply U) l; simp only [e, MeasurableEquiv.piEquivPiSubtypeProd_apply, MeasurableEquiv.piEquivPiSubtypeProd_symm_apply, dif_neg (show ¬ p l from hl)] at h ⊢
  have hfg := hmp.integral_comp' (g := fun z => f₁ z.1 * g₂ z.2); rw [integral_prod_mul] at hfg
  have hfI := hmp.integral_comp' (g := fun z => f₁ z.1 * (fun _ => (1 : 𝕜)) z.2); rw [integral_prod_mul f₁ (fun _ => (1 : 𝕜))] at hfI; simp only [integral_const, probReal_univ, one_smul, mul_one] at hfI
  have hgI := hmp.integral_comp' (g := fun z => (fun _ => (1 : 𝕜)) z.1 * g₂ z.2); rw [integral_prod_mul (fun _ => (1 : 𝕜)) g₂] at hgI; simp only [integral_const, probReal_univ, one_smul, one_mul] at hgI
  have h1 : ∫ U, f U * g U ∂(μConfig4D L) = ∫ x, f₁ (e x).1 * g₂ (e x).2 ∂(Measure.pi fun _ => u1HaarMeasure) := integral_congr_ae (Filter.Eventually.of_forall fun U => by dsimp only; rw [hf_eq U, hg_eq U])
  have h2 : ∫ U, f U ∂(μConfig4D L) = ∫ x, f₁ (e x).1 ∂(Measure.pi fun _ => u1HaarMeasure) := integral_congr_ae (Filter.Eventually.of_forall fun U => hf_eq U)
  have h3 : ∫ U, g U ∂(μConfig4D L) = ∫ x, g₂ (e x).2 ∂(Measure.pi fun _ => u1HaarMeasure) := integral_congr_ae (Filter.Eventually.of_forall fun U => hg_eq U)
  rw [h1, hfg, h2, hfI, h3, hgI]
theorem integral_prod_of_pairwise_disjoint_linkDeps {ι : Type*} [DecidableEq ι] (Γ : Finset ι) (E : ι → Finset (Link4D L)) (F : ι → Config4D L → ℝ)
    (hDep : ∀ i ∈ Γ, ∀ U V : Config4D L, (∀ e ∈ E i, U e = V e) → F i U = F i V) (hDisj : ∀ i ∈ Γ, ∀ j ∈ Γ, i ≠ j → Disjoint (E i) (E j)) :
    ∫ U, (∏ i ∈ Γ, F i U) ∂(μConfig4D L) = ∏ i ∈ Γ, ∫ U, F i U ∂(μConfig4D L) := by
  induction Γ using Finset.induction_on with
  | empty => simp
  | insert a Γ ha ih =>
    simp_rw [Finset.prod_insert ha]
    rw [integral_mul_of_disjoint_linkDeps_rclike (E a) (hDep a (Finset.mem_insert_self a Γ)) fun U V hUV => Finset.prod_congr rfl fun j hj => hDep j (Finset.mem_insert_of_mem hj) U V fun e he => hUV e (Finset.disjoint_right.mp (hDisj a (Finset.mem_insert_self a Γ) j (Finset.mem_insert_of_mem hj) (fun h => ha (h ▸ hj))) he), ih (fun i hi => hDep i (Finset.mem_insert_of_mem hi)) (fun i hi j hj => hDisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj))]
def polymerActivity4D (β : ℝ) (γ : Finset (Plaq4D' L)) : ℝ := ∫ U, (∏ p ∈ γ, plaqPerturb β (plaqAngle4D U p)) ∂(μConfig4D L)
def polymerActivity4DC (β : ℝ) (γ : Finset (Plaq4D' L)) : ℂ := (polymerActivity4D β γ : ℂ)
theorem abs_polymerActivity4D_le {β : ℝ} (hβ : 0 ≤ β) (γ : Finset (Plaq4D' L)) : |polymerActivity4D β γ| ≤ (Real.exp (2 * β) - 1) ^ γ.card := by
  have hint := integrable_of_continuous_config4D (L := L) (continuous_finsetProd γ fun p _ => (continuous_plaqPerturb β).comp (continuous_plaqAngle4D p))
  calc |polymerActivity4D β γ| = ‖∫ U, (∏ p ∈ γ, plaqPerturb β (plaqAngle4D U p)) ∂(μConfig4D L)‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ U, ‖∏ p ∈ γ, plaqPerturb β (plaqAngle4D U p)‖ ∂(μConfig4D L) := norm_integral_le_integral_norm _
    _ ≤ ∫ _U, (Real.exp (2 * β) - 1) ^ γ.card ∂(μConfig4D L) := integral_mono hint.norm (integrable_const _) fun U => by
        rw [Real.norm_eq_abs, Finset.abs_prod, ← Finset.prod_const]; exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p _ => abs_plaqPerturb_le hβ (plaqAngle4D U p)
    _ = (Real.exp (2 * β) - 1) ^ γ.card := by simp
theorem integral_prod_plaqPerturb_eq_prod_activity (β : ℝ) {Γ : Finset (Finset (Plaq4D' L))} (hΓ : Γ ∈ (PolymerBox4D L).powerset.filter (IsCompatible (@incompat4D L))) :
    ∫ U, (∏ p ∈ Γ.biUnion id, plaqPerturb β (plaqAngle4D U p)) ∂(μConfig4D L) = ∏ γ ∈ Γ, polymerActivity4D β γ := by
  have hComp := (Finset.mem_filter.mp hΓ).2
  have hDisjPlaq : Set.PairwiseDisjoint (Γ : Set (Finset (Plaq4D' L))) id := fun γ₁ h₁ γ₂ h₂ hne => Finset.disjoint_left.mpr fun p hp1 hp2 => hComp γ₁ h₁ γ₂ h₂ hne (Or.inr ⟨p, hp1, p, hp2, plaqSharesEdge4D_refl p⟩)
  have hDisjEdge : ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, γ₁ ≠ γ₂ → Disjoint (plaqSetEdges γ₁) (plaqSetEdges γ₂) := fun γ₁ h₁ γ₂ h₂ hne => Finset.disjoint_left.mpr fun e he1 he2 => by
    rcases Finset.mem_biUnion.mp he1 with ⟨p, hp, hep⟩; rcases Finset.mem_biUnion.mp he2 with ⟨q, hq, heq⟩; exact hComp γ₁ h₁ γ₂ h₂ hne (Or.inr ⟨p, hp, q, hq, ⟨e, hep, heq⟩⟩)
  simp_rw [Finset.prod_biUnion hDisjPlaq]
  exact integral_prod_of_pairwise_disjoint_linkDeps Γ plaqSetEdges (fun γ U => ∏ p ∈ γ, plaqPerturb β (plaqAngle4D U p)) (fun γ _ U V hUV => Finset.prod_congr rfl fun p hp => congrArg (plaqPerturb β) (plaqAngle4D_eq_of_eq_on_edges fun e he => hUV e (Finset.mem_biUnion.mpr ⟨p, hp, he⟩))) hDisjEdge
lemma boltzmann4D_eq_bessel_mul_sum (β : ℝ) (U : Config4D L) : boltzmann4D β U = (besselIZ 0 β) ^ Fintype.card (Plaq4D' L) * ∑ S ∈ (Finset.univ : Finset (Plaq4D' L)).powerset, ∏ p ∈ S, plaqPerturb β (plaqAngle4D U p) := by
  have hstep : ∀ p : Plaq4D' L, u1Weight β (plaqAngle4D U p) = besselIZ 0 β * (plaqPerturb β (plaqAngle4D U p) + 1) := fun p => by have hc0 := (besselIZ_zero_pos β).ne'; unfold plaqPerturb; field_simp [hc0]; ring
  rw [boltzmann4D]; simp_rw [hstep, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_add]; congr 1; exact Finset.sum_congr rfl fun _ _ => by simp

/-- **Exact 4D Compact `U(1)` Polymer Expansion:**
`(Z_Λ(β) : ℂ) = (I_0(β) : ℂ)^|P| · polymerZ incompat4D (polymerActivity4DC β) (PolymerBox4D L)`. -/
theorem partitionFn4D_eq_polymerZ (L : Fin 4 → ℕ) (β : ℝ) :
    (partitionFn4D L β : ℂ) = ((besselIZ 0 β : ℝ) : ℂ) ^ Fintype.card (Plaq4D' L) *
        polymerZ (@incompat4D L) (polymerActivity4DC β) (PolymerBox4D L) := by
  have hSum : (∑ S ∈ (Finset.univ : Finset (Plaq4D' L)).powerset,
        ∫ U, (∏ p ∈ S, plaqPerturb β (plaqAngle4D U p)) ∂(μConfig4D L)) =
      ∑ Γ ∈ (PolymerBox4D L).powerset.filter (IsCompatible (@incompat4D L)), ∏ γ ∈ Γ, polymerActivity4D β γ := by
    refine Finset.sum_nbij' (fun S => components4D S) (fun Γ => Γ.biUnion id)
      (fun S _ => components4D_mem_valid S) (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _))
      (fun S _ => biUnion_components4D S) (fun Γ hΓ => components4D_biUnion hΓ) fun S _ => ?_
    have hEq := integral_prod_plaqPerturb_eq_prod_activity β (components4D_mem_valid S)
    rwa [biUnion_components4D] at hEq
  have hReal : partitionFn4D L β = (besselIZ 0 β) ^ Fintype.card (Plaq4D' L) *
      ∑ Γ ∈ (PolymerBox4D L).powerset.filter (IsCompatible (@incompat4D L)), ∏ γ ∈ Γ, polymerActivity4D β γ := by
    rw [partitionFn4D]; simp_rw [boltzmann4D_eq_bessel_mul_sum]
    rw [integral_const_mul, integral_finsetSum (Finset.univ : Finset (Plaq4D' L)).powerset
      (f := fun S U => ∏ p ∈ S, plaqPerturb β (plaqAngle4D U p)) fun S _ =>
      integrable_of_continuous_config4D (continuous_finsetProd _ fun p _ =>
        (continuous_plaqPerturb β).comp (continuous_plaqAngle4D p)), hSum]
  have hCast : ((∑ Γ ∈ (PolymerBox4D L).powerset.filter (IsCompatible (@incompat4D L)),
        ∏ γ ∈ Γ, polymerActivity4D β γ : ℝ) : ℂ) = polymerZ (@incompat4D L) (polymerActivity4DC β) (PolymerBox4D L) := by
    rw [polymerZ, Complex.ofReal_sum]
    refine Finset.sum_congr (by ext Γ; simp only [Finset.mem_filter]) fun Γ _ => by rw [Complex.ofReal_prod]; rfl
  rw [hReal, Complex.ofReal_mul, Complex.ofReal_pow, hCast]

/-- Unified volume-uniform Kotecký–Preiss two-weight convergence (`a γ = |γ|`, `b γ = c |γ|`). -/
theorem koteckyPreissDecayCond_u1_4d_general (L : Fin 4 → ℕ) {c β : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β)
    (hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp (1 + c) * (Real.exp (2 * β) - 1)) ≤ 1) :
    KoteckyPreissDecayCond (@incompat4D L) (polymerActivity4DC β) (fun γ => (γ.card : ℝ)) (fun γ => c * (γ.card : ℝ)) (PolymerBox4D L) := by
  classical
  have he2β : 0 ≤ Real.exp (2 * β) - 1 := by linarith [Real.one_le_exp (by linarith : (0 : ℝ) ≤ 2 * β)]
  set u : ℝ := (2 : ℝ) ^ 20 * Real.exp (1 + c) * (Real.exp (2 * β) - 1)
  have hu0 : 0 ≤ u := mul_nonneg (by positivity) he2β; have hu1 : u < 1 := by linarith
  refine ⟨fun _ _ => Nat.cast_nonneg _, fun _ _ => mul_nonneg hc (Nat.cast_nonneg _), fun γ hγ => ?_⟩
  have hPinned : ∀ q₀ : Plaq4D' L, ∑ γ' ∈ (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ'),
        ‖polymerActivity4DC β γ'‖ * Real.exp ((γ'.card : ℝ) + c * (γ'.card : ℝ)) ≤ 2 * (u / (1 - u)) := fun q₀ => by
    set P₀ := (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ'); set M := Fintype.card (Plaq4D' L)
    have hSub : P₀ ⊆ (Finset.Icc 1 M).biUnion (fun m => frontierClusters4D {q₀} m) := fun γ' hγ' => by
      rcases Finset.mem_filter.mp hγ' with ⟨hBox, hq₀⟩; rcases mem_PolymerBox4D.mp hBox with ⟨hNe, hConn⟩
      exact Finset.mem_biUnion.mpr ⟨γ'.card, Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr hNe, Finset.card_le_univ γ'⟩,
        mem_frontierClusters4D_iff.mpr ⟨rfl, fun q hq => ⟨q₀, hq₀, Finset.mem_singleton_self q₀, hConn q₀ hq₀ q hq⟩⟩⟩
    have hDisjM : Set.PairwiseDisjoint (Finset.Icc 1 M : Set ℕ) (fun m => frontierClusters4D {q₀} m) :=
      fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 => hne ((mem_frontierClusters4D_iff.mp h1).1.symm.trans (mem_frontierClusters4D_iff.mp h2).1)
    have hTerm : ∀ m ∈ Finset.Icc 1 M, ∑ γ' ∈ frontierClusters4D {q₀} m, ‖polymerActivity4DC β γ'‖ * Real.exp ((γ'.card : ℝ) + c * (γ'.card : ℝ)) ≤ 2 * u ^ m := fun m _ => by
      calc _ ≤ ∑ _γ' ∈ frontierClusters4D {q₀} m, ((Real.exp (2 * β) - 1) * Real.exp (1 + c)) ^ m := Finset.sum_le_sum fun γ' hγ' => by
              rw [← (mem_frontierClusters4D_iff.mp hγ').1, polymerActivity4DC, Complex.norm_real, Real.norm_eq_abs, mul_pow, ← Real.exp_nat_mul, show (γ'.card : ℝ) + c * (γ'.card : ℝ) = (γ'.card : ℝ) * (1 + c) by ring]
              exact mul_le_mul_of_nonneg_right (abs_polymerActivity4D_le hβ γ') (Real.exp_nonneg _)
        _ = ((frontierClusters4D {q₀} m).card : ℝ) * ((Real.exp (2 * β) - 1) * Real.exp (1 + c)) ^ m := by simp
        _ ≤ (2 * ((2 : ℝ) ^ 20) ^ m) * ((Real.exp (2 * β) - 1) * Real.exp (1 + c)) ^ m := mul_le_mul_of_nonneg_right (by have hc' := card_frontierClusters4D_le m ({q₀} : Finset (Plaq4D' L)); simp only [Finset.card_singleton, pow_one] at hc'; exact_mod_cast hc') (pow_nonneg (mul_nonneg he2β (Real.exp_nonneg _)) m)
        _ = 2 * u ^ m := by rw [mul_assoc, ← mul_pow]; congr 2; simp only [u]; ring
    have hGeom : ∑ m ∈ Finset.Icc 1 M, u ^ m ≤ u / (1 - u) := by
      by_cases hM : 1 ≤ M
      · have hRe : ∑ m ∈ Finset.Icc 1 M, u ^ m = u * ∑ k ∈ Finset.range M, u ^ k := by
          rw [Finset.mul_sum]; refine (Finset.sum_bij (fun k _ => k + 1) (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by simp at hk; omega⟩) (fun _ _ _ _ h => by omega) (fun m hm => ⟨m - 1, by simp at hm ⊢; omega, by simp at hm; omega⟩) (fun k _ => by rw [pow_succ'])).symm
        rw [hRe, div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (geom_sum_range_le' hu0 hu1 M) hu0
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; exact div_nonneg hu0 (by linarith)
    calc _ ≤ ∑ γ' ∈ (Finset.Icc 1 M).biUnion (fun m => frontierClusters4D {q₀} m), ‖polymerActivity4DC β γ'‖ * Real.exp ((γ'.card : ℝ) + c * (γ'.card : ℝ)) := Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
      _ = ∑ m ∈ Finset.Icc 1 M, ∑ γ' ∈ frontierClusters4D {q₀} m, ‖polymerActivity4DC β γ'‖ * Real.exp ((γ'.card : ℝ) + c * (γ'.card : ℝ)) := Finset.sum_biUnion hDisjM
      _ ≤ ∑ m ∈ Finset.Icc 1 M, 2 * u ^ m := Finset.sum_le_sum hTerm
      _ = 2 * ∑ m ∈ Finset.Icc 1 M, u ^ m := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (u / (1 - u)) := mul_le_mul_of_nonneg_left hGeom (by norm_num)
  have hSubNbhd : closedNbhd (@incompat4D L) (PolymerBox4D L) γ ⊆ γ.biUnion fun p => (insert p (plaqNeighbors4D p)).biUnion fun q₀ => (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ') := fun γ' hγ' => by
    rcases Finset.mem_filter.mp hγ' with ⟨hBox', hInc⟩
    have hPair : ∃ p ∈ γ, ∃ q₀ ∈ γ', plaqSharesEdge4D p q₀ := hInc.elim (fun hEq => by subst hEq; obtain ⟨p, hp⟩ := (mem_PolymerBox4D.mp hγ).1; exact ⟨p, hp, p, hp, plaqSharesEdge4D_refl p⟩) id
    rcases hPair with ⟨p, hp, q₀, hq₀, hSh⟩
    refine Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_biUnion.mpr ⟨q₀, ?_, Finset.mem_filter.mpr ⟨hBox', hq₀⟩⟩⟩
    by_cases hEq : q₀ = p; (subst hEq; exact Finset.mem_insert_self _ _)
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hEq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSh⟩⟩)
  have hStep1 : 21 * (2 * (u / (1 - u))) ≤ 1 := by
    have hdiv : u / (1 - u) ≤ 2 * u := by rw [div_le_iff₀ (by linarith : 0 < 1 - u)]; nlinarith
    linarith
  calc _ ≤ ∑ γ' ∈ γ.biUnion (fun p => (insert p (plaqNeighbors4D p)).biUnion fun q₀ => (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ')), ‖polymerActivity4DC β γ'‖ * Real.exp ((γ'.card : ℝ) + c * (γ'.card : ℝ)) := Finset.sum_le_sum_of_subset_of_nonneg hSubNbhd fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ p ∈ γ, ∑ γ' ∈ (insert p (plaqNeighbors4D p)).biUnion (fun q₀ => (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ')), ‖polymerActivity4DC β γ'‖ * Real.exp ((γ'.card : ℝ) + c * (γ'.card : ℝ)) := sum_biUnion_le_of_nonneg fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ p ∈ γ, ∑ q₀ ∈ insert p (plaqNeighbors4D p), ∑ γ' ∈ (PolymerBox4D L).filter (fun γ' => q₀ ∈ γ'), ‖polymerActivity4DC β γ'‖ * Real.exp ((γ'.card : ℝ) + c * (γ'.card : ℝ)) := Finset.sum_le_sum fun _ _ => sum_biUnion_le_of_nonneg fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ ∑ _p ∈ γ, (1 : ℝ) := Finset.sum_le_sum fun p _ => by
        calc _ ≤ ∑ _q₀ ∈ insert p (plaqNeighbors4D p), (2 * (u / (1 - u))) := Finset.sum_le_sum fun q₀ _ => hPinned q₀
          _ = ((insert p (plaqNeighbors4D p)).card : ℝ) * (2 * (u / (1 - u))) := by simp
          _ ≤ 21 * (2 * (u / (1 - u))) := mul_le_mul_of_nonneg_right (by exact_mod_cast ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ (card_plaqNeighbors4D_le_twenty p)))) (by positivity)
          _ ≤ 1 := hStep1
    _ = (γ.card : ℝ) := by simp
theorem koteckyPreissCond_u1_4d (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 ≤ β) (hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1)) ≤ 1) :
    KoteckyPreissCond (@incompat4D L) (polymerActivity4DC β) (fun γ => (γ.card : ℝ)) (PolymerBox4D L) :=
  (koteckyPreissDecayCond_u1_4d_general L le_rfl hβ (by simpa using hSmall)).toKoteckyPreissCond
theorem koteckyPreissDecayCond_u1_4d (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 ≤ β) (hSmall : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * (Real.exp (2 * β) - 1)) ≤ 1) :
    KoteckyPreissDecayCond (@incompat4D L) (polymerActivity4DC β) (fun γ => (γ.card : ℝ)) (fun γ => 2 * (γ.card : ℝ)) (PolymerBox4D L) :=
  koteckyPreissDecayCond_u1_4d_general L (by norm_num) hβ (by simpa [show (1 : ℝ) + 2 = 3 by norm_num] using hSmall)

end PolymerExpansion

/-! ### 2. General Boundary-Cluster Decomposition & KP Deletion Ratio Bound -/

section BoundaryCluster
variable {L : Fin 4 → ℕ}

def obsClusterInt4DC (f : Config4D L → ℂ) (β : ℝ) (C₀ : Finset (Plaq4D' L)) : ℂ :=
  ∫ U, f U * (∏ p ∈ C₀, (plaqPerturb β (plaqAngle4D U p) : ℂ)) ∂(μConfig4D L)
def polyRatio (L : Fin 4 → ℕ) (β : ℝ) (B : Finset (Link4D L)) (C : Finset (Plaq4D' L)) : ℂ :=
  polymerZ (@incompat4D L) (polymerActivity4DC β) (PolymerBox4D L \ forbiddenPolymers4D B C) /
    polymerZ (@incompat4D L) (polymerActivity4DC β) (PolymerBox4D L)

lemma mem_bdryComp {B : Finset (Link4D L)} {S : Finset (Plaq4D' L)} {x : Plaq4D' L} :
    x ∈ bdryComponent4D B S ↔ x ∈ S ∧ reachIn4D B S x := by classical unfold bdryComponent4D; simp
private lemma mem_valExt {B : Finset (Link4D L)} {C₀ : Finset (Plaq4D' L)} {Γ : Finset (Finset (Plaq4D' L))} :
    Γ ∈ validExt4D B C₀ ↔ (∀ γ ∈ Γ, γ ∈ PolymerBox4D L ∧ γ ∉ forbiddenPolymers4D B C₀) ∧ IsCompatible (@incompat4D L) Γ := by
  classical simp [validExt4D, Finset.subset_iff]
private lemma bdryComp_mem_bClust (B : Finset (Link4D L)) (S : Finset (Plaq4D' L)) : bdryComponent4D B S ∈ bdryClusters4D B :=
  mem_bdryClusters4D_iff.mpr fun q hq => by
    rcases mem_bdryComp.mp hq with ⟨hqS, r, hrS, hrB, hrq⟩; clear hq hqS
    refine ⟨r, mem_bdryComp.mpr ⟨hrS, r, hrS, hrB, .refl⟩, hrB, ?_⟩
    induction hrq with
    | refl => exact .refl
    | @tail a b hra hab ih => exact ih.tail ⟨mem_bdryComp.mpr ⟨hab.1, r, hrS, hrB, hra⟩, mem_bdryComp.mpr ⟨hab.2.1, r, hrS, hrB, hra.tail hab⟩, hab.2.2⟩
lemma bdryComp_eq_disj {B : Finset (Link4D L)} {C₀ S' : Finset (Plaq4D' L)} (hC₀ : C₀ ∈ bdryClusters4D B)
    (hNoB : ∀ p ∈ S', ∀ e ∈ B, e ∉ plaq4DEdges p) (hNoC : ∀ p ∈ S', ∀ q ∈ C₀, ¬ plaqSharesEdge4D p q) :
    bdryComponent4D B (C₀ ∪ S') = C₀ ∧ Disjoint C₀ S' := by
  refine ⟨?_, Finset.disjoint_left.mpr fun p hpC hpS => hNoC p hpS p hpC (plaqSharesEdge4D_refl p)⟩
  ext q; rw [mem_bdryComp]; constructor
  · rintro ⟨hqU, r, hrU, ⟨e, heB, her⟩, hrq⟩; clear hqU
    have hrC : r ∈ C₀ := (Finset.mem_union.mp hrU).resolve_right fun hrS => hNoB r hrS e heB her
    induction hrq with
    | refl => exact hrC
    | @tail a b _ hab ih => exact (Finset.mem_union.mp hab.2.1).resolve_right fun hbS => hNoC b hbS a ih (plaqSharesEdge4D_symm hab.2.2)
  · intro hqC; refine ⟨Finset.mem_union_left _ hqC, ?_⟩
    rcases mem_bdryClusters4D_iff.mp hC₀ q hqC with ⟨r, hrC, hrB, hrq⟩; clear hqC
    refine ⟨r, Finset.mem_union_left _ hrC, hrB, ?_⟩
    induction hrq with
    | refl => exact .refl
    | @tail a b _ hab ih => exact ih.tail ⟨Finset.mem_union_left _ hab.1, Finset.mem_union_left _ hab.2.1, hab.2.2⟩

/-- General exact boundary-cluster / polymer-ratio decomposition for any continuous local observable
`f : Config4D L → ℂ` depending only on links in `B`. -/
theorem obsExpect4DC_eq_sum_bdryClusters (L : Fin 4 → ℕ) (B : Finset (Link4D L))
    (f : Config4D L → ℂ) (hfCont : Continuous f)
    (hfDep : ∀ U V : Config4D L, (∀ e ∈ B, U e = V e) → f U = f V) (β : ℝ) :
    (∫ U, f U * (boltzmann4D β U : ℂ) ∂(μConfig4D L)) / (partitionFn4D L β : ℂ) =
      ∑ C₀ ∈ bdryClusters4D B, obsClusterInt4DC f β C₀ * polyRatio L β B C₀ := by
  have hNum : (∫ U, f U * (boltzmann4D β U : ℂ) ∂(μConfig4D L)) = ((besselIZ 0 β : ℝ) : ℂ) ^ Fintype.card (Plaq4D' L) *
      ∑ C₀ ∈ bdryClusters4D B, obsClusterInt4DC f β C₀ * ∑ Γ ∈ validExt4D B C₀, ∏ γ ∈ Γ, polymerActivity4DC β γ := by
    simp_rw [show ∀ U : Config4D L, f U * (boltzmann4D β U : ℂ) = ((besselIZ 0 β : ℝ) : ℂ) ^ Fintype.card (Plaq4D' L) *
      ∑ S ∈ (Finset.univ : Finset (Plaq4D' L)).powerset, f U * ∏ p ∈ S, (plaqPerturb β (plaqAngle4D U p) : ℂ) from fun U => by
        rw [boltzmann4D_eq_bessel_mul_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sum, mul_left_comm, Finset.mul_sum]
        exact congrArg (_ * ·) (Finset.sum_congr rfl fun S _ => by rw [Complex.ofReal_prod])]
    rw [integral_const_mul, integral_finsetSum (Finset.univ : Finset (Plaq4D' L)).powerset
      (f := fun S U => f U * ∏ p ∈ S, (plaqPerturb β (plaqAngle4D U p) : ℂ)) fun S _ =>
      integrable_of_continuous_config4D (hfCont.mul (continuous_finsetProd S fun p _ =>
        Complex.continuous_ofReal.comp ((continuous_plaqPerturb β).comp (continuous_plaqAngle4D p))))]
    refine congrArg (_ * ·) ?_; simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sigma (s := bdryClusters4D B) (t := validExt4D B)
      (f := fun x => obsClusterInt4DC f β x.1 * ∏ γ ∈ x.2, polymerActivity4DC β γ)]
    refine Finset.sum_nbij' (fun S => ⟨bdryComponent4D B S, components4D (S \ bdryComponent4D B S)⟩)
      (fun x => x.1 ∪ x.2.biUnion id) ?_ (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _)) ?_ ?_ ?_
    · intro S _; rcases Finset.mem_filter.mp (components4D_mem_valid (S \ bdryComponent4D B S)) with ⟨hSub, hComp⟩
      rw [Finset.mem_powerset] at hSub
      refine Finset.mem_sigma.mpr ⟨bdryComp_mem_bClust B S, mem_valExt.mpr ⟨fun γ hγ => ⟨hSub hγ, fun hForb => ?_⟩, hComp⟩⟩
      rcases mem_forbiddenPolymers4D_iff.mp hForb with ⟨_, p, hpγ, ⟨e, heB, hep⟩ | ⟨q, hqC, hSh⟩⟩
      · have hpS' : p ∈ S \ bdryComponent4D B S := by rw [← biUnion_components4D (S \ bdryComponent4D B S)]; exact Finset.mem_biUnion.mpr ⟨γ, hγ, hpγ⟩
        exact (Finset.mem_sdiff.mp hpS').2 (mem_bdryComp.mpr ⟨(Finset.mem_sdiff.mp hpS').1, p, (Finset.mem_sdiff.mp hpS').1, ⟨e, heB, hep⟩, .refl⟩)
      · have hpS' : p ∈ S \ bdryComponent4D B S := by rw [← biUnion_components4D (S \ bdryComponent4D B S)]; exact Finset.mem_biUnion.mpr ⟨γ, hγ, hpγ⟩
        rcases mem_bdryComp.mp hqC with ⟨hqS, r, hrS, hrB, hrq⟩
        exact (Finset.mem_sdiff.mp hpS').2 (mem_bdryComp.mpr ⟨(Finset.mem_sdiff.mp hpS').1, r, hrS, hrB, hrq.tail ⟨hqS, (Finset.mem_sdiff.mp hpS').1, plaqSharesEdge4D_symm hSh⟩⟩)
    · intro S _; rw [biUnion_components4D]; exact Finset.union_sdiff_of_subset fun _ hx => (mem_bdryComp.mp hx).1
    · rintro ⟨C₀, Γ⟩ hx; rcases Finset.mem_sigma.mp hx with ⟨hC₀, hΓ⟩; rcases mem_valExt.mp hΓ with ⟨hSub, hComp⟩
      have hΓValid : Γ ∈ (PolymerBox4D L).powerset.filter (IsCompatible (@incompat4D L)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun γ hγ => (hSub γ hγ).1, hComp⟩
      obtain ⟨hBC, hDisj⟩ := bdryComp_eq_disj (S' := Γ.biUnion id) hC₀
        (fun p hp e heB hep => by rcases Finset.mem_biUnion.mp hp with ⟨γ, hγ, hpγ⟩; exact (hSub γ hγ).2 (mem_forbiddenPolymers4D_iff.mpr ⟨(hSub γ hγ).1, p, hpγ, Or.inl ⟨e, heB, hep⟩⟩))
        (fun p hp q hq hSh => by rcases Finset.mem_biUnion.mp hp with ⟨γ, hγ, hpγ⟩; exact (hSub γ hγ).2 (mem_forbiddenPolymers4D_iff.mpr ⟨(hSub γ hγ).1, p, hpγ, Or.inr ⟨q, hq, hSh⟩⟩))
      refine Sigma.ext hBC (heq_of_eq ?_); change components4D ((C₀ ∪ Γ.biUnion id) \ bdryComponent4D B (C₀ ∪ Γ.biUnion id)) = Γ
      rw [hBC, Finset.union_sdiff_cancel_left hDisj, components4D_biUnion hΓValid]
    · intro S _; set C₀ := bdryComponent4D B S; set S' := S \ C₀; have hCsub : C₀ ⊆ S := fun _ hx => (mem_bdryComp.mp hx).1
      have hEdgeDisj : Disjoint (B ∪ plaqSetEdges C₀) (plaqSetEdges S') := Finset.disjoint_left.mpr fun e he1 he2 => by
        rcases Finset.mem_biUnion.mp he2 with ⟨p, hpS', hep⟩; rcases Finset.mem_union.mp he1 with heB | heC
        · exact (Finset.mem_sdiff.mp hpS').2 (mem_bdryComp.mpr ⟨(Finset.mem_sdiff.mp hpS').1, p, (Finset.mem_sdiff.mp hpS').1, ⟨e, heB, hep⟩, .refl⟩)
        · rcases Finset.mem_biUnion.mp heC with ⟨q, hqC, heq⟩; rcases mem_bdryComp.mp hqC with ⟨hqS, r, hrS, hrB, hrq⟩
          exact (Finset.mem_sdiff.mp hpS').2 (mem_bdryComp.mpr ⟨(Finset.mem_sdiff.mp hpS').1, r, hrS, hrB, hrq.tail ⟨hqS, (Finset.mem_sdiff.mp hpS').1, ⟨e, heq, hep⟩⟩⟩)
      simp_rw [show ∀ U : Config4D L, f U * (∏ p ∈ S, (plaqPerturb β (plaqAngle4D U p) : ℂ)) =
          (f U * ∏ p ∈ C₀, (plaqPerturb β (plaqAngle4D U p) : ℂ)) * ∏ p ∈ S', (plaqPerturb β (plaqAngle4D U p) : ℂ) from fun U => by
        rw [← Finset.union_sdiff_of_subset hCsub, Finset.prod_union disjoint_sdiff_self_right, mul_assoc]]
      rw [integral_mul_of_disjoint_linkDeps_rclike (B ∪ plaqSetEdges C₀)
        (f := fun U => f U * ∏ p ∈ C₀, (plaqPerturb β (plaqAngle4D U p) : ℂ))
        (g := fun U => ∏ p ∈ S', (plaqPerturb β (plaqAngle4D U p) : ℂ))
        (fun U V hUV => by rw [hfDep U V fun e he => hUV e (Finset.mem_union_left _ he)]
                           exact congrArg (_ * ·) (Finset.prod_congr rfl fun p hp => congrArg (fun x => (plaqPerturb β x : ℂ)) (plaqAngle4D_eq_of_eq_on_edges fun e he => hUV e (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨p, hp, he⟩)))))
        (fun U V hUV => Finset.prod_congr rfl fun p hp => congrArg (fun x => (plaqPerturb β x : ℂ)) (plaqAngle4D_eq_of_eq_on_edges fun e he => hUV e (Finset.disjoint_right.mp hEdgeDisj (Finset.mem_biUnion.mpr ⟨p, hp, he⟩))))]
      have hAct := integral_prod_plaqPerturb_eq_prod_activity β (components4D_mem_valid S'); rw [biUnion_components4D] at hAct
      have hActC : ∫ U, (∏ p ∈ S', (plaqPerturb β (plaqAngle4D U p) : ℂ)) ∂(μConfig4D L) = ∏ γ ∈ components4D S', polymerActivity4DC β γ := by
        rw [show (fun U => ∏ p ∈ S', (plaqPerturb β (plaqAngle4D U p) : ℂ)) = fun U => ((∏ p ∈ S', plaqPerturb β (plaqAngle4D U p) : ℝ) : ℂ) from funext fun U => (Complex.ofReal_prod _ _).symm,
          show (∫ U, ((∏ p ∈ S', plaqPerturb β (plaqAngle4D U p) : ℝ) : ℂ) ∂(μConfig4D L)) = ((∫ U, (∏ p ∈ S', plaqPerturb β (plaqAngle4D U p)) ∂(μConfig4D L) : ℝ) : ℂ) from integral_ofReal,
          hAct, Complex.ofReal_prod]; rfl
      exact congrArg (_ * ·) hActC
  have hc0ne : ((besselIZ 0 β : ℝ) : ℂ) ^ Fintype.card (Plaq4D' L) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (besselIZ_zero_pos β).ne')
  have hNumP : (∫ U, f U * (boltzmann4D β U : ℂ) ∂(μConfig4D L)) = ((besselIZ 0 β : ℝ) : ℂ) ^ Fintype.card (Plaq4D' L) *
      ∑ C₀ ∈ bdryClusters4D B, obsClusterInt4DC f β C₀ * polymerZ (@incompat4D L) (polymerActivity4DC β) (PolymerBox4D L \ forbiddenPolymers4D B C₀) := by
    rw [hNum]; refine congrArg (_ * ·) (Finset.sum_congr rfl fun C₀ _ => congrArg (_ * ·) ?_)
    rw [polymerZ]; exact Finset.sum_congr (by classical ext Γ; simp [validExt4D]) fun _ _ => rfl
  rw [hNumP, partitionFn4D_eq_polymerZ, mul_div_mul_left _ _ hc0ne, Finset.sum_div]
  exact Finset.sum_congr rfl fun C₀ _ => mul_div_assoc _ _ _

/-- Volume-uniform KP deletion-ratio bound `‖polyRatio L β B C₀‖ ≤ exp(|B| + |C₀|)`. -/
theorem forbidden_ratio_le_exp (L : Fin 4 → ℕ) (B : Finset (Link4D L)) (C₀ : Finset (Plaq4D' L)) {β : ℝ}
    (hKP : KoteckyPreissCond (@incompat4D L) (polymerActivity4DC β) (fun γ => (γ.card : ℝ)) (PolymerBox4D L)) :
    ‖polyRatio L β B C₀‖ ≤ Real.exp ((B.card : ℝ) + (C₀.card : ℝ)) := by
  classical
  have hSubF : forbiddenPolymers4D B C₀ ⊆ PolymerBox4D L := fun γ hγ => (mem_forbiddenPolymers4D_iff.mp hγ).1
  have hSingle : ∀ q : Plaq4D' L, ∑ γ ∈ closedNbhd (@incompat4D L) (PolymerBox4D L) {q}, ‖polymerActivity4DC β γ‖ * Real.exp (γ.card : ℝ) ≤ 1 := fun q => by
    simpa using hKP.2 {q} (mem_PolymerBox4D.mpr ⟨Finset.singleton_nonempty q, fun a ha b hb => by rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]⟩)
  let touchE : Link4D L → Finset (Finset (Plaq4D' L)) := fun e => (PolymerBox4D L).filter (fun γ => ∃ p ∈ γ, e ∈ plaq4DEdges p)
  have hTouchE : ∀ e : Link4D L, ∑ γ ∈ touchE e, ‖polymerActivity4DC β γ‖ * Real.exp (γ.card : ℝ) ≤ 1 := fun e => by
    by_cases hEmp : (touchE e).Nonempty
    · obtain ⟨γ₀, hγ₀⟩ := hEmp; obtain ⟨p₀, _, hep₀⟩ := (Finset.mem_filter.mp hγ₀).2
      have hSub : touchE e ⊆ closedNbhd (@incompat4D L) (PolymerBox4D L) {p₀} := fun γ hγ => by
        rcases Finset.mem_filter.mp hγ with ⟨hBox, p, hpγ, hep⟩; exact Finset.mem_filter.mpr ⟨hBox, Or.inr ⟨p₀, Finset.mem_singleton_self p₀, p, hpγ, ⟨e, hep₀, hep⟩⟩⟩
      exact (Finset.sum_le_sum_of_subset_of_nonneg hSub fun _ _ _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)).trans (hSingle p₀)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hEmp, Finset.sum_empty]; norm_num
  have hCover : forbiddenPolymers4D B C₀ ⊆ B.biUnion touchE ∪ C₀.biUnion (fun q => closedNbhd (@incompat4D L) (PolymerBox4D L) {q}) := fun γ hγ => by
    rcases mem_forbiddenPolymers4D_iff.mp hγ with ⟨hBox, p, hpγ, ⟨e, heB, hep⟩ | ⟨q, hqC, hSh⟩⟩
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨e, heB, Finset.mem_filter.mpr ⟨hBox, p, hpγ, hep⟩⟩)
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨q, hqC, Finset.mem_filter.mpr ⟨hBox, Or.inr ⟨q, Finset.mem_singleton_self q, p, hpγ, plaqSharesEdge4D_symm hSh⟩⟩⟩)
  have hnn : ∀ γ : Finset (Plaq4D' L), 0 ≤ ‖polymerActivity4DC β γ‖ * Real.exp (γ.card : ℝ) := fun _ => mul_nonneg (norm_nonneg _) (Real.exp_nonneg _)
  have hUI := Finset.sum_union_inter (s₁ := B.biUnion touchE) (s₂ := C₀.biUnion fun q => closedNbhd (@incompat4D L) (PolymerBox4D L) {q}) (f := fun γ => ‖polymerActivity4DC β γ‖ * Real.exp (γ.card : ℝ))
  have h0 : 0 ≤ ∑ γ ∈ B.biUnion touchE ∩ C₀.biUnion (fun q => closedNbhd (@incompat4D L) (PolymerBox4D L) {q}), ‖polymerActivity4DC β γ‖ * Real.exp (γ.card : ℝ) := Finset.sum_nonneg fun γ _ => hnn γ
  have hB : ∑ γ ∈ B.biUnion touchE, ‖polymerActivity4DC β γ‖ * Real.exp (γ.card : ℝ) ≤ (B.card : ℝ) := (sum_biUnion_le_of_nonneg hnn).trans ((Finset.sum_le_sum fun e _ => hTouchE e).trans (by simp))
  have hC : ∑ γ ∈ C₀.biUnion (fun q => closedNbhd (@incompat4D L) (PolymerBox4D L) {q}), ‖polymerActivity4DC β γ‖ * Real.exp (γ.card : ℝ) ≤ (C₀.card : ℝ) := (sum_biUnion_le_of_nonneg hnn).trans ((Finset.sum_le_sum fun q _ => hSingle q).trans (by simp))
  exact (polymerZ_sdiff_ratio_le incompat4D_refl incompat4D_symm hKP hSubF).trans (Real.exp_le_exp.mpr ((Finset.sum_le_sum_of_subset_of_nonneg hCover fun γ _ _ => hnn γ).trans (by linarith)))

end BoundaryCluster

/-! ### 3. Charge-`q` Rectangular `R × T` Wilson Loop, `U(1)` Shift Obstruction & Volume-Uniform Area Law -/

section AreaLaw
variable {L : Fin 4 → ℕ}

def rectLoopAngle4D {R T : ℕ} (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (U : Config4D L) : U1 :=
  (∑ x : Fin R, U (rectLink0 hR y₀ z₀ x 0)) + (∑ t : Fin T, U (rectLink3 hT y₀ z₀ ⟨R, Nat.lt_succ_of_le hR⟩ t)) -
  (∑ x : Fin R, U (rectLink0 hR y₀ z₀ x ⟨T, Nat.lt_succ_of_le hT⟩)) - (∑ t : Fin T, U (rectLink3 hT y₀ z₀ 0 t))
def wilsonLoop4D (q : ℤ) {R T : ℕ} (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (U : Config4D L) : ℂ :=
  u1Char q (rectLoopAngle4D hR hT y₀ z₀ U)
@[fun_prop] lemma continuous_wilsonLoop4D (q : ℤ) {R T : ℕ} (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) : Continuous (wilsonLoop4D q hR hT y₀ z₀) := by unfold wilsonLoop4D rectLoopAngle4D; fun_prop
theorem norm_wilsonLoop4D_eq_one (q : ℤ) {R T : ℕ} (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (U : Config4D L) : ‖wilsonLoop4D q hR hT y₀ z₀ U‖ = 1 := norm_u1Char q _
lemma wilsonLoop4D_eq_of_eq_on_edges (q : ℤ) {R T : ℕ} (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) {U V : Config4D L} (h : ∀ e ∈ rectLoopEdges4D hR hT y₀ z₀, U e = V e) : wilsonLoop4D q hR hT y₀ z₀ U = wilsonLoop4D q hR hT y₀ z₀ V := by
  unfold wilsonLoop4D rectLoopAngle4D; congr 1
  rw [Finset.sum_congr rfl fun x _ => h _ (by simp [rectLoopEdges4D]), Finset.sum_congr rfl fun t _ => h _ (by simp [rectLoopEdges4D]), Finset.sum_congr rfl fun x _ => h _ (by simp [rectLoopEdges4D]), Finset.sum_congr rfl fun t _ => h _ (by simp [rectLoopEdges4D])]
private lemma sum_fin_telescope {n : ℕ} (f : Fin (n + 1) → U1) : ∑ i : Fin n, (f i.castSucc - f i.succ) = f 0 - f (Fin.last n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]; simp_rw [← Fin.succ_castSucc]; rw [ih (fun i => f i.succ)]
    change f 0 - f (Fin.succ 0) + (f (Fin.succ 0) - f (Fin.last (n + 1))) = f 0 - f (Fin.last (n + 1)); abel
/-- Exact local 4D `U(1)` gauge invariance of the charge-`q` rectangular `R × T` Wilson loop. -/
theorem wilsonLoop4D_gauge_invariant (q : ℤ) {R T : ℕ} (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (g : GaugeTransform4D L) (U : Config4D L) : wilsonLoop4D q hR hT y₀ z₀ (gaugeAct4D g U) = wilsonLoop4D q hR hT y₀ z₀ U := by
  unfold wilsonLoop4D; congr 1; unfold rectLoopAngle4D
  have h0 : ∀ t : Fin (L 3 + 1), ∑ x : Fin R, gaugeAct4D g U (rectLink0 hR y₀ z₀ x t) = (∑ x : Fin R, U (rectLink0 hR y₀ z₀ x t)) + (g (site03 0 y₀ z₀ t) - g (site03 ⟨R, Nat.lt_succ_of_le hR⟩ y₀ z₀ t)) := fun t => by
    have hs : ∀ x : Fin R, gaugeAct4D g U (rectLink0 hR y₀ z₀ x t) = U (rectLink0 hR y₀ z₀ x t) + (g (site03 (Fin.castLE (Nat.succ_le_succ hR) x.castSucc) y₀ z₀ t) - g (site03 (Fin.castLE (Nat.succ_le_succ hR) x.succ) y₀ z₀ t)) := fun x => by
      simp only [gaugeAct4D, rectLink0]
      have hst0 : g (site03 (Fin.castLE hR x).castSucc y₀ z₀ t) = g (site03 (Fin.castLE (Nat.succ_le_succ hR) x.castSucc) y₀ z₀ t) := congrArg (fun a => g (site03 a y₀ z₀ t)) (Fin.ext rfl)
      have hst1 : stepSite (site03 (Fin.castLE hR x).castSucc y₀ z₀ t) 0 (Nat.lt_of_lt_of_le x.2 hR) = site03 (Fin.castLE (Nat.succ_le_succ hR) x.succ) y₀ z₀ t := funext fun ρ => by fin_cases ρ <;> exact Fin.ext (by simp [stepSite, site03])
      rw [hst1, hst0]; abel
    simp_rw [hs, Finset.sum_add_distrib, sum_fin_telescope (fun i : Fin (R + 1) => g (site03 (Fin.castLE (Nat.succ_le_succ hR) i) y₀ z₀ t))]; rfl
  have h3 : ∀ x : Fin (L 0 + 1), ∑ t : Fin T, gaugeAct4D g U (rectLink3 hT y₀ z₀ x t) = (∑ t : Fin T, U (rectLink3 hT y₀ z₀ x t)) + (g (site03 x y₀ z₀ 0) - g (site03 x y₀ z₀ ⟨T, Nat.lt_succ_of_le hT⟩)) := fun x => by
    have hs : ∀ t : Fin T, gaugeAct4D g U (rectLink3 hT y₀ z₀ x t) = U (rectLink3 hT y₀ z₀ x t) + (g (site03 x y₀ z₀ (Fin.castLE (Nat.succ_le_succ hT) t.castSucc)) - g (site03 x y₀ z₀ (Fin.castLE (Nat.succ_le_succ hT) t.succ))) := fun t => by
      simp only [gaugeAct4D, rectLink3]
      have hst0 : g (site03 x y₀ z₀ (Fin.castLE hT t).castSucc) = g (site03 x y₀ z₀ (Fin.castLE (Nat.succ_le_succ hT) t.castSucc)) := congrArg (fun a => g (site03 x y₀ z₀ a)) (Fin.ext rfl)
      have hst1 : stepSite (site03 x y₀ z₀ (Fin.castLE hT t).castSucc) 3 (Nat.lt_of_lt_of_le t.2 hT) = site03 x y₀ z₀ (Fin.castLE (Nat.succ_le_succ hT) t.succ) := funext fun ρ => by fin_cases ρ <;> exact Fin.ext (by simp [stepSite, site03])
      rw [hst1, hst0]; abel
    simp_rw [hs, Finset.sum_add_distrib, sum_fin_telescope (fun i : Fin (T + 1) => g (site03 x y₀ z₀ (Fin.castLE (Nat.succ_le_succ hT) i)))]; rfl
  rw [h0, h3, h0, h3]; abel
/-- Normalized complex coupled 4D compact `U(1)` Wilson-loop expectation `⟨W_{q, R×T}⟩_Λ(β)`. -/
def wilsonExpect4D (q : ℤ) (L : Fin 4 → ℕ) (R T : ℕ) (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (β : ℝ) : ℂ :=
  (∫ U, wilsonLoop4D q hR hT y₀ z₀ U * (boltzmann4D β U : ℂ) ∂(μConfig4D L)) / (partitionFn4D L β : ℂ)
def u1Shift4D (α : U1) (i j : ℕ) (U : Config4D L) : Config4D L := fun e => if e.1 = 0 ∧ (e.2.1 0).1 = i ∧ (e.2.1 3).1 ≤ j then α + U e else U e
private def u1ShiftEquiv4D (α : U1) (i j : ℕ) : Config4D L ≃ᵐ Config4D L where
  toFun := u1Shift4D α i j; invFun := u1Shift4D (-α) i j
  left_inv U := funext fun e => by simp only [u1Shift4D]; split_ifs; (abel); rfl
  right_inv U := funext fun e => by simp only [u1Shift4D]; split_ifs; (abel); rfl
  measurable_toFun := measurable_pi_lambda _ fun e => by change Measurable fun U : Config4D L => if e.1 = 0 ∧ (e.2.1 0).1 = i ∧ (e.2.1 3).1 ≤ j then α + U e else U e; split_ifs; exact (continuous_const.add continuous_id).measurable.comp (measurable_pi_apply e); exact measurable_pi_apply e
  measurable_invFun := measurable_pi_lambda _ fun e => by change Measurable fun U : Config4D L => if e.1 = 0 ∧ (e.2.1 0).1 = i ∧ (e.2.1 3).1 ≤ j then -α + U e else U e; split_ifs; exact (continuous_const.add continuous_id).measurable.comp (measurable_pi_apply e); exact measurable_pi_apply e
private lemma mp_u1ShiftEquiv4D (α : U1) (i j : ℕ) : MeasurePreserving (u1ShiftEquiv4D (L := L) α i j) (μConfig4D L) (μConfig4D L) :=
  measurePreserving_pi _ _ (f := fun (e : Link4D L) (u : U1) => if e.1 = 0 ∧ (e.2.1 0).1 = i ∧ (e.2.1 3).1 ≤ j then α + u else u) fun e => by split_ifs; exact measurePreserving_add_left_u1 α; exact MeasurePreserving.id u1HaarMeasure
private lemma wilsonLoop4D_u1Shift4D (q : ℤ) (α : U1) {R T : ℕ} (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (i : Fin R) (j : Fin T) (U : Config4D L) :
    wilsonLoop4D q hR hT y₀ z₀ (u1Shift4D α i.1 j.1 U) = u1Char q α * wilsonLoop4D q hR hT y₀ z₀ U := by
  have hBot : ∑ x : Fin R, u1Shift4D α i.1 j.1 U (rectLink0 hR y₀ z₀ x 0) = α + ∑ x : Fin R, U (rectLink0 hR y₀ z₀ x 0) := by
    have hpt : ∀ x : Fin R, u1Shift4D α i.1 j.1 U (rectLink0 hR y₀ z₀ x 0) = (if x = i then α else 0) + U (rectLink0 hR y₀ z₀ x 0) := fun x => by
      simp only [u1Shift4D, rectLink0, site03, Fin.val_zero, Nat.zero_le, and_true, true_and, Fin.val_castSucc, Fin.val_castLE]
      by_cases hx : x = i
      · subst hx; simp
      · simp [show x.1 ≠ i.1 from fun h => hx (Fin.ext h), hx]
    simp_rw [hpt]; simp [Finset.sum_add_distrib]
  have hTop : ∑ x : Fin R, u1Shift4D α i.1 j.1 U (rectLink0 hR y₀ z₀ x ⟨T, Nat.lt_succ_of_le hT⟩) = ∑ x : Fin R, U (rectLink0 hR y₀ z₀ x ⟨T, Nat.lt_succ_of_le hT⟩) := Finset.sum_congr rfl fun _ _ => by simp [u1Shift4D, rectLink0, site03, show ¬ T ≤ j.1 by omega]
  have h3 : ∀ x0 : Fin (L 0 + 1), ∑ t : Fin T, u1Shift4D α i.1 j.1 U (rectLink3 hT y₀ z₀ x0 t) = ∑ t : Fin T, U (rectLink3 hT y₀ z₀ x0 t) := fun _ => Finset.sum_congr rfl fun _ _ => by simp [u1Shift4D, rectLink3]
  unfold wilsonLoop4D; rw [← u1Char_add]; congr 1; unfold rectLoopAngle4D; rw [hBot, hTop, h3, h3]; abel
private lemma plaqAngle4D_u1Shift4D_eq (α : U1) (i j : ℕ) (U : Config4D L) {p : Plaq4D' L} (hNotFiber : ¬ (p.1 = 0 ∧ p.2.1 = 3 ∧ (p.2.2.1 0).1 = i ∧ (p.2.2.1 3).1 = j)) : plaqAngle4D (u1Shift4D α i j U) p = plaqAngle4D U p := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩; unfold plaqAngle4D u1Shift4D; dsimp only [plaqEdge1, plaqEdge2, plaqEdge3, plaqEdge4]
  fin_cases μ <;> fin_cases ν <;> simp at hlt hNotFiber ⊢
  · by_cases h : (v 0).1 = i ∧ (v 3).1 ≤ j
    · simp only [h, and_self, ↓reduceIte]; abel
    · simp only [h, ↓reduceIte]
  · by_cases h : (v 0).1 = i ∧ (v 3).1 ≤ j
    · simp only [h, and_self, ↓reduceIte]; abel
    · simp only [h, ↓reduceIte]
  · by_cases hv0 : (v 0).1 = i
    · rcases lt_or_gt_of_ne (hNotFiber hv0) with hltj | hgtj
      · simp only [hv0, hltj, hltj.le, and_self, ↓reduceIte]; abel
      · simp only [hv0, show ¬ (v 3).1 ≤ j by omega, show ¬ (v 3).1 < j by omega, and_false, ↓reduceIte]
    · simp only [hv0, false_and, ↓reduceIte]

/-- **Charge-`q` (`q ≠ 0`) Minimal-Area Obstruction (`R * T ≤ |C₀|`)** via shift by `α = π / q`. -/
theorem area_le_card_of_wilsonClusterInt_ne_zero {q : ℤ} (hq : q ≠ 0) {R T : ℕ} (hR : R ≤ L 0) (hT : T ≤ L 3)
    (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (β : ℝ) {C₀ : Finset (Plaq4D' L)}
    (hne : obsClusterInt4DC (wilsonLoop4D q hR hT y₀ z₀) β C₀ ≠ 0) : R * T ≤ C₀.card := by
  let α : U1 := ((Real.pi / (q : ℝ) : ℝ) : U1)
  have hα : u1Char q α = -1 := by
    have hqC : (q : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hq
    rw [u1Char_coe, show Complex.I * (q : ℂ) * ((Real.pi / (q : ℝ) : ℝ) : ℂ) = Real.pi * Complex.I by
      push_cast; field_simp [hqC], Complex.exp_pi_mul_I]
  have hMissZero : ∀ (i : Fin R) (j : Fin T),
      (∀ p ∈ C₀, ¬ (p.1 = 0 ∧ p.2.1 = 3 ∧ (p.2.2.1 0).1 = i.1 ∧ (p.2.2.1 3).1 = j.1)) →
        obsClusterInt4DC (wilsonLoop4D q hR hT y₀ z₀) β C₀ = 0 := fun i j hMiss => by
    have hInv := (mp_u1ShiftEquiv4D (L := L) α i.1 j.1).integral_comp'
      (g := fun U => wilsonLoop4D q hR hT y₀ z₀ U * ∏ p ∈ C₀, (plaqPerturb β (plaqAngle4D U p) : ℂ))
    have hPhase : ∫ U, wilsonLoop4D q hR hT y₀ z₀ (u1Shift4D α i.1 j.1 U) * (∏ p ∈ C₀, (plaqPerturb β (plaqAngle4D (u1Shift4D α i.1 j.1 U) p) : ℂ)) ∂(μConfig4D L) =
        -obsClusterInt4DC (wilsonLoop4D q hR hT y₀ z₀) β C₀ := by
      rw [obsClusterInt4DC, ← neg_one_mul, ← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      dsimp only; rw [wilsonLoop4D_u1Shift4D q α hR hT y₀ z₀ i j U, hα, Finset.prod_congr rfl fun p hp =>
        congrArg (fun x => (plaqPerturb β x : ℂ)) (plaqAngle4D_u1Shift4D_eq α i.1 j.1 U (hMiss p hp)), mul_assoc]
    change _ = obsClusterInt4DC (wilsonLoop4D q hR hT y₀ z₀) β C₀ at hInv
    rw [show (u1ShiftEquiv4D α i.1 j.1 : Config4D L → Config4D L) = u1Shift4D α i.1 j.1 from rfl, hPhase] at hInv
    exact (mul_eq_zero.mp (show (-2 : ℂ) * obsClusterInt4DC (wilsonLoop4D q hR hT y₀ z₀) β C₀ = 0 by linear_combination hInv)).resolve_left (by norm_num)
  have hHit : ∀ ab : Fin R × Fin T, ∃ p ∈ C₀, (p.2.2.1 0).1 = ab.1.1 ∧ (p.2.2.1 3).1 = ab.2.1 := fun ⟨i, j⟩ => by
    by_contra hNo; push Not at hNo
    exact hne (hMissZero i j fun p hp h => hNo p hp h.2.2.1 h.2.2.2)
  let f : Fin R × Fin T → Plaq4D' L := fun ab => Classical.choose (hHit ab)
  have hInj : Set.InjOn f (Finset.univ : Finset (Fin R × Fin T)) := fun ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ hEq => by
    have h1 := (Classical.choose_spec (hHit (i₁, j₁))).2; have h2 := (Classical.choose_spec (hHit (i₂, j₂))).2
    have hEq' : Classical.choose (hHit (i₁, j₁)) = Classical.choose (hHit (i₂, j₂)) := hEq
    exact Prod.ext (Fin.ext (by rw [← h1.1, hEq', h2.1])) (Fin.ext (by rw [← h1.2, hEq', h2.2]))
  simpa using Finset.card_le_card_of_injOn f (fun ab _ => (Classical.choose_spec (hHit ab)).1) hInj

/-- Explicit volume- and charge-independent strong-coupling window `0 < β` with `2^45 e^5 (e^{2β} - 1) < 1`. -/
def u1CoupledDecayBase (β : ℝ) : ℝ := (2 : ℝ) ^ 45 * Real.exp 5 * (Real.exp (2 * β) - 1)
def u1CoupledStringTension (β : ℝ) : ℝ := -Real.log (u1CoupledDecayBase β)
def InStrongCouplingWindow (β : ℝ) : Prop := 0 < β ∧ u1CoupledDecayBase β < 1

lemma u1CoupledStringTension_pos {β : ℝ} (hW : InStrongCouplingWindow β) : 0 < u1CoupledStringTension β := by
  have hpos : 0 < u1CoupledDecayBase β := mul_pos (by positivity) (by linarith [Real.one_lt_exp_iff.mpr (by linarith [hW.1] : (0 : ℝ) < 2 * β)])
  unfold u1CoupledStringTension; linarith [Real.log_neg hpos hW.2]

theorem kp_small_of_window {β : ℝ} (hW : InStrongCouplingWindow β) :
    84 * ((2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1)) ≤ 1 := by
  have he2β : 0 < Real.exp (2 * β) - 1 := by linarith [Real.one_lt_exp_iff.mpr (by linarith [hW.1] : (0 : ℝ) < 2 * β)]
  have hExp4 : (1 : ℝ) ≤ Real.exp 4 := Real.one_le_exp (by norm_num)
  have hq : ((2 : ℝ) ^ 25 * Real.exp 4) * ((2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1)) < 1 :=
    (show (2 : ℝ) ^ 45 * Real.exp 5 * (Real.exp (2 * β) - 1) = ((2 : ℝ) ^ 25 * Real.exp 4) * ((2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1)) by
      rw [show (5 : ℝ) = 4 + 1 by norm_num, Real.exp_add]; ring) ▸ hW.2
  have h84 : (84 : ℝ) ≤ (2 : ℝ) ^ 25 * Real.exp 4 := by nlinarith [show (84 : ℝ) ≤ (2 : ℝ) ^ 25 by norm_num]
  nlinarith [mul_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 20 * Real.exp 1) he2β]

theorem strongCouplingWindow_nonempty : ∃ β₀ : ℝ, 0 < β₀ ∧ InStrongCouplingWindow β₀ ∧ 0 < u1CoupledStringTension β₀ := by
  let β₀ : ℝ := Real.log (1 + ((2 : ℝ) ^ 46 * Real.exp 5)⁻¹) / 2
  have hinv : 0 < ((2 : ℝ) ^ 46 * Real.exp 5)⁻¹ := by positivity
  have hβ0 : 0 < β₀ := div_pos (Real.log_pos (by linarith)) (by norm_num)
  have hq : u1CoupledDecayBase β₀ = 1 / 2 := by
    have hexp : Real.exp (2 * β₀) - 1 = ((2 : ℝ) ^ 46 * Real.exp 5)⁻¹ := by
      rw [show 2 * β₀ = Real.log (1 + ((2 : ℝ) ^ 46 * Real.exp 5)⁻¹) by ring, Real.exp_log (by linarith)]; ring
    unfold u1CoupledDecayBase; rw [hexp]; have hne : (2 : ℝ) ^ 45 * Real.exp 5 ≠ 0 := by positivity
    rw [show (2 : ℝ) ^ 46 * Real.exp 5 = 2 * ((2 : ℝ) ^ 45 * Real.exp 5) by ring]; field_simp [hne]
  exact ⟨β₀, hβ0, ⟨hβ0, by rw [hq]; norm_num⟩, u1CoupledStringTension_pos ⟨hβ0, by rw [hq]; norm_num⟩⟩

/-- **Volume-Uniform Strong-Coupling Area Law for Coupled 4D Compact `U(1)` Lattice Gauge Theory:**
`‖⟨W_{q, R×T}⟩_Λ(β)‖ ≤ exp(-σ(β) * R * T)` with `σ(β) > 0` for EVERY nonzero integer charge `q ≠ 0`,
EVERY `β` in `InStrongCouplingWindow`, EVERY finite 4D box `L`, and ALL `R, T ≥ 1`. -/
theorem wilsonExpect4D_area_law_uniform {q : ℤ} (hq : q ≠ 0) {β : ℝ} (hW : InStrongCouplingWindow β)
    (L : Fin 4 → ℕ) (R T : ℕ) (hR1 : 1 ≤ R) (hT1 : 1 ≤ T) (hR : R ≤ L 0) (hT : T ≤ L 3)
    (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) :
    ‖wilsonExpect4D q L R T hR hT y₀ z₀ β‖ ≤ Real.exp (-u1CoupledStringTension β * ((R * T : ℕ) : ℝ)) := by
  classical
  have hβ : 0 ≤ β := hW.1.le
  have he2β : 0 < Real.exp (2 * β) - 1 := by linarith [Real.one_lt_exp_iff.mpr (by linarith [hW.1] : (0 : ℝ) < 2 * β)]
  set u : ℝ := (2 : ℝ) ^ 20 * Real.exp 1 * (Real.exp (2 * β) - 1); have hu0 : 0 ≤ u := by positivity
  have hSmall : 84 * u ≤ 1 := kp_small_of_window hW; have hKP := koteckyPreissCond_u1_4d L hβ hSmall
  set B := rectLoopEdges4D hR hT y₀ z₀; set F := B.biUnion incidentPlaqs4D; set M := Fintype.card (Plaq4D' L)
  have hBcard : B.card ≤ 2 * (R + T) := card_rectLoopEdges4D_le hR hT y₀ z₀
  have hFcard : F.card ≤ 12 * (R + T) := (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun e _ => card_incidentPlaqs4D_le_six e)).trans (by simp; omega)
  have hClustLe : ∀ C₀ : Finset (Plaq4D' L), ‖obsClusterInt4DC (wilsonLoop4D q hR hT y₀ z₀) β C₀‖ ≤ (Real.exp (2 * β) - 1) ^ C₀.card := fun C₀ => by
    have hint := integrable_of_continuous_config4D (L := L)
      ((continuous_wilsonLoop4D q hR hT y₀ z₀).mul (continuous_finsetProd C₀ fun p _ => Complex.continuous_ofReal.comp ((continuous_plaqPerturb β).comp (continuous_plaqAngle4D p))))
    calc ‖obsClusterInt4DC (wilsonLoop4D q hR hT y₀ z₀) β C₀‖
        ≤ ∫ U, ‖wilsonLoop4D q hR hT y₀ z₀ U * (∏ p ∈ C₀, (plaqPerturb β (plaqAngle4D U p) : ℂ))‖ ∂(μConfig4D L) := norm_integral_le_integral_norm _
      _ ≤ ∫ _U, (Real.exp (2 * β) - 1) ^ C₀.card ∂(μConfig4D L) := integral_mono hint.norm (integrable_const _) fun U => by
          rw [norm_mul, norm_wilsonLoop4D_eq_one, one_mul, norm_prod, ← Finset.prod_const]
          exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun p _ => by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_plaqPerturb_le hβ _
      _ = (Real.exp (2 * β) - 1) ^ C₀.card := by simp
  have hMain : ‖wilsonExpect4D q L R T hR hT y₀ z₀ β‖ ≤ ∑ C₀ ∈ (bdryClusters4D B).filter (fun C₀ => R * T ≤ C₀.card),
      (Real.exp (2 * β) - 1) ^ C₀.card * Real.exp (2 * ((R + T : ℕ) : ℝ) + (C₀.card : ℝ)) := by
    rw [wilsonExpect4D, obsExpect4DC_eq_sum_bdryClusters L B (wilsonLoop4D q hR hT y₀ z₀)
      (continuous_wilsonLoop4D q hR hT y₀ z₀) (fun _ _ h => wilsonLoop4D_eq_of_eq_on_edges q hR hT y₀ z₀ h) β]
    refine ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _)).trans ?_
    rw [show ∑ C₀ ∈ bdryClusters4D B, ‖obsClusterInt4DC (wilsonLoop4D q hR hT y₀ z₀) β C₀‖ * ‖polyRatio L β B C₀‖ =
        ∑ C₀ ∈ (bdryClusters4D B).filter (fun C₀ => R * T ≤ C₀.card), ‖obsClusterInt4DC (wilsonLoop4D q hR hT y₀ z₀) β C₀‖ * ‖polyRatio L β B C₀‖ by
      rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun C₀ _ => ?_
      by_cases hArea : R * T ≤ C₀.card; (rw [if_pos hArea])
      rw [if_neg hArea, show obsClusterInt4DC (wilsonLoop4D q hR hT y₀ z₀) β C₀ = 0 from by
        by_contra hne; exact hArea (area_le_card_of_wilsonClusterInt_ne_zero hq hR hT y₀ z₀ β hne)]; simp]
    exact Finset.sum_le_sum fun C₀ _ => by
      have hBcast : (B.card : ℝ) ≤ 2 * ((R + T : ℕ) : ℝ) := by exact_mod_cast hBcard
      exact mul_le_mul (hClustLe C₀) ((forbidden_ratio_le_exp L B C₀ hKP).trans (Real.exp_le_exp.mpr (by linarith))) (norm_nonneg _) (pow_nonneg he2β.le _)
  have hSubFC : (bdryClusters4D B).filter (fun C₀ => R * T ≤ C₀.card) ⊆ (Finset.Icc (R * T) M).biUnion (fun m => frontierClusters4D F m) := fun C₀ hC₀ => by
    rcases Finset.mem_filter.mp hC₀ with ⟨hBC, hArea⟩
    exact Finset.mem_biUnion.mpr ⟨C₀.card, Finset.mem_Icc.mpr ⟨hArea, Finset.card_le_univ C₀⟩, mem_frontierClusters4D_iff.mpr ⟨rfl, fun q' hq' =>
      let ⟨p, hpC, ⟨e, heB, hep⟩, hpq⟩ := mem_bdryClusters4D_iff.mp hBC q' hq'; ⟨p, hpC, Finset.mem_biUnion.mpr ⟨e, heB, mem_incidentPlaqs4D_of_mem_edges hep⟩, hpq⟩⟩⟩
  have hDisjM : Set.PairwiseDisjoint (Finset.Icc (R * T) M : Set ℕ) (fun m => frontierClusters4D F m) :=
    fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 => hne ((mem_frontierClusters4D_iff.mp h1).1.symm.trans (mem_frontierClusters4D_iff.mp h2).1)
  have hGeom : ∑ m ∈ Finset.Icc (R * T) M, u ^ m ≤ 2 * u ^ (R * T) := by
    by_cases hLe : R * T ≤ M
    · have hRe : ∑ m ∈ Finset.Icc (R * T) M, u ^ m = u ^ (R * T) * ∑ k ∈ Finset.range (M + 1 - R * T), u ^ k := by
        rw [Finset.mul_sum]; refine (Finset.sum_bij (fun k _ => R * T + k) (fun k hk => Finset.mem_Icc.mpr ⟨by omega, by simp at hk; omega⟩)
          (fun _ _ _ _ h => by omega) (fun m hm => ⟨m - R * T, by simp at hm ⊢; omega, by simp at hm; omega⟩) (fun k _ => by rw [pow_add])).symm
      have h1 : (∑ k ∈ Finset.range (M + 1 - R * T), u ^ k) ≤ 2 := (geom_sum_range_le' hu0 (by linarith) _).trans (by rw [div_le_iff₀ (by linarith)]; linarith)
      rw [hRe]; nlinarith [pow_nonneg hu0 (R * T)]
    · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  set P₀ : ℝ := (2 : ℝ) ^ 12 * Real.exp 2
  have hP0_ge : 1 ≤ P₀ := by have := Real.one_le_exp (by norm_num : (0 : ℝ) ≤ 2); nlinarith [show (1 : ℝ) ≤ (2 : ℝ) ^ 12 by norm_num]
  have hSumBound : ‖wilsonExpect4D q L R T hR hT y₀ z₀ β‖ ≤ 2 * P₀ ^ (R + T) * u ^ (R * T) := by
    refine ((hMain.trans (Finset.sum_le_sum_of_subset_of_nonneg hSubFC fun _ _ _ => mul_nonneg (pow_nonneg he2β.le _) (Real.exp_nonneg _))).trans_eq (Finset.sum_biUnion hDisjM)).trans ?_
    calc ∑ m ∈ Finset.Icc (R * T) M, ∑ C₀ ∈ frontierClusters4D F m, (Real.exp (2 * β) - 1) ^ C₀.card * Real.exp (2 * ((R + T : ℕ) : ℝ) + (C₀.card : ℝ))
        ≤ ∑ m ∈ Finset.Icc (R * T) M, P₀ ^ (R + T) * u ^ m := Finset.sum_le_sum fun m _ => by
          calc ∑ C₀ ∈ frontierClusters4D F m, (Real.exp (2 * β) - 1) ^ C₀.card * Real.exp (2 * ((R + T : ℕ) : ℝ) + (C₀.card : ℝ))
              = ((frontierClusters4D F m).card : ℝ) * (Real.exp 2 ^ (R + T) * ((Real.exp (2 * β) - 1) * Real.exp 1) ^ m) := by
                rw [← nsmul_eq_mul, ← Finset.sum_const]; refine Finset.sum_congr rfl fun C₀ hC₀ => ?_
                rw [(mem_frontierClusters4D_iff.mp hC₀).1, Real.exp_add, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_one, mul_comm ((R + T : ℕ) : ℝ) 2]; ring
            _ ≤ (((2 : ℝ) ^ 12) ^ (R + T) * ((2 : ℝ) ^ 20) ^ m) * (Real.exp 2 ^ (R + T) * ((Real.exp (2 * β) - 1) * Real.exp 1) ^ m) := mul_le_mul_of_nonneg_right (by
                have hc : (frontierClusters4D F m).card ≤ (2 ^ 12) ^ (R + T) * (2 ^ 20) ^ m := by rw [← pow_mul]; exact (card_frontierClusters4D_le m F).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hFcard))
                exact_mod_cast hc) (by positivity)
            _ = P₀ ^ (R + T) * u ^ m := by simp only [P₀, u]; rw [mul_pow, mul_pow, mul_pow]; ring
      _ = P₀ ^ (R + T) * ∑ m ∈ Finset.Icc (R * T) M, u ^ m := (Finset.mul_sum _ _ _).symm
      _ ≤ P₀ ^ (R + T) * (2 * u ^ (R * T)) := mul_le_mul_of_nonneg_left hGeom (by positivity)
      _ = 2 * P₀ ^ (R + T) * u ^ (R * T) := by ring
  have hqPos : 0 < u1CoupledDecayBase β := mul_pos (by positivity) he2β
  have hqEq : 2 * P₀ ^ 2 * u = u1CoupledDecayBase β := by
    simp only [P₀, u, u1CoupledDecayBase]; rw [mul_pow, ← Real.exp_nat_mul, show (5 : ℝ) = ((2 : ℕ) : ℝ) * 2 + 1 by norm_num, Real.exp_add]; ring
  calc ‖wilsonExpect4D q L R T hR hT y₀ z₀ β‖ ≤ 2 * P₀ ^ (R + T) * u ^ (R * T) := hSumBound
    _ ≤ (2 : ℝ) ^ (R * T) * P₀ ^ (2 * (R * T)) * u ^ (R * T) := mul_le_mul_of_nonneg_right (mul_le_mul
          (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.mul_pos hR1 hT1)) (pow_le_pow_right₀ hP0_ge (by nlinarith)) (by positivity) (by positivity)) (pow_nonneg hu0 _)
    _ = (u1CoupledDecayBase β) ^ (R * T) := by rw [pow_mul P₀ 2 (R * T), ← mul_pow, ← mul_pow, hqEq]
    _ = Real.exp (-u1CoupledStringTension β * ((R * T : ℕ) : ℝ)) := by unfold u1CoupledStringTension; rw [neg_neg, mul_comm (Real.log _), Real.exp_nat_mul, Real.exp_log hqPos]

/-- Exact consistency with the single-plaquette benchmark: `⟨W_{q, 1×1}⟩_{L₁}(β) = I_q(β) / I_0(β)`. -/
theorem wilsonExpect4D_singlePlaq_eq (q : ℤ) (β : ℝ) :
    wilsonExpect4D q singlePlaqBox 1 1 (by decide) (by decide) 0 0 β = (u1CharCoeff q β : ℂ) := by
  have hlink : ∀ {e₁ e₂ : Link4D singlePlaqBox}, e₁.1 = e₂.1 → (∀ ρ : Fin 4, e₁.2.1 ρ = e₂.2.1 ρ) → e₁ = e₂ := by
    rintro ⟨μ₁, ⟨v₁, _⟩⟩ ⟨μ₂, ⟨v₂, _⟩⟩ hμ hv; dsimp only at hμ hv; subst hμ; exact congrArg (Sigma.mk _) (Subtype.ext (funext hv))
  have hEq : ∀ U : Config4D singlePlaqBox, rectLoopAngle4D (L := singlePlaqBox) (R := 1) (T := 1) (by decide) (by decide) 0 0 U = plaqAngle4D U singlePlaq0 := fun U => by
    have hS : ∀ (hlt : (0 : Fin 4) < 3) (hμ : ((fun ρ : Fin 4 => (0 : Fin (singlePlaqBox ρ + 1))) 0).1 < singlePlaqBox 0)
        (hν : ((fun ρ : Fin 4 => (0 : Fin (singlePlaqBox ρ + 1))) 3).1 < singlePlaqBox 3),
        rectLoopAngle4D (L := singlePlaqBox) (R := 1) (T := 1) (by decide) (by decide) 0 0 U = plaqAngle4D U ⟨0, 3, ⟨fun _ => 0, hlt, hμ, hν⟩⟩ := fun hlt hμ hν => by
      unfold rectLoopAngle4D; simp only [Fin.sum_univ_one, plaqAngle4D, plaqEdge1, plaqEdge2, plaqEdge3, plaqEdge4]
      rw [show rectLink0 (L := singlePlaqBox) (R := 1) (by decide) 0 0 0 0 = ⟨0, ⟨fun _ => 0, hμ⟩⟩ from hlink rfl fun ρ => by fin_cases ρ <;> rfl,
        show rectLink3 (L := singlePlaqBox) (T := 1) (by decide) 0 0 ⟨1, by decide⟩ 0 = ⟨3, ⟨stepSite (fun _ => 0) 0 hμ, by simpa [stepSite] using hν⟩⟩ from hlink rfl fun ρ => by fin_cases ρ <;> exact Fin.ext (by simp [rectLink3, site03, stepSite]),
        show rectLink0 (L := singlePlaqBox) (R := 1) (by decide) 0 0 0 ⟨1, by decide⟩ = ⟨0, ⟨stepSite (fun _ => 0) 3 hν, by simpa [stepSite] using hμ⟩⟩ from hlink rfl fun ρ => by fin_cases ρ <;> exact Fin.ext (by simp [rectLink0, site03, stepSite]),
        show rectLink3 (L := singlePlaqBox) (T := 1) (by decide) 0 0 0 0 = ⟨3, ⟨fun _ => 0, hν⟩⟩ from hlink rfl fun ρ => by fin_cases ρ <;> rfl]
    exact hS (by decide) (by decide) (by decide)
  rw [wilsonExpect4D, show (fun U : Config4D singlePlaqBox => wilsonLoop4D q (by decide) (by decide) 0 0 U * (boltzmann4D β U : ℂ)) =
      fun U => u1Char q (plaqAngle4D U singlePlaq0) * (boltzmann4D β U : ℂ) from funext fun U => by simp [wilsonLoop4D, hEq U]]
  exact singlePlaqWilsonExpect_eq q β

end AreaLaw

end
end EverythingIsALie.LatticeGauge.U1D4Strong
