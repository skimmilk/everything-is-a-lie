/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.TachyonicMackey.TachyonicIntertwiner
import SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge.HarishChandraBridgeMaster

/-!
# Topological Irreducibility, Exact `↔` Global Equivalence & Realization of Tachyonic Induced Reps

1. **Automatic Separability (`su11_irred_separable`, `tachyonInducedL2_separable`):** Every
   strongly continuous topologically irreducible unitary `SU(1, 1)` representation is separable
   (from `dim E(k) ≤ 1` and `su11KFinite_dense`), and `TachyonicInducedL2 μ E` is separable
   whenever `E` is separable.
2. **Converse — Topological Irreducibility (`wignerTachyonicInducedRep_isTopologicallyIrreducible`):**
   For EVERY `μ > 0` and EVERY strongly continuous topologically irreducible unitary `SU(1, 1)`
   representation `(E, ρ)`, `wignerTachyonicInducedRep μ hμ ρ hρ_cont` is topologically irreducible
   on `PoincareCover`.
3. **Exact `↔` Global `PoincareCover` Unitary Equivalence (`wignerTachyonicInducedRep_equiv_iff`,
   `wignerTachyonicInducedRep_bargmann_equiv_iff`):** Two irreducible induced tachyonic
   representations are globally unitarily equivalent on `PoincareCover` if and only if they have
   the same mass parameter `μ₁ = μ₂` and unitarily equivalent `SU(1, 1)` little-group
   representations (equivalently, the same `BargmannFamily` `F₁ = F₂`).
4. **Surjectivity / Realization (`wigner_tachyonic_orbit_realization`):** Realizes EVERY pair
   `(μ > 0, F : BargmannFamily)` by a concrete separable strongly continuous topologically
   irreducible unitary `PoincareCover` representation concentrated on `T_μ`.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
open SymmetryPhysics.Spacetime.Wigner.TachyonicMackey
open Complex Matrix MeasureTheory Function Filter TopologicalSpace
open scoped Matrix InnerProductSpace ENNReal Topology TachyonicMackey
noncomputable section

namespace TachyonicMackey

/-! ### Section 1: Automatic Separability of Irreducible `SU(1, 1)` & Induced `L²` Spaces -/

/-- Every strongly continuous topologically irreducible unitary representation of `SU(1, 1)` acts
on a separable Hilbert space (from `dim H(k) ≤ 1` and density of `U(1)`-finite vectors). -/
theorem su11_irred_separable
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ρ : SU11 →* (E →ₗᵢ[ℂ] E)) (hρ_cont : ∀ v : E, Continuous fun h : SU11 => ρ h v)
    (hirr : IsUnitaryIrreducible ρ) : SeparableSpace E := by
  classical
  let v (k : ℤ) : E := if h : ∃ x : su11WeightSpace ρ k, (x : E) ≠ 0 then (Classical.choose h).1 else 0
  have hle_span : SU11KFinite ρ ≤ Submodule.span ℂ (Set.range v) := by
    refine Submodule.span_le.mpr ?_
    rintro x ⟨_, ⟨k, rfl⟩, hx⟩
    by_cases h0 : x = 0
    · rw [h0]; exact Submodule.zero_mem _
    · have hex : ∃ y : su11WeightSpace ρ k, (y : E) ≠ 0 := ⟨⟨x, hx⟩, h0⟩
      let y : su11WeightSpace ρ k := Classical.choose hex
      have hy_ne : (y : E) ≠ 0 := Classical.choose_spec hex
      have hy_ne' : y ≠ 0 := fun h => hy_ne (congr_arg Subtype.val h)
      have ⟨hfd, hdim⟩ := su11_irred_weightSpace_finrank_le_one ρ hρ_cont hirr k
      have h1 : Module.finrank ℂ (su11WeightSpace ρ k) = 1 :=
        le_antisymm hdim (Module.finrank_pos_iff.mpr ⟨⟨y, 0, hy_ne'⟩⟩)
      have hsp_top : (ℂ ∙ y) = ⊤ :=
        Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hy_ne').trans h1.symm)
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (show (⟨x, hx⟩ : su11WeightSpace ρ k) ∈ (ℂ ∙ y) by rw [hsp_top]; trivial)
      have hxc : x = c • v k := by
        have hval := congr_arg Subtype.val hc
        change c • (y : E) = x at hval
        simpa only [v, dif_pos hex, y] using hval.symm
      rw [hxc]; exact Submodule.smul_mem _ c (Submodule.subset_span ⟨k, rfl⟩)
  have hspan_dense : (Submodule.span ℂ (Set.range v)).topologicalClosure = ⊤ :=
    eq_top_iff.mpr (by rw [← su11KFinite_dense ρ hρ_cont]; exact Submodule.topologicalClosure_mono hle_span)
  let qC (z : ℚ × ℚ) : ℂ := (z.1 : ℂ) + (z.2 : ℂ) * I
  let vecOf (c : ℤ →₀ (ℚ × ℚ)) : E := c.sum fun k z => qC z • v k
  have : Countable (ℤ →₀ (ℚ × ℚ)) :=
    Function.Injective.countable (f := fun c : ℤ →₀ (ℚ × ℚ) => c.support.image fun k => (k, c k)) fun c₁ c₂ h =>
      Finsupp.ext fun k => by
        dsimp only at h
        by_cases h1 : c₁ k = 0
        · by_cases h2 : c₂ k = 0
          · rw [h1, h2]
          · have hm : (k, c₂ k) ∈ c₁.support.image (fun j => (j, c₁ j)) := by
              rw [h]; exact Finset.mem_image.mpr ⟨k, Finsupp.mem_support_iff.mpr h2, rfl⟩
            obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp hm
            rcases Prod.mk.inj hjeq with ⟨rfl, _⟩
            exact absurd h1 (Finsupp.mem_support_iff.mp hj)
        · have hm : (k, c₁ k) ∈ c₂.support.image (fun j => (j, c₂ j)) := by
            rw [← h]; exact Finset.mem_image.mpr ⟨k, Finsupp.mem_support_iff.mpr h1, rfl⟩
          obtain ⟨j, _, hjeq⟩ := Finset.mem_image.mp hm
          rcases Prod.mk.inj hjeq with ⟨rfl, heq⟩; exact heq.symm
  refine ⟨⟨Set.range vecOf, Set.countable_range vecOf, ?_⟩⟩
  rw [Metric.dense_iff]; intro x ε hε
  have hmem : x ∈ (Submodule.span ℂ (Set.range v)).topologicalClosure := by rw [hspan_dense]; trivial
  obtain ⟨y, hy_span, hy_dist⟩ := Metric.mem_closure_iff.mp hmem (ε / 2) (half_pos hε)
  change y ∈ Submodule.span ℂ (Set.range v) at hy_span
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy_span
  obtain ⟨f, rfl⟩ := hy_span
  let N := f.support.card
  by_cases hN : N = 0
  · have hf0 : f = 0 := Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp hN)
    refine ⟨0, ?_, ⟨0, by simp [vecOf]⟩⟩
    simpa [hf0, dist_comm] using hy_dist.trans (half_lt_self hε)
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have hex_q (k : ℤ) : ∃ q : ℚ × ℚ, ‖qC q - f k‖ < ε / (2 * N * (‖v k‖ + 1)) :=
      exists_ratComplex_approx (f k) (ε / (2 * N * (‖v k‖ + 1))) (by positivity)
    choose qf hqf using hex_q
    let c : ℤ →₀ (ℚ × ℚ) := Finsupp.onFinset f.support (fun k => if k ∈ f.support then qf k else 0) (fun k hk => by
      by_contra hnot; exact hk (if_neg hnot))
    refine ⟨vecOf c, ?_, ⟨c, rfl⟩⟩
    have hdiff : ‖vecOf c - (f.sum fun k z => z • v k)‖ < ε / 2 := by
      have heq : vecOf c - (f.sum fun k z => z • v k) = ∑ k ∈ f.support, (qC (c k) - f k) • v k := by
        have hc_sub : c.support ⊆ f.support := Finsupp.support_onFinset_subset
        dsimp only [vecOf]
        rw [Finsupp.sum_of_support_subset c hc_sub _ (fun _ _ => by simp [qC]), Finsupp.sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by rw [sub_smul]
      rw [heq]
      calc ‖∑ k ∈ f.support, (qC (c k) - f k) • v k‖
          ≤ ∑ k ∈ f.support, ‖(qC (c k) - f k) • v k‖ := norm_sum_le _ _
        _ < ∑ _k ∈ f.support, (ε / (2 * N)) := Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (Nat.pos_of_ne_zero hN)) fun k hk => by
            have hck : c k = qf k := by simp only [c, Finsupp.onFinset_apply, if_pos hk]
            rw [hck, norm_smul]
            have h1 : ‖qC (qf k) - f k‖ * ‖v k‖ < (ε / (2 * N * (‖v k‖ + 1))) * (‖v k‖ + 1) := by
              have hq1 := hqf k
              calc ‖qC (qf k) - f k‖ * ‖v k‖ ≤ ‖qC (qf k) - f k‖ * (‖v k‖ + 1) :=
                    mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
                _ < (ε / (2 * N * (‖v k‖ + 1))) * (‖v k‖ + 1) :=
                    mul_lt_mul_of_pos_right hq1 (by positivity)
            have h2 : (ε / (2 * N * (‖v k‖ + 1))) * (‖v k‖ + 1) = ε / (2 * N) := by
              have hne : ‖v k‖ + 1 ≠ 0 := by positivity
              field_simp [hne]
            linarith
        _ = ε / 2 := by rw [Finset.sum_const, nsmul_eq_mul]; change (N : ℝ) * (ε / (2 * N)) = ε / 2; field_simp
    calc dist (vecOf c) x ≤ dist (vecOf c) (f.sum fun k z => z • v k) + dist (f.sum fun k z => z • v k) x := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add (by rwa [dist_eq_norm]) (by rwa [dist_comm])
      _ = ε := add_halves ε

/-- `TachyonicInducedL2 μ E` is separable whenever the fiber Hilbert space `E` is separable. -/
theorem tachyonInducedL2_separable (μ : ℝ) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E] :
    SeparableSpace (TachyonicInducedL2 μ E) := by
  have : BorelSpace TachyonChart := Prod.borelSpace
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  exact inferInstance

/-! ### Section 2: Topological Irreducibility & Exact `↔` Global Unitary Equivalence -/

/-- **Topological Irreducibility of Mackey-Induced Tachyonic Representations:** For EVERY `μ > 0`
and EVERY strongly continuous topologically irreducible unitary `SU(1, 1)` representation `(E, ρ)`,
the Mackey-induced representation `wignerTachyonicInducedRep μ hμ ρ hρ_cont` is topologically
irreducible on `PoincareCover = SL(2, ℂ) ⋉ ℝ^{1,3}`. -/
theorem wignerTachyonicInducedRep_isTopologicallyIrreducible {μ : ℝ} (hμ : 0 < μ)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (ρ : SU11 →* (E →ₗᵢ[ℂ] E)) (hρ_cont : ∀ v : E, Continuous fun h : SU11 => ρ h v)
    (hirr : IsUnitaryIrreducible ρ) :
    IsTopologicallyIrreducible (wignerTachyonicInducedRep μ hμ ρ hρ_cont) := by
  have : SeparableSpace E := su11_irred_separable ρ hρ_cont hirr
  refine ⟨(nontrivial_tachyonLp_iff hμ).mpr hirr.1, fun S hScl hSinv => ?_⟩
  have : CompleteSpace S := hScl.completeSpace_coe
  let Q : TachyonicInducedL2 μ E →L[ℂ] TachyonicInducedL2 μ E := S.starProjection
  have hQ_idem : Q ∘L Q = Q :=
    ContinuousLinearMap.ext fun v => Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem S v)
  have hQ_sa : ContinuousLinearMap.adjoint Q = Q := starProjection_selfAdj S
  have hQ_commU : ∀ g : PoincareCover,
      Q ∘L (wignerTachyonicInducedRep μ hμ ρ hρ_cont g).toContinuousLinearMap =
        (wignerTachyonicInducedRep μ hμ ρ hρ_cont g).toContinuousLinearMap ∘L Q :=
    (starProjection_comm_unitary (wignerTachyonicInducedRep μ hμ ρ hρ_cont) S).mp hSinv
  have hQ_commP : ∀ s : Set Momentum, MeasurableSet s →
      Q ∘L (wignerTachyonicInducedPVM μ hμ ρ hρ_cont).E s =
        (wignerTachyonicInducedPVM μ hμ ρ hρ_cont).E s ∘L Q :=
    fun s hs => proj_comm_pvm_of_invariant_tm (wignerTachyonicInducedPVM μ hμ ρ hρ_cont) S hScl hSinv hs
  obtain ⟨Q₀, hQ₀_comm, hQ_eq⟩ := tachyonic_intertwiner_eq_constMulCLM hμ hρ_cont hρ_cont Q hQ_commU hQ_commP
  have hQ₀_idem : Q₀ ∘L Q₀ = Q₀ := tachyonConstMulCLM_injective hμ (by rw [tachyonConstMulCLM_comp, ← hQ_eq, hQ_idem])
  have hQ₀_sa : ContinuousLinearMap.adjoint Q₀ = Q₀ :=
    tachyonConstMulCLM_injective hμ (by rw [← tachyonConstMulCLM_adjoint, ← hQ_eq, hQ_sa])
  obtain ⟨hcl₀, hproj₀⟩ := range_proj_eq hQ₀_idem hQ₀_sa
  have : CompleteSpace (LinearMap.range Q₀.toLinearMap) := hcl₀.completeSpace_coe
  rcases hirr.2 (LinearMap.range Q₀.toLinearMap) hcl₀
      ((starProjection_comm_unitary ρ _).mpr ((hproj₀ inferInstance).symm ▸ hQ₀_comm)) with hbot | htop
  · left
    have hQ₀0 : Q₀ = 0 := ContinuousLinearMap.ext fun v =>
      (Submodule.mem_bot ℂ).mp (hbot ▸ (⟨v, rfl⟩ : Q₀ v ∈ LinearMap.range Q₀.toLinearMap))
    have hQ0 : Q = 0 := by rw [hQ_eq, hQ₀0, tachyonConstMulCLM_zero]
    exact eq_bot_iff.mpr fun ψ hψ => by simpa [Q, hQ0] using (Submodule.starProjection_eq_self_iff.mpr hψ).symm
  · right
    have hQ₀1 : Q₀ = 1 := ContinuousLinearMap.ext fun v => by
      obtain ⟨w, hw⟩ : v ∈ LinearMap.range Q₀.toLinearMap := htop ▸ trivial
      change Q₀ v = v; rw [← hw]; exact congr_arg (fun L : E →L[ℂ] E => L w) hQ₀_idem
    have hQ1 : Q = 1 := by rw [hQ_eq, hQ₀1, tachyonConstMulCLM_one]
    exact eq_top_iff.mpr fun ψ _ => Submodule.starProjection_eq_self_iff.mp (congr_arg (fun L => L ψ) hQ1)

/-- **Exact `↔` Global `PoincareCover` Unitary Equivalence for Induced Tachyonic Reps:**
Two Mackey-induced tachyonic representations from strongly continuous unitary `SU(1, 1)`
representations on separable Hilbert spaces (with `Nontrivial E₁`) are globally unitarily
equivalent on `PoincareCover` if and only if `μ₁ = μ₂` and `ρ₁, ρ₂` are unitarily equivalent
`SU(1, 1)` representations. -/
theorem wignerTachyonicInducedRep_equiv_iff
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁] [SeparableSpace E₁] [Nontrivial E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂] [SeparableSpace E₂]
    (ρ₁ : SU11 →* (E₁ →ₗᵢ[ℂ] E₁)) (hρ₁ : ∀ v : E₁, Continuous fun h : SU11 => ρ₁ h v)
    (ρ₂ : SU11 →* (E₂ →ₗᵢ[ℂ] E₂)) (hρ₂ : ∀ v : E₂, Continuous fun h : SU11 => ρ₂ h v) :
    Nonempty (PoincareUnitaryEquiv (wignerTachyonicInducedRep μ₁ hμ₁ ρ₁ hρ₁)
        (wignerTachyonicInducedRep μ₂ hμ₂ ρ₂ hρ₂)) ↔
      μ₁ = μ₂ ∧ ∃ V : E₁ ≃ₗᵢ[ℂ] E₂, ∀ (h : SU11) (v : E₁), V (ρ₁ h v) = ρ₂ h (V v) := by
  constructor
  · rintro ⟨⟨W, hW⟩⟩
    have hμ_eq : μ₁ = μ₂ := by
      let P₁ := wignerTachyonicInducedPVM μ₁ hμ₁ ρ₁ hρ₁
      let P₂ := wignerTachyonicInducedPVM μ₂ hμ₂ ρ₂ hρ₂
      have hint1 := intertwines_pvm_of_unitaryEquiv_tm P₁ P₂ W hW (measurableSet_momentumOrbit (tachyonicRep μ₁))
      rw [wignerTachyonicInducedPVM_orbit μ₁ hμ₁ ρ₁ hρ₁] at hint1
      have hP₂_orb1 : P₂.E (momentumOrbit (tachyonicRep μ₁)) = 1 := ContinuousLinearMap.ext fun φ => by
        have h := congr_arg (fun L => L (W.symm φ)) hint1
        simpa [W.apply_symm_apply] using h.symm
      by_contra hne
      have hdisj : Disjoint (momentumOrbit (tachyonicRep μ₁)) (momentumOrbit (tachyonicRep μ₂)) :=
        Set.disjoint_left.mpr fun p hp₁ hp₂ => by
          rw [momentumOrbit_tachyonicRep hμ₁] at hp₁; rw [momentumOrbit_tachyonicRep hμ₂] at hp₂
          simp only [Set.mem_ofPred_eq] at hp₁ hp₂
          have hsq : μ₁ ^ 2 = μ₂ ^ 2 := by linarith
          exact hne (by nlinarith)
      have hinter := P₂.inter (measurableSet_momentumOrbit (tachyonicRep μ₁)) (measurableSet_momentumOrbit (tachyonicRep μ₂))
      rw [hdisj.inter_eq, P₂.empty, hP₂_orb1, wignerTachyonicInducedPVM_orbit μ₂ hμ₂ ρ₂ hρ₂] at hinter
      have hnt1 : Nontrivial (TachyonicInducedL2 μ₁ E₁) := (nontrivial_tachyonLp_iff hμ₁).mpr inferInstance
      obtain ⟨ψ, hψ⟩ := exists_ne (0 : TachyonicInducedL2 μ₁ E₁)
      have h0 : W ψ = 0 := by simpa using (congr_arg (fun L => L (W ψ)) hinter).symm
      exact hψ (W.injective (by rwa [map_zero]))
    subst hμ_eq
    have hW_U : ∀ g, W.toLinearIsometry.toContinuousLinearMap ∘L (wignerTachyonicInducedRep μ₁ hμ₁ ρ₁ hρ₁ g).toContinuousLinearMap =
        (wignerTachyonicInducedRep μ₁ hμ₁ ρ₂ hρ₂ g).toContinuousLinearMap ∘L W.toLinearIsometry.toContinuousLinearMap :=
      fun g => ContinuousLinearMap.ext fun ψ => hW g ψ
    have hW_P : ∀ s, MeasurableSet s →
        W.toLinearIsometry.toContinuousLinearMap ∘L (wignerTachyonicInducedPVM μ₁ hμ₁ ρ₁ hρ₁).E s =
          (wignerTachyonicInducedPVM μ₁ hμ₁ ρ₂ hρ₂).E s ∘L W.toLinearIsometry.toContinuousLinearMap :=
      fun s hs => intertwines_pvm_of_unitaryEquiv_tm (wignerTachyonicInducedPVM μ₁ hμ₁ ρ₁ hρ₁)
        (wignerTachyonicInducedPVM μ₁ hμ₁ ρ₂ hρ₂) W hW hs
    have hWs_int (g : PoincareCover) (φ : TachyonicInducedL2 μ₁ E₂) :
        W.symm (wignerTachyonicInducedRep μ₁ hμ₁ ρ₂ hρ₂ g φ) = wignerTachyonicInducedRep μ₁ hμ₁ ρ₁ hρ₁ g (W.symm φ) :=
      W.injective (by rw [W.apply_symm_apply, hW g (W.symm φ), W.apply_symm_apply])
    have hWs_U : ∀ g, W.symm.toLinearIsometry.toContinuousLinearMap ∘L (wignerTachyonicInducedRep μ₁ hμ₁ ρ₂ hρ₂ g).toContinuousLinearMap =
        (wignerTachyonicInducedRep μ₁ hμ₁ ρ₁ hρ₁ g).toContinuousLinearMap ∘L W.symm.toLinearIsometry.toContinuousLinearMap :=
      fun g => ContinuousLinearMap.ext fun φ => hWs_int g φ
    have hWs_P : ∀ s, MeasurableSet s →
        W.symm.toLinearIsometry.toContinuousLinearMap ∘L (wignerTachyonicInducedPVM μ₁ hμ₁ ρ₂ hρ₂).E s =
          (wignerTachyonicInducedPVM μ₁ hμ₁ ρ₁ hρ₁).E s ∘L W.symm.toLinearIsometry.toContinuousLinearMap :=
      fun s hs => intertwines_pvm_of_unitaryEquiv_tm (wignerTachyonicInducedPVM μ₁ hμ₁ ρ₂ hρ₂)
        (wignerTachyonicInducedPVM μ₁ hμ₁ ρ₁ hρ₁) W.symm hWs_int hs
    obtain ⟨V₀, hV₀_int, hW_eq⟩ := tachyonic_intertwiner_eq_constMulCLM hμ₁ hρ₁ hρ₂
      W.toLinearIsometry.toContinuousLinearMap hW_U hW_P
    obtain ⟨U₀, _, hWs_eq⟩ := tachyonic_intertwiner_eq_constMulCLM hμ₁ hρ₂ hρ₁
      W.symm.toLinearIsometry.toContinuousLinearMap hWs_U hWs_P
    have hVU : V₀ ∘L U₀ = 1 := tachyonConstMulCLM_injective hμ₁ (by
      rw [tachyonConstMulCLM_comp, ← hW_eq, ← hWs_eq, tachyonConstMulCLM_one]
      exact ContinuousLinearMap.ext fun φ => W.apply_symm_apply φ)
    have hUV : U₀ ∘L V₀ = 1 := tachyonConstMulCLM_injective hμ₁ (by
      rw [tachyonConstMulCLM_comp, ← hWs_eq, ← hW_eq, tachyonConstMulCLM_one]
      exact ContinuousLinearMap.ext fun ψ => W.symm_apply_apply ψ)
    have hV₀_norm (v : E₁) : ‖V₀ v‖ = ‖v‖ := by
      let B : Set TachyonChart := {true} ×ˢ tachyonBall μ₁
      have hBm : MeasurableSet B := (measurableSet_singleton true).prod measurableSet_ball
      obtain ⟨hBpos, hBfin⟩ := tachyonSheetBall_measure hμ₁ true
      have hW_ind : W (indicatorConstLp 2 hBm hBfin.ne v) = indicatorConstLp 2 hBm hBfin.ne (V₀ v) := Lp.ext (by
        have h1 : W (indicatorConstLp 2 hBm hBfin.ne v) = tachyonConstMulCLM μ₁ V₀ (indicatorConstLp 2 hBm hBfin.ne v) :=
          congr_arg (fun L => L (indicatorConstLp 2 hBm hBfin.ne v)) hW_eq
        rw [h1]
        filter_upwards [tachyonConstMulCLM_coeFn μ₁ V₀ (indicatorConstLp 2 hBm hBfin.ne v),
          indicatorConstLp_coeFn (p := 2) (hs := hBm) (hμs := hBfin.ne) (c := v),
          indicatorConstLp_coeFn (p := 2) (hs := hBm) (hμs := hBfin.ne) (c := V₀ v)] with x ha hb hc
        rw [ha, hb, hc]; by_cases hx : x ∈ B <;> simp [Set.indicator, hx])
      have hnorm := W.norm_map (indicatorConstLp 2 hBm hBfin.ne v)
      rw [hW_ind] at hnorm
      have hL : ‖indicatorConstLp 2 hBm hBfin.ne (V₀ v)‖ = ‖V₀ v‖ * (lorentzTachyonicMeasure μ₁ B).toReal ^ (2 : ℝ)⁻¹ := by
        simpa [Measure.real] using norm_indicatorConstLp (p := 2) (by norm_num) (by norm_num) (hs := hBm) (hμs := hBfin.ne) (c := V₀ v)
      have hR : ‖indicatorConstLp 2 hBm hBfin.ne v‖ = ‖v‖ * (lorentzTachyonicMeasure μ₁ B).toReal ^ (2 : ℝ)⁻¹ := by
        simpa [Measure.real] using norm_indicatorConstLp (p := 2) (by norm_num) (by norm_num) (hs := hBm) (hμs := hBfin.ne) (c := v)
      rw [hL, hR] at hnorm
      exact mul_right_cancel₀ (Real.rpow_pos_of_pos (ENNReal.toReal_pos hBpos.ne' hBfin.ne) _).ne' hnorm
    let V : E₁ ≃ₗᵢ[ℂ] E₂ :=
      { toLinearEquiv := LinearEquiv.ofLinearMap V₀.toLinearMap U₀.toLinearMap
          (LinearMap.ext fun w => congr_arg (fun L : E₂ →L[ℂ] E₂ => L w) hVU)
          (LinearMap.ext fun v => congr_arg (fun L : E₁ →L[ℂ] E₁ => L v) hUV)
        norm_map' := hV₀_norm }
    exact ⟨rfl, V, fun h v => congr_arg (fun L : E₁ →L[ℂ] E₂ => L v) (hV₀_int h)⟩
  · rintro ⟨rfl, V, hV⟩
    refine ⟨⟨tachyonConstMulLIE μ₁ V, fun g ψ => Lp.ext ?_⟩⟩
    filter_upwards [tachyonConstMulLIE_coeFn μ₁ V (wignerTachyonicInducedRep μ₁ hμ₁ ρ₁ hρ₁ g ψ),
      wignerTachyonicInducedRep_coeFn μ₁ hμ₁ ρ₁ hρ₁ g ψ,
      wignerTachyonicInducedRep_coeFn μ₁ hμ₁ ρ₂ hρ₂ g (tachyonConstMulLIE μ₁ V ψ),
      (measurePreserving_boostTachyon μ₁ g.rot⁻¹).quasiMeasurePreserving.ae_eq_comp
        (tachyonConstMulLIE_coeFn μ₁ V ψ)] with x h1 h2 h3 h4
    simp only [Function.comp_apply] at h4
    change (tachyonConstMulLIE μ₁ V (wignerTachyonicInducedRep μ₁ hμ₁ ρ₁ hρ₁ g ψ)) x =
      (wignerTachyonicInducedRep μ₁ hμ₁ ρ₂ hρ₂ g (tachyonConstMulLIE μ₁ V ψ)) x
    rw [h1, h2, h3, h4, map_smul, hV]

/-- **Exact `↔` Global `PoincareCover` Equivalence by `(μ, F : BargmannFamily)`:**
Two irreducible Mackey-induced tachyonic representations classified by `(μ₁, F₁)` and `(μ₂, F₂)`
are globally unitarily equivalent on `PoincareCover` if and only if `μ₁ = μ₂ ∧ F₁ = F₂`. -/
theorem wignerTachyonicInducedRep_bargmann_equiv_iff
    {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂]
    (ρ₁ : SU11 →* (E₁ →ₗᵢ[ℂ] E₁)) (hρ₁ : ∀ v : E₁, Continuous fun h : SU11 => ρ₁ h v)
    (hirr₁ : IsUnitaryIrreducible ρ₁)
    (ρ₂ : SU11 →* (E₂ →ₗᵢ[ℂ] E₂)) (hρ₂ : ∀ v : E₂, Continuous fun h : SU11 => ρ₂ h v)
    (hirr₂ : IsUnitaryIrreducible ρ₂)
    {F₁ F₂ : BargmannFamily}
    (e₁ : SU11GKUnitaryEquiv (su11IrredToGKModule ρ₁ hρ₁ hirr₁) (bargmannModel F₁))
    (e₂ : SU11GKUnitaryEquiv (su11IrredToGKModule ρ₂ hρ₂ hirr₂) (bargmannModel F₂)) :
    Nonempty (PoincareUnitaryEquiv (wignerTachyonicInducedRep μ₁ hμ₁ ρ₁ hρ₁)
        (wignerTachyonicInducedRep μ₂ hμ₂ ρ₂ hρ₂)) ↔
      μ₁ = μ₂ ∧ F₁ = F₂ := by
  have : SeparableSpace E₁ := su11_irred_separable ρ₁ hρ₁ hirr₁
  have : SeparableSpace E₂ := su11_irred_separable ρ₂ hρ₂ hirr₂
  have : Nontrivial E₁ := hirr₁.1
  rw [wignerTachyonicInducedRep_equiv_iff hμ₁ hμ₂ ρ₁ hρ₁ ρ₂ hρ₂,
    su11_unitary_equiv_iff_same_family ρ₁ hρ₁ hirr₁ ρ₂ hρ₂ hirr₂ e₁ e₂]

/-! ### Section 3: Concrete Realization of Every `(μ > 0, F : BargmannFamily)` -/

/-- **Surjectivity / Concrete Tachyonic `PoincareCover` Realization:**
EVERY pair `(μ > 0, F : BargmannFamily)` is realized by a concrete separable strongly continuous
topologically irreducible unitary `PoincareCover` representation concentrated on `T_μ`, Mackey-
induced from a concrete irreducible `SU(1, 1)` representation carrying `bargmannModel F`. -/
theorem wigner_tachyonic_orbit_realization {μ : ℝ} (hμ : 0 < μ) (F : BargmannFamily) :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E) (_ : CompleteSpace E) (_ : SeparableSpace E)
      (ρ : SU11 →* (E →ₗᵢ[ℂ] E)) (hρ_cont : ∀ v : E, Continuous fun h : SU11 => ρ h v)
      (hρ_irr : IsUnitaryIrreducible ρ),
      SeparableSpace (TachyonicInducedL2 μ E) ∧
      IsTopologicallyIrreducible (wignerTachyonicInducedRep μ hμ ρ hρ_cont) ∧
      (∀ ψ : TachyonicInducedL2 μ E, Continuous fun g : PoincareCover => wignerTachyonicInducedRep μ hμ ρ hρ_cont g ψ) ∧
      (snagCovariantMomentumPVM (wignerTachyonicInducedRep μ hμ ρ hρ_cont)
        (fun ψ => (wignerTachyonicInducedRep_strongly_continuous μ hμ ρ hρ_cont ψ).comp continuous_poincareTrans)).E
          (momentumOrbit (tachyonicRep μ)) = 1 ∧
      Nonempty (SU11GKUnitaryEquiv (su11IrredToGKModule ρ hρ_cont hρ_irr) (bargmannModel F)) := by
  obtain ⟨E, inst1, inst2, inst3, ρ, hρ_cont, hρ_irr, he⟩ := su11_bargmann_realization F
  have hsepE : SeparableSpace E := su11_irred_separable ρ hρ_cont hρ_irr
  exact ⟨E, inst1, inst2, inst3, hsepE, ρ, hρ_cont, hρ_irr,
    tachyonInducedL2_separable μ,
    wignerTachyonicInducedRep_isTopologicallyIrreducible hμ ρ hρ_cont hρ_irr,
    wignerTachyonicInducedRep_strongly_continuous μ hμ ρ hρ_cont,
    snag_wignerTachyonicInduced_orbit μ hμ ρ hρ_cont, he⟩

end TachyonicMackey
end
end SymmetryPhysics.Spacetime.Wigner
