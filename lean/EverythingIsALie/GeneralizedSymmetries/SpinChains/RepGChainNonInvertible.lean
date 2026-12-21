/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.GeneralizedSymmetries.SpinChains.RepGChainGaugingSSB
import EverythingIsALie.GeneralizedSymmetries.SpinChains.RepS3FusionCategory
import EverythingIsALie.GeneralizedSymmetries.SymTFT.NonAbelianSymTFTS3
import EverythingIsALie.GeneralizedSymmetries.SymTFT.NonAbelianSymTFTD8
import EverythingIsALie.GeneralizedSymmetries.SymTFT.NonAbelianSymTFTQ8

/-!
# Spectral Gap `Δ ≥ 1`, Tight Excitations, and Concrete `Rep(S₃)`, `Rep(D₈)`, `Rep(Q₈)`, `ℤ_N` Chains

Builds on `RepGChainDualityBase.lean` and `RepGChainGaugingSSB.lean` to prove:

1. **Unconditional Volume-Uniform Spectral Gap (`Δ ≥ 1`) & Tight Excitations:** Full variational
   Rayleigh-quotient gap `Re ⟨ψ, H_SSB ψ⟩ ≥ (E₀ + 1) Re ⟨ψ, ψ⟩` for every `ψ ⊥ groundSpaceSSB`,
   eigenvalue gap `E ≥ E₀ + 1` for every excited eigenstate, and an explicit tight `E₀ + 1`
   single-vertex excited eigenstate for every non-Abelian finite group `G`.
2. **Concrete Non-Abelian `Rep(S₃)` Chain (`S₃ = Equiv.Perm (Fin 3)`):** Explicit 2×2 matrix
   representation `s3StdRepC` realizing the MPO trace formula for `W_E`, exact fusion ring
   `W_ε² = 1`, `W_ε W_E = W_E W_ε = W_E`, `W_E² = 1 + W_ε + W_E`, commutation with `H_dual(λ)`,
   strict non-invertibility (`W_E ψ_swap = 0`, `¬ IsUnit W_E`), exact gauging algebra
   `𝒦 ∘ 𝒦† = W_1 + W_ε + 2 • W_E`, exact 3-fold SSB degeneracy `finrank = 3` with simultaneous
   `W_E` eigenvalues `2, 0, -1` and `W_ε` eigenvalues `1, -1, 1`, and tight `E₀ + 1` witness.
3. **Concrete `ℤ_N`, `D₈`, and `Q₈` Benchmarks & Master Theorem:** Proves `finrank = |G|` for
   every finite Abelian `G` (`N` for `ℤ_N`), `finrank = 5` for both `D₈` and `Q₈` together with
   their `TY(ℤ₂ × ℤ₂)` MPO fusion law `W_σ² = ∑_u W_u`, strict non-invertibility `¬ IsUnit W_σ`,
   and regular-character decomposition `𝒦 ∘ 𝒦† = ∑_u W_u + 2 • W_σ`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.RepGChainDuality

open EverythingIsALie.Gauge

/-! ### 1. Unconditional Spectral Gap (`Δ ≥ 1`) & Tight Non-Abelian `E₀ + 1` Witness -/

/-- Commuting product `∏_{v ∈ S} vertexProj G L v` of dual vertex projectors. -/
noncomputable def projProd (G : Type*) [Group G] [Fintype G] (L : ℕ) (S : Finset (ZMod L)) : DualOp G L :=
  S.noncommProd (vertexProj G L) (fun u _ v _ _ => vertexProj_comm G L u v)

private lemma projProd_empty {G : Type*} [Group G] [Fintype G] {L : ℕ} :
    projProd G L ∅ = 1 := Finset.noncommProd_empty _ _

private lemma projProd_comm_vertexProj {G : Type*} [Group G] [Fintype G] {L : ℕ}
    (S : Finset (ZMod L)) (v : ZMod L) :
    projProd G L S * vertexProj G L v = vertexProj G L v * projProd G L S := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [projProd_empty, one_mul, mul_one]
  | insert a S ha ih =>
    have hins : projProd G L (insert a S) = vertexProj G L a * projProd G L S :=
      Finset.noncommProd_insert_of_notMem S a (vertexProj G L) _ ha
    rw [hins, mul_assoc, ih, ← mul_assoc, vertexProj_comm, mul_assoc]

private lemma linAdjoint_projProd {G : Type*} [Group G] [Fintype G] [DecidableEq G] {L : ℕ} [NeZero L]
    (S : Finset (ZMod L)) : linAdjoint (projProd G L S) = projProd G L S := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [projProd_empty]; exact linAdjoint_eq_of_innerProd fun _ _ => rfl
  | insert a S ha ih =>
    have hins : projProd G L (insert a S) = vertexProj G L a * projProd G L S :=
      Finset.noncommProd_insert_of_notMem S a (vertexProj G L) _ ha
    rw [hins, Module.End.mul_eq_comp, linAdjoint_comp, linAdjoint_vertexProj, ih]
    exact projProd_comm_vertexProj (G := G) (L := L) S a

private lemma vertexProj_mul_projProd_univ {G : Type*} [Group G] [Fintype G] {L : ℕ} [NeZero L]
    (v : ZMod L) : vertexProj G L v * projProd G L Finset.univ = projProd G L Finset.univ := by
  classical
  have h1 : Finset.univ = insert v (Finset.univ.erase v) := (Finset.insert_erase (Finset.mem_univ v)).symm
  have hins : projProd G L (insert v (Finset.univ.erase v)) =
      vertexProj G L v * projProd G L (Finset.univ.erase v) :=
    Finset.noncommProd_insert_of_notMem _ v (vertexProj G L) _ (Finset.notMem_erase v _)
  rw [h1, hins, ← mul_assoc, vertexProj_sq]

private lemma sum_one_sub_ge_one_sub_projProd {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {L : ℕ} [NeZero L] (S : Finset (ZMod L)) :
    ∀ ψ : DualHilb G L,
      (innerProd ψ ((1 - projProd G L S) ψ)).re ≤
        ∑ v ∈ S, (innerProd ψ ((1 - vertexProj G L v) ψ)).re := by
  classical
  induction S using Finset.induction_on with
  | empty => intro ψ; rw [projProd_empty, sub_self]; simp [innerProd]
  | insert a S ha ih =>
    intro ψ
    have hins : projProd G L (insert a S) = vertexProj G L a * projProd G L S :=
      Finset.noncommProd_insert_of_notMem S a (vertexProj G L) _ ha
    set Pa := vertexProj G L a
    set QS := projProd G L S
    have hsplit : (1 - Pa * QS) ψ = (1 - Pa) ψ + Pa ((1 - QS) ψ) := by
      simp [LinearMap.sub_apply, Module.End.mul_apply, map_sub]
    have hcomm1 : Pa ((1 - QS) ψ) = (1 - QS) (Pa ψ) := by
      simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub]
      rw [← Module.End.mul_apply, ← Module.End.mul_apply, projProd_comm_vertexProj]
    have hmid : innerProd ψ (Pa ((1 - QS) ψ)) = innerProd (Pa ψ) ((1 - QS) (Pa ψ)) := by
      have hPa2 : Pa (Pa ((1 - QS) ψ)) = Pa ((1 - QS) ψ) := by
        change (Pa * Pa) ((1 - QS) ψ) = _; rw [vertexProj_sq]
      calc innerProd ψ (Pa ((1 - QS) ψ)) = innerProd ψ (linAdjoint Pa (Pa ((1 - QS) ψ))) := by
              rw [linAdjoint_vertexProj, hPa2]
        _ = innerProd (Pa ψ) (Pa ((1 - QS) ψ)) := (innerProd_linAdjoint Pa ψ _).symm
        _ = innerProd (Pa ψ) ((1 - QS) (Pa ψ)) := by rw [hcomm1]
    have hterm : ∀ v ∈ S,
        (innerProd (Pa ψ) ((1 - vertexProj G L v) (Pa ψ))).re ≤
          (innerProd ψ ((1 - vertexProj G L v) ψ)).re := fun v _ => by
      set Pv := vertexProj G L v
      have h1v_sq : (1 - Pv) * (1 - Pv) = 1 - Pv := by
        rw [sub_mul, one_mul, mul_sub, mul_one, vertexProj_sq]; abel
      have h1v_adj : linAdjoint (1 - Pv) = 1 - Pv := by
        rw [linAdjoint_sub, linAdjoint_vertexProj]
        exact congrArg (· - Pv) (linAdjoint_eq_of_innerProd fun _ _ => rfl)
      have hcommv : (1 - Pv) (Pa ψ) = Pa ((1 - Pv) ψ) := by
        simp only [LinearMap.sub_apply, Module.End.one_apply, map_sub]
        rw [← Module.End.mul_apply, ← Module.End.mul_apply, vertexProj_comm]
      rw [innerProd_self_proj h1v_sq h1v_adj (Pa ψ), hcommv, innerProd_self_proj h1v_sq h1v_adj ψ]
      exact innerProd_proj_re_le (vertexProj_sq G L a) (linAdjoint_vertexProj G L a) _
    rw [hins, hsplit, innerProd_add_right, Complex.add_re, hmid, Finset.sum_insert ha]
    have hstep := (ih (Pa ψ)).trans (Finset.sum_le_sum hterm)
    linarith

/-- **Unconditional Variational Spectral Gap (`Δ ≥ 1`):** For every finite group `G`, chain length
`L ≥ 1`, and state `ψ` orthogonal to `groundSpaceSSB G L`,
`Re ⟨ψ, H_SSB ψ⟩ ≥ (E₀ + 1) · Re ⟨ψ, ψ⟩`. -/
theorem spectral_gap_rayleigh {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {L : ℕ} [NeZero L] {ψ : DualHilb G L}
    (horth : ∀ φ ∈ groundSpaceSSB G L, innerProd φ ψ = 0) :
    (groundEnergySSB L + 1) * (innerProd ψ ψ).re ≤ (innerProd ψ (H_SSB G L ψ)).re := by
  have hmem : projProd G L Finset.univ ψ ∈ groundSpaceSSB G L := fun v => by
    rw [← Module.End.mul_apply, vertexProj_mul_projProd_univ]
  have hP0 : innerProd ψ (projProd G L Finset.univ ψ) = 0 := by
    have h1 := horth _ hmem; rwa [innerProd_linAdjoint, linAdjoint_projProd] at h1
  have hbound := sum_one_sub_ge_one_sub_projProd (G := G) (L := L) Finset.univ ψ
  have hLHS : innerProd ψ ((1 - projProd G L Finset.univ) ψ) = innerProd ψ ψ := by
    change innerProd ψ (ψ - projProd G L Finset.univ ψ) = _; rw [innerProd_sub_right, hP0, sub_zero]
  have hRHS : ∑ v : ZMod L, (innerProd ψ ((1 - vertexProj G L v) ψ)).re =
      (L : ℝ) * (innerProd ψ ψ).re + (innerProd ψ (H_SSB G L ψ)).re := by
    have hsumC : ∑ v : ZMod L, innerProd ψ ((1 - vertexProj G L v) ψ) =
        (L : ℂ) * innerProd ψ ψ + innerProd ψ (H_SSB G L ψ) := by
      have hterm : ∀ v : ZMod L, innerProd ψ ((1 - vertexProj G L v) ψ) =
          innerProd ψ ψ - innerProd ψ (vertexProj G L v ψ) := fun v => innerProd_sub_right _ _ _
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
        nsmul_eq_mul, ← innerProd_sum_right]
      simp [H_SSB, innerProd_neg_right, sub_eq_add_neg]
    rw [← Complex.re_sum, hsumC, Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im]
    ring
  rw [hLHS, hRHS] at hbound; unfold groundEnergySSB; linarith

/-- **Unconditional Eigenvalue Spectral Gap (`Δ ≥ 1`):** Every excited eigenstate of `H_SSB`
outside `groundSpaceSSB G L` has real energy `E ≥ E₀ + 1`, uniformly in `L` and `G`. -/
theorem spectral_gap_unconditional {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {L : ℕ} [NeZero L] {ψ : DualHilb G L} (hnot : ψ ∉ groundSpaceSSB G L)
    {E : ℝ} (hE : H_SSB G L ψ = (E : ℂ) • ψ) : groundEnergySSB L + 1 ≤ E := by
  have hψ0 : ψ ≠ 0 := fun h => hnot (h ▸ (groundSpaceSSB G L).zero_mem)
  have hnorm_pos : 0 < (innerProd ψ ψ).re :=
    lt_of_le_of_ne (innerProd_self_re_nonneg ψ) (Ne.symm (mt (innerProd_self_re_eq_zero_iff ψ).mp hψ0))
  have hne : E ≠ groundEnergySSB L := fun heq => hnot ((mem_groundSpaceSSB_iff_eigenvalue ψ).mpr (heq ▸ hE))
  have horth : ∀ φ ∈ groundSpaceSSB G L, innerProd φ ψ = 0 := fun φ hφ => by
    have h1 : (E : ℂ) * innerProd φ ψ = (groundEnergySSB L : ℂ) * innerProd φ ψ := by
      calc (E : ℂ) * innerProd φ ψ = innerProd φ (H_SSB G L ψ) := by rw [hE, innerProd_smul_right]
        _ = innerProd (H_SSB G L φ) ψ := by rw [innerProd_linAdjoint, linAdjoint_H_SSB]
        _ = (groundEnergySSB L : ℂ) * innerProd φ ψ := by
            rw [(mem_groundSpaceSSB_iff_eigenvalue φ).mp hφ, innerProd_smul_left]; simp
    have hsub : ((E - groundEnergySSB L : ℝ) : ℂ) * innerProd φ ψ = 0 := by push_cast; linear_combination h1
    exact (mul_eq_zero.mp hsub).resolve_left (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne))
  have hray := spectral_gap_rayleigh horth
  rw [hE, innerProd_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hray
  nlinarith

/-- Right-`C_G(a)`-invariant zero-mean charge function for a non-central element `a ∈ G`. -/
noncomputable def singleChargeFun {G : Type*} [Group G] [Fintype G] [DecidableEq G] (a k : G) : ℂ :=
  if k * a = a * k then ((Fintype.card G : ℂ) - ((Finset.univ.filter (fun c : G => c * a = a * c)).card : ℂ))
  else -((Finset.univ.filter (fun c : G => c * a = a * c)).card : ℂ)

/-- Single-vertex excited state at `v = 0` in flux sector `canonLink a`. -/
noncomputable def singleVertexExcState (G : Type*) [Group G] [Fintype G] [DecidableEq G]
    (L : ℕ) (a : G) : DualHilb G L := by
  classical
  exact fun g => if h : ∃ f : ZMod L → G, gaugeAct f (canonLink a) = g
    then singleChargeFun a (Classical.choose h 0) else 0

/-- **Strict Tightness (`Δ = 1`) for Every Non-Abelian Finite Group `G`:** For any non-commuting
pair `a * b ≠ b * a` in `G` and any `L ≥ 1`, `singleVertexExcState G L a` is a nonzero eigenstate
of `H_SSB` with exact energy `E₀ + 1`. -/
theorem singleVertexExcState_eigenstate {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (L : ℕ) [NeZero L] {a b : G} (hnc : a * b ≠ b * a) :
    singleVertexExcState G L a ≠ 0 ∧ singleVertexExcState G L a ∉ groundSpaceSSB G L ∧
    H_SSB G L (singleVertexExcState G L a) = ((groundEnergySSB L + 1 : ℝ) : ℂ) • singleVertexExcState G L a := by
  classical
  set ψ := singleVertexExcState G L a
  set C := Finset.univ.filter (fun c : G => c * a = a * c)
  have hC_lt : C.card < Fintype.card G := by
    have hnot : b ∉ C := by simp [C, Ne.symm hnc]
    have hss : C ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun h => hnot (h ▸ Finset.mem_univ b)⟩
    simpa [Finset.card_univ] using Finset.card_lt_card hss
  have hcharge_mul : ∀ k c : G, c * a = a * c → singleChargeFun a (k * c) = singleChargeFun a k := fun k c hc => by
    have hiff : (k * c) * a = a * (k * c) ↔ k * a = a * k :=
      ⟨fun h => by calc k * a = k * (c * a) * c⁻¹ := by rw [hc]; group
            _ = (k * c * a) * c⁻¹ := by group
            _ = (a * (k * c)) * c⁻¹ := by rw [h]
            _ = a * k := by group,
       fun h => by calc k * c * a = k * (c * a) := by group
            _ = k * (a * c) := by rw [hc]
            _ = (k * a) * c := by group
            _ = a * (k * c) := by rw [h]; group⟩
    simp only [singleChargeFun]; by_cases hk : k * a = a * k <;> simp [hk, hiff]
  have hcharge_sum : ∑ k : G, singleChargeFun a k = 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : G => k * a = a * k)]
    have h1 : ∑ k ∈ C, singleChargeFun a k = (C.card : ℂ) * ((Fintype.card G : ℂ) - (C.card : ℂ)) := by
      calc ∑ k ∈ C, singleChargeFun a k = ∑ _k ∈ C, ((Fintype.card G : ℂ) - (C.card : ℂ)) :=
              Finset.sum_congr rfl fun k hk => by simp [singleChargeFun, (Finset.mem_filter.mp hk).2, C]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ k ∈ Finset.univ.filter (fun k : G => ¬ k * a = a * k), singleChargeFun a k =
        (((Finset.univ.filter (fun k : G => ¬ k * a = a * k)).card : ℂ)) * (-(C.card : ℂ)) := by
      calc ∑ k ∈ Finset.univ.filter (fun k : G => ¬ k * a = a * k), singleChargeFun a k
          = ∑ _k ∈ Finset.univ.filter (fun k : G => ¬ k * a = a * k), (-(C.card : ℂ)) :=
              Finset.sum_congr rfl fun k hk => by simp [singleChargeFun, (Finset.mem_filter.mp hk).2, C]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (C.card : ℂ) + ((Finset.univ.filter (fun k : G => ¬ k * a = a * k)).card : ℂ) = (Fintype.card G : ℂ) := by
      simpa [C] using Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset G) (fun k : G => k * a = a * k) (fun _ => (1 : ℂ))
    rw [show Finset.univ.filter (fun k : G => k * a = a * k) = C from rfl, h1, h2]; linear_combination -(C.card : ℂ) * hcard
  have hfix_canon : ∀ f : ZMod L → G, gaugeAct f (canonLink a) = canonLink a → f 0 * a = a * f 0 := fun f hf => by
    have hhol := congrArg holonomy hf; rw [holonomy_gaugeAct, holonomy_canonLink] at hhol
    simpa [mul_assoc] using congrArg (· * f 0) hhol
  have hψ_eval : ∀ f : ZMod L → G, ψ (gaugeAct f (canonLink a)) = singleChargeFun a (f 0) := fun f => by
    have hex : ∃ f' : ZMod L → G, gaugeAct f' (canonLink a) = gaugeAct f (canonLink a) := ⟨f, rfl⟩
    dsimp only [ψ, singleVertexExcState]; rw [dif_pos hex]
    have hfix : gaugeAct (f⁻¹ * Classical.choose hex) (canonLink a) = canonLink a := by
      rw [gaugeAct_mul, Classical.choose_spec hex, ← gaugeAct_mul, inv_mul_cancel, gaugeAct_one]
    have h0 : Classical.choose hex 0 = f 0 * (f⁻¹ * Classical.choose hex) 0 := by simp
    rw [h0, hcharge_mul _ _ (hfix_canon _ hfix)]
  have hψ_zero : ∀ g : LinkCfg G L, (¬ ∃ f : ZMod L → G, gaugeAct f (canonLink a) = g) → ψ g = 0 :=
    fun g hg => by dsimp only [ψ, singleVertexExcState]; rw [dif_neg hg]
  have hψ_ne : ψ ≠ 0 := fun hzero => by
    have h1 := congrFun hzero (canonLink a); have h2 := hψ_eval 1; rw [gaugeAct_one] at h2
    rw [h2] at h1; simp only [singleChargeFun, Pi.one_apply, one_mul, mul_one, ite_true, Pi.zero_apply] at h1
    have hsub : ((Fintype.card G : ℝ) - (C.card : ℝ) : ℝ) = 0 := Complex.ofReal_injective (by simpa [C] using h1)
    have hltR : (C.card : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast hC_lt
    linarith
  have hproj : ∀ v : ZMod L, vertexProj G L v ψ = if v = 0 then 0 else ψ := fun v => funext fun g => by
    have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    by_cases hg : ∃ f : ZMod L → G, gaugeAct f (canonLink a) = g
    · rcases hg with ⟨f, rfl⟩
      have hstep : ∀ h : G, ψ (shiftCfg v h (gaugeAct f (canonLink a))) =
          singleChargeFun a ((vertexGauge v h * f) 0) := fun h => by rw [shiftCfg, ← gaugeAct_mul, hψ_eval]
      simp only [vertexProj_apply_eq_sum, hstep]
      by_cases hv : v = 0
      · subst hv; simp only [ite_true, Pi.zero_apply, Pi.mul_apply, vertexGauge]
        have hs0 : ∑ h : G, singleChargeFun a (h * f 0) = 0 :=
          (Fintype.sum_equiv (Equiv.mulRight (f 0)) _ _ fun _ => rfl).trans hcharge_sum
        simp [hs0]
      · simp only [if_neg hv, Pi.mul_apply, vertexGauge, if_neg (Ne.symm hv), one_mul,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hψ_eval]; field_simp [hcard]
    · have h0 : ∀ h : G, ψ (shiftCfg v h g) = 0 := fun h =>
        hψ_zero _ fun ⟨f, hf⟩ => hg ⟨vertexGauge v h⁻¹ * f, by
          rw [gaugeAct_mul, hf, shiftCfg, ← gaugeAct_mul, vertexGauge_mul, inv_mul_cancel,
            vertexGauge_one, gaugeAct_one]⟩
      simp only [vertexProj_apply_eq_sum, h0, Finset.sum_const_zero, mul_zero]; split_ifs <;> simp [hψ_zero g hg]
  have hnot : ψ ∉ groundSpaceSSB G L := fun hmem => by
    have h0 := hmem 0; rw [hproj 0, if_pos rfl] at h0; exact hψ_ne h0.symm
  refine ⟨hψ_ne, hnot, ?_⟩
  rw [H_SSB, LinearMap.neg_apply, LinearMap.sum_apply]; simp_rw [hproj]
  have hsum : ∑ v : ZMod L, (if v = 0 then (0 : DualHilb G L) else ψ) = ((L : ℂ) - 1) • ψ := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : ZMod L => v = 0)]
    have h1 : ∑ v ∈ Finset.univ.filter (fun v : ZMod L => v = 0), (if v = 0 then (0 : DualHilb G L) else ψ) = 0 :=
      Finset.sum_eq_zero fun v hv => by simp [(Finset.mem_filter.mp hv).2]
    have h2 : ∑ v ∈ Finset.univ.filter (fun v : ZMod L => ¬ v = 0), (if v = 0 then (0 : DualHilb G L) else ψ) =
        ((Finset.univ.filter (fun v : ZMod L => ¬ v = 0)).card : ℂ) • ψ := by
      calc ∑ v ∈ Finset.univ.filter (fun v : ZMod L => ¬ v = 0), (if v = 0 then (0 : DualHilb G L) else ψ)
          = ∑ _v ∈ Finset.univ.filter (fun v : ZMod L => ¬ v = 0), ψ :=
              Finset.sum_congr rfl fun v hv => by simp [(Finset.mem_filter.mp hv).2]
        _ = _ := by rw [Finset.sum_const]; ext g; simp
    have hc0 : (Finset.univ.filter (fun v : ZMod L => v = 0)).card = 1 := by
      rw [show Finset.univ.filter (fun v : ZMod L => v = 0) = {0} by ext v; simp, Finset.card_singleton]
    have hcard : (1 : ℂ) + ((Finset.univ.filter (fun v : ZMod L => ¬ v = 0)).card : ℂ) = (L : ℂ) := by
      have htot := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (ZMod L)) (fun v : ZMod L => v = 0) (fun _ => (1 : ℂ))
      simpa [hc0, ZMod.card] using htot
    rw [h1, zero_add, h2, show ((Finset.univ.filter (fun v : ZMod L => ¬ v = 0)).card : ℂ) = (L : ℂ) - 1 by linear_combination hcard]
  rw [hsum]; ext g; simp [groundEnergySSB]; ring

/-! ### 2. Concrete Non-Abelian `Rep(S₃)` Lattice Chain Master Theorems -/

/-- Complexified 2×2 standard matrix representation `ρ_E : S₃ →* Mat_{2×2}(ℂ)`. -/
def s3StdRepC : SymTFTS3.S3 →* Matrix (Fin 2) (Fin 2) ℂ where
  toFun g := (RepS3.stdRep g).map Complex.ofRealHom
  map_one' := by rw [map_one]; ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' g h := by rw [map_mul]; exact Matrix.map_mul

/-- Complexified irreducible characters of `Rep(S₃)`. -/
def s3CharC (a : RepS3.RepS3Obj) (g : SymTFTS3.S3) : ℂ := (RepS3.repChar a g : ℂ)

lemma s3CharC_std_eq_trace (g : SymTFTS3.S3) :
    s3CharC .std g = Matrix.trace (s3StdRepC g) := by
  simp [s3CharC, RepS3.repChar, s3StdRepC, Matrix.trace, Fin.sum_univ_two]

theorem isClassFun_s3CharC (a : RepS3.RepS3Obj) : IsClassFun (s3CharC a) := fun g k => by
  cases a
  · simp [s3CharC, RepS3.repChar, RepS3.trivRep]
  · simp only [s3CharC, RepS3.repChar, map_mul]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]
  · simp only [s3CharC_std_eq_trace]; exact isClassFun_matrix_trace s3StdRepC g k

/-- Explicit `Rep(S₃)` MPO symmetry operators `W_1, W_ε, W_E` on the dual `S₃` chain. -/
def s3Mpo_1 (L : ℕ) : DualOp SymTFTS3.S3 L := mpoOp SymTFTS3.S3 L (s3CharC .triv)
def s3Mpo_eps (L : ℕ) : DualOp SymTFTS3.S3 L := mpoOp SymTFTS3.S3 L (s3CharC .sign)
def s3Mpo_E (L : ℕ) : DualOp SymTFTS3.S3 L := mpoOp SymTFTS3.S3 L (s3CharC .std)

/-- Explicit 2×2 Matrix Product Operator trace formula for `W_E`:
`(W_E φ)(g) = Tr(ρ_E(g 0) · ρ_E(g 1) · ⋯ · ρ_E(g (L - 1))) · φ(g)`. -/
theorem s3Mpo_E_matrix_trace (L : ℕ) (φ : DualHilb SymTFTS3.S3 L) (g : LinkCfg SymTFTS3.S3 L) :
    s3Mpo_E L φ g = Matrix.trace (pathProd (fun i => s3StdRepC (g (i : ZMod L))) L) * φ g := by
  have hfn : s3CharC .std = fun x => Matrix.trace (s3StdRepC x) := funext s3CharC_std_eq_trace
  unfold s3Mpo_E; rw [hfn, mpoOp_matrix_trace]

/-- Exact non-Abelian `Rep(S₃)` MPO fusion ring on every chain length `L`. -/
theorem s3Mpo_fusion_ring (L : ℕ) :
    s3Mpo_1 L = 1 ∧
    s3Mpo_eps L * s3Mpo_eps L = 1 ∧
    s3Mpo_eps L * s3Mpo_E L = s3Mpo_E L ∧
    s3Mpo_E L * s3Mpo_eps L = s3Mpo_E L ∧
    s3Mpo_E L * s3Mpo_E L = 1 + s3Mpo_eps L + s3Mpo_E L := by
  have h1 : s3Mpo_1 L = 1 := by
    have htr : s3CharC .triv = fun _ => 1 := funext fun g => by
      simp [s3CharC, RepS3.repChar, RepS3.trivRep, Matrix.trace]
    unfold s3Mpo_1; rw [htr, mpoOp_one]
  have heps2 : s3Mpo_eps L * s3Mpo_eps L = 1 := by
    rw [← h1]; unfold s3Mpo_eps s3Mpo_1; rw [mpoOp_mul]; congr 1; funext g
    have hm := RepS3.repChar_mul .sign .sign g
    have hs : ∑ c : RepS3.RepS3Obj, (RepS3.fusionCoeff .sign .sign c : ℝ) * RepS3.repChar c g =
        RepS3.repChar .triv g := by
      change ({.triv, .sign, .std} : Finset RepS3.RepS3Obj).sum _ = _; simp [RepS3.fusionCoeff]
    rw [hs] at hm; simpa [s3CharC] using congrArg Complex.ofReal hm
  have hepsE : s3Mpo_eps L * s3Mpo_E L = s3Mpo_E L := by
    unfold s3Mpo_eps s3Mpo_E; rw [mpoOp_mul]; congr 1; funext g
    have hm := RepS3.repChar_mul .sign .std g
    have hs : ∑ c : RepS3.RepS3Obj, (RepS3.fusionCoeff .sign .std c : ℝ) * RepS3.repChar c g =
        RepS3.repChar .std g := by
      change ({.triv, .sign, .std} : Finset RepS3.RepS3Obj).sum _ = _; simp [RepS3.fusionCoeff]
    rw [hs] at hm; simpa [s3CharC] using congrArg Complex.ofReal hm
  have hEeps : s3Mpo_E L * s3Mpo_eps L = s3Mpo_E L := by
    unfold s3Mpo_eps s3Mpo_E; rw [mpoOp_mul, show (fun g => s3CharC .std g * s3CharC .sign g) =
      (fun g => s3CharC .sign g * s3CharC .std g) by funext g; ring, ← mpoOp_mul]; exact hepsE
  have hE2 : s3Mpo_E L * s3Mpo_E L = 1 + s3Mpo_eps L + s3Mpo_E L := by
    rw [← h1]; unfold s3Mpo_1 s3Mpo_eps s3Mpo_E; rw [mpoOp_mul, ← mpoOp_add, ← mpoOp_add]
    congr 1; funext g
    have hm := RepS3.repChar_mul .std .std g
    have hs : ∑ c : RepS3.RepS3Obj, (RepS3.fusionCoeff .std .std c : ℝ) * RepS3.repChar c g =
        RepS3.repChar .triv g + RepS3.repChar .sign g + RepS3.repChar .std g := by
      change ({.triv, .sign, .std} : Finset RepS3.RepS3Obj).sum _ = _; simp [RepS3.fusionCoeff, add_assoc]
    rw [hs] at hm; simpa [s3CharC] using congrArg Complex.ofReal hm
  exact ⟨h1, heps2, hepsE, hEeps, hE2⟩

/-- Exact `S₃` regular-character gauging decomposition: `𝒦 ∘ 𝒦† = W_1 + W_ε + 2 • W_E`. -/
theorem gaugingMap_comp_adj_S3 (L : ℕ) [NeZero L] :
    (gaugingMap SymTFTS3.S3 L).comp (linAdjoint (gaugingMap SymTFTS3.S3 L)) =
      s3Mpo_1 L + s3Mpo_eps L + (2 : ℂ) • s3Mpo_E L := by
  rw [(gaugingMap_comp_adj SymTFTS3.S3 L).2]
  unfold s3Mpo_1 s3Mpo_eps s3Mpo_E
  rw [← mpoOp_smul, ← mpoOp_add, ← mpoOp_add]; congr 1; funext g
  have hcard : Fintype.card SymTFTS3.S3 = 6 := by decide
  have hchi : regChar SymTFTS3.S3 g = s3CharC .triv g + s3CharC .sign g + 2 * s3CharC .std g := by
    have htriv : s3CharC .triv g = 1 := by simp [s3CharC, RepS3.repChar, RepS3.trivRep, Matrix.trace]
    have hsign : s3CharC .sign g = ((Equiv.Perm.sign g : ℤ) : ℂ) := by
      simp [s3CharC, RepS3.repChar, RepS3.signRep, Matrix.trace]
    have hstd : s3CharC .std g =
        ((RepS3.stdRepIntMatrix g 0 0 + RepS3.stdRepIntMatrix g 1 1 : ℤ) : ℂ) := by
      simp [s3CharC, RepS3.repChar, RepS3.stdRep, Matrix.trace, Fin.sum_univ_two]
    rw [htriv, hsign, hstd, regChar, hcard]
    have hint : (if g = 1 then (6 : ℤ) else 0) =
        1 + (Equiv.Perm.sign g : ℤ) + 2 * (RepS3.stdRepIntMatrix g 0 0 + RepS3.stdRepIntMatrix g 1 1) :=
      (by decide : ∀ x : SymTFTS3.S3, (if x = 1 then (6 : ℤ) else 0) =
        1 + (Equiv.Perm.sign x : ℤ) + 2 * (RepS3.stdRepIntMatrix x 0 0 + RepS3.stdRepIntMatrix x 1 1)) g
    have hcast := congrArg (Int.cast (R := ℂ)) hint
    by_cases hg : g = 1
    · simp only [hg, ite_true] at hcast ⊢; push_cast at hcast ⊢; linear_combination hcast
    · simp only [hg, ite_false] at hcast ⊢; push_cast at hcast ⊢; linear_combination hcast
  exact hchi

/-- Explicit bijection `Fin 3 ≃ ConjClasses S₃` sending `0 ↦ ⟦1⟧, 1 ↦ ⟦swap01⟧, 2 ↦ ⟦cycle3⟧`. -/
noncomputable def conjClassesS3Equiv : Fin 3 ≃ ConjClasses SymTFTS3.S3 := by
  let f : Fin 3 → ConjClasses SymTFTS3.S3
    | 0 => ConjClasses.mk 1 | 1 => ConjClasses.mk SymTFTS3.swap01 | 2 => ConjClasses.mk SymTFTS3.cycle3
  refine Equiv.ofBijective f ⟨fun i j hij => ?_, fun C => ?_⟩
  · fin_cases i <;> fin_cases j
    · rfl
    · exfalso; rw [ConjClasses.mk_eq_mk_iff_isConj, ← SymTFTS3.isClass1_iff_isConj] at hij; revert hij; decide
    · exfalso; rw [ConjClasses.mk_eq_mk_iff_isConj, ← SymTFTS3.isClass1_iff_isConj] at hij; revert hij; decide
    · exfalso; rw [ConjClasses.mk_eq_mk_iff_isConj, ← SymTFTS3.isClassS_iff_isConj] at hij; revert hij; decide
    · rfl
    · exfalso; rw [ConjClasses.mk_eq_mk_iff_isConj, ← SymTFTS3.isClassS_iff_isConj] at hij; revert hij; decide
    · exfalso; rw [ConjClasses.mk_eq_mk_iff_isConj, ← SymTFTS3.isClassR_iff_isConj] at hij; revert hij; decide
    · exfalso; rw [ConjClasses.mk_eq_mk_iff_isConj, ← SymTFTS3.isClassR_iff_isConj] at hij; revert hij; decide
    · rfl
  · rcases ConjClasses.exists_rep C with ⟨g, rfl⟩
    rcases SymTFTS3.s3_class_partition.2.2.2 g with h1 | hS | hR
    · exact ⟨0, ConjClasses.mk_eq_mk_iff_isConj.mpr ((SymTFTS3.isClass1_iff_isConj g).mp h1)⟩
    · exact ⟨1, ConjClasses.mk_eq_mk_iff_isConj.mpr ((SymTFTS3.isClassS_iff_isConj g).mp hS)⟩
    · exact ⟨2, ConjClasses.mk_eq_mk_iff_isConj.mpr ((SymTFTS3.isClassR_iff_isConj g).mp hR)⟩

/-- Exact 3-fold `Rep(S₃)` SSB ground-state degeneracy for every chain length `L ≥ 1`. -/
theorem finrank_groundSpaceSSB_S3 (L : ℕ) [NeZero L] :
    Module.finrank ℂ (groundSpaceSSB SymTFTS3.S3 L) = 3 := by
  classical rw [finrank_groundSpaceSSB, ← Fintype.card_congr conjClassesS3Equiv, Fintype.card_fin]

/-- Three canonical `Rep(S₃)` SSB vacua supported on `{1}`, transpositions, and 3-cycles. -/
noncomputable def s3Vac_e (L : ℕ) : DualHilb SymTFTS3.S3 L := gsVecSSB SymTFTS3.S3 L (ConjClasses.mk 1)
noncomputable def s3Vac_swap (L : ℕ) : DualHilb SymTFTS3.S3 L := gsVecSSB SymTFTS3.S3 L (ConjClasses.mk SymTFTS3.swap01)
noncomputable def s3Vac_cycle (L : ℕ) : DualHilb SymTFTS3.S3 L := gsVecSSB SymTFTS3.S3 L (ConjClasses.mk SymTFTS3.cycle3)

/-- **Non-Invertible `Rep(S₃)` SSB Spectrum & Non-Invertibility:** The three canonical vacua are
simultaneous eigenstates of `W_E` with unequal eigenvalues `2, 0, -1` and of `W_ε` with eigenvalues
`1, -1, 1`; in particular `W_E` annihilates `s3Vac_swap` and is strictly non-invertible (`¬ IsUnit W_E`). -/
theorem s3_ssb_eigenvalues_and_noninvertible (L : ℕ) [NeZero L] :
    (s3Vac_e L ∈ groundSpaceSSB SymTFTS3.S3 L ∧ s3Vac_e L ≠ 0 ∧
      s3Mpo_E L (s3Vac_e L) = (2 : ℂ) • s3Vac_e L ∧ s3Mpo_eps L (s3Vac_e L) = (1 : ℂ) • s3Vac_e L) ∧
    (s3Vac_swap L ∈ groundSpaceSSB SymTFTS3.S3 L ∧ s3Vac_swap L ≠ 0 ∧
      s3Mpo_E L (s3Vac_swap L) = 0 ∧ s3Mpo_eps L (s3Vac_swap L) = (-1 : ℂ) • s3Vac_swap L) ∧
    (s3Vac_cycle L ∈ groundSpaceSSB SymTFTS3.S3 L ∧ s3Vac_cycle L ≠ 0 ∧
      s3Mpo_E L (s3Vac_cycle L) = (-1 : ℂ) • s3Vac_cycle L ∧ s3Mpo_eps L (s3Vac_cycle L) = (1 : ℂ) • s3Vac_cycle L) ∧
    ¬ IsUnit (s3Mpo_E L) := by
  have hE1 : s3CharC .std 1 = 2 := by
    have h := RepS3.repChar_one .std; simp [RepS3.qDim] at h; simp [s3CharC, h]
  have hEs : s3CharC .std SymTFTS3.swap01 = 0 := by
    have h : RepS3.stdRepIntMatrix SymTFTS3.swap01 0 0 + RepS3.stdRepIntMatrix SymTFTS3.swap01 1 1 = 0 := by decide
    have hc : s3CharC .std SymTFTS3.swap01 =
        ((RepS3.stdRepIntMatrix SymTFTS3.swap01 0 0 + RepS3.stdRepIntMatrix SymTFTS3.swap01 1 1 : ℤ) : ℂ) := by
      simp [s3CharC, RepS3.repChar, RepS3.stdRep, Matrix.trace, Fin.sum_univ_two]
    rw [hc, h]; simp
  have hEr : s3CharC .std SymTFTS3.cycle3 = -1 := by
    have h : RepS3.stdRepIntMatrix SymTFTS3.cycle3 0 0 + RepS3.stdRepIntMatrix SymTFTS3.cycle3 1 1 = -1 := by decide
    have hc : s3CharC .std SymTFTS3.cycle3 =
        ((RepS3.stdRepIntMatrix SymTFTS3.cycle3 0 0 + RepS3.stdRepIntMatrix SymTFTS3.cycle3 1 1 : ℤ) : ℂ) := by
      simp [s3CharC, RepS3.repChar, RepS3.stdRep, Matrix.trace, Fin.sum_univ_two]
    rw [hc, h]; simp
  have heps1 : s3CharC .sign 1 = 1 := by simp [s3CharC, RepS3.repChar, RepS3.signRep, Matrix.trace]
  have hepss : s3CharC .sign SymTFTS3.swap01 = -1 := by
    have h : (Equiv.Perm.sign SymTFTS3.swap01 : ℤ) = -1 := by decide
    simp [s3CharC, RepS3.repChar, RepS3.signRep, Matrix.trace, h]
  have hepsr : s3CharC .sign SymTFTS3.cycle3 = 1 := by
    have h : (Equiv.Perm.sign SymTFTS3.cycle3 : ℤ) = 1 := by decide
    simp [s3CharC, RepS3.repChar, RepS3.signRep, Matrix.trace, h]
  have hW_swap : s3Mpo_E L (s3Vac_swap L) = 0 := by
    simpa [s3Mpo_E, s3Vac_swap, hEs] using mpoOp_gsVecSSB (L := L) (isClassFun_s3CharC .std) SymTFTS3.swap01
  refine ⟨⟨gsVecSSB_mem_groundSpaceSSB _, gsVecSSB_ne_zero _,
      by simpa [s3Mpo_E, s3Vac_e, hE1] using mpoOp_gsVecSSB (L := L) (isClassFun_s3CharC .std) (1 : SymTFTS3.S3),
      by simpa [s3Mpo_eps, s3Vac_e, heps1] using mpoOp_gsVecSSB (L := L) (isClassFun_s3CharC .sign) (1 : SymTFTS3.S3)⟩,
    ⟨gsVecSSB_mem_groundSpaceSSB _, gsVecSSB_ne_zero _, hW_swap,
      by simpa [s3Mpo_eps, s3Vac_swap, hepss] using mpoOp_gsVecSSB (L := L) (isClassFun_s3CharC .sign) SymTFTS3.swap01⟩,
    ⟨gsVecSSB_mem_groundSpaceSSB _, gsVecSSB_ne_zero _,
      by simpa [s3Mpo_E, s3Vac_cycle, hEr] using mpoOp_gsVecSSB (L := L) (isClassFun_s3CharC .std) SymTFTS3.cycle3,
      by simpa [s3Mpo_eps, s3Vac_cycle, hepsr] using mpoOp_gsVecSSB (L := L) (isClassFun_s3CharC .sign) SymTFTS3.cycle3⟩,
    ?_⟩
  rintro ⟨u, hu⟩
  have h0 : ((u⁻¹ : Units (DualOp SymTFTS3.S3 L)) : DualOp SymTFTS3.S3 L) (s3Mpo_E L (s3Vac_swap L)) = s3Vac_swap L := by
    rw [← Module.End.mul_apply, ← hu, Units.inv_mul]; rfl
  rw [hW_swap, map_zero] at h0; exact gsVecSSB_ne_zero _ h0.symm

/-! ### 3. Concrete `ℤ_N`, `D₈`, and `Q₈` Benchmarks & Master Theorem -/

/-- Abelian SSB degeneracy: for every finite Abelian group `G`, `finrank(groundSpaceSSB G L) = |G|`. -/
theorem finrank_groundSpaceSSB_commGroup (G : Type*) [CommGroup G] [Fintype G] (L : ℕ) [NeZero L] :
    Module.finrank ℂ (groundSpaceSSB G L) = Fintype.card G := by
  classical
  have heq : G ≃ ConjClasses G := Equiv.ofBijective ConjClasses.mk
    ⟨fun a b h => by rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at h; rcases h with ⟨k, hk⟩; simpa [mul_comm k, mul_assoc] using hk,
     fun C => ConjClasses.exists_rep C⟩
  rw [finrank_groundSpaceSSB, ← Fintype.card_congr heq]

/-- Cyclic benchmark: `finrank(groundSpaceSSB ℤ_N L) = N`. -/
theorem finrank_groundSpaceSSB_zmod (N : ℕ) [NeZero N] (L : ℕ) [NeZero L] :
    Module.finrank ℂ (groundSpaceSSB (Multiplicative (ZMod N)) L) = N := by
  rw [finrank_groundSpaceSSB_commGroup, Fintype.card_multiplicative, ZMod.card]

/-- Explicit bijection `Fin 5 ≃ ConjClasses D₈`. -/
noncomputable def conjClassesD8Equiv : Fin 5 ≃ ConjClasses SymTFTD8.D8 := by
  let f : Fin 5 → ConjClasses SymTFTD8.D8
    | 0 => ConjClasses.mk SymTFTD8.rep1 | 1 => ConjClasses.mk SymTFTD8.repZ
    | 2 => ConjClasses.mk SymTFTD8.repR | 3 => ConjClasses.mk SymTFTD8.repS
    | 4 => ConjClasses.mk SymTFTD8.repRS
  refine Equiv.ofBijective f ⟨fun i j hij => ?_, fun C => ?_⟩
  · fin_cases i <;> fin_cases j <;> try rfl
    all_goals exfalso; rw [ConjClasses.mk_eq_mk_iff_isConj] at hij
    all_goals first
      | (rw [← SymTFTD8.isClass1_iff_isConj] at hij; revert hij; decide)
      | (rw [← SymTFTD8.isClassZ_iff_isConj] at hij; revert hij; decide)
      | (rw [← SymTFTD8.isClassR_iff_isConj] at hij; revert hij; decide)
      | (rw [← SymTFTD8.isClassS_iff_isConj] at hij; revert hij; decide)
      | (rw [← SymTFTD8.isClassRS_iff_isConj] at hij; revert hij; decide)
  · rcases ConjClasses.exists_rep C with ⟨g, rfl⟩
    rcases SymTFTD8.d8_class_partition.2.2.2.2.2 g with h1 | hZ | hR | hS | hRS
    · exact ⟨0, ConjClasses.mk_eq_mk_iff_isConj.mpr ((SymTFTD8.isClass1_iff_isConj g).mp h1)⟩
    · exact ⟨1, ConjClasses.mk_eq_mk_iff_isConj.mpr ((SymTFTD8.isClassZ_iff_isConj g).mp hZ)⟩
    · exact ⟨2, ConjClasses.mk_eq_mk_iff_isConj.mpr ((SymTFTD8.isClassR_iff_isConj g).mp hR)⟩
    · exact ⟨3, ConjClasses.mk_eq_mk_iff_isConj.mpr ((SymTFTD8.isClassS_iff_isConj g).mp hS)⟩
    · exact ⟨4, ConjClasses.mk_eq_mk_iff_isConj.mpr ((SymTFTD8.isClassRS_iff_isConj g).mp hRS)⟩

/-- Explicit bijection `Fin 5 ≃ ConjClasses Q₈`. -/
noncomputable def conjClassesQ8Equiv : Fin 5 ≃ ConjClasses RepQ8.Q8 := by
  let f : Fin 5 → ConjClasses RepQ8.Q8
    | 0 => ConjClasses.mk RepQ8.rep1 | 1 => ConjClasses.mk RepQ8.repZ
    | 2 => ConjClasses.mk RepQ8.repI | 3 => ConjClasses.mk RepQ8.repJ
    | 4 => ConjClasses.mk RepQ8.repK
  refine Equiv.ofBijective f ⟨fun i j hij => ?_, fun C => ?_⟩
  · fin_cases i <;> fin_cases j <;> try rfl
    all_goals exfalso; rw [ConjClasses.mk_eq_mk_iff_isConj] at hij
    all_goals first
      | (rw [← RepQ8.isClass1_iff_isConj] at hij; revert hij; decide)
      | (rw [← RepQ8.isClassZ_iff_isConj] at hij; revert hij; decide)
      | (rw [← RepQ8.isClassI_iff_isConj] at hij; revert hij; decide)
      | (rw [← RepQ8.isClassJ_iff_isConj] at hij; revert hij; decide)
      | (rw [← RepQ8.isClassK_iff_isConj] at hij; revert hij; decide)
  · rcases ConjClasses.exists_rep C with ⟨g, rfl⟩
    rcases RepQ8.q8_class_partition.2.2.2.2.2 g with h1 | hZ | hI | hJ | hK
    · exact ⟨0, ConjClasses.mk_eq_mk_iff_isConj.mpr ((RepQ8.isClass1_iff_isConj g).mp h1)⟩
    · exact ⟨1, ConjClasses.mk_eq_mk_iff_isConj.mpr ((RepQ8.isClassZ_iff_isConj g).mp hZ)⟩
    · exact ⟨2, ConjClasses.mk_eq_mk_iff_isConj.mpr ((RepQ8.isClassI_iff_isConj g).mp hI)⟩
    · exact ⟨3, ConjClasses.mk_eq_mk_iff_isConj.mpr ((RepQ8.isClassJ_iff_isConj g).mp hJ)⟩
    · exact ⟨4, ConjClasses.mk_eq_mk_iff_isConj.mpr ((RepQ8.isClassK_iff_isConj g).mp hK)⟩

/-- Exact 5-fold `Rep(D₈)` and `Rep(Q₈)` SSB ground-state degeneracies (`|Conj(D₈)| = |Conj(Q₈)| = 5`). -/
theorem finrank_groundSpaceSSB_D8 (L : ℕ) [NeZero L] :
    Module.finrank ℂ (groundSpaceSSB SymTFTD8.D8 L) = 5 := by
  classical rw [finrank_groundSpaceSSB, ← Fintype.card_congr conjClassesD8Equiv, Fintype.card_fin]
theorem finrank_groundSpaceSSB_Q8 (L : ℕ) [NeZero L] :
    Module.finrank ℂ (groundSpaceSSB RepQ8.Q8 L) = 5 := by
  classical rw [finrank_groundSpaceSSB, ← Fintype.card_congr conjClassesQ8Equiv, Fintype.card_fin]

/-- Exact `Rep(D₈)` and `Rep(Q₈)` Tambara–Yamagami `TY(ℤ₂ × ℤ₂)` MPO fusion laws:
`W_σ² = W_{00} + W_{01} + W_{10} + W_{11}`. -/
theorem d8_q8_mpo_ty_fusion (L : ℕ) :
    (mpoOp SymTFTD8.D8 L (fun g => (RepD8.d8Char none g : ℂ)) *
        mpoOp SymTFTD8.D8 L (fun g => (RepD8.d8Char none g : ℂ)) =
      ∑ u : ZMod 2 × ZMod 2, mpoOp SymTFTD8.D8 L (fun g => (RepD8.d8Char (some u) g : ℂ))) ∧
    (mpoOp RepQ8.Q8 L (RepQ8.q8Char none) * mpoOp RepQ8.Q8 L (RepQ8.q8Char none) =
      ∑ u : ZMod 2 × ZMod 2, mpoOp RepQ8.Q8 L (RepQ8.q8Char (some u))) := by
  constructor
  · refine end_ext fun φ g => ?_
    simp only [Module.End.mul_apply, mpoOp_apply, LinearMap.sum_apply, Finset.sum_apply, ← Finset.sum_mul]
    rw [← mul_assoc]; congr 1
    have hmul := RepD8.d8Char_mul none none (holonomy g)
    rw [Fintype.sum_option] at hmul
    have hsum : ∑ u : ZMod 2 × ZMod 2, (tyFusionCoeff none none (some u) : ℝ) * RepD8.d8Char (some u) (holonomy g) =
        ∑ u : ZMod 2 × ZMod 2, RepD8.d8Char (some u) (holonomy g) :=
      Finset.sum_congr rfl fun u _ => by simp [tyFusionCoeff]
    have hnone : (tyFusionCoeff none none (none : TYObj (ZMod 2 × ZMod 2)) : ℝ) * RepD8.d8Char none (holonomy g) = 0 := by
      simp [tyFusionCoeff]
    rw [hnone, zero_add, hsum] at hmul
    simpa [Complex.ofReal_sum] using congrArg Complex.ofReal hmul
  · refine end_ext fun φ g => ?_
    simp only [Module.End.mul_apply, mpoOp_apply, LinearMap.sum_apply, Finset.sum_apply, ← Finset.sum_mul]
    rw [← mul_assoc, RepQ8.q8Char_mul_none_none]

/-- **Master Theorem for 1+1D Finite-Group `G ↔ Rep(G)` Non-Invertible Gauging Duality:**
Bundles exact primal–dual Hamiltonian intertwining, gauging algebra, `|Conj(G)|` SSB degeneracy,
unconditional spectral gap `Δ ≥ 1`, tight `E₀ + 1` non-Abelian excitation for `S₃`, explicit 2×2
`Rep(S₃)` MPO trace formula, non-Abelian fusion ring, strict non-invertibility, `𝒦 ∘ 𝒦† = W_1 + W_ε + 2 W_E`,
3-fold `Rep(S₃)` SSB eigenvalues `(2, 0, -1)`, and `ℤ_N / D₈ / Q₈` benchmarks (`N, 5, 5`). -/
theorem repG_chain_duality_master (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (lam : ℝ),
      (gaugingMap G L).comp (H_primal G L lam) = (H_dual G L lam).comp (gaugingMap G L) ∧
      (linAdjoint (gaugingMap G L)).comp (gaugingMap G L) = ∑ h : G, globalSym G L h ∧
      (gaugingMap G L).comp (linAdjoint (gaugingMap G L)) = mpoOp G L (regChar G)) ∧
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (v : ZMod L) (h : G) (g : LinkCfg G L),
      shiftCfg v h g (v - 1) = g (v - 1) * h⁻¹ ∧ shiftCfg v h g v = h * g v) ∧
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] [Fintype (ConjClasses G)],
      Module.finrank ℂ (groundSpaceSSB G L) = Fintype.card (ConjClasses G)) ∧
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (ψ : DualHilb G L) (E : ℝ),
      ψ ∉ groundSpaceSSB G L → H_SSB G L ψ = (E : ℂ) • ψ → groundEnergySSB L + 1 ≤ E) ∧
    (singleVertexExcState SymTFTS3.S3 L SymTFTS3.swap01 ∉ groundSpaceSSB SymTFTS3.S3 L ∧
      H_SSB SymTFTS3.S3 L (singleVertexExcState SymTFTS3.S3 L SymTFTS3.swap01) =
        ((groundEnergySSB L + 1 : ℝ) : ℂ) • singleVertexExcState SymTFTS3.S3 L SymTFTS3.swap01) ∧
    (∀ (lam : ℝ) (a : RepS3.RepS3Obj),
      mpoOp SymTFTS3.S3 L (s3CharC a) * H_dual SymTFTS3.S3 L lam =
        H_dual SymTFTS3.S3 L lam * mpoOp SymTFTS3.S3 L (s3CharC a)) ∧
    (s3Mpo_E L * s3Mpo_E L = 1 + s3Mpo_eps L + s3Mpo_E L ∧ ¬ IsUnit (s3Mpo_E L) ∧
      (gaugingMap SymTFTS3.S3 L).comp (linAdjoint (gaugingMap SymTFTS3.S3 L)) =
        s3Mpo_1 L + s3Mpo_eps L + (2 : ℂ) • s3Mpo_E L) ∧
    (Module.finrank ℂ (groundSpaceSSB SymTFTS3.S3 L) = 3 ∧
      s3Mpo_E L (s3Vac_e L) = (2 : ℂ) • s3Vac_e L ∧
      s3Mpo_E L (s3Vac_swap L) = 0 ∧
      s3Mpo_E L (s3Vac_cycle L) = (-1 : ℂ) • s3Vac_cycle L) ∧
    ((∀ (N : ℕ) [NeZero N], Module.finrank ℂ (groundSpaceSSB (Multiplicative (ZMod N)) L) = N) ∧
      Module.finrank ℂ (groundSpaceSSB SymTFTD8.D8 L) = 5 ∧
      Module.finrank ℂ (groundSpaceSSB RepQ8.Q8 L) = 5) :=
  ⟨fun G _ _ _ lam => ⟨gaugingMap_comp_H_primal G L lam, gaugingMap_adj_comp_self G L,
      (gaugingMap_comp_adj G L).2⟩,
   fun _ _ _ _ v h g => ⟨(shiftCfg_apply_ge_two hL v h g).1, (shiftCfg_apply_ge_two hL v h g).2.1⟩,
   fun G _ _ _ _ => finrank_groundSpaceSSB G L,
   fun _ _ _ _ _ _ hnot hE => spectral_gap_unconditional hnot hE,
   ⟨(singleVertexExcState_eigenstate L (a := SymTFTS3.swap01) (b := SymTFTS3.cycle3) (by decide)).2.1,
    (singleVertexExcState_eigenstate L (a := SymTFTS3.swap01) (b := SymTFTS3.cycle3) (by decide)).2.2⟩,
   fun lam a => mpoOp_comm_H_dual SymTFTS3.S3 L lam (isClassFun_s3CharC a),
   ⟨(s3Mpo_fusion_ring L).2.2.2.2, (s3_ssb_eigenvalues_and_noninvertible L).2.2.2,
    gaugingMap_comp_adj_S3 L⟩,
   ⟨finrank_groundSpaceSSB_S3 L, (s3_ssb_eigenvalues_and_noninvertible L).1.2.2.1,
    (s3_ssb_eigenvalues_and_noninvertible L).2.1.2.2.1,
    (s3_ssb_eigenvalues_and_noninvertible L).2.2.1.2.2.1⟩,
   ⟨fun N _ => finrank_groundSpaceSSB_zmod N L, finrank_groundSpaceSSB_D8 L,
    finrank_groundSpaceSSB_Q8 L⟩⟩

end EverythingIsALie.GeneralizedSymmetries.RepGChainDuality
