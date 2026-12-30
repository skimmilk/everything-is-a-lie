/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.ZeroSL2CGKModelsBasis

/-!
# Unitary `(𝔰𝔩(2, ℂ), SU(2))`-Module Isomorphism Classification

Proves the complete unitary isomorphism classification of irreducible **admissible `SU(2)`-finite**
unitary `(𝔰𝔩(2, ℂ), SU(2))`-modules:
1. `sl2c_gk_equiv_model`: Every irreducible admissible `SU(2)`-finite unitary `(𝔰𝔩(2, ℂ), SU(2))`-module
   `M` is unitarily `(𝔤, K)`-isomorphic to the canonical Gel'fand–Naimark model `sl2cGKModel F` for
   a unique `F : SL2CUnitaryFamily` (`trivial`, `principal n ρ`, or `complementary σ`).
2. `sl2c_gk_equiv_of_same_family`: Any two irreducible admissible `SU(2)`-finite unitary
   `(𝔰𝔩(2, ℂ), SU(2))`-modules classified by the same `F : SL2CUnitaryFamily` are unitarily
   `(𝔤, K)`-isomorphic.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open Complex SL2CUnitaryGKModule
open scoped InnerProductSpace Classical
noncomputable section

private lemma sl2cEquivMap_Kp_hw {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (M : SL2CUnitaryGKModule V) {F : SL2CUnitaryFamily}
    (hC₁ : ∀ v : V, M.casimir1 v = (F.casimir1Val : ℂ) • v)
    (hC₂ : ∀ v : V, M.casimir2 v = (F.casimir2Val : ℂ) • v)
    {v₀ : V} (hv₀_mem : v₀ ∈ M.highestWeightSpace F.minSpinTwo) (hv₀_norm : ‖v₀‖ = 1)
    (n : ℕ) (hn : F.hasKType n) :
    M.Kp (sl2cEquivMap M F v₀ (sl2cBasis F (n, (n : ℤ)) (sl2cModelIndices_top F hn))) =
      sl2cEquivMap M F v₀ (gnKp F (sl2cBasis F (n, (n : ℤ)) (sl2cModelIndices_top F hn))) := by
  have htop := sl2cModelIndices_top F hn
  rcases sl2cIdx_decode F htop with ⟨hk1, _, _⟩
  have hΦe : sl2cEquivMap M F v₀ (sl2cBasis F (n, (n : ℤ)) htop) = sl2cHWVec M F v₀ ((n - F.minSpinTwo) / 2) := by
    rw [sl2cEquivMap_basis M F v₀ htop, show ((n : ℤ) - (n : ℤ)).toNat / 2 = 0 by simp]; rfl
  rw [hΦe, (sl2cHWVec_props M hC₁ hC₂ hv₀_mem hv₀_norm _ (hk1.symm ▸ hn)).2.2, hk1, gnKp_basis F htop]
  have h1 : su2JpAmp n (n : ℤ) = 0 := by simp [su2JpAmp]
  have h3 : Real.sqrt (((n : ℝ) - ((n : ℤ) : ℝ)) * ((n : ℝ) - ((n : ℤ) : ℝ) - 2)) = 0 := by simp
  rw [h1, h3]; simp only [mul_zero, zero_div, Complex.ofReal_zero, zero_smul, zero_add, sub_zero, map_smul]
  rw [show (((n : ℤ) : ℝ)) = (n : ℝ) by norm_num,
    show ((n : ℝ) + (n : ℝ) + 2) * ((n : ℝ) + (n : ℝ) + 4) = (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 4) by ring,
    sl2cEquivMap_boz]
  by_cases htriv : F = .trivial
  · have hC0 : gnC F (n + 2) = 0 := by unfold gnC; rw [if_pos (Or.inr htriv)]
    simp [kpAmp, hC0]
  · have hn2 : F.hasKType (n + 2) := by
      cases F with
      | trivial => exact absurd rfl htriv
      | principal _ _ _ => rcases hn with ⟨k, rfl⟩; exact ⟨k + 1, by omega⟩
      | complementary _ _ _ => rcases hn with ⟨k, rfl⟩; exact ⟨k + 1, by omega⟩
    have htop2 : (n + 2, (n : ℤ) + 2) ∈ sl2cModelIndices F := by simpa [Nat.cast_add, Nat.cast_ofNat] using sl2cModelIndices_top F hn2
    rw [if_pos htop2, show (n + 2 - F.minSpinTwo) / 2 = (n - F.minSpinTwo) / 2 + 1 by omega,
      show (((n + 2 : ℕ) : ℤ) - ((n : ℤ) + 2)).toNat / 2 = 0 by omega]; rfl

private lemma sl2cBasis_hw_mem_model (F : SL2CUnitaryFamily) {n : ℕ} (hn : F.hasKType n) :
    sl2cBasis F (n, (n : ℤ)) (sl2cModelIndices_top F hn) ∈ (sl2cGKModel F).highestWeightSpace n := by
  have htop := sl2cModelIndices_top F hn
  rw [(sl2cGKModel F).mem_highestWeightSpace]; refine ⟨?_, ?_⟩
  · change gnJ3 F (sl2cBasis F (n, (n : ℤ)) htop) = _
    rw [show sl2cBasis F (n, (n : ℤ)) htop = sl2cBasisOrZero F (n, (n : ℤ)) from (dif_pos htop).symm, gnJ3_basisOrZero]
    push_cast; rfl
  · change gnJp F (sl2cBasis F (n, (n : ℤ)) htop) = 0
    rw [show sl2cBasis F (n, (n : ℤ)) htop = sl2cBasisOrZero F (n, (n : ℤ)) from (dif_pos htop).symm, gnJp_basisOrZero]
    simp [su2JpAmp]

private lemma sl2cEquivMap_hw_mem {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (M : SL2CUnitaryGKModule V) {F : SL2CUnitaryFamily}
    (hC₁ : ∀ v : V, M.casimir1 v = (F.casimir1Val : ℂ) • v)
    (hC₂ : ∀ v : V, M.casimir2 v = (F.casimir2Val : ℂ) • v)
    {v₀ : V} (hv₀_mem : v₀ ∈ M.highestWeightSpace F.minSpinTwo) (hv₀_norm : ‖v₀‖ = 1)
    {n : ℕ} (hn : F.hasKType n) :
    sl2cEquivMap M F v₀ (sl2cBasis F (n, (n : ℤ)) (sl2cModelIndices_top F hn)) ∈ M.highestWeightSpace n := by
  have htop := sl2cModelIndices_top F hn
  rcases sl2cIdx_decode F htop with ⟨hk1, _, _⟩
  rw [sl2cEquivMap_basis M F v₀ htop, show ((n : ℤ) - (n : ℤ)).toNat / 2 = 0 by simp]
  change sl2cHWVec M F v₀ ((n - F.minSpinTwo) / 2) ∈ M.highestWeightSpace n
  have h1 := (sl2cHWVec_props M hC₁ hC₂ hv₀_mem hv₀_norm ((n - F.minSpinTwo) / 2) (hk1.symm ▸ hn)).1
  rwa [hk1] at h1

private lemma sl2cEquivMap_K_hw {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (M : SL2CUnitaryGKModule V) {F : SL2CUnitaryFamily}
    (hC₁ : ∀ v : V, M.casimir1 v = (F.casimir1Val : ℂ) • v)
    (hC₂ : ∀ v : V, M.casimir2 v = (F.casimir2Val : ℂ) • v)
    (hdim : ∀ m : ℕ, Module.finrank ℂ (M.highestWeightSpace m) ≤ 1)
    (hK : ∀ m : ℕ, M.highestWeightSpace m ≠ ⊥ ↔ F.hasKType m)
    {v₀ : V} (hv₀_mem : v₀ ∈ M.highestWeightSpace F.minSpinTwo) (hv₀_norm : ‖v₀‖ = 1)
    (n : ℕ) (hn : F.hasKType n) :
    let e := sl2cBasis F (n, (n : ℤ)) (sl2cModelIndices_top F hn)
    M.Kp (sl2cEquivMap M F v₀ e) = sl2cEquivMap M F v₀ (gnKp F e) ∧
    M.K3 (sl2cEquivMap M F v₀ e) = sl2cEquivMap M F v₀ (gnK3 F e) ∧
    M.Km (sl2cEquivMap M F v₀ e) = sl2cEquivMap M F v₀ (gnKm F e) := by
  let Φ := sl2cEquivMap M F v₀
  have hΦ_inner := sl2cEquivMap_inner M hC₁ hC₂ hv₀_mem hv₀_norm
  have hΦ_Jm := (sl2cEquivMap_intertwines_J M hC₁ hC₂ hv₀_mem hv₀_norm).2.2
  have htop := sl2cModelIndices_top F hn
  let e := sl2cBasis F (n, (n : ℤ)) htop
  have he_W_M : Φ e ∈ M.highestWeightSpace n := sl2cEquivMap_hw_mem M hC₁ hC₂ hv₀_mem hv₀_norm hn
  have he_W_G : e ∈ (sl2cGKModel F).highestWeightSpace n := sl2cBasis_hw_mem_model F hn
  have hKp_eq : M.Kp (Φ e) = Φ (gnKp F e) := sl2cEquivMap_Kp_hw M hC₁ hC₂ hv₀_mem hv₀_norm n hn
  have hK3_eq : M.K3 (Φ e) = Φ (gnK3 F e) := by
    have h1 := M.K3_on_highestWeight hC₂ he_W_M
    have h2 := (sl2cGKModel F).K3_on_highestWeight (sl2cGKModel_realizes_family F).2.1 he_W_G
    change gnK3 F e = _ at h2; change _ = _ - _ • gnJm F (gnKp F e) at h2
    rw [h1, h2, map_sub, map_smul, map_smul, ← hΦ_Jm, ← hKp_eq]
  have hKm_eq : M.Km (Φ e) = Φ (gnKm F e) := by
    by_cases hn0 : n = 0
    · subst hn0
      have h1 := M.Km_on_spin0 hC₂ he_W_M
      have h2 := (sl2cGKModel F).Km_on_spin0 (sl2cGKModel_realizes_family F).2.1 he_W_G
      change gnKm F e = _ • gnJm F (gnJm F (gnKp F e)) at h2
      rw [h1, h2, map_smul, ← hΦ_Jm, ← hΦ_Jm, ← hKp_eq]
    · have h1n : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
      have hD_eq : M.naimarkDown ((n : ℝ) / 2 - 1) (Φ e) = Φ ((sl2cGKModel F).naimarkDown ((n : ℝ) / 2 - 1) e) := by
        by_cases hn1 : n = 1
        · subst hn1; rw [M.naimarkDown_eq_zero_on_spin_half he_W_M, (sl2cGKModel F).naimarkDown_eq_zero_on_spin_half he_W_G, map_zero]
        · have h2n : 2 ≤ n := by omega
          have hcast : ((n - 2 : ℕ) : ℝ) / 2 = (n : ℝ) / 2 - 1 := by rw [Nat.cast_sub h2n]; norm_num; ring
          have hDM_W : M.naimarkDown ((n : ℝ) / 2 - 1) (Φ e) ∈ M.highestWeightSpace (n - 2) := by
            have h1 := M.naimarkDown_highestWeight (m := n) h1n he_W_M
            dsimp only at h1; rw [M.mem_highestWeightSpace, hcast]; exact h1
          have hDG_W : (sl2cGKModel F).naimarkDown ((n : ℝ) / 2 - 1) e ∈ (sl2cGKModel F).highestWeightSpace (n - 2) := by
            have h1 := (sl2cGKModel F).naimarkDown_highestWeight (m := n) h1n he_W_G
            dsimp only at h1; rw [(sl2cGKModel F).mem_highestWeightSpace, hcast]; exact h1
          by_cases hgt : F.minSpinTwo < n
          · have hn2 : F.hasKType (n - 2) := by
              cases F with
              | trivial => simp [SL2CUnitaryFamily.hasKType] at hn; omega
              | principal _ _ _ => rcases hn with ⟨k, hk⟩; simp [SL2CUnitaryFamily.minSpinTwo] at hgt; exact ⟨k - 1, by omega⟩
              | complementary _ _ _ => rcases hn with ⟨k, hk⟩; simp [SL2CUnitaryFamily.minSpinTwo] at hgt; exact ⟨k - 1, by omega⟩
            have htop_dn := sl2cModelIndices_top F hn2
            let e_dn := sl2cBasis F (n - 2, ((n - 2 : ℕ) : ℤ)) htop_dn
            have hW_dn_M : Φ e_dn ∈ M.highestWeightSpace (n - 2) := sl2cEquivMap_hw_mem M hC₁ hC₂ hv₀_mem hv₀_norm hn2
            have hW_dn_G : e_dn ∈ (sl2cGKModel F).highestWeightSpace (n - 2) := sl2cBasis_hw_mem_model F hn2
            have hunit_G : ⟪e_dn, e_dn⟫_ℂ = 1 := by simpa using sl2cBasis_inner F htop_dn htop_dn
            have hunit_M : ⟪Φ e_dn, Φ e_dn⟫_ℂ = 1 := by rw [hΦ_inner, hunit_G]
            have hspan_M : M.naimarkDown ((n : ℝ) / 2 - 1) (Φ e) = ⟪Φ e_dn, M.naimarkDown ((n : ℝ) / 2 - 1) (Φ e)⟫_ℂ • Φ e_dn := by
              have : FiniteDimensional ℂ (M.highestWeightSpace (n - 2)) := M.highestWeightSpace_finDim (n - 2)
              have hne_dn : Φ e_dn ≠ 0 := fun h0 => by rw [h0, inner_zero_left] at hunit_M; norm_num at hunit_M
              have hfin1 : Module.finrank ℂ (M.highestWeightSpace (n - 2)) = 1 := by
                have hle := hdim (n - 2)
                have hge : 0 < Module.finrank ℂ (M.highestWeightSpace (n - 2)) :=
                  Module.finrank_pos_iff.mpr ⟨⟨⟨Φ e_dn, hW_dn_M⟩, 0, fun h => hne_dn (congr_arg Subtype.val h)⟩⟩
                omega
              have hsub : Submodule.span ℂ {(⟨Φ e_dn, hW_dn_M⟩ : M.highestWeightSpace (n - 2))} = ⊤ :=
                Submodule.eq_top_of_finrank_eq (by rw [finrank_span_singleton (fun h => hne_dn (congr_arg Subtype.val h)), hfin1])
              rcases Submodule.mem_span_singleton.mp (hsub.symm ▸ Submodule.mem_top :
                (⟨M.naimarkDown ((n : ℝ) / 2 - 1) (Φ e), hDM_W⟩ : M.highestWeightSpace (n - 2)) ∈ _) with ⟨c, hc⟩
              have hcv : c • Φ e_dn = M.naimarkDown ((n : ℝ) / 2 - 1) (Φ e) := congr_arg Subtype.val hc
              rw [show ⟪Φ e_dn, M.naimarkDown ((n : ℝ) / 2 - 1) (Φ e)⟫_ℂ = c by rw [← hcv, inner_smul_right, hunit_M, mul_one], hcv]
            have hspan_G : (sl2cGKModel F).naimarkDown ((n : ℝ) / 2 - 1) e = ⟪e_dn, (sl2cGKModel F).naimarkDown ((n : ℝ) / 2 - 1) e⟫_ℂ • e_dn := by
              have hmem : (sl2cGKModel F).naimarkDown ((n : ℝ) / 2 - 1) e ∈
                  (LinearMap.ker (gnJ3 F - ((((n - 2 : ℕ) : ℝ) / 2 : ℝ) : ℂ) • LinearMap.id) ⊓ LinearMap.ker (gnJp F) :
                    Submodule ℂ (SL2CModelCarrier F)) := hDG_W
              rw [gn_highestWeight_eq_span F (n - 2), show sl2cBasisOrZero F _ = e_dn from dif_pos htop_dn, Submodule.mem_span_singleton] at hmem
              rcases hmem with ⟨c, hc⟩
              rw [show ⟪e_dn, (sl2cGKModel F).naimarkDown ((n : ℝ) / 2 - 1) e⟫_ℂ = c by rw [← hc, inner_smul_right, hunit_G, mul_one], hc]
            rw [hspan_M, hspan_G, map_smul]; congr 1
            rw [← hcast, M.naimarkDown_adj (n := n - 2) hW_dn_M, (sl2cGKModel F).naimarkDown_adj (n := n - 2) hW_dn_G]
            change ⟪M.Kp (Φ e_dn), Φ e⟫_ℂ = ⟪gnKp F e_dn, e⟫_ℂ
            rw [sl2cEquivMap_Kp_hw M hC₁ hC₂ hv₀_mem hv₀_norm (n - 2) hn2, hΦ_inner]
          · have hnot : ¬F.hasKType (n - 2) := fun hm2 => hgt (Nat.lt_of_le_of_lt (F.minSpinTwo_le_of_hasKType hm2) (by omega))
            have hM0 : M.highestWeightSpace (n - 2) = ⊥ := by by_contra hne; exact hnot ((hK (n - 2)).mp hne)
            have hG0 : (sl2cGKModel F).highestWeightSpace (n - 2) = ⊥ := by by_contra hne; exact hnot ((sl2cGKModel_realizes_family F).2.2.2 (n - 2) |>.mp hne)
            have hDM0 : M.naimarkDown ((n : ℝ) / 2 - 1) (Φ e) = 0 := (Submodule.mem_bot ℂ).mp (hM0 ▸ hDM_W)
            have hDG0 : (sl2cGKModel F).naimarkDown ((n : ℝ) / 2 - 1) e = 0 := (Submodule.mem_bot ℂ).mp (hG0 ▸ hDG_W)
            rw [hDM0, hDG0, map_zero]
      have hD_exp : M.Km (Φ e) - (((((n : ℝ) / 2 - 1 + 1)⁻¹ : ℝ) : ℂ)) • M.Jm (M.K3 (Φ e)) -
          ((((2 * ((n : ℝ) / 2 - 1 + 1) * (2 * ((n : ℝ) / 2 - 1) + 3))⁻¹ : ℝ) : ℂ)) • M.Jm (M.Jm (M.Kp (Φ e))) =
          Φ (gnKm F e) - (((((n : ℝ) / 2 - 1 + 1)⁻¹ : ℝ) : ℂ)) • M.Jm (M.K3 (Φ e)) -
          ((((2 * ((n : ℝ) / 2 - 1 + 1) * (2 * ((n : ℝ) / 2 - 1) + 3))⁻¹ : ℝ) : ℂ)) • M.Jm (M.Jm (M.Kp (Φ e))) := by
        simp only [naimarkDown, sl2cGKModel, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
          one_div, map_sub, map_smul] at hD_eq
        dsimp only [Φ] at hD_eq ⊢
        rwa [← hΦ_Jm, ← hΦ_Jm, ← hΦ_Jm, ← hK3_eq, ← hKp_eq] at hD_eq
      exact sub_eq_zero.mp (by
        calc M.Km (Φ e) - Φ (gnKm F e)
            = (M.Km (Φ e) - (((((n : ℝ) / 2 - 1 + 1)⁻¹ : ℝ) : ℂ)) • M.Jm (M.K3 (Φ e)) -
                ((((2 * ((n : ℝ) / 2 - 1 + 1) * (2 * ((n : ℝ) / 2 - 1) + 3))⁻¹ : ℝ) : ℂ)) • M.Jm (M.Jm (M.Kp (Φ e)))) -
              (Φ (gnKm F e) - (((((n : ℝ) / 2 - 1 + 1)⁻¹ : ℝ) : ℂ)) • M.Jm (M.K3 (Φ e)) -
                ((((2 * ((n : ℝ) / 2 - 1 + 1) * (2 * ((n : ℝ) / 2 - 1) + 3))⁻¹ : ℝ) : ℂ)) • M.Jm (M.Jm (M.Kp (Φ e)))) := by abel
          _ = 0 := sub_eq_zero.mpr hD_exp)
  exact ⟨hKp_eq, hK3_eq, hKm_eq⟩

private lemma sl2cEquivMap_intertwines_K {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (M : SL2CUnitaryGKModule V) {F : SL2CUnitaryFamily}
    (hC₁ : ∀ v : V, M.casimir1 v = (F.casimir1Val : ℂ) • v)
    (hC₂ : ∀ v : V, M.casimir2 v = (F.casimir2Val : ℂ) • v)
    (hdim : ∀ m : ℕ, Module.finrank ℂ (M.highestWeightSpace m) ≤ 1)
    (hK : ∀ m : ℕ, M.highestWeightSpace m ≠ ⊥ ↔ F.hasKType m)
    {v₀ : V} (hv₀_mem : v₀ ∈ M.highestWeightSpace F.minSpinTwo) (hv₀_norm : ‖v₀‖ = 1) :
    (∀ u, M.Kp (sl2cEquivMap M F v₀ u) = sl2cEquivMap M F v₀ (gnKp F u)) ∧
    (∀ u, M.K3 (sl2cEquivMap M F v₀ u) = sl2cEquivMap M F v₀ (gnK3 F u)) ∧
    (∀ u, M.Km (sl2cEquivMap M F v₀ u) = sl2cEquivMap M F v₀ (gnKm F u)) := by
  let Φ := sl2cEquivMap M F v₀
  have hΦ_Jm := (sl2cEquivMap_intertwines_J M hC₁ hC₂ hv₀_mem hv₀_norm).2.2
  have hbasis (p : ℕ × ℤ) (hp : p ∈ sl2cModelIndices F) :
      M.Kp (Φ (sl2cBasis F p hp)) = Φ (gnKp F (sl2cBasis F p hp)) ∧
      M.K3 (Φ (sl2cBasis F p hp)) = Φ (gnK3 F (sl2cBasis F p hp)) ∧
      M.Km (Φ (sl2cBasis F p hp)) = Φ (gnKm F (sl2cBasis F p hp)) := by
    rcases p with ⟨n, d⟩; rcases hp with ⟨hn, r, hr, hdeq⟩; dsimp only at hn hr hdeq; subst hdeq
    induction r with
    | zero => simpa using sl2cEquivMap_K_hw M hC₁ hC₂ hdim hK hv₀_mem hv₀_norm n hn
    | succ r ih =>
      have hprev : (n, (n : ℤ) - 2 * (r : ℤ)) ∈ sl2cModelIndices F := ⟨hn, r, by omega, rfl⟩
      have hcurr : (n, (n : ℤ) - 2 * ((r + 1 : ℕ) : ℤ)) ∈ sl2cModelIndices F := ⟨hn, r + 1, hr, rfl⟩
      rcases ih (by omega) with ⟨hKp_r, hK3_r, hKm_r⟩
      let u := sl2cBasis F (n, (n : ℤ) - 2 * (r : ℤ)) hprev
      have hamp : ((su2JmAmp n ((n : ℤ) - 2 * (r : ℤ)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by
        unfold su2JmAmp; apply div_ne_zero _ two_ne_zero
        exact (Real.sqrt_pos.mpr (mul_pos (by push_cast; linarith [show (r : ℝ) + 1 ≤ (n : ℝ) by exact_mod_cast hr])
          (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) r]))).ne')
      have hJm_u : gnJm F u = ((su2JmAmp n ((n : ℤ) - 2 * (r : ℤ)) : ℝ) : ℂ) • sl2cBasis F (n, (n : ℤ) - 2 * ((r + 1 : ℕ) : ℤ)) hcurr := by
        rw [show u = sl2cBasisOrZero F (n, (n : ℤ) - 2 * (r : ℤ)) by simp only [u, sl2cBasisOrZero, dif_pos hprev], gnJm_basisOrZero,
          show (n : ℤ) - 2 * (r : ℤ) - 2 = (n : ℤ) - 2 * ((r + 1 : ℕ) : ℤ) by push_cast; ring,
          show sl2cBasisOrZero F _ = sl2cBasis F _ hcurr from dif_pos hcurr]
      have hstep (T₁ : V →ₗ[ℂ] V) (T₂ : SL2CModelCarrier F →ₗ[ℂ] SL2CModelCarrier F)
          (hEq : T₁ (M.Jm (Φ u)) = Φ (T₂ (gnJm F u))) :
          T₁ (Φ (sl2cBasis F _ hcurr)) = Φ (T₂ (sl2cBasis F _ hcurr)) := by
        rw [hΦ_Jm, hJm_u, map_smul, map_smul, map_smul, map_smul] at hEq; exact smul_right_injective V hamp hEq
      refine ⟨hstep M.Kp (gnKp F) ?_, hstep M.K3 (gnK3 F) ?_, hstep M.Km (gnKm F) ?_⟩
      · have ha : M.Kp (M.Jm (Φ u)) = M.Jm (M.Kp (Φ u)) + (2 : ℂ) • M.K3 (Φ u) := by
          calc _ = M.Jm (M.Kp (Φ u)) - (M.Jm (M.Kp (Φ u)) - M.Kp (M.Jm (Φ u))) := by abel
            _ = M.Jm (M.Kp (Φ u)) - (-2 : ℂ) • M.K3 (Φ u) := by rw [M.comm_Jm_Kp]
            _ = _ := by module
        have hb : gnKp F (gnJm F u) = gnJm F (gnKp F u) + (2 : ℂ) • gnK3 F u := by
          calc _ = gnJm F (gnKp F u) - (gnJm F (gnKp F u) - gnKp F (gnJm F u)) := by abel
            _ = gnJm F (gnKp F u) - (-2 : ℂ) • gnK3 F u := by rw [gn_comm_Jm_Kp]
            _ = _ := by module
        rw [ha, hb, map_add, map_smul, hKp_r, hK3_r, hΦ_Jm]
      · have ha : M.K3 (M.Jm (Φ u)) = M.Jm (M.K3 (Φ u)) - M.Km (Φ u) := by
          calc _ = M.Jm (M.K3 (Φ u)) - (M.Jm (M.K3 (Φ u)) - M.K3 (M.Jm (Φ u))) := by abel
            _ = _ := by rw [M.comm_Jm_K3]
        have hb : gnK3 F (gnJm F u) = gnJm F (gnK3 F u) - gnKm F u := by
          calc _ = gnJm F (gnK3 F u) - (gnJm F (gnK3 F u) - gnK3 F (gnJm F u)) := by abel
            _ = _ := by rw [gn_comm_Jm_K3]
        rw [ha, hb, map_sub, hK3_r, hKm_r, hΦ_Jm]
      · rw [(sub_eq_zero.mp (M.comm_Jm_Km (Φ u))).symm, (sub_eq_zero.mp (gn_comm_Jm_Km F u)).symm, hKm_r, hΦ_Jm]
  exact ⟨LinearMap.congr_fun (sl2cModel_linear_eq F (L₁ := M.Kp.comp Φ) (L₂ := Φ.comp (gnKp F)) fun p hp => (hbasis p hp).1),
    LinearMap.congr_fun (sl2cModel_linear_eq F (L₁ := M.K3.comp Φ) (L₂ := Φ.comp (gnK3 F)) fun p hp => (hbasis p hp).2.1),
    LinearMap.congr_fun (sl2cModel_linear_eq F (L₁ := M.Km.comp Φ) (L₂ := Φ.comp (gnKm F)) fun p hp => (hbasis p hp).2.2)⟩

/-- Construct an explicit unitary `(𝔰𝔩(2, ℂ), SU(2))`-module isomorphism between an irreducible
admissible `SU(2)`-finite module `M` and its canonical Gel'fand–Naimark model `sl2cGKModel F`. -/
theorem sl2c_gk_equiv_model_of_family {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (M : SL2CUnitaryGKModule V) (hirr : M.IsIrreducible) {F : SL2CUnitaryFamily}
    (hC₁ : ∀ v : V, M.casimir1 v = (F.casimir1Val : ℂ) • v)
    (hC₂ : ∀ v : V, M.casimir2 v = (F.casimir2Val : ℂ) • v)
    (hdim : ∀ m : ℕ, Module.finrank ℂ (M.highestWeightSpace m) ≤ 1)
    (hK : ∀ m : ℕ, M.highestWeightSpace m ≠ ⊥ ↔ F.hasKType m) :
    Nonempty (SL2CGKUnitaryEquiv M (sl2cGKModel F)) := by
  obtain ⟨w₀, hw₀_mem, hw₀_ne⟩ : ∃ w₀ ∈ M.highestWeightSpace F.minSpinTwo, w₀ ≠ 0 := by
    by_contra h; push Not at h; exact (hK F.minSpinTwo).mpr F.hasKType_minSpinTwo (eq_bot_iff.mpr fun x hx => h x hx)
  let v₀ : V := ((‖w₀‖ : ℝ) : ℂ)⁻¹ • w₀
  have hv₀_mem : v₀ ∈ M.highestWeightSpace F.minSpinTwo := (M.highestWeightSpace _).smul_mem _ hw₀_mem
  have hv₀_norm : ‖v₀‖ = 1 := by
    simp only [v₀, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w₀)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw₀_ne)
  let Φ := sl2cEquivMap M F v₀
  have hΦ_inner := sl2cEquivMap_inner M hC₁ hC₂ hv₀_mem hv₀_norm
  rcases sl2cEquivMap_intertwines_J M hC₁ hC₂ hv₀_mem hv₀_norm with ⟨hΦ_J3, hΦ_Jp, hΦ_Jm⟩
  rcases sl2cEquivMap_intertwines_K M hC₁ hC₂ hdim hK hv₀_mem hv₀_norm with ⟨hΦ_Kp, hΦ_K3, hΦ_Km⟩
  let Φiso : SL2CModelCarrier F →ₗᵢ[ℂ] V :=
    { toLinearMap := Φ
      norm_map' := fun u => (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (Complex.ofReal_injective (by
        have h := hΦ_inner u u
        rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
        simp only [Complex.ofReal_pow]
        exact h)) }
  have hsurj : Function.Surjective Φiso := by
    have hrange_ne : LinearMap.range Φ ≠ ⊥ := fun hbot => by
      have hv0_mem : v₀ ∈ LinearMap.range Φ := ⟨sl2cBasis F (F.minSpinTwo, (F.minSpinTwo : ℤ)) (sl2cModelIndices_top F F.hasKType_minSpinTwo), by
        rw [sl2cEquivMap_basis, show (F.minSpinTwo - F.minSpinTwo) / 2 = 0 by simp,
          show ((F.minSpinTwo : ℤ) - (F.minSpinTwo : ℤ)).toNat / 2 = 0 by simp]; rfl⟩
      have hv0_zero : v₀ = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ hv0_mem)
      rw [hv0_zero, norm_zero] at hv₀_norm; norm_num at hv₀_norm
    have hrange_top : LinearMap.range Φ = ⊤ := (hirr.2 (LinearMap.range Φ)
      (by rintro _ ⟨u, rfl⟩; exact ⟨gnJ3 F u, (hΦ_J3 u).symm⟩)
      (by rintro _ ⟨u, rfl⟩; exact ⟨gnJp F u, (hΦ_Jp u).symm⟩)
      (by rintro _ ⟨u, rfl⟩; exact ⟨gnJm F u, (hΦ_Jm u).symm⟩)
      (by rintro _ ⟨u, rfl⟩; exact ⟨gnK3 F u, (hΦ_K3 u).symm⟩)
      (by rintro _ ⟨u, rfl⟩; exact ⟨gnKp F u, (hΦ_Kp u).symm⟩)
      (by rintro _ ⟨u, rfl⟩; exact ⟨gnKm F u, (hΦ_Km u).symm⟩)).resolve_left hrange_ne
    intro y; exact LinearMap.mem_range.mp (hrange_top ▸ Submodule.mem_top)
  let eqv : SL2CGKUnitaryEquiv (sl2cGKModel F) M :=
    { toEquiv := LinearIsometryEquiv.ofSurjective Φiso hsurj
      map_J3 := fun u => (hΦ_J3 u).symm
      map_Jp := fun u => (hΦ_Jp u).symm
      map_Jm := fun u => (hΦ_Jm u).symm
      map_K3 := fun u => (hΦ_K3 u).symm
      map_Kp := fun u => (hΦ_Kp u).symm
      map_Km := fun u => (hΦ_Km u).symm }
  exact ⟨eqv.symm⟩

/-- **Complete Harish-Chandra Unitary Isomorphism Classification:** Every irreducible **admissible
`SU(2)`-finite** unitary `(𝔰𝔩(2, ℂ), SU(2))`-module is unitarily `(𝔤, K)`-isomorphic to the
canonical Gel'fand–Naimark model `sl2cGKModel F` for a unique `F : SL2CUnitaryFamily`. -/
theorem sl2c_gk_equiv_model {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (M : SL2CUnitaryGKModule V) (hirr : M.IsIrreducible) :
    ∃! F : SL2CUnitaryFamily, Nonempty (SL2CGKUnitaryEquiv M (sl2cGKModel F)) := by
  obtain ⟨F, ⟨hC₁, hC₂, hdim, hK⟩, huniq⟩ := M.sl2c_harish_chandra_classification hirr
  refine ⟨F, sl2c_gk_equiv_model_of_family M hirr hC₁ hC₂ hdim hK, fun F' ⟨e⟩ => ?_⟩
  have hreal := sl2cGKModel_realizes_family F'
  refine huniq F' ⟨?_, ?_, hdim, ?_⟩
  · intro v; apply e.toEquiv.injective
    have hmap_c1 : e.toEquiv (M.casimir1 v) = (sl2cGKModel F').casimir1 (e.toEquiv v) := by
      simp only [casimir1, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        map_sub, map_add, map_smul, e.map_J3, e.map_Jp, e.map_Jm, e.map_K3, e.map_Kp, e.map_Km]
    rw [hmap_c1, map_smul, hreal.1]
  · intro v; apply e.toEquiv.injective
    have hmap_c2 : e.toEquiv (M.casimir2 v) = (sl2cGKModel F').casimir2 (e.toEquiv v) := by
      simp only [casimir2, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        map_add, map_smul, e.map_J3, e.map_Jp, e.map_Jm, e.map_K3, e.map_Kp, e.map_Km]
    rw [hmap_c2, map_smul, hreal.2.1]
  · intro m; rw [← hreal.2.2.2 m]; constructor
    · intro hne hbot; apply hne; refine eq_bot_iff.mpr fun v hv => ?_
      have hmem : e.toEquiv v ∈ (sl2cGKModel F').highestWeightSpace m := by
        rw [(sl2cGKModel F').mem_highestWeightSpace]; rw [M.mem_highestWeightSpace] at hv
        exact ⟨by rw [← e.map_J3, hv.1, map_smul], by rw [← e.map_Jp, hv.2, map_zero]⟩
      exact e.toEquiv.injective (by rw [map_zero]; exact (Submodule.mem_bot ℂ).mp (hbot ▸ hmem))
    · intro hne hbot; apply hne; refine eq_bot_iff.mpr fun w hw => ?_
      have hmem : e.symm.toEquiv w ∈ M.highestWeightSpace m := by
        rw [M.mem_highestWeightSpace]; rw [(sl2cGKModel F').mem_highestWeightSpace] at hw
        exact ⟨by rw [← e.symm.map_J3, hw.1, map_smul], by rw [← e.symm.map_Jp, hw.2, map_zero]⟩
      exact e.symm.toEquiv.injective (by rw [map_zero]; exact (Submodule.mem_bot ℂ).mp (hbot ▸ hmem))

/-- Any two irreducible admissible `SU(2)`-finite unitary `(𝔰𝔩(2, ℂ), SU(2))`-modules classified
by the same `F : SL2CUnitaryFamily` are unitarily `(𝔤, K)`-isomorphic. -/
theorem sl2c_gk_equiv_of_same_family {V₁ V₂ : Type*}
    [NormedAddCommGroup V₁] [InnerProductSpace ℂ V₁]
    [NormedAddCommGroup V₂] [InnerProductSpace ℂ V₂]
    (M₁ : SL2CUnitaryGKModule V₁) (M₂ : SL2CUnitaryGKModule V₂)
    (h₁ : M₁.IsIrreducible) (h₂ : M₂.IsIrreducible) {F : SL2CUnitaryFamily}
    (hF₁ : (∀ v, M₁.casimir1 v = (F.casimir1Val : ℂ) • v) ∧ (∀ v, M₁.casimir2 v = (F.casimir2Val : ℂ) • v) ∧
      (∀ m, Module.finrank ℂ (M₁.highestWeightSpace m) ≤ 1) ∧ (∀ m, M₁.highestWeightSpace m ≠ ⊥ ↔ F.hasKType m))
    (hF₂ : (∀ v, M₂.casimir1 v = (F.casimir1Val : ℂ) • v) ∧ (∀ v, M₂.casimir2 v = (F.casimir2Val : ℂ) • v) ∧
      (∀ m, Module.finrank ℂ (M₂.highestWeightSpace m) ≤ 1) ∧ (∀ m, M₂.highestWeightSpace m ≠ ⊥ ↔ F.hasKType m)) :
    Nonempty (SL2CGKUnitaryEquiv M₁ M₂) := by
  obtain ⟨e₁⟩ := sl2c_gk_equiv_model_of_family M₁ h₁ hF₁.1 hF₁.2.1 hF₁.2.2.1 hF₁.2.2.2
  obtain ⟨e₂⟩ := sl2c_gk_equiv_model_of_family M₂ h₂ hF₂.1 hF₂.2.1 hF₂.2.2.1 hF₂.2.2.2
  exact ⟨e₁.trans e₂.symm⟩

end
end SymmetryPhysics.Spacetime.Wigner
