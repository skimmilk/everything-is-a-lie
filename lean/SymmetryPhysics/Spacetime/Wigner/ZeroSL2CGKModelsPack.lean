/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.ZeroSL2CGKModelsComm

/-!
# Packaging & Exact Casimir Eigenvalues of Canonical Gel'fand–Naimark `(𝔰𝔩(2, ℂ), SU(2))`-Modules

Constructs `sl2cGKModel F : SL2CUnitaryGKModule (SL2CModelCarrier F)` for **every**
`F : SL2CUnitaryFamily` (`trivial`, `principal n ρ`, and `complementary σ`), proving:
1. Exact coordinate actions `gnJ3_coord`, `gnJp_coord` and exact highest-weight spaces
   `gn_highestWeight_eq_span` (establishing Harish-Chandra admissibility `highestWeightSpace_finDim`
   with `dim W_n ≤ 1`).
2. `SU(2)`-finiteness `su2_span`.
3. Exact Casimir eigenvalues `sl2cGKModel_casimir_on_minSpin` on the minimal-spin highest-weight
   vector `|n₀, n₀⟩` (`c₁ = F.casimir1Val`, `c₂ = F.casimir2Val`).
-/

namespace SymmetryPhysics.Spacetime.Wigner
open Complex SL2CUnitaryGKModule
open scoped InnerProductSpace Classical
noncomputable section

lemma gnJ3_coord (F : SL2CUnitaryFamily) (v : SL2CModelCarrier F) (p : ℕ × ℤ) :
    sl2cCoord F (gnJ3 F v) p = (((p.2 : ℝ) / 2 : ℝ) : ℂ) * sl2cCoord F v p := by
  let L₁ : SL2CModelCarrier F →ₗ[ℂ] ℂ :=
    { toFun := fun w => sl2cCoord F (gnJ3 F w) p
      map_add' := fun a b => by rw [map_add]; rfl
      map_smul' := fun c a => by rw [map_smul]; rfl }
  let L₂ : SL2CModelCarrier F →ₗ[ℂ] ℂ :=
    { toFun := fun w => (((p.2 : ℝ) / 2 : ℝ) : ℂ) * sl2cCoord F w p
      map_add' := fun a b => by change _ * (sl2cCoord F a p + sl2cCoord F b p) = _; ring
      map_smul' := fun c a => by change _ * (c * sl2cCoord F a p) = c * (_ * sl2cCoord F a p); ring }
  exact LinearMap.congr_fun (sl2cModel_linear_eq F (L₁ := L₁) (L₂ := L₂) fun q hq => by
    change sl2cCoord F (gnJ3 F (sl2cBasis F q hq)) p = (((p.2 : ℝ) / 2 : ℝ) : ℂ) * sl2cCoord F (sl2cBasis F q hq) p
    rw [show sl2cBasis F q hq = sl2cBasisOrZero F q from (dif_pos hq).symm, gnJ3_basisOrZero,
      show sl2cBasisOrZero F q = sl2cBasis F q hq from dif_pos hq]
    change (((q.2 : ℝ) / 2 : ℝ) : ℂ) * sl2cCoord F (sl2cBasis F q hq) p = _
    rw [sl2cCoord_basis]; split_ifs with hpq
    · subst hpq; rfl
    · simp) v

lemma gnJp_coord (F : SL2CUnitaryFamily) (v : SL2CModelCarrier F) (n : ℕ) (d : ℤ)
    (h : (n, d) ∈ sl2cModelIndices F) (hd : d < (n : ℤ)) :
    sl2cCoord F (gnJp F v) (n, d + 2) = ((su2JpAmp n d : ℝ) : ℂ) * sl2cCoord F v (n, d) := by
  let L₁ : SL2CModelCarrier F →ₗ[ℂ] ℂ :=
    { toFun := fun w => sl2cCoord F (gnJp F w) (n, d + 2)
      map_add' := fun a b => by rw [map_add]; rfl
      map_smul' := fun c a => by rw [map_smul]; rfl }
  let L₂ : SL2CModelCarrier F →ₗ[ℂ] ℂ :=
    { toFun := fun w => ((su2JpAmp n d : ℝ) : ℂ) * sl2cCoord F w (n, d)
      map_add' := fun a b => by change _ * (sl2cCoord F a _ + sl2cCoord F b _) = _; ring
      map_smul' := fun c a => by change _ * (c * sl2cCoord F a _) = c * (_ * sl2cCoord F a _); ring }
  exact LinearMap.congr_fun (sl2cModel_linear_eq F (L₁ := L₁) (L₂ := L₂) fun ⟨m, e⟩ hme => by
    change sl2cCoord F (gnJp F (sl2cBasis F (m, e) hme)) (n, d + 2) =
      ((su2JpAmp n d : ℝ) : ℂ) * sl2cCoord F (sl2cBasis F (m, e) hme) (n, d)
    rw [show sl2cBasis F (m, e) hme = sl2cBasisOrZero F (m, e) from (dif_pos hme).symm, gnJp_basisOrZero,
      show sl2cBasisOrZero F (m, e) = sl2cBasis F (m, e) hme from dif_pos hme]
    change ((su2JpAmp m e : ℝ) : ℂ) * sl2cCoord F (sl2cBasisOrZero F (m, e + 2)) (n, d + 2) = _
    rw [sl2cCoord_basis]; by_cases hme2 : (m, e + 2) ∈ sl2cModelIndices F
    · rw [show sl2cBasisOrZero F (m, e + 2) = sl2cBasis F (m, e + 2) hme2 from dif_pos hme2, sl2cCoord_basis]
      by_cases heq : (n, d) = (m, e)
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; simp
      · have heq2 : (n, d + 2) ≠ (m, e + 2) := fun h2 => by
          rcases Prod.mk.inj h2 with ⟨rfl, h3⟩; exact heq (Prod.ext rfl (by omega))
        simp [heq, heq2]
    · rw [show sl2cBasisOrZero F (m, e + 2) = 0 from dif_neg hme2]
      have hne : (n, d) ≠ (m, e) := fun heq => hme2 (by rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact sl2cModelIndices_add_two_d h hd)
      rw [if_neg hne, mul_zero]; exact mul_eq_zero.mpr (Or.inr rfl)) v

lemma gn_highestWeight_eq_span (F : SL2CUnitaryFamily) (n : ℕ) :
    (LinearMap.ker (gnJ3 F - (((n : ℝ) / 2 : ℝ) : ℂ) • LinearMap.id) ⊓ LinearMap.ker (gnJp F) :
      Submodule ℂ (SL2CModelCarrier F)) = Submodule.span ℂ {sl2cBasisOrZero F (n, (n : ℤ))} := by
  apply le_antisymm
  · intro v hv
    have hJ3 : gnJ3 F v = (((n : ℝ) / 2 : ℝ) : ℂ) • v := by
      have h1 := (LinearMap.mem_ker.mp (Submodule.mem_inf.mp hv).1)
      simpa [sub_eq_zero] using h1
    have hJp : gnJp F v = 0 := LinearMap.mem_ker.mp (Submodule.mem_inf.mp hv).2
    have hveq : v = sl2cCoord F v (n, (n : ℤ)) • sl2cBasisOrZero F (n, (n : ℤ)) := by
      apply Subtype.ext; apply lp.ext; funext ⟨m, d⟩
      change sl2cCoord F v (m, d) = sl2cCoord F v (n, (n : ℤ)) * sl2cCoord F (sl2cBasisOrZero F (n, (n : ℤ))) (m, d)
      by_cases hc : sl2cCoord F v (m, d) = 0
      · rw [hc]; symm; by_cases hnn : (n, (n : ℤ)) ∈ sl2cModelIndices F
        · rw [show sl2cBasisOrZero F (n, (n : ℤ)) = sl2cBasis F (n, (n : ℤ)) hnn from dif_pos hnn, sl2cCoord_basis]
          split_ifs with hmd
          · rcases Prod.mk.inj hmd with ⟨rfl, rfl⟩; rw [hc, mul_one]
          · rw [mul_zero]
        · rw [show sl2cBasisOrZero F (n, (n : ℤ)) = 0 from dif_neg hnn]; exact mul_eq_zero.mpr (Or.inr rfl)
      · have hmem : (m, d) ∈ sl2cModelIndices F := (sl2c_finite_supp F v).2 (m, d) hc
        have hJ3c := congr_arg (fun w => sl2cCoord F w (m, d)) hJ3
        rw [gnJ3_coord] at hJ3c
        have hd_eq : d = (n : ℤ) := by
          have hsc : (((d : ℝ) / 2 : ℝ) : ℂ) = (((n : ℝ) / 2 : ℝ) : ℂ) := mul_right_cancel₀ hc hJ3c
          have hr : (d : ℝ) / 2 = (n : ℝ) / 2 := Complex.ofReal_injective hsc
          exact_mod_cast (show (d : ℝ) = (n : ℝ) by linarith)
        have hm_eq : m = n := by
          have hb := sl2cModelIndices_bounds hmem
          by_contra hne
          have hlt : d < (m : ℤ) := by omega
          have hJpc := congr_arg (fun w => sl2cCoord F w (m, d + 2)) hJp
          rw [gnJp_coord F v m d hmem hlt] at hJpc
          have hamp : ((su2JpAmp m d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by
            unfold su2JpAmp; apply div_ne_zero _ two_ne_zero
            exact (Real.sqrt_pos.mpr (mul_pos (by exact_mod_cast (show (0 : ℤ) < (m : ℤ) - d by omega))
              (by exact_mod_cast (show (0 : ℤ) < (m : ℤ) + d + 2 by omega)))).ne')
          exact hc ((mul_eq_zero.mp hJpc).resolve_left hamp)
        subst hm_eq; subst hd_eq
        rw [show sl2cBasisOrZero F (m, (m : ℤ)) = sl2cBasis F (m, (m : ℤ)) hmem from dif_pos hmem,
          sl2cCoord_basis, if_pos rfl, mul_one]
    rw [hveq]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_singleton_le_iff_mem]
    refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
    · rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, gnJ3_basisOrZero]; push_cast; rw [sub_self]
    · rw [LinearMap.mem_ker, gnJp_basisOrZero]; simp [su2JpAmp]

/-- **Canonical Gel'fand–Naimark Admissible `SU(2)`-Finite Unitary `(𝔰𝔩(2, ℂ), SU(2))`-Module**
realizing any `F : SL2CUnitaryFamily` (`trivial`, `principal n ρ`, or `complementary σ`). -/
def sl2cGKModel (F : SL2CUnitaryFamily) : SL2CUnitaryGKModule (SL2CModelCarrier F) where
  J3 := gnJ3 F; Jp := gnJp F; Jm := gnJm F; K3 := gnK3 F; Kp := gnKp F; Km := gnKm F
  J3_herm := gnJ3_herm F; Jp_adj := gnJp_adj F; K3_herm := gnK3_herm F; Kp_adj := gnKp_adj F
  comm_J3_Jp := gn_comm_J3_Jp F; comm_J3_Jm := gn_comm_J3_Jm F; comm_Jp_Jm := gn_comm_Jp_Jm F
  comm_J3_K3 := gn_comm_J3_K3 F; comm_J3_Kp := gn_comm_J3_Kp F; comm_J3_Km := gn_comm_J3_Km F
  comm_Jp_K3 := gn_comm_Jp_K3 F; comm_Jm_K3 := gn_comm_Jm_K3 F; comm_Jp_Kp := gn_comm_Jp_Kp F
  comm_Jm_Km := gn_comm_Jm_Km F; comm_Jp_Km := gn_comm_Jp_Km F; comm_Jm_Kp := gn_comm_Jm_Kp F
  comm_K3_Kp := gn_comm_K3_Kp F; comm_K3_Km := gn_comm_K3_Km F; comm_Kp_Km := gn_comm_Kp_Km F
  highestWeightSpace_finDim n := by
    rw [gn_highestWeight_eq_span F n]; exact FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
  su2_span := eq_top_iff.mpr fun v _ => by
    let T : Submodule ℂ (SL2CModelCarrier F) := Submodule.span ℂ
      {w : SL2CModelCarrier F | ∃ (n r : ℕ) (u : SL2CModelCarrier F),
        gnJ3 F u = (((n : ℝ) / 2 : ℝ) : ℂ) • u ∧ gnJp F u = 0 ∧ w = ((gnJm F) ^ r) u}
    change v ∈ T
    have hspan_Jm : ∀ x ∈ T, gnJm F x ∈ T := fun x hx =>
      Submodule.span_induction (fun _ ⟨m, k, u, h1, h2, h3⟩ => Submodule.subset_span
        ⟨m, k + 1, u, h1, h2, by rw [h3, pow_succ', Module.End.mul_apply]⟩)
        (by simp) (fun _ _ _ _ ha hb => by rw [map_add]; exact T.add_mem ha hb)
        (fun c _ _ ha => by rw [map_smul]; exact T.smul_mem c ha) hx
    have hbasis : ∀ p (hp : p ∈ sl2cModelIndices F), sl2cBasis F p hp ∈ T := by
      intro ⟨n, d⟩ h
      rcases h with ⟨hn, r, hr, hdeq⟩; dsimp only at hn hr hdeq; subst hdeq
      induction r with
      | zero =>
        refine Submodule.subset_span ⟨n, 0, sl2cBasis F (n, (n : ℤ)) (sl2cModelIndices_top F hn), ?_, ?_, by simp⟩
        · rw [show sl2cBasis F (n, (n : ℤ)) _ = sl2cBasisOrZero F (n, (n : ℤ)) from (dif_pos _).symm, gnJ3_basisOrZero]; push_cast; rfl
        · rw [show sl2cBasis F (n, (n : ℤ)) _ = sl2cBasisOrZero F (n, (n : ℤ)) from (dif_pos _).symm, gnJp_basisOrZero]; simp [su2JpAmp]
      | succ r ih =>
        have hprev : (n, (n : ℤ) - 2 * (r : ℤ)) ∈ sl2cModelIndices F := ⟨hn, r, by omega, rfl⟩
        have hcurr : (n, (n : ℤ) - 2 * ((r + 1 : ℕ) : ℤ)) ∈ sl2cModelIndices F := ⟨hn, r + 1, hr, rfl⟩
        have hJm_step : gnJm F (sl2cBasis F (n, (n : ℤ) - 2 * (r : ℤ)) hprev) =
            ((su2JmAmp n ((n : ℤ) - 2 * (r : ℤ)) : ℝ) : ℂ) •
              sl2cBasis F (n, (n : ℤ) - 2 * ((r + 1 : ℕ) : ℤ)) hcurr := by
          rw [show sl2cBasis F (n, (n : ℤ) - 2 * (r : ℤ)) hprev = sl2cBasisOrZero F (n, (n : ℤ) - 2 * (r : ℤ)) from (dif_pos hprev).symm,
            gnJm_basisOrZero, show (n : ℤ) - 2 * (r : ℤ) - 2 = (n : ℤ) - 2 * ((r + 1 : ℕ) : ℤ) by push_cast; ring,
            show sl2cBasisOrZero F (n, (n : ℤ) - 2 * ((r + 1 : ℕ) : ℤ)) =
              sl2cBasis F (n, (n : ℤ) - 2 * ((r + 1 : ℕ) : ℤ)) hcurr from dif_pos hcurr]
        have hamp : ((su2JmAmp n ((n : ℤ) - 2 * (r : ℤ)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by
          unfold su2JmAmp; apply div_ne_zero _ two_ne_zero
          exact (Real.sqrt_pos.mpr (mul_pos (by push_cast; linarith [show (r : ℝ) + 1 ≤ (n : ℝ) by exact_mod_cast hr])
            (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) r]))).ne')
        have hmem := hspan_Jm _ (ih (by omega))
        rw [hJm_step] at hmem
        have hsc := T.smul_mem (((su2JmAmp n ((n : ℤ) - 2 * (r : ℤ)) : ℝ) : ℂ)⁻¹) hmem
        rwa [smul_smul, inv_mul_cancel₀ hamp, one_smul] at hsc
    have h0 : Submodule.mkQ T = 0 := sl2cModel_linear_eq F (L₁ := Submodule.mkQ T) (L₂ := 0) fun p hp =>
      (Submodule.Quotient.mk_eq_zero T).mpr (hbasis p hp)
    exact (Submodule.Quotient.mk_eq_zero T).mp (LinearMap.congr_fun h0 v)

lemma sl2cGKModel_casimir_on_minSpin (F : SL2CUnitaryFamily) :
    let v₀ := sl2cBasis F (F.minSpinTwo, (F.minSpinTwo : ℤ)) (sl2cModelIndices_top F F.hasKType_minSpinTwo)
    (sl2cGKModel F).casimir1 v₀ = (F.casimir1Val : ℂ) • v₀ ∧
    (sl2cGKModel F).casimir2 v₀ = (F.casimir2Val : ℂ) • v₀ := by
  set n₀ := F.minSpinTwo
  have htop : (n₀, (n₀ : ℤ)) ∈ sl2cModelIndices F := sl2cModelIndices_top F F.hasKType_minSpinTwo
  let v₀ := sl2cBasis F (n₀, (n₀ : ℤ)) htop
  have hv₀_eq : v₀ = sl2cBasisOrZero F (n₀, (n₀ : ℤ)) := by unfold sl2cBasisOrZero; rw [dif_pos htop]
  have hJ3 : gnJ3 F v₀ = (((n₀ : ℝ) / 2 : ℝ) : ℂ) • v₀ := by rw [hv₀_eq, gnJ3_basisOrZero]; push_cast; rfl
  have hJp : gnJp F v₀ = 0 := by rw [hv₀_eq, gnJp_basisOrZero]; simp [su2JpAmp]
  have hC_n₀ : gnC F n₀ = 0 := by unfold gnC; rw [if_pos (Or.inl le_rfl)]
  have hK3 : gnK3 F v₀ = (((gnA F n₀ * ((n₀ : ℝ) / 2) : ℝ) : ℂ) • v₀) -
      (((gnC F (n₀ + 2) * gnDiagRad (n₀ + 2) (n₀ : ℤ) : ℝ) : ℂ) • sl2cBasisOrZero F (n₀ + 2, (n₀ : ℤ))) := by
    rw [hv₀_eq, gnK3_basisOrZero F htop, hC_n₀]; simp
  have hKp : gnKp F v₀ = (((gnC F (n₀ + 2) * (Real.sqrt ((2 * (n₀ : ℝ) + 2) * (2 * (n₀ : ℝ) + 4)) / 2) : ℝ) : ℂ) •
      sl2cBasisOrZero F (n₀ + 2, (n₀ : ℤ) + 2)) := by
    dsimp only [v₀]; rw [gnKp_basis F htop, hC_n₀]
    have h1 : su2JpAmp n₀ (n₀ : ℤ) = 0 := by simp [su2JpAmp]
    have h2 : Real.sqrt (((n₀ : ℝ) - ((n₀ : ℤ) : ℝ)) * ((n₀ : ℝ) - ((n₀ : ℤ) : ℝ) - 2)) = 0 := by simp
    rw [h1, h2]; simp only [mul_zero, zero_div, Complex.ofReal_zero, zero_smul, zero_add, sub_zero]
    rw [show (((n₀ : ℝ) + ((n₀ : ℤ) : ℝ) + 2) * ((n₀ : ℝ) + ((n₀ : ℤ) : ℝ) + 4)) =
      (2 * (n₀ : ℝ) + 2) * (2 * (n₀ : ℝ) + 4) by push_cast; ring]
  have hv1 : ⟪v₀, v₀⟫_ℂ = 1 := by simpa using sl2cBasis_inner F htop htop
  have hW (T : SL2CModelCarrier F →ₗ[ℂ] SL2CModelCarrier F)
      (hT : (sl2cGKModel F).J3 (T v₀) = (((n₀ : ℝ) / 2 : ℝ) : ℂ) • T v₀ ∧ (sl2cGKModel F).Jp (T v₀) = 0) :
      T v₀ = ⟪v₀, T v₀⟫_ℂ • v₀ := by
    have hmem : T v₀ ∈ (LinearMap.ker (gnJ3 F - (((n₀ : ℝ) / 2 : ℝ) : ℂ) • LinearMap.id) ⊓ LinearMap.ker (gnJp F) :
        Submodule ℂ (SL2CModelCarrier F)) := Submodule.mem_inf.mpr ⟨by
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]; exact sub_eq_zero.mpr hT.1,
      LinearMap.mem_ker.mpr hT.2⟩
    rw [gn_highestWeight_eq_span F n₀, ← hv₀_eq, Submodule.mem_span_singleton] at hmem
    rcases hmem with ⟨c, hc⟩
    have : ⟪v₀, T v₀⟫_ℂ = c := by rw [← hc, inner_smul_right, hv1, mul_one]
    rw [this, hc]
  have hC1_W : (sl2cGKModel F).casimir1 v₀ = ⟪v₀, (sl2cGKModel F).casimir1 v₀⟫_ℂ • v₀ := hW _ ⟨by
    rw [← ((sl2cGKModel F).casimir1_comm v₀).1]; change (sl2cGKModel F).casimir1 (gnJ3 F v₀) = _; rw [hJ3, map_smul], by
    rw [← ((sl2cGKModel F).casimir1_comm v₀).2.1]; change (sl2cGKModel F).casimir1 (gnJp F v₀) = 0; rw [hJp, map_zero]⟩
  have hC2_W : (sl2cGKModel F).casimir2 v₀ = ⟪v₀, (sl2cGKModel F).casimir2 v₀⟫_ℂ • v₀ := hW _ ⟨by
    rw [← ((sl2cGKModel F).casimir2_comm v₀).1]; change (sl2cGKModel F).casimir2 (gnJ3 F v₀) = _; rw [hJ3, map_smul], by
    rw [← ((sl2cGKModel F).casimir2_comm v₀).2.1]; change (sl2cGKModel F).casimir2 (gnJp F v₀) = 0; rw [hJp, map_zero]⟩
  have hc2_eq : ⟪v₀, (sl2cGKModel F).casimir2 v₀⟫_ℂ = (F.casimir2Val : ℂ) := by
    have hK3_in : ⟪v₀, gnK3 F v₀⟫_ℂ = ((gnA F n₀ * ((n₀ : ℝ) / 2) : ℝ) : ℂ) := by
      rw [hK3, inner_sub_right, inner_smul_right, inner_smul_right, hv1,
        sl2cBasisOrZero_inner F htop (n₀ + 2, (n₀ : ℤ)), if_neg (fun heq => by have := congr_arg Prod.fst heq; omega)]
      simp
    have hJpKm : ⟪v₀, gnJp F (gnKm F v₀)⟫_ℂ = ⟪v₀, gnKm F (gnJp F v₀) + (2 : ℂ) • gnK3 F v₀⟫_ℂ := by
      have h := gn_comm_Jp_Km F v₀; congr 1; exact eq_add_of_sub_eq' h
    simp only [casimir2, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      inner_add_right, inner_smul_right]
    change ⟪v₀, gnJ3 F (gnK3 F v₀)⟫_ℂ + (1 / 2 : ℂ) * (⟪v₀, gnJp F (gnKm F v₀)⟫_ℂ + ⟪v₀, gnJm F (gnKp F v₀)⟫_ℂ) = _
    rw [← gnJ3_herm F, hJ3, inner_smul_left, Complex.conj_ofReal, hJpKm, hJp, map_zero, zero_add,
      inner_smul_right, ← gnJp_adj F, hJp, inner_zero_left, add_zero, hK3_in]
    rw [show (((n₀ : ℝ) / 2 : ℝ) : ℂ) * ((gnA F n₀ * ((n₀ : ℝ) / 2) : ℝ) : ℂ) +
        (1 / 2 : ℂ) * (2 * ((gnA F n₀ * ((n₀ : ℝ) / 2) : ℝ) : ℂ)) =
      (((n₀ : ℝ) / 2 * ((n₀ : ℝ) / 2 + 1) * gnA F n₀ : ℝ) : ℂ) by push_cast; ring]
    congr 1; by_cases hn0 : n₀ = 0
    · cases F with
      | trivial => simp [gnA, SL2CUnitaryFamily.casimir2Val]
      | principal n _ _ => simp only [n₀, SL2CUnitaryFamily.minSpinTwo] at hn0; subst hn0; simp [gnA, SL2CUnitaryFamily.casimir2Val]
      | complementary _ _ _ => simp [gnA, SL2CUnitaryFamily.casimir2Val]
    · simp only [gnA, hn0, ↓reduceIte]
      have h1 : (n₀ : ℝ) / 2 ≠ 0 := by positivity
      have h2 : (n₀ : ℝ) / 2 + 1 ≠ 0 := by positivity
      field_simp [h1, h2]
  have hc1_eq : ⟪v₀, (sl2cGKModel F).casimir1 v₀⟫_ℂ = (F.casimir1Val : ℂ) := by
    have hK3_sq : ⟪gnK3 F v₀, gnK3 F v₀⟫_ℂ =
        (((gnA F n₀ * ((n₀ : ℝ) / 2)) ^ 2 + (gnC F (n₀ + 2) * gnDiagRad (n₀ + 2) (n₀ : ℤ)) ^ 2 : ℝ) : ℂ) := by
      have hne : (n₀, (n₀ : ℤ)) ≠ (n₀ + 2, (n₀ : ℤ)) := fun h => by have := congr_arg Prod.fst h; omega
      have horth : ⟪v₀, sl2cBasisOrZero F (n₀ + 2, (n₀ : ℤ))⟫_ℂ = 0 := by
        rw [sl2cBasisOrZero_inner F htop, if_neg hne]
      have hnorm_up : ((gnC F (n₀ + 2) * gnDiagRad (n₀ + 2) (n₀ : ℤ) : ℝ) : ℂ) *
          ((gnC F (n₀ + 2) * gnDiagRad (n₀ + 2) (n₀ : ℤ) : ℝ) : ℂ) *
          ⟪sl2cBasisOrZero F (n₀ + 2, (n₀ : ℤ)), sl2cBasisOrZero F (n₀ + 2, (n₀ : ℤ))⟫_ℂ =
          (((gnC F (n₀ + 2) * gnDiagRad (n₀ + 2) (n₀ : ℤ)) ^ 2 : ℝ) : ℂ) := by
        by_cases hm2 : (n₀ + 2, (n₀ : ℤ)) ∈ sl2cModelIndices F
        · rw [show sl2cBasisOrZero F (n₀ + 2, (n₀ : ℤ)) = sl2cBasis F (n₀ + 2, (n₀ : ℤ)) hm2 from dif_pos hm2,
            sl2cBasis_inner F hm2 hm2, if_pos rfl]; push_cast; ring
        · have htriv : F = .trivial := by
            cases F with
            | trivial => rfl
            | principal _ _ _ => exfalso; exact hm2 (sl2cModelIndices_add_two_n htop ⟨1, by simp [n₀, SL2CUnitaryFamily.minSpinTwo]⟩)
            | complementary _ _ _ => exfalso; exact hm2 (sl2cModelIndices_add_two_n htop ⟨1, by simp [n₀, SL2CUnitaryFamily.minSpinTwo]⟩)
          have hC0 : gnC F (n₀ + 2) = 0 := by unfold gnC; rw [if_pos (Or.inr htriv)]
          rw [hC0]; simp
      rw [hK3, inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, Complex.conj_ofReal, hv1, horth, ← inner_conj_symm _ v₀, horth, map_zero]
      simp only [mul_zero, sub_zero, zero_sub, sub_neg_eq_add, mul_one]
      rw [← mul_assoc, hnorm_up]; push_cast; ring
    have hKp_sq : ⟪gnKp F v₀, gnKp F v₀⟫_ℂ =
        (((gnC F (n₀ + 2) * (Real.sqrt ((2 * (n₀ : ℝ) + 2) * (2 * (n₀ : ℝ) + 4)) / 2)) ^ 2 : ℝ) : ℂ) := by
      rw [hKp, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc]
      by_cases hm2 : (n₀ + 2, (n₀ : ℤ) + 2) ∈ sl2cModelIndices F
      · rw [show sl2cBasisOrZero F (n₀ + 2, (n₀ : ℤ) + 2) = sl2cBasis F (n₀ + 2, (n₀ : ℤ) + 2) hm2 from dif_pos hm2,
          sl2cBasis_inner F hm2 hm2, if_pos rfl]; push_cast; ring
      · have htriv : F = .trivial := by
          cases F with
          | trivial => rfl
          | principal n' ρ' hρ' =>
            exfalso; exact hm2 (by
              have htop2 := sl2cModelIndices_top (SL2CUnitaryFamily.principal n' ρ' hρ') (n := n' + 2) ⟨1, rfl⟩
              simpa [n₀, SL2CUnitaryFamily.minSpinTwo] using htop2)
          | complementary σ' h0' h1' =>
            exfalso; exact hm2 (by
              have htop2 := sl2cModelIndices_top (SL2CUnitaryFamily.complementary σ' h0' h1') (n := 2) ⟨1, rfl⟩
              simpa [n₀, SL2CUnitaryFamily.minSpinTwo] using htop2)
        have hC0 : gnC F (n₀ + 2) = 0 := by unfold gnC; rw [if_pos (Or.inr htriv)]
        rw [hC0]; simp
    have hJpJm : ⟪v₀, gnJp F (gnJm F v₀)⟫_ℂ = (2 : ℂ) * (((n₀ : ℝ) / 2 : ℝ) : ℂ) := by
      have h := gn_comm_Jp_Jm F v₀
      have heq : gnJp F (gnJm F v₀) = gnJm F (gnJp F v₀) + (2 : ℂ) • gnJ3 F v₀ := eq_add_of_sub_eq' h
      rw [heq, hJp, map_zero, zero_add, hJ3, inner_smul_right, inner_smul_right, hv1, mul_one]
    have hKpKm : ⟪v₀, gnKp F (gnKm F v₀)⟫_ℂ = ⟪gnKp F v₀, gnKp F v₀⟫_ℂ - (2 : ℂ) * (((n₀ : ℝ) / 2 : ℝ) : ℂ) := by
      have h := gn_comm_Kp_Km F v₀
      have heq : gnKp F (gnKm F v₀) = gnKm F (gnKp F v₀) + (-2 : ℂ) • gnJ3 F v₀ := eq_add_of_sub_eq' h
      rw [heq, inner_add_right, ← gnKp_adj F, hJ3, inner_smul_right, inner_smul_right, hv1, mul_one]; ring
    simp only [casimir1, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      inner_sub_right, inner_add_right, inner_smul_right]
    change (⟪v₀, gnJ3 F (gnJ3 F v₀)⟫_ℂ + (1 / 2 : ℂ) * (⟪v₀, gnJp F (gnJm F v₀)⟫_ℂ + ⟪v₀, gnJm F (gnJp F v₀)⟫_ℂ)) -
      (⟪v₀, gnK3 F (gnK3 F v₀)⟫_ℂ + (1 / 2 : ℂ) * (⟪v₀, gnKp F (gnKm F v₀)⟫_ℂ + ⟪v₀, gnKm F (gnKp F v₀)⟫_ℂ)) = _
    rw [← gnJ3_herm F, ← gnK3_herm F, ← gnKp_adj F, hJ3, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hv1,
      hJp, map_zero, inner_zero_right, add_zero, hJpJm, hKpKm, hK3_sq, hKp_sq]
    rw [show (((n₀ : ℝ) / 2 : ℝ) : ℂ) * ((((n₀ : ℝ) / 2 : ℝ) : ℂ) * 1) + (1 / 2 : ℂ) * (2 * (((n₀ : ℝ) / 2 : ℝ) : ℂ)) -
        ((((gnA F n₀ * ((n₀ : ℝ) / 2)) ^ 2 + (gnC F (n₀ + 2) * gnDiagRad (n₀ + 2) (n₀ : ℤ)) ^ 2 : ℝ) : ℂ) +
          (1 / 2 : ℂ) * ((((gnC F (n₀ + 2) * (Real.sqrt ((2 * (n₀ : ℝ) + 2) * (2 * (n₀ : ℝ) + 4)) / 2)) ^ 2 : ℝ) : ℂ) -
            2 * (((n₀ : ℝ) / 2 : ℝ) : ℂ) +
            (((gnC F (n₀ + 2) * (Real.sqrt ((2 * (n₀ : ℝ) + 2) * (2 * (n₀ : ℝ) + 4)) / 2)) ^ 2 : ℝ) : ℂ))) =
        ((((n₀ : ℝ) / 2) ^ 2 + (n₀ : ℝ) - gnA F n₀ ^ 2 * ((n₀ : ℝ) / 2) ^ 2 -
          gnC F (n₀ + 2) ^ 2 * (gnDiagRad (n₀ + 2) (n₀ : ℤ) ^ 2 +
            (Real.sqrt ((2 * (n₀ : ℝ) + 2) * (2 * (n₀ : ℝ) + 4)) / 2) ^ 2) : ℝ) : ℂ) by push_cast; ring]
    congr 1
    have hrad_sum : gnDiagRad (n₀ + 2) (n₀ : ℤ) ^ 2 +
        (Real.sqrt ((2 * (n₀ : ℝ) + 2) * (2 * (n₀ : ℝ) + 4)) / 2) ^ 2 = ((n₀ : ℝ) + 1) * ((n₀ : ℝ) + 3) := by
      unfold gnDiagRad; rw [div_pow, div_pow, Real.sq_sqrt (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n₀]),
        Real.sq_sqrt (by positivity)]
      push_cast; ring
    rw [hrad_sum]
    cases F with
    | trivial => simp [n₀, SL2CUnitaryFamily.minSpinTwo, gnA, gnC, SL2CUnitaryFamily.casimir1Val]
    | principal n ρ hρ =>
      have hgt : (SL2CUnitaryFamily.principal n ρ hρ).minSpinTwo < n + 2 := by simp [SL2CUnitaryFamily.minSpinTwo]
      have hC2 := (gnC_sq_eq (SL2CUnitaryFamily.principal n ρ hρ) ⟨1, rfl⟩ hgt).1
      simp only [n₀, SL2CUnitaryFamily.minSpinTwo, SL2CUnitaryFamily.casimir1Val, SL2CUnitaryFamily.casimir2Val] at hC2 ⊢
      rw [show n + 2 * 1 = n + 2 by omega] at hC2
      rw [hC2]; unfold naimarkPoly
      have hden1 : ((n : ℝ) + 2) / 2 ≠ 0 := by positivity
      have hden2 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hden3 : (n : ℝ) + 3 ≠ 0 := by positivity
      by_cases hn0 : n = 0
      · subst hn0; simp only [gnA, ↓reduceIte]; norm_num; ring
      · simp only [gnA, hn0, ↓reduceIte, SL2CUnitaryFamily.casimir2Val]
        have hn_pos : (n : ℝ) ≠ 0 := by positivity
        have hden4 : (n : ℝ) / 2 ≠ 0 := by positivity
        have hden5 : (n : ℝ) / 2 + 1 ≠ 0 := by positivity
        rw [show ((n + 2 : ℕ) : ℝ) - 1 = (n : ℝ) + 1 by push_cast; ring,
          show ((n + 2 : ℕ) : ℝ) + 1 = (n : ℝ) + 3 by push_cast; ring,
          show ((n + 2 : ℕ) : ℝ) / 2 = (n : ℝ) / 2 + 1 by push_cast; ring]
        field_simp [hn_pos, hden2, hden3, hden4, hden5]; ring
    | complementary σ hσ0 hσ1 =>
      have hC2 := (gnC_sq_eq (SL2CUnitaryFamily.complementary σ hσ0 hσ1) ⟨1, rfl⟩ (by simp [SL2CUnitaryFamily.minSpinTwo])).1
      simp only [n₀, SL2CUnitaryFamily.minSpinTwo, SL2CUnitaryFamily.casimir1Val, SL2CUnitaryFamily.casimir2Val, gnA, ↓reduceIte] at hC2 ⊢
      rw [hC2]; unfold naimarkPoly; norm_num
  exact ⟨by rw [hC1_W, hc1_eq], by rw [hC2_W, hc2_eq]⟩

end
end SymmetryPhysics.Spacetime.Wigner
