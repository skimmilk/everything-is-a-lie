/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.ZeroSL2CGKModelsPack

/-!
# Irreducibility & Existence-Uniqueness for Admissible `(𝔰𝔩(2, ℂ), SU(2))`-Modules

Proves algebraic irreducibility `sl2cGKModel_isIrreducible F` and exact realization of Casimir
eigenvalues and `SU(2)` `K`-type towers (`sl2cGKModel_realizes_family F`) for every
`F : SL2CUnitaryFamily` (`trivial`, `principal n ρ`, and `complementary σ`), establishing the
complete existence-and-uniqueness theorem `sl2c_harish_chandra_existence_and_uniqueness` for
irreducible **admissible `SU(2)`-finite** unitary `(𝔰𝔩(2, ℂ), SU(2))`-modules.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open Complex SL2CUnitaryGKModule
open scoped InnerProductSpace Classical
noncomputable section

/-- **Algebraic Irreducibility of Every Gel'fand–Naimark Model `sl2cGKModel F`** (`trivial`,
`principal n ρ`, AND `complementary σ`). -/
theorem sl2cGKModel_isIrreducible (F : SL2CUnitaryFamily) : (sl2cGKModel F).IsIrreducible := by
  let M := sl2cGKModel F
  have hne : Nontrivial (SL2CModelCarrier F) :=
    ⟨⟨sl2cBasis F (F.minSpinTwo, (F.minSpinTwo : ℤ)) (sl2cModelIndices_top F F.hasKType_minSpinTwo), 0, fun h => by
      have h1 := congr_arg (fun x => sl2cCoord F x (F.minSpinTwo, (F.minSpinTwo : ℤ))) h
      rw [sl2cCoord_basis, if_pos rfl] at h1; change (1 : ℂ) = 0 at h1; norm_num at h1⟩⟩
  refine ⟨hne, fun S hJ3 hJp hJm hK3 hKp hKm => ?_⟩
  by_cases hbot : S = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨v, hvS, hv0⟩ : ∃ v ∈ S, v ≠ 0 := by
      by_contra h; push Not at h; exact hbot (eq_bot_iff.mpr fun x hx => h x hx)
    -- Step 1: Project onto a single `J₃`-eigenspace using Lagrange interpolation in `J₃`:
    have hex_d : ∃ (d : ℤ) (w : SL2CModelCarrier F), w ∈ S ∧ w ≠ 0 ∧ ∀ m e, sl2cCoord F w (m, e) ≠ 0 → e = d := by
      let ds : Finset ℤ := ((sl2c_finite_supp F v).1.toFinset).image Prod.snd
      have hds_ne : ds.Nonempty := by
        have hne_s : (sl2c_finite_supp F v).1.toFinset.Nonempty := by
          by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
          apply hv0; apply Subtype.ext; apply lp.ext; funext p
          by_contra hc; exact Finset.notMem_empty p (hem ▸ (Set.Finite.mem_toFinset _).mpr hc)
        exact hne_s.image Prod.snd
      obtain ⟨d₀, hd₀_mem⟩ := hds_ne
      let other : Finset ℤ := ds.erase d₀
      have hprod (s : Finset ℤ) : ∃ u ∈ S, ∀ m e,
          sl2cCoord F u (m, e) = (∏ e' ∈ s, ((((e : ℝ) / 2 : ℝ) : ℂ) - (((e' : ℝ) / 2 : ℝ) : ℂ))) * sl2cCoord F v (m, e) := by
        induction s using Finset.induction with
        | empty => exact ⟨v, hvS, fun _ _ => by simp⟩
        | insert a s ha ih =>
          rcases ih with ⟨u, huS, huc⟩
          refine ⟨gnJ3 F u - (((a : ℝ) / 2 : ℝ) : ℂ) • u, S.sub_mem (hJ3 u huS) (S.smul_mem _ huS), fun m e => ?_⟩
          change sl2cCoord F (gnJ3 F u) (m, e) - (((a : ℝ) / 2 : ℝ) : ℂ) * sl2cCoord F u (m, e) = _
          rw [gnJ3_coord, huc, Finset.prod_insert ha]; ring
      obtain ⟨w, hwS, hwc⟩ := hprod other
      have hw0 : w ≠ 0 := by
        obtain ⟨⟨m₀, d₀'⟩, hm₀_mem, hm₀_snd⟩ := Finset.mem_image.mp hd₀_mem
        dsimp only at hm₀_snd; rw [hm₀_snd] at hm₀_mem
        intro h0; have hc0 := congr_arg (fun x => sl2cCoord F x (m₀, d₀)) h0
        rw [hwc] at hc0
        have hprod_ne : (∏ e' ∈ other, ((((d₀ : ℝ) / 2 : ℝ) : ℂ) - (((e' : ℝ) / 2 : ℝ) : ℂ))) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun e' he' hsub => by
            have heq : (d₀ : ℝ) = (e' : ℝ) := by linarith [Complex.ofReal_injective (sub_eq_zero.mp hsub)]
            exact (Finset.ne_of_mem_erase he').symm (by exact_mod_cast heq)
        exact ((Set.Finite.mem_toFinset _).mp hm₀_mem) ((mul_eq_zero.mp hc0).resolve_left hprod_ne)
      refine ⟨d₀, w, hwS, hw0, fun m e hne => ?_⟩
      by_contra hed
      have he_mem : e ∈ other := Finset.mem_erase.mpr ⟨hed, Finset.mem_image.mpr
        ⟨(m, e), (Set.Finite.mem_toFinset _).mpr fun h0 => hne (by rw [hwc, h0, mul_zero]), rfl⟩⟩
      apply hne; rw [hwc, Finset.prod_eq_zero he_mem (sub_self (((e : ℝ) / 2 : ℝ) : ℂ)), zero_mul]
    obtain ⟨d₀, w, hwS, hw0, hwd⟩ := hex_d
    -- Step 2: Pick maximal `m₀` in support of `w`, apply `J₊^{r₀}` to isolate `|m₀, m₀⟩ ∈ S`:
    have hex_hw : ∃ (m₀ : ℕ) (hm₀ : F.hasKType m₀), sl2cBasis F (m₀, (m₀ : ℤ)) (sl2cModelIndices_top F hm₀) ∈ S := by
      let ms : Finset ℕ := ((sl2c_finite_supp F w).1.toFinset).image Prod.fst
      have hms_ne : ms.Nonempty := by
        have hne_s : (sl2c_finite_supp F w).1.toFinset.Nonempty := by
          by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem
          apply hw0; apply Subtype.ext; apply lp.ext; funext p
          by_contra hc; exact Finset.notMem_empty p (hem ▸ (Set.Finite.mem_toFinset _).mpr hc)
        exact hne_s.image Prod.fst
      let m₀ : ℕ := ms.max' hms_ne
      have hm₀_mem : (m₀, d₀) ∈ sl2cModelIndices F ∧ sl2cCoord F w (m₀, d₀) ≠ 0 := by
        obtain ⟨⟨m', e'⟩, hme, hm_eq⟩ := Finset.mem_image.mp (Finset.max'_mem ms hms_ne)
        dsimp only at hm_eq; rw [hm_eq] at hme
        have hne : sl2cCoord F w (m₀, e') ≠ 0 := (Set.Finite.mem_toFinset _).mp hme
        have he_eq : e' = d₀ := hwd m₀ e' hne; rw [he_eq] at hne
        exact ⟨(sl2c_finite_supp F w).2 (m₀, d₀) hne, hne⟩
      rcases hm₀_mem.1 with ⟨hm₀_k, r₀, hr₀, hdeq⟩; dsimp only at hm₀_k hr₀ hdeq
      have hpow (k : ℕ) (hk : k ≤ r₀) :
          ((gnJp F) ^ k) w ∈ S ∧
          sl2cCoord F (((gnJp F) ^ k) w) (m₀, d₀ + 2 * (k : ℤ)) ≠ 0 ∧
          ∀ m e, sl2cCoord F (((gnJp F) ^ k) w) (m, e) ≠ 0 → m ≤ m₀ ∧ e = d₀ + 2 * (k : ℤ) := by
        induction k with
        | zero =>
          refine ⟨hwS, by simpa using hm₀_mem.2, fun m e hne => ⟨?_, by simpa using hwd m e hne⟩⟩
          exact Finset.le_max' ms m (Finset.mem_image.mpr ⟨(m, e), (Set.Finite.mem_toFinset _).mpr hne, rfl⟩)
        | succ k ih =>
          rcases ih (by omega) with ⟨huS, huc, hsupp⟩
          set u := ((gnJp F) ^ k) w
          have hstep_eq : ((gnJp F) ^ (k + 1)) w = gnJp F u := by rw [pow_succ', Module.End.mul_apply]
          rw [hstep_eq]
          refine ⟨hJp u huS, ?_, ?_⟩
          · have hmem_k : (m₀, d₀ + 2 * (k : ℤ)) ∈ sl2cModelIndices F := ⟨hm₀_k, r₀ - k, by omega, by omega⟩
            have hlt : d₀ + 2 * (k : ℤ) < (m₀ : ℤ) := by omega
            rw [show d₀ + 2 * ((k + 1 : ℕ) : ℤ) = (d₀ + 2 * (k : ℤ)) + 2 by push_cast; ring,
              gnJp_coord F u m₀ (d₀ + 2 * (k : ℤ)) hmem_k hlt]
            refine mul_ne_zero (Complex.ofReal_ne_zero.mpr ?_) huc
            unfold su2JpAmp; apply div_ne_zero _ two_ne_zero
            exact (Real.sqrt_pos.mpr (mul_pos (by exact_mod_cast (show (0 : ℤ) < (m₀ : ℤ) - (d₀ + 2 * (k : ℤ)) by omega))
              (by exact_mod_cast (show (0 : ℤ) < (m₀ : ℤ) + (d₀ + 2 * (k : ℤ)) + 2 by omega)))).ne'
          · intro m e hne
            have hme : (m, e) ∈ sl2cModelIndices F := (sl2c_finite_supp F (gnJp F u)).2 (m, e) hne
            have hu_ne : sl2cCoord F u (m, e - 2) ≠ 0 := by
              by_contra h0
              by_cases hmp : (m, e - 2) ∈ sl2cModelIndices F
              · have hc := gnJp_coord F u m (e - 2) hmp (by have := sl2cModelIndices_bounds hme; omega)
                rw [sub_add_cancel, h0, mul_zero] at hc; exact hne hc
              · have hzero : sl2cCoord F (gnJp F u) (m, e) = 0 := by
                  let L₁ : SL2CModelCarrier F →ₗ[ℂ] ℂ :=
                    { toFun := fun x => sl2cCoord F (gnJp F x) (m, e)
                      map_add' := fun a b => by rw [map_add]; rfl
                      map_smul' := fun c a => by rw [map_smul]; rfl }
                  exact LinearMap.congr_fun (sl2cModel_linear_eq F (L₁ := L₁) (L₂ := 0) fun ⟨m', e'⟩ hm' => by
                    change sl2cCoord F (gnJp F (sl2cBasis F (m', e') hm')) (m, e) = 0
                    rw [show sl2cBasis F (m', e') hm' = sl2cBasisOrZero F (m', e') from (dif_pos hm').symm, gnJp_basisOrZero]
                    change ((su2JpAmp m' e' : ℝ) : ℂ) * sl2cCoord F (sl2cBasisOrZero F (m', e' + 2)) (m, e) = 0
                    by_cases h2' : (m', e' + 2) ∈ sl2cModelIndices F
                    · rw [show sl2cBasisOrZero F (m', e' + 2) = sl2cBasis F (m', e' + 2) h2' from dif_pos h2',
                        sl2cCoord_basis, if_neg (fun heq => by
                          rcases Prod.mk.inj heq with ⟨rfl, he⟩; apply hmp; rw [he, show e' + 2 - 2 = e' by omega]; exact hm'), mul_zero]
                    · rw [show sl2cBasisOrZero F (m', e' + 2) = 0 from dif_neg h2']; exact mul_eq_zero.mpr (Or.inr rfl)) u
                exact hne hzero
            rcases hsupp m (e - 2) hu_ne with ⟨hm_le, he_eq⟩
            exact ⟨hm_le, by push_cast; omega⟩
      rcases hpow r₀ le_rfl with ⟨huS, huc, hsupp⟩
      have hd_top : d₀ + 2 * (r₀ : ℤ) = (m₀ : ℤ) := by omega
      have hu_eq : ((gnJp F) ^ r₀) w =
          sl2cCoord F (((gnJp F) ^ r₀) w) (m₀, (m₀ : ℤ)) • sl2cBasis F (m₀, (m₀ : ℤ)) (sl2cModelIndices_top F hm₀_k) := by
        apply Subtype.ext; apply lp.ext; funext ⟨m, e⟩
        change sl2cCoord F (((gnJp F) ^ r₀) w) (m, e) =
          sl2cCoord F (((gnJp F) ^ r₀) w) (m₀, (m₀ : ℤ)) * sl2cCoord F (sl2cBasis F (m₀, (m₀ : ℤ)) _) (m, e)
        rw [sl2cCoord_basis]; by_cases hme : (m, e) = (m₀, (m₀ : ℤ))
        · rcases Prod.mk.inj hme with ⟨rfl, rfl⟩; simp
        · rw [if_neg hme, mul_zero]; by_contra hne
          rcases hsupp m e hne with ⟨hm_le, he_eq⟩
          have hb := sl2cModelIndices_bounds ((sl2c_finite_supp F _).2 (m, e) hne)
          exact hme (Prod.ext (by omega) (by omega))
      rw [hd_top] at huc; rw [hu_eq] at huS
      have hsc := S.smul_mem ((sl2cCoord F (((gnJp F) ^ r₀) w) (m₀, (m₀ : ℤ)))⁻¹) huS
      rw [smul_smul, inv_mul_cancel₀ huc, one_smul] at hsc
      exact ⟨m₀, hm₀_k, hsc⟩
    -- Step 3: Climb up via `K₊` and step down via `naimarkDown` to reach EVERY highest-weight vector:
    obtain ⟨m₀, hm₀_k, hm₀S⟩ := hex_hw
    have hclimb_up : ∀ (m : ℕ) (hm : F.hasKType m), sl2cBasis F (m, (m : ℤ)) (sl2cModelIndices_top F hm) ∈ S →
        ∀ (hm2 : F.hasKType (m + 2)), sl2cBasis F (m + 2, ((m + 2 : ℕ) : ℤ)) (sl2cModelIndices_top F hm2) ∈ S := by
      intro m hm hmem hm2
      have hKpm := hKp _ hmem
      change gnKp F _ ∈ S at hKpm
      rw [gnKp_basis F (sl2cModelIndices_top F hm)] at hKpm
      have hamp1 : su2JpAmp m (m : ℤ) = 0 := by simp [su2JpAmp]
      have hamp3 : Real.sqrt (((m : ℝ) - ((m : ℤ) : ℝ)) * ((m : ℝ) - ((m : ℤ) : ℝ) - 2)) = 0 := by simp
      rw [hamp1, hamp3] at hKpm
      simp only [mul_zero, zero_div, Complex.ofReal_zero, zero_smul, zero_add, sub_zero,
        show (m : ℤ) + 2 = ((m + 2 : ℕ) : ℤ) by push_cast; ring] at hKpm
      rw [show sl2cBasisOrZero F (m + 2, ((m + 2 : ℕ) : ℤ)) =
        sl2cBasis F (m + 2, ((m + 2 : ℕ) : ℤ)) (sl2cModelIndices_top F hm2) from dif_pos (sl2cModelIndices_top F hm2)] at hKpm
      have hC_pos : 0 < gnC F (m + 2) := (gnC_sq_eq F hm2 (Nat.lt_of_le_of_lt (F.minSpinTwo_le_of_hasKType hm) (by omega))).2
      have hc_ne : ((gnC F (m + 2) * (Real.sqrt (((m : ℝ) + (m : ℝ) + 2) * ((m : ℝ) + (m : ℝ) + 4)) / 2) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (mul_ne_zero hC_pos.ne' (div_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' two_ne_zero))
      rw [show (((m : ℤ) : ℝ)) = (m : ℝ) by norm_num] at hKpm
      have hsc := S.smul_mem
        (((gnC F (m + 2) * (Real.sqrt (((m : ℝ) + (m : ℝ) + 2) * ((m : ℝ) + (m : ℝ) + 4)) / 2) : ℝ) : ℂ)⁻¹) hKpm
      rwa [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hsc
    have hstep_dn : ∀ (m : ℕ) (hm : F.hasKType m) (hgt : F.minSpinTwo < m),
        sl2cBasis F (m, (m : ℤ)) (sl2cModelIndices_top F hm) ∈ S →
        ∀ (hm2 : F.hasKType (m - 2)), sl2cBasis F (m - 2, ((m - 2 : ℕ) : ℤ)) (sl2cModelIndices_top F hm2) ∈ S := by
      intro m hm hgt hmem hm2
      have h2m : 2 ≤ m := by
        cases F with
        | trivial => simp [SL2CUnitaryFamily.hasKType] at hm; simp [SL2CUnitaryFamily.minSpinTwo] at hgt; omega
        | principal n₀ _ _ => rcases hm with ⟨k, hk⟩; simp [SL2CUnitaryFamily.minSpinTwo] at hgt; omega
        | complementary _ _ _ => rcases hm with ⟨k, hk⟩; simp [SL2CUnitaryFamily.minSpinTwo] at hgt; omega
      have htop_m := sl2cModelIndices_top F hm
      have hdn_m : (m - 2, ((m - 2 : ℕ) : ℤ)) ∈ sl2cModelIndices F := sl2cModelIndices_top F hm2
      let w := M.naimarkDown (((m - 2 : ℕ) : ℝ) / 2) (sl2cBasis F (m, (m : ℤ)) htop_m)
      have hwS' : w ∈ S := by
        dsimp only [w, naimarkDown]
        refine S.sub_mem (S.sub_mem (hKm _ hmem) (S.smul_mem _ (hJm _ (hK3 _ hmem))))
          (S.smul_mem _ (hJm _ (hJm _ (hKp _ hmem))))
      have hW_m : sl2cBasis F (m, (m : ℤ)) htop_m ∈ M.highestWeightSpace m := by
        rw [M.mem_highestWeightSpace]; refine ⟨?_, ?_⟩
        · dsimp only [M, sl2cGKModel]
          rw [show sl2cBasis F (m, (m : ℤ)) htop_m = sl2cBasisOrZero F (m, (m : ℤ)) from (dif_pos htop_m).symm, gnJ3_basisOrZero]; push_cast; rfl
        · dsimp only [M, sl2cGKModel]
          rw [show sl2cBasis F (m, (m : ℤ)) htop_m = sl2cBasisOrZero F (m, (m : ℤ)) from (dif_pos htop_m).symm, gnJp_basisOrZero]; simp [su2JpAmp]
      have hw_W : w ∈ M.highestWeightSpace (m - 2) := by
        have h1 := M.naimarkDown_highestWeight (m := m) (by omega) hW_m
        have hcast : ((m - 2 : ℕ) : ℝ) / 2 = (m : ℝ) / 2 - 1 := by rw [Nat.cast_sub h2m]; norm_num; ring
        rw [M.mem_highestWeightSpace]; rw [← hcast] at h1; exact h1
      have hw_span : w ∈ Submodule.span ℂ {sl2cBasis F (m - 2, ((m - 2 : ℕ) : ℤ)) hdn_m} := by
        have hmem_ker : w ∈ (LinearMap.ker (gnJ3 F - ((((m - 2 : ℕ) : ℝ) / 2 : ℝ) : ℂ) • LinearMap.id) ⊓ LinearMap.ker (gnJp F) :
            Submodule ℂ (SL2CModelCarrier F)) := by
          rw [M.mem_highestWeightSpace] at hw_W
          exact Submodule.mem_inf.mpr ⟨by
            rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]; exact sub_eq_zero.mpr hw_W.1,
            LinearMap.mem_ker.mpr hw_W.2⟩
        rw [gn_highestWeight_eq_span F (m - 2),
          show sl2cBasisOrZero F (m - 2, ((m - 2 : ℕ) : ℤ)) = sl2cBasis F (m - 2, ((m - 2 : ℕ) : ℤ)) hdn_m from dif_pos hdn_m] at hmem_ker
        exact hmem_ker
      rcases Submodule.mem_span_singleton.mp hw_span with ⟨c, hc⟩
      have hc_ne : c ≠ 0 := by
        intro hc0; rw [hc0, zero_smul] at hc
        have hW_dn : sl2cBasis F (m - 2, ((m - 2 : ℕ) : ℤ)) hdn_m ∈ M.highestWeightSpace (m - 2) := by
          rw [M.mem_highestWeightSpace]; refine ⟨?_, ?_⟩
          · dsimp only [M, sl2cGKModel]
            rw [show sl2cBasis F _ hdn_m = sl2cBasisOrZero F _ from (dif_pos hdn_m).symm, gnJ3_basisOrZero]; push_cast; rfl
          · dsimp only [M, sl2cGKModel]
            rw [show sl2cBasis F _ hdn_m = sl2cBasisOrZero F _ from (dif_pos hdn_m).symm, gnJp_basisOrZero]; simp [su2JpAmp]
        have hadj := M.naimarkDown_adj (n := m - 2) (w := sl2cBasis F (m, (m : ℤ)) htop_m) hW_dn
        change ⟪_, w⟫_ℂ = _ at hadj
        rw [← hc, inner_zero_right] at hadj
        have hKp_dn := gnKp_basis F hdn_m
        have hamp1 : su2JpAmp (m - 2) ((m - 2 : ℕ) : ℤ) = 0 := by simp [su2JpAmp]
        have hamp3 : Real.sqrt ((((m - 2 : ℕ) : ℝ) - (((m - 2 : ℕ) : ℤ) : ℝ)) * (((m - 2 : ℕ) : ℝ) - (((m - 2 : ℕ) : ℤ) : ℝ) - 2)) = 0 := by simp
        rw [hamp1, hamp3] at hKp_dn
        simp only [mul_zero, zero_div, Complex.ofReal_zero, zero_smul, zero_add, sub_zero,
          Nat.sub_add_cancel h2m, show (((m - 2 : ℕ) : ℤ) + 2) = (m : ℤ) by omega] at hKp_dn
        rw [show sl2cBasisOrZero F (m, (m : ℤ)) = sl2cBasis F (m, (m : ℤ)) htop_m from dif_pos htop_m] at hKp_dn
        dsimp only [M, sl2cGKModel] at hadj
        rw [hKp_dn, inner_smul_left, Complex.conj_ofReal, sl2cBasis_inner F htop_m htop_m, if_pos rfl, mul_one] at hadj
        have hC_pos : 0 < gnC F m := (gnC_sq_eq F hm hgt).2
        have hpos : (0 : ℝ) < gnC F m * (Real.sqrt ((((m - 2 : ℕ) : ℝ) + (((m - 2 : ℕ) : ℤ) : ℝ) + 2) *
            (((m - 2 : ℕ) : ℝ) + (((m - 2 : ℕ) : ℤ) : ℝ) + 4)) / 2) :=
          mul_pos hC_pos (div_pos (Real.sqrt_pos.mpr (by positivity)) two_pos)
        exact hpos.ne' (Complex.ofReal_injective hadj.symm)
      rw [← hc] at hwS'
      have hsc := S.smul_mem c⁻¹ hwS'
      rwa [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hsc
    -- Step 4: Descend to `F.minSpinTwo`, climb to all `n` with `F.hasKType n`, descend by `J₋` to all `|n, d⟩`:
    have hminS : sl2cBasis F (F.minSpinTwo, (F.minSpinTwo : ℤ)) (sl2cModelIndices_top F F.hasKType_minSpinTwo) ∈ S := by
      have hdesc : ∀ (k : ℕ) (hk : F.hasKType (F.minSpinTwo + 2 * k)),
          sl2cBasis F (F.minSpinTwo + 2 * k, ((F.minSpinTwo + 2 * k : ℕ) : ℤ)) (sl2cModelIndices_top F hk) ∈ S →
          sl2cBasis F (F.minSpinTwo, (F.minSpinTwo : ℤ)) (sl2cModelIndices_top F F.hasKType_minSpinTwo) ∈ S := by
        intro k; induction k with
        | zero => intro _ h; simpa using h
        | succ k ih =>
          intro hk hmem
          have hk' : F.hasKType (F.minSpinTwo + 2 * k) := by
            cases F with
            | trivial => simp [SL2CUnitaryFamily.hasKType, SL2CUnitaryFamily.minSpinTwo] at hk
            | principal _ _ _ => exact ⟨k, rfl⟩
            | complementary _ _ _ => exact ⟨k, by simp [SL2CUnitaryFamily.minSpinTwo]⟩
          have hsub_eq : F.minSpinTwo + 2 * (k + 1) - 2 = F.minSpinTwo + 2 * k := by omega
          have hdn := hstep_dn (F.minSpinTwo + 2 * (k + 1)) hk (by omega) hmem (hsub_eq ▸ hk')
          have hmem' : sl2cBasis F (F.minSpinTwo + 2 * k, ((F.minSpinTwo + 2 * k : ℕ) : ℤ)) (sl2cModelIndices_top F hk') ∈ S := by
            convert hdn using 1; apply Subtype.ext; apply lp.ext; funext q
            change (sl2cBasisVec (F.minSpinTwo + 2 * k, ((F.minSpinTwo + 2 * k : ℕ) : ℤ)) : ℕ × ℤ → ℂ) q =
              (sl2cBasisVec (F.minSpinTwo + 2 * (k + 1) - 2, ((F.minSpinTwo + 2 * (k + 1) - 2 : ℕ) : ℤ)) : ℕ × ℤ → ℂ) q
            rw [hsub_eq]
          exact ih hk' hmem'
      cases F with
      | trivial => simp only [SL2CUnitaryFamily.hasKType] at hm₀_k; subst hm₀_k; exact hm₀S
      | principal n₀ _ _ => rcases hm₀_k with ⟨k, rfl⟩; exact hdesc k ⟨k, rfl⟩ hm₀S
      | complementary _ _ _ =>
        rcases hm₀_k with ⟨k, rfl⟩; exact hdesc k ⟨k, by simp [SL2CUnitaryFamily.minSpinTwo]⟩ (by simpa [SL2CUnitaryFamily.minSpinTwo] using hm₀S)
    have hall_hw : ∀ (n : ℕ) (hn : F.hasKType n), sl2cBasis F (n, (n : ℤ)) (sl2cModelIndices_top F hn) ∈ S := by
      have hup : ∀ (k : ℕ) (hk : F.hasKType (F.minSpinTwo + 2 * k)),
          sl2cBasis F (F.minSpinTwo + 2 * k, ((F.minSpinTwo + 2 * k : ℕ) : ℤ)) (sl2cModelIndices_top F hk) ∈ S := by
        intro k; induction k with
        | zero => intro _; simpa using hminS
        | succ k ih =>
          intro hk
          have hk' : F.hasKType (F.minSpinTwo + 2 * k) := by
            cases F with
            | trivial => simp [SL2CUnitaryFamily.hasKType, SL2CUnitaryFamily.minSpinTwo] at hk
            | principal _ _ _ => exact ⟨k, rfl⟩
            | complementary _ _ _ => exact ⟨k, by simp [SL2CUnitaryFamily.minSpinTwo]⟩
          exact hclimb_up (F.minSpinTwo + 2 * k) hk' (ih hk') hk
      intro n hn
      cases F with
      | trivial => simp only [SL2CUnitaryFamily.hasKType] at hn; subst hn; exact hminS
      | principal n₀ _ _ => rcases hn with ⟨k, rfl⟩; exact hup k ⟨k, rfl⟩
      | complementary _ _ _ => rcases hn with ⟨k, rfl⟩; simpa [SL2CUnitaryFamily.minSpinTwo] using hup k ⟨k, by simp [SL2CUnitaryFamily.minSpinTwo]⟩
    have hall_basis : ∀ p (hp : p ∈ sl2cModelIndices F), sl2cBasis F p hp ∈ S := by
      intro ⟨n, d⟩ h
      rcases h with ⟨hn, r, hr, hdeq⟩; dsimp only at hn hr hdeq; subst hdeq
      induction r with
      | zero => simpa using hall_hw n hn
      | succ r ih =>
        have hprev : (n, (n : ℤ) - 2 * (r : ℤ)) ∈ sl2cModelIndices F := ⟨hn, r, by omega, rfl⟩
        have hcurr : (n, (n : ℤ) - 2 * ((r + 1 : ℕ) : ℤ)) ∈ sl2cModelIndices F := ⟨hn, r + 1, hr, rfl⟩
        have hJm_mem := hJm _ (ih (by omega))
        change gnJm F _ ∈ S at hJm_mem
        rw [show sl2cBasis F (n, (n : ℤ) - 2 * (r : ℤ)) hprev = sl2cBasisOrZero F (n, (n : ℤ) - 2 * (r : ℤ)) from (dif_pos hprev).symm,
          gnJm_basisOrZero, show (n : ℤ) - 2 * (r : ℤ) - 2 = (n : ℤ) - 2 * ((r + 1 : ℕ) : ℤ) by push_cast; ring,
          show sl2cBasisOrZero F (n, (n : ℤ) - 2 * ((r + 1 : ℕ) : ℤ)) =
            sl2cBasis F (n, (n : ℤ) - 2 * ((r + 1 : ℕ) : ℤ)) hcurr from dif_pos hcurr] at hJm_mem
        have hamp : ((su2JmAmp n ((n : ℤ) - 2 * (r : ℤ)) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by
          unfold su2JmAmp; apply div_ne_zero _ two_ne_zero
          exact (Real.sqrt_pos.mpr (mul_pos (by push_cast; linarith [show (r : ℝ) + 1 ≤ (n : ℝ) by exact_mod_cast hr])
            (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) r]))).ne')
        have hsc := S.smul_mem (((su2JmAmp n ((n : ℤ) - 2 * (r : ℤ)) : ℝ) : ℂ)⁻¹) hJm_mem
        rwa [smul_smul, inv_mul_cancel₀ hamp, one_smul] at hsc
    refine eq_top_iff.mpr fun x _ => ?_
    have hq : Submodule.mkQ S = 0 := sl2cModel_linear_eq F (L₁ := Submodule.mkQ S) (L₂ := 0) fun p hp =>
      (Submodule.Quotient.mk_eq_zero S).mpr (hall_basis p hp)
    exact (Submodule.Quotient.mk_eq_zero S).mp (LinearMap.congr_fun hq x)

/-- Exact Casimir eigenvalues, multiplicity-one `K`-types, and `SU(2)` `K`-type tower of `sl2cGKModel F`. -/
theorem sl2cGKModel_realizes_family (F : SL2CUnitaryFamily) :
    (∀ v : SL2CModelCarrier F, (sl2cGKModel F).casimir1 v = (F.casimir1Val : ℂ) • v) ∧
    (∀ v : SL2CModelCarrier F, (sl2cGKModel F).casimir2 v = (F.casimir2Val : ℂ) • v) ∧
    (∀ m : ℕ, Module.finrank ℂ ((sl2cGKModel F).highestWeightSpace m) ≤ 1) ∧
    (∀ m : ℕ, (sl2cGKModel F).highestWeightSpace m ≠ ⊥ ↔ F.hasKType m) := by
  have hirr := sl2cGKModel_isIrreducible F
  obtain ⟨⟨c₁, c₂⟩, ⟨hC₁, hC₂⟩, _⟩ := (sl2cGKModel F).casimirs_are_scalars hirr
  have hmin := sl2cGKModel_casimir_on_minSpin F
  set v₀ := sl2cBasis F (F.minSpinTwo, (F.minSpinTwo : ℤ)) (sl2cModelIndices_top F F.hasKType_minSpinTwo)
  have hv₀0 : v₀ ≠ 0 := fun h => by
    have h1 := congr_arg (fun x => sl2cCoord F x (F.minSpinTwo, (F.minSpinTwo : ℤ))) h
    rw [sl2cCoord_basis, if_pos rfl] at h1; change (1 : ℂ) = 0 at h1; norm_num at h1
  have hc1 : c₁ = F.casimir1Val := Complex.ofReal_injective (smul_left_injective ℂ hv₀0 ((hC₁ v₀).symm.trans hmin.1))
  have hc2 : c₂ = F.casimir2Val := Complex.ofReal_injective (smul_left_injective ℂ hv₀0 ((hC₂ v₀).symm.trans hmin.2))
  have hK (m : ℕ) : (sl2cGKModel F).highestWeightSpace m ≠ ⊥ ↔ F.hasKType m := by
    have heq : (sl2cGKModel F).highestWeightSpace m = Submodule.span ℂ {sl2cBasisOrZero F (m, (m : ℤ))} :=
      gn_highestWeight_eq_span F m
    rw [heq]; by_cases hm : F.hasKType m
    · rw [show sl2cBasisOrZero F (m, (m : ℤ)) = sl2cBasis F (m, (m : ℤ)) (sl2cModelIndices_top F hm) from
        dif_pos (sl2cModelIndices_top F hm)]
      exact ⟨fun _ => hm, fun _ hbot => by
        have hmem : sl2cBasis F (m, (m : ℤ)) (sl2cModelIndices_top F hm) = 0 :=
          (Submodule.mem_bot ℂ).mp (hbot ▸ Submodule.subset_span (Set.mem_singleton _))
        have h1 := congr_arg (fun x => sl2cCoord F x (m, (m : ℤ))) hmem
        rw [sl2cCoord_basis, if_pos rfl] at h1; change (1 : ℂ) = 0 at h1; norm_num at h1⟩
    · have hnot : (m, (m : ℤ)) ∉ sl2cModelIndices F := fun h => hm h.1
      rw [show sl2cBasisOrZero F (m, (m : ℤ)) = 0 from dif_neg hnot, Submodule.span_zero_singleton]
      exact ⟨fun h => absurd rfl h, fun h => absurd h hm⟩
  have hdim (m : ℕ) : Module.finrank ℂ ((sl2cGKModel F).highestWeightSpace m) ≤ 1 := by
    have heq : (sl2cGKModel F).highestWeightSpace m = Submodule.span ℂ {sl2cBasisOrZero F (m, (m : ℤ))} :=
      gn_highestWeight_eq_span F m
    rw [heq]
    by_cases h0 : sl2cBasisOrZero F (m, (m : ℤ)) = 0
    · rw [h0, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
    · rw [finrank_span_singleton h0]
  exact ⟨fun v => by rw [hC₁ v, hc1], fun v => by rw [hC₂ v, hc2], hdim, hK⟩

/-- **Complete Harish-Chandra / Gel'fand–Naimark Classification (Existence + Uniqueness)** for
irreducible **admissible `SU(2)`-finite** unitary `(𝔰𝔩(2, ℂ), SU(2))`-modules:
1. *(Existence)* Every `F : SL2CUnitaryFamily` (`trivial`, `principal n ρ`, `complementary σ`) is
   realized by the explicit irreducible admissible `SU(2)`-finite module `sl2cGKModel F`.
2. *(Uniqueness)* Every irreducible admissible `SU(2)`-finite unitary `(𝔰𝔩(2, ℂ), SU(2))`-module
   has `SU(2)` `K`-type multiplicities `≤ 1` and matches a unique `F : SL2CUnitaryFamily`. -/
theorem sl2c_harish_chandra_existence_and_uniqueness :
    (∀ F : SL2CUnitaryFamily,
      (sl2cGKModel F).IsIrreducible ∧
      (∀ v, (sl2cGKModel F).casimir1 v = (F.casimir1Val : ℂ) • v) ∧
      (∀ v, (sl2cGKModel F).casimir2 v = (F.casimir2Val : ℂ) • v) ∧
      (∀ m, (sl2cGKModel F).highestWeightSpace m ≠ ⊥ ↔ F.hasKType m)) ∧
    (∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] (M : SL2CUnitaryGKModule V),
      M.IsIrreducible →
      ∃! F : SL2CUnitaryFamily,
        (∀ v : V, M.casimir1 v = (F.casimir1Val : ℂ) • v) ∧
        (∀ v : V, M.casimir2 v = (F.casimir2Val : ℂ) • v) ∧
        (∀ m : ℕ, Module.finrank ℂ (M.highestWeightSpace m) ≤ 1) ∧
        (∀ m : ℕ, M.highestWeightSpace m ≠ ⊥ ↔ F.hasKType m)) :=
  ⟨fun F => ⟨sl2cGKModel_isIrreducible F, (sl2cGKModel_realizes_family F).1,
      (sl2cGKModel_realizes_family F).2.1, (sl2cGKModel_realizes_family F).2.2.2⟩,
   fun M hirr => M.sl2c_harish_chandra_classification hirr⟩

end
end SymmetryPhysics.Spacetime.Wigner
