/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder.StandardFreeScalarInstance
import SymmetryPhysics.Spacetime.Wightman.PureWightmanFreeDirac4D
import SymmetryPhysics.Spacetime.Wightman.FreeDiracReehSchliederCyclicity4D

/-!
# 4D Free Massive Dirac `StandardWightmanField4D` Instance

Instantiates `StandardWightmanField4D diracSpinorRep4D (FermionicFockHilbert m)` (`m > 0`):
1. **Domain Schwartz Continuity (`diracDomainOp_domain_continuous`):** Proves strong Schwartz
   continuity of `f ↦ ψ_α(f) ψ` on every finite-particle vector `ψ : fermionicFockDomain m` using
   the universal Fock sector norm bounds (`norm_createSector_le`, `norm_annihilSector_le`).
2. **Global `*-Algebra` Vacuum Cyclicity (`freeDiracPureWightmanField_global_star_cyclic`):**
   Derives global vacuum cyclicity of mixed `ψ`/`ψ†` words directly from fermionic CAR Fock-space
   completeness (`freeDirac_global_translated_monomials_dense` on `Set.univ`, non-circular).
3. **All-Pair Spacelike Anticommutativity (`freeDiracPureWightmanField_star_anticomm`):**
   Proves `{ψ, ψ} = {ψ, ψ†} = {ψ†, ψ} = {ψ†, ψ†} = 0` at spacelike separation on
   `fermionicFockDomain m`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
open MeasureTheory Filter Topology Metric Complex
open scoped Classical InnerProductSpace ENNReal

noncomputable section

private lemma norm_fermi_domEmbed_create_le {m : ℝ} (ψ : Lp ℂ 2 (diracModeMeasure m))
    (Φ : FermionicFockDom m) :
    ‖fermionicDomEmbed m (fermiCreate m ψ Φ)‖ ≤
      (∑ n ∈ Φ.support, Real.sqrt (n + 1 : ℝ) * ‖(Φ n).1‖) * ‖ψ‖ := by
  have hsingle (n : ℕ) (f : SectorLp (diracModeMeasure m) false n) :
      ‖fermionicDomEmbed m (fermiCreate m ψ (DFinsupp.single n f))‖ ≤
        Real.sqrt (n + 1 : ℝ) * ‖f.1‖ * ‖ψ‖ := by
    rw [createOp_single]
    have hnorm : ‖fermionicDomEmbed m (DFinsupp.single (n + 1) (createSector (diracModeMeasure m) false ψ f))‖ =
        ‖(createSector (diracModeMeasure m) false ψ f).1‖ := by
      have hsq : ‖fermionicDomEmbed m (DFinsupp.single (n + 1) (createSector (diracModeMeasure m) false ψ f))‖ ^ 2 =
          ‖(createSector (diracModeMeasure m) false ψ f).1‖ ^ 2 := by
        have h1 := congr_arg Complex.re (fermionicDomEmbed_inner m
          (DFinsupp.single (n + 1) (createSector (diracModeMeasure m) false ψ f))
          (DFinsupp.single (n + 1) (createSector (diracModeMeasure m) false ψ f)))
        rw [fockInner_single_same] at h1
        simpa only [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] using h1
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    rw [hnorm]
    exact (norm_createSector_le (diracModeMeasure m) false ψ f).trans_eq (by ring)
  have hsum : Φ = ∑ n ∈ Φ.support, DFinsupp.single n (Φ n) := (DFinsupp.sum_single (f := Φ)).symm
  conv_lhs => rw [hsum, map_sum, map_sum]
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => hsingle n (Φ n))

private lemma norm_fermi_domEmbed_annihil_le {m : ℝ} (ψ : Lp ℂ 2 (diracModeMeasure m))
    (Φ : FermionicFockDom m) :
    ‖fermionicDomEmbed m (fermiAnnihil m ψ Φ)‖ ≤
      (∑ n ∈ Φ.support, Real.sqrt (n : ℝ) * ‖(Φ n).1‖) * ‖ψ‖ := by
  have hsingle (n : ℕ) (f : SectorLp (diracModeMeasure m) false n) :
      ‖fermionicDomEmbed m (fermiAnnihil m ψ (DFinsupp.single n f))‖ ≤
        Real.sqrt (n : ℝ) * ‖f.1‖ * ‖ψ‖ := by
    cases n with
    | zero => rw [annihilOp_single_zero, map_zero, norm_zero]; positivity
    | succ k =>
      rw [annihilOp_single_succ]
      have hnorm : ‖fermionicDomEmbed m (DFinsupp.single k (annihilSector (diracModeMeasure m) false ψ f))‖ =
          ‖(annihilSector (diracModeMeasure m) false ψ f).1‖ := by
        have hsq : ‖fermionicDomEmbed m (DFinsupp.single k (annihilSector (diracModeMeasure m) false ψ f))‖ ^ 2 =
            ‖(annihilSector (diracModeMeasure m) false ψ f).1‖ ^ 2 := by
          have h1 := congr_arg Complex.re (fermionicDomEmbed_inner m
            (DFinsupp.single k (annihilSector (diracModeMeasure m) false ψ f))
            (DFinsupp.single k (annihilSector (diracModeMeasure m) false ψ f)))
          rw [fockInner_single_same] at h1
          simpa only [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] using h1
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      rw [hnorm]
      simpa only [Nat.cast_add, Nat.cast_one] using
        (norm_annihilSector_le (diracModeMeasure m) false ψ f).trans_eq (by ring)
  have hsum : Φ = ∑ n ∈ Φ.support, DFinsupp.single n (Φ n) := (DFinsupp.sum_single (f := Φ)).symm
  conv_lhs => rw [hsum, map_sum, map_sum]
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => hsingle n (Φ n))

private lemma norm_diracModeLp_v_eq_vac {m : ℝ} (hm : 0 < m) (α : Fin 4) (f : TestFn4D) :
    ‖diracModeLp m true ((schwartzToDiracTestFn hm f).mem_v α)‖ =
      ‖(diracDomainOp hm α f ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ : FermionicFockHilbert m)‖ := by
  have hvac_symm : (fermionicDomEquiv m).symm ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ = diracVac m :=
    fermionicDomEmbed_injective m (congr_arg Subtype.val ((fermionicDomEquiv m).apply_symm_apply _))
  have hveq : (diracDomainOp hm α f ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ : FermionicFockHilbert m) =
      fermionicDomEmbed m (fermiCreate m (diracModeLp m true ((schwartzToDiracTestFn hm f).mem_v α)) (diracVac m)) := by
    change fermionicDomEmbed m (diracField hm α (schwartzToDiracTestFn hm f) ((fermionicDomEquiv m).symm _)) = _
    rw [hvac_symm]; simp [diracField, bOp, dDag, fermiAnnihil, diracVac]
  have hsq : ‖(diracDomainOp hm α f ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ : FermionicFockHilbert m)‖ ^ 2 =
      ‖diracModeLp m true ((schwartzToDiracTestFn hm f).mem_v α)‖ ^ 2 := by
    rw [hveq]
    have h := congr_arg Complex.re (fermionicDomEmbed_inner m
      (fermiCreate m (diracModeLp m true ((schwartzToDiracTestFn hm f).mem_v α)) (diracVac m))
      (fermiCreate m (diracModeLp m true ((schwartzToDiracTestFn hm f).mem_v α)) (diracVac m)))
    rw [fockInner_create_vac_create_vac] at h
    simpa only [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] using h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.symm

private lemma norm_diracModeLp_u_eq_vac {m : ℝ} (hm : 0 < m) (α : Fin 4) (f : TestFn4D) :
    ‖diracModeLp m false ((schwartzToDiracTestFn hm f).mem_u α)‖ =
      ‖(diracAdjDomainOp hm α (conjTestFn f) ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ : FermionicFockHilbert m)‖ := by
  have hvac_symm : (fermionicDomEquiv m).symm ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ = diracVac m :=
    fermionicDomEmbed_injective m (congr_arg Subtype.val ((fermionicDomEquiv m).apply_symm_apply _))
  have hveq : (diracAdjDomainOp hm α (conjTestFn f) ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ : FermionicFockHilbert m) =
      fermionicDomEmbed m (fermiCreate m (diracModeLp m false (memLp_uSpinor_mul_fourierOnShell hm (conjTestFn f) α)) (diracVac m)) := by
    change fermionicDomEmbed m (diracDagField hm α (conjTestFn f) ((fermionicDomEquiv m).symm _)) = _
    rw [hvac_symm]; simp [diracDagField, bDag, dOp, fermiAnnihil, diracVac]
  have hsq : ‖(diracAdjDomainOp hm α (conjTestFn f) ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ : FermionicFockHilbert m)‖ ^ 2 =
      ‖diracModeLp m false (memLp_uSpinor_mul_fourierOnShell hm (conjTestFn f) α)‖ ^ 2 := by
    rw [hveq]
    have h := congr_arg Complex.re (fermionicDomEmbed_inner m
      (fermiCreate m (diracModeLp m false (memLp_uSpinor_mul_fourierOnShell hm (conjTestFn f) α)) (diracVac m))
      (fermiCreate m (diracModeLp m false (memLp_uSpinor_mul_fourierOnShell hm (conjTestFn f) α)) (diracVac m)))
    rw [fockInner_create_vac_create_vac] at h
    simpa only [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] using h
  have hmode : diracModeLp m false ((schwartzToDiracTestFn hm f).mem_u α) =
      diracModeLp m false (memLp_uSpinor_mul_fourierOnShell hm (conjTestFn f) α) := by
    have hconj : conjFn (⇑f) = ⇑(conjTestFn f) := funext fun y => by simp [conjFn, conjTestFn_apply]
    apply Lp.ext
    filter_upwards [(memLp_diracSectorFn false ((schwartzToDiracTestFn hm f).mem_u α)).coeFn_toLp,
      (memLp_diracSectorFn false (memLp_uSpinor_mul_fourierOnShell hm (conjTestFn f) α)).coeFn_toLp] with x h1 h2
    change (MemLp.toLp _ _) x = (MemLp.toLp _ _) x
    rw [h1, h2]; unfold diracSectorFn; split_ifs
    · dsimp only [schwartzToDiracTestFn]; rw [hconj]
    · rfl
  exact (congr_arg norm hmode).trans ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.symm)

private lemma diracDomainOp_coe_eq_add {m : ℝ} (hm : 0 < m) (α : Fin 4) (f : TestFn4D)
    (ψ : fermionicFockDomain m) :
    (diracDomainOp hm α f ψ : FermionicFockHilbert m) =
      fermionicDomEmbed m (fermiAnnihil m (diracModeLp m false ((schwartzToDiracTestFn hm f).mem_u α))
        ((fermionicDomEquiv m).symm ψ)) +
      fermionicDomEmbed m (fermiCreate m (diracModeLp m true ((schwartzToDiracTestFn hm f).mem_v α))
        ((fermionicDomEquiv m).symm ψ)) :=
  (fermionicDomEmbed m).map_add _ _

/-- Strong domain Schwartz continuity of the 4D free massive Dirac field `ψ_α` on every
finite-particle vector `ψ : fermionicFockDomain m`. -/
theorem diracDomainOp_domain_continuous {m : ℝ} (hm : 0 < m) (α : Fin 4)
    (ψ : fermionicFockDomain m) :
    Continuous fun f : TestFn4D => (diracDomainOp hm α f ψ : FermionicFockHilbert m) := by
  let L : TestFn4D →ₗ[ℂ] FermionicFockHilbert m :=
    { toFun := fun f => (diracDomainOp hm α f ψ : FermionicFockHilbert m)
      map_add' := fun f g => congr_arg Subtype.val (LinearMap.congr_fun ((diracDomainOpLM hm α).map_add f g) ψ)
      map_smul' := fun c f => congr_arg Subtype.val (LinearMap.congr_fun ((diracDomainOpLM hm α).map_smul c f) ψ) }
  refine continuous_of_continuousAt_zero L.toAddMonoidHom ?_
  rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
  let Φ : FermionicFockDom m := (fermionicDomEquiv m).symm ψ
  let C₁ : ℝ := ∑ n ∈ Φ.support, Real.sqrt (n : ℝ) * ‖(Φ n).1‖
  let C₂ : ℝ := ∑ n ∈ Φ.support, Real.sqrt (n + 1 : ℝ) * ‖(Φ n).1‖
  have hbound (f : TestFn4D) :
      ‖L f‖ ≤ C₁ * ‖(diracAdjDomainOp hm α (conjTestFn f) ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ : FermionicFockHilbert m)‖ +
        C₂ * ‖(diracDomainOp hm α f ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ : FermionicFockHilbert m)‖ := by
    calc ‖L f‖
        = ‖fermionicDomEmbed m (fermiAnnihil m (diracModeLp m false ((schwartzToDiracTestFn hm f).mem_u α)) Φ) +
            fermionicDomEmbed m (fermiCreate m (diracModeLp m true ((schwartzToDiracTestFn hm f).mem_v α)) Φ)‖ :=
          congr_arg norm (diracDomainOp_coe_eq_add hm α f ψ)
      _ ≤ ‖fermionicDomEmbed m (fermiAnnihil m (diracModeLp m false ((schwartzToDiracTestFn hm f).mem_u α)) Φ)‖ +
            ‖fermionicDomEmbed m (fermiCreate m (diracModeLp m true ((schwartzToDiracTestFn hm f).mem_v α)) Φ)‖ :=
          norm_add_le _ _
      _ ≤ C₁ * ‖diracModeLp m false ((schwartzToDiracTestFn hm f).mem_u α)‖ +
            C₂ * ‖diracModeLp m true ((schwartzToDiracTestFn hm f).mem_v α)‖ :=
          add_le_add (norm_fermi_domEmbed_annihil_le _ Φ) (norm_fermi_domEmbed_create_le _ Φ)
      _ = C₁ * ‖(diracAdjDomainOp hm α (conjTestFn f) ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ : FermionicFockHilbert m)‖ +
            C₂ * ‖(diracDomainOp hm α f ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ : FermionicFockHilbert m)‖ :=
          congr_arg₂ (· + ·) (congr_arg (C₁ * ·) (norm_diracModeLp_u_eq_vac hm α f))
            (congr_arg (C₂ * ·) (norm_diracModeLp_v_eq_vac hm α f))
  have htend_v : Tendsto (fun f : TestFn4D =>
      ‖(diracDomainOp hm α f ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ : FermionicFockHilbert m)‖)
      (𝓝 0) (𝓝 0) := by
    have h0 : (diracDomainOp hm α 0 ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ : FermionicFockHilbert m) = 0 :=
      congr_arg Subtype.val (LinearMap.congr_fun ((diracDomainOpLM hm α).map_zero) _)
    have hc : Continuous fun f : TestFn4D =>
        ‖(diracDomainOp hm α f ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ : FermionicFockHilbert m)‖ :=
      continuous_norm.comp (diracDomainOp_vac_continuous hm α)
    simpa only [h0, norm_zero] using hc.tendsto 0
  have htend_u : Tendsto (fun f : TestFn4D =>
      ‖(diracAdjDomainOp hm α (conjTestFn f) ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ : FermionicFockHilbert m)‖)
      (𝓝 0) (𝓝 0) := by
    have h0 : (diracAdjDomainOp hm α 0 ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ : FermionicFockHilbert m) = 0 :=
      congr_arg Subtype.val (LinearMap.congr_fun ((diracAdjDomainOpLM hm α).map_zero) _)
    have hc : Continuous fun f : TestFn4D =>
        ‖(diracAdjDomainOp hm α f ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ : FermionicFockHilbert m)‖ :=
      continuous_norm.comp (diracAdjDomainOp_vac_continuous hm α)
    have ht : Tendsto (fun f : TestFn4D =>
        ‖(diracAdjDomainOp hm α f ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ : FermionicFockHilbert m)‖)
        (𝓝 0) (𝓝 0) := by
      simpa only [h0, norm_zero] using hc.tendsto 0
    have hc0 : conjTestFn 0 = 0 := by ext x; simp [conjTestFn_apply]
    exact ht.comp (by simpa only [hc0] using continuous_conjTestFn.tendsto 0)
  have htend_rhs : Tendsto (fun f : TestFn4D =>
      C₁ * ‖(diracAdjDomainOp hm α (conjTestFn f) ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ : FermionicFockHilbert m)‖ +
        C₂ * ‖(diracDomainOp hm α f ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ : FermionicFockHilbert m)‖)
      (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (htend_u.const_mul C₁).add (htend_v.const_mul C₂)
  exact squeeze_zero (fun _ => norm_nonneg _) hbound htend_rhs

/-- Global `*-algebra` vacuum cyclicity for `freeDiracPureWightmanField hm` derived directly from
fermionic CAR Fock-space completeness (`freeDirac_global_translated_monomials_dense` on `Set.univ`). -/
theorem freeDiracPureWightmanField_global_star_cyclic {m : ℝ} (hm : 0 < m) :
    Dense (Submodule.span ℂ
      (localPureStarFieldMonomials (freeDiracPureWightmanField hm) Set.univ) :
      Set (FermionicFockHilbert m)) := by
  have heval : ∀ w : BorchersWord 4,
      (evalWord (freeDiracWightmanField hm) w : FermionicFockHilbert m) =
        (evalPureStarWord (freeDiracPureWightmanField hm) w : FermionicFockHilbert m) := by
    intro w
    induction w with
    | nil => rfl
    | cons p ps ih =>
      rcases p with ⟨b, α, f⟩
      cases b
      · exact congr_arg (fun u => (diracDomainOp hm α f u : FermionicFockHilbert m)) (Subtype.ext ih)
      · exact congr_arg (fun u => (diracAdjDomainOp hm α f u : FermionicFockHilbert m)) (Subtype.ext ih)
  have hdense := freeDirac_global_translated_monomials_dense hm isOpen_univ ⟨0, trivial⟩
  refine hdense.mono (Submodule.span_mono ?_)
  rintro _ ⟨n, b, α, f, a, _, _, rfl⟩
  refine ⟨List.ofFn fun k => (b k, α k, poincareTestAct (poincareTrans (a k)) (f k)),
    fun _ _ => Set.subset_univ _, heval _⟩

/-- **4D Free Massive Dirac `StandardWightmanField4D` Instance (`m > 0`).** -/
def freeDiracStandardWightmanField {m : ℝ} (hm : 0 < m) :
    StandardWightmanField4D diracSpinorRep4D (FermionicFockHilbert m) where
  toPureWightmanField4D := freeDiracPureWightmanField hm
  field_weak_continuous := fun α _ ψ => continuous_const.inner (diracDomainOp_domain_continuous hm α ψ)
  vacuum_cyclic := freeDiracPureWightmanField_global_star_cyclic hm

private lemma add_rearr8_f {A : Type*} [AddCommGroup A] (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : A)
    (ha : a₁ + a₂ = 0) (hb : b₁ + b₂ = 0) (hc : c₁ + c₂ = 0) (hd : d₁ + d₂ = 0) :
    ((a₁ + d₂) + (c₁ + b₁)) + ((a₂ + c₂) + (d₁ + b₂)) = 0 := by
  calc ((a₁ + d₂) + (c₁ + b₁)) + ((a₂ + c₂) + (d₁ + b₂))
      = (a₁ + a₂) + (b₁ + b₂) + (c₁ + c₂) + (d₁ + d₂) := by abel
    _ = 0 := by rw [ha, hb, hc, hd]; simp

private lemma diracLetterOp_anticomm_same_f {m : ℝ} (hm : 0 < m) (b : Bool) (α β : Fin 4)
    (f g : TestFn4D) (Φ : FermionicFockDom m) :
    diracLetterOp hm b α f (diracLetterOp hm b β g Φ) +
      diracLetterOp hm b β g (diracLetterOp hm b α f Φ) = 0 := by
  set a₁ := diracAnnihilMode hm b α f
  set c₁ := diracCreateMode hm b α f
  set a₂ := diracAnnihilMode hm b β g
  set c₂ := diracCreateMode hm b β g
  have hinner1 : ⟪a₁, c₂⟫_ℂ = 0 := by
    cases b
    · exact inner_diracModeLp_diff (by decide) (memLp_uSpinor_mul_fourierOnShell hm (conjTestFn f) α)
        (memLp_vSpinor_mul_fourierOnShell hm g β)
    · exact inner_diracModeLp_diff (by decide) (memLp_vSpinor_mul_fourierOnShell hm (conjTestFn f) α)
        (memLp_uSpinor_mul_fourierOnShell hm g β)
  have hinner2 : ⟪a₂, c₁⟫_ℂ = 0 := by
    cases b
    · exact inner_diracModeLp_diff (by decide) (memLp_uSpinor_mul_fourierOnShell hm (conjTestFn g) β)
        (memLp_vSpinor_mul_fourierOnShell hm f α)
    · exact inner_diracModeLp_diff (by decide) (memLp_vSpinor_mul_fourierOnShell hm (conjTestFn g) β)
        (memLp_uSpinor_mul_fourierOnShell hm f α)
  have hac1 : fermiAnnihil m a₁ (fermiCreate m c₂ Φ) + fermiCreate m c₂ (fermiAnnihil m a₁ Φ) = 0 := by
    rw [fermi_car, hinner1, zero_smul ℂ Φ]
  have hac2 : fermiAnnihil m a₂ (fermiCreate m c₁ Φ) + fermiCreate m c₁ (fermiAnnihil m a₂ Φ) = 0 := by
    rw [fermi_car, hinner2, zero_smul ℂ Φ]
  change (fermiAnnihil m a₁ + fermiCreate m c₁) ((fermiAnnihil m a₂ + fermiCreate m c₂) Φ) +
      (fermiAnnihil m a₂ + fermiCreate m c₂) ((fermiAnnihil m a₁ + fermiCreate m c₁) Φ) = 0
  simp only [LinearMap.add_apply, map_add]
  exact add_rearr8_f _ _ _ _ _ _ _ _
    (fermi_annihil_anticomm m a₁ a₂ Φ) (fermi_create_anticomm m c₁ c₂ Φ) hac1 hac2

private lemma diracDagField_anticomm_same_f {m : ℝ} (hm : 0 < m) (α β : Fin 4)
    (f g : TestFn4D) (Φ : FermionicFockDom m) :
    diracDagField hm α f (diracDagField hm β g Φ) +
      diracDagField hm β g (diracDagField hm α f Φ) = 0 := by
  have hdag (γ : Fin 4) (h : TestFn4D) (Ψ : FermionicFockDom m) :
      diracDagField hm γ h Ψ = diracLetterOp hm true γ h Ψ :=
    congr_fun (congr_arg DFunLike.coe (diracLetterOp_true hm γ h).symm) Ψ
  rw [hdag β g, hdag α f, hdag α f, hdag β g]
  exact diracLetterOp_anticomm_same_f hm true α β f g Φ

/-- All-pair operator spacelike anticommutativity (`{ψ, ψ}`, `{ψ, ψ†}`, `{ψ†, ψ}`, `{ψ†, ψ†}`)
for `freeDiracPureWightmanField hm`. -/
theorem freeDiracPureWightmanField_star_anticomm {m : ℝ} (hm : 0 < m) :
    PureStarOpSpacelikeAnticomm (freeDiracPureWightmanField hm) := by
  intro b₁ b₂ α β f g hsep ψ
  have hsep_symm : SpacelikeSeparated g f := fun x y hx hy => by
    have h := hsep y x hy hx
    change minkNormSq (x - y) < 0
    rwa [show minkNormSq (x - y) = minkNormSq (y - x) by simp [minkNormSq_eq]; ring]
  cases b₁ <;> cases b₂
  · change diracDomainOp hm α f (diracDomainOp hm β g ψ) + diracDomainOp hm β g (diracDomainOp hm α f ψ) = 0
    calc diracDomainOp hm α f (diracDomainOp hm β g ψ) + diracDomainOp hm β g (diracDomainOp hm α f ψ)
        = fermionicDomEquiv m (diracLetterOp hm false α f (diracLetterOp hm false β g ((fermionicDomEquiv m).symm ψ))) +
          fermionicDomEquiv m (diracLetterOp hm false β g (diracLetterOp hm false α f ((fermionicDomEquiv m).symm ψ))) :=
          congr_arg₂ (· + ·)
            (congr_arg (fun Φ => fermionicDomEquiv m (diracField hm α (schwartzToDiracTestFn hm f) Φ))
              (fermionicDomEquiv_symm_apply m _))
            (congr_arg (fun Φ => fermionicDomEquiv m (diracField hm β (schwartzToDiracTestFn hm g) Φ))
              (fermionicDomEquiv_symm_apply m _))
      _ = fermionicDomEquiv m (diracLetterOp hm false α f (diracLetterOp hm false β g ((fermionicDomEquiv m).symm ψ)) +
            diracLetterOp hm false β g (diracLetterOp hm false α f ((fermionicDomEquiv m).symm ψ))) :=
          (fermionicDomEquiv_add m _ _).symm
      _ = 0 := (congr_arg (fermionicDomEquiv m)
          (diracLetterOp_anticomm_same_f hm false α β f g ((fermionicDomEquiv m).symm ψ))).trans
          (fermionicDomEquiv_zero m)
  · exact diracDomainOp_spacelike_anticomm hm α β f g hsep ψ
  · rw [add_comm]
    exact diracDomainOp_spacelike_anticomm hm β α g f hsep_symm ψ
  · change diracAdjDomainOp hm α f (diracAdjDomainOp hm β g ψ) + diracAdjDomainOp hm β g (diracAdjDomainOp hm α f ψ) = 0
    calc diracAdjDomainOp hm α f (diracAdjDomainOp hm β g ψ) + diracAdjDomainOp hm β g (diracAdjDomainOp hm α f ψ)
        = fermionicDomEquiv m (diracDagField hm α f (diracDagField hm β g ((fermionicDomEquiv m).symm ψ))) +
          fermionicDomEquiv m (diracDagField hm β g (diracDagField hm α f ((fermionicDomEquiv m).symm ψ))) :=
          congr_arg₂ (· + ·)
            (congr_arg (fun Φ => fermionicDomEquiv m (diracDagField hm α f Φ))
              (fermionicDomEquiv_symm_apply m _))
            (congr_arg (fun Φ => fermionicDomEquiv m (diracDagField hm β g Φ))
              (fermionicDomEquiv_symm_apply m _))
      _ = fermionicDomEquiv m (diracDagField hm α f (diracDagField hm β g ((fermionicDomEquiv m).symm ψ)) +
            diracDagField hm β g (diracDagField hm α f ((fermionicDomEquiv m).symm ψ))) :=
          (fermionicDomEquiv_add m _ _).symm
      _ = 0 := (congr_arg (fermionicDomEquiv m)
          (diracDagField_anticomm_same_f hm α β f g ((fermionicDomEquiv m).symm ψ))).trans
          (fermionicDomEquiv_zero m)

end
end SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
