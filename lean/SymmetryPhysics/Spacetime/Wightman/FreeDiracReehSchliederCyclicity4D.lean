/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.FreeDiracReehSchliederDensity4D

/-!
# Unconditional 4D Free Massive Dirac Local Reeh–Schlieder Separability & Witnesses

Completes the unconditional 4D free massive Dirac Reeh–Schlieder package (`m > 0`) on
`FermionicFockHilbert m`:

1. **Unconditional Local Separability (`freeDirac_reeh_schlieder_local_separability`,
   `freeDirac_reeh_schlieder_local_separability_adj`):**
   Using local cyclicity on a spacelike-separated open ball `𝒪'` and exact spacelike
   anticommutativity of all pairs `{ψ, ψ}`, `{ψ, ψ†}`, `{ψ†, ψ†}`, proves that for every bounded
   region `𝒪 ⊆ ℝ⁴` and every `f : TestFn4D` supported in `𝒪`, `ψ_α(f) Ω = 0 → ψ_α(f) = 0` and
   `ψ_α†(f) Ω = 0 → ψ_α†(f) = 0` on all of `fermionicFockDomain m`.
2. **Sharp Charged-Field Non-Density Obstruction (`freeDirac_pure_field_monomials_not_dense`):**
   Proves that pure-`ψ` monomials `localFieldMonomials` (without `ψ†`/`ψ̄`) are orthogonal to
   every 1-particle state `ψ_0†(f) Ω`, hence NOT dense in `FermionicFockHilbert m`.
3. **Non-Vacuous Unit-Ball Witness (`freeDirac_reeh_schlieder_unit_ball_witness`):**
   Bundles unconditional local cyclicity, separability for both `ψ` and `ψ†`, and an explicit
   unit-ball test function `f` with both `0 < ‖ψ_0(f) Ω‖` and `0 < ‖ψ_0†(f) Ω‖`.
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix ENNReal InnerProductSpace

noncomputable section

/-! ### Section 1: Exact All-Pair Spacelike Anticommutativity & Local Separability -/

private lemma add_rearr8 {A : Type*} [AddCommGroup A] (a₁ a₂ b₁ b₂ c₁ c₂ d₁ d₂ : A)
    (ha : a₁ + a₂ = 0) (hb : b₁ + b₂ = 0) (hc : c₁ + c₂ = 0) (hd : d₁ + d₂ = 0) :
    ((a₁ + d₂) + (c₁ + b₁)) + ((a₂ + c₂) + (d₁ + b₂)) = 0 := by
  calc ((a₁ + d₂) + (c₁ + b₁)) + ((a₂ + c₂) + (d₁ + b₂))
      = (a₁ + a₂) + (b₁ + b₂) + (c₁ + c₂) + (d₁ + d₂) := by abel
    _ = 0 := by rw [ha, hb, hc, hd]; simp

private lemma diracLetterOp_anticomm_same {m : ℝ} (hm : 0 < m) (b : Bool) (α β : Fin 4)
    (f g : TestFn4D) (Φ : FermionicFockDom m) :
    diracLetterOp hm b α f (diracLetterOp hm b β g Φ) +
      diracLetterOp hm b β g (diracLetterOp hm b α f Φ) = 0 := by
  set a₁ := diracAnnihilMode hm b α f
  set c₁ := diracCreateMode hm b α f
  set a₂ := diracAnnihilMode hm b β g
  set c₂ := diracCreateMode hm b β g
  have haa := fermi_annihil_anticomm m a₁ a₂ Φ
  have hcc := fermi_create_anticomm m c₁ c₂ Φ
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
  exact add_rearr8 _ _ _ _ _ _ _ _ haa hcc hac1 hac2

private lemma diracDomainOp_anticomm_same {m : ℝ} (hm : 0 < m) (α β : Fin 4)
    (f g : TestFn4D) (ψ : fermionicFockDomain m) :
    diracDomainOp hm α f (diracDomainOp hm β g ψ) +
      diracDomainOp hm β g (diracDomainOp hm α f ψ) = 0 :=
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
        (diracLetterOp_anticomm_same hm false α β f g ((fermionicDomEquiv m).symm ψ))).trans
        (fermionicDomEquiv_zero m)

private lemma diracDagField_anticomm_same {m : ℝ} (hm : 0 < m) (α β : Fin 4)
    (f g : TestFn4D) (Φ : FermionicFockDom m) :
    diracDagField hm α f (diracDagField hm β g Φ) +
      diracDagField hm β g (diracDagField hm α f Φ) = 0 := by
  have hdag (γ : Fin 4) (h : TestFn4D) (Ψ : FermionicFockDom m) :
      diracDagField hm γ h Ψ = diracLetterOp hm true γ h Ψ :=
    congr_fun (congr_arg DFunLike.coe (diracLetterOp_true hm γ h).symm) Ψ
  rw [hdag β g, hdag α f, hdag α f, hdag β g]
  exact diracLetterOp_anticomm_same hm true α β f g Φ

private lemma diracAdjDomainOp_anticomm_same {m : ℝ} (hm : 0 < m) (α β : Fin 4)
    (f g : TestFn4D) (ψ : fermionicFockDomain m) :
    diracAdjDomainOp hm α f (diracAdjDomainOp hm β g ψ) +
      diracAdjDomainOp hm β g (diracAdjDomainOp hm α f ψ) = 0 :=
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
        (diracDagField_anticomm_same hm α β f g ((fermionicDomEquiv m).symm ψ))).trans
        (fermionicDomEquiv_zero m)

private lemma dirac_fieldOrAdj_spacelike_anticomm {m : ℝ} (hm : 0 < m)
    (b₁ b₂ : Bool) (α β : Fin 4) {f g : TestFn4D} (hsep : SpacelikeSeparated f g)
    (ψ : (freeDiracWightmanField hm).domain) :
    fieldOrAdj (freeDiracWightmanField hm) b₁ α f (fieldOrAdj (freeDiracWightmanField hm) b₂ β g ψ) =
      -fieldOrAdj (freeDiracWightmanField hm) b₂ β g (fieldOrAdj (freeDiracWightmanField hm) b₁ α f ψ) := by
  have hsep_symm : SpacelikeSeparated g f := fun x y hx hy => by
    have h := hsep y x hy hx
    change minkNormSq (x - y) < 0
    rwa [show minkNormSq (x - y) = minkNormSq (y - x) by simp [minkNormSq_eq]; ring]
  cases b₁ <;> cases b₂
  · exact eq_neg_of_add_eq_zero_left (diracDomainOp_anticomm_same hm α β f g ψ)
  · exact eq_neg_of_add_eq_zero_left (diracDomainOp_spacelike_anticomm hm α β f g hsep ψ)
  · exact eq_neg_of_add_eq_zero_right (diracDomainOp_spacelike_anticomm hm β α g f hsep_symm ψ)
  · exact eq_neg_of_add_eq_zero_left (diracAdjDomainOp_anticomm_same hm α β f g ψ)

private lemma dirac_fieldOrAdj_evalWord_zero {d : ℕ} {ρ : SpinorRep d}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (W : WightmanField4D ρ H)
    (hanticomm : ∀ (b₁ b₂ : Bool) (α β : Fin d) {f g : TestFn4D}, SpacelikeSeparated f g →
      ∀ ψ : W.domain, fieldOrAdj W b₁ α f (fieldOrAdj W b₂ β g ψ) =
        -fieldOrAdj W b₂ β g (fieldOrAdj W b₁ α f ψ))
    {𝒪 𝒪' : Set Momentum} (hsp : ∀ x ∈ 𝒪, ∀ y ∈ 𝒪', (x - y) ∈ SpacelikeSet)
    (b : Bool) (α : Fin d) {f : TestFn4D} (hsupp : Function.support f ⊆ 𝒪)
    (hvac : fieldOrAdj W b α f ⟨W.Ω, W.Ω_mem_domain⟩ = 0)
    (w : BorchersWord d) (hw : ∀ p ∈ w, Function.support p.2.2 ⊆ 𝒪') :
    fieldOrAdj W b α f (evalWord W w) = 0 := by
  induction w with
  | nil => exact hvac
  | cons p ps ih =>
    rcases p with ⟨b', β, g⟩
    have hsep : SpacelikeSeparated f g := fun x y hx hy =>
      hsp x (hsupp hx) y (hw _ List.mem_cons_self hy)
    rw [evalWord, hanticomm b b' α β hsep,
      ih fun q hq => hw q (List.mem_cons_of_mem _ hq), map_zero, neg_zero]

private lemma star_wightman_separability_core {d : ℕ} {ρ : SpinorRep d}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (W : WightmanField4D ρ H)
    (hcyc : ∀ 𝒪' : Set Momentum, IsOpen 𝒪' → 𝒪'.Nonempty →
      Dense (Submodule.span ℂ (localStarFieldMonomials W 𝒪') : Set H))
    (hanticomm : ∀ (b₁ b₂ : Bool) (α β : Fin d) {f g : TestFn4D}, SpacelikeSeparated f g →
      ∀ ψ : W.domain, fieldOrAdj W b₁ α f (fieldOrAdj W b₂ β g ψ) =
        -fieldOrAdj W b₂ β g (fieldOrAdj W b₁ α f ψ))
    {𝒪 : Set Momentum} (hbdd : Bornology.IsBounded 𝒪)
    (b : Bool) (α : Fin d) {f : TestFn4D} (hsupp : Function.support f ⊆ 𝒪)
    (hvac : fieldOrAdj W b α f ⟨W.Ω, W.Ω_mem_domain⟩ = 0) :
    fieldOrAdj W b α f = 0 := by
  obtain ⟨𝒪', h𝒪'_open, h𝒪'_ne, hsp⟩ := exists_spacelike_open_ball_of_bounded hbdd
  have hdense := hcyc 𝒪' h𝒪'_open h𝒪'_ne
  have hsupp_conj : Function.support (conjTestFn f) ⊆ 𝒪 := fun x hx =>
    hsupp (by simpa [conjTestFn_apply] using hx)
  have hadj_rel (u v : W.domain) :
      ⟪(fieldOrAdj W b α f u : H), (v : H)⟫_ℂ =
      ⟪(u : H), (fieldOrAdj W (!b) α (conjTestFn f) v : H)⟫_ℂ := by
    cases b
    · exact W.field_adj_inner α f u v
    · have hcc : conjTestFn (conjTestFn f) = f := by ext x; simp [conjTestFn_apply]
      have h := W.field_adj_inner α (conjTestFn f) v u
      rw [hcc] at h
      rw [← inner_conj_symm, ← inner_conj_symm (x := (u : H))]
      exact congr_arg (starRingEnd ℂ) h.symm
  have hvac_adj : fieldOrAdj W (!b) α (conjTestFn f) ⟨W.Ω, W.Ω_mem_domain⟩ = 0 := by
    apply Subtype.ext
    refine eq_zero_of_orth_dense_span hdense ?_
    rintro _ ⟨w, hw, rfl⟩
    have hfw := dirac_fieldOrAdj_evalWord_zero W hanticomm hsp b α hsupp hvac w hw
    have ha := hadj_rel (evalWord W w) ⟨W.Ω, W.Ω_mem_domain⟩
    rw [hfw, ZeroMemClass.coe_zero, inner_zero_left] at ha
    rw [← inner_conj_symm, ← ha, map_zero]
  refine LinearMap.ext fun ψ => Subtype.ext (eq_zero_of_orth_dense_span hdense ?_)
  rintro _ ⟨w, hw, rfl⟩
  rw [hadj_rel ψ (evalWord W w),
    dirac_fieldOrAdj_evalWord_zero W hanticomm hsp (!b) α hsupp_conj hvac_adj w hw,
    ZeroMemClass.coe_zero, inner_zero_right]

/-- **Unconditional 4D Free Massive Dirac Local Reeh–Schlieder Separability (`ψ`):**
For every `m > 0`, every bounded region `𝒪 ⊆ ℝ⁴`, every `α : Fin 4`, and every `f : TestFn4D`
supported in `𝒪`, `ψ_α(f) Ω = 0` forces `ψ_α(f) = 0` on all of `fermionicFockDomain m`. -/
theorem freeDirac_reeh_schlieder_local_separability {m : ℝ} (hm : 0 < m)
    {𝒪 : Set Momentum} (hbdd : Bornology.IsBounded 𝒪)
    (α : Fin 4) {f : TestFn4D} (hsupp : Function.support f ⊆ 𝒪)
    (hvac : (freeDiracWightmanField hm).field α f
      ⟨(freeDiracWightmanField hm).Ω, (freeDiracWightmanField hm).Ω_mem_domain⟩ = 0) :
    (freeDiracWightmanField hm).field α f = 0 :=
  star_wightman_separability_core (freeDiracWightmanField hm)
    (fun _ hO hne => freeDirac_reeh_schlieder_local_cyclicity hm hO hne)
    (fun b₁ b₂ α β _ _ hsep ψ => dirac_fieldOrAdj_spacelike_anticomm hm b₁ b₂ α β hsep ψ)
    hbdd false α hsupp hvac

/-- **Unconditional 4D Free Massive Dirac Local Reeh–Schlieder Separability (`ψ†`):**
For every `m > 0`, every bounded region `𝒪 ⊆ ℝ⁴`, every `α : Fin 4`, and every `f : TestFn4D`
supported in `𝒪`, `ψ_α†(f) Ω = 0` forces `ψ_α†(f) = 0` on all of `fermionicFockDomain m`. -/
theorem freeDirac_reeh_schlieder_local_separability_adj {m : ℝ} (hm : 0 < m)
    {𝒪 : Set Momentum} (hbdd : Bornology.IsBounded 𝒪)
    (α : Fin 4) {f : TestFn4D} (hsupp : Function.support f ⊆ 𝒪)
    (hvac : (freeDiracWightmanField hm).fieldAdj α f
      ⟨(freeDiracWightmanField hm).Ω, (freeDiracWightmanField hm).Ω_mem_domain⟩ = 0) :
    (freeDiracWightmanField hm).fieldAdj α f = 0 :=
  star_wightman_separability_core (freeDiracWightmanField hm)
    (fun _ hO hne => freeDirac_reeh_schlieder_local_cyclicity hm hO hne)
    (fun b₁ b₂ α β _ _ hsep ψ => dirac_fieldOrAdj_spacelike_anticomm hm b₁ b₂ α β hsep ψ)
    hbdd true α hsupp hvac

/-! ### Section 2: Non-Vacuous Unit-Ball Witness & Sharp Pure-`ψ` Non-Density Obstruction -/

private lemma dirac_weighted_integral_pos {m : ℝ} (hm : 0 < m) {f : TestFn4D}
    (hf0 : fourierOnShell hm f 0 ≠ 0)
    (hint : Integrable (fun q : Fin 3 → ℝ => ‖fourierOnShell hm f q‖ ^ 2 * (omegaMass m q + q 2)) (onShellMeasure m)) :
    0 < ∫ q : Fin 3 → ℝ, ‖fourierOnShell hm f q‖ ^ 2 * (omegaMass m q + q 2) ∂(onShellMeasure m) := by
  have hpos_w (q : Fin 3 → ℝ) : 0 < omegaMass m q + q 2 := by
    have hsq := onShellFourMom_minkNormSq hm q
    rw [minkNormSq_eq, onShellFourMom_zero, onShellFourMom_one, onShellFourMom_two, onShellFourMom_three] at hsq
    nlinarith [massShellEnergy_pos hm q, sq_nonneg (q 0), sq_nonneg (q 1), sq_pos_of_pos hm]
  refine lt_of_le_of_ne (integral_nonneg fun q => mul_nonneg (sq_nonneg _) (hpos_w q).le) fun h0 => ?_
  have hae0 := (integral_eq_zero_iff_of_nonneg (fun q => mul_nonneg (sq_nonneg _) (hpos_w q).le) hint).mp h0.symm
  have hvol0 : (fun q : Fin 3 → ℝ => ‖fourierOnShell hm f q‖ ^ 2 * (omegaMass m q + q 2)) =ᵐ[volume] 0 := by
    have hae0' : ∀ᵐ q ∂(volume.withDensity fun x => ENNReal.ofReal (invEnergyDensity m x)),
        ‖fourierOnShell hm f q‖ ^ 2 * (omegaMass m q + q 2) = 0 := hae0
    rw [ae_withDensity_iff ((continuous_invEnergyDensity hm).measurable.ennreal_ofReal)] at hae0'
    exact hae0'.mono fun q hq => hq (ENNReal.ofReal_pos.mpr (invEnergyDensity_pos hm q)).ne'
  have hcont : Continuous fun q : Fin 3 → ℝ => ‖fourierOnShell hm f q‖ ^ 2 * (omegaMass m q + q 2) :=
    ((continuous_fourierOnShell hm f).norm.pow 2).mul ((continuous_massShellEnergy m).add (continuous_apply 2))
  exact ((isOpen_ne.preimage hcont).measure_pos volume
    ⟨0, (mul_pos (pow_pos (norm_pos_iff.mpr hf0) 2) (hpos_w 0)).ne'⟩).ne' (ae_iff.mp hvol0)

private lemma minkFourierNeg_conj_eq_star_onShell {m : ℝ} (hm : 0 < m) (f : TestFn4D) (q : Fin 3 → ℝ) :
    minkFourierNeg (conjTestFn f) (onShellFourMom hm q) = star (fourierOnShell hm f q) := by
  unfold minkFourierNeg fourierOnShell fourier4D
  have hst : star (∫ x : Momentum, Complex.exp (I * (minkDot (onShellFourMom hm q) x : ℂ)) * f x) =
      ∫ x : Momentum, star (Complex.exp (I * (minkDot (onShellFourMom hm q) x : ℂ)) * f x) := by
    simpa [Complex.star_def] using (Complex.conjCLE.integral_comp_comm
      (φ := fun x => Complex.exp (I * (minkDot (onShellFourMom hm q) x : ℂ)) * f x)).symm
  rw [hst]; refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only; rw [conjTestFn_apply, star_mul', Complex.star_def, ← Complex.exp_conj, map_mul,
    Complex.conj_I, Complex.conj_ofReal, neg_mul, mul_comm]

private lemma dirac_realSpectral_pos_of_fourier {m : ℝ} (hm : 0 < m)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : RealSpectralWightmanField4D diracSpinorRep4D H)
    (hsm : F.spec_minus = freeDiracRealSpectralMinus hm)
    (hsp : F.spec_plus = freeDiracRealSpectralPlus hm)
    (f : TestFn4D) (hf0 : fourierOnShell hm f 0 ≠ 0) :
    0 < ‖(F.field 0 f ⟨F.Ω, F.Ω_mem_domain⟩ : H)‖ ∧
    0 < ‖(F.fieldAdj 0 f ⟨F.Ω, F.Ω_mem_domain⟩ : H)‖ := by
  have hcc : conjTestFn (conjTestFn f) = f := by ext x; simp [conjTestFn_apply]
  have h00_minus (q : Fin 3 → ℝ) : diracMassShellDensityMinus hm (onShellFourMom hm q) 0 0 = ((omegaMass m q + q 2 : ℝ) : ℂ) := by
    rw [diracMassShellDensityMinus_onShell]
    simp [diracNegProj, diracSlash, diracGamma, block4, pauliSigma, pauliSigmaBar, etaDiag,
      Matrix.mul_apply, Fin.sum_univ_four, onShellFourMom_zero, onShellFourMom_three]
  have h00_plus (q : Fin 3 → ℝ) : diracMassShellDensityPlus hm (onShellFourMom hm q) 0 0 = ((omegaMass m q + q 2 : ℝ) : ℂ) := by
    rw [diracMassShellDensityPlus_onShell]
    simp [diracPosProj, diracSlash, diracGamma, block4, pauliSigma, pauliSigmaBar, etaDiag,
      Matrix.mul_apply, Fin.sum_univ_four, onShellFourMom_zero, onShellFourMom_three]
  constructor
  · have hinner := F.twoPoint_inner_minus 0 0 f (conjTestFn f)
    rw [hcc, hsm] at hinner
    have hint_m := F.twoPoint_integrable_minus 0 0 f (conjTestFn f)
    rw [hsm] at hint_m
    dsimp only [freeDiracRealSpectralMinus, onShellMomentumMeasure] at hinner hint_m
    have hint_q : Integrable (fun q : Fin 3 → ℝ => minkFourierPos f (onShellFourMom hm q) *
        minkFourierNeg (conjTestFn f) (onShellFourMom hm q) * diracMassShellDensityMinus hm (onShellFourMom hm q) 0 0)
        (onShellMeasure m) :=
      (integrable_map_measure hint_m.aestronglyMeasurable
        (continuous_onShellFourMom hm).measurable.aemeasurable).mp hint_m
    have hpt (q : Fin 3 → ℝ) :
        (minkFourierPos f (onShellFourMom hm q) * minkFourierNeg (conjTestFn f) (onShellFourMom hm q) *
          diracMassShellDensityMinus hm (onShellFourMom hm q) 0 0).re =
        ‖fourierOnShell hm f q‖ ^ 2 * (omegaMass m q + q 2) := by
      rw [show minkFourierPos f (onShellFourMom hm q) = fourierOnShell hm f q from minkFourierPos_eq_fourier4D f _,
        minkFourierNeg_conj_eq_star_onShell hm f q, h00_minus q,
        show fourierOnShell hm f q * star (fourierOnShell hm f q) = ((‖fourierOnShell hm f q‖ ^ 2 : ℝ) : ℂ) by
          rw [Complex.star_def, Complex.mul_conj']; push_cast; rfl,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have hsq_eq : ‖(F.field 0 f ⟨F.Ω, F.Ω_mem_domain⟩ : H)‖ ^ 2 =
        ∫ q : Fin 3 → ℝ, ‖fourierOnShell hm f q‖ ^ 2 * (omegaMass m q + q 2) ∂(onShellMeasure m) := by
      have hre := congr_arg Complex.re hinner
      rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq, RCLike.re_eq_complex_re,
        integral_map (continuous_onShellFourMom hm).measurable.aemeasurable hint_m.aestronglyMeasurable,
        ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_q] at hre
      exact hre.trans (integral_congr_ae (ae_of_all _ hpt))
    have hpos := dirac_weighted_integral_pos hm hf0 (hint_q.re.congr (ae_of_all _ hpt))
    nlinarith [norm_nonneg (F.field 0 f ⟨F.Ω, F.Ω_mem_domain⟩ : H)]
  · have hinner := F.twoPoint_inner_plus 0 0 (conjTestFn f) f
    rw [hcc, hsp] at hinner
    have hint_p := F.twoPoint_integrable_plus 0 0 (conjTestFn f) f
    rw [hsp] at hint_p
    dsimp only [freeDiracRealSpectralPlus, onShellMomentumMeasure] at hinner hint_p
    have hint_q : Integrable (fun q : Fin 3 → ℝ => minkFourierNeg (conjTestFn f) (onShellFourMom hm q) *
        minkFourierPos f (onShellFourMom hm q) * diracMassShellDensityPlus hm (onShellFourMom hm q) 0 0)
        (onShellMeasure m) :=
      (integrable_map_measure hint_p.aestronglyMeasurable
        (continuous_onShellFourMom hm).measurable.aemeasurable).mp hint_p
    have hpt (q : Fin 3 → ℝ) :
        (minkFourierNeg (conjTestFn f) (onShellFourMom hm q) * minkFourierPos f (onShellFourMom hm q) *
          diracMassShellDensityPlus hm (onShellFourMom hm q) 0 0).re =
        ‖fourierOnShell hm f q‖ ^ 2 * (omegaMass m q + q 2) := by
      rw [show minkFourierPos f (onShellFourMom hm q) = fourierOnShell hm f q from minkFourierPos_eq_fourier4D f _,
        minkFourierNeg_conj_eq_star_onShell hm f q, h00_plus q,
        show star (fourierOnShell hm f q) * fourierOnShell hm f q = ((‖fourierOnShell hm f q‖ ^ 2 : ℝ) : ℂ) by
          rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have hsq_eq : ‖(F.fieldAdj 0 f ⟨F.Ω, F.Ω_mem_domain⟩ : H)‖ ^ 2 =
        ∫ q : Fin 3 → ℝ, ‖fourierOnShell hm f q‖ ^ 2 * (omegaMass m q + q 2) ∂(onShellMeasure m) := by
      have hre := congr_arg Complex.re hinner
      rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq, RCLike.re_eq_complex_re,
        integral_map (continuous_onShellFourMom hm).measurable.aemeasurable hint_p.aestronglyMeasurable,
        ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_q] at hre
      exact hre.trans (integral_congr_ae (ae_of_all _ hpt))
    have hpos := dirac_weighted_integral_pos hm hf0 (hint_q.re.congr (ae_of_all _ hpt))
    nlinarith [norm_nonneg (F.fieldAdj 0 f ⟨F.Ω, F.Ω_mem_domain⟩ : H)]

private lemma exists_unit_ball_dirac_nontrivial {m : ℝ} (hm : 0 < m) :
    ∃ f : TestFn4D, Function.support f ⊆ Metric.ball (0 : Momentum) 1 ∧
      0 < ‖((freeDiracWightmanField hm).field 0 f
        ⟨(freeDiracWightmanField hm).Ω, (freeDiracWightmanField hm).Ω_mem_domain⟩ :
        FermionicFockHilbert m)‖ ∧
      0 < ‖((freeDiracWightmanField hm).fieldAdj 0 f
        ⟨(freeDiracWightmanField hm).Ω, (freeDiracWightmanField hm).Ω_mem_domain⟩ :
        FermionicFockHilbert m)‖ :=
  Exists.elim (exists_local_nonvanishing_bump_family hm (0 : Momentum) zero_lt_one)
    fun _ hι => Exists.elim hι fun _ hb => Exists.elim hb fun b hbp =>
      Exists.elim (hbp.2 0) fun i hi =>
        let hpos := dirac_realSpectral_pos_of_fourier hm (freeDiracRealSpectralField hm) rfl rfl (b i) hi
        ⟨b i, hbp.1 i, hpos.1, hpos.2⟩

private lemma pure_field_monomials_not_dense_core {d : ℕ} {ρ : SpinorRep d}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (W : WightmanField4D ρ H) (α₀ : Fin d) (f : TestFn4D)
    (hpos : 0 < ‖(W.fieldAdj α₀ f ⟨W.Ω, W.Ω_mem_domain⟩ : H)‖)
    (hvan : ∀ l : List (Fin d × TestFn4D),
      ⟪W.Ω, (evalWord W ((false, α₀, conjTestFn f) :: l.map fun p => (false, p.1, p.2)) : H)⟫_ℂ = 0) :
    ¬ Dense (Submodule.span ℂ (localFieldMonomials W Set.univ) : Set H) := by
  intro hdense
  set v : H := (W.fieldAdj α₀ f ⟨W.Ω, W.Ω_mem_domain⟩ : H)
  have hfold_eq : ∀ l : List (Fin d × TestFn4D),
      (l.foldr (fun p u => W.field p.1 p.2 u) ⟨W.Ω, W.Ω_mem_domain⟩ : W.domain) =
        evalWord W (l.map fun p => (false, p.1, p.2)) := fun l => by
    induction l with
    | nil => rfl
    | cons p ps ih => simp only [List.foldr_cons, List.map_cons, evalWord]; exact congr_arg _ ih
  have horth : ∀ s ∈ localFieldMonomials W Set.univ, ⟪v, s⟫_ℂ = 0 := by
    rintro _ ⟨l, _, rfl⟩
    rw [hfold_eq l]
    have hcc : conjTestFn (conjTestFn f) = f := by ext x; simp [conjTestFn_apply]
    have h := W.field_adj_inner α₀ (conjTestFn f) (evalWord W (l.map fun p => (false, p.1, p.2)))
      ⟨W.Ω, W.Ω_mem_domain⟩
    rw [hcc] at h
    rw [← inner_conj_symm, ← h, inner_conj_symm]
    exact hvan l
  have hv0 : v = 0 := eq_zero_of_orth_dense_span hdense horth
  rw [hv0, norm_zero] at hpos; exact lt_irrefl 0 hpos

/-- **Sharp Charged-Field Sanity Check:** Pure-`ψ` monomials `localFieldMonomials` (without `ψ†`/`ψ̄`)
are orthogonal to every 1-particle state `ψ_0†(f) Ω`, hence NOT dense in `FermionicFockHilbert m`. -/
theorem freeDirac_pure_field_monomials_not_dense {m : ℝ} (hm : 0 < m) :
    ¬ Dense (Submodule.span ℂ (localFieldMonomials (freeDiracWightmanField hm) Set.univ) :
      Set (FermionicFockHilbert m)) := by
  obtain ⟨f, _, _, hpos⟩ := exists_unit_ball_dirac_nontrivial hm
  refine pure_field_monomials_not_dense_core (freeDiracWightmanField hm) 0 f hpos fun l => ?_
  have hinner := freeDiracWightmanField_vac_charge_selection hm
    (b := fun _ : Fin (l.length + 1) => false)
    (α := fun k => if hk : k.1 = 0 then 0 else (l.get ⟨k.1 - 1, by omega⟩).1)
    (f := fun k => if hk : k.1 = 0 then conjTestFn f else (l.get ⟨k.1 - 1, by omega⟩).2)
    (by simp [wordCharge]; omega)
  have hword_eq : List.ofFn (fun k : Fin (l.length + 1) =>
      (false,
       (if hk : k.1 = 0 then (0 : Fin 4) else (l.get ⟨k.1 - 1, by omega⟩).1),
       (if hk : k.1 = 0 then conjTestFn f else (l.get ⟨k.1 - 1, by omega⟩).2))) =
      (false, 0, conjTestFn f) :: l.map fun p => (false, p.1, p.2) := by
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    cases i with
    | zero => simp
    | succ j => simp
  rwa [hword_eq] at hinner

/-- **Non-Vacuous Unit-Ball Reeh–Schlieder Witness (4D Free Massive Dirac):**
For every `m > 0`, on the unit ball `Metric.ball 0 1 ⊆ ℝ⁴`:
1. `localStarFieldMonomials (freeDiracWightmanField hm) (Metric.ball 0 1)` has dense span in
   `FermionicFockHilbert m`;
2. every `f : TestFn4D` supported in `Metric.ball 0 1` satisfies both `ψ_α(f) Ω = 0 → ψ_α(f) = 0`
   and `ψ_α†(f) Ω = 0 → ψ_α†(f) = 0` on all of `fermionicFockDomain m`;
3. there exists an explicit `f : TestFn4D` supported in `Metric.ball 0 1` with both
   `0 < ‖ψ_0(f) Ω‖` and `0 < ‖ψ_0†(f) Ω‖`. -/
theorem freeDirac_reeh_schlieder_unit_ball_witness {m : ℝ} (hm : 0 < m) :
    Dense (Submodule.span ℂ
      (localStarFieldMonomials (freeDiracWightmanField hm) (Metric.ball (0 : Momentum) 1)) :
      Set (FermionicFockHilbert m)) ∧
    (∀ (α : Fin 4) (f : TestFn4D), Function.support f ⊆ Metric.ball (0 : Momentum) 1 →
      ((freeDiracWightmanField hm).field α f
        ⟨(freeDiracWightmanField hm).Ω, (freeDiracWightmanField hm).Ω_mem_domain⟩ = 0 →
        (freeDiracWightmanField hm).field α f = 0) ∧
      ((freeDiracWightmanField hm).fieldAdj α f
        ⟨(freeDiracWightmanField hm).Ω, (freeDiracWightmanField hm).Ω_mem_domain⟩ = 0 →
        (freeDiracWightmanField hm).fieldAdj α f = 0)) ∧
    (∃ f : TestFn4D, Function.support f ⊆ Metric.ball (0 : Momentum) 1 ∧
      0 < ‖((freeDiracWightmanField hm).field 0 f
        ⟨(freeDiracWightmanField hm).Ω, (freeDiracWightmanField hm).Ω_mem_domain⟩ :
        FermionicFockHilbert m)‖ ∧
      0 < ‖((freeDiracWightmanField hm).fieldAdj 0 f
        ⟨(freeDiracWightmanField hm).Ω, (freeDiracWightmanField hm).Ω_mem_domain⟩ :
        FermionicFockHilbert m)‖) :=
  ⟨freeDirac_reeh_schlieder_local_cyclicity hm Metric.isOpen_ball
      ⟨0, Metric.mem_ball_self zero_lt_one⟩,
   fun α _ hsupp =>
     ⟨fun hvac => freeDirac_reeh_schlieder_local_separability hm Metric.isBounded_ball α hsupp hvac,
      fun hvac => freeDirac_reeh_schlieder_local_separability_adj hm Metric.isBounded_ball α hsupp hvac⟩,
   exists_unit_ball_dirac_nontrivial hm⟩

end
end SymmetryPhysics.Spacetime.Wightman
