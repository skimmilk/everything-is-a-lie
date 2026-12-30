/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.FreeScalarReehSchliederDensityBase4D

/-!
# Unconditional 4D Free Massive Scalar Reeh–Schlieder Cyclicity and Separability

Discharges the global translated-monomial density hypothesis `hglob_dense` of
`freeScalar_reeh_schlieder_wightman_cyclicity` unconditionally for every nonempty open spacetime
region `𝒪 ⊆ ℝ⁴` on the full local 4D free massive scalar field `freeScalarWightmanField hm`
(`m > 0`):

1. **Top-Sector Extraction & Global Translated-Monomial Density
   (`freeScalar_global_translated_monomials_dense`):** Strong induction on particle number `n`
   combines top-sector extraction of `φ(f_0^{a_0}) ⋯ φ(f_{n-1}^{a_{n-1}}) Ω` with
   `sector_eq_zero_of_orth_local_shifted_prod` to prove density of translated local field
   monomials in `BosonicFockHilbert m`.
2. **Unconditional Local Reeh–Schlieder Cyclicity (`freeScalar_reeh_schlieder_local_cyclicity`):**
   Applies `freeScalar_reeh_schlieder_wightman_cyclicity` to conclude that
   `localFieldMonomials (freeScalarWightmanField hm) 𝒪` has dense span in `BosonicFockHilbert m`
   for every nonempty open `𝒪 ⊆ ℝ⁴`.
3. **Unconditional Local Separability & Unit-Ball Witness
   (`freeScalar_reeh_schlieder_local_separability`, `freeScalar_reeh_schlieder_unit_ball_witness`):**
   Establishes `φ(f) Ω = 0 → φ(f) = 0` on all of `bosonicFockDomain m` for every boundedly
   supported `f : TestFn4D`, and bundles cyclicity, separability, and an explicit non-vanishing
   state `0 < ‖φ(f) Ω‖` on `Metric.ball 0 1`.
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix ENNReal InnerProductSpace

noncomputable section

/-! ### Section 1: Top-Sector Extraction & Unconditional Global Translated-Monomial Density -/

private lemma bosonCreate_apply_succ (m : ℝ) (ψ : Lp ℂ 2 (onShellMeasure m)) (Φ : BosonicFockDom m) (k : ℕ) :
    bosonCreate m ψ Φ (k + 1) = createSector (onShellMeasure m) true ψ (Φ k) := by
  induction Φ using DFinsupp.induction with
  | h0 => simp
  | ha n f Φ' _ _ ih =>
    rw [map_add, DFinsupp.add_apply, DFinsupp.add_apply, map_add, ih, createOp_single]
    congr 1
    by_cases hnk : n = k
    · subst hnk; simp
    · rw [DFinsupp.single_eq_of_ne (by omega : k + 1 ≠ n + 1),
        DFinsupp.single_eq_of_ne (by omega : k ≠ n), map_zero]

private lemma bosonAnnihil_apply (m : ℝ) (ψ : Lp ℂ 2 (onShellMeasure m)) (Φ : BosonicFockDom m) (k : ℕ) :
    bosonAnnihil m ψ Φ k = annihilSector (onShellMeasure m) true ψ (Φ (k + 1)) := by
  induction Φ using DFinsupp.induction with
  | h0 => simp
  | ha n f Φ' _ _ ih =>
    rw [map_add, DFinsupp.add_apply, DFinsupp.add_apply, map_add, ih]
    congr 1
    cases n with
    | zero =>
      rw [annihilOp_single_zero, DFinsupp.zero_apply,
        DFinsupp.single_eq_of_ne (Nat.succ_ne_zero k), map_zero]
    | succ n' =>
      rw [annihilOp_single_succ]
      by_cases hnk : n' = k
      · subst hnk; simp
      · rw [DFinsupp.single_eq_of_ne (by omega : k ≠ n'),
          DFinsupp.single_eq_of_ne (by omega : k + 1 ≠ n' + 1), map_zero]

private lemma freeScalarField_foldr_top_sector {m : ℝ} (hm : 0 < m) :
    ∀ {n : ℕ} (g : Fin n → TestFn4D),
      let Φ := (List.ofFn g).foldr (fun h u => freeScalarField hm (schwartzToFreeTestFn hm h) u) (bosonVac m)
      (∀ k, n < k → Φ k = 0) ∧
      Φ n = createSectorProd (onShellMeasure m) (fun k => posShellLp hm (schwartzToFreeTestFn hm (g k)))
  | 0, _ =>
    ⟨fun k hk => by simp [bosonVac, fockVac, DFinsupp.single_eq_of_ne (by omega : k ≠ 0)],
     by simp [bosonVac, fockVac, createSectorProd]⟩
  | n + 1, g => by
    obtain ⟨hhi, htop⟩ := freeScalarField_foldr_top_sector (hm := hm) (fun k : Fin n => g k.succ)
    set Φ' := (List.ofFn fun k : Fin n => g k.succ).foldr
      (fun h u => freeScalarField hm (schwartzToFreeTestFn hm h) u) (bosonVac m)
    have hstep : (List.ofFn g).foldr (fun h u => freeScalarField hm (schwartzToFreeTestFn hm h) u) (bosonVac m) =
        bosonAnnihil m (negShellLp hm (schwartzToFreeTestFn hm (g 0))) Φ' +
          bosonCreate m (posShellLp hm (schwartzToFreeTestFn hm (g 0))) Φ' := by
      rw [List.ofFn_succ, List.foldr_cons]; rfl
    refine ⟨fun k hk => ?_, ?_⟩
    · rw [hstep, DFinsupp.add_apply, bosonAnnihil_apply, hhi (k + 1) (by omega), map_zero, zero_add]
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      rw [bosonCreate_apply_succ, hhi k' (by omega), map_zero]
    · rw [hstep, DFinsupp.add_apply, bosonAnnihil_apply, hhi (n + 2) (by omega), map_zero, zero_add,
        bosonCreate_apply_succ, htop]; rfl

private lemma wightman_foldr_coe_eq_fockDomEmbed {m : ℝ} (hm : 0 < m) {n : ℕ}
    (g : Fin n → TestFn4D) :
    (((List.ofFn fun k : Fin n => ((0 : Fin 1), g k)).foldr
      (fun p u => (freeScalarWightmanField hm).field p.1 p.2 u)
      ⟨(freeScalarWightmanField hm).Ω, (freeScalarWightmanField hm).Ω_mem_domain⟩ :
      (freeScalarWightmanField hm).domain) : BosonicFockHilbert m) =
    fockDomEmbed m ((List.ofFn g).foldr (fun h u => freeScalarField hm (schwartzToFreeTestFn hm h) u) (bosonVac m)) := by
  have h1 := congr_arg Subtype.val
    (wightman_foldr_eq_domainOp hm (List.ofFn fun k : Fin n => ((0 : Fin 1), g k)))
  have hmap : (List.ofFn fun k : Fin n => ((0 : Fin 1), g k)).map Prod.snd = List.ofFn g := by
    rw [List.map_ofFn]; rfl
  have h2 := domain_coe_eq m (((List.ofFn fun k : Fin n => ((0 : Fin 1), g k)).map Prod.snd).foldr
    (fun h u => freeScalarDomainOp hm h u) ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩)
  have h3 := congr_arg (fockDomEmbed m) (fockDomEquiv_symm_foldr hm
    ((List.ofFn fun k : Fin n => ((0 : Fin 1), g k)).map Prod.snd))
  exact h1.trans (h2.trans (h3.trans (by rw [hmap])))

private lemma inner_foldr_of_lower_zero {m : ℝ} (hm : 0 < m) (Ψ : BosonicFockHilbert m)
    {n : ℕ} (hlow : ∀ k < n, Ψ k = 0) (f : Fin n → TestFn4D) (a : Fin n → Momentum) :
    ⟪Ψ, ((List.ofFn fun k : Fin n => ((0 : Fin 1), poincareTestAct (poincareTrans (a k)) (f k))).foldr
      (fun p u => (freeScalarWightmanField hm).field p.1 p.2 u)
      ⟨(freeScalarWightmanField hm).Ω, (freeScalarWightmanField hm).Ω_mem_domain⟩ :
      (freeScalarWightmanField hm).domain).1⟫_ℂ =
    ⟪(Ψ n).1, (createSectorProd (onShellMeasure m) fun k => shiftedPos hm (a k) (f k)).1⟫_ℂ := by
  let g : Fin n → TestFn4D := fun k => poincareTestAct (poincareTrans (a k)) (f k)
  have hcoe := wightman_foldr_coe_eq_fockDomEmbed hm g
  have hsec := freeScalarField_foldr_top_sector (hm := hm) g
  have hshift_eq : (fun k : Fin n => posShellLp hm (schwartzToFreeTestFn hm (g k))) =
      fun k => shiftedPos hm (a k) (f k) := funext fun k =>
    (scalarOneParticleUnitary_posShellLp hm (poincareTrans (a k)) (f k)).symm
  rw [hcoe, lp.inner_eq_tsum, tsum_eq_single n]
  · rw [fockDomEmbed_apply, hsec.2, hshift_eq]; rfl
  · intro k hk
    by_cases hlt : k < n
    · rw [hlow k hlt, inner_zero_left]
    · rw [fockDomEmbed_apply, hsec.1 k (by omega), inner_zero_right]

private lemma orth_to_all_shifted_eq_zero {m : ℝ} (hm : 0 < m) {x₀ : Momentum} {r : ℝ} (hr : 0 < r)
    (Ψ : BosonicFockHilbert m)
    (horth : ∀ (n : ℕ) (f : Fin n → TestFn4D) (a : Fin n → Momentum),
      (∀ k, Function.support (f k) ⊆ Metric.ball x₀ r) →
      ⟪Ψ, ((List.ofFn fun k : Fin n => ((0 : Fin 1), poincareTestAct (poincareTrans (a k)) (f k))).foldr
        (fun p u => (freeScalarWightmanField hm).field p.1 p.2 u)
        ⟨(freeScalarWightmanField hm).Ω, (freeScalarWightmanField hm).Ω_mem_domain⟩ :
        (freeScalarWightmanField hm).domain).1⟫_ℂ = 0) :
    Ψ = 0 := by
  have hsec : ∀ n : ℕ, Ψ n = 0 := fun n => by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      refine sector_eq_zero_of_orth_local_shifted_prod hm (x₀ := x₀) hr (Ψ n) fun f a hf => ?_
      rw [← inner_foldr_of_lower_zero hm Ψ ih f a]
      exact horth n f a hf
  exact lp.ext (funext hsec)

private lemma support_poincareTrans_subset_open {𝒪 : Set Momentum} {x₀ : Momentum} {R : ℝ}
    (hball : Metric.ball x₀ R ⊆ 𝒪) {f : TestFn4D} (hf : Function.support f ⊆ Metric.ball x₀ (R / 2))
    {b : Momentum} (hb : ‖b‖ < R / 2) :
    Function.support (poincareTestAct (poincareTrans b) f) ⊆ 𝒪 := by
  intro x hx
  have hfx : f (x - b) ≠ 0 := by simpa [poincareTestAct_apply, poincareTrans, sl2Act_one] using hx
  have hxb : ‖x - b - x₀‖ < R / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hf hfx
  exact hball (Metric.mem_ball.mpr (by
    rw [dist_eq_norm]
    calc ‖x - x₀‖ = ‖(x - b - x₀) + b‖ := by congr 1; abel
      _ ≤ ‖x - b - x₀‖ + ‖b‖ := norm_add_le _ _
      _ < R / 2 + R / 2 := add_lt_add hxb hb
      _ = R := add_halves R))

/-- **Unconditional Global Density of Translated Local Field Monomials:**
For every `m > 0` and every nonempty open `𝒪 ⊆ ℝ⁴`, the span of all spacetime-translated field
monomials smeared with compactly supported test functions strictly inside `𝒪` is dense in
`BosonicFockHilbert m`. -/
theorem freeScalar_global_translated_monomials_dense {m : ℝ} (hm : 0 < m) {𝒪 : Set Momentum}
    (h𝒪_open : IsOpen 𝒪) (h𝒪_ne : 𝒪.Nonempty) :
    Dense (Submodule.span ℂ
      { v : BosonicFockHilbert m | ∃ (n : ℕ) (α : Fin n → Fin 1) (f : Fin n → TestFn4D) (a : Fin n → Momentum),
        (∀ k, Function.support (f k) ⊆ 𝒪) ∧
        (∃ ε > 0, ∀ k, ∀ b : Momentum, ‖b‖ < ε → Function.support (poincareTestAct (poincareTrans b) (f k)) ⊆ 𝒪) ∧
        v = ((List.ofFn fun k => (α k, poincareTestAct (poincareTrans (a k)) (f k))).foldr
          (fun p u => (freeScalarWightmanField hm).field p.1 p.2 u)
          ⟨(freeScalarWightmanField hm).Ω, (freeScalarWightmanField hm).Ω_mem_domain⟩ :
          (freeScalarWightmanField hm).domain).1 } : Set (BosonicFockHilbert m)) :=
  Exists.elim h𝒪_ne fun x₀ hx₀ =>
    Exists.elim (Metric.isOpen_iff.mp h𝒪_open x₀ hx₀) fun R hR =>
      dense_span_of_orth_eq_zero fun Ψ hΨ =>
        orth_to_all_shifted_eq_zero hm (half_pos hR.1) Ψ fun n f a hf =>
          hΨ _ ⟨n, fun _ => 0, f, a,
            fun k _ hx => hR.2 (Metric.ball_subset_ball (half_le_self hR.1.le) (hf k hx)),
            ⟨R / 2, half_pos hR.1, fun k _ hb => support_poincareTrans_subset_open hR.2 (hf k) hb⟩, rfl⟩

/-! ### Section 2: Unconditional Local Reeh–Schlieder Cyclicity, Separability, & Unit-Ball Witness -/

/-- **Unconditional 4D Free Massive Scalar Local Reeh–Schlieder Cyclicity:**
For every `m > 0` and every nonempty open spacetime region `𝒪 ⊆ ℝ⁴`, the local field polynomial
subspace `𝒜(𝒪) Ω` generated by `freeScalarWightmanField hm` is dense in `BosonicFockHilbert m`. -/
theorem freeScalar_reeh_schlieder_local_cyclicity {m : ℝ} (hm : 0 < m) {𝒪 : Set Momentum}
    (h𝒪_open : IsOpen 𝒪) (h𝒪_ne : 𝒪.Nonempty) :
    Dense (Submodule.span ℂ (localFieldMonomials (freeScalarWightmanField hm) 𝒪) : Set (BosonicFockHilbert m)) :=
  freeScalar_reeh_schlieder_wightman_cyclicity hm
    (freeScalar_global_translated_monomials_dense hm h𝒪_open h𝒪_ne)

private lemma wightman_separability_from_vac {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : WightmanField4D ρ H) (hcomm : OpSpacelikeComm F)
    (hself : ∀ β g, F.fieldAdj β g = F.field β g)
    (hcyc : ∀ 𝒪' : Set Momentum, IsOpen 𝒪' → 𝒪'.Nonempty →
      Dense (Submodule.span ℂ (localFieldMonomials F 𝒪') : Set H))
    {𝒪 : Set Momentum} (hbdd : Bornology.IsBounded 𝒪)
    {α : Fin d} {f : TestFn4D} (hsupp : Function.support f ⊆ 𝒪)
    (hvac : F.field α f ⟨F.Ω, F.Ω_mem_domain⟩ = 0) :
    F.field α f = 0 := by
  obtain ⟨𝒪', h𝒪'_open, h𝒪'_ne, hsp⟩ := exists_spacelike_open_ball_of_bounded hbdd
  have hdense := hcyc 𝒪' h𝒪'_open h𝒪'_ne
  have hvac_adj : F.fieldAdj α (conjTestFn f) ⟨F.Ω, F.Ω_mem_domain⟩ = 0 := by
    apply Subtype.ext
    refine eq_zero_of_orth_dense_span hdense ?_
    rintro _ ⟨l, hl, rfl⟩
    have hfold : F.field α f (l.foldr (fun p u => F.field p.1 p.2 u) ⟨F.Ω, F.Ω_mem_domain⟩) = 0 := by
      induction l with
      | nil => exact hvac
      | cons p ps ih =>
        have hsep : SpacelikeSeparated f p.2 := fun x y hx hy =>
          hsp x (hsupp hx) y (hl p List.mem_cons_self hy)
        have hcp := sub_eq_zero.mp (hcomm α p.1 f p.2 hsep
          (ps.foldr (fun q u => F.field q.1 q.2 u) ⟨F.Ω, F.Ω_mem_domain⟩))
        rw [hself p.1 p.2] at hcp
        simp only [List.foldr_cons]
        rw [hcp, ih fun q hq => hl q (List.mem_cons_of_mem p hq), map_zero]
    have hadj := F.field_adj_inner α f
      (l.foldr (fun p u => F.field p.1 p.2 u) ⟨F.Ω, F.Ω_mem_domain⟩) ⟨F.Ω, F.Ω_mem_domain⟩
    rw [hfold, ZeroMemClass.coe_zero, inner_zero_left] at hadj
    rw [← inner_conj_symm, ← hadj, map_zero]
  exact reeh_schlieder_separability_wightman F (Or.inl hcomm) hsp hsupp hvac_adj hdense

/-- **Unconditional 4D Free Massive Scalar Local Reeh–Schlieder Separability:**
For every `m > 0`, every bounded region `𝒪 ⊆ ℝ⁴`, and every test function `f : TestFn4D`
supported in `𝒪`, `φ(f) Ω = 0` forces `φ(f) = 0` on the entire bosonic Fock domain
`bosonicFockDomain m`. -/
theorem freeScalar_reeh_schlieder_local_separability {m : ℝ} (hm : 0 < m)
    {𝒪 : Set Momentum} (hbdd : Bornology.IsBounded 𝒪)
    {f : TestFn4D} (hsupp : Function.support f ⊆ 𝒪)
    (hvac : (freeScalarWightmanField hm).field 0 f
      ⟨(freeScalarWightmanField hm).Ω, (freeScalarWightmanField hm).Ω_mem_domain⟩ = 0) :
    (freeScalarWightmanField hm).field 0 f = 0 :=
  wightman_separability_from_vac (freeScalarWightmanField hm)
    (freeScalarWightmanField_opSpacelikeComm hm) (fun _ _ => rfl)
    (fun _ hopen hne => freeScalar_reeh_schlieder_local_cyclicity hm hopen hne)
    hbdd hsupp hvac

private lemma integral_norm_sq_fourierOnShell_pos {m : ℝ} (hm : 0 < m) {f : TestFn4D}
    (hf0 : fourierOnShell hm f 0 ≠ 0) :
    0 < ∫ q : Fin 3 → ℝ, ‖fourierOnShell hm f q‖ ^ 2 ∂(onShellMeasure m) := by
  have hint_sq : Integrable (fun q : Fin 3 → ℝ => ‖fourierOnShell hm f q‖ ^ 2) (onShellMeasure m) :=
    (memLp_fourierOnShell_schwartz hm f).norm.integrable_sq
  have hne0 : 0 < ‖fourierOnShell hm f 0‖ ^ 2 := pow_pos (norm_pos_iff.mpr hf0) 2
  obtain ⟨δ, hδ, hδ_pos⟩ := Metric.continuousAt_iff.mp
    (((continuous_fourierOnShell hm f).norm.pow 2).continuousAt (x := (0 : Fin 3 → ℝ)))
    (‖fourierOnShell hm f 0‖ ^ 2 / 2) (by positivity)
  have hball_pos : (0 : ℝ≥0∞) < onShellMeasure m (Metric.ball (0 : Fin 3 → ℝ) δ) := by
    rw [onShellMeasure, lorentzInvMeasure, withDensity_apply _ measurableSet_ball]
    refine (setLIntegral_pos_iff (continuous_invEnergyDensity hm).measurable.ennreal_ofReal).mpr ?_
    have hsupp_eq : Function.support (fun x : Fin 3 → ℝ => ENNReal.ofReal (invEnergyDensity m x)) = Set.univ :=
      Set.eq_univ_of_forall fun q => (ENNReal.ofReal_pos.mpr (invEnergyDensity_pos hm q)).ne'
    rw [hsupp_eq, Set.univ_inter]; exact Metric.measure_ball_pos volume 0 hδ
  refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) fun h0 => ?_
  have hzero_set : onShellMeasure m {q : Fin 3 → ℝ | ¬ ‖fourierOnShell hm f q‖ ^ 2 = 0} = 0 :=
    ae_iff.mp ((integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint_sq).mp h0.symm)
  have hsub : Metric.ball (0 : Fin 3 → ℝ) δ ⊆ {q : Fin 3 → ℝ | ¬ ‖fourierOnShell hm f q‖ ^ 2 = 0} := by
    intro q hq hq0
    have hlt : |‖fourierOnShell hm f q‖ ^ 2 - ‖fourierOnShell hm f 0‖ ^ 2| <
        ‖fourierOnShell hm f 0‖ ^ 2 / 2 := by
      simpa [Real.dist_eq] using hδ_pos hq
    rw [hq0, zero_sub, abs_neg, abs_of_pos hne0] at hlt; linarith
  exact hball_pos.ne' (measure_mono_null hsub hzero_set)

private lemma exists_unit_ball_nontrivial_testFn {m : ℝ} (hm : 0 < m) :
    ∃ f : TestFn4D, Function.support f ⊆ Metric.ball (0 : Momentum) 1 ∧
      0 < ‖(freeScalarDomainOp hm f ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ :
        BosonicFockHilbert m)‖ := by
  refine Exists.elim (exists_local_nonvanishing_bump_family hm (0 : Momentum) zero_lt_one)
    fun ι hι => Exists.elim hι fun _ hb => Exists.elim hb fun b hbp =>
      Exists.elim (hbp.2 0) fun i hi => ⟨b i, hbp.1 i, ?_⟩
  have hpos := integral_norm_sq_fourierOnShell_pos hm hi
  have hmap : ∫ p : Momentum, ‖minkFourierPos (b i) p‖ ^ 2 ∂(onShellMomentumMeasure hm) =
      ∫ q : Fin 3 → ℝ, ‖fourierOnShell hm (b i) q‖ ^ 2 ∂(onShellMeasure m) := by
    have hcont_m : Continuous fun p : Momentum => ‖minkFourierPos (b i) p‖ ^ 2 := by
      have hc : Continuous (minkFourierPos (b i)) :=
        continuous_of_dominated (bound := fun x : Momentum => ‖b i x‖)
          (fun p => ((b i).continuous.mul (Complex.continuous_exp.comp (continuous_const.mul
            (Complex.continuous_ofReal.comp (by unfold minkDot; fun_prop))))).aestronglyMeasurable)
          (fun p => ae_of_all _ fun x => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one])
          (b i).integrable.norm (ae_of_all _ fun x => continuous_const.mul (Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp (by unfold minkDot; fun_prop)))))
      exact hc.norm.pow 2
    rw [onShellMomentumMeasure, integral_map (μ := onShellMeasure m)
      (continuous_onShellFourMom hm).measurable.aemeasurable hcont_m.aestronglyMeasurable]
    exact integral_congr_ae (ae_of_all _ fun q => by simp [minkFourierPos_eq_fourier4D, fourierOnShell])
  set x : ℝ := ‖(freeScalarDomainOp hm (b i) ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ :
    BosonicFockHilbert m)‖
  have hx_nn : 0 ≤ x := norm_nonneg _
  have hx_sq : 0 < x ^ 2 := by rw [freeScalarDomainOp_norm_sq_vac hm (b i), hmap]; exact hpos
  nlinarith

/-- **Non-Vacuous Unit-Ball Reeh–Schlieder Witness:**
For every `m > 0`, on the unit ball `Metric.ball 0 1 ⊆ ℝ⁴`:
1. `localFieldMonomials (freeScalarWightmanField hm) (Metric.ball 0 1)` has dense span in
   `BosonicFockHilbert m`;
2. every `f : TestFn4D` supported in `Metric.ball 0 1` with `φ(f) Ω = 0` vanishes on all of
   `bosonicFockDomain m`;
3. there exists an explicit `f : TestFn4D` supported in `Metric.ball 0 1` with `0 < ‖φ(f) Ω‖`. -/
theorem freeScalar_reeh_schlieder_unit_ball_witness {m : ℝ} (hm : 0 < m) :
    Dense (Submodule.span ℂ
      (localFieldMonomials (freeScalarWightmanField hm) (Metric.ball (0 : Momentum) 1)) :
      Set (BosonicFockHilbert m)) ∧
    (∀ f : TestFn4D, Function.support f ⊆ Metric.ball (0 : Momentum) 1 →
      (freeScalarWightmanField hm).field 0 f
        ⟨(freeScalarWightmanField hm).Ω, (freeScalarWightmanField hm).Ω_mem_domain⟩ = 0 →
      (freeScalarWightmanField hm).field 0 f = 0) ∧
    (∃ f : TestFn4D, Function.support f ⊆ Metric.ball (0 : Momentum) 1 ∧
      0 < ‖((freeScalarWightmanField hm).field 0 f
        ⟨(freeScalarWightmanField hm).Ω, (freeScalarWightmanField hm).Ω_mem_domain⟩ :
        BosonicFockHilbert m)‖) :=
  ⟨freeScalar_reeh_schlieder_local_cyclicity hm Metric.isOpen_ball
      ⟨0, Metric.mem_ball_self zero_lt_one⟩,
   fun _ hsupp hvac => freeScalar_reeh_schlieder_local_separability hm
      Metric.isBounded_ball hsupp hvac,
   exists_unit_ball_nontrivial_testFn hm⟩

end
end SymmetryPhysics.Spacetime.Wightman
