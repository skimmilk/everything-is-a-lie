/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.LatticeQCD.OSKernel

/-!
# 4D Lattice QCD with Dynamical Wilson Fermions: Osterwalder–Seiler Reflection Positivity & Master Theorem

Completes the Osterwalder–Seiler (1978) reflection positivity theorem for 4D `SU(N)` Lattice QCD
with dynamical Wilson fermions at `0 ≤ |κ| ≤ 1/8`, and packages the full 4D Wilson-fermion theory
together with an explicit `SU(3)` (`N = 3, N_f = 2, κ = 1/16`) concrete benchmark:

1. **Exact Dynamical 4D Lattice QCD OS Reflection Positivity:**
   - `wilson_qcd_4d_os_reflection_positivity`: for all `N : ℕ`, `β ≥ 0`, `|κ| < 1/8`, `NfPairs : ℕ`
     (`N_f = 2 * NfPairs`), and every continuous positive-time observable `F`:
     `0 ≤ osExpectQCD_4D N β κ NfPairs F F`.
   - `wilson_qcd_4d_os_reflection_positivity_single_flavor` & `_le_eighth`: unnormalized OS
     reflection positivity for both `N_f = 1` and `N_f = 2 * NfPairs` extending continuously to
     all `|κ| ≤ 1/8` (including the critical hopping `κ = 1/8`).
2. **Master Theorem (`wilson_fermions_4d_lattice_qcd_master`) & `SU(3)` `N_f = 2` Benchmark:**
   - Unifies Clifford algebra, gauge covariance, `γ₅`-Hermiticity, strict determinant positivity,
     `‖H_W‖_op ≤ 8`, Neumann hopping convergence, Wilson doubler removal, Lüscher 3D spatial
     positivity, 4D OS reflection positivity, and volume/gauge-uniform meson exponential decay.
   - Explicit `SU(3)` (`N = 3, N_f = 2, κ = 1/16`) benchmark with `‖D_W⁻¹‖_op ≤ 2`, Lüscher spatial
     coercivity `5/8` (`1/4` at `κ = 1/8`), OS reflection positivity, and dynamical meson decay
     `≤ 48 * (1/4)^t` (mass gap `2 * log 2 > 0`).
-/

namespace EverythingIsALie.LatticeGauge.WilsonFermions4D
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open EverythingIsALie.LatticeGauge EverythingIsALie.LatticeGauge.SU2D4 EverythingIsALie.LatticeGauge.SUND4
open EverythingIsALie.Lie
open MeasureTheory
open scoped BigOperators Matrix

noncomputable section
section OSReflectionPositivity
variable {N Lx Ly Lz T : ℕ}

/-! ### 1. Symmetric-Slab `SU(N)` Haar Measure & Gauge-Shift Helpers -/

lemma mp_pi_coordwiseW {α : Type*} [Fintype α] (φ : α → CompactSU N → CompactSU N)
    (hφ : ∀ a, MeasurePreserving (φ a) (suNHaarMeasure N) (suNHaarMeasure N)) :
    MeasurePreserving (fun (U : α → CompactSU N) a => φ a (U a))
      (Measure.pi fun _ : α => suNHaarMeasure N) (Measure.pi fun _ : α => suNHaarMeasure N) := by
  have hm : Measurable (fun (U : α → CompactSU N) a => φ a (U a)) :=
    measurable_pi_lambda _ fun a => (hφ a).measurable.comp (measurable_pi_apply a)
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),
    show (fun (U : α → CompactSU N) a => φ a (U a)) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun a => φ a ⁻¹' s a) from by ext U; simp [Set.mem_pi], Measure.pi_pi]
  exact Finset.prod_congr rfl fun a _ => (hφ a).measure_preimage (hs a).nullMeasurableSet

lemma mergeW_cont : Continuous (fun t : CrossConfigSUN4D N Lx Ly Lz T ×
    PosConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T => mergeConfigSUN4D t.1 t.2.1 t.2.2) :=
  continuous_pi fun e => by
    unfold mergeConfigSUN4D; split_ifs
    · exact (continuous_apply _).comp continuous_fst
    · exact (continuous_apply _).comp (continuous_fst.comp continuous_snd)
    · exact ((continuous_apply _).comp (continuous_snd.comp continuous_snd)).inv
    · exact (continuous_apply _).comp (continuous_snd.comp continuous_snd)

lemma mergeW_pos_cont :
    Continuous (fun uP : PosConfigSUN4D N Lx Ly Lz T => mergeConfigSUN4D (fun _ => 1) uP (fun _ => 1)) :=
  mergeW_cont.comp (show Continuous (fun uP : PosConfigSUN4D N Lx Ly Lz T =>
    ((fun _ : CrossLink4D Lx Ly Lz T => (1 : CompactSU N)), uP, (fun _ : PosLink4D Lx Ly Lz T => (1 : CompactSU N)))) from
      continuous_const.prodMk (continuous_id.prodMk continuous_const))

lemma posWeightW_cont (β : ℝ) : Continuous (posWeightSUN4D (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T) β) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun p _ => by
    split_ifs
    · exact (suNReTr_continuous N).comp ((plaqSUN_4D_continuous p).comp mergeW_pos_cont)
    · exact continuous_const))

private def linkSplitW :
    (CrossLink4D Lx Ly Lz T ⊕ (PosLink4D Lx Ly Lz T ⊕ PosLink4D Lx Ly Lz T)) ≃ SU2Link4D (symL4 Lx Ly Lz T) where
  toFun | .inl e => e.1 | .inr (.inl e) => e.1 | .inr (.inr e) => reflectLink4D e.1
  invFun e := if hc : isCrossLink4D e then .inl ⟨e, hc⟩
      else if hp : isPosLink4D e then .inr (.inl ⟨e, hp⟩)
      else .inr (.inr ⟨reflectLink4D e, (isPosLink_ref_sym e).mpr (isNegOfNot_sym hc hp)⟩)
  left_inv
    | .inl ⟨e, hc⟩ => by dsimp only; rw [dif_pos hc]
    | .inr (.inl ⟨e, hp⟩) => by dsimp only; rw [dif_neg (fun ⟨_, ht⟩ => by omega), dif_pos hp]
    | .inr (.inr ⟨e, hp⟩) => by
        have hn := (isNegLink_ref_sym e).mpr hp
        dsimp only; rw [dif_neg (fun ⟨h3, ht⟩ => by rcases hn with ⟨hne, _⟩ | ⟨_, hlt⟩; exact hne h3; omega),
          dif_neg (fun hp' => by rcases hn with ⟨_, hle⟩ | ⟨_, hlt⟩ <;> omega)]
        congr 2; exact Subtype.ext (reflectLink4D_invol e)
  right_inv e := by
    dsimp only; by_cases hc : isCrossLink4D e
    · rw [dif_pos hc]
    · by_cases hp : isPosLink4D e
      · rw [dif_neg hc, dif_pos hp]
      · rw [dif_neg hc, dif_neg hp]; exact reflectLink4D_invol e

lemma mp_mergeW :
    MeasurePreserving (fun t : CrossConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T =>
      mergeConfigSUN4D t.1 t.2.1 t.2.2)
      ((muCrossSUN4D N Lx Ly Lz T).prod ((muPosSUN4D N Lx Ly Lz T).prod (muPosSUN4D N Lx Ly Lz T)))
      (suNConfigMeasure4D N (symL4 Lx Ly Lz T)) := by
  have hm := (mergeW_cont (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T)).measurable
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  let sM : PosLink4D Lx Ly Lz T → Set (CompactSU N) :=
    fun e => if e.1.1 = 3 then Inv.inv ⁻¹' s (reflectLink4D e.1) else s (reflectLink4D e.1)
  have hpre : (fun t : CrossConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T =>
      mergeConfigSUN4D t.1 t.2.1 t.2.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi fun e : CrossLink4D Lx Ly Lz T => s e.1) ×ˢ
      ((Set.univ.pi fun e : PosLink4D Lx Ly Lz T => s e.1) ×ˢ (Set.univ.pi sM)) := by
    ext ⟨uC, uP, uM⟩; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod, sM]
    refine ⟨fun h => ⟨fun e => by simpa [merge_cross_sym _ _ _ e.2] using h e.1,
      fun e => by simpa [merge_pos_sym _ _ _ e.2] using h e.1, fun e => ?_⟩, fun ⟨hC, hP, hM⟩ e => ?_⟩
    · have hn := (isNegLink_ref_sym e.1).mpr e.2; have h' := h (reflectLink4D e.1)
      rw [merge_neg_sym _ _ _ hn, reflectLink4D_fst_sym,
        show (⟨reflectLink4D (reflectLink4D e.1), (isPosLink_ref_sym _).mpr hn⟩ : PosLink4D _ _ _ _) = e from Subtype.ext (reflectLink4D_invol e.1)] at h'
      split_ifs at h' ⊢ <;> exact h'
    · by_cases hc : isCrossLink4D e
      · rw [merge_cross_sym _ _ _ hc]; exact hC ⟨e, hc⟩
      · by_cases hp : isPosLink4D e
        · rw [merge_pos_sym _ _ _ hp]; exact hP ⟨e, hp⟩
        · have hn := isNegOfNot_sym hc hp; rw [merge_neg_sym _ _ _ hn]
          have h' := hM ⟨reflectLink4D e, (isPosLink_ref_sym e).mpr hn⟩
          rw [reflectLink4D_fst_sym, reflectLink4D_invol] at h'; split_ifs at h' ⊢ <;> exact h'
  rw [hpre, Measure.prod_prod, Measure.prod_prod, muCrossSUN4D, muPosSUN4D, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi]
  simp_rw [show ∀ e : PosLink4D Lx Ly Lz T, suNHaarMeasure N (sM e) = suNHaarMeasure N (s (reflectLink4D e.1)) from
    fun e => by simp only [sM]; split_ifs; exact (measurePreserving_inv_suN N).measure_preimage (hs _).nullMeasurableSet; rfl]
  rw [← Equiv.prod_comp (linkSplitW (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T)), Fintype.prod_sum_type, Fintype.prod_sum_type]; rfl

lemma cont_paramW {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [FirstCountableTopology X]
    [CompactSpace X] [CompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure Y} [IsFiniteMeasure μ] {f : X → Y → ℝ}
    (hf : Continuous (fun p : X × Y => f p.1 p.2)) : Continuous (fun x => ∫ y, f x y ∂μ) := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact continuous_of_dominated (fun _ => (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun x => Filter.Eventually.of_forall fun y => hB (x, y) (Set.mem_univ _)) (integrable_const B)
    (Filter.Eventually.of_forall fun _ => hf.comp (continuous_id.prodMk continuous_const))

lemma crossPlaq_gauge_traceW (g h : CrossConfigSUN4D N Lx Ly Lz T) (uP uM : PosConfigSUN4D N Lx Ly Lz T)
    (p : CrossPlaq4D Lx Ly Lz T) :
    suNReTr N (uM (crossPlaqTopLink p) * ((g (crossPlaqRightLink p))⁻¹ * h (crossPlaqRightLink p)) *
      (uP (crossPlaqTopLink p))⁻¹ * ((g (crossPlaqLeftLink p))⁻¹ * h (crossPlaqLeftLink p))⁻¹) =
    suNReTr N (gaugePosW g uM (crossPlaqTopLink p) * (gaugePosW h uP (crossPlaqTopLink p))⁻¹) := by
  have hμ3 : p.1.1.1.1 ≠ 3 := fun heq => absurd (heq ▸ p.1.1.2) (not_lt.mpr (Fin.le_last _))
  have hSrc : crossLinkOf (linkSrc4D (crossPlaqTopLink p).1) = crossPlaqLeftLink p := by
    apply Subtype.ext; refine mkLink4D_congr (funext fun ρ => ?_) 3 _ _; by_cases hρ : ρ = 3
    · subst hρ; apply Fin.ext; simp [p.2.2]
    · simp only [Function.update_of_ne hρ, linkSrc4D, crossPlaqTopLink, mkLink4D, step4D_apply_ne _ _ hρ]
  have hDst : crossLinkOf (linkDst4D (crossPlaqTopLink p).1) = crossPlaqRightLink p := by
    apply Subtype.ext; refine mkLink4D_congr (funext fun ρ => ?_) 3 _ _; by_cases hρ : ρ = 3
    · subst hρ; apply Fin.ext; simp [step4D_apply_ne _ _ hμ3.symm, p.2.2]
    · simp only [Function.update_of_ne hρ, linkDst4D, crossPlaqTopLink, mkLink4D]; by_cases hρμ : ρ = p.1.1.1.1
      · subst hρμ; apply Fin.ext; simp only [step4D, Function.update_self, Function.update_of_ne hμ3]
      · simp only [step4D, Function.update_of_ne hρμ, Function.update_of_ne hρ]
  simp only [gaugePosW, hSrc, hDst]; set gl := g (crossPlaqLeftLink p); rw [← suNReTr_conj N gl]; congr 1; group

lemma posAction_gauge_invW (g : CrossConfigSUN4D N Lx Ly Lz T) (u : PosConfigSUN4D N Lx Ly Lz T) :
    posActionSUN4D (gaugePosW g u) = posActionSUN4D u := by
  let g4 : Site4D (symL4 Lx Ly Lz T) → CompactSU N := fun v => g (crossLinkOf v)
  refine Finset.sum_congr rfl fun p _ => ?_; split_ifs with hp
  · have hcongr : plaqSUN_4D (mergeConfigSUN4D (fun _ => 1) (gaugePosW g u) (fun _ => 1)) p =
        plaqSUN_4D (suNGaugeAct4D g4 (mergeConfigSUN4D (fun _ => 1) u (fun _ => 1))) p := by
      rcases p with ⟨⟨⟨μ, ν⟩, hμν⟩, ⟨v, hμ, hν⟩⟩; dsimp only at hμ hν
      have hμ3 : μ ≠ 3 := fun heq => absurd (heq ▸ hμν) (not_lt.mpr (Fin.le_last _))
      have ht : T + 1 ≤ (v 3).1 := hp
      have hp2 : T + 1 ≤ (step4D v μ hμ 3).1 := by rw [step4D_apply_ne _ _ hμ3.symm]; exact ht
      have hp3 : T + 1 ≤ (step4D v ν hν 3).1 := by
        by_cases hν3 : ν = 3
        · subst hν3; simp [step4D_apply_self]; omega
        · rw [step4D_apply_ne _ _ (Ne.symm hν3)]; exact ht
      have heq : ∀ e, isPosLink4D e → mergeConfigSUN4D (fun _ => 1) (gaugePosW g u) (fun _ => 1) e =
          suNGaugeAct4D g4 (mergeConfigSUN4D (fun _ => 1) u (fun _ => 1)) e := fun e he => by
        rw [suNGaugeAct4D, merge_pos_sym _ _ _ he, merge_pos_sym _ _ _ he]; rfl
      dsimp only [plaqSUN_4D]
      rw [heq _ (show isPosLink4D _ from ht), heq _ (show isPosLink4D _ from hp2),
        heq _ (show isPosLink4D _ from hp3), heq _ (show isPosLink4D _ from ht)]
    rw [hcongr, plaqSUN_4D_gauge_covariant, suNReTr_conj]
  · rfl

/-! ### 2. Dynamical 4D Wilson Lattice QCD OS Reflection Positivity (`|κ| < 1/8` and `|κ| ≤ 1/8`) -/

/-- **Unnormalized 4D Wilson Lattice QCD OS Positivity for Any Determinant Power `k : ℕ` (`|κ| < 1/8`):**
Covers single-flavor `k = 1`, two-flavor `k = 2`, and general `N_f = 2 m` (`k = 2 m`) Wilson fermions. -/
theorem qcd_os_numerator_nonneg_pow (N : ℕ) {β κ : ℝ} (hβ : 0 ≤ β) (hκ : |κ| < 1 / 8) (k : ℕ)
    {F : SUNConfig4D N (symL4 Lx Ly Lz T) → ℝ} (hF_cont : Continuous F) (hF_supp : SupportedInPosHalfSUN4D F) :
    0 ≤ ∫ U, wilsonBoltzmannSUN_4D N β U * ((wilsonDirac U κ).det.re ^ k) *
      F (reflectConfigSUN4D U) * F U ∂(suNConfigMeasure4D N (symL4 Lx Ly Lz T)) := by
  set μC := muCrossSUN4D N Lx Ly Lz T; set μP := muPosSUN4D N Lx Ly Lz T
  have hdet_cont : Continuous (fun U : SUNConfig4D N (symL4 Lx Ly Lz T) => (wilsonDirac U κ).det.re ^ k) :=
    (Complex.continuous_re.comp (continuous_wilsonDirac_det κ)).pow k
  have hobs_cont : Continuous (fun U : SUNConfig4D N (symL4 Lx Ly Lz T) =>
      wilsonBoltzmannSUN_4D N β U * ((wilsonDirac U κ).det.re ^ k) * F (reflectConfigSUN4D U) * F U) :=
    (((wilsonBoltzmannSUN_4D_continuous N β).mul hdet_cont).mul (hF_cont.comp reflectConfigSUN4D_continuous)).mul hF_cont
  have hraw_cont : Continuous (fun t : CrossConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T =>
      wilsonBoltzmannSUN_4D N β (mergeConfigSUN4D t.1 t.2.1 t.2.2) *
      ((wilsonDirac (mergeConfigSUN4D t.1 t.2.1 t.2.2) κ).det.re ^ k) *
      F (reflectConfigSUN4D (mergeConfigSUN4D t.1 t.2.1 t.2.2)) * F (mergeConfigSUN4D t.1 t.2.1 t.2.2)) :=
    hobs_cont.comp (mergeW_cont (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T))
  let inner : CrossConfigSUN4D N Lx Ly Lz T → ℝ := fun uC =>
    ∫ p : PosConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T,
      wilsonBoltzmannSUN_4D N β (mergeConfigSUN4D uC p.1 p.2) *
        ((wilsonDirac (mergeConfigSUN4D uC p.1 p.2) κ).det.re ^ k) *
        F (reflectConfigSUN4D (mergeConfigSUN4D uC p.1 p.2)) * F (mergeConfigSUN4D uC p.1 p.2) ∂(μP.prod μP)
  have hstep1 : (∫ U, wilsonBoltzmannSUN_4D N β U * ((wilsonDirac U κ).det.re ^ k) *
      F (reflectConfigSUN4D U) * F U ∂(suNConfigMeasure4D N (symL4 Lx Ly Lz T))) =
      ∫ g, ∫ h, inner (fun e => (g e)⁻¹ * h e) ∂μC ∂μC := by
    rw [← mp_integral_comp (mp_mergeW (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T)) hobs_cont,
      integral_prod _ (integrable_of_continuous_compact hraw_cont)]
    have hconst : ∀ g : CrossConfigSUN4D N Lx Ly Lz T, (∫ h, inner (fun e => (g e)⁻¹ * h e) ∂μC) = ∫ uC, inner uC ∂μC := fun g =>
      mp_integral_comp (mp_pi_coordwiseW (fun (e : CrossLink4D Lx Ly Lz T) u => (g e)⁻¹ * u)
        fun e => measurePreserving_mul_left (suNHaarMeasure N) (g e)⁻¹) (cont_paramW hraw_cont)
    simp_rw [hconst]; simp [inner, μC, μP]
  let fPos : PosConfigSUN4D N Lx Ly Lz T → ℝ := fun uP => F (mergeConfigSUN4D (fun _ => 1) uP (fun _ => 1))
  let K4 : PosConfigSUN4D N Lx Ly Lz T → PosConfigSUN4D N Lx Ly Lz T → ℝ := fun wM wP =>
    Real.exp (β * ∑ a : CrossPlaq4D Lx Ly Lz T × (Fin N × Fin N × Bool),
      suNEntryCoord N (wM (crossPlaqTopLink a.1)) a.2 * suNEntryCoord N (wP (crossPlaqTopLink a.1)) a.2)
  have hK4_eq : ∀ wM wP, (∏ p : CrossPlaq4D Lx Ly Lz T,
      Real.exp (β * suNReTr N (wM (crossPlaqTopLink p) * (wP (crossPlaqTopLink p))⁻¹))) = K4 wM wP := fun wM wP => by
    rw [← Real.exp_sum]; dsimp only [K4]; congr 1
    simp_rw [suNReTr_mul_inv_eq_coord_sum, ← Finset.mul_sum, Fintype.sum_prod_type]
  let DK : PosConfigSUN4D N Lx Ly Lz T → PosConfigSUN4D N Lx Ly Lz T → ℝ := fun wM wP =>
    (∑ q : Fin k → DetMinorIdx (BdryIdx Lx Ly Lz T N),
      star (∏ j : Fin k, osDetFeature wM κ (q j)) * (∏ j : Fin k, osDetFeature wP κ (q j))).re
  have hDK_cont : Continuous (fun p : PosConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T => DK p.1 p.2) :=
    Complex.continuous_re.comp (continuous_finsetSum _ fun q _ =>
      (continuous_star.comp (continuous_finsetProd _ fun j _ => (continuous_osDetFeature hκ (q j)).comp continuous_fst)).mul
      (continuous_finsetProd _ fun j _ => (continuous_osDetFeature hκ (q j)).comp continuous_snd))
  have hgp_cont : ∀ {X : Type} [TopologicalSpace X] {g : X → CrossConfigSUN4D N Lx Ly Lz T} {w : X → PosConfigSUN4D N Lx Ly Lz T},
      Continuous g → Continuous w → Continuous (fun x => gaugePosW (fun e => (g x e)⁻¹) (w x)) := fun hg hw =>
    continuous_pi fun e => ((((continuous_apply _).comp hg).inv).mul ((continuous_apply e).comp hw)).mul (((continuous_apply _).comp hg).inv.inv)
  let G4 : (CrossConfigSUN4D N Lx Ly Lz T × CrossConfigSUN4D N Lx Ly Lz T) ×
      (PosConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T) → ℝ := fun p =>
    (posWeightSUN4D β p.2.1 * fPos (gaugePosW (fun e => (p.1.1 e)⁻¹) p.2.1)) *
    (posWeightSUN4D β p.2.2 * fPos (gaugePosW (fun e => (p.1.2 e)⁻¹) p.2.2)) * (DK p.2.1 p.2.2 * K4 p.2.1 p.2.2)
  have hKc : Continuous (fun p : PosConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T => K4 p.1 p.2) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun a _ =>
      ((continuous_suNEntryCoord N a.2).comp ((continuous_apply (crossPlaqTopLink a.1)).comp continuous_fst)).mul
      ((continuous_suNEntryCoord N a.2).comp ((continuous_apply (crossPlaqTopLink a.1)).comp continuous_snd))))
  have hG4_cont : Continuous G4 :=
    ((((posWeightW_cont β).comp (continuous_fst.comp continuous_snd)).mul
       (hF_cont.comp (mergeW_pos_cont.comp (hgp_cont (continuous_fst.comp continuous_fst) (continuous_fst.comp continuous_snd))))).mul
     (((posWeightW_cont β).comp (continuous_snd.comp continuous_snd)).mul
       (hF_cont.comp (mergeW_pos_cont.comp (hgp_cont (continuous_snd.comp continuous_fst) (continuous_snd.comp continuous_snd)))))).mul
     ((hDK_cont.comp continuous_snd).mul (hKc.comp continuous_snd))
  have hG4_int : Integrable G4 ((μC.prod μC).prod (μP.prod μP)) := integrable_of_continuous_compact hG4_cont
  have hshift : ∀ g h : CrossConfigSUN4D N Lx Ly Lz T, inner (fun e => (g e)⁻¹ * h e) = ∫ w, G4 ((g, h), w) ∂(μP.prod μP) := fun g h => by
    have hmpG : ∀ m : CrossConfigSUN4D N Lx Ly Lz T, MeasurePreserving (gaugePosW m) μP μP := fun m =>
      mp_pi_coordwiseW (fun (e : PosLink4D Lx Ly Lz T) u => m (crossLinkOf (linkSrc4D e.1)) * u * (m (crossLinkOf (linkDst4D e.1)))⁻¹)
        fun _ => measurePreserving_left_right_mul_suN N _ _
    have hprod_mp := ((hmpG (fun e => (h e)⁻¹)).prod (hmpG (fun e => (g e)⁻¹))).comp (Measure.measurePreserving_swap (μ := μP) (ν := μP))
    have hraw_slice : Continuous (fun p : PosConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T =>
        wilsonBoltzmannSUN_4D N β (mergeConfigSUN4D (fun e => (g e)⁻¹ * h e) p.1 p.2) *
        ((wilsonDirac (mergeConfigSUN4D (fun e => (g e)⁻¹ * h e) p.1 p.2) κ).det.re ^ k) *
        F (reflectConfigSUN4D (mergeConfigSUN4D (fun e => (g e)⁻¹ * h e) p.1 p.2)) *
        F (mergeConfigSUN4D (fun e => (g e)⁻¹ * h e) p.1 p.2)) :=
      hobs_cont.comp (show Continuous ((fun t : CrossConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T =>
        mergeConfigSUN4D t.1 t.2.1 t.2.2) ∘ fun p => (fun e => (g e)⁻¹ * h e, p)) from
        mergeW_cont.comp (continuous_const.prodMk continuous_id))
    dsimp only [inner]; rw [← mp_integral_comp hprod_mp hraw_slice]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨wM, wP⟩ => ?_)
    set uM := gaugePosW (fun e => (g e)⁻¹) wM; set uP := gaugePosW (fun e => (h e)⁻¹) wP
    have hinv : ∀ (m : CrossConfigSUN4D N Lx Ly Lz T) (u : PosConfigSUN4D N Lx Ly Lz T),
        gaugePosW m (gaugePosW (fun e => (m e)⁻¹) u) = u := fun m u => by funext e; simp only [gaugePosW]; group
    have hdet_pow : (wilsonDirac (mergeConfigSUN4D (fun e => (g e)⁻¹ * h e) uP uM) κ).det.re ^ k = DK wM wP := by
      have hreal : (wilsonDirac (mergeConfigSUN4D (fun e => (g e)⁻¹ * h e) uP uM) κ).det =
          ((wilsonDirac (mergeConfigSUN4D (fun e => (g e)⁻¹ * h e) uP uM) κ).det.re : ℂ) :=
        Complex.ext rfl (wilsonDirac_det_im_eq_zero _ _)
      have hpow_re : (wilsonDirac (mergeConfigSUN4D (fun e => (g e)⁻¹ * h e) uP uM) κ).det.re ^ k =
          ((wilsonDirac (mergeConfigSUN4D (fun e => (g e)⁻¹ * h e) uP uM) κ).det ^ k).re := by
        conv_rhs => rw [hreal]
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hpow_re, wilsonDirac_det_gauge_shift_kernel g h wM wP hκ, complex_hermitian_sum_pow]
    change wilsonBoltzmannSUN_4D N β (mergeConfigSUN4D (fun e => (g e)⁻¹ * h e) uP uM) *
        ((wilsonDirac (mergeConfigSUN4D (fun e => (g e)⁻¹ * h e) uP uM) κ).det.re ^ k) *
        F (reflectConfigSUN4D (mergeConfigSUN4D (fun e => (g e)⁻¹ * h e) uP uM)) *
        F (mergeConfigSUN4D (fun e => (g e)⁻¹ * h e) uP uM) =
      (posWeightSUN4D β wM * fPos uM) * (posWeightSUN4D β wP * fPos uP) * (DK wM wP * K4 wM wP)
    rw [wilsonBoltzmannSUN_4D_split, hdet_pow, reflect_merge_sym,
      hF_supp (fun e => ((g e)⁻¹ * h e)⁻¹) (fun _ => 1) uM uP (fun _ => 1),
      hF_supp (fun e => (g e)⁻¹ * h e) (fun _ => 1) uP uM (fun _ => 1),
      show posWeightSUN4D β uM = posWeightSUN4D β wM from by simp only [uM, posWeightSUN4D, posAction_gauge_invW],
      show posWeightSUN4D β uP = posWeightSUN4D β wP from by simp only [uP, posWeightSUN4D, posAction_gauge_invW],
      show (∏ p : CrossPlaq4D Lx Ly Lz T, Real.exp (β * suNReTr N (uM (crossPlaqTopLink p) *
          ((g (crossPlaqRightLink p))⁻¹ * h (crossPlaqRightLink p)) * (uP (crossPlaqTopLink p))⁻¹ *
          ((g (crossPlaqLeftLink p))⁻¹ * h (crossPlaqLeftLink p))⁻¹))) = K4 wM wP from by
        rw [← hK4_eq]; exact Finset.prod_congr rfl fun p _ => by rw [crossPlaq_gauge_traceW]; simp only [uM, uP, hinv]]
    dsimp only [fPos]; ring
  let osAvg : PosConfigSUN4D N Lx Ly Lz T → ℝ := fun w => ∫ g, fPos (gaugePosW (fun e => (g e)⁻¹) w) ∂μC
  let Φ : (Fin k → DetMinorIdx (BdryIdx Lx Ly Lz T N)) → PosConfigSUN4D N Lx Ly Lz T → ℂ := fun q w =>
    ((posWeightSUN4D β w * osAvg w : ℝ) : ℂ) * ∏ j : Fin k, osDetFeature w κ (q j)
  have hnum : (∫ U, wilsonBoltzmannSUN_4D N β U * ((wilsonDirac U κ).det.re ^ k) *
      F (reflectConfigSUN4D U) * F U ∂(suNConfigMeasure4D N (symL4 Lx Ly Lz T))) =
      ∫ wM, ∫ wP, (∑ q : Fin k → DetMinorIdx (BdryIdx Lx Ly Lz T N), star (Φ q wM) * Φ q wP).re * K4 wM wP ∂μP ∂μP := by
    rw [hstep1]; simp_rw [hshift]
    rw [← integral_prod (fun gh => ∫ w, G4 (gh, w) ∂(μP.prod μP)) hG4_int.integral_prod_left,
      integral_integral_swap hG4_int, integral_prod _ hG4_int.integral_prod_right]
    refine integral_congr_ae (Filter.Eventually.of_forall fun wM => integral_congr_ae (Filter.Eventually.of_forall fun wP => ?_))
    dsimp only [G4, osAvg]
    rw [integral_mul_const,
      integral_prod_mul (μ := μC) (ν := μC) (fun g => posWeightSUN4D β wM * fPos (gaugePosW (fun e => (g e)⁻¹) wM))
        (fun h => posWeightSUN4D β wP * fPos (gaugePosW (fun e => (h e)⁻¹) wP)),
      integral_const_mul, integral_const_mul]
    have hpull : ((posWeightSUN4D β wM * osAvg wM) * (posWeightSUN4D β wP * osAvg wP)) * DK wM wP =
        (∑ q : Fin k → DetMinorIdx (BdryIdx Lx Ly Lz T N), star (Φ q wM) * Φ q wP).re := by
      dsimp only [DK, Φ]
      rw [Complex.re_sum, Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
      have hmul : ↑(posWeightSUN4D β wM * osAvg wM) * (starRingEnd ℂ) (∏ j : Fin k, osDetFeature wM κ (q j)) *
          (↑(posWeightSUN4D β wP * osAvg wP) * ∏ j : Fin k, osDetFeature wP κ (q j)) =
          ↑((posWeightSUN4D β wM * osAvg wM) * (posWeightSUN4D β wP * osAvg wP)) *
          ((starRingEnd ℂ) (∏ j : Fin k, osDetFeature wM κ (q j)) * ∏ j : Fin k, osDetFeature wP κ (q j)) := by
        push_cast; ring
      rw [hmul, Complex.re_ofReal_mul]
    calc _ = ((posWeightSUN4D β wM * osAvg wM) * (posWeightSUN4D β wP * osAvg wP) * DK wM wP) * K4 wM wP := by ring
      _ = _ := by rw [hpull]
  rw [hnum]
  have hosAvg_cont : Continuous osAvg :=
    cont_paramW (hF_cont.comp (mergeW_pos_cont.comp (hgp_cont continuous_snd continuous_fst)))
  have hΦ_cont : ∀ q : Fin k → DetMinorIdx (BdryIdx Lx Ly Lz T N), Continuous (Φ q) := fun q =>
    (Complex.continuous_ofReal.comp ((posWeightW_cont β).mul hosAvg_cont)).mul
      (continuous_finsetProd _ fun j _ => continuous_osDetFeature hκ (q j))
  exact exp_inner_pos_def_complex_sum hβ hΦ_cont
    (fun a => (continuous_suNEntryCoord N a.2).comp (continuous_apply (crossPlaqTopLink a.1)))
    (fun w a => abs_suNEntryCoord_le_one N (w (crossPlaqTopLink a.1)) a.2)

/-- **Extension to the Closed Osterwalder–Seiler Regime `|κ| ≤ 1/8` (Including Critical `κ = 1/8`):**
Holds for every determinant power `k : ℕ`, every `β ≥ 0`, and every continuous positive-time `F`. -/
theorem qcd_os_numerator_nonneg_pow_le_eighth (N : ℕ) {β κ : ℝ} (hβ : 0 ≤ β) (hκ : |κ| ≤ 1 / 8) (k : ℕ)
    {F : SUNConfig4D N (symL4 Lx Ly Lz T) → ℝ} (hF_cont : Continuous F) (hF_supp : SupportedInPosHalfSUN4D F) :
    0 ≤ ∫ U, wilsonBoltzmannSUN_4D N β U * ((wilsonDirac U κ).det.re ^ k) *
      F (reflectConfigSUN4D U) * F U ∂(suNConfigMeasure4D N (symL4 Lx Ly Lz T)) := by
  let κn : ℕ → ℝ := fun n => κ * (1 - 1 / ((n : ℝ) + 2))
  have hlt : ∀ n : ℕ, |κn n| < 1 / 8 := fun n => by
    have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hfac1 : 0 < 1 - 1 / ((n : ℝ) + 2) := by rw [sub_pos, div_lt_one hpos]; linarith
    have hfac2 : 1 - 1 / ((n : ℝ) + 2) < 1 := by linarith [one_div_pos.mpr hpos]
    rw [abs_mul, abs_of_pos hfac1]
    by_cases h0 : |κ| = 0
    · rw [h0, zero_mul]; norm_num
    · exact lt_of_lt_of_le (mul_lt_of_lt_one_right (lt_of_le_of_ne (abs_nonneg κ) (Ne.symm h0)) hfac2) hκ
  have htend : Filter.Tendsto κn Filter.atTop (nhds κ) := by
    have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)).congr fun n => by
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
    simpa [κn] using Filter.Tendsto.const_mul κ ((tendsto_const_nhds (x := (1 : ℝ))).sub h0)
  have hjoint_entry : ∀ i j, Continuous (fun p : ℝ × SUNConfig4D N (symL4 Lx Ly Lz T) => wilsonDirac p.2 p.1 i j) := fun i j => by
    have hH : Continuous (fun U : SUNConfig4D N (symL4 Lx Ly Lz T) => wilsonHopping U i j) := by
      have h1 := continuous_wilsonDirac_entry (N := N) (L := symL4 Lx Ly Lz T) (-1) i j
      have heq : ∀ U, wilsonHopping U i j = wilsonDirac U (-1) i j - (1 : Matrix _ _ ℂ) i j := fun U => by
        simp [wilsonDirac]
      simp_rw [heq]; exact h1.sub continuous_const
    simp only [wilsonDirac, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact continuous_const.sub ((Complex.continuous_ofReal.comp continuous_fst).mul (hH.comp continuous_snd))
  have hjoint_det : Continuous (fun p : ℝ × SUNConfig4D N (symL4 Lx Ly Lz T) => (wilsonDirac p.2 p.1).det) := by
    simp_rw [Matrix.det_apply]
    exact continuous_finsetSum _ fun σ _ => continuous_const.smul (continuous_finsetProd _ fun i _ => hjoint_entry (σ i) i)
  let G : ℝ × SUNConfig4D N (symL4 Lx Ly Lz T) → ℝ := fun p =>
    wilsonBoltzmannSUN_4D N β p.2 * ((wilsonDirac p.2 p.1).det.re ^ k) * F (reflectConfigSUN4D p.2) * F p.2
  have hG_cont : Continuous G :=
    ((((wilsonBoltzmannSUN_4D_continuous N β).comp continuous_snd).mul
      ((Complex.continuous_re.comp hjoint_det).pow k)).mul
      ((hF_cont.comp reflectConfigSUN4D_continuous).comp continuous_snd)).mul (hF_cont.comp continuous_snd)
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_univ : IsCompact ((Set.Icc (-(1 / 8 : ℝ)) (1 / 8)) ×ˢ Set.univ)).exists_bound_of_continuousOn hG_cont.continuousOn
  have hlim : Filter.Tendsto (fun n => ∫ U, G (κn n, U) ∂(suNConfigMeasure4D N (symL4 Lx Ly Lz T)))
      Filter.atTop (nhds (∫ U, G (κ, U) ∂(suNConfigMeasure4D N (symL4 Lx Ly Lz T)))) :=
    tendsto_integral_of_dominated_convergence (fun _ => B)
      (fun n => (hG_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (integrable_const B)
      (fun n => Filter.Eventually.of_forall fun U => hB (κn n, U) ⟨abs_le.mp (hlt n).le, Set.mem_univ U⟩)
      (Filter.Eventually.of_forall fun U => (hG_cont.comp (continuous_id.prodMk continuous_const)).continuousAt.tendsto.comp htend)
  exact ge_of_tendsto hlim (Filter.Eventually.of_forall fun n => qcd_os_numerator_nonneg_pow N hβ (hlt n) k hF_cont hF_supp)

/-- Dynamical 4D Wilson Lattice QCD Osterwalder–Schrader bilinear form `⟨Θ F, G⟩_{QCD}`. -/
def osExpectQCD_4D (N : ℕ) (β κ : ℝ) (NfPairs : ℕ) (F G : SUNConfig4D N (symL4 Lx Ly Lz T) → ℝ) : ℝ :=
  (∫ U, qcdBoltzmannWeight N β κ NfPairs U * F (reflectConfigSUN4D U) * G U ∂(suNConfigMeasure4D N (symL4 Lx Ly Lz T))) /
    qcdPartitionFn N (symL4 Lx Ly Lz T) β κ NfPairs

theorem osExpectQCD_4D_symm (N : ℕ) (β : ℝ) {κ : ℝ} (hκ : |κ| < 1 / 8) (NfPairs : ℕ)
    {F G : SUNConfig4D N (symL4 Lx Ly Lz T) → ℝ} (hF : Continuous F) (hG : Continuous G) :
    osExpectQCD_4D N β κ NfPairs F G = osExpectQCD_4D N β κ NfPairs G F := by
  unfold osExpectQCD_4D; congr 1
  have hc : Continuous (fun U : SUNConfig4D N (symL4 Lx Ly Lz T) =>
      qcdBoltzmannWeight N β κ NfPairs U * F (reflectConfigSUN4D U) * G U) :=
    ((continuous_qcdBoltzmannWeight N β κ NfPairs).mul (hF.comp reflectConfigSUN4D_continuous)).mul hG
  rw [← mp_integral_comp (measurePreserving_reflectConfigSUN4D (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T)) hc]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only; rw [reflectConfigSUN4D_invol]
  have hw : qcdBoltzmannWeight N β κ NfPairs (reflectConfigSUN4D U) = qcdBoltzmannWeight N β κ NfPairs U := by
    simp only [qcdBoltzmannWeight, wilsonBoltzmannSUN_4D_reflect, wilsonDirac_det_reflect U hκ]
  rw [hw]; ring

theorem osExpectQCD_4D_const_one (N : ℕ) (β : ℝ) {κ : ℝ} (hκ : |κ| < 1 / 8) (NfPairs : ℕ) :
    osExpectQCD_4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T) N β κ NfPairs (fun _ => 1) (fun _ => 1) = 1 := by
  unfold osExpectQCD_4D; simp only [mul_one]
  exact div_self (ne_of_gt (qcdPartitionFn_pos N (symL4 Lx Ly Lz T) β hκ NfPairs))

/-- **Flagship Theorem: Exact 4D Osterwalder–Schrader Reflection Positivity for Dynamical Wilson Lattice QCD:**
For every gauge rank `N : ℕ` (including `SU(3)` QCD), every `β ≥ 0`, every `|κ| < 1/8`, every
even flavor count `N_f = 2 * NfPairs`, and every continuous observable `F` supported strictly on
positive Euclidean times `t ≥ T + 1`: `0 ≤ osExpectQCD_4D N β κ NfPairs F F`. -/
theorem wilson_qcd_4d_os_reflection_positivity (N : ℕ) {β κ : ℝ} (hβ : 0 ≤ β) (hκ : |κ| < 1 / 8)
    (NfPairs : ℕ) {F : SUNConfig4D N (symL4 Lx Ly Lz T) → ℝ}
    (hF_cont : Continuous F) (hF_supp : SupportedInPosHalfSUN4D F) :
    0 ≤ osExpectQCD_4D N β κ NfPairs F F := by
  refine div_nonneg ?_ (qcdPartitionFn_pos N (symL4 Lx Ly Lz T) β hκ NfPairs).le
  have hrew : (fun U : SUNConfig4D N (symL4 Lx Ly Lz T) =>
      qcdBoltzmannWeight N β κ NfPairs U * F (reflectConfigSUN4D U) * F U) =
      (fun U => wilsonBoltzmannSUN_4D N β U * ((wilsonDirac U κ).det.re ^ (2 * NfPairs)) *
        F (reflectConfigSUN4D U) * F U) :=
    funext fun U => by simp only [qcdBoltzmannWeight, pow_mul]
  rw [hrew]
  exact qcd_os_numerator_nonneg_pow N hβ hκ (2 * NfPairs) hF_cont hF_supp

/-- **Single-Flavor (`N_f = 1`) 4D Osterwalder–Seiler Reflection Positivity for `|κ| ≤ 1/8`.** -/
theorem wilson_qcd_4d_os_reflection_positivity_single_flavor (N : ℕ) {β κ : ℝ} (hβ : 0 ≤ β) (hκ : |κ| ≤ 1 / 8)
    {F : SUNConfig4D N (symL4 Lx Ly Lz T) → ℝ} (hF_cont : Continuous F) (hF_supp : SupportedInPosHalfSUN4D F) :
    0 ≤ ∫ U, wilsonBoltzmannSUN_4D N β U * (wilsonDirac U κ).det.re *
      F (reflectConfigSUN4D U) * F U ∂(suNConfigMeasure4D N (symL4 Lx Ly Lz T)) := by
  simpa only [pow_one] using qcd_os_numerator_nonneg_pow_le_eighth N hβ hκ 1 hF_cont hF_supp

/-- **Two-Flavor / Even-Flavor (`N_f = 2 * NfPairs`) 4D Osterwalder–Seiler Reflection Positivity
Extending Continuously to the Critical Hopping `|κ| ≤ 1/8`.** -/
theorem wilson_qcd_4d_os_reflection_positivity_le_eighth (N : ℕ) {β κ : ℝ} (hβ : 0 ≤ β) (hκ : |κ| ≤ 1 / 8)
    (NfPairs : ℕ) {F : SUNConfig4D N (symL4 Lx Ly Lz T) → ℝ}
    (hF_cont : Continuous F) (hF_supp : SupportedInPosHalfSUN4D F) :
    0 ≤ ∫ U, qcdBoltzmannWeight N β κ NfPairs U *
      F (reflectConfigSUN4D U) * F U ∂(suNConfigMeasure4D N (symL4 Lx Ly Lz T)) := by
  have hrew : (fun U : SUNConfig4D N (symL4 Lx Ly Lz T) =>
      qcdBoltzmannWeight N β κ NfPairs U * F (reflectConfigSUN4D U) * F U) =
      (fun U => wilsonBoltzmannSUN_4D N β U * ((wilsonDirac U κ).det.re ^ (2 * NfPairs)) *
        F (reflectConfigSUN4D U) * F U) :=
    funext fun U => by simp only [qcdBoltzmannWeight, pow_mul]
  rw [hrew]
  exact qcd_os_numerator_nonneg_pow_le_eighth N hβ hκ (2 * NfPairs) hF_cont hF_supp

end OSReflectionPositivity

/-! ### 3. Master Theorem & Concrete `SU(3)` (`N = 3, N_f = 2, κ = 1/16`) Lattice QCD Benchmark -/

/-- **Master Theorem: 4D Lattice QCD with Dynamical Wilson Fermions.**
Packages all core theorems uniformly in gauge rank `N : ℕ`, 4D box size `(Lx, Ly, Lz, T)`,
inverse gauge coupling `β ≥ 0`, hopping parameter `0 < κ < 1/8`, and even flavor count
`N_f = 2 * NfPairs`. -/
theorem wilson_fermions_4d_lattice_qcd_master (N Lx Ly Lz T : ℕ) {β κ : ℝ}
    (hβ : 0 ≤ β) (hκ0 : 0 < κ) (hκ : κ < 1 / 8) (NfPairs : ℕ) :
    (∀ μ ν : Fin 4, γE μ * γE ν + γE ν * γE μ = if μ = ν then (2 : ℂ) • 1 else 0) ∧
    (∀ (U : SUNConfig4D N (symL4 Lx Ly Lz T)) (g : Site4D (symL4 Lx Ly Lz T) → CompactSU N),
      wilsonDirac (suNGaugeAct4D g U) κ = gaugeOp g * wilsonDirac U κ * (gaugeOp g)ᴴ ∧
      gamma5Op (symL4 Lx Ly Lz T) N * wilsonDirac U κ * gamma5Op (symL4 Lx Ly Lz T) N = (wilsonDirac U κ)ᴴ ∧
      (wilsonDirac U κ).det.im = 0 ∧
      0 < (wilsonDirac U κ).det.re ∧
      0 < ((wilsonDirac U κ)ᴴ * wilsonDirac U κ).det.re) ∧
    (∀ U : SUNConfig4D N (symL4 Lx Ly Lz T),
      ‖matOp (wilsonHopping U)‖ ≤ 8 ∧
      HasSum (fun n : ℕ => ((κ : ℂ) • matOp (wilsonHopping U)) ^ n) (matOp (wilsonDirac U κ)⁻¹) ∧
      ‖matOp (wilsonDirac U κ)⁻¹‖ ≤ 1 / (1 - 8 * |κ|)) ∧
    (∀ c : Fin 4 → Bool,
      freeWilsonDirac (1 / 8) (brillouinCorner c) = (((brillouinCornerWeight c : ℝ) / 2 : ℝ) : ℂ) • 1 ∧
      (c = (fun _ => false) → freeWilsonDirac (1 / 8) (brillouinCorner c) = 0) ∧
      (c ≠ (fun _ => false) → (1 / 2 : ℝ) ≤ (brillouinCornerWeight c : ℝ) / 2 ∧
        IsUnit (freeWilsonDirac (1 / 8) (brillouinCorner c)))) ∧
    (∀ (U_sp : SpatialConfigSUN3D N Lx Ly Lz) (v : SpatialHalfIdx Lx Ly Lz N → ℂ),
      (1 - 6 * |κ|) * (∑ i, ‖v i‖ ^ 2) ≤ (star v ⬝ᵥ spatialWilsonM U_sp κ *ᵥ v).re) ∧
    (∀ (F : SUNConfig4D N (symL4 Lx Ly Lz T) → ℝ),
      Continuous F → SupportedInPosHalfSUN4D F →
      0 ≤ osExpectQCD_4D N β κ NfPairs F F ∧
      0 ≤ ∫ U, qcdBoltzmannWeight N β (1 / 8) NfPairs U * F (reflectConfigSUN4D U) * F U
        ∂(suNConfigMeasure4D N (symL4 Lx Ly Lz T))) ∧
    (∀ (x y : Site4D (symL4 Lx Ly Lz T)) (Γ₁ Γ₂ : Matrix (Fin 4) (Fin 4) ℂ),
      Γ₁ᴴ * Γ₁ = 1 → Γ₂ᴴ * Γ₂ = 1 →
      0 ≤ qcdExpect N β κ NfPairs (fun U : SUNConfig4D N (symL4 Lx Ly Lz T) => (pionCorrelator U κ x y).re) ∧
      qcdExpect N β κ NfPairs (fun U : SUNConfig4D N (symL4 Lx Ly Lz T) => (pionCorrelator U κ x y).re) ≤
        ((4 * (N : ℝ)) / (1 - 8 * κ) ^ 2) * (8 * κ) ^ (2 * timeDist x y) ∧
      |qcdExpect N β κ NfPairs (fun U : SUNConfig4D N (symL4 Lx Ly Lz T) => (mesonCorrelator Γ₁ Γ₂ U κ x y).re)| ≤
        ((4 * (N : ℝ)) / (1 - 8 * κ) ^ 2) * (8 * κ) ^ (2 * timeDist x y) ∧
      0 < -2 * Real.log (8 * κ)) := by
  have habs : |κ| < 1 / 8 := by rwa [abs_of_pos hκ0]
  have h18 : |(1 / 8 : ℝ)| ≤ 1 / 8 := by norm_num
  refine ⟨γE_clifford, fun U g => ⟨wilsonDirac_gauge_covariant g U κ, wilsonDirac_gamma5_hermitian U κ,
    wilsonDirac_det_im_eq_zero U κ, wilsonDirac_det_re_pos U habs,
    by rw [wilsonDirac_two_flavor_det_eq, Complex.ofReal_re]; exact wilsonDirac_two_flavor_det_pos U habs⟩,
    fun U => ⟨wilsonHopping_opNorm_le_eight U, wilsonDirac_inv_hasSum U habs, wilsonDirac_inv_opNorm_le U habs⟩,
    wilson_doubler_removal_at_critical_kappa,
    fun U_sp v => (spatialWilson_luscher_positivity U_sp κ).1 v,
    fun F hFc hFs => ⟨wilson_qcd_4d_os_reflection_positivity N hβ habs NfPairs hFc hFs,
      wilson_qcd_4d_os_reflection_positivity_le_eighth N hβ h18 NfPairs hFc hFs⟩,
    fun x y Γ₁ Γ₂ hΓ₁ hΓ₂ => ?_⟩
  have hdec := qcd_meson_correlator_exponential_decay N (symL4 Lx Ly Lz T) β hκ0 hκ NfPairs x y
  exact ⟨hdec.2.1, hdec.2.2.1, hdec.2.2.2.2 hΓ₁ hΓ₂, hdec.1⟩

/-- **Concrete `SU(3)` (`N = 3, N_f = 2, κ = 1/16`) Dynamical Wilson Lattice QCD Benchmark:**
Verifies explicit numerical bounds for physical 3-color, 2-flavor Lattice QCD at `κ = 1/16`:
- `‖D_W(U, 1/16)⁻¹‖_op ≤ 2` uniformly in volume and `SU(3)` gauge field `U`;
- Lüscher spatial coercivity `≥ 5/8` at `κ = 1/16` and `≥ 1/4` at critical `κ = 1/8`;
- Strict `N_f = 2` partition function positivity and exact OS reflection positivity for all `β ≥ 0`;
- Dynamical pion and vector (`γ_0`) meson exponential decay `≤ 48 * (1/4)^{|t_x - t_y|}` with
  explicit positive mass gap `2 * log 2 > 0`. -/
theorem wilson_qcd_su3_nf2_benchmark (Lx Ly Lz T : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    (∀ U : SUNConfig4D 3 (symL4 Lx Ly Lz T),
      ‖matOp (wilsonHopping U)‖ ≤ 8 ∧
      ‖matOp (wilsonDirac U (1 / 16))⁻¹‖ ≤ 2 ∧
      0 < ((wilsonDirac U (1 / 16))ᴴ * wilsonDirac U (1 / 16)).det.re) ∧
    (∀ (U_sp : SpatialConfigSUN3D 3 Lx Ly Lz) (v : SpatialHalfIdx Lx Ly Lz 3 → ℂ),
      (5 / 8 : ℝ) * (∑ i, ‖v i‖ ^ 2) ≤ (star v ⬝ᵥ spatialWilsonM U_sp (1 / 16) *ᵥ v).re ∧
      (1 / 4 : ℝ) * (∑ i, ‖v i‖ ^ 2) ≤ (star v ⬝ᵥ spatialWilsonM U_sp (1 / 8) *ᵥ v).re) ∧
    (0 < qcdPartitionFn 3 (symL4 Lx Ly Lz T) β (1 / 16) 1) ∧
    (∀ (F : SUNConfig4D 3 (symL4 Lx Ly Lz T) → ℝ),
      Continuous F → SupportedInPosHalfSUN4D F →
      0 ≤ osExpectQCD_4D 3 β (1 / 16) 1 F F) ∧
    (∀ x y : Site4D (symL4 Lx Ly Lz T),
      0 ≤ qcdExpect 3 β (1 / 16) 1 (fun U : SUNConfig4D 3 (symL4 Lx Ly Lz T) => (pionCorrelator U (1 / 16) x y).re) ∧
      qcdExpect 3 β (1 / 16) 1 (fun U : SUNConfig4D 3 (symL4 Lx Ly Lz T) => (pionCorrelator U (1 / 16) x y).re) ≤
        48 * (1 / 4 : ℝ) ^ (timeDist x y) ∧
      |qcdExpect 3 β (1 / 16) 1 (fun U : SUNConfig4D 3 (symL4 Lx Ly Lz T) => (vectorCorrelator 0 U (1 / 16) x y).re)| ≤
        48 * (1 / 4 : ℝ) ^ (timeDist x y) ∧
      0 < 2 * Real.log 2) := by
  have hκ0 : (0 : ℝ) < 1 / 16 := by norm_num
  have hκ : (1 / 16 : ℝ) < 1 / 8 := by norm_num
  have habs : |(1 / 16 : ℝ)| < 1 / 8 := by norm_num
  have hm := wilson_fermions_4d_lattice_qcd_master 3 Lx Ly Lz T hβ hκ0 hκ 1
  have hpow : ∀ t : ℕ, ((4 * (3 : ℝ)) / (1 - 8 * (1 / 16 : ℝ)) ^ 2) * (8 * (1 / 16 : ℝ)) ^ (2 * t) =
      48 * (1 / 4 : ℝ) ^ t := fun t => by
    rw [pow_mul]; norm_num
  have hγ0_unit : (γE 0)ᴴ * γE 0 = 1 := by rw [γE_conjTranspose, γE_sq]
  refine ⟨fun U => ⟨(hm.2.2.1 U).1,
      by have h := (hm.2.2.1 U).2.2; norm_num at h; exact h,
      (hm.2.1 U (fun _ => 1)).2.2.2.2⟩,
    fun U_sp v => ⟨by have h := (spatialWilson_luscher_positivity U_sp (1 / 16)).1 v; norm_num at h; exact h,
      by have h := (spatialWilson_luscher_positivity U_sp (1 / 8)).1 v; norm_num at h; exact h⟩,
    qcdPartitionFn_pos 3 (symL4 Lx Ly Lz T) β habs 1,
    fun F hFc hFs => (hm.2.2.2.2.2.1 F hFc hFs).1,
    fun x y => ?_⟩
  have hxy := hm.2.2.2.2.2.2 x y (γE 0) (γE 0) hγ0_unit hγ0_unit
  refine ⟨hxy.1, by simpa only [Nat.cast_ofNat, hpow] using hxy.2.1,
    by simpa only [vectorCorrelator, Nat.cast_ofNat, hpow] using hxy.2.2.1, ?_⟩
  have hlog : -2 * Real.log (8 * (1 / 16 : ℝ)) = 2 * Real.log 2 := by
    rw [show (8 * (1 / 16 : ℝ)) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]; ring
  linarith [hxy.2.2.2]

end
end EverythingIsALie.LatticeGauge.WilsonFermions4D
