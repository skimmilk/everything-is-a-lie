/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.UnconditionalNPointOSDischarge

/-!
# Unconditional `n`-Point Wightman Functions, `n = 2` Agreement, and Vacuum Inner Product

Defines the unconditional interacting `n`-point Minkowski Wightman distributions
`phi4R2HDWightman hm hlam n : (Fin n → TestFnR2) → ℂ` for ALL `n : ℕ`, `m > 0`, `lam ≥ 0`, and proves:
1. `phi4R2HDWightman_two_eq`: exact `n = 2` agreement `phi4R2HDWightman hm hlam 2 ![f, g] = dirHDWightman2 hm hlam f g`
   for ALL `f, g : TestFnR2`.
2. `gevreyScaledBump_reflect1_eq`, `differentiableOn_star_comp_conjTube`, and
   `regStateTube_inner_vacuum`: Schwarz-conjugation holomorphy and the exact inner-product
   identity `⟪regStateTube d ε ζ, Ω⟫_ℂ = regTube d ε (revConjSpace ζ)` on `ForwardTube2D d`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology Classical
open MeasureTheory Filter Complex

noncomputable section

section WightmanPositivityBase

variable {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)

/-! ### 1. Definition of `phi4R2HDWightman` and Exact `n = 2` Agreement -/

/-- **Unconditional `n`-Point Interacting `φ⁴₂` Minkowski Wightman Distribution** on arbitrary
`TestFnR2` tuples for ALL `n : ℕ`, `m > 0`, `lam ≥ 0`. -/
def phi4R2HDWightman : (n : ℕ) → (Fin n → TestFnR2) → ℂ
  | 0 => fun _ => 1
  | k + 1 => dirHDTemperedWightman (unconditionalDirHDNPointOSLaplaceRep hm hlam k).data

/-- **Exact `n = 2` Agreement:** `phi4R2HDWightman hm hlam 2 ![f, g] = dirHDWightman2 hm hlam f g`
for ALL `f, g : TestFnR2`. -/
theorem phi4R2HDWightman_two_eq (f g : TestFnR2) :
    phi4R2HDWightman hm hlam 2 ![f, g] = dirHDWightman2 hm hlam f g := by
  let D₁ := (unconditionalDirHDNPointOSLaplaceRep hm hlam 1).data
  let D₂ := (dirHDTwoPointOSLaplaceRep hm hlam).data
  have htube_eq : ∀ ζ ∈ ForwardTube2D 1, dirHDTemperedTube D₁ ζ = dirHDTemperedTube D₂ ζ := by
    intro ζ hζ
    refine forwardTube_eqOn_of_euclid (dirHDTemperedTube_differentiableOn D₁)
      (dirHDTemperedTube_differentiableOn D₂) (fun τ hτ y => ?_) hζ
    have hmem : (fun j : Fin 1 => ((τ j : ℂ), (y j : ℂ))) ∈ ForwardTube2D 1 := fun j => by
      change |((y j : ℝ) : ℂ).im| < ((τ j : ℝ) : ℂ).re; simp [hτ j]
    have hlim1 := tendsto_euclid_bump_integral (isOpen_forwardTube2D 1)
      (dirHDTemperedTube_differentiableOn D₁).continuousOn τ y hmem
    have hlim2 := tendsto_euclid_bump_integral (isOpen_forwardTube2D 1)
      (dirHDTemperedTube_differentiableOn D₂).continuousOn τ y hmem
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / τ 0)
    have hev : ∀ᶠ n : ℕ in atTop,
        (let ε : ℝ := (1 : ℝ) / ((n : ℝ) + 1); have hε : 0 < ε := by positivity
         ∫ x : Fin 2 → ℝ × ℝ,
           (∏ i : Fin 2, (((gevreyScaledBump ε hε).fn.translate (cumEuclidPt τ y i)).toFun (x i) : ℂ)) *
             dirHDTemperedTube D₁ (euclidDiffC x)) =
        (let ε : ℝ := (1 : ℝ) / ((n : ℝ) + 1); have hε : 0 < ε := by positivity
         ∫ x : Fin 2 → ℝ × ℝ,
           (∏ i : Fin 2, (((gevreyScaledBump ε hε).fn.translate (cumEuclidPt τ y i)).toFun (x i) : ℂ)) *
             dirHDTemperedTube D₂ (euclidDiffC x)) := by
      refine eventually_atTop.mpr ⟨N₀, fun n hn => ?_⟩
      dsimp only
      let ε : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
      have hε : 0 < ε := by dsimp only [ε]; positivity
      let g_n (i : Fin 2) : TestFnR2 := (gevreyScaledBump ε hε).fn.translate (cumEuclidPt τ y i)
      have hord : ∀ x : Fin 2 → ℝ × ℝ, (∀ i, x i ∈ tsupport (g_n i).toFun) →
          ∀ j : Fin 1, (x j.castSucc).1 < (x j.succ).1 := fun x hx j => by
        have hj0 : j = 0 := Fin.eq_zero j; subst hj0
        have habs (i : Fin 2) : |(x i).1 - (cumEuclidPt τ y i).1| ≤ ε / 2 :=
          (closure_minimal (fun u hu => (gevreyScaledBump_abs_le_half hε hu).1)
            (isClosed_le (continuous_fst.sub continuous_const).abs continuous_const)) (hx i)
        have hcd := (cumEuclidPt_diff τ y 0).1
        have h2ε : 2 * ε < τ 0 := by
          have h1 : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have h2 : 2 / τ 0 < (n : ℝ) + 1 := by linarith
          have h3 := (div_lt_iff₀ (hτ 0)).mp h2
          dsimp only [ε]; rw [mul_one_div, div_lt_iff₀ (by positivity)]; linarith
        linarith [(abs_le.mp (habs (0 : Fin 1).succ)).1, (abs_le.mp (habs (0 : Fin 1).castSucc)).2]
      have hm1 := (unconditionalDirHDNPointOSLaplaceRep hm hlam 1).euclid_match g_n hord
      have hm2 := (dirHDTwoPointOSLaplaceRep hm hlam).euclid_match g_n hord
      exact hm1.symm.trans hm2
    exact tendsto_nhds_unique (hlim1.congr' hev) hlim2
  have hb1 := dirHDTemperedWightman_boundary_value D₁ ![f, g]
  have hb2 := dirHDTemperedWightman_boundary_value D₂ ![f, g]
  have hseq_eq (n : ℕ) :
      (∫ x : Fin 2 → ℝ × ℝ, (∏ i : Fin 2, ((![f, g] i).toFun (x i) : ℂ)) *
        dirHDTemperedTube D₁ (fun j : Fin 1 =>
          (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + I * (((x j.succ).1 - (x j.castSucc).1 : ℝ) : ℂ),
            (((x j.succ).2 - (x j.castSucc).2 : ℝ) : ℂ)))) =
      (∫ x : Fin 2 → ℝ × ℝ, (∏ i : Fin 2, ((![f, g] i).toFun (x i) : ℂ)) *
        dirHDTemperedTube D₂ (fun j : Fin 1 =>
          (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + I * (((x j.succ).1 - (x j.castSucc).1 : ℝ) : ℂ),
            (((x j.succ).2 - (x j.castSucc).2 : ℝ) : ℂ)))) := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only; congr 1
    exact htube_eq _ fun j => by
      change |(((x j.succ).2 - (x j.castSucc).2 : ℝ) : ℂ).im| <
        (((1 / ((n : ℝ) + 1) : ℝ) : ℂ) + I * (((x j.succ).1 - (x j.castSucc).1 : ℝ) : ℂ)).re
      simp only [Complex.ofReal_im, abs_zero, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]
      positivity
  have hW_eq : dirHDTemperedWightman D₁ ![f, g] = dirHDTemperedWightman D₂ ![f, g] :=
    tendsto_nhds_unique (hb1.congr hseq_eq) hb2
  change dirHDTemperedWightman D₁ ![f, g] = dirHDWightman2 hm hlam f g
  rw [hW_eq]
  exact dirHDTwoPointOSLaplaceRep_wightman_eq hm hlam f g

/-! ### 2. Schwarz Conjugation Holomorphy and `gevreyScaledBump` Time-Reflection Evenness -/

lemma gevreyScaledBump_reflect1_eq {ε : ℝ} (hε : 0 < ε) :
    (gevreyScaledBump ε hε).fn.reflect1 = (gevreyScaledBump ε hε).fn := by
  ext x
  change (ε ^ 2)⁻¹ * (gevreyBump1D (ε⁻¹ * (-x.1)) * gevreyBump1D (ε⁻¹ * x.2)) =
    (ε ^ 2)⁻¹ * (gevreyBump1D (ε⁻¹ * x.1) * gevreyBump1D (ε⁻¹ * x.2))
  have heven (t : ℝ) : gevreyBump1D (-t) = gevreyBump1D t := by
    simp only [gevreyBump1D, gevreyRaw1D, neg_sq]
  rw [mul_neg, heven]

lemma reflect1_translate (f : TestFnR2) (a : ℝ × ℝ) :
    (f.translate a).reflect1 = f.reflect1.translate (-a.1, a.2) := by
  ext x; simp only [TestFnR2.reflect1, TestFnR2.translate_toFun]; congr 1; ext <;> ring

/-- Coordinatewise complex conjugation on `Fin d → ℂ × ℂ`. -/
def conjTube {d : ℕ} (ζ : Fin d → ℂ × ℂ) : Fin d → ℂ × ℂ :=
  fun j => (starRingEnd ℂ (ζ j).1, starRingEnd ℂ (ζ j).2)

lemma conjTube_invol {d : ℕ} (ζ : Fin d → ℂ × ℂ) : conjTube (conjTube ζ) = ζ := by
  funext j; ext <;> simp [conjTube]

lemma conjTube_mem_forwardTube {d : ℕ} {ζ : Fin d → ℂ × ℂ} (hζ : ζ ∈ ForwardTube2D d) :
    conjTube ζ ∈ ForwardTube2D d := fun j => by
  have hj : |(ζ j).2.im| < (ζ j).1.re := hζ j
  change |(starRingEnd ℂ (ζ j).2).im| < (starRingEnd ℂ (ζ j).1).re
  simpa [Complex.conj_im, Complex.conj_re, abs_neg] using hj

/-- Reversed conjugate-with-space-flip map on `ForwardTube2D d` matching Euclidean OS reflection. -/
def revConjSpace {d : ℕ} (ζ : Fin d → ℂ × ℂ) : Fin d → ℂ × ℂ :=
  fun j => (starRingEnd ℂ (ζ (Fin.rev j)).1, -(starRingEnd ℂ (ζ (Fin.rev j)).2))

lemma revConjSpace_mem_forwardTube {d : ℕ} {ζ : Fin d → ℂ × ℂ} (hζ : ζ ∈ ForwardTube2D d) :
    revConjSpace ζ ∈ ForwardTube2D d := fun j => by
  have hj : |(ζ (Fin.rev j)).2.im| < (ζ (Fin.rev j)).1.re := hζ (Fin.rev j)
  change |(-(starRingEnd ℂ (ζ (Fin.rev j)).2)).im| < (starRingEnd ℂ (ζ (Fin.rev j)).1).re
  simpa [Complex.conj_im, Complex.conj_re] using hj

/-- Concatenation of left-reversed-conjugated `ζ₁`, middle cut `(z_cut, a_cut)`, and right `ζ₂`. -/
def concatTube {d₁ d₂ : ℕ} (ζ₁ : Fin d₁ → ℂ × ℂ) (z_cut : ℂ) (a_cut : ℝ) (ζ₂ : Fin d₂ → ℂ × ℂ) :
    Fin (d₁ + 1 + d₂) → ℂ × ℂ := fun j =>
  if h1 : j.1 < d₁ then
    (starRingEnd ℂ (ζ₁ (Fin.rev ⟨j.1, h1⟩)).1, -(starRingEnd ℂ (ζ₁ (Fin.rev ⟨j.1, h1⟩)).2))
  else if h2 : j.1 = d₁ then
    (z_cut, (a_cut : ℂ))
  else
    ζ₂ ⟨j.1 - (d₁ + 1), by omega⟩

lemma concatTube_mem_forwardTube {d₁ d₂ : ℕ} {ζ₁ : Fin d₁ → ℂ × ℂ} (hζ₁ : ζ₁ ∈ ForwardTube2D d₁)
    {z_cut : ℂ} (hz : 0 < z_cut.re) (a_cut : ℝ) {ζ₂ : Fin d₂ → ℂ × ℂ} (hζ₂ : ζ₂ ∈ ForwardTube2D d₂) :
    concatTube ζ₁ z_cut a_cut ζ₂ ∈ ForwardTube2D (d₁ + 1 + d₂) := fun j => by
  unfold concatTube
  split_ifs with h1 h2
  · have hj : |(ζ₁ (Fin.rev ⟨j.1, h1⟩)).2.im| < (ζ₁ (Fin.rev ⟨j.1, h1⟩)).1.re := hζ₁ (Fin.rev ⟨j.1, h1⟩)
    change |(-(starRingEnd ℂ (ζ₁ (Fin.rev ⟨j.1, h1⟩)).2)).im| < (starRingEnd ℂ (ζ₁ (Fin.rev ⟨j.1, h1⟩)).1).re
    simpa [Complex.conj_im, Complex.conj_re] using hj
  · change |((a_cut : ℝ) : ℂ).im| < z_cut.re; simpa using hz
  · exact hζ₂ ⟨j.1 - (d₁ + 1), by omega⟩

/-- Schwarz conjugation preserves `ℂ`-differentiability on `ForwardTube2D d`. -/
lemma differentiableOn_star_comp_conjTube {d : ℕ} {g : (Fin d → ℂ × ℂ) → ℂ}
    (hg : DifferentiableOn ℂ g (ForwardTube2D d)) :
    DifferentiableOn ℂ (fun η => starRingEnd ℂ (g (conjTube η))) (ForwardTube2D d) := by
  intro η₀ hη₀
  have hda : DifferentiableAt ℂ g (conjTube η₀) :=
    hg.differentiableAt ((isOpen_forwardTube2D d).mem_nhds (conjTube_mem_forwardTube hη₀))
  let L₀ := fderiv ℂ g (conjTube η₀)
  have hL₀ : HasFDerivAt g L₀ (conjTube η₀) := hda.hasFDerivAt
  let L_conj : (Fin d → ℂ × ℂ) →L[ℂ] ℂ :=
    { toLinearMap :=
        { toFun := fun v => starRingEnd ℂ (L₀ (conjTube v))
          map_add' := fun u v => by
            have hadd : conjTube (u + v) = conjTube u + conjTube v := by
              funext j; ext <;> simp [conjTube]
            rw [hadd, map_add, map_add]
          map_smul' := fun c v => by
            have hsmul : conjTube (c • v) = (starRingEnd ℂ c) • conjTube v := by
              funext j; ext <;> simp [conjTube]
            simp only [RingHom.id_apply, smul_eq_mul]
            rw [hsmul, map_smul, smul_eq_mul, map_mul, Complex.conj_conj] }
      cont := by
        have hct : Continuous (conjTube (d := d)) := continuous_pi fun j =>
          (Complex.continuous_conj.comp (continuous_fst.comp (continuous_apply j))).prodMk
          (Complex.continuous_conj.comp (continuous_snd.comp (continuous_apply j)))
        exact Complex.continuous_conj.comp (L₀.continuous.comp hct) }
  have hhd : HasFDerivAt (fun η => starRingEnd ℂ (g (conjTube η))) L_conj η₀ := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have h0 := hasFDerivAt_iff_isLittleO_nhds_zero.mp hL₀
    rw [Asymptotics.isLittleO_iff] at h0 ⊢
    intro c hc
    have hct0 : Tendsto (conjTube (d := d)) (𝓝 0) (𝓝 0) := by
      have hct : Continuous (conjTube (d := d)) := continuous_pi fun j =>
        (Complex.continuous_conj.comp (continuous_fst.comp (continuous_apply j))).prodMk
        (Complex.continuous_conj.comp (continuous_snd.comp (continuous_apply j)))
      have h0eq : conjTube (0 : Fin d → ℂ × ℂ) = 0 := by funext j; ext <;> simp [conjTube]
      simpa [h0eq] using (hct.continuousAt (x := 0)).tendsto
    filter_upwards [hct0.eventually (h0 hc)] with h hh
    have hadd : conjTube (η₀ + h) = conjTube η₀ + conjTube h := by funext j; ext <;> simp [conjTube]
    have hnorm : ‖conjTube h‖ = ‖h‖ := by
      have hle (v : Fin d → ℂ × ℂ) : ‖conjTube v‖ ≤ ‖v‖ :=
        pi_norm_le_iff_of_nonneg (norm_nonneg v) |>.mpr fun j => by
          rw [Prod.norm_def, max_le_iff]
          exact ⟨by simpa [conjTube] using (norm_fst_le (v j)).trans (norm_le_pi_norm v j),
                 by simpa [conjTube] using (norm_snd_le (v j)).trans (norm_le_pi_norm v j)⟩
      exact le_antisymm (hle h) (by simpa [conjTube_invol] using hle (conjTube h))
    rw [hadd, show starRingEnd ℂ (g (conjTube η₀ + conjTube h)) - starRingEnd ℂ (g (conjTube η₀)) - L_conj h =
        starRingEnd ℂ (g (conjTube η₀ + conjTube h) - g (conjTube η₀) - L₀ (conjTube h)) by
      simp [L_conj, map_sub], Complex.norm_conj]
    rwa [hnorm] at hh
  exact hhd.differentiableAt.differentiableWithinAt

lemma dirHDInfListSchwinger_perm {L₁ L₂ : List TestFnR2}
    (e : Fin L₁.length ≃ Fin L₂.length) (h : ∀ i, L₁.get i = L₂.get (e i)) :
    dirHDInfListSchwinger m hm lam hlam L₁ = dirHDInfListSchwinger m hm lam hlam L₂ := by
  unfold dirHDInfListSchwinger
  have hlen : L₁.length = L₂.length := Fintype.card_fin L₁.length ▸ Fintype.card_fin L₂.length ▸ Fintype.card_congr e
  let e' : Fin L₁.length ≃ Fin L₁.length := e.trans (finCongr hlen.symm)
  change phi4R2HDSchwinger m hm lam hlam L₁.length (fun i => L₁.get i) =
    phi4R2HDSchwinger m hm lam hlam L₂.length (fun i => L₂.get i)
  have h1 := phi4R2HDSchwinger_perm hm hlam e' (fun i : Fin L₁.length => L₂.get (finCongr hlen i))
  have hL1 : (fun i : Fin L₁.length => L₁.get i) = (fun i => L₂.get (finCongr hlen i)) ∘ e' := by
    funext i; simp only [Function.comp_apply, e', Equiv.trans_apply, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
    exact h i
  rw [hL1, h1]
  have hcast {n₁ n₂ : ℕ} (hn : n₁ = n₂) (f : Fin n₂ → TestFnR2) :
      phi4R2HDSchwinger m hm lam hlam n₁ (fun i => f (finCongr hn i)) =
        phi4R2HDSchwinger m hm lam hlam n₂ f := by subst hn; rfl
  exact hcast hlen fun i => L₂.get i

lemma dirHDInfListSchwinger_ofFn {n : ℕ} (f : Fin n → TestFnR2) :
    dirHDInfListSchwinger m hm lam hlam (List.ofFn f) = phi4R2HDSchwinger m hm lam hlam n f := by
  unfold dirHDInfListSchwinger
  have hcongr : ∀ {n₁ n₂ : ℕ} (h : n₁ = n₂) (a : Fin n₁ → TestFnR2) (b : Fin n₂ → TestFnR2),
      (∀ i : Fin n₁, a i = b (i.cast h)) →
      phi4R2HDSchwinger m hm lam hlam n₁ a = phi4R2HDSchwinger m hm lam hlam n₂ b := by
    intro n₁ n₂ h a b hab; subst h; congr 1; funext i; exact hab i
  exact hcongr List.length_ofFn _ _ fun i => by simp only [List.get_eq_getElem, List.getElem_ofFn]; rfl

/-- Exact inner product of `regStateTube` with the vacuum on `ForwardTube2D d`. -/
theorem regStateTube_inner_vacuum (d : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {ζ : Fin d → ℂ × ℂ} (hζ : ζ ∈ ForwardTube2D d) :
    ⟪regStateTube hm hlam d ε hε (tubeToLC ζ),
      dirHDOSVacuumC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam)⟫_ℂ =
    regTube hm hlam d ε hε (revConjSpace ζ) := by
  let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
  let F₁ (η : Fin d → ℂ × ℂ) : ℂ :=
    starRingEnd ℂ (⟪dirHDOSVacuumC m hm lam hlam hMB,
      regStateTube hm hlam d ε hε (tubeToLC (conjTube η))⟫_ℂ)
  let F₂ (η : Fin d → ℂ × ℂ) : ℂ :=
    regTube hm hlam d ε hε (fun j => ((η (Fin.rev j)).1, -(η (Fin.rev j)).2))
  have hF₁_diff : DifferentiableOn ℂ F₁ (ForwardTube2D d) :=
    differentiableOn_star_comp_conjTube (regTube_differentiableOn hm hlam d hε hε1)
  have hmap_diff : Differentiable ℂ (fun η : Fin d → ℂ × ℂ => fun j => ((η (Fin.rev j)).1, -(η (Fin.rev j)).2)) :=
    differentiable_pi.mpr fun j =>
      (differentiable_fst.comp (differentiable_apply (Fin.rev j))).prodMk
      (differentiable_snd.comp (differentiable_apply (Fin.rev j))).neg
  have hF₂_diff : DifferentiableOn ℂ F₂ (ForwardTube2D d) :=
    (regTube_differentiableOn hm hlam d hε hε1).comp hmap_diff.differentiableOn fun η hη j => by
      have hj : |(η (Fin.rev j)).2.im| < (η (Fin.rev j)).1.re := hη (Fin.rev j)
      change |(-((η (Fin.rev j)).2)).im| < (η (Fin.rev j)).1.re
      simpa using hj
  have hEq : Set.EqOn F₁ F₂ (ForwardTube2D d) := fun η hη => by
    refine forwardTube_eqOn_of_euclid hF₁_diff hF₂_diff (fun τ hτ y => ?_) hη
    have hconj_real : conjTube (fun j : Fin d => ((τ j : ℂ), (y j : ℂ))) = fun j => ((τ j : ℂ), (y j : ℂ)) := by
      funext j; ext <;> simp [conjTube]
    dsimp only [F₁, F₂]
    rw [hconj_real, inner_conj_symm, regStateTube_euclid hm hlam d hε hε1 τ hτ y,
      regStateVec, regStatePoly_eq_cumShift, regStateBase_zero]
    have hvac : dirHDOSVacuumC m hm lam hlam hMB = dirHDOSMkCLin hm hlam (Finsupp.single [] 1) := by
      rw [dirHDOSMkCLin_single, one_smul]; rfl
    rw [hvac, cumShift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, dirHDOSMkCLin_inner,
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    simp only [map_one, one_mul, List.map_nil, List.append_nil]
    have hneg_y : (fun j : Fin d => (((τ (Fin.rev j) : ℝ) : ℂ), -((y (Fin.rev j) : ℝ) : ℂ))) =
        fun j : Fin d => (((τ (Fin.rev j) : ℝ) : ℂ), (((-y (Fin.rev j) : ℝ)) : ℂ)) := by
      funext j; ext <;> simp
    rw [hneg_y, regTube_euclid hm hlam d hε hε1 (fun j => τ (Fin.rev j)) (fun j => hτ (Fin.rev j)) (fun j => -y (Fin.rev j))]
    congr 1
    let L₁ : List TestFnR2 := (cumShiftList τ (fun j => (hτ j).le) y (List.ofFn fun i : Fin (d + 1) =>
      (gevreyPosBump ε hε).translateTime ((i.1 : ℝ) * ε) (by positivity))).map fun f => f.fn.reflect1
    let p_end : ℝ × ℝ :=
      (ε / 2 + (d : ℝ) * ε + ∑ j : Fin d, τ j, ∑ j : Fin d, y j)
    let g_rhs (i : Fin (d + 1)) : TestFnR2 :=
      ((gevreyScaledBump ε hε).fn.translate
        ((i.1 : ℝ) * ε + ∑ j : Fin d, (if j.1 < i.1 then τ (Fin.rev j) else 0),
          ∑ j : Fin d, (if j.1 < i.1 then -y (Fin.rev j) else 0))).translate (-p_end.1, p_end.2)
    have hL₁_len : L₁.length = d + 1 := by simp [L₁, cumShiftList]
    have hperm : dirHDInfListSchwinger m hm lam hlam L₁ = phi4R2HDSchwinger m hm lam hlam (d + 1) g_rhs := by
      have h1 := dirHDInfListSchwinger_perm hm hlam (L₁ := L₁) (L₂ := List.ofFn g_rhs)
        ((finCongr hL₁_len).trans (Fin.revPerm.trans (finCongr (List.length_ofFn (f := g_rhs)).symm))) fun i => by
        let i' : Fin (d + 1) := finCongr hL₁_len i
        have hgetL : L₁.get i = ((gevreyScaledBump ε hε).fn.translate
            (ε / 2 + (i'.1 : ℝ) * ε + ∑ j : Fin d, (if j.1 < i'.1 then τ j else 0),
              ∑ j : Fin d, (if j.1 < i'.1 then y j else 0))).reflect1 := by
          have hge : L₁.get i = ((cumShiftList τ (fun j => (hτ j).le) y (List.ofFn fun j : Fin (d + 1) =>
              (gevreyPosBump ε hε).translateTime ((j.1 : ℝ) * ε) (by positivity)))[i.1]'(by simpa [L₁] using i.2)).fn.reflect1 := by
            simp [L₁, List.get_eq_getElem]
          rw [hge]
          ext z
          simp only [cumShiftList, List.getElem_ofFn, List.get_eq_getElem, PosTestFnR2.translateTime,
            PosTestFnR2.translateSpace, gevreyPosBump, TestFnR2.reflect1, TestFnR2.translate_toFun, i', finCongr_apply]
          congr 1; ext <;> (dsimp only [Fin.cast]; ring)
        rw [hgetL, reflect1_translate, gevreyScaledBump_reflect1_eq hε]
        have hgetR : (List.ofFn g_rhs).get (((finCongr hL₁_len).trans
            (Fin.revPerm.trans (finCongr (List.length_ofFn (f := g_rhs)).symm))) i) = g_rhs (Fin.rev i') := by
          simp only [List.get_eq_getElem, List.getElem_ofFn, Equiv.trans_apply, finCongr_apply, Fin.revPerm_apply]
          rfl
        rw [hgetR]
        have hsum_rev (v : Fin d → ℝ) :
            (∑ j : Fin d, if j.1 < (Fin.rev i').1 then v (Fin.rev j) else 0) - ∑ j : Fin d, v j =
              -(∑ j : Fin d, if j.1 < i'.1 then v j else 0) := by
          have h1 : (∑ j : Fin d, if j.1 < (Fin.rev i').1 then v (Fin.rev j) else 0) =
              ∑ j : Fin d, if i'.1 ≤ j.1 then v j else 0 := by
            rw [← Equiv.sum_comp Fin.revPerm]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp only [Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]
            have hiff : (d - (j.1 + 1) < d - i'.1) ↔ (i'.1 ≤ j.1) := by omega
            rw [show d + 1 - (i'.1 + 1) = d - i'.1 by omega]; simp only [hiff]
          rw [h1]
          have hsplit : (∑ j : Fin d, if j.1 < i'.1 then v j else 0) +
              (∑ j : Fin d, if i'.1 ≤ j.1 then v j else 0) = ∑ j : Fin d, v j := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            by_cases hlt : j.1 < i'.1
            · rw [if_pos hlt, if_neg (not_le.mpr hlt), add_zero]
            · rw [if_neg hlt, if_pos (not_lt.mp hlt), zero_add]
          linarith
        ext z; simp only [g_rhs, TestFnR2.translate_toFun, p_end, Fin.val_rev]
        have hd_cast : ((d + 1 - (i'.1 + 1) : ℕ) : ℝ) = (d : ℝ) - (i'.1 : ℝ) := by
          have hle : i'.1 ≤ d := Nat.lt_succ_iff.mp i'.2
          rw [show d + 1 - (i'.1 + 1) = d - i'.1 by omega, Nat.cast_sub hle]
        have ht1 := hsum_rev τ
        have ht2 := hsum_rev y
        have hneg_sum : (∑ j : Fin d, if j.1 < (Fin.rev i').1 then -y (Fin.rev j) else 0) =
            -(∑ j : Fin d, if j.1 < (Fin.rev i').1 then y (Fin.rev j) else 0) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        congr 1; ext
        · simp only [Fin.val_rev] at ht1; rw [hd_cast]; linarith
        · simp only [Fin.val_rev] at ht2 hneg_sum; rw [hneg_sum]; linarith
      rw [h1, dirHDInfListSchwinger_ofFn]
    rw [hperm]
    exact phi4R2HDSchwinger_translate hm hlam (-p_end.1, p_end.2) (d + 1) _
  have hres := hEq (conjTube_mem_forwardTube hζ)
  dsimp only [F₁, F₂] at hres
  rw [conjTube_invol, inner_conj_symm] at hres
  exact hres

end WightmanPositivityBase

end

end SymmetryPhysics.QFT2D.Phi42D
