/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Translators.Models.U1XTranslator.U1XBreakingAndMixing
import EverythingIsALie.Translators.Models.U1XTranslator.U1XKineticMixingAndCouplings
import EverythingIsALie.Translators.Models.OneLoopEWTranslator.ParamsOnAndFalsifiability
import EverythingIsALie.Likelihood.DataProvenanceAndLimits

/-!
# Published Experimental Bounds, Kinetic-Mixing `(ΔS, ΔT)`, and Output-Side `paramsOn` for `U(1)_X`

Encodes primary-cited collider, EWPO, and neutrino-trident limits (strictly `.modelInferred`),
derives the zero-kinetic-mixing (`ε = 0`) EWPO `ΔT` lower bound `M_{Z'} / (|q_H| g_X) > 8.0 TeV`,
formalizes leading-order Babu–Kolda–March-Russell (`arXiv:hep-ph/9710441`, eqs. (7), (15))
tree-level kinetic+mass mixing `(ΔS, ΔT)` from `weinbergRot_kinMix_conj_broken_eq`, proves heavy-`Z'`
decoupling `ΔS → 0, ΔT → 0` as `M_Φ → ∞` even at fixed `ε ≠ 0, g_X ≠ 0`, and proves output-side
`paramsOn` counts across broken (using the leading-order `(ξ, ε)` oblique map) and unbroken `U(1)_X`
models:
- **LEP-II `B − L`:** `M_{Z'} / g_{B-L} > 6.9 TeV` at 95% CL (Heeck, `arXiv:1408.6845` eq. (16);
  cf. `6.7 TeV` at 99% CL in `hep-ph/0604111` Table 1 and `6 TeV` in `hep-ph/0408098`). RMS
  electron-charge rescaling `√c_e` applies only to broken models with `c_e > 0` and is an
  approximation exact only when `|q_{e_L}| = |q_{e_R}|`.
- **PDG 2024 EWPO `ΔT`:** `T = 0.00 ± 0.06` (`U = 0`, `S` free; 95% CL `|ΔT| ≤ 0.12`).
- **LHC Run-2 & CCFR/CHARM-II Trident:** `M_{Z'} ≥ 5.1 TeV` (`arXiv:1903.06248`, `2103.02708`) and
  `M_{Z'} / g_X ≥ 530 GeV` for heavy `L_μ − L_τ` (`arXiv:1406.2332`).
- **Output-Side `paramsOn`:** under the leading-order `(ξ, ε)` oblique map `u1XBrokenMap6`, broken
  `q_H ≠ 0` has `paramsOn = 3` on `Obs 6` and broken `q_H = 0` has `paramsOn = 2` on `Obs 6`
  (higher-order full-mass-matrix corrections break the leading-order ratio `ΔS = 4 c_W² ΔT`, which
  would raise `q_H = 0` to `3`); broken `Obs 4` has `paramsOn = 4`; unbroken `[.higgs]` and
  `[.higgs, .higgs]` carry `paramsOn = 2` and `4` extra gauge/scalar dials respectively.
-/

open MeasureTheory Set Filter Topology
open EverythingIsALie.Data EverythingIsALie.Likelihood EverythingIsALie.Parameters
open EverythingIsALie.Occam EverythingIsALie.Translators.OneLoopEW

namespace EverythingIsALie.Translators.U1X
open SymmetryPhysics.Gauge.CertifiedAnomalyEnumerator
open SymmetryPhysics.Gauge.CertifiedReductive

/-! ## 1. Primary-Cited Experimental Bounds (Strictly `.modelInferred`) -/

/-- LEP-II 95% CL contact-interaction scale for pure `B − L` (`|q_{e_L}| = |q_{e_R}| = 1`):
`M_{Z'} / g_{B-L} > 6.9 TeV = 6900 GeV` (Heeck, *Phys. Lett. B* **739**, 256 (2014),
`arXiv:1408.6845` eq. (16); cf. earlier analyses `6.7 TeV` at 99% CL in Cacciapaglia et al.
`hep-ph/0604111` Table 1 and `6 TeV` in Carena et al. `hep-ph/0408098`). -/
def lepIIBmLScaleGeV : ℚ := 6900
def lepIIBmLLimit : OneSidedLimit where
  label := "LEP-II e+e- -> l+l- B-L contact scale M_Z'/g_(B-L) > 6.9 TeV"
  tag := .custom "zPrimeMassOverGBmLGeV"; dir := .lower; bound := lepIIBmLScaleGeV
  confidenceLevel := "95% CL"
  provenance := .modelInferred
    "Heavy Z' four-fermion contact-interaction fit (e+e- -> l+l-, universal |q_(e_L)| = |q_(e_R)| = 1)"
    "Heeck, Phys. Lett. B 739 (2014) 256 [arXiv:1408.6845], eq. (16) (cf. 6.7 TeV at 99% CL in hep-ph/0604111 Table 1; 6 TeV in hep-ph/0408098)"

/-- Rescaled LEP-II lower bound on `(M_{Z'} / g_X)²` in `GeV²` for broken massive-`Z'` models:
returns `some (c_e · 6900²)` ONLY when `hasBreaker = true` and `c_e > 0`, and `none` for all
unbroken models (massless extra gauge boson where `M_{Z'}/g_X` has no meaning) and for leptophilic
`L_μ − L_τ` (`c_e = 0`). Rescaling the pure `B − L` limit by the RMS electron charge
`√c_e = √((q_{e_L}² + q_{e_R}²) / 2)` is an approximation that is exact only when
`|q_{e_L}| = |q_{e_R}|` (as in pure `B − L`, where `q_{e_L} = q_{e_R} = -1`). -/
def lepIIScaledSqOption (hasBreaker : Bool) (ferms : List (ChiralMultiplet smBmLGroup)) : Option ℚ :=
  let cE := (extractFermionCouplings ferms).e.reducedWidth
  if hasBreaker && decide (0 < cE) then some (cE * lepIIBmLScaleGeV ^ 2) else none

/-- LHC Run-2 ATLAS/CMS dilepton resonance benchmark `M_{Z'} ≥ 5.1 TeV = 5100 GeV` at SM-like
universal coupling (ATLAS `arXiv:1903.06248`; CMS `arXiv:2103.02708`). Applies only to broken
models with nonzero tree-level quark production and dilepton decay (`c_u + c_d > 0` and `c_e > 0`). -/
def lhcRun2DileptonScaleGeV : ℚ := 5100
def lhcRun2DileptonLimit : OneSidedLimit where
  label := "LHC Run-2 ATLAS/CMS dilepton Z' benchmark M_Z' >= 5.1 TeV"
  tag := .custom "zPrimeDileptonMassGeV"; dir := .lower; bound := lhcRun2DileptonScaleGeV
  confidenceLevel := "95% CL"
  provenance := .modelInferred
    "Narrow-width Drell-Yan pp -> Z' -> l+l- resonance search at SM-like benchmark coupling"
    "ATLAS, Phys. Lett. B 796 (2019) 68 [arXiv:1903.06248]; CMS, JHEP 07 (2021) 208 [arXiv:2103.02708]"

/-- PDG 2024 EWPO 95% CL `|ΔT| ≤ 0.12` (`T = 0.00 ± 0.06` with `U = 0` and `S` free, Erler &
Freitas, *Phys. Rev. D* **110**, 030001 (2024)). -/
def pdg2024ObliqueTCeiling : ℚ := 12 / 100
def pdg2024ObliqueTLimit : OneSidedLimit where
  label := "PDG 2024 EWPO oblique |Delta T| <= 0.12 (U = 0, S free)"
  tag := .custom "obliqueT"; dir := .upper; bound := pdg2024ObliqueTCeiling
  confidenceLevel := "95% CL"
  provenance := .modelInferred
    "SM electroweak global precision fit (U = 0, S free, T = 0.00 +/- 0.06)"
    "PDG 2024 Sec. 10 (Erler & Freitas, Phys. Rev. D 110, 030001)"

/-- CCFR / CHARM-II 95% CL neutrino trident lower bound for heavy gauged `L_μ − L_τ`:
`M_{Z'} / g_X ≥ 0.53 TeV = 530 GeV` (Altmannshofer et al., *Phys. Rev. Lett.* **113**,
091801 (2014), `arXiv:1406.2332`). -/
def tridentLMuMinusLTauScaleGeV : ℚ := 530
def tridentLMuMinusLTauLimit : OneSidedLimit where
  label := "CCFR/CHARM-II neutrino trident bound M_Z'/g_X >= 530 GeV (heavy L_mu - L_tau)"
  tag := .custom "zPrimeTridentScaleGeV"; dir := .lower; bound := tridentLMuMinusLTauScaleGeV
  confidenceLevel := "95% CL"
  provenance := .modelInferred
    "Heavy Z' four-fermion approximation to neutrino trident production nu_mu N -> nu_mu N mu+ mu-"
    "Altmannshofer et al., Phys. Rev. Lett. 113, 091801 (2014) [arXiv:1406.2332]"

/-- All four encoded `U(1)_X` collider, EWPO, and trident limits carry `.modelInferred` provenance. -/
theorem u1x_all_bounds_modelInferred :
    lepIIBmLLimit.provenance.isModelInferred = true ∧
    lhcRun2DileptonLimit.provenance.isModelInferred = true ∧
    pdg2024ObliqueTLimit.provenance.isModelInferred = true ∧
    tridentLMuMinusLTauLimit.provenance.isModelInferred = true := by
  decide +kernel

/-! ## 2. Exact Zero-Kinetic-Mixing (`ε = 0`) EWPO `ΔT` Lower Bound `M_{Z'} / (|q_H| g_X) > 8.0 TeV` -/

/-- **Zero-Kinetic-Mixing (`ε = 0`) EWPO `ΔT` Lower-Bound Theorem:** for any broken `U(1)_X` model
with `q_H ≠ 0`, `g_X > 0`, `M_Φ > 0`, **zero kinetic mixing (`ε = 0`)**, and `M_{Z_0} = (1/2) g_Z v_H`
at PDG 2024 `α⁻¹ = alphaMZInvPDG` (`127.95`) and `v_H = ewVevGeV` (`246.22 GeV`), imposing the
PDG 2024 95% CL bound `ΔT_tree ≤ 0.12` forces `M_Φ / (|q_H| g_X) > 8000 GeV` (`8.0 TeV`) AND
`M_{Z'} / (|q_H| g_X) > 8000 GeV` (`8.0 TeV`) directly from `Δρ_tree · (M_Φ² - M_Z²) = (q_H g_X v_H)²`.
This bound requires `ε = 0`: nonzero kinetic mixing contributes an opposite-sign shift
`-s_W² ε² / (α (r - 1))` to `ΔT` (see `deltaTKinMix`) and can partially or completely cancel the
tree-level mass-mixing shift. -/
theorem ewpo_deltaT_zeroKinMix_forces_8TeV_scale {gZ gX qH mPhiSq eps : ℝ}
    (heps : eps = 0) (hgZ : 0 < gZ) (hgX : 0 < gX) (hqH : qH ≠ 0) (hmP : 0 < mPhiSq) :
    let vH : ℝ := (ewVevGeV : ℝ)
    let alphaInv : ℝ := (alphaMZInvPDG : ℝ)
    let mZ0Sq : ℝ := (1 / 4 : ℝ) * gZ ^ 2 * vH ^ 2
    let delta : ℝ := 2 * qH * gX / gZ
    eps = 0 ∧
    (deltaTTree alphaInv mZ0Sq mPhiSq delta ≤ (pdg2024ObliqueTCeiling : ℝ) →
      (8000 : ℝ) < Real.sqrt mPhiSq / (|qH| * gX) ∧
      (8000 : ℝ) < Real.sqrt (mZPrimeSqEig mZ0Sq mPhiSq delta) / (|qH| * gX)) := by
  refine ⟨heps, fun hT => ?_⟩
  set vH : ℝ := (ewVevGeV : ℝ); set alphaInv : ℝ := (alphaMZInvPDG : ℝ)
  set mZ0Sq : ℝ := (1 / 4 : ℝ) * gZ ^ 2 * vH ^ 2; set delta : ℝ := 2 * qH * gX / gZ
  have hvH : 0 < vH := by simp only [vH, ewVevGeV]; norm_num
  have ha : 0 < alphaInv := by simp only [alphaInv, alphaMZInvPDG]; norm_num
  have hm0 : 0 < mZ0Sq := by positivity
  have hd : delta ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hqH) hgX.ne') hgZ.ne'
  have hex := deltaRhoTree_pos_of_ne_zero hm0 hmP hd
  have hdiff_pos : 0 < mPhiSq - mZSqEig mZ0Sq mPhiSq delta := sub_pos.mpr hex.2.2.2.1
  have hnum_id : delta ^ 2 * mZ0Sq = (qH * gX * vH) ^ 2 := by
    simp only [delta, mZ0Sq]; field_simp [hgZ.ne']; ring
  have hrho_eq : deltaRhoTree mZ0Sq mPhiSq delta =
      (qH * gX * vH) ^ 2 / (mPhiSq - mZSqEig mZ0Sq mPhiSq delta) := by
    rw [eq_div_iff hdiff_pos.ne', ← hnum_id]; exact hex.2.2.2.2.2.2.1
  have hT_gt : alphaInv * (qH * gX * vH) ^ 2 / mPhiSq < deltaTTree alphaInv mZ0Sq mPhiSq delta := by
    rw [deltaTTree, hrho_eq, ← mul_div_assoc]
    exact div_lt_div_of_pos_left (mul_pos ha (sq_pos_of_ne_zero
      (mul_ne_zero (mul_ne_zero hqH hgX.ne') hvH.ne'))) hdiff_pos (by linarith [hex.1])
  have hT_lt : alphaInv * (qH * gX * vH) ^ 2 / mPhiSq < (pdg2024ObliqueTCeiling : ℝ) :=
    lt_of_lt_of_le hT_gt hT
  have hmP_gt : alphaInv * (qH * gX * vH) ^ 2 / (pdg2024ObliqueTCeiling : ℝ) < mPhiSq := by
    have hceil : (0 : ℝ) < (pdg2024ObliqueTCeiling : ℝ) := by unfold pdg2024ObliqueTCeiling; norm_num
    rw [div_lt_iff₀ hceil]; rw [div_lt_iff₀ hmP] at hT_lt; linarith
  have hnum_8000 : (8000 : ℝ) ^ 2 < alphaInv * vH ^ 2 / (pdg2024ObliqueTCeiling : ℝ) := by
    simp only [alphaInv, vH, alphaMZInvPDG, ewVevGeV, pdg2024ObliqueTCeiling]; norm_num
  have hqgx_pos : 0 < |qH| * gX := mul_pos (abs_pos.mpr hqH) hgX
  have hsq_eq : (|qH| * gX) ^ 2 = (qH * gX) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]
  have hmP_sq_gt : (8000 : ℝ) ^ 2 * (|qH| * gX) ^ 2 < mPhiSq := by
    have h1 := mul_lt_mul_of_pos_right hnum_8000 (sq_pos_of_pos hqgx_pos)
    have h2 : alphaInv * vH ^ 2 / (pdg2024ObliqueTCeiling : ℝ) * (|qH| * gX) ^ 2 =
        alphaInv * (qH * gX * vH) ^ 2 / (pdg2024ObliqueTCeiling : ℝ) := by rw [hsq_eq]; ring
    linarith
  have hsqrtP : (8000 : ℝ) * (|qH| * gX) < Real.sqrt mPhiSq := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 8000 * (|qH| * gX))]
    exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
  have hsqrtZP : Real.sqrt mPhiSq < Real.sqrt (mZPrimeSqEig mZ0Sq mPhiSq delta) :=
    Real.sqrt_lt_sqrt hmP.le hex.2.2.2.2.1
  exact ⟨(lt_div_iff₀ hqgx_pos).mpr hsqrtP, (lt_div_iff₀ hqgx_pos).mpr (lt_trans hsqrtP hsqrtZP)⟩

/-! ## 3. Leading-Order Tree-Level Kinetic+Mass Mixing `(ΔS, ΔT)` (`arXiv:hep-ph/9710441` eqs. (7), (15)) -/

/-- Leading small-mixing `Z - Z'` rotation angle `ξ = (δ - s_W ε) / (r - 1)` from the exact
kinetic-canonicalized mass matrix `weinbergRot_kinMix_conj_broken_eq`
(`M²_{Z_0 X̂} = -((δ - s_W ε) / √(1 - ε²)) M_{Z_0}²`, `r = M_Φ² / M_{Z_0}² > 1`). -/
noncomputable def zzPrimeMixAngle (r delta sW eps : ℝ) : ℝ := (delta - sW * eps) / (r - 1)

/-- Tree-level kinetic+mass mixing oblique parameter `ΔS` (Babu–Kolda–March-Russell,
`arXiv:hep-ph/9710441` eqs. (7), (15)):
`α ΔS(ξ, ε) = 4 ξ c_W² s_W ε = 4 c_W² s_W ε (δ - s_W ε) / (r - 1)`. -/
noncomputable def deltaSKinMix (alphaInv cW2 sW r delta eps : ℝ) : ℝ :=
  alphaInv * (4 * zzPrimeMixAngle r delta sW eps * cW2 * sW * eps)

/-- Tree-level kinetic+mass mixing oblique parameter `ΔT` (Babu–Kolda–March-Russell,
`arXiv:hep-ph/9710441` eqs. (7), (15)):
`α ΔT(ξ, ε) = ξ² (r - 1) + 2 ξ s_W ε = (δ² - s_W² ε²) / (r - 1)`. -/
noncomputable def deltaTKinMix (alphaInv sW r delta eps : ℝ) : ℝ :=
  alphaInv * (zzPrimeMixAngle r delta sW eps ^ 2 * (r - 1) +
    2 * zzPrimeMixAngle r delta sW eps * sW * eps)

/-- **Leading-Order `(ΔS, ΔT)` Algebraic Identities and Heavy-`Z'` Decoupling at Fixed `ε ≠ 0, g_X ≠ 0`:**
1. `α ΔS = 4 c_W² s_W ε (δ - s_W ε) / (r - 1)` and `α ΔT = (δ² - s_W² ε²) / (r - 1)` (`r ≠ 1`);
2. At `ε = 0`, `ΔS = 0` and `ΔT = α⁻¹ δ² / (r - 1)` (recovering leading `deltaTTree`);
3. At `q_H = 0` (`δ = 0`), `ΔS = 4 c_W² ΔT = -4 α⁻¹ c_W² s_W² ε² / (r - 1)` (quadratic in `ε`,
   negative for `r > 1, ε ≠ 0`);
4. **True heavy-`Z'` decoupling:** `ΔS → 0` AND `ΔT → 0` as `M_Φ → ∞` even at fixed nonzero `ε`
   and fixed nonzero `δ`! -/
theorem deltaSTKinMix_identities_and_decoupling (alphaInv cW2 sW mZ0Sq delta eps : ℝ) :
    (∀ r : ℝ, deltaSKinMix alphaInv cW2 sW r delta eps =
      alphaInv * (4 * cW2 * sW * eps * (delta - sW * eps) / (r - 1))) ∧
    (∀ r : ℝ, r ≠ 1 → deltaTKinMix alphaInv sW r delta eps =
      alphaInv * ((delta ^ 2 - (sW * eps) ^ 2) / (r - 1))) ∧
    (∀ r : ℝ, deltaSKinMix alphaInv cW2 sW r delta 0 = 0) ∧
    (∀ r : ℝ, r ≠ 1 → deltaTKinMix alphaInv sW r delta 0 = alphaInv * (delta ^ 2 / (r - 1))) ∧
    (∀ r : ℝ, r ≠ 1 → deltaSKinMix alphaInv cW2 sW r 0 eps =
      4 * cW2 * deltaTKinMix alphaInv sW r 0 eps) ∧
    (0 < mZ0Sq →
      Tendsto (fun mPhi : ℝ => deltaSKinMix alphaInv cW2 sW (mPhi ^ 2 / mZ0Sq) delta eps) atTop (𝓝 0) ∧
      Tendsto (fun mPhi : ℝ => deltaTKinMix alphaInv sW (mPhi ^ 2 / mZ0Sq) delta eps) atTop (𝓝 0)) := by
  have hS : ∀ r : ℝ, deltaSKinMix alphaInv cW2 sW r delta eps =
      alphaInv * (4 * cW2 * sW * eps * (delta - sW * eps) / (r - 1)) := fun r => by
    unfold deltaSKinMix zzPrimeMixAngle; ring
  have hT : ∀ r : ℝ, r ≠ 1 → deltaTKinMix alphaInv sW r delta eps =
      alphaInv * ((delta ^ 2 - (sW * eps) ^ 2) / (r - 1)) := fun r hr => by
    unfold deltaTKinMix zzPrimeMixAngle; field_simp [sub_ne_zero.mpr hr]; ring
  refine ⟨hS, hT, fun r => by simp [deltaSKinMix],
    fun r hr => by unfold deltaTKinMix zzPrimeMixAngle; field_simp [sub_ne_zero.mpr hr]; ring,
    fun r hr => by unfold deltaSKinMix deltaTKinMix zzPrimeMixAngle; field_simp [sub_ne_zero.mpr hr]; ring,
    fun hm0 => ?_⟩
  have hden : Tendsto (fun mPhi : ℝ => mPhi ^ 2 / mZ0Sq - 1) atTop atTop :=
    ((Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_div_const hm0).atTop_add tendsto_const_nhds
  constructor
  · have hlim : Tendsto (fun mPhi : ℝ =>
        (alphaInv * (4 * cW2 * sW * eps * (delta - sW * eps))) / (mPhi ^ 2 / mZ0Sq - 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    exact hlim.congr fun mPhi => by rw [hS]; ring
  · have hlim : Tendsto (fun mPhi : ℝ =>
        (alphaInv * (delta ^ 2 - (sW * eps) ^ 2)) / (mPhi ^ 2 / mZ0Sq - 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (Real.sqrt mZ0Sq)] with mPhi hmPhi
    have hgt : 1 < mPhi ^ 2 / mZ0Sq := by
      rw [one_lt_div hm0]
      have hpos := Real.sqrt_nonneg mZ0Sq
      nlinarith [Real.sq_sqrt hm0.le]
    rw [hT _ hgt.ne']; ring

/-- **Non-Vacuous Sanity Check for Kinetic-Mixing `(ΔS, ΔT)`:**
at `q_H = 0` (`δ = 0`), nonzero `ε = 0.01`, `r = 100`, both `ΔS < 0` and `ΔT < 0` with
`ΔS = 4 c_W² ΔT`; while at `δ = s_W ε ≠ 0`, kinetic mixing cancels mass mixing (`ΔT = 0`),
demonstrating why `ewpo_deltaT_zeroKinMix_forces_8TeV_scale` explicitly requires `ε = 0`. -/
theorem u1x_kinMix_oblique_sanity_check :
    let alphaInv : ℝ := (alphaMZInvPDG : ℝ)
    let cW2 : ℝ := (cos2ThetaWPDG : ℝ)
    let sW : ℝ := Real.sqrt (sin2ThetaWPDG : ℝ)
    deltaSKinMix alphaInv cW2 sW 100 0 (1 / 100) < 0 ∧
    deltaTKinMix alphaInv sW 100 0 (1 / 100) < 0 ∧
    deltaSKinMix alphaInv cW2 sW 100 0 (1 / 100) =
      4 * cW2 * deltaTKinMix alphaInv sW 100 0 (1 / 100) ∧
    deltaTKinMix alphaInv sW 100 (sW * (1 / 100)) (1 / 100) = 0 := by
  set alphaInv : ℝ := (alphaMZInvPDG : ℝ); set cW2 : ℝ := (cos2ThetaWPDG : ℝ)
  set sW : ℝ := Real.sqrt (sin2ThetaWPDG : ℝ)
  have ha : 0 < alphaInv := by simp only [alphaInv, alphaMZInvPDG]; norm_num
  have hc : 0 < cW2 := by simp only [cW2, cos2ThetaWPDG, sin2ThetaWPDG]; norm_num
  have hs : 0 < sW := Real.sqrt_pos.mpr (by unfold sin2ThetaWPDG; norm_num)
  have hid := deltaSTKinMix_identities_and_decoupling alphaInv cW2 sW 1 0 (1 / 100)
  have hr : (100 : ℝ) ≠ 1 := by norm_num
  refine ⟨?_, ?_, hid.2.2.2.2.1 100 hr, ?_⟩
  · rw [hid.1]; have : 0 < alphaInv * (4 * cW2 * sW ^ 2 * (1 / 100) ^ 2 / 99) := by positivity
    linarith
  · rw [hid.2.1 100 hr]; have : 0 < alphaInv * ((sW * (1 / 100)) ^ 2 / 99) := by positivity
    linarith
  · rw [(deltaSTKinMix_identities_and_decoupling alphaInv cW2 sW 1 (sW * (1 / 100)) (1 / 100)).2.1 100 hr]
    ring

/-! ## 4. Output-Side `Parameter.paramsOn`, Unbroken/Broken Dials, and Heavy-`Z'` Decoupling -/

/-- Reference PDG 2024 EW inputs `M_{Z_0}²`, `g_Z = 2 M_{Z_0} / v_H`, and `s_W = √(sin² θ_W)`. -/
def u1XRefMZ0Sq : ℚ := mzGeVPDG ^ 2
def u1XRefGZ : ℚ := 2 * mzGeVPDG / ewVevGeV
noncomputable def u1XRefSW : ℝ := Real.sqrt (sin2ThetaWPDG : ℝ)

/-- Physical continuous parameter domain for broken `[.higgs, .breaker]` `U(1)_X` models in the
heavy-`Z'` regime (`θ = ![g_X, M_Φ, ε, θ_H]` with `g_X > 0`, `M_Φ > M_{Z_0}`, `|ε| < 1`,
`θ_H ∈ (-π/2, π/2)`). -/
def u1XBrokenDomain : Set (Fin 4 → ℝ) :=
  {θ | 0 < θ 0 ∧ (mzGeVPDG : ℝ) < θ 1 ∧ |θ 2| < 1 ∧ -Real.pi / 2 < θ 3 ∧ θ 3 < Real.pi / 2}

/-- Leading-order forward map on `Obs 6` `(ΔS, ΔT, κ_V, κ_F, κ_g, κ_γ)` for any broken `U(1)_X`
model with Higgs charge `q_H` (`θ = ![g_X, M_Φ, ε, θ_H]`), using the leading-order (small `ξ, ε`)
Babu–Kolda–March-Russell (`arXiv:hep-ph/9710441` eqs. (7), (15)) tree-level `(ΔS, ΔT)` with kinetic
mixing `ε` included:
- `ΔS = deltaSKinMix α⁻¹ c_W² s_W (M_Φ² / M_{Z_0}²) (2 q_H g_X / g_Z) ε`,
- `ΔT = deltaTKinMix α⁻¹ s_W (M_Φ² / M_{Z_0}²) (2 q_H g_X / g_Z) ε`,
- `κ_V = κ_F = κ_g = κ_γ = cos θ_H`. -/
noncomputable def u1XBrokenMap6 (qH : ℝ) (θ : Fin 4 → ℝ) : Obs 6 :=
  let r : ℝ := (θ 1) ^ 2 / (u1XRefMZ0Sq : ℝ)
  let delta : ℝ := 2 * qH * θ 0 / (u1XRefGZ : ℝ)
  ![deltaSKinMix (alphaMZInvPDG : ℝ) (cos2ThetaWPDG : ℝ) u1XRefSW r delta (θ 2),
    deltaTKinMix (alphaMZInvPDG : ℝ) u1XRefSW r delta (θ 2),
    Real.cos (θ 3), Real.cos (θ 3), Real.cos (θ 3), Real.cos (θ 3)]

/-- Extended 4-observable new-physics forward map capturing all `+4` broken-`U(1)_X` gauge/scalar
dials `(g_X, M_Φ, ε, θ_H) ↦ ![M_Φ, g_X² / M_Φ², ε, cos θ_H]`. -/
noncomputable def u1XBrokenNPMap4 (θ : Fin 4 → ℝ) : Obs 4 :=
  ![θ 1, (θ 0) ^ 2 / (θ 1) ^ 2, θ 2, Real.cos (θ 3)]

/-- Unbroken single-Higgs `[.higgs]` extra-gauge parameter domain `(g_X, ε)` (`g_X > 0, |ε| < 1`). -/
def u1XUnbrokenGaugeDomain : Set (Fin 2 → ℝ) := {θ | 0 < θ 0 ∧ |θ 1| < 1}
def u1XUnbrokenGaugeMap2 (θ : Fin 2 → ℝ) : Obs 2 := ![θ 0, θ 1]

/-- Unbroken two-Higgs `[.higgs, .higgs]` extra gauge + 2HDM scalar domain `(g_X, ε, β, α)` and
4-observable map `(g_X, ε, κ_V, κ_d)`. -/
def u1XUnbroken2HDMDomain : Set (Fin 4 → ℝ) :=
  {θ | 0 < θ 0 ∧ |θ 1| < 1 ∧ (![θ 2, θ 3] : Fin 2 → ℝ) ∈ twoHDMDomain}
noncomputable def u1XUnbroken2HDMNPMap4 (θ : Fin 4 → ℝ) : Obs 4 :=
  ![θ 0, θ 1, thdmKappaW (θ 2) (θ 3), thdmTypeIIKappaD (θ 2) (θ 3)]

/-- **Leading-Order `Obs 6` Output-Side `paramsOn` Theorem for Broken `q_H ≠ 0` Models (`paramsOn = 3`):**
under the leading-order `(ξ, ε)` oblique map `u1XBrokenMap6`, `(ΔS, ΔT)` sweeps an open 2D set in
`ℝ²` via the algebraic inversion `w = √(v - 2 u)`, `s_W ε = ±u / w`, `δ = ±(v - u) / w`, plus
`cos θ_H ∈ (0, 1)`. -/
theorem u1XBrokenMap6_qhNeZero_paramsOn {qH : ℝ} (hqH : qH ≠ 0) :
    paramsOn (u1XBrokenMap6 qH) u1XBrokenDomain = 3 ∧
    predictionsOn (u1XBrokenMap6 qH) u1XBrokenDomain = 3 := by
  let g : (Fin 3 → ℝ) → Obs 6 := fun u => ![u 0, u 1, u 2, u 2, u 2, u 2]
  have hg : Differentiable ℝ g := by
    rw [differentiable_pi]; intro i; fin_cases i <;> exact differentiable_apply _
  have hfac : u1XBrokenMap6 qH = g ∘ fun θ => ![u1XBrokenMap6 qH θ 0, u1XBrokenMap6 qH θ 1,
      Real.cos (θ 3)] := by funext θ i; fin_cases i <;> rfl
  have hup : paramsOn (u1XBrokenMap6 qH) u1XBrokenDomain ≤ 3 := by
    rw [hfac]; exact paramsOn_le_of_factorOn g hg.differentiableOn _ (mapsTo_univ _ _)
  let π : Obs 6 → Obs 3 := fun y => ![y 0, y 1, y 2]
  have hπ : Differentiable ℝ π := by
    rw [differentiable_pi]; intro i; fin_cases i <;> exact differentiable_apply _
  set mZ0 : ℝ := (mzGeVPDG : ℝ); set mZ0Sq : ℝ := (u1XRefMZ0Sq : ℝ)
  set alphaInv : ℝ := (alphaMZInvPDG : ℝ); set cW2 : ℝ := (cos2ThetaWPDG : ℝ)
  set gZ : ℝ := (u1XRefGZ : ℝ); set sW : ℝ := u1XRefSW
  set r0 : ℝ := (1000 : ℝ) ^ 2 / mZ0Sq
  have hm0 : 0 < mZ0Sq := by simp only [mZ0Sq, u1XRefMZ0Sq, mzGeVPDG]; positivity
  have hmP_gt : mZ0 < 1000 := by simp only [mZ0, mzGeVPDG]; norm_num
  have hr0_gt : 1 < r0 := by
    simp only [r0, mZ0Sq, u1XRefMZ0Sq, mzGeVPDG]; rw [one_lt_div (by positivity)]; norm_num
  have hR_pos : 0 < r0 - 1 := sub_pos.mpr hr0_gt
  have ha : 0 < alphaInv := by simp only [alphaInv, alphaMZInvPDG]; norm_num
  have hc : 0 < cW2 := by simp only [cW2, cos2ThetaWPDG, sin2ThetaWPDG]; norm_num
  have hgZ : 0 < gZ := by simp only [gZ, u1XRefGZ, mzGeVPDG, ewVevGeV]; norm_num
  have hsW_sq : sW ^ 2 = (sin2ThetaWPDG : ℝ) := Real.sq_sqrt (by unfold sin2ThetaWPDG; norm_num)
  have hsW_pos : 0 < sW := Real.sqrt_pos.mpr (by unfold sin2ThetaWPDG; norm_num)
  have hsW_gt : (1 / 4 : ℝ) < sW := by
    have : (1 / 4 : ℝ) ^ 2 < sW ^ 2 := by rw [hsW_sq]; unfold sin2ThetaWPDG; norm_num
    nlinarith
  set A : ℝ := alphaInv * (4 * cW2) / (r0 - 1); set B : ℝ := alphaInv / (r0 - 1)
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  let U : Set (Obs 3) := {z | |z 0 / A| < 1 / 8 ∧ 1 / 2 < z 1 / B ∧ z 1 / B < 2 ∧ 0 < z 2 ∧ z 2 < 1}
  have hOpenU : IsOpen U :=
    (isOpen_lt (by fun_prop : Continuous fun z : Obs 3 => |z 0 / A|) continuous_const).inter
      ((isOpen_lt continuous_const (by fun_prop : Continuous fun z : Obs 3 => z 1 / B)).inter
        ((isOpen_lt (by fun_prop : Continuous fun z : Obs 3 => z 1 / B) continuous_const).inter
          ((isOpen_lt continuous_const (continuous_apply 2)).inter
            (isOpen_lt (continuous_apply 2) continuous_const))))
  have hsub : U ⊆ π '' (u1XBrokenMap6 qH '' u1XBrokenDomain) := fun z ⟨hu, hv0, hv1, hz20, hz21⟩ => by
    set u : ℝ := z 0 / A; set v : ℝ := z 1 / B
    have hu_lo : -(1 / 8 : ℝ) < u := (abs_lt.mp hu).1
    have hu_hi : u < 1 / 8 := (abs_lt.mp hu).2
    have hD_gt : (1 / 4 : ℝ) < v - 2 * u := by linarith
    have hD_pos : 0 < v - 2 * u := by linarith
    set w : ℝ := Real.sqrt (v - 2 * u)
    have hw_gt : (1 / 2 : ℝ) < w := by
      rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by norm_num]
      exact Real.sqrt_lt_sqrt (by norm_num) hD_gt
    have hw_pos : 0 < w := by linarith
    have hw_sq : w ^ 2 = v - 2 * u := Real.sq_sqrt hD_pos.le
    set sgn : ℝ := if 0 < qH then 1 else -1
    have hsgn_sq : sgn ^ 2 = 1 := by by_cases h : 0 < qH <;> simp [sgn, h]
    have hsgn_abs : |sgn| = 1 := by by_cases h : 0 < qH <;> simp [sgn, h]
    set x : ℝ := sgn * (u / w); set y : ℝ := sgn * ((v - u) / w)
    set eps : ℝ := x / sW; set gX : ℝ := y * gZ / (2 * qH); set th : ℝ := Real.arccos (z 2)
    have heps_lt : |eps| < 1 := by
      rw [show |eps| = |x| / sW by simp only [eps, abs_div, abs_of_pos hsW_pos], div_lt_one hsW_pos]
      have hx : |x| = |u| / w := by simp only [x, abs_mul, hsgn_abs, one_mul, abs_div, abs_of_pos hw_pos]
      rw [hx]; have h1 : |u| / w < (1 / 8 : ℝ) / (1 / 2) := by
        rw [div_lt_div_iff₀ hw_pos (by norm_num)]; nlinarith
      linarith
    have hgX_pos : 0 < gX := by
      have hvu : 0 < (v - u) / w := div_pos (by linarith) hw_pos
      rcases lt_or_gt_of_ne hqH with hneg | hpos
      · have hsgn_neg : sgn = -1 := by simp [sgn, not_lt.mpr hneg.le]
        have hy_neg : y < 0 := by simp only [y, hsgn_neg]; linarith
        exact div_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hy_neg hgZ) (by linarith)
      · have hsgn_pos : sgn = 1 := by simp [sgn, hpos]
        have hy_pos : 0 < y := by simp only [y, hsgn_pos, one_mul]; exact hvu
        exact div_pos (mul_pos hy_pos hgZ) (by linarith)
    have hth_pos : 0 < th := Real.arccos_pos.mpr hz21
    have hth_lt : th < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hz20
    set θ : Fin 4 → ℝ := ![gX, 1000, eps, th]
    have hθ_mem : θ ∈ u1XBrokenDomain :=
      ⟨hgX_pos, hmP_gt, heps_lt, show -Real.pi / 2 < th by linarith [Real.pi_pos], hth_lt⟩
    have hdelta_eq : 2 * qH * gX / gZ = y := by simp only [gX]; field_simp [hgZ.ne', hqH]
    have hsWeps : sW * eps = x := mul_div_cancel₀ _ hsW_pos.ne'
    have hxy_S : x * (y - x) = u := by
      have hsub_eq : y - x = sgn * w := by
        simp only [x, y]; field_simp [hw_pos.ne']; rw [hw_sq]; ring
      rw [hsub_eq]; simp only [x]
      calc sgn * (u / w) * (sgn * w) = sgn ^ 2 * u * (w / w) := by ring
        _ = u := by rw [hsgn_sq, div_self hw_pos.ne']; ring
    have hxy_T : y ^ 2 - x ^ 2 = v := by
      simp only [x, y]
      have h1 : (sgn * ((v - u) / w)) ^ 2 - (sgn * (u / w)) ^ 2 =
          sgn ^ 2 * ((v - u) ^ 2 - u ^ 2) / w ^ 2 := by ring
      have h2 : (v - u) ^ 2 - u ^ 2 = v * (v - 2 * u) := by ring
      rw [h1, hsgn_sq, hw_sq, one_mul, h2]; exact mul_div_cancel_right₀ v hD_pos.ne'
    refine ⟨u1XBrokenMap6 qH θ, ⟨θ, hθ_mem, rfl⟩, ?_⟩
    funext j; fin_cases j
    · change deltaSKinMix alphaInv cW2 sW r0 (2 * qH * gX / gZ) eps = z 0
      rw [(deltaSTKinMix_identities_and_decoupling alphaInv cW2 sW 1 _ eps).1, hdelta_eq]
      have : alphaInv * (4 * cW2 * sW * eps * (y - sW * eps) / (r0 - 1)) =
          A * ((sW * eps) * (y - sW * eps)) := by simp only [A]; ring
      rw [this, hsWeps, hxy_S]; exact mul_div_cancel₀ _ hA.ne'
    · change deltaTKinMix alphaInv sW r0 (2 * qH * gX / gZ) eps = z 1
      rw [(deltaSTKinMix_identities_and_decoupling alphaInv cW2 sW 1 _ eps).2.1 r0 hr0_gt.ne',
        hdelta_eq, hsWeps]
      have : alphaInv * ((y ^ 2 - x ^ 2) / (r0 - 1)) = B * (y ^ 2 - x ^ 2) := by simp only [B]; ring
      rw [this, hxy_T]; exact mul_div_cancel₀ _ hB.ne'
    · exact Real.cos_arccos (by linarith) (by linarith)
  have hmem : π '' (u1XBrokenMap6 qH '' u1XBrokenDomain) ∈ 𝓝 (![0, B, 1 / 2] : Obs 3) :=
    Filter.mem_of_superset (hOpenU.mem_nhds (by simp [U, div_self hB.ne']; norm_num)) hsub
  have hlow : 3 ≤ paramsOn (u1XBrokenMap6 qH) u1XBrokenDomain :=
    (paramDim_eq_of_mem_nhds hmem).symm.trans_le (paramDim_image_le _ hπ)
  have hp : paramsOn (u1XBrokenMap6 qH) u1XBrokenDomain = 3 := by omega
  exact ⟨hp, by unfold predictionsOn; omega⟩

/-- **Leading-Order `Obs 6` Output-Side `paramsOn` Theorem for Broken `q_H = 0` Models (`paramsOn = 2`):**
under the leading-order `(ξ, ε)` oblique map `u1XBrokenMap6`,
`(ΔS, ΔT) = (-4 c_W² s_W² ε² / (α (r - 1)), -s_W² ε² / (α (r - 1)))` sweeps the 1D ray
`ΔS = 4 c_W² ΔT ≤ 0`, plus `cos θ_H ∈ (0, 1)`, giving `paramsOn = 2` at leading order (higher-order
full-mass-matrix corrections break the `4 c_W²` ratio as a function of `ε` and `M_Φ`, raising the
full-matrix count to `3`). -/
theorem u1XBrokenMap6_qhZero_paramsOn :
    paramsOn (u1XBrokenMap6 0) u1XBrokenDomain = 2 ∧
    predictionsOn (u1XBrokenMap6 0) u1XBrokenDomain = 4 := by
  set mZ0Sq : ℝ := (u1XRefMZ0Sq : ℝ); set alphaInv : ℝ := (alphaMZInvPDG : ℝ)
  set cW2 : ℝ := (cos2ThetaWPDG : ℝ); set sW : ℝ := u1XRefSW
  have hm0 : 0 < mZ0Sq := by simp only [mZ0Sq, u1XRefMZ0Sq, mzGeVPDG]; positivity
  have ha : 0 < alphaInv := by simp only [alphaInv, alphaMZInvPDG]; norm_num
  have hsW_pos : 0 < sW := Real.sqrt_pos.mpr (by unfold sin2ThetaWPDG; norm_num)
  let g : (Fin 2 → ℝ) → Obs 6 := fun u => ![4 * cW2 * u 0, u 0, u 1, u 1, u 1, u 1]
  have hg : Differentiable ℝ g := by
    rw [differentiable_pi]; intro i; fin_cases i <;> first
      | exact (differentiable_const _).mul (differentiable_apply _) | exact differentiable_apply _
  have hfacOn : ∀ θ ∈ u1XBrokenDomain,
      u1XBrokenMap6 0 θ = g ![u1XBrokenMap6 0 θ 1, Real.cos (θ 3)] := fun θ hθ => by
    have hmZ0_pos : (0 : ℝ) < (mzGeVPDG : ℝ) := by unfold mzGeVPDG; norm_num
    have hr_gt : 1 < (θ 1) ^ 2 / mZ0Sq := by
      rw [one_lt_div hm0]; simp only [mZ0Sq, u1XRefMZ0Sq]; push_cast; nlinarith [hθ.2.1]
    funext i; fin_cases i
    · simp only [u1XBrokenMap6, g, Matrix.cons_val_zero, mul_zero, zero_mul, zero_div]
      exact (deltaSTKinMix_identities_and_decoupling alphaInv cW2 sW 1 0 (θ 2)).2.2.2.2.1 _ hr_gt.ne'
    all_goals rfl
  have hup : paramsOn (u1XBrokenMap6 0) u1XBrokenDomain ≤ 2 := by
    change paramDim (u1XBrokenMap6 0 '' u1XBrokenDomain) ≤ 2
    rw [Set.image_congr hfacOn]; exact paramsOn_le_of_factorOn g hg.differentiableOn _ (mapsTo_univ _ _)
  let π : Obs 6 → Obs 2 := fun y => ![y 1, y 2]
  have hπ : Differentiable ℝ π := by
    rw [differentiable_pi]; intro i; fin_cases i <;> exact differentiable_apply _
  let U : Set (Obs 2) := {z | z 0 < 0 ∧ 0 < z 1 ∧ z 1 < 1}
  have hOpenU : IsOpen U :=
    (isOpen_lt (continuous_apply 0) continuous_const).inter
      ((isOpen_lt continuous_const (continuous_apply 1)).inter (isOpen_lt (continuous_apply 1) continuous_const))
  have hsub : U ⊆ π '' (u1XBrokenMap6 0 '' u1XBrokenDomain) := fun z ⟨hz0, hz10, hz11⟩ => by
    have hneg : 0 < -z 0 := neg_pos.mpr hz0
    set t : ℝ := alphaInv * (sW * (1 / 2)) ^ 2 / (-z 0)
    have ht_pos : 0 < t := by positivity
    set mPhi : ℝ := Real.sqrt (mZ0Sq * (1 + t))
    have hmPhi_sq : mPhi ^ 2 = mZ0Sq * (1 + t) := Real.sq_sqrt (by positivity)
    have hmPhi_gt : (mzGeVPDG : ℝ) < mPhi := by
      have hmZ0_sq_pos : (0 : ℝ) < (mzGeVPDG : ℝ) ^ 2 := by unfold mzGeVPDG; positivity
      have h1 : (mzGeVPDG : ℝ) ^ 2 < mZ0Sq * (1 + t) := by
        simp only [mZ0Sq, u1XRefMZ0Sq]; push_cast; nlinarith
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ (mzGeVPDG : ℝ) by unfold mzGeVPDG; norm_num)]
      exact Real.sqrt_lt_sqrt (by positivity) h1
    set th : ℝ := Real.arccos (z 1)
    have hth0 : 0 < th := Real.arccos_pos.mpr hz11
    have hth1 : th < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hz10
    set θ : Fin 4 → ℝ := ![1, mPhi, 1 / 2, th]
    have hθ_mem : θ ∈ u1XBrokenDomain :=
      ⟨by simp [θ], by simpa [θ] using hmPhi_gt, by simp [θ]; norm_num,
        show -Real.pi / 2 < th by linarith [Real.pi_pos], hth1⟩
    refine ⟨u1XBrokenMap6 0 θ, ⟨θ, hθ_mem, rfl⟩, ?_⟩
    funext j; fin_cases j
    · change deltaTKinMix alphaInv sW (mPhi ^ 2 / mZ0Sq) (2 * 0 * 1 / (u1XRefGZ : ℝ)) (1 / 2) = z 0
      have hr_eq : mPhi ^ 2 / mZ0Sq = 1 + t := by rw [hmPhi_sq]; field_simp [hm0.ne']
      rw [show (2 * (0 : ℝ) * 1 / (u1XRefGZ : ℝ)) = 0 by ring, hr_eq,
        (deltaSTKinMix_identities_and_decoupling alphaInv cW2 sW 1 0 (1 / 2)).2.1 (1 + t) (by linarith)]
      simp only [t]; field_simp [ht_pos.ne', hneg.ne', hsW_pos.ne', ha.ne', hz0.ne]; ring
    · exact Real.cos_arccos (by linarith) (by linarith)
  have hmem : π '' (u1XBrokenMap6 0 '' u1XBrokenDomain) ∈ 𝓝 (![-1, 1 / 2] : Obs 2) :=
    Filter.mem_of_superset (hOpenU.mem_nhds (by simp [U]; norm_num)) hsub
  have hlow : 2 ≤ paramsOn (u1XBrokenMap6 0) u1XBrokenDomain :=
    (paramDim_eq_of_mem_nhds hmem).symm.trans_le (paramDim_image_le _ hπ)
  have hp : paramsOn (u1XBrokenMap6 0) u1XBrokenDomain = 2 := by omega
  exact ⟨hp, by unfold predictionsOn; omega⟩

/-- **Exact `+4` Continuous New-Physics Gauge/Scalar Dials Theorem (`paramsOn = 4` on `Obs 4`).** -/
theorem u1XBrokenNPMap4_paramsOn : paramsOn u1XBrokenNPMap4 u1XBrokenDomain = 4 := by
  have hup : paramsOn u1XBrokenNPMap4 u1XBrokenDomain ≤ 4 := paramDim_le _
  let U : Set (Obs 4) := {z | (mzGeVPDG : ℝ) < z 0 ∧ 0 < z 1 ∧ |z 2| < 1 ∧ 0 < z 3 ∧ z 3 < 1}
  have hOpenU : IsOpen U :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      ((isOpen_lt continuous_const (continuous_apply 1)).inter
        ((isOpen_lt (continuous_abs.comp (continuous_apply 2)) continuous_const).inter
          ((isOpen_lt continuous_const (continuous_apply 3)).inter
            (isOpen_lt (continuous_apply 3) continuous_const))))
  have hsub : U ⊆ u1XBrokenNPMap4 '' u1XBrokenDomain := fun z ⟨hz0, hz1, hz2, hz30, hz31⟩ => by
    have hz0_pos : 0 < z 0 := lt_trans (by unfold mzGeVPDG; norm_num) hz0
    set gX := z 0 * Real.sqrt (z 1); set th := Real.arccos (z 3)
    have hgX : 0 < gX := mul_pos hz0_pos (Real.sqrt_pos.mpr hz1)
    have hth0 : 0 < th := Real.arccos_pos.mpr hz31
    have hth1 : th < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hz30
    refine ⟨![gX, z 0, z 2, th],
      ⟨hgX, hz0, hz2, show -Real.pi / 2 < th by linarith [Real.pi_pos], hth1⟩, ?_⟩
    funext j; fin_cases j
    · rfl
    · change gX ^ 2 / (z 0) ^ 2 = z 1
      simp only [gX, mul_pow, Real.sq_sqrt hz1.le]; field_simp [hz0_pos.ne']
    · rfl
    · exact Real.cos_arccos (by linarith) (by linarith)
  have hmem : u1XBrokenNPMap4 '' u1XBrokenDomain ∈ 𝓝 (![1000, 1, 0, 1 / 2] : Obs 4) :=
    Filter.mem_of_superset (hOpenU.mem_nhds (by simp [U]; unfold mzGeVPDG; norm_num)) hsub
  have hlow : 4 ≤ paramsOn u1XBrokenNPMap4 u1XBrokenDomain := (paramDim_eq_of_mem_nhds hmem).symm.le
  omega

/-- **Exact Unbroken Single-Higgs Extra-Gauge Dials (`paramsOn = 2` on `Obs 2`).** -/
theorem u1XUnbrokenGaugeMap2_paramsOn :
    paramsOn u1XUnbrokenGaugeMap2 u1XUnbrokenGaugeDomain = 2 := by
  have hup : paramsOn u1XUnbrokenGaugeMap2 u1XUnbrokenGaugeDomain ≤ 2 := paramDim_le _
  have hOpen : IsOpen u1XUnbrokenGaugeDomain :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      (isOpen_lt (continuous_abs.comp (continuous_apply 1)) continuous_const)
  have hsub : u1XUnbrokenGaugeDomain ⊆ u1XUnbrokenGaugeMap2 '' u1XUnbrokenGaugeDomain :=
    fun z hz => ⟨z, hz, by funext i; fin_cases i <;> rfl⟩
  have hmem : u1XUnbrokenGaugeMap2 '' u1XUnbrokenGaugeDomain ∈ 𝓝 (![1, 0] : Obs 2) :=
    Filter.mem_of_superset (hOpen.mem_nhds (by simp [u1XUnbrokenGaugeDomain])) hsub
  have hlow : 2 ≤ paramsOn u1XUnbrokenGaugeMap2 u1XUnbrokenGaugeDomain :=
    (paramDim_eq_of_mem_nhds hmem).symm.le
  omega

/-- **Exact Unbroken Two-Higgs Extra Gauge + 2HDM Scalar Dials (`paramsOn = 4` on `Obs 4`).** -/
theorem u1XUnbroken2HDMNPMap4_paramsOn :
    paramsOn u1XUnbroken2HDMNPMap4 u1XUnbroken2HDMDomain = 4 := by
  have hup : paramsOn u1XUnbroken2HDMNPMap4 u1XUnbroken2HDMDomain ≤ 4 := paramDim_le _
  obtain ⟨V, hVsub, hVopen, hVmem⟩ := mem_nhds_iff.mp twoHDM_vf_image_mem_nhds
  let proj23 : Obs 4 → Obs 2 := fun z => ![z 2, z 3]
  have hproj_cont : Continuous proj23 := continuous_pi fun i => by fin_cases i <;> exact continuous_apply _
  let U : Set (Obs 4) := {z | 0 < z 0 ∧ |z 1| < 1 ∧ proj23 z ∈ V}
  have hOpenU : IsOpen U :=
    (isOpen_lt continuous_const (continuous_apply 0)).inter
      ((isOpen_lt (continuous_abs.comp (continuous_apply 1)) continuous_const).inter (hVopen.preimage hproj_cont))
  have hsub : U ⊆ u1XUnbroken2HDMNPMap4 '' u1XUnbroken2HDMDomain := fun z ⟨hz0, hz1, hzV⟩ => by
    obtain ⟨φ, hφ, hφeq⟩ := hVsub hzV
    have hφ23 : (![φ 0, φ 1] : Fin 2 → ℝ) = φ := by funext i; fin_cases i <;> rfl
    refine ⟨![z 0, z 1, φ 0, φ 1], ⟨hz0, hz1, by simpa [hφ23] using hφ⟩, ?_⟩
    funext j; fin_cases j <;> first | rfl | exact congrFun hφeq 0 | exact congrFun hφeq 1
  have hmem : u1XUnbroken2HDMNPMap4 '' u1XUnbroken2HDMDomain ∈
      𝓝 (![1, 0, Real.sin (Real.pi / 4), 0] : Obs 4) :=
    Filter.mem_of_superset (hOpenU.mem_nhds ⟨by norm_num, by norm_num, by simpa [proj23] using hVmem⟩) hsub
  have hlow : 4 ≤ paramsOn u1XUnbroken2HDMNPMap4 u1XUnbroken2HDMDomain := (paramDim_eq_of_mem_nhds hmem).symm.le
  omega

/-- **Heavy-`Z'` Decoupling (Even at Fixed `ε ≠ 0, g_X ≠ 0`) and No-Occam-Win-Over-`SM_3` Theorem.** -/
theorem u1x_broken_decouples_and_never_beats_sm3_paramsOn (qH : ℝ) :
    (∀ gX eps : ℝ, 0 < gX →
      Tendsto (fun mPhi : ℝ => u1XBrokenMap6 qH ![gX, mPhi, eps, 0]) atTop (𝓝 smPoint6)) ∧
    (∀ mPhi : ℝ, (mzGeVPDG : ℝ) < mPhi →
      Tendsto (fun gX : ℝ => u1XBrokenMap6 qH ![gX, mPhi, 0, 0]) (𝓝[>] 0) (𝓝 smPoint6)) ∧
    paramsOn smForwardMap6 Set.univ < paramsOn (u1XBrokenMap6 qH) u1XBrokenDomain ∧
    paramsOn u1XBrokenNPMap4 u1XBrokenDomain = 4 := by
  have hm0 : (0 : ℝ) < (u1XRefMZ0Sq : ℝ) := by unfold u1XRefMZ0Sq mzGeVPDG; positivity
  refine ⟨fun gX eps _ => ?_, fun mPhi hmPhi => ?_, ?_, u1XBrokenNPMap4_paramsOn⟩
  · have hdec := (deltaSTKinMix_identities_and_decoupling (alphaMZInvPDG : ℝ) (cos2ThetaWPDG : ℝ)
      u1XRefSW (u1XRefMZ0Sq : ℝ) (2 * qH * gX / (u1XRefGZ : ℝ)) eps).2.2.2.2.2 hm0
    rw [tendsto_pi_nhds]; intro i; fin_cases i
    · exact hdec.1
    · exact hdec.2
    all_goals simp [u1XBrokenMap6, smPoint6]
  · have hmZ0_pos : (0 : ℝ) < (mzGeVPDG : ℝ) := by unfold mzGeVPDG; norm_num
    have hr_gt : 1 < mPhi ^ 2 / (u1XRefMZ0Sq : ℝ) := by
      rw [one_lt_div hm0]; unfold u1XRefMZ0Sq; push_cast; nlinarith
    rw [tendsto_pi_nhds]; intro i; fin_cases i
    · simp [u1XBrokenMap6, smPoint6, deltaSKinMix]
    · have hcont : Continuous (fun gX : ℝ => (alphaMZInvPDG : ℝ) *
          ((2 * qH * gX / (u1XRefGZ : ℝ)) ^ 2 / (mPhi ^ 2 / (u1XRefMZ0Sq : ℝ) - 1))) := by fun_prop
      have h0 : Tendsto (fun gX : ℝ => (alphaMZInvPDG : ℝ) *
          ((2 * qH * gX / (u1XRefGZ : ℝ)) ^ 2 / (mPhi ^ 2 / (u1XRefMZ0Sq : ℝ) - 1))) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((hcont.continuousAt (x := (0 : ℝ))).tendsto).mono_left nhdsWithin_le_nhds
      exact h0.congr fun gX =>
        ((deltaSTKinMix_identities_and_decoupling (alphaMZInvPDG : ℝ) (cos2ThetaWPDG : ℝ) u1XRefSW 1
          (2 * qH * gX / (u1XRefGZ : ℝ)) 0).2.2.2.1 _ hr_gt.ne').symm
    all_goals simp [u1XBrokenMap6, smPoint6]
  · rw [smForwardMap6_paramsOn.1]
    by_cases hq : qH = 0
    · subst hq; rw [u1XBrokenMap6_qhZero_paramsOn.1]; norm_num
    · rw [(u1XBrokenMap6_qhNeZero_paramsOn hq).1]; norm_num

end EverythingIsALie.Translators.U1X
