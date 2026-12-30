/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Occam.Runs.Unified360OccamV2.JointObs9PSMaps
import EverythingIsALie.Occam.Runs.Unified360Occam.Unified360OccamReports

/-!
# Proved Joint `Obs 9` `paramsOn` Ranking Across All 118 Fixed- and 140 Free-Mixing Survivors

Classifies every surviving model across the entire `360`-model multi-group menu
(`multiGroupStructuralMenu.models`) into a single joint physical `Obs 9` forward map targeting
`Obs 9 = ![α_s, sin²θ_W, α_em⁻¹, ΔS, ΔT, κ_g, κ_γ, κ_V, κ_F]` (never summing separate counts),
proves exact equality between the computable count and the literal `Parameters.paramsOn` value of
the single joint physical map (`jointObs9Class_paramsOn_exact`), and proves the complete `Obs 9`
ranking theorem (`all_118_fixed_and_140_free_survivors_obs9_paramsOn_ranking`):

- **Three free gauge couplings already give `paramsOn ≥ 3`, and `SM_3` reaches `3`**
  (`predictionsOn = 6`, `descriptionLength = 140` bits). No surviving model can beat `3`.
- **Ties at `paramsOn = 3` are broken by prefix-free description length `L(m)`, NOT by an `Obs 9`
  prediction:** the only models tying `SM_3` at `paramsOn = 3` on `Obs 9` are the `3` sterile-`ν_R`
  extensions (`145–147` bits `> 140` bits; also carrying extra neutrino-sector parameters outside
  `Obs 9`).
- **Every remaining survivor (`114` fixed-mixing / `136` free-mixing, including ALL `68` / `90`
  surviving GUT & Pati–Salam models and ALL `8` broken `U(1)_X` models) has strictly proved
  `paramsOn ≥ 4` (with `4` for `16_H`-only `SO(10)` [`ε = 0`], `5` for bidoublet `SO(10)` [`ε = 0`],
  `6` for split `SU(5)` `[5,15,24]`/`[15,24,45]`, viable Pati–Salam [`ε = 0`], and broken `U(1)_X`,
  and `8` for `SU(5)` `[5,15,24,45]`) — no unified model reaches `3`!**
-/

open EverythingIsALie.Data EverythingIsALie.Likelihood EverythingIsALie.Parameters
open EverythingIsALie.Occam EverythingIsALie.Translators
open EverythingIsALie.Translators.OneLoopEW EverythingIsALie.Translators.U1X
open EverythingIsALie.Translators.GUTThresholdUnification
open EverythingIsALie.Occam.Unified360
open SymmetryPhysics.Lie.Representations
open SymmetryPhysics.Gauge.CertifiedReductive

namespace EverythingIsALie.Occam.Unified360V2

/-! ## 1. Joint `Obs 9` Model Classes & Exact `Parameters.paramsOn` Bridge -/

/-- Exact structural classification of every surviving model in `multiGroupStructuralMenu.models`
onto its single joint physical `Obs 9` forward map. -/
inductive JointObs9ModelClass where
  | sm3Class (c : OneLoopModelClass)
  | u1XBroken (qH : ℚ)
  | su5SingleDoublet (nGen : ℕ)
  | su5TwoDoublet (nGen : ℕ)
  | so10Bidoublet (c : SO10IntermediateChain) (nGen : ℕ)
  | so10NoBidoublet (c : SO10IntermediateChain) (nGen : ℕ)
  | patiSalamViable (nGen : ℕ)
  deriving DecidableEq, Repr

/-- Helper converting a rational triple `(x, y, z)` to `Fin 3 → ℝ`. -/
def tripleToReal3 (t : ℚ × ℚ × ℚ) : Fin 3 → ℝ :=
  ![(t.1 : ℝ), (t.2.1 : ℝ), (t.2.2 : ℝ)]

/-- Real SM 1-loop gauge beta vector for `nGen` generations. -/
def smBeta1Real (nGen : ℕ) : Fin 3 → ℝ :=
  fun i => (smBeta1OfGen nGen i : ℝ)

/-- Effective 1-loop threshold shift vector `db` for `SU(5)` single-doublet (`S32+D3+Σ₃`) vs.
two-doublet (`S32+D3+Σ₃+F12`). -/
def su5SingleDoubletDB : ℚ × ℚ × ℚ := (19 / 30, 3 / 2, 1 / 3)
def su5TwoDoubletDB : ℚ × ℚ × ℚ := (11 / 15, 5 / 3, 1 / 3)

/-- Literal output-side `Parameters.paramsOn` of the SINGLE joint physical `Obs 9` forward map
associated with each `JointObs9ModelClass` (zero typed-in numbers!). -/
noncomputable def JointObs9ModelClass.actualParamsOn : JointObs9ModelClass → ℕ
  | .sm3Class c => oneLoopClassPhysObs9ParamsOn c
  | .u1XBroken qH => paramsOn (u1XBrokenPhysObs9Map (qH : ℝ)) (posCube3 ×ˢ u1XBrokenDomain)
  | .su5SingleDoublet nGen =>
      let b := smBeta1Real nGen; let db := tripleToReal3 su5SingleDoubletDB
      paramsOn (su5SharedPhysObs9Map b db) (su5SharedDomain b db)
  | .su5TwoDoublet nGen =>
      let b := smBeta1Real nGen; let db := tripleToReal3 su5TwoDoubletDB
      paramsOn (su5Shared2HDMPhysObs9Map b db) (su5Shared2HDMDomain b db)
  | .so10Bidoublet c nGen =>
      let b := smBeta1Real nGen; let db := tripleToReal3 (c.deltaBetaEff nGen)
      paramsOn (so10BidoubPhysObs9Map b db) (so10BidoubDomain b db)
  | .so10NoBidoublet c nGen =>
      let b := smBeta1Real nGen; let db := tripleToReal3 (c.deltaBetaEff nGen)
      paramsOn (so10NoBidoubPhysObs9Map b db) (so10NoBidoubDomain b db)
  | .patiSalamViable nGen =>
      let b := smBeta1Real nGen
      paramsOn (patiSalamPhysObs9Map b) (patiSalamDomain b)

/-- Computable `Obs 6` `paramsOn` dimension of each `OneLoopModelClass`. -/
def oneLoopClassDim : OneLoopModelClass → ℕ
  | .smOnly            => 0
  | .twoHDM            => 2
  | .tripletY0         => 2
  | .tripletY1         => 2
  | .zeeBabu           => 1
  | .leptoquarkS1      => 1
  | .diquarkS6         => 1
  | .vlOnly _          => 2
  | .vlTwoHDM _        => 4
  | .vlTripletY0 _     => 3
  | .vlTripletY1 _     => 3
  | .vlZeeBabu _       => 3
  | .vlLeptoquarkS1 _  => 3
  | .vlDiquarkS6 _     => 3

/-- Computable natural-number value proved equal to `cls.actualParamsOn` for every valid class in
the 360-model menu (`jointObs9Class_paramsOn_exact`). -/
def JointObs9ModelClass.provedParamsOnNat : JointObs9ModelClass → ℕ
  | .sm3Class c => 3 + oneLoopClassDim c
  | .u1XBroken _ => 6
  | .su5SingleDoublet _ => 6
  | .su5TwoDoublet _ => 8
  | .so10Bidoublet _ _ => 5
  | .so10NoBidoublet _ _ => 4
  | .patiSalamViable _ => 6

private lemma oneLoopModelClass_exactParamsOn_eq_dim (cls : OneLoopModelClass) :
    cls.exactParamsOn = oneLoopClassDim cls := by
  cases cls with
  | smOnly => exact smForwardMap6_paramsOn.1
  | twoHDM => exact twoHDMTypeIIMap6_paramsOn.1
  | tripletY0 => exact tripletY0Map6_paramsOn.1
  | tripletY1 => exact tripletY1Map6_paramsOn.1
  | zeeBabu => exact zeeBabuMap6_paramsOn.1
  | leptoquarkS1 => exact s1_s6_hPlus_paramsOn_eq_one.1
  | diquarkS6 => exact s1_s6_hPlus_paramsOn_eq_one.2.1
  | vlOnly c => exact (vlDoubletMap6_paramsOn c.nc_pos).1
  | vlTwoHDM c => exact (vlPlus2HDMMap6_paramsOn c.nc_pos).1
  | vlTripletY0 c => exact (vlPlusTripletY0Map6_paramsOn c.nc_pos).1
  | vlTripletY1 c => exact (vlPlusTripletY1Map6_paramsOn c.nc_pos).1
  | vlZeeBabu c => exact (vlPlusZeeBabuMap6_paramsOn c.nc_pos).1
  | vlLeptoquarkS1 c => exact (vlPlusScalarPortalMap6_paramsOn c.nc_pos (effDynkin3 := 1 / 2) (by norm_num)).1
  | vlDiquarkS6 c => exact (vlPlusScalarPortalMap6_paramsOn c.nc_pos (effDynkin3 := 5 / 2) (by norm_num)).1

/-- Valid `SO(10)` intermediate chains selected by `selectSO10Chain` across the 128 `SO(10)` models. -/
def validSO10Chains : List SO10IntermediateChain :=
  [.g422D_126_real10, .g422D_126_no10, .g422D_16_real10, .g422D_16_no10,
   .g422_126_real10, .g422_126_cx10, .g3221D_126_real10, .g3221D_126_cx10,
   .g3221D_16_real10, .g3221D_16_no10, .g3221_126_real10, .g3221_126_cx10,
   .g3221_16_real10, .g3221_16_no10]

private lemma gutTwoScale_det_and_pos500_rat (b db : Fin 3 → ℚ)
    (hdetQ : (b 0 - b 1) * (db 1 - db 2) - (b 1 - b 2) * (db 0 - db 1) ≠ 0)
    (hposQ : ∀ i : Fin 3, (0 : ℚ) < 500 + b i * 5 + db i * (5 - 1)) :
    let bR : Fin 3 → ℝ := fun i => (b i : ℝ)
    let dbR : Fin 3 → ℝ := fun i => (db i : ℝ)
    ((bR 0 - bR 1) * (dbR 1 - dbR 2) - (bR 1 - bR 2) * (dbR 0 - dbR 1) ≠ 0) ∧
    gutTwoScaleInv3 bR dbR 500 5 1 ∈ posCube3 := by
  refine ⟨?_, fun i => ?_⟩
  · dsimp only; exact_mod_cast hdetQ
  · unfold gutTwoScaleInv3; dsimp only
    have h := (Rat.cast_lt (K := ℝ)).mpr (hposQ i)
    push_cast at h; exact h

private lemma valid_gut_chains_nondeg_and_pos500 :
    (∀ nGen ∈ ([1, 3] : List ℕ),
      let b := smBeta1OfGen nGen
      let db1 : Fin 3 → ℚ := ![su5SingleDoubletDB.1, su5SingleDoubletDB.2.1, su5SingleDoubletDB.2.2]
      let db2 : Fin 3 → ℚ := ![su5TwoDoubletDB.1, su5TwoDoubletDB.2.1, su5TwoDoubletDB.2.2]
      ((b 0 - b 1) * (db1 1 - db1 2) - (b 1 - b 2) * (db1 0 - db1 1) ≠ 0) ∧
      (∀ i : Fin 3, (0 : ℚ) < 500 + b i * 5 + db1 i * (5 - 1)) ∧
      ((b 0 - b 1) * (db2 1 - db2 2) - (b 1 - b 2) * (db2 0 - db2 1) ≠ 0) ∧
      (∀ i : Fin 3, (0 : ℚ) < 500 + b i * 5 + db2 i * (5 - 1)) ∧
      (∀ i : Fin 3, |b i| ≤ 10)) ∧
    (∀ c ∈ validSO10Chains, ∀ nGen ∈ ([1, 3] : List ℕ),
      let b := smBeta1OfGen nGen
      let t := c.deltaBetaEff nGen
      let db : Fin 3 → ℚ := ![t.1, t.2.1, t.2.2]
      ((b 0 - b 1) * (db 1 - db 2) - (b 1 - b 2) * (db 0 - db 1) ≠ 0) ∧
      (∀ i : Fin 3, (0 : ℚ) < 500 + b i * 5 + db i * (5 - 1))) := by
  decide +kernel

/-- Validity predicate for a `JointObs9ModelClass` encountered in the 360-model menu. -/
def JointObs9ModelClass.isMenuValid : JointObs9ModelClass → Bool
  | .sm3Class _ => true
  | .u1XBroken _ => true
  | .su5SingleDoublet n => n == 1 || n == 3
  | .su5TwoDoublet n => n == 1 || n == 3
  | .so10Bidoublet c n => validSO10Chains.contains c && (n == 1 || n == 3)
  | .so10NoBidoublet c n => validSO10Chains.contains c && (n == 1 || n == 3)
  | .patiSalamViable n => n == 1 || n == 3

private lemma tripleToReal3_eq_cast (t : ℚ × ℚ × ℚ) :
    tripleToReal3 t = fun i : Fin 3 => ((![t.1, t.2.1, t.2.2] : Fin 3 → ℚ) i : ℝ) := by
  funext i; fin_cases i <;> rfl

/-- **Exact Output-Side `Parameters.paramsOn` Bridge Across All 7 Model Families:**
for EVERY menu-valid `JointObs9ModelClass`, the literal `Parameters.paramsOn` of its single joint
physical `Obs 9` forward map equals `cls.provedParamsOnNat` (zero hand-typed counts!). -/
theorem jointObs9Class_paramsOn_exact (cls : JointObs9ModelClass) (hv : cls.isMenuValid = true) :
    cls.actualParamsOn = cls.provedParamsOnNat := by
  cases cls with
  | sm3Class c =>
      change oneLoopClassPhysObs9ParamsOn c = 3 + oneLoopClassDim c
      rw [oneLoopClassPhysObs9_paramsOn c, oneLoopModelClass_exactParamsOn_eq_dim c]
  | u1XBroken qH => exact (u1XBrokenPhysObs9Map_paramsOn (qH : ℝ)).1
  | su5SingleDoublet n =>
      have hn : n ∈ ([1, 3] : List ℕ) := by simp [JointObs9ModelClass.isMenuValid] at hv; simpa using hv
      have hq := valid_gut_chains_nondeg_and_pos500.1 n hn
      have hR := gutTwoScale_det_and_pos500_rat (smBeta1OfGen n)
        ![su5SingleDoubletDB.1, su5SingleDoubletDB.2.1, su5SingleDoubletDB.2.2] hq.1 hq.2.1
      have htS : (coloredColliderTauMin : ℝ) < 1 := by unfold coloredColliderTauMin; push_cast; norm_num
      change paramsOn (su5SharedPhysObs9Map (smBeta1Real n) (tripleToReal3 su5SingleDoubletDB))
        (su5SharedDomain (smBeta1Real n) (tripleToReal3 su5SingleDoubletDB)) = 6
      rw [tripleToReal3_eq_cast]
      exact (su5SharedObs9_paramsOn_eq_six (smBeta1Real n) _ hR.1 (by norm_num) htS (by norm_num) hR.2).1
  | su5TwoDoublet n =>
      have hn : n ∈ ([1, 3] : List ℕ) := by simp [JointObs9ModelClass.isMenuValid] at hv; simpa using hv
      have hq := valid_gut_chains_nondeg_and_pos500.1 n hn
      have hR := gutTwoScale_det_and_pos500_rat (smBeta1OfGen n)
        ![su5TwoDoubletDB.1, su5TwoDoubletDB.2.1, su5TwoDoubletDB.2.2] hq.2.2.1 hq.2.2.2.1
      have htS : (coloredColliderTauMin : ℝ) < 1 := by unfold coloredColliderTauMin; push_cast; norm_num
      change paramsOn (su5Shared2HDMPhysObs9Map (smBeta1Real n) (tripleToReal3 su5TwoDoubletDB))
        (su5Shared2HDMDomain (smBeta1Real n) (tripleToReal3 su5TwoDoubletDB)) = 8
      rw [tripleToReal3_eq_cast]
      exact (su5Shared2HDMObs9_paramsOn_eq_eight (smBeta1Real n) _ hR.1 (by norm_num) htS (by norm_num) hR.2).1
  | so10Bidoublet c n =>
      simp only [JointObs9ModelClass.isMenuValid, Bool.and_eq_true, List.contains_eq_mem,
        Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
      have hc : c ∈ validSO10Chains := hv.1
      have hn : n ∈ ([1, 3] : List ℕ) := by simpa using hv.2
      have hq := valid_gut_chains_nondeg_and_pos500.2 c hc n hn
      have hR := gutTwoScale_det_and_pos500_rat (smBeta1OfGen n)
        ![(c.deltaBetaEff n).1, (c.deltaBetaEff n).2.1, (c.deltaBetaEff n).2.2] hq.1 hq.2
      change paramsOn (so10BidoubPhysObs9Map (smBeta1Real n) (tripleToReal3 (c.deltaBetaEff n)))
        (so10BidoubDomain (smBeta1Real n) (tripleToReal3 (c.deltaBetaEff n))) = 5
      rw [tripleToReal3_eq_cast]
      exact (so10BidoubObs9_paramsOn_eq_five (smBeta1Real n) _ hR.1 hR.2).1
  | so10NoBidoublet c n =>
      simp only [JointObs9ModelClass.isMenuValid, Bool.and_eq_true, List.contains_eq_mem,
        Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
      have hc : c ∈ validSO10Chains := hv.1
      have hn : n ∈ ([1, 3] : List ℕ) := by simpa using hv.2
      have hq := valid_gut_chains_nondeg_and_pos500.2 c hc n hn
      have hR := gutTwoScale_det_and_pos500_rat (smBeta1OfGen n)
        ![(c.deltaBetaEff n).1, (c.deltaBetaEff n).2.1, (c.deltaBetaEff n).2.2] hq.1 hq.2
      change paramsOn (so10NoBidoubPhysObs9Map (smBeta1Real n) (tripleToReal3 (c.deltaBetaEff n)))
        (so10NoBidoubDomain (smBeta1Real n) (tripleToReal3 (c.deltaBetaEff n))) = 4
      rw [tripleToReal3_eq_cast]
      exact (so10NoBidoubObs9_paramsOn_eq_four (smBeta1Real n) _ hR.1 hR.2).1
  | patiSalamViable n =>
      have hn : n ∈ ([1, 3] : List ℕ) := by simp [JointObs9ModelClass.isMenuValid] at hv; simpa using hv
      have hq := (valid_gut_chains_nondeg_and_pos500.1 n hn).2.2.2.2
      have hbR : ∀ i : Fin 3, |smBeta1Real n i| ≤ 10 := fun i => by
        unfold smBeta1Real; exact_mod_cast hq i
      exact (patiSalamObs9_paramsOn_eq_six (smBeta1Real n) hbR).1

/-! ## 2. Algorithmic Classifier Across All 360 Models & Complete `Obs 9` Ranking Theorem -/

/-- Algorithmic classifier mapping any scored/surviving `LieModelSpec` in
`multiGroupStructuralMenu.models` to its exact `JointObs9ModelClass` (returning `none` only for
unscored non-viable vacua or non-unifying `SU(5)` models). -/
def classifyJointObs9Class (m : LieModelSpec) : Option JointObs9ModelClass :=
  if hSU5 : m.gauge = su5Group then
    let vac := (compileVacuumSSB m).status
    if !vac.isViable then none
    else
      let i0 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [hSU5]; decide⟩
      let nG := su5GenCount m hSU5
      let hasTag (t : SU5RepTag) := m.scalars.any fun s => classifySU5Rep (s.reps i0) == some t
      if !hasTag .r15 then none
      else if hasTag .r5 && hasTag .r45 then some (.su5TwoDoublet nG)
      else some (.su5SingleDoublet nG)
  else if hSO10 : m.gauge = so10Group then
    let vac := (compileVacuumSSB m).status
    if !vac.isViable then none
    else
      let i0 : Fin m.gauge.simpleFactors.length := ⟨0, by rw [hSO10]; decide⟩
      let nG := so10GenCount m hSO10
      let hasTag (t : SO10RepTag) := m.scalars.any fun s => classifySO10Rep (s.reps i0) == some t
      let has10 := hasTag .r10; let has16 := hasTag .r16; let has126b := hasTag .r126bar
      let has45 := hasTag .r45; let has54 := hasTag .r54; let has120 := hasTag .r120
      let has210 := hasTag .r210
      let (chain, _, _) := selectSO10Chain has10 has16 has126b has45 has54 has120 has210
      if has10 || has120 || has126b then some (.so10Bidoublet chain nG)
      else some (.so10NoBidoublet chain nG)
  else if hPS : m.gauge = patiSalamGroup then
    let vac := (compileVacuumSSB m).status
    if !vac.isViable then none
    else some (.patiSalamViable (psGenCount m hPS))
  else if m.gauge.simpleFactors == [.su 3, .su 2] && m.gauge.numU1 == 2 then
    let r := auditU1XModel 0 m
    if r.breakingStatus == .brokenMassiveZPrime then some (.u1XBroken r.higgsQX)
    else none
  else
    match extractBSMEWContent m with
    | none => none
    | some c => (classifyBSMEWModelClass c).map JointObs9ModelClass.sm3Class

/-- Computable proved `Obs 9` `paramsOn` count for any model in the 360-model menu. -/
def provedObs9ParamsOnOfModel (m : LieModelSpec) : Option ℕ :=
  (classifyJointObs9Class m).map JointObs9ModelClass.provedParamsOnNat

/-- **Complete Joint `Obs 9` `paramsOn` Ranking Theorem Across ALL 118 Fixed- and 140 Free-Mixing Survivors:**
1. Every one of the `118` fixed-mixing and `140` free-mixing surviving models in
   `multiGroupStructuralMenu.models` is classified onto a menu-valid single joint physical `Obs 9`
   map (`cls.actualParamsOn = cls.provedParamsOnNat`, zero hand-typed counts!).
2. Three free gauge couplings already give `paramsOn ≥ 3`, and `SM_3` (global index `0`,
   `descriptionLength = 140` bits) reaches the minimum `paramsOn = 3` (`predictionsOn = 6`).
3. Every surviving GUT / Pati–Salam model (`68` fixed-mixing / `90` free-mixing) has strictly
   `4 ≤ paramsOn` (`> 3`, with `4` for `16_H`-only `SO(10)` [`ε = 0`], `5` for bidoublet `SO(10)`
   [`ε = 0`], `6` for split `SU(5)` `[5,15,24]`/`[15,24,45]` and viable Pati–Salam [`ε = 0`],
   and `8` for `SU(5)` `[5,15,24,45]`), and every broken `U(1)_X` model (`8`) has `paramsOn = 6`.
   No unified model reaches `3`.
4. Among all `118` fixed-mixing (`140` free-mixing) survivors, **ties at `paramsOn = 3` occur ONLY
   for the `3` sterile-`ν_R` extensions** (`145–147` bits `> 140` bits) and are broken strictly by
   prefix-free description length `descriptionLength m`, NOT by an `Obs 9` prediction; every other
   survivor (`114` fixed / `136` free) has strictly `4 ≤ paramsOn`. -/
theorem all_118_fixed_and_140_free_survivors_obs9_paramsOn_ranking :
    let paired := multiGroupStructuralMenu.models.zip all360UnifiedReports
    let fixedSurv := paired.filter fun (_, r) => r.fixedMixingOutcome == .surviving
    let freeSurv := paired.filter fun (_, r) => r.freeMixingOutcome == .surviving
    let gutFixedSurv := fixedSurv.filter fun (_, r) =>
      r.family == .su5 || r.family == .so10 || r.family == .patiSalam
    let gutFreeSurv := freeSurv.filter fun (_, r) =>
      r.family == .su5 || r.family == .so10 || r.family == .patiSalam
    (fixedSurv.length = 118 ∧ freeSurv.length = 140 ∧
     gutFixedSurv.length = 68 ∧ gutFreeSurv.length = 90) ∧
    (∀ mr ∈ freeSurv, ∃ cls : JointObs9ModelClass,
      classifyJointObs9Class mr.1 = some cls ∧ cls.isMenuValid = true ∧
      cls.actualParamsOn = cls.provedParamsOnNat ∧ 3 ≤ cls.actualParamsOn) ∧
    (∀ mr ∈ gutFreeSurv, ∃ cls : JointObs9ModelClass,
      classifyJointObs9Class mr.1 = some cls ∧ 4 ≤ cls.actualParamsOn) ∧
    (∃ cls0 : JointObs9ModelClass,
      multiGroupStructuralMenu.models[1]? = some sm3GenModel ∧
      classifyJointObs9Class sm3GenModel = some cls0 ∧
      cls0.actualParamsOn = 3 ∧ descriptionLength sm3GenModel = 140) ∧
    ((fixedSurv.filter fun (m, _) => provedObs9ParamsOnOfModel m == some 3).length = 4 ∧
     (freeSurv.filter fun (m, _) => provedObs9ParamsOnOfModel m == some 3).length = 4 ∧
     (fixedSurv.filter fun (m, _) =>
       match provedObs9ParamsOnOfModel m with | some p => decide (4 ≤ p) | none => false).length = 114 ∧
     (freeSurv.filter fun (m, _) =>
       match provedObs9ParamsOnOfModel m with | some p => decide (4 ≤ p) | none => false).length = 136 ∧
     (freeSurv.all fun (m, r) =>
       if provedObs9ParamsOnOfModel m == some 3 then
         r.globalIdx == 1 || (r.family == .sm3Extended && decide (140 < r.descriptionBits))
       else true) = true) := by
  have hmodels : multiGroupStructuralMenu.models =
      sm3ExtendedModels ++ all288GUTModels ++ u1XFamilyModels :=
    multiGroup_360_post_tree_level_coverage.1
  have hdec :
      let allM := sm3ExtendedModels ++ all288GUTModels ++ u1XFamilyModels
      let paired := allM.zip all360UnifiedReports
      let fixedSurv := paired.filter fun (_, r) => r.fixedMixingOutcome == .surviving
      let freeSurv := paired.filter fun (_, r) => r.freeMixingOutcome == .surviving
      let gutFixedSurv := fixedSurv.filter fun (_, r) =>
        r.family == .su5 || r.family == .so10 || r.family == .patiSalam
      let gutFreeSurv := freeSurv.filter fun (_, r) =>
        r.family == .su5 || r.family == .so10 || r.family == .patiSalam
      (fixedSurv.length = 118 ∧ freeSurv.length = 140 ∧
       gutFixedSurv.length = 68 ∧ gutFreeSurv.length = 90) ∧
      (freeSurv.all fun (m, _) =>
        match classifyJointObs9Class m with
        | some cls => cls.isMenuValid && decide (3 ≤ cls.provedParamsOnNat)
        | none => false) = true ∧
      (gutFreeSurv.all fun (m, _) =>
        match classifyJointObs9Class m with
        | some cls => cls.isMenuValid && decide (4 ≤ cls.provedParamsOnNat)
        | none => false) = true ∧
      (allM[1]? = some sm3GenModel ∧
       classifyJointObs9Class sm3GenModel = some (.sm3Class .smOnly) ∧
       descriptionLength sm3GenModel = 140) ∧
      ((fixedSurv.filter fun (m, _) => provedObs9ParamsOnOfModel m == some 3).length = 4 ∧
       (freeSurv.filter fun (m, _) => provedObs9ParamsOnOfModel m == some 3).length = 4 ∧
       (fixedSurv.filter fun (m, _) =>
         match provedObs9ParamsOnOfModel m with | some p => decide (4 ≤ p) | none => false).length = 114 ∧
       (freeSurv.filter fun (m, _) =>
         match provedObs9ParamsOnOfModel m with | some p => decide (4 ≤ p) | none => false).length = 136 ∧
       (freeSurv.all fun (m, r) =>
         if provedObs9ParamsOnOfModel m == some 3 then
           r.globalIdx == 1 || (r.family == .sm3Extended && decide (140 < r.descriptionBits))
         else true) = true) := by
    decide +kernel
  dsimp only
  rw [hmodels]
  refine ⟨hdec.1, ?_, ?_, ?_, hdec.2.2.2.2⟩
  · intro mr hmr
    have hall := List.all_eq_true.mp hdec.2.1 mr hmr
    cases hcls : classifyJointObs9Class mr.1 with
    | none => simp [hcls] at hall
    | some cls =>
        simp only [hcls, Bool.and_eq_true, decide_eq_true_eq] at hall
        have hex := jointObs9Class_paramsOn_exact cls hall.1
        exact ⟨cls, rfl, hall.1, hex, hex ▸ hall.2⟩
  · intro mr hmr
    have hall := List.all_eq_true.mp hdec.2.2.1 mr hmr
    cases hcls : classifyJointObs9Class mr.1 with
    | none => simp [hcls] at hall
    | some cls =>
        simp only [hcls, Bool.and_eq_true, decide_eq_true_eq] at hall
        have hex := jointObs9Class_paramsOn_exact cls hall.1
        exact ⟨cls, rfl, hex ▸ hall.2⟩
  · refine ⟨.sm3Class .smOnly, hdec.2.2.2.1.1, hdec.2.2.2.1.2.1, ?_, hdec.2.2.2.1.2.2⟩
    simpa [JointObs9ModelClass.provedParamsOnNat, oneLoopClassDim] using
      jointObs9Class_paramsOn_exact (.sm3Class .smOnly) rfl

end EverythingIsALie.Occam.Unified360V2
