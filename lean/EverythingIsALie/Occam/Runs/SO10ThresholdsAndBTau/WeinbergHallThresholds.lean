/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Occam.Runs.SO10TwoLoopYukawa.YukawaRunningIntegrals

/-!
# First-Principles Weinberg–Hall One-Loop `MS̄` Threshold Matching for `SO(10) → G_{3221D} → G_SM`

Implements the exact Weinberg (1980) [*Phys. Lett. B* **91**, 51] and Hall (1981)
[*Nucl. Phys. B* **178**, 75] one-loop `MS̄` gauge-coupling matching formula at a symmetry-breaking
scale `μ`,
$$\alpha_i^{-1}(\mu) = \alpha_G^{-1}(\mu) - \frac{\lambda_i(\mu)}{12\pi},$$
where every Dynkin index `S₂(R_i)` is derived from the explicit `SO(10) → G_{422} → G_{3221D} → G_SM`
group-theory decompositions of all seven `SO(10)` scalar representations (`10, 16, 126̄, 45, 54,
120, 210`) and the broken gauge generators (`45_V \ G_{3221D}` at `M_X` and `W_R^±` at `M_I`):

1. **Exact `MS̄` Weinberg–Hall Coefficients & RGE Consistency (`weinbergHall_rge_consistency`):**
   - Heavy gauge vectors (together with their eaten Goldstone scalars): constant `MS̄` term
     `+S₂(V_i)` (summing to `C₂(G) - C₂(H_i)`) and logarithmic coefficient `-21 · S₂(V_i)`
     (matching `6 · (-11/3 + 1/6) = -21`, i.e., `S₂(V_i) (1 - 21 ln(M_V / μ))`).
   - Physical heavy scalars (with eaten Goldstone modes explicitly removed): `+1 · S₂(S_i)` for
     real scalars (`6 · 1/6 = 1`) and `+2 · S₂(S_i)` for complex scalars (`6 · 1/3 = 2`).
   - Heavy fermions: `+4 · S₂(F_i)` for Weyl fermions (`6 · 2/3 = 4`) and `+8 · S₂(F_i)` for
     Dirac fermions (`6 · 4/3 = 8`, matching Hall 1981's Dirac-fermion trace convention).
2. **Exact `SO(10) → G_{3221D}` Branchings & Zero-Shift Degeneracy Theorem:**
   - Every `SO(10)` irrep (`10, 16, 126̄, 45, 54, 120, 210`) satisfies exact dimension conservation,
     `Tr(B - L) = 0`, `T₃ = T_{2L} = T_{2R} = T_{B-L}^{GUT} = T_{SO(10)}(R)`, and exact real-dof
     conservation after pairing conjugate fragments into physical `G_{3221D}` multiplets.
   - Any complete degenerate `SO(10)` multiplet produces identically **zero** shift in `log₁₀ M_X`
     and `log₁₀ M_I` (`complete_degenerate_so10_multiplet_zero_shift`).
3. **Constant-Term Telescoping & Exact RG Scale-Invariance Sum Rules:**
   - The `MS̄` constant matching terms at `M_X` (`(5, 6, 6, 8)`) and `M_I` (`(6/5, 0, 0)`) telescope
     identically to `(8, 6, 5) = C₂(SO(10)) - C₂(G_i)`, raising `log₁₀ M_X` by `≈ +0.019` decades.
   - Across ALL `11` viable `210_H` scalar sectors (all `22` `SO(10) G_{3221D}` models), the
     linear responses `c_X(R) = ∂(log₁₀ M_X)/∂(log₁₀(M_R/μ))` and `c_I(R) = ∂(log₁₀ M_I)/∂(log₁₀(M_R/μ))`
     are exact rational numbers satisfying the exact RG scale-invariance sum rules
     `∑_{M_X} (c_X, c_I) = (-1, 0)` and `∑_{M_I} (c_X, c_I) = (0, -1)`
     (`rg_scale_invariance_sum_rules_all_11_sectors`), plus exact real-dof conservation at both scales.
-/

open SymmetryPhysics.Gauge.RG
open SymmetryPhysics.Lie.Algebras
open SymmetryPhysics.Lie.Representations
open EverythingIsALie.AutomatedTheorySearch
open EverythingIsALie.Translators
open EverythingIsALie.Translators.GUTThresholdUnification
open EverythingIsALie.Occam.Unified360Occam
open EverythingIsALie.Occam.Unified360V2
open EverythingIsALie.Occam.SO10TwoLoopYukawa

namespace EverythingIsALie.Occam.SO10ThresholdsAndBTau

/-! ## 1. Exact Weinberg–Hall `MS̄` One-Loop Matching Formula -/

/-- Spin and reality classification of a heavy threshold multiplet entering the Weinberg–Hall
1-loop `MS̄` matching formula (pure data, zero `Prop` fields). -/
inductive ThresholdSpinKind where
  | realScalar
  | complexScalar
  | weylFermion
  | diracFermion
  | realVectorWithGoldstone
  | complexVectorWithGoldstone
  deriving DecidableEq, Repr

/-- Exact logarithmic coefficient `κ_R` multiplying `S₂(R_i) · ln(M_R / μ)` inside `λ_i(μ)`
in `α_i⁻¹(μ) = α_G⁻¹(μ) - λ_i(μ) / (12π)` (Weinberg 1980; Hall 1981):
- Real scalar (physical, non-Goldstone): `+1` (`6 × 1/6`).
- Complex scalar (physical, non-Goldstone): `+2` (`6 × 1/3`).
- Weyl fermion: `+4` (`6 × 2/3`).
- Dirac fermion (Hall 1981 trace convention): `+8` (`6 × 4/3`).
- Real heavy gauge boson + eaten Goldstone: `-21` (`6 × (-11/3 + 1/6)`).
- Complex heavy gauge boson pair `V ⊕ V̄` + eaten Goldstones: `-42` (`2 × (-21)`). -/
def ThresholdSpinKind.logCoeff : ThresholdSpinKind → ℚ
  | .realScalar                 => 1
  | .complexScalar              => 2
  | .weylFermion                => 4
  | .diracFermion               => 8
  | .realVectorWithGoldstone    => -21
  | .complexVectorWithGoldstone => -42

/-- Exact non-logarithmic `MS̄` constant coefficient multiplying `S₂(R_i)` inside `λ_i(μ)`:
`+1` for a real heavy gauge boson (`+2` for a complex pair `V ⊕ V̄`), `0` for scalars and fermions. -/
def ThresholdSpinKind.constMSbarCoeff : ThresholdSpinKind → ℚ
  | .realVectorWithGoldstone    => 1
  | .complexVectorWithGoldstone => 2
  | _                           => 0

/-- Corresponding 1-loop gauge beta-function shift coefficient `Δb_i / S₂(R_i)` for each spin kind
(including the eaten real Goldstone scalar for massive gauge bosons). -/
def ThresholdSpinKind.deltaBeta1Factor : ThresholdSpinKind → ℚ
  | .realScalar                 => 1 / 6
  | .complexScalar              => 1 / 3
  | .weylFermion                => 2 / 3
  | .diracFermion               => 4 / 3
  | .realVectorWithGoldstone    => -(11 / 3) + 1 / 6
  | .complexVectorWithGoldstone => 2 * (-(11 / 3) + 1 / 6)

/-- **Weinberg–Hall RGE Consistency & `1/21` Vector Matching Theorem:**
1. For EVERY spin kind, `logCoeff = 6 · deltaBeta1Factor`, guaranteeing exact consistency between
   `-λ_i(μ) / (12π)` and `-(Δb_i / (2π)) ln(M_R / μ)`.
2. For massive gauge bosons in `MS̄`, the constant-to-log ratio is identically `-1/21`
   (`S₂(V) (1 - 21 ln(M_V / μ))`).
3. Complex scalars carry `2×` the real-scalar coefficient and Dirac fermions carry `2×` the
   Weyl-fermion coefficient (`+8` vs `+4`), matching Hall (1981) Eq. (24) exactly. -/
theorem weinbergHall_rge_consistency :
    (∀ k : ThresholdSpinKind, k.logCoeff = 6 * k.deltaBeta1Factor) ∧
    (ThresholdSpinKind.realVectorWithGoldstone.constMSbarCoeff /
      ThresholdSpinKind.realVectorWithGoldstone.logCoeff = -(1 / 21)) ∧
    (ThresholdSpinKind.complexVectorWithGoldstone.constMSbarCoeff /
      ThresholdSpinKind.complexVectorWithGoldstone.logCoeff = -(1 / 21)) ∧
    (ThresholdSpinKind.complexScalar.logCoeff = 2 * ThresholdSpinKind.realScalar.logCoeff) ∧
    (ThresholdSpinKind.diracFermion.logCoeff = 2 * ThresholdSpinKind.weylFermion.logCoeff) := by
  refine ⟨fun k => by cases k <;> norm_num [ThresholdSpinKind.logCoeff, ThresholdSpinKind.deltaBeta1Factor],
    by norm_num [ThresholdSpinKind.constMSbarCoeff, ThresholdSpinKind.logCoeff],
    by norm_num [ThresholdSpinKind.constMSbarCoeff, ThresholdSpinKind.logCoeff],
    by norm_num [ThresholdSpinKind.logCoeff],
    by norm_num [ThresholdSpinKind.logCoeff]⟩

/-! ## 2. Exact `SO(10) → G_{422} → G_{3221D}` Branching Tables (All 7 Scalar Irreps) -/

/-- Exact `SU(3)_c` irrep tag for `G_{3221D}` branching (preserving `3` vs `3̄` and `6` vs `6̄`
for exact conjugation and D-parity pairing). -/
inductive SU3Tag where
  | r1 | r3 | r3b | r6 | r6b | r8
  deriving DecidableEq, Repr

def SU3Tag.conj : SU3Tag → SU3Tag
  | .r1 => .r1 | .r3 => .r3b | .r3b => .r3 | .r6 => .r6b | .r6b => .r6 | .r8 => .r8

def SU3Tag.toIrrep : SU3Tag → SimpleIrrepData
  | .r1 => su3_1 | .r3 => su3_3 | .r3b => su3_3bar
  | .r6 => su3_6 | .r6b => su3_6bar | .r8 => su3_8

/-- Exact `SU(2)` irrep tag (`1, 2, 3`). -/
inductive SU2Tag where
  | r1 | r2 | r3
  deriving DecidableEq, Repr

def SU2Tag.toIrrep : SU2Tag → SimpleIrrepData
  | .r1 => su2_1 | .r2 => su2_2 | .r3 => su2_3

/-- Exact `SU(4)_c` irrep tag appearing in `SO(10) → G_{422}` (Slansky 1981 Table 46). -/
inductive SU4Tag where
  | r1 | r4 | r4b | r6 | r10 | r10b | r15 | r20p
  deriving DecidableEq, Repr

/-- Exact `SU(4)_c → SU(3)_c × U(1)_{B-L}` branching table (`4 = 3_{+1/3} ⊕ 1_{-1}`). -/
def su4To31 : SU4Tag → List (SU3Tag × ℚ)
  | .r1   => [(.r1, 0)]
  | .r4   => [(.r3, 1 / 3), (.r1, -1)]
  | .r4b  => [(.r3b, -(1 / 3)), (.r1, 1)]
  | .r6   => [(.r3, -(2 / 3)), (.r3b, 2 / 3)]
  | .r10  => [(.r6, 2 / 3), (.r3, -(2 / 3)), (.r1, -2)]
  | .r10b => [(.r6b, -(2 / 3)), (.r3b, 2 / 3), (.r1, 2)]
  | .r15  => [(.r8, 0), (.r3, 4 / 3), (.r3b, -(4 / 3)), (.r1, 0)]
  | .r20p => [(.r8, 0), (.r6, 4 / 3), (.r6b, -(4 / 3))]

/-- A single `G_{3221D} = SU(3)_c × SU(2)_L × SU(2)_R × U(1)_{B-L}` multiplet with exact reality
flag (`isReal = true` for self-conjugate real multiplets, `false` for complex multiplets). -/
structure G3221Multiplet where
  r3 : SU3Tag
  r2L : SU2Tag
  r2R : SU2Tag
  qBL : ℚ
  isReal : Bool
  deriving DecidableEq, Repr

def G3221Multiplet.conj (m : G3221Multiplet) : G3221Multiplet :=
  ⟨m.r3.conj, m.r2L, m.r2R, -m.qBL, m.isReal⟩

def G3221Multiplet.dim (m : G3221Multiplet) : ℕ :=
  m.r3.toIrrep.dim * m.r2L.toIrrep.dim * m.r2R.toIrrep.dim

def G3221Multiplet.realDofs (m : G3221Multiplet) : ℕ :=
  if m.isReal then m.dim else 2 * m.dim

/-- Exact `G_{3221D}` Dynkin vector `S₂(m)` in `(SU(3)_c, SU(2)_L, SU(2)_R, U(1)_{B-L}^{GUT})`
for a single complex irrep (before the `1` vs `2` real/complex multiplicity factor). -/
def G3221Multiplet.s2Base (m : G3221Multiplet) : Fin 4 → ℚ :=
  let r3 := m.r3.toIrrep; let rL := m.r2L.toIrrep; let rR := m.r2R.toIrrep
  ![(rL.dim : ℚ) * (rR.dim : ℚ) * r3.dynkin,
    (r3.dim : ℚ) * (rR.dim : ℚ) * rL.dynkin,
    (r3.dim : ℚ) * (rL.dim : ℚ) * rR.dynkin,
    (3 / 8 : ℚ) * (r3.dim : ℚ) * (rL.dim : ℚ) * (rR.dim : ℚ) * m.qBL ^ 2]

/-- Real-component Dynkin vector `κ_S · S₂(m)` (`1 · S₂` for real, `2 · S₂` for complex),
which enters `λ_a(M_X)` directly for physical scalars. -/
def G3221Multiplet.s2Real (m : G3221Multiplet) : Fin 4 → ℚ :=
  let f : ℚ := if m.isReal then 1 else 2
  fun a => f * m.s2Base a

/-- Exact `SO(10) → G_{422}` branching table for all 7 scalar irreps in `so10FamilyModels`
(Slansky 1981 Table 46). -/
def so10To422 : SO10ScalarTag → List (SU4Tag × SU2Tag × SU2Tag)
  | .s10   => [(.r1, .r2, .r2), (.r6, .r1, .r1)]
  | .s16   => [(.r4, .r2, .r1), (.r4b, .r1, .r2)]
  | .s126b => [(.r6, .r1, .r1), (.r10, .r3, .r1), (.r10b, .r1, .r3), (.r15, .r2, .r2)]
  | .s45   => [(.r15, .r1, .r1), (.r1, .r3, .r1), (.r1, .r1, .r3), (.r6, .r2, .r2)]
  | .s54   => [(.r1, .r1, .r1), (.r20p, .r1, .r1), (.r1, .r3, .r3), (.r6, .r2, .r2)]
  | .s120  => [(.r1, .r2, .r2), (.r15, .r2, .r2), (.r6, .r3, .r1), (.r6, .r1, .r3),
               (.r10, .r1, .r1), (.r10b, .r1, .r1)]
  | .s210  => [(.r1, .r1, .r1), (.r15, .r1, .r1), (.r6, .r2, .r2), (.r15, .r3, .r1),
               (.r15, .r1, .r3), (.r10, .r2, .r2), (.r10b, .r2, .r2)]

def so10TagIsReal : SO10ScalarTag → Bool
  | .s16 | .s126b => false
  | _             => true

def so10TagParentIrrep : SO10ScalarTag → SimpleIrrepData
  | .s10 => so10_10 | .s16 => so10_16 | .s126b => so10_126
  | .s45 => so10_45 | .s54 => so10_54 | .s120 => so10_120 | .s210 => so10_210

/-- Raw `G_{3221D}` branching of an `SO(10)` irrep (complex dimension = `parent.dim`). -/
def so10RawG3221 (t : SO10ScalarTag) : List G3221Multiplet :=
  (so10To422 t).flatMap fun (t4, tL, tR) =>
    (su4To31 t4).map fun (t3, q) => ⟨t3, tL, tR, q, true⟩

/-- Remove first matching element from a list. -/
def eraseFirst {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs => if p x then xs else x :: eraseFirst p xs

private lemma eraseFirst_length_le {α : Type} (p : α → Bool) (l : List α) :
    (eraseFirst p l).length ≤ l.length := by
  induction l with
  | nil => simp [eraseFirst]
  | cons y ys ih => unfold eraseFirst; split_ifs <;> simp [ih]

/-- Pair conjugate `G_{3221D}` terms inside a real `SO(10)` irrep into physical real/complex
multiplets (self-conjugate terms stay real; `(R, R̄)` merges into one complex multiplet). -/
def pairRealG3221 : List G3221Multiplet → List G3221Multiplet
  | [] => []
  | m :: ms =>
      if m.r3 == m.r3.conj && m.qBL == 0 then
        { m with isReal := true } :: pairRealG3221 ms
      else
        let cm := m.conj
        { m with isReal := false } ::
          pairRealG3221 (eraseFirst (fun x => x.r3 == cm.r3 && x.r2L == cm.r2L && x.r2R == cm.r2R && x.qBL == cm.qBL) ms)
termination_by l => l.length
decreasing_by
  · simp_wf
  · simp_wf
    have hle := eraseFirst_length_le
      (fun x => x.r3 == m.conj.r3 && x.r2L == m.conj.r2L && x.r2R == m.conj.r2R && x.qBL == m.conj.qBL) ms
    omega

/-- Physical `G_{3221D}` scalar multiplet list of an `SO(10)` scalar irrep `t`. -/
def so10PhysG3221 (t : SO10ScalarTag) : List G3221Multiplet :=
  if so10TagIsReal t then pairRealG3221 (so10RawG3221 t)
  else (so10RawG3221 t).map fun m => { m with isReal := false }

/-- **Kernel-Verified `SO(10) → G_{3221D}` Completeness & Physical Pairing Theorem:**
For ALL seven `SO(10)` scalar irreps (`10, 16, 126̄, 45, 54, 120, 210`):
1. Raw `G_{3221D}` branching preserves exact dimension, `Tr(B - L) = 0`, and
   `T₃ = T_{2L} = T_{2R} = T_{B-L}^{GUT} = T_{SO(10)}(R)`.
2. Physical multiplet pairing preserves exact real scalar degrees of freedom (`dim` for real,
   `2 · dim` for complex) and exact real-component Dynkin sums across all four `G_{3221D}` factors
   (`T_a^{real} = T_{SO(10)}(R)` for real, `2 · T_{SO(10)}(R)` for complex). -/
theorem so10_g3221D_branchings_complete :
    ∀ t ∈ allSO10Scalars,
      let raw := so10RawG3221 t
      let phys := so10PhysG3221 t
      let p := so10TagParentIrrep t
      let f : ℚ := if so10TagIsReal t then 1 else 2
      (raw.map G3221Multiplet.dim).sum = p.dim ∧
      (raw.map fun m => (m.dim : ℚ) * m.qBL).sum = 0 ∧
      (∀ a : Fin 4, (raw.map fun m => m.s2Base a).sum = p.dynkin) ∧
      (phys.map G3221Multiplet.realDofs).sum = (if so10TagIsReal t then p.dim else 2 * p.dim) ∧
      (∀ a : Fin 4, (phys.map fun m => m.s2Real a).sum = f * p.dynkin) := by
  decide +kernel

/-! ## 3. Heavy Gauge Bosons, Eaten Goldstones, and Heavy Scalars at `M_X` and `M_I` -/

/-- Exact `G_{3221D}` heavy gauge-boson multiplets at `M_X` (`45_V \ G_{3221D}`):
`V_{322} = (3, 2, 2, -2/3)_C` (24 real dofs) and `V_{311} = (3, 1, 1, +4/3)_C` (6 real dofs). -/
def heavyVectorsMX : List G3221Multiplet :=
  [ ⟨.r3, .r2, .r2, -(2 / 3), false⟩,
    ⟨.r3, .r1, .r1, 4 / 3,    false⟩ ]

/-- Exact SM-charged heavy scalar or vector multiplet at `M_I` (`G_{3221D} → G_{321}`). -/
structure SMMultiplet where
  r3 : SU3Tag
  r2 : SU2Tag
  qY : ℚ
  isReal : Bool
  deriving DecidableEq, Repr

def SMMultiplet.realDofs (m : SMMultiplet) : ℕ :=
  let d := m.r3.toIrrep.dim * m.r2.toIrrep.dim
  if m.isReal then d else 2 * d

/-- Real-component SM Dynkin vector `κ_S · S₂(m)` in GUT order `(U(1)_Y^{GUT}, SU(2)_L, SU(3)_c)`. -/
def SMMultiplet.s2RealSM (m : SMMultiplet) : Fin 3 → ℚ :=
  let f : ℚ := if m.isReal then 1 else 2
  let r3 := m.r3.toIrrep; let r2 := m.r2.toIrrep
  ![f * (3 / 5 : ℚ) * (r3.dim : ℚ) * (r2.dim : ℚ) * m.qY ^ 2,
    f * (r3.dim : ℚ) * r2.dynkin,
    f * (r2.dim : ℚ) * r3.dynkin]

/-- Exact heavy gauge bosons at `M_I` (`G_{3221D} → G_{321}`): `W_R^± = (1, 1, +1)_C` (`2` real
dofs) and neutral `Z_R = (1, 1, 0)_R` (`1` real dof, zero SM charge). -/
def heavyVectorsMI : List SMMultiplet :=
  [ ⟨.r1, .r1, 1, false⟩,
    ⟨.r1, .r1, 0, true⟩ ]

/-- Check whether two `G3221Multiplet` entries represent the same physical multiplet (up to
conjugation for complex multiplets). -/
def samePhysG3221 (a b : G3221Multiplet) : Bool :=
  a == b || (!a.isReal && !b.isReal && a.conj == b)

/-- Light `G_{3221D}` ESH scalars surviving between `M_I` and `M_X` for each of the four `210_H`
intermediate chains. -/
def lightG3221ScalarsOfChain : SO10IntermediateChain → List G3221Multiplet
  | .g3221D_16_no10    => [⟨.r1, .r1, .r2, 1, false⟩, ⟨.r1, .r2, .r1, -1, false⟩]
  | .g3221D_16_real10  => [⟨.r1, .r2, .r2, 0, true⟩, ⟨.r1, .r1, .r2, 1, false⟩, ⟨.r1, .r2, .r1, -1, false⟩]
  | .g3221D_126_cx10   => [⟨.r1, .r2, .r2, 0, false⟩, ⟨.r1, .r1, .r3, 2, false⟩, ⟨.r1, .r3, .r1, -2, false⟩]
  | .g3221D_126_real10 => [⟨.r1, .r2, .r2, 0, true⟩, ⟨.r1, .r1, .r3, 2, false⟩, ⟨.r1, .r3, .r1, -2, false⟩]
  | _                  => []

/-- Physical heavy scalars at `M_I` (after removing the `3` eaten Goldstones of `W_R^±, Z_R` and
the `4` real dofs of the light SM Higgs doublet `(1, 2, 1/2)_C`). -/
def heavyMIScalarsOfChain : SO10IntermediateChain → List SMMultiplet
  | .g3221D_16_no10    => [⟨.r1, .r1, 0, true⟩]
  | .g3221D_16_real10  => [⟨.r1, .r1, 0, true⟩, ⟨.r1, .r2, -(1 / 2), false⟩]
  | .g3221D_126_cx10   => [⟨.r1, .r1, 0, true⟩, ⟨.r1, .r1, 2, false⟩,
                           ⟨.r1, .r3, -1, false⟩, ⟨.r1, .r2, 1 / 2, false⟩]
  | .g3221D_126_real10 => [⟨.r1, .r1, 0, true⟩, ⟨.r1, .r1, 2, false⟩, ⟨.r1, .r3, -1, false⟩]
  | _                  => []

/-- Physical heavy `G_{3221D}` scalars at `M_X` for a given `SO(10)` scalar sector `tags` and
chain `c`: starts from all `so10PhysG3221` fragments of `tags`, then explicitly removes both
the `30` eaten Goldstone dofs (`heavyVectorsMX`) and the light `G_{3221D}` scalars. -/
def heavyMXScalarsOfSector (tags : List SO10ScalarTag) (c : SO10IntermediateChain) :
    List G3221Multiplet :=
  let all := tags.flatMap so10PhysG3221
  let removed := heavyVectorsMX ++ lightG3221ScalarsOfChain c
  removed.foldl (fun acc rem => eraseFirst (samePhysG3221 rem) acc) all

/-- Whether two `G3221Multiplet` entries are D-parity partners (`SU(2)_L ↔ SU(2)_R`, allowing
charge conjugation `D_c` on complex irreps). -/
def isDParityPartner (a b : G3221Multiplet) : Bool :=
  a.isReal == b.isReal && a.r2L == b.r2R && a.r2R == b.r2L &&
    ((a.r3 == b.r3 && a.qBL == b.qBL) || (a.r3.conj == b.r3 && a.qBL == -b.qBL))

/-- Group a list of heavy `G_{3221D}` multiplets at `M_X` into D-parity-degenerate clusters
(preserving exact D-parity mass degeneracy `M_L = M_R` in `210_H → G_{3221D}`). -/
def groupByDParity : List G3221Multiplet → List (List G3221Multiplet)
  | [] => []
  | m :: ms =>
      if m.r2L == m.r2R then
        [m] :: groupByDParity ms
      else
        match ms.find? (isDParityPartner m) with
        | some p => [m, p] :: groupByDParity (eraseFirst (fun x => x == p) ms)
        | none   => [m] :: groupByDParity ms
termination_by l => l.length
decreasing_by
  · simp_wf
  · simp_wf
    have hle := eraseFirst_length_le (fun x => x == p) ms
    omega
  · simp_wf

/-! ## 4. Exact Linear Responses `∂(log₁₀ M_X) / ∂(log₁₀(M_R/μ))` & Sum Rules -/

/-- Exact rational linear response `∂(log₁₀ M_X) / ∂(log₁₀(M_R / μ))` of a multiplet with SM-projected
real-component Dynkin vector `s2SM` and spin multiplier `mult` (`+1` for scalars, `-21` for heavy
vectors + Goldstones): both `π` and `ln 10` cancel identically, leaving `(mult / 6) · (c_X · s2SM)`. -/
def linRespX (c : SO10IntermediateChain) (mult : ℚ) (s2SM : Fin 3 → ℚ) : ℚ :=
  let (cX, _) := thresholdCramerCoeffs 3 (c.deltaBetaEff 3)
  (mult / 6) * ∑ i : Fin 3, cX i * s2SM i

/-- Exact rational linear response `∂(log₁₀ M_I) / ∂(log₁₀(M_R / μ))`. -/
def linRespI (c : SO10IntermediateChain) (mult : ℚ) (s2SM : Fin 3 → ℚ) : ℚ :=
  let cI := thresholdCramerTauICoeffs 3 (c.deltaBetaEff 3)
  (mult / 6) * ∑ i : Fin 3, cI i * s2SM i

/-- Exact `MS̄` constant gauge-boson matching vector at `M_X` (`(5, 6, 6, 8)`) and `M_I`
(`(6/5, 0, 0)`), derived directly from `heavyVectorsMX` and `heavyVectorsMI`. -/
def constMatchMX : Fin 4 → ℚ := fun a => (heavyVectorsMX.map fun v => v.s2Real a).sum
def constMatchMI : Fin 3 → ℚ := fun i => (heavyVectorsMI.map fun v => v.s2RealSM i).sum

/-- Combined two-step `MS̄` constant matching vector `Λ_i^{const} = (proj constMatchMX)_i + constMatchMI_i`. -/
def constMatchTotalSM : Fin 3 → ℚ := fun i => projectLRToSM constMatchMX i + constMatchMI i

/-- Exact rational numerator `12π · δτ_X^{const} = c_X · Λ^{const}` and
`12π · δτ_I^{const} = c_I · Λ^{const}` for the `MS̄` constant gauge-boson matching shift. -/
def constShift12PiTauX (c : SO10IntermediateChain) : ℚ :=
  let (cX, _) := thresholdCramerCoeffs 3 (c.deltaBetaEff 3)
  ∑ i : Fin 3, cX i * constMatchTotalSM i

def constShift12PiTauI (c : SO10IntermediateChain) : ℚ :=
  let cI := thresholdCramerTauICoeffs 3 (c.deltaBetaEff 3)
  ∑ i : Fin 3, cI i * constMatchTotalSM i

/-- All `11` viable `210_H` scalar sectors appearing across the `22` `SO(10) G_{3221D}` models
in `so10FamilyModels`, paired with their selected `SO10IntermediateChain`. -/
def all11Viable210Sectors : List (List SO10ScalarTag × SO10IntermediateChain) :=
  [ ([.s16, .s210],         .g3221D_16_no10),
    ([.s16, .s45, .s210],   .g3221D_16_no10),
    ([.s16, .s54, .s210],   .g3221D_16_no10),
    ([.s10, .s16, .s210],   .g3221D_16_real10),
    ([.s16, .s120, .s210],  .g3221D_16_real10),
    ([.s126b, .s210],       .g3221D_126_cx10),
    ([.s16, .s126b, .s210], .g3221D_126_cx10),
    ([.s126b, .s45, .s210], .g3221D_126_cx10),
    ([.s126b, .s54, .s210], .g3221D_126_cx10),
    ([.s10, .s126b, .s210], .g3221D_126_real10),
    ([.s126b, .s120, .s210],.g3221D_126_real10) ]

/-- Sum of `|∂(log₁₀ M_X)/∂(log₁₀(M_k/μ))|` across heavy physical scalars with exact D-parity
pairing at `M_X` plus heavy scalars at `M_I` (degenerate heavy gauge bosons `M_V = μ`). -/
def maxRespScalarDParityX (tags : List SO10ScalarTag) (c : SO10IntermediateChain) : ℚ :=
  let grps := groupByDParity (heavyMXScalarsOfSector tags c)
  let sMX := (grps.map fun g =>
    |linRespX c 1 (fun i => (g.map fun m => projectLRToSM m.s2Real i).sum)|).sum
  let sMI := ((heavyMIScalarsOfChain c).map fun m => |linRespX c 1 m.s2RealSM|).sum
  sMX + sMI

/-- Sum of `|∂(log₁₀ M_X)/∂(log₁₀(M_k/μ))|` across unpaired heavy physical scalars at `M_X` and `M_I`. -/
def maxRespScalarUnpairedX (tags : List SO10ScalarTag) (c : SO10IntermediateChain) : ℚ :=
  let sMX := ((heavyMXScalarsOfSector tags c).map fun m => |linRespX c 1 (projectLRToSM m.s2Real)|).sum
  let sMI := ((heavyMIScalarsOfChain c).map fun m => |linRespX c 1 m.s2RealSM|).sum
  sMX + sMI

/-- Magnitude of the linear response of the leptoquark heavy vector `V_{311} = (3, 1, 1, +4/3)_C`
relative to `M_X ≡ M_{V(3,2,2)}` (`M_I ≡ M_{W_R}`). -/
def respRelGaugeV311X (c : SO10IntermediateChain) : ℚ :=
  |linRespX c (-21) (projectLRToSM (G3221Multiplet.s2Real ⟨.r3, .r1, .r1, 4 / 3, false⟩))|

/-- Sum of `|∂(log₁₀ M_X)/∂(log₁₀(M_V/μ))|` across ALL heavy gauge bosons `(V_{322}, V_{311}, W_R)`. -/
def maxRespAllVectorsX (c : SO10IntermediateChain) : ℚ :=
  ((heavyVectorsMX.map fun v => |linRespX c (-21) (projectLRToSM v.s2Real)|).sum) +
  ((heavyVectorsMI.map fun v => |linRespX c (-21) v.s2RealSM|).sum)

/-- Sum of `|∂(log₁₀ M_I)/∂(log₁₀(M_k/μ))|` across D-parity-paired heavy scalars at `M_X` and `M_I`. -/
def maxRespScalarDParityI (tags : List SO10ScalarTag) (c : SO10IntermediateChain) : ℚ :=
  let grps := groupByDParity (heavyMXScalarsOfSector tags c)
  let sMX := (grps.map fun g =>
    |linRespI c 1 (fun i => (g.map fun m => projectLRToSM m.s2Real i).sum)|).sum
  let sMI := ((heavyMIScalarsOfChain c).map fun m => |linRespI c 1 m.s2RealSM|).sum
  sMX + sMI

/-! ## 5. Certified Group-Theory & Weinberg–Hall Structural Theorems -/

/-- **Complete Degenerate `SO(10)` Multiplet Zero-Shift Theorem:**
For EVERY `SO(10)` scalar irrep `t ∈ allSO10Scalars` and EVERY `G_{3221D}` chain `c`, assigning a
common degenerate mass to all fragments of `t` shifts `log₁₀ M_X` and `log₁₀ M_I` by **zero**
identically (only mass *splittings* between distinct `G_{3221D}` fragments move `M_X` or `M_I`). -/
theorem complete_degenerate_so10_multiplet_zero_shift :
    ∀ t ∈ allSO10Scalars, ∀ c ∈ allG3221DChains,
      let s2Tot : Fin 3 → ℚ := fun i =>
        ((so10PhysG3221 t).map fun m => projectLRToSM m.s2Real i).sum
      linRespX c 1 s2Tot = 0 ∧ linRespI c 1 s2Tot = 0 := by
  decide +kernel

/-- **Exact `MS̄` Constant Gauge-Matching Telescoping Theorem:**
1. At `M_X`, `constMatchMX = (5, 6, 6, 8) = C₂(SO(10)) - C₂(G_a)` for `G_{3221D}` (`30` broken
   generators in `V_{322} ⊕ V_{311}`).
2. At `M_I`, `constMatchMI = (6/5, 0, 0)` (`3` broken generators in `W_R^±, Z_R`).
3. Combining both steps telescopes identically to `constMatchTotalSM = (8, 6, 5) = C₂(SO(10)) - C₂(G_i)`,
   producing positive exact rational constant shifts `constShift12PiTauX = 6/23, 138/527, 13/49, 9/34`
   (`δ log₁₀ M_X ≈ +0.019` decades across all 4 chains). -/
theorem constant_gauge_matching_telescopes :
    (∀ a : Fin 4, constMatchMX a = (![5, 6, 6, 8] : Fin 4 → ℚ) a) ∧
    (∀ i : Fin 3, constMatchMI i = (![6 / 5, 0, 0] : Fin 3 → ℚ) i) ∧
    (∀ i : Fin 3, constMatchTotalSM i = (![8, 6, 5] : Fin 3 → ℚ) i) ∧
    constShift12PiTauX .g3221D_16_no10 = 6 / 23 ∧
    constShift12PiTauX .g3221D_16_real10 = 138 / 527 ∧
    constShift12PiTauX .g3221D_126_cx10 = 13 / 49 ∧
    constShift12PiTauX .g3221D_126_real10 = 9 / 34 ∧
    (∀ c ∈ allG3221DChains, 0 < constShift12PiTauX c ∧ 0 < constShift12PiTauI c) := by
  refine ⟨fun a => by fin_cases a <;> decide +kernel,
    fun i => by fin_cases i <;> decide +kernel,
    fun i => by fin_cases i <;> decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- **Exact RG Scale-Invariance & Real-DOF Conservation Sum Rules Across ALL 11 Scalar Sectors:**
For EVERY ONE of the `11` viable `210_H` scalar sectors (`all11Viable210Sectors`, covering all `22`
`SO(10) G_{3221D}` models):
1. Real scalar degrees of freedom are conserved identically at `M_X` (`heavy + 30 Goldstones +
   light G_{3221D} = total SO(10) scalar dofs`) and at `M_I` (`heavy + 3 Goldstones + 4 SM Higgs =
   light G_{3221D} dofs`).
2. Summing the Weinberg–Hall linear responses over ALL heavy vectors + ALL heavy scalars at `M_X`
   equals **identically `(-1, 0)`** in `(log₁₀ M_X, log₁₀ M_I)`; summing at `M_I` equals
   **identically `(0, -1)`** — certifying zero missing multiplets, zero double-counted Goldstones,
   and exact normalization of every spin coefficient!
3. Every heavy `126̄_H` sector has `S_D ≥ 193/100` (over `1.93` decades per decade of splitting!),
   and heavy `126̄_H` alone carries real-component `SU(3)` Dynkin sum `70` (`> 4.2` units in
   `α₃⁻¹` at `R = 10`!). -/
theorem rg_scale_invariance_sum_rules_all_11_sectors :
    (all11Viable210Sectors.length = 11) ∧
    (∀ sc ∈ all11Viable210Sectors,
      let (tags, c) := sc
      let hX := heavyMXScalarsOfSector tags c
      let hI := heavyMIScalarsOfChain c
      let lI := lightG3221ScalarsOfChain c
      let totDofs := (tags.map fun t => if so10TagIsReal t then (so10TagParentIrrep t).dim else 2 * (so10TagParentIrrep t).dim).sum
      (hX.map G3221Multiplet.realDofs).sum + 30 + (lI.map G3221Multiplet.realDofs).sum = totDofs ∧
      (hI.map SMMultiplet.realDofs).sum + 3 + 4 = (lI.map G3221Multiplet.realDofs).sum ∧
      (hX.map fun m => linRespX c 1 (projectLRToSM m.s2Real)).sum +
        (heavyVectorsMX.map fun v => linRespX c (-21) (projectLRToSM v.s2Real)).sum = -1 ∧
      (hX.map fun m => linRespI c 1 (projectLRToSM m.s2Real)).sum +
        (heavyVectorsMX.map fun v => linRespI c (-21) (projectLRToSM v.s2Real)).sum = 0 ∧
      (hI.map fun m => linRespX c 1 m.s2RealSM).sum +
        (heavyVectorsMI.map fun v => linRespX c (-21) v.s2RealSM).sum = 0 ∧
      (hI.map fun m => linRespI c 1 m.s2RealSM).sum +
        (heavyVectorsMI.map fun v => linRespI c (-21) v.s2RealSM).sum = -1 ∧
      maxRespScalarDParityX tags c ≤ maxRespScalarUnpairedX tags c ∧
      0 < maxRespScalarDParityX tags c ∧
      0 < maxRespScalarDParityI tags c) ∧
    (∀ sc ∈ all11Viable210Sectors,
      sc.1.contains .s126b → 193 / 100 ≤ maxRespScalarDParityX sc.1 sc.2) ∧
    (((so10PhysG3221 .s126b).map fun m => m.s2Real 0).sum = 70) := by
  decide +kernel

end EverythingIsALie.Occam.SO10ThresholdsAndBTau
