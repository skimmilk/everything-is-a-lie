/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Topology.DiracEta.SphereMonopoleDiracIndex
import EverythingIsALie.Topology.Cobordism.CP2HarmonicBranching
import EverythingIsALie.Topology.DiracEta.VanDerBlijSpinCIndex
import EverythingIsALie.Topology.AdamsBordism.CyclicClassifyingHomologyAndWu

/-!
# 4D `ℂℙ² = SU(3)/S(U(2) × U(1))` `Spinᶜ` Dirac Spectrum and Atiyah–Singer Index Theorem

Constructs the explicit `SU(3)`-equivariant chiral `Spinᶜ` Dirac operators `diracCP2Plus m p q`,
`diracCP2Minus m p q`, and full `diracCP2Full m p q` on `ℂℙ²` for every `Spinᶜ` structure
`c = 2m + 1` (`m ∈ ℤ`), proves the exact 4D Parthasarathy formula
`D_{2m+1}² = (4(p² + pq + q² + 3p + 3q) - (2m + 1)² + 9) / 12 · id`, proves exact kernel
dimensions `dim ker D⁺ = m(m + 1)/2` and `dim ker D⁻ = 0`, bridges directly to
`VanDerBlij.spinCIndex VanDerBlij.cp2Form ![2 * m + 1]` and `BordismHomology.cp_spin_iff`, proves
exact 4D McKean–Singer heat-kernel supertrace cancellation, and packages both 2D `S²` and 4D `ℂℙ²`
theorems in `sphere_and_cp2_dirac_index_master`.
-/

namespace EverythingIsALie.Topology.HomogeneousDiracIndex
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open scoped Matrix BigOperators
open LieAlgebra EverythingIsALie.Lie EverythingIsALie.Lie.SL3AllIrredsBridge
open EverythingIsALie.Topology.VanDerBlij EverythingIsALie.Topology.BordismHomology

attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

/-! ### 1. `ℂℙ²` `Spinᶜ` Characteristic Quantization (`w₂ = 1`) and Van der Blij Bridge -/

/-- `ℂℙ²` is not Spin (`w₂(ℂℙ²) = c₁(ℂℙ²) mod 2 = 1 ≠ 0`), via `BordismHomology.cp_spin_iff`. -/
theorem cp2_not_spin : ((cpChern 2 1 : ℤ) : ZMod 2) = 1 ∧ ((cpChern 2 1 : ℤ) : ZMod 2) ≠ 0 :=
  ⟨cp2_characteristic_numbers.2.2.2.2, fun h => absurd ((cp_spin_iff 2 (by decide)).mp h) (by decide)⟩

/-- A vector `![c]` is characteristic for `cp2Form = ⟨1⟩` iff `c` is odd (`c = 2m + 1`). -/
theorem cp2Form_char_iff (c : ℤ) : IsCharacteristic cp2Form ![c] ↔ Odd c := by
  constructor
  · intro h
    have h1 : (1 : ℤ) = c % 2 := by simpa [dotProduct, Matrix.mulVec, cp2Form, Fin.sum_univ_one] using h ![1]
    rcases Int.even_or_odd c with ⟨k, rfl⟩ | ho; · omega
    · exact ho
  · rintro ⟨m, rfl⟩ x
    simp only [dotProduct, Matrix.mulVec, cp2Form, Fin.sum_univ_one, Matrix.cons_val_zero, one_mul]
    rcases Int.even_or_odd (x 0) with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk, show (k + k) * (k + k) = 2 * (2 * k * k) by ring, show (k + k) * (2 * m + 1) = 2 * (k * (2 * m + 1)) by ring]; omega
    · rw [hk, show (2 * k + 1) * (2 * k + 1) = 2 * (2 * k * k + 2 * k) + 1 by ring, show (2 * k + 1) * (2 * m + 1) = 2 * (2 * k * m + k + m) + 1 by ring]; omega

/-- Exact closed form for `VanDerBlij.spinCIndex cp2Form ![2 * m + 1]` for every `m : ℤ`. -/
theorem cp2Form_spinCIndex_formula (m : ℤ) :
    spinCIndex cp2Form ![2 * m + 1] = m * (m + 1) / 2 ∧
    spinCIndex cp2Form ![2 * m + 1] = ((2 * m + 1) ^ 2 - 1) / 8 ∧
    2 * spinCIndex cp2Form ![2 * m + 1] = m * (m + 1) := by
  have hdef : spinCIndex cp2Form ![2 * m + 1] = ((2 * m + 1) ^ 2 - 1) / 8 := by
    rw [spinCIndex, cp2Form_signature]; simp only [dotProduct, Matrix.mulVec, cp2Form, Fin.sum_univ_one, Matrix.cons_val_zero, one_mul]; ring_nf
  have h2 : (2 : ℤ) ∣ m * (m + 1) := by
    rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (2 * k + 1), by ring⟩
    · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
  have h2eq : 2 * (m * (m + 1) / 2) = m * (m + 1) := Int.mul_ediv_cancel' h2
  have h8 : 8 * (m * (m + 1) / 2) = (2 * m + 1) ^ 2 - 1 := by linarith
  have hmul : spinCIndex cp2Form ![2 * m + 1] = m * (m + 1) / 2 := by rw [hdef, ← h8, Int.mul_ediv_cancel_left _ (by norm_num)]
  exact ⟨hmul, hdef, by rw [hmul]; exact h2eq⟩

/-! ### 2. `SU(3)`-Equivariant `Spinᶜ` Chiral Dirac Operator & 4D Parthasarathy Formula -/

/-- Exact 4D Parthasarathy eigenvalue squared `Λ(p, q, 2m + 1)` on `ℂℙ²`. -/
def cp2DiracEigSq (m : ℤ) (p q : ℕ) : ℂ :=
  (4 * ((p : ℂ) ^ 2 + (p : ℂ) * (q : ℂ) + (q : ℂ) ^ 2 + 3 * (p : ℂ) + 3 * (q : ℂ)) - ((2 * (m : ℂ) + 1) ^ 2 - 9)) / 12

/-- Positive- and negative-chirality `U(2)`-multiplicity and `SU(3)`-isotypic spinor spaces on `ℂℙ²`. -/
abbrev CP2PosMult (m : ℤ) (p q : ℕ) : Type _ := cp2SingletSpace p q (2 * m - 2) × cp2SingletSpace p q (2 * m + 4)
abbrev CP2NegMult (m : ℤ) (p q : ℕ) : Type _ := cp2DoubletHWSpace p q (2 * m + 1)
abbrev CP2PosSector (m : ℤ) (p q : ℕ) : Type _ := CP2PosMult m p q →ₗ[ℂ] SL3Harmonic p q
abbrev CP2NegSector (m : ℤ) (p q : ℕ) : Type _ := CP2NegMult m p q →ₗ[ℂ] SL3Harmonic p q

private lemma lie_apply_comm {p q : ℕ} (A B : SL3) (v : SL3Harmonic p q) :
    sl3HarmonicRep p q A (sl3HarmonicRep p q B v) = sl3HarmonicRep p q B (sl3HarmonicRep p q A v) + sl3HarmonicRep p q ⁅A, B⁆ v := by
  have h := LinearMap.congr_fun ((sl3HarmonicRep p q).map_lie' (x := A) (y := B)) v
  change sl3HarmonicRep p q ⁅A, B⁆ v = sl3HarmonicRep p q A (sl3HarmonicRep p q B v) - sl3HarmonicRep p q B (sl3HarmonicRep p q A v) at h; rw [h]; abel

/-- Coset root-vector Dirac intertwining maps between `CP2PosMult m p q` and `CP2NegMult m p q`. -/
def cp2MultToNeg (m : ℤ) (p q : ℕ) : CP2PosMult m p q →ₗ[ℂ] CP2NegMult m p q :=
  let ρ := sl3HarmonicRep p q
  { toFun := fun pq => ⟨ρ sl3E02 pq.1.1 + ρ sl3E21 pq.2.1, by
      obtain ⟨hH02, _, _, hH21, _, hY02, _, _, hY21, _, _, h0102, _, _, h0121, h1002, h1012, h1020, h1021, _, _, _, _, _⟩ := sl3_brackets
      have h1 := pq.1.2; have h2 := pq.2.2; refine ⟨?_, ?_, ?_, ?_⟩
      · rw [map_add, lie_apply_comm sl3H01 sl3E02, lie_apply_comm sl3H01 sl3E21, h1.1, h2.1, map_zero, map_zero, zero_add, zero_add, hH02, hH21]
      · rw [map_add, lie_apply_comm sl3E01 sl3E02, lie_apply_comm sl3E01 sl3E21, h1.2.1, h2.2.1, map_zero, map_zero, zero_add, zero_add, h0102, h0121, map_zero]; simp
      · rw [map_add, lie_apply_comm sl3E10 sl3E02, lie_apply_comm sl3E10 sl3E21, h1.2.2.1, h2.2.2.1, map_zero, map_zero, zero_add, zero_add,
          h1002, h1021, map_neg, LinearMap.neg_apply, map_add, map_neg, lie_apply_comm sl3E10 sl3E12, lie_apply_comm sl3E10 sl3E20,
          h1.2.2.1, h2.2.2.1, map_zero, map_zero, zero_add, zero_add, h1012, h1020, map_zero]; simp
      · rw [map_add, lie_apply_comm sl3Y sl3E02, lie_apply_comm sl3Y sl3E21, h1.2.2.2, h2.2.2.2, map_smul, map_smul, hY02, hY21,
          map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, ← add_smul, ← add_smul, smul_add]; congr 1 <;> (congr 1; push_cast; ring)⟩
    map_add' := fun _ _ => Subtype.ext (by simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add]; abel)
    map_smul' := fun _ _ => Subtype.ext (by simp [smul_add]) }

private lemma doublet_E10_weights {p q : ℕ} {y : ℤ} {v : SL3Harmonic p q} (hv : v ∈ cp2DoubletHWSpace p q y) :
    sl3HarmonicRep p q sl3H01 (sl3HarmonicRep p q sl3E10 v) = -(sl3HarmonicRep p q sl3E10 v) ∧
    sl3HarmonicRep p q sl3Y (sl3HarmonicRep p q sl3E10 v) = (y : ℂ) • sl3HarmonicRep p q sl3E10 v := by
  have hbr := sl3_brackets
  exact ⟨by rw [lie_apply_comm sl3H01 sl3E10, hv.1, hbr.2.2.2.2.1, map_smul, LinearMap.smul_apply]; module,
    by rw [lie_apply_comm sl3Y sl3E10, hv.2.2.2, map_smul, hbr.2.2.2.2.2.2.2.2.2.1, map_zero, LinearMap.zero_apply, add_zero]⟩

def cp2MultToPos (m : ℤ) (p q : ℕ) : CP2NegMult m p q →ₗ[ℂ] CP2PosMult m p q :=
  let ρ := sl3HarmonicRep p q
  { toFun := fun v =>
      let hw := doublet_E10_weights v.2
      (⟨ρ sl3E20 v.1 + ρ sl3E21 (ρ sl3E10 v.1), by
        obtain ⟨_, _, hH20, hH21, _, _, _, hY20, hY21, _, h0110, _, _, h0120, h0121, _, _, h1020, h1021, _, _, _, _, _⟩ := sl3_brackets
        have hv := v.2; refine ⟨?_, ?_, ?_, ?_⟩
        · rw [map_add, lie_apply_comm sl3H01 sl3E20, lie_apply_comm sl3H01 sl3E21, hv.1, hw.1, map_neg, hH20, hH21, map_neg, LinearMap.neg_apply]; abel
        · rw [map_add, lie_apply_comm sl3E01 sl3E20, lie_apply_comm sl3E01 sl3E21, hv.2.1, map_zero, zero_add, h0120, h0121, map_neg, map_zero,
            LinearMap.neg_apply, LinearMap.zero_apply, add_zero, lie_apply_comm sl3E01 sl3E10, hv.2.1, map_zero, zero_add, h0110, hv.1]; abel
        · rw [map_add, lie_apply_comm sl3E10 sl3E20, lie_apply_comm sl3E10 sl3E21, hv.2.2.1, map_zero, zero_add, h1020, h1021, map_zero, map_neg, LinearMap.zero_apply, LinearMap.neg_apply]; abel
        · rw [map_add, lie_apply_comm sl3Y sl3E20, lie_apply_comm sl3Y sl3E21, hv.2.2.2, hw.2, map_smul, map_smul, hY20, hY21, map_smul, map_smul,
            LinearMap.smul_apply, LinearMap.smul_apply, ← add_smul, ← add_smul, smul_add]; congr 1 <;> (congr 1; push_cast; ring)⟩,
       ⟨ρ sl3E12 v.1 - ρ sl3E02 (ρ sl3E10 v.1), by
        obtain ⟨hH02, hH12, _, _, _, hY02, hY12, _, _, _, h0110, h0102, h0112, _, _, h1002, h1012, _, _, _, _, _, _, _⟩ := sl3_brackets
        have hv := v.2; refine ⟨?_, ?_, ?_, ?_⟩
        · rw [map_sub, lie_apply_comm sl3H01 sl3E12, lie_apply_comm sl3H01 sl3E02, hv.1, hw.1, map_neg, hH12, hH02, map_neg, LinearMap.neg_apply]; abel
        · rw [map_sub, lie_apply_comm sl3E01 sl3E12, lie_apply_comm sl3E01 sl3E02, hv.2.1, map_zero, zero_add, h0112, h0102, map_zero,
            LinearMap.zero_apply, add_zero, lie_apply_comm sl3E01 sl3E10, hv.2.1, map_zero, zero_add, h0110, hv.1]; abel
        · rw [map_sub, lie_apply_comm sl3E10 sl3E12, lie_apply_comm sl3E10 sl3E02, hv.2.2.1, map_zero, zero_add, h1012, h1002, map_zero, LinearMap.zero_apply]; abel
        · rw [map_sub, lie_apply_comm sl3Y sl3E12, lie_apply_comm sl3Y sl3E02, hv.2.2.2, hw.2, map_smul, map_smul, hY12, hY02, map_smul, map_smul,
            LinearMap.smul_apply, LinearMap.smul_apply, ← add_smul, ← add_smul, smul_sub]; congr 1 <;> (congr 1; push_cast; ring)⟩)
    map_add' := fun _ _ => Prod.ext (Subtype.ext (by simp; abel)) (Subtype.ext (by simp; abel))
    map_smul' := fun _ _ => Prod.ext (Subtype.ext (by simp [smul_add])) (Subtype.ext (by simp [smul_sub])) }

private lemma sl3_coset_comm {p q : ℕ} (x : SL3Harmonic p q) :
    sl3HarmonicRep p q sl3E02 (sl3HarmonicRep p q sl3E20 x) + sl3HarmonicRep p q sl3E12 (sl3HarmonicRep p q sl3E21 x) =
      sl3HarmonicRep p q sl3E20 (sl3HarmonicRep p q sl3E02 x) + sl3HarmonicRep p q sl3E21 (sl3HarmonicRep p q sl3E12 x) +
        sl3HarmonicRep p q sl3Y x := by
  have hbr := sl3_brackets
  rw [lie_apply_comm sl3E02 sl3E20, lie_apply_comm sl3E12 sl3E21,
    hbr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hbr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    map_smul, map_smul, map_add, map_add, map_neg]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.neg_apply]; module

private lemma singlet_casimir_pair {p q : ℕ} {y : ℤ} {x : SL3Harmonic p q} (hx : x ∈ cp2SingletSpace p q y) :
    sl3HarmonicRep p q sl3E20 (sl3HarmonicRep p q sl3E02 x) + sl3HarmonicRep p q sl3E21 (sl3HarmonicRep p q sl3E12 x) =
      (((2 / 3 : ℂ) * ((p : ℂ) ^ 2 + (p : ℂ) * (q : ℂ) + (q : ℂ) ^ 2 + 3 * (p : ℂ) + 3 * (q : ℂ)) - (1 / 6 : ℂ) * (y : ℂ) ^ 2 - (y : ℂ)) / 2) • x ∧
    sl3HarmonicRep p q sl3E02 (sl3HarmonicRep p q sl3E20 x) + sl3HarmonicRep p q sl3E12 (sl3HarmonicRep p q sl3E21 x) =
      (((2 / 3 : ℂ) * ((p : ℂ) ^ 2 + (p : ℂ) * (q : ℂ) + (q : ℂ) ^ 2 + 3 * (p : ℂ) + 3 * (q : ℂ)) - (1 / 6 : ℂ) * (y : ℂ) ^ 2 + (y : ℂ)) / 2) • x := by
  have hcas := LinearMap.congr_fun (sl3CasimirOp_eq p q) x
  simp only [sl3CasimirOp, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, LinearMap.id_apply,
    hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, map_zero, map_smul, smul_zero, zero_add, add_zero, smul_smul] at hcas
  have h2 := sl3_coset_comm x; rw [hx.2.2.2] at h2
  let c : ℂ := (2 / 3 : ℂ) * ((p : ℂ) ^ 2 + (p : ℂ) * (q : ℂ) + (q : ℂ) ^ 2 + 3 * (p : ℂ) + 3 * (q : ℂ))
  have hcas' : ((1 / 6 : ℂ) * (y : ℂ) ^ 2) • x + (sl3HarmonicRep p q sl3E02 (sl3HarmonicRep p q sl3E20 x) + sl3HarmonicRep p q sl3E12 (sl3HarmonicRep p q sl3E21 x)) +
      (sl3HarmonicRep p q sl3E20 (sl3HarmonicRep p q sl3E02 x) + sl3HarmonicRep p q sl3E21 (sl3HarmonicRep p q sl3E12 x)) = c • x := by rw [← hcas, sq]; abel
  have hsum : (2 : ℂ) • (sl3HarmonicRep p q sl3E20 (sl3HarmonicRep p q sl3E02 x) + sl3HarmonicRep p q sl3E21 (sl3HarmonicRep p q sl3E12 x)) +
      ((1 / 6 : ℂ) * (y : ℂ) ^ 2) • x + (y : ℂ) • x = c • x := by rw [← hcas', h2]; module
  have hA : (2 : ℂ) • (sl3HarmonicRep p q sl3E20 (sl3HarmonicRep p q sl3E02 x) + sl3HarmonicRep p q sl3E21 (sl3HarmonicRep p q sl3E12 x)) =
      (c - (1 / 6 : ℂ) * (y : ℂ) ^ 2 - (y : ℂ)) • x := by rw [eq_sub_iff_add_eq.mpr (eq_sub_iff_add_eq.mpr hsum)]; module
  have hA' : sl3HarmonicRep p q sl3E20 (sl3HarmonicRep p q sl3E02 x) + sl3HarmonicRep p q sl3E21 (sl3HarmonicRep p q sl3E12 x) =
      ((c - (1 / 6 : ℂ) * (y : ℂ) ^ 2 - (y : ℂ)) / 2) • x :=
    smul_right_injective (SL3Harmonic p q) (two_ne_zero : (2 : ℂ) ≠ 0) (by show (2 : ℂ) • _ = (2 : ℂ) • _; rw [hA, smul_smul]; congr 1; ring)
  exact ⟨hA', by rw [h2, hA', ← add_smul]; congr 1; ring⟩

private lemma cp2Mult_pos_neg_fst (m : ℤ) (p q : ℕ) (P : cp2SingletSpace p q (2 * m - 2)) (Q : cp2SingletSpace p q (2 * m + 4)) :
    let ρ := sl3HarmonicRep p q
    ρ sl3E20 (ρ sl3E02 P.1 + ρ sl3E21 Q.1) + ρ sl3E21 (ρ sl3E10 (ρ sl3E02 P.1 + ρ sl3E21 Q.1)) = cp2DiracEigSq m p q • P.1 := by
  intro ρ; have hbr := sl3_brackets; have hP := P.2; have hQ := Q.2
  have hcross : ρ sl3E20 (ρ sl3E21 Q.1) + ρ sl3E21 (ρ sl3E10 (ρ sl3E21 Q.1)) = 0 := by
    rw [lie_apply_comm sl3E10 sl3E21, hQ.2.2.1, map_zero, zero_add, hbr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      map_neg, LinearMap.neg_apply, map_neg, lie_apply_comm sl3E20 sl3E21, hbr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, map_zero, LinearMap.zero_apply, add_zero, add_neg_cancel]
  have hdiag : ρ sl3E20 (ρ sl3E02 P.1) + ρ sl3E21 (ρ sl3E10 (ρ sl3E02 P.1)) = ρ sl3E20 (ρ sl3E02 P.1) + ρ sl3E21 (ρ sl3E12 P.1) := by
    rw [lie_apply_comm sl3E10 sl3E02, hP.2.2.1, map_zero, zero_add, hbr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  rw [map_add, map_add, map_add, add_add_add_comm, hcross, add_zero, hdiag, (singlet_casimir_pair hP).1]; congr 1; rw [cp2DiracEigSq]; push_cast; ring

private lemma cp2Mult_pos_neg_snd (m : ℤ) (p q : ℕ) (P : cp2SingletSpace p q (2 * m - 2)) (Q : cp2SingletSpace p q (2 * m + 4)) :
    let ρ := sl3HarmonicRep p q
    ρ sl3E12 (ρ sl3E02 P.1 + ρ sl3E21 Q.1) - ρ sl3E02 (ρ sl3E10 (ρ sl3E02 P.1 + ρ sl3E21 Q.1)) = cp2DiracEigSq m p q • Q.1 := by
  intro ρ; have hbr := sl3_brackets; have hP := P.2; have hQ := Q.2
  have hcross : ρ sl3E12 (ρ sl3E02 P.1) - ρ sl3E02 (ρ sl3E10 (ρ sl3E02 P.1)) = 0 := by
    rw [lie_apply_comm sl3E10 sl3E02, hP.2.2.1, map_zero, zero_add, hbr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      lie_apply_comm sl3E02 sl3E12, hbr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, map_zero, LinearMap.zero_apply, add_zero, sub_self]
  have hdiag : ρ sl3E12 (ρ sl3E21 Q.1) - ρ sl3E02 (ρ sl3E10 (ρ sl3E21 Q.1)) = ρ sl3E02 (ρ sl3E20 Q.1) + ρ sl3E12 (ρ sl3E21 Q.1) := by
    rw [lie_apply_comm sl3E10 sl3E21, hQ.2.2.1, map_zero, zero_add, hbr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, map_neg, LinearMap.neg_apply, map_neg]; abel
  rw [map_add, map_add, map_add, add_sub_add_comm, hcross, zero_add, hdiag, (singlet_casimir_pair hQ).2]; congr 1; rw [cp2DiracEigSq]; push_cast; ring

private lemma cp2Mult_pos_neg (m : ℤ) (p q : ℕ) :
    cp2MultToPos m p q ∘ₗ cp2MultToNeg m p q = cp2DiracEigSq m p q • LinearMap.id :=
  LinearMap.ext fun ⟨P, Q⟩ => Prod.ext (Subtype.ext (cp2Mult_pos_neg_fst m p q P Q)) (Subtype.ext (cp2Mult_pos_neg_snd m p q P Q))

private lemma cp2Mult_neg_pos (m : ℤ) (p q : ℕ) :
    cp2MultToNeg m p q ∘ₗ cp2MultToPos m p q = cp2DiracEigSq m p q • LinearMap.id := by
  let ρ := sl3HarmonicRep p q
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h0110, _, _, _, _, _, _, _, _, _, _, h0221, h0220, h1221⟩ := sl3_brackets
  apply LinearMap.ext; intro v; apply Subtype.ext; have hv := v.2
  change (ρ sl3E02 (ρ sl3E20 v.1 + ρ sl3E21 (ρ sl3E10 v.1)) + ρ sl3E21 (ρ sl3E12 v.1 - ρ sl3E02 (ρ sl3E10 v.1))) = cp2DiracEigSq m p q • v.1
  have hE0110 : ρ sl3E01 (ρ sl3E10 v.1) = v.1 := by rw [lie_apply_comm sl3E01 sl3E10, hv.2.1, map_zero, zero_add, h0110, hv.1]
  rw [map_add, map_sub, lie_apply_comm sl3E02 sl3E21, h0221, hE0110,
    show ρ sl3E02 (ρ sl3E20 v.1) + (ρ sl3E21 (ρ sl3E02 (ρ sl3E10 v.1)) + v.1) +
        (ρ sl3E21 (ρ sl3E12 v.1) - ρ sl3E21 (ρ sl3E02 (ρ sl3E10 v.1))) = ρ sl3E02 (ρ sl3E20 v.1) + ρ sl3E21 (ρ sl3E12 v.1) + v.1 by abel]
  have hcV := LinearMap.congr_fun (sl3CasimirOp_eq p q) v.1
  have h2002v : ρ sl3E20 (ρ sl3E02 v.1) = ρ sl3E02 (ρ sl3E20 v.1) - ((1 / 2 : ℂ) * (1 + ((2 * m + 1 : ℤ) : ℂ))) • v.1 := by
    have hc := lie_apply_comm sl3E02 sl3E20 v.1; rw [h0220, map_smul, map_add, LinearMap.smul_apply, LinearMap.add_apply, hv.1, hv.2.2.2] at hc; rw [hc]; module
  have h1221v : ρ sl3E12 (ρ sl3E21 v.1) = ρ sl3E21 (ρ sl3E12 v.1) + ((1 / 2 : ℂ) * (-1 + ((2 * m + 1 : ℤ) : ℂ))) • v.1 := by
    have hc := lie_apply_comm sl3E12 sl3E21 v.1; rw [h1221, map_smul, map_add, map_neg, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.neg_apply, hv.1, hv.2.2.2] at hc; rw [hc]; module
  simp only [sl3CasimirOp, LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, LinearMap.id_apply, hv.1, hv.2.1, hv.2.2.2, map_zero, map_smul, add_zero, smul_smul] at hcV
  change (1 / 2 : ℂ) • v.1 + ((1 / 6 : ℂ) * (((2 * m + 1 : ℤ) : ℂ) * ((2 * m + 1 : ℤ) : ℂ))) • v.1 +
    ρ sl3E01 (ρ sl3E10 v.1) + (ρ sl3E02 (ρ sl3E20 v.1) + ρ sl3E20 (ρ sl3E02 v.1)) + (ρ sl3E12 (ρ sl3E21 v.1) + ρ sl3E21 (ρ sl3E12 v.1)) = _ at hcV
  rw [hE0110, h2002v, h1221v] at hcV
  have h2x : (2 : ℂ) • (ρ sl3E02 (ρ sl3E20 v.1) + ρ sl3E21 (ρ sl3E12 v.1) + v.1) = ((2 : ℂ) * cp2DiracEigSq m p q) • v.1 := by
    have hstep : (2 : ℂ) • (ρ sl3E02 (ρ sl3E20 v.1) + ρ sl3E21 (ρ sl3E12 v.1) + v.1) =
        ((2 / 3 : ℂ) * ((p : ℂ) ^ 2 + (p : ℂ) * (q : ℂ) + (q : ℂ) ^ 2 + 3 * (p : ℂ) + 3 * (q : ℂ)) -
          (1 / 2 : ℂ) - (1 / 6 : ℂ) * (((2 * m + 1 : ℤ) : ℂ) * ((2 * m + 1 : ℤ) : ℂ)) - 1 +
          (1 / 2 : ℂ) * (1 + ((2 * m + 1 : ℤ) : ℂ)) - (1 / 2 : ℂ) * (-1 + ((2 * m + 1 : ℤ) : ℂ)) + 2) • v.1 := by
      simp only [add_smul, sub_smul]; rw [← hcV]; module
    rw [hstep]; congr 1; rw [cp2DiracEigSq]; push_cast; ring
  exact smul_right_injective (SL3Harmonic p q) (two_ne_zero : (2 : ℂ) ≠ 0) (by show (2 : ℂ) • _ = (2 : ℂ) • _; rw [h2x, mul_smul])

/-- Explicit `SU(3)`-equivariant chiral `Spinᶜ` Dirac operators `D⁺_{2m+1}`, `D⁻_{2m+1}`, and full `D_{2m+1}`. -/
def diracCP2Plus (m : ℤ) (p q : ℕ) : CP2PosSector m p q →ₗ[ℂ] CP2NegSector m p q :=
  ⟨⟨fun f => f.comp (cp2MultToPos m p q), fun _ _ => LinearMap.ext fun _ => rfl⟩, fun _ _ => LinearMap.ext fun _ => rfl⟩

def diracCP2Minus (m : ℤ) (p q : ℕ) : CP2NegSector m p q →ₗ[ℂ] CP2PosSector m p q :=
  ⟨⟨fun g => g.comp (cp2MultToNeg m p q), fun _ _ => LinearMap.ext fun _ => rfl⟩, fun _ _ => LinearMap.ext fun _ => rfl⟩

def diracCP2Full (m : ℤ) (p q : ℕ) : Module.End ℂ (CP2PosSector m p q × CP2NegSector m p q) :=
  ⟨⟨fun x => (diracCP2Minus m p q x.2, diracCP2Plus m p q x.1), fun _ _ => by simp [Prod.mk_add_mk]⟩, fun _ _ => by simp [Prod.smul_mk]⟩

def cp2PosAction (m : ℤ) (p q : ℕ) (U : CompactSU 3) : Module.End ℂ (CP2PosSector m p q) :=
  ⟨⟨fun f => (su3GroupHarmonicRep p q U).comp f, fun _ _ => LinearMap.ext fun _ => by simp⟩, fun _ _ => LinearMap.ext fun _ => by simp⟩

def cp2NegAction (m : ℤ) (p q : ℕ) (U : CompactSU 3) : Module.End ℂ (CP2NegSector m p q) :=
  ⟨⟨fun g => (su3GroupHarmonicRep p q U).comp g, fun _ _ => LinearMap.ext fun _ => by simp⟩, fun _ _ => LinearMap.ext fun _ => by simp⟩

/-- Exact compact `SU(3)`-equivariance of `diracCP2Plus` and `diracCP2Minus`. -/
theorem diracCP2_equivariant (m : ℤ) (p q : ℕ) (U : CompactSU 3) :
    diracCP2Plus m p q ∘ₗ cp2PosAction m p q U = cp2NegAction m p q U ∘ₗ diracCP2Plus m p q ∧
    diracCP2Minus m p q ∘ₗ cp2NegAction m p q U = cp2PosAction m p q U ∘ₗ diracCP2Minus m p q :=
  ⟨LinearMap.ext fun _ => LinearMap.ext fun _ => rfl, LinearMap.ext fun _ => LinearMap.ext fun _ => rfl⟩

/-- **Exact 4D Parthasarathy Formula on `ℂℙ²`:**
`D⁻ ∘ D⁺ = Λ(p,q,2m+1) · id`, `D⁺ ∘ D⁻ = Λ(p,q,2m+1) · id`, and `D² = Λ(p,q,2m+1) · id`. -/
theorem diracCP2_parthasarathy (m : ℤ) (p q : ℕ) :
    diracCP2Minus m p q ∘ₗ diracCP2Plus m p q = cp2DiracEigSq m p q • LinearMap.id ∧
    diracCP2Plus m p q ∘ₗ diracCP2Minus m p q = cp2DiracEigSq m p q • LinearMap.id ∧
    diracCP2Full m p q * diracCP2Full m p q = cp2DiracEigSq m p q • LinearMap.id := by
  have hmp : diracCP2Minus m p q ∘ₗ diracCP2Plus m p q = cp2DiracEigSq m p q • LinearMap.id :=
    LinearMap.ext fun f => LinearMap.ext fun x => by
      change f ((cp2MultToPos m p q ∘ₗ cp2MultToNeg m p q) x) = cp2DiracEigSq m p q • f x
      rw [cp2Mult_pos_neg, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
  have hpm : diracCP2Plus m p q ∘ₗ diracCP2Minus m p q = cp2DiracEigSq m p q • LinearMap.id :=
    LinearMap.ext fun g => LinearMap.ext fun v => by
      change g ((cp2MultToNeg m p q ∘ₗ cp2MultToPos m p q) v) = cp2DiracEigSq m p q • g v
      rw [cp2Mult_neg_pos, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
  exact ⟨hmp, hpm, LinearMap.ext fun ⟨f, g⟩ => Prod.ext (LinearMap.congr_fun hmp f) (LinearMap.congr_fun hpm g)⟩

/-- Explicit linear equivalence `CP2PosSector m p q ≃ₗ[ℂ] CP2NegSector m p q` on every nonzero-eigenvalue sector. -/
def diracCP2SectorEquiv (m : ℤ) (p q : ℕ) (h : cp2DiracEigSq m p q ≠ 0) :
    CP2PosSector m p q ≃ₗ[ℂ] CP2NegSector m p q :=
  LinearEquiv.ofLinearMap (diracCP2Plus m p q) ((cp2DiracEigSq m p q)⁻¹ • diracCP2Minus m p q)
    (by rw [LinearMap.comp_smul, (diracCP2_parthasarathy m p q).2.1, smul_smul, inv_mul_cancel₀ h, one_smul])
    (by rw [LinearMap.smul_comp, (diracCP2_parthasarathy m p q).1, smul_smul, inv_mul_cancel₀ h, one_smul])

/-! ### 3. Exact Kernels, 4D Atiyah–Singer Index = `VanDerBlij.spinCIndex`, & Master Theorem -/

private lemma cp2DiracEigSq_branch1 {m : ℤ} {p q : ℕ} (h : (q : ℤ) - (p : ℤ) = m - 1) :
    cp2DiracEigSq m p q = (p : ℂ) * ((q : ℂ) + 2) := by
  have hm : (m : ℂ) = (q : ℂ) - (p : ℂ) + 1 := by exact_mod_cast (by omega : m = (q : ℤ) - (p : ℤ) + 1)
  rw [cp2DiracEigSq, hm]; ring

private lemma cp2DiracEigSq_branch2 {m : ℤ} {p q : ℕ} (h : (q : ℤ) - (p : ℤ) = m + 2) :
    cp2DiracEigSq m p q = (q : ℂ) * ((p : ℂ) + 2) := by
  have hm : (m : ℂ) = (q : ℂ) - (p : ℂ) - 2 := by exact_mod_cast (by omega : m = (q : ℤ) - (p : ℤ) - 2)
  rw [cp2DiracEigSq, hm]; ring

private lemma nat_cast_add_two_ne_zero (n : ℕ) : ((n : ℂ) + 2) ≠ 0 := by
  rw [show (n : ℂ) + 2 = ((n + 2 : ℕ) : ℂ) by push_cast; rfl]; exact Nat.cast_ne_zero.mpr (by omega)

private lemma cp2Singlet_subsingleton_of_ne {p q : ℕ} {y : ℤ} (h : y ≠ 2 * ((q : ℤ) - (p : ℤ))) :
    Subsingleton (cp2SingletSpace p q y) := ⟨fun a b => Subtype.ext <| by
  have ha : a.1 = 0 := by by_contra hne; exact h (cp2Singlet_Y_eq a.2 hne)
  have hb : b.1 = 0 := by by_contra hne; exact h (cp2Singlet_Y_eq b.2 hne)
  rw [ha, hb]⟩

private lemma cp2PosSector_subsingleton_of_ne {m : ℤ} {p q : ℕ}
    (h1 : (q : ℤ) - (p : ℤ) ≠ m - 1) (h2 : (q : ℤ) - (p : ℤ) ≠ m + 2) :
    Subsingleton (CP2PosSector m p q) := by
  have := cp2Singlet_subsingleton_of_ne (p := p) (q := q) (y := 2 * m - 2) (by omega)
  have := cp2Singlet_subsingleton_of_ne (p := p) (q := q) (y := 2 * m + 4) (by omega)
  exact ⟨fun _ _ => LinearMap.ext fun x => by rw [show x = 0 from Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _), map_zero, map_zero]⟩

/-- On every `(p, q)` sector and for every `Spinᶜ` structure `c = 2m + 1`, `ker(D⁻_{2m+1}) = 0`. -/
theorem ker_diracCP2Minus_subsingleton (m : ℤ) (p q : ℕ) : Subsingleton (LinearMap.ker (diracCP2Minus m p q)) := by
  have hz : ∀ g : LinearMap.ker (diracCP2Minus m p q), g.1 = 0 := fun g => LinearMap.ext fun v => by
    by_cases hv : v.1 = 0
    · rw [show v = 0 from Subtype.ext hv, map_zero, LinearMap.zero_apply]
    · have hlam : cp2DiracEigSq m p q ≠ 0 := by
        rcases cp2Doublet_Y_cases v.2 hv with ⟨hy, hp⟩ | ⟨hy, hq⟩
        · rw [cp2DiracEigSq_branch1 (by omega)]; exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (nat_cast_add_two_ne_zero q)
        · rw [cp2DiracEigSq_branch2 (by omega)]; exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (nat_cast_add_two_ne_zero p)
      have hcomp := LinearMap.congr_fun (diracCP2_parthasarathy m p q).2.1 g.1
      have hg : diracCP2Minus m p q g.1 = 0 := g.2
      simp only [LinearMap.comp_apply, hg, map_zero, LinearMap.smul_apply, LinearMap.id_apply] at hcomp
      rw [(smul_eq_zero.mp hcomp.symm).resolve_left hlam, LinearMap.zero_apply]
  exact ⟨fun a b => Subtype.ext ((hz a).trans (hz b).symm)⟩

theorem finrank_ker_diracCP2Minus (m : ℤ) (p q : ℕ) : Module.finrank ℂ (LinearMap.ker (diracCP2Minus m p q)) = 0 := by
  have := ker_diracCP2Minus_subsingleton m p q; exact Module.finrank_zero_of_subsingleton

private def cp2IsZeroMode (m : ℤ) (p q : ℕ) : Prop :=
  (1 ≤ m ∧ p = 0 ∧ (q : ℤ) = m - 1) ∨ (m ≤ -2 ∧ q = 0 ∧ (p : ℤ) = -m - 2)

private instance (m : ℤ) (p q : ℕ) : Decidable (cp2IsZeroMode m p q) := by unfold cp2IsZeroMode; infer_instance

private def cp2SingletCongr {p q : ℕ} {y₁ y₂ : ℤ} (h : y₁ = y₂) : cp2SingletSpace p q y₁ ≃ₗ[ℂ] cp2SingletSpace p q y₂ :=
  LinearEquiv.ofEq _ _ (congrArg (cp2SingletSpace p q) h)

private lemma finrank_cp2PosSector_of_branch (m : ℤ) (p q : ℕ) :
    Module.finrank ℂ (CP2PosSector m p q) =
      if (q : ℤ) - (p : ℤ) = m - 1 ∨ (q : ℤ) - (p : ℤ) = m + 2 then (p + 1) * (q + 1) * (p + q + 2) / 2 else 0 := by
  by_cases h1 : (q : ℤ) - (p : ℤ) = m - 1
  · rw [if_pos (Or.inl h1)]
    have := cp2Singlet_subsingleton_of_ne (p := p) (q := q) (y := 2 * m + 4) (by omega)
    let e1 := (cp2SingletCongr (by omega : (2 * m - 2 : ℤ) = 2 * ((q : ℤ) - (p : ℤ)))).trans (cp2SingletSpaceEquiv p q)
    let eMult : CP2PosMult m p q ≃ₗ[ℂ] ℂ := ⟨⟨⟨fun x => e1 x.1, fun _ _ => map_add e1 _ _⟩, fun _ _ => map_smul e1 _ _⟩,
      fun c => (e1.symm c, 0), fun ⟨a, _⟩ => Prod.ext (e1.symm_apply_apply a) (Subsingleton.elim _ _), fun c => e1.apply_symm_apply c⟩
    rw [(linMapEquivOfEquivComplex (N := SL3Harmonic p q) eMult).finrank_eq, (sl3Harmonic_weyl_dimension p q).1]
  · by_cases h2 : (q : ℤ) - (p : ℤ) = m + 2
    · rw [if_pos (Or.inr h2)]
      have := cp2Singlet_subsingleton_of_ne (p := p) (q := q) (y := 2 * m - 2) (by omega)
      let e2 := (cp2SingletCongr (by omega : (2 * m + 4 : ℤ) = 2 * ((q : ℤ) - (p : ℤ)))).trans (cp2SingletSpaceEquiv p q)
      let eMult : CP2PosMult m p q ≃ₗ[ℂ] ℂ := ⟨⟨⟨fun x => e2 x.2, fun _ _ => map_add e2 _ _⟩, fun _ _ => map_smul e2 _ _⟩,
        fun c => (0, e2.symm c), fun ⟨_, b⟩ => Prod.ext (Subsingleton.elim _ _) (e2.symm_apply_apply b), fun c => e2.apply_symm_apply c⟩
      rw [(linMapEquivOfEquivComplex (N := SL3Harmonic p q) eMult).finrank_eq, (sl3Harmonic_weyl_dimension p q).1]
    · rw [if_neg (not_or.mpr ⟨h1, h2⟩)]; have := cp2PosSector_subsingleton_of_ne h1 h2; exact Module.finrank_zero_of_subsingleton

private lemma ker_diracCP2Plus_subsingleton (m : ℤ) (p q : ℕ) (h : ¬ cp2IsZeroMode m p q) :
    Subsingleton (LinearMap.ker (diracCP2Plus m p q)) := by
  by_cases hlam : cp2DiracEigSq m p q = 0
  · have h1 : (q : ℤ) - (p : ℤ) ≠ m - 1 := fun hb1 => by
      rw [cp2DiracEigSq_branch1 hb1] at hlam
      have hp0 : p = 0 := by exact_mod_cast (mul_eq_zero.mp hlam).resolve_right (nat_cast_add_two_ne_zero q)
      exact h (Or.inl ⟨by omega, hp0, by omega⟩)
    have h2 : (q : ℤ) - (p : ℤ) ≠ m + 2 := fun hb2 => by
      rw [cp2DiracEigSq_branch2 hb2] at hlam
      have hq0 : q = 0 := by exact_mod_cast (mul_eq_zero.mp hlam).resolve_right (nat_cast_add_two_ne_zero p)
      exact h (Or.inr ⟨by omega, hq0, by omega⟩)
    have := cp2PosSector_subsingleton_of_ne h1 h2; exact ⟨fun a b => Subtype.ext (Subsingleton.elim a.1 b.1)⟩
  · exact ⟨fun a b => Subtype.ext <| (diracCP2SectorEquiv m p q hlam).injective <| by change diracCP2Plus m p q a.1 = diracCP2Plus m p q b.1; rw [a.2, b.2]⟩

theorem finrank_ker_diracCP2Plus (m : ℤ) (p q : ℕ) :
    Module.finrank ℂ (LinearMap.ker (diracCP2Plus m p q)) = if cp2IsZeroMode m p q then (m * (m + 1) / 2).toNat else 0 := by
  by_cases h : cp2IsZeroMode m p q
  · rw [if_pos h]
    have hnegSub : Subsingleton (CP2NegSector m p q) := ⟨fun _ _ => LinearMap.ext fun v => by
      have hv0 : v.1 = 0 := by
        by_contra hne; rcases cp2Doublet_Y_cases v.2 hne with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> omega
      rw [show v = 0 from Subtype.ext hv0, map_zero, map_zero]⟩
    have hker : LinearMap.ker (diracCP2Plus m p q) = ⊤ := Submodule.eq_top_iff'.mpr fun _ => Subsingleton.elim _ 0
    rw [hker, finrank_top, finrank_cp2PosSector_of_branch]
    rcases h with ⟨hm, rfl, hq⟩ | ⟨hm, rfl, hp⟩
    · rw [if_pos (Or.inl (by omega))]; simp only [zero_add, one_mul]
      have hprod : (((q + 1) * (q + 2) : ℕ) : ℤ) = m * (m + 1) := by push_cast; rw [show (q : ℤ) + 1 = m by omega, show (q : ℤ) + 2 = m + 1 by omega]
      omega
    · rw [if_pos (Or.inr (by omega))]; simp only [zero_add, add_zero, mul_one]
      have hprod : (((p + 1) * (p + 2) : ℕ) : ℤ) = m * (m + 1) := by push_cast; rw [show (p : ℤ) + 1 = -m - 1 by omega, show (p : ℤ) + 2 = -m by omega]; ring
      omega
  · rw [if_neg h]; have := ker_diracCP2Plus_subsingleton m p q h; exact Module.finrank_zero_of_subsingleton

/-- Finite index set of `SU(3)` harmonic levels `p + q ≤ N`. -/
abbrev CP2Idx (N : ℕ) : Type := Σ p : Fin (N + 1), Fin (N + 1 - p.1)

private lemma cp2Idx_ext {N : ℕ} {a b : CP2Idx N} (h1 : a.1.1 = b.1.1) (h2 : a.2.1 = b.2.1) : a = b := by
  rcases a with ⟨⟨ap, _⟩, ⟨aq, _⟩⟩; rcases b with ⟨⟨bp, _⟩, ⟨bq, _⟩⟩; dsimp at h1 h2; subst h1; subst h2; rfl

abbrev CP2PosTrunc (m : ℤ) (N : ℕ) : Type _ := ∀ idx : CP2Idx N, CP2PosSector m idx.1.1 idx.2.1
abbrev CP2NegTrunc (m : ℤ) (N : ℕ) : Type _ := ∀ idx : CP2Idx N, CP2NegSector m idx.1.1 idx.2.1

def diracCP2PlusTrunc (m : ℤ) (N : ℕ) : CP2PosTrunc m N →ₗ[ℂ] CP2NegTrunc m N :=
  ⟨⟨fun ψ idx => diracCP2Plus m idx.1.1 idx.2.1 (ψ idx), fun _ _ => funext fun _ => map_add _ _ _⟩, fun _ _ => funext fun _ => by simp⟩

def diracCP2MinusTrunc (m : ℤ) (N : ℕ) : CP2NegTrunc m N →ₗ[ℂ] CP2PosTrunc m N :=
  ⟨⟨fun ψ idx => diracCP2Minus m idx.1.1 idx.2.1 (ψ idx), fun _ _ => funext fun _ => map_add _ _ _⟩, fun _ _ => funext fun _ => by simp⟩

/-- Minimum `p + q` cutoff needed to capture the unique `ℂℙ²` `Spinᶜ` zero-mode representation. -/
def cp2ZeroModeCutoff (m : ℤ) : ℕ := if 1 ≤ m then (m - 1).toNat else if m ≤ -2 then (-m - 2).toNat else 0

private lemma cp2_zeroMode_cases (m : ℤ) (N : ℕ) :
    (∃ idx₀ : CP2Idx N, cp2IsZeroMode m idx₀.1.1 idx₀.2.1 ∧ ∀ idx : CP2Idx N, cp2IsZeroMode m idx.1.1 idx.2.1 → idx = idx₀) ∨
    (∀ idx : CP2Idx N, ¬ cp2IsZeroMode m idx.1.1 idx.2.1) := by
  by_cases h1 : 1 ≤ m ∧ (m - 1).toNat ≤ N
  · refine Or.inl ⟨⟨⟨0, Nat.succ_pos N⟩, ⟨(m - 1).toNat, by dsimp; omega⟩⟩, Or.inl ⟨h1.1, rfl, by dsimp; omega⟩, ?_⟩
    rintro idx (⟨_, hp, hq⟩ | ⟨_, _, _⟩); · exact cp2Idx_ext hp (by dsimp; omega)
    · omega
  · by_cases h2 : m ≤ -2 ∧ (-m - 2).toNat ≤ N
    · refine Or.inl ⟨⟨⟨(-m - 2).toNat, by omega⟩, ⟨0, by dsimp; omega⟩⟩, Or.inr ⟨h2.1, rfl, by dsimp; omega⟩, ?_⟩
      rintro idx (⟨_, _, _⟩ | ⟨_, hq, hp⟩); · omega
      · exact cp2Idx_ext (by dsimp; omega) hq
    · refine Or.inr fun idx hzm => ?_
      rcases hzm with ⟨hm, hp, hq⟩ | ⟨hm, hq, hp⟩
      · exact h1 ⟨hm, by have := idx.2.isLt; omega⟩
      · exact h2 ⟨hm, by have := idx.1.isLt; omega⟩

private lemma finrank_ker_diracCP2PlusTrunc_eq_sum (m : ℤ) (N : ℕ) :
    Module.finrank ℂ (LinearMap.ker (diracCP2PlusTrunc m N)) =
      ∑ idx : CP2Idx N, Module.finrank ℂ (LinearMap.ker (diracCP2Plus m idx.1.1 idx.2.1)) := by
  let e : LinearMap.ker (diracCP2PlusTrunc m N) ≃ₗ[ℂ] (∀ idx : CP2Idx N, LinearMap.ker (diracCP2Plus m idx.1.1 idx.2.1)) :=
    ⟨⟨⟨fun ⟨x, hx⟩ idx => ⟨x idx, congrFun hx idx⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩,
     fun y => ⟨fun idx => (y idx).1, funext fun idx => (y idx).2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [e.finrank_eq]
  rcases cp2_zeroMode_cases m N with ⟨idx₀, _, huniq⟩ | hnone
  · have hsub : ∀ idx : CP2Idx N, idx ≠ idx₀ → Subsingleton (LinearMap.ker (diracCP2Plus m idx.1.1 idx.2.1)) :=
      fun idx hne => ker_diracCP2Plus_subsingleton m idx.1.1 idx.2.1 fun hzm => hne (huniq idx hzm)
    rw [finrank_pi_of_subsingleton_except idx₀ hsub, Finset.sum_eq_single idx₀
      (fun idx _ hne => by have := hsub idx hne; exact Module.finrank_zero_of_subsingleton) (by simp)]
  · have hsub : ∀ idx : CP2Idx N, Subsingleton (LinearMap.ker (diracCP2Plus m idx.1.1 idx.2.1)) :=
      fun idx => ker_diracCP2Plus_subsingleton m idx.1.1 idx.2.1 (hnone idx)
    rw [finrank_pi_of_all_subsingleton hsub]
    exact (Finset.sum_eq_zero fun idx _ => by have := hsub idx; exact Module.finrank_zero_of_subsingleton).symm

/-- **4D Atiyah–Singer `Spinᶜ` Index Theorem on `ℂℙ²` Bridging Directly to `VanDerBlij.spinCIndex`:**
for EVERY `m : ℤ` (covering all `Spinᶜ` structures `c = 2m + 1`) and every cutoff `N ≥ cp2ZeroModeCutoff m`:
`dim ker(D⁻_{2m+1}) = 0`, `dim ker(D⁺_{2m+1}) = m(m + 1)/2`, and
`ind(D_{2m+1}) = VanDerBlij.spinCIndex VanDerBlij.cp2Form ![2 * m + 1]`. -/
theorem cp2_spinc_dirac_index_eq_vanDerBlij (m : ℤ) (N : ℕ) (hN : cp2ZeroModeCutoff m ≤ N) :
    Module.finrank ℂ (LinearMap.ker (diracCP2MinusTrunc m N)) = 0 ∧
    (Module.finrank ℂ (LinearMap.ker (diracCP2PlusTrunc m N)) : ℤ) = m * (m + 1) / 2 ∧
    (Module.finrank ℂ (LinearMap.ker (diracCP2PlusTrunc m N)) : ℤ) - (Module.finrank ℂ (LinearMap.ker (diracCP2MinusTrunc m N)) : ℤ) =
      spinCIndex cp2Form ![2 * m + 1] ∧
    (Module.finrank ℂ (LinearMap.ker (diracCP2PlusTrunc m N)) : ℤ) - (Module.finrank ℂ (LinearMap.ker (diracCP2MinusTrunc m N)) : ℤ) =
      ((2 * m + 1) ^ 2 - 1) / 8 := by
  have hkerM : Module.finrank ℂ (LinearMap.ker (diracCP2MinusTrunc m N)) = 0 := by
    let e : LinearMap.ker (diracCP2MinusTrunc m N) ≃ₗ[ℂ] (∀ idx : CP2Idx N, LinearMap.ker (diracCP2Minus m idx.1.1 idx.2.1)) :=
      ⟨⟨⟨fun ⟨x, hx⟩ idx => ⟨x idx, congrFun hx idx⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩,
       fun y => ⟨fun idx => (y idx).1, funext fun idx => (y idx).2⟩, fun _ => rfl, fun _ => rfl⟩
    rw [e.finrank_eq]; exact finrank_pi_of_all_subsingleton fun idx => ker_diracCP2Minus_subsingleton m idx.1.1 idx.2.1
  have hkerP : (Module.finrank ℂ (LinearMap.ker (diracCP2PlusTrunc m N)) : ℤ) = m * (m + 1) / 2 := by
    rw [finrank_ker_diracCP2PlusTrunc_eq_sum]; simp_rw [finrank_ker_diracCP2Plus]
    rcases cp2_zeroMode_cases m N with ⟨idx₀, hzm0, huniq⟩ | hnone
    · rw [Finset.sum_eq_single idx₀ (fun idx _ hne => if_neg fun h => hne (huniq idx h)) (by simp), if_pos hzm0]
      have : 0 ≤ m * (m + 1) := by rcases hzm0 with ⟨hm, _, _⟩ | ⟨hm, _, _⟩ <;> nlinarith
      exact Int.toNat_of_nonneg (by omega)
    · rw [Finset.sum_eq_zero fun idx _ => if_neg (hnone idx), Nat.cast_zero]
      have hm01 : m = 0 ∨ m = -1 := by
        by_contra h
        by_cases h1 : 1 ≤ m
        · have hcut : (m - 1).toNat ≤ N := by simpa [cp2ZeroModeCutoff, h1] using hN
          exact hnone ⟨⟨0, Nat.succ_pos N⟩, ⟨(m - 1).toNat, by dsimp; omega⟩⟩ (Or.inl ⟨h1, rfl, by dsimp; omega⟩)
        · have h2 : m ≤ -2 := by omega
          have hcut : (-m - 2).toNat ≤ N := by simpa [cp2ZeroModeCutoff, h1, h2] using hN
          exact hnone ⟨⟨(-m - 2).toNat, by omega⟩, ⟨0, by dsimp; omega⟩⟩ (Or.inr ⟨h2, rfl, by dsimp; omega⟩)
      rcases hm01 with rfl | rfl <;> norm_num
  have hvdb := cp2Form_spinCIndex_formula m
  exact ⟨hkerM, hkerP, by rw [hkerP, hkerM, Nat.cast_zero, sub_zero, hvdb.1], by rw [hkerP, hkerM, Nat.cast_zero, sub_zero, ← hvdb.1, hvdb.2.1]⟩

/-- **Exact 4D McKean–Singer Heat-Kernel Supertrace on `ℂℙ²`:**
for EVERY `m : ℤ`, every cutoff `N ≥ cp2ZeroModeCutoff m`, and every `t : ℝ`,
`∑_{p+q ≤ N} exp(-t Λ(p,q,2m+1)) · (dim S⁺_{2m+1}(p,q) - dim S⁻_{2m+1}(p,q)) = spinCIndex cp2Form ![2m+1]`. -/
theorem cp2_mckean_singer_supertrace (m : ℤ) (N : ℕ) (hN : cp2ZeroModeCutoff m ≤ N) (t : ℝ) :
    ∑ idx : CP2Idx N, Complex.exp (-(t : ℂ) * cp2DiracEigSq m idx.1.1 idx.2.1) *
      ((Module.finrank ℂ (CP2PosSector m idx.1.1 idx.2.1) : ℂ) - (Module.finrank ℂ (CP2NegSector m idx.1.1 idx.2.1) : ℂ)) =
      (spinCIndex cp2Form ![2 * m + 1] : ℂ) := by
  have hterm : ∀ idx : CP2Idx N,
      Complex.exp (-(t : ℂ) * cp2DiracEigSq m idx.1.1 idx.2.1) *
        ((Module.finrank ℂ (CP2PosSector m idx.1.1 idx.2.1) : ℂ) - (Module.finrank ℂ (CP2NegSector m idx.1.1 idx.2.1) : ℂ)) =
      (Module.finrank ℂ (LinearMap.ker (diracCP2Plus m idx.1.1 idx.2.1)) : ℂ) := fun idx => by
    by_cases hlam : cp2DiracEigSq m idx.1.1 idx.2.1 = 0
    · rw [hlam, mul_zero, Complex.exp_zero, one_mul]
      have hnegSub : Subsingleton (CP2NegSector m idx.1.1 idx.2.1) := ⟨fun _ _ => LinearMap.ext fun v => by
        have hv0 : v.1 = 0 := by
          by_contra hne
          rcases cp2Doublet_Y_cases v.2 hne with ⟨hy, hp⟩ | ⟨hy, hq⟩
          · rw [cp2DiracEigSq_branch1 (by omega)] at hlam; exact absurd hlam (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (nat_cast_add_two_ne_zero _))
          · rw [cp2DiracEigSq_branch2 (by omega)] at hlam; exact absurd hlam (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (nat_cast_add_two_ne_zero _))
        rw [show v = 0 from Subtype.ext hv0, map_zero, map_zero]⟩
      have hker : LinearMap.ker (diracCP2Plus m idx.1.1 idx.2.1) = ⊤ := Submodule.eq_top_iff'.mpr fun _ => Subsingleton.elim _ 0
      have hneg0 : Module.finrank ℂ (CP2NegSector m idx.1.1 idx.2.1) = 0 := Module.finrank_zero_of_subsingleton
      rw [hker, finrank_top, hneg0, Nat.cast_zero, sub_zero]
    · have heq := (diracCP2SectorEquiv m idx.1.1 idx.2.1 hlam).finrank_eq
      have hsub : Subsingleton (LinearMap.ker (diracCP2Plus m idx.1.1 idx.2.1)) :=
        ⟨fun a b => Subtype.ext <| (diracCP2SectorEquiv m idx.1.1 idx.2.1 hlam).injective <| by change diracCP2Plus m idx.1.1 idx.2.1 a.1 = diracCP2Plus m idx.1.1 idx.2.1 b.1; rw [a.2, b.2]⟩
      have hker0 : Module.finrank ℂ (LinearMap.ker (diracCP2Plus m idx.1.1 idx.2.1)) = 0 := Module.finrank_zero_of_subsingleton
      rw [heq, sub_self, mul_zero, hker0, Nat.cast_zero]
  simp_rw [hterm]; rw [← Nat.cast_sum, ← finrank_ker_diracCP2PlusTrunc_eq_sum]
  have hcast : ((Module.finrank ℂ (LinearMap.ker (diracCP2PlusTrunc m N)) : ℤ) : ℂ) = (spinCIndex cp2Form ![2 * m + 1] : ℂ) := by
    rw [(cp2_spinc_dirac_index_eq_vanDerBlij m N hN).2.1, (cp2Form_spinCIndex_formula m).1]
  simpa using hcast

/-- Concrete sanity checks for `ℂℙ²` `Spinᶜ` Dirac indices at `m = -3, -2, -1, 0, 1, 2`. -/
theorem cp2_spinc_dirac_sanity :
    spinCIndex cp2Form ![-5] = 3 ∧ spinCIndex cp2Form ![-3] = 1 ∧ spinCIndex cp2Form ![-1] = 0 ∧
    spinCIndex cp2Form ![1] = 0 ∧ spinCIndex cp2Form ![3] = 1 ∧ spinCIndex cp2Form ![5] = 3 ∧
    Module.finrank ℂ (LinearMap.ker (diracCP2PlusTrunc 0 3)) = 0 ∧ Module.finrank ℂ (LinearMap.ker (diracCP2PlusTrunc 1 3)) = 1 ∧
    Module.finrank ℂ (LinearMap.ker (diracCP2PlusTrunc 2 3)) = 3 ∧ Module.finrank ℂ (LinearMap.ker (diracCP2PlusTrunc (-2) 3)) = 1 ∧
    Module.finrank ℂ (LinearMap.ker (diracCP2PlusTrunc (-3) 3)) = 3 := by
  have hm3 := (cp2_spinc_dirac_index_eq_vanDerBlij (-3) 3 (by decide)).2.1
  have hm2 := (cp2_spinc_dirac_index_eq_vanDerBlij (-2) 3 (by decide)).2.1
  have h0 := (cp2_spinc_dirac_index_eq_vanDerBlij 0 3 (by decide)).2.1
  have h1 := (cp2_spinc_dirac_index_eq_vanDerBlij 1 3 (by decide)).2.1
  have h2 := (cp2_spinc_dirac_index_eq_vanDerBlij 2 3 (by decide)).2.1
  refine ⟨by rw [show (-5 : ℤ) = 2 * (-3) + 1 by norm_num, (cp2Form_spinCIndex_formula (-3)).1]; norm_num,
    by rw [show (-3 : ℤ) = 2 * (-2) + 1 by norm_num, (cp2Form_spinCIndex_formula (-2)).1]; norm_num,
    by rw [show (-1 : ℤ) = 2 * (-1) + 1 by norm_num, (cp2Form_spinCIndex_formula (-1)).1]; norm_num, cp2Form_spinCIndex,
    by rw [show (3 : ℤ) = 2 * 1 + 1 by norm_num, (cp2Form_spinCIndex_formula 1).1]; norm_num,
    by rw [show (5 : ℤ) = 2 * 2 + 1 by norm_num, (cp2Form_spinCIndex_formula 2).1]; norm_num,
    by omega, by omega, by omega, by omega, by omega⟩

/-- **Master Summary Theorem:** Unifies first-principles equivariant Dirac spectra, Parthasarathy
formulas, Atiyah–Singer index theorems, and McKean–Singer heat-kernel supertraces on both 2D
`S² = SU(2)/U(1)` (arbitrary monopole charge `k ∈ ℤ`) and 4D `ℂℙ² = SU(3)/S(U(2) × U(1))`
(arbitrary `Spinᶜ` structure `c = 2m + 1`, bridging directly to `VanDerBlij.spinCIndex`). -/
theorem sphere_and_cp2_dirac_index_master :
    (∀ (k : ℤ) (n : ℕ), diracS2Full k n * diracS2Full k n = s2DiracEigSq k n • LinearMap.id) ∧
    (∀ (k : ℤ) (N : ℕ), k.natAbs ≤ N + 1 →
      (Module.finrank ℂ (LinearMap.ker (diracS2PlusTrunc k N)) : ℤ) - (Module.finrank ℂ (LinearMap.ker (diracS2MinusTrunc k N)) : ℤ) = k) ∧
    (∀ (k : ℤ) (N : ℕ), k.natAbs ≤ N + 1 → ∀ t : ℝ,
      ∑ n : Fin (N + 1), Complex.exp (-(t : ℂ) * s2DiracEigSq k n.1) *
        ((Module.finrank ℂ (S2PosSector k n.1) : ℂ) - (Module.finrank ℂ (S2NegSector k n.1) : ℂ)) = (k : ℂ)) ∧
    (((cpChern 2 1 : ℤ) : ZMod 2) = 1 ∧ ∀ c : ℤ, IsCharacteristic cp2Form ![c] ↔ Odd c) ∧
    (∀ (m : ℤ) (p q : ℕ), diracCP2Full m p q * diracCP2Full m p q = cp2DiracEigSq m p q • LinearMap.id) ∧
    (∀ (m : ℤ) (N : ℕ), cp2ZeroModeCutoff m ≤ N →
      Module.finrank ℂ (LinearMap.ker (diracCP2MinusTrunc m N)) = 0 ∧
      (Module.finrank ℂ (LinearMap.ker (diracCP2PlusTrunc m N)) : ℤ) - (Module.finrank ℂ (LinearMap.ker (diracCP2MinusTrunc m N)) : ℤ) =
        spinCIndex cp2Form ![2 * m + 1]) ∧
    (∀ (m : ℤ) (N : ℕ), cp2ZeroModeCutoff m ≤ N → ∀ t : ℝ,
      ∑ idx : CP2Idx N, Complex.exp (-(t : ℂ) * cp2DiracEigSq m idx.1.1 idx.2.1) *
        ((Module.finrank ℂ (CP2PosSector m idx.1.1 idx.2.1) : ℂ) - (Module.finrank ℂ (CP2NegSector m idx.1.1 idx.2.1) : ℂ)) =
        (spinCIndex cp2Form ![2 * m + 1] : ℂ)) :=
  ⟨fun k n => (diracS2_parthasarathy k n).2.2, fun k N hN => (s2_monopole_dirac_index k N hN).2.2,
   s2_mckean_singer_supertrace, ⟨cp2_not_spin.1, cp2Form_char_iff⟩, fun m p q => (diracCP2_parthasarathy m p q).2.2,
   fun m N hN => ⟨(cp2_spinc_dirac_index_eq_vanDerBlij m N hN).1, (cp2_spinc_dirac_index_eq_vanDerBlij m N hN).2.2.1⟩,
   cp2_mckean_singer_supertrace⟩

end

end EverythingIsALie.Topology.HomogeneousDiracIndex
