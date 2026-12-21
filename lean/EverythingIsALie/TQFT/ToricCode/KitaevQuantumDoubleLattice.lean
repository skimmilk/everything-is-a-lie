/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.GroupTheory.GroupAction.Quotient
import EverythingIsALie.TQFT.ToricCode.KitaevQuantumDoubleBase
import EverythingIsALie.GeneralizedSymmetries.SpinChains.RepS3FusionCategory
import EverythingIsALie.GeneralizedSymmetries.SymTFT.NonAbelianSymTFTS3
import EverythingIsALie.GeneralizedSymmetries.SymTFT.NonAbelianSymTFTD8
import EverythingIsALie.GeneralizedSymmetries.SymTFT.NonAbelianSymTFTQ8

/-!
# Spectral Gap, Exact Non-Abelian GSD Benchmarks, and `Rep(G)` Wilson Loops on `H_{𝒟(G)}`

Builds on `KitaevQuantumDoubleBase.lean` to prove:

1. **Unconditional Volume-Uniform Spectral Gap (`Δ ≥ 1`) & Tight Excitations:** Every excited
   eigenstate of `H_QD` has eigenvalue `E₀ + k` for an integer `k ≥ 1` (`E ≥ E₀ + 1`), an
   explicit gauge-invariant magnetic-pair eigenstate achieves `E = E₀ + 2` for every nontrivial
   finite group `G` and `L_x, L_y ≥ 2`, and an explicit single-vertex electric-charge eigenstate
   in the transposition-flux sector of `S₃` achieves the strictly tight gap `E = E₀ + 1`.
2. **Burnside Commuting-Triples Formula & Concrete Group Benchmarks:** Proves
   `dim(groundSpaceQD G Lx Ly) * |G| = |Comm₃(G)|`, deriving exact volume-independent ground-state
   degeneracies `N²` for `ℤ_N`, `8 = |S3Anyon|` for `S₃`, `22 = |D8Anyon|` for `D₈`, and
   `22 = |Q8Anyon|` for `Q₈`.
3. **Non-Abelian `Rep(G)` Electric Wilson-Loop Operators:** For every class function `χ : G → ℂ`,
   the non-contractible `x`-cycle Wilson loop `wilsonLoopX Lx Ly χ` commutes with every `starProj`,
   `plaqProj`, and `H_QD`, acts as multiplication by `χ(a)` on orbit sector `⟦(a, b)⟧`, and obeys
   exact pointwise character multiplication. Specializes to `Rep(S₃)` to prove the non-Abelian
   lattice fusion law `W_E² = 1 + W_ε + W_E` and strict non-invertibility of `W_E` on
   `groundSpaceQD S₃ Lx Ly` (`W_E ψ₁ = 2 ψ₁`, `W_E ψ_s = 0`).
-/

namespace EverythingIsALie.TQFT.QuantumDoubleLattice
open EverythingIsALie.GeneralizedSymmetries

open EverythingIsALie.Gauge

private lemma zmod_one_ne_zero {L : ℕ} [NeZero L] (hL : 2 ≤ L) : (1 : ZMod L) ≠ 0 := by
  have : Fact (1 < L) := ⟨by omega⟩; exact one_ne_zero

/-! ### 1. Unconditional Volume-Uniform Spectral Gap (`Δ ≥ 1`) & Explicit Excitations -/

private lemma joint_eigenvector_of_comm_idempotents {G : Type*} {Lx Ly : ℕ} {ι : Type*}
    (Q : ι → Op G Lx Ly) (hsq : ∀ i, Q i * Q i = Q i) (hcm : ∀ i j, Q i * Q j = Q j * Q i)
    (S : Finset ι) (φ : Hilb G Lx Ly) (hφ0 : φ ≠ 0) :
    ∃ φ' : Hilb G Lx Ly, φ' ≠ 0 ∧ (∀ i ∈ S, ∃ c : ℂ, (c = 1 ∨ c = 0) ∧ Q i φ' = c • φ') ∧
      (∀ (T : Op G Lx Ly) (lam : ℂ), (∀ i, Q i * T = T * Q i) → T φ = lam • φ → T φ' = lam • φ') := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨φ, hφ0, fun _ h => absurd h (Finset.notMem_empty _), fun _ _ _ h => h⟩
  | insert a S ha ih =>
    rcases ih with ⟨φ₁, hφ₁0, hS, hpres⟩
    by_cases h1 : Q a φ₁ ≠ 0
    · have hQa : Q a (Q a φ₁) = (1 : ℂ) • Q a φ₁ := by rw [← Module.End.mul_apply, hsq a, one_smul]
      have hT : ∀ (T : Op G Lx Ly) (lam : ℂ), Q a * T = T * Q a → T φ₁ = lam • φ₁ →
          T (Q a φ₁) = lam • Q a φ₁ := fun T lam hQT hT => by
        rw [← Module.End.mul_apply, ← hQT, Module.End.mul_apply, hT, map_smul]
      refine ⟨Q a φ₁, h1, fun i hi => ?_, fun T lam hQT hTφ => hT T lam (hQT a) (hpres T lam hQT hTφ)⟩
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · exact ⟨1, Or.inl rfl, hQa⟩
      · rcases hS i hiS with ⟨ci, hci01, hci⟩; exact ⟨ci, hci01, hT (Q i) ci (hcm a i) hci⟩
    · have hQa0 : Q a φ₁ = 0 := not_ne_iff.mp h1
      refine ⟨φ₁, hφ₁0, fun i hi => ?_, hpres⟩
      rcases Finset.mem_insert.mp hi with rfl | hiS
      · exact ⟨0, Or.inr rfl, by rw [hQa0, zero_smul]⟩
      · exact hS i hiS

private lemma sum_zero_one_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → ℂ) (h01 : ∀ i, α i = 1 ∨ α i = 0) :
    ∑ i : ι, α i = (Fintype.card ι : ℂ) - ((Finset.univ.filter (fun i => α i = 0)).card : ℂ) := by
  set S := Finset.univ.filter (fun i => α i = 0)
  rw [(Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => α i = 0) α).symm]
  have h0 : ∑ i ∈ S, α i = 0 := Finset.sum_eq_zero fun i hi => (Finset.mem_filter.mp hi).2
  have h1 : ∑ i ∈ Finset.univ.filter (fun i => ¬ α i = 0), α i =
      ((Finset.univ.filter (fun i => ¬ α i = 0)).card : ℂ) := by
    rw [Finset.sum_congr rfl fun i hi => (h01 i).resolve_right (Finset.mem_filter.mp hi).2,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcardC : (S.card : ℂ) + ((Finset.univ.filter (fun i => ¬ α i = 0)).card : ℂ) = (Fintype.card ι : ℂ) := by
    simpa [S] using Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => α i = 0) (fun _ => (1 : ℂ))
  rw [h0, h1]; linear_combination hcardC

/-- Every excited eigenstate of `H_QD` has eigenvalue `E₀ + k` for a positive integer `k ≥ 1`. -/
theorem spectrum_excited_nat {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] {ψ : Hilb G Lx Ly} (hnot : ψ ∉ groundSpaceQD G Lx Ly)
    {lam : ℂ} (hlam : H_QD G Lx Ly ψ = lam • ψ) :
    ∃ k : ℕ, 1 ≤ k ∧ lam = ((groundEnergyQD Lx Ly + (k : ℝ) : ℝ) : ℂ) := by
  let proj : V Lx Ly ⊕ P Lx Ly → Op G Lx Ly
    | .inl v => starProj G Lx Ly v | .inr p => plaqProj G Lx Ly p
  have hsq : ∀ i, proj i * proj i = proj i := fun i => by
    cases i <;> [exact starProj_sq _ _ _ _; exact plaqProj_sq _ _ _ _]
  have hcm : ∀ i j, proj i * proj j = proj j * proj i := fun i j => by
    cases i <;> cases j
    exacts [starProj_comm _ _ _ _ _, starProj_plaqProj_comm _ _ _ _ _,
      (starProj_plaqProj_comm _ _ _ _ _).symm, plaqProj_comm _ _ _ _ _]
  have hcmH : ∀ i, proj i * H_QD G Lx Ly = H_QD G Lx Ly * proj i := fun i =>
    comm_H_QD (proj i) (fun v => hcm i (.inl v)) (fun p => hcm i (.inr p))
  have hex : ∃ i₀, proj i₀ ψ ≠ ψ := by
    by_contra hall; push Not at hall; exact hnot ⟨fun v => hall (.inl v), fun p => hall (.inr p)⟩
  rcases hex with ⟨i₀, hi₀⟩
  set φ₀ : Hilb G Lx Ly := ψ - proj i₀ ψ
  have hP₀φ₀ : proj i₀ φ₀ = (0 : ℂ) • φ₀ := by
    simp only [φ₀, map_sub, zero_smul]; rw [← Module.End.mul_apply, hsq i₀, sub_self]
  have hHφ₀ : H_QD G Lx Ly φ₀ = lam • φ₀ := by
    simp only [φ₀, map_sub, smul_sub, hlam]
    rw [← Module.End.mul_apply, ← hcmH i₀, Module.End.mul_apply, hlam, map_smul]
  rcases joint_eigenvector_of_comm_idempotents proj hsq hcm Finset.univ φ₀ (sub_ne_zero.mpr hi₀.symm) with
    ⟨φ', hφ'0, hall, hpres⟩
  let α : V Lx Ly → ℂ := fun v => Classical.choose (hall (.inl v) (Finset.mem_univ _))
  let β : P Lx Ly → ℂ := fun p => Classical.choose (hall (.inr p) (Finset.mem_univ _))
  have hα01 : ∀ v, α v = 1 ∨ α v = 0 := fun v => (Classical.choose_spec (hall (.inl v) (Finset.mem_univ _))).1
  have hβ01 : ∀ p, β p = 1 ∨ β p = 0 := fun p => (Classical.choose_spec (hall (.inr p) (Finset.mem_univ _))).1
  have hA : ∀ v, starProj G Lx Ly v φ' = α v • φ' := fun v =>
    (Classical.choose_spec (hall (.inl v) (Finset.mem_univ _))).2
  have hB : ∀ p, plaqProj G Lx Ly p φ' = β p • φ' := fun p =>
    (Classical.choose_spec (hall (.inr p) (Finset.mem_univ _))).2
  have hHφ' : H_QD G Lx Ly φ' = lam • φ' := hpres (H_QD G Lx Ly) lam hcmH hHφ₀
  have hsumA : (∑ v : V Lx Ly, starProj G Lx Ly v) φ' = (∑ v : V Lx Ly, α v) • φ' := by
    simp [LinearMap.sum_apply, hA, Finset.sum_smul]
  have hsumB : (∑ p : P Lx Ly, plaqProj G Lx Ly p) φ' = (∑ p : P Lx Ly, β p) • φ' := by
    simp [LinearMap.sum_apply, hB, Finset.sum_smul]
  set nA := (Finset.univ.filter (fun v => α v = 0)).card
  set nB := (Finset.univ.filter (fun p => β p = 0)).card
  have hEφ' : H_QD G Lx Ly φ' = ((groundEnergyQD Lx Ly + ((nA + nB : ℕ) : ℝ) : ℝ) : ℂ) • φ' := by
    rw [H_QD, LinearMap.sub_apply, LinearMap.neg_apply, hsumA, hsumB,
      sum_zero_one_eq α hα01, sum_zero_one_eq β hβ01]
    simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul, groundEnergyQD, ← neg_smul, ← sub_smul]
    congr 1; push_cast; ring
  have hlam_eq : lam = ((groundEnergyQD Lx Ly + ((nA + nB : ℕ) : ℝ) : ℝ) : ℂ) :=
    smul_left_injective ℂ hφ'0 (hHφ'.symm.trans hEφ')
  have hge1 : 1 ≤ nA + nB := by
    have h0 := hpres (proj i₀) 0 (fun i => hcm i i₀) hP₀φ₀
    cases i₀ with
    | inl v₀ =>
      have hv₀ : α v₀ = 0 := smul_left_injective ℂ hφ'0 ((hA v₀).symm.trans h0)
      have hpos : 0 < nA := Finset.card_pos.mpr ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₀⟩⟩; omega
    | inr p₀ =>
      have hp₀ : β p₀ = 0 := smul_left_injective ℂ hφ'0 ((hB p₀).symm.trans h0)
      have hpos : 0 < nB := Finset.card_pos.mpr ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp₀⟩⟩; omega
  exact ⟨nA + nB, hge1, hlam_eq⟩

/-- **Unconditional Volume-Uniform Spectral Gap (`Δ ≥ 1`):** Every eigenstate of `H_QD`
outside `groundSpaceQD` has real energy `E ≥ E₀ + 1`, uniformly in `L_x, L_y` and `G`. -/
theorem spectral_gap_unconditional {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] {ψ : Hilb G Lx Ly} (hnot : ψ ∉ groundSpaceQD G Lx Ly)
    {E : ℝ} (hE : H_QD G Lx Ly ψ = (E : ℂ) • ψ) : groundEnergyQD Lx Ly + 1 ≤ E := by
  rcases spectrum_excited_nat hnot hE with ⟨k, hk1, hlam⟩
  have hEq : E = groundEnergyQD Lx Ly + (k : ℝ) := Complex.ofReal_injective hlam
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  linarith

private lemma sum_ite_zero_else {G : Type*} {Lx Ly : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : ι → Prop) [DecidablePred P] (ψ : Hilb G Lx Ly) :
    ∑ i : ι, (if P i then (0 : Hilb G Lx Ly) else ψ) =
      ((Fintype.card ι : ℂ) - ((Finset.univ.filter P).card : ℂ)) • ψ := by
  have hsplit : ∑ i : ι, (if P i then (0 : Hilb G Lx Ly) else ψ) =
      ∑ i ∈ Finset.univ.filter (fun i => ¬ P i), ψ := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ => by by_cases h : P i <;> simp [h]
  have hcard : ((Finset.univ.filter P).card : ℂ) +
      ((Finset.univ.filter (fun i => ¬ P i)).card : ℂ) = (Fintype.card ι : ℂ) := by
    simpa using Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι) P (fun _ => (1 : ℂ))
  rw [hsplit, Finset.sum_const]; ext U; simp only [Pi.smul_apply, nsmul_eq_mul, smul_eq_mul]
  rw [show ((Finset.univ.filter (fun i => ¬ P i)).card : ℂ) =
    (Fintype.card ι : ℂ) - ((Finset.univ.filter P).card : ℂ) by linear_combination hcard]

/-- Single-edge defect configuration placing `g₀` on edge `((0, 0), false)`. -/
def singleEdgeConfig {G : Type*} [One G] {Lx Ly : ℕ} (g₀ : G) : Config G Lx Ly :=
  fun e => if e = ((0, 0), false) then g₀ else 1
/-- Gauge-invariant magnetic-pair state supported on the gauge orbit of `singleEdgeConfig g₀`. -/
noncomputable def magPairState (G : Type*) [Group G] {Lx Ly : ℕ} (g₀ : G) : Hilb G Lx Ly := by
  classical
  exact fun U => if ∃ g : V Lx Ly → G, gaugeAct g (singleEdgeConfig g₀) = U then 1 else 0

/-- For every nontrivial finite group `G` and `L_x, L_y ≥ 2`, `magPairState G g₀` is a nonzero
excited eigenstate of `H_QD` with exact energy `E₀ + 2` (two violated plaquettes). -/
theorem magPairState_eigenstate {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] (hLy : 2 ≤ Ly) {g₀ : G} (hg₀ : g₀ ≠ 1) :
    magPairState G (Lx := Lx) (Ly := Ly) g₀ ≠ 0 ∧
    magPairState G (Lx := Lx) (Ly := Ly) g₀ ∉ groundSpaceQD G Lx Ly ∧
    H_QD G Lx Ly (magPairState G (Lx := Lx) (Ly := Ly) g₀) =
      ((groundEnergyQD Lx Ly + 2 : ℝ) : ℂ) • magPairState G (Lx := Lx) (Ly := Ly) g₀ := by
  classical
  set ψ := magPairState G (Lx := Lx) (Ly := Ly) g₀
  have hψ_ne : ψ ≠ 0 := fun h => by
    have h1 := congrFun h (singleEdgeConfig g₀)
    have hex : ∃ g : V Lx Ly → G, gaugeAct g (singleEdgeConfig g₀) = singleEdgeConfig g₀ := ⟨1, gaugeAct_one _⟩
    simp [ψ, magPairState, hex] at h1
  have hstar : ∀ v : V Lx Ly, starProj G Lx Ly v ψ = ψ := fun v => funext fun U => by
    have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hinv : ∀ k : G, ψ (vertexAct v k U) = ψ U := fun k => by
      have hiff : (∃ g : V Lx Ly → G, gaugeAct g (singleEdgeConfig g₀) = vertexAct v k U) ↔
          (∃ g : V Lx Ly → G, gaugeAct g (singleEdgeConfig g₀) = U) :=
        ⟨fun ⟨g, hg⟩ => ⟨vertexGauge v k⁻¹ * g, by
            rw [gaugeAct_mul, hg, vertexAct, ← gaugeAct_mul, vertexGauge_mul, inv_mul_cancel,
              vertexGauge_one, gaugeAct_one]⟩,
         fun ⟨g, hg⟩ => ⟨vertexGauge v k * g, by rw [gaugeAct_mul, hg]; rfl⟩⟩
      simp only [ψ, magPairState]; by_cases h : ∃ g : V Lx Ly → G, gaugeAct g (singleEdgeConfig g₀) = U
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (mt hiff.mp h), if_neg h]
    simp only [starProj_apply, hinv, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp [hcard]
  have hneg1 : (-1 : ZMod Ly) ≠ 0 := fun h =>
    zmod_one_ne_zero hLy (calc (1 : ZMod Ly) = 0 + 1 := (zero_add _).symm
      _ = -1 + 1 := by rw [h]
      _ = 0 := neg_add_cancel 1)
  have hne01 : ((0 : ZMod Lx), (0 : ZMod Ly)) ≠ ((0 : ZMod Lx), (-1 : ZMod Ly)) := fun h =>
    hneg1 (congrArg Prod.snd h).symm
  have hhol_def : ∀ p : P Lx Ly,
      plaqHol (singleEdgeConfig (Lx := Lx) (Ly := Ly) g₀) p = 1 ↔ p ≠ (0, 0) ∧ p ≠ (0, -1) := by
    intro ⟨x, y⟩
    have htop : (x = 0 ∧ y + 1 = 0) ↔ (x = 0 ∧ y = -1) :=
      ⟨fun ⟨hx, hy⟩ => ⟨hx, by linear_combination hy⟩, fun ⟨hx, hy⟩ => ⟨hx, by linear_combination hy⟩⟩
    by_cases h00 : x = 0 ∧ y = 0
    · rcases h00 with ⟨rfl, rfl⟩; simp [plaqHol, singleEdgeConfig, hg₀, zmod_one_ne_zero hLy]
    · by_cases h01 : x = 0 ∧ y = -1
      · rcases h01 with ⟨rfl, rfl⟩; simp [plaqHol, singleEdgeConfig, hg₀, hneg1]
      · have htop' : ¬ (x = 0 ∧ y + 1 = 0) := fun h => h01 (htop.mp h)
        simp [plaqHol, singleEdgeConfig, h00, htop', Prod.ext_iff, h01]
  have hplaq : ∀ p : P Lx Ly,
      plaqProj G Lx Ly p ψ = if p = (0, 0) ∨ p = (0, -1) then 0 else ψ := fun p => funext fun U => by
    by_cases hor : p = (0, 0) ∨ p = (0, -1)
    · rw [if_pos hor, Pi.zero_apply, plaqProj_apply]
      by_cases hU : ∃ g : V Lx Ly → G, gaugeAct g (singleEdgeConfig g₀) = U
      · rcases hU with ⟨g, rfl⟩
        have hne1 : plaqHol (gaugeAct g (singleEdgeConfig g₀)) p ≠ 1 := fun h => by
          rw [plaqHol_gaugeAct_eq_one_iff, hhol_def] at h; exact hor.elim h.1 h.2
        simp [hne1]
      · simp [ψ, magPairState, hU]
    · rw [if_neg hor, plaqProj_apply]
      by_cases hU : ∃ g : V Lx Ly → G, gaugeAct g (singleEdgeConfig g₀) = U
      · rcases hU with ⟨g, rfl⟩
        have heq1 : plaqHol (gaugeAct g (singleEdgeConfig g₀)) p = 1 := by
          rw [plaqHol_gaugeAct_eq_one_iff, hhol_def]; exact not_or.mp hor
        simp [heq1]
      · simp [ψ, magPairState, hU]
  have hnot_gs : ψ ∉ groundSpaceQD G Lx Ly := fun hmem => by
    have h0 := hmem.2 (0, 0); rw [hplaq (0, 0), if_pos (Or.inl rfl)] at h0; exact hψ_ne h0.symm
  have hcard2 : (Finset.univ.filter (fun p : P Lx Ly => p = (0, 0) ∨ p = (0, -1))).card = 2 := by
    rw [show Finset.univ.filter (fun p : P Lx Ly => p = (0, 0) ∨ p = (0, -1)) = {(0, 0), (0, -1)} by ext p; simp,
      Finset.card_pair hne01]
  refine ⟨hψ_ne, hnot_gs, ?_⟩
  rw [H_QD, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.sum_apply]
  simp_rw [hstar, hplaq, sum_ite_zero_else]
  simp only [hcard2, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, groundEnergyQD]
  ext U; simp; ring

/-- Right-`C_{S₃}(swap01)`-invariant zero-mean charge wavefunction on `S₃`. -/
def s3SingleChargeFun (k : SymTFTS3.S3) : ℂ := if k 2 = 2 then 2 else -1
/-- Single-vertex electric-charge state in the transposition-flux sector of `𝒟(S₃)`. -/
noncomputable def s3SingleVertexState (Lx Ly : ℕ) : Hilb SymTFTS3.S3 Lx Ly :=
  open Classical in fun U =>
    if h : ∃ g : V Lx Ly → SymTFTS3.S3, gaugeAct g (canonFlat SymTFTS3.swap01 (1 : SymTFTS3.S3)) = U
    then s3SingleChargeFun (Classical.choose h (0, 0)) else 0

/-- **Strict Tightness of `Δ ≥ 1` for Non-Abelian `S₃`:** A single vertex excitation at `(0, 0)`
in the transposition-flux sector (`U₀ = canonFlat swap01 1`) is a nonzero eigenstate of `H_QD`
with exact energy `E₀ + 1` (impossible for Abelian groups). -/
theorem s3SingleVertexState_eigenstate (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    s3SingleVertexState Lx Ly ≠ 0 ∧
    s3SingleVertexState Lx Ly ∉ groundSpaceQD SymTFTS3.S3 Lx Ly ∧
    H_QD SymTFTS3.S3 Lx Ly (s3SingleVertexState Lx Ly) =
      ((groundEnergyQD Lx Ly + 1 : ℝ) : ℂ) • s3SingleVertexState Lx Ly := by
  classical
  set ψ : Hilb SymTFTS3.S3 Lx Ly := s3SingleVertexState Lx Ly
  let s : SymTFTS3.S3 := SymTFTS3.swap01
  let U₀ : Config SymTFTS3.S3 Lx Ly := canonFlat s (1 : SymTFTS3.S3)
  have hcharge_swap : ∀ k : SymTFTS3.S3, s3SingleChargeFun (k * s) = s3SingleChargeFun k := fun k => by
    have hs2 : s 2 = 2 := by decide
    simp only [s3SingleChargeFun, Equiv.Perm.mul_apply, hs2]
  have hcharge_sum : ∑ k : SymTFTS3.S3, s3SingleChargeFun k = 0 := by
    let fZ : SymTFTS3.S3 → ℤ := fun k => if k 2 = 2 then 2 else -1
    have hZ : ∑ k : SymTFTS3.S3, fZ k = 0 := by decide
    have hcast : ∀ k, s3SingleChargeFun k = (fZ k : ℂ) := fun k => by
      simp only [s3SingleChargeFun, fZ]; split_ifs <;> norm_num
    simp_rw [hcast]; exact_mod_cast hZ
  have hψ_eval : ∀ g : V Lx Ly → SymTFTS3.S3, ψ (gaugeAct g U₀) = s3SingleChargeFun (g (0, 0)) := fun g => by
    have hex : ∃ g' : V Lx Ly → SymTFTS3.S3, gaugeAct g' U₀ = gaugeAct g U₀ := ⟨g, rfl⟩
    dsimp only [ψ, s3SingleVertexState]; rw [dif_pos hex]
    set g' := Classical.choose hex
    have hg' : gaugeAct g' U₀ = gaugeAct g U₀ := Classical.choose_spec hex
    have hfix : gaugeAct (g⁻¹ * g') U₀ = U₀ := by
      rw [gaugeAct_mul, hg', ← gaugeAct_mul, inv_mul_cancel, gaugeAct_one]
    rcases gaugeAct_canonFlat_const hfix with ⟨_, hcomm, _⟩
    set c : SymTFTS3.S3 := (g⁻¹ * g') (0, 0)
    have hsc : s * c = c * s := by
      have h1 := congrArg (· * c) hcomm; simpa [c, mul_assoc] using h1.symm
    have hc_mem : c = 1 ∨ c = s := (SymTFTS3.centralizer_classS s (by decide) c).mp hsc
    have hg'0 : g' (0, 0) = g (0, 0) * c := by simp only [c, Pi.mul_apply, Pi.inv_apply, mul_inv_cancel_left]
    rw [hg'0]; rcases hc_mem with hc1 | hcs
    · simp [hc1]
    · rw [hcs, hcharge_swap]
  have hψ_ne : ψ ≠ 0 := fun h => by
    have h0 := congrFun h U₀; have h1 := hψ_eval 1; rw [gaugeAct_one] at h1
    rw [h1] at h0; norm_num [s3SingleChargeFun] at h0
  have hψ_zero : ∀ U : Config SymTFTS3.S3 Lx Ly, (¬ ∃ g : V Lx Ly → SymTFTS3.S3, gaugeAct g U₀ = U) →
      ψ U = 0 := fun U hU => by dsimp only [ψ, s3SingleVertexState]; rw [dif_neg hU]
  have hU₀_flat : IsFlat U₀ := (isFlat_canonFlat_iff s 1).mpr (by simp)
  have hplaq : ∀ p : P Lx Ly, plaqProj SymTFTS3.S3 Lx Ly p ψ = ψ := fun p => funext fun U => by
    rw [plaqProj_apply]
    by_cases hU : ∃ g : V Lx Ly → SymTFTS3.S3, gaugeAct g U₀ = U
    · rcases hU with ⟨g, rfl⟩; rw [if_pos (isFlat_gaugeAct g hU₀_flat p)]
    · rw [hψ_zero U hU]; split_ifs <;> rfl
  have hstar : ∀ v : V Lx Ly, starProj SymTFTS3.S3 Lx Ly v ψ = if v = (0, 0) then 0 else ψ :=
    fun v => funext fun U => by
      have hcard : (Fintype.card SymTFTS3.S3 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      by_cases hU : ∃ g : V Lx Ly → SymTFTS3.S3, gaugeAct g U₀ = U
      · rcases hU with ⟨g, rfl⟩
        have hstep : ∀ k : SymTFTS3.S3, ψ (vertexAct v k (gaugeAct g U₀)) =
            s3SingleChargeFun ((vertexGauge v k * g) (0, 0)) := fun k => by
          rw [vertexAct, ← gaugeAct_mul, hψ_eval]
        simp only [starProj_apply, hstep]
        by_cases hv : v = (0, 0)
        · subst hv; simp only [ite_true, Pi.zero_apply, Pi.mul_apply, vertexGauge]
          have hsum0 : ∑ k : SymTFTS3.S3, s3SingleChargeFun (k * g (0, 0)) = 0 :=
            (Fintype.sum_equiv (Equiv.mulRight (g (0, 0))) _ _ fun _ => rfl).trans hcharge_sum
          simp [hsum0]
        · have hv' : ((0 : ZMod Lx), (0 : ZMod Ly)) ≠ v := Ne.symm hv
          simp only [if_neg hv, Pi.mul_apply, vertexGauge, if_neg hv', one_mul, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul, hψ_eval]; field_simp [hcard]
      · have hUk_zero : ∀ k : SymTFTS3.S3, ψ (vertexAct v k U) = 0 := fun k =>
          hψ_zero _ fun ⟨g, hg⟩ => hU ⟨vertexGauge v k⁻¹ * g, by
            rw [gaugeAct_mul, hg, vertexAct, ← gaugeAct_mul, vertexGauge_mul, inv_mul_cancel,
              vertexGauge_one, gaugeAct_one]⟩
        simp only [starProj_apply, hUk_zero, Finset.sum_const_zero, mul_zero]
        split_ifs <;> simp [hψ_zero U hU]
  have hnot_gs : ψ ∉ groundSpaceQD SymTFTS3.S3 Lx Ly := fun hmem => by
    have h0 := hmem.1 (0, 0); rw [hstar (0, 0), if_pos rfl] at h0; exact hψ_ne h0.symm
  have hcard1 : (Finset.univ.filter (fun v : V Lx Ly => v = (0, 0))).card = 1 := by
    rw [show Finset.univ.filter (fun v : V Lx Ly => v = (0, 0)) = {(0, 0)} by ext v; simp,
      Finset.card_singleton]
  refine ⟨hψ_ne, hnot_gs, ?_⟩
  rw [H_QD, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.sum_apply]
  simp_rw [hstar, hplaq, sum_ite_zero_else]
  simp only [hcard1, Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, groundEnergyQD]
  ext U; simp; ring

/-! ### 2. Burnside Commuting-Triples Formula & Concrete Group Benchmarks -/

/-- Simultaneous conjugation `MulAction` of `G` on `CommPair G`. -/
@[instance_reducible] def commPairConjAction (G : Type*) [Group G] : MulAction G (CommPair G) where
  smul k p := ⟨(k * p.1.1 * k⁻¹, k * p.1.2 * k⁻¹), by
    have h := p.2
    calc k * p.1.1 * k⁻¹ * (k * p.1.2 * k⁻¹) = k * (p.1.1 * p.1.2) * k⁻¹ := by group
      _ = k * (p.1.2 * p.1.1) * k⁻¹ := by rw [h]
      _ = k * p.1.2 * k⁻¹ * (k * p.1.1 * k⁻¹) := by group⟩
  one_smul p := Subtype.ext (Prod.ext (by change 1 * p.1.1 * 1⁻¹ = p.1.1; simp)
    (by change 1 * p.1.2 * 1⁻¹ = p.1.2; simp))
  mul_smul k₁ k₂ p := Subtype.ext (Prod.ext
    (by change (k₁ * k₂) * p.1.1 * (k₁ * k₂)⁻¹ = k₁ * (k₂ * p.1.1 * k₂⁻¹) * k₁⁻¹; group)
    (by change (k₁ * k₂) * p.1.2 * (k₁ * k₂)⁻¹ = k₁ * (k₂ * p.1.2 * k₂⁻¹) * k₁⁻¹; group))

/-- **Burnside Commuting-Triples Formula:**
`dim(groundSpaceQD G Lx Ly) * |G| = |{(k, a, b) ∈ G³ : ab = ba, ka = ak, kb = bk}|`. -/
theorem card_commPairOrbits_mul_card (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    Fintype.card (Quotient (commPairConjSetoid G)) * Fintype.card G =
      ∑ k : G, ∑ a : G, ∑ b : G,
        if a * b = b * a ∧ k * a = a * k ∧ k * b = b * k then 1 else 0 := by
  classical
  let _ : MulAction G (CommPair G) := commPairConjAction G
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G (CommPair G)
  have horb_equiv : Quotient (commPairConjSetoid G) ≃ MulAction.orbitRel.Quotient G (CommPair G) :=
    Quotient.congr (Equiv.refl _) fun p q => by
      change (∃ k : G, k * p.1.1 * k⁻¹ = q.1.1 ∧ k * p.1.2 * k⁻¹ = q.1.2) ↔ (∃ k : G, k • q = p)
      constructor
      · rintro ⟨k, h1, h2⟩
        exact ⟨k⁻¹, Subtype.ext (Prod.ext (by change k⁻¹ * q.1.1 * (k⁻¹)⁻¹ = p.1.1; rw [← h1]; group)
          (by change k⁻¹ * q.1.2 * (k⁻¹)⁻¹ = p.1.2; rw [← h2]; group))⟩
      · rintro ⟨k, hk⟩
        have h1 : k * q.1.1 * k⁻¹ = p.1.1 := congrArg (fun x : CommPair G => x.1.1) hk
        have h2 : k * q.1.2 * k⁻¹ = p.1.2 := congrArg (fun x : CommPair G => x.1.2) hk
        exact ⟨k⁻¹, by rw [← h1]; group, by rw [← h2]; group⟩
  rw [Fintype.card_congr horb_equiv, ← hburn]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hfix : (MulAction.fixedBy (CommPair G) k) ≃
      {p : G × G // p.1 * p.2 = p.2 * p.1 ∧ k * p.1 = p.1 * k ∧ k * p.2 = p.2 * k} :=
    { toFun := fun x => ⟨x.1.1, x.1.2,
        by
          have h1 : k * x.1.1.1 * k⁻¹ = x.1.1.1 := congrArg (fun z : CommPair G => z.1.1) x.2
          simpa [mul_assoc] using congrArg (· * k) h1,
        by
          have h2 : k * x.1.1.2 * k⁻¹ = x.1.1.2 := congrArg (fun z : CommPair G => z.1.2) x.2
          simpa [mul_assoc] using congrArg (· * k) h2⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, Subtype.ext (Prod.ext
        (by change k * y.1.1 * k⁻¹ = y.1.1; rw [y.2.2.1]; group)
        (by change k * y.1.2 * k⁻¹ = y.1.2; rw [y.2.2.2]; group))⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  rw [Fintype.card_congr hfix, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]

/-- **Abelian Exact Degeneracy:** For every finite Abelian group `G`, `dim(groundSpaceQD) = |G|²`. -/
theorem finrank_groundSpaceQD_commGroup (G : Type*) [CommGroup G] [Fintype G] [DecidableEq G]
    (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    Module.finrank ℂ (groundSpaceQD G Lx Ly) = Fintype.card G ^ 2 := by
  rw [finrank_groundSpaceQD]
  have heq : Quotient (commPairConjSetoid G) ≃ G × G :=
    { toFun := Quotient.lift (fun p : CommPair G => p.1) fun p₁ p₂ h => by
        rcases h with ⟨k, h1, h2⟩
        exact Prod.ext (by simpa [mul_comm k, mul_assoc] using h1)
          (by simpa [mul_comm k, mul_assoc] using h2)
      invFun := fun p => Quotient.mk (commPairConjSetoid G) ⟨p, mul_comm p.1 p.2⟩
      left_inv := fun q => Quotient.inductionOn q fun ⟨_, _⟩ => rfl, right_inv := fun _ => rfl }
  rw [Fintype.card_congr heq, Fintype.card_prod, sq]

/-- Exact cyclic benchmark: `dim(groundSpaceQD ℤ_N Lx Ly) = N²` (recovering `4` for `ℤ₂`). -/
theorem finrank_groundSpaceQD_zmod (N : ℕ) [NeZero N] (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    Module.finrank ℂ (groundSpaceQD (Multiplicative (ZMod N)) Lx Ly) = N ^ 2 := by
  rw [finrank_groundSpaceQD_commGroup, Fintype.card_multiplicative, ZMod.card]

private lemma commTriples_S3 :
    (∑ g : SymTFTS3.S3, ∑ a : SymTFTS3.S3, ∑ b : SymTFTS3.S3,
      if a * b = b * a ∧ g * a = a * g ∧ g * b = b * g then 1 else 0) = 48 := by decide
private lemma commTriples_D8 :
    (∑ g : SymTFTD8.D8, ∑ a : SymTFTD8.D8, ∑ b : SymTFTD8.D8,
      if a * b = b * a ∧ g * a = a * g ∧ g * b = b * g then 1 else 0) = 176 := by
  simp_rw [SymTFTD8.sum_d8_list]; decide
private lemma commTriples_Q8 :
    (∑ g : RepQ8.Q8, ∑ a : RepQ8.Q8, ∑ b : RepQ8.Q8,
      if a * b = b * a ∧ g * a = a * g ∧ g * b = b * g then 1 else 0) = 176 := by
  simp_rw [RepQ8.sum_q8]; decide

/-- Exact `S₃` benchmark: `dim(groundSpaceQD S₃ Lx Ly) = 8 = |S3Anyon|`. -/
theorem finrank_groundSpaceQD_S3 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    Module.finrank ℂ (groundSpaceQD SymTFTS3.S3 Lx Ly) = 8 ∧
    Module.finrank ℂ (groundSpaceQD SymTFTS3.S3 Lx Ly) = Fintype.card SymTFTS3.S3Anyon := by
  have hburn := card_commPairOrbits_mul_card SymTFTS3.S3
  have hcard : Fintype.card SymTFTS3.S3 = 6 := by decide
  rw [commTriples_S3, hcard] at hburn
  have h8 : Module.finrank ℂ (groundSpaceQD SymTFTS3.S3 Lx Ly) = 8 := by rw [finrank_groundSpaceQD]; omega
  exact ⟨h8, h8.trans (by decide : (8 : ℕ) = Fintype.card SymTFTS3.S3Anyon)⟩
/-- Exact `D₈` benchmark: `dim(groundSpaceQD D₈ Lx Ly) = 22 = |D8Anyon|`. -/
theorem finrank_groundSpaceQD_D8 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    Module.finrank ℂ (groundSpaceQD SymTFTD8.D8 Lx Ly) = 22 ∧
    Module.finrank ℂ (groundSpaceQD SymTFTD8.D8 Lx Ly) = Fintype.card SymTFTD8.D8Anyon := by
  have hburn := card_commPairOrbits_mul_card SymTFTD8.D8
  rw [commTriples_D8, RepD8.d8_card] at hburn
  have h22 : Module.finrank ℂ (groundSpaceQD SymTFTD8.D8 Lx Ly) = 22 := by rw [finrank_groundSpaceQD]; omega
  exact ⟨h22, h22.trans SymTFTD8.card_d8Anyon.symm⟩
/-- Exact `Q₈` benchmark: `dim(groundSpaceQD Q₈ Lx Ly) = 22 = |Q8Anyon|`. -/
theorem finrank_groundSpaceQD_Q8 (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    Module.finrank ℂ (groundSpaceQD RepQ8.Q8 Lx Ly) = 22 ∧
    Module.finrank ℂ (groundSpaceQD RepQ8.Q8 Lx Ly) = Fintype.card RepQ8.Q8Anyon := by
  have hburn := card_commPairOrbits_mul_card RepQ8.Q8
  rw [commTriples_Q8, RepQ8.q8_card] at hburn
  have h22 : Module.finrank ℂ (groundSpaceQD RepQ8.Q8 Lx Ly) = 22 := by rw [finrank_groundSpaceQD]; omega
  exact ⟨h22, h22.trans RepQ8.card_q8Anyon.symm⟩

/-! ### 3. Non-Abelian `Rep(G)` Electric Wilson-Loop Operators & `S₃` Lattice Fusion Law -/

/-- Class-function invariance: `χ(k g k⁻¹) = χ(g)` for all `g, k ∈ G`. -/
def IsClassFun {G : Type*} [Group G] (χ : G → ℂ) : Prop := ∀ g k : G, χ (k * g * k⁻¹) = χ g
/-- Non-contractible `x`-cycle electric Wilson-loop operator `(W_χ ψ)(U) = χ(holX U) · ψ(U)`. -/
def wilsonLoopX {G : Type*} [Group G] (Lx Ly : ℕ) (χ : G → ℂ) : Op G Lx Ly where
  toFun ψ U := χ (holX U) * ψ U
  map_add' ψ φ := by funext U; simp [mul_add]
  map_smul' c ψ := by funext U; simp; ring
lemma wilsonLoopX_apply {G : Type*} [Group G] {Lx Ly : ℕ} (χ : G → ℂ)
    (ψ : Hilb G Lx Ly) (U : Config G Lx Ly) : wilsonLoopX Lx Ly χ ψ U = χ (holX U) * ψ U := rfl
theorem wilsonLoopX_one {G : Type*} [Group G] (Lx Ly : ℕ) :
    wilsonLoopX (G := G) Lx Ly (fun _ => 1) = 1 := op_ext fun ψ U => by simp [wilsonLoopX_apply]
theorem wilsonLoopX_add {G : Type*} [Group G] (Lx Ly : ℕ) (χ₁ χ₂ : G → ℂ) :
    wilsonLoopX Lx Ly χ₁ + wilsonLoopX Lx Ly χ₂ = wilsonLoopX Lx Ly (fun g => χ₁ g + χ₂ g) :=
  op_ext fun ψ U => by simp [wilsonLoopX_apply, add_mul]
theorem wilsonLoopX_mul {G : Type*} [Group G] (Lx Ly : ℕ) (χ₁ χ₂ : G → ℂ) :
    wilsonLoopX Lx Ly χ₁ * wilsonLoopX Lx Ly χ₂ = wilsonLoopX Lx Ly (fun g => χ₁ g * χ₂ g) :=
  op_ext fun ψ U => by simp [Module.End.mul_apply, wilsonLoopX_apply, mul_assoc]
theorem wilsonLoopX_comm_starProj {G : Type*} [Group G] [Fintype G] (Lx Ly : ℕ)
    {χ : G → ℂ} (hχ : IsClassFun χ) (v : V Lx Ly) :
    wilsonLoopX Lx Ly χ * starProj G Lx Ly v = starProj G Lx Ly v * wilsonLoopX Lx Ly χ := by
  refine op_ext fun ψ U => ?_
  simp only [Module.End.mul_apply, wilsonLoopX_apply, starProj_apply, vertexAct, holX_gaugeAct,
    hχ (holX U), ← Finset.mul_sum]; ring
theorem wilsonLoopX_comm_plaqProj {G : Type*} [Group G] [DecidableEq G] (Lx Ly : ℕ)
    (χ : G → ℂ) (p : P Lx Ly) :
    wilsonLoopX Lx Ly χ * plaqProj G Lx Ly p = plaqProj G Lx Ly p * wilsonLoopX Lx Ly χ :=
  op_ext fun ψ U => by simp only [Module.End.mul_apply, wilsonLoopX_apply, plaqProj_apply]; split_ifs <;> simp
/-- Every class-function Wilson loop `W_χ` is an exact symmetry of `H_QD` (`[W_χ, H_QD] = 0`). -/
theorem wilsonLoopX_comm_H_QD {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] {χ : G → ℂ} (hχ : IsClassFun χ) :
    wilsonLoopX Lx Ly χ * H_QD G Lx Ly = H_QD G Lx Ly * wilsonLoopX Lx Ly χ :=
  comm_H_QD (wilsonLoopX Lx Ly χ) (wilsonLoopX_comm_starProj Lx Ly hχ) (wilsonLoopX_comm_plaqProj Lx Ly χ)

/-- Eigenvalue action of `W_χ` on the topological ground-state basis vector `gsVecQD ⟦(a, b)⟧`. -/
theorem wilsonLoopX_gsVecQD {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {Lx Ly : ℕ} [NeZero Lx] [NeZero Ly] {χ : G → ℂ} (hχ : IsClassFun χ)
    (a b : G) (hab : a * b = b * a) :
    wilsonLoopX Lx Ly χ (gsVecQD G Lx Ly (Quotient.mk (commPairConjSetoid G) ⟨(a, b), hab⟩)) =
      χ a • gsVecQD G Lx Ly (Quotient.mk (commPairConjSetoid G) ⟨(a, b), hab⟩) := by
  funext U; simp only [wilsonLoopX_apply, Pi.smul_apply, smul_eq_mul, gsVecQD]
  by_cases hU : IsFlat U
  · rw [dif_pos hU]
    by_cases heq : flatOrbitClass U hU = Quotient.mk (commPairConjSetoid G) ⟨(a, b), hab⟩
    · rw [if_pos heq, mul_one, mul_one]
      rcases Quotient.exact heq with ⟨k, h1, _⟩; dsimp only at h1
      have h1' : holX U = k⁻¹ * a * (k⁻¹)⁻¹ := by rw [← h1]; group
      rw [h1', hχ]
    · rw [if_neg heq, mul_zero, mul_zero]
  · rw [dif_neg hU, mul_zero, mul_zero]

/-- Complexified irreducible characters of `Rep(S₃)`. -/
def s3CharC (a : RepS3.RepS3Obj) (g : SymTFTS3.S3) : ℂ := (RepS3.repChar a g : ℂ)
theorem isClassFun_s3CharC (a : RepS3.RepS3Obj) : IsClassFun (s3CharC a) := fun g k => by
  unfold s3CharC RepS3.repChar
  cases a
  · simp [RepS3.trivRep]
  · simp only [map_mul]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]
  · simp only [map_mul]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]
theorem wilsonLoopX_s3_triv (Lx Ly : ℕ) : wilsonLoopX Lx Ly (s3CharC .triv) = 1 := by
  have h1 : s3CharC .triv = fun _ => 1 := funext fun g => by
    simp [s3CharC, RepS3.repChar, RepS3.trivRep, Matrix.trace]
  rw [h1, wilsonLoopX_one]

/-- **Concrete Non-Abelian Lattice Fusion Law on `T²(L_x, L_y)`:**
`W_E * W_E = 1 + W_ε + W_E` as exact linear operators on `Hilb S₃ Lx Ly`. -/
theorem wilsonLoopX_s3_std_sq (Lx Ly : ℕ) :
    wilsonLoopX Lx Ly (s3CharC .std) * wilsonLoopX Lx Ly (s3CharC .std) =
      1 + wilsonLoopX Lx Ly (s3CharC .sign) + wilsonLoopX Lx Ly (s3CharC .std) := by
  rw [← wilsonLoopX_s3_triv Lx Ly, wilsonLoopX_mul, wilsonLoopX_add, wilsonLoopX_add]
  congr 1; funext g; have hmul := RepS3.repChar_mul .std .std g
  have hsum : ∑ c : RepS3.RepS3Obj, (RepS3.fusionCoeff .std .std c : ℝ) * RepS3.repChar c g =
      RepS3.repChar .triv g + RepS3.repChar .sign g + RepS3.repChar .std g := by
    change ({.triv, .sign, .std} : Finset RepS3.RepS3Obj).sum _ = _; simp [RepS3.fusionCoeff, add_assoc]
  rw [hsum] at hmul; simpa [s3CharC] using congrArg Complex.ofReal hmul

/-- **Strict Non-Invertibility of `W_E` on `groundSpaceQD S₃ Lx Ly`:**
`W_E` acts as `2` on the trivial-holonomy ground state and annihilates the transposition-holonomy
ground state, hence admits no left inverse even when restricted to `groundSpaceQD S₃ Lx Ly`. -/
theorem wilsonLoopX_s3_std_noninvertible (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] :
    (∃ ψ₁ ∈ groundSpaceQD SymTFTS3.S3 Lx Ly, ψ₁ ≠ 0 ∧
      wilsonLoopX Lx Ly (s3CharC .std) ψ₁ = (2 : ℂ) • ψ₁) ∧
    (∃ ψ_s ∈ groundSpaceQD SymTFTS3.S3 Lx Ly, ψ_s ≠ 0 ∧
      wilsonLoopX Lx Ly (s3CharC .std) ψ_s = 0) ∧
    (¬ ∃ R : Op SymTFTS3.S3 Lx Ly, ∀ ψ ∈ groundSpaceQD SymTFTS3.S3 Lx Ly,
      R (wilsonLoopX Lx Ly (s3CharC .std) ψ) = ψ) := by
  let q₁ : Quotient (commPairConjSetoid SymTFTS3.S3) := Quotient.mk _ ⟨(1, 1), rfl⟩
  let q_s : Quotient (commPairConjSetoid SymTFTS3.S3) := Quotient.mk _ ⟨(SymTFTS3.swap01, 1), by simp⟩
  have hχ1 : s3CharC .std 1 = 2 := by
    have h := RepS3.repChar_one .std; simp [RepS3.qDim] at h; simp [s3CharC, h]
  have hχs : s3CharC .std SymTFTS3.swap01 = 0 := by
    have hs2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
    have htr : RepS3.repChar .std SymTFTS3.swap01 = 0 := by
      simp [RepS3.repChar, RepS3.stdRep, RepS3.stdRepIntMatrix, RepS3.stdBasis, SymTFTS3.swap01,
        Matrix.trace, Fin.sum_univ_two, hs2]
    simp [s3CharC, htr]
  have hW1 : wilsonLoopX Lx Ly (s3CharC .std) (gsVecQD SymTFTS3.S3 Lx Ly q₁) =
      (2 : ℂ) • gsVecQD SymTFTS3.S3 Lx Ly q₁ := by
    simpa [q₁, hχ1] using wilsonLoopX_gsVecQD (Lx := Lx) (Ly := Ly) (isClassFun_s3CharC .std) (1 : SymTFTS3.S3) 1 rfl
  have hWs : wilsonLoopX Lx Ly (s3CharC .std) (gsVecQD SymTFTS3.S3 Lx Ly q_s) = 0 := by
    simpa [q_s, hχs] using wilsonLoopX_gsVecQD (Lx := Lx) (Ly := Ly) (isClassFun_s3CharC .std) SymTFTS3.swap01 1 (by simp)
  refine ⟨⟨gsVecQD SymTFTS3.S3 Lx Ly q₁, gsVecQD_mem_groundSpaceQD q₁, gsVecQD_ne_zero q₁, hW1⟩,
    ⟨gsVecQD SymTFTS3.S3 Lx Ly q_s, gsVecQD_mem_groundSpaceQD q_s, gsVecQD_ne_zero q_s, hWs⟩, ?_⟩
  rintro ⟨R, hR⟩
  have h0 := hR (gsVecQD SymTFTS3.S3 Lx Ly q_s) (gsVecQD_mem_groundSpaceQD q_s)
  rw [hWs, map_zero] at h0; exact gsVecQD_ne_zero q_s h0.symm

/-- **Master Theorem for Kitaev's Non-Abelian Quantum Double Lattice Model `H_{𝒟(G)}` on `T²(L_x, L_y)`:**
Bundles commuting self-adjoint projectors, unconditional volume-uniform spectral gap `Δ ≥ 1`,
general `E₀ + 2` and tight `S₃` `E₀ + 1` excited eigenstates, exact topological ground-state
degeneracy `|Comm₂(G) / G|` for arbitrary finite `G` and benchmarks (`ℤ_N ↦ N²`, `S₃ ↦ 8`,
`D₈ ↦ 22`, `Q₈ ↦ 22`), and non-Abelian `Rep(S₃)` Wilson-loop symmetry (`[W_χ, H_QD] = 0`,
`W_E² = 1 + W_ε + W_E`, strict non-invertibility on `groundSpaceQD`). -/
theorem kitaev_quantum_double_lattice_master (Lx Ly : ℕ) [NeZero Lx] [NeZero Ly] (hLy : 2 ≤ Ly) :
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (v : V Lx Ly) (p : P Lx Ly),
      starProj G Lx Ly v * starProj G Lx Ly v = starProj G Lx Ly v ∧
      plaqProj G Lx Ly p * plaqProj G Lx Ly p = plaqProj G Lx Ly p ∧
      starProj G Lx Ly v * plaqProj G Lx Ly p = plaqProj G Lx Ly p * starProj G Lx Ly v) ∧
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (ψ : Hilb G Lx Ly) (E : ℝ),
      ψ ∉ groundSpaceQD G Lx Ly → H_QD G Lx Ly ψ = (E : ℂ) • ψ → groundEnergyQD Lx Ly + 1 ≤ E) ∧
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G] (g₀ : G), g₀ ≠ 1 →
      magPairState G (Lx := Lx) (Ly := Ly) g₀ ∉ groundSpaceQD G Lx Ly ∧
      H_QD G Lx Ly (magPairState G (Lx := Lx) (Ly := Ly) g₀) =
        ((groundEnergyQD Lx Ly + 2 : ℝ) : ℂ) • magPairState G (Lx := Lx) (Ly := Ly) g₀) ∧
    (s3SingleVertexState Lx Ly ∉ groundSpaceQD SymTFTS3.S3 Lx Ly ∧
      H_QD SymTFTS3.S3 Lx Ly (s3SingleVertexState Lx Ly) =
        ((groundEnergyQD Lx Ly + 1 : ℝ) : ℂ) • s3SingleVertexState Lx Ly) ∧
    (∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
      Module.finrank ℂ (groundSpaceQD G Lx Ly) = Fintype.card (Quotient (commPairConjSetoid G))) ∧
    (∀ (N : ℕ) [NeZero N], Module.finrank ℂ (groundSpaceQD (Multiplicative (ZMod N)) Lx Ly) = N ^ 2) ∧
    (Module.finrank ℂ (groundSpaceQD SymTFTS3.S3 Lx Ly) = 8 ∧
      Module.finrank ℂ (groundSpaceQD SymTFTD8.D8 Lx Ly) = 22 ∧
      Module.finrank ℂ (groundSpaceQD RepQ8.Q8 Lx Ly) = 22) ∧
    (∀ a : RepS3.RepS3Obj,
      wilsonLoopX Lx Ly (s3CharC a) * H_QD SymTFTS3.S3 Lx Ly =
        H_QD SymTFTS3.S3 Lx Ly * wilsonLoopX Lx Ly (s3CharC a)) ∧
    (wilsonLoopX Lx Ly (s3CharC .std) * wilsonLoopX Lx Ly (s3CharC .std) =
      1 + wilsonLoopX Lx Ly (s3CharC .sign) + wilsonLoopX Lx Ly (s3CharC .std)) ∧
    (¬ ∃ R : Op SymTFTS3.S3 Lx Ly, ∀ ψ ∈ groundSpaceQD SymTFTS3.S3 Lx Ly,
      R (wilsonLoopX Lx Ly (s3CharC .std) ψ) = ψ) :=
  ⟨fun G _ _ _ v p => ⟨starProj_sq G Lx Ly v, plaqProj_sq G Lx Ly p, starProj_plaqProj_comm G Lx Ly v p⟩,
   fun _ _ _ _ _ _ hnot hE => spectral_gap_unconditional hnot hE,
   fun _ _ _ _ _ hg₀ => ⟨(magPairState_eigenstate hLy hg₀).2.1, (magPairState_eigenstate hLy hg₀).2.2⟩,
   ⟨(s3SingleVertexState_eigenstate Lx Ly).2.1, (s3SingleVertexState_eigenstate Lx Ly).2.2⟩,
   fun G _ _ _ => finrank_groundSpaceQD G Lx Ly,
   fun N _ => finrank_groundSpaceQD_zmod N Lx Ly,
   ⟨(finrank_groundSpaceQD_S3 Lx Ly).1, (finrank_groundSpaceQD_D8 Lx Ly).1, (finrank_groundSpaceQD_Q8 Lx Ly).1⟩,
   fun a => wilsonLoopX_comm_H_QD Lx Ly (isClassFun_s3CharC a),
   wilsonLoopX_s3_std_sq Lx Ly,
   (wilsonLoopX_s3_std_noninvertible Lx Ly).2.2⟩

end EverythingIsALie.TQFT.QuantumDoubleLattice
