/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.Classical.SpinHaarMeasure
import EverythingIsALie.CompactLie.Classical.SOOddHaarWeylIntegration
import EverythingIsALie.CompactLie.Classical.SOEvenHaarWeylIntegration
import EverythingIsALie.Lie.Representations.SOOddSpinorRepBridge

/-!
# All-Rank `Spin(n)` Lifted Tori, Haar-Measure Weyl Integration, and Clifford Spinor Representations

Extends `CompactSpinHaarMeasure` with:
1. Lifted Givens maximal tori `spinEvenTorus k` and `spinOddTorus k` projecting onto
   `soEvenTorus k` and `soOddTorus k`, yielding the all-rank `Spin(2k + 1)` (`k ≥ 1`) and
   `Spin(2k)` (`k ≥ 2`) Haar-measure Weyl integration formulas (general, `ℤ₂`-even, and pullback).
2. Genuine all-rank Clifford spinor group representations via `CliffordAlgebra.lift` on the
   `2^k`-dimensional fermionic Fock space `FockState k`:
   - `spinOddSpinorRep k` (`dim = 2^k`) on `CompactSpin (2 * k + 1)`;
   - `spinEvenDiracRep k` (`dim = 2^k`) splitting into chiral half-spinor representations
     `spinEvenChiralRep k true` (`S⁺`, `dim = 2^(k - 1)`) and `spinEvenChiralRep k false`
     (`S⁻`, `dim = 2^(k - 1)`) on `CompactSpin (2 * k)`.
3. Continuity, conjugation invariance, `spinNegOne` oddness, dimensions at `1`, exact
   maximal-torus diagonalization and character formulas (`spinOddSpinorChar_torus`,
   `spinEvenChiralChar_torus`, `spinEvenChiralChar_add_sub_torus`), and complex-conjugation parity
   (`star_spinEvenChiralChar_torus`).
-/

namespace EverythingIsALie.CompactLie.SpinHaar

open scoped Matrix BigOperators ENNReal Topology
open MeasureTheory TopologicalSpace CliffordAlgebra
open CompactSpin (E Cl clι negSqQ negSqQ_eq_neg_sum_sq CompactSpin spinCoverHom spinCoverHom_spinPair
  spinCoverHom_spinGivens_basisVec spinGivens spinGivens_val spinNegOne spinNegOne_sq
  reflectPairSO reflectMat_mulVec dot_basisVec_self dot_basisVec_ne)
open SOEvenSpinorRepBridge (FockState hammingWeight fCreate fAnnih gammaP gammaM gammaMat
  etaKK etaKKBilin clifford_clKK_anticomm chiralitySign chiralityOp chiralityOp_sq
  chiralityOp_anticomm_gamma chiralPred ChiralState chiralStates chiralStates_card
  fCreate_anticomm fAnnih_anticomm fCreate_mul_fAnnih_self fAnnih_mul_fCreate_self)

noncomputable section

/-! ### 1. Lifted Maximal Tori and All-Rank `Spin(2k + 1)` / `Spin(2k)` Haar-Measure Weyl Integration -/

private lemma spinCoverHom_spinGivens_other {n : ℕ} {i j m : Fin n} (hij : i ≠ j) (hmi : m ≠ i) (hmj : m ≠ j) (θ : ℝ) :
    (spinCoverHom n (spinGivens hij θ)).1.1 *ᵥ CompactSpin.basisVec m = CompactSpin.basisVec m := by
  have hi : CompactSpin.basisVec i ⬝ᵥ CompactSpin.basisVec m = 0 := dot_basisVec_ne hmi.symm
  have hj : CompactSpin.basisVec j ⬝ᵥ CompactSpin.basisVec m = 0 := dot_basisVec_ne hmj.symm
  rw [spinGivens, spinCoverHom_spinPair]
  simp only [reflectPairSO, ← Matrix.mulVec_mulVec, reflectMat_mulVec, CompactSpin.reflect, CompactSpin.dot,
    add_dotProduct, smul_dotProduct, smul_eq_mul, hi, hj]; simp [hi]

private lemma spinGivens_pair_ne {n k : ℕ} (hn : 2 * k ≤ n) (j : Fin k) :
    (⟨2 * j.1, by omega⟩ : Fin n) ≠ ⟨2 * j.1 + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega

/-- Lifted maximal tori `T^k → CompactSpin (2 * k)` and `T^k → CompactSpin (2 * k + 1)`. -/
def spinEvenTorus (k : ℕ) (θ : Fin k → ℝ) : CompactSpin (2 * k) :=
  ((List.finRange k).map (fun j => spinGivens (spinGivens_pair_ne (le_refl (2 * k)) j) (θ j))).prod
def spinOddTorus (k : ℕ) (θ : Fin k → ℝ) : CompactSpin (2 * k + 1) :=
  ((List.finRange k).map (fun j => spinGivens (spinGivens_pair_ne (by omega : 2 * k ≤ 2 * k + 1) j) (θ j))).prod

private lemma spinTorus_cover_basisVec {n k : ℕ} (hn : 2 * k ≤ n) (θ : Fin k → ℝ) (m : Fin n) :
    ∀ L : List (Fin k), L.Nodup →
      (spinCoverHom n ((L.map (fun j => spinGivens (spinGivens_pair_ne hn j) (θ j))).prod)).1.1 *ᵥ CompactSpin.basisVec m =
        if hlt : m.1 / 2 < k then
          if (⟨m.1 / 2, hlt⟩ : Fin k) ∈ L then
            if m.1 % 2 = 0 then
              Real.cos (θ ⟨m.1 / 2, hlt⟩) • CompactSpin.basisVec ⟨2 * (m.1 / 2), by omega⟩ +
                Real.sin (θ ⟨m.1 / 2, hlt⟩) • CompactSpin.basisVec ⟨2 * (m.1 / 2) + 1, by omega⟩
            else
              (-Real.sin (θ ⟨m.1 / 2, hlt⟩)) • CompactSpin.basisVec ⟨2 * (m.1 / 2), by omega⟩ +
                Real.cos (θ ⟨m.1 / 2, hlt⟩) • CompactSpin.basisVec ⟨2 * (m.1 / 2) + 1, by omega⟩
          else CompactSpin.basisVec m
        else CompactSpin.basisVec m
  | [], _ => by simp
  | j :: t, hnd => by
    obtain ⟨hjt, htn⟩ := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.prod_cons, map_mul]
    change ((spinCoverHom n (spinGivens (spinGivens_pair_ne hn j) (θ j))).1.1 *
        (spinCoverHom n ((t.map (fun r => spinGivens (spinGivens_pair_ne hn r) (θ r))).prod)).1.1) *ᵥ CompactSpin.basisVec m = _
    rw [← Matrix.mulVec_mulVec, spinTorus_cover_basisVec hn θ m t htn]
    by_cases hmj : m.1 / 2 = j.1
    · have hlt : m.1 / 2 < k := hmj ▸ j.isLt
      have hj_eq : (⟨m.1 / 2, hlt⟩ : Fin k) = j := Fin.ext hmj
      have hnot : (⟨m.1 / 2, hlt⟩ : Fin k) ∉ t := by rwa [hj_eq]
      have hmem : (⟨m.1 / 2, hlt⟩ : Fin k) ∈ j :: t := by rw [hj_eq]; exact List.mem_cons_self ..
      simp only [dif_pos hlt, if_neg hnot, if_pos hmem]
      have hgiv := spinCoverHom_spinGivens_basisVec (spinGivens_pair_ne hn j) (θ j)
      have he0 : (⟨2 * (m.1 / 2), by omega⟩ : Fin n) = ⟨2 * j.1, by omega⟩ := Fin.ext (by dsimp; omega)
      have he1 : (⟨2 * (m.1 / 2) + 1, by omega⟩ : Fin n) = ⟨2 * j.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      by_cases hm0 : m.1 % 2 = 0
      · rw [if_pos hm0, hj_eq, he0, he1]; simpa [show m = ⟨2 * j.1, by omega⟩ from Fin.ext (by dsimp; omega)] using hgiv.1
      · rw [if_neg hm0, hj_eq, he0, he1]; simpa [show m = ⟨2 * j.1 + 1, by omega⟩ from Fin.ext (by dsimp; omega)] using hgiv.2
    · have hmi : m ≠ ⟨2 * j.1, by omega⟩ := fun h => hmj (by have := congrArg Fin.val h; dsimp at this; omega)
      have hmj' : m ≠ ⟨2 * j.1 + 1, by omega⟩ := fun h => hmj (by have := congrArg Fin.val h; dsimp at this; omega)
      by_cases hlt : m.1 / 2 < k
      · have h1 : (⟨2 * (m.1 / 2), by omega⟩ : Fin n) ≠ ⟨2 * j.1, by omega⟩ := fun h => hmj (by have := congrArg Fin.val h; dsimp at this; omega)
        have h2 : (⟨2 * (m.1 / 2), by omega⟩ : Fin n) ≠ ⟨2 * j.1 + 1, by omega⟩ := fun h => hmj (by have := congrArg Fin.val h; dsimp at this; omega)
        have h3 : (⟨2 * (m.1 / 2) + 1, by omega⟩ : Fin n) ≠ ⟨2 * j.1, by omega⟩ := fun h => hmj (by have := congrArg Fin.val h; dsimp at this; omega)
        have h4 : (⟨2 * (m.1 / 2) + 1, by omega⟩ : Fin n) ≠ ⟨2 * j.1 + 1, by omega⟩ := fun h => hmj (by have := congrArg Fin.val h; dsimp at this; omega)
        by_cases hmt : (⟨m.1 / 2, hlt⟩ : Fin k) ∈ t
        · simp only [dif_pos hlt, if_pos hmt, if_pos (List.mem_cons_of_mem j hmt)]
          split_ifs <;> simp only [Matrix.mulVec_add, Matrix.mulVec_smul,
            spinCoverHom_spinGivens_other (spinGivens_pair_ne hn j) h1 h2, spinCoverHom_spinGivens_other (spinGivens_pair_ne hn j) h3 h4]
        · have hnot' : (⟨m.1 / 2, hlt⟩ : Fin k) ∉ j :: t := fun hm => (List.mem_cons.mp hm).elim (fun heq => hmj (congrArg Fin.val heq)) hmt
          simp only [dif_pos hlt, if_neg hmt, if_neg hnot']; exact spinCoverHom_spinGivens_other (spinGivens_pair_ne hn j) hmi hmj' (θ j)
      · simp only [dif_neg hlt]; exact spinCoverHom_spinGivens_other (spinGivens_pair_ne hn j) hmi hmj' (θ j)

private lemma spinTorus_entry_eq_rot2 {n k : ℕ} (hn : 2 * k ≤ n) (θ : Fin k → ℝ) (a b : Fin n) (ha : a.1 < 2 * k) (hb : b.1 < 2 * k) :
    (if b.1 % 2 = 0 then
        Real.cos (θ ⟨b.1 / 2, by omega⟩) • CompactSpin.basisVec (⟨2 * (b.1 / 2), by omega⟩ : Fin n) +
          Real.sin (θ ⟨b.1 / 2, by omega⟩) • CompactSpin.basisVec (⟨2 * (b.1 / 2) + 1, by omega⟩ : Fin n)
      else
        (-Real.sin (θ ⟨b.1 / 2, by omega⟩)) • CompactSpin.basisVec (⟨2 * (b.1 / 2), by omega⟩ : Fin n) +
          Real.cos (θ ⟨b.1 / 2, by omega⟩) • CompactSpin.basisVec (⟨2 * (b.1 / 2) + 1, by omega⟩ : Fin n)) a =
      (soEvenTorus k θ).1.1 ⟨a.1, ha⟩ ⟨b.1, hb⟩ := by
  rw [soEvenTorus_apply]
  by_cases hdiv : a.1 / 2 = b.1 / 2
  · rw [if_pos hdiv]
    have ha2 : a.1 % 2 = 0 ∨ a.1 % 2 = 1 := by omega
    have hb2 : b.1 % 2 = 0 ∨ b.1 % 2 = 1 := by omega
    have hneq : (⟨2 * (b.1 / 2), by omega⟩ : Fin n) ≠ ⟨2 * (b.1 / 2) + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
    rcases ha2 with ha2 | ha2
    · have hae : a = ⟨2 * (b.1 / 2), by omega⟩ := Fin.ext (by dsimp; omega)
      rcases hb2 with hb2 | hb2 <;> simp [hae, hb2, rot2SO, CompactSpin.basisVec, hneq]
    · have hae : a = ⟨2 * (b.1 / 2) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rcases hb2 with hb2 | hb2 <;> (simp [hae, hb2, rot2SO, CompactSpin.basisVec, hneq.symm]; congr 2; ext; dsimp; omega)
  · rw [if_neg hdiv]
    have h1 : a ≠ ⟨2 * (b.1 / 2), by omega⟩ := fun h => hdiv (by have := congrArg Fin.val h; dsimp at this; omega)
    have h2 : a ≠ ⟨2 * (b.1 / 2) + 1, by omega⟩ := fun h => hdiv (by have := congrArg Fin.val h; dsimp at this; omega)
    split_ifs <;> simp [CompactSpin.basisVec, h1, h2]

/-- Exact double-cover projections of `spinEvenTorus` and `spinOddTorus` onto `soEvenTorus` and `soOddTorus`. -/
theorem spinCoverHom_spinEvenTorus (k : ℕ) (θ : Fin k → ℝ) :
    spinCoverHom (2 * k) (spinEvenTorus k θ) = soEvenTorus k θ := by
  apply Subtype.ext; apply Subtype.ext; ext a b
  have hcol := congrFun (spinTorus_cover_basisVec (le_refl (2 * k)) θ b (List.finRange k) (List.nodup_finRange k)) a
  rw [dif_pos (by omega : b.1 / 2 < k), if_pos (List.mem_finRange _)] at hcol
  rw [show (spinCoverHom (2 * k) (spinEvenTorus k θ)).1.1 a b = ((spinCoverHom (2 * k) (spinEvenTorus k θ)).1.1 *ᵥ CompactSpin.basisVec b) a by simp [CompactSpin.basisVec, Matrix.mulVec_single]]
  unfold spinEvenTorus; rw [hcol]; exact spinTorus_entry_eq_rot2 (le_refl (2 * k)) θ a b a.isLt b.isLt

theorem spinCoverHom_spinOddTorus (k : ℕ) (θ : Fin k → ℝ) :
    spinCoverHom (2 * k + 1) (spinOddTorus k θ) = soOddTorus k θ := by
  apply Subtype.ext; apply Subtype.ext; ext a b
  have hcol := congrFun (spinTorus_cover_basisVec (by omega : 2 * k ≤ 2 * k + 1) θ b (List.finRange k) (List.nodup_finRange k)) a
  rw [show (spinCoverHom (2 * k + 1) (spinOddTorus k θ)).1.1 a b = ((spinCoverHom (2 * k + 1) (spinOddTorus k θ)).1.1 *ᵥ CompactSpin.basisVec b) a by simp [CompactSpin.basisVec, Matrix.mulVec_single]]
  unfold spinOddTorus; rw [hcol, soOddTorus_apply]
  by_cases hblt : b.1 < 2 * k
  · rw [dif_pos (by omega : b.1 / 2 < k), if_pos (List.mem_finRange _)]
    by_cases halt : a.1 < 2 * k
    · simp only [halt, hblt, ↓reduceDIte]; exact spinTorus_entry_eq_rot2 (by omega : 2 * k ≤ 2 * k + 1) θ a b halt hblt
    · have h1 : a ≠ ⟨2 * (b.1 / 2), by omega⟩ := fun h => halt (by have := congrArg Fin.val h; dsimp at this; omega)
      have h2 : a ≠ ⟨2 * (b.1 / 2) + 1, by omega⟩ := fun h => halt (by have := congrArg Fin.val h; dsimp at this; omega)
      have hbne : b.1 ≠ 2 * k := by omega
      simp only [halt, ↓reduceDIte, hbne, ↓reduceIte]; split_ifs <;> simp [CompactSpin.basisVec, h1, h2]
  · have hb2k : b.1 = 2 * k := by omega
    rw [dif_neg (by omega : ¬ b.1 / 2 < k)]
    by_cases halt : a.1 < 2 * k
    · have hab : a ≠ b := fun h => hblt (h ▸ halt); simp [halt, hblt, hab, CompactSpin.basisVec]
    · have hab : a = b := Fin.ext (by omega); subst hab; simp [hb2k, CompactSpin.basisVec]

/-- **All-Rank (`k ≥ 1`) `Spin(2k + 1)` Haar-Measure Weyl Integration Formula** for every continuous
class function `f : CompactSpin (2 * k + 1) → ℂ`. -/
theorem compact_spinOdd_haar_weyl_integration {k : ℕ} (hk : 1 ≤ k) (f : CompactSpin (2 * k + 1) → ℂ)
    (hcont : Continuous f) (hclass : ∀ g h : CompactSpin (2 * k + 1), f (h * g * h⁻¹) = f g) :
    ∫ g : CompactSpin (2 * k + 1), f g ∂(compactSpinHaarMeasure (2 * k + 1)) =
      soOddWeylHaar k (fun θ => (1 / 2 : ℂ) * (f (spinOddTorus k θ) + f (spinNegOne (2 * k + 1) (by omega) * spinOddTorus k θ))) := by
  rw [spin_haar_integral_eq_so_evenProject (by omega) f hcont]
  change ∫ O : CompactSO (2 * k + 1), spinEvenProject (by omega) f O ∂(soOddHaarMeasure k) = _
  rw [compact_soOdd_haar_weyl_integration hk (spinEvenProject (by omega) f) (continuous_spinEvenProject (by omega) hcont) (spinEvenProject_conj (by omega) hclass)]
  congr 1; funext θ; rw [← spinCoverHom_spinOddTorus k θ, spinEvenProject_comp]

theorem compact_spinOdd_haar_weyl_integration_even {k : ℕ} (hk : 1 ≤ k) (f : CompactSpin (2 * k + 1) → ℂ)
    (hcont : Continuous f) (hclass : ∀ g h, f (h * g * h⁻¹) = f g)
    (heven : ∀ g, f (spinNegOne (2 * k + 1) (by omega) * g) = f g) :
    ∫ g : CompactSpin (2 * k + 1), f g ∂(compactSpinHaarMeasure (2 * k + 1)) = soOddWeylHaar k (fun θ => f (spinOddTorus k θ)) := by
  rw [compact_spinOdd_haar_weyl_integration hk f hcont hclass]; congr 1; funext θ; rw [heven (spinOddTorus k θ)]; ring

theorem compact_spinOdd_haar_weyl_integration_pullback {k : ℕ} (hk : 1 ≤ k) (F : CompactSO (2 * k + 1) → ℂ)
    (hcont : Continuous F) (hclass : ∀ O H, F (H * O * H⁻¹) = F O) :
    ∫ g : CompactSpin (2 * k + 1), F (spinCoverHom (2 * k + 1) g) ∂(compactSpinHaarMeasure (2 * k + 1)) =
      soOddWeylHaar k (fun θ => F (soOddTorus k θ)) := by
  rw [integral_comp_spinCoverHom F hcont.aestronglyMeasurable]; exact compact_soOdd_haar_weyl_integration hk F hcont hclass

/-- **All-Rank (`k ≥ 2`) `Spin(2k)` Haar-Measure Weyl Integration Formula** for every continuous
class function `f : CompactSpin (2 * k) → ℂ`. -/
theorem compact_spinEven_haar_weyl_integration {k : ℕ} (hk : 2 ≤ k) (f : CompactSpin (2 * k) → ℂ)
    (hcont : Continuous f) (hclass : ∀ g h : CompactSpin (2 * k), f (h * g * h⁻¹) = f g) :
    ∫ g : CompactSpin (2 * k), f g ∂(compactSpinHaarMeasure (2 * k)) =
      soEvenWeylHaar k (fun θ => (1 / 2 : ℂ) * (f (spinEvenTorus k θ) + f (spinNegOne (2 * k) (by omega) * spinEvenTorus k θ))) := by
  rw [spin_haar_integral_eq_so_evenProject (by omega) f hcont]
  change ∫ O : CompactSO (2 * k), spinEvenProject (by omega) f O ∂(soEvenHaarMeasure k) = _
  rw [compact_soEven_haar_weyl_integration hk (spinEvenProject (by omega) f) (continuous_spinEvenProject (by omega) hcont) (spinEvenProject_conj (by omega) hclass)]
  congr 1; funext θ; rw [← spinCoverHom_spinEvenTorus k θ, spinEvenProject_comp]

theorem compact_spinEven_haar_weyl_integration_even {k : ℕ} (hk : 2 ≤ k) (f : CompactSpin (2 * k) → ℂ)
    (hcont : Continuous f) (hclass : ∀ g h, f (h * g * h⁻¹) = f g)
    (heven : ∀ g, f (spinNegOne (2 * k) (by omega) * g) = f g) :
    ∫ g : CompactSpin (2 * k), f g ∂(compactSpinHaarMeasure (2 * k)) = soEvenWeylHaar k (fun θ => f (spinEvenTorus k θ)) := by
  rw [compact_spinEven_haar_weyl_integration hk f hcont hclass]; congr 1; funext θ; rw [heven (spinEvenTorus k θ)]; ring

theorem compact_spinEven_haar_weyl_integration_pullback {k : ℕ} (hk : 2 ≤ k) (F : CompactSO (2 * k) → ℂ)
    (hcont : Continuous F) (hclass : ∀ O H, F (H * O * H⁻¹) = F O) :
    ∫ g : CompactSpin (2 * k), F (spinCoverHom (2 * k) g) ∂(compactSpinHaarMeasure (2 * k)) =
      soEvenWeylHaar k (fun θ => F (soEvenTorus k θ)) := by
  rw [integral_comp_spinCoverHom F hcont.aestronglyMeasurable]; exact compact_soEven_haar_weyl_integration hk F hcont hclass

/-! ### 2. Genuine All-Rank Clifford Spinor Group Representations and Chiral Splitting -/

private abbrev q2c {α : Type*} (M : Matrix α α ℚ) : Matrix α α ℂ := M.map (algebraMap ℚ ℂ)
private lemma q2c_mul {α : Type*} [Fintype α] (A B : Matrix α α ℚ) : q2c (A * B) = q2c A * q2c B := by
  ext a b; simp [q2c, Matrix.mul_apply]
private lemma q2c_add {α : Type*} (A B : Matrix α α ℚ) : q2c (A + B) = q2c A + q2c B := by ext a b; simp [q2c]
private lemma q2c_one {α : Type*} [DecidableEq α] : q2c (1 : Matrix α α ℚ) = 1 := by
  ext a b; by_cases h : a = b <;> simp [q2c, Matrix.one_apply, h]
private lemma q2c_smul {α : Type*} (r : ℚ) (A : Matrix α α ℚ) : q2c (r • A) = (r : ℂ) • q2c A := by ext a b; simp [q2c]

private def cliffordLiftOfGammas {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (Γ : Fin n → Matrix α α ℂ)
    (hanti : ∀ a b : Fin n, Γ a * Γ b + Γ b * Γ a = if a = b then (-2 : ℂ) • 1 else 0) :
    Cl n →ₐ[ℝ] Matrix α α ℂ :=
  CliffordAlgebra.lift (negSqQ n)
    ⟨∑ m : Fin n, (LinearMap.proj m).smulRight (Γ m), fun v => by
      have hsq : ∀ A B : Matrix α α ℂ, (2 : ℂ) • A = (2 : ℂ) • B → A = B := fun A B h => by
        ext i j; have hij := congrFun (congrFun h i) j; simp only [Matrix.smul_apply, smul_eq_mul] at hij
        exact mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0) hij
      apply hsq
      simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
        Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hrsmul (r : ℝ) (M : Matrix α α ℂ) : r • M = (r : ℂ) • M := by ext i j; simp [Complex.real_smul]
      have h2 : (2 : ℂ) • ∑ a : Fin n, ∑ b : Fin n, (v a * v b) • (Γ b * Γ a) =
          ∑ a : Fin n, ∑ b : Fin n, ((v a * v b : ℝ) : ℂ) • (Γ a * Γ b + Γ b * Γ a) := by
        calc (2 : ℂ) • ∑ a : Fin n, ∑ b : Fin n, (v a * v b) • (Γ b * Γ a)
            = (∑ b : Fin n, ∑ a : Fin n, (v b * v a) • (Γ a * Γ b)) +
              (∑ a : Fin n, ∑ b : Fin n, (v a * v b) • (Γ b * Γ a)) := by rw [two_smul]
          _ = (∑ a : Fin n, ∑ b : Fin n, (v b * v a) • (Γ a * Γ b)) +
              (∑ a : Fin n, ∑ b : Fin n, (v a * v b) • (Γ b * Γ a)) := by rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
          _ = ∑ a : Fin n, ∑ b : Fin n, ((v a * v b : ℝ) : ℂ) • (Γ a * Γ b + Γ b * Γ a) := by
              rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
              rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b _ => ?_
              rw [mul_comm (v b) (v a), hrsmul, hrsmul, smul_add]
      rw [h2]; simp only [hanti, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
        smul_smul, ← Finset.sum_smul, negSqQ_eq_neg_sum_sq, Algebra.algebraMap_eq_smul_one, hrsmul]
      congr 1; push_cast; rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun a _ => by ring⟩

private lemma cliffordLiftOfGammas_ι_basisVec {n : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (Γ : Fin n → Matrix α α ℂ) (hanti : ∀ a b, Γ a * Γ b + Γ b * Γ a = if a = b then (-2 : ℂ) • 1 else 0) (m : Fin n) :
    cliffordLiftOfGammas Γ hanti (clι n (CompactSpin.basisVec m)) = Γ m := by
  simp only [cliffordLiftOfGammas, CliffordAlgebra.lift_ι_apply, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.proj_apply, CompactSpin.basisVec]
  rw [Finset.sum_eq_single m (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (fun h => absurd (Finset.mem_univ _) h)]
  simp

private def gammaEvenC (k : ℕ) (m : Fin (2 * k)) : Matrix (FockState k) (FockState k) ℂ :=
  if m.1 % 2 = 0 then Complex.I • q2c (gammaP k ⟨m.1 / 2, by omega⟩) else q2c (gammaM k ⟨m.1 / 2, by omega⟩)

private def gammaOddC (k : ℕ) (m : Fin (2 * k + 1)) : Matrix (FockState k) (FockState k) ℂ :=
  if h : m.1 < 2 * k then gammaEvenC k ⟨m.1, h⟩ else Complex.I • q2c (chiralityOp k)

private lemma gammaEvenC_anticomm (k : ℕ) (a b : Fin (2 * k)) :
    gammaEvenC k a * gammaEvenC k b + gammaEvenC k b * gammaEvenC k a = if a = b then (-2 : ℂ) • 1 else 0 := by
  let idx : Fin (2 * k) → Fin k ⊕ Fin k := fun m => if m.1 % 2 = 0 then Sum.inl ⟨m.1 / 2, by omega⟩ else Sum.inr ⟨m.1 / 2, by omega⟩
  have hidx_inj : Function.Injective idx := fun x y h => by
    dsimp [idx] at h; by_cases hx : x.1 % 2 = 0 <;> by_cases hy : y.1 % 2 = 0 <;> simp [hx, hy] at h <;> exact Fin.ext (by omega)
  have hfac (m : Fin (2 * k)) : gammaEvenC k m = (if m.1 % 2 = 0 then Complex.I else 1) • q2c (gammaMat k (idx m)) := by
    by_cases hm : m.1 % 2 = 0 <;> simp [gammaEvenC, idx, hm, gammaMat]
  rw [hfac a, hfac b, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
    mul_comm (if b.1 % 2 = 0 then Complex.I else 1), ← smul_add, ← q2c_mul, ← q2c_mul, ← q2c_add,
    clifford_clKK_anticomm, q2c_smul, q2c_one, smul_smul]
  by_cases hab : a = b
  · subst hab; rw [if_pos rfl]; by_cases ha : a.1 % 2 = 0 <;> simp [etaKKBilin, etaKK, idx, ha]
  · rw [if_neg hab]; have hne : idx a ≠ idx b := fun h => hab (hidx_inj h); simp [etaKKBilin, hne]

private lemma gammaOddC_anticomm (k : ℕ) (a b : Fin (2 * k + 1)) :
    gammaOddC k a * gammaOddC k b + gammaOddC k b * gammaOddC k a = if a = b then (-2 : ℂ) • 1 else 0 := by
  have hch_g (m : Fin (2 * k)) : q2c (chiralityOp k) * gammaEvenC k m + gammaEvenC k m * q2c (chiralityOp k) = 0 := by
    by_cases hm : m.1 % 2 = 0
    · simp only [gammaEvenC, hm, ↓reduceIte, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, ← q2c_mul, ← q2c_add]
      have h0 := chiralityOp_anticomm_gamma k (Sum.inl ⟨m.1 / 2, by omega⟩); simp only [gammaMat] at h0; rw [h0]; simp [q2c]
    · simp only [gammaEvenC, hm, ↓reduceIte, ← q2c_mul, ← q2c_add]
      have h0 := chiralityOp_anticomm_gamma k (Sum.inr ⟨m.1 / 2, by omega⟩); simp only [gammaMat] at h0; rw [h0]; simp [q2c]
  by_cases ha : a.1 < 2 * k <;> by_cases hb : b.1 < 2 * k
  · simp only [gammaOddC, ha, hb, ↓reduceDIte, gammaEvenC_anticomm, Fin.ext_iff]
  · have hne : a ≠ b := fun h => hb (h ▸ ha)
    simp only [gammaOddC, ha, hb, ↓reduceDIte, hne, ↓reduceIte, Matrix.mul_smul, Matrix.smul_mul, ← smul_add]
    rw [add_comm, hch_g ⟨a.1, ha⟩, smul_zero]
  · have hne : a ≠ b := fun h => ha (h ▸ hb)
    simp only [gammaOddC, ha, hb, ↓reduceDIte, hne, ↓reduceIte, Matrix.mul_smul, Matrix.smul_mul, ← smul_add, hch_g ⟨b.1, hb⟩, smul_zero]
  · have hab : a = b := Fin.ext (by omega)
    subst hab
    simp only [gammaOddC, ha, ↓reduceDIte, ↓reduceIte, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← q2c_mul, chiralityOp_sq, q2c_one]
    rw [← add_smul]; congr 1; norm_num

/-- Genuine `2^k`-dimensional Clifford spinor representation of `CompactSpin (2 * k + 1)`. -/
def spinOddSpinorAlgHom (k : ℕ) : Cl (2 * k + 1) →ₐ[ℝ] Matrix (FockState k) (FockState k) ℂ :=
  cliffordLiftOfGammas (gammaOddC k) (gammaOddC_anticomm k)
def spinOddSpinorRep (k : ℕ) : CompactSpin (2 * k + 1) →* Matrix (FockState k) (FockState k) ℂ where
  toFun g := spinOddSpinorAlgHom k g.1.val
  map_one' := map_one (spinOddSpinorAlgHom k)
  map_mul' g h := map_mul (spinOddSpinorAlgHom k) g.1.val h.1.val
def spinOddSpinorChar (k : ℕ) (g : CompactSpin (2 * k + 1)) : ℂ := (spinOddSpinorRep k g).trace

/-- Genuine `2^k`-dimensional Dirac spinor representation of `CompactSpin (2 * k)`. -/
def spinEvenDiracAlgHom (k : ℕ) : Cl (2 * k) →ₐ[ℝ] Matrix (FockState k) (FockState k) ℂ :=
  cliffordLiftOfGammas (gammaEvenC k) (gammaEvenC_anticomm k)
def spinEvenDiracRep (k : ℕ) : CompactSpin (2 * k) →* Matrix (FockState k) (FockState k) ℂ where
  toFun g := spinEvenDiracAlgHom k g.1.val
  map_one' := map_one (spinEvenDiracAlgHom k)
  map_mul' g h := map_mul (spinEvenDiracAlgHom k) g.1.val h.1.val

private lemma chiralityOp_comm_spinEvenDiracRep (k : ℕ) (g : CompactSpin (2 * k)) :
    q2c (chiralityOp k) * spinEvenDiracRep k g = spinEvenDiracRep k g * q2c (chiralityOp k) := by
  have hvec (v : E (2 * k)) : q2c (chiralityOp k) * spinEvenDiracAlgHom k (clι (2 * k) v) =
      -(spinEvenDiracAlgHom k (clι (2 * k) v) * q2c (chiralityOp k)) := by
    have hv : v = ∑ m : Fin (2 * k), v m • CompactSpin.basisVec m := by ext j; simp [CompactSpin.basisVec, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    conv_rhs => rw [hv]
    simp only [map_sum, map_smul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [spinEvenDiracAlgHom, cliffordLiftOfGammas_ι_basisVec, ← smul_neg]; congr 1
    by_cases hm : m.1 % 2 = 0
    · simp only [gammaEvenC, hm, ↓reduceIte, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg]; congr 1
      have h0 := chiralityOp_anticomm_gamma k (Sum.inl ⟨m.1 / 2, by omega⟩); simp only [gammaMat] at h0
      exact eq_neg_of_add_eq_zero_left (by rw [← q2c_mul, ← q2c_mul, ← q2c_add, h0]; simp [q2c])
    · simp only [gammaEvenC, hm, ↓reduceIte]
      have h0 := chiralityOp_anticomm_gamma k (Sum.inr ⟨m.1 / 2, by omega⟩); simp only [gammaMat] at h0
      exact eq_neg_of_add_eq_zero_left (by rw [← q2c_mul, ← q2c_mul, ← q2c_add, h0]; simp [q2c])
  suffices ∀ x : (Cl (2 * k))ˣ, x ∈ CompactSpin (2 * k) →
      q2c (chiralityOp k) * spinEvenDiracAlgHom k x.val = spinEvenDiracAlgHom k x.val * q2c (chiralityOp k) from this g.1 g.2
  intro x hx; induction hx using Subgroup.closure_induction with
  | mem _ hx =>
    rcases hx with ⟨u₁, u₂, _, _, hx⟩
    rw [hx, map_mul, ← Matrix.mul_assoc, hvec u₁, neg_mul, Matrix.mul_assoc, hvec u₂, mul_neg, neg_neg, Matrix.mul_assoc]
  | one => simp
  | mul x y _ _ ihx ihy =>
    change q2c (chiralityOp k) * spinEvenDiracAlgHom k (x.val * y.val) = spinEvenDiracAlgHom k (x.val * y.val) * q2c (chiralityOp k)
    rw [map_mul, ← Matrix.mul_assoc, ihx, Matrix.mul_assoc, ihy, ← Matrix.mul_assoc]
  | inv x _ ihx =>
    have hmul : spinEvenDiracAlgHom k x.inv * spinEvenDiracAlgHom k x.val = 1 := by rw [← map_mul, Units.inv_val, map_one]
    have hmul' : spinEvenDiracAlgHom k x.val * spinEvenDiracAlgHom k x.inv = 1 := by rw [← map_mul, Units.val_inv, map_one]
    change q2c (chiralityOp k) * spinEvenDiracAlgHom k x.inv = spinEvenDiracAlgHom k x.inv * q2c (chiralityOp k)
    calc q2c (chiralityOp k) * spinEvenDiracAlgHom k x.inv
        = spinEvenDiracAlgHom k x.inv * (spinEvenDiracAlgHom k x.val * q2c (chiralityOp k)) * spinEvenDiracAlgHom k x.inv := by simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (spinEvenDiracAlgHom k x.inv), hmul, Matrix.one_mul]
      _ = spinEvenDiracAlgHom k x.inv * (q2c (chiralityOp k) * spinEvenDiracAlgHom k x.val) * spinEvenDiracAlgHom k x.inv := by rw [ihx]
      _ = spinEvenDiracAlgHom k x.inv * q2c (chiralityOp k) := by simp only [Matrix.mul_assoc, hmul', Matrix.mul_one]

/-- Genuine `2^(k - 1)`-dimensional chiral half-spinor representations `S⁺` (`pos = true`) and
`S⁻` (`pos = false`) of `CompactSpin (2 * k)`. -/
def spinEvenChiralRep (k : ℕ) (pos : Bool) :
    CompactSpin (2 * k) →* Matrix (ChiralState k pos) (ChiralState k pos) ℂ where
  toFun g := (spinEvenDiracRep k g).submatrix Subtype.val Subtype.val
  map_one' := by ext a b; simp [Matrix.submatrix_apply, Matrix.one_apply, Subtype.ext_iff]
  map_mul' g h := by
    ext a b; simp only [map_mul, Matrix.submatrix_apply, Matrix.mul_apply]
    change ∑ c : FockState k, spinEvenDiracRep k g a.1 c * spinEvenDiracRep k h c b.1 =
      ∑ c : ChiralState k pos, spinEvenDiracRep k g a.1 c.1 * spinEvenDiracRep k h c.1 b.1
    rw [← Finset.sum_subtype (chiralStates k pos) (fun _ => by simp [chiralStates])
      (fun c => spinEvenDiracRep k g a.1 c * spinEvenDiracRep k h c b.1)]
    symm; refine Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun c _ hc => ?_
    have hcomm := congrFun (congrFun (chiralityOp_comm_spinEvenDiracRep k g) a.1) c
    have hdiag : q2c (chiralityOp k) = Matrix.diagonal (fun s => (chiralitySign s : ℂ)) := by
      ext x y; by_cases hxy : x = y <;> simp [q2c, chiralityOp, hxy]
    rw [hdiag, Matrix.diagonal_mul, Matrix.mul_diagonal] at hcomm
    have hnot : ¬ chiralPred pos c := by simpa [chiralStates] using hc
    have hne : (chiralitySign a.1 : ℂ) ≠ (chiralitySign c : ℂ) := by
      cases pos
      · have ha : Odd (hammingWeight a.1) := by simpa [chiralPred] using a.2
        have hc' : Even (hammingWeight c) := Nat.not_odd_iff_even.mp (by simpa [chiralPred] using hnot)
        simp [chiralitySign, ha.neg_one_pow, hc'.neg_one_pow]; norm_num
      · have ha : Even (hammingWeight a.1) := by simpa [chiralPred] using a.2
        have hc' : Odd (hammingWeight c) := Nat.not_even_iff_odd.mp (by simpa [chiralPred] using hnot)
        simp [chiralitySign, ha.neg_one_pow, hc'.neg_one_pow]; norm_num
    have hz : spinEvenDiracRep k g a.1 c = 0 := by
      have : ((chiralitySign a.1 : ℂ) - (chiralitySign c : ℂ)) * spinEvenDiracRep k g a.1 c = 0 := by linear_combination hcomm
      exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hne)
    rw [hz, zero_mul]

/-- Characters of the chiral half-spinor representations `S⁺` (`true`) and `S⁻` (`false`). -/
def spinEvenChiralChar (k : ℕ) (pos : Bool) (g : CompactSpin (2 * k)) : ℂ := (spinEvenChiralRep k pos g).trace

theorem continuous_spinOddSpinorChar (k : ℕ) : Continuous (spinOddSpinorChar k) :=
  continuous_finsetSum _ fun s _ => (continuous_apply s).comp <| (continuous_apply s).comp <|
    (continuous_linearMap_of_cl (spinOddSpinorAlgHom k).toLinearMap).comp (continuous_compactSpin_val (2 * k + 1))

theorem continuous_spinEvenChiralChar (k : ℕ) (pos : Bool) : Continuous (spinEvenChiralChar k pos) :=
  continuous_finsetSum _ fun s _ => (continuous_apply s.1).comp <| (continuous_apply s.1).comp <|
    (continuous_linearMap_of_cl (spinEvenDiracAlgHom k).toLinearMap).comp (continuous_compactSpin_val (2 * k))

theorem spinOddSpinorChar_conj (k : ℕ) (g h : CompactSpin (2 * k + 1)) :
    spinOddSpinorChar k (h * g * h⁻¹) = spinOddSpinorChar k g := by
  rw [spinOddSpinorChar, spinOddSpinorChar, map_mul, map_mul, Matrix.trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]

theorem spinEvenChiralChar_conj (k : ℕ) (pos : Bool) (g h : CompactSpin (2 * k)) :
    spinEvenChiralChar k pos (h * g * h⁻¹) = spinEvenChiralChar k pos g := by
  rw [spinEvenChiralChar, spinEvenChiralChar, map_mul, map_mul, Matrix.trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]

theorem spinOddSpinorChar_neg_mul {k : ℕ} (hk : 1 ≤ k) (g : CompactSpin (2 * k + 1)) :
    spinOddSpinorChar k (spinNegOne (2 * k + 1) (by omega) * g) = -spinOddSpinorChar k g := by
  have h1 : spinOddSpinorRep k (spinNegOne (2 * k + 1) (by omega)) = -1 := by change spinOddSpinorAlgHom k (-1) = -1; simp
  simp only [spinOddSpinorChar, map_mul, h1, neg_mul, Matrix.one_mul, Matrix.trace_neg]

theorem spinEvenChiralChar_neg_mul {k : ℕ} (hk : 1 ≤ k) (pos : Bool) (g : CompactSpin (2 * k)) :
    spinEvenChiralChar k pos (spinNegOne (2 * k) (by omega) * g) = -spinEvenChiralChar k pos g := by
  have h1 : spinEvenChiralRep k pos (spinNegOne (2 * k) (by omega)) = -1 := by
    ext a b; change (spinEvenDiracAlgHom k (-1)) a.1 b.1 = _; simp [Matrix.one_apply, Subtype.ext_iff]
  simp only [spinEvenChiralChar, map_mul, h1, neg_mul, Matrix.one_mul, Matrix.trace_neg]

theorem spinOddSpinorChar_one (k : ℕ) : spinOddSpinorChar k 1 = (2 ^ k : ℂ) := by
  simp [spinOddSpinorChar, Matrix.trace_one, Fintype.card_pi, Fintype.card_bool]

theorem spinEvenChiralChar_one {k : ℕ} (hk : 1 ≤ k) (pos : Bool) : spinEvenChiralChar k pos 1 = (2 ^ (k - 1) : ℂ) := by
  rw [spinEvenChiralChar, map_one, Matrix.trace_one, Fintype.card_subtype]
  change ((chiralStates k pos).card : ℂ) = _; rw [chiralStates_card hk pos]; push_cast; rfl

/-! ### 3. Torus Diagonalization, Exact Spinor Character Formulas, and Conjugation Parity -/

private lemma gammaEvenC_pair_mul (k : ℕ) (j : Fin k) :
    gammaEvenC k ⟨2 * j.1, by omega⟩ * gammaEvenC k ⟨2 * j.1 + 1, by omega⟩ =
      Matrix.diagonal (fun s : FockState k => (if s j then (1 : ℂ) else -1) * Complex.I) := by
  have hpm : gammaP k j * gammaM k j = Matrix.diagonal (fun s : FockState k => if s j = true then (1 : ℚ) else -1) := by
    have ha2 : fAnnih k j * fAnnih k j = 0 := by
      have h := fAnnih_anticomm k j j; ext a b; have := congrFun (congrFun h a) b
      simp only [Matrix.add_apply, Matrix.zero_apply] at this; change (fAnnih k j * fAnnih k j) a b = 0; linarith
    have hc2 : fCreate k j * fCreate k j = 0 := by
      have h := fCreate_anticomm k j j; ext a b; have := congrFun (congrFun h a) b
      simp only [Matrix.add_apply, Matrix.zero_apply] at this; change (fCreate k j * fCreate k j) a b = 0; linarith
    have hexp : gammaP k j * gammaM k j = fCreate k j * fAnnih k j - fAnnih k j * fCreate k j := by
      rw [gammaP, gammaM, mul_sub, add_mul, add_mul, ha2, hc2]; simp
    rw [hexp, fCreate_mul_fAnnih_self, fAnnih_mul_fCreate_self]
    ext a b; by_cases hab : a = b <;> [subst hab; simp [hab]]
    cases h : a j <;> simp [h]
  simp only [gammaEvenC, show (2 * j.1) % 2 = 0 by omega, ↓reduceIte, show (2 * j.1 + 1) % 2 ≠ 0 by omega,
    Matrix.smul_mul, ← q2c_mul, show (⟨(2 * j.1) / 2, by omega⟩ : Fin k) = j from Fin.ext (by dsimp; omega),
    show (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin k) = j from Fin.ext (by dsimp; omega), hpm]
  ext a b; by_cases hab : a = b <;> [subst hab; simp [q2c, hab]]
  cases h : a j <;> simp [q2c, h]

private lemma spinTorus_diag {n k : ℕ} (hn : 2 * k ≤ n) (Γ : Fin n → Matrix (FockState k) (FockState k) ℂ)
    (hanti : ∀ a b, Γ a * Γ b + Γ b * Γ a = if a = b then (-2 : ℂ) • 1 else 0)
    (hpair : ∀ j : Fin k, Γ ⟨2 * j.1, by omega⟩ * Γ ⟨2 * j.1 + 1, by omega⟩ =
      Matrix.diagonal (fun s : FockState k => (if s j then (1 : ℂ) else -1) * Complex.I)) (θ : Fin k → ℝ) :
    ∀ L : List (Fin k),
      cliffordLiftOfGammas Γ hanti ((L.map (fun j => spinGivens (spinGivens_pair_ne hn j) (θ j))).prod).1.val =
        Matrix.diagonal (fun s : FockState k => (L.map (fun j => eSO (if s j then 1 else -1) (θ j / 2))).prod)
  | [] => by simp [Matrix.diagonal_one]
  | j :: t => by
    simp only [List.map_cons, List.prod_cons]
    change cliffordLiftOfGammas Γ hanti ((spinGivens (spinGivens_pair_ne hn j) (θ j)).1.val *
      ((t.map (fun r => spinGivens (spinGivens_pair_ne hn r) (θ r))).prod).1.val) = _
    rw [map_mul, spinTorus_diag hn Γ hanti hpair θ t, spinGivens_val, map_add, map_smul, map_smul, map_one, map_mul,
      cliffordLiftOfGammas_ι_basisVec, cliffordLiftOfGammas_ι_basisVec, hpair j]
    have hfactor : Real.cos (θ j / 2) • (1 : Matrix (FockState k) (FockState k) ℂ) +
        Real.sin (θ j / 2) • Matrix.diagonal (fun s : FockState k => (if s j then (1 : ℂ) else -1) * Complex.I) =
        Matrix.diagonal (fun s : FockState k => eSO (if s j then 1 else -1) (θ j / 2)) := by
      ext a b; by_cases hab : a = b <;> [subst hab; simp [hab]]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.diagonal_apply_eq, Complex.real_smul, mul_one, eSO]
      cases h : a j
      · simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_one]
        rw [show (-1 : ℂ) * ((θ j / 2 : ℝ) : ℂ) * Complex.I = ((-(θ j / 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I]; simp [Complex.ofReal_cos, Complex.ofReal_sin]
      · simp only [↓reduceIte, Int.cast_one, one_mul, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    rw [hfactor, Matrix.diagonal_mul_diagonal]

private lemma list_finRange_prod_eq {k : ℕ} (f : Fin k → ℂ) :
    ((List.finRange k).map f).prod = ∏ j : Fin k, f j := by
  rw [← List.prod_toFinset f (List.nodup_finRange k)]; congr 1; ext j; simp

/-- Exact maximal-torus formula for the `Spin(2k + 1)` spinor character. -/
theorem spinOddSpinorChar_torus (k : ℕ) (θ : Fin k → ℝ) :
    spinOddSpinorChar k (spinOddTorus k θ) = ∏ j : Fin k, (eSO 1 (θ j / 2) + eSO (-1) (θ j / 2)) := by
  have hdiag : spinOddSpinorRep k (spinOddTorus k θ) =
      Matrix.diagonal (fun s : FockState k => ∏ j : Fin k, eSO (if s j then 1 else -1) (θ j / 2)) := by
    have h := spinTorus_diag (by omega : 2 * k ≤ 2 * k + 1) (gammaOddC k) (gammaOddC_anticomm k)
      (fun j => by simp only [gammaOddC, show 2 * j.1 < 2 * k by omega, show 2 * j.1 + 1 < 2 * k by omega, ↓reduceDIte]; exact gammaEvenC_pair_mul k j)
      θ (List.finRange k)
    simpa only [spinOddSpinorRep, MonoidHom.coe_mk, OneHom.coe_mk, spinOddSpinorAlgHom, spinOddTorus, list_finRange_prod_eq] using h
  rw [spinOddSpinorChar, hdiag, Matrix.trace_diagonal]
  have hprod : ∏ j : Fin k, (eSO 1 (θ j / 2) + eSO (-1) (θ j / 2)) =
      ∏ j : Fin k, ∑ b : Bool, eSO (if b then 1 else -1) (θ j / 2) :=
    Finset.prod_congr rfl fun j _ => by rw [Fintype.sum_bool]; simp
  rw [hprod, Fintype.prod_sum]

/-- Exact maximal-torus formula for the `Spin(2k)` chiral half-spinor characters `S⁺, S⁻`. -/
theorem spinEvenChiralChar_torus (k : ℕ) (pos : Bool) (θ : Fin k → ℝ) :
    spinEvenChiralChar k pos (spinEvenTorus k θ) =
      ∑ s : ChiralState k pos, ∏ j : Fin k, eSO (if s.1 j then 1 else -1) (θ j / 2) := by
  have hdiag : spinEvenDiracRep k (spinEvenTorus k θ) =
      Matrix.diagonal (fun s : FockState k => ∏ j : Fin k, eSO (if s j then 1 else -1) (θ j / 2)) := by
    have h := spinTorus_diag (le_refl (2 * k)) (gammaEvenC k) (gammaEvenC_anticomm k) (gammaEvenC_pair_mul k) θ (List.finRange k)
    simpa only [spinEvenDiracRep, MonoidHom.coe_mk, OneHom.coe_mk, spinEvenDiracAlgHom, spinEvenTorus, list_finRange_prod_eq] using h
  rw [spinEvenChiralChar, spinEvenChiralRep]; simp [Matrix.trace, Matrix.diag, Matrix.submatrix_apply, hdiag]

/-- Sum and difference of `S⁺` and `S⁻` characters on `spinEvenTorus k θ`. -/
theorem spinEvenChiralChar_add_sub_torus (k : ℕ) (θ : Fin k → ℝ) :
    spinEvenChiralChar k true (spinEvenTorus k θ) + spinEvenChiralChar k false (spinEvenTorus k θ) =
      ∏ j : Fin k, (eSO 1 (θ j / 2) + eSO (-1) (θ j / 2)) ∧
    spinEvenChiralChar k true (spinEvenTorus k θ) - spinEvenChiralChar k false (spinEvenTorus k θ) =
      (-1 : ℂ) ^ k * ∏ j : Fin k, (eSO 1 (θ j / 2) - eSO (-1) (θ j / 2)) := by
  rw [spinEvenChiralChar_torus, spinEvenChiralChar_torus]
  let f : FockState k → ℂ := fun s => ∏ j : Fin k, eSO (if s j then 1 else -1) (θ j / 2)
  have hs (pos : Bool) : ∑ s : ChiralState k pos, f s.1 = ∑ s ∈ chiralStates k pos, f s :=
    (Finset.sum_subtype (chiralStates k pos) (fun _ => by simp [chiralStates]) f).symm
  rw [hs true, hs false]
  have hcompl : chiralStates k false = (chiralStates k true)ᶜ := by ext s; simp [chiralStates, chiralPred, Nat.not_even_iff_odd]
  constructor
  · rw [hcompl, Finset.sum_add_sum_compl]
    have hprod : ∏ j : Fin k, (eSO 1 (θ j / 2) + eSO (-1) (θ j / 2)) =
        ∏ j : Fin k, ∑ b : Bool, eSO (if b then 1 else -1) (θ j / 2) :=
      Finset.prod_congr rfl fun j _ => by rw [Fintype.sum_bool]; simp
    rw [hprod, Fintype.prod_sum]
  · have hsub : ∑ s ∈ chiralStates k true, f s - ∑ s ∈ chiralStates k false, f s =
        ∑ s : FockState k, (-1 : ℂ) ^ hammingWeight s * f s := by
      rw [← Finset.sum_add_sum_compl (chiralStates k true) (fun s => (-1 : ℂ) ^ hammingWeight s * f s), ← hcompl, sub_eq_add_neg]
      congr 1
      · refine Finset.sum_congr rfl fun s hs => by rw [Even.neg_one_pow (by simpa [chiralStates, chiralPred] using hs), one_mul]
      · rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun s hs => by rw [Odd.neg_one_pow (by simpa [chiralStates, chiralPred] using hs), neg_one_mul]
    rw [hsub]
    have hprod : (-1 : ℂ) ^ k * ∏ j : Fin k, (eSO 1 (θ j / 2) - eSO (-1) (θ j / 2)) =
        ∏ j : Fin k, ∑ b : Bool, (if b then (-1 : ℂ) else 1) * eSO (if b then 1 else -1) (θ j / 2) := by
      rw [show (-1 : ℂ) ^ k = ∏ _j : Fin k, (-1 : ℂ) by simp, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => by rw [Fintype.sum_bool]; simp; ring
    rw [hprod, Fintype.prod_sum]; refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.prod_mul_distrib]; congr 1
    unfold hammingWeight; rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

/-- Complex conjugation parity on `spinEvenTorus`: chiral spinors are self-conjugate for even `k`
(e.g. `Spin(8)`) and mutually conjugate for odd `k` (e.g. `Spin(10)`). -/
theorem star_spinEvenChiralChar_torus (k : ℕ) (pos : Bool) (θ : Fin k → ℝ) :
    star (spinEvenChiralChar k pos (spinEvenTorus k θ)) =
      spinEvenChiralChar k (if Even k then pos else !pos) (spinEvenTorus k θ) := by
  rw [spinEvenChiralChar_torus, spinEvenChiralChar_torus, star_sum]
  let flip : FockState k → FockState k := fun s i => !(s i)
  have hhw (s : FockState k) : hammingWeight (flip s) + hammingWeight s = k := by
    unfold hammingWeight flip
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin k => (!s j) = true) (Finset.univ.filter fun j : Fin k => s j = true) :=
      Finset.disjoint_filter.mpr fun j _ h1 h2 => by simp [h2] at h1
    rw [← Finset.card_union_of_disjoint hdisj, show (Finset.univ.filter fun j : Fin k => (!s j) = true) ∪
      (Finset.univ.filter fun j : Fin k => s j = true) = Finset.univ by ext j; cases h : s j <;> simp [h], Finset.card_univ, Fintype.card_fin]
  have hflip_pred (p : Bool) (s : FockState k) (hs : chiralPred p s) : chiralPred (if Even k then p else !p) (flip s) := by
    have hsum := hhw s; by_cases hk : Even k
    · rw [if_pos hk]; cases p <;> simp only [chiralPred, ↓reduceIte, Bool.false_eq_true] at hs ⊢
      · rcases hk with ⟨a, rfl⟩; rcases hs with ⟨b, hb⟩; exact ⟨a - b - 1, by omega⟩
      · rcases hk with ⟨a, rfl⟩; rcases hs with ⟨b, hb⟩; exact ⟨a - b, by omega⟩
    · rw [if_neg hk]; obtain ⟨a, rfl⟩ := Nat.not_even_iff_odd.mp hk
      cases p <;> simp only [chiralPred, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at hs ⊢
      · rcases hs with ⟨b, hb⟩; exact ⟨a - b, by omega⟩
      · rcases hs with ⟨b, hb⟩; exact ⟨a - b, by omega⟩
  let e : ChiralState k pos ≃ ChiralState k (if Even k then pos else !pos) :=
    { toFun := fun s => ⟨flip s.1, hflip_pred pos s.1 s.2⟩
      invFun := fun s => ⟨flip s.1, by
        have h := hflip_pred (if Even k then pos else !pos) s.1 s.2
        have hinv : (if Even k then (if Even k then pos else !pos) else !(if Even k then pos else !pos)) = pos := by by_cases hk : Even k <;> simp [hk]
        rwa [hinv] at h⟩
      left_inv := fun s => Subtype.ext (funext fun i => by simp [flip])
      right_inv := fun s => Subtype.ext (funext fun i => by simp [flip]) }
  refine Fintype.sum_equiv e _ _ fun s => ?_
  rw [star_prod]; refine Finset.prod_congr rfl fun j _ => ?_
  rw [star_eSO]; cases h : s.1 j <;> simp [e, flip, h]

end
end EverythingIsALie.CompactLie.SpinHaar
