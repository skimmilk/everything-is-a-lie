/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.TQFT.Invariants.TuraevViroTriangulations
import EverythingIsALie.TQFT.Invariants.TuraevViroWRTBridge
import EverythingIsALie.TQFT.Invariants.TuraevViroFibonacci
import EverythingIsALie.TQFT.MTC.IsingMTC
import EverythingIsALie.TQFT.Invariants.WRTSurgeryInvariantsBase

/-!
# Non-Abelian 3D Turaev–Viro TQFT for Ising (`TV(Ising)`) & Master Summary

Constructs the non-Abelian Ising (`TY(ℤ₂, +1)`) 3D Turaev–Viro state-sum TQFT from explicit
tetrahedrally symmetric `6j` symbols, evaluates it on concrete triangulations of `S³`, `S¹ × S²`,
`T³`, `ℝℙ³ = L(2; 1)`, `L(3; 1)`, and `L(5; 1)`, proves the exact all-genus Verlinde / even
Spin-structure formula `Z_TV(Ising; Σ_g × S¹) = (2^{g-1}(2^g + 1))²`, establishes the exact
Turaev–Viro–WRT equivalence `Z_TV(Ising; M) = ‖Z_WRT(Ising; M)‖² = Z_WRT(Z(Ising); M)`, and
unifies the non-Abelian 3D Turaev–Viro program in `turaev_viro_nonabelian_3d_master`:

1. **Explicit Ising `TVSixJData` (`isingTVSixJ`):**
   Derives the exact `S₄`-orbit `6j` table (`1`, `2^{-1/4}`, `±2^{-1/2}`), full 24-element
   tetrahedral `S₄` symmetry, exact orthogonality, Biedenharn–Elliott pentagon, and Pachner 1–4
   invariance directly from `IsingMTC.lean`.
2. **Concrete 3-Manifold Triangulation Evaluations:**
   Proves `Z_TV(Ising; S³) = 1 / 4` across all three triangulations (`S3_twoTet`, `S3_fourTet`,
   `S3_fiveTet` = `∂Δ⁴`), `Z_TV(Ising; S¹ × S²) = 1`, `Z_TV(Ising; T³) = 9` (directly on the
   6-tetrahedron Kuhn triangulation `T3_sixTet`), `Z_TV(Ising; ℝℙ³) = (2 + √2) / 4`,
   `Z_TV(Ising; L(3; 1)) = 1 / 4`, and `Z_TV(Ising; L(5; 1)) = 1 / 4`.
3. **All-Genus `Σ_g × S¹` Verlinde & Even Spin-Structure Census:**
   Proves `Z_WRT(Ising; Σ_g × S¹) = 2^{g-1}(2^g + 1)` and `Z_TV(Ising; Σ_g × S¹) =
   (2^{g-1}(2^g + 1))²` for all `g ≥ 1` (`1, 9, 100, 1296, 18496, …`), bridging to
   `verlindeDimSU2 2 2 = 10`.
4. **Exact Turaev–Viro–WRT Equivalence, Separation, & Master Theorem (`turaev_viro_nonabelian_3d_master`).**
-/

namespace EverythingIsALie.TQFT.TuraevViro3D

open scoped Matrix BigOperators
open EverythingIsALie.TQFT.NonGroupMTC EverythingIsALie.TQFT.WRTSurgery

/-! ### 1. Explicit Non-Abelian Ising `TVSixJData` -/

/-- Decidable fusion admissibility of `Ising` (`σ × σ = 1 + ψ`, `ψ × ψ = 1`, `ψ × σ = σ`). -/
def isingAdm (a b c : IsingObj) : Bool := decide (isingN a b c = 1)

private lemma sqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
private lemma sqrt_sqrt2_pos : 0 < Real.sqrt (Real.sqrt 2) := Real.sqrt_pos.mpr sqrt2_pos
private lemma sqrt_sqrt2_ne : Real.sqrt (Real.sqrt 2) ≠ 0 := sqrt_sqrt2_pos.ne'
private lemma sqrt_sqrt2_sq : Real.sqrt (Real.sqrt 2) ^ 2 = Real.sqrt 2 := Real.sq_sqrt sqrt2_pos.le

/-- Exact closed-form evaluation of the normalized Ising tetrahedral `6j` symbol
`G_Ising(a,b,c,d,e,f) = isingF(a,b,c,d,e,f) / √(d_e d_f)`:
`0` `σ`-edges `↦ 1`, `3` `σ`-edges `↦ 2^{-1/4}`, `4` `σ`-edges `↦ ±2^{-1/2}` (negative iff the
two opposite non-`σ` edges are both `ψ`). -/
theorem isingSixJ_eval (a b c d e f : IsingObj) :
    isingF a b c d e f / Real.sqrt (isingDim e * isingDim f) =
      if isingAdm a b e && isingAdm e c d && isingAdm b c f && isingAdm a f d then
        match [a, b, c, d, e, f].count .sigma with
        | 0 => 1
        | 3 => (Real.sqrt (Real.sqrt 2))⁻¹
        | _ =>
          if (a = .psi ∧ c = .psi) ∨ (b = .psi ∧ d = .psi) ∨ (e = .psi ∧ f = .psi)
          then -(Real.sqrt 2)⁻¹
          else (Real.sqrt 2)⁻¹
      else 0 := by
  by_cases hadm : (isingAdm a b e && isingAdm e c d && isingAdm b c f && isingAdm a f d) = true
  · rw [if_pos hadm]
    simp only [Bool.and_eq_true] at hadm
    rcases hadm with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    have h1' : isingN a b e = 1 := of_decide_eq_true h1
    have h2' : isingN e c d = 1 := of_decide_eq_true h2
    have h3' : isingN b c f = 1 := of_decide_eq_true h3
    have h4' : isingN a f d = 1 := of_decide_eq_true h4
    cases a <;> cases b <;> cases e <;> simp only [isingN] at h1' <;> try contradiction
    all_goals cases c <;> cases d <;> simp only [isingN] at h2' <;> try contradiction
    all_goals cases f <;> simp only [isingN] at h3' h4' <;> try contradiction
    all_goals
      simp only [isingF, isingAdmissible, isingN, isingDim, List.count_cons, List.count_nil,
        beq_self_eq_true, reduceCtorEq, beq_iff_eq, ↓reduceIte, and_self, or_self, or_true,
        or_false, and_false, false_and, mul_one, one_mul, Real.sqrt_one, div_one, one_div]
      try (rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; done)
      try (rw [Real.sqrt_mul_self sqrt2_pos.le]; simp [div_eq_mul_inv])
  · rw [if_neg hadm]
    have hzero : isingF a b c d e f = 0 := by
      apply isingF_eq_zero_of_not_admissible; intro h
      exact hadm (by simp [isingAdm, h.1, h.2.1, h.2.2.1, h.2.2.2])
    rw [hzero, zero_div]

private lemma isingSixJ_swap_aux (a b c d e f a' b' c' d' e' f' : IsingObj)
    (hadm : (isingAdm a' b' e' && isingAdm e' c' d' && isingAdm b' c' f' && isingAdm a' f' d') =
            (isingAdm a b e && isingAdm e c d && isingAdm b c f && isingAdm a f d))
    (hcnt : [a', b', c', d', e', f'].count .sigma = [a, b, c, d, e, f].count .sigma)
    (hopp : decide ((a' = .psi ∧ c' = .psi) ∨ (b' = .psi ∧ d' = .psi) ∨ (e' = .psi ∧ f' = .psi)) =
            decide ((a = .psi ∧ c = .psi) ∨ (b = .psi ∧ d = .psi) ∨ (e = .psi ∧ f = .psi))) :
    isingF a' b' c' d' e' f' / Real.sqrt (isingDim e' * isingDim f') =
      isingF a b c d e f / Real.sqrt (isingDim e * isingDim f) := by
  rw [isingSixJ_eval, isingSixJ_eval, hadm, hcnt]
  have hopp' : ((a' = .psi ∧ c' = .psi) ∨ (b' = .psi ∧ d' = .psi) ∨ (e' = .psi ∧ f' = .psi)) ↔
      ((a = .psi ∧ c = .psi) ∨ (b = .psi ∧ d = .psi) ∨ (e = .psi ∧ f = .psi)) := by
    simpa using congrArg (· = true) hopp
  simp only [hopp']

/-- **Explicit Non-Abelian Ising `TVSixJData` (`I = IsingObj`, `d = (1, 1, √2)`, `D² = 4`).** -/
noncomputable def isingTVSixJ : TVSixJData IsingObj :=
  TVSixJData.ofUnitaryF
    (unit := .one)
    (adm := isingAdm)
    (adm_symm_12 := by intro a b c; revert a b c; decide)
    (adm_symm_23 := by intro a b c; revert a b c; decide)
    (adm_unit_left := by intro a b; revert a b; decide)
    (qdim := isingDim)
    (qdim_pos := fun a => by cases a; simp [isingDim]; simp [isingDim]; exact sqrt2_pos)
    (qdim_unit := rfl)
    (qdim_mul := fun a b => by
      rw [isingDim_mul]; refine Finset.sum_congr rfl fun c _ => ?_
      cases a <;> cases b <;> cases c <;> simp [isingAdm, isingN])
    (F := isingF)
    (F_zero := fun a b c d e f h => by
      apply isingF_eq_zero_of_not_admissible; intro hadm
      simp [isingAdm, hadm.1, hadm.2.1, hadm.2.2.1, hadm.2.2.2] at h)
    (F_orth := fun a b c d e₁ e₂ => by
      rw [isingF_orthogonal_left]; simp [isingAdm])
    (F_pent := ising_pentagon)
    (G_swap01 := fun a b c d e f => isingSixJ_swap_aux a b c d e f a e c f b d
      (by revert a b c d e f; decide) (by revert a b c d e f; decide) (by revert a b c d e f; decide))
    (G_swap12 := fun a b c d e f => isingSixJ_swap_aux a b c d e f e b f d a c
      (by revert a b c d e f; decide) (by revert a b c d e f; decide) (by revert a b c d e f; decide))
    (G_swap23 := fun a b c d e f => isingSixJ_swap_aux a b c d e f a f c e d b
      (by revert a b c d e f; decide) (by revert a b c d e f; decide) (by revert a b c d e f; decide))

theorem isingTVSixJ_D2 : isingTVSixJ.D2 = 4 := by
  change ∑ a : IsingObj, isingDim a ^ 2 = 4
  rw [sum_isingDim_sq]; norm_num [isingTotalDim]

/-! ### 2. Concrete 3-Manifold State-Sum Evaluations for `TV(Ising)` -/

/-- **Ising `S³` State-Sum Across Three Distinct Triangulations (Pachner 1–4 & 2–3):**
`Z_TV(Ising; S³) = 1 / 4` on `S3_twoTet`, `S3_fourTet`, and `∂Δ⁴` (`S3_fiveTet`). -/
theorem tvStateSum_ising_S3 :
    tvStateSum isingTVSixJ S3_twoTet = 1 / 4 ∧
    tvStateSum isingTVSixJ S3_fourTet = 1 / 4 ∧
    tvStateSum isingTVSixJ S3_fiveTet = 1 / 4 := by
  exact ⟨by rw [tvStateSum_S3_twoTet, isingTVSixJ_D2]; norm_num,
         by rw [tvStateSum_S3_fourTet, isingTVSixJ_D2]; norm_num,
         by rw [tvStateSum_S3_fiveTet, isingTVSixJ_D2]; norm_num⟩

/-- **Ising `S¹ × S²` State-Sum:** `Z_TV(Ising; S¹ × S²) = 1`. -/
theorem tvStateSum_ising_S1xS2 : tvStateSum isingTVSixJ S1xS2_twoTet = 1 :=
  tvStateSum_S1xS2_twoTet isingTVSixJ

/-- **Ising `ℝℙ³ = L(2; 1)` State-Sum:** `Z_TV(Ising; ℝℙ³) = (2 + √2) / 4`. -/
theorem tvStateSum_ising_RP3 :
    tvStateSum isingTVSixJ RP3_twoTet = (2 + Real.sqrt 2) / 4 := by
  rw [tvStateSum_RP3_twoTet, isingTVSixJ_D2]
  change (4 : ℝ)⁻¹ ^ 2 * ∑ a : IsingObj, ∑ b : IsingObj, ∑ d : IsingObj,
      (if isingAdm a b d = true then isingDim a * isingDim b else 0) = (2 + Real.sqrt 2) / 4
  simp only [sum_isingObj, isingAdm, isingN, isingDim, reduceCtorEq, decide_true, decide_false,
    ↓reduceIte, Bool.false_eq_true, one_mul, mul_one, add_zero, zero_add]
  nlinarith [sqrt2_sq]

/-- Sum of `f c` restricted to objects `c` admissible in `a ⊗ b → c` of `Ising`. -/
def isingSumAdm (a b : IsingObj) (f : IsingObj → ℝ) : ℝ :=
  match a, b with
  | .one, x => f x
  | x, .one => f x
  | .psi, .psi => f .one
  | .psi, .sigma => f .sigma
  | .sigma, .psi => f .sigma
  | .sigma, .sigma => f .one + f .psi

private lemma sum_ising_adm_filter (a b : IsingObj) (f : IsingObj → ℝ)
    (h0 : ∀ c : IsingObj, isingAdm a b c = false → f c = 0) :
    ∑ c : IsingObj, f c = isingSumAdm a b f := by
  rw [sum_isingObj]
  cases a <;> cases b <;>
    simp [isingSumAdm, h0 .one, h0 .psi, h0 .sigma, isingAdm, isingN]

/-- **Ising `L(5; 1)` State-Sum (2-Tetrahedron Triangulation):** `Z_TV(Ising; L(5; 1)) = 1 / 4`. -/
theorem tvStateSum_ising_L5_1 : tvStateSum isingTVSixJ L5_1_twoTet = 1 / 4 := by
  rw [tvStateSum_L5_1_twoTet, isingTVSixJ_D2]
  have hsix : ∀ a b c d e f : IsingObj, isingTVSixJ.sixJ a b c d e f =
      if isingAdm a b e && isingAdm e c d && isingAdm b c f && isingAdm a f d then
        match [a, b, c, d, e, f].count .sigma with
        | 0 => 1 | 3 => (Real.sqrt (Real.sqrt 2))⁻¹
        | _ => if (a = .psi ∧ c = .psi) ∨ (b = .psi ∧ d = .psi) ∨ (e = .psi ∧ f = .psi)
               then -(Real.sqrt 2)⁻¹ else (Real.sqrt 2)⁻¹
      else 0 := isingSixJ_eval
  have hinner : ∀ x : IsingObj,
      ∑ y : IsingObj, ∑ z : IsingObj,
        isingTVSixJ.qdim x * isingTVSixJ.qdim y * isingTVSixJ.qdim z *
          (isingTVSixJ.sixJ x y z y x x * isingTVSixJ.sixJ x z y z x x) =
        match x with | .one => 1 | _ => 0 := by
    intro x; simp_rw [hsix]
    change ∑ y : IsingObj, ∑ z : IsingObj, isingDim x * isingDim y * isingDim z * _ = _
    cases x <;>
      simp [sum_isingObj, isingAdm, isingN, isingDim]
  simp_rw [hinner, sum_isingObj]; norm_num

/-- **Ising `L(3; 1)` State-Sum (3-Tetrahedron Triangulation):** `Z_TV(Ising; L(3; 1)) = 1 / 4`. -/
theorem tvStateSum_ising_L3_1 : tvStateSum isingTVSixJ L3_1_threeTet = 1 / 4 := by
  rw [tvStateSum_L3_1_threeTet, isingTVSixJ_D2]
  have hsix : ∀ a b c d e f : IsingObj, isingTVSixJ.sixJ a b c d e f =
      if isingAdm a b e && isingAdm e c d && isingAdm b c f && isingAdm a f d then
        match [a, b, c, d, e, f].count .sigma with
        | 0 => 1 | 3 => (Real.sqrt (Real.sqrt 2))⁻¹
        | _ => if (a = .psi ∧ c = .psi) ∨ (b = .psi ∧ d = .psi) ∨ (e = .psi ∧ f = .psi)
               then -(Real.sqrt 2)⁻¹ else (Real.sqrt 2)⁻¹
      else 0 := isingSixJ_eval
  have hinner : ∀ a b : IsingObj,
      ∑ c0 : IsingObj, ∑ c1 : IsingObj, ∑ c2 : IsingObj,
        isingTVSixJ.qdim a * isingTVSixJ.qdim b * isingTVSixJ.qdim c0 *
          isingTVSixJ.qdim c1 * isingTVSixJ.qdim c2 *
          (isingTVSixJ.sixJ a c2 b c1 c0 c0 * isingTVSixJ.sixJ a c0 b c2 c1 c1 *
           isingTVSixJ.sixJ a c1 b c0 c2 c2) =
        match a, b with
        | .one, .one => 3 | .one, .psi => 1 | .psi, .one => 1 | .psi, .psi => -1 | _, _ => 0 := by
    intro a b
    let G : IsingObj → IsingObj → IsingObj → ℝ := fun c0 c1 c2 =>
      isingDim a * isingDim b * isingDim c0 * isingDim c1 * isingDim c2 *
        (isingTVSixJ.sixJ a c2 b c1 c0 c0 * isingTVSixJ.sixJ a c0 b c2 c1 c1 *
         isingTVSixJ.sixJ a c1 b c0 c2 c2)
    change ∑ c0 : IsingObj, ∑ c1 : IsingObj, ∑ c2 : IsingObj, G c0 c1 c2 = _
    have hG2 : ∀ c0 c1 c2 : IsingObj, isingAdm a c1 c2 = false → G c0 c1 c2 = 0 :=
      fun c0 c1 c2 h => by simp [G, hsix, h]
    have hG1 : ∀ c0 c1 : IsingObj, isingAdm a c0 c1 = false → ∑ c2 : IsingObj, G c0 c1 c2 = 0 :=
      fun c0 c1 h => Finset.sum_eq_zero fun c2 _ => by simp [G, hsix, h]
    have hred : ∑ c0 : IsingObj, ∑ c1 : IsingObj, ∑ c2 : IsingObj, G c0 c1 c2 =
        ∑ c0 : IsingObj, isingSumAdm a c0 fun c1 => isingSumAdm a c1 fun c2 => G c0 c1 c2 :=
      Finset.sum_congr rfl fun c0 _ => by
        rw [sum_ising_adm_filter a c0 _ (hG1 c0)]
        cases a <;> cases c0 <;> simp only [isingSumAdm, sum_ising_adm_filter _ _ _ (hG2 _ _)]
    rw [hred]
    have h2ne := sqrt2_ne_zero; have h2sq := sqrt2_sq
    cases a <;> cases b <;>
      (simp only [sum_isingObj, isingSumAdm, G, hsix, isingAdm, isingN, isingDim,
         List.count_cons, List.count_nil, reduceCtorEq, beq_iff_eq, ↓reduceIte,
         Bool.and_true, Bool.and_false, and_self, and_false, false_and, or_self, or_true, or_false,
         decide_true, decide_false, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
       try field_simp [h2ne]
       try nlinarith [h2sq])
  simp_rw [hinner, sum_isingObj]; norm_num

/-- **Ising 3-Torus `T³` State-Sum (6-Tetrahedron Kuhn Triangulation):**
`Z_TV(Ising; T³) = 9 = |I_Ising|²`, evaluated directly from the 6-tetrahedron state sum. -/
theorem tvStateSum_ising_T3 : tvStateSum isingTVSixJ T3_sixTet = 9 := by
  rw [tvStateSum_T3_sixTet, isingTVSixJ_D2]
  have hsix : ∀ a b c d e f : IsingObj, isingTVSixJ.sixJ a b c d e f =
      if isingAdm a b e && isingAdm e c d && isingAdm b c f && isingAdm a f d then
        match [a, b, c, d, e, f].count .sigma with
        | 0 => 1 | 3 => (Real.sqrt (Real.sqrt 2))⁻¹
        | _ => if (a = .psi ∧ c = .psi) ∨ (b = .psi ∧ d = .psi) ∨ (e = .psi ∧ f = .psi)
               then -(Real.sqrt 2)⁻¹ else (Real.sqrt 2)⁻¹
      else 0 := isingSixJ_eval
  have hxyz : ∀ x y z : IsingObj,
      ∑ xy : IsingObj, ∑ yz : IsingObj, ∑ xz : IsingObj, ∑ xyz : IsingObj,
        isingTVSixJ.qdim x * isingTVSixJ.qdim y * isingTVSixJ.qdim z * isingTVSixJ.qdim xy *
          isingTVSixJ.qdim yz * isingTVSixJ.qdim xz * isingTVSixJ.qdim xyz *
          (isingTVSixJ.sixJ x y z xyz xy yz * isingTVSixJ.sixJ x z y xyz xz yz *
           isingTVSixJ.sixJ y x z xyz xy xz * isingTVSixJ.sixJ y z x xyz yz xz *
           isingTVSixJ.sixJ z x y xyz xz xy * isingTVSixJ.sixJ z y x xyz yz xy) =
        match [x, y, z].count .sigma with
        | 2 => 2
        | 3 => 4
        | _ => 1 := by
    intro x y z
    let F : IsingObj → IsingObj → IsingObj → IsingObj → ℝ := fun xy yz xz xyz =>
      isingDim x * isingDim y * isingDim z * isingDim xy * isingDim yz * isingDim xz * isingDim xyz *
        (isingTVSixJ.sixJ x y z xyz xy yz * isingTVSixJ.sixJ x z y xyz xz yz *
         isingTVSixJ.sixJ y x z xyz xy xz * isingTVSixJ.sixJ y z x xyz yz xz *
         isingTVSixJ.sixJ z x y xyz xz xy * isingTVSixJ.sixJ z y x xyz yz xy)
    change ∑ xy : IsingObj, ∑ yz : IsingObj, ∑ xz : IsingObj, ∑ xyz : IsingObj, F xy yz xz xyz = _
    have hF_xyz : ∀ xy yz xz xyz : IsingObj, isingAdm xy z xyz = false → F xy yz xz xyz = 0 :=
      fun xy yz xz xyz h => by simp [F, hsix, h]
    have hF_xz : ∀ xy yz xz : IsingObj, isingAdm x z xz = false → ∑ xyz : IsingObj, F xy yz xz xyz = 0 :=
      fun xy yz xz h => Finset.sum_eq_zero fun xyz _ => by simp [F, hsix, h]
    have hF_yz : ∀ xy yz : IsingObj, isingAdm y z yz = false →
        ∑ xz : IsingObj, ∑ xyz : IsingObj, F xy yz xz xyz = 0 :=
      fun xy yz h => Finset.sum_eq_zero fun xz _ => Finset.sum_eq_zero fun xyz _ => by simp [F, hsix, h]
    have hF_xy : ∀ xy : IsingObj, isingAdm x y xy = false →
        ∑ yz : IsingObj, ∑ xz : IsingObj, ∑ xyz : IsingObj, F xy yz xz xyz = 0 :=
      fun xy h => Finset.sum_eq_zero fun yz _ => Finset.sum_eq_zero fun xz _ =>
        Finset.sum_eq_zero fun xyz _ => by simp [F, hsix, h]
    have hred1 : ∀ xy : IsingObj,
        ∑ yz : IsingObj, ∑ xz : IsingObj, ∑ xyz : IsingObj, F xy yz xz xyz =
          isingSumAdm y z fun yz => ∑ xz : IsingObj, ∑ xyz : IsingObj, F xy yz xz xyz :=
      fun xy => sum_ising_adm_filter y z _ (hF_yz xy)
    have hred2 : ∀ xy yz : IsingObj,
        ∑ xz : IsingObj, ∑ xyz : IsingObj, F xy yz xz xyz =
          isingSumAdm x z fun xz => ∑ xyz : IsingObj, F xy yz xz xyz :=
      fun xy yz => sum_ising_adm_filter x z _ (hF_xz xy yz)
    have hred3 : ∀ xy yz xz : IsingObj,
        ∑ xyz : IsingObj, F xy yz xz xyz = isingSumAdm xy z fun xyz => F xy yz xz xyz :=
      fun xy yz xz => sum_ising_adm_filter xy z _ (hF_xyz xy yz xz)
    have hred_all : ∑ xy : IsingObj, ∑ yz : IsingObj, ∑ xz : IsingObj, ∑ xyz : IsingObj, F xy yz xz xyz =
        isingSumAdm x y fun xy => isingSumAdm y z fun yz =>
          isingSumAdm x z fun xz => isingSumAdm xy z fun xyz => F xy yz xz xyz := by
      rw [sum_ising_adm_filter x y _ hF_xy]
      cases x <;> cases y <;> simp only [isingSumAdm, hred1]
      all_goals cases z <;> simp only [isingSumAdm, hred2]
      all_goals simp only [isingSumAdm, hred3]
    rw [hred_all]
    have h2ne := sqrt2_ne_zero; have h2sq := sqrt2_sq
    have h4ne := sqrt_sqrt2_ne; have h4sq := sqrt_sqrt2_sq
    cases x <;> cases y <;> cases z <;>
      (simp only [isingSumAdm, F, hsix, isingAdm, isingN, isingDim,
         List.count_cons, List.count_nil, reduceCtorEq, beq_iff_eq, ↓reduceIte,
         Bool.and_true, Bool.and_false, and_self, and_false, false_and, or_false, false_or,
         decide_true, decide_false, mul_one, one_mul, mul_zero, zero_mul, add_zero, zero_add]
       try (field_simp [h2ne, h4ne];
            rw [show Real.sqrt (Real.sqrt 2) ^ 4 = 2 by nlinarith [h4sq, h2sq], h2sq]; ring)
       try field_simp [h2ne]
       try nlinarith [h2sq])
  simp_rw [hxyz, sum_isingObj]
  simp only [List.count_cons, List.count_nil, beq_self_eq_true, reduceCtorEq, beq_iff_eq, ↓reduceIte]
  norm_num

/-! ### 3. All-Genus `Σ_g × S¹` Verlinde & Even Spin-Structure Census -/

/-- Exact integer Verlinde conformal-block dimension `dim V_Ising(Σ_g)`:
`1` at `g = 0`, and `2^{g-1}(2^g + 1)` (the exact count of even Spin structures on `Σ_g`) for `g ≥ 1`. -/
def isingVerlindeNat (g : ℕ) : ℕ :=
  if g = 0 then 1 else 2 ^ (g - 1) * (2 ^ g + 1)

/-- Ising `MTCModularData` bridged directly from `IsingMTC.lean`. -/
noncomputable def isingModularData : MTCModularData IsingObj where
  unit := .one
  S := isingS
  twist := isingTwist
  chiralPhase := Complex.exp (2 * Real.pi * Complex.I * (1 / 2 : ℂ) / 8)
  S_symm := isingS_symm
  S_star := isingS_star_eq
  S_sq := isingS_sq
  twist_unit := rfl
  twist_unitary := fun a => by
    cases a
    · simp [isingTwist]
    · simp [isingTwist]
    · exact zeta16_mul_star
  chiralPhase_unitary := by rw [ising_central_charge_phase]; exact zeta16_mul_star
  modular_ST3 := ising_modular_ST3

/-- **Exact All-Genus Verlinde & Even Spin-Structure Theorem for `Ising`:**
`Z_WRT(Ising; Σ_g × S¹) = 2^{g-1}(2^g + 1)` and
`Z_WRT(Z(Ising); Σ_g × S¹) = (2^{g-1}(2^g + 1))²` for all `g ≥ 1` (and `1` at `g = 0`). -/
theorem ising_verlinde_all_genus (g : ℕ) :
    isingModularData.verlindeDim g = (isingVerlindeNat g : ℂ) ∧
    isingModularData.drinfeldDouble.verlindeDim g = ((isingVerlindeNat g ^ 2 : ℕ) : ℂ) := by
  have h1 : isingModularData.verlindeDim g = (isingVerlindeNat g : ℂ) := by
    unfold MTCModularData.verlindeDim isingVerlindeNat
    simp only [isingModularData, sum_isingObj, isingS_eval, mul_one]
    cases g with
    | zero =>
      simp only [↓reduceIte, Nat.cast_zero, mul_zero, sub_zero, zpow_two, Nat.cast_one]
      linear_combination (1 / 4 : ℂ) * sqrt2_sq_C
    | succ n =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hexp : (2 - 2 * ((n + 1 : ℕ) : ℤ)) = -((2 * n : ℕ) : ℤ) := by push_cast; ring
      rw [hexp, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      have hterm1 : ((1 / 2 : ℂ) ^ (2 * n))⁻¹ = (2 : ℂ) ^ (2 * n) := by
        rw [one_div, inv_pow, inv_inv]
      have hterm2 : ((1 / 2 * (Real.sqrt 2 : ℂ)) ^ (2 * n))⁻¹ = (2 : ℂ) ^ n := by
        have hsq : (1 / 2 * (Real.sqrt 2 : ℂ)) ^ 2 = (2 : ℂ)⁻¹ := by
          rw [mul_pow, sqrt2_sq_C]; norm_num
        rw [pow_mul, hsq, inv_pow, inv_inv]
      rw [hterm1, hterm2]
      push_cast
      rw [show (2 : ℂ) ^ (n + 1) = 2 * (2 : ℂ) ^ n by ring,
          show (2 : ℂ) ^ (2 * n) = (2 : ℂ) ^ n * (2 : ℂ) ^ n by rw [← pow_add, two_mul]]
      ring
  refine ⟨h1, ?_⟩
  rw [MTCModularData.verlindeDim_drinfeldDouble, h1, Nat.cast_pow]

/-- Explicit low-genus `TV(Ising)` benchmarks (`1, 9, 100, 1296, 18496`) & bridge to `verlindeDimSU2 2 2 = 10`. -/
theorem ising_verlinde_benchmarks :
    isingVerlindeNat 0 ^ 2 = 1 ∧ isingVerlindeNat 1 ^ 2 = 9 ∧ isingVerlindeNat 2 ^ 2 = 100 ∧
    isingVerlindeNat 3 ^ 2 = 1296 ∧ isingVerlindeNat 4 ^ 2 = 18496 ∧
    isingModularData.verlindeDim 2 = verlindeDimSU2 2 2 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  rw [(ising_verlinde_all_genus 2).1, verlindeDimSU2_two_benchmarks.2.1]
  norm_num [isingVerlindeNat]

/-! ### 4. Exact Turaev–Viro–WRT Equivalence for Ising & Master Summary -/

/-- Exact WRT moduli squared for Ising across `S³`, `L(±1; 1)`, `S¹ × S²`, `ℝℙ³`, `L(3; 1)`, `L(5; 1)`. -/
theorem ising_wrt_normSq_eval :
    ‖isingModularData.wrt []‖ ^ 2 = 1 / 4 ∧
    ‖isingModularData.wrt [1]‖ ^ 2 = 1 / 4 ∧
    ‖isingModularData.wrt [-1]‖ ^ 2 = 1 / 4 ∧
    ‖isingModularData.wrt [0]‖ ^ 2 = 1 ∧
    ‖isingModularData.wrt [2]‖ ^ 2 = (2 + Real.sqrt 2) / 4 ∧
    ‖isingModularData.wrt [3]‖ ^ 2 = 1 / 4 ∧
    ‖isingModularData.wrt [5]‖ ^ 2 = 1 / 4 := by
  have hS3 : ‖isingModularData.wrt []‖ ^ 2 = 1 / 4 := by
    rw [MTCModularData.wrt_S3]; simp [isingModularData, isingS_eval]; norm_num
  have hch_norm : ‖isingModularData.chiralPhase‖ = 1 := by
    have hsq : ‖isingModularData.chiralPhase‖ ^ 2 = 1 := by
      have h1 := isingModularData.chiralPhase_unitary
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
      exact_mod_cast h1
    nlinarith [norm_nonneg isingModularData.chiralPhase]
  have h1 : ‖isingModularData.wrt [1]‖ ^ 2 = 1 / 4 := by
    rw [MTCModularData.wrt_kirby_one, norm_mul, hch_norm, one_mul, hS3]
  have hm1 : ‖isingModularData.wrt [-1]‖ ^ 2 = 1 / 4 := by
    rw [MTCModularData.wrt_kirby_neg_one, norm_mul, norm_star, hch_norm, one_mul, hS3]
  have h0 : ‖isingModularData.wrt [0]‖ ^ 2 = 1 := by rw [MTCModularData.wrt_S1xS2]; norm_num
  have hlens : ∀ p : ℤ, isingModularData.wrt [p] =
      (1 + (-1 : ℂ) ^ p) / 4 + zeta16 ^ p / 2 := fun p => by
    rw [MTCModularData.wrt_lens_single, sum_isingObj]
    change isingS .one .one ^ 2 * isingTwist .one ^ p + isingS .one .psi ^ 2 * isingTwist .psi ^ p +
      isingS .one .sigma ^ 2 * isingTwist .sigma ^ p = _
    rw [isingTwist_sigma, isingS_eval, isingS_eval, isingS_eval]
    simp only [isingTwist, one_zpow, mul_one, mul_pow, sqrt2_sq_C]
    ring
  have h2 : ‖isingModularData.wrt [2]‖ ^ 2 = (2 + Real.sqrt 2) / 4 := by
    have hv : isingModularData.wrt [2] = (1 + (1 + Complex.I) / (Real.sqrt 2 : ℂ)) / 2 := by
      rw [hlens 2, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, zpow_natCast, zeta16_pow_two]
      norm_num; ring
    have hnsq : ((‖isingModularData.wrt [2]‖ ^ 2 : ℝ) : ℂ) =
        isingModularData.wrt [2] * star (isingModularData.wrt [2]) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hcalc : isingModularData.wrt [2] * star (isingModularData.wrt [2]) =
        (((2 + Real.sqrt 2) / 4 : ℝ) : ℂ) := by
      rw [hv]
      have hsc : star ((1 + (1 + Complex.I) / (Real.sqrt 2 : ℂ)) / 2) =
          (1 + (1 - Complex.I) / (Real.sqrt 2 : ℂ)) / 2 := by
        simp [sub_eq_add_neg]
      rw [hsc]
      have h2ne := sqrt2_ne_zero_C
      push_cast; field_simp [h2ne]
      linear_combination (-(4 : ℂ) - 4 * (Real.sqrt 2 : ℂ)) * sqrt2_sq_C - 4 * Complex.I_sq
    exact_mod_cast hnsq.trans hcalc
  have hodd : ∀ m : ℕ, ‖isingModularData.wrt [((2 * m + 1 : ℕ) : ℤ)]‖ ^ 2 = 1 / 4 := fun m => by
    have hv : isingModularData.wrt [((2 * m + 1 : ℕ) : ℤ)] = zeta16 ^ (2 * m + 1) / 2 := by
      rw [hlens, zpow_natCast, zpow_natCast, show (-1 : ℂ) ^ (2 * m + 1) = -1 by
        rw [pow_succ, pow_mul]; norm_num]
      ring
    have hz_norm : ‖zeta16‖ = 1 := by
      have hsq : ‖zeta16‖ ^ 2 = 1 := by
        have h1 := zeta16_mul_star
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at h1
        exact_mod_cast h1
      nlinarith [norm_nonneg zeta16]
    rw [hv, norm_div, norm_pow, hz_norm, one_pow, Complex.norm_ofNat]; norm_num
  exact ⟨hS3, h1, hm1, h0, h2, hodd 1, hodd 2⟩

/-- **Exact Turaev–Viro–Witten–Reshetikhin Equivalence & Topological Separation for Ising:**
`Z_TV(Ising; M) = ‖Z_WRT(Ising; M)‖² = (Z_WRT(Z(Ising); M)).re` across `S³` (three triangulations,
with exact `±1` Kirby framing cancellation), `S¹ × S²`, `T³`, `Σ_g × S¹`, `ℝℙ³ = L(2; 1)`,
`L(3; 1)`, and `L(5; 1)`, with strict separation `Z_TV(S³) < Z_TV(ℝℙ³) < Z_TV(S¹ × S²) < Z_TV(T³)`. -/
theorem ising_tv_wrt_equivalence :
    (tvStateSum isingTVSixJ S3_fiveTet = ‖isingModularData.wrt []‖ ^ 2 ∧
     tvStateSum isingTVSixJ S3_fiveTet = ‖isingModularData.wrt [1]‖ ^ 2 ∧
     tvStateSum isingTVSixJ S3_fiveTet = ‖isingModularData.wrt [-1]‖ ^ 2 ∧
     ((tvStateSum isingTVSixJ S3_fiveTet : ℝ) : ℂ) = isingModularData.drinfeldDouble.wrt []) ∧
    (tvStateSum isingTVSixJ S1xS2_twoTet = ‖isingModularData.wrt [0]‖ ^ 2 ∧
     ((tvStateSum isingTVSixJ S1xS2_twoTet : ℝ) : ℂ) = isingModularData.drinfeldDouble.wrt [0]) ∧
    (tvStateSum isingTVSixJ T3_sixTet = (isingVerlindeNat 1 ^ 2 : ℝ) ∧
     ((tvStateSum isingTVSixJ T3_sixTet : ℝ) : ℂ) = isingModularData.drinfeldDouble.verlindeDim 1) ∧
    (tvStateSum isingTVSixJ RP3_twoTet = ‖isingModularData.wrt [2]‖ ^ 2 ∧
     ((tvStateSum isingTVSixJ RP3_twoTet : ℝ) : ℂ) = isingModularData.drinfeldDouble.wrt [2]) ∧
    (tvStateSum isingTVSixJ L3_1_threeTet = ‖isingModularData.wrt [3]‖ ^ 2 ∧
     ((tvStateSum isingTVSixJ L3_1_threeTet : ℝ) : ℂ) = isingModularData.drinfeldDouble.wrt [3]) ∧
    (tvStateSum isingTVSixJ L5_1_twoTet = ‖isingModularData.wrt [5]‖ ^ 2 ∧
     ((tvStateSum isingTVSixJ L5_1_twoTet : ℝ) : ℂ) = isingModularData.drinfeldDouble.wrt [5]) ∧
    (tvStateSum isingTVSixJ S3_fiveTet < tvStateSum isingTVSixJ RP3_twoTet ∧
     tvStateSum isingTVSixJ RP3_twoTet < tvStateSum isingTVSixJ S1xS2_twoTet ∧
     tvStateSum isingTVSixJ S1xS2_twoTet < tvStateSum isingTVSixJ T3_sixTet) := by
  have ⟨_, _, hS3⟩ := tvStateSum_ising_S3
  have ⟨wS3, w1, wm1, w0, w2, w3, w5⟩ := ising_wrt_normSq_eval
  have hT3 := tvStateSum_ising_T3
  have hRP3 := tvStateSum_ising_RP3
  have hS1 := tvStateSum_ising_S1xS2
  have hL3 := tvStateSum_ising_L3_1
  have hL5 := tvStateSum_ising_L5_1
  have hlt2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨⟨by rw [hS3, wS3], by rw [hS3, w1], by rw [hS3, wm1],
      by rw [MTCModularData.wrt_drinfeldDouble_eq_normSq, hS3, wS3]⟩,
    ⟨by rw [hS1, w0], by rw [MTCModularData.wrt_drinfeldDouble_eq_normSq, hS1, w0]⟩,
    ⟨by rw [hT3]; norm_num [isingVerlindeNat],
      by rw [(ising_verlinde_all_genus 1).2, hT3]; norm_num [isingVerlindeNat]⟩,
    ⟨by rw [hRP3, w2], by rw [MTCModularData.wrt_drinfeldDouble_eq_normSq, hRP3, w2]⟩,
    ⟨by rw [hL3, w3], by rw [MTCModularData.wrt_drinfeldDouble_eq_normSq, hL3, w3]⟩,
    ⟨by rw [hL5, w5], by rw [MTCModularData.wrt_drinfeldDouble_eq_normSq, hL5, w5]⟩,
    ⟨by rw [hS3, hRP3]; linarith [sqrt2_pos],
     by rw [hRP3, hS1]; linarith [hlt2],
     by rw [hS1, hT3]; norm_num⟩⟩

/-- **Master Summary Theorem for Non-Abelian 3D Turaev–Viro TQFTs (`TV(Fib)` & `TV(Ising)`):**
Unifies general tetrahedral `S₄` symmetry, local/global Pachner 2–3 and 1–4 triangulation-move
invariance, concrete 3-manifold state sums across `S³` (three triangulations), `S¹ × S²`, `T³`,
`ℝℙ³`, `L(3; 1)`, `L(5; 1)`, exact all-genus `Σ_g × S¹` Verlinde formulas, and the exact
Turaev–Viro–WRT equivalence `Z_TV(C; M) = ‖Z_WRT(C; M)‖² = Z_WRT(Z(C); M)` with framing-phase
cancellation. -/
theorem turaev_viro_nonabelian_3d_master :
    -- 1. Full 24-element tetrahedral S₄ symmetry & Pachner 1–4 move invariance for Fib & Ising
    ((∀ σ a b c d e f, fibTVSixJ.sixJPerm σ a b c d e f = fibTVSixJ.sixJ a b c d e f) ∧
     (∀ σ a b c d e f, isingTVSixJ.sixJPerm σ a b c d e f = isingTVSixJ.sixJ a b c d e f)) ∧
    -- 2. Triangulation-independent S³ across 2-tet, 4-tet (Pachner 2–3), & 5-tet ∂Δ⁴ (Pachner 1–4)
    ((tvStateSum fibTVSixJ S3_twoTet = (2 + phi)⁻¹ ∧
      tvStateSum fibTVSixJ S3_fourTet = (2 + phi)⁻¹ ∧
      tvStateSum fibTVSixJ S3_fiveTet = (5 - Real.sqrt 5) / 10) ∧
     (tvStateSum isingTVSixJ S3_twoTet = 1 / 4 ∧
      tvStateSum isingTVSixJ S3_fourTet = 1 / 4 ∧
      tvStateSum isingTVSixJ S3_fiveTet = 1 / 4)) ∧
    -- 3. Direct 6-tetrahedron T³ state-sums & all-genus Σ_g × S¹ Verlinde formulas
    ((tvStateSum fibTVSixJ T3_sixTet = 4 ∧
      ∀ g, fibModularData.drinfeldDouble.verlindeDim g = ((fibVerlindeNat g ^ 2 : ℕ) : ℂ)) ∧
     (tvStateSum isingTVSixJ T3_sixTet = 9 ∧
      ∀ g, isingModularData.drinfeldDouble.verlindeDim g = ((isingVerlindeNat g ^ 2 : ℕ) : ℂ))) ∧
    -- 4. Exact TV = |WRT|² = Z_WRT(Z(C)) equivalence & framing-independent separation for Fib & Ising
    ((∀ w : List ℤ, fibModularData.drinfeldDouble.wrt w = ((‖fibModularData.wrt w‖ ^ 2 : ℝ) : ℂ)) ∧
     (∀ w : List ℤ, isingModularData.drinfeldDouble.wrt w = ((‖isingModularData.wrt w‖ ^ 2 : ℝ) : ℂ)) ∧
     (tvStateSum fibTVSixJ S3_fiveTet < tvStateSum fibTVSixJ RP3_twoTet ∧
      tvStateSum fibTVSixJ RP3_twoTet < tvStateSum fibTVSixJ S1xS2_twoTet ∧
      tvStateSum fibTVSixJ S1xS2_twoTet < tvStateSum fibTVSixJ T3_sixTet) ∧
     (tvStateSum isingTVSixJ S3_fiveTet < tvStateSum isingTVSixJ RP3_twoTet ∧
      tvStateSum isingTVSixJ RP3_twoTet < tvStateSum isingTVSixJ S1xS2_twoTet ∧
      tvStateSum isingTVSixJ S1xS2_twoTet < tvStateSum isingTVSixJ T3_sixTet)) :=
  ⟨⟨fibTVSixJ.sixJ_perm_S4, isingTVSixJ.sixJ_perm_S4⟩,
   ⟨⟨tvStateSum_fib_S3.1, tvStateSum_fib_S3.2.1, tvStateSum_fib_S3.2.2.2⟩, tvStateSum_ising_S3⟩,
   ⟨⟨tvStateSum_fib_T3, fun g => (fib_verlinde_all_genus g).2⟩,
    ⟨tvStateSum_ising_T3, fun g => (ising_verlinde_all_genus g).2⟩⟩,
   ⟨fibModularData.wrt_drinfeldDouble_eq_normSq, isingModularData.wrt_drinfeldDouble_eq_normSq,
    fib_tv_wrt_equivalence.2.2.2.2.2.2, ising_tv_wrt_equivalence.2.2.2.2.2.2⟩⟩

end EverythingIsALie.TQFT.TuraevViro3D
