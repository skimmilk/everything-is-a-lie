/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E7.WeylRealization

/-!
# Self-Centralizing Maximal Torus `T⁷ ⊂ CompactE7` (via `T⁶ ⊂ CompactE6` and `TriC`)

Proves unconditionally that the rank-6 maximal torus `e6TorusAngle` of `CompactE6` and the rank-7
maximal torus `e7TorusAngle` of `CompactE7` are self-centralizing:
1. `e6_centralizer_torus_eq_range`: a single regular `SU(3)³` torus element separates all 27
   `TriC = M₃(ℂ)³` weights, forcing any centralizer element to act diagonally on `TriC`; preserving
   the cubic invariant `det A + det B + det C - Tr(ABC)` then forces membership in `range e6TorusAngle`.
2. `e7_centralizer_torus_eq_range`: any `h : CompactE7` commuting with `e7TorusAngle` reduces via
   `e7E6U1Centralizer_eq_range` to `(E₆ × U(1)) / ℤ₃` and thence by `e6_centralizer_torus_eq_range`
   to `Set.range e7TorusAngle`.
-/

namespace EverythingIsALie.CompactLie.E7Haar
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group
open EverythingIsALie.CompactLie.F4Group EverythingIsALie.CompactLie.E6
open EverythingIsALie.CompactLie.E6Group EverythingIsALie.CompactLie.E6GUT
open EverythingIsALie.CompactLie.E7 EverythingIsALie.CompactLie.E7Group
open EverythingIsALie.CompactLie.E7Weyl
noncomputable section

private lemma phaseC_ne_of_abs_lt_one {x y : ℝ} (hne : x ≠ y) (hbd : |x - y| < 1) : phaseC x ≠ phaseC y := by
  intro heq
  rw [phaseC, phaseC, Complex.exp_eq_exp_iff_exists_int] at heq
  obtain ⟨k, hk⟩ := heq
  have hre : x - y = (k : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
    linarith
  by_cases hk0 : k = 0
  · subst hk0; simp at hre; exact hne (sub_eq_zero.mp hre)
  · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
    have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    rw [hre, abs_mul, abs_of_pos (by linarith : 0 < 2 * Real.pi)] at hbd
    nlinarith

private lemma su3CubedToE6_eq_e6TorusAngle (a b c : Fin 3 → ℝ)
    (ha : a 0 + a 1 + a 2 = 0) (hb : b 0 + b 1 + b 2 = 0) (hc : c 0 + c 1 + c 2 = 0) :
    ∃ φ : Fin 6 → ℝ, su3CubedToE6 (su3Diag a ha, su3Diag b hb, su3Diag c hc) = e6TorusAngle φ := by
  let v : Fin 6 → ℝ := ![((a 2 - a 1) + (b 2 - b 1)) / 2, (a 0 + b 0) / 2 - c 0, (a 0 + b 0) / 2 - c 1,
    (a 0 + b 0) / 2 - c 2, ((a 2 - a 1) - (b 2 - b 1)) / 2, (a 0 - b 0) / 2]
  refine ⟨e6VToAngle v, ?_⟩
  rw [e6TorusAngle_eq_e6TorusV, e6AngleToV_e6VToAngle, e6TorusV_eq_su3Cubed]
  have hA : e6TriA v = a := funext fun k => by fin_cases k <;> (simp [e6TriA, v]; linarith)
  have hB : e6TriB v = b := funext fun k => by fin_cases k <;> (simp [e6TriB, e6TriA, v]; linarith)
  have hC : e6TriC v = c := funext fun k => by fin_cases k <;> (simp [e6TriC, e6TriB, e6TriA, v]; linarith)
  congr 1
  exact Prod.ext (Subtype.ext (by simp [su3Diag, hA]))
    (Prod.ext (Subtype.ext (by simp [su3Diag, hB])) (Subtype.ext (by simp [su3Diag, hC])))

private lemma phaseC_arg_of_unit {z : ℂ} (hz : z * star z = 1) : phaseC (Complex.arg z) = z := by
  have hn : ‖z‖ = 1 := by
    have hns : Complex.normSq z = 1 := by
      have h := congrArg Complex.re hz; rw [Complex.star_def, Complex.mul_conj] at h; simpa using h
    rw [Complex.norm_eq_sqrt_sq_add_sq, show z.re ^ 2 + z.im ^ 2 = 1 by simpa [Complex.normSq_apply, sq] using hns,
      Real.sqrt_one]
  have h := Complex.norm_mul_exp_arg_mul_I z; rwa [hn, Complex.ofReal_one, one_mul] at h

private lemma mat3_single_mul_trace (i j k : Fin 3) :
    ((Matrix.single i j (1 : ℂ) : Mat3C) * Matrix.single j k 1 * Matrix.single k i 1).trace = 1 := by
  have hmul (a b c d : Fin 3) : (Matrix.single a b (1 : ℂ) : Mat3C) * Matrix.single c d 1 =
      if b = c then Matrix.single a d 1 else 0 := by
    ext r t; by_cases hbc : b = c
    · subst hbc; simp only [↓reduceIte, Matrix.mul_apply, Matrix.single, Matrix.of_apply]
      rw [Finset.sum_eq_single b (fun x _ hx => by simp [hx.symm]) (fun h => absurd (Finset.mem_univ _) h)]
      by_cases h1 : a = r <;> by_cases h2 : d = t <;> simp [h1, h2]
    · simp only [hbc, ↓reduceIte, Matrix.mul_apply, Matrix.single, Matrix.of_apply, Matrix.zero_apply]
      exact Finset.sum_eq_zero fun x _ => by split_ifs <;> simp_all
  rw [hmul, if_pos rfl, hmul, if_pos rfl]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.single, Matrix.of_apply]
  rw [Finset.sum_eq_single i (fun r _ hr => by simp [hr.symm]) (fun h => absurd (Finset.mem_univ _) h)]; simp

/-- **Self-Centralizing Maximal Torus `T⁶ ⊂ CompactE6`:** every `g : CompactE6` commuting with
`e6TorusAngle` lies in `Set.range e6TorusAngle`. -/
theorem e6_centralizer_torus_eq_range (g : CompactE6)
    (hcomm : ∀ φ : Fin 6 → ℝ, g * e6TorusAngle φ = e6TorusAngle φ * g) :
    ∃ φ : Fin 6 → ℝ, g = e6TorusAngle φ := by
  have hcomm_su3 (a b c : Fin 3 → ℝ) (ha : a 0 + a 1 + a 2 = 0) (hb : b 0 + b 1 + b 2 = 0) (hc : c 0 + c 1 + c 2 = 0) (M : TriC) :
      albertToTri (g.1.1 *ᵥ triToAlbert (su3CubedTri (su3Diag a ha) (su3Diag b hb) (su3Diag c hc) M)) =
        su3CubedTri (su3Diag a ha) (su3Diag b hb) (su3Diag c hc) (albertToTri (g.1.1 *ᵥ triToAlbert M)) := by
    obtain ⟨φ, hφ⟩ := su3CubedToE6_eq_e6TorusAngle a b c ha hb hc
    have hc1 := congrArg (fun f : CompactE6 => albertToTri (f.1.1 *ᵥ triToAlbert M)) (hcomm φ)
    rw [← hφ] at hc1
    change albertToTri ((g.1.1 * triEndMat (su3CubedTri _ _ _)) *ᵥ triToAlbert M) =
      albertToTri ((triEndMat (su3CubedTri _ _ _) * g.1.1) *ᵥ triToAlbert M) at hc1
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      triEndMat_mulVec _ (su3CubedTri_add _ _ _) (su3CubedTri_smul _ _ _),
      triEndMat_mulVec _ (su3CubedTri_add _ _ _) (su3CubedTri_smul _ _ _),
      albertToTri_triToAlbert, albertToTri_triToAlbert] at hc1
    exact hc1
  let a₀ : Fin 3 → ℝ := ![1 / 1000, 2 / 1000, -3 / 1000]
  let b₀ : Fin 3 → ℝ := ![10 / 1000, 20 / 1000, -30 / 1000]
  let c₀ : Fin 3 → ℝ := ![100 / 1000, 200 / 1000, -300 / 1000]
  have ha₀ : a₀ 0 + a₀ 1 + a₀ 2 = 0 := by simp [a₀]; ring
  have hb₀ : b₀ 0 + b₀ 1 + b₀ 2 = 0 := by simp [b₀]; ring
  have hc₀ : c₀ 0 + c₀ 1 + c₀ 2 = 0 := by simp [c₀]; ring
  let wZ : Fin 3 → Fin 3 → Fin 3 → ℤ := fun blk i j =>
    match blk with
    | 0 => (![1, 2, -3] : Fin 3 → ℤ) i - (![10, 20, -30] : Fin 3 → ℤ) j
    | 1 => (![10, 20, -30] : Fin 3 → ℤ) i - (![100, 200, -300] : Fin 3 → ℤ) j
    | 2 => (![100, 200, -300] : Fin 3 → ℤ) i - (![1, 2, -3] : Fin 3 → ℤ) j
  have hwZ_inj : ∀ b₁ i₁ j₁ b₂ i₂ j₂ : Fin 3, (b₁, i₁, j₁) ≠ (b₂, i₂, j₂) →
      wZ b₁ i₁ j₁ ≠ wZ b₂ i₂ j₂ ∧ |wZ b₁ i₁ j₁ - wZ b₂ i₂ j₂| < 1000 := by decide
  have hw_ne (b₁ i₁ j₁ b₂ i₂ j₂ : Fin 3) (hne : (b₁, i₁, j₁) ≠ (b₂, i₂, j₂)) :
      phaseC ((wZ b₁ i₁ j₁ : ℝ) / 1000) ≠ phaseC ((wZ b₂ i₂ j₂ : ℝ) / 1000) := by
    obtain ⟨h1, h2⟩ := hwZ_inj b₁ i₁ j₁ b₂ i₂ j₂ hne
    refine phaseC_ne_of_abs_lt_one (fun h => h1 (Int.cast_injective (by linarith : (wZ b₁ i₁ j₁ : ℝ) = (wZ b₂ i₂ j₂ : ℝ)))) ?_
    rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000), div_lt_one (by norm_num : (0 : ℝ) < 1000)]
    exact_mod_cast h2
  have hsu0_entry (M : TriC) :
      let N := su3CubedTri (su3Diag a₀ ha₀) (su3Diag b₀ hb₀) (su3Diag c₀ hc₀) M
      (∀ i j, N.1 i j = phaseC ((wZ 0 i j : ℝ) / 1000) * M.1 i j) ∧
      (∀ i j, N.2.1 i j = phaseC ((wZ 1 i j : ℝ) / 1000) * M.2.1 i j) ∧
      (∀ i j, N.2.2 i j = phaseC ((wZ 2 i j : ℝ) / 1000) * M.2.2 i j) := by
    have hd (u v : Fin 3 → ℝ) (A : Mat3C) (i j : Fin 3) :
        (Matrix.diagonal (fun k => phaseC (u k)) * A * (Matrix.diagonal (fun k => phaseC (v k)))ᴴ) i j =
          phaseC (u i - v j) * A i j := by
      rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
      simp only [Pi.star_apply, ← phaseC_neg, sub_eq_add_neg, phaseC_add]; ring
    refine ⟨fun i j => ?_, fun i j => ?_, fun i j => ?_⟩ <;>
      (simp only [su3CubedTri, su3Diag, hd]; congr 2; fin_cases i <;> fin_cases j <;> (simp [a₀, b₀, c₀, wZ]; ring))
  have hkill {p q x : ℂ} (hne : p ≠ q) (h : p * x = q * x) : x = 0 :=
    (mul_eq_zero.mp (by linear_combination h : (p - q) * x = 0)).resolve_left (sub_ne_zero.mpr hne)
  let Tfun (M : TriC) : TriC := albertToTri (g.1.1 *ᵥ triToAlbert M)
  let lA : Fin 3 → Fin 3 → ℂ := fun i j => (Tfun (Matrix.single i j 1, 0, 0)).1 i j
  let lB : Fin 3 → Fin 3 → ℂ := fun i j => (Tfun (0, Matrix.single i j 1, 0)).2.1 i j
  let lC : Fin 3 → Fin 3 → ℂ := fun i j => (Tfun (0, 0, Matrix.single i j 1)).2.2 i j
  have hT_singleA (i j : Fin 3) : Tfun (Matrix.single i j 1, 0, 0) = (lA i j • Matrix.single i j 1, 0, 0) := by
    have hc1 := hcomm_su3 a₀ b₀ c₀ ha₀ hb₀ hc₀ (Matrix.single i j 1, 0, 0)
    have hL : su3CubedTri (su3Diag a₀ ha₀) (su3Diag b₀ hb₀) (su3Diag c₀ hc₀) (Matrix.single i j 1, 0, 0) =
        phaseC ((wZ 0 i j : ℝ) / 1000) • (Matrix.single i j 1, 0, 0) :=
      Prod.ext (by ext r c; rw [(hsu0_entry _).1]; by_cases h : i = r ∧ j = c <;> [rcases h with ⟨rfl, rfl⟩; simp [Matrix.single, h]]; simp [Matrix.single])
        (Prod.ext (by ext r c; rw [(hsu0_entry _).2.1]; simp) (by ext r c; rw [(hsu0_entry _).2.2]; simp))
    rw [hL, triToAlbert_smul, Matrix.mulVec_smul, albertToTri_smul] at hc1
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext r c; by_cases h : i = r ∧ j = c
      · rcases h with ⟨rfl, rfl⟩; simp [lA, Matrix.single]
      · have hne : ((0 : Fin 3), i, j) ≠ (0, r, c) := fun e => h ⟨congrArg (fun t => t.2.1) e, congrArg (fun t => t.2.2) e⟩
        have hrc := congrFun (congrFun (congrArg Prod.fst hc1) r) c; rw [(hsu0_entry _).1] at hrc
        simpa [Matrix.single, h] using hkill (hw_ne 0 i j 0 r c hne) hrc
    · ext r c; have hrc := congrFun (congrFun (congrArg (fun t : TriC => t.2.1) hc1) r) c; rw [(hsu0_entry _).2.1] at hrc
      exact hkill (hw_ne 0 i j 1 r c fun e => by cases e) hrc
    · ext r c; have hrc := congrFun (congrFun (congrArg (fun t : TriC => t.2.2) hc1) r) c; rw [(hsu0_entry _).2.2] at hrc
      exact hkill (hw_ne 0 i j 2 r c fun e => by cases e) hrc
  have hT_singleB (i j : Fin 3) : Tfun (0, Matrix.single i j 1, 0) = (0, lB i j • Matrix.single i j 1, 0) := by
    have hc1 := hcomm_su3 a₀ b₀ c₀ ha₀ hb₀ hc₀ (0, Matrix.single i j 1, 0)
    have hL : su3CubedTri (su3Diag a₀ ha₀) (su3Diag b₀ hb₀) (su3Diag c₀ hc₀) (0, Matrix.single i j 1, 0) =
        phaseC ((wZ 1 i j : ℝ) / 1000) • (0, Matrix.single i j 1, 0) :=
      Prod.ext (by ext r c; rw [(hsu0_entry _).1]; simp)
        (Prod.ext (by ext r c; rw [(hsu0_entry _).2.1]; by_cases h : i = r ∧ j = c <;> [rcases h with ⟨rfl, rfl⟩; simp [Matrix.single, h]]; simp [Matrix.single])
          (by ext r c; rw [(hsu0_entry _).2.2]; simp))
    rw [hL, triToAlbert_smul, Matrix.mulVec_smul, albertToTri_smul] at hc1
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext r c; have hrc := congrFun (congrFun (congrArg Prod.fst hc1) r) c; rw [(hsu0_entry _).1] at hrc
      exact hkill (hw_ne 1 i j 0 r c fun e => by cases e) hrc
    · ext r c; by_cases h : i = r ∧ j = c
      · rcases h with ⟨rfl, rfl⟩; simp [lB, Matrix.single]
      · have hne : ((1 : Fin 3), i, j) ≠ (1, r, c) := fun e => h ⟨congrArg (fun t => t.2.1) e, congrArg (fun t => t.2.2) e⟩
        have hrc := congrFun (congrFun (congrArg (fun t : TriC => t.2.1) hc1) r) c; rw [(hsu0_entry _).2.1] at hrc
        simpa [Matrix.single, h] using hkill (hw_ne 1 i j 1 r c hne) hrc
    · ext r c; have hrc := congrFun (congrFun (congrArg (fun t : TriC => t.2.2) hc1) r) c; rw [(hsu0_entry _).2.2] at hrc
      exact hkill (hw_ne 1 i j 2 r c fun e => by cases e) hrc
  have hT_singleC (i j : Fin 3) : Tfun (0, 0, Matrix.single i j 1) = (0, 0, lC i j • Matrix.single i j 1) := by
    have hc1 := hcomm_su3 a₀ b₀ c₀ ha₀ hb₀ hc₀ (0, 0, Matrix.single i j 1)
    have hL : su3CubedTri (su3Diag a₀ ha₀) (su3Diag b₀ hb₀) (su3Diag c₀ hc₀) (0, 0, Matrix.single i j 1) =
        phaseC ((wZ 2 i j : ℝ) / 1000) • (0, 0, Matrix.single i j 1) :=
      Prod.ext (by ext r c; rw [(hsu0_entry _).1]; simp)
        (Prod.ext (by ext r c; rw [(hsu0_entry _).2.1]; simp)
          (by ext r c; rw [(hsu0_entry _).2.2]; by_cases h : i = r ∧ j = c <;> [rcases h with ⟨rfl, rfl⟩; simp [Matrix.single, h]]; simp [Matrix.single]))
    rw [hL, triToAlbert_smul, Matrix.mulVec_smul, albertToTri_smul] at hc1
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext r c; have hrc := congrFun (congrFun (congrArg Prod.fst hc1) r) c; rw [(hsu0_entry _).1] at hrc
      exact hkill (hw_ne 2 i j 0 r c fun e => by cases e) hrc
    · ext r c; have hrc := congrFun (congrFun (congrArg (fun t : TriC => t.2.1) hc1) r) c; rw [(hsu0_entry _).2.1] at hrc
      exact hkill (hw_ne 2 i j 1 r c fun e => by cases e) hrc
    · ext r c; by_cases h : i = r ∧ j = c
      · rcases h with ⟨rfl, rfl⟩; simp [lC, Matrix.single]
      · have hne : ((2 : Fin 3), i, j) ≠ (2, r, c) := fun e => h ⟨congrArg (fun t => t.2.1) e, congrArg (fun t => t.2.2) e⟩
        have hrc := congrFun (congrFun (congrArg (fun t : TriC => t.2.2) hc1) r) c; rw [(hsu0_entry _).2.2] at hrc
        simpa [Matrix.single, h] using hkill (hw_ne 2 i j 2 r c hne) hrc
  have hT_add (M N : TriC) : Tfun (M + N) = Tfun M + Tfun N := by simp [Tfun, triToAlbert_add, Matrix.mulVec_add, albertToTri_add]
  have hT_smul (z : ℂ) (M : TriC) : Tfun (z • M) = z • Tfun M := by simp [Tfun, triToAlbert_smul, Matrix.mulVec_smul, albertToTri_smul]
  have hT_diag (M : TriC) : Tfun M = (Matrix.of fun i j => lA i j * M.1 i j, Matrix.of fun i j => lB i j * M.2.1 i j,
      Matrix.of fun i j => lC i j * M.2.2 i j) := by
    have hsum1 : ∀ (s : Finset (Fin 3)) (f : Fin 3 → TriC), (∑ i ∈ s, f i).1 = ∑ i ∈ s, (f i).1 := fun s f =>
      Finset.induction_on s rfl fun a r ha ih => by simp [Finset.sum_insert ha, ih]
    have hsum2 : ∀ (s : Finset (Fin 3)) (f : Fin 3 → TriC), (∑ i ∈ s, f i).2.1 = ∑ i ∈ s, (f i).2.1 := fun s f =>
      Finset.induction_on s rfl fun a r ha ih => by simp [Finset.sum_insert ha, ih]
    have hsum3 : ∀ (s : Finset (Fin 3)) (f : Fin 3 → TriC), (∑ i ∈ s, f i).2.2 = ∑ i ∈ s, (f i).2.2 := fun s f =>
      Finset.induction_on s rfl fun a r ha ih => by simp [Finset.sum_insert ha, ih]
    have hM_single (A : Mat3C) (r c : Fin 3) : (∑ i : Fin 3, ∑ j : Fin 3, A i j • (Matrix.single i j (1 : ℂ) : Mat3C)) r c = A r c := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single, Matrix.of_apply, smul_eq_mul]
      rw [Finset.sum_eq_single r (fun i _ hi => Finset.sum_eq_zero fun j _ => by simp [hi]) (fun h => absurd (Finset.mem_univ _) h),
        Finset.sum_eq_single c (fun j _ hj => by simp [hj]) (fun h => absurd (Finset.mem_univ _) h)]; simp
    have hM : M = ∑ i : Fin 3, ∑ j : Fin 3, (M.1 i j • (Matrix.single i j 1, 0, 0) +
        M.2.1 i j • (0, Matrix.single i j 1, 0) + M.2.2 i j • (0, 0, Matrix.single i j 1)) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · ext r c; rw [hsum1]; simp_rw [hsum1]; simpa using (hM_single M.1 r c).symm
      · ext r c; rw [hsum2]; simp_rw [hsum2]; simpa using (hM_single M.2.1 r c).symm
      · ext r c; rw [hsum3]; simp_rw [hsum3]; simpa using (hM_single M.2.2 r c).symm
    have hsumT : ∀ (s : Finset (Fin 3)) (f : Fin 3 → TriC), Tfun (∑ i ∈ s, f i) = ∑ i ∈ s, Tfun (f i) := fun s f =>
      Finset.induction_on s (by simpa using hT_smul 0 0) fun a r ha ih => by rw [Finset.sum_insert ha, hT_add, ih, Finset.sum_insert ha]
    conv_lhs => rw [hM, hsumT]
    simp_rw [hsumT, hT_add, hT_smul, hT_singleA, hT_singleB, hT_singleC]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext r c; rw [hsum1]; simp_rw [hsum1]
      simpa [mul_comm, smul_smul] using hM_single (Matrix.of fun i j => lA i j * M.1 i j) r c
    · ext r c; rw [hsum2]; simp_rw [hsum2]
      simpa [mul_comm, smul_smul] using hM_single (Matrix.of fun i j => lB i j * M.2.1 i j) r c
    · ext r c; rw [hsum3]; simp_rw [hsum3]
      simpa [mul_comm, smul_smul] using hM_single (Matrix.of fun i j => lC i j * M.2.2 i j) r c
  have hl_unit (M : TriC) (z : ℂ) (hM : Tfun M = z • M) (hMne : M ≠ 0) : z * star z = 1 := by
    let v : Vec27C := triToAlbert M
    have hv_eq : g.1.1 *ᵥ v = z • v := by
      have h1 := congrArg triToAlbert hM; rwa [triToAlbert_albertToTri, triToAlbert_smul] at h1
    have hv_ne : v ≠ 0 := fun h0 => hMne <| by
      have h1 := congrArg albertToTri h0
      rwa [albertToTri_triToAlbert, show albertToTri 0 = 0 by simpa using albertToTri_smul 0 0] at h1
    have hnorm_ne : (∑ k : Fin 27, star (v k) * v k) ≠ 0 := fun h0 => hv_ne <| funext fun k => by
      have hre : ∑ j : Fin 27, ((v j).re ^ 2 + (v j).im ^ 2) = 0 := by
        have hr := congrArg Complex.re h0
        simpa [Complex.re_sum, Complex.star_def, Complex.mul_conj, Complex.normSq_apply, sq] using hr
      have hk := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)).mp hre k (Finset.mem_univ k)
      exact Complex.ext (by simp; nlinarith) (by simp; nlinarith)
    have hU : (∑ k : Fin 27, star ((g.1.1 *ᵥ v) k) * (g.1.1 *ᵥ v) k) = ∑ k : Fin 27, star (v k) * v k := by
      have h1 : dotProduct (fun k => star ((g.1.1 *ᵥ v) k)) (g.1.1 *ᵥ v) =
          dotProduct (fun k => star (v k)) ((g.1.1ᴴ * g.1.1) *ᵥ v) := by
        rw [Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec]; congr 1; funext j
        simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
          star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      have h2 : g.1.1ᴴ * g.1.1 = 1 := by have h := Matrix.mem_unitaryGroup_iff'.mp g.1.2; rwa [Matrix.star_eq_conjTranspose] at h
      simpa [dotProduct, h2, Matrix.one_mulVec] using h1
    rw [hv_eq] at hU
    have hsm : (∑ k : Fin 27, star ((z • v) k) * (z • v) k) = (z * star z) * ∑ k : Fin 27, star (v k) * v k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; simp only [Pi.smul_apply, smul_eq_mul, star_mul']; ring
    rw [hsm] at hU
    exact mul_right_cancel₀ hnorm_ne (by simpa using hU)
  have hlA_u (i j : Fin 3) : lA i j * star (lA i j) = 1 :=
    hl_unit (Matrix.single i j 1, 0, 0) (lA i j) (by rw [hT_singleA]; exact Prod.ext rfl (Prod.ext (by simp) (by simp)))
      (fun h => by have := congrFun (congrFun (congrArg Prod.fst h) i) j; simp [Matrix.single] at this)
  have hlB_u (i j : Fin 3) : lB i j * star (lB i j) = 1 :=
    hl_unit (0, Matrix.single i j 1, 0) (lB i j) (by rw [hT_singleB]; exact Prod.ext (by simp) (Prod.ext rfl (by simp)))
      (fun h => by have := congrFun (congrFun (congrArg (fun t : TriC => t.2.1) h) i) j; simp [Matrix.single] at this)
  have hlC_u (i j : Fin 3) : lC i j * star (lC i j) = 1 :=
    hl_unit (0, 0, Matrix.single i j 1) (lC i j) (by rw [hT_singleC]; exact Prod.ext (by simp) (Prod.ext (by simp) rfl))
      (fun h => by have := congrFun (congrFun (congrArg (fun t : TriC => t.2.2) h) i) j; simp [Matrix.single] at this)
  have hcub (M : TriC) :
      let N := Tfun M
      N.1.det + N.2.1.det + N.2.2.det - (N.1 * N.2.1 * N.2.2).trace =
        M.1.det + M.2.1.det + M.2.2.det - (M.1 * M.2.1 * M.2.2).trace := by
    have h1 := albertDetC_eq_triCubic (g.1.1 *ᵥ triToAlbert M)
    have h2 := albertDetC_eq_triCubic (triToAlbert M)
    rw [g.2] at h1; rw [albertToTri_triToAlbert] at h2
    exact h1.symm.trans h2
  have hA_perm (j₀ j₁ j₂ : Fin 3) (h01 : j₀ ≠ j₁) (h02 : j₀ ≠ j₂) (h12 : j₁ ≠ j₂) :
      lA 0 j₀ * lA 1 j₁ * lA 2 j₂ = 1 := by
    let P : Mat3C := Matrix.single 0 j₀ 1 + Matrix.single 1 j₁ 1 + Matrix.single 2 j₂ 1
    have h0m : (Matrix.of fun (_ _ : Fin 3) => (0 : ℂ)) = (0 : Mat3C) := rfl
    have hc1 := hcub (P, 0, 0); rw [hT_diag] at hc1
    fin_cases j₀ <;> fin_cases j₁ <;> fin_cases j₂ <;> first
      | exact absurd rfl h01 | exact absurd rfl h02 | exact absurd rfl h12
      | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at *; simp [P, Matrix.det_fin_three, Matrix.single, h0m] at hc1; linear_combination hc1)
  have htr_rel (i j k : Fin 3) : lA i j * lB j k * lC k i = 1 := by
    have hscale (f : Fin 3 → Fin 3 → ℂ) (a b : Fin 3) :
        (Matrix.of fun r c => f r c * (Matrix.single a b (1 : ℂ) : Mat3C) r c) = f a b • Matrix.single a b 1 := by
      ext r c; by_cases h : a = r ∧ b = c
      · rcases h with ⟨rfl, rfl⟩; simp [Matrix.single]
      · simp [Matrix.single, h]
    have hdet0 (a b : Fin 3) : (Matrix.single a b (1 : ℂ) : Mat3C).det = 0 := by
      fin_cases a <;> fin_cases b <;> simp [Matrix.det_fin_three, Matrix.single]
    have htr_prod (x y z : ℂ) :
        ((x • (Matrix.single i j (1 : ℂ) : Mat3C)) * (y • Matrix.single j k 1) * (z • Matrix.single k i 1)).trace = x * y * z := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mat3_single_mul_trace]; ring
    have hc1 := hcub (Matrix.single i j 1, Matrix.single j k 1, Matrix.single k i 1)
    rw [hT_diag] at hc1; dsimp only at hc1
    rw [hscale lA i j, hscale lB j k, hscale lC k i, Matrix.det_smul, Matrix.det_smul, Matrix.det_smul,
      hdet0, hdet0, hdet0, htr_prod] at hc1
    have h1 := htr_prod 1 1 1; simp only [one_smul, one_mul] at h1
    rw [h1] at hc1
    linear_combination -hc1
  have hB_diag : lB 0 0 * lB 1 1 * lB 2 2 = 1 := by
    have h0m : (Matrix.of fun (_ _ : Fin 3) => (0 : ℂ)) = (0 : Mat3C) := rfl
    have hc1 := hcub (0, 1, 0); rw [hT_diag] at hc1
    simpa [Matrix.det_fin_three, Matrix.one_apply, h0m] using hc1
  have hA_fact (i j : Fin 3) : lA i j = lA i 0 * lA 0 j * star (lA 0 0) := by
    have h1 := hA_perm 0 1 2 (by decide) (by decide) (by decide)
    have h2 := hA_perm 1 0 2 (by decide) (by decide) (by decide)
    have h3 := hA_perm 2 1 0 (by decide) (by decide) (by decide)
    have h4 := hA_perm 0 2 1 (by decide) (by decide) (by decide)
    have h5 := hA_perm 1 2 0 (by decide) (by decide) (by decide)
    have h6 := hA_perm 2 0 1 (by decide) (by decide) (by decide)
    have hu00 := hlA_u 0 0; have hu11 := hlA_u 1 1; have hu12 := hlA_u 1 2; have hu21 := hlA_u 2 1; have hu22 := hlA_u 2 2
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · linear_combination -lA 0 0 * hu00
    · linear_combination -lA 0 1 * hu00
    · linear_combination -lA 0 2 * hu00
    · linear_combination -lA 1 0 * hu00
    · have h := mul_right_cancel₀ (left_ne_zero_of_mul_eq_one hu22) (h1.trans h2.symm)
      linear_combination star (lA 0 0) * h - lA 1 1 * hu00
    · have h := mul_right_cancel₀ (left_ne_zero_of_mul_eq_one hu21) (h4.trans h6.symm)
      linear_combination star (lA 0 0) * h - lA 1 2 * hu00
    · linear_combination -lA 2 0 * hu00
    · have h := mul_right_cancel₀ (left_ne_zero_of_mul_eq_one hu12) (by linear_combination h4 - h5 : (lA 0 0 * lA 2 1) * lA 1 2 = (lA 0 1 * lA 2 0) * lA 1 2)
      linear_combination star (lA 0 0) * h - lA 2 1 * hu00
    · have h := mul_right_cancel₀ (left_ne_zero_of_mul_eq_one hu11) (by linear_combination h1 - h3 : (lA 0 0 * lA 2 2) * lA 1 1 = (lA 0 2 * lA 2 0) * lA 1 1)
      linear_combination star (lA 0 0) * h - lA 2 2 * hu00
  let p0 : Fin 3 → ℂ := fun i => lA i 0
  let q0 : Fin 3 → ℂ := fun j => star (lA 0 j) * lA 0 0
  have hp0_u (i : Fin 3) : p0 i * star (p0 i) = 1 := hlA_u i 0
  have hprod_u : (p0 0 * p0 1 * p0 2) * star (p0 0 * p0 1 * p0 2) = 1 := by
    simp only [star_mul']; linear_combination (p0 1 * star (p0 1)) * (p0 2 * star (p0 2)) * hp0_u 0 + (p0 2 * star (p0 2)) * hp0_u 1 + hp0_u 2
  let ω : ℂ := phaseC (-(Complex.arg (p0 0 * p0 1 * p0 2) / 3))
  have hωu : ω * star ω = 1 := phaseC_mul_star _
  have hω3 : ω ^ 3 * (p0 0 * p0 1 * p0 2) = 1 := by
    have h3 : star (ω ^ 3) = p0 0 * p0 1 * p0 2 := by
      rw [star_pow]; simp only [ω, ← phaseC_neg, neg_neg]
      calc phaseC (Complex.arg (p0 0 * p0 1 * p0 2) / 3) ^ 3 =
            phaseC (Complex.arg (p0 0 * p0 1 * p0 2) / 3 + (Complex.arg (p0 0 * p0 1 * p0 2) / 3 + Complex.arg (p0 0 * p0 1 * p0 2) / 3)) := by rw [phaseC_add, phaseC_add]; ring
        _ = phaseC (Complex.arg (p0 0 * p0 1 * p0 2)) := by congr 1; ring
        _ = p0 0 * p0 1 * p0 2 := phaseC_arg_of_unit hprod_u
    rw [← h3, star_pow, ← mul_pow, hωu, one_pow]
  let α : Fin 3 → ℂ := fun i => ω * p0 i
  let β : Fin 3 → ℂ := fun j => ω * q0 j
  let γ : Fin 3 → ℂ := fun k => lC k 0 * α 0
  have hαu (i : Fin 3) : α i * star (α i) = 1 := by simp only [α, star_mul']; linear_combination (p0 i * star (p0 i)) * hωu + hp0_u i
  have hβu (j : Fin 3) : β j * star (β j) = 1 := by
    have hqu : q0 j * star (q0 j) = 1 := by
      simp only [q0, star_mul', star_star]; linear_combination (lA 0 0 * star (lA 0 0)) * hlA_u 0 j + hlA_u 0 0
    simp only [β, star_mul']; linear_combination (q0 j * star (q0 j)) * hωu + hqu
  have hγu (k : Fin 3) : γ k * star (γ k) = 1 := by
    simp only [γ, star_mul']; linear_combination (α 0 * star (α 0)) * hlC_u k 0 + hαu 0
  have hlA_eq (i j : Fin 3) : lA i j = α i * star (β j) := by
    rw [hA_fact i j]; simp only [α, β, p0, q0, star_mul', star_star]
    linear_combination -(lA i 0 * lA 0 j * star (lA 0 0)) * hωu
  have hlB_eq (j k : Fin 3) : lB j k = β j * star (γ k) := by
    have h0 := htr_rel 0 j k; rw [hlA_eq 0 j] at h0
    have h0' : γ k * star (β j) * lB j k = 1 := by simp only [γ]; linear_combination h0
    linear_combination β j * star (γ k) * h0' - lB j k * (γ k * star (γ k)) * hβu j - lB j k * hγu k
  have hlC_eq (k i : Fin 3) : lC k i = γ k * star (α i) := by
    have h0 := htr_rel i 0 k; rw [hlA_eq i 0, hlB_eq 0 k] at h0
    have h0' : α i * star (γ k) * lC k i = 1 := by linear_combination h0 - α i * star (γ k) * lC k i * hβu 0
    linear_combination γ k * star (α i) * h0' - lC k i * (γ k * star (γ k)) * hαu i - lC k i * hγu k
  have hα_prod : α 0 * α 1 * α 2 = 1 := by simp only [α]; linear_combination hω3
  have hβ_prod : β 0 * β 1 * β 2 = 1 := by
    have h1 := hA_perm 0 1 2 (by decide) (by decide) (by decide)
    rw [hlA_eq 0 0, hlA_eq 1 1, hlA_eq 2 2] at h1
    have hst : star (β 0 * β 1 * β 2) = 1 := by
      simp only [star_mul']; linear_combination h1 - star (β 0) * star (β 1) * star (β 2) * hα_prod
    simpa using congrArg star hst
  have hγ_prod : γ 0 * γ 1 * γ 2 = 1 := by
    rw [hlB_eq 0 0, hlB_eq 1 1, hlB_eq 2 2] at hB_diag
    have hst : star (γ 0 * γ 1 * γ 2) = 1 := by
      simp only [star_mul']; linear_combination hB_diag - star (γ 0) * star (γ 1) * star (γ 2) * hβ_prod
    simpa using congrArg star hst
  have hmk_ang (u : Fin 3 → ℂ) (hu : ∀ i, u i * star (u i) = 1) (hp : u 0 * u 1 * u 2 = 1) :
      ∃ a : Fin 3 → ℝ, ∃ ha : a 0 + a 1 + a 2 = 0, ∀ i, phaseC (a i) = u i := by
    let a : Fin 3 → ℝ := ![Complex.arg (u 0), Complex.arg (u 1), -(Complex.arg (u 0) + Complex.arg (u 1))]
    refine ⟨a, by simp [a], fun i => ?_⟩
    fin_cases i
    · exact phaseC_arg_of_unit (hu 0)
    · exact phaseC_arg_of_unit (hu 1)
    · change phaseC (-(Complex.arg (u 0) + Complex.arg (u 1))) = u 2
      rw [phaseC_neg, phaseC_add, phaseC_arg_of_unit (hu 0), phaseC_arg_of_unit (hu 1)]
      have hst : u 2 = star (u 0 * u 1) := by
        simp only [star_mul']; linear_combination -u 2 * (u 0 * star (u 0)) * hu 1 - u 2 * hu 0 + star (u 0) * star (u 1) * hp
      exact hst.symm
  obtain ⟨a, ha, hαa⟩ := hmk_ang α hαu hα_prod
  obtain ⟨b, hb, hβb⟩ := hmk_ang β hβu hβ_prod
  obtain ⟨c, hc, hγc⟩ := hmk_ang γ hγu hγ_prod
  obtain ⟨φ, hφ⟩ := su3CubedToE6_eq_e6TorusAngle a b c ha hb hc
  refine ⟨φ, Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => ?_⟩
  rw [← hφ]
  have hinj (X Y : Vec27C) (h : albertToTri X = albertToTri Y) : X = Y := by
    rw [← triToAlbert_albertToTri X, ← triToAlbert_albertToTri Y, h]
  refine hinj _ _ ?_
  have hL : albertToTri (g.1.1 *ᵥ Pi.single j 1) = Tfun (albertToTri (Pi.single j 1)) := by simp [Tfun, triToAlbert_albertToTri]
  rw [hL, hT_diag]
  change _ = albertToTri (triEndMat (su3CubedTri _ _ _) *ᵥ Pi.single j 1)
  rw [triEndMat_mulVec _ (su3CubedTri_add _ _ _) (su3CubedTri_smul _ _ _), albertToTri_triToAlbert]
  refine Prod.ext (by ext r t; simp [su3CubedTri, su3Diag, hlA_eq, hαa, hβb]; ring)
    (Prod.ext (by ext r t; simp [su3CubedTri, su3Diag, hlB_eq, hβb, hγc]; ring)
      (by ext r t; simp [su3CubedTri, su3Diag, hlC_eq, hγc, hαa]; ring))

/-- **Self-Centralizing Maximal Torus `T⁷ ⊂ CompactE7`:** any `h : CompactE7` commuting with
every element of `e7TorusAngle` lies in `Set.range e7TorusAngle`. -/
theorem e7_centralizer_torus_eq_range (h : CompactE7)
    (hcomm : ∀ ψ : Fin 7 → ℝ, h * e7TorusAngle ψ = e7TorusAngle ψ * h) :
    ∃ ψ : Fin 7 → ℝ, h = e7TorusAngle ψ := by
  have he6_zero : e6TorusAngle 0 = 1 := by
    rw [e6TorusAngle_eq_e6TorusV, show e6AngleToV 0 = 0 from funext fun k => by fin_cases k <;> simp [e6AngleToV], e6TorusV_eq_su3Cubed]
    let t0 : CompactE6 := su3CubedToE6 (su3Diag (e6TriA 0) (e6TriA_sum 0), su3Diag (e6TriB 0) (e6TriB_sum 0), su3Diag (e6TriC 0) (e6TriC_sum 0))
    refine Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => ?_
    have htri : albertToTri (t0.1.1 *ᵥ Pi.single j 1) = albertToTri ((1 : Mat27C) *ᵥ Pi.single j 1) := by
      change albertToTri (triEndMat (su3CubedTri _ _ _) *ᵥ Pi.single j 1) = _
      rw [triEndMat_mulVec _ (su3CubedTri_add _ _ _) (su3CubedTri_smul _ _ _), albertToTri_triToAlbert, Matrix.one_mulVec]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (ext r t; fin_cases r <;> fin_cases t <;> simp [su3CubedTri, su3Diag, e6TriA, e6TriB, e6TriC, phaseC_zero])
    change t0.1.1 *ᵥ Pi.single j 1 = (1 : Mat27C) *ᵥ Pi.single j 1
    rw [← triToAlbert_albertToTri (t0.1.1 *ᵥ Pi.single j 1), htri, triToAlbert_albertToTri]
  have hu1_eq : u1ToE7 (Real.pi / 4) = e7TorusAngle ![-(2 * (Real.pi / 4)), -(3 * (Real.pi / 4)),
      -(4 * (Real.pi / 4)), -(6 * (Real.pi / 4)), -(5 * (Real.pi / 4)), -(4 * (Real.pi / 4)), -(3 * (Real.pi / 4))] := by
    rw [e7TorusAngle_eq_u1_e6]
    have hU : e7AngleToU1 ![-(2 * (Real.pi / 4)), -(3 * (Real.pi / 4)), -(4 * (Real.pi / 4)),
        -(6 * (Real.pi / 4)), -(5 * (Real.pi / 4)), -(4 * (Real.pi / 4)), -(3 * (Real.pi / 4))] = Real.pi / 4 := by
      simp [e7AngleToU1]; ring
    have h6 : e7AngleToE6 ![-(2 * (Real.pi / 4)), -(3 * (Real.pi / 4)), -(4 * (Real.pi / 4)),
        -(6 * (Real.pi / 4)), -(5 * (Real.pi / 4)), -(4 * (Real.pi / 4)), -(3 * (Real.pi / 4))] = 0 := funext fun k => by
      fin_cases k <;> (simp [e7AngleToE6, e7AngleToU1]; ring)
    rw [hU, h6, he6_zero, map_one, mul_one]
  have hmem : h ∈ E7E6U1Centralizer := by change h * u1ToE7 (Real.pi / 4) = u1ToE7 (Real.pi / 4) * h; rw [hu1_eq]; exact hcomm _
  rw [e7E6U1Centralizer_eq_range] at hmem
  obtain ⟨⟨g, z⟩, hgz⟩ := hmem
  let s : ℝ := Complex.arg z.1
  have hz_eq : u1UnitaryToE7 z = u1ToE7 s := by
    rw [← u1UnitaryToE7_phase s]; congr 1; apply Subtype.ext
    change z.1 = phaseC (Complex.arg z.1)
    exact (phaseC_arg_of_unit (by simpa [mul_comm] using z.2.2)).symm
  have hh_eq : h = u1ToE7 s * e6ToE7 g := by rw [← hgz]; change e6ToE7 g * u1UnitaryToE7 z = _; rw [hz_eq, u1ToE7_comm_e6ToE7]
  have hu1_zero : u1ToE7 0 = 1 := by
    rw [← u1UnitaryToE7_phase 0]; exact Subtype.ext <| Subtype.ext <| by change u1UnitaryMat _ = 1; simp [u1UnitaryMat, u1PhaseUnitary, phaseC_zero, blockFreud56_one]
  have hg_comm : ∀ φ : Fin 6 → ℝ, g * e6TorusAngle φ = e6TorusAngle φ * g := fun φ => by
    let ψ : Fin 7 → ℝ := ![φ 0, φ 1, φ 2, φ 3, φ 4, φ 5, 0]
    have hψU : e7AngleToU1 ψ = 0 := by simp [ψ, e7AngleToU1]
    have hψ6 : e7AngleToE6 ψ = φ := funext fun k => by fin_cases k <;> simp [ψ, e7AngleToE6, e7AngleToU1]
    have ht : e7TorusAngle ψ = e6ToE7 (e6TorusAngle φ) := by rw [e7TorusAngle_eq_u1_e6, hψU, hψ6, hu1_zero, one_mul]
    have hc1 := hcomm ψ
    rw [hh_eq, ht, mul_assoc, ← mul_assoc (e6ToE7 (e6TorusAngle φ)), ← u1ToE7_comm_e6ToE7, mul_assoc] at hc1
    have hc2 := mul_left_cancel hc1
    rw [← map_mul, ← map_mul] at hc2
    exact Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by
      have h27 := congrArg (fun x : CompactE7 => (toFreud56 (x.1.1 *ᵥ ofFreud56 (0, Pi.single j 1, 0, 0))).2.1) hc2
      simpa [e6ToE7, toFreud56_blockFreud56_mulVec, toFreud56_ofFreud56] using h27
  obtain ⟨φ, rfl⟩ := e6_centralizer_torus_eq_range g hg_comm
  let ψ : Fin 7 → ℝ := ![φ 0 - 2 * s, φ 1 - 3 * s, φ 2 - 4 * s, φ 3 - 6 * s, φ 4 - 5 * s, φ 5 - 4 * s, -3 * s]
  refine ⟨ψ, ?_⟩
  rw [hh_eq, e7TorusAngle_eq_u1_e6]
  have hU : e7AngleToU1 ψ = s := by simp [ψ, e7AngleToU1]; ring
  have h6 : e7AngleToE6 ψ = φ := funext fun k => by fin_cases k <;> (simp [ψ, e7AngleToE6, e7AngleToU1]; ring)
  rw [hU, h6]

end
end EverythingIsALie.CompactLie.E7Haar
