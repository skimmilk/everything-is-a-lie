/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.F4.Spin9DoubleCover
import EverythingIsALie.CompactLie.F4.WeylAndSpin9
import EverythingIsALie.CompactLie.Classical.SOOddConjugacy

/-!
# Maximal-Torus Conjugacy in `Spin(9) = f4StabE0`, Path-Connectedness of `F₄`, and Master Summary

Builds on `CompactF4Spin9DoubleCover`, `CompactF4WeylAndSpin9`, and `CompactSOOddConjugacy` to prove:
1. `f4TorusSO8_two_pi : f4TorusSO8 ![2π, 0, 0, 0] = f4Sigma1` and cyclic shift intertwining between
   `soOddTorus 4 ψ` and `j2ToSO9 ⟨f4TorusSO8 ψ, _⟩`, yielding **maximal-torus conjugacy inside
   `f4StabE0`** (`f4StabE0_exists_conj_torus`).
2. **Path-connectedness** of `f4StabE0` (`f4StabE0_isPathConnected`) and of `CompactF4`
   (`compactF4_isPathConnected`).
3. Non-trivial concrete sanity checks (explicit diagonalization of an imaginary-octonion Jordan
   element `nonDiagAlbertSample`, explicit `cayleyPlaneOffDiag` transitivity, and conjugacy of the
   non-torus element `f4RealGivens12 (π / 4)` into `f4TorusSO8`) and the combined master summary
   theorem `compact_f4_freudenthal_spectral_and_spin9_master`.
-/

namespace EverythingIsALie.CompactLie.F4Weyl
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group EverythingIsALie.CompactLie.F4Group
noncomputable section

/-! ### 1. Maximal-Torus Conjugacy in `f4StabE0` (`Spin(9)`) -/

lemma f4TorusSO8_two_pi : f4TorusSO8 ![2 * Real.pi, 0, 0, 0] = f4Sigma1 := by
  refine Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => albert_ext ?_
  have hr1 : rot8Mat (f4Ang1 (f4SO8ToTorus ![2 * Real.pi, 0, 0, 0])) = 1 :=
    Matrix.ext_of_mulVec_single fun k => toC4_injective <| by
      rw [toC4_rot8Mat_mulVec, Matrix.one_mulVec]; funext m; fin_cases m <;>
        simp [f4Ang1, f4SO8ToTorus, Complex.exp_mul_I]
  have hr2 : rot8Mat (f4Ang2 (f4SO8ToTorus ![2 * Real.pi, 0, 0, 0])) = -1 :=
    Matrix.ext_of_mulVec_single fun k => toC4_injective <| by
      rw [toC4_rot8Mat_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec]
      funext m; fin_cases m <;> (apply Complex.ext <;> simp [f4Ang2, f4SO8ToTorus, toC4])
  have hr3 : rot8Mat (f4Ang3 (f4SO8ToTorus ![2 * Real.pi, 0, 0, 0])) = -1 :=
    Matrix.ext_of_mulVec_single fun k => toC4_injective <| by
      rw [toC4_rot8Mat_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec]
      funext m; fin_cases m <;> (apply Complex.ext <;> simp [f4Ang3, f4SO8ToTorus, toC4])
  change toAlbert (blockAlbertMat 1 _ _ _ *ᵥ Pi.single j 1) = _
  rw [hr1, hr2, hr3, toAlbert_blockAlbertMat_mulVec, f4Sigma1_act]; simp [Matrix.neg_mulVec]

private def shift9Perm : Equiv.Perm (Fin 9) :=
  ⟨![1, 2, 3, 4, 5, 6, 7, 8, 0], ![8, 0, 1, 2, 3, 4, 5, 6, 7], by decide, by decide⟩

private def shift9SO : CompactSO 9 :=
  ⟨⟨Matrix.of fun i j : Fin 9 => if i = shift9Perm j then (1 : ℝ) else 0, by
      rw [Matrix.mem_orthogonalGroup_iff]; ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single (shift9Perm.symm i) (fun k _ hk => by simp [show i ≠ shift9Perm k from fun h => hk (by rw [h, shift9Perm.symm_apply_apply])]) (fun h => (h (Finset.mem_univ _)).elim)]
      by_cases hij : i = j <;> simp [hij, Ne.symm]⟩,
   by change (Matrix.of fun i j : Fin 9 => if i = shift9Perm j then (1 : ℝ) else 0).det = 1
      have hpeq : (Matrix.of fun i j : Fin 9 => if i = shift9Perm j then (1 : ℝ) else 0) =
          (1 : Matrix (Fin 9) (Fin 9) ℝ).submatrix shift9Perm.symm id := by
        ext i j
        simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply, Equiv.symm_apply_eq]
      rw [hpeq, Matrix.det_permute, Matrix.det_one, mul_one]
      have hs : Equiv.Perm.sign shift9Perm.symm = 1 := by decide
      simp [hs]⟩

private lemma shift9SO_conj_soOddTorus (ψ : Fin 4 → ℝ) :
    shift9SO * soOddTorus 4 ψ * shift9SO⁻¹ = j2ToSO9 ⟨f4TorusSO8 ψ, f4TorusSO8_mem_stabE0 ψ⟩ := by
  refine Subtype.ext <| Subtype.ext <| ?_
  have hblk : (j2ToO9 ⟨f4TorusSO8 ψ, f4TorusSO8_mem_stabE0 ψ⟩).1 =
      Matrix.of fun i j : Fin 9 => Fin.cases (Fin.cases (1 : ℝ) (fun _ => 0) j) (fun a => Fin.cases 0 (fun b => rot8Mat ψ a b) j) i := by
    have ha1 : f4Ang1 (f4SO8ToTorus ψ) = ψ := funext fun k => by fin_cases k <;> (simp [f4Ang1, f4SO8ToTorus]; try ring)
    exact j2ToO9_blockAlbert (g := ⟨f4TorusSO8 ψ, f4TorusSO8_mem_stabE0 ψ⟩) (by
      change blockAlbertMat 1 (rot8Mat (f4Ang1 (f4SO8ToTorus ψ))) _ _ = _; rw [ha1])
  change shift9SO.1.1 * (soOddTorus 4 ψ).1.1 * (shift9SO.1⁻¹).1 = (j2ToO9 ⟨f4TorusSO8 ψ, f4TorusSO8_mem_stabE0 ψ⟩).1
  rw [orth_inv_val, hblk]
  have hrot (a b : Fin 8) : (soEvenTorus 4 ψ).1.1 a b = rot8Mat ψ a b := by
    fin_cases a <;> fin_cases b <;>
      simp [soEvenTorus_apply, rot2SO, rot8Mat, ofC4, toC4, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  ext i j
  have hmul : (shift9SO.1.1 * (soOddTorus 4 ψ).1.1 * shift9SO.1.1ᵀ) i j = (soOddTorus 4 ψ).1.1 (shift9Perm.symm i) (shift9Perm.symm j) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, shift9SO, Matrix.of_apply]
    rw [Finset.sum_eq_single (shift9Perm.symm j) (fun k _ hk => by simp [show j ≠ shift9Perm k from fun h => hk (by rw [h, shift9Perm.symm_apply_apply])]) (fun h => (h (Finset.mem_univ _)).elim)]
    simp only [Equiv.apply_symm_apply, ↓reduceIte, mul_one]
    rw [Finset.sum_eq_single (shift9Perm.symm i) (fun k _ hk => by simp [show i ≠ shift9Perm k from fun h => hk (by rw [h, shift9Perm.symm_apply_apply])]) (fun h => (h (Finset.mem_univ _)).elim)]
    simp
  rw [hmul, soOddTorus_apply]
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
  · simp [shift9Perm]
  · have hb : (shift9Perm.symm b.succ).1 = b.1 := by fin_cases b <;> decide
    have h0 : (shift9Perm.symm 0).1 = 8 := by decide
    simp only [h0, hb, show ¬(8 < 2 * 4) by omega, ↓reduceDIte, show b.1 ≠ 2 * 4 by omega, ↓reduceIte, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
  · have ha : (shift9Perm.symm a.succ).1 = a.1 := by fin_cases a <;> decide
    have h0 : (shift9Perm.symm 0).1 = 8 := by decide
    simp only [h0, ha, show a.1 < 2 * 4 by omega, show ¬(8 < 2 * 4) by omega, ↓reduceDIte, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
  · have ha : (shift9Perm.symm a.succ).1 = a.1 := by fin_cases a <;> decide
    have hb : (shift9Perm.symm b.succ).1 = b.1 := by fin_cases b <;> decide
    simp only [Matrix.of_apply, Fin.cases_succ, ha, hb, a.2, b.2, ↓reduceDIte]
    exact hrot a b

/-- **Maximal-Torus Conjugacy in `f4StabE0` (`Spin(9)`):** every `g ∈ f4StabE0` is conjugate inside
`f4StabE0` to `f4TorusSO8 ψ` for some `ψ : Fin 4 → ℝ`. -/
theorem f4StabE0_exists_conj_torus (g : f4StabE0) :
    ∃ (h : f4StabE0) (ψ : Fin 4 → ℝ), h * g * h⁻¹ = ⟨f4TorusSO8 ψ, f4TorusSO8_mem_stabE0 ψ⟩ := by
  obtain ⟨Q, ψ, hQ⟩ := soOdd_exists_conj_torus 4 (j2ToSO9 g)
  obtain ⟨h, hh⟩ := j2ToSO9_surjective (shift9SO * Q)
  let t : f4StabE0 := ⟨f4TorusSO8 ψ, f4TorusSO8_mem_stabE0 ψ⟩
  have hsame : j2ToSO9 (h * g * h⁻¹) = j2ToSO9 t := by
    rw [map_mul, map_mul, map_inv, hh]
    calc (shift9SO * Q) * j2ToSO9 g * (shift9SO * Q)⁻¹
        = shift9SO * (Q * j2ToSO9 g * Q⁻¹) * shift9SO⁻¹ := by group
      _ = shift9SO * soOddTorus 4 ψ * shift9SO⁻¹ := by rw [hQ]
      _ = j2ToSO9 t := shift9SO_conj_soOddTorus ψ
  have hker : (h * g * h⁻¹) * t⁻¹ ∈ j2ToO9.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, show j2ToO9 (h * g * h⁻¹) = j2ToO9 t from congrArg Subtype.val hsame, mul_inv_cancel]
  have hmem : (h * g * h⁻¹) * t⁻¹ ∈ ({1, f4Sigma1Stab} : Set f4StabE0) := by rw [← j2ToO9_ker_eq]; exact hker
  rcases hmem with h1 | h2
  · exact ⟨h, ψ, eq_of_mul_inv_eq_one h1⟩
  · refine ⟨h, ![2 * Real.pi, 0, 0, 0] + ψ, Subtype.ext ?_⟩
    have heq := eq_mul_of_mul_inv_eq h2
    rw [heq]; change f4Sigma1 * f4TorusSO8 ψ = f4TorusSO8 (![2 * Real.pi, 0, 0, 0] + ψ)
    rw [← f4TorusSO8_two_pi, ← f4TorusSO8_add]

/-! ### 2. Path-Connectedness of `f4StabE0` (`Spin(9)`) and `CompactF4` (`F₄`) -/

private lemma continuous_f4TorusSO8_stab :
    Continuous (fun ψ : Fin 4 → ℝ => (⟨f4TorusSO8 ψ, f4TorusSO8_mem_stabE0 ψ⟩ : f4StabE0)) := by
  have hrot (f : (Fin 4 → ℝ) → Fin 4 → ℝ) (hf : ∀ k, Continuous (fun ψ => f ψ k)) (i j : Fin 8) :
      Continuous (fun ψ => rot8Mat (f ψ) i j) := by
    fin_cases i <;> fin_cases j <;>
      simp [rot8Mat, ofC4, toC4, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;>
      first | exact continuous_const | exact Real.continuous_cos.comp (hf _) | exact Real.continuous_sin.comp (hf _) | exact (Real.continuous_sin.comp (hf _)).neg
  have hf1 (k : Fin 4) : Continuous (fun ψ : Fin 4 → ℝ => f4Ang1 (f4SO8ToTorus ψ) k) := by
    fin_cases k <;> (simp only [f4Ang1, f4SO8ToTorus, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; fun_prop)
  have hf2 (k : Fin 4) : Continuous (fun ψ : Fin 4 → ℝ => f4Ang2 (f4SO8ToTorus ψ) k) := by
    fin_cases k <;> (simp only [f4Ang2, f4SO8ToTorus, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; fun_prop)
  have hf3 (k : Fin 4) : Continuous (fun ψ : Fin 4 → ℝ => f4Ang3 (f4SO8ToTorus ψ) k) := by
    fin_cases k <;> (simp only [f4Ang3, f4SO8ToTorus, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; fun_prop)
  refine continuous_induced_rng.mpr <| continuous_induced_rng.mpr <| continuous_induced_rng.mpr <|
    continuous_pi fun i => continuous_pi fun j => ?_
  change Continuous (fun ψ : Fin 4 → ℝ => blockAlbertMat 1 (rot8Mat (f4Ang1 (f4SO8ToTorus ψ)))
    (rot8Mat (f4Ang2 (f4SO8ToTorus ψ))) (rot8Mat (f4Ang3 (f4SO8ToTorus ψ))) i j)
  simp only [blockAlbertMat, Matrix.reindex_apply, Matrix.submatrix_apply]
  cases albertEquiv.symm i with
  | inl _ => cases albertEquiv.symm j with | inl _ => exact continuous_const | inr _ => exact continuous_const
  | inr ri => cases albertEquiv.symm j with
    | inl _ => exact continuous_const
    | inr rj => cases ri with
      | inl a => cases rj with | inl b => exact hrot _ hf1 a b | inr _ => exact continuous_const
      | inr ri2 => cases rj with
        | inl _ => exact continuous_const
        | inr rj2 => cases ri2 with
          | inl a => cases rj2 with | inl b => exact hrot _ hf2 a b | inr _ => exact continuous_const
          | inr a => cases rj2 with | inl _ => exact continuous_const | inr b => exact hrot _ hf3 a b

/-- **Path-connectedness of `f4StabE0` (`Spin(9)`).** -/
theorem f4StabE0_isPathConnected : PathConnectedSpace f4StabE0 := by
  have hj1 (g : f4StabE0) : Joined (1 : f4StabE0) g := by
    obtain ⟨h, ψ, hconj⟩ := f4StabE0_exists_conj_torus g
    refine ⟨{ toFun := fun t => h⁻¹ * ⟨f4TorusSO8 ((t : ℝ) • ψ), f4TorusSO8_mem_stabE0 _⟩ * h
              continuous_toFun := by
                have hc : Continuous (fun t : unitInterval => (⟨f4TorusSO8 ((t : ℝ) • ψ), f4TorusSO8_mem_stabE0 _⟩ : f4StabE0)) :=
                  continuous_f4TorusSO8_stab.comp (continuous_pi fun k => continuous_subtype_val.mul continuous_const)
                exact (continuous_const.mul hc).mul continuous_const
              source' := by
                have h0 : (⟨f4TorusSO8 0, f4TorusSO8_mem_stabE0 0⟩ : f4StabE0) = 1 :=
                  Subtype.ext f4TorusSO8_zero
                simp [h0]
              target' := by simp [← hconj]; group }⟩
  exact ⟨⟨1⟩, fun x y => (hj1 x).symm.trans (hj1 y)⟩

/-- **Path-connectedness of `CompactF4` (`F₄`).** -/
theorem compactF4_isPathConnected : PathConnectedSpace CompactF4 := by
  have hjStab (k : f4StabE0) : Joined (1 : CompactF4) k.1 :=
    (f4StabE0_isPathConnected.joined (1 : f4StabE0) k).map continuous_subtype_val
  have hjConjGiv (c : CompactF4) (θ : ℝ) : Joined (1 : CompactF4) (c * (f4RealGivens12 θ).1 * c⁻¹) :=
    ⟨{ toFun := fun t => c * (f4RealGivens12 ((t : ℝ) * θ)).1 * c⁻¹
       continuous_toFun := (continuous_const.mul (continuous_subtype_val.comp (continuous_f4RealGivens12.comp (continuous_subtype_val.mul continuous_const)))).mul continuous_const
       source' := by simp [f4RealGivens12_zero]
       target' := by simp }⟩
  have hjMul {a b : CompactF4} (ha : Joined (1 : CompactF4) a) (hb : Joined (1 : CompactF4) b) : Joined (1 : CompactF4) (a * b) := by
    obtain ⟨pa⟩ := ha; obtain ⟨pb⟩ := hb
    exact ⟨{ toFun := fun t => pa t * pb t, continuous_toFun := pa.continuous.mul pb.continuous,
             source' := by simp, target' := by simp }⟩
  have hzero_u1 (Y : Vec27R) : ∃ k : f4StabE0, (toAlbert (k.1.1.1 *ᵥ Y)).2.1 = 0 ∧
      ((toAlbert Y).2.2.1 = 0 ∧ (toAlbert Y).2.2.2 = 0 → (toAlbert (k.1.1.1 *ᵥ Y)).2.2.1 = 0 ∧ (toAlbert (k.1.1.1 *ᵥ Y)).2.2.2 = 0) := by
    by_cases hu : (toAlbert Y).2.1 = 0
    · exact ⟨1, by simpa using hu, fun h => by simpa using h⟩
    · set u₁ := (toAlbert Y).2.1
      have hpos : 0 < dotProduct u₁ u₁ := by
        obtain ⟨i, hi⟩ : ∃ i : Fin 8, u₁ i ≠ 0 := by by_contra hall; push Not at hall; exact hu (funext hall)
        exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
      let r : ℝ := Real.sqrt (dotProduct u₁ u₁); have hr : 0 < r := Real.sqrt_pos.mpr hpos
      let w : OctR := r⁻¹ • octConjR u₁
      have hw : dotProduct w w = 1 := by
        simp only [w, smul_dotProduct, dotProduct_smul, dot_octConjR, smul_eq_mul]
        rw [show r⁻¹ * (r⁻¹ * dotProduct u₁ u₁) = dotProduct u₁ u₁ / r ^ 2 by ring, Real.sq_sqrt (le_of_lt hpos), div_self (ne_of_gt hpos)]
      let Z := (spin8Left w hw).1.1.1 *ᵥ Y
      have hZu1 : (toAlbert Z).2.1 = r • octOne := by
        rw [show Z = _ from rfl, toAlbert_spin8Left]; change octMulR (r⁻¹ • octConjR u₁) u₁ = r • octOne
        rw [octMulR_smul_left, octMulR_conj_self, smul_smul]; congr 1
        rw [show r⁻¹ * dotProduct u₁ u₁ = dotProduct u₁ u₁ / r by ring, ← Real.sq_sqrt (le_of_lt hpos), sq, mul_div_cancel_right₀ _ (ne_of_gt hr)]
      let v₀ : ℝ := ((toAlbert Z).1 1 - (toAlbert Z).1 2) / Real.sqrt 2
      have hD2 : 0 < v₀ ^ 2 + r ^ 2 := by positivity
      let D : ℝ := Real.sqrt (v₀ ^ 2 + r ^ 2); have hD : 0 < D := Real.sqrt_pos.mpr hD2
      have hDsq : D ^ 2 = v₀ ^ 2 + r ^ 2 := Real.sq_sqrt (le_of_lt hD2)
      have hv_bd : -1 ≤ v₀ / D ∧ v₀ / D ≤ 1 := abs_le.mp (by
        have : (v₀ / D) ^ 2 ≤ 1 := by rw [div_pow, div_le_one (pow_pos hD 2), hDsq]; linarith [sq_nonneg r]
        nlinarith [sq_abs (v₀ / D)])
      let θ : ℝ := -(Real.arccos (v₀ / D)) / 2
      have hcos : Real.cos (2 * θ) = v₀ / D := by rw [show 2 * θ = -Real.arccos (v₀ / D) by ring, Real.cos_neg]; exact Real.cos_arccos hv_bd.1 hv_bd.2
      have hsin : Real.sin (2 * θ) = -(r / D) := by
        rw [show 2 * θ = -Real.arccos (v₀ / D) by ring, Real.sin_neg, Real.sin_arccos]
        congr 1; rw [show 1 - (v₀ / D) ^ 2 = (r / D) ^ 2 by field_simp [ne_of_gt hD]; linarith [hDsq], Real.sqrt_sq (le_of_lt (div_pos hr hD))]
      refine ⟨f4RealGivens12 θ * spin8Left w hw, ?_, fun ⟨h2, h3⟩ => ?_⟩
      · change (toAlbert (((f4RealGivens12 θ).1.1.1 * (spin8Left w hw).1.1.1) *ᵥ Y)).2.1 = 0
        rw [← Matrix.mulVec_mulVec, show (spin8Left w hw).1.1.1 *ᵥ Y = Z from rfl, f4RealGivens12_act]
        simp only [f4RealGivens12Act, toAlbert_ofAlbert, hZu1, octConjR_smul, octConjR_one, Pi.smul_apply, smul_eq_mul]
        have h10 : octOne 0 = 1 := rfl
        have hc2 : Real.cos θ ^ 2 - Real.sin θ ^ 2 = v₀ / D := by
          have := Real.cos_two_mul θ; rw [hcos] at this; linear_combination -(Real.cos_sq_add_sin_sq θ) - this
        have hs2 : 2 * Real.cos θ * Real.sin θ = -(r / D) := by rw [Real.sin_two_mul] at hsin; linarith
        have hv0 : v₀ * Real.sqrt 2 = (toAlbert Z).1 1 - (toAlbert Z).1 2 := div_mul_cancel₀ _ (by positivity)
        ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have hcoeff : (Real.cos θ ^ 2 - Real.sin θ ^ 2) * r + Real.cos θ * Real.sin θ * Real.sqrt 2 * ((toAlbert Z).1 1 - (toAlbert Z).1 2) = 0 := by
          rw [hc2, ← hv0]; have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
          have h1 : Real.cos θ * Real.sin θ * Real.sqrt 2 * (v₀ * Real.sqrt 2) = (2 * Real.cos θ * Real.sin θ) * v₀ := by
            linear_combination Real.cos θ * Real.sin θ * v₀ * hr2
          rw [h1, hs2]; field_simp [ne_of_gt hD]; ring
        linear_combination hcoeff * octOne i + 0 * h10
      · change (toAlbert (((f4RealGivens12 θ).1.1.1 * (spin8Left w hw).1.1.1) *ᵥ Y)).2.2.1 = 0 ∧
            (toAlbert (((f4RealGivens12 θ).1.1.1 * (spin8Left w hw).1.1.1) *ᵥ Y)).2.2.2 = 0
        rw [← Matrix.mulVec_mulVec, show (spin8Left w hw).1.1.1 *ᵥ Y = Z from rfl, f4RealGivens12_act]
        have hZ2 : (toAlbert Z).2.2.1 = 0 := by simp [Z, toAlbert_spin8Left, h2]
        have hZ3 : (toAlbert Z).2.2.2 = 0 := by simp [Z, toAlbert_spin8Left, h3]
        simp [f4RealGivens12Act, hZ2, hZ3]
  have hG01 : ∀ Y : Vec27R, let g01 := s3ToF4 (Equiv.swap 0 2) * (f4RealGivens12 (Real.pi / 2)).1 * (s3ToF4 (Equiv.swap 0 2))⁻¹
      toAlbert (g01.1.1 *ᵥ Y) = (![(toAlbert Y).1 1, (toAlbert Y).1 0, (toAlbert Y).1 2],
        octConjR (-(toAlbert Y).2.2.1), octConjR (toAlbert Y).2.1, octConjR (-(toAlbert Y).2.2.2)) := fun Y => by
    dsimp only; rw [show (s3ToF4 (Equiv.swap (0 : Fin 3) 2))⁻¹ = s3ToF4 (Equiv.swap 0 2) by rw [← map_inv, show (Equiv.swap (0 : Fin 3) 2)⁻¹ = Equiv.swap 0 2 by decide]]
    change toAlbert (((s3ToF4 (Equiv.swap 0 2)).1.1 * (f4RealGivens12 (Real.pi / 2)).1.1.1 * (s3ToF4 (Equiv.swap 0 2)).1.1) *ᵥ Y) = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, toAlbert_s3ToF4_eq, f4RealGivens12_act]
    simp only [f4RealGivens12Act, toAlbert_ofAlbert, Real.cos_pi_div_two, Real.sin_pi_div_two, toAlbert_s3ToF4_eq]
    have hsw : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) = -1 ∧ (Equiv.swap (0 : Fin 3) 2).symm 0 = 2 ∧
        (Equiv.swap (0 : Fin 3) 2).symm 1 = 1 ∧ (Equiv.swap (0 : Fin 3) 2).symm 2 = 0 := by decide
    have hcneg (x : OctR) : octConjR (-x) = -octConjR x := by rw [← neg_one_smul ℝ, octConjR_smul, neg_one_smul]
    simp only [hsw.1, show (-1 : ℤˣ) ≠ 1 by decide, ↓reduceIte, hsw.2.1, hsw.2.2.1, hsw.2.2.2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, octConjR_conj, hcneg]
    refine Prod.ext (funext fun k => by fin_cases k <;> simp [show (Equiv.swap (0 : Fin 3) 2) 0 = 2 by decide, show (Equiv.swap (0 : Fin 3) 2) 1 = 1 by decide, show (Equiv.swap (0 : Fin 3) 2) 2 = 0 by decide])
      (Prod.ext (by simp [hcneg]) (Prod.ext (by simp) (by simp [hcneg])))
  have hG02 : ∀ Y : Vec27R, let g02 := s3ToF4 (Equiv.swap 0 1) * (f4RealGivens12 (Real.pi / 2)).1 * (s3ToF4 (Equiv.swap 0 1))⁻¹
      toAlbert (g02.1.1 *ᵥ Y) = (![(toAlbert Y).1 2, (toAlbert Y).1 1, (toAlbert Y).1 0],
        octConjR (toAlbert Y).2.2.2, octConjR (-(toAlbert Y).2.2.1), octConjR (-(toAlbert Y).2.1)) := fun Y => by
    dsimp only; rw [show (s3ToF4 (Equiv.swap (0 : Fin 3) 1))⁻¹ = s3ToF4 (Equiv.swap 0 1) by rw [← map_inv, show (Equiv.swap (0 : Fin 3) 1)⁻¹ = Equiv.swap 0 1 by decide]]
    change toAlbert (((s3ToF4 (Equiv.swap 0 1)).1.1 * (f4RealGivens12 (Real.pi / 2)).1.1.1 * (s3ToF4 (Equiv.swap 0 1)).1.1) *ᵥ Y) = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, toAlbert_s3ToF4_eq, f4RealGivens12_act]
    simp only [f4RealGivens12Act, toAlbert_ofAlbert, Real.cos_pi_div_two, Real.sin_pi_div_two, toAlbert_s3ToF4_eq]
    have hsw : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 ∧ (Equiv.swap (0 : Fin 3) 1).symm 0 = 1 ∧
        (Equiv.swap (0 : Fin 3) 1).symm 1 = 0 ∧ (Equiv.swap (0 : Fin 3) 1).symm 2 = 2 := by decide
    have hcneg (x : OctR) : octConjR (-x) = -octConjR x := by rw [← neg_one_smul ℝ, octConjR_smul, neg_one_smul]
    simp only [hsw.1, show (-1 : ℤˣ) ≠ 1 by decide, ↓reduceIte, hsw.2.1, hsw.2.2.1, hsw.2.2.2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, octConjR_conj, hcneg]
    refine Prod.ext (funext fun k => by fin_cases k <;> simp [show (Equiv.swap (0 : Fin 3) 1) 0 = 1 by decide, show (Equiv.swap (0 : Fin 3) 1) 1 = 0 by decide, show (Equiv.swap (0 : Fin 3) 1) 2 = 2 by decide])
      (Prod.ext (by simp) (Prod.ext (by simp [hcneg]) (by simp [hcneg])))
  have hj1 (g : CompactF4) : Joined (1 : CompactF4) g := by
    let P := g.1.1 *ᵥ albertE 0
    have hP : P ∈ CayleyPlane := compactF4_maps_cayleyPlane g (albertE_mem_cayleyPlane 0)
    obtain ⟨k₁, hk₁_u1, _⟩ := hzero_u1 P
    let P₁ := k₁.1.1.1 *ᵥ P
    have hP₁ : P₁ ∈ CayleyPlane := compactF4_maps_cayleyPlane k₁.1 hP
    have hu23 : (toAlbert P₁).2.2.1 = 0 ∨ (toAlbert P₁).2.2.2 = 0 := by
      have hm := congrArg (fun Z => (toAlbert Z).2.1) hP₁.1
      have hP1_u1 : (toAlbert P₁).2.1 = 0 := hk₁_u1
      simp only [albertMul, toAlbert_ofAlbert, hP1_u1, smul_zero, zero_add] at hm
      have hmul0 : octMulR (toAlbert P₁).2.2.1 (toAlbert P₁).2.2.2 = 0 := by
        have h2 : (2 * albertScale) • octConjR (octMulR (toAlbert P₁).2.2.1 (toAlbert P₁).2.2.2) = 0 := by
          simpa [two_mul, add_smul, smul_add] using hm
        have hc0 := (smul_eq_zero.mp h2).resolve_left (by unfold albertScale; positivity)
        simpa [octConjR_conj] using congrArg octConjR hc0
      have hnm := octMulR_norm_mul (toAlbert P₁).2.2.1 (toAlbert P₁).2.2.2
      rw [hmul0, dotProduct_zero] at hnm
      have h0of (x : OctR) (hx : dotProduct x x = 0) : x = 0 := funext fun i => by
        have hle : x i * x i ≤ dotProduct x x := Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
        change x i = 0; nlinarith
      rcases mul_eq_zero.mp hnm.symm with h | h
      · exact Or.inl (h0of _ h)
      · exact Or.inr (h0of _ h)
    let g01 : CompactF4 := s3ToF4 (Equiv.swap 0 2) * (f4RealGivens12 (Real.pi / 2)).1 * (s3ToF4 (Equiv.swap 0 2))⁻¹
    let g02 : CompactF4 := s3ToF4 (Equiv.swap 0 1) * (f4RealGivens12 (Real.pi / 2)).1 * (s3ToF4 (Equiv.swap 0 1))⁻¹
    have hex2 : ∃ h₂ : CompactF4, Joined (1 : CompactF4) h₂ ∧ (toAlbert (h₂.1.1 *ᵥ P₁)).2.2.1 = 0 ∧ (toAlbert (h₂.1.1 *ᵥ P₁)).2.2.2 = 0 := by
      have hP1_u1 : (toAlbert P₁).2.1 = 0 := hk₁_u1
      rcases hu23 with h2 | h3
      · exact ⟨g02, hjConjGiv _ _, by rw [show toAlbert (g02.1.1 *ᵥ P₁) = _ from hG02 P₁]; simp [h2],
          by rw [show toAlbert (g02.1.1 *ᵥ P₁) = _ from hG02 P₁]; simp [hP1_u1]⟩
      · exact ⟨g01, hjConjGiv _ _, by rw [show toAlbert (g01.1.1 *ᵥ P₁) = _ from hG01 P₁]; simp [hP1_u1],
          by rw [show toAlbert (g01.1.1 *ᵥ P₁) = _ from hG01 P₁]; simp [h3]⟩
    obtain ⟨h₂, hh₂_j, hh₂_2, hh₂_3⟩ := hex2
    obtain ⟨k₃, hk₃_1, hk₃_23⟩ := hzero_u1 (h₂.1.1 *ᵥ P₁)
    obtain ⟨hk₃_2, hk₃_3⟩ := hk₃_23 ⟨hh₂_2, hh₂_3⟩
    let h₃ : CompactF4 := k₃.1 * h₂ * k₁.1
    have hh₃_j : Joined (1 : CompactF4) h₃ := hjMul (hjMul (hjStab k₃) hh₂_j) (hjStab k₁)
    let P₃ := h₃.1.1 *ᵥ P
    have hP₃_eq : P₃ = k₃.1.1.1 *ᵥ (h₂.1.1 *ᵥ P₁) := by
      change (k₃.1.1.1 * h₂.1.1 * k₁.1.1.1) *ᵥ P = _; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hP₃_mem : P₃ ∈ CayleyPlane := compactF4_maps_cayleyPlane h₃ hP
    have hP₃_off : (toAlbert P₃).2 = (0, 0, 0) := by rw [hP₃_eq]; exact Prod.ext hk₃_1 (Prod.ext hk₃_2 hk₃_3)
    have hP₃_diag : P₃ = albertE 0 ∨ P₃ = albertE 1 ∨ P₃ = albertE 2 := by
      set d := (toAlbert P₃).1
      have hP₃_of : P₃ = ofAlbert (d, 0, 0, 0) := albert_ext <| by rw [toAlbert_ofAlbert]; exact Prod.ext rfl hP₃_off
      rw [hP₃_of] at hP₃_mem
      have hid (k : Fin 3) : d k = 0 ∨ d k = 1 := by
        have hk := congrArg (fun Z => (toAlbert Z).1 k) hP₃_mem.1
        simp only [albertMul, toAlbert_ofAlbert, dotProduct_zero, add_zero, zero_div] at hk
        have hsq : d k * d k = d k := by fin_cases k <;> simpa using hk
        rcases mul_eq_zero.mp (by linarith : d k * (d k - 1) = 0) with h | h <;> [exact Or.inl h; exact Or.inr (by linarith)]
      have htr : d 0 + d 1 + d 2 = 1 := by simpa [albertTrace] using hP₃_mem.2
      rcases hid 0 with h0 | h0 <;> rcases hid 1 with h1 | h1 <;> rcases hid 2 with h2 | h2
      · exfalso; linarith
      · right; right; rw [hP₃_of]; exact albert_ext <| Prod.ext (funext fun k => by fin_cases k <;> simp [albertE, h0, h1, h2]) (by simp [albertE])
      · right; left; rw [hP₃_of]; exact albert_ext <| Prod.ext (funext fun k => by fin_cases k <;> simp [albertE, h0, h1, h2]) (by simp [albertE])
      · exfalso; linarith
      · left; rw [hP₃_of]; exact albert_ext <| Prod.ext (funext fun k => by fin_cases k <;> simp [albertE, h0, h1, h2]) (by simp [albertE])
      · exfalso; linarith
      · exfalso; linarith
      · exfalso; linarith
    have hex4 : ∃ h₄ : CompactF4, Joined (1 : CompactF4) h₄ ∧ h₄.1.1 *ᵥ P₃ = albertE 0 := by
      rcases hP₃_diag with h0 | h1 | h2
      · exact ⟨1, Joined.refl 1, by simp [h0]⟩
      · exact ⟨g01, hjConjGiv _ _, albert_ext <| by rw [h1, hG01]; exact Prod.ext (funext fun k => by fin_cases k <;> simp [albertE]) (by simp [albertE])⟩
      · exact ⟨g02, hjConjGiv _ _, albert_ext <| by rw [h2, hG02]; exact Prod.ext (funext fun k => by fin_cases k <;> simp [albertE]) (by simp [albertE])⟩
    obtain ⟨h₄, hh₄_j, hh₄_eq⟩ := hex4
    let h : CompactF4 := h₄ * h₃
    have hh_j : Joined (1 : CompactF4) h := hjMul hh₄_j hh₃_j
    have hhg_stab : h * g ∈ f4StabE0 := by
      change (h₄.1.1 * h₃.1.1 * g.1.1) *ᵥ albertE 0 = albertE 0
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; exact hh₄_eq
    have hj_hg : Joined (1 : CompactF4) (h * g) := hjStab ⟨h * g, hhg_stab⟩
    have hj_hinv : Joined (1 : CompactF4) h⁻¹ := by
      obtain ⟨ph⟩ := hh_j
      exact ⟨{ toFun := fun t => (ph t)⁻¹, continuous_toFun := ph.continuous.inv, source' := by simp, target' := by simp }⟩
    simpa [← mul_assoc] using hjMul hj_hinv hj_hg
  exact ⟨⟨1⟩, fun x y => (hj1 x).symm.trans (hj1 y)⟩

/-! ### 3. Concrete Sanity Checks and Master Summary Theorem -/

/-- Sanity check 1: explicit diagonalization of a non-diagonal Jordan element with non-zero
imaginary octonion entry `e₁ = mkOct 0 e0`. -/
def nonDiagAlbertSample : Vec27R := ofAlbert (![0, 0, 0], mkOct 0 e0, 0, 0)

theorem nonDiagAlbertSample_sanity :
    (toAlbert nonDiagAlbertSample).2.1 ≠ 0 ∧
    ∃ g : CompactF4, g.1.1 *ᵥ nonDiagAlbertSample = ofAlbert (![1 / Real.sqrt 2, 0, -(1 / Real.sqrt 2)], 0, 0, 0) := by
  refine ⟨fun h => by have := congrFun h 1; simp [nonDiagAlbertSample, mkOct, e0, basis7] at this, ?_⟩
  let u : OctR := -mkOct 0 e0
  have hu : dotProduct u u = 1 := by
    simp only [u, neg_dotProduct, dotProduct_neg, neg_neg]; rw [dotProduct_oct]; simp [e0, basis7, dotProduct_single]
  refine ⟨s3ToF4 (Equiv.swap 0 1) * (f4RealGivens12 (-(Real.pi / 4))).1 * (spin8Left u hu).1, ?_⟩
  change ((s3ToF4 (Equiv.swap 0 1)).1.1 * (f4RealGivens12 (-(Real.pi / 4))).1.1.1 * (spin8Left u hu).1.1.1) *ᵥ nonDiagAlbertSample = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; apply albert_ext
  have h1 : (spin8Left u hu).1.1.1 *ᵥ nonDiagAlbertSample = ofAlbert (![0, 0, 0], octOne, 0, 0) := albert_ext <| by
    rw [toAlbert_spin8Left]; simp only [nonDiagAlbertSample, toAlbert_ofAlbert, octMulR_zero_left, octMulR_zero_right]
    have hmu : octMulR u (mkOct 0 e0) = octOne := by
      have hc : octConjR (mkOct 0 e0) = u := octExt (by simp [u, octConjR, octRe, mkOct]) (funext fun i => by simp [u, octConjR, octIm, mkOct])
      rw [← hc, octMulR_conj_self, show dotProduct (mkOct 0 e0) (mkOct 0 e0) = 1 by rw [dotProduct_oct]; simp [e0, basis7, dotProduct_single], one_smul]
    rw [hmu]
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr2n : Real.sqrt 2 ≠ 0 := by positivity
  have h2 : (f4RealGivens12 (-(Real.pi / 4))).1.1.1 *ᵥ ofAlbert (![0, 0, 0], octOne, 0, 0) =
      ofAlbert (![0, 1 / Real.sqrt 2, -(1 / Real.sqrt 2)], 0, 0, 0) := albert_ext <| by
    rw [f4RealGivens12_act]; simp only [f4RealGivens12Act, toAlbert_ofAlbert, Real.cos_neg, Real.sin_neg,
      Real.cos_pi_div_four, Real.sin_pi_div_four, octConjR_one]
    have h10 : octOne 0 = 1 := rfl
    refine Prod.ext (funext fun k => by
      fin_cases k
      · simp
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val, h10]
        field_simp; linear_combination (Real.sqrt 2 ^ 2 + 2) * hr2
      · simp only [Fin.reduceFinMk, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val, h10]
        field_simp; linear_combination -(Real.sqrt 2 ^ 2 + 2) * hr2)
      (Prod.ext (by ext i; simp) (Prod.ext (by simp) (by simp)))
  rw [h1, h2, toAlbert_s3ToF4_eq, toAlbert_ofAlbert, toAlbert_ofAlbert]
  have hsw : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 ∧ (Equiv.swap (0 : Fin 3) 1).symm 0 = 1 ∧
      (Equiv.swap (0 : Fin 3) 1).symm 1 = 0 ∧ (Equiv.swap (0 : Fin 3) 1).symm 2 = 2 := by decide
  simp only [hsw.1, show (-1 : ℤˣ) ≠ 1 by decide, ↓reduceIte, hsw.2.1, hsw.2.2.1, hsw.2.2.2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, octConjR_zero]
  exact Prod.ext (funext fun k => by fin_cases k <;> simp [show (Equiv.swap (0 : Fin 3) 1) 0 = 1 by decide, show (Equiv.swap (0 : Fin 3) 1) 1 = 0 by decide, show (Equiv.swap (0 : Fin 3) 1) 2 = 2 by decide]) rfl

/-- Sanity check 2: `f4RealGivens12 (π / 4) ∈ f4StabE0` does not lie in `f4TorusSO8` yet is
conjugate inside `f4StabE0` to `f4TorusSO8 ψ` for some `ψ : Fin 4 → ℝ`. -/
theorem givens12_conj_torus_sanity :
    (∀ ψ : Fin 4 → ℝ, (f4RealGivens12 (Real.pi / 4)).1 ≠ f4TorusSO8 ψ) ∧
    (∃ (h : f4StabE0) (ψ : Fin 4 → ℝ), h * f4RealGivens12 (Real.pi / 4) * h⁻¹ = ⟨f4TorusSO8 ψ, f4TorusSO8_mem_stabE0 ψ⟩) := by
  refine ⟨fun ψ h => ?_, f4StabE0_exists_conj_torus (f4RealGivens12 (Real.pi / 4))⟩
  have h0 := congrArg (fun g : f4StabE0 => ((j2ToO9 g).1 *ᵥ Pi.single 0 1) 0) (Subtype.ext h : f4RealGivens12 (Real.pi / 4) = ⟨f4TorusSO8 ψ, f4TorusSO8_mem_stabE0 ψ⟩)
  rw [j2ToO9_f4RealGivens12_e0, show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two] at h0
  have ha1 : f4Ang1 (f4SO8ToTorus ψ) = ψ := funext fun k => by fin_cases k <;> (simp [f4Ang1, f4SO8ToTorus]; try ring)
  have ht0 : ((j2ToO9 ⟨f4TorusSO8 ψ, f4TorusSO8_mem_stabE0 ψ⟩).1 *ᵥ Pi.single 0 1) 0 = 1 := by
    rw [j2ToO9_blockAlbert (g := ⟨f4TorusSO8 ψ, f4TorusSO8_mem_stabE0 ψ⟩) (by
      change blockAlbertMat 1 (rot8Mat (f4Ang1 (f4SO8ToTorus ψ))) _ _ = _; rw [ha1]), Matrix.mulVec_single_one]
    simp
  rw [ht0] at h0; simp at h0

/-- **Master Summary Theorem:** Freudenthal spectral theorem on `J₃(𝕆)`, transitivity of `CompactF4`
on `𝕆ℙ²` (`CompactF4 ⧸ f4StabE0 ≃ CayleyPlane`), exact `Spin(9) → SO(9)` double-cover surjectivity,
maximal-torus conjugacy in `f4StabE0`, path-connectedness of `f4StabE0` and `CompactF4`, and
non-trivial sanity checks. -/
theorem compact_f4_freudenthal_spectral_and_spin9_master :
    (∀ X : Vec27R, ∃ (g : CompactF4) (lam : Fin 3 → ℝ),
        g.1.1 *ᵥ X = ofAlbert (lam, 0, 0, 0) ∧ lam 0 ≥ lam 1 ∧ lam 1 ≥ lam 2) ∧
    (∀ P ∈ CayleyPlane, ∃ g : CompactF4, g.1.1 *ᵥ P = albertE 0) ∧
    Nonempty (CompactF4 ⧸ f4StabE0 ≃ CayleyPlane) ∧
    (∀ g : f4StabE0, (j2ToO9 g).1.det = 1) ∧
    Function.Surjective j2ToSO9 ∧
    (∀ A : CompactSO 9, ∃ g : f4StabE0, j2ToSO9 g = A ∧ { h : f4StabE0 | j2ToSO9 h = A } = {g, f4Sigma1Stab * g}) ∧
    (∀ g : f4StabE0, ∃ (h : f4StabE0) (ψ : Fin 4 → ℝ), h * g * h⁻¹ = ⟨f4TorusSO8 ψ, f4TorusSO8_mem_stabE0 ψ⟩) ∧
    PathConnectedSpace f4StabE0 ∧ PathConnectedSpace CompactF4 ∧
    ((toAlbert nonDiagAlbertSample).2.1 ≠ 0 ∧ (∃ g : CompactF4, g.1.1 *ᵥ cayleyPlaneOffDiag = albertE 0) ∧
      (∀ ψ : Fin 4 → ℝ, (f4RealGivens12 (Real.pi / 4)).1 ≠ f4TorusSO8 ψ)) :=
  ⟨compactF4_diagonalize_albert, compactF4_transitive_cayleyPlane, ⟨compactF4_cayleyPlane_quotient_equiv⟩,
   j2ToO9_det_eq_one, j2ToSO9_surjective, j2ToSO9_double_cover_fiber, f4StabE0_exists_conj_torus,
   f4StabE0_isPathConnected, compactF4_isPathConnected,
   ⟨nonDiagAlbertSample_sanity.1, cayleyPlaneOffDiag_to_albertE0, givens12_conj_torus_sanity.1⟩⟩

end
end EverythingIsALie.CompactLie.F4Weyl
