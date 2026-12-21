/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.F4.FreudenthalSpectral
import EverythingIsALie.CompactLie.General.ClassicalGeneralWeyl

/-!
# Exact `Spin(9) → SO(9)` Double Cover (`j2ToSO9 : f4StabE0 →* CompactSO 9`)

Builds on `CompactF4FreudenthalSpectral` to establish:
1. Automatic orientation `j2ToO9_det_eq_one` (`(j2ToO9 g).1.det = 1` for every `g : f4StabE0`)
   via `S⁸` reduction, triality normalization to `CompactG2`, and `compactG2_det_eq_one`, yielding
   the exact homomorphism `j2ToSO9 : f4StabE0 →* CompactSO 9`.
2. Cartan–Dieudonné decomposition of `O(8)` into Householder reflections `householder8 u`,
   realization of every reflection pair `R_u * R_v` by `spin8Bimul u * spin8Bimul (octConjR v)`,
   exact surjectivity `j2ToSO9_surjective` (`Spin(9) → SO(9)`), and the exact 2-to-1 fiber
   theorem `j2ToSO9_double_cover_fiber` with kernel `{1, f4Sigma1Stab}`.
-/

namespace EverythingIsALie.CompactLie.F4Weyl
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group EverythingIsALie.CompactLie.F4Group
noncomputable section

/-! ### 1. Automatic `det (j2ToO9 g) = 1` and `j2ToSO9 : f4StabE0 →* CompactSO 9` -/

private def block18 (M : Mat8R) : Matrix (Fin 9) (Fin 9) ℝ :=
  Matrix.of fun i j => Fin.cases (motive := fun _ => ℝ)
    (Fin.cases (motive := fun _ => ℝ) 1 (fun _ => 0) j)
    (fun a => Fin.cases (motive := fun _ => ℝ) 0 (fun b => M a b) j) i

private lemma block18_mul (A B : Mat8R) : block18 A * block18 B = block18 (A * B) := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;> simp [block18, Matrix.mul_apply]

private lemma det_block18 (M : Mat8R) : (block18 M).det = M.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [block18, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, zero_mul, mul_zero,
    Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul]
  exact congrArg Matrix.det (Matrix.ext fun a b => by simp [Matrix.submatrix_apply])

private lemma orth_det_eq_one_of_path {n : ℕ} (γ : ℝ → Matrix.orthogonalGroup (Fin n) ℝ)
    (hcont : Continuous γ) (h0 : γ 0 = 1) : (γ 1).1.det = 1 := by
  have hsq (t : ℝ) : (γ t).1.det ^ 2 = 1 := by
    have h1 := congrArg Matrix.det (orth_mul_t (γ t)); rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1; simpa [sq] using h1
  have hfc : Continuous (fun t : ℝ => (γ t).1.det) :=
    (Continuous.matrix_det (continuous_subtype_val : Continuous fun O : Matrix.orthogonalGroup (Fin n) ℝ => O.1)).comp hcont
  rcases sq_eq_one_iff.mp (hsq 1) with h1 | hm1
  · exact h1
  · exfalso
    obtain ⟨t, _, ht⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hfc.continuousOn (by rw [hm1, h0]; simp : (0 : ℝ) ∈ Set.Icc _ _)
    have := hsq t; dsimp only at ht; rw [ht] at this; norm_num at this

private lemma octLeftMat_det {u : OctR} (hu : dotProduct u u = 1) : (octLeftMat u).det = 1 := by
  obtain ⟨e, α, he, rfl⟩ := exists_octPolar hu
  let γ : ℝ → Matrix.orthogonalGroup (Fin 8) ℝ := fun t => ⟨octLeftMat (octPolar e (t * α)), octLeftMat_mem_orth (octPolar_unit he (t * α))⟩
  have hcont : Continuous γ := continuous_induced_rng.mpr <| continuous_pi fun i => continuous_pi fun j =>
    Fin.cases (by change Continuous fun t : ℝ => Real.cos (t * α) * octRe (Pi.single j 1) - dotProduct (Real.sin (t * α) • e) (octIm (Pi.single j 1)); simp only [smul_dotProduct, smul_eq_mul]; fun_prop)
      (fun k => by change Continuous fun t : ℝ => Real.cos (t * α) * octIm (Pi.single j 1) k + octRe (Pi.single j 1) * (Real.sin (t * α) * e k) + octCross (Real.sin (t * α) • e) (octIm (Pi.single j 1)) k; simp only [octCross_smul_left, Pi.smul_apply, smul_eq_mul]; fun_prop) i
  have h0 : γ 0 = 1 := Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by
    change octLeftMat (octPolar e (0 * α)) *ᵥ Pi.single j 1 = (1 : Mat8R) *ᵥ Pi.single j 1
    rw [zero_mul, octPolar_zero, octLeftMat_mulVec, octMulR_one_left, Matrix.one_mulVec]
  simpa [γ] using orth_det_eq_one_of_path γ hcont h0

private lemma octRightMat_det {u : OctR} (hu : dotProduct u u = 1) : (octRightMat u).det = 1 := by
  obtain ⟨e, α, he, rfl⟩ := exists_octPolar hu
  let γ : ℝ → Matrix.orthogonalGroup (Fin 8) ℝ := fun t => ⟨octRightMat (octPolar e (t * α)), octRightMat_mem_orth (octPolar_unit he (t * α))⟩
  have hcont : Continuous γ := continuous_induced_rng.mpr <| continuous_pi fun i => continuous_pi fun j =>
    Fin.cases (by change Continuous fun t : ℝ => octRe (Pi.single j 1) * Real.cos (t * α) - dotProduct (octIm (Pi.single j 1)) (Real.sin (t * α) • e); simp only [dotProduct_smul, smul_eq_mul]; fun_prop)
      (fun k => by change Continuous fun t : ℝ => octRe (Pi.single j 1) * (Real.sin (t * α) * e k) + Real.cos (t * α) * octIm (Pi.single j 1) k + octCross (octIm (Pi.single j 1)) (Real.sin (t * α) • e) k; simp only [octCross_smul_right, Pi.smul_apply, smul_eq_mul]; fun_prop) i
  have h0 : γ 0 = 1 := Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by
    change octRightMat (octPolar e (0 * α)) *ᵥ Pi.single j 1 = (1 : Mat8R) *ᵥ Pi.single j 1
    rw [zero_mul, octPolar_zero, octRightMat_mulVec, octMulR_one_right, Matrix.one_mulVec]
  simpa [γ] using orth_det_eq_one_of_path γ hcont h0

private lemma octBimulMat_det {u : OctR} (hu : dotProduct u u = 1) : (octBimulMat u).det = 1 := by
  rw [octBimulMat, Matrix.det_mul, octLeftMat_det hu, octRightMat_det hu, mul_one]

private lemma j2ToO9_f4RealGivens12_det (θ : ℝ) : (j2ToO9 (f4RealGivens12 θ)).1.det = 1 := by
  let γ : ℝ → Matrix.orthogonalGroup (Fin 9) ℝ := fun t => j2ToO9 (f4RealGivens12 (t * θ))
  have hf : Continuous (fun t : ℝ => (f4RealGivens12 (t * θ)).1.1.1) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_subtype_val.comp
      (continuous_f4RealGivens12.comp (continuous_id.mul continuous_const))))
  have hcont : Continuous γ := continuous_induced_rng.mpr <| continuous_pi fun i => continuous_pi fun j => by
    change Continuous (fun t : ℝ => (j2ToO9 (f4RealGivens12 (t * θ))).1 i j); simp_rw [j2ToO9_entry]; simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun a _ => Continuous.mul continuous_const <| continuous_finsetSum _ fun b _ =>
      Continuous.mul ((continuous_apply b).comp ((continuous_apply a).comp hf)) continuous_const
  simpa [γ] using orth_det_eq_one_of_path γ hcont (by simp [γ, f4RealGivens12_zero])

private lemma j2ToO9_blockAlbert_det {g : f4StabE0} {M₁ M₂ M₃ : Mat8R}
    (hg : g.1.1.1 = blockAlbertMat 1 M₁ M₂ M₃) : (j2ToO9 g).1.det = M₁.det := by
  rw [show (j2ToO9 g).1 = block18 M₁ from j2ToO9_blockAlbert hg, det_block18]

private lemma exists_stabE0_det_one_sphere8 (v : Fin 9 → ℝ) (hv : dotProduct v v = 1) :
    ∃ g : f4StabE0, (j2ToO9 g).1 *ᵥ Pi.single 0 1 = v ∧ (j2ToO9 g).1.det = 1 := by
  let u : OctR := fun k => v k.succ
  have hsq : v 0 ^ 2 + dotProduct u u = 1 := by
    have h := Fin.sum_univ_succ (fun i : Fin 9 => v i * v i); change dotProduct v v = _ at h
    rw [hv] at h; simpa [u, dotProduct, sq] using h.symm
  have hunn : 0 ≤ dotProduct u u := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  let r : ℝ := Real.sqrt (dotProduct u u); let θ : ℝ := Real.arccos (v 0) / 2
  have hcos : Real.cos (2 * θ) = v 0 := by rw [show 2 * θ = Real.arccos (v 0) by ring]; exact Real.cos_arccos (by nlinarith) (by nlinarith)
  have hsin : Real.sin (2 * θ) = r := by rw [show 2 * θ = Real.arccos (v 0) by ring, Real.sin_arccos, show 1 - v 0 ^ 2 = dotProduct u u by linarith]
  by_cases hu0 : dotProduct u u = 0
  · have hu : u = 0 := funext fun k => by
      have hle : u k * u k ≤ dotProduct u u := Finset.single_le_sum (f := fun j => u j * u j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ k)
      change u k = 0; nlinarith
    refine ⟨f4RealGivens12 θ, ?_, j2ToO9_f4RealGivens12_det θ⟩
    rw [j2ToO9_f4RealGivens12_e0, hcos, hsin, show r = 0 by simp [r, hu0], zero_smul, add_zero]
    funext i; refine Fin.cases (by simp) (fun k => by simpa [u] using (congrFun hu k).symm) i
  · have hpos : 0 < dotProduct u u := lt_of_le_of_ne hunn (Ne.symm hu0); have hr : 0 < r := Real.sqrt_pos.mpr hpos
    let w : OctR := r⁻¹ • u
    have hw : dotProduct w w = 1 := by
      simp only [w, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [show r⁻¹ * (r⁻¹ * dotProduct u u) = dotProduct u u / r ^ 2 by ring, Real.sq_sqrt hunn, div_self (ne_of_gt hpos)]
    refine ⟨spin8Left w hw * f4RealGivens12 θ, ?_, ?_⟩
    · rw [map_mul]; change ((j2ToO9 (spin8Left w hw)).1 * (j2ToO9 (f4RealGivens12 θ)).1) *ᵥ Pi.single 0 1 = v
      rw [← Matrix.mulVec_mulVec, j2ToO9_f4RealGivens12_e0, hcos, hsin,
        show (j2ToO9 (spin8Left w hw)).1 = block18 (octLeftMat w) from j2ToO9_blockAlbert rfl,
        Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      have hmul0 : block18 (octLeftMat w) *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
        funext i; rw [Matrix.mulVec_single_one]; refine Fin.cases (by simp [block18]) (fun _ => by simp [block18]) i
      have hmul1 : block18 (octLeftMat w) *ᵥ Pi.single 1 1 = Fin.cons 0 w := by
        funext i; rw [Matrix.mulVec_single_one]
        refine Fin.cases (by change Fin.cases (motive := fun _ => ℝ) 1 (fun _ => 0) (0 : Fin 8).succ = 0; exact Fin.cases_succ (0 : Fin 8)) (fun a => ?_) i
        change Fin.cases (motive := fun _ => ℝ) 0 (fun b => octLeftMat w a b) (0 : Fin 8).succ = w a
        simp only [Fin.cases_succ]; have h1 := congrFun (octLeftMat_mulVec w octOne) a
        rw [octMulR_one_right] at h1; simpa [octOne, Matrix.mulVec_single_one] using h1
      rw [hmul0, hmul1]; funext i; refine Fin.cases (by simp) (fun k => by simp [w, u, mul_inv_cancel_left₀ (ne_of_gt hr)]) i
    · rw [map_mul]; change ((j2ToO9 (spin8Left w hw)).1 * (j2ToO9 (f4RealGivens12 θ)).1).det = 1
      rw [Matrix.det_mul, j2ToO9_blockAlbert_det (g := spin8Left w hw) rfl, octLeftMat_det hw, j2ToO9_f4RealGivens12_det θ, mul_one]

private lemma toAlbert_sum_fin8 (s : Finset (Fin 8)) (f : Fin 8 → Vec27R) :
    toAlbert (∑ j ∈ s, f j) = (∑ j ∈ s, (toAlbert (f j)).1, ∑ j ∈ s, (toAlbert (f j)).2.1,
      ∑ j ∈ s, (toAlbert (f j)).2.2.1, ∑ j ∈ s, (toAlbert (f j)).2.2.2) := by
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, toAlbert_add, ih, Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]

private lemma stabE0_fix_e0_is_blockAlbert (g : f4StabE0) (he0 : (j2ToO9 g).1 *ᵥ Pi.single 0 1 = Pi.single 0 1) :
    ∃ (M₁ M₂ M₃ : Matrix.orthogonalGroup (Fin 8) ℝ), g.1.1.1 = blockAlbertMat 1 M₁.1 M₂.1 M₃.1 := by
  have hfixJ0 : g.1.1.1 *ᵥ j2BasisVec 0 = j2BasisVec 0 := by
    have hmem := f4StabE0_maps_j2Traceless g (X := j2BasisVec 0)
      ⟨by simp [j2BasisVec, toAlbert_smul], by simp [j2BasisVec, toAlbert_smul], by simp [j2BasisVec, toAlbert_smul], by simp [j2BasisVec, toAlbert_smul]⟩
    have hdot (i : Fin 9) : dotProduct (j2BasisVec i) (g.1.1.1 *ᵥ j2BasisVec 0) = if i = 0 then 1 else 0 := by
      rw [← j2ToO9_entry g i 0]; simpa [Matrix.mulVec_single_one, Pi.single_apply] using congrFun he0 i
    set Y := g.1.1.1 *ᵥ j2BasisVec 0
    have hd0 := hdot 0; simp only [↓reduceIte, j2BasisVec, Fin.cases_zero, smul_dotProduct, dotProduct_eq_albert,
      toAlbert_ofAlbert, zero_dotProduct, add_zero, smul_eq_mul] at hd0
    have hd0' : (1 / Real.sqrt 2) * ((toAlbert Y).1 1 - (toAlbert Y).1 2) = 1 := by
      simpa [dotProduct, Fin.sum_univ_three, sub_eq_add_neg] using hd0
    have hu1 : (toAlbert Y).2.1 = 0 := funext fun k => by
      have hk := hdot k.succ; simp only [Fin.succ_ne_zero, ↓reduceIte, j2BasisVec, Fin.cases_succ, dotProduct_eq_albert,
        albertOff1, toAlbert_ofAlbert, zero_dotProduct, zero_add, add_zero, single_dotProduct] at hk; simpa using hk
    apply albert_ext
    refine Prod.ext (funext fun m => ?_) (Prod.ext (by simpa [j2BasisVec, toAlbert_smul] using hu1)
      (Prod.ext (by simpa [j2BasisVec, toAlbert_smul] using hmem.2.2.1) (by simpa [j2BasisVec, toAlbert_smul] using hmem.2.2.2)))
    have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num); have hr2n : Real.sqrt 2 ≠ 0 := by positivity
    fin_cases m
    · simpa [j2BasisVec, toAlbert_smul] using hmem.1
    · simp only [j2BasisVec, Fin.cases_zero, toAlbert_smul, toAlbert_ofAlbert, Pi.smul_apply, smul_eq_mul,
        Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, mul_one]
      have h12 := hmem.2.1; field_simp at hd0' ⊢
      have h1 : 2 * (toAlbert Y).1 1 = Real.sqrt 2 := by linarith
      linear_combination (Real.sqrt 2 / 2) * h1 + hr2 / 2
    · simp only [j2BasisVec, Fin.cases_zero, toAlbert_smul, toAlbert_ofAlbert, Pi.smul_apply, smul_eq_mul,
        Fin.reduceFinMk, Matrix.cons_val]
      have h12 := hmem.2.1; field_simp at hd0' ⊢
      have h2 : 2 * (toAlbert Y).1 2 = -Real.sqrt 2 := by linarith
      linear_combination (Real.sqrt 2 / 2) * h2 - hr2 / 2
  have hfixE0 : g.1.1.1 *ᵥ albertE 0 = albertE 0 := g.2
  have hfixE12 : g.1.1.1 *ᵥ ofAlbert (![0, 1, -1], 0, 0, 0) = ofAlbert (![0, 1, -1], 0, 0, 0) := by
    simp only [j2BasisVec, Fin.cases_zero, Matrix.mulVec_smul] at hfixJ0
    exact smul_right_injective Vec27R (by positivity : (1 / Real.sqrt 2 : ℝ) ≠ 0) hfixJ0
  have hfixE1 : g.1.1.1 *ᵥ albertE 1 = albertE 1 := by
    have he : albertE 1 = (1 / 2 : ℝ) • (albertOne - albertE 0 + ofAlbert (![0, 1, -1], 0, 0, 0)) := albert_ext <| by
      simp only [albertE, albertOne, sub_eq_add_neg, toAlbert_smul, toAlbert_add, toAlbert_neg, toAlbert_ofAlbert]
      exact Prod.ext (funext fun k => by dsimp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; fin_cases k <;> (simp; try norm_num)) (by simp)
    rw [he, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_sub, compactF4_fix_one g.1, hfixE0, hfixE12]
  have hfixE2 : g.1.1.1 *ᵥ albertE 2 = albertE 2 := by
    have he : albertE 2 = albertOne - albertE 0 - albertE 1 := albert_ext <| by
      simp only [albertE, albertOne, sub_eq_add_neg, toAlbert_add, toAlbert_neg, toAlbert_ofAlbert]
      exact Prod.ext (funext fun k => by dsimp only [Pi.add_apply, Pi.neg_apply]; fin_cases k <;> (simp; try norm_num)) (by simp)
    rw [he, Matrix.mulVec_sub, Matrix.mulVec_sub, compactF4_fix_one g.1, hfixE0, hfixE1]
  let A₁ : Mat8R := Matrix.of fun i j => (toAlbert (g.1.1.1 *ᵥ albertOff1 (Pi.single j 1))).2.1 i
  let A₂ : Mat8R := Matrix.of fun i j => (toAlbert (g.1.1.1 *ᵥ albertOff2 (Pi.single j 1))).2.2.1 i
  let A₃ : Mat8R := Matrix.of fun i j => (toAlbert (g.1.1.1 *ᵥ albertOff3 (Pi.single j 1))).2.2.2 i
  have hOff1 (u : OctR) : g.1.1.1 *ᵥ albertOff1 u = albertOff1 (A₁ *ᵥ u) := by
    have hmem := f4StabE0_maps_j2Traceless g (X := albertOff1 u) ⟨by simp [albertOff1], by simp [albertOff1], by simp [albertOff1], by simp [albertOff1]⟩
    have hd0 : dotProduct (j2BasisVec 0) (g.1.1.1 *ᵥ albertOff1 u) = 0 := by
      conv_lhs => rw [← hfixJ0]; rw [orth_dot g.1.1, dotProduct_eq_albert]; simp [j2BasisVec, albertOff1, toAlbert_smul]
    have hd12 : (toAlbert (g.1.1.1 *ᵥ albertOff1 u)).1 1 = 0 ∧ (toAlbert (g.1.1.1 *ᵥ albertOff1 u)).1 2 = 0 := by
      simp only [j2BasisVec, Fin.cases_zero, smul_dotProduct, dotProduct_eq_albert, toAlbert_ofAlbert, zero_dotProduct, add_zero, smul_eq_mul] at hd0
      have hsub : (toAlbert (g.1.1.1 *ᵥ albertOff1 u)).1 1 - (toAlbert (g.1.1.1 *ᵥ albertOff1 u)).1 2 = 0 := by
        simpa [dotProduct, Fin.sum_univ_three, sub_eq_add_neg] using (mul_eq_zero.mp hd0).resolve_left (by positivity : (1 / Real.sqrt 2 : ℝ) ≠ 0)
      exact ⟨by linarith [hmem.2.1], by linarith [hmem.2.1]⟩
    have hlin : (toAlbert (g.1.1.1 *ᵥ albertOff1 u)).2.1 = A₁ *ᵥ u := by
      have hu : albertOff1 u = ∑ j : Fin 8, u j • albertOff1 (Pi.single j 1) := albert_ext <| by
        rw [toAlbert_sum_fin8]; simp only [toAlbert_smul, albertOff1, toAlbert_ofAlbert, smul_zero, Finset.sum_const_zero]
        exact Prod.ext rfl (Prod.ext (funext fun i => by simp [Finset.sum_apply, Pi.single_apply]) rfl)
      conv_lhs => rw [hu, Matrix.mulVec_sum]
      funext i; change (∑ j : Fin 8, g.1.1.1 *ᵥ (u j • albertOff1 (Pi.single j 1))) (albertEquiv (Sum.inr (Sum.inl i))) = _
      simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, A₁, Matrix.mulVec, dotProduct, Matrix.of_apply, toAlbert]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    apply albert_ext; conv_rhs => rw [albertOff1, toAlbert_ofAlbert]
    exact Prod.ext (funext fun k => by fin_cases k <;> [exact hmem.1; exact hd12.1; exact hd12.2]) (Prod.ext hlin (Prod.ext hmem.2.2.1 hmem.2.2.2))
  have hOff2 (y : OctR) : g.1.1.1 *ᵥ albertOff2 y = albertOff2 (A₂ *ᵥ y) := by
    have hsp := f4StabE0_maps_spin16 g (X := albertOff2 y) ⟨by simp [albertOff2], by simp [albertOff2]⟩
    have hm : albertMul (albertE 1) (g.1.1.1 *ᵥ albertOff2 y) = 0 := by
      rw [← hfixE1, ← g.1.2, show albertMul (albertE 1) (albertOff2 y) = 0 from albert_ext <| by
        rw [toAlbert_zero]; simp only [albertMul, albertE, albertOff2, toAlbert_ofAlbert, dotProduct_zero, zero_dotProduct,
          add_zero, zero_div, octMulR_zero_left, octMulR_zero_right, octConjR_zero, smul_zero]
        exact Prod.ext (funext fun k => by fin_cases k <;> simp) (by simp), Matrix.mulVec_zero]
    have hu3 : (toAlbert (g.1.1.1 *ᵥ albertOff2 y)).2.2.2 = 0 := funext fun i => by
      have h := congrFun (congrArg (fun X => (toAlbert X).2.2.2) hm) i
      simp only [albertMul, albertE, toAlbert_ofAlbert, toAlbert_zero, hsp.1, hsp.2, octMulR_zero_left, octMulR_zero_right,
        octConjR_zero, smul_zero, add_zero, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        show (0 : Fin 3) ≠ 1 by decide, ↓reduceIte] at h ⊢; linarith
    have hlin : (toAlbert (g.1.1.1 *ᵥ albertOff2 y)).2.2.1 = A₂ *ᵥ y := by
      have hy : albertOff2 y = ∑ j : Fin 8, y j • albertOff2 (Pi.single j 1) := albert_ext <| by
        rw [toAlbert_sum_fin8]; simp only [toAlbert_smul, albertOff2, toAlbert_ofAlbert, smul_zero, Finset.sum_const_zero]
        exact Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun i => by simp [Finset.sum_apply, Pi.single_apply]) rfl))
      conv_lhs => rw [hy, Matrix.mulVec_sum]
      funext i; change (∑ j : Fin 8, g.1.1.1 *ᵥ (y j • albertOff2 (Pi.single j 1))) (albertEquiv (Sum.inr (Sum.inr (Sum.inl i)))) = _
      simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, A₂, Matrix.mulVec, dotProduct, Matrix.of_apply, toAlbert]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    apply albert_ext; conv_rhs => rw [albertOff2, toAlbert_ofAlbert]
    exact Prod.ext hsp.1 (Prod.ext hsp.2 (Prod.ext hlin hu3))
  have hOff3 (z : OctR) : g.1.1.1 *ᵥ albertOff3 z = albertOff3 (A₃ *ᵥ z) := by
    have hsp := f4StabE0_maps_spin16 g (X := albertOff3 z) ⟨by simp [albertOff3], by simp [albertOff3]⟩
    have hm : albertMul (albertE 2) (g.1.1.1 *ᵥ albertOff3 z) = 0 := by
      rw [← hfixE2, ← g.1.2, show albertMul (albertE 2) (albertOff3 z) = 0 from albert_ext <| by
        rw [toAlbert_zero]; simp only [albertMul, albertE, albertOff3, toAlbert_ofAlbert, dotProduct_zero, zero_dotProduct,
          add_zero, zero_div, octMulR_zero_left, octMulR_zero_right, octConjR_zero, smul_zero]
        exact Prod.ext (funext fun k => by fin_cases k <;> simp) (by simp), Matrix.mulVec_zero]
    have hu2 : (toAlbert (g.1.1.1 *ᵥ albertOff3 z)).2.2.1 = 0 := funext fun i => by
      have h := congrFun (congrArg (fun X => (toAlbert X).2.2.1) hm) i
      simp only [albertMul, albertE, toAlbert_ofAlbert, toAlbert_zero, hsp.1, hsp.2, octMulR_zero_left, octMulR_zero_right,
        octConjR_zero, smul_zero, add_zero, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        show (0 : Fin 3) ≠ 2 by decide, ↓reduceIte] at h ⊢; linarith
    have hlin : (toAlbert (g.1.1.1 *ᵥ albertOff3 z)).2.2.2 = A₃ *ᵥ z := by
      have hz : albertOff3 z = ∑ j : Fin 8, z j • albertOff3 (Pi.single j 1) := albert_ext <| by
        rw [toAlbert_sum_fin8]; simp only [toAlbert_smul, albertOff3, toAlbert_ofAlbert, smul_zero, Finset.sum_const_zero]
        exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (funext fun i => by simp [Finset.sum_apply, Pi.single_apply])))
      conv_lhs => rw [hz, Matrix.mulVec_sum]
      funext i; change (∑ j : Fin 8, g.1.1.1 *ᵥ (z j • albertOff3 (Pi.single j 1))) (albertEquiv (Sum.inr (Sum.inr (Sum.inr i)))) = _
      simp only [Finset.sum_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, A₃, Matrix.mulVec, dotProduct, Matrix.of_apply, toAlbert]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    apply albert_ext; conv_rhs => rw [albertOff3, toAlbert_ofAlbert]
    exact Prod.ext hsp.1 (Prod.ext hsp.2 (Prod.ext hu2 hlin))
  have hO (A : Mat8R) (hdot : ∀ x y : OctR, dotProduct (A *ᵥ x) (A *ᵥ y) = dotProduct x y) :
      A ∈ Matrix.orthogonalGroup (Fin 8) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']; ext i j
    have h := hdot (Pi.single j 1) (Pi.single i 1)
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec] at h
    simpa [Matrix.mulVec_single, dotProduct_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h.symm
  have hO1 : A₁ ∈ Matrix.orthogonalGroup (Fin 8) ℝ := hO A₁ fun x y => by
    have h := orth_dot g.1.1 (albertOff1 x) (albertOff1 y); rw [hOff1, hOff1, dotProduct_eq_albert, dotProduct_eq_albert] at h; simpa [albertOff1] using h
  have hO2 : A₂ ∈ Matrix.orthogonalGroup (Fin 8) ℝ := hO A₂ fun x y => by
    have h := orth_dot g.1.1 (albertOff2 x) (albertOff2 y); rw [hOff2, hOff2, dotProduct_eq_albert, dotProduct_eq_albert] at h; simpa [albertOff2] using h
  have hO3 : A₃ ∈ Matrix.orthogonalGroup (Fin 8) ℝ := hO A₃ fun x y => by
    have h := orth_dot g.1.1 (albertOff3 x) (albertOff3 y); rw [hOff3, hOff3, dotProduct_eq_albert, dotProduct_eq_albert] at h; simpa [albertOff3] using h
  refine ⟨⟨A₁, hO1⟩, ⟨A₂, hO2⟩, ⟨A₃, hO3⟩, Matrix.ext_of_mulVec_single fun j => albert_ext ?_⟩
  set X : Vec27R := Pi.single j 1
  have hdecomp : X = (toAlbert X).1 0 • albertE 0 + (toAlbert X).1 1 • albertE 1 + (toAlbert X).1 2 • albertE 2 +
      albertOff1 (toAlbert X).2.1 + albertOff2 (toAlbert X).2.2.1 + albertOff3 (toAlbert X).2.2.2 := albert_ext <| by
    simp only [toAlbert_add, toAlbert_smul, albertE, albertOff1, albertOff2, albertOff3, toAlbert_ofAlbert]
    exact Prod.ext (funext fun k => by fin_cases k <;> simp) (Prod.ext (by simp) (Prod.ext (by simp) (by simp)))
  conv_lhs => rw [hdecomp]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hfixE0, hfixE1, hfixE2, hOff1, hOff2, hOff3]
  simp only [toAlbert_blockAlbertMat_mulVec, Matrix.one_mulVec, toAlbert_add, toAlbert_smul, albertE, albertOff1, albertOff2, albertOff3, toAlbert_ofAlbert]
  exact Prod.ext (funext fun k => by fin_cases k <;> simp) (Prod.ext (by simp) (Prod.ext (by simp) (by simp)))

/-- **Automatic orientation:** every element of `f4StabE0` (`Spin(9)`) acts on `J₂⁰(𝕆)` with `det = 1`. -/
theorem j2ToO9_det_eq_one (g : f4StabE0) : (j2ToO9 g).1.det = 1 := by
  have hv : dotProduct ((j2ToO9 g).1 *ᵥ Pi.single 0 1) ((j2ToO9 g).1 *ᵥ Pi.single 0 1) = 1 := by
    rw [orth_dot (j2ToO9 g)]; simp [dotProduct_single]
  obtain ⟨h₁, hh₁, hh₁_det⟩ := exists_stabE0_det_one_sphere8 _ hv
  let g₁ : f4StabE0 := h₁⁻¹ * g
  have hg₁_det : (j2ToO9 g₁).1.det = (j2ToO9 g).1.det := by
    rw [show g₁ = h₁⁻¹ * g from rfl, map_mul, map_inv]
    change (((j2ToO9 h₁)⁻¹).1 * (j2ToO9 g).1).det = _
    rw [orth_inv_val, Matrix.det_mul, Matrix.det_transpose, hh₁_det, one_mul]
  have hg₁_e0 : (j2ToO9 g₁).1 *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
    rw [show g₁ = h₁⁻¹ * g from rfl, map_mul, map_inv]
    change (((j2ToO9 h₁)⁻¹).1 * (j2ToO9 g).1) *ᵥ Pi.single 0 1 = Pi.single 0 1
    rw [orth_inv_val, ← Matrix.mulVec_mulVec, ← hh₁, Matrix.mulVec_mulVec, orth_t_mul (j2ToO9 h₁), Matrix.one_mulVec]
  obtain ⟨M₁, M₂, M₃, hg₁_blk⟩ := stabE0_fix_e0_is_blockAlbert g₁ hg₁_e0
  let c₂ : OctR := M₂.1 *ᵥ octOne
  have hc₂ : dotProduct c₂ c₂ = 1 := by rw [orth_dot M₂]; simp [octOne, dotProduct_single]
  let g₂ : f4StabE0 := spin8Bimul c₂ hc₂ * g₁
  have hg₂_blk : g₂.1.1.1 = blockAlbertMat 1 (octBimulMat c₂ * M₁.1) (octLeftMat (octConjR c₂) * M₂.1) (octRightMat (octConjR c₂) * M₃.1) := by
    change blockAlbertMat 1 (octBimulMat c₂) (octLeftMat (octConjR c₂)) (octRightMat (octConjR c₂)) * g₁.1.1.1 = _
    rw [hg₁_blk, blockAlbertMat_mul, one_mul]
  let a : OctR := (octBimulMat c₂ * M₁.1) *ᵥ octOne
  have ha : dotProduct a a = 1 := by
    have hO : octBimulMat c₂ * M₁.1 ∈ Matrix.orthogonalGroup (Fin 8) ℝ := mul_mem (octBimulMat_mem_orth hc₂) M₁.2
    rw [orth_dot ⟨_, hO⟩]; simp [octOne, dotProduct_single]
  obtain ⟨e, α, he, ha_eq⟩ := exists_octPolar ha
  let v : OctR := octPolar e (-(α / 3)); let v₂ : OctR := octPolar e (-(2 * α / 3))
  have hv : dotProduct v v = 1 := octPolar_unit he _; have hv₂ : dotProduct v₂ v₂ = 1 := octPolar_unit he _
  let g₃ : f4StabE0 := spin8Left v₂ hv₂ * spin8Right v hv * g₂
  let A₁ : Mat8R := octLeftMat v₂ * octRightMat v * (octBimulMat c₂ * M₁.1)
  let A₂ : Mat8R := octRightMat v₂ * octBimulMat (octConjR v) * (octLeftMat (octConjR c₂) * M₂.1)
  let A₃ : Mat8R := octBimulMat (octConjR v₂) * octLeftMat v * (octRightMat (octConjR c₂) * M₃.1)
  have hg₃_blk : g₃.1.1.1 = blockAlbertMat 1 A₁ A₂ A₃ := by
    change blockAlbertMat 1 _ _ _ * blockAlbertMat 1 _ _ _ * g₂.1.1.1 = _
    rw [hg₂_blk, blockAlbertMat_mul, blockAlbertMat_mul, one_mul, one_mul]
  have hA₁_one : A₁ *ᵥ octOne = octOne := by
    change (octLeftMat v₂ * octRightMat v * (octBimulMat c₂ * M₁.1)) *ᵥ octOne = octOne
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, octLeftMat_mulVec, octRightMat_mulVec]
    change octMulR v₂ (octMulR a v) = octOne
    rw [ha_eq, octPolar_mul he, octPolar_mul he, show -(2 * α / 3) + (α + -(α / 3)) = 0 by ring, octPolar_zero]
  have hA₂_one : A₂ *ᵥ octOne = octOne := by
    simp only [A₂, ← Matrix.mulVec_mulVec, octRightMat_mulVec, octBimulMat_mulVec, octLeftMat_mulVec]
    have h2 : octMulR (octConjR c₂) (M₂.1 *ᵥ octOne) = octOne := by
      change octMulR (octConjR c₂) c₂ = octOne; rw [octMulR_conj_self, hc₂, one_smul]
    rw [h2, octMulR_one_left]
    simp only [v, v₂, octPolar_conj, octPolar_mul he, show -(-(α / 3)) + -(-(α / 3)) + -(2 * α / 3) = 0 by ring, octPolar_zero]
  have htri₃ (x y : OctR) : A₃ *ᵥ octConjR (octMulR x y) = octConjR (octMulR (A₁ *ᵥ x) (A₂ *ᵥ y)) := by
    have hprod (p q : OctR) : albertMul (albertOff1 p) (albertOff2 q) = albertScale • albertOff3 (octConjR (octMulR p q)) := albert_ext <| by
      simp only [albertMul, albertOff1, albertOff2, albertOff3, toAlbert_smul, toAlbert_ofAlbert]
      exact Prod.ext (funext fun k => by fin_cases k <;> simp) (Prod.ext (by simp) (Prod.ext (by simp) (by simp)))
    have h := g₃.1.2 (albertOff1 x) (albertOff2 y)
    have hb1 (p : OctR) : g₃.1.1.1 *ᵥ albertOff1 p = albertOff1 (A₁ *ᵥ p) := albert_ext (by rw [hg₃_blk, toAlbert_blockAlbertMat_mulVec]; simp [albertOff1])
    have hb2 (p : OctR) : g₃.1.1.1 *ᵥ albertOff2 p = albertOff2 (A₂ *ᵥ p) := albert_ext (by rw [hg₃_blk, toAlbert_blockAlbertMat_mulVec]; simp [albertOff2])
    have hb3 (p : OctR) : g₃.1.1.1 *ᵥ albertOff3 p = albertOff3 (A₃ *ᵥ p) := albert_ext (by rw [hg₃_blk, toAlbert_blockAlbertMat_mulVec]; simp [albertOff3])
    rw [hprod, Matrix.mulVec_smul, hb3, hb1, hb2, hprod] at h
    have h3 := congrArg (fun Z => (toAlbert Z).2.2.2) h; simp only [toAlbert_smul, albertOff3, toAlbert_ofAlbert] at h3
    exact smul_right_injective OctR (by unfold albertScale; positivity) h3
  have hA₁_eq_A₂ (x : OctR) : A₁ *ᵥ x = A₂ *ᵥ x := by
    have h1 := htri₃ x octOne; have h2 := htri₃ octOne x
    rw [octMulR_one_right, hA₂_one, octMulR_one_right] at h1; rw [octMulR_one_left, hA₁_one, octMulR_one_left] at h2
    simpa [octConjR_conj] using congrArg octConjR (h1.symm.trans h2)
  have hA₁_mul (x y : OctR) : A₁ *ᵥ octMulR x y = octMulR (A₁ *ᵥ x) (A₁ *ᵥ y) := by
    have h1 := htri₃ x y; have h2 := htri₃ (octMulR x y) octOne
    rw [octMulR_one_right, hA₂_one, octMulR_one_right] at h2
    rw [← hA₁_eq_A₂ y] at h1; simpa [octConjR_conj] using congrArg octConjR (h2.symm.trans h1)
  have hA₁_orth : A₁ ∈ Matrix.orthogonalGroup (Fin 8) ℝ :=
    mul_mem (mul_mem (octLeftMat_mem_orth hv₂) (octRightMat_mem_orth hv)) (mul_mem (octBimulMat_mem_orth hc₂) M₁.2)
  have hA₁_re (x : OctR) : octRe (A₁ *ᵥ x) = octRe x := by
    have hd := orth_dot ⟨A₁, hA₁_orth⟩ octOne x; rw [hA₁_one] at hd; simpa [octOne, octRe, single_dotProduct] using hd
  let G7 : Mat7R := Matrix.of fun i j => A₁ i.succ j.succ
  have hA₁_im (x : OctR) : octIm (A₁ *ᵥ x) = G7 *ᵥ octIm x := funext fun i => by
    have h0 : A₁ i.succ 0 = 0 := by simpa [octOne, Matrix.mulVec_single_one] using congrFun hA₁_one i.succ
    change ∑ j : Fin 8, A₁ i.succ j * x j = ∑ j : Fin 7, A₁ i.succ j.succ * x j.succ; rw [Fin.sum_univ_succ, h0, zero_mul, zero_add]
  have hG7_orth : G7 ∈ Matrix.orthogonalGroup (Fin 7) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']; ext i j
    have hd := orth_dot ⟨A₁, hA₁_orth⟩ (mkOct 0 (basis7 j)) (mkOct 0 (basis7 i))
    rw [dotProduct_oct, dotProduct_oct, hA₁_re, hA₁_re, hA₁_im, hA₁_im, octRe_mkOct, octIm_mkOct, octIm_mkOct] at hd
    simp only [zero_mul, zero_add, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec] at hd
    simpa [basis7, Matrix.mulVec_single, dotProduct_single, Matrix.one_apply, Pi.single_apply, eq_comm] using hd.symm
  have hG7_cross : ∀ u v : Vec7R, G7 *ᵥ octCross u v = octCross (G7 *ᵥ u) (G7 *ᵥ v) := fun u v => by
    have h := congrArg octIm (hA₁_mul (mkOct 0 u) (mkOct 0 v)); rw [hA₁_im] at h
    have hm (p q : Vec7R) : octIm (octMulR (mkOct 0 p) (mkOct 0 q)) = octCross p q := by simp [octMulR]
    have hmk (p : Vec7R) : A₁ *ᵥ mkOct 0 p = mkOct 0 (G7 *ᵥ p) := octExt (by rw [hA₁_re]; rfl) (by rw [hA₁_im]; rfl)
    rwa [hm, hmk, hmk, hm] at h
  have hG7_det : G7.det = 1 := compactG2_det_eq_one ⟨⟨G7, hG7_orth⟩, hG7_cross⟩
  have hA₁_det : A₁.det = 1 := by
    have hEq : A₁ = Matrix.of fun i j : Fin 8 => Fin.cases (motive := fun _ => ℝ)
        (Fin.cases (motive := fun _ => ℝ) 1 (fun _ => 0) j) (fun a => Fin.cases (motive := fun _ => ℝ) 0 (fun b => G7 a b) j) i := by
      ext i j; refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
      · simpa [octOne, Matrix.mulVec_single_one] using congrFun hA₁_one 0
      · have h := hA₁_re (Pi.single b.succ 1); simpa [octRe, Matrix.mulVec_single_one] using h
      · simpa [octOne, Matrix.mulVec_single_one] using congrFun hA₁_one a.succ
      · rfl
    rw [hEq, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    simp only [Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul]
    exact (congrArg Matrix.det (Matrix.ext fun a b => by simp [Matrix.submatrix_apply])).trans hG7_det
  have hM₁_det : M₁.1.det = 1 := by
    have h := hA₁_det; simp only [A₁, Matrix.det_mul, octLeftMat_det hv₂, octRightMat_det hv, octBimulMat_det hc₂, one_mul] at h; exact h
  rw [← hg₁_det, j2ToO9_blockAlbert_det hg₁_blk, hM₁_det]

/-- Exact `Spin(9) → SO(9)` double-cover homomorphism `j2ToSO9 : f4StabE0 →* CompactSO 9`. -/
def j2ToSO9 : f4StabE0 →* CompactSO 9 where
  toFun g := ⟨j2ToO9 g, j2ToO9_det_eq_one g⟩
  map_one' := Subtype.ext (map_one j2ToO9)
  map_mul' g h := Subtype.ext (map_mul j2ToO9 g h)

/-! ### 2. Cartan–Dieudonné `Spin(8) → SO(8)` and Exact `Spin(9) → SO(9)` Surjectivity -/

/-- Householder reflection `R_u(x) = x - 2 (u · x) u` in `O(8)`. -/
def householder8 (u : OctR) : Mat8R := Matrix.of fun i j => (if i = j then (1 : ℝ) else 0) - 2 * u i * u j

private lemma householder8_mulVec (u x : OctR) : householder8 u *ᵥ x = x - (2 * dotProduct u x) • u := by
  funext i; simp only [householder8, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.mul_sum, Finset.sum_mul]; congr 1; exact Finset.sum_congr rfl fun j _ => by ring

private lemma householder8_octOne_mulVec (x : OctR) : householder8 octOne *ᵥ x = -octConjR x := by
  rw [householder8_mulVec]; refine octExt ?_ (funext fun i => ?_)
  · change x 0 - (2 * dotProduct octOne x) * octOne 0 = -(octRe (octConjR x))
    simp [octOne, octConjR, mkOct, octRe, single_dotProduct]; ring
  · change x i.succ - (2 * dotProduct octOne x) * octOne i.succ = -(octIm (octConjR x) i)
    simp [octOne, octConjR, mkOct, octIm]

private lemma householder8_eq_bimul_r1 {u : OctR} (hu : dotProduct u u = 1) :
    householder8 u = octBimulMat u * householder8 octOne :=
  Matrix.ext_of_mulVec_single fun j => by
    rw [← Matrix.mulVec_mulVec, householder8_octOne_mulVec, octBimul_neg_conj hu, householder8_mulVec]

private lemma householder8_self_mul {u : OctR} (hu : dotProduct u u = 1) : householder8 u * householder8 u = 1 :=
  Matrix.ext_of_mulVec_single fun j => by
    rw [← Matrix.mulVec_mulVec, householder8_mulVec, householder8_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, hu, smul_eq_mul, mul_one]; ext i; simp; ring

private lemma householder8_mem_orth {u : OctR} (hu : dotProduct u u = 1) :
    householder8 u ∈ Matrix.orthogonalGroup (Fin 8) ℝ := by
  have hsym : (householder8 u)ᵀ = householder8 u := by ext i j; simp [householder8, eq_comm]; ring
  rw [Matrix.mem_orthogonalGroup_iff, hsym, householder8_self_mul hu]

private lemma householder8_det {u : OctR} (hu : dotProduct u u = 1) : (householder8 u).det = -1 := by
  have hr1 : householder8 octOne = Matrix.diagonal (Fin.cases (motive := fun _ => ℝ) (-1) (fun _ => 1)) := by
    ext i j; refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
    · simp [householder8, octOne]; norm_num
    · simp [householder8, octOne, Ne.symm (Fin.succ_ne_zero b)]
    · simp [householder8, octOne]
    · by_cases hab : a = b <;> simp [householder8, octOne, hab, Fin.succ_inj]
  rw [householder8_eq_bimul_r1 hu, Matrix.det_mul, octBimulMat_det hu, one_mul, hr1, Matrix.det_diagonal, Fin.prod_univ_succ]; simp

private lemma octBimul_conj_eq_r1_householder {v : OctR} (hv : dotProduct v v = 1) :
    octBimulMat (octConjR v) = householder8 octOne * householder8 v :=
  Matrix.ext_of_mulVec_single fun j => by
    rw [← Matrix.mulVec_mulVec, householder8_eq_bimul_r1 hv, ← Matrix.mulVec_mulVec,
      householder8_octOne_mulVec, octBimulMat_mulVec, octBimulMat_mulVec, householder8_octOne_mulVec,
      octMulR_neg_left, octMulR_neg_right, show octConjR (-(octMulR v (octMulR (octConjR (Pi.single j 1)) v))) =
        -(octConjR (octMulR v (octMulR (octConjR (Pi.single j 1)) v))) by rw [← neg_one_smul ℝ, octConjR_smul, neg_one_smul],
      neg_neg, octConjR_mul, octConjR_mul, octConjR_conj, ← octMulR_flex]

private lemma cartan_dieudonne_O8 :
    ∀ (m : ℕ), m ≤ 8 → ∀ (M : Matrix.orthogonalGroup (Fin 8) ℝ),
      (∀ j : Fin 8, j.1 < 8 - m → M.1 *ᵥ Pi.single j 1 = Pi.single j 1) →
      ∃ L : List { u : OctR // dotProduct u u = 1 }, (L.map (fun u => householder8 u.1)).prod * M.1 = 1
  | 0, _, M, hfix => ⟨[], by
      simp only [List.map_nil, List.prod_nil, one_mul]
      exact Matrix.ext_of_mulVec_single fun j => (hfix j j.2).trans (Matrix.one_mulVec _).symm⟩
  | m + 1, _hm, M, hfix => by
      let k : Fin 8 := ⟨8 - (m + 1), by omega⟩
      let w : OctR := M.1 *ᵥ Pi.single k 1
      have hw : dotProduct w w = 1 := by rw [orth_dot M]; simp [dotProduct_single]
      by_cases hwk : w = Pi.single k 1
      · exact cartan_dieudonne_O8 m (by omega) M fun j hj => by
          by_cases hjk : j = k
          · subst hjk; exact hwk
          · exact hfix j (by have : j.1 ≠ k.1 := fun h => hjk (Fin.ext h); dsimp [k] at this; omega)
      · let d : OctR := w - Pi.single k 1
        have hd_pos : 0 < dotProduct d d := by
          obtain ⟨i, hi⟩ : ∃ i : Fin 8, d i ≠ 0 := by by_contra hall; push Not at hall; exact hwk (sub_eq_zero.mp (funext hall))
          exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
        let r : ℝ := Real.sqrt (dotProduct d d); have hr : 0 < r := Real.sqrt_pos.mpr hd_pos
        let u : OctR := r⁻¹ • d
        have hu : dotProduct u u = 1 := by
          simp only [u, smul_dotProduct, dotProduct_smul, smul_eq_mul]
          rw [show r⁻¹ * (r⁻¹ * dotProduct d d) = dotProduct d d / r ^ 2 by ring, Real.sq_sqrt (le_of_lt hd_pos), div_self (ne_of_gt hd_pos)]
        have hRu_w : householder8 u *ᵥ w = Pi.single k 1 := by
          rw [householder8_mulVec]
          have hd_eq : dotProduct d d = 2 * dotProduct d w := by
            simp only [d, sub_dotProduct, dotProduct_sub, hw, show dotProduct (Pi.single k 1 : OctR) (Pi.single k 1) = 1 by simp [dotProduct_single],
              dotProduct_comm (Pi.single k 1 : OctR) w]; ring
          have hcoef : 2 * dotProduct u w = r := by
            simp only [u, smul_dotProduct, smul_eq_mul]
            rw [show 2 * (r⁻¹ * dotProduct d w) = (2 * dotProduct d w) / r by ring, ← hd_eq,
              ← Real.sq_sqrt (le_of_lt hd_pos), sq, mul_div_cancel_right₀ _ (ne_of_gt hr)]
          rw [hcoef]; simp only [u, d, smul_smul, mul_inv_cancel₀ (ne_of_gt hr), one_smul]; abel
        have hRu_lt (j : Fin 8) (hj : j.1 < k.1) : householder8 u *ᵥ Pi.single j 1 = Pi.single j 1 := by
          have hjne : j ≠ k := fun h => by subst h; exact lt_irrefl _ hj
          have hdw : w j = 0 := by
            have h := orth_dot M (Pi.single k 1) (Pi.single j 1)
            rw [hfix j (by dsimp [k] at hj; omega)] at h; simpa [w, dotProduct_single, Pi.single_eq_of_ne hjne] using h
          have hdu : dotProduct u (Pi.single j 1) = 0 := by simp [u, d, dotProduct_single, hdw, Pi.single_eq_of_ne hjne]
          rw [householder8_mulVec, hdu]; simp
        let M' : Matrix.orthogonalGroup (Fin 8) ℝ := ⟨householder8 u, householder8_mem_orth hu⟩ * M
        have hfix' : ∀ j : Fin 8, j.1 < 8 - m → M'.1 *ᵥ Pi.single j 1 = Pi.single j 1 := fun j hj => by
          change (householder8 u * M.1) *ᵥ Pi.single j 1 = Pi.single j 1; rw [← Matrix.mulVec_mulVec]
          by_cases hjk : j = k
          · subst hjk; exact hRu_w
          · have hlt : j.1 < k.1 := by have : j.1 ≠ k.1 := fun h => hjk (Fin.ext h); dsimp [k] at this ⊢; omega
            rw [hfix j (by dsimp [k] at hlt; omega), hRu_lt j hlt]
        obtain ⟨L, hL⟩ := cartan_dieudonne_O8 m (by omega) M' hfix'
        exact ⟨L ++ [⟨u, hu⟩], by simpa [List.map_append, List.prod_append, Matrix.mul_assoc, M'] using hL⟩

/-- Surjectivity of `Spin(8) ⊂ f4StabE0` onto `SO(8)` via pairs of Householder reflections. -/
theorem spin8_surjective_SO8 (M : CompactSO 8) :
    ∃ g : f4StabE0, (j2ToO9 g).1 = block18 M.1.1 := by
  obtain ⟨L, hL⟩ := cartan_dieudonne_O8 8 le_rfl M.1 (fun j hj => absurd hj (by omega))
  have hprod_rev : ∀ (K : List { u : OctR // dotProduct u u = 1 }),
      (K.map (fun u => householder8 u.1)).prod * (K.reverse.map (fun u => householder8 u.1)).prod = 1 := fun K => by
    induction K with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.prod_cons, List.reverse_cons, List.map_append, List.prod_append, List.map_nil, List.prod_nil, mul_one]
      calc householder8 a.1 * (t.map (fun u => householder8 u.1)).prod * ((t.reverse.map (fun u => householder8 u.1)).prod * householder8 a.1)
          = householder8 a.1 * ((t.map (fun u => householder8 u.1)).prod * (t.reverse.map (fun u => householder8 u.1)).prod) * householder8 a.1 := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [ih, Matrix.mul_one, householder8_self_mul a.2]
  have hM_eq : M.1.1 = (L.reverse.map (fun u => householder8 u.1)).prod := by
    have h1 := congrArg (fun X => (L.reverse.map (fun u => householder8 u.1)).prod * X) hL
    have hrev : (L.reverse.map (fun u => householder8 u.1)).prod * (L.map (fun u => householder8 u.1)).prod = 1 := by
      simpa [List.reverse_reverse] using hprod_rev L.reverse
    rw [← Matrix.mul_assoc, hrev, Matrix.one_mul, Matrix.mul_one] at h1; exact h1
  have hdet_list : ∀ (K : List { u : OctR // dotProduct u u = 1 }), (K.map (fun u => householder8 u.1)).prod.det = (-1 : ℝ) ^ K.length := fun K => by
    induction K with
    | nil => simp
    | cons a t ih => simp only [List.map_cons, List.prod_cons, Matrix.det_mul, householder8_det a.2, ih, List.length_cons, pow_succ']
  have heven : Even L.reverse.length := by
    have hd := M.2; rw [hM_eq, hdet_list] at hd
    rcases Nat.even_or_odd L.reverse.length with he | ho
    · exact he
    · rw [ho.neg_one_pow] at hd; norm_num at hd
  have hlift : ∀ (n : ℕ) (K : List { u : OctR // dotProduct u u = 1 }), K.length = n → Even n →
      ∃ g : f4StabE0, (j2ToO9 g).1 = block18 (K.map (fun u => householder8 u.1)).prod := fun n => by
    induction n using Nat.strong_induction_on with | h n ih =>
    intro K hlen hn
    match K with
    | [] =>
      refine ⟨1, by ext i j; refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;>
        simp [block18, Matrix.one_apply, Fin.succ_inj, Ne.symm (Fin.succ_ne_zero _)]⟩
    | [_] => exfalso; rcases hn with ⟨r, hr⟩; simp at hlen; omega
    | a :: b :: rest =>
      have hlen' : rest.length = n - 2 := by simp at hlen; omega
      have hn' : Even (n - 2) := by rcases hn with ⟨r, hr⟩; exact ⟨r - 1, by simp at hlen; omega⟩
      obtain ⟨g_rest, hg_rest⟩ := ih (n - 2) (by simp at hlen; omega) rest hlen' hn'
      let g_pair : f4StabE0 := spin8Bimul a.1 a.2 * spin8Bimul (octConjR b.1) (by rw [dot_octConjR]; exact b.2)
      have hpair_mat : octBimulMat a.1 * octBimulMat (octConjR b.1) = householder8 a.1 * householder8 b.1 := by
        rw [octBimul_conj_eq_r1_householder b.2, ← Matrix.mul_assoc, ← householder8_eq_bimul_r1 a.2]
      have hg_pair : (j2ToO9 g_pair).1 = block18 (householder8 a.1 * householder8 b.1) := by
        rw [show g_pair = spin8Bimul a.1 a.2 * spin8Bimul (octConjR b.1) (by rw [dot_octConjR]; exact b.2) from rfl, map_mul]
        change (j2ToO9 (spin8Bimul a.1 a.2)).1 * (j2ToO9 (spin8Bimul (octConjR b.1) _)).1 = _
        rw [show (j2ToO9 (spin8Bimul a.1 a.2)).1 = block18 (octBimulMat a.1) from j2ToO9_blockAlbert rfl,
          show (j2ToO9 (spin8Bimul (octConjR b.1) _)).1 = block18 (octBimulMat (octConjR b.1)) from j2ToO9_blockAlbert rfl,
          block18_mul, hpair_mat]
      refine ⟨g_pair * g_rest, ?_⟩
      rw [map_mul]; change (j2ToO9 g_pair).1 * (j2ToO9 g_rest).1 = _
      rw [hg_pair, hg_rest, block18_mul]; simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc]
  obtain ⟨g, hg⟩ := hlift L.reverse.length L.reverse rfl heven
  rw [← hM_eq] at hg; exact ⟨g, hg⟩

/-- **Exact `Spin(9) → SO(9)` Surjectivity:** `j2ToSO9 : f4StabE0 →* CompactSO 9` is surjective. -/
theorem j2ToSO9_surjective : Function.Surjective j2ToSO9 := fun A => by
  have hv : dotProduct (A.1.1 *ᵥ Pi.single 0 1) (A.1.1 *ᵥ Pi.single 0 1) = 1 := by
    rw [orth_dot A.1]; simp [dotProduct_single]
  obtain ⟨g₁, hg₁⟩ := f4StabE0_transitive_sphere8 (A.1.1 *ᵥ Pi.single 0 1) hv
  let B : CompactSO 9 := (j2ToSO9 g₁)⁻¹ * A
  have hBe0 : B.1.1 *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
    change (((j2ToO9 g₁)⁻¹).1 * A.1.1) *ᵥ Pi.single 0 1 = Pi.single 0 1
    rw [orth_inv_val, ← Matrix.mulVec_mulVec, ← hg₁, Matrix.mulVec_mulVec, orth_t_mul (j2ToO9 g₁), Matrix.one_mulVec]
  have hBcol0 (a : Fin 8) : B.1.1 a.succ 0 = 0 := by simpa [Matrix.mulVec_single_one] using congrFun hBe0 a.succ
  have hB00 : B.1.1 0 0 = 1 := by simpa [Matrix.mulVec_single_one] using congrFun hBe0 0
  have hBrow0 (b : Fin 8) : B.1.1 0 b.succ = 0 := by
    have hinv : B.1.1ᵀ *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
      conv_lhs => rw [← hBe0]; rw [Matrix.mulVec_mulVec, orth_t_mul B.1, Matrix.one_mulVec]
    simpa [Matrix.mulVec_single_one, Matrix.transpose_apply] using congrFun hinv b.succ
  let M : Mat8R := Matrix.of fun a b => B.1.1 a.succ b.succ
  have hBeq : B.1.1 = block18 M := by
    ext i j; refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j <;> simp [block18, hB00, hBrow0, hBcol0, M]
  have hM_orth : M ∈ Matrix.orthogonalGroup (Fin 8) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]; ext a b
    have hab := congrFun (congrFun (orth_mul_t B.1) a.succ) b.succ
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.succ_inj] at hab ⊢
    rw [Fin.sum_univ_succ, hBcol0 a, zero_mul, zero_add] at hab; exact hab
  have hM_det : M.det = 1 := by have h := B.2; rw [hBeq, det_block18] at h; exact h
  obtain ⟨g₂, hg₂⟩ := spin8_surjective_SO8 ⟨⟨M, hM_orth⟩, hM_det⟩
  refine ⟨g₁ * g₂, ?_⟩
  rw [map_mul, show j2ToSO9 g₂ = B from Subtype.ext <| Subtype.ext (hg₂.trans hBeq.symm)]; simp [B]

theorem j2ToO9_surjective_SO9 (A : CompactSO 9) : ∃ g : f4StabE0, j2ToO9 g = A.1 :=
  let ⟨g, hg⟩ := j2ToSO9_surjective A; ⟨g, congrArg Subtype.val hg⟩

/-- Exact 2-to-1 double-cover fiber theorem for `j2ToSO9 : f4StabE0 →* CompactSO 9`. -/
theorem j2ToSO9_double_cover_fiber (A : CompactSO 9) :
    ∃ g : f4StabE0, j2ToSO9 g = A ∧ { h : f4StabE0 | j2ToSO9 h = A } = {g, f4Sigma1Stab * g} := by
  obtain ⟨g, rfl⟩ := j2ToSO9_surjective A
  refine ⟨g, rfl, Set.ext fun h => ?_⟩
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hh
    have hker : h * g⁻¹ ∈ j2ToO9.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, show j2ToO9 h = j2ToO9 g from congrArg Subtype.val hh, mul_inv_cancel]
    have hmem : h * g⁻¹ ∈ ({1, f4Sigma1Stab} : Set f4StabE0) := by rw [← j2ToO9_ker_eq]; exact hker
    rcases hmem with h1 | h2
    · left; exact eq_of_mul_inv_eq_one h1
    · right; exact eq_mul_of_mul_inv_eq h2
  · rintro (rfl | rfl)
    · rfl
    · rw [map_mul, show j2ToSO9 f4Sigma1Stab = 1 from Subtype.ext j2ToO9_f4Sigma1, one_mul]

end
end EverythingIsALie.CompactLie.F4Weyl
