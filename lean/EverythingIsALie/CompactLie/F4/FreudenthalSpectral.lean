/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.F4.Spin8Givens

/-!
# Freudenthal Spectral Theorem on `J₃(𝕆)`, `S⁸` Transitivity, and `𝕆ℙ² ≃ F₄ / Spin(9)`

Builds on `CompactF4Spin8Givens` to establish:
1. Clean `j2ToO9` orthonormal basis interface (`j2BasisVec`, `j2ToO9_entry`, `j2ToO9_blockAlbert`),
   explicit action of `f4RealGivens12 θ` on `e₀ ∈ ℝ⁹`, and transitivity of `f4StabE0` on the unit
   sphere `S⁸ ⊂ J₂⁰(𝕆)` (`f4StabE0_transitive_sphere8`, `f4StabE0_transitive_j2UnitSphere`).
2. **Freudenthal Spectral Theorem** `compactF4_diagonalize_albert` on `J₃(𝕆)` via compactness
   maximization of `diagNormSq`, together with exact trace and norm-squared eigenvalue identities
   `compactF4_diagonalize_trace_and_normSq`.
3. **Transitivity of `CompactF4` on `CayleyPlane`** (`compactF4_transitive_cayleyPlane`), the
   orbit–stabilizer bijection `compactF4_cayleyPlane_quotient_equiv : CompactF4 ⧸ f4StabE0 ≃ CayleyPlane`,
   and explicit non-diagonal sanity checks.
-/

namespace EverythingIsALie.CompactLie.F4Weyl
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group EverythingIsALie.CompactLie.F4Group
noncomputable section

/-! ### 1. `j2ToO9` Orthonormal Basis Interface and Transitivity of `f4StabE0` on `S⁸` -/

/-- Orthonormal basis of `J₂⁰(𝕆) ≅ ℝ⁹` used by `j2ToO9`. -/
def j2BasisVec (i : Fin 9) : Vec27R :=
  Fin.cases ((1 / Real.sqrt 2) • ofAlbert (![0, 1, -1], 0, 0, 0)) (fun k => albertOff1 (Pi.single k 1)) i

private def diagBasisE0' : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1 / Real.sqrt 3, 2 / Real.sqrt 6, 0], ![1 / Real.sqrt 3, -(1 / Real.sqrt 6), 1 / Real.sqrt 2], ![1 / Real.sqrt 3, -(1 / Real.sqrt 6), -(1 / Real.sqrt 2)]]
private def qStabMat' : Mat27R := blockAlbertMat diagBasisE0' 1 1 1

private lemma qStabMat'_col_j2 (i : Fin 9) : qStabMat' *ᵥ Pi.single ⟨2 + i.1, by omega⟩ 1 = j2BasisVec i := by
  have hne (a b : Fin 27) (h : a.1 ≠ b.1) : (Pi.single b (1 : ℝ) : Vec27R) a = 0 :=
    Pi.single_eq_of_ne (fun he => h (congrArg Fin.val he)) _
  refine Fin.cases ?_ (fun k => ?_) i
  · apply albert_ext; rw [qStabMat', toAlbert_blockAlbertMat_mulVec, j2BasisVec, Fin.cases_zero, toAlbert_smul, toAlbert_ofAlbert]
    have h2 : toAlbert (Pi.single (2 : Fin 27) (1 : ℝ)) = (Pi.single 2 1, 0, 0, 0) :=
      Prod.ext (funext fun m => by fin_cases m <;> simp [toAlbert, albertEquiv])
        (Prod.ext (funext fun m => hne _ _ (by simp [albertEquiv]; omega))
          (Prod.ext (funext fun m => hne _ _ (by simp [albertEquiv]; omega))
            (funext fun m => hne _ _ (by simp [albertEquiv]; omega))))
    rw [show (⟨2 + (0 : Fin 9).1, by omega⟩ : Fin 27) = 2 from rfl, h2, Matrix.mulVec_zero]
    exact Prod.ext (funext fun m => by fin_cases m <;> (simp [diagBasisE0', Matrix.mulVec, dotProduct, Fin.sum_univ_three]; try ring)) (by simp)
  · apply albert_ext; rw [qStabMat', toAlbert_blockAlbertMat_mulVec, Matrix.one_mulVec, Matrix.one_mulVec, Matrix.one_mulVec,
      j2BasisVec, Fin.cases_succ, albertOff1, toAlbert_ofAlbert]
    have hd : (toAlbert (Pi.single (⟨2 + k.succ.1, by omega⟩ : Fin 27) (1 : ℝ))).1 = 0 :=
      funext fun m => hne _ _ (by simp [albertEquiv]; omega)
    rw [hd, Matrix.mulVec_zero]
    refine Prod.ext rfl (Prod.ext (funext fun m => ?_) (Prod.ext (funext fun m => ?_) (funext fun m => ?_)))
    · simp only [toAlbert, albertEquiv, Equiv.coe_fn_mk, Pi.single_apply, Fin.ext_iff]; congr 1; simp; omega
    · exact hne _ _ (by simp [albertEquiv]; omega)
    · exact hne _ _ (by simp [albertEquiv]; omega)

lemma j2ToO9_entry (g : f4StabE0) (i j : Fin 9) :
    (j2ToO9 g).1 i j = dotProduct (j2BasisVec i) (g.1.1.1 *ᵥ j2BasisVec j) := by
  change (qStabMat'ᵀ * g.1.1.1 * qStabMat') ⟨2 + i.1, by omega⟩ ⟨2 + j.1, by omega⟩ = _
  rw [← qStabMat'_col_j2 i, ← qStabMat'_col_j2 j]
  have h1 : (qStabMat'ᵀ * g.1.1.1 * qStabMat') ⟨2 + i.1, by omega⟩ ⟨2 + j.1, by omega⟩ =
      dotProduct (Pi.single ⟨2 + i.1, by omega⟩ 1) ((qStabMat'ᵀ * g.1.1.1 * qStabMat') *ᵥ Pi.single ⟨2 + j.1, by omega⟩ 1) := by
    simp [single_dotProduct]
  rw [h1, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

lemma j2BasisVec_dot (i j : Fin 9) : dotProduct (j2BasisVec i) (j2BasisVec j) = if i = j then 1 else 0 := by
  have h00 : dotProduct (j2BasisVec 0) (j2BasisVec 0) = 1 := by
    simp only [j2BasisVec, Fin.cases_zero, smul_dotProduct, dotProduct_smul, dotProduct_eq_albert,
      toAlbert_ofAlbert, dotProduct_zero, add_zero, smul_eq_mul]
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    rw [show dotProduct (![0, 1, -1] : Fin 3 → ℝ) ![0, 1, -1] = 2 by simp [dotProduct, Fin.sum_univ_three]; norm_num]
    field_simp; rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
  · simpa using h00
  · rw [dotProduct_eq_albert]; simp [j2BasisVec, albertOff1, toAlbert_smul, Ne.symm (Fin.succ_ne_zero b)]
  · rw [dotProduct_eq_albert]; simp [j2BasisVec, albertOff1, toAlbert_smul]
  · rw [dotProduct_eq_albert]; simp [j2BasisVec, albertOff1, Pi.single_apply, Fin.succ_inj, eq_comm]

lemma j2ToO9_blockAlbert {g : f4StabE0} {M₁ M₂ M₃ : Mat8R}
    (hg : g.1.1.1 = blockAlbertMat 1 M₁ M₂ M₃) :
    (j2ToO9 g).1 = Matrix.of fun i j : Fin 9 =>
      Fin.cases (Fin.cases (1 : ℝ) (fun _ => 0) j) (fun a => Fin.cases 0 (fun b => M₁ a b) j) i := by
  ext i j; rw [j2ToO9_entry, hg]; simp only [Matrix.of_apply]
  refine Fin.cases ?_ (fun a => ?_) i <;> refine Fin.cases ?_ (fun b => ?_) j
  · have hfix : blockAlbertMat 1 M₁ M₂ M₃ *ᵥ j2BasisVec 0 = j2BasisVec 0 := by
      simp only [j2BasisVec, Fin.cases_zero, Matrix.mulVec_smul]; congr 1; apply albert_ext
      simp only [toAlbert_blockAlbertMat_mulVec, toAlbert_ofAlbert, Matrix.one_mulVec, Matrix.mulVec_zero]
    rw [hfix, j2BasisVec_dot]; simp
  · simp only [j2BasisVec, Fin.cases_zero, Fin.cases_succ]
    rw [dotProduct_eq_albert, toAlbert_blockAlbertMat_mulVec]; simp [albertOff1, toAlbert_smul]
  · simp only [j2BasisVec, Fin.cases_zero, Fin.cases_succ, Matrix.mulVec_smul]
    rw [dotProduct_eq_albert, toAlbert_smul, toAlbert_blockAlbertMat_mulVec]; simp [albertOff1]
  · simp only [j2BasisVec, Fin.cases_succ]
    rw [dotProduct_eq_albert, toAlbert_blockAlbertMat_mulVec]; simp [albertOff1, single_dotProduct]

lemma j2ToO9_f4RealGivens12_e0 (θ : ℝ) :
    (j2ToO9 (f4RealGivens12 θ)).1 *ᵥ Pi.single 0 1 =
      Real.cos (2 * θ) • Pi.single 0 1 + Real.sin (2 * θ) • Pi.single 1 1 := by
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hr2 : Real.sqrt 2 ≠ 0 := by positivity
  have hact : (f4RealGivens12 θ).1.1.1 *ᵥ j2BasisVec 0 =
      Real.cos (2 * θ) • j2BasisVec 0 + Real.sin (2 * θ) • j2BasisVec 1 := by
    rw [f4RealGivens12_act]; apply albert_ext
    have hj1 : j2BasisVec 1 = albertOff1 octOne := rfl
    rw [hj1]; simp only [j2BasisVec, Fin.cases_zero, f4RealGivens12Act, toAlbert_add, toAlbert_smul, albertOff1,
      toAlbert_ofAlbert, Pi.smul_apply, smul_eq_mul, smul_zero, octConjR_zero, add_zero, zero_add,
      Real.cos_two_mul, Real.sin_two_mul]
    refine Prod.ext (funext fun k => ?_) (Prod.ext (funext fun m => ?_) (Prod.ext (by simp) (by simp)))
    · fin_cases k
      · simp
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val,
          Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_one, mul_neg, mul_zero, add_zero]
        field_simp; linear_combination -hcs
      · simp only [Fin.reduceFinMk, Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val,
          Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_one, mul_neg, mul_zero, add_zero]
        field_simp; linear_combination hcs
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_zero, zero_add,
        Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val, mul_one, mul_neg]
      field_simp; ring
  funext i; rw [Matrix.mulVec_single_one]; change (j2ToO9 (f4RealGivens12 θ)).1 i 0 = _
  rw [j2ToO9_entry, hact, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    j2BasisVec_dot, j2BasisVec_dot]
  fin_cases i <;> simp

/-- **Transitivity of `f4StabE0` on `S⁸ ⊂ ℝ⁹`:** every unit vector `v ∈ ℝ⁹` lies in the
`j2ToO9`-orbit of `e₀ ∈ ℝ⁹`. -/
theorem f4StabE0_transitive_sphere8 (v : Fin 9 → ℝ) (hv : dotProduct v v = 1) :
    ∃ g : f4StabE0, (j2ToO9 g).1 *ᵥ Pi.single 0 1 = v := by
  let u : OctR := fun k => v k.succ
  have hsq : v 0 ^ 2 + dotProduct u u = 1 := by
    have h := Fin.sum_univ_succ (fun i : Fin 9 => v i * v i); change dotProduct v v = _ at h
    rw [hv] at h; simpa [u, dotProduct, sq] using h.symm
  have hunn : 0 ≤ dotProduct u u := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  let r : ℝ := Real.sqrt (dotProduct u u)
  let θ : ℝ := Real.arccos (v 0) / 2
  have hcos : Real.cos (2 * θ) = v 0 := by
    rw [show 2 * θ = Real.arccos (v 0) by ring]; exact Real.cos_arccos (by nlinarith) (by nlinarith)
  have hsin : Real.sin (2 * θ) = r := by
    rw [show 2 * θ = Real.arccos (v 0) by ring, Real.sin_arccos, show 1 - v 0 ^ 2 = dotProduct u u by linarith]
  by_cases hu0 : dotProduct u u = 0
  · have hu : u = 0 := funext fun k => by
      have hle : u k * u k ≤ dotProduct u u := Finset.single_le_sum (f := fun j => u j * u j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ k)
      change u k = 0; nlinarith
    refine ⟨f4RealGivens12 θ, ?_⟩
    rw [j2ToO9_f4RealGivens12_e0, hcos, hsin, show r = 0 by simp [r, hu0], zero_smul, add_zero]
    funext i; refine Fin.cases (by simp) (fun k => ?_) i
    simpa [u] using (congrFun hu k).symm
  · have hpos : 0 < dotProduct u u := lt_of_le_of_ne hunn (Ne.symm hu0)
    have hr : 0 < r := Real.sqrt_pos.mpr hpos
    let w : OctR := r⁻¹ • u
    have hw : dotProduct w w = 1 := by
      simp only [w, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [show r⁻¹ * (r⁻¹ * dotProduct u u) = dotProduct u u / r ^ 2 by ring, Real.sq_sqrt hunn, div_self (ne_of_gt hpos)]
    refine ⟨spin8Left w hw * f4RealGivens12 θ, ?_⟩
    rw [map_mul]; change ((j2ToO9 (spin8Left w hw)).1 * (j2ToO9 (f4RealGivens12 θ)).1) *ᵥ Pi.single 0 1 = v
    rw [← Matrix.mulVec_mulVec, j2ToO9_f4RealGivens12_e0, hcos, hsin,
      j2ToO9_blockAlbert (g := spin8Left w hw) rfl, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    set M : Matrix (Fin 9) (Fin 9) ℝ := Matrix.of fun i j : Fin 9 =>
      Fin.cases (Fin.cases (1 : ℝ) (fun _ => 0) j) (fun a => Fin.cases 0 (fun b => octLeftMat w a b) j) i
    have hmul0 : M *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
      funext i; rw [Matrix.mulVec_single_one]; refine Fin.cases (by simp [M]) (fun _ => by simp [M]) i
    have hmul1 : M *ᵥ Pi.single 1 1 = Fin.cons 0 w := by
      funext i; rw [Matrix.mulVec_single_one]
      refine Fin.cases (by change Fin.cases (motive := fun _ => ℝ) 1 (fun _ => 0) (0 : Fin 8).succ = 0; exact Fin.cases_succ (0 : Fin 8)) (fun a => ?_) i
      change Fin.cases (motive := fun _ => ℝ) 0 (fun b => octLeftMat w a b) (0 : Fin 8).succ = w a
      simp only [Fin.cases_succ]
      have h1 := congrFun (octLeftMat_mulVec w octOne) a
      rw [octMulR_one_right] at h1; simpa [octOne, Matrix.mulVec_single_one] using h1
    rw [hmul0, hmul1]; funext i; refine Fin.cases (by simp) (fun k => ?_) i
    simp [w, u, mul_inv_cancel_left₀ (ne_of_gt hr)]

private lemma j2_orthonormal_expand {Y : Vec27R} (hY : Y ∈ j2TracelessSubspace) :
    Y = ∑ i : Fin 9, dotProduct (j2BasisVec i) Y • j2BasisVec i := by
  have hsum : ∀ (s : Finset (Fin 9)) (f : Fin 9 → Vec27R),
      toAlbert (∑ i ∈ s, f i) = (∑ i ∈ s, (toAlbert (f i)).1, ∑ i ∈ s, (toAlbert (f i)).2.1,
        ∑ i ∈ s, (toAlbert (f i)).2.2.1, ∑ i ∈ s, (toAlbert (f i)).2.2.2) := fun s => by
    induction s using Finset.induction_on with
    | empty => intro _; rfl
    | insert a s ha ih => intro f; rw [Finset.sum_insert ha, toAlbert_add, ih, Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
  have hv0 : dotProduct (j2BasisVec 0) Y = (1 / Real.sqrt 2) * ((toAlbert Y).1 1 - (toAlbert Y).1 2) := by
    rw [j2BasisVec, Fin.cases_zero, smul_dotProduct, dotProduct_eq_albert]
    simp only [toAlbert_ofAlbert, zero_dotProduct, add_zero, smul_eq_mul]
    rw [show dotProduct (![0, 1, -1] : Fin 3 → ℝ) (toAlbert Y).1 = (toAlbert Y).1 1 - (toAlbert Y).1 2 by
      simp [dotProduct, Fin.sum_univ_three]; ring]
  have hvk (k : Fin 8) : dotProduct (j2BasisVec k.succ) Y = (toAlbert Y).2.1 k := by
    rw [j2BasisVec, Fin.cases_succ, dotProduct_eq_albert]
    simp [albertOff1, single_dotProduct]
  apply albert_ext; rw [hsum]
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr2n : Real.sqrt 2 ≠ 0 := by positivity
  refine Prod.ext (funext fun m => ?_) (Prod.ext (funext fun k => ?_) (Prod.ext ?_ ?_))
  · rw [Fin.sum_univ_succ, hv0]
    simp only [Pi.add_apply, toAlbert_smul, j2BasisVec, Fin.cases_zero, Fin.cases_succ,
      albertOff1, toAlbert_ofAlbert, smul_zero, Pi.zero_apply, Finset.sum_const_zero, add_zero]
    fin_cases m
    · simpa using hY.1
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
      have h12 := hY.2.1; field_simp; rw [hr2]; linarith
    · simp only [Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul, Matrix.cons_val]
      have h12 := hY.2.1; field_simp; rw [hr2]; linarith
  · dsimp only; rw [Finset.sum_apply, Fin.sum_univ_succ]; simp_rw [hvk]
    simp only [toAlbert_smul, j2BasisVec, Fin.cases_zero, Fin.cases_succ,
      albertOff1, toAlbert_ofAlbert, smul_zero, Pi.zero_apply, zero_add, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k (fun j _ hjk => by simp [Pi.single_eq_of_ne (Ne.symm hjk)]) (fun h => (h (Finset.mem_univ k)).elim)]
    simp
  · simp only [Fin.sum_univ_succ, toAlbert_smul, j2BasisVec, Fin.cases_zero, Fin.cases_succ,
      albertOff1, toAlbert_ofAlbert, smul_zero, Finset.sum_const_zero, add_zero]; exact hY.2.2.1
  · simp only [Fin.sum_univ_succ, toAlbert_smul, j2BasisVec, Fin.cases_zero, Fin.cases_succ,
      albertOff1, toAlbert_ofAlbert, smul_zero, Finset.sum_const_zero, add_zero]; exact hY.2.2.2

/-- **Transitivity of `f4StabE0` on the unit sphere in `J₂⁰(𝕆)`:** every unit traceless
`X ∈ j2TracelessSubspace` can be mapped to `(1 / √2) • ofAlbert (![0, 1, -1], 0, 0, 0)`. -/
theorem f4StabE0_transitive_j2UnitSphere (X : Vec27R) (hX : X ∈ j2TracelessSubspace) (hnorm : dotProduct X X = 1) :
    ∃ g : f4StabE0, g.1.1.1 *ᵥ X = j2BasisVec 0 := by
  let v : Fin 9 → ℝ := fun i => dotProduct (j2BasisVec i) X
  have hdecomp : X = ∑ i : Fin 9, v i • j2BasisVec i := j2_orthonormal_expand hX
  have hv_norm : dotProduct v v = 1 := by
    have h1 : dotProduct X X = dotProduct v v := by
      conv_lhs => rw [hdecomp]
      rw [sum_dotProduct]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [dotProduct_sum, Finset.sum_eq_single i
        (fun j _ hji => by rw [smul_dotProduct, dotProduct_smul, j2BasisVec_dot, if_neg (Ne.symm hji)]; simp)
        (fun h => (h (Finset.mem_univ i)).elim), smul_dotProduct, dotProduct_smul, j2BasisVec_dot, if_pos rfl]
      simp [smul_eq_mul]
    rw [← h1]; exact hnorm
  obtain ⟨h, hh⟩ := f4StabE0_transitive_sphere8 v hv_norm
  have hh_vec : h.1.1.1 *ᵥ j2BasisVec 0 = X := by
    have hmem := f4StabE0_maps_j2Traceless h (X := j2BasisVec 0)
      ⟨by simp [j2BasisVec, toAlbert_smul], by simp [j2BasisVec, toAlbert_smul], by simp [j2BasisVec, toAlbert_smul], by simp [j2BasisVec, toAlbert_smul]⟩
    have hv_eq (i : Fin 9) : dotProduct (j2BasisVec i) (h.1.1.1 *ᵥ j2BasisVec 0) = v i := by
      rw [← j2ToO9_entry h i 0]; simpa [Matrix.mulVec_single_one] using congrFun hh i
    rw [j2_orthonormal_expand hmem]; simp_rw [hv_eq]; exact hdecomp.symm
  refine ⟨h⁻¹, ?_⟩
  change (h.1.1⁻¹).1 *ᵥ X = j2BasisVec 0
  rw [orth_inv_val h.1.1, ← hh_vec, Matrix.mulVec_mulVec, orth_t_mul h.1.1, Matrix.one_mulVec]

/-! ### 2. Freudenthal Spectral Theorem on `J₃(𝕆)` (`compactF4_diagonalize_albert`) -/

/-- Sum of squares of the three real diagonal entries of `X ∈ J₃(𝕆)`. -/
def diagNormSq (X : Vec27R) : ℝ := ∑ k : Fin 3, ((toAlbert X).1 k) ^ 2

private lemma continuous_diagNormSq_act (X : Vec27R) :
    Continuous (fun g : CompactF4 => diagNormSq (g.1.1 *ᵥ X)) := by
  unfold diagNormSq; refine continuous_finsetSum _ fun k _ => Continuous.pow ?_ 2
  change Continuous (fun g : CompactF4 => (g.1.1 *ᵥ X) (albertEquiv (Sum.inl k)))
  simp only [Matrix.mulVec, dotProduct]
  refine continuous_finsetSum _ fun j _ => Continuous.mul ?_ continuous_const
  exact (continuous_apply j).comp ((continuous_apply _).comp
    ((continuous_subtype_val : Continuous fun O : Matrix.orthogonalGroup (Fin 27) ℝ => O.1).comp continuous_subtype_val))

private lemma diagNormSq_givens12_increase {Y : Vec27R} {r : ℝ} (hr : 0 < r)
    (hu1 : (toAlbert Y).2.1 = r • octOne) :
    ∃ θ : ℝ, diagNormSq ((f4RealGivens12 θ).1.1.1 *ᵥ Y) = diagNormSq Y + r ^ 2 := by
  set a := (toAlbert Y).1 0; set b := (toAlbert Y).1 1; set d := (toAlbert Y).1 2
  let v₀ : ℝ := (b - d) / Real.sqrt 2
  have hD2_pos : 0 < v₀ ^ 2 + r ^ 2 := by positivity
  let D : ℝ := Real.sqrt (v₀ ^ 2 + r ^ 2)
  have hD_pos : 0 < D := Real.sqrt_pos.mpr hD2_pos
  have hD_sq : D ^ 2 = v₀ ^ 2 + r ^ 2 := Real.sq_sqrt (le_of_lt hD2_pos)
  have hv_le : (v₀ / D) ^ 2 ≤ 1 := by
    rw [div_pow, div_le_one (pow_pos hD_pos 2), hD_sq]; linarith [sq_nonneg r]
  have hv_bd : -1 ≤ v₀ / D ∧ v₀ / D ≤ 1 := abs_le.mp (by nlinarith [sq_abs (v₀ / D)])
  let θ : ℝ := -(Real.arccos (v₀ / D)) / 2
  have hcos : Real.cos (2 * θ) = v₀ / D := by
    rw [show 2 * θ = -Real.arccos (v₀ / D) by ring, Real.cos_neg]; exact Real.cos_arccos hv_bd.1 hv_bd.2
  have hsin : Real.sin (2 * θ) = -(r / D) := by
    rw [show 2 * θ = -Real.arccos (v₀ / D) by ring, Real.sin_neg, Real.sin_arccos]
    congr 1; rw [show 1 - (v₀ / D) ^ 2 = (r / D) ^ 2 by field_simp [ne_of_gt hD_pos]; linarith [hD_sq],
      Real.sqrt_sq (le_of_lt (div_pos hr hD_pos))]
  refine ⟨θ, ?_⟩
  rw [diagNormSq, diagNormSq, Fin.sum_univ_three, Fin.sum_univ_three, f4RealGivens12_act]
  simp only [f4RealGivens12Act, toAlbert_ofAlbert, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    hu1, Pi.smul_apply, octOne, Pi.single_eq_same, smul_eq_mul, mul_one]
  set c := Real.cos θ; set s := Real.sin θ
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hc2 : c ^ 2 - s ^ 2 = v₀ / D := by
    have h := Real.cos_two_mul θ; rw [hcos] at h; linear_combination -hcs - h
  have hs2 : 2 * c * s = -(r / D) := by rw [Real.sin_two_mul] at hsin; linarith
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set x := c ^ 2 * b + s ^ 2 * d - c * s * Real.sqrt 2 * r
  set y := s ^ 2 * b + c ^ 2 * d + c * s * Real.sqrt 2 * r
  have hsum : x + y = b + d := by simp only [x, y]; linear_combination (b + d) * hcs
  have hv0 : v₀ * Real.sqrt 2 = b - d := div_mul_cancel₀ _ (by positivity)
  have hdiff : x - y = Real.sqrt 2 * D := by
    have h1 : x - y = (c ^ 2 - s ^ 2) * (b - d) - (2 * c * s) * (Real.sqrt 2 * r) := by simp only [x, y]; ring
    rw [h1, hc2, hs2]; field_simp [ne_of_gt hD_pos]; rw [← hv0, hD_sq]; ring
  have hsq_bd : x ^ 2 + y ^ 2 = b ^ 2 + d ^ 2 + r ^ 2 := by
    have hxy : 2 * (x ^ 2 + y ^ 2) = (x + y) ^ 2 + (x - y) ^ 2 := by ring
    rw [hsum, hdiff, mul_pow, hr2, hD_sq] at hxy
    have hv0sq : 2 * v₀ ^ 2 = (b - d) ^ 2 := by rw [← hv0, mul_pow, hr2]; ring
    linarith [hxy, hv0sq]
  change a ^ 2 + x ^ 2 + y ^ 2 = a ^ 2 + b ^ 2 + d ^ 2 + r ^ 2; linarith [hsq_bd]

lemma toAlbert_s3ToF4_eq (π : Equiv.Perm (Fin 3)) (X : Vec27R) :
    let a := toAlbert X; let u : Fin 3 → OctR := ![a.2.1, a.2.2.1, a.2.2.2]
    let f : OctR → OctR := if Equiv.Perm.sign π = 1 then id else octConjR
    toAlbert ((s3ToF4 π).1.1 *ᵥ X) = (fun k => a.1 (π.symm k), f (u (π.symm 0)), f (u (π.symm 1)), f (u (π.symm 2))) := by
  rw [s3ToF4_act]; exact toAlbert_ofAlbert _

private lemma diagNormSq_s3ToF4 (π : Equiv.Perm (Fin 3)) (Y : Vec27R) :
    diagNormSq ((s3ToF4 π).1.1 *ᵥ Y) = diagNormSq Y := by
  rw [diagNormSq, diagNormSq]
  have h1 : ∀ k : Fin 3, ((toAlbert ((s3ToF4 π).1.1 *ᵥ Y)).1 k) ^ 2 = ((toAlbert Y).1 (π.symm k)) ^ 2 := fun k => by
    rw [toAlbert_s3ToF4_eq]
  simp_rw [h1]; exact Equiv.sum_comp π.symm (fun k => ((toAlbert Y).1 k) ^ 2)

private lemma exists_compactF4_diag_zero_off (X : Vec27R) :
    ∃ (g : CompactF4) (d : Fin 3 → ℝ), g.1.1 *ᵥ X = ofAlbert (d, 0, 0, 0) := by
  obtain ⟨g₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty (continuous_diagNormSq_act X).continuousOn
  have hu1_zero : ∀ h : CompactF4, diagNormSq (h.1.1 *ᵥ X) = diagNormSq (g₀.1.1 *ᵥ X) → (toAlbert (h.1.1 *ᵥ X)).2.1 = 0 := by
    intro h hEq; by_contra hne
    set Z := h.1.1 *ᵥ X; set u₁ := (toAlbert Z).2.1
    have hpos : 0 < dotProduct u₁ u₁ := by
      obtain ⟨k, hk⟩ : ∃ k : Fin 8, u₁ k ≠ 0 := by by_contra hall; push Not at hall; exact hne (funext hall)
      exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩
    let r : ℝ := Real.sqrt (dotProduct u₁ u₁)
    have hr : 0 < r := Real.sqrt_pos.mpr hpos
    let w : OctR := r⁻¹ • octConjR u₁
    have hw : dotProduct w w = 1 := by
      simp only [w, smul_dotProduct, dotProduct_smul, dot_octConjR, smul_eq_mul]
      rw [show r⁻¹ * (r⁻¹ * dotProduct u₁ u₁) = dotProduct u₁ u₁ / r ^ 2 by ring, Real.sq_sqrt (le_of_lt hpos), div_self (ne_of_gt hpos)]
    let Z₁ : Vec27R := (spin8Left w hw).1.1.1 *ᵥ Z
    have hZ1_diag : diagNormSq Z₁ = diagNormSq Z := by simp [diagNormSq, Z₁, toAlbert_spin8Left]
    have hZ1_u1 : (toAlbert Z₁).2.1 = r • octOne := by
      rw [show Z₁ = (spin8Left w hw).1.1.1 *ᵥ Z from rfl, toAlbert_spin8Left]
      change octMulR (r⁻¹ • octConjR u₁) u₁ = r • octOne
      rw [octMulR_smul_left, octMulR_conj_self, smul_smul]; congr 1
      rw [show r⁻¹ * dotProduct u₁ u₁ = dotProduct u₁ u₁ / r by ring, ← Real.sq_sqrt (le_of_lt hpos), sq, mul_div_cancel_right₀ _ (ne_of_gt hr)]
    obtain ⟨θ, hθ⟩ := diagNormSq_givens12_increase hr hZ1_u1
    have hle : diagNormSq (((f4RealGivens12 θ).1 * (spin8Left w hw).1 * h).1.1 *ᵥ X) ≤ diagNormSq (g₀.1.1 *ᵥ X) :=
      hmax (Set.mem_univ _)
    have hact : ((f4RealGivens12 θ).1 * (spin8Left w hw).1 * h).1.1 *ᵥ X = (f4RealGivens12 θ).1.1.1 *ᵥ Z₁ := by
      change ((f4RealGivens12 θ).1.1.1 * (spin8Left w hw).1.1.1 * h.1.1) *ᵥ X = _
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hact, hθ, hZ1_diag, hEq] at hle; nlinarith [sq_pos_of_pos hr]
  have h1 : (toAlbert (g₀.1.1 *ᵥ X)).2.1 = 0 := hu1_zero g₀ rfl
  have h2 : (toAlbert (g₀.1.1 *ᵥ X)).2.2.1 = 0 := by
    have hz := hu1_zero (s3ToF4 (Equiv.swap 0 1) * g₀) (by
      change diagNormSq (((s3ToF4 (Equiv.swap 0 1)).1.1 * g₀.1.1) *ᵥ X) = _
      rw [← Matrix.mulVec_mulVec, diagNormSq_s3ToF4])
    change (toAlbert (((s3ToF4 (Equiv.swap 0 1)).1.1 * g₀.1.1) *ᵥ X)).2.1 = 0 at hz
    rw [← Matrix.mulVec_mulVec, toAlbert_s3ToF4_eq] at hz
    have hsign : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 := by decide
    have hsym : (Equiv.swap (0 : Fin 3) 1).symm 0 = 1 := by decide
    have hc : octConjR (toAlbert (g₀.1.1 *ᵥ X)).2.2.1 = 0 := by
      simpa [hsign, show (-1 : ℤˣ) ≠ 1 by decide, hsym] using hz
    simpa [octConjR_conj] using congrArg octConjR hc
  have h3 : (toAlbert (g₀.1.1 *ᵥ X)).2.2.2 = 0 := by
    have hz := hu1_zero (s3ToF4 (Equiv.swap 0 2) * g₀) (by
      change diagNormSq (((s3ToF4 (Equiv.swap 0 2)).1.1 * g₀.1.1) *ᵥ X) = _
      rw [← Matrix.mulVec_mulVec, diagNormSq_s3ToF4])
    change (toAlbert (((s3ToF4 (Equiv.swap 0 2)).1.1 * g₀.1.1) *ᵥ X)).2.1 = 0 at hz
    rw [← Matrix.mulVec_mulVec, toAlbert_s3ToF4_eq] at hz
    have hsign : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 2) = -1 := by decide
    have hsym : (Equiv.swap (0 : Fin 3) 2).symm 0 = 2 := by decide
    have hc : octConjR (toAlbert (g₀.1.1 *ᵥ X)).2.2.2 = 0 := by
      simpa [hsign, show (-1 : ℤˣ) ≠ 1 by decide, hsym] using hz
    simpa [octConjR_conj] using congrArg octConjR hc
  exact ⟨g₀, (toAlbert (g₀.1.1 *ᵥ X)).1, albert_ext <| by rw [toAlbert_ofAlbert]; exact Prod.ext rfl (Prod.ext h1 (Prod.ext h2 h3))⟩

private lemma exists_perm_sort3 (d : Fin 3 → ℝ) :
    ∃ π : Equiv.Perm (Fin 3), d (π.symm 0) ≥ d (π.symm 1) ∧ d (π.symm 1) ≥ d (π.symm 2) := by
  have h1 : (1 : Equiv.Perm (Fin 3)).symm 0 = 0 ∧ (1 : Equiv.Perm (Fin 3)).symm 1 = 1 ∧ (1 : Equiv.Perm (Fin 3)).symm 2 = 2 := by decide
  have hs12 : (Equiv.swap (1 : Fin 3) 2).symm 0 = 0 ∧ (Equiv.swap (1 : Fin 3) 2).symm 1 = 2 ∧ (Equiv.swap (1 : Fin 3) 2).symm 2 = 1 := by decide
  have hs01 : (Equiv.swap (0 : Fin 3) 1).symm 0 = 1 ∧ (Equiv.swap (0 : Fin 3) 1).symm 1 = 0 ∧ (Equiv.swap (0 : Fin 3) 1).symm 2 = 2 := by decide
  have hs02 : (Equiv.swap (0 : Fin 3) 2).symm 0 = 2 ∧ (Equiv.swap (0 : Fin 3) 2).symm 1 = 1 ∧ (Equiv.swap (0 : Fin 3) 2).symm 2 = 0 := by decide
  have hc1 : (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2).symm 0 = 2 ∧ (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2).symm 1 = 0 ∧ (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2).symm 2 = 1 := by decide
  have hc2 : (Equiv.swap (0 : Fin 3) 2 * Equiv.swap 1 2).symm 0 = 1 ∧ (Equiv.swap (0 : Fin 3) 2 * Equiv.swap 1 2).symm 1 = 2 ∧ (Equiv.swap (0 : Fin 3) 2 * Equiv.swap 1 2).symm 2 = 0 := by decide
  by_cases h01 : d 0 ≥ d 1
  · by_cases h12 : d 1 ≥ d 2
    · exact ⟨1, by rw [h1.1, h1.2.1]; exact h01, by rw [h1.2.1, h1.2.2]; exact h12⟩
    · by_cases h02 : d 0 ≥ d 2
      · exact ⟨Equiv.swap 1 2, by rw [hs12.1, hs12.2.1]; exact h02, by rw [hs12.2.1, hs12.2.2]; linarith⟩
      · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2, by rw [hc1.1, hc1.2.1]; linarith, by rw [hc1.2.1, hc1.2.2]; exact h01⟩
  · by_cases h02 : d 0 ≥ d 2
    · exact ⟨Equiv.swap 0 1, by rw [hs01.1, hs01.2.1]; linarith, by rw [hs01.2.1, hs01.2.2]; exact h02⟩
    · by_cases h12 : d 1 ≥ d 2
      · exact ⟨Equiv.swap 0 2 * Equiv.swap 1 2, by rw [hc2.1, hc2.2.1]; exact h12, by rw [hc2.2.1, hc2.2.2]; linarith⟩
      · exact ⟨Equiv.swap 0 2, by rw [hs02.1, hs02.2.1]; linarith, by rw [hs02.2.1, hs02.2.2]; linarith⟩

/-- **Freudenthal Spectral Theorem on `J₃(𝕆)`:** every element `X ∈ J₃(𝕆)` is `CompactF4`-conjugate
to a sorted real diagonal element `ofAlbert (λ, 0, 0, 0)` with `λ 0 ≥ λ 1 ≥ λ 2`. -/
theorem compactF4_diagonalize_albert (X : Vec27R) :
    ∃ (g : CompactF4) (lam : Fin 3 → ℝ),
      g.1.1 *ᵥ X = ofAlbert (lam, 0, 0, 0) ∧ lam 0 ≥ lam 1 ∧ lam 1 ≥ lam 2 := by
  obtain ⟨g₀, d, hg₀⟩ := exists_compactF4_diag_zero_off X
  obtain ⟨π, h01, h12⟩ := exists_perm_sort3 d
  refine ⟨s3ToF4 π * g₀, fun k => d (π.symm k), ?_, h01, h12⟩
  change ((s3ToF4 π).1.1 * g₀.1.1) *ᵥ X = _
  rw [← Matrix.mulVec_mulVec, hg₀]; apply albert_ext
  rw [toAlbert_s3ToF4_eq, toAlbert_ofAlbert, toAlbert_ofAlbert]
  have hz (m : Fin 3) : (![0, 0, 0] : Fin 3 → OctR) m = 0 := by fin_cases m <;> rfl
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> (dsimp only; split_ifs <;> simp [hz])

/-- Trace and squared-norm eigenvalue identities for any `CompactF4`-diagonalization of `X ∈ J₃(𝕆)`. -/
theorem compactF4_diagonalize_trace_and_normSq {X : Vec27R} {g : CompactF4} {lam : Fin 3 → ℝ}
    (hdiag : g.1.1 *ᵥ X = ofAlbert (lam, 0, 0, 0)) :
    albertTrace X = ∑ k : Fin 3, lam k ∧ dotProduct X X = ∑ k : Fin 3, (lam k) ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [← compactF4_preserve_trace g X, hdiag]; simp [albertTrace, Fin.sum_univ_three]
  · rw [← orth_dot g.1 X X, hdiag, dotProduct_eq_albert]; simp [dotProduct, sq]

/-! ### 3. Transitivity of `CompactF4` on `CayleyPlane` (`𝕆ℙ² ≃ F₄ / Spin(9)`) -/

/-- **Transitivity of `CompactF4` on the Cayley Projective Plane `𝕆ℙ²`:**
every primitive idempotent `P ∈ CayleyPlane` is mapped to `albertE 0` by some `g ∈ CompactF4`. -/
theorem compactF4_transitive_cayleyPlane (P : Vec27R) (hP : P ∈ CayleyPlane) :
    ∃ g : CompactF4, g.1.1 *ᵥ P = albertE 0 := by
  obtain ⟨g, lam, hdiag, h01, h12⟩ := compactF4_diagonalize_albert P
  have hgP : g.1.1 *ᵥ P ∈ CayleyPlane := compactF4_maps_cayleyPlane g hP
  rw [hdiag] at hgP
  have hidem (k : Fin 3) : lam k = 0 ∨ lam k = 1 := by
    have hk := congrArg (fun Z => (toAlbert Z).1 k) hgP.1
    simp only [albertMul, toAlbert_ofAlbert, dotProduct_zero, add_zero, zero_div] at hk
    have hsq : lam k * lam k = lam k := by fin_cases k <;> simpa using hk
    rcases mul_eq_zero.mp (by linarith : lam k * (lam k - 1) = 0) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have htr : lam 0 + lam 1 + lam 2 = 1 := by simpa [albertTrace] using hgP.2
  have hvals : lam 0 = 1 ∧ lam 1 = 0 ∧ lam 2 = 0 := by
    rcases hidem 0 with h0 | h0 <;> rcases hidem 1 with h1 | h1 <;> rcases hidem 2 with h2 | h2 <;>
      first | exact ⟨h0, h1, h2⟩ | linarith
  refine ⟨g, ?_⟩; rw [hdiag]; apply albert_ext
  exact Prod.ext (funext fun k => by fin_cases k <;> simp [albertE, hvals]) (by simp [albertE])

/-- **Orbit–Stabilizer Bijection `𝕆ℙ² ≃ F₄ / Spin(9)` (`CompactF4 ⧸ f4StabE0 ≃ CayleyPlane`).** -/
def compactF4_cayleyPlane_quotient_equiv : CompactF4 ⧸ f4StabE0 ≃ CayleyPlane :=
  Equiv.ofBijective
    (Quotient.lift (fun g : CompactF4 => (⟨g.1.1 *ᵥ albertE 0, compactF4_maps_cayleyPlane g (albertE_mem_cayleyPlane 0)⟩ : CayleyPlane))
      fun g₁ g₂ hrel => Subtype.ext <| by
        have hmem : g₁⁻¹ * g₂ ∈ f4StabE0 := QuotientGroup.leftRel_apply.mp hrel
        have hfix : (g₁⁻¹ * g₂).1.1 *ᵥ albertE 0 = albertE 0 := hmem
        have hmul := congrArg (fun v => g₁.1.1 *ᵥ v) hfix
        change g₁.1.1 *ᵥ (((g₁.1⁻¹).1 * g₂.1.1) *ᵥ albertE 0) = g₁.1.1 *ᵥ albertE 0 at hmul
        rw [orth_inv_val g₁.1, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, orth_mul_t g₁.1, Matrix.one_mul] at hmul
        exact hmul.symm)
    ⟨fun q₁ q₂ h => Quotient.inductionOn₂ q₁ q₂ (fun g₁ g₂ heq => Quotient.sound <| QuotientGroup.leftRel_apply.mpr <| by
        have hE : g₁.1.1 *ᵥ albertE 0 = g₂.1.1 *ᵥ albertE 0 := congrArg Subtype.val heq
        change ((g₁.1⁻¹).1 * g₂.1.1) *ᵥ albertE 0 = albertE 0
        rw [orth_inv_val g₁.1, ← Matrix.mulVec_mulVec, ← hE, Matrix.mulVec_mulVec, orth_t_mul g₁.1, Matrix.one_mulVec]) h,
     fun ⟨P, hP⟩ => by
       obtain ⟨g, hg⟩ := compactF4_transitive_cayleyPlane P hP
       refine ⟨Quotient.mk _ g⁻¹, Subtype.ext ?_⟩
       change (g.1⁻¹).1 *ᵥ albertE 0 = P
       rw [orth_inv_val g.1, ← hg, Matrix.mulVec_mulVec, orth_t_mul g.1, Matrix.one_mulVec]⟩

/-- Concrete sanity check: `cayleyPlaneOffDiag` is mapped to `albertE 0` by `CompactF4`. -/
theorem cayleyPlaneOffDiag_to_albertE0 :
    ∃ g : CompactF4, g.1.1 *ᵥ cayleyPlaneOffDiag = albertE 0 :=
  compactF4_transitive_cayleyPlane cayleyPlaneOffDiag cayleyPlane_sanity.2

end
end EverythingIsALie.CompactLie.F4Weyl
