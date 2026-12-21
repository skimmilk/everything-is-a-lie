/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.F4.CartanConjugacy

/-!
# Unconditional Closed Dominant Weyl-Chamber Uniqueness, Chevalley Restriction, and Exact Dual-Coxeter Killing Form for Compact `F₄`

Builds on `CompactF4CartanConjugacy` to prove:
1. **Normalizer-to-Weyl (`f4_normalizer_induces_weyl`):** every `g ∈ CompactF4` stabilizing
   `range f4OfCartan` induces an element of `W(F₄)` (`|W(F₄)| = 1152`) via the 27D short-root
   weight lattice of `J₃(𝕆)`.
2. **Exact Cartan Orbit Classification (`f4_conj_cartan_iff_weyl`):** via
   `HuntCartanConjugacy.hunt_variational_subalgebra` on the centralizer, two arbitrary Cartan
   vectors (regular or singular) are `CompactF4`-conjugate iff they lie in the same `W(F₄)`-orbit.
3. **Unconditional Closed Dominant Uniqueness & Chevalley Restriction:** every `D ∈ F4LieAlg`
   is `CompactF4`-conjugate to a unique vector in the closed dominant `F₄` Weyl chamber
   (`f4_exists_unique_dominant_cartan`), yielding Chevalley restriction injectivity.
4. **Exact Dual-Coxeter Killing Form (`2 h∨(F₄) = 18`):** for all `X, Y ∈ F4LieAlg`,
   `Tr₅₂(ad X · ad Y) = 3 * Tr₂₇(X · Y) = 3 * Tr₂₆(X₂₆ · Y₂₆) = -18 ⟨X, Y⟩₅₂`,
   packaged into `compact_f4_cartan_conjugacy_master`.
-/

namespace EverythingIsALie.CompactLie.F4Group
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group EverythingIsALie.CompactLie.F4Weyl
noncomputable section

/-! ### 1. 27D Short-Root Weights, Normalizer-to-Weyl, Full Orbit Classification & Dominant Uniqueness -/

private def f4Weight27 (idx : Fin 27) : Fin 4 → ℝ :=
  match albertEquiv.symm idx with
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl i) => Pi.single ⟨i.val / 2, by omega⟩ 1
  | Sum.inr (Sum.inr (Sum.inl i)) =>
      match i.val / 2 with
      | 0 => ![-(1 / 2), 1 / 2, 1 / 2, 1 / 2]
      | 1 => ![-(1 / 2), 1 / 2, -(1 / 2), -(1 / 2)]
      | 2 => ![-(1 / 2), -(1 / 2), 1 / 2, -(1 / 2)]
      | _ => ![-(1 / 2), -(1 / 2), -(1 / 2), 1 / 2]
  | Sum.inr (Sum.inr (Sum.inr i)) =>
      match i.val / 2 with
      | 0 => ![-(1 / 2), -(1 / 2), -(1 / 2), -(1 / 2)]
      | 1 => ![1 / 2, 1 / 2, -(1 / 2), -(1 / 2)]
      | 2 => ![1 / 2, -(1 / 2), 1 / 2, -(1 / 2)]
      | _ => ![1 / 2, -(1 / 2), -(1 / 2), 1 / 2]

private lemma f4OfCartan_sq_single (ψ : Fin 4 → ℝ) (idx : Fin 27) :
    ((f4OfCartan ψ).1 * (f4OfCartan ψ).1) *ᵥ Pi.single idx 1 = -((dotProduct (f4Weight27 idx) ψ) ^ 2) • Pi.single idx 1 := by
  have hj2 (a : Fin 4 → ℝ) (i : Fin 8) : ((jMat8 a).1 * (jMat8 a).1) *ᵥ Pi.single i 1 = -(a ⟨i.val / 2, by omega⟩ ^ 2) • Pi.single i 1 := by
    apply toC4_injective; rw [← Matrix.mulVec_mulVec, jMat8_val, toC4_jMat8Raw_mulVec, toC4_jMat8Raw_mulVec]
    have hsm (c : ℝ) (u : OctR) : toC4 (c • u) = (c : ℂ) • toC4 u := funext fun k => by fin_cases k <;> exact Complex.ext (by simp [toC4]) (by simp [toC4])
    rw [hsm]; funext k
    have hre (r : ℝ) : ((r : ℂ) ^ 2).re = r ^ 2 := by rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have him (r : ℝ) : ((r : ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_pow, Complex.ofReal_im]
    fin_cases i <;> fin_cases k <;> (apply Complex.ext <;> simp [toC4, hre, him] <;> ring)
  have hsingle : ∀ s : Fin 3 ⊕ (Fin 8 ⊕ (Fin 8 ⊕ Fin 8)),
      ((f4OfCartan ψ).1 * (f4OfCartan ψ).1) *ᵥ Pi.single (albertEquiv s) 1 =
        -((dotProduct (f4Weight27 (albertEquiv s)) ψ) ^ 2) • Pi.single (albertEquiv s) 1 := fun s => by
    rw [f4OfCartan_val, blockAlbertMat_mul, mul_zero]; apply albert_ext
    have hs1 (k : Fin 3) : toAlbert (Pi.single (albertEquiv (Sum.inl k)) (1 : ℝ)) = (Pi.single k 1, 0, 0, 0) :=
      Prod.ext (funext fun _ => by simp [toAlbert, Pi.single_apply]) (Prod.ext (funext fun _ => by simp [toAlbert]) (Prod.ext (funext fun _ => by simp [toAlbert]) (funext fun _ => by simp [toAlbert])))
    have hs2 (i : Fin 8) : toAlbert (Pi.single (albertEquiv (Sum.inr (Sum.inl i))) (1 : ℝ)) = (0, Pi.single i 1, 0, 0) :=
      Prod.ext (funext fun _ => by simp [toAlbert]) (Prod.ext (funext fun _ => by simp [toAlbert, Pi.single_apply]) (Prod.ext (funext fun _ => by simp [toAlbert]) (funext fun _ => by simp [toAlbert])))
    have hs3 (i : Fin 8) : toAlbert (Pi.single (albertEquiv (Sum.inr (Sum.inr (Sum.inl i)))) (1 : ℝ)) = (0, 0, Pi.single i 1, 0) :=
      Prod.ext (funext fun _ => by simp [toAlbert]) (Prod.ext (funext fun _ => by simp [toAlbert]) (Prod.ext (funext fun _ => by simp [toAlbert, Pi.single_apply]) (funext fun _ => by simp [toAlbert])))
    have hs4 (i : Fin 8) : toAlbert (Pi.single (albertEquiv (Sum.inr (Sum.inr (Sum.inr i)))) (1 : ℝ)) = (0, 0, 0, Pi.single i 1) :=
      Prod.ext (funext fun _ => by simp [toAlbert]) (Prod.ext (funext fun _ => by simp [toAlbert]) (Prod.ext (funext fun _ => by simp [toAlbert]) (funext fun _ => by simp [toAlbert, Pi.single_apply])))
    rcases s with k | i | i | i
    · rw [toAlbert_blockAlbertMat_mulVec, toAlbert_smul, hs1, Matrix.zero_mulVec, Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]
      simp [f4Weight27]
    · simp only [toAlbert_blockAlbertMat_mulVec, toAlbert_smul, hs2, Matrix.mulVec_zero, hj2, smul_zero, f4Weight27, Equiv.symm_apply_apply]
      congr 1; simp [single_dotProduct]
    · simp only [toAlbert_blockAlbertMat_mulVec, toAlbert_smul, hs3, Matrix.mulVec_zero, hj2, smul_zero, f4Weight27, Equiv.symm_apply_apply]
      congr 1; congr 1; congr 1; fin_cases i <;> (simp [f4Ang2SO8, f4Ang2, f4SO8ToTorus, dotProduct, Fin.sum_univ_four]; ring)
    · simp only [toAlbert_blockAlbertMat_mulVec, toAlbert_smul, hs4, Matrix.mulVec_zero, hj2, smul_zero, f4Weight27, Equiv.symm_apply_apply]
      congr 1; congr 1; congr 1; fin_cases i <;> (simp [f4Ang3SO8, f4Ang3, f4SO8ToTorus, dotProduct, Fin.sum_univ_four]; ring)
  simpa using hsingle (albertEquiv.symm idx)

private lemma eq_or_neg_of_dot_sq_eq {a b : Fin 4 → ℝ} (h : ∀ ψ : Fin 4 → ℝ, (dotProduct a ψ) ^ 2 = (dotProduct b ψ) ^ 2) :
    a = b ∨ a = -b := by
  by_contra hne; push Not at hne
  let u := a - b; let v := a + b
  have hu : u ≠ 0 := sub_ne_zero.mpr hne.1
  have hv : v ≠ 0 := fun h0 => hne.2 (eq_neg_of_add_eq_zero_left h0)
  have hprod (ψ : Fin 4 → ℝ) : dotProduct u ψ * dotProduct v ψ = 0 := by
    have hψ := h ψ; simp only [u, v, sub_dotProduct, add_dotProduct]; nlinarith
  have hdotpos (w : Fin 4 → ℝ) (hw : w ≠ 0) : 0 < dotProduct w w := by
    have hge : 0 ≤ dotProduct w w := Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)
    refine lt_of_le_of_ne hge fun h0 => hw <| funext fun i => mul_self_eq_zero.mp <|
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (w j)).mp h0.symm i (Finset.mem_univ i)
  have huu := hdotpos u hu; have hvv := hdotpos v hv
  have huv : dotProduct v u = 0 := (mul_eq_zero.mp (hprod u)).resolve_left (ne_of_gt huu)
  have hvu : dotProduct u v = 0 := by rw [dotProduct_comm]; exact huv
  have hsum := hprod (u + v)
  rw [dotProduct_add u u v, dotProduct_add v u v, hvu, huv, add_zero, zero_add] at hsum
  exact ne_of_gt (mul_pos huu hvv) hsum

private lemma f4Weight27_twice_mem_lattice (i : Fin 27) : ∃ c : Fin 4 → ℤ, (2 : ℝ) • f4Weight27 i = f4PMatR *ᵥ fun k => (c k : ℝ) := by
  have h : ∀ s : Fin 3 ⊕ (Fin 8 ⊕ (Fin 8 ⊕ Fin 8)), ∃ c : Fin 4 → ℤ, (2 : ℝ) • f4Weight27 (albertEquiv s) = f4PMatR *ᵥ fun k => (c k : ℝ) := fun s => by
    rcases s with k | i | i | i
    · exact ⟨0, by ext j; fin_cases j <;> simp [f4Weight27, f4PMatR, Matrix.mulVec, dotProduct]⟩
    · fin_cases i
      · exact ⟨![2, -1, -1, -1], by ext j; fin_cases j <;> (simp [f4Weight27, f4PMatR, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try norm_num)⟩
      · exact ⟨![2, -1, -1, -1], by ext j; fin_cases j <;> (simp [f4Weight27, f4PMatR, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try norm_num)⟩
      · exact ⟨![0, 1, 0, 0], by ext j; fin_cases j <;> (simp [f4Weight27, f4PMatR, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try norm_num)⟩
      · exact ⟨![0, 1, 0, 0], by ext j; fin_cases j <;> (simp [f4Weight27, f4PMatR, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try norm_num)⟩
      · exact ⟨![0, 0, 1, 0], by ext j; fin_cases j <;> (simp [f4Weight27, f4PMatR, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try norm_num)⟩
      · exact ⟨![0, 0, 1, 0], by ext j; fin_cases j <;> (simp [f4Weight27, f4PMatR, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try norm_num)⟩
      · exact ⟨![0, 0, 0, 1], by ext j; fin_cases j <;> (simp [f4Weight27, f4PMatR, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try norm_num)⟩
      · exact ⟨![0, 0, 0, 1], by ext j; fin_cases j <;> (simp [f4Weight27, f4PMatR, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try norm_num)⟩
    · fin_cases i
      · exact ⟨![-1, 1, 1, 1], by ext j; fin_cases j <;> (simp [f4Weight27, f4PMatR, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try norm_num)⟩
      · exact ⟨![-1, 1, 1, 1], by ext j; fin_cases j <;> (simp [f4Weight27, f4PMatR, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try norm_num)⟩
      · exact ⟨![-1, 1, 0, 0], by ext j; fin_cases j <;> (simp [f4Weight27, f4PMatR, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try norm_num)⟩
      · exact ⟨![-1, 1, 0, 0], by ext j; fin_cases j <;> (simp [f4Weight27, f4PMatR, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try norm_num)⟩
      · exact ⟨![-1, 0, 1, 0], by ext j; fin_cases j <;> (simp [f4Weight27, f4PMatR, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try norm_num)⟩
      · exact ⟨![-1, 0, 1, 0], by ext j; fin_cases j <;> (simp [f4Weight27, f4PMatR, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try norm_num)⟩
      · exact ⟨![-1, 0, 0, 1], by ext j; fin_cases j <;> (simp [f4Weight27, f4PMatR, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try norm_num)⟩
      · exact ⟨![-1, 0, 0, 1], by ext j; fin_cases j <;> (simp [f4Weight27, f4PMatR, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try norm_num)⟩
    · fin_cases i
      · exact ⟨![-1, 0, 0, 0], by ext j; fin_cases j <;> (simp [f4Weight27, f4PMatR, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try norm_num)⟩
      · exact ⟨![-1, 0, 0, 0], by ext j; fin_cases j <;> (simp [f4Weight27, f4PMatR, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try norm_num)⟩
      · exact ⟨![1, 0, -1, -1], by ext j; fin_cases j <;> (simp [f4Weight27, f4PMatR, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try norm_num)⟩
      · exact ⟨![1, 0, -1, -1], by ext j; fin_cases j <;> (simp [f4Weight27, f4PMatR, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try norm_num)⟩
      · exact ⟨![1, -1, 0, -1], by ext j; fin_cases j <;> (simp [f4Weight27, f4PMatR, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try norm_num)⟩
      · exact ⟨![1, -1, 0, -1], by ext j; fin_cases j <;> (simp [f4Weight27, f4PMatR, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try norm_num)⟩
      · exact ⟨![1, -1, -1, 0], by ext j; fin_cases j <;> (simp [f4Weight27, f4PMatR, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try norm_num)⟩
      · exact ⟨![1, -1, -1, 0], by ext j; fin_cases j <;> (simp [f4Weight27, f4PMatR, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try norm_num)⟩
  simpa using h (albertEquiv.symm i)

/-- **Cartan Normalizer Induces `W(F₄)`:** any `g ∈ CompactF4` stabilizing `range f4OfCartan` acts on `ψ` by a `W(F₄)` element. -/
theorem f4_normalizer_induces_weyl (g : CompactF4)
    (hnorm : ∀ ψ : Fin 4 → ℝ, ∃ ψ' : Fin 4 → ℝ, f4AdAct g (f4OfCartan ψ) = f4OfCartan ψ') :
    ∃ w : F4Weyl, ∀ ψ : Fin 4 → ℝ, f4AdAct g (f4OfCartan ψ) = f4OfCartan ((f4WeylMat w).1 *ᵥ ψ) := by
  choose L hL using hnorm
  have hL_add (a b : Fin 4 → ℝ) : L (a + b) = L a + L b := f4OfCartan_injective <| by rw [f4OfCartan_add, ← hL, ← hL, ← hL, f4OfCartan_add, f4AdAct_add]
  have hL_smul (c : ℝ) (a : Fin 4 → ℝ) : L (c • a) = c • L a := f4OfCartan_injective <| by rw [f4OfCartan_smul, ← hL, ← hL, f4OfCartan_smul, f4AdAct_smul]
  let Lmat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => L (Pi.single j 1) i
  have hL_mv (ψ : Fin 4 → ℝ) : Lmat *ᵥ ψ = L ψ := by
    have hψ : ψ = ∑ j : Fin 4, ψ j • Pi.single j (1 : ℝ) := funext fun i => by simp [Finset.sum_apply, Pi.single_apply]
    let LM : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) := ⟨⟨L, hL_add⟩, hL_smul⟩
    change _ = LM ψ; conv_rhs => rw [hψ, map_sum]; simp only [map_smul]
    funext i; simp [Lmat, LM, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hL_dot (a b : Fin 4 → ℝ) : dotProduct (Lmat *ᵥ a) (Lmat *ᵥ b) = dotProduct a b := by
    rw [hL_mv, hL_mv, ← dotProduct_f4ToVec52_cartan, ← dotProduct_f4ToVec52_cartan, ← hL, ← hL, dotProduct_f4ToVec52, trace_f4AdAct_mul, ← dotProduct_f4ToVec52]
  have hL_orth : Lmatᵀ * Lmat = 1 := by
    ext i j; have h := hL_dot (Pi.single j 1) (Pi.single i 1)
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec] at h
    simpa [Matrix.mulVec_single, dotProduct_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h.symm
  have hL_orth' : Lmat * Lmatᵀ = 1 := orth_mul_t ⟨Lmat, by rw [Matrix.mem_orthogonalGroup_iff']; exact hL_orth⟩
  have hweight (j : Fin 27) : ∃ i : Fin 27, Lmat *ᵥ f4Weight27 j = f4Weight27 i ∨ Lmat *ᵥ f4Weight27 j = -f4Weight27 i := by
    let v : Vec27R := g.1.1 *ᵥ Pi.single j 1
    have hvne : v ≠ 0 := fun h0 => by
      have h := congrArg (fun u => g.1.1ᵀ *ᵥ u) h0
      rw [Matrix.mulVec_mulVec, orth_t_mul g.1, Matrix.one_mulVec, Matrix.mulVec_zero] at h
      have hj := congrFun h j; simp at hj
    obtain ⟨i, hvi⟩ : ∃ i : Fin 27, v i ≠ 0 := by by_contra h; push Not at h; exact hvne (funext h)
    have hsq (ψ : Fin 4 → ℝ) : (dotProduct (Lmatᵀ *ᵥ f4Weight27 i) ψ) ^ 2 = (dotProduct (f4Weight27 j) ψ) ^ 2 := by
      have hconj : ((f4OfCartan (Lmat *ᵥ ψ)).1 * (f4OfCartan (Lmat *ᵥ ψ)).1) *ᵥ v = g.1.1 *ᵥ (((f4OfCartan ψ).1 * (f4OfCartan ψ).1) *ᵥ Pi.single j 1) := by
        rw [hL_mv, ← hL]; change ((g.1.1 * (f4OfCartan ψ).1 * g.1.1ᵀ) * (g.1.1 * (f4OfCartan ψ).1 * g.1.1ᵀ)) *ᵥ (g.1.1 *ᵥ Pi.single j 1) = _
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]; congr 1
        calc (g.1.1 * (f4OfCartan ψ).1 * g.1.1ᵀ) * (g.1.1 * (f4OfCartan ψ).1 * g.1.1ᵀ) * g.1.1
            = g.1.1 * (f4OfCartan ψ).1 * (g.1.1ᵀ * g.1.1) * (f4OfCartan ψ).1 * (g.1.1ᵀ * g.1.1) := by simp only [Matrix.mul_assoc]
          _ = g.1.1 * ((f4OfCartan ψ).1 * (f4OfCartan ψ).1) := by rw [orth_t_mul g.1, Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc]
      have hvi_eq := congrFun hconj i
      have hLHS : (((f4OfCartan (Lmat *ᵥ ψ)).1 * (f4OfCartan (Lmat *ᵥ ψ)).1) *ᵥ v) i =
          -((dotProduct (f4Weight27 i) (Lmat *ᵥ ψ)) ^ 2) * v i := by
        have hdiag : ((f4OfCartan (Lmat *ᵥ ψ)).1 * (f4OfCartan (Lmat *ᵥ ψ)).1) *ᵥ v =
            ∑ k : Fin 27, (-((dotProduct (f4Weight27 k) (Lmat *ᵥ ψ)) ^ 2) * v k) • Pi.single k 1 := by
          have hvexp : v = ∑ k : Fin 27, v k • Pi.single k (1 : ℝ) := funext fun a => by simp [Finset.sum_apply, Pi.single_apply]
          conv_lhs => rw [hvexp, Matrix.mulVec_sum]
          refine Finset.sum_congr rfl fun k _ => ?_; rw [Matrix.mulVec_smul, f4OfCartan_sq_single, smul_smul]; ring_nf
        rw [hdiag]; simp [Finset.sum_apply, Pi.single_apply]
      have hRHS : (g.1.1 *ᵥ (((f4OfCartan ψ).1 * (f4OfCartan ψ).1) *ᵥ Pi.single j 1)) i = -((dotProduct (f4Weight27 j) ψ) ^ 2) * v i := by
        rw [f4OfCartan_sq_single, Matrix.mulVec_smul]; rfl
      rw [hLHS, hRHS] at hvi_eq
      have hdot_eq : dotProduct (f4Weight27 i) (Lmat *ᵥ ψ) = dotProduct (Lmatᵀ *ᵥ f4Weight27 i) ψ := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
      rw [hdot_eq] at hvi_eq; exact mul_right_cancel₀ hvi (by linarith)
    rcases eq_or_neg_of_dot_sq_eq hsq with heq | heq
    · refine ⟨i, Or.inl ?_⟩; have h1 := congrArg (Lmat *ᵥ ·) heq; rw [Matrix.mulVec_mulVec, hL_orth', Matrix.one_mulVec] at h1; exact h1.symm
    · refine ⟨i, Or.inr ?_⟩; have h1 := congrArg (Lmat *ᵥ ·) heq; rw [Matrix.mulVec_mulVec, hL_orth', Matrix.one_mulVec, Matrix.mulVec_neg] at h1; exact neg_eq_iff_eq_neg.mp h1.symm
  have hcol_int (k : Fin 4) : ∃ c : Fin 4 → ℤ, Lmat *ᵥ (f4PMatR *ᵥ Pi.single k 1) = f4PMatR *ᵥ fun r => (c r : ℝ) := by
    let jk : Fin 27 := match k with
      | 0 => albertEquiv (Sum.inr (Sum.inr (Sum.inr 0)))
      | 1 => albertEquiv (Sum.inr (Sum.inl 2))
      | 2 => albertEquiv (Sum.inr (Sum.inl 4))
      | 3 => albertEquiv (Sum.inr (Sum.inl 6))
    have hjk : f4PMatR *ᵥ Pi.single k 1 = (if k = 0 then (-2 : ℝ) else 2) • f4Weight27 jk := by
      fin_cases k <;> (ext r; fin_cases r <;> (simp [jk, f4Weight27, f4PMatR, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try norm_num))
    obtain ⟨i, hi⟩ := hweight jk; obtain ⟨c, hc⟩ := f4Weight27_twice_mem_lattice i
    rw [hjk, Matrix.mulVec_smul]
    by_cases hk0 : k = 0
    · simp only [hk0, ↓reduceIte]
      rcases hi with h | h
      · exact ⟨-c, by rw [h, show (-2 : ℝ) • f4Weight27 i = -((2 : ℝ) • f4Weight27 i) by simp [neg_smul], hc, ← Matrix.mulVec_neg]; congr 1; ext r; simp⟩
      · exact ⟨c, by rw [h, smul_neg, show (-2 : ℝ) • f4Weight27 i = -((2 : ℝ) • f4Weight27 i) by simp [neg_smul], neg_neg, hc]⟩
    · simp only [hk0, ↓reduceIte]
      rcases hi with h | h
      · exact ⟨c, by rw [h, hc]⟩
      · exact ⟨-c, by rw [h, smul_neg, hc, ← Matrix.mulVec_neg]; congr 1; ext r; simp⟩
  choose colZ hcolZ using hcol_int
  let Wval : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => colZ j i
  have hW_eq : f4PMatR * Wval.map (Int.cast : ℤ → ℝ) * f4PInvMatR = Lmat := by
    have h1 : f4PMatR * Wval.map (Int.cast : ℤ → ℝ) = Lmat * f4PMatR := Matrix.ext_of_mulVec_single fun k => by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hWcol : Wval.map (Int.cast : ℤ → ℝ) *ᵥ Pi.single k 1 = fun r => (colZ k r : ℝ) := funext fun r => by simp [Wval]
      rw [hWcol, hcolZ k]
    rw [h1, Matrix.mul_assoc, f4PMatR_mul_inv, Matrix.mul_one]
  have hW_orth : Wvalᵀ * f4Gram * Wval = f4Gram := by
    ext i j; apply Int.cast_injective (α := ℝ)
    have hmap : (Wvalᵀ * f4Gram * Wval).map (Int.cast : ℤ → ℝ) = f4Gram.map (Int.cast : ℤ → ℝ) := by
      have h1 : (Wvalᵀ * f4Gram * Wval).map (Int.cast : ℤ → ℝ) = (Wval.map Int.cast)ᵀ * f4Gram.map Int.cast * Wval.map Int.cast := by
        ext a b; simp [Matrix.mul_apply, Matrix.transpose_apply]
      rw [h1, ← f4PMatR_t_mul]
      have h2 : f4PMatR * Wval.map (Int.cast : ℤ → ℝ) = Lmat * f4PMatR := by rw [← hW_eq, Matrix.mul_assoc, Matrix.mul_assoc, f4PInvMatR_mul, Matrix.mul_one]
      calc (Wval.map Int.cast)ᵀ * (f4PMatRᵀ * f4PMatR) * Wval.map Int.cast
          = (f4PMatR * Wval.map Int.cast)ᵀ * (f4PMatR * Wval.map Int.cast) := by simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = f4PMatRᵀ * (Lmatᵀ * Lmat) * f4PMatR := by rw [h2]; simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = f4PMatRᵀ * f4PMatR := by rw [hL_orth, Matrix.mul_one]
    exact congrFun (congrFun hmap i) j
  refine ⟨⟨Wval, hW_orth⟩, fun ψ => ?_⟩
  rw [hL ψ, ← hL_mv ψ]; congr 1; exact congrArg (· *ᵥ ψ) hW_eq.symm

/-- **Exact Cartan Orbit Classification for `f₄`:** two arbitrary Cartan vectors (regular or singular) are
`CompactF4`-conjugate iff they lie in the same `W(F₄)`-orbit (`1152` elements). -/
theorem f4_conj_cartan_iff_weyl (ψ₁ ψ₂ : Fin 4 → ℝ) :
    (∃ g : CompactF4, f4AdAct g (f4OfCartan ψ₁) = f4OfCartan ψ₂) ↔
      ∃ w : F4Weyl, (f4WeylMat w).1 *ᵥ ψ₁ = ψ₂ := by
  constructor
  · rintro ⟨g, hg⟩
    let y₂ : Vec52R := f4ToVec52 (f4OfCartan ψ₂)
    let K : Subgroup (Matrix.orthogonalGroup (Fin 52) ℝ) :=
      { carrier := { h | h ∈ f4AdO52.range ∧ h.1 *ᵥ y₂ = y₂ }
        one_mem' := ⟨f4AdO52.range.one_mem, by simp⟩
        mul_mem' := fun ⟨ha1, ha2⟩ ⟨hb1, hb2⟩ => ⟨f4AdO52.range.mul_mem ha1 hb1, by change (_ * _) *ᵥ y₂ = y₂; rw [← Matrix.mulVec_mulVec, hb2, ha2]⟩
        inv_mem' := fun ⟨ha1, ha2⟩ => ⟨f4AdO52.range.inv_mem ha1, by rw [orth_inv_val]; conv_lhs => rw [← ha2]; rw [Matrix.mulVec_mulVec, orth_t_mul, Matrix.one_mulVec]⟩ }
    have hK_compact : IsCompact (K : Set (Matrix.orthogonalGroup (Fin 52) ℝ)) :=
      isCompact_f4AdO52_range.inter_right <| isClosed_eq
        (continuous_pi fun i => by
          change Continuous fun a : Matrix.orthogonalGroup (Fin 52) ℝ => ∑ j : Fin 52, a.1 i j * y₂ j
          exact continuous_finsetSum _ fun j _ =>
            Continuous.mul (f := fun a : Matrix.orthogonalGroup (Fin 52) ℝ => a.1 i j)
              ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)) continuous_const)
        continuous_const
    let P : Vec52R → Prop := fun x => f4Bracket52 x y₂ = 0
    have hP_br : ∀ x y, P x → P y → P (f4Bracket52 x y) := fun x y hx hy => by
      dsimp only [P] at hx hy ⊢
      have hj := f4Bracket52_jacobi x y y₂
      have hx' : f4Bracket52 y₂ x = 0 := by rw [f4Bracket52_skew, hx, neg_zero]
      rw [hy, hx', show f4Bracket52 x 0 = 0 by simpa using f4Bracket52_smul_right 0 x 0,
        show f4Bracket52 y 0 = 0 by simpa using f4Bracket52_smul_right 0 y 0, zero_add, zero_add] at hj
      rw [f4Bracket52_skew]; exact neg_eq_zero.mpr hj
    have hK_pres : ∀ h ∈ K, ∀ x, P x → P (h.1 *ᵥ x) := by
      rintro h ⟨⟨k, rfl⟩, hfix⟩ x hx; dsimp only [P] at hx ⊢
      have hact (u : Vec52R) : (f4AdO52 k).1 *ᵥ u = f4ToVec52 (f4AdAct k (f4ToVec52.symm u)) := f4AdO52Mat_mulVec k u
      rw [← hfix, hact x, hact y₂, f4Bracket52, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, ← f4AdAct_bracket]
      have h0 : f4Bracket (f4ToVec52.symm x) (f4ToVec52.symm y₂) = 0 := f4ToVec52.injective (by simpa [f4Bracket52] using hx)
      rw [h0, show f4AdAct k 0 = 0 by simpa using f4AdAct_smul k 0 0, map_zero]
    have hexp : ∀ z : Vec52R, P z → ∀ t : ℝ, ∃ h ∈ K, ∀ v : Vec52R,
        h.1 *ᵥ v = NormedSpace.exp (t • adCLMOf f4Bracket52 f4Bracket52_add_right f4Bracket52_smul_right z) v := by
      intro z hz t
      refine ⟨f4AdO52 (f4Exp (f4ToVec52.symm z) t), ⟨⟨f4Exp (f4ToVec52.symm z) t, rfl⟩, ?_⟩, f4AdO52_f4Exp_eq z t⟩
      rw [f4AdO52_f4Exp_eq z t y₂]
      let adZ := adCLMOf f4Bracket52 f4Bracket52_add_right f4Bracket52_smul_right z
      let f : ℝ → Vec52R := fun s => NormedSpace.exp (s • adZ) y₂
      have hf (s : ℝ) : HasDerivAt f 0 s := by
        have hcomm : NormedSpace.exp (s • adZ) * adZ = adZ * NormedSpace.exp (s • adZ) := (((Commute.refl adZ).smul_left s).exp_left).eq
        have hd := (ContinuousLinearMap.apply ℝ Vec52R y₂).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const' adZ s)
        refine hd.congr_deriv ?_
        change (adZ * NormedSpace.exp (s • adZ)) y₂ = 0; rw [← hcomm]; change NormedSpace.exp (s • adZ) (f4Bracket52 z y₂) = 0
        rw [hz, map_zero]
      simpa [f, zero_smul, NormedSpace.exp_zero] using is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt) (fun s => (hf s).deriv) t 0
    have hPT : P (f4ToVec52 f4RegCartan) := by
      dsimp only [P, f4Bracket52, y₂]; rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
      have h := (f4_bracket_reg_eq_zero_iff (f4OfCartan ψ₂)).mpr ⟨ψ₂, rfl⟩
      rw [show f4Bracket f4RegCartan (f4OfCartan ψ₂) = -f4Bracket (f4OfCartan ψ₂) f4RegCartan from Subtype.ext (by change _ * _ - _ * _ = -(_ * _ - _ * _); abel), h, neg_zero, map_zero]
    have hPX : P (f4ToVec52 (f4AdAct g f4RegCartan)) := by
      dsimp only [P, f4Bracket52, y₂]; rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, ← hg, ← f4AdAct_bracket]
      have h := (f4_bracket_reg_eq_zero_iff (f4OfCartan ψ₁)).mpr ⟨ψ₁, rfl⟩
      rw [show f4Bracket f4RegCartan (f4OfCartan ψ₁) = -f4Bracket (f4OfCartan ψ₁) f4RegCartan from Subtype.ext (by change _ * _ - _ * _ = -(_ * _ - _ * _); abel), h, neg_zero, show f4AdAct g 0 = 0 by simpa using f4AdAct_smul g 0 0, map_zero]
    obtain ⟨h, ⟨⟨k, rfl⟩, hfix⟩, -, hcomm⟩ := hunt_variational_subalgebra f4Bracket52 f4Bracket52_add_right
      f4Bracket52_smul_right f4Bracket52_skew dotProduct_f4Bracket52_skew K hK_compact P hP_br hK_pres hexp
      (f4ToVec52 (f4AdAct g f4RegCartan)) (f4ToVec52 f4RegCartan) hPX hPT
    have hact : (f4AdO52 k).1 *ᵥ f4ToVec52 (f4AdAct g f4RegCartan) = f4ToVec52 (f4AdAct (k * g) f4RegCartan) := by
      change f4AdO52Mat k *ᵥ _ = _; rw [f4AdO52Mat_mulVec, LinearEquiv.symm_apply_apply, f4AdAct_mul]
    rw [hact] at hcomm
    obtain ⟨φ, hφ⟩ := (f4_bracket_reg_eq_zero_iff (f4AdAct (k * g) f4RegCartan)).mp (f4ToVec52.injective <| by simpa [f4Bracket52] using hcomm)
    have hnorm : ∀ ψ : Fin 4 → ℝ, ∃ ψ' : Fin 4 → ℝ, f4AdAct (k * g)⁻¹ (f4OfCartan ψ) = f4OfCartan ψ' := fun ψ => by
      refine (f4_bracket_reg_eq_zero_iff _).mp ?_
      have hbr : f4Bracket (f4OfCartan ψ) (f4OfCartan φ) = 0 := by
        rw [f4OfCartan, f4OfCartan, f4Bracket_d0_d0]
        have hc : ⁅jMat8 ψ, jMat8 φ⁆ = 0 := Subtype.ext <| Matrix.ext_of_mulVec_single fun j => toC4_injective <| by
          have hsub (x y : OctR) : toC4 (x - y) = toC4 x - toC4 y := funext fun r => by fin_cases r <;> exact Complex.ext rfl rfl
          change toC4 ((jMat8Raw ψ * jMat8Raw φ - jMat8Raw φ * jMat8Raw ψ) *ᵥ Pi.single j 1) = toC4 ((0 : Mat8R) *ᵥ Pi.single j 1)
          rw [Matrix.sub_mulVec, hsub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, toC4_jMat8Raw_mulVec, toC4_jMat8Raw_mulVec, toC4_jMat8Raw_mulVec, toC4_jMat8Raw_mulVec, Matrix.zero_mulVec]
          funext r; have hz : toC4 (0 : OctR) r = 0 := by fin_cases r <;> exact Complex.ext rfl rfl
          rw [hz]; simp only [Pi.sub_apply]; ring
        rw [hc, map_zero]
      rw [← hφ] at hbr
      have hinv := congrArg (f4AdAct (k * g)⁻¹) hbr
      rw [f4AdAct_bracket, ← f4AdAct_mul, inv_mul_cancel, f4AdAct_one, show f4AdAct (k * g)⁻¹ 0 = 0 by simpa using f4AdAct_smul (k * g)⁻¹ 0 0] at hinv
      exact hinv
    obtain ⟨w, hw⟩ := f4_normalizer_induces_weyl (k * g)⁻¹ hnorm
    have hkfix : f4AdAct k (f4OfCartan ψ₂) = f4OfCartan ψ₂ := f4ToVec52.injective <| by
      change f4AdO52Mat k *ᵥ f4ToVec52 (f4OfCartan ψ₂) = f4ToVec52 (f4OfCartan ψ₂) at hfix
      rwa [f4AdO52Mat_mulVec, LinearEquiv.symm_apply_apply] at hfix
    have h21 : f4AdAct (k * g)⁻¹ (f4OfCartan ψ₂) = f4OfCartan ψ₁ := by
      rw [mul_inv_rev, f4AdAct_mul, show f4AdAct k⁻¹ (f4OfCartan ψ₂) = f4OfCartan ψ₂ by conv_lhs => rw [← hkfix]; rw [← f4AdAct_mul, inv_mul_cancel, f4AdAct_one],
        ← hg, ← f4AdAct_mul, inv_mul_cancel, f4AdAct_one]
    have heq := f4OfCartan_injective ((hw ψ₂).symm.trans h21)
    refine ⟨w⁻¹, ?_⟩
    rw [← heq, Matrix.mulVec_mulVec, ← Submonoid.coe_mul, ← map_mul, inv_mul_cancel, map_one, OneMemClass.coe_one, Matrix.one_mulVec]
  · rintro ⟨w, rfl⟩; obtain ⟨n, hn⟩ := compactF4_realizes_all_weyl_cartan w; exact ⟨n, hn ψ₁⟩

/-- **Unconditional Closed Dominant Weyl-Chamber Existence & Uniqueness for `f₄`:** every `D ∈ Der(J₃(𝕆))`
is `CompactF4`-conjugate to a unique vector in the closed dominant `F₄` Weyl chamber. -/
theorem f4_exists_unique_dominant_cartan (D : F4LieAlg) :
    ∃! ψ : Fin 4 → ℝ, IsDominantF4Cartan ψ ∧ ∃ g : CompactF4, f4AdAct g D = f4OfCartan ψ := by
  obtain ⟨g, ψ, hdom, hg⟩ := f4_exists_conj_dominant_cartan D
  refine ⟨ψ, ⟨hdom, g, hg⟩, ?_⟩
  rintro ψ' ⟨hdom', g', hg'⟩
  have hconj : ∃ h : CompactF4, f4AdAct h (f4OfCartan ψ') = f4OfCartan ψ :=
    ⟨g * g'⁻¹, by rw [f4AdAct_mul, show f4AdAct g'⁻¹ (f4OfCartan ψ') = D by rw [← hg', ← f4AdAct_mul, inv_mul_cancel, f4AdAct_one], hg]⟩
  obtain ⟨w, hw⟩ := (f4_conj_cartan_iff_weyl ψ' ψ).mp hconj
  exact f4_weyl_dominant_unique hdom' hdom w hw

/-- **Chevalley Restriction Injectivity for `f₄`:** any two `CompactF4`-invariant functions on `F4LieAlg`
agreeing on the closed dominant `F₄` Weyl chamber are equal everywhere. -/
theorem f4_chevalley_restriction_injective {α : Type*} {f₁ f₂ : F4LieAlg → α}
    (hf₁ : ∀ (g : CompactF4) (D : F4LieAlg), f₁ (f4AdAct g D) = f₁ D)
    (hf₂ : ∀ (g : CompactF4) (D : F4LieAlg), f₂ (f4AdAct g D) = f₂ D)
    (hdom : ∀ ψ : Fin 4 → ℝ, IsDominantF4Cartan ψ → f₁ (f4OfCartan ψ) = f₂ (f4OfCartan ψ)) :
    f₁ = f₂ := funext fun D => by
  obtain ⟨g, ψ, hψ, hg⟩ := f4_exists_conj_dominant_cartan D
  rw [← hf₁ g D, ← hf₂ g D, hg, hdom ψ hψ]

/-! ### 2. Exact Dual-Coxeter Killing Form (`2 h∨(F₄) = 18`, `Tr₅₂(ad X · ad Y) = 3 Tr₂₇(X · Y) = 3 Tr₂₆(X₂₆ · Y₂₆)`) -/

/-- Exact `so(8)`-block Killing-form trace: `Tr₅₂((ad (f4D0 A))²) = 9 * Tr₈(A²)`. -/
theorem f4_ad_sq_trace_d0 (A : SO8R) :
    (f4AdMat (f4D0 A) * f4AdMat (f4D0 A)).trace = 9 * (A.1 * A.1).trace := by
  have hdiag (idx : Fin 52) : (f4AdMat (f4D0 A) * f4AdMat (f4D0 A)) idx idx =
      f4Bracket52 (f4ToVec52 (f4D0 A)) (f4Bracket52 (f4ToVec52 (f4D0 A)) (Pi.single idx 1)) idx := by
    simpa [Matrix.mulVec_single] using congrFun (by rw [← Matrix.mulVec_mulVec, f4AdMat_mulVec, f4AdMat_mulVec] :
      (f4AdMat (f4D0 A) * f4AdMat (f4D0 A)) *ᵥ Pi.single idx 1 = _) idx
  have h2 : Real.sqrt 2 ≠ 0 := by positivity
  have hsym0 (q : UpperPair8) : f4ToVec52.symm (Pi.single (f4Idx52 (Sum.inl q)) 1) = f4D0 (so8ToUpper.symm (Pi.single q 1)) := by
    change f4ParamMap (f4ParamToVec52.symm (Pi.single (f4Idx52 (Sum.inl q)) 1)) = _; rw [← f4ParamMap_d0]; congr 1
    refine Prod.ext (congrArg so8ToUpper.symm (funext fun r => by simp [Pi.single_apply, eq_comm]))
      (Prod.ext (funext fun _ => by simp [f4ParamToVec52]) (Prod.ext (funext fun _ => by simp [f4ParamToVec52]) (funext fun _ => by simp [f4ParamToVec52])))
  have hsym1 (i : Fin 8) : f4ToVec52.symm (Pi.single (f4Idx52 (Sum.inr (Sum.inl i))) 1) = f4D1 ((Real.sqrt 2)⁻¹ • Pi.single i 1) := by
    change f4ParamMap (f4ParamToVec52.symm (Pi.single (f4Idx52 (Sum.inr (Sum.inl i))) 1)) = _; rw [← f4ParamMap_d1]; congr 1
    refine Prod.ext (by dsimp only [f4ParamToVec52, LinearEquiv.coe_symm_mk]; rw [show (fun q : UpperPair8 => (Pi.single (f4Idx52 (Sum.inr (Sum.inl i))) (1 : ℝ) : Vec52R) (f4Idx52 (Sum.inl q))) = 0 from funext fun q => by simp, map_zero])
      (Prod.ext (funext fun j => by simp [f4ParamToVec52, Pi.single_apply, eq_comm]) (Prod.ext (funext fun _ => by simp [f4ParamToVec52]) (funext fun _ => by simp [f4ParamToVec52])))
  have hsym2 (i : Fin 8) : f4ToVec52.symm (Pi.single (f4Idx52 (Sum.inr (Sum.inr (Sum.inl i)))) 1) = f4D2 ((Real.sqrt 2)⁻¹ • Pi.single i 1) := by
    change f4ParamMap (f4ParamToVec52.symm (Pi.single (f4Idx52 (Sum.inr (Sum.inr (Sum.inl i)))) 1)) = _; rw [← f4ParamMap_d2]; congr 1
    refine Prod.ext (by dsimp only [f4ParamToVec52, LinearEquiv.coe_symm_mk]; rw [show (fun q : UpperPair8 => (Pi.single (f4Idx52 (Sum.inr (Sum.inr (Sum.inl i)))) (1 : ℝ) : Vec52R) (f4Idx52 (Sum.inl q))) = 0 from funext fun q => by simp, map_zero])
      (Prod.ext (funext fun _ => by simp [f4ParamToVec52]) (Prod.ext (funext fun j => by simp [f4ParamToVec52, Pi.single_apply, eq_comm]) (funext fun _ => by simp [f4ParamToVec52])))
  have hsym3 (i : Fin 8) : f4ToVec52.symm (Pi.single (f4Idx52 (Sum.inr (Sum.inr (Sum.inr i)))) 1) = f4D3 ((Real.sqrt 2)⁻¹ • Pi.single i 1) := by
    change f4ParamMap (f4ParamToVec52.symm (Pi.single (f4Idx52 (Sum.inr (Sum.inr (Sum.inr i)))) 1)) = _; rw [← f4ParamMap_d3]; congr 1
    refine Prod.ext (by dsimp only [f4ParamToVec52, LinearEquiv.coe_symm_mk]; rw [show (fun q : UpperPair8 => (Pi.single (f4Idx52 (Sum.inr (Sum.inr (Sum.inr i)))) (1 : ℝ) : Vec52R) (f4Idx52 (Sum.inl q))) = 0 from funext fun q => by simp, map_zero])
      (Prod.ext (funext fun _ => by simp [f4ParamToVec52]) (Prod.ext (funext fun _ => by simp [f4ParamToVec52]) (funext fun j => by simp [f4ParamToVec52, Pi.single_apply, eq_comm])))
  have hso8 : ∑ q : UpperPair8, ⁅A, ⁅A, so8ToUpper.symm (Pi.single q 1)⁆⁆.1 q.1.1 q.1.2 = 6 * (A.1 * A.1).trace := by
    have hE (q : UpperPair8) : ⁅A, ⁅A, so8ToUpper.symm (Pi.single q 1)⁆⁆.1 q.1.1 q.1.2 =
        (A.1 * A.1) q.1.1 q.1.1 + (A.1 * A.1) q.1.2 q.1.2 + 2 * (A.1 q.1.1 q.1.2 * A.1 q.1.1 q.1.2) := by
      set J := A.1; set E := (so8ToUpper.symm (Pi.single q 1)).1
      have hJ : Jᵀ = -J := (LieAlgebra.Orthogonal.mem_so (Fin 8) ℝ _).mp A.2
      have hJdiag (a : Fin 8) : J a a = 0 := by linarith [show J a a = -J a a by simpa [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hJ a) a]
      have hEent (a b : Fin 8) : E a b = (if a = q.1.1 ∧ b = q.1.2 then 1 else 0) - (if a = q.1.2 ∧ b = q.1.1 then 1 else 0) := by
        dsimp only [E, so8ToUpper, LinearEquiv.coe_symm_mk, Matrix.of_apply]
        rcases lt_trichotomy a b with hab | rfl | hab
        · have hne : ¬(a = q.1.2 ∧ b = q.1.1) := fun ⟨h1, h2⟩ => lt_asymm hab (h1 ▸ h2 ▸ q.2)
          have hiff : (⟨(a, b), hab⟩ : UpperPair8) = q ↔ a = q.1.1 ∧ b = q.1.2 := by rw [Subtype.ext_iff, Prod.ext_iff]
          simp [hab, hne, Pi.single_apply, hiff]
        · have h1 : ¬(a = q.1.1 ∧ a = q.1.2) := fun ⟨h1, h2⟩ => ne_of_lt q.2 (h1.symm.trans h2)
          have h2 : ¬(a = q.1.2 ∧ a = q.1.1) := fun ⟨h1, h2⟩ => ne_of_lt q.2 (h2.symm.trans h1)
          simp [h1, h2]
        · have hne : ¬(a = q.1.1 ∧ b = q.1.2) := fun ⟨h1, h2⟩ => lt_asymm hab (h1 ▸ h2 ▸ q.2)
          have hiff : (⟨(b, a), hab⟩ : UpperPair8) = q ↔ a = q.1.2 ∧ b = q.1.1 := by rw [Subtype.ext_iff, Prod.ext_iff, and_comm]
          simp [not_lt.mpr (le_of_lt hab), hab, hne, Pi.single_apply, hiff]
      have hcomm : ⁅A, ⁅A, so8ToUpper.symm (Pi.single q 1)⁆⁆.1 = J * J * E - 2 • (J * E * J) + E * J * J := by
        change J * (J * E - E * J) - (J * E - E * J) * J = _; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, two_smul]; abel
      have hJEJ : (J * E * J) q.1.1 q.1.2 = J q.1.1 q.1.1 * J q.1.2 q.1.2 - J q.1.1 q.1.2 * J q.1.1 q.1.2 := by
        rw [Matrix.mul_apply]; simp only [Matrix.mul_apply, hEent, mul_sub, sub_mul, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single q.1.2 (fun _ _ hx => by simp [hx]) (fun h => absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single q.1.1 (fun _ _ hx => by simp [hx]) (fun h => absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single q.1.1 (fun _ _ hx => by simp [hx]) (fun h => absurd (Finset.mem_univ _) h),
          Finset.sum_eq_single q.1.2 (fun _ _ hx => by simp [hx]) (fun h => absurd (Finset.mem_univ _) h)]; simp
      have hJJE : (J * J * E) q.1.1 q.1.2 = (J * J) q.1.1 q.1.1 := by
        rw [Matrix.mul_apply]; simp only [hEent, mul_sub, mul_ite, mul_one, mul_zero, Finset.sum_sub_distrib]; simp [ne_of_gt q.2]
      have hEJJ : (E * J * J) q.1.1 q.1.2 = (J * J) q.1.2 q.1.2 := by
        rw [Matrix.mul_assoc, Matrix.mul_apply]; simp only [hEent, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]; simp [ne_of_lt q.2]
      rw [hcomm]; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, hJJE, hEJJ, hJEJ, hJdiag]; ring
    simp_rw [hE, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hdiagSum := two_mul_sum_upperPair8 (f := fun i j => (A.1 * A.1) i i + (A.1 * A.1) j j) (fun i j => add_comm _ _)
    rw [Finset.sum_add_distrib] at hdiagSum
    have htot : (∑ i : Fin 8, ∑ j : Fin 8, ((A.1 * A.1) i i + (A.1 * A.1) j j)) = 16 * (A.1 * A.1).trace := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]; change 8 * (A.1 * A.1).trace + 8 * (A.1 * A.1).trace = _; ring
    have hdiag2 : (∑ i : Fin 8, ((A.1 * A.1) i i + (A.1 * A.1) i i)) = 2 * (A.1 * A.1).trace := by
      rw [Finset.sum_add_distrib]; change (A.1 * A.1).trace + (A.1 * A.1).trace = _; ring
    linarith [so8_trace_mul_eq_neg_two_sum A A]
  change ∑ idx : Fin 52, (f4AdMat (f4D0 A) * f4AdMat (f4D0 A)) idx idx = _
  simp_rw [hdiag]; rw [← Equiv.sum_comp f4Idx52]; simp only [Fintype.sum_sum_type]
  have hb0 : ∑ q : UpperPair8, f4Bracket52 (f4ToVec52 (f4D0 A)) (f4Bracket52 (f4ToVec52 (f4D0 A)) (Pi.single (f4Idx52 (Sum.inl q)) 1)) (f4Idx52 (Sum.inl q)) = 6 * (A.1 * A.1).trace := by
    rw [← hso8]; refine Finset.sum_congr rfl fun q _ => ?_
    simp only [f4Bracket52, LinearEquiv.symm_apply_apply, hsym0, f4Bracket_d0_d0]
    rw [← f4ParamMap_d0, f4ToVec52_param]; simp [f4ParamToVec52]
  have hsq_mv (M : Mat8R) (i : Fin 8) : Real.sqrt 2 * (M *ᵥ (M *ᵥ ((Real.sqrt 2)⁻¹ • Pi.single i 1))) i = (M * M) i i := by
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_single_one, Matrix.col_apply]
    field_simp [h2]
  have hb1 : ∑ i : Fin 8, f4Bracket52 (f4ToVec52 (f4D0 A)) (f4Bracket52 (f4ToVec52 (f4D0 A)) (Pi.single (f4Idx52 (Sum.inr (Sum.inl i))) 1)) (f4Idx52 (Sum.inr (Sum.inl i))) = (A.1 * A.1).trace := by
    change _ = ∑ i : Fin 8, (A.1 * A.1) i i; refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f4Bracket52, LinearEquiv.symm_apply_apply, hsym1, f4Bracket_d0_d1]
    rw [← f4ParamMap_d1, f4ToVec52_param]; simp only [f4ParamToVec52, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]; exact hsq_mv A.1 i
  have hb2 : ∑ i : Fin 8, f4Bracket52 (f4ToVec52 (f4D0 A)) (f4Bracket52 (f4ToVec52 (f4D0 A)) (Pi.single (f4Idx52 (Sum.inr (Sum.inr (Sum.inl i)))) 1)) (f4Idx52 (Sum.inr (Sum.inr (Sum.inl i)))) = ((tauLR A).1 * (tauLR A).1).trace := by
    change _ = ∑ i : Fin 8, ((tauLR A).1 * (tauLR A).1) i i; refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f4Bracket52, LinearEquiv.symm_apply_apply, hsym2, f4Bracket_d0_d2]
    rw [← f4ParamMap_d2, f4ToVec52_param]; simp only [f4ParamToVec52, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]; exact hsq_mv (tauLR A).1 i
  have hb3 : ∑ i : Fin 8, f4Bracket52 (f4ToVec52 (f4D0 A)) (f4Bracket52 (f4ToVec52 (f4D0 A)) (Pi.single (f4Idx52 (Sum.inr (Sum.inr (Sum.inr i)))) 1)) (f4Idx52 (Sum.inr (Sum.inr (Sum.inr i)))) = ((tauRR A).1 * (tauRR A).1).trace := by
    change _ = ∑ i : Fin 8, ((tauRR A).1 * (tauRR A).1) i i; refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f4Bracket52, LinearEquiv.symm_apply_apply, hsym3, f4Bracket_d0_d3]
    rw [← f4ParamMap_d3, f4ToVec52_param]; simp only [f4ParamToVec52, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Equiv.symm_apply_apply]; exact hsq_mv (tauRR A).1 i
  rw [hb0, hb1, hb2, hb3, trace_tauLR_mul, trace_tauRR_mul]; ring

theorem f4_ad_sq_trace_cartan (ψ : Fin 4 → ℝ) :
    (f4AdMat (f4OfCartan ψ) * f4AdMat (f4OfCartan ψ)).trace = -18 * dotProduct ψ ψ := by
  rw [f4OfCartan, f4_ad_sq_trace_d0, jMat8_trace_mul]; ring

/-- **Global Killing-Form Trace on All of `f₄` (`2 h∨(F₄) = 18`):** `Tr₅₂((ad X)²) = 3 * Tr₂₇(X²) = -18 ‖X‖₅₂²`. -/
theorem f4_ad_sq_trace (X : F4LieAlg) :
    (f4AdMat X * f4AdMat X).trace = 3 * (X.1 * X.1).trace := by
  obtain ⟨g, ψ, hψ⟩ := f4_exists_conj_cartan X
  have htr : (f4AdMat X * f4AdMat X).trace = (f4AdMat (f4OfCartan ψ) * f4AdMat (f4OfCartan ψ)).trace := by
    rw [← hψ, f4AdMat_conj]
    set Q := (f4AdO52 g).1
    have hQ : Qᵀ * Q = 1 := orth_t_mul (f4AdO52 g)
    have hmul : (Q * f4AdMat X * Qᵀ) * (Q * f4AdMat X * Qᵀ) = Q * (f4AdMat X * f4AdMat X) * Qᵀ := by
      calc _ = Q * f4AdMat X * (Qᵀ * Q) * f4AdMat X * Qᵀ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_cycle, hQ, Matrix.one_mul]
  have h27 : (X.1 * X.1).trace = ((f4OfCartan ψ).1 * (f4OfCartan ψ).1).trace := by
    rw [← hψ, trace_f4AdAct_mul]
  rw [htr, f4_ad_sq_trace_cartan, h27, f4OfCartan, ← f4ParamMap_d0, f4LieAlg_trace_mul, jMat8_trace_mul]; simp; ring

/-- **Exact Dual-Coxeter Killing Form (`2 h∨(F₄) = 18`, `2 I(26) = 6`, ratio `h∨/I(26) = 3`):**
`Tr₅₂(ad X · ad Y) = 3 * Tr₂₇(X · Y) = -18 * ⟨f4ToVec52 X, f4ToVec52 Y⟩` for ALL `X, Y ∈ F4LieAlg`. -/
theorem f4_killing_form_eq (X Y : F4LieAlg) :
    (f4AdMat X * f4AdMat Y).trace = 3 * (X.1 * Y.1).trace ∧
      (f4AdMat X * f4AdMat Y).trace = -18 * dotProduct (f4ToVec52 X) (f4ToVec52 Y) := by
  have hadd : f4AdMat (X + Y) = f4AdMat X + f4AdMat Y := Matrix.ext_of_mulVec_single fun j => by
    rw [f4AdMat_mulVec, Matrix.add_mulVec, f4AdMat_mulVec, f4AdMat_mulVec, map_add]
    rw [f4Bracket52_skew (f4ToVec52 X + f4ToVec52 Y), f4Bracket52_add_right, neg_add, ← f4Bracket52_skew, ← f4Bracket52_skew]
  have hpol := f4_ad_sq_trace (X + Y)
  rw [hadd, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_mul_comm (f4AdMat Y) (f4AdMat X), f4_ad_sq_trace X, f4_ad_sq_trace Y] at hpol
  change _ = 3 * ((X.1 + Y.1) * (X.1 + Y.1)).trace at hpol
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_mul_comm Y.1 X.1] at hpol
  have h1 : (f4AdMat X * f4AdMat Y).trace = 3 * (X.1 * Y.1).trace := by linarith
  exact ⟨h1, by rw [h1, dotProduct_f4ToVec52]; ring⟩

/-- Orthonormal 26D traceless restriction `f4Mat26 : F4LieAlg → Matrix (Fin 26) (Fin 26) ℝ` on `J₃⁰(𝕆)`. -/
private def f4DiagBasis3 : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![1 / Real.sqrt 3, 1 / Real.sqrt 2, 1 / Real.sqrt 6],
    ![1 / Real.sqrt 3, -(1 / Real.sqrt 2), 1 / Real.sqrt 6],
    ![1 / Real.sqrt 3, 0, -(2 / Real.sqrt 6)]]
private def f4Q27Mat : Mat27R := blockAlbertMat f4DiagBasis3 1 1 1
def f4Mat26 (D : F4LieAlg) : Matrix (Fin 26) (Fin 26) ℝ :=
  Matrix.of fun i j => (f4Q27Matᵀ * D.1 * f4Q27Mat) i.succ j.succ

/-- **Exact 26D Trace Matching:** `Tr₅₂(ad X · ad Y) = 3 * Tr₂₆(X₂₆ · Y₂₆)` (`h∨(F₄) / I(26) = 9 / 3 = 3`). -/
theorem f4_killing_form_eq_26 (X Y : F4LieAlg) :
    (f4AdMat X * f4AdMat Y).trace = 3 * (f4Mat26 X * f4Mat26 Y).trace := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h2n : Real.sqrt 2 ≠ 0 := by positivity
  have h3n : Real.sqrt 3 ≠ 0 := by positivity
  have h6n : Real.sqrt 6 ≠ 0 := by positivity
  have hdm : f4DiagBasis3 * f4DiagBasis3ᵀ = 1 := by
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; simp only [Matrix.transpose_apply]
    fin_cases i <;> fin_cases j <;> (simp [f4DiagBasis3]; try (field_simp; (try simp only [h2, h3, h6]); ring))
  have hQm : f4Q27Mat * f4Q27Matᵀ = 1 := by rw [f4Q27Mat, blockAlbertMat_transpose, blockAlbertMat_mul, hdm]; simp [blockAlbertMat_one]
  have hcol0 : f4Q27Mat *ᵥ Pi.single 0 1 = (1 / Real.sqrt 3) • albertOne := albert_ext <| by
    rw [f4Q27Mat, toAlbert_blockAlbertMat_mulVec, toAlbert_smul]
    have hne (idx : Fin 27) (h : idx ≠ 0) : (Pi.single (0 : Fin 27) (1 : ℝ) : Vec27R) idx = 0 := by simp [h]
    have hp : toAlbert (Pi.single 0 1 : Vec27R) = (Pi.single 0 1, 0, 0, 0) :=
      Prod.ext (funext fun k => by fin_cases k <;> simp [toAlbert, albertEquiv])
        (Prod.ext (funext fun i => hne _ fun h => by have := congrArg Fin.val h; simp [albertEquiv] at this)
          (Prod.ext (funext fun i => hne _ fun h => by have := congrArg Fin.val h; simp [albertEquiv] at this)
            (funext fun i => hne _ fun h => by have := congrArg Fin.val h; simp [albertEquiv] at this)))
    rw [hp, Matrix.mulVec_zero, albertOne, toAlbert_ofAlbert]
    exact Prod.ext (funext fun k => by fin_cases k <;> simp [f4DiagBasis3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]) (by simp)
  have hkill0 (D : F4LieAlg) (i : Fin 27) : (f4Q27Matᵀ * D.1 * f4Q27Mat) i 0 = 0 ∧ (f4Q27Matᵀ * D.1 * f4Q27Mat) 0 i = 0 := by
    have hc : (f4Q27Matᵀ * D.1 * f4Q27Mat) *ᵥ Pi.single 0 1 = 0 := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hcol0, Matrix.mulVec_smul, f4LieAlg_mulVec_one D, smul_zero, Matrix.mulVec_zero]
    have hci : (f4Q27Matᵀ * D.1 * f4Q27Mat) i 0 = 0 := by simpa [Matrix.mulVec_single_one] using congrFun hc i
    have hT : (f4Q27Matᵀ * D.1 * f4Q27Mat)ᵀ = -(f4Q27Matᵀ * D.1 * f4Q27Mat) := by
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, f4LieAlg_skew D, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    have hri : (f4Q27Matᵀ * D.1 * f4Q27Mat) 0 i = 0 := by
      have := congrFun (congrFun hT i) 0; simp only [Matrix.transpose_apply, Matrix.neg_apply, hci, neg_zero] at this; exact this
    exact ⟨hci, hri⟩
  have htr26 : (f4Mat26 X * f4Mat26 Y).trace = (X.1 * Y.1).trace := by
    have hconj : ((f4Q27Matᵀ * X.1 * f4Q27Mat) * (f4Q27Matᵀ * Y.1 * f4Q27Mat)).trace = (X.1 * Y.1).trace := by
      have hm : (f4Q27Matᵀ * X.1 * f4Q27Mat) * (f4Q27Matᵀ * Y.1 * f4Q27Mat) = f4Q27Matᵀ * (X.1 * Y.1) * f4Q27Mat := by
        calc _ = f4Q27Matᵀ * X.1 * (f4Q27Mat * f4Q27Matᵀ) * Y.1 * f4Q27Mat := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hQm, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      rw [hm, Matrix.trace_mul_cycle, hQm, Matrix.one_mul]
    rw [← hconj]; change ∑ i : Fin 26, (f4Mat26 X * f4Mat26 Y) i i = ∑ i : Fin 27, ((f4Q27Matᵀ * X.1 * f4Q27Mat) * (f4Q27Matᵀ * Y.1 * f4Q27Mat)) i i
    conv_rhs => rw [Fin.sum_univ_succ]
    have h0 : ((f4Q27Matᵀ * X.1 * f4Q27Mat) * (f4Q27Matᵀ * Y.1 * f4Q27Mat)) 0 0 = 0 := by
      rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ => by rw [(hkill0 X k).2, zero_mul]
    rw [h0, zero_add]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply, Matrix.mul_apply]; conv_rhs => rw [Fin.sum_univ_succ]
    rw [(hkill0 X i.succ).1, zero_mul, zero_add]; rfl
  rw [htr26]; exact (f4_killing_form_eq X Y).1

/-! ### 3. Master Summary Theorem and Concrete Non-Vacuity Checks -/

/-- **Master Theorem for Compact `F₄` Lie Algebra, Exponential, Cartan Conjugacy, Dominant Uniqueness & Killing Form:** -/
theorem compact_f4_cartan_conjugacy_master :
    Module.finrank ℝ F4LieAlg = 52 ∧
    (∀ ψ : Fin 4 → ℝ, f4Exp (f4OfCartan ψ) 1 = f4TorusSO8 ψ) ∧
    (∀ D : F4LieAlg, ∃! ψ : Fin 4 → ℝ, IsDominantF4Cartan ψ ∧ ∃ g : CompactF4, f4AdAct g D = f4OfCartan ψ) ∧
    (∀ ψ₁ ψ₂ : Fin 4 → ℝ, (∃ g : CompactF4, f4AdAct g (f4OfCartan ψ₁) = f4OfCartan ψ₂) ↔ ∃ w : F4Weyl, (f4WeylMat w).1 *ᵥ ψ₁ = ψ₂) ∧
    (∀ (D : F4LieAlg) (t : ℝ), ∃ (g : CompactF4) (ψ : Fin 4 → ℝ), g * f4Exp D t * g⁻¹ = f4TorusSO8 ψ) ∧
    (∀ X Y : F4LieAlg, (f4AdMat X * f4AdMat Y).trace = 3 * (f4Mat26 X * f4Mat26 Y).trace ∧
      (f4AdMat X * f4AdMat Y).trace = -18 * dotProduct (f4ToVec52 X) (f4ToVec52 Y)) :=
  ⟨f4LieAlg_finrank, f4Exp_ofCartan_one, f4_exists_unique_dominant_cartan, f4_conj_cartan_iff_weyl,
    f4_exp_exists_conj_torus, fun X Y => ⟨f4_killing_form_eq_26 X Y, (f4_killing_form_eq X Y).2⟩⟩

/-- Concrete non-vacuity check: `f4RegCartan` has `Tr₅₂((ad f4RegCartan)²) = -18 * 156 = -2808` and `f4Exp f4RegCartan 0 = 1`. -/
example : (f4AdMat f4RegCartan * f4AdMat f4RegCartan).trace = -2808 ∧ f4Exp f4RegCartan 0 = 1 :=
  ⟨by rw [f4RegCartan, f4_ad_sq_trace_cartan]; simp [f4RhoVec, dotProduct, Fin.sum_univ_four]; norm_num, f4Exp_zero _⟩

end
end EverythingIsALie.CompactLie.F4Group
