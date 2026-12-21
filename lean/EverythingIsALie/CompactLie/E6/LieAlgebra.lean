/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E6.LieAlgebraBase

/-!
# Exact 78D Classification `E6LieAlg ≃ su(3)³ ⊕ (3, 3, 3)` and `finrank ℝ E6LieAlg = 78`

Builds on `CompactE6LieAlgebraBase` to establish:
1. Matrix-unit trace formula `triEndMat_trace`, Skolem–Noether inner derivations of `M₃(ℂ)`, and
   off-diagonal cofactor rigidity.
2. Exact surjectivity and uniqueness `e6LieAlg_exists_unique_param`, `ℝ`-linear equivalence
   `e6ParamEquiv : ((su3Submodule × su3Submodule × su3Submodule) × TriTensor) ≃ₗ[ℝ] E6LieAlg`,
   and **`Module.finrank ℝ E6LieAlg = 78`**.
-/

namespace EverythingIsALie.CompactLie.E6Group
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group
open EverythingIsALie.CompactLie.E6 EverythingIsALie.CompactLie.E6GUT
noncomputable section

/-! ### 1. Matrix-Unit Trace Formula, Inner Derivations of `M₃(ℂ)`, and Cofactor Rigidity -/

/-- Exact trace of `triEndMat f` summed over the `27` matrix-unit basis elements of `TriC`. -/
lemma triEndMat_trace {f : TriC → TriC}
    (hadd : ∀ M N, f (M + N) = f M + f N) (hsmul : ∀ (c : ℂ) M, f (c • M) = c • f M) :
    (triEndMat f).trace =
      (∑ a : Fin 3, ∑ b : Fin 3, (f (Matrix.single a b 1, 0, 0)).1 a b) +
      (∑ a : Fin 3, ∑ b : Fin 3, (f (0, Matrix.single a b 1, 0)).2.1 a b) +
      (∑ a : Fin 3, ∑ b : Fin 3, (f (0, 0, Matrix.single a b 1)).2.2 a b) := by
  let S := (Fin 3 × Fin 3) ⊕ ((Fin 3 × Fin 3) ⊕ (Fin 3 × Fin 3))
  let eTri : S ≃ Fin 27 :=
    (Equiv.sumCongr finProdFinEquiv (Equiv.sumCongr finProdFinEquiv finProdFinEquiv)).trans
      { toFun := fun | Sum.inl k => ⟨k.1, by omega⟩ | Sum.inr (Sum.inl k) => ⟨9 + k.1, by omega⟩ | Sum.inr (Sum.inr k) => ⟨18 + k.1, by omega⟩
        invFun := fun i => if h0 : i.1 < 9 then Sum.inl ⟨i.1, h0⟩ else if h1 : i.1 < 18 then Sum.inr (Sum.inl ⟨i.1 - 9, by omega⟩) else Sum.inr (Sum.inr ⟨i.1 - 18, by omega⟩)
        left_inv := fun x => by
          rcases x with k | k | k
          · simp [k.2]
          · dsimp only; rw [dif_neg (by omega), dif_pos (by omega)]; congr 2; ext; dsimp; omega
          · dsimp only; rw [dif_neg (by omega), dif_neg (by omega)]; congr 2; ext; dsimp; omega
        right_inv := fun i => by dsimp only; split_ifs <;> (ext; dsimp; try omega) }
  let bTri : S → TriC | Sum.inl p => (Matrix.single p.1 p.2 1, 0, 0) | Sum.inr (Sum.inl p) => (0, Matrix.single p.1 p.2 1, 0) | Sum.inr (Sum.inr p) => (0, 0, Matrix.single p.1 p.2 1)
  let cTri (M : TriC) : S → ℂ | Sum.inl p => M.1 p.1 p.2 | Sum.inr (Sum.inl p) => M.2.1 p.1 p.2 | Sum.inr (Sum.inr p) => M.2.2 p.1 p.2
  let P : Mat27C := Matrix.of fun i j => triToAlbert (bTri (eTri.symm j)) i
  let Q : Mat27C := Matrix.of fun i j => cTri (albertToTri (Pi.single j 1)) (eTri.symm i)
  have hQ (X : Vec27C) (i : Fin 27) : (Q *ᵥ X) i = cTri (albertToTri X) (eTri.symm i) := by
    have hX : X = ∑ j : Fin 27, X j • Pi.single j (1 : ℂ) := funext fun r => by simp [Finset.sum_apply, Pi.single_apply]
    have hsum : ∀ (t : Finset (Fin 27)) (g : Fin 27 → Vec27C), albertToTri (∑ j ∈ t, g j) = ∑ j ∈ t, albertToTri (g j) :=
      fun t => Finset.induction_on t (fun _ => by simpa using albertToTri_smul 0 0) fun a s ha ih g => by rw [Finset.sum_insert ha, albertToTri_add, ih, Finset.sum_insert ha]
    conv_rhs => rw [hX, hsum]
    simp_rw [albertToTri_smul]; simp only [Q, cTri, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rcases eTri.symm i with p | p | p <;> simp [Prod.fst_sum, Prod.snd_sum, Matrix.sum_apply, mul_comm]
  have hdecomp (M : TriC) : M = ∑ s : S, cTri M s • bTri s := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (ext a b; fin_cases a <;> fin_cases b <;>
      simp [S, Fintype.sum_sum_type, Fintype.sum_prod_type, bTri, cTri, Matrix.single, Fin.sum_univ_three])
  have hPQ : P * Q = 1 := Matrix.ext_of_mulVec_single fun j => by
    rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    have hP (v : Vec27C) : P *ᵥ v = triToAlbert (∑ k : Fin 27, v k • bTri (eTri.symm k)) := by
      have hts : ∀ (t : Finset (Fin 27)) (g : Fin 27 → TriC), triToAlbert (∑ k ∈ t, g k) = ∑ k ∈ t, triToAlbert (g k) :=
        fun t => Finset.induction_on t (fun _ => by simpa using triToAlbert_smul 0 0) fun a s ha ih g => by rw [Finset.sum_insert ha, triToAlbert_add, ih, Finset.sum_insert ha]
      rw [hts]; simp_rw [triToAlbert_smul]; funext i; simp [P, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [hP, show (∑ k : Fin 27, (Q *ᵥ Pi.single j 1) k • bTri (eTri.symm k)) = albertToTri (Pi.single j 1) by
      rw [← Equiv.sum_comp eTri]; simp_rw [hQ, eTri.symm_apply_apply]; exact (hdecomp _).symm, triToAlbert_albertToTri]
  rw [show (triEndMat f).trace = (Q * triEndMat f * P).trace by rw [Matrix.trace_mul_cycle, hPQ, Matrix.one_mul]]
  unfold Matrix.trace Matrix.diag; rw [← Equiv.sum_comp eTri]
  have hdiag (s : S) : (Q * triEndMat f * P) (eTri s) (eTri s) = cTri (f (bTri s)) s := by
    rw [show (Q * triEndMat f * P) (eTri s) (eTri s) = (Q *ᵥ (triEndMat f *ᵥ (P *ᵥ Pi.single (eTri s) 1))) (eTri s) by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_single_one]; rfl,
      show P *ᵥ Pi.single (eTri s) 1 = triToAlbert (bTri s) from funext fun i => by simp [P],
      triEndMat_mulVec f hadd hsmul, albertToTri_triToAlbert, hQ, albertToTri_triToAlbert, eTri.symm_apply_apply]
  simp_rw [hdiag]; simp only [S, Fintype.sum_sum_type, Fintype.sum_prod_type, bTri, cTri]; ring

private lemma single_mul_single3 (a b c d : Fin 3) :
    (Matrix.single a b (1 : ℂ) : Mat3C) * Matrix.single c d 1 = if b = c then Matrix.single a d 1 else 0 := by
  ext r s; simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply, Fin.sum_univ_three]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases r <;> fin_cases s <;> simp

private lemma mat3_decomp (A : Mat3C) : A = ∑ a : Fin 3, ∑ b : Fin 3, A a b • (Matrix.single a b 1 : Mat3C) := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.single, Fin.sum_univ_three]

private lemma mat3_eq_zero_of_trace_mul {M : Mat3C} (h : ∀ C : Mat3C, (M * C).trace = 0) : M = 0 := by
  ext i j; have hj := h (Matrix.single j i 1)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single] at hj
  rw [Finset.sum_eq_single i (fun _ _ hi => Finset.sum_eq_zero fun _ _ => by simp [hi.symm]) (fun h => (h (Finset.mem_univ _)).elim),
    Finset.sum_eq_single j (fun _ _ h => by simp [h.symm]) (fun h => (h (Finset.mem_univ _)).elim)] at hj; simpa using hj

private lemma mat3_scalar_of_comm (M : Mat3C) (hcomm : ∀ A : Mat3C, M * A = A * M) :
    M = (M.trace / 3) • (1 : Mat3C) := by
  have h0 (i j : Fin 3) : M i j = if i = j then M 0 0 else 0 := by
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl]
      have h := congrFun (congrFun (hcomm (Matrix.single 0 i 1)) 0) i
      fin_cases i <;> simp [Matrix.mul_apply, Matrix.single] at h ⊢ <;> exact h.symm
    · rw [if_neg hij]
      have h := congrFun (congrFun (hcomm (Matrix.single j j 1)) i) j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.single] at h ⊢ <;> first | exact absurd rfl hij | exact h
  have htr : M.trace = 3 * M 0 0 := by
    simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]; rw [h0 1 1, h0 2 2]; simp; ring
  ext i j; rw [h0, htr]; by_cases hij : i = j <;> simp [hij]

private lemma triEps_exists_one (x : Fin 3) : ∃ p q : Fin 3, triEps p x q = 1 := by
  fin_cases x <;> [exact ⟨2, 1, by simp [triEps, triEpsZ]⟩; exact ⟨0, 2, by simp [triEps, triEpsZ]⟩; exact ⟨1, 0, by simp [triEps, triEpsZ]⟩]

private lemma triEps_eval_single (S : TriTensor) (i₀ a₀ j₀ p q : Fin 3) (hpq : triEps p a₀ q = 1) :
    (∑ a : Fin 3, ∑ b : Fin 3, ∑ k : Fin 3, triEps p a b * S i₀ a k * (Matrix.single q j₀ (1 : ℂ) : Mat3C) b k) = S i₀ a₀ j₀ := by
  have hu (a : Fin 3) : triEps p a q = if a = a₀ then 1 else 0 := by
    fin_cases a₀ <;> fin_cases p <;> fin_cases q <;> (try (simp only [triEps, triEpsZ] at hpq; norm_num at hpq)) <;> (fin_cases a <;> simp [triEps, triEpsZ])
  simp only [Matrix.single, Matrix.of_apply]
  rw [Finset.sum_eq_single a₀ (fun a _ ha => Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun k _ => by by_cases hbq : q = b <;> [subst hbq; skip] <;> simp [hu a, *]) (fun hx => (hx (Finset.mem_univ _)).elim),
      Finset.sum_eq_single q (fun b _ hb => Finset.sum_eq_zero fun k _ => by simp [hb.symm]) (fun hx => (hx (Finset.mem_univ _)).elim),
      Finset.sum_eq_single j₀ (fun k _ hk => by simp [hk.symm]) (fun hx => (hx (Finset.mem_univ _)).elim)]; simp [hpq]

private lemma inner_derivation_mat3 (D : Mat3C → Mat3C)
    (hadd : ∀ A B, D (A + B) = D A + D B) (hsmul : ∀ (c : ℂ) A, D (c • A) = c • D A)
    (hleib : ∀ A B, D (A * B) = D A * B + A * D B) : ∃ M : Mat3C, ∀ A : Mat3C, D A = M * A - A * M := by
  let E (i j : Fin 3) : Mat3C := Matrix.single i j 1; let M : Mat3C := ∑ k : Fin 3, D (E k 0) * E 0 k
  refine ⟨M, fun A => ?_⟩
  have hE (a b : Fin 3) : D (E a b) = M * E a b - E a b * M := by
    have hME : M * E a b = D (E a 0) * E 0 b := by
      simp only [M, Finset.sum_mul, Matrix.mul_assoc, E, single_mul_single3]
      rw [Finset.sum_eq_single a (fun k _ hk => by simp [hk]) (fun h => (h (Finset.mem_univ a)).elim)]; simp
    have hEM : E a b * M = D (E a 0) * E 0 b - D (E a b) := by
      have hterm (k : Fin 3) : E a b * (D (E k 0) * E 0 k) = D (E a b * E k 0) * E 0 k - D (E a b) * (E k 0 * E 0 k) := by
        rw [hleib, Matrix.add_mul, Matrix.mul_assoc (D (E a b)), Matrix.mul_assoc (E a b)]; abel
      simp only [M, Finset.mul_sum, hterm, Finset.sum_sub_distrib]
      have h1 : ∑ k : Fin 3, D (E a b * E k 0) * E 0 k = D (E a 0) * E 0 b := by
        simp only [E, single_mul_single3]
        rw [Finset.sum_eq_single b (fun k _ hk => by rw [if_neg (Ne.symm hk), show D 0 = 0 by simpa using hsmul 0 0, Matrix.zero_mul]) (fun h => (h (Finset.mem_univ b)).elim)]; simp
      have h2 : ∑ k : Fin 3, D (E a b) * (E k 0 * E 0 k) = D (E a b) := by
        rw [← Finset.mul_sum, show ∑ k : Fin 3, E k 0 * E 0 k = (1 : Mat3C) by
          simp only [E, single_mul_single3, ↓reduceIte]; ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.single, Fin.sum_univ_three], Matrix.mul_one]
      rw [h1, h2]
    rw [hME, hEM]; abel
  have hDsum : ∀ (s : Finset (Fin 3)) (g : Fin 3 → Mat3C), D (∑ i ∈ s, g i) = ∑ i ∈ s, D (g i) :=
    fun s => Finset.induction_on s (fun _ => by simpa using hsmul 0 0) fun a t ha ih g => by rw [Finset.sum_insert ha, hadd, ih, Finset.sum_insert ha]
  calc D A = D (∑ a : Fin 3, ∑ b : Fin 3, A a b • E a b) := congrArg D (mat3_decomp A)
    _ = ∑ a : Fin 3, ∑ b : Fin 3, A a b • (M * E a b - E a b * M) := by simp_rw [hDsum, hsmul, hE]
    _ = (∑ a : Fin 3, ∑ b : Fin 3, A a b • (M * E a b)) - (∑ a : Fin 3, ∑ b : Fin 3, A a b • (E a b * M)) := by simp only [smul_sub, Finset.sum_sub_distrib]
    _ = M * (∑ a : Fin 3, ∑ b : Fin 3, A a b • E a b) - (∑ a : Fin 3, ∑ b : Fin 3, A a b • E a b) * M := by simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = M * A - A * M := by rw [← mat3_decomp A]

private lemma adjugate_polar_eq (A₁ A₂ : Mat3C) (j i : Fin 3) :
    ((A₁ + A₂).adjugate - A₁.adjugate - A₂.adjugate) j i =
      ∑ p₁ : Fin 3, ∑ q₁ : Fin 3, ∑ p₂ : Fin 3, ∑ q₂ : Fin 3,
        triEps i p₁ q₁ * triEps j p₂ q₂ * A₁ p₁ p₂ * A₂ q₁ q₂ := by
  fin_cases j <;> fin_cases i <;>
    (simp only [Matrix.adjugate_fin_three, Matrix.sub_apply, Matrix.add_apply, Matrix.of_apply,
      Fin.sum_univ_three, triEps, triEpsZ]; norm_num; ring)

private lemma offdiag_cubic_forces_tensor (fAB fCA : Mat3C → Mat3C)
    (hABa : ∀ A B, fAB (A + B) = fAB A + fAB B) (hABs : ∀ (c : ℂ) A, fAB (c • A) = c • fAB A)
    (hCAa : ∀ A B, fCA (A + B) = fCA A + fCA B) (hCAs : ∀ (c : ℂ) A, fCA (c • A) = c • fCA A)
    (hcub : ∀ A B : Mat3C, (A.adjugate * fAB B).trace = (A * B * fCA A).trace) :
    ∃ T : TriTensor,
      (∀ B, fAB B = Matrix.of fun i j => ∑ a, ∑ b, ∑ k, triEps j a b * T i a k * B b k) ∧
      (∀ A, fCA A = Matrix.of fun i j => ∑ a, ∑ b, ∑ k, triEps j a b * T a k i * A b k) := by
  let E (i j : Fin 3) : Mat3C := Matrix.single i j 1
  have hpol (A₁ A₂ B : Mat3C) :
      (((A₁ + A₂).adjugate - A₁.adjugate - A₂.adjugate) * fAB B).trace = (A₁ * B * fCA A₂ + A₂ * B * fCA A₁).trace := by
    have h1 := hcub (A₁ + A₂) B; have h2 := hcub A₁ B; have h3 := hcub A₂ B
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, hCAa, Matrix.trace_sub, Matrix.trace_add] at h1 ⊢
    linear_combination h1 - h2 - h3
  have hE (p₁ p₂ q₁ q₂ b₂ k₃ : Fin 3) :
      ∑ i₁ : Fin 3, ∑ j₂ : Fin 3, triEps i₁ p₁ q₁ * triEps j₂ p₂ q₂ * fAB (E b₂ k₃) i₁ j₂ =
        (if p₂ = b₂ then fCA (E q₁ q₂) k₃ p₁ else 0) + (if q₂ = b₂ then fCA (E p₁ p₂) k₃ q₁ else 0) := by
    have h := hpol (E p₁ p₂) (E q₁ q₂) (E b₂ k₃)
    have hadjE (j i : Fin 3) : ((E p₁ p₂ + E q₁ q₂).adjugate - (E p₁ p₂).adjugate - (E q₁ q₂).adjugate) j i =
        triEps i p₁ q₁ * triEps j p₂ q₂ := by
      rw [adjugate_polar_eq]
      rw [Finset.sum_eq_single p₁ (fun a _ ha => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [E, Matrix.single, Ne.symm ha]) (fun h => (h (Finset.mem_univ _)).elim)]
      rw [Finset.sum_eq_single q₁ (fun a _ ha => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by simp [E, Matrix.single, Ne.symm ha]) (fun h => (h (Finset.mem_univ _)).elim)]
      rw [Finset.sum_eq_single p₂ (fun a _ ha => Finset.sum_eq_zero fun _ _ => by simp [E, Matrix.single, Ne.symm ha]) (fun h => (h (Finset.mem_univ _)).elim)]
      rw [Finset.sum_eq_single q₂ (fun a _ ha => by simp [E, Matrix.single, Ne.symm ha]) (fun h => (h (Finset.mem_univ _)).elim)]
      simp [E, Matrix.single]
    have hL : (((E p₁ p₂ + E q₁ q₂).adjugate - (E p₁ p₂).adjugate - (E q₁ q₂).adjugate) * fAB (E b₂ k₃)).trace =
        ∑ i₁ : Fin 3, ∑ j₂ : Fin 3, triEps i₁ p₁ q₁ * triEps j₂ p₂ q₂ * fAB (E b₂ k₃) i₁ j₂ := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hadjE]; rw [Finset.sum_comm]
    have hR1 (a₁ a₂ : Fin 3) (M : Mat3C) : (E a₁ a₂ * E b₂ k₃ * M).trace = if a₂ = b₂ then M k₃ a₁ else 0 := by
      rw [show E a₁ a₂ * E b₂ k₃ = if a₂ = b₂ then E a₁ k₃ else 0 from single_mul_single3 a₁ a₂ b₂ k₃]
      split_ifs with h
      · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, E, Matrix.single]
        rw [Finset.sum_eq_single a₁ (fun _ _ h => Finset.sum_eq_zero fun _ _ => by simp [h.symm]) (fun h => (h (Finset.mem_univ _)).elim),
          Finset.sum_eq_single k₃ (fun _ _ h => by simp [h.symm]) (fun h => (h (Finset.mem_univ _)).elim)]; simp
      · simp
    rw [hL, Matrix.trace_add, hR1, hR1] at h; exact h
  have htri_uniq (x p q a : Fin 3) (h1 : triEps x p q = 1) : triEps a p q = if a = x then 1 else 0 := by
    fin_cases x <;> fin_cases p <;> fin_cases q <;>
      (try (simp only [triEps, triEpsZ] at h1; norm_num at h1)) <;> (fin_cases a <;> simp [triEps, triEpsZ])
  have hpick (x : Fin 3) : ∃ p q : Fin 3, triEps x p q = 1 ∧ p ≠ x ∧ q ≠ x := by
    fin_cases x
    · exact ⟨1, 2, by simp [triEps, triEpsZ], by decide, by decide⟩
    · exact ⟨2, 0, by simp [triEps, triEpsZ], by decide, by decide⟩
    · exact ⟨0, 1, by simp [triEps, triEpsZ], by decide, by decide⟩
  have hdiag (i₁ b₂ k₃ : Fin 3) : fAB (E b₂ k₃) i₁ b₂ = 0 := by
    obtain ⟨p₁, q₁, h1, _, _⟩ := hpick i₁; obtain ⟨p₂, q₂, h2, hn1, hn2⟩ := hpick b₂
    have he := hE p₁ p₂ q₁ q₂ b₂ k₃
    rw [if_neg hn1, if_neg hn2, add_zero] at he
    simp only [htri_uniq i₁ p₁ q₁ _ h1, htri_uniq b₂ p₂ q₂ _ h2] at he; simpa using he
  have hskew (i₁ j₂ b₂ k₃ : Fin 3) : fAB (E b₂ k₃) i₁ j₂ = -fAB (E j₂ k₃) i₁ b₂ := by
    by_cases hjb : j₂ = b₂
    · subst hjb; simp [hdiag]
    · obtain ⟨p₁, q₁, h1, _, _⟩ := hpick i₁
      obtain ⟨q₂, hq2, hq2'⟩ : ∃ q₂ : Fin 3, q₂ ≠ j₂ ∧ q₂ ≠ b₂ := by
        fin_cases j₂ <;> fin_cases b₂ <;>
          first | exact absurd rfl hjb | exact ⟨2, by decide, by decide⟩ | exact ⟨1, by decide, by decide⟩ | exact ⟨0, by decide, by decide⟩
      have he1 := hE p₁ b₂ q₁ q₂ b₂ k₃; have he2 := hE p₁ j₂ q₁ q₂ j₂ k₃
      rw [if_pos rfl, if_neg hq2', add_zero] at he1; rw [if_pos rfl, if_neg hq2, add_zero] at he2
      have hcomb := he1.trans he2.symm
      rw [Finset.sum_eq_single i₁ (fun a _ ha => Finset.sum_eq_zero fun _ _ => by simp [htri_uniq i₁ p₁ q₁ a h1, ha])
            (fun hx => (hx (Finset.mem_univ _)).elim),
          Finset.sum_eq_single i₁ (fun a _ ha => Finset.sum_eq_zero fun _ _ => by simp [htri_uniq i₁ p₁ q₁ a h1, ha])
            (fun hx => (hx (Finset.mem_univ _)).elim)] at hcomb
      simp only [h1, one_mul] at hcomb
      fin_cases j₂ <;> fin_cases b₂ <;> fin_cases q₂ <;>
        (try contradiction) <;>
        (simp only [Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, triEps, triEpsZ] at hcomb ⊢;
          norm_num at hcomb ⊢; first | linear_combination hcomb | linear_combination -hcomb)
  let T : TriTensor := fun i a k => ((1 : ℂ) / 2) * ∑ j : Fin 3, ∑ b : Fin 3, triEps j a b * fAB (E b k) i j
  have hfAB_E (b k i j : Fin 3) : fAB (E b k) i j = ∑ a : Fin 3, triEps j a b * T i a k := by
    simp only [T, Fin.sum_univ_three, triEps, triEpsZ]
    fin_cases j <;> fin_cases b <;> simp [hdiag] <;> linear_combination (1 / 2 : ℂ) * hskew i _ _ k
  have hfCA_E (q₁ q₂ k₃ p₁ : Fin 3) : fCA (E q₁ q₂) k₃ p₁ = ∑ a : Fin 3, triEps p₁ a q₁ * T a q₂ k₃ := by
    obtain ⟨b₂, hb2⟩ : ∃ b₂ : Fin 3, b₂ ≠ q₂ := by fin_cases q₂ <;> [exact ⟨1, by decide⟩; exact ⟨0, by decide⟩; exact ⟨0, by decide⟩]
    have he := hE p₁ b₂ q₁ q₂ b₂ k₃; rw [if_pos rfl, if_neg hb2.symm, add_zero] at he
    have hcontr (a : Fin 3) : ∑ j₂ : Fin 3, triEps j₂ b₂ q₂ * triEps j₂ a b₂ = if a = q₂ then -1 else 0 := by
      fin_cases b₂ <;> fin_cases q₂ <;> fin_cases a <;> first | exact absurd rfl hb2 | simp [Fin.sum_univ_three, triEps, triEpsZ]
    have hswap (i₁ : Fin 3) : triEps i₁ p₁ q₁ = -triEps p₁ i₁ q₁ := by
      fin_cases i₁ <;> fin_cases p₁ <;> fin_cases q₁ <;> simp [triEps, triEpsZ]
    rw [← he]; simp_rw [hfAB_E]
    calc ∑ i₁ : Fin 3, ∑ j₂ : Fin 3, triEps i₁ p₁ q₁ * triEps j₂ b₂ q₂ * ∑ a : Fin 3, triEps j₂ a b₂ * T i₁ a k₃
        = ∑ i₁ : Fin 3, triEps i₁ p₁ q₁ * ∑ a : Fin 3, (∑ j₂ : Fin 3, triEps j₂ b₂ q₂ * triEps j₂ a b₂) * T i₁ a k₃ := by
            refine Finset.sum_congr rfl fun i₁ _ => ?_
            simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j₂ _ => by ring
      _ = ∑ i₁ : Fin 3, triEps p₁ i₁ q₁ * T i₁ q₂ k₃ := by
            refine Finset.sum_congr rfl fun i₁ _ => ?_
            simp only [hcontr, ite_mul, neg_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hswap]; ring
  have hexpand (g : Mat3C → Mat3C) (ha : ∀ A B, g (A + B) = g A + g B) (hs : ∀ (c : ℂ) A, g (c • A) = c • g A)
      (S : TriTensor) (hgE : ∀ b k i j, g (E b k) i j = ∑ a : Fin 3, triEps j a b * S i a k) (M : Mat3C) :
      g M = Matrix.of fun i j => ∑ a, ∑ b, ∑ k, triEps j a b * S i a k * M b k := by
    have hsum : ∀ (s : Finset (Fin 3)) (h : Fin 3 → Mat3C), g (∑ i ∈ s, h i) = ∑ i ∈ s, g (h i) :=
      fun s => Finset.induction_on s (fun _ => by simpa using hs 0 0) fun a t ha' ih h => by rw [Finset.sum_insert ha', ha, ih, Finset.sum_insert ha']
    conv_lhs => rw [mat3_decomp M]
    simp_rw [hsum, hs]; ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    simp_rw [show ∀ b k, g (Matrix.single b k 1) i j = ∑ a, triEps j a b * S i a k from fun b k => hgE b k i j, Finset.mul_sum]
    rw [Finset.sum_comm]; conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring
  exact ⟨T, hexpand fAB hABa hABs T hfAB_E, hexpand fCA hCAa hCAs (fun i a k => T a k i) hfCA_E⟩

/-! ### 2. Exact Classification `e6LieAlg_exists_unique_param`, `e6ParamEquiv`, and `finrank = 78` -/

private lemma e6LieAlg_tri_identities (X : Mat27C) (hX : X ∈ E6LieAlg) :
    (∀ A B C, (B * C * (matToTriOp X (A, 0, 0)).1 + C * A * (matToTriOp X (0, B, 0)).2.1 +
      A * B * (matToTriOp X (0, 0, C)).2.2).trace = 0) ∧
    (∀ A B, (A.adjugate * (matToTriOp X (0, B, 0)).1).trace = (A * B * (matToTriOp X (A, 0, 0)).2.2).trace) ∧
    (∀ B C, (B.adjugate * (matToTriOp X (0, 0, C)).2.1).trace = (B * C * (matToTriOp X (0, B, 0)).1).trace) := by
  have hXtri := (mem_E6LieAlg_iff_tri X).mp hX
  have hlin (A B C : Mat3C) (s t u : ℂ) : matToTriOp X (s • A, t • B, u • C) =
      (s • (matToTriOp X (A, 0, 0)).1 + t • (matToTriOp X (0, B, 0)).1 + u • (matToTriOp X (0, 0, C)).1,
       s • (matToTriOp X (A, 0, 0)).2.1 + t • (matToTriOp X (0, B, 0)).2.1 + u • (matToTriOp X (0, 0, C)).2.1,
       s • (matToTriOp X (A, 0, 0)).2.2 + t • (matToTriOp X (0, B, 0)).2.2 + u • (matToTriOp X (0, 0, C)).2.2) := by
    have h1 : (s • A, t • B, u • C) = s • (A, (0 : Mat3C), (0 : Mat3C)) +
        (t • ((0 : Mat3C), B, (0 : Mat3C)) + u • ((0 : Mat3C), (0 : Mat3C), C)) :=
      Prod.ext (by simp) (Prod.ext (by simp) (by simp))
    rw [h1, matToTriOp_add, matToTriOp_add, matToTriOp_smul, matToTriOp_smul, matToTriOp_smul]
    exact Prod.ext (by simp [add_assoc]) (Prod.ext (by simp [add_assoc]) (by simp [add_assoc]))
  refine ⟨fun A B C => ?_, fun A B => ?_, fun B C => ?_⟩
  · let P (s t u : ℂ) := triCubicDeriv (s • A, t • B, u • C) (matToTriOp X (s • A, t • B, u • C))
    have hc : P 1 1 1 - P 1 1 0 - P 1 0 1 - P 0 1 1 + P 1 0 0 + P 0 1 0 + P 0 0 1 = 0 := by
      have hd (s t u : ℂ) : P s t u = 0 := hXtri.2 _
      linear_combination hd 1 1 1 - hd 1 1 0 - hd 1 0 1 - hd 0 1 1 + hd 1 0 0 + hd 0 1 0 + hd 0 0 1
    simp [P, hlin, triCubicDeriv, Matrix.adjugate_smul, Matrix.sub_mul, Matrix.mul_add, Matrix.trace_add, Matrix.trace_sub] at hc
    simp only [Matrix.trace_add]; linear_combination -hc
  · let P (s t : ℂ) := triCubicDeriv (s • A, t • B, (0 : Mat3C)) (matToTriOp X (s • A, t • B, 0))
    have hc : P 1 1 + P (-1) 1 - 2 * P 0 1 = 0 := by
      have hd (s t : ℂ) : P s t = 0 := hXtri.2 _; linear_combination hd 1 1 + hd (-1) 1 - 2 * hd 0 1
    have hl (s t : ℂ) : matToTriOp X (s • A, t • B, 0) =
        (s • (matToTriOp X (A, 0, 0)).1 + t • (matToTriOp X (0, B, 0)).1, s • (matToTriOp X (A, 0, 0)).2.1 + t • (matToTriOp X (0, B, 0)).2.1,
         s • (matToTriOp X (A, 0, 0)).2.2 + t • (matToTriOp X (0, B, 0)).2.2) := by simpa using hlin A B 0 s t 0
    simp [P, hl, triCubicDeriv, Matrix.adjugate_smul, Matrix.mul_add, Matrix.trace_add] at hc
    linear_combination (1 / 2 : ℂ) * hc
  · let P (t u : ℂ) := triCubicDeriv ((0 : Mat3C), t • B, u • C) (matToTriOp X (0, t • B, u • C))
    have hc : P 1 1 + P (-1) 1 - 2 * P 0 1 = 0 := by
      have hd (t u : ℂ) : P t u = 0 := hXtri.2 _; linear_combination hd 1 1 + hd (-1) 1 - 2 * hd 0 1
    have hl (t u : ℂ) : matToTriOp X (0, t • B, u • C) =
        (t • (matToTriOp X (0, B, 0)).1 + u • (matToTriOp X (0, 0, C)).1, t • (matToTriOp X (0, B, 0)).2.1 + u • (matToTriOp X (0, 0, C)).2.1,
         t • (matToTriOp X (0, B, 0)).2.2 + u • (matToTriOp X (0, 0, C)).2.2) := by simpa using hlin 0 B C 0 t u
    simp [P, hl, triCubicDeriv, Matrix.adjugate_smul, Matrix.mul_add, Matrix.trace_add] at hc
    linear_combination (1 / 2 : ℂ) * hc

private lemma e6LieAlg_diag_part (X : Mat27C) (hX : X ∈ E6LieAlg) :
    ∃ X₁ X₂ X₃ : su3Submodule, ∀ A B C : Mat3C,
      (matToTriOp X (A, 0, 0)).1 = X₁.1 * A - A * X₂.1 ∧
      (matToTriOp X (0, B, 0)).2.1 = X₂.1 * B - B * X₃.1 ∧
      (matToTriOp X (0, 0, C)).2.2 = X₃.1 * C - C * X₁.1 := by
  have hXtri := (mem_E6LieAlg_iff_tri X).mp hX
  let f := matToTriOp X; have hfA := matToTriOp_add X; have hfS := matToTriOp_smul X
  have hXeq : X = triEndMat f := Matrix.ext_of_mulVec_single fun j => by
    rw [triEndMat_mulVec f hfA hfS]; simp [f, matToTriOp, triToAlbert_albertToTri]
  have hfsk : ∀ M N : TriC, triHerm (f M) N + triHerm M (f N) = 0 :=
    (triEndMat_skewHerm_iff hfA hfS).mp (by rw [← hXeq]; exact hXtri.1)
  obtain ⟨h111, _, _⟩ := e6LieAlg_tri_identities X hX
  let fAA (A : Mat3C) := (f (A, 0, 0)).1; let fBB (B : Mat3C) := (f (0, B, 0)).2.1; let fCC (C : Mat3C) := (f (0, 0, C)).2.2
  have hleib_pre (A B : Mat3C) : fBB (A * B) = (fAA A - fAA 1 * A) * B + A * fBB B := by
    apply sub_eq_zero.mp; apply mat3_eq_zero_of_trace_mul; intro C
    have hAB := h111 A B C; have h1B := h111 1 (A * B) C
    simp only [Matrix.trace_add, Matrix.one_mul, Matrix.mul_one] at hAB h1B
    have c1 : (B * C * fAA A).trace = (fAA A * B * C).trace := by rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    have c2 : (C * A * fBB B).trace = (A * fBB B * C).trace := by rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
    have c3 : (A * B * C * fAA 1).trace = (fAA 1 * A * B * C).trace := by
      rw [Matrix.trace_mul_comm _ (fAA 1), ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    have c4 : (C * fBB (A * B)).trace = (fBB (A * B) * C).trace := Matrix.trace_mul_comm _ _
    rw [c1, c2] at hAB; rw [c3, c4] at h1B
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.trace_sub, Matrix.trace_add]; linear_combination h1B - hAB
  have hfBB_eq (A : Mat3C) : fBB A = (fAA A - fAA 1 * A) + A * fBB 1 := by simpa using hleib_pre A 1
  let D (A : Mat3C) : Mat3C := fAA A - fAA 1 * A
  obtain ⟨M₀, hM₀⟩ := inner_derivation_mat3 D
    (fun A B => by
      have ha : fAA (A + B) = fAA A + fAA B := by simpa [fAA] using congrArg Prod.fst (hfA (A, 0, 0) (B, 0, 0))
      dsimp only [D]; rw [ha, Matrix.mul_add]; abel)
    (fun c A => by
      have hs : fAA (c • A) = c • fAA A := by simpa [fAA] using congrArg Prod.fst (hfS c (A, 0, 0))
      dsimp only [D]; rw [hs, Matrix.mul_smul, smul_sub])
    (fun A B => by
      have h1 := hleib_pre A B; rw [hfBB_eq (A * B), hfBB_eq B] at h1
      dsimp only [D] at h1 ⊢; rw [Matrix.mul_add, ← Matrix.mul_assoc A B] at h1
      exact add_right_cancel (b := A * B * fBB 1) (by rw [h1]; abel))
  let Y₁ : Mat3C := M₀ + fAA 1; let Y₂ : Mat3C := M₀; let Y₃ : Mat3C := M₀ - fBB 1
  have hAA (A : Mat3C) : fAA A = Y₁ * A - A * Y₂ := by
    have h := hM₀ A; dsimp only [D] at h; dsimp only [Y₁, Y₂]
    rw [Matrix.add_mul, ← sub_eq_zero,
      show fAA A - (M₀ * A + fAA 1 * A - A * M₀) = (fAA A - fAA 1 * A) - (M₀ * A - A * M₀) by abel, h, sub_self]
  have hBB (B : Mat3C) : fBB B = Y₂ * B - B * Y₃ := by
    rw [hfBB_eq B, show fAA B - fAA 1 * B = D B from rfl, hM₀ B]; simp only [Y₂, Y₃, Matrix.mul_sub]; abel
  have hCC (C : Mat3C) : fCC C = Y₃ * C - C * Y₁ := by
    apply sub_eq_zero.mp; apply mat3_eq_zero_of_trace_mul; intro A
    have h : (1 * C * fAA A + C * A * fBB 1 + A * 1 * fCC C).trace = 0 := h111 A 1 C
    rw [hAA A, hBB 1] at h
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_add, Matrix.trace_sub] at h ⊢
    have e1 : (C * (Y₁ * A)).trace = (C * Y₁ * A).trace := by rw [Matrix.mul_assoc]
    have e2 : (C * (A * Y₂)).trace = (C * A * Y₂).trace := by rw [Matrix.mul_assoc]
    have e3 : (C * A * Y₃).trace = (Y₃ * C * A).trace := by rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
    have e4 : (A * fCC C).trace = (fCC C * A).trace := Matrix.trace_mul_comm _ _
    rw [e1, e2, e3, e4] at h; linear_combination h
  have hYsk (P Q : Mat3C) (hsk : ∀ A B : Mat3C, ((P * A - A * Q)ᴴ * B).trace + (Aᴴ * (P * B - B * Q)).trace = 0) :
      ∀ A : Mat3C, (P + Pᴴ) * A = A * (Q + Qᴴ) := fun A => by
    apply sub_eq_zero.mp; apply mat3_eq_zero_of_trace_mul; intro B
    have h := hsk A Bᴴ
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Matrix.trace_sub] at h ⊢
    have hst := congrArg star h
    simp only [star_zero, star_add, star_sub, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose] at hst
    have q1 : (B * (P * A)).trace = (P * A * B).trace := Matrix.trace_mul_comm _ _
    have q2 : (B * Pᴴ * A).trace = (Pᴴ * A * B).trace := by rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    have q3 : (B * (A * Q)).trace = (A * Q * B).trace := Matrix.trace_mul_comm _ _
    have q4 : (Qᴴ * B * A).trace = (A * Qᴴ * B).trace := by rw [Matrix.trace_mul_cycle]
    rw [q1, q2, q3, q4] at hst; linear_combination hst
  have hsk12 := hYsk Y₁ Y₂ fun A B => by
    have h := hfsk (A, 0, 0) (B, 0, 0); simp only [triHerm, Matrix.conjTranspose_zero, Matrix.zero_mul,
      Matrix.mul_zero, Matrix.trace_zero, add_zero] at h; simpa [fAA, hAA] using h
  have hsk23 := hYsk Y₂ Y₃ fun A B => by
    have h := hfsk (0, A, 0) (0, B, 0); simp only [triHerm, Matrix.conjTranspose_zero, Matrix.zero_mul,
      Matrix.mul_zero, Matrix.trace_zero, zero_add, add_zero] at h; simpa [fBB, hBB] using h
  have hY12_eq : Y₁ + Y₁ᴴ = Y₂ + Y₂ᴴ := by simpa using hsk12 1
  have hY23_eq : Y₂ + Y₂ᴴ = Y₃ + Y₃ᴴ := by simpa using hsk23 1
  have htr12 : Y₁.trace = Y₂.trace := by
    have h := hXtri.2 (1, 0, 0)
    simp only [triCubicDeriv, Matrix.adjugate_one, Matrix.adjugate_zero, Matrix.zero_mul, sub_zero,
      Matrix.one_mul, Matrix.mul_zero, Matrix.trace_zero, add_zero] at h
    have hf1 : (f (1, 0, 0)).1 = Y₁ - Y₂ := by simpa [fAA] using hAA 1
    rw [show (matToTriOp X (1, 0, 0)).1 = (f (1, 0, 0)).1 from rfl, hf1, Matrix.trace_sub] at h; exact sub_eq_zero.mp h
  have htr23 : Y₂.trace = Y₃.trace := by
    have h := hXtri.2 (0, 1, 0)
    simp only [triCubicDeriv, Matrix.adjugate_one, Matrix.adjugate_zero, Matrix.zero_mul, sub_zero,
      Matrix.one_mul, Matrix.mul_zero, Matrix.trace_zero, zero_add, add_zero] at h
    have hf1 : (f (0, 1, 0)).2.1 = Y₂ - Y₃ := by simpa [fBB] using hBB 1
    rw [show (matToTriOp X (0, 1, 0)).2.1 = (f (0, 1, 0)).2.1 from rfl, hf1, Matrix.trace_sub] at h; exact sub_eq_zero.mp h
  set c_sc : ℂ := Y₁.trace / 3
  have hY1H : Y₁ + Y₁ᴴ = (c_sc + star c_sc) • (1 : Mat3C) := by
    have hs := mat3_scalar_of_comm (Y₁ + Y₁ᴴ) (fun A => by rw [hsk12 A, ← hY12_eq])
    rw [Matrix.trace_add, Matrix.trace_conjTranspose] at hs; simpa [c_sc, add_div] using hs
  let X₁ : Mat3C := Y₁ - c_sc • 1; let X₂ : Mat3C := Y₂ - c_sc • 1; let X₃ : Mat3C := Y₃ - c_sc • 1
  have hX1 : X₁ ∈ su3Submodule := ⟨by simp only [X₁, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]; rw [eq_sub_of_add_eq' hY1H, add_smul]; abel,
    by simp [X₁, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, c_sc]⟩
  have hX2 : X₂ ∈ su3Submodule := ⟨by simp only [X₂, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]; rw [eq_sub_of_add_eq' (hY12_eq.symm.trans hY1H), add_smul]; abel,
    by simp [X₂, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, c_sc, ← htr12]⟩
  have hX3 : X₃ ∈ su3Submodule := ⟨by simp only [X₃, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]; rw [eq_sub_of_add_eq' (hY23_eq.symm.trans (hY12_eq.symm.trans hY1H)), add_smul]; abel,
    by simp [X₃, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, c_sc, ← htr23, ← htr12]⟩
  refine ⟨⟨X₁, hX1⟩, ⟨X₂, hX2⟩, ⟨X₃, hX3⟩, fun A B C => ⟨?_, ?_, ?_⟩⟩
  · change fAA A = _; rw [hAA]; simp only [X₁, X₂, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]; abel
  · change fBB B = _; rw [hBB]; simp only [X₂, X₃, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]; abel
  · change fCC C = _; rw [hCC]; simp only [X₃, X₁, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]; abel

private lemma e6LieAlg_exists_param (X : Mat27C) (hX : X ∈ E6LieAlg) :
    ∃ p : (su3Submodule × su3Submodule × su3Submodule) × TriTensor,
      e6ParamMat p.1.1.1 p.1.2.1.1 p.1.2.2.1 p.2 = X := by
  have hXtri := (mem_E6LieAlg_iff_tri X).mp hX
  let f := matToTriOp X; have hfA := matToTriOp_add X; have hfS := matToTriOp_smul X
  have hXeq : X = triEndMat f := Matrix.ext_of_mulVec_single fun j => by
    rw [triEndMat_mulVec f hfA hfS]; simp [f, matToTriOp, triToAlbert_albertToTri]
  have hfsk : ∀ M N : TriC, triHerm (f M) N + triHerm M (f N) = 0 :=
    (triEndMat_skewHerm_iff hfA hfS).mp (by rw [← hXeq]; exact hXtri.1)
  obtain ⟨X₁, X₂, X₃, hdiag⟩ := e6LieAlg_diag_part X hX
  obtain ⟨_, h210, h021⟩ := e6LieAlg_tri_identities X hX
  let fAB (B : Mat3C) := (f (0, B, 0)).1; let fAC (C : Mat3C) := (f (0, 0, C)).1
  let fBA (A : Mat3C) := (f (A, 0, 0)).2.1; let fBC (C : Mat3C) := (f (0, 0, C)).2.1
  let fCA (A : Mat3C) := (f (A, 0, 0)).2.2; let fCB (B : Mat3C) := (f (0, B, 0)).2.2
  obtain ⟨T, hAB, hCA⟩ := offdiag_cubic_forces_tensor fAB fCA
    (fun A B => by simpa [fAB] using congrArg Prod.fst (hfA (0, A, 0) (0, B, 0)))
    (fun c A => by simpa [fAB] using congrArg Prod.fst (hfS c (0, A, 0)))
    (fun A B => by simpa [fCA] using congrArg (fun p : TriC => p.2.2) (hfA (A, 0, 0) (B, 0, 0)))
    (fun c A => by simpa [fCA] using congrArg (fun p : TriC => p.2.2) (hfS c (A, 0, 0))) h210
  obtain ⟨T', hBC, hAB'⟩ := offdiag_cubic_forces_tensor fBC fAB
    (fun A B => by simpa [fBC] using congrArg (fun p : TriC => p.2.1) (hfA (0, 0, A) (0, 0, B)))
    (fun c A => by simpa [fBC] using congrArg (fun p : TriC => p.2.1) (hfS c (0, 0, A)))
    (fun A B => by simpa [fAB] using congrArg Prod.fst (hfA (0, A, 0) (0, B, 0)))
    (fun c A => by simpa [fAB] using congrArg Prod.fst (hfS c (0, A, 0))) h021
  have hT'_eq (i j k : Fin 3) : T' i j k = T k i j := by
    obtain ⟨p, q, hpq⟩ := triEps_exists_one i
    have h := congrFun (congrFun ((hAB (Matrix.single q j 1)).symm.trans (hAB' (Matrix.single q j 1))) k) p
    simp only [Matrix.of_apply] at h
    rw [triEps_eval_single T k i j p q hpq, triEps_eval_single (fun a b c => T' b c a) k i j p q hpq] at h; exact h.symm
  have hadj_uniq (g₁ g₂ : Mat3C → Mat3C) (h : ∀ A B : Mat3C, (Aᴴ * g₁ B).trace = (Aᴴ * g₂ B).trace) (B : Mat3C) : g₁ B = g₂ B := by
    apply sub_eq_zero.mp; apply mat3_eq_zero_of_trace_mul; intro C
    have hc := h Cᴴ B; rw [Matrix.conjTranspose_conjTranspose] at hc
    rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_mul_comm _ C, Matrix.trace_mul_comm _ C, hc, sub_self]
  have hBA := hadj_uniq fBA (fun A => -(triTensorH T (A, 0, 0)).2.1) fun B A => by
    have h1 := hfsk (0, B, 0) (A, 0, 0); simp only [triHerm, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.trace_zero, zero_add, add_zero] at h1
    change ((fAB B)ᴴ * A).trace + (Bᴴ * fBA A).trace = 0 at h1; rw [hAB B, triHerm_tensor_adj B A T] at h1
    rw [Matrix.mul_neg, Matrix.trace_neg]; dsimp only [triTensorH] at h1 ⊢; linear_combination h1
  have hCB := hadj_uniq fCB (fun B => -(triTensorH T (0, B, 0)).2.2) fun C B => by
    have h1 := hfsk (0, 0, C) (0, B, 0); simp only [triHerm, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.trace_zero, zero_add, add_zero] at h1
    change ((fBC C)ᴴ * B).trace + (Cᴴ * fCB B).trace = 0 at h1
    rw [hBC C, show (Matrix.of fun i j => ∑ a, ∑ b, ∑ k, triEps j a b * T' i a k * C b k) = Matrix.of fun i j => ∑ a, ∑ b, ∑ k, triEps j a b * T k i a * C b k by ext; simp [hT'_eq],
      triHerm_tensor_adj C B (fun i a k => T k i a)] at h1; rw [Matrix.mul_neg, Matrix.trace_neg]; dsimp only [triTensorH] at h1 ⊢; linear_combination h1
  have hAC := hadj_uniq fAC (fun C => -(triTensorH T (0, 0, C)).1) fun A C => by
    have h1 := hfsk (A, 0, 0) (0, 0, C); simp only [triHerm, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.trace_zero, zero_add, add_zero] at h1
    change ((fCA A)ᴴ * C).trace + (Aᴴ * fAC C).trace = 0 at h1; rw [hCA A, triHerm_tensor_adj A C (fun i a k => T a k i)] at h1
    rw [Matrix.mul_neg, Matrix.trace_neg]; dsimp only [triTensorH] at h1 ⊢; linear_combination h1
  refine ⟨((X₁, X₂, X₃), T), ?_⟩; rw [hXeq, e6ParamMat]; congr 1; funext ⟨A, B, C⟩
  have hsp : f (A, B, C) = f (A, 0, 0) + (f (0, B, 0) + f (0, 0, C)) := by rw [← hfA, ← hfA]; exact congrArg f (Prod.ext (by simp) (Prod.ext (by simp) (by simp)))
  obtain ⟨hd1, hd2, hd3⟩ := hdiag A B C
  have hBC' : fBC C = (triTensorL T (A, B, C)).2.1 := by rw [hBC C]; ext; simp [triTensorL, hT'_eq]
  rw [hsp, e6ParamTri, triTensorMap]; refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [Prod.fst_add, Prod.fst_sub, su3TriMap, ← hd1]; change (f (A, 0, 0)).1 + ((triTensorL T (A, B, C)).1 - (triTensorH T (A, B, C)).1) = _
    rw [show (triTensorL T (A, B, C)).1 = fAB B from (hAB B).symm, show (triTensorH T (A, B, C)).1 = -fAC C by rw [hAC C]; simp [triTensorH]]; simp only [fAB, fAC]; abel
  · simp only [Prod.snd_add, Prod.snd_sub, Prod.fst_add, Prod.fst_sub, su3TriMap, ← hd2]; change (f (0, B, 0)).2.1 + ((triTensorL T (A, B, C)).2.1 - (triTensorH T (A, B, C)).2.1) = _
    rw [← hBC', show (triTensorH T (A, B, C)).2.1 = -fBA A by rw [hBA A]; simp [triTensorH]]; simp only [fBA, fBC]; abel
  · simp only [Prod.snd_add, Prod.snd_sub, su3TriMap, ← hd3]; change (f (0, 0, C)).2.2 + ((triTensorL T (A, B, C)).2.2 - (triTensorH T (A, B, C)).2.2) = _
    rw [show (triTensorL T (A, B, C)).2.2 = fCA A from (hCA A).symm, show (triTensorH T (A, B, C)).2.2 = -fCB B by rw [hCB B]; simp [triTensorH]]; simp only [fCA, fCB]; abel

private lemma e6ParamMat_inj :
    Function.Injective fun p : (su3Submodule × su3Submodule × su3Submodule) × TriTensor =>
      e6ParamMat p.1.1.1 p.1.2.1.1 p.1.2.2.1 p.2 := by
  rintro ⟨⟨⟨A₁, hA1⟩, ⟨A₂, hA2⟩, ⟨A₃, hA3⟩⟩, S⟩ ⟨⟨⟨X₁, hX1⟩, ⟨X₂, hX2⟩, ⟨X₃, hX3⟩⟩, T⟩ hEq
  have hact (M : TriC) : e6ParamTri A₁ A₂ A₃ S M = e6ParamTri X₁ X₂ X₃ T M := by
    have hm := congrArg (fun Z : Mat27C => albertToTri (Z *ᵥ triToAlbert M)) hEq
    simpa only [e6ParamMat, triEndMat_mulVec _ (e6ParamTri_add _ _ _ _) (e6ParamTri_smul _ _ _ _), albertToTri_triToAlbert] using hm
  have h0m : (Matrix.of fun _ _ : Fin 3 => (0 : ℂ)) = 0 := by ext; rfl
  have h12 : A₁ - X₁ = A₂ - X₂ := by
    have h := congrArg Prod.fst (hact (1, 0, 0))
    simp only [e6ParamTri, su3TriMap, triTensorMap, triTensorL, triTensorH, Prod.fst_add, Prod.fst_sub,
      Matrix.mul_one, Matrix.one_mul, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, h0m, sub_zero, add_zero] at h
    exact eq_of_sub_eq_zero (by rw [show A₁ - X₁ - (A₂ - X₂) = (A₁ - A₂) - (X₁ - X₂) by abel, h, sub_self])
  have h23 : A₂ - X₂ = A₃ - X₃ := by
    have h := congrArg (fun p : TriC => p.2.1) (hact (0, 1, 0))
    simp only [e6ParamTri, su3TriMap, triTensorMap, triTensorL, triTensorH, Prod.snd_add, Prod.snd_sub, Prod.fst_add, Prod.fst_sub,
      Matrix.mul_one, Matrix.one_mul, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, h0m, sub_zero, add_zero] at h
    exact eq_of_sub_eq_zero (by rw [show A₂ - X₂ - (A₃ - X₃) = (A₂ - A₃) - (X₂ - X₃) by abel, h, sub_self])
  have hcomm (M : Mat3C) : (A₁ - X₁) * M = M * (A₁ - X₁) := by
    have h := congrArg Prod.fst (hact (M, 0, 0))
    simp only [e6ParamTri, su3TriMap, triTensorMap, triTensorL, triTensorH, Prod.fst_add, Prod.fst_sub,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero, h0m, sub_zero, add_zero] at h
    rw [Matrix.sub_mul, h12, Matrix.mul_sub]
    exact eq_of_sub_eq_zero (by rw [show A₁ * M - X₁ * M - (M * A₂ - M * X₂) = (A₁ * M - M * A₂) - (X₁ * M - M * X₂) by abel, h, sub_self])
  have hA1 : A₁ = X₁ := sub_eq_zero.mp (by rw [mat3_scalar_of_comm (A₁ - X₁) hcomm, Matrix.trace_sub, hA1.2, hX1.2, sub_self, zero_div, zero_smul])
  have hA2 : A₂ = X₂ := sub_eq_zero.mp (h12.symm.trans (sub_eq_zero.mpr hA1))
  have hA3 : A₃ = X₃ := sub_eq_zero.mp (h23.symm.trans (sub_eq_zero.mpr hA2))
  have hST : S = T := funext fun i => funext fun a => funext fun k => by
    obtain ⟨p, q, hpq⟩ := triEps_exists_one a
    have h := congrFun (congrFun (congrArg Prod.fst (hact (0, Matrix.single q k 1, 0))) i) p
    simp only [e6ParamTri, su3TriMap, triTensorMap, triTensorL, triTensorH, Prod.fst_add, Prod.fst_sub,
      Matrix.zero_mul, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, h0m, sub_zero, zero_add, Matrix.of_apply] at h
    rwa [triEps_eval_single S i a k p q hpq, triEps_eval_single T i a k p q hpq] at h
  exact Prod.ext (Prod.ext (Subtype.ext hA1) (Prod.ext (Subtype.ext hA2) (Subtype.ext hA3))) hST

/-- **Exact Classification of `E6LieAlg`:** every `X ∈ E6LieAlg` has a unique representation
`X = e6ParamMat X₁ X₂ X₃ T` with `X₁, X₂, X₃ ∈ su(3)` and `T : TriTensor`. -/
theorem e6LieAlg_exists_unique_param (X : Mat27C) (hX : X ∈ E6LieAlg) :
    ∃! p : (su3Submodule × su3Submodule × su3Submodule) × TriTensor,
      e6ParamMat p.1.1.1 p.1.2.1.1 p.1.2.2.1 p.2 = X := by
  obtain ⟨p, hp⟩ := e6LieAlg_exists_param X hX
  exact ⟨p, hp, fun q hq => e6ParamMat_inj (hq.trans hp.symm)⟩

private lemma e6ParamMat_add_eq (X₁ X₂ X₃ Y₁ Y₂ Y₃ : Mat3C) (T S : TriTensor) :
    e6ParamMat (X₁ + Y₁) (X₂ + Y₂) (X₃ + Y₃) (T + S) = e6ParamMat X₁ X₂ X₃ T + e6ParamMat Y₁ Y₂ Y₃ S :=
  Matrix.ext_of_mulVec_single fun j => by
    rw [Matrix.add_mulVec, e6ParamMat, e6ParamMat, e6ParamMat, triEndMat_mulVec _ (e6ParamTri_add _ _ _ _) (e6ParamTri_smul _ _ _ _),
      triEndMat_mulVec _ (e6ParamTri_add _ _ _ _) (e6ParamTri_smul _ _ _ _), triEndMat_mulVec _ (e6ParamTri_add _ _ _ _) (e6ParamTri_smul _ _ _ _), ← triToAlbert_add]
    congr 1; set M := albertToTri (Pi.single j 1)
    have hsu : su3TriMap (X₁ + Y₁) (X₂ + Y₂) (X₃ + Y₃) M = su3TriMap X₁ X₂ X₃ M + su3TriMap Y₁ Y₂ Y₃ M := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (simp only [su3TriMap, Prod.fst_add, Prod.snd_add, Matrix.add_mul, Matrix.mul_add]; abel)
    have hL : triTensorL (T + S) M = triTensorL T M + triTensorL S M := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (ext i k; simp only [triTensorL, Prod.fst_add, Prod.snd_add, Matrix.add_apply, Matrix.of_apply, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    have hH : triTensorH (T + S) M = triTensorH T M + triTensorH S M := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (ext i k; simp only [triTensorH, Prod.fst_add, Prod.snd_add, Matrix.add_apply, Matrix.of_apply, Pi.add_apply, star_add, mul_add, add_mul, Finset.sum_add_distrib])
    simp only [e6ParamTri, triTensorMap, hsu, hL, hH]; abel

private lemma e6ParamMat_smul_eq (r : ℝ) (X₁ X₂ X₃ : Mat3C) (T : TriTensor) :
    e6ParamMat (r • X₁) (r • X₂) (r • X₃) (r • T) = r • e6ParamMat X₁ X₂ X₃ T :=
  Matrix.ext_of_mulVec_single fun j => by
    rw [show (r • e6ParamMat X₁ X₂ X₃ T) *ᵥ Pi.single j 1 = (r : ℂ) • (e6ParamMat X₁ X₂ X₃ T *ᵥ Pi.single j 1) by
      funext i; simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul, mul_assoc, ← Finset.mul_sum],
      e6ParamMat, e6ParamMat, triEndMat_mulVec _ (e6ParamTri_add _ _ _ _) (e6ParamTri_smul _ _ _ _),
      triEndMat_mulVec _ (e6ParamTri_add _ _ _ _) (e6ParamTri_smul _ _ _ _), ← triToAlbert_smul]
    congr 1; set M := albertToTri (Pi.single j 1)
    have hsu : su3TriMap (r • X₁) (r • X₂) (r • X₃) M = (r : ℂ) • su3TriMap X₁ X₂ X₃ M := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (ext i k; simp [su3TriMap, Complex.real_smul]; ring)
    have hL : triTensorL (r • T) M = (r : ℂ) • triTensorL T M := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_); all_goals
        ext i k; simp only [triTensorL, Prod.smul_fst, Prod.smul_snd, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have hH : triTensorH (r • T) M = (r : ℂ) • triTensorH T M := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_); all_goals
        ext i k; simp only [triTensorH, Prod.smul_fst, Prod.smul_snd, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp only [e6ParamTri, triTensorMap, hsu, hL, hH, smul_add, smul_sub]

private def e6ParamLin : ((su3Submodule × su3Submodule × su3Submodule) × TriTensor) →ₗ[ℝ] E6LieAlg where
  toFun p := ⟨e6ParamMat p.1.1.1 p.1.2.1.1 p.1.2.2.1 p.2, e6ParamMat_mem_E6LieAlg p.1.1.2 p.1.2.1.2 p.1.2.2.2 p.2⟩
  map_add' p q := Subtype.ext (e6ParamMat_add_eq p.1.1.1 p.1.2.1.1 p.1.2.2.1 q.1.1.1 q.1.2.1.1 q.1.2.2.1 p.2 q.2)
  map_smul' r p := Subtype.ext (e6ParamMat_smul_eq r p.1.1.1 p.1.2.1.1 p.1.2.2.1 p.2)

/-- Exact `ℝ`-linear equivalence `(su(3)³ × TriTensor) ≃ₗ[ℝ] E6LieAlg`. -/
def e6ParamEquiv : ((su3Submodule × su3Submodule × su3Submodule) × TriTensor) ≃ₗ[ℝ] E6LieAlg :=
  LinearEquiv.ofBijective e6ParamLin
    ⟨fun _ _ h => e6ParamMat_inj (congrArg Subtype.val h),
     fun X => by obtain ⟨p, hp⟩ := e6LieAlg_exists_param X.1 X.2; exact ⟨p, Subtype.ext hp⟩⟩

private def su3Mk (v : Fin 8 → ℝ) : Mat3C :=
  Matrix.of ![![Complex.I * (v 0 : ℂ), (v 2 : ℂ) + Complex.I * (v 3 : ℂ), (v 4 : ℂ) + Complex.I * (v 5 : ℂ)],
               ![-(v 2 : ℂ) + Complex.I * (v 3 : ℂ), Complex.I * (v 1 : ℂ), (v 6 : ℂ) + Complex.I * (v 7 : ℂ)],
               ![-(v 4 : ℂ) + Complex.I * (v 5 : ℂ), -(v 6 : ℂ) + Complex.I * (v 7 : ℂ), -Complex.I * ((v 0 : ℂ) + (v 1 : ℂ))]]

private def su3FromVec : (Fin 8 → ℝ) →ₗ[ℝ] su3Submodule where
  toFun v := ⟨su3Mk v, ⟨by ext i j; fin_cases i <;> fin_cases j <;> (simp [su3Mk, Matrix.conjTranspose_apply, Complex.conj_I]; try ring),
    by simp [su3Mk, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three]; ring⟩⟩
  map_add' a b := Subtype.ext <| by ext i j; fin_cases i <;> fin_cases j <;> (simp [su3Mk]; try ring)
  map_smul' r a := Subtype.ext <| by ext i j; fin_cases i <;> fin_cases j <;> (simp [su3Mk, Complex.real_smul]; try ring)

/-- Exact real dimensions `finrank ℝ su3Submodule = 8` and **`finrank ℝ E6LieAlg = 78`**. -/
theorem finrank_su3Submodule : Module.finrank ℝ su3Submodule = 8 := by
  have hbij : Function.Bijective su3FromVec := by
    refine ⟨fun a b h => ?_, fun X => ?_⟩
    · have hm := congrArg Subtype.val h
      funext k; fin_cases k <;>
        first | simpa [su3FromVec, su3Mk] using congrArg Complex.im (congrFun (congrFun hm 0) 0)
              | simpa [su3FromVec, su3Mk] using congrArg Complex.im (congrFun (congrFun hm 1) 1)
              | simpa [su3FromVec, su3Mk] using congrArg Complex.re (congrFun (congrFun hm 0) 1)
              | simpa [su3FromVec, su3Mk] using congrArg Complex.im (congrFun (congrFun hm 0) 1)
              | simpa [su3FromVec, su3Mk] using congrArg Complex.re (congrFun (congrFun hm 0) 2)
              | simpa [su3FromVec, su3Mk] using congrArg Complex.im (congrFun (congrFun hm 0) 2)
              | simpa [su3FromVec, su3Mk] using congrArg Complex.re (congrFun (congrFun hm 1) 2)
              | simpa [su3FromVec, su3Mk] using congrArg Complex.im (congrFun (congrFun hm 1) 2)
    · refine ⟨![(X.1 0 0).im, (X.1 1 1).im, (X.1 0 1).re, (X.1 0 1).im, (X.1 0 2).re, (X.1 0 2).im, (X.1 1 2).re, (X.1 1 2).im], Subtype.ext ?_⟩
      have h00 := congrFun (congrFun X.2.1 0) 0; have h11 := congrFun (congrFun X.2.1 1) 1; have h22 := congrFun (congrFun X.2.1 2) 2
      have h01 := congrFun (congrFun X.2.1 1) 0; have h02 := congrFun (congrFun X.2.1 2) 0; have h12 := congrFun (congrFun X.2.1 2) 1
      have htr := X.2.2
      simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Complex.star_def, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three,
        Complex.ext_iff, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.add_re, Complex.add_im, Complex.zero_re, Complex.zero_im] at h00 h11 h22 h01 h02 h12 htr
      ext i j; fin_cases i <;> fin_cases j <;> (apply Complex.ext <;> simp [su3FromVec, su3Mk] <;> linarith)
  rw [← (LinearEquiv.ofBijective su3FromVec hbij).finrank_eq, Module.finrank_fin_fun]

theorem finrank_E6LieAlg : Module.finrank ℝ E6LieAlg = 78 := by
  rw [← e6ParamEquiv.finrank_eq, Module.finrank_prod, Module.finrank_prod, Module.finrank_prod, finrank_su3Submodule]
  have hT : Module.finrank ℝ TriTensor = 54 := by
    simp only [TriTensor, Module.finrank_pi_fintype, Complex.finrank_real_complex]; norm_num
  rw [hT]

end
end EverythingIsALie.CompactLie.E6Group
