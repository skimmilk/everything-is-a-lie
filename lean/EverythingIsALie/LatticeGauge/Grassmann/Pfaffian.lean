/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.Grassmann.MatthewsSalam

/-!
# Grassmann–Berezin Pfaffian Identity, Concrete Checks, and Master Theorem

Builds on `GrassmannMatthewsSalam.lean` to prove:

1. **Berezin-integral Pfaffian (`pfaffianAction`, `pfaffian`):**
   `pfaffian A := berezinInt (gExp ((1 / 2 : ℂ) • ∑ i, ∑ j, A i j • (gen i * gen j)))`
   for any `2m × 2m` complex matrix `A`.
2. **Exact Pfaffian Identity (`pfaffian_sq_eq_det`):**
   For every skew-symmetric `A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ` (`Aᵀ = -A`),
   `pfaffian A ^ 2 = A.det`, proved via Berezin Fubini doubling and a unit-Jacobian
   change of variables to paired complex fermions.
3. **Concrete sanity checks (`n = 1, 2, 3`; `m = 1, 2`) and `grassmann_berezin_master`:**
   Explicit verifications for `1 × 1`, `2 × 2`, `3 × 3` Matthews–Salam and Wick identities,
   `2 × 2` and `4 × 4` Pfaffians, plus the bundled master theorem.
-/

namespace EverythingIsALie.LatticeGauge.Grassmann

open scoped BigOperators Matrix

/-! ### 1. Pfaffian definition and `Pf(A)² = det A` -/

/-- Skew-symmetric quadratic action `(1/2) ∑_{i, j} A_{ij} θ_i θ_j` in `Grassmann (2 * m)`. -/
noncomputable def pfaffianAction {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) :
    Grassmann (2 * m) :=
  (1 / 2 : ℂ) • ∑ i : Fin (2 * m), ∑ j : Fin (2 * m), A i j • (gen i * gen j)

/-- Exact Berezin-integral Pfaffian `Pf(A) := ∫ exp((1/2) θᵀ A θ)`. -/
noncomputable def pfaffian {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) : ℂ :=
  berezinInt (gExp (pfaffianAction A))

/-- **Exact Pfaffian Identity:** `Pf(A)² = det A` for every `2m × 2m` skew-symmetric complex
matrix `A`. -/
theorem pfaffian_sq_eq_det {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ)
    (hA : Aᵀ = -A) : pfaffian A ^ 2 = A.det := by
  have hact_empty : pfaffianAction A ∅ = 0 := by
    simp [pfaffianAction, mul_apply_empty (gen_apply_empty _)]
  have hL_empty : embedL (n := 2 * m) (pfaffianAction A) ∅ = 0 := by
    simp [pfaffianAction, map_smul, map_sum, map_mul, mul_apply_empty (gen_apply_empty _)]
  have hR_empty : embedR (m := 2 * m) (pfaffianAction A) ∅ = 0 := by
    simp [pfaffianAction, map_smul, map_sum, map_mul, mul_apply_empty (gen_apply_empty _)]
  have hL_even : IsEven (embedL (n := 2 * m) (pfaffianAction A)) := by
    simp only [pfaffianAction, map_smul, map_sum, map_mul, embedL_gen]
    exact (IsEven.sum fun i _ => IsEven.sum fun j _ => (isEven_gen_mul_gen _ _).smul _).smul _
  -- Step 1: Berezin Fubini doubling
  have hFub : pfaffian A ^ 2 =
      berezinInt (gExp (embedL (n := 2 * m) (pfaffianAction A) +
        embedR (m := 2 * m) (pfaffianAction A))) := by
    rw [sq, pfaffian, ← berezinInt_embedL_mul_embedR,
      map_gExp (by omega) embedL hact_empty, map_gExp (by omega) embedR hact_empty,
      ← gExp_add hL_empty hR_empty (hL_even.mul_comm _)]
  -- Step 2: Unit-Jacobian linear change of variables to paired complex fermions
  let θ₁ : Fin (2 * m) → Grassmann (2 * (2 * m)) := fun i => (1 / 2 : ℂ) • psiBar i + psi i
  let θ₂ : Fin (2 * m) → Grassmann (2 * (2 * m)) :=
    fun i => (Complex.I / 2) • psiBar i - Complex.I • psi i
  let v : Fin (2 * m + 2 * m) → Grassmann (2 * (2 * m)) := fun r =>
    if h : r.1 < 2 * m then θ₁ ⟨r.1, h⟩ else θ₂ ⟨r.1 - 2 * m, by omega⟩
  have hθ₁_odd : ∀ i, IsOdd (θ₁ i) := fun i => ((isOdd_psiBar i).smul _).add (isOdd_psi i)
  have hθ₂_odd : ∀ i, IsOdd (θ₂ i) := fun i =>
    ((isOdd_psiBar i).smul _).sub ((isOdd_psi i).smul _)
  have hv_odd : ∀ r, IsOdd (v r) := fun r => by
    dsimp only [v]; split_ifs <;> [exact hθ₁_odd _; exact hθ₂_odd _]
  have hv_deg : ∀ r, HasMaxDeg 1 (v r) := fun r => by
    dsimp only [v]; split_ifs
    · exact ((hasMaxDeg_gen _).smul _).add (hasMaxDeg_gen _)
    · exact ((hasMaxDeg_gen _).smul _).sub ((hasMaxDeg_gen _).smul _)
  let Φ : Grassmann (2 * m + 2 * m) →ₐ[ℂ] Grassmann (2 * (2 * m)) :=
    evalOdd v (fun r => (hv_odd r).mul_self_eq_zero)
      (fun r s => (hv_odd r).mul_comm_neg (hv_odd s))
  have hΦ_L : ∀ i : Fin (2 * m), Φ (gen (Fin.castAdd (2 * m) i)) = θ₁ i := fun i => by
    simp [Φ, v, i.2]
  have hΦ_R : ∀ i : Fin (2 * m), Φ (gen (Fin.natAdd (2 * m) i)) = θ₂ i := fun i => by
    simp [Φ, v]
  have hfin_split : finProd v = finProd θ₁ * finProd θ₂ := by
    have hrange : List.finRange (2 * m + 2 * m) =
        (List.finRange (2 * m)).map (Fin.castAdd (2 * m)) ++
        (List.finRange (2 * m)).map (Fin.natAdd (2 * m)) := by
      apply List.ext_getElem
      · simp
      · intro idx h1 h2
        by_cases hlt : idx < 2 * m
        · rw [List.getElem_append_left (by simp [hlt])]
          ext; simp
        · rw [List.getElem_append_right (by simp; omega)]
          ext; simp; omega
    rw [finProd, hrange, List.map_append, List.prod_append, List.map_map, List.map_map]
    congr 1
    · congr 1; refine List.map_congr_left fun i _ => ?_; simp [v, i.2]
    · congr 1; refine List.map_congr_left fun i _ => ?_; simp [v]
  have hpair : ∀ i : Fin (2 * m), θ₁ i * θ₂ i = (-Complex.I) • (psiBar i * psi i) := fun i => by
    have h1 : psiBar i * psiBar i = 0 := psiBar_mul_self i
    have h2 : psi i * psi i = 0 := psi_mul_self i
    have h3 : psi i * psiBar i = -(psiBar i * psi i) := psi_mul_psiBar_eq_neg i i
    dsimp only [θ₁, θ₂]
    simp only [add_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul,
      h1, h2, h3, smul_zero, smul_neg, zero_add, add_zero]
    rw [← neg_smul, ← sub_smul]
    congr 1; ring
  have hJac : berezinInt (finProd v) = 1 := by
    rw [hfin_split]
    have hinter := finProd_mul_interleave (2 * m) θ₁ θ₂ hθ₁_odd hθ₂_odd
    have hsign_sq : (-1 : ℂ) ^ (2 * m * (2 * m - 1) / 2) *
        (-1 : ℂ) ^ (2 * m * (2 * m - 1) / 2) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    have hprod_smul : finProd (fun i : Fin (2 * m) => θ₁ i * θ₂ i) =
        (-Complex.I) ^ (2 * m) • finProd (fun i : Fin (2 * m) => psiBar i * psi i) := by
      have haux : ∀ L : List (Fin (2 * m)),
          (L.map fun i => θ₁ i * θ₂ i).prod =
            (-Complex.I) ^ L.length • (L.map fun i => psiBar i * psi i).prod := by
        intro L
        induction L with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.prod_cons, List.length_cons, hpair a, ih,
            smul_mul_smul_comm, pow_succ, mul_comm]
      simpa [finProd] using haux (List.finRange (2 * m))
    have hprod_v : finProd θ₁ * finProd θ₂ = monomial Finset.univ := by
      have h1 : finProd θ₁ * finProd θ₂ =
          (-1 : ℂ) ^ (2 * m * (2 * m - 1) / 2) • finProd (fun i => θ₁ i * θ₂ i) := by
        rw [hinter, smul_smul, hsign_sq, one_smul]
      rw [h1, hprod_smul, finProd_psiBar_mul_psi, smul_smul]
      have hI : (-Complex.I) ^ (2 * m) = (-1 : ℂ) ^ m := by
        rw [pow_mul]
        have : (-Complex.I) ^ 2 = (-1 : ℂ) := by rw [neg_sq, Complex.I_sq]
        rw [this]
      have hparity : Even (2 * m * (2 * m - 1) / 2 + m) := by
        rcases m with _ | k
        · exact Even.zero
        · have hdiv : 2 * (k + 1) * (2 * (k + 1) - 1) / 2 = (k + 1) * (2 * k + 1) := by
            have : 2 * (k + 1) * (2 * (k + 1) - 1) = 2 * ((k + 1) * (2 * k + 1)) := by
              have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
              rw [hsub]; ring
            omega
          rw [hdiv]
          refine ⟨(k + 1) * (k + 1), ?_⟩
          ring
      rw [hI, ← pow_add, hparity.neg_one_pow, one_smul]
    rw [hprod_v, berezinInt_monomial_univ]
  have hΦ_act : Φ (embedL (n := 2 * m) (pfaffianAction A) +
      embedR (m := 2 * m) (pfaffianAction A)) = fermionAction A := by
    have hquad : ∀ i j : Fin (2 * m),
        θ₁ i * θ₁ j + θ₂ i * θ₂ j = psiBar i * psi j + psi i * psiBar j := fun i j => by
      have hI2 : Complex.I * Complex.I = (-1 : ℂ) := Complex.I_mul_I
      have h1 : θ₁ i * θ₁ j =
          (1 / 4 : ℂ) • (psiBar i * psiBar j) + (1 / 2 : ℂ) • (psiBar i * psi j) +
          (1 / 2 : ℂ) • (psi i * psiBar j) + (psi i * psi j) := by
        dsimp only [θ₁]
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
        have hc : (1 / 2 : ℂ) * (1 / 2 : ℂ) = 1 / 4 := by norm_num
        rw [hc]; abel
      have h2 : θ₂ i * θ₂ j =
          (-(1 / 4 : ℂ)) • (psiBar i * psiBar j) + (1 / 2 : ℂ) • (psiBar i * psi j) +
          (1 / 2 : ℂ) • (psi i * psiBar j) - (psi i * psi j) := by
        dsimp only [θ₂]
        simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
        have hc1 : (Complex.I / 2) * (Complex.I / 2) = -(1 / 4 : ℂ) := by
          calc (Complex.I / 2) * (Complex.I / 2) = (Complex.I * Complex.I) / 4 := by ring
            _ = -(1 / 4 : ℂ) := by rw [hI2]; ring
        have hc2 : (Complex.I / 2) * Complex.I = -(1 / 2 : ℂ) := by
          calc (Complex.I / 2) * Complex.I = (Complex.I * Complex.I) / 2 := by ring
            _ = -(1 / 2 : ℂ) := by rw [hI2]; ring
        have hc3 : Complex.I * (Complex.I / 2) = -(1 / 2 : ℂ) := by
          calc Complex.I * (Complex.I / 2) = (Complex.I * Complex.I) / 2 := by ring
            _ = -(1 / 2 : ℂ) := by rw [hI2]; ring
        simp only [hc1, hc2, hc3, hI2, neg_smul, one_smul, sub_neg_eq_add]
        abel
      rw [h1, h2]
      have hhalf : (1 / 2 : ℂ) • (psiBar i * psi j) + (1 / 2 : ℂ) • (psiBar i * psi j) =
          psiBar i * psi j := by rw [← add_smul]; norm_num
      have hhalf' : (1 / 2 : ℂ) • (psi i * psiBar j) + (1 / 2 : ℂ) • (psi i * psiBar j) =
          psi i * psiBar j := by rw [← add_smul]; norm_num
      calc
        ((1 / 4 : ℂ) • (psiBar i * psiBar j) + (1 / 2 : ℂ) • (psiBar i * psi j) +
            (1 / 2 : ℂ) • (psi i * psiBar j) + psi i * psi j) +
          (-(1 / 4 : ℂ) • (psiBar i * psiBar j) + (1 / 2 : ℂ) • (psiBar i * psi j) +
            (1 / 2 : ℂ) • (psi i * psiBar j) - psi i * psi j)
            = ((1 / 4 : ℂ) • (psiBar i * psiBar j) + (-(1 / 4 : ℂ)) • (psiBar i * psiBar j)) +
              ((1 / 2 : ℂ) • (psiBar i * psi j) + (1 / 2 : ℂ) • (psiBar i * psi j)) +
              ((1 / 2 : ℂ) • (psi i * psiBar j) + (1 / 2 : ℂ) • (psi i * psiBar j)) := by abel
        _ = psiBar i * psi j + psi i * psiBar j := by
              rw [← add_smul, add_neg_cancel, zero_smul, zero_add, hhalf, hhalf']
    have hskew : ∑ i : Fin (2 * m), ∑ j : Fin (2 * m), A i j • (psi i * psiBar j) =
        fermionAction A := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      have hji : A i j = -A j i := by
        have := congr_fun (congr_fun hA j) i
        simpa [Matrix.transpose_apply] using this
      rw [hji, psi_mul_psiBar_eq_neg, neg_smul, smul_neg, neg_neg]
    simp only [pfaffianAction, map_add, map_smul, map_sum, map_mul, embedL_gen, embedR_gen,
      hΦ_L, hΦ_R]
    rw [← smul_add, ← Finset.sum_add_distrib]
    have hcombine : (∑ i : Fin (2 * m),
        ((∑ j : Fin (2 * m), A i j • (θ₁ i * θ₁ j)) +
          ∑ j : Fin (2 * m), A i j • (θ₂ i * θ₂ j))) =
        fermionAction A + fermionAction A := by
      calc
        (∑ i : Fin (2 * m),
            ((∑ j : Fin (2 * m), A i j • (θ₁ i * θ₁ j)) +
              ∑ j : Fin (2 * m), A i j • (θ₂ i * θ₂ j)))
            = ∑ i : Fin (2 * m), ∑ j : Fin (2 * m),
                (A i j • (psiBar i * psi j) + A i j • (psi i * psiBar j)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => by rw [← smul_add, hquad i j, smul_add]
        _ = fermionAction A + ∑ i : Fin (2 * m), ∑ j : Fin (2 * m), A i j • (psi i * psiBar j) := by
              simp_rw [Finset.sum_add_distrib]; rfl
        _ = fermionAction A + fermionAction A := by rw [hskew]
    rw [hcombine, ← two_smul ℂ, smul_smul]
    norm_num
  have hsum_empty : (embedL (n := 2 * m) (pfaffianAction A) +
      embedR (m := 2 * m) (pfaffianAction A)) ∅ = 0 := by
    rw [add_apply, hL_empty, hR_empty, add_zero]
  rw [hFub, ← one_mul (berezinInt _), ← hJac,
    ← berezinInt_evalOdd_eq (by omega) v hv_odd hv_deg,
    map_gExp (by omega) Φ hsum_empty, hΦ_act, berezinInt_exp_fermionAction]

/-! ### 2. Concrete sanity checks (`n = 1, 2, 3`; `m = 1, 2`) and master theorem -/

theorem matthews_salam_1x1 (z : ℂ) :
    berezinInt (gExp (fermionAction !![z])) = z := by
  rw [berezinInt_exp_fermionAction, Matrix.det_fin_one]
  rfl

theorem wick_1x1 (z : ℂ) (hz : z ≠ 0) :
    berezinInt (psi 0 * psiBar 0 * gExp (-fermionAction !![z])) /
      berezinInt (gExp (-fermionAction !![z])) = z⁻¹ := by
  have hdet : (!![z] : Matrix (Fin 1) (Fin 1) ℂ).det ≠ 0 := by simpa [Matrix.det_fin_one] using hz
  rw [fermionicExpect_wick_one !![z] hdet 0 0]
  have hmul : (!![z] : Matrix (Fin 1) (Fin 1) ℂ) * !![z]⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet)
  have h00 := congr_fun (congr_fun hmul 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.one_apply_eq] at h00
  exact eq_inv_of_mul_eq_one_right h00

theorem matthews_salam_2x2 (a b c d : ℂ) :
    berezinInt (gExp (fermionAction !![a, b; c, d])) = a * d - b * c := by
  rw [berezinInt_exp_fermionAction, Matrix.det_fin_two]
  rfl

theorem wick_2x2_det_inv (a b c d : ℂ) (hdet : a * d - b * c ≠ 0) :
    berezinInt ((psi 0 * psiBar 0) * (psi 1 * psiBar 1) * gExp (-fermionAction !![a, b; c, d])) /
      berezinInt (gExp (-fermionAction !![a, b; c, d])) = (a * d - b * c)⁻¹ := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![a, b; c, d]
  have hM : M.det ≠ 0 := by simpa [M, Matrix.det_fin_two] using hdet
  rw [fermionicExpect_wick_two M hM 0 1 0 1]
  have hdet_inv : M⁻¹.det = (a * d - b * c)⁻¹ := by
    have hmul : M.det * M⁻¹.det = 1 := by
      rw [← Matrix.det_mul, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM), Matrix.det_one]
    have hMd : M.det = a * d - b * c := by simp [M, Matrix.det_fin_two]
    rw [hMd] at hmul
    exact eq_inv_of_mul_eq_one_right hmul
  rw [← hdet_inv, Matrix.det_fin_two]

theorem matthews_salam_3x3_diag (a b c : ℂ) :
    berezinInt (gExp (fermionAction (Matrix.diagonal ![a, b, c]))) = a * b * c := by
  rw [berezinInt_exp_fermionAction, Matrix.det_diagonal]
  simp [Fin.prod_univ_three, mul_assoc]

theorem pfaffian_2x2 (a : ℂ) :
    pfaffian (m := 1) !![0, a; -a, 0] = a := by
  have hact : pfaffianAction (m := 1) !![0, a; -a, 0] = a • (gen (0 : Fin 2) * gen 1) := by
    unfold pfaffianAction
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      zero_smul, zero_add, add_zero, neg_smul, gen_mul_comm (1 : Fin 2) 0, smul_neg, neg_neg]
    rw [← two_smul ℂ, smul_smul]
    norm_num
  have hsq : (a • (gen (0 : Fin 2) * gen 1)) * (a • (gen 0 * gen 1)) = 0 := by
    rw [smul_mul_smul_comm, mul_assoc, ← mul_assoc (gen 1), gen_mul_comm 1 0, neg_mul, mul_neg,
      ← mul_assoc, ← mul_assoc, gen_mul_self, zero_mul, zero_mul, neg_zero, smul_zero]
  rw [pfaffian, hact, gExp_of_sq_zero hsq, map_add, map_smul]
  have h1 : berezinInt (1 : Grassmann 2) = 0 := by
    rw [berezinInt_apply, one_apply_ne (by decide)]
  have h01 : gen (0 : Fin 2) * gen 1 = monomial Finset.univ := by
    have hg := finProd_gen (n := 2)
    rw [finProd, show List.finRange 2 = [0, 1] by decide] at hg
    simpa using hg
  rw [h1, zero_add, h01, berezinInt_monomial_univ, smul_eq_mul, mul_one]

theorem pfaffian_4x4_sq (a b c d e f : ℂ) :
    pfaffian (m := 2) !![0, a, b, c; -a, 0, d, e; -b, -d, 0, f; -c, -e, -f, 0] ^ 2 =
      (a * f - b * e + c * d) ^ 2 := by
  let A : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ :=
    !![0, a, b, c; -a, 0, d, e; -b, -d, 0, f; -c, -e, -f, 0]
  have hskew : Aᵀ = -A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  rw [pfaffian_sq_eq_det A hskew]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [A, Matrix.det_fin_three, Fin.succAbove]
  ring

/-- Master summary theorem bundling the core identities of Grassmann–Berezin calculus. -/
theorem grassmann_berezin_master :
    (∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (a : Grassmann n),
      berezinInt (linChangeVar A a) = A.det * berezinInt a) ∧
    (∀ (m n : ℕ) (a : Grassmann m) (b : Grassmann n),
      berezinInt (embedL a * embedR b) = berezinInt a * berezinInt b) ∧
    (∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ),
      berezinInt (gExp (fermionAction M)) = M.det) ∧
    (∀ (n k : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (_ : M.det ≠ 0) (I J : Fin k → Fin n),
      berezinInt (finProd (fun r : Fin k => psi (I r) * psiBar (J r)) * gExp (-fermionAction M)) /
          berezinInt (gExp (-fermionAction M)) =
        (Matrix.of fun r s : Fin k => M⁻¹ (I r) (J s)).det) ∧
    (∀ (m : ℕ) (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ), Aᵀ = -A →
      pfaffian A ^ 2 = A.det) :=
  ⟨fun _ => berezinInt_linChangeVar,
   fun _ _ => berezinInt_embedL_mul_embedR,
   fun _ => berezinInt_exp_fermionAction,
   fun _ _ M hM => fermionicExpect_wick M hM,
   fun _ => pfaffian_sq_eq_det⟩

end EverythingIsALie.LatticeGauge.Grassmann
