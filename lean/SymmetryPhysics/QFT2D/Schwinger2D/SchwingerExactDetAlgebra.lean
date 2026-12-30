/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.SchwingerDeterminant

/-!
# 2D Schwinger Model (`QED₂`): Chiral Block Decomposition & Exact All-Orders Commutator Recursion

Establishes the exact chiral block decomposition of the finite-mode Euclidean Dirac perturbation
`T_K(A) = D_K(0)⁻¹ V_K(A)` on `box2D K × Fin 2` and the exact all-orders infinite-lattice
commutator recursion underlying the vanishing of `n ≥ 3` fermion loops:

1. **Chiral Block-Diagonal Decomposition (`diracPropPert_reindex_chiral`,
   `trace_diracPropPert_pow`, `trace_diracPropPert_one`):**
   Under `chiralIdxEquiv (box2D K)`, `T_K(A)` splits into block-diagonal chiral blocks
   `(-e) • chiralTMat K Ahat` and `(-e) • chiralTMatMinus K Ahat`. For real gauge fields,
   `chiralTMatMinus K Ahat` is similar to `(chiralTMat K Ahat)ᴴ`, yielding
   `Tr(T_K(A)^n) = (-e)^n (2 Re Tr(chiralTMat K Ahat ^ n))` for every `n : ℕ` and
   `Tr(T_K(A)) = 0` at every finite `K` when `Â_μ(0) = 0`.
2. **Exact Finite-Bandwidth Commutator Recursion (`two_mul_kerQ_kProd_kerM`,
   `Tpow_commutator_recursion`):**
   Writing `A_+(m) = qC m * ψ̂(m)` for `m ≠ (0, 0)`, the infinite-lattice operator
   `T = M - P⁻¹ M P` satisfies `2 (Q ⋆ M) = M ⋆ M + Q ⋆ Q` and hence the exact recursion
   `n • T^{n + 1} = [M, T^n]` for all `n ≥ 1`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D

open scoped Real BigOperators Matrix ComplexConjugate
open Filter Topology
open SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-! ### 1. Chiral Gauge Components & Block-Diagonal Reduction of `T_K(A)` -/

/-- Positive-chirality complex gauge mode `A_+(m) = Â₀(m) + i Â₁(m)`. -/
def chiralAPlus (Ahat : Fin 2 → (ℤ × ℤ) → ℂ) (m : ℤ × ℤ) : ℂ :=
  Ahat 0 m + Complex.I * Ahat 1 m

/-- Negative-chirality complex gauge mode `A_-(m) = Â₀(m) - i Â₁(m)`. -/
def chiralAMinus (Ahat : Fin 2 → (ℤ × ℤ) → ℂ) (m : ℤ × ℤ) : ℂ :=
  Ahat 0 m - Complex.I * Ahat 1 m

theorem conj_chiralAPlus {Ahat : Fin 2 → (ℤ × ℤ) → ℂ}
    (hreal : ∀ μ m, conj (Ahat μ m) = Ahat μ (-m)) (m : ℤ × ℤ) :
    conj (chiralAPlus Ahat m) = chiralAMinus Ahat (-m) := by
  simp only [chiralAPlus, chiralAMinus, map_add, map_mul, Complex.conj_I, hreal]; ring

/-- Positive-chirality finite-mode operator `(T_{+, K})_{k, l} = A_+(k - l) / pC k`. -/
def chiralTMat (K : ℕ) (Ahat : Fin 2 → (ℤ × ℤ) → ℂ) : Matrix (box2D K) (box2D K) ℂ :=
  Matrix.of fun k l => chiralAPlus Ahat (k.1 - l.1) / pC k.1

/-- Negative-chirality finite-mode operator `(T_{-, K})_{k, l} = A_-(k - l) / conj (pC k)`. -/
def chiralTMatMinus (K : ℕ) (Ahat : Fin 2 → (ℤ × ℤ) → ℂ) : Matrix (box2D K) (box2D K) ℂ :=
  Matrix.of fun k l => chiralAMinus Ahat (k.1 - l.1) / conj (pC k.1)

/-- Exact chiral block-diagonal form of `T_K(A) = D_K(0)⁻¹ V_K(A)` under `chiralIdxEquiv`. -/
theorem diracPropPert_reindex_chiral (K : ℕ) (e : ℝ) (Ahat : Fin 2 → (ℤ × ℤ) → ℂ) :
    Matrix.reindex (chiralIdxEquiv (box2D K)) (chiralIdxEquiv (box2D K))
        (freeDiracPropMat (box2D K) antiperiodicTwist * gaugePertMat K e Ahat) =
      Matrix.fromBlocks ((-(e : ℂ)) • chiralTMat K Ahat) 0 0
        ((-(e : ℂ)) • chiralTMatMinus K Ahat) := by
  have hentry : ∀ (k l : box2D K) (α β : Fin 2),
      (freeDiracPropMat (box2D K) antiperiodicTwist * gaugePertMat K e Ahat) (k, α) (l, β) =
        if α = 0 ∧ β = 0 then -(e : ℂ) * (chiralAPlus Ahat (k.1 - l.1) / pC k.1)
        else if α = 1 ∧ β = 1 then -(e : ℂ) * (chiralAMinus Ahat (k.1 - l.1) / conj (pC k.1))
        else 0 := by
    intro k l α β
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hzero : ∀ m : box2D K, m ≠ k →
        ∑ γ : Fin 2, freeDiracPropMat (box2D K) antiperiodicTwist (k, α) (m, γ) *
          gaugePertMat K e Ahat (m, γ) (l, β) = 0 := fun m hm =>
      Finset.sum_eq_zero fun γ _ => by simp [freeDiracPropMat, hm.symm]
    rw [Finset.sum_eq_single k (fun m _ hm => hzero m hm) (fun h => (h (Finset.mem_univ k)).elim)]
    have hns : ((normSq2D (diracMomentum antiperiodicTwist k.1) : ℝ) : ℂ) =
        pC k.1 * conj (pC k.1) := by
      simp only [pC, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, normSq2D]
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    have hp_ne : pC k.1 ≠ 0 := pC_ne_zero k.1
    have hpc_ne : conj (pC k.1) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hp_ne
    have hp_conj : conj (pC k.1) =
        (diracMomentum antiperiodicTwist k.1 0 : ℂ) -
          Complex.I * (diracMomentum antiperiodicTwist k.1 1 : ℂ) := by
      simp [pC, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
    have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
    fin_cases α <;> fin_cases β
    · simp only [freeDiracPropMat, gaugePertMat, Matrix.sub_apply, diracModeMat, Matrix.of_apply,
        Fin.sum_univ_two, γ2E, chiralAPlus, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add,
        mul_one, sub_zero, sub_self, ↓reduceIte, and_self]
      rw [hns, show (diracMomentum antiperiodicTwist k.1 0 : ℂ) +
          (diracMomentum antiperiodicTwist k.1 1 : ℂ) * -Complex.I = conj (pC k.1) by rw [hp_conj]; ring]
      field_simp [hp_ne, hpc_ne]; ring_nf; rw [hI3, Complex.I_sq]; ring
    · simp [freeDiracPropMat, gaugePertMat, diracModeMat, Fin.sum_univ_two, γ2E]
    · simp [freeDiracPropMat, gaugePertMat, diracModeMat, Fin.sum_univ_two, γ2E]
    · simp only [freeDiracPropMat, gaugePertMat, Matrix.sub_apply, diracModeMat, Matrix.of_apply,
        Fin.sum_univ_two, γ2E, chiralAMinus, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, mul_one,
        sub_zero, sub_self, one_ne_zero, and_self, ↓reduceIte]
      rw [hns, show (diracMomentum antiperiodicTwist k.1 0 : ℂ) +
          (diracMomentum antiperiodicTwist k.1 1 : ℂ) * Complex.I = pC k.1 by simp [pC]; ring]
      field_simp [hp_ne, hpc_ne]; ring_nf; rw [hI3, Complex.I_sq]; ring
  ext s t
  cases s with
  | inl k =>
    cases t with
    | inl l => simp [Matrix.reindex_apply, Matrix.submatrix_apply, chiralIdxEquiv, hentry, chiralTMat]
    | inr l => simp [Matrix.reindex_apply, Matrix.submatrix_apply, chiralIdxEquiv, hentry]
  | inr k =>
    cases t with
    | inl l => simp [Matrix.reindex_apply, Matrix.submatrix_apply, chiralIdxEquiv, hentry]
    | inr l => simp [Matrix.reindex_apply, Matrix.submatrix_apply, chiralIdxEquiv, hentry, chiralTMatMinus]

/-- Exact similarity `T_{-, K} = D⁻¹ (T_{+, K})ᴴ D` with `D = diag(conj (pC k))` for real gauge fields. -/
theorem chiralTMatMinus_eq_conj_sim (K : ℕ) {Ahat : Fin 2 → (ℤ × ℤ) → ℂ}
    (hreal : ∀ μ m, conj (Ahat μ m) = Ahat μ (-m)) :
    chiralTMatMinus K Ahat =
      Matrix.diagonal (fun k : box2D K => (conj (pC k.1))⁻¹) *
        (chiralTMat K Ahat)ᴴ *
      Matrix.diagonal (fun k : box2D K => conj (pC k.1)) := by
  ext k l
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [chiralTMatMinus, chiralTMat, Matrix.conjTranspose_apply, Matrix.of_apply,
    Complex.star_def, map_div₀, conj_chiralAPlus hreal, neg_sub]
  have hpl : conj (pC l.1) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr (pC_ne_zero l.1)
  field_simp [hpl]

theorem chiralTMatMinus_pow_eq_conj_sim (K n : ℕ) {Ahat : Fin 2 → (ℤ × ℤ) → ℂ}
    (hreal : ∀ μ m, conj (Ahat μ m) = Ahat μ (-m)) :
    chiralTMatMinus K Ahat ^ n =
      Matrix.diagonal (fun k : box2D K => (conj (pC k.1))⁻¹) *
        ((chiralTMat K Ahat) ^ n)ᴴ *
      Matrix.diagonal (fun k : box2D K => conj (pC k.1)) := by
  have hinv : Matrix.diagonal (fun k : box2D K => conj (pC k.1)) *
      Matrix.diagonal (fun k : box2D K => (conj (pC k.1))⁻¹) = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    ext k l; by_cases h : k = l
    · subst h; simp [mul_inv_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr (pC_ne_zero k.1))]
    · simp [h]
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, Matrix.conjTranspose_one, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    ext k l; by_cases h : k = l
    · subst h; simp [inv_mul_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr (pC_ne_zero k.1))]
    · simp [h]
  | succ n ih =>
    rw [pow_succ, ih, chiralTMatMinus_eq_conj_sim K hreal, pow_succ', Matrix.conjTranspose_mul]
    calc Matrix.diagonal (fun k : box2D K => (conj (pC k.1))⁻¹) * ((chiralTMat K Ahat) ^ n)ᴴ *
          Matrix.diagonal (fun k : box2D K => conj (pC k.1)) *
          (Matrix.diagonal (fun k : box2D K => (conj (pC k.1))⁻¹) * (chiralTMat K Ahat)ᴴ *
            Matrix.diagonal (fun k : box2D K => conj (pC k.1)))
        = Matrix.diagonal (fun k : box2D K => (conj (pC k.1))⁻¹) * ((chiralTMat K Ahat) ^ n)ᴴ *
          (Matrix.diagonal (fun k : box2D K => conj (pC k.1)) *
            Matrix.diagonal (fun k : box2D K => (conj (pC k.1))⁻¹)) *
          (chiralTMat K Ahat)ᴴ * Matrix.diagonal (fun k : box2D K => conj (pC k.1)) := by
            simp only [Matrix.mul_assoc]
      _ = _ := by rw [hinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- Exact chiral trace reduction: for every `n : ℕ` and real `Ahat`,
`Tr((D_K(0)⁻¹ V_K(A))^n) = (-e)^n * (2 * Re Tr(T_{+, K}^n))`. -/
theorem trace_diracPropPert_pow (K n : ℕ) (e : ℝ) {Ahat : Fin 2 → (ℤ × ℤ) → ℂ}
    (hreal : ∀ μ m, conj (Ahat μ m) = Ahat μ (-m)) :
    Matrix.trace ((freeDiracPropMat (box2D K) antiperiodicTwist * gaugePertMat K e Ahat) ^ n) =
      (-(e : ℂ)) ^ n * (2 * ((Matrix.trace (chiralTMat K Ahat ^ n)).re : ℂ)) := by
  let T := freeDiracPropMat (box2D K) antiperiodicTwist * gaugePertMat K e Ahat
  let eC := chiralIdxEquiv (box2D K)
  have hre_pow : Matrix.reindex eC eC (T ^ n) =
      Matrix.fromBlocks (((-(e : ℂ)) • chiralTMat K Ahat) ^ n) 0 0
        (((-(e : ℂ)) • chiralTMatMinus K Ahat) ^ n) := by
    have h1 : Matrix.reindex eC eC (T ^ n) = (Matrix.reindex eC eC T) ^ n :=
      map_pow (Matrix.reindexAlgEquiv ℂ ℂ eC) T n
    rw [h1, diracPropPert_reindex_chiral K e Ahat]
    clear h1
    induction n with
    | zero =>
      rw [pow_zero, pow_zero, pow_zero]
      ext s t; cases s <;> cases t <;> simp [Matrix.one_apply]
    | succ m ih =>
      rw [pow_succ, ih, Matrix.fromBlocks_multiply]; simp [pow_succ]
  have htr_re : Matrix.trace (T ^ n) = Matrix.trace (Matrix.reindex eC eC (T ^ n)) := by
    unfold Matrix.trace
    exact Fintype.sum_equiv eC (fun i => (T ^ n) i i)
      (fun j => (Matrix.reindex eC eC (T ^ n)) j j)
      fun i => by simp [Matrix.reindex_apply, Matrix.submatrix_apply]
  have htr_blocks : ∀ (A D : Matrix (box2D K) (box2D K) ℂ),
      Matrix.trace (Matrix.fromBlocks A 0 0 D) = Matrix.trace A + Matrix.trace D := fun A D => by
    unfold Matrix.trace; simp [Fintype.sum_sum_type]
  rw [htr_re, hre_pow, htr_blocks, smul_pow, smul_pow, Matrix.trace_smul,
    Matrix.trace_smul, smul_eq_mul, smul_eq_mul, ← mul_add]
  congr 1
  have htr_minus : Matrix.trace (chiralTMatMinus K Ahat ^ n) =
      conj (Matrix.trace (chiralTMat K Ahat ^ n)) := by
    rw [chiralTMatMinus_pow_eq_conj_sim K n hreal, Matrix.trace_mul_cycle]
    have hdiag : Matrix.diagonal (fun k : box2D K => conj (pC k.1)) *
        Matrix.diagonal (fun k : box2D K => (conj (pC k.1))⁻¹) = 1 := by
      rw [Matrix.diagonal_mul_diagonal]
      ext k l; by_cases h : k = l
      · subst h; simp [mul_inv_cancel₀ ((map_ne_zero (starRingEnd ℂ)).mpr (pC_ne_zero k.1))]
      · simp [h]
    rw [hdiag, Matrix.one_mul, Matrix.trace_conjTranspose]; rfl
  rw [htr_minus, Complex.add_conj]; push_cast; rfl

/-- Exact vanishing of the 1st-order trace `Tr(T_K(A)) = 0` at every finite cutoff `K`
whenever `A` has zero harmonic mode (`Â_μ(0) = 0`). -/
theorem trace_diracPropPert_one (K : ℕ) (e : ℝ) {Ahat : Fin 2 → (ℤ × ℤ) → ℂ}
    (h0 : ∀ μ, Ahat μ (0, 0) = 0) (hreal : ∀ μ m, conj (Ahat μ m) = Ahat μ (-m)) :
    Matrix.trace (freeDiracPropMat (box2D K) antiperiodicTwist * gaugePertMat K e Ahat) = 0 := by
  have h1 := trace_diracPropPert_pow K 1 e hreal
  simp only [pow_one] at h1
  rw [h1]
  have htr0 : Matrix.trace (chiralTMat K Ahat) = 0 := by
    unfold Matrix.trace
    refine Finset.sum_eq_zero fun k _ => ?_
    change chiralAPlus Ahat (k.1 - k.1) / pC k.1 = 0
    have hz : k.1 - k.1 = (0, 0) := sub_self k.1
    rw [hz]; simp [chiralAPlus, h0 0, h0 1]
  simp [htr0]

/-! ### 2. Infinite-Lattice Finite-Bandwidth Kernel Algebra & Exact Commutator Recursion -/

/-- Chiral gauge potential `ψ̂(m) = A_+(m) / qC m` for `m ≠ (0, 0)` (and `0` at `m = 0`). -/
def chiralPotential (Ahat : Fin 2 → (ℤ × ℤ) → ℂ) (m : ℤ × ℤ) : ℂ :=
  if m = (0, 0) then 0 else chiralAPlus Ahat m / qC m

theorem chiralAPlus_eq_qC_mul_potential {Ahat : Fin 2 → (ℤ × ℤ) → ℂ}
    (h0 : ∀ μ, Ahat μ (0, 0) = 0) (m : ℤ × ℤ) :
    chiralAPlus Ahat m = qC m * chiralPotential Ahat m := by
  by_cases hm : m = (0, 0)
  · subst hm; simp [chiralAPlus, chiralPotential, h0 0, h0 1]
  · simp only [chiralPotential, hm, ↓reduceIte, mul_div_cancel₀ _ (qC_ne_zero hm)]

/-- Finite-bandwidth kernel product `(X ⋆_S Y) k l = ∑_{m ∈ S} X k (k - m) * Y (k - m) l`. -/
def kProd (S : Finset (ℤ × ℤ)) (X Y : (ℤ × ℤ) → (ℤ × ℤ) → ℂ) (k l : ℤ × ℤ) : ℂ :=
  ∑ m ∈ S, X k (k - m) * Y (k - m) l

private lemma add_mem_box2D {a b : ℕ} {x y : ℤ × ℤ} (hx : x ∈ box2D a) (hy : y ∈ box2D b) :
    x + y ∈ box2D (a + b) := by
  simp only [box2D, Finset.mem_product, Finset.mem_Icc, Prod.fst_add, Prod.snd_add] at hx hy ⊢
  omega

theorem kProd_assoc_box {a b : ℕ} {X Y Z : (ℤ × ℤ) → (ℤ × ℤ) → ℂ}
    (hY : ∀ k l, k - l ∉ box2D b → Y k l = 0) (k l : ℤ × ℤ) :
    kProd (box2D a) X (kProd (box2D b) Y Z) k l =
      kProd (box2D (a + b)) (kProd (box2D a) X Y) Z k l := by
  unfold kProd
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := box2D (a + b))]
  refine Finset.sum_congr rfl fun m₁ hm₁ => ?_
  have hsub : (box2D b).image (fun m₂ => m₁ + m₂) ⊆ box2D (a + b) := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨m₂, hm₂, rfl⟩
    exact add_mem_box2D hm₁ hm₂
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun x _ y _ h => add_left_cancel h)]
    refine Finset.sum_congr rfl fun m₂ _ => ?_
    rw [show k - (m₁ + m₂) = k - m₁ - m₂ by abel, mul_assoc]
  · intro s _ hs
    have hnot : s - m₁ ∉ box2D b := fun h =>
      hs (Finset.mem_image.mpr ⟨s - m₁, h, by abel⟩)
    have hzero : Y (k - m₁) (k - s) = 0 :=
      hY (k - m₁) (k - s) (by rwa [show k - m₁ - (k - s) = s - m₁ by abel])
    rw [hzero, mul_zero, zero_mul]

/-- Infinite-lattice multiplication kernel `M_{k, l} = ψ̂(k - l)`. -/
def kerM (Ahat : Fin 2 → (ℤ × ℤ) → ℂ) (k l : ℤ × ℤ) : ℂ :=
  chiralPotential Ahat (k - l)

/-- Infinite-lattice conjugated multiplication kernel `Q_{k, l} = (pC k)⁻¹ ψ̂(k - l) pC l`. -/
def kerQ (Ahat : Fin 2 → (ℤ × ℤ) → ℂ) (k l : ℤ × ℤ) : ℂ :=
  (pC k)⁻¹ * chiralPotential Ahat (k - l) * pC l

/-- Infinite-lattice chiral operator kernel `T_{k, l} = A_+(k - l) / pC k`. -/
def kerT (Ahat : Fin 2 → (ℤ × ℤ) → ℂ) (k l : ℤ × ℤ) : ℂ :=
  chiralAPlus Ahat (k - l) / pC k

theorem kerT_eq_sub {Ahat : Fin 2 → (ℤ × ℤ) → ℂ} (h0 : ∀ μ, Ahat μ (0, 0) = 0) (k l : ℤ × ℤ) :
    kerT Ahat k l = kerM Ahat k l - kerQ Ahat k l := by
  unfold kerT kerM kerQ
  rw [chiralAPlus_eq_qC_mul_potential h0, ← pC_sub_eq_qC k (k - l), sub_sub_cancel]
  field_simp [pC_ne_zero k]

/-- Exact quadratic identity `2 (Q ⋆ M) = M ⋆ M + Q ⋆ Q` on `ℤ²` (from `[M, [P, M]] = 0`). -/
theorem two_mul_kerQ_kProd_kerM {R : ℕ} {Ahat : Fin 2 → (ℤ × ℤ) → ℂ}
    (hsupp : ∀ μ m, m ∉ box2D R → Ahat μ m = 0) (k l : ℤ × ℤ) :
    2 * kProd (box2D R) (kerQ Ahat) (kerM Ahat) k l =
      kProd (box2D R) (kerM Ahat) (kerM Ahat) k l +
        kProd (box2D R) (kerQ Ahat) (kerQ Ahat) k l := by
  have hpot_supp : ∀ m, m ∉ box2D R → chiralPotential Ahat m = 0 := fun m hm => by
    unfold chiralPotential; split_ifs with h
    · rfl
    · simp [chiralAPlus, hsupp 0 m hm, hsupp 1 m hm]
  let S : Finset (ℤ × ℤ) := box2D R ∪ (box2D R).image (fun m => (k - l) - m)
  have hsub1 : box2D R ⊆ S := Finset.subset_union_left
  have hM_eq : kProd (box2D R) (kerQ Ahat) (kerM Ahat) k l =
      ∑ m ∈ S, (pC k)⁻¹ * chiralPotential Ahat m * pC (k - m) *
        chiralPotential Ahat (k - m - l) := by
    unfold kProd kerQ kerM
    simp_rw [sub_sub_cancel]
    exact Finset.sum_subset hsub1 fun m _ hm => by simp [hpot_supp m hm]
  have hswap : ∑ m ∈ S, (pC k)⁻¹ * chiralPotential Ahat m * pC (k - m) *
        chiralPotential Ahat (k - m - l) =
      ∑ m ∈ S, (pC k)⁻¹ * chiralPotential Ahat m * pC (l + m) *
        chiralPotential Ahat (k - m - l) := by
    refine Finset.sum_nbij' (fun m => (k - l) - m) (fun m => (k - l) - m)
      (fun m hm => by
        simp only [S, Finset.mem_union, Finset.mem_image] at hm ⊢
        rcases hm with h | ⟨r, hr, rfl⟩
        · exact Or.inr ⟨m, h, rfl⟩
        · exact Or.inl (by rwa [sub_sub_cancel]))
      (fun m hm => by
        simp only [S, Finset.mem_union, Finset.mem_image] at hm ⊢
        rcases hm with h | ⟨r, hr, rfl⟩
        · exact Or.inr ⟨m, h, rfl⟩
        · exact Or.inl (by rwa [sub_sub_cancel]))
      (fun _ _ => sub_sub_cancel _ _) (fun _ _ => sub_sub_cancel _ _)
      (fun m _ => by
        have h1 : l + (k - l - m) = k - m := by abel
        have h2 : k - (k - l - m) - l = m := by abel
        have h3 : k - l - m = k - m - l := by abel
        rw [h1, h2, h3]; ring)
  have hsum_pC : ∀ m : ℤ × ℤ, pC (k - m) + pC (l + m) = pC k + pC l := fun m => by
    have h1 := pC_sub_eq_qC k m
    have h2 := pC_sub_eq_qC (l + m) m
    rw [add_sub_cancel_right] at h2
    linear_combination -h1 + h2
  have hMM : kProd (box2D R) (kerM Ahat) (kerM Ahat) k l =
      ∑ m ∈ S, chiralPotential Ahat m * chiralPotential Ahat (k - m - l) := by
    unfold kProd kerM; simp_rw [sub_sub_cancel]
    exact Finset.sum_subset hsub1 fun m _ hm => by simp [hpot_supp m hm]
  have hQQ : kProd (box2D R) (kerQ Ahat) (kerQ Ahat) k l =
      ∑ m ∈ S, (pC k)⁻¹ * pC l * chiralPotential Ahat m * chiralPotential Ahat (k - m - l) := by
    unfold kProd kerQ; simp_rw [sub_sub_cancel]
    refine (Finset.sum_subset hsub1 fun m _ hm => by simp [hpot_supp m hm]).trans ?_
    refine Finset.sum_congr rfl fun m _ => ?_
    have hpm : pC (k - m) ≠ 0 := pC_ne_zero (k - m)
    field_simp [pC_ne_zero k, hpm]
  rw [two_mul, hM_eq]; nth_rw 2 [hswap]; rw [← Finset.sum_add_distrib, hMM, hQQ, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hp := hsum_pC m
  have hpk : pC k ≠ 0 := pC_ne_zero k
  calc (pC k)⁻¹ * chiralPotential Ahat m * pC (k - m) * chiralPotential Ahat (k - m - l) +
        (pC k)⁻¹ * chiralPotential Ahat m * pC (l + m) * chiralPotential Ahat (k - m - l)
      = (pC k)⁻¹ * (pC (k - m) + pC (l + m)) *
          chiralPotential Ahat m * chiralPotential Ahat (k - m - l) := by ring
    _ = (pC k)⁻¹ * (pC k + pC l) *
          chiralPotential Ahat m * chiralPotential Ahat (k - m - l) := by rw [hp]
    _ = chiralPotential Ahat m * chiralPotential Ahat (k - m - l) +
        (pC k)⁻¹ * pC l * chiralPotential Ahat m * chiralPotential Ahat (k - m - l) := by
          field_simp [hpk]

/-- Infinite-lattice `n`-th power of the chiral operator `kerT` on `ℤ²`. -/
def Tpow (R : ℕ) (Ahat : Fin 2 → (ℤ × ℤ) → ℂ) : ℕ → (ℤ × ℤ) → (ℤ × ℤ) → ℂ
  | 0, k, l => if k = l then 1 else 0
  | n + 1, k, l => kProd (box2D R) (kerT Ahat) (Tpow R Ahat n) k l

theorem Tpow_supp {R : ℕ} {Ahat : Fin 2 → (ℤ × ℤ) → ℂ} :
    ∀ (n : ℕ) (k l : ℤ × ℤ), k - l ∉ box2D (n * R) → Tpow R Ahat n k l = 0 := by
  intro n
  induction n with
  | zero =>
    intro k l hnot
    simp only [Tpow]
    split_ifs with hkl
    · exfalso; subst hkl
      have h0 : (k - k : ℤ × ℤ) = (0, 0) := sub_self k
      rw [h0, zero_mul] at hnot; exact hnot (zero_mem_box2D 0)
    · rfl
  | succ n ih =>
    intro k l hnot
    unfold Tpow kProd
    refine Finset.sum_eq_zero fun m hm => ?_
    have hnot' : k - m - l ∉ box2D (n * R) := fun h => by
      have hadd := add_mem_box2D hm h
      rw [show m + (k - m - l) = k - l by abel, show R + n * R = (n + 1) * R by ring] at hadd
      exact hnot hadd
    rw [ih (k - m) l hnot', mul_zero]

/-- **Exact All-Orders Commutator Recursion on `ℤ²`:**
for every `n ≥ 1` and `k, l ∈ ℤ²`,
`n * (T^{n + 1})_{k, l} = (M ⋆ T^n)_{k, l} - (T^n ⋆ M)_{k, l}`. -/
theorem Tpow_commutator_recursion {R : ℕ} {Ahat : Fin 2 → (ℤ × ℤ) → ℂ}
    (h0 : ∀ μ, Ahat μ (0, 0) = 0)
    (hsupp : ∀ μ m, m ∉ box2D R → Ahat μ m = 0) :
    ∀ (n : ℕ), 1 ≤ n → ∀ k l : ℤ × ℤ,
      (n : ℂ) * Tpow R Ahat (n + 1) k l =
        kProd (box2D R) (kerM Ahat) (Tpow R Ahat n) k l -
          kProd (box2D (n * R)) (Tpow R Ahat n) (kerM Ahat) k l := by
  have hM_supp : ∀ k l, k - l ∉ box2D R → kerM Ahat k l = 0 := fun k l h => by
    unfold kerM chiralPotential; split_ifs with h0'
    · rfl
    · simp [chiralAPlus, hsupp 0 _ h, hsupp 1 _ h]
  have hT_supp : ∀ k l, k - l ∉ box2D R → kerT Ahat k l = 0 := fun k l h => by
    unfold kerT; simp [chiralAPlus, hsupp 0 _ h, hsupp 1 _ h]
  have hT1 : ∀ k l, Tpow R Ahat 1 k l = kerT Ahat k l := fun k l => by
    simp only [Tpow, kProd]
    by_cases hkl : k - l ∈ box2D R
    · rw [Finset.sum_eq_single (k - l)]
      · simp
      · intro m _ hm
        rw [if_neg (fun h => hm (by rw [← h]; abel)), mul_zero]
      · intro h; exact (h hkl).elim
    · rw [hT_supp k l hkl]
      refine Finset.sum_eq_zero fun m hm => ?_
      rw [if_neg (fun h => hkl (by rwa [show k - l = m by rw [← h]; abel])), mul_zero]
  have hT2_eq : ∀ k l, Tpow R Ahat 2 k l = kProd (box2D R) (kerT Ahat) (kerT Ahat) k l := fun k l => by
    change kProd (box2D R) (kerT Ahat) (Tpow R Ahat 1) k l = _
    exact Finset.sum_congr rfl fun m _ => by rw [hT1]
  have hbase : ∀ k l, Tpow R Ahat 2 k l =
      kProd (box2D R) (kerM Ahat) (kerT Ahat) k l - kProd (box2D R) (kerT Ahat) (kerM Ahat) k l := fun k l => by
    rw [hT2_eq]
    have hTT : kProd (box2D R) (kerT Ahat) (kerT Ahat) k l =
        kProd (box2D R) (kerM Ahat) (kerM Ahat) k l -
          kProd (box2D R) (kerM Ahat) (kerQ Ahat) k l -
          kProd (box2D R) (kerQ Ahat) (kerM Ahat) k l +
          kProd (box2D R) (kerQ Ahat) (kerQ Ahat) k l := by
      unfold kProd; simp_rw [kerT_eq_sub h0, sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
    have hMT : kProd (box2D R) (kerM Ahat) (kerT Ahat) k l =
        kProd (box2D R) (kerM Ahat) (kerM Ahat) k l - kProd (box2D R) (kerM Ahat) (kerQ Ahat) k l := by
      unfold kProd; simp_rw [kerT_eq_sub h0, mul_sub, Finset.sum_sub_distrib]
    have hTM : kProd (box2D R) (kerT Ahat) (kerM Ahat) k l =
        kProd (box2D R) (kerM Ahat) (kerM Ahat) k l - kProd (box2D R) (kerQ Ahat) (kerM Ahat) k l := by
      unfold kProd; simp_rw [kerT_eq_sub h0, sub_mul, Finset.sum_sub_distrib]
    rw [hTT, hMT, hTM]
    linear_combination -(two_mul_kerQ_kProd_kerM hsupp k l)
  intro n hn
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
    · intro k l
      simp only [zero_add, Nat.cast_one, one_mul]
      rw [hbase k l]
      congr 1 <;> exact Finset.sum_congr rfl fun r _ => by rw [hT1]
    · intro k l
      have hih := ih hm
      have hTpow_add : Tpow R Ahat (m + 2) k l =
          kProd (box2D (2 * R)) (Tpow R Ahat 2) (Tpow R Ahat m) k l := by
        have hstep : Tpow R Ahat (m + 2) k l =
            kProd (box2D R) (kerT Ahat) (kProd (box2D R) (kerT Ahat) (Tpow R Ahat m)) k l := rfl
        rw [hstep, kProd_assoc_box hT_supp, show R + R = 2 * R by ring]
        exact Finset.sum_congr rfl fun r _ => by rw [hT2_eq]
      have hLHS1 : kProd (box2D R) (kerM Ahat) (Tpow R Ahat (m + 1)) k l =
          kProd (box2D (2 * R)) (kProd (box2D R) (kerM Ahat) (kerT Ahat)) (Tpow R Ahat m) k l := by
        change kProd (box2D R) (kerM Ahat) (kProd (box2D R) (kerT Ahat) (Tpow R Ahat m)) k l = _
        rw [kProd_assoc_box hT_supp, show R + R = 2 * R by ring]
      have hRHS1 : kProd (box2D ((m + 1) * R)) (Tpow R Ahat (m + 1)) (kerM Ahat) k l =
          kProd (box2D R) (kerT Ahat) (kProd (box2D (m * R)) (Tpow R Ahat m) (kerM Ahat)) k l := by
        have hrec : Tpow R Ahat (m + 1) = kProd (box2D R) (kerT Ahat) (Tpow R Ahat m) := rfl
        rw [show (m + 1) * R = R + m * R by ring, hrec, ← kProd_assoc_box (Tpow_supp m)]
      have hmid : kProd (box2D (2 * R)) (kProd (box2D R) (kerT Ahat) (kerM Ahat)) (Tpow R Ahat m) k l =
          kProd (box2D R) (kerT Ahat) (kProd (box2D R) (kerM Ahat) (Tpow R Ahat m)) k l := by
        rw [show 2 * R = R + R by ring, ← kProd_assoc_box hM_supp]
      have hcomb : kProd (box2D R) (kerM Ahat) (Tpow R Ahat (m + 1)) k l -
          kProd (box2D ((m + 1) * R)) (Tpow R Ahat (m + 1)) (kerM Ahat) k l =
          kProd (box2D (2 * R)) (fun a b => kProd (box2D R) (kerM Ahat) (kerT Ahat) a b -
              kProd (box2D R) (kerT Ahat) (kerM Ahat) a b) (Tpow R Ahat m) k l +
          kProd (box2D R) (kerT Ahat) (fun a b => kProd (box2D R) (kerM Ahat) (Tpow R Ahat m) a b -
              kProd (box2D (m * R)) (Tpow R Ahat m) (kerM Ahat) a b) k l := by
        rw [hLHS1, hRHS1]
        have hd1 : kProd (box2D (2 * R)) (fun a b => kProd (box2D R) (kerM Ahat) (kerT Ahat) a b -
              kProd (box2D R) (kerT Ahat) (kerM Ahat) a b) (Tpow R Ahat m) k l =
            kProd (box2D (2 * R)) (kProd (box2D R) (kerM Ahat) (kerT Ahat)) (Tpow R Ahat m) k l -
              kProd (box2D (2 * R)) (kProd (box2D R) (kerT Ahat) (kerM Ahat)) (Tpow R Ahat m) k l := by
          unfold kProd; simp_rw [sub_mul, Finset.sum_sub_distrib]
        have hd2 : kProd (box2D R) (kerT Ahat) (fun a b => kProd (box2D R) (kerM Ahat) (Tpow R Ahat m) a b -
              kProd (box2D (m * R)) (Tpow R Ahat m) (kerM Ahat) a b) k l =
            kProd (box2D R) (kerT Ahat) (kProd (box2D R) (kerM Ahat) (Tpow R Ahat m)) k l -
              kProd (box2D R) (kerT Ahat) (kProd (box2D (m * R)) (Tpow R Ahat m) (kerM Ahat)) k l := by
          unfold kProd; simp_rw [mul_sub, Finset.sum_sub_distrib]
        rw [hd1, hd2, hmid]; ring
      rw [hcomb]
      have hterm1 : kProd (box2D (2 * R)) (fun a b => kProd (box2D R) (kerM Ahat) (kerT Ahat) a b -
            kProd (box2D R) (kerT Ahat) (kerM Ahat) a b) (Tpow R Ahat m) k l =
          Tpow R Ahat (m + 2) k l := by
        rw [hTpow_add]
        exact Finset.sum_congr rfl fun r _ => by dsimp only; rw [← hbase]
      have hterm2 : kProd (box2D R) (kerT Ahat) (fun a b => kProd (box2D R) (kerM Ahat) (Tpow R Ahat m) a b -
            kProd (box2D (m * R)) (Tpow R Ahat m) (kerM Ahat) a b) k l =
          (m : ℂ) * Tpow R Ahat (m + 2) k l := by
        have hstep : Tpow R Ahat (m + 2) k l =
            kProd (box2D R) (kerT Ahat) (Tpow R Ahat (m + 1)) k l := rfl
        rw [hstep, show kProd (box2D R) (kerT Ahat) (fun a b => kProd (box2D R) (kerM Ahat) (Tpow R Ahat m) a b -
            kProd (box2D (m * R)) (Tpow R Ahat m) (kerM Ahat) a b) k l =
            ∑ r ∈ box2D R, kerT Ahat k (k - r) *
              (kProd (box2D R) (kerM Ahat) (Tpow R Ahat m) (k - r) l -
                kProd (box2D (m * R)) (Tpow R Ahat m) (kerM Ahat) (k - r) l) from rfl,
          show (m : ℂ) * kProd (box2D R) (kerT Ahat) (Tpow R Ahat (m + 1)) k l =
            ∑ r ∈ box2D R, (m : ℂ) * (kerT Ahat k (k - r) * Tpow R Ahat (m + 1) (k - r) l) from
              Finset.mul_sum _ _ _]
        exact Finset.sum_congr rfl fun r _ => by rw [← hih (k - r) l]; ring
      rw [hterm1, hterm2]; push_cast; ring

end

end SymmetryPhysics.QFT2D.Schwinger2D
