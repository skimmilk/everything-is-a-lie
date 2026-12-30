/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975.OS1975TubeBridge
import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975.OS1975WickSquareDist

/-!
# Non-Injectivity of the Forgetful Map `OSSchwingerSystem4D → OS1975SchwingerSystem4D`

Constructs two distinct full-`𝒮(ℝ^{4n})` Osterwalder–Schrader systems:
1. `trivialVacuumOS4D`: `S_0 = 1` and `S_n = 0` for all `n ≥ 1`.
2. `ultralocalWhiteNoiseOS4D`: 4D Euclidean Gaussian white noise with contact-term covariance
   `S_2(x, y) = δ^{(4)}(x - y)` and Wick pairing `n`-point distributions supported entirely on
   coinciding-point diagonals `x_i = x_j` (`i ≠ j`).

Both systems satisfy all full-`𝒮(ℝ^{4n})` axioms in `OSSchwingerSystem4D` (including `(E0')`
linear growth, `ISO(4)` covariance, unordered reflection positivity, and permutation symmetry),
are distinct (`ultralocalWhiteNoiseOS4D ≠ trivialVacuumOS4D`, witnessed by a 4D Gaussian test
function at `n = 2`), yet map to the exact same `OS1975SchwingerSystem4D` under
`OSSchwingerSystem4D.toOS1975` because every diagonal contact term vanishes on `𝒮₀(ℝ^{4n})`.

This proves `not_injective_toOS1975 : ¬ Function.Injective OSSchwingerSystem4D.toOS1975`:
the 1975 axioms fix the reconstructed Minkowski Wightman field, not Euclidean contact terms at
coinciding points.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped BigOperators Classical NNReal ENNReal

noncomputable section

/-! ### Section 1: The Trivial Vacuum System `trivialVacuumOS4D` -/

/-- Continuous evaluation functional `Φ ↦ Φ Fin.elim0` on `SchwartzConfig 0`. -/
def evalSchwartzZeroCLM : SchwartzConfig 0 →L[ℂ] ℂ :=
  let L : SchwartzConfig 0 →ₗ[ℂ] ℂ :=
    { toFun := fun Φ => Φ Fin.elim0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  ContinuousLinearMap.mk L
    (WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℂ (Fin 0 → Momentum) ℂ)
      (norm_withSeminorms ℂ ℂ) L fun _ => ⟨{(0, 0)}, 1, fun Φ => by
        change ‖Φ Fin.elim0‖ ≤ ((1 : ℝ≥0) • ({(0, 0)} : Finset (ℕ × ℕ)).sup
          (schwartzSeminormFamily ℂ (Fin 0 → Momentum) ℂ)) Φ
        rw [_root_.smul_apply, Finset.sup_singleton, one_smul]
        simpa [schwartzSeminormFamily, pow_zero, one_mul, norm_iteratedFDeriv_zero] using
          SchwartzMap.le_seminorm ℂ 0 0 Φ Fin.elim0⟩)

/-- Trivial vacuum `OSSchwingerSystem4D`: `S_0 = 1` and `S_n = 0` for all `n ≥ 1`. -/
def trivialVacuumOS4D : OSSchwingerSystem4D where
  S n := match n with
    | 0 => evalSchwartzZeroCLM
    | _ + 1 => 0
  norm_zero := by
    change (∏ i : Fin 0, (Fin.elim0 i : TestFn4D) (Fin.elim0 i)) = 1; simp
  linear_growth := ⟨1, 1, 0, 0, zero_le_one, zero_le_one, le_rfl, fun n f => by
    cases n with
    | zero =>
      have hval : evalSchwartzZeroCLM (prodSchwartz f) = 1 := by
        change (∏ i : Fin 0, f i (Fin.elim0 i)) = 1; simp
      simp [hval]
    | succ n =>
      change ‖(0 : SchwartzConfig (n + 1) →L[ℂ] ℂ) (prodSchwartz f)‖ ≤ _
      rw [_root_.zero_apply, norm_zero]
      exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => apply_nonneg _ _)⟩
  trans_inv n a Φ := by
    cases n with
    | zero => change Φ _ = Φ _; congr 1; funext i; exact Fin.elim0 i
    | succ n => rfl
  so4_inv n R Φ := by
    cases n with
    | zero => change Φ _ = Φ _; congr 1; funext i; exact Fin.elim0 i
    | succ n => rfl
  reflection_positive N w c := by
    let S0 : ∀ n : ℕ, SchwartzConfig n →L[ℂ] ℂ := fun n => match n with | 0 => evalSchwartzZeroCLM | _ + 1 => 0
    have hzero_list (l : List TestFn4D) (hl : l ≠ []) : evalSchwingerList S0 l = 0 := by
      cases l with
      | nil => exact absurd rfl hl
      | cons _ _ => rfl
    let z : ℂ := ∑ i : Fin N, if w i = [] then c i else 0
    have hQ : (∑ i : Fin N, ∑ j : Fin N,
        star (c i) * c j * evalSchwingerList S0 (osWordReflect (w i) ++ (w j).map Subtype.val)) = star z * z := by
      have hz_expand : star z * z = ∑ i : Fin N, ∑ j : Fin N,
          star (if w i = [] then c i else 0) * (if w j = [] then c j else 0) := by
        dsimp only [z]; rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
      rw [hz_expand]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : w i = [] <;> by_cases hj : w j = []
      · simp only [hi, hj, ↓reduceIte, osWordReflect, List.reverse_nil, List.map_nil, List.nil_append]
        have h1 : evalSchwingerList S0 [] = 1 := by
          unfold evalSchwingerList; change (∏ k : Fin 0, (([] : List TestFn4D)[k.1]) (Fin.elim0 k)) = 1; simp
        rw [h1, mul_one]
      · have hne : osWordReflect (w i) ++ (w j).map Subtype.val ≠ [] := fun h => by
          have := congrArg List.length h; simp [osWordReflect] at this; exact hj this.2
        rw [hzero_list _ hne, mul_zero, if_pos hi, if_neg hj, mul_zero]
      · have hne : osWordReflect (w i) ++ (w j).map Subtype.val ≠ [] := fun h => by
          have := congrArg List.length h; simp [osWordReflect] at this; exact hi this.1
        rw [hzero_list _ hne, mul_zero, if_neg hi, star_zero, zero_mul]
      · have hne : osWordReflect (w i) ++ (w j).map Subtype.val ≠ [] := fun h => by
          have := congrArg List.length h; simp [osWordReflect] at this; exact hi this.1
        rw [hzero_list _ hne, mul_zero, if_neg hi, star_zero, zero_mul]
    dsimp only
    change (∑ i : Fin N, ∑ j : Fin N,
        star (c i) * c j * evalSchwingerList S0 (osWordReflect (w i) ++ (w j).map Subtype.val)).im = 0 ∧
      0 ≤ (∑ i : Fin N, ∑ j : Fin N,
        star (c i) * c j * evalSchwingerList S0 (osWordReflect (w i) ++ (w j).map Subtype.val)).re
    rw [hQ]
    constructor
    · simp [mul_comm]
    · simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
      nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  perm_inv n σ Φ := by
    cases n with
    | zero =>
      change Φ (fun i => Fin.elim0 (σ i)) = Φ Fin.elim0
      congr 1
    | succ n => rfl

/-! ### Section 2: Ultralocal 4D Gaussian White Noise Distributions -/

/-- Fixed-point-free involutions on `Fin n` (complete pairings of `n` points). -/
abbrev Pairing (n : ℕ) :=
  { P : Equiv.Perm (Fin n) // (∀ i, P (P i) = i) ∧ (∀ i, P i ≠ i) }

/-- Canonical representatives `i < P i` for the unordered pairs of `P : Pairing n`. -/
def pairsOf {n : ℕ} (P : Pairing n) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => i < P.1 i

/-- Diagonal embedding `(pairsOf P → Momentum) → (Fin n → Momentum)` assigning both endpoints
of each pair `{i, P i}` to the same spacetime point. -/
def pairDiag {n : ℕ} (P : Pairing n) (x : pairsOf P → Momentum) : Fin n → Momentum :=
  fun i =>
    if h : i < P.1 i then x ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    else x ⟨P.1 i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [P.2.1 i]; exact (lt_or_gt_of_ne (P.2.2 i).symm).resolve_left h⟩⟩

lemma pairDiag_self {n : ℕ} (P : Pairing n) (x : pairsOf P → Momentum) (e : pairsOf P) :
    pairDiag P x e.1 = x e := by
  unfold pairDiag; rw [dif_pos (Finset.mem_filter.mp e.2).2]

lemma pairDiag_partner {n : ℕ} (P : Pairing n) (x : pairsOf P → Momentum) (e : pairsOf P) :
    pairDiag P x (P.1 e.1) = x e := by
  have hlt : e.1 < P.1 e.1 := (Finset.mem_filter.mp e.2).2
  unfold pairDiag
  have hnot : ¬ P.1 e.1 < P.1 (P.1 e.1) := by rw [P.2.1 e.1]; exact not_lt.mpr hlt.le
  rw [dif_neg hnot]; congr 1; exact Subtype.ext (P.2.1 e.1)

lemma pairDiag_eq_partner {n : ℕ} (P : Pairing n) (x : pairsOf P → Momentum) (i : Fin n) :
    pairDiag P x (P.1 i) = pairDiag P x i := by
  by_cases h : i < P.1 i
  · let e : pairsOf P := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
    rw [pairDiag_partner P x e, pairDiag_self P x e]
  · have hlt : P.1 i < P.1 (P.1 i) := by
      rw [P.2.1 i]; exact (lt_or_gt_of_ne (P.2.2 i).symm).resolve_left h
    let e : pairsOf P := ⟨P.1 i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
    have h1 := pairDiag_self P x e
    have h2 := pairDiag_partner P x e
    rw [P.2.1 i] at h2; rw [h1, h2]

lemma continuous_pairDiag {n : ℕ} (P : Pairing n) : Continuous (pairDiag P) := by
  refine continuous_pi fun i => ?_
  unfold pairDiag; split_ifs <;> exact continuous_apply _

lemma norm_pairDiag_eq {n : ℕ} (P : Pairing n) (x : pairsOf P → Momentum) :
    ‖pairDiag P x‖ = ‖x‖ := by
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => ?_
    unfold pairDiag; split_ifs <;> exact norm_le_pi_norm x _
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg (pairDiag P x))).mpr fun e => ?_
    rw [← pairDiag_self P x e]; exact norm_le_pi_norm (pairDiag P x) e.1

lemma card_pairsOf_two_mul {n : ℕ} (P : Pairing n) : 2 * (pairsOf P).card = n := by
  let sL : Finset (Fin n) := pairsOf P
  let sR : Finset (Fin n) := sL.image P.1
  have hdisj : Disjoint sL sR := Finset.disjoint_left.mpr fun r hrL hrR => by
    obtain ⟨j, hjL, rfl⟩ := Finset.mem_image.mp hrR
    have h1 : P.1 j < P.1 (P.1 j) := (Finset.mem_filter.mp hrL).2
    rw [P.2.1 j] at h1; exact lt_asymm (Finset.mem_filter.mp hjL).2 h1
  have hunion : sL ∪ sR = Finset.univ := by
    ext r; simp only [Finset.mem_union, Finset.mem_univ, iff_true, sL, sR, Finset.mem_image, pairsOf, Finset.mem_filter]
    by_cases h : r < P.1 r
    · exact Or.inl ⟨trivial, h⟩
    · refine Or.inr ⟨P.1 r, ⟨trivial, ?_⟩, P.2.1 r⟩
      rw [P.2.1 r]; exact (lt_or_gt_of_ne (P.2.2 r).symm).resolve_left h
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ P.1.injective,
    Finset.card_univ, Fintype.card_fin] at hcard
  dsimp only [sL] at hcard; omega

private lemma norm_pairDiag_schwartz_le {n : ℕ} (P : Pairing n) (Φ : SchwartzConfig n)
    (x : pairsOf P → Momentum) :
    ‖Φ (pairDiag P x)‖ ≤
      (2 : ℝ) ^ (4 * n) *
        (SchwartzMap.seminorm ℂ 0 0 Φ + SchwartzMap.seminorm ℂ (4 * n) 0 Φ) *
        ∏ e : pairsOf P, ∏ μ : Fin 4, (1 + |x e μ|)⁻¹ ^ 2 := by
  let K : ℕ := 4 * n
  have hK_eq : 8 * (pairsOf P).card = K := by have := card_pairsOf_two_mul P; omega
  have hprod_pos : 0 < ∏ e : pairsOf P, ∏ μ : Fin 4, (1 + |x e μ|) ^ 2 :=
    Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => by positivity
  have hprod_le : (∏ e : pairsOf P, ∏ μ : Fin 4, (1 + |x e μ|) ^ 2) ≤ (1 + ‖x‖) ^ K := by
    calc ∏ e : pairsOf P, ∏ μ : Fin 4, (1 + |x e μ|) ^ 2
        ≤ ∏ _e : pairsOf P, ∏ _μ : Fin 4, (1 + ‖x‖) ^ 2 :=
          Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => by positivity) fun e _ =>
            Finset.prod_le_prod (fun _ _ => by positivity) fun μ _ =>
              pow_le_pow_left₀ (by positivity) (by
                have h1 : |x e μ| ≤ ‖x‖ :=
                  le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x e) μ) (norm_le_pi_norm x e)
                linarith) 2
      _ = (1 + ‖x‖) ^ K := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_coe, Fintype.card_fin, ← pow_mul]
          congr 1
  have hpowK : (1 + ‖x‖) ^ K ≤ (2 : ℝ) ^ K * (1 + ‖x‖ ^ K) := by
    by_cases h1 : ‖x‖ ≤ 1
    · have : (1 + ‖x‖) ^ K ≤ (2 : ℝ) ^ K := pow_le_pow_left₀ (by positivity) (by linarith) _
      have hnn : 0 ≤ (2 : ℝ) ^ K * ‖x‖ ^ K := by positivity
      linarith
    · push Not at h1
      have : (1 + ‖x‖) ^ K ≤ (2 * ‖x‖) ^ K := pow_le_pow_left₀ (by positivity) (by linarith) _
      rw [mul_pow] at this
      have hnn : 0 ≤ (2 : ℝ) ^ K := by positivity
      linarith
  have hinv : (∏ e : pairsOf P, ∏ μ : Fin 4, (1 + |x e μ|)⁻¹ ^ 2) =
      (∏ e : pairsOf P, ∏ μ : Fin 4, (1 + |x e μ|) ^ 2)⁻¹ := by
    simp only [inv_pow, Finset.prod_inv_distrib]
  rw [hinv, ← div_eq_mul_inv, le_div_iff₀ hprod_pos]
  have hs0 : ‖Φ (pairDiag P x)‖ ≤ SchwartzMap.seminorm ℂ 0 0 Φ := by
    simpa [pow_zero, one_mul, norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 0 0 Φ (pairDiag P x)
  have hsK : ‖x‖ ^ K * ‖Φ (pairDiag P x)‖ ≤ SchwartzMap.seminorm ℂ K 0 Φ := by
    rw [← norm_pairDiag_eq P x]
    simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ K 0 Φ (pairDiag P x)
  calc ‖Φ (pairDiag P x)‖ * ∏ e : pairsOf P, ∏ μ : Fin 4, (1 + |x e μ|) ^ 2
      ≤ ‖Φ (pairDiag P x)‖ * ((2 : ℝ) ^ K * (1 + ‖x‖ ^ K)) :=
        mul_le_mul_of_nonneg_left (hprod_le.trans hpowK) (norm_nonneg _)
    _ = (2 : ℝ) ^ K * (‖Φ (pairDiag P x)‖ + ‖x‖ ^ K * ‖Φ (pairDiag P x)‖) := by ring
    _ ≤ (2 : ℝ) ^ K * (SchwartzMap.seminorm ℂ 0 0 Φ + SchwartzMap.seminorm ℂ K 0 Φ) :=
        mul_le_mul_of_nonneg_left (add_le_add hs0 hsK) (by positivity)

private lemma integrable_inv_pairDiag {n : ℕ} (P : Pairing n) :
    Integrable (fun x : pairsOf P → Momentum => ∏ e : pairsOf P, ∏ μ : Fin 4, (1 + |x e μ|)⁻¹ ^ 2) volume := by
  rw [volume_pi]
  refine Integrable.fintype_prod
    (f := fun (_ : pairsOf P) (u : Momentum) => ∏ μ : Fin 4, (1 + |u μ|)⁻¹ ^ 2) fun _ => ?_
  rw [volume_pi]
  exact Integrable.fintype_prod (f := fun (_ : Fin 4) (t : ℝ) => (1 + |t|)⁻¹ ^ 2) fun _ =>
    integrable_inv_one_add_1d

lemma integrable_pairDiag_schwartz {n : ℕ} (P : Pairing n) (Φ : SchwartzConfig n) :
    Integrable (fun x : pairsOf P → Momentum => Φ (pairDiag P x)) volume :=
  ((integrable_inv_pairDiag P).const_mul _).mono'
    (Φ.continuous.comp (continuous_pairDiag P)).aestronglyMeasurable
    (ae_of_all _ fun x => norm_pairDiag_schwartz_le P Φ x)

private lemma norm_integral_pairDiag_le {n : ℕ} (P : Pairing n) (Φ : SchwartzConfig n) :
    ‖∫ x : pairsOf P → Momentum, Φ (pairDiag P x)‖ ≤
      ((2 : ℝ) ^ (4 * n) * 2 *
        ∫ x : pairsOf P → Momentum, ∏ e : pairsOf P, ∏ μ : Fin 4, (1 + |x e μ|)⁻¹ ^ 2) *
        ((Finset.Iic (4 * n) ×ˢ Finset.Iic 0).sup
          (schwartzSeminormFamily ℂ (Fin n → Momentum) ℂ)) Φ := by
  let K : ℕ := 4 * n
  let I_val : ℝ := ∫ x : pairsOf P → Momentum, ∏ e : pairsOf P, ∏ μ : Fin 4, (1 + |x e μ|)⁻¹ ^ 2
  have hI_nn : 0 ≤ I_val := integral_nonneg fun _ => Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
  have h1 : ‖∫ x : pairsOf P → Momentum, Φ (pairDiag P x)‖ ≤
      (2 : ℝ) ^ K * (SchwartzMap.seminorm ℂ 0 0 Φ + SchwartzMap.seminorm ℂ K 0 Φ) * I_val := by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      ((integrable_inv_pairDiag P).const_mul _)
      (ae_of_all _ fun x => norm_pairDiag_schwartz_le P Φ x)).trans_eq ?_
    exact integral_const_mul _ _
  let s : Finset (ℕ × ℕ) := Finset.Iic K ×ˢ Finset.Iic 0
  let pFam := schwartzSeminormFamily ℂ (Fin n → Momentum) ℂ
  let q : ℝ := (s.sup pFam) Φ
  have hq0 : pFam (0, 0) Φ ≤ q :=
    Seminorm.le_def.mp (Finset.le_sup (f := pFam)
      (Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr (Nat.zero_le K), Finset.mem_Iic.mpr le_rfl⟩)) Φ
  have hqK : pFam (K, 0) Φ ≤ q :=
    Seminorm.le_def.mp (Finset.le_sup (f := pFam)
      (Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr le_rfl, Finset.mem_Iic.mpr le_rfl⟩)) Φ
  have hq0' : SchwartzMap.seminorm ℂ 0 0 Φ ≤ q := hq0
  have hqK' : SchwartzMap.seminorm ℂ K 0 Φ ≤ q := hqK
  calc ‖∫ x : pairsOf P → Momentum, Φ (pairDiag P x)‖
      ≤ (2 : ℝ) ^ K * (SchwartzMap.seminorm ℂ 0 0 Φ + SchwartzMap.seminorm ℂ K 0 Φ) * I_val := h1
    _ ≤ (2 : ℝ) ^ K * (q + q) * I_val :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add hq0' hqK') (by positivity)) hI_nn
    _ = ((2 : ℝ) ^ K * 2 * I_val) * q := by ring

/-- Single-pairing diagonal contact functional `Φ ↦ ∫ Φ(pairDiag P x) dx` on `SchwartzConfig n`. -/
def ultralocalPairingCLM {n : ℕ} (P : Pairing n) : SchwartzConfig n →L[ℂ] ℂ :=
  let L : SchwartzConfig n →ₗ[ℂ] ℂ :=
    { toFun := fun Φ => ∫ x : pairsOf P → Momentum, Φ (pairDiag P x)
      map_add' := fun Φ Ψ => integral_add (integrable_pairDiag_schwartz P Φ) (integrable_pairDiag_schwartz P Ψ)
      map_smul' := fun c Φ => integral_const_mul c _ }
  let I_val : ℝ := ∫ x : pairsOf P → Momentum, ∏ e : pairsOf P, ∏ μ : Fin 4, (1 + |x e μ|)⁻¹ ^ 2
  have hI_nn : 0 ≤ I_val := integral_nonneg fun _ => Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
  let C : ℝ≥0 := ⟨(2 : ℝ) ^ (4 * n) * 2 * I_val, by positivity⟩
  ContinuousLinearMap.mk L
    (WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℂ (Fin n → Momentum) ℂ)
      (norm_withSeminorms ℂ ℂ) L fun _ =>
        ⟨Finset.Iic (4 * n) ×ˢ Finset.Iic 0, C, fun Φ => norm_integral_pairDiag_le P Φ⟩)

/-- Ultralocal 4D Gaussian white noise `n`-point Schwinger distribution on all of `𝒮(ℝ^{4n})`. -/
def ultralocalDist (n : ℕ) : SchwartzConfig n →L[ℂ] ℂ :=
  ∑ P : Pairing n, ultralocalPairingCLM P

/-- Every positive-degree ultralocal white noise distribution vanishes identically on `𝒮₀(ℝ^{4n})`. -/
lemma ultralocalDist_eq_zero_on_S0 {n : ℕ} (hn : 1 ≤ n) (Φ : S0Config n) :
    ultralocalDist n Φ.1 = 0 := by
  unfold ultralocalDist; rw [_root_.sum_apply]
  refine Finset.sum_eq_zero fun P _ => ?_
  change (∫ x : pairsOf P → Momentum, Φ.1 (pairDiag P x)) = 0
  have hzero (x : pairsOf P → Momentum) : Φ.1 (pairDiag P x) = 0 := by
    let i₀ : Fin n := ⟨0, hn⟩
    have h0 := Φ.2 (P.1 i₀) i₀ (P.2.2 i₀) (pairDiag P x) (pairDiag_eq_partner P x i₀) 0
    have hev := congrFun (congrArg DFunLike.coe h0) Fin.elim0
    simpa [iteratedFDeriv_zero_apply] using hev
  simp_rw [hzero, integral_zero]

/-! ### Section 3: Product Formula, Symmetries, and Reflection Positivity -/

lemma ultralocalDist_prod {n : ℕ} (f : Fin n → TestFn4D) :
    ultralocalDist n (prodSchwartz f) =
      ∑ P : Pairing n, ∏ e : pairsOf P, ∫ u : Momentum, f e.1 u * f (P.1 e.1) u := by
  unfold ultralocalDist; rw [_root_.sum_apply]
  refine Finset.sum_congr rfl fun P _ => ?_
  change (∫ x : pairsOf P → Momentum, ∏ r : Fin n, f r (pairDiag P x r)) = _
  let gP : pairsOf P → Momentum → ℂ := fun e u => f e.1 u * f (P.1 e.1) u
  have hprod (x : pairsOf P → Momentum) :
      (∏ r : Fin n, f r (pairDiag P x r)) = ∏ e : pairsOf P, gP e (x e) := by
    let sL : Finset (Fin n) := pairsOf P
    let sR : Finset (Fin n) := sL.image P.1
    have hdisj : Disjoint sL sR := Finset.disjoint_left.mpr fun r hrL hrR => by
      obtain ⟨j, hjL, rfl⟩ := Finset.mem_image.mp hrR
      have h1 : P.1 j < P.1 (P.1 j) := (Finset.mem_filter.mp hrL).2
      rw [P.2.1 j] at h1
      exact lt_asymm (Finset.mem_filter.mp hjL).2 h1
    have hunion : sL ∪ sR = Finset.univ := by
      ext r; simp only [Finset.mem_union, Finset.mem_univ, iff_true, sL, sR, Finset.mem_image, pairsOf, Finset.mem_filter]
      by_cases h : r < P.1 r
      · exact Or.inl ⟨trivial, h⟩
      · refine Or.inr ⟨P.1 r, ⟨trivial, ?_⟩, P.2.1 r⟩
        rw [P.2.1 r]; exact (lt_or_gt_of_ne (P.2.2 r).symm).resolve_left h
    rw [← hunion, Finset.prod_union hdisj,
      Finset.prod_image (fun _ _ _ _ h => P.1.injective h), ← Finset.prod_mul_distrib,
      ← Finset.prod_coe_sort sL]
    refine Finset.prod_congr rfl fun e _ => ?_
    dsimp only [gP]; rw [pairDiag_self P x e, pairDiag_partner P x e]
  simp_rw [hprod]
  rw [show (volume : Measure (pairsOf P → Momentum)) = Measure.pi (fun _ : pairsOf P => (volume : Measure Momentum)) from rfl,
    MeasureTheory.integral_fintype_prod_eq_prod]

/-- Conjugation of `Pairing n` by a permutation `σ ∈ Perm (Fin n)`. -/
def conjPairing {n : ℕ} (σ : Equiv.Perm (Fin n)) : Pairing n ≃ Pairing n where
  toFun P := ⟨σ.symm * P.1 * σ,
    fun i => by simp [Equiv.Perm.mul_apply, P.2.1],
    fun i h => P.2.2 (σ i) (by have := congrArg σ h; simpa [Equiv.Perm.mul_apply] using this)⟩
  invFun P := ⟨σ * P.1 * σ.symm,
    fun i => by simp [Equiv.Perm.mul_apply, P.2.1],
    fun i h => P.2.2 (σ.symm i) (by have := congrArg σ.symm h; simpa [Equiv.Perm.mul_apply] using this)⟩
  left_inv P := Subtype.ext (Equiv.ext fun i => by simp [Equiv.Perm.mul_apply])
  right_inv P := Subtype.ext (Equiv.ext fun i => by simp [Equiv.Perm.mul_apply])

/-- Block-diagonal pairing on `Fin (n₁ + n₂)` built from `P₁ : Pairing n₁` and `P₂ : Pairing n₂`. -/
def blockPairing {n₁ n₂ : ℕ} (P₁ : Pairing n₁) (P₂ : Pairing n₂) : Pairing (n₁ + n₂) :=
  ⟨finSumFinEquiv.symm.trans ((P₁.1.sumCongr P₂.1).trans finSumFinEquiv),
   fun i => by
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    cases h : finSumFinEquiv.symm i with
    | inl a => simp only [Equiv.sumCongr_apply, Sum.map_inl, P₁.2.1]; rw [← h, Equiv.apply_symm_apply]
    | inr b => simp only [Equiv.sumCongr_apply, Sum.map_inr, P₂.2.1]; rw [← h, Equiv.apply_symm_apply],
   fun i heq => by
    have h1 := congrArg finSumFinEquiv.symm heq
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at h1
    cases h : finSumFinEquiv.symm i with
    | inl a => rw [h] at h1; exact P₁.2.2 a (by simpa using h1)
    | inr b => rw [h] at h1; exact P₂.2.2 b (by simpa using h1)⟩

lemma blockPairing_injective {n₁ n₂ : ℕ} :
    Function.Injective (fun q : Pairing n₁ × Pairing n₂ => blockPairing q.1 q.2) := by
  rintro ⟨P₁, P₂⟩ ⟨Q₁, Q₂⟩ h
  have h1 : ∀ a : Fin n₁, P₁.1 a = Q₁.1 a := fun a => by
    have := congrArg (fun P : Pairing (n₁ + n₂) => finSumFinEquiv.symm (P.1 (finSumFinEquiv (Sum.inl a)))) h
    simpa [blockPairing] using this
  have h2 : ∀ b : Fin n₂, P₂.1 b = Q₂.1 b := fun b => by
    have := congrArg (fun P : Pairing (n₁ + n₂) => finSumFinEquiv.symm (P.1 (finSumFinEquiv (Sum.inr b)))) h
    simpa [blockPairing] using this
  exact Prod.ext (Subtype.ext (Equiv.ext h1)) (Subtype.ext (Equiv.ext h2))

lemma prod_pairsOf_blockPairing {n₁ n₂ : ℕ} (P₁ : Pairing n₁) (P₂ : Pairing n₂)
    (F : Fin (n₁ + n₂) → Fin (n₁ + n₂) → ℂ) :
    (∏ e : pairsOf (blockPairing P₁ P₂), F e.1 ((blockPairing P₁ P₂).1 e.1)) =
      (∏ e₁ : pairsOf P₁, F (Fin.castAdd n₂ e₁.1) (Fin.castAdd n₂ (P₁.1 e₁.1))) *
      (∏ e₂ : pairsOf P₂, F (Fin.natAdd n₁ e₂.1) (Fin.natAdd n₁ (P₂.1 e₂.1))) := by
  let s₁ : Finset (Fin (n₁ + n₂)) := (pairsOf P₁).image (Fin.castAdd n₂)
  let s₂ : Finset (Fin (n₁ + n₂)) := (pairsOf P₂).image (Fin.natAdd n₁)
  have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun r hr1 hr2 => by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hr1
    obtain ⟨b, _, h⟩ := Finset.mem_image.mp hr2
    have := congrArg Fin.val h; simp at this; omega
  have heq : pairsOf (blockPairing P₁ P₂) = s₁ ∪ s₂ := by
    ext r; simp only [pairsOf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, s₁, s₂, Finset.mem_image]
    rcases finSumFinEquiv.surjective r with ⟨a | b, rfl⟩
    · have ha : finSumFinEquiv (Sum.inl a) = Fin.castAdd n₂ a := rfl
      have hP : (blockPairing P₁ P₂).1 (Fin.castAdd n₂ a) = Fin.castAdd n₂ (P₁.1 a) := by
        change finSumFinEquiv ((P₁.1.sumCongr P₂.1) (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl a)))) = _
        rw [Equiv.symm_apply_apply]; rfl
      rw [ha, hP]
      constructor
      · intro hlt; exact Or.inl ⟨a, Fin.lt_def.mpr (by simpa using Fin.lt_def.mp hlt), rfl⟩
      · rintro (⟨a', ha', hEq⟩ | ⟨b', _, hEq⟩)
        · have : a' = a := Fin.castAdd_injective n₁ n₂ hEq; subst this
          exact Fin.lt_def.mpr (by simpa using Fin.lt_def.mp ha')
        · exfalso; have := congrArg Fin.val hEq; simp at this; omega
    · have hb : finSumFinEquiv (Sum.inr b) = Fin.natAdd n₁ b := rfl
      have hP : (blockPairing P₁ P₂).1 (Fin.natAdd n₁ b) = Fin.natAdd n₁ (P₂.1 b) := by
        change finSumFinEquiv ((P₁.1.sumCongr P₂.1) (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr b)))) = _
        rw [Equiv.symm_apply_apply]; rfl
      rw [hb, hP]
      constructor
      · intro hlt; exact Or.inr ⟨b, Fin.lt_def.mpr (by have := Fin.lt_def.mp hlt; simp at this; omega), rfl⟩
      · rintro (⟨a', _, hEq⟩ | ⟨b', hb', hEq⟩)
        · exfalso; have := congrArg Fin.val hEq; simp at this; omega
        · have : b' = b := Fin.natAdd_injective n₂ n₁ hEq; subst this
          exact Fin.lt_def.mpr (by have := Fin.lt_def.mp hb'; simp; omega)
  let G : Fin (n₁ + n₂) → ℂ := fun r => F r ((blockPairing P₁ P₂).1 r)
  change (∏ e : pairsOf (blockPairing P₁ P₂), G e.1) = _
  rw [Finset.prod_coe_sort (pairsOf (blockPairing P₁ P₂)) G, heq, Finset.prod_union hdisj,
    Finset.prod_image (fun _ _ _ _ h => Fin.castAdd_injective n₁ n₂ h),
    Finset.prod_image (fun _ _ _ _ h => Fin.natAdd_injective n₂ n₁ h),
    ← Finset.prod_coe_sort (pairsOf P₁), ← Finset.prod_coe_sort (pairsOf P₂)]
  congr 1
  · refine Finset.prod_congr rfl fun e _ => ?_
    dsimp only [G]; congr 1
    change finSumFinEquiv ((P₁.1.sumCongr P₂.1) (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl e.1)))) = _
    rw [Equiv.symm_apply_apply]; rfl
  · refine Finset.prod_congr rfl fun e _ => ?_
    dsimp only [G]; congr 1
    change finSumFinEquiv ((P₁.1.sumCongr P₂.1) (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr e.1)))) = _
    rw [Equiv.symm_apply_apply]; rfl

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
