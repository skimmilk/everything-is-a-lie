/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Lie.CompactTorusWeylBase
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Unitary Trace Rigidity, Realification `V ⊕ V̄`, and Burnside–Brauer–Laplace Concentration

Foundational analytic layer for the general compact Lie group Burnside–Brauer theorem:
1. **Unitary trace rigidity** (`unitary_re_trace_eq_card_iff`): for any unitary matrix
   `U ∈ U(ι)`, `Re(Tr U) ≤ |ι|` with equality iff `U = 1`.
2. **Realification** `U ↦ U ⊕ Ū` (`unitaryDirectSumConj`) and complex-linear dual-sum Lie action
   `Z ↦ Z ⊕ (-Zᵀ)` (`dualSumLieMat`), turning any faithful unitary representation (including
   complex-traced ones such as `27` of `E₆`) into a real-traced one with `Tr(U ⊕ Ū) = 2 Re(Tr U)`.
3. **Real iterated torus integral** `torusIntegralReal` (continuity, linearity, monotonicity on
   `[0, 2π]^r`, box lower bounds, and `‖torusIntegral r f‖ ≤ torusIntegralReal r h`).
4. **Burnside–Brauer–Laplace concentration** (`burnside_brauer_pos_multiplicity`): for any faithful
   real character `χ_V`, continuous nonnegative `2π`-periodic weight `W_denom` positive arbitrarily
   close to `0`, and continuous `2π`-periodic `χ` with `(χ 0).re > 0` constant on `ker(torus)`,
   some tensor power `k : ℕ` satisfies `torusIntegral r (χ_V^k * star χ * W_denom) ≠ 0`.
-/

namespace EverythingIsALie.Lie.CompactLieGeneralHaar

open scoped Matrix BigOperators
open EverythingIsALie.Lie
noncomputable section

/-! ### 1. Unitary Trace Rigidity and Realification `V ⊕ V̄` -/

lemma unitary_row_norm_sq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (i : ι) : ∑ j : ι, ‖U.1 i j‖ ^ 2 = 1 := by
  have h1 : (U.1 * U.1ᴴ) i i = 1 := by
    have hu : U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
    rw [hu, Matrix.one_apply_eq]
  have hre := congrArg Complex.re h1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.one_re] at hre
  refine (Finset.sum_congr rfl fun j _ => ?_).symm.trans hre
  rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma unitary_diag_norm_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (i : ι) : ‖U.1 i i‖ ≤ 1 := by
  have hle : ‖U.1 i i‖ ^ 2 ≤ 1 := by
    rw [← unitary_row_norm_sq_sum U i]
    exact Finset.single_le_sum (fun j _ => sq_nonneg ‖U.1 i j‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg (U.1 i i)]

lemma unitary_re_trace_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) :
    -(Fintype.card ι : ℝ) ≤ (U.1.trace).re ∧ (U.1.trace).re ≤ (Fintype.card ι : ℝ) := by
  have htr : (U.1.trace).re = ∑ i : ι, (U.1 i i).re := by simp [Matrix.trace, Matrix.diag_apply]
  rw [htr]; constructor
  · calc -(Fintype.card ι : ℝ) = ∑ _i : ι, (-1 : ℝ) := by simp
      _ ≤ ∑ i : ι, (U.1 i i).re := Finset.sum_le_sum fun i _ => by
        have h1 : |(U.1 i i).re| ≤ 1 := (Complex.abs_re_le_norm _).trans (unitary_diag_norm_le_one U i)
        linarith [(abs_le.mp h1).1]
  · calc ∑ i : ι, (U.1 i i).re ≤ ∑ _i : ι, (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => (Complex.re_le_norm _).trans (unitary_diag_norm_le_one U i)
      _ = (Fintype.card ι : ℝ) := by simp

/-- **Unitary Trace Rigidity:** for any finite-dimensional unitary matrix `U ∈ U(ι)`,
`Re(Tr U) = |ι|` if and only if `U = 1`. -/
theorem unitary_re_trace_eq_card_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) :
    (U.1.trace).re = (Fintype.card ι : ℝ) ↔ U = 1 := by
  constructor
  · intro htr
    have hsum : ∑ i : ι, (U.1 i i).re = ∑ _i : ι, (1 : ℝ) := by
      simpa [Matrix.trace, Matrix.diag_apply] using htr
    have hdiag_re : ∀ i : ι, (U.1 i i).re = 1 := fun i =>
      (Finset.sum_eq_sum_iff_of_le (fun j _ => (Complex.re_le_norm _).trans (unitary_diag_norm_le_one U j))).mp
        hsum i (Finset.mem_univ i)
    apply Subtype.ext; ext i j
    have hnorm_sq : ‖U.1 i i‖ ^ 2 = (U.1 i i).re ^ 2 + (U.1 i i).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hnorm1 : ‖U.1 i i‖ ^ 2 = 1 := by
      have hle := unitary_diag_norm_le_one U i
      have hge : 1 ≤ ‖U.1 i i‖ ^ 2 := by rw [hnorm_sq, hdiag_re i]; nlinarith [sq_nonneg (U.1 i i).im]
      nlinarith [norm_nonneg (U.1 i i)]
    by_cases hij : i = j
    · subst hij
      have him0 : (U.1 i i).im = 0 := by nlinarith [hnorm_sq, hnorm1, hdiag_re i]
      change U.1 i i = (1 : Matrix ι ι ℂ) i i
      rw [Matrix.one_apply_eq]; exact Complex.ext (hdiag_re i) him0
    · change U.1 i j = (1 : Matrix ι ι ℂ) i j
      rw [Matrix.one_apply_ne hij]
      have hrow := unitary_row_norm_sq_sum U i
      have hrest : ∑ k ∈ Finset.univ.erase i, ‖U.1 i k‖ ^ 2 = 0 := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun k => ‖U.1 i k‖ ^ 2) (Finset.mem_univ i); linarith
      have hj0 : ‖U.1 i j‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg ‖U.1 i k‖)).mp hrest j
          (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj0)
  · rintro rfl; simp [Matrix.trace, Matrix.diag_apply]

/-- For any faithful unitary group representation `ρ : G →* U(ι)`, `Re(Tr(ρ g)) = |ι| ↔ g = 1`. -/
theorem faithful_unitary_re_trace_eq_card_iff {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
    (ρ : G →* Matrix.unitaryGroup ι ℂ) (hfaith : Function.Injective ρ) (g : G) :
    ((ρ g).1.trace).re = (Fintype.card ι : ℝ) ↔ g = 1 := by
  rw [unitary_re_trace_eq_card_iff (ρ g)]
  exact ⟨fun h => hfaith (h.trans (map_one ρ).symm), fun h => h ▸ map_one ρ⟩

/-- Realification `U ↦ U ⊕ Ū` sending `U(ι)` into `U(ι ⊕ ι)` with real trace `2 Re(Tr U)`. -/
def unitaryDirectSumConj {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Matrix.unitaryGroup ι ℂ →* Matrix.unitaryGroup (ι ⊕ ι) ℂ where
  toFun U :=
    ⟨Matrix.fromBlocks U.1 0 0 (U.1.map (starRingEnd ℂ)), by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
        Matrix.fromBlocks_multiply]
      have h1 : U.1 * U.1ᴴ = 1 := by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
      have h2 : U.1.map (starRingEnd ℂ) * (U.1.map (starRingEnd ℂ))ᴴ = 1 := by
        ext a b
        have := congrArg (starRingEnd ℂ) (congrFun (congrFun h1 a) b)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.map_apply, map_sum, map_mul,
          Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply, Matrix.one_apply,
          apply_ite (starRingEnd ℂ), map_one, map_zero] at this ⊢
        simpa [starRingEnd_self_apply] using this
      simp [h1, h2, Matrix.fromBlocks_one]⟩
  map_one' := Subtype.ext <| by
    change Matrix.fromBlocks (1 : Matrix ι ι ℂ) 0 0 ((1 : Matrix ι ι ℂ).map (starRingEnd ℂ)) = 1
    rw [Matrix.map_one (starRingEnd ℂ) (map_zero _) (map_one _), Matrix.fromBlocks_one]
  map_mul' U V := Subtype.ext <| by
    change Matrix.fromBlocks (U.1 * V.1) 0 0 ((U.1 * V.1).map (starRingEnd ℂ)) =
      Matrix.fromBlocks U.1 0 0 (U.1.map (starRingEnd ℂ)) * Matrix.fromBlocks V.1 0 0 (V.1.map (starRingEnd ℂ))
    rw [Matrix.fromBlocks_multiply]
    have hmul : (U.1 * V.1).map (starRingEnd ℂ) = U.1.map (starRingEnd ℂ) * V.1.map (starRingEnd ℂ) := by
      ext a b; simp [Matrix.mul_apply, map_sum, map_mul]
    simp [hmul]

lemma unitaryDirectSumConj_injective {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Function.Injective (unitaryDirectSumConj (ι := ι)) := fun U V h => Subtype.ext <| by
  ext a b; exact congrFun (congrFun (congrArg Subtype.val h) (Sum.inl a)) (Sum.inl b)

lemma trace_unitaryDirectSumConj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) :
    (unitaryDirectSumConj U).1.trace = ((2 * (U.1.trace).re : ℝ) : ℂ) := by
  change (Matrix.fromBlocks U.1 0 0 (U.1.map (starRingEnd ℂ))).trace = _
  have htr_fb : (Matrix.fromBlocks U.1 0 0 (U.1.map (starRingEnd ℂ))).trace =
      U.1.trace + (U.1.map (starRingEnd ℂ)).trace := by
    simp [Matrix.trace, Matrix.diag_apply, Fintype.sum_sum_type]
  have htr : (U.1.map (starRingEnd ℂ)).trace = (starRingEnd ℂ) U.1.trace := by
    simp [Matrix.trace, Matrix.diag_apply, map_sum]
  rw [htr_fb, htr, Complex.add_conj]

/-- Complex-linear dual-sum Lie matrix `Z ↦ Z ⊕ (-Zᵀ)` matching `unitaryDirectSumConj` on skew-Hermitian `X`. -/
def dualSumLieMat {ι : Type*} (Z : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ :=
  Matrix.fromBlocks Z 0 0 (-Zᵀ)

lemma dualSumLieMat_add {ι : Type*} (Z W : Matrix ι ι ℂ) :
    dualSumLieMat (Z + W) = dualSumLieMat Z + dualSumLieMat W := by
  ext p q; rcases p with a | a <;> rcases q with b | b <;> (simp [dualSumLieMat]; try ring)

lemma dualSumLieMat_smul {ι : Type*} (c : ℂ) (Z : Matrix ι ι ℂ) :
    dualSumLieMat (c • Z) = c • dualSumLieMat Z := by
  ext p q; rcases p with a | a <;> rcases q with b | b <;> simp [dualSumLieMat]

lemma dualSumLieMat_conjTranspose {ι : Type*} (Z : Matrix ι ι ℂ) :
    (dualSumLieMat Z)ᴴ = dualSumLieMat Zᴴ := by
  ext p q; rcases p with a | a <;> rcases q with b | b <;> simp [dualSumLieMat]

lemma dualSumLieMat_bracket {ι : Type*} [Fintype ι] [DecidableEq ι] (Z W : Matrix ι ι ℂ) :
    dualSumLieMat (Z * W - W * Z) =
      dualSumLieMat Z * dualSumLieMat W - dualSumLieMat W * dualSumLieMat Z := by
  ext p q
  simp only [dualSumLieMat, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    add_zero, zero_add, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.sub_apply]
  rcases p with a | a <;> rcases q with b | b <;> (simp [Matrix.transpose_mul]; try ring)

lemma hasDerivAt_unitaryDirectSumConj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {γ : ℝ → Matrix.unitaryGroup ι ℂ} {X : Matrix ι ι ℂ} (hskew : Xᴴ = -X)
    (hd : ∀ a b, HasDerivAt (fun t : ℝ => (γ t).1 a b) (X a b) 0) (p q : ι ⊕ ι) :
    HasDerivAt (fun t : ℝ => (unitaryDirectSumConj (γ t)).1 p q) (dualSumLieMat X p q) 0 := by
  have hconj (a b : ι) : (starRingEnd ℂ) (X a b) = (-Xᵀ) a b := by
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using congrFun (congrFun hskew b) a
  cases p with
  | inl a => cases q with
    | inl b => simpa [unitaryDirectSumConj, dualSumLieMat] using hd a b
    | inr b => simpa [unitaryDirectSumConj, dualSumLieMat] using hasDerivAt_const (0 : ℝ) (0 : ℂ)
  | inr a => cases q with
    | inl b => simpa [unitaryDirectSumConj, dualSumLieMat] using hasDerivAt_const (0 : ℝ) (0 : ℂ)
    | inr b =>
      have hc := (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt 0 (hd a b))
      simpa [unitaryDirectSumConj, dualSumLieMat, hconj a b, Function.comp_def] using hc

/-! ### 2. Real Iterated Torus Integral and Laplace Concentration (`burnside_brauer_pos_multiplicity`) -/

/-- Real iterated `k`-dimensional `intervalIntegral` over `[0, 2π]^k`. -/
def torusIntegralReal : (k : ℕ) → ((Fin k → ℝ) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | k + 1, f => ∫ t in (0 : ℝ)..(2 * Real.pi), torusIntegralReal k (fun v => f (Fin.cons t v))

private lemma continuous_finCons' (k : ℕ) :
    Continuous (fun p : ℝ × (Fin k → ℝ) => (Fin.cons p.1 p.2 : Fin (k + 1) → ℝ)) :=
  continuous_pi fun i => Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i

theorem continuous_torusIntegralReal {X : Type*} [TopologicalSpace X] :
    ∀ (k : ℕ) {F : X → (Fin k → ℝ) → ℝ}, Continuous (Function.uncurry F) →
      Continuous (fun x => torusIntegralReal k (F x))
  | 0, _, hF => hF.comp (continuous_id.prodMk continuous_const)
  | k + 1, F, hF => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_torusIntegralReal k (F := fun (p : X × ℝ) v => F p.1 (Fin.cons p.2 v)) <|
        hF.comp ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_finCons' k).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
      0 (2 * Real.pi)

theorem torusIntegral_re_eq : ∀ (k : ℕ) {f : (Fin k → ℝ) → ℂ}, Continuous f →
    (torusIntegral k f).re = torusIntegralReal k (fun θ => (f θ).re)
  | 0, _, _ => rfl
  | k + 1, f, hf => by
    have hcons (t : ℝ) : Continuous (fun v : Fin k → ℝ => (Fin.cons t v : Fin (k + 1) → ℝ)) :=
      (continuous_finCons' k).comp (continuous_const.prodMk continuous_id)
    have hcf := continuous_torusIntegral k (F := fun t v => f (Fin.cons t v)) (hf.comp (continuous_finCons' k))
    have hre : (∫ t in (0 : ℝ)..(2 * Real.pi), torusIntegral k (fun v => f (Fin.cons t v))).re =
        ∫ t in (0 : ℝ)..(2 * Real.pi), (torusIntegral k (fun v => f (Fin.cons t v))).re :=
      (Complex.reCLM.intervalIntegral_comp_comm (hcf.intervalIntegrable _ _)).symm
    simp only [torusIntegral, torusIntegralReal, hre]
    exact intervalIntegral.integral_congr fun t _ => torusIntegral_re_eq k (hf.comp (hcons t))

theorem torusIntegralReal_const : ∀ (k : ℕ) (c : ℝ),
    torusIntegralReal k (fun _ => c) = c * (2 * Real.pi) ^ k
  | 0, c => by simp [torusIntegralReal]
  | k + 1, c => by
    simp only [torusIntegralReal, torusIntegralReal_const k c, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, pow_succ']; ring

theorem torusIntegralReal_const_mul : ∀ (k : ℕ) (c : ℝ) (f : (Fin k → ℝ) → ℝ),
    torusIntegralReal k (fun v => c * f v) = c * torusIntegralReal k f
  | 0, _, _ => rfl
  | k + 1, c, f => by
    simp only [torusIntegralReal, torusIntegralReal_const_mul k c]
    exact intervalIntegral.integral_const_mul c _

theorem torusIntegralReal_sub : ∀ (k : ℕ) {f g : (Fin k → ℝ) → ℝ}, Continuous f → Continuous g →
    torusIntegralReal k (fun v => f v - g v) = torusIntegralReal k f - torusIntegralReal k g
  | 0, _, _, _, _ => rfl
  | k + 1, f, g, hf, hg => by
    have hcons (t : ℝ) : Continuous (fun v : Fin k → ℝ => (Fin.cons t v : Fin (k + 1) → ℝ)) :=
      (continuous_finCons' k).comp (continuous_const.prodMk continuous_id)
    have hcf := continuous_torusIntegralReal k (F := fun t v => f (Fin.cons t v)) (hf.comp (continuous_finCons' k))
    have hcg := continuous_torusIntegralReal k (F := fun t v => g (Fin.cons t v)) (hg.comp (continuous_finCons' k))
    simp only [torusIntegralReal]
    rw [show (fun t => torusIntegralReal k fun v => f (Fin.cons t v) - g (Fin.cons t v)) =
        fun t => torusIntegralReal k (fun v => f (Fin.cons t v)) - torusIntegralReal k (fun v => g (Fin.cons t v))
      from funext fun t => torusIntegralReal_sub k (hf.comp (hcons t)) (hg.comp (hcons t))]
    exact intervalIntegral.integral_sub (hcf.intervalIntegrable _ _) (hcg.intervalIntegrable _ _)

/-- The closed `k`-cube `[0, 2π]^k`. -/
abbrev torusCube (k : ℕ) : Set (Fin k → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) (2 * Real.pi))

theorem isCompact_torusCube (k : ℕ) : IsCompact (torusCube k) := isCompact_univ_pi fun _ => isCompact_Icc

theorem torusIntegralReal_mono_on_cube : ∀ (k : ℕ) {f g : (Fin k → ℝ) → ℝ},
    Continuous f → Continuous g → (∀ θ ∈ torusCube k, f θ ≤ g θ) →
    torusIntegralReal k f ≤ torusIntegralReal k g
  | 0, _, _, _, _, hle => hle Fin.elim0 fun i => i.elim0
  | k + 1, f, g, hf, hg, hle => by
    have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have hcons (t : ℝ) : Continuous (fun v : Fin k → ℝ => (Fin.cons t v : Fin (k + 1) → ℝ)) :=
      (continuous_finCons' k).comp (continuous_const.prodMk continuous_id)
    have hcf := continuous_torusIntegralReal k (F := fun t v => f (Fin.cons t v)) (hf.comp (continuous_finCons' k))
    have hcg := continuous_torusIntegralReal k (F := fun t v => g (Fin.cons t v)) (hg.comp (continuous_finCons' k))
    refine intervalIntegral.integral_mono_on h2pi (hcf.intervalIntegrable _ _) (hcg.intervalIntegrable _ _) fun t ht => ?_
    exact torusIntegralReal_mono_on_cube k (hf.comp (hcons t)) (hg.comp (hcons t)) fun v hv =>
      hle (Fin.cons t v) fun i _ => Fin.cases ht (fun j => hv j trivial) i

theorem norm_torusIntegral_le : ∀ (k : ℕ) {f : (Fin k → ℝ) → ℂ} {h : (Fin k → ℝ) → ℝ},
    Continuous f → Continuous h → (∀ θ ∈ torusCube k, ‖f θ‖ ≤ h θ) →
    ‖torusIntegral k f‖ ≤ torusIntegralReal k h
  | 0, _, _, _, _, hle => hle Fin.elim0 fun i => i.elim0
  | k + 1, f, h, hf, hh, hle => by
    have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have hcons (t : ℝ) : Continuous (fun v : Fin k → ℝ => (Fin.cons t v : Fin (k + 1) → ℝ)) :=
      (continuous_finCons' k).comp (continuous_const.prodMk continuous_id)
    have hcf := continuous_torusIntegral k (F := fun t v => f (Fin.cons t v)) (hf.comp (continuous_finCons' k))
    have hch := continuous_torusIntegralReal k (F := fun t v => h (Fin.cons t v)) (hh.comp (continuous_finCons' k))
    refine (intervalIntegral.norm_integral_le_integral_norm h2pi).trans <|
      intervalIntegral.integral_mono_on h2pi ((continuous_norm.comp hcf).intervalIntegrable _ _)
        (hch.intervalIntegrable _ _) fun t ht =>
        norm_torusIntegral_le k (hf.comp (hcons t)) (hh.comp (hcons t)) fun v hv =>
          hle (Fin.cons t v) fun i _ => Fin.cases ht (fun j => hv j trivial) i

theorem torusIntegralReal_box_ge : ∀ (k : ℕ) {f : (Fin k → ℝ) → ℝ} (a b : Fin k → ℝ) {c : ℝ},
    Continuous f → (∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 2 * Real.pi) → 0 ≤ c →
    (∀ θ ∈ torusCube k, 0 ≤ f θ) → (∀ θ, (∀ i, θ i ∈ Set.Icc (a i) (b i)) → c ≤ f θ) →
    c * ∏ i : Fin k, (b i - a i) ≤ torusIntegralReal k f
  | 0, _, _, _, _, _, _, _, _, hbox => by simpa [torusIntegralReal] using hbox Fin.elim0 fun i => i.elim0
  | k + 1, f, a, b, c, hf, hab, hc, hnn, hbox => by
    have hcons (t : ℝ) : Continuous (fun v : Fin k → ℝ => (Fin.cons t v : Fin (k + 1) → ℝ)) :=
      (continuous_finCons' k).comp (continuous_const.prodMk continuous_id)
    have hcf := continuous_torusIntegralReal k (F := fun t v => f (Fin.cons t v)) (hf.comp (continuous_finCons' k))
    have hI0 : ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi), 0 ≤ torusIntegralReal k (fun v => f (Fin.cons t v)) := fun t ht => by
      simpa [torusIntegralReal_const] using torusIntegralReal_mono_on_cube k (f := fun _ => 0)
        (g := fun v => f (Fin.cons t v)) continuous_const (hf.comp (hcons t))
        fun v hv => hnn (Fin.cons t v) fun i _ => Fin.cases ht (fun j => hv j trivial) i
    have hsub (t : ℝ) (ht : t ∈ Set.Icc (a 0) (b 0)) :
        c * ∏ j : Fin k, (b j.succ - a j.succ) ≤ torusIntegralReal k (fun v => f (Fin.cons t v)) :=
      torusIntegralReal_box_ge k (fun j => a j.succ) (fun j => b j.succ) (hf.comp (hcons t))
        (fun j => hab j.succ) hc (fun v hv => hnn (Fin.cons t v) fun i _ =>
          Fin.cases ⟨(hab 0).1.trans ht.1, ht.2.trans (hab 0).2.2⟩ (fun j => hv j trivial) i)
        fun v hv => hbox (Fin.cons t v) fun i => Fin.cases ht (fun j => hv j) i
    obtain ⟨ha0, hab0, hb2pi⟩ := hab 0
    have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
      (hcf.intervalIntegrable (μ := MeasureTheory.volume) 0 (a 0))
      (hcf.intervalIntegrable (μ := MeasureTheory.volume) (a 0) (b 0))).symm
    have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
      (hcf.intervalIntegrable (μ := MeasureTheory.volume) 0 (b 0))
      (hcf.intervalIntegrable (μ := MeasureTheory.volume) (b 0) (2 * Real.pi))).symm
    have h1 : 0 ≤ ∫ t in (0 : ℝ)..(a 0), torusIntegralReal k (fun v => f (Fin.cons t v)) :=
      intervalIntegral.integral_nonneg ha0 fun t ht => hI0 t ⟨ht.1, ht.2.trans (hab0.trans hb2pi)⟩
    have h3 : 0 ≤ ∫ t in (b 0)..(2 * Real.pi), torusIntegralReal k (fun v => f (Fin.cons t v)) :=
      intervalIntegral.integral_nonneg hb2pi fun t ht => hI0 t ⟨(ha0.trans hab0).trans ht.1, ht.2⟩
    have h2 : c * ((b 0 - a 0) * ∏ j : Fin k, (b j.succ - a j.succ)) ≤
        ∫ t in (a 0)..(b 0), torusIntegralReal k (fun v => f (Fin.cons t v)) := by
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_left_comm] using
        intervalIntegral.integral_mono_on hab0 (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) _ _)
          (hcf.intervalIntegrable (μ := MeasureTheory.volume) _ _) hsub
    rw [Fin.prod_univ_succ]; simp only [torusIntegralReal]; rw [hsplit2, hsplit1]; linarith

private def unitTent (a b t : ℝ) : ℝ :=
  max 0 (min ((t - a) / ((b - a) / 3)) (min 1 ((b - t) / ((b - a) / 3))))

private lemma unitTent_props {a b : ℝ} (hab : a < b) :
    Continuous (unitTent a b) ∧ (∀ t, 0 ≤ unitTent a b t ∧ unitTent a b t ≤ 1) ∧
    (∀ t, t ∉ Set.Icc a b → unitTent a b t = 0) ∧
    (∀ t ∈ Set.Icc (a + (b - a) / 3) (b - (b - a) / 3), unitTent a b t = 1) := by
  have hd : 0 < (b - a) / 3 := by linarith
  refine ⟨by unfold unitTent; fun_prop, fun t => ⟨le_max_left _ _, max_le zero_le_one ((min_le_right _ _).trans (min_le_left _ _))⟩,
    fun t ht => ?_, fun t ht => ?_⟩
  · unfold unitTent; rw [max_eq_left_iff]
    rcases not_and_or.mp ht with hlt | hgt
    · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le))
  · unfold unitTent
    rw [min_eq_left ((one_le_div hd).mpr (by linarith [ht.2])),
      min_eq_right ((one_le_div hd).mpr (by linarith [ht.1])), max_eq_right zero_le_one]

private lemma exists_shifted_pos_box {r : ℕ} {U : Set (Fin r → ℝ)} (hUopen : IsOpen U) (h0 : (0 : Fin r → ℝ) ∈ U)
    {W : (Fin r → ℝ) → ℝ} (hWcont : Continuous W)
    (hUper : ∀ θ (k : Fin r → ℤ), (fun i => θ i + 2 * Real.pi * (k i : ℝ)) ∈ U ↔ θ ∈ U)
    (hWper : ∀ θ (k : Fin r → ℤ), W (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = W θ)
    (hWpos : ∀ δ : ℝ, 0 < δ → ∃ θ₀ : Fin r → ℝ, (∀ i, |θ₀ i| < δ) ∧ 0 < W θ₀) :
    ∃ (a b : Fin r → ℝ) (c₀ : ℝ), 0 < c₀ ∧
      (∀ i, 0 < a i ∧ a i < b i ∧ b i < 2 * Real.pi) ∧
      (∀ θ, (∀ i, θ i ∈ Set.Icc (a i) (b i)) → θ ∈ U ∧ c₀ ≤ W θ) := by
  obtain ⟨δ₁, hδ₁pos, hball1⟩ := Metric.isOpen_iff.mp hUopen 0 h0
  let δ := min (δ₁ / 2) (Real.pi / 2)
  obtain ⟨θ₀, hθ₀_lt, hW₀⟩ := hWpos δ (lt_min (half_pos hδ₁pos) (by positivity))
  have hθ₀U : θ₀ ∈ U := hball1 (by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ₁pos]; intro i; rw [Pi.zero_apply, Real.dist_eq, sub_zero]
    exact lt_of_lt_of_le (hθ₀_lt i) ((min_le_left _ _).trans (by linarith)))
  obtain ⟨η₁, hη₁pos, hball2⟩ := Metric.isOpen_iff.mp (hUopen.inter (isOpen_lt continuous_const hWcont)) θ₀ ⟨hθ₀U, half_lt_self hW₀⟩
  let η := min (η₁ / 4) (Real.pi / 4); have hηpos : 0 < η := lt_min (by positivity) (by positivity)
  let θ₁ : Fin r → ℝ := fun i => if θ₀ i = 0 then η else θ₀ i
  have hθ₁_ne : ∀ i, θ₁ i ≠ 0 := fun i => by by_cases h : θ₀ i = 0 <;> simp [θ₁, h, hηpos.ne']
  have hθ₁_lt : ∀ i, |θ₁ i| < 3 * Real.pi / 4 := fun i => by
    by_cases h : θ₀ i = 0
    · simp only [θ₁, h, ↓reduceIte, abs_of_pos hηpos]; exact lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
    · simp only [θ₁, h, ↓reduceIte]; exact lt_of_lt_of_le (hθ₀_lt i) ((min_le_right _ _).trans (by linarith [Real.pi_pos]))
  let ε : Fin r → ℝ := fun i => min (η / 2) (|θ₁ i| / 2)
  have hεpos : ∀ i, 0 < ε i := fun i => lt_min (half_pos hηpos) (half_pos (abs_pos.mpr (hθ₁_ne i)))
  let k : Fin r → ℤ := fun i => if 0 < θ₁ i then 0 else 1
  let a : Fin r → ℝ := fun i => θ₁ i + 2 * Real.pi * (k i : ℝ) - ε i
  let b : Fin r → ℝ := fun i => θ₁ i + 2 * Real.pi * (k i : ℝ) + ε i
  refine ⟨a, b, W θ₀ / 2, half_pos hW₀, fun i => ?_, fun θ hθ => ?_⟩
  · have hε1 : ε i ≤ |θ₁ i| / 2 := min_le_right _ _
    have hε2 : ε i < Real.pi / 4 := lt_of_le_of_lt (min_le_left _ _) (by linarith [min_le_right (η₁ / 4) (Real.pi / 4), Real.pi_pos])
    have habs := abs_lt.mp (hθ₁_lt i)
    by_cases hp : 0 < θ₁ i
    · have ha : |θ₁ i| = θ₁ i := abs_of_pos hp
      simp only [a, b, k, hp, ↓reduceIte, Int.cast_zero, mul_zero, add_zero]
      exact ⟨by linarith, by linarith [hεpos i], by linarith [Real.pi_pos]⟩
    · have hneg : θ₁ i < 0 := lt_of_le_of_ne (not_lt.mp hp) (hθ₁_ne i)
      have ha : |θ₁ i| = -θ₁ i := abs_of_neg hneg
      simp only [a, b, k, hp, ↓reduceIte, Int.cast_one, mul_one]
      exact ⟨by linarith [Real.pi_pos], by linarith [hεpos i], by linarith⟩
  · let θ' : Fin r → ℝ := fun i => θ i + 2 * Real.pi * (-k i : ℤ)
    have hdist : dist θ' θ₀ < η₁ := by
      rw [dist_pi_lt_iff hη₁pos]; intro i; have hi := hθ i
      have hsub : θ' i - θ₁ i = θ i - (θ₁ i + 2 * Real.pi * (k i : ℝ)) := by simp [θ']; ring
      have h1 : |θ' i - θ₁ i| ≤ ε i := abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
      have h2 : |θ₁ i - θ₀ i| ≤ η := by by_cases h0' : θ₀ i = 0 <;> simp [θ₁, h0', abs_of_pos hηpos, hηpos.le]
      have h3 : |θ' i - θ₀ i| ≤ ε i + η := by
        calc |θ' i - θ₀ i| = |(θ' i - θ₁ i) + (θ₁ i - θ₀ i)| := by ring_nf
          _ ≤ |θ' i - θ₁ i| + |θ₁ i - θ₀ i| := abs_add_le _ _
          _ ≤ ε i + η := add_le_add h1 h2
      have hεη : ε i ≤ η / 2 := min_le_left _ _; have hη4 : η ≤ η₁ / 4 := min_le_left _ _
      rw [Real.dist_eq]; linarith
    have hmem' := hball2 (Metric.mem_ball.mpr hdist)
    have hshift : (fun i => θ' i + 2 * Real.pi * (k i : ℝ)) = θ := funext fun i => by simp [θ']
    have hW_eq : W θ = W θ' := by rw [← hshift, hWper θ' k]
    exact ⟨hshift ▸ (hUper θ' k).mpr hmem'.1, le_of_lt (hW_eq ▸ hmem'.2)⟩

/-- **Burnside–Brauer–Laplace Concentration Theorem:** for any faithful real character `χ_V`
(bounded in `[-M, M]` with `χ_V g = M ↔ g = 1`), any continuous nonnegative `2π`-periodic
weight `W_denom` positive arbitrarily close to `0`, and any continuous `2π`-periodic `χ`
with `(χ 0).re > 0` constant on `ker(torus)`, some power `k : ℕ` has nonzero integral
`torusIntegral r (fun θ => (χ_V (torus θ))^k * star (χ θ) * W_denom θ) ≠ 0`. -/
theorem burnside_brauer_pos_multiplicity {r : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    (torus : (Fin r → ℝ) → G) (htorus_cont : Continuous torus) (htorus_zero : torus 0 = 1)
    (htorus_per : ∀ θ (k : Fin r → ℤ), torus (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = torus θ)
    (χ_V : G → ℝ) (hχV_cont : Continuous χ_V) {M : ℝ} (hM : 0 < M)
    (hχV_bounds : ∀ g : G, -M ≤ χ_V g ∧ χ_V g ≤ M) (hχV_eq : ∀ g : G, χ_V g = M ↔ g = 1)
    (W_denom : (Fin r → ℝ) → ℝ) (hW_cont : Continuous W_denom) (hW_nn : ∀ θ, 0 ≤ W_denom θ)
    (hW_per : ∀ θ (k : Fin r → ℤ), W_denom (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = W_denom θ)
    (hW_pos : ∀ δ : ℝ, 0 < δ → ∃ θ₀ : Fin r → ℝ, (∀ i, |θ₀ i| < δ) ∧ 0 < W_denom θ₀)
    (χ : (Fin r → ℝ) → ℂ) (hχ_cont : Continuous χ)
    (_hχ_per : ∀ θ (k : Fin r → ℤ), χ (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = χ θ)
    (hχ_pos : 0 < (χ 0).re) (hχ_ker : ∀ θ, torus θ = 1 → χ θ = χ 0) :
    ∃ k : ℕ, torusIntegral r (fun θ => (χ_V (torus θ) : ℂ) ^ k * star (χ θ) * (W_denom θ : ℂ)) ≠ 0 := by
  let P : (Fin r → ℝ) → ℝ := fun θ => (1 + χ_V (torus θ) / M) / 2
  have hP_cont : Continuous P := (continuous_const.add ((hχV_cont.comp htorus_cont).div_const M)).div_const 2
  have hP_bounds (θ : Fin r → ℝ) : 0 ≤ P θ ∧ P θ ≤ 1 := by
    have ⟨hlo, hhi⟩ := hχV_bounds (torus θ)
    have h1 : -1 ≤ χ_V (torus θ) / M := by rw [le_div_iff₀ hM]; linarith
    have h2 : χ_V (torus θ) / M ≤ 1 := by rw [div_le_iff₀ hM]; linarith
    exact ⟨by dsimp only [P]; linarith, by dsimp only [P]; linarith⟩
  have hP_zero : P 0 = 1 := by dsimp only [P]; rw [htorus_zero, (hχV_eq 1).mpr rfl, div_self hM.ne']; norm_num
  have hP_per (θ : Fin r → ℝ) (k : Fin r → ℤ) : P (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = P θ := by simp only [P, htorus_per]
  let K : Set (Fin r → ℝ) := torusCube r ∩ {θ | (χ θ).re ≤ (χ 0).re / 2}
  have hK_compact : IsCompact K := (isCompact_torusCube r).inter_right (isClosed_le (Complex.continuous_re.comp hχ_cont) continuous_const)
  have hK_lt (θ : Fin r → ℝ) (hθ : θ ∈ K) : P θ < 1 := by
    have hne : torus θ ≠ 1 := fun h1 => by
      have hle : (χ θ).re ≤ (χ 0).re / 2 := hθ.2
      have heq : (χ θ).re = (χ 0).re := congrArg Complex.re (hχ_ker θ h1)
      linarith
    have hlt : χ_V (torus θ) / M < 1 := (div_lt_one hM).mpr (lt_of_le_of_ne (hχV_bounds (torus θ)).2 fun heq => hne ((hχV_eq _).mp heq))
    dsimp only [P]; linarith
  have hex_m : ∃ m : ℕ, 0 < torusIntegralReal r (fun θ => P θ ^ m * (χ θ).re * W_denom θ) := by
    by_cases hKne : K.Nonempty
    · obtain ⟨θmax, hθmaxK, hmax⟩ := hK_compact.exists_isMaxOn hKne hP_cont.continuousOn
      let r_bad : ℝ := P θmax; have hr_bad_nn : 0 ≤ r_bad := (hP_bounds θmax).1; have hr_bad_lt : r_bad < 1 := hK_lt θmax hθmaxK
      let r_good : ℝ := (r_bad + 1) / 2; have hr_lt : r_bad < r_good := by dsimp only [r_good]; linarith
      have hr_good_pos : 0 < r_good := by linarith
      obtain ⟨a, b, c₀, hc₀, hab, hbox⟩ := exists_shifted_pos_box (U := {θ | r_good < P θ})
        (isOpen_lt continuous_const hP_cont) (by change r_good < P 0; rw [hP_zero]; dsimp only [r_good]; linarith)
        hW_cont (fun θ k => by change r_good < P _ ↔ r_good < P _; rw [hP_per]) hW_per hW_pos
      let Φ : (Fin r → ℝ) → ℝ := fun θ => ∏ i : Fin r, unitTent (a i) (b i) (θ i)
      have hΦ_cont : Continuous Φ := continuous_finsetProd _ fun i _ => (unitTent_props (hab i).2.1).1.comp (continuous_apply i)
      have hΦ_bounds (θ : Fin r → ℝ) : 0 ≤ Φ θ ∧ Φ θ ≤ 1 :=
        ⟨Finset.prod_nonneg fun i _ => (unitTent_props (hab i).2.1).2.1 (θ i) |>.1,
         Finset.prod_le_one (fun i _ => (unitTent_props (hab i).2.1).2.1 (θ i) |>.1) fun i _ => (unitTent_props (hab i).2.1).2.1 (θ i) |>.2⟩
      have hΦ_zero (θ : Fin r → ℝ) (hnot : ¬ ∀ i, θ i ∈ Set.Icc (a i) (b i)) : Φ θ = 0 := by
        push Not at hnot; obtain ⟨i, hi⟩ := hnot
        exact Finset.prod_eq_zero (Finset.mem_univ i) ((unitTent_props (hab i).2.1).2.2.1 (θ i) hi)
      have hΦ_int_pos : 0 < torusIntegralReal r Φ := by
        have hbox_inner := torusIntegralReal_box_ge r (fun i => a i + (b i - a i) / 3) (fun i => b i - (b i - a i) / 3)
          (c := 1) hΦ_cont (fun i => ⟨by linarith [(hab i).1, (hab i).2.1], by linarith [(hab i).2.1], by linarith [(hab i).2.1, (hab i).2.2]⟩)
          zero_le_one (fun θ _ => (hΦ_bounds θ).1) fun θ hθ =>
          le_of_eq (Finset.prod_eq_one fun i _ => (unitTent_props (hab i).2.1).2.2.2 (θ i) (hθ i)).symm
        have hvol_pos : 0 < ∏ i : Fin r, ((b i - (b i - a i) / 3) - (a i + (b i - a i) / 3)) :=
          Finset.prod_pos fun i _ => by linarith [(hab i).2.1]
        linarith
      obtain ⟨θc, _, hmaxC⟩ := (isCompact_torusCube r).exists_isMaxOn ⟨0, fun _ _ => ⟨le_rfl, by positivity⟩⟩
        ((continuous_abs.comp (Complex.continuous_re.comp hχ_cont)).mul hW_cont).continuousOn
      let C_neg : ℝ := |(χ θc).re| * W_denom θc; have hC_nn : 0 ≤ C_neg := mul_nonneg (abs_nonneg _) (hW_nn θc)
      let A : ℝ := ((χ 0).re / 2) * c₀ * torusIntegralReal r Φ; have hA_pos : 0 < A := mul_pos (mul_pos (half_pos hχ_pos) hc₀) hΦ_int_pos
      let B : ℝ := C_neg * (2 * Real.pi) ^ r; have hB_nn : 0 ≤ B := mul_nonneg hC_nn (by positivity)
      have htend := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hr_bad_nn hr_good_pos.le) ((div_lt_one hr_good_pos).mpr hr_lt)
      obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp htend) (A / (B + 1)) (div_pos hA_pos (by linarith))
      refine ⟨m, ?_⟩
      have hAB : B * r_bad ^ m < A * r_good ^ m := by
        have h1 := hm m le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (div_nonneg hr_bad_nn hr_good_pos.le) m), div_pow] at h1
        have hrgm : 0 < r_good ^ m := pow_pos hr_good_pos m
        have h2 : (B + 1) * (r_bad ^ m / r_good ^ m) < A := by
          have := mul_lt_mul_of_pos_left h1 (show 0 < B + 1 by linarith); rwa [mul_div_cancel₀ _ (by linarith)] at this
        have h3 : B * (r_bad ^ m / r_good ^ m) < A := by nlinarith [div_nonneg (pow_nonneg hr_bad_nn m) hrgm.le]
        have h4 := mul_lt_mul_of_pos_right h3 hrgm; rwa [mul_assoc, div_mul_cancel₀ _ hrgm.ne'] at h4
      have hpt (θ : Fin r → ℝ) (hθQ : θ ∈ torusCube r) :
          r_good ^ m * (((χ 0).re / 2) * c₀) * Φ θ - r_bad ^ m * C_neg ≤ P θ ^ m * (χ θ).re * W_denom θ := by
        by_cases hθK : θ ∈ K
        · have hnotB : ¬ ∀ i, θ i ∈ Set.Icc (a i) (b i) := fun hB => by
            have hlt' : r_good < P θ := (hbox θ hB).1
            have hle' : P θ ≤ r_bad := hmax hθK
            linarith
          rw [hΦ_zero θ hnotB, mul_zero, zero_sub]
          have h1 : P θ ^ m * (|(χ θ).re| * W_denom θ) ≤ r_bad ^ m * C_neg :=
            mul_le_mul (pow_le_pow_left₀ (hP_bounds θ).1 (hmax hθK) m) (hmaxC hθQ) (mul_nonneg (abs_nonneg _) (hW_nn θ)) (pow_nonneg hr_bad_nn m)
          have hnn' : 0 ≤ P θ ^ m * W_denom θ := mul_nonneg (pow_nonneg (hP_bounds θ).1 m) (hW_nn θ)
          nlinarith [neg_abs_le (χ θ).re]
        · have hχ_ge : (χ 0).re / 2 < (χ θ).re := by by_contra hle; exact hθK ⟨hθQ, not_lt.mp hle⟩
          by_cases hB : ∀ i, θ i ∈ Set.Icc (a i) (b i)
          · obtain ⟨hPU, hWc⟩ := hbox θ hB
            have h1 : r_good ^ m * (((χ 0).re / 2) * c₀) ≤ P θ ^ m * (χ θ).re * W_denom θ := by
              have hPm : r_good ^ m ≤ P θ ^ m := pow_le_pow_left₀ hr_good_pos.le (le_of_lt hPU) m
              have hχW : ((χ 0).re / 2) * c₀ ≤ (χ θ).re * W_denom θ :=
                mul_le_mul hχ_ge.le hWc hc₀.le (le_of_lt (lt_trans (half_pos hχ_pos) hχ_ge))
              have := mul_le_mul hPm hχW (mul_nonneg (half_pos hχ_pos).le hc₀.le) (pow_nonneg (hP_bounds θ).1 m); linarith
            have h2 := mul_le_of_le_one_right (mul_nonneg (pow_nonneg hr_good_pos.le m) (mul_nonneg (half_pos hχ_pos).le hc₀.le)) (hΦ_bounds θ).2
            linarith [mul_nonneg (pow_nonneg hr_bad_nn m) hC_nn]
          · rw [hΦ_zero θ hB, mul_zero, zero_sub]
            have hnn1 : 0 ≤ P θ ^ m * (χ θ).re * W_denom θ :=
              mul_nonneg (mul_nonneg (pow_nonneg (hP_bounds θ).1 m) (lt_trans (half_pos hχ_pos) hχ_ge).le) (hW_nn θ)
            linarith [mul_nonneg (pow_nonneg hr_bad_nn m) hC_nn]
      have hmono := torusIntegralReal_mono_on_cube r
        (f := fun θ => r_good ^ m * (((χ 0).re / 2) * c₀) * Φ θ - r_bad ^ m * C_neg)
        (g := fun θ => P θ ^ m * (χ θ).re * W_denom θ)
        ((continuous_const.mul hΦ_cont).sub continuous_const)
        (((hP_cont.pow m).mul (Complex.continuous_re.comp hχ_cont)).mul hW_cont) hpt
      rw [torusIntegralReal_sub r (f := fun θ => r_good ^ m * (((χ 0).re / 2) * c₀) * Φ θ)
        (g := fun _ => r_bad ^ m * C_neg) (continuous_const.mul hΦ_cont) continuous_const,
        torusIntegralReal_const_mul, torusIntegralReal_const] at hmono
      have hdiff : A * r_good ^ m - B * r_bad ^ m =
          r_good ^ m * ((χ 0).re / 2 * c₀) * torusIntegralReal r Φ - r_bad ^ m * C_neg * (2 * Real.pi) ^ r := by dsimp only [A, B]; ring
      linarith
    · refine ⟨0, ?_⟩
      obtain ⟨a, b, c₀, hc₀, hab, hbox⟩ := exists_shifted_pos_box isOpen_univ trivial hW_cont (fun _ _ => Iff.rfl) hW_per hW_pos
      have hge (θ : Fin r → ℝ) (hθQ : θ ∈ torusCube r) : (χ 0).re / 2 < (χ θ).re := by by_contra hle; exact hKne ⟨θ, hθQ, not_lt.mp hle⟩
      have hbox_int := torusIntegralReal_box_ge r a b (c := ((χ 0).re / 2) * c₀)
        (f := fun θ => P θ ^ 0 * (χ θ).re * W_denom θ)
        (((hP_cont.pow 0).mul (Complex.continuous_re.comp hχ_cont)).mul hW_cont)
        (fun i => ⟨(hab i).1.le, (hab i).2.1.le, (hab i).2.2.le⟩) (mul_nonneg (half_pos hχ_pos).le hc₀.le)
        (fun θ hθQ => by simp only [pow_zero, one_mul]; exact mul_nonneg (lt_trans (half_pos hχ_pos) (hge θ hθQ)).le (hW_nn θ))
        (fun θ hθB => by
          have hθQ : θ ∈ torusCube r := fun i _ => ⟨(hab i).1.le.trans (hθB i).1, (hθB i).2.trans (hab i).2.2.le⟩
          simp only [pow_zero, one_mul]; exact mul_le_mul (hge θ hθQ).le (hbox θ hθB).2 hc₀.le (lt_trans (half_pos hχ_pos) (hge θ hθQ)).le)
      exact lt_of_lt_of_le (mul_pos (mul_pos (half_pos hχ_pos) hc₀) (Finset.prod_pos fun i _ => by linarith [(hab i).2.1])) hbox_int
  obtain ⟨m, hm_pos⟩ := hex_m
  have hPm_ne : torusIntegral r (fun θ => (P θ : ℂ) ^ m * star (χ θ) * (W_denom θ : ℂ)) ≠ 0 := by
    intro h0; have hre := congrArg Complex.re h0
    rw [torusIntegral_re_eq r (f := fun θ => (P θ : ℂ) ^ m * star (χ θ) * (W_denom θ : ℂ))
      (((Complex.continuous_ofReal.comp hP_cont).pow m).mul (continuous_star.comp hχ_cont) |>.mul (Complex.continuous_ofReal.comp hW_cont)),
      Complex.zero_re] at hre
    have heq : (fun θ => ((P θ : ℂ) ^ m * star (χ θ) * (W_denom θ : ℂ)).re) = fun θ => P θ ^ m * (χ θ).re * W_denom θ :=
      funext fun θ => by
        rw [← Complex.ofReal_pow, show ((P θ ^ m : ℝ) : ℂ) * star (χ θ) * (W_denom θ : ℂ) =
          (((P θ ^ m * W_denom θ : ℝ) : ℂ)) * star (χ θ) by push_cast; ring, Complex.re_ofReal_mul]
        simp; ring
    rw [heq] at hre; linarith
  have hexpand (θ : Fin r → ℝ) :
      (P θ : ℂ) ^ m * star (χ θ) * (W_denom θ : ℂ) =
        ∑ k ∈ Finset.range (m + 1),
          ((1 / (2 : ℂ)) ^ (m - k) * ((1 / (2 * M : ℂ)) ^ k * (Nat.choose m k : ℂ))) *
            ((χ_V (torus θ) : ℂ) ^ k * star (χ θ) * (W_denom θ : ℂ)) := by
    have hPeq : (P θ : ℂ) = (1 / (2 * M : ℂ)) * (χ_V (torus θ) : ℂ) + (1 / (2 : ℂ)) := by
      dsimp only [P]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hM.ne']; ring
    rw [hPeq, add_pow, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_pow]; ring
  simp_rw [hexpand] at hPm_ne
  rw [torusIntegral_finsetSum r (Finset.range (m + 1))
    (f := fun k θ => ((1 / (2 : ℂ)) ^ (m - k) * ((1 / (2 * M : ℂ)) ^ k * (Nat.choose m k : ℂ))) *
      ((χ_V (torus θ) : ℂ) ^ k * star (χ θ) * (W_denom θ : ℂ)))
    (fun k _ => continuous_const.mul ((((Complex.continuous_ofReal.comp (hχV_cont.comp htorus_cont)).pow k).mul
      (continuous_star.comp hχ_cont)).mul (Complex.continuous_ofReal.comp hW_cont)))] at hPm_ne
  obtain ⟨k, _, hk_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hPm_ne
  rw [torusIntegral_const_mul] at hk_ne
  exact ⟨k, (mul_ne_zero_iff.mp hk_ne).2⟩

end
end EverythingIsALie.Lie.CompactLieGeneralHaar
