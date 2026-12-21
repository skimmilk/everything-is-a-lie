/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.LatticeQCD.WilsonDiracOperator4D
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# 4D Dynamical Wilson Lattice QCD: Hopping Decay, Pion Positivity & Meson Mass Gap

Builds on `WilsonDiracOperator4D` to establish exact locality, exponential decay of the quark
propagator, pion positivity, Weingarten's meson inequality, and volume-uniform exponential decay
of connected meson correlators in dynamical `N_f = 2m` `SU(N)` Wilson Lattice QCD:

1. **Exact Finite Propagation Speed (`dist1`, `timeDist`, `wilsonHopping_pow_eq_zero_of_dist1_gt`):**
   `(H_W(U)^n)_{x, y} = 0` whenever `n < dist1 x y` (and whenever `n < timeDist x y`).
2. **Uniform Quark Propagator Decay (`quarkPropBlock_opNorm_le`, `quarkPropBlock_frobNormSq_le`):**
   For all `|κ| < 1/8`, all `L`, `N`, and `U : SUNConfig4D N L`,
   `‖S_U(x, y)‖_op ≤ (8|κ|)^{dist1 x y} / (1 - 8|κ|)` and
   `‖S_U(x, y)‖_F² ≤ (4 N / (1 - 8|κ|)²) * (8|κ|)^{2 * dist1 x y}`.
3. **Pion Positivity, Weingarten Inequality & Local Gauge Invariance:**
   From `γ₅`-Hermiticity `S_U(y, x) = (γ₅ ⊗ I_N) S_U(x, y)ᴴ (γ₅ ⊗ I_N)`, proves
   `C_π(U; x, y) = ‖S_U(x, y)‖_F² ≥ 0` pointwise, `‖C_Γ(U; x, y)‖ ≤ C_π(U; x, y)` for all unitary
   spin bilinears `Γ₁, Γ₂` (including pseudoscalar `π` and vector `ρ`), and exact local `SU(N)`
   gauge invariance of `C_Γ(U; x, y)`.
4. **Dynamical `N_f = 2m` `SU(N)` Wilson Lattice QCD Measure & Meson Mass Gap:**
   Constructs `qcdBoltzmannWeight`, `qcdPartitionFn > 0`, and `qcdExpect` for arbitrary `N : ℕ`
   (including `SU(3)`), `β : ℝ`, `|κ| < 1/8`, `NfPairs : ℕ`, and proves volume-uniform,
   `β`-uniform exponential decay `0 ≤ ⟨C_π(x, y)⟩_{QCD} ≤ (4N / (1 - 8κ)²) (8κ)^{2 t}` and
   `|⟨C_Γ(x, y)⟩_{QCD}| ≤ (4N / (1 - 8κ)²) (8κ)^{2 t}` with mass gap `m_meson ≥ -2 log(8κ) > 0`.
-/

namespace EverythingIsALie.LatticeGauge.WilsonFermions4D
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open EverythingIsALie.LatticeGauge EverythingIsALie.LatticeGauge.SU2D4 EverythingIsALie.LatticeGauge.SUND4
open EverythingIsALie.Lie MeasureTheory
open scoped BigOperators Matrix

noncomputable section

/-! ### 1. Lattice `L¹` Distance, Time Separation & Exact Finite Propagation Speed -/

/-- `L¹` (Manhattan) lattice distance between two 4D sites `x, y : Site4D L`. -/
def dist1 {L : Fin 4 → ℕ} (x y : Site4D L) : ℕ :=
  ∑ μ : Fin 4, Int.natAbs ((x μ).1 - (y μ).1 : ℤ)

/-- Euclidean time separation `|x₃ - y₃|` along the time axis `μ = 3`. -/
def timeDist {L : Fin 4 → ℕ} (x y : Site4D L) : ℕ :=
  Int.natAbs ((x 3).1 - (y 3).1 : ℤ)

theorem dist1_self {L : Fin 4 → ℕ} (x : Site4D L) : dist1 x x = 0 := by simp [dist1]
theorem dist1_comm {L : Fin 4 → ℕ} (x y : Site4D L) : dist1 x y = dist1 y x :=
  Finset.sum_congr rfl fun _ _ => by rw [← Int.natAbs_neg, neg_sub]
theorem dist1_triangle {L : Fin 4 → ℕ} (x y z : Site4D L) : dist1 x z ≤ dist1 x y + dist1 y z := by
  rw [dist1, dist1, dist1, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun μ _ => by
    rw [show ((x μ).1 : ℤ) - (z μ).1 = ((x μ).1 - (y μ).1) + ((y μ).1 - (z μ).1) by ring]; exact Int.natAbs_add_le _ _
theorem timeDist_le_dist1 {L : Fin 4 → ℕ} (x y : Site4D L) : timeDist x y ≤ dist1 x y :=
  Finset.single_le_sum (f := fun μ : Fin 4 => Int.natAbs ((x μ).1 - (y μ).1 : ℤ)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (3 : Fin 4))
theorem dist1_step4D {L : Fin 4 → ℕ} (x : Site4D L) (μ : Fin 4) (h : (x μ).1 < L μ) : dist1 x (step4D x μ h) = 1 := by
  unfold dist1; rw [Finset.sum_eq_single μ]; · simp [step4D_apply_self]
  · intro ν _ hν; simp [step4D_apply_ne _ _ hν]
  · intro hm; exact absurd (Finset.mem_univ μ) hm

/-- Single hopping step vanishes whenever `dist1 x y > 1`. -/
theorem wilsonHopping_eq_zero_of_dist1_gt_one {N : ℕ} {L : Fin 4 → ℕ}
    (U : SUNConfig4D N L) {x y : Site4D L} (hdist : 1 < dist1 x y) (α β : Fin 4) (a b : Fin N) :
    wilsonHopping U (x, α, a) (y, β, b) = 0 := by
  simp only [wilsonHopping, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun μ _ => ?_; simp only [wilsonHoppingDir]
  have h1 : (if h : (x μ).1 < L μ then if y = step4D x μ h then ((1 - γE μ) α β * (U (mkLink4D x μ h)).1 a b) else 0 else 0) = 0 := by
    split_ifs with h hy; · subst hy; rw [dist1_step4D] at hdist; omega
    · rfl
    · rfl
  have h2 : (if h : (y μ).1 < L μ then if x = step4D y μ h then ((1 + γE μ) α β * (star (U (mkLink4D y μ h)).1) a b) else 0 else 0) = 0 := by
    split_ifs with h hx; · subst hx; rw [dist1_comm, dist1_step4D] at hdist; omega
    · rfl
    · rfl
  rw [h1, h2, add_zero]
/-- **Exact Finite Propagation Speed of `H_W(U)^n`:** `(H_W(U)^n)_{x, y} = 0` whenever `n < dist1 x y`. -/
theorem wilsonHopping_pow_eq_zero_of_dist1_gt {N : ℕ} {L : Fin 4 → ℕ} (U : SUNConfig4D N L) :
    ∀ (n : ℕ) {x y : Site4D L}, n < dist1 x y → ∀ (α β : Fin 4) (a b : Fin N),
      (wilsonHopping U ^ n) (x, α, a) (y, β, b) = 0
  | 0, x, y, hdist, α, β, a, b => by
      have hne : x ≠ y := fun h => by subst h; rw [dist1_self] at hdist; omega
      simp [hne]
  | n + 1, x, y, hdist, α, β, a, b => by
      rw [pow_succ, Matrix.mul_apply, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun z _ => ?_; rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun c _ => ?_
      have htri := dist1_triangle x z y
      by_cases hxz : n < dist1 x z
      · rw [wilsonHopping_pow_eq_zero_of_dist1_gt U n hxz, zero_mul]
      · rw [wilsonHopping_eq_zero_of_dist1_gt_one U (by omega), mul_zero]
theorem wilsonHopping_pow_eq_zero_of_timeDist_gt {N : ℕ} {L : Fin 4 → ℕ}
    (U : SUNConfig4D N L) (n : ℕ) {x y : Site4D L} (ht : n < timeDist x y)
    (α β : Fin 4) (a b : Fin N) : (wilsonHopping U ^ n) (x, α, a) (y, β, b) = 0 :=
  wilsonHopping_pow_eq_zero_of_dist1_gt U n (lt_of_lt_of_le ht (timeDist_le_dist1 x y)) α β a b

/-! ### 2. Quark Propagator Block & Gauge-Field-Uniform Exponential Decay -/

/-- Spin-color index type `Fin 4 × Fin N`, site-to-site block, and quark propagator `S_U(x, y)`. -/
abbrev SpinColorIdx (N : ℕ) := Fin 4 × Fin N
def siteBlock {N : ℕ} {L : Fin 4 → ℕ} (M : Matrix (FermionIdx L N) (FermionIdx L N) ℂ) (x y : Site4D L) :
    Matrix (SpinColorIdx N) (SpinColorIdx N) ℂ := fun ⟨α, a⟩ ⟨β, b⟩ => M (x, α, a) (y, β, b)
def quarkPropBlock {N : ℕ} {L : Fin 4 → ℕ} (U : SUNConfig4D N L) (κ : ℝ) (x y : Site4D L) :
    Matrix (SpinColorIdx N) (SpinColorIdx N) ℂ := siteBlock (wilsonDirac U κ)⁻¹ x y
private def projSite {L : Fin 4 → ℕ} {N : ℕ} (x : Site4D L) :
    EuclideanSpace ℂ (FermionIdx L N) →L[ℂ] EuclideanSpace ℂ (SpinColorIdx N) :=
  LinearMap.toContinuousLinearMap { toFun := fun v => WithLp.toLp 2 (fun p : SpinColorIdx N => v.ofLp (x, p.1, p.2)), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
private def embedSite {L : Fin 4 → ℕ} {N : ℕ} (y : Site4D L) :
    EuclideanSpace ℂ (SpinColorIdx N) →L[ℂ] EuclideanSpace ℂ (FermionIdx L N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => WithLp.toLp 2 (fun i : FermionIdx L N => if i.1 = y then w.ofLp (i.2.1, i.2.2) else 0)
      map_add' := fun u v => by ext ⟨z, α, a⟩; dsimp; split_ifs <;> simp
      map_smul' := fun c u => by ext ⟨z, α, a⟩; dsimp; split_ifs <;> simp }
private lemma projSite_apply {L : Fin 4 → ℕ} {N : ℕ} (x : Site4D L) (v : EuclideanSpace ℂ (FermionIdx L N)) (p : SpinColorIdx N) : (projSite x v).ofLp p = v.ofLp (x, p.1, p.2) := rfl
private lemma embedSite_apply {L : Fin 4 → ℕ} {N : ℕ} (y : Site4D L) (w : EuclideanSpace ℂ (SpinColorIdx N)) (i : FermionIdx L N) : (embedSite y w).ofLp i = if i.1 = y then w.ofLp (i.2.1, i.2.2) else 0 := rfl
private lemma projSite_opNorm_le_one {L : Fin 4 → ℕ} {N : ℕ} (x : Site4D L) : ‖projSite (L := L) (N := N) x‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_; rw [one_mul]
  have hsq : ‖projSite x v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]; conv_rhs => rw [Fintype.sum_prod_type]
    exact Finset.single_le_sum (f := fun z : Site4D L => ∑ p : SpinColorIdx N, ‖v.ofLp (z, p.1, p.2)‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ x)
  nlinarith [norm_nonneg (projSite x v), norm_nonneg v]
private lemma embedSite_opNorm_le_one {L : Fin 4 → ℕ} {N : ℕ} (y : Site4D L) : ‖embedSite (L := L) (N := N) y‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => ?_; rw [one_mul]
  have hsq : ‖embedSite y w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_eq_single y]; · simp [embedSite_apply]
    · intro z _ hz; exact Finset.sum_eq_zero fun _ _ => by simp [embedSite_apply, hz]
    · intro hm; exact absurd (Finset.mem_univ y) hm
  nlinarith [norm_nonneg (embedSite y w), norm_nonneg w]
private lemma matOp_siteBlock_eq {N : ℕ} {L : Fin 4 → ℕ} (M : Matrix (FermionIdx L N) (FermionIdx L N) ℂ) (x y : Site4D L) :
    matOp (siteBlock M x y) = (projSite x).comp ((matOp M).comp (embedSite y)) := by
  ext w ⟨α, a⟩; simp only [matOp_apply, ContinuousLinearMap.comp_apply, projSite_apply, Matrix.mulVec, dotProduct, siteBlock, Fintype.sum_prod_type]
  symm; rw [Finset.sum_eq_single y]
  · exact Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun b _ => by simp [embedSite_apply]
  · intro z _ hz; exact Finset.sum_eq_zero fun β _ => Finset.sum_eq_zero fun b _ => by simp [embedSite_apply, hz]
  · intro hm; exact absurd (Finset.mem_univ y) hm
private lemma smul_matOp_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ℂ) (M : Matrix ι ι ℂ) :
    ∀ n : ℕ, (c • matOp M) ^ n = matOp ((c ^ n) • (M ^ n))
  | 0 => by simp [matOp_one]
  | n + 1 => by rw [pow_succ, smul_matOp_pow c M n, ← matOp_smul, ← matOp_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ, pow_succ]

/-- **Uniform Exponential Decay of the 4D Gauged Quark Propagator (`L¹` distance):**
`‖S_U(x, y)‖_op ≤ (8|κ|)^{dist1 x y} / (1 - 8|κ|)` for all `|κ| < 1/8`, `L`, `N`, `U`. -/
theorem quarkPropBlock_opNorm_le {N : ℕ} {L : Fin 4 → ℕ}
    (U : SUNConfig4D N L) {κ : ℝ} (hκ : |κ| < 1 / 8) (x y : Site4D L) :
    ‖matOp (quarkPropBlock U κ x y)‖ ≤ (8 * |κ|) ^ dist1 x y / (1 - 8 * |κ|) := by
  set T := (κ : ℂ) • matOp (wilsonHopping U)
  let Φ : (EuclideanSpace ℂ (FermionIdx L N) →L[ℂ] EuclideanSpace ℂ (FermionIdx L N)) →L[ℂ]
      (EuclideanSpace ℂ (SpinColorIdx N) →L[ℂ] EuclideanSpace ℂ (SpinColorIdx N)) :=
    (ContinuousLinearMap.compL ℂ _ _ _ (projSite x)).comp
      ((ContinuousLinearMap.compL ℂ _ _ _).flip (embedSite y))
  have hΦ : ∀ A, Φ A = (projSite x).comp (A.comp (embedSite y)) := fun _ => rfl
  have hsum : HasSum (fun n : ℕ => Φ (T ^ n)) (matOp (quarkPropBlock U κ x y)) := by
    have h := (wilsonDirac_inv_hasSum U hκ).map Φ Φ.continuous; rwa [hΦ, ← matOp_siteBlock_eq] at h
  have hpow8 : ∀ n : ℕ, ‖(matOp (wilsonHopping U)) ^ n‖ ≤ 8 ^ n := fun n => by
    induction n with
    | zero =>
        simpa only [pow_zero] using (ContinuousLinearMap.opNorm_le_bound
          (1 : EuclideanSpace ℂ (FermionIdx L N) →L[ℂ] _) zero_le_one fun v => by simp)
    | succ k ih =>
        rw [pow_succ, pow_succ]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul ih (wilsonHopping_opNorm_le_eight U) (norm_nonneg _) (by positivity))
  have hterm_le : ∀ n : ℕ, ‖Φ (T ^ n)‖ ≤ if n < dist1 x y then 0 else (8 * |κ|) ^ n := fun n => by
    set Mn : Matrix (FermionIdx L N) (FermionIdx L N) ℂ := ((κ : ℂ) ^ n) • (wilsonHopping U ^ n)
    rw [smul_matOp_pow (κ : ℂ) (wilsonHopping U) n, hΦ, ← matOp_siteBlock_eq]
    split_ifs with hlt
    · have h0 : siteBlock Mn x y = 0 := by
        ext ⟨α, a⟩ ⟨β, b⟩; simp [siteBlock, Mn, wilsonHopping_pow_eq_zero_of_dist1_gt U n hlt α β a b]
      rw [h0]; simp [matOp]
    · rw [matOp_siteBlock_eq]
      have h1 : ‖(projSite x).comp ((matOp Mn).comp (embedSite y))‖ ≤ ‖matOp Mn‖ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
          (mul_le_mul (projSite_opNorm_le_one x) (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one).trans <|
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (embedSite_opNorm_le_one y) (norm_nonneg _)) zero_le_one).trans_eq (by ring)
      have h2 : ‖matOp Mn‖ ≤ (8 * |κ|) ^ n := by
        rw [show matOp Mn = ((κ : ℂ) ^ n) • (matOp (wilsonHopping U)) ^ n from by rw [← matOp_pow, ← matOp_smul],
          norm_smul, norm_pow, Complex.norm_real, Real.norm_eq_abs, mul_comm, mul_pow]
        exact mul_le_mul_of_nonneg_right (hpow8 n) (pow_nonneg (abs_nonneg κ) n)
      exact h1.trans h2
  have htail_hasSum : HasSum (fun n : ℕ => if n < dist1 x y then (0 : ℝ) else (8 * |κ|) ^ n) ((8 * |κ|) ^ dist1 x y / (1 - 8 * |κ|)) := by
    have hgeom := (hasSum_geometric_of_lt_one (r := 8 * |κ|) (by positivity) (by linarith)).mul_left ((8 * |κ|) ^ dist1 x y)
    rw [div_eq_mul_inv, ← hasSum_nat_add_iff' (dist1 x y), Finset.sum_eq_zero fun i hi => by simp [Finset.mem_range.mp hi], sub_zero]
    exact hgeom.congr_fun fun m => by rw [if_neg (by omega), add_comm, pow_add]
  have hsummable_norm := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le htail_hasSum.summable
  exact (by rw [← hsum.tsum_eq]; exact norm_tsum_le_tsum_norm hsummable_norm : ‖matOp (quarkPropBlock U κ x y)‖ ≤ _).trans
    ((Summable.tsum_le_tsum hterm_le hsummable_norm htail_hasSum.summable).trans_eq htail_hasSum.tsum_eq)

/-- Uniform exponential decay in Euclidean time separation `t = timeDist x y`. -/
theorem quarkPropBlock_opNorm_le_time {N : ℕ} {L : Fin 4 → ℕ} (U : SUNConfig4D N L) {κ : ℝ} (hκ : |κ| < 1 / 8) (x y : Site4D L) :
    ‖matOp (quarkPropBlock U κ x y)‖ ≤ (8 * |κ|) ^ timeDist x y / (1 - 8 * |κ|) :=
  (quarkPropBlock_opNorm_le U hκ x y).trans <|
    div_le_div_of_nonneg_right (pow_le_pow_of_le_one (by positivity) (by linarith) (timeDist_le_dist1 x y)) (by linarith)

/-- Squared Frobenius norm `‖M‖_F² = ∑_{i, j} ‖M i j‖²` and its operator-norm bound. -/
def frobNormSq {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) : ℝ := ∑ i : ι, ∑ j : ι, ‖M i j‖ ^ 2
theorem frobNormSq_nonneg {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) : 0 ≤ frobNormSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem frobNormSq_le_card_mul_opNorm_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) : frobNormSq M ≤ (Fintype.card ι : ℝ) * ‖matOp M‖ ^ 2 := by
  rw [frobNormSq, Finset.sum_comm]
  calc ∑ j : ι, ∑ i : ι, ‖M i j‖ ^ 2 ≤ ∑ _j : ι, ‖matOp M‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        let ej : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun k => if k = j then (1 : ℂ) else 0)
        have hej : ‖ej‖ = 1 := by
          have hsq : ‖ej‖ ^ 2 = 1 := by
            rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single j]; · simp [ej]
            · intro k _ hk; simp [ej, hk]
            · intro hm; exact absurd (Finset.mem_univ j) hm
          nlinarith [norm_nonneg ej]
        have hcol : ‖matOp M ej‖ ^ 2 = ∑ i : ι, ‖M i j‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [show (matOp M ej).ofLp i = M i j from by
            simp only [matOp_apply, Matrix.mulVec, dotProduct, ej]; rw [Finset.sum_eq_single j]; · simp
            · intro k _ hk; simp [hk]
            · intro hm; exact absurd (Finset.mem_univ j) hm]
        rw [← hcol]; have hle := ContinuousLinearMap.le_opNorm (matOp M) ej; rw [hej, mul_one] at hle
        nlinarith [norm_nonneg (matOp M ej), norm_nonneg (matOp M)]
    _ = (Fintype.card ι : ℝ) * ‖matOp M‖ ^ 2 := by simp
/-- Uniform Frobenius-norm decay of `S_U(x, y)`. -/
theorem quarkPropBlock_frobNormSq_le {N : ℕ} {L : Fin 4 → ℕ} (U : SUNConfig4D N L) {κ : ℝ} (hκ : |κ| < 1 / 8) (x y : Site4D L) :
    frobNormSq (quarkPropBlock U κ x y) ≤ (4 * (N : ℝ) / (1 - 8 * |κ|) ^ 2) * (8 * |κ|) ^ (2 * dist1 x y) := by
  have hcard : (Fintype.card (SpinColorIdx N) : ℝ) = 4 * (N : ℝ) := by simp [SpinColorIdx, Fintype.card_prod]
  have hop2 := pow_le_pow_left₀ (norm_nonneg _) (quarkPropBlock_opNorm_le U hκ x y) 2
  calc frobNormSq (quarkPropBlock U κ x y) ≤ (4 * (N : ℝ)) * ‖matOp (quarkPropBlock U κ x y)‖ ^ 2 := by
        simpa [hcard] using frobNormSq_le_card_mul_opNorm_sq (quarkPropBlock U κ x y)
    _ ≤ (4 * (N : ℝ)) * ((8 * |κ|) ^ dist1 x y / (1 - 8 * |κ|)) ^ 2 := mul_le_mul_of_nonneg_left hop2 (by positivity)
    _ = (4 * (N : ℝ) / (1 - 8 * |κ|) ^ 2) * (8 * |κ|) ^ (2 * dist1 x y) := by rw [div_pow, ← pow_mul, mul_comm (dist1 x y) 2]; ring

/-! ### 3. `γ₅`-Hermiticity of `S_U`, Pion Positivity, Weingarten Inequality & Gauge Invariance -/

/-- Spin-color tensor operator `Γ ⊗ I_N` and color gauge operator `I₄ ⊗ g` on `SpinColorIdx N`. -/
def spinColorMat (Γ : Matrix (Fin 4) (Fin 4) ℂ) (N : ℕ) : Matrix (SpinColorIdx N) (SpinColorIdx N) ℂ :=
  fun ⟨α, a⟩ ⟨β, b⟩ => if a = b then Γ α β else 0
def colorSpinMat {N : ℕ} (g : CompactSU N) : Matrix (SpinColorIdx N) (SpinColorIdx N) ℂ :=
  fun ⟨α, a⟩ ⟨β, b⟩ => if α = β then g.1 a b else 0

theorem spinColorMat_mul (Γ₁ Γ₂ : Matrix (Fin 4) (Fin 4) ℂ) (N : ℕ) :
    spinColorMat Γ₁ N * spinColorMat Γ₂ N = spinColorMat (Γ₁ * Γ₂) N := by
  ext ⟨α, a⟩ ⟨β, b⟩; simp only [Matrix.mul_apply, spinColorMat, Fintype.sum_prod_type]
  by_cases hab : a = b
  · subst hab; simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun γ _ => ?_; rw [Finset.sum_eq_single a]; · simp
    · intro c _ hca; simp [Ne.symm hca]
    · intro hm; exact absurd (Finset.mem_univ a) hm
  · simp only [hab, ↓reduceIte]
    exact Finset.sum_eq_zero fun γ _ => Finset.sum_eq_zero fun c _ => by
      by_cases hca : a = c
      · subst hca; simp [hab]
      · simp [hca]
theorem spinColorMat_one (N : ℕ) : spinColorMat (1 : Matrix (Fin 4) (Fin 4) ℂ) N = 1 := by
  ext ⟨α, a⟩ ⟨β, b⟩; simp only [spinColorMat, Matrix.one_apply, Prod.mk.injEq]
  by_cases hab : a = b <;> by_cases hαβ : α = β <;> simp [hab, hαβ]
theorem spinColorMat_conjTranspose (Γ : Matrix (Fin 4) (Fin 4) ℂ) (N : ℕ) :
    (spinColorMat Γ N)ᴴ = spinColorMat Γᴴ N := by
  ext ⟨α, a⟩ ⟨β, b⟩; simp only [Matrix.conjTranspose_apply, spinColorMat]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab, Ne.symm hab]

/-- `γ₅`-Hermiticity of the inverse Wilson Dirac operator `Γ₅ D_W⁻¹ Γ₅ = (D_W⁻¹)ᴴ`. -/
theorem wilsonDirac_inv_gamma5_hermitian {N : ℕ} {L : Fin 4 → ℕ}
    (U : SUNConfig4D N L) {κ : ℝ} (hκ : |κ| < 1 / 8) :
    gamma5Op L N * (wilsonDirac U κ)⁻¹ * gamma5Op L N = ((wilsonDirac U κ)⁻¹)ᴴ := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (wilsonDirac_isUnit_of_abs_lt U hκ)
  have hmul : (gamma5Op L N * (wilsonDirac U κ)⁻¹ * gamma5Op L N) * (wilsonDirac U κ)ᴴ = 1 := by
    rw [← wilsonDirac_gamma5_hermitian]
    calc _ = gamma5Op L N * (wilsonDirac U κ)⁻¹ * (gamma5Op L N * gamma5Op L N) * wilsonDirac U κ * gamma5Op L N := by simp [Matrix.mul_assoc]
      _ = gamma5Op L N * ((wilsonDirac U κ)⁻¹ * wilsonDirac U κ) * gamma5Op L N := by rw [gamma5Op_sq, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.mul_one, gamma5Op_sq]
  have hHmul : (wilsonDirac U κ)ᴴ * ((wilsonDirac U κ)⁻¹)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Matrix.nonsing_inv_mul _ hu, Matrix.conjTranspose_one]
  calc gamma5Op L N * (wilsonDirac U κ)⁻¹ * gamma5Op L N
      = (gamma5Op L N * (wilsonDirac U κ)⁻¹ * gamma5Op L N) * ((wilsonDirac U κ)ᴴ * ((wilsonDirac U κ)⁻¹)ᴴ) := by rw [hHmul, Matrix.mul_one]
    _ = ((gamma5Op L N * (wilsonDirac U κ)⁻¹ * gamma5Op L N) * (wilsonDirac U κ)ᴴ) * ((wilsonDirac U κ)⁻¹)ᴴ := by rw [← Matrix.mul_assoc]
    _ = ((wilsonDirac U κ)⁻¹)ᴴ := by rw [hmul, Matrix.one_mul]

/-- Exact site-block `γ₅`-Hermiticity `S_U(y, x) = (γ₅ ⊗ I_N) S_U(x, y)ᴴ (γ₅ ⊗ I_N)`. -/
theorem quarkPropBlock_gamma5_hermitian {N : ℕ} {L : Fin 4 → ℕ}
    (U : SUNConfig4D N L) {κ : ℝ} (hκ : |κ| < 1 / 8) (x y : Site4D L) :
    quarkPropBlock U κ y x = spinColorMat γ5E N * (quarkPropBlock U κ x y)ᴴ * spinColorMat γ5E N := by
  have hsym : (wilsonDirac U κ)⁻¹ = gamma5Op L N * ((wilsonDirac U κ)⁻¹)ᴴ * gamma5Op L N := by
    rw [← wilsonDirac_inv_gamma5_hermitian U hκ]
    calc (wilsonDirac U κ)⁻¹ = (gamma5Op L N * gamma5Op L N) * (wilsonDirac U κ)⁻¹ * (gamma5Op L N * gamma5Op L N) := by
          rw [gamma5Op_sq, Matrix.one_mul, Matrix.mul_one]
      _ = gamma5Op L N * (gamma5Op L N * (wilsonDirac U κ)⁻¹ * gamma5Op L N) * gamma5Op L N := by simp [Matrix.mul_assoc]
  ext ⟨α, a⟩ ⟨β, b⟩; change (wilsonDirac U κ)⁻¹ (y, α, a) (x, β, b) = _; rw [hsym, gamma5Op_conj_apply]
  simp only [Matrix.mul_apply, spinColorMat, quarkPropBlock, siteBlock, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun δ _ => ?_; rw [Finset.sum_eq_single b]
  · simp only [↓reduceIte, Finset.sum_mul]; refine Finset.sum_congr rfl fun γ _ => ?_; rw [Finset.sum_eq_single a]; · simp
    · intro c _ hca; simp [Ne.symm hca]
    · intro hm; exact absurd (Finset.mem_univ a) hm
  · intro c _ hcb; simp [hcb]
  · intro hm; exact absurd (Finset.mem_univ b) hm

/-- Connected meson two-point correlator `C_{Γ₁, Γ₂}(U; x, y) = Tr((Γ₁ ⊗ I) S_U(x, y) (Γ₂ ⊗ I) S_U(y, x))`. -/
def mesonCorrelator (Γ₁ Γ₂ : Matrix (Fin 4) (Fin 4) ℂ) {N : ℕ} {L : Fin 4 → ℕ}
    (U : SUNConfig4D N L) (κ : ℝ) (x y : Site4D L) : ℂ :=
  (spinColorMat Γ₁ N * quarkPropBlock U κ x y * spinColorMat Γ₂ N * quarkPropBlock U κ y x).trace
def pionCorrelator {N : ℕ} {L : Fin 4 → ℕ} (U : SUNConfig4D N L) (κ : ℝ) (x y : Site4D L) : ℂ :=
  mesonCorrelator γ5E γ5E U κ x y
def vectorCorrelator (μ : Fin 4) {N : ℕ} {L : Fin 4 → ℕ} (U : SUNConfig4D N L) (κ : ℝ) (x y : Site4D L) : ℂ :=
  mesonCorrelator (γE μ) (γE μ) U κ x y

/-- **Exact Pointwise Pion Positivity Identity:** `C_π(U; x, y) = ‖S_U(x, y)‖_F² ≥ 0`. -/
theorem pionCorrelator_eq_frobNormSq {N : ℕ} {L : Fin 4 → ℕ}
    (U : SUNConfig4D N L) {κ : ℝ} (hκ : |κ| < 1 / 8) (x y : Site4D L) :
    pionCorrelator U κ x y = ((frobNormSq (quarkPropBlock U κ x y) : ℝ) : ℂ) := by
  unfold pionCorrelator mesonCorrelator; rw [quarkPropBlock_gamma5_hermitian U hκ x y]
  have hG2 : spinColorMat γ5E N * spinColorMat γ5E N = 1 := by rw [spinColorMat_mul, γ5E_sq, spinColorMat_one]
  have htr : (spinColorMat γ5E N * quarkPropBlock U κ x y * spinColorMat γ5E N *
      (spinColorMat γ5E N * (quarkPropBlock U κ x y)ᴴ * spinColorMat γ5E N)).trace =
      (quarkPropBlock U κ x y * (quarkPropBlock U κ x y)ᴴ).trace := by
    calc _ = (spinColorMat γ5E N * (quarkPropBlock U κ x y * (spinColorMat γ5E N * spinColorMat γ5E N) *
            (quarkPropBlock U κ x y)ᴴ) * spinColorMat γ5E N).trace := by simp [Matrix.mul_assoc]
      _ = (spinColorMat γ5E N * spinColorMat γ5E N * (quarkPropBlock U κ x y * (quarkPropBlock U κ x y)ᴴ)).trace := by
          rw [hG2, Matrix.mul_one, Matrix.trace_mul_cycle, Matrix.mul_assoc, ← Matrix.mul_assoc, hG2]
      _ = _ := by rw [hG2, Matrix.one_mul]
  rw [htr, Matrix.trace, frobNormSq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]

theorem pionCorrelator_re_eq_frobNormSq {N : ℕ} {L : Fin 4 → ℕ}
    (U : SUNConfig4D N L) {κ : ℝ} (hκ : |κ| < 1 / 8) (x y : Site4D L) :
    (pionCorrelator U κ x y).re = frobNormSq (quarkPropBlock U κ x y) := by
  rw [pionCorrelator_eq_frobNormSq U hκ x y, Complex.ofReal_re]

private lemma norm_trace_mul_sq_le {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    ‖(A * B).trace‖ ^ 2 ≤ frobNormSq A * frobNormSq B := by
  rw [show (A * B).trace = ∑ p : ι × ι, A p.1 p.2 * B p.2 p.1 by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]]
  have hnorm : ‖∑ p : ι × ι, A p.1 p.2 * B p.2 p.1‖ ≤ ∑ p : ι × ι, ‖A p.1 p.2‖ * ‖B p.2 p.1‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ => norm_mul _ _)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι)) (fun p => ‖A p.1 p.2‖) (fun p => ‖B p.2 p.1‖)
  rw [show (∑ p : ι × ι, ‖A p.1 p.2‖ ^ 2) = frobNormSq A from by rw [frobNormSq, Fintype.sum_prod_type],
    show (∑ p : ι × ι, ‖B p.2 p.1‖ ^ 2) = frobNormSq B from by rw [frobNormSq, Fintype.sum_prod_type, Finset.sum_comm]] at hcs
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hcs

private lemma frobNormSq_mul_unitary_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W M : Matrix ι ι ℂ} (hW : Wᴴ * W = 1) : frobNormSq (W * M) = frobNormSq M := by
  have htr : ∀ X : Matrix ι ι ℂ, ((frobNormSq X : ℝ) : ℂ) = (Xᴴ * X).trace := fun X => by
    rw [frobNormSq, Finset.sum_comm, Complex.ofReal_sum, Matrix.trace]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  exact Complex.ofReal_injective <| by
    rw [htr, htr, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ W M, hW, Matrix.one_mul]

private lemma frobNormSq_mul_unitary_right {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W M : Matrix ι ι ℂ} (hW : W * Wᴴ = 1) : frobNormSq (M * W) = frobNormSq M := by
  have htr : ∀ X : Matrix ι ι ℂ, ((frobNormSq X : ℝ) : ℂ) = (X * Xᴴ).trace := fun X => by
    rw [frobNormSq, Complex.ofReal_sum, Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  exact Complex.ofReal_injective <| by
    rw [htr, htr, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc W Wᴴ, hW, Matrix.one_mul]

/-- **Weingarten (1983) Pointwise QCD Meson Inequality:**
For any unitary spin bilinears `Γ₁, Γ₂` (`Γ₁ᴴ Γ₁ = 1`, `Γ₂ᴴ Γ₂ = 1`),
`‖C_{Γ₁, Γ₂}(U; x, y)‖ ≤ C_π(U; x, y)` pointwise for every gauge field `U`. -/
theorem norm_mesonCorrelator_le_pion {N : ℕ} {L : Fin 4 → ℕ}
    {Γ₁ Γ₂ : Matrix (Fin 4) (Fin 4) ℂ} (hΓ₁ : Γ₁ᴴ * Γ₁ = 1) (hΓ₂ : Γ₂ᴴ * Γ₂ = 1)
    (U : SUNConfig4D N L) {κ : ℝ} (hκ : |κ| < 1 / 8) (x y : Site4D L) :
    ‖mesonCorrelator Γ₁ Γ₂ U κ x y‖ ≤ (pionCorrelator U κ x y).re := by
  set A := spinColorMat Γ₁ N * quarkPropBlock U κ x y
  set B := spinColorMat Γ₂ N * quarkPropBlock U κ y x
  have htr : mesonCorrelator Γ₁ Γ₂ U κ x y = (A * B).trace := by simp [mesonCorrelator, A, B, Matrix.mul_assoc]
  have hcs := norm_trace_mul_sq_le A B
  have hFA : frobNormSq A = frobNormSq (quarkPropBlock U κ x y) :=
    frobNormSq_mul_unitary_left (by rw [spinColorMat_conjTranspose, spinColorMat_mul, hΓ₁, spinColorMat_one])
  have hFB : frobNormSq B = frobNormSq (quarkPropBlock U κ x y) := by
    rw [frobNormSq_mul_unitary_left (by rw [spinColorMat_conjTranspose, spinColorMat_mul, hΓ₂, spinColorMat_one]),
      quarkPropBlock_gamma5_hermitian U hκ x y,
      frobNormSq_mul_unitary_right (by rw [spinColorMat_conjTranspose, γ5E_conjTranspose, spinColorMat_mul, γ5E_sq, spinColorMat_one]),
      frobNormSq_mul_unitary_left (by rw [spinColorMat_conjTranspose, γ5E_conjTranspose, spinColorMat_mul, γ5E_sq, spinColorMat_one]),
      frobNormSq, frobNormSq, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp [Matrix.conjTranspose_apply]
  rw [htr, pionCorrelator_re_eq_frobNormSq U hκ x y]; rw [hFA, hFB] at hcs
  nlinarith [norm_nonneg (A * B).trace, frobNormSq_nonneg (quarkPropBlock U κ x y)]

private lemma spinColorMat_comm_colorSpinMat {N : ℕ} (Γ : Matrix (Fin 4) (Fin 4) ℂ) (g : CompactSU N) :
    spinColorMat Γ N * colorSpinMat g = colorSpinMat g * spinColorMat Γ N := by
  ext ⟨α, a⟩ ⟨β, b⟩; simp only [Matrix.mul_apply, spinColorMat, colorSpinMat, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single β]
  · trans Γ α β * g.1 a b
    · rw [Finset.sum_eq_single a]; · simp
      · intro c _ hc; simp [Ne.symm hc]
      · intro hm; exact absurd (Finset.mem_univ a) hm
    · symm; rw [Finset.sum_eq_single α]
      · rw [Finset.sum_eq_single b]; · simp [mul_comm]
        · intro c _ hc; simp [hc]
        · intro hm; exact absurd (Finset.mem_univ b) hm
      · intro γ _ hγ; simp [Ne.symm hγ]
      · intro hm; exact absurd (Finset.mem_univ α) hm
  · intro γ _ hγ; simp [hγ]
  · intro hm; exact absurd (Finset.mem_univ β) hm

private lemma colorSpinMat_conjTranspose_mul {N : ℕ} (g : CompactSU N) :
    (colorSpinMat g)ᴴ * colorSpinMat g = 1 := by
  ext ⟨α, a⟩ ⟨β, b⟩; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, colorSpinMat, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single α]
  · by_cases hαβ : α = β
    · subst hαβ; simp only [↓reduceIte, Matrix.one_apply, Prod.mk.injEq, true_and]
      simpa [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using congrFun (congrFun g.2.1.1 a) b
    · simp [hαβ]
  · intro γ _ hγ; simp [hγ]
  · intro hm; exact absurd (Finset.mem_univ α) hm

/-- Exact local `SU(N)` gauge invariance of every connected meson correlator `C_{Γ₁, Γ₂}(U; x, y)`. -/
theorem mesonCorrelator_gauge_invariant (Γ₁ Γ₂ : Matrix (Fin 4) (Fin 4) ℂ)
    {N : ℕ} {L : Fin 4 → ℕ} (g : Site4D L → CompactSU N) (U : SUNConfig4D N L)
    {κ : ℝ} (hκ : |κ| < 1 / 8) (x y : Site4D L) :
    mesonCorrelator Γ₁ Γ₂ (suNGaugeAct4D g U) κ x y = mesonCorrelator Γ₁ Γ₂ U κ x y := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp (wilsonDirac_isUnit_of_abs_lt U hκ)
  have hinv_cov : (wilsonDirac (suNGaugeAct4D g U) κ)⁻¹ = gaugeOp g * (wilsonDirac U κ)⁻¹ * (gaugeOp g)ᴴ := by
    have hmul : (gaugeOp g * (wilsonDirac U κ)⁻¹ * (gaugeOp g)ᴴ) * wilsonDirac (suNGaugeAct4D g U) κ = 1 := by
      rw [wilsonDirac_gauge_covariant]
      calc _ = gaugeOp g * (wilsonDirac U κ)⁻¹ * ((gaugeOp g)ᴴ * gaugeOp g) * wilsonDirac U κ * (gaugeOp g)ᴴ := by simp [Matrix.mul_assoc]
        _ = gaugeOp g * ((wilsonDirac U κ)⁻¹ * wilsonDirac U κ) * (gaugeOp g)ᴴ := by rw [gaugeOp_conjTranspose_mul, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = 1 := by rw [Matrix.nonsing_inv_mul _ hu, Matrix.mul_one, gaugeOp_mul_conjTranspose]
    have hug := (Matrix.isUnit_iff_isUnit_det _).mp (wilsonDirac_isUnit_of_abs_lt (suNGaugeAct4D g U) hκ)
    calc (wilsonDirac (suNGaugeAct4D g U) κ)⁻¹
        = ((gaugeOp g * (wilsonDirac U κ)⁻¹ * (gaugeOp g)ᴴ) * wilsonDirac (suNGaugeAct4D g U) κ) * (wilsonDirac (suNGaugeAct4D g U) κ)⁻¹ := by rw [hmul, Matrix.one_mul]
      _ = gaugeOp g * (wilsonDirac U κ)⁻¹ * (gaugeOp g)ᴴ := by rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hug, Matrix.mul_one]
  have hGblock : ∀ z w, quarkPropBlock (suNGaugeAct4D g U) κ z w = colorSpinMat (g z) * quarkPropBlock U κ z w * (colorSpinMat (g w))ᴴ := fun z w => by
    ext ⟨α, a⟩ ⟨β, b⟩; change (wilsonDirac (suNGaugeAct4D g U) κ)⁻¹ (z, α, a) (w, β, b) = _
    rw [hinv_cov, gaugeOp_conj_apply]; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, colorSpinMat, quarkPropBlock, siteBlock, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single β]
    · simp only [↓reduceIte]
      trans ∑ d : Fin N, (∑ c : Fin N, (g z).1 a c * (wilsonDirac U κ)⁻¹ (z, α, c) (w, β, d)) * star ((g w).1 b d)
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => by rw [Finset.sum_mul]
      · refine Finset.sum_congr rfl fun d _ => ?_; congr 1
        rw [Finset.sum_eq_single α]
        · simp
        · intro γ _ hγ; simp [Ne.symm hγ]
        · intro hm; exact absurd (Finset.mem_univ α) hm
    · intro γ _ hγ; simp [Ne.symm hγ]
    · intro hm; exact absurd (Finset.mem_univ β) hm
  unfold mesonCorrelator; rw [hGblock x y, hGblock y x]
  calc (spinColorMat Γ₁ N * (colorSpinMat (g x) * quarkPropBlock U κ x y * (colorSpinMat (g y))ᴴ) *
          spinColorMat Γ₂ N * (colorSpinMat (g y) * quarkPropBlock U κ y x * (colorSpinMat (g x))ᴴ)).trace
      = (colorSpinMat (g x) * (spinColorMat Γ₁ N * quarkPropBlock U κ x y * ((colorSpinMat (g y))ᴴ * colorSpinMat (g y)) *
          spinColorMat Γ₂ N * quarkPropBlock U κ y x) * (colorSpinMat (g x))ᴴ).trace := by
        congr 1; calc _ = (spinColorMat Γ₁ N * colorSpinMat (g x)) * quarkPropBlock U κ x y * (colorSpinMat (g y))ᴴ *
                (spinColorMat Γ₂ N * colorSpinMat (g y)) * quarkPropBlock U κ y x * (colorSpinMat (g x))ᴴ := by simp [Matrix.mul_assoc]
          _ = (colorSpinMat (g x) * spinColorMat Γ₁ N) * quarkPropBlock U κ x y * (colorSpinMat (g y))ᴴ *
                (colorSpinMat (g y) * spinColorMat Γ₂ N) * quarkPropBlock U κ y x * (colorSpinMat (g x))ᴴ := by
                rw [spinColorMat_comm_colorSpinMat Γ₁ (g x), spinColorMat_comm_colorSpinMat Γ₂ (g y)]
          _ = _ := by simp [Matrix.mul_assoc]
    _ = (((colorSpinMat (g x))ᴴ * colorSpinMat (g x)) * (spinColorMat Γ₁ N * quarkPropBlock U κ x y * spinColorMat Γ₂ N * quarkPropBlock U κ y x)).trace := by
        rw [colorSpinMat_conjTranspose_mul (g y), Matrix.mul_one, Matrix.trace_mul_cycle, ← Matrix.mul_assoc]
    _ = _ := by rw [colorSpinMat_conjTranspose_mul (g x), Matrix.one_mul]

/-! ### 4. Dynamical `N_f = 2m` Wilson Lattice QCD Measure & Meson Exponential Decay -/

/-- Dynamical `N_f = 2 * NfPairs` Wilson Lattice QCD Boltzmann weight:
`w_{QCD}(U) = exp(β S_Wilson(U)) * ((det D_W(U, κ)).re ^ 2) ^ NfPairs`. -/
def qcdBoltzmannWeight (N : ℕ) {L : Fin 4 → ℕ} (β κ : ℝ) (NfPairs : ℕ) (U : SUNConfig4D N L) : ℝ :=
  wilsonBoltzmannSUN_4D N β U * ((wilsonDirac U κ).det.re ^ 2) ^ NfPairs
def qcdPartitionFn (N : ℕ) (L : Fin 4 → ℕ) (β κ : ℝ) (NfPairs : ℕ) : ℝ :=
  ∫ U, qcdBoltzmannWeight N β κ NfPairs U ∂(suNConfigMeasure4D N L)
def qcdExpect (N : ℕ) {L : Fin 4 → ℕ} (β κ : ℝ) (NfPairs : ℕ) (F : SUNConfig4D N L → ℝ) : ℝ :=
  (∫ U, qcdBoltzmannWeight N β κ NfPairs U * F U ∂(suNConfigMeasure4D N L)) / qcdPartitionFn N L β κ NfPairs

theorem continuous_wilsonDirac_entry {N : ℕ} {L : Fin 4 → ℕ} (κ : ℝ) (i j : FermionIdx L N) :
    Continuous (fun U : SUNConfig4D N L => wilsonDirac U κ i j) := by
  rcases i with ⟨x, α, a⟩; rcases j with ⟨y, β, b⟩
  simp only [wilsonDirac, wilsonHopping, Matrix.sub_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  refine continuous_const.sub (continuous_const.mul (continuous_finsetSum _ fun μ _ => ?_))
  simp only [wilsonHoppingDir]; refine Continuous.add ?_ ?_ <;> split_ifs
  · exact continuous_const.mul ((continuous_suN_entry N a b).comp (continuous_apply _))
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const.mul (Complex.continuous_conj.comp ((continuous_suN_entry N b a).comp (continuous_apply _)))
  · exact continuous_const
  · exact continuous_const
theorem continuous_wilsonDirac_det {N : ℕ} {L : Fin 4 → ℕ} (κ : ℝ) :
    Continuous (fun U : SUNConfig4D N L => (wilsonDirac U κ).det) := by
  simp_rw [Matrix.det_apply]
  exact continuous_finsetSum _ fun σ _ => continuous_const.smul (continuous_finsetProd _ fun i _ => continuous_wilsonDirac_entry κ (σ i) i)
theorem continuous_qcdBoltzmannWeight (N : ℕ) {L : Fin 4 → ℕ} (β κ : ℝ) (NfPairs : ℕ) :
    Continuous (qcdBoltzmannWeight (L := L) N β κ NfPairs) :=
  (wilsonBoltzmannSUN_4D_continuous N β).mul (((Complex.continuous_re.comp (continuous_wilsonDirac_det κ)).pow 2).pow NfPairs)
theorem qcdBoltzmannWeight_pos (N : ℕ) {L : Fin 4 → ℕ} (β : ℝ) {κ : ℝ} (hκ : |κ| < 1 / 8)
    (NfPairs : ℕ) (U : SUNConfig4D N L) : 0 < qcdBoltzmannWeight N β κ NfPairs U :=
  mul_pos (wilsonBoltzmannSUN_4D_pos N β U) (pow_pos (wilsonDirac_two_flavor_det_pos U hκ) NfPairs)
theorem qcdBoltzmannWeight_gauge_invariant (N : ℕ) {L : Fin 4 → ℕ} (β κ : ℝ) (NfPairs : ℕ)
    (g : Site4D L → CompactSU N) (U : SUNConfig4D N L) :
    qcdBoltzmannWeight N β κ NfPairs (suNGaugeAct4D g U) = qcdBoltzmannWeight N β κ NfPairs U := by
  simp only [qcdBoltzmannWeight, wilsonBoltzmannSUN_4D_gauge_invariant, wilsonDirac_det_gauge_invariant]
/-- Strict positivity of the dynamical Wilson Lattice QCD partition function `Z_{QCD} > 0`. -/
theorem qcdPartitionFn_pos (N : ℕ) (L : Fin 4 → ℕ) (β : ℝ) {κ : ℝ} (hκ : |κ| < 1 / 8)
    (NfPairs : ℕ) : 0 < qcdPartitionFn N L β κ NfPairs := by
  obtain ⟨U₀, _, hmin⟩ := isCompact_univ.exists_isMinOn ⟨fun _ => 1, Set.mem_univ _⟩ (continuous_qcdBoltzmannWeight N β κ NfPairs).continuousOn
  refine lt_of_lt_of_le (qcdBoltzmannWeight_pos N β hκ NfPairs U₀) ?_
  calc qcdBoltzmannWeight N β κ NfPairs U₀ = ∫ _U : SUNConfig4D N L, qcdBoltzmannWeight N β κ NfPairs U₀ ∂(suNConfigMeasure4D N L) := by simp
    _ ≤ qcdPartitionFn N L β κ NfPairs :=
        integral_mono (integrable_const _) (integrable_of_continuous_compact (continuous_qcdBoltzmannWeight N β κ NfPairs)) fun U => hmin (Set.mem_univ U)
theorem continuous_quarkPropBlock_entry {N : ℕ} {L : Fin 4 → ℕ} {κ : ℝ} (hκ : |κ| < 1 / 8)
    (x y : Site4D L) (p q : SpinColorIdx N) : Continuous (fun U : SUNConfig4D N L => quarkPropBlock U κ x y p q) := by
  have hinv_eq : ∀ U : SUNConfig4D N L, quarkPropBlock U κ x y p q =
      (wilsonDirac U κ).det⁻¹ * (wilsonDirac U κ).adjugate (x, p.1, p.2) (y, q.1, q.2) := fun U => by
    change (wilsonDirac U κ)⁻¹ (x, p.1, p.2) (y, q.1, q.2) = _; rw [Matrix.inv_def]; simp [Matrix.smul_apply]
  simp_rw [hinv_eq]; refine Continuous.mul ((continuous_wilsonDirac_det κ).inv₀ fun U =>
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (wilsonDirac_isUnit_of_abs_lt U hκ))) ?_
  simp_rw [Matrix.adjugate_apply, Matrix.det_apply]
  exact continuous_finsetSum _ fun σ _ => continuous_const.smul (continuous_finsetProd _ fun k _ => by
    by_cases hk : σ k = (y, q.1, q.2)
    · simp [Matrix.updateRow_apply, hk]; exact continuous_const
    · simp [Matrix.updateRow_apply, hk]; exact continuous_wilsonDirac_entry κ (σ k) k)
theorem continuous_mesonCorrelator (Γ₁ Γ₂ : Matrix (Fin 4) (Fin 4) ℂ)
    {N : ℕ} {L : Fin 4 → ℕ} {κ : ℝ} (hκ : |κ| < 1 / 8) (x y : Site4D L) :
    Continuous (fun U : SUNConfig4D N L => mesonCorrelator Γ₁ Γ₂ U κ x y) := by
  simp only [mesonCorrelator, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    Continuous.mul (continuous_finsetSum _ fun c _ => Continuous.mul (continuous_finsetSum _ fun d _ =>
      continuous_const.mul (continuous_quarkPropBlock_entry hκ x y d c)) continuous_const) (continuous_quarkPropBlock_entry hκ y x b a)
theorem qcdExpect_le_of_le (N : ℕ) {L : Fin 4 → ℕ} (β : ℝ) {κ : ℝ} (hκ : |κ| < 1 / 8)
    (NfPairs : ℕ) {F : SUNConfig4D N L → ℝ} (hF : Continuous F) {C : ℝ} (hbound : ∀ U, F U ≤ C) :
    qcdExpect N β κ NfPairs F ≤ C := by
  unfold qcdExpect; rw [div_le_iff₀ (qcdPartitionFn_pos N L β hκ NfPairs)]
  calc ∫ U, qcdBoltzmannWeight N β κ NfPairs U * F U ∂(suNConfigMeasure4D N L)
      ≤ ∫ U, qcdBoltzmannWeight N β κ NfPairs U * C ∂(suNConfigMeasure4D N L) :=
        integral_mono (integrable_of_continuous_compact ((continuous_qcdBoltzmannWeight N β κ NfPairs).mul hF))
          (integrable_of_continuous_compact ((continuous_qcdBoltzmannWeight N β κ NfPairs).mul continuous_const))
          fun U => mul_le_mul_of_nonneg_left (hbound U) (qcdBoltzmannWeight_pos N β hκ NfPairs U).le
    _ = C * qcdPartitionFn N L β κ NfPairs := by rw [integral_mul_const, mul_comm]; rfl
theorem qcdExpect_ge_of_ge (N : ℕ) {L : Fin 4 → ℕ} (β : ℝ) {κ : ℝ} (hκ : |κ| < 1 / 8)
    (NfPairs : ℕ) {F : SUNConfig4D N L → ℝ} (hF : Continuous F) {c : ℝ} (hbound : ∀ U, c ≤ F U) :
    c ≤ qcdExpect N β κ NfPairs F := by
  have h := qcdExpect_le_of_le N β hκ NfPairs (F := fun U => -F U) hF.neg (C := -c) fun U => by linarith [hbound U]
  have hneg : qcdExpect N β κ NfPairs (fun U => -F U) = -qcdExpect N β κ NfPairs F := by
    unfold qcdExpect; simp_rw [mul_neg, integral_neg, neg_div]
  linarith

/-- **Dynamical 4D Wilson Lattice QCD Meson Exponential Decay & Mass Gap (`0 < κ < 1/8`):**
Uniformly in `N : ℕ` (including `SU(3)`), volume `L`, gauge coupling `β : ℝ`, and `NfPairs : ℕ`:
1. `0 < -2 * Real.log (8 * κ)` (strictly positive meson mass gap);
2. `0 ≤ ⟨C_π(x, y)⟩_{QCD} ≤ (4N / (1 - 8κ)²) * (8κ)^{2 t} = (4N / (1 - 8κ)²) * exp(-mGap * t)`;
3. Every unitary meson channel (`Γ₁ᴴ Γ₁ = Γ₂ᴴ Γ₂ = 1`, including vector `ρ`) satisfies
   `|⟨Re C_{Γ₁, Γ₂}(x, y)⟩_{QCD}| ≤ (4N / (1 - 8κ)²) * (8κ)^{2 t}`. -/
theorem qcd_meson_correlator_exponential_decay (N : ℕ) (L : Fin 4 → ℕ) (β : ℝ)
    {κ : ℝ} (hκ_pos : 0 < κ) (hκ_lt : κ < 1 / 8) (NfPairs : ℕ) (x y : Site4D L) :
    let mGap : ℝ := -2 * Real.log (8 * κ)
    0 < mGap ∧
    0 ≤ qcdExpect N β κ NfPairs (fun U => (pionCorrelator U κ x y).re) ∧
    qcdExpect N β κ NfPairs (fun U => (pionCorrelator U κ x y).re) ≤
      (4 * (N : ℝ) / (1 - 8 * κ) ^ 2) * (8 * κ) ^ (2 * timeDist x y) ∧
    (4 * (N : ℝ) / (1 - 8 * κ) ^ 2) * (8 * κ) ^ (2 * timeDist x y) =
      (4 * (N : ℝ) / (1 - 8 * κ) ^ 2) * Real.exp (-mGap * (timeDist x y : ℝ)) ∧
    ∀ {Γ₁ Γ₂ : Matrix (Fin 4) (Fin 4) ℂ}, Γ₁ᴴ * Γ₁ = 1 → Γ₂ᴴ * Γ₂ = 1 →
      |qcdExpect N β κ NfPairs (fun U => (mesonCorrelator Γ₁ Γ₂ U κ x y).re)| ≤
        (4 * (N : ℝ) / (1 - 8 * κ) ^ 2) * (8 * κ) ^ (2 * timeDist x y) := by
  have hκ_abs : |κ| < 1 / 8 := by rwa [abs_of_pos hκ_pos]
  have h8κ_pos : 0 < 8 * κ := by linarith
  have h8κ_lt : 8 * κ < 1 := by linarith
  have hgap : 0 < -2 * Real.log (8 * κ) := by linarith [Real.log_neg h8κ_pos h8κ_lt]
  have hexp : (8 * κ) ^ (2 * timeDist x y) = Real.exp (-(-2 * Real.log (8 * κ)) * (timeDist x y : ℝ)) := by
    rw [← Real.exp_log (pow_pos h8κ_pos _), Real.log_pow]; congr 1; push_cast; ring
  have hpion_le : ∀ U : SUNConfig4D N L, (pionCorrelator U κ x y).re ≤ (4 * (N : ℝ) / (1 - 8 * κ) ^ 2) * (8 * κ) ^ (2 * timeDist x y) := fun U => by
    rw [pionCorrelator_re_eq_frobNormSq U hκ_abs x y]
    have h1 := quarkPropBlock_frobNormSq_le U hκ_abs x y; rw [abs_of_pos hκ_pos] at h1
    exact h1.trans <| mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h8κ_pos.le h8κ_lt.le (Nat.mul_le_mul_left 2 (timeDist_le_dist1 x y))) (by positivity)
  have hpion_cont : Continuous (fun U : SUNConfig4D N L => (pionCorrelator U κ x y).re) := Complex.continuous_re.comp (continuous_mesonCorrelator γ5E γ5E hκ_abs x y)
  refine ⟨hgap, qcdExpect_ge_of_ge N β hκ_abs NfPairs hpion_cont fun U => by rw [pionCorrelator_re_eq_frobNormSq U hκ_abs x y]; exact frobNormSq_nonneg _,
    qcdExpect_le_of_le N β hκ_abs NfPairs hpion_cont hpion_le, by rw [hexp], fun {Γ₁ Γ₂} hΓ₁ hΓ₂ => ?_⟩
  have hcont : Continuous (fun U : SUNConfig4D N L => (mesonCorrelator Γ₁ Γ₂ U κ x y).re) := Complex.continuous_re.comp (continuous_mesonCorrelator Γ₁ Γ₂ hκ_abs x y)
  have hpt : ∀ U, |(mesonCorrelator Γ₁ Γ₂ U κ x y).re| ≤ (4 * (N : ℝ) / (1 - 8 * κ) ^ 2) * (8 * κ) ^ (2 * timeDist x y) := fun U =>
    (Complex.abs_re_le_norm _).trans ((norm_mesonCorrelator_le_pion hΓ₁ hΓ₂ U hκ_abs x y).trans (hpion_le U))
  exact abs_le.mpr ⟨qcdExpect_ge_of_ge N β hκ_abs NfPairs hcont fun U => (abs_le.mp (hpt U)).1,
    qcdExpect_le_of_le N β hκ_abs NfPairs hcont fun U => (abs_le.mp (hpt U)).2⟩

end
end EverythingIsALie.LatticeGauge.WilsonFermions4D
