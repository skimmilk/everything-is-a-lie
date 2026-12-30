/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap.OSSpatialUnitaries

/-!
# Prefactor-Free OS Spectral Mass-Gap, Double Vacuum Uniqueness & Clustering Engine

Derives the prefactor-free spectral mass gap (`‖T_k v‖ ≤ e^{-m k} ‖v‖` on ALL of `Ω⊥`),
Euclidean step-energy lower bound (`m ≤ osStepEnergy v`), complete eigenvalue dichotomy, double
vacuum uniqueness (`T_1 v = v ↔ v ∈ Submodule.span ℂ {Ω}` and
`(∀ a, U_a v = v) ↔ v ∈ Submodule.span ℂ {Ω}`), and temporal & spatial cluster decomposition on
any OS Hilbert space `OSHilbertC D` from basis-level exponential connected decay:

1. **Iterated OS Cauchy–Schwarz Prefactor Elimination (`osEmbed_timeShift_subVac_norm_le`,
   `osTransferOp_gap_on_orth_vacuum_of_decay`):** Removes every observable-dependent prefactor to
   obtain a uniform exponential decay rate `m > 0` across the entire orthogonal complement `Ω⊥`.
2. **Hamiltonian Step-Energy Gap, Eigenvalue Dichotomy & Temporal Clustering:** Proves
   `m ≤ osStepEnergy v` on non-kernel orthogonal states, `T_1 v = v ↔ v ∈ span ℂ {Ω}`, and
   prefactor-free exponential temporal clustering `‖⟪u, T_k v⟫ - ⟪u, Ω⟫ ⟪Ω, v⟫‖ ≤ e^{-m k} ‖u‖ ‖v‖`.
3. **Spatial Clustering & Spatial Vacuum Uniqueness:** Extends basis-level spatial exponential
   decay by density and unitarity to `⟪u, U_a v⟫ → ⟪u, Ω⟫ ⟪Ω, v⟫` along `cocompact (Fin 3 → ℤ)`
   and `(∀ a, U_a v = v) ↔ v ∈ span ℂ {Ω}`.

Note on scope: vacuum uniqueness here denotes uniqueness of the `T_1`-invariant (and
`U_a`-invariant) vector up to scalar multiple inside the constructed OS Hilbert space, not
uniqueness of the infinite-volume Gibbs state.
-/

namespace SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap

open scoped Real BigOperators InnerProductSpace
open Filter _root_.Topology
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
open SymmetryPhysics.LatticeGauge.LatticeTimeEvolution

noncomputable section

section GapAndClustering

variable {ι : Type*} (D : OSKernelData ι)

lemma denseRange_osEmbed : DenseRange (osEmbed D) := by
  have hSurj : Function.Surjective (osPreEmbed D) := Submodule.Quotient.mk_surjective _
  have hEq : Set.range (osEmbed D) = Set.range ((↑) : OSPreHilbertC D → OSHilbertC D) := by
    ext x; simp only [Set.mem_range, osEmbed]
    constructor
    · rintro ⟨f, rfl⟩; exact ⟨osPreEmbed D f, rfl⟩
    · rintro ⟨u, rfl⟩; rcases hSurj u with ⟨f, rfl⟩; exact ⟨f, rfl⟩
  rw [DenseRange, hEq]
  exact UniformSpace.Completion.denseRange_coe

lemma pythagoras_osVacuum (v : OSHilbertC D) :
    ‖v‖ ^ 2 = ‖⟪osVacuum D, v⟫_ℂ‖ ^ 2 + ‖v - ⟪osVacuum D, v⟫_ℂ • osVacuum D‖ ^ 2 := by
  set Ω := osVacuum D; set c := ⟪Ω, v⟫_ℂ
  have hOrth : ⟪c • Ω, v - c • Ω⟫_ℂ = 0 := by
    rw [inner_smul_left, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, osVacuum_norm D]
    simp [c]
  have hPyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (c • Ω) (v - c • Ω) hOrth
  rw [add_sub_cancel, norm_smul, osVacuum_norm D, mul_one] at hPyth
  simpa [sq] using hPyth

lemma inner_osVacuum_osEmbed (f : ι →₀ ℂ) :
    ⟪osVacuum D, osEmbed D f⟫_ℂ = f.sum fun a x => x * (D.K D.zero a : ℂ) := by
  rw [osVacuum, osEmbed_inner]
  unfold osInner
  rw [Finsupp.sum_single_index (by simp)]
  exact Finsupp.sum_congr fun a _ => by simp

/-- Vacuum-subtracted observable `f - ⟪Ω, [f]⟫ · 1` in `ι →₀ ℂ`. -/
def osSubVac (f : ι →₀ ℂ) : ι →₀ ℂ :=
  f - ⟪osVacuum D, osEmbed D f⟫_ℂ • Finsupp.single D.zero 1

lemma osEmbed_osSubVac (f : ι →₀ ℂ) :
    osEmbed D (osSubVac D f) = osEmbed D f - ⟪osVacuum D, osEmbed D f⟫_ℂ • osVacuum D := by
  rw [osSubVac, map_sub, map_smul]; rfl

private lemma osInner_osSubVac_timeShift (t : ℕ) (f : ι →₀ ℂ) :
    osInner D (osSubVac D f) (osTimeShiftLin D t (osSubVac D f)) =
      ∑ a ∈ f.support, ∑ b ∈ f.support,
        starRingEnd ℂ (f a) * f b * ((D.K a (D.shift t b) - D.K D.zero a * D.K D.zero b : ℝ) : ℂ) := by
  set c := ⟪osVacuum D, osEmbed D f⟫_ℂ
  have hEq : osInner D (osSubVac D f) (osTimeShiftLin D t (osSubVac D f)) =
      osInner D f (osTimeShiftLin D t f) - starRingEnd ℂ c * c := by
    rw [← osEmbed_inner, ← osTransferOp_osEmbed, osEmbed_osSubVac, map_sub, map_smul,
      osTransferOp_vacuum, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_self_eq_norm_sq_to_K, osVacuum_norm D, ← osTransferOp_inner_left D t (osVacuum D),
      osTransferOp_vacuum, osTransferOp_osEmbed, osEmbed_inner]
    have h1 : ⟪osEmbed D f, osVacuum D⟫_ℂ = starRingEnd ℂ c := (inner_conj_symm _ _).symm
    rw [h1]; simp [c]; ring
  have hSum1 : osInner D f (osTimeShiftLin D t f) =
      ∑ a ∈ f.support, ∑ b ∈ f.support, starRingEnd ℂ (f a) * f b * (D.K a (D.shift t b) : ℂ) := by
    unfold osInner
    change f.sum (fun a x => (Finsupp.mapDomain (D.shift t) f).sum _) = _
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [mul_add, add_mul]),
      Finsupp.sum]
  have hSum2 : starRingEnd ℂ c * c =
      ∑ a ∈ f.support, ∑ b ∈ f.support,
        starRingEnd ℂ (f a) * f b * ((D.K D.zero a * D.K D.zero b : ℝ) : ℂ) := by
    have hc : c = ∑ b ∈ f.support, f b * (D.K D.zero b : ℂ) := inner_osVacuum_osEmbed D f
    have hconj : starRingEnd ℂ c = ∑ a ∈ f.support, starRingEnd ℂ (f a) * (D.K D.zero a : ℂ) := by
      rw [hc, map_sum]; exact Finset.sum_congr rfl fun a _ => by simp [Complex.conj_ofReal]
    rw [hconj, hc, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [Complex.ofReal_mul]; ring
  rw [hEq, hSum1, hSum2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Complex.ofReal_sub]; ring

private lemma osEmbed_timeShift_sq_le' (k : ℕ) (g : ι →₀ ℂ) :
    ‖osEmbed D (osTimeShiftLin D k g)‖ ^ 2 ≤
      ‖osEmbed D g‖ * ‖osEmbed D (osTimeShiftLin D (2 * k) g)‖ := by
  have hSym : osInner D (osTimeShiftLin D k g) (osTimeShiftLin D k g) =
      osInner D g (osTimeShiftLin D (2 * k) g) := by
    rw [osInner_timeShift_symm D k g (osTimeShiftLin D k g), ← osTimeShiftLin_add, two_mul]
  rw [osEmbed_norm_sq, hSym]
  exact (Complex.re_le_norm _).trans (by rw [← osEmbed_inner D]; exact norm_inner_le_norm _ _)

private lemma osEmbed_timeShift_pow_le' (k j : ℕ) (g : ι →₀ ℂ) :
    ‖osEmbed D (osTimeShiftLin D k g)‖ ^ (2 ^ j) ≤
      ‖osEmbed D g‖ ^ (2 ^ j - 1) * ‖osEmbed D (osTimeShiftLin D (k * 2 ^ j) g)‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hpow : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
    have hExp : 2 * (2 ^ j - 1) + 1 = 2 ^ (j + 1) - 1 := by omega
    have hSq := pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) ih 2
    have hStep := osEmbed_timeShift_sq_le' D (k * 2 ^ j) g
    rw [show 2 * (k * 2 ^ j) = k * 2 ^ (j + 1) by ring] at hStep
    calc ‖osEmbed D (osTimeShiftLin D k g)‖ ^ (2 ^ (j + 1))
        = (‖osEmbed D (osTimeShiftLin D k g)‖ ^ (2 ^ j)) ^ 2 := by rw [← pow_mul, pow_succ]
      _ ≤ (‖osEmbed D g‖ ^ (2 ^ j - 1) * ‖osEmbed D (osTimeShiftLin D (k * 2 ^ j) g)‖) ^ 2 := hSq
      _ = ‖osEmbed D g‖ ^ (2 * (2 ^ j - 1)) * ‖osEmbed D (osTimeShiftLin D (k * 2 ^ j) g)‖ ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm (2 ^ j - 1) 2]
      _ ≤ ‖osEmbed D g‖ ^ (2 * (2 ^ j - 1)) *
            (‖osEmbed D g‖ * ‖osEmbed D (osTimeShiftLin D (k * 2 ^ (j + 1)) g)‖) :=
          mul_le_mul_of_nonneg_left hStep (pow_nonneg (norm_nonneg _) _)
      _ = ‖osEmbed D g‖ ^ (2 ^ (j + 1) - 1) * ‖osEmbed D (osTimeShiftLin D (k * 2 ^ (j + 1)) g)‖ := by
          rw [← mul_assoc, ← pow_succ, hExp]

/-- **Prefactor-Free Contraction on Vacuum-Subtracted Basis Linear Combinations** via iterated
OS Cauchy–Schwarz. -/
theorem osEmbed_timeShift_subVac_norm_le {m : ℝ}
    (hDecay : ∀ a b : ι, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ,
      |D.K a (D.shift t b) - D.K D.zero a * D.K D.zero b| ≤ C * Real.exp (-m * (t : ℝ)))
    (k : ℕ) (f : ι →₀ ℂ) :
    ‖osEmbed D (osTimeShiftLin D k (osSubVac D f))‖ ≤
      Real.exp (-m * (k : ℝ)) * ‖osEmbed D (osSubVac D f)‖ := by
  set g := osSubVac D f
  set a0 := ‖osEmbed D g‖; set ak := ‖osEmbed D (osTimeShiftLin D k g)‖
  have ha0 : 0 ≤ a0 := norm_nonneg _
  by_cases h0 : a0 = 0
  · have hle : ak ^ 2 ≤ 0 := by simpa [a0, ak, h0] using osEmbed_timeShift_sq_le' D k g
    have hak0 : ak = 0 := by nlinarith [sq_nonneg ak]
    simp [hak0, h0]
  have ha0Pos : 0 < a0 := lt_of_le_of_ne ha0 (Ne.symm h0)
  by_contra hlt; push Not at hlt
  have hakPos : 0 < ak := lt_trans (mul_pos (Real.exp_pos _) ha0Pos) hlt
  choose Cfun hCnn hCdec using hDecay
  let K : ℝ := ∑ a ∈ f.support, ∑ b ∈ f.support, ‖f a‖ * ‖f b‖ * Cfun a b
  have hKnn : 0 ≤ K := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hCnn a b)
  have hExpSq : ∀ t : ℕ, ‖osEmbed D (osTimeShiftLin D t g)‖ ^ 2 ≤ K * Real.exp (-m * ((2 * t : ℕ) : ℝ)) := fun t => by
    have hSym : osInner D (osTimeShiftLin D t g) (osTimeShiftLin D t g) =
        osInner D g (osTimeShiftLin D (2 * t) g) := by
      rw [osInner_timeShift_symm D t g (osTimeShiftLin D t g), ← osTimeShiftLin_add, two_mul]
    rw [osEmbed_norm_sq, hSym, osInner_osSubVac_timeShift]
    refine (Complex.re_le_norm _).trans ?_
    calc ‖∑ a ∈ f.support, ∑ b ∈ f.support,
          starRingEnd ℂ (f a) * f b * ((D.K a (D.shift (2 * t) b) - D.K D.zero a * D.K D.zero b : ℝ) : ℂ)‖
        ≤ ∑ a ∈ f.support, ∑ b ∈ f.support,
            ‖f a‖ * ‖f b‖ * |D.K a (D.shift (2 * t) b) - D.K D.zero a * D.K D.zero b| := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_))
          rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ a ∈ f.support, ∑ b ∈ f.support,
            ‖f a‖ * ‖f b‖ * (Cfun a b * Real.exp (-m * ((2 * t : ℕ) : ℝ))) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
            mul_le_mul_of_nonneg_left (hCdec a b (2 * t)) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = K * Real.exp (-m * ((2 * t : ℕ) : ℝ)) := by
          dsimp only [K]; simp_rw [← mul_assoc, ← Finset.sum_mul]
  let C : ℝ := Real.sqrt K + 1; have hCPos : 0 < C := by positivity
  have hAt : ∀ t : ℕ, ‖osEmbed D (osTimeShiftLin D t g)‖ ≤ C * Real.exp (-m * (t : ℝ)) := fun t => by
    have hSq : ‖osEmbed D (osTimeShiftLin D t g)‖ ^ 2 ≤ (Real.sqrt K * Real.exp (-m * (t : ℝ))) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hKnn, ← Real.exp_nat_mul,
        show ((2 : ℕ) : ℝ) * (-m * (t : ℝ)) = -m * ((2 * t : ℕ) : ℝ) by push_cast; ring]
      exact hExpSq t
    have hLe : ‖osEmbed D (osTimeShiftLin D t g)‖ ≤ Real.sqrt K * Real.exp (-m * (t : ℝ)) := by
      nlinarith [norm_nonneg (osEmbed D (osTimeShiftLin D t g)),
        mul_nonneg (Real.sqrt_nonneg K) (Real.exp_pos (-m * (t : ℝ))).le]
    exact hLe.trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (Real.exp_pos _).le)
  have hLogLt : Real.log a0 - m * (k : ℝ) < Real.log ak := by
    have h1 := Real.log_lt_log (mul_pos (Real.exp_pos _) ha0Pos) hlt
    rw [Real.log_mul (Real.exp_pos _).ne' ha0Pos.ne', Real.log_exp] at h1; linarith
  set ε : ℝ := Real.log ak - (Real.log a0 - m * (k : ℝ)); have hεPos : 0 < ε := sub_pos.mpr hLogLt
  obtain ⟨j, hj⟩ := exists_nat_gt ((Real.log C - Real.log a0) / ε)
  have hIter := (osEmbed_timeShift_pow_le' D k j g).trans
    (mul_le_mul_of_nonneg_left (hAt (k * 2 ^ j)) (pow_nonneg ha0 _))
  have hLogIter := Real.log_le_log (pow_pos hakPos _) hIter
  rw [Real.log_pow, Real.log_mul (pow_pos ha0Pos _).ne' (mul_pos hCPos (Real.exp_pos _)).ne',
    Real.log_pow, Real.log_mul hCPos.ne' (Real.exp_pos _).ne', Real.log_exp] at hLogIter
  have hCastSub : ((2 ^ j - 1 : ℕ) : ℝ) = (2 : ℝ) ^ j - 1 := by
    rw [Nat.cast_sub (Nat.one_le_pow j 2 (by omega))]; norm_num
  have hCastMul : ((k * 2 ^ j : ℕ) : ℝ) = (k : ℝ) * (2 : ℝ) ^ j := by push_cast; rfl
  have hPow2Cast : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by norm_cast
  rw [hPow2Cast, hCastSub, hCastMul] at hLogIter
  have hJlt : (j : ℝ) < (2 : ℝ) ^ j := by exact_mod_cast Nat.lt_two_pow_self (n := j)
  have hContra : Real.log C - Real.log a0 < (2 : ℝ) ^ j * ε := by
    have h1 := (div_lt_iff₀ hεPos).mp (hj.trans hJlt); linarith
  have hStep : (2 : ℝ) ^ j * ε ≤ Real.log C - Real.log a0 := by dsimp [ε]; linarith
  linarith

/-- **Prefactor-Free Contraction on `Ω⊥` (Projected Form)** across ALL of `OSHilbertC D`. -/
theorem osTransferOp_subVac_norm_le_of_basis_decay {m : ℝ}
    (hDecay : ∀ a b : ι, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ,
      |D.K a (D.shift t b) - D.K D.zero a * D.K D.zero b| ≤ C * Real.exp (-m * (t : ℝ)))
    (k : ℕ) (v : OSHilbertC D) :
    ‖osTransferOp D k (v - ⟪osVacuum D, v⟫_ℂ • osVacuum D)‖ ≤
      Real.exp (-m * (k : ℝ)) * ‖v - ⟪osVacuum D, v⟫_ℂ • osVacuum D‖ := by
  have hSubCont : Continuous (fun w : OSHilbertC D => w - ⟪osVacuum D, w⟫_ℂ • osVacuum D) :=
    continuous_id.sub ((Continuous.inner (𝕜 := ℂ) continuous_const continuous_id).smul continuous_const)
  refine UniformSpace.Completion.induction_on v
    (isClosed_le ((osTransferOp D k).continuous.comp hSubCont).norm (continuous_const.mul hSubCont.norm)) fun x => ?_
  rcases Submodule.Quotient.mk_surjective _ x with ⟨f, rfl⟩
  change ‖osTransferOp D k (osEmbed D f - ⟪osVacuum D, osEmbed D f⟫_ℂ • osVacuum D)‖ ≤
    Real.exp (-m * (k : ℝ)) * ‖osEmbed D f - ⟪osVacuum D, osEmbed D f⟫_ℂ • osVacuum D‖
  rw [← osEmbed_osSubVac D f, osTransferOp_osEmbed]
  exact osEmbed_timeShift_subVac_norm_le D hDecay k f

/-- **Prefactor-Free Spectral Mass Gap on ALL of `Ω⊥`:** `⟪Ω, v⟫ = 0 → ‖T_k v‖ ≤ e^{-m k} ‖v‖`. -/
theorem osTransferOp_gap_on_orth_vacuum_of_decay {m : ℝ}
    (hDecay : ∀ a b : ι, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ,
      |D.K a (D.shift t b) - D.K D.zero a * D.K D.zero b| ≤ C * Real.exp (-m * (t : ℝ)))
    {v : OSHilbertC D} (hOrth : ⟪osVacuum D, v⟫_ℂ = 0) (k : ℕ) :
    ‖osTransferOp D k v‖ ≤ Real.exp (-m * (k : ℝ)) * ‖v‖ := by
  simpa [hOrth] using osTransferOp_subVac_norm_le_of_basis_decay D hDecay k v

/-- **Euclidean Hamiltonian Step-Energy Spectral Gap:** for every non-kernel state
`v ∈ osHamiltonianDomain` orthogonal to `Ω`, `m ≤ osStepEnergy v`. -/
theorem osStepEnergy_ge_of_gap {ι₁ : Type*} {D₁ : OSKernelData ι₁}
    (B : OSLinkMidBridge D D₁) {m : ℝ} {v : OSHilbertC D}
    (hGap : ‖osTransferOp D 1 v‖ ≤ Real.exp (-m) * ‖v‖)
    (hvDom : v ∈ osHamiltonianDomain (D₀ := D)) :
    m ≤ osStepEnergy (D₀ := D) v := by
  have hvNe : v ≠ 0 := fun h0 => hvDom (by simp [h0])
  have hNormSqPos : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hvNe) 2
  have hPos : 0 < (⟪v, osTransferOp D 1 v⟫_ℂ).re := (osTransferOp_one_ne_zero_iff B v).mp hvDom
  have hLe : (⟪v, osTransferOp D 1 v⟫_ℂ).re ≤ Real.exp (-m) * ‖v‖ ^ 2 :=
    calc (⟪v, osTransferOp D 1 v⟫_ℂ).re
        ≤ ‖⟪v, osTransferOp D 1 v⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖v‖ * ‖osTransferOp D 1 v‖ := norm_inner_le_norm _ _
      _ ≤ ‖v‖ * (Real.exp (-m) * ‖v‖) := mul_le_mul_of_nonneg_left hGap (norm_nonneg _)
      _ = Real.exp (-m) * ‖v‖ ^ 2 := by ring
  have hRatLe : (⟪v, osTransferOp D 1 v⟫_ℂ).re / ‖v‖ ^ 2 ≤ Real.exp (-m) :=
    (div_le_iff₀ hNormSqPos).mpr hLe
  have hLog := Real.log_le_log (div_pos hPos hNormSqPos) hRatLe
  rw [Real.log_exp] at hLog
  unfold osStepEnergy; linarith

/-- **Temporal Vacuum Uniqueness:** `T_1 v = v ↔ v ∈ Submodule.span ℂ {Ω}`. -/
theorem osTransferOp_fixed_iff_span_vacuum {m : ℝ} (hm : 0 < m)
    (hSubGap : ∀ v : OSHilbertC D,
      ‖osTransferOp D 1 (v - ⟪osVacuum D, v⟫_ℂ • osVacuum D)‖ ≤
        Real.exp (-m) * ‖v - ⟪osVacuum D, v⟫_ℂ • osVacuum D‖)
    (v : OSHilbertC D) :
    osTransferOp D 1 v = v ↔ v ∈ Submodule.span ℂ {osVacuum D} := by
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hFix
    set Ω := osVacuum D; set w := v - ⟪Ω, v⟫_ℂ • Ω
    have hTΩ : osTransferOp D 1 Ω = Ω := osTransferOp_vacuum D 1
    have hFixW : osTransferOp D 1 w = w := by simp only [w, map_sub, map_smul, hFix, hTΩ]
    have hLe := hSubGap v
    rw [show osTransferOp D 1 (v - ⟪Ω, v⟫_ℂ • Ω) = w from hFixW] at hLe
    have hExpLt : Real.exp (-m) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
    exact ⟨⟪Ω, v⟫_ℂ, (sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg w]))).symm⟩
  · rintro ⟨c, rfl⟩; rw [map_smul, osTransferOp_vacuum]

/-- **Complete Eigenvalue Dichotomy** for `osTransferOp D 1`. -/
theorem osTransferOp_eigenvalue_gap {m : ℝ} (hm : 0 < m)
    (hSubGap : ∀ v : OSHilbertC D,
      ‖osTransferOp D 1 (v - ⟪osVacuum D, v⟫_ℂ • osVacuum D)‖ ≤
        Real.exp (-m) * ‖v - ⟪osVacuum D, v⟫_ℂ • osVacuum D‖)
    {v : OSHilbertC D} (hv : v ≠ 0) {μ : ℂ} (hEig : osTransferOp D 1 v = μ • v) :
    (μ = 1 ∧ v ∈ Submodule.span ℂ {osVacuum D}) ∨
    (⟪osVacuum D, v⟫_ℂ = 0 ∧ μ.im = 0 ∧ |μ.re| ≤ Real.exp (-m) ∧
      (μ ≠ 0 → m ≤ -Real.log |μ.re|)) := by
  set Ω := osVacuum D
  have hIm : μ.im = 0 := by
    have h1 := osTransferOp_inner_left D 1 v v
    rw [hEig, inner_smul_left, inner_smul_right] at h1
    have hImEq := congrArg Complex.im (mul_right_cancel₀ (inner_self_ne_zero.mpr hv) h1)
    simp only [Complex.conj_im] at hImEq; linarith
  have hVacInner : ⟪Ω, v⟫_ℂ = μ * ⟪Ω, v⟫_ℂ := by
    have h1 := osTransferOp_inner_left D 1 Ω v
    rw [osTransferOp_vacuum, hEig, inner_smul_right] at h1; exact h1
  by_cases hOrth : ⟪Ω, v⟫_ℂ = 0
  · right
    have hGapV : ‖osTransferOp D 1 v‖ ≤ Real.exp (-m) * ‖v‖ := by simpa [hOrth] using hSubGap v
    have hNorm : ‖μ‖ ≤ Real.exp (-m) := le_of_mul_le_mul_right
      (by rwa [← norm_smul, ← hEig]) (norm_pos_iff.mpr hv)
    have hAbs : |μ.re| ≤ Real.exp (-m) := by
      have hμ : μ = (μ.re : ℂ) := Complex.ext rfl hIm
      rwa [show |μ.re| = ‖μ‖ by conv_rhs => rw [hμ]; rw [Complex.norm_real, Real.norm_eq_abs]]
    refine ⟨hOrth, hIm, hAbs, fun hμ => ?_⟩
    have hLog := Real.log_le_log (abs_pos.mpr fun h0 => hμ (Complex.ext h0 hIm)) hAbs
    rw [Real.log_exp] at hLog; linarith
  · left
    have hμ1 : μ = 1 := mul_right_cancel₀ hOrth (by simpa using hVacInner.symm)
    exact ⟨hμ1, (osTransferOp_fixed_iff_span_vacuum D hm hSubGap v).mp (by rwa [hμ1, one_smul] at hEig)⟩

/-- **Prefactor-Free Exponential Temporal Cluster Decomposition** on ALL of `OSHilbertC D`. -/
theorem osTransferOp_temporal_cluster {m : ℝ}
    (hSubGap : ∀ (k : ℕ) (v : OSHilbertC D),
      ‖osTransferOp D k (v - ⟪osVacuum D, v⟫_ℂ • osVacuum D)‖ ≤
        Real.exp (-m * (k : ℝ)) * ‖v - ⟪osVacuum D, v⟫_ℂ • osVacuum D‖)
    (u v : OSHilbertC D) (k : ℕ) :
    ‖⟪u, osTransferOp D k v⟫_ℂ - ⟪u, osVacuum D⟫_ℂ * ⟪osVacuum D, v⟫_ℂ‖ ≤
      Real.exp (-m * (k : ℝ)) * ‖u‖ * ‖v‖ := by
  set Ω := osVacuum D; set u' := u - ⟪Ω, u⟫_ℂ • Ω; set v' := v - ⟪Ω, v⟫_ℂ • Ω
  have hSub : ⟪u, osTransferOp D k v⟫_ℂ - ⟪u, Ω⟫_ℂ * ⟪Ω, v⟫_ℂ = ⟪u', osTransferOp D k v'⟫_ℂ := by
    have hTΩ : ⟪Ω, osTransferOp D k v⟫_ℂ = ⟪Ω, v⟫_ℂ := by
      rw [← osTransferOp_inner_left, osTransferOp_vacuum]
    have hTΩ0 : osTransferOp D k Ω = Ω := osTransferOp_vacuum D k
    have hΩnorm : ‖Ω‖ = 1 := osVacuum_norm D
    simp only [u', v', map_sub, map_smul, hTΩ0, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, hTΩ, inner_self_eq_norm_sq_to_K, hΩnorm]
    rw [← inner_conj_symm u Ω]; simp
  have hu' : ‖u'‖ ≤ ‖u‖ := by
    have := pythagoras_osVacuum D u
    nlinarith [norm_nonneg u', norm_nonneg u, sq_nonneg ‖⟪Ω, u⟫_ℂ‖]
  have hv' : ‖v'‖ ≤ ‖v‖ := by
    have := pythagoras_osVacuum D v
    nlinarith [norm_nonneg v', norm_nonneg v, sq_nonneg ‖⟪Ω, v⟫_ℂ‖]
  rw [hSub]
  calc ‖⟪u', osTransferOp D k v'⟫_ℂ‖ ≤ ‖u'‖ * ‖osTransferOp D k v'‖ := norm_inner_le_norm _ _
    _ ≤ ‖u'‖ * (Real.exp (-m * (k : ℝ)) * ‖v'‖) :=
        mul_le_mul_of_nonneg_left (hSubGap k v) (norm_nonneg _)
    _ = Real.exp (-m * (k : ℝ)) * (‖u'‖ * ‖v'‖) := by ring
    _ ≤ Real.exp (-m * (k : ℝ)) * (‖u‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hu' hv' (norm_nonneg _) (norm_nonneg _)) (Real.exp_pos _).le
    _ = Real.exp (-m * (k : ℝ)) * ‖u‖ * ‖v‖ := by ring

/-- **Spatial Cluster Decomposition on ALL of `OSHilbertC D`** (`cocompact (Fin 3 → ℤ)`). -/
theorem osSpatialShift_spatial_cluster (S : OSSpatialSymmetry D) {m : ℝ} (hm : 0 < m)
    (hSpDecay : ∀ a b : ι, ∃ C : ℝ, 0 ≤ C ∧ ∀ s : Fin 3 → ℤ,
      |D.K a (S.spatialShift s b) - D.K D.zero a * D.K D.zero b| ≤
        C * Real.exp (-m * (spatialNorm3 s : ℝ)))
    (u v : OSHilbertC D) :
    ∀ ε : ℝ, 0 < ε → ∃ rad : ℕ, ∀ s : Fin 3 → ℤ, rad ≤ spatialNorm3 s →
      ‖⟪u, osSpatialShift S s v⟫_ℂ - ⟪u, osVacuum D⟫_ℂ * ⟪osVacuum D, v⟫_ℂ‖ < ε := by
  have hEmbedExp : ∀ f g : ι →₀ ℂ, ∃ K : ℝ, 0 ≤ K ∧ ∀ s : Fin 3 → ℤ,
      ‖⟪osEmbed D f, osSpatialShift S s (osEmbed D g)⟫_ℂ -
          ⟪osEmbed D f, osVacuum D⟫_ℂ * ⟪osVacuum D, osEmbed D g⟫_ℂ‖ ≤
        K * Real.exp (-m * (spatialNorm3 s : ℝ)) := fun f g => by
    choose Cfun hCnn hCdec using hSpDecay
    let K : ℝ := ∑ a ∈ f.support, ∑ b ∈ g.support, ‖f a‖ * ‖g b‖ * Cfun a b
    refine ⟨K, Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hCnn a b), fun s => ?_⟩
    have hDiff : ⟪osEmbed D f, osSpatialShift S s (osEmbed D g)⟫_ℂ -
        ⟪osEmbed D f, osVacuum D⟫_ℂ * ⟪osVacuum D, osEmbed D g⟫_ℂ =
        ∑ a ∈ f.support, ∑ b ∈ g.support,
          starRingEnd ℂ (f a) * g b * ((D.K a (S.spatialShift s b) - D.K D.zero a * D.K D.zero b : ℝ) : ℂ) := by
      rw [osSpatialShift_osEmbed, osEmbed_inner]
      have h1 : osInner D f (osSpatialShiftLin S s g) =
          ∑ a ∈ f.support, ∑ b ∈ g.support, starRingEnd ℂ (f a) * g b * (D.K a (S.spatialShift s b) : ℂ) := by
        unfold osInner
        change f.sum (fun a x => (Finsupp.mapDomain (S.spatialShift s) g).sum _) = _
        rw [Finsupp.sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by simp [mul_add, add_mul]),
          Finsupp.sum]
      have h2 : ⟪osEmbed D f, osVacuum D⟫_ℂ * ⟪osVacuum D, osEmbed D g⟫_ℂ =
          ∑ a ∈ f.support, ∑ b ∈ g.support,
            starRingEnd ℂ (f a) * g b * ((D.K D.zero a * D.K D.zero b : ℝ) : ℂ) := by
        have hF : ⟪osEmbed D f, osVacuum D⟫_ℂ =
            ∑ a ∈ f.support, starRingEnd ℂ (f a) * (D.K D.zero a : ℂ) := by
          rw [← inner_conj_symm, inner_osVacuum_osEmbed D f, Finsupp.sum, map_sum]
          exact Finset.sum_congr rfl fun a _ => by simp [Complex.conj_ofReal]
        have hG : ⟪osVacuum D, osEmbed D g⟫_ℂ = ∑ b ∈ g.support, g b * (D.K D.zero b : ℂ) :=
          inner_osVacuum_osEmbed D g
        rw [hF, hG, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Complex.ofReal_mul]; ring
      rw [h1, h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Complex.ofReal_sub]; ring
    rw [hDiff]
    calc ‖∑ a ∈ f.support, ∑ b ∈ g.support,
          starRingEnd ℂ (f a) * g b * ((D.K a (S.spatialShift s b) - D.K D.zero a * D.K D.zero b : ℝ) : ℂ)‖
        ≤ ∑ a ∈ f.support, ∑ b ∈ g.support,
            ‖f a‖ * ‖g b‖ * |D.K a (S.spatialShift s b) - D.K D.zero a * D.K D.zero b| := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_))
          rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ∑ a ∈ f.support, ∑ b ∈ g.support,
            ‖f a‖ * ‖g b‖ * (Cfun a b * Real.exp (-m * (spatialNorm3 s : ℝ))) :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
            mul_le_mul_of_nonneg_left (hCdec a b s) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = K * Real.exp (-m * (spatialNorm3 s : ℝ)) := by
          dsimp only [K]; simp_rw [← mul_assoc, ← Finset.sum_mul]
  intro ε hε; set Ω := osVacuum D
  have hDense := Metric.denseRange_iff.mp (denseRange_osEmbed D)
  obtain ⟨f, hf⟩ := hDense u (ε / (6 * (‖v‖ + 1))) (by positivity)
  let u0 := osEmbed D f; have hu0 : ‖u - u0‖ < ε / (6 * (‖v‖ + 1)) := by rwa [dist_eq_norm] at hf
  obtain ⟨g, hg⟩ := hDense v (ε / (6 * (‖u0‖ + 1))) (by positivity)
  let v0 := osEmbed D g; have hv0 : ‖v - v0‖ < ε / (6 * (‖u0‖ + 1)) := by rwa [dist_eq_norm] at hg
  obtain ⟨K, _, hExp⟩ := hEmbedExp f g
  obtain ⟨rad, hrad⟩ := exists_nat_gt (Real.log (3 * (K + 1) / ε) / m)
  refine ⟨rad, fun s hs => ?_⟩
  have hSplit : (⟪u, osSpatialShift S s v⟫_ℂ - ⟪u, Ω⟫_ℂ * ⟪Ω, v⟫_ℂ) =
      (⟪u - u0, osSpatialShift S s v⟫_ℂ - ⟪u - u0, Ω⟫_ℂ * ⟪Ω, v⟫_ℂ) +
      (⟪u0, osSpatialShift S s (v - v0)⟫_ℂ - ⟪u0, Ω⟫_ℂ * ⟪Ω, v - v0⟫_ℂ) +
      (⟪u0, osSpatialShift S s v0⟫_ℂ - ⟪u0, Ω⟫_ℂ * ⟪Ω, v0⟫_ℂ) := by
    rw [map_sub, inner_sub_left, inner_sub_left, inner_sub_right, inner_sub_right]; ring
  have hB1 : ‖⟪u - u0, osSpatialShift S s v⟫_ℂ - ⟪u - u0, Ω⟫_ℂ * ⟪Ω, v⟫_ℂ‖ < ε / 3 := by
    have h1 : ‖⟪u - u0, osSpatialShift S s v⟫_ℂ‖ ≤ ‖u - u0‖ * ‖v‖ := by
      simpa [(osSpatialShift S s).norm_map] using norm_inner_le_norm (𝕜 := ℂ) (u - u0) (osSpatialShift S s v)
    have h2 : ‖⟪u - u0, Ω⟫_ℂ * ⟪Ω, v⟫_ℂ‖ ≤ ‖u - u0‖ * ‖v‖ := by
      rw [norm_mul]
      have ha1 := norm_inner_le_norm (𝕜 := ℂ) (u - u0) Ω; rw [osVacuum_norm D, mul_one] at ha1
      have ha2 := norm_inner_le_norm (𝕜 := ℂ) Ω v; rw [osVacuum_norm D, one_mul] at ha2
      exact mul_le_mul ha1 ha2 (norm_nonneg _) (norm_nonneg _)
    have hmul : 2 * (‖u - u0‖ * ‖v‖) < 2 * ((ε / (6 * (‖v‖ + 1))) * (‖v‖ + 1)) := by
      have : ‖u - u0‖ * ‖v‖ ≤ ‖u - u0‖ * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      have : ‖u - u0‖ * (‖v‖ + 1) < (ε / (6 * (‖v‖ + 1))) * (‖v‖ + 1) := mul_lt_mul_of_pos_right hu0 (by positivity)
      linarith
    have hEq : 2 * ((ε / (6 * (‖v‖ + 1))) * (‖v‖ + 1)) = ε / 3 := by
      have hv1 : ‖v‖ + 1 ≠ 0 := by positivity
      field_simp [hv1]; ring
    exact (norm_sub_le _ _).trans_lt (by linarith)
  have hB2 : ‖⟪u0, osSpatialShift S s (v - v0)⟫_ℂ - ⟪u0, Ω⟫_ℂ * ⟪Ω, v - v0⟫_ℂ‖ < ε / 3 := by
    have h1 : ‖⟪u0, osSpatialShift S s (v - v0)⟫_ℂ‖ ≤ ‖u0‖ * ‖v - v0‖ := by
      have h := norm_inner_le_norm (𝕜 := ℂ) u0 (osSpatialShift S s (v - v0))
      rwa [(osSpatialShift S s).norm_map] at h
    have h2 : ‖⟪u0, Ω⟫_ℂ * ⟪Ω, v - v0⟫_ℂ‖ ≤ ‖u0‖ * ‖v - v0‖ := by
      rw [norm_mul]
      have ha1 := norm_inner_le_norm (𝕜 := ℂ) u0 Ω; rw [osVacuum_norm D, mul_one] at ha1
      have ha2 := norm_inner_le_norm (𝕜 := ℂ) Ω (v - v0); rw [osVacuum_norm D, one_mul] at ha2
      exact mul_le_mul ha1 ha2 (norm_nonneg _) (norm_nonneg _)
    have hmul : 2 * (‖u0‖ * ‖v - v0‖) < 2 * ((‖u0‖ + 1) * (ε / (6 * (‖u0‖ + 1)))) := by
      have : ‖u0‖ * ‖v - v0‖ ≤ (‖u0‖ + 1) * ‖v - v0‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      have : (‖u0‖ + 1) * ‖v - v0‖ < (‖u0‖ + 1) * (ε / (6 * (‖u0‖ + 1))) := mul_lt_mul_of_pos_left hv0 (by positivity)
      linarith
    have hEq : 2 * ((‖u0‖ + 1) * (ε / (6 * (‖u0‖ + 1)))) = ε / 3 := by
      have hu1 : ‖u0‖ + 1 ≠ 0 := by positivity
      field_simp [hu1]; ring
    exact (norm_sub_le _ _).trans_lt (by linarith)
  have hB3 : ‖⟪u0, osSpatialShift S s v0⟫_ℂ - ⟪u0, Ω⟫_ℂ * ⟪Ω, v0⟫_ℂ‖ < ε / 3 := by
    have hLog : Real.log (3 * (K + 1) / ε) < m * (spatialNorm3 s : ℝ) := by
      have h1 : Real.log (3 * (K + 1) / ε) / m < (spatialNorm3 s : ℝ) := hrad.trans_le (by exact_mod_cast hs)
      have h2 := (div_lt_iff₀ hm).mp h1; linarith
    have hExpLt : 3 * (K + 1) / ε < Real.exp (m * (spatialNorm3 s : ℝ)) := by
      rw [← Real.exp_log (by positivity : 0 < 3 * (K + 1) / ε)]
      exact Real.exp_lt_exp.mpr hLog
    have hInv : (K + 1) * Real.exp (-m * (spatialNorm3 s : ℝ)) < ε / 3 := by
      rw [show -m * (spatialNorm3 s : ℝ) = -(m * (spatialNorm3 s : ℝ)) by ring,
        Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
      have hMul := (div_lt_iff₀ hε).mp hExpLt; linarith
    exact (hExp s).trans_lt ((mul_lt_mul_of_pos_right (by linarith) (Real.exp_pos _)).trans hInv)
  rw [hSplit]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans_lt (by linarith)

/-- **Filter Formulation of Spatial Cluster Decomposition** on `OSHilbertC D`. -/
theorem osSpatialShift_tendsto_cluster_of_basis_decay (S : OSSpatialSymmetry D) {m : ℝ} (hm : 0 < m)
    (hSpDecay : ∀ a b : ι, ∃ C : ℝ, 0 ≤ C ∧ ∀ s : Fin 3 → ℤ,
      |D.K a (S.spatialShift s b) - D.K D.zero a * D.K D.zero b| ≤
        C * Real.exp (-m * (spatialNorm3 s : ℝ)))
    (u v : OSHilbertC D) :
    Tendsto (fun s : Fin 3 → ℤ => ⟪u, osSpatialShift S s v⟫_ℂ) (cocompact (Fin 3 → ℤ))
      (nhds (⟪u, osVacuum D⟫_ℂ * ⟪osVacuum D, v⟫_ℂ)) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨rad, hrad⟩ := osSpatialShift_spatial_cluster D S hm hSpDecay u v ε hε
  exact (eventually_spatialNorm3_ge_cocompact rad).mono fun s hs => by
    simpa [dist_eq_norm] using hrad s hs

/-- **Spatial Vacuum Uniqueness:** `(∀ s : Fin 3 → ℤ, U_s v = v) ↔ v ∈ Submodule.span ℂ {Ω}`. -/
theorem osSpatialShift_fixed_iff_span_vacuum (S : OSSpatialSymmetry D) {m : ℝ} (hm : 0 < m)
    (hSpDecay : ∀ a b : ι, ∃ C : ℝ, 0 ≤ C ∧ ∀ s : Fin 3 → ℤ,
      |D.K a (S.spatialShift s b) - D.K D.zero a * D.K D.zero b| ≤
        C * Real.exp (-m * (spatialNorm3 s : ℝ)))
    (v : OSHilbertC D) :
    (∀ s : Fin 3 → ℤ, osSpatialShift S s v = v) ↔ v ∈ Submodule.span ℂ {osVacuum D} := by
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hInv
    set Ω := osVacuum D; set w := v - ⟪Ω, v⟫_ℂ • Ω
    have hUΩ : ∀ s, osSpatialShift S s Ω = Ω := osSpatialShift_vacuum S
    have hwInv : ∀ s, osSpatialShift S s w = w := fun s => by
      simp only [w, map_sub, map_smul, hInv, hUΩ]
    have hwOrth : ⟪Ω, w⟫_ℂ = 0 := by
      have hΩnorm : ‖Ω‖ = 1 := osVacuum_norm D
      simp only [w, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, hΩnorm]; simp
    have hw0 : w = 0 := by
      by_contra hne
      obtain ⟨rad, hrad⟩ := osSpatialShift_spatial_cluster D S hm hSpDecay w w (‖w‖ ^ 2)
        (sq_pos_of_pos (norm_pos_iff.mpr hne))
      have h1 := hrad (fun _ => (rad : ℤ)) (by rw [spatialNorm3_const])
      rw [hwInv, hwOrth, mul_zero, sub_zero, inner_self_eq_norm_sq_to_K] at h1
      simp only [RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖w‖)] at h1
      exact lt_irrefl _ h1
    exact ⟨⟪Ω, v⟫_ℂ, (sub_eq_zero.mp hw0).symm⟩
  · rintro ⟨c, rfl⟩ s; rw [map_smul, osSpatialShift_vacuum]

end GapAndClustering

end
end SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap
